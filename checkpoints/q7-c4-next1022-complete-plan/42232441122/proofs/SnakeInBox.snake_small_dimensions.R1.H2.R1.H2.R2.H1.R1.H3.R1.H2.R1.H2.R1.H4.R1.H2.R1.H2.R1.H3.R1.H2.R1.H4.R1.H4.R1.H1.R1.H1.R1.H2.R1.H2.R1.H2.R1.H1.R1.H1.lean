import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3195211) (lf 286739) (lf 286739)) (node (lf 7315365933) (lf 131955623329876) (lf 7315365933) (lf 7315365933)) (lf 114912455614601) (lf 131407546245323)) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (lf 105015642742935) (lf 1080987069898621072) (lf 1657386792662171728)) (node (node (lf 120407060603027) (lf 17046757502) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311931) (lf 123709622493337) (lf 16980484285)) (node (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (lf 106115691421857) (lf 140202833862875) (lf 3293455))) (node (node (node (lf 565253) (lf 3539287) (lf 565253) (lf 565253)) (node (lf 4228243495) (lf 139652607492186) (lf 4228243495) (lf 4228243495)) (lf 50033081278531) (lf 7584194605)) (node (node (lf 117108525670547) (lf 14227767301) (lf 117108525670547) (lf 117108525670547)) (lf 35737953542185) (lf 52232775721031) (lf 9445818464107209818288)) (node (node (lf 12684861595) (lf 14228267092) (lf 12684861595) (lf 12684861595)) (lf 139100906021037) (lf 122610379350171) (lf 141304359002361)) (node (node (lf 127005875298467) (lf 116560447045686) (lf 127005875298467) (lf 127005875298467)) (lf 9445602263833815416992) (lf 141302345490649) (lf 3391779))) (node (node (node (lf 79790579942186610048679940) (lf 3457381) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 62125695672361) (lf 136355548954736) (lf 62125695672361) (lf 62125695672361)) (lf 6241755205) (lf 1957999)) (node (node (lf 118207768879251) (lf 10200743943) (lf 118207768879251) (lf 118207768879251)) (lf 136902151184567) (lf 53332287348821) (lf 8120893496)) (node (node (lf 53330676293663) (lf 17046839422) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244511) (lf 53332555767837) (lf 141303956250817)) (node (node (lf 128105521160357) (lf 126456320278586) (lf 128105521160357) (lf 128105521160357)) (lf 117111747322053) (lf 23891312676) (lf 3506485))) (node (node (node (lf 1679517) (lf 3441009) (lf 1679517) (lf 1679517)) (lf 8855301943827363070096) (lf 7449731143) (lf 132507192058031)) (node (node (lf 119307817394327) (lf 14362001415) (lf 119307817394327) (lf 119307817394327)) (lf 9150449853405433594008) (lf 66526963769417) (lf 1040491)) (node (node (lf 11476967587) (lf 139648178307096) (lf 11476967587) (lf 11476967587)) (lf 105015911309487) (lf 9298154428528259072156) (lf 3514795)) (node (node (lf 102815948431523) (lf 139650862661696) (lf 102815948431523) (lf 102815948431523)) (lf 127008023044291) (lf 132506789404873) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 15906218155) (lf 119861129461846) (lf 15906218155) (lf 15906218155)) (lf 128107668906181) (lf 130857723322538)) (node (node (lf 10134659219) (lf 1106053) (lf 10134659219) (lf 10134659219)) (lf 855785096552431766) (lf 1531274456747122756) (lf 132507192107241)) (node (node (lf 119857237680274) (lf 11275477032) (lf 119857237680274) (lf 119857237680274)) (lf 68723839311925) (lf 123709622395033) (lf 8523604031)) (node (node (lf 56628540153895) (lf 117659824472116) (lf 56628540153895) (lf 56628540153895)) (lf 141300197744817) (lf 139653010940122) (lf 3162391))) (node (node (node (lf 1613957) (lf 3342685) (lf 1613957) (lf 1613957)) (node (lf 11879702695) (lf 136354475212896) (lf 11879702695) (lf 11879702695)) (lf 120410282221763) (lf 139104396091627)) (node (node (lf 6641530511650192507012) (lf 15033475168) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524279119913) (lf 1540282755513507862) (lf 2040021)) (node (node (lf 14832378013) (lf 14630920282) (lf 14832378013) (lf 14832378013)) (lf 139101174472885) (lf 122060556427418) (lf 141304358969585)) (node (node (lf 8486322024707362447494) (lf 126456051843126) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1450199766641705027) (lf 141302345474209) (lf 3408169))) (node (node (node (lf 6198790635083801870468) (lf 3408231) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106114751783085) (lf 139654620758136) (lf 106114751783085) (lf 106114751783085)) (lf 14832738507) (lf 62129856897103)) (node (node (lf 963853893275631750) (lf 12080021511) (lf 963853893275631750) (lf 963853893275631750)) (lf 106115288703145) (lf 53332287348809) (lf 16712016089)) (node (node (lf 106113677893785) (lf 102264782405656) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956087) (lf 139103322218715) (lf 9482770506746634698944)) (node (node (lf 6789194545579406164104) (lf 138550948364346) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 954875284410613892) (lf 196819964190790) (lf 3424567))) (node (node (node (lf 1433745) (lf 3449251) (lf 1433745) (lf 1433745)) (lf 1387141674337476628) (lf 53331750395977) (lf 140203773485231)) (node (node (lf 6789122479188201341064) (lf 15033171975) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105016045559963) (lf 123709622509781) (lf 876603)) (node (node (lf 3557072931) (lf 105564391079976) (lf 3557072931) (lf 3557072931)) (lf 864796144299327662) (lf 53332690034767) (lf 3211529)) (node (node (lf 129204361715875) (lf 123158724870216) (lf 129204361715875) (lf 129204361715875)) (lf 1035945575395639430) (lf 128108608430249) (lf 3359043)))) (node (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 12684992677) (lf 136353804124246) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 1220629) (lf 11275378728) (lf 1220629) (lf 1220629)) (lf 31339772813353) (lf 12544200349672429617172) (lf 132507057856721)) (node (node (lf 4093911069) (lf 12215001142) (lf 4093911069) (lf 4093911069)) (lf 95509714830349899919622172) (lf 9150593986187843240088) (lf 141304358756543)) (node (node (lf 88858040197222780681601030) (lf 128654940913716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197728417) (lf 53332689952801) (lf 3408153))) (node (node (node (lf 319495) (lf 3440993) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 131956831289446) (lf 12819226795) (lf 12819226795)) (lf 119860459299010) (lf 139104127639725)) (node (node (lf 47830836387863) (lf 16643981317) (lf 47830836387863) (lf 47830836387863)) (lf 66524816023577) (lf 122610110881943) (lf 1745077)) (node (node (lf 8117414157133615939732) (lf 15704662122) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9298023808194401697964) (lf 1810525) (lf 141304358904001)) (node (node (lf 10920724715757726105608) (lf 138550679928886) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 111063963566275) (lf 8302034753247350751392) (lf 3522857))) (node (node (node (lf 630829) (lf 3539303) (lf 630829) (lf 630829)) (lf 132504104607919) (lf 15906513101) (lf 69826438324327)) (node (node (lf 84628054252200188107210772) (lf 12482723847) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614280873) (lf 48934106505241) (lf 141303956185273)) (node (node (lf 1008894837687255184) (lf 117657945423896) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 69823216672815) (lf 121510733455517) (lf 3187075)) (node (node (lf 8560118009301034123400) (lf 117660629778496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630151012419) (lf 131407277777063) (lf 3359035))) (node (node (node (lf 270353) (lf 3391869) (lf 270353) (lf 270353)) (lf 103915996881045) (lf 101553901283135817486237712) (lf 1144046262788374702)) (node (node (lf 7969822190145161576584) (lf 15704580202) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104466222637226) (lf 123709622509769) (lf 8389501021)) (node (node (lf 95119098552483) (lf 119858042454056) (lf 95119098552483) (lf 95119098552483)) (lf 35738356260913) (lf 69825498701911) (lf 3244301)) (node (node (lf 1053937981860438178) (lf 136352864600136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12101460469257547055112) (lf 136904835670185) (lf 3211591)))) (node (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 128657491050586) (lf 1433647) (lf 1433647)) (lf 8560262142083443769480) (lf 7315742797)) (node (node (lf 46732801187861) (lf 12482723845) (lf 46732801187861) (lf 46732801187861)) (lf 35737953558553) (lf 14832804037) (lf 141303419314353)) (node (node (lf 6241624093) (lf 12886089792) (lf 6241624093) (lf 6241624093)) (lf 139101174472891) (lf 6376104027) (lf 140754602934462)) (node (node (lf 127005338443943) (lf 139650057355316) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933595545776) (lf 12986944728738600452128) (lf 3522841))) (node (node (node (lf 1368199) (lf 3539297) (lf 1368199) (lf 1368199)) (node (lf 16040583343) (lf 131957099724906) (lf 16040583343) (lf 16040583343)) (lf 5167996997) (lf 1135039063399415980)) (node (node (lf 47832447049751) (lf 17046683653) (lf 47832447049751) (lf 47832447049751)) (lf 101717107974297) (lf 118761685827734) (lf 991288)) (node (node (lf 4228112407) (lf 16644186232) (lf 4228112407) (lf 4228112407)) (lf 9298023808193998979228) (lf 68725718605909) (lf 141304224686305)) (node (node (lf 128104447402149) (lf 116560715481146) (lf 128104447402149) (lf 128104447402149)) (lf 5704884293) (lf 9445746396616225063072) (lf 3375413))) (node (node (node (lf 1679505) (lf 3285391) (lf 1679505) (lf 1679505)) (lf 132504104607913) (lf 8707854109071898132676) (lf 132507192090855)) (node (node (lf 88520954929301) (lf 13422362631) (lf 88520954929301) (lf 88520954929301)) (lf 136902151184537) (lf 53332287332377) (lf 1040509)) (node (node (lf 2885984291) (lf 128653061865496) (lf 2885984291) (lf 2885984291)) (lf 140200686117051) (lf 139103322218701) (lf 3350935)) (node (node (lf 10994736874783114616866) (lf 128655746220096) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98531217785703672605851654) (lf 127558852591782) (lf 3277119))) (node (node (node (lf 1319057) (lf 3506557) (lf 1319057) (lf 1319057)) (lf 1396149973103861782) (lf 132506252353737) (lf 62129856946257)) (node (node (lf 50029859659795) (lf 16644104312) (lf 50029859659795) (lf 50029859659795)) (lf 104466155389082) (lf 119311441666201) (lf 17249050845)) (node (node (lf 774711505958748292) (lf 136350717116456) (lf 774711505958748292) (lf 774711505958748292)) (lf 11806208975238779568176) (lf 69825364451415) (lf 3162383)) (node (node (lf 4094042157) (lf 119860995244116) (lf 4094042157) (lf 4094042157)) (lf 128106595147973) (lf 1117020816129196200) (lf 3457353))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11879686315) (lf 136353669906516) (lf 11879686315) (lf 11879686315)) (lf 128107668906183) (lf 130307900137643)) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (lf 104465954168998) (lf 1744981) (lf 1657386792662171696)) (node (node (lf 120409073885339) (lf 10200743953) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860085) (lf 119311307448473) (lf 16980353213)) (node (node (lf 30239321546787) (lf 105565196386356) (lf 30239321546787) (lf 30239321546787)) (lf 141300197744829) (lf 140202833862871) (lf 3326223))) (node (node (node (lf 1122437) (lf 3359067) (lf 1122437) (lf 1122437)) (node (lf 7449468967) (lf 126458870415456) (lf 7449468967) (lf 7449468967)) (lf 12175256455500821782594) (lf 68727060930605)) (node (node (lf 99516339658901) (lf 14228168788) (lf 99516339658901) (lf 99516339658901)) (lf 35737953542169) (lf 52232641372183) (lf 9445818464106941382832)) (node (node (lf 14832345243) (lf 14362001425) (lf 14832345243) (lf 14832345243)) (lf 139100906021021) (lf 121510733373595) (lf 141304359002353)) (node (node (lf 127005875364007) (lf 117659958689846) (lf 127005875364007) (lf 127005875364007)) (lf 1597507) (lf 123710025113761) (lf 3227943))) (node (node (node (lf 79791760533807327459983364) (lf 3506533) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 62126769446957) (lf 138554572243056) (lf 62126769446957) (lf 62126769446957)) (lf 100344827939109294114947140) (lf 62129856929895)) (node (node (lf 118209782161559) (lf 10201653272) (lf 118209782161559) (lf 118209782161559)) (lf 101717107875993) (lf 48934106603593) (lf 17249018089)) (node (node (lf 53330676293661) (lf 92369177608216) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956091) (lf 105181121531399715726917660) (lf 141303956119745)) (node (node (lf 101716705222793) (lf 128655343566906) (lf 101716705222793) (lf 101716705222793)) (lf 7822338331541218279556) (lf 195720318058532) (lf 3522869))) (node (node (node (lf 1679533) (lf 3457393) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 7449862223) (lf 140203907735727)) (node (node (lf 119307280507017) (lf 14362402902) (lf 119307280507017) (lf 119307280507017)) (lf 9150449853405299277976) (lf 53332287234073) (lf 1040475)) (node (node (lf 11476983971) (lf 98967321215016) (lf 11476983971) (lf 11476983971)) (lf 140200551866551) (lf 9298167940976408625308) (lf 3547567)) (node (node (lf 129204227498147) (lf 116561655005256) (lf 129204227498147) (lf 129204227498147)) (lf 963880284776317062) (lf 132506789404841) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 11879686309) (lf 123159664394326) (lf 11879686309) (lf 11879686309)) (lf 128106595131529) (lf 1071986469458493610)) (node (node (lf 10403094675) (lf 1089553) (lf 10403094675) (lf 10403094675)) (lf 104465886920854) (lf 1531274456747122708) (lf 141303419363561)) (node (node (lf 1286173) (lf 12080021521) (lf 1286173) (lf 1286173)) (lf 68723839311917) (lf 136904298930329) (lf 1720444884026638398)) (node (node (lf 56628003266595) (lf 119858847760436) (lf 56628003266595) (lf 56628003266595)) (lf 141300197744801) (lf 139653010940118) (lf 3211543))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 138553498501216) (lf 12819243183) (lf 12819243183)) (lf 129206375243971) (lf 132507057873101)) (node (node (lf 7822230220957683957892) (lf 15436128358) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524279119897) (lf 1540279456911376406) (lf 2039989)) (node (node (lf 12684861589) (lf 15033171985) (lf 12684861589) (lf 12684861589)) (lf 139101174472877) (lf 999920078253801626) (lf 141304358969569)) (node (node (lf 8486322024707295297670) (lf 128655075131446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13356277955) (lf 123709622460577) (lf 3424553))) (node (node (node (lf 7379382255801213173892) (lf 3424615) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132503030849709) (lf 139654889193596) (lf 132503030849709) (lf 132503030849709)) (lf 15906480331) (lf 62129856897071)) (node (node (lf 963870386017198214) (lf 12080701492) (lf 963870386017198214) (lf 963870386017198214)) (lf 106115288703129) (lf 66526963769431) (lf 16712016057)) (node (node (lf 123708011454621) (lf 105563317338136) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956079) (lf 123709890977949) (lf 9482770504547611443392)) (node (node (lf 8560118009301034123428) (lf 139650460008506) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 954875284611965060) (lf 196819964190758) (lf 3473719))) (node (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (lf 1387139475112755220) (lf 62128917192781) (lf 140203773452463)) (node (node (lf 7969714099905612644488) (lf 15033491552) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399583387) (lf 119311441764553) (lf 745531)) (node (node (lf 29140078370853) (lf 109962437656616) (lf 29140078370853) (lf 29140078370853)) (lf 1144019871287689390) (lf 69825498701915) (lf 3227913)) (node (node (lf 129205167055019) (lf 126457259802696) (lf 129205167055019) (lf 129205167055019)) (lf 1646665) (lf 136905372803273) (lf 3424579)))) (node (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 15906218149) (lf 138552827412566) (lf 15906218149) (lf 15906218149)) (lf 7969930299079227113608) (lf 7584194667)) (node (node (lf 29138736029715) (lf 12080021509) (lf 29138736029715) (lf 29138736029715)) (lf 31339772813337) (lf 121510599237829) (lf 141303419347153)) (node (node (lf 6241394717) (lf 12482723857) (lf 6241394717) (lf 6241394717)) (lf 106115557187765) (lf 9150593986187843141784) (lf 140203773386943)) (node (node (lf 96218610196643) (lf 131953475846196) (lf 96218610196643) (lf 96218610196643)) (lf 141300197695649) (lf 53332555735073) (lf 3424537))) (node (node (node (lf 581639) (lf 3473761) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 136354877866086) (lf 16040452267) (lf 16040452267)) (lf 128656552321218) (lf 139104396091597)) (node (node (lf 47832447000599) (lf 16644087928) (lf 47832447000599) (lf 47832447000599)) (lf 66524279021593) (lf 122609976533143) (lf 138555109834932)) (node (node (lf 2214846487) (lf 16107044881) (lf 2214846487) (lf 2214846487)) (lf 9298023808194401697948) (lf 53332555817045) (lf 141304358772929)) (node (node (lf 10920724719606218145800) (lf 139650191573046) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1613893) (lf 9445746397716005191840) (lf 3162411))) (node (node (node (lf 9887797121271134814212) (lf 3391851) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 106114751766697) (lf 14832738501) (lf 69826438291535)) (node (node (lf 84628054252196339615170568) (lf 12483354682) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614280857) (lf 66526426882073) (lf 141303956054201)) (node (node (lf 1008911880453062800) (lf 119856968712216) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 96114251527134608856825886) (lf 139103053766861) (lf 3195139)) (node (node (lf 8560118009301034107016) (lf 119859653066816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687883331) (lf 128108608413863) (lf 3473723))) (node (node (node (lf 401425) (lf 3416479) (lf 401425) (lf 401425)) (lf 846777897163456660) (lf 123709085556937) (lf 1144046262788341934)) (node (node (lf 7969822190145161560200) (lf 16107044871) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104466222637210) (lf 136904298930391) (lf 8389369917)) (node (node (lf 99517145063587) (lf 123156577386536) (lf 99517145063587) (lf 99517145063587)) (lf 35738356260897) (lf 53332690001951) (lf 3260685)) (node (node (lf 1053944578930204834) (lf 138551887888456) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12101460473106039095304) (lf 1117024664621465800) (lf 3375433)))) (node (node (node (node (lf 73733) (lf 3424599) (lf 73733) (lf 73733)) (node (lf 3288719399) (lf 131956025983066) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443753096) (lf 7315742765)) (node (node (lf 86321931657363) (lf 12483338298) (lf 86321931657363) (lf 86321931657363)) (lf 66524816023607) (lf 14295802005) (lf 9445818464107210014928)) (node (node (lf 85837127663781805736280084) (lf 13422362641) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103916399665325) (lf 6376087579) (lf 1153061708313116862)) (node (node (lf 127005875314855) (lf 102266795671606) (lf 127005875314855) (lf 127005875314855)) (lf 9445602264933595545760) (lf 12986944728738332016672) (lf 3162395))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715651750) (lf 136355146301546) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436448837) (lf 1080994218401956012)) (node (node (lf 84022336846697872777953286) (lf 17046741118) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136901614297269) (lf 999917878962077846) (lf 8120893496)) (node (node (lf 6375596055) (lf 16912449553) (lf 6375596055) (lf 6375596055)) (lf 1564735) (lf 51133398294557) (lf 141304224686273)) (node (node (lf 128105521160359) (lf 117660227125306) (lf 128105521160359) (lf 128105521160359)) (lf 112713432342723) (lf 7315431461) (lf 3391797))) (node (node (node (lf 1286277) (lf 3342703) (lf 1286277) (lf 1286277)) (lf 7084346957107568115856) (lf 5436465223) (lf 140203907735787)) (node (node (lf 101715094462613) (lf 13422878792) (lf 101715094462613) (lf 101715094462613)) (lf 136901614182553) (lf 66526426865737) (lf 1024107)) (node (node (lf 2886000675) (lf 131951596797976) (lf 2886000675) (lf 2886000675)) (lf 106115691372719) (lf 139103322218653) (lf 3416479)) (node (node (lf 10994736881380318609451) (lf 131954281152576) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 118210990497987) (lf 1071984270166769830) (lf 3350935))) (node (node (node (lf 1450129) (lf 3539325) (lf 1450129) (lf 1450129)) (lf 1396146674501730326) (lf 1008921229187940496) (lf 62129856946225)) (node (node (lf 10404224882845128286226) (lf 16912449543) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1548349) (lf 136903762043033) (lf 17249050813)) (node (node (lf 810740302977712260) (lf 138549740404776) (lf 810740302977712260) (lf 810740302977712260)) (lf 11806208975238779568160) (lf 69825364418639) (lf 3211535)) (node (node (lf 7315267629) (lf 123159530176596) (lf 7315267629) (lf 7315267629)) (lf 110514274869385) (lf 1117024664621220008) (lf 3490121))))) (node (node (node (node (node (lf 1204357) (lf 3440973) (lf 1204357) (lf 1204357)) (node (lf 11611234469) (lf 138552693194836) (lf 11611234469) (lf 11611234469)) (lf 128106595147913) (lf 131407411765419)) (node (node (lf 1812127763) (lf 3539327) (lf 1812127763) (lf 1812127763)) (lf 104465954168982) (lf 48933972254741) (lf 1657386792661942320)) (node (node (lf 120409073868947) (lf 10201735192) (lf 120409073868947) (lf 120409073868947)) (lf 35738221977645) (lf 136903762026649) (lf 1153060608667254972)) (node (node (lf 56627600613411) (lf 109963242962996) (lf 56627600613411) (lf 56627600613411)) (lf 106115691389089) (lf 140202699612375) (lf 3391763))) (node (node (node (lf 1220741) (lf 3391835) (lf 1220741) (lf 1220741)) (node (lf 7449600047) (lf 128657893703776) (lf 7449600047) (lf 7449600047)) (lf 12175328513094859710530) (lf 8389500973)) (node (node (lf 117108525703317) (lf 14362386518) (lf 117108525703317) (lf 117108525703317)) (lf 66524816023605) (lf 1540282755513507910) (lf 9445818463007429755056)) (node (node (lf 10805813397) (lf 14362484822) (lf 10805813397) (lf 10805813397)) (lf 106115557138605) (lf 122610245001371) (lf 141304359002337)) (node (node (lf 6715398561535624495238) (lf 119858981978166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5033730115) (lf 141302345490593) (lf 3309863))) (node (node (node (lf 79791760605864921497911300) (lf 3539301) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62126769446953) (lf 139654083887216) (lf 62126769446953) (lf 62126769446953)) (lf 14027432139) (lf 69826572574827)) (node (node (lf 118209782145171) (lf 11274616839) (lf 118209782145171) (lf 118209782145171)) (lf 136901614297257) (lf 66526426882133) (lf 17249018073)) (node (node (lf 53330676293657) (lf 98966247473176) (lf 53330676293657) (lf 53330676293657)) (lf 35738356211759) (lf 123709890978005) (lf 141303419248833)) (node (node (lf 128105521225897) (lf 131953878499386) (lf 128105521225897) (lf 128105521225897)) (lf 918844288368394372) (lf 1892455) (lf 3359031))) (node (node (node (lf 918828892453732484) (lf 3482023) (lf 918828892453732484) (lf 918828892453732484)) (lf 31339638464533) (lf 1712209) (lf 140203773485287)) (node (node (lf 119309428007063) (lf 14630469639) (lf 119309428007063) (lf 119309428007063)) (lf 1531963) (lf 66526963769369) (lf 1040443)) (node (node (lf 93469629776035) (lf 100066832859176) (lf 93469629776035) (lf 93469629776035)) (lf 140200551866543) (lf 1826911) (lf 3383707)) (node (node (lf 129205167038635) (lf 117661166649416) (lf 129205167038635) (lf 129205167038635)) (lf 1035937878814244998) (lf 136904835915977) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 12685025453) (lf 128657222615126) (lf 12685025453) (lf 12685025453)) (lf 128107668971721) (lf 129758144315562)) (node (node (lf 10403111059) (lf 1187973) (lf 10403111059) (lf 10403111059)) (lf 1515577) (lf 1531272257522401300) (lf 132507192074449)) (node (node (lf 1946378261) (lf 12080783412) (lf 1946378261) (lf 1946378261)) (lf 68723570810925) (lf 136903761928345) (lf 141304358887647)) (node (node (lf 56628540137507) (lf 123157382692916) (lf 56628540137507) (lf 56628540137507)) (lf 141300197728441) (lf 1843297) (lf 3227927))) (node (node (node (lf 73735) (lf 3375457) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 139653010145376) (lf 16040468655) (lf 16040468655)) (lf 129207314784459) (lf 132507057873069)) (node (node (lf 1237015) (lf 15704563818) (lf 1237015) (lf 1237015)) (lf 35737953443865) (lf 12617996333166656798742) (lf 2072789)) (node (node (lf 14832345237) (lf 15033573472) (lf 14832345237) (lf 14832345237)) (lf 139101174472861) (lf 120960977551514) (lf 141304358969537)) (node (node (lf 1384489) (lf 131953610063926) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 141302345375905) (lf 3457321))) (node (node (node (lf 7379454313395251101828) (lf 3457383) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751783081) (lf 14027432133) (lf 69826572574799)) (node (node (lf 963870385950048390) (lf 12214255623) (lf 963870385950048390) (lf 963870385950048390)) (lf 136902151184565) (lf 53332287348761) (lf 16711884985)) (node (node (lf 123708011454617) (lf 109961363914776) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956063) (lf 121510733455565) (lf 9482761497348356702400)) (node (node (lf 8560081976655523119240) (lf 109964048269376) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1630279) (lf 196819494158374) (lf 3506487))) (node (node (node (lf 11678122118) (lf 3219847) (lf 11678122118) (lf 11678122118)) (lf 1387141674136010772) (lf 62128917192777) (lf 1144046262788374758)) (node (node (lf 7969822190145161576596) (lf 15435874311) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015911211163) (lf 136903762043093) (lf 13946306041454304903226)) (node (node (lf 3557105701) (lf 116559507521576) (lf 3557105701) (lf 3557105701)) (lf 1144019871287656622) (lf 53332690034719) (lf 3178765)) (node (node (lf 129205167022243) (lf 128656283091016) (lf 129205167022243) (lf 129205167022243)) (lf 48933703852101) (lf 136905372803241) (lf 3457347)))) (node (node (node (node (lf 1597603) (lf 3539285) (lf 1597603) (lf 1597603)) (node (lf 15906349229) (lf 139652339056726) (lf 15906349229) (lf 15906349229)) (lf 8560226109437932765320) (lf 68727060930667)) (node (node (lf 46732801122323) (lf 12080685108) (lf 46732801122323) (lf 46732801122323)) (lf 66524279136309) (lf 14832836821) (lf 141303419347121)) (node (node (lf 4093878293) (lf 12483436602) (lf 4093878293) (lf 4093878293)) (lf 106115557187757) (lf 9150593986187708924056) (lf 140754603065566)) (node (node (lf 100616656707747) (lf 136351522422836) (lf 100616656707747) (lf 100616656707747)) (lf 141300197630113) (lf 12986944728738600517712) (lf 3473689))) (node (node (node (lf 1122439) (lf 3490145) (lf 1122439) (lf 1122439)) (node (lf 12819226791) (lf 138553901154406) (lf 12819226791) (lf 12819226791)) (lf 128657491845314) (lf 139104396091565)) (node (node (lf 30238650327059) (lf 16912449541) (lf 30238650327059) (lf 30238650327059)) (lf 106115288719541) (lf 122060287959238) (lf 2039929)) (node (node (lf 6375612447) (lf 16107315312) (lf 6375612447) (lf 6375612447)) (lf 9298023808194401632412) (lf 68725987057755) (lf 141304224751841)) (node (node (lf 10920724719606218129416) (lf 105565599039546) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5704818755) (lf 9445746397716005126304) (lf 3195179))) (node (node (node (lf 1286289) (lf 3506539) (lf 1286289) (lf 1286289)) (lf 132503030833321) (lf 15906480325) (lf 69826438291503)) (node (node (lf 84628054252200188107210760) (lf 12885426183) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288604825) (lf 53332287332425) (lf 136904835801273)) (node (node (lf 1008911880453030032) (lf 123155503644696) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 106115691405495) (lf 139103053766813) (lf 3219847)) (node (node (lf 1400875) (lf 123158187999296) (lf 1400875) (lf 1400875)) (lf 56630687948871) (lf 130857454854342) (lf 3178813))) (node (node (node (lf 663569) (lf 3441021) (lf 663569) (lf 663569)) (lf 1499191) (lf 132505178579145) (lf 1144045712696983726)) (node (node (lf 1269787) (lf 16107233392) (lf 1269787) (lf 1269787)) (lf 855787295844155546) (lf 123709622509721) (lf 1711436585126035516)) (node (node (lf 99517413531813) (lf 128654135607336) (lf 99517413531813) (lf 99517413531813)) (lf 35738356162593) (lf 69825498701903) (lf 3293453)) (node (node (lf 3020251173) (lf 139651399532616) (lf 3020251173) (lf 3020251173)) (lf 12101460473106039078920) (lf 1117024664621465768) (lf 3408201)))) (node (node (node (node (lf 172037) (lf 3473751) (lf 172037) (lf 172037)) (node (lf 7449485359) (lf 136354072559706) (lf 7449485359) (lf 7449485359)) (lf 1663051) (lf 8389533805)) (node (node (lf 99516071190675) (lf 12885991488) (lf 99516071190675) (lf 99516071190675)) (lf 66524279136297) (lf 990910679573102740) (lf 9445818464107210014896)) (node (node (lf 10805813403) (lf 13422960712) (lf 10805813403) (lf 10805813403)) (lf 103916399665309) (lf 12765570287955624935450) (lf 1153061708313116862)) (node (node (lf 100617059360931) (lf 105565330604086) (lf 100617059360931) (lf 100617059360931)) (lf 9445602264933595480224) (lf 12986944727638820388896) (lf 3490077))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 138554169589866) (lf 1450033) (lf 1450033)) (lf 6241787981) (lf 1135037413930401964)) (node (node (lf 84023517438318590189256710) (lf 1105937) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115288719529) (lf 122060220711062) (lf 8120893496)) (node (node (lf 1318945) (lf 16912621692) (lf 1318945) (lf 1318945)) (lf 35738356244535) (lf 53332555767885) (lf 141304224555201)) (node (node (lf 128104984289445) (lf 119859250413626) (lf 128104984289445) (lf 128104984289445)) (lf 117111478853827) (lf 23891640388) (lf 3424565))) (node (node (node (lf 1417349) (lf 3375473) (lf 1417349) (lf 1417349)) (lf 8855234388183685070992) (lf 5302214727) (lf 132507192090799)) (node (node (lf 119307280507029) (lf 14227767303) (lf 119307280507029) (lf 119307280507029)) (lf 7084382990303170461848) (lf 48933972287513) (lf 1024091)) (node (node (lf 1306066984232058915) (lf 136349643374616) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 140200686117047) (lf 8265136760400524181660) (lf 3449251)) (node (node (lf 102816082665643) (lf 136352327729216) (lf 102816082665643) (lf 102816082665643)) (lf 127007083520195) (lf 130857387475110) (lf 3375425))) (node (node (node (lf 1712273) (lf 3383707) (lf 1712273) (lf 1712273)) (lf 11437260579666835849238) (lf 1080978823225868432) (lf 62129856716849)) (node (node (lf 10404368998033204142098) (lf 16912539772) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738222026805) (lf 123709622493385) (lf 141304224653533)) (node (node (lf 810742502000967812) (lf 139649252048936) (lf 810742502000967812) (lf 810742502000967812)) (lf 11806208975238511067168) (lf 69825364418591) (lf 3244303)) (node (node (lf 4094009381) (lf 126458065109076) (lf 4094009381) (lf 4094009381)) (lf 119311039013063) (lf 1925227) (lf 3539273))))) (node (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 12684992683) (lf 139652204838996) (lf 12684992683) (lf 12684992683)) (lf 128107132035269) (lf 130857723322570)) (node (node (lf 1234000593027235859) (lf 1089543) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 101167352037526) (lf 51132995510293) (lf 1657386792527724592)) (node (node (lf 102265051635858) (lf 11274616849) (lf 102265051635858) (lf 102265051635858)) (lf 35738221977629) (lf 136904298930377) (lf 2089087)) (node (node (lf 56628003282983) (lf 116560312827956) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744825) (lf 123160269373654) (lf 3522835))) (node (node (node (lf 1351813) (lf 3440987) (lf 1351813) (lf 1351813)) (node (lf 11879702699) (lf 131956428636256) (lf 11879702699) (lf 11879702699)) (lf 12175328519692063703115) (lf 110016824881924623630434348)) (node (node (lf 117110136316053) (lf 14630821978) (lf 117110136316053) (lf 117110136316053)) (lf 31339638497305) (lf 12617996333166656798742) (lf 2072825)) (node (node (lf 12684894365) (lf 14630469649) (lf 12684894365) (lf 12684894365)) (lf 106115557138589) (lf 122060556427466) (lf 141304359002305)) (node (node (lf 8486285992611741450374) (lf 123157516910646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5033746499) (lf 141302345474265) (lf 3375401))) (node (node (node (lf 110512261243017) (lf 3359079) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524526761) (lf 138555109113976) (lf 97318524526761) (lf 97318524526761)) (lf 13758980293) (lf 69826572574823)) (node (node (lf 819738705199775878) (lf 11275395112) (lf 819738705199775878) (lf 819738705199775878)) (lf 136901614297241) (lf 48934106603545) (lf 17249018041)) (node (node (lf 87045020344130017658339344) (lf 100065759117336) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356211743) (lf 123709890977997) (lf 9482770506747171700928)) (node (node (lf 128104984289417) (lf 136351925076026) (lf 128104984289417) (lf 128104984289417)) (lf 954873085387358340) (lf 61029808136231) (lf 3408183))) (node (node (node (lf 9961593105864873607174) (lf 3252619) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1387141674337476644) (lf 62128917192783) (lf 131407411994799)) (node (node (lf 101715631349897) (lf 14630838362) (lf 101715631349897) (lf 101715631349897)) (lf 11584834534455803985946) (lf 66526426767385) (lf 876635)) (node (node (lf 1351717) (lf 102265856147496) (lf 1351717) (lf 1351717)) (lf 140200551833775) (lf 53332690034775) (lf 3178761)) (node (node (lf 102816082649251) (lf 119860189937736) (lf 102816082649251) (lf 102816082649251)) (lf 1035945575462789254) (lf 136904835915945) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 15906250925) (lf 131955757547606) (lf 15906250925) (lf 15906250925)) (lf 119311039013001) (lf 130857655943338)) (node (node (lf 84672462880915) (lf 10201636888) (lf 84672462880915) (lf 84672462880915)) (lf 35737953558581) (lf 1531274456545656852) (lf 141303419347177)) (node (node (lf 2214830101) (lf 12214255633) (lf 2214830101) (lf 2214830101)) (lf 68723570810909) (lf 9150593986187843240136) (lf 141304358887615)) (node (node (lf 56628540203047) (lf 126455917625396) (lf 56628540203047) (lf 56628540203047)) (lf 106115557105825) (lf 53332690051153) (lf 3375385))) (node (node (node (lf 188423) (lf 3408225) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 128658296356966) (lf 11745452199) (lf 11745452199)) (lf 129207314768067) (lf 139104127639757)) (node (node (lf 47830433718291) (lf 16107217008) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023593) (lf 1540282755446259734) (lf 2072757)) (node (node (lf 14832607389) (lf 15436226662) (lf 14832607389) (lf 14832607389)) (lf 7084401006900703232156) (lf 122060489179290) (lf 141304358904033)) (node (node (lf 10920724719606218145828) (lf 136351656640566) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 13624729795) (lf 9445746397716005191888) (lf 3506473))) (node (node (node (lf 630813) (lf 3506535) (lf 630813) (lf 630813)) (lf 132503030849705) (lf 14832771277) (lf 69826572574767)) (node (node (lf 1253401) (lf 12214919222) (lf 1253401) (lf 1253401)) (lf 101716973658265) (lf 66526426882121) (lf 141303956185305)) (node (node (lf 864779649611399312) (lf 116558433779736) (lf 864779649611399312) (lf 864779649611399312)) (lf 69823216705591) (lf 139103053766869) (lf 3162371)) (node (node (lf 8560118005452542083208) (lf 116561118134336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687899719) (lf 131407277777095) (lf 3522871))) (node (node (node (lf 139273) (lf 3277179) (lf 139273) (lf 139273)) (lf 11363464596172608667668) (lf 101553310987325458780586000) (lf 1080995317913796782)) (node (node (lf 7969822186296669536392) (lf 15436144742) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855787295844155546) (lf 119311441764505) (lf 2072701)) (node (node (lf 3557138469) (lf 117659019165736) (lf 3557138469) (lf 3557138469)) (lf 1581121) (lf 53332690001999) (lf 3195149)) (node (node (lf 837765199746654370) (lf 131954818023496) (lf 837765199746654370) (lf 837765199746654370)) (lf 12101460473106039095364) (lf 132506789159081) (lf 3490115)))) (node (node (node (node (lf 873787397950718084) (lf 3359063) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8707709976289488486564) (lf 123159932829786) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262138234951729288) (lf 8389501035)) (node (node (lf 46732801155093) (lf 12214902838) (lf 46732801155093) (lf 46732801155093)) (lf 35737953558569) (lf 14564368581) (lf 141303419314385)) (node (node (lf 6241361941) (lf 12885426193) (lf 6241361941) (lf 6241361941)) (lf 106115557187741) (lf 1794139) (lf 140754603065534)) (node (node (lf 100617059377319) (lf 138550545711156) (lf 100617059377319) (lf 100617059377319)) (lf 7121298999747529801888) (lf 12986944728738600517664) (lf 3490073))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 139653412798566) (lf 16040452263) (lf 16040452263)) (lf 1679437) (lf 1135039063399416012)) (node (node (lf 47832446984211) (lf 16912523388) (lf 47832446984211) (lf 47832446984211)) (lf 101717107974313) (lf 122060287959190) (lf 991320)) (node (node (lf 2080595991) (lf 16643981329) (lf 2080595991) (lf 2080595991)) (lf 9298010295745849426076) (lf 51133398294605) (lf 141304224751809)) (node (node (lf 97318121824421) (lf 109963645616186) (lf 97318121824421) (lf 97318121824421)) (lf 5704851525) (lf 9445746397715736690848) (lf 3309867))) (node (node (node (lf 1417361) (lf 3342701) (lf 1417361) (lf 1417361)) (lf 132504104607917) (lf 15906611405) (lf 110621361574202983892762670)) (node (node (lf 84628054252200188107194376) (lf 12886007872) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136902151184553) (lf 66526963769429) (lf 1153058409375531192)) (node (node (lf 2617548835) (lf 126454038577176) (lf 2617548835) (lf 2617548835)) (lf 106115691405487) (lf 139103322218709) (lf 3227907)) (node (node (lf 10994520702001000833058) (lf 126456722931776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 98530627489893313900199942) (lf 130857454854310) (lf 3277117))) (node (node (node (lf 1187977) (lf 3473789) (lf 1187977) (lf 1187977)) (lf 1396149973103861798) (lf 132506252353741) (lf 1974385)) (node (node (lf 50029725442067) (lf 16643981319) (lf 50029725442067) (lf 50029725442067)) (lf 103366643761306) (lf 136903762043081) (lf 17249050861)) (node (node (lf 6641602578041397330052) (lf 131952670539816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738221944865) (lf 69825498701855) (lf 3326221)) (node (node (lf 3288703013) (lf 117661971955796) (lf 3288703013) (lf 3288703013)) (lf 114912455614661) (lf 1080992019110232232) (lf 3424585)))) (node (node (node (node (lf 303109) (lf 3490135) (lf 303109) (lf 303109)) (node (lf 3154468903) (lf 138553095848026) (lf 3154468903) (lf 3154468903)) (lf 50032947060803) (lf 7584194637)) (node (node (lf 117108257235091) (lf 13422862408) (lf 117108257235091) (lf 117108257235091)) (lf 66524279136281) (lf 1761367) (lf 8892402629997261095088)) (node (node (lf 10537361557) (lf 14227767313) (lf 10537361557) (lf 10537361557)) (lf 139100906021045) (lf 122610379350219) (lf 140203706269886)) (node (node (lf 127005338427555) (lf 109963377180726) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933327044768) (lf 141302345490653) (lf 3277089))) (node (node (node (lf 40134926082057) (lf 3424613) (lf 40134926082057) (lf 40134926082057)) (node (lf 62126769446959) (lf 139653681234026) (lf 62126769446959) (lf 62126769446959)) (lf 7315529805) (lf 1135039063399170220)) (node (node (lf 100615582834835) (lf 1187975) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719513) (lf 1777753) (lf 8120893496)) (node (node (lf 53328528793625) (lf 17046683665) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244527) (lf 68725987057749) (lf 141303956250849)) (node (node (lf 101716168319113) (lf 123157785346106) (lf 101716168319113) (lf 101716168319113)) (lf 117111747289283) (lf 23891640356) (lf 3473717))) (node (node (node (lf 1417373) (lf 3408241) (lf 1417373) (lf 1417373)) (lf 8855301943827497320592) (lf 6375989323) (lf 140203907735783)) (node (node (lf 101715631349911) (lf 14228185172) (lf 101715631349911) (lf 101715631349911)) (lf 9150449853405433594024) (lf 66526426865689) (lf 1024059)) (node (node (lf 11208532131) (lf 138548666662936) (lf 11208532131) (lf 11208532131)) (lf 140200686117039) (lf 9298167940976811278492) (lf 3482023)) (node (node (lf 129204361732267) (lf 138551351017536) (lf 129204361732267) (lf 129204361732267)) (lf 127008023060679) (lf 136905372803303) (lf 3408193))) (node (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (lf 105015777091735) (lf 1080987069898653840) (lf 62129722499121)) (node (node (lf 102814874558611) (lf 17046683655) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026797) (lf 136904298930389) (lf 16980484317)) (node (node (lf 810742502202318980) (lf 100067638165556) (lf 810742502202318980) (lf 810742502202318980)) (lf 11806208974138999439392) (lf 123710025195735) (lf 3260687)) (node (node (lf 7315234853) (lf 128657088397396) (lf 7315234853) (lf 7315234853)) (lf 128107132035271) (lf 13355938164705535279146) (lf 3162443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x280c50884c11451 0x135c2628a0a949b 0x27dc26589fa949f 0x260a526ca4d149e) (w 0x25fa527c2950536 0x2946527899d054a 0x294e26584cf13d1 0x294c50584e113c9)) (q (w 0x2956152899c94a7 0x12e235fc29b0d7d 0xeb43034a578186 0x296e3ae887494b3) (w 0x1dea52ec77b00cd 0xc033875310da 0x29860c6818f14bf 0x2752531c6f90e31))) (q (q (w 0x28a439386b9054a 0x2996357898d0d4e 0x299e318862f00c9 0x1d941e788470b91) (w 0x29ae10482f094d3 0x1c52536c29b0d71 0x21f43e24a6f8e42 0x1d3c435876c94e3)) (q (w 0x29d60018a7380a6 0xa53bc42f0c19 0x190c2e5474f8e9e 0x29ee15286b894f3) (w 0x1d543b74a7d931a 0x1dbe3bd875580a6 0x1923bdc66900d9 0x28ac50b8321085a)))) (q (q (q (w 0x24b445486d90dc6 0x2a0611c806c94ff 0x28b2541c92d11d6 0x1b43718a8586ca) (w 0x24b4475842f142e 0x1b743538a2a950f 0x8d40b24a89942e 0x19403682131517)) (q (w 0x2a1c00b8a890206 0x2a0c304860f0896 0x22a4475892d05e2 0x269c53689d4950f) (w 0xbc41b183591513 0x28a450b86e3145a 0x1b645424a87950e 0x18245338a2b00da))) (q (q (w 0x2a1c08182f11506 0x2a1649688eb1152 0x2a0c5158a670c11 0x3fc50b82f10dba) (w 0x24b44548a85020a 0x854225806481ff 0x1832541c6090c1e 0x1b6453f8a2b14ce)) (q (w 0x484541877b145a 0x24b447588a901fe 0x299c19182f681ff 0xc8c53f4a858c1a) (w 0x2a1417b86d91456 0x24b445486d91456 0xc8c5334a7f81fe 0x2a1e1b282f8950b))))) (q (q (q (q (w 0x29fc51680ff00da 0x19207fc8eb125a 0x5bc5394a7f8aa6 0x1d944054a738006) (w 0x1d6c3dd8268951b 0x1a9c53d8a28951f 0xc6418f89d5131a 0x24b4475806c9523)) (q (w 0x3fe07f81eb1527 0x181a54ac6f90e29 0x2a3440b4a9788ae 0x2a660c48276951b) (w 0x210254dc0b304f1 0x4142944a9d8ebe 0x2a8609782f2953f 0x1f2c551c8651099))) (q (q (w 0x2e405b8a60954b 0x2aa63918714954f 0xbd2555c36500d9 0x8cc0364aad83ba) (w 0x2abe49688eb05e2 0x1b6c515831f14f9 0x28a455780ff144a 0x1c6439389d50e42)) (q (w 0x1b8451686db1456 0x23ac55580ff144a 0x28943708a2d125a 0x2a441784a7d81fe) (w 0x23ac496806d0466 0x1b845168a7d0e26 0x3fc51286db1456 0x211c43e87a694fb)))) (q (q (q (w 0x6240b685cb035e 0x14b2548c28f048a 0x299438b4aab8896 0xd9453e86db1456) (w 0x28b4475892d00da 0x3fe07f8a250dc2 0x183a532c7290e29 0x19ac0364a7d83da)) (q (w 0x2ac627684b6955f 0x211a559c3b70b81 0xca41d04ab590fa 0x13c42c185b6956f) (w 0xad455b4ab98e66 0x129423185c8956f 0x1d843fd446387aa 0x2aee41e85c08ff7))) (q (q (w 0x1e8a3e8c7650fa1 0x1d6c55d47a390ce 0x2af62c284bc9577 0x170455fca9d0f7d) (w 0x2b0e439880c9583 0x20dc3e04ac58fea 0x9ac564c813158f 0x210443288109597)) (q (w 0x204a567c48d159b 0x1eec1354ad18ec2 0xcac0324ad390e6 0x1f0e3b187c295ab) (w 0x14ba56bc5450a51 0x9641d04ad9885e 0x2b7653887b895b7 0x1f143b287a70361)))))) (q (q (q (q (q (w 0x8400e848c95bf 0x21c6439887095c3 0x1eb2571c65f0e2d 0x2a8c2e547ad8ebe) (w 0x2b9e12c839e95cb 0xbca574c61d0b7d 0x21ac3cd4aeb8632 0x1f1443e87dc8f37)) (q (w 0x2bbe41b879695db 0x20f2578c63500c9 0x2bce3fa883d90e6 0x1eea57ac57f096d) (w 0x1f5418847bb90e6 0x2bde3dd87de8fab 0x20c257cc3cd0b91 0x2bee407859d0eba))) (q (q (w 0x1e4257ec23500d9 0xf7c2ea4aff8f76 0x2c0e0cd85d69603 0x172a582c3550509) (w 0x191c2e44b078c8e 0x2c2e52d880e9613 0x2bc252dca5b0f79 0x7c2e046338c66)) (q (w 0x21a43d54af18042 0x1ec63b187b08f57 0xfd2586c10505f1 0x21cc41745938b26) (w 0x2bec2484b0f901a 0x211c43e87f295f7 0x19c3ac87829623 0x1e0e1648ada8eb3)))) (q (q (q (w 0x1f6256dc3cf0b91 0x20ea3ecc77f10b2 0x9140da4b13956a 0x2c5e43e8816962b) (w 0x20ea58cc8691035 0x196c5324b1b90fa 0x170c378848e963b 0x1aa435388a1116a)) (q (w 0x2104010801f003a 0x1d8440987bf0ebe 0x21042e045c38f82 0x123a378c8110ebe) (w 0x9b4379875f1022 0x170c45088b51082 0x224c35486a715e2 0x8400f801d0d56))) (q (q (w 0x6042eb45c39162 0x1d7e0c082768de7 0x1fe23b0c3cd0bb9 0x65414347f990ca) (w 0x22860c981ce9083 0x1ada578c4d70d6d 0x12fc35b4b1f898a 0x2c8e14686b89643)) (q (w 0x1ada592c2950d79 0xa9435d4b278996 0x2cae12c83989653 0x175a596c4cf0d6d) (w 0x14242db4b2f8bc2 0xb540a680f09663 0x2cd61ae87189667 0xd7c38ec6630e39))))) (q (q (q (q (w 0x29fe2aa8a7e966f 0x2ce6153803f01ad 0x16403e863d0d49 0x13cc2db405780ae) (w 0x1e403e8925125a 0x2cf622983c89677 0x1c621e1c4530785 0x16ca59fc7151502)) (q (w 0xa0a5a0c14b0ab6 0x67c2eb4b43857a 0x2b525a3c661168b 0x66c0e84ad5865a) (w 0xccc02f83309693 0xeb422383c88663 0x1ffe43587fe8667 0x12225a5cabf0b7d))) (q (q (w 0xedc5a6c5bd159a 0x2d4604b8268969f 0xe7a5a9c3591229 0x12925aac91106ba) (w 0x1d443a74b57879e 0x1d4656785bc8e9f 0x122a5acc3b70b79 0x2d6448e4b5b812e)) (q (w 0x2d7e1ac839c96bb 0x24e25b0c2ab0d75 0x1b6c49e4b639642 0x25025b3c93116cb) (w 0x1e41ce87270dc2 0x2d4c4a04b6980f6 0x2d4e5b486e10dd2 0x2d9a5b4c16d1565)))) (q (q (q (w 0x14a5a9c93116a6 0x1ba448a476d8eda 0x2d9c4988b530632 0x246425f8b2896a7) (w 0x24e4357890d16a6 0x2d625a9cb670d4e 0xbf41bd4b678c26 0x2db604b848c96d7)) (q (w 0xa9414a8b551231 0xdf25b7c07b00f2 0x9e25b8c141068e 0xdfa5b9c3470172) (w 0x19a0fbc1fd03ee 0x21b43a941fd8ede 0x1dbe30985bc8ea7 0x2dd63e2887d0f1d))) (q (q (w 0x16f25bbc27901aa 0x186630c8b798772 0x1b025bdc1890b99 0xcf413c4b7d851a) (w 0x1a1a5c0c0b316ff 0x20fc2df4b8388da 0x1d8c3f2475d8eba 0x1f9615886bc8ec7)) (q (w 0x24ba5c2c4330a5d 0x4fc2cd4b8795b6 0x2e261628286827f 0x1ee25c5c6410e29) (w 0x159c2ca4b8d962e 0x2e461db8488971f 0x2e425c9c5810b69 0x141c2da891d0a62))))))) (q (q (q (q (q (q (w 0x12fc03e80790e56 0x2e5e1228682972b 0x25c2548b8d04d1 0x131435d4b998166) (w 0x2e7605984a89737 0x32406682b901e5 0x22fe03c8077117e 0x9aa5cfc6a71271)) (q (w 0x20b42cb4ba182da 0x24323b2c8170eca 0x9140d948178d56 0x2e960b685c09747) (w 0x24f258ac16d1629 0x2ea62a48ba78db2 0x16045d5c6d91281 0x24f42b18561175b))) (q (q (w 0x2ebe02c80550d4e 0x1e4146829f16a9 0x2c7c4924b5580f6 0x2ebe4908baf1272) (w 0xa3415880f11209 0x12225d8c07900ee 0xedc5d9c4a5151a 0x20dc3e64bb5879e)) (q (w 0x6342e54bb7903e 0x2eee35b89389773 0x1542b1857f0ac1 0x2ada5decbaf00b2) (w 0x1f9255bc07b00f2 0x30c0784bbf89be 0xa3415589051783 0x1aea5e1c07900ee)))) (q (q (q (w 0xafc0784bc589be 0x12142e04bc78186 0x2afc5594bc984d6 0x212a5e5c16d04ce) (w 0x21a43e4484b90d2 0x15fc37189288f93 0x16525e6c941175e 0x2f4626a8bcf88da)) (q (w 0x9aa5e9c1890b95 0x20345c84bd5812e 0x13545e8882f0eb6 0x203657889388eb7) (w 0x24b45e8c9210d4e 0x15725decbbd179a 0x2ebc5de85830b0a 0x1f125d7c05900aa))) (q (q (w 0x5b42df47c59636 0x1f9627287e49637 0x2ef634186410e2d 0x17225e6c4e10d6d) (w 0x1ab42af4bd78c86 0x160c02a80590b0a 0x5b4133455f975e 0x153c2ab858897b3)) (q (w 0x16264a08ba7175e 0x29c079455f8abe 0xa7c486890509de 0x1e403b828d052a) (w 0x2f76339860697b7 0x21725efc61d1269 0x155c2c34be190fa 0x2f8e2af8baf0a9e))))) (q (q (q (q (w 0x1844498865b0d41 0x1b7c48a4be58db6 0x20b658b882c97cf 0x1c5a02bc07b00ad) (w 0x1aa449c4be986c6 0x2fc05388be97d7 0xac45d88911120a 0x1b7449448bf8536)) (q (w 0x2f8e5f18bed927a 0x24744828503117d 0x132c5e687e50d76 0x2ebc5f18581125a) (w 0x1f962af89250b12 0x1f963f28a7b1219 0x2dbc2cf8b271259 0x24942c486b9051a))) (q (q (w 0x3ca2c4c90d0abe 0x134c48280a70596 0x1adc03c8077097e 0x24943f289190b12) (w 0x1bd22afcbaf0abe 0x157c5f545898c3a 0x18742de455f975e 0x1f9630985be8b3f)) (q (w 0x22fe00981051709 0x2ebe1d981670b81 0x2cd241ac8371069 0x1b8c4a04be38e4e) (w 0x219442685c897d7 0xf3c426c4a5103a 0x16424a855c97df 0x1b7449e4bf180aa)))) (q (q (q (w 0x2fd625f86ba97e7 0x24325aacb551231 0xaac48c8911156e 0x19a55bc2b1053e) (w 0x2a9c13b477d8efa 0x2edc13c4bf784f2 0x2cc14c8b9d0692 0x2e1c3328b5297f3)) (q (w 0x211c5f587150c82 0xedc244880b10fa 0x13fc2838921123a 0x157c2988b211272) (w 0x2fc42d384bf1252 0x204c5638268970f 0x241455b8bf49027 0x13a427a89390ac2))) (q (q (w 0x169c5c389251676 0x15402c8bf10b1a 0x1c942db4ac78abe 0x2fc626d86b6970f) (w 0xf3c5fac46d07dd 0x2ff6432886297f7 0x2ffe5ed8bc31221 0x2f3a600c6410c0d)) (q (w 0x1ab45f64bcf8992 0x300e551881c97db 0x3016391865f0e29 0x15742b08b8717d5) (w 0x1644948ac717da 0x157c03e807900aa 0x153c57889208ac3 0x2b1e2b08549125a)))))) (q (q (q (q (q (w 0x16da5c3c08d05e5 0xa6c2b189190e66 0x1e402a805917b6 0x250435c855f00fa) (w 0x2444563893d0db2 0x2f6e1db8490958f 0x1ada5e1cbc30d71 0x1ac44908beb89be)) (q (w 0x30c4828bc3121a 0x2b1e2af8ac7096e 0x2b1a5acc61d16b1 0x199438a4ac79642) (w 0x241406189109787 0x4c0468b8497db 0x1f3e3f387ce970b 0x1fda563cac71249))) (q (q (w 0x1aa42b147f790d2 0x24e402a8059180f 0x1cac5d54c09958e 0x30242c68b3b1817) (w 0x24f456389390abe 0x1e4e43487929677 0x2b1c49c86a71675 0x2bce57985bc958f)) (q (w 0x2d9241fc869107d 0x16f2498c9310d4e 0x1cac5e14b3b959a 0x203e434880e96cb) (w 0x15845b28ba91281 0x301a498c55f1262 0x15402c89310d4e 0x2474534880a9263)))) (q (q (q (w 0x1c542838b950c82 0x1f403c872b0b6e 0x158c5d586a91242 0x16435386a9127a) (w 0x24c4497855f00aa 0x9143434059958e 0xfbc5628488925f 0x11b41e78931876e)) (q (w 0x2d961b1828a94d3 0x1ada378c6f10911 0x152449c8b95949a 0x153c02c8ac7093e) (w 0xc141334ba98ac2 0xd643a64bc382d6 0x2482603c71f0e2a 0x2c4c2de4c09963e))) (q (q (w 0xeb42194b138b92 0x303e1e78b12981b 0x1de2608cabf04cd 0x1ba44de477990d6) (w 0x305647c806c9827 0x305e0b68c111635 0x1bc260cc6e91419 0x2e4260dc16d076e)) (q (w 0x198c3514c1d89aa 0xd9438b4c1f849e 0x2bf2611c6631843 0x1ba44db4afd8072) (w 0x309e3758a18984b 0x2d361db84d51699 0xa5c614c33d04ed 0x198c5a9806c9857))))) (q (q (q (q (w 0x114423d4b538cb6 0x30be2608488985b 0xcbe0308063065d 0xe0e1c683830505) (w 0x15bc2cd845b0949 0x15642ad80649863 0x2cc26884aa9867 0x18402f863a986b)) (q (w 0x30e60cd8282986f 0x281461dc6d9140d 0x30fe39b872d187b 0x1b64620c6a71409) (w 0x18c31c4c43940e 0xc4c1cb46378c6e 0xbc40908a828c73 0x1b645024c4585f2))) (q (q (w 0x31262b884a8988f 0x312e3a284790d45 0x1b2626c5650951 0x2aa627c8df1242) (w 0x313a628c313062e 0x314e15e8283032e 0x1d0c62ac5f10dad 0x13444fd89e318af)) (q (w 0x1b5a62cc4bf099a 0x2f844234c5b987e 0x12a262ec68117c3 0x27fa40dc8691036) (w 0x4741794c5f8db6 0x27fc36d8a0498c3 0x253c0238b3298c7 0x27dc25f8a4d09a6)))) (q (q (q (w 0x4740a84c659406 0x17c427b8c5a98cf 0x1b744fc4c5b93ee 0x31ae2c2871e98d3) (w 0x1b744ff89f90ef6 0x281446f89210db6 0x27fa636c9f70e4e 0x1dec4fc8c6f8dce)) (q (w 0x1dee38b87190b0a 0x27dc46f892118da 0x31c614a86b898db 0x28143578c73930e) (w 0x316c5018c3b18eb 0x316e6368c531342 0xbc2636c3130d65 0x13dc36b4c7783da))) (q (q (w 0x1f641a94c798be2 0xd4e324864b00ce 0xbe23ecc18104f5 0x1ccc5ca4c7b845e) (w 0x31fe24f8b9498fb 0x190438f4c819406 0x1cb463e8a029907 0xbc263ecc5b093e)) (q (w 0x57c0be8211040a 0x253c02381d303a2 0x32164518c590d56 0x321e18c8b870199) (w 0x311a628c08918a1 0x314c62d849f190e 0x31f663e8a0711be 0x280c632cc650d6d)))))))) (q (q (q (q (q (q (q (w 0x31f462d849f187e 0x99c56e827a98fb 0x74c0e881670302 0x11c28680f0990f) (w 0x322e0b182f09913 0x5f2646c04701d1 0x47c0554c8f82c2 0x143436b4c918116)) (q (w 0x31441cd4c938be2 0x3204284814d01e6 0x324c0238c5b1146 0x324c5018c6518fa) (w 0x314663e8c5b093e 0x20dc0e587cd0fb1 0x35417c8797191e 0x321c283803d18ce))) (q (q (w 0x228c2f88c850dae 0xc5417d80b31242 0x261c149839f027a 0x26844a783990626) (w 0x134c35e479798a6 0xa4c3cb8a030fb3 0x31f41cc8313130e 0x268462d8c51129e)) (q (w 0x206c430479798a6 0x1c6432085650d06 0x187436c8a070e2e 0x31f462c86a7140a) (w 0x314c4d08c5b0166 0x206e12c8a01047a 0x280c269829f0d79 0x31444a787971036)))) (q (q (q (w 0x1e5e62989a118b6 0xbc240dc1490735 0x7ac1784c5185f6 0xb5c35c8a0298b3) (w 0xa3cbc797051a 0x15fc25a47538ea6 0x237c490877a98b7 0x1a9c5028c3b187e)) (q (w 0x319643888188ef7 0x15941e783ed1099 0x211c43e885d0d02 0x1c643208b130b92) (w 0x1a9c502861d0e2e 0x280461d83ed879e 0x278c2f385ed13fa 0x28143bd89f70f2e))) (q (q (w 0x317a423cc3f0d4e 0x28141f689fd0cca 0x28021f6c7170d4e 0x1c5c36b83ed16a6) (w 0xb5c3cb89e311be 0x211c61f877b13ee 0x218c432883287db 0x28141f68c3a8ef7)) (q (w 0x114435143ed8d4e 0x16ac35248478d3a 0x14d629a89f88b57 0x1ccc42ecbcd13f5) (w 0xfb4501879713c6 0x14c415877490c7 0x218e4318c3a8eeb 0x218c502873d10b9))))) (q (q (q (q (w 0xfb4501879713c6 0xb245b0898690bb 0x218e16a894f09ce 0x9da5a9c4e716c1) (w 0x1b2112c2250446 0x24841898399049a 0x1c5a42ec85d11be 0x11942cd4c3f8cb6)) (q (w 0x160c38c4c5f8aca 0x280c42e8c7298fb 0x217662989a107da 0x2172629c5650e31) (w 0x280c3cb89e310c6 0x1de403343ed87da 0x1e5e0f282f08ef3 0x2176315862d00c9))) (q (q (w 0x8ea431c6e113fd 0x21cc4294c7383ba 0x1ef643487bc90a7 0x3ca642c6030a59) (w 0xa4c54d4c87808e 0xfb41ac8c3a992b 0x31d2620cc411877 0xfb41aa89a11876)) (q (w 0xe821f6cc411406 0x11c0784c3b8292 0x31d603183389883 0xdea64bc12f0ac6) (w 0x97a64cc1450546 0x13cc25a4c9b8406 0xcce0148332993b 0x3242606c4471819)))) (q (q (q (w 0x1e46334c91804a 0x5de013817698cf 0x5e20bdc02702f5 0x9c0be4179804e) (w 0xf2e01483ca82fb 0xf221e2c0290789 0xe40d343c98052 0x6ae01c81aa834f)) (q (w 0x5fa0a9c07902a5 0x1ec12f417f804e 0x33601b80cc84bf 0x6a20d2c0390349) (w 0xdc06541a98072 0x32601b80c88197 0x2a02063c037018d 0x1e40a84a818076))) (q (q (w 0x12e01a804a82a3 0x552024c0350091 0x1e40a7415580f2 0x98603d8260829f) (w 0x97212dc07b04b5 0x94055425d80f6 0x2a601280a88157 0x11fa23ec07d08f9)) (q (w 0x1f423d447f80fa 0x13601a804c88f7 0xf921e3c029078d 0xec1f343e58076) (w 0xf8e01d83e287cf 0x12021f4c03b07d1 0xa459e448180fa 0xf0e01483c2967b)))))) (q (q (q (q (q (w 0x326a616c07d1859 0x8146474c9b80f6 0x11600d8044991f 0x102238c07508e1) (w 0x6c02140418036 0x11be03a846e8087 0xf5a1ecc03307b1 0xc40c843d78066)) (q (w 0x2ee01780ba8323 0x2f20a3c071028d 0xec55740bd805e 0x327e2658b28955f) (w 0x2d025b7c28d16dd 0x1cc459b4b418e7a 0x322616d8c88966f 0x2b6a649c2db1925))) (q (q (w 0xec59f4ca18c86 0x328e1558bc4967f 0x2a9a530c03114c1 0x191c1a94aa7805e) (w 0xe3ab800286a7 0x14a3abc77300a5 0x1ddc02947718ee2 0x1dce3bf806680a7)) (q (w 0x21a033c78100cd 0x1e1404347778f0e 0x46e3ce811a810f 0xea20aec7a102b9) (w 0x1fbc1d4477f8fd2 0x1e163f583a88f03 0x110a1d4c7ed0751 0x21bc3764443900a)))) (q (q (q (w 0xea643283a88ddb 0x46a3c3c837103d 0x20dc3c0411b906e 0x1e663f387988f03) (w 0x208a3bbc7e70eed 0x21f43bf479d90fa 0x1e8643988248eff 0x572043c873010d)) (q (w 0x21a43c2415d90e6 0x1e2643587888f0b 0x1ed23d9c86b0f65 0x21b440047b590da) (w 0x1dae433876a8fcf 0xa3c6c8670f19 0x21643ab400390ce 0x1dce42c87728eaf))) (q (q (w 0x14a033c82b00cd 0xdc00b40538fb6 0xae0158016806f 0x5a01ac035002d) (w 0xec00b40398072 0x1ae03580168077 0x5a3edc8bd002d 0x234c00b47e991ce)) (q (w 0x1fb646380168fd7 0x5a3f7c8ef002d 0x232c00b48019186 0x207e46d8016900b) (w 0x5a411c8f1002d 0x23e400b48259202 0x20de47580169057 0x5a42cc8fd002d))))) (q (q (q (q (w 0x235c00b4865919e 0x21a646f801690cf 0x5a435c8e3002d 0x2c036401791ea) (w 0x36006806c8017 0x1b2007c00f00d9 0xb4022406d9112 0x1060168040808b)) (q (w 0x112021c02d0085 0x1bc020404580de 0x10e03780428083 0x122025c0230095) (w 0x8c02640498046 0x1be1138c9a809b 0xaa436c027191d 0x8c01a402b910e))) (q (q (w 0x1f6e44587da806b 0x2baa036c88d00d9 0x229c3f4486f86aa 0x1fae44d87ea8fd3) (w 0x1fba3f6c8910fd9 0x223c40047ef9156 0x201644a88049003 0x208a40fc89f103d)) (q (w 0x22ec4124823915a 0x20ae459882a904b 0x216241bc8a9106d 0x225c4324859916e) (w 0x219e44e886690cb 0x21aa434c8a310d1 0x22bc00b486b914a 0x21ce2618bb4802f)))) (q (q (q (w 0x9dc43ecaed06f1 0x222619e82970312 0xdfa0bbc20502ed 0x183a453c145055a) (w 0xec245bc6070412 0xa845ec48bd885e 0x154445b80649187 0x5840bb48c78a3e)) (q (w 0x181c45b863e82ef 0xec01c85dc9197 0x234e0308106919f 0x26344c484cb1329) (w 0x2844266895c91af 0x132c43544cd9452 0x13944a848db906e 0x1b7c4de48df8996))) (q (q (w 0x153446348e38dba 0x134c4aa48c78abe 0x251a473c8df1416 0x250a475c2ad052e) (w 0x23ae47589650532 0x1332026c0770099 0xf0420944cd91ce 0x257427189f091df)) (q (w 0x13944a648f19452 0x139c4aa48f593d2 0x23c647888f509c2 0x23d62548bb704f5) (w 0x1b7c47cc6d91395 0x1a2c347860691fb 0x187430b8a389203 0x2ed630b8a3e95d7))))))) (q (q (q (q (q (q (w 0x2ede36e86db1431 0x2f6601d80370971 0x323e36f86db1385 0x182264dc85d0c0d) (w 0x1772652c1ed10ba 0x8dc0b24ca7833e 0x1b6c4114ca98466 0x32b636d8a0c9957)) (q (w 0x32be235846703f9 0x182a658c1ed1889 0x1b8c4de4cb383be 0xbf44614cb58dca) (w 0x258c14a89649187 0xa74154897e996f 0x32e635c8cb7996e 0x32ee4b482a91305))) (q (q (w 0x32ec15782a512c5 0x14f41dc84889977 0x32fe3ab879e997b 0x2222660c6eb1441) (w 0x343f44889848a 0x24a6494800f0016 0x330e03a80710b35 0x9e2662c2a90d71)) (q (w 0xa841bc4cc7869e 0xa5c13b4cc9848a 0x130426489e29997 0x27ec26189e8999b) (w 0x2c3c2444ccd999a 0x28e423689ec999f 0x334e061828499a3 0x1aea66ac24506f1)))) (q (q (q (w 0x61452f4cd78552 0x30c25b4185830e 0x1ae266cc4ef14bf 0x14c42b4cdb9976) (w 0x2b455846278c4e 0x2ac626c8b5a90af 0x337623684e30b29 0x337e04b8acb1561)) (q (w 0x1d5256ecadd1185 0x1752670c5410a7a 0x11ac3404ce38cb2 0xfc1fa4ce58c3e) (w 0x3c005803899cf 0x33ae3568a0699d3 0x9a2676c6e51496 0x5041bd4cef8132))) (q (q (w 0x78c3044cf185fa 0x326457b826899e7 0x13042454cf5812e 0x33e626b86ba99ef) (w 0x1db467083b90921 0x6ba248c77914ba 0x33a210ec21d0446 0x204c24541a18342)) (q (w 0x278419e89b28447 0x33f617e8cf499f7 0x1b944be82a919f1 0x33fc3538a4899ff) (w 0x7ba676cced0dca 0x164c59c4cff82c6 0x136401f83b71722 0x2b443df87f9012e))))) (q (q (q (q (w 0x2ac22c9c7c115de 0x1b945254b9199c2 0x28b2676cced1a03 0x33b66768d038dca) (w 0x2662682c3df0bb9 0x33b66768d078dca 0x23f2684c0950915 0x12a2676cced05ca)) (q (w 0x30c0774d0b810a 0x343e35488dc9a1b 0x20aa688c4e516c1 0x343f64d13801a) (w 0x4dc04280fc9a2b 0x3f629f8534810b 0x201229ac4cb1429 0x2434005800f001a))) (q (q (w 0x345e222847a921b 0x243268cc0a10261 0x139435d4d1b86b6 0x293452f895c9a3b) (w 0x297268fc4bf09ae 0x22c0544d2199c2 0x6741414d23823e 0xc40b681b09a4b)) (q (w 0x68c2ee4d27805a 0x166c21e85969a53 0x51c3b9879e9a57 0x1e7e01f83f08ee7) (w 0x32fa64cc2fd1931 0x1654099814708d6 0x26424541478b2e 0xf12696c541197f)))) (q (q (q (w 0x1a0a697c3ab07f2 0xbf46644d318c42 0x181c37e85269993 0xf5e3f883d69a67) (w 0x34d63df8aa31611 0x33f2580c5e51601 0x2c5c3f94cfd8546 0x32be03a8cae9a6f)) (q (w 0x2f252dca5b04d1 0x4d42ce40818102 0x34dc1f740bd8b2a 0x34de3b58770826b) (w 0xf1269cc3cf07dd 0x297a69dc3ad088e 0x187c3434d3d89f2 0x350617e8cd49a7f))) (q (q (w 0x350e15482a113b9 0x16ca29bc5370911 0x10a6a2c5490afe 0x12aa6a3c7790ece) (w 0x16da6a4c033005e 0x2bd26a5c07900fa 0x15242948107011a 0x13d45e34d4d9682)) (q (w 0x157c2dc4d4f829a 0x157e6a5807900fa 0x1e403e8ac70b69 0x1d403986849a97) (w 0x354e33d81ae9aa3 0x2d423f2c16d0fc9 0x5342d94b518546 0x2163cd80849aab)))))) (q (q (q (q (q (w 0x7626abc7991041 0x35320acc15903ea 0x95c35041d98afe 0x353623b85b883eb) (w 0xda6acc14d01e5 0x291a6adc00d001e 0x11c20b4d5d8d72 0x24e04982689abf)) (q (w 0x35860cd82c5039d 0x192539c16914e5 0x14a4297812f0892 0x3400588369ac7) (w 0x3fc4df4d65925a 0xbc26b4c6df1acf 0x20f442f4d6b86c6 0x1d726b7cb971adb))) (q (q (w 0x56c0eb4d7182da 0xc04444415b843e 0x9dc09c8352843f 0x2ad453885cb04f6) (w 0x305c0c4883b0612 0x81c17c43539636 0x81c19c4d7385e6 0x2a3c3e34d7585f2)) (q (w 0x35de2638b5a951f 0xfa26bcc4790b71 0x11e420c4d7b8756 0x25c409848c9afb) (w 0x40c2964813898e 0x36062998ab09aff 0x106a6c1c6e7147d 0xdd413e4d858bd6)))) (q (q (q (w 0x1e643e781b301aa 0x30d440e88210f5a 0x62405983cf007e 0x6ce60185cc81ab) (w 0x17c31e427d8956 0x5bc2df4c0380c2 0x189418586f49b0f 0x3626372889a8c4b)) (q (w 0x13045ce8a8d1561 0x363636f889a9b17 0x5a6c7c6d91175 0xed453a4d918c3a) (w 0x1b9445d4d938772 0xd6439687189b2b 0x36662f283e29b2f 0x165a6cdc6650e2d))) (q (q (w 0x5145ad8d9d961e 0x333c5e74d9f8982 0x54c0794ccf876e 0x368e375889a9b43) (w 0xde26d2c6e31175 0x5b4122875d0fc2 0x2fe62638bf88ebb 0x204a5ccc4c71731)) (q (w 0x1b7c42c4813876e 0x36a63958d8e9b4f 0x2bd26d5c3091795 0x8c6864dad818e) (w 0x2e943f64daf804a 0x2400380050bda 0x74c114825e9b63 0x1740118027039e))))) (q (q (q (q (w 0x5b42c9826a9b67 0x940118da08b27 0x1b6442c4da180b6 0x1b26dbc8bb1b6b) (w 0x9640e94db98cc6 0x36f66d7886a9b77 0x36ea6dfc4790835 0xe7a6ddc023004e)) (q (w 0x1ae44154dc1829a 0x37161a482769b87 0x21646e3c6dd0fd1 0x372600280070012) (w 0x21626e5c1eb0c11 0xd6c1444dcd8dba 0x19ac0364dcf832e 0x374e2b38bce9ba3))) (q (q (w 0x1ccc6eac5810e31 0x93411d4dd786b2 0x46408a848a9bb3 0x44c087848a8233) (w 0x1222087c11906f6 0x1c52089c43b087a 0x4441bc41198e4a 0x15ec385411186fa)) (q (w 0xd04678443d8c9a 0x33c6116825c8c9b 0xd646edc31905e1 0x377e14e86b89bbb) (w 0x1ba442c8ddd0fd5 0x2400380050db6 0x1b41198669115a 0x378e46d86b69bc3)))) (q (q (q (w 0x1c9c6d3cda71135 0x2438f871506b2 0x36326f2c007000a 0x184437a4de786b2) (w 0x37a6178860905f6 0x16ca6f5c3d50b91 0x37846f24385870a 0x1c5c1af806c9bcb)) (q (w 0x1b26f6cde10e4e 0x246d34def83d6 0x108a6d3c005000e 0x149430743a5874a) (w 0x1b6c41181eb05f2 0x37846e4806d1b4e 0x246f688591bca 0x21646f38005000e))) (q (q (w 0x2400380051bda 0x940118d588847 0x2004409889e9ab3 0x13cc2858507114a) (w 0x204e0048007000a 0x21a26d3c2d91ab1 0x1400480070d5a 0x2cae39d8b2a9b93)) (q (w 0x1f5a6f0cc71112d 0x106a188c3110eae 0xa4011847909e2 0x379616a8d588faf) (w 0x379e178822f03e1 0x22546f6c6af1b69 0x2400380051bc2 0x36ea6f8c4231176))))))))) (q (q (q (q (q (q (q (q (w 0x17ac36b4dbb8bda 0x142c6d34df38e82 0x34c5ba827a9b4f 0x108e2118d8e9beb) (w 0x21622c9c0970b25 0x22cc2118df78d4e 0x2400380051be2 0x2f6e26e8bda8847)) (q (w 0x22bc3ebc5eb0fad 0x145ed881f0b12 0x2b4443a8009000e 0x25c13487c10f7a) (w 0x21641848897051e 0x1400380090d4e 0x1fa26f8c423113a 0x1a9c42c85391b5a))) (q (q (w 0x13cc35488a31be2 0x33c0048007000a 0x22ec39585b29b5b 0x3441a48531027a) (w 0x2b44577827916b6 0x15943dc87c114e2 0x131c4098b9904d2 0x21644518309012e)) (q (w 0x1c00286a70d52 0x108c44e828f0012 0x225c6d688a50166 0x2bbe35488689027) (w 0x25c29f84d90445 0x21645778b5b8612 0x1440988a90d4e 0x22741478009000e)))) (q (q (q (w 0x2ac2409c8970846 0x34444154dad9586 0x2400380051026 0x143568dcc9be3) (w 0x22b26fcc009000e 0x12fc5b048ad8dce 0x37e43f48545093a 0x204c4158029004a)) (q (w 0x22a40048007000a 0x2f144514df19be2 0xa3c409882b1be2 0x24211889d112e) (w 0x1272409c005000e 0x371a6f8c029004a 0x21646f88dc78a8a 0x1424185011b92))) (q (q (w 0x204c4478009000e 0x8c2f78dbe9bf3 0xa3c35d4dbf8052 0x225c6fdc423113a) (w 0x20ac6fc88a3098a 0x37e60048007000a 0x1b26fec2330e2d 0xcf45b54dff8466)) (q (w 0x1cbc38a4b6b851e 0x33be1838cee9c03 0x37e25b9c28f16e5 0x1c0028db50d4e) (w 0x19a40364e038012 0x208c3f485810e2a 0x1442c86db0dba 0x22ec3958009000e))))) (q (q (q (q (w 0x2a1a701cdf91c06 0x1a9c7014a8783d6 0x37844154df99bf2 0x1400480070d4e) (w 0x380e11c836c9bc3 0x1822702c1eb0c1d 0x37846da4e07845e 0x382600280070012)) (q (w 0x1c002872b1b85 0x2a0463e4e0b8012 0x223425a8e0b0e2a 0x223c27a8897051e) (w 0x160c211889d1026 0x37e44358e091176 0x22360028009000e 0x1fac1788dff0e3d))) (q (q (w 0x1c002833b067a 0x108c44e88970012 0x1f8466a80169bf3 0x9e441187c9163a) (w 0x1416d87ed0db6 0x225c1478009000e 0x22741848813111e 0x3ac0568dc30846)) (q (w 0x2400380051b42 0x225c14780250046 0x22744468813111e 0x1afc4154cd58846) (w 0x37e466a84bf09f6 0x1c00288590672 0x2274131805d0012 0x54c409888f112e)))) (q (q (q (w 0x3356211888d00b6 0x33526fcc6bb1055 0x34dc0204cd59bc2 0x382625984129bc3) (w 0x22b2705c1eb05f1 0x42437587eb150e 0x16143f4806d00b6 0x14004800719aa)) (q (w 0x33561828268915b 0x1c00286a71b69 0x22b445d8e0d8012 0x383c67c882a9c1f) (w 0xa3c0048007000a 0x227444b888d1152 0x1ab46da4e0f8846 0x22b445d8e0f10d2))) (q (q (w 0x22b60048007000a 0x13bc6dac15301d5 0x383e02d80250046 0x37ea708c6ad10b1) (w 0x1c002882b0996 0x229444688a90012 0xbca6fdc897115a 0x1ab43a64e1385f6)) (q (w 0x1dde04a87769c2b 0xbc270bc1990bb5 0x16c0a94e1986ca 0x1445680cc9c37) (w 0x3ac36680e8915b 0x223c0128023115a 0x22346fd8e1b1026 0x11b434248138846)))))) (q (q (q (q (q (w 0x122a456c245111b 0x1aac4594dfb8a72 0x204c44a86b91c37 0x225c14d8e1a9c3b) (w 0x204c44a8423113a 0x204e2638b9c8847 0xdfa211c4231c39 0x1ac443448978cfe)) (q (w 0x387635788589c37 0x99a70fc21b06f1 0x88470f4e2182ae 0x134c6f2888e8443) (w 0x1c00288a511b6 0x1c5a6f2c4bf0012 0xb8a70fc73106ba 0x108c141828b0186))) (q (q (w 0x38960c0828a9c47 0x69a713c72d1b65 0x25c0684e29846e 0x8d40d34e2b828a) (w 0x38be1b1871e9c5b 0x38c606184f515e9 0xafc719c0c31609 0x1c7c34587189c6b)) (q (w 0x38e6115825e9c6f 0x37a6334822f1bd1 0x8c01385e71ac1 0x2d646fb4d618846) (w 0x17c400b889f1c77 0x14003883d0bda 0x314c2544e3d8012 0xa0c0cb806c9c7f)))) (q (q (q (w 0x390e211828d1c83 0x105a713c7291c4d 0xf341e7881f0a0e 0x1462484ab1152) (w 0xa40118009000e 0x1adc70688b29c8b 0x3bc28581529c8f 0x1222724c28101d2)) (q (w 0x22a41db8e4b8a7e 0x1a9c285889f10b2 0x38f471386d71926 0xa841518891111e) (w 0x2414686ab100a 0x38f65618007000a 0x38f4433835d1c81 0xa340038009000a))) (q (q (w 0x36e46784e418846 0x1b5c0708717073e 0xd74142872d00ba 0x37447144e4d8846) (w 0x390438b8dd1800e 0x219c1ae82830e5a 0x1c00480051c7a 0x391c45d8423051a)) (q (w 0x2242714c6b71166 0x201440082a71c86 0x1c00280090d56 0x229271ec42306ba) (w 0x2b471e80c31c7e 0x108c1ae872d050a 0x206414686b71166 0x17b471c4e3d9c52))))) (q (q (q (q (w 0x8c01381c9039e 0x8c71fce4900ba 0x390c211805b004a 0xa841518891111e) (w 0x1aac4028e3d113a 0x2414686b71166 0x22ba71ec007000a 0x1fbc7228b070bda)) (q (w 0x227415088911ac2 0x229462488a91b4e 0xa0c05680c30302 0x1aac4028423050a) (w 0x1c0028009051a 0xa8471f88909c83 0x16c0128023113a 0xa3435588050846))) (q (q (w 0x38fe00380050012 0x36ba6c4c3551b11 0x362471f4e4389f6 0x1adc45984231c82) (w 0x22ec71488491032 0xd543f54d899c7a 0x2c1c0c082830dca 0x35846dd87ef002e)) (q (w 0xa9c151889110ce 0x38f445d8d891002 0x1aac4028e291092 0x1c00286b71166) (w 0x362614684230012 0x36da714ce430845 0x1c00287370e5a 0x1adc41547378012)))) (q (q (q (w 0x362443486a91b6f 0x36260048007000a 0x1af271ec5670951 0x39064158e3f9b12) (w 0x1aa40048005000e 0xd8c67e889a9c87 0x322722c4230676 0x2d6c6fb4e4989ee)) (q (w 0x228c44e8d891c9f 0x2435588051c86 0x2fa2728c007000a 0x22bc3f587291b72) (w 0x203c43a85890dbe 0x2164184853f185e 0x229444f83b70d4e 0x223c7148da10a1a))) (q (q (w 0x163470688bb1ca2 0x108c72188a3113a 0x1400486ab100a 0x8dc0364be9800e) (w 0x108c1b187170506 0x363c3958d8d1b43 0x146fb8be91152 0x36246fc8009000e)) (q (w 0x2fa60048007000a 0x20026c6c14501a1 0x1405680c31c56 0x363e2118009000e) (w 0x11e444f83b71a71 0xd840364d3988ca 0x13bc6d7406d8846 0xd7442f8bbc9b5f))))))) (q (q (q (q (q (q (w 0x1b645ac88bb107a 0x1aa442c88a30c3a 0x5c11e87370d4e 0x140138dbb03a6) (w 0x108c0118009000e 0x204454e8ba4804f 0x5b429f86f0977b 0x1aac40280270fda)) (q (w 0x1c00486a710b2 0x1aa445183b7000a 0x2ef42464e0d97d2 0x22a46d38801012e) (w 0x1aa445183b71c1a 0x1aac40280270fda 0x1c0028e3f1166 0x9e44f8be90012))) (q (q (w 0xedc6d88e3b002d 0x1aac40286a91146 0x2b3c0048005000e 0x1aa445183b7012e) (w 0x201444f8da71002 0x1c00280090d56 0x38a45b68800977b 0x1fec1f783cf10d6)) (q (w 0x1aac402884315a2 0xedc00380050012 0x1fbc00b846d1c76 0x140048d611b76) (w 0x37da6b0c8a9000e 0x210c56884890a7e 0xedc6b087ed16d2 0x1400486ab100a)))) (q (q (q (w 0x2ef457788a9000e 0x2fa40048007000a 0x108a013c027113e 0x8dc703489f9b5e) (w 0x35860f78608977b 0x37e26d3c1070a51 0x240038005004e 0x2ef40d340279b12)) (q (w 0x324c63c80c8977b 0x38fc45985f11c4e 0xd741428027000a 0x108c5f48e471176) (w 0x393472486d69b5f 0x108c1ae8285000a 0x8dc38b4db18e5a 0x1cb46d885e5034e))) (q (q (w 0x1c211835d0506 0x391c45d8daf1c82 0x240038005004e 0xb046db402797d2) (w 0x108c0048007000a 0x31ec0d34be9804e 0x2fa42e280071c46 0x25c709826e834f)) (q (w 0xb1c35488011146 0x108c131816d034e 0x143f680271b12 0x37320d3c009000e) (w 0x2400387e90d5e 0x37ec6fb4c7b800a 0x1aa440088a3012e 0x2b4436088b3058e))))) (q (q (q (q (w 0x31ec40281a70f82 0x1fa40138d890846 0x16c0848009000e 0xd8c6d241a7800a) (w 0x1c3f48423034e 0x38720d3c0050012 0x2400380050602 0x1fa40d38da298f7)) (q (w 0x69e0048007000a 0x31ee17e8c7b1129 0xf3413f8c830b91 0x108c2c284b5096e) (w 0x9c3df8aa31b2a 0x228c5e5881f09ee 0x140038c7b0d52 0x230c36088b30012))) (q (q (w 0x226c6c48be9113a 0x22bc6dc871e9137 0x229c1bd82450676 0x1c00287ed028a) (w 0xaec6db4c7b8012 0x69c44d88951b2b 0x1401384230fda 0x36da44dc009000e)) (q (w 0x2400380050e56 0x187439088589b47 0x2ff43608b971166 0x2400380050fc6) (w 0x37fc6b547e39b12 0x22a43f18c7b05f6 0xa2c06188011b46 0x19046dc8dd1002e)))) (q (q (q (w 0xd8c2c287190e3e 0x1fb45f4889d1b12 0x108c0048007000a 0x2b4a3f1c1a71136) (w 0x38942e54c7b82da 0x31ec3c888491b1e 0xb8c35488a3012e 0x108c3f6889d1002)) (q (w 0x1c0028009100a 0x36961638db69b47 0x9c6c484231b46 0x2fa40048007000a) (w 0x146f6889b00da 0x1f8c45d8009000e 0x1c0028dec80db 0x317c6c2489b8012))) (q (q (w 0x2ce440f84f7096e 0x31ec3c8882f1b1e 0x20044518145012e 0x1adc45982c70d52) (w 0x191c457889b100a 0x3624014802300da 0x1fb45f4889d004e 0x108c0048007000a)) (q (w 0x207a036c7e31176 0x2c2401f88af0fae 0x31ec3c8884901a6 0x12d404b80ad079a) (w 0x1aa427988a3096e 0x20043f6880505c6 0x37b40048005000e 0x1b4454857f1c62)))))) (q (q (q (q (q (w 0x2fa40d387e31176 0x1401384231b12 0xb8a036c009000e 0x37c427f85010d62) (w 0x11e46c241a78a8a 0x2acc30e881f115e 0x9bc3df8a9d1636 0x1a9c36688590612)) (q (w 0x8c0048007000a 0x3612137c16d0052 0x13fe01480231a72 0x8c00483e90825) (w 0x160453747d78052 0x191c30e88bb10b2 0x119434286870c82 0x13fc00b82450fae))) (q (q (w 0xb8c03688a50b8a 0x31ec42f87f5004e 0x1fb44028801012e 0x22740048007000a) (w 0x1e7a27fcd8917d2 0x13fa3cfc3cf076e 0x1fd43cf881f0a0e 0x2014171809718f6)) (q (w 0x1fb45f480271b12 0x1c400806d114a 0x380227fc009000a 0x365427f479f8b02) (w 0x1c00280270846 0x69c4518da50012 0x145f480270846 0x9ba0d3c009000e)))) (q (q (q (w 0x2014400826f812e 0x1b0445982bb058e 0x22740138d890846 0x1c00287ed17d2) (w 0x37246e644ff8012 0x140d387e909fe 0x21a20d3c009000e 0x2400380051c86)) (q (w 0xed40c285cc89ff 0x646cf86f10946 0x118c0b6888b110e 0x2bc05888491032) (w 0x1fb463d879101a2 0x22a45f4889d028a 0x201404b8d89034e 0xb1c40084ff0576))) (q (q (w 0x140038423004e 0x6603688a50012 0x119420986d50829 0x8c252859b079a) (w 0x314a057c0270052 0x216445d8e450e42 0x64057853f0ae2 0x20644178b39103e)) (q (w 0x25c0a28c7b0f22 0xaec16388051002 0x22740138d890846 0x1c00287ed17d2) (w 0x13fc0d388a90012 0x146db806d114a 0x36da00cc009000e 0x108c0138019058a))))) (q (q (q (q (w 0x660048007000a 0x3902036c3e50979 0x142118027058a 0x2be4488009000e) (w 0x1a140d786410de5 0x644558d89048a 0x393c45441a782da 0x11940d388af08f2)) (q (w 0x1ea401480230836 0x207c2f28ad310be 0x240028007076e 0x98c06781ad05c6) (w 0x64455836f004e 0x25c6c480af02da 0x33c0d682e30d9a 0x2bc1b7802704c6))) (q (q (w 0xedc5678b688033 0x25c00c848c8053 0x3624057816d1596 0xb046fc4019812e) (w 0x1400c80af90ce 0x36242118009000e 0x36240574019804e 0x240038423004e)) (q (w 0x178c58140af800a 0x1fac6f78d6a834f 0x1436c86df1176 0xce42118009000e) (w 0x16c131836f0dde 0x1436d882300ba 0x2bc7088009000e 0x24003801910d2)))) (q (q (q (w 0xaec6fc4019800a 0x9c2118019112a 0x36240048007000a 0x16e39187168033) (w 0x6444782c71c81 0x240038423004e 0x199c6e54019800a 0x30c15f8e0e804f)) (q (w 0x236c272888f113e 0x1445486a91056 0x371c2118009000e 0x21a46f886ad10b2) (w 0x12fc0048007000a 0x9bc44e405d8032 0x1416382c11002 0x1742118009000e))) (q (q (w 0x130c6de888e815f 0x24003800509ba 0x1faa137c4bf0846 0x1b6445d86df1b42) (w 0x2bc35388591b52 0x2be0048007000a 0x223c43582c71c51 0x1c00284d90982)) (q (w 0x1b5a232c4230012 0x36fc2f88db30e6e 0x2244162826f103e 0x1423288a9015e) (w 0x12fc2118009000e 0x146e1805d0032 0x379202ec009000e 0x219c448888f1a1a)))))))) (q (q (q (q (q (q (q (w 0x1415282a90556 0x940118009000e 0x2be14684bf0846 0x22a44488c5710cd) (w 0x119415382a3103e 0x38a4451880104de 0x2400380050d52 0x2bc459828d097e)) (q (w 0x142638aee8947 0x2bc4598009000e 0x36ca251c4a3114a 0xa844488dbf0be2) (w 0x207c4548d59113a 0x1aa4451826f08ca 0x2bc45984a3111e 0x1c002805d051a))) (q (q (w 0x17600c84bf0012 0x13144478d0d10d5 0x1ac441588a309be 0x2400380050d56) (w 0x12fc21180250046 0x8e02e88950032 0x20ac40084df1c35 0x225401182bb0572)) (q (w 0x1c002801900ba 0x1b5a002c4230012 0x25c01440078bda 0x6615e82888013) (w 0x172a011c16904d5 0x29ca012c187043a 0x1bd2014c3b9076a 0x15c42ca405d8612)))) (q (q (q (w 0x15f41a6870a815f 0x8763708822830f 0xe72137c6650bb9 0x8140f7434d824a) (w 0x108e0908106840b 0x16f2232c50301d5 0x112c21944a3907a 0x1b5622a83c489ff)) (q (w 0xbd21a9c29106a5 0x2e4a379c12f0246 0x11239bc07d00f2 0x335406b8b910ed2) (w 0x2a123ebc097028a 0x1453347e3800a 0x221e0028a828fd3 0x29fa032c00500c9))) (q (q (w 0x1456a488b800a 0x18ce0028632911f 0x311242ec00510b9 0x146194891800a) (w 0x226e00288ce912b 0x2f6201dc0050075 0x1401c489d800a 0xde00280368073)) (q (w 0x326a44fc005118d 0x1403548a3800a 0x22960028cb080d7 0x682454c0051949) (w 0x1467441a1800a 0x22be0028d5a9157 0x7f2002c0051ac5 0x10241e148b38486))))) (q (q (q (q (w 0x260c44489808787 0x258c4c7897f1326 0x231e09580a89177 0x233e0a185410b2d) (w 0x2be235853d015d 0x2002533c28f04ed 0x2414006800f0016 0x233c587848a94e7)) (q (w 0xea53fc4c10132 0x1d142dc4a8387ba 0x30a44d84a8588f2 0x2192565c9df1392) (w 0x2444006800b001e 0x2b3e1af87169223 0x2b563938ad38cd6 0x178c577c1990bad))) (q (q (w 0x11e427e85ae9607 0x2da608e81089673 0x2e4622b812f00c9 0x19a45c9c6d91365) (w 0x2fa62688bee97b3 0x30a61b286690e3d 0x18041098a8b1121 0x1d663ac885a9517)) (q (w 0x216e18d831d00c9 0xa12619c1ed0c19 0x230a622c2871c5a 0x1fa25a5c16d1696) (w 0x96434e4c53865a 0x1ec03c863898af 0x29c152890c8c73 0x241439e80f31232)))) (q (q (q (w 0x157c36c84d3127a 0x1adc14684cb125a 0x1e403b80690d72 0x10646bd841a98bf) (w 0x302662f8c089937 0x33262fc6e31251 0x329607980f10112 0xd461a8864f0e15)) (q (w 0x1604327c6dd1251 0x24942c18d4a9963 0x3436279855e99d3 0x305a69cc83d1031) (w 0x1e45af4d4b8522 0x1ec5f24b5f80f6 0x14fc5a64be580fa 0x1a046b685bc969b))) (q (q (w 0x14b26acc46d076e 0x185c5a64d5b820a 0x32c60348cb09ac7 0xa126c4c10505ed) (w 0xde20ddc28b0376 0x225c2cd41fb83f6 0xac45f68924912f 0x24325d8c29b1762)) (q (w 0x15fc62f4bed82da 0x1a42d88c09124a 0x2c845d4807d00f2 0x2c842af4ba99282) (w 0x10bc2934c09973e 0x36561a48a9a9b1f 0x1cd449c87251751 0x2ea65d387359812)))))) (q (q (q (q (q (w 0x2502604c73319d1 0x24646048ce99752 0x2f164828bc50562 0x1cd449e8c0b1a19) (w 0x2f164928bc51272 0x24e25f9c73517e5 0x1ccc3958919177e 0x1cd449e86d91282)) (q (w 0x15f42544c09920a 0x35c443a40b18162 0xc245478d948afb 0x193a605c299012e) (w 0x24f403480590e6e 0x2ea44a08c090e6a 0x2efc5aa86ba80b3 0x2f1426380591272))) (q (q (w 0x2ea44a08c09120a 0x157c2858b6280b3 0x160c2d8405980b2 0x1f403c8925158e) (w 0x24e425f84c50abf 0x2eea327c0590e56 0x16632780590e56 0x2aa327c23f1165)) (q (w 0x15407980f10112 0x2eaa02ac07900ee 0x16639a893d00b2 0x16449085450ac1) (w 0x1a45f989288ac3 0x1f403c85b5175a 0x1cde2b08735127a 0x24f448c87331755)))) (q (q (q (w 0x1d1a459c7370e6a 0x248439a87070d52 0x157a563c73700b2 0x164490892509d2) (w 0x25043958939165a 0x22cc1b78737158e 0x24f43978baa8abf 0x157e2af87370e6a)) (q (w 0x247427e8cb10b61 0x1f402c89210abe 0x1cd449e80790ac2 0x1a9c49e405999d2) (w 0x15861d783e48abf 0x172c42887cf1b89 0x1db239ac2970312 0x1ab45e847378c42))) (q (q (w 0x1ae2459c059125a 0x13046244ac7855e 0x2d8e4598ba696ab 0x1adc25f84cb1761) (w 0x2e9e02c892d0d72 0xa8c5ad4ba99272 0x2eb60bf81649757 0x31125d8c6a91241)) (q (w 0x16ec5c14bbf8192 0x1fdc5fe81b519ce 0x166c41888330f56 0xab40a2824508da) (w 0x2b7c13d4bc5807e 0x24845ff892495bf 0x2bc435c84bf0996 0x24e402c892d0d6e))))) (q (q (q (q (w 0x2f460cd8286924b 0x24b2597c65f165d 0x2d0a5f9c0591a3a 0x1d6432b4bff86ba) (w 0x1d6635889208caf 0x1ac448682ab17e5 0x2fce354893900d2 0x24b4604c4e50d6d)) (q (w 0x2e7e5cf8c4980b2 0x17c43558bed1211 0x106c4068bed80d2 0xecc574807d00ee) (w 0x18745a6891d0b7a 0x1644968b9f127a 0x31266248938901b 0x24340e98b1b1211))) (q (q (w 0x312435586cd17da 0x24845a6891d101a 0x24b403d807700d2 0x2ba40b3861d00b2) (w 0x1de5f98b9f127a 0x16449684d91775 0x196c02b480d9242 0x250403e807b0d46)) (q (w 0x17ac5ae405796c6 0x20343948be500ae 0x24d45b18941127a 0x1af202bc92100ee) (w 0x1c8c3538939156e 0x24d45b1894100ae 0x24b449084d900ee 0xd6438b405780b2)))) (q (q (q (w 0x24e203bc65b0e62 0x2fcc02b407b9812 0x2f9c1898b5e80af 0xa8c5ad8bb080fb) (w 0x1cb448c86ab121a 0x1a449e8c091272 0x2d8c4a08059125a 0x2034390807a901b)) (q (w 0x2d8c4a08059125a 0xd4e30e835280f7 0x250430e8be51269 0x14fc5d8480d96c6) (w 0x302449c88770dea 0x1644968057153a 0x1ec5cf893d101a 0x2464184881680af))) (q (q (w 0x24e436f891516be 0x250402c892d1812 0x1ec5cf893d16c6 0x122202bc05705f6) (w 0x106020876919c2 0x135c64380a71241 0x1644968079097e 0x440554079859e)) (q (w 0x24345b786b880f7 0x2d8c4a08069102f 0x2ade0ca8282922b 0x250403486af102d) (w 0x2b0c244481796c6 0x205e40b893896b7 0x24725aecba71231 0x16449684e100f2))))))) (q (q (q (q (q (q (w 0x1e602b89050d6e 0x16449684d70eb1 0x242415786c08eb3 0x1f43ac891900f2) (w 0x250440b893d122a 0x246203cc93916c6 0x182203ec7311752 0x1f449a475983da)) (q (w 0x1f65b1894100f2 0xb2c5f383590c71 0x15c4828b631282 0x1f433b874d127a) (w 0x243203ec07900b2 0x1f6034807d124a 0x1e403e872716b9 0x1e649c8b631282))) (q (q (w 0x24f203ec16102f1 0x2504390872917be 0x157a31cc07916c6 0x157e03c8639101a) (w 0x18e629f8b4f1239 0x2482406c6ab00f1 0x12fc282850d0c72 0x15c4828059125a)) (q (w 0x172282c55f00f2 0x2464484857d8afa 0x15429f82d905b6 0x241402c892d1242) (w 0x2034486855f00ae 0x24f403c850500d2 0x15603c86a91166 0x348202bc013020d)))) (q (q (q (w 0xae414340598c96 0xd8c14140698186 0x1416147826680f3 0x20522afc53f185d) (w 0x2d5450946398f32 0x22aa406ca051496 0x15457e4815801a 0x25e40cd8a32902f)) (q (w 0x26c435389ae9167 0x3c006889a920b 0x322484c0550016 0x3c4334915811a) (w 0x246602a800d0016 0x1fba48ec6df1371 0x154006800b001e 0x248604680c68fdf))) (q (q (w 0x33fa0b0c1610409 0xaf46e74205845e 0x24b63308b02924b 0x1dca49ac2a11785) (w 0xa4c5cc477380e2 0x61601881849273 0x35249ec4d91a3d 0x7c01440d5852e)) (q (w 0x1d76150875c8053 0x361a0a3ccc3028d 0x120c49e461b8c36 0x35626880d4927b) (w 0x275a268c2a70b25 0x20522c9c9571756 0x250611b881580aa 0x74a57ec04703a1))))) (q (q (q (q (w 0x1b341434b03808e 0x3c005889d115e 0x1541b38817001a 0x2d76395871496ab) (w 0x160c38a8a810969 0x7425afc05509e6 0x2d7c63e4b638456 0x11341e44b5f8e56)) (q (w 0xfa45b7c4170832 0x3245f4801313e6 0x1b2c163804912be 0xa0c14582c50d9a) (w 0x1aa43538a13146a 0xa25ccc0550aca 0x2c42c47778eee 0x2e7e02a800d001e))) (q (q (w 0x19a45d3c6e71479 0x1c642c08a1f173e 0x2ea6353872b0e2e 0x287c1b286eb1391) (w 0x2ec63538581173e 0x2a6a5ddca9112f5 0x1ba44e44a8f951e 0x2f7e11c8b9e9787)) (q (w 0x2ea45d88be58e2a 0x257a5d4c6a70e56 0x25ec4f98bb19926 0x27245a58d5919fa) (w 0x190c1ae836313be 0x3425f3c33b0c26 0x25c0a28a9b16ea 0x2a6e14784c10166)))) (q (q (q (w 0x2a6c4af8c931775 0x184c3218d5913e6 0x277c1ac8bc29537 0x19ba54dc33b1536) (w 0x1b9c50f4b758472 0x1c545f4c5851777 0x241454d8a1316ea 0x1aa450286b517ce)) (q (w 0x2ea451586ab132e 0x1a9c5218a3d146a 0x2f9e5f487189537 0x257c6498d4b12f5) (w 0xbc45e14be99272 0x27ca5f6c6a705f6 0x21345f683cf17d2 0x284c5cc84c1120a))) (q (q (w 0x19bc119823717ce 0x2a6c38b87190aca 0x1ad451e86430c26 0x1aac4cb86a9140a) (w 0x28d45218ba91456 0x4d45ab4a9b8d4e 0x13041e783b708da 0x2e665d8897a826b)) (q (w 0x1f3c19d8b7b192a 0x207441087171546 0x2ec642684a50c82 0x2fdc64a82911731) (w 0x2e6649d88fb116a 0x1c5c5f3c669173d 0x1f3c5cccb990676 0x354c58d4bed9042)))))) (q (q (q (q (q (w 0x172c4bd829102da 0x12a44af8aa71926 0x1eb45518bed173a 0x130449d88b5153a) (w 0x2fb62b2813513e6 0xf4c5f687cb1731 0x4d44f98bb107aa 0x1c623e5c4c10aca)) (q (w 0x1f2e3e58b9997ca 0x16f42e4867b06f1 0x1ff441e8ab50ec6 0x1ff61f787f50fe6) (w 0x16145d8c6eb143d 0x1ff41e684b517cb 0x27cc26a83b708da 0x33f44af84fb1926))) (q (q (w 0x1c5a3fec28f067a 0x2fce1b28bed8cd2 0x277a624c6a7173d 0x1c5c4e4835f0ffa) (w 0x284c624866917e6 0x281435589970f96 0x277a3e5c6a70d52 0x1c5c4e4835f05fa)) (q (w 0x265c5cf866917e6 0x172a3fec6ab0d4e 0x1eb455181af0cf6 0x5b460b82670f7e) (w 0x1f2c4bd81890522 0x1a9c35589970ffa 0x1ff61b38bec8f97 0x1f2c4d88bf3973e)))) (q (q (q (w 0x28d45d48a2b1486 0x35023e5c6a71536 0x2e7a54dc8c315ee 0x284a624c6a706ce) (w 0x307c6168be917ca 0x184460b897b0bda 0xa3c1b482310c12 0x2c742b2865b06de)) (q (w 0x308c1af89df1392 0x265c3548a05173e 0x1a9c62489050d56 0x308c5e14be58d6a) (w 0x1a9c5f28a3d173e 0x27241b28b9e9787 0x2e7a5f4c2fd17cb 0x2fa44ef8c1f86be))) (q (q (w 0x1a9c35589971786 0x1c5c3318b9e9787 0x1a9c5d487cb1786 0x1540f588908f97) (w 0x54c09280ee9787 0x257c4bd8c89008e 0xbf419e8cfd1112 0x27cc5cf8bc31392)) (q (w 0x1ad41428905026a 0x28ac4ef8a430aca 0x1aa450286ab132e 0x11c0774be98d4e) (w 0x30b60a98155024a 0x5145ce8d5701a1 0x32244af80b3012e 0x190c548897b185a))))) (q (q (q (q (w 0x24141478be9147a 0x1aac4cb86b5050a 0x4d44f984c113be 0x28145158a430aca) (w 0x3632068c6a70d52 0xa0a548c0970546 0x1fc0668be9832e 0x1db44bd874f173e)) (q (w 0x335429e83b51742 0x22d4245848d0046 0x284c260893b11f6 0x25ec01e8b148047) (w 0x8c0488c8701e6 0xa0c0cb8b9e80ff 0xa3c15089b112f6 0x16f417e8896962b))) (q (q (w 0x47417984871392 0x4f40a981270b2e 0x257c58a802300fe 0x1d8c41888cf1522) (w 0x2b0c3dd87ad0f32 0x20744108b19107a 0x34405684a91032 0x284c260813513e6)) (q (w 0x1aac4cb86a9140a 0x1a9c52189df1456 0x2f0c5d340238aca 0x2e7c50f86eb1392) (w 0x1c4438680230b0a 0x1ca439686c50d8e 0x1bac5f240238d4e 0x1b9c51e8be70e3e)))) (q (q (q (w 0x114c2b1407f8d4e 0xccc29785270246 0x2543bf8a7481a3 0x123420e816902de) (w 0x20f456185270b82 0x1fcc29885410a7a 0x11b41f789310fea 0x1dfe26083cf076e)) (q (w 0x158a44bc44508fd 0x149c0918a75889e 0x61258ac8970a5e 0x173425284630ae6) (w 0x6d43d38ab5162e 0x11c4bd82450542 0x34244af80990052 0x22d4558848b185e))) (q (w 0x130401e893b11f6 0x17246008a3c830b 0x6144058ab517ae 0x28d450983e90746) (w 0x185879a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696116740),(2,8191340760960827867280),(3,9445854494552153850025),(4,3247009803076939096089),(5,11678146704),(6,11678277776),(7,13087654032),(11,1080970574069645424),(12,7121298996997744017558),(17,77682892871236983830052967),(18,108209781791902498289950756),(19,1062978720179380399),(20,210470662604424519479910858758),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,462800137686987717896536363806264349761540),(33,145140366901257),(34,145140367032329),(36,92369178460297),(37,109961364504713),(38,13423149193),(41,15089778950057228369924),(42,145),(43,107214867234971),(44,1260143206203671173919431755035763291900133380),(45,1148557009375576254),(46,14020088505352482988085),(50,112161730035856),(51,14942214005766452543494),(52,968374537346662553),(53,106664373272722),(54,8486502191234593341590),(55,131954281685163),(59,1148550411902787771),(60,1148520721666203814),(61,954862087989067925),(62,94569476980901),(63,1148554809076318299),(64,10256777031044749778965),(66,1751949734949642263),(67,1878015339741216787),(73,11363464596172608577555),(84,810733705035423890),(85,954862087519248530),(87,871548175221081536211844767821),(88,12618144951954359705625),(93,10256632915856673923090),(94,12986944727638820388895),(99,100065759912082),(100,117657945956498),(101,117659959230615),(102,117659959222418),(104,9298167941526634266821),(106,31133049917344037327937561),(126,981901275388715101),(127,15033917536),(135,841895944026637555944877654045),(136,11806208975238511067165),(137,1531272257522507853),(140,1148557009174143198),(141,129660688624812113319378964),(154,34155954870293305093693513),(159,106389051217824415880568857),(163,3925084978690034160298186035210090068287086596),(167,105563922071704),(168,123156108116120),(169,123158188531868),(170,123158188531864),(172,1342130966160039973),(173,1342104577746755623),(174,1878024136908111907),(176,102266259726501),(187,98967523492005),(188,94569275629730),(189,98967322140834),(190,98967590576290),(191,98967590600869),(194,1544932122370130428236151778918450891179070515030767706165),(195,14093884489945752018975),(200,10846928735012546469922),(208,1040432130914836624),(210,819750800968704162),(211,1085498367583641769),(212,1035927981531660455),(213,1035927981531652258),(217,188573156950054),(221,1049443179064270998),(236,76472860111865544678318266),(250,77380144857966262831554733),(251,11806208971939237896224),(253,96718087252146467325280301),(254,1582216129875072045039775274549252),(258,102266125508775),(270,1053948976305422463),(271,37783101291024319775170601),(272,11806208974138999431207),(273,27808540860932401333182484),(274,1396176911138742319),(301,864788446912544936),(302,1080961229026328744),(303,1080969475564880044),(304,1080969475564863656),(311,1148547113099509926),(318,3800425643784829976598),(392,2515206977083842388215272709423108),(407,923343489412317364),(408,1135012671898730676),(409,14228742341),(422,77378373754336014173970581),(424,14093884491595489140783),(425,2535581006037317224051904484605958),(449,1157531219791372454),(450,633893310382813303044700627129),(466,12175256455500821782597),(468,1914070528260866115),(481,8597178153177540239554),(482,112163609419970),(483,116561655931074),(484,116561924366530),(485,116561924391109),(491,14462634706242028232770),(492,12027736546106405347394),(497,117661167575234),(498,126457260597442),(499,126458200129735),(500,126458200121538),(502,954869236425367636),(529,103916332343442),(542,14093884491595019575358),(545,126941195970631135958483012),(561,13209409044479354789967),(562,64382716206256697879199880),(567,12396644407632502292552),(568,12396716465226540220488),(573,123159329734856),(574,131955422757064),(575,131956429430988),(576,131956429430984),(584,31057991499217333532818073915550196949525066727428),(593,27985281092),(614,1117015867252736089),(616,3579051196403711025177),(639,130307833028802),(642,11363487116369903132708),(666,9371909829042063024217),(667,12544195846072802320452),(687,12544348973408069525572),(688,126457461932231),(702,4612172457769041305641),(708,1711436585461579836),(713,569510452118989633096711315509),(719,195721459277892),(725,633898146602654643770208157857),(737,983045),(780,195720251088973),(781,195720250826797),(786,1711436584052072493),(787,2515296122368746694291070814126084),(793,1139543212781961360),(795,138554573168874),(796,2793753),(806,96717644530287048760139807),(807,18776927656597554358921924727409786884),(811,2555858464789129534723152861593606),(863,66526359593015),(874,130305551278274),(886,14757962780697525174330),(888,414379549934518308),(889,995399983804268701),(910,9445881516150320775343),(922,4685968447310448222249),(923,117269973957713831009583108),(935,14351864145614343290884),(936,486437143972446228),(937,14499438098204019703812),(938,14499483139698522718212),(939,14794631044877875544068),(940,1071986469458370723),(941,4169401061505434820681),(942,34156139193601260115107881),(943,1396207697866981431),(944,130857387212871),(945,3547457),(946,12654903335411828588576),(949,3252489),(950,14315015698961427202052),(951,195720653922372),(952,14610163604140780027908),(953,193137990638882247014594314246),(954,14942204997467551956996),(955,71946189447526627066582140965877841926),(956,14351918195407746891782),(957,3023201),(958,14610172612439680614406),(959,2475680823167756679642236365455695605993095172),(960,1932084926770348099),(961,77380144655277889508679840),(962,1896056129751384131),(963,3514711),(964,3186967),(966,3252503),(969,3449113),(971,1058450378654703789),(972,3547417),(973,3186971),(974,3383643),(975,1148550412104376539),(976,3416411),(977,3252519),(981,3449129),(982,3481897),(984,3547433),(985,3186987),(986,3219755),(989,3416373),(990,3449141),(993,3547445),(994,2924855),(996,3449143),(997,1153061709051379836),(999,3547447),(1000,3383611),(1002,117270379583413225064333340),(1003,254446342055318571857957577284502445893746767322808324),(1004,66526292410393),(1005,106663500726289),(1009,9335119983614021296272),(1010,1603343596931948585),(1011,3219787),(1012,1139541013624488080),(1013,873800593164091450),(1014,873790697559441448),(1015,15436464230),(1019,3449161),(1020,3481929),(1021,3514697),(1022,1153061708111470767),(1023,3187019),(1024,873787398353469464),(1026,873797294629208116),(1030,846827762958868537010020950038),(1031,3449173),(1033,12617996332616766644249),(1034,1425575),(1035,1564839),(1037,77378373754336014710841497),(1039,900826588974825544),(1041,1053948976305422442),(1042,1144020968852832382),(1045,1116999371088609400),(1046,2892119),(1050,3514721),(1051,1008912980031717472),(1054,3416421),(1055,3449189),(1056,828762948092846230),(1059,9445818464106941358256),(1061,3449191),(1062,4058747618660673314886),(1065,3416427),(1067,1121518367436087319),(1068,1135013769598091388),(1069,918838240383246480),(1070,1085497818096042128),(1073,128657088569428),(1074,873798394140835894),(1075,873803891698974784),(1076,954869784503271508),(1077,963876983758012502),(1078,12080996517),(1079,1139516821147672730),(1080,3416445),(1081,3800452668132514504777),(1086,11474167581912007639088),(1091,8781708628913437245584),(1092,34155954726159423440871465),(1093,1139532216457855120),(1094,13577312605487772540976),(1095,1139522868864327824),(1096,8781708629464334024848),(1098,1139534415615328400),(1099,131956429430987),(1101,1071983717927633042),(1102,972895730032459922),(1103,8781708647608557986005),(1104,70124486727690471777525896),(1105,8892402629445491589264),(1106,8781708629464333967504),(1107,96717644530287597978984473),(1108,72846562340409221231902864),(1109,95668720124048),(1110,111225344864155832655814697),(1111,95667646251152),(1113,9150409311109021220904),(1115,130857655943341),(1117,4868347815329774526725513747595316),(1118,1058466322244468931),(1119,8634076146023561388179),(1121,1387144423317872681),(1123,851279295821291666),(1125,9298240007917838893258),(1127,106389051217824416216391709),(1129,112712425365650),(1131,9150593984536293089332),(1133,67707741978670179422249049),(1135,963853891261964377),(1137,14631256189),(1139,1008923974476701785),(1141,819747501359243321),(1143,65289853509026811628535944),(1144,1117015866313211993),(1146,28413003779744716084789270),(1148,139650460000314),(1150,17047175293),(1152,1157557611157856458),(1154,100063880609846),(1156,15973802158),(1158,12081020980),(1160,12215238710),(1162,117658147291287),(1164,12886327360),(1166,116560715817044),(1168,100065961246871),(1170,869295345141883030),(1172,14631157850),(1174,132506654728361),(1175,13577312604387119996969),(1176,3394597273064379588678),(1178,1387144422915153961),(1180,28412966877251568434323481),(1182,74961665957351759811387477),(1184,1958055),(1318,1117015867253227609),(1319,864790092622274615),(1320,864791196093849657),(1321,1008923977697927257),(1322,7084369445960928378933),(1323,972895730301067417),(1324,1071986469458452675),(1325,1715904447135522836),(1326,14462598659850004201478),(1327,999917878961954969),(1328,2089281327771555914135819929124868),(1329,1148557008100368574),(1330,1148554810352320734),(1331,11437274093764252966950),(1332,279805582297433748678172647497),(1333,1067457577909444781),(1334,8120705079),(1335,1148557009912447198),(1336,3383607),(1337,11678187544),(1338,9298167940976408666268),(1339,1062978719374139562),(1340,1612350796187099174),(1341,8120705077),(1342,1071985917487964323),(1343,240188780772717486579781115933),(1344,131404995747984),(1345,1040442028197167250),(1346,72846082657525255842046112),(1347,1148547110146531482),(1348,1008911881862062176),(1349,4807512969243795235155753087295632),(1350,2810197),(1351,215420307399721715249061240852),(1352,693275741697948407379888644118),(1353,15033811040),(1354,1148557009174118621),(1355,1071985918763180234),(1356,11437445230550160171049),(1357,34154552760098472675680297),(1358,3481957),(1359,999920078253678739),(1360,995399983804162202),(1361,3481959),(1362,2941239),(1363,2089303614319446410256819423412228),(1364,1148557009375576286),(1365,1067474072664383642),(1366,7010609527555657932954),(1367,1148549312122773648),(1369,195718774595620),(1370,3383655),(1371,855785096552456355),(1372,77077323003654061770154144),(1373,27984953380),(1374,1148538315932745878),(1375,2924853),(1376,20737196068),(1377,3416405),(1378,2793801),(1379,8120705065),(1380,2793781),(1381,767598993767958985974502326310),(1382,2924885),(1383,1153061708312879279),(1384,3514709),(1385,1153061707843117231),(1386,1148557008704118959),(1387,1013431976647631002),(1388,1058467972921188506),(1389,1612349146651091017),(1390,1400655222199984169),(1391,16926990801121394355781640),(1392,186922882998277),(1393,1153061708514517182),(1394,233653603721254),(1395,77380144655278989221634208),(1396,195721459277860),(1397,131957099831405),(1398,2629943),(1399,1071984270166581417),(1400,8120967253),(1401,22079701060),(1402,1013430327178879126),(1403,2629941),(1404,196825936937063),(1405,240188176162224716727684694036),(1406,70125113957525223174881433),(1407,2531609),(1408,1121527164602867913),(1409,70125113957525223174865049),(1410,869297544769233046),(1411,1612358493171146790),(1412,1612358493171146822),(1413,3121493),(1414,986392784549527699),(1415,2892117),(1416,2941257),(1417,495455339551440964),(1418,76171182081805395611517137),(1419,3383639),(1420,3449175),(1421,195720317935657),(1422,1148554810352296158),(1423,8120885333),(1424,1777785),(1425,1515641),(1426,66526359511093),(1427,8120967255),(1428,66526359593013),(1429,76473450290568017609162921),(1430,8120885321),(1431,1148550411634417830),(1432,77379554490082916455153817),(1433,68010047216050380687458440),(1434,1153061707239137463),(1435,1148550411030372527),(1436,77380144799411771899814089),(1437,22885007428),(1438,121510263562434),(1439,1153061707239186576),(1440,9335065933273479258269),(1441,869299193969451174),(1442,1071984270166581411),(1443,1085495069048692899),(1444,70126220762173494508462216),(1445,486424497843773481),(1446,563009333559468105),(1447,486439343197167689),(1448,11363577191111565156377),(1449,66525352861721),(1450,1148554808607105207),(1451,12618036868861905264713),(1452,1603350194404630601),(1453,1878051628054650948),(1454,1148554810150887646),(1455,140204444491991),(1456,66526359494681),(1457,70124745022643199228035208),(1458,1148520721598955670),(1459,1603343596932210761),(1460,119857573224594),(1461,11806208973589176557600),(1462,12544182333623511719961),(1463,70125667485961969869537416),(1464,96717644530285399425548319),(1465,11437373174605322559519),(1466,1080995317913796799),(1467,217896187330714006963292913672),(1468,195720318197837),(1469,1612345296145539113),(1470,12416131160),(1471,11437274092115052650518),(1472,93694961046369001632358425),(1473,13577312604388260913200),(1474,8634076146023561093267),(1475,855787295843999891),(1476,1121496923871953046),(1477,140754602934383),(1478,2810165),(1479,106389051208818866430599248),(1480,1067474620406661264),(1481,139650191564854),(1482,1117015867253227641),(1483,13577312605488510672937),(1484,1153061709252640892),(1485,66526292647992),(1486,12617996333166656675865),(1487,16912859260),(1489,89464679908407982143356936),(1490,195717633581097),(1492,140204444491900),(1493,4612122914324849532953),(1494,6641602579141110317219),(1495,23892369573),(1496,138553095847995),(1497,28413151358217949832331332),(1498,1144042956669296749),(1499,15705260157),(1500,1612349146650828835),(1501,138553095848043),(1502,8707921675158453280930),(1503,569517102391850379341217333394),(1504,65289927187904618030112904),(1505,1071985916682657967),(1506,279803768798005839645829832729),(1507,65289927228437014676447368),(1508,107605761540918501471330340),(1509,3136275288292529184809),(1510,8120967241),(1511,106389641527148872808980553),(1512,1040432681274646678),(1513,1612349146650828841),(1514,11363577186163292930073),(1515,1612350796187099206),(1516,8818602113212900941878),(1517,12544200348022356516884),(1518,76775645045663053291012270),(1519,138554505683068),(1520,3023207),(1521,1148557008100139191),(1523,1148556459485519996),(1524,855785096552505513),(1525,8120868889),(1526,1153061708111528111),(1527,4058747618660673314889),(1528,8120868937),(1529,9445881522198507085948),(1530,99136086609457797950652484),(1531,421967250557172199599835668075926960259076),(1532,38386863152510234880565273),(1533,812122821726079750340384202820),(1534,3481969),(1535,1148524020133863590),(1536,129758144315503),(1537,138554371817629),(1538,1148557009375518942),(1539,631425591512845717163984273595),(1540,8120967193),(1541,314474552120465857517694918681),(1542,15705137349),(1543,4058770141606545268804),(1544,1607818056078630948),(1545,119859250552922),(1546,136351119966328),(1547,486421748863377449),(1548,128657222451259),(1549,3394597273063909662761),(1550,1531277205794627657),(1551,1148556456398151804),(1552,1153061708312830127),(1553,1153061708514156719),(1554,109963645902920),(1555,128657491050555),(1556,1148547112495440047),(1557,11437274092114985426982),(1558,554662427010565463056349143190),(1560,106398090135931332913127456),(1561,1062978718233223331),(1562,12617964799721787023385),(1563,131957302050973),(1564,1040435979876753577),(1565,77378373745326615895974041),(1566,139654889898068),(1567,1153061708514549950),(1568,65289410679062857581273238),(1569,139654688571476),(1570,8486331036854419472534),(1571,138552693219412),(1573,72846562326919315621159088),(1574,1540353674013499414),(1575,14228504660),(1576,104466155388989),(1577,9335119983614289748112),(1578,9445854480807251869865),(1579,77380144857966264442167465),(1580,1058450378654703791),(1581,1013430327178879174),(1582,1616854396015837264),(1583,14631157887),(1584,855787295844081821),(1585,138554170310740),(1586,3121495),(1587,123156108107928),(1588,119860995530836),(1589,1148548761561784510),(1590,9298276022418388000955),(1591,128657088274516),(1592,8120623157),(1593,71938096872088344611627174),(1594,9298082356639026282652),(1595,1058450378654703779),(1596,9445854480257496055977),(1597,1878031834496180244),(1598,1153061707440644286),(1599,1117015867118264407),(1600,1117015867117985876),(1601,140202632265839),(1602,8744815157811736830106),(1603,65289410679062857581273236),(1604,9187383865151929393302),(1605,855787295844130979),(1606,60755311598650549368701076),(1607,15704998013),(1608,116560313409685),(1609,1153058407294771353),(1610,11437373172956055117849),(1611,76170591772478738653487284),(1612,96717644530288698228908057),(1613,70126184012817579743191176),(1614,1121520017173307590),(1615,544988887064780853),(1616,13208377722364716834889),(1617,66526158168089),(1618,65289890294415920855195784),(1619,1071983718196175011),(1620,131403384914083),(1621,1053948976305422461),(1622,128657222770774),(1623,2292152470062705267505270049783812),(1625,8781713157803979694253),(1626,14631256191),(1627,819754099503210553),(1628,100067639099513),(1629,864790095776915513),(1630,1531277205526192205),(1631,12544200349672429494301),(1632,139652607492155),(1633,1585320401457315857),(1634,8120606761),(1635,11437553315291949621270),(1636,96718234826099056934559785),(1637,11437274093764252868646),(1638,1008922878186037335),(1639,279803768798023862292153278537),(1640,8855491107651666583633),(1641,968378385838825625),(1642,11363487114170745593876),(1643,66526359494697),(1644,999917329071923353),(1645,105565197238393),(1646,106389641527148872808865817),(1647,29319845709401078253256729),(1648,118780540864369113610452996),(1649,1085496718383702214),(1650,1657386792662081613),(1651,99135164195684672134783001),(1653,139654956302420),(1654,1144037462735388731),(1655,11363577191111296720925),(1656,1080995314088116392),(1657,1071986469458256035),(1658,240186059693386569948638650393),(1659,12544222869869724082196),(1660,66526963736632),(1661,9371810780636921716795),(1662,29319587364915352709799961),(1664,139654889177147),(1665,139653009899579),(1666,1071983719337238694),(1667,139650056806452),(1668,12544200349672429494291),(1669,12617996333166656446483),(1671,16710795271),(1672,66526963474457),(1673,9150458854554958168184),(1674,7158120419303244300328),(1675,123159329726664),(1676,66498779238544706291056787),(1677,869299743725355060),(1681,98966449619093),(1682,855785096552505507),(1683,1333096279584350215),(1684,1071983718196240559),(1685,12986944728738331992096),(1686,12544222867670566346781),(1687,128106796474565),(1688,1657386792661680173),(1689,77682819034727140338393290),(1690,1391682111429992518),(1691,9777116656828877504516),(1692,2924887),(1693,13624737989),(1694,999917328266616985),(1695,1657386790648651824),(1697,1116998264529788969),(1698,77380587521267891393192096),(1699,193140408490507962174721302534),(1700,188022394642439),(1702,77380144799410672119685280),(1703,8302003213204337139848),(1704,202317723713553),(1706,77379554490089514531823769),(1708,4169459615997507575881),(1709,990912328102273171),(1710,138555109113912),(1711,70125667436420724566597785),(1712,71939794188721405495181474),(1713,563008783803654217),(1714,123158322856032),(1715,15033172026),(1716,15033409632),(1717,1148521271623344298),(1718,3023205),(1719,13171484235866900537385),(1720,231454445838377),(1721,104466155413658),(1722,623979815249787191905165213850),(1723,12544200349122673680409),(1724,77380144799410672119652512),(1725,126458200121541),(1726,72846340934460285912662152),(1727,990912328102273181),(1728,12544222869319833788441),(1729,139653681234011),(1730,75264524574546076341141640),(1731,195720317935661),(1732,986391685037899923),(1733,240188780772717486579110027289),(1735,1058467972988494019),(1736,8855310942778535420013),(1737,1724175665335251888982071854546948),(1739,1148554809076883643),(1740,9187528014428489965762),(1741,1153061708111863998),(1742,12581116359116990382112),(1743,240188780772717486579781115929),(1747,8191345281054069194898),(1749,37782068138248203017822249),(1750,15385021457220860551193),(1754,554662426678361923099286470792),(1755,1116999371088609368),(1760,77379554359468630516039833),(1761,1116999371088609336),(1762,11437553318590484504614),(1769,106389641527147773230243913),(1770,1153061707440677054),(1771,1148541614736023739),(1772,71938207566063035659657382),(1773,1139516821349032106),(1774,1148557006153932970),(1775,8120623145),(1776,188180185631259202587132502020),(1777,8265105222005637136505),(1779,70729171056983362176868514),(1780,7707947069839072812416976479559772),(1781,1612349146651091023),(1785,9187564034978299257016),(1786,217894373905014531829954412552),(1790,1153061705091506347),(1792,1148550412104376542),(1793,1144045709878091958),(1794,1071985917487964335),(1796,552186547448575603512116961416),(1797,1058450378587496602),(1802,9482743478550726877376),(1803,8781695141206178521257),(1804,1148521271623278762),(1807,1148550412104114359),(1808,11363464596172608692259),(1815,1148548761762881719),(1816,1013430327111508121),(1817,7932969249239876427929),(1818,968380035307593881),(1819,1148550411768807614),(1820,1080969476504428716),(1822,12618009845614873600022),(1829,12544348973408136634436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd941d1c1e705e1 0x41c5d0c0351563 0x12dc1ed808d173e 0x48c2b18457030a) (w 0x14bc2938531192e 0x277c5158997140a 0x18241188b9e830b 0x18fc5f38ba78e3e)) (q (w 0x11242b1843300be 0x2f9635387290d52 0xd9431f805f020d 0x10cc334871f174e) (w 0x2ac25d3cb9f011a 0x18403181070672 0x2345cf8035174e 0xfa425b8be50a52))) (q (q (w 0x104420d8185075e 0x287c58a80d10d56 0x1b143968a4300fe 0x1ca451a80230d86) (w 0x1a9c3548ba90f96 0x1fd42988b5a830b 0xf342b083ef0a4e 0x11b43bf8a13096a)) (q (w 0x6144f984d5076e 0x290c011807f143e 0x28ac3e587290d8a 0x22d447d893b1752) (w 0x1aac51a8a05132e 0x27b2011c6a90d4e 0x212c5eb85c91802 0x26144e6805d10ea)))) (q (q (q (w 0x18745a68d6880ff 0x60411e81ca830b 0x17344b68b8302ce 0x212c6b88bfd15d2) (w 0x17443a8877107e 0x6144c389fb139e 0xfba03fc61d00fe 0x11b41db88750fee)) (q (w 0x275c4f5805d09aa 0x1fc4c789fd1446 0x3c44e407f8c3a 0x1545758c331852) (w 0x28045a689ee830b 0x1aa4355807f144e 0x1b0c39683cd0046 0x2e84457407f8d8e))) (q (q (w 0x61403f841b07b6 0x325c2b1810708ae 0x149c04681230a62 0x1aac0688b150a5e) (w 0x1cb401186a90d4e 0x1fe02a84b70d86 0x11620c2cb551a49 0x31a1fdc3fb0802)) (q (w 0x154457889d030a 0x27ec29c8a16830b 0x164c51140fd81fa 0x30a44714539931e) (w 0x181c5db4593976e 0x1aac29c85c90c82 0x14e642580230e5a 0x14e40608593115d))))) (q (q (q (q (w 0x14e602a8023096e 0x1b744c5805d13a5 0x190430389fe8b27 0x27f450085c917ae) (w 0x21d442583cd0a72 0x1fc35480fd0b26 0x14e635580230e5a 0x1c7c2c9c2310c1d)) (q (w 0x2c457477f8cd2 0x13545fa47cb80aa 0x1dfc3e549eb876e 0x1a9c29c86370eff) (w 0x1dfc5754539896e 0x1f2a3bfc4b70046 0x288e38f86090462 0x1c3c30282f111c5))) (q (q (w 0x18c22583391446 0xebc21a843100c2 0x14e221ac4b7096a 0x1aac39684350efe) (w 0x10d601184b50d4e 0x41a29cc055167d 0x14a41788605811a 0x18403184490672)) (q (w 0x1f2c33482330866 0x2cfe30e89c48eff 0x1c3c3bf4ba18dbe 0x1fc1d7872d0d56) (w 0x12d425b8539086a 0x1b7c4c0477f8d4e 0x2ea602f8562974f 0x72c294817d0892)))) (q (q (q (w 0x61402489210022 0x1b0c35486a70d56 0xebc25b85390d8e 0x10ca0c2c055096a) (w 0x5fc03182131446 0x304023889d02ca 0x1f2c118822b030a 0x1dfc38f881716aa)) (q (w 0x1fc2b083af0836 0x1b0c21a80d1162a 0x1aac25a84b70a72 0xfa203fc6a90d4e) (w 0xccc44b8411075e 0x10d60918106830b 0x22ea363c52f0a4e 0x1dfe4c189810602))) (q (q (w 0x22ee14782a112c9 0xd4a4b2c16d12cd 0x2704489899b11a2 0x2dfa511c9c512ce) (w 0x13045c74b55851e 0x2e3e36e898a96ff 0x26425f2c4490865 0x141c2084be78db6)) (q (w 0xedc6074bf58bd6 0x10641d58b3c9803 0xb6416b80491b0a 0x11e42838df30b5e) (w 0x265a617c0550bd6 0x1aac3538c498db2 0x33a621783e29963 0x32c44cc8581171d)))))) (q (q (q (q (q (w 0x32c635586a7132e 0x59267fc6d91331 0x194439a4d0d833e 0x347e37289809a3b) (w 0x4140328a8b00d5 0x154217842d0206 0x57c6ec817e9a43 0x352e40b85d69a83)) (q (w 0x265a6a9ccb11319 0x355e35586a70db6 0x1aa44c3853f1aa5 0x354e35586a7132e) (w 0x265a6c6c1a30bad 0x13dc2b04d9599fe 0x26046f4890c9b43 0x129440c88710dbe))) (q (q (w 0x17544c483cd0982 0x1aa44c38b010bae 0x26346a98565132e 0x264438b86c31962) (w 0x2c0635386ab1aae 0x165c4678141195d 0x21c441886250b2a 0x129432588191632)) (q (w 0x115420883cd109a 0x130430388cb08a2 0x261c4648989030a 0x15944cb88930d52) (w 0x355c4c8898d1aa6 0x1aac4c9898f0d4e 0x6142c28b8e830b 0x1b0c36289831602)))) (q (q (q (w 0x265c65887170e5a 0x2e9a0c2c6ab0d4e 0x1a9c4cb890d06ca 0x26120c2c1850d56) (w 0x261c4c981850eb6 0x26346a985650d52 0x352a0c2c6ab1962 0xd7c48646258bbe)) (q (w 0x24346118ba68eb7 0x1a9c4cb81850e52 0x65c5a141858d56 0x265c0c28cfe9127) (w 0x1a820c2c6ab0d4e 0x1542d1814b10ba 0x2e3e3348cfe9603 0x26440c28ba7921a))) (q (q (w 0x1aac35389971aae 0x26445d3871e830b 0x1b644cc81851aae 0x61635586a7132e) (w 0x26640c283651219 0x265c36f86d91302 0x321a0c2c6ab0d4e 0x1b844c84ba785b6)) (q (w 0x352e12b83a09963 0x104a6a9c24b0d41 0x17bc3524d57808e 0x36960a685b69b47) (w 0x265a6d4ca4f0d71 0xd9c4864daf8dbe 0x36ce37489909b63 0x36c44bf875b1b51))))) (q (q (q (q (w 0x2fda6d8c185132a 0x1b9c4c84bf788c6 0x36ee14f897e9b73 0xa7c4c18d1b12fd) (w 0x265268dc9450562 0x31226dec1850d6e 0x3292624c9870d5a 0x17bc57e4dbf808e)) (q (w 0x293c1ab8d1e9b8f 0x26546d8899912fe 0x13146244dc9830a 0x372414380c31312) (w 0x6144ca890d102e 0x346c1468db11332 0x36f435c8185132a 0x1822624c185132a))) (q (q (w 0x40c17b4d1b83ca 0x36f624a85289b63 0x26626e4c6e31331 0x13c423e4dcb8dc2) (w 0x1c7a23ec5b30b6a 0x4c0644dcd8cd6 0x3746062828a9b9f 0x10c26ecc5e70bad)) (q (w 0x1d040034de5875e 0x8c40f7400785ae 0x15432d88a29bd3 0x2c00787ea9bdb) (w 0x34c26f7c055001a 0x8cc0f74d318486 0x29226f8c60d0c0e 0x29126fbca1d0dc6)))) (q (q (q (w 0x287a6fcca430db2 0x28826fdc6d90dc6 0x37ee6fd8a4b0dba 0x21646ffc6d91049) (w 0x38361a4870a9c0f 0x2d5a707c54d0a59 0x18c0be4e118992 0x384e00980110792)) (q (w 0xdc408a87790fa9 0x9ac230813903f2 0x9ec01281af04ce 0x1f0c2e585cd04ee) (w 0x211455a8a710f62 0x6240b685c11076 0x2bc44d740258522 0x48c3024115934e))) (q (q (w 0x176454085d68273 0x3c68a41f980aa 0x10b4295446180aa 0xc8417480651116) (w 0x31a295c0550646 0x1f5625a84bd09f2 0x345602a87e90c11 0x276a42dc05510b5)) (q (w 0xa2a70dca450692 0x1d5270ec7171282 0x15460a4e23926a 0x1540078d12982b) (w 0x24e15180929a27 0xa2a712c21102f9 0x192713c28301be 0x38a602a85510a9a))))))) (q (q (q (q (q (q (w 0x2cba5e0c2c31781 0xec2ed4e2b902e 0x2054005800f001a 0x2c0844e2d80aa) (w 0xbcc38c82330a42 0xd6438b870505e2 0x19271dc0550e4e 0xbc417981e50206)) (q (w 0x1543f14e3f80aa 0x1fa602a87e88fc7 0x192443c055110d 0x154540406580aa) (w 0x12e02a804a9503 0x2aba024c0550091 0x1544454aaf80aa 0x223e02a888e9117))) (q (q (w 0x2172319c0550c65 0x154448485d80aa 0x225602a88949123 0x2a007c055001d) (w 0x154006400b80aa 0x228e02a88a2801b 0x22a2452c0551149 0x1540d048a980aa)) (q (w 0x22be02a88ae8343 0x12455c0551155 0x1545c8400580aa 0x2a2e02a8a8a9723) (w 0x287202ac05518a5 0x238a629ca290a66 0x19740054e418a2e 0x372e6e589909c87)))) (q (q (q (w 0xa0a0fdc20103f5 0x1b9c506420186aa 0xc8c19080649c8b 0xc5c18a80649c8f) (w 0x393633587169c93 0xe061c087130b69 0x26f20f4c1e90019 0x2672727c6e90dce)) (q (w 0x251a728c2b1053e 0x3946728894b0536 0x12d23cbc3210f2d 0x2bdc1334e5389da) (w 0x10b40324af786f2 0x395629485270206 0xc96193832500c9 0xc9e34c868f042d))) (q (q (w 0x14f4548816f0621 0x2f5449c853f0a82 0x3ba188cd8b0166 0x1c5272bc04d0a1e) (w 0x19ac3e54e598e9a 0x39761b382829cb7 0x82c12e4e5f8346 0x398e36d89ec9cc3)) (q (w 0x97a732c2b717d1 0x97e0e881cf0416 0x399e3bc87670089 0x3c005800d10d5) (w 0x39ae093814e9cd3 0x37c215bc2b71871 0x1f2c1434e6d885e 0xad640b82b506b6))))) (q (q (q (q (w 0x2092737c2390019 0x8e4738c00b001e 0x39d611586a09ce7 0xbca73bc88f0e09) (w 0xf842ee4e7986aa 0x39f64a085d89cf7 0x3aa739ce6f1ce5 0xdea73fc2c3009a)) (q (w 0x136c4a6437b8612 0x39ec01b4e8189be 0x396e1458dd11cb6 0x181a73dc3e10075) (w 0x9340e44e83885e 0x3a1e0cb82889d0b 0x16a744c1970515 0x12cc653405b8cc6))) (q (q (w 0x396e0d1828b1cb6 0x3a2e3f286131add 0x692746c0bf05c5 0x5146f04e8f846a) (w 0x5d41394de18286 0x3a4e332871e9d23 0xec2598c4791661 0x19743e54e95888a)) (q (w 0x3a66606852c9d2f 0xe641ce82bf02a1 0xcac2aa854906aa 0x18c23d4e9b9116) (w 0x9642f181d09d3b 0x3a861ad839e9d3f 0x114c2dc4ea3849a 0x1d146a64ea5889a)))) (q (q (q (w 0x39c60068e709a9b 0x1314516857f1429 0x1d146d24ea789ae 0x5b415081b09b4b) (w 0x18403183368363 0x3aae04680cc9d53 0x36c2756c23506d9 0x18ac42e8eaf90b6)) (q (w 0x10b44514eb18c12 0x1b645cf4eb380ca 0x39c275bce711d6b 0x298413b4eb98db2) (w 0x1fae36f87ea9d77 0x3af6081812b05ed 0xa3414a82871221 0x3b0619180649d7f))) (q (q (w 0x291a761c6ad0791 0x25fa762ca3b0db6 0x28426d4c9951b52 0x1adc4d7895d192a) (w 0x2bac2514ec78f8e 0x3b265f389968947 0x2832765c6db145d 0x281a507ca0f0ede)) (q (w 0x1b8451e4ecd90c6 0x1adc5234ecf9496 0x28ec3708a489da3 0x28b429a8a489da7) (w 0x28442b88a288a6b 0x265c662897a9dab 0x1b6436d8a3e9daf 0x281c2608a149db3)))))) (q (q (q (q (q (w 0xf3c5064edb945a 0x26641a989b29dbb 0x24fc47f897d146e 0x284c2b88a2a9dbf) (w 0x944cb4ee19496 0x24ec51a897b1362 0x33144cc4ee391f6 0x2922772ca4912fa)) (q (w 0x1b6451a4ee78d6e 0x3bae3708a3a9dd3 0x16ba776ccbb0d81 0x1b644bd4eef8e5e) (w 0x3bce66d8eea9de3 0x3bd603081070a59 0xccc00880150792 0x3be647e8ece9def))) (q (q (w 0x3bee20483f90969 0x256a77ec35d1cb1 0x276c4c98a2719fa 0x4940554a27938a) (w 0x28a277fc0ef01e2 0x294c4f88a110992 0x3c0608f81068993 0x28f2781c3670019)) (q (w 0x3c1664789c90dd2 0x1822753cea7140d 0x2722783c2390462 0x2782784c8fd0dca) (w 0x2742785c97d158e 0x3b3a786c96f158e 0x3c3e3578ecf9db2 0x3c464f08a6d1365)))) (q (q (q (w 0x14b2789cc331d9d 0x3c445244f1585d2 0x1d2c17487049e23 0x1ae278bc57f0a5a) (w 0x2fe44ae4f199ca2 0x3c644ee8a11135e 0x3340778ecd1e22 0x5fc0e085ef1e2e)) (q (w 0x3c4c35780ab02ca 0x205c2b28c330022 0xd841b2835703ce 0x184c5214f11801a) (w 0x2eb2575caeb147a 0x3c442f88ecf0d5e 0x3440b81e706ca 0x30cc204840b0a4e))) (q (q (w 0xccc1e3806100c6 0x2eb677b80150792 0x59277bc3650019 0x59c55d4f1183ce) (w 0x312426681651d8e 0x102c07586b10d52 0x18406683c50812 0x3c0408e85810b0a)) (q (w 0x303474c8527020e 0x54008833b0766 0x3c0c1188235175a 0x31c44d94abb9e0e) (w 0x2aec3568ef89e07 0x284a55dcf07175a 0x3277cc9f3165a 0x1ab47674abb9576))))) (q (q (q (q (w 0x2eb400683651e37 0xc2460b4abb9576 0x25f44f08bb50522 0x2aea5d6c9991366) (w 0xf1a55dc00d1e0e 0x27fa78ec3f90756 0x11341e54f1f963e 0x4c4694f21880e)) (q (w 0x284a791c3c70796 0x28aa792ca05163e 0x28b2793ca0515e2 0x27d45258bb5169a) (w 0x22c7804bb5940e 0x292478189988117 0x48402b83c89e03 0x1c4438286af065e))) (q (q (w 0x1ba451f4f0386be 0x1b844e14f299396 0x3ca67948f2b8dca 0x3cb650a8b1f1491) (w 0x3c142938f031e51 0x1a82781c3330a5a 0x234c1e44f2f8e76 0x14b4469c00f0016)) (q (w 0x3c0e7818f318666 0x3cce58f84db13c9 0x281c5168af11491 0x1ae413c89ae9e6b) (w 0x2bc451d4f378f92 0x3cd407f86e113fe 0x29565278a549e73 0x29544d7828f13b9)))) (q (q (q (w 0x3ce639c8f389e77 0x27644d58bf912b1 0x102c37080eb141a 0x17cc2d085a51d56) (w 0x3c043a58f171d9a 0x324435385dd1e72 0x159476786af0e0a 0xd84296852705d2)) (q (w 0x8e411a835706ca 0x168678183331e3a 0x1fbc2d2c18914f1 0x17942f8801708c2) (w 0x2ad458f8d130bd6 0x185c73485bd1076 0xf1c4348823157a 0x3c00587cb173e))) (q (q (w 0x3c741d983631222 0x3c005821c97f3 0x282e26a8a0a843b 0x3c0c55d8bf91d9d) (w 0x3c543824bf98b42 0x3ce644e858a9e2b 0xf1c204852d020a 0x2aec39c800f0666)) (q (w 0x149c78a87110b42 0x3cf6781833317f2 0x1c4478b821d1e59 0x227210ec5271e2a) (w 0x3c1e3858b0812 0x87439e852d020a 0x168455d8f3d1d9a 0x2fe42938f150e22)))))))) (q (q (q (q (q (q (q (w 0x3c543618f030666 0x8761998f0317f2 0x1686203844d08f5 0x1d725fcc6b9138d) (w 0xeac1f1475d8612 0x3c5e36f89c49e07 0x227279ec3f91e05 0x266279fc00f0016)) (q (w 0x291a7a0c9b3052a 0x3d164e38f438dbe 0x3c127a3c9651301 0x3d2e10e8f498d5a) (w 0x3c7a6ccab173d 0x1ab476783651e9f 0x3d2c55d8e99020a 0x1b844ec421d843a))) (q (q (w 0x3ac13f80f29e97 0x3d46655885884ff 0x185651f86151489 0x3d4e4fa84c31429) (w 0xe127aacd011391 0x133c4fb4385870e 0x1b945244f5793c6 0x24227adc9c71eb3)) (q (w 0x13144344f5d8ce2 0x12d427d89209ebf 0x1b6c5254f61897a 0x30342934f63947e) (w 0x3d9e11c86069ecb 0x3b1a7b4c3331e62 0x1b7c5254ec7907a 0x3c247b6c9cb1ed7)))) (q (q (q (w 0x3dc636c8a469edf 0x3c1c10e4f739492 0x3dde358890c9eeb 0x3c7bcc00b1bc5) (w 0x37bc36f8b9e9ef7 0x39c27bfcf751efb 0x3dfa7c0cdef0dca 0x3da610e8f690d5a)) (q (w 0x3dfe2f585e50ce5 0xccc30682ed0a59 0x3b1a7c1cf69043a 0x11942de8d1311be) (w 0x1ac4354849b1892 0x5c6b281530c3a 0x1824387865b0b5e 0x12ec01a833b0766))) (q (q (w 0x363c035803b006e 0x79402f836306b2 0x2e7c20484071caa 0x2a7c6c7806b0d5a) (w 0x37fc55d821d1ed2 0x1ac69d86ad173e 0x2aec6c78a9f0a4e 0x237e7c18f69043a)) (q (w 0x1b646ffcedf1489 0x1fb41a98f769d8f 0x20ac2f585f1002e 0xac3ed8b9f1ef6) (w 0x34ec13787ef0d5a 0x29643038f3d102e 0x1c4c2c285811222 0xb9410e8abb06c6))))) (q (q (q (q (w 0x3da446f8f750016 0x3ad4739402b9f06 0x381a3edcd3b0c0e 0x87455d87db077a) (w 0xac7c18f750016 0x291a015cf830d5a 0x8765028a13163e 0x2b4435b84891405)) (q (w 0x29342e087db9086 0x1c0c10b81670d4e 0x161400782310456 0x3ca42a4888b0a62) (w 0x4c21a8f050a5e 0xac1d98333167a 0x10d621a852e91bf 0x296651584cb1425))) (q (q (w 0x3c55dc00d1ef1 0x25ea76fcc151ce7 0x277c51a8a431112 0x3c12444c9c91362) (w 0x237e01588df0a9e 0x37ba73ac2391ce9 0x1b7c4e34f698dbe 0x32ec47589dc9eeb)) (q (w 0x2cf4009843491d7 0x1b7c5114f798666 0xbf4444477f8efe 0x1dfc4e489df132e) (w 0xac24c8f788eff 0x3de647c89c89113 0x3d9c24c800f1679 0x237c01588890a3e)))) (q (q (q (w 0x137c26289509113 0x25460b2806a91bf 0x290a7b3c2390e29 0x27cc5098a351942) (w 0x1b945034f83947a 0x3e1e2a580649f0b 0x10d6009842f0869 0x18221e1c4930785)) (q (w 0x3c1c0f284938ce6 0x3e2e59e802a9f13 0x3b127c6c5850969 0x12647c54f8f8d72) (w 0x2a0438a4f8b8056 0x3cfa7c8c5851f1a 0x17bc1e24f93801a 0x29142cf8a4a9f2b))) (q (q (w 0x3e5e1b2800e8b3f 0x3b3c7cccf07001d 0x3e6e4448f8b1f2e 0x28b47cecaf1140d) (w 0x2b1c26b89729f3f 0x3e7c35b8ecd1e96 0x26bc68e89dc9f43 0x292451d89791466)) (q (w 0x2efa68ec3611f42 0x1abc055827f05c6 0xdb400a801302a6 0x9fe7cb8d1d1f26) (w 0x9fc5dfc357001d 0x178420584091f16 0x152422983cb0bde 0x3e6c444802b0aaa)))))) (q (q (q (q (q (w 0x34760f2860c84ff 0xac7cd888b04fe 0x9fe7c583ad1112 0x3e2c7cdcf971d9d) (w 0x9fc2a78fa19112 0x9fc7148d1d0056 0x3e2c1d688890056 0x2bac3ed85bc84ff)) (q (w 0x28ec3b78a409f47 0x283e3ed8a0f163e 0x27fa7d2ca4d1d9a 0x1f6c5078a010ede) (w 0x3e34507ca4d0edf 0xd847c98fa49f4f 0x12d429082f69f4b 0x222c190836d0462))) (q (q (w 0x3e9c7d28a0f177e 0x14c41d98fa10a92 0x9fc7c583ab1112 0xac22983cb0812) (w 0x9fc2a78f9a84ff 0x22247c58f990056 0x8c411582168057 0x2efe2f583c484ff)) (q (w 0x3e6e22984990791 0x3b3a7d0c3611d6d 0xac7cb8fa58d4e 0xae4448f8b1f32) (w 0x194651886511471 0x19443238645145d 0x22263918f048ca3 0x25ec4d8829d1ab9)))) (q (q (q (w 0x151459e4a31948e 0x160439785af1f17 0x3e9e00581069f33 0x2cf27d4c2510d41) (w 0x16c7984fab8a9e 0xac7828fab0d5a 0x3eb60b689969e63 0x34ec1e284530a4d)) (q (w 0x3ec62748af49f5f 0x27744ca86171695 0x271c51d8979148e 0x102420385ae9f67) (w 0x293c79d897e9f6b 0x257426c8a029f6f 0x20541454fb99452 0x271a7ddc00b115e))) (q (q (w 0x1ab41994fbd8dca 0x26827e0c5271f7f 0x3cc4794434f869e 0x366c69d89009e63) (w 0x2d5c4f94fc38bc2 0x1ada7e2ca13146a 0x16147a28fc78992 0x20aa7e4cfaf0b02)) (q (w 0x5527e5c7ed198a 0x17c09882051c4e 0x2c457828a9c4f 0x3acc67981df177a) (w 0x1ac424d83311c4e 0x240430483330a4a 0x196c70f8e370e2e 0x10242038f990bde))))) (q (q (q (q (w 0xac7988fc31f92 0x2dac79b87e0915f 0x27744ca833d052e 0x32e44e38979135e) (w 0x4f40aa80ef015a 0x3f2c4024b6b85be 0x3acc0478cf31c4f 0x2dac65281310196)) (q (w 0x1ac424d833105be 0x181c71b83330a4a 0x3e642f7840b0cb6 0x10241fc8f8d080e) (w 0x22bc0158f311f92 0x2dae3988716915f 0x3cc432d802b115e 0x344c662890c915f))) (q (q (w 0x22ba79bc00b08c2 0x22c29648af9f36 0xa0c74680369f87 0x78c3064e8d8516) (w 0x3f2e0f486089f93 0x381a457c8af1edd 0xd244cd4fcd801a 0x390c0834fcf936a)) (q (w 0x18429686071c87 0x3cc435683c90666 0xf1a457c8af1f56 0x3f462f78f318d5a) (w 0x29347e9c6b71d89 0x3f5e79d8da89fab 0xccc29385811fa9 0x19ac0cc85dc9fb3)))) (q (q (q (w 0xa2c16189149fb7 0x3eec7eec1970506 0x18340f48df09f77 0x3f7e1e4833300c6) (w 0x3f864b38cc51301 0x24227f1cced1eb6 0x1c341378609045e 0x1ac47f14fe59b36)) (q (w 0x3f967f28e929fc7 0x17d41fc8fdf1fc6 0x3c14457802b0bf6 0x1843338fa69fc7) (w 0x34ec1e286071c1e 0x27021e2c5e91fbe 0x1adc7a24e0f8dbe 0x3df27f3c4cd1fbf))) (q (q (w 0xac38f8fe98cd2 0x77c3044feb9e0a 0x2e8437a4fed8cd2 0x3bc16a81529743) (w 0x3fac7b7446588ca 0x265c5b6895e9fd7 0x3f2c0354fef940a 0x3fce0c981649fe3)) (q (w 0x3e9a7fac6691965 0x18429686070cd2 0x32a7fbc3c90666 0x23c0e48b4305aa) (w 0x149410282270e9a 0x182438b806b02fa 0x3fb43348fcb0c0e 0x32c55d8c148197))))))) (q (q (q (q (q (q (w 0x3e6c7fb849b0d62 0x102c204802b1f1a 0x3f8c1e285f307f2 0x32e7f588af1e0a) (w 0x1aa1e2cb8f132d 0x7225c7c1df1fe6 0x1b944e04f9b82e2 0x3fae37289c49fc7)) (q (w 0x3dba7f9cfe30c8e 0x3fb403240cb8196 0x16c408e8fa71fef 0x14a42048407085a) (w 0x3e2c2c08faf0a4e 0xa5415589469ff3 0x3dcc35c83c51ff7 0x3e9c14281df0c12))) (q (q (w 0xe4c35880650c0a 0xccc2d8811d029a 0x10242038747085a 0x3ebc7da85270a52) (w 0x32c7fc8f8b0056 0x17721c9c8af1e0a 0x199c3048fb5845e 0x3ff40058fcc9ffb)) (q (w 0x3fe41c9857f1e7a 0x18321c9cf050196 0x27227e6c6070466 0x7227fec6e50db2) (w 0x89c4368fff9646 0x2f644d85001845e 0xa3414183c5052a 0x400430482370d72)))) (q (q (q (w 0x3dcc7e683330d62 0x17cc2fa840b1d6e 0x32c7fc802b0726 0x28ea065c8af1e0a) (w 0x2fe45ca83938dd2 0x8ec0d186af11d6 0x54c65380eb03e6 0x2b54335860504c2)) (q (w 0x18c204840b0bd2 0xf241e388d300c2 0x14b47e186ad1e7a 0x22bc0158585181a) (w 0x9860658fab1f82 0x14b430284b90b15 0xccc78e80610812 0x3eac7e083c9078e))) (q (q (w 0x32c35682610196 0x2fe435b839284c3 0x25721e2ca4d1fae 0x280c4ca88eb9272) (w 0xb5435c89051422 0xbec11b81c9051a 0x1c9c12687050e2e 0x384c35786ef078a)) (q (w 0x16147d386af1f76 0x3ca408386ad0aca 0xf2419980610a5a 0x17cc2fa840b0d5a) (w 0x3f04457802b04c2 0x3ca2130c0cb1f56 0x3eac7e082610b02 0x446f842618196))))) (q (q (q (q (w 0x184031852d020e 0xf167d583c90666 0xf12457c089006d 0x32e13080cb0d5a) (w 0x9864848ca71135 0x319a1e2c393138d 0x2f661cc839d05aa 0x7ba709c6df137d)) (q (w 0x7be02f810100d6 0x3fda1a6c12b0699 0xfba7d5c00b0202 0x11b41e78e4b158a) (w 0x27dc269894e958b 0x131c4ae48df91be 0x237e46f8a111406 0x27b46688edd07dd))) (q (q (w 0x25443394cd1945e 0x27824a8c6091282 0x6276ec999054a 0x59200cc0370072) (w 0x7a44a84fc183d2 0x400612482169ff3 0x26d2801ced51491 0xd0c4eb50058692)) (q (w 0x14fc4dc43439382 0x272a803c9c9137e 0x1f2c1444cfb99f6 0x36c1455009902a) (w 0x15fc293500b8506 0x28ac5fd89f2a01b 0x2fee51a8a131486 0x26ea615c1891855)))) (q (q (q (w 0x3b2807c9b9163e 0xa347db80c302a6 0x404635b86b911e2 0x27da6eac72b1ba9) (w 0x279666689e51416 0x26e44e28ac51375 0x26dc4e489bf1382 0x1b7c51549f793ca)) (q (w 0x5b456088c29417 0x14fc4bd89df132e 0x18745a54ac19416 0x25b44e78987158b) (w 0x1aac5608a051402 0x1bc2560cdd5200e 0x265c0b686f18982 0x282c36f897b1426))) (q (q (w 0x2d2e36f8a049417 0x1bc44dd4a0b9416 0x282c7a389bf1372 0x282e6ea8ac10d56) (w 0xe641ce82d902a1 0x1aac38b8ea919e2 0x17c47c68a0b0e5a 0x18403184090bd6)) (q (w 0xecc1e483c71e3a 0x282e01580cb1baa 0x288e36f8a231301 0x282e06586a91415) (w 0xf1a560c6a70195 0x3aa62f28ccd8d52 0x26ca505cac11415 0x29144be89e1043e)))))) (q (q (q (q (q (w 0x2f7210fc9cb146e 0x282c7b74ac19f9a 0x266456289e097bb 0x272c5258a4512fa) (w 0x87c5254ac59e12 0x1cd63238734843f 0x290c4bd89df1362 0x1a9c5ee4f47946a)) (q (w 0x196c75940cb8196 0x3bbe2c08eee97bb 0x3d32809c6bb1475 0x3c440065015801a) (w 0x405e2c085269e23 0x406678881931d6d 0x356c80b8f131c0d 0x3c4e06583330d5e))) (q (q (w 0x1ac7038abd1575 0x3f6255dc82b006e 0x2aec6198ecf1f1a 0x1abc78e83331ab6) (w 0x291a789cf130196 0x14fc51450179e4e 0x1adc3ed8a03148e 0x3c4280dca4d0b82)) (q (w 0x392a80ec00d033a 0x21ac30e84c11676 0x21a400b8859106e 0x3fc29f89fe90d7) (w 0x2e5a725c6db0dea 0x290c51e89df0c86 0x217c725897b146a 0x16f454e883d10ee)))) (q (q (q (w 0x1aac789487795d6 0x392c20483c69c97 0x16047674b3d967a 0x3c4e2c28ece9c97) (w 0xbe259ec6b11679 0x32b4509501f83da 0x386e70d89aca043 0x265a811c06b1eb9)) (q (w 0x3eb44bd5025998a 0x409e75f86b89f5b 0x19ba0dcc1b90475 0x3e0a814c7171952) (w 0x592588cbfb1622 0x1ac8134f8383c2 0x20ac4028039006e 0x3c442e88260a04f))) (q (q (w 0x67c00645d1a04e 0x5fc2e8502b9e22 0x3c7403185e91ab6 0x2cf41e483c70666) (w 0x19ac13045d18196 0x161479e9027001a 0xc8476750279eca 0x3c6a816c1e105e2)) (q (w 0x174474c8105204e 0x26aa2e8c0cb167a 0x28ec78dc99118e2 0x40be6ad8e06a04f) (w 0x19941fc8c6b07c5 0x381a7f2c02b1fca 0x32c01390318016 0x40ba7f2c5d11fca))))) (q (q (q (q (w 0x111c76150339a76 0x3efc6ad50358a4e 0x17a47984e279c4e 0x32c59e8fe51c4e) (w 0x32c2e88027001a 0xa5414488648ba3 0x389e01b8039051a 0x14a4223810300c9)) (q (w 0x356c6e14f318a4e 0x2cf44028e27181a 0xac6068d5b1056 0xa347c74dc38196) (w 0x1940b882470392 0x64c0818fd90782 0x28427c7ce99001a 0x1ae450189af11d6))) (q (q (w 0x3aac6d48fd701d6 0xf040558fbb11d7 0xc846ee806502a6 0x79c17882fb1f1e) (w 0x3d942b28581001a 0x102420583f91f1a 0x2cf401585f50be6 0x40c6e180110ba2)) (q (w 0x3ea26eec0cb1d32 0x409a7b2c6630e62 0x3ea67718f8f8db6 0xce4125823b033a) (w 0x198c0f382f11eca 0x40c17283b31dbe 0x327cccf991d32 0x101c7c68f9900b6)))) (q (q (q (w 0xac2fc840907f2 0x32c6e185d1167a 0x93c11d44079bba 0x3433181e70326) (w 0x32c0158ddd080e 0x40b479844079b86 0x3bfc0a788ea9bbb 0x64c755823b038a)) (q (w 0x15942bf800d1f76 0x5927ccc0110156 0x3efe0ca82830382 0x64c64381c11e21) (w 0x23ac25c800d1242 0x17d47cc81531f7e 0xfe420584090cda 0xc6417582fb0aca))) (q (q (w 0xc8403283c10156 0x40c00885f31d9e 0x101c6ee8c0d0a5a 0xac59e85d11b86) (w 0x21b478840118196 0xac00882f11916 0x460658dc3167a 0xc540e0ccdb1d89)) (q (w 0x17bc0f082f10642 0x2cf40158faf1e62 0x377600880cb1b86 0x3b9a798c4071d9d) (w 0x3bce7798a491d4e 0xc8418c80650782 0x322c0bb8f109f33 0xac2fc8f9905e2))))))))) (q (q (q (q (q (q (q (q (w 0x17442038dc3167a 0x3774606852d0206 0x8ea203cf310196 0x3f442034dc38326) (w 0x20aa008c0111e62 0x32a4006440799b6 0xc541088407114a 0x79401582f1153e)) (q (w 0x2cf400880cb1caa 0x3eec52a86b89bbb 0x30a47c68d13121a 0x2a7c18a821112a2) (w 0x37747ca82f103ca 0x7947d78d2f0812 0x149c2948e55088e 0x17440658b3d0056))) (q (q (w 0x2a1c00549518022 0xbac3064a55820a 0x14941794c298a5a 0xbe40f590309bbb) (w 0x3cc66148525203e 0x40bc7ccc4471c7d 0x29545b584069f7f 0x24025b5cfbf0cb6)) (q (w 0x2dac3828ec3088e 0x440658b3d0056 0x21645ee8eb896d7 0xf1c6ad86ad00d6) (w 0x17bc0308063088e 0xac63b8b6b1f2a 0x101a5b5c0110196 0x7ac03283170016)))) (q (q (q (w 0x30a429282f903ca 0x407a203cc29088e 0x101a75ccc330a4a 0x444a88eb9167a) (w 0x101e5b5802b0196 0x101c7ca84471851 0x101e065801116d6 0xac0658ddd12a1)) (q (w 0x1c343828aba96d7 0x356c56086070b02 0x444a88eb916d6 0x17cc1fc802b0196) (w 0x2aea5b5c5d1080e 0x3ae4798858114aa 0x2dac61484471c8e 0x254420385f307f2))) (q (q (w 0x442e880cb0056 0x32c2f590328023 0x1ca461f44078022 0x17ac1e386ad080e) (w 0xac0658c770022 0x31dc6ee902e880f 0x21aa2e8c02b0196 0x37542c28a550d52)) (q (w 0x441d985d110d7 0x101c01580cb18ee 0x101c7cc8526880f 0x44065802b0d4e) (w 0x442f58ccc880f 0x4435483328ba3 0xac0658eb9205e 0x174400883b310d6))))) (q (q (q (q (w 0x1a9c01580cb1d72 0x40ac7fc45d18022 0x111c5df80cb1c0e 0x21ac361871890d7) (w 0x149c72a90350422 0xac20385d1153e 0x32203c0110196 0x30346ad8f510746)) (q (w 0x44065802b0d4e 0x356c7a845d1880e 0x101c767486b981a 0x2aee3948c2292a3) (w 0x8441e385f102fd 0x3aa436190290d52 0x21ac4a8800d1576 0x101c0088b3d0056))) (q (q (w 0x4435380cb0ba2 0xf1e1268dc28023 0x25a2203cfcd001d 0x85a2e8c29b053a) (w 0x28a2435c1dd0372 0x136c4f449519ac6 0x1ada4b4c6b715e2 0x65c11d49e99e66)) (q (w 0x2dae0ee9000967b 0x101c7674bbf862a 0x333600883ad187f 0x3f4a6b1c2fb042d) (w 0x1aca6eec3bd0992 0x774125821710b6 0x25445014ea980ca 0x293435b8a3b13e2)))) (q (q (q (w 0x3aa41dd8951a02e 0xecc6ee901b02ce 0x33342c28581001e 0xeb42968103080e) (w 0x3f6c2fd4ddd8022 0x3f641de85f31d53 0x33342c2800f1bba 0x441d684070756)) (q (w 0xf2c2f78ef29bbb 0xc8438286ad0e76 0x3774357840700ca 0x441d6852d0206) (w 0x3bce7db86b89d87 0x12c48084f318e76 0x17e479881bb1e67 0x162c39d80130156))) (q (q (w 0xac3828ed30e72 0x14b40818ddd0d5e 0xefc1dd83ad080e 0x3b4a798c0111d86) (w 0x3d462bf8fdd1de6 0x3b4c7798f331d11 0xc640078f510b16 0xefc2fc80ab1e62)) (q (w 0x4c0158ec30776 0x40c6ee86af080e 0xefe00883ad0a5a 0xc8417881dd001d) (w 0x40c6ee802b00ca 0x3b0e00883ad0a5a 0x1c143458de70bb9 0x8a437d86a09bcf)))))) (q (q (q (q (q (w 0x379c00786610bba 0xeac00a802b077e 0x37743568f21080e 0x447618063075a) (w 0x8bc11985dc877f 0x379e17886fb83e2 0x3cb47758fdd1de5 0x17ec357857f001e)) (q (w 0x379c18c86ad1d9a 0x14b41dd83bf0be6 0xeb42038ec300c6 0xac00880150756) (w 0x2c8c61c4ed39bba 0x3c862fd85f31de6 0x28a430986451ab1 0x28ec52489f11482))) (q (q (w 0x379c18c8ed31e42 0xeec1df85f31d9a 0x540158ec300c6 0x1ab435784070756) (w 0xefe00883ad1bba 0x91c382870d10d5 0x17d41dd80650642 0x1926f3c05b0be6)) (q (w 0x102c1dd88eb1ac6 0x8bc11481a30812 0x17740a985fb02f6 0x379c3358ad51fb6) (w 0x16142c0800f00b6 0xeac00a802b077e 0x4c35680ab0aca 0x14b40818ddd0d5e)))) (q (q (q (w 0x3c121dfc011075a 0xeb41df8d63880e 0x13844fd4ddd8022 0x1adc6f3c96913c6) (w 0x3b363918f289d87 0x2fe435c82fd13b9 0x23ae4758fd71b52 0x23aa5fcc5f51f76)) (q (w 0x234c5fc85dd0346 0x3ca42c287270e1a 0x3c8c204840b1d9a 0x47438286ad0d5e) (w 0x101c7e181070846 0x15941df8ddd0a5a 0xeac1d680130056 0xb8c14243bf8022))) (q (q (w 0xeb41df85268e1b 0x131c4a643bf8022 0x375476748d38986 0x3a475c02b077e) (w 0xeb42038ecf1576 0xbc25fcc3bf0022 0x1a9c5fc4da98672 0xeb42038f05077e)) (q (w 0x9441ce4bf98022 0xefc3538bf89bbb 0x39245b5806497f3 0x234e469800896d7) (w 0x28344c889ff12b2 0xe62766c9ed12ea 0x23aa769c2f1044e 0x23ae00883ad080e))))) (q (q (q (q (w 0x3c8618982cd1da5 0x5ec2fb83bb16d5 0xf3c7314f23802a 0x2c446568ecb109a) (w 0x1aa479185f113ca 0x3c7908e4d0c82 0x33342c2872d0e2e 0x101c1df802b0766)) (q (w 0x14b40818bf90aca 0x398e4758011075a 0x17dc790c6c31c99 0x21dc0ee8c508bef) (w 0x17dc1dd85e500ca 0x1b6c66845f78766 0x2c4425187f501fe 0x17dc2f885e713ca))) (q (q (w 0x33342c2800f0d52 0xefc01583b31cc6 0x14b40818bf9080e 0x128e4758011075a) (w 0x128c00883ad1ac5 0xeb41df86a70a4e 0x78417c40118022 0x14846b98e28877f)) (q (w 0x32c22983c90947 0x101a2fbc0110056 0x21de2fb80110a3e 0x3c1401584a30021) (w 0x23ae43b80110a9e 0x3f524f2c8771c95 0x23ac43b89e51e26 0x2c466b98f2893cb)))) (q (q (q (w 0x168400786631aa5 0x152444585f70e46 0x2c422d0c01113ca 0x222c43b85210056) (w 0x16862d0801113ca 0x3ca4556c3211559 0xecc3b74b11801e 0x29342d088770a62)) (q (w 0x444f2854911d6 0x1dbe726800e8b43 0x27944458b110bed 0x161401580110a42) (w 0xf2a2d0c8770b42 0x168422985eb0d52 0x30fc7c545f78022 0x1a9c2c580110a3e))) (q (q (w 0x3fd478248778b42 0x147c6b98a0b001e 0x44714802b0a42 0xbcc78249e590ee) (w 0x4bc1e4800f1f9a 0x147c22989e50ac6 0x16846ea80110a42 0x168435388770056)) (q (w 0x279672482f490ef 0x23ac00884530795 0x2a8655085629417 0x3ca45508aad1115) (w 0x179425c87cb1582 0x23ac505840907f2 0x17dc43b857f0b0a 0x148428f84530056))))))) (q (q (q (q (q (q (w 0xf2a2d0c5a10022 0xdc25d45f78bca 0x138451248778076 0x347476748eb93da) (w 0x2a867398d129417 0x3e32556c4990021 0x403a2d3cc7d0b4e 0xccc5054b118dbe)) (q (w 0x1684068854b00ca 0x41c0088453155a 0x152c199852f0026 0x2ab41e485a101a2) (w 0x3a505c01108a6 0x3b2a38ec72f0e3a 0x16f441d8ab50b96 0x1c7c0e486410302))) (q (q (w 0x5d416782f10406 0x3e8c46f86b310b6 0x17d45758065043a 0x14c41d98d1d0e3a) (w 0x19419983cb0816 0x34bc50585a70a96 0x2ab41e485a101a2 0x1c76015801108a6)) (q (w 0x1c7410e8b111e89 0xac0688a0b0b4e 0x442298d2f0b42 0x375406845a7955a) (w 0x168401585a71416 0x2e944ca45a7955a 0x29343ed86b712f2 0xecc2f786af096a)))) (q (q (q (w 0xf2c2048d2f0a62 0x114c2d085a70a92 0x21aa38ecaad0022 0x17d4336800f048e) (w 0xac1908d1d0e3a 0x114c1e485a71116 0x41c55683330022 0x169c29785550026)) (q (w 0x4422983c90b42 0xac5318aad0666 0x19b600885a10b4e 0x169e33686a70b4d) (w 0x19468e86d91ec5 0x12d4068821d0a96 0x168419983cb0812 0x19b600884531a5e))) (q (q (w 0x19b238ec83f1061 0x283a336cf6f155a 0x347420485e1096a 0xecc69783330796) (w 0x169c2d084530a62 0x19b42a785491116 0x15c2974a0b8022 0x32c2aa85a1075a)) (q (w 0x15e008866d1416 0xf0c7c584b51541 0x3c1422988bf001e 0x1c7c2e78dcd0022) (w 0x169c2d080571d26 0x3bec50740cb8056 0x32c2a4854f0796 0xecc02b8e931c6e))))) (q (q (q (q (w 0x4422985310056 0x17da015c5a70b42 0xac00884530932 0x3c01d40118b4e) (w 0x14bc08281e103ba 0x20ac6ef87ec8057 0x84419c405790ca 0x7860fa80648197)) (q (w 0x37721d6c0631751 0x1f2c03643c386ae 0x19745e1406d801e 0x3e1a2fbcf070b43) (w 0x3c1c62c466d8a8e 0x16d420685b290cb 0x283e00282f29417 0x283a531c66d1415))) (q (q (w 0x11242b14a0f9ae6 0x14bc714866d025e 0x41454f8d7305e6 0x40c21480649543) (w 0x252a556c5290a4e 0xf6c1d84ba59c62 0x182411b86729753 0x2b025fcc1ed02ca)) (q (w 0x3c1c60a4c3f885e 0x333611d800c98b3 0x1182668c3610019 0xd944888d131bbe) (w 0x354e1d8806a9a27 0x356a6b1c1030671 0x2c6894ddd8866 0x29aa689c36306ca)))) (q (q (q (w 0x191c7064a6b862a 0x1b6451a89b113be 0x180c17b4df99bf2 0xaa415989449c97) (w 0x39ce0b18bbc9cc7 0x2682765c1010a51 0x267a789c987052a 0x269a791c985052a)) (q (w 0x1812796c98d052a 0x23c4293852f0a96 0x12d452f84b70ac2 0x100c25b48f1897e) (w 0x6742494f31897a 0x2832249cbbd1ce6 0x2fc01b4bbd9e3e 0x23c647884c89ce7))) (q (q (w 0x3c7e4e78b1f13a1 0x26e2799c6e51371 0x278a7a8c9b709b6 0x3a06740894f09ce) (w 0x3147b1c3db0075 0x2ce62a28b389f0f 0x3e5623c84f10b5d 0x25d27ccc11d029d)) (q (w 0x1b847d1c991198a 0x117e22f83a49f7f 0x33847e8c1430b39 0x3c3e7878fbe9fa7) (w 0x39527dfc42d08b1 0xc42e64fd59116 0x151c22c4fd98066 0x298a7f2c62b085a)))))) (q (q (q (q (q (w 0x7d2531c0650296 0x11e43a28a630c5a 0x298e5d2899c83eb 0x29ca5d2c85b1c7d) (w 0x11e40fa8da50cba 0x298c58f8f0c83eb 0x34f44aa4da5939e 0x447f24d3d934e)) (q (w 0x1b946b34f0d8c56 0x3f9637289669acf 0xe727fcc6d91275 0x197412883571602) (w 0x277c5cf87451c92 0x782580cf090db2 0x12fc0fa41e190ba 0x11e478686b71b4a))) (q (q (w 0xabc14e82b31602 0x17e423c8f0d0d72 0x1b6479341f59e1e 0x7d677881f51603) (w 0x1c14786888f19b5 0x152439c84790d5e 0x1e5c7604da58c52 0x11d422c4ec19c7e)) (q (w 0x116c2e44f27885a 0x40065788d6688b7 0x40043578cc5130d 0x2c23050019b4a) (w 0x25b45788972a023 0x17e40fa8da52002 0x1cc1be41f59e1e 0x1ac466d4da580e2)))) (q (q (q (w 0xf042a684589e1f 0x4006315842d08ea 0x1b644bd86b12049 0x406e02181b4a02f) (w 0x7d4356901703e9 0x405e2178ba883eb 0x3052812ce291ca9 0xd5c60a502986c2)) (q (w 0x2974238813ea05b 0x11c63298dea827f 0x14c3aa8809027d 0x31dc2168e48827f) (w 0x7ac0054deb9866 0x3052817c10505f2 0x3a0c41550318bee 0x7d47b84e83914a))) (q (q (w 0x3ef40fa9030a067 0x40c60fa8eeb03ea 0x3baa81ac1030a51 0x7d481890330c52) (w 0x7940ba821683eb 0x27a47ab86b6a063 0x40de3368e54a067 0x40c618d82552061)) (q (w 0x1b644f98bf11409 0x19281cc1f50bde 0x17dc0074eaf9d5e 0x21a429f8836a077) (w 0x40fe2168c32a07b 0xe82820c42f116d 0x85a821c2d5029a 0x3cb20f1c17103c6))))) (q (q (q (q (w 0x1ae44788f2309c2 0x19747e542178d6e 0x39b600a8e6c91e3 0x14a2478c8f10019) (w 0x14a2796c5b5023a 0x1adc25f849d0116 0x36240f1882aa08b 0x18b4818504783ca)) (q (w 0x3c3623b8f0ca063 0x38fa81cd0391ee1 0x1b644f950499c92 0x3cfa825c1f50bde) (w 0x158462d504d924a 0x12fc2678a13201a 0x158425a504f8a8a 0x15142bf84e9201a))) (q (q (w 0x1b6482786b6a0a3 0x412c81c81f50bde 0x1b645e68a2aa073 0x35fa81cd0392096) (w 0x18b442e842f1c52 0x35fe4528e831056 0x411a7b8d0391ee1 0x954314903b0642)) (q (w 0x15242a78ec2a073 0x413e7238704a097 0x3b0c31487391e1a 0x3d4435b5053a096) (w 0x1ab42f790530dca 0x222c28f8d1c9ea3 0x3dc47a881f4a0a7 0x3ef481c8fd49ea3)))) (q (q (q (w 0x40e60fa8f511ee2 0x18a47238c591c7d 0x1a3478a8e8298b3 0x10b47df8d5b0d2e) (w 0x18a4008905318b2 0x3dc47a890391f7a 0x3edc370901298b3 0x53c07084bf0376)) (q (w 0xba423b85b50b5e 0x14a438283191c8e 0x1ce435790350c66 0x412c35685ef1d86) (w 0x3dc40fa85ef18b2 0x3d5a174cc591e52 0x379c2bf8e8393d2 0xba42f786ad0d6e))) (q (q (w 0x31647758f7103ea 0xb240ba81c883eb 0x39241ab839c8593 0x217432e8cb285d3) (w 0x81c721860898b3 0x1c14190805f0a52 0x4842944cb38c6a 0x3c3431480650e0a)) (q (w 0x18d419587048243 0x18a42168e768c6b 0x2df65be83989c87 0x30a47e6832d1f4d) (w 0x18a472187050a5a 0x390e0ee82f09853 0xbca786c5491e59 0x36c40818f158462)))))))) (q (q (q (q (q (q (q (w 0x1a4478686329e5b 0x18ca348c5490e0a 0x1412786c705206a 0x4827a8c5c1157e) (w 0x362441241219966 0x32ce0f2903b19e6 0x2174659865d1ce1 0x281a659c54b0cda)) (q (w 0x3b744fa86b109b6 0x3c2c35b86b90bde 0x23c27abc1f51492 0x7b417b810310ba) (w 0x3dc654f8d8f104a 0x2092809cedd0d71 0x3f2629181051f92 0x1a4281acaf11459))) (q (q (w 0x1abc80950398e72 0x292c6598ed8a097 0xbda659ca49206a 0x7d46594fc99f92) (w 0xc5433690349967 0x7d47ab8a491966 0x79481d8fc89967 0x38a476c83150c5a)) (q (w 0x292c7ab8cb3140e 0x18ac81f4cb383ea 0x3dc46c78e49104a 0x3d5c6598ed9153e) (w 0x292c47e81f51496 0xc647944cb383ea 0x1cec2a486910242 0x25f2090ccb31eae)))) (q (q (q (w 0x135c357899919ae 0x1ab45038121145a 0x1a460fa8a491966 0x3c3474d8b251365) (w 0x1abc4cc873b0632 0x2cac73a8e709d37 0x2d8474e896105aa 0x1cec44587030dfe)) (q (w 0x1ab45038a2d09ae 0x3ca2595c6af1332 0x96474d8b2b1852 0x28b426b86910bde) (w 0x1ab439d8a070242 0x7d45248f571966 0x7d47858a488243 0xd5c1898b7c8d23))) (q (q (w 0x2662595cea71ce2 0x25f47538b2b19ae 0xaa43ec89609657 0x1ac45428999029a) (w 0x94459584fd0a8a 0x15fc3a28a151ce2 0x25f42fc81211492 0x2922348c69103ea)) (q (w 0x3b923ecc1f51f3a 0x1a4451687d90d62 0x7d452588fd03ea 0x28545968a488d23) (w 0x4842f789f50afe 0x28b23ecc69103ea 0x17bc4fa87d9179a 0x1a460fa8a490d22))))) (q (q (q (q (w 0xaa435e86ad1d4d 0x29244be86af1332 0x486348812103ea 0x1f663578edd0d75) (w 0x27d45248bf1140d 0x1ab40fa81210bde 0x2f6417941218d22 0x284a0fac31906ae)) (q (w 0x11cc2d746918db2 0x2a7c7034a858a8e 0x5d40b9866d155a 0xf6c80c88ae9657) (w 0x2cac13984b51e62 0x1ae41468a8510b6 0x311c25f84c50d22 0x3dcc2f985f50d6e))) (q (q (w 0x12d23a3c1210e8e 0x1d1c7844b6189e2 0x16bc1ff8b608e8f 0x38c4152894496fb) (w 0x137c5278fb714c6 0x298e7b986b70d72 0x298c5eccb1f0d21 0xffc25a4a639ee6)) (q (w 0x1d1c5318c469967 0x15fc5ec8c468e8f 0x21923a3cf730e8e 0x29ec4cb4a638422) (w 0x2f6635886d913be 0x3dcc5808f730e8e 0x7223a3cf7317b2 0x20a42a14bd990da)))) (q (q (q (w 0x64c742454380a6 0x2cac66bc7cb1053 0x2d844e483db0076 0x22414a89970dca) (w 0x38c407980f11362 0x257c044c14d008e 0x3c9425f84df051a 0x17d462386b70d72)) (q (w 0x1b643a38f730be6 0x3f725b0c5650242 0x3c43e58ad706b6 0x26c40a680471c62) (w 0x265c155829512be 0x13f435c828d0d62 0x17cc2fa856516c2 0x48436c87471ee6))) (q (q (w 0x15fc146808896c3 0x281435889968113 0x2244af84df0556 0x65c8054089897e) (w 0x1c2c19d87cb1d0b 0x2d0c1ad87ca9d37 0x21fc4258b070302 0x3c414a89b11d36)) (q (w 0x534023899701e6 0x3c94269895f0d62 0x12fc14680890d22 0x191c5b086b70d72) (w 0x17cc2fa86d91486 0x3ba43a381211ee6 0x2c063588b008113 0x1b645158c0912bd)))))) (q (q (q (q (q (w 0x30c4928b9e9687 0x265c35c82951362 0x1d1c0448b010db2 0x2d0c09085f51ee6) (w 0x28aa3a3c0891ee6 0x1adc36c86910996 0x2260448f730e8e 0x281c71884c51429)) (q (w 0xac435889b312c2 0x1ae44f08edd14da 0xf6c80c803a8e8f 0x285447e8b2b096a) (w 0x3a9c07984c5013a 0x1ac40a68047140e 0xa3425f8a4b0bea 0x22435b87470d72))) (q (q (w 0x2c0609085f31ee6 0x137c595c6b1140d 0x22435b8b0112c2 0x3a147384b019ee6) (w 0x11c07988fd06aa 0x3c041558961029a 0xa343a38b011332 0x17cc35b86b9097e)) (q (w 0x292c0908f730bea 0x2bc459547478112 0x1d1c580ca2d1ee6 0x29ec4cc4b2b8112) (w 0x2247b989e11656 0x30c4928e709657 0x2c0435b8f010a6a 0x3dcc3a385f51656)))) (q (q (q (w 0x2582595c0890242 0x2c044cc8b2b1a22 0x3dcc0448747145a 0x1d1e23f84128113) (w 0x222580c4731f7d 0x3e247604b2b8d5e 0x2d0e44586310aa6 0x2d864c38b1f1311)) (q (w 0x2d865b08a7b1e3d 0x1ae45b08e311f6d 0x302604486ad1656 0x32160818c851b61) (w 0x2f060618c2d1781 0x1ae45b0828d1f6e 0x17cc2fa80471656 0x30243568b210242))) (q (q (w 0x21947de4c098112 0x7ac17b4c2d982a 0x1fa47de8103182a 0x3ef2742c089185a) (w 0x2243828b439686 0x32147de4e9b8242 0x3a166048e849d3b 0x356c1ff83b11055)) (q (w 0x154c216903f1f7e 0x1f8c772c0111c8e 0x17cc6048e851f7a 0x2642742c0890242) (w 0x3c2e4ec8ee994f6 0x30267428c091dd5 0x35146528ea30f95 0x1cf40a685091666))))) (q (q (q (q (w 0x2b026a2c2d5008e 0x223c02a8e85885a 0xa5482681149e1b 0x135c41b898d0182) (w 0x3c4c061904c9eaf 0x405c35b86b91eae 0x2246048d451656 0x2e5409085f50be6)) (q (w 0x18c412981e30022 0x30246a2854f1116 0x4842fa85f30112 0x3c1c692811483c7) (w 0x3d5c4c68d65052a 0x6ea08ac2d509ae 0x3c4c5e380c30716 0xfa435b86b9022a))) (q (q (w 0x30fc56088970826 0x2cac00886ad0e0a 0x2246048d45008e 0x78c09085f50be6) (w 0x14a41998e08822b 0x29340ddc47f0a5a 0x3cc07880a5023e 0x18bc3f481490d6e)) (q (w 0xb5402381e3022a 0x17cc0448c091a8a 0x302478681210bea 0x358208ac1210112) (w 0x9341c486731d82 0x36c20f1c17d0392 0x2c8408a438983da 0x2f1e3708a24822b)))) (q (q (q (w 0x2f1c3568af110c5 0x1ab45ca4bc79a8a 0x302408a8bc69ac3 0x4842fa85f30112) (w 0x2f1e3568a4c822b 0x14b47e1860501dd 0xc64447832d085a 0x29408f81ba9acb)) (q (w 0x15540a480f301e2 0x3ef208fc62f0fd2 0x222c4478253208e 0x30b20ddd0170aa6) (w 0x440dd8d65022a 0x22460482d5008e 0x17cc27c81150bea 0x11c27c811f0242))) (q (q (w 0x2246048d4505aa 0x47e09085f50be6 0x293442683cd0e8d 0x2904323854f0aa6) (w 0x20aa0ddca111daa 0x30b66ad8c33187e 0xf3420988971f7a 0x6ec3568a4d109a)) (q (w 0x3b545198a410c8e 0x30fc82341bb9422 0x359618c888b04a6 0x35947df902d1c7d) (w 0x103437289c70632 0x351402380110376 0x4842fa85f30112 0x271c2c58e548377))))))) (q (q (q (q (q (w 0x17d42f98d450dca 0x1fa42aa86310242 0x22408a811f0376 0x58c0d5411f9812) (w 0x47c77541bb845e 0x147c5604115822a 0x30260f28d88823f 0x35964c082ab1291)) (q (w 0x38264c684e51289 0x3fec4a7893d12a9 0x1adc35c8e090556 0x15242a781151656) (w 0x47e090811f0112 0x14a47cc8cb30b61 0x1ae22d8c57f09e2 0x10b472386e51aca))) (q (q (w 0x16c43a587051582 0x22408f81151656 0x7622d8c1210be6 0x2c0427887051c8e) (w 0xd40f141d98e7a 0x205c7c4800d0016 0x1c1471f8865070e 0x34444df41e3911e)) (q (w 0x78c3728d1f1292 0x3a1400881d9202e 0x4842f985f50b62 0x47c08a8b2b0112) (w 0x1ab446f86b6823f 0x47e0448115023e 0x27ea0ecc6e112b1 0x218a2d8c4e509be)))) (q (q (q (w 0x25520ecc1d91946 0x764658486395e2 0x253a49ec6ad03b3 0x1adc431c5b110c6) (w 0x22408f893c92b3 0x76208fc1151656 0x7662a7888b0c62 0x25145f586ad130d)) (q (w 0x2fae15586b8927b 0x15fc659c6ad11bd 0x12fc155894b1682 0x24f435b86b914f6) (w 0x2cac08a811f0fd2 0x1f8c642493d8112 0x1adc35688628fc7 0x22408a893d1683))) (q (q (w 0x32cc2bf8b7c927b 0x12fc155894b0e7a 0x32c435b86b914f6 0x45408f81d9127a) (w 0x4842f980891656 0x47e04481151682 0x30547838ec11f79 0x4842f980111602)) (q (w 0x7660448549023e 0x24f62bf8fd51f79 0x1eec6bb8cd50a85 0x2c0615180971586) (w 0x90c3b684710ef1 0x2c458386830436 0x2c0440c884910be 0x25c3a883b90c8e))))) (w 0x1603 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696116740),(2,999919526484476058),(3,1121528812863496361),(4,3247009803076939096089),(5,1425555),(6,1425571),(7,1597614),(8,129758010237125),(11,1080970574069645424),(12,58640023550306512717234322),(17,140204444532860),(18,2515273827054778924394453972156422),(19,1062978720179380399),(20,210470662604424519479910858758),(21,67103463572352742666379435),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,462800137686987717896536363806264349761540),(33,145140366901257),(34,145140367032329),(36,11275534473),(37,13423018121),(38,13423149193),(41,15089778950057228369924),(42,1139541013624791229),(43,9150458858954481221778),(44,1260143206203671173919431755035763291900133380),(45,1148557009375183023),(46,14020088505352482988085),(50,13691617436),(51,14942214005766452543494),(52,968374537346662553),(53,106664373272722),(54,1035949974515941550),(55,131954281685163),(59,1148550411902787771),(60,1148520721666203814),(61,954862087989067925),(62,94569476980901),(63,631424684523288057319761051863),(64,10256777031044749778965),(66,1751949734949642263),(67,1878015339741216787),(68,9372081032905629679835),(69,12483518613),(73,11363487116369768685587),(84,810733705035423890),(85,954862087519248530),(87,871548175221081536211844767821),(88,12618144951954359705625),(93,10256632915856673923090),(94,12986944727638820388895),(99,100065759912082),(100,117657945956498),(101,9298023808193998921884),(102,117659959222418),(104,9298167941526634266821),(106,31133049917344037327937561),(126,1008926177526521949),(127,15033917536),(135,841895944026637555944877654045),(136,11806208975238511067165),(137,1531272257522507853),(138,76775940180054684244058239),(140,1148557009174143198),(141,129660688624812113319378964),(143,76775940180054684243845241),(144,9372063014658829500635),(154,34155954870293305093693513),(156,121508518387863),(159,2157837538750464547000778637998823306493030189138328993796),(163,3925084978690034160298186035210090068287086596),(167,105563922071704),(168,123156108116120),(169,123158188531868),(170,123158188531864),(172,1342130966160039973),(173,1342104577746755623),(174,1878024136908111907),(176,102266259726501),(187,98967523492005),(188,94569275629730),(189,98967322140834),(190,98967590576290),(191,98967590600869),(194,2039860),(195,14093884489945752018975),(200,10846928735012546469922),(208,127005875355815),(210,819750800968704162),(211,1085498367583641769),(212,1035927981531660455),(213,1035927981531652258),(216,10920765254751643549704),(217,188573156950054),(220,589329885639389040764133908645),(221,126456052408487),(224,9298276034512948723880),(236,5152346128922304212741888704995455),(240,633898146676455121517207363740),(241,190088477602660247037732918935857270796130677782118569),(244,15771984035),(247,66195846798365096429199515),(250,633901772937215968609763188905),(251,11806208971939237896224),(252,127558852534438),(253,11806407135271785529389),(254,1582216129875072045039775274549252),(256,869297544769233062),(258,102266125508775),(267,5030607101831722779251614781177977),(270,1135043459902242940),(271,5152356033651359663286203113078910),(272,11806208974138999431207),(273,27808540860932401333182484),(274,1396176911138742319),(301,864788446912544936),(302,1080961229026328744),(303,594281343638898662748470952072),(304,1071983718196330642),(311,1148547113099509926),(318,3800425643784829976598),(319,8707723493685574607012),(346,106115691372725),(347,1040435979809628329),(356,58337349310489194053025928),(372,77378779596215884910551200),(392,230498539560901460312087076828274533547229098545381380),(402,112163139592373),(403,77682376290325531360313508),(407,923343489412317364),(408,1135012671898730676),(409,14228742341),(417,8486367067297953923135),(422,9445602264932790018197),(423,7822239212209657339963),(424,14093884491595489140783),(425,2535581006037317224051904484605958),(445,96718677547956825762471968),(448,5192928280196482920184237553868989),(449,1157531219791372454),(450,68010268698602296349024441),(452,8670956106328527102109),(457,136355146301499),(465,855787295844196515),(466,12175256455500821782597),(468,1914070528260866115),(470,1135030266232471725),(479,855786745148760218),(481,77380144655277889911382176),(482,136355146842232),(483,71938207566063035659657379),(484,116561924366530),(485,116561924391109),(491,14462634706242028232770),(492,12027736546106405347394),(497,117661167575234),(498,126457260597442),(499,126458200129735),(500,126458200121538),(502,954869236425367636),(509,71334740848004541286244489),(515,129758144315587),(529,103916332343442),(538,8670969635271498817722),(542,14093884491595019575358),(545,126941195970631135958483012),(557,1612349146651041871),(559,12175278980096028401733),(560,95668787101736),(561,13209409044479354789967),(562,37222765409875244695827945095588642952),(567,12396644407632502292552),(568,1612358492499927119),(573,123159329734856),(574,633897843965326331746117583008),(575,131956429430988),(576,131956429430984),(584,31057991499217333532818073915550196949525066727428),(585,628946084214071732558697398439),(593,8228243272802927886523),(612,1117015867253129305),(614,1117015867252736089),(616,3579051196403711025177),(639,130307833028802),(642,11363487116369903132708),(661,76473229060259465408258235),(666,9372063005311704744025),(667,12544195846072802320452),(668,140754602934471),(673,2515256503451195987853398637674500),(687,12544348973408069525572),(688,126457461932231),(702,4612172457769041305641),(708,1711436585461579836),(713,1071985917487997103),(719,13135225833341125115972),(720,1085496715564769455),(722,13208377722364716572713),(723,1062977620600905925),(725,633898146602654643770208157857),(728,1008922872884437017),(737,983045),(744,864783495552507959),(763,1085497268340482223),(770,102265051635863),(778,9372026982006338330733),(780,195720251088973),(781,195720250826797),(786,1121528814340202687),(787,2515296122368746694291070814126084),(793,139104396091548),(794,9445872508950931841197),(795,138554573168874),(796,2793753),(806,96717644530287048760139807),(807,18776927656597554358921924727409786884),(808,1080992568865448047),(811,2555858464789129534723152861593606),(822,123709890977964),(840,138552827437142),(863,66526359593015),(867,999919527357005970),(874,130305551278274),(886,14757962780697525174330),(888,3579082729299831717924),(889,995399983804268701),(893,8634116666873188016290),(902,614076294935477124259111960726),(910,2924897),(922,4685981958109330333737),(923,117269973957713831009583108),(931,594278926672793235866080805000),(935,14351864145614343290884),(936,486437143972446228),(937,14499438098204019703812),(938,14499483139698522718212),(939,14794631044877875544068),(940,1071986469458370723),(941,1148524020670824500),(942,37783101313542318113333289),(943,1396207697866981431),(944,130857387212871),(945,3547457),(946,12654903335411828588576),(949,3252489),(950,14315015698961427202052),(951,1153061707843133630),(952,14610163604140780027908),(953,193137990638882247014594314246),(954,14942204997467551956996),(955,71946189447526627066582140965877841926),(956,14351918195407746891782),(957,3023201),(958,14610172612439680614406),(959,623994323835375603601286529192),(960,1932084926770348099),(961,77380144655277889508679840),(962,1896056129751384131),(963,3514711),(964,3186967),(966,3252503),(969,3449113),(971,1139539911093215405),(972,3547417),(973,3186971),(974,3383643),(975,1148550412104376539),(976,3416411),(977,3252519),(981,3449129),(982,3481897),(984,3547433),(985,3186987),(986,3219755),(989,3416373),(990,3449141),(993,3547445),(994,2924855),(996,3449143),(997,1425559),(999,3547447),(1000,3383611),(1002,8191322753161133211794),(1003,254446342055318571857957577284502445893746767322808324),(1004,9372085505711749931096),(1005,13172092277890615017540),(1009,76473302905783107037126813),(1010,1603343596931948585),(1011,3219787),(1012,139104127639708),(1013,873800593164091517),(1014,873790697559441448),(1015,15436464230),(1019,3449161),(1020,3481929),(1021,3514697),(1022,1153061708111470767),(1023,3187019),(1024,873787398353469464),(1026,873797294629208116),(1030,846827762958868537010020950038),(1031,3449173),(1033,12617996332616766644249),(1034,1425575),(1035,1564839),(1037,77378373754336014710841497),(1039,900826588974825544),(1041,1053948976305422442),(1042,1144020968852832382),(1044,58337459986447837324140680),(1045,1116999371088609400),(1046,2892119),(1050,3514721),(1051,1008912980031717472),(1054,3416421),(1055,3449189),(1056,828762948092846230),(1059,9445818464106941358256),(1061,3449191),(1062,4058747618660673314886),(1065,3416427),(1067,1121518367436087319),(1068,1135013769598091388),(1069,112162871140533),(1070,132507057873052),(1073,1008922874965074009),(1074,1062978717293699247),(1075,873803891698974784),(1076,954869784503271508),(1077,39549320100205198233345256197312585897),(1078,12080996517),(1079,1139516821147672730),(1080,3416445),(1081,3800452668132514504777),(1083,8191327264457073377426),(1086,11474167581912007639088),(1091,1071985916615409820),(1092,1157565308141912250),(1093,139103053766828),(1094,13577312605487772540976),(1095,139101912703165),(1096,1071985916682657962),(1097,869299193969500329),(1098,139103322218668),(1099,131956429430987),(1101,1071983717927633042),(1102,972895730032459922),(1103,8781708647608557986005),(1104,70124486727690471777525896),(1105,1085498367852232860),(1106,1071985916682657955),(1107,96717644530287597978984473),(1108,8892402629444485013660),(1109,11678310562),(1110,111225344864155832655814697),(1111,106663500767381),(1113,9150409311109021220904),(1115,130857655943341),(1117,819747495520706613),(1118,1058466322244468931),(1119,8634076146023561388179),(1121,1387144423317872681),(1123,851279295821291666),(1125,9298240007917838893258),(1127,106389051217824416216391709),(1129,495221958105413780797808517145),(1131,9150593984536293089332),(1133,67707741978670179422249049),(1135,1117010369560379481),(1137,14631256189),(1139,1008923974476701785),(1141,8634085142771884965977),(1143,65289853509026811628535944),(1144,132506990764195),(1146,28413003779744716084789270),(1148,139650460000314),(1150,17047175293),(1152,1157557611157856458),(1154,100063880609846),(1156,15973802158),(1158,12081020980),(1160,12215238710),(1162,117658147291287),(1164,12886327360),(1166,116560715817044),(1168,100065961246871),(1170,869295345141883030),(1172,14631157850),(1174,132506654728361),(1175,13577312604387119996969),(1176,3394597273064379588678),(1178,1387144422915153961),(1180,28412966877251568434323481),(1182,5132063719016052089474165291081848),(1184,1958055),(1192,76171477274747670414131400),(1196,123159530635385),(1202,837761893560393765),(1204,123158725075029),(1266,7527140881267734954138),(1268,117661166936149),(1269,12101573072443377524806),(1275,41875550215049852210706352058856407098),(1285,77379849651506592546889888),(1287,999919526551707802),(1297,72544035516921255206125693),(1299,4868332960049303093139618782683198),(1304,1135043457754398844),(1318,1117015867253227609),(1319,864790092622274615),(1320,864791196093849657),(1321,1008923977697927257),(1322,1148547112294113427),(1323,972895730301067417),(1324,9298167937122211668057),(1325,1715904447135522836),(1326,14462598659850004201478),(1327,999917878961954969),(1328,2089281327771555914135819929124868),(1329,8707921651519423094949),(1330,1148554810352320734),(1331,11437274093764252966950),(1332,279805582297433748678172647497),(1333,1067459227311104173),(1334,8120705079),(1335,1148557009912447198),(1336,3383607),(1337,11678187544),(1338,9298167940976408666268),(1339,1062978719374139562),(1340,1612350796187099174),(1341,8120705077),(1342,1071985917487964323),(1343,240188780772717486579781115933),(1344,16040648895),(1345,1040442028197167250),(1346,77379554490088964776108233),(1347,1148547110146531482),(1348,1008911881862062176),(1349,586854610503392973041473765539),(1350,2810197),(1351,215420307399721715249061240852),(1352,693275741697948407379888644118),(1353,15033811040),(1354,1148557009174118621),(1355,1071985918763180234),(1356,11437445230550160171049),(1357,34154552760098472675680297),(1358,3481957),(1359,999920078253678739),(1360,9298158932676165722259),(1361,3481959),(1362,2941239),(1363,2089303614319446410256819423412228),(1364,1148557009375576286),(1365,1067474072664383642),(1366,8191345281054673428652),(1367,140203773452487),(1368,1148521271623278755),(1369,195718774595620),(1370,3383655),(1371,855785096552456355),(1372,77077323003654061770154144),(1373,1148554810351902895),(1374,1148538315932745878),(1375,2924853),(1376,9372026983113165684938),(1377,3416405),(1378,76776087785511578376765608),(1379,8120705065),(1380,2793781),(1381,767598993767958985974502326310),(1382,2924885),(1383,1153061708312879279),(1384,3514709),(1385,1153061707843117231),(1386,1148557008704118959),(1387,1013431976647631002),(1388,1058467972921188506),(1389,1612349146651091017),(1390,1400655222199984169),(1391,16926990801121394355781640),(1392,186922882998277),(1393,1153061708514517182),(1394,233653603721254),(1395,77380144655278989221634208),(1396,195721459277860),(1397,138554573144173),(1398,2629943),(1399,1071984270166581417),(1400,8120967253),(1401,22079701060),(1402,1013430327178879126),(1403,19647332235249631598346276),(1404,196825936937063),(1405,240188176162224716727684694036),(1406,70125113957525223174881433),(1407,2531609),(1408,52250997272638604501144958838533917885336985730842914358982393860),(1409,70125113957525223174865049),(1410,869297544769233046),(1411,1612358493171146790),(1412,1612358493171146822),(1413,3121493),(1414,986392784549527699),(1415,2892117),(1416,963886880973103225),(1417,495455339551440964),(1418,76171182081805395611517137),(1419,3383639),(1420,3449175),(1421,195720317935657),(1422,1148554810352296158),(1423,8120885333),(1424,1777785),(1425,1515641),(1426,66526359511093),(1427,8120967255),(1428,66526359593013),(1429,9372063010260581572789),(1430,8120885321),(1431,1148550411634417830),(1432,77380144799411770624311449),(1433,68010047216050380687458440),(1434,1153061707239137463),(1435,1148550411030372527),(1436,77380144799411771832705225),(1437,22885007428),(1438,71938096854073946102120617),(1439,1080966173539803194),(1440,139103254544505),(1441,42208120929891606543044290987441512568),(1442,1071984270166581411),(1443,1085495069048692899),(1444,70126220762173494508462216),(1445,138552692867131),(1446,563009333559468105),(1447,486439343197167689),(1448,11363577191111565156377),(1449,66525352861721),(1450,11437274092114985525270),(1451,12618036868861905264713),(1452,1603350194404630601),(1453,1878051628054650948),(1454,1148554810150887646),(1455,140204444491991),(1456,963886881376206969),(1457,70124745022643199228035208),(1458,1148520721598955670),(1459,1603343596932210761),(1460,119857573224594),(1461,71334150498142738969821340),(1462,12544182333623511719961),(1463,70125667485961969869537416),(1464,96717644530285399425548319),(1465,11437373174605322559519),(1466,1080995317913796799),(1467,217896187330714006963292913672),(1468,195720318197837),(1469,1612345296145539113),(1471,106389051208818866363474000),(1472,93694961046369001632358425),(1473,13577312604388260913200),(1474,8634076146023561093267),(1475,855787295843999891),(1476,1121496923871953046),(1477,140754602934383),(1478,2810165),(1479,71031550027285117208395922),(1480,130306960498860),(1481,139650191564854),(1482,1117015867253227641),(1483,13577312605488510672937),(1484,1153061709252640892),(1485,66526292647992),(1486,12617996333166656675865),(1487,16912859260),(1488,14020606462192798892092),(1489,89464679908407982143356936),(1490,8670956115124821647541),(1491,75263602169766953224446100),(1492,968384984049549507),(1493,4612122914324849532953),(1494,628944269201790113859446489213),(1495,23892369573),(1496,138553095847995),(1497,28413151358217949832331332),(1498,76776087758507574543581310),(1499,15705260157),(1500,1612349146650828835),(1501,138553095848043),(1502,1053959974776938602),(1503,8707732500335073534116),(1504,37222765414827005701645810869340414088),(1505,1071985916682657967),(1506,279803768798005839645829832729),(1507,1139547060200718425),(1508,107605761540918501471330340),(1509,3136275288292529184809),(1510,8120967241),(1511,106389641527148872808980553),(1512,1040432681274646678),(1513,1612349146650828841),(1514,11363577186163292930073),(1515,1612350796187099206),(1516,55617229322867031479206024),(1517,12544200348022356516884),(1518,9408924974309382127772),(1519,138554505683068),(1520,3023207),(1521,1148557008100139191),(1522,128657693171906),(1523,128654941069364),(1524,855785096552505513),(1525,8120606745),(1526,1153061708111528111),(1527,4058747618660673314889),(1528,8120868937),(1529,9445881522198507085948),(1530,75264524615078472987492548),(1531,32704912984675152108841542864045930779441409081348),(1532,628946084214071732558965801123),(1533,54503459588682411366718522609564844100),(1534,3481969),(1535,1148524020133863590),(1536,4058770141606545367113),(1537,138554371817629),(1538,1148557009375518942),(1539,631425591512845717163984273595),(1540,8670956106328527184019),(1541,314474552120465857517694918681),(1542,15705137349),(1543,4058770141606545268804),(1544,1607818056078630948),(1545,119859250552922),(1546,16644423800),(1547,486421748863377449),(1548,128657222451259),(1549,3394597273063909662761),(1550,1531277205794627657),(1551,1148556456398151804),(1552,1153061708312830127),(1553,1153061708514156719),(1554,109963645902920),(1555,128657491050555),(1556,77380587593334281792610497),(1557,11437445232199628939305),(1558,345768095727905494878670615952336398803064),(1559,633900564638729786918658711745),(1560,106398090135931332913127456),(1561,1062978718233223331),(1562,12617964799721787023385),(1563,131957302050973),(1564,1040435979876753577),(1565,77378373745326615895974041),(1566,139654889898068),(1567,76775645045663053291151555),(1568,65289410679062857581273238),(1569,139654688571476),(1570,8486331036854419472534),(1571,138552693219412),(1572,12819267636),(1573,72846562326919315621159088),(1574,1540353674013499414),(1575,14228504660),(1576,104466155388989),(1577,9150593986731289845845),(1578,9445854480807251869865),(1579,77380144857966264442167465),(1580,8892389100502855819420),(1581,1013430327178879174),(1582,1616854396015837264),(1583,14631157887),(1584,855787295844081821),(1585,138554170310740),(1586,3121495),(1587,123156108107928),(1588,119860995530836),(1589,1148548761561784510),(1590,9298276022418388000955),(1591,128657088274516),(1592,8120623157),(1593,71938096872088344611627174),(1594,9298082356639026282652),(1595,1058450378654703779),(1596,9445854480257496055977),(1597,1878031834496180244),(1598,1153061707440644286),(1599,1117015867118264407),(1600,1117015867117985876),(1601,140202632265839),(1603,65289410679062857581273236),(1604,9187383865151929393302),(1605,855787295844130979),(1606,60755311598650549368701076),(1607,15704998013),(1608,116560313409685),(1609,1153058407294771353),(1610,11437373172956055117849),(1611,76170591772478738653487284),(1612,96717644530288698228908057),(1613,70126184012817579743191176),(1614,1121520017173307590),(1615,544988887064780853),(1616,13208377722364716834889),(1617,66526158168089),(1618,65289890294415920855195784),(1619,1071983718196175011),(1620,131403384914083),(1621,1053948976305422461),(1622,128657222770774),(1623,2292152470062705267505270049783812),(1626,14631256191),(1627,819754099503210553),(1628,100067639099513),(1629,864790095776915513),(1630,1531277205526192205),(1631,12544200349672429494301),(1632,139652607492155),(1633,1585320401457315857),(1634,8120606761),(1635,11437553315291949621270),(1636,96718234826099056934559785),(1637,11437274093764252868646),(1638,8781505959783380074659),(1639,279803768798023862292153278537),(1640,105015911309475),(1641,968378385838825625),(1643,58337459959423490713641096),(1644,999917329071923353),(1645,105565197238393),(1646,106389641527148872808865817),(1647,29319845709401078253256729),(1648,118780540864369113610452996),(1649,1085496718383702214),(1650,1657386792662081613),(1651,99135164195684672134783001),(1652,8670956120623252308167),(1653,139654956302420),(1654,1144037462735388731),(1655,11363577191111296720925),(1656,1080995314088116392),(1657,1071986469458256035),(1658,240186059693386569948638650393),(1659,12544222869869724082196),(1660,66526963736632),(1661,9371810782839703584831),(1662,29319587364915352709799961),(1663,139650057347124),(1664,139654889177147),(1665,139653009899579),(1666,1071983719337238694),(1667,139650056806452),(1668,12544200349672429494291),(1669,12617996333166656446483),(1670,1040427732599865507),(1671,16710795271),(1673,1148554257240645800),(1674,1139541563380416668),(1675,123159329726664),(1676,66498779238544706291056787),(1677,1071986469458370733),(1678,1062978718233223341),(1680,586854611093760847591421329563),(1681,98966449619093),(1682,855785096552505507),(1683,1333096279584350215),(1684,1071983718196240559),(1685,12986944728738331992096),(1686,12544222867670566346781),(1687,128106796474565),(1688,1657386792661819437),(1689,77682819034727140338393290),(1690,1391682111429992518),(1691,9777116656828877504516),(1692,2924887),(1693,13624737989),(1694,67708037221172388070604824),(1695,1657386790648651824),(1696,4827691387954879765471482304831651),(1697,1116998264529788969),(1698,76472860111857296864518297),(1699,193140408490507962174721302534),(1700,188022394642439),(1701,77380144655277889710039200),(1702,72846082657525256110481568),(1703,8302003213204337139848),(1704,202317723713553),(1705,7453376426268763111570),(1706,77379554490089514531823769),(1707,65289669010057028514947225),(1708,4169459615997507575881),(1709,990912328102273171),(1710,138555109113912),(1711,70125667436420724566597785),(1712,1139547060200718457),(1713,623987975572856566946932818075),(1715,15033426016),(1716,15033409632),(1717,1148521271623344298),(1718,3023205),(1719,13171484235866900537385),(1720,231454445838377),(1721,104466155413658),(1722,623979815249787191905165213850),(1723,12544200349122673680409),(1724,77380144799410672119652512),(1725,126458200121541),(1726,72846340934460285912662152),(1727,41210956519377363284966835943816446072),(1728,12544222869319833788441),(1729,139653681234011),(1730,75264524574546076341141640),(1731,195720317935661),(1732,986391685037899923),(1733,240188780772717486579110027289),(1734,1071984270166646959),(1735,1058467972988494019),(1736,8855310942778535420013),(1737,1724175665335251888982071854546948),(1738,139654889635892),(1739,1148554809076883643),(1740,9187528014428489965762),(1741,1153061708111863998),(1742,12581116359116990382112),(1743,240188780772717486579781115929),(1744,9187514495933093601479),(1745,77380144848943669944123561),(1746,1441187619047669777),(1747,8191345281054069194898),(1748,623979815249778180857083019420),(1749,37782068138248203017822249),(1750,15385021457220860551193),(1751,138550545178676),(1752,986391685037899933),(1753,128654940528692),(1754,554662426678361923099286470792),(1755,1116999371088609368),(1756,128654940790836),(1757,6715425557287482589209),(1758,999919528363860122),(1759,534854781919053541446845202585),(1760,77379554359468630516039833),(1761,71938096822548198619160739),(1762,11437553318590484504614),(1763,72845197051658138817970329),(1764,139650057068596),(1765,139653681676340),(1766,1148544913472209071),(1767,117660831645847),(1768,968378385771577491),(1769,106389641527147773230243913),(1770,1148554809278423230),(1771,1148541614736023739),(1772,1121527164602491046),(1773,1139516821349032106),(1774,70730278001248720523845779),(1775,8120623145),(1776,1967581918086851471303006681636868),(1777,8265105222005637136505),(1778,119860459299015),(1779,1008922878186299481),(1780,860289794953273506),(1781,71335294313372198815359139),(1782,1148550411902861468),(1783,12483674170),(1784,8707921659766498492578),(1785,9187564034978299257016),(1786,217894373905014531829954412552),(1787,139654621511800),(1788,7748509418306077183937996963962974),(1789,17047716058),(1790,1153061705091506347),(1791,5152326320066331323638861588832314),(1792,1148550412104376542),(1793,1144045709878091958),(1794,1071985917487964335),(1795,1144052856837652626),(1797,1058450378587496602),(1798,14093884489946221781047),(1799,126456320467046),(1800,12618036870511575359561),(1801,123157785583712),(1802,9482743478550726877376),(1803,8781695141206178521257),(1804,1148521271623278762),(1805,9372026958920352137279),(1806,1153061705091571862),(1807,1148550412104114359),(1808,11363464596172608692259),(1809,7971749568271295158981466295238660),(1810,103915929772194),(1811,58639912743720936706351157),(1812,121510733455532),(1813,1148550411634417855),(1814,130857454854318),(1815,1148548761762881719),(1816,1013430327111508121),(1817,7932969249239876427929),(1818,968380035307593881),(1819,1148550411768807614),(1820,1080969476504428716),(1821,77078356115889534470152348),(1822,12618009845614873600022),(1823,8670956115124821655739),(1824,12483272795),(1825,855787295844196525),(1826,128657222492246),(1827,139101912670395),(1828,112163139592379),(1829,8744815148463807750298),(1830,1153061707843092655),(1831,14631256171),(1832,864791194214801465),(1833,1121518367436087494),(1834,8670969634721742938284),(1835,41210611658986027296301700240565780628),(1836,631425591512845717163984273600),(1837,631421359645211193615417008303),(1838,1148519072331587750),(1839,1148544910922014895),(1840,1080961229026295973),(1841,810731503931039785),(1842,855784546662473897),(1843,193140408490553001469529890822),(1844,14362722390),(1845,105565801160856),(1846,8707921669112951423148),(1847,16040583331),(1848,17047076990),(1849,873798943896707223),(1850,9445818463005819003055),(1851,9445872506202152861889),(1852,869298094726373530),(1853,1040449724778561682),(1854,131407210668230),(1855,534850550088384564190698979476),(1856,954873082366861401),(1857,963886881912594521),(1859,7010591510958125162646),(1860,855784546259771542),(1861,4169459615445604016169),(1862,5030517960476306921193488325591202),(1863,860287595661549730),(1864,6936804533563641110676),(1865,1148547113099706558),(1866,941365035351441603),(1867,132507192090775),(1868,1053963273782206618),(1869,348491351746529118102606379559101356040312),(1870,5030624436316744991532799744794744),(1871,72846303896839356083912840),(1872,77378373727311667630825632),(1873,77378373727311667563667616),(1874,9445746394416463519904),(1875,76775017779790702137253977),(1876,631424382291846668308163641519),(1877,117659959255191),(1878,1144019871287656615),(1879,8080592741425252499626),(1880,72846562340426815028764842),(1881,8892402629446632571036),(1882,16912859263),(1883,17047716014),(1884,71335294331400890976002211),(1885,421967250374600801396880600072947041959940),(1886,986391134141128853),(1887,6420214617660560187445),(1889,123159531028601),(1890,138555110015096),(1891,628946083992472085405134463034),(1892,138554170048564),(1893,999920078253432979),(1894,579420623739227657459282935914),(1895,17047716074),(1896,138555109113944),(1897,77378373754336014912389295),(1899,1135006073419169913),(1900,17047568509),(1901,9371954913422955495513),(1902,9371810779537410564153),(1903,136354475983022),(1904,9372081019710214209631),(1905,623991299749885082857206480954),(1906,42041865988658401626619023596734341240),(1907,139654620758104),(1908,1053941276972236865),(1909,136355146358904),(1910,864790095776915544),(1911,77077913344507015027425488),(1912,138549740429352),(1913,1116998272919437433),(1914,8117553793464096211090),(1915,140200551866531),(1916,1135024767264325753),(1917,1049460773398061253),(1918,5172638445673232115007359169323191),(1919,534854176828936405283429826696),(1920,1144050657009238142),(1921,117661167575237),(1922,16913350842),(1923,129758144225455),(1924,139654889685119),(1925,1053947878001549418),(1927,117110874636409),(1928,102815478612131),(1929,7822239241349198676025),(1930,846779546028302490),(1931,131953878605936),(1932,105565331325049),(1933,1053942380443410538),(1934,128107333345477),(1935,963886881375723584),(1936,9408961002007694917807),(1937,7379517383580169338937),(1938,1135024768069632121),(1939,596758434229871182594478514372),(1940,17047568570),(1941,15704998015),(1942,986391685037940893),(1943,76473450493255290950525104),(1944,1049460773398061206),(1945,116560715833428),(1946,1144050659828072574),(1947,136351522865320),(1948,76775054691295451652833426),(1949,9150449851756030926901),(1950,128107467563205),(1951,118761685631138),(1952,9371765743541136859193),(1953,138555109081147),(1954,138555109621880),(1955,623994323835375601401323315324),(1956,15705219258),(1957,128655746392128),(1958,9298212962126724874386),(1959,1135035760636084370),(1960,2509049960989318357028),(1961,9371909869724328730709),(1962,139654889685116),(1964,139654620708923),(1965,139654621249656),(1966,1144046262452805806),(1967,64080226505939357669204055),(1968,9187478466035421986971),(1969,968384434159239314),(1970,9408924974858399916207),(1971,1153061707239121071),(1972,12483674237),(1973,139654889193531),(1974,139654889685118),(1975,17047716026),(1977,139654890193016),(1978,136351925117048),(1979,14295613492),(1980,139654889685050),(1981,1008923975953432697),(1982,16912957614),(1983,9372067517158945005742),(1984,17047175342),(1985,842268249215500451),(1986,139652204494907),(1987,7933005284633897877655),(1988,628946084214071732559234425005),(1989,1013431426891686082),(1990,1148538315999994054),(1991,1117021362663620733),(1992,9445881504055290421439),(1993,14497276078),(1994,77380144799411771899830473),(1995,140200820334779),(1996,105563922063512),(1997,55617081735402543207702664),(1999,1144037464882528377),(2000,1144052856636530871),(2001,1053941280126476394),(2002,17047691498),(2003,102266259603611),(2004,5111781309110353264934869906522170),(2005,77077728922101723442667667),(2006,1135006073419169829),(2007,999919527222878402),(2008,1013430327111753878),(2009,623996741834588785449178038392),(2010,1071983718196175019),(2011,9150449851756031451193),(2012,9150593983434902667353),(2013,963874786144231579),(2014,136351925133432),(2015,71335294317890093301997764),(2016,129203757678755),(2017,990912328102264981),(2018,846827157684301983855143534680),(2019,1117015867253129337),(2021,130857723322531),(2022,129758144315567),(2023,7084387493899240202298),(2024,106389051208817216626106397),(2025,534982368799141435556584347065488056123396),(2027,1116998272919437369),(2028,24025817095),(2029,1148544911861473449),(2030,7896062248093947863195),(2031,138555109621848),(2032,837768498012692538),(2033,126456320483430),(2034,102265856712744),(2035,9298276029016867029144),(2036,1148556459485520058),(2037,131953878622320),(2038,1148547663123570861),(2039,841875396862924527326393466948),(2040,8781713157803442823314),(2041,1080990366889402479),(2042,9408902456310104449197),(2043,9408902456310238666908),(2044,16912474129),(2045,819738703185780789),(2046,16912957567),(2047,6494015113553259855993),(2048,8892389109851255054537),(2049,9372063005311704694879),(2050,7084387463658375430199),(2051,9298167936026860560442),(2052,104465954169006),(2053,855784545655660693),(2054,1013430877136019658),(2055,963886880973070394),(2056,11678318632),(2057,1144019870549000313),(2058,1135035761978359954),(2059,8670956121172873871555),(2061,732940295017623062850151153688),(2062,102816619462819),(2063,1058450378587398298),(2064,138554170327126),(2065,76775645036653652596768914),(2066,8670969634171584471212),(2067,1117021362663620714),(2068,1116997723499192440),(2069,127006143709347),(2071,1058466321707524243),(2072,8892389092256921264297),(2073,117661972889721),(2075,8670983146620136677548),(2076,76473450470731246439456956),(2077,1085497268340547771),(2078,67707668191693884584075357),(2079,8707921669113622519971),(2080,1071985918628880557),(2081,77379554359467530467483801),(2082,67103500542409780936261753),(2084,8670956115125022998715),(2085,1144053406458953849),(2087,9445872506202152861883),(2088,8486515704233505497288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2176902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c044ee832d1d39 0x1bbc28b8a0311be 0x257449b88f71162 0x42c30885490b1a) (w 0x24f43568a110fd2 0x45404481d90c62 0x4845208b2b132a 0x22208ac11f1466)) (q (w 0x766090811f1686 0x1d2c74d8ee51f79 0x48408f80890be6 0x10b40f14115822a) (w 0x78e616842f185a 0x24f62df80290b79 0x4540ec81e31f79 0x4842fa80891656))) (q (q (w 0x15543f14115823e 0x4547de81d98fd2 0xa208ac11f0112 0x3baa049c0930a82) (w 0x22208ac11f022a 0x47e08a8a492096 0x1abc4b08beb1331 0x17cc2fa811f1a8a)) (q (w 0x4540908a490112 0x48604a8028823f 0x7946048a771049 0x19e405e8a5c83c7) (w 0x62c2e540bd8c96 0x9ac2dd848c8317 0x45408f8f348fc7 0x1a0a044c0890d5a)))) (q (q (q (w 0x2ff432585cb0436 0x2bc467541159546 0x22432d879e823f 0x21dc0608f308437) (w 0x34f23cfc58509f2 0x2bc452685d10b0a 0x9ca580c6b70d72 0x1f4096812f1646)) (q (w 0x22432d860917ba 0x1f62f7821b075a 0x37b2288c5110825 0x2d0e2b18b2b885a) (w 0x25a25bec0c1006d 0x21a203ec21b00fa 0xe244b4c00f0016 0x2d0c091812f150e))) (q (q (w 0x86c04486df1372 0x25a203ec07d140a 0x23c40bc41239dee 0x5e6398878304e6) (w 0x1fb203ec6af00f9 0x302453b8867158e 0x196c67981e50636 0x17e479380650112)) (q (w 0x181a18dc07d0022 0xe2632d8065085a 0x2241c490310635 0x2c5c1da8bf68637) (w 0x20da1c4caa314e2 0x2c217886915e2 0x3abc543860703da 0xc6c030805f0206))))) (q (q (q (q (w 0xc6e10d80890cb6 0x1e0e00587eb10b1 0x33cc3038fed085e 0x1fae5ee86af0cb6) (w 0x144242cc31b0112 0x1c5c63583e90d2e 0x16145ca45118112 0x23c40f7852910cf)) (q (w 0xc6c736807d0436 0x17c044865b0c12 0x37a4288431b90b2 0x10347c68b948a23) (w 0x86c32d81e107fe 0x17e479380890e62 0x78618d801100fa 0xb2c051814902f1))) (q (q (w 0x1444304417980be 0x1dc02f8e6d0cb6 0xc940f081790092 0x4403e85f91e4e) (w 0x1f6044821b0636 0x11ea0bcc0770fd5 0x964350817900c2 0x1cc4478807d0bde)) (q (w 0x86c044865b0636 0x5e62c2871480fb 0x78637a86df200d 0x1f434781791729) (w 0x1ac4044865b0436 0x15e005805680fb 0x1aca10dc00f0f05 0x1f466d42cb80fa)))) (q (q (q (w 0xd7c00780568637 0x1cc44788e1f0e2e 0x15e044831b0cb6 0x196c206c5810e29) (w 0x22416587231d86 0x266a02bc0570bde 0x101a165c9b10dbe 0x196c38a4407885e)) (q (w 0x95423d86a08a23 0x1fae0308b2a8f07 0x216632d8d1b2049 0x17bc42c85851f8d) (w 0x22439780570636 0x21662f78cda8637 0x7bc083496980fa 0x147c7fa8f3683df))) (q (q (w 0x77c1934b2b9c52 0x4c42818154864f 0x2d0e08080a1093a 0x1f4044872f042d) (w 0x86a10bc31b12d2 0x30b6714851f1fea 0x1a6419381df0371 0x144c070808e8373)) (q (w 0x404050849d0262 0x3df403581b900ca 0x23c461684071f7e 0x17e410b85850e22) (w 0x1a5c18d833112d2 0x22432d87230e5e 0x28602b801100fa 0x1e0a0dcc0890a22)))))) (q (q (q (q (q (w 0x196c7148b2b0bde 0x3df210bc5810fd6 0x17e423d86a1049e 0x196c13f87168637) (w 0x2d0c5ee427f8662 0xcc4203806b04fe 0x17bc79b88f102f6 0x1fac32d80110636)) (q (w 0x2840dc82170b02 0x5ee044807d00ae 0x160452a88f11bc5 0x1ab40bd84070e2a) (w 0x22432d80a102f2 0x964350405780ae 0x1cc432d85f908f6 0x331423040a18112))) (q (q (w 0x2b3a0bdc00b121a 0x17bc0bd81b98e62 0x1fac38a85810142 0x196c02b873100fa) (w 0x2fcc51840578112 0x3f1c2f78fe10dbe 0x1a3c0bc862900fa 0x103402b80890cb6)) (q (w 0x15c34780890cb6 0xd94452806a8143 0x9fe53d890c842f 0x295421782171232) (w 0x196c03e85510a5a 0x217405081030112 0x196c0bc8b9500ae 0x1f604480570d1e)))) (q (q (q (w 0x28403e8581206d 0x1f602b862d0112 0x1dc0448acf1ef9 0x15c347862900fa) (w 0x268202bc0890cb6 0x17bc5808a5f0ba2 0x12fc6f385b1149a 0x1cbc35b86b912b2)) (q (w 0x13242f78f0e80ef 0x2224044407d8d6e 0x13ac03640a180ae 0x5e471b86631f22) (w 0x161429c431b8b0a 0xc9e25f8a4d1f1a 0x3c12206c3670e2d 0x198c036446180ae))) (q (q (w 0x10ca2d8c58502f2 0x1abc1978527001e 0x1c5434486630e0a 0xc9e19386b6865f) (w 0x28423085d18d5a 0x198c3e546898112 0xcba3c1c1791e62 0x118434485810a92)) (q (w 0x28602b80890142 0x22471786b11de5 0x872197c68b0142 0xcbc03b44618db6) (w 0x4c21940778112 0x1614397807c865f 0x1cbc5ca808900ee 0x1de04480770b0a))))) (q (q (q (q (w 0x22403b831b1f8d 0x3bbc3468e2e80fb 0x1adc35c84bf1f6e 0x28403e85450b02) (w 0x16c203ec8590112 0x40cc18dc5850f06 0x16c603e808900ee 0x17bc0448d131c6d)) (q (w 0xc9a050c0a10b62 0x1dc03e80a10b02 0x286358807d8112 0x28418d80571779) (w 0x11822d8c08900ee 0x1f435780a10636 0x1de2d8808900ee 0x1f650284c51425))) (q (q (w 0xc6c5068b271449 0x22403b873100ae 0x2ce459689ec8143 0x15c50680a10b02) (w 0x22403b87310636 0x28ac5938a128143 0x1ab418d86db0b63 0x1dc04480a10e62)) (q (w 0x198c36d8b9e8d13 0x34ec82283590e36 0x16042a28b390a4e 0x1dc39886ad0d12) (w 0xc9a050c0a10112 0x28404480770e62 0x38dc23b83808d13 0x40e42a4888f0232)))) (q (q (q (w 0x2ef21c0c5810e62 0x15c344838108c2 0x22403b87310636 0x30ac4d740578142) (w 0x28602b8f4480ef 0x3c1a18dc7230a21 0x30541c983818c52 0x118602b80a1138e)) (q (w 0x284230805b1829 0x35fa050c0570112 0x3054331836514aa 0x17dc3478c2288c3) (w 0x2240508c151d8a 0x14846b9451180ae 0x1a2e1b2805a8d13 0x15c0508511182a))) (q (q (w 0x112429740578112 0x144608e8fa68143 0x28ca346caa516f5 0x35dc4cb407780ee) (w 0x28d23c1ca051426 0x22c24e47eb9c1e 0x151456b84fd10b3 0x12fc6df88e69113)) (q (w 0x12fc6ab88de91cf 0x25a61af87ca92b3 0x25a463586690f95 0x239c35b49699e62) (w 0x1c3c77e83870716 0x19a47b443878e9a 0x94c1cb49ed8e3e 0x25a41c389ec9603))))))) (q (q (q (q (q (q (w 0x15c2fa85f30e9a 0x1d344b485b10112 0xe1e02b85f30112 0x205c10782131ffd) (w 0x169c205871f0c7e 0x44444440b9112 0x102c2a285270c02 0xe1c2a28527085a)) (q (w 0x15c2f985f50112 0x1f2c798440b9e0a 0x16c62168a968b4f 0x2226005800d1b21) (w 0x7221c3c3871e09 0xa347db879f02e6 0x8ac1b386b91e32 0x3e3440b87cb080a))) (q (q (w 0x3bec27890171e62 0x15c2f985f50112 0x32941b387ca880b 0xccc4ac44f181e2) (w 0x16b46c7852707d2 0xa3402384f10b52 0x1adc35c84bf11be 0x17d42f9871f080a)) (q (w 0xe1c399840b00ae 0x81c19a44058112 0x1f2c25b4207910e 0x24445368918866b) (w 0x268458f89a289e3 0xcd48048f1f14da 0x1adc35c84bf051a 0x102c20286690e1e)))) (q (q (q (w 0x3c1404483870e66 0x1c5411c8f68866b 0xe1e04483350e32 0x101619a87150111) (w 0x1014205cbdf0e31 0xcd61c383350112 0xe1e7e58fab00d5 0x2e1429784490a51)) (q (w 0xae40644405811a 0x3eac7e581ee8b53 0x14a46c78609085a 0x1c5437c86f71a66) (w 0x1c520f7c3350112 0x1be419345ad8e4e 0xc9e19a86ad0112 0x108c145870f0e09))) (q (q (w 0x3bcc4a0800b0f96 0xc9c29485270c02 0x7bc33483350d5e 0x1c9c2e841ef8112) (w 0x7be19a808903de 0x46433485110a51 0x7bc39285491416 0xcd402b80890be6)) (q (w 0x17461b3871e83df 0x17cc2e885a71729 0x22419a86ad00ae 0x1f541ed84328b4f) (w 0x3cc4302808d00c2 0x149c2d38b950e1f 0x1ab438a86f90a52 0x17cc0f783350112))))) (q (q (q (q (w 0x2c847c645a780ae 0x1814030843307b6 0x3f7429385291e62 0xc9c2948b750cde) (w 0x169c2fa85f30112 0x35822d3c05703de 0xc9c29485270e1e 0x7bc2f983350b4e)) (q (w 0x2dd438c432780ae 0x1be608c87250b4f 0x22419a81ef064e 0xd7c60a41ef80ae) (w 0xcd62d888ca864f 0x2fda387c1ef1e89 0x25665518a71162e 0x1bc43df83890f71))) (q (q (w 0x1f6c01483898a0a 0x1bc61118099127a 0x1db45aa808505cd 0x202c30f8a710fa2) (w 0xcf43ed84890b7a 0x2a54044408585fa 0x174460a47d18e1e 0x2143d9815892d3)) (q (w 0xe2404c80290eda 0x2b92042c33d0446 0x2bdc3df818d0cf6 0xed401482690006) (w 0xea43e94389890e 0x56400182e707a6 0x1ecc1c48f5102d2 0x2142a087710eda)))) (q (q (q (w 0x24f2001c33d0c3e 0x2dcc3bc40858fb6 0x2ad45388b1708c6 0x14f43b6893d1076) (w 0xcf400186f10a82 0x16fc09082688007 0x1f1c41e87bb0b7a 0x181430882790216)) (q (w 0x3cc43cf8fcb015a 0xb9e1c38c1482b3 0xe2611180950de1 0x9a43df89590f71) (w 0xa1d4c3b5090e 0x1d447a8809502de 0xbf419e83890752 0x25740ac8a11149a))) (q (q (w 0x265479d82fd19fa 0x24dc47b88b10a2e 0x17f451985f31482 0x363c3568a031452) (w 0xcf4293841d01ea 0x15c08c8969135e 0x86430889dd138e 0x1f443878529182a)) (q (w 0x1abc17381ef0112 0x363c2948527085a 0x1c3c0f780890fa2 0xe044870f0b5a) (w 0x122c0acc0990241 0xe2637489c685cf 0x7bc4e380030725 0xea63348c148007)))))) (q (q (q (q (q (w 0xf140f780030112 0x1c9c38c400383de 0x149c09c852e83df 0x107614889948273) (w 0x1c522d6c1170a85 0xc9c0f746f18b4e 0x28bc36d8a348e1f 0x12d42b081388f3f)) (q (w 0x1f4e2798af50fa3 0x26e22d6c5ad0919 0x16b4244434f869e 0x2c7478445ad9586) (w 0x12da3edc0031e0a 0x57c01c47d18fa2 0x5342858ca492b3 0x17ac2f6804d05b2))) (q (q (w 0x2c743ed8f6c92d3 0x28da3edc0031e0a 0x1cb459a49ed8db2 0x1c641af8dee9417) (w 0x1aac0014a2f8e5a 0x1cb460f8718952b 0x2b6c0ff8058952f 0x20f455a8ab30b7a)) (q (w 0x15bc2b987f50fe6 0x11b409a8bfb1262 0x22d44f983b7079e 0x1304521893b11f6) (w 0x149a02cca2b1426 0x26da0ffc42d0a8e 0x1b7c4dd89319802 0x190478b861d123a)))) (q (q (q (w 0x188430f85ac95cb 0x130c56d8c0f1092 0x8e403645ad876e 0x1f4436787190e2a) (w 0x1f4436786f095eb 0x190c51f4b2b8006 0xec3a34b358ca2 0x2d0e36f89ca8e8f)) (q (w 0x18fa5aac0591409 0x1e0c4af4b7388ae 0x27cc2d68a128f07 0x22d449d8a43140a) (w 0x290c3238a4a96f7 0x27cc50985ad170b 0x2ef645a893b1486 0x3d825efcfeb1489))) (q (q (w 0x2fce29485270ac2 0x1b7c4df8b4d136d 0x2d5448e8f170c3a 0x26d42be898096ab) (w 0x187436f900712ce 0x351a2bec5f11e2e 0xcfc0da8463114e 0x2a8c58b87df0682)) (q (w 0x1ee43dd8af70f5a 0xa8412282fd0f7e 0x3eb44ef84c11186 0x25ec5158a13132e) (w 0x23ec49d8a43140a 0xfac2f8857d1392 0x1ff4036457d96aa 0xc59587d10d9e))))) (q (q (q (q (w 0x1b441b38d248f5b 0xf6c29c87cb10ee 0x3cc427b80c5096a 0x2dea3d6c0030f5a) (w 0x2602453c64115ca 0x1b7c4b389b50eba 0x102c3aecf170c3a 0xcec38a88a70be2)) (q (w 0x15f42c68dd50e56 0x1f6c28b8a0b0f5a 0x102e7b78003152a 0x27dc607864116b9) (w 0x26ec4dc89b7076e 0x1f6c78b861d0dbe 0x16b22becf6f0006 0x1642c6872b1716))) (q (q (w 0x290c50289f31426 0x145c2be88b51276 0x1667b780030fb6 0x15f600185f11445) (w 0x2a5c4ef8add1595 0x26c44cb82910312 0x17c42be89c912f6 0x3dbc3ed800300b2)) (q (w 0xa02cca950816 0x1cb43bf457d95ea 0x17c427b84b50a72 0x3dbc20580590afa) (w 0x1aa454a87db0006 0x2c77f40598006 0x21f4533440b8f96 0xa4415389468afb)))) (q (q (q (w 0x16602c87ea8b5b 0x27d45038d591459 0x1eb63728a368eff 0x26644fa8c1b12f9) (w 0x1fae67689c08fb7 0x26d43f5873517bd 0x1cd667689671336 0x1fae5008e1b144d)) (q (w 0xe00186a700b1 0x28aa02ccee11f89 0x27b451a487d9ad2 0x27b622786a4914f) (w 0x4be09781290741 0x158a4f6c45713d9 0x2662097c9ed025e 0x27b64f089611756))) (q (q (w 0x27de51586d91459 0x11c0688b150835 0x11246d34a0b8a1a 0x3c363843300c2) (w 0x2c747824a238016 0x13dc0364a279ede 0x35c45058966952b 0x2eac43a89b71292)) (q (w 0x26d44c0805d169a 0x1b7c4dc8b3f200e 0x1aac6b48a270006 0x2b2e0b38ab2944f) (w 0x289e51380231edd 0x3dbc51386df145d 0x289e7b78a27152e 0x375458e83671445)))))))) (q (q (q (q (q (q (q (w 0xe8410985aa945f 0x74c0af8e2502fa 0x73a2d5c25903a2 0x259c0c0883d1596) (w 0x30d406a827d1032 0x23f213ec3cf0166 0x12fc13e899b145e 0x26ec28589490096)) (q (w 0x1b5c28389b709e6 0x244b3427d8e7e 0x26d435581850b56 0x26e44a489b704fa) (w 0x142c02586df1382 0xc36b84bf0a0e 0x53a13eca270e7e 0x53e2db85af0252))) (q (q (w 0x3e2a517c73f08f2 0x39c6c284190756 0x1cfc23c8b310b5e 0x2b0c5b68980952f) (w 0x30d44b3881905a2 0x131c1db83cf01aa 0x26dc2838a2e81ab 0x27044a480d505a3)) (q (w 0x26da06ac9b51376 0x2a5c4c089671b56 0x35428582d305b6 0xc36f89b51336) (w 0x289c13e891d051a 0x131c00482d081ab 0x26ec4c089671292 0xaec16282c70dbe)))) (q (q (q (w 0x289c13e891d01aa 0x53e54b814e81ab 0x35427987d308f2 0x9f4513873f0006) (w 0x252446989b681ab 0x1b7c4dd898112ce 0xb3416b82d90fa6 0x9f448e80d5185e)) (q (w 0x1d7206aca270e7e 0xb145628dd50676 0x289c00186d70d56 0xa645c0427d81aa) (w 0x141c13e83688577 0x190411c8c01136e 0x26ec6ea872b0e2a 0x1b7c4e08b3f11f2))) (q (q (w 0x9f648e80d5144e 0xe1420b800f1f15 0x1246ea853906be 0x141c36b82d905ae) (w 0xb6436b42d18e86 0x24c21c2c7430a16 0x26ec38a82d10c82 0x27044dc8b3f11f2)) (q (w 0x1d0c06a80030dbe 0x14e206aca2704fa 0xb4647c827d8e56 0xb4213ec27d1939) (w 0x289c06a8c9d0dbe 0x3547aa802301ab 0x11e40a786d681ab 0x584306414f8e7e))))) (q (q (q (q (w 0x90c6f042d19f9a 0x90c670475d925e 0x1f7c618837f14ba 0x1f043dd8b17106a) (w 0x88c1a0833f0f72 0x25c1518cfd16a2 0xcfe17e84c1028a 0x142c1a0c2db0dad)) (q (w 0x234e2868ba68fa7 0x23e604b8293151d 0x2af248ec4410a85 0x198c54a493187ca) (w 0x1ba44ec4a278e2a 0x37bc3748822945f 0x32645768c94951f 0x2b2e3098d58952f))) (q (q (w 0x28dc5168a6913e9 0x33f44f04add942a 0x2732572c9611332 0x2bd64ea89d91596) (w 0x2b765038add1489 0x13dc25b8f870969 0x12dc6d084bc962b 0x35635380d49657)) (q (w 0x2cc66d78b291e85 0x2cc45aac6df13bd 0x2602598c0d5149a 0x29344e389b51652) (w 0x27fa598c0d51662 0x3541c94b5d8dd2 0x3545268b2896db 0x28be5178db316da)))) (q (q (q (w 0x2602594c18f0b95 0x26fc4dd89b5193e 0x3545178b7b938e 0x341c1528cf8945f) (w 0x2e2e37289e09703 0x3e145c58b811a05 0x2cc4517831b1eb2 0x19543854a2f81aa)) (q (w 0x28bc5bd46558696 0x184c49e4a2f81aa 0x2e06520893711ee 0x212c3c28463084d) (w 0x109a3c2c3d31632 0x1e1c3c084a50ade 0x1e063248a5c884f 0x213c2e685c90442))) (q (q (w 0x1e143f0864d084e 0x1d543ff874f07a6 0x212213c2fd0eda 0x484213861f0a7a) (w 0x9a4133816f02d2 0x8842e5408585fa 0x1db43bc81218c96 0x118c65e864d0c42)) (q (w 0x2c5c56887df127a 0x1f043dd8a9d1546 0xbf404287bf0f72 0x16ec08a8490810b) (w 0x484248442782de 0x193421385bf0c42 0x2b443ef8463091a 0x1eec54e8aa3162e)))))) (q (q (q (q (q (w 0x9a43df87b90f82 0x23dc4588085012a 0x280c5088a33126e 0x145c090ca4105fa) (w 0x192c0c544278bfa 0x118e0a085968317 0xd9c12f44918ae6 0x32322e6cab7032a)) (q (w 0x1fa40558fed0a22 0x1554445852f0272 0x14464158d8f085e 0xa14326c817050d) (w 0x11c2e68511017e 0xa346a18f3b12f2 0x15041114511932a 0x2db428884270132))) (q (q (w 0x290417e833f12ba 0x28444ca89dd1eb2 0x23dc49b8a031452 0x35452680031162) (w 0xdfa19fca2f1662 0x1652213c07100e6 0xb54581451188ce 0x29740c5874e8b9b)) (q (w 0x29220c5c7550eda 0x2e42387c6e50e1e 0x10e41d24785842a 0x1ee61318f3a874b) (w 0x46221cc43908bd 0x1cec31a41198b02 0x9f62bf827c88bf 0x3a8a31ac47917e9)))) (q (q (q (w 0x10d46c742bd857a 0x1ffe2748c5a886b 0xb22415c5c51669 0x19a410b42c984a6) (w 0x28be39d8c28842f 0x682581c05f18b1 0xc6471d41a18346 0x2cd62998b7e9663)) (q (w 0x3b2548c4d91521 0x13740044b7f9cfe 0x222600788888013 0x29fa057c4c1015d) (w 0x7b45454a7f8a82 0x1fe5af807e9517 0x34825afc741185d 0x19ac72d46038c06))) (q (q (w 0x2e4600d8de09717 0xe125d3c3571da5 0x21b46a0496992d2 0x2fd640a8ebe97bf) (w 0x1d1a167c2cf2011 0x239c5294747806a 0x7d612681f491cf 0x15f20f0c6ef03c1)) (q (w 0x1354534457d851e 0x29a61518cf494a7 0x16aa232c50308c9 0x6c3ae45ab8e8a) (w 0xc4614983108ebb 0x1f5a09fccc3027d 0x2dc75d47d78546 0x37925fbc2790172))))) (q (q (q (q (w 0x8c43078f070896 0x1c5c40b85dd1212 0x1cac38a858117f7 0x5e45fd4c0f8cca) (w 0x19dc41541798cca 0x2e2e1b38b8a9057 0x2f12038c0711721 0x2f7c0be4b9189c6)) (q (w 0x2f7e3e58bf4978b 0x1ae2167ce65059d 0x11c2324bf58542 0xc46260831088cb) (w 0x271c7ac831b16d9 0x994042431b81aa 0x2acc2468095022e 0x294c3fa883d1586))) (q (q (w 0x2db42fe83b713d6 0x22c4523831b1482 0x28a450188f7126e 0xf3c28b89dd149a) (w 0x271c131833f13e2 0x1b7c06a8a331422 0x361a042c0d5138e 0x338465f42638c42)) (q (w 0xc6e65e82630eaa 0x21436f870f148d 0x3d12042c0d5138e 0xea408c433f81aa) (w 0xe2451d8fbd1492 0x216042833f01aa 0x305a19fc5ed0d39 0x324c34e89670c22)))) (q (q (q (w 0xa3c43989b70bd6 0x1c5c11583671336 0xc243948def0cc6 0x26fc2b28d9f1292) (w 0x26e44da90071ef2 0xe2637786df1376 0x203c1e7cd091279 0x2cfc5d08875107e)) (q (w 0x29fc184891311a2 0x26fc4da90070982 0xe2436f89bb1372 0x8c1c4c5650dde) (w 0x1a9c680470f810a 0x1c3e04283890e1e 0xe2438786a71391 0x2e342524389810a))) (q (q (w 0x3c006881e8e1f 0x190c5654a538016 0x2db63318716967f 0x2e861af8b8d8e52) (w 0x2e764b08b9d1365 0x25825fdc6df1a01 0x14346f94c299aee 0x19a47824c2b85b2)) (q (w 0x1b7c5cf8c1f0e2e 0x2fb260fc6a70e5a 0x1b7c0114c2d86be 0x30c63538f04985f) (w 0x1cb41af87170cd2 0x2fea60fcc1f1bde 0x316660f8c358d4e 0x316e4e586a71ff9))))))) (q (q (q (q (q (q (w 0xe261c48c1f18b2 0x27043d68c2f1381 0x2eac5cf43898712 0x1eb648c8a9314e6) (w 0x37ba60fc2fd1271 0x31664e18c2f985a 0x1a19fc24f067d 0xd322d5c2d70b56)) (q (w 0x1f2c055825106b6 0x329407980f1017e 0x142c61585ed009a 0x1d0c1c2814d05b2) (w 0x142e0248c9a869b 0x2141c4858117f5 0x32c62838d78990b 0x160462d86a71909))) (q (q (w 0x31521c4c0850712 0xe0402d4c5585ae 0x30543748a3b0703 0x25e41b38be8990b) (w 0x48414682a10f72 0x29fc60a8a4d0dd2 0x1b7c5238c850aca 0x277404285171eb2)) (q (w 0x280c5148a11138e 0xb0c74341218712 0x1ba45f68a3a990b 0x30541938f430e4e) (w 0xe244e381211eb2 0x4842c08f5a8243 0x1a72042c389010a 0x2a8c58341218c22)))) (q (q (q (w 0x2140c24cb3903a 0x33563488a149987 0x1cb43ad8bed1219 0x26543578f428eb7) (w 0x222c37e8ff497db 0x2fb44e34ce18a3e 0x6aa042ccc3010a 0x2fb60e981cf0452)) (q (w 0x1cc460a832716d9 0x2db636c89b0864f 0x3bdc005800f1955 0x1ca455d8719163a) (w 0x17ac2868b6e9987 0xfa481e887314a6 0x3473480350f5a 0x2c3f78c4f001e))) (q (q (w 0x2aec0118cc30aca 0x61435386b5010a 0x305c30885f68f5b 0xa3c184897d175a) (w 0x3cb25d6c9e11366 0x3cb2093c153024e 0x18b442e8e55192e 0x3ad4661cecf0bee)) (q (w 0x33ac6618e7099d7 0x1a9c3d686b5010a 0x99a3d6c7ad0b16 0x19a45e14cc382b2) (w 0xeb45b94ceb86ca 0x27fc6758c4e99eb 0x27fe35a80850db6 0x26b449981590a09))))) (q (q (q (q (w 0x9943b184269a03 0x1624574893d10f6 0x4022132c3090c3a 0x34046758363058e) (w 0x3524132895b1472 0x157c696848b1a12 0x20fc40787bd1632 0x99618484c10a7e)) (q (w 0x1bd451c8ceb1111 0x99443a44278b12 0x14fc1848bab084e 0x2764675891884cb) (w 0x28346758e68884f 0x35a436d842704ca 0x27fc3d686b5010a 0x167c1738ae884cb))) (q (q (w 0x1bd443a883f101e 0x291429f83090c3a 0x23fc49f8edb13c2 0x99436c89f7140e) (w 0x34c43b642658f5a 0x2bc32a81870ef2 0xf54418886110fe 0x2f52173c4c1109a)) (q (w 0xb1c162895f1f5a 0x2a9c4828287051a 0x203458380ad0302 0xb9c3de8b191096) (w 0x29fc42683d507a6 0x290c2608a4b1dc2 0x23ec49d8023170a 0x28d450289df116a)))) (q (q (q (w 0x1ad41328a131456 0xd9409142658f5a 0x85c217860e8247 0x246210bc66903d6) (w 0x41454342e786ca 0x109e5cf8217842e 0x17fc55a815b14f1 0x34b43a884391016)) (q (w 0x1ed43f3809914fe 0x190c2608a5d195e 0x85c486415b88ce 0x265c36c899917ce) (w 0x99635a808504ca 0x203c3c987bd0fad 0x35c09d8e668873 0x36b42cb87911522))) (q (q (w 0x99209dc145012e 0x317465042658d4e 0x2fda2cfc64308da 0x2c6a3d6c349051e) (w 0x34ac09f47b59ade 0x8fc09d413f828a 0xa8c34086830b1e 0x20f4561831a8277)) (q (w 0x163e7e887548637 0x166c38583750d09 0x1f9e43f88611062 0x15d452e8fd30c9d) (w 0x1a1411f87e70aee 0x313a43dc83110c2 0x2aec48648899576 0x40c17c49ff9326)))))) (q (q (q (q (q (w 0x256c55d8a72941b 0x2f9e1e985c8956b 0x1db4021816b0369 0x193c342416b8ece) (w 0x8fc1be476788da 0xc1c3aa4bf7868a 0x328655d891898bb 0x20543e58b651221)) (q (w 0x340610b87ee96cb 0x2e5a681c2171cd1 0x185441585a517c2 0x291451f89b312fa) (w 0x20922d2c9e11496 0x1b6c4d546159ab6 0x162c6c748259362 0x2aaa415cc3f16e6))) (q (q (w 0x292a555c63f16e6 0x85c0064be19e8e 0x19740f58eb09a23 0x1aac1324d1b801a) (w 0x16962d28a3684cb 0x1db268fc00d1e9d 0xd443bc816b0482 0x1ec44408d2d015e)) (q (w 0x2a8c1ea8ac3106a 0x2e4424884f10a2 0x172c5f7884d0166 0x1304148818911ea) (w 0x2e61608078815f 0x2b40c08cb31019 0xd541608b050506 0x1e6418842419496)))) (q (q (q (w 0x204c40c88210f76 0x17c42c58a0a8623 0x257c057897b06a3 0x27cc1208b6d0622) (w 0x23ec5218b85026a 0x22d45258ee11276 0x2141728a35132e 0x30f44fb82650d6a)) (q (w 0x35dc58586f4815f 0x2fc5c3896105f6 0x2c141aa8ab70032 0xc3408a81fc8033) (w 0x15cc40883b9061e 0x35dc3a882230ade 0x258404b82931b16 0x149c58b8c4c822b))) (q (q (w 0x124c58d8b731076 0x10b4415801912fa 0xa0c82480ad00c6 0x2141aa82c1160a) (w 0x30f429f84c10d6a 0x187413286a713ee 0xd4408a4019948a 0x187400c8dff1366)) (q (w 0x23fc49f8a4515ba 0x61436c8a371172 0x30f426080af0a7e 0x1ad404282e513ee) (w 0x143477f40198d4e 0xd45298a7305b2 0x14fc00588731b16 0x2a4c62787cb16ca))))) (q (q (q (q (w 0x15943ad8d11001e 0x1c6410b84271a02 0x1a9c00c872d06b2 0x6613286b5010a) (w 0xc444af40af9f4a 0x1dca08ac93b1362 0x12942cb813307aa 0x34b46bb8d490952)) (q (w 0x21e44078b19106a 0x14fc26086f510ea 0x61401182f105f6 0x1c642b2836f0f3e) (w 0x4ce575872d06b2 0x28144b683531341 0x23741f689871402 0x4d617289fd123e))) (q (q (w 0x7f651286db1455 0x8cc35381350266 0x250433780b90432 0x2bc39683590e2e) (w 0x99435a80850032 0x3a5c75940198d56 0xa14824806100c6 0x1ad404283550582)) (q (w 0x4842de40af84ca 0x20f412c85ed0c82 0xedc40c8ee317de 0x45461589f300b2) (w 0x1d044cb88b51dc2 0x30ac4b040598982 0x5b414887db19be 0x54205cc97d1366)))) (q (q (q (w 0xe8440a847b1b8e 0x18b418a85f70d4a 0x4bc72a806300be 0x9642f682d70b16) (w 0x2e208ac6a70e82 0x130402c853f0db2 0x229c08a818505ca 0x99400c86a7015e)) (q (w 0x21407f86b5010a 0x3b3c3538c3d0d6a 0x30ac55a40598d4e 0x14fc4398d8b14a6) (w 0x2e7c2b28b651526 0x2e8438c89ff0fde 0x21402c83591112 0x1a9c3a086770d6a))) (q (q (w 0x6635582650032 0x6450a86a70d21 0x284c6818cac80b3 0x21400c80590d4e) (w 0xf9425c40198d6a 0x1041fa40598182 0x188443d880f0fee 0x13542368d590c3e)) (q (w 0x27cc4fb8041876e 0x23ec5218c79170a 0x28d445a8a4b1276 0xb6c353874913be) (w 0xa1a057c1ad019e 0x1f8a05cc0370072 0x188443d880f0f7a 0x4562368d590c3e))))))))) (q (q (q (q (q (q (q (q (w 0x4ec53481fb18b9 0x15d41a48bf714ba 0x33946fc89050aee 0x20c4430887f058a) (w 0x27cc21c8c790fc2 0xa8c26c8145022a 0x290c4af8b85012e 0x22d4525893b11f6)) (q (w 0x1d244ef8a35132e 0x6b405786a713ee 0x3112057c0190d6a 0x30c1638cd319a2) (w 0x3cfc1b0902e8243 0x19ca099c4f71c0e 0x2fe4304817f14c6 0x6461f813303da))) (q (q (w 0x25c26c811513e6 0x1ed4308812112be 0x2f844bd8b850542 0x292c49d88fb1486) (w 0x277c51a8997116a 0x6405786a713ee 0x16602c8e06815f 0x12cc45e84550795)) (q (w 0x3c648812701da 0x30fc67a8d8f0a5a 0x30c4204115885e 0x8e475c84b48267) (w 0x30cc30485610ce6 0x2d344fa413583da 0x16409a86110db2 0x6427d82db022a)))) (q (q (q (w 0x16605786ef13ee 0xce208ac2151555 0x1b644f64135842a 0x74209dc6ef13ee) (w 0x16409d4151845a 0x31c25b4059815e 0x164649813a83f7 0x16605786ef0e92)) (q (w 0x90625a85610a4d 0x1b2132c21302fd 0x33d429485270c06 0x4ec0908ec6861b) (w 0x6402c80af05ca 0x2be108817e80b3 0x310a090cbf910ca 0x14ba02cc6ab00b2))) (q (q (w 0x12d425b83af1242 0x269c54889468277 0x2a42187c97f133a 0xa3c13c431195fe) (w 0xd4657a89da8673 0x269c4d68b3f133d 0x258a1a9c9ab1352 0x2fa2213c28f052e)) (q (w 0x13643eb449386c2 0x12c440a8b888aeb 0x2cfc5cb896a8963 0xb1463c45778c26) (w 0x16602c8fa48b97 0x7ee25b840503f5 0x1d6e2978be50a51 0x255c4c78cfd1381))))) (q (q (q (q (w 0x1b944da43438686 0x97e40a825e8ee7 0x72410985251555 0x8ac11c8f070c1e) (w 0x30c02582830462 0x3adc7678197050e 0x16406a82c50b96 0x172e35387490032)) (q (w 0x1a9c2e586ab1589 0x1044db45cb80b2 0x191c44c88d11226 0x1e66038859a8083) (w 0x3f8c7f586e50081 0xfd2020c7731e66 0x187c31088350f32 0x1f9c6ac88830fee))) (q (q (w 0x13541db846d1c1a 0x1b9432389b71336 0xd0c4eb47738ee6 0x1dce3f587730687) (w 0x33c4fb80411ed9 0x1aac3b94041835a 0x10461e89f7035a 0x16406a85650b96)) (q (w 0x1643538f6d0d4e 0x1d2635387488083 0x3f3c38547739926 0x26e23cccff30dca) (w 0x273c4a789871932 0xbf45a8434f869e 0x27ec4ea8955131a 0x2b94516479f937e)))) (q (q (q (w 0x1f5e4e58cfb140e 0xc3c13c8cc72009 0x2c241e684b9015a 0x31e2187c34f0686) (w 0x1e7c187828d0e92 0x1ef43e4884b0ec6 0x1e6443f88850f26 0x1aac3b987eb0fae)) (q (w 0x159400c804109ee 0x1062e5805901aa 0x1cd210fc6a7043d 0x1042e580590d56) (w 0x1042e58059043e 0x105c226847e8083 0x1b644af40598832 0xc3e36c8a2a843f))) (q (q (w 0xd0e26a84e3129d 0xd0c4f184d91299 0xb1424984b08687 0xd3e16284931f26) (w 0xb145c488170509 0x124c1a7806c8963 0x16f21a7c019058a 0xc141838a9d0c4e)) (q (w 0x2bec534881108d2 0xedc0a2834917b6 0x26c44f9893b012e 0x22d44af899713be) (w 0x172e0be8bec88d3 0x29a418286270ea1 0xd241db853d0a82 0x27cc49d8469012e)))))) (q (q (q (q (q (w 0x257c4cb89df1362 0x1b641a18677116a 0x59c17d8f508687 0x205c42e81cb1b62) (w 0x16840f5824f0bee 0x26c44f98b9f076e 0xc3a234c6d913be 0x311c23482db0686)) (q (w 0x17b435385fd030a 0xd3c02086a71d9e 0xd3e7b0852e8687 0x39c21a1c6ab0685) (w 0x2d343088bb50bee 0x292c5168a0713ea 0xd0e02086a70686 0x40bc00582311b11))) (q (q (w 0x4fa09dc13b10ee 0x159432a870b0ca6 0xbec18283070276 0x10e4534883110fe) (w 0x24ec47d84d90692 0x257c4cb89df1362 0x19dc5028a35116a 0x12c424987ca8277)) (q (w 0x205c6e3413f858a 0x11c20585a1049e 0x10e627b86ab05b6 0x29a442e82fb1b61) (w 0x4ec1a481ed11e2 0x1b644af89df1362 0x4fc21c830f188e 0xfac0d686a7030a)))) (q (q (q (w 0x1041a184f70d56 0x3af4055413b8032 0x3224079822f0182 0x102c12781271b8e) (w 0x13dc35582db008e 0x4ee09d8fa4824f 0x1a9c525812713d9 0x1aac09d8a07145a)) (q (w 0x49e02080190686 0x28144f983b71dc5 0x96a187c6d90277 0xd0e352869b045a) (w 0x2e221cc3610b41 0x3c006800b0d9a 0x3b3c00c84391f26 0xc3a05cc6a70082))) (q (q (w 0x2eb4738430f85ca 0xc3e09d830f08d3 0x2c6c67789350c4d 0x37143e3883d0f76) (w 0x26c477181890772 0x265c4ef897b1276 0x14f65028a35116a 0x10bc007865d1c09)) (q (w 0x189e78a82f68a83 0x1b644ef88bb0a79 0x14f62fe82e50cee 0x3b3a234c4691495) (w 0x1aac05c84690a7a 0x10409386a7030a 0x2e60cb81d08083 0x19346694127849e))))) (q (q (q (q (w 0x3dba234c0c3058e 0x106020853d8d4e 0x40244a08bc31d9d 0xd5435382c10506) (w 0x10bc01b464d8082 0x158c081852f1656 0x1b361ab806c8ca7 0x30fc7038735a05e)) (q (w 0x19340208bf319ea 0x17b409747498032 0x27ca097c74104b2 0x29123a0ca431ab2) (w 0x19043a086d90efe 0x29dc30787418c22 0x7ac8178e07085e 0x1d464fb8eb706ae))) (q (q (w 0x257c3b9c29317a9 0x19ca3bfc9971362 0x7b46f5860906ae 0x10400c8749061a) (w 0x19345f9812f061b 0x6402086a705ae 0x1d261ab8eb6825f 0x12dc5058921141e)) (q (w 0x193427b85f11be6 0x6402086a705ae 0x1e4c0978ece8f27 0x1d0475c412f8d4e) (w 0x3adc3a883571786 0x40bc4ac474193ee 0x12c0e881d3102e 0x9642f6854109f6)))) (q (q (q (w 0xb5c1f68741000e 0x6409780410d4e 0x290c69a877e800f 0x2912097ca351496) (w 0x21d441f86d915d2 0xf34097853f0dea 0x59c49086110972 0x32440e588d31582)) (q (w 0x250417d8391085a 0x2f0c178904905f2 0x3adc1ab824d03d6 0x17c463c8df313ee) (w 0xfb4326800709ee 0x6402086a705ae 0x1e35586a71d9e 0x4be00c865317e5))) (q (q (w 0x30f43a086a70619 0xea186c6a70082 0x10b4315834f2076 0x189a097c019025e) (w 0x5947b081a9000a 0x7b468d817f07ca 0xeb439a812f002a 0x2012002c01917e6)) (q (w 0x207c41b880109a2 0x2a097c8690fda 0x4ba0d4d02f06ae 0x1682097cf3909f6) (w 0x4bc1a7c00d06ae 0x142a081a90d56 0x19340208019061a 0x21da002c6a7000e))))))) (q (q (q (q (q (q (w 0x5fc654412f8352 0xd5c0908bc314d6 0xf6c09786ab1d6e 0x3ce2090c4f7096a) (w 0x18347888455202e 0x2504031842d02fe 0xd5c0f58bc32092 0x4840d486ab1d6e)) (q (w 0x13dc35380070082 0x2272003c019000a 0x1c2a081a9069e 0x10400c800509ee) (w 0xec01b84bc800b 0x1a9c0028ece800f 0xd9454a40058a7a 0x161403f86c50e32))) (q (q (w 0x1fe1ac87188083 0x1ca45138f910e31 0x142c280d50082 0x2ef451a40198032) (w 0x4865b689b28083 0x151c1e583e71179 0x3472097ce071b1e 0x10bc6c7866d0f0a)) (q (w 0x21941088bf88353 0x3954097800d1516 0x4ba186ca9f0a4e 0x1d243368c0918ee) (w 0x2d62097c5471c92 0x27d45228b571a72 0x1b6451b8a151ea6 0x1062c68c3d0082)))) (q (q (q (w 0x2432174c24905d1 0x39c44888a731816 0x24645cf8e69189e 0x774556806a869f) (w 0x25821e5ca9f03ce 0x28544d989991272 0x8ac35143e7940e 0x265c47c895e89a3)) (q (w 0x32a27bca13140a 0xbe417881cd0206 0x390a2a0c2331282 0x19b4556462b826a) (w 0x194e72180648c9b 0x294c62780091219 0x257a362ca732022 0x27cc4cb897b0012))) (q (q (w 0x109c5e54735940a 0x26cc4cc897d0612 0x1b6450389f513c2 0x1f4c02544278276) (w 0x16ae39f85ed0b56 0xa4c01f81891be9 0x404405984c7012e 0x294c3f7890d1222)) (q (w 0x1d066278a731cd2 0x1d460bb8a0d0195 0x2a840d4806b1e22 0x277c1a484f68eff) (w 0x265c3da897a8693 0x194436c8a4313be 0x2c65544f795d6 0x1e0c48e8fee8ca3))))) (q (q (q (q (w 0xc1c18287c71586 0x257c1a48c95098e 0x24ec4ef89b1132e 0x284c50288b51496) (w 0x1e0e18488f88693 0x27844d9899912c2 0xd2436c8a07142a 0x1e4e21484588693)) (q (w 0xdb23cccf0706d9 0x164e2168e030b26 0x70c1a7865d0d45 0xdb23cfc5eb1926) (w 0xbc2268ce0309a2 0x1a941198c03026a 0x324c0e1834f0d46 0x24e410f41c38bd6))) (q (q (w 0x3ada10fc3e70d22 0xf9e4368065177e 0x192351c22705e1 0x168c72482e91e5a) (w 0xe1428542e988e6 0x168e3a1850718aa 0xbc417c820d1ac5 0x13dc2d247b5999a)) (q (w 0x3a5c42e860a89ef 0xa0c16380c88b4b 0x7ac4a08b0d0516 0x1dfa3ebc3611786) (w 0x7ac5e182f11282 0x1aac5078fbb1d6e 0x1a9c7d080190d4e 0x11c16d8efe8eff)))) (q (q (q (w 0x18c2a38e548fb7 0x32c5fc8e068fc7 0x40c71f81a9026a 0x6a63f18a0f1542) (w 0x232c3f3c6030c4d 0x1e6411c863f042a 0x1f8c0d4836d0fd7 0x1aac35380190efe)) (q (w 0x2b023bfc6a71d9e 0xbe40818525026a 0x164c3f5480185e2 0x1aac3eb81eb1002) (w 0x1dfc76786a71d6e 0xb1c36245938d4e 0xf2425882870c6a 0x3c3e5881507d2))) (q (q (w 0xf2635580190872 0x1f4a1a4c33b0691 0x109c258c73f0bda 0xccc1f48635069e) (w 0x18b468e8a770bee 0x1f8c1e4903703ca 0xb9435586a70032 0x18ac31e43c98b26)) (q (w 0x93c2a0869d108e 0x1a9c1e48ece884f 0x3adc21c8fa48793 0x168221cc5930d4e) (w 0xcfa1a4c5170692 0x1a9c2a084271806 0x109e12785ed0d56 0x73419f82130c79)))))) (q (q (q (q (q (w 0x13447568e0308ee 0xd3c1278349084e 0x16342f684b10096 0x164c39f86ab0d4e) (w 0x1a9c18784390032 0x164c17286ab030a 0x1e7c0e1430f8872 0x19b20e1c5eb09a2)) (q (w 0xb740738cb10d12 0x1b5c64d84d10386 0xc3c28385eb08f2 0x164c39f83c90872) (w 0x39e35586a70032 0xbe41cf814d1229 0xa0c804822f0452 0x1d0c1aa82c1160a))) (q (q (w 0x4bc18641c38032 0x1a9c00c85ab1d9e 0x4ea097c0e70d56 0x1aac353812f1d8e) (w 0x4ee17280e70386 0x1d0216ec7e32091 0x3b3c81b862d0bee 0x64097813b12d2)) (q (w 0x39c0e186ab0d4e 0x40c31b83e6825f 0x392450782dd05e2 0x2d7c54287490277) (w 0x1aac353812f0a0e 0x4be07380190e86 0xd3436285a11d9d 0x1aac35380410b56)))) (q (q (q (w 0x87a020c6a70e92 0x39242a385b9029a 0x168c3658ba705f6 0x30f40908eb705d2) (w 0x4bc2b280410a0e 0x145c07387430386 0x1aac0c286a70032 0x39e0d48ece8083)) (q (w 0x4be353857f0d56 0x4bc54088b71d9d 0x13cc120866d0d4e 0x1042bf8c9d0ac2) (w 0x1694767412f8032 0x152c25b86a7025e 0x13cc120866d0056 0x1042bf8c9d0ac2))) (q (q (w 0x1d44178412f8032 0x4fc668901d02ee 0x5de35586a7162a 0x1f9a073c57f01cd) (w 0x3e24465805f026a 0x2bf20d4c7e3206e 0x7ec27b85f105b6 0x3ab4701822b0352)) (q (w 0x5dc35586a701ce 0x15fc09784b70f96 0x39e020801909e6 0x4bc07385eb029d) (w 0x64020857f09e6 0xac36682f081cf 0x15842a3866d1c92 0x4ea097c57f0482))))) (q (q (q (q (w 0x2d7c54287cb06ae 0x12dc0738743025e 0x1042bf84f3193a 0x10635586a70032) (w 0x1041c4857f01a9 0x10600c86b5030a 0xc2412281890af9 0x1fbc5cf9011002e)) (q (w 0xb9c5b2800f0016 0xd9419d890d1dee 0x39a43c18a7281cf 0x48c1738b65173e) (w 0x4be1b2833b121a 0x39a400b861d1801 0x3c00587ef173e 0xd945298ef70246))) (q (q (w 0x4ee36d89748247 0x3546ea827d0245 0x160439587150c82 0x48e02086a70032) (w 0x2c07387db025d 0x48c28383650f96 0x3546ea8d9704fa 0x1aac35380190b02)) (q (w 0x305c80840e78082 0x208c14784b10c2e 0x2d94007800b025e 0x328458e83091dee) (w 0x614355802301ce 0x3546cb83650d4e 0x10413e85811baa 0x25042ea40198032)))) (q (q (q (w 0x67c71640418bb2 0x3d2c4f040d58bae 0x48e3338eb681cf 0x982097c3e304c2) (w 0x199c006414f9cfa 0x53c01d8177914a 0x646c7812f0bca 0x8dc33841a99542)) (q (w 0x4ba0e1c5d90baa 0x64013821f801e 0x9f667a8ecf1542 0x3416ec03b029d) (w 0xb9e5508027001e 0x6a635381a91d9d 0x2a0a13ec6a704fa 0xbc47ae81c303ce))) (q (q (w 0x6a467a8c9705ce 0x1aac550827d0bca 0x40aa0d4c0190d4e 0x10b40038e3f0196) (w 0x40c2938a9f1b1e 0x1b240e1427d8a52 0x32c8158e7b096a 0x9f47ae83cb05e2)) (q (w 0x14a435586a70206 0x3400341c3953e 0x2a84013827d801e 0x158c37d86f285d3) (w 0x408c73d83b10892 0xe8c7ae430d875a 0xba418686ab192e 0x2a8406881c319ea)))))))) (q (q (q (q (q (q (w 0x34600c81a90d4e 0x1ac2ec8f7f025d 0x31dc01c803b1136 0x646c78e55062a) (w 0x3b3c06886a7153e 0x179410f40398d4e 0x2a8467a82e7004e 0x3b3c01c80190d4e)) (q (w 0x229400340398d4e 0x33d42938d8f0c02 0x3b3c550801905d2 0xbd201cc6a70072) (w 0x177c02040d1992e 0xebc01d41a98032 0x1a7a0e1c5270082 0x158c1148457089e))) (q (q (w 0x14bc33081030bae 0x70c0d483af001e 0x2a8400c85df05ba 0x2d1c00641a98d4e) (w 0x642ef81a90387 0x2a042eb40398072 0x640d4c041102e 0x4ba173c039043f)) (q (w 0x3c1c005812f800e 0x14bc294842f19ea 0x642f286a70072 0x363c67a8a7685d3) (w 0xba408282ed025e 0x642f286a70072 0x4be35382e71d9e 0x348158265004d)))) (q (q (q (w 0x179c09780190d56 0x1a9c767801905ce 0x28605088be825f 0xe400c85df043d) (w 0x13045094039825e 0x18463a412f9456 0x4be0978a04843f 0x28608280a1153d)) (q (w 0x99644d842f1195 0x1e1401341238246 0x48c54f8c090016 0xe435387e3206e) (w 0x84c01341238032 0x48c81b800d2056 0x48e7d280390032 0xb9e0f2862d0c11))) (q (q (w 0xe47d28659206e 0x285201cc0190246 0x27ba091ca071852 0x28044ad89770012) (w 0x8cc2eb40099326 0x8a42eb42e9845e 0x10bc01d42ed845a 0x199c0f5860f161a)) (q (w 0x149408a8626861b 0x9c33381eb0c1e 0x6401c8ecf1d6e 0xba458640398d4e) (w 0x6a41868e2c822b 0x177c7d2865919c6 0x177c0e180190072 0x7c201cc0190072))))) (q (q (q (q (w 0x325c6ee41c38406 0x303c328430d843e 0x1a9c5cf8ef7001e 0xe46ea801906ca) (w 0x6a46e6800e861f 0xcfe01c801905ba 0xd2639a86db1d99 0x32446da434d9dfe)) (q (w 0x1b4c074434f8206 0xcfe006833e8713 0x2c1d1c3651b99 0x208a1d6c0190072) (w 0x5c32086651596 0x2a4c4848c4f14a6 0x6401c83a3001e 0x642f2830f075a))) (q (q (w 0xe8c1d6833f001a 0x175219fc0390032 0xeb6335806b07ba 0xeb416ec00f05b9) (w 0xe221e4c0390032 0x40c648834f02a6 0x346068852c869f 0x134068834f0691)) (q (w 0x175c17486ab0332 0x1ac2ea8717075e 0xb743358365042e 0x16141e480cd0032) (w 0x3461878039067e 0x1c8416e83651c99 0x34601c801901a2 0x356006866b01a9)))) (q (q (q (w 0x34400583650229 0x34601c801901aa 0x184c5b38d6d125d 0x11b41378823022b) (w 0x294c80880170076 0x2a4c40a8c4f1232 0x1aac1a642dd801e 0x393439086cf0da2)) (q (w 0xc3c16e8365042e 0x3442f285e7009a 0xcfc2c280cd0032 0x19ac65342dd8072) (w 0xc3e00a800d07c6 0xb7400583651e41 0x161406885e5061e 0x34601c8019067e))) (q (q (w 0x3416ec00b1e99 0x39343b78d9b067f 0x6439683590d4e 0x19ac6c643498072) (w 0x9d401c801916ca 0x39321a6c34901a2 0xd345b28e5f0da2 0x3441b182750032)) (q (w 0x38b2068c0390692 0x3442ef8abb0cbe 0x183a068c0390032 0x10bc36343498cce) (w 0xd3e1d78040869b 0x66c16281f91871 0xe261f1804083f3 0xdea1e4c66715dd)))))) (q (q (q (q (q (w 0x2cc1bdc27915da 0x2a5c50943e7828a 0x28ac4d8895f132e 0x166a213c9c913be) (w 0xcf41bd4439905a 0x26d2059c0b3028a 0x205c5b1437b96aa 0xf9c4c0436986d2)) (q (w 0xf9e4dd899b1292 0x54612f894102a1 0x97e005800f0069 0xc2402e828f14b5) (w 0x113e6bd80588893 0x25ec4e48a9b132d 0x308471644b193be 0x1d6c030860489a3))) (q (q (w 0xb72279c1390866 0x1d34268866b001e 0x1ab435480d50b02 0x14be1ac84a289ef) (w 0xba422c8e4905e1 0x18dc1c4800f069e 0x14bc1ac85810902 0x1a7a27bc4f70d5a)) (q (w 0x40c09a821f08f6 0xba417682f905e2 0x1cc439187110d62 0x13dc32f84d11c5a) (w 0x3547a742ed8b02 0x1ab417680a10746 0xbb613a8b6481ab 0x35606a8f030081)))) (q (q (q (w 0x14840ee89e50e99 0x1346714854d0a9e 0x3924126886b00c9 0x1ab431b874d08b2) (w 0x3f6c1d7852d0206 0x3542fd866b0902 0x16041b28e4d09a2 0xf8c2ee44f78d52)) (q (w 0x17ec335819909ee 0x305227bc0d50d52 0x132427b852f8d6e 0x3a264c6a90b02) (w 0x3cf400886d51fb6 0x35435485fb0992 0x13241d1800e8993 0x15061878f4c89ef))) (q (q (w 0x13241d18a9f0d5a 0x153c05085408a8f 0x13241d184f70a8e 0x40c63980648993) (w 0xec429684590ba6 0x3ed417c44f78022 0x1a5c27b8525075e 0x3c57186990d1e)) (q (w 0x132406a865f1f2e 0x10cc358821e89ef 0x1cc40828d5b0c4e 0x24243568c2300d6) (w 0xc3c264865f09ee 0x442e983b089ef 0x774125868f0476 0x197c7cb800f15c6))))) (q (q (w 0x15061b284a28497 0x153c28f824b05ba 0x132418784f71c52 0x1ac40e0424b81aa) (w 0xd643548c050bc6 0x132412580d51c6e 0x26c4638899681ab 0x92e81386db0383)) (q (w 0x35433282171211 0x2bba16ecf4901ab 0x17c0f944c98cd6 0x174c296823b020e) (w 0x260227bc013075e 0x1b7c4da896717ea 0xa8f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1049465171914481850),(2,9372067512210538848468),(3,999917327796682898),(4,72543371497183896128389232),(5,1425555),(6,1425571),(7,1597614),(8,129758010237125),(11,1080970574069645424),(12,136904634491092),(17,140204444532860),(18,2515273827054778924394453972156422),(19,1062978720179380399),(20,210470662604424519479910858758),(21,67103463572352742666379435),(26,106663500726409),(27,106663500767378),(28,1144051209248342203),(29,109414427410578),(32,15571148998),(33,145140366901257),(34,145140367032329),(36,11275534473),(37,13423018121),(38,13423149193),(41,15089778950057228369924),(42,1139541013624791229),(43,1117025214377279707),(44,72544109475053028991615112),(45,1148557009375183023),(46,14020088505352482988085),(50,13691617436),(51,14942214005766452543494),(52,968374537346662553),(53,106664373272722),(54,1035949974515941550),(55,131954281685163),(56,29319255323512129057988617),(59,767597786244073872459924201513),(60,1148520721666203814),(61,954862087989067925),(62,9298122900026426335321),(63,1153061707239137467),(64,10256777031044749778965),(66,8486488679886760657016),(67,1878015339741216787),(68,1144050660432199899),(69,12483518613),(73,3434446805586080914591654497627539418313261062),(80,1053964373293752467),(84,810733705035423890),(85,954862087519248530),(87,103915929796773),(88,12618144951954359705625),(89,2535541387120615085857671664279577),(92,70124486763723117825433736),(93,10256632915856673923090),(94,4371425195262223874927561236220382134541615110),(99,100065759912082),(100,117657945956498),(101,9298023808193998921884),(102,117659959222418),(104,136903896236219),(106,77077544382600644134502587),(115,139653681774656),(126,1008926177526521949),(127,15033917536),(135,841895944026637555944877654045),(136,11806208975238511067165),(137,1531272257522507853),(138,34156102390195001720578089),(140,1148557009174143195),(141,129660688624812113319378964),(143,1144053402029727841),(144,139654889652278),(145,841876001399765426124029132853),(147,72846340749794557503545480),(151,9298167937128117272665),(153,7932928714643200041113),(154,9298226471827102138524),(156,999919527357005975),(157,128654135762984),(159,136901748514985),(163,3925084978690034160298186035210090068287086596),(167,1044962120432107666),(168,72544367765485662663680136),(169,123158188531868),(170,123158188531864),(172,25692219556204164505796614),(173,9994109563833406745211435373062768090325345381838285651197413293459292164),(174,1878024136908111907),(176,102266259726501),(181,4326747475466501712712138131430251301357879300),(187,1058472918777290915),(188,1153061708111864023),(189,98967724818553),(190,98967590576290),(191,98967590600869),(194,2039860),(195,14093884489945752018975),(197,32702359267591966461027046038783956510260336836612),(200,10846928735012546469922),(208,15503646887),(210,819750800968704162),(211,1085498367583641769),(212,15571148991),(213,1035927981531652258),(216,10920765254751643549704),(217,188573156950054),(220,1148550412104114351),(221,126456052408487),(224,1135007173736104057),(225,1053939631262097570),(236,1139541013625004219),(240,114856217959600177449631804),(241,5152316418058539410215648904888446),(244,15771984035),(247,1148557008100139198),(250,77380587516749996168175785),(251,11806208971939237896224),(252,1121523866067722409),(253,70730351788231613841064088),(254,138554170409056),(255,1058469622390153421),(256,869297544769233062),(258,102266125508775),(259,76171108344352201986490524),(267,1148547112294113455),(269,138550948774050),(270,1135043459902242940),(271,1135019818925662388),(272,11806208974138999431207),(273,27808540860932401333182484),(274,1396176911138742319),(288,69521425973122233628549320),(293,9298276034512277635193),(301,864788446912544936),(302,1080961229026328744),(303,11678269577),(304,1071983718196330642),(305,195720653479981),(306,5111761503278835206603662425342098),(311,1148547113099509926),(318,122060220514450),(319,98967724433473),(346,106115691372725),(347,1040435979809628329),(349,11437373174605591011353),(350,9445602261084432310432),(356,7121258459103539544200),(357,138550948839478),(359,855784546662424729),(360,1062978718233215141),(366,77077655117111030766543048),(371,1085498367852109997),(372,127558852403371),(374,140200283398318),(390,343043510318984712995771853243316081950867),(391,1148544912935420067),(392,93393098616422109410435094),(397,8458737859749358344509148346056708),(402,112163139592373),(403,1148554260596138104),(407,128656552321171),(408,1135012671898730676),(409,14228742341),(410,76171182144862937354559690),(412,11437274093764252966934),(415,138554170163374),(416,9445854489604351402137),(417,633898146602654634422681567400),(420,1058472919582498986),(422,8670969634170376503442),(423,127558852632771),(424,594281949282472158266152099904),(425,594281949503941177944601960502),(436,574462213715251956608604119176),(445,138551351525440),(448,1148557009375551663),(449,1157531219791372454),(450,1121523865665151129),(451,5172603779725170112495647458713755),(452,1044962121505898690),(457,136355146301499),(465,1148544913472184495),(466,1486237360290619461),(468,1148554260462264440),(470,77077581330124837706023058),(479,855786745148760218),(481,77380144655277889911382176),(482,136355146842232),(483,71938207566063035659657379),(484,1058473471284469929),(485,8191345281054136459435),(487,59157542099116854938666624177286545414),(491,14462634706242028232770),(492,12027736546106405347394),(497,117661167575234),(498,126457260597442),(499,291312614327069576241233699792346696597560),(500,126458200121538),(502,954869236425367636),(509,71334740848004541286244489),(514,1053964373293457555),(515,129758144454851),(517,65289816507438527444885640),(518,1153061708312797359),(526,9150395774467387613225),(529,103916332343442),(531,41875225656872440087137695958712680510),(538,1058467972921188538),(540,12654903335411560087584),(542,14093884491595019575358),(545,126941195970631135958483012),(548,37782916774043986510127124),(551,4868352778576129060276273673707656),(557,1612349146651041871),(559,1139543211641413805),(560,631424382328749157058640044152),(561,106389051217826615440973855),(562,554661520316097153898801971348),(564,136903627563161),(567,12396644407632502292552),(568,1612358492499927119),(573,123159329734856),(574,633897843965326331746117583008),(575,131956429430988),(576,131956429430984),(584,106389051208817217095868447),(585,842274297670394025),(593,8228243272802927886523),(600,5111642645316998729479975353172024),(612,1148545463831879849),(614,1117015867252736089),(616,349851484130927042252178757370806774751407),(632,105565331505273),(633,8634076146022890291351),(635,21742446359666960882552699651216942962496624779426),(639,130307833028802),(642,11363487116369903132708),(645,574473699433001613256222376088),(648,106389641527148872808988751),(661,76473229060259465408258235),(663,16644423768),(666,9372063005311704744025),(667,12544195846072802320452),(668,140754602934471),(670,17047691450),(672,77077249243705412815380655),(673,2515256503451195987853398637674500),(675,7084387492802480545913),(687,12544348973408069525572),(688,126457461932231),(698,3791545958151199986923238489114099800038572036),(699,61148544704008869900717437871033327681),(708,1711436585461579836),(711,534982368799151339983593044369800909946884),(719,34156139382774986936344649),(723,77380661375809176966316254),(724,7896039730096213516434),(726,819738698890780713),(728,1071985918763294925),(737,983045),(741,4706088536082561941140490478174344),(742,70125113998057619821199513),(744,1148548761762848943),(763,1085497268340482223),(769,71637525768281353465749659),(770,102265051635863),(778,628940038957635722328054972542),(780,195720251088973),(781,195720250826797),(786,1121528814340202687),(787,103366643802266),(793,139104396091548),(795,138554573168874),(796,2793753),(806,8302034752696185479340),(807,18776927656597554358921924727409786884),(809,7527127369369341255836),(810,14093884486097931083823),(811,2555858464789129534723152861593606),(822,123709890977964),(837,1148557009375158447),(838,1400676113659125801),(840,138552827437142),(849,855787295844212911),(863,66526359593015),(867,999919527357005970),(886,14757962780697525174330),(888,9445881515601370595550),(892,77078356133926475786887390),(902,614076294935477124259111960726),(903,1391663967810281542),(910,2924897),(923,117269973957713831009583108),(931,4868332967303522188213834308927634),(935,14351864145614343290884),(937,14499438098204019703812),(938,14499483139698522718212),(939,14794631044877875544068),(940,1071986469458370723),(941,1053964373293809818),(942,500914421643802301898114548126626210775049),(943,1396207697866981431),(944,130857387212871),(945,3547457),(946,12654903335411828588576),(947,33615797800454844015770201985496790704713453584388),(949,3252489),(950,14315015698961427202052),(952,14610163604140780027908),(953,11363577185613537116185),(954,14942204997467551956996),(955,71946189447526627066582140965877841926),(956,14351918195407746891782),(957,3023201),(958,14610172612439680614406),(960,970579147049783329211019296774),(962,15906611389),(963,3514711),(964,3186967),(966,3252503),(969,71334740911058234872725699),(971,1139539911093215405),(972,9372008968162014388406),(973,3186971),(974,3383643),(976,3416411),(977,3252519),(981,3449129),(982,421971238565700394553513316454088336080900),(984,3547433),(985,3186987),(986,41875509622986291750973904558243496099),(988,1116998272918429749),(989,3416373),(990,3449141),(993,3547445),(994,2924855),(996,3449143),(997,1425559),(999,3547447),(1000,69521425968616984666505402),(1002,8191322753161133211794),(1004,9372085505711749931096),(1009,8670983146620136825019),(1010,1603343596931948585),(1012,139104127639708),(1014,873790697559441448),(1015,15436464230),(1019,3449161),(1020,3481929),(1021,3514697),(1022,1153061708111470767),(1023,1013430327111753926),(1031,3449173),(1033,12617996332616766644249),(1034,1425575),(1035,1564839),(1037,77378373754336014710841497),(1041,1053948976305422442),(1042,138554170064950),(1044,58337459986447837324140680),(1050,3514721),(1054,3416421),(1055,3449189),(1061,3449191),(1062,4058747618660673314886),(1065,3416427),(1067,1121518367436087319),(1068,8117540287062857957531),(1069,112162871140533),(1070,132507057873052),(1073,1008922874965074009),(1074,1062978717293699247),(1075,77078171594422096601186425),(1076,954869784503271508),(1078,12080996517),(1079,1139516821147672730),(1080,3416445),(1081,3800452668132514504777),(1083,8191327264457073377426),(1086,16913268832),(1091,1071985916615409820),(1093,139103053766828),(1094,13577312605487772540976),(1095,139101912703165),(1096,1071985916682657962),(1097,869299193969500329),(1098,139103322218668),(1099,131956429430987),(1101,1071983717927633042),(1103,8781708647608557986005),(1104,70124486727690471777525896),(1105,1085498367852232860),(1108,8892402629444485013660),(1109,11678310562),(1110,111225344864155832655814697),(1111,106663500767381),(1113,9150409311109021220904),(1118,1058466322244468931),(1121,1387144423317872681),(1123,851279295821291666),(1125,9298240007917838893258),(1127,106389051217824416216391709),(1131,9150593984536293089332),(1133,67707741978670179422249049),(1135,1117010369560379481),(1137,14631256189),(1139,554661821920421312992421814361),(1141,8634085142771884965977),(1143,65289853509026811628535944),(1150,17047175293),(1152,1157557611157856458),(1156,15973802158),(1158,12081020980),(1160,12215238710),(1162,117658147291287),(1164,12886327360),(1168,100065961246871),(1170,869295345141883030),(1172,14631157850),(1174,132506654728361),(1175,13577312604387119996969),(1176,77077507489113045598748822),(1182,881445952104505549421138804742),(1184,1958055),(1192,76171477274747670414131400),(1202,837761893560393765),(1266,7527140881267734954138),(1268,117661166936149),(1269,12101573072443377524806),(1297,1053964373293744302),(1303,9335137998014611415233),(1304,1135043457754398844),(1318,1117015867253227609),(1319,864790092622274615),(1320,864791196093849657),(1321,13423198280),(1322,1148547112294113427),(1323,972895730301067417),(1324,9298167937122211668057),(1326,14462598659850004201478),(1327,999917878961954969),(1328,2089281327771555914135819929124868),(1329,8707921651519423094949),(1330,1148554810352320734),(1331,11437274093764252966950),(1334,8120705079),(1335,1148557009912447198),(1336,3383607),(1337,11678187544),(1338,9298167940976408666268),(1340,1612350796187099174),(1341,8120705077),(1342,1071985917487964323),(1343,29319919505400516070252573),(1347,1148547110146531482),(1348,1008911881862062176),(1350,2810197),(1351,8633950027090039685266),(1352,84628386424216047893815318),(1353,15033811040),(1356,11437445230550160171049),(1358,3481957),(1359,999920078253678739),(1361,3481959),(1362,2941239),(1363,2089303614319446410256819423412228),(1364,1148557009375576286),(1365,9298240007367009075354),(1367,140203773452487),(1368,1148521271623278755),(1369,195718774595620),(1372,77077323003654061770154144),(1373,1148554810351902895),(1374,1148538315932745878),(1375,2924853),(1376,9372026983113165684938),(1377,3416405),(1379,8120705065),(1380,2793781),(1381,4169459615447751761993),(1382,2924885),(1383,1153061708312879279),(1384,3514709),(1385,1153061707843117231),(1386,1148557008704118959),(1387,1013431976647631002),(1388,1058467972921188506),(1389,1612349146651091017),(1391,16926990801121394355781640),(1392,186922882998277),(1395,77380144655278989221634208),(1396,195721459277860),(1397,138554573144173),(1399,1071984270166581417),(1400,8120967253),(1401,22079701060),(1403,19647332235249631598346276),(1404,196825936937063),(1408,58337681405931763935813792),(1409,1085496716369977517),(1411,1612358493171146790),(1414,986392784549527699),(1415,2892117),(1416,963886880973103225),(1417,495455339551440964),(1419,3383639),(1420,3449175),(1421,195720317935657),(1423,8120885333),(1424,1777785),(1425,1515641),(1426,66526359511093),(1427,8120967255),(1428,1612349146650828847),(1430,8120885321),(1431,1148550411634417830),(1432,9408979018052921680028),(1433,68010047216050380687458440),(1434,12986944727088997507152),(1435,1148550411030372527),(1436,77380144799411771832705225),(1437,22885007428),(1438,71938096854073946102120617),(1439,4169446102449846394953),(1440,139103254544505),(1441,139650460008573),(1442,1071984270166581411),(1443,1085495069048692899),(1444,70126220762173494508462216),(1445,138552692867131),(1446,563009333559468105),(1447,486439343197167689),(1448,11363577191111565156377),(1449,66525352861721),(1452,1603350194404630601),(1453,1878051628054650948),(1454,128657088217147),(1456,963886881376206969),(1458,140200283324470),(1459,1603343596932210761),(1460,119857573224594),(1461,71334150498142738969821340),(1462,138550679953462),(1463,70125667485961969869537416),(1464,96717644530285399425548319),(1466,1080995317913796799),(1467,217896187330714006963292913672),(1468,195720318197837),(1469,74961665921327916568182842),(1470,968380583385440407),(1471,65289373781066162262687892),(1472,7221151909699457096928905128017938),(1473,13577312604388260913200),(1475,855787295843999891),(1477,9408879931715770310831),(1478,1148554810351927471),(1479,71031550027285117208395922),(1480,34155733495842075348115481),(1481,139650191564854),(1482,1117015867253227641),(1483,13577312605488510672937),(1484,1153061709252640892),(1485,66526292647992),(1486,846827760376045096232773419095),(1487,16912859260),(1489,89464679908407982143356936),(1490,8670956115124821647541),(1491,9445602263834016809135),(1492,968384984049549507),(1493,4612122914324849532953),(1495,23892369573),(1496,138553095847995),(1497,28413151358217949832331332),(1499,15705260157),(1500,1612349146650828835),(1501,138553095848043),(1504,37222765414827005701645810869340414088),(1506,71938207566065784774295717),(1507,1139547060200718425),(1508,107605761540918501471330340),(1510,8120967241),(1511,106389641527148872808980553),(1512,1040432681274646678),(1513,1612349146650828841),(1515,1612350796187099206),(1516,55617229322867031479206024),(1518,9408924974309382127772),(1519,95665632256053),(1521,1148557008100139191),(1523,1612349146651091011),(1525,8120606745),(1526,574473698252265855907775398024),(1528,8120868937),(1533,17047715899),(1534,3481969),(1535,1148524020133863590),(1536,4058770141606545367113),(1537,138554371817629),(1538,1148557009375518942),(1539,631425591512845717163984273595),(1542,15705137349),(1543,1148554809949610209),(1544,1607818056078630948),(1545,119859250552922),(1546,16644423800),(1548,128657222451259),(1549,3394597273063909662761),(1550,1531277205794627657),(1551,232759024658467368811272511513),(1553,1153061708514156719),(1554,109963645902920),(1555,128657491050555),(1558,1153061708111552687),(1559,9445881512849839702074),(1560,16712024250),(1561,1062978718233223331),(1562,17047691323),(1563,131957302050973),(1564,1040435979876753577),(1565,77378373745326615895974041),(1566,139654889898068),(1568,65289410679062857581273238),(1572,12819267636),(1573,72846562326919315621159088),(1575,14228504660),(1576,104466155388989),(1577,9150593986731289845845),(1578,9445854480807251943593),(1579,77380144857966264442167465),(1580,9445881489759625101370),(1581,139654688358458),(1583,14631157887),(1584,855787295844081821),(1585,138554170310740),(1586,3121495),(1587,123156108107928),(1588,119860995530836),(1589,1148548761561784510),(1590,9298276022418388000955),(1591,128657088274516),(1592,8120623157),(1595,1058450378654703779),(1596,9445854480257496055977),(1597,1878031834496180244),(1598,1153061707440644286),(1599,1117015867118264407),(1600,1117015867117985876),(1601,140202632265839),(1602,7010587002960048496790),(1603,65289410679062857581273236),(1605,855787295844130979),(1606,60755311598650549368701076),(1607,15704998013),(1608,116560313409685),(1609,1153058407294771353),(1613,70126184012817579743191176),(1615,544988887064780853),(1617,66526158168089),(1618,65289890294415920855195784),(1620,131403384914083),(1623,2292152470062705267505270049783812),(1626,14631256191),(1627,819754099503210553),(1628,100067639099513),(1629,864790095776915513),(1630,1531277205526192205),(1631,12544200349672429494301),(1632,139652607492155),(1633,6247192628587577255094402257387526),(1634,8120606761),(1636,96718234826099056934559785),(1637,11437274093764252868646),(1639,279803768798023862292153278537),(1640,105015911309475),(1641,968378385838825625),(1642,139654889914454),(1643,58337459959423490713641096),(1644,999917329071923353),(1645,105565197238393),(1646,106389641527148872808865817),(1647,29319845709401078253256729),(1648,636378258548796863727881904303),(1650,1657386792662081613),(1651,99135164195684672134783001),(1652,8670956120623252308167),(1653,140203504656559),(1654,1144037462735388731),(1655,11363577191111296720925),(1656,1080995314088116392),(1657,1071986469458256035),(1658,9298240007367345021140),(1659,12544222869869724082196),(1660,66526963736632),(1662,29319587364915352709799961),(1663,139650057347124),(1666,1071983719337238694),(1667,139650056806452),(1668,12544200349672429494291),(1669,12617996333166656446483),(1670,1040427732599865507),(1671,16710795271),(1672,1148547112294113443),(1673,1148554257240645800),(1674,1139541563380416668),(1675,123159329726664),(1676,66498779238544706291056787),(1678,1062978718233223341),(1679,138554169999506),(1681,98966449619093),(1683,1333096279584350215),(1684,1071983718196240559),(1686,12544222867670566346781),(1687,128106796474565),(1691,9777116656828877504516),(1693,13624737989),(1695,1657386790648651824),(1697,1116998264529788969),(1701,77380144655277889710039200),(1702,72846082657525256110481568),(1703,8302003213204337139848),(1704,202317723713553),(1705,7453376426268763111570),(1706,77379554490089514531823769),(1709,990912328102273171),(1710,138555109113912),(1711,70125667436420724566597785),(1715,15033426016),(1716,15033409632),(1717,1148521271623344298),(1720,231454445838377),(1721,104466155413658),(1722,623979815249787191905165213850),(1726,72846340934460285912662152),(1728,12544222869319833788441),(1729,139653681234011),(1734,1071984270166646959),(1735,1058467972988494019),(1737,1724175665335251888982071854546948),(1738,139654889635892),(1740,9187528014428489965762),(1741,1153061708111863998),(1742,12581116359116990382112),(1743,240188780772717486579781115929),(1745,77380144848943669944123561),(1746,1441187619047669777),(1748,623979815249778180857083019420),(1750,15385021457220860551193),(1755,1116999371088609368),(1756,128654940790836),(1757,6715425557287482589209),(1758,999919528363860122),(1760,77379554359468630516039833),(1761,71938096822548198619160739),(1763,72845197051658138817970329),(1764,139650057068596),(1765,139653681676340),(1766,1148544913472209071),(1767,117660831645847),(1768,968378385771577491),(1769,106389641527147773230243913),(1771,1148541614736023739),(1772,1121527164602491046),(1773,1139516821349032106),(1775,8120623145),(1777,8265105222005637136505),(1779,1008922878186299481),(1783,12483674170),(1784,8707921659766498492578),(1787,139654621511800),(1789,17047716058),(1790,1153061705091506347),(1792,1148550412104376542),(1797,1058450378587496602),(1798,14093884489946221781047),(1800,12618036870511575359561),(1801,123157785583712),(1802,9482743478550726877376),(1803,8781695141206178521257),(1804,1148521271623278762),(1806,1153061705091571862),(1807,1148550412104114359),(1808,11363464596172608692259),(1809,7971749568271295158981466295238660),(1811,58639912743720936706351157),(1812,121510733455532),(1813,1148550411634417855),(1814,130857454854318),(1815,1148548761762881719),(1816,1013430327111508121),(1817,7932969249239876427929),(1818,968380035307593881),(1820,1080969476504428716),(1822,12618009845614873600022),(1823,8670956115124821655739),(1824,12483272795),(1825,855787295844196525),(1826,128657222492246),(1827,139101912670395),(1828,112163139592379),(1829,8744815148463807750298),(1830,1153061707843092655),(1831,14631256171),(1832,864791194214801465),(1833,1121518367436087494),(1835,41210611658986027296301700240565780628),(1836,631425591512845717163984273600),(1838,1148519072331587750),(1839,1148544910922014895),(1840,1080961229026295973),(1841,810731503931039785),(1842,855784546662473897),(1844,14362722390),(1845,105565801160856),(1847,16040583331),(1848,17047076990),(1849,873798943896707223),(1850,9445818463005819003055),(1851,9445872506202152861889),(1852,869298094726373530),(1856,954873082366861401),(1857,963886881912594521),(1860,855784546259771542),(1861,4169459615445604016169),(1862,5030517960476306921193488325591202),(1863,860287595661549730),(1864,6936804533563641110676),(1865,1148547113099706558),(1866,941365035351441603),(1868,1053963273782206618),(1871,72846303896839356083912840),(1872,77378373727311667630825632),(1874,9445746394416463519904),(1875,76775017779790702137253977),(1876,631424382291846668308163641519),(1877,117659959255191),(1881,8892402629446632571036),(1882,16912859263),(1890,138555110015096),(1892,138554170048564),(1893,999920078253432979),(1894,579420623739227657459282935914),(1895,17047716074),(1896,138555109113944),(1899,1135006073419169913),(1900,17047568509),(1902,9371810779537410564153),(1903,136354475983022),(1907,139654620758104),(1908,1053941276972236865),(1910,864790095776915544),(1912,138549740429352),(1914,8117553793464096211090),(1915,140200551866531),(1916,1135024767264325753),(1919,534854176828936405283429826696),(1920,1144050657009238142),(1922,16913350842),(1923,129758144225455),(1925,1053947878001549418),(1929,7822239241349198676025),(1933,1053942380443410538),(1934,128107333345477),(1937,7379517383580169338937),(1938,1135024768069632121),(1940,17047568570),(1941,15704998015),(1942,986391685037940893),(1943,76473450493255290950525104),(1952,9371765743541136859193),(1953,138555109081147),(1954,138555109621880),(1956,15705219258),(1960,2509049960989318357028),(1965,139654621249656),(1967,64080226505939357669204055),(1969,968384434159239314),(1970,9408924974858399916207),(1971,1153061707239121071),(1972,12483674237),(1973,139654889193531),(1975,17047716026),(1977,139654890193016),(1978,136351925117048),(1979,14295613492),(1981,1008923975953432697),(1982,16912957614),(1984,17047175342),(1985,842268249215500451),(1990,1148538315999994054),(1991,1117021362663620733),(1994,77380144799411771899830473),(1996,105563922063512),(1997,55617081735402543207702664),(1999,1144037464882528377),(2001,1053941280126476394),(2002,17047691498),(2003,102266259603611),(2004,5111781309110353264934869906522170),(2007,999919527222878402),(2008,1013430327111753878),(2009,623996741834588785449178038392),(2012,9150593983434902667353),(2013,963874786144231579),(2016,129203757678755),(2017,990912328102264981),(2019,1117015867253129337),(2021,130857723322531),(2022,129758144315567),(2027,1116998272919437369),(2028,24025817095),(2029,1148544911861473449),(2031,138555109621848),(2034,102265856712744),(2035,9298276029016867029144),(2036,1148556459485520058),(2038,1148547663123570861),(2040,8781713157803442823314),(2043,9408902456310238666908),(2044,16912474129),(2045,819738703185780789),(2046,16912957567),(2048,8892389109851255054537),(2049,9372063005311704694879),(2051,9298167936026860560442),(2053,855784545655660693),(2054,1013430877136019658),(2055,963886880973070394),(2056,11678318632),(2057,1144019870549000313),(2058,1135035761978359954),(2059,8670956121172873871555),(2061,732940295017623062850151153688),(2062,102816619462819),(2063,1058450378587398298),(2064,138554170327126),(2066,8670969634171584471212),(2068,1116997723499192440),(2069,127006143709347),(2073,117661972889721),(2079,8707921669113622519971),(2080,1071985918628880557),(2081,77379554359467530467483801),(2084,8670956115125022998715),(2087,9445872506202152861883),(2088,8486515704233505497288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2176902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b4a193c3271f65 0x474074454b8e62 0x3aac35882df0a26 0xeac0d1849d020e) (w 0x17542eb8fc30a5a 0xe240268013069e 0x1c541af8e1481d3 0xd3e354866b1b9a)) (q (w 0xeae38a835f0e99 0xc9a289c66b1b9a 0x394435d43279dda 0x15f675480408ac7) (w 0x4c2178ef504c9 0x1aa42be83e30d5a 0x199444f890901aa 0x366a132c30f05ba))) (q (q (w 0x164e1a489010462 0x8bc6cd868f0c11 0x10bc1f1826f102e 0x3a42c9c6650b26) (w 0x227c132854b125a 0x199406a86a91212 0xd3c48440e985ba 0x144c48442658cca)) (q (w 0x152e33286a90a9e 0x16861f1881704dd 0x3540748e93086a 0x168474940d585ba) (w 0x3542a285811b1e 0x2a7c13e40d585ba 0x288a074c5850746 0x3542c280e9069e)))) (q (q (q (w 0x3b1459084b481d3 0x3542c28c070b9e 0x3c1435480e90a9e 0x31aa074c0e90a9e) (w 0x2abc01d84f31dee 0x2b5c3ff808d07c2 0x38b216ec5851f62 0x53a1a7c5850746)) (q (w 0xd3c050800f155e 0xb7407485850746 0x36f2074cf4901aa 0xe8c484414f9242) (w 0x35432f82dd8b0a 0x3a63568f0501d2 0x216216ec66505b9 0x9942a28ad709d2))) (q (q (w 0x161416e84351f5e 0x24221a7c0e901aa 0x6a4216868f070e 0x10d433285270a52) (w 0x3c1c48444e99d26 0x1994274855110ba 0xd3c2c28e9305ba 0x35606a80e902f2)) (q (w 0x28a4520859f1465 0x3a64f88a111476 0x5e67348b2d14a5 0x28ec520861301d1) (w 0x2ac400640e98d6e 0x14946a981f085bb 0x189c08282f305e2 0x1aea1a7c2dd06ca))))) (q (q (q (q (w 0x16047e344e994a2 0xcfa2cfc6a90b0a 0x167c762433f801e 0x1c622d0c6ad0d52) (w 0x1d3437845a386ca 0x168406a86a90d5a 0x198c1b2871e8b4b 0x1ab42d08f050b57)) (q (w 0x1aa47e345a58b4a 0xe0e1c18d6a8b9f 0x24844a082331e0a 0x12f42778c6b0e32) (w 0xd7c35685cf0482 0x149c2b085290b4a 0x4052120c0d50b42 0x1684120800f153e))) (q (q (w 0x9063568f050d5a 0x2d922d2c7310e31 0x176613a8e2f0cc6 0x74a2d2c3590b49) (w 0x301a0e9c25502ea 0x169e354874d0b4e 0xa944f984e10d79 0x153c51589df132e)) (q (w 0x1b6c47545df8482 0x169c2ec85df09d2 0x9042a785a101aa 0x169e120854f1e0a) (w 0x12d42b0802b05e1 0xd6418a86b7097e 0x173c71485a101aa 0x257a015c5a70482)))) (q (q (q (w 0x323c4f9899716a6 0x35401587d109de 0x173c120854f0b42 0x1ab4762402b8d62) (w 0xae01586a90483 0x12722d3c6ad1df1 0xa2c17180db0a02 0x30344a082831f76)) (q (w 0x169a06dce2f06c6 0x34ec24e45a78db6 0x169c78545d98a8a 0x1ab43548ec50d62) (w 0x177e399807e8b4f 0x1ab42ef8c8f1df1 0x169e01585a10b4e 0x3b1230bc5011aa9))) (q (q (w 0x1ffc35686a90b4e 0xac2a285270ac2 0x3d0a015c5a101aa 0x305410b89c70d5a) (w 0x167e354802b0b3e 0x39620bcc21702f1 0xac33485a18d5a 0x1c7a2d3c6a90b3e)) (q (w 0x19a42d3862b86be 0x3f1a2d3c59f0056 0x1aa43e5800f1262 0x1c7a2d3c5a701aa) (w 0x11ec34f82551a26 0x196c81280630c5a 0x1aa402b802b0b3e 0xd9c0a7425581aa)))))) (q (q (q (q (q (w 0x13bc1f2806d157a 0x31ac21a80d50fa2 0x173c015859f0cb6 0xaa036c5a704aa) (w 0x354036905102f2 0x5e62a38ed6829f 0x18fc1078213039a 0x9541c38f7c84ab)) (q (w 0x1c5438f8733102e 0xac6c785f3085a 0x22c2ec85010096 0x15142938ad7029e) (w 0x3542cf806d0d5a 0xac0a78fe90d52 0x4092025c6b10d5a 0x196c70040d585ce))) (q (q (w 0x167c015806d0096 0x1b610b8c148097 0xae025802b0d52 0x53e334862b0b41) (w 0x1ab4523802b1ee9 0x18da015c6a90096 0x17a40e5404b8d5a 0xb9e3a6871684ab)) (q (w 0x11ee35486ad06ca 0xe461c683911949 0x734277c13b1dad 0x13ba280c22f044e) (w 0xbc41c683910926 0x1adc46b8cc50a02 0xfec1fe849d0152 0xf0422c806107fe)))) (q (q (q (w 0xf1c7c78ed68153 0xd3c03582eb203a 0x149408280a90762 0x1aa4356804b0b0a) (w 0x2f1401583c10e2e 0x12e1b2847b00c6 0x2a604f85030939 0x2a4175c4cd0d6d)) (q (w 0x10a417c81e700d6 0xac1e0804b0a5a 0x12e1b286a90b0a 0x39241a7cf2d0ca5) (w 0x1ac423d83650096 0x1b6c3568b9e8097 0x34005800f1046 0x11c2fa404b8096))) (q (q (w 0xe361f484110826 0xec2025c04b1e91 0x100c2eb439187ba 0xe440358261033e) (w 0x2bba0cfcfc3093a 0x10ec2ca43918bd2 0x134438b43c78882 0x153c78286a906ca)) (q (w 0x12c2a78d1f0096 0x2c2a08f0487f7 0x12e025854f07f6 0x12748058c711049) (w 0x1adc25f84cd11ae 0x1ab44a087130b0a 0xe921fdc6a90096 0x3eec52843a588ba))))) (q (q (q (q (w 0x39241fec6b919b6 0x3a640358f0505ba 0x16141fd83bd0782 0x12c01586ad0e26) (w 0xfec5868f0487f7 0x12c11986ad0e26 0x1ab42518f0487f7 0x1ac4025871307f6)) (q (w 0x1aa412086ad067e 0x3412f84128097 0x3c6a19fc3a3155e 0x2dd480581c10db6) (w 0xac281849d067e 0x149c4a08c0d112e 0x12c35486ad180e 0x100e1d18d1e87f7))) (q (q (w 0xa2c7648ffb0d79 0x13ac48a840316ea 0xfec691849d097e 0x1ab46038c0d1282) (w 0x1aa42938529153e 0x2daa1fdc04b0056 0x1ae452885bf02ce 0x314437a4403907e)) (q (w 0x18dc0e0840310ea 0x38a40ee836515d6 0x14c42a8854d0a9e 0x11fc19f41c187f6) (w 0x7740e0866e83bb 0x1264354854f180e 0x12c1fd854d092a 0xd3c33741c18056)))) (q (q (q (w 0xd8c38c874d1c92 0x126460381dd0382 0xfec2a6854f092a 0x904025802b0d52) (w 0x3c3a3404b8d52 0x7761e58e188383 0x12a120c3651c85 0xb54620404b8d62)) (q (w 0x12e0258f48867f 0x1ae21e5c3af0eb5 0x336406d43fb94a2 0x100e1fd8ec481b7) (w 0x1aa435685df01b6 0x127456b86b11a46 0x15142c084fd0a4e 0x1ab4782802b0096))) (q (q (w 0x15142c08527181a 0x3dec60a404b8096 0x12c35482171a22 0x84c68640db8b0a) (w 0x226c03281e91f96 0x67c052842f085a 0x3f9c28180a9093a 0x36c35685850d52)) (q (w 0xac02586651212 0x3fec6dd8944833f 0x11061b38e888877 0x3f0c21788970719) (w 0x26d21c6c503093a 0x1ee436f8e1307ce 0x5c40c98fc087cf 0x10bc216806b00ca))))))) (q (q (q (q (q (q (w 0x3fc20b8c1070a5a 0x17c465863f085e 0x16147f3445d80c2 0x2ffc3a6447b8d52) (w 0x11ea251c1970ffa 0x36c0cf838d0d5a 0x1aa4015804b0b0a 0xe36334889e833f)) (q (w 0x67c06d804b1efa 0xfa420840db8d5a 0x181413284b70006 0x12743a380a51a22) (w 0x10b46c785030152 0x14a429388970096 0x53c29740a98056 0x127425f86a90096))) (q (q (w 0x36c29480a91a46 0x67e10b81068153 0x1c7a054c6b10151 0x1aa433482658756) (w 0x7021d5c04b0a9e 0x706025802b1a22 0xfa223dccb91e89 0xac23f8411069a)) (q (w 0x15341d581c10006 0x125402580db0a96 0x3443b41c18152 0xeac01581c1202e) (w 0x12c06d80a9092a 0x36c05483ab0016 0x226c1fc8b448153 0x36e33282611212)))) (q (q (q (w 0x85c6888de31829 0xe3400641c18b0a 0x2e3c3e5846484c3 0x17d431f821300be) (w 0xe361e083bd0022 0x3d147e0819d1971 0x19a4304863f0426 0xd4023800d03d2)) (q (w 0x16141e0838d089e 0x1ab40e0849b092e 0x2a401583bd01b6 0x113a1c6c6a90096) (w 0x11740b885f50092 0x7041c68f7d0cd2 0x36c3568499092e 0xef402586a90b0a))) (q (q (w 0x36da06dc02b0152 0x1f2c00684b711b6 0x36c24b814f182a 0x2a41de804b0d52) (w 0x34bc2ee40db8056 0x18220b8c8170352 0x11ea0e0c01105d2 0x82411d81990346)) (q (w 0x5c40e0863f041e 0x1ae414a82ca82e3 0x1ab47a286b711ae 0x128c2fa850a8383) (w 0x23c0b881c1017e 0x125c24d88cb0a4a 0x2c10b86690d5a 0x12c354858508fe))))) (q (q (q (q (w 0x36c01580a90782 0x2a40a7800a8153 0x1ac402586a901b6 0x19a422e819e8153) (w 0x30545ef86b881b7 0x1ab406d86a9121a 0x12c054858115ae 0x1ee435c40db8d62)) (q (w 0x31241b3814f9e8a 0x1ac4334871f06be 0x36c0808a551f4e 0x160435486ad15ae) (w 0x2cf2025c04b0152 0xd941fe40a9849e 0x1aa43568ec50b0a 0x36c6ba862681b7))) (q (q (w 0x36e1b286ad014a 0x36c69188c70c4d 0x1aa4356824a81b7 0x5c47dd870c82e3) (w 0x140c06483650d52 0x161401580db093a 0x8bc145824a82e3 0xd94356817105f2)) (q (w 0x12742c285030192 0x3b14354802b01b6 0x74206dc6a90d5a 0x1a7c20785cb0326) (w 0x5c6127805f1806 0x3d220cfc4410e19 0x12c33181b901b6 0xb7c07640db8a82)))) (q (q (q (w 0x36c78240ed88ca 0x36e3568d1f0d5a 0x40ac0ce81931f51 0x40c0f380cb0f6a) (w 0x1ab4172836505ba 0x1aa402586630766 0x67414540cb9d32 0x32c782419386ce)) (q (w 0xac1de806b0d5a 0x12c33181b901b6 0xd9c0ce823a8197 0x3c141b283be833b) (w 0x1ac0658e290a42 0xac06d83bd0d5a 0x1ac42c286a91dbe 0x112c7b2821e8197))) (q (q (w 0xd94179843308ea 0x1ab401581051ab6 0x2c7a480130096 0x1ee405940db8196) (w 0x28444ee89af12ba 0x28a44ca89c7148e 0x67e1b3819e8167 0x36c00585411e91)) (q (w 0x15a065c6b10196 0x11c0e640578bc2 0x5e47d940db8332 0x4c27f869e82f3) (w 0x5c41b48107081e 0x127428182e102f2 0xd9c1b28e2b0116 0x149c294871f0456)))))) (q (q (q (q (q (w 0x1aa401580570d5a 0x32c0258b370cc6 0x12c06585aa82e3 0x7062818d5e8373) (w 0x79e26685631e89 0x5e40e080c7157a 0xf2c2e88b370d5a 0x6e43638551020e)) (q (w 0x15c33181710196 0x5e6354802b0096 0x3b60a9850301d9 0x79c01584eb03f5) (w 0x10143ad808b01da 0x6e42e881790026 0x198c59b81710aa2 0x12c35680cb0056))) (q (q (w 0x1ab468f40ed8d52 0x3d2406580a101da 0x1aa4356840281db 0x40520b8c0cb1c5e) (w 0x1ab40b886630142 0x3b41de80cb0096 0x12a076cf490056 0x1ab40768f050b4a)) (q (w 0x1aea065c6b10196 0x3c5b288db149e 0x118410b8d110016 0x1614354804b0196) (w 0x1a54113860881db 0x21747f68bdc82e3 0xac281849d014a 0x40468c41798096)))) (q (q (q (w 0x7062a38a308373 0x3240cf82eb0165 0xcc42c286a90372 0x5e40aa86ad01da) (w 0x21747fb40b38196 0x32c80080b30193 0x1ab47be804b0056 0xf9c62440b381da)) (q (w 0x5ea0cfc33b084e 0x97c0b08203039a 0x2c0c3058c15102a 0x38a4130851f10ba) (w 0x196c07680b30aa2 0xac02580570196 0x6740e040b38d52 0x196c03581e91b86))) (q (q (w 0xef4354804b0d5a 0x2fc1fd41618056 0x3b40b08101011e 0x5c4059849b0e22) (w 0xac80080c90cb6 0x1aa47a2804b0196 0x183a0b0c6ad01da 0x4c4035852503d2)) (q (w 0x3240b081550372 0x32c800865b0936 0xcc401580b3077a 0x2ce02586ad01da) (w 0x1ff438b814f1891 0x1aa4065865b0166 0x2ce02586ad01da 0x3b607686ad1ef9))))) (q (q (q (q (w 0x2cc714851f1605 0x1ac4065804b01da 0x12c3988c2c8167 0x387c592891081db) (w 0x3b432d8f770096 0x2c00688db0096 0x2cc0768c15001e 0x2ce35480cb0b0a)) (q (w 0x1274275819f0e3d 0xac35686a902f2 0x12c32d85d1166e 0x85c05985290116) (w 0x6a4749408b8196 0x6fc47386b681db 0x1ac64d8fc102fe 0x40408e8693046a))) (q (q (w 0xe1c38a871f00be 0x3b480084970192 0x363c32d85d100ae 0x12c05985290196) (w 0x406015808b0d52 0x85c35686a91e89 0xbf47a8414f8196 0x5564e489df1362)) (q (w 0x266c13c87c50b79 0x3f040b381550dbe 0x23434f806b0c22 0x8d41158c49015a) (w 0x31ac25b83f70676 0x294408084eb096a 0x1ab404583b3029e 0x1aa40158057166e)))) (q (q (q (w 0x363c025865b0ba2 0x32c10b80b30a52 0x1544064408b8d62 0x12c06590010116) (w 0x327c734408b8056 0x2a4c3e5803b157a 0x24640058d8f001a 0x22c0598c15121a)) (q (w 0x3da2064c0cb0d52 0x324398871b06b2 0x12c32d86ad173e 0x1ac4065808b0166) (w 0x12c32d80d48193 0x2174679821a81ab 0x1ab432d8e290aa2 0x2cc04580c901aa))) (q (q (w 0x2ce2045c0cb0096 0x12c04585810e5e 0x391c1a7402b8056 0x166c3ae86868097) (w 0x1fec41a885f07ea 0x184c1db8843107a 0x2774501846d16ce 0x27c451d8a411452)) (q (w 0x10dc5268b95126e 0xac2c285650096 0x12e1b282e706ca 0x27744bc8b9112b9) (w 0x245ca89f11452 0x22e52680e88013 0x2ce2ff83a50b79 0xac025866b0115)))))))) (q (q (q (q (q (q (q (w 0x307c4ae404b8b0a 0x28444ee8a03135e 0x329435b8995138e 0x29340e281c71cbe) (w 0x7ca045c5fb0a1e 0x22c11d80c98412 0x19ac2b28c3702a6 0x22a065c5fb0332)) (q (w 0x91c2968065023a 0xf8c27b83af0f26 0x66406580110bba 0xac24085650bf6) (w 0x1614187866b0096 0xb7c77f80088023 0xe240d18013019a 0xac28785650bae))) (q (q (w 0x1614264804d0cd6 0x108c61b87048013 0xebc009852d020e 0x1c442c2857d07c6) (w 0x3c1402580090022 0x1c745b340098096 0x28a45088a03179e 0x2e544f88a3b1482)) (q (w 0x16142b280090a62 0x1adc04240098056 0x293402580090023 0x176a004c02b0b0a) (w 0x385a025c4a5079a 0xac433408b8bd2 0x6043b084a48197 0x211458b87b1035e)))) (q (q (q (w 0x5b415082451076 0xe444bc40d58fca 0x28444ee80d50cd6 0x32c51d8a41132a) (w 0xac2c28a4d0aca 0x2712004c66b0012 0x26e206aca390dd2 0xac5ca40e996ba)) (q (w 0x1edc0eb80b28203 0x402987751006 0x214c5c0861b0c32 0x190c49b88b1107a) (w 0x652086131466 0x604553828b135d 0x21242548a79015a 0xf5449b88b11032))) (q (q (w 0x2ce321884d07a6 0x86428b884d0002 0x15942c28a1114fe 0x28cc321802b1406) (w 0x2141b282e51482 0x28ec514899513ba 0x161452680090196 0x1ba44da40098056)) (q (w 0x1b6c3578a46820f 0x2606580091476 0x2d2a0a7c5e70991 0x34407441558e42) (w 0x452074c02b0012 0x1ba44df896708da 0x41e0a78c25020e 0x12a08ac1991bb1))))) (q (q (q (q (w 0x2c5c3d881af0302 0xa84122883b108a 0x53c4b289670b7e 0x26d44dd89810c26) (w 0x1ba42f2866b0aca 0x13044dd404b820e 0x12c3748107937e 0x34400c85850d56)) (q (w 0x12e074802b0012 0x28f419d87211c99 0x5b415086df15ee 0x25d2074c24505fa) (w 0x19ac4c880e9022a 0x12c35589c313b2 0xac00480d10032 0x2401580d101aa))) (q (q (w 0x12e2f184c88013 0x3561b2805b0d65 0x280c4c38cc512d9 0x271c5f889b681d3) (w 0x14b419780cc822b 0x49403081291cae 0x143c6528153023a 0x13602685850056)) (q (w 0xb7c02686e91d99 0xac07481150b0a 0xd9c02d8326809b 0x2402580d5009a) (w 0x12e0158585149a 0x41402d830d0c4d 0x136009802b06ca 0x8ec10987110d39)))) (q (q (q (w 0x356331886d02fa 0xd9c05480c90d3d 0x73412a82e10802 0x66404580d501b6) (w 0x22e5a38663049e 0x2dec3748fa31475 0x2d1c1d6804d0116 0x242c2804b00ae)) (q (w 0xd9402d89508097 0x3c1401585850012 0x356a026c04b0d5e 0x11d434f87850896) (w 0x2c34179822710b6 0x3c143318365020a 0x13402b8b47075a 0x12e004804b0d5e))) (q (q (w 0x243458b1f18c5 0x1a2c2c290210056 0x243458ec50012 0x1abc20684e8809b) (w 0x2452686630e46 0x1614015804d010a 0x134782404b8096 0xc2c3b6404b8096)) (q (w 0x14fc46784910ef2 0x643128b8c809b 0xac00486630096 0x2456a8c628013) (w 0x2b547628b1f0056 0x2456a90210012 0x37f4178404b8b0a 0x3b14393835f0632)))))) (q (q (q (q (q (w 0xac02580cb010a 0x2b4a025c0090b0a 0x2402580190e5a 0x332c4bc40098056) (w 0xf341378fdb0302 0x28444d784a5067a 0x2652025cb1714e2 0xcf466480578d5e)) (q (w 0x17a44f589f080b7 0x16c4e3408b8792 0xf3404540a9842e 0x1fcc05489791fb6) (w 0x15944d7804b0fba 0x280c2c28217138e 0x4f45bf404b8056 0x166c7e1895d015a))) (q (q (w 0x11b42178b51094e 0xbf43dd8b171066 0x1fe428789f107c6 0x17a44ca87f50fe6) (w 0x29342b282b70116 0x280c2c28a111452 0xd9c10b89c70056 0x19a42ee83cd0bae)) (q (w 0x230a054c0090346 0x25e435789950e1e 0x177467083cd0152 0x159402587fd0346) (w 0x27745148a4d0cd2 0x29040048217138e 0xac06585851422 0xc0463281e08097)))) (q (q (q (w 0x27744e38a47094a 0x18441e686b71422 0x366c11a8f0704de 0x85c2b2804b0e9a) (w 0x240158585149a 0x12c1c08fde8097 0x16145268009042e 0x1afc4d0404b8056)) (q (w 0x1abc5b040a9939e 0x3565ca80848193 0x85c2c2802b0096 0x188c0f0404b8012) (w 0x16541e38caf009a 0x401c467855f0922 0x2b844df89c51392 0x36e3938c2c809b))) (q (q (w 0x32c52382171ee9 0x12e004804b01b6 0x9bc30785e519d1 0x161411a82310352) (w 0x32e01580190cd2 0x26e206dc5e70791 0x32c6cd821702aa 0xac02580190012)) (q (w 0x85c35584b081d3 0x1c8452180db0e5a 0x2e3401580191b36 0x25ec19e82970196) (w 0x85c4ef89c91362 0x32c6cd87210e5a 0x12c015801901b6 0x333c4db41158012))))) (q (q (q (q (w 0x4764e280410bca 0x21c441885110099 0x129440c8b191586 0x26ec803811d079a) (w 0x234448989c5136a 0x1c8407486df137e 0x32c5c68d9b0e5a 0x2410b804b0032)) (q (w 0xac2b285850432 0x1b0c2eb404d822a 0x32c6cd86690346 0x4ba08ac02b0032) (w 0x45402681070dbe 0x32c6cd872101d2 0x2410b804b0032 0x1ada004c5850056))) (q (q (w 0x30540158c4f0982 0x2454985851cd2 0x3441378a8e8097 0x3401d804b0032) (w 0x2400788150016 0x2a450140098056 0xd9c56a802b149a 0x12e24f80091b9a)) (q (w 0x3b2a026c3af0d8d 0x1824054cd150dfa 0x28a435f89a68197 0x37341b3802b149a) (w 0x25e2074c49f0012 0x1ba451d808b00b6 0x207441087f90ec6 0x271c6028a41094a)))) (q (q (q (w 0x37341b389af0746 0xf34137839280b7 0x293463f89c700b6 0x373411a83a30056) (w 0x3a4025849f0012 0x4c02685dc80b7 0x1d5417f8378809b 0x43c045cda50c9e)) (q (w 0xaec0b3901a820f 0x1f843d587c902ca 0x22c45618cbd020e 0x41e14b824511ee) (w 0x4442c88d3f0115 0x41c3ef885f06fa 0xe444bc8245052e 0xcec035830f07d6))) (q (q (w 0xd9c4d788b10462 0x297424f866b046a 0x23dc49b877d0ed6 0x22e2b785730432) (w 0x290404580cb0725 0x3a402d8b1f138e 0x8c438a8c05149a 0x8d41d1804d0096)) (q (w 0x127c33580091b9a 0x1adc4ee404b8056 0x127c5268ad50096 0xac640404b8056) (w 0x774120888a80b7 0x32e3318aa88117 0x402074c6b71405 0x34b40004107893e))))))) (q (q (q (q (q (q (w 0xc7c04540019586 0x213400080b28117 0x28cc520864305ca 0x34b456888548003) (w 0x1a0c121864f02b6 0xc6c42f8ce50d02 0x42b9856f14ba 0x23dc45882e50c26)) (q (w 0x28cc5208643126e 0x28a451d808b132a 0x145c10b8365020e 0x127c52682190012) (w 0x602d804b0056 0x16e14185a90515 0x127c015800101a9 0xd940f740018096))) (q (q (w 0x2cc63f89dc8167 0x2406580010056 0x3561af81ee8003 0x293402580010021) (w 0x164a000c02b093e 0x373411a80ed165e 0x2428983a31e0a 0x3b12008c001093e)) (q (w 0x440838085042e 0x6015849f0002 0x2cc4c38a7b139d 0x4601580090116) (w 0x25da025c3db0fa9 0x2f4c0a889750aee 0xd442f980e301ca 0x12d43ea80c706a6)))) (q (q (q (w 0xe8c2e483cd157a 0x190400482170142 0x3fa042c36518d6 0x2cc52880c799f2) (w 0x38e00880090116 0x250403c828d018d 0x2400880e31c5e 0x4410b81fc8023)) (q (w 0xfb46ef896c818f 0x1c643a68af11342 0x4400483650056 0x8cc3a68383018e) (w 0x408463587191282 0xd9410b80010012 0x31ac81040c78022 0xd9400880c70cc6))) (q (q (w 0x26ea008c001042e 0x31e00880011832 0x3e3425b83db09e5 0x1adc01584bf1bce) (w 0x31e0048011018e 0x3c1a071c34d00d5 0x1c7c38a82310152 0x38e07180a98cd2)) (q (w 0x38c072c6f71f95 0x4406386690e2a 0x64c03540118012 0x4413240e389e6) (w 0x4600480c70cd2 0x3fe4e78a6d1341 0x1adc07f84d71511 0x19a42e88011166e))))) (q (q (q (q (w 0x46004802b018e 0x28a45fe8aa30109 0x2844065802b1406 0x440008a330166) (w 0x1412042c0090746 0xbec42880ad0eee 0xb745eb8b13096e 0x1ac1e684f901ea)) (q (w 0x12c3ea895d0eb6 0x2cfc74589f10aea 0x24dc47b88b10c26 0x85c51d86430142) (w 0xac5018a411466 0x1efc67783a3135e 0x1ee404288110f2a 0x277450880cb1452))) (q (q (w 0x22c4ca80010166 0xac0088a030012 0x16f404985be8097 0x184c41e87bb1b5a) (w 0x30c4ae8a910f22 0x35ac14582fb015a 0x27744a082330096 0x2cc51d871f132a)) (q (w 0x23dc10b83650116 0xac5018a29126e 0x32c52080011422 0xf14025c0110012) (w 0x2bcc4f540858022 0xf7c30889f1076e 0x280c1378f07079a 0xac3348c6b046a)))) (q (q (q (w 0x30407280368117 0x1f441f28515157a 0xac33484350e2a 0x290402580850116) (w 0x28a40008a110196 0x15a049c0110012 0x280c27c895d19fa 0x271c4d7833d0056)) (q (w 0x28a40008a1113ba 0x15e049804b0022 0x28cc4d7868d00ed 0x136414c8b7680ef) (w 0x25e4023895d028a 0xccc20d803d00ee 0x12dc0568139112e 0xac50183cd00ae))) (q (q (w 0xcf4042808b0006 0x12c4ee89c7135e 0x28a40008a111482 0x24c00480cb0022) (w 0xf405487d4807b 0x284404280090126 0x2d4201ec0010022 0x39944ca82fd0622)) (q (w 0x257428a84150092 0x2af425a80ad0186 0x38c44b8c0d075e 0x25040018dd10d8e) (w 0x17441b386690cd6 0x280c51489dd007a 0x32c0008a110056 0x4402589c70012)))))) (q (q (q (q (q (w 0x1d32000c00901aa 0xe38c871f0cc6 0x2400183651ee9 0xe0088001148e) (w 0xd7c38f86691d89 0x2400880010006 0x3445378f048003 0x400c866b0012)) (q (w 0x366413740038056 0x8d4026800301da 0x6433580d11b9a 0x46004802b0002) (w 0x12dc294805f0c09 0x1b3c67a844b0c7e 0xc0768f070c1e 0x299453787150022))) (q (q (w 0x3446e6866b0462 0x2401580010032 0xe1db89f08003 0x2382008c07107e9) (w 0x12ac470403d963e 0x193a024c033005e 0x2b8434186810226 0xd1413b404b9aa2)) (q (w 0x40460a404d831e 0xa544c440578002 0x57c0d540779346 0x199448440858b9a) (w 0x24e0b181a48117 0x3232050c64b1651 0x330c24440a98122 0x9f2059cac30f76)))) (q (q (q (w 0x400480c78016 0x15e353800980ae 0x2401580d11e09 0xebc1f1405780ae) (w 0x64045805681ab 0x601580090002 0x277a004c6630819 0x1c9436d89b114da)) (q (w 0x276202bc0010e66 0x1ccc02b89ab14da 0x2c8c03c40578002 0x15c2c085d1046e) (w 0x43928f050002 0x15e00087251d8a 0x15c00085810b45 0x32c33586f880af))) (q (q (w 0x3c1400085810232 0x3d9c63e405780ae 0x46411c87188117 0x313a065c0010b02) (w 0x2c7c73440e38056 0x31a071c05701c6 0x15c07180010b02 0x38c02b8c1481c7)) (q (w 0x38e42f868680af 0xdea072c21709e1 0x1ccc39280e514da 0x1c9407282cb0002) (w 0x3b602b80010e66 0x174207ac21705d9 0x1c9479241018cd2 0x403c36f802b0002))))) (q (q (q (q (w 0x15c07680f50056 0x160408080c681eb 0x15c07680f50002 0x764295870481db) (w 0x1abc065827e81eb 0x7fc3008e76820f 0x2c08389190d8e 0x1524065871901ea)) (q (w 0x32e00085810232 0x85c1768dd701c9 0x16045cc40e58002 0xac58840f58002) (w 0x32e06580e501ea 0x42c0808b018d 0x22e02b80ed0196 0x31e10782150739))) (q (q (w 0x3dd4045806d00ad 0x22c0008725148e 0x15c1d4871480db 0x22c03680010b02) (w 0x3446078c3080af 0x402b802b0032 0x475386b68003 0xae3588f408033)) (q (w 0x390447e80011379 0x1b63538dfa80af 0x20bc1fa80710b39 0x1c64088ac30ff2) (w 0xfa4045c0130199 0xc9474880648197 0x105c0a4844d01cb 0xb540238c870832)))) (q (q (q (w 0x74440b839681db 0xa040d540f5849a 0x3d607a81d1072e 0x41e07e8533143d) (w 0x335461e8b1f1ee5 0x140c28686af0227 0x1b74523411589f2 0x12fc19486b7143a)) (q (w 0x46608a80010a1a 0x1abc08ec8e31da1 0x496000839b06b2 0x49439380010239) (w 0x12fc28680e10232 0x16a08ec11505aa 0xe5c5c38eab036e 0x9cc08e835905e6))) (q (q (w 0x37416a81150232 0x74202dc0e109f2 0x19206ec199049a 0x1f2a070c3251602) (w 0xb5402385e901ba 0x19412980f4822b 0x3d645783bb064a 0x4660b988a10019)) (q (w 0x1f2c066824d0171 0x22bc07a841707b6 0x27405180d90232 0x45402d82d5008e) (w 0xf6c25980068173 0x5cc0cb80cb0182 0x11c12685cd03a2 0x16c076811505aa))))))))) (q (q (q (q (q (q (q (q (w 0x122a003c0b90f96 0x404440b9820e 0x32e35b8f728113 0x314c2b387651c79) (w 0x21f435b8a1d1422 0x293435780e9149a 0x11c652813d029a 0x22402d80ad05aa)) (q (w 0x1ac408a80070be2 0x3a66348a04819b 0x17c4089835d059d 0x1c06686b10d5e) (w 0x3b60b98cd6819b 0x28c07083bb115e 0x16c16a8047190e 0xdc0b9882881eb))) (q (q (w 0x5243e580e50776 0xb5402380f501b2 0xda07ac0cd0182 0x36407040ed81da) (w 0x39206cc2d50146 0xb5406c8c870292 0xf6c2098e9500b6 0xb5402380f501da)) (q (w 0x36606680c100b6 0xb540518149190d 0x37ec1ac8f048147 0x1c2f881150112) (w 0x10ac5d4400781b2 0x5cc03280370776 0x93411a81c90592 0x28c16a80470f96)))) (q (q (q (w 0x1c06680c100b6 0x162a003c6af01b2 0x12e401bc5870002 0x5cc414800c80b7) (w 0x1c599805a8183 0xdc0608f63008e 0xb54077809d1666 0x367202dc007008e)) (q (w 0x284462980b90ace 0x1adc5268a03143a 0x21da05cca4d10fa 0x326a066c4bb07b6) (w 0x14044852714ea 0x182c78240d98002 0x8bc03282ef08a2 0x5d413888171282))) (q (q (w 0x93464d8bed03a2 0x3645b4800f124a 0x33401d83dd075e 0x29c357805b0182) (w 0x3bc04e8b330146 0x1c19f804705aa 0x2e62f880b881c3 0xf741d780d901c2)) (q (w 0x2440518b330076 0x334357813d014e 0x27402d833f0182 0x1c02382d501de) (w 0x11340e9806481b3 0x16664d841700b2 0x3c5b740b98172 0x3bc05385e901ba))))) (q (q (q (q (w 0x364003804705aa 0x14044805881c3 0x36407080b90002 0x1abc02d80c1019a) (w 0x244053809d027a 0x3bc59980a3067e 0x1600382d5008e 0xb54023808503a1)) (q (w 0x1adc36e8a1c800f 0x143425f8001043a 0x32c00284f90a06 0x1abc002850d097e) (w 0x37440a8e9e800b 0x5f202cc04705aa 0x16e0e881cf04a6 0x2812042c5e703f1))) (q (q (w 0x3f450f8a2b0a66 0x2e630f87368147 0x30665a8cc11395 0xd0a065c63901ad) (w 0xedc4f940cd88ee 0x288437289bc81af 0x2d0c0688dfa81b3 0x171c44640dd8db2)) (q (w 0x1fdc5fe8ba307e6 0x167441888330f56 0x914236803f028a 0x26cc00089a4807f) (w 0x249c000893e81c3 0x3b6203861481cb 0x3d63a1850718a9 0x3f61ef85e50081)))) (q (q (q (w 0x722083c0d70911 0x12e2037c86d00de 0x44e006803b0f96 0x17e02f81e51a29) (w 0x2e7a08ac4250a39 0x53446d41198dba 0xacc53980f10972 0x2c01d80350f96)) (q (w 0xa3425f800d001e 0x134c5998a7281e3 0xd43e58e6911b6 0x12fc007800d0016) (w 0x1f2c07887ed0972 0x34007800b0076 0x29c7af40f1897e 0x29cc25c80ef1cd2))) (q (q (w 0x246415282b1121a 0xd43e5828d01e2 0x34007800b0076 0x29e60a86b9097e) (w 0x44a078c47311dd 0x44e00784bf0016 0x294a08ec5eb1af9 0xec25f84c316de)) (q (w 0x21a40898e69006a 0x496006800f0016 0x4a641e87bb1791 0x5b40c481af0f52) (w 0x91409285e50fde 0x2464488890d2022 0xb6416382d305b6 0x5c2638a73051a)))))) (q (q (q (q (q (w 0x2a4c2618a53023a 0x21a40898e690982 0xd401d84bf014e 0x5e006800b001e) (w 0x29cc00b86ab0815 0x21a40898e69098e 0x34007800b006a 0x29c35480a7097e)) (q (w 0x5e3568eb48017 0x3e0400b803918bd 0x1a9c08c40179ce2 0x5e00b80011252) (w 0x1ada01ac16d035d 0x2e00b8c150016 0xe612c85ef1895 0x167201dc53319bd))) (q (q (w 0x5a053c14509c6 0x307200bc72d185a 0x44e2998cdd161e 0x4664fc8cf71411) (w 0xb3408ec7430dad 0x4be16a8ae6824b 0xbc018827b1199 0x53e0238bc08273)) (q (w 0x1bac4f0800113a5 0x223c1cd41538dca 0x198400541558e7a 0x48c5468b9c82b7) (w 0x13ec36b4123942a 0x142419f415f85b2 0x24b40054161829a 0x1ae035800a82cb)))) (q (q (q (w 0x410a0b8c6451481 0x5ce032855d04a6 0x41a0bac1bd0741 0x199c0054179901e) (w 0x280c26e89f082f7 0x3ee20bfce8112ba 0xd7c005418f90c6 0x6660f682f68327)) (q (w 0x6766c78a9f00d5 0x2a053c46d014d 0x2b0c1e7419f86ca 0xdb417841a3907a) (w 0x6a61b08e0a834b 0x10c20d5cc230015 0x6de304860f0896 0x6e6324845b0d01))) (q (q (w 0x2a0dec2a118f5 0x1ff400541bf8cba 0x71639e87048383 0x5340e3c5090b71) (w 0x1c5c116800a839b 0x94475041d386ba 0x7661958d4a83af 0x75e0a681d70015)) (q (w 0x25c20eec6d912f9 0x75c4a141e18dba 0x7660ec889483cf 0x25f20f4c00103b9) (w 0x7be1ae83551fca 0x7ce4b383191de1 0x1c5c4be41f98dca 0x7bc1068cf103f2))))) (q (q (q (q (w 0x79c0f7839f0736 0x9720f3c943029a 0x80c17841f98d46 0x7720fcc39703f2) (w 0x79c39e897b0e66 0x32ec1468cb70556 0x2fc14241dd92c6 0x21bc0fc8b69017f)) (q (w 0x7ee01b8be283cf 0x33b44b3831903cd 0x7bc36e897b03f6 0x1bac4b341e792e2) (w 0x7bc66981e683f7 0xaac4a181e903cf 0xa3465b8cbb12c6 0x101c71341fd83ba))) (q (q (w 0x80e3f481ff98ee 0x44be86e112e9 0x40c0828203041f 0x7f44bd831910de) (w 0x79c0008ced12ce 0x32ec65b828d03de 0x7744b182ab1286 0x32ec67681f283cf)) (q (w 0x7be0ee800112fa 0x18cc42e813b12f5 0x4ec0ff820e8277 0x79c0f78e790206) (w 0x258c676896706aa 0x7740008cb71976 0x33b44b38355017e 0x32ec65b828d0002)))) (q (q (q (w 0x7744b182ab1286 0x334c593896e817f 0xa344b182ab1286 0x25cc65b8cbb06aa) (w 0x2fc4b881fb03ba 0x4ee0d08068817f 0x47278c271385 0x23e047806a8343)) (q (w 0x3ca2004c0090015 0x94479741a18342 0x79e2ac888e83bb 0x8c469480d50691) (w 0x7be2998c1c81ab 0x2a0f9cb0f014d 0x29c4f941fb8cd2 0x290c4ef895f1456))) (q (q (w 0xc8c0468108814f 0x38741198d6b05f2 0x2361b187170cde 0x4265db8bbb1479) (w 0x47d241fd8d4e 0x179436b41fd83fa 0x8ac73041ff8a1a 0x1c5a101c3a10736)) (q (w 0x83e0cf872b03f6 0x28ac4ef814512bd 0x274c5d58952842f 0x28ac2b38a128437) (w 0x1ccc0e0421d943e 0x40601b8100843f 0xfa113c53308c5 0x4c055403f855a))))))) (q (q (q (q (q (q (w 0x2ae082806a8027 0x1aa04ec09d00d5 0x26c035409f813e 0x1ae062806a8137) (w 0x78a062c0011d4d 0x407641058002 0x236000808c81db 0x62a0f1c4c51649)) (q (w 0x11b4521418b9fb2 0x32c24542319456 0x8d627a8a5e8197 0x271a11dc7250381) (w 0x1ab44dc86a715e2 0x91e04a826a8483 0x26e2120c2411391 0x9044df424b95e2))) (q (q (w 0xb0c27c814e8483 0x9460b18608829f 0x238a02bc0570481 0x272462d82418002) (w 0x8e400542558d4e 0x18cc0a5839d04bf 0x11e42f780390d4a 0x238c4e4403984b2)) (q (w 0x1a40cb88aa84c3 0x9c635389c684cb 0x90c5ad885f1705 0x90e26a83b70c42) (w 0xa54139c6af1301 0x9fe3568ffc84fb 0x1a9c4e3827d0d71 0x38c44a4427d9336)))) (q (q (q (w 0xa945cd8ca31376 0x32d413f89b904e6 0x26d413e823b1396 0xaf44b3427184e2) (w 0x1fa40a58cc51bde 0x271c39e86af1302 0x11f2139c2710d4e 0x32d45cd89bb0afe)) (q (w 0x9f462c89ca84fb 0x271c139899b052a 0x1ab435389811372 0x9c439e814b0d5e) (w 0x18c43f4862f112a 0x30ba138c5fd0c52 0x3f346f742738e7a 0x1524382888f085a))) (q (q (w 0x1cf413989cb196a 0x29ec4c0427184e2 0x271c13889b50d5e 0x9047b742718d4e) (w 0x9c40d042419392 0xafc1cf42418482 0x2b42574271829a 0x476160811c84e7)) (q (w 0x4ba02bc24100ad 0xe2097c14d0e8a 0x64c38b40398e02 0x22213ec7310cb6) (w 0x163c05e42818bd2 0x42205ec6490cf2 0x2a14bcecf0002 0x30c5e842ad86b6))))) (q (q (q (q (w 0xaee23c8da2856f 0x3ba15ec74504b2 0x5b456f409f813e 0x83e10781fc81df) (w 0x1c5a160cc0f03f9 0x238c01142c7833e 0x83e10780010582 0x1e02160c65b03f9)) (q (w 0x4cc13242c98c96 0x262c0008cfe84cb 0x1aa406842cb8dba 0x974678840c859b) (w 0x534138839b041a 0x2a106c35d057e 0xb3e061825d924a 0x2a169c5e91691))) (q (q (w 0x27404742db8c4e 0x2766c68908811f 0xb7617883610015 0x14f4166c2cd1bf5) (w 0x19ca170c6a705bf 0xb3412a42e79952 0x492166c6a71ed6 0x1b6450f41258a0e)) (q (w 0x18240ef8eb285d3 0x4ac03241df8cba 0x15b411342118422 0xbae3588998844f) (w 0x135c50386b12025 0xbb67738a49145a 0xd5c7e6842d2091 0x30c12e897c85df)))) (q (q (q (w 0x1ac44cc8f010552 0x139429a8a0712c2 0x28b435b86b915e2 0x165212ec2ed1492) (w 0x281a17fc4670ad2 0x44724301963e 0xc36616800a8617 0x30cc076430f8e66)) (q (w 0xc46129806481db 0x292414684930055 0x3314175402b859a 0x1ae2175c2cd1492) (w 0x292447e800b0056 0xae175897d059a 0xbae081831705b5 0x194177800d0209))) (q (q (w 0x972006c42d1c92 0xc5408242ef859a 0xbae1758dfa820b 0x2ac17b82091555) (w 0xbde1ab8e708413 0x3c0f5835705e1 0x23f4175885d0412 0x31b43778dfb1db2)) (q (w 0xb3437788fd0056 0x392400c87e28413 0xc5c17b8c76862f 0xac10482cd1492) (w 0x23f476c82ef1bf6 0x414336402b8dde 0xac0068c3301da 0x3b646fd82ef05d6)))))) (q (q (q (q (q (w 0x281a006c6ef11fa 0x392015ca2d09ae 0x242a076c6dd0db2 0x24da082c6af198a) (w 0x41608282098d4e 0x247a072c6dd01c9 0xbbe26b82eb8d62 0x24da17bc92b0d6e)) (q (w 0x20f407143178d6e 0x1d40b6861d15d2 0x1a9c49d407380e6 0x24da071c0ed00eb) (w 0x24da076c0e3158e 0x240a18dc0e30d72 0xa74159890f041a 0x24dc0d687330636))) (q (q (w 0x245c17b867701c6 0x38c49b893f01da 0x3b4039890a81db 0x24aa039c1051276) (w 0x240c39882ef03ae 0xacc485890f122e 0xa34154829d055e 0x24cc49f86b90d6e)) (q (w 0x1ce071893700e6 0x38cc48986af17f5 0x242c14680730e0e 0x245c14e890f0552) (w 0xc6c1598903055e 0xc5a039c0e3126e 0x131417540ed81c6 0x1cc49180ed020b)))) (q (q (q (w 0x24dc18d82a91216 0x6547cd407381c6 0xef403288af04a6 0x94c7cd40e38782) (w 0x106c2f483e881db 0x3b4032847301e2 0x38e07188af032a 0x1b7c4898493001d)) (q (w 0x1cc48386ad1276 0xa54052890f01c6 0x5340b0890b01e6 0x247c48d8005008e) (w 0x134c26284cf1206 0xa340398907093e 0xbac48540a5897e 0x353a071c2ab09be))) (q (q (w 0x241c0718903008e 0x38e052892300e6 0xa7c48580051205 0x241c071890f052a) (w 0x1ac448540e380e6 0x247c167890f052a 0x246c27384db1206 0x241c052892301c6)) (q (w 0x41449140a580e6 0x240c487890b04ca 0x245c158829b054a 0xa340398907014a) (w 0x38e17b80a58d6e 0x295c02383db013d 0x246c48f80c30266 0x132c27084d71246))))) (q (q (q (q (w 0x240c48786b7097e 0x38c48582ab052a 0x24ac1468073120e 0xb546e34073814a) (w 0xe601c82bc813f 0x1ae204fc259013d 0x39403a407380e6 0x82203ac073126e)) (q (w 0x1ce03a8ff900e6 0x1cc00d8d370089 0x1d606d800a808b 0x315a052c6a71439) (w 0x154c51740db8bde 0x38c37580a481c7 0x1a9c4478319138e 0x15540ef800a81c7))) (q (q (w 0x1cec31480e30e0a 0x38e353827d1bee 0x352072c8e31761 0x237206ac36b0472) (w 0x2acc68740ed8d62 0x236446280f182da 0x23ea082c5eb0bda 0x231458d861d0d4e)) (q (w 0x122082c10511e6 0x23ea024c49f0986 0x65635381338db2 0x77e00081d791fe) (w 0x4104c6d911fd 0x9f615288c8841b 0x127c01e86ad11b9 0x77c47b820d11f6)))) (q (q (q (w 0x83636e88fa83bf 0x127c01e88dd0d5a 0x23a215ec1df11ca 0x15e42b382cd041e) (w 0xbac0d984ae85d7 0xbc01982bd11ee 0x6ce0ef88e50062 0x77e44381ed040d)) (q (w 0x4390820d11c9 0x29ec47b420783ae 0x1ae447b420d840e 0x2382177c207057b) (w 0x233446281b3059e 0xaac14a82a91182 0x23dc10688d505de 0x994466420d840e))) (q (q (w 0xabc14d88c1118a 0x235447b828d0562 0x23240d988e10d72 0xb3e10388f7041a) (w 0x1cf4399820911f5 0x2bc40764209859e 0x81c47b820911d2 0x2a076c20d1192)) (q (w 0xac446a42099cca 0x82610482b50d72 0x23041048beb1191 0x231415986b88413) (w 0x9f2104c8c10412 0xab440b88d500d2 0x238435c828d19a6 0x2372034c2090366)))))))) (q (q (q (q (q (q (w 0x1446c86b117e2 0x232446a88c51182 0xa5414d829d053e 0x23dc03488cd0d72) (w 0x4e2104c18500d3 0x23ca09cc28d058a 0x23ec36b8b590bda 0xedc1f886a7097e)) (q (w 0x1aa463c88dd11b2 0x238401680330272 0x20f403480ed0366 0x1f3c42787fb1092) (w 0x230209ccfd910a2 0x6c415388d502be 0x4e446281051a4e 0x214441e87b10412))) (q (q (w 0xc40168fd91092 0x1a407681b311c2 0x1c5c783800a80d3 0x436e88e481db) (w 0x2140d888c4820b 0x4e62f38340810b 0x4e4462829101dd 0x13ec35588cd1192)) (q (w 0xc4016802f08d2 0x3be03488ed040e 0x349c3d4883d01e1 0x230435588c9054e) (w 0x23b407e88d901de 0x7f2077c8c500d2 0x23b407780f180ea 0x2c5c02440ef80d2)))) (q (q (q (w 0xcc1db83f10fe6 0x238446e84c3005a 0xc2c47f404981de 0x126354804881fb) (w 0x23b4018802d0109 0x2160c287a700d2 0x3f209cc20f03ad 0xcc2568e3d0ae2)) (q (w 0x130468740fd805e 0x9ec3e6878701fa 0x23a435588c9051e 0xbc04288cd0272) (w 0xc607788e10062 0x360446082d903fd 0x239446486a911ba 0xb8400086ab0e5a))) (q (q (w 0x23b402488d911d2 0xc446a880b00d2 0x25c26380d2810b 0x47446e88c10b5a) (w 0x1aa41c288c51192 0x21407a81250a0e 0xbc3c7803111aa 0x179407788e1005a)) (q (w 0x1a4476804911b2 0x239417584ae805b 0xcc0ca88ff0002 0x2c5c07788e1005e) (w 0xf7c020402d805a 0xb415e402f8bd2 0x230409d88c88063 0xa7415982a9119a))))) (q (q (q (q (w 0x23dc03488ed0062 0xb447b803d005a 0xbc01e403191ba 0x1a44768bf111b2) (w 0x231446e802d11ee 0x1ab4099402d8062 0x1ab40164031805a 0xc408288fe805b)) (q (w 0x782016c02d11f6 0x1abc4bd81e9000a 0x1b744d24005800a 0xa7435789b10002) (w 0x1abc4d88b93000a 0x272a002c005053a 0x39413040318dd6 0xf637280568067))) (q (q (w 0x96a002c0050d71 0x2982020c6a11cea 0x1cc3b6404980e6 0x216039875480d3) (w 0x14a069c0730ee1 0x1cc3ab405380e6 0xb4039806681cb 0x1cc016877880cf)) (q (w 0xb4039877c81df 0xb40398a5c81eb 0x416016874e81fb 0x32ba08ec02d0ea5) (w 0x1cc0144125805a 0x1cc7114029805a 0x1cc01680248267 0x1cc016893c804b)))) (q (q (q (w 0x4ee03985428273 0x566039802d02b1 0x57e01680730c9d 0x5aa0cac0730f59) (w 0x1cc0c5416b80e6 0xb403987668317 0x12e016804a8363 0x2ce039802d0165)) (q (w 0x6ce01680731b25 0x75e039802d0cad 0x68e01680730345 0xb2205cc0730171) (w 0x2f20f0c02d00e6 0x1a2016c073005a 0x10744d74073820a 0x287205eccb712f2))) (q (q (w 0x284480185670002 0x2ac29641e99452 0x5c60b88a3a83ff 0x28ec4c882951355) (w 0x5c60fe8170840f 0x2a104c14102bd 0x223c0e2420d86ce 0x3d43d18190838b)) (q (w 0x98621c8e1084b7 0x9f612a8abb0015 0x285a148c3af1581 0x1b64166820f0436) (w 0x25c111421b819e 0x37ec39681c0854f 0xa4c4d286a703fa 0x1a9c50f821b054e)))))) (q (q (q (q (q (w 0x287c24180dc854f 0xe6c63382f2855b 0xb5c156872d06b2 0xab410780dc855b) (w 0xa9c17d830304aa 0x120c3538a1f0436 0xba416640cf819e 0xa9e107821b8d4e)) (q (w 0x61406784d9142e 0x29635a80a4819f 0x112408c814f1349 0x203c57485bd02b2) (w 0x61402e8875107e 0xb344f3872d13a6 0x120c30e86d9169a 0xa9c50b80cf12a6))) (q (q (w 0x86a08cc0a5143e 0x46608c8a1b0e52 0x286a10dc0a505d1 0x21d42c486df04fa) (w 0xedc26a8489101e 0x254c08c8c9313ce 0x285c10d82cd019e 0x29450f8309054e)) (q (w 0xb3400b81fc814b 0x29605289d30436 0x29605286ab1315 0x27e2067c6a7143d) (w 0x287a052c0a50d52 0x294051820f01ba 0x952052c6a70d52 0x1b439486df0356)))) (q (q (q (w 0x61206ec6a7143e 0x187405289711ae2 0x612052c0dd1436 0x286c30e887500ba) (w 0x28c05289d301ba 0x1aa4036820f0dde 0x33c0fe806d002e 0x2934356869080bb)) (q (w 0x1b635a8001142a 0x2960e7820b03a1 0x293435686dd1425 0x1b60368a090d6a) (w 0x2f1a067cd6914b1 0x1b426580cf0d6a 0x25404c807280db 0x114c223852680e7))) (q (q (w 0xfc35480a2819f 0x138c5218001146a 0xfe1078a2b13e6 0x3a3a06ec1791061) (w 0xf341378e9304a2 0xfbc51e86110c82 0x1fe45b3892f115a 0x35c4088a9d17fa)) (q (w 0x284c2b28469020e 0x6b406e8dd30b2a 0x28c521823100ba 0x28ac50284d50002) (w 0x25ea06ec9f3041e 0x37635480dd01e2 0x187c5fe88ad00e1 0x35c5a782431022))))) (w 0x1c64f984d5020e 0x1aa450280a30462 0x83c5158a430002 0x11993e6)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089179),(1,1117002666804420677),(2,7416460412427028340857),(3,4706088541220902511881684694409369),(4,140754603090103),(5,174),(6,139650929770621),(7,1597614),(8,446466584074770294668823205355655421820961),(9,954870335467126933),(11,140204444573889),(12,1004423127654973561),(17,140204444532860),(18,37480500743609352773345321),(19,1062978720179380399),(20,3136257270044453732370),(21,9371954912317672464473),(22,3925084981016487416303245568436463498340696068),(23,127008023060649),(24,139650460008539),(25,16913219770),(26,10920724722355467001894),(27,15034212566),(28,77380587593328782959190185),(29,29319808815912930834153497),(30,1523839),(31,42374254149430997269455001409957470233),(32,5192893617573557248950512939008168),(33,145140366901257),(34,2804229382568962916361),(36,255039224581488759049782706180),(37,500952138589626941808211514906956165005340),(38,11437445232199427612719),(41,1842014031989407748),(42,1139541013624791229),(43,1523770),(44,72846340961473636802568345),(45,574462515688425413388788842632),(46,16711893082),(47,1139541563380555949),(50,13691617436),(51,222656339492894),(52,1747438439814627332),(53,968380584794800279),(54,123159664599129),(55,594269254085536595229594140808),(56,41874738656188866286453729261452394561),(57,210472778704296257388619669508),(58,136904970133673),(59,7896026217644036898873),(60,1148520721666203814),(61,954862087989067925),(62,9298122900026426335321),(63,1153061707239137467),(64,10256777031044749778965),(66,1769956437951479812),(67,1878015339741216787),(68,136355080093915),(69,117660831891607),(70,633902378470248627224138178743),(71,7158151941202637955222),(73,819750801170038951),(77,873787398689071253),(78,130857454854327),(79,8892235973167320187033),(80,1612350795918270511),(81,1135030266031145053),(82,8560118007651766681736),(83,7140032174809002039936242764709980),(84,60755311598650549368700949),(85,986394983572717723),(87,103915929796773),(88,12618144951954359705625),(89,1032469801304868081667202785301),(92,1747458785141817348),(93,10256632915856673923090),(94,1116992775226982457),(95,810740300024061992),(96,17047437498),(98,8228234261749543411801),(99,9445800424966601416864),(100,1139528367697559673),(101,227807566732740204126902845448),(102,5192893616968946841758949233229992),(103,122060489203909),(104,136903896236219),(105,1783467236833591300),(106,5152313940969350606445678352089271),(107,1135017065582338117),(108,139652607983706),(109,77380144857966262361792681),(110,5172638445975463538372620300812353),(112,100064014581814),(113,1139543212648046712),(114,1805985234970443780),(115,139653681774656),(116,138553096568916),(118,1153061708313231595),(119,213860246470686),(120,16711999657),(122,217708537167902),(126,215509513912350),(127,954868686333616212),(128,9408897946663968497839),(130,1751936541212688388),(131,102767992727044730833797205),(132,16913350874),(135,841895944026637555944877654045),(136,11806208975238511067165),(137,34155733495851972295204889),(138,57495804275338518034201900028971728922),(140,631425591549739184413970645057),(141,129660688624812113319378964),(142,1769950939722170372),(143,1144053402029727841),(144,139654889652278),(145,42207329826767848812338004704327565365),(146,279803768318201326599764410372),(147,72846340749794557503545480),(148,15384985424573604732964),(151,8892344059559786389657),(153,973113960970617084836604772356),(154,9298226471827102138524),(156,13134568215973757943826),(157,307038147393944822736010575876),(159,136901748514985),(163,3925084978690034160298186035210090068287086596),(167,67707778903700019390783641),(168,72544367765485662663680136),(169,12885426235),(170,76472860044298904206246048),(172,382843905034723349),(173,16175194343),(174,1878024136908111907),(175,279798025736176287515788148740),(176,8301940162808614428822),(178,16175128745),(181,528167416438781947352555924246856848310276),(184,1080992561953177711),(185,42539778817445652676091773640798077081),(186,633895727164397243246023319712),(187,1058472918777290915),(189,16040943847),(190,98967590576290),(191,1117009269243445337),(195,14093884489945752018975),(197,487303126865505672410533518177031822655492),(199,1117015867118518361),(200,10846928735012546469922),(201,17114341567),(202,51510160957727098944520668512461955076),(204,1058449279075770522),(206,8670969634721742938274),(207,17114325179),(208,1917114),(209,126034501605924562660663324),(210,76773873942032803559751850),(211,1085498367583641769),(212,1058448729051619482),(216,500914421684367120500955015204799036751876),(217,25692219515670119061798916),(219,1071985918561763498),(220,13578415989046484197455),(221,126456052408487),(222,1878036782298505236),(223,16175194347),(224,140754603040951),(225,1053939631262097570),(226,9335115474518916300993),(227,77379554481075717200412825),(230,77379554481075717200683161),(233,1153061705292898481),(235,38085258972482823352860702),(236,633901773564549400996802396320),(238,76473450493255290950525103),(239,76171108344352201986302108),(240,1765473183786131486),(241,544983389372342325),(243,1139534415615500477),(244,1117015867252473951),(247,1531277205727518793),(249,103065095523207541791662105),(250,77380587516749996168175785),(251,11806208971939237896224),(252,594269556538388465365521072288),(253,17114718443),(254,2040042),(255,8117553791814291906722),(256,869297544769233062),(257,633897842784581568847011946656),(258,102266125508775),(259,9150639002940380889145),(260,2292152469157117802024758612819972),(262,17114325175),(263,17114800353),(264,112162870960277),(267,9298167925029462835233),(270,9298167939327274745951),(271,1148547112696815799),(272,11806208974138999431207),(273,27808540860932401333182484),(274,1396176911138742319),(275,106389051204313617334280223),(280,9298240000213807407177),(282,1013431976378949785),(285,1148557008972816567),(288,15101018170),(289,34155733486841473700208685),(291,11363577186163292930067),(293,954865383704895546),(298,16711630906),(301,23576045938032805247467550),(302,139654621560958),(303,1958079),(304,255044968012298241845435637792),(305,195720653479981),(306,7932928714644005396633),(311,1148547113099509926),(312,77379554359468630448930969),(313,1540314091997552710),(319,14295711871),(320,1117020815391006889),(328,76775645045663053290987715),(331,2064618),(347,8523364137141049565337),(349,77380144848953015792959657),(352,140204444623087),(355,140754603065531),(357,12080619572),(358,17047691390),(360,1062978718233215141),(361,69822882502625414641688712),(365,12617998490),(366,103366643867818),(367,17047716089),(371,9372026984762097041571),(372,138553095872602),(374,1144050659827908734),(383,106389641527147773230252111),(384,1144030862041358423),(390,140754603040961),(391,140203504967873),(392,918840438735315100),(409,14228742341),(410,76171182144862937354559690),(412,11437274093764252966934),(420,1058472919582498986),(481,77380144655277889911382176),(491,14462634706242028232770),(492,12027736546106405347394),(515,129758144454851),(541,819754098429468729),(542,14093884491595019575358),(545,126941195970631135958483012),(559,1139543211641413805),(567,12396644407632502292552),(568,1612358492499927119),(585,842274297670394025),(642,11363487116369903132708),(667,12544195846072802320452),(668,140754602934471),(688,126457461932231),(728,1071985918763294925),(737,983045),(763,1085497268340482223),(769,71637525768281353465749659),(779,77379554490089514330497177),(793,139104396091548),(806,8302034752696185479340),(810,14093884486097931083823),(822,123709890977964),(886,14757962780697525174330),(940,1071986469458370723),(943,1396207697866981431),(945,3547457),(949,3252489),(953,11363577185613537116185),(957,3023201),(962,15906611389),(963,3514711),(964,3186967),(966,3252503),(971,1139539911093215405),(972,9372008968162014388406),(973,3186971),(974,3383643),(976,3416411),(985,3186987),(988,1116998272918429749),(989,3416373),(990,3449141),(993,3547445),(996,3449143),(997,1425559),(999,3547447),(1004,9372085505711749931096),(1012,139104127639708),(1020,3481929),(1031,3449173),(1033,12617996332616766644249),(1035,1564839),(1037,77378373754336014710841497),(1050,3514721),(1054,3416421),(1055,3449189),(1061,3449191),(1062,4058747618660673314886),(1067,1121518367436087319),(1069,112162871140533),(1070,132507057873052),(1074,1062978717293699247),(1079,1139516821147672730),(1081,3800452668132514504777),(1094,13577312605487772540976),(1095,139101912703165),(1096,1071985916682657962),(1097,869299193969500329),(1098,139103322218668),(1099,131956429430987),(1103,8781708647608557986005),(1105,1085498367852232860),(1108,8892402629444485013660),(1113,9150409311109021220904),(1118,1058466322244468931),(1135,1117010369560379481),(1137,14631256189),(1162,117658147291287),(1168,100065961246871),(1184,1958055),(1266,7527140881267734954138),(1268,117661166936149),(1318,1117015867253227609),(1329,8707921651519423094949),(1331,11437274093764252966950),(1334,8120705079),(1342,1071985917487964323),(1343,29319919505400516070252573),(1347,1148547110146531482),(1356,11437445230550160171049),(1358,3481957),(1362,2941239),(1372,77077323003654061770154144),(1375,2924853),(1376,9372026983113165684938),(1377,3416405),(1379,8120705065),(1380,2793781),(1381,4169459615447751761993),(1382,2924885),(1383,1153061708312879279),(1384,3514709),(1386,1148557008704118959),(1388,1058467972921188506),(1389,1612349146651091017),(1400,8120967253),(1404,196825936937063),(1408,58337681405931763935813792),(1411,1612358493171146790),(1419,3383639),(1420,3449175),(1423,8120885333),(1430,8120885321),(1432,9408979018052921680028),(1433,68010047216050380687458440),(1434,12986944727088997507152),(1437,22885007428),(1439,4169446102449846394953),(1440,139103254544505),(1447,486439343197167689),(1449,66525352861721),(1459,1603343596932210761),(1462,138550679953462),(1464,96717644530285399425548319),(1468,195720318197837),(1470,968380583385440407),(1477,9408879931715770310831),(1483,13577312605488510672937),(1490,8670956115124821647541),(1491,9445602263834016809135),(1495,23892369573),(1497,28413151358217949832331332),(1499,15705260157),(1500,1612349146650828835),(1510,8120967241),(1512,1040432681274646678),(1516,55617229322867031479206024),(1519,95665632256053),(1523,1612349146651091011),(1525,8120606745),(1528,8120868937),(1534,3481969),(1536,4058770141606545367113),(1544,1607818056078630948),(1545,119859250552922),(1549,3394597273063909662761),(1550,1531277205794627657),(1562,17047691323),(1564,1040435979876753577),(1565,77378373745326615895974041),(1566,139654889898068),(1584,855787295844081821),(1587,123156108107928),(1591,128657088274516),(1595,1058450378654703779),(1601,140202632265839),(1602,7010587002960048496790),(1603,65289410679062857581273236),(1605,855787295844130979),(1608,116560313409685),(1618,65289890294415920855195784),(1620,131403384914083),(1629,864790095776915513),(1631,12544200349672429494301),(1640,105015911309475),(1650,1657386792662081613),(1651,99135164195684672134783001),(1653,140203504656559),(1654,1144037462735388731),(1655,11363577191111296720925),(1666,1071983719337238694),(1667,139650056806452),(1668,12544200349672429494291),(1669,12617996333166656446483),(1675,123159329726664),(1678,1062978718233223341),(1681,98966449619093),(1684,1071983718196240559),(1697,1116998264529788969),(1702,72846082657525256110481568),(1710,138555109113912),(1715,15033426016),(1717,1148521271623344298),(1721,104466155413658),(1728,12544222869319833788441),(1729,139653681234011),(1738,139654889635892),(1743,240188780772717486579781115929),(1748,623979815249778180857083019420),(1756,128654940790836),(1760,77379554359468630516039833),(1764,139650057068596),(1765,139653681676340),(1766,1148544913472209071),(1767,117660831645847),(1769,106389641527147773230243913),(1773,1139516821349032106),(1784,8707921659766498492578),(1789,17047716058),(1798,14093884489946221781047),(1800,12618036870511575359561),(1808,11363464596172608692259),(1812,121510733455532),(1815,1148548761762881719),(1817,7932969249239876427929),(1818,968380035307593881),(1820,1080969476504428716),(1822,12618009845614873600022),(1823,8670956115124821655739),(1825,855787295844196525),(1826,128657222492246),(1827,139101912670395),(1828,112163139592379),(1829,8744815148463807750298),(1831,14631256171),(1833,1121518367436087494),(1838,1148519072331587750),(1841,810731503931039785),(1845,105565801160856),(1847,16040583331),(1849,873798943896707223),(1850,9445818463005819003055),(1857,963886881912594521),(1862,5030517960476306921193488325591202),(1874,9445746394416463519904),(1896,138555109113944),(1899,1135006073419169913),(1902,9371810779537410564153),(1908,1053941276972236865),(1923,129758144225455),(1929,7822239241349198676025),(1934,128107333345477),(1937,7379517383580169338937),(1941,15704998015),(1952,9371765743541136859193),(1965,139654621249656),(1975,17047716026),(1977,139654890193016),(1985,842268249215500451),(1994,77380144799411771899830473),(1996,105563922063512),(1999,1144037464882528377),(2021,130857723322531),(2022,129758144315567),(2027,1116998272919437369),(2054,1013430877136019658),(2057,1144019870549000313),(2062,102816619462819),(2063,1058450378587398298),(2066,8670969634171584471212),(2068,1116997723499192440),(2073,117661972889721),(2079,8707921669113622519971),(2080,1071985918628880557),(2081,77379554359467530467483801),(2087,9445872506202152861883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2176902 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b0c30f882f0059 0x4640838b4f0486 0x1aa40518a0509aa 0x445a80dd146a) (w 0x290c4f9820f1456 0x2d9c00b8a3c805b 0x13540838811153a 0x277c35480a3140a)) (q (w 0x83c5158001005a 0x25ea016ca4313e6 0x2d9c6738a3d00ea 0x35c4088a9d0ff2) (w 0x40518a05020e 0x28ac4af84e30462 0x290c4f9802d041e 0x42203aca350d52))) (q (q (w 0x284a00bc001002e 0x28e515821d04c2 0x2c09f8921150d 0x212c2e483cd0972) (w 0x166c074883109da 0x424271805d0226 0x394a06bc0010066 0x20c4074884b15f2)) (q (w 0x159428c80a700e2 0xfc4bd805d01ae 0x85c05185c513be 0x138c03a8a43002e) (w 0x8c4515802d12be 0xfe000820f13e6 0x41c13c885701d1 0x20c414c880f0f92)))) (q (q (q (w 0x38bc053833b1362 0x1742b285191906 0x85c05189df0066 0x257c2718075002e) (w 0x27cc1188a2b005a 0xfc3208001041e 0x44c35480e8802f 0x257c000805d002e)) (q (w 0x290c4f9820f1456 0xb1c0194017805a 0xb0400b87290002 0x17940114017802e) (w 0x8bc049402d802e 0x175c2ea83dd036e 0x199404e80010cca 0x3c400b802d03fa))) (q (q (w 0x6e408e83d6802f 0x212442f85c91772 0x5e00b8022805b 0x8e23780531011) (w 0x14da00bc01705bd 0x12140de403f8772 0x7cc60e40718b82 0x43407d40758a66)) (q (w 0x2e2c00540838106 0x2760b687728127 0x332009c01316f9 0x96482140a380c6) (w 0x33616a8c3a814f 0xd541cd874503f1 0x35e0a682b90626 0x6e00d801f0369))))) (q (q (q (q (w 0x1bb200fc1eb0015 0x131450440dd822a 0x254c358826513f2 0xa9415889a51316) (w 0x1adc35c8a6d051a 0x2822074c05d143a 0x144a940f1963e 0x287426d84df13ce)) (q (w 0x87c6fd400580ba 0x27e207dc6ef176e 0x3ec4d241078d62 0xa944e9829501f7) (w 0x2a084c05d143a 0x2edc6fd8e330202 0x26944a9810911c6 0xa9414a82ab13a6))) (q (q (w 0x1bbc02e8a1d1316 0x4263588101851a 0x424086caf113f1 0x42602e8a1d142e) (w 0x254c4e980d71349 0x25c415982af053a 0x3c206bc05d143a 0x40408480d704ca)) (q (w 0x35e02e8a1d051a 0xa6c4e980050d6d 0x17450e80d7134a 0x3ec4e940058202) (w 0x144a982b1053e 0xcc084805d143a 0x11cc0e640058dde 0x404002810681af)))) (q (q (q (w 0x17435c8a1c800b 0x3ee3578a1e81e3 0x3ec36d830f1431 0x3ee07d86ef1bf6) (w 0x5ca080c3570015 0x156c44a85590656 0x302083c73d0aae 0xa544d2835d06aa)) (q (w 0x287407d898b01e2 0xc6406c410980ba 0x534138839b03a6 0x36639e8109057e) (w 0x5541cc814b0621 0x254a084c73d111e 0x3ec4c580d917d6 0x3c206cc05d143a))) (q (q (w 0x17450e89a5052a 0x36606c80fb1316 0x26f2002c00501e1 0x287c39986df058e) (w 0x364174411381b2 0x279a06cc1131442 0x16cc4fc850917e2 0x254c0a681070c2e)) (q (w 0x3c415482ab12e2 0x262c36c8a1f0e7a 0x3c602e8a1d01f6 0x1ccc0fd807f0341) (w 0x3c60788a2101b2 0x1b6c50f83191c9d 0x3ec1788c1281f7 0x2c11986691432)))))) (q (q (q (q (q (w 0x3c607880d90e26 0x8cc0608ddb1bf5 0x97c07880d90016 0x3a44b840c181b2) (w 0x287406089d3158e 0x1ab450f40c180ba 0x3a62dd826a81b3 0x35aa078c06d0d6d)) (q (w 0x198c56740fb803e 0x9ea083c7310016 0x1406c40498092 0x366393830c800b) (w 0x30450b80050219 0x1fa002c05d143a 0x2a01bc727006e 0xc640d0405d95aa))) (q (q (w 0x219416e81a480ff 0x4361668a488183 0x12089c255138d 0x1b7400b41158dc6) (w 0x34400bc0050d4e 0x5d410140d18d52 0x30d400080168233 0x82200bc0d104aa)) (q (w 0x400240d18286 0x4fe00b8ed0823b 0x135c03e900d1acd 0x45258a470906) (w 0xef44f9407d802e 0x12cc51588bd09c2 0x5c2178a47201a 0x183c02d81508297)))) (q (q (q (w 0xa040cb80470586 0x3c4f98ed703d6 0x22c6e784cf0d62 0x1f4502814b1426) (w 0x21740ce842f148e 0x3dbc08180ab080e 0x291c35b80170002 0x205c7c1405b802e)) (q (w 0x1e140328e3f0426 0x40c0f6860d08ae 0x22e29180011ede 0x3f3422b87851c7d) (w 0x2ac291800f0472 0x22e0008f6f0116 0x148c04588a30669 0x22e0008f6f0206))) (q (q (w 0x85417a8239001d 0x28120a5c1e51a3a 0x19b47148a2b09ae 0x41020a8c017148e) (w 0x14b409f81510296 0x52e0008f6f085e 0x3dbc12f801f05f1 0x1ae408641558002)) (q (w 0x5c6ae41738002 0x5e6668901e82eb 0x257c50984d3027d 0x5e45238e7300d6) (w 0x1ae00b80011ede 0x29f40ff8151027d 0x3dbc18a8e49085a 0x23a09fc1550002))))) (q (q (q (q (w 0x265c4d8817900d6 0xac4152829b12be 0x291c09f89df02ea 0x1ae00b80011ede) (w 0x10b40ef85b103fd 0x3dbc189885b063a 0x3b72047c00102aa 0x1b64086808f001a)) (q (w 0x1b640b9800100d6 0x47b782db00d6 0x97c44f801880d7 0x434217852d15b2) (w 0x4035814b0db2 0x35cc336825c8033 0x1b64217852d1ede 0x64000806b0296))) (q (q (w 0x1ac46d44019802e 0x452580c5001a 0x3c0f5860f04be 0xb540e5406b885e) (w 0x4d40be8ed71a46 0x2814358849d05e2 0x8b403586d900fa 0x2247b9825f1282)) (q (w 0x3c0f583490c1e 0x54290840708aa 0x40c03284bf085e 0x5c0008f6f0032) (w 0x6fc1f08290801f 0x115c2d88a4d0762 0x149c3269025019e 0x640818065001e)))) (q (q (q (w 0x5c21780011ede 0x10bc0458526801f 0x1b6403e406b8032 0x47b980c5187a) (w 0xa54090407d802e 0x25045d282891b2a 0xa34031904104be 0x16c35b86b9001e)) (q (w 0x64523808b002a 0x1b6400b80011ede 0x3143588edc801f 0x292c00686b70d72) (w 0x1ac000800f021a 0x3e00b8f72801b 0x1940058a631951 0x9b46ca4015a07e))) (q (q (w 0x1f0c24e86b10122 0x115442284bf00fa 0x59c03285bf0d6e 0x31dc17382fb042a) (w 0x18042938e6f02ee 0x2ac08180150c22 0x3dbc0df800f001a 0x5600c808b0002)) (q (w 0x180c0808cd106d9 0x5430788910eb2 0x6400680ab03da 0x37ea006c0011ede) (w 0x2c006803319d6 0x5600f8608801b 0xc32006c00d052d 0x196c07640198e5e))))))) (q (q (q (q (q (q (w 0xce00686290e46 0x17e202dc20d0515 0x5c519406b802e 0x22e00b895c80fb) (w 0x280a047c0171329 0x5c5264091802e 0x33e00b8a10818b 0x291a076c01713e1)) (q (w 0x5c5204135802e 0x52e00b89ae827f 0x1d2a0a8c0171475 0x5c4ee4155802e) (w 0x5d600b8a2882e7 0xb8a0bbc01712f1 0x5c6a14179802e 0x61600b88b282fb))) (q (q (w 0x3a320cec0171eb5 0x5c46f41a5802e 0x6b600b87b88357 0x40a2044c0170111) (w 0x5c00141b7802e 0x63e00b818e8007 0xbb20bfc01702fd 0x5c0f441bd802e)) (q (w 0x2f600b80bc8397 0x81a0e9c0171fad 0x1b940894017802e 0x5d444680ec83bf) (w 0x1b840a841e9827e 0x30c161828683db 0x30e20f9c00b032e 0x66c16980a51c72)))) (q (q (q (w 0x7e60a780f0814b 0x74c0a78bcd1309 0xac44a2898d1976 0x1f2a0fec0f11306) (w 0x17a45e880a5024e 0x74c0fc8cba824f 0x7f415282ab1296 0x54e0a989b483f3)) (q (w 0x27320ffc5270009 0xa944ea81f9179a 0x17a405241f983fa 0x1e40a940a5808e) (w 0x49e023812682a7 0x30e20a9c19b02a5 0x2f7a06ac2e501aa 0x54c06a89b50926))) (q (q (w 0xaac4a582b707d6 0x260c0a980e7051a 0x273414681d31976 0x32ec0e9828d024e) (w 0x3564c182ab1296 0x600086e70009 0x8ac0e880890229 0xa3472e8edd0506)) (q (w 0x252c0cb804701aa 0x74c65d89830556 0x2fe05f81768113 0x24206acf410219) (w 0x3c8c07640e79e26 0x1de03b80ce822b 0x224a01cc73d0071 0x840d9412786b6))))) (q (q (q (q (w 0x1662f480588043 0x1ca0a9c73d03b1 0x3fc048401d803a 0x3fe0d5812280e7) (w 0x5aa059c0b30445 0x10b4002401b8036 0x5ae21780048247 0x120cdc5490009)) (q (w 0x154c00241b38afe 0x80e214800483b3 0x12081c1030009 0x155400242078a46) (w 0x2ae05580048413 0x12105c5290009 0x145c2ae40058a5a 0x1bc72382dc841f))) (q (q (w 0x1424023841308e6 0x856356800c8427 0x2732044c0890015 0x2742044c089165a) (w 0x32ec0e9808903e6 0x2264c182ab1296 0x85e341843f0d09 0x86e1468dc10875)) (q (w 0x2f4399835f049a 0x4bc05e421d8016 0x36e408e421f8876 0x8ac06c800c8457) (w 0x26391800881b3 0x23c0e9823b03f9 0x1ae4006822b01b2 0x7e436040d9811e)))) (q (q (q (w 0x24c6e6800a83fb 0xf4c1da8bb28127 0x8b600081508457 0x432117c6e10219) (w 0x322c0e1423183da 0xbc41008ba70732 0x8b411741c386aa 0x834049420182a2)) (q (w 0x8361d784328127 0x542119c2930115 0x45c09d423b8dce 0x2c0ad8d28822f) (w 0x5e406f81c684a3 0x1ce4357828b0506 0x93c11480df88f2 0x5e639c84791cea))) (q (q (w 0xaec350823701bd 0x1ce423c8e7502f2 0x8d473585b281bf 0x71e055820a82f3) (w 0xbca0ffc19b03fd 0x40c00242299c8e 0x87c40b809e84ab 0x87e21d80bd03a6)) (q (w 0xffc5b6873d0b6d 0x64c12680d503a2 0x3294259800b102e 0xa340e9814d1666) (w 0x97605e80470a12 0x8445b6873d0231 0x205c08cc1d10392 0x2c0c9824d01aa)))))) (q (q (q (q (q (w 0x2f40e9828d08e6 0x1cf475281188327 0x2c5b68817049a 0x64c55c841301aa) (w 0x5340798ca504ba 0xa3405e804703a6 0x1cf45b641198a12 0x22542dc4193873e)) (q (w 0x64c1298b6d0e7a 0x74a0c9c509029a 0x64c06a41d1843a 0x2f40e9828d03a2) (w 0x64e21d821f0232 0x46423981090241 0x52c0c9828d043e 0x48638380bd03a6))) (q (q (w 0x94c0958e49066d 0x26cc399821b0736 0x46423981090242 0x142410f819301e6) (w 0x52c0e9828d029a 0x5a079c0bd008e 0x2bc407341098dce 0x52c07989a7042a)) (q (w 0x1a079c14b0876 0x17bc12c823700b2 0x1b8400b4007813e 0x4e03d801280b3) (w 0x266c37586e501c1 0x27e00681d30632 0x18cc23b8e750015 0x3863a2888f065a)))) (q (q (q (w 0x4544d38bcd0295 0x93400540f381e6 0x2f4006873d2086 0x10ec0e980f3013e) (w 0xcb4066409f8296 0x26c0b58004819b 0x26e08181990262 0x341a079c0d91b91)) (q (w 0x26c4c0411981b2 0x52407981190412 0xa540e987e900aa 0xa5406c8dcb013e) (w 0x26a079c00d013e 0x1fa402a81490412 0x1b9437181510226 0x3cc0e9800f0dc2))) (q (q (w 0x1bac089400f81aa 0x5241cd83590233 0x1c9c3f480550243 0x74c007811d001a) (w 0x2a202ac0f3051a 0x1304254848b015a 0x15408440a98a66 0x23a007c00f023a)) (q (w 0x15604f843b0466 0x964319873b0199 0x3e0078054819b 0x3ce04f82950595) (w 0x4ae39e819b0e09 0x4c09680610389 0x1dc0a68161190e 0x1adc58f898d097e))))) (q (q (q (q (w 0x265c5f8811515e2 0x74c14680e701e6 0x27c14a800f00aa 0x1c06d4013817a) (w 0x3cc3568996800f 0x4e009809f052a 0x225203bc12300c9 0x1cf4821870504a6)) (q (w 0x1de03b8606813f 0x462013c0270015 0x206a079c11d0026 0x3cc1ac8b310632) (w 0x1540e9828d0e4e 0x7a2079c00d001e 0x4f411e859d0ef6 0x5d4236839b0732))) (q (q (w 0x1354080813f01da 0x191c14686ad01ce 0x14c407980d500fa 0x3404f81750e0a) (w 0x74c05e8055001e 0x77c009813f01da 0x45607980d50026 0x454096c31903bd)) (q (w 0x3cc06a800d03a6 0x19cc00a41158026 0x39c59f815110ca 0x1b9408983190d5a) (w 0x1f408a873d02ea 0x3b409f800f03a6 0x3cc06a800d0026 0x45601381de81cf)))) (q (q (q (w 0x3b400b81711595 0x3cc06a8013027e 0x3cc06a800f022a 0x279200bc01301ce) (w 0x79468e8101040e 0x5c356809081cf 0x27a00bc013001a 0x35400b8175025a)) (q (w 0x2f40e9800d01e6 0x5e009800f00aa 0x79c0e68473111d 0x1c1204fc73d013e) (w 0x1fe0e9800f00fe 0xb443068205039d 0x4b6000810c81e7 0x225c0058fcd00fd))) (q (q (w 0x1540078017013e 0x48a03fc1d3017a 0xc6408981a10dd6 0x116400981d30e0a) (w 0x68203fc00f00fe 0x11c14685e901e6 0x4c605e8055001e 0x724204838f190d)) (q (w 0x37c40dd807b039e 0x4c40d082d10c1a 0x11c146807f088e 0x18405e8055002e) (w 0x3c382831900c6 0x35203dc6ad03a6 0x74c0078b310dc6 0x76403080130232)))))))) (q (q (q (q (q (q (q (w 0x6ec5ec406180f6 0x1ec6ed819c80f7 0x2f4146838b072a 0x1ee0e987270026) (w 0x54403fc1231581 0x3c37187270dc2 0x74c030872701aa 0x48c07941318026)) (q (w 0x1643718063004e 0x1c9c06a8047051a 0x74c00785e900c2 0x15400b80bd0262) (w 0x164073819c804f 0x194383800f0026 0x1b8c0e980270412 0x1c9c090820e80c3))) (q (q (w 0x18e447809f023a 0xa34031806101a9 0x15400780170026 0x1ab401381d3017a) (w 0x16602c80d480c3 0x223c03087050e4e 0x18e0e9800f004e 0x26c03281011601)) (q (w 0x1b8c08a807b033a 0x1c1439380d500c6 0xa34013888f00c2 0x11c009800f03a6) (w 0x3402a80bd002e 0x5e070812e801f 0x32013c16b0c0d 0x3c009805901c6)))) (q (q (q (w 0x38c084405583a6 0x74c00786dd026a 0x47402a400f8026 0x22a40554055801e) (w 0x25f2013c103004e 0x12d202cc9e1055e 0x1b8c08640618a72 0x159c2b58a1480c7)) (q (w 0xc6371803080f7 0x18204dc6eb0481 0xa9404440618b06 0x29616180a4813f) (w 0x14013c1bf004d 0x61403c40058246 0x474146800f0542 0x2a94026400f81b2))) (q (q (w 0x2c4045404d8142 0x1abc370901280f3 0x27643578ee88143 0x7fa050c2310142) (w 0x40c0cc40b18366 0x5ac7238065038e 0x6cc0cd81ff0246 0x1da06ac6e3017b)) (q (w 0x7cc4b640778fd2 0x38635b8ac702fe 0x1a1a073c6e50481 0x3ce05c846f02be) (w 0x5fc4b581f3133d 0x1adc5f88a6d158e 0x45635690328213 0x45453680e11341))))) (q (q (q (q (w 0x8c34240e18d5a 0x1ab408489e88047 0x2e402540e181c2 0x57c05c86828097) (w 0x1ab45f889ce8213 0xb6a070c0e1139a 0x1dc19181158206 0x8940eb412180be)) (q (w 0x4c60bd8120825f 0x1e2407783450175 0x5263718130826b 0x38408680a101ce) (w 0x122408b848c82c3 0x2124310861f1586 0x191c3718adb1802 0x1634377816100fa))) (q (q (w 0xc09f810d0b86 0x24407680cf0986 0x352001c6ad01c2 0x8e47e540d58c62) (w 0x79400580ab05e2 0x6cc105816b0642 0x2ae0cd80b1017a 0x1b8c372811301aa)) (q (w 0xc070810d0142 0x35640380f28007 0x1aea070c3711c41 0x1ab4064409f813e) (w 0x191c0a4807c8193 0x3ce05080c9027e 0x2de208bc0a502ed 0x3f407780850172)))) (q (q (q (w 0x8e10b802282c3 0x5ae09d8d090315 0x5c61dc861f0b79 0x17245f384a102d6) (w 0x195401188611096 0x98c6778161047e 0x1b8c41e8ac30f76 0x2b24087416b830e)) (q (w 0x2a740b0410f99de 0x35402580511022 0x3bc38484a1021e 0x96c0ab85c08097) (w 0x48c22c82450766 0x1fa4032868508e6 0x584027810b08de 0x66c1f5858d04c6))) (q (q (w 0x96a028c0ef100e 0x2e45cb868301c2 0x14442287c319de 0x12c385833b0f2e) (w 0x1b8c1f5858d01de 0xc14011404b830e 0xd2c11f82210222 0x2c1c5f381950096)) (q (w 0x1f7c424885f0b92 0x1634377816b0f8e 0x1b8c098807d07d6 0x16ec341404b8b86) (w 0x254134848f06e2 0x4ec3c580bb048e 0x12bc0b88cef010a 0x1e1c43084c704c6)))))) (q (q (q (q (q (w 0x213441e8ac30f76 0x3834424884f1096 0x15ec21e847107aa 0x170c2c686ef0096) (w 0x1b8c098807d030e 0x7240cb800a8097 0x212c4308685047a 0x59c0b48191160e)) (q (w 0xc1c04c846f04da 0x5843d28807009e 0xa3c146806701de 0x864005404f84c6) (w 0x20f43dd804e80a3 0x1fa4560404f830e 0x604109833304aa 0x21242e48b07079a))) (q (q (w 0xfac2c686ad009e 0x1440be81310336 0x1b8c14681ad008e 0x9ca027c0030142) (w 0x2c4278c850f0e 0x15ec23883d5036e 0x5f40458177009e 0x1f402582a3035a)) (q (w 0x28400186e30262 0x24409f81730b86 0x8a025c08f0d5a 0x8fc08886830c42) (w 0x45c045404f8696 0x5cc15181ad02fa 0x19e0a480a080a3 0x1e606781ab00f1)))) (q (q (q (w 0x11c1098baf0391 0x9140bb80790586 0x33bc0b08023047a 0x2441f5858d009e) (w 0x98c58c87bd0d5a 0x6042e483cd107e 0x6540a5813f160e 0x5cc04787c908e2)) (q (w 0x33c425807d17ce 0x184430640238b86 0x1bc1d983330b7a 0x22c0bb80470426) (w 0x1ab414682a302fa 0x52c011808f02e6 0x11c41e68181032a 0x1f42e48b0717ce))) (q (q (w 0x212c5fe876300ce 0x2204442883f0f92 0x1abc047804b10fe 0x5cc09f80cf01e6) (w 0x28400180c90b86 0xc0450a400381ce 0xe001810d0d5a 0x8e05e86310155)) (q (w 0x8a025c16d00e1 0xc05080238dc6 0x2b425c404f81ce 0x6cc25a406784f2) (w 0x8e01180e680df 0x4e35c86af0025 0x8c02c81f312c1 0xc05082b10026))))) (q (q (q (q (w 0x1abc04440038d72 0x432001c6b90006 0x1ae2001c003009e 0x14827404f80aa) (w 0x1b8c31487390336 0x12f427a892080b3 0x82c7ca856100de 0x1ce40cd81b30162)) (q (w 0x2d4c4b040718dc6 0x226009823080f3 0x224055c05901cd 0x2260018013021a) (w 0x2f631987010229 0x3c740d2820308b1 0x407412880410ba6 0x391c05784770146))) (q (q (w 0x69c05e87050642 0x1ce4356819b02b6 0xc0d086e30d5e 0x93c33a40418112) (w 0x40cc2f782bb0d36 0x37c00540af88ee 0x28a064c19b017a 0x391c06480af00d6)) (q (w 0x1ce435680bd0e0a 0x66c00180410112 0x2f482740418342 0x11dc0d0819b0e72) (w 0x82c11a8f990b6a 0x1ce40cd80410366 0x32fa020c0890006 0x1c0c721406b8a76)))) (q (q (q (w 0x1c0463040a3912a 0x28c2dc80df0c66 0x1ce423c800b06c2 0x10637180408147) (w 0x28c0d040af8fb2 0x2bc25f84db13ea 0x1ab450380890006 0xc05580418082)) (q (w 0x18a42fb800a8147 0x3060f280c0815f 0x2be00180af0081 0x66c0d981790e09) (w 0x35605187d88193 0x28544e586eb0191 0x35425f84c5015e 0x10431480a3140e))) (q (q (w 0x22400187390d5a 0x43402c82310083 0x43407380030082 0x7e435c40038082) (w 0x16600180418d5e 0x40c3828e4b04a9 0x17c03b82090646 0x17e37186e50226)) (q (w 0x17a032c0c100c9 0xc0aa81bd02f6 0x19202fc0a100b2 0x19672380a10fd2) (w 0x1c1203fc62f00fd 0x19410482550c02 0x554090807f1c8e 0x67402f80a10006))))))) (q (q (q (q (q (q (w 0xc0de86e300b2 0xc35781fc80bf 0x1ce356807280cb 0xac03984d71acd) (w 0xae00186ad00ca 0x12032c1a90015 0x9c032400583b2 0xac01e80658c52)) (q (w 0x1ab47cf805f0142 0x1e6411440038006 0x28402f8629004e 0x17c0508629000a) (w 0x16001810d03be 0x434002806503bd 0xe050805f0006 0xe001805900c5))) (q (q (w 0x164078b190151 0x1abc001809f01b1 0x1c940fd82c6804f 0x1314722402b8136) (w 0xc08e86ad18de 0xc3928061004e 0x4740158027097e 0xc1428240278006)) (q (w 0x9c116405982de 0xc08e802b0006 0x5da015c041004f 0x6040c185d70bd2) (w 0x199430481d502ba 0x842df86110402 0x1eec41e814b00b2 0xf6425340418052)))) (q (q (q (w 0x20d411382ff0176 0x6d43d387af162e 0x24c02180cf0396 0x4cc3b4878b0fe2) (w 0x9d40528177048a 0x3b401483b50082 0x7bc68484890116 0x1eec035803f1b02)) (q (w 0x14cc0b985c31586 0x4fc2e2811d02ea 0x42409a8a668083 0x17f4137812f0302) (w 0x11ac05b83cd0402 0x204c59a8e3d094a 0x170c38380cf0396 0x14cc17f82270b8a))) (q (q (w 0x5d409f811d0122 0xd143af405f8296 0x42407680ef1a0a 0x19940978ce50362) (w 0x474383823b0bfa 0x42030c5c50b86 0xedc60d846d0486 0x89c030805e8023)) (q (w 0x474048853305fe 0x17e0a58175027e 0x18604c83070445 0x244299817300be) (w 0x21202fc11d02ea 0x3bc1108769060a 0x6d400d81af0086 0x344052817702da))))) (q (q (q (q (w 0x165c076808b08d6 0x72c6e98d9f166a 0x5cc11385c3019e 0x5d409f853305fe) (w 0x24c06781cb14fe 0x2064417885f00be 0x1043d487c70fbe 0x4740ba809102e6)) (q (w 0x106019823a8037 0xac020405f823a 0x36400d8003023a 0x9c01586ad0d5e) (w 0x3c08c401b8006 0x5cc35785c50036 0x3e001811d0056 0x1ecc0c681db02b9))) (q (q (w 0xbf405c80210052 0x68c1318d090912 0x20f456186e70166 0x244030804d0b86) (w 0x98c55f80588037 0x584566803e8043 0xbfc077802100d2 0x18400d882f044e)) (q (w 0x170c0a58055009a 0x6e03e80910a66 0xbec17e80fb0225 0x1224014820104ce) (w 0x2b0c3dd806b1a12 0x4fc00d80910a66 0x5cc0138175001e 0x47435780d90056)))) (q (q (q (w 0x5da014c0030d5a 0x57c1618181006a 0x11ac1b182850516 0x2cd4089808b015a) (w 0x1bac6cf8a7f1c7a 0x89c2e180cf0396 0x5d408e853305fe 0x7dc0b68044806b)) (q (w 0x25c01d80750196 0x304201dc533028a 0x116131816f060a 0x187c1dc8b3b007d) (w 0x5dc0b681b4807f 0x6c40f48043029e 0x214045876b03c2 0x57c022803b01a6))) (q (q (w 0x89c03e803f0b86 0x47429982ff02e6 0xd40308175027e 0x1f7c40c882f10be) (w 0x24429980290f52 0x5d4007813f0036 0x3640158173004e 0x1ab4001811d0d5e)) (q (w 0x560fd80148053 0x184410086eb0226 0x14cc561806b0346 0x47401381750122) (w 0xc35780d90d5a 0x1bac06e40358056 0x3940c588031a16 0x209c54e826300a6)))))) (q (q (q (q (q (w 0x2a400285fd1022 0x165c076813d0402 0x72c708822b14fe 0x1f401f85c3019e) (w 0x5d429982ff044e 0x11b4008859c800b 0x2124002814f01da 0xd43fa8819105e)) (q (w 0x5f415180bf0116 0x6c01f8029051a 0x36438386ef027e 0x24429981730d5e) (w 0x47401381750d5a 0x17c015800f0006 0x4a2002c02b0006 0x9bc100400f82da))) (q (q (w 0x3c3d481af0302 0xf7c0bb816d048a 0x3b40b98051005e 0x21a008c13f09aa) (w 0x4e40ac80b501f2 0x6e41e85bf0b7a 0x47400d86110029 0x147200ac7bb19de)) (q (w 0x5a4041801d0842 0x3aa014c50504d2 0xce417a80ad1922 0x218400587c903d6) (w 0xbec1bb83730d0a 0xa2017c13d01b2 0x4e430f80b90f36 0x67c0178269012a)))) (q (q (q (w 0x4942b486490b32 0x1e84299801502c2 0x33bc026883d04c6 0x47406c86eb0f76) (w 0x17241d3851c802b 0x4dc05a818d020a 0x9e413b80b90cf6 0x15b41a3801b16e2)) (q (w 0x1eec67787a10a66 0x74074848e8037 0x17245dc8ce507a2 0x6c0b086490372) (w 0x1f244258bfd0ec6 0x5441888331072 0x1bac0bb8113008e 0x1340a8800f19de))) (q (q (w 0x170c0a580550dce 0x3b425f811d0a66 0x1eec561809109aa 0x1f406c883d04c6) (w 0x53c0258176801f 0x5cc06c883d001e 0x135407680c5031e 0x122007c1750122)) (q (w 0x123c20f80950102 0x1e3456883b90886 0x210c41f80850172 0x49407e80ef01ea) (w 0x147200ac53302c2 0x4e41d3883b0f3a 0x4dc05a85c9005a 0x166413c867d0cfe))))) (q (q (q (q (w 0x15b40a0834716e2 0x20bc3ef87c70a66 0xf34033401b9092 0x16642e4868506ea) (w 0x49400a85690c92 0x47429985c30036 0x217c424882f0f8e 0xb200ac021009a)) (q (w 0xed42cc867f0cfa 0x46c247851b01ee 0x33bc1bf87c115a2 0x540a18099060e) (w 0x170c06c814b00aa 0x1f7c03e811d0a66 0x60402d4015905e 0x5f40b68245035e))) (q (q (w 0x540a780c302ee 0x4fc008800f0f52 0x63c25f817301b2 0x3b426084d9018a) (w 0x1040ba809109aa 0x1ab4013802b000a 0xe00186af023a 0x1635780550d79)) (q (w 0x1bc2d784450419 0x1cf40cd80b10366 0x7c6ed400f8006 0x5600181010023) (w 0x35c31d8101018d 0x53439e819b0256 0x3cac00dc0030632 0x1ab474181ab0dc6)))) (q (q (q (w 0x1b8c007401d8d6e 0x3e35b801d097e 0x2a00ece63017d 0x86001801f824e) (w 0x3c013c0150079 0x1b9c00d81a0801f 0x258426d89f5147e 0x1adc3568a0709be)) (q (w 0x26c0d9401b801e 0x53400a873d0b66 0x3c1c1ce40298006 0x79c44a86ff0492) (w 0x1cf400d800b0052 0x137c4b0814d097e 0x281c2628a150006 0x3e00786b70d5a))) (q (q (w 0xc37b81f50015 0x6c432800a8037 0xa60078b408037 0x6e00183190035) (w 0x42015c00f1acd 0x9fc008c00306aa 0x44125402d8026 0x1b9401680130056)) (q (w 0xc71a80f08057 0x6840148013001e 0xd546ed40138056 0x47c51640298006) (w 0xa007c013001e 0x1740014013861e 0x1c9c0e0402b801e 0xc007804f005b))))))))) (q (q (q (q (q (w 0xbc04681a0805f 0xc393804f0056 0x77a007c6af001e 0xae007810d0036) (w 0x3c08681490339 0x121c3848146805f 0x2a6413d8099090a 0x1f3c131809d04d6)) (q (w 0x214441e87bb106a 0x945838849109e 0x244017807d0312 0x1540a58ced0d5a) (w 0x170c001836f0dde 0x5b40868175027e 0x3c047802b02ee 0x3c008819c804b))) (q (q (w 0x7b4012c0250057 0x8b2017c00f021a 0xc0178727061a 0x4c11d402f801e) (w 0xbc1188035823a 0xd40868023001e 0x8e357800f005e 0x1e44fa402f82ca)) (q (w 0x1c4011403b9332 0xc640e1402f805e 0x7c017403f8006 0xd4086401f8006) (w 0xd60838002805f 0xd400f803b005d 0x7e01180030072 0x13d40a98d4d0389)))) (q (q (q (w 0xc0a680cd05aa 0x77200fc023003e 0xc32e8fcd1a2e 0x7c011800b0c52) (w 0x2c0fa81a0805f 0xc011800b8e76 0x36a017c02f003e 0xc39d8629037e)) (q (w 0xd40058002806b 0x1abc011801f005e 0x3c000822e8017 0xdc08c400182a2) (w 0x9c086811d0026 0x7e007800b0006 0x544096800f03da 0x29a00fc00f003e))) (q (q (w 0x38c0f64017802e 0x9e001801f0047 0x1da00dc01b0079 0x4ac22f832d037e) (w 0xbe00186290336 0x6e00f80ab0035 0x2c03680210009 0x1cec00b4005804e)) (q (w 0x6c0d040178006 0xc6405e812a8037 0x6c37180278006 0x281a002c01f000a) (w 0x26cc356899903c6 0x1408e86af021a 0x1c4fa401b8042 0x14cc03d80ff10e6))))) (q (q (q (q (w 0x281c4cc8a2d146e 0x1abc01981650c52 0xc39d800b0d5a 0x7c002801b1b06) (w 0x7c00181070042 0x1c0838a14800f 0x14001801f0016 0x2e01381a0800f)) (q (w 0x6e00f8007005e 0x38c00c80170075 0x360a00bc0030072 0x6c00b8019820e) (w 0x7c0018007000a 0xac0f640058d5e 0xa003c00f021a 0x3c0038201005a))) (q (q (w 0x1c0118002800f 0x5c004810c802f 0x33b402b4009800e 0x1c019800500ca) (w 0x5c0088030802f 0x684008c0070066 0x58c12b81f0802f 0x319c14583c3073a)) (q (w 0xa401f82bf122a 0x5c18c835510de 0xc003873b0022 0x63c00e86bc800f) (w 0x1c00b8e350d5a 0x1abc00180050012 0x1e1188005809e 0xc00380e30049)))) (q (q (w 0x1411d4007800a 0x1c393830d023a 0xa002c6af0006 0x1400586e30032) (w 0xbc00a809a8007 0x2001c003000a 0x432000c003001e 0x3c00a801301ce)) (w 0x340008003000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h50 h52 h58 h59 h61 h64 h79 h103 h114 h122 h123 h188
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u6 Z1077 6),Z4119,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1832,Z2729⟩,⟨⟨(R u1 Z370 1),Z3884,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1365,(R Z2062 u103 103),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z613,Z3978,Z613,Z613⟩,Z1485,Z2262,(R u122 Z3202 122)⟩,⟨⟨Z898,Z4049,Z898,Z898⟩,Z1616,Z2411,Z3388⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3724,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1127 7),Z4139,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1863,(R u50 Z2766 50)⟩,⟨⟨Z454,Z3917,Z454,Z454⟩,Z1386,Z2175,Z2909⟩,⟨⟨(R u70 Z667 70),Z3994,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1516,Z2306,Z3291⟩,⟨⟨Z939,Z4066,Z939,Z939⟩,Z1639,Z2467,Z3479⟩⟩,⟨⟨⟨Z162,Z3780,Z162,Z162⟩,⟨Z1176,Z4162,Z1176,Z1176⟩,(R u6 Z1923 6),Z2806⟩,⟨⟨Z504,Z3943,Z504,Z504⟩,Z1408,Z2224,(R (R (R (R Z3078 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z749,Z4014,Z749,Z749⟩,Z1537,Z2342,Z3308⟩,⟨⟨Z992,Z4084,Z992,Z992⟩,Z1730,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3569⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3828,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1215,(R u7 Z1977 7),Z2839⟩,⟨⟨Z560,Z3959,Z560,Z560⟩,Z1424,Z2240,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u65 Z824 65),Z4031,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1571,Z2380,Z3337⟩,⟨⟨Z1035,Z4101,Z1035,Z1035⟩,Z1786,Z2679,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1093 70),Z4123,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1839,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3898,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1373 u123 123),(R (R Z2138 u41 41) u58 58),Z2886⟩,⟨⟨(R (R Z628 u69 69) u79 79),Z3982,(R (R Z628 u69 69) u79 79),(R (R Z628 u69 69) u79 79)⟩,Z1494,Z2267,(R u61 Z3227 61)⟩,⟨⟨Z907,Z4053,Z907,Z907⟩,Z1622,(R (R Z2432 u79 79) u103 103),Z3422⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3749,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u71 Z1142 71),Z4144,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1883,Z2781⟩,⟨⟨Z468,Z3924,Z468,Z468⟩,Z1390,(R (R Z2193 u41 41) u59 59),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u70 Z674 70),Z3998,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1520,(R (R Z2325 u105 105) u125 125),Z3295⟩,⟨⟨Z949,Z4071,Z949,Z949⟩,(R (R Z1661 u41 41) u49 49),Z2477,Z3509⟩⟩,⟨⟨⟨Z188,Z3786,Z188,Z188⟩,⟨Z1191,Z4166,Z1191,Z1191⟩,(R u70 Z1940 70),Z2812⟩,⟨⟨(R Z522 u79 79),Z3947,(R Z522 u79 79),(R Z522 u79 79)⟩,Z1412,Z2228,(R u122 Z3092 122)⟩,⟨⟨Z777,Z4018,Z777,Z777⟩,Z1541,Z2358,Z3314⟩,⟨⟨Z998,Z4088,Z998,Z998⟩,(R Z1744 u114 114),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3575⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3861,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1292 u25 25) u58 58),Z2022,Z2847⟩,⟨⟨Z574,Z3963,Z574,Z574⟩,Z1457,Z2250,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u50 Z854 50),Z4035,(R u50 Z854 50),(R u50 Z854 50)⟩,(R Z1581 u79 79),Z2384,Z3352⟩,⟨⟨Z1043,Z4105,Z1043,Z1043⟩,(R Z1798 u103 103),Z2683,Z3621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1100 70),Z4129,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1846,Z2753⟩,⟨⟨Z421,Z3906,Z421,Z421⟩,Z1377,(R Z2143 u58 58),Z2897⟩,⟨⟨(R u6 Z647 6),Z3986,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1505,Z2272,Z3247⟩,⟨⟨Z919,Z4058,Z919,Z919⟩,Z1629,Z2444,Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1150 71),Z4154,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1900 u69 69) u103 103),Z2788⟩,⟨⟨Z481,Z3933,Z481,Z481⟩,Z1394,Z2203,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z682,Z4006,Z682,Z682⟩,Z1529,Z2329,Z3299⟩,⟨⟨(R Z975 u52 52),Z4075,(R Z975 u52 52),(R Z975 u52 52)⟩,(R (R Z1687 u105 105) u113 113),Z2483,Z3515⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3792,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1198,(R u70 Z1947 70),Z2817⟩,⟨⟨Z550,Z3951,Z550,Z550⟩,Z1416,Z2232,Z3096⟩,⟨⟨(R Z787 u79 79),Z4022,(R Z787 u79 79),(R Z787 u79 79)⟩,Z1552,Z2362,Z3318⟩,⟨⟨Z1002,Z4092,Z1002,Z1002⟩,Z1758,Z2627,Z3589⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3874,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1312,Z2034,(R Z2856 u103 103)⟩,⟨⟨Z578,Z3970,Z578,Z578⟩,(R (R Z1476 u89 89) u125 125),Z2254,(R u61 Z3166 61)⟩,⟨⟨Z872,Z4039,Z872,Z872⟩,Z1589,Z2388,Z3375⟩,⟨⟨(R Z1053 u69 69),Z4110,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1823 u52 52),Z2693,Z3644⟩⟩⟩,⟨⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨Z1110,Z4135,Z1110,Z1110⟩,Z1850,(R u50 Z2759 50)⟩,⟨⟨Z440,Z3911,Z440,Z440⟩,Z1381,(R u122 Z2160 122),Z2903⟩,⟨⟨(R u6 Z653 6),Z3990,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1511,(R u61 Z2279 61),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z931,Z4062,Z931,Z931⟩,Z1635,(R Z2459 u64 64),Z3439⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3764,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1156 71),Z4158,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1912 6),(R Z2801 u114 114)⟩,⟨⟨Z493,Z3937,Z493,Z493⟩,Z1404,(R (R Z2220 u105 105) u123 123),(R (R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u7 Z703 7),Z4010,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1533,Z2335,Z3304⟩,⟨⟨Z981,Z4079,Z981,Z981⟩,(R u50 Z1710 50),Z2487,Z3563⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3823,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1207,Z1952,Z2833⟩,⟨⟨Z554,Z3955,Z554,Z554⟩,Z1420,Z2236,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u1 Z798 1),Z4027,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1564,Z2369,Z3328⟩,⟨⟨(R Z1027 u5 5),Z4097,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1769,(R (R Z2644 u113 113) u123 123),Z3610⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3878,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1345 u25 25) u59 59),Z2054,Z2862⟩,⟨⟨Z593,Z3974,Z593,Z593⟩,(R (R Z1480 u89 89) u125 125),Z2258,(R u122 Z3196 122)⟩,⟨⟨(R Z894 u114 114),Z4045,(R Z894 u114 114),(R Z894 u114 114)⟩,(R Z1609 u64 64),Z2394,Z3382⟩,⟨⟨(R u6 Z1071 6),Z4114,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1828,(R Z2697 u114 114),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3670,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u70 Z1086 70),Z4120,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1833,Z2736⟩,⟨⟨(R u1 Z373 1),Z3885,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1370 u89 89) u123 123),Z2117,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z616,Z3979,Z616,Z616⟩,Z1488,Z2264,(R u122 Z3203 122)⟩,⟨⟨Z900,Z4050,Z900,Z900⟩,Z1617,Z2414,Z3390⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3733,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1129 7),Z4141,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1874 u5 5),Z2768⟩,⟨⟨Z459,Z3918,Z459,Z459⟩,Z1387,Z2188,Z2910⟩,⟨⟨(R u70 Z668 70),Z3995,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1517,Z2311,Z3292⟩,⟨⟨Z942,Z4067,Z942,Z942⟩,Z1640,Z2470,Z3501⟩⟩,⟨⟨⟨Z163,Z3782,Z163,Z163⟩,⟨Z1178,Z4163,Z1178,Z1178⟩,Z1926,Z2807⟩,⟨⟨Z510,Z3944,Z510,Z510⟩,Z1409,Z2225,(R u122 Z3089 122)⟩,⟨⟨Z755,Z4015,Z755,Z755⟩,Z1538,Z2353,Z3309⟩,⟨⟨Z994,Z4085,Z994,Z994⟩,Z1741,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3570⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3829,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,(R u7 Z1978 7),Z2841⟩,⟨⟨Z562,Z3960,Z562,Z562⟩,Z1427,Z2241,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u65 Z830 65),Z4032,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1573,Z2381,Z3339⟩,⟨⟨Z1037,Z4102,Z1037,Z1037⟩,(R Z1794 u103 103),Z2680,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1095 70),Z4124,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1841,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3901,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2140 u41 41) u58 58),Z2890⟩,⟨⟨Z633,Z3983,Z633,Z633⟩,Z1496,Z2268,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z911,Z4054,Z911,Z911⟩,Z1623,(R (R Z2433 u79 79) u103 103),Z3424⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u71 Z1144 71),Z4145,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1884,Z2782⟩,⟨⟨Z472,Z3928,Z472,Z472⟩,Z1391,(R (R Z2194 u41 41) u59 59),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u70 Z676 70),Z3999,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1522,(R Z2326 u125 125),Z3296⟩,⟨⟨Z950,Z4072,Z950,Z950⟩,(R u65 Z1670 65),Z2479,Z3510⟩⟩,⟨⟨⟨Z189,Z3787,Z189,Z189⟩,⟨Z1193,Z4167,Z1193,Z1193⟩,(R u70 Z1941 70),Z2813⟩,⟨⟨(R Z525 u79 79),Z3948,(R Z525 u79 79),(R Z525 u79 79)⟩,Z1413,Z2229,(R u122 Z3093 122)⟩,⟨⟨Z781,Z4019,Z781,Z781⟩,Z1543,Z2359,Z3315⟩,⟨⟨Z999,Z4089,Z999,Z999⟩,(R Z1745 u114 114),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3577⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3866,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1293 u25 25) u58 58),Z2025,Z2850⟩,⟨⟨Z575,Z3964,Z575,Z575⟩,Z1462,Z2251,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z856,Z4036,Z856,Z856⟩,(R Z1584 u79 79),Z2385,Z3353⟩,⟨⟨Z1045,Z4107,Z1045,Z1045⟩,Z1799,Z2690,Z3625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1102 70),Z4130,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1847,(R u50 Z2754 50)⟩,⟨⟨Z424,Z3907,Z424,Z424⟩,Z1378,Z2154,Z2899⟩,⟨⟨(R u6 Z648 6),Z3987,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1508,Z2274,Z3257⟩,⟨⟨Z925,Z4059,Z925,Z925⟩,Z1632,Z2450,Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3761,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1152 71),Z4155,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1901 u69 69) u103 103),Z2793⟩,⟨⟨Z484,Z3934,Z484,Z484⟩,Z1395,Z2214,(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨(R u7 Z691 7),Z4007,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1530,Z2330,Z3300⟩,⟨⟨(R Z976 u52 52),Z4076,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1693,Z2484,Z3517⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3803,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1200,(R u70 Z1949 70),Z2823⟩,⟨⟨Z551,Z3952,Z551,Z551⟩,Z1417,Z2233,Z3097⟩,⟨⟨(R Z789 u79 79),Z4023,(R Z789 u79 79),(R Z789 u79 79)⟩,Z1558,Z2363,Z3319⟩,⟨⟨Z1003,Z4093,Z1003,Z1003⟩,Z1760,Z2630,Z3594⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3875,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1316 u89 89),Z2048,(R Z2857 u103 103)⟩,⟨⟨Z579,Z3971,Z579,Z579⟩,(R (R Z1477 u89 89) u125 125),Z2255,(R u61 Z3168 61)⟩,⟨⟨Z873,Z4040,Z873,Z873⟩,Z1590,Z2389,Z3376⟩,⟨⟨(R Z1055 u69 69),Z4111,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1824 u52 52),(R Z2694 u114 114),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3719,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u7 Z1116 7),Z4136,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1851,(R u50 Z2760 50)⟩,⟨⟨Z448,Z3912,Z448,Z448⟩,Z1382,(R u122 Z2163 122),Z2906⟩,⟨⟨Z656,Z3991,Z656,Z656⟩,Z1512,(R u61 Z2292 61),(R Z3261 u125 125)⟩,⟨⟨Z933,Z4063,Z933,Z933⟩,Z1636,(R Z2460 u64 64),Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1158,Z4159,Z1158,Z1158⟩,(R u6 Z1918 6),(R Z2802 u114 114)⟩,⟨⟨Z495,Z3938,Z495,Z495⟩,Z1405,(R Z2221 u123 123),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u7 Z704 7),Z4011,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1534,Z2336,Z3305⟩,⟨⟨Z986,Z4080,Z986,Z986⟩,Z1720,(R u50 Z2560 50),Z3564⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3825,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1210,(R u7 Z1965 7),Z2834⟩,⟨⟨Z556,Z3956,Z556,Z556⟩,Z1421,Z2237,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u1 Z804 1),Z4028,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1565,Z2371,Z3331⟩,⟨⟨(R Z1028 u5 5),Z4098,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1774,(R Z2645 u123 123),Z3613⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3879,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1346 u25 25) u59 59),(R Z2059 u103 103),Z2863⟩,⟨⟨(R Z601 u5 5),Z3975,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1481,Z2259,(R u122 Z3197 122)⟩,⟨⟨(R Z895 u114 114),Z4046,(R Z895 u114 114),(R Z895 u114 114)⟩,(R Z1610 u64 64),Z2399,Z3384⟩,⟨⟨(R u6 Z1073 6),Z4115,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1829,(R Z2699 u114 114),Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1089 70),Z4121,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1835,Z2742⟩,⟨⟨(R u1 Z379 1),Z3886,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1371 u89 89) u123 123),Z2132,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z625,Z3980,Z625,Z625⟩,Z1492,Z2265,(R Z3208 u125 125)⟩,⟨⟨Z902,Z4051,Z902,Z902⟩,Z1619,Z2420,Z3403⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3735,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1130 7),Z4142,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1875 u5 5),(R u50 Z2771 50)⟩,⟨⟨Z460,Z3920,Z460,Z460⟩,Z1388,(R (R Z2191 u41 41) u59 59),Z2911⟩,⟨⟨(R u70 Z670 70),Z3996,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1518,Z2317,Z3293⟩,⟨⟨Z945,Z4068,Z945,Z945⟩,(R u1 Z1647 1),Z2471,Z3505⟩⟩,⟨⟨⟨Z164,Z3783,Z164,Z164⟩,⟨Z1181,Z4164,Z1181,Z1181⟩,(R u70 Z1935 70),Z2808⟩,⟨⟨Z516,Z3945,Z516,Z516⟩,Z1410,Z2226,(R u122 Z3090 122)⟩,⟨⟨Z758,Z4016,Z758,Z758⟩,Z1539,Z2356,Z3310⟩,⟨⟨Z995,Z4086,Z995,Z995⟩,(R Z1742 u114 114),Z2594,Z3572⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3830,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1283,Z2011,Z2843⟩,⟨⟨Z563,Z3961,Z563,Z563⟩,Z1428,Z2242,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4033,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1575,Z2382,Z3341⟩,⟨⟨Z1039,Z4103,Z1039,Z1039⟩,(R Z1795 u103 103),Z2681,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1097 70),Z4127,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1842,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3902,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1375,(R (R Z2141 u41 41) u58 58),Z2891⟩,⟨⟨(R u6 Z638 6),Z3984,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1499,Z2269,Z3245⟩,⟨⟨Z913,Z4055,Z913,Z913⟩,Z1626,Z2435,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1146 71),Z4146,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1886,Z2783⟩,⟨⟨Z474,Z3930,Z474,Z474⟩,Z1392,(R Z2195 u59 59),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u70 Z677 70),Z4000,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1523,(R (R Z2327 u105 105) u125 125),Z3297⟩,⟨⟨Z951,Z4073,Z951,Z951⟩,(R u65 Z1673 65),Z2481,Z3512⟩⟩,⟨⟨⟨Z190,Z3789,Z190,Z190⟩,Z1194,(R u70 Z1944 70),Z2814⟩,⟨⟨(R Z526 u79 79),Z3949,(R Z526 u79 79),(R Z526 u79 79)⟩,Z1414,Z2230,(R u122 Z3094 122)⟩,⟨⟨Z784,Z4020,Z784,Z784⟩,Z1544,Z2360,Z3316⟩,⟨⟨Z1000,Z4090,Z1000,Z1000⟩,Z1746,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3578⟩⟩,⟨⟨⟨(R (R (R u71 (R Z314 u69 69) 71) u79 79) u103 103),Z3868,(R (R (R u71 (R Z314 u69 69) 71) u79 79) u103 103),(R (R (R u71 (R Z314 u69 69) 71) u79 79) u103 103)⟩,(R (R Z1294 u25 25) u58 58),Z2028,(R Z2853 u103 103)⟩,⟨⟨Z576,Z3967,Z576,Z576⟩,Z1468,Z2252,(R u61 Z3129 61)⟩,⟨⟨(R u50 Z860 50),Z4037,(R u50 Z860 50),(R u50 Z860 50)⟩,(R Z1585 u79 79),Z2386,Z3372⟩,⟨⟨Z1048,Z4108,Z1048,Z1048⟩,Z1810,Z2691,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3715,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1103 70),Z4131,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1848,Z2755⟩,⟨⟨Z431,Z3908,Z431,Z431⟩,Z1379,(R u122 Z2155 122),Z2900⟩,⟨⟨(R u6 Z650 6),Z3988,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1509,Z2275,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z926,Z4060,Z926,Z926⟩,Z1633,(R Z2456 u64 64),Z3436⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3762,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1153 71),Z4156,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1904 u69 69) u103 103),Z2794⟩,⟨⟨Z486,Z3935,Z486,Z486⟩,Z1402,(R (R Z2217 u105 105) u123 123),Z3052⟩,⟨⟨(R u7 Z695 7),Z4008,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1531,Z2332,Z3302⟩,⟨⟨(R Z977 u52 52),Z4077,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u50 Z1701 50),Z2485,Z3519⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3808,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1202,(R u70 Z1950 70),Z2824⟩,⟨⟨Z552,Z3953,Z552,Z552⟩,Z1418,Z2234,Z3098⟩,⟨⟨(R Z790 u79 79),Z4024,(R Z790 u79 79),(R Z790 u79 79)⟩,Z1561,Z2365,Z3320⟩,⟨⟨Z1004,Z4094,Z1004,Z1004⟩,Z1763,(R (R Z2641 u113 113) u123 123),Z3598⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3876,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1322,Z2049,(R Z2858 u103 103)⟩,⟨⟨Z580,Z3972,Z580,Z580⟩,(R Z1478 u125 125),Z2256,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z882,Z4043,Z882,Z882⟩,Z1595,Z2390,Z3378⟩,⟨⟨(R u6 Z1063 6),Z4112,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1825 u52 52),(R Z2695 u114 114),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3721,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z1120 7),Z4137,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1852,(R u50 Z2764 50)⟩,⟨⟨Z450,Z3914,Z450,Z450⟩,Z1384,(R Z2165 u105 105),Z2907⟩,⟨⟨(R u70 Z661 70),Z3992,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1513,(R Z2298 u41 41),(R Z3262 u123 123)⟩,⟨⟨Z935,Z4064,Z935,Z935⟩,Z1637,(R Z2461 u64 64),Z3456⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,⟨Z1163,Z4160,Z1163,Z1163⟩,(R u6 Z1920 6),(R Z2804 u114 114)⟩,⟨⟨Z496,Z3941,Z496,Z496⟩,Z1406,(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3076 u52 52) u58 58) u59 59) u188 188)⟩,⟨⟨Z739,Z4012,Z739,Z739⟩,Z1535,Z2340,Z3306⟩,⟨⟨Z990,Z4081,Z990,Z990⟩,Z1721,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3566⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3826,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1212,(R u7 Z1971 7),Z2836⟩,⟨⟨Z557,Z3957,Z557,Z557⟩,Z1422,Z2238,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4029,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1567,Z2377,Z3333⟩,⟨⟨Z1032,Z4099,Z1032,Z1032⟩,Z1775,(R (R Z2646 u113 113) u123 123),Z3614⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3881,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1347 u59 59),(R Z2060 u103 103),Z2869⟩,⟨⟨(R Z602 u5 5),Z3976,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1482,Z2260,Z3198⟩,⟨⟨(R Z896 u114 114),Z4047,(R Z896 u114 114),(R Z896 u114 114)⟩,(R Z1612 u64 64),Z2401,Z3385⟩,⟨⟨(R u6 Z1074 6),Z4117,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1830,Z2700,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1091 70),Z4122,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1837,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3897,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1372 u89 89) u123 123),Z2135,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R (R Z627 u69 69) u79 79),Z3981,(R (R Z627 u69 69) u79 79),(R (R Z627 u69 69) u79 79)⟩,Z1493,Z2266,Z3211⟩,⟨⟨Z905,Z4052,Z905,Z905⟩,Z1620,(R (R Z2430 u79 79) u103 103),Z3410⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3737,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u71 Z1139 71),Z4143,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1876 u5 5),Z2777⟩,⟨⟨Z463,Z3922,Z463,Z463⟩,Z1389,(R Z2192 u41 41),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u70 Z673 70),Z3997,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1519,(R (R Z2323 u105 105) u125 125),Z3294⟩,⟨⟨Z947,Z4069,Z947,Z947⟩,(R u1 Z1653 1),Z2473,Z3508⟩⟩,⟨⟨⟨Z187,Z3784,Z187,Z187⟩,⟨Z1190,Z4165,Z1190,Z1190⟩,(R u70 Z1938 70),Z2811⟩,⟨⟨(R Z521 u79 79),Z3946,(R Z521 u79 79),(R Z521 u79 79)⟩,Z1411,Z2227,(R u122 Z3091 122)⟩,⟨⟨Z760,Z4017,Z760,Z760⟩,Z1540,Z2357,Z3312⟩,⟨⟨Z996,Z4087,Z996,Z996⟩,(R Z1743 u114 114),Z2613,Z3574⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3854,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1291 u25 25) u58 58),Z2019,Z2845⟩,⟨⟨Z570,Z3962,Z570,Z570⟩,(R Z1449 u25 25),Z2243,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z845,Z4034,Z845,Z845⟩,Z1578,Z2383,Z3351⟩,⟨⟨Z1041,Z4104,Z1041,Z1041⟩,(R Z1797 u103 103),Z2682,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1099 70),Z4128,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1843,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3904,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1376,(R (R Z2142 u41 41) u58 58),Z2896⟩,⟨⟨(R u6 Z644 6),Z3985,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1500,Z2270,Z3246⟩,⟨⟨Z916,Z4057,Z916,Z916⟩,Z1627,Z2437,Z3432⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1148 71),Z4153,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1895,Z2787⟩,⟨⟨Z478,Z3932,Z478,Z478⟩,Z1393,(R (R Z2196 u41 41) u59 59),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u70 Z679 70),Z4004,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1528,(R (R Z2328 u105 105) u125 125),Z3298⟩,⟨⟨(R Z973 u52 52),Z4074,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1679 65),Z2482,Z3514⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3791,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1196,(R u70 Z1946 70),Z2815⟩,⟨⟨Z527,Z3950,Z527,Z527⟩,Z1415,Z2231,Z3095⟩,⟨⟨(R Z786 u79 79),Z4021,(R Z786 u79 79),(R Z786 u79 79)⟩,Z1547,Z2361,Z3317⟩,⟨⟨Z1001,Z4091,Z1001,Z1001⟩,Z1754,Z2626,Z3579⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3870,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1295 u58 58),Z2033,(R Z2855 u103 103)⟩,⟨⟨Z577,Z3968,Z577,Z577⟩,(R Z1475 u89 89),Z2253,Z3158⟩,⟨⟨(R u50 Z863 50),Z4038,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1587,Z2387,Z3373⟩,⟨⟨(R Z1051 u69 69),Z4109,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1820 u52 52),Z2692,Z3629⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3716,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1105,Z4132,Z1105,Z1105⟩,Z1849,(R u50 Z2758 50)⟩,⟨⟨Z437,Z3910,Z437,Z437⟩,Z1380,(R u122 Z2157 122),Z2902⟩,⟨⟨(R u6 Z651 6),Z3989,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1510,Z2276,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z929,Z4061,Z929,Z929⟩,Z1634,(R Z2458 u64 64),Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1155 71),Z4157,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1905,(R Z2800 u114 114)⟩,⟨⟨Z490,Z3936,Z490,Z490⟩,Z1403,(R (R Z2219 u105 105) u123 123),(R (R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u7 Z697 7),Z4009,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1532,Z2334,Z3303⟩,⟨⟨Z978,Z4078,Z978,Z978⟩,(R u50 Z1707 50),Z2486,Z3524⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3817,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1204,(R u70 Z1951 70),Z2832⟩,⟨⟨Z553,Z3954,Z553,Z553⟩,Z1419,Z2235,(R Z3103 u123 123)⟩,⟨⟨(R u1 Z795 1),Z4026,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1562,Z2367,Z3321⟩,⟨⟨(R Z1025 u5 5),Z4096,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1768,(R (R Z2642 u113 113) u123 123),Z3602⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3877,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1344 u25 25) u59 59),Z2051,Z2859⟩,⟨⟨Z587,Z3973,Z587,Z587⟩,(R (R Z1479 u89 89) u125 125),Z2257,(R u122 Z3195 122)⟩,⟨⟨Z892,Z4044,Z892,Z892⟩,Z1601,Z2392,Z3380⟩,⟨⟨(R u6 Z1069 6),Z4113,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1826,(R Z2696 u114 114),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3722,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u7 Z1122 7),Z4138,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1857,(R u50 Z2765 50)⟩,⟨⟨Z451,Z3916,Z451,Z451⟩,Z1385,Z2170,Z2908⟩,⟨⟨(R u70 Z664 70),Z3993,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1514,Z2304,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z937,Z4065,Z937,Z937⟩,Z1638,Z2464,Z3472⟩⟩,⟨⟨⟨Z161,Z3778,Z161,Z161⟩,⟨Z1172,Z4161,Z1172,Z1172⟩,(R u6 Z1921 6),(R Z2805 u114 114)⟩,⟨⟨Z503,Z3942,Z503,Z503⟩,Z1407,Z2223,(R (R (R (R Z3077 u52 52) u59 59) u64 64) u188 188)⟩,⟨⟨Z746,Z4013,Z746,Z746⟩,Z1536,Z2341,Z3307⟩,⟨⟨Z991,Z4082,Z991,Z991⟩,Z1724,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3568⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3827,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1213,(R u7 Z1973 7),Z2837⟩,⟨⟨Z559,Z3958,Z559,Z559⟩,Z1423,Z2239,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u65 Z821 65),Z4030,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1569,Z2379,Z3335⟩,⟨⟨Z1034,Z4100,Z1034,Z1034⟩,Z1780,Z2678,Z3615⟩⟩,⟨⟨⟨Z368,Z3883,Z368,Z368⟩,Z1354,(R Z2061 u103 103),Z2875⟩,⟨⟨Z612,Z3977,Z612,Z612⟩,Z1483,Z2261,(R u122 Z3201 122)⟩,⟨⟨(R Z897 u114 114),Z4048,(R Z897 u114 114),(R Z897 u114 114)⟩,(R Z1613 u64 64),Z2409,Z3386⟩,⟨⟨(R u6 Z1076 6),Z4118,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1831,(R Z2723 u49 49),Z3661⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
