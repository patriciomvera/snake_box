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
private def s1745840 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1564735) (lf 140754200363192) (lf 141841429446674)) (node (lf 10330428900450345598984) (lf 127008023044291) (lf 3522869) (lf 10330428900450345598984)) (node (lf 127005338443943) (lf 1531270608053633044) (lf 3506553) (lf 127005338443943)) (node (lf 103366442524836) (lf 8302034753247350751392) (lf 123159530176596) (lf 103366442524836))) (node (node (lf 1433759) (lf 11806208975238779568176) (lf 17249018081) (lf 1433759)) (node (lf 6375596055) (lf 8560262138234951729288) (lf 3162443) (lf 6375596055)) (node (lf 8560118005452542083208) (lf 118761685827734) (lf 116558433779736) (lf 8560118005452542083208)) (node (lf 101167352037526) (lf 127558852591782) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10182981059645553156114) (lf 5033730115) (lf 3514795) (lf 10182981059645553156114)) (node (lf 123708011454623) (lf 14027448523) (lf 3490145) (lf 123708011454623)) (node (lf 12819243183) (lf 136904298930329) (lf 100067638165556) (lf 12819243183)) (node (lf 66524279021593) (lf 7584211047) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 10256777044239291965458) (lf 116561655931074) (lf 3375385) (lf 10256777044239291965458)) (node (lf 3557105701) (lf 123709085573321) (lf 3408241) (lf 3557105701)) (node (lf 1080961229026328744) (lf 53332690001951) (lf 131953610063926) (lf 1080961229026328744)) (node (lf 136901614182553) (lf 202317723467824) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 13020446866) (lf 35738356211759) (lf 3113052) (lf 13020446866)) (node (lf 101715631349911) (lf 1035945575865442498) (lf 3473719) (lf 101715631349911)) (node (lf 819750800968704162) (lf 118761551593620) (lf 3391869) (lf 819750800968704162)) (node (lf 846777897163456660) (lf 9445746396616225063072) (lf 123159664394326) (lf 846777897163456660))) (node (node (lf 1543675923) (lf 106115691421857) (lf 141303956250849) (lf 1543675923)) (node (lf 14966579351) (lf 13826097355) (lf 3473749) (lf 14966579351)) (node (lf 352291) (lf 119311441764505) (lf 126454038577176) (lf 352291)) (node (lf 31339772813353) (lf 136904835915945) (lf 31339772813353) (lf 31339772813353))) (node (node (lf 99516339658901) (lf 111063963566275) (lf 3195149) (lf 99516339658901)) (node (lf 1008894837821505688) (lf 14966972615) (lf 3424613) (lf 1008894837821505688)) (node (lf 16040452263) (lf 53332555767837) (lf 117659824472116) (lf 16040452263)) (node (lf 136902151184567) (lf 62129856897071) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 100615985504407) (lf 47833655337027) (lf 3457315) (lf 100615985504407)) (node (lf 94569275629730) (lf 1008921229322191048) (lf 3506545) (lf 94569275629730)) (node (lf 434227) (lf 15101321423) (lf 1572928) (lf 434227)) (node (lf 532541) (lf 9445818464107210014928) (lf 532541) (lf 532541)))) (node (node (node (lf 13423018121) (lf 106115691372719) (lf 25502122044) (lf 13423018121)) (node (lf 6241624093) (lf 1477224663142154248) (lf 3440961) (lf 6241624093)) (node (lf 31339370061861) (lf 1540282755446358038) (lf 3506557) (lf 31339370061861)) (node (lf 11437260579666835947542) (lf 1892455) (lf 1884262) (lf 11437260579666835947542))) (node (node (lf 84672462880915) (lf 141300197744817) (lf 3162371) (lf 84672462880915)) (node (lf 53328528793625) (lf 13758980293) (lf 3424599) (lf 53328528793625)) (node (lf 15906250925) (lf 119311441666201) (lf 105564391079976) (lf 15906250925)) (node (lf 31339772715033) (lf 132506789159081) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 954848893111279762) (lf 5704818755) (lf 3211535) (lf 954848893111279762)) (node (lf 10699336765825203077155) (lf 1712209) (lf 3408231) (lf 10699336765825203077155)) (node (lf 35737416605737) (lf 123709890928845) (lf 131953475846196) (lf 35737416605737)) (node (lf 106115288703129) (lf 16175194319) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 118209782145171) (lf 56630687883331) (lf 3424553) (lf 118209782145171)) (node (lf 56628003266595) (lf 5704933443) (lf 3473779) (lf 56628003266595)) (node (lf 3691405331) (lf 1843297) (lf 116561655005256) (lf 3691405331)) (node (lf 4362575925) (lf 24830951474) (lf 4362575925) (lf 4362575925)))) (node (node (node (lf 1679517) (lf 12819292335) (lf 17248805055) (lf 1679517)) (node (lf 14832378013) (lf 128107132035271) (lf 3375433) (lf 14832378013)) (node (lf 128104447402149) (lf 119311441649815) (lf 98966247473176) (lf 128104447402149)) (node (lf 101717107859607) (lf 131407277777063) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 29139004497941) (lf 9445602264933595545760) (lf 3227907) (lf 29139004497941)) (node (lf 53330676293661) (lf 14832738501) (lf 3318163) (lf 53330676293661)) (node (lf 7449485359) (lf 119311307448473) (lf 1376296) (lf 7449485359)) (node (lf 35737953542169) (lf 24294309930) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 47830836387863) (lf 112713432342723) (lf 3178773) (lf 47830836387863)) (node (lf 2751766563) (lf 62128917192781) (lf 3391851) (lf 2751766563)) (node (lf 106114751783081) (lf 123160135041180) (lf 117659958689846) (lf 106114751783081)) (node (lf 136901614280857) (lf 1080995317645164718) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 1253401) (lf 127007083520195) (lf 3391797) (lf 1253401)) (node (lf 96218610196643) (lf 1744981) (lf 3375481) (lf 96218610196643)) (node (lf 11363464596172608782372) (lf 123710025179345) (lf 126457259802696) (lf 11363464596172608782372)) (node (lf 106115557138589) (lf 25233924152) (lf 106115557138589) (lf 106115557138589))))) (node (node (node (node (lf 1335443) (lf 4362592311) (lf 140754200232120) (lf 1335443)) (node (lf 10330428900450345582600) (lf 127008023109831) (lf 3359031) (lf 10330428900450345582600)) (node (lf 127005875314855) (lf 1531274456545656852) (lf 3187075) (lf 127005875314855)) (node (lf 103366442524820) (lf 9445746397716005191840) (lf 126458065109076) (lf 103366442524820))) (node (node (lf 1695903) (lf 11806208975238779568160) (lf 17249018049) (lf 1695903)) (node (lf 10805829783) (lf 8560262142083443769480) (lf 3195211) (lf 10805829783)) (node (lf 8560118009301034123400) (lf 122060220711062) (lf 117657945423896) (lf 8560118009301034123400)) (node (lf 104465886920854) (lf 1071984270166769830) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 99516071190675) (lf 13356277955) (lf 3547567) (lf 99516071190675)) (node (lf 106113677893785) (lf 14027448519) (lf 3514795) (lf 106113677893785)) (node (lf 16040468655) (lf 136903761928345) (lf 105565196386356) (lf 16040468655)) (node (lf 106115288719541) (lf 7584211023) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 87421443301523) (lf 116561924366530) (lf 3408153) (lf 87421443301523)) (node (lf 3557138469) (lf 132506252353743) (lf 3441009) (lf 3557138469)) (node (lf 1080969475564880044) (lf 123710025162959) (lf 109964048269376) (lf 1080969475564880044)) (node (lf 7084382990303170461848) (lf 132507192107241) (lf 7084382990303170461848) (lf 7084382990303170461848)))) (node (node (node (lf 40134926082057) (lf 35738356211743) (lf 3113020) (lf 40134926082057)) (node (lf 7969822186296669536392) (lf 40136939708425) (lf 3522871) (lf 7969822186296669536392)) (node (lf 1035923583082487970) (lf 120960574849172) (lf 3416479) (lf 1035923583082487970)) (node (lf 1499191) (lf 2916420) (lf 126458199326806) (lf 1499191))) (node (node (lf 5570207763) (lf 106115691389089) (lf 141303956250817) (lf 5570207763)) (node (lf 14966841503) (lf 5167996997) (lf 3490133) (lf 14966841503)) (node (lf 3288703013) (lf 123709622509769) (lf 131951596797976) (lf 3288703013)) (node (lf 31339772813337) (lf 128108608430249) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 117110136316053) (lf 1613893) (lf 3244301) (lf 117110136316053)) (node (lf 1008911880453079196) (lf 16040714439) (lf 3457381) (lf 1008911880453079196)) (node (lf 16040583343) (lf 6510321741) (lf 1474612) (lf 16040583343)) (node (lf 136901614297257) (lf 16175194343) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 118208171548823) (lf 47834058006599) (lf 3211559) (lf 118208171548823)) (node (lf 1368103) (lf 1080978823360118984) (lf 3359091) (lf 1368103)) (node (lf 3557187603) (lf 15101321375) (lf 123158187999296) (lf 3557187603)) (node (lf 499765) (lf 9445818464107210014896) (lf 499765) (lf 499765)))) (node (node (node (lf 13423149193) (lf 12953575607) (lf 25502122044) (lf 13423149193)) (node (lf 10537361557) (lf 1477224663142137864) (lf 3473729) (lf 10537361557)) (node (lf 26940786647049) (lf 1540278906820018198) (lf 3539325) (lf 26940786647049)) (node (lf 11437233557518980268054) (lf 196819964190790) (lf 1966192) (lf 11437233557518980268054))) (node (node (lf 1220629) (lf 141300197630113) (lf 3187075) (lf 1220629)) (node (lf 53330676293663) (lf 14027432133) (lf 3473751) (lf 53330676293663)) (node (lf 12684992677) (lf 136903762043033) (lf 109962437656616) (lf 12684992677)) (node (lf 66524279136297) (lf 136904835670185) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 1237015) (lf 5167980613) (lf 3244303) (lf 1237015)) (node (lf 11208532131) (lf 53331750412361) (lf 3424615) (lf 11208532131)) (node (lf 62126769446957) (lf 123709890928797) (lf 105565330604086) (lf 62126769446957)) (node (lf 136902151184565) (lf 16175194287) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 819742003801809042) (lf 56630687948871) (lf 3457321) (lf 819742003801809042)) (node (lf 56628540137507) (lf 5704933395) (lf 3506547) (lf 56628540137507)) (node (lf 417827) (lf 1585320401457348640) (lf 117661166649416) (lf 417827)) (node (lf 4362575917) (lf 2039929) (lf 4362575917) (lf 4362575917)))) (node (node (node (lf 1679533) (lf 12819292319) (lf 1958111) (lf 1679533)) (node (lf 12684861589) (lf 128107132035269) (lf 3408201) (lf 12684861589)) (node (lf 128105521160359) (lf 122609976533143) (lf 100065759117336) (lf 128105521160359)) (node (lf 105015642742935) (lf 130857454854342) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 46731190542357) (lf 9445602264933327044768) (lf 3416479) (lf 46731190542357)) (node (lf 53330676293657) (lf 8707854109071898132676) (lf 3375457) (lf 53330676293657)) (node (lf 4228243495) (lf 136903762026649) (lf 123156577386536) (lf 4228243495)) (node (lf 31339638497305) (lf 16108069068) (lf 31339638497305) (lf 31339638497305))) (node (node (lf 47832447000599) (lf 117111747289283) (lf 3227925) (lf 47832447000599)) (node (lf 3020202019) (lf 62128917192777) (lf 3457387) (lf 3020202019)) (node (lf 132504104607919) (lf 121510263619740) (lf 1490998) (lf 132504104607919)) (node (lf 106115288604825) (lf 1974385) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 13745439023113) (lf 118211393167559) (lf 3424565) (lf 13745439023113)) (node (lf 100616656707747) (lf 51132995625029) (lf 3408249) (lf 100616656707747)) (node (lf 11363464596172608782356) (lf 141302345490641) (lf 131954818023496) (lf 11363464596172608782356)) (node (lf 105565801316524) (lf 25233924152) (lf 105565801316524) (lf 105565801316524))))) (node (node (node (node (lf 1597587) (lf 4362592303) (lf 136904768684216) (lf 1597587)) (node (lf 88520954929301) (lf 963883583378350274) (lf 3408183) (lf 88520954929301)) (node (lf 127005875298467) (lf 120960776315076) (lf 3219847) (lf 127005875298467)) (node (lf 101167217803412) (lf 9445746397716005126304) (lf 131955623329876) (lf 101167217803412))) (node (node (lf 1695919) (lf 11806208975238511067168) (lf 17248952545) (lf 1695919)) (node (lf 12819112095) (lf 8560262142083443753096) (lf 3391829) (lf 12819112095)) (node (lf 8560118009301034107016) (lf 119311441764553) (lf 1245208) (lf 8560118009301034107016)) (node (lf 1515577) (lf 136905372803303) (lf 1515577) (lf 1515577))) (node (node (lf 99516339626131) (lf 13624713411) (lf 3383707) (lf 99516339626131)) (node (lf 123708011454617) (lf 14966989007) (lf 3375461) (lf 123708011454617)) (node (lf 12819226795) (lf 1810525) (lf 109963242962996) (lf 12819226795)) (node (lf 101717107974313) (lf 7584210991) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 100615582834835) (lf 116561924391109) (lf 3424537) (lf 100615582834835)) (node (lf 99517145063587) (lf 123709085556937) (lf 3457393) (lf 99517145063587)) (node (lf 1080969475564880040) (lf 15101321431) (lf 116561118134336) (lf 1080969475564880040)) (node (lf 1548349) (lf 132507192074449) (lf 1548349) (lf 1548349)))) (node (node (node (lf 110512261243017) (lf 4228309039) (lf 25502122044) (lf 110512261243017)) (node (lf 7969822190145161576584) (lf 1477224663142154308) (lf 3375425) (lf 7969822190145161576584)) (node (lf 1035927981531652258) (lf 1761367) (lf 3441021) (lf 1035927981531652258)) (node (lf 93694038668630720082395158) (lf 2916388) (lf 131955757547606) (lf 93694038668630720082395158))) (node (node (lf 10134659219) (lf 141300197744825) (lf 141303956119745) (lf 10134659219)) (node (lf 8191210140627843104918) (lf 6241755205) (lf 3359063) (lf 8191210140627843104918)) (node (lf 4094009381) (lf 136904298930391) (lf 98967321215016) (lf 4094009381)) (node (lf 35737953558569) (lf 136905372803273) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 117110136348821) (lf 4899512387) (lf 3260685) (lf 117110136348821)) (node (lf 1008911880453062808) (lf 16040845519) (lf 3506533) (lf 1008911880453062808)) (node (lf 35737416622121) (lf 6510321693) (lf 123157382692916) (lf 35737416622121)) (node (lf 136901614297241) (lf 132507192058063) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 118209782161559) (lf 56630687899719) (lf 3309863) (lf 118209782161559)) (node (lf 30239321546787) (lf 1080987069898670284) (lf 3391859) (lf 30239321546787)) (node (lf 450611) (lf 14967038159) (lf 126456722931776) (lf 450611)) (node (lf 499757) (lf 9445818464106941382832) (lf 499757) (lf 499757)))) (node (node (node (lf 147339658756124) (lf 12953575599) (lf 2105567) (lf 147339658756124)) (node (lf 12684861595) (lf 128106595147973) (lf 3522881) (lf 12684861595)) (node (lf 10920724719606218145828) (lf 1540282755446259734) (lf 3383707) (lf 10920724719606218145828)) (node (lf 11437260579666835849238) (lf 196819964190758) (lf 2031736) (lf 11437260579666835849238))) (node (node (lf 29138736029715) (lf 7121298999747529801888) (lf 3195139) (lf 29138736029715)) (node (lf 35736342732825) (lf 14832771277) (lf 3490135) (lf 35736342732825)) (node (lf 8707709976289488486564) (lf 136904298930389) (lf 116559507521576) (lf 8707709976289488486564)) (node (lf 66524279136281) (lf 1080992019110232232) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 30238247673875) (lf 5704851525) (lf 3260687) (lf 30238247673875)) (node (lf 11476983971) (lf 62128917192783) (lf 3457383) (lf 11476983971)) (node (lf 62126769446953) (lf 123160135106764) (lf 109963377180726) (lf 62126769446953)) (node (lf 101716973658265) (lf 16040911055) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 963857191877664914) (lf 113812943986883) (lf 3211569) (lf 963857191877664914)) (node (lf 56628540203047) (lf 5839151171) (lf 3539315) (lf 56628540203047)) (node (lf 417811) (lf 1585320401457250336) (lf 1638472) (lf 417811)) (node (lf 4362575901) (lf 3080313) (lf 4362575901) (lf 4362575901)))) (node (node (node (lf 13691617436) (lf 864796144030826654) (lf 140753462083774) (lf 13691617436)) (node (lf 14832345237) (lf 7969930299079227113608) (lf 3424585) (lf 14832345237)) (node (lf 128104447385737) (lf 122060287959238) (lf 105563317338136) (lf 128104447385737)) (node (lf 104465954168998) (lf 130857454854310) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 46732801155093) (lf 9445602263833815416992) (lf 3449251) (lf 46732801155093)) (node (lf 106113677910169) (lf 5436465223) (lf 3408225) (lf 106113677910169)) (node (lf 7449468967) (lf 136904298930377) (lf 126455112319016) (lf 7449468967)) (node (lf 66524279119913) (lf 16108069036) (lf 66524279119913) (lf 66524279119913))) (node (node (lf 47832446984211) (lf 117111747322053) (lf 3211543) (lf 47832446984211)) (node (lf 3557072931) (lf 114912858317001) (lf 3285391) (lf 3557072931)) (node (lf 106114751766697) (lf 1826911) (lf 123157516910646) (lf 106114751766697)) (node (lf 136902151184553) (lf 202317723713616) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 10330428900450345598996) (lf 127007486189767) (lf 3473717) (lf 10330428900450345598996)) (node (lf 127004935774371) (lf 1531274456545771588) (lf 3424633) (lf 127004935774371)) (node (lf 11363446580124630417428) (lf 141302345474209) (lf 117661971955796) (lf 11363446580124630417428)) (node (lf 105565801316508) (lf 136904835801273) (lf 105565801316508) (lf 105565801316508))))) (node (node (node (node (lf 1597603) (lf 4362592287) (lf 1153058409375531192) (lf 1597603)) (node (lf 119307280507029) (lf 1035941177416278210) (lf 3424567) (lf 119307280507029)) (node (lf 127005875364007) (lf 120960776315028) (lf 3375485) (lf 127005875364007)) (node (lf 103366241058964) (lf 9445746397715736690848) (lf 1753174) (lf 103366241058964))) (node (node (lf 13825851550) (lf 11806208974138999439392) (lf 17248821441) (lf 13825851550)) (node (lf 12819095703) (lf 1486230763086635074) (lf 3424597) (lf 12819095703)) (node (lf 1400875) (lf 136903762043093) (lf 123155503644696) (lf 1400875)) (node (lf 35737953558581) (lf 136904835915977) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 117110136283283) (lf 13624729795) (lf 3178765) (lf 117110136283283)) (node (lf 864779649745649816) (lf 16040730831) (lf 3391845) (lf 864779649745649816)) (node (lf 12819226791) (lf 6510321749) (lf 116560312827956) (lf 12819226791)) (node (lf 136901614297269) (lf 62129856897103) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 118207768879251) (lf 1630279) (lf 3490073) (lf 118207768879251)) (node (lf 99517413531813) (lf 132506252353737) (lf 3482023) (lf 99517413531813)) (node (lf 3691421747) (lf 123710025162911) (lf 117660629778496) (lf 3691421747)) (node (lf 4362575925) (lf 132507192074417) (lf 4362575925) (lf 4362575925)))) (node (node (node (lf 11275534473) (lf 4228309023) (lf 25502122044) (lf 11275534473)) (node (lf 7969822190145161560200) (lf 1477220814650114056) (lf 3408193) (lf 7969822190145161560200)) (node (lf 1384489) (lf 1540282755446358086) (lf 3473789) (lf 1384489)) (node (lf 11437260579666835947558) (lf 23891312676) (lf 1835104) (lf 11437260579666835947558))) (node (node (lf 10403094675) (lf 106115691323553) (lf 141303419248833) (lf 10403094675)) (node (lf 35736342749209) (lf 14027432139) (lf 3408215) (lf 35736342749209)) (node (lf 11879686309) (lf 136903762043081) (lf 100066832859176) (lf 11879686309)) (node (lf 35737953558553) (lf 136905372803241) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 810733705035423890) (lf 5167947843) (lf 3162383) (lf 810733705035423890)) (node (lf 2617548835) (lf 8781650092566125297862) (lf 3359079) (lf 2617548835)) (node (lf 62126769446959) (lf 12839366271999003951132) (lf 126455917625396) (lf 62126769446959)) (node (lf 106115288703145) (lf 132507192058031) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 100615985488019) (lf 47834057990211) (lf 3408169) (lf 100615985488019)) (node (lf 56628540153895) (lf 5839167571) (lf 3424627) (lf 56628540153895)) (node (lf 3691405347) (lf 14967038111) (lf 131954281152576) (lf 3691405347)) (node (lf 499741) (lf 679987) (lf 499741) (lf 499741)))) (node (node (node (lf 1417373) (lf 12953575583) (lf 2105535) (lf 1417373)) (node (lf 12684894365) (lf 119311039013063) (lf 3547567) (lf 12684894365)) (node (lf 10920724715757726105608) (lf 122610110881991) (lf 92369177608216) (lf 10920724715757726105608)) (node (lf 105015777091751) (lf 196819494158374) (lf 131956831289446) (lf 105015777091751))) (node (node (lf 46730922074131) (lf 9445602264933595545776) (lf 3219847) (lf 46730922074131)) (node (lf 53328528777241) (lf 15906513101) (lf 3277149) (lf 53328528777241)) (node (lf 3288719403) (lf 136903762026697) (lf 117659019165736) (lf 3288719403)) (node (lf 35737953542185) (lf 24294309962) (lf 35737953542185) (lf 35737953542185))) (node (node (lf 47830433718291) (lf 5704884293) (lf 3293455) (lf 47830433718291)) (node (lf 1351717) (lf 53331750395977) (lf 3539303) (lf 1351717)) (node (lf 11215908654132681343016) (lf 123160135106716) (lf 116560447045686) (lf 11215908654132681343016)) (node (lf 136901614280873) (lf 16040911023) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 963870386419851410) (lf 118210990497987) (lf 3375413) (lf 963870386419851410)) (node (lf 10847144907794660253730) (lf 5839151123) (lf 3252619) (lf 10847144907794660253730)) (node (lf 1482805) (lf 1585320401323032608) (lf 123158724870216) (lf 1482805)) (node (lf 106115557138605) (lf 25233924152) (lf 106115557138605) (lf 106115557138605)))) (node (node (node (lf 148439304618014) (lf 1581121) (lf 17249018097) (lf 148439304618014)) (node (lf 14832607389) (lf 8560226109437932765320) (lf 3490121) (lf 14832607389)) (node (lf 6789194545579406164104) (lf 122060287959190) (lf 109961363914776) (lf 6789194545579406164104)) (node (lf 104465954168982) (lf 1071984270166769830) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 10182836931263069331474) (lf 4765294659) (lf 3482023) (lf 10182836931263069331474)) (node (lf 123705863954585) (lf 6375989319) (lf 3440993) (lf 123705863954585)) (node (lf 11879702695) (lf 123709622395033) (lf 131952670539816) (lf 11879702695)) (node (lf 35737953443865) (lf 1957999) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 47832447049751) (lf 112163609419970) (lf 3277079) (lf 47832447049751)) (node (lf 3020234789) (lf 123709085573325) (lf 3375473) (lf 3020234789)) (node (lf 864788446912544936) (lf 53332690001999) (lf 126456051843126) (lf 864788446912544936)) (node (lf 136902151184537) (lf 202317723713584) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 10330428896601853558792) (lf 127008023060679) (lf 3506485) (lf 10330428896601853558792)) (node (lf 100617059377319) (lf 1531274456545771540) (lf 3449251) (lf 100617059377319)) (node (lf 103916265447573) (lf 9445746397716005191888) (lf 1736788) (lf 103916265447573)) (node (lf 105565801250972) (lf 140754200363224) (lf 105565801250972) (lf 105565801250972))))))
set_option maxRecDepth 65536 in
private def p1745840 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc822ccc0e50309 0x10f4286459b80da 0x7a2cfc4090b3b 0x141422845a188a2) (w 0x168e000801f086a 0xc72079c0f301ea 0x7c420545a584fe 0x16a626783928b4f)) (q (w 0x22d5c5150905 0xf041ca44318862 0x10de21b84488b5b 0x11462288449802a) (w 0x5ea2d4c4450b51 0x64223cc43b08f2 0x10fc26545af80b6 0x135627384d48b63))) (q (q (w 0x142c27d45b38912 0x52c01345b5898e 0xc9c18f414b8596 0x10841a084028b6f) (w 0x16ee12a838e8b73 0x5e2267c515099d 0x6822dec16903d6 0xd941c345bf838e)) (q (w 0x1002195c4270656 0x127a2e0c1d30856 0x724201449f8882 0x171621083fe8b87) (w 0x16c423e45c7865a 0x17260eb840488fb 0x12922e5c4230801 0x130c23f44a58a16)))) (q (q (q (w 0x132c27384a888ff 0x12aa180c3010b9b 0x110c24045cf8882 0x17461b2831e8903) (w 0x17422e9c1c3033d 0x74c20045d1865a 0x724109819e8bab 0x176619384028baf)) (q (w 0x14222edc3270809 0x77420045dd8a16 0x178621185df8752 0x1032239c43f08e5) (w 0x71c0cf45e383d2 0x179e1d985c88bcb 0x120e24185150919 0x119e28084c308cd))) (q (q (w 0x1762280c50b098d 0x74c20145e983a6 0x17b60e384028bd7 0x174a2f7c147004d) (w 0x9fc1cd45f18426 0x17d6081839c8be7 0x11ea2fbc59d094d 0x13fc23845f98b3a)) (q (w 0x17ee121828688e3 0xe4a2fec1e90815 0x133c26245ff84da 0x145628a84ac8c03) (w 0x682258c4ff0961 0x132c1c7460381d6 0x100221fc4a9087e 0x76420144a983b2))))) (q (q (q (q (w 0x181627d83f48997 0x3e409046078876 0x182e1e5839a8c13 0x232306c27d0735) (w 0xfb2307c1db018a 0xae413143cf879e 0xcbc19e85888c23 0x185608181228c27)) (q (w 0x7ee0fe801703f5 0x7f612282b104c5 0xe32122c5030941 0x173417e42b188fa) (w 0x1422250c2550716 0x1322303c4090c0e 0x18661c586178b3e 0xc3a30dc1f10819))) (q (q (w 0x10cc218461d84da 0x10ce12a838a8863 0x187e177803d05fd 0x5227ec59f09f9) (w 0x79c1114447888e 0x2cc10582248c43 0xf742d484de8167 0xc4a2d4c26d05b6)) (q (w 0x99c189462380b6 0x1146228801e8c4b 0x1f221ac5050869 0xfc2313c0b50072) (w 0x95c1c5462982da 0x18ae077839684af 0x18b602d82030321 0xa3a317c2f50861)))) (q (q (q (w 0xe2a318c24d04d2 0xb6c1f0425384a6 0x18d616d83dc8c67 0x1676208859d0991) (w 0x10f621e84c90719 0xc02221c4430929 0xe32180c43304aa 0xfe427d843b098e)) (q (w 0x131e17782fe892b 0xbf231bc1d70801 0x5541ef463985de 0x18f602d83108c77) (w 0xdca31fc0bb06e5 0xc4425684450976 0x13b2256c05b0176 0x18a4320c4af0a16))) (q (q (w 0x111427583f08c87 0x18cc22084e8888b 0x5e423e85ba8883 0x13fc26944e981c2) (w 0x121e27f848689a7 0x1012275c03d02f9 0xcbc1514645865e 0x132a323c27f074e)) (q (w 0x3841c644cb8666 0x110622084c08c93 0x5e2325c3c10725 0x177425e464d81c2) (w 0xdcc328c40d0c9f 0x13f627e83f68ca7 0x5e232ac04b011d 0x141a240c5130902)))))) (q (q (q (q (q (w 0x142420444cf899e 0x7ac206443b8876 0x130626184c08caf 0x5ea229c453003d) (w 0xa3223fc4ab08fe 0x1392255c26d05b6 0x124e24984e589ce 0xdda32cc4d50965)) (q (w 0xc0a32dc2db0176 0x125c245430384aa 0x143424381908917 0x127627f849c892f) (w 0x100a32ec42b0bd5 0x13fc232465f8846 0x198627f84c888cb 0x198e1ee843b09c1))) (q (q (w 0x129a2cfc59f094d 0x13241c544a789fe 0xf82264c4ff0496 0x10fc17e466582aa) (w 0xe4c300838a887f 0x165419b85748c03 0x5e623e81788ccf 0x18f2227c503089d)) (q (w 0x1922281c6290c82 0xc1a0bcc0e102f2 0x13b41f84629864e 0x19061d7863689db) (w 0x6b40b68203031d 0xade15b82e88cd3 0x6140c0809b00a1 0xb6c1e083dc8137)))) (q (q (q (w 0x19b620f83fe8cd7 0x672337c1050345 0x6c1de46718206 0x177427043bb8776) (w 0xf7c339c40b077b 0x19161d986448ceb 0x101233bc3af0801 0x142420546798766)) (q (w 0x10dc23a45098a16 0x20abc157002a 0x19cc1ee4435886a 0x11d61ae841c886f) (w 0x13ea227c44f003d 0x142c26c45098a12 0x11ee27f847a89b3 0xfe2339c00d011d))) (q (q (w 0x139c26d45098a12 0x2ec0dc822289b7 0xfbc31283a28cf7 0x6560ca819101d6) (w 0x189a1d1c3c10bfd 0x10e400046258372 0x10e622680148003 0x7a00ac44b0029)) (q (w 0x115c00f444b88aa 0x34623480d0803f 0xfc2226c4f107e1 0x13cc1f8445589de) (w 0xfc627a83f088af 0x12d2068c4e701a1 0x142c27644698986 0x115627f8454896b))))) (q (q (q (q (w 0x116a251c5050945 0x13dc000445b89ee 0x10e626e84388003 0x7a225c4dd0895) (w 0x120c110401f8972 0x80c0d680ef031e 0x6fc11344b982da 0x6b411044c38176)) (q (w 0x6dc32644dd8406 0xe9c20244e782d2 0x3a2277c33709db 0x13c60c281830266) (w 0x3842de4047808e 0x13d62fc840a89e7 0x11a27bc1eb09e6 0x1c40cf40478006))) (q (q (w 0xc2404e830489ff 0x149402d855a813b 0x6fc0d6851a8a0b 0x14bc0d78516835b) (w 0x34424441ad835a 0x3b406c81290326 0x2a403a40d182da 0x4a602d831481db)) (q (w 0xb6616c82d508a1 0xc5610181e90441 0xb1616282c90545 0x142e1b6836f004d) (w 0x139a0c7c16d031d 0x77c20144e783ce 0x12e60aa84b88b7b 0xcdc313c3a707fd)))) (q (q (q (w 0x19f622d80148c9b 0x100233fc33b0b79 0x6dc1104681874a 0x554261468382aa) (w 0x1a16036819e8987 0xc7a343c1550441 0xc9c1ff468980da 0x16f619985bc8d17)) (q (w 0xbc617882f30861 0x189a149c00b0525 0xcbc31342f38686 0x1a3e14180268d1b) (w 0xa32348c255051d 0xec041428d84ce 0x101e1d684068d27 0xdd234ac4d50899))) (q (q (w 0x10e425b469785a6 0x9ac148434f869e 0xd1c2bf426b85a6 0x7a405d82228523) (w 0x90c14a825e85a7 0x12de0f386828873 0x13b22d2c32f0b49 0xe9c2f944ed8686)) (q (w 0x1a6617a830e8d07 0x12122fcc5f902f5 0xc94182469b8bba 0xc2e019830a864b) (w 0x1a760df80bb0449 0x102a327c64f0811 0x7bc206469f83da 0xd2c20446a1869a))))))) (q (q (q (q (q (q (w 0x1a7e34f86a1088e 0x1a42351c5b10899 0xb242fd46918016 0x5ac0bd46a58642) (w 0x9a4189416b806a 0x4ec0c9426985ea 0x108c2de46a78322 0x1aa6193831c8b7b)) (q (w 0xe2a355c1c70339 0x82c22746a38d46 0x1382356c1910d4e 0x38421e46af8a02) (w 0x125e02d8496887b 0x121225cc1e90971 0x12d4242447988f2 0x1ace1af81288d63))) (q (q (w 0x168a35ac2430511 0xe5a138c27104e6 0x60a32cc3130cb2 0x38c1c646b78096) (w 0x1aee0f984128d73 0x2ec0f8865106ed 0x22c05180ca8ca3 0x55426e40cb811e)) (q (w 0x13d627a817a89bb 0x16ea35ec1e10805 0x10b42f545bb81c2 0x125235fc32d0bd7) (w 0x9b431146c181c2 0x1b1602f83108d87 0x64a363c1df0b71 0x90415346c98916)))) (q (q (q (w 0x101e21584068483 0x11fe01e847f0c3d 0x1a5a365c3af03c5 0x944000469786be) (w 0x1b3e1d484048d9b 0x642368c0a300ed 0x59c0d3820b00be 0xca6194830880bf)) (q (w 0x652369c34506fd 0x123a0cac4870962 0x51c08546d58bba 0x1b661a386388daf) (w 0x8ea301c0530c05 0x9b434846db8146 0x54406f81148d23 0x45619e83fe81bf))) (q (q (w 0x45236ec1f30815 0x16c03e4115875a 0xc4c15f83108dbf 0x8fe11f86988dc3) (w 0xdca34cc15308a1 0xe2a05cc0b90692 0xc121a4c3f70b6a 0x1b5c0cf45b5864e)) (q (w 0x72c20046d78342 0xac427346e3875e 0x1ad415242b181c2 0x12c18342a58546) (w 0x2340168076860f 0x12142d7408d811e 0x6a40bc46b5896a 0xf74357838a82f3))))) (q (q (q (q (w 0x88a372c2db04aa 0x46c0cf46e78daa 0xb404d411b8346 0x7cc11046e9830a) (w 0x1a660a786988dd7 0x1bb60f8816702f5 0x602377c5dd0b4d 0x102c1c681e501ae)) (q (w 0x1bce0e886b68de3 0x1bd601981e50305 0x186237bc0cf0719 0x64a37cc255068e) (w 0x34c04d46fb82ce 0x9cc35946fd8006 0xce4025867284e7 0x108c33f41d583aa))) (q (q (w 0x135e36484d68d67 0x1372364c1eb0815 0x7ac27a44dd83d2 0x1ba400186d689eb) (w 0x180c08b46d78136 0x11c623284710102 0x1b02301c60d004d 0x641ab41bd837a)) (q (w 0xa44204435586aa 0x18360a4802686af 0x52a360c00d0249 0xacc13146ff814e) (w 0xa24131c2a10546 0x11e623c85ae8e03 0x192a381c0ff0339 0xabc17646958d2a)))) (q (q (q (w 0x95430c47058582 0xa46148858e8e0f 0x1c262a883c10a9d 0xb4e0d7820305a5) (w 0x1802385c16d0a81 0xa9a300c25504da 0xb5409b85a10946 0x95c1ee83df04a2)) (q (w 0x139428686610c32 0x143c26d83b9076e 0xe7209bc3470812 0xcb418e42a7820e) (w 0x128e07e812085ab 0x18e2386c2eb06fd 0xe1a387c50d094e 0x5b425a4711818a))) (q (q (w 0xd441a9801c8e27 0xd4e016807286a3 0x6841d086ff0739 0xc8c19880728dff) (w 0xd1c2044323863a 0x1c5e36a85fc8e2b 0xe0c1c382b505d5 0x1ade04b86b6856b)) (q (w 0x67238cc27d073d 0x1012083c219020e 0x1c6e1d983370396 0x7e60fc81f70039) (w 0x1fa161c2c30509 0x70400583fb08ce 0x14400b80e880ff 0x714381409b8136)))))) (q (q (q (q (q (w 0x484097816281d3 0x25c063412f8246 0x7060aa867482c7 0x57a233c1c50ce1) (w 0x4c61f683e90262 0x2205ac0b50d25 0xf5438c43e98502 0x1c0e0ac811e8d27)) (q (w 0x13e184809d009d 0xa7a04ec6d5096d 0x12c19441fd83fa 0xca60738188853f) (w 0x7e225bc1750889 0x39425147198572 0x1c7615782488947 0x20231cc6390b0d))) (q (q (w 0x28605883730142 0x2c6106820f0b41 0x45a106c42f0e21 0x182a08bc0e1036e) (w 0x9b42bd420f874a 0x70c0c0442f8b2e 0xf040f486748af7 0xc5c142460b82aa)) (q (w 0x154c305852e862f 0xa5412182608c17 0x6400d81fe8487 0xa6c159826483ff) (w 0x996012821c84c3 0x158c2b683a30add 0x5b4351429b8ace 0x1c860fc81828e3f)))) (q (q (q (w 0x1c8e0f581e90a85 0xe1a388c4270e21 0x612115c22b045a 0x50409a41c5838a) (w 0x1b440454145828a 0x1c2a023c08f008e 0xb4004422d82d2 0x15bc10185608da3)) (q (w 0x155430e855e8e17 0x158421786228e4b 0x18f4294442f8a56 0xb2414345298b16) (w 0x18f607786688a57 0x157a21fc2ef087d 0xc1a334c56d0406 0xb6c2b847278676))) (q (q (w 0x28c15a47298b02 0x1cb60f481c08e57 0x1bc2397c2770011 0x1baa378c5010bba) (w 0x14c03e46eb82a2 0xaf615e839280fb 0x47a094c26d0251 0x1112398c1cf01ce)) (q (w 0x12dc218473382d2 0xce418342f185e2 0x3e607c8702896f 0xa7c25b87190de5) (w 0x1c662f1856a8e07 0x17f42b287150ad5 0xf4410e841c8e2b 0x3ca10ec023004a))))) (q (q (q (q (w 0x5e239ac2f706c2 0x18aa0bcc16d03d6 0x8d22d9c63d0b66 0x73c390473782ba) (w 0x9c034811a8e43 0x8c01083d88237 0xab6156838a87b3 0x25609980950039)) (q (w 0x14fa099c02304c9 0x165c2b785610c7a 0x14fe136869484cb 0x29c039c00500e5) (w 0x79c2744287850e 0xcec02344e982d2 0x18f2023c04b03b2 0x1cb42b2456f8906))) (q (q (w 0x95438f45978a6a 0x1c7e36884f08d2b 0x101239cc1d30cbd 0x24c028473b83c2) (w 0x7fc04a402f805e 0xbe0178183030a 0x1460d381ab0a39 0x18b2049c32d07fd)) (q (w 0x100204ac16d035e 0x120c04a41ff838e 0x1440d785188c5b 0xf40d584788e7b) (w 0x195c2fb861e88f3 0x18be17b862e8bef 0x159429080950aad 0x14a42af46578afa)))) (q (q (q (w 0xf2407883948a53 0x1b060ed86c081e3 0x111c2d080f10861 0xaac12040f18892) (w 0xaae16483168483 0x1cc2164c21f0e79 0x5a427a431782ba 0x11e60b3847889eb)) (q (w 0xe0a08dc0e90235 0x146a398c33f017e 0xd0c203473d8372 0xadc1f5440783be) (w 0x116401f42b787da 0x2e41b984310176 0x131c11f817502e6 0x12c422a84c10db2))) (q (q (w 0x178c2868511094e 0x43201fc34705de 0x2e60928121027e 0x49611e81410471) (w 0xd0c0bac3b30e75 0xfae0a783de847f 0xfb61a6834b0d31 0x89222cc36106e9)) (q (w 0x19020a7c209029e 0x5bc3664225883e 0x129c22a82fd02e2 0xbf62fc840c82df) (w 0x8ec11b80970191 0x3262f781a0812f 0xbb20d0c4330aed 0x8de15182a10566)))))))) (q (q (q (q (q (q (q (w 0x1a12176c0ff0245 0x32603681cd0192 0x15de0ee842b0ced 0x25e0ad8211012d) (w 0xd0435e83b507fd 0x16e60ec85b882b7 0xe6a2fcc2c90e79 0x19c21d0c3a10c1a)) (q (w 0x52c1ce460d8396 0xffa0a5c3a10bde 0xe721d0c37906f6 0x199209fc143027e) (w 0x16741c64143877a 0x19de0ec84ec8b3b 0x19c204dc09b09e1 0x19c608181cb0dfe))) (q (q (w 0x6c402d84d70c55 0xffa26bc26d01de 0x154a342c3370766 0x159c2b1853109ae) (w 0x1882366c56d0a3a 0x1af20c8c1910906 0x18b416944838676 0xcde19b85e68c43)) (q (w 0xfb2316c69b0129 0xdd41bb863306c2 0xb6c25e84e10d2e 0x4be081812e87db) (w 0xe7a340c41f0d01 0x18cc2a2439f8202 0x62235ec54d0aa2 0x82c07946d98096)))) (q (q (q (w 0xbdc1e383970b5e 0x188c13485ff07de 0x1b7a079c26d00b6 0x1a4a37fc0bb035e) (w 0x6842c041038206 0x15c41d185828343 0x14ea2b8c57d0b0a 0xe7a2c0c54d0c92)) (q (w 0x1abc319439f8756 0x7f638281fc8d5f 0x158a362c3610d89 0x17437047058866) (w 0xe52370c44f0862 0x17435340f581ea 0x5422380010dc2 0x1761e480f48003))) (q (q (w 0x18da07ac6b50acd 0x1b5420746e18752 0x161429a81e909ba 0xb44332440f8aae) (w 0x165c2c242d189ca 0x14cc330843289bb 0x14d62fe872d0a1a 0x154c28e816d01e9)) (q (w 0x1616364854081eb 0xc3a2cbc6c90a95 0x7c17a835f04de 0x3dc235846d086a) (w 0xcec35b808e803f 0xe1a047c04d03b2 0x1a7207bc2c7059a 0x1da0a6c14d040a))))) (q (q (q (q (w 0x482102c289000a 0x2403b80e501f6 0x94010820481f7 0xca400e4121821a) (w 0x30c159820583f2 0x3433982a30542 0x17bc11a426f83b6 0x9401081590246)) (q (w 0x8d40cd810c859b 0x10320cdc2cd0246 0x8d627d85dd0522 0x79411a83f50b29) (w 0x8d619c833f0686 0xb3614886070b29 0x76c04382350305 0xcfc1a182cc810f))) (q (q (w 0x56409142358672 0x1cdc00e430f8202 0xa84159832983f2 0x19cc13c80490546) (w 0x18c05380bd0012 0x76c00684a3010e 0x17cc03b40638756 0xa8c02182c70bea)) (q (w 0x18c013827d04de 0x76c00683ab061e 0x5740cd4063810e 0x1b4412c81f9003a) (w 0x3ec13d826282bb 0x1c0728609004e 0x1dc0ac82ec8337 0xa8413a8277004e)))) (q (q (q (w 0x2140cd86d102ba 0x3402580430092 0x10e031808703b6 0x3fc09080670e5d) (w 0x564360812301ca 0x9bc03181db001a 0x8bc20e4077810e 0x19408681230466)) (q (w 0x9d416580fb0006 0x1dc013827b058a 0x34021867304de 0x10e031808703b6) (w 0xb940ea85e70599 0x1a405c80e7003a 0x124011806b054a 0x2f4339800d00c6))) (q (q (w 0x196021808703b6 0x75403280070e01 0x10c011806b017a 0x10e0318087001a) (w 0xb9414e86110701 0x1de177858680cb 0x15fc03b829105fd 0x16541fa84fb094a)) (q (w 0x1c03282cc8173 0x29c19480a90766 0x96438e829c80cb 0x29c19480650da2) (w 0xca41dd82ba80cb 0x1c441aa40fb814e 0xa64144824701f6 0x19cc0248065052a)))))) (q (q (q (q (q (w 0x3401180bd0152 0xec4031808703b6 0x31416640658086 0x34032808d017b) (w 0x10c1d9808703b6 0x12dc15c872080cb 0x194046c04b0612 0x21c0464065810e)) (q (w 0x76c05e8672811b 0x23402183b3010e 0x10c1d980b8817b 0x23605e8033011a) (w 0x1c4410983690235 0x21c0218065011a 0x9c10883288173 0x23405c82e105ca))) (q (q (w 0x1a405e8049010a 0xc8a032c1db00ca 0x39407c802706da 0x12419482590da2) (w 0x21c0ed800d0ce6 0x90c036806b00ce 0x1a603287030086 0x72046c5990011)) (q (w 0x1c12c810d062e 0x3e2046c025011a 0x81412c800901ca 0x214061808d004e) (w 0x18c0ed800d00d2 0x194035806d00ce 0xb740fc818080d3 0x3e4013827b053a)))) (q (q (q (w 0xca2046c00901ca 0x2160ed8049010a 0x21433980c30409 0xa7438e808703b6) (w 0x34034808d04ee 0x1ac033808703b6 0xb04154406980ca 0x2161308249055e)) (q (w 0x76c02480c30ce5 0xc5c0a2810c8093 0x9640fc801d01ce 0x1c13b8085053a) (w 0x1c0c0318043001a 0x21c024806500da 0x9c1b6831c8093 0x234072824301f2))) (q (q (w 0x341dd80490012 0x1ac03383b103b6 0x21c02180650e06 0x172c166404380d2) (w 0x76c045860f0096 0xb32024c043001a 0x12c30780490766 0x10c00681db0116)) (q (w 0xea4338400d846a 0x1261d484008087 0x134c258848701e5 0x16dc295832080c7) (w 0xc24027802d000a 0x2a42fd86a8809f 0x1a942db40238046 0xd142da4065864e))))) (q (q (q (q (w 0x1a614686a880cf 0x1722011c02306a5 0x10a4049406b875e 0x21609f83ce80db) (w 0x148c2c4863f0acd 0x1de03b857e810f 0x15d2045c3cd0261 0x23603b857f0602)) (q (w 0x22a049c5050b0d 0x83c14282c3004a 0xcf431b806d0b82 0x961d2842907fe) (w 0x1072036c69b0815 0x4240a380850742 0x10a41d283cb073a 0x7fc31b8025000e))) (q (q (w 0xa44003c3a50852 0x22e2d58094804b 0x2ec02d808108c2 0x15a429c85870016) (w 0xfcc333855b0a4a 0x6940ec868b0b1e 0x94340841f0cda 0x89400383a50b82)) (q (w 0x1c7c00280ec804b 0x13c4016809a800b 0x940e38680805b 0x157404a8526804b) (w 0x34c016409b8ad6 0x2f635585e50173 0xdcc25e85dd0bc5 0x17042b480250176)))) (q (q (q (w 0x1a040ec8525074a 0xba400d815e8187 0x840988297056e 0x107410781330296) (w 0x170420f866d0796 0x75c0e38007074a 0x30c1ae80f38d02 0x184c34581a08187)) (q (w 0x1984260808b010e 0x1434283851106ba 0x1c6420f866d01e6 0x30c2b5855d0a4e) (w 0x9400383a50b82 0x9634081d9038e 0xa7c18382b906b1 0x31a043c33b011e))) (q (q (w 0xdfc1c3808b8132 0x3ce38b83148187 0x15fc12a82910c31 0x174c082802c81f3) (w 0x1a02016c1d30d56 0xbd425a40fb83ae 0x148434a851a8213 0x46e1628236821b)) (q (w 0x86410d8103004d 0x48637884fa8207 0xc7c1c380a3004d 0x22e045837e8247) (w 0x4c621283650839 0xdbc13f839f004d 0x11f42dd413f86da 0x3840d4816709d6))))))) (q (q (q (q (q (q (w 0x51e1148162828b 0x52e2c786f90ae9 0x63a0acc5050625 0x11220aec16d0d62) (w 0xf720afc435049e 0x68a0b1c3c7057a 0x102051c0a50146 0x63e04080830052)) (q (w 0x5820cdc36b004d 0x68e11c823d0282 0x220cdc3690335 0x46c18e4045808a) (w 0x756220865a8353 0x76e062833f0711 0x5e00d801706b5 0x1c32010c021012d))) (q (q (w 0x6615a80190132 0x25e2a284330a8d 0x2660aa83db0d79 0x159a037c06f0011) (w 0x8162a485370562 0x15fa018c0310011 0x14e42a58525028a 0xe3a0a2c55b0aea)) (q (w 0x18ac07081170516 0x11cc242850101de 0x164208bc48909aa 0x14e4292855b09ae) (w 0x152a107c3ef0aea 0x572108c5870bd2 0x6dc274415d8406 0x8a62a7856d0a7a)))) (q (q (q (w 0x67407680030215 0x135c2a440ed833e 0x14742738518845f 0x5a422b42338a2e) (w 0xb240288542846b 0xffc365840280a3 0x160c1148578846f 0xad400c80c68453)) (q (w 0x1c8c0e0852c847b 0x29415a41c18aa2 0xb1c04540a5847a 0x8fc0ad408b81ee) (w 0x554357864881ef 0x90e140839a847b 0x169c0f885f90901 0xcec0f086ce848f))) (q (q (w 0x15040dc85528493 0x119a028c0510a36 0x1aa118c6150462 0xcec39d406b864e) (w 0x32e02580ca849f 0x9661f4831b0cdd 0xa0c34480ab0191 0x962055c3330b36)) (q (w 0x1a242cd80ab09fe 0x1952055c1cd0666 0xccc183808706fa 0x4c02384cb03b2) (w 0x21e1df85fe808f 0x32620482fb0715 0x162c29b84b90acd 0x9860aa80f284b3))))) (q (q (q (q (w 0x154a12cc2590ab1 0x6b428e85310362 0x98e2078564835b 0x147a12cc2590b19) (w 0x1c94188861d00b6 0xc03a426f8a52 0x2603880088007 0x642038c30d04dd)) (q (w 0x6bc031407582ce 0x64610f825880c7 0xb52123c177048d 0xe9c13f81a906f6) (w 0x179c007868d0c8e 0x10840ad4259865e 0x9d620f86e284df 0x6742df80a70005))) (q (q (w 0x1b3a13bc1c7020a 0x10b40d4800f03ba 0x6a6197868d04fe 0x97a0e6c1cd09d9) (w 0x66c20e427b8572 0xa0e193865c8503 0xe4a142c6e70819 0x151209ec397027a)) (q (w 0xa2629985630562 0xe2c204824b00cd 0x1b6a033c5010bba 0x42c20e800307ce) (w 0x84c2eb819d01da 0xe9421581c90042 0x861d485f48007 0x3b619e83b30b89)))) (q (q (q (w 0x6415a81dd018d 0x100c2e283b502b6 0xcb42c340c78842 0x576077815c82b7) (w 0xd7420e83bf0729 0x113423484d500e2 0x156c077816d08ae 0x14ba038c39100ee)) (q (w 0x8b6116816d044a 0x15dc2b480950a49 0x145c36185328517 0x11a4245855b0516) (w 0x1c4116845707e2 0x72c29c407180ee 0x2f605e86d6845b 0x1922145c2750a71))) (q (q (w 0x152a146c733098a 0x43c03b828d017a 0xd0419e80710516 0x56c210832d066a) (w 0xf42bf40bd8722 0x11dc0bd828b8a4a 0x152c0b4873303ce 0x6940e381c90ad2)) (q (w 0xd042108071017a 0xcb419a8077067a 0xde4042407182b6 0xf2c140841d074a) (w 0x1c42c840858842 0x17341c54071810a 0x164a042c2550c72 0x13542d6407180e2)))))) (q (q (q (q (q (w 0x10741ae83110966 0x464069810b0292 0x179407580530dd2 0x108435581ff038e) (w 0xcb419a80770682 0x2f60ad839100e2 0x12d40a4c16d0ab5 0x13441d1857482f7)) (q (w 0xcf405e817b051b 0x56c196833500ee 0xe6414040bd80e2 0xa5619e857482f7) (w 0x179437481190171 0x2e635581ff038e 0x8e411d81f702c1 0x14d42b441198182))) (q (q (w 0xf54013811909ba 0xcd419e83bf07ae 0x1084370807107b6 0x24c188411987fa) (w 0x2e408c841d06ba 0xd04196807702b6 0x1a8a08cc421066a 0x175432b82550292)) (q (w 0x2e405e85910232 0xcd41a0832d00ee 0x46624282950842 0x4620a4c7050ac9) (w 0xcd419680770e26 0x1554219855682c3 0x2e419e816103ef 0x140421083350682)))) (q (q (q (w 0x1bd420840b98232 0xb42ab411983a6 0x10cc25a856502da 0x1b842ee85fd0a02) (w 0xcf419680770aea 0x2e425784210682 0xb605e8591066a 0x10040ce810702f5)) (q (w 0xa9c14040b98842 0x2f41df872c817b 0xff40e48569045a 0x2e603884210172) (w 0x149205ec10f0289 0x195a083c20308f2 0x18b4205406d80da 0x15a403681070a32))) (q (q (w 0x156c29c85df0e46 0x108405c806d817a 0xcd419e8341065a 0x164205cc02d02b6) (w 0x152c2ba81690a7e 0xcf4038802d0172 0x56c196833500ee 0x190c217858c805b)) (q (w 0x1dc38940718ac2 0x12bc19683350173 0xcf4257850103ee 0x140421940bd866a) (w 0xa3c03d8300820f 0x9b418981070936 0x155c2aa851b04aa 0x1dc146807080f7))))) (q (q (q (q (w 0xcb419a8341067a 0x2f403d816d096a 0xd0419e833500ee 0x1a542af4071865a) (w 0xcf403885790b06 0x1c6196833500ee 0x1ee13680930625 0x16bc2bb81b10a65)) (q (w 0x155404a816d0ac6 0x1214257807b0a3e 0x1c42c880b900ee 0xd0419e802d0402) (w 0x1c62ad832d066a 0x177428085fd0291 0xe2c12a857480f7 0x15c42fe850d0cc2))) (q (q (w 0x9d403d84d10536 0x16443488538812b 0x9541c584cd093e 0x2542bf85250aea) (w 0xcb419a833d0682 0x1c601680710426 0x5a40f381b908fd 0x25628f85630a8a)) (q (w 0x1c619680710b0d 0xcf41a0810d0a3d 0x2e6196833500ee 0x15f42a4803d0601) (w 0x108405c806d0ae6 0xcd403b833d0682 0x152a036c071065a 0x15a429c80b98562)))) (q (q (q (w 0x9c1ea8021017b 0x1b410982190436 0x1a1a036c071005a 0x164c03d8539091e) (w 0x1b840d680f503d2 0x804038806d000e 0xd0419e8077005a 0x1ee210832d066a)) (q (w 0x23207ac16d0b5d 0x71c13b84f10066 0xcb419a834100f6 0x1b419e84210dc2) (w 0xcd4046407180e2 0x167203dc33d065a 0x35c16f8385068a 0x6140f2814703f2))) (q (q (w 0xd0403d80330306 0x85c013806d03a6 0xb403882150336 0x2742d3402d8842) (w 0xb8c115865e80db 0x85c013819b005a 0x13dc2a54071842a 0xb42108403034a)) (q (w 0x17141d4853880f7 0x152a03dc07b005a 0x1c240e0408d82d2 0x72c05e409d8a86) (w 0x13dc29c40bd8b86 0x100a04ec09d020f 0x2f6210802d017a 0x100c0d281070a95))))))))) (q (q (q (q (q (q (q (q (w 0x436076802d0842 0x14e42b481170c79 0x43405e85750ab6 0x107409980a4822f) (w 0x169c031850c814b 0x164c2ba85690a4a 0x2941b2855b0b0e 0x1ec08b83af01ee)) (q (w 0x108401685c5017a 0x14b207bc54b021a 0x15042a28519045e 0x188c3158516822f) (w 0x13cc299413384da 0x11a426a84770266 0x83c11a844d088a 0x4cc0bc85368267))) (q (q (w 0x1c409881170ab6 0x3dc36381dd076a 0x171405e808d00f6 0x10840168403034a) (w 0x1c603d8591021a 0x55429780f50a2d 0x121c22182650442 0x17f40f4850d0a26)) (q (w 0x182a046c5690322 0x19a438585690406 0x29c061408d811a 0x107416a831f0532) (w 0x29e210802d06ca 0x16e405381a50119 0x100c0eb8115074e 0x1c42f585ed0b8a)))) (q (q (q (w 0x161a053c421005a 0x14e41c8815d041e 0x2f60b683910d9a 0x1c2c982610a71) (w 0x75c0d280bd0b22 0x29c2f585b90806 0x108401680710bda 0x1c401685eb0ad2)) (q (w 0x108401685ed0ab6 0x1c14340f580e2 0xb54052821d063e 0x29c07a8365083a) (w 0x1c42f585b90bda 0x48a038c02d0842 0xd941e983d107ca 0xb2c1ec80c6814b))) (q (q (w 0x171c052836505aa 0x29e210802d00e2 0xf542e8872b004d 0x2941b280a707ae) (w 0x108401680710b8e 0x10f41c9853c814f 0x7ac208850d09a6 0x22406186bf0a96)) (q (w 0xa641bf8387068a 0xefc1ec82d504ce 0x1c4052840306ca 0x171c1d38421005a) (w 0xb418f80a701da 0x17b4046408986ca 0x3b40d2809d0b72 0x108420181150c4e))))) (q (q (q (q (w 0x432046c089005a 0x236016808d0bd6 0xf640ee808b018d 0x106c046826f076a) (w 0xb420185c500e2 0x252045c07b0842 0xd44114857f0c02 0x42c06a80d3026a)) (q (w 0x8dc0fd82050146 0xe1c05f80c1068a 0xf941f3802706fe 0xf4c1e883af07c6) (w 0x106c2e2807b0116 0x1c41df802d0842 0x164203dc08d0112 0x234044855b017a))) (q (q (w 0x6942f685b90bd6 0x1084016840303ae 0x49c1dc408980f6 0x92c184817f026a) (w 0x136c1c6838b01ae 0x22e286850f0cc2 0x104404ac1e90ad1 0xacc182408b8116)) (q (w 0x27600e835106fe 0x6c04582eb0da5 0x164a00cc019013a 0x6426e85690a6a) (w 0xf540b2819b0776 0x75c044800707ae 0x23403d85eb0806 0xb42108071077e)))) (q (q (q (w 0x7412d8008800f 0x50408f80e701ca 0xc22004c0ff01d2 0x661a9807304be) (w 0xf84095813902ad 0x133c325401b87ba 0xf042c8401d8812 0x1c62c983a7005b)) (q (w 0x32a016c02d0b25 0x1ce0ec833b011e 0x143c27286330ae9 0x554009807306ae) (w 0x22616d814280f7 0x1ec29281d50ae9 0x63a03dc56902aa 0x11942ee86dd0cfa))) (q (q (w 0x2ec00584e309c2 0x149416d8665037e 0xd1c03985690aea 0x1ec148834d0696) (w 0x14e403dc1770026 0x1c41d4858f0117 0x8f42a5408d805a 0x14e4047c5690512)) (q (w 0x15ac158854c813b 0x164c046809d0a76 0x1c01683a900e2 0x9dc002841c811b) (w 0x13da002c2130be2 0x108c00240a38376 0x2c424b400583a6 0xbdc31784350d3e)))))) (q (q (q (q (q (w 0x11d2052c16d05ea 0x29435a85030402 0x24c0d8816d01a2 0x84418680050ab6) (w 0x163c05180f90a96 0xea403c85930786 0x161df8423000e 0x149437c86b30afd)) (q (w 0x14052c0070b1e 0x1c42ba808d005a 0x1601683a90a72 0x1552038c1d30b95) (w 0x80c29785850112 0x88424980988113 0x22429c815500da 0x1a0c05581a50e46))) (q (q (w 0x7640f083bf005a 0x14ea036c593000e 0x784036854d0562 0x14c2036c00703b2) (w 0x1c036856b011e 0x1a0c0f081d90b26 0xc22036c3bf005a 0x90c341862904f6)) (q (w 0xc9c0168005077e 0x121c24883148113 0x554101816d031a 0x14c2046c5390ab6) (w 0x78c046856b00f6 0x66404486d101fa 0x1b42c981a500a6 0xe740758683000e)))) (q (q (q (w 0xb400283bf0486 0x14c20a85b680a7 0x682029c0050d16 0x164c01682590116) (w 0x75c029800700da 0x1c02982910c2e 0x226148861680f7 0x9fc197811b0b49)) (q (w 0x140078581013a 0x1ec044802d0b26 0x236036800700a6 0x1942047c13f0b49) (w 0x52c29085650e52 0x23404780970342 0xb42c983bf0112 0x1c029829100da))) (q (q (w 0x52c131405380f6 0x67c056868f0202 0x11406684170522 0x176c37e802f0062) (w 0xaac199832d073a 0xe6c18c86830486 0x14c0028401077e 0xa2c27a402f805a)) (q (w 0x105c2a5819f00a2 0x176c01780050802 0xe6c18c833300a6 0x10140168005077e) (w 0x172c017c00500a6 0x74c0a24031800a 0x140e481a903ba 0xb4017803103be))))) (q (q (q (q (w 0xc4211868a8063 0x152a017c005005e 0x14e400280a300e2 0xb42f08575014a) (w 0xc4045809c8063 0xefc01680210b26 0xef42d340218b1e 0x11c29c854b0cca)) (q (w 0x163c2ba82db0492 0x11e3108524808b 0x161c2c78569008a 0xbc01080770ab6) (w 0x1460188593005a 0x2bc0b880410dbd 0x111c22d844f0d5a 0x5602d81af002a))) (q (q (w 0x163c020c0470ab5 0x11e01885690042 0x11414884a10afd 0x840288569008e) (w 0x15d42c9802d0062 0x119a010c02f0b0e 0x130c11940318206 0x198423d84430b02)) (q (w 0x17942cb850d0a26 0x9e4082806f03d2 0xe6c1ce82a70c06 0x140e68593043e) (w 0x1160168021077e 0x106428782d1059d 0x13bc200871503fa 0x9c13e8693032e)))) (q (q (q (w 0x3c02282190436 0xb400283bf039a 0x3e2c9821f0042 0x26c26183150a35) (w 0x143428984870886 0x55410f840903d2 0x6b42c98291008b 0x164a023c21f001e)) (q (w 0x7cc2614045808a 0x11942438443002a 0x124200ac50d0a26 0x113c10580b3032a) (w 0x5420581f3088e 0xd2c2ad85250126 0x157200ac155069a 0x6b42c9815501e6))) (q (q (w 0x52028c21f001e 0x1141df83c50786 0x13bc0f1817700a2 0x140d6804705f2) (w 0x84017802d0b26 0x2e2007c00f043e 0x3c010802d0cee 0x17dc292400f8a72)) (q (w 0xbcc2a582910afe 0x15a421180710c9a 0x56010802d000a 0x40c306400f801e) (w 0x11411f8040808b 0x84007858f002a 0x161a002c005005a 0x160038005005e))))))) (q (q (q (q (q (q (w 0x3e02c80570b45 0x1aa419080a90031 0x6fc0404015864e 0x4ec37540198176) (w 0x117c224844b01be 0x18415f82d708ba 0xa3c14983730052 0x2d400c80830142)) (q (w 0x11bc247849b097a 0x6fc05d800b08c6 0xa62ee86c88043 0x9a409482730e69) (w 0x16ac28a86fb0c46 0xb6136805b0356 0x1d2014c0290c09 0xd9c398402f834e))) (q (q (w 0x7e412e83088083 0x11619c804b0de6 0x832023c00d0a71 0x492028c2e706ca) (w 0xd8c172802703f2 0x7441c1804103b6 0x5c0d14027818a 0x11c0d9855a802f)) (q (w 0x13ea023c4fd0083 0x11403b83f70e26 0x11a020c0410ab6 0x11602087030522) (w 0x10406282e50655 0x5c0134047808a 0xcc4381800d03a2 0x11c0fc8427018a)))) (q (q (q (w 0x142006c041008a 0x114020800d0662 0x3bc02d8658801b 0xf241f5401784da) (w 0x106048834e804f 0x16d4019807d00c9 0x10e400a40458c52 0x8c03240158572)) (q (w 0x164c00286348047 0x7c42b440478b1e 0x19140d281dd05fa 0x187c17f858707de) (w 0xc0a028c03d0b3e 0xf402885750b3e 0xd7c0a78452807b 0x12b40b7844306c2))) (q (q (w 0x156c2868513035e 0x1dc2c380310812 0x8942c982f9065e 0xecc2e585690176) (w 0x179c19e858f03ae 0xf42a587070aea 0x36c02e82708063 0x714078855b02b2)) (q (w 0x35c01980370076 0xe3412b84c704a2 0x129c25884d30716 0xd7c1b080790cc2) (w 0x1aec0fa82d8806f 0x14341bb80270826 0xd8401b84bf09c6 0xc42c8803f0176))))) (q (q (q (q (w 0x172c11285690b26 0xcbc2c7858700ee 0x15d41d985e7067a 0x152c0eb82f90e0e) (w 0xbe407c4031807a 0x8fc2ba4037800e 0xc60188525006e 0xde2c980050b51)) (q (w 0x164419a803b8b1e 0x12420186410b0e 0xcdc2ba81d70bb2 0x7201ec0310afe) (w 0x15fc19b857504da 0x10ec1f6401d8062 0x163c19b85750176 0x742c882490a4a))) (q (q (w 0x762c980310afe 0x7401fc4230ad1 0x107c0038587007a 0x27c0c4401d807a) (w 0x1c9c08e82b906b2 0x1494039829f0096 0x108c2b4864f0cb6 0x1c2ed85930b1e)) (q (w 0x15d401e801d00d6 0xc42bf81d7066e 0x15d43338678803b 0x19ac2c7403d87e6) (w 0x1682024c593000e 0xe40af820b02c6 0x156c376816b0cf6 0x5d438d81a50a4a)))) (q (q (q (w 0x1242ba8667007a 0xe341c5802701ba 0x134c27284430d72 0x143c289866108f6) (w 0x15a40f8861b0a1a 0xfcc00384230b1e 0x742a580310afe 0xb4c2ad40278b26)) (q (w 0x164c32d85750e36 0x144426082490a4a 0x164420485130886 0xfc018857f004e) (w 0xe6003858e804f 0x163a013c41f004e 0x156c2c383350c42 0x1b8c34583ff0ad2))) (q (q (w 0x120c29283af0aee 0x126018857f004e 0x1bec01a86f7003d 0x18c37f805f0d4e) (w 0x198423284870962 0x24c32d8167097e 0x72c2c785690ab6 0x161c19a81a503ba)) (q (w 0x43c34583ff0802 0x120c292801d0a96 0x1a142ba80490b26 0x7e018857f004e) (w 0x13c02281cb0029 0x120c34283270bb2 0xdc2c340158752 0x12fc2328015006b)))))) (q (q (q (q (q (w 0x152c0dc865b0176 0x16440248593003a 0x1a142ba801f0752 0x15fc01384830a4a) (w 0xec2c340158062 0x542b481dd0bb2 0x1a142ba804906e2 0x1644018857f004e)) (q (w 0x5601c801f0752 0x108c28785a70ad1 0x16d4125838b0b62 0x114200ec015068a) (w 0x198425886b904e6 0xb641e383dc803f 0x138c11381530d32 0x824105801f0922))) (q (q (w 0x1e42ad8093005e 0x7c40dc80bb0b0e 0xf437783ec803f 0xd3405d801f0396) (w 0x164c21185690696 0x742c38015083e 0x18bc223401f8072 0x143407180dd08aa)) (q (w 0x169c1a5834d048e 0x156c0b38079002a 0x742c38039007e 0x7600f85910086) (w 0x15a405d86f107d9 0x3ec2c981d70846 0xe41d485db0b0e 0x742a581d7007a)))) (q (q (q (w 0x18cc22c8698803f 0xb6c25f84e30d2e 0x15a42c980bb00c6 0xd2c1a68423044a) (w 0x16442ad8039002a 0x152c0eb803d003e 0x8c3144027803a 0x9c2c380238b6a)) (q (w 0x1e400a8345003e 0x7e00e854b066e 0x1334285849f00d1 0x13416d838b0012) (w 0x18a403285930496 0x541a2806b0b6a 0xd40eb803d066e 0x440eb803d003e))) (q (q (w 0x742a58079066e 0x2620f85910072 0x8c430a8141025d 0x2407d83a908ce) (w 0x75c19b8011003e 0x2603c801d0a96 0x15a42ad86210b0d 0xea42ef80430d16)) (q (w 0x1142008c0090072 0x82410586dd0d2e 0xb401785070976 0xd342c380930176) (w 0x15dc34585690696 0xe403c8015075e 0x156c00486850aea 0x114200ec0110b22))))) (q (q (q (q (w 0xdd40a7862506c2 0x118435c82ad0d2e 0xb426284bb091a 0x156c0d580790a0a) (w 0x6a00fc0bb05b6 0x59c36f817d016e 0x12ac125830b0356 0x11dc2308499055a)) (q (w 0xb400f84c509be 0x164c16d80230b0e 0xd14087855b003a 0x164401c8079002a) (w 0x2434285750022 0x176401a401b8a96 0x6c0e586e3003b 0x2434285750072))) (q (q (w 0x7200dc0110b22 0x164400d81d70c82 0x2434285750022 0xebc00240098072) (w 0x460048525049e 0x161c27184c90b69 0xd1400885a90c6a 0x16440f0803d002a)) (q (w 0x93c1d785930492 0x2601c80090a4a 0x2400a80070521 0x462b782d28013) (w 0x12a40ff85250ab6 0x1c2c780090a72 0x560128591083e 0x149413684cb0b0d)))) (q (q (q (w 0x2429c80110b66 0x164420f80070b1e 0x541d68575004a 0x95438785e28023) (w 0x132c2bf82910b0e 0x15d4003841f00e6 0x2400a83ad0026 0x21c20e40138ad2)) (q (w 0x14341ae820109a6 0x7a42f18653050a 0x4f406c800e8037 0x11c400c826b0c62) (w 0x6fc232849d09a6 0x3e136800b0176 0x1a5c103815108a1 0x12fc1118227029a))) (q (q (w 0xd2c1a6800f0922 0x2ec0df81e90036 0x178c2ee8020801f 0xc9c2bf829104aa) (w 0x4c292800f0b0e 0x442ad85ed038e 0x15a400a83ad0aea 0x1c2c780090a72)) (q (w 0x3e0128591083e 0x173c28781190605 0x9541c584cd0b62 0x1c141857f0522) (w 0x3c03883ad0aea 0x83c00b855a8023 0x1e400885870006 0x164400380090a72)))))))) (q (q (q (q (q (w 0x1c41d68575004a 0xa440424003801e 0x149435984cb0afe 0x1c41d685750006) (w 0xe20f8007001e 0x152c070843f0b0d 0xa4400485390006 0x1acc2bf8255000e)) (q (w 0x3e2de84070aea 0x14e400780a30a49 0x3e001854b0012 0xc2a58009020d) (w 0x152c0078569036e 0xe00485390006 0x19242d8850f0d91 0x902007c0090a72))) (q (q (w 0xe2c13583b7048a 0x198424e84d9088e 0x13840f781ed0696 0x161c21b866309c6) (w 0x149416d80470016 0xfcc33f86670bb2 0x1c2c780090a72 0x108c00180050b26)) (q (w 0x3c2a5873903a6 0x44408980a08017 0xd0c1c683df0a4a 0x198423284e50982) (w 0x143428785110aea 0xa441ab86e5026e 0x14e439c800b0afe 0x164c003858f0012)))) (q (q (q (w 0x3c2a58003000a 0x161c01986fe8017 0x19c292855b030e 0xd5c0ec81c701ae) (w 0x11942ee86f1071a 0x138c27081e50cc2 0x15a40aa863b0cea 0x14007854b0016)) (q (w 0x1c2c780090a72 0x1b62001c0030b26 0x324020400583a2 0x140420482ad096a) (w 0xa42ca40078bba 0xfd2004c54b0006 0x16540d2800b8242 0x1254007c0090006))) (q (q (w 0x4606b80030b2a 0x440c081e50815 0xfe427d85dd0386 0x460018595001e) (w 0x4e00183f70b29 0x1c128817305e1 0x4b4156834f088e 0xd241c684090122)) (q (w 0x177428084f90816 0x165400783f709f6 0x4a003c3710006 0xac03f4013801e) (w 0x5c429284b500aa 0x9342a58431053e 0x16541c581bd0496 0x156a00ac5010006))))) (q (q (q (w 0x2c2ca40118022 0x36400a400b8006 0xa4200ac539088e 0x10241258345064a) (w 0x13ec28085dd0716 0x14940da800707f6 0x62c0018595001a 0x7b400a400d8022)) (q (w 0xe341298291039e 0x15d4204800b0816 0x13ec2ee86a10a02 0x34003858f0026) (w 0x7b4284400b8022 0x461a584fc801b 0x1b14350800d0001 0x34223816d0c5e))) (q (q (w 0x4240c980cf0d42 0x15ec049855b02da 0xa440f280d7000a 0x1024205838d0022) (w 0x17742d58515001e 0xfd427d84f90a02 0x1c00585870b1e 0x25400480030b2a)) (w 0xc2ca800f0a12 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1745840 : (runProg 5 (evenMask 217) (s1745840,get4 s1745840 0) p1745840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  intro h44 h45 h50 h52 h58 h59 h61 h63 h64 h114 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3921 u45 45) u109 109)
  have u66 := (R (R Z3922 u45 45) u109 109)
  have u3 := (R (R Z3961 u45 45) u109 109)
  have u67 := (R (R Z3962 u45 45) u109 109)
  have u8 := (R (R Z3997 u45 45) u109 109)
  have u72 := (R (R Z3998 u45 45) u109 109)
  have u29 := (R (R (R Z4081 u45 45) u93 93) u109 109)
  have u53 := (R (R (R Z4135 u45 45) u109 109) u117 117)
  have u62 := (R (R (R Z4138 u45 45) u109 109) u126 126)
  have u49 := (R u57 (R u53 (R u50 Z2493 50) 53) 57)
  have u54 := (R u62 (R u53 (R u50 Z2758 50) 53) 62)
  have good : Claims4 f s1745840 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1534,(R (R Z3100 u122 122) u123 123),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z552 u44 44),Z1786,Z3570,(R Z552 u44 44)⟩,⟨Z931,(R (R Z2141 u44 44) u58 58),Z3863,Z931⟩,⟨(R (R Z1317 u89 89) u122 122),Z2483,Z4115,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1609 u64 64),(R u127 Z3296 127),(R u71 Z311 71)⟩,⟨(R u7 Z704 7),Z1849,Z3661,(R u7 Z704 7)⟩,⟨Z1001,(R (R Z2220 u105 105) u123 123),Z4021,Z1001⟩,⟨(R (R Z1372 u89 89) u123 123),(R (R Z2644 u113 113) u123 123),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R Z446 u2 2),(R u1 Z1647 1),Z3337,(R Z446 u2 2)⟩,⟨Z775,(R u71 Z1988 71),Z3762,Z775⟩,⟨(R u71 Z1144 71),Z2268,Z4048,(R u71 Z1144 71)⟩,⟨Z1395,(R u53 Z2807 53),Z1395,Z1395⟩⟩,⟨⟨(R Z500 u3 3),(R (R Z1743 u66 66) u114 114),Z3432,(R Z500 u3 3)⟩,⟨(R u50 Z860 50),Z2042,Z3827,(R u50 Z860 50)⟩,⟨(R Z1212 u72 72),Z2389,Z4073,(R Z1212 u72 72)⟩,⟨Z1421,(R (R (R Z2885 u52 52) u54 54) u64 64),Z1421,Z1421⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1539,(R (R u62 (R (R (R Z3179 u54 54) u58 58) u61 61) 62) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z559,(R Z1798 u67 67),Z3577,Z559⟩,⟨(R Z945 u67 67),(R (R Z2167 u105 105) u122 122),Z3874,(R Z945 u67 67)⟩,⟨(R Z1321 u122 122),Z2487,Z4124,(R Z1321 u122 122)⟩⟩,⟨⟨(R u1 Z370 1),Z1616,Z3307,(R u1 Z370 1)⟩,⟨(R u71 Z730 71),(R (R (R Z1902 u69 69) u109 109) u117 117),Z3712,(R u71 Z730 71)⟩,⟨(R u53 (R u29 Z1022 29) 53),Z2253,Z4026,(R u53 (R u29 Z1022 29) 53)⟩,⟨Z1377,Z2682,Z1377,Z1377⟩⟩,⟨⟨Z459,(R (R Z1687 u105 105) u113 113),Z3373,Z459⟩,⟨(R Z787 u72 72),(R u71 Z2002 71),Z3778,(R Z787 u72 72)⟩,⟨(R u71 Z1155 71),Z2342,Z4053,(R u71 Z1155 71)⟩,⟨Z1408,Z2813,Z1408,Z1408⟩⟩,⟨⟨Z506,Z1748,Z3483,Z506⟩,⟨(R (R Z894 u66 66) u114 114),(R Z2059 u72 72),Z3831,(R (R Z894 u66 66) u114 114)⟩,⟨(R u57 (R u29 Z1223 29) 57),(R u127 Z2416 127),(R (R Z4093 u45 45) u109 109),(R u57 (R u29 Z1223 29) 57)⟩,⟨(R u62 (R u29 Z1485 29) 62),Z2906,(R u62 (R u29 Z1485 29) 62),(R u62 (R u29 Z1485 29) 62)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1565,(R u62 (R (R (R Z3183 u54 54) u58 58) u61 61) 62),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z653 6),(R (R Z1824 u44 44) u52 52),Z3616,(R u6 Z653 6)⟩,⟨Z962,(R (R Z2193 u44 44) u59 59),Z3878,Z962⟩,⟨(R Z1345 u59 59),Z2594,(R (R Z4134 u45 45) u109 109),(R Z1345 u59 59)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1622,Z3317,(R (R Z417 u89 89) u105 105)⟩,⟨Z746,(R u70 Z1938 70),Z3719,Z746⟩,⟨(R u70 Z1099 70),Z2258,Z4035,(R u70 Z1099 70)⟩,⟨Z1383,Z2692,Z1383,Z1383⟩⟩,⟨⟨(R Z469 u66 66),(R u50 Z1701 50),Z3384,(R Z469 u66 66)⟩,⟨(R Z814 u49 49),Z2011,Z3786,(R Z814 u49 49)⟩,⟨Z1174,Z2366,Z4059,Z1174⟩,⟨Z1413,(R u127 Z2840 127),Z1413,Z1413⟩⟩,⟨⟨Z516,Z1760,Z3510,Z516⟩,⟨Z911,(R u57 Z2072 57),Z3839,Z911⟩,⟨(R u57 Z1232 57),Z2435,Z4102,(R u57 Z1232 57)⟩,⟨(R u62 Z1494 62),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),(R u62 Z1494 62),(R u62 Z1494 62)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u127 Z1578 127),(R u127 Z3247 127),(R u70 Z278 70)⟩,⟨(R u70 Z674 70),Z1831,Z3652,(R u70 Z674 70)⟩,⟨Z981,Z2205,Z4016,Z981⟩,⟨Z1356,Z2627,Z1356,Z1356⟩⟩,⟨⟨Z433,Z1636,Z3321,Z433⟩,⟨Z755,(R u70 Z1949 70),Z3756,Z755⟩,⟨(R u7 Z1120 7),Z2264,(R (R Z4039 u45 45) u109 109),(R u7 Z1120 7)⟩,⟨Z1387,(R (R (R u53 (R Z2722 u49 49) 53) u54 54) u61 61),Z1387,Z1387⟩⟩,⟨⟨Z481,Z1720,Z3412,Z481⟩,⟨(R u50 Z849 50),Z2025,Z3803,(R u50 Z849 50)⟩,⟨Z1194,(R (R Z2379 u109 109) u126 126),Z4067,Z1194⟩,⟨Z1417,(R Z2855 u117 117),Z1417,Z1417⟩⟩,⟨⟨Z527,Z1775,Z3564,Z527⟩,⟨Z925,Z2117,Z3858,Z925⟩,⟨(R Z1291 u58 58),Z2466,Z4107,(R Z1291 u58 58)⟩,⟨Z1519,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z1519,Z1519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u29 Z1535 29),(R (R Z3101 u122 122) u123 123),(R u65 Z31 65)⟩,⟨(R Z553 u44 44),Z1789,Z3572,(R Z553 u44 44)⟩,⟨Z933,(R (R Z2143 u44 44) u58 58),Z3866,Z933⟩,⟨(R (R Z1318 u89 89) u122 122),Z2484,Z4117,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1610 u64 64),(R u127 Z3297 127),(R u71 Z312 71)⟩,⟨(R u71 Z717 71),Z1850,Z3663,(R u71 Z717 71)⟩,⟨Z1002,(R (R Z2222 u105 105) u123 123),Z4022,Z1002⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z2645 u123 123),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z450,(R u65 Z1670 65),Z3339,Z450⟩,⟨Z777,(R u71 Z1991 71),Z3763,Z777⟩,⟨(R u71 Z1146 71),Z2269,Z4050,(R u71 Z1146 71)⟩,⟨Z1402,(R u53 Z2809 53),Z1402,Z1402⟩⟩,⟨⟨Z501,(R (R Z1744 u66 66) u114 114),Z3433,Z501⟩,⟨(R u50 Z863 50),Z2045,Z3828,(R u50 Z863 50)⟩,⟨(R Z1213 u72 72),Z2413,Z4090,(R Z1213 u72 72)⟩,⟨Z1422,Z2886,Z1422,Z1422⟩⟩⟩,⟨⟨⟨Z161,Z1540,(R (R u62 (R (R (R Z3180 u54 54) u58 58) u61 61) 62) u64 64),Z161⟩,⟨Z577,Z1803,Z3579,Z577⟩,⟨(R Z947 u67 67),(R (R Z2168 u105 105) u122 122),Z3875,(R Z947 u67 67)⟩,⟨Z1322,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u54 54) u58 58),Z4126,Z1322⟩⟩,⟨⟨(R u1 Z377 1),Z1619,Z3308,(R u1 Z377 1)⟩,⟨(R u71 Z732 71),(R u6 Z1912 6),Z3713,(R u71 Z732 71)⟩,⟨(R u6 Z1069 6),Z2254,Z4028,(R u6 Z1069 6)⟩,⟨Z1378,Z2683,Z1378,Z1378⟩⟩,⟨⟨Z463,Z1693,Z3375,Z463⟩,⟨(R Z789 u72 72),(R u71 Z2003 71),Z3780,(R Z789 u72 72)⟩,⟨(R u71 Z1156 71),(R u62 Z2343 62),(R (R Z4054 u45 45) u109 109),(R u71 Z1156 71)⟩,⟨Z1410,(R u127 Z2837 127),Z1410,Z1410⟩⟩,⟨⟨Z507,Z1751,Z3500,Z507⟩,⟨Z898,(R Z2060 u72 72),Z3833,Z898⟩,⟨(R u57 Z1226 57),(R u127 Z2418 127),Z4094,(R u57 Z1226 57)⟩,⟨(R u62 (R u29 Z1488 29) 62),Z2907,(R u62 (R u29 Z1488 29) 62),(R u62 (R u29 Z1488 29) 62)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u127 Z1567 127),(R (R u62 (R (R Z3184 u54 54) u58 58) 62) u64 64),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z664 70),(R (R Z1825 u44 44) u52 52),Z3617,(R u70 Z664 70)⟩,⟨Z963,(R (R Z2194 u44 44) u59 59),Z3879,Z963⟩,⟨(R Z1346 u59 59),(R (R (R Z2615 u49 49) u52 52) u59 59),(R (R Z4136 u45 45) u109 109),(R Z1346 u59 59)⟩⟩,⟨⟨Z421,Z1633,Z3318,Z421⟩,⟨Z749,(R u70 Z1944 70),Z3721,Z749⟩,⟨(R u70 Z1100 70),Z2259,Z4036,(R u70 Z1100 70)⟩,⟨Z1384,Z2693,Z1384,Z1384⟩⟩,⟨⟨Z474,(R u50 Z1705 50),Z3385,Z474⟩,⟨(R u65 Z821 65),Z2016,Z3787,(R u65 Z821 65)⟩,⟨Z1178,Z2368,Z4064,Z1178⟩,⟨Z1414,(R u127 Z2841 127),Z1414,Z1414⟩⟩,⟨⟨(R Z521 u67 67),Z1763,Z3512,(R Z521 u67 67)⟩,⟨Z913,(R u57 Z2074 57),Z3840,Z913⟩,⟨(R u57 (R u29 Z1234 29) 57),(R (R Z2458 u44 44) u64 64),Z4103,(R u57 (R u29 Z1234 29) 57)⟩,⟨(R u62 Z1496 62),Z3052,(R u62 Z1496 62),(R u62 Z1496 62)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u127 Z1579 127),(R u127 (R u125 Z3251 125) 127),(R u70 Z279 70)⟩,⟨(R u70 Z676 70),Z1837,Z3653,(R u70 Z676 70)⟩,⟨Z986,Z2214,Z4017,Z986⟩,⟨Z1365,(R (R Z2641 u113 113) u123 123),Z1365,Z1365⟩⟩,⟨⟨Z434,Z1638,Z3331,Z434⟩,⟨Z758,Z1952,Z3758,Z758⟩,⟨(R u7 Z1127 7),Z2265,Z4040,(R u7 Z1127 7)⟩,⟨Z1389,(R (R (R Z2800 u114 114) u117 117) u126 126),Z1389,Z1389⟩⟩,⟨⟨Z484,Z1724,Z3415,Z484⟩,⟨(R u50 Z852 50),Z2028,Z3806,(R u50 Z852 50)⟩,⟨Z1198,(R (R Z2380 u109 109) u126 126),(R (R Z4068 u45 45) u109 109),Z1198⟩,⟨Z1418,Z2859,Z1418,Z1418⟩⟩,⟨⟨Z529,Z1777,Z3566,Z529⟩,⟨Z926,Z2122,Z3859,Z926⟩,⟨(R Z1292 u58 58),Z2469,Z4109,(R Z1292 u58 58)⟩,⟨(R (R Z1529 u93 93) u126 126),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R (R Z1529 u93 93) u126 126),(R (R Z1529 u93 93) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u29 Z1536 29),(R (R Z3102 u122 122) u123 123),(R u65 Z32 65)⟩,⟨Z554,(R Z1794 u67 67),Z3574,Z554⟩,⟨Z939,(R (R Z2164 u105 105) u122 122),Z3868,Z939⟩,⟨(R (R Z1319 u89 89) u122 122),Z2485,Z4119,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1612 u64 64),(R u127 Z3298 127),(R u71 Z313 71)⟩,⟨(R u71 Z720 71),Z1851,Z3708,(R u71 Z720 71)⟩,⟨Z1003,Z2251,(R (R Z4023 u45 45) u109 109),Z1003⟩,⟨Z1375,Z2678,Z1375,Z1375⟩⟩,⟨⟨Z453,(R u65 Z1673 65),Z3341,Z453⟩,⟨Z784,(R u71 Z1993 71),Z3775,Z784⟩,⟨(R u71 Z1150 71),Z2329,Z4051,(R u71 Z1150 71)⟩,⟨Z1403,(R u53 Z2810 53),Z1403,Z1403⟩⟩,⟨⟨Z503,(R (R Z1745 u66 66) u114 114),Z3434,Z503⟩,⟨Z873,Z2048,Z3829,Z873⟩,⟨(R Z1214 u72 72),(R u127 Z2414 127),Z4091,(R Z1214 u72 72)⟩,⟨Z1481,Z2891,Z1481,Z1481⟩⟩⟩,⟨⟨⟨Z187,(R u29 Z1545 29),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z187⟩,⟨Z578,(R (R Z1820 u44 44) u52 52),Z3614,Z578⟩,⟨(R Z950 u67 67),Z2170,Z3876,(R Z950 u67 67)⟩,⟨Z1343,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u54 54) u58 58),Z4128,Z1343⟩⟩,⟨⟨(R u65 Z396 65),Z1620,Z3309,(R u65 Z396 65)⟩,⟨Z735,(R u6 Z1923 6),Z3716,Z735⟩,⟨(R u6 Z1074 6),Z2255,Z4032,(R u6 Z1074 6)⟩,⟨Z1380,Z2690,Z1380,Z1380⟩⟩,⟨⟨Z466,(R u50 Z1696 50),Z3376,Z466⟩,⟨(R Z791 u72 72),(R u71 Z2004 71),Z3782,(R Z791 u72 72)⟩,⟨Z1168,(R u62 Z2345 62),Z4055,Z1168⟩,⟨Z1411,Z2838,Z1411,Z1411⟩⟩,⟨⟨Z510,Z1754,Z3505,Z510⟩,⟨Z900,(R Z2061 u72 72),Z3835,Z900⟩,⟨(R u57 (R u29 Z1229 29) 57),(R u127 Z2425 127),Z4096,(R u57 (R u29 Z1229 29) 57)⟩,⟨(R u62 (R u29 Z1490 29) 62),Z2910,(R u62 (R u29 Z1490 29) 62),(R u62 (R u29 Z1490 29) 62)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u127 Z1569 127),(R u127 (R u125 Z3240 125) 127),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z667 70),Z1828,Z3619,(R u70 Z667 70)⟩,⟨(R Z973 u52 52),(R (R Z2195 u44 44) u59 59),Z3881,(R Z973 u52 52)⟩,⟨(R Z1347 u59 59),(R (R (R Z2616 u49 49) u52 52) u59 59),(R (R Z4137 u45 45) u109 109),(R Z1347 u59 59)⟩⟩,⟨⟨Z424,Z1634,Z3319,Z424⟩,⟨Z751,(R u70 Z1946 70),Z3722,Z751⟩,⟨Z1105,Z2261,Z4037,Z1105⟩,⟨Z1385,(R Z2696 u114 114),Z1385,Z1385⟩⟩,⟨⟨Z477,(R u50 Z1707 50),Z3386,Z477⟩,⟨(R u65 Z830 65),Z2019,Z3789,(R u65 Z830 65)⟩,⟨Z1181,(R (R Z2376 u109 109) u126 126),Z4065,Z1181⟩,⟨Z1415,(R u127 Z2849 127),Z1415,Z1415⟩⟩,⟨⟨(R Z522 u67 67),Z1773,Z3546,(R Z522 u67 67)⟩,⟨Z916,(R u57 Z2078 57),Z3841,Z916⟩,⟨(R u57 (R u29 Z1235 29) 57),(R (R Z2460 u44 44) u64 64),(R (R Z4104 u45 45) u109 109),(R u57 (R u29 Z1235 29) 57)⟩,⟨(R u62 Z1497 62),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u62 Z1497 62),(R u62 Z1497 62)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1581 u93 93),(R u127 (R Z3262 u123 123) 127),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z677 70),Z1847,Z3654,(R u70 Z677 70)⟩,⟨Z993,(R (R Z2217 u105 105) u123 123),Z4019,Z993⟩,⟨(R (R Z1370 u89 89) u123 123),(R (R Z2642 u113 113) u123 123),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z437,Z1639,Z3333,Z437⟩,⟨Z771,(R u7 Z1965 7),Z3759,Z771⟩,⟨(R u7 Z1129 7),Z2266,Z4042,(R u7 Z1129 7)⟩,⟨Z1390,(R (R (R Z2801 u114 114) u117 117) u126 126),Z1390,Z1390⟩⟩,⟨⟨Z490,Z1730,Z3424,Z490⟩,⟨(R u50 Z854 50),Z2038,Z3823,(R u50 Z854 50)⟩,⟨Z1200,Z2382,Z4069,Z1200⟩,⟨Z1419,(R (R (R Z2880 u52 52) u54 54) u64 64),Z1419,Z1419⟩⟩,⟨⟨(R Z550 u44 44),Z1778,Z3568,(R Z550 u44 44)⟩,⟨Z928,(R (R Z2138 u44 44) u58 58),Z3860,Z928⟩,⟨(R Z1293 u58 58),Z2477,Z4113,(R Z1293 u58 58)⟩,⟨(R (R Z1530 u93 93) u126 126),Z3098,(R (R Z1530 u93 93) u126 126),(R (R Z1530 u93 93) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u29 Z1537 29),(R Z3103 u123 123),(R u65 Z33 65)⟩,⟨Z557,(R Z1795 u67 67),Z3575,Z557⟩,⟨Z942,(R (R Z2166 u105 105) u122 122),Z3873,Z942⟩,⟨(R (R Z1320 u89 89) u122 122),Z2486,(R (R Z4123 u45 45) u109 109),(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1613 u64 64),(R u127 Z3300 127),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z729 71),(R (R Z1874 u5 5) u45 45),Z3710,(R u71 Z729 71)⟩,⟨Z1004,Z2252,Z4024,Z1004⟩,⟨Z1376,Z2681,Z1376,Z1376⟩⟩,⟨⟨Z457,(R u65 Z1679 65),Z3372,Z457⟩,⟨(R Z786 u72 72),(R u71 Z1994 71),Z3776,(R Z786 u72 72)⟩,⟨(R u71 Z1153 71),(R u62 Z2341 62),Z4052,(R u71 Z1153 71)⟩,⟨Z1405,Z2812,Z1405,Z1405⟩⟩,⟨⟨Z504,Z1746,Z3437,Z504⟩,⟨Z882,Z2054,Z3830,Z882⟩,⟨(R u57 Z1220 57),Z2415,Z4092,(R u57 Z1220 57)⟩,⟨(R u29 Z1482 29),Z2892,(R u29 Z1482 29),(R u29 Z1482 29)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u29 Z1546 29),(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z579,(R (R Z1823 u44 44) u52 52),Z3615,Z579⟩,⟨Z951,(R (R Z2191 u44 44) u59 59),Z3877,Z951⟩,⟨(R Z1344 u59 59),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),(R (R Z4132 u45 45) u109 109),(R Z1344 u59 59)⟩⟩,⟨⟨(R u65 Z399 65),Z1621,Z3310,(R u65 Z399 65)⟩,⟨Z745,(R u70 Z1935 70),Z3718,Z745⟩,⟨(R u70 Z1095 70),Z2257,Z4033,(R u70 Z1095 70)⟩,⟨Z1381,Z2691,Z1381,Z1381⟩⟩,⟨⟨(R Z468 u66 66),(R u50 Z1699 50),Z3382,(R Z468 u66 66)⟩,⟨(R u1 Z795 1),Z2005,Z3784,(R u1 Z795 1)⟩,⟨Z1172,(R Z2351 u45 45),Z4057,Z1172⟩,⟨Z1412,Z2839,Z1412,Z1412⟩⟩,⟨⟨Z512,Z1757,Z3509,Z512⟩,⟨Z907,(R u57 Z2067 57),Z3837,Z907⟩,⟨(R u57 Z1231 57),(R u127 Z2427 127),Z4098,(R u57 Z1231 57)⟩,⟨(R u62 (R u29 Z1491 29) 62),(R u57 Z2928 57),(R u62 (R u29 Z1491 29) 62),(R u62 (R u29 Z1491 29) 62)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u127 Z1570 127),(R u127 (R u125 Z3241 125) 127),(R u70 Z277 70)⟩,⟨(R u70 Z673 70),Z1830,Z3620,(R u70 Z673 70)⟩,⟨(R Z975 u52 52),Z2201,Z4015,(R Z975 u52 52)⟩,⟨Z1353,(R (R (R Z2618 u49 49) u52 52) u59 59),Z4154,Z1353⟩⟩,⟨⟨Z425,Z1635,Z3320,Z425⟩,⟨Z752,(R u70 Z1947 70),Z3746,Z752⟩,⟨(R u7 Z1113 7),Z2263,Z4038,(R u7 Z1113 7)⟩,⟨Z1386,(R (R (R u53 (R Z2721 u49 49) 53) u54 54) u61 61),Z1386,Z1386⟩⟩,⟨⟨Z478,(R u50 Z1710 50),Z3388,Z478⟩,⟨Z845,Z2022,Z3792,Z845⟩,⟨(R Z1184 u8 8),(R (R Z2378 u109 109) u126 126),Z4066,(R Z1184 u8 8)⟩,⟨Z1416,(R u127 Z2850 127),Z1416,Z1416⟩⟩,⟨⟨(R Z526 u67 67),Z1774,Z3563,(R Z526 u67 67)⟩,⟨(R Z921 u3 3),(R u57 Z2080 57),Z3854,(R Z921 u3 3)⟩,⟨Z1269,(R (R Z2461 u44 44) u64 64),Z4105,Z1269⟩,⟨Z1518,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z1518,Z1518⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1587,(R u127 Z3295 127),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z679 70),Z1848,Z3658,(R u70 Z679 70)⟩,⟨Z998,(R (R Z2219 u105 105) u123 123),Z4020,Z998⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z2643 u113 113),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R Z442 u2 2),(R u1 Z1644 1),Z3335,(R Z442 u2 2)⟩,⟨Z772,(R u7 Z1976 7),Z3760,Z772⟩,⟨(R u71 Z1142 71),Z2267,Z4044,(R u71 Z1142 71)⟩,⟨Z1392,Z2806,Z1392,Z1392⟩⟩,⟨⟨Z493,(R (R Z1742 u66 66) u114 114),Z3427,Z493⟩,⟨(R u50 Z858 50),Z2039,Z3826,(R u50 Z858 50)⟩,⟨(R Z1210 u72 72),Z2387,Z4071,(R Z1210 u72 72)⟩,⟨Z1420,(R (R (R Z2881 u52 52) u54 54) u64 64),Z1420,Z1420⟩⟩,⟨⟨(R Z551 u44 44),Z1780,Z3569,(R Z551 u44 44)⟩,⟨Z929,(R (R Z2140 u44 44) u58 58),Z3861,Z929⟩,⟨Z1307,Z2482,(R (R Z4114 u45 45) u109 109),Z1307⟩,⟨(R (R Z1531 u93 93) u126 126),(R (R Z3099 u122 122) u123 123),(R (R Z1531 u93 93) u126 126),(R (R Z1531 u93 93) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1745840 ok1745840)
