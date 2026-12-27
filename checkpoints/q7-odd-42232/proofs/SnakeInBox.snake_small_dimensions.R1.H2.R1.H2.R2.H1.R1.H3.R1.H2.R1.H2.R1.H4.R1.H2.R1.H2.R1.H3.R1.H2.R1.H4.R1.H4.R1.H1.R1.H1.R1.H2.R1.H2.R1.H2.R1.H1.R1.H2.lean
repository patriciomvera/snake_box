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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 109963242962996) (lf 286739) (lf 286739)) (lf 35737953558581) (lf 66526426865737) (lf 140203706269886)) (node (node (lf 1237015) (lf 139652204838996) (lf 1237015) (lf 1237015)) (lf 106115557138605) (lf 9298154428528259072156) (lf 3227943)) (node (lf 53330676293661) (lf 117111747322053) (lf 1117020816129196200) (lf 3440993)) (node (lf 1400875) (lf 1712327) (lf 1657386792527724592) (lf 10200743943))) (node (node (node (lf 1122437) (lf 119858981978166) (lf 1122437) (lf 1122437)) (lf 66524816023593) (lf 136903762043033) (lf 141303956250817)) (node (node (lf 117659959222418) (lf 128657893703776) (lf 117659959222418) (lf 117659959222418)) (lf 69823350956063) (lf 17114603743) (lf 3522869)) (node (lf 11476983971) (lf 15503777987) (lf 62129722712109) (lf 3506539)) (node (lf 11879686315) (lf 16174948553) (lf 2039989) (lf 17046683655))) (node (node (node (lf 630813) (lf 136351925076026) (lf 630813) (lf 630813)) (lf 136901614182553) (lf 121510733373595) (lf 3482023)) (node (node (lf 50029859659795) (lf 139654083887216) (lf 50029859659795) (lf 50029859659795)) (lf 11806208975238779568160) (lf 8302034753247350751392) (lf 3522881)) (node (lf 56627600613411) (lf 8560262138234951729288) (lf 1135037413930401964) (lf 3441021)) (node (lf 1450033) (lf 14832804037) (lf 141303956185305) (lf 17046683665))) (node (node (node (lf 1234000593027235859) (lf 119860189937736) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 68723570860085) (lf 105181121531399715726917660) (lf 3260687)) (node (lf 10537361557) (lf 9445602264933595480224) (lf 130857454854310) (lf 3424597)) (node (lf 31339370061863) (lf 5167996997) (lf 140203907735783) (lf 12885991488)) (node (lf 1387139475112755220) (lf 999917878962077846) (lf 8389501021) (lf 100066832859176)))) (node (node (node (node (lf 1204357) (lf 123157382692916) (lf 1204357) (lf 1204357)) (lf 35737953558569) (lf 53332287234073) (lf 141304359002305)) (node (node (lf 30238650327059) (lf 131955757547606) (lf 30238650327059) (lf 30238650327059)) (lf 139101174472861) (lf 69825498701915) (lf 3424553)) (node (lf 123708011454621) (lf 954875284611965060) (lf 131407546245323) (lf 3391845)) (node (lf 129204227498147) (lf 1827019) (lf 132507057856721) (lf 12482723847))) (node (node (node (lf 73735) (lf 136351656640566) (lf 73735) (lf 73735)) (lf 136901614297269) (lf 119311307448473) (lf 9482770506747171569856)) (node (node (lf 84628054252200188107194376) (lf 139653010145376) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 140200686117051) (lf 17114587351) (lf 3473719)) (node (lf 29140078370853) (lf 12101460473106039095364) (lf 8389533805) (lf 3408241)) (node (lf 11879686309) (lf 132506252353737) (lf 138555109834932) (lf 12214255633))) (node (node (node (lf 1417349) (lf 116561118134336) (lf 1417349) (lf 1417349)) (lf 11584834534455803985946) (lf 999920078253801626) (lf 3178761)) (node (lf 120409073868947) (lf 106115691421881) (lf 9445746396616225063072) (lf 3375433)) (node (lf 56628540137507) (lf 50032947060803) (lf 69826572574827) (lf 3441023)) (node (lf 62126769446953) (lf 1761367) (lf 1040509) (lf 102264782405656))) (node (node (node (lf 84672462880915) (lf 131954818023496) (lf 84672462880915) (lf 84672462880915)) (lf 68723570810925) (lf 123709890977949) (lf 3162391)) (node (lf 12684894365) (lf 5033746499) (lf 132506789404873) (lf 3359063)) (node (lf 97318121824421) (lf 100344827939109294114947140) (lf 16040943847) (lf 14362386518)) (node (lf 1499191) (lf 48934106603593) (lf 17249050845) (lf 116559507521576)))) (node (node (node (node (lf 1597587) (lf 136351522422836) (lf 1597587) (lf 1597587)) (lf 66524279136281) (lf 119311441764553) (lf 141304358904033)) (node (node (lf 84022336846697872777953286) (lf 123159932829786) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1564735) (lf 69825498701855) (lf 3162411)) (node (lf 123158188531868) (lf 12027664485213765386246) (lf 130857723322570) (lf 3539301)) (node (lf 128654404575394) (lf 1958111) (lf 9445818464107210014928) (lf 14362001415))) (node (node (node (lf 1122313) (lf 109963645616186) (lf 1122313) (lf 1122313)) (lf 101717107875993) (lf 136903761928345) (lf 3162371)) (node (node (lf 6789122479188201341064) (lf 138553901154406) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139650863194298) (lf 53332555735073) (lf 3391803)) (node (lf 99517145063587) (lf 128107132035271) (lf 132507057873101) (lf 3506545)) (node (lf 15906349229) (lf 51132995510293) (lf 8120893496) (lf 14227767313))) (node (node (node (lf 112161730035844) (lf 126456722931776) (lf 112161730035844) (lf 112161730035844)) (lf 105015911211163) (lf 53332555817045) (lf 3195149)) (node (lf 2214830101) (lf 141300197744817) (lf 23891312676) (lf 3490121)) (node (lf 127004935774371) (lf 15772262603) (lf 69826572574767) (lf 1089543)) (node (lf 132504104607913) (lf 12617996333166656798742) (lf 1040491) (lf 117657945423896))) (node (node (node (lf 46732801187861) (lf 117661971955796) (lf 46732801187861) (lf 46732801187861)) (lf 106115557187757) (lf 139103053766861) (lf 3408153)) (node (lf 8117414157133615939732) (lf 111063963566275) (lf 128108608430249) (lf 3490135)) (node (lf 128104447385737) (lf 15906480331) (lf 1974385) (lf 15704563818)) (node (lf 1396149973036613654) (lf 66526963769431) (lf 8523604031) (lf 128654135607336)))) (node (node (node (node (lf 73733) (lf 105565330604086) (lf 73733) (lf 73733)) (lf 31339638497305) (lf 136904298930391) (lf 141304224686305)) (node (node (lf 118209782161559) (lf 136354072559706) (lf 118209782161559) (lf 118209782161559)) (lf 35738356211759) (lf 15101321435) (lf 3391797)) (node (lf 2886000675) (lf 14430052551) (lf 130857655943338) (lf 3457383)) (node (lf 7315267629) (lf 62128917192777) (lf 9445818464106941382832) (lf 15704342535))) (node (node (node (lf 79791760605864921497911300) (lf 123157785346106) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 101716973658265) (lf 6376087579) (lf 3227907)) (node (node (lf 7969822190145161576584) (lf 138554169589866) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35738356260913) (lf 12986944728738332016672) (lf 3350935)) (node (lf 810742502000967812) (lf 128107668971721) (lf 139104396091597) (lf 3219847)) (node (lf 3154468903) (lf 1531274456545656852) (lf 17249018089) (lf 15704342545))) (node (node (node (lf 401425) (lf 138551351017536) (lf 401425) (lf 401425)) (lf 104466155389082) (lf 51133398294557) (lf 3326221)) (node (lf 6241361941) (lf 141300197630113) (lf 196819964190790) (lf 3178833)) (node (lf 126455112851618) (lf 14698504387) (lf 13503584176538450182190) (lf 12080021509)) (node (lf 131954281685160) (lf 1540282755446259734) (lf 876603) (lf 136349643374616))) (node (node (node (lf 99516339658901) (lf 128657088397396) (lf 99516339658901) (lf 99516339658901)) (lf 103916399665309) (lf 123709890928797) (lf 3522841)) (node (lf 4228112407) (lf 5704851525) (lf 136904835670185) (lf 3342685)) (node (lf 8560118009301034123428) (lf 15906480325) (lf 62129722499121) (lf 16912449541)) (node (lf 104465954168982) (lf 66526426882073) (lf 140754603065566) (lf 139649252048936))))) (node (node (node (node (node (lf 548883) (lf 116560312827956) (lf 548883) (lf 548883)) (lf 31339772813353) (lf 48933972287513) (lf 141304359002361)) (node (node (lf 47830433718291) (lf 119861129461846) (lf 47830433718291) (lf 47830433718291)) (lf 106115557138589) (lf 9298167940976408625308) (lf 3309863)) (node (lf 53330676293657) (lf 918844288368394372) (lf 1117024664621220008) (lf 3490145)) (node (lf 10994520702001000833058) (lf 1827025) (lf 141303419363561) (lf 11274616839))) (node (node (node (lf 1220741) (lf 123157516910646) (lf 1220741) (lf 1220741)) (lf 66524816023577) (lf 123709622493385) (lf 141303956119745)) (node (node (lf 1253401) (lf 131956428636256) (lf 1253401) (lf 1253401)) (lf 69823216672815) (lf 14967070935) (lf 3359031)) (node (lf 93469629776035) (lf 15503909063) (lf 8389501035) (lf 3285391)) (node (lf 11611234469) (lf 16175079633) (lf 2072789) (lf 10200743953))) (node (node (node (lf 630829) (lf 138550948364346) (lf 630829) (lf 630829)) (lf 9150449853405433594024) (lf 122610245001371) (lf 3514795)) (node (node (lf 10404369013426501156891) (lf 138555109113976) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11806208975238779502624) (lf 9445746397716005191840) (lf 3547567)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 1135039063399170220) (lf 3473789)) (node (lf 62126769446959) (lf 121510330671253) (lf 141303956185273) (lf 92369177608216))) (node (node (node (lf 10134659219) (lf 123158724870216) (lf 10134659219) (lf 10134659219)) (lf 35738221977645) (lf 123709890978005) (lf 3293455)) (node (lf 12684861595) (lf 9445602264933327044768) (lf 127558852591782) (lf 3473749)) (node (lf 10920724719606218145828) (lf 5436448837) (lf 16175194343) (lf 13422862408)) (node (lf 1387141674136010772) (lf 122060220711062) (lf 8389369917) (lf 102265856147496)))) (node (node (node (node (lf 1335429) (lf 126455917625396) (lf 1335429) (lf 1335429)) (lf 35737953558553) (lf 66526963769369) (lf 141304358969585)) (node (node (lf 47830836371475) (lf 136353804124246) (lf 47830836371475) (lf 47830836371475)) (lf 9298023808194401632412) (lf 53332690034719) (lf 3457321)) (node (lf 123708011454617) (lf 1630279) (lf 131407546245291) (lf 3424613)) (node (lf 129205167038635) (lf 1958091) (lf 141303419314385) (lf 12885426183))) (node (node (node (lf 188423) (lf 138550679928886) (lf 188423) (lf 188423)) (lf 106115288719529) (lf 136904298930377) (lf 9482770506746634698944)) (node (node (lf 88520954929301) (lf 128658296356966) (lf 88520954929301) (lf 88520954929301)) (lf 140200686117047) (lf 1843297) (lf 3506487)) (node (lf 3557105701) (lf 12101460469257547055112) (lf 7584194637) (lf 3441009)) (node (lf 12685025453) (lf 1080987069898653896) (lf 2039929) (lf 12482723857))) (node (node (node (lf 1417373) (lf 117660629778496) (lf 1417373) (lf 1417373)) (lf 105016045559979) (lf 120960977551514) (lf 3211529)) (node (lf 102265051635858) (lf 106115691389089) (lf 7315431461) (lf 3408201)) (node (lf 56628540203047) (lf 1486237360156401730) (lf 62129856929839) (lf 3473791)) (node (lf 106114751766697) (lf 52232775721031) (lf 1024107) (lf 105563317338136))) (node (node (node (lf 1220629) (lf 136352864600136) (lf 1220629) (lf 1220629)) (lf 68723570810909) (lf 121510733455565) (lf 3211543)) (node (lf 14832378013) (lf 1450199766641705027) (lf 132506789404841) (lf 3408215)) (node (lf 128104984289447) (lf 14027432139) (lf 17114718443) (lf 14630821978)) (node (lf 1396149973103861798) (lf 66526426882133) (lf 141304224653533) (lf 117659019165736)))) (node (node (node (node (lf 1597603) (lf 138550545711156) (lf 1597603) (lf 1597603)) (lf 35737953542185) (lf 136903762043093) (lf 141304358904001)) (node (node (lf 84023517438318590189256710) (lf 126458467762266) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35738356244535) (lf 69825364451415) (lf 3195179)) (node (lf 123158188531864) (lf 12027736542807803314182) (lf 130857723322538) (lf 3359079)) (node (lf 128655344107691) (lf 1071978771065159878) (lf 9445818464107210014896) (lf 14630469639))) (node (node (node (lf 40134926082057) (lf 116560715481146) (lf 40134926082057) (lf 40134926082057)) (lf 136901614297257) (lf 9150593986187843240136) (lf 3187075)) (node (node (lf 7969714099905612644488) (lf 139653412798566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139650863194294) (lf 12986944728738600517712) (lf 3178813)) (node (lf 99517413499043) (lf 128107132035269) (lf 132507057873069) (lf 3252619)) (node (lf 8707709976289488486564) (lf 1531274456747122756) (lf 8120893496) (lf 14362001425))) (node (node (node (lf 1215997190170869766) (lf 128655746220096) (lf 1215997190170869766) (lf 1215997190170869766)) (lf 104466222637226) (lf 68725987057755) (lf 3244301)) (node (lf 4093911069) (lf 141300197744801) (lf 195720318058532) (lf 3195211)) (node (lf 127005875314855) (lf 120410282221763) (lf 69826438324327) (lf 1089553)) (node (lf 105564995944616) (lf 1540282755513507862) (lf 1040475) (lf 119856968712216))) (node (node (node (lf 86321931657363) (lf 119860995244116) (lf 86321931657363) (lf 86321931657363)) (lf 106115557187741) (lf 139103053766813) (lf 3424537)) (node (lf 6375612447) (lf 1613893) (lf 136905372803273) (lf 3539287)) (node (lf 128105521225897) (lf 14027432133) (lf 62129856946257) (lf 16107217008)) (node (lf 105015777091735) (lf 53332287348761) (lf 1720444884026638398) (lf 131952670539816)))) (node (node (node (node (lf 172037) (lf 109963377180726) (lf 172037) (lf 172037)) (lf 66524279119913) (lf 123709622509721) (lf 141304224686273)) (node (node (lf 118209782145171) (lf 138553095848026) (lf 118209782145171) (lf 118209782145171)) (lf 35738356211743) (lf 140202833862875) (lf 3424565)) (node (lf 1306066984232058915) (lf 15503794375) (lf 1941613) (lf 3506535)) (node (lf 4094009381) (lf 12396644407632368042000) (lf 9445818463007429755056) (lf 16107044871))) (node (node (node (lf 110512261243017) (lf 126456320278586) (lf 110512261243017) (lf 110512261243017)) (lf 106115288604825) (lf 12765570287955624935450) (lf 3350935)) (node (node (lf 7969822190145161560200) (lf 139653681234026) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738356228145) (lf 12986944727638820388896) (lf 3408193)) (node (lf 810742502202318980) (lf 8560262142083443769540) (lf 139104396091565) (lf 3277179)) (node (lf 4228243495) (lf 12544200349672429617172) (lf 17249018073) (lf 16107044881))) (node (node (node (lf 663569) (lf 139650862661696) (lf 663569) (lf 663569)) (lf 1548349) (lf 53332555767885) (lf 3162383)) (node (lf 6241624093) (lf 7121298999747529801888) (lf 196819964190758) (lf 3342673)) (node (lf 126456052383911) (lf 15772246211) (lf 132507192090855) (lf 12080685108)) (node (lf 1482805) (lf 122060287959238) (lf 745531) (lf 138548666662936))) (node (node (node (lf 117108525703317) (lf 131955623329876) (lf 117108525703317) (lf 117108525703317)) (lf 139100906021045) (lf 139103322218701) (lf 3277083)) (node (lf 6375596055) (lf 5704884293) (lf 1117024664621465800) (lf 3318163)) (node (lf 8560118005452542083208) (lf 15906611405) (lf 1657386792662171728) (lf 16912523388)) (node (lf 101167352037526) (lf 53332287332425) (lf 140754603065534) (lf 100067638165556))))) (node (node (node (node (node (lf 548899) (lf 117659824472116) (lf 548899) (lf 548899)) (lf 31339772813337) (lf 66526426865689) (lf 141304359002353)) (node (node (lf 47830836387863) (lf 123159664394326) (lf 47830836387863) (lf 47830836387863)) (lf 139101174472885) (lf 1826911) (lf 3375401)) (node (lf 106113677893785) (lf 954873085387358340) (lf 1925227) (lf 3514795)) (node (lf 10994736881380318609451) (lf 1958097) (lf 132507192074417) (lf 12080021511))) (node (node (node (lf 1351813) (lf 128655075131446) (lf 1351813) (lf 1351813)) (lf 66524279021593) (lf 136904298930389) (lf 141303419248833)) (node (node (lf 84628054252200188107210772) (lf 136354475212896) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 96114251527134608856825886) (lf 140202699612375) (lf 3408183)) (node (lf 1351717) (lf 1646665) (lf 7315742797) (lf 3342703)) (node (lf 12684992683) (lf 123709085556937) (lf 2072757) (lf 11274616849))) (node (node (node (lf 9887797121271134814212) (lf 139650460008506) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 9150449853405299277976) (lf 122060556427466) (lf 3547567)) (node (node (lf 102814874558611) (lf 139654620758136) (lf 102814874558611) (lf 102814874558611)) (lf 11806208975238511067168) (lf 9445746397716005126304) (lf 3359043)) (node (lf 56628540153895) (lf 8560262142083443753096) (lf 1957999) (lf 3539325)) (node (lf 62125695672361) (lf 14295802005) (lf 136904835801273) (lf 98966247473176))) (node (node (node (lf 10403094675) (lf 126457259802696) (lf 10403094675) (lf 10403094675)) (lf 35738221977629) (lf 123709890977997) (lf 3326223)) (node (lf 14832345243) (lf 9445602263833815416992) (lf 130857387475110) (lf 3490133)) (node (lf 10920724715757726105608) (lf 6241787981) (lf 17114734831) (lf 14227767301)) (node (lf 11363464596172608667668) (lf 1777753) (lf 1711436585126035516) (lf 105564391079976)))) (node (node (node (node (lf 1597573) (lf 128654940913716) (lf 1597573) (lf 1597573)) (lf 66524816023607) (lf 66526426767385) (lf 141304358969569)) (node (node (lf 47832446984211) (lf 138552827412566) (lf 47832446984211) (lf 47832446984211)) (lf 9298010295745849426076) (lf 69825498701911) (lf 3506473)) (node (lf 105563922071704) (lf 56630687899719) (lf 130307900137643) (lf 3457381)) (node (lf 129205167022243) (lf 1827015) (lf 141303419314353) (lf 13422362631))) (node (node (node (lf 319495) (lf 139650191573046) (lf 319495) (lf 319495)) (lf 106115288719513) (lf 123709622395033) (lf 9482770504547611443392)) (node (node (lf 119307280507029) (lf 131956831289446) (lf 119307280507029) (lf 119307280507029)) (lf 140200551866551) (lf 53332690051153) (lf 3522871)) (node (lf 3557138469) (lf 12101460473106039078920) (lf 7584194605) (lf 3457393)) (node (lf 15906250925) (lf 1744981) (lf 991320) (lf 12885426193))) (node (node (node (lf 1679517) (lf 119859653066816) (lf 1679517) (lf 1679517)) (lf 105016045559963) (lf 122060489179290) (lf 3227913)) (node (lf 119857237680274) (lf 141300197744825) (lf 23891640388) (lf 3424585)) (node (lf 88858040197222780681601030) (lf 1486246156249423938) (lf 69826572574823) (lf 3506559)) (node (lf 132503030833321) (lf 52232641372183) (lf 1024091) (lf 109961363914776))) (node (node (node (lf 46732801122323) (lf 138551887888456) (lf 46732801122323) (lf 46732801122323)) (lf 95509714830349899919622172) (lf 139103053766869) (lf 3227927)) (node (lf 14832345237) (lf 13356277955) (lf 136904835915977) (lf 3424599)) (node (lf 128105521160359) (lf 13758980293) (lf 17114718439) (lf 15033475168)) (node (lf 1396149973103861782) (lf 48934106603545) (lf 1153060608667254972) (lf 119858042454056)))) (node (node (node (node (lf 106663500726404) (lf 139650057355316) (lf 106663500726404) (lf 106663500726404)) (lf 35737953542169) (lf 119311441764505) (lf 141304358772929)) (node (node (lf 100615582834835) (lf 128657491050586) (lf 100615582834835) (lf 100615582834835)) (lf 35738356244527) (lf 69825364418591) (lf 3309867)) (node (lf 1335331) (lf 13490512067) (lf 1071986469458493610) (lf 3408231)) (node (lf 3288703013) (lf 1712209) (lf 8892402629997261095088) (lf 15033171975))) (node (node (node (lf 79790579942186610048679940) (lf 117660227125306) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 136901614297241) (lf 1794139) (lf 3195139)) (node (node (lf 7969822190145161576596) (lf 131957099724906) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 139650796044470) (lf 12986944728738600517664) (lf 3277117)) (node (lf 99517413531813) (lf 128107668906181) (lf 139104127639757) (lf 3449251)) (node (lf 3288719399) (lf 1531274456747122708) (lf 8120893496) (lf 14630469649))) (node (node (node (lf 139273) (lf 131954281152576) (lf 139273) (lf 139273)) (lf 104466222637210) (lf 51133398294605) (lf 3260685)) (node (lf 6241394717) (lf 106115557105825) (lf 195720318058532) (lf 3342667)) (node (lf 127005875298467) (lf 129206375243971) (lf 61030076833839) (lf 10201636888)) (node (lf 131953275011240) (lf 1540279456911376406) (lf 1040443) (lf 123155503644696))) (node (node (node (lf 99516071190675) (lf 123159530176596) (lf 99516071190675) (lf 99516071190675)) (lf 139101174472891) (lf 123709890928845) (lf 3473689)) (node (lf 2080595991) (lf 46734412128323) (lf 136905372803241) (lf 3359067)) (node (lf 128104984289417) (lf 14832771277) (lf 62129856946225) (lf 16643981317)) (node (lf 105015642742935) (lf 66526426882121) (lf 141304358887647) (lf 136350717116456)))) (node (node (node (node (lf 303109) (lf 116560447045686) (lf 303109) (lf 303109)) (lf 66524279119897) (lf 136903762043081) (lf 141304224555201)) (node (node (lf 100065759912082) (lf 139652607492186) (lf 100065759912082) (lf 100065759912082)) (lf 69823350956087) (lf 15101321431) (lf 3473717)) (node (lf 11208532131) (lf 127008023060679) (lf 7584194667) (lf 3539303)) (node (lf 7315234853) (lf 14027432137) (lf 2072825) (lf 16643981319))) (node (node (node (lf 92369178402948) (lf 128655343566906) (lf 92369178402948) (lf 92369178402948)) (lf 136902151184553) (lf 122610379350219) (lf 3416479)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (lf 35738356162593) (lf 141302345474265) (lf 3440961)) (node (lf 1368103) (lf 7969930299079227113608) (lf 1135039063399416012) (lf 3391869)) (node (lf 7449468967) (lf 121510599237829) (lf 17249018041) (lf 16643981329))) (node (node (node (lf 1543675923) (lf 116561655005256) (lf 1543675923) (lf 1543675923)) (lf 35738222026805) (lf 68725987057749) (lf 3211535)) (node (lf 85837127663781805736280084) (lf 9445602264933595545776) (lf 196819494158374) (lf 3375445)) (node (lf 126456052375714) (lf 15772377291) (lf 140203907735787) (lf 12214902838)) (node (lf 1387141674337476644) (lf 122060287959190) (lf 13946306041454304903226) (lf 139648178307096))) (node (node (node (lf 117110136316053) (lf 136353669906516) (lf 117110136316053) (lf 117110136316053)) (lf 139100906021037) (lf 139103322218653) (lf 3490077)) (node (lf 1318945) (lf 112713432342723) (lf 1117024664621465768) (lf 3375457)) (node (lf 8560118009301034123400) (lf 8707854109071898132676) (lf 1657386792662171696) (lf 17046683653)) (node (lf 104465886920854) (lf 66526963769429) (lf 140754602934462) (lf 102266661453876))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 119858847760436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 66524279136309) (lf 66526963769417) (lf 141304359002337)) (node (node (lf 47832447000599) (lf 128657222615126) (lf 47832447000599) (lf 47832447000599)) (lf 139101174472877) (lf 53332690034775) (lf 3408169)) (node (lf 123705863938201) (lf 954875284410613892) (lf 13355938164705535279146) (lf 3375461)) (node (lf 102815948431523) (lf 1663175) (lf 141303419347177) (lf 12214255623))) (node (node (node (lf 1613957) (lf 131953610063926) (lf 1613957) (lf 1613957)) (lf 101717107974297) (lf 123709622493337) (lf 9482770506747171700928)) (node (node (lf 84628054252196339615170568) (lf 138553498501216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115691405495) (lf 17114587355) (lf 3424567)) (node (lf 3557072931) (lf 48933703852101) (lf 7315742765) (lf 3375473)) (node (lf 15906218155) (lf 132506252353741) (lf 1745077) (lf 12080021521))) (node (node (node (lf 1286277) (lf 109964048269376) (lf 1286277) (lf 1286277)) (lf 1531963) (lf 122060556427418) (lf 3383707)) (node (node (lf 120409073885339) (lf 139654889193596) (lf 120409073885339) (lf 120409073885339)) (lf 11806208974138999439392) (lf 9445746397715736690848) (lf 3211591)) (node (lf 56628003266595) (lf 1663051) (lf 62129856929895) (lf 3383707)) (node (lf 62126769446957) (lf 990910679573102740) (lf 1153058409375531192) (lf 100065759117336))) (node (node (node (lf 10403111059) (lf 128656283091016) (lf 10403111059) (lf 10403111059)) (lf 68723839311925) (lf 139103322218715) (lf 3391763)) (node (lf 10805813397) (lf 5033730115) (lf 136905372803303) (lf 3539285)) (node (lf 10920724719606218129416) (lf 7315529805) (lf 140203773485287) (lf 14228168788)) (node (lf 846777897163456660) (lf 53332287348821) (lf 17249050861) (lf 109962437656616)))) (node (node (node (node (lf 1335443) (lf 131953475846196) (lf 1335443) (lf 1335443)) (lf 66524279136297) (lf 123709622509781) (lf 141304358969537)) (node (node (lf 47832447049751) (lf 139652339056726) (lf 47832447049751) (lf 47832447049751)) (lf 9298023808193998979228) (lf 53332690001951) (lf 3522857)) (node (lf 123156108116120) (lf 56630687883331) (lf 131407411765419) (lf 3506533)) (node (lf 102266125508770) (lf 1958087) (lf 132506789224625) (lf 14227767303))) (node (node (node (lf 581639) (lf 105565599039546) (lf 581639) (lf 581639)) (lf 136902151184567) (lf 136904298930329) (lf 9482761497348356702400)) (node (node (lf 119307817394327) (lf 136354877866086) (lf 119307817394327) (lf 119307817394327)) (lf 105565935583414) (lf 53332690051105) (lf 3359035)) (node (lf 95119098552483) (lf 128106595147973) (lf 139104396091627) (lf 3482023)) (node (lf 15906218149) (lf 48933972254741) (lf 991288) (lf 13422362641))) (node (node (node (lf 1679533) (lf 123158187999296) (lf 1679533) (lf 1679533)) (lf 103916399583387) (lf 1810525) (lf 3178765)) (node (lf 1286173) (lf 106115691323553) (lf 23891640356) (lf 3457353)) (node (lf 100616656707747) (lf 14698520779) (lf 62129856897071) (lf 3539327)) (node (lf 132504104607917) (lf 1540282755513507910) (lf 1024059) (lf 116558433779736))) (node (node (node (lf 46732801155093) (lf 139651399532616) (lf 46732801155093) (lf 46732801155093)) (lf 106115557187765) (lf 121510733455517) (lf 3375385)) (node (lf 14832607389) (lf 13624713411) (lf 136904835915945) (lf 3473751)) (node (lf 128105521160357) (lf 14832738507) (lf 1144046262788374758) (lf 15436128358)) (node (lf 1396146674501730326) (lf 53332287348809) (lf 2089087) (lf 123156577386536)))) (node (node (node (node (lf 1089541) (lf 102266795671606) (lf 1089541) (lf 1089541)) (lf 66524816023605) (lf 123709622509769) (lf 141304224751809)) (node (node (lf 118207768879251) (lf 131956025983066) (lf 118207768879251) (lf 118207768879251)) (lf 35738356244511) (lf 123710025195735) (lf 3375413)) (node (lf 2617548835) (lf 118210990497987) (lf 129758144315562) (lf 3424615)) (node (lf 4094042157) (lf 62128917192781) (lf 9445818464107209818288) (lf 15435874311))) (node (node (node (lf 79791760533807327459983364) (lf 119859250413626) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 136902151184565) (lf 6376104027) (lf 3219847)) (node (node (lf 7969822186296669536392) (lf 136355146301546) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1581121) (lf 12986944728738600452128) (lf 3277119)) (node (lf 810740302977712260) (lf 128106595131529) (lf 139104127639725) (lf 3187075)) (node (lf 7449485359) (lf 1531272257522401300) (lf 8120893496) (lf 15033171985))) (node (node (node (lf 270353) (lf 136352327729216) (lf 270353) (lf 270353)) (lf 103366643761306) (lf 68725718605909) (lf 3293453)) (node (lf 4093878293) (lf 141300197728433) (lf 1892455) (lf 3440973)) (node (lf 100066833784994) (lf 129207314784459) (lf 69826438291503) (lf 11275378728)) (node (lf 131954281685164) (lf 12617996333166656798742) (lf 876635) (lf 128653061865496))) (node (node (node (lf 117108257235091) (lf 126458065109076) (lf 117108257235091) (lf 117108257235091)) (lf 103916399665325) (lf 139103322218709) (lf 3490073)) (node (lf 4228112411) (lf 5704818755) (lf 132506789159081) (lf 3440987)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 62129856716849) (lf 16644087928)) (node (lf 104465954168998) (lf 48934106505241) (lf 141304358756543) (lf 138549740404776)))) (node (node (node (node (lf 565253) (lf 117659958689846) (lf 565253) (lf 565253)) (lf 35737953443865) (lf 119311441666201) (lf 141303956250849)) (node (node (lf 117657945956498) (lf 126458870415456) (lf 117657945956498) (lf 117657945956498)) (lf 69823350956079) (lf 140202833862871) (lf 3506485)) (node (lf 11476967587) (lf 14430036163) (lf 62129722712141) (lf 3391851)) (node (lf 7315365933) (lf 15101206729) (lf 2040021) (lf 16912449543))) (node (node (node (lf 109962438189188) (lf 131953878499386) (lf 109962438189188) (lf 109962438189188)) (lf 136902151184537) (lf 122610379350171) (lf 3449251)) (node (node (lf 50029725442067) (lf 138554572243056) (lf 50029725442067) (lf 50029725442067)) (lf 11806208975238779568176) (lf 9445746397716005191888) (lf 3473729)) (node (lf 30239321546787) (lf 8560226109437932765320) (lf 1135039063399415980) (lf 3416479)) (node (lf 7449600047) (lf 14832836821) (lf 16711884985) (lf 16912449553))) (node (node (node (lf 1812127763) (lf 117661166649416) (lf 1812127763) (lf 1812127763)) (lf 68723839311931) (lf 53332555767837) (lf 3244303)) (node (lf 10805813403) (lf 9445602264933595545760) (lf 130857454854342) (lf 3391829)) (node (lf 1384489) (lf 129207314768067) (lf 16175194347) (lf 12483338298)) (node (lf 1387141674337476628) (lf 118761685827734) (lf 2072701) (lf 98967321215016))) (node (node (node (lf 7822230220957683957892) (lf 138552693194836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139100906021021) (lf 8265136760400524181660) (lf 3391779)) (node (lf 53330676293663) (lf 117111478853827) (lf 1080992019110232232) (lf 3408225)) (node (lf 8560118009301034107016) (lf 1712331) (lf 1657386792661942320) (lf 17046741118)) (node (lf 1515577) (lf 53332287332377) (lf 1153061708313116862) (lf 105565196386356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f444583e71149 0xff41f588849193 0x21c41f888749197 0x1ffa464c8c91196) (w 0x1fea465c207041a 0x23364658819042e 0x233e40d83f5103d 0x23461f883f510c5)) (q (w 0x2344442840710bd 0x234e10b881891a3 0x20222dac20d0b69 0x23562d782170b4a) (w 0x144246bc09907bd 0x18fc3a048d985de 0x237632e805291b7 0x14c31a87390cb9))) (q (q (w 0x5240a588df800e 0x17a4128844691c3 0x17f2471c5f90c02 0x111412888e58bd2) (w 0x129c471838b089a 0x17442eb88a91122 0x239e1ac82f091c7 0x18242d78217109d)) (q (w 0x1694404859d114a 0x23ae18e83da91d3 0xd74476c4a70889 0x14dc29a805091df) (w 0x23ce10685ae91e3 0x1a8a47ac6030bf1 0x1cdc32748f78e8e 0x1c47cc0450c62)))) (q (q (q (w 0x23f61af851691f7 0x136a318c631000d 0x85c2d748ff8a8e 0x11431b86509203) (w 0x142328c65d0c6f 0x229c448827d06ae 0x19763b685c90ba6 0x229c44880c711e1)) (q (w 0x22a428b85c90ba6 0x240e3b6856b0716 0x22442e6859d114d 0x2416481851906ba) (w 0xaa441188f3109d 0x174c4548253055a 0x241648288a51122 0x240c483c35d0a31))) (q (q (w 0xdc40284903920a 0x241628985190362 0x197445388f10a2d 0x24142b588a90b92) (w 0x240e3b6890301c6 0x145c478827f04ad 0x229c13f865c9213 0x242412b865d8b92)) (q (w 0x240c3b685c9114e 0x242e13f88f09213 0x1734486c35d1121 0x1db448588a7121f) (w 0x22a42b585190a26 0x240e48182571212 0x112a484c47100a1 0x9fc028891188e2))))) (q (q (q (q (w 0x17242e988a71122 0x240c127818b0eda 0x1c09688f89227 0x245632386dc91f3) (w 0x20242ce89011149 0x9ee13a827b109e 0x173444884a70899 0x244c454827b114e)) (q (w 0x14213dc903049e 0x1724453891108e6 0x1db422584a71152 0x244e13d82549223) (w 0x202445282010b5d 0x213c48bc5a50b3a 0x244c15682a91046 0x174c2e688a9114e))) (q (q (w 0x240c0c589111122 0x179e2f385109223 0x1734453856b0bf2 0x113444885d31152) (w 0x17a42fc49119222 0x39447885109227 0x2466488856b0eda 0x142c48dc8e90bd9)) (q (w 0x9ee48c890304f6 0x94413d85e70bf5 0x144213dc9031222 0x144222850b86f6) (w 0x224406384a70ad6 0x1db413d88a70b9a 0x9ee48889030316 0x11c42f3c3910889)))) (q (q (q (w 0x31c47880510a22 0x17242e988a71122 0x1db4488827b1152 0x1ba213dc9030316) (w 0x5140f54911922a 0x246604381ec922b 0x17e248ec6410e19 0x17344548891094e)) (q (w 0x17ec454491f8b92 0x229c2f6824b0cba 0x9ec287850d123e 0x324223424b9206) (w 0x243e487827a8cbb 0xdbc02880e504a9 0x240c13d818b0eda 0x180c46a88a4923f))) (q (q (w 0x213c1c485f911ab 0x9ec287891f0552 0x246c48788a71206 0x229c481827b0a1a) (w 0x2354125450f921e 0x1441b78275109e 0x243c453850f04fe 0x240c13d818b0eda)) (q (w 0x9ec2e9890c8497 0x9ec12588a884f7 0x9ee39787188497 0x234470450f8d52) (w 0x245c45348d5811e 0x18142fc49038b96 0x208a487c565121b 0xaa4156884f1206)))))) (q (q (q (q (q (w 0x92c45085d11152 0x240c47182529207 0x1db4239805104fa 0x229c2eb889108e2) (w 0x238e12588a10b96 0x2244481c38b0889 0x238c12588a10bae 0x175c253889091c7)) (q (w 0x22842e888a911c6 0x1d1c34248e38496 0x4ac26d81630e26 0x245e10081c9028a) (w 0x22a21b8c3710895 0x175c44885d1094e 0x17e248dc24b1142 0x22a4471891b11d2))) (q (q (w 0x22842e585d1114e 0x182c2fc424b8496 0x156e2ad851891c7 0xf72474c18d0a31) (w 0xbe4268491b8826 0x24863a38712923f 0x1b42491c26103b9 0x1c2426846d18c86)) (q (w 0x1abe32386ae924b 0x2492340c7330d01 0x12941f1463d8c7a 0x249e48e869c924b) (w 0x1cfc36f492989a2 0x1a7a496c6cb1257 0x24c6372892f8e0a 0x1cbc371493383c2)))) (q (q (q (w 0x24de1db89358e1a 0x78249cc6430dc9 0x14249dc73f0d32 0x1914350493d850e) (w 0x24fe1af844c8d43 0x5924a0c8f70d2d 0x250e35186470d0a 0x251600f801b076d)) (q (w 0x113239ec73f0e79 0x1a2a4a3c4a306ba 0x14a4267468b8c82 0x252e13a82549293) (w 0x14233bc7050ced 0x1cfc384494d8a76 0x253e24b83dc8e13 0x9b234cc73f0d31))) (q (q (w 0x1a6435d46b38d66 0x254e18584d892a3 0x17e24aac31d09bd 0xab412a49578ada) (w 0x256e0a984e092b3 0x136a4aec2a703f1 0x153426c495f8a9a 0x258e46d86e092c3)) (q (w 0x253246dc8db0d35 0x7426845398a72 0x1a240b3494d803e 0x191434746898c7e) (w 0x2596258832c8d1f 0x1b7e36f873f0dfd 0x18ee029863b0cc9 0x1ada332c30d09b1))))) (q (q (q (q (w 0x1c1a330c6610e46 0x7240b346b79242 0x25a63a386e892cf 0x238a376c7350dd9) (w 0x17841dc496b8aba 0x16743b2877909a6 0x7c00e801b0b3e 0x1b9434e86410e1a)) (q (w 0x1342269c69f0c86 0x178637186410e1a 0x178c32086e30771 0x1d943bc870d03c6) (w 0x167c2ce894d09a6 0x7400d85a10eb2 0x138200dc775003e 0x4f40f544d3827a))) (q (q (w 0xf8618c83e08bc7 0x1cbc3674641893a 0x1b3e0a781fa8c87 0x16b2386c31907bd) (w 0xfac2d6475987fa 0x25361f285ac8ecb 0x16b24b6c2070b65 0x85c2d8496f87e2)) (q (w 0x25ce1fa85ac92e3 0x137a4bac41507bd 0x42c05c49778636 0xaac2fe49798476) (w 0x2426239890892f7 0x25f610c80330151 0x15024bfc377060d 0x15061bd805108fa)))) (q (q (q (w 0x130a4c0c38f0bf1 0x7da4c1c10908fa 0xa2449e49858456 0x261e0a9817c927b) (w 0x2626177836d060d 0xeca4c5c927099d 0xbe44c6c4cd126a 0x264618683ce931f)) (q (w 0x1332318c6330c61 0xbe42664633926e 0x265603783b49327 0x247a4cbc21d0b61) (w 0x121426249998256 0x193e32780449337 0xeda4cec51d1325 0xa6c162499f80de))) (q (q (w 0x23c0f649a181fe 0x65416349a38536 0x1944029419b8336 0x18d639c86348ca3) (w 0x19ba4d2c51d0999 0x1332351c6a30e8e 0x149629289a785f6 0x16024d4c14509b9)) (q (w 0x1c2c26749ab8732 0x26b63a0863f8c7e 0x1392322c6450d81 0x15142fc46c182aa) (w 0x26c64b48696935f 0xeca4d9c4870965 0x7242be49b585f2 0xf4c4d881de936f))))))) (q (q (q (q (q (q (w 0xf4a4d8c08700de 0x1bf425a49b9810e 0x1342323c6e90c8e 0x26ee17986e98256) (w 0xeca4b3c12b12cd 0xbe44dec3cf1222 0x1c1435549bf861a 0x52426d49c18de2)) (q (w 0x271604c80b89387 0x2e24e3c4050b61 0x13424e4c099045a 0x247a4e5c1e1075e) (w 0x273609581dd124e 0x1d2438bc7350e2d 0x1a9e39a86a6939f 0xfec4e8c3990965))) (q (q (w 0x27560a284da93a7 0x133a4ebc06f03c1 0x2644ba49d98256 0x276e2a285fa92eb) (w 0x101c2d649dd8afa 0x27862a384d893bf 0x1c9a4f1c12b03b9 0x25a437e47278e8e)) (q (w 0x279615685fa8dfb 0x13324f3c5290bc9 0x147426749e98a52 0xbcc09284d093d7) (w 0x1c0e382870293db 0x13624f7c60912f5 0xf3c377872f0e32 0x14a4f8c30d0e33)))) (q (q (q (w 0x23540f5465f8cbe 0x24bc0ef49f383da 0x10042d646e58dca 0x27d61cc8328925f) (w 0x1cbc39649f7861a 0x1cbe2a285108e5b 0x1bba4e8c3ef13a1 0x15842fc49f984f6)) (q (w 0x19c12a49fb8c0a 0xeee17c83ba93fb 0x264a4ffc4050b59 0x1b0c35649938a52) (w 0x1b3639a86cc8d5b 0x1c2a339c7350ce5 0x24d4266470b8e6a 0x280e1f4898e9403))) (q (q (w 0x1602370c7350dc1 0x24b41d94a058392 0xc34503c2f90652 0x17841d94a098732) (w 0x282e46485ac8bc3 0x2836094826303b9 0x18042fc82a90c5d 0x136435b84cc941f)) (q (w 0x772508c30d0d6f 0x4ac2668a13924e 0x196e39b865a942b 0x285e0958a1313b1) (w 0x286609582f90bc1 0x1ff250dc3fb1369 0x176c44a4a1d8bb2 0xbe41fd898c943f))))) (q (q (q (q (w 0x288614981ea931b 0x142511c3e70765 0x7da512c47b08fa 0x17244404a2782a6) (w 0x167443f4a2990fe 0x14fa515c8810b92 0x241229ec53d009e 0x14fe12c825301c6)) (q (w 0xf4a516c48d07a5 0x13e42e34a2f890a 0x1c4a519c6231463 0xcf2389c57b0e4e) (w 0x172c43f4727872a 0xc2c3934a3590f2 0x28de2e688728e4f 0x21e251cc4a50c01))) (q (q (w 0x81c2d74a3b8bae 0x28fe13785a8947b 0x171a520c18d04a5 0xa92521c4f9083a) (w 0xa962a780530cc2 0x1802330c3a50981 0x282c43e4a458a8a 0xec21880b8948f)) (q (w 0x292e01d80b09493 0x1fa526c11f0271 0x171a032c06501c2 0x1a527c4f90862) (w 0x125c1ed46358c6a 0x114e229887294a3 0x195e02286fb0cad 0x7aa529c40d132d)))) (q (q (q (w 0x17ea0dfc1bf037a 0xe5425c4a558aba 0x127c2fe4a57890a 0x296e24285fc94b3) (w 0x94a32dc65b00a5 0x14cc0284a5d8316 0x174443c4a5f8a62 0x1c7e39f871e94c3)) (q (w 0x112a34dc7350d35 0xec05d47358a1a 0x2996102891894c7 0xd0a533c35d0725) (w 0x15a42884a698076 0xe0c2cc4a6b86ba 0xd742884a6d8722 0x29c61ae851694df))) (q (q (w 0x2e2539c35d0889 0x13c1474a758076 0xb0253bc0ef0906 0x75a53cc103042a) (w 0x10641ed4a7b8342 0x2626013898894fb 0x4da032c02300c9 0x9409c4137804a)) (q (w 0xc2601383088273 0xc1a181c0270605 0x9409d4307804e 0x1fe011807e8277) (w 0x25fa182c0270609 0x68c526497f804e 0xe600c8038949b 0xda01ac0190069)))))) (q (q (q (q (q (w 0x16c1cd40378032 0xc4e01783128737 0x532188c02f0621 0xac048414d805a) (w 0x24e01580928123 0x29224c1c61d1305 0x9045274a498482 0x29fe2a38664949f)) (q (w 0x2382540c21d138d 0xac46a48e1805a 0xa962a682a491ab 0x112003c639000d) (w 0x194c02246398caa 0x11632c80448ca7 0x182029c66300a5 0x19f406e40618cce))) (q (q (w 0x46e33f811a81bb 0xda2175c6c505d5 0x1cec2ee43698dae 0x195638286f08bbb) (w 0x19e206ec70501b9 0x1d1c37a46598d86 0xbae3a382ea8cc7 0x182333c73f0d61)) (q (w 0x1cfc08d40618e7e 0x19a639b86688237 0x1a4a33cc7370d21 0x1ce4369467d8e72) (w 0x1936399864c8cff 0x1a336c7330cd9 0x1c8c31c40078e66 0x14e37d80528c73)))) (q (q (q (w 0xe2022c6b90089 0xa401a40398052 0xde0148036806b 0xd201cc0550071) (w 0x15401b403580aa 0xf6010803c806f 0x293201fc021007d 0xa9c4a54055804a)) (q (w 0x1a4e3b580148d23 0x52358c75f0029 0x1dbc00a46b98eae 0x1b163aa80148d87) (w 0x52369c75b0029 0x1dc400a46d78ec6 0x1bd63bf80148de3 0x5237dc7770029))) (q (q (w 0x1dec00a47058eda 0x1cce3b080148e47 0x5239bc7670029 0x1dcc00a47398ed2) (w 0x1cfe1f489be8e77 0x87e081821f058d 0x1d1e28881a70a31 0x278a3b5c35f05e1)) (q (w 0x1d1c028477b8426 0x150a4a5c43d08de 0x20424dfc5110e8e 0x278e404880507e2) (w 0x229444583f30fb1 0x1c141f88738949b 0xfc420587d09507 0x6b40d08512950b))))) (q (q (q (q (w 0x173c41b4a8783aa 0x7e2545c5cd1513 0x11ac4a54a8d8136 0x22141fc87d49297) (w 0x21c4104a85950a 0x2a145264a8f8fa6 0x2a46180833c949b 0x22943ec840910d5)) (q (w 0x218c20587cc9527 0x101c20687d4952b 0x7ba549ca93152a 0x2a5e1e98a959382) (w 0x173c54cc5c91089 0x160c2c385109537 0x14a429188b4953b 0x2a8629184cc953f))) (q (q (w 0x2a8e2e685cb1129 0x2a961c6838905e1 0x2a9e2e785cb1079 0xe2428c8747031d) (w 0x2aae52f85109553 0x2ab60c68a5f0a25 0x1942557c5cb110d 0x63429f4ab1872e)) (q (w 0xe0c1c683428a7f 0x17542e988369567 0x1dee12e877a956b 0x2ade3ef82070fc1) (w 0x2adc107821b0ff5 0x1ffa55cc5af156f 0x1f7a55dc7e50436 0x2aee55d8221042e)))) (q (q (q (w 0x2af622d82fb0765 0x16ba55fc5db1139 0x148431b4ac18436 0xf9c1f7885c9587) (w 0x21d41f48862958b 0x1b7c1d94ac5958a 0x2b2604c81f8958f 0x16c2565c1c9057d)) (q (w 0x50446f4acd8436 0x2641ee41418286 0x16ba568c415159f 0x20448d4ad39576) (w 0x2b561ff89949237 0x2b5e1cc84090965 0x2b66037893315a9 0x18da4a0c9410ef5))) (q (q (w 0x135256dc45f08b6 0xe5c2bd44d58256 0xcc1964add8a56 0x2b862d1888095bf) (w 0x77a571c5d5118e 0x25440ef4ae580e2 0xed253cc06f14f2 0xff42d84ae787ce)) (q (w 0xbd617a83b295d3 0x6de0db81bd02c5 0x6f619184a307c5 0x29e2575c6e50769) (w 0x86c5744aed84ba 0x2312577c5d50ff2 0x2b8c2ea8aef0b3a 0x2bbe090818e95c7)))))))) (q (q (q (q (q (q (q (w 0x1c3278adb05e9 0x1e32d88dd0cbe 0xbe44da896512f9 0x190c03783ff0066) (w 0x1a7c33b89390d3a 0x259656d8ad485eb 0x2b8c4dac5d5118d 0x2b8c2ea88a895c7)) (q (w 0x2bc618e84e495c7 0x2b8c579c5d51029 0x2bd603683b495c7 0x2a6a57bc421159d) (w 0xf4a571cae3048e 0x26405b405f80be 0x2bee2cf878e95f3 0x114a57ec40b132d))) (q (q (w 0xfc4447445388ba 0x97c08182c095ff 0x232456787d89603 0x2372581c3e507fa) (w 0x4ac0b24b0595b6 0xcaa583c029005a 0x1c41da4b098066 0xc0a586c45f1617)) (q (w 0x15f2587c2ed065e 0x1b1c1884b118a5a 0x2bb610a8aec8623 0x2ac2589c9690d91) (w 0x236c0ef4ab180b6 0x17602e809291b7 0x24e25980f30975 0x194a079cb130651)))) (q (q (q (w 0xc341944b138c9a 0xbbc1b68302962b 0x2c6620f8ace962f 0x2b2a475c41711d5) (w 0x84c42b4b1b84ba 0x140c26f4b1d8436 0x115622a83b2963f 0x2c8632d8649006d)) (q (w 0x2726085841b1391 0x2c8e02d80590afd 0x27aa2bac57502c5 0x42c26149eb8256) (w 0x2c9e32c86f2964b 0x2ea594c1cf0b2d 0x16bc4614b2b8216 0x54c119817a965b))) (q (q (w 0x2cc62b68600965f 0x49c47c4b338952 0x3bc1b7805091f3 0x20e259ac447089a) (w 0x2ce62e78b378496 0x1ca259dc2ad04a5 0x2cfe4db8b3d8e12 0x60a5a0c12b0c7d)) (q (w 0xa9208cc1b90232 0x136c0f781eb01f2 0x1c1c133892111ee 0x6e64ec8a17028a) (w 0xa9612a81a504b1 0xeda50bc3ed1329 0x2d0e1f6806f0dca 0x237a5a2c45115a9))))) (q (q (q (q (w 0x13cc1a248df861e 0x27e64fc84dc968f 0x4b42674b4987aa 0x2d361c4844a9697) (w 0x2b525a7c5d50ebd 0x24461f389b91222 0x1dfa5a8c5cf0ebd 0xbdc47d4b538b92)) (q (w 0x17543bf4b5585f6 0x2d6630785fc96af 0x176c3494b5b8552 0x1b7c25a4b5d894e) (w 0x2d86081899516bf 0x44405d4b6387ce 0x2d9e2ed875e96cb 0xafa5b4c5d30efd))) (q (q (w 0x4ac0e4863f0d7a 0x26c61f689b08c7f 0x1c8a5a1c2f91685 0x18345a94b6b8b9e) (w 0x2dbe04e894e96db 0x2dc6011802115f1 0x2427a86e90d71 0x5fa5b9c00d0016)) (q (w 0x124010802503ae 0x4ac17a81e096eb 0x8c0108b6485eb 0x17243914b65808e) (w 0x5fa5bcc77f16ef 0x2dc439c4b7b83a2 0x2dfe1d4834496fb 0x2dee010802516f5)))) (q (q (q (w 0x1bea5c0c10b05c5 0xa740f54b838b5e 0x2e1e2e68692970b 0x24005800d0e46) (w 0x2e2e2e687229713 0x17f25c6c48713a1 0x35c1da4b8f8936 0x3441da40db81b6)) (q (w 0x34606d82c101aa 0x3561b183650765 0xafa06dc6070bf1 0x1d7a069c2c501a6) (w 0x15ac3b882a90bb2 0x18242e5872286c7 0x17f4006800b0012 0x15ac3b8839106c6))) (q (q (w 0xd9613a825286c7 0x1d7a3b8c20f0b5d 0x17e4154860916d6 0x2c004800d0c02) (w 0x2e4604783d296d7 0x1d7a5b5c36316d5 0x18242fd82a916ba 0xd8c0058009001a)) (q (w 0xb9c1a5436396d6 0x2dac2538b8885cf 0x84595434b86c6 0x2d0c3b143638046) (w 0x10bc21587690d8a 0x3400580090832 0x2d0e11f83629657 0x3400585a30e6d)))))) (q (q (q (q (q (w 0x28f43ae4b5d8012 0x9b431c86b496d7 0xea420b834484db 0xd8a35ac0270042) (w 0xe1c2724b898476 0x2e560ab84e49727 0x1d6c5cbc5a516ed 0x34005800916d6)) (q (w 0x2dea5ccc34b0efe 0x13cc2e34b7b89ea 0x10bc5a14b9b8c42 0xd2e1a58b529687) (w 0x1c8a17ac06f05e9 0x1ddc1a58b9d8b3a 0x3400580091732 0xeee20183ba8697))) (q (q (w 0x1dcc35ac4f30d69 0x241dd86d713ce 0x24e43a0800d0016 0x1bc0ef869f0d36) (w 0x1c8c133875d0402 0x24005800d0b3a 0x1a4a1ddc34b0ec2 0x1674391845716de)) (q (w 0x10642cf87670776 0x28c006800b0012 0x1dfc30684c28777 0x29414e844f01fa) (w 0x24e433b81ed132a 0x121434b869f11ee 0xfb459589b103be 0x1c8c3b3826700de)))) (q (q (q (w 0x2c004859d0b3e 0xd2c3b08201001a 0x1d741dd8769010e 0xfb437289948777) (w 0x167c39b46e580de 0x11741ff8aea932b 0x2654595c26700de 0xeec3b6859d0e46)) (q (w 0x804006800b0012 0xeee3ae834b0ec2 0x1bea5b7c92b15a9 0x2c00483bb15fa) (w 0x168c5c54b99801a 0x2e7e006800b0012 0x118c1e383e5132d 0x9c0118b9f0d26))) (q (q (w 0x2c00483bb0df6 0x265e5cc876d001a 0x1bec4cb89c70ecd 0x1d843ae82010776) (w 0x24005800d0696 0x9c01183c68777 0x265e2318b86878f 0x109c5ae8723078e)) (q (w 0x340058009075a 0x2dfa4e3c3bb0eaa 0x2dfe013802109ee 0xd2c3b082010b61) (w 0x1d9c1f5875d170f 0x2c00486fb138e 0x15ac0c849c7801a 0x2e7e30885f89733))))) (q (q (q (q (w 0x268a572c26515c9 0x64412b49a38402 0x2ddc2ce89c69743 0x2e8e006800b0012) (w 0x126c5d2c56b0bf1 0x172c2e686f10d26 0x3400580090e46 0x271c5d1877f0c1a)) (q (w 0x1bea4e3c9c70b3a 0x34005859d16d6 0x345bb8b6b8012 0x2e0a5d1c0090016) (w 0x3400580090c1a 0x1d7410083db1302 0x1d841dd87550836 0x2e8c3bf849f0696))) (q (q (w 0x3400589c70e72 0x2e6430049c78012 0xa4414986b104a6 0x124006800b0012) (w 0xa4e1a587610eba 0x25ac35e8acb0e75 0x172c0f686f10d4e 0x2c00482410d72)) (q (w 0x1d543ae8201001a 0xd2c3b082670776 0x2d9405980811706 0x84006800b0012) (w 0x1d543ae82010046 0xd2c3b089c70776 0x10842da86fa9597 0xa3c1498acb07ca)))) (q (q (q (w 0x3400580090e46 0x1d743b081db0092 0x11c08883bb0eaa 0x1bea147c34b138e) (w 0x2dac14742938b62 0x16d65898034851f 0x77a147c4a9051d 0x16745bb41df84c6)) (q (w 0x2b2e006800b0012 0x1bea5b5c28f0efe 0x2c0048b6b15d2 0x271c3b68201001a) (w 0x2ba61a587610eba 0x2ba439b85a316ed 0x2c004828f0efe 0x444059428f801a))) (q (q (w 0x11c0118021082a 0x2dae2d1872295d3 0x2437d83f1170d 0x271c3b6800d0016) (w 0x2dde3ae828f0ed2 0xafa5c3c25b04a9 0x65613181dd032a 0x2825ccc0470221)) (q (w 0x2c2147c009051e 0x8414780b30b7e 0x2e641dd87550046 0xa3e1a589c716ee) (w 0x7241ddc3990afd 0x2dde22b83b4938f 0x16bc5ccc5a10eed 0x2e625d1c28f0eb6))))))) (q (q (q (q (q (q (w 0xd2c3b0875d041a 0x26e2147c28f0eb6 0xa3c5d1434b87da 0x1d7607e899a851f) (w 0x1cda4cdc579058d 0x16943914b998b4e 0x2e9e0da82be9747 0x2e9a5d4c11703b9)) (q (w 0x2e243aa41bb8376 0x243b48a8307f2 0x2e261f2800d0016 0x7dc0fe80990489) (w 0x4f40fe4ba7851e 0x2eb63078b749757 0x2ebe081806f0149 0x18025d8c10d098d))) (q (q (w 0x106c4a74bb3855a 0x2644ae494f8132 0x17f25dbc22d176b 0x18025dcc6010b06) (w 0x14425ddc56b094e 0x2efe2228bbd8722 0xf7e04c841b07bd 0x8401284ef165d)) (q (w 0x264c5ce4b2f851e 0x13e439d87631783 0x24005870909ea 0x296c1e94bc3801a) (w 0x12a45ac8732978b 0x1b4c04c86c5042a 0x2c004800d0b42 0x2d6614781ff03f2)))) (q (q (q (w 0x2f145d6c60b1759 0x7e40408b590ed2 0xd025acc1ff051e 0xc2c18686d70856) (w 0x2451683d50eda 0x9c010800d0016 0x2f262af8510978f 0x2b2c3bb4bcb86ba)) (q (w 0x10bc0884bcd8b5a 0x2c60fa80b1016e 0xbe45e7c45d0765 0x10bc3b187230eda) (w 0x2eb42e38a4f0b3a 0x8543ab87551786 0x7fc2d086d30426 0x24ac0058009001a))) (q (q (w 0x2f461c885fa9787 0xaac3078bd38bfa 0x340048bc30e66 0x7525e1c28f0016) (w 0x2bc2fd82e30aca 0x7e430780490b8e 0x5625eac28f0556 0x1dfa5ebc00b0ada)) (q (w 0x16b43bb8bcd1786 0x29f41c785fe9787 0xb8c04f810f0952 0x8643ab8b5902d6) (w 0x168436980470d8a 0x183c0058009001a 0x7fc15581f703f2 0x2f143b44bd9851e))))) (q (q (q (q (w 0x7e40408bd90132 0x1ddc14782ab0c1e 0x2f0c37581ff0b5a 0x1da41868b48978b) (w 0x7dc0408099027a 0x75a5a4c28f03f2 0x940bb817b09ea 0x2c605880490042)) (q (w 0xa3c02380230042 0x2d2427c86d697b3 0x2cbc3618bd916b2 0x84c10a87570eaa) (w 0x16843698bc50ec2 0x340ff85ad0eee 0x2f0c375800b0012 0x257c27a87729693))) (q (q (w 0x1d5c59786c3178e 0x1db45a187610426 0x26409e8769145a 0xa3c0fc81f70102) (w 0x340ff85a10da6 0x1d5a5acc00b0012 0x843b082130162 0x1b4c14780470046)) (q (w 0x2400681ff0b42 0xa9c5a740b18016 0x2f162108b70969f 0xa3c5ac8b4f0161) (w 0x1c5437585ad0eee 0x2c65a4877f1786 0x7dc2ea82a70d61 0x1b0c39d895f027a)))) (q (q (q (w 0x1d5c3998b2f16f6 0x2c43628219042a 0x2f0c38a8b490efe 0x16b43bb85a10da6) (w 0xa3c006800b0012 0x2f1414740b183fe 0x185c3078b789693 0x185e006800b0012)) (q (w 0x167c5a7c5ad0df5 0x2c00480b10e6e 0x121c1e940b1801a 0x2de605885b296b3) (w 0x240058bc38df6 0x1d7a5e2c59f001a 0xa3c14882ad15da 0x2f6620e809e978f))) (q (q (w 0x2c45edcb2b1739 0x1b4c5e287670ec2 0x2c004800d0b42 0x182c2b289e497bb) (w 0x279c2e787730d62 0x117451186e10e82 0xbe42ce872304ce 0x2d9421887690ec6)) (q (w 0x1dfc5ee87551692 0x1d9c3b084ab1596 0x1684369828f178a 0x27960058009001a) (w 0xab4565c4a10bf9 0x18345a88b65851e 0x2e744f2876d16a6 0xa4c006800b0012)))))) (q (q (q (q (q (w 0x3400580090162 0x2d4608180a493cb 0x20404c8baf0d89 0xa3c006800b0012) (w 0x1d8c17c8b1496a7 0x2dc258ac3950752 0x1ca44ee4b71882a 0x264c3bf87090556)) (q (w 0x1c8c3b385290b92 0x70430b859d0b3e 0x945bd817f0e76 0x84006800b0012) (w 0x24743744025851e 0x11742f046178dc6 0x1b4c01286b90256 0x342ce87230b42))) (q (q (w 0x1d9c17c80090016 0xeda4eec9e50b3e 0x2d0c362806f0c2e 0x1d9c17c89dd0eda) (w 0x1b4c01286b90b3e 0x245bc87770b42 0x1d8c4f2800d0016 0x2dcc5e0873a804b)) (q (w 0x1b4c2cf876705f2 0x34004800b0b42 0x1d9c17c806f126e 0x1d8c5a186c50b3e) (w 0x2400685a10da6 0x267c36246178016 0xca418687391692 0x1b4c38789390da2)))) (q (q (q (w 0x2c004800d0b42 0x1cec1cc8bc105f2 0x345978b7b0d86 0x1b0e3b6800b0012) (w 0x24e41d9845d1739 0x1b0c35c89990e1e 0x342d086d305f2 0x26543b6800b0012)) (q (w 0x3400580090c2e 0x96012876313ca 0x267a30bcb71051d 0x9414946c39256) (w 0x2c4006800b0012 0x293c521809e804b 0x2de43bb84f9175a 0xaac0fc80250012))) (q (q (w 0xa3c4f28bcd0efe 0x2f545ec85c6933f 0xa3c15581f90012 0x13b40ac49dd8c1e) (w 0xa3c15581f713ba 0x1dfc4cf8bc30016 0x2c0048025179a 0x2d3a012c9e5001a)) (q (w 0x340058009045e 0x2e9a4cfc025051e 0x267c26b800b02b2 0x1bc5c381e493bb) (w 0x8d42cf86c50ece 0xa3c0ed812b13ba 0x2435c80250162 0x2e2a4eec00d0016))))) (q (q (q (q (w 0x3400586930b4a 0x2ddc5ce49e58012 0x167c362876700de 0x24e42db8777046a) (w 0x279436989dd0d3e 0x1a4c01280b1051e 0x11c066800d0016 0xab45b449dd8012)) (q (w 0x2c349828f13ba 0x2e8a4eec009001a 0x34005800904be 0x1a4c4ee8b6684bf) (w 0x2776006800b0012 0x97e12e825f0eb5 0xc2c0f98a4509b1 0xa3c25283db07ba))) (q (q (w 0x9434e827b16ae 0x1d9c4e686d7083a 0x24005825f0b3e 0x1dec2db8777001a) (w 0x1d7c058899f0ec2 0x1dcc2b2860084bf 0x87c16081c90522 0x2c00486b90206)) (q (w 0x8a45a7475f801a 0x277412f875b139b 0x24012828f0d72 0x2d3a12fc00d0016) (w 0x3400580090c1a 0x14a4301872293cb 0x1cb42db89b70eee 0x3400580090d7e)))) (q (q (q (w 0x2eec0c846bf8162 0x1afc3af825b1676 0x26436289e50eda 0x15945eb873b03fa) (w 0x12942fe86010a8a 0x1d840588049055a 0x2c00486b9133e 0x277412f828f001a)) (q (w 0x97e095893a8093 0x1c545a98bab09b5 0x1d9c037825f0ce2 0x1d8436282450b3e) (w 0x34369828f0d72 0x2645cb800b0012 0x94058815903fa 0x2c004899f09ae))) (q (q (w 0x1243bf828f001a 0x1b1417a87668d7f 0x8a411a859f0da6 0xc643b185b70eee) (w 0x2c435f81f307c6 0x2c00486b9004a 0x2d3a17ac28f001a 0x128c17a46bf846a)) (q (w 0x245cb42f593ba 0x2d1a3afc00d0016 0x1b5c20e83dd14ae 0x19c437f8b5312fa) (w 0x1d9c081806f04be 0x1ddc11a859f0d8a 0x1dcc3af86d30b5a 0x9c01082f50a9a))))))))) (q (q (q (q (q (q (q (q (w 0x267c3b080250162 0x3400580090d72 0xbd6024877f051e 0xcc3b986b50dad) (w 0x19c438a80a712c2 0x1bc040830b04be 0x10643b383dd07b6 0x1ae436982450b3e)) (q (w 0x34004800b0d8a 0x1db424b894f172e 0x2774024877f05ea 0x9414780b1133e) (w 0xce006800b0012 0x109421385a70489 0x2d1a024c463078e 0x14a436b87730752))) (q (q (w 0x1a7448e89d9123e 0x16fc391826703ca 0x3400580090b3a 0x79609580270042) (w 0x9c0108b15168d 0x170c1c68bb085eb 0x9c0108345067a 0x126c47a4047808e)) (q (w 0x1534294877f0e46 0xe542bf85810a8a 0xbd439d81c9008e 0x9412280330ed2) (w 0x1bc12f87290d96 0x2435c86d30d8a 0x267c3b0800d0016 0xbe458440478162)))) (q (q (q (w 0x10ac02342f5861a 0x97c36582f50dae 0x2c4369824500de 0x1da435c899f004a) (w 0x2400586c50066 0x126c5cf4047801a 0xa3c4e6804685eb 0x340058009004a)) (q (w 0xa3c02487670d7e 0x2c004899f004a 0x1bc0f24047801a 0x8a411a86d30d8a) (w 0x2c414785b70eee 0x1ae44cf8761004a 0x126006800b0012 0x1a4c0248b5d1715))) (q (q (w 0x340058009008e 0x245e28736808f 0x1372024c00d0016 0x17841e682f70282) (w 0x1d4c3a8801716c6 0x20c04287150256 0x1ae412f8671014a 0x1db44cf87610206)) (q (w 0x1b4c03780b1008e 0x8d436280490452 0x24005828f004a 0x5e0198769001a) (w 0xe5419e85c5067d 0x841e784b90616 0x296a041c025004e 0x1c8c3bf8bc70c06))))) (q (q (q (q (w 0x5c041845d091a 0x1bac37f897d0dae 0x1bc081825f0ce2 0x8a411a86d30d8a) (w 0x1d8401280b1051e 0x2c00486b9133e 0x124023876d001a 0x245a780330ed2)) (q (w 0x2d3a00bc00d0016 0xa3c01280170466 0x5e006800b0012 0xa3c01282331785) (w 0x1d5c006800b0012 0x58c2a284d28067 0x1dbc05881c90afe 0x1db2023c12b002e))) (q (q (w 0x11c3b983a917b6 0x9c0108345072a 0x13b449d87290d0e 0x2400582f90dae) (w 0x28c0af8245001a 0x1dbc15b802503b6 0x2c4019812b002e 0x57c12285bf00de)) (q (w 0xadc01281db0146 0x24dc4cc40178066 0x5c1db402785f2 0xcc095893300de) (w 0xa4a00bc06f0162 0x2400b8733045e 0x2c4147800d0016 0xab45dd4017804a)))) (q (q (q (w 0x1dfc34986b10067 0x242e485cd0b9e 0x1bc4147800d0016 0x3400580090b96) (w 0x2c00b873716d6 0xa4a00bc009001a 0xa3c00b875b0452 0x340058009004a)) (q (w 0x8d45e140178162 0xa3c01280170eaa 0x5e004800d0016 0x185c04c822d15d1) (w 0x1bec541840b0eaa 0x2c004876d0b3e 0x1c8c4cb828f001a 0x2439b83c70b46))) (q (q (w 0x5c1f2800d0016 0xfa45be8754804b 0x3400580090806 0x1ac2023c3e5051e) (w 0x17243bf85cf16ca 0x242ce872316da 0x2d22024c00d0016 0xf9c3aa8739046a)) (q (w 0x34005800907fe 0x1243b64083851e 0x2e0c01280170106 0x96006800b0012) (w 0x1d5c3aa8af91711 0x85c10d821d0e66 0x84006800b0012 0x7fc1f2828f0046)))))) (q (q (q (q (q (w 0x1d5c51987328093 0x86410a86d70eda 0x1d9c36280470106 0x2c004859f1692) (w 0x1ddc0ff83e5001a 0xfb44ca40b18092 0x1ddc006800b0012 0x2c605887690092)) (q (w 0x1d5c5bf84f916e9 0x1db41b187610426 0x1d9c02380830dae 0x1ddc05887550b3e) (w 0x2401281ff0092 0x5c1f2800d0016 0x1d5457c8738804b 0x1bec3b3840507d6))) (q (q (w 0x2c00485a10b4e 0xa3c0118021001a 0x943ad801707ca 0x1b142028b988043) (w 0x8411482270df6 0x2400b80250eb6 0x26147800d0016 0x292005c06f004d)) (q (w 0x136a006c3d30eba 0x23e200bc143036e 0x1792010c2fb05ee 0x1234259402384ce) (w 0x125415085f2804b 0x11e2b384e4804f 0x2ca024c1a3031d 0x80c0dc40838852)))) (q (q (q (w 0x259432580388163 0x1bc08181df0152 0x68e004890a8287 0x24120dbc00911e1) (w 0x2402841b98012 0x77e004890880a3 0x14e20f2c0091279 0x242a042298012)) (q (w 0xa4e0048a5e851f 0x521b1c0091449 0x244a540158012 0xf360048aaa878f) (w 0x2ab2212c0090a7d 0x2459a44d38012 0x14e60e386508013 0x14fe080845f0969))) (q (q (w 0x961cb845b0049 0xed22a0c20103d5 0xf9c038853f0dbe 0x16fe5a684468a7f) (w 0x21644218a211055 0x185e06f80cc8b8b 0x1a4e1bd80ef00a1 0x27c2358c5c91059)) (q (w 0x31c07843f787ee 0x18ec39246b584e6 0x9dc13c80508c77 0x1ae60c6851684ef) (w 0x1dea35fc15903f5 0x6da362c12b1316 0x18c05042898512 0x17ca369c0bb0172))))) (q (q (q (q (w 0x2632151c2a30aa2 0x2cf4266455188ba 0x1b5e1cc82f90af6 0x133a378c0c90895) (w 0x32412b47258a46 0x1d4628e86b68e67 0x5b60fe816d03f1 0x12e20ccc199057d)) (q (w 0xd7c22247539336 0x21424a83d28eab 0x12565a08740810b 0x14e23abc51b0a21) (w 0x47409c45398386 0x2e123adc17f02fa 0x51426d871d0d5a 0x14b4327475d8412))) (q (q (w 0x1d8611085ae8ebf 0x2caa3b1c3e71459 0x27c35f4767842a 0x1da64a181ee8d7f) (w 0x15623b6c15303f5 0x102c2d645598c76 0x1dbe15485fa8c77 0x1dde2ae87738c26)) (q (w 0xeca058c5290161 0xd601a864b15b6 0x7da3bfc00f00fd 0x24ac1d948f1829e) (w 0x24160c6851291f3 0x8a484c2031429 0x440654495892a 0x24ce2a78b049217)))) (q (q (q (w 0x77249bc2ad03ed 0x24f6133893b8402 0x22324a1c6590dcd 0x252e43f88c70ec6) (w 0x25863fa8153115d 0x2596415859d1051 0x20ca4bec067013d 0xe041a2498b8b9e)) (q (w 0x19c04e498d8682 0x12608f8048932b 0x283208fc3911551 0x8144d849978426) (w 0x50601681409333 0x237a4cdc3ff1605 0x7401048df805e 0x18fe109863e8043))) (q (q (w 0x2d2a4cfc0e100a1 0xeb44cd45278a4e 0x26c601d817e9337 0xf6a4e6c60d0bf1) (w 0x277624f85f9071e 0x144454f49e58832 0x18344f24a0d8a36 0xd0c1b9830693cb)) (q (w 0x18345654a158682 0x289648b87f69443 0x19541da844f0019 0x1a94355892b0cee) (w 0x1bc1f682051232 0x293c436400d810e 0x27ac4ce87f70cef 0x136418789f2945b))))))) (q (q (q (q (q (q (w 0x28b4383892111ee 0x131c08588590402 0x1de400687db085e 0x210a006c7bf0f3e) (w 0x20ac1568a2d8bb2 0xe1445c88bf001a 0x17e42a2856b0aca 0x223451082910942)) (q (w 0x167c43f860d13ca 0x167445885a11026 0x288652787da801b 0x1b5c57687f710da) (w 0xab442c88430d8a 0xa4428e85470556 0x246435180a49467 0xf9c043806f0206))) (q (q (w 0x293c51246a38402 0x1b5c43686a30fb6 0x28b248cc51d0a8e 0xa4448c88590552) (w 0x289618c83da9233 0x175c44d4a2d8952 0x21b420e8a2c94af 0x259448c888d0dae)) (q (w 0x167c43f85ab1466 0x3445385a11026 0x22e428e88b10a8e 0x24665e9859d117e) (w 0xbe41cc80f31321 0x1fda079c3e7061a 0x26a45328a219442 0x17ec13d86ad0522)))) (q (q (q (w 0xf3c2a286ef0de6 0x80c51049a98e32 0x1e7c3bc89f314ca 0x15ac2fd4a218f7e) (w 0x288651082911467 0x276252dc6f30d5a 0x1fdc101812b0aea 0x1f6c46a8a4f09b6)) (q (w 0x9ec52d89b907a6 0x1efc3bc891d0d16 0x1214079886d07ce 0x15d43548a208aeb) (w 0x3cc43689a9061e 0x15d65d283e7090a 0x2e924d4c5db1135 0x15d44468a218952))) (q (q (w 0x167c43f85a11026 0x28cc48c45758b3a 0x1dec4a88b1a94b7 0xab442c88430426) (w 0x1fdc52d82910556 0x15d441585a11026 0x3445388bf1232 0x19da52dc59d1162)) (q (w 0x2bb424287db01e6 0x2164421856b0bf2 0x21fc14882ab055a 0x22342d088130b3e) (w 0x296c519859d1442 0x22fc48c85751056 0x1674458800d114e 0x17e425389a88aeb))))) (q (q (q (q (w 0xab433bc8430aca 0x15942fc49198b3a 0x293c0e98a6c9467 0x22e4436874709e6) (w 0x11443ed85d70e7e 0xe24446889b0d46 0x17e424284a9094e 0xade14882b70aca)) (q (w 0xadc42c82a90ced 0x21fc2d5891912ca 0x229c2d088130b3e 0x22c42ba8bd30b3a) (w 0x144215bc59d001a 0xe2419d89bf06f2 0x3cc436838d0706 0x21fc45388bf090a))) (q (q (w 0x2da2bac59d0b3e 0x44408980e70076 0x26e459380a48227 0x1f6c043806f0206) (w 0x245c3fb81131492 0x8042ba88b90a8e 0x204c2d581f912ca 0x21b41f388590b42)) (q (w 0x229c45f848501e6 0x2962ce859f10fe 0x15d6037821516a1 0xed422884a71135) (w 0x259a33bc88d07ce 0x298c05d87f70062 0x2aca351c67700d6 0x245e10987f70076)))) (q (q (q (w 0x210c266825d0ea5 0x12d406f82550762 0x1a8c07e811101d2 0x15d43ed89170cee) (w 0x1a2c32c86450e02 0x1bcc37687091256 0x2041e986eb0dde 0xf9c079886d014a)) (q (w 0x204c2cf887f111a 0x22fc42c88a70b42 0x15d2052c4850b3a 0x1f6c1ff8ad51286) (w 0x19de1ff8b608763 0x17dc2fa84a90149 0x183c2dd85bd0b72 0xbdc4f940a58c16))) (q (q (w 0x1bcc49586ad1446 0x11441f383cf0dd6 0x274c516886c8beb 0x2040f686ab0e06) (w 0x1de42fa888d07ba 0x80422887bf0f3e 0xfec50345f58522 0x28b42a78ab110da)) (q (w 0x1af457284d9032a 0x1aa4353869904f6 0xf7404081ed0d4a 0x17d4243848b111a) (w 0x8041c786010522 0xc2c228879f0ef2 0x2b3c04083b0832b 0x133a1d8c45107ba)))))) (q (q (q (q (q (w 0x2bd425980210ae6 0x1c2449587011446 0x1c641e786eb0dda 0x22341f384870a7e) (w 0xc2c0ca882b0762 0x65622887bf0f3e 0x72410986890e01 0xec1ca87f70966)) (q (w 0x841a0833b0062 0x1e7c5118af505e6 0x1f6c29f83e70f7e 0x26ec3fb43b196c6) (w 0x3f41ca8a490676 0x2d6425a84b30102 0x24ac4b4891d0dfe 0x1f6c1d886dd0dc6))) (q (q (w 0x121c39f8b6310da 0x6541ed888d07ce 0x204c2cf887f08a2 0x120a0cac59d0b42) (w 0x113422280e506ee 0xbac47d43b19312 0xd1c093812d00da 0x24ac22284d1076e)) (q (w 0x113c22f845b0e12 0xca450386cb0d92 0xf9c18682f90732 0x3941ba848285d7) (w 0xd1e1bf844d088a 0x13741e7848f0281 0x59c342892112d2 0xec3fb81c90426)))) (q (q (q (w 0x2bd43ed80710042 0x1de456a83b51446 0xf9c01887bf0f3e 0x1adc38a82f71256) (w 0x22e42a3851d13c2 0xe3c5168511111a 0x113c072848306f6 0x204c43f844d088a)) (q (w 0xc2c4588859114e 0x168419d8345070e 0x65444d83470762 0x16ec3078859117e) (w 0x22c405288a70b72 0x167c00682b70c16 0x113c47c41418b3a 0xe1c19484450d96))) (q (q (w 0xbac44683db0616 0x21b41fd82f90732 0x2940ca889b0282 0x16e42dd8859117e) (w 0x229c15b860f0c16 0x1de43cf87bf001a 0x1684458887f1026 0x219a006c59f0b3a)) (q (w 0x1c5c4f084d90e5e 0x200442380230e82 0x14a42a88b38814b 0x4f40e081788283) (w 0x13743f489ab024a 0x1c5c5a0872d1292 0x8c3a087430e16 0x50440188751092))))) (q (q (q (q (w 0xca2052c529014a 0xe6417c87410d9a 0x2144432802307f6 0x2944058877113e) (w 0xe3c50640a58a52 0x21ec2a888688283 0x1684052c0a51146 0x183c185800d0b3e)) (q (w 0x50418c85bd0b72 0x394227848306f6 0x167c2ce844d088a 0x1fc05d4195801a) (w 0x115c44842b7812e 0x2132175c45310ea 0x114e2e688070046 0x16e418583190149))) (q (q (w 0x6542cf82eb0b7a 0x2962d0800d0c1e 0x203c40189931001 0x1f9c17c87e88beb) (w 0x133426e813d02f2 0xfec4fa468993b2 0x22b443286a385f2 0x17d43448877113e)) (q (w 0x28b428c805514f6 0x1c5c052853d071e 0x114c3a0870b0d9a 0x183c185859d0b42) (w 0x65417585bd0b72 0x225a052c59f001a 0xe1c1ed41958b9a 0x114c0a080a488a7)))) (q (q (q (w 0x32a052c00d07b6 0x14a441f414180ce 0x17d6025848288a7 0x2961ed80a51301) (w 0x1f82344c0e50195 0x1f8a354c2010426 0x1e2405846b78256 0x1f8c41d87ab102e)) (q (w 0xf9c4d9472f907e 0x1d4e2e688068e87 0x15ac3f0c5cb1019 0x202e17c8a108fcf) (w 0x2d1c1a182ed12fd 0x12fc11f823d007a 0x13cc1d4842b1736 0x21a62e4881290cb))) (q (q (w 0x137a43bc5c91029 0x172c409489f871a 0x1d4a451c5a10b3a 0x16842ce8813094e) (w 0x23ee1c485108ea7 0x1674409875310ed 0xdec4df47538b42 0x23bc1ae8511122f)) (q (w 0x173440a88070ad6 0x20342ce88130b92 0x24662b885a11146 0x2464407896b10ed) (w 0x204c451880d0ea6 0x20323a9c5a10b3a 0x73c172480f8ba2 0xf6c18c88009147)))))))) (q (q (q (q (q (q (q (w 0x20441f289e3080e 0x204a48cc8090ea6 0x42c26347e78fce 0x185448c85ac92cf) (w 0x24662fc87531022 0x24644d9c8cb0b5d 0x1f9e3f387531022 0x1fea48cc5cf1025)) (q (w 0x24643fe47e78fce 0x20323f3c7e7055a 0x17e43fe856b0bb2 0x26e63f386090552) (w 0x23cc3fd82ad1439 0x1d4c408856b101a 0x20224dcc9b90ffe 0x26e42fc86070eb2))) (q (q (w 0x20443f385a31006 0x16bc40849b98ea6 0x16c440849bb8ea6 0x176c3fe49d38ea6) (w 0x232c4fac2a913e7 0x204425089e313a6 0x12a425388070ea6 0xab44f949d39372)) (q (w 0x129c40389d30ff6 0x175c40649b99372 0x27ce10887fa93a7 0x28363a985ad1021) (w 0x21a640185a310d1 0x42c400803b0da5 0x204440289e307ea 0xfac4344a1d87ca)))) (q (q (q (w 0x12745124a23900a 0x202440288011493 0xf9420583f9081a 0x1c3604c870c94b7) (w 0xfac40185a31231 0x1f141f2870d100a 0x1ff43a9881114b6 0x12745684a5f854e)) (q (w 0x202440188051507 0x2004203840107ea 0x296c3e28a5f1553 0x21a252fc7531022) (w 0x2aae3a988110802 0x127440483fd10d1 0x2aac400831907b6 0x205452f8ab7143a))) (q (q (w 0x1f140ff83e51372 0x21a63a9881114b6 0xf9440a870d1445 0x1d4c4088a5b0f8a) (w 0x2aa44dc88690566 0x296c3e288690566 0x16bc4dc87531022 0x21a63a98811141a)) (q (w 0x95a4dcc18b0a25 0xefc2234a1d818e 0x296e2e988149447 0x64252fc5d11029) (w 0x2c421adc01306b6 0x63c28b4aa9838e 0x22642e988c4831f 0x2ab62e488c09557))))) (q (q (q (q (w 0x174c44d4acb917e 0x173444e4ad58b92 0x1bd256acad5118e 0x17ca574c7230b92) (w 0x273c26d4aed853a 0xfbc4c849cf8be6 0x94448b844a95f3 0x23a40ac8a6b0a32)) (q (w 0x1cb43ab857c922f 0x22c42a685f30e96 0xe241c6891709ca 0x121415388590392) (w 0x174445c8ad50fee 0x22fc46385d51086 0x11e402847578522 0x196c359447988ea))) (q (q (w 0x3e40cb82b901ae 0x5c0b181dd03c2 0x1a3c35081eb03de 0x1c1c388892111ee) (w 0x80c0a2812b09a2 0x35e0728140802f 0x3e62268925088a 0xe3c27041978716)) (q (w 0x107c04e44e389c6 0x144a04ec3db07c6 0x148c4c746b3836e 0x265e4cb8636922f) (w 0x11ae237846b00a1 0x2f4a4e2c2311389 0x142581c6090552 0x9540c58b05818e)))) (q (q (q (w 0x114444c4b0984a6 0x10d45454b11914a 0x297e52f880c962b 0x66258dc18704a5) (w 0x175c4434199833e 0x2c9e2e68882833f 0x2cae13f827d00a1 0x9ce139827100a1)) (q (w 0x2ac2597c58b0985 0x2b1c3a14b359342 0x20da563c45105f2 0x297259ec5d90bae) (w 0x104c1ed4a5d84fa 0xafc4a881dc9687 0x31c1ab8050857f 0x1424a8c447088a))) (q (q (w 0x6ca140c2830502 0x6ca141c58d0b0e 0xd7414181d90a7a 0x9b2066c051019a) (w 0x117c22d8575025a 0x21c4eb899908ba 0x18bc2fc426d9222 0x26662b586008507)) (q (w 0x2d1e0bd81a903ad 0x2d2632d86490071 0x74a074c0e90219 0x16662cc8591035a) (w 0xb025a6c2a704a9 0x10043e642c184ce 0x128406d4b4f880a 0x10462088a2496a3)))))) (q (q (q (q (q (w 0x2cfa5a9c1f509c9 0xcfa4f5c9eb0a3a 0x40c2da4b579312 0x4d40f345b58202) (w 0x2d862b3860096bb 0xbf419f836b05e1 0xb84116810e86d7 0x11cc23382a705ba)) (q (w 0x223a5b2c1df050e 0xff41f588a9092e 0x4ac109816496cf 0x134027828c82cb) (w 0x19e03380a0851b 0x2da602883570799 0xc1a5b5c8e103d5 0x16e43134b6d8b46))) (q (q (w 0x189e1a7801316da 0x22dc5b8c5cb1185 0x26ce4d987fa96e7 0x90c0b9816f0365) (w 0x284028810d016e 0xcdc12880c70982 0x108c1ed85a7078a 0xdfc4c483030b7e)) (q (w 0x18bc222834f070e 0xaa41568013001e 0x26cc408416f894e 0x1f64532888a82e7) (w 0x90e35285ad1052 0x129c222838b0bf1 0x9342df416f82de 0xd3c5b6416f82de)))) (q (q (q (w 0x172c4554423888a 0x129c4c484449367 0x108c0b7859f14cb 0x1f720b7c013094e) (w 0x221a211c7d70ba2 0x22da444c889134a 0x29844404b6d8b96 0x2dde2e888b896eb)) (q (w 0x17244624b79918e 0x2de44648b7b8b5a 0x108c361824296fb 0xb3415380bb0847) (w 0x1fc434862d05a6 0x2dd45be85a50bda 0x128c24c824d1192 0x3c14884450896))) (q (q (w 0x16b446146c38d72 0xcd419b86c296fb 0xc1c4c48305009a 0x1b0e0b7801305e6) (w 0x2bfe4548aff1189 0x2dee5bd8b7f8b92 0x2de45b98b7f0b59 0x1114251849916ff)) (q (w 0x1b0c2d1816f0d72 0x222c24688a49707 0x204c56087f6970f 0x13c42d38b7b1186) (w 0x6cc0b5812296f7 0x168c5bd84fd025e 0x31c028833507b6 0x110c009834f0606))))) (q (q (q (q (w 0x9441268b83070e 0x1b0e0b786c30b7e 0x12fc26082d30c4d 0xdfc18183350d86) (w 0x16fc5c1834f0886 0xe4a313c16f0026 0x2dee35c86c38ade 0x2e0e2e485cb1175)) (q (w 0x48c0ad859d0eae 0xf9c44747578ade 0x4ea5c4c8a91102 0x112c12887570b42) (w 0x13b427c8b7b0d72 0xc140278373065e 0x5bc00983071312 0x2c4416416f8c4e))) (q (q (w 0x1e843fc88b3102a 0x123445347578f82 0x204a5bdc8c7111a 0x22c43fb882b002e) (w 0x5ba00bc79f0f7e 0x20520b7c6270b3e 0x189e46287f91582 0x22ba5c5c5ad1189)) (q (w 0x16b445b4b978b5a 0x2e2c5cb89cf0aa6 0x2df24e7c291027a 0x48c09d85a51706) (w 0x126425388c9139e 0x111412884850946 0x22da4e7c6b90896 0x2e762d68b998ba2)))) (q (q (q (w 0x13c27484f7139d 0x4c1838989060a 0x2aec2db49cf82de 0x273c27983048b6f) (w 0x90a4e7c16f0026 0x494526863d8c7a 0xf143f381230106 0xa4417981110b4e)) (q (w 0x4c18182a904a2 0xf1600782ad0142 0x56c1e28611097d 0xcdc27484f707b6) (w 0xe1c1bf8303066a 0xab425388ed069e 0x56e2df80c70026 0xf164628aff0b59))) (q (q (w 0x2dfa5cfc5c90fed 0x4c18184110b46 0x189c5698b989747 0x12fc31280cd0266) (w 0x14419a84f71746 0xd3c1ae837f0606 0x944009800f088a 0x9342d1815b018e)) (q (w 0x3360b789cf0b7e 0x2dfa099c5c916ed 0x128c1c484990d72 0x168c0b7815b019a) (w 0x4ac3f840cd939e 0x56e2688aa1101a 0x3364e7859f0199 0x112a0b7c4a70891))))))) (q (q (q (q (q (q (w 0x4c183804d0196 0x273e0668989001e 0x1fa141c2ab0505 0x39e05b80b901ce) (w 0x2422550c0130605 0x1fcc413852304c2 0x98645a883f117e 0x2a7c2e784d50fc5)) (q (w 0x209e4d288b889ab 0x90c384826109aa 0x1b040508083149a 0x98600784e909e2) (w 0x2c020adc70902b5 0x22943ec8857163a 0x1aec2db87f51082 0x20c5268b7d02b6))) (q (q (w 0x4ec157812303ea 0x64c14884f70c26 0x4ee54f84cc8107 0x1c2409d8827117d) (w 0xb345318a4d0486 0x20c141862f09fa 0x167c3f385f904c2 0xcdc1ed84c10b4e)) (q (w 0x37c2d18aa1066a 0xdfc065804b01c2 0x16fc1a783870716 0xbcc25388ef088a) (w 0x273c066800f0522 0x13406585be8107 0x334009800f0606 0x222c1f788a48277)))) (q (q (q (w 0x32a0adc8d110d6 0x2b043f1419381c2 0x27c0fd42438baa 0x90c0a7822b14c6) (w 0x1304121c3c51732 0x90a130c00f07b6 0x21a413084a30932 0x64c06f85a70b3e)) (q (w 0xac400785bf0196 0xd745df4193856a 0xcbc19981930487 0x273c041813b066a) (w 0x176445c4083819a 0x2202066caa71086 0x1754421413b96ce 0x1d8442d41939536))) (q (q (w 0x1d8442542618ff2 0x2e0c5bc42838fd6 0x112a181c5a5056b 0x147445f43c5849a) (w 0x20b226aca9f1172 0x25cc44645b7947a 0x4bc0d946c190da 0xcbc17683048fcf)) (q (w 0x23463b28878904f 0x242619983730611 0x273e43f87651119 0x28f643f8759114d) (w 0x16de46285b71029 0x2a8642285d91175 0x2a842ea85d11079 0x223c3b288c49543))))) (q (q (q (q (w 0x2d9e30d85969603 0xb2616682c90bd9 0x217a5bbca651541 0x23125bcc7650802) (w 0x2dfe44088a90eb2 0x215a469c8cb11a5 0x234e46988290402 0x2e52442c3fb1109)) (q (w 0x299415a4b9589de 0xf161e285ec94cb 0x112c5d1c0c90029 0x1f5a5d5c989174f) (w 0x219c3f888790016 0x7d40598b8b0ba2 0x2eb627584e5007e 0x2314447897310dd))) (q (q (w 0x222c2a989f0975f 0x16b45cb88b710d6 0x209c2198bad175e 0x4dc0d94b979192) (w 0x2e5c17e84f700a2 0x31c032811110d2 0x112c2518251049a 0x163430c82b31756)) (q (w 0x1694041861b0b06 0x11141e285f7090a 0x16365bb898914ca 0xf142fb84990c59) (w 0xcd42194b97888a 0x19c4648423016a 0x21a422580650946 0xa9c164861d05a6)))) (q (q (q (w 0xbcc2c68b75172e 0xf142fb85a50522 0x2ddc4c48a65088a 0x2ddc53283c50b72) (w 0x99c31f40b59312 0xf162e7883e8593 0x2052211c31f0029 0x230a219c82d040e)) (q (w 0x2996420858d8b9e 0x33235bc6b70ff9 0x2e5e05a8b778b46 0xad25d5c2ef0029) (w 0x3245d585a311da 0x2d45cb80830b7e 0x2e5e2e88852816b 0x7ce05981f30175))) (q (q (w 0x21c25d6c9b51085 0x23125d7c85d07ea 0x2efe4208bb18baa 0xf8c1ed84211329) (w 0x22ec2e588c69783 0x2f161c486f09787 0x2eae32e8bab0889 0x18f62d6863d1021)) (q (w 0x21145e3c5cf118d 0x230a5e9c193179b 0x2f5e4628bd58b92 0x29ca5ecc8ef0169) (w 0x2f6e04180b5023e 0x262428b82510895 0x525eecbdb016a 0x20c5efc7550cba)))))) (q (q (q (q (w 0x23025f0cbdb016a 0x2f8e2e487578eae 0x2ba258bcb171779 0x2d40418b1705fe) (w 0x2f745ed8be1178a 0x20e5ee85a317b2 0x21fc44687651185 0x16b41d9887c816b)) (q (w 0x2d9a58bc70f1272 0x129c5504b67839e 0x44344844d17b3 0x2f6e041898912fe) (w 0x2232344c6890899 0x3325eec8a707e2 0x2f6e0418bdb08da 0x1a225f0c5cf1081))) (q (q (w 0xf044c4897f0022 0x62453846898106 0x2f9e54c884297cb 0xf044bf8013023d) (w 0x47e5ed80830d12 0x1f42344c61512cd 0x131a3e8c40507d6 0x142165c2cb059a)) (q (w 0x19dc3ee42cd88d2 0x22a4440881510b6 0x10f621e8bbc8cef 0x20a4b3c18b14e1) (w 0x12941ed4bdb92fe 0x129c2b58a6697d3 0x20c1e08bda94cf 0x12944c08be897b7)))) (q (w 0x2fb625183da97d7 0x27a646089e9118d 0x2fbe25385650725 0x2fbc15a855f11b1) (w 0x2f6c17782ed1212 0x17e3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,31057991499217332883776011816225052824440980684804),(4,999919526484476058),(5,3247009803076939096089),(6,140204444532860),(10,13020446866),(11,623991299749885082857206480954),(13,983045),(16,210470662604424519479910858758),(17,14020088505352482988085),(18,871548175221081536211844767821),(19,14093884489945752018975),(25,1148547112294113463),(26,462800137686987717896536363806264349761540),(27,145140366901257),(28,145140367032329),(30,11275534473),(31,13423149193),(34,15089778950057228369924),(35,1148547113099509926),(36,12483649701),(40,13691617436),(41,1823983139865886726),(42,12080996517),(46,10256777031044749778965),(47,12617996333166656446483),(48,1878015339741216787),(50,116560313409685),(51,117659959255191),(63,954862087519248530),(65,8707912662465063198911),(66,12618144951954359705625),(72,10256632915856673923090),(73,12986944727638820388895),(78,8191322753161133211794),(82,631424684523288057319761051863),(88,2535581006037317224051904484605958),(90,1135043459902242940),(102,16913350842),(104,841895944026637555944877654045),(105,11806208975238511067165),(106,1531272257522507853),(107,121508518387863),(109,1148557009174143198),(110,129660688624812113319378964),(115,534854176828936405283429826696),(116,105565801160856),(121,34155954870293305093693513),(124,77077212341207866380173498),(137,554662427010565463056349143190),(140,1342104577746755623),(141,1878024136908111907),(143,8707912661913830940858),(153,16913350783),(155,98967322140834),(156,98967590576290),(157,76775017779790702137253977),(160,102265051635863),(161,254446342055318571857957577284502445893746767322808324),(166,10846928735012546469922),(173,1117015867253129305),(178,10920765254751643549704),(182,1049443179064270998),(183,1148538865957027994),(185,1116998272919437364),(199,8707921659766498492578),(201,139654889685119),(202,131956026089584),(203,77077839544019371282710714),(204,11806407135271785529389),(205,11806208971939237896224),(207,128657222492246),(209,1139541013624758459),(219,139104127639708),(220,1071985916615409820),(221,11806208974138999431207),(222,127008291610774),(223,1396176911138742319),(239,139103053766828),(242,139101912703165),(249,65289041739672835490742408),(271,96717644530287597978984473),(276,139104396091548),(289,129758144463067),(293,15033917536),(303,1878031834496180244),(304,1144019869743693945),(310,230498539560901460312087076828274533547229098545381380),(313,112163139592379),(315,112162871140533),(317,3481959),(320,112163139592373),(321,963875884648833110),(324,1139541013624791229),(326,1135019818724311220),(327,1067481769648562348),(329,132507057873052),(337,14093884491595489140783),(338,104466155413658),(346,17047716074),(347,35893517129199707563795977033854673032),(351,19647332235249631598346276),(352,96718677547956825762471968),(356,37783101313542318113333289),(357,68010268680583499793031353),(358,1013431426891743404),(371,1486237360156401733),(373,1008926177526521949),(378,1148550412104376539),(385,17047568565),(386,116561655931074),(387,116561924366530),(388,116561924391109),(392,1765458337761648706),(393,1468229558448218178),(419,9298167941526634266833),(421,12617996332616766644249),(429,111613517856939),(433,139103322218668),(434,1139516821349032106),(436,126941195970631135958483012),(437,8560212598639050645640),(440,1067474072664383642),(461,1513262256791060552),(472,9298167941526634266821),(477,13577312605487772540976),(482,131953878605936),(483,8781708647608557986005),(486,1085498367852232860),(495,1013428126947401881),(496,999917878962102422),(507,4058747618660606091289),(520,122060220833993),(529,118210855977106),(530,1071985916682657955),(537,9371765743541136859193),(542,1062978719642788059),(553,1080966173539803194),(554,12544195846072802320452),(565,121510733455532),(572,123709890928812),(586,4612172457769041305641),(617,8892402629444485013660),(618,138554573144173),(625,15571148966),(645,1071985918763180234),(647,2941239),(658,195720251088973),(659,195720250826797),(668,2292100471745462620488154744930308),(670,138554573168874),(671,240188780772717486579781115933),(672,11437274093764252966950),(680,563009333559468105),(684,311994441502579271313374969862),(685,1085496718316355754),(698,693275741697948407379888644118),(710,138555109081147),(716,77380144857964063808290984),(730,1967581918086851471303006681636868),(731,1144050657009238142),(735,14765744282),(738,767598993767958985974502326310),(750,14757962780697525174330),(752,414379549934518308),(753,1396207697866981431),(755,131406405263562),(762,9298167940976408625325),(779,119857573224594),(787,1144050656874922110),(792,14351864145614343290884),(793,486437143972446228),(794,14499438098204019703812),(795,14499483139698522718212),(796,14794631044877875544068),(797,8120967193),(798,5030567475055194712824264467660836),(799,34156139193601260115107881),(800,1013428677844213910),(801,3481929),(802,3547457),(803,12654903335411828588576),(806,3252489),(807,14315015698961427202052),(808,188180790241751971889674240004),(809,14610163604140780027908),(810,3514711),(811,14942204997467551956996),(812,3547417),(813,1751925545827958790),(814,999920078253678739),(815,1783450743219552262),(816,68010268698602297154412704),(817,3383643),(818,1612349146651091017),(819,3416379),(820,3186967),(822,3252503),(825,3449113),(827,5152286700545276938076911628435548),(828,3186987),(830,3219755),(831,3219787),(832,3252519),(836,77077323035183657678020761),(837,3481897),(839,3547433),(840,1139516821147672730),(841,130306960498860),(844,3416373),(845,3449141),(848,3547445),(849,12101573072443377524806),(851,3449143),(852,819747495520706613),(854,3547447),(855,3383611),(856,139650191564854),(857,1139541563380416668),(858,66499000622006432550854804),(859,837768498012176421),(860,1062978718233223331),(863,569517102391850379341217333394),(864,1135024767264325753),(865,628946084140262233869353828550),(866,486424497843773481),(870,3449161),(871,828762948092846230),(872,3514697),(873,65289890294415920855195784),(875,4169459615997507575881),(879,2892117),(880,3449173),(882,27808503967444253914079257),(884,195717633581097),(886,3449175),(888,990912328102273171),(890,1144020968852832382),(893,1116999371088609400),(894,2892119),(897,3514721),(898,1008912980031717472),(900,3416421),(901,3449189),(902,972895730502394009),(905,1616854396015837264),(907,3449191),(908,4058747618660673314886),(911,3416427),(913,1135013769598091388),(914,195721459228708),(915,7969898771128894758983),(918,3481969),(919,594280738954618916048625680437),(921,986391685037899923),(922,8744815157811736830106),(923,954869784503271508),(924,963876983758012502),(925,1080970574069645424),(926,3416445),(927,3800452668132514504777),(929,106389051208818866363474000),(931,130857655943341),(936,4169459615448154292292),(937,2039860),(938,1058467972988494019),(939,5152326320066331323638861588832314),(940,8120967253),(941,70124486750212318741995656),(942,4685968447310448222249),(943,117269973957713831009583108),(944,8120705065),(945,12618144956902162472982),(946,8120885333),(947,4612122914324849532953),(948,16926990801121394355781640),(949,1058466322244468931),(950,1040432681274646678),(951,1153061708312879291),(952,8120623145),(953,1148550412104114363),(955,1148550411902787771),(957,1387144423317872681),(959,954862087989067925),(1000,963853891261898837),(1008,128654941069364),(1011,71333560125763489681973411),(1029,4058770141606545367113),(1031,128654941085748),(1043,128107333345477),(1074,633900564638729786918658711745),(1076,12819267636),(1083,139650057347124),(1090,8265105164276175904841),(1092,13135162773048992120900),(1103,130857454854367),(1105,77380144655277889710039200),(1124,1117015867253227609),(1125,864790092622274615),(1126,864791196093849657),(1127,7896107283536841220150),(1128,1053958869158281303),(1129,9150449851756030926901),(1130,255041944664582891964956016644),(1131,972895730301067417),(1132,1071986469458452675),(1133,1715904447135522836),(1134,1765436344710070278),(1135,2089303612203088261587729672962052),(1136,255035597398129482998002876420),(1137,1148554810352320734),(1138,1148557008100368574),(1139,120409812402371),(1140,1071985917487964323),(1141,1040455223880638665),(1142,140202498285770),(1143,140203504926939),(1144,855785096552456355),(1145,8120705079),(1146,1148557009912447198),(1147,3383607),(1148,1878051628054650948),(1149,130857723322591),(1150,1062978719374139562),(1151,1612350796187099174),(1152,8120705077),(1153,131406539489499),(1154,1071986469458370723),(1155,130857656082602),(1156,128107333427397),(1157,107214867234971),(1158,1148557009375576286),(1159,140204713058526),(1160,240188780772717486579110027289),(1161,1148557009174118621),(1162,11437445230550160171049),(1163,4612167954170957701193),(1164,138550545178676),(1165,1121518367436087319),(1166,3481957),(1167,195718774595620),(1168,3383655),(1169,11363757331797856657444),(1170,1148538315932745878),(1171,2924853),(1172,20737196068),(1173,3416405),(1174,2793801),(1175,8120868937),(1176,2793781),(1177,153826074976034078847586731029554222120964),(1178,2924885),(1179,1148520721666203814),(1180,3514709),(1181,11363487116369903132708),(1182,11363757335096324431908),(1183,1058467972921188506),(1184,1400655222199984169),(1185,2793753),(1186,186922882998277),(1187,129207314866330),(1188,195721459277860),(1189,846827762958868537010020950038),(1190,1777785),(1191,1013430327111508121),(1192,8670969634721742938284),(1193,196825936937063),(1194,1071984270166909129),(1195,140754603008222),(1196,1148521271623344282),(1197,1071984270166646953),(1198,869297544769233046),(1199,1612358493171146790),(1200,9150409311109021220904),(1201,3121493),(1202,100063880609846),(1203,1062978719374074029),(1204,3383639),(1205,1148554810352296158),(1206,66526359511093),(1207,8120967255),(1208,66526359593013),(1209,8120885321),(1210,968391031162069145),(1211,130857454854345),(1212,68010047216050380687458440),(1213,1153061707239137463),(1214,117658147291287),(1215,121510263562434),(1216,140754602934471),(1217,9335065933273479258269),(1218,869299193969451174),(1219,70126220762173494508462216),(1220,14228742341),(1221,116560715817044),(1222,1044953874296242312),(1223,486439343197167689),(1224,12618036868861905264713),(1225,1603350194404630601),(1226,100065961246871),(1227,7971749568271295158981466295238660),(1228,140203504943294),(1229,74961665957351759811387477),(1230,1603343596932210761),(1231,112161730027669),(1232,96717644530285399425548319),(1233,11437373174605322559519),(1234,195720653922372),(1235,195720318197837),(1236,138553095847995),(1237,13577312604388260913200),(1238,25569361956),(1239,140754602934383),(1240,70125113957525223174865049),(1241,128658296512614),(1242,139654889177147),(1243,13577312605488510672937),(1244,1071986469458370733),(1245,12080054324),(1246,28413151358217949832331332),(1247,9298240007917838893258),(1248,2810167),(1249,1612349146650828835),(1250,65289927183393321821347976),(1251,111225344864155832655814697),(1252,8302003213204337139848),(1253,107605761540918501471330340),(1254,1148554810150887646),(1255,1135024768069632121),(1256,106389641527148872808980553),(1257,128654940790836),(1258,1612349146650828841),(1259,11363577186163292930073),(1260,195720317935657),(1261,140754602672239),(1262,1153061707440652503),(1263,8120967241),(1264,1612350796187099206),(1265,9150593984536293089332),(1266,140204444491991),(1267,1711436585461579836),(1268,13135225833341125115972),(1269,4169459615445604016169),(1270,23892369573),(1271,1148557008100139191),(1272,4058747618660673314889),(1273,6715425557287482589209),(1274,9408708777335394623540),(1275,812122821726079750340384202820),(1276,188573156950054),(1277,1148557009375518942),(1278,855787295843999891),(1279,8120868889),(1280,22885007428),(1281,486439343130058825),(1282,13577312604387119996969),(1283,3394597273064379588678),(1284,279805582297433748678172647497),(1285,1117015867253227641),(1286,12080316468),(1287,631425591512845717163984273595),(1288,4058770141606545268804),(1289,1607818056078630948),(1290,70125667485961969869537416),(1291,12544200349122673680409),(1292,3394597273063909662761),(1293,1531277205794627657),(1294,986391685037899933),(1295,128657491050555),(1296,140754603040983),(1297,999919528363860122),(1298,122060287959241),(1299,1040435979876753577),(1300,139654889898068),(1301,139654688571476),(1302,140202229817545),(1303,1540353674013499414),(1304,9445854480807251869865),(1305,140754603090142),(1306,138554170310740),(1307,119860995530836),(1308,1148548761561784510),(1309,128657088274516),(1310,1135030265627771001),(1311,9298276022418388000955),(1312,1058450378654703779),(1313,9445854480257496055977),(1314,140202632265839),(1315,1117015867253227604),(1316,123709555400905),(1317,60755311598650549368701076),(1318,1117015867252736089),(1319,1153058407294771353),(1320,1013430327178879174),(1321,66525352861721),(1322,1153061708514549950),(1323,138553095848043),(1324,1153061707440644286),(1325,139650057068596),(1326,1139539911093215405),(1327,139653681676340),(1328,128657088569428),(1329,65289410679062857581273236),(1330,138555109621880),(1331,1148547112294285510),(1332,70125667467947571359850649),(1333,129758144553179),(1334,1153054011329077424),(1335,130857723322587),(1336,129758144454826),(1337,129207516233947),(1338,65289410679062857581273238),(1339,76170591772478738653487284),(1340,240186059693386569948638650393),(1341,131954281685163),(1342,1121520017173307590),(1343,13208377722364716834889),(1344,66526158168089),(1345,1013428127954034841),(1346,1008923974476701785),(1347,1080994768224657576),(1348,119859250700378),(1349,14631256189),(1350,968378385838825619),(1351,8043600154838470156311),(1352,65289853509026811628535944),(1353,1117015866313211993),(1354,1544765462204956694),(1355,28413003779744716084789270),(1356,139650460000314),(1357,17047175293),(1358,1157557611157856458),(1359,131957099831405),(1360,17047568570),(1361,15705260157),(1362,14966882499),(1363,15704998013),(1364,1657386792661819437),(1365,139654621511800),(1366,139654083879024),(1367,128657222770774),(1368,2292152470062705267505270049783812),(1369,1044957723593613448),(1370,14631256191),(1371,819754099503210553),(1372,100067639099513),(1373,864790095776915513),(1374,1531277205526192205),(1375,139652607492155),(1376,8120606761),(1377,973055027054585144357029019652),(1378,1008922878186037335),(1379,29319808829440774294339657),(1380,968378385838825625),(1381,139654890127472),(1382,66526359494697),(1383,999917878961954969),(1384,999917329071923353),(1385,105565197238393),(1386,17047716058),(1387,106389641527148872808865817),(1388,29319845709401078253256729),(1389,118780540864369113610452996),(1390,1657386792662081613),(1391,99135164195684672134783001),(1392,139654956302420),(1393,1144037462735388731),(1394,11363577191111296720925),(1395,12544222869869724082196),(1396,1144052856837652626),(1397,27808540860932401333182484),(1398,14093884489946221781047),(1399,102266125508775),(1400,1071983719337238694),(1401,139650056806452),(1402,12544200349672429494291),(1403,1121518367435841689),(1404,12618036870511575359561),(1405,16710795271),(1406,66526963474457),(1407,9372063005311704744025),(1408,1144050659156279381),(1409,140204712665275),(1410,986400481130938523),(1411,1333096279584350215),(1412,8670956115124821655739),(1413,12544200349672429494301),(1414,12544222867670566346781),(1415,128106796474565),(1416,9150593986731289845845),(1417,9777116656828877504516),(1418,12483272795),(1419,13172092277890615017540),(1420,999917328266616985),(1421,855787295844180131),(1422,1116998264529788969),(1423,74962256325246107747139752),(1424,21762361988639290457923590),(1425,202317723713553),(1426,77379554490089514531823769),(1427,119861129748566),(1428,77380144857966262831554733),(1429,139101912670395),(1430,138555109113912),(1431,596757527166580597898155270304),(1432,140203236507838),(1433,140203236450494),(1434,29231292870764793461557929665670218224916441907204),(1435,15033172026),(1436,15033409632),(1437,1148521271623344298),(1438,14631256171),(1439,13171484235866900537385),(1440,231454445838377),(1441,1121518367436087494),(1442,12544222869319833788441),(1443,594281343638898664397738393736),(1444,21762362033678585266511878),(1445,195720317935661),(1446,869298094726373530),(1447,900803496478711893),(1448,140204713033953),(1449,8781690619464139595927),(1450,1724175665335251888982071854546948),(1451,70125519893996081396629640),(1452,12618009845614873600022),(1453,1148554809076883643),(1454,6936804533563641110676),(1455,12581116359116990382112),(1456,1148547113099706558),(1457,240188780772717486579781115929),(1458,633901772826652601057090658480),(1459,76473450493255290950525101),(1460,8892402629446632571036),(1461,51509674088281491799233463920495820804),(1462,136355146342520),(1463,15385021457220860551193),(1464,138555109081195),(1465,138555110015096),(1466,139653681938516),(1467,15705219258),(1468,963880279540965461),(1469,9372081019710214209631),(1470,138555109113944),(1471,1144050659828072574),(1472,77379554359468630516039833),(1473,17047568509),(1474,11437553318590484504614),(1475,9150593984532736573535),(1476,9371954913422955495513),(1477,139654620758104),(1478,106389641527147773230243913),(1479,1153061707440677054),(1480,12617996333166656675871),(1481,130857387516070),(1482,75264413970655471931408546),(1483,128655746392128),(1484,136355146358904),(1485,9187564034978299257016),(1486,136355146358872),(1487,138549740429352),(1488,8633923006041897058458),(1489,986394983572717723),(1490,140754603040990),(1491,8117553791814291906722),(1492,11363464596172608692259),(1493,8191345281054807646370),(1494,139654889685116),(1495,7896161336627974316116),(1496,139654620708923),(1497,1148548761762881719),(1498,7932969249239876427929),(1499,968380035307593881),(1500,1148550411768807614),(1501,140203504918718),(1502,129758144487626),(1503,139654621249656),(1504,9187478466035421986971),(1505,139654890078334),(1506,1004423677881049235),(1507,139654889193531),(1508,132506990764234),(1509,132506990764251),(1510,139654889685118),(1511,12544348973408136634436),(1512,140754602942654),(1513,17047716026),(1514,138555109138552),(1515,139654890193016),(1516,128657827520698),(1517,8707912661913830965439),(1518,9298167937122211668057),(1519,8670969634721742938274),(1520,136351925117048),(1521,628946083992472085405134463034),(1522,1062978719373959331),(1523,139654889685050),(1524,1148538315999994054),(1525,1153061707037999319),(1526,120411020517574),(1527,9408924965512551153862),(1528,623994626288376101871772278975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16160d985850725 0x22a45f9c7591101 0x7cc12286be97eb 0x4408885a500fe) (w 0x2fbc5f682b30026 0x1134128858483e7 0x2d9c2d28391026e 0xbb4177801303e6)) (q (w 0xcdc19a890917b6 0xddc18484f709d2 0x77c13e847308ce 0x7ce5f8811f0106) (w 0x18f2122c18b0a2d 0x4940b881350166 0x1404128824d0366 0x162c1c18957089a))) (q (q (w 0x4440ad80a10b1e 0xab41548be917de 0xbfc15a80110522 0x11bc1e183bd08d6) (w 0x2f6c17782ed08c6 0x7cc23682f3023e 0x7cc23582450106 0x2f6c177811f0106)) (q (w 0x44625382b48167 0x5c626a8b170999 0x15f445f85cb1169 0x135426687090e52) (w 0x16a409a81b30382 0xe4c2a2856d09fa 0xad4226824d04a2 0x4441d8846900a2)))) (q (q (q (w 0x2cc17682ef05e6 0x2f6c04183771212 0x15b41c941f3823e 0x269445e43bd894e) (w 0x2c5c4448765116e 0x2fb44648b750b0b 0x269443c458f877a 0x161658b858510f6)) (q (w 0x1afe5f4863d9192 0x15bc31e84a30725 0x7cc233858f0d7e 0xbb4177844f05e6) (w 0xcd448480b317b6 0x7ce04183770612 0x9442c7c3910899 0x1afe177851711b2))) (q (q (w 0xeac27d83bd0569 0x7cc231846d05fe 0xbbc04183770166 0x47c5ed86bf05da) (w 0xddc1e083068167 0x6cc2d0813683e7 0x394128824d00a2 0xaa425381d9089a)) (q (w 0x167415a40e58026 0x13cc27c80e5026f 0x2cc04183770612 0x47c5ed86bf05de) (w 0x22d2041c0830782 0x22aa059c8ad0aa6 0x2ce059854d0a92 0x25fa072c6050199))))) (q (q (q (q (w 0x129c5dc411f88da 0x4ac40942ed8106 0x232c46987fa8757 0x1f641ff887c877b) (w 0x17544204553914a 0x11142d189888d7f 0xbb61768aa08ff7 0x2234458899110d9)) (q (w 0x22ae0ad85ac9113 0x2f4c0f988ef05d9 0x168c4c48bc883e7 0x9220f9c1f305da) (w 0x16b45b942ed8cce 0x234c0b946679192 0x22b6481860082e7 0x299a465c5cf1075))) (q (q (w 0x7cc27d832f0666 0x7ce5e980cd14d6 0x1f1a197c12f02ed 0x210a199c207043a) (w 0x22da46cc5d50b92 0x2f643fd49a58bb2 0x63a3fdc1f3023e 0x13c22580cb001e)) (q (w 0x47c1838989009a 0x18e0318014823f 0x1fec0f985a3023d 0x7ce4d28840823f) (w 0xca20b5c16b05b5 0xe641868bcf125a 0x21c41fc87ce8ff7 0xfb43ec47d18fa2)))) (q (q (q (w 0x1f463e8888b10fa 0x92612486af0d91 0x1abe1ae84990889 0x24b640a821710b5) (w 0x2312533c35d1779 0x11744194b67970e 0x1cc25dec8431072 0x125c22247318da2)) (q (w 0x229c4fb886c9793 0x27de458888d117e 0x2f6641987651069 0x21c25c7c60d171d) (w 0x217e562885f110a 0x20cc41f87fb1069 0x20c442188391076 0x173c45347fb90be))) (q (q (w 0x4ac494877a907f 0x11743fb88591026 0x14a43624871907e 0x1fa44248803110b) (w 0x1684438887f10f6 0x1782438cb8f177a 0x24a609585e187ce 0x173c3fb888d1026)) (q (w 0x173c43f483f907e 0x178441a483f907e 0x20fc35b88391066 0x1ade5c788710b42) (w 0xb74170823f021d 0x183c2d0828d03aa 0x13cc27c8be90d6e 0x209c026804f066a)))))) (q (q (q (q (q (w 0x2e3c1798307060a 0x1ff2087c083023e 0x43a146c5cf0e5e 0x47a087c11f0b3e) (w 0x167c18242e18b3a 0x2f4c170810e860b 0x2054442885a821f 0x211446388c10ff2)) (q (w 0x15343ae42e18326 0x22fc3fb88591056 0x167408746b79162 0x16c445b410f823e) (w 0xf9c5008bce823f 0x1c8c38287390a52 0xad2382c7370e76 0x129415a47238936))) (q (q (w 0x9660c682588e5f 0x1fda39bcac11025 0x61c09143ab8756 0x1cee25388ac8e73) (w 0x61c129827d0569 0xe341c884e48ebb 0x20fe3788ae8904f 0x1114223836d1609)) (q (w 0x2eac1c48ba690e3 0x20c39d4885821e 0x1d763ae88708e77 0x12644648b9d1601) (w 0x168c562cb750946 0x2214041875d056a 0x2dca39dc73b021e 0x110c12c475d95a6)))) (q (q (q (w 0x90c39d42598d72 0x1cee3058a548887 0x12945e2859f0e09 0x13cc1824705971e) (w 0x167c4c443058886 0x43c12c883f0886 0x110c17987050106 0x20c0878259060a)) (q (w 0x96653984430b3a 0x4445d58b1b10e1 0x110c08780830b3a 0x96415a411184b2) (w 0xc16221859d094e 0x21c413e88ad0569 0x20c12c8111060a 0x83c3f24111821e))) (q (q (w 0x10044314259841a 0x16b213ec5ad0eb2 0x90c15a430596f2 0xef42d74443894e) (w 0x168c1218ac48e0b 0x21d241fc4a70886 0x9f613e885d080e 0x2cbc26048638b5a)) (q (w 0x8ac0b5898490e3 0xbbc41f844482d7 0xfb43e6422b8222 0x21e43eb800b07d2) (w 0x219c3f88887101a 0x16742218444907f 0x44608882ef0456 0x44421f82a508d5))))) (q (q (q (q (w 0x44423680cd0106 0x299c391422b94ce 0x110c39786668887 0x2a82115c22b14ce) (w 0x299c21f8083054a 0x129c088822b03be 0x44421e82b48457 0x8ae253822b0b3a)) (q (w 0xc22221c3770611 0x101c450466789da 0x91415a472390ce 0x17fc2c583928e5f) (w 0xf04088458b8aca 0x296425e8be890cf 0x21d41cc885c897b 0x22b62e78bd8910b))) (q (q (w 0x11a402889890e5d 0xddc433822b0762 0x113400880cb0222 0x8ac1d884691312) (w 0x4441bb8867060e 0x248426d89b28e5f 0x151409e84cd0e0e 0x94c0d0860102ee)) (q (w 0x16a413b81350472 0x14405a81710fa2 0x9142c584fd09aa 0xc2419b844f05e6) (w 0x12f423480511312 0x8ac1d88b0f0e5e 0x20c088837710ce 0x2d44568a6482e3)))) (q (q (q (w 0xec439784bd02e2 0xddc587822b0106 0xec20b8c8670222 0x20c0b8872f171e) (w 0x20420b8c8670456 0x2c5c2d687f50dd2 0x13dc2d283db1192 0xcd4587844f05e6)) (q (w 0x8ac0b884670612 0x1b0c433811106ee 0x77c4848b0f048a 0x4441bb822b02e2) (w 0x4406588671312 0x8ac0b8844d08e6 0x26240888377060e 0x5c404188e510ce))) (q (q (w 0x5c2065c1110456 0x2f0a065c0cb0b3a 0x11a402882450b92 0xcd41ed83b1016a) (w 0x2c3c11589890612 0x1c020b8c11106ee 0x219c0b843078e16 0xf6c31e417197a6)) (q (w 0xc24122833509d2 0x113c1798b0f1312 0x77c065822b06ee 0x4440b8846d08ce) (w 0xbbc485844c866f 0xcdc08784730456 0x8ac598811102e2 0x199a041c0830196))))))) (q (q (q (q (q (q (w 0x20c08883770782 0x61c21140838196 0x17d2065c44d0192 0xd6400a410f809e) (w 0x5c623282cc8223 0x61e26283390985 0x61a004c00904a9 0xa94004422b82e2)) (q (w 0x3bc1b784828013 0x954226846b02e2 0xa96064865d054a 0x1114063835300a1) (w 0x253c3e542cd888e 0xcde18b82f085df 0x144219cc35d0d71 0xd4e1af82f1071e))) (q (q (w 0xdbe436830d1119 0x23b2211c4a71465 0x2f1432e41118222 0x21642a68aec8b17) (w 0x2b2c2e488b11056 0x143628682568b53 0x5622fac2731699 0x81c40e463d8242)) (q (w 0x81c40d46679006 0x81c41146c39002 0x11a40a046e99012 0xe1c5498445089a) (w 0xf941ed8acf07ba 0x18f631e8a708283 0x52397c8d1110d 0x5040ad4867812a)))) (q (q (q (w 0x21243b2884a8283 0x1f3c206885c915b 0xc5c00a485d969e 0x4ac39248d18136) (w 0x239606f810c8e4b 0x2b043f84909885a 0x12ea485c5d1101a 0x26ce56d89858202)) (q (w 0xdf2181c3031215 0x77c4a8490b86ae 0xbc01684dc94ab 0xd5c232837c89bb) (w 0x4241154a678a62 0x14cc594410980a2 0x4261d486250212 0x422115c2ef1031))) (q (q (w 0x1d9414141098abe 0x1f52115c8490456 0x299a141c8231632 0x77a177c5310106) (w 0x175459b462594ba 0x29c62ea87e294cf 0x8aa549c5c90f7d 0x12641d482ef0212)) (q (w 0x16bc110820f044a 0x28f2084c3030a02 0x2e7c084822b8b92 0xbbc0f28ad28213) (w 0x18641d485a50bda 0x299a51ec52f08ce 0x2b044014ac58eb2 0x2b1651e8ac50b4a))))) (q (q (q (q (w 0x2b143f487590fdd 0xc0c2808109147a 0xc0e2d38ad28213 0x17243fb85a70e6d) (w 0x42608485a30212 0x254219bc35f066d 0x3244a3450188d6 0x1fa60848bd48e6f)) (q (w 0x73e0ef81cf16c9 0x28f60848bcb1731 0x2e62562c0c7088d 0x42451e87e90a5e) (w 0xc145d785ac8213 0x28f60b889508fd3 0x1724436892f10fd 0x1132565c10909ee))) (q (q (w 0xd5c35c4aed818e 0x2c161af87469603 0xb9611d810b05c9 0x4be09781890365) (w 0x50436184070dd1 0x111a0a0c5ad0b5e 0x1bea06fc4c501be 0x4be0c58733025e)) (q (w 0x2f520c4c3a705dd 0x9cc58442ef9596 0x21b2565c2a70dd3 0x2c2608484f70b92) (w 0x22345e4838714a1 0x16b423183e507ea 0xbbe58482ef0b92 0x2c242e489df114d)))) (q (q (q (w 0x2f2a177cbd505de 0x11b44314b098a5e 0x2cac2f64b0f88ce 0x2c6658482ee962f) (w 0x5b41de85d1023d 0x12fc08680af07ca 0x2cac12683a7098a 0x8a422385ed04ea)) (q (w 0x218c30c85a5158a 0x2c6458785a309ee 0x2a84177810909ee 0xc145d7411f9632) (w 0x16b413e849702db 0x42408f84f70b46 0x42658c8b9905de 0x111a08fc53b1795))) (q (q (w 0x14bc02885ed01c6 0x119c06f40e38312 0x119c2f685890452 0x17b4562822881bf) (w 0x38e08f80e28313 0x11a408fc2931795 0x169c200888085df 0x16bc27b892d10de)) (q (w 0x42446282610b5a 0x95c063811e8a77 0x19743aa86f5031a 0x2b1649685ae8b13) (w 0x22a2587c5af1189 0x16945624b198eb2 0x231c1778b829637 0xbbe08488c51632)))))) (q (q (q (q (q (w 0x11ac5c185331795 0x42446382ef1102 0x1bd42988b0085df 0x19742c4875504e6) (w 0x231c29d82ef1706 0x4244638a9b0212 0x38c13a8aa085df 0x14ec30d846701be)) (q (w 0x2b343fc40df85de 0x22a41fe85a5102a 0xbbc2d1888101be 0x20b2071c109118a) (w 0x9d40c48b6512da 0x6262d288150c36 0x7440c48b091541 0x37c45483fd01c6))) (q (q (w 0x14ec17785a31102 0x37e24c8109118a 0x38e0848bf31189 0x22a407185a70c4d) (w 0x22a2071c10901be 0x13dc43780df13be 0x37e08488c501c6 0x38e2d2892d0b61)) (q (w 0x12fa084c5c91119 0xf6a0c4c465074a 0x12fc19882ef882e 0x48e0c681228a63) (w 0x1182299c05502ed 0xbba230c0450df2 0x4ca177c4970632 0xcf2099c4630d5e)))) (q (q (q (w 0x4cc4e7453b873e 0x2f5c27d85c905de 0x169c115413381be 0x229c31d87da8457) (w 0x128c56742ef8b92 0x16bc103882b0b13 0x8ac20f85c91026 0x37c27d8bd70266)) (q (w 0x8ae0998bd705de 0x172408483f1114d 0x4cc5eb822b0b5a 0xfac512888e8267) (w 0xf942d388810276 0x13ec5eb81330b5a 0x169c440422b81be 0x118c35782b485df))) (q (q (w 0x253c44787651102 0x20542db821d0fba 0x4cc5eb85af0456 0x2f5c3ac82ee8457) (w 0x1d1c28042ef9152 0x16dc2c48afe8c4f 0x1d6444084290b5a 0x8ac45484fb05de)) (q (w 0x18ee09980df17ae 0x205431d8afd0fb9 0x4cc11588a905de 0x8ae2d2813397ae) (w 0xbbe0ef853712cd 0x1ca426c87270af5 0x133c38387091242 0x1d94402463b8a9a))))) (q (q (q (q (w 0x240445646f99006 0x253c1de46f98df2 0x168c11585af0df2 0x1cd450e47278266) (w 0x44c4e24735818e 0x7fc1de81138132 0xec11585af0df2 0x253406f84fb09fa)) (q (w 0xef609987270b46 0x4cc393c4670d5d 0xbbe17786be938b 0x1afa50ec1330bda) (w 0x28740db84730e6a 0xef409989c50c5a 0xbc437d49c581be 0x2c0448586f10662))) (q (q (w 0x20c595847106ae 0xef44e286bf0346 0xcc609980df09f6 0x214c485c9011019) (w 0xcc41de8b98938b 0x42c24c81868663 0xdf20c3c4670c3a 0x128c14143bd873a)) (q (w 0x28c1fe8809040e 0x28742c48666943b 0x61c11585ad0b5e 0x37c27d81330662) (w 0xcc40c3846d1416 0x90c06f84fb0266 0x3844a388c88b13 0x4142d680bb00f6)))) (q (q (q (w 0x8ec01d8589036e 0x13ec0998331030e 0x16264a680df09fa 0x2982450c5d11141) (w 0x61c45085a30eb2 0x13ec09983310b12 0x168c464458981be 0x2ec07089469143)) (q (w 0x1afa070c1b7020a 0x77c0f281cb025e 0x20c121833708e2 0x13ec09983310b12) (w 0x107c07080df09fa 0x4cc198823b0076 0x38606f84fd09f6 0x1bc435c83530df5))) (q (q (w 0x72c1a9812e866f 0xcda097c27503be 0x1754420812f06ba 0x37c27e81330106) (w 0xbcc1c1833c825f 0x2104319830b12a2 0x175443e88c90e32 0xec05d806b00f6)) (q (w 0x2e1c45e854d0476 0x37c27e84fb030e 0x11cc29b851b1116 0x38409781b7020a) (w 0xcc40998589115e 0x3dc3a485f2866f 0x19ec3b180c30dda 0x8431c808d00c2)))))))) (q (q (q (q (q (q (q (w 0x175438484cf025a 0x23544af40f785f6 0x3dc375871507a6 0x17d403588290c66) (w 0xc3c42080c70d6a 0x10a443e87190baa 0x11cc082833707ca 0x146c29a81b7019e)) (q (w 0x3845c3888b025e 0xcc40c388a5086a 0x1e743ba84fb0266 0x153411588110f7a) (w 0x162445780df117a 0x3de090815c81c3 0x3862c480e11731 0x1f12097c18b0e65))) (q (q (w 0x1f52198c8090816 0x87419987cf1336 0x8ac2d685af0662 0x4cc233846d01c2) (w 0x2a142d643318946 0x38409984670662 0x17443eb43318486 0x102c2028874866f)) (q (w 0xcdc5408a608a6b 0x16263ac87d4866f 0x168c19bc337101d 0x14d42c487ce8beb) (w 0x17d235ac5ad0b13 0x38411581330662 0x77c29b83368663 0x88c2d7433788da)))) (q (q (q (w 0x27fc2d188028a6f 0x8742d745f58f8a 0x1f3e2d187d08de3 0x8743e58983092e) (w 0x16b42d7890107ca 0x38419881b70bea 0x1cd22fac1330456 0x168c2c441a38346)) (q (w 0x3842fa87358b5a 0x125c29845f58266 0x8743e5861d0f9e 0x16b42d7890107ca) (w 0xcc419b85f5101e 0x13ec099822b01c2 0x4cc070873501be 0x384177813281c3))) (q (q (w 0x133c01084cc8457 0x8ae115824285df 0x1afc0db84730345 0x2e6407081330456) (w 0x2c6c09940e181c2 0x20520d1c0e1118a 0x61c2d287dd0de2 0x231409984fb0346)) (q (w 0x8206fc0e101be 0x23f437a418780da 0x2372097c18b025e 0x24e2a785730126) (w 0xeda0a3c14709b5 0x2dfa0d1c1e10996 0x4cc2d180e101be 0x136c0da857c81bf))))) (q (q (q (q (w 0x38613d872d0a9e 0xbd2099c75915c1 0xa0a0dac0df0aba 0x1d644648259094a) (w 0x520f0c5ad0b5e 0x12942fc422b812e 0x2f2c2c38a0b0507 0x6d606f855d036a)) (q (w 0xcc656982f58b4e 0x17e219bc6130845 0x14c625384cb8aba 0x17d62ae89b90a01) (w 0x13dc2fa84a51155 0x37c30881b50662 0xbd427b8ad2836b 0x37c30881408663))) (q (q (w 0x129c0da833105ea 0x129c06f84cb01be 0x184c298414181be 0x108a0a0c14101be) (w 0x5060a080df0b0e 0x78456782591039 0x9f429a88c909ee 0x16b42d786b507ca)) (q (w 0x13dc18141b58c22 0x37a0f0c5ad02b6 0x37c211814101ca 0x2ecc2d3870481cb) (w 0x6d42c180e501be 0x18440f040e581be 0x282c06f80e5094a 0x37c07284a50c22)))) (q (q (q (w 0x37c19b80df0846 0xaa42b285fe81cb 0x6d630284ca8283 0x230c2c38bcb16d9) (w 0xd7431340e581ca 0x37c072842283c3 0x966302842281cb 0x204a072c0df01ca)) (q (w 0x9f643f888d142e 0x37c17ac56b0a21 0x7fc0fd430386ba 0xcde1bd84448663) (w 0x26fa265c8cb1161 0x15ac1ae8303066e 0xc0e06680e501be 0x142a298c1cb05b5))) (q (q (w 0x694145450b86ae 0xd744df41a58372 0x14d61ae87468517 0x13020cbc38f032d) (w 0x15ac5374107820e 0xe2c17880148b07 0x89c04f4587871e 0x17e42f488ee813f)) (q (w 0x17e22fac30301be 0x15ac2fa46058c12 0x253451645f581be 0x168c07284fb1416) (w 0x240a313c0df0606 0x189c35ac0db08ce 0x26fa181c0df0606 0x1c40c346278a16)))))) (q (q (q (q (q (w 0x210237ac3b5030f 0x17d40f947058bb2 0x2b6c57a43038606 0x111406b844c8beb) (w 0x1f3e101881081af 0x17e23eac0d908c1 0x15ac302480f832e 0x11941a784449197)) (q (w 0xf6c1c380d69207 0xecc3ea83b681af 0x25ac0c947d59256 0xf720c9c303019a) (w 0x11a403f40d781ae 0x2e405d8871012a 0x13d401f810b085e 0x1b4a05cc22f09e6))) (q (q (w 0xfc11f810b085e 0x2e605c84f309ea 0x3344b581931799 0x172445941938606) (w 0x260e307897a90e3 0xc0a4cdc60f1749 0x67449949b98b42 0x248448f84cd0cca)) (q (w 0x123c36586c90e12 0xe6407989f7140e 0x1de443682f9061a 0xf9c45f87bf0f3e) (w 0x20c20cec8a7111a 0x173c41a89339016 0x15141e285291316 0x14b429587d493ef)))) (q (q (q (w 0xfa43328a110e2a 0x170440747d585f2 0x22ea2e0c30301ae 0x18ea059c0b30a8e) (w 0x211231dc8c70756 0x67443f480f8b9e 0x281e1bd85429177 0x223213ec27d0fb5)) (q (w 0x22fc43f886d0faa 0x231a50ec7790f7e 0x1f54530c8bf0a9a 0x1efc45f886d111a) (w 0xe1c5e04a6f8ef2 0x20c2542c447088a 0x14a42e788390aa2 0x22ee45d898b078a))) (q (q (w 0x1f8c41784950ff9 0xf1429485cf177a 0x87c590449589f2 0x1aec14b829502ce) (w 0x1a7434c82bf0d16 0x1dec10981c904ba 0x229c40983ab10b2 0x1e7c3df88bf0fee)) (q (w 0xc9427c84951086 0x27dc50e421f9176 0xb243fe42958a8a 0x14a42e787e3105e) (w 0x15ac26a4297878a 0x1fdc40988590d8a 0xa5427c82971086 0x2e3c30682910bf2))))) (q (q (q (q (w 0x260c2e0821f0956 0xc0c4dc8193086a 0x15144e6421f97a6 0x20c417c87fb1422) (w 0x14a42e788351066 0x2f4c1818193078a 0x18344d787d4852b 0x21b4446819d0956)) (q (w 0x1de43df88bf10fe 0xc0c0c98435052a 0x13e4146419d97a6 0x25042e2428d8606) (w 0x514066899b10b2 0x1fdc41588130406 0x67427c828d1086 0x87c5e981930606))) (q (q (w 0x167c5e985c11372 0x8643e341938606 0x64c265419d8406 0x87e59a8a048327) (w 0x20544378a190ff1 0x20145018800851b 0x16740c942959006 0x2dec44441938606)) (q (w 0xb2659c88a6857f 0x1f6a181c8711161 0x22345bd885916c6 0x1f743b38814878b) (w 0x1724454449590b6 0xd1c1a244cb914e 0xd1e218803b0762 0x17065e9896b0199)))) (q (q (q (w 0x1f245a083470fc5 0x15443b387411062 0x2ef441787fd0046 0x64c2e7883308a6) (w 0x17062d08b390b82 0x17062e0800d17a5 0x2f4c2e0899b0199 0x2a6c30f84228b83)) (q (w 0xa4414b45c58b82 0x168411982e1171e 0x17142e081930b8e 0x202c418842b055e) (w 0x2e3c30685f90a8a 0x20ec2298a99106a 0x262c2e285c10b9e 0x2e3c1cf82ca852f))) (q (q (w 0xb2e311842b0b8e 0x188c217823f0b8d 0xb2c2a2893285c3 0x114c54c88350bf2) (w 0x64c2e7883b1066 0x170414b86230b8a 0xa5e30689808327 0xa5c53e42cb9532)) (q (w 0x29f42e782ca852f 0x340c9c5c10326 0x145a0c9c193175a 0x9042e340498092) (w 0x131447284488597 0x114e28e86d68893 0x22cc4548a0910dd 0x170644088c1111e))))))) (q (q (q (q (q (q (w 0x10741ee88d107b5 0x64e2ce81928b8b 0x187e48c89710b19 0x187c345c5cf10b1) (w 0x1ff230fc1931192 0x2324420882f12e2 0x269230fc1930c3e 0x52c26d46c58326)) (q (w 0x17ca2aac5550ef7 0xbba2abc29f0aae 0x22f43de879d0a3a 0x51e2a781468f8f) (w 0x244a3e4c0ff0969 0x2ec43628a730ad6 0x26c230fc61f0326 0x51c31846c58476))) (q (q (w 0x51e31b864f11ba 0x22dc2ea88cb1189 0x6c434945d98bb2 0xb9e1b082e68363) (w 0x36a1b0c1db11a5 0x125c14b40db8936 0x103e2078a50852f 0x3e2059c4d70165)) (q (w 0x11443a140f9894a 0x15d61ff85748c63 0x92005c4030015 0x117c29f402587ce) (w 0x2964f280a48a7f 0x16d2349c62110c9 0x85453c45b58032 0x9b6102826c8e87)))) (q (q (q (w 0x2daa0a1c2150285 0x1f560f6808f011a 0x2ca3fdc4a10bf1 0x15c2da40b38ae2) (w 0x16d61f38ac680af 0x187a136c3e704d9 0x187e0c9884103b6 0x2c2a418c52d1695)) (q (w 0x2af4418863715b6 0x173c2ec88c2906b 0x17660c988410c3e 0x29a230fc19314c9) (w 0x36a41dc42d0752 0x22dc35f88c50ad6 0x176430f81930e0a 0x173c2538be681b7))) (q (q (w 0x2bd417745d98bbe 0x36c2ec800c8c3f 0x1afc2ce89b48d7f 0x210a35fc0db0bb2) (w 0x36c2ec86bf0b3a 0x1afe2a384528bb3 0x10c401d84f91565 0x21c64be81f890cb)) (q (w 0x2e6a444c5cf1369 0x222245dc23f0862 0x167446c48cb8b3a 0x74453648d1908a) (w 0x13d416548d38c42 0x8f611e8a309227 0x210406d84a71761 0x146c2c940db8bb2))))) (q (q (q (q (w 0x1bbc13d895e8b27 0x24ce06d87529233 0x16324a0c109111d 0x36c42088110b4a) (w 0x5740bd40db9266 0x24ce2e4882a8b1b 0x47a211c60b0845 0xad44b8c35d15da)) (q (w 0x108c2d580db12fb 0xbcc49449818b3a 0x13cc432833b0ff2 0x1cfc33b886f0862) (w 0x223c45488c708ba 0x19de24288b31102 0xcec1d582f30bc1 0x21b4279843110ca))) (q (q (w 0x229c43f83c51406 0x146c225844f0b92 0xad408f8bcb018e 0x19dc1c485ab01b6) (w 0x108c4c08383071a 0x19dc084859d0ea6 0x108c4c08383071a 0x7721e2c59d0ea6)) (q (w 0x43c5034677830e 0x160e47785830e7f 0x21e61e285cb10f2 0x1b844a486f50999) (w 0x8c1f387410e16 0x214c44387990f72 0x2ce42e5845d116a 0xf1443c8583153e)))) (q (q (q (w 0x27a437a89488b07 0x17943a0870b0dc2 0x230422e82670a52 0x1e843e08b8910b6) (w 0x160c2e484cb1102 0x2aa43274583878a 0x942ab80270cb6 0x1bd6380872b0e92)) (q (w 0x8cc3ed83ab13ad 0x25940fd81ff046a 0x257c040813d11aa 0x1a6c37687171296) (w 0x14fc38c830f0dea 0x22fc1f388c716f6 0x1e7c3df800d14c2 0x22c443f88590ef2))) (q (q (w 0x16ac2c1888d114e 0x94428a41fb878a 0x23b4226810f140e 0x129c5dd835d0ad6) (w 0x248408c88fe846b 0x18cc17386dd0a0e 0x19f433f8071161a 0x151c1f388dd1562)) (q (w 0x205411a87e08233 0x36c0fd88130b92 0x50a0fdc3c50b56 0xeae37086730d36) (w 0x15d405480fb1691 0x1bc5b784b50ce2 0x16740fd40fb8206 0xe643898a7e83f7)))))) (q (q (q (q (q (w 0x8043ea43c58a8e 0x2cfc4ec4575853a 0x12b40e180fa8b07 0x3ee10a857b0afa) (w 0x12b6384892b1069 0x15fa338c9850c6d 0x12e215ec5f3057a 0xaf425c467381fe)) (q (w 0xaf63a4872b0e02 0x124446e89b30a71 0x1cac2bf81c3057a 0x191416242bd8e02) (w 0xc3c26c467d8a72 0xdc09481668cff 0x15fa094c6490c9e 0x19ec06146498a72))) (q (q (w 0x19261cc86488187 0x19ee14c81c30589 0xec2389c2650c6d 0x10f61218353087a) (w 0x281c1bc8aa50ea9 0xdc23ccc43d0a86 0x1421b8c543140e 0x1adc46347b98a16)) (q (w 0x7ee2d081fa8d6f 0x196c09481c50c9d 0x1d2c58680250546 0x9ec49587030d1e) (w 0x23c38a871b0e3a 0x2a5c26d89f1010e 0x961f38203028a 0x20409e89191295)))) (q (q (q (w 0xa9c117895d03ee 0x1964136408f918e 0xd2c37586f30d32 0x13e44328346838b) (w 0x1f6c01287f704db 0x21b40478933038a 0x1e7c45f8a6101e6 0x1de44638b7b0f7e)) (q (w 0x36c12388b11026 0x28a426581fb0b56 0x285c4b185e4804b 0x2544fe87dd04b6) (w 0x257415388f1002a 0x9a40708650811f 0x123c37182fb04d6 0x244450b863315d6))) (q (q (w 0x3ce3ee806f040a 0x1c1c2228969145d 0x1fe431e89d9140e 0x13c1ab8799011e) (w 0x25740fb86e90102 0x16ac06d82a7045e 0x132c514845d07ce 0x230429481fb0b3a)) (q (w 0x20b413680f2811f 0x1704294808f0eae 0x1df43d087c11182 0x11743a985c91166) (w 0x132c51483e7004a 0x16742d580db048e 0x16ac06d859d046a 0x7143ed4025826e))))) (q (q (q (q (w 0x17f2047c7bf1056 0x9430782a9094e 0x16840fd85ab01b6 0x13c2af8b68804b) (w 0x36c15386e9009a 0x1332079c1fb0b56 0x74427a85450b26 0x1bac00b89f10e12)) (q (w 0x22ec43682bf05f2 0x204c3bc8b7b011e 0x1f72047c3e70c42 0x80c1468ad91176) (w 0x7163fc882d0256 0x9a627a88d312e1 0x23c22e85c90389 0x9a43a9824707ce))) (q (q (w 0x942ce80f30606 0x92c2d580db03f6 0x167451485ab01b6 0x94211859d056a) (w 0x167408440258b42 0x2aba047c025111e 0xaa42ce888d1776 0x36c0fd8025011e)) (q (w 0xd419640258b56 0x14b415e86e10d9a 0xfec1cc86d70a56 0x298443684cb05f2) (w 0x1efc3cf88bf1486 0x21644588779118e 0x28c120859d0c56 0x1a6c0d1403582be)))) (q (q (q (w 0x14ac29682bd0dc2 0x1c4a047c3990dae 0x237407d87430332 0x2594248829d0cf6) (w 0x1d241198add0b52 0x290c35e87010e56 0x40c047886d0756 0x2984037821507fe)) (q (w 0x1efc3cf88bf0fb6 0x22c44098779118e 0x1674265862b10b2 0x942d5815f006a) (w 0x3ce2518af6806b 0x9419c84a30b89 0x1bc1ff808f10da 0x160c28d80f30fb6))) (q (q (w 0x1adc3fb8a610426 0x231c3df879f117e 0x216445888130ef2 0x9401a859d0996) (w 0x23e39b8ae8806b 0x10f439f84a30ea9 0x66604c86ce81f7 0x146c2e4855110dd)) (q (w 0x9407d808f0672 0x3ee01a85df0996 0x177c26585c90929 0x18ac07d8a4f0347) (w 0x111207dc0350bbe 0x29ca0e2c3db070e 0x3cc5f141fb8e7e 0x3ec01a82470346))))))))) (q (q (q (q (q (q (q (q (w 0xd62d08a2b004a 0x50a079c9950899 0xd409b40fb87fe 0xd42518192806b) (w 0x245c3eb4035804a 0x128c4be41438f9a 0xd601280350b3a 0x11320d1c4a312e1)) (q (w 0x16745e942699782 0x166a01ac03504d7 0x15bc31081d109ea 0xddc1bd83930ed6) (w 0x31c2ce848306ea 0xd6418f844d088a 0x2a3425188f1002a 0x9401a822f054e))) (q (q (w 0xdec35c815883a3 0x1ba4027835712a2 0x167411781f7056a 0x128c0e88035054e) (w 0xd4c0474035804a 0xec401a8a850e7e 0x7ec19c4035804a 0x94251859d006a)) (q (w 0x167415a80250346 0xe2c134403584d6 0xa0c2fe82ad071e 0x23e25280a50b76) (w 0x23a052c2a90bf9 0xd425281930846 0x29bc4584025804a 0x223c405886e811f)))) (q (q (q (w 0x146c2a285c91166 0x68e294898e82b3 0x28a44b381590515 0xb8a0acc46502e2) (w 0xb320bac4ff02ea 0x6bc09c41d182e2 0x22c4405886c84d3 0x211a136c88d10fe)) (q (w 0x2124428884b1016 0x1fdc00587da851b 0x2e43f886d1026 0x1fda13eca0104f9) (w 0x22fc42c88130b06 0xa8e2c187f8853b 0x22fc00b82f30c75 0x5e01e8be31162))) (q (q (w 0x5c28d896709a9 0x23c0ac86ae802f 0x94255859d1452 0xf62ce82b5086a) (w 0xd0c179803b04f9 0x146c14e84f90676 0x5c44df8967071e 0x1abc1ae844f08ca)) (q (w 0x16844588a61073e 0x942ce803d0856 0x99c10a86e4811f 0x1724447885b0fba) (w 0x56627c83430076 0x172446082a310b5 0x15141c7851b02b2 0x11940b889bf12ce))))) (q (q (q (q (w 0xe7c357835d089e 0x16745148753011e 0x23e012803d0856 0x56601d824101cd) (w 0x9f6027846512a1 0x25c42ce808f0569 0xa764388008811f 0x12642ce808f0569)) (q (w 0x5d405d408f804a 0xb84085842f0172 0x1684004829d00ca 0x8bc15380250c46) (w 0x62413982de8013 0xa74004810b085a 0x8bc15380250c46 0xf2004c0250932))) (q (q (w 0x5a01ec59d12fa 0x12fc26381710216 0x10ac11e8693073e 0x91c2d0859d007a) (w 0x23c00480250c46 0xad2004c0250932 0x5c42ce838f0e8e 0x29f41c38419038a)) (q (w 0x260128009092e 0x242ec84970325 0x2601285ab0ea6 0x28d41da806f0285) (w 0x8c1f287410dc2 0x11a414a810d098e 0x1124146826d089e 0x15ac1c5838509aa)))) (q (q (q (w 0x5e24d85f90a8a 0xf626a89ad0bc9 0x1f9a032c5cb0fe1 0xb0416186a90382) (w 0x161c01187450c8a 0x93407e82670612 0x11940b880c904a2 0x1134263828d089e)) (q (w 0x10bc26a853d088a 0x5c2b5838b070a 0xab41488b5b052e 0x17e42a28193171e) (w 0x1674012849b0c1a 0x2400685a10ea6 0xf6133803c802f 0x1f9440c80b110a9))) (q (q (w 0xf4428878b0f5a 0x5640ec81b3024a 0x944033824d11ca 0x113422781710192) (w 0xe2c25f84c70a7a 0x5c215839f0ad6 0x17e41568b5b052e 0x64c1238b8f0c1a)) (q (w 0x1d4c2ce80250936 0x108c004800d0b42 0xe1c26f40098012 0x2e5c42d40178716) (w 0x1d542128014804b 0x111201ec65d0ad2 0xf415a408f86b2 0x189439f403d8012)))))) (q (q (q (q (q (w 0x167401e40b194d6 0xf405882b4807b 0x239a01ec0090b3a 0x541d880b18642) (w 0x16e416e40b98012 0x5421282b4821b 0x139c2b184df0642 0xf42ce82a50012)) (q (w 0x4960fd8a6a807b 0x19740878a771741 0x168409280b90192 0x2e2092c0090b3a) (w 0x2e62ce844d0192 0xe2c00b83871729 0x2409282a70172 0x15a4474403d807a))) (q (q (w 0x49615a80b986ba 0xf601e859d0012 0x120c0c880ef0e65 0x16744be40ef821e) (w 0x5c4222403d807a 0xad41ae85690a6a 0xf601e859d0012 0x43c53b81910e65)) (q (w 0x20c05880150b16 0x52041c4990a7a 0x1cfc1bc858b0162 0x12640418a6b137e) (w 0xe341c884df0712 0x49400485a1007a 0x137a041c59d0012 0x139c092c38d0722)))) (q (q (q (w 0xf400480830287 0x8bc127810c8107 0x14645438371054e 0xe44535853502ae) (w 0x167427788270712 0xf40418137024a 0x4dc00480b90012 0xf6004803d0286)) (q (w 0x2424d860d12ad 0x137a086c03d0107 0x540a1c56d0642 0x20fa0acc03d0012) (w 0x16f4073800b0b96 0x2e44ab803f0b76 0x138c0a8897711ea 0x15b426f83230142))) (q (q (w 0x16840ac8009007a 0xd3c47a80ee8017 0x1974226856d06ba 0x2401e800f0192) (w 0x2c447a83b0807f 0xf4004856d002a 0x255a073c10d007e 0x2401f800b0b72)) (q (w 0xf4253810d007a 0xf425380e68017 0x13842e185fa807f 0xab40aa856d126e) (w 0xf4004800b007e 0xf60a984e28017 0x255a01fc5690515 0x1bf425c40e7894e))))) (q (q (q (q (w 0x436345882e81df 0x556253856b03c1 0x99c011820111b5 0x5d62b088e282b3) (w 0x133c55c812b1021 0x15b450741898e16 0x6462d184a70b3e 0x64e23180170889)) (q (w 0x6420d9c56d1765 0x2dca0c9c4a70326 0x169c43483610b62 0x1804308861302b6) (w 0x64c2b089fb0bf2 0x64e2cf84a70366 0x4440a8856d1725 0x64423184450cba))) (q (q (w 0x64c2cf8503094e 0x13ac2d3875c8223 0x2ee4154859f13f6 0x44608884a70326) (w 0x4442b384a703c1 0x27ac408411196ee 0x64645b87f510ae 0x23bc2b3853508d5)) (q (w 0xf6a088c1110327 0x265451141d9929a 0xc8c1f183db082a 0x33408884a50366) (w 0x22ba088c1930b46 0x22dc45288bd078a 0x22f428e886b1116 0x6bc2ca4193916e)))) (q (q (q (w 0x16c20e6c1cd02fe 0x126c45541e1919a 0x167c5b9859f094a 0x3fc29c41fb8b46) (w 0x93e2cf88aa849b 0x1114136c38b141d 0x2ddc2d1859f03f6 0x15945d981e0851b)) (q (w 0xa342d381fb02b6 0x184c0a0415b8b3e 0xa340fd815b0283 0x3320adc5a3019a) (w 0x10544ca85651766 0x168c0ad81c507c6 0x11142238387051a 0x15945d9415b83f6))) (q (q (w 0xf8c20a80f2838b 0xab41c78beb0716 0x167c3178a0f0bfa 0x21b420385b2851b) (w 0x229c42c8813042e 0x1c8a14ac15b08da 0x71414a81e10b96 0x11b412781fb051a)) (q (w 0x56c23680cd02b6 0xe1c0658252838b 0x9c42d683e507b6 0x93c23581fb0552) (w 0x1f6a065c1c502b6 0x2a9c436881314a6 0x7ec06580d7082a 0x169c127815b08da))))))) (q (q (q (q (q (q (w 0x56e2d18b728197 0x1b02065c0cb0b3e 0xe2c5d941c58b46 0x27142e581c483c3) (w 0x168c2cf8b730b4e 0xa3630a80a4838b 0x168c1468aa70d81 0x71606581fb038a)) (q (w 0x2dca14ac4271649 0x103c2d1859f038a 0x32c2318445070e 0x6842ca40cb83f6) (w 0x167c50741c58a2a 0x32c2b584a70b46 0x129c4a680d683f7 0x32a06bc24f03f6))) (q (q (w 0xe040e2415582aa 0x11bc23580f90526 0x93c2ae88ef06ba 0x4442cf80e50196) (w 0x32a06bc0d702aa 0x32e06b846311de 0x168c461815517c1 0x16b2065c59f0196)) (q (w 0xec27e40d7949a 0x9b2088c33b067a 0x129c2cf84450b46 0xe3c1c2811082ab) (w 0x167c2368a0f0ada 0x129c0aa83bf0782 0x289406b41118196 0x129c0aa83bf0222)))) (q (q (q (w 0x167c0ad859f0196 0x44611d8a7481af 0x16ba06bc0d716ed 0x7840aacb73119a) (w 0x169c2cf85a3051a 0x35c231849b088a 0x1f1206bc5a3019a 0x35a0adc33313e6)) (q (w 0x14d406b41e191de 0x35c0f0846b0ad6 0x39627480e481af 0x2ecc2cf85a302a9) (w 0x2ddc06b8565094e 0x3340a080d682ab 0x169c25385a302aa 0x7120aac8ef0283))) (q (q (w 0x11bc14983a106ba 0x3940aa855d08d6 0x5042cf80cb01ae 0x141c17384cc8197) (w 0x2744183899c81af 0x22f4452888b10fa 0x21ea072c86b116e 0x16b406d4141910a)) (q (w 0x7160658a0a82ab 0x1b5434a818301ad 0x149400080450cae 0x1c2438f87c70a4e) (w 0x22bc2a387bd0eea 0x20a2000c8bd0a3a 0x20409e88d503fa 0x1bac38a83d311fe))))) (q (q (q (q (w 0x1c6418787bd0eea 0x93425c40d78a8e 0x1c0c39483991356 0x1c3c384845b08be) (w 0x2324192899d01ca 0x22943de879d0eea 0x22f428e887d10ae 0x169440840e5916e)) (q (w 0x7862d286f88307 0x21f20fdc37f16ad 0x2c34000424d8b5a 0x22f412380d71256) (w 0x24e43904001915e 0x71c29c8119161a 0x1ca456e857b0afa 0x424788dd095a))) (q (q (w 0x1e743ba82470a3a 0x22bc45e85470f7a 0x7dc04f81fc8003 0x35e2478b90813f) (w 0x211a08cc3170139 0x4408c41f78d46 0x93e17c886a8233 0x2c2136c4a71661)) (q (w 0x23e065808f0886 0xe1c058c5e90889 0x23c00a815109ca 0x16b445e408f8bf2) (w 0x116c257867c851b 0x1614247871108be 0x93c072899d06c2 0x22dc42b886b1022)))) (q (q (q (w 0x1e743de88a51116 0x291c46481c50eea 0x129c4fd826d0522 0x32c464828d0196) (w 0x3962d284a713f6 0x25da146c0570659 0x99410f429789e2 0x18fc35e872b04c6)) (q (w 0x1e743ba88110312 0x1fd40e488290412 0x215c2a5851d0b4a 0xa440e288a5116e) (w 0x62613680e5052e 0x22f442a87610fe5 0x39414b81890413 0x6420c4c4a713f6))) (q (q (w 0x6240728297038a 0x39414b82090b4a 0x6cc2b684a713f6 0x1d943c840e5894e) (w 0xac1ea87908313 0x7140f94191805e 0x18244ab40e581ca 0x14e2072c4a701ca)) (q (w 0x25142be857b01aa 0x147c56140d59646 0x35c14c88dd01aa 0x15f20d9cb23128a) (w 0x7aa0f9c1c70a42 0x182104c14b0532 0x23403686390186 0x1dd43e388310a4a)))))) (q (q (q (q (q (w 0x35c38485710f7a 0x2c3406d8247086a 0x21f449588c9114a 0x2372061c88b0196) (w 0x270c4d188df0bea 0x1ab40f989e10aaa 0x1bbc379872d04f6 0x1e743ba88c90186)) (q (w 0x32c43e88a50f7a 0x22bc2a388571116 0x1cac0f940c39256 0x19fc0a580070e2e) (w 0x1f540f58003000a 0x30c0c140038a8e 0x151c0d98002800b 0x18da001cb0d01ae))) (q (q (w 0x2ac446e857b0a3e 0x2b942a381f30aaa 0x1dd400186e70d42 0x35c42b87bd0f3a) (w 0x22bc45280cb10fa 0x1c543948183116e 0x232400286a50dd6 0x32c4458829116e)) (q (w 0x60a001c0e5038a 0xe0e2800306c2 0x714001890f1179 0x4f449b4003894e) (w 0x1c5c3ec88ff0462 0x19d434e872b01f6 0x3843fa857d0dc6 0xc9428e89eb0386)))) (q (q (q (w 0x1ef43ba81930002 0x22bc45b888b114a 0x232421a88bd055a 0x20442a2887d10ae) (w 0x129c5d982590b4a 0x32c00180e501b6 0x18240524001838a 0x394253800102aa)) (q (w 0x2012000c0cb1192 0x572001c81f040e 0x2dca002c6c5023a 0x1452000c001038a) (w 0x23b452a85eb0316 0x1e2b585f906ba 0x113408780c70f71 0x1c2b5835d11da))) (q (q (w 0x30e00084a70196 0x292a06bc54f0ef5 0x2bbc27040e180d6 0xd742ad8535153a) (w 0x1a6433b83b281cb 0x2f417640fb9256 0x20440b786cb04ba 0x16942f588570d46)) (q (w 0x2104065887d0c0a 0xd7428c81810522 0xc2c18d886b0a86 0xcdc45e8aef09ca) (w 0x29ac29a80e50a32 0x2d842b385f906ba 0x30c0e288a501b6 0x625380cb0002))))) (q (q (q (q (w 0x30e42781f710a9 0x25c20f808f163d 0xf6c492856d121e 0xe2c058408f8646) (w 0x17a41c58282812f 0x2744ca865d089a 0x2c618c8862813b 0x36e0cb82af1471)) (q (w 0x76406580b10001 0x23f2058c001094e 0xc6443540e58526 0x21f419188af0d7e) (w 0x22f400388b70196 0x26542f48446821f 0x272047c0e7011e 0x22bc35f886b083e))) (q (q (w 0x43c49283db011e 0x22dc065887d117a 0x4253890f000e 0x2dc4003c0b1114a) (w 0x23e05888b70162 0x32412880e50df5 0x2eec11a88e9018e 0x23c2b5835d128e)) (q (w 0x1c05880010196 0x17f404b8bb2800f 0xcc5b6408f855a 0x129c003808f1186) (w 0x22dc38280078162 0x92435140338162 0x145412e886b0302 0x204442b830b0632)))) (q (q (q (w 0x181407c80bd0bd6 0x251c47785a50522 0x2eec2b5835d1442 0x129c01981b5117a) (w 0x32c43e88a50002 0x605880071082 0x4461800717c1 0x1e2ce80018162)) (q (w 0x4065800b0199 0xcdc01f4033800e 0x1c0ba835d14d6 0x425380090066) (w 0x23cc42c40018196 0x214a004c82b000f 0x1f6a019c82511e6 0x44a788590a6e))) (q (q (w 0x23e06589ce807f 0xe2c1c784bd1791 0x2404bc2ad1766 0x36a004c0010936) (w 0x181c0478009007e 0x26000849b0c2a 0xfe000849b0d69 0xab44ca408f811e)) (q (w 0x65c492844d0836 0x17e41c7838b17d6 0x126c004808f14b2 0x23e2e580098002) (w 0x25a04ec0cb0e5e 0x185401980010936 0x27404780cd0002 0x17f2019c0090bbe)))))))) (q (q (q (q (q (q (q (w 0x106c079408f855a 0xe3c5f5838b124a 0x126c047809d0bf2 0x177c06680330002) (w 0x1ca42c040098012 0x22dc01f8b708067 0x184414540098012 0x181c24d89030ad6)) (q (w 0x126c5d280090002 0x20a004c0090002 0x600080090196 0x2122004c24f10f9) (w 0x16b201fc84b07d6 0x20da041c0010276 0x23e58a8a9b0002 0x12ea04bc59d15a9))) (q (q (w 0x190c37f832d00ae 0x131a02bc6e31256 0x5ea04ec3850722 0x540508131029e) (w 0xa045ae80508163 0xd0c1a0810506e6 0x2f611d803b14c6 0x5f416d81f502b9)) (q (w 0xbac228889a8193 0x28a43b28bd68197 0x10c42d280cd9282 0x230a06dc41f0852) (w 0x3962d688990b9a 0x421883e5050a 0x2a2c5be40e781b6 0xb7c15485a501e7)))) (q (q (q (w 0x407940f98002 0x2bc07380f90c12 0x36c11d83e50862 0x19c0b4809e81e7) (w 0xaa412a82db13fa 0x36c07381e701e6 0x2bc20f80ad0476 0x27e1ce833e80cf)) (q (w 0x2b6140853100a1 0xe144ad89550141 0xc6c05e834300ea 0x286033803b09e2) (w 0xa0402881cb0191 0x2852057c06305fa 0x32600980b10632 0x18c05783150681))) (q (q (w 0x1d403c80ab0192 0x19c11d803b00fa 0x17fc06640af8142 0x14416c82cf0602) (w 0x16340ae813502fa 0xd1400780950b4a 0xc541c783810162 0x4142d083191566)) (q (w 0xec0578a63017a 0x3e05080670476 0x18c2057c8c901c9 0x22644458b590dfa) (w 0x32c1da40b190fa 0xb242d680b0817b 0x406f40b19192 0x32e2d68bd68193))))) (q (q (q (q (w 0x191c5ac40db9192 0x22644458b11090e 0x93446482c90b5a 0x3f408588c90b4a) (w 0x8ec01d86d301bf 0x13e406480670102 0x3962d380a1001e 0x298a073ca3710fd)) (q (w 0x19c040823b01be 0x28400784f90192 0xc5419e40df8b4e 0x23c400a80ad05fa) (w 0x36c05882ab072a 0x19c040823b0076 0x28400784f90192 0x1e407285a7012a))) (q (q (w 0x1a22055c0df0156 0x2ac27c80cd0942 0x19c00785a70b4a 0x2ae2d280ab073e) (w 0x3240338a2d15a9 0x2ac00784f90142 0x1e40828a62801f 0x12a41ed40678476)) (q (w 0x3e2d2800e80f3 0x2f5c51487590995 0x28425480ae8143 0x2acc27884f90192) (w 0x8ec05b807d12f2 0x2862d2800f0076 0x2c4405e848716bd 0x232443e88991116)))) (q (q (q (w 0x25e446482c90b5a 0x8ec05b807d00d6 0x3c08880fd0076 0x2ae0ed87530b4a) (w 0x14409a81cb0d89 0x13c418d8343073a 0x36a033c0670076 0x25e40558001006a)) (q (w 0x8ec00780b700fa 0xf8403385a50076 0x5f2007c0a1001e 0x1611d803b000a) (w 0x2d42d685cd1131 0x10a421883e50002 0xf94065800f083e 0x27a007c00f0862))) (q (q (w 0x3a01ac2fd062a 0x72c09c400f8b4a 0xf2033c17d02f6 0x114443f403d89de) (w 0x1f6175889b114e 0x211204fc52b0ebd 0x2a2050cab5157e 0x115c42440a99286)) (q (w 0xbe443640ab90b2 0x2be5478882815b 0x2c644d85231129 0x2d644e85d5106d) (w 0x1724407800b15a9 0x20b40008820817b 0x33624684870197 0x36e3da80010f81)))))) (q (q (q (q (q (w 0x37e311842b0479 0x13b4072c12507b5 0xeca079c41d063a 0x11d433040f9815a) (w 0x15453d8176821f 0x12c0c586b2823b 0x4961a6843a8097 0x272a098c3a51521)) (q (w 0x58a09cc7090d32 0x13dc1a1414b8256 0x114456c41558752 0x5a60d681d682bb) (w 0x5be08184090975 0x286a0bac60f1441 0x60e2288ad70dbe 0x64e4398ae71105))) (q (q (w 0x8dc0cbc6230b8d 0x6d62508ba48367 0xac01681ef0f0d 0x44e01d8112838b) (w 0x21320ebcaef0a31 0x176c0ecc85b0002 0xec0aa41db8baa 0x89c5644155885a)) (q (w 0x8fc21085c683cf 0x42c216811083d7 0x7d62a488bc83e7 0x14423f81cb05c9) (w 0x87e37080f883ef 0x21aa0a0c1410965 0x21743ec887d0806 0x159c0eb8046844f)))) (q (q (q (w 0x8d62c4855283af 0x5ba11bc18d04ad 0x24ac30f416f8732 0x50443a423b8e12) (w 0xf542438a8e8283 0xe2c28b423d879e 0x84c12f42498a26 0x96630e85ec849b)) (q (w 0x97e085842d0991 0x25ea136c4a113dd 0xa1c451427b8942 0x1fb42e987f88503) (w 0xe8c26284990942 0x17243fc42838216 0xa2e2e687ec850b 0x42c17181ab02e2))) (q (q (w 0xa1214bc7f70f86 0x1f0c14182970556 0x23643fc42978fee 0xa5c16f82ab054e) (w 0xd8a14bc7c30216 0x414242818502 0xa0c1408296853b 0x1fe2140c7c30216)) (q (w 0xa0e15582a714e2 0xa5e3f18275173d 0xa8e16f81ab03a9 0x42c140828305c6) (w 0x68412942818f86 0xa120d0c2db03aa 0xa0430e87f70c2a 0x2aec0ff8ab7043a))))) (q (q (q (q (w 0x2540fc41d58fbe 0x25634881a10c2e 0x6863048bd113dd 0x2b8c3f182750129) (w 0xa0c2e687f70342 0x176c3f140958fda 0x1f0c14e80948343 0x2adc55d87df043a)) (q (w 0x90a129c1d503fe 0x17443f84281836e 0xa02142c0010ff2 0x31c1428a5d03be) (w 0x1f8c12987f70d22 0xa0c04a800115c6 0x1f0c55d8ab703fe 0x2560ea87df043a))) (q (q (w 0x2545cf861b039d 0x2adc55d8ae30fc6 0x73e0ea80010ff2 0x1fe455d8ae3052d) (w 0x1fda0efc1d50002 0x196114829300ca 0x31c03282430509 0x2540e781df169a)) (q (w 0x2adc55d8ae30fc6 0x1faa032c1d50002 0x8743e18ac912de 0x2aec15381ff0fbe) (w 0x6840ea87ef156e 0x6f2032c0650fda 0x183c3b740958132 0x2cf450f883c8343)))) (q (q (q (w 0x1a400a41bd8002 0x6f60de8aa080d3 0x26420e7c47b03c9 0x286a0eac30d13f2) (w 0x1b7c0b741df88a2 0x229c0b7886c84a7 0x5be45f88590fb6 0x22e2140c4a91465)) (q (w 0x1674141caa314ae 0xa140008136850b 0x208c066881e826f 0x145c1c381fa819b) (w 0x5a60bf8a7b02d2 0x5fe210832311ad 0x6520fdc59d117d 0x13b42e341958002))) (q (q (w 0x6540fd42858862 0x75a0cac1fb155a 0x105c32041d78e8e 0xa5e2b4897683f7) (w 0xa96085842d0981 0x1f6a157c60d0369 0xaf645388590206 0xafe42687670fa5)) (q (w 0x226c45384871119 0x9ee30a827a8583 0x1fa161c4510f91 0x1d400a40118022) (w 0x1de03b801480eb 0x52039c0730029 0x31400a407f8136 0x26e000813a802b))))))) (q (q (q (w 0x4ba062c56703ad 0x13740a3412f8002 0x229c1cc88be8277 0x2a605483b4828f) (w 0x2d420ebc41b159d 0x1d6442042c98ad6 0x210c2d188330b3a 0xb3e3ac8832859b)) (q (w 0x44a166c2cd1071 0x144a089c231083e 0x23c16641218242 0xb360008a8a811f) (w 0xb6e2ce884311a2 0x75a16eca8b1085 0x1ca44d542e7893a 0xbe429681c711f2))) (q (q (w 0x168c46c41c787f6 0x21143938ab485d7 0xb345e942ed8592 0xbb40de42cd9086) (w 0x8b417142cd859a 0x124433942e38216 0x65e117819685db 0x17e2047c2cd011d)) (w 0x8be309855d11f6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2089179),(1,7896026217644036898873),(2,574473698879504701157432172697),(3,1135012667536121911),(4,1117009269243183173),(5,136903896236219),(6,140204444532860),(7,905329640121639065),(8,954870335467126933),(10,873801142919995547),(11,15571149003),(13,983045),(16,210470662604424519479910858758),(17,14020088505352482988085),(18,139653681774656),(19,14093884489945752018975),(25,1873559574641508400),(26,1044947826982281352),(27,145140366901257),(28,145140367032329),(30,136904701305001),(31,7896161332229927804992),(34,15089778950057228369924),(35,1148547113099509926),(36,1062978718233215141),(37,1139541563380555949),(40,13691617436),(41,1823983139865886726),(42,12080996517),(43,464161267235808541433190455321015005577256),(46,10256777031044749778965),(47,12617996333166656446483),(48,1878015339741216787),(49,106663500767381),(50,810740300024061992),(51,574462515688425413388788842632),(52,873787398487720084),(57,873787398689071253),(58,873797844385079445),(59,959373384130699413),(60,140202229817542),(62,1135030266031145053),(63,968380584794800279),(65,1004423127654973561),(66,12618144951954359705625),(71,1523770),(72,10256632915856673923090),(73,533621239656033187857368314968308365524998),(74,1040451924875731097),(75,17047691482),(77,8228234261749543411801),(78,1153052911347630240),(79,14315182367881767813124),(80,17047437498),(82,1153061707239137467),(84,227807566732740204126902845448),(85,9298113881829974696000),(86,1135017065582338117),(87,8043744286523381202967),(88,1135035763588440154),(89,1144042955796766823),(90,139652607983706),(92,1058472920723447971),(94,1144052860529049725),(97,812161209585428508590482178112),(98,9408897950511454011578),(100,136355080093915),(101,100064014581814),(102,1008923976489754678),(104,841895944026637555944877654045),(105,11806208975238511067165),(106,500952138589626941808211514899806990598150),(107,1612350795918270511),(109,8456454161),(110,129660688624812113319378964),(111,1121520015763841193),(112,60755311598650549368700949),(113,9372085505711749931096),(114,1044962121640239302),(115,138553096568916),(116,105565801160856),(119,12654903335411560087584),(121,136904701567177),(123,126456052408487),(124,102767992727044730833797205),(125,69287875479875414630545204979186139142),(131,68010268698602297355378841),(132,138552827437142),(134,138551351525440),(135,68010268680586249377489056),(136,65289410719595254227607702),(137,67707778903700019390783641),(140,999917328266715318),(141,1878024136908111907),(142,594269254085536595229594140808),(143,132506923524252),(144,1071986469458206883),(145,1058448727910678691),(146,7018530795329408939721911490330650),(148,4326747475466501712712138131430251301357879300),(151,584378731015122533047078240382),(152,68010047306142167665787016),(153,1144053402029727841),(155,2040042),(156,15384985424573604732964),(157,487303126865500717627250107828621103202308),(160,7140002459411913190439479361077332),(161,140203303690435),(163,9298240000213807407177),(165,10920724722355467001894),(166,10846928735012546469922),(170,8892344063958369771673),(172,37782916774043986510127124),(173,819754098429468729),(174,29319808815912930834153497),(178,10920765254751643549704),(180,39881606814272593042975772238023000200),(181,70427050291551896889270432),(182,963886881912594521),(183,7140032174809002039936242764709980),(184,123709890977964),(185,1116998272919437369),(186,1148554809949479105),(191,1121523315238166681),(193,34155733495851972295204889),(195,25692219556204164505796614),(196,117655865040903),(199,8707921659766498492578),(200,188030850367495),(201,841865121067388864222605295636),(202,16712073328),(203,9187523507530461880503),(204,7932928714643200041113),(205,11806208971939237896224),(206,819738698890780713),(207,128657222492246),(208,1148554810150625467),(209,4612194975768721924169),(210,76171108344352201986490524),(216,15906611389),(217,9187523507530461880501),(218,140754603040993),(219,139104127639708),(220,1071985916615409820),(221,11806208974138999431207),(222,1917114),(223,1396176911138742319),(226,170436516577287),(227,34155733486841473700208685),(230,596759038582046463027678879880),(231,1139534415615500477),(232,8302034752696185479340),(234,3800452665933491150886),(235,1013431976378949785),(236,105561572720704),(237,12885426235),(239,1531277205727518793),(240,1139528367697559673),(242,139101912703165),(243,968378385771700377),(245,9445854489604284489881),(249,8301940162808614428822),(250,9150665994297548857451),(251,42539778817445652676091773640798077081),(253,123709488177302),(260,11437445232199427612719),(271,127248740574240971621597269),(275,1117009269243445337),(276,139104396091548),(277,968380583385440407),(279,1148550411970240705),(282,1117015867118518361),(283,1058449279075770522),(285,8458032227579773069853933160235014),(286,846816880043668548626879799366),(289,129758144463067),(290,1062978718233223341),(292,15839617194),(293,15033917536),(294,1878036782298505236),(295,1117002666804420677),(297,103065095523207541791662105),(300,9335115474518916210876),(303,77379554481075717200683161),(304,1144019869743693945),(308,130304208838818),(309,17047691450),(310,1148557008301465783),(313,112163139592379),(315,112162871140533),(317,140202833617079),(318,8670983146620136825019),(320,140754603090135),(321,16913350874),(322,9445854489053589078169),(324,1139541013624791229),(325,119858042740776),(326,446466584074770294668823205355655421820961),(327,1067481769648562348),(329,132507057873052),(330,77379554490089514330497177),(331,129208187412681),(334,120407798554664),(337,633897842784590576046870692000),(338,68010268698597898839400601),(343,140204444573921),(346,17047716074),(347,35893517129199707563795977033854673032),(350,9298167925029462835233),(351,539799891176140503749883502645),(352,9298167939327274745951),(353,871539107576431130094172905503),(356,140204713009377),(357,9445854489604351402137),(358,15101018170),(359,954865383704895546),(365,16711630906),(366,138553096355898),(368,1121523865665151129),(369,77379554359468630448930969),(370,77379554359467530467483801),(371,123709488029849),(373,14295711871),(374,106390158035979637336055839),(375,881445952104505549421138804742),(378,140203572158666),(386,117661166936149),(392,1765458337761648706),(393,1468229558448218178),(407,55617081735402543207702664),(408,100616455241785),(421,12617996332616766644249),(429,111613517856939),(432,1116998272918429749),(433,139103322218668),(434,1139516821349032106),(436,126941195970631135958483012),(437,8560212598639050645640),(439,9298122893429356421191),(440,9298240007367009075354),(461,1513262256791060552),(477,13577312605487772540976),(478,8707854107422429356228),(483,8781708647608557986005),(486,1085498367852232860),(495,1013428126947401881),(507,4058747618660606091289),(520,122060220833993),(537,9371765743541136859193),(553,4169459615447751761993),(554,12544195846072802320452),(560,2515256503451195987853398637674500),(565,121510733455532),(572,123709890928812),(617,8892402629444485013660),(622,24025817095),(640,8670969634171584471212),(645,1071985918763294925),(646,8744815148463807750298),(647,2941239),(664,58337681405931763935813792),(665,55617229322867031479206024),(668,2292100471745462620488154744930308),(669,8302007721203018006664),(671,29319919505400516070252573),(672,11437274093764252966950),(680,563009333559468105),(683,14093884486097931083823),(684,311994441502579271313374969862),(698,51510160957727098501794301646112686084),(710,574473698252265855907775398024),(711,131406338015386),(716,77380144857964063808290984),(730,3579078225700204445769),(731,1144050657009238142),(735,14765744282),(750,14757962780697525174330),(752,3579082729299831717924),(753,1396207697866981431),(755,131406405263562),(787,76171182144862937354559690),(792,12986944727088997507152),(794,14499438098204019703812),(795,14499483139698522718212),(796,14794631044877875544068),(801,3481929),(802,3547457),(804,4103490942438335446191156337745949370966130692),(806,3252489),(807,14315015698961427202052),(809,14610163604140780027908),(810,3514711),(813,1751925545827958790),(815,1783450743219552262),(817,3383643),(818,1612349146651091017),(819,7822239241349198676025),(820,3186967),(822,3252503),(824,534982368799151339983593044369800909946884),(828,3186987),(831,1612349146651091011),(832,3252519),(839,3547433),(840,1139516821147672730),(844,3416373),(845,3449141),(848,3547445),(849,12101573072443377524806),(851,3449143),(854,3547447),(855,129207717560539),(856,139650191564854),(860,1062978718233223331),(863,4169446102449846394953),(865,7379517383580169338937),(872,3514697),(873,65289890294415920855195784),(880,3449173),(886,3449175),(888,8120606745),(890,314292914021025522646637120817731887410173206815883268),(897,3514721),(900,3416421),(901,3449189),(902,972895730502394009),(907,3449191),(908,4058747618660673314886),(914,1603350194001715241),(918,3481969),(920,3023177),(922,139103254544505),(924,842268249215500451),(925,1148554810352296126),(926,3416445),(936,4169459615448154292292),(937,2039860),(940,8120967253),(941,70124486750212318741995656),(944,8120705065),(945,12618144956902162472982),(946,8120885333),(948,16926990801121394355781640),(949,1058466322244468931),(950,1040432681274646678),(951,1153061708312879291),(952,8120623145),(953,1148550412104114363),(955,1148550411902787771),(959,954862087989067925),(999,9150395774467387613225),(1000,1117010369560379481),(1012,117661972889721),(1021,140754603065569),(1029,4058770141606545367113),(1048,195720653479981),(1053,72846340934452039373889689),(1071,1008923978503880793),(1075,873798943896707223),(1083,139650057347124),(1092,17047715899),(1103,130857454854367),(1104,1139547060200718425),(1110,963886881375723584),(1117,1121528811856863385),(1124,1117015867253227609),(1125,17047691323),(1127,7896107283536841220150),(1131,972895730301067417),(1134,1765436344710070278),(1136,255035597398129482998002876420),(1137,1148554810352320734),(1138,105563922063512),(1140,1071985917487964323),(1141,1040455223880638665),(1144,855785096552456355),(1145,8120705079),(1146,1148557009912447198),(1147,3383607),(1149,130857723322591),(1152,8120705077),(1154,1071986469458370723),(1155,130857656082602),(1156,8302012224802242437275),(1157,1053941276972236865),(1158,1148557009375576286),(1161,9445854494552153727129),(1162,11437445230550160171049),(1165,1121518367436087319),(1166,3481957),(1167,195718774595620),(1168,3383655),(1169,11363757331797856657444),(1171,2924853),(1173,3416405),(1174,9371810779537410564153),(1175,8120868937),(1176,2793781),(1178,2924885),(1179,1148520721666203814),(1180,3514709),(1181,11363487116369903132708),(1182,11363757335096324431908),(1183,1058467972921188506),(1187,129207314866330),(1188,195721459277860),(1191,1013430327111508121),(1193,196825936937063),(1196,1148521271623344282),(1197,1071984270166646953),(1199,1612358493171146790),(1200,9150409311109021220904),(1204,3383639),(1205,1148554810352296158),(1206,66526359511093),(1209,8120885321),(1210,968391031162069145),(1211,130857454854345),(1213,1153061707239137463),(1215,121510263562434),(1219,70126220762173494508462216),(1220,14228742341),(1222,1044953874296242312),(1223,486439343197167689),(1224,12618036868861905264713),(1225,1603350194404630601),(1227,7971749568271295158981466295238660),(1228,140203504943294),(1229,1148554809949536449),(1230,1603343596932210761),(1231,112161730027669),(1232,96717644530285399425548319),(1235,195720318197837),(1236,138553095847995),(1243,13577312605488510672937),(1245,12080054324),(1246,28413151358217949832331332),(1248,2810167),(1249,1612349146650828835),(1251,111225344864155832655814697),(1252,8302003213204337139848),(1255,1135024768069632121),(1257,128654940790836),(1258,1612349146650828841),(1260,195720317935657),(1261,140754602672239),(1262,1153061707440652503),(1263,8120967241),(1265,9150593984536293089332),(1267,1711436585461579836),(1270,23892369573),(1274,9408708777335394623540),(1276,188573156950054),(1279,8120868889),(1280,22885007428),(1282,13577312604387119996969),(1283,1135039063399309484),(1286,12080316468),(1289,1607818056078630948),(1290,70125667485961969869537416),(1292,3394597273063909662761),(1293,1531277205794627657),(1296,140754603040983),(1299,1040435979876753577),(1305,140754603090142),(1309,128657088274516),(1310,8670983146620136677548),(1311,9298276022418388000955),(1312,1058450378654703779),(1313,9445854480257496055977),(1314,140202632265839),(1316,123709555400905),(1319,1153058407294771353),(1325,139650057068596),(1326,1139539911093215405),(1327,139653681676340),(1329,65289410679062857581273236),(1331,15033426016),(1344,66526158168089),(1345,1013428127954034841),(1348,119859250700378),(1349,14631256189),(1353,16912474129),(1354,1544765462204956694),(1355,28413003779744716084789270),(1357,17047175293),(1361,15705260157),(1362,14966882499),(1365,139654621511800),(1368,2292152470062705267505270049783812),(1371,819754099503210553),(1373,864790095776915513),(1374,1531277205526192205),(1376,8120606761),(1378,1144019870549000313),(1381,8670956115125022974135),(1383,999917878961954969),(1384,999917329071923353),(1386,17047716058),(1390,1657386792662081613),(1391,99135164195684672134783001),(1394,11363577191111296720925),(1397,27808540860932401333182484),(1399,102266125508775),(1400,1071983719337238694),(1401,139650056806452),(1402,12544200349672429494291),(1404,12618036870511575359561),(1405,16710795271),(1407,9372063005311704744025),(1409,140204712665275),(1410,1071985918628880557),(1411,1333096279584350215),(1412,139104396075227),(1413,12544200349672429494301),(1415,139654620758072),(1417,9777116656828877504516),(1419,9445872506202152861883),(1422,1116998264529788969),(1427,119861129748566),(1429,139101912670395),(1430,138555109113912),(1433,140203236450494),(1436,15033409632),(1437,1148521271623344298),(1440,231454445838377),(1441,1121518367436087494),(1442,12544222869319833788441),(1443,594281343638898664397738393736),(1448,140204713033953),(1449,8781690619464139595927),(1450,1724175665335251888982071854546948),(1452,12618009845614873600022),(1453,1148554809076883643),(1456,1148547113099706558),(1457,240188780772717486579781115929),(1459,9372063005311704694879),(1470,138555109113944),(1472,77379554359468630516039833),(1473,17047568509),(1474,11437553318590484504614),(1477,139654620758104),(1478,106389641527147773230243913),(1489,986394983572717723),(1491,8117553791814291906722),(1492,11363464596172608692259),(1497,1148548761762881719),(1498,7932969249239876427929),(1499,968380035307593881),(1503,139654621249656),(1507,139654889193531),(1512,140754602942654),(1513,17047716026),(1515,139654890193016),(1518,9298167937122211668057),(1519,8670969634721742938274),(1522,1062978719373959331),(1530,1144037464882528377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2176902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24e2b986710125 0xbf630985610edd 0xad615a80010505 0xc0e11880990ed9) (w 0xa52183c6110ff5 0x1dc05b430988f2 0x2de095876880ef 0x256a18ac49d0821)) (q (w 0xabc09b431b89de 0xcce2ae8136855f 0x21da19bc54f11b9 0xce62e688070002) (w 0x211a19fc4a90bf1 0x167c005430d861a 0x121c24681d88683 0x42c15182e283b3))) (q (q (w 0x261a151c2ab045a 0xc8c26f42e389e2 0xd361c688f4868f 0x1a21a7c89f0bf1) (w 0x183c1a7407580ea 0xd061a08ad486a7 0xd662ce826b84d6 0x16745e3834105b5)) (q (w 0xdd62e782da8683 0x226a0d9c42b0365 0x122c161437f8b92 0x22042d38ac48587) (w 0x2e2c46288a907fa 0xe4e18c89748703 0x22043ee85a70b6e 0x1d642058aff10de)))) (q (q (q (w 0x231445485ad13be 0xe860008340872b 0xe8e1d080010729 0x118c1d5c7651101) (w 0x41d088c50746 0x41d08b8a8747 0x16340098a148763 0xf9409a82390632)) (q (w 0x21bc4a785b70076 0xec420284010fba 0x3240b884631102 0xe8c44783a1118a) (w 0x41d083950002 0x8e60008792826b 0x1aba0dac6150369 0x177c56a8b8308c6))) (q (q (w 0xe8e06385be8743 0xe861a083a10729 0x9cc0288be5025d 0xd041ca43b186ae) (w 0x4be138812e877f 0xe8e56a84690745 0x2e8c12b81a706e1 0x4d43b887f8834f)) (q (w 0x20b4222856906e3 0x13c5828acb0722 0xf061af8341118a 0x69c1e084991479) (w 0x2a6c1df83a30526 0x28fc2ef8ad51706 0xd042ef8a9b0742 0x9cc041827c834f))))) (q (q (q (q (w 0x1abc05c837084fb 0x9f452082a7105a 0xe840d38341118a 0x2a6c5c183bf15aa) (w 0x4bc0b841a78bbe 0x69c1d886b90486 0x2e0c56a83bf0746 0x1392097c5df1536)) (q (w 0x172406d41a78ad2 0x2b043d3427d8b9a 0x16743de42938b4a 0x1eaa149c29306e3) (w 0x173406d43a18b9e 0xe8e2d387b081b7 0x1edc2d683b187fa 0xf062d687bc877f))) (q (q (w 0x14a44a487090065 0xce02c805b0256 0x9f402cc59d0f7d 0x16c3b087bc80b7) (w 0x16c2d787bc84fb 0x1ea415187a2878b 0x18541e2820f044a 0x15c402d87bd02be)) (q (w 0x1f0413e87ad077e 0x1e9a13ec05b0f7a 0xa4c3df827d0066 0x25ec25087b68067) (w 0x1ea43d686130762 0x86c10782210f4e 0x1eec3e085af0b5a 0xce02d87bd0066)))) (q (q (q (w 0x2ed43d585a51111 0x1e9c0ff80330bde 0x1eb410787a90436 0xf1411287a30442) (w 0xf02019c05b0f7a 0xfac1d1427d80b6 0xcc3d9827d0527 0x1ef41e2821b0f4e)) (q (w 0xe34098403380b6 0x42c01d805b821e 0x9cc1d087be821f 0xcc3d2810f03ca) (w 0x4c60e5832e821f 0x53c098805b00a1 0xd44cf405b80c6 0xa9c12a816b0a62))) (q (q (w 0x168c3df85cf0f56 0xec08580bb021e 0x1ea402d80330f4a 0x1e9c05d820700f6) (w 0x3c01d810b03e6 0xfd43d187b10f5e 0xcc3d283f907d6 0x1e9a01ac3e503fe)) (q (w 0x16e10e84050746 0x16c3d1803b1391 0xd43d980330f4a 0x1e9c00787a280b7) (w 0x16c3d482070422 0x1e9a02dc0330f4a 0x2a0c3d482070b4e 0x103420087a30f62)))))) (q (q (q (q (q (w 0xd43d9805b0f5e 0xb9c14987b2806b 0x85c3d187a90f4e 0xd43d68223041a) (w 0x16e1df80358b5a 0x235c01d831700ed 0x1ebc3d880990332 0xfc420383fd0f66)) (q (w 0x1e8c3d485ad07ca 0x16c3d3821d040e 0x1edc0ff80330f4a 0x540284033806a) (w 0xce01985ae802b 0xcc3de80db00b1 0x2a4c0198370806b 0x2c4c01c4033806a))) (q (q (w 0x5a201ac0330032 0x159c1a340398076 0xfcc54a823c80b3 0x220c05788210fa6) (w 0x137a02dc5cd1672 0x82c54b4063869a 0xb04415808707e6 0x1ee44688a710b2)) (q (w 0x16c426820b1041 0x1f6a02dc07b0b9a 0x402d87d30b9a 0x138409e805900c6) (w 0xd4c18d84df0616 0x16e15784ef0ace 0x279a03dc60b069d 0x1c040a080c304ce)))) (q (q (q (w 0x1bbc376873d0c86 0x92a043c3cf0dd6 0x7c2057c15903b2 0x1a404083d51382) (w 0x146412880af00d6 0x14a414880170286 0x21c24280cd16c2 0x138409e84df0616)) (q (w 0x2c9c000807d0ace 0x16d200bc85f0002 0x229c44d887f028e 0xa5c00b886d111a) (w 0x16415780010ea6 0xd4c18d84e102a2 0x1ec0ca859f00c6 0x26f200bc4ef0ace))) (q (q (w 0x2234160887f015a 0xabc545885f00fa 0x9a428940698002 0x1684034803900aa) (w 0x167c120807b002e 0x54402c806300b6 0xd4c26f84e10616 0xd6400bc4ef0ace)) (q (w 0x1662ce88988073 0x9d44208b090bb6 0x11cc08f405b8b3a 0x186c297805b0bda) (w 0x1674297822f1556 0x18e54589a880b7 0x2bea034c5a70f1d 0x1e0c035c12b123e))))) (q (q (q (q (w 0x21e27984f50f1a 0x2764294859d0f3d 0x21e043879b0f06 0x2be1e483e90321) (w 0x1674061c5c90f3d 0x406dc7a1019b 0x47e2e487a0821f 0x16943c241318002)) (q (w 0x6242d1878e8283 0x1e74098879f0792 0x17343cf410f821e 0x6243c785a30263) (w 0x50e08787930792 0x121c1a082af0f29 0x27e41ec41518926 0xbc0a1879d02a2))) (q (q (w 0x43c3c9802d0056 0x6e40c681a4821f 0x180c09887928287 0x1e720b4c0db0002) (w 0x1e720b5c1691202 0x6560b481918b5e 0x277c3c783930f19 0x1e4430e87950eb2)) (q (w 0x6660b4879d021e 0x1e240cc85cf0f3d 0x81c3c08787176a 0x1e2c0ca81ff043a) (w 0x1e74087879102d6 0x17dc314416b82d2 0x1e1c17381e715a2 0x1e74111820d0f02)))) (q (q (q (w 0x43c3c885af0f16 0x1e742ef816b0f0a 0x1d643ca419582d2 0x8343c0878705ce) (w 0x6543c785af0446 0x5a43ce810f0f22 0x5ac0a041958f16 0x1e7a0a0c1950f3e)) (q (w 0x50430e8615023e 0x1e543ac8068823f 0x1e140b4879d023e 0xc543c7406982d6) (w 0x103420287950f1a 0x16b408787910816 0x2640fd411f8f02 0x1e3a04cc10f0f22))) (q (q (w 0x2643ca87590726 0x26608f810f0f22 0x10043ca8a830f1d 0x47c04c878d080e) (w 0x2662d6810f0f22 0x1e342d3892f0f1d 0x1e2c3c18781001e 0x83410782110f0a)) (q (w 0x2643c385af040e 0x47e3a980998f3a 0x5060ff82330389 0x171c4c984f50f35) (w 0xcac2ce83e50f3e 0x290c3c7878d05f2 0xa401781410b3e 0x264034810f0f22))))))) (q (q (q (q (q (q (w 0x1c6c36887150e12 0x50626e871d0d5a 0x8643c581eb0f01 0x1e0c0438b0702ca) (w 0x1c24347811f0282 0xa426e87150e3a 0x1a40878791005a 0x17343c940698132)) (q (w 0x5943c140878002 0x13bc165403d807a 0x1e0c10180b68133 0x16843c387850132) (w 0xa4015817f0842 0x1a43cb8169005a 0x1a1c384806a8133 0x16843c28219160e))) (q (q (w 0x3cc3c680990f02 0x1ae3c180690f2e 0x1e5c0358039026d 0x25a4057403980d2) (w 0xbc17c832b0d92 0x1e443c783e90052 0x8e43d0406b8072 0x2be2e987928133)) (q (w 0xf2035c59f00d5 0x1a43cb802d0052 0x36a01ec7530d0a 0x123404c40b7855e) (w 0xac01783d716b2 0x2641f38afa8133 0x8040f786ab0caa 0x2dc3ca85a10f0a)))) (q (q (q (w 0xb4015803d0f0e 0xa12016c0390f22 0x1e3c5a28781047e 0x183c3c987850b3e) (w 0x1e541ac80010b42 0x1a43cb806b0f1a 0xf6016878b0dba 0x67403783ed014d)) (q (w 0x1e140cb878f0f02 0x10ac2cf82e10f06 0x1e2c01e80df0366 0xa4015866f005a) (w 0x1e3427680390f22 0xa6034879700d6 0x43c9815107b1 0xac01780cd0f42))) (q (q (w 0xa44b480390f22 0xa43b2879c8053 0x107c072402b8f1e 0x4c2016c4f1063a) (w 0xbe00087930b4a 0x127c475892f0f19 0xa43ce80690f2e 0xe601587910f1e)) (q (w 0x1e04181896d0f0d 0x1e4403487971502 0xff401787850056 0x1e543c780290f3a) (w 0x2b043ce402b8072 0xae01587830052 0xae015802f0f09 0x2ba017c0290321))))) (q (q (q (q (w 0x8943c38781012a 0x1a43cb802f041e 0xac3d080290f3a 0x1e3c014879d0312) (w 0x1e3401681888057 0x1e740348797125e 0xac3c1878f0052 0xac4ff87808057)) (q (w 0xa63c780290f3a 0xae01485a30185 0x1e82014c5a30051 0xa43cf802b010e) (w 0xa74007828a8053 0x3e00785a50fee 0x20ac00085cd1041 0x1ac4007820f0b4a))) (q (q (w 0x3c10785a51056 0xae03182dc801f 0x16ba017c5d5011d 0xcc470400f801e) (w 0xf6019864e8073 0x194a031c0330c6d 0xcc02240698066 0x1ae0198638808b)) (q (w 0x14e014803300a5 0x21e01980290cb5 0x23e01480330cbd 0x256014803311b9) (w 0x2ac204cc0290c69 0xcc01040a78052 0xcc4cb40218052 0xcc01482ee815f)))) (q (q (q (w 0x30e0198460816f 0x3360198029030d 0x36e01480330a71 0x4a206fc0330ae9) (w 0xcc37a40e58066 0xcc09d40f38052 0xa40198648821f 0x35601480d4823f)) (q (w 0x3ee019802901f5 0x4a6014803316a9 0x4c601980290ab1 0x4ee01480330475) (w 0xcda04fc033013d 0x24a0a0c0290066 0x2182014c0330052 0x20a2019c8931322))) (q (q (w 0x24e55b87f50f9e 0x2d9c24380011131 0x22da0a8c8a51116 0x81c412416583ea) (w 0x5920b4c8b7101a 0x3fc06d4165826e 0xa4439d834082d7 0x61e0a28915170a)) (q (w 0x5320c4c1e504b1 0x2be20c8c08f0d02 0xab45e840ef81de 0xabc15f8890832b) (w 0x28e05185c90682 0xac0d0839116b5 0x28c2ce8ad5032f 0xd02051c59d1136)))))) (q (q (q (q (q (w 0xabc0ccc59d06fe 0x68e0d18896833b 0x1d4a0d2c017026d 0x16ac02c40a38146) (w 0x64c089882080b3 0x252426680cd02b2 0x8c3a0870b0dc2 0x2184307884d0ea6)) (q (w 0x14a42e485510682 0x224405187d3075a 0x56602c889b033a 0x56444b860b0331) (w 0x64e02c837e82b3 0xce00b84850065 0x8c44b80b11466 0x1b844b4874113ce))) (q (q (w 0xfec44183b30dba 0x564527886105f2 0x64c1a080a30fa6 0x226c133819d1122) (w 0x244c0d140b180b2 0x16444d80b10842 0x564527886107f6 0x67444880a30fa6)) (q (w 0xd040ba81368163 0x666058884d0326 0xb6c44a80330149 0x1b744b485cf0b96) (w 0x226c0cc88830766 0x67444883fb00b2 0x564527886105f2 0x64c1a080a30fa6)))) (q (q (q (w 0x201a019c0b1109a 0x226a019c0330b42 0x167c43940598b3a 0x2f444d40338066) (w 0x167c019807d055e 0x178444140338b3a 0x1684403812b1122 0x167403e80330fda)) (q (w 0x167c43982f9055e 0xa0445d8861012e 0x2082051c0970c16 0x654449854513aa) (w 0xb6c51982fd0342 0x1c4449086a11246 0x25c30587250e0e 0x864095859d1136))) (q (q (w 0xcc3f680a30fa6 0xdd2051c5a1100e 0x25c05188950eee 0x61a051c59d1136) (w 0x139c34b889311ee 0xe0c4108599127a 0x17ec2e782db055a 0x25c305855d12d6)) (q (w 0x84c095859d1136 0x168440380a3109a 0x28e09b80330fda 0xcc3f68b410ea5) (w 0xce05188970a52 0x14a43a080230ea5 0xcc42680a3112e 0x25c15785df00fa))))) (q (q (q (q (w 0xe2406240238b3e 0x177c0cb80228067 0x422011c059012e 0x444788c90b46) (w 0xe741a240598b56 0x6a40be40978602 0x219c03b40a382f6 0x263417f80a3029e)) (q (w 0xec118809700a2 0x168c2e6888c80ef 0x16444185ab1192 0x25e59c8bdc80b3) (w 0x2a92051c5ab1141 0x25a058c99905fe 0x16602c83f10146 0x111204bc7310659))) (q (q (w 0x1c02051c37706da 0x4840ab40bd843e 0x146c2a2830b008e 0x28144e383291172) (w 0x24743968643133a 0x5fc07c80ad0dc6 0x57c05e8b8d111a 0x1f445f81470046)) (q (w 0x229c43f83fb0002 0x1fda05ec86d055e 0x2f62cf80bd034a 0x14ac39689c700ad) (w 0x2b44c781c70dc6 0x15e43683fb01f2 0x167c43f807d028e 0xabc45388bf0002)))) (q (q (q (w 0x1bfc01440c590da 0x263c0e3892b0a56 0x21fc1fd80c501f2 0x2f4458859f00fa) (w 0xabc45380010ef2 0x32014c8bf10da 0x68401940bd89ae 0x22e4185899b0ace)) (q (w 0x2474321899d0d46 0x2f445880f90dc6 0x167c03e887f07f6 0x229c000802910b2) (w 0xa645f886d055e 0x2b7c45c80170fed 0x1b8c48e8643133a 0x1f443f80f9015a))) (q (q (w 0x1f6c20481470002 0x21b401482af114e 0x5e458859f117e 0xb0444689db07ed) (w 0xabc30781750552 0xce000802b0506 0x229c16080ef1119 0x1364185807880fb)) (q (w 0x39c38084130e2e 0x102401181830972 0x254c5a140798002 0x15c38080e70e2e) (w 0x1e4242843702de 0xaf403e88590046 0x102400b88bf0066 0x51c45380290fb6)))))))) (q (q (q (q (q (q (q (w 0x15e00082af10da 0x3e40f6891b01cd 0x1c0410586e10d4e 0x2ecc0b782911056) (w 0x8c2428437148a 0xaf403e88590056 0x1f6c20480170066 0x21b40a388a70052)) (q (w 0x15c2a28001055e 0x60c2cf80e6802f 0x1f6c0008023002e 0x22fc43682af114e) (w 0x182c19f40178052 0xa600b8333002e 0x20ac47181950055 0x75438c81450a8a))) (q (q (w 0x139c3fb88b106de 0xb0400b860b09ea 0xa444683ef0002 0xa615788a710da) (w 0x5c006856100f5 0x13b400640178052 0x159c4bb4029802e 0x5e00b8029026e)) (q (w 0x13644e180990621 0x5c00640298e2a 0xe6c02286da801b 0xce0a78122802f) (w 0x1152006c00d04d5 0xebc126405785f6 0x94c50d407989a2 0x44115407b88a2)))) (q (q (q (w 0x6400e816680fb 0x1fb400087f88033 0x2665e8897a803b 0x220a056c1250bb9) (w 0x169c173887307d6 0x88c41088070fa6 0x16b42d788f3042e 0x220a05ec0231132)) (q (w 0x8c44c80c58eca 0x218400787d281cf 0x8c44c8401080a 0x177c13d8ad4801f) (w 0x3e62d3887281df 0x21ca084c4a10c5d 0x3bc41040e781ce 0x85c426820701df))) (q (q (w 0x2a22090c0231132 0x21340ff80e7176a 0x1f4c1038821042e 0x39e0118899043a) (w 0x8c44c89df10c1 0x10a427b80768247 0x219c0588122824b 0x2b5415388f103f2)) (q (w 0x4844488a8b1546 0x1fb441087d301ce 0x86c103821d109a 0x8c44c8807042e) (w 0x169c058c1ff0bbe 0x4863ac887281cf 0x8c44c889101ce 0x39c17380c481cf))))) (q (q (q (q (w 0x16b2062c0231132 0x2084106884d001e 0x2c40118899018a 0x844077884c801f) (w 0x226400787d30446 0x2c407c80e70046 0x8c2d78898801f 0x3162d2889a8163)) (q (w 0x3142e581b51129 0x31606285df15aa 0xd8c23d828703ed 0x39e30e847708fa) (w 0x208415582a70141 0x31440380b1040e 0x2d2050c0231132 0x42c16f826d04ea))) (q (q (w 0x28630e80a1045a 0x201c05086f10fa5 0x2860118899018a 0x226441082070161) (w 0x28406288070046 0x3e00780b08143 0xdfa05ac6150ff5 0x28605a889d0142)) (q (w 0x62c1a8835b0029 0x10b44978860802b 0x39c14a84c310e6 0x8743f687d30216) (w 0x226c30e80b10436 0x226406288070b92 0x2940de40b18046 0x227405086150ad6)))) (q (q (q (w 0x28605083910162 0x28605080bd1099 0x16b2052c5a31135 0xe40f7405980b2) (w 0x2c608c822a8073 0x2882007c00f0149 0x3c09040a58c12 0x8c44c80a11122)) (q (w 0x8e1a088c4801f 0x32050c2db1081 0x15ac159400d8b9a 0x3c2ce800c816b) (w 0x2e2cf800b001b 0xb6c46580010019 0x4040b5400b8016 0x2f6000800e801b))) (q (q (w 0x3ac1bb81250901 0x128426384bf068a 0x13dc00083a9085a 0x2c5be40c58076) (w 0xc9c19d886c81cf 0x16b42bd82f307ca 0x1c5c384872b099a 0x22c4064895f0e2a)) (q (w 0xe3c09e80b9070a 0x22fc02881af0e72 0x15142af851b06f6 0x230c0c688e90a2e) (w 0x45e980c7118e 0x1fda05cc00b0882 0x4f40ff816102f2 0x1ca426d85af0afa)))))) (q (q (q (q (q (w 0x133438387091242 0x9140d681af0a36 0x1dac179837700a2 0x15a41c788b10192) (w 0x22fc2a28441018e 0x2e45d188c30abe 0x2e6005800117a6 0x110405c83cd0c4d)) (q (w 0x2e60008bd3018e 0x11ac45383fd10fd 0x32600588c302e2 0x324075c3911609) (w 0xd7c49f844b01ce 0x42d7802281df 0x4661ae858e81f3 0x23a2090c00b1659))) (q (q (w 0xfe4073412386ba 0x219c03f87db111a 0x2f4c08c81231186 0x39a03fc00b0002) (w 0xd5c4748ba70192 0x45e9827104e6 0x1fc03a40c98232 0x1f6c409882b0246)) (q (w 0x4841118217041a 0x2f4c46180c910b2 0x1d600581190002 0xd5c0a1850b174d) (w 0x2f4c137827704f2 0x24b203fc0010232 0x1724011807f025e 0x172407c800100ea)))) (q (q (q (w 0x17241ca407580ea 0x95c0c585bf02e2 0x2c0008bd300ea 0x11ac4a388c901ce) (w 0x95c0c585bf02e2 0x2c0008bd300ea 0xe441e3808280eb 0x8c1af844b127e)) (q (w 0x403a80ef0b92 0x90c1bc8aa480eb 0x1d40638051087e 0xbc203fc00117a6) (w 0x140405188c9063e 0x31c028807f03a2 0xd7c0008bd300ea 0x4d4130407f8016))) (q (q (w 0xfac437888f11d6 0x4bc23188810802 0x2e42e48023072a 0x403a835f088a) (w 0x3ac03f40838016 0x2e40098bdf0b5a 0x45e980751186 0x24b2009c5c90016)) (q (w 0x16b42d7809b0b4e 0x4c01188c7025e 0x20c2d6407f8002 0x4009802300fe) (w 0x741108b0e8027 0x4bc05a803310b6 0x172452081af0046 0x10d405c81b1140e))))) (q (q (q (q (w 0x1d42af80131746 0x76005800117a6 0x179a019c00b17ad 0x1d405c82430a12) (w 0x1724357839480ff 0x1fe005800100fe 0x1fc220801d0a2d 0x1d40098ba3031a)) (q (w 0x634483800117a6 0x2f4c03a80131746 0x1c46140138002 0xac154800f0b9a) (w 0x76005801315aa 0xac56a8773000d 0x3c2e688c31056 0x162003c00b0026))) (q (q (w 0x2ecc18380758952 0x230c0158ad5000e 0x2c009800f0b9a 0x17ec0848600800f) (w 0x169c4e7407f8016 0x230c2d782071026 0x4c00785cd1056 0x12a430040838016)) (q (w 0x20ac00e8ad50106 0x76009800f0b9a 0x1734461827b00e9 0x2c0098ad5001e) (w 0x741568bb300fe 0x4c0158ad5000e 0x144c00a8510800f 0x2b542b58006803b)))) (q (q (q (w 0x2432003c2b50026 0x1c297855d11f6 0xae00584fa8027 0x1f6203ac00b115d) (w 0x2c408407f8016 0x26e005887c8107 0x222a051c00b1191 0x2c43540b58016)) (q (w 0x32600588c28173 0x20a2073c00b1179 0x2c45b40eb8016 0x3e6005862c81df) (w 0x2292084c00b10ad 0x2c3fa41198016 0x48e00589e28243 0x2582092c00b1639))) (q (q (w 0x2c5df412f8016 0x4de00587d0826b 0x93a0a1c00b06c1 0x2c00441458016) (w 0x51e00582348013 0xe020a7c00b044d 0x2c0a841578016 0x24e005809282a3)) (q (w 0x5a20acc00b02e5 0x1754050400b8016 0x4641dd80b882bf 0x1744077416181ce) (w 0x31630880c482d3 0x5ae0a98b4705c5 0x73425f852f051d 0x18641c7838d0b22))))))) (q (q (q (q (q (q (w 0x13dc01d83a91076 0x5c6089805882df 0x277c400416f82de 0x202455d81590226) (w 0x1643ff82230f8a 0x5640b88aba82e7 0x5cc10b821d0f96 0x5d60ed882e82e3)) (q (w 0x211a0bec445001d 0x85c427817113be 0x13c40b5417182e6 0x24dc0ba416b8076) (w 0xac4513417582a6 0x23a4433417f848e 0x69c1c783870642 0x54c0bf882f0eda))) (q (q (w 0x7fc10e87cb02ea 0x2aec3ff8175004a 0x3a012c1ff02b2 0x482000c0010bae) (w 0x233c075406580ca 0x5d6219802282a7 0x2e20bfc6670135 0xfc08441838d86)) (q (w 0xe00180b4807f 0x292200ac18d0029 0x7c0944187882e 0x1de2148076803f) (w 0x2baa04cc2ab0131 0x6407240fb81f6 0x3962a680f28033 0x3a079c357001d)))) (q (q (q (w 0x128c007412986be 0x6561ae800e8327 0x3a0cbc463001d 0x125c007419988ce) (w 0x68624c800e833b 0x3a0d1c471001d 0x11cc00740c7818e 0x69e5d1800e834b)) (q (w 0x3a0d4c447001d 0x10d423f400f8896 0x76482801c835b 0x14ea072c48d01c9) (w 0x22b20d7c42d0076 0x8743e5830b07be 0x6c60ac81710ffe 0x6c40d9c5a3000d))) (q (q (w 0xfc0cb817c8363 0x6d61e485ad0ba6 0x216c5d98b510219 0xe1c1c6810d836a) (w 0x6e61cf833d071e 0x2cc0e2c75110a5 0x1a059c0bd032a 0x2cc2e9885b16a2)) (q (w 0x15ac0e240b38716 0x2cc250810d0a8a 0x682086c85110aa 0x43442d81b50ba6) (w 0xbcc42888550166 0x2ce216803b0372 0x2cc086c2e71095 0x56401281710362))))) (q (q (q (q (w 0x1ffc10e87cb1576 0x2cc4b988468167 0x1f2c0ac8171021a 0x212a059c7ff043a) (w 0xc2c1ef8155061a 0x1dc0cb81068363 0x124c0cbc8ad085a 0x1f2c1d484f70792)) (q (w 0x65e1e48196836b 0xfc42480ab1379 0x11e4083403f8792 0x6d40cb803f00ee) (w 0x73417980c510b6 0xd141c7838d02de 0xec0aa842d0752 0x7fc4b9884709ee))) (q (q (w 0x8743e580b30362 0x2aec01288510ffe 0x1f2c086817102b2 0x1ffc0b88159043a) (w 0x15f41b3857e804b 0x7fc5c0815a807f 0x2ae4fa80bc80ef 0x1d940e583091005)) (q (w 0x24c0ad861500ee 0x26ec40280830942 0x2742fc40778156 0x42c30a80770836) (w 0x56c4dd40778942 0x1de13d808300ee 0x1a04ec9d30179 0x2834091809d014a)))) (q (q (q (w 0xb240b9407780ee 0x1c04e80770106 0xf8a03bc0830b5e 0x15b4254832316a6) (w 0xc3c17b89bc813b 0x2ae00080ee814b 0x8a059c5d10045 0x2ac05940c582d2)) (q (w 0x2c41ee410781de 0x64c0d440b1959e 0x27604e8b32821b 0x3ba091c20500fd) (w 0x36406141558bae 0x6ac27b81d281b3 0x5a61d485970b22 0x3a60eb80e90985))) (q (q (w 0x5f20b7c1a70351 0x2cac12a41738332 0x6ae063800e832f 0x56408583190da5) (w 0x24c01d842d03fe 0xf0c008897e8363 0xec152833d01da 0x6c41cf849d085a)) (q (w 0x56408580bb0da6 0x10b40ff80930076 0x2a008c0eb02b6 0x1d640bf40bb8bae) (w 0x3ac00888230366 0x1441b983428023 0x140e5898d0632 0x2a002c41f0076)))))) (q (q (q (q (q (w 0x1dfc03e41b18ba2 0x54c24e84c280fb 0x1754065415387ca 0x56413a88170bb6) (w 0x3cc0be40cb800e 0x208c4ef80ea8367 0x16b20dac0110306 0xb940e5836302a6)) (q (w 0x4404980070c3a 0x5640da810b0196 0x1442008c0eb02b6 0x107c08840cb832a) (w 0x1cc094800e8223 0x1ce063823701e2 0x2bca078c07714b5 0x1cc3fe415380ee))) (q (q (w 0x4140788153034a 0x81c0ac81b70512 0x81c03b8a5f0022 0x1ca078c0070022) (w 0x6dc1448105034a 0x17542e980ef0142 0x3c40ac80330ba2 0x176c050403382ea)) (q (w 0x41416f82a902a7 0x18240db8289020b 0x56401980bd000e 0x382078c0f103fe) (w 0xf9c1e983b50102 0x3c405d40e188a2 0x20a019c033017a 0x3c6008815b0246)))) (q (q (q (w 0x81c19c40338066 0x1340c441238022 0x7cc531807d01da 0x20241f280030216) (w 0x60c3ac85ad0eca 0x5fc0918813125e 0xcc078815903fe 0xe0498011040e)) (q (w 0x81c09185a31025 0x142001c0030022 0x72c1b1401181e6 0x1f630e82e50bda) (w 0x32a008c0110a21 0xc0a940cb8ad2 0x1c0ac8b03017a 0xc404b816081db))) (q (q (w 0x1540bc80670382 0x3bc12480f7031a 0xac00486bf07f6 0x15340ff85a302fe) (w 0xe64076817500ea 0xcc003807d0232 0x2e40ac809301e2 0xc0af800301ce)) (q (w 0x57a004c0ed02ea 0x564004802b84ea 0xc0768175000e 0xc60ca817c8013) (w 0x2e4005816508a5 0x3b40ba800301ce 0x174c00480330196 0x26a004c0ed02ea))))) (q (q (q (q (w 0xc00380090b46 0x464015807c8013 0x1c07681750012 0xcc078809302b2) (w 0xe940f240098006 0x187403e81cf04be 0x145c577817a8017 0xe74004402b8092)) (q (w 0x6f42ed80f280ab 0x5642f682750142 0xcc02a837d0006 0x13c401581bc80ab) (w 0x3c4019803b03fe 0xb54531402b8126 0x1dfc0bd8177066a 0x12428b818f01ee))) (q (q (w 0x1541b6802b037a 0x3c4004803b03fe 0x9d4027804d0126 0x168c0ac80330bda) (w 0x1262e981748057 0xc0a981591606 0x68a015c02b0346 0xac30481750ba6)) (q (w 0x1824024405582b2 0x69a024c1590056 0x3bc12a8a4106d6 0x1c642e881350616) (w 0x142d180b50146 0x7fc3ad82d105ae 0xcc004800b0076 0x13c026809301e2)))) (q (q (q (w 0xc07380750a9a 0x564015860902ea 0xadc08840058092 0x14ca024c41f0076) (w 0xd940af404f81ee 0x12416982d9009e 0x126026803b0b46 0xb6402783650269)) (q (w 0xc04981ff05a6 0xef2026c1590c12 0x19e2e880ef01e6 0x12419a804d0da5) (w 0x7fc00285d300ce 0x24c004803b0066 0xac304817501e2 0x16001805502b2))) (q (q (w 0x12240be80f30361 0x2c08c8005090a 0x24c07880330012 0xac30481750006) (w 0x32a002c05502b2 0x18240ba81b10ba6 0x140ac80330056 0x32c0278248800b)) (q (w 0x2401d81ff0362 0x1440e580f10066 0x5640498005034a 0x4140d6402b8ba6) (w 0x79400580bd0c12 0x2c01581748017 0xcc004800303fe 0x140ac809301e2))))))))) (q (q (q (q (q (q (q (w 0x6c40ba400b8b46 0x2c2f686090057 0x564019800503ca 0x13e0c582488093) (w 0x4d4039805580a2 0x1242e980cb009a 0x2c2f6860902ea 0xcc0ac800503ca)) (q (w 0x24c004803b0006 0x1442002c00701e2 0x16c00340098252 0x56400280030056) (w 0x32402d80ba8017 0xc0ac80050b9a 0x1405e800a800b 0x2426981a68017))) (q (q (w 0x174c0114009818e 0xce10b80248057 0x22024c23102d5 0x3cc00780098abe) (w 0x1361aa8510801f 0x14109812f126d 0x1603b80bd03fe 0x16e06b850f0411)) (q (w 0x2b12033c08500fd 0x242a039c5a50ba2 0x31403988530b4a 0x1f60ce817280e7) (w 0x1440b780c7046d 0x5cc07981291656 0x6dc00840858332 0x16b4173814e8023)))) (q (q (q (w 0x25e2ea82cc8127 0x27c1cd80db0b01 0x53c173881a8177 0x3262d6892f11e6) (w 0x2162b4804b0109 0x2072065c5a30fd1 0x168c06588f30126 0x5e00b857e8127)) (q (w 0x24c2d180c90609 0x32604f80d48127 0x32e06d809f0af9 0x211c2d1892f1091) (w 0x68404240938126 0x3560df8130810b 0x19a404382990121 0x3b62e9808481af))) (q (q (w 0x24c0118073012e 0xecc06c83b681e3 0x1c54296852b1256 0x15342e986651016) (w 0x12ac2ef80f100ea 0x51407380230036 0x26c05c80b507d2 0xc206cc5a30126)) (q (w 0x3c62e98199033a 0x24c01180f780e6 0x1b6405d409381b2 0x36615c8ba88177) (w 0x782019c0330b61 0x3b403a41058b46 0x1cc08280e70a9a 0x44602481208217))))) (q (q (q (q (w 0x21c031809f134d 0xfc00b4123812a 0x30c57a810e802f 0xbec29584cc807f) (w 0x136433f83cb007e 0x155c00b872b0e2e 0x20c457281230386 0x174c384892b0d32)) (q (w 0x24c4068403f804e 0x247409140c395ca 0x2ec06480430dc6 0x21c2f883cb0186) (w 0x64408b84d08087 0x3cc1be81c905e6 0x6dc028857f074a 0x48c02080cf0736))) (q (q (w 0x66419284ab1062 0x64205dc0870db2 0x27c4db857d01b2 0x2ec38886a115ca) (w 0x10c2f9829114ba 0x174c19284ab010e 0x98c00b4043804e 0xa7c0e181bb01a6)) (q (w 0x257c33f80df0086 0x1aec38a872909b2 0x12ac2ef803f0d4a 0x174c0428075064a) (w 0x1214018403f8036 0x15fc15d85f30087 0x5344af87170e56 0x1c41cd81e3024e)))) (q (q (q (w 0x1a0c36c804104ca 0x80402980870246 0x10c2ab40419062 0x1a6402040438332) (w 0x10601385d30e12 0x6bc4c481a102e5 0x10438a84d90616 0x66419284ab0b46)) (q (w 0x1cc2e98043024a 0x49403f81210126 0x21403a803f042a 0x6c03980930ba6) (w 0x168c04d80e70212 0x14b400b403f8106 0xa7c0e180d30afa 0x494088807e8083))) (q (q (w 0x10e08482150286 0x19a029c0ed00e5 0x5da033c0b5026e 0x8c401d81af13da) (w 0x7040e4812100ce 0x1045728123002e 0x168c04d83250956 0x1c2c41886ed0d36)) (q (w 0x257c09e84d90616 0x1a9c06f80eb01ce 0x1d433f81090106 0x5e00d80b50e2e) (w 0x2624266851b0a2d 0xec0d7811d05e6 0x854092807f0242 0x20c08485a303fe)))))) (q (q (q (q (q (w 0x257c185813d002e 0x1914029807509b2 0x1d3c38587170e5a 0x169401f87490e96) (w 0x41407380b50216 0x5e04b80730126 0x8c2d183ab111d 0x4ac03c4017802e)) (q (w 0xfe07b80168077 0xa020c19d07b5 0x1f72001c5af0b4a 0x88c00180f105ce) (w 0x5e2d7801700e6 0x16bc00b85a50049 0x5c01f8022802f 0x131448481a8802f))) (q (q (w 0x2c2d74025897e 0x6640078b16807f 0x14e2e9852f0c32 0x25a033c0030189) (w 0x8c033807980a6 0x6a2033c0170006 0x66411480c70342 0x1fa40d08024810b)) (q (w 0x2142f68b2b074e 0x66400b86190b46 0x21458b4025837a 0xe9c0de81990c32) (w 0x6a40eb88e5098a 0x18640cc8025033a 0x2c2a012c067002e 0x174c012408588b2)))) (q (q (q (w 0x21ba049c0e3004b 0xfac200888f030e 0x168c44080930177 0x5a40b64025804a) (w 0xe9c25f849d0abe 0x92049c5ed1656 0x24a03cc01700f2 0x14bc1f286190b46)) (q (w 0x24c02783628127 0x13e00b80250a5e 0x6640ce80e90bd9 0x30e03c80e28127) (w 0x223c42285db0125 0x30c1f283eb009e 0x9429780791102 0x19c00b86190b46))) (q (q (w 0x8c02980c5004b 0x8c04b8017004a 0x5c42d74017804a 0x13e00b80258b4a) (w 0x440d280c70219 0x14340d540538096 0x69413f80c70bda 0x1754050804b0022)) (q (w 0x13c2a280678ba6 0x5c0ab80f900e6 0x55c2b4806680f3 0x1cc027801701f2) (w 0x9c2ab812280cf 0x15fc2588af4804f 0x24e06d810f058a 0x22c1628579016d))))) (q (q (q (q (w 0x1c5c04980ff05da 0x1b8455e870b1062 0x22e07286ed0ec6 0x24e150829f0245) (w 0x191404983310115 0x1d343a7872d0e06 0x20409e80270e96 0x37c3b1895f01d6)) (q (w 0x1a9c37687171062 0x20c29f80e50e16 0x54438c85a5061e 0x6c0ab80a3016a) (w 0x39c00b81190212 0x1d403c85a30136 0x6ca013c04f00ce 0x6dc02a40678346))) (q (q (w 0x19a03cc07300ab 0x14242f640838326 0x2cac03c81a50356 0x5c07c80530106) (w 0x9c027813500e6 0x9e00b81570ba6 0x1440ca81a50355 0x14e59582570316)) (q (w 0x2402981a3001d 0x1cc01780098a5e 0x5c2d18bf5004e 0x8c004815e801f) (w 0x260398027001e 0xaa007c01d032d 0x382004c009009e 0x1da00bc6e10dda)))) (q (q (q (w 0x762d280090066 0x168c51d83eb033d 0x277400e8009017a 0x741f280090c0e) (w 0x24ea00ec0090592 0x2aa013c12d04c6 0x241648009003a 0x482012c025003b)) (q (w 0x4f409f84e109e2 0x159c28981810236 0x7c267851b020e 0x1a6438480eb004e) (w 0xc4c1e8402b8042 0x25a438182c30122 0x5440b386850d1a 0x1b1c04e8037016a))) (q (q (w 0x724057864b0cd6 0xac0f480490242 0x1fc05c802105ee 0x2d140ef8af50766) (w 0x24ac34c808500ae 0x46422881090036 0xae07384d7017a 0x4f406580d70a81)) (q (w 0x41c282804701aa 0xf3c1cb808d0616 0x5441a5863116b2 0x135c00d85ef016a) (w 0x39c05e809b0586 0x178a017c0eb0232 0x2e40438af10532 0x35456e811f0196))))))) (q (q (q (q (q (q (w 0x17bc0aa85050ace 0xce26b801b017a 0x28641cc81c70519 0xcc017404f85f2) (w 0x39c05e809b0586 0x2baa017c0eb0232 0xbc019c07104ca 0x46404d84510212)) (q (w 0x98c031402f817a 0xdc04381bb0c96 0x4ac0b3801902c6 0xe5c00680490242) (w 0x18c425a80b900fe 0x2d40a88b8d16c6 0x114408482c30036 0x54429f811901ce))) (q (q (w 0x1ca4017809d016a 0x1a9435d86eb0dfe 0x26c084802b0d0e 0x552006c0bd0232) (w 0x6605e80138026 0x2405e80250025 0x168c2d28077001a 0x36004801d004a)) (q (w 0x135c006800502a5 0x2f401281090b4a 0x61408d40058012 0x7c01086790292) (w 0x2bd41d9825d013e 0x175c07d813b1062 0x16c00d87091256 0x9a006c09b0066)))) (q (q (q (w 0x15a013c831124e 0x9c01e8123126a 0x3437f82c3010e 0x3ac005805b0066) (w 0x1d404d84510036 0x2cec00a82f4801b 0x96c12e80a112b2 0x8428d810703ba)) (q (w 0x21457a83b30276 0x26c228892b0d32 0x46400280e7001a 0x1dc0128109003a) (w 0x242d180bd0b4a 0x4f40a581208043 0x7e40fe80db0462 0x1fc0408397055a))) (q (q (w 0x14fc5ac86310142 0x2d40a885db16c6 0x2f422882c30036 0x4ac01a402b8232) (w 0x57403d80a90336 0xbe228810300de 0x20c409682631425 0xbec5008056806b)) (q (w 0x4ac0b3403d8a56 0x58401b81130242 0x1fc3268141023e 0xd4017806900c6) (w 0x1d401e801b01b6 0x39c05e81090586 0x1ca401580330232 0x1a1c35d86eb0dfe))))) (q (q (q (q (w 0x3404d84510042 0x7408c800501ce 0x169403b80250212 0x862d18009017a) (w 0x219c2b5804d001d 0x176c05082ad03f2 0x7c28d8107022a 0x21457a83b30276)) (q (w 0x1144384892b1062 0x14073800d0136 0x168c05e801d0232 0x8410a807f03fe) (w 0x242d280770212 0x176c056400f804a 0x1ac08786d500be 0x1bdc48e8831008a))) (q (q (w 0x38400b85050dc6 0x12d405c80fd020e 0x54457c80a50a7e 0x1d401e801b016a) (w 0x5e08c84510586 0x2e41cc804f0975 0x1bfc38a80170226 0x1fc00786cb0dd6)) (q (w 0x7fc092821500ca 0x39c006803d0042 0x169403b85ef0bbe 0x168c04d84510212) (w 0x2405e801d0232 0x2400c8025000a 0x4ac09c4005804a 0x4f40238106801b)))) (q (q (q (w 0x724006868702c6 0xb418e81210256 0xfec05c81090086 0x304030400d81ce) (w 0x133405b80cd0112 0x2c2007c709099e 0x3c28d89050952 0x1a6457280bd0ad6)) (q (w 0x16c38488310246 0x28403b869915ca 0x2c2eb80ef0bb6 0xf9405e801b01d6) (w 0x1d404d83fb0172 0x44c01d8120801f 0x42403b8709001e 0xfec05c80a3028e))) (q (q (w 0xe2007c1190136 0xee41a4806d00ba 0x19b449c82fb06d2 0x1c3c3858063013e) (w 0x29c04a8087011e 0x10ea00bc4510246 0x2dc17487070cc6 0x3d404484d90052)) (q (w 0x12dc0f685770af2 0x122c07f829b1342 0x1bfc35d86a508a2 0x2f400d80170e2a) (w 0x5e013805b0d4a 0xbdc25b85770051 0x3741dc8439017e 0x2b94163869f1272)))))) (q (q (q (q (w 0x5c080807104ca 0x6c03b80eb0016 0x1aec03a80bd08a2 0x34007870d0dfe) (w 0xf94084807701ce 0xf9c1ff80a3028e 0x46404d83fb0172 0x7401280050026)) (q (w 0x242d280bd0b46 0x1f41c38040800b 0x6641cf825e8013 0x4dc2e980050c3a) (w 0x2e2d685a302da 0x2c1f285d30011 0x2ec44040098b5a 0x2600485ad0b46))) (q (q (w 0x2e0d281a300a9 0x42006c1950355 0xc41c8800d0096 0x2439a400b8016) (w 0x3e0048a66801b 0x144288839100cd 0xd9400a80c7036e 0x14153869114ba)) (q (w 0xc17580118ba6 0x3c00882ce8027 0x3e2ea80130006 0x240028bb700b1) (w 0x3c0de800d0006 0x2409988a88007 0x182404c40038006 0x1694001803f000a)))) (q (q (w 0x174c00581348007 0xc00080b28013 0xc004400181de 0x2c0c0a940098bde) (w 0x140048023017a 0x1c00180010006 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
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
  have u72 := (R u103 (R u71 Z303 71) 103)
  have u67 := (R u103 (R u71 Z310 71) 103)
  have u87 := (R u103 (R u71 Z313 71) 103)
  have u39 := (R u103 Z1958 103)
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
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4051,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1376,Z2237,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z474,Z4122,Z474,Z474⟩,Z1518,Z2380,Z3501⟩,⟨Z755,Z1730,(R Z2697 u114 114),Z3760⟩,⟨Z1004,(R u103 (R u71 Z1991 71) 103),(R (R Z2885 u52 52) u64 64),Z3943⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4068,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1393,Z2259,Z3308⟩,⟨⟨(R (R Z526 u67 67) u79 79),Z4142,(R (R Z526 u67 67) u79 79),(R (R Z526 u67 67) u79 79)⟩,Z1544,(R u103 Z2416 103),Z3570⟩,⟨(R u65 Z830 65),(R u103 Z1784 103),Z2757,Z3808⟩,⟨(R u70 Z1086 70),(R u103 Z2043 103),(R u122 (R u121 Z2976 121) 122),Z3977⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4087,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1421,Z2311,Z3335⟩,⟨⟨Z593,Z4164,Z593,Z593⟩,(R Z1610 u64 64),Z2483,Z3619⟩,⟨Z902,Z1849,(R Z2804 u114 114),Z3876⟩,⟨Z1163,(R u122 Z2160 122),Z3095,Z4013⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z4104,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1488,Z2353,Z3386⟩,⟨(R u70 Z664 70),Z1637,(R (R Z2642 u113 113) u123 123),Z3710⟩,⟨Z956,(R u6 Z1912 6),Z2837,Z3914⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z2221 u123 123),(R u61 Z3166 61),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4055,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1380,Z2241,Z3294⟩,⟨⟨Z486,Z4128,Z486,Z486⟩,Z1523,Z2385,Z3510⟩,⟨Z781,(R Z1745 u114 114),Z2729,Z3776⟩,⟨Z1037,(R u103 (R u71 Z1999 71) 103),Z2897,Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4074,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1405,Z2264,Z3313⟩,⟨⟨Z553,Z4146,Z553,Z553⟩,Z1564,(R u103 Z2425 103),Z3577⟩,⟨Z856,(R Z1820 u52 52),(R u50 Z2764 50),Z3827⟩,⟨(R u70 Z1095 70),Z2054,(R u122 (R Z2998 u114 114) 122),Z3985⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4091,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1449 u25 25),(R Z2326 u125 125),Z3351⟩,⟨Z625,Z1614,Z2487,Z3652⟩,⟨Z913,Z1857,Z2808,Z3883⟩,⟨Z1181,Z2170,(R u61 (R u57 Z3106 57) 61),Z4018⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4109,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1499,Z2359,Z3422⟩,⟨(R u70 Z673 70),(R u1 Z1653 1),Z2679,Z3716⟩,⟨Z978,Z1926,(R u103 Z2844 103),Z3920⟩,⟨Z1322,Z2225,(R u122 Z3196 122),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1385,Z2251,Z3298⟩,⟨⟨Z495,Z4132,Z495,Z495⟩,Z1534,Z2392,Z3517⟩,⟨(R (R Z789 u72 72) u79 79),(R Z1768 u39 39),(R (R Z2747 u113 113) u125 125),Z3783⟩,⟨(R (R Z1053 u69 69) u87 87),(R u103 (R u71 Z2004 71) 103),Z2906,Z3959⟩⟩,⟨⟨⟨Z141,Z4078,Z141,Z141⟩,Z1409,Z2269,Z3317⟩,⟨⟨Z574,Z4156,Z574,Z574⟩,(R (R Z1584 u79 79) u87 87),Z2450,Z3591⟩,⟨Z873,Z1831,Z2782,Z3831⟩,⟨(R u70 Z1103 70),Z2135,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),Z3993⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u72 72),Z4096,(R (R u70 (R Z280 u69 69) 70) u72 72),(R (R u70 (R Z280 u69 69) 70) u72 72)⟩,Z1468,Z2330,Z3373⟩,⟨(R u6 Z644 6),Z1622,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3658⟩,⟨Z928,(R u103 Z1881 103),Z2815,Z3897⟩,⟨Z1207,(R Z2192 u41 41),(R u61 (R u57 Z3116 57) 61),Z4022⟩⟩,⟨⟨⟨Z440,Z4113,Z440,Z440⟩,Z1509,Z2363,Z3433⟩,⟨Z682,(R (R Z1687 u105 105) u113 113),Z2683,Z3722⟩,⟨Z993,(R u70 Z1941 70),Z2859,Z3930⟩,⟨(R (R Z1348 u25 25) u59 59),Z2229,(R u61 Z3227 61),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4064,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1389,Z2255,Z3304⟩,⟨⟨Z510,Z4137,Z510,Z510⟩,Z1539,(R u103 Z2410 103),Z3564⟩,⟨(R u1 Z804 1),(R u103 Z1777 103),(R (R Z2752 u113 113) u125 125),Z3789⟩,⟨(R u6 Z1073 6),Z2028,Z2910,Z3969⟩⟩,⟨⟨⟨Z164,Z4082,Z164,Z164⟩,Z1415,(R u61 Z2292 61),Z3321⟩,⟨⟨Z578,Z4160,Z578,Z578⟩,Z1589,(R Z2460 u64 64),Z3613⟩,⟨(R Z896 u114 114),Z1842,Z2793,Z3868⟩,⟨(R u7 Z1122 7),(R (R Z2142 u41 41) u58 58),(R u122 Z3089 122),Z4005⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4100,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1480 u89 89) u125 125),Z2336,Z3380⟩,⟨(R u6 Z651 6),Z1633,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3689⟩,⟨(R (R Z947 u67 67) u87 87),(R u103 Z1889 103),(R Z2832 u39 39),Z3907⟩,⟨(R (R Z1214 u72 72) u87 87),(R (R Z2196 u41 41) u59 59),(R u61 (R u57 Z3123 57) 61),Z4029⟩⟩,⟨⟨⟨Z459,Z4118,Z459,Z459⟩,Z1513,Z2368,Z3439⟩,⟨(R u7 Z703 7),(R u50 Z1707 50),Z2693,Z3749⟩,⟨Z999,(R u70 Z1950 70),Z2875,Z3935⟩,⟨(R (R Z1371 u89 89) u123 123),Z2233,(R (R Z3258 u123 123) u125 125),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4052,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1377,Z2238,Z3291⟩,⟨⟨Z478,Z4123,Z478,Z478⟩,Z1519,Z2381,Z3505⟩,⟨Z758,(R Z1742 u114 114),(R Z2699 u114 114),Z3762⟩,⟨(R Z1025 u5 5),(R u103 (R u71 Z1993 71) 103),Z2890,Z3945⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4069,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1394,Z2260,Z3309⟩,⟨⟨Z527,Z4143,Z527,Z527⟩,Z1552,(R u103 Z2419 103),Z3572⟩,⟨(R (R Z840 u89 89) u113 113),(R u103 Z1789 103),(R u50 Z2758 50),Z3823⟩,⟨(R u70 Z1089 70),(R u103 Z2045 103),(R u122 (R u121 Z2978 121) 122),Z3979⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4088,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1423,Z2317,Z3337⟩,⟨⟨(R Z604 u5 5),Z4165,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1611 u64 64),Z2484,Z3620⟩,⟨Z905,Z1850,(R Z2805 u114 114),Z3877⟩,⟨Z1172,Z2161,Z3096,Z4015⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4105,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1492,Z2356,Z3388⟩,⟨(R u70 Z667 70),Z1638,(R (R Z2644 u113 113) u123 123),Z3712⟩,⟨(R Z973 u52 52),(R u6 Z1918 6),(R u103 Z2838 103),Z3916⟩,⟨(R (R Z1294 u25 25) u58 58),(R (R Z2222 u105 105) u123 123),(R u61 Z3168 61),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4057,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1381,Z2242,Z3295⟩,⟨⟨Z487,Z4129,Z487,Z487⟩,Z1531,Z2386,Z3512⟩,⟨Z784,Z1746,Z2730,Z3778⟩,⟨Z1039,(R u103 (R u71 Z2000 71) 103),Z2902,Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4075,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1406,Z2266,Z3314⟩,⟨⟨Z554,Z4153,Z554,Z554⟩,Z1567,Z2435,Z3578⟩,⟨(R u50 Z860 50),(R Z1823 u52 52),(R u50 Z2765 50),Z3828⟩,⟨(R u70 Z1097 70),(R Z2063 u72 72),Z3052,Z3987⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4092,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1456,(R (R Z2327 u105 105) u125 125),Z3352⟩,⟨(R (R Z627 u69 69) u79 79),Z1619,(R u50 Z2560 50),Z3653⟩,⟨Z916,(R (R Z1874 u5 5) u39 39),Z2810,Z3884⟩,⟨Z1200,Z2175,(R u61 (R u57 Z3110 57) 61),Z4019⟩⟩,⟨⟨⟨Z421,Z4110,Z421,Z421⟩,Z1500,Z2360,Z3424⟩,⟨(R u70 Z674 70),(R (R Z1661 u41 41) u49 49),Z2680,Z3718⟩,⟨Z984,(R u70 Z1935 70),(R u103 Z2846 103),Z3922⟩,⟨(R (R Z1344 u25 25) u59 59),Z2226,Z3198,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4061,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1386,Z2252,Z3299⟩,⟨⟨Z496,Z4134,Z496,Z496⟩,Z1535,Z2394,Z3519⟩,⟨(R (R Z790 u72 72) u79 79),(R Z1769 u39 39),(R (R Z2748 u113 113) u125 125),Z3784⟩,⟨(R (R Z1054 u69 69) u87 87),(R u103 Z2005 103),Z2907,Z3961⟩⟩,⟨⟨⟨Z161,Z4079,Z161,Z161⟩,Z1410,Z2270,Z3318⟩,⟨⟨Z575,Z4157,Z575,Z575⟩,(R (R Z1585 u79 79) u87 87),(R Z2456 u64 64),Z3598⟩,⟨Z876,Z1837,Z2783,Z3854⟩,⟨Z1105,(R (R Z2138 u41 41) u58 58),(R (R (R (R Z3076 u52 52) u58 58) u59 59) u188 188),Z3995⟩⟩,⟨⟨⟨(R (R u7 (R Z298 u5 5) 7) u39 39),Z4097,(R (R u7 (R Z298 u5 5) 7) u39 39),(R (R u7 (R Z298 u5 5) 7) u39 39)⟩,(R (R Z1476 u89 89) u125 125),Z2332,Z3375⟩,⟨(R u6 Z647 6),Z1623,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3663⟩,⟨Z933,Z1883,Z2817,Z3901⟩,⟨(R (R Z1210 u72 72) u87 87),(R (R Z2193 u41 41) u59 59),(R u61 (R u57 Z3117 57) 61),Z4023⟩⟩,⟨⟨⟨Z448,Z4114,Z448,Z448⟩,Z1510,Z2365,Z3434⟩,⟨(R u7 Z695 7),Z1693,Z2690,Z3724⟩,⟨Z995,(R u70 Z1944 70),Z2862,Z3932⟩,⟨Z1354,Z2230,(R (R Z3236 u59 59) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4065,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1390,Z2256,Z3305⟩,⟨⟨Z516,Z4138,Z516,Z516⟩,Z1540,Z2411,Z3566⟩,⟨(R (R Z814 u25 25) u49 49),(R u103 Z1778 103),Z2753,Z3791⟩,⟨(R u6 Z1074 6),(R Z2033 u39 39),Z2911,Z3971⟩⟩,⟨⟨⟨Z187,Z4084,Z187,Z187⟩,Z1418,(R Z2298 u41 41),Z3328⟩,⟨⟨Z579,Z4161,Z579,Z579⟩,Z1592,(R Z2461 u64 64),Z3615⟩,⟨(R Z897 u114 114),Z1846,Z2794,Z3870⟩,⟨(R u7 Z1127 7),(R Z2143 u58 58),(R u122 Z3090 122),Z4007⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4101,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1481,Z2340,Z3382⟩,⟨(R u6 Z653 6),Z1634,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3696⟩,⟨(R (R Z949 u67 67) u87 87),(R u103 Z1890 103),Z2833,Z3908⟩,⟨Z1269,(R (R Z2217 u105 105) u123 123),(R u61 (R u57 Z3124 57) 61),Z4030⟩⟩,⟨⟨⟨Z460,Z4119,Z460,Z460⟩,Z1514,Z2369,Z3446⟩,⟨(R u7 Z704 7),(R u50 Z1710 50),(R Z2694 u114 114),Z3756⟩,⟨Z1001,(R u70 Z1951 70),(R (R Z2880 u52 52) u64 64),Z3936⟩,⟨(R (R Z1372 u89 89) u123 123),Z2234,(R (R Z3259 u123 123) u125 125),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4053,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1378,Z2239,Z3292⟩,⟨⟨Z481,Z4124,Z481,Z481⟩,Z1520,Z2382,Z3508⟩,⟨Z777,(R Z1743 u114 114),Z2700,Z3763⟩,⟨(R Z1028 u5 5),(R u103 (R u71 Z1994 71) 103),Z2892,Z3947⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4072,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1395,Z2261,Z3310⟩,⟨⟨Z550,Z4144,Z550,Z550⟩,Z1558,Z2420,Z3574⟩,⟨Z845,Z1799,(R u50 Z2759 50),Z3825⟩,⟨(R u70 Z1091 70),Z2048,(R u122 (R u121 Z2979 121) 122),Z3981⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4089,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1427,(R (R Z2323 u105 105) u125 125),Z3339⟩,⟨⟨Z612,Z4166,Z612,Z612⟩,(R Z1612 u64 64),Z2485,Z3621⟩,⟨Z907,Z1851,Z2806,Z3879⟩,⟨Z1176,(R u122 Z2163 122),Z3098,Z4016⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4107,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1493,Z2357,Z3390⟩,⟨(R u70 Z668 70),Z1639,(R (R Z2646 u113 113) u123 123),Z3713⟩,⟨(R Z975 u52 52),(R u6 Z1920 6),(R u103 Z2840 103),Z3917⟩,⟨(R Z1295 u58 58),Z2223,(R (R Z3184 u58 58) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4058,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1382,Z2243,Z3296⟩,⟨⟨Z490,Z4130,Z490,Z490⟩,Z1532,Z2388,Z3514⟩,⟨(R (R Z786 u72 72) u79 79),Z1754,Z2736,Z3780⟩,⟨Z1048,(R u103 (R u71 Z2002 71) 103),Z2903,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4076,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1407,Z2267,Z3315⟩,⟨⟨Z557,Z4154,Z557,Z557⟩,Z1573,Z2437,Z3579⟩,⟨(R u50 Z863 50),(R Z1825 u52 52),(R u50 Z2766 50),Z3829⟩,⟨(R u70 Z1099 70),Z2117,(R (R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64) u188 188),Z3989⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4093,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1457,(R (R Z2328 u105 105) u125 125),Z3353⟩,⟨(R (R Z628 u69 69) u79 79),Z1620,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3654⟩,⟨Z919,(R (R Z1875 u5 5) u39 39),Z2811,Z3885⟩,⟨Z1202,Z2188,(R u61 (R u57 Z3111 57) 61),Z4020⟩⟩,⟨⟨⟨Z431,Z4111,Z431,Z431⟩,Z1505,Z2361,Z3425⟩,⟨(R u70 Z677 70),(R u65 Z1670 65),Z2681,Z3719⟩,⟨Z986,(R u70 Z1938 70),(R u103 Z2849 103),Z3924⟩,⟨(R (R Z1345 u25 25) u59 59),Z2227,(R Z3208 u125 125),Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4062,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1387,Z2253,Z3300⟩,⟨⟨Z503,Z4135,Z503,Z503⟩,Z1536,Z2401,Z3524⟩,⟨Z792,(R u103 Z1773 103),(R Z2750 u125 125),Z3786⟩,⟨(R u6 Z1069 6),Z2011,Z2908,Z3963⟩⟩,⟨⟨⟨Z162,Z4080,Z162,Z162⟩,Z1411,Z2276,Z3319⟩,⟨⟨Z576,Z4158,Z576,Z576⟩,(R (R Z1586 u79 79) u87 87),(R Z2458 u64 64),Z3602⟩,⟨Z882,Z1839,Z2787,Z3861⟩,⟨(R u7 Z1116 7),(R (R Z2140 u41 41) u58 58),(R (R (R (R Z3077 u52 52) u59 59) u64 64) u188 188),Z3997⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4098,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1477 u89 89) u125 125),Z2334,Z3376⟩,⟨(R u6 Z648 6),Z1627,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3670⟩,⟨Z939,Z1884,Z2819,Z3904⟩,⟨(R (R Z1212 u72 72) u87 87),(R (R Z2194 u41 41) u59 59),(R u61 (R u57 Z3118 57) 61),Z4024⟩⟩,⟨⟨⟨Z450,Z4115,Z450,Z450⟩,Z1511,Z2366,Z3436⟩,⟨(R u7 Z697 7),Z1698,Z2691,Z3733⟩,⟨Z996,(R u70 Z1946 70),Z2863,Z3933⟩,⟨Z1365,Z2231,Z3245,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4066,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1391,Z2257,Z3306⟩,⟨⟨(R (R Z521 u67 67) u79 79),Z4139,(R (R Z521 u67 67) u79 79),(R (R Z521 u67 67) u79 79)⟩,Z1541,(R u103 Z2413 103),Z3568⟩,⟨(R u65 Z821 65),Z1780,(R u50 Z2754 50),Z3792⟩,⟨(R u6 Z1076 6),(R u103 Z2038 103),(R u122 (R u121 Z2973 121) 122),Z3973⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z4085,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,Z1419,Z2304,Z3331⟩,⟨⟨Z580,Z4162,Z580,Z580⟩,Z1595,Z2473,Z3616⟩,⟨Z898,Z1847,(R Z2800 u114 114),Z3874⟩,⟨(R u7 Z1129 7),Z2154,(R u122 Z3091 122),Z4009⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4102,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1482,Z2341,Z3384⟩,⟨Z656,Z1635,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3707⟩,⟨(R (R Z950 u67 67) u87 87),(R u103 Z1892 103),Z2834,Z3910⟩,⟨(R (R Z1291 u25 25) u58 58),(R (R Z2219 u105 105) u123 123),(R u61 Z3129 61),Z4031⟩⟩,⟨⟨⟨Z463,Z4120,Z463,Z463⟩,Z1516,Z2371,Z3456⟩,⟨Z739,Z1720,(R Z2695 u114 114),Z3758⟩,⟨Z1002,Z1952,(R (R Z2881 u52 52) u64 64),Z3937⟩,⟨(R (R Z1374 u89 89) u123 123),Z2235,(R (R Z3260 u123 123) u125 125),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4054,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1379,Z2240,Z3293⟩,⟨⟨Z484,Z4127,Z484,Z484⟩,Z1522,Z2383,Z3509⟩,⟨Z778,(R Z1744 u114 114),(R Z2723 u49 49),Z3775⟩,⟨Z1035,(R u103 (R u71 Z1997 71) 103),Z2896,Z3949⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4073,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1404,Z2262,Z3312⟩,⟨⟨Z551,Z4145,Z551,Z551⟩,Z1561,(R u103 Z2422 103),Z3575⟩,⟨(R u50 Z854 50),Z1810,(R u50 Z2760 50),Z3826⟩,⟨(R u70 Z1093 70),Z2051,(R u122 (R u121 Z2982 121) 122),Z3983⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4090,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1428,(R (R Z2325 u105 105) u125 125),Z3341⟩,⟨⟨Z616,Z4167,Z616,Z616⟩,(R Z1613 u64 64),Z2486,Z3644⟩,⟨Z911,Z1852,Z2807,Z3881⟩,⟨Z1178,(R Z2165 u105 105),(R Z3103 u123 123),Z4017⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4108,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1494,Z2358,Z3403⟩,⟨(R u70 Z670 70),(R u1 Z1647 1),Z2678,Z3715⟩,⟨(R Z977 u52 52),(R u6 Z1921 6),Z2843,Z3918⟩,⟨(R Z1316 u89 89),Z2224,(R u122 Z3195 122),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1384,Z2250,Z3297⟩,⟨⟨Z493,Z4131,Z493,Z493⟩,Z1533,Z2389,Z3515⟩,⟨(R (R Z787 u72 72) u79 79),Z1760,Z2742,Z3782⟩,⟨(R (R Z1051 u69 69) u87 87),(R u103 (R u71 Z2003 71) 103),Z2904,Z3957⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4077,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1408,Z2268,Z3316⟩,⟨⟨Z560,Z4155,Z560,Z560⟩,(R (R Z1581 u79 79) u87 87),Z2439,Z3589⟩,⟨Z872,Z1828,Z2781,Z3830⟩,⟨(R u70 Z1102 70),Z2132,(R (R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64) u188 188),Z3991⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4094,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1462,Z2329,Z3372⟩,⟨Z633,Z1621,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3656⟩,⟨Z926,(R u103 Z1880 103),Z2813,Z3886⟩,⟨Z1204,(R (R Z2191 u41 41) u59 59),(R u61 (R u57 Z3112 57) 61),Z4021⟩⟩,⟨⟨⟨Z437,Z4112,Z437,Z437⟩,Z1508,Z2362,Z3432⟩,⟨(R u70 Z679 70),(R u65 Z1673 65),Z2682,Z3721⟩,⟨Z992,(R u70 Z1940 70),(R Z2854 u87 87),Z3928⟩,⟨(R (R Z1346 u25 25) u59 59),Z2228,Z3211,Z4040⟩⟩⟩,⟨⟨⟨⟨Z35,Z4063,Z35,Z35⟩,Z1388,Z2254,Z3303⟩,⟨⟨Z504,Z4136,Z504,Z504⟩,Z1537,Z2409,Z3563⟩,⟨(R u1 Z795 1),Z1774,(R (R Z2751 u113 113) u125 125),Z3787⟩,⟨(R u6 Z1071 6),Z2025,Z2909,Z3967⟩⟩,⟨⟨⟨Z163,Z4081,Z163,Z163⟩,Z1414,(R u61 Z2279 61),Z3320⟩,⟨⟨Z577,Z4159,Z577,Z577⟩,Z1587,(R Z2459 u64 64),Z3610⟩,⟨(R Z895 u114 114),Z1841,Z2788,Z3866⟩,⟨(R u7 Z1120 7),(R (R Z2141 u41 41) u58 58),(R (R (R (R Z3078 u52 52) u58 58) u64 64) u188 188),Z3999⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4099,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1479 u89 89) u125 125),Z2335,Z3378⟩,⟨(R u6 Z650 6),Z1628,Z2594,Z3674⟩,⟨(R (R Z945 u67 67) u87 87),Z1886,Z2824,Z3906⟩,⟨(R (R Z1213 u72 72) u87 87),(R Z2195 u59 59),(R u61 (R u57 Z3122 57) 61),Z4027⟩⟩,⟨⟨⟨Z451,Z4117,Z451,Z451⟩,Z1512,Z2367,Z3437⟩,⟨(R u7 Z700 7),(R u50 Z1701 50),Z2692,Z3737⟩,⟨Z998,(R u70 Z1949 70),Z2869,Z3934⟩,⟨(R (R Z1370 u89 89) u123 123),Z2232,Z3247,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4067,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1392,Z2258,Z3307⟩,⟨⟨(R (R Z522 u67 67) u79 79),Z4141,(R (R Z522 u67 67) u79 79),(R (R Z522 u67 67) u79 79)⟩,Z1543,Z2414,Z3569⟩,⟨(R u65 Z824 65),(R u103 Z1783 103),Z2756,Z3803⟩,⟨(R u6 Z1077 6),(R u103 Z2042 103),(R u122 (R u121 Z2975 121) 122),Z3975⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),Z4086,(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,Z1420,Z2306,Z3333⟩,⟨⟨Z587,Z4163,Z587,Z587⟩,(R Z1609 u64 64),Z2482,Z3617⟩,⟨Z900,Z1848,(R Z2801 u114 114),Z3875⟩,⟨(R u7 Z1130 7),(R u122 Z2155 122),(R u122 Z3094 122),Z4011⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4103,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1485,Z2342,Z3385⟩,⟨(R u70 Z661 70),Z1636,(R (R Z2641 u113 113) u123 123),Z3708⟩,⟨Z951,Z1895,(R u103 Z2835 103),Z3912⟩,⟨(R (R Z1292 u25 25) u58 58),(R (R Z2220 u105 105) u123 123),Z3158,Z4032⟩⟩,⟨⟨⟨Z472,Z4121,Z472,Z472⟩,Z1517,Z2377,Z3479⟩,⟨Z749,Z1721,(R Z2696 u114 114),Z3759⟩,⟨Z1003,(R u103 (R u71 Z1988 71) 103),(R (R Z2884 u52 52) u64 64),Z3938⟩,⟨Z1375,Z2236,(R Z3261 u125 125),Z4050⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
