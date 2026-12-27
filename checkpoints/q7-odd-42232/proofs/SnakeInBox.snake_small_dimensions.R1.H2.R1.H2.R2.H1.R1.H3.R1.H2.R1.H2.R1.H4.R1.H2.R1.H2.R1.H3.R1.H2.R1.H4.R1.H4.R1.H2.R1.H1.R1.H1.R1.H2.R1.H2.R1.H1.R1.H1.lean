import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1091938 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16980091037) (lf 132507057856721) (lf 9518817198302440767492)) (node (lf 118209782145171) (lf 12175256455500821782594) (lf 3424567) (lf 118209782145171)) (node (lf 127005338443943) (lf 120960977551514) (lf 3441023) (lf 127005338443943)) (node (lf 103366442500260) (lf 62129454227497) (lf 819272) (lf 103366442500260))) (node (node (lf 581639) (lf 140200551866551) (lf 136904768684216) (lf 581639)) (node (lf 120409073885339) (lf 14832738501) (lf 3375433) (lf 120409073885339)) (node (lf 58827831877675) (lf 6376087631) (lf 1106020) (lf 58827831877675)) (node (lf 35737953558569) (lf 1071986469458493610) (lf 139652339056726) (lf 35737953558569))) (node (node (lf 1695879) (lf 1597507) (lf 3195139) (lf 1695879)) (node (lf 2214846487) (lf 131955422757008) (lf 3408225) (lf 2214846487)) (node (lf 12684992677) (lf 6241787937) (lf 11274977320) (lf 12684992677)) (node (lf 16711622809) (lf 1135039063399170220) (lf 16711622809) (lf 16711622809))) (node (node (lf 12013723795) (lf 56629748359235) (lf 3260687) (lf 12013723795)) (node (lf 11476967587) (lf 5973401673) (lf 3285391) (lf 11476967587)) (node (lf 62125695672361) (lf 1612345848116068390) (lf 12482936890) (lf 62125695672361)) (node (lf 1548349) (lf 140203773485263) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1335443) (lf 35738356211759) (lf 1085498367650955440) (lf 1335443)) (node (lf 84628054144109948558278664) (lf 129207314784459) (lf 3391803) (lf 84628054144109948558278664)) (node (lf 8486285992611741450374) (lf 6241869901) (lf 1089608) (lf 8486285992611741450374)) (node (lf 103366442385556) (lf 136904835915945) (lf 17046683720) (lf 103366442385556))) (node (node (lf 1630343) (lf 140200551833759) (lf 16980345020) (lf 1630343)) (node (lf 981871590655615122) (lf 5302214727) (lf 3490121) (lf 981871590655615122)) (node (lf 102816082665643) (lf 8523604047) (lf 819217) (lf 102816082665643)) (node (lf 12953526455) (lf 62129722712165) (lf 15704342628) (lf 12953526455))) (node (node (lf 927837191354318982) (lf 13624729795) (lf 3449251) (lf 927837191354318982)) (node (lf 12819095707) (lf 1540282755513507862) (lf 3514795) (lf 12819095707)) (node (lf 4228259887) (lf 1585317652275527712) (lf 131952670539816) (lf 4228259887)) (node (lf 1531963) (lf 62129856929871) (lf 1531963) (lf 1531963))) (node (node (lf 10537345173) (lf 98531217821735768159698950) (lf 3424537) (lf 10537345173)) (node (lf 1351717) (lf 48933972287513) (lf 3457393) (lf 1351717)) (node (lf 106114751766697) (lf 1071984270166999206) (lf 131953878499386) (lf 106114751766697)) (node (lf 139101174472891) (lf 9372026984762366017742) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 172037) (lf 106115691405495) (lf 991317) (lf 172037)) (node (lf 7969822190145161576584) (lf 981897982156300482) (lf 3408193) (lf 7969822190145161576584)) (node (lf 89464347826477860678582280) (lf 8389369941) (lf 819205) (lf 89464347826477860678582280)) (node (lf 1396149973036613654) (lf 61030211084363) (lf 15435874388) (lf 1396149973036613654))) (node (node (lf 9887797121271134814212) (lf 1581121) (lf 210015244632126) (lf 9887797121271134814212)) (node (lf 12684861595) (lf 14966972615) (lf 3391829) (lf 12684861595)) (node (lf 837765199746654370) (lf 122610245099727) (lf 10201137176) (lf 837765199746654370)) (node (lf 136902151184567) (lf 62129722662957) (lf 17046683748) (lf 136902151184567))) (node (node (lf 663569) (lf 46734143692867) (lf 3227913) (lf 663569)) (node (lf 4362346527) (lf 122609976533143) (lf 3359079) (lf 4362346527)) (node (lf 12819226795) (lf 15772442819) (lf 12214501430) (lf 12819226795)) (node (lf 105015911276715) (lf 69826572574799) (lf 105015911276715) (lf 105015911276715))) (node (node (lf 30238650343447) (lf 48933166964805) (lf 3424553) (lf 30238650343447)) (node (lf 1368103) (lf 1794139) (lf 3252619) (lf 1368103)) (node (lf 1466515) (lf 1908841) (lf 117660629778496) (lf 1466515)) (node (lf 139100906021037) (lf 1974385) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 1613957) (lf 140200686117039) (lf 136904835801273) (lf 1613957)) (node (lf 50031738724379) (lf 14832738507) (lf 3547567) (lf 50031738724379)) (node (lf 128104984289445) (lf 121510666272924) (lf 688135) (lf 128104984289445)) (node (lf 828762948696850582) (lf 130307900137643) (lf 16912449620) (lf 828762948696850582))) (node (node (lf 918828892453732484) (lf 11806208975238779568160) (lf 17114710206) (lf 918828892453732484)) (node (lf 14832378013) (lf 5436465225) (lf 3473751) (lf 14832378013)) (node (lf 90673421238059478307651620) (lf 140202699612319) (lf 128653061865496) (lf 90673421238059478307651620)) (node (lf 12953526425) (lf 139104127639725) (lf 131957099724906) (lf 12953526425))) (node (node (lf 1812127763) (lf 112163408068740) (lf 3260685) (lf 1812127763)) (node (lf 87045020344130017658339344) (lf 122060220711062) (lf 3539303) (lf 87045020344130017658339344)) (node (lf 16040583343) (lf 13134568226422339960868) (lf 131953610063926) (lf 16040583343)) (node (lf 855787295844221082) (lf 140203907735783) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 118207768879251) (lf 1663051) (lf 3522861) (lf 118207768879251)) (node (lf 56628540153895) (lf 122610379350171) (lf 3416479) (lf 56628540153895)) (node (lf 12550824099) (lf 62129454243913) (lf 131954281152576) (lf 12550824099)) (node (lf 16980123837) (lf 13577312605488510795824) (lf 16980123837) (lf 16980123837))))) (node (node (node (node (lf 1204359) (lf 1564735) (lf 132507057856689) (lf 1204359)) (node (lf 118209782210711) (lf 12175328513094859710530) (lf 3473719) (lf 118209782210711)) (node (lf 127005875298467) (lf 122060489179290) (lf 3473791) (lf 127005875298467)) (node (lf 103366442500244) (lf 57731139051561) (lf 15435874376) (lf 103366442500244))) (node (node (lf 1122439) (lf 140200551866543) (lf 2072701) (lf 1122439)) (node (lf 120409073901723) (lf 15906611405) (lf 3408201) (lf 120409073901723)) (node (lf 58827831894059) (lf 8523604059) (lf 16912539772) (lf 58827831894059)) (node (lf 35737953558553) (lf 1062978719843958954) (lf 14630551642) (lf 35737953558553))) (node (node (lf 1433759) (lf 5033730115) (lf 3219847) (lf 1433759)) (node (lf 4228112407) (lf 12544200349672429617172) (lf 3440993) (lf 4228112407)) (node (lf 15906218149) (lf 1585318752055656528) (lf 11275108392) (lf 15906218149)) (node (lf 136902151184553) (lf 1957999) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 801725406134829203) (lf 47834058006599) (lf 3326223) (lf 801725406134829203)) (node (lf 15235063971) (lf 5973401625) (lf 3375473) (lf 15235063971)) (node (lf 62126769446957) (lf 128108608643239) (lf 117660227125306) (lf 62126769446957)) (node (lf 35738222026797) (lf 140203773485231) (lf 35738222026797) (lf 35738222026797)))) (node (node (node (lf 1597587) (lf 35738356211743) (lf 1859763) (lf 1597587)) (node (lf 84628054252200188107210760) (lf 120410416439491) (lf 3522875) (lf 84628054252200188107210760)) (node (lf 8486322024707295297670) (lf 8389369947) (lf 688133) (lf 8486322024707295297670)) (node (lf 1396149973103861798) (lf 136905372803241) (lf 14362001492) (lf 1396149973103861798))) (node (node (lf 40134926082057) (lf 7084410014100092207262) (lf 139104060407996) (lf 40134926082057)) (node (lf 1286173) (lf 7449731147) (lf 3195211) (lf 1286173)) (node (lf 129204361732267) (lf 8523603999) (lf 1187940) (lf 129204361732267)) (node (lf 12416639145) (lf 62129722712141) (lf 16107044964) (lf 12416639145))) (node (node (lf 139273) (lf 15235342531) (lf 3482023) (lf 139273)) (node (lf 14966579355) (lf 122610110881991) (lf 3539297) (lf 14966579355)) (node (lf 3154468903) (lf 15772475619) (lf 139649252048936) (lf 3154468903)) (node (lf 1414164371881812010) (lf 62129856929839) (lf 1414164371881812010) (lf 1414164371881812010))) (node (node (lf 702645114753925252) (lf 963883583311200390) (lf 3244315) (lf 702645114753925252)) (node (lf 55528357437477) (lf 5973286937) (lf 3482023) (lf 55528357437477)) (node (lf 1499315) (lf 1044962122311188646) (lf 139650460008506) (lf 1499315)) (node (lf 12685107373) (lf 9372026984762366017710) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 1122437) (lf 140200686117051) (lf 1024101) (lf 1122437)) (node (lf 1269787) (lf 1053955576194228418) (lf 3473729) (lf 1269787)) (node (lf 89464347826477860678565896) (lf 6241820701) (lf 1089636) (lf 89464347826477860678565896)) (node (lf 105015777091751) (lf 61030211084331) (lf 15704342612) (lf 105015777091751))) (node (node (lf 1417373) (lf 35738222010401) (lf 210015244501054) (lf 1417373)) (node (lf 14832345243) (lf 16040714439) (lf 3359063) (lf 14832345243)) (node (lf 1053937981860438178) (lf 140202699612375) (lf 10201235480) (lf 1053937981860438178)) (node (lf 136901614297257) (lf 110016824868412175078228012) (lf 128658296356966) (lf 136901614297257))) (node (node (lf 1187977) (lf 46734412161093) (lf 3178765) (lf 1187977)) (node (lf 2214830105) (lf 122060287959238) (lf 3424615) (lf 2214830105)) (node (lf 16040452267) (lf 15772442787) (lf 12214632502) (lf 16040452267)) (node (lf 105015911276699) (lf 69826572574767) (lf 105015911276699) (lf 105015911276699))) (node (node (lf 47832447000599) (lf 99135754527527676485877828) (lf 3522857) (lf 47832447000599)) (node (lf 30239321546787) (lf 52233044189259) (lf 3449251) (lf 30239321546787)) (node (lf 12550856883) (lf 62129454243941) (lf 12885721152) (lf 12550856883)) (node (lf 139100906021021) (lf 62129856946225) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 73735) (lf 140200686117023) (lf 16712007896) (lf 73735)) (node (lf 50031738740763) (lf 15906480331) (lf 3211591) (lf 50031738740763)) (node (lf 6789194545579406164104) (lf 138553297830044) (lf 1106004) (lf 6789194545579406164104)) (node (lf 855785096552431766) (lf 129207851638955) (lf 17046683732) (lf 855785096552431766))) (node (node (lf 9961593105864873607174) (lf 11806208975238511067168) (lf 17114579134) (lf 9961593105864873607174)) (node (lf 12684861589) (lf 5436448841) (lf 3490135) (lf 12684861589)) (node (lf 11611234469) (lf 140202699579599) (lf 139648178307096) (lf 11611234469)) (node (lf 16711688377) (lf 139104396091597) (lf 139653681234026) (lf 16711688377))) (node (node (lf 10134659219) (lf 13691822212) (lf 3326221) (lf 10134659219)) (node (lf 725166411895472272) (lf 1777753) (lf 3359083) (lf 725166411895472272)) (node (lf 62125695688745) (lf 1892455) (lf 139650191573046) (lf 62125695688745)) (node (lf 855787295844155546) (lf 140203907735759) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 100615985504407) (lf 58829979623499) (lf 3178801) (lf 100615985504407)) (node (lf 56628540137507) (lf 121510733373595) (lf 3359103) (lf 56628540137507)) (node (lf 12550824083) (lf 62129454243881) (lf 139650862661696) (lf 12550824083)) (node (lf 139101174472877) (lf 13577312605488242360368) (lf 139101174472877) (lf 139101174472877))))) (node (node (node (node (lf 1335431) (lf 35738356244535) (lf 1085498367919587504) (lf 1335431)) (node (lf 6715326495144419672198) (lf 120410416455883) (lf 3506487) (lf 6715326495144419672198)) (node (lf 127005875364007) (lf 1810525) (lf 3506559) (lf 127005875364007)) (node (lf 101167016476820) (lf 62129453998121) (lf 15704342600) (lf 101167016476820))) (node (node (lf 1237127) (lf 140200551866527) (lf 16980476124) (lf 1237127)) (node (lf 120409073868947) (lf 5436465227) (lf 3424585) (lf 120409073868947)) (node (lf 58827831861283) (lf 6376087583) (lf 688145) (lf 58827831861283)) (node (lf 31339772715033) (lf 1071985919098699946) (lf 138553095848026) (lf 31339772715033))) (node (node (lf 1695903) (lf 13624713411) (lf 3227907) (lf 1695903)) (node (lf 12819112095) (lf 1761367) (lf 3473761) (lf 12819112095)) (node (lf 15906349229) (lf 1585318752055656480) (lf 126455112319016) (lf 15906349229)) (node (lf 136902151184537) (lf 62129856929895) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 46731190542357) (lf 56630151028807) (lf 3178773) (lf 46731190542357)) (node (lf 11476983971) (lf 5973385289) (lf 3408241) (lf 11476983971)) (node (lf 62126769446953) (lf 131407143526599) (lf 12483067962) (lf 62126769446953)) (node (lf 35738222026781) (lf 140203773452495) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 873787397950718084) (lf 69823350956087) (lf 1851570) (lf 873787397950718084)) (node (lf 84628054252200188107194376) (lf 129207314800843) (lf 3350935) (lf 84628054252200188107194376)) (node (lf 1384489) (lf 6241869853) (lf 1089620) (lf 1384489)) (node (lf 1396149973103861782) (lf 131957033582760) (lf 14630469716) (lf 1396149973103861782))) (node (node (lf 79790579942186610048679940) (lf 9371810785588751483038) (lf 139104060407996) (lf 79790579942186610048679940)) (node (lf 6241394717) (lf 13893198023) (lf 3342667) (lf 6241394717)) (node (lf 129205167038635) (lf 69825364451415) (lf 100065759117336) (lf 129205167038635)) (node (lf 12416639129) (lf 62129722712109) (lf 16643981412) (lf 12416639129))) (node (node (lf 270353) (lf 15235375299) (lf 3514795) (lf 270353)) (node (lf 12819095703) (lf 122610110881943) (lf 3375461) (lf 12819095703)) (node (lf 12819243183) (lf 15504007363) (lf 102266795671606) (lf 12819243183)) (node (lf 1414164371881811994) (lf 69826572574823) (lf 1414164371881811994) (lf 1414164371881811994))) (node (node (lf 1237015) (lf 1035941177349128326) (lf 3277083) (lf 1237015)) (node (lf 11611218085) (lf 136903762043033) (lf 3506545) (lf 11611218085)) (node (lf 1532083) (lf 1071984270166769830) (lf 12885491776) (lf 1532083)) (node (lf 12685107357) (lf 8855513644349823500462) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 1220741) (lf 106115691372703) (lf 1024085) (lf 1220741)) (node (lf 50029859676187) (lf 1679437) (lf 3506497) (lf 50029859676187)) (node (lf 128105521160359) (lf 139103053766861) (lf 16912523388) (lf 128105521160359)) (node (lf 855785096552530086) (lf 1630363545496281162) (lf 16107044948) (lf 855785096552530086))) (node (node (lf 1679517) (lf 35737953509409) (lf 1720444884026638398) (lf 1679517)) (node (lf 10805813397) (lf 16040845519) (lf 3408215) (lf 10805813397)) (node (lf 3288703013) (lf 122610245099679) (lf 10201366552) (lf 3288703013)) (node (lf 136901614297241) (lf 139104396091627) (lf 131956831289446) (lf 136901614297241))) (node (node (lf 1319057) (lf 55530505183301) (lf 3195149) (lf 1319057)) (node (lf 4362346525) (lf 122060287959190) (lf 3457383) (lf 4362346525)) (node (lf 12819226791) (lf 1053968771877191842) (lf 126456051843126) (lf 12819226791)) (node (lf 102816351084699) (lf 69826438324327) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 47832446984211) (lf 99135754527527676485877768) (lf 3326251) (lf 47832446984211)) (node (lf 56627600613411) (lf 1558297154291458122) (lf 3187075) (lf 56627600613411)) (node (lf 12282388643) (lf 57731273498697) (lf 126456722931776) (lf 12282388643)) (node (lf 12953559213) (lf 13577312605488510992464) (lf 12953559213) (lf 12953559213)))) (node (node (node (lf 188423) (lf 105015911309487) (lf 16712007864) (lf 188423)) (node (lf 50031738707987) (lf 14832771277) (lf 3227975) (lf 50031738707987)) (node (lf 1400875) (lf 1826911) (lf 14362402902) (lf 1400875)) (node (lf 855784546461073558) (lf 1071986469458690250) (lf 14362116182) (lf 855784546461073558))) (node (node (lf 1302663) (lf 869299194305118384) (lf 140203706269886) (lf 1302663)) (node (lf 14832345237) (lf 7583965257) (lf 3391835) (lf 14832345237)) (node (lf 12684992683) (lf 140202699579551) (lf 102265856147496) (lf 12684992683)) (node (lf 12416524441) (lf 139104396091565) (lf 139654083887216) (lf 12416524441))) (node (node (lf 10403094675) (lf 1630279) (lf 3162383) (lf 10403094675)) (node (lf 864779649745649808) (lf 5973401685) (lf 3391851) (lf 864779649745649808)) (node (lf 62126769446959) (lf 1612349146718330950) (lf 105565599039546) (lf 62126769446959)) (node (lf 846779546229620890) (lf 140203907735727) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 118209782161559) (lf 58829979639883) (lf 3359031) (lf 118209782161559)) (node (lf 100616656707747) (lf 122060556427466) (lf 3383707) (lf 100616656707747)) (node (lf 12685090995) (lf 57731273269289) (lf 688200) (lf 12685090995)) (node (lf 139101174472861) (lf 13577312604388730732592) (lf 139101174472861) (lf 139101174472861))))) (node (node (node (node (lf 1597575) (lf 69823350956091) (lf 1085498367919390896) (lf 1597575)) (node (lf 1253401) (lf 120410282221763) (lf 3522871) (lf 1253401)) (node (lf 6715398561535624495238) (lf 6241869909) (lf 3539327) (lf 6715398561535624495238)) (node (lf 103366039732372) (lf 136905372803303) (lf 16107044936) (lf 103366039732372))) (node (node (lf 1368199) (lf 140200551833775) (lf 16980476092) (lf 1368199)) (node (lf 837756402579759250) (lf 5436465223) (lf 3457353) (lf 837756402579759250)) (node (lf 10994520702001000833058) (lf 8523604055) (lf 1187924) (lf 10994520702001000833058)) (node (lf 35737953443865) (lf 1941613) (lf 15435874404) (lf 35737953443865))) (node (node (lf 1695919) (lf 15235326147) (lf 3350935) (lf 1695919)) (node (lf 10671579287) (lf 1540282755513507910) (lf 3490145) (lf 10671579287)) (node (lf 1433647) (lf 1585318751787155488) (lf 128654135607336) (lf 1433647)) (node (lf 136901614182553) (lf 69826572574827) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 10182728842672787832836) (lf 56630687899719) (lf 3326231) (lf 10182728842672787832836)) (node (lf 15235113123) (lf 5973385241) (lf 3441009) (lf 15235113123)) (node (lf 91882494649641645491191824) (lf 1071984270166999238) (lf 126456320278586) (lf 91882494649641645491191824)) (node (lf 12953559227) (lf 140203773452463) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 73733) (lf 69823216705591) (lf 991333) (lf 73733)) (node (lf 119307280490633) (lf 129207314768067) (lf 3375425) (lf 119307280490633)) (node (lf 89464347826474012186542088) (lf 6241820749) (lf 14362386518) (lf 89464347826474012186542088)) (node (lf 1396146674501730326) (lf 1925227) (lf 819284) (lf 1396146674501730326))) (node (node (lf 756683911430455428) (lf 9371810785588483047582) (lf 210015244632158) (lf 756683911430455428)) (node (lf 10537361557) (lf 16040714443) (lf 3391821) (lf 10537361557)) (node (lf 129205167055019) (lf 69825364418639) (lf 105563317338136) (lf 129205167055019)) (node (lf 16711622839) (lf 59930565189677) (lf 16912449636) (lf 16711622839))) (node (node (lf 401425) (lf 1017924579749298371) (lf 3547567) (lf 401425)) (node (lf 14966841503) (lf 119311441649815) (lf 3424613) (lf 14966841503)) (node (lf 11745452199) (lf 15504007331) (lf 105565330604086) (lf 11745452199)) (node (lf 103916399648923) (lf 62129856897103) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 30238247673875) (lf 44535120453701) (lf 3277089) (lf 30238247673875)) (node (lf 774711505958748292) (lf 14564376728) (lf 3539313) (lf 774711505958748292)) (node (lf 1466531) (lf 1071983720075411622) (lf 12885590080) (lf 1466531)) (node (lf 16980091067) (lf 9372026984762365821102) (lf 16980091067) (lf 16980091067)))) (node (node (node (lf 1351813) (lf 140200686117047) (lf 827477) (lf 1351813)) (node (lf 50029725442067) (lf 100344827939109294114947140) (lf 3522881) (lf 50029725442067)) (node (lf 128104447402121) (lf 139103053766813) (lf 1105992) (lf 128104447402121)) (node (lf 855785096552530070) (lf 1630363545496281130) (lf 16643981396) (lf 855785096552530070))) (node (node (lf 1679533) (lf 11806208975238779568176) (lf 17114710238) (lf 1679533)) (node (lf 12684894365) (lf 8781650092566125297862) (lf 3424599) (lf 12684894365)) (node (lf 7315267629) (lf 140202699612367) (lf 126454038577176) (lf 7315267629)) (node (lf 12953526441) (lf 139104127639757) (lf 139653412798566) (lf 12953526441))) (node (node (lf 1712273) (lf 55531042054213) (lf 3244301) (lf 1712273)) (node (lf 4362346521) (lf 118761685827734) (lf 3506535) (lf 4362346521)) (node (lf 16040452263) (lf 59930162274341) (lf 128655075131446) (lf 16040452263)) (node (lf 855787295844221098) (lf 140203907735787) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 84023517546408279781031942) (lf 99135754527527676485861384) (lf 3457325) (lf 84023517546408279781031942)) (node (lf 56628003282983) (lf 1558297154291458074) (lf 3219847) (lf 56628003282983)) (node (lf 12282388627) (lf 57731273498665) (lf 128655746220096) (lf 12282388627)) (node (lf 12953559197) (lf 13577312605488510992432) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 319495) (lf 105015911309471) (lf 16711876792) (lf 319495)) (node (lf 10404368998033204142098) (lf 15906513101) (lf 3342663) (lf 10404368998033204142098)) (node (lf 32438613270563) (lf 6376087639) (lf 819207) (lf 32438613270563)) (node (lf 1515577) (lf 1071986469458690218) (lf 131955757547606) (lf 1515577))) (node (node (lf 1433735) (lf 869298094524989600) (lf 3162371) (lf 1433735)) (node (lf 14832607389) (lf 114912791199888) (lf 3375457) (lf 14832607389)) (node (lf 15906218155) (lf 1144036915261587614) (lf 11274879016) (lf 15906218155)) (node (lf 16711622825) (lf 1080994218401956012) (lf 138555109113976) (lf 16711622825))) (node (node (lf 10403111059) (lf 47833655337027) (lf 3211535) (lf 10403111059)) (node (lf 2886000675) (lf 48934106603593) (lf 3342701) (lf 2886000675)) (node (lf 35737416605737) (lf 1612349146718330918) (lf 12482838586) (lf 35737416605737)) (node (lf 855786745484361882) (lf 140203773485287) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 100615985488019) (lf 58829979607107) (lf 3408183) (lf 100615985488019)) (node (lf 100617059377319) (lf 122060556427418) (lf 3408255) (lf 100617059377319)) (node (lf 12685090965) (lf 62129454227529) (lf 14362001480) (lf 12685090965)) (node (lf 16980091053) (lf 132507192107241) (lf 16980091053) (lf 16980091053))))))
set_option maxRecDepth 65536 in
private def p1091938 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170620784110b1d 0x117a2e1c45f0075 0x401d844109ee 0x171610784308883) (w 0x171e1dc83b70071 0x114a2e4c4d106b9 0x4018843f09ea 0xd4414783a2887f)) (q (w 0x172e1e2835e88a7 0x110e018844308a9 0x7cc2e3445588be 0x173618a803888bf) (w 0x6322e7c0f90315 0x29417f45d180e6 0x175627584d48ba7 0xf6c21b45d78906))) (q (q (w 0x894111804887b7 0x4a609481da8bb3 0xc020edc29b0849 0x56402445db8536) (w 0x136e27e84da8bbb 0x17722efc3a9072d 0xa640ed42b38566 0x177627e84d083b7)) (q (w 0x6622f0c1f9084d 0x12722f1c16b035e 0x6ec20e449d89e2 0x179e27985008bcb) (w 0x113425445e9896e 0x12a60d8841c889b 0x13ea2f5c33305b1 0x6fc21045ed89fa)))) (q (q (q (w 0x12c627c84b08bdf 0x17c60b581ab0331 0x17ce19e83dd0091 0x17d60b581a9032d) (w 0x10722fbc3230865 0xc0a0e1c3890386 0x65a146c331051a 0x7622fcc16b035e)) (q (w 0x8340c545fb82da 0x11f427e848e8bfb 0x1124240818a891f 0x177425f45ff8a02) (w 0x179e2f384308bbb 0x107a300c3bd0071 0x3c42f146038376 0x181e0d7841e8c0b))) (q (q (w 0x122304c3870835 0x17cc21d460b82aa 0x17b425f45f38872 0x10da307c42f0c1b) (w 0x184619d83e587ca 0xb1a309c3270865 0xdcc1af461584ce 0x99c1b04617879a)) (q (w 0x186e1e6835c8c33 0x11c2300c3bb0c01 0x113c239447189e6 0x18760fc842888e7) (w 0x128230fc0a503bd 0x118a310c4d109fa 0x602223c03b088e 0xe20f3c16d03ce))))) (q (q (q (q (w 0x99c1ae44638776 0x8040ff84628c47 0x18960b2811288c7 0x107a259c4fd0965) (w 0x13cc25b46278382 0x17a62f482c6896f 0xfe2314c20d0865 0xf5c21b462b874e)) (q (w 0x18b60e0841c87af 0x60a253c4eb094d 0xc5c2e6462f83f2 0xdd41bb853e8b9b) (w 0x160c1c185448c63 0xe0c2a446318c62 0x7ec2e646338b0e 0x10a20fdc425084e))) (q (q (w 0x18cc2d541fd83fa 0xa416c851c8c67 0xdfc2a14635804a 0xe042c04637870a) (w 0x14fe31986370a7e 0x21212cc2a104b1 0x9ec21f406180c2 0x9fe04c809d04fe)) (q (w 0x48409282f705ea 0x344105823a8c67 0x138c27e85c88417 0x1cc0c745c987ea) (w 0x115622a803a8c6f 0x63231cc3870839 0x18f6039863b840a 0xff231fc3d506bd)))) (q (q (q (w 0xf541ae4641857a 0x125a322c2670c87 0x81c2fb444f889e 0x17de1498302892f) (w 0x10aa323c1bf0839 0x6cc0cc464983c2 0x19361e3842e8c97 0xb22327c16507ed)) (q (w 0x105c295465180e6 0x2c1aa45278a4e 0x1324242452b8012 0xd2c1ce44858976) (w 0x195627984d28ca7 0x13cc24046578a02 0x8342ff86288903 0x196615e83428bff))) (q (q (w 0x3e41af465b85ca 0x1124280842e8cbb 0xbb4313444989a6 0x112c241818a8cbf) (w 0xf0c21c444b89aa 0x13440c5835f0406 0xf141ae447d88fa 0x2460da80908cc3)) (q (w 0x13ec331c4fd09c5 0x12fa332c3f509f7 0x75418146678966 0x10320eac28f08a6) (w 0x2942fb445382da 0x132426345f78016 0x19a63068344898f 0xd72141c64d0505)))))) (q (q (q (q (q (w 0x12e4335c4eb09aa 0x19be133866d858e 0x99c2f4c5e9085d 0x81c2184671879a) (w 0x13a627584e88ce7 0x10ca32cc2e10cb1 0x186e1b9861b0cae 0x121a33ac3d9086d)) (q (w 0x13cc25244878932 0xe6e1cd8302894b 0x11a2335c66b0a05 0x13cc267446989e6) (w 0x13ce0b9840c899f 0x118a33bc16507f9 0x19e621284290a1a 0x1172231c51308c5))) (q (q (w 0xcf421d445d89ea 0xa7421244f58452 0xafa14ec401057e 0x100620284090776) (w 0x19ee28d84170a41 0xf6a33ec2490525 0x88c21c467f8676 0x9c305468187ba)) (q (w 0xcf4165836d0c17 0x19d430483870872 0xf6633f852707b2 0xc0c16c83150cf9) (w 0x12406480cd05fe 0x10dc1eb863507ba 0x149c16283330876 0x112c1ae43d78cfe)))) (q (q (q (w 0x150c1be844b81f2 0x18d62a985a70b02 0x154233ec4170a81 0x105c2c84683882e) (w 0x19f4341844b0d0b 0x67c0df86350c62 0xffe1e183ff083a 0x14b429781a10895)) (q (w 0x15440d3844a8a5b 0x19f429684170ade 0x69c31a444b8d0a 0x112c2b985350a86) (w 0x5f420e83710716 0x92c20683ff084e 0xb64176825d04da 0x19fc10183d905aa))) (q (q (w 0xf0c06682290436 0x19fc024833d086e 0x78c22a417d8a4e 0x26c0e582ab04f6) (w 0xbdc31982f506be 0x13ac24484bd09aa 0x11fc241830509f2 0x2ac0c585a90852)) (q (w 0x68407c83b508c6 0x15942a184070c02 0x144428f85290b4e 0x144c2d185730aa6) (w 0xd0a1ffc371053a 0xb5a137c27104de 0x61c20c81c100c2 0x9bc1ac80e90312))))) (q (q (q (q (w 0x10a418280bd0afa 0x180405f825d06e2 0x105c33c850d074e 0x133425f84d506c2) (w 0x11f424184fd09d6 0x89c02182030316 0xa742038371063a 0x149c21b867f0802)) (q (w 0x3e40be814d07ba 0x107c176852e80c3 0x1840cf81a1034a 0xffc33e817d0432) (w 0x89c21b831d0802 0x51c1ee814d0432 0xf5c10185d902fa 0x1a0c293867f07b2))) (q (q (w 0x10dc18e840107fe 0xf740a68219044e 0x80c2ec817d028e 0x149c33f83d907ae) (w 0xf5c1ec83ff0d0a 0x8640a385d90406 0x19fc200831d044e 0x5341ee8527086e)) (q (w 0x534200838b02fa 0x19fc293817d07ba 0x18633f85270be6 0x1820bec38b0c8d) (w 0x8140c540618cf6 0xa7c15f426f8342 0x60405d806a84e3 0x33c116429d830a)))) (q (q (q (w 0xa7e2f384d2845b 0x171215fc66b0861 0x76c01c43d78cca 0xbfc17e81450162) (w 0xd401983be87b3 0xffe103854e877f 0x193a200c5c50862 0x103c2c744078702)) (q (w 0x112e33184d08833 0x10642cb446387ea 0x11f61ea842e8833 0x109a23fc3a90b25) (w 0x104c2c744cd83d2 0xc2e185858c89a3 0xea269c13f0265 0x4b40eb445d88ba))) (q (q (w 0x137627c84dc89ab 0xd1a1ccc3990601 0x80c21844fd8c1a 0x14be27d84308a5b) (w 0x96a00bc01701dd 0x9c08440ef8032 0x42e013810a8213 0x41a06ec05501b9)) (q (w 0x940424107804e 0x96e01482b2810b 0x1aa02ac05501b5 0x15c1604015802a) (w 0x8e011802e80d7 0x9aa017c02904d9 0x6412c40db8052 0x15e02b82708033))))))) (q (q (q (q (q (q (w 0x19a0f3c1bb03cd 0x3c01640118022 0x860108268805b 0x36200ec01d00ed) (w 0x13c0b34067809a 0x6222800080ef 0xc206cc4590061 0x116c018416788ae)) (q (w 0xee230803a8063 0x4e212cc4770271 0x12bc14b413988f2 0x966275825884d3) (w 0x122a135c4c90975 0x126409c426d8932 0x9c627c84888273 0x9a214bc4f90979))) (q (q (w 0x13dc255426989f2 0xb0627884508567 0x362000c4f10001 0x138401d40d989c2) (w 0x111624684668077 0xc2228c48d08e9 0x940064031891a 0x106020800c804b)) (q (w 0x32013c0270019 0xf400640298052 0xfe01f800c807b 0x3222bc5210019) (w 0x148c00644598a2e 0x118628d800c88b7 0x122006c51d0019 0x1402440038006)))) (q (q (q (w 0x1e0038048800b 0x6e025801b0059 0x115a009c0130045 0x142422c40238a26) (w 0x12628a845a805b 0x32025c50d08c1 0xa3c127400d8a1e 0x8140d08236849f)) (q (w 0x60c0a0801688af 0x9c1b74459830a 0x14c009445b8052 0x6240b780168027) (w 0x38c0c040538306 0x1032230c16f081a 0x5bc206446786a2 0x10c19f447586a6))) (q (q (w 0x11e6107843288ef 0x153a1ffc43307fe 0xb5a244c207041e 0xb5a245c029004a) (w 0xe82246c48b0496 0xebc12c412b8256 0x167418f85a284b3 0x10fe04e843e875f)) (q (w 0x96224cc1b5083d 0x3ac0f1815f0242 0x56e0ad83fa82bf 0x15f212cc20f0319) (w 0x196a255c2dd05c2 0xd0a257c3cd0c1e 0xaf42c244bb898e 0x3e431f44bd8b72))))) (q (q (q (q (w 0x138603e81968993 0xc2415dc2bb0685 0x3dc07a84408613 0x13c603e82d489d7) (w 0x13de15e83c707e9 0xd0a018c03109bd 0xaea26fc2bd05d6 0xbb420f42bb861e)) (q (w 0x9b6136850689f3 0x1092284c5c7084d 0x9da1ecc42907b2 0xc013450f8056) (w 0x71427c4515800e 0x7f618b81fc838b 0x16a227cc2070ae5 0x15d228bc5ab078e))) (q (q (w 0xbb424c451b879a 0x15ec102855a8933 0x7f42e381fa8a3b 0x39607281308a43) (w 0x13c2291c3270591 0x16416444f185da 0xc2e188830a80b3 0x11ba188c2710921)) (q (w 0xc0201dc0670076 0x26417b40678196 0x196405683468197 0x32a056c2e1057a) (w 0x19c17e40cb861a 0x11be103843280cf 0x143c13a82510041 0x1f417680908923)))) (q (q (q (w 0x124601584908123 0xb1a250c4b30941 0x1284139425f84be 0x12ce22784ca8943) (w 0x8ea160c2c102cd 0xff22a7c1a701ae 0x13c1fd416182c2 0x98c2f4405180a2)) (q (w 0x1c01243d187a2 0x31c04243fd800a 0x179e0d781948bb3 0x17ec0ee815109a5) (w 0x52c06f81268bd3 0x76409e81de81bf 0x7fc1008038824f 0x52e3108274827b))) (q (q (w 0x143628684170a25 0x10ea259c4b30471 0x199c32d42138426 0x99c33045138c2a) (w 0x183e0b284568be7 0xf42310c31f0cb1 0xe9c324432f865e 0x18c6209804887a3)) (q (w 0xdba319c487031d 0x5641174635820e 0x6e160801a8c93 0x594160c2bd07f5) (w 0x85e10b84388cb7 0xb22084c1550211 0xcb42194663863e 0x19ae01782d88ccb)))))) (q (q (q (q (q (w 0x5a33cc3df0871 0x19ee0c18187037e 0x2a233ec34b06dd 0x105c01140a98166) (w 0x4ec098467f8096 0x2c605880a68d07 0x171a22fc50d08bd 0x143401c45c78a1a)) (q (w 0x173628685cc8073 0xa72300c50d0c01 0x1434246429d8a1a 0x116e286845a891b) (w 0x122a014c50d0051 0x1434013448b8a1a 0x1062868040804f 0xf2012c50d0049))) (q (q (w 0x143401f403d8a1a 0x14562868514807f 0x14820fdc50d03f5 0x14341ec45218a1a) (w 0x1426286850887b3 0x4f21fec50d07f9 0x58c22a413d8a1a 0x35418983448a1b)) (q (w 0xf9c10c8438868b 0x86e10d843a8d0f 0x9ec1ca4689867a 0x804214468b8756) (w 0x7cc30042018b8e 0xe2346c429084a 0x72a0f6c1eb03da 0xc4610284570622)))) (q (q (q (w 0x4260cc8109032d 0x107222bc3a90729 0x19a2347c38b0366 0x2940ee469181ae) (w 0x67408a81968d27 0x10ac0f08236822b 0xba0cbc3a707e6 0x16c14e43f38496)) (q (w 0x69c3124695830a 0x178c11746258056 0x14360ae850c8d2f 0x18a2017c249005d) (w 0x14bc20346298646 0x121c2fe452f878e 0xddc07c835f09b2 0xb74291435f8342))) (q (q (w 0x179e0b585e68a47 0x44c28783570c81 0x131423884a509d2 0x59415e83470986) (w 0xe0c01581a701ae 0xd5e32b84348227 0x10aa1c1c0fd0329 0x38400b469983de)) (q (w 0x18ce31984d88d37 0x42227bc38509ed 0x5ac14e86950012 0x1f40d681988d2b) (w 0xc9c326469d82d6 0x8d611a83468c9b 0x182a28ac0050a29 0x1422d460b8a4e))))) (q (q (q (q (w 0x116e2938003000e 0x1a0a2ecc05f0bb1 0xab4017468381c2 0x3960a780e4805f) (w 0x10c233ec3df0cf9 0xde42f9469f87aa 0xaee17282ba8be7 0x13aa01dc04d0075)) (q (w 0xba4248401f803e 0xfa402383ea8923 0xfae293851487d3 0xc02444eb82ae) (w 0x1262938005000e 0x18521f6c15907d9 0x99c12b82bd0942 0x10e2250c2dd06e6))) (q (q (w 0xf8421b451587c6 0x89c28a46a18676 0x3fe07f81948d47 0xd741bb83730a91) (w 0x149c00183fc86ef 0xdd41b9858687fb 0x17e02f80a686eb 0xa4a053c0330635)) (q (w 0xa3c06d42938532 0x161e05081dc851f 0x10f202fc0c700bd 0x92414840c787ce) (w 0xdf41b04291855a 0xc9c30a443d81f2 0x1a9626b826b05c2 0x1092290c5270a41)))) (q (q (q (w 0x1422100c5270402 0x149c18a8317027a 0xd4c0a881308d4f 0x4c2354c39d0742) (w 0x1aae1d1839d02a6 0xd5e1e683570c2d 0x178c0d7805b08b1 0x166230bc1770012)) (q (w 0xae413a46ad882e 0x2cc02f42b984ca 0x173414382fc80bf 0xe7a143c5270072) (w 0x14a357c5270b8e 0x6220dcc0690372 0x7b20a2c1450286 0xde415f41ed8a4e))) (q (q (w 0xc7421d42bf879a 0x109c0a181868d63 0x1852359c527027a 0xa41b646b5863e) (w 0xfac0018007000a 0x32405446b78a4e 0x117a054c1dd03ae 0x149c2e3445f8a4e)) (q (w 0xe629380388b8f 0x173212dc52704b5 0x149c30045cd8a4e 0x1e29380068c03) (w 0x12001c5270005 0x149c0fd40058a4e 0xf6629383d883f7 0x4f2284c5270a11)))))))) (q (q (q (q (q (q (q (w 0x149c346413d8a4e 0x7cc0f880388a4f 0x1a361f3843883e7 0x10a421283bb0279) (w 0x153e0b2854e8777 0x11261ea84490c7d 0x18b226ac1f109a9 0x7d401c46b9871a)) (q (w 0x39c09841f583ee 0x652098c3a1073a 0x5a35dc105044e 0xa7614e80150066) (w 0x1af60b581ab01fd 0x3235fc0bd0029 0x360038003000a 0xd1a360c4170b35))) (q (q (w 0x12740b346c3898e 0x20c10a819c82cf 0x26604c843e842b 0x6e06a80d70035) (w 0x3560ff83bd084d 0x161a207c40f0b5d 0x104c011443f83da 0x103e20785be893b)) (q (w 0x104e20984150b1d 0x105620986ad0b5d 0x19b2207c413081d 0xc9c2ce441387aa) (w 0x161e0df8180864f 0x16742d386450b01 0x6a40c045af8b52 0x18642c441f583ea)))) (q (q (q (w 0xe7a2dfc5a10b6e 0xd7a1cfc15902a2 0x16542c88541078e 0x164c2a8856f0b1e) (w 0x1a7c32b84c88c33 0x150c2d385a90aa6 0x1ab60b285728c8b 0x106420b84110b59)) (q (w 0x18be0b5862e8833 0x172a362c4250829 0xe2431a46c781f2 0x1b260de81828c6b) (w 0x122a365c1b3083d 0x1b3619880070006 0x8aa0c2c16b0309 0xfbc22d422b808e))) (q (q (w 0xb4c17685d88d9f 0x195c34f46d185b2 0x56409586a88da7 0x18c631880228257) (w 0x3ba354c1ed030d 0x6436240ef8542 0x124002849c8033 0x7d2024c0070006)) (q (w 0x2fc0c341f582d6 0x1a7c2c842a1817a 0x6040d68014893b 0x12742cd41ad830e) (w 0x99c15f449d8b26 0x16542c5859b0b22 0x5c400a42bf8afa 0x1a7e0c0818902e3))))) (q (q (q (q (w 0x1aa2247c48f0a9d 0xf542dc46a982da 0xf1c2d946c58b6a 0x15ca362c6c5079a) (w 0xf7421c46d5840a 0x13e627c85648daf 0x72a107c20f0aa1 0x8342a6426d84da)) (q (w 0x11e42aa46d98aba 0x11e42b446db8ace 0x1b7636d83cd0ab2 0x17162b285c50aa5) (w 0x1b7e1ce81530745 0x92370c2050add 0x1ab42a146e380b6 0x1b8637085508d5b))) (q (q (w 0x4de1fd813707e9 0x6ae0b581ab0301 0x15d21fdc51b0af1 0x15aa28dc567040e) (w 0xff40cd451d8a3a 0xfec217419b87d6 0x3e413743fb88de 0x6040e0801484df)) (q (w 0xb942c54187830e 0x1582217c4ab0afe 0x1162255c565082e 0x6bc0c2840d01c6) (w 0x4140ca40e382d6 0x6160238476820b 0x19120cac6c10b61 0x834322447789f2)))) (q (q (q (w 0x15522b3c5530ae6 0x1b3a2aac575041a 0x15fe01f8041007a 0xd3c0bcc1790819) (w 0x1b3e0bd840c8c8b 0x155e2ab820d0aed 0x16ba2bbc6a50c45 0x16742c085b10d4a)) (q (w 0x75e0f681d68b5f 0x14ca352c6d50ac9 0x14d231bc5510c6e 0xba62c0858f05d2) (w 0x1a36ac2b507dd 0x2c2372c331066a 0xc04033840d039e 0x91412384150856))) (q (q (w 0x4a2005c0190016 0x3442e1401983e2 0x2c620b85aa80cf 0x3bc00541298b2a) (w 0x5b409d81d68017 0x3e42a840ef8d52 0xaf42be41cf8a82 0x916244851c83af)) (q (w 0x16c20d6c13d0359 0x544099424788ee 0x29a180c5fb03ba 0x11ec03b40a7806e) (w 0xff4335407788ba 0xbc16c4477800e 0x2fc14c831a88f7 0x2942e981d90606)))))) (q (q (q (q (q (w 0x170e0bd86928913 0x17ee10f821d0009 0xc0a0f8c1f10b99 0xf6a145c1d30516) (w 0x75c1fa43db866e 0x16e425e83f48cd7 0x1aa6036808a8d27 0x93a34dc13b0d35)) (q (w 0xa9c1ae424f86a2 0x1b9e0bd8488854f 0x77c19a812f0005 0x2940bd8489051a) (w 0x5b421f80388913 0x5d60ba8382887f 0x46a1c1c52b0d9d 0x76208dc1b701da))) (q (q (w 0x2dc0c146e982a2 0x1a9c10040b7816a 0x1a7e076869e8d4f 0x6dc0fc85cd062e) (w 0x2841cc843e8dd7 0x42c0aa823c8733 0x46c0fa818102de 0xc542e680ed02d2)) (q (w 0x170a085c1b703f2 0x117c214411b825a 0x10da096c5c7062e 0xe6c2e141698666) (w 0x9bc2a941b7814a 0xc0a0fac5430ae6 0xccc06680c908f6 0xf6c21d83dd08ee)))) (q (q (q (w 0x188c2be423d82d2 0x16721cdc5910b16 0x8a1edc5a70c2a 0xea21fc005000e) (w 0x175c21e403b8182 0x5ac08a40c184de 0x8aa03dc19b00f6 0x35c29c4115808a)) (q (w 0x156413785488337 0x138a115c5b50af2 0x17c181445f89b6 0xf542cd405f85fa) (w 0xbc02f43d58b26 0x83c2b0405f85a6 0x11de32b847c841f 0x103408483510dc5))) (q (q (w 0x6bc23a816b01c6 0x17e02f82d488f7 0x178a21fc003087d 0x136e11484eb07fa) (w 0xf5a0a5c14b06b9 0x16ea2a4c55103ae 0xfb22acc6c5078a 0x45621d8437022a)) (q (w 0x1b42311c2a30781 0xbe17f82fd005e 0x35606a85cd0775 0x154c07c81a10bfd) (w 0x15ba2ffc5b1064e 0x1b8e2b98657882e 0xe32297c3a90a5d 0x5c40c046ed81aa))))) (q (q (q (q (w 0x1ae40b8c143028a 0x7f40fc861d0b9a 0x1bbe06a81fb0376 0x1652376c6ed0829) (w 0x1bc620a80d5082e 0xc5c2e680ed0359 0x1a9c1ec852b062a 0x6b60b58415081a)) (q (w 0x1bc606a86f10b55 0x105c1cd46f3882a 0x1bb21cdc5010caa 0x4f434f41ad835a) (w 0xc5418b85cd05da 0x6fc20a802f00be 0xe6c200405f8832 0x15dc2af439b879a))) (q (q (w 0x1b041e6839b0ac6 0xc9c338859c8803 0x10bc20085810b62 0x5122afc6f10a42) (w 0x42c2e68627011e 0x6fc0fd861d0dd6 0x42e20085ae811f 0x16440a2c4170b4d)) (q (w 0x157c047810a8803 0x1bb402f84010217 0x10641b881ad0de6 0x204084405f882a) (w 0x4f40a18426835b 0x1a520a1c3150b9a 0x1ae43778115035e 0xfb415782fd0286)))) (q (q (q (w 0x35435384370876 0x157e20a841900be 0x157c04781ab0229 0xbf418a8143027a) (w 0x35435383ed055e 0x105420c843b086e 0x105c2a9405f80be 0x17405780148357)) (q (w 0x157e0d1863c815f 0xe8a2b1c1af0839 0x6a2bbc6df0d06 0x10522d7c67702c6) (w 0x6bc08a463d81aa 0x107431e86a70376 0x166a08ac41500be 0x17fc2a146198c32))) (q (q (w 0x91a2ffc4170ae6 0x1bbc30c853f082e 0x18f408a805f0c8e 0x105c2d84115882a) (w 0x17c2b18114848f 0x456176842080bf 0x152230cc4170b39 0x105c29a45498752)) (q (w 0x1a7e20b85728d07 0x452360c4170ac9 0xdd41cd46df8382 0x1a9c02f439b8b02) (w 0x6a4317405f882a 0x9160e482448353 0x1562170c2e10d69 0xb7c30a455986b6))))))) (q (q (q (q (q (q (w 0x3be01b80ee8c5f 0x17a226dc15909b5 0xcc0dc45e982da 0x1ace01b86b28373) (w 0xc0200dc00f0035 0x13c03b430182da 0x1de0bb81ac809f 0x1ea0bbc2e50a25)) (q (w 0xe6401c407b837a 0x3e00785ae835b 0xe941cf829b0521 0x182c1b7845b02a2) (w 0x19e43088437067a 0x5a61ef81690696 0x1b1a0dec3f10ab1 0x7dc0dc429186f6))) (q (q (w 0x6e026801a8373 0x1da026c3350d99 0xbac08940778012 0x1ee35e807a8227) (w 0x7de0d982ef083d 0x172214dc3c50b25 0xe661b983c50752 0xb21cfc0050095)) (q (w 0xb60018007000a 0xd1c1d3800f0c81 0xc14187842504ea 0x128415e81770a52) (w 0x12e425384e904ce 0x3e31784b70986 0xe7e0018007073d 0x8a22dc2190a29)))) (q (q (q (w 0x1c002802d0942 0x15c20240078006 0x112c32e40238812 0xe62016c373080e) (w 0x162c2be81d704ce 0x165435385930b1e 0x15e268859901aa 0x157a1ccc0f10bcd)) (q (w 0x16aa202c651090a 0xb7420b8581001e 0x15b42508572801f 0x10741b8800f0af2) (w 0x10142a9400f837e 0x1a7c16e84170a6a 0x3e30c800f0d72 0x2c403d8227000d))) (q (q (w 0x52003c56303ee 0x38c214852b0176 0x1ae434a8143081a 0x1ee353816b035e) (w 0xcdc19c800f000e 0x89c35e4007863a 0x3c003800d00f6 0xc7419b8339082a)) (q (w 0x1622003c63d00be 0x2c408583790736 0x15c31e8007082a 0x15c00385fe801b) (w 0x12dc291400d801a 0x81c309806d0a02 0x3e2bc85bd0bf2 0xfec2c483790b7d))))) (q (q (q (q (w 0x12e425b85d50a02 0x1b418e82dd0592 0x3c2f385f901e2 0x1c02f8185045a) (w 0xd5c2ce400f8c7a 0x167c2f3820701e2 0x3400785a10ae2 0x18f40038185045a)) (q (w 0x1e02f831d00ae 0x12aa006c3a90059 0x1bba003c401000e 0x1c007c415011e) (w 0x7c421340078832 0xde4231402d884a 0x15e1e282bd0be6 0xd1a03dc1730c95))) (q (q (w 0x1902033c44300ce 0x10ea047c1630762 0x8ea05dc339044a 0x4ca085c20902ba) (w 0x18ac215415d824e 0x8dc11d81e10682 0xde416041f1860a 0xe4050830083ef)) (q (w 0xedc0d640a183da 0x176a0d6c5cd0d32 0x7b2104c3c10c46 0x9434b42258512) (w 0x1354013803f007a 0x5b40f781ad0236 0x5c0a085c28237 0x1a9c20a40178d36)))) (q (q (q (w 0x1fe03f85f88283 0x2940db82250605 0x6de3628434835b 0x16c42a1837b0acd) (w 0x105c112c5a70b56 0x164c2978540844f 0x15bc2c785950b36 0x4fc2e18186845b)) (q (w 0x10a41df85cd0286 0x10540b681ef084e 0x50631e8141000e 0xb5a0a1c6190b15) (w 0x1f4279833107e6 0x66211bc2ed09e2 0xb2012c025004e 0x17ec084412d825a))) (q (q (w 0x1f40da84e10662 0x12203ec17309e2 0xe82024c21d043e 0x7b40f582890412) (w 0xc324812f0b86 0x6b414683350092 0x46c3188489014a 0x5b423a840d08ce)) (q (w 0x176418140038282 0x12616982d50492 0x15540db847d0aad 0x183423e4109836e) (w 0xe54349411b868e 0x13fc28184dd09d2 0x642097c6c50212 0xa04256845101be)))))) (q (q (q (q (q (w 0xfdc1fa8163054a 0xe5c0d5820d0162 0x120426e84e90d26 0x4bc28084ff0a06) (w 0xa5418e83a70212 0x173405082870d32 0x1a4076824100da 0x10342c3848b091a)) (q (w 0x5b40f784610d92 0x8dc12386c50d3e 0xbc40e3811506e2 0x1a600181c90282) (w 0x16d42a283a9080d 0x1f603e82268143 0x152c2dd81bd0019 0x16dc2bd85bd0ab6))) (q (q (w 0x504034807c801b 0x13a433540698006 0x1544106849d0a06 0xf541d48373046e) (w 0x163c2ca859b0b26 0x50403485910ade 0xa7c32140698006 0x190a03ec5a70b52)) (q (w 0x105c03e40df8da6 0x92c24581750406 0x3b636282d304ba 0x3fe0b9821d01fd) (w 0xcc419a80050099 0x1360768246800b 0x16442cd80df0b25 0x122c0ba8203009a)))) (q (q (q (w 0x14169825d0496 0x6cc210837101fe 0x160a084f30006 0x151a026c38d0835) (w 0x16e42c285390226 0x16002804c81db 0xc0c17f80450525 0xb5402485d9010a)) (q (w 0xdc41ae84008093 0x140432a85ef009b 0x4be0ca86c50212 0xddc2ba80a10b65) (w 0x1404281865509d2 0x89400686c50212 0x21416b825d025e 0x14024831d066a))) (q (q (w 0x16001814100d2 0xbf415b831500d5 0x77417d83d8801b 0x9340f9804101ce) (w 0x20c1fe800d050a 0x3fc279817305b2 0x3f4020400d8366 0xb3c1f9824b00f6)) (q (w 0xb341f5807a8093 0x1240068331066a 0x3627981b301fe 0xb6404280cd01dd) (w 0xde403e404985da 0x16ac2a98581041a 0x1a636285a70ae6 0x1ae0cd84bd0691))))) (q (q (q (q (w 0x37a03dc1ab0aa1 0xd742ee806b041a 0x1a432b868506ea 0x122034c07b0d8a) (w 0x1734034801504ba 0xe0c0178305062e 0x560a082ed05b6 0x160406b82bd0235)) (q (w 0x15cc2d585a90a6a 0x66c25e8346805f 0x75c06b811a8093 0x12420b85950a66) (w 0xb62024c02f0cae 0x139c12e84690d52 0x69c15e865b0296 0x14d42c0802b01ae))) (q (q (w 0x14fc2b985ab0a86 0x38c05781d880d3 0x5cc116820303de 0x100420b806880d7) (w 0xd52034c1410d8a 0x6742fd821d0dca 0xbc076844901e2 0x1a7c18e8331059a)) (q (w 0x3429f806b00d2 0xb6c1f4817309e6 0x140ca840105da 0x3600181410706) (w 0x42428284c70091 0xbb416d8015063a 0x65400681410802 0xe0018383000a)))) (q (q (q (w 0x16181829305fd 0x17e2001c0030829 0xb342f8800d8c16 0x17c19a83310d96) (w 0x108200ac1410006 0x5600a81af071a 0x54166800d0bc5 0xc02f83350662)) (q (w 0xc41d9400d8282 0xaec1a283d7026e 0x154c2c082e5057a 0x131c20b80510a22) (w 0xffc281850509d2 0xe3c1b883cd0d82 0x1e402540158162 0x2c12e82d7049e))) (q (q (w 0xf341eb83a70c36 0x16542a881d70ac2 0xdc400a820f0b1e 0xaec047801a8017) (w 0x13a4263834704ee 0xb9412b82bd094a 0x160c28085030a0a 0x16442d386db0b6a)) (q (w 0x65437183710016 0x2e211810d08ea 0xb9415e823503ed 0x1b0412c84170b02) (w 0x131c28184e90902 0x1b1408485010a0a 0x158200ac69f0162 0x163c2ca85930a92))))))))) (q (q (q (q (q (q (q (q (w 0x97416b806d002a 0x14042008655009a 0x654084807b0d8a 0x71c08a83710016) (w 0x3418e814105da 0x13f2005c00300be 0x16042e280d7057a 0x1a0c17384170ae6)) (q (w 0x1b0a00ac0b1079a 0x35c28282e5057a 0x1b6c2da85830a6e 0x13f200ac0150aea) (w 0x158406b847905d6 0x14cc2a881d70afa 0x65400a856f0b2a 0x2c02f800d063a))) (q (q (w 0x68c2a8400b8006 0x105200ac56f0a66 0x71c08a400b8016 0xffc36c84348037) (w 0xe3436f402f8dba 0x1532018c00b0282 0x157429e856506be 0x163c0e783568093)) (q (w 0x105c0fa404b841e 0x1261e680490096 0x14da025c22b0ad1 0x15d428d85450a9e) (w 0x1204227804b0092 0xc7401785010a0e 0x34018800300be 0x123c137402f8016)))) (q (q (q (w 0x16f42ad854b0a76 0x15ac28e85b70af6 0x340058031005e 0xbac29940038006) (w 0xb9c298400b85ca 0xc0a006c00b0afa 0xc5c300402f8da2 0xb620a802d0a4e)) (q (w 0x772018c6910865 0x18f400140498dd2 0x147c29484548007 0x3c001404b8a22) (w 0x96c157802e8007 0x10ec05d822107da 0x10541998437025a 0x504001833300be))) (q (q (w 0x5040018333047a 0x3e05a823e8007 0x193a017c17b0c3d 0x105c21f404d86f6) (w 0xdac275836680a3 0x1a62e381d480bf 0x1ae1a7834d0cfd 0x1ac2fb83150ba5)) (q (w 0x1e600184530696 0x1aa03dc3ef0c69 0x1aa03ec0030ba6 0xd2c03e83150bee) (w 0xd9c0ab83ee80fb 0x1e420a408386d6 0x174c09385cc80f3 0xd3c02080a50dce))))) (q (q (q (q (w 0x1e4229840b069a 0x92401440798006 0xbf417f80a300be 0x9c014836a80bf) (w 0x1a41248082804f 0x17c0e983170606 0x1922013c027081a 0x148403486af007a)) (q (w 0x5541b7405f83a2 0x15fc124807b02b2 0xbfc181831700be 0x9c20684f303a6) (w 0x5641f740278d9e 0xc322802680bf 0x1054001807d00f2 0x10341458040804f))) (q (q (w 0x5e403c80270d9e 0xdb40c9818080d3 0xe241b1861680f7 0x1334117807b00fb) (w 0x7cc2e184d30276 0x11c02280790b9a 0x174c14c834b0816 0x29418182ad055e)) (q (w 0xc1a7834d0082 0x170a022c02700d2 0x29c18d8133017e 0x174c1818299008a) (w 0xd3c1a58041014a 0x9c0238069069a 0x162a013c02d0006 0x5740ef40458c6e)))) (q (q (q (w 0x1e634d81dc80d3 0x10c01e817b00d1 0x54c017803e807b 0x53c01740438daa) (w 0x10c35b836d007e 0x182c02f836c805f 0x64c20e402f805e 0xdb40528069045e)) (q (w 0xbc02382b50082 0xd3c1a6840b004e 0xfe00184530696 0x124031817f0841) (w 0xcfc05282d10596 0xd9415880290d6e 0xd342058027007e 0xa60018453069e))) (q (q (w 0x105201fc22f00d1 0x102c01f804903de 0x1ac052834b069e 0x1aa01fc00308a6) (w 0xfc229800300fa 0x70c08340298052 0x61415882b506da 0x114c1a78027067e)) (q (w 0x106a01fc0290006 0xfc198802f0596 0xd2c1a7834d004e 0x79a017c00308a6) (w 0xbc1c4806b002e 0xa40018453069e 0x940528068802f 0x5c10881b1020a)))))) (q (q (q (q (q (w 0xd3c1a6840b0052 0xb400184530696 0x28c067803c802f 0xd341a7834b002e) (w 0x5e001802708a6 0x31a012c00307ca 0x1441cf40278446 0x5c01380250053)) (q (w 0x2dc06e40258006 0xa4111868c804f 0x5c0128003066e 0x116200bc0170176) (w 0xce410d4025853a 0x1cc319843c805b 0xbe13380f9034a 0x107201ec38d0bc9))) (q (q (w 0x137c29a403f8712 0xd3406d40418b02 0xf9c080836906da 0x11e22f83f48087) (w 0xc0c15682490009 0x173417c8018800b 0x1260eb85948033 0x1052021c3890085)) (q (w 0x183c18281e10852 0x13bc263844f0cb2 0x10c2a0867709da 0x15442be858b057a) (w 0x5ac35d40518ade 0xea4028405f835e 0x164c2b0805f0b1e 0xc19b8333063a)))) (q (q (q (w 0x1102028c419002e 0x82c03a80f304c6 0x6340c5825f058e 0x13bc24084b7089e) (w 0xc42031c1a109ce 0xe9c1c9842703c2 0x81403186410cb6 0x16042a186ad0aa6)) (q (w 0x105c28885290a3e 0x1b0430c869f082a 0xc7402f81470086 0xccc19b801700a2) (w 0xccc21784190006 0x17c20b85a880bf 0x14fa028c12900a2 0x191c2a040438086))) (q (q (w 0xc021805080bf 0x10e19983370832 0x1b5c1c3814d0045 0x10c1ee84190006) (w 0x10e3438023866e 0x8640f480190851 0xccc0218007081e 0x1a1c00140078046)) (q (w 0xe92003c023000e 0x5540a8867d051e 0xd2c1f183370666 0x106400186790006) (w 0xcdc19c8029000e 0xc1f38437000f 0x1a942a940198832 0x10e1e5815a8047))))) (q (q (q (q (w 0x48c327845f0bbd 0x17aa028c3a90796 0x1606680c9000a 0x18e2a1848f0ba1) (w 0x1c1f280190051 0x115a00cc4190006 0x1242be837f008e 0x11e2c985950b1e)) (q (w 0x150c1ca845f0cb5 0x105c2d585a90b02 0x1a631683710712 0x167429a80630aa5) (w 0xe240cf84170b56 0x1a4177841b083e 0x109c1d380470d3e 0xc0c2e6827903fe))) (q (q (w 0xf7c1e1867507b2 0xb41018003086e 0x10ec00c80c90452 0x6400280070832) (w 0x1c21b843b07be 0x1620a84190006 0x191a003c2a1030d 0xa8c18c40198712)) (q (w 0x16941838598805b 0xc1c2d140638616 0x99422040698b1e 0xb8c331406b84c2) (w 0x9140c5407380e6 0x1ee177860880eb 0x1ee03d81c10c71 0x1e203ec6830a65)))) (q (q (q (w 0x109c30082a10166 0x1e60b6852703de 0x20e19186690c51 0x35c20b85530b62) (w 0x21420b85a2810b 0x166c041858c810b 0x1f406b80850aa2 0xe1c36f85e50dc6)) (q (w 0x105430482db01aa 0xeec031407b80f6 0x1052031c305000a 0x9203ec3050776) (w 0x19c2012c45900b6 0x12ec282405b865a 0x138406280268107 0x9e0e0816b0122))) (q (q (w 0x18e403e81af00f5 0x1f6101839880f7 0x179c2fa81030049 0xa0a012c16b0376) (w 0xaa4010849b0566 0x9d417a825304a2 0x129414b85ed0a1e 0x137c26184c1097e)) (q (w 0x150c15e83230056 0x105c2c085b10a6a 0xfc429f835b058a 0xc1c32f800d0032) (w 0x2161d681608043 0x23404481a50039 0x34c04b8065012a 0x127c22280850886))))))) (q (q (q (q (q (q (w 0x129427484910936 0x131413d827d08d2 0x137c17a82f70986 0x7601582bd060e) (w 0x1ac40d284db0aa5 0x11a421b808d0c22 0x34c03283490986 0x150c0158307001a)) (q (w 0x197c29a85810032 0x94c0b34065863a 0x13a42878491010a 0x22626184c5094a) (w 0xeb409083cb072d 0x126c24f8443088e 0x236287849104a6 0x9ec12983ab04d1))) (q (q (w 0x139c04280430096 0x84c2b2808d094a 0x2241a480d70ae6 0xc74192832100ca) (w 0xb1414b84dd003a 0x341f8853f06b6 0x147c2948511060e 0x642a1865f0a6a)) (q (w 0xaf401081690b52 0x34c025401d8b02 0x10c12983250642 0x143c0208349010a) (w 0x7425184c109ca 0xc1c00683f10a7e 0x642a1865f0a6a 0xaf401081690b52)))) (q (q (q (w 0xefc016400d8b02 0x13200ec61d0bc2 0x11fc2c7402d878a 0x1a7408b80128083) (w 0xd22009c6df004e 0xa2013c0d705d6 0x13622d86a10d12 0x1c05e80e10cf5)) (q (w 0x5b4054813f0072 0x7bc21384290546 0xcc05e867a800f 0x17a402e86b28067) (w 0x2401985090072 0x109c21482a302da 0x5c003403383de 0xa6c2ca40078066))) (q (q (w 0xce1968412802f 0xe619e833b0051 0x168a02ec0e50749 0x19f2032c5b10646) (w 0x1761a583df00ba 0x9a02ac0b700a9 0x199c30a4027857a 0x16342c5842f0c42)) (q (w 0xcf401440858afa 0x226308843b0d1a 0x16742d581770b4d 0x1b603685e2811b) (w 0x16342ca831f0109 0x1a141c582c5082e 0x2342c040858712 0xb1404283af0b1e))))) (q (q (q (q (w 0x21618283890716 0x1602046c6a70402 0x5142d885ab095e 0xf3c15383f4811f) (w 0x9b4218409186e6 0xf7c0f0859b040e 0x5bc0c3811d0786 0x15dc1d1839d0012)) (q (w 0xd2c01b80350d56 0x17842b780070ac2 0x2620a81db076e 0x181201ac26b05c1) (w 0x81c15f83570102 0x16342c8859b0646 0xa2040c5950006 0x4c41f084db00fe))) (q (q (w 0x20421282990d46 0x11ec2c7867f0d1e 0x2401b835106a6 0x17842b780070ac2) (w 0x5ac2068415076e 0x76c0958438806f 0xf0c2cd84370072 0x14042c5865d0c52)) (q (w 0x120c24082670baa 0x1644137837d0182 0x15f400480030b1a 0x17842b780070ac2) (w 0xdc2a88415076e 0x35c259802680ff 0x50c1768533002a 0x165418281e1010a)))) (q (q (q (w 0x10943238427083e 0x1b842b7857d02fa 0x15040df80070ac2 0xc2f0803700fe) (w 0x2620a83b70012 0x15f200dc3890035 0x153c24984e90c82 0x1504299838102ca)) (q (w 0x6fc0e086e10ade 0xa840c4816b0376 0x143201bc595017a 0x1904048825500e2) (w 0x19542748359031a 0x130c26284cf0902 0x197c2998015004e 0x2342a886e10b16))) (q (q (w 0x60c2c8864702d6 0x149428c81bf007e 0x2ac1d383050a16 0x14242be837f017a) (w 0x163c10080070ac2 0x109c1da856f0b2a 0x189200ac009027a 0x704273853308e2)) (q (w 0x542a080530cee 0x12405e83a70ade 0x14241dc857d06fe 0xed42ca858f0402) (w 0x56004813d084e 0x14c11f81190c8d 0xee407480150376 0x142405c80bd084e)))))) (q (q (q (q (q (w 0xdc0048201027a 0x109c28483a7076a 0x1c09e82010ac2 0x1ca004c0090b1e) (w 0x14cc2c58045090a 0x73c2a881a50aa2 0x260048414802b 0x9c06b82f3068d)) (q (w 0x13b417684c70a66 0x11c02b83f50b16 0x164c024801d0ade 0xdcc02080170b1a) (w 0xb6c2be858f0b2a 0x6fc2c88003083e 0xde0be84150012 0x5629980150a81))) (q (q (w 0xbd417b815f04fd 0x18c2b0856f01ea 0x163c03c821706c2 0x12e41e182970baa) (w 0xc7c170866d096a 0x142c2928519082a 0xdf413380330b36 0xdc2a085910afa)) (q (w 0xc2c682db0b16 0x135a019c0090b26 0xcc2a8843d006a 0x16342c8858b04ce) (w 0x15f401b85410006 0x1a0401c843a8067 0x8142fe85610b36 0x4d410180c3009e)))) (q (q (q (w 0x43c2e7818f0292 0x11cc24382b90222 0x146426b84d9089a 0xac1be82db07e2) (w 0x6942c881cf0afa 0xcc17685330aa2 0x105201ac0370a82 0xd4264859b00c2)) (q (w 0xdf400485930aa2 0xdc2a085910afa 0x11f42c940358066 0x8fa01cc0090b36) (w 0x1afc21680550806 0x5ac0d481f9042a 0x105425481b100ee 0x35c036808a807f))) (q (q (w 0x11a401f856f034e 0x18fc07880390a02 0xdf416d80090b26 0xbb4299802b0b22) (w 0xc8c01b85410afa 0xd420a80610b36 0x11dc01980030b1a 0x1054030859b0646)) (q (w 0x164400485930066 0x1d2015c0030b1a 0x73c2b084c90bae 0x1c0dd859b0aa2) (w 0xdc420a8061035e 0x164c20f841b033e 0xdc2a085910012 0x189c00a40338056))))) (q (q (q (q (w 0xcc01580030b1a 0xac30380370b22 0x19b4133857c802b 0x162c18f860705b6) (w 0x2400b80030b1a 0x542ca859106f6 0xb200bc0370a82 0xae2ca85930082)) (q (w 0x113c2e5807d0a9d 0xac27384ef0caa 0x164c00b84990a66 0x15042ca837b0012) (w 0x542b78591006e 0xac2c840178b2e 0xa4432a84e70ade 0x242c980170aa2))) (q (q (w 0x165401b85410b22 0x5401e8597002a 0x105200ac597006e 0x2400bc005003a) (w 0x14b4012401d8b2e 0xf5c27185510bda 0x15f40eb853f09ee 0x197c0e185610a82)) (q (w 0x5420a8041000e 0xfc400e859b078e 0x962cb80090b26 0xae32684fb09ed) (w 0x1040e185410afa 0xfc400e859b002a 0x162c2cb80090b26 0x1c20a401d804a)))) (q (q (q (w 0xf1c33980258ac2 0x15bc2cb80090b26 0xe1432d402d803a 0x75c1bf83f48067) (w 0xf1c2c780410afa 0x13a42cb80090b26 0x14ca016c02d0a06 0x22432f82030a9e)) (q (w 0xc7c1868066806b 0xd42c5842f0c42 0x142c2928519057a 0xd62be80050b1a) (w 0x115c2ef827d0242 0x1374263844f0d16 0x101c27284ed09de 0x166c02080050b1a))) (q (q (w 0x1c2b08051005a 0x15bc1c48541082a 0xdc400a858f003a 0xde2cb80090b26) (w 0x78c09080eb0271 0x197c2178309006a 0x13bc29984c7089e 0xc74320811309da)) (q (w 0xdc1e183c9086e 0x1c0b2856100a2 0x10542c780410a82 0x164c1b883890afa) (w 0x15bc00a85970012 0x166c002858d003a 0x18b42cb4009805a 0x153c02f40358012)))))))) (q (q (q (q (q (q (w 0x14cc2b1856f0dc2 0x191c0198540806f 0xd1c18e84370786 0x124c24a84e9098e) (w 0x35c15e800b006e 0xd42be856f0a66 0xb42cd801d0b2e 0x262cb80250012)) (q (w 0x18b403d806105dd 0x242ca8609070e 0x2620a8597002a 0x2e1d68121072d) (w 0x16c2004c5c10011 0x14042ce862900c2 0x7d429a8481005e 0x180c31385430ae6))) (q (q (w 0x159406a85a302fa 0x18242d38553000e 0x105420885ad0c0e 0x5600484170b02) (w 0x119412180110585 0xaac07b845d003e 0x32c1b0809b013a 0xa5c2ea82f705ea)) (q (w 0x99c25a84b90962 0xdc42d383db0cde 0x21c0e0862d0c72 0x14440a182ef075e) (w 0x15942d185290a3e 0xb9406a8069000e 0x5f42a180150b02 0x105c20885ad082a)))) (q (q (q (w 0x13e401840118012 0x3c029401d8ae6 0x7e430083bd0806 0x17940dd81f9084e) (w 0x16c40328535003a 0x5f4008806105da 0x1c2c082e5002a 0x10442d680d500d2)) (q (w 0x16ac0048417082a 0xea007c009082e 0xb240218347015a 0x141425b84e9098e) (w 0xb7c32685010a06 0x5a008c2bd070a 0x5600783f1009a 0x1a8435184f50051))) (q (q (w 0xf3c129850c803b 0x794035835d04e6 0x42c038806f01f6 0x18ec0c5823b0472) (w 0x12042528655089e 0x35c01384c30996 0x14a428f8511057a 0x105c20a80070aca)) (q (w 0x68c00783790012 0x742a98023003f 0x5a410085a7060a 0x197c1748535000e) (w 0x105c00a8573082a 0x342d1401d8012 0xc1c00f400d800a 0x168c00386a50012))))) (q (q (q (q (w 0x197c1748535000a 0x5400685a70ae6 0x2420b800f082a 0x72c0928098803f) (w 0x109c10181e1039a 0x3c413083a70bce 0x1984345800b07ea 0x9c426e84e90b96)) (q (w 0x130c26084c50caa 0x154c03482bd004e 0x169c1e28379003e 0x15cc00e85a9001a) (w 0x168c32f8535002a 0x147c288800f000a 0x105400385650a52 0x23a005c009082e))) (q (q (w 0x36001806500d2 0x125c19183070105 0x76041846e802b 0x14d200fc6a70a2d) (w 0xcc01385430036 0x140c28284e9098e 0x3427c801f0862 0xb9400a85a307e2)) (q (w 0x16c42b9800f057a 0x105400385650016 0xfe2011c009082e 0x9c427481cd07a2) (w 0x10c404984ff0a06 0xcac00f82ff0a1a 0x14441f8831d0652 0x13e42b285290a3e)))) (q (q (q (w 0x2420b8573000e 0xca00fc415001e 0x1ab432081a1032e 0x6c1b885530a86) (w 0x35c29a86df0026 0x13a4263844f068e 0x11bc28185050a0e 0xc141878313003e)) (q (w 0x3400a85a30046 0x15941f882bd05ca 0x15cc20a800709f2 0x2420b800b0b62) (w 0x5c42e64013801e 0x168c0fd81fd0852 0x7e40e2800d0042 0x105c00580130376))) (q (q (w 0x105400783f10012 0x16a401585428017 0x7ec29081c3074e 0x14242d440038006) (w 0xbbc04381b90022 0x50c16f832f0a3e 0x10540fc8231001e 0x180c00484170a86)) (q (w 0xcb402d85a70386 0x105400780030b46 0x2c0a182df082e 0x1a431040038012) (w 0xbc43328505098e 0x13e4007800b0286 0x105c20a80070006 0x47c06c400d8012)))))) (q (q (q (w 0x27c235846d0002 0x60e681cb00b2 0x8cc02583d303e1 0x344286800103c6) (w 0x131c227825f068e 0xc4c25b827109d2 0x140c2828507061e 0x184c00e850109fe)) (q (w 0x147c2888327057a 0xb7c19785650a52 0x15cc007800b0286 0x34003800309f2) (w 0x620a8009082e 0x5c2f083b900b9 0x1054003800f07e2 0xe4432985a88007))) (q (q (w 0x19dc01983a70786 0x97413c80030ae6 0x150c29f82c705ea 0x6425b829709d2) (w 0x51426184c1098a 0x1a415e81770686 0x16c400285a3075e 0x3c1f884170002)) (w 0x24005814305be 0x106400484170b02 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1091938 : (runProg 5 (evenMask 217) (s1091938,get4 s1091938 0) p1091938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h58 h64 h90 h100 h105 h106 h112 h114 h123 h125 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s1091938 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u90 Z1526 90),Z2897,(R (R u1 Z18 1) u5 5)⟩,⟨Z516,(R Z1874 u5 5),Z3575,Z516⟩,⟨Z931,(R (R Z2327 u105 105) u125 125),Z3883,Z931⟩,⟨(R (R u90 Z1317 90) u122 122),Z2660,(R (R Z4106 u100 100) u114 114),(R (R u90 Z1317 90) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1573,(R (R Z3102 u122 122) u123 123),(R u7 (R u1 Z101 1) 7)⟩,⟨Z616,(R u70 Z1949 70),Z3652,Z616⟩,⟨Z1013,(R u48 Z2384 48),(R Z3966 u114 114),Z1013⟩,⟨Z1380,(R Z2750 u125 125),Z4131,Z1380⟩⟩,⟨⟨(R u71 Z310 71),Z1640,Z3319,(R u71 Z310 71)⟩,⟨(R u7 Z691 7),(R (R Z2063 u100 100) u112 112),Z3759,(R u7 Z691 7)⟩,⟨(R u70 Z1100 70),(R u48 Z2450 48),(R Z4037 u106 106),(R u70 Z1100 70)⟩,⟨(R u90 Z1417 90),(R Z2805 u114 114),(R u90 Z1417 90),(R u90 Z1417 90)⟩⟩,⟨⟨(R u65 Z408 65),Z1749,Z3386,(R u65 Z408 65)⟩,⟨(R u65 Z824 65),(R u48 Z2228 48),Z3823,(R u65 Z824 65)⟩,⟨Z1176,(R (R Z2618 u49 49) u59 59),(R Z4079 u106 106),Z1176⟩,⟨Z1481,Z2846,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1539,(R Z2910 u128 128),(R u65 Z31 65)⟩,⟨Z549,Z1886,Z3591,Z549⟩,⟨Z947,(R u48 Z2331 48),(R Z3916 u100 100),Z947⟩,⟨(R (R u90 Z1321 90) u122 122),Z2682,(R Z4112 u100 100),(R (R u90 Z1321 90) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1579,(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z628 u69 69),(R u7 Z1971 7),Z3658,(R Z628 u69 69)⟩,⟨Z1032,(R u48 Z2390 48),(R Z4001 u114 114),Z1032⟩,⟨(R u90 Z1402 90),Z2754,(R Z4148 u114 114),(R u90 Z1402 90)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u65 Z1679 65),Z3333,(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z726 71),(R (R Z2193 u41 41) u59 59),Z3763,(R u71 Z726 71)⟩,⟨(R u7 Z1118 7),(R (R u48 Z2461 48) u64 64),Z4044,(R u7 Z1118 7)⟩,⟨Z1428,Z2809,Z1428,Z1428⟩⟩,⟨⟨(R u90 Z459 90),Z1772,Z3434,(R u90 Z459 90)⟩,⟨Z845,Z2238,Z3829,Z845⟩,⟨Z1200,(R Z2642 u123 123),Z4086,Z1200⟩,⟨Z1511,Z2853,Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1561,(R u58 (R u57 Z2949 57) 58),(R u6 (R u1 Z40 1) 6)⟩,⟨Z578,(R Z1900 u69 69),Z3615,Z578⟩,⟨Z976,(R u48 Z2341 48),(R Z3925 u114 114),Z976⟩,⟨(R (R Z1348 u25 25) u59 59),Z2703,(R Z4117 u106 106),(R (R Z1348 u25 25) u59 59)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1587,(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z667 70),(R u71 Z2002 71),Z3708,(R u70 Z667 70)⟩,⟨(R Z1051 u69 69),Z2419,(R Z4020 u100 100),(R Z1051 u69 69)⟩,⟨Z1408,Z2766,(R Z4152 u114 114),Z1408⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1695,Z3353,(R u7 (R u6 Z319 6) 7)⟩,⟨(R u48 Z749 48),Z2214,Z3784,(R u48 Z749 48)⟩,⟨(R u71 Z1150 71),(R u121 Z2531 121),(R Z4066 u106 106),(R u71 Z1150 71)⟩,⟨Z1465,Z2814,Z1465,Z1465⟩⟩,⟨⟨Z480,Z1801,Z3510,Z480⟩,⟨Z898,Z2276,Z3854,Z898⟩,⟨(R u121 (R u90 Z1252 90) 121),Z2647,Z4092,(R u121 (R u90 Z1252 90) 121)⟩,⟨Z1516,Z2859,Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1569,Z3098,(R u70 (R u65 Z68 65) 70)⟩,⟨Z590,(R u70 Z1940 70),Z3620,Z590⟩,⟨Z990,(R (R Z2377 u106 106) u112 112),(R Z3957 u106 106),Z990⟩,⟨(R Z1372 u123 123),Z2736,(R Z4121 u106 106),(R Z1372 u123 123)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1610 u64 64),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z674 70),(R u48 Z2016 48),Z3721,(R u70 Z674 70)⟩,⟨Z1079,Z2424,Z4027,Z1079⟩,⟨(R u90 Z1413 90),Z2788,Z4158,(R u90 Z1413 90)⟩⟩,⟨⟨(R u1 Z379 1),(R (R Z1744 u106 106) u114 114),Z3376,(R u1 Z379 1)⟩,⟨Z760,(R (R Z2222 u105 105) u123 123),Z3792,Z760⟩,⟨(R u71 Z1156 71),(R Z2564 u49 49),Z4073,(R u71 Z1156 71)⟩,⟨(R Z1477 u125 125),Z2837,(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩,⟨⟨Z504,Z1852,Z3534,Z504⟩,⟨Z907,Z2306,Z3875,Z907⟩,⟨(R u121 Z1260 121),Z2653,Z4098,(R u121 Z1260 121)⟩,⟨(R u90 Z1520 90),(R Z2883 u64 64),(R u90 Z1520 90),(R u90 Z1520 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1534,Z2898,(R u65 Z25 65)⟩,⟨Z519,(R Z1875 u5 5),Z3577,Z519⟩,⟨Z939,(R (R Z2328 u105 105) u125 125),Z3884,Z939⟩,⟨(R (R u90 Z1318 90) u122 122),Z2663,(R Z4107 u100 100),(R (R u90 Z1318 90) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1575,Z3158,(R u71 (R u65 Z115 65) 71)⟩,⟨Z622,(R u70 Z1951 70),Z3653,Z622⟩,⟨Z1019,(R u48 Z2385 48),Z3976,Z1019⟩,⟨Z1381,(R Z2751 u125 125),(R Z4133 u114 114),Z1381⟩⟩,⟨⟨(R u71 Z311 71),(R u1 Z1647 1),Z3320,(R u71 Z311 71)⟩,⟨(R u7 Z703 7),(R Z2139 u41 41),Z3760,(R u7 Z703 7)⟩,⟨(R u70 Z1102 70),(R (R u48 Z2456 48) u64 64),(R Z4041 u114 114),(R u70 Z1102 70)⟩,⟨Z1419,Z2806,Z1419,Z1419⟩⟩,⟨⟨(R Z417 u105 105),Z1751,Z3390,(R Z417 u105 105)⟩,⟨(R u65 Z828 65),(R u48 Z2230 48),Z3826,(R u65 Z828 65)⟩,⟨Z1178,Z2624,Z4080,Z1178⟩,⟨Z1483,Z2847,Z1483,Z1483⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1540,(R u121 Z2943 121),(R u65 Z32 65)⟩,⟨Z552,Z1889,Z3596,Z552⟩,⟨Z950,(R u48 Z2332 48),(R Z3917 u106 106),Z950⟩,⟨(R (R Z1344 u25 25) u59 59),Z2691,(R Z4113 u106 106),(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨Z161,Z1581,(R (R Z3209 u122 122) u125 125),Z161⟩,⟨Z633,(R u7 Z1974 7),Z3663,Z633⟩,⟨Z1034,(R u48 Z2392 48),(R Z4002 u114 114),Z1034⟩,⟨(R u90 Z1403 90),Z2756,(R Z4149 u114 114),(R u90 Z1403 90)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u65 Z1682 65),Z3335,(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z727 71),Z2201,Z3764,(R u71 Z727 71)⟩,⟨(R u7 Z1122 7),(R u121 Z2525 121),Z4047,(R u7 Z1122 7)⟩,⟨(R (R Z1450 u25 25) u61 61),Z2810,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩⟩,⟨⟨(R Z469 u106 106),(R Z1794 u100 100),Z3445,(R Z469 u106 106)⟩,⟨Z858,(R u48 Z2241 48),Z3830,Z858⟩,⟨(R u121 (R u90 Z1246 90) 121),(R Z2644 u123 123),Z4089,(R u121 (R u90 Z1246 90) 121)⟩,⟨(R u90 Z1512 90),Z2854,(R u90 Z1512 90),(R u90 Z1512 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1564,(R u58 (R u57 Z2951 57) 58),(R u70 (R u65 Z62 65) 70)⟩,⟨Z580,(R Z1901 u69 69),Z3617,Z580⟩,⟨Z977,(R u48 Z2342 48),(R Z3926 u114 114),Z977⟩,⟨Z1353,Z2704,(R Z4118 u106 106),Z1353⟩⟩,⟨⟨(R u70 Z277 70),Z1599,(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 Z277 70)⟩,⟨(R u70 Z668 70),(R u71 Z2003 71),Z3716,(R u70 Z668 70)⟩,⟨(R Z1053 u69 69),Z2420,(R Z4021 u106 106),(R Z1053 u69 69)⟩,⟨Z1410,Z2778,Z4153,Z1410⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1704,Z3372,(R u71 (R u70 Z342 70) 71)⟩,⟨(R u48 Z752 48),(R (R Z2217 u105 105) u123 123),Z3787,(R u48 Z752 48)⟩,⟨(R u71 Z1152 71),(R u121 Z2532 121),(R Z4070 u114 114),(R u71 Z1152 71)⟩,⟨Z1466,Z2815,Z1466,Z1466⟩⟩,⟨⟨Z484,Z1820,Z3515,Z484⟩,⟨Z900,Z2278,Z3861,Z900⟩,⟨(R u121 Z1255 121),Z2648,(R Z4095 u114 114),(R u121 Z1255 121)⟩,⟨Z1517,Z2863,Z1517,Z1517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1570,(R (R (R Z3099 u122 122) u123 123) u128 128),(R u7 (R u1 Z89 1) 7)⟩,⟨Z596,(R u70 Z1941 70),Z3644,Z596⟩,⟨Z998,(R (R Z2381 u106 106) u112 112),(R Z3958 u106 106),Z998⟩,⟨(R Z1373 u123 123),Z2745,(R Z4122 u106 106),(R Z1373 u123 123)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1612 u64 64),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z676 70),(R u48 Z2022 48),Z3722,(R u70 Z676 70)⟩,⟨(R u70 Z1089 70),Z2425,Z4031,(R u70 Z1089 70)⟩,⟨(R u90 Z1414 90),Z2793,Z4161,(R u90 Z1414 90)⟩⟩,⟨⟨(R u65 Z396 65),(R (R (R Z1745 u100 100) u106 106) u114 114),Z3380,(R u65 Z396 65)⟩,⟨(R Z787 u112 112),Z2223,Z3801,(R Z787 u112 112)⟩,⟨Z1170,Z2594,Z4076,Z1170⟩,⟨(R Z1478 u125 125),Z2840,(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨Z506,Z1860,Z3545,Z506⟩,⟨Z913,Z2311,Z3880,Z913⟩,⟨(R u121 Z1261 121),Z2654,Z4101,(R u121 Z1261 121)⟩,⟨Z1522,(R Z2884 u64 64),Z1522,Z1522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1535,(R Z2907 u128 128),(R u65 Z26 65)⟩,⟨Z521,Z1880,Z3578,Z521⟩,⟨Z942,Z2329,Z3885,Z942⟩,⟨(R (R u90 Z1319 90) u122 122),Z2666,(R Z4108 u100 100),(R (R u90 Z1319 90) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1576,(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 (R u65 Z125 65) 71)⟩,⟨Z625,(R u7 Z1962 7),Z3654,Z625⟩,⟨Z1022,(R u48 Z2386 48),(R Z3993 u106 106),Z1022⟩,⟨Z1383,(R Z2752 u125 125),Z4138,Z1383⟩⟩,⟨⟨(R u71 Z312 71),(R u65 Z1673 65),Z3321,(R u71 Z312 71)⟩,⟨(R u71 Z720 71),Z2170,Z3761,(R u71 Z720 71)⟩,⟨(R u70 Z1103 70),(R (R u48 Z2458 48) u64 64),Z4042,(R u70 Z1103 70)⟩,⟨Z1420,Z2807,Z1420,Z1420⟩⟩,⟨⟨Z434,Z1752,Z3412,Z434⟩,⟨(R u65 Z830 65),(R u48 Z2234 48),Z3827,(R u65 Z830 65)⟩,⟨Z1181,Z2632,(R Z4083 u114 114),Z1181⟩,⟨Z1484,Z2849,Z1484,Z1484⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1541,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R (R u65 Z34 65) u69 69)⟩,⟨Z553,Z1892,Z3613,Z553⟩,⟨Z951,(R u48 Z2333 48),(R Z3918 u106 106),Z951⟩,⟨(R (R Z1345 u25 25) u59 59),(R (R Z2696 u100 100) u114 114),(R Z4114 u106 106),(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨Z162,Z1584,(R (R Z3210 u122 122) u128 128),Z162⟩,⟨(R u6 Z648 6),(R u71 Z1997 71),Z3670,(R u6 Z648 6)⟩,⟨Z1039,Z2394,Z4017,Z1039⟩,⟨(R u90 Z1404 90),Z2757,(R Z4150 u114 114),(R u90 Z1404 90)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u65 Z1685 65),Z3337,(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z729 71),Z2203,Z3775,(R u71 Z729 71)⟩,⟨(R u71 Z1144 71),(R u121 Z2528 121),Z4063,(R u71 Z1144 71)⟩,⟨(R (R Z1451 u25 25) u61 61),Z2811,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩⟩,⟨⟨Z474,(R Z1795 u100 100),Z3446,Z474⟩,⟨(R u90 Z882 90),Z2259,Z3831,(R u90 Z882 90)⟩,⟨(R u121 (R u90 Z1249 90) 121),(R Z2645 u123 123),(R Z4090 u100 100),(R u121 (R u90 Z1249 90) 121)⟩,⟨(R u90 Z1513 90),Z2855,(R u90 Z1513 90),(R u90 Z1513 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1566,(R u58 (R u57 Z2952 57) 58),(R u70 (R u65 Z66 65) 70)⟩,⟨Z584,Z1905,Z3618,Z584⟩,⟨Z986,Z2363,Z3936,Z986⟩,⟨(R Z1370 u123 123),(R (R Z2721 u49 49) u61 61),(R Z4119 u106 106),(R Z1370 u123 123)⟩⟩,⟨⟨(R u70 Z278 70),Z1604,(R (R Z3236 u59 59) u64 64),(R u70 Z278 70)⟩,⟨(R u70 Z670 70),(R u71 Z2004 71),Z3718,(R u70 Z670 70)⟩,⟨(R u6 Z1069 6),Z2421,(R Z4025 u114 114),(R u6 Z1069 6)⟩,⟨Z1411,Z2781,Z4154,Z1411⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1705,Z3373,(R u71 (R u70 Z343 70) 71)⟩,⟨(R u48 Z755 48),(R (R Z2219 u105 105) u123 123),Z3789,(R u48 Z755 48)⟩,⟨(R u71 Z1153 71),(R Z2537 u114 114),Z4071,(R u71 Z1153 71)⟩,⟨Z1471,Z2817,Z1471,Z1471⟩⟩,⟨⟨Z490,Z1824,Z3525,Z490⟩,⟨Z902,(R (R Z2297 u41 41) u61 61),Z3866,Z902⟩,⟨(R u121 Z1257 121),Z2650,Z4096,(R u121 Z1257 121)⟩,⟨(R u90 Z1518 90),(R Z2880 u64 64),(R u90 Z1518 90),(R u90 Z1518 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1571,(R (R (R Z3100 u122 122) u123 123) u128 128),(R u7 (R u1 Z99 1) 7)⟩,⟨Z599,(R u70 Z1946 70),Z3645,Z599⟩,⟨Z1004,Z2382,Z3960,Z1004⟩,⟨(R Z1374 u123 123),(R Z2747 u125 125),(R Z4125 u114 114),(R Z1374 u123 123)⟩⟩,⟨⟨(R u71 Z308 71),(R Z1635 u128 128),(R (R Z3263 u123 123) u125 125),(R u71 Z308 71)⟩,⟨(R u70 Z677 70),(R u48 Z2028 48),Z3735,(R u70 Z677 70)⟩,⟨(R u70 Z1091 70),Z2427,Z4034,(R u70 Z1091 70)⟩,⟨(R u90 Z1415 90),Z2794,Z4164,(R u90 Z1415 90)⟩⟩,⟨⟨(R u65 Z399 65),Z1746,Z3382,(R u65 Z399 65)⟩,⟨(R Z789 u112 112),(R u48 Z2224 48),Z3803,(R Z789 u112 112)⟩,⟨Z1172,(R (R Z2615 u49 49) u59 59),Z4077,Z1172⟩,⟨(R Z1479 u125 125),Z2841,(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩,⟨⟨Z510,Z1866,Z3572,Z510⟩,⟨Z926,(R (R Z2323 u105 105) u125 125),Z3881,Z926⟩,⟨(R u90 Z1296 90),Z2657,(R (R Z4102 u100 100) u106 106),(R u90 Z1296 90)⟩,⟨Z1523,(R Z2885 u64 64),Z1523,Z1523⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1538,(R Z2909 u128 128),(R u65 Z27 65)⟩,⟨Z527,Z1883,Z3579,Z527⟩,⟨Z945,(R u48 Z2330 48),Z3886,Z945⟩,⟨(R (R u90 Z1320 90) u122 122),Z2678,(R Z4109 u100 100),(R (R u90 Z1320 90) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1578,(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z627 u69 69),(R u7 Z1965 7),Z3656,(R Z627 u69 69)⟩,⟨(R Z1025 u5 5),(R u48 Z2388 48),(R Z3994 u106 106),(R Z1025 u5 5)⟩,⟨Z1392,Z2753,(R Z4147 u114 114),Z1392⟩⟩,⟨⟨(R u71 Z313 71),(R u65 Z1676 65),Z3328,(R u71 Z313 71)⟩,⟨(R u71 Z723 71),(R (R Z2191 u41 41) u59 59),Z3762,(R u71 Z723 71)⟩,⟨Z1110,(R (R u48 Z2460 48) u64 64),Z4043,Z1110⟩,⟨Z1421,Z2808,Z1421,Z1421⟩⟩,⟨⟨(R Z442 u26 26),Z1754,Z3430,(R Z442 u26 26)⟩,⟨(R u65 Z837 65),(R u48 Z2236 48),Z3828,(R u65 Z837 65)⟩,⟨Z1187,(R Z2641 u123 123),Z4084,Z1187⟩,⟨(R u90 Z1508 90),Z2850,(R u90 Z1508 90),(R u90 Z1508 90)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1547,(R u58 (R u57 Z2948 57) 58),(R u6 (R u1 Z36 1) 6)⟩,⟨Z568,Z1895,Z3614,Z568⟩,⟨Z975,(R u48 Z2340 48),Z3920,Z975⟩,⟨(R (R Z1346 u25 25) u59 59),Z2700,(R (R Z4116 u106 106) u114 114),(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R Z190 u100 100),Z1585,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z190 u100 100)⟩,⟨(R u70 Z664 70),(R u71 Z2000 71),Z3672,(R u70 Z664 70)⟩,⟨Z1045,Z2399,Z4019,Z1045⟩,⟨(R u90 Z1405 90),Z2760,(R Z4151 u114 114),(R u90 Z1405 90)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1687 u105 105),Z3339,(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z732 71),Z2205,Z3778,(R u71 Z732 71)⟩,⟨(R u71 Z1148 71),(R u121 Z2529 121),Z4064,(R u71 Z1148 71)⟩,⟨Z1460,Z2812,Z1460,Z1460⟩⟩,⟨⟨Z477,Z1800,Z3472,Z477⟩,⟨(R Z894 u114 114),(R (R (R Z2271 u100 100) u106 106) u112 112),Z3832,(R Z894 u114 114)⟩,⟨(R u121 (R u90 Z1251 90) 121),(R Z2646 u123 123),(R Z4091 u106 106),(R u121 (R u90 Z1251 90) 121)⟩,⟨(R u90 Z1514 90),Z2856,(R u90 Z1514 90),(R u90 Z1514 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1567,(R u58 (R u57 Z2954 57) 58),(R u70 (R u65 Z67 65) 70)⟩,⟨Z587,Z1926,Z3619,Z587⟩,⟨Z987,Z2365,(R Z3956 u100 100),Z987⟩,⟨(R Z1371 u123 123),(R (R Z2722 u49 49) u61 61),(R Z4120 u106 106),(R Z1371 u123 123)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1609 u64 64),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u70 Z279 70)⟩,⟨(R u70 Z673 70),Z2005,Z3719,(R u70 Z673 70)⟩,⟨(R u6 Z1073 6),Z2422,Z4026,(R u6 Z1073 6)⟩,⟨(R u90 Z1412 90),Z2787,Z4157,(R u90 Z1412 90)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1707,Z3375,(R u71 (R u70 Z345 70) 71)⟩,⟨(R u48 Z758 48),(R (R Z2220 u105 105) u123 123),Z3791,(R u48 Z758 48)⟩,⟨(R u71 Z1155 71),Z2560,Z4072,(R u71 Z1155 71)⟩,⟨(R Z1476 u125 125),Z2834,(R Z1476 u125 125),(R Z1476 u125 125)⟩⟩,⟨⟨Z500,Z1825,Z3531,Z500⟩,⟨Z905,(R (R Z2299 u41 41) u61 61),Z3868,Z905⟩,⟨(R u121 Z1258 121),Z2651,Z4097,(R u121 Z1258 121)⟩,⟨(R u90 Z1519 90),(R Z2881 u64 64),(R u90 Z1519 90),(R u90 Z1519 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1572,(R (R (R Z3101 u122 122) u123 123) u128 128),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z602 u5 5),(R u70 Z1947 70),Z3651,(R Z602 u5 5)⟩,⟨Z1009,(R u48 Z2383 48),(R Z3965 u114 114),Z1009⟩,⟨Z1375,(R Z2748 u125 125),Z4128,Z1375⟩⟩,⟨⟨(R u71 Z309 71),(R Z1639 u128 128),Z3317,(R u71 Z309 71)⟩,⟨(R u70 Z679 70),(R (R Z2059 u100 100) u112 112),Z3758,(R u70 Z679 70)⟩,⟨(R u70 Z1093 70),(R Z2433 u112 112),(R Z4036 u100 100),(R u70 Z1093 70)⟩,⟨(R u90 Z1416 90),(R Z2802 u114 114),Z4165,(R u90 Z1416 90)⟩⟩,⟨⟨(R u65 Z405 65),Z1748,Z3384,(R u65 Z405 65)⟩,⟨(R u1 Z804 1),Z2225,Z3817,(R u1 Z804 1)⟩,⟨Z1174,(R (R Z2616 u49 49) u59 59),(R Z4078 u100 100),Z1174⟩,⟨(R Z1480 u125 125),Z2843,(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩,⟨⟨Z512,Z1869,Z3574,Z512⟩,⟨Z929,(R (R Z2325 u105 105) u125 125),Z3882,Z929⟩,⟨(R u90 Z1307 90),Z2659,(R Z4103 u100 100),(R u90 Z1307 90)⟩,⟨(R u90 Z1525 90),Z2886,(R u90 Z1525 90),(R u90 Z1525 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1091938 ok1091938)
