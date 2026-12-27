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
private def s2223197 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 1017924579749298371) (lf 131407546245347)) (node (node (lf 270353) (lf 12214255623) (lf 270353) (lf 270353)) (lf 91880723694654925561987088) (lf 15906611405) (lf 8855513644349823500462)) (node (node (lf 7969822190145161576584) (lf 126454038577176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023577) (lf 66526426767385) (lf 3326211)) (node (node (lf 106113677910173) (lf 128657222615126) (lf 106113677910173) (lf 106113677910173)) (lf 35738356244535) (lf 12986931216839938277408) (lf 3522881))) (node (node (node (lf 1122437) (lf 3473791) (lf 1122437) (lf 1122437)) (lf 102816082649251) (lf 127008023044291) (lf 68726792478821)) (node (node (lf 12013756563) (lf 15704342535) (lf 12013756563) (lf 12013756563)) (lf 1466515) (lf 14966972619) (lf 1085498367919587536)) (node (node (lf 837756402579759250) (lf 136350717116456) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622825) (lf 122060556427466) (lf 3260687)) (node (node (lf 24741763391523) (lf 16912449636) (lf 24741763391523) (lf 24741763391523)) (lf 106115691405487) (lf 1612349146718330950) (lf 3424599))) (node (node (node (lf 684626317392527492) (lf 12482723845) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879686309) (lf 113813212455107) (lf 1957999)) (node (node (lf 47830836371475) (lf 12482723857) (lf 47830836371475) (lf 47830836371475)) (lf 101167016476820) (lf 14832836805) (lf 16711876792)) (node (node (lf 12684894365) (lf 12482838586) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 139103053766813) (lf 3522847)) (node (node (lf 56628540137507) (lf 139654889193596) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588751548590) (lf 1071983720075411622) (lf 3490145))) (node (node (node (lf 253969) (lf 16107044869) (lf 253969) (lf 253969)) (lf 12819243183) (lf 5436448837) (lf 132507192090855)) (node (node (lf 7896026205551489900678) (lf 16107044881) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015642841239) (lf 122610110881991) (lf 210015244501054)) (node (node (lf 12819112095) (lf 131954281152576) (lf 12819112095) (lf 12819112095)) (lf 106115557187757) (lf 122610245099727) (lf 3473719)) (node (lf 26940786663433) (lf 7121298999747529801888) (lf 66527500738601) (lf 3457387)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 11953940561512599404548) (lf 131407411962027)) (node (node (lf 1319057) (lf 12885426183) (lf 1319057) (lf 1319057)) (lf 106114751783081) (lf 6376005711) (lf 1974385)) (node (node (lf 50031738724379) (lf 138548666662936) (lf 50031738724379) (lf 50031738724379)) (lf 12416639145) (lf 16711884953) (lf 3514795)) (node (node (lf 2885984291) (lf 139652339056726) (lf 2885984291) (lf 2885984291)) (lf 35738356211759) (lf 15772475619) (lf 3342661))) (node (node (node (lf 1105927) (lf 1089543) (lf 1105927) (lf 1105927)) (lf 1053937981860438178) (lf 1035945575395639430) (lf 139104396091627)) (node (node (lf 1243008891927830532) (lf 16643981319) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 12550824099) (lf 16040845519) (lf 1085498367650955440)) (node (node (lf 981886983952621714) (lf 105565330604086) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614182553) (lf 122060489179290) (lf 3490067)) (node (node (lf 11342749859) (lf 136354877866086) (lf 11342749859) (lf 11342749859)) (lf 106115691372703) (lf 1612349146650951718) (lf 3359067))) (node (node (node (lf 630801) (lf 589829) (lf 630801) (lf 630801)) (lf 15906218149) (lf 129207314784459) (lf 62129856929839)) (node (node (lf 84023517546408279781031942) (lf 589841) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34638441930775) (lf 14765719748) (lf 8389500989)) (node (node (lf 14832607389) (lf 126456320278586) (lf 14832607389) (lf 14832607389)) (lf 855787295844221098) (lf 1826911) (lf 3375401)) (node (lf 100617059377319) (lf 9371806279240076607646) (lf 57731273498697) (lf 3391845))) (node (node (node (lf 1302673) (lf 16912449541) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 7315497029) (lf 140203907735783)) (node (node (lf 48932092846103) (lf 16912449553) (lf 48932092846103) (lf 48932092846103)) (lf 828762948696850582) (lf 122060287959190) (lf 140203773386943)) (node (node (lf 14966579355) (lf 14362001480) (lf 14966579355) (lf 14966579355)) (lf 16980091067) (lf 140202699612319) (lf 3391803)) (node (lf 89464347826477860678582280) (lf 869299194036617376) (lf 62129453998121) (lf 3342703)))) (node (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (lf 58827831894059) (lf 47833655337027) (lf 1071986469458493610)) (node (node (lf 1543675923) (lf 14362001415) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 7449731147) (lf 13577312605488510992432)) (node (node (lf 120407194837147) (lf 105564391079976) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184567) (lf 52233044189211) (lf 3178765)) (node (node (lf 15235063971) (lf 131956025983066) (lf 15235063971) (lf 15235063971)) (lf 69823350956063) (lf 15772442787) (lf 3457353))) (node (node (node (lf 581639) (lf 1089553) (lf 581639) (lf 581639)) (lf 3288703013) (lf 99135754527523827993837576) (lf 139104127639725)) (node (node (lf 10537345173) (lf 17046683655) (lf 10537345173) (lf 10537345173)) (lf 12416606357) (lf 7583965263) (lf 1024121)) (node (node (lf 6241394717) (lf 12214632502) (lf 6241394717) (lf 6241394717)) (lf 34638576050203) (lf 6241869853) (lf 3227927)) (node (node (lf 1368103) (lf 136355146301546) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 131407277777095) (lf 3490139))) (node (node (node (lf 1679505) (lf 14630469637) (lf 1679505) (lf 1679505)) (lf 3288719403) (lf 129207314768067) (lf 69826572574799)) (node (node (lf 118208171548823) (lf 14630469649) (lf 118208171548823) (lf 118208171548823)) (lf 1396149973103861782) (lf 1761367) (lf 16980476124)) (node (node (lf 2214846487) (lf 138550948364346) (lf 2214846487) (lf 2214846487)) (lf 855786745484361882) (lf 6376087583) (lf 3522857)) (node (lf 127005338427555) (lf 35737953509409) (lf 62129454243881) (lf 3408231))) (node (node (node (lf 1433735) (lf 139271) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 13758980293) (lf 140203907735727)) (node (node (lf 84628054252200188107210760) (lf 92369177608216) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953558569) (lf 5973401673) (lf 140203706269886)) (node (node (lf 8191210140627843104918) (lf 15704342600) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953559197) (lf 1004422578034032798) (lf 3522875)) (node (lf 128104447402149) (lf 5033730115) (lf 136904835915945) (lf 3457393)))) (node (node (node (node (lf 73733) (lf 3359103) (lf 73733) (lf 73733)) (lf 129204361732267) (lf 56630687883331) (lf 62129722712165)) (node (node (lf 10403094675) (lf 819207) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320592) (lf 14027448519) (lf 13577312604388730732592)) (node (node (lf 102815008776339) (lf 11275108392) (lf 102815008776339) (lf 102815008776339)) (lf 12953526441) (lf 1558297154224209946) (lf 3326221)) (node (node (lf 12013887651) (lf 15435874404) (lf 12013887651) (lf 12013887651)) (lf 69823216705583) (lf 6778560549) (lf 3342667))) (node (node (node (lf 1630343) (lf 11274616837) (lf 1630343) (lf 1630343)) (lf 11879686315) (lf 58829979623499) (lf 1135039063399415980)) (node (node (lf 30238247673875) (lf 11274616849) (lf 30238247673875) (lf 30238247673875)) (lf 12685090965) (lf 7583965257) (lf 1693419987324829752)) (node (node (lf 10537361557) (lf 136351656640566) (lf 10537361557) (lf 10537361557)) (lf 105016045559987) (lf 14832853197) (lf 3490073)) (node (node (lf 56628003282983) (lf 138554572243056) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 1071984270166999238) (lf 3375457))) (node (node (node (lf 1417373) (lf 15435874309) (lf 1417373) (lf 1417373)) (lf 7449468967) (lf 1679437) (lf 69826438324271)) (node (node (lf 118209782210711) (lf 15435874321) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091763) (lf 1540282755513507862) (lf 2089087)) (node (node (lf 6375858207) (lf 119859653066816) (lf 6375858207) (lf 6375858207)) (lf 68723839311931) (lf 69825364451415) (lf 3309873)) (node (lf 8486285992611741450374) (lf 11806208974138999439392) (lf 66528037642341) (lf 3539303))) (node (node (node (lf 1695919) (lf 10200743943) (lf 1695919) (lf 1695919)) (lf 35737416605737) (lf 14832771277) (lf 140203773485263)) (node (node (lf 119309428007063) (lf 10201137176) (lf 119309428007063) (lf 119309428007063)) (lf 66524279136297) (lf 66526426882073) (lf 3195139)) (node (node (lf 2214830105) (lf 17046683720) (lf 2214830105) (lf 2214830105)) (lf 16980091053) (lf 6376104025) (lf 3408193)) (node (lf 128104984289445) (lf 15235326147) (lf 136355549880488) (lf 3252619))))) (node (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 1613893) (lf 131407546245323)) (node (node (lf 401425) (lf 12214919222) (lf 401425) (lf 401425)) (lf 91882494649641645491191824) (lf 8707854109071898132676) (lf 9372026984762365821102)) (node (node (lf 7969822190145161560200) (lf 128653061865496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279021593) (lf 16711885015) (lf 3350935)) (node (node (lf 725166411895472272) (lf 131955757547606) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738356244527) (lf 1585318752055656480) (lf 3547567))) (node (node (node (lf 1220741) (lf 3506559) (lf 1220741) (lf 1220741)) (lf 129205167055019) (lf 127008023109831) (lf 68727060930661)) (node (node (lf 801725406134829203) (lf 15704580202) (lf 801725406134829203) (lf 801725406134829203)) (lf 12550856883) (lf 16040714443) (lf 1085498367919587504)) (node (node (lf 981871590655615122) (lf 138549740404776) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622809) (lf 122060556427418) (lf 3293455)) (node (node (lf 55528088969251) (lf 17046683748) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405471) (lf 1612349146718330918) (lf 3473751))) (node (node (node (lf 756683911430455428) (lf 12483338298) (lf 756683911430455428) (lf 756683911430455428)) (lf 12685025453) (lf 129206509478091) (lf 62129856929895)) (node (node (lf 47832446984211) (lf 12483436602) (lf 47832446984211) (lf 47832446984211)) (lf 103366039732372) (lf 14832836757) (lf 136904768684216)) (node (node (lf 14832378013) (lf 117660227125306) (lf 14832378013) (lf 14832378013)) (lf 105015911276699) (lf 16980353229) (lf 3277089)) (node (lf 56628540203047) (lf 9371810785588751548574) (lf 1908841) (lf 3514795))) (node (node (node (lf 385041) (lf 16107217008) (lf 385041) (lf 385041)) (lf 16040468655) (lf 6241787981) (lf 140203907735787)) (node (node (lf 7896026205551422750854) (lf 16107315312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642742935) (lf 122610110881943) (lf 1720444884026638398)) (node (node (lf 14966595743) (lf 136352327729216) (lf 14966595743) (lf 14966595743)) (lf 139101174472891) (lf 140202699612375) (lf 3506487)) (node (lf 89464347826477860678582308) (lf 869299194305118384) (lf 57731139051561) (lf 3506539)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 32438613270563) (lf 13758931139) (lf 129207851638955)) (node (node (lf 1450129) (lf 12886007872) (lf 1450129) (lf 1450129)) (lf 132504104607919) (lf 7449747535) (lf 62129856946225)) (node (node (lf 50031738740763) (lf 139648178307096) (lf 50031738740763) (lf 50031738740763)) (lf 12416639129) (lf 136354006220952) (lf 3547567)) (node (node (lf 1306066984232058915) (lf 14630551642) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 35738356211743) (lf 15504007363) (lf 3342663))) (node (node (node (lf 73735) (lf 1106053) (lf 73735) (lf 73735)) (lf 1053944579064422562) (lf 1035945575865442438) (lf 132507057873101)) (node (node (lf 10268876947) (lf 16644104312) (lf 10268876947) (lf 10268876947)) (lf 12550824083) (lf 8781650092566125297862) (lf 1085497268139327664)) (node (node (lf 2214830107) (lf 12214403126) (lf 2214830107) (lf 2214830107)) (lf 9150449853405433495704) (lf 1810525) (lf 3227925)) (node (node (lf 11611185315) (lf 138553901154406) (lf 11611185315) (lf 11611185315)) (lf 140200686117047) (lf 131407277777123) (lf 3391835))) (node (node (node (lf 9887797121271134814212) (lf 1089608) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 120410416439491) (lf 69826572574823)) (node (node (lf 87421443301523) (lf 1187912) (lf 87421443301523) (lf 87421443301523)) (lf 31339772698647) (lf 14765719700) (lf 68726792364093)) (node (node (lf 8117414157133615939732) (lf 128655343566906) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844221082) (lf 6376087639) (lf 3424553)) (node (lf 127005338443943) (lf 1581121) (lf 57731273498665) (lf 3424613))) (node (node (node (lf 1433745) (lf 16912523388) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 7315628109) (lf 132507192058063)) (node (node (lf 84626873552489231146975240) (lf 16912621692) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 855785096552431766) (lf 118761685827734) (lf 17114710238)) (node (node (lf 12819095703) (lf 14630469704) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 140202699579599) (lf 3440955)) (node (lf 89464347826477860678565896) (lf 869298094524989600) (lf 66527500509225) (lf 3375473)))) (node (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (lf 58827831861283) (lf 47834058006599) (lf 1062978719843958954)) (node (node (lf 1812127763) (lf 14362402902) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 6375989319) (lf 111225344864161882050265136)) (node (node (lf 102814874558611) (lf 11274879016) (lf 102814874558611) (lf 102814874558611)) (lf 101717107875993) (lf 51133398212635) (lf 3195149)) (node (node (lf 11476983971) (lf 136354072559706) (lf 11476983971) (lf 11476983971)) (lf 34638576148527) (lf 1053968771877191842) (lf 3490121))) (node (node (node (lf 1122439) (lf 1187973) (lf 1122439) (lf 1122439)) (lf 7315267629) (lf 99135754527527676485877768) (lf 139104396091597)) (node (node (lf 1253525) (lf 17046757502) (lf 1253525) (lf 1253525)) (lf 12685041829) (lf 5436448841) (lf 991333)) (node (node (lf 4093878293) (lf 126456051843126) (lf 4093878293) (lf 4093878293)) (lf 1414164371881812010) (lf 8389369933) (lf 3375385)) (node (node (lf 30239321546787) (lf 138554169589866) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 131407277777063) (lf 3178845))) (node (node (node (lf 1286277) (lf 14630821978) (lf 1286277) (lf 1286277)) (lf 3288719399) (lf 981897982156300482) (lf 69826572574767)) (node (node (lf 118209782161559) (lf 14630920282) (lf 118209782161559) (lf 118209782161559)) (lf 1396146674501730326) (lf 52232641372183) (lf 16980476092)) (node (node (lf 4228128799) (lf 139650460008506) (lf 4228128799) (lf 4228128799)) (lf 1548349) (lf 8523604055) (lf 3195179)) (node (lf 127005875298467) (lf 11806208975238779568176) (lf 66527500755017) (lf 3424615))) (node (node (node (lf 1695879) (lf 1187847) (lf 1695879) (lf 1695879)) (lf 35737416622121) (lf 14832738507) (lf 140203773485287)) (node (node (lf 84628054252200188107194376) (lf 100065759117336) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953558553) (lf 8120901719) (lf 140203706269886)) (node (node (lf 1318945) (lf 16107044936) (lf 1318945) (lf 1318945)) (lf 16980123837) (lf 1144036915530088606) (lf 3277117)) (node (lf 101716705222823) (lf 5033746499) (lf 136905372803241) (lf 3482023)))) (node (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (lf 102815948431523) (lf 98531217821735768159698950) (lf 68727060930667)) (node (node (lf 12013707411) (lf 1106020) (lf 12013707411) (lf 12013707411)) (lf 1499315) (lf 14966989007) (lf 132507192107241)) (node (node (lf 120407194820755) (lf 126455112319016) (lf 120407194820755) (lf 120407194820755)) (lf 12953526425) (lf 122610379350219) (lf 3162383)) (node (node (lf 15235113123) (lf 15704342628) (lf 15235113123) (lf 15235113123)) (lf 69823216705567) (lf 13134568226422339960868) (lf 3457357))) (node (node (node (lf 1122313) (lf 11275378728) (lf 1122313) (lf 1122313)) (lf 11611234469) (lf 58829979639883) (lf 1080994218401956012)) (node (node (lf 47830433718291) (lf 11275477032) (lf 47830433718291) (lf 47830433718291)) (lf 12684927125) (lf 132505178595533) (lf 136904835801273)) (node (node (lf 12684861595) (lf 138550679928886) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 16980353243) (lf 3522841)) (node (node (lf 56628540153895) (lf 139654083887216) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833775) (lf 1071984270166999206) (lf 3408225))) (node (node (node (lf 1679517) (lf 15436128358) (lf 1679517) (lf 1679517)) (lf 7449600047) (lf 5167996997) (lf 69826438291535)) (node (node (lf 6715326495144419672198) (lf 15436226662) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107957927) (lf 1540279456911376406) (lf 69826438225983)) (node (node (lf 86441664369572614550798358) (lf 12885721152) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723839311917) (lf 52232909938719) (lf 3359031)) (node (lf 8486322024707362447494) (lf 106115691421881) (lf 62129454227529) (lf 3359083))) (node (node (node (lf 927837191354318982) (lf 10201653272) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695672361) (lf 15906513101) (lf 140203773485231)) (node (node (lf 6789122479188201341064) (lf 117657945423896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 8120901705) (lf 3219847)) (node (node (lf 4362346525) (lf 119861129461846) (lf 4362346525) (lf 4362346525)) (lf 16980091037) (lf 6376103969) (lf 3440961)) (node (lf 128105521160357) (lf 13624729795) (lf 1925227) (lf 3375481))))) (node (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 55530236715075) (lf 130307900334283)) (node (node (lf 663569) (lf 12482723847) (lf 663569) (lf 663569)) (lf 91882494649641645356941328) (lf 1695823) (lf 9372026984762097385646)) (node (node (lf 1269787) (lf 131951596797976) (lf 1269787) (lf 1269787)) (lf 11511308765289750265880) (lf 14564384921) (lf 3449251)) (node (node (lf 864779649745649808) (lf 136353804124246) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738356244511) (lf 1585318751787155488) (lf 3178821))) (node (node (node (lf 1351813) (lf 3539327) (lf 1351813) (lf 1351813)) (lf 129205167022243) (lf 963883583311200390) (lf 62129722662989)) (node (node (lf 1220629) (lf 16107044871) (lf 1220629) (lf 1220629)) (lf 12282388643) (lf 14966972615) (lf 8892402629997261095088)) (node (node (lf 981886983952629915) (lf 139649252048936) (lf 981886983952629915) (lf 981886983952629915)) (lf 136902151184553) (lf 999920078253801626) (lf 3326223)) (node (node (lf 55528357437477) (lf 128658296356966) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117051) (lf 1612345848116068390) (lf 3490135))) (node (node (node (lf 237585) (lf 12885426181) (lf 237585) (lf 237585)) (lf 15906250925) (lf 120410282221763) (lf 69826572574827)) (node (node (lf 47832447049751) (lf 12885426193) (lf 47832447049751) (lf 47832447049751)) (lf 103366442385556) (lf 14564237461) (lf 136904768684216)) (node (node (lf 12684861589) (lf 119859250413626) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 16980353181) (lf 3457315)) (node (lf 100616656707747) (lf 9371810785588751483038) (lf 62129454243941) (lf 3539297))) (node (node (node (lf 647185) (lf 16643981317) (lf 647185) (lf 647185)) (lf 11745452199) (lf 7315529805) (lf 132507192090831)) (node (node (lf 1253401) (lf 16643981329) (lf 1253401) (lf 1253401)) (lf 855785096552530086) (lf 122609976533143) (lf 1720444884026638398)) (node (node (lf 10671579287) (lf 138551351017536) (lf 10671579287) (lf 10671579287)) (lf 12685107373) (lf 122610245099679) (lf 3522871)) (node (lf 89464347790445215167578120) (lf 869299194305118368) (lf 66528037642313) (lf 3539307)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (lf 58826892337187) (lf 112163408068740) (lf 1071986469458690250)) (node (node (lf 1712273) (lf 589831) (lf 1712273) (lf 1712273)) (lf 106114751766697) (lf 5302214727) (lf 62129722499121)) (node (node (lf 50031738707987) (lf 100066832859176) (lf 50031738707987) (lf 50031738707987)) (lf 16711622839) (lf 1794139) (lf 3383707)) (node (node (lf 11208532131) (lf 126458467762266) (lf 11208532131) (lf 11208532131)) (lf 69823350956087) (lf 15504007331) (lf 3375433))) (node (node (node (lf 188423) (lf 139269) (lf 188423) (lf 188423)) (lf 1417261) (lf 44535120453701) (lf 132507057873069)) (node (node (lf 10268876947) (lf 16912449543) (lf 10268876947) (lf 10268876947)) (lf 12685090995) (lf 1712209) (lf 1859763)) (node (node (lf 4093878299) (lf 117659958689846) (lf 4093878299) (lf 4093878299)) (lf 1531963) (lf 6241869901) (lf 3277077)) (node (node (lf 11611218085) (lf 139653412798566) (lf 11611218085) (lf 11611218085)) (lf 140200686117039) (lf 128108608643271) (lf 3440987))) (node (node (node (lf 1286289) (lf 14362001413) (lf 1286289) (lf 1286289)) (lf 8707709976289488486564) (lf 129206509461699) (lf 62129856897103)) (node (node (lf 100615582834835) (lf 14362001425) (lf 100615582834835) (lf 100615582834835)) (lf 34638307581975) (lf 14497120404) (lf 1711436585126035516)) (node (node (lf 1302559) (lf 131953878499386) (lf 1302559) (lf 1302559)) (lf 855787295844155546) (lf 6376087631) (lf 3457321)) (node (lf 127005875314855) (lf 35738356228129) (lf 66528037642343) (lf 3506533))) (node (node (node (lf 1695889) (lf 17046683653) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 100344827939109294114947140) (lf 132507192058031)) (node (node (lf 84628054252200188107210772) (lf 17046683665) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 855784546461073558) (lf 122060220711062) (lf 17114710206)) (node (node (lf 14966579351) (lf 819272) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 140202699579551) (lf 3473723)) (node (lf 97318121824421) (lf 1597507) (lf 136905372803303) (lf 3408241)))) (node (node (node (node (lf 873787397950718084) (lf 3506557) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 56630151028807) (lf 1071985919098699946)) (node (node (lf 1234000593027235859) (lf 14630469639) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 7084346957107568115856) (lf 7449731143) (lf 13577312605488510795824)) (node (node (lf 120407060603027) (lf 117659019165736) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297257) (lf 1558297154291458122) (lf 3244301)) (node (node (lf 12013854883) (lf 138553095848026) (lf 12013854883) (lf 12013854883)) (lf 34638576148511) (lf 7315693605) (lf 3539273))) (node (node (node (lf 1237127) (lf 10200743941) (lf 1237127) (lf 1237127)) (lf 7315234853) (lf 99135754527527676485861384) (lf 139104396091565)) (node (node (lf 1286293) (lf 10200743953) (lf 1286293) (lf 1286293)) (lf 12685041813) (lf 62127843418185) (lf 1024101)) (node (node (lf 6241624093) (lf 128655075131446) (lf 6241624093) (lf 6241624093)) (lf 1414164371881811994) (lf 8389369885) (lf 3424537)) (node (node (lf 56627600613411) (lf 139653681234026) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866551) (lf 128108608413863) (lf 3342685))) (node (node (node (lf 1417349) (lf 819205) (lf 1417349) (lf 1417349)) (lf 4228259887) (lf 1053955576194228418) (lf 69826438324327)) (node (node (lf 100615985488019) (lf 819217) (lf 100615985488019) (lf 100615985488019)) (lf 11437260579666835849238) (lf 1540282755513507910) (lf 16980345020)) (node (node (lf 2080595991) (lf 12885491776) (lf 2080595991) (lf 2080595991)) (lf 35738222026797) (lf 8523604047) (lf 3178801)) (node (lf 127005875364007) (lf 11806208975238779568160) (lf 66527500754985) (lf 3457383))) (node (node (node (lf 1433759) (lf 1105937) (lf 1433759) (lf 1433759)) (lf 62125695688745) (lf 15906480331) (lf 131407411994831)) (node (node (lf 101715094462613) (lf 102264782405656) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023607) (lf 5973401625) (lf 3162371)) (node (node (lf 2214846489) (lf 16643981384) (lf 2214846489) (lf 2214846489)) (lf 139101174472877) (lf 1144036915530023070) (lf 3350935)) (node (lf 128104984289447) (lf 13356277955) (lf 136355549880550) (lf 3506545)))) (node (node (node (node (lf 303109) (lf 3408255) (lf 303109) (lf 303109)) (lf 129204227498147) (lf 118211393151171) (lf 62129722712141)) (node (node (lf 10403111059) (lf 15435874311) (lf 10403111059) (lf 10403111059)) (lf 1532083) (lf 16040730831) (lf 132507192074417)) (node (node (lf 120409073901723) (lf 128654135607336) (lf 120409073901723) (lf 120409073901723)) (lf 16711688377) (lf 122610379350171) (lf 3211535)) (node (node (lf 8338730055520019054755) (lf 16107044964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216672815) (lf 1892455) (lf 3359063))) (node (node (node (lf 40134926082057) (lf 12214255621) (lf 40134926082057) (lf 40134926082057)) (lf 12684992683) (lf 58829979607107) (lf 1135037413930401964)) (node (node (lf 47830836387863) (lf 12214255633) (lf 47830836387863) (lf 47830836387863)) (lf 103366442500260) (lf 114912791199888) (lf 16712007896)) (node (node (lf 14832345243) (lf 139650191573046) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 14832853149) (lf 3195163)) (node (node (lf 30239724199971) (lf 138555109113976) (lf 30239724199971) (lf 30239724199971)) (lf 140200551833759) (lf 1044962122311188646) (lf 3440993))) (node (node (node (lf 1679533) (lf 15704342533) (lf 1679533) (lf 1679533)) (lf 11879702699) (lf 6241755211) (lf 69826438291503)) (node (node (lf 7895918115861830975622) (lf 15704342545) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107957911) (lf 12617996333166656798742) (lf 210015244632158)) (node (node (lf 10805829787) (lf 126456722931776) (lf 10805829787) (lf 10805829787)) (lf 11658900734477227884572) (lf 69825364418639) (lf 3408183)) (node (lf 8486322024707295297670) (lf 106115691421873) (lf 62129454227497) (lf 3391851))) (node (node (node (lf 1187857) (lf 11274616839) (lf 1187857) (lf 1187857)) (lf 62126769446957) (lf 14832738501) (lf 140203773452495)) (node (node (lf 7969714099905612644488) (lf 119856968712216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953443865) (lf 5973286937) (lf 3227907)) (node (node (lf 4362346521) (lf 14362116182) (lf 4362346521) (lf 4362346521)) (lf 9298023808194401632412) (lf 6241853521) (lf 3473729)) (node (lf 128104447385737) (lf 15235342531) (lf 1630363545496281162) (lf 3408249))))) (node (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (lf 8560118009301034107016) (lf 55530505183301) (lf 130307900334251)) (node (node (lf 1187977) (lf 12483354682) (lf 1187977) (lf 1187977)) (lf 132503030849709) (lf 5436465223) (lf 9372022478413690945710)) (node (node (lf 50029859676187) (lf 136349643374616) (lf 50029859676187) (lf 50029859676187)) (lf 12953526455) (lf 136903762043033) (lf 3482023)) (node (node (lf 864779649611399312) (lf 138552827412566) (lf 864779649611399312) (lf 864779649611399312)) (lf 69823350956091) (lf 1585317652275527712) (lf 3227973))) (node (node (node (lf 1613957) (lf 1105925) (lf 1613957) (lf 1613957)) (lf 837765199746654370) (lf 1035941177349128326) (lf 62129722662957)) (node (node (lf 1243008891726479364) (lf 16107233392) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12282388627) (lf 16040714439) (lf 1085498367919390896)) (node (node (lf 981886983818403986) (lf 102266795671606) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184537) (lf 120960977551514) (lf 3424531)) (node (node (lf 95119098552483) (lf 131956831289446) (lf 95119098552483) (lf 95119098552483)) (lf 106115691372719) (lf 13208364209916567142438) (lf 3539287))) (node (node (node (lf 368657) (lf 12885991488) (lf 368657) (lf 368657)) (lf 12684992677) (lf 129206375243971) (lf 62129856929871)) (node (node (lf 84022336846697872777953286) (lf 12886089792) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1499191) (lf 14832672917) (lf 2072701)) (node (node (lf 14832345237) (lf 12483067962) (lf 14832345237) (lf 14832345237)) (lf 102816351084699) (lf 1135028616763637916) (lf 3522851)) (node (lf 127004935774371) (lf 9371810785588483047582) (lf 66527500755045) (lf 3375461))) (node (node (node (lf 9961593105864873607174) (lf 16644087928) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 6241755205) (lf 132507192090799)) (node (node (lf 31338296188951) (lf 16644186232) (lf 31338296188951) (lf 31338296188951)) (lf 855785096552530070) (lf 122060287959238) (lf 1720444884026638398)) (node (node (lf 12819095707) (lf 139650862661696) (lf 12819095707) (lf 12819095707)) (lf 12685107357) (lf 140202699612367) (lf 3178809)) (node (lf 89464347826474012186542088) (lf 869299194305052832) (lf 66528037642281) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 1630279) (lf 1071986469458690218)) (node (node (lf 1204243) (lf 1105992) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 6375989323) (lf 13577312605488510992464)) (node (node (lf 10404368998033204142098) (lf 102265856147496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288719529) (lf 52233044189259) (lf 3227913)) (node (node (lf 11476967587) (lf 128657491050586) (lf 11476967587) (lf 11476967587)) (lf 69823350956079) (lf 15772442819) (lf 3424585))) (node (node (node (lf 319495) (lf 1187845) (lf 319495) (lf 319495)) (lf 3020251173) (lf 99135754527527676485877828) (lf 139104127639757)) (node (node (lf 1220755) (lf 16912539772) (lf 1220755) (lf 1220755)) (lf 12416606373) (lf 5436465225) (lf 1851570)) (node (node (lf 4093911069) (lf 119858981978166) (lf 4093911069) (lf 4093911069)) (lf 34638710399019) (lf 8389369947) (lf 3162391)) (node (node (lf 774711505958748292) (lf 131957099724906) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200686117023) (lf 128108608643239) (lf 3473755))) (node (node (node (lf 1417361) (lf 14362386518) (lf 1417361) (lf 1417361)) (lf 1433647) (lf 129207314800843) (lf 62129856897071)) (node (node (lf 118207768879251) (lf 14362484822) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973103861798) (lf 14765555860) (lf 139104127525053)) (node (node (lf 2214846491) (lf 136351925076026) (lf 2214846491) (lf 2214846491)) (lf 846779546229620890) (lf 8523604059) (lf 3506473)) (node (lf 100617059360931) (lf 35738356162593) (lf 62129454243913) (lf 3359079))) (node (node (node (lf 1302663) (lf 17046741118) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 14027432139) (lf 140203907735759)) (node (node (lf 84628054252196339615170568) (lf 17046839422) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1515577) (lf 1777753) (lf 17114579134)) (node (node (lf 14966841503) (lf 15435874376) (lf 14966841503) (lf 14966841503)) (lf 12953559213) (lf 1144036915530088654) (lf 3506491)) (node (lf 92919941079177) (lf 4765294659) (lf 132506789404841) (lf 3441009)))) (node (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (lf 102816082665643) (lf 56630687899719) (lf 1941613)) (node (node (lf 10134659219) (lf 14630838362) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 7449862223) (lf 13577312605488242360368)) (node (node (lf 120409073885339) (lf 119858042454056) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297241) (lf 1558297154291458074) (lf 3260685)) (node (node (lf 15235080355) (lf 139652607492186) (lf 15235080355) (lf 15235080355)) (lf 69823216705591) (lf 59930162274341) (lf 3195211))) (node (node (node (lf 1368199) (lf 10201636888) (lf 1368199) (lf 1368199)) (lf 7315365933) (lf 1663051) (lf 1135039063399416012)) (node (node (lf 1237015) (lf 10201735192) (lf 1237015) (lf 1237015)) (lf 12013838485) (lf 7583965261) (lf 2039929)) (node (node (lf 10805813403) (lf 131953610063926) (lf 10805813403) (lf 10805813403)) (lf 1414164371814563866) (lf 12839492372788972978204) (lf 3473689)) (node (node (lf 30239724216359) (lf 136355548954736) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866543) (lf 131407143297191) (lf 3318163))) (node (node (node (lf 1679493) (lf 1089636) (lf 1679493) (lf 1679493)) (lf 4228243495) (lf 1053962173398221003) (lf 69826438324303)) (node (node (lf 118209782145171) (lf 1187940) (lf 118209782145171) (lf 118209782145171)) (lf 1396149973036613654) (lf 12617996333166656798742) (lf 139104060407996)) (node (node (lf 4228112407) (lf 117660629778496) (lf 4228112407) (lf 4228112407)) (lf 35738222026781) (lf 8523603999) (lf 3211569)) (node (lf 6715398561535624495238) (lf 11806208975238511067168) (lf 57731273269289) (lf 3506535))) (node (node (node (lf 1695903) (lf 1187975) (lf 1695903) (lf 1695903)) (lf 62126769446959) (lf 14027432133) (lf 131407411994799)) (node (node (lf 119307280507029) (lf 105563317338136) (lf 119307280507029) (lf 119307280507029)) (lf 31339772715033) (lf 48934106505241) (lf 3187075)) (node (node (lf 4362346527) (lf 16912449608) (lf 4362346527) (lf 4362346527)) (lf 139101174472861) (lf 1144036915261587614) (lf 3375425)) (node (lf 128105521160359) (lf 13624713411) (lf 131957033582760) (lf 3539313)))) (node (node (node (node (lf 565253) (lf 3441023) (lf 565253) (lf 565253)) (lf 129205167038635) (lf 127007486173379) (lf 62129722712109)) (node (node (lf 12013723795) (lf 15436144742) (lf 12013723795) (lf 12013723795)) (lf 1466531) (lf 13893198023) (lf 132507057856721)) (node (node (lf 120409073868947) (lf 131952670539816) (lf 120409073868947) (lf 120409073868947)) (lf 12416524441) (lf 122610245001371) (lf 3244303)) (node (node (lf 1351717) (lf 16643981412) (lf 1351717) (lf 1351717)) (lf 106115691405495) (lf 61029808136231) (lf 3408215))) (node (node (node (lf 79790579942186610048679940) (lf 12214902838) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218155) (lf 12175328513094859710530) (lf 1135039063399170220)) (node (node (lf 47832447000599) (lf 12215001142) (lf 47832447000599) (lf 47832447000599)) (lf 103366442500244) (lf 131955422757008) (lf 16712007864)) (node (node (lf 10805813397) (lf 105565599039546) (lf 10805813397) (lf 10805813397)) (lf 103916399648923) (lf 139103053766861) (lf 3440927)) (node (node (lf 56628003266595) (lf 139654620758136) (lf 56628003266595) (lf 56628003266595)) (lf 7084410014100092207262) (lf 1071984270166769830) (lf 3473761))) (node (node (node (lf 918828892453732484) (lf 15704563818) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702695) (lf 7315497035) (lf 110621361574202983892762670)) (node (node (lf 7896026202252887867526) (lf 15704662122) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015777091735) (lf 1540282755446259734) (lf 210015244632126)) (node (node (lf 10805829783) (lf 128655746220096) (lf 10805829783) (lf 10805829783)) (lf 12953559227) (lf 69825364418591) (lf 3424567)) (node (lf 1384489) (lf 106115691389105) (lf 66527500738633) (lf 3441003))) (node (node (node (lf 139273) (lf 11275395112) (lf 139273) (lf 139273)) (lf 62126769446953) (lf 15906480325) (lf 140203773452463)) (node (node (lf 7969822186296669536392) (lf 10201366552) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023593) (lf 8120901657) (lf 3260675)) (node (node (lf 87045020344130017658339344) (lf 126458199326806) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1564735) (lf 1585318752055656528) (lf 3506497)) (node (lf 6789194545579406164104) (lf 15235375299) (lf 1630363545496281130) (lf 3424633))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x270e090800300bd 0x269a4e2c4f312f9 0x26724e3c5c70bb2 0x271e4e389990b9a) (w 0x267c4d485c5136d 0x13ec4b449c7938e 0xbfc48649c989e6 0x24c24e6c9291397)) (q (w 0x274617a89cf8d66 0x13324e9c6b312b5 0x34c27549d58166 0xfe41fb860c93af) (w 0x276e38e806693b3 0x19c37c880b0e39 0x7040e189dd8002 0x277e22584008383))) (q (q (w 0xd2a4f0c3970dbd 0x14824f1c29d06be 0x18bc02f49e58ace 0x1f3c2d049e78c62) (w 0x27ae40d875a93d3 0x12c37a88090e21 0x114430949ed8002 0x1bd400049ef8b1e)) (q (w 0x27c632185a28deb 0x12c37dc6fb0e25 0x17a38ec71d0e27 0x183c30a824b08ea) (w 0xaa4155801493e7 0x27de1b689e693eb 0x1aba4fcc53f00bd 0x181c35749fb8b12)))) (q (q (q (w 0x27f60dd82ce8c0f 0x148a4ffc0bf05a1 0x1fcc3ea4a01823e 0x702502c7611407) (w 0x1baa503c0c50186 0x11d43684a098cde 0x1f3c40d87489417 0x163400a4a0d83c6)) (q (w 0x2846137807a941f 0x17f23edc81b0fb5 0x17c42de4a138c42 0x18642ff4a15838e) (w 0x28661128614942f 0x13a2508c4a71421 0x11cc5054a1b8a06 0x28761b986d29417))) (q (q (w 0x287e14d830d05d1 0x1aa2510c37307d5 0x1acc42a4a238cd2 0x212420b8430944b) (w 0x28a618e86be944f 0x1e84515c801103d 0x28be3848792945b 0xc443604a318862)) (q (w 0x1ae251ac5031467 0x1afa51bc70d0ff6 0x158c2764a398622 0x28f640087ee9477) (w 0x206c40c4a3f8ffe 0x1ae436f87fb1483 0xc843614a438c96 0xdd61ba805e948b))))) (q (q (q (q (w 0x291e2b6867100f5 0xb9a524c56509d9 0x1b82525c29b060e 0xe944f14a4d8a9e) (w 0x29462a486e0949f 0x1b0a529c5030d81 0x203c4064a558a06 0x295e2a186d0901b)) (q (w 0x1b7252cc6690dd9 0x1afa52dc70d1032 0x132252ec5f1064a 0x113c2944a5f8816) (w 0x1c1c3a64a618ac2 0xa6c18682e694c7 0x105c0e6885894cb 0xb9a533c4311072))) (q (q (w 0xc1c1f24a698546 0x20643704a6b86e6 0x28944324a6d8e1a 0x1cf6405873c944b) (w 0xb3a537c29d0695 0x125c36f4a71871a 0x1c143ff44978dc2 0x29d627e884894e7)) (q (w 0x29de3ad881b0eed 0x1b7a53cc6550b51 0x1f0c39c4a2b9456 0x29ee31a805e8e73) (w 0x1b7253ec31d0d81 0xc34360448b8916 0x2a062f686bc94ff 0x1ea541c7050f79)))) (q (q (q (w 0x291c3774a8584d6 0x29043dc4a478dda 0x2992544c6dd150f 0x19f43754a8b86fe) (w 0x1b82547c56b151b 0xed41a54a918aa6 0x299c4244a938546 0x6c435f85c303ce)) (q (w 0x7400c8a1f061a 0x7342dd4a67803e 0x29a61cf8a68952b 0x168a54bc41709a9) (w 0x216254cc64b0b8a 0x7c00c8a5d144e 0x645134a9b8b86 0x1a342cd4a27803e))) (q (q (w 0x212442a8861086a 0x79451388590bda 0x1afc2e18a9b1072 0x7400c8a1f0362) (w 0x1f1c3c68749003e 0x16923e3c2ef03cb 0x73442c8849082e 0x1682513c5c30362)) (q (w 0x218420b8a9b8c96 0x170c2f988591092 0x1f5a54ec6bf14ba 0x212451384171462) (w 0x73435f88590b86 0x6417e8839143e 0x292a513c2ef003e 0x18cc53d4a318756)))))) (q (q (q (q (q (w 0x1d2e400874a953f 0x1b523a8c70b0ea1 0x5f40794aa186e6 0x2a9618686c29547) (w 0x109a553c4b90869 0x10c44244aa987ea 0x103c00f80190f22 0x2aae35e85c309d6)) (q (w 0x2aac38387371545 0x29d4426801b0032 0x29f44224aa3816e 0x2a8e42685031546) (w 0x140c555c2ef0d81 0x10c2551c84d1546 0x20643c986e109a6 0x1d243a7870d0e12))) (q (q (w 0x145a269c01f0032 0x1e4453347498a96 0x3cc39b87070e9a 0x1e4e0be801b0032) (w 0x20e40f384d31091 0x1c3443687cf153a 0x7941bf83ab0362 0x6400e8a4b143e)) (q (w 0x211418886bf0b86 0x20f405b8a750f26 0x1e320f2caa3017e 0x1612269c7cf1036) (w 0xdfc54847938972 0x206453283ab10da 0x289c42287c70e1a 0x2fc41e81e514ea)))) (q (q (q (w 0x1c920f2c0b71546 0xf5a381c0670e06 0xd7c15e4725859a 0x179455347c7853a) (w 0x17a41cc01f0032 0x12242454a278c66 0x7960f28a248913 0x289a245c4170b41)) (q (w 0x169a512c37b06f2 0x9fc0f545a78362 0x299e40d879c944f 0x1e8253ac3230d81) (w 0x28b426a4a9d9002 0x105c2a98a911547 0x2ab61c686e0954f 0x198c3754aaf8aa6))) (q (q (w 0x1c343ce84d49563 0x2ad60d882e89567 0x215255bc3230d7d 0x2a4255cc85d0c42) (w 0x1fcc3c84abb872e 0x2afe0e282e8957b 0x29ea560c28d040d 0x13aa53dc1430902)) (q (w 0xdcc15f4ac38a0a 0x2b1e1d586ee958b 0x244a4fcc54113f1 0x246a564c5c90b96) (w 0x2b2e564896f0bc6 0x2b364b985e3123d 0x3ca567c5031311 0xddc36a4ad1807a))))) (q (q (q (q (w 0x212c2f1885695a7 0x2b36566899c95ab 0x2b5e2f485db1231 0x2b5c48985dd12d9) (w 0x19b40eb4acd959a 0x4c21085b90b7a 0x1bbc1d78a1095af 0x176c4ba4ad98dd6)) (q (w 0xc3c1724adb933e 0x19b40e885ba861f 0xdd61bb837495bb 0x36a56fc1cd0409) (w 0x151454f409f813e 0x295a570c6d50da6 0x295e57083750c66 0x27b2371c3870dc5))) (q (q (w 0x424086843d0872 0x83c10985170a2a 0x2b961d583e895c7 0x1bd2573c3eb118d) (w 0x1c4402546f58dee 0x2340458a228def 0x288e19082068e23 0x21c35988e70be6)) (q (w 0xe2c1eb4ae98116 0x67c574438b82ee 0x27a640d89e895d7 0x105c25c868f0fd6) (w 0x168c269842e95db 0x233c0d884170972 0xc8428181ff1196 0x21c359859911ce)))) (q (q (q (w 0x17140cf84ef0116 0x237c57588e30c86 0x2bbe05f84da95d7 0x191c38ec71d00cd) (w 0x1be640586f895e3 0x2bce1678a2b0ebd 0x17c45114af5871a 0x2bac46d86b311ce)) (q (w 0x288e0cf808b010e 0x76251eca3d0e69 0x1c444714aeb832e 0x12e4477871191b6) (w 0x136c21a8553082e 0x1c1c3ce879109b2 0x3c439987370e1a 0x232c2f1803d02fa))) (q (q (w 0x1aec17784ef017e 0xc74463830d117e 0x233a57bc323116e 0x2bde57b8af98a06) (w 0x1d6e3ad881b0e65 0xe0405f82d101e2 0x230c45f82fd02fa 0xdcc1b4829b118e)) (q (w 0x1b5257dc2c50582 0x17b435f4afd856a 0x12e446d88e315ff 0x1e442188435082e) (w 0x5f407987370e0e 0xaf41b988c705fa 0x2bec05284c315fa 0x178c01e86b511d6))))))) (q (q (q (q (q (q (w 0x13bc28488cb116e 0x67c2cc8af715f2 0x133a2ccca231176 0x288e29587918806) (w 0x2fc57bc38105a1 0x1014208843095fb 0x1e463c884309603 0x1664581c6b311cd)) (q (w 0x2c1618383ea8b33 0x1a62583c6550b45 0x12e43474b098972 0xc3414d82bc9617) (w 0x2c3e05f88b6961b 0x1b72588c6b511d5 0x19542d04b138aa6 0x22fa58bc417162b))) (q (q (w 0x79c05f81b1143e 0x1c1c3ce874d09b2 0x3cc39987370e1a 0x1d362f1803d05fa) (w 0x13c574863b0da1 0x148c4694ae980a2 0x22ec3a685490a96 0x232c2cc84ef15d2)) (q (w 0x1c2c3c0474d82fa 0x3743a688c68e17 0xda41b984c30242 0x21dc02682bb015e) (w 0x2c4426880a500d2 0x1d365818af901ca 0x14a23c0c3871499 0x5f43c94ae988aa)))) (q (q (q (w 0x1d3426186d495f3 0x2c660e985c08e9b 0x170c2f68b1711b5 0x2c7632086dc9637) (w 0x2c4258fc3210d7d 0x1424581474d8e9a 0xba23a6c74d116e 0x14ec2904b21862a)) (q (w 0x2c9632286dc9647 0x22c043831515bd 0x2ca60c886ae964f 0x1a9a595c27f0d21) (w 0x23404586630c52 0xda453f83be965b 0x1b041ed806b00d2 0x146c1ff8452965f))) (q (q (w 0x1b402886110c1e 0x66e0cd86ae9663 0x2cc419d82270332 0x1bb437586d30da2) (w 0x13620ccc06b009e 0x299c3fd4b31817e 0x2cd619181029667 0x160a59bc17d0b05)) (q (w 0x1e743868b398f72 0x2fc0be84d90e1b 0x2cf613f81e89677 0x235a541ca830ffd) (w 0x162c5074b3f8d66 0x164a507c8771066 0x1d8a5a0c00f0022 0x2d163d28b438f86))))) (q (q (q (q (w 0x1c2658487090fe9 0x1a1a5a3c5890c19 0x20043e94b498c52 0x1d7a5a6c81f1697) (w 0x2d3e40f875f9002 0x168a5a8c4b90afd 0x2d5645d8b538376 0x89a5abc2a5044d)) (q (w 0x163c30a86af0546 0x2d66035804f0026 0x1f4c382881f0db9 0x2d6e2f686a88e0b) (w 0x1aa25aec08d0116 0x239a5afc08d0116 0x141c53a4b61967e 0x1826304835096c7))) (q (q (w 0x224374837307cd 0x13402885470116 0xc744734b658ac6 0x1a9c36783eb167e) (w 0x234045808916ca 0x1442b1804d0a8e 0x1abc1fe842696cb 0x21dc16f82d909d6)) (q (w 0x1d8416742d980da 0x103c2d287d50e0e 0x2d04357470791b6 0x29d414e80db16cf) (w 0xefc0dd870709d6 0x1bb41bf82d9117e 0xbbc035806910ee 0x17cc45d85c30d82)))) (q (q (q (w 0xb6635e85ed11b6 0x1abc26683f90819 0x14441982ad0572 0x1a6c5b282d88e0f) (w 0x151c59685030d7a 0xb6602680510ac6 0x2c0a5b2c0b30655 0x1b0216cc8d705b2)) (q (w 0x2b0a5b4c5030e0e 0x2da45b04ac381a6 0x158c2a382d90da6 0xb0a16cc04d00a2) (w 0x19043764b69815e 0x1c2638487c096d7 0x13f436985870c2e 0x9fc46587070972))) (q (q (w 0x22ec45b88c702fa 0x170c1908a7514fa 0x239c28186c10d7a 0x158c2a3852b167e) (w 0xb64471804d00a2 0x1c1e1bf86ec85b3 0x2db625c84fb0afd 0x2b925b7c6430b41)) (q (w 0x22ea572c08b0112 0x14ec2ba4b718be2 0x4025b9c06d00d2 0x21c0698b75862e) (w 0x1ad446b4b778112 0xb645b98b7991d6 0x2dce059810285b3 0x20645bdc81b0fd5)))))) (q (q (q (q (q (w 0x15c25bfc68f16fb 0x1b40348b818a76 0x299c3dc42d985b2 0xb6616c8b789707) (w 0xeac5c2c31107d1 0xb425c3c08b0112 0x2c3e1778327161e 0x2e262848b3b116d)) (q (w 0x21c191850916e5 0xa743574b8b8112 0x4408f8ae8971b 0x2cc05780da971f) (w 0x1f025c8c06910ee 0x140c5b04b938f86 0x1f0c3b182d0972b 0x136447387a505ea))) (q (q (w 0x233c070854b0a12 0xed446388bf172a 0x1a443b837f074a 0xb6437780b709de) (w 0xe041f488c6972f 0x2e66045808906fe 0xb441a982f515cd 0x237c5718b990666)) (q (w 0x1d8c5b688e3165a 0x1f0c3b487ab0f72 0x1e743d2880f1036 0x136446588e70f3e) (w 0x22fc070850901f2 0x1f40348877105e 0x13bc439808b0112 0x2b9e467854b016e)))) (q (q (q (w 0x22da5b0c50916c1 0x231c5b08b99966e 0x1ee427782ef15ca 0x2d8625c88ca95cb) (w 0x283c35c85d311b5 0x142406688cb11ce 0xb843578b9909de 0x1ee43fd8ae50dde)) (q (w 0x13bc26c879d1036 0x2b1c46388cf016e 0x283e467854b15ce 0x170c2e985e50e21) (w 0x2b9654186b88e23 0x283a573c17d0b06 0x14ac5cb88c3172a 0x2a1c2c14a0f85b2))) (q (q (w 0xdcc18383e0972f 0x160c1bf817d118e 0x208c04580891522 0x1e9440d87c30f72) (w 0x233c07084d90f3a 0x21dc29588b7172a 0x153c05b84ef00d2 0x5fa5caca0f11de)) (q (w 0x1ae43f383cd0e86 0x2d7c03385c30e42 0x53c244864104b6 0x2a4436e88e30256) (w 0x145c5b685830afe 0x1eac3dc87fb1046 0x1e94407881b0f86 0x239c26c879f0f3a))))) (q (q (q (q (w 0x141428488cf1196 0x21cc03e852b01ca 0x23bc5ca854f09de 0x235a095c0b7141e) (w 0x1fcc3ea85a10b92 0x236c20b84d50f46 0x22fa0a7c6410cd2 0x297418a88c71712)) (q (w 0x17a435f88db1176 0x232c27785c30b9e 0x22fa1e6c503119e 0x233c2778b89061a) (w 0x2d0c58748738a06 0x2e1c45f8b310f4a 0x233c2778873118e 0x2bea439c37f0a06))) (q (q (w 0x1abc369803d0566 0x17c42d5863b1176 0x13bc02780510ce6 0x1f542d042b38d7e) (w 0x283e26a87a30fe6 0xacc46d8afb882e 0x53c47183cd10e6 0x13bc37586ef0c82)) (q (w 0xace28188cf1196 0x1abc30a89f516ad 0x237c46d858916b2 0x22fc20b84370c82) (w 0x135428a86dd164a 0x1e843d588231662 0x1f04400880f0f86 0x12e42bf87bd0f76)))) (q (q (q (w 0x13c419887711c6 0xf36477854b00d6 0xcc41bf834d1185 0x17fc37381050412) (w 0x1eac3ee88230a2e 0x1e7c3d2880f0f86 0x1b3c18688bf1662 0x1afc35588df0c2e)) (q (w 0x2d742f686410cc2 0x13bc046808b0a56 0x2c7447743318a96 0x18a458d88de8f83) (w 0x208c3e08b5f0d4e 0x1e943f987c30faa 0x236c20b84d50f46 0x23bc277808d0116))) (q (q (w 0xacc47783cd0662 0x140c46588cf0a96 0x14ac45b8b3f11ce 0x2062159c4ef05b2) (w 0x1b742ef8331946e 0x22c354864111ae 0x16642cd43cd811a 0x190435386170c52)) (q (w 0x15fc36e84d5085a 0x1f243de881f0f3a 0x1fec40788011036 0x1ae446b87fd0ffe) (w 0x23404583cd0b86 0xf36295854b09de 0x238c2f28ae516d9 0x232c277852b079a)))))))) (q (q (q (q (q (q (q (w 0x239c28288cf0a96 0x53c37543cd8a12 0x20043de8b6d11c6 0x23bc38886b90ffe) (w 0x232c473854b079a 0x141428482ef119e 0x130c09582b301f6 0x134028852b0a8e)) (q (w 0x234c16c8089010e 0x1c7c033412b89de 0xace31d86d2829f 0x22c044831d1441) (w 0xe345a282d0879b 0x10b605f82f31662 0x105c388caa30db9 0xe1c36f471f8c96))) (q (q (w 0x1f0615086ae8f3b 0x1f2620b84b9085d 0x21ce2e787ff89e2 0x13524fac7f30fe1) (w 0x2dfc5924a21881e 0x2ccc35c4a378c8a 0x2c6e28086b8961f 0x1884352866111bd)) (q (w 0x2c76046808b0c2e 0x22da599c4f116a1 0x233c45f817d16ee 0x1df45488aad07ae) (w 0x1fc440d87f31032 0x22ec13f8b090fd6 0xbbc2e185f11196 0x1a3a59fc6c10d7a)))) (q (q (q (w 0x2d0e3f987f116c2 0x171432586e11042 0xd2259fcb3f11b6 0x22fc46182a30c0e) (w 0x2cfc1bf838d070e 0x14436986170c76 0x234c2a788d7009e 0xca445d46078d12)) (q (w 0xf4c0be827f116e 0x1b0459fc2ef07aa 0x2ab440c881b0eee 0xd4c53f88bf071a) (w 0x181e469854f0c0e 0x181e30383cd118d 0x18a446d865511bd 0x22c32086a716ba))) (q (q (w 0xf345bc4b51811a 0x232c27e858296af 0x2d6618b88b702fa 0x2d562e185f316a9) (w 0x1b45af8b490d55 0x2d26046808b00d6 0x2d5445f8b590d81 0x206c3e987b91692)) (q (w 0x1b7440f88191002 0x2a0446d8b57118e 0x14ac30388e316a2 0x234c2a786d90256) (w 0x27d43be460796f2 0x231c59f868f1033 0x1864369835307b6 0x232c46f863b0972))))) (q (q (q (q (w 0x235c02780510ce6 0x238c32085c306fe 0x1fcc3df8586967f 0x22dc3f8817d09fa) (w 0xc94194868f118e 0x170c46585f70972 0x2d2635e86c111c6 0x185c5a8cb2f0da5)) (q (w 0x1af459f86411692 0x2cfe37586ef0d82 0x1bac59f869b16a1 0x181c47786ef0d7a) (w 0x2de409582d90a56 0x181e1b483be8257 0x1954353862911bd 0x2cfe046808b0c82))) (q (q (w 0x1baa5a4ca030f45 0x4ac5814b518cd2 0x36c276412b91ae 0x4825aac0110842) (w 0x1a40268b578142 0x2d663058350809b 0xafa3b2c7830ec9 0x1d7c1684b5f815e)) (q (w 0x1e3e400878e96c3 0xb425bbc60b0a51 0x1cd25c4c3d514ee 0x14ec5bc47359002) (w 0x2a7426a412b8256 0x1f0c41186dc96f3 0x20043e54b958f4a 0x2e6615186ae8f97)))) (q (q (q (w 0x1a625cdc6730dd5 0xed41764b9d84fe 0x2e8633488e2973f 0x2e8e0118027099d) (w 0x1b4436a837b153e 0x289642b8a24974b 0x2e9e0118145153d 0x1c6a5d4c3f708a9)) (q (w 0x4ec293471b9012 0x2eb60b584ec9757 0x1b525d7c8ab00f5 0x2ece0958bb186d2) (w 0x1a6c5dac5030d79 0xba457586ae976f 0xefc35d84e30536 0x1a443b83cd165e))) (q (q (w 0x17cc09586d500d6 0x1bac3768b5d0d52 0x4ac3688bb3176e 0x1b42575c08b011a) (w 0x11e634f84bd08f2 0x12f234fc5030995 0x2cbe35186a90c66 0x2ece01180270999)) (q (w 0x15ac5044bb795c2 0x2eee1db86ec9773 0xdc5424bbd8ce2 0x15b427085bf150b) (w 0x2d4454085ed0dda 0x2efe5dc8aeb0cd2 0x1ec2b6816b1435 0x2eda5e0caeb1772)))))) (q (q (q (q (q (w 0x1a9c5d286cf0a06 0x2bac5dc8b2f08f2 0x291c5e082610ce2 0x2c7a23ccbb915d6) (w 0xe041674a478be6 0x221c5d2c2f1165f 0x1b4c1b983691116 0x1fcc3b08bb50d36)) (q (w 0x1bb432085a30faa 0x21fc0dd888f0bae 0xdc50f8883148e 0x2efc23c889f006a) (w 0x181e1b986068fab 0x20ac50f87d515c2 0xd401b806f00e2 0x12f223ccaeb08f2))) (q (q (w 0x186c34747d588f6 0x2bae25c86430b9e 0x17a5dbc16f0789 0x8a25dfc5450a86) (w 0x129c3524bc184d2 0x1f4a24cc4250932 0x13dc26d46a59456 0x2dfc4f047d3817e)) (q (w 0x2f0e2af86e09457 0xf061e180750781 0xf0e0b5816f1435 0x92c09d8a0b00bd) (w 0x1b545e2c5230a42 0x16431d4bc78a76 0x74c1764bc980b6 0x2f361c389289797)))) (q (q (q (w 0x2caa5e7c3970669 0x7341724bd18bba 0x18dc02e863897a7 0xd2409d89f28c6f) (w 0x20343f6463986a2 0x2f56226840093e7 0x1a3c3e7cb7b0f9d 0x20043d084d896f7)) (q (w 0x2f5e2f986be8f43 0x2f660ae81370305 0x1bca5edc73301e1 0x195436e4bdd8ac6) (w 0x2f8611d834897bf 0xd225f1c52b0b05 0x1b4a5f2c1950326 0x1fe43c34be786c6))) (q (q (w 0x12c37d87568f0f 0x1be400046fb8502 0x1fc43f987be8df3 0x12e45bf8b128eaf) (w 0x1a8c23d86a88fe3 0x2dfe2ac84d488f7 0xb3a5f4c5570dc1 0x102212cc25b04b2)) (q (w 0x2fae219843507de 0x19a5f6c23f0451 0x18b402f471b8e36 0x29ec36a4bef8c56) (w 0x5a41a54a7b8da6 0x4de09b83e497e3 0x1f823eec80f0fb9 0x19d430647e18fe6))))) (q (q (q (q (w 0x1b7a5f9c44f0b12 0x12743554bf586fe 0x126c354449d8d46 0x2df436f4bf78952) (w 0x2fee1518bd297f3 0x2ff60d481ad0451 0x2f625d4c4711751 0x940d74bd98112)) (q (w 0x1036013840c835f 0x7720ecc03703b1 0x2240c241dd806e 0xa660458298830b) (w 0x75a071c03501c5 0xdc0ed41d7806e 0x37e01a80de83b7 0x372070c03501c1))) (q (q (w 0xd406d40dd806a 0x284601c8a1081b7 0x1020c1c0890305 0x2240c340418066) (w 0xa560458294830f 0x12f214bc08b052d 0x23425f44bd811a 0x10e0198042897f)) (q (w 0x10aa213c039084d 0xe4214442b8072 0x109601c84248853 0x2c9a04fc035013d) (w 0xe45544b278be2 0x1f5604687d49553 0x2a25ffc31d0f8d 0x6401f40a98036)))) (q (q (q (w 0x28562c68a14807f 0x106a204c01f0811 0xb4063441b8062 0x32601680c8818f) (w 0x29a140c0830501 0x2040bf40a78036 0xa16041828482ff 0x20e2141c0830505)) (q (w 0x163456e483989f6 0x2f2e1528bca95bb 0x2d5256cc03915b1 0x2845b34b55801a) (w 0x126601c849896cf 0x70253dc08914f5 0xb450341c1805e 0x2b5e0068ad6940f))) (q (q (w 0x250cc5911431 0x1bfc00046fd8dfa 0x638080008dff 0x12a380c7170095) (w 0x1c6402547158e2a 0x1c5e39080668097 0x252033c72300cd 0x1c9c04a47198e52)) (q (w 0x1c8639f815a812b 0x62a0adc74102b5 0x1d140c547238e8e 0x11b63cd846c8317) (w 0x11b20c5c7f30315 0x1f0c3d2446d8fe6 0x1ca63e187b08e4f 0x1cea38cc7c30e31))))))) (q (q (q (q (q (q (w 0x1e0c3b8473b8f06 0x56e3c1815a8e7f 0x1ea2391c7830e45 0x203c3b447419036) (w 0x1d1e40787aa8e8b 0x1cba04ac8010129 0x202c3a9472f9012 0x1da640587968ea7)) (q (w 0x1caa387c7f90e1d 0x1fe4398472b8ff2 0x1bf63fc86fc8e63 0x1c0237fc7e70dfd) (w 0x1f9c38b47018fce 0x19e3db80668e2f 0x12a000c7750001 0xd400a404b8eea))) (q (q (w 0x1ce0398014806b 0x523b8c8270029 0xcc00a40298052 0xde01b80148067) (w 0x5201cc0390029 0x1c400a406f80de 0x1dd643a801480e3 0x523c1c8770029)) (q (w 0x221c00a4797912e 0x1e9643f80148f37 0x523d4c89b0029 0x21ec00a47ab913e) (w 0x1ede44780148f63 0x523e1c8a30029 0x22ac00a47e79166 0x1fe645780148fe7)))) (q (q (q (w 0x52400c8830029 0x224c00a48099116 0x5645380149017 0x1ea004c00900f5) (w 0x3403d400b8016 0x1ee415807a801b 0xfe03f802b007d 0x10a020c0210081)) (q (w 0x5c3b840438042 0xa64148028802f 0x1dd2019c0210065 0x20cc3c147719062) (w 0x1ee419807a8eeb 0x1e6a3c1c8530f2d 0x20ec3d247979086 0x1e9642b87a88f37))) (q (q (w 0x1ec23d4c85b0f55 0x212c3db47ab906e 0x1ede42f87c28f63 0x1fca3e1c86f0fcd) (w 0x21ac3fc47e790ce 0x1fe641f88008fe7 0x202a400c8471011 0x218c00a4809909e)) (q (w 0x202e2e28a9a802b 0x2b5a407c5cd1485 0x29dc1e9481b8b16 0xbc40dd82cf104f) (w 0xbf41ec482b8702 0x8fc30a483782fa 0x1144200483b8c1a 0xe0417883d290a7))))) (q (q (q (q (w 0x217e12381ae90b7 0x2bc435c2c1057e 0x14f441d805e90eb 0x20ec31f48778a36) (w 0xdc2e0487b8c1a 0x8c162487f8072 0x13d44834883804a 0xa8443a4887930a)) (q (w 0x102c43d4875801e 0x14bc3c1488b87ee 0x224e2798808911f 0x225e27984ff11f5) (w 0x21da44dc0d705cd 0x132243bc2d90a72 0x24ba44fc4cd028e 0x262a451c8fd017e))) (q (q (w 0x13fc47f48a78a5e 0x186c311899a9157 0xbf417888f2915f 0x243417988f09167) (w 0x62c3b04a439166 0x6cc0d1821305a6 0x10e04380429537 0xafc162829f035d)) (q (w 0x1abc0c882bc95af 0x179c4cf4c01853e 0x162c2dc4c038bba 0x301e0b680e2980b) (w 0x25d2443c897110d 0x23e244bc90709fa 0x225c604c4fb09fe 0x302e0b680dc912f)))) (q (q (q (w 0x15da606c58f0d5d 0x15ba607c07300de 0x1aba2b7c57300ee 0x30462c88573853e) (w 0x304e01280230581 0x1a1460ac0750aed 0xf42194c178952 0xe5c3704c198972)) (q (w 0x26bc310899c9837 0x2ab449348af915e 0x1d3446b4c1d927e 0x30860b48120983f) (w 0x24d2611c6430bf9 0x309660d8937164a 0x309e4da86211345 0x2f363708c1b1799))) (q (q (w 0x30a61c383971251 0x38260ecbcd1839 0x2bac47c4c2b82da 0x13aa616c9051202) (w 0x1002617c039006a 0x89a618c4a50942 0x1284619c6151076 0x7442e04c3580f2)) (q (w 0x30e60b18182986f 0x30ee49a86211261 0x30f617d82f911e1 0x30f4486830311e5) (w 0x30fe05f84dc987b 0x310605a8371057d 0x310e25b84b10e39 0x258231cc2250c71)))))) (q (q (q (q (q (w 0x32622c9110bba 0x13aa623c56b0ada 0x1842624c4cd07ea 0x152c4cb42198432) (w 0x154c4bd4c4b9312 0x312e6258c4d8a9e 0x1da64ed8769087d 0x1d0a000c0010f15)) (q (w 0x7623c5c17f0e02 0xddc4f34c4f854a 0x1b02628c6d10daa 0x5f459c4c53864e) (w 0x9fc4154b3994ce 0x2400587829057 0x262a469c8d3001a 0x1b4a62ac97d0a96))) (q (q (w 0x15142a189e706ea 0x2042c24c5798a2 0x12e42194c59810a 0x314e2848c5298b7) (w 0x1b024f6c10d13d9 0x1cb262ec509062e 0x315c4d846ff8dfe 0x1c72396c86711ce)) (q (w 0x1a5a1ccc39b0732 0x9fc584439b84ea 0x317e253842490cf 0xb42630c81d0db9) (w 0xc9c3624c63872e 0x319e385882498cb 0xcca634cb831665 0x31ae3b587ad15c6)))) (q (q (q (w 0x31b64d784b912e1 0x20da637c1bb160d 0x34c1734c7184fe 0x12ce259857e98e7) (w 0x34c2744c758a5a 0x25b263cc50518ef 0x1c722f5c5e10bd6 0x1a3a63dc8d9113a)) (q (w 0x28da63ec4b90c8a 0x106a51bc6190972 0x2dc50d441b87de 0x13f42bf4c7f8a92) (w 0x141c3604c818972 0x321633085b89907 0x103402f83f71755 0x14ec5d184cf08fe))) (q (q (w 0x2646104bab8496 0x17c5058527190f 0x2e8c5e38bab028a 0x14ec36a86d10496) (w 0x2f1e2508ba89757 0x1b42644c9e70da5 0x133a5e2c6d5178a 0x282c23f8527190e)) (q (w 0x1a3a643c37706ea 0x10d2645c625096e 0x2401b4c8d807a 0x58c1f34c8f801a) (w 0x324e05f88f09923 0x8762c8821d0c1d 0x256a641c3271905 0x19144b04c95870e))))) (q (q (q (q (w 0x19144cd4c9792be 0x192c4ae4c99933a 0x1226244857e9937 0x327603f808303d5) (w 0x327e4b383811279 0x2f12650c193044d 0x14ec36886d5190e 0x12262aa8488990f)) (q (w 0x3ba651c09309b1 0x6e00d801903ca 0x796281850911f5 0x26a2652c0a50d3d) (w 0x24426c4ca78caa 0x12ce29984b29953 0x1f9a655cb930b05 0x2c3cd4cad8016))) (q (q (w 0x554049810e995f 0x43e0be83d48127 0x11bc25e4cb186b2 0x32d61c38cb09967) (w 0x12be25784130865 0xc40158c5b1119 0x10cc20d843498b7 0x1d143bc441b807a)) (q (w 0x32e62018c8c996f 0x118e2c284630b05 0x5fe0bf87170e85 0x246238bc1690a4d) (w 0xf421847438bb2 0x32ee08485168863 0xa9465ec5910d5d 0x12d430e868e997f)))) (q (q (q (w 0x2ccc09885849983 0x32ea098c4f10972 0xa9c3574cbb8a62 0x1c5e38b85209987) (w 0x1c72662c3f50819 0x161463a8cc782ea 0x332e1c386e09993 0x33364af861912b5)) (q (w 0x2dd23a0c7410f71 0x1e325bac0d30a0e 0x2146214ccf94ce 0x334623885269887) (w 0x132a669c53b0995 0x104426a4cd58a0a 0x12dc234868e8823 0x12de667842e88d3))) (q (q (w 0x1c52667c70b0f89 0xe1c0874cd78e1e 0x336e238840c99b3 0x6d42d14cdd87ee) (w 0xbf40be83d6836b 0x338613d869899bf 0x102620487870e29 0x12cc2c28535198d)) (q (w 0x12ce25c84fd1902 0x32d220dc4fd0835 0x17b4361478785fa 0x338e32986de996b) (w 0x339604280830d2d 0x122a673c9f50d1d 0x90c14b4ce99696 0x3c439d87a699d7))))))))) (q (q (q (q (q (q (q (q (w 0x1944209871099db 0x62411782148e23 0x85614886a68313 0x21403f84351191) (w 0x13ac2528aa8845f 0x2c006803499df 0x30ce3568c3299e3 0x33ce0e683150405)) (q (w 0x95e168825705a5 0x566249815913b5 0x124e2c5858d0f6d 0x1bca67ac16501b5) (w 0x56267bc56b0cfa 0xb920acc0310e26 0x16246424cf9861a 0x33ee1da8348990b))) (q (q (w 0x179e13f85e70d2d 0x29bc1a7826717d9 0x33f61ac882a97db 0x33fe1a5823d06a1) (w 0x17a680c0bf1215 0x1b441b5836d08fe 0x340e5d5853b0daa 0x34161bc837b00bd)) (q (w 0x7a407883cf05a9 0x1e9c531873b0eca 0x175c01e87d30f46 0xf3e0dd80bf082e) (w 0x136c3e9cb490b49 0x16c02c863c9a0f 0x342605982be8c7b 0x3ea685c5531839)))) (q (q (q (w 0x9bc1df816b02c2 0x612686c6eb0dde 0x301c07d8d0f82c6 0x840018d0d0a0e) (w 0x2e22010c6c10046 0x2e260be82f3017e 0x202427685b1084d 0xefc03b816b1712)) (q (w 0xc37586ef04de 0xd4c35f8007000a 0xdcc42388430702 0xf525c4c83f1106) (w 0x1c9c5984d0d999e 0x344605f82d10ec6 0x152468885031011 0x211c1c082f31712))) (q (q (w 0x220c360837309de 0x20fc00380050006 0x140c5d948439086 0x8442187aa9713) (w 0x1c0028003055a 0x149a010c37300a6 0xc744414d118942 0x344e31180149107)) (q (w 0x115403d81670a51 0x1bbc338866f1a2b 0x1c02b86eb1562 0x19f433f8d149a2f) (w 0x21bc37586ef0ce6 0x1c02b85490aa6 0x34661d286ee9a2b 0x220a68dc6b510ad))))) (q (q (q (q (w 0x220e1d283ab0042 0x1b4c34086030a51 0xefc010807702ce 0x220c375826f1a2e) (w 0x128c29446038dde 0xef403d89c31a2f 0x15402980570c06 0x1bac377826f1066)) (q (w 0xd0c68b807a80a7 0x345413780530772 0x21bc3c186eb0dde 0xc2a485530a96) (w 0x18ea029c007000a 0x1ec369866f0cf2 0x15402b83b90672 0xce637786eb04de))) (q (q (w 0x212c3d58b39152d 0x1ea45d984ef0a12 0x14ac00380050006 0x1bbc441884700a6) (w 0x8601082b28c07 0x19f4334807b077a 0x9bc19c86030ce6 0x15402b86eb0dde)) (q (w 0x1e414d83be8567 0x5bc4418b8102de 0x1c68d87f30566 0x213c5d18003000a) (w 0x1bb42548b808673 0x346c3f982b30672 0x1c00180051746 0x2b545074603909e)))) (q (q (q (w 0x1400183150f36 0x212c20b84ef000e 0xbac2e185a69067 0x280c20b88330d7e) (w 0x13bc4258a970f46 0xb4c0dd879a8b4f 0x210c05f82ef0642 0x1e9c3b285a7107e)) (q (w 0x142442587ab152e 0x180c0b68bb309de 0x2e8c15980530f52 0xce43768641109e) (w 0x140038d1b0fe6 0x15c01045a78006 0x1aec2de402180aa 0xbaa02bc6ad05b6))) (q (q (w 0x8402b86bf0b66 0x1ec0b68bb3084a 0x169c339867f0cd2 0xacc19c86ed0952) (w 0x140038d1b0fe6 0xa744278ba30006 0x20fc21688468043 0x13bc3d5829b063a)) (q (w 0x1fcc0298bb30a12 0xc00280071a36 0x15e427802110de 0x101c05e825b0ed1) (w 0x145454886dd164a 0x29046468b0109b2 0x1ee43c78a9d0e8e 0x1c4401e87bd0f76)))))) (q (q (q (q (q (w 0x543cd84b91666 0x170c2f685f110ae 0x1c00280030d7e 0xace02988311052) (w 0x19543db86290c19 0x2ccc36e88630c82 0x1ab400380050006 0x1ef440f8515086e)) (q (w 0x2a5c3cf8a9d0e8e 0x212c3d582b30f52 0x14ac29d85090f06 0x346c3f980531746) (w 0x213c0018005000e 0x13bc02b802110de 0x3fc0af81848043 0x8426640538206))) (q (q (w 0x2dba010c0270046 0x9fc42d4027882e 0xace13f81e280af 0x8216dc3290d81) (w 0x19b40eb40219712 0x1ea19cc5b90b7a 0xd3203dc6710cde 0x215a216c16f02d2)) (q (w 0xc01087e70d66 0x2e8a010c007000a 0x1ac43f945a78a56 0x1da635987e68c07) (w 0x1c42414c54b1665 0x180c3f347118aba 0xf5c09783d29063 0x20ce290888e825f)))) (q (q (q (w 0x1fca421c35f0691 0xc74160484b8d6a 0x220e1b982c290c7 0x270e0108023004a) (w 0xe9456ac3630691 0x8c01288629603 0x270c30148638042 0x1f9c00380050006)) (q (w 0x1c002800310c6 0x218e3b282d28c07 0xf6e16083db0585 0x133a380c7010ee5) (w 0x75c2e047738a76 0x2ce64f587b89387 0x2e06077875b05a5 0x38a5d1c5f10d85))) (q (q (w 0x191436f4d1582be 0x157420984d49a2f 0x88c1db83508abb 0x347613783c69a37) (w 0xd4266bccd7007d 0x14142664d1f8446 0x348e25c86969a43 0xbbc6094d2584fe)) (q (w 0xda41614d278042 0x34ae1bf8a589a53 0xd4c301810f108d 0x2d84696c77b0586) (w 0xc8c3d580bf1a56 0x213c0038003000a 0x8c01282c11712 0x213e41f8d270042))))) (q (q (q (q (w 0x2fc16a875f1a59 0x6ec69383230f56 0x9416083210f36 0x1ea441f80210046) (w 0x1c0018005109e 0x2d865c48808909f 0x1c0018005109e 0x8a40b48350909f)) (q (w 0x2ef4377807b0cc6 0xdfc1c087970dda 0x1c0028003109e 0x180c423883f00aa) (w 0x1c2c08740558042 0xd4c6938aad104a 0xb0419187ab0586 0x140108023004a))) (q (q (w 0x20fc1c680070006 0x2d842a98603108e 0x21bc0038003000a 0x209c168405580aa) (w 0xd4c693883f017e 0x9fc19187ab0586 0xc843cd8055002a 0x8401180250582)) (q (w 0x211c00380050006 0x140018b610c06 0x32ac3bf407b800e 0x1bbc1ec85a70a92) (w 0xdfc1c6886f02fa 0x15400a827f00f6 0xc8c1a9879b0f56 0x9416082c30642)))) (q (q (q (w 0x8c00380050006 0x180c423883f0042 0x1da45d984ef1a4e 0x215c00380050006) (w 0x961d586ec8047 0x76202ac80d0ef1 0x98414c407b84d6 0x19e42b386f28b4f)) (q (w 0x209e254860c8c07 0x17c4679483f8a42 0x860108c12908f 0x1362427c4171a0d) (w 0x1564370486f8a96 0x2e262ac84d896c3 0xbb255ac0b71569 0xc343b44bb381b2))) (q (q (w 0x1401088570046 0x56a001c003000e 0x13b2002c10b070a 0x152c26a4007884e) (w 0x8e2ec86b88043 0x1bb20adc16501b9 0x17cc36247698ce6 0x215e05f80ec8d8b)) (q (w 0x224a609c5530afd 0x1e92449c4ef185e 0xc840d74cab8d66 0x1b52679c2bf0586) (w 0x1dd44f3837b0a8a 0x21fc3d44d278006 0x1f9a695c6410c96 0x16242e04cab9956))))))) (q (q (q (q (q (q (w 0xdcc53d83ea9a5b 0x51c36a4a7b8006 0x1b4c0018a9f15ae 0xdcc53d82930522) (w 0x4f40914a7b8eea 0x32ae18e8caa9a5f 0x50c0c14a7b94f6 0xdcc0a186d49a63)) (q (w 0x1645df8aa09a67 0x60a69ac0030eea 0x18ec12482c50166 0x29ec03786d30902) (w 0xfac3ba8d351912 0x1b5400183731956 0x120431d4cab86e6 0x2a843698d27048a))) (q (q (w 0x29ee6558a7b06e6 0x34aa655c5bd0f51 0x8ec1134d278006 0x224e00188929a57) (w 0xa6c40082f50ff1 0x1ae435887f314f6 0x2efc1bc8ae094f7 0x170269ac0030eea)) (q (w 0x48269bc7a90c82 0x34d43684d398276 0x34ee2818c2e9a6b 0xe42e185cd1955) (w 0x173600186ad006e 0x2002655c47108a5 0x186413f87b718ae 0x1a5c34787a50f36)))) (q (q (q (w 0x17042e185f10c82 0x27d454b87a90b7a 0x2ccc3de87bf153a 0xe43ba84f10972) (w 0x34d400a86ad006e 0x14ec3c1854b0a56 0x34f63d880030da2 0x202269dc0031a75)) (q (w 0x1ec269ecd3b1a7a 0x14ac2a58d3f96da 0x20145c9853b0f06 0x1734368889314f6) (w 0x34f43f38d35002a 0x13b42a48d3e9a83 0x20145c98d411012 0x1f9c2e6889314f6))) (q (q (w 0x54368852b1a7a 0xc01a80391a6a 0x2db45418a7a8b9b 0x34ec2a484ef0fce) (w 0xd401c84ed185e 0x34dc34748938006 0x1efc54e89f5152e 0xdc01c857f0f7a)) (q (w 0xc27884b90d5a 0x176c44988090a96 0x14ec3c1852b0c2e 0x1e943678ae1002a) (w 0x1ec400185cd0eea 0xad615a84ce8f07 0x1032449c5590db9 0xad436a4a7b88fe))))) (q (q (q (q (w 0xad63c185cd14f6 0x17360a4813d0699 0x149c026c29d0099 0x1a403684210ae2) (w 0x27da16cc3fb05b2 0xc4f347838006 0x17e001805e93cf 0xdd24fbc00313f1)) (q (w 0xc52b43758006 0x295e0018a9e93f3 0x2fba541c00315c1 0xc5df4a9f8006) (w 0x21fe001887e95c3 0x30ba01cc0030071 0xc01b4bbf8006 0x1ce0018072806f))) (q (q (w 0x1ba01ac0030069 0xc43b406f8006 0x2fbe0018c0e90ef 0x18e2038c00300e1) (w 0xc62846398006 0x30be0018c86981f 0x2f12628c003191d 0xc62b4bc58006)) (q (w 0x321e0018c8898af 0x3412644c00319e1 0xc6814c8f8006 0x33c613e871c8007) (w 0x2402681c9fd12fd 0xb3c16881bb017e 0x4ac5704d059a06 0x3400487aa95c3)))) (q (q (q (w 0x148a69ac8b70016 0x742cd4d119a22 0x17bc31f401d803e 0x16e42e081d7003f) (w 0xa74619847507f6 0x162414f887f0536 0xa8469d4d378542 0x343fc4d3d853e)) (q (w 0x34fe45f800b0012 0x350633f83ad0dd9 0x15b46a1c3af0ddd 0x351e0e585ba9a8b) (w 0x35264f3837b0da9 0x1b54368836d14ad 0x353614e8d089a97 0x353e240814900bd))) (q (q (w 0x148a6a8c5030991 0x2bea6a9c5650236 0x17c45224d5589ee 0x338e12a8ce29aaf) (w 0x356615482ab0ff1 0x17a3f4c7030fd1 0xd9c02f4d5b8496 0xa7415e8d5d86ca)) (q (w 0xaf40a28d5a9abf 0x8943094d5b8582 0x216c65b83329ac3 0x1ec173485b8702) (w 0x31bc4a5407b85d2 0x336a65bc92712a6 0x18642fe4cdb93b2 0xda414e83489ac7)))))) (q (q (q (q (q (w 0x359e18a86be9acb 0xddc4f34d698be6 0x35ae18382be86ef 0xe7c6b5813913c5) (w 0x35b605984ca9ad7 0x40c080809701c5 0x1576533855c8203 0xe761ce86530dc9)) (q (w 0x22404380690201 0x4061fc8a7a8113 0x17da6b7c5cf1aa9 0xfe42064d718642) (w 0x4ac02884c91ae7 0x35de08f85269aeb 0x2e5a6bcc5cf1615 0x2bc3ba4b9782fa))) (q (q (w 0x35ee6b984ce8eeb 0x307c2c8858f0ee9 0x35d409580511af6 0x35d6056850a8eeb) (w 0xf4a6bdc11f069d 0x185c34586d706a6 0x35f61fe84268d17 0x2c226bfc1750b05)) (q (w 0x7dc2fc43d187a2 0x181a0fbc5c10b72 0x36060358069164e 0x27fa6c1c4510a41) (w 0xa741614d85871a 0xd6e1ad83d29b0f 0x1dd4291804d0d5d 0xf417e8a26809b)))) (q (q (q (w 0x13626c4c5e9144f 0x1e322afc0bd0abe 0x2d6a559c4171566 0x236046808b0cd2) (w 0x2d6e1738c4f05d5 0x2a5a627c27719e1 0x2d1461f4cf18ab2 0x362e2a984f513fe)) (q (w 0x10341fa8b9109d5 0x1446a885030d3e 0x1ee42c24b918256 0xe340be8a6d1b1b) (w 0xca40444d8f8aa6 0x13c46c788b70a12 0x232c25c8b91119e 0x238a044cb03117e))) (q (q (w 0x1b42044c089148e 0x2245814b918c52 0x363e1fd84268113 0x8126c8c54f1559) (w 0x21e04580870642 0x22e3228bf917a1 0x234c55685490099 0x1a4035806d1b22)) (q (w 0x238a026c8bf0256 0x22da59fc64b167e 0x238c13f8cdf1716 0x239c59f88db16ba) (w 0x134412870b0d66 0x22445d838d0c82 0x207a026cb11117e 0x2a0447147a18f42))))) (q (q (q (q (w 0xf5c467827f0a06 0x5f43af870b13fe 0x1b7c45b881f104a 0x22ec178838d1716) (w 0x2cfe02688bf0112 0x168c3ec876514e1 0x2d7617885cb0376 0x2c0a5fcc6270ded)) (q (w 0x1345ae88db167e 0x13645f80891176 0x22614d87750d5d 0x6340d7404d809a) (w 0x238c2f68b1c967f 0xa6c67c4b1d8c46 0x11ac23285869b27 0x8cc11b83d888cb))) (q (q (w 0x2e2e5c58b0288d7 0x7ac64685971611 0x1efc3a5878f13ea 0x9fc25c85850f7a) (w 0x178c01e82fd02fa 0x365614d86ae8b2f 0x23aa6cbc50314f9 0x366646386b5079a)) (q (w 0x239a026cb03009a 0xbec46388bb14ba 0x8a6cdc2f305ee 0x1524375402389fe) (w 0x16ec2f688e30b2e 0x231c27e81b10eea 0x22ec02688ef170e 0x232c35988e7164e)))) (q (q (q (w 0x2942cc84ca9b3b 0x1cd43a580f303d6 0x12e413f86970fde 0x1904334867311c6) (w 0x178c17e803d1b3a 0x2c9c46388bb02fa 0x23bc35988e7170e 0x232c27e812b009a)) (q (w 0x3bc05284ce964f 0x239c6a888cf017e 0x29cc64680230806 0x12e427e87350f1e) (w 0x17c40434b87807a 0x2e1c01188bb11ce 0x186434787ef14e6 0x19cc47188df0972))) (q (q (w 0x6c409586410cd2 0x2c9c45f8d9b1196 0x239a043c04d11de 0x10cc011803d16e2) (w 0x366c27e878f14e6 0x103c2dd8b27117e 0x6c43ba80870b82 0x3662011c8cb0972)) (q (w 0x12e446f8619173a 0xb6460648df91c6 0x231c6cb86eb084a 0x12e42e0806d173a) (w 0x16ec2f888bb1196 0x13447781b10eea 0x2c740cc88ea80db 0x1b402688ef0c2e)))))))) (q (q (q (q (q (q (q (w 0x16ec2f888bb11be 0x232c0d88775010e 0x8e47180230fde 0x2c0a036c7e90cbd) (w 0x17b458140238046 0x1dd404385bb0046 0x2e842dd40238362 0x232c01185c30bb6)) (q (w 0x13447787750362 0x239c04688e28047 0x13447785df0bb6 0x23bc0468b02810f) (w 0xf34473408d809a 0x5620cccb110d66 0x4cc203823704b6 0x20dc66f86990d2e))) (q (q (w 0x1fbc0798c8d0866 0x1d2c39c8a2f0efa 0x165c0f4874f14c6 0x20bc17e803d04fe) (w 0x5f425c84fd00fa 0x18ec6c0876880fb 0x13c02886d50da2 0x22ec095804d11de)) (q (w 0x238c0cc88c700fa 0x239c0118087011a 0x307c26740238d66 0x8c588404f8992) (w 0x365445f40239196 0x1dd41b988c705e6 0x19045a1877c80a3 0x181c1c086ed07aa)))) (q (q (q (w 0xda44618089117e 0x236c2e2806b00d2 0x1441a986170046 0x23bc09586d10daa) (w 0x231c028c17d009a 0x1a6588812b1542 0x2cb42cd8403009d 0x23bc09586d10c2e)) (q (w 0x238c46585c9009a 0x13e01188db00d2 0x239c26582b90d81 0x13c2cc806b8d66) (w 0x23bc0958b2d0daa 0x13e03488e3009a 0x2c42034c3a50dd9 0x1d343c8404f809e))) (q (q (w 0x2b2427a8417007a 0x233c465806b1176 0x238c5968479148e 0x1b5455088c700a2) (w 0x1acc47588e70256 0x13c3e68a2f0d6a 0x134477802311b6 0x8c5c588b68047)) (q (w 0x1360e282e48047 0x1b5a027c70106b9 0x63c0d7405186d2 0x1f6279886e80d7) (w 0x21e3c78cb91aa1 0x75a044c8630fb1 0xc7c160408d832a 0xd6402b412b8166))))) (q (q (q (q (w 0x6662f48c7c8267 0x8de26e8a2d1521 0x7aa16cc5531649 0x1ae20f5c03d05fa) (w 0x14bc2bf435d947e 0xeac17243cd8a9e 0xd8c36a4479860e 0x8e01188d68b33)) (q (w 0x2a1232fc00b18a1 0x7344d447018046 0x2c43f474d9242 0x1dd60118009001a) (w 0x20020adc09d02b5 0x8c0058009001a 0x2400687a88f23 0x124a3e6c0230016))) (q (q (w 0x27467a44938b12 0x63e0c78d2a8fd3 0x3282417c49f1b1d 0xa8c67d486384ca) (w 0x22ee3398d2c916f 0x30da45fc5911ac1 0x195436f48c38b1a 0x9e2e78026918f)) (q (w 0x12ba465c4a91869 0xc0457344af89e2 0x235e42c8c7a919f 0x5fa445c3f91115) (w 0x190c6b7417f8102 0xf3e17883ce91b7 0x237e011813900bd 0x233a44dc2a71135)))) (q (q (q (w 0xbcc6c244ff89fe 0x238e1e58d0a919f 0x197a1e7c4f7079d 0x239e136865f8046) (w 0x2c00680090fe5 0x9bc34048eb8046 0x28fe25b8a9691df 0x1baa542c67b0dd9)) (q (w 0x2a12564c56b0cf2 0x5b44734ae78776 0xd440c981d89607 0x7241724b11862a) (w 0x8c0048c88963b 0x17242e28972964f 0xbcc1c08cb0965b 0x2dc604e81209687))) (q (q (w 0x2e1e4a68623128d 0x14a4290813d0241 0x2e860b583be9717 0x2d7260fc47308a9) (w 0x5dc6214c358caa 0xc3e0e4830e986f 0xb5a065c0cb00dd 0x101c21742d7872e)) (q (w 0x45c1a744b5896a 0x5bc0b3852298a3 0x2dc60b28b7098f7 0x37263ec67f0de5) (w 0x35c1764c898022 0x127c1fd84529943 0x9c5a484dc9963 0x1b125a4c41709ee)))))) (q (q (q (q (q (w 0x175c2d246c5864a 0x154c54b4cb98376 0x33d63eb872709e2 0x33ee0118d490da1) (w 0x18442c88267044d 0x343cb4d0b8c1a 0x34ae011800b0012 0x184c3068269044d)) (q (w 0x35261c686e49a5b 0x168a6b0c5390a4d 0x2a5a6c0c6e5169a 0x12dc26d4d8589e2) (w 0x363e13681d6896f 0x366635685bd180a 0xe5c4b28bff12a1 0x5bc5f84d9b871a))) (q (q (w 0x367604b80da97e3 0x4f45b84d9f89d2 0x14a451d85211b43 0x27cc3474da38946) (w 0x8c0068cae93e7 0x162c2c6879a995f 0x92c12482c49b4b 0x36a60a4837c9b4f)) (q (w 0x30aa6aec0231ab9 0xe344b04c2b89ca 0x12042674dab9376 0x239c1764dad88fe) (w 0x311c3f34daf8dda 0x8c2b6856b0016 0x15b42b580089b63 0x2eba6d8c0231b62)))) (q (q (q (w 0x2ebe01185670ad2 0x32b6011800d1959 0x1b4c6d9c2490585 0x132a6dac023191e) (w 0x2a5a6dbc0b30286 0x14e402f4db98a96 0x16fa6ddc0230a7a 0x24006800b0072)) (q (w 0x34ba6dec0230cbe 0x34be1a7834902ce 0x279a3c1c0230f05 0x8c02f49e78046) (w 0x28460118a1080bf 0x27da020c0230081 0x8c1ba49f78046 0x27e601189f886eb))) (q (q (w 0x2a0a52bc02314ad 0x8c5d34a838046 0x28960118a24974f 0x311a54fc023153d) (w 0x8c0064c478046 0x260118008801b 0x18e2005c0230015 0x8c60746398046)) (q (w 0x30be0118c2e981f 0x2f125d5c0231755 0x8c62b4bc58046 0x321e0118c8698af) (w 0xa647c023191d 0x8c56c40038046 0x352e0118d4a95b3 0x356a6afc0231abd))))) (q (q (q (q (w 0x8c6a74d5b8046 0x8e01183769a9f 0xdde2e385e11235 0xddc48c85d51331) (w 0xdac10d834886ef 0x1786091805f02ce 0x36fe17881b314e1 0xb0a6e0c39f05c9)) (q (w 0x1c725b2c2bd16ca 0xdac02f4dc38872 0x59c0914dc586da 0x1acc4be4dc7869e) (w 0x372e33f86ec9b93 0x16f26e6c6b512f9 0x261a62fc5bb18be 0x18cc6474dcf9b9a))) (q (q (w 0x374636a86d10c67 0x337a6e9c1a90579 0x1c145834dd584fe 0xeec63e47058caa) (w 0x375e2a18c8e960f 0x18cc6ecc6d30da2 0xbec49446339506 0xbd44794ddb8602)) (q (w 0x356a6edcddb11ee 0x139a6adc3090536 0x17dc55b4ddd8a06 0x45c224805e9bbf) (w 0x17a6f0c5230a42 0x1a7c6a8814508fe 0xdc41b7805e9bc7 0x37960e682e886e3)))) (q (q (q (w 0x2ef4376866f164d 0x37a61d786ec9bcf 0xf94146814300bd 0x8a26f5c32507c6) (w 0x97415482970c52 0x17c09e85cd0696 0xd32314c481048a 0xc9c02f823f17b2)) (q (w 0x18a41f383e30286 0x311c27646298902 0x19f433f8b269bdb 0x7541dd82e49bdf) (w 0x37ce12082969be3 0xd26faca7b099d 0x2c726fbc58d0b16 0xa626fcc29b0612))) (q (q (w 0xa6610282030482 0x110425584770801 0x32604880c88883 0x37ee14d83091bc9) (w 0x34004800b1011 0x108c00480389bfb 0xc245e94dff8842 0x177c48c4bd38536)) (q (w 0x3642db84ec9c03 0x91414a4e038ada 0xba2702c6a90d42 0xa6c18383a7164e) (w 0x2a703c3a90e02 0x3826254816f04de 0x382e004800d0f85 0x38360b784a904de))))))) (q (q (q (q (q (q (w 0x37da707c2610d4d 0xe7c1a54e1181ae 0x385621085c09c27 0x383270bc6b31345) (w 0xef45d94e099c12 0x37dc70a80349767 0x2ecc1768ca11bde 0x37de21080389bdf)) (q (w 0x3de26780f70991 0x38361dd83bd0019 0x266270cc5df1331 0x7546504e1b8d6a) (w 0x230a650c2a70012 0x7541768def09ca 0xa946fb85c09bdf 0x32840ea8def0d5a))) (q (q (w 0x244a650c56d0ad6 0x26e22f5c5eb1c02 0x248c6f7c9091832 0x2fc411e82289c03) (w 0x2fc60b482a306a2 0x38762c6858b0ff1 0x16fa4f6c10913d9 0xd745844e1f8bf2)) (q (w 0x30dc1eb435d89f6 0x38860598d20986f 0x335e0bd817d19ad 0x323c711c1ad0589) (w 0x2cc265847d15c2 0x35b2712c5051c42 0x9fc1ae4e278a0a 0x1bca1aec5e505fe)))) (q (q (q (w 0x13cc26a4e298ce6 0x2ea42934e2b8a96 0xa746944e2d9a22 0x382e0058e0a9a53) (w 0xe4e1c9839513b5 0x2682717c53d0d3d 0x2740714e318d66 0x357462840e382ca)) (q (w 0xa74307862b153e 0x38ce35a87a498a3 0x38de0068e3591d6 0x1ea271cc6b11959) (w 0x349c32586450926 0x349e35a89bc8f53 0x16343574e3b933e 0x38fe19e86d69c7b))) (q (q (w 0x672720cdc91309 0x17e42c681c70352 0x27144cf4e438bea 0xd141548e429c8b) (w 0x154c4c24e439a22 0x269c20b89729c8f 0x30b661689029c93 0x26bc7248655141d)) (q (w 0x392e4c189bb134e 0x26cc4d58cf5004d 0x3752726c9c1130e 0x240416c8e4f98ce) (w 0x25744bf891b134a 0x154c4c14e51935a 0x154c4bf4e539376 0x395e2a9897c9cab))))) (q (q (q (q (w 0x154c4c34e598d6a 0x1ad44ce4e5b9382 0x397e35a89a29cbb 0x39364bb8e4d1371) (w 0x39862fb83211ba5 0x3982731c1bb0e09 0x390c71e8d11067a 0x385c4df4e438552)) (q (w 0x266c32a89989ccb 0x329e65389b09ccf 0x1a9a734c31b1a11 0x1ac47184e6b87be) (w 0x1b5c736ce3b1c63 0x39c66888e6f867a 0x25f44cc8b1712d9 0xa543534b179336))) (q (q (w 0x1b82739c5f300f2 0x2ffc7394e75903e 0x2702739c5210952 0x1ad458b4e779cbe) (w 0x39ca73ace751696 0x17423884771652 0xaa40098e71081a 0xc1c15e4e439c86)) (q (w 0x1aba739c3711ce3 0x34420cac5c1032a 0x3c206805b0242 0x390e03b8e430026) (w 0x27244ba84f11309 0x39e625186a69393 0x2a73dc1390241 0x375273ec3bd0776)))) (q (q (q (w 0x99c3074e7f8e16 0x192c72a4e8184de 0x3a0e37086df1ca6 0x231c742cb4d18dd) (w 0x24644cc899b1262 0x26cc30c89b8918f 0xedc1dc800a9d0f 0x48402d840c9d13)) (q (w 0x1d4009800f1c5a 0x3a362c88e809d17 0x3a1c4d04e8b9d16 0x319c3c34e87915e) (w 0x3a3e16f86c08f0f 0x1092748c27f12b5 0x2fc5a44e9389c2 0x26e4484893b1d2b))) (q (q (w 0x25dc4d989ab130e 0x31ec745800a9d2f 0x39bc7164e8b9c86 0x11dc2064e6f9d16) (w 0x38f40098e610d4e 0xaa4130826f1cde 0x31ec0058e2d067a 0x2c7468e8b1c86)) (q (w 0xdf2721ce4318f6 0x15da1bec05b00ba 0x1d403c8e8f09c6 0x39be04c8e7a9cc3) (w 0x21aa73dcd390dad 0xa6c5624e8b860e 0x3a3e0dd89f09d1b 0x2fba4e1c5f11385)))))) (q (q (q (q (q (w 0x33742904e99977e 0x3a7623b84bc9d37 0x253a74fc31f057d 0x3a7a750c9470d66) (w 0x142c70f840d06fa 0x1f042658b670b5a 0x17c44354ea38142 0x3a8c2658b670d76)) (q (w 0x23fa050c0710142 0x266c4cc897d1d2a 0x397435a896d1262 0x142474bce971d47) (w 0xfe42e085f50996 0xeb435380a107ea 0x59c73782610776 0x340048e348143))) (q (q (w 0x158c3808e9d0142 0x3a6c2a485670dd2 0x2867218e2d02ce 0x26aa752ce9d0d4d) (w 0x1092753c9b30caa 0x2ea42904ea987ea 0x1e1c6654eab80f2 0x268c48c88ff0f0f)) (q (w 0x1ad4756c94712b6 0x9bc03c8ea49d5f 0x2841e28ea584c2 0x39bc2654eb198f6) (w 0x37ec70f4eb39c5a 0x138e75984e109c6 0x138c70fc50314fd 0x3ad618a86c089c7)))) (q (q (q (w 0x17d42fb8eb78a06 0x3ac403c857709c6 0xf04137826b1d56 0x138e0508c7b078a) (w 0x15840068009177d 0x3ae65198e6c9d63 0x140c0048e3911d5 0x2b5a71cc3a70ac2)) (q (w 0x17cc353829107ba 0x12a424d8e6b1cda 0x3ae42628e390aee 0x138c0508c7b1d36) (w 0x39ac75283c89cd7 0x3ac2735c0a118f6 0x267271cc3a71c72 0x25b44cd89190332))) (q (q (w 0x39bc7164ea58b36 0x3ace63d8eb29d63 0x67c75cc29b0581 0x1f2c4fa8ea51d77) (w 0x39dc370881f1042 0x39d472f4ea59d0e 0xc4475285f11c9a 0x38e475984c51cda)) (q (w 0x31ec1bf84030b86 0x1a7a71cce9b0a92 0x1e42bb8e6d1d62 0x3aac63d8e390792) (w 0x138c7358e390792 0x1b4463d8e430142 0x2ea41fb80728143 0xfe469d8bee89c7))))) (q (q (q (q (w 0x38e61da8e6d0d5e 0x27961db89e51c6d 0x1c472fc3f90d5d 0x31ec71c89e5078e) (w 0x148419e86d70686 0x390c716811f09c6 0x158471b49e58142 0x38dc72f8bee9c6f)) (q (w 0x14844f283a1074a 0xcf41a186d709c6 0x31ec0508e2d023e 0x1e41df40a19c86) (w 0x2574013896093cb 0x26ea71bc95712aa 0x25da71cc9b50c36 0x6c41a4e019c02))) (q (q (w 0x10c620b84308037 0x245272fc335129d 0x2532681c92d1a06 0x12aa735c9490c96) (w 0x32dc48744bf897e 0x31bc4914cb79292 0x31be4d9893b1356 0x26944c084311205)) (q (w 0x2da2218c971123a 0x12846bb4b698542 0x138c2904e758012 0x86468544e39402) (w 0x1746854ea584de 0x24c417d88fe9a17 0x9bc66d8ea485f7 0x342c2064ea58142)))) (q (q (q (w 0x35cc6964cdb99b6 0x149c090805b00b2 0x390c0508c7b19ba 0x242548cda9a17) (w 0x31ec74d8d0b0022 0x20c266dcea50142 0x276403848318012 0xd142934d0b84de)) (q (w 0x1ad44754ea58c22 0x1e94039833d0dae 0x360c500852300e2 0x31ec66d80a11c86) (w 0x11246ae834e9d57 0x342c75286ad023e 0x390c13782671d02 0x38d2685ccdb0142))) (q (q (w 0x1ba42b389d90da2 0x342c73a80a11c86 0x38d663d8cdb1d56 0x2d2c2458d3b1bf9) (w 0x16243e686e7103e 0x3430987b11062 0x19042548e09068a 0xdfc66e8ea50a4e)) (q (w 0x1b9e63d8e750a92 0x1b9a418c84b0f49 0x342c0508e430b86 0x28671a8cdb1d56) (w 0xdb419e8cd100bd 0x336c05086d706d6 0x1b9e6ae82c28143 0x212e09e81670241)))))))))) (q (q (q (q (q (w 0x1dc0b38ba90a51 0x212e425852899a3 0x28466dc47d0819 0x441fb884a9a17) (w 0x35c2704c0a11a16 0x1a9c20683f90b82 0x38ca6b8c6c104c2 0x244758e358016)) (q (w 0x39b46b88e43801a 0x159c75487011d3a 0x38240b786e90ac6 0x28429d84c108fa) (w 0x39d603c83c89ae3 0x284752c53b1cd9 0x383e1378e0e9d57 0x35cc35782e10781))) (q (q (w 0x3a746b88dbb042a 0x13042758b2704de 0x5bc050847d198a 0xb12170ce090ac2) (w 0x17dc19281ad06e2 0x3ac66628d730b82 0xf02759c371057d 0x9bc1708e611d62)) (q (w 0x158438084eb164e 0x1304263847d198a 0x5bc0508d711b76 0x3652170ceab1c12) (w 0x15dc03c83c91ae6 0x35c4704816f05c2 0x38ca050c0a108fa 0x28c03742e18012)))) (q (q (q (w 0x1bc15380a28793 0x3a2a6b8c16b02ce 0xc2c75c4e098536 0x398614d8e729c67) (w 0x26e2739c26f0dd5 0x25dc4c389ab004e 0x2fc47a4e8b9366 0xc2475c4eab9286)) (q (w 0x39d603b8e749d63 0x3af60a381490585 0x2efa75fc26103fd 0x212a760c29f0542) (w 0x1ba425c01108a2 0x3b0e3578c110542 0x250a762ca771ba9 0x186c49b4ec79626))) (q (q (w 0x5ac5934ec9926a 0x1b9e14e86e69d97 0xf22766c56309cd 0x2efa1e4c6ad0b22) (w 0x3b3e35782ab0552 0x2c9a668c16f19a1 0x87c3094ed18ac2 0xedc2b3800c9da7)) (q (w 0x377476884ea9dab 0x3b5e1fc8b8c9da3 0xafa050c0a11a16 0x19544d74d0b863a) (w 0x122c4c14ed9934e 0x27d434b89a712e6 0x269276dc6df1042 0x3b6676c864b0c8a))))) (q (q (q (w 0x3b6436f8b4d1db5 0x3b761c0895a9db7 0x1bb22d7c5af0d5d 0x164c0058edf8ce2) (w 0x3b8e00481209dc3 0x39b4772c53b0da1 0x252c1c3895e9dcf 0x103423e85209dd3)) (q (w 0x32544a34eeb99ba 0x24ec32a89e0992b 0x3bb64a889ab1366 0x40c43a8d1501fd) (w 0x34560b48e6e81ff 0x2c9a777ce2d19a6 0xb9c1728035039e 0x26047748a909de3))) (w 0x26ac54b89769de7 0x34542934ef5930e 0xef78a42 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12064467880474358890500),(1,16980336837),(2,1072084487135500449676905406486),(3,8486502191234995994774),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,106663500726277),(13,1261091464453488645),(14,1603340847951945733),(15,76171071441878296795906217),(16,1540281106246066246),(17,1139541013624791229),(18,140203706032311),(19,13208377722364716834889),(20,106663500726279),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(31,145138219417609),(32,1245321),(33,1376393),(37,15089778950057228369924),(38,7010591510958326489251),(39,307032101584110996091390001156),(40,139104060407995),(41,65289078637662383513960584),(42,3121473),(43,96718234826097957422948393),(47,13691617436),(51,14942214005766452543494),(52,140203706032315),(53,94569476980901),(54,2555858464789129534723152861593606),(55,106663500832914),(56,106664373272722),(57,113812473921682),(61,69520023853916902279889046),(62,1540297599121809430),(67,69955674142931107963189144770738200601),(68,1616823056242884630),(69,314470926117869363709654581289),(70,819753550150434983),(73,1270064574820999191),(74,1896029738250698771),(79,819753549076562071),(80,1062977619862528191),(83,151734483853330),(84,151734483877909),(99,10256632915856673923090),(100,10256777044239291965461),(101,873787398823288983),(109,819742003801809042),(110,963857191877664914),(111,963870386017198226),(112,963870386419859607),(113,117659959255191),(123,120959433646231),(127,534854781291855228043810472072),(128,15906660549),(135,11806208975238779568153),(149,97867877613721),(151,11806208975238511067165),(152,12987016786332302778397),(153,96718677764131257345040425),(155,7121298999747529646235),(167,14610172612439680614406),(172,1927017100693637863179502787624964),(173,117658147291287),(191,193137990638882247014594314246),(193,88521290514584),(194,105563922088092),(195,105563922071704),(196,1342130966160039973),(197,1914052933927075875),(199,102266259726501),(202,1071983720075411619),(204,111225861386506745001091113),(205,11946778787),(215,94569275629730),(218,13208364209916566904867),(224,2089281327771555914135819929124868),(235,819750800968704162),(236,1035923583082487970),(237,1035927981531660455),(238,1035927981531652258),(242,136903760986136),(245,732891938021772498227228344345),(251,74962256325246109491970233),(266,8892402629995650359469),(268,8781713157803979694253),(270,1071986469458256035),(279,1477237858288304145),(283,38386863157014934355165206),(299,1396146674501804054),(300,1396176911138742319),(320,11215908654132681343016),(321,11216124835161333678124),(322,11216124835161333661736),(330,864788446912544936),(331,1080961229026328744),(332,594281343638898662748470952072),(345,732894659248564768110910160932),(346,1139517370366443666),(363,11437553315291882373142),(364,1720444884228071511),(365,136903694557337),(368,7600932352364429688957),(381,819738703186133049),(391,7121298996998348071081),(408,1724945184716423224),(412,596757225156504625426975752354),(429,96718677547956825762431021),(430,4464621031974131736617),(440,13691789501),(442,139101912703165),(443,126455112474729),(446,1135019818925662394),(453,11806208971939909074975),(457,118477608298068373619736582),(460,21103076649220553042591711637287256068),(461,111225344864159681416126505),(462,14093884491595489140783),(480,1144019871287689398),(481,136903627628703),(484,71032767597954677370699924),(486,12987079853769784754256),(487,31133049917344037327937561),(488,911158025053409130018987515937),(493,869299743389679764),(516,247610979993596676872603828228),(518,13691822274),(520,12617996333166656823363),(525,54504960150234700186573878032471498777),(530,117661570228418),(531,126457663250626),(532,126458200121538),(533,126458200178887),(534,1004406083547381919),(536,54503094480545907081350216433604952132),(544,71939425195304683101012163),(561,1585318751787130912),(562,1585326998124339232),(564,13577312605488242335813),(565,11806407135271382786080),(566,128452353245149422426865732),(572,1148524020133937318),(573,1085498367650930864),(580,14094897809208094949455),(581,13208364209916567281737),(585,127008827916394),(587,210015244378174),(588,72846488539936973334790320),(590,1085497268139319472),(599,12101532534548770398216),(601,3925101314902102322247408787101870053792989188),(602,812122821762991252885641699398),(603,257518127749484415953385586710),(606,14027440332),(607,72544330826969766650527942),(617,2941257),(625,70730351792736861527957666),(639,4464580491882179076121),(686,15237582610421116428361),(687,12618144951954359705625),(695,139652943790294),(697,1851555),(715,279804977723825454275004538905),(716,139102986444987),(723,1080969476504428716),(727,128108608241831),(742,995399983804268701),(752,5131989433243117727418520215707794),(755,111225640025578958186094633),(757,11275280489),(769,1148547112294277310),(771,9334912792741924946078),(772,72241988714110318246510746),(788,5132066195500445878982106867523752),(793,2072817),(795,138554573168874),(796,71939757254703061325463715),(798,138554371817629),(815,113261375971486),(837,6490997537323502481006968720310328),(847,136903963369620),(850,197370860912702),(866,1121528812863496361),(881,14093884489946221781051),(883,112162736734356),(890,14351864145614343290884),(891,14315015698961427202052),(892,14499438098204019703812),(893,1541621601013594069809542570573828),(894,14647012050793696116740),(895,10219793473103403728900),(896,113262516822174),(897,15089787958356128956422),(898,4685954937063872380966),(899,17114710079),(900,13023910282177444126768),(901,3547457),(902,1544786355409322016),(903,3252489),(904,4685981949864469717065),(905,14499483139698522718212),(906,14610163604140780027908),(907,120960977551519),(908,1932058535269662739),(909,14351918195407746891782),(910,1582216129875072045039775274549252),(911,38387564200847579227545673),(912,126940679326662691903455254),(913,1950081730946039843),(914,792301272253495174285400211479),(915,3514711),(916,3514715),(917,3252501),(918,1139547058119573610),(919,3186967),(920,3252503),(922,3449113),(924,3514649),(925,3547417),(926,3219739),(927,3547451),(928,2892123),(929,756671265435885608),(930,3416379),(931,3416411),(932,1558296054712688666),(933,3449129),(934,9150409311109021220904),(936,3547433),(937,3219755),(939,3023201),(941,2547993),(943,3449143),(946,3547447),(948,140203505017022),(952,106663500726289),(953,139102919360660),(954,8781690634858308944030),(960,1720444882751332411),(961,1139541013624758459),(963,38388006882157006745313305),(965,1541621599501957116888347532460036),(967,3449161),(968,927847088032825408),(969,12987016786332369887264),(971,873800593164091450),(973,873790697559441448),(974,1720444884026400827),(976,1724930340235698198),(978,106663500726372),(980,7158066364011812626543),(981,873787398353469464),(984,106663500726344),(987,1053948976305422442),(992,1851539),(993,1144020968852832382),(995,106115422945444),(996,812122821763000260085567529028),(997,3449189),(998,1035941175671111782),(999,3023207),(1001,1544791853705510950),(1002,15906513102),(1005,3383659),(1006,3416427),(1008,3481963),(1011,1116999371088609400),(1012,100065961246871),(1016,38387564232380474274275401),(1017,1135013769598091388),(1020,873798394140835894),(1023,99136086640991242619002948),(1024,873803891698974784),(1028,963876983758012502),(1029,13208440776058035019846),(1030,3416445),(1031,38387859393793702656196664),(1036,3023169),(1037,72846340961481333518287016),(1043,8707921672963121340618),(1044,12987016785233059700809),(1045,34155954726159423440871465),(1047,15436701895),(1048,138551485546642),(1049,549711875816146039836429492317),(1051,11806208974138462511129),(1052,1477247205814902789),(1053,1071985919098699949),(1055,71335294344912241560248522),(1057,869299194237960362),(1059,9187518980837935972488),(1061,71032583252144118314819770),(1063,31435871735624143573663766),(1065,8670987648569087393987),(1067,693273021577830176428665282580),(1069,19647258443769187041361961),(1071,103915124465826),(1073,102266125508775),(1075,111225344855152481691770921),(1077,828760199246659732),(1079,1540281106246066198),(1081,12101573075742046625860),(1082,12349407379),(1083,8781708649257959661787),(1085,76171182144862937689981130),(1087,8781690634857503539346),(1089,1139516820543537300),(1091,136353804386393),(1093,9298240007917838835907),(1095,8043654203535315148893),(1097,1720444884026613847),(1099,16644243545),(1101,968378385838825619),(1103,14497120413),(1105,8043600154838470156311),(1107,119855156854877),(1109,83571004702809),(1111,131957099831405),(1113,819738699427684393),(1115,1148521271623344298),(1117,1148547113099509926),(1119,1062978718233223331),(1121,1071983718196175011),(1123,579425458335557327223979278398),(1125,8670987650768714547362),(1127,11437553330685716389913),(1129,981897980142665818),(1131,569483248557709473859642834972),(1133,34156102471267492534231065),(1135,112161730027669),(1137,14094150241908870012993),(1139,131405465313438),(1141,1135020367473262716),(1143,8855513644349823500479),(1249,5050909321196418182810300444950690),(1250,117655865163865),(1251,136355549855849),(1252,16644751449),(1253,6715371514092491055158),(1254,7084369471803746623542),(1255,12214804534),(1256,100063678832697),(1257,12885893184),(1258,14497120409),(1259,972895730301067417),(1260,1071986469458452675),(1261,14462598659850004201478),(1262,1582191371073917402547305542893572),(1263,8338914723447854104771),(1264,1720444884026351671),(1265,106115624296602),(1266,7637816842660053696670),(1267,139104127639708),(1268,1860047126223708230),(1269,3383607),(1270,15121510078609214046209153087049875460),(1271,1062978719374139562),(1272,13208377722364784074790),(1273,14056927951404959334480),(1274,3481969),(1275,139103053766828),(1276,16980517057),(1277,15772475570),(1278,11437445230550160171049),(1279,11437373172956122243097),(1280,999920078253678739),(1281,3481959),(1282,2941239),(1283,2089303614319446410256819423412228),(1284,140203907596495),(1285,16980222155),(1286,108504929485408270180204580),(1287,33249297426092078463115334),(1288,131404995747998),(1289,13356005719799457685578),(1290,1121523314097201315),(1291,13355951676603929239594),(1292,1071985917487964323),(1293,136904097587350),(1294,16980476097),(1295,136901479940246),(1296,1540340480276627543),(1297,9932873797),(1298,1139543212782231652),(1299,732894659248600801855731433497),(1300,16712007873),(1301,314470926191660845254394208311),(1302,3137879),(1303,3514697),(1304,140200686051478),(1305,136903694753975),(1306,136903627645111),(1307,38387564218867476167639113),(1308,136904768495799),(1309,1148538315932745878),(1310,3023129),(1311,2109625642840870292185054785880132),(1312,3383679),(1313,819747501359243321),(1314,136904768684201),(1315,16712081577),(1316,986406529182982294),(1317,106115624263830),(1318,210015244476478),(1319,140200686084250),(1320,210021687222334),(1321,16711868600),(1322,136904768676024),(1323,139104396091548),(1324,140203907670206),(1325,227057674862686),(1326,136904701386921),(1327,120960776249539),(1328,1058466323385409690),(1329,3481897),(1330,136901949841558),(1331,3383639),(1332,869297544769233046),(1333,1139516821348999328),(1334,227057674731582),(1335,104466222637210),(1336,11437553318590484504614),(1337,3449209),(1338,16711876761),(1339,2629943),(1340,13208440772759499882534),(1341,15906414786),(1342,16711876801),(1343,16711876791),(1344,136905372786904),(1345,16980517052),(1346,140203504681135),(1347,3137889),(1348,194072326029406),(1349,136901479809087),(1350,140203236507855),(1351,140203236450511),(1352,210015244443710),(1353,1148521271623344282),(1354,8781695141208057634985),(1355,12618036868861905264713),(1356,13208440776058035019814),(1357,264949695960984680731255267350),(1358,3449175),(1359,132507057873052),(1360,16980345025),(1361,1724930340235698246),(1362,136904768684215),(1363,4685936913868195962942),(1364,126457663250629),(1365,16711876665),(1366,1720444882952658999),(1367,1720444882482896951),(1368,140203907703006),(1369,12138421522945456922697),(1370,828762948695810071),(1371,16712007833),(1372,128651249950725),(1373,1720444882482847799),(1374,3481929),(1375,6789226075724801400982),(1376,70124818809618394554597512),(1377,118210789040281),(1378,1139516820946305172),(1379,140202632290487),(1380,140203504885967),(1381,126455112343653),(1382,16107503721),(1383,1144051209113419862),(1384,693273021061321334668216442900),(1385,139102986444957),(1386,9334921800491271078058),(1387,846777896559509652),(1388,140202632339649),(1389,136347495833705),(1390,1085495069048692899),(1391,70126220762173494508462216),(1392,16980353196),(1393,57491281268285738268900803298793144324),(1394,1589837195895308344),(1395,140203504623791),(1396,70730351788226115544826010),(1397,13577366650333239763017),(1398,34156213174255431560388681),(1399,12617969311017995788313),(1400,153826075057111709574152350216366183202820),(1401,4685968424769855873062),(1402,4685968426419123314726),(1403,11437274092115052650518),(1404,106389641513634774116737049),(1405,33249297426092078463115337),(1406,93694961046369001632358425),(1407,136905372786872),(1408,9408978994413018955946),(1409,1076482920313839767),(1410,869298094457880736),(1411,1148544913472151727),(1412,13577312604388730675248),(1413,13577312605488510992457),(1414,136901815623844),(1415,1544801199621603384),(1416,41376886793488085464959554867162308762),(1417,210015244632151),(1418,13208440772759567261766),(1419,108207494967681377769422948),(1420,8781690634857772146851),(1421,13872496536163998695449),(1422,7010591510958326538409),(1423,16712007849),(1424,9187302805307043135638),(1425,139103120875722),(1426,1720444884228071518),(1427,113261375897751),(1428,11946729635),(1429,111225344864161882050142249),(1430,131948442607717),(1431,11437274092115052650534),(1432,12617996333166656675865),(1433,12987016786332638437449),(1434,9187451414198067822728),(1435,12986931216839938154521),(1436,2892087),(1437,28413151358217948490031129),(1438,732894659248564768110910160904),(1439,94569275646117),(1440,128658297348243),(1441,11806479192865622122521),(1442,2810167),(1443,1071986469458731210),(1444,279806791444623298840420884502),(1445,3449191),(1446,3137895),(1447,3137847),(1448,140203907670238),(1449,13208364209916567019561),(1450,69823657405494696363671704),(1451,837767947586076827),(1452,71032767638504118662086810),(1453,69520245219352135603650710),(1454,38387453520386983717167145),(1455,103366442500243),(1456,1720444882751512638),(1457,16711868569),(1458,74960485212608110750138532),(1459,128658296758419),(1460,12617810067),(1461,17114316911),(1462,12987052825575152123977),(1463,13208377722364784074822),(1464,102265051635863),(1465,972878685320454280),(1466,9187446923243293974664),(1467,8670992153819391287450),(1468,1896067126075777094),(1469,13245271212161739063376),(1470,3137905),(1471,12618144953603694714950),(1472,217894373905014531829954412552),(1473,2892119),(1474,9187347847901326213280),(1475,1080966173539803194),(1476,12618144953603694714902),(1477,8191340768108593004690),(1478,1851579),(1479,70730351788226115544768659),(1480,139104396075228),(1481,3514721),(1482,188574767890526),(1483,14130629349409930354713),(1484,15168135351),(1485,140203505017054),(1486,111225344855152482161532969),(1487,9408681751339450286230),(1488,7084410014100092207255),(1489,1121523315305283753),(1490,11437274092114985426982),(1491,1139543212782231701),(1492,128656686538949),(1493,16980336826),(1494,999917328065355935),(1495,9408956492909703970936),(1496,16980345019),(1497,9408807852129016660127),(1498,16712007895),(1499,9371950397727291424942),(1500,140203907539151),(1501,140203705983151),(1502,140203907309743),(1503,972895730032459922),(1504,1076488965346123938),(1505,1720444882482872351),(1506,139103120883931),(1507,128657827389637),(1508,131957302050973),(1509,1040435979809480854),(1510,14094177263506634293307),(1511,11585127268431583174682),(1512,111225344864161881848815657),(1513,127006345191593),(1514,8670987641972017627331),(1515,136905372401833),(1516,10805797016),(1517,124522606299482950872514568),(1518,1148548761561784510),(1519,1720444883825385566),(1520,7010609527555859259557),(1521,1585388571178237984),(1522,855787295844130979),(1523,139104060186811),(1524,210015244238879),(1525,54504919585414888494110198018707881988),(1526,71637488735172820901052570),(1527,9371950409822120460434),(1528,579423343010606505986220114079),(1529,1062978720179642575),(1530,210019539738734),(1531,1085495068512084144),(1532,960675626661704320010273554436),(1533,8523251548799699968169),(1534,1053937981793312933),(1535,136902151200932),(1536,12617973923),(1537,136347026006057),(1538,1071984270166769859),(1539,1004420376862843026),(1540,10201538649),(1541,1004420374849577106),(1542,15772180658),(1543,139103993299137),(1544,1925283),(1545,12987079835627641561168),(1546,1144036915261587631),(1547,9372026984762097524950),(1548,812122821762932697843678650393),(1549,1720444882952609847),(1550,14094177265709348806750),(1551,1053963822665654466),(1552,1004404981955256466),(1553,13355951675504417628234),(1554,115461271264294843655635003),(1555,1144042956669296749),(1556,864791192536604731),(1557,1004412130525642903),(1558,111230030895670031501205528),(1559,139102919336122),(1560,1017936125225369795),(1561,71939757146614470708412578),(1562,38387342839922541459857449),(1563,3568273052854499934299202544631279802908721156),(1564,122606352302232),(1565,1053942376752324662),(1566,819747501359702073),(1567,103366625961301252495564825),(1568,106115221569693),(1569,279798931323641768027426439172),(1570,8855301938875063902272),(1571,1148540514955976878),(1572,972895730099470484),(1573,139652608213087),(1574,119861129764959),(1575,18776927656597554358921924727409786884),(1576,72846562340430665466994858),(1577,16711688345),(1578,119861129543775),(1579,16980467905),(1580,193520355442705),(1581,1477242807164534791),(1582,16711606425),(1583,8560329705974331359398),(1584,228706942304350),(1585,11437553315291949621270),(1586,1121523865061171353),(1587,3137857),(1588,12654975393005866508361),(1589,571692156758394553084105021472792922603524),(1590,131957099675729),(1591,7261726630617744612908877915062376),(1592,11806425149670160670745),(1593,7932955736791659724953),(1594,12986931216290182438985),(1595,999917878961954969),(1596,122060220588185),(1597,120960977461407),(1598,1148544913472209071),(1599,136903626842135),(1600,12987016786332638322713),(1601,136903627645081),(1602,1085496718383702214),(1603,139103993036956),(1604,963877533245440151),(1605,13577312605488242532429),(1606,812120101089506725772176728089),(1607,16980213949),(1608,8228117156068765073567),(1609,6198790603742216781847),(1610,864793391560163391),(1611,8855491103255029473344),(1612,1080992561953103972),(1613,8486367034861421453376),(1614,10920940896786378424337),(1615,9371810780636921716795),(1616,631421359645211193615417008303),(1617,12617996333166656446483),(1618,136903963369493),(1619,9150639029325103300719),(1620,12617996333166656397331),(1621,981897982089142466),(1622,9150512897751291936888),(1623,7600842277073078861864),(1624,119860459299015),(1625,14027440331),(1626,1121528813870317752),(1627,7261731582377901772452075353735226),(1628,13208332667674530603049),(1629,1558297154224087069),(1630,15772041379),(1631,15772082339),(1632,111225344864161332294426697),(1633,15168102547),(1634,13691838661),(1635,12961514535936590303646308439838212100),(1636,263406258423247665805147031770259453726347576322605060),(1637,1720444882952659003),(1638,1053947873505157184),(1639,2892097),(1640,1053962722549948575),(1641,139102919524500),(1642,120960708714644),(1643,188186532639440180123306893316),(1644,96718751334932021290401817),(1645,14832672962),(1646,1663173),(1647,11806208975237974138905),(1648,111225344855152482161369129),(1649,1720444884227596335),(1650,1657386792662138897),(1651,15680241429891399876688),(1652,15532653963203970785353),(1653,1080967826297438376),(1654,103668635911130597608833032),(1655,8486506695384983183510),(1656,103367843513966311968006217),(1657,9187325323305381281940),(1658,1616862092127297609),(1659,1148544913002586302),(1660,1121500773102272678),(1661,16980467932),(1662,37783101291024319775170601),(1663,855786745484386458),(1664,9371630605862884007959),(1665,767592345487589822659620749368),(1666,767592345487454656394670039081),(1667,31435871735624143372337174),(1668,103366442500249),(1669,1121502422705258644),(1670,13023694084103609974816),(1671,122608432717980),(1672,120960977592474),(1673,72542707243241762160746597),(1674,122608030015637),(1675,1720444884228071486),(1676,140202632290491),(1677,9408897926320587399322),(1678,9372022455321329320094),(1679,8670825501388973662362),(1680,118210654576788),(1681,13577312605488242303024),(1682,111225344864159680946511913),(1683,138555109081189),(1684,139100771614868),(1685,927843789497942074),(1686,71335294344902343740719266),(1687,66801195160903945496641682),(1688,121506840690840),(1689,139101174243485),(1690,927837191354384408),(1691,623993719630913892841420079276),(1692,851282594758877330),(1693,1121514517735686290),(1694,136903627653299),(1695,927841590474686518),(1696,140203236270255),(1697,140202632290463),(1698,140202162528415),(1699,8781695141208057569449),(1700,14093884489946221781047),(1701,139104395952315),(1702,103366643875993),(1703,130306960498860),(1704,136903963369668),(1705,990912328974459027),(1706,33249297426092078395891737),(1707,136904701575337),(1708,873801144262352950),(1709,1067465274155147428),(1710,13691756731),(1711,112162736898212),(1712,120410282213530),(1713,13355951676603929239626),(1714,139100973129898),(1715,136904768413865),(1716,136905372393641),(1717,7121289991998452154525),(1718,14765719705),(1719,34156213151731934791540761),(1720,7158196988744320671892),(1721,15235383493),(1722,1117012018962014355),(1723,990912328102273171),(1724,13577312605488510984265),(1725,8080520683831013228691),(1726,126459072594119),(1727,12986931216839937875993),(1728,38387453524891684802379814),(1729,1058467972988494019),(1730,1540287703718486089),(1731,103366643712148),(1732,89464679944441726964629529),(1733,38386604821519364293845017),(1734,1855534729429385248),(1735,1076460377775333538),(1736,1720444882751332407),(1737,136901949841574),(1738,1851575),(1739,16711868609),(1740,574474001000288147571924598946),(1741,76171513852930511562334263),(1742,819742003801809045),(1743,67103352950425747769720981),(1744,121508518387863),(1745,631421661544606689548570247354),(1746,1040456319767822376),(1747,130304477339796),(1748,9298154414233064259756),(1749,9372026958915654115383),(1750,15906480276),(1751,77076621914775524683792534),(1752,9408956492909435535480),(1753,1067456477726613652),(1754,1139522867857563796),(1755,118758061613209),(1756,12618036867212637823049),(1757,14832853164),(1758,8781695141206715383966),(1759,11437553318590417281059),(1760,7121285486749557342374),(1761,145655974592827369775372087065332959723524),(1762,139101912670395),(1763,539799590273130441112164728978),(1764,14362288214),(1765,140203236245679),(1766,14362320982),(1767,16913186902),(1768,16980517084),(1769,846777896962171043),(1770,11806425149670294888473),(1771,16980353213),(1772,2072812),(1773,864791194214801465),(1774,136904097587398),(1775,1121528264047001753),(1776,8670969634721742938284),(1777,9187546022779752521900),(1778,8523224525002509721750),(1779,9408924949568222904471),(1780,140203706032287),(1781,75263786650731685355159721),(1782,9408807860376494784662),(1783,54503459588658833623391765063663140905),(1784,9408879910273146044591),(1785,1080961229026295973),(1786,130306893430932),(1787,1040449724778561682),(1788,104465886994601),(1789,127005875314838),(1790,963883581633183830),(1791,8523364145386782736542),(1792,6653254344319295698215084533416006),(1793,77077839584549566758051999),(1794,72846562326909969168187560),(1795,113262651236535),(1796,869295344672063636),(1797,1144027566728003710),(1798,1148531167764930743),(1799,1085497266528575663),(1800,1040456322922242199),(1801,7121289991998452154522),(1802,8781690634858913095846),(1803,17046683769),(1804,1035894441795960905),(1805,15436062822),(1806,1040456320707346486),(1807,16711868599),(1808,14430011545),(1809,846777896626626708),(1810,1139528915574136985),(1811,14765711513),(1812,1148547113099706558),(1813,1540297599121809478),(1814,1053963273782206618),(1815,1121516718168187028),(1816,2064505),(1817,100616321048724),(1818,7600932352364161155197),(1819,108207716328610266646143040),(1820,9372026982006338330733),(1821,16913465464),(1822,15503605923),(1823,9335115471768190935195),(1824,16644751446),(1825,138552290951326),(1826,136353803960409),(1827,1117010363855863903),(1828,1080990361923018823),(1829,5152326321277028183776166408863832),(1830,76776087785534671074017404),(1831,14130714902957698392089),(1832,42207735519535436142505799547479703614),(1833,1144046261109653599),(1834,1035945570563047519),(1835,117656267817055),(1836,117656268021855),(1837,1144052858179518559),(1838,16107151472),(1839,94909827262544455701856282),(1840,112163139543204),(1841,38387342844427242545012777),(1842,17047683198),(1843,1053968765165625444),(1844,106115490005145),(1845,8855473085557985108026),(1846,2064632),(1847,102265185853589),(1848,869298094457897124),(1849,140202632274095),(1850,1144028117624897718),(1851,17047715966),(1852,8892393607403165802672),(1853,76473265944722269415891090),(1854,1148531167496429731),(1855,15975389310328653553689),(1856,1062978719843868847),(1857,115461787800176899405111358),(1858,115759333183037807350177833),(1859,138554573144173),(1860,1148531167496462499),(1861,108208159095515029616377980),(1862,1139516820946346132),(1863,108203030301612311140818985),(1864,864753257573392425),(1865,1004422027741290690),(1866,279806791444623298840421130265),(1867,623994323983120708369965580382),(1868,9371950410921632088210),(1869,122060556427461),(1870,14027440325),(1871,846774597823176852),(1872,16644522042),(1873,594281949503896132050710667358),(1874,16644808923),(1875,9298212981914779746415),(1876,117661570228421),(1877,7896044216645155479575),(1878,628931575259260165577765584990),(1879,76773873933015156930879582),(1880,100616656683156),(1881,918840439205150868),(1882,136903694672041),(1883,136903627563177),(1884,101167352021140),(1885,101167351889957),(1886,121507981590685),(1887,57732997076640522871013512),(1888,118761685794995),(1889,129207784456351),(1890,11474383756343522959385),(1891,14094276344897459830842),(1892,8855491097757337100342),(1893,113262516879511),(1894,1148538315999994054),(1895,1017932277471527099),(1896,75263712917810681210060958),(1897,8707921672961711890605),(1898,77077249234685017944711326),(1899,13222043835),(1900,1080992568865448047),(1901,4868357730335916866035050982391856),(1902,864746108264865847),(1903,140203907334319),(1904,5172611206760758483559141701304478),(1905,7600896323567142273179),(1906,16980476123),(1907,16644931803),(1908,8633941019887630368831),(1909,122060489138370),(1910,945862360974778408338099003516),(1911,626468390267088644109179068602),(1912,510089936098419493731738828946),(1913,115461049813299468111437930),(1914,103372455772009514413047896),(1915,990912328102264981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2223197,get4 s2223197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2223197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1abc06b85910069 0x2c4c4ab4ef989d6 0xc6c6984efb92ce 0x249a77ec3e707c6) (w 0x39ba77fc93f071a 0x3a6c71684cb0ad2 0x38b468a84ca9e03 0x7ec1614f039d36)) (q (w 0xa241f141fb857e 0x3c1e35a89309e0b 0x1702784c1ad0579 0x17a785c67f0396) (w 0x46c037421d843a 0x3c360d3819c8237 0x3c3e4a389e11261 0x3c4630682690c25))) (q (q (w 0x21aa789c3190581 0x25c01a4f158656 0x1b5a78bc591012f 0x3a4448c4f19991e) (w 0x25841c089369d23 0x258c67e89389e37 0x253c49089a9136e 0x24ac54b89329e3b)) (q (w 0x255c1c08d029e3f 0x4da790c943125a 0x8cc34741378276 0x2cc448042338d2e) (w 0x105c51f4f2392fe 0x159c5d44a3f8972 0xbaa792c5230a4e 0xc2415e4f2791ce)))) (q (q (q (w 0x326c4b04f298536 0x209e22788269937 0x3b1a41fc44f107d 0x2532763cefb0f3a) (w 0x5942924efb964a 0x3cb60b284ec9e57 0x24fa723ce47137d 0x5b47954f2f871a)) (q (w 0x25241c3895c9e57 0x327e64f89529e63 0x252a799c09d0069 0x3cc2612cc251df6) (w 0x3bee3708ee90caa 0x3cd64a0838712a9 0x31be6378b4d1dd9 0x326e6658c9b0db9))) (q (q (w 0x261c4dc87c912ed 0x129c21347c99356 0x2e925eececd17ba 0x1c5c5ab4ba58376) (w 0xe044994ecd8a4e 0x3a544a54eed92ba 0x25344a188f5124e 0x251a74ac9411292)) (q (w 0x6444354f378d6a 0xc3475c8f398d5e 0xbdc6c54f3b8536 0x2ea403b8e6e9b17) (w 0x260a79ecef71c5a 0xe5c4634f3f9c92 0x32dc35a8f419262 0x31be40f8c6f1696))))) (q (q (q (q (w 0x1b0265bccdd1ded 0x3b341be82bf098a 0x132a7a1c05b08fa 0x2f642924f459dee) (w 0x3c4c0fc83e91872 0x3d0c7a284c50a12 0x11f476685f70642 0x149666e840d00b6)) (q (w 0x1492113c2270c21 0x3952292cee70142 0x3b1c7798c1d0caa 0x1aec56b4bd998de) (w 0x33741be8f45098a 0xb02637c47d00ba 0xc7436084c51e72 0x11f476685f318de))) (q (q (w 0x31be66e840d00b6 0x149260ac0791829 0x372292cee718de 0x6644cd4c6f9e56) (w 0x1aec71e886a9cab 0x3b342f88f45098a 0x3374206805b08fa 0x14967728ee70a4a)) (q (w 0x1a163068f110d09 0x29941868f2b1de1 0x12e420b84b69dcb 0x260461a892c9dcf) (w 0x30d64bf891512ae 0x1494778c0511cd9 0x256c310895e9de7 0xa741af8e689e27)))) (q (q (q (w 0x3ce671e88309e57 0x14445f8ee11d2d 0x159c3578ee51062 0x35b4028829d17ba) (w 0x152438b84cb015e 0x3b8619086c097bb 0xe344634f438bee 0x10c2463c93112b6)) (q (w 0x13f44b889a51566 0x24ea218c9711206 0x1ad449189ab1cc6 0x2ffc4638c350862) (w 0x299473b8b8d0322 0x17cc05785c318de 0x33745ee88bf1e86 0x2842658eeb0a92))) (q (q (w 0x100c29280511ada 0x1fa427544319de6 0x30d62b084271dca 0x2f7461a843117dd) (w 0x33742068eeb1ac2 0x1494779829d0142 0x3ce426580af1ada 0x14414e84cb015e)) (q (w 0x64441844318a4a 0x337416086af1aee 0x3bcc21884c50d76 0x10c6292829d00a2) (w 0x36ec6ae8be10dcd 0xa74218847d098e 0xd42218c5250142 0x5f44804bdd844a)))))) (q (q (q (q (q (w 0x25741c6893297c3 0x31be6d58936986b 0x36ae4dc86451381 0x134e3e484d31d15) (w 0x24f44b383cf1215 0x26b449289791312 0x163415486ae8f93 0x129425485c09cc7)) (q (w 0x3b961b586d69d17 0x1b72779c11d06a1 0xaa45ee4f399db2 0x1ab428f8b5897bb) (w 0x2d6633186ec8a3f 0x122a7a3c3470c25 0x33d458b4f4999ea 0x33d64be896d1346))) (q (q (w 0x1c5c41f8f110019 0x257c55689349e97 0xbd417c89109e9b 0x2c9463749cd939a) (w 0xd22637c6e11e9a 0x3c2c2fc4f4f9aba 0x3bee77d86dc9ea3 0x39ea76ecedd128d)) (q (w 0x3bc473685270e2e 0x39ee21883f70022 0x195636e86551e99 0x308276bced70861) (w 0x29f435d8527026e 0x3d2c76b8f02826f 0x3bc621883f707f2 0x2f6673b8a6517b1)))) (q (q (q (w 0x15a437686710019 0x302c5ec8f4d8ace 0x170c77885090a06 0x3b5c09b85ed0be6) (w 0xfdc73d83f91e96 0x1b4405084310022 0xd2412e83e2826f 0x3bc635a896c84bb)) (q (w 0x3a8a71bce3712bd 0x2b5c2f88e4d0536 0x142435d80590d5e 0x3c0c6108d391c5e) (w 0x152429387171dee 0x3d4e254868295af 0x2b5a768c5031da1 0x2b5e1fc83f70022))) (q (q (w 0x39ea7aac31d0579 0xfdc1fc8f4b15ae 0x2b5e76b81370862 0x239c26982eb1d45) (w 0x1aec60586ed1b96 0x170c78084ef0a12 0x15a42b385490806 0x159c2b4800d0ac6)) (q (w 0x440508ed715ae 0xfdc1fc8f4b1cf6 0x34e209bc1370862 0x149c38b86af067e) (w 0xfdc29042eb8dae 0x1a0c53289c2867f 0xbac09b833e89a7 0x10c400883f707f2))))) (q (q (q (q (w 0xaa410d8350826f 0xcfe5c98b3285d7 0x32218cea5026d 0x2b5e2b385691b96) (w 0x39ee13482650b81 0x122c2c18be112b9 0x2e944aa4be189e2 0x2504489896f1256)) (q (w 0x2e4c7908be11d47 0x207c411875f1696 0xbbc73b8be19d8e 0x3f41f38f3b058a) (w 0x8ec2bb816d02c6 0x190434e821f047a 0x170c4ec89ef104e 0x17b42a4852b0142))) (q (q (w 0x17cc0218d73081a 0x14ec6dd84c70982 0x3c0609b843108fa 0x2f627abc29d19fd) (w 0x3d5c79d8c0714fa 0x147405085c31e02 0x103400885f30bda 0x14ec6dd84c70982)) (q (w 0x301e09b843108fa 0x29f406d8d0f1669 0x301c2b28c491e76 0x130429e84c71e9a) (w 0x17cc20680430022 0x10c409b847d0142 0x33fc1558bee966b 0x1492175c52505d6)))) (q (q (q (w 0x146c4ec8611043e 0x2841754c07826e 0x2662175c1370a3a 0x3934624c6b519ea) (w 0x170c60b8c071e03 0x301e09b8dbb166a 0x25dc4c38b331371 0x3b1c4118b931d5e)) (q (w 0x242c27885969e9b 0x268c4bc8967124a 0x3d367a689bb1312 0x5b40b180fd07ce) (w 0x87c11e82390aee 0x27644f788270c82 0x2cd42a4852b0142 0x10c1fc84c70982))) (q (q (w 0xbac2188c070be2 0x270a413c1371b76 0x17c44138f531e76 0xbac00983f9180e) (w 0x2cd421884c71b76 0x305409b847d198a 0x10c2175c1370a76 0x2cd409b84c11e86)) (q (w 0x209c56b840c904f 0xbac050813708fa 0xb7419180da85d7 0x39544b642dd8d82) (w 0x39744dc48279232 0x4416e86ae966b 0x33142068d7309d6 0x10c4175856508fa))))))) (q (q (q (q (q (q (w 0x2f8216ec1370982 0xbae4c389c10aa6 0x3abc35a8e570f91 0x29fc16282ef05d6) (w 0x2dc40ae83e701fa 0x1a7411e823b001a 0x3c4476986410cca 0x2842e189d913de)) (q (w 0x131c29e84c10a56 0x35cc206853b1b76 0x33146ee85f30086 0xb74294813708fa) (w 0x3d3a175c43119ba 0x1a76373829d0476 0x3a74343821517b1 0x2dc4090807700ea))) (q (q (w 0x170c29482eb0d3a 0x36ec263853d0142 0x442f98cdd0a76 0x11f46628ddd081a) (w 0x85621882dd026e 0x48403b86851e01 0x441fb83f90a52 0x14f42e18ed70a4a)) (q (w 0x33146ee82150a76 0x10c416e813708fa 0xbae0d682c0842b 0xb7405086ef0429) (w 0x25fc5a9892c842b 0x30a464f4525922a 0x3408e85288d0b 0x134e2f684d28d0f)))) (q (q (q (w 0x396c35a8e571345 0x8f411c83e71e9a 0x134c4ec89ef0c82 0x36ec2f6852b0142) (w 0x4c6628ddd0a76 0x3f403a80771ae6 0x1034008812102ba 0x3b5c5b884c70982)) (q (w 0x14f466e82dd0a52 0x17c4021813708fa 0x28437782150862 0x112c00640a185ba) (w 0x1c6c3aa828281fb 0x85667f8dba826f 0x132426780b30a15 0x113c332860c847b))) (q (q (w 0x3459380068507 0xb7641784ec800f 0x32b21f3c2a31ab1 0x85450044318012) (w 0x2dbc4dc44d3823e 0x111402f47559366 0x1f262918521022e 0x35ea4eccdbb099d)) (q (w 0xdac4fb4b6f8556 0x25dc20b898693ef 0x28262b38a0897b3 0x384a5f0cdbb0a45) (w 0x8fc1a44c078546 0x12e4673436186c2 0x276605a89d89853 0x2082066c0cd0069))))) (q (q (q (q (w 0x278449b4cad8fc2 0x31b434749e1929a 0x2bc2674ce7935e 0xbfc18088f09ab3) (w 0x384e70382e69af7 0x395648c8b531261 0xd6a035c23b00d5 0xbc2d2427984f2)) (q (w 0x87c02f435b8062 0x6e432e85a29d3b 0x214e2c788528373 0x3a72757c0b701d9) (w 0x45e1a58349022e 0x32ba243c4870b41 0x20c1eb4caf8012 0x357408b4e9d8102))) (q (q (w 0x36ec6f04117853a 0xecc1d884309bc3 0x134e15584d29daf 0x18e62c882a90c71) (w 0x22fa780cc8f0da9 0xfc21a48bf8892 0x3d0e0398454807f 0xd940d6829d0579)) (q (w 0x136152804c9e9b 0x3d3e18c81ad03fd 0x2e9c09d8e2d099d 0x2a0c5c886d114ae) (w 0x85c1a44b918a76 0x3d5e133834a9ea7 0x22fa648c16f1921 0x103c2d248bf8c56)))) (q (q (q (w 0x1a9c65986109eb3 0x4fc0a082be9967 0x3d6e6d38dba827f 0x358a7aec83b1bc1) (w 0x11440384f5f8fba 0x3d8e08f80729ec3 0x3d96132819303b9 0x279c2a087830da9)) (q (w 0x207c3af88ce9ecf 0x3dae77b84ce9ed3 0xda4647847f08ea 0x3db629d86d50da2) (w 0x1baa067c0cf0069 0x7f41624f6f8ac6 0x27620fec31f0206 0x2ddc5b749d980b2))) (q (q (w 0x11447a54b77823e 0x18e40384f4b8b1e 0x2e944984f71876e 0x14a27b9c91912b6) (w 0x158c0b5816705ba 0x3dd61de88ea85bb 0x1a7bbc3bb0dd9 0x2824377867105ba)) (q (w 0x2ba27bcc5631ede 0x39b2574cee3001a 0x6ac6dd4f7b9722 0x3df6267886b0582) (w 0x1e9210ac51d0429 0x36ba7bfc00b001a 0x379e15183b51bce 0xa0a7c0cba51271)))))) (q (q (q (q (q (w 0x113c7ae4283953e 0x148c73784ce9ebb 0x133c0b38e6e9f07 0x11cc2944f858a46) (w 0xee4269806e9f0f 0x2e945028cb889a7 0x26a27c5c4171f13 0x3a6c7c14f819f02)) (q (w 0xeb41d788ea9d37 0x3ace18c8eb29f1b 0x3e3e18c81a90589 0x240058d130f49) (w 0x251c1ac895a9a27 0x21ee227887a9f23 0x3dd6377826f1ee9 0xb0a253c4a71b45))) (q (q (w 0x1d43404da38496 0x6b47944f9380ee 0x3e5e09d805e9f2b 0x4422581210a51) (w 0x1dc4f2412180ee 0x3e665e486d693cb 0x3e6e4bf86431305 0x3e0a7cecf7b0be9)) (q (w 0x5f44814f9f8a76 0x24d45d2891c9f43 0x247a7d1c9a512be 0x3e964b08937174a) (w 0x2cac49f4fa7934e 0x10c27d4c94d121e 0x1faa7d5c3ad075e 0x46c29147db8fb6)))) (q (q (q (w 0x3684294411b9b06 0x129c4774da18a42 0x2f12253c6eb0dde 0x122c7514bc58a76) (w 0x3e8c5098f729f5b 0x1f443ec87dd0eca 0x25947c5893a9ee7 0x3e2e4a889771246)) (q (w 0x3eb63af8b4b1f59 0x1ad44a38f731ca9 0x1ad44d54e559f16 0x3dcc2924faf9332) (w 0x3ebc72a8943130e 0xebc0b38529086e 0x14e429e8ae9077a 0x19c434d80a11f0a))) (q (q (w 0x3de450486eb0c82 0x3e742f985c30dde 0x395673389a28d37 0x399e273882f1b41) (w 0x2f7a7b9c01101b5 0x140c72b8b17169a 0x266c4a38f4114fe 0x17cc34d86b51346)) (q (w 0x24ea7a0c5c31f3a 0x1f643b28c6314fe 0x2dc20782ef162a 0x140c50d8ddd0d82) (w 0x13c45074fb19382 0x396c4c38fb3882e 0x26cc4bb8ea71f62 0x170c7a089511382))))) (q (q (q (q (w 0x1a6e7d7869b1f3a 0x1abc03d858f012d 0xc34608829b1e76 0x399e73384e89e83) (w 0x2d3655d8b4d1971 0x362a733c5031ccd 0x314c49888ff072e 0x24644be84171e82)) (q (w 0x17cc35a896d128e 0x362e7ce869b1cce 0x2cc191850901fd 0x3ec653b8ba481ff) (w 0x395c7568f4101fd 0x10c7338d8b0d6a 0x1a6c7ce8ab10be6 0x3d045a6893a9b17))) (q (q (w 0x399c4c384171246 0x17cc6c5895112ee 0x2ac473b869b1f3a 0x3ae234dcfaf0d36) (w 0x3dfa5a6c19f014a 0x2c9c50f4d8b8012 0xb0a756c3bd11ce 0x21aa7bfc2410486)) (q (w 0x1a6c2fb4fb5812e 0x2b2413780069f6f 0x1bbc25386eb05ba 0x3a144f040078d36) (w 0xb764d7891f126e 0x2bc6dd81ad1d71 0x303477588311ab2 0xa6c1868c111e82)))) (q (q (q (w 0x387c35a8cf4894f 0x278470f8e4c93c3 0x3ab2253c4a70b86 0x1bbc3758ae70cf2) (w 0x38346d08a6493c3 0xa6c357812107fe 0xef405980dc9d0b 0x64450f8cf91d72)) (q (w 0x27647428593032e 0x278431b8b410142 0x1a6c25380070d5e 0x129e14d8f9d061a) (w 0x26d24f0cc111061 0x268a67cced90c86 0x27944774e859e1e 0x10aa756c6ef0dd6))) (q (q (w 0x36ea090c8530242 0x356415080af05d6 0x276409089e105d7 0x27867ce8e670642) (w 0x102c31f84c71b4d 0x337477580a10a42 0xc8434d89e11e1f 0x1ad472649e19f3a)) (q (w 0x170c4f08e6719ea 0x27867ce8fb70d36 0x276417581211061 0x3e746088321000e) (w 0xdc426182c4800f 0x1c457441218d82 0x3ab2175c06f00e6 0x14e46dd81ad0242)))))))) (q (q (q (q (q (q (q (w 0x3e741908f0f000e 0x1a6c2538fb713c2 0x4867c286ee800f 0xc844f08f0f000e) (w 0x1e7ce869b1f6e 0x129e5a58fad0a49 0x268a34dc4810c7d 0x27024f0c99d0c96)) (q (w 0x1e9267ac9b90c96 0x28146814f0f8012 0x1c7d745258a4a 0x22e30c808a800f) (w 0x1a16eced905b9 0x175c48c40079756 0x2494631890c9a07 0x2bf61798afc9f5b))) (q (q (w 0x2bf27dbc30d0d7d 0xe044794fb994ee 0x27943794fbb91ee 0x2e7413e8cd69f7b) (w 0x3f0630b868e9f7f 0x260c48a85d10a49 0x1744489452592fe 0x173c48f4fc392e6)) (q (w 0x12f27e1cfc30bae 0x269a24ec6ab093a 0x1b0a16ec9bb05ba 0x11d431d4fc58a0e) (w 0x3c8e79189329f8f 0x168a7e2c3231f89 0x6fc2d14fc98386 0xeec14c41bf8c9e)))) (q (q (q (w 0xf627e5c04d038a 0x1bd27e6c0810106 0x1c4c37b89db037e 0x353e1258d4e837f) (w 0x3a4a655c3f71955 0xc1c7464e93894a 0x3f3e29d84c89d1b 0x35aa342c32d0d09)) (q (w 0x13c46dc4d6b8536 0x2c662c68b189b73 0x3b526f1c24b1bc5 0x212c6c14ed582de) (w 0x33e62ce8cf89097 0x3dc27a7c28d1e9d 0xcb44714f718cf6 0x238e0098d98865b))) (q (q (w 0x3cf225ac5db0969 0x17434e4d99898e 0x6e62e581b88d3b 0x2fb2689c00d1a25) (w 0x1746da4bed853a 0x18a636786289b6b 0x652367c07517e1 0x19fc65041958b1a)) (q (w 0x328600c8cd697e3 0x97266bceef1f9d 0x20c09b425d8742 0x3bbe14f8e3c826f) (w 0x2a9a2f0c5e1024d 0x1b647634aa789e2 0x31be36c8c6e9d8f 0x3efa781cf030991))))) (q (q (q (q (w 0x11d46584f3d8032 0x1dd413386151d02 0x1bac2b687010b82 0x3dbc2c48769151e) (w 0xd9c6b54cb18ce6 0x35ae6a78de286cf 0x389267cc68919f1 0x163c1e44de3863e)) (q (w 0x38962e88e8e8793 0x2f9a740c5c90915 0x5bc36746298c52 0x2f9e1dd8bf08d9f) (w 0x335a5f8c0811941 0x13f42cb4ca18a76 0x178600785e08b2f 0x1ec266bc6d91d05))) (q (q (w 0x3a0e004800d0016 0x24f2747c3ad1dbd 0x2a127dfc90b1662 0x3cdc4a84a85875a) (w 0x1aa43ea86a29fa3 0x2f443e78b528d47 0x3e2c4c347d58b8a 0x3f4e1dd8ede9f17)) (q (w 0x3f56593865f143d 0x2d1457e4fd79fa6 0x23fc4988fd99662 0x244471289289fb7) (w 0x2bf43ad88569fbb 0x24ea3adc17d05e6 0x1ad44ad48579e0e 0x240068e349fbf)))) (q (q (q (w 0xb9c58882ec9c6b 0x114430a4b118546 0x19ec1118f710b1e 0x3f8622886869ee3) (w 0x3f8e1db83b90f21 0x1d42b48fe109a5 0xee40068f0e89a7 0x134a787c3b71d12)) (q (w 0x346a269c11d17ba 0x346e7b882ab023e 0x3dc678784d31b16 0x23ac7f2c3b909a5) (w 0x1b444fb86d29fcf 0x3fa613b869093ef 0x12e401385cf16f5 0xa8c59040278c86))) (q (q (w 0x3fb60bb85849fd7 0x1bf20bcc1790b05 0x54c2c24fef8182 0x95612a868d13b6) (w 0x1a36348881907b1 0x15a47f8c3b90ddd 0x2ef45048d351fe7 0x105c60c4ff5920a)) (q (w 0x106620c85a09833 0x3fde25c8c4f0d2d 0xe261c4827707ad 0x1e427fcccff0451) (w 0x3fee68d860309a6 0x2c9c69f83e7173d 0x1f321f3c65f001a 0x134e68d860309a6)))))) (q (q (q (q (q (w 0xb525cfc5cf1a45 0x1f3c5954a7794ee 0x3ff620b8cb89a47 0x35727ffc02712a9) (w 0x91c5b750018892 0x31425b7c06b035e 0x24ea801c6670446 0x26844e0892316ba)) (q (w 0x14a2802c9ab12ca 0x2dde08f8b772002 0x4741a788bf1ab9 0x400c62886650016) (w 0x22fe14e8591044a 0x1f52628c3b50099 0x26cc49d89230c86 0x3a9c802500192ca))) (q (q (w 0x3fcc6fe50039382 0x18a2802cbbd1412 0xd8c2cc853f1bd6 0x27845894363874a) (w 0x2ff403545999346 0xf8c0a081828c53 0x1c0417449e187d2 0x27de7b389f697fb)) (q (w 0x1d826f5c7e90a51 0x2a1c5ef4f6793ea 0x186449b4a878b0a 0x2c72803c931126a) (w 0x1af258ec2a30762 0x165c48e50098bee 0x402e4d789711206 0x307e2948c1f0a45)))) (q (q (q (w 0x269c48d85e912dd 0x197c14c4fc39f86 0x2504692890ea01b 0x40461c88c42a01f) (w 0x3cbe1688c631e5d 0x249a809c5f71f89 0x24fc487894716ba 0x3e9e7d3894c96bb)) (q (w 0x37aa762cec51749 0x37ae27384e9105e 0x30d632a8c350dc1 0x32f280ac6b511fd) (w 0x3f7c4b24cbd8552 0x1a841318294a02f 0x3d5c1a750198d56 0x2405182b91eaf))) (q (q (w 0x47c5bb85651856 0xa743578cbd0072 0x248c5d2893a96ef 0x3072615c95112ca) (w 0x2704615901b969e 0xc5c5fe8c72a03b 0xc945eb4bfd81a6 0xe401a84ec97af)) (q (w 0x226446a871ca03f 0x237438e502190aa 0x278242ec85d1142 0x3f82145c28b074e) (w 0x24ea46ec07500ee 0x25dc4848923079e 0x81a1e7c9871356 0x1c0417349e18082))))) (q (q (q (q (w 0x3fae15183151fd6 0x2542782c3251e09 0x1f2403850238d6a 0x85e5008221042e) (w 0xa5411c82430691 0x1f2668189988487 0x26644988ffd1231 0x25b2681c97d12da)) (q (w 0x2caa3e4cacb0f92 0x40544844acb8ba2 0x2c7618a8b1c9ffb 0x3fae58e8b271fd5) (w 0x32bc00a86230fa9 0x362c00487cd11d6 0x3a247f183e7001a 0x16f2311c3b9076e))) (q (q (w 0x16e2812c425006e 0x409224fc4a3093e 0x28562f88425142a 0x40962de88e70b71) (w 0x36f25fdc31517f5 0x16ec0e881931de6 0x162c2c6901e83a3 0x277e20f89de9de7)) (q (w 0x47481283fb0071 0x16f2813c5210a46 0x20c2814c0370072 0x1b7a815c58b0b1a) (w 0x16ea2fec5fd195a 0x32b681287011422 0xd3a5c7cf87171d 0x2e3c5004f878436)))) (q (q (q (w 0x32644d14b8f823e 0x25cc3228970a05b 0x98c12f85baa05f 0x3fe67fc83508b77) (w 0x3fe256ecadd0015 0x40c603a806f0556 0x16e2819c5ed1451 0x31f281ac67d083e)) (q (w 0x4fc0c25037876e 0x40ee546800aa073 0x2c744867f03a1 0x372a0e8c58d0552) (w 0x19fc4614e89876e 0x40f6009800b084a 0x248c4bb85971211 0x402c4af503f92ca))) (q (q (w 0x410e3348dbca083 0x1a0a822c2cf126d 0x1c481485bf0b12 0x185201bc039006e) (w 0xfec81246838cee 0x17a4487449f893e 0x4092823c941129a 0x19d443d5049884a)) (q (w 0x19de33b8d4690f7 0x164a6a1c5691a85 0x412e0068d478016 0x32e2821c5ed2085) (w 0x6ec17b80bf0112 0xc445ad504d882e 0x41343fc4b5b8756 0x202482187cd16b6))))))) (q (q (q (q (q (q (w 0x3a0c69a80391da2 0x32bc593800d0012 0x28247478bd70016 0x28a2827cd4318a6) (w 0x414e82790518bee 0x1bbc1f481411871 0xc941d68f050512 0x2fc2a48b4887d3)) (q (w 0x3a0c00a87b70dd6 0x1f343408d3f1bfa 0x140c1f4800d1a6a 0x314c82983250d82) (w 0x3c9a782d04f1a86 0xc442b186ed1816 0x3c9e6a18ac70756 0x306627a85d11831))) (q (q (w 0x34ec404904d1d05 0x34fc6298d35001a 0x2dee5bd848aa0a7 0x112466e89d900bd) (w 0x1bb41d28c331e9e 0x3a0c25c8b7b0c82 0xc9435f8d130b86 0x414c32f80330f36)) (q (w 0x23ac69d80151012 0x315c542800d0f9a 0x350c6298f271e0a 0x2e2a5bdc6af209e) (w 0x159c039844b1a32 0x282225cd4316f6 0x1f042254b7b8c6e 0x128c5c5444b8ae6)))) (q (q (q (w 0x163c4184b8b8dd6 0x20c62258c570b22 0x41421b1c363185d 0x350c629904b07d2) (w 0xfa6418844b209e 0xfa42b38d191715 0x2a145a043e99a86 0xfa42258d430012)) (q (w 0x112e826890887d3 0x159c68c80071451 0x350c72143e987d2 0xd8e1f48d4106c6) (w 0xd8c418c5671519 0x3ffc4ab436387d2 0x3c9426743e992ba 0x30be5a087c09717))) (q (q (w 0x158c6a1c5491d2d 0x158c7b68d429d2f 0x158c6058a650dde 0x30be1378c2f0dde) (w 0x30bc6a1c50914e9 0xeec5d58e96985f 0x1bac3768d43076e 0x4040504c2f985e)) (q (w 0x3c167c589aa9d2f 0x1c422a837d1801 0x133c77b86bb07fe 0x2d0c4994f258992) (w 0x1c2c480895d1292 0x3c9e4088817094e 0x3e2e36686b51f21 0x2d2c681c6b51a05))))) (q (q (q (q (w 0x383c30b8f8b1022 0x383e2958539097a 0x3c145a08e971e4a 0x24a25a0cb910be6) (w 0x255c4aa8911209a 0x3c12792c95d11ee 0x3bda707cb911c1e 0x28425e84cf08de)) (q (w 0x25f2237c6a30d4e 0x23fc49889470eb6 0x2e2c05286b50d4f 0x13bc237863d16ae) (w 0x1abc7928e0f1e06 0x17cc78280751682 0x3dbc76f82610d46 0x2e445de8fd30ce2))) (q (q (w 0x11be6a18363185e 0x1bac3768569077d 0x34fc8268cae9683 0x1f3469a8e831bfa) (w 0x9c436483d296af 0x3c947c586170d56 0x3ebc79384a70ef6 0xbbc2958539097a)) (q (w 0xdfc66886bf1f0a 0x2d5c2b486ef000e 0x19045c887c91e0a 0x291c1b1846f1682) (w 0x41345238cae894f 0x40147fa87cd1d06 0x11bc2538ff307ce 0xef47eb44a78d12)))) (q (q (q (w 0x105c2eb8a0e8d57 0x3a0c6fe8caf09ee 0x15a432087cd1a6a 0x1aac37786ed0a92) (w 0x350c23784a71ad2 0x287c1df44a79ef2 0x1aae1b18b270e02 0x34d405f8b490f61)) (q (w 0x34004800b002a 0x1aac6a183e70f9a 0x240058dfd0f6e 0x3dbc2a48569001a) (w 0x129c34086eb0dda 0x1f3c692446f88de 0x3ab40038fb6894f 0x11bc2b383631412))) (q (q (w 0x24dc826891e8d57 0x1f5448947cf804e 0x2d264b9892b12da 0x2bb448287cf135d) (w 0xfa44af47cf9692 0x1f3c6e643e992c2 0x40044d047cf9f86 0x3a1c1f487cf1372)) (q (w 0x1f3e5e28ddf1f5e 0xb6a5a4c3211e99 0x2d243e74b578a12 0x14846dd86ab076a) (w 0x284432084a31da2 0x159c50486ef0dd6 0xd8c237807700f2 0x3374080861488df)))))) (q (q (q (q (q (w 0x32cc54f89d90d57 0xd8c5a0826704c2 0x11bc33186ed1412 0x1f3c1dd8e428f9f) (w 0x2ac42b48a091722 0x1f3e23786630dda 0x32bc07f904d1a69 0x40141f38e830f9a)) (q (w 0x10c3e78bbd1bce 0x2ac42b48f791412 0x368a3e7ca4708de 0x130c30886ad0492) (w 0x2d066dd851b10ee 0x30be4298d5900e1 0x334666e86ab0c21 0xefc1338b41185e))) (q (q (w 0x30441b185690dd2 0x59c26183c88dd3 0xefc5d08f851d86 0x1bac425867b1dd6) (w 0xd8c2fb86bd0dd2 0x279421587cf08de 0x33f400a43c986c6 0x32bc0068d2b1a7e)) (q (w 0x23ac3c887cd0012 0x1bb430185690cf6 0x158c7334b418dde 0x30441e48b40985f) (w 0xd8c3e78c2f08de 0x29dc1eb43c99756 0x2fc00a827f0376 0x246578a4302fa)))) (q (q (q (w 0xf9c69a8dfd0f9a 0xdfc2b185671fc6 0x190433c862294ef 0x188c53b86ea8c47) (w 0x52311cd1b1fe6 0x32bc7b88d130faa 0x19041f388eb0012 0x1bb43018ffb09a6)) (q (w 0xa746068ddf0c46 0x27dc7f987cf06c6 0x11bc1e48cbd1a36 0x521e4c46f1e82) (w 0x37f47418d1315da 0x23ac3e68009001a 0x1ba437686410cf6 0x1c2b385690856))) (q (q (w 0xc8458f86c10b86 0xf243e7846f1822 0x1612311cc2f1756 0x12e461f86e99706) (w 0x5427a817d082e 0x2469a8dfd1d06 0x3b547f183e70f9a 0xf9e2a485630ace)) (q (w 0xd8c1f38b491bc1 0x3fcc1e48b570f9e 0xf9e2378cbd1a36 0x12e467487bd0b09) (w 0x13f46fe80150b9e 0x34d4741800d02fa 0x15242b186410012 0x1bb43018ffb09a6))))) (q (q (q (q (w 0x346c65e83e70dde 0x1f3c23783631fe6 0x390a1f3c3c916ae 0x1afc00385670ad2) (w 0x2eac3118ae7062a 0xf2623783c907ce 0x25341f3cfb91685 0x11be48289371306)) (q (w 0x1b0a269c61b07d1 0x142419189d50142 0x35b405983231eb6 0x173c57646038a12) (w 0x14a42c78f628c47 0x159c33c844f1eba 0x23ae1fa8eea8f9f 0x27562b385690019))) (q (q (w 0x27de48a8b331225 0xb9c6f8815b1ff1 0xed45cc82a30b1a 0xef41708f7494ef) (w 0x2eac3758e0d1cfa 0xb861e488310dde 0x38f214cc1cd0531 0x2c1c1704aed854a)) (q (w 0xeec6e542e18792 0x2d062cb8014960f 0x32bc7418d8b0012 0x2c1c4ea8d350f22) (w 0x159c2a485f10bda 0xd8c17086bf0ad2 0xf243018a7715da 0x2b9c61942e1861a)))) (q (q (q (w 0x330c5cc887f08a2 0xb842c4867313f6 0x40aa170c3c915da 0x2e8c7e78b8d10ea) (w 0x17c435f4a778792 0x3ba5a4c3c9160f 0x2fc30c8699147a 0xbc405284b9007a)) (q (w 0x1eac40087a504fe 0x3df400a87b11012 0x162c2498da51c3a 0x2b345c68875053a) (w 0x13bc1e48e6306c6 0xb843018a771692 0x1ec61e48b510f57 0x20262df858b1d25))) (q (q (w 0x1e446578b411d05 0x15244ea8d8b1a6a 0x410a51ec5690ace 0x159c2b487ab177a) (w 0x26e23d5c3c90f62 0x5ec62147b188de 0x316c2c1857f02ee 0x1cd43c78b930036)) (q (w 0x20467c58811102a 0x204453bd03f1341 0x3a1c56687b11486 0x14ac6dd822d202e) (w 0x9ac2e083fb0a4e 0x13bc17083631b96 0xf242c5867f049e 0x308451e80711eda))))))))) (q (q (q (q (q (q (q (q (w 0x15243d589d910ea 0x159c2b48b07207a 0x93e1b183c90c06 0x2c2449581331281) (w 0x2e4c38589f704fe 0x204c40a881713ea 0xcfc4aa47b19f16 0x3e2c3d8881512ae)) (q (w 0x11bc4b0433f94ee 0x14ac19f846f9372 0x93c7e784c91d0e 0x15243d582e1159a) (w 0xd8c1e48603160e 0x1ec633f86ea849f 0x19f47de481195d2 0x14f429c881090eb))) (q (q (w 0xf2417088751f06 0x3ee46ea481186c6 0x254448489d98702 0x27de49d89871246) (w 0x2cac6738a131231 0x3e2c40989f50fc2 0x1f6c6b147e1959a 0x26cc4d08b2b1427)) (q (w 0x14a421b87e11246 0x1bbc37581670c82 0x14ec743846f202e 0xd8c17086030a56) (w 0x2bfc1278811159a 0x1eac09087ab0792 0x93e1e48aff049e 0x24ac47c8b431281)))) (q (q (q (w 0x1f860be88fe8f57 0x12e434785870bb6 0x176c58547ab8f56 0x1c2c3d5895b12aa) (w 0x205440b89f51726 0x1a3a3d5cf8b1026 0x12e42ed8afd1ece 0x25dc4d089511212)) (q (w 0x20464b2893b130e 0x93e1e48b07049d 0x28f41db8ad700e1 0x33741b184c11aee) (w 0x138c58383c91cc6 0x1b0426085091cc6 0x204e12783c915fe 0x204c35f8bab16f5))) (q (q (w 0x93e12783c915fe 0x1b9c1b2823b069d 0x2eec6de4813853a 0x241908a3c902b) (w 0x142435d88150cfe 0x159c1e48e6306c6 0x3d5c51e48178ad2 0x28f615880af06ca)) (q (w 0x28f256bc2ab0429 0xf2473183630642 0x132428e8dbb099a 0x147612788170c06) (w 0x20c47f98bc51c85 0x147628e83c9206e 0x17b43348ff31029 0x14761e4851d1412))))) (q (q (q (q (w 0x32b23d5c7ab1021 0x15a41df826b1012 0x202641886eb0dda 0x1e4469a875b1a55) (w 0x482408cd3f1bfa 0x133c05288110ad2 0x190433f87ab0a56 0x2eac743846f1012)) (q (w 0x13bc28486bb1062 0x93c17083c906c6 0x2b3419f41218a3a 0x1524190846f1d0e) (w 0x147412782e106c6 0x484264852b1f9e 0x38f42c582ea867f 0xcfc15880af0d5e))) (q (q (w 0x227c28e824f0792 0x4842648539099a 0x202435e41218c06 0x484175c5ed0cd2) (w 0xb841e483630a3a 0x205433f8e428243 0x1aec4188ff30006 0xcfe1e48121049e)) (q (w 0x35cc31b80a12049 0x18da28ec5390a76 0x1af2001c0a10006 0x1eae0908003067e) (w 0x1a1e2c590350d0d 0xf2419f8a810f55 0x3b8c33f8808867f 0x35cc7168f4500b6)))) (q (q (q (w 0x15a475490250a3a 0xb841e483630ace 0x484001833f19ba 0x1abc19088e28f57) (w 0x1eac4758eeb0b16 0x93c17083c90006 0xd8c19f82eb0242 0x4122001c2e10792)) (q (w 0x3f82090c5670ad2 0xaac3e7887f13aa 0x19cc2c48cbd1a36 0xbae1e4824f93f6) (w 0x133c77b809b1ec1 0x15a443b903d0eea 0x27ec33985890ace 0x26e00182eb0792))) (q (q (w 0x16e40ca826b1385 0x21d442584251176 0xcfe33985891c52 0x3aa473d86ab0c1d) (w 0x159c2b4809b0eea 0x162433982eb067e 0xf241b182e10006 0xbac5c78bbe8007)) (q (w 0x108421185031cc6 0x26e1e485631bba 0x115460f805b16e1 0x3b044fd42e19b42) (w 0x108c210809b05c2 0x158c2818a1b1bba 0x362a001c3c90006 0xb865d7809b8d66)))))) (q (q (q (q (q (w 0x8f2175c9d312c5 0xc736433f8a76 0x267c31089bc86c7 0xcfc1b143c99362) (w 0x1b44736433f8006 0x3aa481281010a3a 0xcfc00185670ad2 0x3bac66e868688ab)) (q (w 0x47c6b0451da06e 0x36f46028d7300e2 0x2b747548669204a 0x14742b3856908aa) (w 0xb8219fc33f19ba 0xc2b485671d12 0x47414e8ff885c3 0x162c4ef800d0772))) (q (q (w 0x115617090370026 0x38fa28ec2a90569 0x16ac7a186f308ea 0x39b428e86af0b1a) (w 0xcfc29085231402 0x1154752800305c2 0x2c8c31b44558006 0xcfc22a80a119ba)) (q (w 0x352c1b142e185c2 0x3b5452c433f85c2 0xedc56b807088ab 0xcfc29d84551c86) (w 0xb842b38569207a 0x162c4ef800c867f 0xb8419f8b5088ab 0x362c359843085c3)))) (q (q (q (w 0x159c2b48774867f 0x93e12782e08a3b 0xfd41fd8ef70ee5 0xc6508f511d26) (w 0xfec7b542e1849e 0x18dc78580a1084a 0xb8400185670bf2 0x35d426740a1849e)) (q (w 0x162c74b8f0300e2 0x40f412780030142 0x26a050c5670ad2 0xc5d785670ad2) (w 0x1ef2050c0a10137 0x261c4bb8b6d16f2 0x3a9405042e19372 0xfd47b540a18006))) (q (q (w 0x93c0909025093e 0x48605085690ace 0x255449580571225 0x1a643598e90893f) (w 0x82c11a818a8c1f 0x1ed430786f50096 0x104409885370f66 0x127c5b684b91072)) (q (w 0x2af411789f518b6 0x62c78d90448317 0x299c5c9870b1c82 0x1fec402880713d6) (w 0x2b344e486b91006 0x206402b418b9d42 0x258c25c8619173a 0x26dc4cf89211272))))) (q (q (q (q (w 0x3a840c589751362 0x343c1a980fb05de 0x29ec08a84590dae 0x2b340718403081a) (w 0x7543b98b8b0086 0x23c05681b10396 0x19fc0388d410b7e 0x15a481e85490a1a)) (q (w 0x4842c584250142 0x328428586c70ace 0x26c7368003049e 0x15e0018ea50006) (w 0x15c04dcb9106c5 0x148466e823c80af 0x15e00180570143 0x268208acf850de5))) (q (q (w 0x4864dc89b31ac6 0x15e0018ea500ad 0x1da20c5c5e512d9 0x72e2c4868304ce) (w 0x109445d87010ed1 0x15a428e81cb08a2 0x15c33985890ace 0x15e02b86730dd6)) (q (w 0x47407e903b203d 0x148c29090371402 0x158c08a40fd8ac6 0x16c47968e9a822b) (w 0x148c66e80fd022a 0x3a9402b85630a42 0x4740e840fd8006 0x3bcc7528523204e)))) (q (q (q (w 0xc7b7867d171e 0x3f602b80fd0ac6 0x108401c8ef30ae5 0x3e0c0b28d531492) (w 0x148c07e852119ba 0xd8a07ec0570ac6 0x2e6a07ec0fd0a76 0x15e07e80570ac6)) (q (w 0xedc78786b3175d 0x27546a340fd8ace 0x8f208ac5690ace 0x35920e5c0030ac6) (w 0x72c1fc85930442 0x15c07e8b8d022a 0x3a940018e6d0006 0x3e6461040fd8006))) (q (q (w 0x38b47368b671a72 0x15a402b80030396 0x3f60018ea501fa 0x261c4bb841705c1) (w 0x26c07e41159356 0x3f60bb8c4e8137 0x3e0c1db82171ac9 0x26c2908ba900ea)) (q (w 0x2820e5ce3100f2 0x1baa050c0030136 0x13b40b28b270946 0x148441785230142) (w 0x2860e580570136 0x72e2e385d312d9 0x26044b88e811335 0xa3c0d6820683a3))))))) (q (q (q (q (q (q (w 0x28429d8e3083ab 0x38ec04d8bc48143 0x269204dc0a10006 0x6b410040a183a2) (w 0x82e359899883a3 0x26744b68a3f12f9 0x100c4e3820b0d66 0x272402b8549047a)) (q (w 0x14ec10bc0030ac6 0x14ac35881148443 0x152402b8221042e 0x45600185631392) (w 0x2c403889e70439 0x3bdc2858449015a 0x14ec3b98fcf10a6 0x353c5b487e6815b))) (q (q (w 0x21dc10c81ad0b22 0x3c7411e8dbb0a36 0x214c05689bd15ce 0x12e4559842f0806) (w 0x346c33d84170b9e 0x2ebc4d48985136e 0x152404d811512ea 0x272402b85670856)) (q (w 0xc7bd80030ac6 0x2b462b8e6c815b 0x3baa056c0030136 0x45629d8f9f1b06) (w 0x85e29d86311dc9 0x8764a18e81128d 0x148c21381651475 0x28643e742219b06)))) (q (q (q (w 0x452117c679089e 0x3f9a08dc53b0236 0x378468d822f042e 0x38c210bc0ad0136) (w 0x1ac410b8c110236 0x250208dc0ad0136 0x3f942184217843a 0x26c0018d1b045e)) (q (w 0x454693421d8236 0x267c10e80ad0136 0x8f208ac0030236 0x26c6c182211dd6) (w 0xc08a8077015a 0xe0018ea500ae 0x15e23384610afd 0x26e78c8c8f1b65))) (q (q (w 0x1bca056c3b71ea5 0x256a08acf9302ce 0x16844d5411b8d4e 0x8866a78db2843b) (w 0x2464748883712b5 0xbb2117c99d11fe 0x73e1dd81cf054a 0x161211ac229116d)) (q (w 0x12e42098b0901fa 0x93e622895a81fb 0x72e0e58e1912dd 0xa3e2c485f10ced) (w 0x1c4a170c4250b81 0xd541e9436386aa 0xd5674e8c4f0e26 0x272a212ccc11fed))))) (q (q (q (q (w 0x17640c5442785ea 0x177c4b9418b95b6 0x10ae0c589b7133a 0x10c660187431241) (w 0x24c2230c17d11f1 0x19241cd44679dba 0x2cac3ed8a168737 0x127e30c86490422)) (q (w 0x146e13e861f0d21 0x21aa28ec12f186d 0x6340ee45378b1a 0x158e3278fc883bb) (w 0x25744b78d251235 0x15a608e8c1e8acf 0x2eca253c4a716a5 0x20646ea45d39c06))) (q (q (w 0x177e2f88b1e8bb3 0xd6409980550d99 0x244418188f680ab 0x2400587b68267) (w 0xed4377460f801a 0x1a1e17989068c63 0x2672353cf6d1cd9 0xec21a47438d66)) (q (w 0x10d66b688868077 0xb4202bc0570811 0x25120a8c15302a2 0x162c3e141538006) (w 0x10260578b8d1cc6 0x357c05a824900bd 0x2d4a3bac29d057e 0x1eae17881bb141a)))) (q (q (q (w 0xc8c2848db70205 0xc746204103816a 0x9cc1c18cde8f67 0xdc4711805e84e7) (w 0x26a44f889b08707 0xc2bb47b5936e 0x1ad44c545718ae2 0x1ede35684008aef)) (q (w 0x3a123e1c16d0ae1 0x14c40bc47cfa05a 0x14246808ace82f3 0x1f9e7ec893c8fb7) (w 0x20263c68a671b71 0x21ba312c62517f1 0x1032408c0bf09ea 0x36c26580110a86))) (q (q (w 0x2aa46ee48159b3a 0x286a40bc07702da 0x140c770483199de 0x20c628188309073) (w 0x3e1a425cf0900bd 0x14ac6a848758552 0x251c405894890ef 0x205c6ce487f929a)) (q (w 0x139c0b6881491d7 0x31fc797481589d6 0x29043bd875f183a 0x153c49749c38eee) (w 0x5040ae81849397 0x12c24a82328283 0x5763c287890e36 0x12564e08cf50db9)))))) (q (q (q (q (q (w 0x35c23c2c5f31489 0xd643664789898a 0x23ec59b895693ab 0x2654310898e93bf) (w 0x309c4e049f19316 0x283661d893a9413 0x1a1664f86851dfd 0xe251dc32315fd)) (q (w 0x32142c48c110f82 0x16ec14a4a3d8bda 0x406423b849d1ae6 0x16ee29584ce88ef) (w 0x11dc02e8f7f0939 0x12761fa833888ef 0x11dc53d81010026 0x1afc15c82ad0b76))) (q (q (w 0xce2156c5ed1452 0x63412082490932 0x20ca23bcc5f167e 0x2bc3f98bef1e86) (w 0x6bc02e840d099e 0x14ac23b85890b1a 0x133c15b86ae88ef 0x4c2c5833907ea)) (q (w 0x17b42958dd108ee 0x29b45ed43398a06 0x5f4179803d017e 0x396c4c389771b36) (w 0x248c4b2893b1382 0x328c04a44779212 0x1cac37e80a90186 0x36fc13c84110e2a)))) (q (q (q (w 0x233c478887911f2 0x2e4c385801b18b2 0x209439a875f153a 0x2abc2a9881f1046) (w 0xfbc0004095871a 0x10cc646841b0172 0x1d7c3c780f11b7e 0x601e817d0e6a)) (q (w 0x142427780951b99 0x2a629985350a06 0x154c3c38b8d124d 0x24b448688f31c3a) (w 0x140c2848a430152 0x162c40040a996d2 0x9e614e86af1c7a 0x24fc40f875f18c5))) (q (q (w 0x2fc2a98279183a 0x24a4488895705ee 0x140c28480a911ee 0x10246c340a996d2) (w 0x1ccc4f58afd12a6 0x290c0be803d01e2 0x2b3c48589790fb6 0x2a44b3893d124a)) (q (w 0xce423b850909de 0x13bc2848503055a 0x17b4514852b1ba2 0x2bc71e8bbe8153) (w 0x9e640d8d3d0d3e 0xab629580a90bda 0x23f44ac84f50129 0x2564cb892f12f6))))) (q (q (q (q (w 0x366219cc58b0939 0xce451e8e9909c6 0x132c2648eef015e 0xbbc2f68a29012a) (w 0x14bc1568cb50646 0x14ac05485350a66 0x1d7c0f082d4812b 0x1ccc40f83d701e2)) (q (w 0x13d405f8a910eee 0xe3472d898714da 0x24ec13c89c102fa 0x254484892312ca) (w 0x2a465a82ef0646 0x14ac6e885ed1452 0xf405f8cec812b 0x25dc4c3817d1022))) (q (q (w 0x248c4b2893b132a 0x14bc2bb40a99212 0x13bc054800304f3 0x1af41778323176a) (w 0x374404a800315fe 0x25629585ed1452 0x252156cf691559 0x3da45574095948e)) (q (w 0x270472d82ac85ab 0xce60b58d92855b 0x2541ebc30d15fd 0x261c297897a812b) (w 0x2594156893a8813 0x106e5a680f2855b 0x136447f80bf1261 0x126654e84778d6a)))) (q (q (q (w 0x257a156c2ad1211 0x153c4ca449d9f42 0xd5c1b145bb9382 0x1cae108833286c7) (w 0x151a399cb6f16d1 0x33cc23e878780b2 0x2bc39984cd0996 0x27c2399c29d001e)) (q (w 0xa523edca090006 0x1c7a14ac4bd00ba 0x173c7a444bd8ab2 0x2e7a419c64b1003) (w 0x27d459e84330b3e 0x1ef43df874b0f1e 0x12e401e817d0b0e 0x30622cfc27f0b9e))) (q (q (w 0x17dc5da48099012 0x109c27d86b8919f 0x24f4001892e947b 0x23b251fc5530a96) (w 0x3d32522c8d10006 0x363c2de4a498632 0x2aa635a899494db 0x2dd463981612071)) (q (w 0x338256bc3230536 0xa547024adb8c3e 0x281c2d242958d46 0xab61568986940f) (w 0x1aba0eec1dd040d 0x16343f94add8562 0x2b9e0578add0b16 0x13324ffc37f13fd)))))))) (q (q (q (q (q (q (q (w 0x2b9c40d8ae999b6 0xab428186c30642 0x32f439987f29037 0x3d62399c5031aba) (w 0x15243b08ddd1406 0x24ec0dd901d1856 0x1a7a5a0c9230b96 0x2d362668b4988fa)) (q (w 0x303439987f3015e 0x400c5a0829d197a 0xab44d585031342 0x2d062528dea8e67) (w 0x13f425c85550001 0x1dec2e1897714ee 0x21a44dc8dd5176a 0xbcc4e0838d115a))) (q (q (w 0x248c26889651212 0x2b9c2654a778b3a 0x29dc2f68cb51036 0xab449d8ee10e66) (w 0x206e1908afe8e67 0x2efc6fe84f11d05 0x24005800d09de 0x38d431987f294ef)) (q (w 0x2b9e006800b0012 0x2d9e7ea803301fd 0x34ea5b4c54b1675 0x2dbe00680090016) (w 0x34005800916cd 0x2d9e69a81df16de 0x2dc62ae878d095d 0x1a5c347871304a9)))) (q (q (q (w 0x1b9409882331916 0x1e3c52087bf0fde 0x176c25c878d157a 0x9d466342558aa6) (w 0x8cc34b81310b0a 0x208441189f51726 0x95464684071626 0xa42a987a916e2)) (q (w 0x37f453b8771002e 0x1e942ed84b916de 0x240068ae7002a 0x9565b3803d0016) (w 0x2a744088a310ff1 0x2c004800d164e 0xc4698b6f1bfa 0xe6c0ba8af08dcb))) (q (q (w 0x161463a868f15b6 0x1eb43de87ef1976 0x1e4468c87970dca 0x183c2a586190b2e) (w 0x382c00188bb11a6 0xa432f8b6704aa 0x37f453b8771002e 0x176c25c8b6f0ae2)) (q (w 0x2b9c00a80390f4a 0x5e0058009001a 0x2a7469f88111a69 0x40343f783150652) (w 0x297430c88d30d1e 0x16fc24980030c82 0x1e6c2f88a15006e 0x197c3d285db002e))))) (q (q (q (q (w 0x2dbc6fe80390066 0x3457380150972 0x3f0200bc00b0012 0x1fcc37586d10c82) (w 0x1ef42bf852b111e 0x36e43d18a9d13ea 0x29dc00188d30a96 0x12e45b785711bfa)) (q (w 0x5400b87cd0b9e 0x2c004800d15ce 0x382c3258f488053 0x5c3e685cf0052) (w 0x240068ae7002a 0x3a0c5b78dfd0016 0x2e242ac8b948013 0x364f386d68017))) (q (q (w 0x80200ac009067d 0x17542d140178472 0xa60dd88031406 0x25c2019c6431595) (w 0x161a01bc96d0c32 0x2201cc17d09fa 0x2a1456482019a8a 0xfac122829684ab)) (q (w 0xcfe1d783ad1a62 0xf9437781431871 0xdcc5508ddf067e 0x359219fc31d143a) (w 0xe6e14e83691b8e 0xa74697823f15c1 0x124e1b486d30daa 0x175602c814719e5)))) (q (q (q (w 0x17c5f680991b69 0xa7400785d5190e 0xda436986d50902 0x175429d84928bab) (w 0x237a249c3690daa 0x175626484cb08fe 0x24044d38af912dd 0x197e05a89e68c1f)) (q (w 0x240c49a84f51675 0x1dc620684cc8dcb 0x279437684a90ddd 0x256c7ed89468f23) (w 0xef400a479792fa 0x247418a89348f37 0x13ce27985828f4b 0x15ae2b6856b0029))) (q (q (w 0x25623d4c8630c29 0x1423e6c9670006 0x1fce1848f4d15c2 0x1fe62ac8aa316c1) (w 0x218e5b08a2d1711 0x3bda447c30b18e5 0x11fc43d48d3853a 0x148438b8571107e)) (q (w 0x177448b483f99ba 0x2bf4480487b9316 0x237e4a4895d1266 0x20ec14189e70d35) (w 0x4f433a858917e6 0x298422785610a42 0x19b433580148507 0x1040ee82048cd7)))))) (q (q (q (q (q (w 0x7762f985091ad2 0x133a088c1110a4d 0x369c34d863f08fe 0x19b662b85ef0632) (w 0x6040a5816707c1 0x16f433a81ed11ce 0x63c26783f50d56 0x3e3c3ba82a1056a)) (q (w 0x18bc5708ac5058a 0x369c2c489e70046 0x34da011c66d0632 0x369c759863f0cc2) (w 0x19dc0118dad0632 0x80a011c5890cda 0x34dc20085b70082 0x162433b805d08ea))) (q (q (w 0x6060208ac08297 0x7b623f818f80be 0x40a40f6814b031d 0x2cc05785890632) (w 0xadc14f80b513ce 0x279c736414b8046 0x63e2f88023016a 0xc22b8c310dd5)) (q (w 0x60c1f045b78d5a 0x115a317c0771cea 0x1edc2db862f0d4e 0x1047a785b50b66) (w 0xad41c1828d0166 0x63c31b8bc90c76 0xa7414f831906e2 0x17c42f782a10536)))) (q (q (q (w 0x10046fb823c831f 0xa8414f86ad056a 0x7fc1448d36851b 0x18dc18c85b50b62) (w 0x1c400a42898bde 0x1edc761807180e6 0x10414686370512 0x120426780b3056e)) (q (w 0x1ab40c7805d08ea 0x17c42f782a1053e 0x2cc0208f4e80e7 0x7c44580230b66) (w 0x11fc20685ef0c6e 0x8e32f8022803f 0x2f241c184c71541 0x1cc23f801f0046))) (q (q (w 0x7b200fc3190bde 0x18ec1c182490166 0x8e18c847f1792 0xa32039c1810c75) (w 0x1ca0c7c4750902 0x18ec1c182490166 0x1afc0118bc9031e 0x7c0a5831913f2)) (q (w 0x2cc02081d48047 0x18f418c838300be 0x8c00f814b0c6e 0x2cc15b89e080e7) (w 0xa4c0398481099e 0x7c0a583190c6e 0xadc0f640738046 0x11fc31e83830166))))) (q (q (q (q (w 0x7c0a5802300e6 0xdc4425401f8632 0x1c2011c3191882 0x381c5e9406f80de) (w 0x1ce52e8e6c80e3 0x26da0a5c6b31315 0x17c4285418f8c8a 0x75618c83731a12)) (q (w 0x37dc0ea8a290479 0x1bc2c584010992 0x1cc1b982bd0352 0x11fc23a84811ab2) (w 0x7e18c801f0046 0x1c04011c16f1759 0x52039cdf70b82 0xe8c1a441d58746))) (q (q (w 0x7600e885483db 0xa264d1854f1315 0x22ea146c7570d29 0xad62c486730f52) (w 0x3a2a23ac249035d 0x240a0ebc01503ae 0x3c322d9c90b0c8a 0x60a00bc1a7002e)) (q (w 0x7646c9413f827e 0xc3403d807502d6 0x2e944a941a78536 0x26b44b3893d124a) (w 0x125624a89aa8b6b 0x16de6c18a0100dd 0xb42317c4b90071 0x15fa31bc62f1672)))) (q (q (q (w 0x2f24369463d8eae 0xd240b383c68cbf 0x3bc44bb4661869e 0x19de6348db88cdb) (w 0x1aae03b80790789 0x78a3bacd2512cd 0x347a0f1c27f0bba 0x11f426647a98762)) (q (w 0x357415c84cb1097 0x136c2a588a28573 0x5bc00a48a389aa 0x239e37586ed177a) (w 0x140c27582831681 0x26409c87e90246 0xd3c1cf83a1002a 0x1ac15f834903da))) (q (q (w 0xa745ff835f063a 0x15847a08d9e8507 0x26409c81230a06 0x59c564801493c3) (w 0x279e1a4834f0cc2 0xf1e03b8ac9078d 0xf1c00a8d7d0045 0x163c03780990696)) (q (w 0x1ac11282c30d5e 0xa0c14e830d13ce 0x59c4f080148507 0xafc0358349069e) (w 0xa0e14e8283057a 0x303450d8cbd1d31 0x1fa41db80990a06 0x3d5c11183490762))))))) (q (q (q (q (q (w 0x114c10c43c7853a 0x11d42c78b7700ba 0x32f435784eb035e 0xafc2818079053a) (w 0x9bc3f483c70586 0x88c7ab83490762 0x27ec1414219853a 0x2d4a10cc29d0432)) (q (w 0xa741a74283940a 0x1934243868e878f 0x199c00a44878b8a 0x24405346658cca) (w 0x1ba053c0f101e6 0x1ca43b742ab8556 0x18ba4f0c3350a32 0x1f0403749e79a1a))) (q (q (w 0x152c7ec45738ae6 0xfac13082969403 0x2d14408429787ca 0x154c05b8236942b) (w 0x29862a78a86846f 0x161253bcb7d1649 0x2a1e317817d0a1e 0x3e4c551c4a90ae1)) (q (w 0x364a560c6ef0dda 0x2df40cc4ae786fe 0x17a4692419985b2 0x187c10785fe95e3) (w 0xa7c150806e964f 0x25845cb8cca9673 0x2d9e0b785709683 0x318a230c46112a9)))) (q (q (q (w 0x2fc17b8b31168a 0x197e1bd865e96df 0xcd25b8cc550f2d 0x2bc25bbc3570212) (w 0x18ba5bcc8290eae 0xbcc4f34b7b9726 0x1c2431749e782fa 0x1e046338cde8e13)) (q (w 0x29b42dc4b8b870e 0x17fc1978dd494db 0x1fb43fb87dd0e16 0x5f432180330d1a) (w 0x3cd468b468d84fe 0x24625c7c97312e2 0x188448c4b918d6a 0x57c09f4b95923a))) (q (q (w 0x29ae14d82e714d6 0x52145c0750515 0xafa5cbc6ef075e 0x35401a4ba38642) (w 0x3560b786ec806b 0x542b886710dd5 0x1bb40b786ea9753 0x28e051806e975b)) (q (w 0x2ebe4ac83871289 0x252c48e8b6f1205 0x1f9c4b34bb3926a 0x13323f3c9531216) (w 0x13ac40a816d1b3a 0x3c0ec481589ce 0x2eee17382e51816 0x2efe20b87d3152d))))) (q (q (q (q (w 0x2c625e2c4fd11e9 0x15c43c888cb094a 0x1da43398b9b02de 0x165c48a4b9b8b12) (w 0x370a5edc98311f6 0x37dc5364bef8876 0x2f7a150c29b0542 0x19ec00a4bf38a9e)) (q (w 0x18bc4bb4bf98cf2 0x2ffe4dc89651212 0x76a57ac64b15e9 0x27409141db84d6) (w 0x9a445b835106da 0x12a47c986811b5e 0xa8c1da86310dda 0x16145c18b30813b))) (q (q (w 0x1ec41dc801484d3 0x2c1a135c6ef151a 0x124c5d543298652 0x25e401389ac86db) (w 0x1ec62108c048d03 0x300e02d8bc91e31 0x302e2c5858d00dd 0x25e260cc5490b2d)) (q (w 0x219e4b3892510ce 0xfac1f181611a61 0xa8614f82a0983f 0x58c1f24c218d5a) (w 0x28fe51f892c82c7 0x2d7e3568b5f1815 0x177c00188391c99 0x20cc4b64c0b86da)))) (q (w 0x1ad44ce89a31332 0xc2ef88391b9e 0x26ea605cc0b06da 0x269a340c9b50d02) (w 0x3b643368f490fe2 0x1e12340ce870d02 0x7f18a06 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,21142057230348457923022747075696958925922626701255899061731332),(1,2089179),(2,1072084487135500449676905406486),(3,1049465171914481850),(4,136903023509662),(5,4685968440714922221590),(6,1139539913106489500),(10,13825851550),(11,574472489105044779997573963912),(13,1261091464453488645),(14,195720318353413),(15,130307631620265),(16,1540281106246066246),(17,118210789105823),(18,140203706032311),(19,4169450608248899690569),(20,13909390027611965939753),(25,111225344855154132972478505),(26,873798943896756375),(27,128650444644424),(28,12986922203042607013913),(29,99136972084698533870510148),(31,6653284013773808877105283510632472),(32,1245321),(33,1376393),(37,15089778950057228369924),(38,855785096552456355),(39,307032101584110996091390001156),(40,139104060407995),(41,65289078637662383513960584),(42,309519165960660268824035516457),(43,58488060288255989874440862838802219012),(47,13691617436),(51,14942214005766452543494),(52,140203706032315),(53,11476992165),(54,2555858464789129534723152861593606),(55,13020446866),(56,1040444776573755561),(57,589329282504820464185941180562),(61,69520023853916902279889046),(62,1540297599121809430),(67,69955674142931107963189144770738200601),(68,1616823056242884630),(69,38387564218865824484016169),(70,819753550150434983),(73,1270064574820999191),(74,136905372786781),(75,106663500767381),(77,9335043405377187455124),(78,631425893449125689645711450295),(79,819753549076562071),(80,13208922725547043045482),(81,7158138430403755819156),(83,693329841128245539502643421192),(84,41875103962414818029478133895703232568),(86,9408686257138100986029),(99,10256632915856673923090),(100,10256777044239291965461),(101,873787398823288983),(102,873798943896707223),(103,968380583385440407),(106,140203706278047),(109,819742003801809042),(110,963857191877664914),(111,963870386017198226),(112,963870386419859607),(113,117659959255191),(123,120959433646231),(126,18481945347266432365480546561655249799253338523829283850338308),(127,9187442419094447661192),(128,15906660549),(129,136899735003272),(135,11806208975238779568153),(136,990912328102043805),(138,77077876491556762013655195),(139,1058466322647072955),(141,529896372116492793978941014036),(144,109417084915129651676692554),(149,97867877613721),(151,11806208975238511067165),(152,12987016786332302778397),(153,7084306412612870471737),(155,277322145214811609954594832390),(159,828760198776864920),(160,105565801160859),(165,14630723674),(167,14610172612439680614406),(168,1396146674501689375),(169,140200215527482),(172,1927017100693637863179502787624964),(173,117658147291287),(174,33618161683530439779935596736722432317171003604996),(177,8228117156068765139103),(188,12986931216290182045721),(191,193137990638882247014594314246),(192,70124818809618394554597528),(193,88521290514584),(194,105563922088092),(195,105563922071704),(196,1342130966160039973),(197,16643924073),(199,9150665994297548857451),(202,130857387475107),(204,38387564223372724122755113),(205,11946778787),(211,9187514477238241476767),(215,94569275629730),(218,13208364209916566904867),(220,13208440770560342220841),(223,267897727131297790417200844082690896016707963490189316),(224,2089281327771555914135819929124868),(229,15436030057),(231,1148518522038804630),(232,8560081978854747717768),(234,927847638929727662),(235,571996610686721521227194974366),(236,1035923583082487970),(237,1035932929870856359),(238,616566985831230814499955392681),(241,732894659137884303668652851236),(242,136903760986136),(245,732891938021772498227228344345),(246,7121289991998116544671),(251,74962256325246109491970233),(253,1049442079217098900),(254,70427898832761641369804948),(256,9408960992110412570798),(261,15436030054),(266,8228243272801384358066),(267,13208832629358260445242),(268,75264303209102596143120536),(270,108208159050418552149180486),(272,1067474619668471956),(275,589330793994077818007768629410),(279,96722920871109212194504764),(281,13577312605488242360365),(282,631420149132809441467375648930),(283,5571488715797311307838),(286,136354207547588),(289,58035449946521208748359848),(295,1080969474960334912),(298,1148554809949479105),(299,1396146674501804054),(300,1396176911138742319),(302,7121289991998519263407),(308,28413003779757910224273433),(309,140203236507835),(313,11806208973588639588377),(316,14630756445),(320,11215908654132681343016),(321,11474370266987869167657),(322,11216124835161333661736),(324,139652607279199),(325,8892199939423438495896),(326,13023910283277224247344),(327,1121525515335098537),(330,72846562326908869656559784),(331,72542670466868098928804000),(332,4868352778877179779426981237825672),(336,8560329705974398345384),(341,106665178718370),(342,76776087668417987796467836),(345,732894659248564768110910160932),(346,77077692010589831262847148),(348,118759940907193),(362,572004985794387993),(363,11437553315291882373142),(364,1720444884228071511),(365,136903694557337),(366,5152326321277028057713864044576872),(368,71939609680763667063783590),(373,16644571200),(381,819738703186133049),(391,7121298996998348071081),(404,136904701190297),(406,14094132197271106232379),(408,1724945184716423224),(412,1121496923670569111),(415,77078356174462170967842984),(426,35901702239992659190927823656884683787388370075652),(429,196819561537543),(430,4464621031974131736617),(432,8744625990132565426349),(433,118779765975004035110010884),(435,106115422937245),(438,16980582619),(440,13691789501),(442,139101912703165),(443,126455112474729),(446,1135019818925662394),(449,7527140877967991996564),(452,96718234826095758131191840),(453,11806208971939909074975),(457,118477608298068373619736582),(460,21103076649220553042591711637287256068),(461,9335034388831546867858),(462,14093884491595489140783),(480,1144019871287689398),(481,136903627628703),(483,103366643761306),(484,1135043461243666541),(486,12987079853769784754256),(487,623991300930485710775752032321),(488,911158025053409130018987515937),(491,136905372786871),(493,869299743389679764),(499,4612077867333056913433),(500,72544183289049821477699648),(516,1135026967226851414),(518,13691822274),(520,12617996333166656823363),(524,13208364209916567281731),(525,5679530306268527865194573107240968),(530,33615797800456506078112534585438493007266933948420),(531,819747499278868537),(532,126458200121538),(533,16644964457),(534,1004406083547381919),(536,136350717059177),(538,1117013668364206169),(544,71939425195304683101012163),(549,623967723556233463333040611369),(554,8523382158137434161310),(560,105563317403681),(561,1585318751787130912),(562,1585326998124339232),(563,864793395251150911),(564,13577312605488242335813),(565,11806407135271382786080),(566,128452353245149422426865732),(567,623994323245079793242580648048),(570,130303403532450),(571,103369872876509493860171863),(572,1148524020133937318),(573,1085498367650930864),(579,111234383782268798545731663),(580,14094897809208094949455),(581,13208364209916567281737),(585,16980582587),(586,115461787854225593565413470),(587,210015244378174),(588,127246157813898420060618839),(590,1053947876122378273),(591,279806791481548300089664331817),(595,279807698175922022659249332265),(599,12101532534548770398216),(601,3925101314902102322247408787101870053792989188),(602,99136086627472196728594502),(603,257518127749484415953385586710),(606,38387564200845929960104009),(607,72544330826969766650527942),(617,4868357730335917158780573848526912),(625,70730351792736861527957666),(633,12987052815129657401376),(639,4464580491882179076121),(653,111225344864161332294328365),(654,435580206647277824011133123123935522635780),(655,71032767728592055201939643),(658,4868347821978718897564501338996792),(667,8523418180336242458772),(686,15237582610421116428361),(687,12618144951954359705625),(689,13208377720715449131055),(691,911193389232974114674956894310),(692,70730351788226114873680031),(693,140202699579566),(695,139652943790294),(696,122609909481630),(697,1851586),(699,14630756442),(715,34155881069794665024528409),(716,14094456518567757906007),(719,2292167328669272353134623198617625),(723,1080969476504428716),(727,128108608241831),(729,9371999915327724838936),(730,767599599632848366691696312446),(731,8670969634721742938274),(733,1144052858447954015),(742,995399983804268701),(745,77077839584549566758142111),(746,1067474072462786715),(748,13614206068893830946841),(751,16711999657),(752,76472601789873624123146395),(755,111225640025578958186094633),(757,11275280489),(766,4685968450062046019646),(769,16711901337),(771,9334912792741924946078),(772,72241988714110318246510746),(775,871582331692271468410621853761),(785,4169459615997910245449),(786,117269973957727574904930308),(788,128654538793125),(791,12987016785231851560985),(792,140202632241335),(793,2072817),(795,2292140088245161831827152428015638),(796,1071985916682657955),(798,1661879945720954960),(810,115461049714214774791528542),(815,139104328958109),(816,628931575333132726761755623594),(818,132507192090782),(821,132507192058014),(822,2064456),(827,34155954856781406968406089),(832,76776087785534671073116247),(833,8671010170415783207082),(834,1144019870952112191),(835,9150269673678358126647),(837,6490997537323502481006968720310328),(838,18777536205649735363875465815851868185),(845,1135039063399309484),(846,104466155413652),(847,136903963369620),(849,1085498367650939056),(850,197370860912702),(851,2031835),(853,1144028117692047546),(866,1121528812863496361),(871,8634080632029593223327),(881,14093884489946221781051),(882,579410950118638065931665465409),(883,112162736734356),(884,1544786355140821024),(890,14351864145614343290884),(891,14315015698961427202052),(892,14499438098204019703812),(893,1541621601013594069809542570573828),(894,14647012050793696116740),(895,10219793473103403728900),(896,113262516822174),(897,15089787958356128956422),(898,4685954937063872380966),(899,17114710079),(900,279807093712962675748760846361),(901,3547457),(902,1544786355409322016),(903,3252489),(904,4685981949864469717065),(905,14499483139698522718212),(906,14610163604140780027908),(907,120960977551519),(908,1932058535269662739),(909,14351918195407746891782),(910,1582216129875072045039775274549252),(911,38387564200847579227545673),(912,126940679326662691903455254),(913,1950081730946039843),(914,792301272253495174285400211479),(915,3514711),(916,3514715),(917,11585037197538614534191),(918,1139547058119573610),(919,3186967),(920,3252503),(921,628949711471060333078961651836),(922,3449113),(924,3514649),(925,3547417),(926,3219739),(927,3547451),(928,2892123),(929,16107118704),(930,3416379),(931,3416411),(932,1558296054712688666),(933,3449129),(934,9150409311109021220904),(936,3547433),(937,3219755),(938,886441239310459064335869993030),(939,3023201),(941,26599578057757082368811028),(943,3449143),(946,3547447),(948,140203505017022),(952,118760947597460),(953,139102919360660),(954,7464555665716860119168250433577001),(960,1720444882751332411),(961,1139541013624758459),(962,136905372663977),(963,1135028616763637933),(964,65591494605062017643724959),(965,1541621599501957116888347532460036),(967,3449161),(968,1148531717319377078),(969,12987016786332369887264),(971,529896372116492793978941063256),(973,1148531167496429742),(974,1720444884026400827),(976,1724930340235698198),(978,9187532492732100952104),(980,8670811988391068295322),(981,272378244514415684236087730212),(984,1071984270166909123),(985,136902151127197),(986,886440030384639507981885308966),(987,909835989534924979),(992,1851539),(993,122609909481623),(995,106115422945444),(996,15436415081),(997,3449189),(998,105561572720704),(999,115461787800179096549769316),(1001,1544791853705510950),(1002,279807698323495990642088534057),(1005,1135035757414424666),(1006,3416427),(1008,83569595129889),(1011,5152207464524375785247668892794967),(1012,100065961246871),(1016,136905372655785),(1017,1139540460647669929),(1020,4685882870672667492414),(1023,99136086640991242619002948),(1024,4685981961960171429961),(1028,34155954843267858098888729),(1029,13208440776058035019846),(1030,3416445),(1031,38387859393793702656196664),(1032,1540281106178695193),(1033,918837139931873428),(1034,9335025397027334176920),(1035,9187514494832373653655),(1036,3023169),(1037,136905372786857),(1043,111229809237446944113918052),(1044,12987016785233059700809),(1045,34155954726159423440871465),(1047,15436701895),(1048,1121522765482467478),(1049,572019281995948105),(1051,11806208974138462511129),(1052,16711868585),(1053,1071985919098699949),(1055,5111761502371993245422653493919941),(1057,869299194237960362),(1059,9187518980837935972488),(1061,121510532063380),(1063,31435871735624143573663766),(1065,1058466322244468931),(1067,16912924726),(1069,19647258443769187041361961),(1070,579387977797812130688010534940),(1071,103915124465826),(1073,4685882870672667426838),(1075,911200642787891809597032071272),(1077,828760199246659732),(1079,1540281106246066198),(1081,12101573075742046625860),(1082,846779545894019226),(1083,136903627669597),(1085,981877085327663194),(1087,108207716328594869120974906),(1089,1139516820543537300),(1091,136353804386393),(1093,9298240007917838835907),(1095,968378385771675801),(1097,1720444884026613847),(1099,16644243545),(1101,968378385838825619),(1103,14497120413),(1105,103371201177205632773316678),(1107,119855156854877),(1109,83571004702809),(1111,131957099831405),(1113,819738699427684393),(1115,1148521271623344298),(1117,1148547113099509926),(1119,1085496717510926499),(1121,1071983718196175011),(1123,579425458704555281634485403748),(1125,8670987650768714547362),(1127,1121528264047386792),(1129,990912328102207637),(1131,569483248557709473859642834972),(1133,34156102471267492534231065),(1134,8670969634170376511647),(1135,767592344675951105515920867415),(1137,70126220825230486764150952),(1139,1148550412104220859),(1141,616563660731734478964768563349),(1143,8855513644349823500479),(1249,6511270041898597517244184807276599),(1250,117655865163865),(1251,136355549855849),(1252,16644751449),(1253,981884782848499766),(1254,864791195288543289),(1255,12214804534),(1256,100063678832697),(1257,12885893184),(1258,14020088505352482988091),(1259,972895730301067417),(1260,34155364430348514710855705),(1261,14462598659850004201478),(1262,1582191371073917402547305542893572),(1263,871574472272491419320879611990),(1264,28413114401665662056882202),(1265,106115624296602),(1266,932350688801276086),(1267,279802256865864481424481378329),(1268,1860047126223708230),(1269,3383607),(1270,15121510078609214046209153087049875460),(1271,1062978719374139562),(1272,1135035763588440154),(1273,14056927951404959334480),(1274,3481969),(1275,5111697114678801073203759654248513),(1276,16980517057),(1277,15772475570),(1278,11437445230550160171049),(1279,11437841561061264121881),(1280,27506309415038692274659353),(1281,3481959),(1282,2941239),(1283,487301631484032697905494221091876817207300),(1284,1144052859521712237),(1285,16980222155),(1286,1135035761172521014),(1287,33249297426092078463115334),(1288,131404995747998),(1289,13614206093635862962250),(1290,1400669517730209817),(1291,13355951676603929239594),(1292,1071985917487964323),(1293,136904097587350),(1294,16980476097),(1295,136901479940246),(1296,1540340480276627543),(1297,9932873797),(1298,1139543212782231652),(1299,732894659248600801855731433497),(1300,16712007873),(1301,314470926191660845254394208311),(1302,3137879),(1303,3514697),(1304,140200686051478),(1305,136903694753975),(1306,136903627645111),(1307,38387564218867476167639113),(1308,136904768495799),(1309,136905372786841),(1310,113645742415289237530812481),(1311,117659958763574),(1312,3383679),(1313,819747501359243321),(1314,8456454161),(1315,16712081577),(1316,106115422855337),(1317,106115624263830),(1318,210015244476478),(1319,140200686084250),(1320,210021687222334),(1321,16711868600),(1322,136904768676024),(1323,139104396091548),(1324,140203907670206),(1325,227057674862686),(1326,136904701386921),(1327,120960776249539),(1328,38387342839917045445427232),(1329,3481897),(1330,136901949841558),(1331,3383639),(1332,869297544769233046),(1333,9334921800491069792408),(1334,70126220951332925597876386),(1335,104466222637210),(1336,11437553318590484504614),(1337,3449209),(1338,16711876761),(1339,1661898089072255070),(1340,13208440772759499882534),(1341,15906414786),(1342,16711876801),(1343,16711876791),(1344,136905372786904),(1345,16980517052),(1346,140203504705711),(1347,7139687982440575868690553035563033),(1348,194072326029406),(1349,136901479809087),(1350,140203236507855),(1351,140203236450511),(1352,210015244443710),(1353,1148521271623344282),(1354,8781695141208057634985),(1355,12618036868861905264713),(1356,13208440776058035019814),(1357,264949695960984680731255267350),(1358,3449175),(1359,132507057873052),(1360,16980345025),(1361,131406606549150),(1362,136904768684215),(1363,572013783363952702),(1364,138553095659610),(1365,16711876665),(1366,1720444882952658999),(1367,1720444882482896951),(1368,140203907703006),(1369,12138421522945456922697),(1370,828762948695810071),(1371,16712007833),(1372,128651249950725),(1373,1720444882482847799),(1374,3481929),(1375,6789226075724801400982),(1376,9408920470160737484990),(1377,118210789040281),(1378,1139516820946305172),(1379,140202632290487),(1380,140203504885967),(1381,111225344864161881983033385),(1382,16107503721),(1383,1144051209113419862),(1384,693273021061321334668216442900),(1385,139102986444957),(1386,9334921800491271078058),(1387,9187446928192639803528),(1388,140202632339649),(1389,111225344850648882533998633),(1390,15168118933),(1391,70126220762173494508462216),(1392,16980353196),(1393,57491281268285738268900803298793144324),(1394,1589837195895308344),(1395,136901479940159),(1396,121510531973268),(1397,13577366650333239763017),(1398,15503646883),(1399,12617969311017995788313),(1400,13577312605486161862697),(1401,4685968424769855873062),(1402,38387564200831634161197094),(1403,11437274092115052650518),(1404,106389641513634774116737049),(1405,33249297426092078463115337),(1406,11437373174605591011353),(1407,136905372786872),(1408,9408978994413018955946),(1409,1076482920313839767),(1410,869298094457880736),(1411,136904701313193),(1412,13577312604388730675248),(1413,13577312605488510992457),(1414,136901815623844),(1415,1544801199621603384),(1416,616563659809352239834249511062),(1417,210015244632151),(1418,13208440772759567261766),(1419,108207494967681377769422948),(1420,1071983718196240547),(1421,13872496536163998695449),(1422,1121499123834806441),(1423,16712007849),(1424,9187302805307043135638),(1425,139103120875722),(1426,1720444884228071518),(1427,13355951676603928895533),(1428,11946729635),(1429,111225344864161882050142249),(1430,131948442607717),(1431,11437274092115052650534),(1432,12617996333166656675865),(1433,12987016786332638437449),(1434,16913399920),(1435,12986931216839938154521),(1436,1589427),(1437,28413151358217948490031129),(1438,732894659248564768110910160904),(1439,94569275646117),(1440,4868253712239013754598837222596633),(1441,11806479192865622122521),(1442,2810167),(1443,1071986469458731210),(1444,1121514518474170516),(1445,3449191),(1446,1121515068901138580),(1447,3137847),(1448,140203907670238),(1449,13208364209916567019561),(1450,69823657405494696363671704),(1451,16711491737),(1452,140203907702974),(1453,631424684154186520116147323030),(1454,475425196851569623211933753402),(1455,127008828260536),(1456,1720444882751512638),(1457,16711868569),(1458,74960485212608110750138532),(1459,122609909481663),(1460,27808651554922486483574809),(1461,17114316911),(1462,12987052825575152123977),(1463,314465182982266336189729808409),(1464,539806541744162676417783169112),(1465,972878685320454280),(1466,9187446923243293974664),(1467,11584965141593978265629),(1468,279807697733146129391809994793),(1469,15827815372583122509849),(1470,3137905),(1471,12618144953603694714950),(1472,217894373905014531829954412552),(1473,2892119),(1474,9187347847901326213280),(1475,1080966173539803194),(1476,12618144953603694714902),(1477,38386752372952306028978201),(1478,1851579),(1479,115461271264300345173467208),(1480,11275313192),(1481,3514721),(1482,1053934680170930216),(1483,1148539964596166830),(1484,15168135351),(1485,9408897950512259268794),(1486,111225344855152482161532969),(1487,13577312605488175194160),(1488,7084410014100092207255),(1489,1121499673255026836),(1490,11437445232199628939305),(1491,1139543212782231701),(1492,1148550410493608094),(1493,16980336826),(1494,17114710175),(1495,8043645209528924586047),(1496,16980345019),(1497,38883691855556023285819659031363125335),(1498,16712007895),(1499,9371950397727291424942),(1500,140203907539151),(1501,38219828386053713248289521487857385624),(1502,140203907309743),(1503,31435871762646292033511462),(1504,1076488965346123938),(1505,1720444882482872351),(1506,837753099547910202),(1507,128657827389637),(1508,131957302050973),(1509,1040435979809480854),(1510,14094177263506634293307),(1511,11585127268431583174682),(1512,111225344864161881848815657),(1513,127006345191593),(1514,8670987641972017627331),(1515,136905372475561),(1516,1135024762163880007),(1517,4868308193993707733433075358048321),(1518,1058450378587398298),(1519,1720444883825385566),(1520,122060488933530),(1521,1585388571178237984),(1522,855787295844130979),(1523,9408879931715770310831),(1524,210015244238879),(1525,54504919585414888494110198018707881988),(1526,8744810636617775857818),(1527,17780270328602092265278209970992627716),(1528,2804197857371571363849),(1529,1720444883825385563),(1530,210019539738734),(1531,1085495068512084144),(1532,140203773485214),(1533,9187518984687434784937),(1534,75263565298804501731590297),(1535,106394770366069990874906716),(1536,12617973923),(1537,1139542662825345181),(1538,1071984270166769859),(1539,869298094726373530),(1540,10201538649),(1541,1121528264315855017),(1542,15772180658),(1543,139103993299137),(1544,1925283),(1545,12987079835627641561168),(1546,139652943757487),(1547,9372026984762097524950),(1548,67401783862579933749780505),(1549,1720444882952609847),(1550,14094177265709348806750),(1551,8154330178674146803864),(1552,1044962121572835496),(1553,13355951675504417628234),(1554,115461271264297046370148446),(1556,15680241429891399876681),(1558,111230030895670031501205528),(1562,115461049885357061880930398),(1564,122606352302232),(1566,819747501359702073),(1567,103366625961301252495564825),(1568,106115221569693),(1569,279798931323641768027426439172),(1571,1148540514955976878),(1572,9371999958215456432232),(1573,139652608213087),(1574,119861129764959),(1575,18776927656597554358921924727409786884),(1576,9408681751889541669027),(1577,16711688345),(1578,119861129543775),(1579,16980467905),(1580,193520355442705),(1581,1477242807164534791),(1582,16711606425),(1584,228706942304350),(1585,11437553315291949621270),(1586,1121523865061171353),(1587,3137857),(1589,571692156758394553084105021472792922603524),(1590,131957099675729),(1591,115461271264300344905031774),(1592,11806425149670160670745),(1594,12986931216290182438985),(1595,999917878961954969),(1596,122060220588185),(1597,120960977461407),(1598,1148544913472209071),(1600,12987016786332638322713),(1601,136903627645081),(1603,139103993036956),(1604,963877533245440151),(1605,13577312605488242532429),(1606,812120101089506725772176728089),(1607,16980213949),(1608,1004408832393609375),(1609,6198790603742216781847),(1610,864793391560163391),(1611,8855491103255029473344),(1612,1080992561953103972),(1613,115461271246285942704291899),(1614,10920940896786378424337),(1617,12617996333166656446483),(1618,136903963369493),(1619,9150639029325103300719),(1620,12617996333166656397331),(1621,119860593516741),(1622,8560329705973794463902),(1624,140203505017047),(1625,72846562344939212024185002),(1627,990912327766720661),(1628,13208332667674530603049),(1629,1558297154224087069),(1630,15772115107),(1631,15772082339),(1633,15168102547),(1634,13691838661),(1636,263406258423247665805147031770259453726347576322605060),(1637,1720444882952659003),(1638,1053947873505157184),(1639,2892097),(1640,130857655902378),(1641,139102919524500),(1642,120960708714644),(1643,14094393462682865885246),(1644,96718751334932021290401817),(1646,1663173),(1647,11806208975237974138905),(1648,111225344855152482161369129),(1649,1720444884227596335),(1650,1657386792662138897),(1651,111230030895604057850593384),(1653,1080967826297438376),(1656,103367843513966311968006217),(1657,9187325323305381281940),(1658,9372081028500267327591),(1659,1148544913002586302),(1660,1144042955796766823),(1661,16980467932),(1662,37783101291024319775170601),(1663,855786745484386458),(1665,13208904702350293532797),(1666,767592345487454656394670039081),(1667,31435871735624143372337174),(1668,103366442500249),(1669,1121502422705258644),(1671,122608432717980),(1672,120960977592474),(1674,122608030015637),(1675,1720444884228071486),(1676,140202632290491),(1678,9372022455321329320094),(1680,118210654576788),(1681,108505261770028966407053353),(1684,139100771614868),(1686,71335294344902343740719266),(1689,139101174243485),(1696,140203236270255),(1697,2039961),(1700,14093884489946221781047),(1702,103366643875993),(1703,15906611389),(1704,136903963369668),(1706,33249297426092078395891737),(1707,136904701575337),(1709,1067465274155147428),(1710,13691756731),(1711,112162736898212),(1712,120410282213530),(1713,13355951676603929239626),(1714,139100973129898),(1715,136904768413865),(1716,136905372393641),(1717,136905104220349),(1718,14765719705),(1719,34156213151731934791540761),(1721,15235383493),(1724,13577312605488510984265),(1725,756688308402659385),(1726,126459072594119),(1727,12986931216839937875993),(1728,38387453524891684802379814),(1729,1058467972988494019),(1730,1540287703718486089),(1732,89464679944441726964629529),(1734,1855534729429385248),(1736,1720444882751332407),(1737,136901949841574),(1738,1851575),(1739,16711868609),(1742,819742003801809045),(1747,130304477339796),(1748,9298154414233064259756),(1749,9372081028500267327595),(1750,15906480276),(1752,9408956492909435535480),(1753,1067456477726613652),(1754,139100167708820),(1756,1540287703517159497),(1757,14832853164),(1760,7121285486749557342374),(1762,139101912670395),(1764,14362288214),(1766,14362320982),(1767,16913186902),(1768,16980517084),(1769,846777896962171043),(1770,11806425149670294888473),(1771,16980353213),(1772,2072812),(1773,864791194214801465),(1774,136904097587398),(1776,1058467972921122988),(1777,139102650704025),(1778,8523224525002509721750),(1779,9408924958364316131486),(1780,140203706032287),(1781,69521425968616984666357912),(1782,9408807860376494784662),(1783,54503459588658833623391765063663140905),(1785,1080961229026295973),(1786,130306893430932),(1787,1040449724778561682),(1788,104465886994601),(1789,127005875314838),(1791,8523364145386782736542),(1792,6653254344319295698215084533416006),(1794,72846562326909969168187560),(1796,869295344672063636),(1800,1040456322922242199),(1801,7600927854263769907350),(1802,8781690634858913095846),(1803,17046683769),(1805,15436062822),(1807,16711868599),(1808,14430011545),(1809,846777896626626708),(1810,13208377722364716572713),(1811,14765711513),(1812,1148547113099706558),(1813,1540297599121809478),(1815,1121516718168187028),(1816,2064505),(1817,100616321048724),(1819,108207716346633462725738560),(1820,9372026982006338330733),(1826,136353803960409),(1827,1144050659156230239),(1828,1080990361923018823),(1829,5152326321277028183776166408863832),(1831,14130714902957698392089),(1832,42207735519535436142505799547479703614),(1833,1144046261109653599),(1834,1144042963648503908),(1835,117656267817055),(1836,117656268021855),(1837,1144052858179518559),(1838,16107151472),(1839,94909827262544455701856282),(1840,112163139543204),(1841,15503679651),(1842,17047683198),(1844,106115490005145),(1845,8855473085557985108026),(1846,2064632),(1847,102265185853589),(1848,869298094457897124),(1849,140202632274095),(1851,17047715966),(1852,8892393607403165802672),(1853,1040455772025512107),(1855,15975389310328653553689),(1856,13208364209366677250121),(1859,138554573144173),(1861,1040455773703495846),(1862,139101174423700),(1863,140203907358895),(1866,4868357730335917131790314782834746),(1867,128108340142277),(1870,1441187619047669777),(1871,846774597823176852),(1873,93700237387201062685179976),(1875,9298212981914779746415),(1877,7896044216645155479575),(1879,84630378686081858195890196),(1880,100616656683156),(1882,136903694672041),(1883,136903627563177),(1884,101167352021140),(1885,101167351889957),(1886,121507981590685),(1887,57732997076640522871013512),(1890,279805581116707004026873782297),(1891,14094276348199954276462),(1892,8855491097757337100342),(1893,113262516879511),(1894,8117553791813754970268),(1895,1017932277471527099),(1897,8707921672961711890605),(1899,9150512907099087233144),(1900,1080992568865448047),(1901,4868357730335916866035050982391856),(1907,279805884750231566270775984150),(1908,8633941019887630368831),(1909,122060489138370),(1910,8486367065097252626491),(1911,1892515),(1912,1024072),(1914,103372455772009514413047896),(1915,990912328102264981),(1916,71032361864182091096711346),(1917,115461049885357062149365854),(1918,8154330179773926867102),(1920,16980345036),(1923,12214837302),(1925,9408879933363896836265),(1928,1062978719843958959),(1929,1053947874310463552),(1930,614076294640306694484149862548),(1931,1058470720022175893),(1932,139104060408012),(1933,8855301946572114747451),(1935,103371643899031515965349942),(1936,6288116494234704843226664334442552),(1937,846820508001854151458145681496),(1940,103366375317668),(1941,12953542809),(1944,8486367067297953923135),(1945,106663500800151),(1946,864793391559934015),(1947,12483272762),(1948,14094393464882962882654),(1949,136901479956628),(1950,500914421643819633058664543450474798514185),(1951,1080990368768327751),(1952,1121525515268055208),(1954,990912329041920186),(1955,71335294344902343807885467),(1957,1062978719441445059),(1958,102816686645417),(1962,1121502422705258660),(1963,846779546229661850),(1967,15385093524711979917386),(1970,126456052408487),(1974,2072795),(1977,878301993499820183),(1978,77078319235928130059690108),(1979,140203705950383),(1984,767597786244073872459924201513),(1988,31132533394999174846930985),(1990,9408974497960619925628),(1993,1080995317913796767),(1994,103366375350441),(1995,112162871017627),(1997,8855473100950074122326),(1998,136355080093915),(2001,767593555003750291345859493947),(2002,767595366990482119991082410043),(2003,767595368392479715489584840816),(2004,7464521003397973985507378178359354),(2005,9408956483562110443640),(2006,767599597861852779397077336086),(2007,16913317990),(2008,11843273601821239074857),(2009,4058752127208505663561),(2010,7158165460798552686743),(2011,16712007863),(2013,7084369463003761303576),(2015,846827760376045096232773419095),(2017,131956831748201),(2018,136904768675993),(2019,1080994218401947820),(2021,5172608730274814856774245351186568),(2022,1441187618913452049),(2023,139102919524548),(2024,16912957498),(2025,140203907276975),(2028,28413003779749664155688985),(2030,886423103283045288725422334016),(2031,12885925952),(2036,111225344864161882050142255),(2037,9187406393047214530718),(2038,12986931214640378028063),(2039,982950687764291913615419686916),(2040,140202632241311),(2043,33615797800456007090266513786885581535891198885892),(2044,70729171052474814881349786),(2046,16912678936),(2051,1080992565644075062),(2052,1121528264047394984),(2053,594281947216220601948964634689),(2055,911180090163266938586800857146),(2056,21103786545936685854403128440490344452),(2057,9187559539076192600217),(2058,10201571352),(2059,16913006656),(2061,11474739607242592477278),(2064,30226023524740091458338844),(2065,138550948175930),(2070,1144046262451822692),(2071,1080992561953103944),(2072,70729318639943150436868250),(2073,136905372786881),(2079,623979814437963784836619214942),(2080,594281948101736400370164080734),(2082,93700606277005850618298406),(2083,1080966176425451578),(2086,3800421132487614603289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2223197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a9c613c6b51ca9 0x30be0bd85849857 0xa4c0ee80790d45 0x30c62f983250d8a) (w 0x32b2619cc0b0bed 0x13945e54c3782de 0xa9c03944e59bee 0x5bc5fe8a11054a)) (q (w 0x141c4eb842318ee 0x139644d84e480e7 0x5bc03986ad17f9 0x31dc4eb842309ca) (w 0x3292039c3170a0e 0x142436044e58a56 0x1b542a28c868a0f 0x1e0c57086d093af))) (q (q (w 0x18323c1c9d706d6 0x284666e888b14f6 0x38ca5e5c0d31061 0x2d8c07f4bfd8166) (w 0xc4c840ff8086 0x2c429e84ca9877 0x37646d38ae08163 0x14f60598aa10636)) (q (w 0x1ea622c2611be5 0x317e35682e9032e 0x31a61b9801f0da5 0xad62c4883b0569) (w 0x13442a58c3b1ca5 0x50c122805e9877 0x31ce24083e507c6 0x14ec057823b0735)))) (q (q (q (w 0xaaa0a3c14715c2 0x20044bb42ab8552 0x1ba1cdc64b130e 0x2502400c89b009a) (w 0x32fc037489b978a 0x39ec3414bc59986 0xfac62283e48d07 0x248c5b78908988b)) (q (w 0x27044a8893b130e 0x257413f8b8a98ef 0x25244c6891b1202 0x30340374c7f934e) (w 0x2cec49547c18f82 0x2cee4b488f912aa 0x250c48a8cfd12ad 0x3216496898712fe))) (q (q (w 0x23dc48882f71251 0xc7414b4a439486 0x2a5c05f88f8852f 0x321e7918f1f09b2) (w 0x14bc5b4c4f516d1 0x23e44958955193f 0xf3c4b24ca192d6 0x2c2c5958954879f)) (q (w 0x25940be89089657 0x19e41d78008994b 0x2a1654286eb0dde 0x32b62b58ff10011) (w 0x2412623cc4709cd 0x326c7354caf9a86 0x13dc25e4cb58dba 0x25dc4848987097b))))) (q (q (q (q (w 0x26e44e089ab132a 0x16142978ca49983 0x330e2a584b91052 0x26344b5864b1af1) (w 0x16ec24a4cc79322 0x331e6638996892b 0x336e4ca854b130d 0x167a674cb7d1615)) (q (w 0xbf4159459f85fa 0x269c513895c8567 0x289e48d890112de 0x36a06ec00f01b9) (w 0x3c09440db801e 0x3e007812299db 0x4a206fc01101bd 0x4409141298022))) (q (q (w 0x4600881268247 0x1ba047c08f00dd 0x2640374127854e 0x47e08f806e8133) (w 0x1ba055c0ab00dd 0x46403740d781ae 0x44e089806e8233 0x49a037c0af00dd)) (q (w 0x19cc5a340af854a 0xa9e14d888e824f 0x158a3d4c2a30f51 0x13d43ad45638b8a) (w 0x223e08c90308eb7 0x3e723c9c4fb0f25 0x19cc15a4b479866 0x30ce59c8fb4856b)))) (q (q (q (w 0x45224fc5dd093d 0x18cc19f411582d2 0x33f60578ef899df 0x9a2680c6331581) (w 0x1344643426989ea 0x289e7e18a26990f 0x270204ec0030139 0x290c054439b8736)) (q (w 0x270e16389c28153 0x6fa559c4f11565 0x12e44dc41bf86b6 0x344e28185709a1b) (w 0x346e207854909cd 0x19142a78a771615 0xe4c3954a778c36 0xe4e37e86f9029e))) (q (q (w 0x1bf62c5858d012d 0x147438d86251739 0x177413f838b025e 0x1cae2ab8d7e825f) (w 0x15242a98c791285 0x2f0e1c88bc29a3f 0x5e46ea86272021 0x1c2c0dc8fa90d2e)) (q (w 0x20945a589f51726 0x1b7440f88211046 0x9fc1e58841110a 0x2534325890f0bba) (w 0x349e2a78cb49a4b 0x192c41c82171291 0x349c40f8b4b129a 0x254c30189450c66)))))) (q (q (q (q (q (w 0x18cc8114d2b9292 0x34c628486c29a5f 0x243c31381b91885 0x23d46278d2b0d22) (w 0x5f40bd81770962 0x230444285830afe 0x192c2e28c8b1082 0x34d649f894912a6)) (q (w 0x1c5443784191fdd 0x189c34b89431886 0x9fc0dc81b51586 0x34ac4878b5d1f52) (w 0x2a7442088c1110a 0x21fc20785c51916 0x2e4c69a8531127e 0x2d2c41089f51046))) (q (q (w 0x153c32586dd103e 0x252479b895112a6 0x85a38ac947129a 0x1c5447a8d251072) (w 0x207c5a58947127e 0x25244a6864b0dba 0x250238ac9530a9e 0x252c692c6191616)) (q (w 0x20844fa871518ae 0x251c2e2854f0dba 0x3cdc4a8894d0c96 0x1c0a38ac9531292) (w 0x10fc3cc804b020e 0x15f420c85150a2e 0x186434b89430962 0x9fc0dc8ac30c4e)))) (q (q (q (w 0x34ac4878b5d1f52 0x21fc645840f1136 0x20845a5874713ea 0x24fc693881f103a) (w 0x171442088c1110a 0x153c4a6864b128e 0x252479b89510e2a 0x27d4692404b92a6)) (q (w 0x1b7462b88211296 0x251c2e2854f0096 0x25444a9894d0c96 0x2512025c9491e6e) (w 0x2544025810786da 0x12e4a38d2f1e6e 0x106660a8bb71775 0x33ea258cd2f128d))) (q (q (w 0x408c38ac9d71bae 0x250c40488f490ff 0x17dc35e8bb50a12 0x25144a4894d1282) (w 0x2b0e487804b0006 0x1c362a5870d1b71 0x408a561c4b11585 0x250c2a58e9518ae)) (q (w 0x2f5c19286c10a06 0xc4a2894718a6 0x1bb25aecac30096 0x1d9410b864113fe) (w 0x136c3d187a71406 0x250c755841709ee 0x2d5c47a82f31292 0x25045ae893f124e))))) (q (q (q (q (w 0x2b0c41c804b1586 0x236c43f894a842f 0x23d428189430a96 0xc4a28b570d82) (w 0x35a44a68941062a 0x251c0258ac3042e 0x2e0c6dc404b9292 0x21fe297870c842f)) (q (w 0x2d2c26e8ab514f1 0x25265ef881f153a 0x20c24ffc50918c9 0x1c6c3124ab581ae) (w 0x313c7fb86990ca6 0x3fb2312c5db0972 0x15746c64ac38aae 0x23d444d894302fa))) (q (q (w 0x12c2f88329176a 0x15725aec5550972 0x249c039894309e2 0x1fac47a8a411a92) (w 0x12c2ed900f0b2e 0x251c48786510aaa 0x2d8c4a1407396ba 0x3fa2aec89b09e2)) (q (w 0x2e0e0258b5d8652 0x347c2c2817316e5 0x14240218b83062e 0x10ba5b9c04b0652) (w 0x100c6ab840f208e 0x250c2818d511bba 0x5f42c285490aa6 0x2e4c2ae8b7311ea)))) (q (q (q (w 0x12c3f787f50f1e 0x157625c86890a56 0x20dc23586cb009d 0xbf413f817d0e16) (w 0x18940ae8bea809f 0x1f143ca8ac30866 0x2e7401e8653009e 0x22144879047201e)) (q (w 0x12e434488411182 0xb64147894a809f 0x1ee418a8a410532 0x154c16a8585124e) (w 0x13c2f88bb51286 0x23d4020889b02fa 0x12e41e586890096 0x2e0a027c55d00e6))) (q (q (w 0x13e4a0804f18ba 0x5762a987a11625 0x13c49f8a5d0095 0x157638b8570851f) (w 0x1572312c61b0331 0x32fc6c184511196 0x18944a58589178a 0x2514295804b1286)) (q (w 0x32dc6a8455d8a5e 0x2514295855d0d3e 0x7a22aec9410a5e 0x194416684b304f6) (w 0x15ec1ce86dd0dc2 0x1d443df80f301de 0x1e5455e8a410e76 0x2942018c8d0f1a))))))) (q (q (q (q (q (q (w 0x12e4295869f1aa2 0x20fa166c2f7007a 0x162436386890a56 0xe76025852f128a) (w 0x114422781b105c1 0x133c0528ef71702 0x252c3208589073a 0x250c755862502ba)) (q (w 0x157449382f7059a 0x2504823889b007a 0x12c42088c1110a 0xa3c48786890a56) (w 0x57647a852f128a 0x14242658cb70991 0x14ac297894502ba 0x153c52d878c82bb))) (q (q (w 0x15a166c645128a 0x186430f88231726 0x35444a1819905b2 0x3234219840307de) (w 0x226c25c803d059a 0x21044608941208e 0x252c147890f0d12 0x25142a7852b181e)) (q (w 0x254462988f506da 0x13e027893f02ba 0x24fc2cb8a7511e9 0x251c2f8890f14fa) (w 0x35ac4a1854b0d7a 0x250429586d10daa 0xc4a2852f12a2 0x17a45ce40578096)))) (q (q (q (w 0x243c18a8b0682bb 0x1efc49389f502ba 0x12c0be858504d2 0x24fa147c4f10972) (w 0x142447a828f1542 0x250c2a5894100ae 0x1b4436a86171ad6 0xc4a2852f12a2)) (q (w 0x41c4a840578a56 0x2542083c5350a62 0x14b44a285331756 0x15c4a98107009e) (w 0x253404a804a809f 0x3044037404f809e 0x41e0b580dc80af 0x1ba147c2e5143e))) (q (q (w 0x2bb4166c6af0b16 0xbf459e42d98536 0x12c16c84cc85c3 0x20345c386cc873b) (w 0x25442a5857f0f76 0x91c6dd8ae1128a 0x130c15f8eb906a6 0x250c277829b009e)) (q (w 0x2bfc4a684b90a06 0xfbe025830d1282 0xc3414d81d3051d 0x287c0b58c88851f) (w 0x113e186829b05ca 0xe741f782d9099d 0x2d24206439d8096 0x355c0d78013051e))))) (q (q (q (q (w 0x3ae414d82bf048e 0x177c42f43ef861a 0x3ae41f78503051e 0x31741ce829b057e) (w 0x12c16c804b061a 0x1cc000877a873b 0x24fc34282d51baa 0x12c2ce8841110a)) (q (w 0x249c17b85e90972 0x2904612400192a6 0x154c7e887b918ae 0x12e402789531826) (w 0xb12039c941129a 0x5cc0528373188a 0x1ad407880ef12a2 0x251440887a70e76))) (q (q (w 0x251c57f80730006 0xbdc36085031286 0x243c01e839d124e 0x1ce0258941160e) (w 0x24fc0008b6902a5 0x243c4a18eab00e6 0x226c3608b070a06 0x12c57f894d1282)) (q (w 0x23d41ce8927009e 0x3c43928b3c8003 0x1f1439a874b0e16 0x226c01e862f0f7a) (w 0x1a2413f8941208e 0x23d40be890f009e 0x13c258894c809f 0xc84177839d124e)))) (q (q (q (w 0x2d74000831d127e 0x2f12000c04b073a 0xeac5cd404b8b12 0xb0a027ccb10ed2) (w 0x59409140738356 0x59400740ef9e66 0x188447f40ef81de 0x4fc58241539206)) (q (w 0x59614d836f0522 0xa6c148cb29035d 0x131473c848286df 0x39841ee84bb0986) (w 0x5941b78b0d07b6 0xea400a8a330536 0x40c0294165874e 0x384a029c0b30a12))) (q (q (w 0x18844b641038536 0x18844be436f92e2 0x10c029439d9302 0x141c1e443db8be6) (w 0x1b1c1e483230d8e 0x40cc45743dd8d6e 0x12c65a78aba87df 0x18cc50683e71e25)) (q (w 0x266431089a48967 0x1ac41eb83c88a67 0x16fa29ac6c7115e 0x17022aec66b0e02) (w 0x2c6406b82e30b16 0x12cc5da839c8af7 0xf242f685351452 0x12ce45786c70d62)))))) (q (q (q (q (q (w 0x9ae135849b11cd 0x455b84b302a5 0x17b430b86a104d6 0x22bc36386b10792) (w 0x3c4c16a8dce8967 0x28340a98a29176a 0x1ac41e485ed0a6a 0x18963638a09115e)) (q (w 0x1b1c3588a3b0791 0x12ce2598625115e 0x54a312c11f0145 0xbbc19186c9021e) (w 0x1b7c412870b15fe 0xf2429a8a0d071a 0x22bc3348a090d62 0x43e25986410d8e))) (q (q (w 0xf2408783ef1e25 0x802087c6c70d62 0x14ca100ce8f1772 0x365c1ce43ef821e) (w 0xc4f8854b0967 0x14ce36386b10792 0x14cc50485530965 0x12ce36386b10792)) (q (w 0xe742598a9707dd 0x1b1c35883c91b2e 0x27fc2f980fe8967 0x5946c9453398ba) (w 0x2e540d881bb141a 0x185c2e185f30b4a 0x365c1ce8417063a 0x1ac41e4853307de)))) (q (q (q (w 0x280c35f88af0d8e 0xf2418e84b30f46 0x54c27b86c70d62 0xf246cb839d0a66) (w 0xdbc45786c70d62 0x154c2a587da82cb 0x14d635a899a8967 0x105c0018a091292)) (q (w 0xc3414d84f107de 0x54a259c6c70966 0x27c443f817d18ba 0x3c4c36384f10966) (w 0x2e52259c3ef02ca 0x1e8c5018cb9148e 0x105c45784f10042 0x1b1c2598a0d07de))) (q (q (w 0xb541ee81528043 0x844f880031412 0x3c4c36384b3141a 0x1ad4463402182ca) (w 0x59436380031412 0xe7445787f10f92 0x140c53f810f0042 0xe720a9c021073a)) (q (w 0xf7653f80210a06 0x12ce5de8bb91959 0x3e243af8d1b18d5 0x42338ba506b2) (w 0x23544638a090966 0x2ae445786211132 0xe740b28f1307de 0x28340a989f10042))))) (q (q (q (q (w 0x1f245ca86c707ba 0x27c42978535021e 0x22bc3c286c702a6 0x86010839d0a06) (w 0x35ca0a9c30b1a11 0x84736416588fa 0xe445f440218d8e 0x156c05e84d88723)) (q (w 0x86010836e873b 0xc5c51983db0d85 0x21da1b7cf070a12 0x12a43e143db8806) (w 0xa2c5ad8ac7004a 0x3124145c5ed0622 0x2f5c2e185ed0a06 0x3c1c1b78a391466))) (q (q (w 0xf76289833486df 0x2a521f7cb7d1125 0x186c019455b8be2 0x1a862fb8fb68c43) (w 0xefc380867f0b81 0x1ad44d943bf93ca 0x9be1378eca8d97 0x26ac49182831749)) (q (w 0x1492366c9651276 0x15ca292c9811f36 0x3dcc3b845738842 0x16b42b947019b3a) (w 0x5e0e380168b5b 0x9a20e3ca0513f9 0xedc2b547258972 0x47a1dbc6eb0dda)))) (q (q (q (w 0x18ac29c85271e96 0x45e08b88bf0892 0x1dc620b84f7187d 0x1e562a585530f99) (w 0xaf2340cacd0d01 0x358a3e1c373188a 0x12e41e647cd8c8a 0x5463d851e8fb7)) (q (w 0x47c3d485271a22 0x147e5cc8cbf0b6e 0x147a2dbccf51355 0x89a28fc2a3181a) (w 0x2ad402e8c17182a 0xc66e840d1dd6 0x1bc3b9804b197e 0x37d2113ccbf166a))) (q (q (w 0x1abc11386051dee 0x38bc2b84227815e 0x3b34465871711a6 0x30342c78d8308a2) (w 0x2cd2113ccbf044e 0xd3a113c2270a76 0x36ec08f821f06ca 0xa8c28f8c0d0c0b)) (q (w 0x3cea113ccbf044e 0x190c4d9477385b2 0x25c23d4c9ab1372 0x14d23f8c96f0c86) (w 0x386c3d4480d8c86 0x1ea659a87a9101a 0x167a406ccf91359 0xc8c029459f89fa)))))))) (q (q (q (q (q (q (q (w 0x3bc241fc04300a7 0x9fc41f90150e12 0x380213cc2791fbe 0x694298852d02b2) (w 0x36245ff8dd50af2 0x2e4c385903f1212 0x1fdc029874b0f1e 0x12e40ae87ef0fea)) (q (w 0x26544d0897712ca 0x10c13c886911d2 0x2e4449141599d0e 0x170c3248159034b) (w 0x56659a87a90be2 0x56413cc5351365 0x14d6365902c82b3 0x30ca2bcc6b52059))) (q (q (w 0xa3c378816d1912 0x28c2365c3ab1462 0x2a744378477016e 0x25f462a8b330f7a) (w 0x1ad453e852f0a06 0x1b2a23bc4fd01ca 0x11dc2bb46cb863a 0x314c47f4477966a)) (q (w 0x5642bc84770d6a 0x204449d44779de2 0x140c4c386cb0af3 0x314c4848a9d14fa) (w 0x152c0988cc88d97 0x365c4c3413189fa 0x21a456d81310de3 0x242449188e9115a)))) (q (q (q (w 0x1b2c3de87ef18a6 0x36ac32386491a1a 0x11dc4ca89b912ee 0x1ea42f885c30c82) (w 0x14d20acc27902b2 0x36aa13cc1590006 0xc81682790d6a 0x29f4433415982b2)) (q (w 0x103c219878f0fde 0x242c40a803d09fa 0x25e425c892516c6 0x4c213cc6190a06) (w 0x2a744fa87bd15b6 0x3fc4858fbf0f46 0x9e4625898909e2 0x21b445885c30972))) (q (q (w 0x5641b6899711da 0x17c449286490c8e 0x26ec406902d12f2 0xea409f4279936a) (w 0x11de14d8a6b0f86 0x165c4b385358622 0x1ea64dd892501ca 0x1f0e2848a3300a5)) (q (w 0x21a3d4c54b0f51 0x9fc38487ef0a56 0x2b3c519896710ce 0x242c27e87a91312) (w 0x265c2e184b90f86 0x2494021815906da 0x40b430c89790be2 0x9e44da89bb101a))))) (q (q (q (q (w 0x9e613f8708810f 0x26723d4c7730bed 0x1f0e4cc899b0c86 0x113c06e85931b29) (w 0x260a227c29b1642 0x217e4b989a7177e 0x219e3218bbf1301 0x313c002c0bd0009)) (q (w 0x1d1c4fa8cbb1612 0x183c3dd87bf0f8a 0x25744bf890102fa 0x216446c889d131a) (w 0x116442f87f110ce 0x113c0d881f11ab6 0x1b042778dd90c2e 0x170c3d485f1062a))) (q (q (w 0x15ac1d5854906da 0x1bb41da80010dd6 0x2eb47bb8015090a 0x21c62e864102b2) (w 0x7c61228c1e817b 0x1b543698297063a 0x197c30387911872 0x7c214bc0790926)) (q (w 0xa5a0f8cae11a9e 0x2eb4375857101fe 0x56432080870dda 0x205214bc5f1017a) (w 0x2f42d68b630d76 0x14da227c159052e 0x17c4227853780de 0xefc2c586ad1186)))) (q (q (q (w 0xedc05e8bad0b5a 0x1bac14b856b1a82 0xa5e32080870dda 0x17da1dfc7f112e5) (w 0x24d2227c2971072 0x190c48e89031d8a 0x257c321895c8c0f 0x2d8c303465f92c2)) (q (w 0xf2c24989e48c0f 0x113c2b880bd0dda 0x19040ac8bad0dd6 0x2d5c0f840bd810e) (w 0x33bc1908aa1143a 0x21c05e865f089f 0x4102043c29702b2 0x263a05ec98f0a9e))) (q (q (w 0x2f214bc9910c8a 0x1b64816804300a6 0x17c41e5815906da 0x1dca05ec0871db2) (w 0x1fc60438ed90be2 0x2f6c07984e50b05 0x208c16a87351726 0x1fc46378937103e)) (q (w 0x40b42a784fd02fa 0xf2c0ac836d052e 0x40bc01e86d91a86 0x191448f8caf05fa) (w 0x21c76c85f1017a 0x139627b8b6e817b 0x24dc5b784931299 0x17c448f84fd0a9e)))))) (q (q (q (q (q (w 0x40bc0ac836d052e 0x14d44c180871db2 0x2f464b85f118a6 0x365c0438ed902b2) (w 0x1fc604380bd192e 0x21c05e8d97192d 0x314c2498bb290b3 0x156427b85351302)) (q (w 0x1fc432288591302 0xdb414b902f0be2 0x56405e8c9718a6 0x32ba0acc0871db2) (w 0x325c62981590b66 0x21e04386d9017a 0x21c55b40bd9452 0xb545da898082b3))) (q (q (w 0x402c64c4535926a 0xa5c2a78645192e 0x1fc61b680bd02b2 0x81417281ad0b4d) (w 0x73402086ad0406 0x14d43f883150ab6 0x2f464b81590b66 0x3b6436c80870c82)) (q (w 0x1ad464c42038c8a 0x80e32282031366 0x8162c5858d00dd 0x14d65e18a2d0abd) (w 0x21aa2afc2031cb9 0x68439145b380de 0x1bdc48f81b1041a 0x276c6fd8a1f0df2)))) (q (q (q (w 0x2dc05d84110e36 0x14b44318a9d0a6a 0x40bc40f88250a62 0xe1c3c08b411306) (w 0x2a9400084ef0a06 0x238443088a50926 0x26bc32b8659195e 0x21c2a78a39192e)) (q (w 0x26e41b682971db2 0x2ed20d0c2030abe 0x28a464b420d810e 0x24dc106898305aa) (w 0x21c1018caf0342 0x1e445da85708343 0x2eb451484931f6e 0x41405142038dd6))) (q (q (w 0x80c59a4297816e 0x6844dd8641010e 0x14d639487628407 0x246c4bf8a151a09) (w 0xeb419289330ad6 0x1bb41bf86eb1472 0x2404001898d05de 0x1dfc5c9860e8abf)) (q (w 0x197c190891b1baa 0x152435f89010abe 0x1904376837f0dd6 0x203404386bd09de) (w 0x1af428481a10406 0x9a43d2455f810e 0x1afc1df8c6d1012 0x19043758549010e))))) (q (q (q (q (w 0x1274001898f1206 0x20342af864302b2 0x260451482030342 0x80c2af8643010e) (w 0x197c1908606877f 0x15ac00083ad1eee 0xdfc2af83bf076e 0x203437586ed0d7e)) (q (w 0x80c0d080870c82 0x1a7c0b284cc875b 0x18bc48141658a06 0x14da1dbc95f12e2) (w 0xefe356858d0b16 0x169a24ec4a50dd5 0x2b7c35682e50482 0x211c2ad81cd062a))) (q (q (w 0x262462582688483 0x90449e8c0b0a6f 0xca4020890b02fa 0x259c1d680870c82) (w 0x83410184b9017a 0x2c222adc1a112f2 0x1cdc4e089f51c72 0x2fc29b80f106da)) (q (w 0x13c425c817d007a 0x9fc10681a11312 0x14de17882030bd2 0x24f429b80531215) (w 0x249402180bd12ce 0x6860d089790ab6 0x68218bc3171a61 0x288a0d0c0871f6e)))) (q (q (q (w 0x3cc646862f014a 0x12e439c8a2f1726 0xf42f4817d09fa 0x9043b9453785fa) (w 0x21c1d683170082 0x255a043c0bd0c82 0xeb64b488fb15f2 0x5bc2b884930f21)) (q (w 0x330a2adc6eb0dda 0x12643de455f89e2 0x3284278854b0abe 0x684043855b0006) (w 0x1904101820d017a 0x12660d080030aee 0x336c4848ca50e49 0x1264303c9771276))) (q (q (w 0x21c10686410ab6 0x80c05e81a10006 0x21c2ad8dcf02b2 0x2f4320820d0342) (w 0x1bac61b86ec810f 0x242c27a87e6817b 0x6861a98c7082b3 0x312c24980ff02b1)) (q (w 0x14dc3bf41599312 0x1a144858dd512f2 0x26ec0ac84931f8a 0x1fd20acc92512ce) (w 0x80e2f487750a6e 0x8364b389bb12f2 0x242c4bc820312cd 0x26ec4928159062e))))))) (q (q (q (q (q (q (w 0x2b7c131829882b3 0x9a449e83150482 0x312c48584b902fa 0xca44bc80411312) (w 0x259c4dd8159176a 0x5661b680871452 0x21c029820d1215 0x5642f88043124a)) (q (w 0x2b3c408893c8407 0x2a7418e8a7d08ee 0x60a106cc531216 0xf8c1f581611a66) (w 0x9c40b0c31d06e6 0x314c10687ef0d26 0x268c25c86190406 0x5642e185f112f2))) (q (q (w 0x265c4da89bb010e 0x312c6b7415986da 0x80e41c89791312 0xbf44d186190d19) (w 0x20244bc420d92ce 0x242c1018925132e 0x90604389bb06da 0x124c53e820d0001)) (q (w 0x26ec49285d1136a 0x80c1208acf135a 0x21c4dd836d1216 0x343a101c159135a) (w 0x2f2c63c8b75113e 0x25e402184a7127a 0x26b42e881df0a12 0x8364dd8c8312ce)))) (q (q (q (w 0x26246258fb312f1 0x26ec04385d1041a 0x3eca106c9ad06da 0x25e44c48c4b0b9e) (w 0x80c10689251072 0x21c1b68159135a 0x520acce771376 0x80e1a483b30762)) (q (w 0xb0a106c3ef0d2d 0xa742c882b900de 0x18e40ed819c8483 0x303412087c1044a) (w 0x2ac265419d853a 0x13ac0b687008157 0x3c20edc5031bba 0x2952112c17d05fa))) (q (q (w 0x142451942418bee 0x1d3a14cc0ff107e 0x16246ca43b38a6e 0xfae15586ae87c7) (w 0x258449b8afd1305 0x153c4c843ef920a 0xa2435a85ba8933 0x19741c786a4894f)) (q (w 0x14ec36b41b98372 0x44422880a2871f 0x6fa088c149028a 0x149a05dc1790176) (w 0xd3a0a2c4e3178e 0x303403741bf823e 0x33fc3f48a1a89c7 0x23522adcdbb042a))))) (q (q (q (q (w 0x1c1c19945bb8d6a 0x277232bc6110412 0x56232cc8a910ca 0x56673b86330e2a) (w 0x399232fc3190f8d 0x3a9c10e46a582b2 0x2dfc4c346f99382 0x338c1404701932a)) (q (w 0x1c1e35988e48503 0x19402286b32041 0x11c024806100c6 0x1c9635a88e88e47) (w 0x19402290210e2a 0x11c024806100c6 0x1e9658688bc8eeb 0x19402287252041))) (q (q (w 0x11c024806100c6 0x1e961c087a48f8f 0xd4c1b98fcd1189 0x1fa630c88d48fcf) (w 0x21c04180850d2a 0x114030885d0d12 0x11c032804900c6 0x238431987c68d2b)) (q (w 0x20361b98f548fe3 0x1c2c74e87e70f49 0x231434a82fd0fee 0x124c40688e11182) (w 0x1c8c47287750c66 0x2cc34ac8b50f8e 0xb0419186948f4b 0x1a5639188e50f4a)))) (q (q (q (w 0x22f23d2c2ef0d7d 0x7ac17b88c508ee 0x1ad44748507116a 0x186434987ef0e96) (w 0x17b447080871192 0x21417787a50b86 0x1a540cf81df0106 0x1843ba885d2042)) (q (w 0x1940248063008a 0x186434941eb808e 0x23a431988e1010e 0x32743a587ef0d6a) (w 0x18442e8083010a 0x1940248063008a 0x18cc39247a5808e 0x7ac3d285dd11c2))) (q (q (w 0x1148108695033e 0x124030806300ca 0x40843838775008e 0x1840318065008a) (w 0x22f20f5c0470092 0x3fa17cc2f90536 0xa6c17c88e503be 0xbdc45a42f983d6)) (q (w 0x7ac14d88bd05f2 0x29c04886fe85f3 0x1fbc39a80f301e2 0x18643d286930346) (w 0x29f42e184ef2042 0x20441680851452 0x2174438808300fe 0x124031804500c2)))))) (q (q (q (q (q (w 0xfb417c804700ca 0x1a2404381eb1672 0x176445a407f8eea 0x230414d88bd0702) (w 0x2322048c1eb053a 0x1fa404886930bd2 0x1a24043807f118a 0x1dd442e8083010a)) (q (w 0x124031804500c2 0x1fc445a804700ca 0x1fc39188e480ff 0x1c8c07f88e480ff) (w 0x7ac0ef829b00fe 0x22f45fa8d9280ff 0x2d2c54c8b530362 0x33943f58a410fde))) (q (q (w 0x18cc470864b0ba2 0x1fc46b85bb11d2 0x11c03280450092 0x24646a806100c6) (w 0x233445e8a351189 0x235c40482f705fa 0x194022804900fe 0x23840308063008e)) (q (w 0x23242dd88e90c66 0x2d40068086814f 0x1dfc34f86970fce 0x167c29b852b0fea) (w 0x23342818a7d118a 0xa6445a8809014e 0x17440ef8083010a 0x16ec474863311c2)))) (q (q (q (w 0x114024807f11ae 0x184031804700ca 0x244522407f9192 0x1fe46a870700fe) (w 0x3aa041c29b08f1 0xdcc7384091816e 0xa8c6e040a78536 0x152c2a98a4481d7)) (q (w 0x68e2a58c5881e3 0x2ed446680f104d1 0x1afc45a8315117a 0x17c404080850652) (w 0x1fc45c872311ca 0x1c8c41c88e48103 0x22e2042c07f1172 0x2394284807f05b6))) (q (q (w 0x85c0d1407f8e46 0x1fc45a84f51192 0x114024808111ae 0x184031804700ca) (w 0x2342022c085119a 0x1c8c472804506da 0xac38e40458f8e 0x2f200cc0450032)) (q (w 0x19cc2c485b9093a 0x18cc4c840478be2 0x1dc10186608093 0x2bbc498406180ea) (w 0x2262031c97d11fe 0x13c462d40658d66 0x16943eb8a2f111a 0x1fe018802f0b86))))) (q (q (q (q (w 0x229431986b51159 0x226203fc89900fe 0x137a040c8ad0d6a 0x22c42a9802d0062) (w 0x192c2d440858006 0x222205ec02f0062 0xc5c4408c65155e 0x45c00040f18a12)) (q (w 0x22c4017802d05ae 0x14ac28f41178006 0x332c0be80010b06 0x45c4408a391112) (w 0x21e454884f506fe 0x228405e88a501e2 0x1d943de881f14f2 0x1e8c3d38a9d1406))) (q (q (w 0xbc0188553010a 0x1fe00188b100fe 0x22a2042c5c71131 0x1fe03f806580ca) (w 0xc42a587d309bd 0x1fc44a802f005a 0x2294319808080ff 0x1fc04288a88103)) (q (w 0x2294523887c810b 0x1fc44c85c50b96 0x2242d2407f810a 0x346412e856a810b) (w 0x2202044c35f053a 0x1f643b282d3061a 0x294c2e182ef06b6 0x2244017802d176a)))) (q (q (q (w 0x227203fc06500fe 0x2cf205ec07f0bbe 0x140c54088a50766 0x22642f1802f0056) (w 0xbf403f889d111a 0x2d8c43c80bd10fa 0x2262015cd971112 0x2af4017cc5b0bb6)) (q (w 0x152c27884d70f46 0xb40188003112a 0x1fe040802b1122 0x1e8c55e802f0101) (w 0xac448802d09ba 0xac44885530062 0x2244278807f1162 0xae032888d0056))) (q (q (w 0xb6151836902a5 0x24a017c5e51615 0xc61998337025a 0x16d2032c0ef09d5) (w 0x1fe52089eb183a 0x260a040c1691545 0xb92049ccaf1402 0x33b205ec2e9020e)) (q (w 0x13bc21a40f182ce 0xa4c33381dc820f 0x45e61886c5064a 0x2a743b88e8111fd) (w 0xb5447c412d9696 0x173c4b841a392aa 0x255a0eecce7134a 0xb547fe41eb8f2a))))))))) (q (q (q (q (q (q (q (q (w 0x702101d0171b9e 0x11457141c1808a 0x11437b425d8056 0xb5e02287128527) (w 0x19e015804500cd 0xb6e01580450e05 0xbe6022802b0e35 0x53e0158045029d)) (q (w 0xc5e015804513b5 0x31aa194c02b0de9 0x310a1adc0450056 0xac0bf43b38056) (w 0x114015839882ff 0xac02289ec8733 0x4de0158136886b 0x11e60158045189d))) (q (q (w 0x3fda24ec0450df5 0x3cf226bc02b008a 0x11421244df808a 0xac07e44258056) (w 0xac28e40fd808a 0xd5601583548a3b 0x1b22d4c045140d 0xd8a036c0450056)) (q (w 0xac0974363808a 0xac5f7412f808a 0x1141c945b5808a 0x11409843938056) (w 0x1143c5402b8056 0x2ee02280ba8263 0x244a022c0450cb1 0x246c48f88f1097a)))) (q (q (q (w 0x25da25ec915122e 0x25b2225c9870896 0x112c49145b9a09a 0x16ee17c82928897) (w 0x360209bc231026d 0x68c4b4423186fe 0x171e46f897e8347 0x17663258a891901)) (q (w 0x264a16ac2d512b5 0x2614723854b0006 0x199e08f85268cb3 0x8c2327c64f1fd1) (w 0x8c617482e70362 0x11245ee811100bd 0x44608e834b19fe 0x223a0c7c18f1361))) (q (q (w 0x5bc08e83510336 0x66e15580770ad2 0x5b410a81110e2d 0x4460cd82ab02de) (w 0x87c1d1836500c1 0x66c0888be119fe 0x44608e80030556 0x3d607c80f50999)) (q (w 0x87c769824b0859 0x11442c787171b76 0x1aba0cdc11111ba 0x3fe40b7852907fe) (w 0x444009819b053a 0x17aa088c075023a 0x25f208ec5c303a2 0x197a0cdc8ff09f2))))) (q (q (q (q (w 0x21c0c741d18352 0x51608f8144831f 0x38c43598f6d1315 0xe8e2c88612842b) (w 0x25b42158ae50f25 0x23fc455817d0602 0x10b64ce86b71c4e 0x2dc4e38dfb0861)) (q (w 0x2a74539886f0d72 0x30419444498d6e 0xcdc108821305f2 0x11e2060c2930732) (w 0x37ec49842f982ee 0x1ae44cc891905ea 0x25b42158a9706ba 0x2dc19bc99d0d6e))) (q (q (w 0x25f454e8a7310de 0x11e227cc6b312b6 0x32ec1ea83d9070a 0x13e43d6877b02fa) (w 0x215447f819b0602 0x1acc4ce895b128e 0x66c05984ce8337 0x266c22c847f0876)) (q (w 0x1c543198f0106a6 0x1b4430b82150daa 0x31545d886b31542 0x66e10a850d0d66) (w 0x10ac58d8b7b1009 0x23fc18086b712da 0x2894359899d1c4e 0x1b4410a850f0daa)))) (q (q (q (w 0xf66359895b0336 0x66c31986b30859 0x2a841ec86b312b6 0x23fc4558b368337) (w 0x2db427d8ae487b3 0xbfc27cc96d085b 0x1adc6f189190862 0x10ac27f45298d66)) (q (w 0x267435b852911fe 0x25b2294c6b312b6 0x1ae44028b930c5e 0x378c47f88ab0602) (w 0x14dc4b645698d66 0x23fc45586b9100a 0xbfc4ce86b70856 0x1a56359895b1232))) (q (q (w 0xfd40678b3900e5 0x348428284e709d2 0x10ac2b486950166 0x1adc4ad85290a92) (w 0x2b842a18c8f0a56 0x1acc319899d0336 0x27c261888280e7 0x13b427380230492)) (q (w 0x2b6450e853d0dde 0x2b842a48289158e 0x307c17784f88047 0x10ac50e853d048a) (w 0x323c570852b0d6e 0x1434011899d0a86 0x85431980730d66 0x369c36940238336)))))) (q (q (q (q (q (w 0x323c57080b30636 0x2042039c19b0a86 0xc644988431161e 0x92460f80a705de) (w 0x23fc35b8a1d048a 0x323c4fc899d00e6 0x8544be8ae10a86 0x66c3598023138a)) (q (w 0x18cc224899c80e7 0xc045b487bd1262 0x25f429588ff07b2 0x271410a850d18aa) (w 0x66c039895b0046 0x2ccc4b640cf8d66 0xbd40de8b2e8513 0x4084149872f018e))) (q (q (w 0x5560aa8855086a 0x32ec0aa845f066d 0x4146518813128e 0x8b42a1852b0a2e) (w 0x394039895b15c2 0x1d7c31980cf0166 0x13541f9848d14e6 0x315454e84d9016e)) (q (w 0x66c4e282150a1a 0x1ce359802312fa 0x1cc3a387bb0511 0x143462a897d0a56) (w 0x26740cd8023042a 0xa22039c6b30c66 0x18cc4ce80730f7a 0x14ac011897d18aa)))) (q (q (q (w 0x85428686b30336 0x1e4c17c8b088047 0x1ce3f787bd0bca 0x33e248848d141d) (w 0x2c9c12e85130181 0x1e0448740c18872 0xeec3cd4155924a 0x1acc01189a08337)) (q (w 0x134430340238d62 0x248c40d8b34837b 0x26844bb85e30bb6 0x25da10ac023137a) (w 0x8544d589a10b92 0x263464f8932842b 0x327c49b42899202 0xcde48289831322))) (q (q (w 0xcdc2f48ca112d1 0xf6675e85468777 0x6dc06180c50089 0x30e16782d10366) (w 0x1d1c26c82970a2d 0x3163de87bb153a 0x6ce73685c31f6d 0xb3e3e48aff1599)) (q (w 0x2da40ac80031315 0x25f2218c95b05aa 0x23fc04a8431176a 0x24c435a831d0646) (w 0x170c3e480958d6a 0x2b3473682cf0366 0x8547368b1f0367 0x2c7c56642158b86))))) (q (q (q (q (w 0x24c2167c5c30c66 0xb3c0c5444985aa 0x153c59189928317 0xd8c18b445f8a92) (w 0x123631989b686c7 0x8c10a82cf0316 0x136414b83348317 0x4ac54e87450352)) (q (w 0x2a4459c881f103a 0x41c26786590816 0x258c1c38543130a 0xc62a412b8166) (w 0xb540be815904d2 0xa342c2421592b6 0x5473986ee851b 0x31459b42978ae2))) (q (q (w 0x8861108ae0818b 0x19646a08b6f137d 0xa840468887130a 0x24e414e894f1242) (w 0x604167c9070536 0x1abc15880b30046 0x20520c0c0b500be 0xb5621087b7098a)) (q (w 0x26140c0875b12c5 0x294059890705aa 0x253c59c84371cda 0x1abc14d8939053a) (w 0x288447141818046 0x2044483831f1392 0xcb44df80031326 0x1d8c3af8727103e)))) (q (q (q (w 0xa744a78b39165e 0x1964177829b1272 0xc6416742d589a2 0x6c416a89630636) (w 0x26da167c6af0046 0x2a0c4fa86171616 0x2cbc26087611e32 0xc7c4b18975102a)) (q (w 0xa8432087b70632 0xb3c4c287b10842 0x6c40c082c505de 0x253c59c84370316) (w 0x1abc14d8939053a 0x6067368c8f0046 0x2a743de8b330919 0x8f44e4852b09aa))) (q (q (w 0x8c4c289750cb2 0x103c1fa8421058b 0x2ce473681810b7a 0x108428541818d5e) (w 0x133c26487b70166 0x2ce421b85430816 0x13545a280c2859f 0xbc44e4840f0876)) (q (w 0x184c49088e31362 0x264c11d8249035a 0xe04780853b15c2 0xa744a7843712c6) (w 0x60449c8b3907da 0x1abc14d82cf0cb2 0x8ee26880231cda 0x238c20783f50589))))))) (q (q (q (q (q (q (w 0xabc59c85450706 0xb3c2688181056e 0x39b411d86af0536 0x3c6400f8474855f) (w 0x60414f823b055e 0x8ee73686af059e 0xa840d68ae11e01 0xb3c0c0823b130a)) (q (w 0x60673680230d5e 0x2b1418c8db5035d 0x36d4570423b9106 0x162c03786ad055f) (w 0x4046ec42b78b1a 0x1bc73682b7099e 0x6060c0858d0b16 0x1c9c32c88871661))) (q (q (w 0x24e44c28afd0ec6 0x1b5a15bc023120e 0x6b4570805f1b5a 0x44c6948b5f0656) (w 0x1bc15b894f06d2 0x8c4b1858d0b16 0x223c15b894e858b 0xb1405180e102d6)) (q (w 0x16342c5806f0d5a 0xade01189630b12 0x10f421c84350a2d 0x1d7429589930e8e) (w 0x132c6698a9b045a 0x3e449081af15ee 0x2d7c1618e9f05de 0x1bc356899f10ca)))) (q (q (q (w 0x16244d8858d0b16 0xd6a07cc0b70046 0x1e7c54e874507ba 0x3584083899309b2) (w 0x3e41a98c8f0a86 0x10dc43280a3016e 0x16342c5806f0d5a 0x19644c285891362)) (q (w 0x3f207cc3810046 0x264c4db8cbb0c32 0xcb44df80030c66 0x2e4c40e84d512ea) (w 0x41c54e89f50e52 0x1dac3b6876f0e8a 0x323c19a84590a86 0x267c432818b06a6))) (q (q (w 0x24e41c08659130a 0x14d406141078046 0x264c21e843b0a2e 0x1b5c1c780c38a56) (w 0x3a7c177892108ea 0x4140838b5f0586 0x1bc356838101f2 0x16244d8858d0b16)) (q (w 0x8c32c8939130a 0xdfc08280c281f3 0x1a741a781bf0dae 0x24840d7806b08ea) (w 0x35346948e9f05de 0x196407c894f06d2 0x1bc3568939056e 0x16244d8858d0b16))))) (q (q (q (q (w 0x30e0118963130a 0xc2c0668de5077d 0x3e62c5858d0d5a 0x264c32c88870189) (w 0x11d404d838f0a56 0x1bc64782c3035e 0x1e8a04dc907130a 0x165c49540c593ea)) (q (w 0x24dc479890d147e 0x2582083c9311252 0x1dca0dfc0490126 0x60215bc181163e) (w 0x29ec36842c5963e 0x162c03782af099e 0x2c2a157c6ad0b1a 0x6fc16ac4b90c7a))) (q (q (w 0x43198b3b020e 0xcb661d8982837f 0x27d4385849f025d 0x1e9c48b898f10a2) (w 0xe04451854b0f46 0x245413c8968825f 0x28fc196812f11f6 0x6fc2478c5503d6)) (q (w 0x14ac52180010316 0x18cc0438ae1045a 0x124c38a8dd90c2e 0x103c51484cd09de) (w 0xadc14f8a6d07ea 0xb1415786af1672 0x1b0a097c18106da 0x1abc09782b10986)))) (q (q (q (w 0x1afa097c181055e 0xfd409784cf0562 0x2ce415b829f14da 0x60416282af0d5e) (w 0xb1415786af0542 0x2b82097c181156e 0x18520dfc6d7049a 0x3edc156424d8cea)) (q (w 0xa8635a8b70853f 0x229c47f84311261 0x373c28481bd0d6a 0x112447f42b78a06) (w 0xc0ac829f0d6a 0x373c2848b35056e 0xa7e186831d0a06 0x25415680030151))) (q (q (w 0xc741868321053e 0xb16284850309de 0x1afa1adcb8d18ed 0x4be0c0812f058a) (w 0x1dfc5ce86c9045d 0x25b429b84b90fea 0x1ad447f891912b6 0x36221c7cb35058b)) (q (w 0x1fd43a78b9d0b2a 0x1af21eecd0d0a6e 0xf72097c181025e 0x26842f68b350316) (w 0x17c4491831d12ca 0xc8c484812f12ee 0x85625c82148303 0x62c59a82c50301)))))) (q (q (q (q (q (w 0xc7409785ed0be2 0x8544be41818646 0x1d82162c931042b 0x21ba1eecafd1852) (w 0xf744ac8b0b018a 0x9e21eec4f7017e 0x255c48a85970a1e 0x62c16283dd12f6)) (q (w 0x20440628bd084f3 0x25ac4b6891312aa 0x3f62062c27912d2 0xcb44b0897309e2) (w 0xc5a062c0c51306 0x14c4385817706aa 0x10ec24f87f7051a 0x152c5bc827f0872))) (q (q (w 0x240c27884b91616 0x23f447888f911f6 0x20d447b8fbb195e 0x21c0c580c511fe) (w 0x15ca062c001020e 0x185c0628815055e 0x124c7b687151bb2 0xc7418683230302)) (q (w 0x4bc2f685f105de 0x395c27241818d82 0x23fc48c893112da 0x396c27b8c7684f3) (w 0x9e435a890912ee 0x9e60ac8dcf0002 0x8aa146c1811cd9 0xa6c4fd86af0b1a)))) (q (q (q (w 0x1bc2c58b988457 0x2b8436a421b8436 0xda4694821b055f 0xa3403582670456) (w 0x16342c581448457 0x14ec7e78b9913f6 0x26c42c4824c828b 0x26fc31989b70116)) (q (w 0xa344cf8ed7076a 0x8c0c08921086e 0x16c04d424d86fe 0x59c07881250252) (w 0x162c03780a28137 0x334a078c6af0b1a 0x3c40b3809b1cde 0xc1c4b1822b049a))) (q (q (w 0x16bc6fd82ed05d2 0x2dc05f89390536 0x604483828d025e 0x3d12094c4d10046) (w 0xc1c4b1422b8a76 0x37ec17682e90136 0x3c204dc29b02b6 0xefc35740f18536)) (q (w 0x26c07882df049b 0x8ac14d812f0b5e 0x8c0c0828d086e 0x3c603784ca8137) (w 0x132a162c0dd1912 0x26c17686af0dfa 0xf7614d812f0b5e 0x2f4c6fd816b0589))))) (q (q (q (q (w 0x2cdc4b142c587ba 0x3e5404d82e5060e 0x19644378a9d0f7a 0x14ac2a18ae1191e) (w 0x4bc14d85af058a 0x264c09484d1120e 0x60421b828d0456 0x16d4396409b8046)) (q (w 0x8b443282f704ae 0x1d947ec896315c2 0x145c0858cbb0f4e 0x1964408879f0e8e) (w 0x95e29584d10046 0x258c12b8c691241 0x134448386591fb2 0x8c49c8993129e))) (q (q (w 0x258c32c8fd884af 0x26c49c82571542 0x10dc146894f0456 0x13440118181120e) (w 0xa345d8809b8252 0x21d416688128457 0x1e7c3a38517020a 0x2b844c986591022)) (q (w 0x8ac29585430a76 0x8c0c089071272 0x26c1b4829d09a2 0x86c409422b851a) (w 0x1d1c28b8105069e 0x2b8432c886f0f3e 0xa74268852b0a86 0x5144c986d506d2)))) (q (q (q (w 0x26c14e83690456 0x4a414681810046 0x26e0c084d1110e 0x26142d688150519) (w 0x4bc0c080230136 0xa6c70886ae8253 0x26142d684eb0252 0x60409780230136)) (q (w 0x4a618f8e228137 0x4a40a2c6330bf1 0x86e2a18ae1191e 0xa3404d80b31ada) (w 0x54a04dc12f0302 0x2cc10d41818536 0xda4095894e8437 0x26fc78086d506a6))) (q (q (w 0x142407c80c28257 0x18ea061c09b0a0a 0x323c78c82b50252 0x2ce416784cf07ea) (w 0x4ac06186af053a 0x86c0a285ef0166 0x26c2848505086e 0x1b5a061c12f0046)) (q (w 0x30c095c373003e 0x1424097821b028a 0x26c2848e6d0136 0x30c285809a8187) (w 0x8ae0d48eb08437 0x3bbc06b8dfb0289 0x516357858b1cda 0xdfc179850f0c6d)))))))) (q (q (q (q (q (q (w 0x1bcc49c8993136e 0x2dc06b80030c66 0x152422f84ed137e 0x253a12bc023086e) (w 0xd4c1b483d50702 0x16143e2870b03f6 0xbcc2f789b70972 0x258c0be89391e2a)) (q (w 0x258c12b8145120e 0x162c2d582050476 0x241c27786af1cda 0x25d409785ad0186) (w 0x86c77780230136 0x13042058f00828b 0x51459c87b71cda 0x4bc21b821b0b5a))) (q (q (w 0x185c06241458136 0x290c7b687151bb2 0x9e400182b6818b 0x2e3428180c5166a) (w 0x1dcc35d83bf0bda 0x4bc2f880c30136 0x58c37740c5828a 0xa5c20583af06e2)) (q (w 0x2ce42d8867d0f6e 0x1bac20f8d1282c7 0x2340b185c11bd2 0x17c41df85031a82) (w 0x2b82046cb390d76 0x58e0b08aa1048a 0xa7404682791bb2 0x140c3b980c5049a)))) (q (q (q (w 0x30c0a286bb0be2 0x23609784370136 0x2efa04dc05d0f0d 0x13bc28289850cb2) (w 0x62c0118d6d12ea 0x287456e81f08187 0x31673680b31542 0x3e040cf8d5f129d)) (q (w 0x6ec3a887650566 0x20ea097c9a91272 0x5165a987b50c82 0x258c195812f0fb2) (w 0x241c31989b7018a 0x6ec0c584370166 0x39b4490893900ba 0x316011808d1352))) (q (q (w 0x6ec0c584370289 0x4be011808d1352 0x3e040cf8d29129d 0x1f643a8876503c6) (w 0xbc431989b7025e 0x39b44cf89390376 0x516011808d1352 0x84c0ab80b90089)) (q (w 0x253c10889fd05a6 0x190c48385ff05de 0x369c14e843d0876 0x884396853d0c2e) (w 0x6ec0118aa1143a 0x1f443ec87dd0eca 0x258c4fc89b7025e 0x2344d480c5028a))))) (q (q (q (q (w 0x248473686a71326 0x2b2a022c0231272 0x1eac5a585950fde 0x2344d4818b16a6) (w 0x9fc0118939133e 0x4be38a89b0818b 0x258c06281458c86 0x2344d489211542)) (q (w 0x39b40228ae10046 0x36540118e6d091a 0x241c2cf8974808b 0x248404689a902a6) (w 0x323c29580450d5a 0x39b431989b70a86 0x18444d841538046 0x9243d586410c86))) (q (q (w 0x24e45b2819f00d6 0x18cc4db827f02a6 0x10dc2a18ae1191e 0x39b404689a90316) (w 0x258c02286ad1242 0x163c2d941538046 0x30c4d8832b0b22 0x24e406281bb0c86)) (q (w 0x1ab4490808d1352 0x54c0118963008a 0x1b5c23a82c28187 0x1dfc29b8974818b) (w 0x241c062835318e2 0x163c037886b0616 0x1ab44908e6d197e 0xb0c0d08906818b)))) (q (q (q (w 0x100c2cd819f17fa 0x55e0c58023099e 0x1a341a988b7129d 0x2cc48382fd18e2) (w 0x1c2c50b820902ae 0x1fb43fb87cb0fba 0x186432180330fde 0x62c06180c51362)) (q (w 0x24844cf808d1352 0x54c4b180450d5a 0x8c7368633136e 0x144c12e812e8067) (w 0x1d143a383350666 0xe1c22f8781103a 0x10dc1a98369129e 0x39b4353899310ca))) (q (q (w 0x1b5401189bf12c6 0xce73681530066 0x253a061ce6d1542 0xfcc0828435180e) (w 0x6d428b8c8b1272 0x1d1c4fa8b531016 0x207c40e88211696 0x10dc325845f0dba)) (q (w 0x2344d488650316 0x26dc4cf86a71326 0x3160118e6d13f2 0xe5419780b90725) (w 0x285c4fe82d30426 0x1f643a287dd0eca 0x253c0dd8e250fa2 0xbbc1838b011272)))))) (q (w 0x8fc21e843b0c86 0x26fc50e872d03e2 0x14ac570822d018a 0x39a44db89070186) (w 0x1ab401989f906e6 0x2344d48865008a 0x267c73686a71326 0x19c0231242)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711630906),(1,2089179),(2,8782516118614831367528893548584985),(3,1049465171914481850),(4,136903023509662),(5,4685968440714922221590),(6,1139539913106489500),(7,981874339568910491),(8,981891933634003099),(10,13825851550),(11,574474002033229249557520736392),(12,23576857594774246886965257),(13,1261091464453488645),(14,195720318353413),(15,130307631620265),(16,15704498285),(17,991307),(18,140203706032311),(19,4169450608248899690569),(20,13909390027611965939753),(21,479136349816036518173668291441835118895108),(22,139100771770521),(23,13577348635934931648585),(24,94911081208764017685118999),(25,16644374603),(26,873798943896756375),(27,128650444644424),(28,12986922203042607013913),(29,99136972084698533870510148),(31,6653284013773808877105283510632472),(32,1245321),(33,1376393),(35,1148554809949610153),(36,139102851563610),(37,129208120000695),(38,855785096552456355),(39,1148547113099411639),(40,139104060407995),(41,136902083813512),(42,309519165960660268824035516457),(43,15772172437),(47,13691617436),(48,76773873942032803291283615),(49,103371053603253043902218310),(50,8043753311867665350811),(51,222656339492894),(52,140203706032315),(53,11476992165),(54,38085258972482823352860702),(55,13020446869),(56,1040444776573755561),(57,571694483292792574144806205945567454134276),(61,69520023853916902279889046),(62,1540297599121809430),(63,1022615247725636703320915902558),(64,131406606549147),(65,140200686051494),(66,31435871654542306642804758),(67,136905305702511),(68,1148536115433005240),(69,38387564218865824484016169),(70,1892427),(71,13020446739),(72,84630378541953475510697992),(73,5050914267209786748025937901084727),(74,75264524646616313688932477),(75,106663500767381),(76,106663500800149),(77,138553297944749),(78,77078356133926475786576055),(79,819753549076562071),(80,13208922725547043045482),(81,7158138430403755819156),(83,139101174423716),(84,5111707026661965091489030016565336),(85,990910678297755801),(86,9408686257138100986029),(87,13020618931),(88,120411020042393),(93,147290334891500605585932112537883296228380032330810402523547099140),(94,64684320575458385446854808),(96,1220079938601632886624118534208677176427077965619757156190947039698948),(99,10256632915856673923090),(100,10256777044239291965461),(101,873787398823288983),(102,873798943896707223),(103,31435871762646292033560651),(106,140203706278047),(107,968380584794800279),(109,819744752983539863),(110,963859941059395735),(111,963877534856052887),(112,963870386419859607),(113,117659959255191),(117,869297544769233062),(119,119857237680279),(120,120960776159394),(122,107764555915415),(123,120959433646231),(124,127008828219545),(126,275402446795499807081826725030768659699757971224625156),(127,136901412847769),(128,15906660549),(129,927847638459932822),(131,72543445248132493459259446),(135,128658363621485),(136,14698373279),(137,873801142919995547),(138,9408920470160737034395),(139,9187564045425605877929),(140,873801142920011931),(141,529896372116492793978941014036),(142,6494033127949890166889),(143,986394983572717723),(144,109417084915129651676692554),(145,981891931754954907),(147,1148547663124029642),(148,846771849044107412),(149,1139537714083274921),(150,1042391456318183166034307522615),(152,188186230407953749620159610884),(153,7084306412612870471737),(155,33852800929542432855728158),(159,828760198776864920),(160,105565801160859),(162,9335169459982902878311),(163,1139532214310314133),(165,14630723674),(167,217708537167902),(168,1396146674501689375),(170,115461787556948426411745320),(172,17047691390),(173,117658147291287),(174,111225344855139287552237609),(176,1139547607875846296),(177,1139547610828775576),(178,136904433131668),(188,12986931216290182045721),(191,23576414872910430543773720),(192,12617965721),(193,88521290514584),(194,105563922088092),(195,105563922071704),(196,1342130966160039973),(197,860235),(199,1080992561953177711),(202,130857387475107),(204,38387564223372724122755113),(205,140201558532279),(206,4827795387008766153184515825402020),(209,7896071238247550353463),(210,16912810024),(211,9187514477238241476767),(215,94569275629730),(217,138549740413033),(220,4685936921013544935465),(222,623987673341370118847035482199),(223,9335115454174998118564),(224,255039224581488759049782706180),(227,13245226149773696229417),(229,15436030057),(231,1148518522038804630),(232,106115422822563),(234,927847638929727662),(235,571996610686721521227194974366),(236,1035923583082487970),(237,9187446934790716440728),(238,911196413097328876616392999018),(242,136903760986136),(245,117660629852224),(246,7121289991998116544671),(248,9335119975917708312728),(251,74962256325246109491970233),(254,70427898832761641369804948),(256,1148554810352132289),(257,9298122889033189154871),(258,15504007317),(261,15436030054),(262,314470926191642823709529079856),(266,616558824179527445603452117017),(267,1589827299418234953),(268,75264303209102596143120536),(270,108208159050418552149180486),(272,1139541012685144212),(274,84628054292737532555870216),(275,9187559541825240227952),(277,100616656674964),(279,96722920871109212194504764),(280,3732416506929019375277651251748958),(281,13577312605488242360365),(282,631420149132809441467375648930),(283,5571488715797311307838),(286,136354207547588),(288,9187559539076192731304),(289,58035449946521208748359848),(295,1080969474960334912),(298,1148554809949479105),(300,1396176911138742319),(302,856686849419560108615469981700),(308,3468379743009133297689),(309,9408924975959455178939),(311,131405465510039),(313,11806208973588639588377),(316,628949711471051322581172158616),(320,945878073062303178507988336680),(321,11474370266987869167657),(322,11216124835161333661736),(324,569518311243743382443578286145),(325,5172631015917117855879640680562840),(327,9187518997881305718936),(328,97868078973093),(329,1747438439814627332),(330,72846562326908869656559784),(331,140202095526046),(332,16711483545),(335,9298280541413795635385),(336,539806541744162676417783373912),(339,118210252169369),(341,13020651699),(342,76776087668417987796467836),(343,16980082860),(346,9408897950511454011578),(347,76171514096174374027968625),(348,118759940907193),(362,279807698323500490395237417033),(363,1769956437951479812),(364,15503646869),(365,224855362748446),(366,5152326321277028057713864044576872),(368,732894659248564759864371519496),(373,16644571200),(380,279798025736176287515989475332),(381,819738703186133049),(391,7121298996998348071081),(395,215509513912350),(404,1751936541212688388),(406,131955757547615),(408,1724945184716423224),(411,594277113210177731492743872577),(412,1121496923670569111),(415,77078356174462170967842984),(426,4382532011717853905142556598740806126390181892),(429,42208100593004781189355506925356957784),(430,4464621031974131736617),(432,8744625990132565426349),(433,193141618117443482436774379524),(435,106115422937245),(438,16980582619),(439,9187564044873366478902),(440,13691789501),(442,139101912703165),(443,126455112474729),(446,1135019818925662394),(449,7527140877967991996564),(452,96718234826095758131191840),(453,11806208971939909074975),(455,76171181937660516224704616),(456,210015244263455),(460,314460346836157933512206548996),(461,9372081014206616182887),(462,12617982822367774367769),(465,1062978718233084067),(470,871574472272491429766374293590),(473,34155142983842989261160452),(475,106394106067088562367316060),(477,39881261968737444220050350866562555945),(479,127008828227752),(480,1144019871287689398),(481,136903627628703),(483,103366643761306),(484,1135043461243666541),(486,12987079853769784754256),(487,623991300930530754469681102972),(488,911158025053409130018987515937),(491,136905372786871),(492,9298154428527721988260),(493,136903626825797),(497,15772475575),(499,4612077867333056913433),(500,72544183289049821477699648),(501,15168192699),(503,767595367802183902929842208827),(516,1135026967226851414),(518,13691822274),(520,12617996333166656823363),(524,345765104620059533196573591962122460659864),(525,5679530306268527865194573107240968),(530,500914421684391887159832337281681493032964),(531,819747499278868537),(532,126458200121538),(533,16644964457),(534,36574175475929235361177656),(536,75262716271145516704129049),(538,225328059175747842285173432324),(544,71939425195304683101012163),(549,76170222598873494298878007),(551,1148557009912381633),(554,8523382158137434161310),(559,9335169505063819214943),(560,105563317403681),(561,1585318751787130912),(562,1585326998124339232),(563,864793395251150911),(564,13577312605488242335813),(565,11806407135271382786080),(566,128452353245149422426865732),(567,623994323245079793242580648048),(570,130303403532450),(571,76473413397076571319500952),(572,279798025736176287515788148740),(573,1085498367650930864),(579,111234383782268798545731663),(580,14094897809208094949455),(581,13208364209916567281737),(582,139104864895088),(585,16980582587),(586,115461787854225593566183548),(587,210015244378174),(588,1080983765860089951),(590,188186230592479744849797677060),(595,139654889947231),(599,12101532534548770398216),(600,1400689308939542583),(601,1148554810352132283),(602,99136086627472196728594502),(603,257518127749484415953385586710),(606,594280740135354651955925344296),(607,72544330826969766650527942),(617,4868357730335917158780573848526912),(619,500914421684384451661505010528647624491012),(623,61146779985817826301106511651669286921),(625,129204562968725),(633,12987052815129657401376),(639,4464580491882179076121),(643,16711614617),(653,111225344864161332294328365),(654,53171411944247781251359023818839785476),(655,1058466873409495223),(658,4868357730335917113768215262511160),(660,76473413496160157006807132),(665,136905372475545),(667,15827815362137224978457),(670,16980123801),(685,5050867227003251653283759158345880),(686,72846340961476385917362334),(687,871585957067777768743332667465),(689,13208377720165559099439),(691,911193389232974114674956894310),(693,140202699579566),(695,139652943790294),(696,122609909481630),(699,14630756442),(700,103372455555787252061364249),(701,71939609631215274062962839),(715,34155881069794665024528409),(716,14094456518567757906007),(719,34155954847763760607993881),(723,1080969476504428716),(724,59485062437015710193541775035629494276),(726,128108608544967),(730,264946674236686412472698241028),(731,9372081028507380973679),(732,3800479686979351814169),(733,23576857594774246886965252),(739,767592345487634868557942292582),(742,995399983804268701),(745,77077839584549566758142111),(746,1067474072462786715),(748,38387564200847579495866393),(751,16711999657),(752,76472601789873624123146395),(755,111225640025578958186094633),(757,11275280489),(766,4685968450062046019646),(769,16711901337),(770,71032546349635027208650914),(772,72241988714110318246510746),(775,871582331692271468410621853761),(784,111225787599529900138569769),(785,4169459615997910245449),(786,66195846802872544347209876),(788,128654538793125),(791,12987016785231851560985),(792,140202632241335),(793,2072817),(796,1071985916682657955),(807,111225344855152483705036847),(810,115461049714214774791528542),(811,777503422473932403050516283451),(812,136353804124255),(815,106115422822564),(816,628931575333132726761755623594),(818,132507192090782),(819,8117553791814291906722),(821,132507192058014),(822,2064456),(827,34155954856781406968406089),(832,76776087785534671073640535),(833,8671010170415783395503),(834,1144019870952112191),(835,9150269673678358126647),(837,6490997537323502481006968720310328),(845,1135039063399309484),(846,104466155413652),(847,136903963369620),(848,1121528264047124648),(849,1085498367650939056),(850,2080894),(851,2031835),(853,1144028117692047546),(869,69955795916627173201314239025431674971),(870,5111736730573446934779106085896251),(871,8634080632029593223327),(881,14093884489946221781051),(882,579410950118638065931665465409),(883,112162736734356),(884,1544786355140821024),(888,1135044008248049750),(892,886441844216090787694945042502),(894,127008827957397),(896,846827157241580085953939832902),(898,4685954937063872380966),(900,279807093712962675748760846361),(901,3547457),(902,31133234465862214247587872),(903,3252489),(904,4685981949864469717065),(906,2072811),(907,120960977551519),(908,1932058535269662739),(911,38387564200847579227545673),(912,126940679326662691903455254),(915,3514711),(917,12987079835627641102361),(919,3186967),(920,3252503),(921,628949711471060333078961651836),(922,3449113),(924,3514649),(925,3547417),(926,3219739),(927,3547451),(928,2892123),(929,16107118704),(930,3416379),(931,3416411),(932,1558296054712688666),(933,3449129),(934,9150409311109021220904),(936,3547433),(937,3219755),(938,886441239310459064335869993030),(939,3023201),(943,3449143),(946,3547447),(948,140203505017022),(952,103366958029716177233043481),(953,136904701305000),(960,1720444882751332411),(961,16980467899),(962,136905372663977),(964,65591494605062017643724959),(967,3449161),(968,1148531717319377078),(969,12987052825575151968288),(971,529896372116492793978941063256),(974,1720444884026400827),(976,1724930340235698198),(980,1121528264248451240),(981,272378244514415684236087730212),(984,1071984270166909123),(985,136902151127197),(992,129207784325282),(993,1080992568865316964),(996,15436415081),(997,3449189),(998,13356014728647979868234),(999,115461787800179096549769316),(1002,279807698323495990642088534057),(1005,106390158162094171536162889),(1006,3416427),(1008,83569595129889),(1017,1139540460647669929),(1020,4685882870672667492414),(1023,99136086640991242619002948),(1024,7932973754488771240105),(1028,34155954843267858098888729),(1029,13208440776058035019846),(1031,38387859393793702656196664),(1032,1540281106178695193),(1033,918837139931873428),(1034,9335025397027334176920),(1035,9187514494832373653655),(1036,3023169),(1043,111229809237446944113918052),(1044,12987016785233059700809),(1045,34155954726159423440871465),(1047,15436701895),(1048,1121522765482467478),(1049,572019281995948105),(1051,11806208974138462511129),(1052,16711868585),(1057,869299194237960362),(1061,121510532063380),(1063,31435871735624143573663766),(1065,1058466322244468931),(1067,16912924726),(1069,19647258443769187041361961),(1073,4685882870672667426838),(1077,828760199246659732),(1079,1540281106246066198),(1081,12101573075742046625860),(1082,846779545894019226),(1085,981877085327663194),(1087,37782732302112296318607392),(1089,1139516820543537300),(1093,9298240007917838835907),(1097,1720444884026613847),(1099,16644243545),(1103,14497120413),(1107,119855156854877),(1109,83571004702809),(1113,819738699427684393),(1115,1148521271623344298),(1117,1148547113099509926),(1123,579425458704555281634485403748),(1125,8670987650768714547362),(1127,1121528264047386792),(1129,990912328102207637),(1131,569483248557709473859642834972),(1133,34156102471267492534231065),(1139,1148550412104220859),(1141,616563660731734478964768563349),(1143,8855513644349823500479),(1249,794832768786449892238030209079),(1251,136355549855849),(1252,16644751449),(1253,981884782848499766),(1254,864791195288543289),(1255,12214804534),(1256,100063678832697),(1257,12885893184),(1258,14020088505352482988091),(1259,16980467900),(1260,34155364430348514710855705),(1263,871574472272491419320879611990),(1264,28413114401665662056882202),(1265,106115624296602),(1266,932350688801276086),(1267,279802256865864481424481378329),(1268,1860047126223708230),(1269,3383607),(1271,1062978719374139562),(1273,14056927951404959334480),(1274,3481969),(1275,5111697114678801073203759654248513),(1276,16980517057),(1277,15772475570),(1278,11437445230550160171049),(1281,3481959),(1285,16980222155),(1287,33249297426092078463115334),(1288,9298240007917839073477),(1289,13614206093635862962250),(1291,13355951676603929239594),(1292,1071985917487964323),(1293,136904097587350),(1294,16980476097),(1295,136901479940246),(1299,732933047292489057894790905892),(1300,16712007873),(1301,314470926191660845254394208311),(1303,3514697),(1305,136903694753975),(1307,38387564218867476167639113),(1308,136904768495799),(1310,113645742415289237530812481),(1311,117659958763574),(1312,3383679),(1313,864791195288797241),(1315,16712081577),(1316,106115422855337),(1317,106115624263830),(1318,210015244476478),(1319,140200686084250),(1320,210021687222334),(1321,16711868600),(1322,136904768676024),(1323,139104396091548),(1324,140203907670206),(1326,136904701386921),(1327,120960776249539),(1328,38387342839917045445427232),(1329,3481897),(1330,136901949841558),(1331,3383639),(1332,869297544769233046),(1334,70126220951332925597876386),(1335,104466222637210),(1336,11437553318590484504614),(1337,3449209),(1339,38388006967748492429844553),(1341,15906414786),(1342,16711876801),(1343,16711876791),(1344,136905372786904),(1346,1148554809949536449),(1347,7139687982440575868690553035563033),(1349,136901479809087),(1350,140203236507855),(1351,140203236450511),(1353,1148521271623344282),(1355,12618036868861905264713),(1356,13208440776058035019814),(1358,3449175),(1359,132507057873052),(1360,16980345025),(1361,131406606549150),(1363,572013783363952702),(1364,138553095659610),(1365,16711876665),(1366,1720444882952658999),(1368,140203907703006),(1369,1481740908562669641),(1370,75264118741666807319814306),(1371,16712007833),(1373,1720444882482847799),(1374,3481929),(1375,6789226075724801400982),(1376,9408920470160737484990),(1380,140203504885967),(1381,111225344864161881983033385),(1382,16107503721),(1384,693273021061321334668216442900),(1385,139102986444957),(1386,9334921800491271078058),(1387,9187446928192639803528),(1392,16980353196),(1395,136901479940159),(1396,121510531973268),(1397,13577366650333239763017),(1400,13577312605486161862697),(1401,4685968424769855873062),(1402,38387564200831634161197094),(1403,11437274092115052650518),(1405,33249297426092078463115337),(1407,136905372786872),(1409,1076482920313839767),(1411,136904701313193),(1412,13577312604388730675248),(1413,13577312605488510992457),(1414,136901815623844),(1416,616563659809352239834249511062),(1418,13208440772759567261766),(1419,108207494967681377769422948),(1420,1071983718196240547),(1422,1121499123834806441),(1423,16712007849),(1426,1720444884228071518),(1427,13355951676603928895533),(1429,111228259463237426821791785),(1430,131948442607717),(1433,12987016786332638437449),(1434,16913399920),(1436,1589427),(1437,529896371968783701514069409864),(1439,94569275646117),(1441,11806479192865622122521),(1443,1080992569067618523),(1445,3449191),(1446,1121515068901138580),(1448,140203907670238),(1449,13208364209916567019561),(1450,69823657405494696363671704),(1451,16711491737),(1452,140203907702974),(1454,136904701296793),(1455,127008828260536),(1456,1720444882751512638),(1457,16711868569),(1458,74960485212608110750138532),(1459,122609909481663),(1461,17114316911),(1467,11584965141593978265629),(1474,9187347847901326213280),(1476,12618144953603694714902),(1477,38386752372952306028978201),(1478,1851579),(1479,115461271264300345173467208),(1481,3514721),(1483,1148539964596166830),(1484,15168135351),(1485,9408897950512259268794),(1486,111225344855152482161532969),(1487,13577312605488175194160),(1488,7084410014100092207255),(1489,1121499673255026836),(1490,11437445232199628939305),(1491,1139543212782231701),(1492,1148550410493608094),(1494,17114710175),(1495,8043645209528924586047),(1498,16712007895),(1500,140203907539151),(1502,140203907309743),(1503,31435871762646292033511462),(1504,1076488965346123938),(1508,131957302050973),(1510,14094177263506634293307),(1511,11585127268431583174682),(1512,111225344864161881848815657),(1513,127006345191593),(1514,8670987641972017627331),(1515,136905372475561),(1516,1135024762163880007),(1521,1585388571178237984),(1522,855787295844130979),(1523,9408879931715770310831),(1526,8744810636617775857818),(1528,2804197857371571363849),(1529,1720444883825385563),(1531,1085495068512084144),(1532,140203773485214),(1533,9187518984687434784937),(1534,12282265753),(1535,106394770366069990874906716),(1536,12617973923),(1537,1139542662825345181),(1538,1071984270166769859),(1540,10201538649),(1541,1121528264315855017),(1542,15772180658),(1544,1925283),(1548,67401783862579933749780505),(1549,1720444882952609847),(1552,1044962121572835496),(1553,13355951675504417628234),(1554,115461271264297046370148446),(1555,1144042963648618607),(1556,15680241429891399876681),(1557,9372081025208846114927),(1558,111230030895670031501205528),(1559,12986931214640378028061),(1561,873799494055248023),(1562,115461049885357061880930398),(1566,819747501359702073),(1568,106115221569693),(1571,9408812373322172489902),(1572,9371999958215456432232),(1573,139652608213087),(1574,119861129764959),(1576,9408681751889541669027),(1577,16711688345),(1578,119861129543775),(1579,16980467905),(1582,16711606425),(1583,8486524692189158899862),(1584,228706942304350),(1585,11437553315291949621270),(1587,3137857),(1590,131957099675729),(1591,115461271264300344905031774),(1593,8744752092571600650424),(1594,12986931216290182438985),(1598,1148544913472209071),(1599,4868347823188013733157288264327270),(1600,12987016786332638322713),(1602,5111736737222907958637723760074838),(1603,103371643899063402205216855),(1604,963877533245440151),(1605,13577312605488242532429),(1606,812120101089506725772176728089),(1607,16980213949),(1608,1004408832393609375),(1609,6198790603742216781847),(1610,864793391560163391),(1611,8855491103255029473344),(1613,115461271246285942704291899),(1618,1135012669415194657),(1619,9150639029325103300719),(1620,12617996333166656397331),(1621,119860593516741),(1623,136905304703000),(1624,140203505017047),(1625,72846562344939212024185002),(1626,115461271246285946663985246),(1629,1558297154224087069),(1630,15772115107),(1631,15772082339),(1632,628949711139082004442771554428),(1634,13691838661),(1635,111230547431525697561919578),(1637,1720444882952659003),(1638,1053947873505157184),(1639,2892097),(1640,130857655902378),(1642,120960708714644),(1643,14094393462682865885246),(1644,96718751334932021290401817),(1645,1135026967227105375),(1646,1663173),(1647,11806208975237974138905),(1648,111225344855152482161369129),(1649,1720444884227596335),(1651,111230030895604057850593384),(1652,14130714927699797540937),(1653,1080967826297438376),(1656,103367843513966311968006217),(1657,9187325323305381281940),(1659,1148544913002586302),(1662,8670942610373790417079),(1663,855786745484386458),(1664,9408979016955893301438),(1665,13208904702350293532797),(1666,767592345487454656394670039081),(1667,31435871735624143372337174),(1668,103366442500249),(1669,1121502422705258644),(1670,1135039055814860873),(1672,120960977592474),(1673,1121518917326061726),(1674,122608030015637),(1675,1720444884228071486),(1676,140202632290491),(1678,9372022455321329320094),(1681,108505261770028966407053353),(1684,139100771614868),(1686,71335294344902343740719266),(1688,136904768422041),(1696,140203236270255),(1697,2039961),(1702,103366643875993),(1703,15906611389),(1704,136903963369668),(1706,33249297426092078395891737),(1707,136904701575337),(1710,13691756731),(1713,13355951676603929239626),(1714,139100973129898),(1715,136904768413865),(1716,136905372393641),(1717,136905104220349),(1721,15235383493),(1725,756688308402659385),(1726,126459072594119),(1729,1058467972988494019),(1730,1540287703718486089),(1732,89464679944441726964629529),(1736,1720444882751332407),(1737,136901949841574),(1738,1851575),(1739,16711868609),(1742,819742003801809045),(1747,130304477339796),(1748,9298154414233064259756),(1750,15906480276),(1752,9408956492909435535480),(1753,1067456477726613652),(1754,139100167708820),(1756,1540287703517159497),(1757,14832853164),(1762,139101912670395),(1764,14362288214),(1766,14362320982),(1767,16913186902),(1768,16980517084),(1769,846777896962171043),(1770,11806425149670294888473),(1772,2072812),(1773,864791194214801465),(1774,136904097587398),(1776,1058467972921122988),(1777,139102650704025),(1779,9408924958364316131486),(1781,69521425968616984666357912),(1782,9408807860376494784662),(1783,54503459588658833623391765063663140905),(1785,1080961229026295973),(1788,104465886994601),(1789,127005875314838),(1791,8523364145386782736542),(1794,72846562326909969168187560),(1796,869295344672063636),(1802,8781690634858913095846),(1803,17046683769),(1805,15436062822),(1807,16711868599),(1808,14430011545),(1810,13208377722364716572713),(1811,14765711513),(1812,1148547113099706558),(1813,1540297599121809478),(1819,108207716346633462725738560),(1826,136353803960409),(1828,1080990361923018823),(1829,5152326321277028183776166408863832),(1831,14130714902957698392089),(1832,42207735519535436142505799547479703614),(1834,1144042963648503908),(1835,117656267817055),(1836,117656268021855),(1837,1144052858179518559),(1839,94909827262544455701856282),(1841,15503679651),(1846,2064632),(1855,15975389310328653553689),(1859,138554573144173),(1861,1040455773703495846),(1862,139101174423700),(1867,128108340142277),(1873,93700237387201062685179976),(1875,9298212981914779746415),(1879,84630378686081858195890196),(1882,136903694672041),(1883,136903627563177),(1884,101167352021140),(1885,101167351889957),(1887,57732997076640522871013512),(1891,14094276348199954276462),(1892,8855491097757337100342),(1895,1017932277471527099),(1897,8707921672961711890605),(1900,1080992568865448047),(1901,4868357730335916866035050982391856),(1907,279805884750231566270775984150),(1908,8633941019887630368831),(1910,8486367065097252626491),(1911,1892515),(1914,103372455772009514413047896),(1917,115461049885357062149365854),(1918,8154330179773926867102),(1920,16980345036),(1923,12214837302),(1925,9408879933363896836265),(1928,1062978719843958959),(1930,614076294640306694484149862548),(1931,1058470720022175893),(1932,139104060408012),(1933,8855301946572114747451),(1936,6288116494234704843226664334442552),(1940,103366375317668),(1941,12953542809),(1944,8486367067297953923135),(1945,106663500800151),(1946,864793391559934015),(1948,14094393464882962882654),(1949,136901479956628),(1951,1080990368768327751),(1952,1121525515268055208),(1955,71335294344902343807885467),(1958,102816686645417),(1963,846779546229661850),(1967,15385093524711979917386),(1970,126456052408487),(1977,878301993499820183),(1978,77078319235928130059690108),(1990,9408974497960619925628),(1993,1080995317913796767),(1994,103366375350441),(1995,112162871017627),(2001,767593555003750291345859493947),(2002,767595366990482119991082410043),(2003,767595368392479715489584840816),(2005,9408956483562110443640),(2006,767599597861852779397077336086),(2007,16913317990),(2008,11843273601821239074857),(2011,16712007863),(2017,131956831748201),(2018,136904768675993),(2019,1080994218401947820),(2021,5172608730274814856774245351186568),(2025,140203907276975),(2030,886423103283045288725422334016),(2031,12885925952),(2037,9187406393047214530718),(2044,70729171052474814881349786),(2046,16912678936),(2051,1080992565644075062),(2052,1121528264047394984),(2057,9187559539076192600217),(2058,10201571352),(2059,16913006656),(2061,11474739607242592477278),(2064,30226023524740091458338844),(2070,1144046262451822692),(2079,623979814437963784836619214942),(2082,93700606277005850618298406),(2086,3800421132487614603289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2223197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a1a022c53d03e1 0x51434740b98972 0x12e405c87bf13ea 0x26a40c58975112e) (w 0x39b43538993011a 0x258c01189070c2e 0x137c2c240c38046 0x1ef421984b51612)) (q (w 0x1e8c54e8ab313ea 0x272425c84171b72 0x378c4c2865912ea 0x26a40c589630186) (w 0x39b43538993011a 0x185c0118033133e 0x1160228aa08187 0xcc73680c30632))) (q (q (w 0x39b42468e6d1bb2 0x33a45f940238046 0x30e129849c8067 0x3160bd81770849) (w 0x18cc14b88ef1759 0x35544b9412f9a02 0x25cc27e8e4a828b 0x32a438c4153995e)) (q (w 0xca4085857d0182 0x11e412e89690426 0x32ec28d85ff0526 0x2c2c347843d0876) (w 0x331c673801d0d22 0x1d1454e87cb1046 0x322c40e87dd0e8e 0x2d2c58b882113ea)))) (q (q (q (w 0x62c6258f39103e 0x7430c80a0803b 0x38dc0a984930002 0x3ce440f8b4b162e) (w 0x18cc043808d0316 0x8c1b68c4b02b2 0x28746298162803b 0x76011801d0143)) (q (w 0x231c7ee808b1f59 0x364c7d186851486 0x15d440f86ab0ebe 0x15240b680b71936) (w 0x103c0d884e709d6 0x140c04385a10b46 0x22e0ac8c7f0002 0x1b7436f854f175d))) (q (q (w 0x21c0458a031042 0x1cd4048408b82b2 0x78440f8231014a 0x1e74186829b1e76) (w 0x5f45c582fd0e0a 0x12416e8499123e 0x22c65789af12c2 0x21c046818b18fe)) (q (w 0x441c815906da 0x742818a7d0926 0x20e414c80230c66 0x3e9200ec023003a) (w 0x269c49b891f0506 0x24631988ce8117 0x306011808d1072 0x2ea0a9c0a10045))))) (q (q (q (q (w 0x2e4c26c839d164e 0x1fd454e8b4b0fba 0x11e205dc7ef0fda 0x55e39f800516ee) (w 0x1e9c0bc839d0765 0x1a4432781570f8a 0x5f405d851b0d1e 0x25c447c83f30872)) (q (w 0x283c4b5884912aa 0x2c2a05dc18b15f6 0x58e30781578eae 0x2e20d0c95d12de) (w 0x255c4b48b0b0eae 0x6d6277897b03ca 0x2ee0c580bb0341 0x26320d0c54b12d5))) (q (q (w 0x2ec0d086230a96 0x21c046818b036a 0x269a05dc02309de 0x32bc4c1832d028a) (w 0x44f28a7f0176 0x18cc043818b0926 0x1214680837f06da 0x8c00e80c1025e)) (q (w 0x389200ec153011a 0x185c6ec40bb838e 0x760118d43003a 0xeb2060c4f5190d) (w 0x1c5400e414589fa 0x18cc41c8f3e803b 0x50e0a181fc82a7 0x180c04d85471b52)))) (q (q (q (w 0x1abc14e83231a62 0x132c266847d1ae6 0x68605982990a12 0x6841b881430705) (w 0xa6426584cd08fa 0x142419180b31a62 0x68600e80230287 0x9fc0e3c35910b5)) (q (w 0xb1c5c680010116 0x1b3410483cb03be 0x18345c686410002 0xb1c046818b086e) (w 0x7401183cb03be 0xae435d829e8117 0x21ac1a9885b0002 0x163c2c8806f0586))) (q (q (w 0x82459a827f0d5a 0x27da0f0c1df00d6 0x71c34d847f1aa2 0x22c000823f0c7e) (w 0x68410481e1171a 0x9fc01181df058e 0x862045c01d166a 0x10c40008dcf1ad6)) (q (w 0x1ad445388ff00aa 0x15630b83cb03be 0x11d41618d4f0995 0x1ab42c7859100de) (w 0x26843ea86410c2a 0xadc0ef861700aa 0x6ec57a81590006 0x15616383cb1166)))))) (q (q (q (q (q (w 0x1eac23e819f07b1 0x1bc32084cb099a 0xe8c30886ad0b1e 0xc15b80550c26) (w 0x3ebc0dd8af502b2 0x10dc59a827f0116 0x74011808d0316 0x68416388b30796)) (q (w 0xdfc5ac815880ab 0x22e0dd89fd14e2 0x195c376833b0001 0x11ea0cfc3530c22) (w 0x1b9c19d82430d76 0xccc0008223033a 0xd4c0cf8159071a 0x1ac03782c310d6))) (q (q (w 0x1ab42c785910412 0xf2c163860d0c22 0x28646ae8cf2833b 0x1ac30a419f853a) (w 0x64667982c30322 0x67c0c88d6b04f1 0x76c1ac83ce8323 0x1ab430a82090666)) (q (w 0xb1c0ac838d0322 0x6460cf80010796 0x1bb43c881db16cd 0x2d40cf81911562) (w 0x674316862b153e 0x2d4c2d28641081e 0x1d743b087451406 0x10dc7d781bb0116)))) (q (q (q (w 0x74011808d0316 0xb1c45983cb03be 0x381202ac0550342 0x22e37582950936) (w 0x564615828314e1 0x33ca0c8cfaf0376 0xdf406d8d9d013e 0x76c25984eb00ba)) (q (w 0x340c1e7419d8a06 0x1bac376816f033a 0x2d4c2d28641081e 0x3ebc0dd82c703be) (w 0xf3c05f901482df 0xb4c00084b31b9e 0x5bc3ec8765174a 0xb1c45983cb03be))) (q (q (w 0x6440b7cfaf0376 0x74011808d0316 0x1540d082c71166 0x3a1c6918b528323) (w 0x21c0cecb351f5e 0x2340c580550322 0x1bc202ac01d0046 0x25944d58977209a)) (q (w 0x16e46e741919212 0x256c6cb8faf11fe 0x23402a81910d6a 0x1560d0801d0046) (w 0x6920c8c7850349 0x15400e8023148e 0x2d1c53b898a833f 0x32020e3c96d1336))))) (q (q (q (q (w 0xc3de8c55114e 0x20cc0318159153a 0x13f46cb8dcf082e 0x2cd435a88ff12da) (w 0x42c39040639f5e 0xb6c000837f02ea 0x19043cc80690dda 0x70c1f8845b087e)) (q (w 0x236c0678a0f153a 0x2fc4088d07096e 0x294c6e78bd919b6 0x8c0c58003132a) (w 0x2cd425c808d1f5e 0x24244bb84fd033e 0x1272067c01d0342 0x27d42b18b9f0466))) (q (q (w 0x208422e85311696 0x129c24a85d9103e 0x3ebc02a818b132a 0x26840d0890910d2) (w 0x8c0ac8b350972 0x2340cf801d0b6e 0x35446ce883082eb 0x15242ec852b0d3e)) (q (w 0x140c0ba8deb0aca 0x25dc06781590736 0x2cd47d780631212 0x8c04683cb063a) (w 0x67c16381a1003a 0x1b04281839a80c7 0x2947578830819f 0x76a0bac69f1aa2)))) (q (q (q (w 0x78623e81c3998a 0x35f42b58f110ea9 0x13ac50d840f094a 0x133405280ed016e) (w 0x5d404d869b03c2 0x261c3de87351696 0x265415b81bd0172 0x329427e80cf0006)) (q (w 0x8c163818b086e 0x2347d7819f166a 0x68448482f312ee 0xc84031801d12ca) (w 0x8c00e8055034a 0x25b4529821481db 0xc8407686b511fe 0x1540d08b35034a))) (q (q (w 0x8c0cf801d00c6 0x18e40b883080ab 0x37606e81970671 0x3b603781a71911) (w 0x1abc79d8c5f01ba 0x2efa06ec29b061a 0x26ac4bb898719b6 0x2f615280bc832f)) (q (w 0x3766b48a5301b9 0x3044271419f861a 0x29540b281c7034b 0x5644198dcf0d5e) (w 0x2cd435a896d1f5e 0x2bac0d2899a834f 0x256c31787bf13ea 0x140c3578a7d02ca))))))) (q (q (q (q (q (q (w 0x1ad400188a712da 0x373c10b8828837b 0xc4c588a7037a 0x1ad44b68faf034e) (w 0x1ad447f819f166a 0xc3404681a10316 0x15442b829b0046 0x30c5cf419f803a)) (q (w 0x2d2c4fa8a990466 0x2cd40678fae8187 0x3a1c6068cfc819f 0xa6c10e8b0b081e) (w 0x69404341a7966a 0x1efc5a589f5034e 0x5944b280b90f7a 0x13f428186af14fa))) (q (q (w 0xc4ca8b3512ee 0xa6c0d08909019e 0x8c02a8857061a 0x740cf818b011a) (w 0x20c3de855e834f 0x65c6dc81b1153a 0xc4ca81a71b9e 0x3ebc0c58b35019e)) (q (w 0x215c011830d011a 0x68448484fd00aa 0x37400e819f12ee 0x68402a8857061a) (w 0x760468023003a 0x29043df83cd0929 0x13f4646878d157a 0x15647588308047)))) (q (q (q (w 0x30464384f111f1 0x5840fc8476811b 0x306319830d014e 0x19b427882a10151) (w 0xf9c4aa40a99b9e 0x33e49588f912d2 0x1c3206ec61b05a9 0x229c4ad898b02fa)) (q (w 0x324079418b8d6a 0x3260be82fd044a 0x65e65d874102f1 0xad20cfc2f713f9) (w 0x3bf20d0c4a1094a 0x1bbc7c9856b04c6 0x1c9c40889850dda 0x24842e88b530fae))) (q (q (w 0xc1c18c89071272 0x190c00189930636 0x31cc4d889b71352 0x2ec18c8920834f) (w 0x26a44db81f105de 0xeac49c837f1362 0x1b543698c57034e 0x3eac37741a78a7a)) (q (w 0x71e5478db1037b 0x8820deca8d0379 0x6540eb86ad040a 0xeac2b884a5003e) (w 0x71c0de8aa30dda 0x18ec1228c911a82 0x315c36a86d30902 0x15c200fc1a7037a))))) (q (q (q (q (w 0x210a03cc07900ea 0x1ba46c24195853a 0x2c420dec4b9034f 0x3f4c6f3816d02d2) (w 0x71e1da86ed0952 0x263c04386190c45 0x26442bb89950e2a 0x2c1c523897b131a)) (q (w 0x25ac190898b14a6 0x78e3198aa883c3 0x140c6a8889f0a8d 0x78e0f1898a83e3) (w 0x1566a880550d3d 0x20c4508888b1e2d 0xe2a0fccd510d3e 0x25ea0fdc39118ce))) (q (q (w 0x23f44ec8dd51386 0xe3424980ff0002 0x78448b82c705e2 0x1dca0fec95902b2) (w 0x189c28e420983c2 0x27d43858acb0d2e 0x6e43ce8821104a 0x2144104898d0c96)) (q (w 0x256413f887b1316 0x7f449781e1122e 0x6e60ac8baf0002 0x245c17e829911f9) (w 0x124c0dc41fd83c2 0x25ea0dcc95903fa 0x29f4281896b0332 0x6e462b898f0c32)))) (q (q (q (w 0x5640f089171316 0x2aa20dcc98b1552 0x6e64c581b90092 0x21ec02481b31329) (w 0x3ec45a1404983c2 0x224040806883fb 0x20618e8a4f1a32 0x1da41d781a11a25)) (q (w 0x28a453e80810bee 0x2844ca4089950a 0x1c544ca41a18aee 0x1ea47db42098aee) (w 0x375407f88fc8423 0x1c2c108892f0702 0x186413f86910fee 0x21c24980010092))) (q (q (w 0x78448b81a112b2 0x263c0f189911316 0x1262bb89950412 0xba20d0c731029d) (w 0x21d20f0c313019a 0x2b8429d8dc50bc2 0x151452b41e38a86 0x85620e8bd48413)) (q (w 0x85e4b082f5126d 0x8665958b0b1225 0x133210dc6b312d9 0x3a5c10283bf0d76) (w 0x87614e85f10d5e 0xc024854b1b99 0x8c64f989d48443 0xf413981a10191)))))) (q (q (q (q (q (w 0x88472c81588193 0x56400180488343 0x17f2110c5530a96 0x8844bf423b803a) (w 0x25604a8afe8487 0x4ec077424d8bda 0x1d41dc8ff884a7 0x97603c86f284af)) (q (w 0x6c404482e112c9 0x2af4219840f1176 0x176c27e8d0d14c6 0x248c01e89b91342) (w 0x13c2bc4263808e 0x2ffc12a8069130e 0x19cc13187a30f7e 0x24244bb80030092))) (q (q (w 0x20444c3404f8286 0x1bac1d5856b1276 0x145a141cd410dda 0x10f421a8d9719b6) (w 0x358c109820f0872 0x1b2c00087df142e 0xc024886900d2 0x83e4d58a5d1342)) (q (w 0x2ed42b585b11bb9 0x33ac1f242138cfe 0x5cc49d8311170a 0x336c4c385811022) (w 0x19f433f8f8d0426 0x1efc5ff8a5d041e 0xc02487a30f5e 0x242427e8d0d1372)))) (q (q (q (w 0x21c4d989770286 0x3a1c61489ab009e 0x26842ed804f010e 0x13e4d589b912ee) (w 0x83e0a684af0b75 0x544c3827b04a2 0x19f433f82130d26 0x1f743c786cb0fda)) (q (w 0x21a400e8d630fbe 0x12429685310bb6 0x2974491803d0006 0x9464d086191212) (w 0x261c13d8275041d 0x19fc1098693002a 0x1e3c36587ed0cfa 0x94450b87df0fba))) (q (q (w 0x21a42fd8619010e 0x26e44d085db1a1a 0xc024852d0a62 0x242452e8923007a) (w 0x98c3d18282841f 0x12410789b30ce6 0x336a107c9090006 0x19cc81f8a111aa2)) (q (w 0x26e40018589008e 0x14ac4d581431342 0x2e46b14047809e 0x1fb43fa87dd1726) (w 0x26cc0438e870d1e 0x1241078965008e 0x242427e8d0d0006 0x25dc0a189a10bb6))))) (q (q (q (q (w 0x11e02789ab1372 0x13e66d81a7130d 0x69e0f88d731421 0x7c604386410006) (w 0x1834608858f00dd 0x83e23e8473099a 0x7e404d869b03e2 0x21c32080030a06)) (q (w 0x69c281820e83e3 0x3a1c30b800303f2 0x30445c68d2c834f 0x35444178d7d0136) (w 0x542b580631bba 0x3a1c0d386790cf6 0x2ad2031c0030c2e 0x35446ee8cbf07ea))) (q (q (w 0x14ac2a4812100aa 0x2e4c31785850172 0x1a3c3f687f50fba 0x343402481f100c6) (w 0x26842ed890909fa 0x11c2ce89b912ee 0xc0a18ca512ca 0x34340018ca5009e)) (q (w 0x25dc0a1890909fa 0x4340e0404f808e 0x101400e85190216 0x2af4000893b0ffe) (w 0x1e8c03483ab0e8e 0x19043268b6b0f3e 0x261c6aa8db9177e 0xc024886919b6)))) (q (q (q (w 0x25dc2ed890909fa 0x50c4d080471372 0xc942fb4063809e 0x13c0318a53176a) (w 0x804023c0470b3a 0x15b4270855c809f 0x2a0452c86eb1772 0x5ba031c5ed0cd2)) (q (w 0x170c2f9892316c6 0x66c130893b0d46 0x1bac5dc86ed0ad6 0x11c027806312ca) (w 0x36c7b98c32821b 0x170c2f986cc81b7 0x3dd41dc8001176a 0x19c400a856b0dde))) (q (q (w 0x18c08686410cde 0x892027c047009e 0x141c4844063807a 0xc3450f80b700c6) (w 0x190449d802512ca 0x283c0d881bb0e76 0x3bd45ec8bbf0f4e 0x17cc2f689231356)) (q (w 0xc66d80470b86 0x25dc027898709e2 0x2d4403c808a804b 0x190424540638cd2) (w 0x2adc1e78fd30116 0x3bd42eb87a31406 0x336c02380631356 0x13c4c384f10006)))))))) (q (q (q (q (q (q (q (w 0x18e491802512ee 0x28e4193844b1275 0x13e02789ab0d7e 0x2bfc7c683df17ed) (w 0x18c0278b5114b2 0x11c5238025008e 0x11e0c681d8804b 0x17a401183db0bb1)) (q (w 0xe6c4dc40238372 0x15fc2a48dea809f 0x103c40587d71726 0x154295853903b6) (w 0x26e425c89a11382 0x140c0a1890909fa 0x18e01289ab009e 0x140c0318eb72011))) (q (q (w 0x19b44d58025009e 0x14c429680c2809f 0x12542ec881f1042 0xf2c4bb8d0d094e) (w 0x50c48489c110d2 0x26e44d585c50b6e 0x9402781b91342 0x3ad4399406383be)) (q (w 0x50c0128cc10a06 0x8a031c063009e 0x27046608d0d094e 0x26ac4dc81431212) (w 0x18c4918025009e 0x2e4c01540238cda 0x1c44411827b04ea 0x13d40dc8893041a)))) (q (q (q (w 0x3a1c429804a809f 0x37bc5858403081e 0x20843c789f5191a 0x26842ee8909103e) (w 0x13c36e8d0d1372 0x8c43489771a1a 0x242427a80251382 0x26e44d085dd0286)) (q (w 0x9436e89c08097 0x24ec05f84f50f42 0x12e0a189090096 0x13d472d82c706b5) (w 0x16240ef81431212 0x3382027c987004a 0x27d43de802b0c4e 0xae2ee87a3153a))) (q (q (w 0x1bc2268441097d 0x2dc58c8e090206 0xac380886f081e 0x24ec18889771a1a) (w 0x21a40dc856f009e 0x50c48484f51342 0x1944329864103be 0x12c0c785891372)) (q (w 0x944e089871cb6 0x318a015c0230d6e 0x88c22a404f8962 0xfac228888b0c2a) (w 0x2fc02789510222 0xac3b9893b05ee 0x12c320818f0b12 0x50c48489c10d6e))))) (q (q (q (q (w 0x9472d89870046 0x26840ef903f03be 0x9472d89b90286 0x946b382ac8057) (w 0x248c2f88a5d0286 0x36a015c0230056 0x16b427384eb02da 0x50c281831d14aa)) (q (w 0x8c3b9802b0046 0x12c70f87328097 0xac2818143004a 0x12c2f88bb48097) (w 0xab2011c0230056 0x50c01286bd0a06 0xb1c51480230bda 0x24ea015c0230bda))) (q (q (w 0xae011802b07ae 0x944e08553177d 0x26ac4d089770b92 0xdfc11b404b8056) (w 0x12a031ca1f1b26 0x13445ec80630362 0xac4d580251382 0x2e4c5f181748097)) (q (w 0x18e40f88230e6a 0x27040318ae70dc1 0x248c17e8ca50056 0x28cc4b280251d6a) (w 0x242402589870a06 0x3d0437c40638286 0x268449185cb004a 0x280c207802b1356)))) (q (q (q (w 0x286c05b82250e6e 0xf403185491bba 0x25940a1890912ee 0x140c5198eb51246) (w 0x3a9a031c04b130e 0x172c4e085a31e82 0x248c01589ab1342 0x1e628180251d6a)) (q (w 0x79c052830d1d75 0x1f6439c875101e6 0xf40d880790fae 0x172c17e897700c6) (w 0x25946528eb51246 0x12c4c385031466 0x26ac0a189091342 0x13f44bb404b8056))) (q (q (w 0x12e0a189090096 0x50c0128bd70559 0x248a011c04b0046 0x24244c38023209a) (w 0x24ec01589ab0286 0x9439940238096 0x50c4bb80230a06 0x25dc0118d970096)) (q (w 0x194c0db8af28047 0x257405d8910804b 0xae4af89611252 0x23cc49588db1265) (w 0x12a4581404b926a 0xc4431880eb14d2 0x71c318406380d2 0x108c2bd84ec80d3)))))) (q (q (q (q (q (w 0x22e5f3856a80f3 0x2ee3c880d51751 0x1d62061d04d1331 0x152c279406780ce) (w 0x36e6bd813281ab 0x52075c01d0a29 0x133c46583f50d06 0x3ce22885891b06)) (q (w 0x12e429b87f51739 0x350c62b804a8207 0x20e44968633126e 0x5f40de892a8097) (w 0x24dc499804b1252 0x24b427a8a3f0c66 0x215c6a188f31072 0x18cc42b404b8bbe))) (q (q (w 0x401c04f89fa821b 0x140c2a4810309d2 0x23cc49581070b2e 0x24c42ee89291a86) (w 0x43449b804b121a 0x3ce46980f2813f 0x27c78380a11275 0x17b404a893a813f)) (q (w 0x48649b810d8c66 0x315c49a90070331 0x24346a1892b020e 0x4ce344892d0096) (w 0x3c1c49d893d0242 0x1a147278bcc8287 0x24346a188f3124e 0x5b6494893d0096)))) (q (q (q (w 0x24ec2978ec905a9 0x243449585e90142 0x1da4001892f0096 0x1a2404f83af16d6) (w 0x24b427a81210286 0x41c51f8d4311e6 0x12c6a181210d12 0x1a12090cd97020f)) (q (w 0x162471484211d9e 0x401c2a488151baa 0x40c2cb893b0efe 0x140c1e18f070a6e) (w 0x41c04f8d4311e6 0x24dc2f481211252 0x24ac025890d021a 0x154099409f9262))) (q (q (w 0x18cc49b809f1a86 0x24ec29d8f071276 0x124c0b641039e0e 0x1b6408189cb14fa) (w 0x3c1c49d8633126e 0x40c28181328207 0x3c1c49d8633126e 0x20245da892c8207)) (q (w 0x350c479892b0bee 0x27c499804b121a 0x40c49e8003125e 0x4ba025c633126e) (w 0x12c42b409f8f22 0x40e32483168097 0x41e4d680031319 0x126024814b1325))))) (q (q (q (q (w 0x278a086ca5f01e1 0xe7c525836701de 0x4ce1d081d48243 0x16a20a1c25306a1) (w 0x105c4f484dd0c9a 0x2b420a5ca670822 0x5a412b416d8a02 0x5d62a281e282df)) (q (w 0x292c1f080d9027d 0x4fe14d8307054e 0xb0c15f8319035d 0x2e5a0c6c35f053a) (w 0x22ea0cccd41151a 0x11e434841a78362 0x5560aa8910835f 0x253a0dbc159137d))) (q (q (w 0x37744c141b98002 0x2720dec40f1c92 0x2964034409d8c66 0x177c3b94069876a) (w 0x38dc31081bc8383 0x20844fa84bd0ade 0x3ce440f8b4b162a 0x5640248fc30a9e)) (q (w 0x26ba0decc5d1c3e 0x208c5c981bd076e 0x153c2978c5d1e72 0x28a0dec1590092) (w 0x71e1518a65067a 0x199422184bb0955 0x35740e380351fd6 0x5945d1856f0852)))) (q (q (q (w 0x7042c880571e82 0xd65cc82a3181a 0x59627884fd11f5 0x71e3a3852f01d5) (w 0x71c40e8c270db9 0xd42a7804902b2 0xd60ac81c10092 0x2e2466b80b71515)) (q (w 0x1ef43dc8a9d1482 0x387c6e784f50b06 0x14bc62e901502fa 0x56401a84a7202e) (w 0xd60e086c70092 0xa8c6068cbd01ad 0xd609080348383 0x260a090c15f0305))) (q (q (w 0x57e48a896915e2 0x8a055c5090155 0xd601a81838926 0xd41da81d31b25) (w 0x64c0a18be483a7 0xed41518d930287 0x4540074193806a 0x73c5f28b110276)) (q (w 0xa8c0e9819305da 0x3e01a8069076a 0x1a601a83b514c9 0x33fc7fc8bc104b9) (w 0xfe407b411586a2 0x3de08a8f3302b6 0x3dc06b83f91aa1 0xa8c00786af00d2))))))) (q (q (q (q (q (q (w 0x3d02007c035076a 0x3e151800f13f6 0xa8c6c9814314c9 0x8a2034c035076a) (w 0xbb413281d913f6 0x22dc549813d01de 0x3fe207bc3b50546 0xd4413281d913f6)) (q (w 0x5246c98a6501de 0xed4151809b01ee 0x26e034800f006a 0x5bc1b580ad0011) (w 0x18c457087830952 0x3c034809b0dda 0x3e01a83b50546 0x3c5fd87830139))) (q (q (w 0x19b2034c035076a 0x3ff46e78faf0316 0x133404ec4ef0137 0x2b60a4854708fa) (w 0x2a4c056809d0995 0x70479980cd012e 0xb9c6288bfb181a 0xed4151800f062a)) (q (w 0x1a4011803500c6 0x16409d823480c7 0xb9c0318ff901de 0x3c18a8b1d18a2) (w 0x3e1518035076a 0x1afc2f985f1168d 0x312201ac315001e 0x8c00180350f92)))) (q (q (q (w 0xd43b9800f06da 0x181201ac30d14a6 0xd4606851f197e 0x133a007c2a3001e) (w 0xf1c6ae847308e2 0x2fe468e40358c16 0x18446d68d5c80b3 0xcec6794063878e)) (q (w 0xd402c8063043e 0x2e3402b80a302d6 0xa74606800f197a 0xd7c02b8d0a806b) (w 0xd614e8c0d006a 0x2aa031c5031699 0x18c07085091096 0x26419e8d0a80d3))) (q (q (w 0xd41a18cbd181a 0x32ac23984ce815b 0x36cc02f40ef88a6 0xcf407786111b5a) (w 0x264089816700b2 0xd0c6068cbd023e 0x2b40078035068a 0x3de66884ce81df)) (q (w 0x151c2218dad0c21 0x3dc089811f01de 0x3c0b380ad00b2 0x32f41a18c0d0132) (w 0xd63c18035068a 0x173401a869d00bd 0x184202cc03501ee 0x3dc02c848108e6))))) (q (q (q (q (w 0x303404c835080b3 0xd431c8059053a 0x199c1a38c0c80b3 0x36ec00a84a11a22) (w 0x88c10f81111bc2 0x2641a08cf2815b 0xd431c8c0d043e 0x1a405140ef80b2)) (q (w 0x3034007807700ae 0x3bc1a5814900be 0xd431c8059043e 0x26c01a89e280d3) (w 0x18c26680cb09de 0x1a400481a50146 0x2b8402f802308fa 0x2b4111821f0292))) (q (q (w 0x1abc2c48c0d00b2 0xd4077834b0c72 0x8c4f1809a8013 0x1abc2c48059015a) (w 0x303400480ab01de 0x140c27780350c72 0x303400480f10926 0x2614e80350c72)) (q (w 0x16600486011719 0x3b4c4f783fb00c9 0xd241a686ad0556 0x140c02c8365043e) (w 0x111c7a34065806a 0x1a604c8c0d0b1e 0xfaa04dc29d1819 0x26c055c2ab0c12)))) (q (q (q (w 0x17c0318069015b 0x32f4004803500ca 0x12a42ba406580b2 0x139c0588c4701a2) (w 0xfd40ed8f1109d6 0x227c02d858f07ee 0x44c055405b8a06 0x32f402c806500b6)) (q (w 0x1660048035001e 0x16e00480350159 0x1a740c68d430405 0x564007804b0926) (w 0x26c04c811917f2 0x2401a8cbd00b6 0x7cc2df400980b2 0x381457f86a9094a))) (q (q (w 0x2d445de88e704d6 0x55a01ac5ed0cd2 0x25a41d686190bb6 0x1664c0898312fa) (w 0x15fc2c184b908c1 0x18c0e184cc80b7 0x1eec02d40638a06 0x1240e3852f066e)) (q (w 0x1abc102806280cb 0x23c4408891480d3 0x23dc27e80dc8133 0x93c4aa895f12c2) (w 0x2641dd82188137 0xcdc0e3879f0fda 0x186c37289808157 0x68404d83370156)))))) (q (q (q (q (q (w 0x24043800f0096 0x12401a80690a5e 0x124c011829d0006 0xd62ef800f01fe) (w 0x153c63781c71039 0x3c12681590012 0xd624980350046 0x8142c580e10c49)) (q (w 0x8743578e63176a 0xa7401a80490222 0xd600785df01fe 0x1a62a781c718c1) (w 0xd7c18e8b5f0d5d 0x3aa01ac29d006a 0x56204dc81d0e8e 0x24043802300d2))) (q (q (w 0x156c2b0813280d3 0xd400780551bd6 0x1a40248f2b053a 0x2ae28184930102) (w 0x24644cc85d10339 0x1b1c35a895b133a 0x20e401a800f0096 0x60c0558009010e)) (q (w 0x2b635a80228157 0x32e05580b18c66 0x365c06581b3118d 0x18cc259802302b2) (w 0x2400788390156 0x395411d40ab806a 0x1b6401a80091336 0x32e007804b071a)))) (q (q (q (w 0x25fa068c0090041 0x34406540dd8512 0x188c4b640cb8306 0x21c4be8021133a) (w 0x124c01180ab0012 0x71c3cf8db881a3 0x6844be896d01c3 0x2ac06886330046)) (q (w 0x32c0db80030092 0x32e01a89990d6e 0x32e06584930159 0xd400483a51581) (w 0x1a046e740d18156 0x34405580350012 0x1a4605804881df 0x124c068800901de))) (q (q (w 0x124c269802280d3 0x24034896112be 0x1a606580ab006a 0x68402480e112a9) (w 0x255c03486330046 0x32c01a895d0156 0x207c54e877081a3 0x180c4aa865511ee)) (q (w 0x2574068800302b2 0x24007804b12ae 0x8c0d080cb006a 0x3e05580690c66) (w 0x20451485c31891 0x8c05580350012 0x26034800f0c66 0x258447b88db12a9))))) (q (q (q (q (w 0x255c0f5895f12ba 0x140c53e8fde801f 0xd6004800103fa 0x1245d281c70eb9) (w 0x1a600480010006 0x1a46cb80ff11ed 0x373401a81df058e 0x1a60ef8090806b)) (q (w 0x3404097833f13c9 0xd4011863300d2 0xd60ef82c70012 0xd462b82551b9d) (w 0x32cc44f8a9e80d3 0x15ac133826119a2 0x2ec56486ed0a06 0x2060048ab10cc6))) (q (q (w 0x275a048c5032012 0x20ac64280ab86a6 0x20404889571306 0x24000803500d2) (w 0x8a01ac1df058e 0x255c0d0882b0156 0x2a145588091065a 0x77c16380090002)) (q (w 0x1492034c0350a92 0xe0417880230c66 0x2400089570342 0x212055c1df058e) (w 0x6ec0ef8aab0f92 0x286c6ee80b7081e 0x152405580858a06 0x1492055c069006a)))) (q (q (q (w 0xbdc3198d0106fe 0x2140d088fb0046 0x152403480ab18a6 0xd616381df006a) (w 0x27a034c44f1b9d 0x186c11840858012 0x255c04280230812 0x260c2e784b900d2)) (q (w 0xb1c0048001010e 0x245452389810006 0x642034c03512d2 0x402204fc5030c66) (w 0x1a404f85031072 0x20e40484069806a 0x684032409184aa 0x19438a802280cb))) (q (q (w 0xc16388fb09fa 0x24545ab895712d2 0xb1c0348091006a 0x19462b8dce80cb) (w 0x19616380690122 0x245403281170101 0xb1c01a80690122 0x245a18000806b)) (q (w 0x4da032c6330046 0x2e4c0f381e90e56 0x1d8c32e865b14c6 0x67c01e8af30ec2) (w 0x244427e85d70376 0x41cb806512aa 0x14ac7fe86890012 0x244e182c700aa))))))))) (q (q (q (q (q (q (q (q (w 0x56416380ff0c66 0x19407f8a4280cb 0x33c470d4065858e 0x207c54e86c70cda) (w 0x3c82034c38716c2 0x12c6828c631926 0x1fe2048c0090002 0xd4032409f882e)) (q (w 0x294c268830d0096 0x270a032c6331f5e 0x404c48040ab8012 0x269c13f80ab19be) (w 0x240008eed00ca 0x246c4ae804b05e2 0x337c7e289008157 0x306437540bb84fe))) (q (q (w 0x159c7e286411202 0x266405d877d13ea 0x3bb405581b70bee 0x3f0c00480010d6e) (w 0x1944d3891b12ba 0xf420d40ab92de 0x289c17e817d09fa 0x10c56b830d1202)) (q (w 0x25bc48d895d00ca 0xf63a587350156 0x153446b40bb8ef6 0x11943078135020e) (w 0x5741c2838708d6 0x13f401c883704e6 0x1fbc17e8dd502fa 0x2b5c01e89010f7a)))) (q (q (q (w 0x12e413f80ab0176 0x257448d89a712de 0x19402180090002 0x11c13686ec8073) (w 0xd4c6c981b7161a 0x375441b837f070e 0x9fc00480010d6e 0x11e03286a0807b)) (q (w 0x2e6a055c5971331 0x747af40bb9962 0x21ac076807a8197 0xc34126407b8536) (w 0x1aba068c6330046 0x18c15880e1840a 0x256c00e8d6280c7 0xdfc52c8961010e))) (q (q (w 0x2bdc16881b712be 0x1adc0258a4318c6 0x1e7c3ee80090002 0x12443787a70eca) (w 0x1fb2076c5df0ee6 0x21c5e880cb8196 0x2bfa077c6890c32 0x3bc47840d181a2)) (q (w 0x34404987970bbe 0x12c05f88f71206 0x88426880090002 0x1dca049c0ed0092) (w 0x3b405b80931bf6 0x32bc07788fe8127 0x23dc48188f101a2 0x24c27784f51aae))))) (q (q (q (q (w 0x3b662e8b5c8127 0xa3c3e040938126 0x162407684d10536 0x177c05440ef8126) (w 0x3bc00480ed09a2 0x2cd2049c0930e2a 0x208456689f50432 0xdb474380871d8e)) (q (w 0xc0ac80091816 0x114438b80f28153 0x14ac59981a281df 0x1d7c5c983ef01de) (w 0x2f3459c881f1046 0xf8c77786af0096 0x134400080a90b12 0x56400480ed0442))) (q (q (w 0x24e06880930006 0x8c2f683d70129 0x2541c78022812b 0x350c5da85f10b86) (w 0x25604980231b9a 0x5f41c4836319b1 0x6246c440a985e6 0x1cf43a9803112d2)) (q (w 0x318c68b8497062e 0x1d2c3af87451482 0x2e2c3bd87790eee 0x9413f81fb1baa) (w 0x402582f1070e 0x255c31989830012 0x9407688fa804b 0x24c04a85df122a)))) (q (q (q (w 0x1b8c4fd8086804b 0x375462587771482 0xa6c07688fb06da 0x436c8387004a) (w 0x25431989830012 0x24c2ef891512ae 0x1fdc1c08e7e804b 0x84447d815f0096)) (q (w 0x6dc05d808701da 0x260c2ef8915004a 0x2400086b712ae 0x9604a86330126) (w 0x140c5298a7f00c5 0xbe2012c02501da 0x406c048403182f6 0x56400486851486))) (q (q (w 0x946a18f4100c7 0x17da048c0230342 0x294c5da832100ca 0x20cc3074093804a) (w 0x208c0248b93044e 0x32d4336804b00d2 0x80c80b8dcf09de 0x24419086c1148e)) (q (w 0x46a1802502b2 0x8c04981a10012 0xc8404e86c080d3 0x2460118003004a) (w 0x21fc4b0817d195d 0xf204ac52f0cee 0x244c59d805b199e 0x2544b988f912aa)))))) (q (q (q (q (q (w 0xf629781a1004a 0x7944c1859f1229 0x14bc01e895712d2 0x2ac480405b89de) (w 0x257448d896f134e 0x11bc33b8034812b 0x16c53f804b019e 0x940048001012a)) (q (w 0xc024852f0342 0x20202dc0910046 0x1a4048805b1e82 0x16e0498d43004a) (w 0x213447d8c8b0151 0x15542ab81eb1cae 0x1a600480010442 0x1a4096814511f5))) (q (q (w 0xfbc2e3864b0b9e 0x1d7c4fa8b930e16 0x207c4108823104a 0x12c34281a319ae) (w 0x240008159004a 0x16e38a805a80d3 0x23da040c1a100c5 0x171c04c8811174a)) (q (w 0x24000875f153a 0x1eb407540918096 0x1f844ad40918122 0x9431986a08127) (w 0x244c295862e8133 0x6ec02a87b911e2 0xac63f806300fe 0x1a1416e854f15e6)))) (q (q (q (w 0x18cc7e1808702b2 0x16c1b68049004a 0x2404c804b1486 0x134401a803880c7) (w 0x2640258063010a 0x11ba031c05b004a 0x134411080cf0cee 0x24000804b006a)) (q (w 0x8c00180490a5e 0x26627a88f880ff 0x1344110803d0cee 0xf603180230a5e) (w 0x25a448a859f11f5 0x16c01e8047001e 0x18c011852f004a 0x1c341208982807b))) (q (q (w 0x32bc4b9817d09fa 0x1fc186803d12c2 0xc024852f004a 0x25201ec0630046) (w 0x9401e80390486 0x269c7988e50807b 0x16c01280090072 0x1a01cc03d02b2)) (q (w 0xa6c0de8fb70832 0x8c02d8081061a 0x18c01e80250012 0x2d0c47840478072) (w 0x2bcc01589c30376 0x29fc177804b0d0a 0xe4023850314a6 0x4043803d02b2))))) (q (q (q (q (w 0x8c02d80250012 0x194624402b80c6 0x16c03180230056 0xe601287c9004a) (w 0xc032809d14fd 0x8c0158039004a 0x24401a403d80c6 0xc024852f0342)) (q (w 0x19401e804b0072 0x9403180230056 0x11c06e895c808f 0x19401c8003007a) (w 0x9403180230056 0xe600180488057 0xf636383e71ff9 0x8401e8a4707d1))) (q (q (w 0x94025805b0056 0x1b1c6e780090002 0x18cc04280688043 0x16c01280210046) (w 0x1fb423181ae8043 0x1f943ee8b93000a 0x65c00e8d630fc6 0x21244b8896d02fa)) (q (w 0x283c0a9841711f2 0x1600480010442 0x260c0da8a131615 0x21c4b4897d1302) (w 0x25bc0b189a6807b 0x185c01e8221000a 0x12142e184ef1bb2 0x34040cd8b1f0d82)))) (q (q (q (w 0x12400780210642 0x291c04380250006 0x25a2010c05b0056 0x160c27a803d89fa) (w 0x1eec3f68c2d02fa 0x8c0d0852f038e 0x124523800f0042 0xac02d80250006)) (q (w 0x861b68022801f 0x183a023c1a1189a 0x1660b2805919e2 0x2cb424384f50009) (w 0x25b44b4866d006e 0x1644b788f912e6 0x21c71b8c0b0092 0x27d440f8b4b153a))) (q (q (w 0x3bec4118b931042 0x240ac802b008e 0x291c02d8025001e 0xac1908a530056) (w 0x14c5ab8042800b 0x13c404c4005800a 0x3c01e88fa801f 0xae01a897e804b)) (q (w 0xde001804f02b1 0x25b435a844f0045 0x56201ec00514ba 0x2a7440f803d1576) (w 0xf6004800110de 0x5641cb87a10dc1 0x2fc01e80490006 0x4110800f11f2))))))) (q (q (q (q (q (q (w 0xdc000403d8012 0x28400240378012 0x10c0e380228087 0xdc024886f0f3e) (w 0x3c47c80bf05ee 0x12c01e82211226 0x28e2007c00518a6 0x19b462980378182)) (q (w 0x12007c005001e 0x3c4b4803d9b2e 0xb9c0908b84801f 0xe62023c0050622) (w 0x2bfc015404f82f2 0x291c145804b063a 0x142998d971452 0x23fc06189188057))) (q (q (w 0xa2c025802b0162 0x14cc5238a291b2e 0x1418e8aff001e 0x2460d80008057) (w 0x56431980230342 0x2efa029c0051b2e 0x12c03d80bd0362 0x33c454e881f00a6)) (q (w 0x2bfc0078533148e 0x8c6cb81a1063a 0x13bc51485c30c66 0x564024800514fa) (w 0x365c3198dcf0056 0x2bfc3198faf000a 0xdba015c005063a 0x2bfc523804b1e82)))) (q (q (q (w 0x18cc0118005063a 0x365c163827880a7 0x291c29980090c66 0x14c0158003000a) (w 0x14e553800e8057 0x12202cc44f0009 0x2a5c3cf8003038e 0x167402c80230342)) (q (w 0x16e00784f709a2 0x12031c02b0b31 0x17245df4037806e 0x684007806300cb) (w 0x2a7440f80370046 0xb9c0d880b709b6 0xe5c025829b1b26 0x16c0ac805306fe))) (q (q (w 0x426884f7082e 0x1418e800f0012 0x1c253405381ca 0x2401181a114aa) (w 0x1e2a48005063a 0x1c1b68a531895 0x3b6a003c005063a 0x12c4c183970972)) (q (w 0xdc52985c304e2 0x462b8a2902c2 0x1418e800f0012 0x176459a405b8056) (w 0xac00780550a56 0x1c75b80e50b3a 0x3940ac805b1b9e 0x29542fb859d00a6))))) (q (q (q (q (w 0xc740ac805b1b9e 0x3942ce802b000a 0x1ecc023405580a6 0x20c14d83ab03ea) (w 0xd4529804b122a 0xc7402980551452 0xd6072859d000a 0x8c0d0852f0ced)) (q (w 0x29f402c8a5303ca 0x1418e80030092 0x3c0158caf0b3a 0x3c278871e808f) (w 0x1c0ac802b195e 0x1e2ce8035008e 0xd400381e514f9 0x28a40024007800a))) (q (q (w 0x167400381df0bee 0x8462540078056 0x1412181990342 0x146cb8549000e) (w 0xd60038e1a8043 0x56402586191455 0x16401b8087134a 0xd40118c5718a6)) (q (w 0x2400089990bb6 0x1c01589a70972 0x2b2003c00f000a 0xf8c003403586da) (w 0x3bbc0778b38806f 0x2400385890d5e 0xc7460583be808f 0x14e003802b000a)))) (q (q (q (w 0x1c605810f104d 0x8c015800302b2 0x15fc295804706da 0x208441189f51726) (w 0x84000804b1836 0xf4012800302b2 0x12e4004800701da 0x1aba001c035001e)) (q (w 0xc14d803700a6 0xac1b68b348007 0xb5459a40038006 0x10c0118e870a5e) (w 0xc0248021159a 0x3c012802b010e 0x177c00380ed007a 0xde01b8035800e))) (q (q (w 0x3c4c180250fb5 0x12400380ed007a 0x208c5c980230006 0x2400083970dc2) (w 0x1401a8c570042 0xf601b804b0056 0x14bc4088b33195d 0x8c0018049001e)) (q (w 0x208c5c9881f153a 0x2400083970dc2 0x1401a8c570042 0xf401b804b0056) (w 0x6dc52e80888003 0xac00380350002 0xbac000c6b7000a 0x160008e6c8007)))))) (q (q (q (q (q (w 0x376c49c868712c5 0x2ba407840078002 0x44e4400980de 0x862c48d7c801f) (w 0x17e2011c001138d 0x44cf402b8002 0xde00085f4806b 0x241a01ec0011351)) (q (w 0x44c240438002 0x12e000850a808f 0x26da029c00112e9 0x449c40558002) (w 0x16e00089b080b3 0x2192031c00112c5 0x449040698002 0x1fe000889680f7))) (q (q (w 0x1d32040c00103ed 0x45b240838002 0x21e0008e5e810b 0x8f2044c0011c89) (w 0x41e440918002 0x266000842a812b 0x7a04ec0011e29 0x422f401f8002)) (q (w 0x2a600086588143 0xd2000c001194d 0xaa40ba40ab9156 0x2c610b8054815b) (w 0x85205dc58b1c29 0xe9c18740bf8b1e 0x17602e88128183 0x18200ec01d13c1)))) (q (q (q (w 0x1794216406183da 0x2be05781e08187 0x46a067c30302d9 0x13f405c40898112) (w 0x34634481dc8173 0x29b2019c6430065 0x3762c580130842 0x122076c5610091)) (q (w 0x14fc02440ef8aca 0x3de222804881e7 0x12207fc53b0091 0x148c02441078a82) (w 0x4462908048821f 0x15ba024c5270091 0x143409241138a1a 0x45e2868456822b))) (q (q (w 0x4208cc50d0245 0x944ef40118a1a 0x47e14082848237 0x109c02c82f100f5) (w 0x161463a80308243 0x14c400c41238972 0x1e4c2c385510a9a 0x10cc217846917e2)) (q (w 0x9dc11985e709f6 0x11e200cc4b90d2e 0x4962c384650a62 0xc40be8469007d) (w 0x15440a7870f024a 0x9dc00c84150246 0x13ec2f3868f0d2e 0x96c34540198972))))) (q (q (q (q (w 0x104c07e84d700da 0x200c4fa86d91c56 0x201c38587fb14ce 0x12e4617803918ea) (w 0x1e4c0bb80c30a56 0x179435c88051726 0xb5c081403189f6 0x187c30e817b018a)) (q (w 0x1cc323802e807f 0x1b627d84b9185e 0x1bcc63e85d30029 0xd2039c08b19ee) (w 0x30e02d80550c32 0x66c33e808b00f1 0x22e666896080f3 0x1b5c79481ad15c1))) (q (q (w 0x3f6359822e818b 0x25606186330129 0x21a061c4711e31 0xe1c370881d0e8a) (w 0x12408280a10372 0xd4c26780c301fe 0x6dc03180ff0dae 0x44468a8048810f)) (q (w 0x40e0b481148187 0x1b4c36880f306e9 0x3bc07680148247 0x1d4314806081db) (w 0xf1c7ab862880c3 0x3be079805e80eb 0x3ba079c4370221 0x1e403940ef820e)))) (q (q (q (w 0x1614288833480e7 0x8e4143866080f3 0x162c2108400820f 0x338c033811e824b) (w 0x155436d86970466 0x374c03740678aae 0x282c7cb411f9672 0x1b541258111021e)) (q (w 0x3fc528810f8da2 0x1524087412d949a 0x173c019410f81fe 0x2e4c05c8c228067) (w 0x2c2c3f687f50fba 0xf402180530c86 0x18c02a805b012a 0x6435987c2825f))) (q (q (w 0x1ce400d8b9313ea 0x1ae44018abd100a 0x1d0c105807f0046 0x3c0200cc0390436) (w 0x3fc0488dd908fe 0x4844e680628047 0x4ce1b48d4c8243 0x2ce416081a90145)) (q (w 0x150c08284cf0816 0x4d61a98c8f179e 0x6e409a8129055d 0x2a4556881d0e8a) (w 0x2cc00189d100b2 0x1c09981211bc6 0xbd451f413785de 0xa09dc0a903d6)))))))) (q (q (q (q (q (w 0x100c01d413d93a2 0x14ac0b984cf01f6 0x28bc5c988290b0a 0x3374093403b8972) (w 0xf442678617012a 0xe441485850a56 0x4a2093c0530972 0xad401e412986f2)) (q (w 0x18cc1658bc900ca 0xd402c804700a6 0x4dc09e805f036e 0x1b5c59c847f07ea) (w 0x4ec17781331a12 0x2b842678cdd001e 0x4846f180b30252 0x1dba032c0b7000e))) (q (q (w 0x2c404c83350076 0x4dc0db80390c66 0x11c02981b90592 0x3c09d813300b2) (w 0x28c08283531bc6 0x2dc17782c10352 0x194647840b1672 0x2cc0948ae1099e)) (q (w 0xf201dc0070242 0x2af43de8873024e 0x2643d18a9d13ea 0x4ec31984d90162) (w 0x2b842678403001e 0x11c03180b30252 0x1c0908de300a6 0x122032c13d0076)))) (q (q (q (w 0x6dc09b886301c6 0x6e401d838100ca 0x4f40318059008e 0x4a457084cf19ba) (w 0x4846f18133001e 0x1e17780070166 0xda4647847f010d 0xa6c17782bf099e)) (q (w 0x14201dc0ff000e 0x30c0248f4d0baa 0x3fc025809119ba 0x10c17e807b0166) (w 0x18c177803b0166 0x34000403b89a2 0x4e403581471bf6 0x359415f82bd02b6))) (q (q (w 0x6e41b4802d14de 0x2c431837f070e 0xec00784d10536 0x18c00382ef09a2) (w 0x454051400b836e 0x8ac40080d70f12 0x10c20582fd00f6 0x2b8466a84cb099e)) (q (w 0x91c1b48c8f06f6 0xa6c1778eb9057e 0x5ac13083c48093 0x714032c2e903fe) (w 0x1314205810d1002 0x19402640878536 0x3afc1e2404d838a 0x2fc02d406585c6))))) (q (q (w 0x20c00a85c90e0a 0x1941728df90362 0x1ec0db829b01b2 0x1c14606805a802b) (w 0xba401e81b10b92 0x13403780151bf6 0x323c15d80870a9e 0x1ec0db829b05de)) (w 0x124059804305fa 0x1c1200ac063000e 0xf40d880658b92 0x21e14d8dfb05d2)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1053968765165699183),(1,1572928),(2,252),(3,139101107306553),(4,14497104034),(5,76776124462787354618699798),(6,1139539913106489500),(7,1753177),(8,878304192388882523),(10,23204159836379907737814109905625689407045962899513),(11,574474002033229249557520736392),(12,631421964218832955930405511224),(13,1261091464453488645),(14,3468397747512373895194),(15,9408979020251944943736),(16,129207851663559),(17,16980295770),(18,14362542169),(19,4169450608248899690569),(20,13909390027611965939753),(21,16108036264),(22,139100771770521),(23,13577348635934931648585),(24,2843689398674844051277013636573905351661256708),(25,38387564223372725196644425),(26,983140),(27,16108036326),(28,2089050),(29,76776124462787354820272185),(30,15436021862),(31,500914421664109477556180666857734443089924),(32,1245321),(33,10201530392),(34,139104127295672),(35,14362280022),(36,626462646393381635116449144889),(37,14564376728),(38,42206883549384292039591071871766126728),(39,3925104034004060377297443390813271191539884036),(40,139104060407995),(41,983112),(42,16107110512),(43,15772172437),(44,12214796342),(45,15704457322),(46,102815948292244),(47,13691617436),(48,76775423468534994893578399),(49,12885884992),(50,38387342839922543406161958),(51,63478101039934802716114156096370237480),(52,983045),(53,11476992165),(54,4683657445824024747046153008219252788881268740),(55,13020446869),(56,1040444776573755561),(57,1148544913002389682),(58,8633923006042299736218),(60,58492400721436198648744873066158841888),(61,11275272232),(62,1540297599121809430),(63,1245273),(64,8855509139100660187321),(65,824250549083619368),(66,7084396501101918355620),(67,30575956002479606015182711751550156873),(68,64684615736876561765007380),(69,1080992566315163712),(70,12618608874397387964503),(71,13020446739),(72,14765703364),(73,105563317633057),(74,15704457325),(75,106663500767381),(76,1966185),(77,210562785706075),(78,58035154758078134184247444),(79,38387195211919610905960510),(80,1139521764922949727),(81,7158138430403755819156),(83,139101174423716),(84,14362280031),(85,10201366617),(86,139103053504675),(87,7158160952250988773529),(92,106389641500116828409045017),(93,1071983719337189542),(94,7896035226495579611288),(96,869295345343258793),(97,990902981179383898),(98,1139540460714778793),(99,10256632915856673923090),(100,3568500362639103587725493971852160064572080153),(101,1661890392289534053),(102,873798943896707223),(103,84629271813875194875027476),(104,111229809516662424228167786),(106,12987052814030078664736),(107,968380584794800279),(109,864783497633407033),(110,8560329699925742239912),(111,963877534856052887),(112,15503605909),(117,190221820592219),(118,122609976328282),(119,139103053381722),(120,120960776159394),(121,122060555370571),(122,107764555915415),(123,112713566543962),(124,127008828219545),(126,96722920871109212194676796),(127,16980353114),(128,15906660549),(129,1004404981955256411),(131,5152328784461836000522216205066413),(134,120960776249506),(135,16979320922),(136,122060556288090),(137,139652943757403),(138,837756402579759195),(139,1053955576194228315),(140,878288799226093659),(141,106393368197325612710068310),(142,6494033127949890166889),(143,873801694152302741),(145,139104060186714),(146,1040449724980166851),(148,1139505824823189652),(149,1139537714083274921),(150,210023700488254),(151,594281949503797036364086444123),(152,188186230407953749620159610884),(154,52177330752184623557342820854802112567),(159,7932969250889412305072),(160,105565801160859),(163,1139532214310314133),(165,562205955398371524500925653173606552100868),(168,1396146674501689375),(170,115461787583979924948213800),(175,111230030805563951274442817),(191,23576414872910430543773720),(192,12617965721),(194,105563922088092),(195,105563922071704),(198,869297543963754644),(199,1080992561953177711),(202,106115624296618),(204,140203236507841),(211,1148547113099509799),(219,17046683768),(220,12483231802),(223,9335115454174998118564),(229,15436030057),(232,106115422822563),(235,571996610686721521227194974366),(245,117660629852224),(258,15504007317),(260,139104396091613),(269,991304),(277,100616656674964),(281,13577312605488242360365),(285,572017633064214590),(300,1396176911138742319),(308,3468379743009133297689),(311,131405465510039),(328,97868078973093),(343,16980082860),(364,15503646869),(381,819738703186133049),(395,215509513912350),(408,1724945184716423224),(426,4382532011717853905142556598740806126390181892),(430,4464621031974131736617),(432,8744625990132565426349),(443,126455112474729),(479,127008828227752),(480,1144019871287689398),(518,13691822274),(563,864793395251150911),(566,128452353245149422426865732),(572,279798025736176287515788148740),(580,14094897809208094949455),(639,4464580491882179076121),(660,76473413496160157006807132),(670,16980123801),(693,140202699579566),(723,1080969476504428716),(730,264946674236686412472698241028),(757,11275280489),(791,12987016785231851560985),(793,2072817),(815,106115422822564),(821,132507192058014),(834,1144019870952112191),(846,104466155413652),(850,2080894),(853,1144028117692047546),(871,8634080632029593223327),(881,14093884489946221781051),(883,112162736734356),(894,127008827957397),(900,279807093712962675748760846361),(901,3547457),(906,2072811),(919,3186967),(924,3514649),(929,16107118704),(930,3416379),(931,3416411),(932,1558296054712688666),(960,1720444882751332411),(969,12987052825575151968288),(984,1071984270166909123),(993,1080992568865316964),(998,13356014728647979868234),(999,115461787800179096549769316),(1006,3416427),(1017,1139540460647669929),(1031,38387859393793702656196664),(1034,9335025397027334176920),(1036,3023169),(1044,12987016785233059700809),(1063,31435871735624143573663766),(1079,1540281106246066198),(1089,1139516820543537300),(1255,12214804534),(1257,12885893184),(1267,279802256865864481424481378329),(1269,3383607),(1274,3481969),(1276,16980517057),(1281,3481959),(1285,16980222155),(1294,16980476097),(1307,38387564218867476167639113),(1310,113645742415289237530812481),(1312,3383679),(1316,106115422855337),(1318,210015244476478),(1323,139104396091548),(1328,38387342839917045445427232),(1331,3383639),(1334,70126220951332925597876386),(1335,104466222637210),(1337,3449209),(1341,15906414786),(1358,3449175),(1360,16980345025),(1375,6789226075724801400982),(1382,16107503721),(1385,139102986444957),(1386,9334921800491271078058),(1392,16980353196),(1412,13577312604388730675248),(1413,13577312605488510992457),(1426,1720444884228071518),(1436,1589427),(1439,94569275646117),(1445,3449191),(1450,69823657405494696363671704),(1479,115461271264300345173467208),(1481,3514721),(1484,15168135351),(1488,7084410014100092207255),(1491,1139543212782231701),(1513,127006345191593),(1526,8744810636617775857818),(1534,12282265753),(1536,12617973923),(1537,1139542662825345181),(1538,1071984270166769859),(1540,10201538649),(1542,15772180658),(1549,1720444882952609847),(1552,1044962121572835496),(1554,115461271264297046370148446),(1562,115461049885357061880930398),(1566,819747501359702073),(1568,106115221569693),(1579,16980467905),(1583,8486524692189158899862),(1590,131957099675729),(1591,115461271264300344905031774),(1594,12986931216290182438985),(1604,963877533245440151),(1607,16980213949),(1608,1004408832393609375),(1610,864793391560163391),(1611,8855491103255029473344),(1629,1558297154224087069),(1631,15772082339),(1637,1720444882952659003),(1642,120960708714644),(1644,96718751334932021290401817),(1646,1663173),(1668,103366442500249),(1675,1720444884228071486),(1684,139100771614868),(1696,140203236270255),(1713,13355951676603929239626),(1721,15235383493),(1736,1720444882751332407),(1738,1851575),(1747,130304477339796),(1750,15906480276),(1754,139100167708820),(1756,1540287703517159497),(1764,14362288214),(1768,16980517084),(1772,2072812),(1777,139102650704025),(1782,9408807860376494784662),(1785,1080961229026295973),(1789,127005875314838),(1791,8523364145386782736542),(1803,17046683769),(1808,14430011545),(1810,13208377722364716572713),(1811,14765711513),(1813,1540297599121809478),(1828,1080990361923018823),(1835,117656267817055),(1861,1040455773703495846),(1862,139101174423700),(1873,93700237387201062685179976),(1900,1080992568865448047),(1907,279805884750231566270775984150),(1908,8633941019887630368831),(1911,1892515),(1917,115461049885357062149365854),(1925,9408879933363896836265),(1933,8855301946572114747451),(1936,6288116494234704843226664334442552),(1941,12953542809),(1945,106663500800151),(1946,864793391559934015),(1970,126456052408487),(1994,103366375350441),(2003,767595368392479715489584840816),(2019,1080994218401947820),(2021,5172608730274814856774245351186568),(2064,30226023524740091458338844),(2070,1144046262451822692),(2082,93700606277005850618298406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2223197 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1960d880650105 0x9bc05d80010475 0x21c03282e50d56 0x47c02d80950a9e) (w 0xa6c1778015001a 0x10c17e807b016a 0xe1c00380490166 0x603181b70372)) (q (w 0x46200ac3791f29 0x47c5f6806580c2 0x1fcc60082bd001a 0x54570800106d2) (w 0x10c02082fd00f6 0xbbc02480b50166 0x1c02980630536 0x13407b806e8003))) (q (q (w 0x3614d82bb0186 0x44417481c901d9 0x8ac66e840b01ae 0xda4647800d099e) (w 0xbbc6f180410daa 0x3607f80070536 0x317c17e80d30085 0x1abc006807b077e)) (q (w 0xbbc00580470002 0xd403180070536 0x60412382908017 0x77c17e804317fa) (w 0x13603180070536 0x3c2043c1c50179 0xb940b58c890096 0xa6c00a8ae105d2)))) (q (q (q (w 0x2c61778007010e 0x2c40d8884f0105 0x2640298047004a 0x1c026807b0c66) (w 0x1bc606812e8107 0x1cc02480371f96 0xa6c17780410106 0x18cc04c803900c6)) (q (w 0x1c005804d00f6 0xf42018ee68017 0x3e42678047001e 0x1abc00580b31bc6) (w 0x13403d801515c2 0x14c319809900aa 0x30a005c0070536 0x13636a8a0b06d2))) (q (q (w 0xf4074809f0075 0x2dc17e807b1bf6 0x14c00380630016 0x40064083836e) (w 0x6dc1c38083008e 0x18c17e807b006a 0x366ca80068003 0x29840db8ded0121)) (q (w 0x16c0618483095a 0x1bc60683fd07fe 0x3417481c9038a 0xf407380e90536) (w 0xda400580b71bf6 0x1ec00a8ae105de 0x1c031804305fa 0x10401b8206801b))))) (q (q (q (q (w 0x2e9c05b82e70b4e 0x2dc6fd80150536 0x10c17e807b0016 0xaec177800700c6) (w 0x131455f810c806f 0xa6c1778037001a 0x54570800b016e 0x18c02182fd00f6)) (q (w 0x54157400d800e 0x18c02182fd00f6 0x12a006c00d000e 0x6e400080390092) (w 0x3415f84cb06d2 0x1ec00a8ae10536 0x1c031804305fa 0x2d415f400185de))) (q (q (w 0x540008c8f00be 0xbbc02182fd00f6 0x603180070536 0x53408a80390075) (w 0x1cbc04780a3018e 0xc1426787670816 0xa6c16381df0352 0xb4072800b016e)) (q (w 0x3354023837b191e 0x6045fe824715c2 0x3600080b3000e 0x91c0068b3f05d1) (w 0x2dc0008bfd0302 0x1c14d82ef0016 0x17c0d680da8003 0x60415f82bd016a)))) (q (q (q (w 0x1c14d82ef191e 0x1acc47f400b8002 0x564e98301001b 0xc17f86b31231) (w 0x7bc057402d8002 0x334051814101f6 0xb40d484cf0816 0xbbc5fe80b30302)) (q (w 0x2c2a180070536 0x12c043810c800f 0x1c00a400b8a86 0x153c04d40018002) (w 0x374429580ff1b22 0x8ea003c05900c6 0x18c1c68007031e 0x1e04a805b00b2))) (q (q (w 0x36b404c8205025d 0xd24357823f00be 0x6e41b4829d00a2 0x164031837f0702) (w 0x6dc3198c030072 0x2e46b14015800e 0x1fb43fa87dd1726 0x814267402d9616)) (q (w 0x2e8437940378202 0xaa01dc56b1bda 0x1ec4210803b1e16 0xdc357829d1672) (w 0x264097802d0c82 0xd403186d700a6 0x15402d8039012a 0x1c0db80430c66)))))) (q (q (q (q (q (w 0x12e403c89e68077 0x14c03f87451726 0xf540dc87790efe 0x5401d835306d2) (w 0x15401c80590002 0x5f400381b70c66 0x14a00ac0630086 0x11c05482690972)) (q (w 0x18c021817d002a 0x56319805500b2 0x369a01dc0cb1615 0x29ec1fa805f0102) (w 0x1b5c267803708fe 0x1a6201bc0b30c66 0xc5c23c83551032 0xe0400e810b0212))) (q (q (w 0xda464781b908b2 0x1924323803706a6 0x9c01e803b0c82 0x1a402980990972) (w 0x18cc02a803500b2 0xe471380470152 0x18c0008c03002a 0x6dc319809500b6)) (q (w 0x3846944015800e 0x101c236401d853a 0xd5c2a885b508f2 0x6e41c089e701d6) (w 0x1d1c03d81ad003a 0x1efc324864704fe 0x18bc01687090f76 0x14c04c812f0972)))) (q (q (q (w 0xd402c806300d2 0x15402d8039012a 0x14ac00381b70c66 0x10c00a8ae1045a) (w 0x141406e8008803b 0x20a401e80471dde 0x1fd45a58b931c4a 0x14c0158b090fde)) (q (w 0x9fc566803900b2 0x2cc094805500f6 0x542958ae1003a 0x18cc04a805b00c6) (w 0x1e38a8007036e 0x2904371854f021d 0xd4c0c78cd90eee 0x3bbc08640098372))) (q (q (w 0x26409780730096 0x323c00481b70072 0x18c00086d506d2 0x18cc02180070536) (w 0x5607c86ae8013 0x18cc02a8027007a 0x2cc66a804700a6 0x16c003829b0012)) (q (w 0x1c240294009812a 0x18cc02a8acd04fe 0x3e540c0807b0086 0x242958ae106f2) (w 0x1c540038063012a 0x260e586b8800f 0x290435286851499 0x1fc004801d8ff6))))) (q (q (q (q (w 0xb61fa8814804f 0x345a01bca4d1c2d 0x26044968983071a 0xec2ac8c6e8077) (w 0x26435c87fb1482 0x23d40be80ce8077 0x253201ec387121e 0x1e0464a8ee9146e)) (q (w 0xf2021c12d0a9e 0x1b841bf8f3517a6 0x1fec520854f1df6 0x3bea01ec8050e72) (w 0x4642c940478a9e 0x25f46dc89988093 0xa028c6b312da 0x38201dc6a50076))) (q (q (w 0x1acc0444059853a 0x152c2a7898880bf 0x18c046811a80c7 0x1fec4028a671726) (w 0x17a034c07f0012 0x12c26680a500b2 0x1b5429580ff00d2 0x27202fc001000e)) (q (w 0xa743738079835a 0x1e603c82c280f7 0x170c00684ff0005 0x5c43358063180a) (w 0xfd403d83c10022 0x131c206801301be 0x44c01d806900be 0x3fc29580070002)))) (q (q (q (w 0x61c03f854315c2 0x31ba006c6d50a8a 0x1ae43fd8a410a9e 0x385a008c0990d4a) (w 0x13fc48540138a9e 0x4c61a803b92ce 0x3d943fd811d1482 0x51c02c81bf0012)) (q (w 0x2b84295829d020e 0x1fc00882090082 0x1b54000800701fe 0x2142f780168027) (w 0x108459c806f0356 0x9c0208205102a 0x3457084c30026 0x1b5407f807f0022))) (q (q (w 0x1ea008c001000e 0x4e2a18ae1015a 0x45c03b84a116a9 0x6ac03c4017824a) (w 0x5c01340418586 0x4400980411672 0x2b8407f80070002 0x4600686d50a86)) (q (w 0x44260802d0819 0x3636a8543001a 0x142008c6b30125 0x1ae43fd8a6705b2) (w 0x403f80070bd6 0x24fc63a804e8027 0x122401e8f3511ee 0x290403f8a4d0a9e))))))) (q (q (q (q (q (q (w 0x385c4028b930ff6 0x8b407f852b1732 0x1ae440287390036 0x1c5708f950bd6) (w 0x3400086d500fe 0xb7c08c8a6e802f 0xff427384eb0d9e 0x2b40a3806f057a)) (q (w 0x130c14d854501fe 0x6c0238e168037 0x2940098017040a 0x1ae43fd8a4101fe) (w 0x2b840068f950bd6 0x1c00086d500fe 0x1524526803a8027 0xdfc1d88dff09da))) (q (q (w 0x1a74030858b1e66 0xb0c0d58b9900ba 0x153c07540178536 0x32200dc7fd0e8e) (w 0x254c27f85510a9a 0x6c4bc89671216 0x29042f5807f02aa 0x1c2c40287390ff6)) (q (w 0x5c024401b900e 0x6c5cc805d00c2 0xb0c02581ab09a2 0x3fc2958013099a) (w 0x290414d82c70a8a 0x3e542f586b90ff6 0x1fc0038ae1001a 0x6a009c0010daa)))) (q (q (q (w 0x35cc00880d51732 0x1ae44028b930026 0x341638f950bd6 0x14ac003800100fe) (w 0x1b54570854301fe 0x4140318516801b 0x1a1401b401380ba 0x1fec3a38a410026)) (q (w 0x17ac00786b90ffa 0x1b9c032805c8027 0x29343524017853a 0x86a00dc7fb1482) (w 0x5c00e8003147a 0x17ac0098e21081a 0x3405981810252 0x3fc29580070002))) (q (q (w 0x1b542a1854515c2 0x4e00c8002801b 0x256c4b6862f1339 0x20145c986b311fe) (w 0x1c000807f0d72 0x1b5431980990a56 0x6614e8db4802f 0x19043a4815f12ad)) (q (w 0x40c08a81670de6 0x162c07a80a3020a 0x3a8a00ec6af1ae6 0x9e7d38f211052) (w 0x2cc319801d1a11 0x18641ae401d9dde 0x25a44ab8983122a 0x103c715898112fa))))) (q (q (q (q (w 0x3bbc00e86ad14da 0x299c5c98019004e 0x20143a389f513d6 0x1ae43fe88030ff6) (w 0x14ac0038001001e 0x150c04c854501fe 0x2b84094802b0302 0x3431980170166)) (q (w 0x1524294400d8daa 0x141420683f509ce 0x18cc00b800d1c42 0x1b542a1852b000e) (w 0x13b403b8020801b 0x3200bc103022a 0x302435c400d8e2a 0x441ea401986ee))) (q (q (w 0x7635984668023 0x1ae4403870b0021 0x46001807f0132 0x42010cf1b1299) (w 0x1c0008353003a 0x46319800d06d2 0x150c0268dad1bb1 0x325c045802e804f)) (q (w 0x2e3c013804312c2 0x200c3fd89f51482 0x1a9404c86b90e2a 0x323c1b480070002) (w 0x28a013c07f001a 0x15c35780d7002e 0xdec1b48cbf181a 0x18cc01340178536)))) (q (q (q (w 0x3f4184800a804f 0x26435c88070e16 0x323c1a980070002 0x3400880250c66) (w 0x5c03980128017 0x9c01c86330016 0x1c00080110536 0x389c011400b801a)) (q (w 0x3464785430016 0x21bc05b81348023 0xc7c4be8931128e 0x1d1435c85eb0d66) (w 0x207c40e8a9d14e6 0x400886a5149a 0x1c713800f0166 0x1a1464785430016))) (q (q (w 0x22009c00d06d2 0xb9a004c29b002a 0x250a00ac86f016e 0x18c00a89891996) (w 0xda4008801b06fe 0x299c520830b0536 0x3c00980090ff6 0x323c2a1800b1c4e)) (q (w 0xc0008007001a 0x104c01f806c8007 0x21544b6899d1336 0x152c71581770d66) (w 0x27d4539803908b2 0x2e4c3fd8a671006 0x201c38583d5100a 0x264713800f0d72)))))) (q (q (q (q (q (w 0x2600e8e271b92 0x249c4a0814b0061 0xe42a58841129a 0x41140d38e488023) (w 0x104c4b64013881e 0x9dc13e86b32042 0x5ec0bb8e2b0026 0x299c4f5803908b2)) (q (w 0xf4c1b480090ff6 0x1ae4403870b07aa 0x18cc04c8e27001e 0x323c2a1800b0006) (w 0x40068353000e 0x150c0058e271b92 0x4e003800d191e 0x20f44958db90061))) (q (q (w 0xe42a580110702 0xe044a1401194ce 0x4c0108011125a 0xda41a980090bf6) (w 0x1ae44018a030ff6 0x18cc04c8e27001e 0x323c2a1800b0006 0x260038001001a)) (q (w 0x5fc09882590465 0x32ec3c981510826 0x7ac4948e2b0972 0x24fc4ab895512c2) (w 0x11641b48009108a 0x1ff43a3803901ca 0x299c4f5880313ea 0x1ae44028b930ff6)))) (q (q (q (w 0x18cc04c8e27001e 0x323c2a1800b0006 0x260038001001a 0x2cfc0c281ef01f5) (w 0x4617382e9077a 0x1fec533807d0071 0x372404c800f0d72 0x2ff41858011016e)) (q (w 0xc31980090536 0x150c00580b31c4e 0x34647837906f6 0x3f1a000c001000e) (w 0x15241bf811106c2 0x3ca001cb251a2e 0x1e59287cd0a92 0x185c76c800301a1))) (q (q (w 0x3104368812b0232 0x1d4030818d00de 0x197c0e8829d15c2 0x418c83731492) (w 0x1fec520880313ea 0x31b407f80068007 0x1f3c096854f00ce 0x27d45208003184a)) (q (w 0x1ff440187fb0fba 0x2640ef80010796 0x1acc17d86b88007 0x315c04c87430006) (w 0x220a001cc090002 0xdfc0ca806b01c2 0x290471286df1332 0x1ae440187fb1406))))) (q (q (q (q (w 0x40b44cd80ab1232 0x30f456680010d66 0x273c14e87150006 0xac61040078e86) (w 0x306c72b85890d5e 0x1fec4078a411332 0x2ac4a386b9072e 0x30f456686b31262)) (q (w 0x263a180070006 0x1acc05583310f9d 0x2b3461e80070012 0xe0008f2b0006) (w 0x25b401786171439 0x40b43e7882113ea 0xc00086b30e2a 0xe7c56a40038e86))) (q (q (w 0x131427340078002 0x3a2c64484a3024a 0x1bf404b841f0b82 0x37ec03881cd0752) (w 0xcc061400997a6 0x3144b686171f8e 0x304114800715c2 0xdcc7ca8e8d0536)) (q (w 0x266c00080a70352 0x6a435980091332 0xc00080a71d1a 0x97c6f940078e2a) (w 0x395c1bf813f05ca 0x1fec5208b251a2e 0x266c48c83030d72 0x2b3435980ab11fe)))) (q (q (q (w 0x29c14d8373000e 0x1c540018001060e 0x41b980030302 0x2872001c6a50e86) (w 0xc64003c001008a 0x81416140098002 0x3bbc64881d70d5a 0x9141b98d410332)) (q (w 0x28745508ae10492 0x2e0008007060e 0x1f0c48c80290031 0x2c35989991262) (w 0x14f400382ef060e 0x24000800318ae 0x14c04c8a368007 0x2e01a800780aa))) (q (q (w 0x1fb421b87dd0f99 0x14c0058b0b0142 0x2e001803500aa 0x18d452b80ef15a5) (w 0xdcc00f400d8246 0x2007c0030002 0x27e4001400d801a 0x18cc00340118002)) (q (w 0x16c01a81b70a9e 0x27e400740078022 0x1914005400f8002 0x2b3404a805b036e) (w 0x1c006800300aa 0x462b800f0012 0xa 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h48 h58 h64 h90 h100 h105 h106 h112 h114 h123 h125 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2117 106)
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
  have good : Claims4 f s2223197 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3861,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1000,(R Z1687 u105 105),Z2727⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3949,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1184,(R u70 Z1951 70),Z2855⟩,⟨⟨Z578,Z4026,Z578,Z578⟩,Z1394,Z2243,Z3327⟩,⟨⟨Z768,Z4127,Z768,Z768⟩,Z1535,(R u48 Z2457 48),Z3619⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3884,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1041,Z1786,Z2758⟩,⟨⟨(R u65 Z411 65),Z3969,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 (R u90 Z1252 90) 121),(R u71 Z1999 71),(R Z2906 u128 128)⟩,⟨⟨(R Z627 u69 69),Z4045,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u90 Z1416 90),(R (R Z2323 u105 105) u125 125),Z3386⟩,⟨⟨Z846,(R Z4151 u114 114),Z846,Z846⟩,Z1562,(R (R Z2615 u49 49) u59 59),Z3719⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3911,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1095 70),Z1879,Z2806⟩,⟨⟨Z487,Z3987,Z487,Z487⟩,(R (R u90 Z1319 90) u122 122),(R u106 Z2154 106),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u70 Z673 70),(R Z4078 u100 100),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,Z2365,Z3467⟩,⟨⟨Z913,Z4167,Z913,Z913⟩,Z1582,(R Z2646 u123 123),Z3762⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3931,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1144 71),(R u6 Z1918 6),Z2833⟩,⟨⟨Z525,Z4007,Z525,Z525⟩,Z1360,Z2201,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4098,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1509,Z2419,Z3577⟩,⟨Z957,Z1634,Z2662,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1004,(R Z1718 u42 42),Z2739⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3953,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1194,(R u7 Z1967 7),Z2859⟩,⟨⟨Z590,Z4030,Z590,Z590⟩,(R u90 Z1403 90),(R u106 Z2265 106),Z3337⟩,⟨⟨(R u1 Z798 1),Z4131,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1539,(R u121 Z2525 121),Z3641⟩⟩,⟨⟨⟨Z88,Z3897,Z88,Z88⟩,(R Z1053 u69 69),(R Z1796 u100 100),Z2781⟩,⟨⟨(R (R Z447 u26 26) u42 42),Z3973,(R (R Z447 u26 26) u42 42),(R (R Z447 u26 26) u42 42)⟩,(R u121 Z1260 121),(R u71 Z2004 71),(R Z2910 u128 128)⟩,⟨⟨(R Z632 u69 69),Z4064,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1421,(R (R Z2328 u105 105) u125 125),Z3408⟩,⟨⟨(R u90 Z873 90),Z4155,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1566,(R (R Z2620 u49 49) u59 59),Z3733⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3915 u100 100),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1102 70),Z1886,Z2810⟩,⟨⟨Z500,(R Z3991 u100 100),Z500,Z500⟩,Z1328,(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u58 Z3176 58)⟩,⟨⟨(R u70 Z679 70),Z4084,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1476 u125 125),Z2382,Z3508⟩,⟨Z929,Z1586,Z2650,Z3776⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3935,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1152 71),(R u6 Z1924 6),Z2837⟩,⟨⟨Z537,Z4011,Z537,Z537⟩,(R Z1372 u123 123),(R (R Z2219 u105 105) u123 123),Z3257⟩,⟨⟨(R u71 Z727 71),(R Z4103 u100 100),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u90 Z1514 90),Z2424,Z3591⟩,⟨Z976,(R Z1638 u128 128),Z2666,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,Z1748,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3959,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1204,(R u7 Z1974 7),(R Z2881 u64 64)⟩,⟨⟨Z610,Z4035,Z610,Z610⟩,Z1408,Z2280,Z3372⟩,⟨⟨(R u65 Z828 65),Z4136,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1544,(R u121 Z2532 121),Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3901,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1069 6),Z1823,Z2788⟩,⟨⟨(R u106 Z460 106),Z3977,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u90 Z1298 90),(R u48 Z2019 48),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u6 Z648 6),(R Z4070 u114 114),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1442,(R u48 Z2333 48),Z3425⟩,⟨⟨Z898,Z4159,Z898,Z898⟩,Z1571,Z2626,Z3739⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3921,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1113 7),Z1895,Z2814⟩,⟨⟨Z507,Z3997,Z507,Z507⟩,(R (R Z1345 u25 25) u59 59),Z2170,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z691 7),Z4088,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1480 u125 125),(R u48 Z2386 48),Z3515⟩,⟨Z937,Z1604,Z2654,Z3786⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3939,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1163,(R u70 Z1938 70),Z2841⟩,⟨⟨Z552,Z4015,Z552,Z552⟩,Z1380,(R u48 Z2228 48),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z735,(R Z4108 u100 100),Z735,Z735⟩,(R u90 Z1519 90),(R Z2430 u112 112),Z3596⟩,⟨Z981,(R u1 Z1647 1),Z2682,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3880,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1034,Z1760,Z2754⟩,⟨⟨(R u65 Z399 65),(R Z3965 u114 114),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1213,(R u71 Z1991 71),(R Z2885 u64 64)⟩,⟨⟨Z618,(R Z4041 u114 114),Z618,Z618⟩,(R u90 Z1412 90),(R (R Z2302 u41 41) u61 61),Z3380⟩,⟨⟨(R u65 Z835 65),(R Z4147 u114 114),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1549,(R u58 Z2561 58),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3905,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1086 70),Z1860,(R Z2801 u114 114)⟩,⟨⟨Z477,Z3981,Z477,Z477⟩,(R u90 Z1307 90),(R u48 Z2028 48),(R (R Z3077 u59 59) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4074,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1455,(R u106 Z2360 106),Z3437⟩,⟨⟨Z905,Z4163,Z905,Z905⟩,Z1576,(R Z2641 u123 123),Z3758⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3927,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1129 7),Z1905,Z2821⟩,⟨⟨Z519,Z4003,Z519,Z519⟩,Z1349,(R (R Z2193 u41 41) u59 59),Z3211⟩,⟨⟨(R u7 Z706 7),Z4093,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1485,Z2394,Z3550⟩,⟨Z947,(R Z1613 u64 64),Z2658,Z3792⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3943,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1174,(R u70 Z1946 70),Z2846⟩,⟨⟨Z563,(R Z4020 u100 100),Z563,Z563⟩,Z1384,Z2233,Z3319⟩,⟨⟨(R u48 Z752 48),(R Z4112 u100 100),(R u48 Z752 48),(R u48 Z752 48)⟩,(R u90 Z1525 90),(R u48 Z2436 48),Z3615⟩,⟨Z990,(R u65 Z1676 65),(R (R Z2699 u100 100) u114 114),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,Z1693,Z2729⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3950,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1187,Z1952,Z2856⟩,⟨⟨Z579,Z4027,Z579,Z579⟩,Z1395,(R u106 Z2252 106),Z3328⟩,⟨⟨(R Z787 u112 112),Z4128,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1536,(R (R u48 Z2458 48) u64 64),Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3885,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1045,Z1789,Z2764⟩,⟨⟨(R Z417 u105 105),Z3970,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u121 Z1255 121),(R u71 Z2000 71),(R Z2907 u128 128)⟩,⟨⟨(R Z628 u69 69),Z4046,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u90 Z1417 90),(R (R Z2325 u105 105) u125 125),Z3388⟩,⟨⟨Z849,(R Z4152 u114 114),Z849,Z849⟩,Z1563,(R (R Z2616 u49 49) u59 59),Z3721⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3912,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1097 70),Z1881,Z2807⟩,⟨⟨Z490,Z3988,Z490,Z490⟩,(R (R u90 Z1320 90) u122 122),(R u106 Z2156 106),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u70 Z674 70),Z4080,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1466,(R u106 Z2372 106),Z3472⟩,⟨Z916,Z1583,Z2647,Z3763⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3932,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1146 71),(R u6 Z1920 6),Z2834⟩,⟨⟨Z526,Z4008,Z526,Z526⟩,Z1365,Z2203,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4099,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1511,Z2420,Z3578⟩,⟨Z973,(R Z1635 u128 128),Z2663,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1009,(R u106 Z1724 106),Z2745⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3954,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1198,(R u7 Z1968 7),Z2863⟩,⟨⟨Z596,Z4031,Z596,Z596⟩,(R u90 Z1404 90),(R (R Z2274 u100 100) u112 112),Z3339⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4133 u114 114),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1540,(R u121 Z2528 121),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3898,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1056 u69 69),(R Z1797 u100 100),Z2782⟩,⟨⟨(R u90 Z450 90),Z3974,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u121 Z1261 121),Z2005,(R Z2911 u128 128)⟩,⟨⟨(R u6 Z635 6),(R Z4065 u100 100),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1426,Z2329,Z3415⟩,⟨⟨(R u90 Z876 90),Z4156,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1567,Z2621,Z3735⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3916 u100 100),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),Z1889,Z2811⟩,⟨⟨Z501,(R Z3992 u100 100),Z501,Z501⟩,Z1330,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3178⟩,⟨⟨Z682,Z4085,Z682,Z682⟩,(R Z1477 u125 125),(R u48 Z2383 48),Z3510⟩,⟨Z931,Z1587,Z2651,Z3778⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3936,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1153 71),(R u6 Z1925 6),Z2838⟩,⟨⟨Z548,Z4012,Z548,Z548⟩,(R Z1373 u123 123),(R (R Z2220 u105 105) u123 123),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z729 71),(R Z4104 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,Z2425,Z3593⟩,⟨Z977,(R Z1639 u128 128),Z2667,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1022,Z1751,(R Z2751 u125 125)⟩,⟨⟨(R u1 Z379 1),Z3960,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1207,(R u7 Z1976 7),Z2882⟩,⟨⟨Z612,(R Z4036 u100 100),Z612,Z612⟩,Z1409,Z2285,Z3373⟩,⟨⟨(R u65 Z830 65),Z4137,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1545,(R Z2537 u114 114),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3902,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1073 6),Z1824,Z2793⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3978,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,(R u90 Z1300 90),(R u48 Z2022 48),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨(R u6 Z650 6),Z4071,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1450 u25 25) u61 61),(R u48 Z2343 48),Z3432⟩,⟨⟨Z900,Z4160,Z900,Z900⟩,Z1572,Z2627,Z3742⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3922,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1116 7),(R Z1900 u69 69),Z2815⟩,⟨⟨Z510,Z3998,Z510,Z510⟩,(R (R Z1346 u25 25) u59 59),Z2188,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z694 7),Z4089,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1481,(R u48 Z2388 48),Z3519⟩,⟨Z939,(R Z1609 u64 64),Z2655,Z3787⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3940,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1168,(R u70 Z1940 70),Z2843⟩,⟨⟨Z553,Z4017,Z553,Z553⟩,Z1381,(R u48 Z2229 48),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z739,(R Z4109 u100 100),Z739,Z739⟩,(R u90 Z1520 90),(R Z2431 u112 112),Z3602⟩,⟨Z982,(R u1 Z1653 1),Z2691,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3881,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1035,Z1772,Z2755⟩,⟨⟨(R u65 Z402 65),(R Z3966 u114 114),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 (R u90 Z1246 90) 121),(R u71 Z1993 71),Z2886⟩,⟨⟨Z619,Z4042,Z619,Z619⟩,(R u90 Z1413 90),Z2304,Z3382⟩,⟨⟨(R u65 Z837 65),(R Z4148 u114 114),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1550,(R Z2564 u49 49),Z3675⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,(R u70 Z1089 70),Z1866,(R Z2802 u114 114)⟩,⟨⟨Z478,Z3982,Z478,Z478⟩,(R u90 Z1312 90),Z2040,Z3098⟩,⟨⟨(R u70 Z667 70),Z4075,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,(R u106 Z2361 106),Z3439⟩,⟨⟨Z907,Z4164,Z907,Z907⟩,Z1578,(R Z2642 u123 123),Z3759⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3928,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1130 7),(R u6 Z1912 6),Z2823⟩,⟨⟨Z521,Z4004,Z521,Z521⟩,Z1350,(R (R Z2194 u41 41) u59 59),Z3231⟩,⟨⟨Z709,(R Z4095 u114 114),Z709,Z709⟩,Z1496,Z2395,Z3572⟩,⟨Z949,Z1614,Z2659,Z3801⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3944,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1176,(R u70 Z1947 70),Z2847⟩,⟨⟨Z574,Z4022,Z574,Z574⟩,Z1385,(R u48 Z2240 48),Z3320⟩,⟨⟨(R u48 Z755 48),Z4123,(R u48 Z755 48),(R u48 Z755 48)⟩,(R u90 Z1526 90),(R u48 Z2439 48),Z3616⟩,⟨Z992,(R u65 Z1679 65),Z2700,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1002,Z1696,Z2732⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3951,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1189,Z1958,Z2857⟩,⟨⟨Z580,Z4028,Z580,Z580⟩,(R Z1399 u26 26),(R u106 Z2253 106),Z3333⟩,⟨⟨(R Z789 u112 112),Z4129,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1537,(R (R u48 Z2460 48) u64 64),Z3632⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3886,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1048,(R Z1794 u100 100),Z2765⟩,⟨⟨Z421,Z3971,Z421,Z421⟩,(R u121 Z1257 121),(R u71 Z2002 71),Z2908⟩,⟨⟨(R Z630 u69 69),Z4047,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1419,(R Z2326 u125 125),Z3390⟩,⟨⟨Z858,Z4153,Z858,Z858⟩,Z1564,(R (R Z2618 u49 49) u59 59),Z3722⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3913,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1099 70),Z1883,Z2808⟩,⟨⟨Z493,Z3989,Z493,Z493⟩,(R (R u90 Z1321 90) u122 122),(R u106 Z2158 106),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u70 Z676 70),Z4081,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,(R u106 Z2374 106),Z3483⟩,⟨Z926,Z1584,Z2648,Z3764⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3933,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1148 71),(R u6 Z1921 6),Z2835⟩,⟨⟨Z527,Z4009,Z527,Z527⟩,(R Z1370 u123 123),Z2214,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4100,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u90 Z1512 90),Z2421,Z3579⟩,⟨Z974,(R Z1636 u128 128),Z2664,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1011,(R (R Z1742 u100 100) u114 114),(R Z2747 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3955 u100 100),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1200,(R u7 Z1971 7),Z2875⟩,⟨⟨Z599,Z4033,Z599,Z599⟩,(R u90 Z1405 90),Z2276,Z3341⟩,⟨⟨(R u65 Z821 65),Z4134,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1541,(R u121 Z2529 121),Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3899,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1057,Z1800,Z2783⟩,⟨⟨(R u106 Z451 106),Z3975,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u90 Z1296 90),Z2011,(R u121 Z2943 121)⟩,⟨⟨(R u6 Z641 6),Z4067,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1428,(R u48 Z2331 48),Z3417⟩,⟨⟨(R u90 Z882 90),Z4157,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1569,Z2623,Z3737⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3919,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1105,Z1890,Z2812⟩,⟨⟨Z503,Z3995,Z503,Z503⟩,Z1339,(R (R u106 (R Z2167 u105 105) 106) u122 122),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z686,Z4086,Z686,Z686⟩,(R Z1478 u125 125),(R u48 Z2384 48),Z3512⟩,⟨Z933,Z1593,Z2652,Z3782⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3937,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1155 71),Z1926,Z2839⟩,⟨⟨Z550,Z4013,Z550,Z550⟩,(R Z1374 u123 123),(R (R Z2222 u105 105) u123 123),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z730 71),(R (R Z4106 u100 100) u114 114),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,Z2427,Z3594⟩,⟨Z978,Z1640,Z2678,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3878,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1027 u5 5),Z1752,(R Z2752 u125 125)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3961,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1210,(R u7 Z1977 7),(R Z2883 u64 64)⟩,⟨⟨Z613,Z4038,Z613,Z613⟩,Z1410,(R (R Z2297 u41 41) u61 61),Z3375⟩,⟨⟨(R u65 Z832 65),Z4138,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1546,(R u58 Z2559 58),Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3903,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1076 6),Z1825,Z2794⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3979,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,(R u90 Z1301 90),Z2023,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u6 Z653 6),Z4072,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1451 u25 25) u61 61),(R u48 Z2345 48),Z3434⟩,⟨⟨Z902,Z4161,Z902,Z902⟩,Z1573,Z2630,Z3749⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3925 u114 114),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1118 7),(R Z1901 u69 69),Z2817⟩,⟨⟨Z512,(R Z4001 u114 114),Z512,Z512⟩,(R Z1347 u59 59),(R (R Z2191 u41 41) u59 59),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z697 7),(R Z4090 u100 100),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1483,(R u48 Z2390 48),Z3545⟩,⟨Z942,(R Z1610 u64 64),Z2656,Z3789⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3941,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1170,(R u70 Z1941 70),Z2844⟩,⟨⟨Z556,Z4018,Z556,Z556⟩,Z1382,(R u48 Z2230 48),Z3317⟩,⟨⟨(R u48 Z746 48),(R Z4110 u100 100),(R u48 Z746 48),(R u48 Z746 48)⟩,Z1522,(R Z2432 u112 112),Z3613⟩,⟨Z984,(R u65 Z1670 65),(R (R Z2694 u100 100) u114 114),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3882,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1037,Z1783,Z2756⟩,⟨⟨(R u65 Z405 65),Z3967,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 (R u90 Z1249 90) 121),(R u71 Z1994 71),Z2892⟩,⟨⟨Z622,Z4043,Z622,Z622⟩,(R u90 Z1414 90),Z2306,Z3384⟩,⟨⟨Z840,(R Z4149 u114 114),Z840,Z840⟩,Z1552,Z2594,Z3716⟩⟩,⟨⟨⟨Z161,Z3909,Z161,Z161⟩,(R u70 Z1091 70),Z1869,(R Z2804 u114 114)⟩,⟨⟨Z481,Z3985,Z481,Z481⟩,(R (R u90 Z1317 90) u122 122),(R (R Z2059 u100 100) u112 112),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u70 Z668 70),Z4076,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,(R u106 Z2362 106),Z3443⟩,⟨⟨Z909,Z4165,Z909,Z909⟩,Z1579,(R Z2644 u123 123),Z3760⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3929,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1139 71),(R u6 Z1914 6),Z2824⟩,⟨⟨Z522,Z4005,Z522,Z522⟩,Z1351,(R Z2195 u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4096,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1506 u26 26),Z2399,Z3574⟩,⟨Z950,Z1615,Z2660,Z3803⟩⟩,⟨⟨⟨Z315,Z3945,Z315,Z315⟩,Z1178,(R u70 Z1949 70),Z2849⟩,⟨⟨Z575,Z4023,Z575,Z575⟩,Z1392,(R u48 Z2241 48),Z3321⟩,⟨⟨(R u48 Z758 48),(R Z4125 u114 114),(R u48 Z758 48),(R u48 Z758 48)⟩,Z1531,(R u48 Z2446 48),Z3617⟩,⟨Z993,(R u65 Z1682 65),(R (R Z2721 u49 49) u61 61),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1003,Z1705,Z2733⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3952,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1193,(R u7 Z1965 7),Z2858⟩,⟨⟨Z584,Z4029,Z584,Z584⟩,(R u90 Z1402 90),Z2259,Z3335⟩,⟨⟨(R Z791 u112 112),Z4130,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1538,(R (R u48 Z2461 48) u64 64),Z3635⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3896,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1051 u69 69),(R Z1795 u100 100),Z2766⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3972,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,(R u121 Z1258 121),(R u71 Z2003 71),(R Z2909 u128 128)⟩,⟨⟨(R Z631 u69 69),Z4063,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1420,(R (R Z2327 u105 105) u125 125),Z3405⟩,⟨⟨Z872,Z4154,Z872,Z872⟩,Z1565,(R Z2619 u59 59),Z3724⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3914,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1100 70),Z1884,Z2809⟩,⟨⟨Z495,Z3990,Z495,Z495⟩,Z1322,(R u106 Z2161 106),Z3158⟩,⟨⟨(R u70 Z677 70),(R Z4083 u114 114),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1471,(R Z2379 u112 112),Z3486⟩,⟨Z928,Z1585,Z2649,Z3775⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3934,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1150 71),(R u6 Z1923 6),Z2836⟩,⟨⟨Z533,Z4010,Z533,Z533⟩,(R Z1371 u123 123),(R (R Z2217 u105 105) u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z726 71),Z4101,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u90 Z1513 90),Z2422,Z3581⟩,⟨Z975,(R Z1637 u128 128),Z2665,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1013,Z1746,(R Z2748 u125 125)⟩,⟨⟨Z368,(R Z3956 u100 100),Z368,Z368⟩,Z1202,(R u7 Z1973 7),(R Z2880 u64 64)⟩,⟨⟨(R Z602 u5 5),Z4034,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1406,Z2278,Z3353⟩,⟨⟨(R u65 Z824 65),Z4135,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1543,(R u121 Z2531 121),Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3900,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1063 6),Z1820,Z2787⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z3976,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,(R u90 Z1297 90),(R u48 Z2016 48),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4068,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1430,(R u48 Z2332 48),Z3422⟩,⟨⟨(R Z894 u114 114),Z4158,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1570,Z2624,Z3738⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3920,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1110,Z1892,Z2813⟩,⟨⟨Z504,Z3996,Z504,Z504⟩,(R (R Z1344 u25 25) u59 59),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3204⟩,⟨⟨(R u7 Z688 7),Z4087,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1479 u125 125),(R u48 Z2385 48),Z3514⟩,⟨Z935,Z1595,Z2653,Z3784⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3938,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1156 71),(R u70 Z1935 70),Z2840⟩,⟨⟨Z551,Z4014,Z551,Z551⟩,Z1375,Z2223,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z732 71),(R Z4107 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u90 Z1518 90),(R Z2429 u112 112),Z3595⟩,⟨Z980,(R u1 Z1644 1),Z2680,Z3828⟩⟩⟩,⟨⟨⟨⟨Z35,Z3879,Z35,Z35⟩,Z1032,Z1754,Z2753⟩,⟨⟨(R u65 Z396 65),Z3962,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1212,(R u7 Z1978 7),(R Z2884 u64 64)⟩,⟨⟨Z616,Z4039,Z616,Z616⟩,Z1411,(R (R Z2299 u41 41) u61 61),Z3376⟩,⟨⟨(R u65 Z834 65),Z4139,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1547,Z2560,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3904,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1077 6),Z1852,(R Z2800 u114 114)⟩,⟨⟨Z474,Z3980,Z474,Z474⟩,(R u90 Z1303 90),(R u48 Z2025 48),Z3052⟩,⟨⟨(R u70 Z661 70),Z4073,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1454 u25 25) u61 61),(R Z2354 u42 42),Z3436⟩,⟨⟨Z903,Z4162,Z903,Z903⟩,Z1575,Z2639,Z3756⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3926 u114 114),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1127 7),(R Z1902 u69 69),Z2820⟩,⟨⟨Z516,(R Z4002 u114 114),Z516,Z516⟩,(R (R Z1348 u25 25) u59 59),(R Z2192 u41 41),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z703 7),Z4092,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1484,(R u48 Z2392 48),Z3546⟩,⟨Z945,(R Z1612 u64 64),Z2657,Z3791⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3942,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1172,(R u70 Z1944 70),Z2845⟩,⟨⟨Z557,Z4019,Z557,Z557⟩,Z1383,Z2232,Z3318⟩,⟨⟨(R u48 Z749 48),(R Z4111 u100 100),(R u48 Z749 48),(R u48 Z749 48)⟩,Z1523,(R Z2433 u112 112),Z3614⟩,⟨Z986,(R u65 Z1673 65),(R (R Z2696 u100 100) u114 114),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3883,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1039,Z1784,Z2757⟩,⟨⟨(R u65 Z408 65),Z3968,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 (R u90 Z1251 90) 121),(R u71 Z1997 71),Z2897⟩,⟨⟨Z625,Z4044,Z625,Z625⟩,(R u90 Z1415 90),Z2317,Z3385⟩,⟨⟨Z845,(R Z4150 u114 114),Z845,Z845⟩,Z1561,Z2613,Z3718⟩⟩,⟨⟨⟨Z162,Z3910,Z162,Z162⟩,(R u70 Z1093 70),(R Z1875 u5 5),(R Z2805 u114 114)⟩,⟨⟨Z484,Z3986,Z484,Z484⟩,(R (R u90 Z1318 90) u122 122),(R (R Z2063 u100 100) u112 112),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u70 Z670 70),Z4077,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1460,Z2363,Z3463⟩,⟨⟨Z911,Z4166,Z911,Z911⟩,Z1581,(R Z2645 u123 123),Z3761⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3930,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1142 71),(R u6 Z1915 6),Z2832⟩,⟨⟨Z524,Z4006,Z524,Z524⟩,Z1354,(R (R Z2196 u41 41) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4097,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u90 Z1508 90),Z2401,Z3575⟩,⟨Z951,Z1618,Z2661,Z3805⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3946,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1181,(R u70 Z1950 70),Z2850⟩,⟨⟨Z577,(R Z4025 u114 114),Z577,Z577⟩,Z1393,(R u48 Z2242 48),Z3323⟩,⟨⟨Z760,Z4126,Z760,Z760⟩,Z1534,(R (R u48 Z2456 48) u64 64),Z3618⟩,⟨Z998,(R u65 Z1685 65),(R (R Z2722 u49 49) u61 61),Z3860⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
