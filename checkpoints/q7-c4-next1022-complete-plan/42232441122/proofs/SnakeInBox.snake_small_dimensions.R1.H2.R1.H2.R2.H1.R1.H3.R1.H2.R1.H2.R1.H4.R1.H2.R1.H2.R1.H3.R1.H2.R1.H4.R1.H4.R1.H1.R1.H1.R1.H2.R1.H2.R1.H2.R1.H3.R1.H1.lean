import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 17046741118) (lf 286739) (lf 286739)) (lf 1417261) (lf 58829040083011) (lf 1925227)) (node (node (lf 1319057) (lf 119856968712216) (lf 1319057) (lf 1319057)) (lf 31339772813337) (lf 132506252353741) (lf 62129856716849)) (node (node (lf 7969822190145161576596) (lf 136352327729216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115557187757) (lf 123709622493385) (lf 141304358969537)) (node (lf 3557072931) (lf 46734412128323) (lf 140202833862871) (lf 3350935))) (node (node (node (lf 172037) (lf 14362402902) (lf 172037) (lf 172037)) (lf 15906349229) (lf 6241755205) (lf 7315742797)) (node (node (lf 46731190542357) (lf 139649252048936) (lf 46731190542357) (lf 46731190542357)) (lf 66524279021593) (lf 14832803989) (lf 9445818464107209818288)) (node (node (lf 2214830101) (lf 126458065109076) (lf 2214830101) (lf 2214830101)) (lf 69823350956087) (lf 122610245001371) (lf 3219847)) (node (lf 56627600613411) (lf 47833655337027) (lf 436900847076180000) (lf 3277149))) (node (node (node (lf 1122313) (lf 12080021521) (lf 1122313) (lf 1122313)) (lf 132503030833321) (lf 7449747535) (lf 1957999)) (node (node (lf 47830433718291) (lf 105565330604086) (lf 47830433718291) (lf 47830433718291)) (lf 136902151184537) (lf 118761685827734) (lf 1153058409375531192)) (node (node (lf 4228128799) (lf 128657491050586) (lf 4228128799) (lf 4228128799)) (lf 35738356260897) (lf 68725718556749) (lf 3244303)) (node (lf 1035927981128999046) (lf 127007486173379) (lf 884804) (lf 3187075))) (node (node (node (lf 1417349) (lf 15033171985) (lf 1417349) (lf 1417349)) (lf 34638307581975) (lf 1712209) (lf 140203907735787)) (node (node (lf 18143619768341) (lf 119859250413626) (lf 18143619768341) (lf 18143619768341)) (lf 35738222026805) (lf 53332287332377) (lf 8523735135)) (node (node (lf 123708011454621) (lf 15704490090) (lf 123708011454621) (lf 123708011454621)) (lf 141300197630113) (lf 69825498701915) (lf 3195173)) (node (lf 128104984289417) (lf 396360752573218824) (lf 130857387475110) (lf 13422862408)))) (node (node (node (node (lf 1204357) (lf 10201653272) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 120410282221763) (lf 130307900137643)) (node (node (lf 1543675923) (lf 10201563160) (lf 1543675923) (lf 1543675923)) (lf 66524816023607) (lf 8855446076609772716176) (lf 62129655382064)) (node (node (lf 1269787) (lf 117661166649416) (lf 1269787) (lf 1269787)) (lf 106115557138605) (lf 136904298930377) (lf 141303956250849)) (node (lf 3557138469) (lf 5167980613) (lf 140202699612367) (lf 3342661))) (node (node (node (lf 1220741) (lf 15436144742) (lf 1220741) (lf 1220741)) (lf 7449485359) (lf 13758980293) (lf 7584194605)) (node (node (lf 83418980732527781374738436) (lf 109963242962996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106115288719529) (lf 52232641372183) (lf 2039989)) (node (node (lf 6241624093) (lf 14228095060) (lf 6241624093) (lf 6241624093)) (lf 96114251527134608856825886) (lf 122060489179290) (lf 3178761)) (node (lf 56628003266595) (lf 47834057990211) (lf 123710025212121) (lf 3277151))) (node (node (node (lf 79791760605864921497911300) (lf 12482723857) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1080961228892078224) (lf 4058707078566841499718) (lf 62129856897103)) (node (node (lf 47832446984211) (lf 119858981978166) (lf 47832446984211) (lf 47832446984211)) (lf 9150449853405433495704) (lf 53332287348821) (lf 1024059)) (node (node (lf 6375858207) (lf 139652607492186) (lf 6375858207) (lf 6375858207)) (lf 292768064398032928) (lf 123709890978005) (lf 3178773)) (node (lf 26940786663433) (lf 8486430125394151096454) (lf 1892455) (lf 1106053))) (node (node (node (lf 918828892453732484) (lf 15704342545) (lf 918828892453732484) (lf 918828892453732484)) (lf 279253966913847318) (lf 62127843418185) (lf 140203907735759)) (node (node (lf 3246879172297385738248) (lf 131953878499386) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 68723570860085) (lf 53332287234073) (lf 69826371108926)) (node (node (lf 1008911880453062800) (lf 139654083887216) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 9445602264933595480224) (lf 69825498701903) (lf 3211559)) (node (lf 8560118005452542083208) (lf 128107668906183) (lf 136904835915977) (lf 14362386518)))) (node (node (node (node (lf 1335431) (lf 12214919222) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 129207314800843) (lf 1071986469458493610)) (node (node (lf 10403111059) (lf 102265856147496) (lf 10403111059) (lf 10403111059)) (lf 35737953542169) (lf 50583441154068) (lf 141303419363505)) (node (node (lf 102814874558611) (lf 128656283091016) (lf 102814874558611) (lf 102814874558611)) (lf 864795044787617948) (lf 9150593986187843240136) (lf 1157564758855909600)) (node (lf 99517413499043) (lf 112713432342723) (lf 1144037465621446862) (lf 3342663))) (node (node (node (lf 73735) (lf 16644104312) (lf 73735) (lf 73735)) (lf 1450033) (lf 14832771277) (lf 8389500973)) (node (node (lf 99516339626131) (lf 123157382692916) (lf 99516339626131) (lf 99516339626131)) (lf 136901614297257) (lf 423386749323493398) (lf 17249018089)) (node (node (lf 14832345243) (lf 126458199326806) (lf 14832345243) (lf 14832345243)) (lf 140200686117047) (lf 68725987057755) (lf 3178765)) (node (lf 88859811084653856798556166) (lf 98531217785703672605851654) (lf 123709622460577) (lf 3309933))) (node (node (node (lf 7379454313395251101828) (lf 13422362641) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 33538661720085) (lf 16040730831) (lf 61030076833871)) (node (node (lf 118207768879251) (lf 131953610063926) (lf 118207768879251) (lf 118207768879251)) (lf 105016045559963) (lf 53332287348809) (lf 876635)) (node (node (lf 53330676293663) (lf 136354475212896) (lf 53330676293663) (lf 53330676293663)) (lf 141300197744825) (lf 121510733455517) (lf 3211543)) (node (lf 252227970163572744) (lf 1646665) (lf 6912786470) (lf 10201636888))) (node (node (node (lf 1695879) (lf 1015825) (lf 1695879) (lf 1695879)) (lf 104465954168998) (lf 101553901283135817486237712) (lf 140203773452495)) (node (node (lf 119307280507029) (lf 109964048269376) (lf 119307280507029) (lf 119307280507029)) (lf 68723839311917) (lf 119311441764553) (lf 140203773386943)) (node (lf 23092294615075) (lf 4765294659) (lf 69825364418639) (lf 3195179)) (node (lf 10994736881380318609451) (lf 128107668971721) (lf 136905372803241) (lf 15436128358)))) (node (node (node (node (lf 1597603) (lf 13422878792) (lf 1597603) (lf 1597603)) (lf 12685025453) (lf 1679437) (lf 7584194667)) (node (node (lf 46730922074131) (lf 119858042454056) (lf 46730922074131) (lf 46730922074131)) (lf 66524279119897) (lf 121510599237781) (lf 141303419314353)) (node (node (lf 102265051635858) (lf 139651399532616) (lf 102265051635858) (lf 102265051635858)) (lf 35738356244535) (lf 1794139) (lf 1157561459784024256)) (node (lf 810742502000967812) (lf 954873085387358340) (lf 53332689952801) (lf 3178833))) (node (node (node (lf 1122439) (lf 17046757502) (lf 1122439) (lf 1122439)) (lf 62126769446953) (lf 8707854109071898132676) (lf 131957302051020)) (node (node (lf 6641530511650192507012) (lf 136351522422836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136902151184565) (lf 122609976533143) (lf 16712016057)) (node (node (lf 14832345237) (lf 14362312790) (lf 14832345237) (lf 14832345237)) (lf 139650863194294) (lf 68725987057749) (lf 3293453)) (node (lf 127005875314855) (lf 118211393167559) (lf 9445746397716005126304) (lf 3285391))) (node (node (node (lf 1286289) (lf 14362001425) (lf 1286289) (lf 1286289)) (lf 270246767524872212) (lf 14966972615) (lf 110621361578709332567834670)) (node (node (lf 963853893275631750) (lf 105565599039546) (lf 963853893275631750) (lf 963853893275631750)) (lf 104466222637210) (lf 48934106505241) (lf 8389500989)) (node (node (lf 53330676293657) (lf 15436054630) (lf 53330676293657) (lf 53330676293657)) (lf 141300197728441) (lf 995415378645057692) (lf 3178785)) (node (lf 128104984289445) (lf 44535120437257) (lf 130857454854310) (lf 12214902838))) (node (node (node (lf 270353) (lf 92369177608216) (lf 270353) (lf 270353)) (lf 104465886920854) (lf 132505178595529) (lf 1144046262788341966)) (node (node (lf 88520954912905) (lf 123158187999296) (lf 88520954912905) (lf 88520954912905)) (lf 95507501207548606221221916) (lf 123709622509721) (lf 1153061708313116862)) (node (lf 93469629776035) (lf 13624729795) (lf 123710025195735) (lf 3326257)) (node (lf 129205167022243) (lf 8560262138234951729288) (lf 1117024664621465768) (lf 16644087928))))) (node (node (node (node (node (lf 548883) (lf 1187847) (lf 548883) (lf 548883)) (lf 3288703019) (lf 12175328519692063703115) (lf 7449976939)) (node (node (lf 1450129) (lf 128653061865496) (lf 1450129) (lf 1450129)) (lf 66524279136309) (lf 132506252353737) (lf 62129789829200)) (node (node (lf 7969822186296669536392) (lf 12885917760) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115557187741) (lf 123709622493337) (lf 141304358904033)) (node (lf 29140078370853) (lf 5167947843) (lf 140202833862863) (lf 3178821))) (node (node (node (lf 303109) (lf 14630469639) (lf 303109) (lf 303109)) (lf 8707709976289488486564) (lf 7315497029) (lf 7315742765)) (node (node (lf 46732801155093) (lf 100067638165556) (lf 46732801155093) (lf 46732801155093)) (lf 106115288719541) (lf 14295802005) (lf 9445818464106941382832)) (node (node (lf 6241394717) (lf 128657088397396) (lf 6241394717) (lf 6241394717)) (lf 69823350956079) (lf 122060556427466) (lf 3227907)) (node (lf 30239724216359) (lf 47834058006599) (lf 436900847076114464) (lf 3342685))) (node (node (node (lf 40134926082057) (lf 12080783412) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607917) (lf 6375989319) (lf 62129856929895)) (node (node (lf 30238650343447) (lf 109963377180726) (lf 30238650343447) (lf 30238650343447)) (lf 136901614182553) (lf 999917878962077846) (lf 1040509)) (node (node (lf 6375612447) (lf 131956025983066) (lf 6375612447) (lf 6375612447)) (lf 35738356162593) (lf 68725718556701) (lf 3260687)) (node (lf 1035927981061849222) (lf 127008023044291) (lf 884772) (lf 3219847))) (node (node (node (lf 1417373) (lf 15033573472) (lf 1417373) (lf 1417373)) (lf 34088619008038) (lf 53331750412361) (lf 132507192090831)) (node (node (lf 18143619768329) (lf 123157785346106) (lf 18143619768329) (lf 18143619768329)) (lf 35738222026797) (lf 66526426865737) (lf 8523735103)) (node (node (lf 123708011454617) (lf 139653681234026) (lf 123708011454617) (lf 123708011454617)) (lf 7121298999747529801888) (lf 53332690001999) (lf 3227941)) (node (lf 6789194545579406164104) (lf 119310502125765) (lf 136905372803303) (lf 14227767301)))) (node (node (node (node (lf 1335429) (lf 11275395112) (lf 1335429) (lf 1335429)) (lf 4094009381) (lf 129207314784459) (lf 131407411765419)) (node (node (lf 14295127719955) (lf 139648178307096) (lf 14295127719955) (lf 14295127719955)) (lf 66524279136297) (lf 1744981) (lf 132507192107241)) (node (node (lf 32437539397651) (lf 119860189937736) (lf 32437539397651) (lf 32437539397651)) (lf 106115557138589) (lf 123709622395033) (lf 141303956250817)) (node (lf 88253503491431971867082756) (lf 5704851525) (lf 140202699579599) (lf 3162439))) (node (node (node (lf 1351813) (lf 15704342535) (lf 1351813) (lf 1351813)) (lf 4228243495) (lf 14832738507) (lf 68727060930637)) (node (node (lf 86321931657363) (lf 116560312827956) (lf 86321931657363) (lf 86321931657363)) (lf 106115288719513) (lf 51682952798278) (lf 1745077)) (node (node (lf 10805813403) (lf 139652204838996) (lf 10805813403) (lf 10805813403)) (lf 96114251522628260181950494) (lf 1810525) (lf 3211529)) (node (lf 56628540137507) (lf 56630687883331) (lf 141302345490653) (lf 3318163))) (node (node (node (lf 110512261243017) (lf 12483436602) (lf 110512261243017) (lf 110512261243017)) (lf 1080969475564830864) (lf 14027448523) (lf 62129856897071)) (node (node (lf 47832447049751) (lf 123157516910646) (lf 47832447049751) (lf 47832447049751)) (lf 1531963) (lf 48934106603593) (lf 1040491)) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (lf 292766964886405152) (lf 123709890977997) (lf 3195157)) (node (lf 252227970163589156) (lf 8486466154191170060422) (lf 61029808136231) (lf 1187845))) (node (node (node (lf 647215) (lf 15704662122) (lf 647215) (lf 647215)) (lf 34088551759894) (lf 62128917192781) (lf 140203773485287)) (node (node (lf 3246879176145877778440) (lf 136351925076026) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 35738221977645) (lf 66526963769369) (lf 141304358887647)) (node (node (lf 1008911880453030032) (lf 16644014200) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 9445602264933327044768) (lf 69825498701855) (lf 3227943)) (node (lf 8560118009301034123400) (lf 128107132035269) (lf 136904835915945) (lf 14630469637)))) (node (node (node (node (lf 1597575) (lf 12482723847) (lf 1597575) (lf 1597575)) (lf 11611234469) (lf 129207314768067) (lf 129758144315562)) (node (node (lf 84672462880915) (lf 105564391079976) (lf 84672462880915) (lf 84672462880915)) (lf 66524816023605) (lf 48384216432660) (lf 141303419347177)) (node (node (lf 120407060603027) (lf 131954818023496) (lf 120407060603027) (lf 120407060603027)) (lf 851282596235411612) (lf 9150593986187843240088) (lf 1157564758855909568)) (node (lf 99517413531813) (lf 117111478853827) (lf 1843297) (lf 3162443))) (node (node (node (lf 188423) (lf 1015815) (lf 188423) (lf 188423)) (lf 35737416622121) (lf 14832738501) (lf 110016824881924623630434348)) (node (node (lf 117108525670547) (lf 126455917625396) (lf 117108525670547) (lf 117108525670547)) (lf 136901614297241) (lf 122610110881991) (lf 17249018073)) (node (node (lf 10805813397) (lf 128657222615126) (lf 10805813397) (lf 10805813397)) (lf 140200551866551) (lf 53332555816989) (lf 3195149)) (node (lf 88859811120685952419553286) (lf 113812943986883) (lf 9445746397716005191888) (lf 3342701))) (node (node (node (lf 368669) (lf 13422960712) (lf 368669) (lf 368669)) (lf 32989107363876) (lf 13893198023) (lf 61030076833839)) (node (node (lf 118209782161559) (lf 136351656640566) (lf 118209782161559) (lf 118209782161559)) (lf 103916399583387) (lf 66526963769431) (lf 876603)) (node (node (lf 35736342732825) (lf 15033401440) (lf 35736342732825) (lf 35736342732825)) (lf 106115691323553) (lf 1008927827197329612) (lf 3162395)) (node (lf 97318121824421) (lf 44535120453701) (lf 131407277777095) (lf 11275378728))) (node (node (node (lf 13825605766) (lf 1187964) (lf 13825605766) (lf 13825605766)) (lf 104465954168982) (lf 101553901350691461298487312) (lf 1144046262788374758)) (node (node (lf 101715631349911) (lf 116561118134336) (lf 101715631349911) (lf 101715631349911)) (lf 68723839311901) (lf 119311441764505) (lf 140754603065566)) (node (lf 11208532131) (lf 40686628405315) (lf 69825364418591) (lf 3178801)) (node (lf 102815948431523) (lf 8560262142083443769540) (lf 132506789159081) (lf 15704342533)))) (node (node (node (node (lf 873787397950718084) (lf 14227767303) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906250925) (lf 5436448837) (lf 68727060930667)) (node (node (lf 46731190509587) (lf 128654135607336) (lf 46731190509587) (lf 46731190509587)) (lf 35737953443865) (lf 14564368533) (lf 132506789224625)) (node (node (lf 119857237680274) (lf 117661971955796) (lf 119857237680274) (lf 119857237680274)) (lf 69823350956091) (lf 122610379350219) (lf 3162371)) (node (lf 810742502202318980) (lf 954875284410613892) (lf 53332555800657) (lf 3211601))) (node (node (node (lf 1237127) (lf 10200743953) (lf 1237127) (lf 1237127)) (lf 91880723694654925561987088) (lf 1695823) (lf 131957302050988)) (node (node (lf 7822230220957683957892) (lf 12080611380) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101716973658265) (lf 122060287959238) (lf 16711884985)) (node (node (lf 14832607389) (lf 139652339056726) (lf 14832607389) (lf 14832607389)) (lf 139650796044470) (lf 53332555767837) (lf 3326221)) (node (lf 127005875298467) (lf 127007486189767) (lf 9445746397715736690848) (lf 3309935))) (node (node (node (lf 1417361) (lf 14362484822) (lf 1417361) (lf 1417361)) (lf 103915996881045) (lf 16040714439) (lf 110621361578709332567638062)) (node (node (lf 963870386017198214) (lf 109963645616186) (lf 963870386017198214) (lf 963870386017198214)) (lf 103366643761306) (lf 66526426882073) (lf 8389369917)) (node (node (lf 87045020344130017658339344) (lf 139653412798566) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557105825) (lf 1008927826794610844) (lf 3211553)) (node (lf 128105521160357) (lf 396360752573235268) (lf 1071984270166769830) (lf 12482723845))) (node (node (node (lf 401425) (lf 100065759117336) (lf 401425) (lf 401425)) (lf 1515577) (lf 132506252353743) (lf 1974385)) (node (node (lf 119307817394325) (lf 126456722931776) (lf 119307817394325) (lf 119307817394325)) (lf 95509714830349899919622172) (lf 136903762043081) (lf 140203706269886)) (node (lf 1351717) (lf 111063963566275) (lf 123710025195727) (lf 3277117)) (node (lf 102266125508770) (lf 8560262142083443769480) (lf 1080992019110232232) (lf 1015813))))) (node (node (node (node (node (lf 548899) (lf 1105937) (lf 548899) (lf 548899)) (lf 3288703013) (lf 120410416455883) (lf 7449960491)) (node (node (lf 1712273) (lf 131951596797976) (lf 1712273) (lf 1712273)) (lf 35737953558569) (lf 8265082710607389065360) (lf 62129789829168)) (node (node (lf 7969822190145161576584) (lf 139650862661696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399665325) (lf 119311307448473) (lf 141304358904001)) (node (lf 3020234789) (lf 5704818755) (lf 122610245099727) (lf 3195205))) (node (node (node (lf 565253) (lf 14630838362) (lf 565253) (lf 565253)) (lf 3288719399) (lf 7315628109) (lf 8389533805)) (node (node (lf 46732801187861) (lf 102266661453876) (lf 46732801187861) (lf 46732801187861)) (lf 101717107974313) (lf 990910679573102740) (lf 9445818463007429755056)) (node (node (lf 4093878293) (lf 131955623329876) (lf 4093878293) (lf 4093878293)) (lf 69823350956063) (lf 122060556427418) (lf 3260675)) (node (lf 56628003282983) (lf 56630151028807) (lf 436900846807679008) (lf 3162463))) (node (node (node (lf 79790579942186610048679940) (lf 12214255633) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 132504104607913) (lf 7449731143) (lf 62129856929871)) (node (node (lf 47830836387863) (lf 116560447045686) (lf 47830836387863) (lf 47830836387863)) (lf 9150449853405433594024) (lf 122060220711062) (lf 1024107)) (node (node (lf 4228112407) (lf 136354072559706) (lf 4228112407) (lf 4228112407)) (lf 292768064666533936) (lf 105180088500219139439820828) (lf 3293455)) (node (lf 1384489) (lf 127008023109831) (lf 557092) (lf 1105925))) (node (node (node (lf 1679517) (lf 15435874321) (lf 1679517) (lf 1679517)) (lf 34088619008022) (lf 62128917192783) (lf 140203907735783)) (node (node (lf 48930482233367) (lf 126456320278586) (lf 48930482233367) (lf 48930482233367)) (lf 68723839311931) (lf 66526426865689) (lf 8523604031)) (node (node (lf 864779649611399312) (lf 136355548954736) (lf 864779649611399312) (lf 864779649611399312)) (lf 9445602264933595545776) (lf 69825498701911) (lf 3326245)) (node (lf 8560118009301034123428) (lf 128106595147973) (lf 132506789404873) (lf 14228168788)))) (node (node (node (node (lf 1597573) (lf 12080021511) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 120410416439491) (lf 130857723322570)) (node (node (lf 10134659219) (lf 98967321215016) (lf 10134659219) (lf 10134659219)) (lf 66524279136281) (lf 51132995510293) (lf 141303419363561)) (node (node (lf 10404368998033204142098) (lf 123158724870216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 864795044787683500) (lf 136904298930329) (lf 141303956119745)) (node (lf 95119098552483) (lf 5704884293) (lf 1008928926708973774) (lf 3211591))) (node (node (node (lf 1613957) (lf 15704580202) (lf 1613957) (lf 1613957)) (lf 7449468967) (lf 15906480331) (lf 68727060930605)) (node (node (lf 99516071190675) (lf 117659824472116) (lf 99516071190675) (lf 99516071190675)) (lf 136902151184567) (lf 51682952798230) (lf 16644735156)) (node (node (lf 10537361557) (lf 119861129461846) (lf 10537361557) (lf 10537361557)) (lf 106115691405495) (lf 53332555817045) (lf 3227913)) (node (lf 56628540203047) (lf 56630687948871) (lf 123710025113761) (lf 3342687))) (node (node (node (lf 6198790635083801870468) (lf 12885426193) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1482805) (lf 14027448519) (lf 69826572574799)) (node (node (lf 84023517438318590189256710) (lf 126456051843126) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 279256166205571098) (lf 66526426882133) (lf 1040475)) (node (node (lf 35736342749209) (lf 128657893703776) (lf 35736342749209) (lf 35736342749209)) (lf 141300197744829) (lf 123709890977949) (lf 3227925)) (node (lf 252224121671548936) (lf 8486466157489772093574) (lf 7382818886) (lf 1089553))) (node (node (node (lf 9961593105864873607174) (lf 16107315312) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101717107859607) (lf 62128917192777) (lf 131407411994831)) (node (node (lf 3246879176145877762056) (lf 12483264570) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 35738221977629) (lf 66526426767385) (lf 141304358887615)) (node (node (lf 1335331) (lf 139654620758136) (lf 1335331) (lf 1335331)) (lf 9445602263833815416992) (lf 69825364451415) (lf 3309863)) (node (lf 8560118009301034107016) (lf 128107668906181) (lf 128108608430249) (lf 14630821978)))) (node (node (node (node (lf 1335443) (lf 12483354682) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 981897982156300482) (lf 130857655943338)) (node (node (lf 1220629) (lf 116559507521576) (lf 1220629) (lf 1220629)) (lf 31339638497305) (lf 414379549934518292) (lf 132507057856721)) (node (node (lf 120409073885339) (lf 136352864600136) (lf 120409073885339) (lf 120409073885339)) (lf 864795044384964764) (lf 9150562459341049888920) (lf 1157564758855778496)) (node (lf 774711505958748292) (lf 117111747322053) (lf 53332690051153) (lf 3195211))) (node (node (node (lf 319495) (lf 1106044) (lf 319495) (lf 319495)) (lf 62126769446959) (lf 15906480325) (lf 132507057873101)) (node (node (lf 99516339658901) (lf 128654940913716) (lf 99516339658901) (lf 99516339658901)) (lf 106115288703145) (lf 122610110881943) (lf 17249018041)) (node (node (lf 14832378013) (lf 131955757547606) (lf 14832378013) (lf 14832378013)) (lf 105565935583414) (lf 68725718605909) (lf 3244301)) (node (lf 100616656707747) (lf 118210990497987) (lf 8302034753247350751392) (lf 3162479))) (node (node (node (lf 630829) (lf 14227767313) (lf 630829) (lf 630829)) (lf 32989107363860) (lf 14966972619) (lf 69826438291535)) (node (node (lf 118209782145171) (lf 12214829110) (lf 118209782145171) (lf 118209782145171)) (lf 105015911211163) (lf 53332287348761) (lf 745531)) (node (node (lf 53328528777241) (lf 139653010145376) (lf 53328528777241) (lf 53328528777241)) (lf 141300197744817) (lf 1008927827197329564) (lf 3195163)) (node (lf 128104984289447) (lf 48933166964805) (lf 128108608413863) (lf 12080021509))) (node (node (node (lf 1187857) (lf 17046683665) (lf 1187857) (lf 1187857)) (lf 101167352037526) (lf 114912858317001) (lf 1080995317913796814)) (node (node (lf 119307817394327) (lf 117660629778496) (lf 119307817394327) (lf 119307817394327)) (lf 68723570810925) (lf 123709622509769) (lf 140754603065534)) (node (lf 11476967587) (lf 13356277955) (lf 105785658228184424664121374) (lf 3211569)) (node (lf 129204227498147) (lf 7969930299079227113608) (lf 136904835670185) (lf 15704563818)))) (node (node (node (node (lf 1089541) (lf 14228185172) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 6241787981) (lf 62129722712141)) (node (node (lf 46732801122323) (lf 136350717116456) (lf 46732801122323) (lf 46732801122323)) (lf 66524816023593) (lf 14832804037) (lf 9445818464107210014896)) (node (node (lf 119859250954395) (lf 119860995244116) (lf 119859250954395) (lf 119859250954395)) (lf 35738356211759) (lf 122610379350171) (lf 3187075)) (node (lf 1368103) (lf 954875284611965060) (lf 53332555735073) (lf 3342673))) (node (node (node (lf 1368199) (lf 10201735192) (lf 1368199) (lf 1368199)) (lf 91882494582086001678942224) (lf 5436465223) (lf 130307833036972)) (node (node (lf 1237015) (lf 139650057355316) (lf 1237015) (lf 1237015)) (lf 106115288604825) (lf 999917878962077846) (lf 141303956185305)) (node (node (lf 8117414157133615939732) (lf 123159932829786) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1581121) (lf 68725987057741) (lf 3162383)) (node (lf 819747502366670982) (lf 127008023060679) (lf 9445746396616225063072) (lf 3342703))) (node (node (node (lf 1679505) (lf 14630469649) (lf 1679505) (lf 1679505)) (lf 846777897163456660) (lf 16040845519) (lf 110621361574202983892762670)) (node (node (lf 963870385950048390) (lf 116560715481146) (lf 963870385950048390) (lf 963870385950048390)) (lf 104466155389082) (lf 53332287332425) (lf 68726725247036)) (node (node (lf 87046200935750735069642768) (lf 131957099724906) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 141300197728433) (lf 1826911) (lf 3277089)) (node (lf 128104447385737) (lf 396356904081195016) (lf 127558852591782) (lf 12483338298))) (node (node (node (lf 663569) (lf 102264782405656) (lf 663569) (lf 663569)) (lf 35737953558581) (lf 123709085556937) (lf 62129856946257)) (node (node (lf 6789122479188201341064) (lf 128655746220096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 95509714816837451367415836) (lf 119311441666201) (lf 141304358969585)) (node (lf 2751766563) (lf 1613893) (lf 140202833862875) (lf 3244351)) (node (lf 128654404575394) (lf 8560262142083443753096) (lf 1117020816129196200) (lf 1089660))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1187975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 129206509478091) (lf 131407546245323)) (node (node (lf 1204243) (lf 136349643374616) (lf 1204243) (lf 1204243)) (lf 35737953558553) (lf 8855446076609906966672) (lf 62129789599792)) (node (node (lf 7969822190145161560200) (lf 116561655005256) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399665309) (lf 136903762026649) (lf 141304358772929)) (node (lf 3557105701) (lf 46734412161093) (lf 140202699612375) (lf 3227973))) (node (node (node (lf 1122437) (lf 15033491552) (lf 1122437) (lf 1122437)) (lf 4228259887) (lf 14027432139) (lf 7584194637)) (node (node (lf 83417800140907063963435012) (lf 105565196386356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101717107974297) (lf 1761367) (lf 2040021)) (node (node (lf 6241361941) (lf 136353669906516) (lf 6241361941) (lf 6241361941)) (lf 69823216672815) (lf 120960977551514) (lf 3350935)) (node (lf 56628540153895) (lf 56630687899719) (lf 436899747296051232) (lf 3211615))) (node (node (node (lf 79791760533807327459983364) (lf 12215001142) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 864788446778294416) (lf 7449862223) (lf 69826572574823)) (node (node (lf 47832447000599) (lf 117659958689846) (lf 47832447000599) (lf 47832447000599)) (lf 9150449853405433594008) (lf 1777753) (lf 1024091)) (node (node (lf 6375596055) (lf 14630748250) (lf 6375596055) (lf 6375596055)) (lf 292768064666533920) (lf 105181121531399715726917660) (lf 3326223)) (node (lf 26940786663461) (lf 7896134315035445444742) (lf 7248314404) (lf 1089543))) (node (node (node (lf 1679533) (lf 15436226662) (lf 1679533) (lf 1679533)) (lf 30790016876566) (lf 53331750395977) (lf 132507192058063)) (node (node (lf 3246879176145877778452) (lf 128655343566906) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 33539064504349) (lf 66526963769417) (lf 69826438225983)) (node (node (lf 1008894837687255184) (lf 16107143280) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 9445602264933595545760) (lf 53332690001951) (lf 3162407)) (node (lf 8560081976655523119240) (lf 128107132035271) (lf 132506789404841) (lf 14362001413)))) (node (node (node (node (lf 1204359) (lf 12080701492) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 129206509461699) (lf 130857723322538)) (node (node (lf 10403094675) (lf 100066832859176) (lf 10403094675) (lf 10403094675)) (lf 35737953542185) (lf 50583441154116) (lf 132507192074449)) (node (node (lf 10404369013426501156891) (lf 126457259802696) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 864795044787683484) (lf 136903761928345) (lf 141303419248833)) (node (lf 99517145063587) (lf 97926090784102505085681668) (lf 1144037465621479638) (lf 3227975))) (node (node (node (lf 1105927) (lf 16107233392) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 14027432133) (lf 8389501005)) (node (node (lf 117108257235091) (lf 119858847760436) (lf 117108257235091) (lf 117108257235091)) (lf 101717107875993) (lf 48384350666774) (lf 2039929)) (node (node (lf 12684861595) (lf 123159664394326) (lf 12684861595) (lf 12684861595)) (lf 140200686117051) (lf 53332555817037) (lf 3260681)) (node (lf 88858040197222780681601030) (lf 98530627489893313900199942) (lf 141302345474265) (lf 3178861))) (node (node (node (lf 7379382255801213173892) (lf 12886089792) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 33538930286629) (lf 14966989007) (lf 69826438324327)) (node (node (lf 100615582834835) (lf 128655075131446) (lf 100615582834835) (lf 100615582834835)) (lf 105016045559979) (lf 48934106603545) (lf 1040443)) (node (node (lf 53328528793625) (lf 131956428636256) (lf 53328528793625) (lf 53328528793625)) (lf 106115691389089) (lf 121510733455565) (lf 3277077)) (node (lf 252227970163589128) (lf 8486466157489704943750) (lf 7382818854) (lf 1187973))) (node (node (node (lf 1695889) (lf 16644186232) (lf 1695889) (lf 1695889)) (lf 105015642742935) (lf 101553310987325458780586000) (lf 140203773485263)) (node (node (lf 88520954929301) (lf 139650460008506) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311925) (lf 123709622509781) (lf 141304358756543)) (node (node (lf 2617548835) (lf 17046683772) (lf 2617548835) (lf 2617548835)) (lf 1597507) (lf 52232909938719) (lf 3326247)) (node (lf 25841543503907) (lf 128106595131529) (lf 136905372803273) (lf 15033475168)))) (node (node (node (node (lf 1597587) (lf 12886007872) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 1053955576194228418) (lf 1941613)) (node (node (lf 29138736029715) (lf 117659019165736) (lf 29138736029715) (lf 29138736029715)) (lf 66524279119913) (lf 14832836821) (lf 141303419314385)) (node (node (lf 120409073868947) (lf 13422788680) (lf 120409073868947) (lf 120409073868947)) (lf 1564735) (lf 9150593986187708924056) (lf 1157564758318907584)) (node (lf 810740302977712260) (lf 918844288368394372) (lf 53332690051105) (lf 3342667))) (node (node (node (lf 581639) (lf 17046683655) (lf 581639) (lf 581639)) (lf 62126769446957) (lf 15906611405) (lf 132507057873069)) (node (node (lf 117110136316053) (lf 131953475846196) (lf 117110136316053) (lf 117110136316053)) (lf 106115288703129) (lf 119311441649815) (lf 16712016089)) (node (node (lf 12684861589) (lf 136353804124246) (lf 12684861589) (lf 12684861589)) (lf 139650863194298) (lf 53332555767885) (lf 3260685)) (node (lf 127004935774371) (lf 127007083520195) (lf 9445746397716005191840) (lf 3211631))) (node (node (node (lf 9887797121271134814212) (lf 14228267092) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 30789882642452) (lf 16040714443) (lf 69826438291503)) (node (node (lf 819738705199775878) (lf 139650191573046) (lf 819738705199775878) (lf 819738705199775878)) (lf 104466222637226) (lf 66526426882121) (lf 8389501021)) (node (node (lf 53330676293661) (lf 128658296356966) (lf 53330676293661) (lf 53330676293661)) (lf 141300197744801) (lf 1008927827197264028) (lf 3277083)) (node (lf 128105521160359) (lf 44535120453641) (lf 130857454854342) (lf 12080685108))) (node (node (node (lf 139273) (lf 17046839422) (lf 139273) (lf 139273)) (lf 855785096552431766) (lf 123709085573321) (lf 1144046262788374734)) (node (node (lf 119309428007063) (lf 119859653066816) (lf 119309428007063) (lf 119309428007063)) (lf 68723570810909) (lf 136904298930391) (lf 140754602934462)) (node (lf 11476983971) (lf 13624713411) (lf 105785658223678075989245982) (lf 3309873)) (node (lf 129205167038635) (lf 8560226109437932765320) (lf 1117024664621465800) (lf 16107217008)))) (node (node (node (node (lf 73733) (lf 14362001415) (lf 73733) (lf 73733)) (lf 15906218149) (lf 7315529805) (lf 8389501035)) (node (node (lf 29139004497941) (lf 11275305000) (lf 29139004497941) (lf 29139004497941)) (lf 66524816023577) (lf 121510330671253) (lf 8892402629997261095088)) (node (node (lf 1286173) (lf 123159530176596) (lf 1286173) (lf 1286173)) (lf 35738356211743) (lf 121510733373595) (lf 3195139)) (node (lf 30239321546787) (lf 1630279) (lf 436900847076180048) (lf 3195229))) (node (node (node (lf 1630343) (lf 11275477032) (lf 1630343) (lf 1630343)) (lf 106114751766697) (lf 6376005711) (lf 131957301805228)) (node (node (lf 30238247673875) (lf 102266795671606) (lf 30238247673875) (lf 30238247673875)) (lf 136902151184553) (lf 122060287959190) (lf 136904835801273)) (node (node (lf 2214846487) (lf 126458467762266) (lf 2214846487) (lf 2214846487)) (lf 35738356260913) (lf 68725987057693) (lf 3211535)) (node (lf 1035920284480454790) (lf 118211393151171) (lf 7315431461) (lf 3252619))) (node (node (node (lf 1286277) (lf 14630920282) (lf 1286277) (lf 1286277)) (lf 1499191) (lf 8781650092566125297862) (lf 132507192090855)) (node (node (lf 1253401) (lf 117660227125306) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 66526963769429) (lf 2089087)) (node (node (lf 106113677893785) (lf 136355146301546) (lf 106113677893785) (lf 106113677893785)) (lf 141300197728417) (lf 53332690034775) (lf 3178789)) (node (lf 128105521225897) (lf 396360752573235208) (lf 1071984270166769830) (lf 12885991488))) (node (node (node (lf 1187977) (lf 116558433779736) (lf 1187977) (lf 1187977)) (lf 31339772813353) (lf 132505178579145) (lf 62129856946225)) (node (node (lf 7969714099905612644488) (lf 131954281152576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557187765) (lf 136903762043033) (lf 141304358969569)) (node (lf 3020202019) (lf 4899512387) (lf 123710025162959) (lf 3277119)) (node (lf 128655344099490) (lf 1663051) (lf 1117024664621220008) (lf 17046683653))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x249c49b84c912a1 0x137c266892e92e3 0x246c269891e92e7 0x229a4b8c97112e6) (w 0x228a4b9c2830512 0x25d64b988c10526 0x25de26984d71219 0x25dc49784e71211)) (q (w 0x230614988c092ef 0x24a4bcc3770c19 0x1b24bdc0bd012a 0x1f0c39f497d8e7e) (w 0x25fe003806d0e3e 0xdea4c0c1ab035a 0x26161d98983881a 0xb624c3c3bd0975))) (q (q (w 0x1624291498985fe 0x1e624c6c4111317 0xe7c1bd498f8f82 0x264e10b82d69323) (w 0x170a4c7c98f0e79 0x1f04398499582f6 0x1c4cbc0570e36 0x184a4cdc0a51333)) (q (w 0x1c6c003499d8826 0x267e38e809d0e37 0x1cca4d0c6430b9d 0x268e02b87218e42) (w 0x19bc039473f8e7e 0x269e3618952934b 0x26a649e86c712a5 0x19bc4d5c9a712a9)))) (q (q (q (w 0x26b6431882700e6 0x26a44d7c41100e5 0x209c43189ad0c2a 0x8842168068935b) (w 0x24f24d8c60f0c2a 0x265a4d7c6c7135e 0x17324cbc0070312 0x162403949b3874e)) (q (w 0x218c41389ab136b 0x14a44d449b79352 0x10dc30649b7936e 0x269403485231373) (w 0x1b1c49e8115136a 0x218c41387ef12a6 0x26ac4db89ad03ee 0x26de0d38262935b))) (q (q (w 0x14924ddc0c704c9 0x209c4d749bd822e 0x26b64a989ad10c6 0x26024d7c0950921) (w 0x17024dfc0cb0192 0xdf42e249c18c32 0x27160d385ce9387 0x254a4e3c42d0a4d)) (q (w 0x26b64d6894d0d8a 0x272620981f90035 0x18524e5c6fd0de5 0x116c03949cd83f2) (w 0x18ac3168056939f 0x274e1c585c493a3 0x94a4eac27f04ad 0x13c426049d785d2))))) (q (q (q (q (w 0x1e3e3df878e93b3 0xef42ee49db8e82 0x12ac22385cc93bb 0xef44ec49df875a) (w 0x8c010825693c3 0x1dae3df876a93c7 0x279601280230b89 0x9d24f3c5870989)) (q (w 0x152429249e9854a 0x27b6209852893d7 0x12fa4f7c24506d9 0x9ca4f8c4ef0b02) (w 0xcbc4c449f38546 0x94010849293eb 0x27e633286f493ef 0x16144fdc4110a51))) (q (q (w 0x9cc1ac82d893fb 0x280631285c293ff 0x1ca3aac7c30ea9 0x161c2924a038b16) (w 0x1d4e3e08752940b 0x1732503c579097d 0xef42eb4a09873e 0x283633886f29417)) (q (w 0x1762507c33305b1 0xcb41394a118372 0x285632385ce9427 0x173250bc3a70ba1) (w 0xcc44f94a198c8e 0x28762b486e89437 0x14a250fc55d0b49 0x1c9c3a34a21822e)))) (q (q (q (w 0x1d1e3d6872780da 0x27ba3d2c7c10f49 0x1ee43bf49ef856a 0x19844e5477f8e86) (w 0x28960ce82629447 0x1682513c39f0bc1 0x13344fb4a298abe 0x28b61dc84c29457)) (q (w 0x28ac3f14a2f8afe 0x278e14189e29463 0x175a519c5e50bb1 0x58c0824a358776) (w 0xcc437b4a37857a 0x19a423c86a29473 0x21431e86a49477 0x16ea31ec05b00ba))) (q (q (w 0x21442d886309ee 0x10cc1cd4a3d8102 0x29064e786f2947f 0x7aa521c2a904e1) (w 0x291e1548a458372 0xc3618780630619 0xc3e1bb84290735 0x17023c9c7c10f25)) (q (w 0x28c12a4a498716 0x2936362886a9497 0x293e423833106d5 0x12aa528c20b1331) (w 0x1c7438d4a53874e 0x17b4150883e8e37 0x295605184908e3b 0x211a52bca4910a5)))))) (q (q (q (q (q (w 0xda252cc1eb0372 0x1b144394a5b865e 0x161c42d4a5d90d6 0x29860c389d294bf) (w 0x214a398c73100ad 0x2922531c38b0bda 0x12b442d4a658c32 0xa4c170825294cf)) (q (w 0x29ae0ce85ce94d3 0xb841a34a6d8c82 0x29c60ac85a494df 0x213a539c09f04a9) (w 0x2041498283149e 0x32c1324a4f8106 0x99a53bc31f14eb 0x8141a54a79818e))) (q (q (w 0x31c2574a7b8416 0x29fe146826694fb 0x1b2540c55d0b41 0x2a0e0ab873f8e7e) (w 0x1da438fc7c30e3d 0x27c0734a85800e 0xe342e0415382a6 0x69c2e84a878c42)) (q (w 0x2a2e18c82649513 0x219a546c3890b81 0x19042e74a8f8b9e 0x2a4e151836c9523) (w 0x20c03f81b903c5 0x2a5e2368688952b 0x1a1254cc46d0d05 0x105c2944a9b838e)))) (q (q (q (w 0x9ec1468a58953b 0x9d252cc08300fe 0x19043794a9f8562 0xfda551c55d1543) (w 0xac45224aa5873e 0x1732522c08300fe 0xe2c2474aa78c82 0x2aa2555c8571553)) (q (w 0x14242dc88530a56 0x131c04280810dfe 0x2abe11c8684955b 0x12b2558c0c70959) (w 0x26ec4234ab3899a 0x2ade1c58852956b 0x12b255cc6a910dd 0x5642d04abb817a))) (q (q (w 0x2afe0c38256957b 0xfd2560c6a91085 0x8e40e74ac3873e 0x2b1e0c385c4958b) (w 0x21dc564c6c310e5 0x2b3636188769597 0x1b244394acf8afa 0x6ac2e74ad19096)) (q (w 0x2b5609085a095a7 0x1642ad857d0ab1 0x4122accacb00ba 0x9ec14c883d01a6) (w 0x295256bc08100fe 0x61c1294ad989ca 0x2b76236859e95b7 0xfea56fc0a304ad))))) (q (q (q (q (w 0x1fc1de85e909f6 0x276c0364ae1810a 0x2b8e30b85c093b7 0x170a572c5e30d45) (w 0x13ac55e4ae7830e 0x34c2798104957b 0xa2414f8847107a 0x2ba6040807f04f6)) (q (w 0x2a9a575c6410de9 0x139c2cf4aed873e 0xc5c1314aef88da 0x2bce32185cc95e3) (w 0x16402e85870aad 0x127c1fa45578b02 0x155e2ab8aca95eb 0x20f427980b7020d))) (q (q (w 0x9ec141828d1086 0xd8a57bc08100fe 0x183257cc31705be 0x18944364afb8cf2) (w 0x218c577885295fb 0x2c063308a4c95ff 0x185c43586610d41 0x20c36e8b038d8a)) (q (w 0xda416f8b05810a 0x2c1e43980830102 0xcbc584c6c91095 0x2c1e4398b071617) (w 0x210a31ec0830c79 0x2c3e1778b0d8d56 0x2c1c4278873160a 0x2c1629585591596)))) (q (q (q (w 0x2c22583c6a710dd 0x164355831505b2 0x163428e887300b6 0x2c142d586ef0e0a) (w 0x2b2c2ab855900de 0x189458786dc960b 0x21cc582886d0ab2 0x1b1c42f4b0f8a56)) (q (w 0x27fa589c8731623 0x14744ffc3131576 0x218c2c6836309a6 0x293c42385ab0dde) (w 0x16c02c827b0506 0x1574041808100de 0x213c2ab885b1596 0xd8a2d5c843161e))) (q (q (w 0x16c02c836b13fe 0x27fe19880830102 0xb7c25680e104a9 0x27fc155883d141e) (w 0x21cc42186c91096 0x141457a80fe93ff 0x2ac405e839f107a 0x20403f84ad0956)) (q (w 0x216c2ac855d010a 0x214c4ff88470aae 0x163457785a10a3a 0x21b42ae806f10c6) (w 0x16ac2ab885b160a 0x2c3c4278acb0a56 0x15642a48b108b57 0x134c2d549ff90e6))))))) (q (q (q (q (q (q (w 0x155c42d89ff10c6 0x2dc15b81068b57 0x1fc26384db107a 0x141457f49ff8102) (w 0x2dc15b81070b52 0x1574295808100fe 0x213c582886d0ab2 0x2c222d4c5ab161e)) (q (w 0x2ac257ac3311312 0x16a441e8aff8aba 0x2c3c42785ab13fe 0x27fe2ac855710b6) (w 0x286c06c809115e9 0x16ac2d489ff108e 0x155c4038b0f109e 0xdaa2abc8731596))) (q (q (w 0x20c0408331055a 0x189436e45a98e02 0x27fe05e84b08b57 0x155e2ac8557160d) (w 0x17022acc60b082d 0x2f4132460b8c4a 0x2c1630c85c295eb 0x214a583c37d0b81)) (q (w 0x45c54e4b0f87ea 0x2bd425f4b11802e 0xa8452c883e962b 0x2c5e363887294b3) (w 0x12ba55bc50b156d 0x1d040364b19874e 0x9944df82628e83 0x2c762638aa89637)))) (q (q (q (w 0x11b41ed4b1f90a6 0x2c8e2688b21874e 0x2b5e57b8ad7108d 0x187c34f865f10d5) (w 0x2c9604280830c2e 0x2c9e05e80ff1079 0x99256ec4d115b9 0x24416c4b29862e)) (q (w 0x2cb61c583da9657 0x16ea597c557097d 0xa242ad884f0e0e 0x20402c805d15ee) (w 0x1bea598c557010a 0x28243208b299652 0x12ec36188771662 0x2cbc05e88730aae))) (q (q (w 0x19ac5944a09908e 0x21ac05e8847159a 0xe2c24a4b298d8a 0x20f42718107012a) (w 0x9ec57b828d10ae 0x211c040807f1652 0x219c25d83bd10a6 0x155c2958b2f1412)) (q (w 0x1aac5554a0990e6 0x11b432086829557 0x18fc43186250c1e 0x212c0fc86ad0a92) (w 0x1b144358aab0d92 0xf0c429801b09da 0x201c02e852b077a 0x19ec357805b0f9e))))) (q (q (q (q (w 0x20f406a84bb10e6 0x155c58984bf01a6 0x2a9c3074aab9412 0x2bde02d805d0c7e) (w 0x272431f8aa70c19 0x1b24435884b15ee 0x1f3c403805d0d8a 0x354439867b00b6)) (q (w 0x219c25f84bb073e 0x2c4c2ab8a091556 0x2aae3128a489413 0x2ca627a8af790a6) (w 0x16402e88730ab6 0x1a0a597c8571412 0x1bec3208b318c4a 0x2b2c58585571667))) (q (q (w 0x14ac2d38159109e 0x21cc279883d098e 0x2824278885308da 0x2c4c597854910c6) (w 0x125c58a88469413 0x1b24574884b0666 0x1bcc18b8705109e 0x16402e855b0df6)) (q (w 0x155c504886d10e6 0x5c0488a9c95d3 0x21b45808ae8953b 0x1bca574c8731412) (w 0x21b42ab87031602 0x28264398ae91412 0x2f4423828904c9 0x28265048aca95d3)))) (q (q (q (w 0x216a4c3c4f1130d 0x1a9c2ad4a099412 0x2824437805900ba 0x28f437f8acc9603) (w 0x21bc2ab8b010b26 0x16ea504c8731412 0x21404086ff155a 0x156c56686a710ae)) (q (w 0x16402e86a710e6 0xe9c5874a3d8aae 0x2ab6042807f073e 0x170a580c2390d11) (w 0xe9c5964b0b8c52 0xccc13c4b0f88da 0x7be0f78170965f 0x60e0c182eb04a5))) (q (q (w 0x2c9a3dac7c10f69 0x9541a3826501c2 0x125c144884305de 0xccc42386ab0942) (w 0x156c42786c91096 0x1bcc18b87030e0a 0x16402e86650df6 0x21bc2ab808100fe)) (q (w 0x2b2443b8873147a 0xcbc38c44a190ce 0x212c593c6fb0de6 0x1b1443586c90cd6) (w 0x2ba44274b3590e6 0xc5c19783330126 0x1bec04a82d51392 0x19ac248860f0c1a)))))) (q (q (q (q (q (w 0x1b24362884b10d6 0x2cd42a48857099a 0x17429584a10c7e 0x155c02d87cf100e) (w 0x21cc51e886f1412 0x219c56488771626 0x27262af84aa8943 0x1cf2574c377082d)) (q (w 0x20c4039473d8f82 0x2cde26e8aa8966b 0x242a59cc03d00e5 0x167a59dc5c10716) (w 0x98a1eac3d507a6 0x13242474b3d8632 0x169421e84aa967f 0x13642574b418ac6))) (q (q (w 0xe9c2584b43818e 0x2d1e0dc8270968b 0x24a45a4c6c31255 0x170a5a6c7011697) (w 0x1f043c54b4f838e 0x1b439e87728f17 0x248a5a9c23b16a3 0x207442b86c5134a)) (q (w 0x2d5e361892896ab 0x18e631c80670c75 0x22ac31dc2ff06c5 0x26c25acc27b0506) (w 0x2d6e16e82d7025e 0x6c181811105b1 0x2d76203840f00d2 0x6e44908a6b04e1)))) (q (q (q (w 0x18325afc2a904e2 0x1cc5ae80690c6a 0xd8c16b812b03ee 0x12b25aec2ff1312) (w 0x120c3514b618aca 0x2d8448f4b638e1e 0x91405e85f316c6 0x6e44908647124a)) (q (w 0x284c1388b5f0c82 0x285c4834b5f8552 0x6e4490819d16be 0x12b25afc2a904e2) (w 0x2a4437d4b638aba 0x2f45b1cb6316cb 0x6e4490819d1426 0x2d7c49582a904e2))) (q (q (w 0x1bdc22e807296bf 0x162c5b24b678dea 0x9145ae86ac96d3 0x191c32789251246) (w 0x6d442b81b91242 0x20743f282a904e2 0x2da449586af0b9e 0x248440e885700e6)) (q (w 0xaa4138819d0372 0x6e4490819d1522 0x2d7c48d82a904e2 0x247c2bf84ba8c9f) (w 0x1cc00d84eb077e 0x1f9406980d510fe 0x2d76263881d10ae 0x2d7e17f83030175))))) (q (q (q (q (w 0x11dc1fd81d506c6 0x6c08380730766 0x21fc067804b02c6 0x25c426b84db120e) (w 0x193c2638b5d1236 0x207442b87e50d5e 0xaa413881b51426 0x2d763808b668c9f)) (q (w 0x1c345b4c5f50d81 0x135426c891f120e 0x2d745a54b6b898e 0x193c4938857103a) (w 0xdf423083f48c9f 0x2db6362892296bb 0x2dbe49186c51251 0x136c43f804b146d))) (q (q (w 0x249c48d84c712e2 0x58c285810496e3 0x1b1c48e4b738096 0x2dde0ce81e296eb) (w 0x161c37d4b798462 0x248c48e89a516f7 0x207442b86c50d8e 0x173c0bd8b7896fb)) (q (w 0x24a25bcc5c30d0a 0x248a5bec91b16fa 0x161c4d2891d0da2 0x2d2a4d2c6f50dee) (w 0x270c1fc4b7d96fa 0x94c0bd81e49387 0x94a5bfc2df06ba 0x9144924b8182f6)))) (q (q (q (w 0x2e1617f86ac9707 0x24a25c3c1f905ad 0x2e2e2e18b898c4a 0x263e238898f00d9) (w 0x2e362fa84fb0d81 0xca6036877f0651 0x99a3bfc6490c96 0x6745b14b8f833a)) (q (w 0x170c0bd80bd03c6 0x2d8c02580da96c7 0x1c1c49489710c4a 0x193c5be84a7103a) (w 0x17cc49285ed1242 0x25c45b04b638bea 0x24aa5c8c4a7123e 0x3725b1cb5716c6))) (q (q (w 0x2e4e327881d1656 0x2e563238b8916f1 0x129c5b1835d1725 0x29fc43f4b6396fa) (w 0x7940f6819d0096 0x24a431285c302f6 0x1c043828927124a 0x2d8c05e864f118a)) (q (w 0x87410982d694ff 0x7ac5b1c1730332 0x1aa443f804b03da 0x2d8a5b5c7e516d6) (w 0x12c0f681eb0d52 0x2d7e0468b5e96c7 0x2e4a53fca7f1695 0x29fc1ae8b7d094e)))))))) (q (q (q (q (q (q (q (w 0x14c44da891c86bb 0x1bec2ae85a114ff 0x207442b8b790c82 0xa340754b798c4a) (w 0x104025887f018e 0x24a45bc891e9727 0x2de61b1814b0e0e 0x2e4c5bc8b951255)) (q (w 0x17b449083630296 0xd745b885f3124a 0x2df42fa8927094e 0x2a25bcc64f118a) (w 0xe3c00183ab14fa 0x1ee43df874f0f0e 0x49c02b87370e6a 0x10642e086dd0312))) (q (q (w 0x1a4312825504a6 0xc04455892916b2 0xb7c17f830306be 0x249c5b8892516f2) (w 0x17b42fa85f31242 0x21543f188570fca 0x23145be84a707a2 0x249253ec35d0c9e)) (q (w 0x175a5bcc7051716 0xeec36589230cda 0x2e2e40e885700e6 0x7b40bd8b791695) (w 0x2d344938b711726 0x2df425383630296 0x29f41ae864f118a 0x2de63808b4886bb)))) (q (q (q (w 0x99c02580c710fd 0x2dfc0bd819d03da 0x2de44938b5904a6 0xbfc1af88ab1252) (w 0x2df453e835d05be 0x7b21aec64f118a 0x26d45ba435f9702 0x189434286410df6)) (q (w 0x26d640e88571252 0x29f6025850f0209 0x249411889b51695 0xb5a1aec35d048a) (w 0x12c07e49b582ee 0x2de60ba819896b3 0x2dfe047812d0175 0x173a5b1c5f516c5))) (q (q (w 0x285413180cb0efe 0x674490892504ce 0x7b40f185ed0be6 0x249c141825302f6) (w 0xb7c17f88ab16c6 0x215440d87e506ca 0x23145be833d0596 0x1dfe025835d0c9e)) (q (w 0x2d8e2fa850f0d81 0x58c0838b5f06cd 0x2d9c4958b910a16 0x207442b87e5017a) (w 0xd745b1804b16fa 0xeac4df84ac96bf 0x1a1c2e785cd08ca 0x1bd437b86410aba))))) (q (q (q (q (w 0x2d9e42a87e31036 0xeb41d589bf1721 0x2d9c4958a151432 0x247c42a87e31036) (w 0x1a1430c892296cf 0x2e4637a86410cd6 0x17b45c88b8b1255 0x2dcc5b88b671242)) (q (w 0x9144928b6316be 0x2df4253877f0462 0x1dfe1ae864f118a 0x2dac1af804101d5) (w 0x52c16f80c70bea 0xbfc455828106d6 0x193c462887f06ca 0x2e4c0bd8b768083))) (q (q (w 0x249c26d825304ce 0x52c45582810082 0xd941b582df05fe 0x1dfc43f80c706ba) (w 0x10632788c516fa 0x24ac37a86410d09 0xd7449486250d86 0x10412289250462)) (q (w 0xd763e187848083 0xd7e16f809504a9 0x1dfe113822504c5 0x1ccc3e187750476) (w 0x1efc3c3478580ae 0x15c1c787350f0f 0x24943828b4a96bf 0x2dae57f86fa96cf)))) (q (q (q (w 0x8ec02b87210ee9 0x2dac5aa89288e43 0x21fc5be84db1696 0x249c32788c5057a) (w 0x1bda020c041057e 0x1c7c0034aff95fe 0x2d562bc84ba8e3f 0x2dae0ce80bd04cd)) (q (w 0x2d3440e88571349 0x1bd24d2c9291692 0x2db2553c3a7154e 0x24a455389210cd6) (w 0x246c02089070dea 0x24a45a48b4d134a 0x16c62d886a4934b 0x2bbc298c5311239))) (q (q (w 0x11b4599855d0b0e 0x249c0208907123e 0x29fc5774b33934a 0x207442b86fb0aba) (w 0x26944938041120e 0x2d364d9892094ff 0x1a0c30d89230cd6 0x246c53f846d0c82)) (q (w 0x1c1c494891f1666 0x1ce253fc041120e 0x2d2239cc0570f56 0xca253fc92914fe) (w 0x1694258814f0746 0x159c2b183289667 0xbdc12a43299666 0x8b4131409f813e)))))) (q (q (q (q (q (w 0x29fc5b3422f845e 0x19042ae86f894ff 0x11b434385a51667 0x160c37b4b6789ce) (w 0x24940398b67123e 0xd9c11882450296 0x207442b82ff06ca 0x249c53f8041120e)) (q (w 0x52c50f4b67934a 0x8c4320836b0df2 0x287e2368a970d06 0x1b1449186610de9) (w 0x139c53f8a1f124a 0x10448389a5124e 0x2db64948625143f 0x1692501ca030ded))) (q (q (w 0x1be4350855d08c2 0x19043328b4c96e3 0x52c501891b16e2 0x2db4492824506d6) (w 0x139c4948a1f0c2e 0x104483881d10ae 0x287e4d2892714fe 0x78a5b6c5810ded)) (q (w 0x13c0bd80c7171e 0xb7c0b1825310fe 0x215c3f2836506d6 0x2e243424b71903a) (w 0x2dc41188b8315d6 0x287c48f8b6d1236 0x1045b388ab0506 0x193c46289a5124e)))) (q (q (q (w 0x27c4e84a1f94fe 0x1dd43e187331252 0x1a1c104877f0476 0x21543f1846d0d06) (w 0x12c2399c87f067a 0x1bdc075855d07ae 0x2d321ebc3690296 0x94c0bd81e70bce)) (q (w 0x67419483d705be 0x31c13282670456 0x24941228a031236 0x71442a881b0e66) (w 0x1f94027833d0596 0x29fc575881d10ae 0x22ac32788c504f6 0xaf443f84ed056a))) (q (q (w 0x104483892b143e 0x246a194c9a5124e 0xca448f8b6d15fe 0x287c15e887f09da) (w 0x26944938041120e 0x24ac53f864f118a 0x1cf4036404196ae 0x18d431b80688653)) (q (w 0x13b6095836687af 0x41a327c6090a4d 0xa044dd47338096 0x1041978b488e7b) (w 0x1f8e208845e8083 0x21fe208866d0c19 0x1832020c0411251 0x58c28a49a58822))))) (q (q (q (q (w 0x184a4e8c5b90b66 0x10442914a038822 0x29fe0258104943f 0x4ec2ad80670629) (w 0x564148834695d7 0x2d2626d8ab095ff 0x2d360c7819303f9 0xc3a5b3c4f70975)) (q (w 0x10a4574430f805a 0x2dc60148b7e95d3 0x6520cbc02b032d 0xac0cc41958056) (w 0xe76016839c8333 0xe6a1cbc02d072d 0xf40df439b805a 0x70e01e81c2837f))) (q (q (w 0x66a0b4c08102d1 0xec06e419b8056 0x6f601e81bc81bb 0x36a0e0c03d0381) (w 0xec06c40db8076 0x35e01d80d681b3 0x59a4e7c03f139d 0xe402741678102)) (q (w 0x13601c804c809f 0x5920b5c08102d5 0x20c12541658102 0x91e04182468497) (w 0x2ea124c0830491 0xa405c40bb8052 0x121e04284868173 0x1222242c0850909)))) (q (q (q (w 0xe40284489810a 0xe66016839880a3 0xf321e4c03f0791 0xfc1e543cd807e) (w 0xf1e01f83c68797 0x28fa1e7c03f079d 0x17ac5224a3f805a 0x2dce1098b78948b)) (q (w 0x122053c021014d 0x1f42384049803e 0x11ce03e847288e3 0x11a022c01f0089) (w 0x1f42374047803e 0xe3e012838e88df 0xeba1d8c0370761 0xd40d943af806e))) (q (q (w 0x6be01a81ae8367 0x62a0d8c0350361 0x1ec11d418b8046 0x2a601080a88477) (w 0x56a0aec07902b9 0x1ec11e415b80f2 0x33601980cc847b 0x29f2527c27b149d)) (q (w 0xb0c5b14a7d8586 0x2dde32189b296c7 0x29020a9c29102a5 0xd44c04a41807e) (w 0x26fe01989be9303 0x1a5a2c4d71689 0x1c9400347238e46 0x1c9639b8056800f))))))) (q (q (q (q (q (q (w 0x15a39ac73500ad 0x1d0c03640578e76 0x1b63a2806c8e6f 0x1d2a39dc7c10ecd) (w 0x1f0c3b047438f86 0x1d2e3e187708e8b 0x1e7a3b0c7c30f29 0x1efc39647678f86)) (q (w 0x1d363df874c8e5b 0x1c8a3b1c7bf0ec5 0x1ee439747238f7e 0x1e3dc80068e5f) (w 0x1cda392c7b90e49 0x1eac03647378f72 0x1dbe3c0876e80db 0x1de23b2c7810ec9))) (q (q (w 0x1e0402b47718f02 0xee01d801a80af 0x6a038c0710035 0xbc00d47798f8a) (w 0xe601c801a805f 0x6a01ec03d0035 0x201400d403f807e 0x1e56403801a8f03)) (q (w 0x6a3cfc8250035 0x202c00d47ab902a 0x1efe414801a8f73 0x6a3e0c8090035) (w 0x206400d47c3901e 0x2016416801a8f8b 0x6a403c8390035 0x209c00d48099062)))) (q (q (q (w 0x203e41a801a9017 0x6a408c8110035 0x207400d4815902e 0x2066410801a902f) (w 0x1ca00dc82f0035 0x44039400f801e 0x4e00980728023 0x122039c7c900e5)) (q (w 0xc402240498062 0xc60188046808b 0x112023c0770091 0x1dc018404580ee) (w 0x126013804e8063 0x142026c0270099 0xac5b9404f804e 0x1de600e877880a3))) (q (q (w 0xe2017c7c7005d 0x1f343c04039804e 0x1e563e787948f03 0x1e7a039c7cf00e5) (w 0x1f743d5479f8fda 0x1ee63e987b88f57 0x1f023dfc7f10f7d 0x1f5c3e147c18fa2)) (q (w 0x1f163f087c48f87 0x201a3e4c7f51009 0x1fe440447cf9002 0x20163f7880a8fdb) (w 0x20423fec7fd101d 0x1f7c40a48078fb2 0x202e3f288169013 0x6a407c7e91031))))) (q (q (q (q (w 0x132c529401b8fee 0x20560c285c29023 0x205e18c8285136d 0x20660ac829b0695) (w 0x207630682170c29 0x2b6a410c41306f5 0x20740344825851e 0x275a413c51b0aa2)) (q (w 0x207431f4829830e 0xf42f0482d8c1a 0x19408c482f807e 0x22b426988b89063) (w 0x134c40748359162 0x8443074839900a 0x238210dc2490436 0x2dce36389d78d92))) (q (q (w 0x209a5bcc0d504e5 0x228a413c5570a9e 0x1fc0274b7d9052 0x2dfe1ca83f4809f) (w 0x1b245c1c6c311dd 0x1a34349860c9713 0x2e3e03885909717 0x22844ad8a8911ad)) (q (w 0x2e4e02183de9723 0x187c4ae4b9588da 0x187c2e04b978c4a 0x2e6e30f89629733) (w 0x1b144a04b9d8b82 0x11641e74b9f8d8e 0xfc01d84c09743 0x116422a837a9747)))) (q (q (q (w 0x1b2436288e6974b 0x2ea62f285d6974f 0x115430a881d03f5 0x2eb61eb860c9757) (w 0x21e25d7c61f119d 0x21ea43cc28d0516 0x21e643c888f0542 0x1f22258c0c70961)) (q (w 0x1b144994bb18d8a 0x11ac232873e9767 0x2ede0fc8b5a976b 0x2ee6227845907f5) (w 0x25225ddc58b0025 0x2ef64aa893b0abe 0x15862b085651259 0x158449e856d125d))) (q (q (w 0xb844124561977a 0x2234141888e8adb 0xa2c14b88a2904b 0xa5c4534825904a) (w 0xa4c4464bbd9126 0x2afa5decbbd053a 0x157c48d4bbf8146 0xe342474bc1923a)) (q (w 0x20525e2c5371787 0x443cf4bc78c46 0x217e42f8013001e 0x2f2603e80790b49) (w 0x1cc25e5c46d07bd 0x1d3439a4bcd884a 0x2f46003874e979f 0xd125e9c7490151)))))) (q (q (q (q (q (w 0x241a5eac239051e 0x24325ebc4c909a2 0x2f5e5eb891f0996 0x2f664ae846d1221) (w 0x9ca5edc2390d0d 0x119c2cf4bdd81a6 0x167a5f0c52f17bf 0x6844bf4be388c2)) (q (w 0x34c25f4be5834a 0x18cc02b87b297cf 0x2fa62708a548f67 0x2fae29d85371345) (w 0x1a0a5f6c65f0bad 0x9525f7c62708d6 0x5441a34bf1814a 0x2fd60fa860e97e7))) (q (q (w 0x123a5fbc38b0b8d 0x27424843818702 0x2fac1c0872317f3 0xca43a0897d0e62) (w 0x8b40e54bfb89be 0x1ec0e84bfd8452 0xb8457f4bff80ee 0x300e2b689049803)) (q (w 0x2efa602c0310399 0x32438d4295852a 0x30260bb81fa980f 0x25ba605cbeb17d1) (w 0xe0438f4c0d8d9e 0x28404c8c0f8e62 0xca44be8beb0922 0x17945054c1189be)))) (q (q (q (w 0x1cc404d871e9827 0x1244247838d070a 0x137c194897d17d6 0xca4607897c982b) (w 0x305e22284aa981f 0x2b6a60cc4ff17cd 0xb2c5c44c1b852e 0x118c2d24c1d981a)) (q (w 0x308604484ac983f 0x1fb25efc53d17bd 0x443dc4c238022 0x151439287a0984b) (w 0x5242b1897c8f43 0x5140a080ea984f 0x118c1d183de9853 0x14c629c85309857))) (q (q (w 0x1f0a616c4d31275 0x210c00780130022 0x30c60ac8346985f 0x107c39f4c3385ca) (w 0x30de3188814986b 0x29ca61cc095157d 0x23c05c42e785ce 0x10742d040b9825a)) (q (w 0x1cdc3ae4a738b4a 0x289a61dc15b0ebb 0x18743414c3d833a 0x48c2d24c3f88d2) (w 0x2b76268846d15ba 0x14ec620c0a50921 0x31163a680a89887 0x311e1ba83e5072d))))) (q (q (q (q (w 0x2562624c6290d09 0x1f45da4c4b9432 0x1d763ae815c989b 0x313e0ab81270b41) (w 0x1a0a628c3a10955 0x169a629c46b0846 0x1cd262ac59f0286 0xba460d4c578e5a)) (q (w 0x316e40a89a298b3 0x31761bb8429072d 0x2f9a62fc1a10b9d 0x8b40e74c6189fa) (w 0x267c3984c638452 0x15c3ce499f84ae 0x16ea632c46f0f3b 0x16f2633c081010a))) (q (q (w 0x319c04080850aae 0x16f60c38bfe8aaf 0x2040428a090b71 0x1f403d868697ff) (w 0x19fe33f81ca98cf 0x1c8a634c1871609 0x90c3504c6b813a 0x44009803a98db)) (q (w 0x31c602583f898df 0x12ba639c09704a9 0x8ac13343a18742 0x14e42484c7584ca) (w 0x31e6275809918ef 0x31ee2c586710df5 0x1a24cbc181132d 0x1494294813b0856)))) (q (q (q (w 0x44007880498fb 0x26b44714c7f90c6 0xccc16b4c818d92 0x31d418f83289907) (w 0x85416e4c8584ca 0x133c52a4c8785b2 0x322e1ba83ce9913 0x32361d583ad12fd)) (q (w 0x170a647c5ef07f9 0xbc436e4c918312 0x11542934c938c62 0x325e2648ab0992b) (w 0x266264cc6250035 0x29464dc38d070a 0x123c5fc81890302 0xcbc38086f6993b))) (q (q (w 0x328633586f4993f 0x132452a4ca3862e 0x32962678ab094ab 0x2b6a653c6c90ff9) (w 0x14e43f74ca985de 0x32b656387b89957 0x1ff2657cb890ff9 0x52c07e4cb18d86)) (q (w 0x15745594cb3817a 0x304e60987f0996b 0x98a65bc48d04ad 0x3fc3e84cb98642) (w 0x9c26380e51977 0x3960a580bd0052 0x1ff465ec6c70f3d 0x24005800d197f))))))))) (q (q (q (q (q (q (q (q (w 0x330e36387fc9983 0x1bda662c46d0b4d 0xcbc3838cc78afa 0x8d411786849993) (w 0x333609284909997 0x4842484ccf8252 0x334666783470246 0x334e20d841d091d)) (q (w 0x287266ac4cd0921 0xa645254a1d8c9a 0x336627980d699af 0x2c00486c50ff9) (w 0x1cc33787f5001a 0x1c943bd82f88feb 0xcbc65387dc99b7 0x2c004800d0df6))) (q (q (w 0x337606584ac8fbb 0x16da66fc3ad0b99 0x1fd43ee4ce1869e 0x1fd60c081708fbb) (w 0x1ca671c5210c29 0x1f746608ce58b12 0x33064df84ac8fbb 0x1dea673cad90fc9)) (q (w 0xbee17d8ce98e4a 0x3400580090ff9 0xe2420e83da99d7 0x33b621d8072883b) (w 0x2004675c6c319d5 0x17823eec7dd19df 0x6f42f04cf188a6 0x1c2c2f786c099e7)))) (q (q (q (w 0x1f6413e8a4a99eb 0x2c00687fd05de 0x1f943ee87df0012 0xbbc5254cf78d4e) (w 0x33e64dd87e89497 0x124260fc563183d 0x33ee051853909c2 0x1b742d3843f1869)) (q (w 0x1f343e3801d157a 0x25f261ac15909d6 0x30d429e89a319da 0x2bfc53d831d063e) (w 0x74177809f04a6 0x56413e87cd0f8e 0x1fb43ec87dd0fbe 0x34005800919ee))) (q (q (w 0x3400580090ffa 0x2c0048cc2986b 0x5bc4cc4cc3801a 0x99c1d0862f19db) (w 0x324c1298c73013e 0x1f843f480c70dba 0xbbc263850109de 0x1e7c2a487fd094a)) (q (w 0xb4014801d1986 0x1f7c13e87cd0f8e 0x2c00487d90fba 0x339c61a87ef001a) (w 0x2c0068cf70fda 0x13bc2524cc38012 0x1072673c02d0052 0x1c8c4be87350746))))) (q (q (q (q (w 0x1f840c483a10e3e 0xa400e84a50a02 0x1fa43e687c7005a 0xc7c0b7852b19ce) (w 0x27c1328c7504ce 0x31c1778c7304a6 0x292c4058ce70fd2 0x1f743ef827d0ffa)) (q (w 0x14ac004800d0016 0x1f6461a87ef1986 0x202c67387e909b6 0x330c29587fd1496) (w 0x33dc3f68c350fde 0x9f4006800b0012 0x10763ec87dd0fbe 0x30d601680290949))) (q (q (w 0x1ff461a85491979 0x3400580090a06 0x934356841d0fa2 0x32f600480dc986b) (w 0x330e039866f03f9 0x29be13e831914dd 0x2fc2673c7030de5 0x9f453b4bf185da)) (q (w 0x33de0fe82da94ef 0xb6467ec57d0235 0xc5c18c87ab0dee 0x17c006800b0012) (w 0x33fe3ee87df0fb2 0x1bcc680c66f00e5 0x1b1c3e4879f0afa 0x2c00487fd0d8a)))) (q (q (q (w 0x33ac40086ff001a 0x160c0394c35986a 0x340e3b581b099d7 0x1eac16b8cc30df5) (w 0x2c00483170632 0x1f7c3ec8061001a 0x19c40394cc38fba 0x341e13e82649a0b)) (q (w 0xa40138af501fd 0x10743e887d904fa 0x1d42684c7dd0fbe 0x123c06683871346) (w 0x9941a3820d02a2 0x2fe436e825317e2 0x13cc3f087e50a72 0x330c68484c709fa))) (q (q (w 0x243fe831505de 0x184006800b003a 0x1f7c13e824d0f9a 0x1fbc20e87d10fb2) (w 0x30d402f8169094e 0x162c03940cd8fba 0x179c2ec40cd819a 0x3360668cee870f)) (q (w 0x1c623a8c16901fd 0x246534cc38cc2 0x30aa653c00d0016 0xca43978c2b808a) (w 0x1dfc05487490e9e 0x1f343e38255068a 0x9940648a77083a 0x9f461a87ef09a6)))))) (q (q (q (q (q (w 0x1fa43ec87dd0fbe 0xbbc3fe472f819a 0x2c004872f0e93 0x1f743ef848b001a) (w 0xbb40ab83468e5f 0x34260b480fc99df 0x33bc39781c5058a 0xa40138265017a)) (q (w 0x10743e8824d00be 0x1fb43ee87df04fa 0x1fbc006800b0012 0x1c62397c7d9186a) (w 0x157437b86fb0cca 0x99c0d387f1095a 0x134c3ee87df04fa 0x1fa461a87ef0fda))) (q (q (w 0x1cbc18b87d9019a 0x342e004800d0016 0x342c684c0bd1a11 0x1f4402f8029004e) (w 0x7141628c35083a 0x8f2685c24d0fba 0x9541a58127198a 0x952662c05305da)) (q (w 0x33140548d0d8e92 0x122c006800b0012 0x2a412a4d0f8e86 0x343a688c1570682) (w 0x1d0c6888c1f16a2 0x2d4624587cd0f8e 0x2d443958c2b12f9 0x2d4626987cd0f8e)))) (q (q (q (w 0x158c1d38d030e81 0x32413384ad095e 0xc746858b510002 0x1f1c28287e10e5e) (w 0x29dc20e87d10f9a 0x243f684d304fa 0x30d43f7800d0016 0x1f743ef80cd0fd2)) (q (w 0x2740454b518fb2 0xbac53d8252983f 0x1f3400e859717d6 0xdc44c083b09857) (w 0x1e3c60f8c2b091e 0x158c3aa8741021e 0x12b4257855f184e 0x1f343e3801d04ce))) (q (q (w 0x1fbc2698bf114ee 0x9f406687e9186a 0x1d563ee87df0fb2 0x17443f88d050df5) (w 0x30ae18b855d0952 0x11842cf85390ff9 0x2c00485ed07ee 0x1fbc0168027001a)) (q (w 0x196c30287f49a07 0xbac0f846058cf6 0x190c0c0825302e2 0x1eec2e786050036) (w 0xeb44be806d0e96 0xe7c68187bf191a 0x3241308c2b0956 0x1f343e3801d0eaa))))) (q (q (q (q (w 0x1f9453b8ca70dbe 0x2c00487ed09a6 0x9f43f487ef001a 0xf443ee87df0fb2) (w 0x33461a8b510a22 0x7c6102834482e3 0x6c2175c2eb04a6 0x12ac64683a9150a)) (q (w 0x1f1c00e8bfb0ac6 0x94a1d4c4d30f9a 0xbac1d4816f0e92 0x5c413282630192) (w 0x2d443f28bf114ee 0x3400580090fda 0x3343f48c350fde 0x1f743ef87d904fa))) (q (q (w 0x1d241a241718fa6 0x9f40b8831d0efe 0x2c00487dd0fbe 0x2aca0b8c7d9001a) (w 0x9c2b18b411966 0x167a1d4c4d30052 0x334c13182671856 0x2fec5f589a3033e)) (q (w 0x1f343e3801d12fa 0x134c0c18bf114ee 0x3343f48c350fde 0x1f743ef87d904fa) (w 0xc740d182628c0b 0x71416283a90c0a 0x9345a887e502e2 0x1f7c13e841d0fa2)))) (q (q (q (w 0x2c00487ed0fba 0x1fa461a87ef001a 0x1d420b8c7d9019a 0xa40138265017a) (w 0x1f743ef827d00be 0x1f6461a841d0fa2 0x18160668cbc8753 0xa401381710ea2)) (q (w 0x10743e887dd00be 0x17c0b44171986a 0x3fc35d80fc8e93 0x1f4401480270c0a) (w 0x30d40b88749083a 0x11b434341718fba 0x1cbe39785108c0b 0x1ba413185cb0955))) (q (q (w 0xb140f385ed0f7e 0x2c004802b0a1e 0x9f41268027001a 0x1f64190841d0fa2) (w 0x20042b287dd0fbe 0x1fa461a87ef02e2 0x1cba3a4c4c7019a 0x200419080cd186a)) (q (w 0x1f743ef87d902e2 0x1904374472f8fc2 0xc8413e8a248e97 0x20043ee87df0fb2) (w 0x1d2c2ec475182e2 0x1ee413181a70fe2 0x2c00482c30d7e 0x10743e8827d001a))))))) (q (q (q (q (q (q (w 0x1f743ef87d90642 0x1fbc0b888010aca 0x1d4406687e9186a 0x1fc40ef85da8d7f) (w 0x1cbc1cf85cb0e92 0x1ba413186410956 0x9343a886bf058a 0x1f7c3ec832104fa)) (q (w 0x5c440085650fba 0x3343f48c350fde 0x342413240cd898e 0x9f402f8029004e) (w 0xc8461a841d0fa2 0x1f7c3ec81711002 0xea2066c0cd0fba 0x1f7c0b888010642))) (q (q (w 0x33606687d90fba 0x1e7a0b8c5350921 0x3844078171140e 0x39407f87c1018e) (w 0x3400580090296 0x39605e8029004e 0x67c0e38c9b0b89 0x3243e882bb0f72)) (q (w 0x1e7c50387e9018e 0xbcc178825d0d8e 0x3941a3834905be 0x1f1c014801d0056) (w 0x98c3ee87df0f9a 0x1ff43ec8265017a 0x1f94004800b001a 0x39606687d70d56)))) (q (q (q (w 0x12441c68bcf014d 0x31c0648cd1167e 0x1f7c3ec87cd003a 0x32ea0b8c0cd0fba) (w 0x12fc2ae8169157a 0x137c6498171101e 0x1f9407287ef0a72 0x2c00486ab0ffa)) (q (w 0x17c0148027001a 0x3343eb87dd0fbe 0x3963ec8265017a 0x3941d4c6a90ff1) (w 0x1f5a072c0cd0fae 0xea220ec0cd0d52 0x1f743ef87d90512 0x3941d4c0cd0fae))) (q (q (w 0x33ac68086fa81cb 0x190467e86fa8bb7 0xb7c19f82d90d0a 0xc84400831700be) (w 0x1f743ef83190f56 0x24006800b0fb2 0x1b142ed87c88d7f 0x3400583170ffa)) (q (w 0x39419088010012 0x1cbe3ee87df0fb2 0x16ac37b83411501 0xc5c3ef801b0e32) (w 0x2c00687fd0fde 0x161c06e47498012 0x1f4436380ff0f3e 0x9c2ae8169157a))))) (q (q (q (q (w 0xc84400805f0052 0x1f743ef87d901ca 0x1aac3f287fd0a72 0x1aa43f6872f0fde) (w 0x2c00480cd0fae 0x19845d8405f801a 0x137c3a4805f0df6 0x1ff43f687e50a72)) (q (w 0x3343eb86a90d56 0x3941908801062e 0x2c3ec87dd0fbe 0x1cbc3f78009001a) (w 0x198467286fa80bf 0x1b1c3fb87c90f3e 0x2c00485ab0d8a 0x9a2072c2df001a))) (q (q (w 0x16aa397c7c1018e 0x1f945d885db1956 0xc8440083170d56 0x1f6406687d70ffa) (w 0x2c00487dd0fbe 0x148430645db801a 0x1b1c30b82d90f3e 0xc5c29c86dd01ca)) (q (w 0x2418c87ab0ffa 0x1fdc330800d0016 0x1f6419088010bb6 0x3963f787dd0fbe) (w 0x1f5c07286ab1015 0x24006800b019a 0x198437a86fb0e06 0x1f641908801062e)))) (q (q (q (w 0x176c3fb87dd0fbe 0x2c00487fd1762 0x1c0c67f40e5801a 0x1f7c3ec83211002) (w 0x176e07282df0fba 0x157437d866103f9 0x176c3f785390b42 0x17c26387fd00c2)) (q (w 0x200418b82d70682 0x1f7c18c87ab0642 0x3400587d90fba 0xb7c35587e50012) (w 0x18606687d701ca 0x1afc3448bb50fdd 0xcfc030801b0c4a 0x1ff407282f305e2))) (q (q (w 0x1f1c00e831d063e 0x1f743ef87d90f9a 0x186006800b0012 0xe141c6808919d9) (w 0x1704248826504c6 0x16ac64982f30b86 0x1aac3f285390c4a 0x1f5c3e687c7003a)) (q (w 0x131c03083a9019a 0x1f743ef87d900be 0x3400580090ffa 0x3455587fc81cb) (w 0x1f021a0c0090016 0x140c27785db99f2 0x1841d483411016 0x1f6402f80e50fde)))))) (q (q (q (q (q (w 0xd06006800b0012 0x1f1427a850b0bb5 0xea407287ef0682 0x34005800900be) (w 0x12ba072c0610fb2 0xb2406385f3154a 0x142c24187e90f82 0x1f74016802709ea)) (q (w 0x1f6420e805f098e 0x3412e80e50fee 0xa401580090016 0x1f82014c0cd0fae) (w 0x14e43f780291492 0xb7c3fe86ab0fca 0x2c00680cd0fae 0x304c407402d8012))) (q (q (w 0x1fbc39181710356 0x22433080290e6a 0x1f243e28385071a 0x123c13282631002) (w 0x1b0c3628a490922 0x1f343e3801d005a 0xea407287f700c2 0x1f943ec805f098e)) (q (w 0x1ff417882f30d56 0x3406687d705be 0x1f743ef80090016 0x169c21f84708053) (w 0x5c60ac8abd005b 0x343fe86d90051 0x17a014c0090016 0x1aac3eb4341963a)))) (q (q (q (w 0x18413145db819a 0x202a35fc7d90752 0x2c00483410bb6 0x10f42394341801a) (w 0xe2c1f083dd0b3a 0x176c11e87e50392 0x1e6c3ba80e5044a 0x8241a381231346)) (q (w 0x17c2638029068a 0xea43ee87df00c2 0x1f341a08425003a 0xea403087d904c6) (w 0x1f940e38bf68393 0x268c3ba85db047a 0x1f3400e83410246 0x1afc112834701ca))) (q (q (w 0x18401483450392 0xd061d487dd0fbe 0x1841a282050b85 0x7241d487dd0fbe) (w 0x2a341a043e18052 0x79a0e4c1c907c2 0xd06013802b0be6 0x6741a08b4f0f71)) (q (w 0x8c407287f70d7e 0x1f7c0308029068a 0x7243e283a90fba 0xf8600680090016) (w 0x1843ee8cd10fbd 0x11ce02f84c70752 0x3243e884fd101d 0x17c1d48265017e))))) (q (q (q (q (w 0x1f64006800b0012 0x5643f746bf80c2 0x2427e84f50f82 0x1f743ef800d0016) (w 0x2f34607474980be 0x12bc221819f0652 0x31c0a68b4904d2 0x1f7c3e687c7003a)) (q (w 0x17c26383a90fba 0x2c004841d0fda 0x53603087d9001a 0xe140e6819f0e45) (w 0xc405384930b7e 0x1f1c00e872d0e9a 0x1f94239814d019a 0x1fa43dc82330bb6))) (q (q (w 0x7243e286bf0e92 0xd1c1f083450412 0x1f743ef80610052 0x1f6402f84c70752) (w 0x1076006800b0012 0x158c20f84250b3d 0x54420e87410e6a 0x5343e8850b0fde)) (q (w 0x176c11987e508e6 0x1f343e3801d0f72 0x1afc1a283e10412 0x7243e287490fd2) (w 0x17c2638029068e 0x184006800b0012 0x763ee87df0752 0x7b40ce82bb0e5d)))) (q (q (q (w 0x1fa400e85f30682 0x8c40e487c50e92 0xac0148345068e 0x1f5c3ee87df004e) (w 0x1843ec83a9019a 0x2c00480e50fee 0xa94138401d801a 0xa61128344804f)) (q (w 0xa2015c16f04a5 0xcc437a40298456 0xaac06c405f8e0a 0xccc37d406184f2) (w 0x34c27c8a06819b 0x5360698a1281cb 0x72637d868d0ded 0x8ce33785890df5))) (q (q (w 0x148c1a0c45d0c19 0x1ce11980728753 0xf8620886630c19 0x12b220ec539091d) (w 0x54439f44738abe 0x1afe29c8b3e8bb7 0xfda397c6d7091d 0x36413a474988c2)) (q (w 0x1d460fd860e8e97 0x339a3aac1190a49 0x15bc25647c78afa 0xbbc129456f818a) (w 0x1a3e34786f28f9b 0x1ca3e8c3c90989 0x20043cf87ab0666 0x2436186c70d92)))))))) (q (q (q (q (q (q (q (w 0x1f2400e800d0016 0x3400580090d8a 0x24006800b0ffa 0x2e17a82528013) (w 0xfd2006c44108dd 0x17c4360401d8b5a 0x16b6154827680e7 0x26623e9c18104ad)) (q (w 0x170c3ebc18502fa 0x12b40a180e68fb3 0x2ff42e747dd818a 0x8244d147df834a) (w 0x1f865f2897d0396 0x1f9625784430959 0x1f5c3ec87df0fc1 0xe341c289968fb3))) (q (q (w 0x1fa617786dc8fc3 0x1ba23f7c5650b3d 0x17823f8c573064a 0xa0c12947f58cd6) (w 0x1fe614f8c308fef 0x26c2400c50501fd 0x2403449978012 0xf5e00483d680d3)) (q (w 0x20ba4d8c00916b5 0x2401f482f8012 0x2a060048ba2807f 0x1c201ec0090079) (w 0x2401d40718012 0x209e00488268077 0x2e3a542c0091759 0x245db4aa58012)))) (q (q (q (w 0x2d3e0048c6e963b 0x12aa004c00918f9 0x6240054b5186e2 0x2d6e11b873e8017) (w 0x228c45388171149 0x16825c7c88d1166 0x1fba5d1c1570a76 0x98a3f7c46b0a6e)) (q (w 0x3c3e04bad84fa 0x2ed641e80110026 0x14925dbc4c91745 0x2fc43f04bcd992a) (w 0x1fa45fc82530e5e 0xfa397c29305de 0x17642eb83b70376 0x9401185c6979f))) (q (q (w 0x2fde2f3863e97cb 0x240c4768b3d11a9 0x3c0098806967b 0x2a325fdc8470022) (w 0x14042d94a8d8c5e 0x4ac08d4bfd8906 0x10dc09d80689827 0x30c636188d69857)) (q (w 0x1ef226cc4d914a5 0xc1c0344c358e4e 0x7e43094c6f860a 0x32560df827498fb) (w 0x2aa264ec5391939 0x1b942ba4ca789c6 0x5f43948c049957 0xe9c1178c8d0652))))) (q (q (q (q (w 0x31c13181450b9e 0x1a720bec2670192 0x74c1b1469d848a 0xb640bb812b032a) (w 0xa8c12e827105ae 0x2622602c063065a 0x30161968c05025a 0x18ee04180810c75)) (q (w 0x322e1fd8c8b07f9 0x217a659c6cd10bd 0x23406e4cbb8a46 0x7aa65ec107020a) (w 0x20c03f81b9055e 0x33ae1cf8bec99cb 0x33b6040807f1979 0x2540f38b6b01fd))) (q (q (w 0x1fc3fb825502f6 0x21ca5b5c0830102 0x213c5b58cf985de 0x1bc15d82bd185e) (w 0x129c12f8ced04f6 0x33f62e484a096d7 0x2442ae852510bd 0x2f406e84ad08e6)) (q (w 0x14e4248809501fe 0x129c040807f00de 0x17442b855b09a6 0x1aac439886300b2) (w 0x15f4363885e99ff 0x1bc67e85b51a03 0x2b2443b80850102 0xcf4162887319fe)))) (q (q (q (w 0x129c12f8ced16d6 0x186c4354b6b8d5e 0x186e320866b0d0a 0xc4a4dac9b50379) (w 0x2ffa67ec36b065e 0x296a5ffc85b0b02 0x21aa52dc0830102 0x20c5814cff8cc2)) (q (w 0x45c2934b03810a 0x15742af8cba9a07 0x218c2be885e9977 0x341603785390a6a) (w 0x11c2684c79b08e1 0x342e090879d8f3a 0x952680c06f1a01 0xbdc1294d0f85de))) (q (q (w 0x344e08b82da9a23 0x345613c81d704e5 0x1e5268bc2090689 0x53c0754d19810e) (w 0x61c6174d1b8186 0x32ce2bc8cb29a3b 0x148a68fc04701d9 0xc844dd4d218826)) (q (w 0x10fc22386829a47 0x21cc5ff8acc9a4b 0x16d4594886c97ff 0x217c43b85790e06) (w 0x20403786c70d86 0x282442d8873010a 0xccc55a4b2997fe 0x17e41fb4ab5862e)))))) (q (q (q (q (q (w 0xe9c1388853054a 0x173c2e6819d073e 0x1bec320866b10ce 0x32aa5ffc08500fe) (w 0x1f940a487478e8e 0x31c5588c751376 0x2ad45ff88471957 0x292c421848f06fa)) (q (w 0x1bfc427886f053e 0x21ac381857d0e0e 0x1b2436288771096 0x1bc58b885f0d86) (w 0x21cc2c9880300ea 0x292e594883d099e 0x2c5e40180751955 0x1a14341823718c9))) (q (q (w 0x1904335886713be 0xa7c1e88ab50df6 0x16d4427886f0a2a 0x15f438386ff10da) (w 0x21dc425886b0e06 0x1b0c36486c50dae 0x21404080750f96 0x133c253848b0b26)) (q (w 0x150c2958b29107a 0x292c29a885f0a82 0x305a28ac06f10e6 0xaa45a34a4b888e) (w 0x1c9c3d68574956b 0xa1e1438d2297ff 0x2b2443b8d0110e5 0x1bdc1998b08982f)))) (q (q (q (w 0x2ac44238c1718cb 0x2ca441e84cf10e6 0x305e56488770a2a 0x164c437828d162d) (w 0x2ca441e84cf0a32 0x15745898c65108e 0x14545648877182e 0x15742dc8a3d10e6)) (q (w 0x14540428081182e 0x20c3328ae48a2b 0x34142dc4a3d810a 0x21cc04280810a56) (w 0x155c2858b1e95cb 0x3fa2abcae50a2a 0x12442578095017a 0x20403f84cd155a))) (q (q (w 0x28242c085b4955b 0x2826042808110b6 0x1bfc43784c7099a 0x2c5e2478ae58aae) (w 0x282642d84f91411 0x2ade28a8ab7162d 0xe7c2f081d70379 0x37433584af002a)) (q (w 0x1b1407f886b017a 0x2dac6768491012a 0x129c040807f04be 0x9b451384ae83af) (w 0x3fc083861b017a 0x1fc11c8491012a 0x9b60eb88470102 0x9b441f8a6319c9))))) (q (q (q (q (w 0x219a0ebc1d7108e 0xdf455b81d7155a 0x1c0c4368873162e 0x1bfc4378707109e) (w 0x155c28a8a0915ca 0x16d42858af683af 0x75c29580851a0a 0x1454381886d0102)) (q (w 0x1a120ebc55710e6 0x2d6a136c62d046e 0x23405d4515846a 0x1fc02c8107020a) (w 0x75c56645578102 0x152458941d790e6 0x2c4a30dc1d710ae 0x21404085b9159e))) (q (q (w 0x2b32316c61b10e6 0x18b4439884f0e0e 0x1b7c35387129413 0x289e31681d710ae) (w 0x2a3412a81270f41 0xbbc2d5800b0d8e 0x1bc3558c2f0526 0x215c2c980750f96)) (q (w 0x21bc4398a0903ae 0x21b451388770dfe 0x2826504833d0c5a 0x2b32513c7b50e61) (w 0x282431688730e06 0x95405b88428c5b 0x48c1a34a09812a 0x140468085b494c7)))) (q (q (q (w 0x75c42b862d10a6 0x21cc040861b010a 0x1c7452c41d79596 0x18b627984be8c37) (w 0x6c438ec16f0b85 0x2ab61bc83c894b3 0x16c3ca811703f5 0x540fc8118956f)) (q (w 0x7aa55bc059156e 0x20c03f81ed02e6 0xb945c3884a9597 0x82c2e14acd85be) (w 0x2b962648b60959f 0x2ada57bc41314b9 0x2b2c0cc4b138826 0x4a609489a2962f))) (q (q (w 0x149258fcac7107d 0x2be41324b139626 0x41408380bd1412 0x2be6041808100fe) (w 0x2f406389e110b5 0x28ce3328a329653 0xe7c1de84b110b5 0x19ac37d85e10aba)) (q (w 0x13ac582886b0963 0x28cc43681d710c6 0x2c325adcac910ee 0x12c452e4b61830e) (w 0xc5c353886f09d6 0x21dc0eb886304ca 0x19ac52e44b19592 0x21dc2f485d916d7))))))) (q (q (q (q (q (w 0x6140d84c179592 0x159c3a08c110ed6 0x1d43e58ab30fca 0x75c43184e11006) (w 0x18643424c6582de 0x20fc43581c71957 0x17842f686410cd6 0x319442d83bd0bba)) (q (w 0x215c60b886f16b6 0x31d413284b1062e 0x674519886d0b92 0x210a258cac910ee) (w 0x2ae6140828d1572 0xe7c1de84af10b5 0x12c655c84b096b7 0x21ac30c8a9b1609))) (q (q (w 0x17b4320866b107e 0x216c1de85dd0bc2 0x674519886d018e 0x12c62588ac910ee) (w 0x19043358cab10d5 0x213c41f85d90472 0x21b42d48a450bd2 0x2a6e56488771466)) (q (w 0x2b2443b8b6b0bc1 0x8e44f4883e982f 0x30040ac83491086 0xccc198884b109e) (w 0x2d6c05e8279062e 0x2a6c43784eb182e 0x2b2443b8a3310da 0x21bc30d81d710c6)))) (q (q (q (w 0x12c4423861b9536 0xcc45a344b1833a 0xa8414f883f109e 0x30cc43949e984f6) (w 0xccc198884b109e 0x6741528271062e 0x21dc4f481d710c6 0x30044254a9b9592)) (q (w 0x75c43183170666 0x56467c834696b7 0x171260bc1d710c6 0x29cc1ec87350312) (w 0x218c03a87cb0b4a 0x314c4d143d983ae 0xd2c53d83db047a 0x29a42238443087e))) (q (q (w 0x524195806d05c2 0x1dac3b9877d07b2 0x6cc3b4876d0e76 0x3ac0a98c170456) (w 0x5645ad8279017a 0x172440180750f96 0x75c43184e9033a 0x27a4258885304be)) (q (w 0x2a6c6178ac910ee 0x290a0a4c06f107e 0x52442781538662 0x20fc0ce8ac910ee) (w 0x212c17288728293 0x9e418b8333068e 0x6740ac80eb017a 0x27a40eb886309d2))))) (q (q (q (q (w 0x5240218ac910ee 0x21ca0d9c4b110a6 0x2bdc2ac42e19052 0x17fc2c385230bb2) (w 0x2cac382811b01b2 0x17452d8c8305b2 0x1724250805900de 0x2b2443b833104f2)) (q (w 0x21cc57e85c28657 0x212c195835913f2 0x12c435780df05c2 0x30bc0c381c513d2) (w 0x21dc19882710546 0x6cc427819d1592 0x21b20a4c14900de 0x17641cf85e31796))) (q (q (w 0x218c274819d0bc2 0x291441f804303ae 0x12c4429814910de 0x21b42368bda8367) (w 0x20fc0d986410cca 0x21bc2d48a45109e 0x214c56488770292 0x5260eb88630962)) (q (w 0x6ce23686190d05 0x1994335886d10d6 0x214c0eb88630c82 0xb8656488770962) (w 0x13a42f58b93107d 0xb842f0839f0bb2 0x12c4429846d033a 0xcae43681d710c6)))) (q (q (q (w 0xc5c3db8129068d 0x157469286fb0cba 0x56411b85a50b4e 0x75c43180750f96) (w 0x1a2443b86010b92 0xd6661a865c8253 0x30c07185a51a4a 0x75c431880300ea)) (q (w 0xd444ca81e281c7 0x16942ae86f30df6 0x17642ff808300fe 0xf6c1c48129109e) (w 0xe7c55c8683045a 0x67443b82e10bc2 0x211c436846d0656 0x12c442984e90292))) (q (q (w 0x4a656481d710c6 0xf66401807506b1 0x1c7c1038c731619 0x1c740d887691346) (w 0x1a24116812902aa 0x200c03a87cb0d06 0x17642ff81c50b92 0xe2c42b838906fe)) (q (w 0x211c55c832b07b6 0xb842f0839f0292 0x13a4436846d033a 0x12c442981d710c6) (w 0x253 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(4,8191340760960827867280),(5,68723235266605),(6,12396711969873451384904),(7,13825630352),(8,13825761424),(9,13826023568),(13,1080970574069645424),(14,557140423262763411513529344136),(19,855784546662424742),(20,292766964886396967),(21,270246767524896803),(22,6815166954715717609036165467930656),(23,106663500726279),(24,145140366901257),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(32,954869236425367636),(34,145138219417609),(35,145140367032329),(36,109961364504713),(38,92369178460297),(39,13423149193),(40,12080996517),(43,15089778950057228369924),(47,1148550412104114359),(48,64684652648380759041949842),(52,112161730035856),(54,14942214005766452543494),(56,113812473921682),(57,9445854494552153850025),(79,562980743303897113),(83,10182836931263069331474),(84,10182981046451145187346),(92,98966449619093),(93,954862087519248530),(102,1148548761762881719),(107,100065759912082),(108,117657945956498),(109,117659959230615),(110,117659959222418),(113,108513392140983420542543651254179008080575059797925897),(114,1013430327111508121),(148,72544220187003629735305241),(164,1040432128967630873),(166,7932969249239876427929),(169,1148524020133863590),(173,10625612834976808796184),(174,10625756950164884652056),(178,105563922071704),(179,123156108116120),(180,123158188531868),(181,123158188531864),(184,55830030271856397159729298600110858265),(190,140210792108084561404427785351983341289476),(193,292764765661798441),(197,10773132750418941878306),(202,94569275629730),(203,98967322140834),(204,98967590576290),(205,98967590600869),(215,10846928735012546469922),(216,10847144907794660253730),(217,508967238213836873),(222,100066833784994),(223,126455112851618),(224,126456052383911),(225,126456052375714),(228,1148550411768807614),(235,1843345),(247,211693924048470051),(248,2398355985748245979173),(269,1080994768224657576),(279,61026653888559),(281,1148547112294277310),(285,11215908654132681343016),(286,11216124826914795126824),(291,105564995944616),(292,131953275011240),(293,131954281685160),(310,563012083210788909),(323,572004985794387993),(330,46732801286169),(368,1076487314265661465),(371,265743167897444377),(373,292768064398073901),(381,2515206977083842388215272709423108),(390,105565801365684),(391,14228742341),(404,14351918195407746891782),(405,9187559539621249736729),(416,1062978719642673354),(428,2555858464789129534723152861593606),(430,3219781),(431,103913848504373),(448,414379549934592067),(451,1085498367583527078),(455,11953868503918762827842),(459,112163609419970),(460,116561655931074),(461,116561924366530),(462,116561924391109),(464,396364600863907862),(468,8707921669664318021834),(471,12027664488512367419458),(472,12027736546106405347394),(483,963883583378350274),(484,1035941177416278210),(485,1035945575462789314),(486,1035945575865450695),(487,1035945575865442498),(490,3579091739247060246597),(491,1085497818096042128),(492,359040696651732762544098885662),(496,1085497268340744399),(526,563003285641535556),(567,12396644407632502292552),(568,12396716465226540220488),(569,436899197540294678),(578,1008921229322191048),(579,1080987069898670284),(580,1080987069898653896),(592,14832246886),(600,1040442024572280857),(620,463922444504735769),(630,77378373754336014710841499),(650,18776927656597554358921924727409786884),(664,981901275388715101),(683,7969948304130679447697),(688,1144037465285902431),(694,35738087759913),(695,409875950441062425),(725,68727060791356),(726,7121298996997744017558),(728,633898146602654643770208157857),(734,30789882683409),(749,132042519879907102740454599138995672760324),(770,508967237542551600),(773,8389533764),(781,8523301086195369517081),(790,999917329071677590),(796,16108069098),(797,7121298999197774028945),(798,1153054011463368849),(807,8744815157811736830106),(831,34156250072220786166644772),(839,9445881516151059235025),(846,77380144857966264442167465),(863,563003285574426692),(909,14351864145614343290884),(910,7248076835),(911,14499438098204019703812),(912,1541621601013594069809542570573828),(913,14647012050793696116740),(914,14794631044877875544068),(915,15089787958356128956422),(918,3252489),(919,20771641833508919099024031002103169028),(920,14315015698961427202052),(921,65289410679062857581273236),(922,14610163604140780027908),(923,14794640053176776130566),(924,14942204997467551956996),(925,3186983),(926,391847256133115929),(927,1582216129875072045039775274549252),(928,14610172612439680614406),(929,3219733),(930,3219749),(931,1947346557761733500107889383178246),(932,8560194582591139020881),(933,7896035226495579521170),(934,3252501),(936,8781713157802905927842),(937,3186971),(938,8191345281054069194898),(942,1947304454500553425822304321011718),(944,3219787),(945,3252517),(946,3350821),(947,3219805),(951,3350823),(952,3350833),(956,106663500726277),(959,30790016966703),(960,106663500726289),(962,12628964172837243437454691235851796484),(963,3252549),(965,3187015),(967,3252551),(969,3187019),(970,106663500726417),(974,2271830445472209030954462866440196),(975,981891382267494490),(976,1947341606001797778061369811271684),(978,3187039),(981,873800593164091450),(985,2515296122368746694291070814126084),(986,3187055),(988,873790697559441448),(991,1035934577795940454),(992,873787398353469464),(993,873797294629208116),(994,900826588974825544),(995,1148550412104376539),(996,1053948976305422442),(998,562985691307745316),(999,1144020968852832382),(1000,69521425950597087592202390),(1001,30789882634260),(1003,1541626550355567458638367574507524),(1004,1148594558451811162241908863297452767048679428),(1006,3247018800928868474900),(1007,463901551099191332),(1008,1724175668055445663579429754945540),(1009,71939757236704607144108230),(1010,48384350740502),(1012,563009333223759925),(1014,1116999371088609400),(1015,38387564173822682861314125),(1016,572017631654584351),(1018,1148547113099509926),(1019,544968543952085028),(1020,4464548950739855573017),(1022,106663500726396),(1024,64382716206256697879199880),(1026,1008912980031717472),(1027,873798394140835894),(1028,873803891698974784),(1029,954869784503271508),(1031,963876983758012502),(1032,463922444504834121),(1034,7248125993),(1035,463906499706937385),(1036,3578961117264002490393),(1038,130857655943341),(1040,1058466322244468931),(1042,819754099503210553),(1043,8781708647608557986005),(1044,562982392772861993),(1046,1080994768224878794),(1047,1071983717927633042),(1048,112712425365650),(1050,9150593984536293089332),(1052,67707741978670179422249049),(1071,14631419994),(1084,819747501359702073),(1087,1062978720179642575),(1120,7084369445960928378933),(1208,1117015867253227609),(1209,864790092622274615),(1210,864791196093849657),(1211,1008923977697927257),(1212,1071986469458452675),(1213,84672260530197),(1214,14462598659850004201478),(1215,1582191371073917402547305542893572),(1216,2089281327771555914135819929124868),(1217,986402131136774339),(1218,986402131338100931),(1219,1040453574143418569),(1220,869299194237984922),(1221,1148538865957069002),(1222,1148547112361484495),(1223,2271830445472209030955562512285702),(1224,111063829340231),(1225,1067457577909444781),(1226,1351788),(1227,8781708628913437245584),(1228,1541626551262151142884897198227460),(1229,115708633757849303062952939926953771712516),(1230,1062978719374139562),(1231,947885127744362360206465014053145063809138692),(1232,62129588461606),(1233,14499483139698522718212),(1234,1071986469458632911),(1235,15033426016),(1236,15034171488),(1237,17047486560),(1238,15033917536),(1239,81919791005781),(1240,8781708629464334024848),(1241,60480052453449),(1242,7010609527556127654055),(1243,463904850238169129),(1244,1071985918763180234),(1245,391847256200241177),(1246,999920078253678739),(1247,2089303614319446410256819423412228),(1248,7584178244),(1249,8560262138234951237668),(1250,60480052191273),(1251,1067474072664383642),(1252,436899197540294726),(1253,1148554810352320734),(1254,1071985917487964323),(1255,16040648848),(1256,42540326459839134726127979785744875713),(1257,5704851492),(1258,247727119315271700),(1259,119859250700378),(1260,968391031363518614),(1261,12064521930267762491398),(1262,1044962121573015718),(1263,56630755123279),(1264,1040449725718405270),(1265,66524144902149),(1266,5),(1267,1148538315932745878),(1269,1013431976647631002),(1270,1058467972921188506),(1271,77380144655277889508679840),(1272,1148541614467752086),(1273,869299193969549462),(1274,1148524020402397338),(1275,5906276357),(1277,1058467972921286810),(1278,1058466323385409690),(1279,680095226685743174),(1280,8389533732),(1281,1062978719374237866),(1282,1148538865957134490),(1283,1013430327178879126),(1284,7859002108066604220472),(1285,1071984270166909129),(1286,1153061707843354831),(1287,1148521271623344282),(1288,1071984270166646953),(1289,869297544769233046),(1290,69826572509222),(1291,56630687899686),(1292,69826572509254),(1293,1148524020133961878),(1294,572019281593229374),(1295,1058467972988494031),(1296,999919527357014163),(1297,1148554810352296158),(1298,91813382127671),(1299,13540252447865626034180),(1300,3579082731499056455712),(1301,66526292647941),(1302,8191327264457946112150),(1303,8302007728900203421846),(1304,116556353429509),(1305,1148550411634417830),(1306,1071984270166843593),(1307,68010047216050380687458440),(1308,1153061707239137463),(1309,77380661380308926490812592),(1310,9445881520549642690705),(1311,121510263562434),(1312,1153061707239186576),(1313,869299193969451174),(1314,1121523313090568337),(1315,70126220802705891154796680),(1316,7248453705),(1317,61028801634383),(1318,15704662141),(1319,9445881463366983557173),(1320,12629004750030410413986684147301662724),(1321,463922444571959369),(1322,3579082729299831595033),(1323,109960894447701),(1324,10847171960179152715815),(1325,9445881489759759982737),(1326,1917073),(1327,1148540515224002646),(1328,46734143561769),(1329,3431387165774643134493),(1330,62129588314185),(1331,963850041159254038),(1333,11208081511),(1334,16040386663),(1335,292766415063523360),(1336,3579091737048506703897),(1338,391847256200241183),(1339,391848905400557599),(1340,391843957598109721),(1341,292764765124861984),(1342,9187383865151929393302),(1343,65289410679062857581273238),(1344,972895730032459922),(1345,132042519879907102740454599140095184388100),(1346,8892402629445491589264),(1347,7181344845),(1348,56629546901545),(1349,292766415130648598),(1350,8389238857),(1351,126453568880678),(1352,16039862310),(1353,77378373745326066475860128),(1354,8523224525001905701009),(1355,508966138030923824),(1356,508967238280945737),(1358,70730351788226115544473747),(1359,1121496923871953046),(1360,140754602934383),(1361,140754602025055),(1362,76775054691294352141205650),(1363,9445881488104787468361),(1364,50583441154121),(1365,68727060734025),(1366,1035941177617612999),(1367,508967238280683561),(1368,423386749323370521),(1369,544987237797502998),(1370,1040437629546848425),(1371,8670956109625988178065),(1372,79718418669593),(1373,83019436851287),(1374,4464548966684787482649),(1375,30789882683412),(1376,16711295028),(1377,7969930299079092404295),(1378,4169256925423215099912),(1379,4563836969),(1380,1187967),(1381,1044936279962443921),(1382,71031402399273935887147069),(1383,7248257069),(1384,1523857),(1385,60480052191267),(1386,3579091739248066535445),(1387,65289927318488113884897333),(1388,544986138151395353),(1389,32989107363881),(1390,4169401061505099178013),(1391,382836758209134617),(1392,1121523315238314129),(1393,1941572),(1394,572010484829167638),(1395,7248191529),(1396,128656686538949),(1397,8265136757100646998196),(1398,16040648807),(1399,4464621025928227291209),(1400,105007118999590),(1401,62129588461638),(1402,83017289105463),(1404,534854479392450716665668632631),(1405,76775645045663053291045066),(1406,131951127142509),(1407,3578961118364319522841),(1408,508966136890007593),(1409,9445881516145152860269),(1410,7584178212),(1411,1613932),(1412,12483436669),(1413,7583670308),(1414,14295375924),(1415,34155954870290006558810185),(1416,70730351788226115544768659),(1417,71032583247640519224156305),(1418,8191327264448214138935),(1419,70124486750210119517380753),(1420,463919145969852438),(1421,17115575208504905251154860534378053636),(1422,8781708629464333967504),(1423,92368708075573),(1424,34155954870290006558711876),(1425,4169428084752130842692),(1426,8892375605644878651501),(1427,77078171666487937311948987),(1428,69823325301023478493945879),(1429,855787295843999891),(1430,396363501822091334),(1431,1148520721598955670),(1432,68727060938832),(1433,1153061705090981983),(1434,136353267449976),(1435,53332488659017),(1436,13825794192),(1437,981894677178040405),(1438,7084387493899038818342),(1439,436899747228983364),(1440,436897548205678624),(1441,391853304453718041),(1442,4464575988282216226838),(1443,1040435979876753577),(1444,544987237797257241),(1445,17047388244),(1446,1053941830084010149),(1447,113259832295568),(1448,423386749323485251),(1449,1582186420220897410657437207363590),(1450,1013430327178879174),(1451,14228119636),(1452,60755311598650549368701076),(1454,7969898772228406386757),(1455,1703910595355922394420617379184644),(1456,117107719479333),(1457,1153058407294771353),(1458,1148539963521687590),(1459,1121520017173307590),(1460,9445854480807251869865),(1461,140203773452433),(1462,1153061707440644286),(1463,15705210964),(1464,116560313409685),(1465,14631256189),(1466,119860995530836),(1467,508965588677877833),(1468,968378385838825619),(1469,1148548761561784510),(1470,55012766183314555660582953),(1471,65289853509026811628535944),(1472,90713736282165),(1473,139650460000314),(1474,1117009268773986491),(1475,1058450378654703779),(1476,17047175293),(1477,1157557611157856458),(1478,9445854480257496055977),(1479,69520319015335080343437364),(1480,9371981917425580884038),(1482,34155733468820477919436825),(1483,131957099831405),(1484,8389484612),(1485,1144042956669296749),(1486,1144042956669296708),(1487,15705260157),(1488,1035950524204638402),(1489,3579091737048842248221),(1490,122609439637699),(1491,15704998013),(1492,1085498367583789254),(1493,8781708647607618191522),(1494,292768064330965030),(1495,1053942376752324662),(1496,1053948976305422461),(1497,128657222770774),(1498,13825671192),(1499,3579091736499086434333),(1500,8560293671679284551816),(1501,1148540514955976848),(1502,864790095776915513),(1503,382836758209175577),(1504,8043744303012364673108),(1505,50583441154125),(1506,53332220223565),(1507,7181017129),(1508,53332622901265),(1510,120960977592474),(1511,8781695141206379913362),(1512,10219793473103403728900),(1513,14315051718962084749330),(1514,4169256928723025174569),(1515,1008922878186037335),(1516,8855491107651666583633),(1518,968378385838825625),(1519,4612122919274195558473),(1520,3579091738698311114825),(1521,941305654743367768),(1522,884741),(1523,999917878961954969),(1524,436899747094503449),(1525,118780540864369113610452996),(1526,1085496718383702214),(1527,62129789739085),(1528,382841706212925469),(1529,3578961118364319547423),(1530,1071986469458256035),(1531,8744806156658789417129),(1532,414379549934395411),(1533,13825916982),(1534,77380144799411771899814089),(1535,2555821323262962247516906628186118),(1536,3578961118364252413977),(1537,9371810749846099763241),(1538,7121289991998452179101),(1539,963143647135820406458475921412),(1540,102266125508775),(1541,973050190465619758330006339588),(1542,17046667323),(1543,8404615763150392786267186635441152981788285517828),(1544,1349327128194097621254333777523392255937789956),(1545,119857573224594),(1546,164712784203381057282023166201585364680708),(1548,1121518367435841689),(1549,66524480446505),(1550,2080827),(1551,382835107129638931),(1552,423386749323091987),(1553,9150512908745602891896),(1554,7600932349064820949032),(1555,970574310756137012088499470342),(1556,3246910714537811582984),(1557,1067474620406661264),(1558,9371909829042063024217),(1559,13825900596),(1560,139650191564854),(1561,37782510824075525962006553),(1562,13540261456164526620678),(1563,8388976681),(1564,81917374799913),(1565,1582186419313723367543556622385158),(1566,130857386434599),(1567,508967238213673033),(1568,414379549934395421),(1569,436897548071247901),(1570,14647093112288856678418),(1571,128106796474565),(1572,62129789337645),(1573,1035897741606002758),(1574,2292152470062705267505270049783812),(1575,3579091737047499776021),(1576,423386749323518019),(1577,508967237542584389),(1578,436899747296051231),(1579,9777116656828877504516),(1580,563016477834649641),(1581,118780946616153351225737220),(1582,13624737989),(1583,60480052076579),(1584,999917328266616985),(1585,499930348118155272),(1587,7584202769),(1588,62129588052009),(1589,982950083301467676342885597188),(1590,77380144857966262831554733),(1591,918838240383246480),(1592,70125667436420724566597785),(1593,270246767524782099),(1594,30790016950294),(1595,563003285641535508),(1596,4612231007314318139411),(1597,1148544913002586302),(1598,1062978718233223331),(1599,123159128326240),(1600,15033409632),(1601,1148521271623344298),(1602,963140927015837300539846164486),(1603,104466155413658),(1604,414379000178581529),(1605,574473699433001613256558190728),(1606,17115575191167699038926681480905146372),(1607,75264524574546076341141640),(1608,7248191533),(1609,68725651284013),(1610,8486331036854419472534),(1611,3579091736499086352409),(1612,8855310942778535420013),(1613,1724175665335251888982071854546948),(1614,20771155045774003269568363997834559492),(1615,1148554809076883643),(1616,1153061708111863998),(1617,1153061708111863871),(1618,423386199433338905),(1619,66526628192329),(1620,562985691307745321),(1622,7158093394406944571445),(1623,1144020970463576210),(1624,106663500726399),(1625,1013432526134952063),(1626,1004369243196268566),(1627,3431477241615212781604),(1628,571992890562502694),(1629,8117495245012625776727),(1630,65289890294415920855195784),(1631,119859787874450),(1632,17115717210137279049449256822809690116),(1633,77682892866741631346016448),(1634,413799476850342867690615986915180691062813),(1635,1153061707440677054),(1636,1148541614736023739),(1637,4169450585156001128495),(1638,414379549934460957),(1639,48384216375325),(1640,3247009798679496687645),(1641,48384216539213),(1642,544986138285875220),(1643,544982288182976537),(1644,8006855319020033466514),(1645,1541621604640814286542195166150660),(1646,423386749323370527),(1647,60480052453455),(1648,633893310382813303044700627129),(1649,8781708647608423366811),(1651,1148550412104376542),(1652,11695578040494670872580),(1653,1085496718383702087),(1655,3578961118364051087389),(1656,1071983718800384166),(1657,8781690619463535493282),(1658,9187564034978299257016),(1659,8633923006041897058458),(1661,563003285439946777),(1662,42540468357468222807226073644224741532),(1663,1148550412170829930),(1665,990912328102273171),(1667,292768064330965014),(1668,14462751801482010001480),(1669,18610835009308336381578962550992797700),(1670,58638879653950680350498836),(1671,562985691307745300),(1672,562980743303954461),(1673,986391685037899923),(1674,1049443179064270998),(1675,4021682976133348786221),(1676,106663500718099),(1677,29319698004843548150800392),(1678,113261777592357),(1679,653658939767295677174269550612),(1680,1058467972988494019),(1682,62129655504975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1846902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10542c38ab70a49 0x18343078379078e 0x1740948617040f 0x17842e484a100de) (w 0x674564887705c2 0x331411d41298962 0x268c3b9818b02aa 0x6c43b4873b0e8a)) (q (w 0x1a2438e8205045a 0x21ac30c8b050d06 0x7141ed83890252 0x21b4236832b0bfe) (w 0x13a42e480750f96 0x75c43184b110a6 0x17640a488471572 0x67417085e1073e))) (q (q (w 0x55462d897c8253 0x200c03a87cb029e 0x25fa0aac1d710c6 0x1d43e580c3017e) (w 0x1c1435040bf9006 0x5640aa884f0c2e 0x119c1bf80bf01d6 0x10c1ef83dd08c6)) (q (w 0x179c41f819f0346 0x17842ec839f0252 0x674042808305c2 0x218c258885309d2) (w 0x5244238ab903ae 0x28f205fcac910ee 0x1aac42b41298dfa 0x29245b088568293)))) (q (q (q (w 0x20fc1508043039a 0x1a8c35085e70c2e 0x199405f80850106 0x2b2443b812910de) (w 0x67e29c8ca682ab 0x210c0a481d710c6 0x2fc02181cd030e 0x1c14427829f10e6)) (q (w 0x2b2443b812910de 0x29ec2e141cd82aa 0x1aac0cf885685c3 0x170c0bd81ed058e) (w 0x20fc2f38a11164a 0x5543828873039a 0x1fc332812910de 0x2b2443b80df0106))) (q (q (w 0x21aa094c1d710c6 0x19042eb86c5040e 0x2b2443b806f0d06 0x11b41e885c90942) (w 0x17431f81d710c6 0x21b4439862500b6 0x346c1ec41558252 0x218c27483df088a)) (q (w 0x38c13341cd83ae 0x17245648ab9039a 0x218c23684e9017e 0x4a4436862503ae) (w 0xcc455a40e38c02 0x1a2411480e2839b 0x21dc0e688470d06 0x75c431846d1592))))) (q (q (q (q (w 0x17fc43688730c4a 0x1abc1e8812902aa 0x2a8c2d240e394ba 0x213c38c81590d06) (w 0x21dc439862501c6 0x1abc23684e91592 0x75c431812910da 0x7b4354819881c7)) (q (w 0x16c2f582bf1596 0x2b420aac08300fe 0x7365648877065e 0x21ac15c8c69185d) (w 0x2040378ca106d6 0x2b2443b87010106 0x21b40e68155107e 0x556071886f0252))) (q (q (w 0x73614d80431589 0x1e5420a81171409 0xde40db8c09078e 0x183c30685d90bae) (w 0x16c037805d0cd6 0x17ac439863f149a 0x55442781cd107e 0x4a443680e310de)) (q (w 0x21dc02d805d07a2 0x2fc2e484a11592 0x4a6594826681c7 0x20fc3128b610b85) (w 0x175c5d485ed10da 0x21cc56488770cd6 0x15744ff809282ab 0x20a442589bd022e)))) (q (q (q (w 0x12840dc8bcf107e 0x3320e6c5d90b92 0x20a40e6884b0b1a 0x6e41fe883f0936) (w 0x4a4423861b0baa 0x5541cf83bd10b6 0x214c05f808500fe 0x21dc33584eb01c6)) (q (w 0x75c43188731592 0x1bc3558c2f0532 0x2c7a0aac6a710de 0x38c429861b0372) (w 0x7340948846839b 0x30bc14c815506fa 0x214c05f806f0d56 0x556353886f01c6))) (q (q (w 0x2fc4238ab90251 0x1a7a094c0e310a6 0x21b430b86650bca 0x2140418c690b86) (w 0x30bc0c38ac910ee 0x186c0dc883f0d56 0x1bc0aa886b0252 0xff2094c0e310a6)) (q (w 0x282c1db85130736 0x21403f805d0bae 0x2efc41f415583ae 0x1abc14c81550bda) (w 0x215c071885301be 0x21dc52e866b0252 0xa5442b41cd9592 0x2ae453c42078252)))))) (q (q (q (q (q (w 0x81c41f8a45108e 0x7344378ae110b6 0x2b040718853017e 0x37c5b58154817f) (w 0x38c4298ac910ee 0x1f5a0aac0bf0252 0x170c63c84910142 0x189420e838d070a)) (q (w 0x200c03a87cb0a72 0x21b4094885709c2 0x5542f6883f0bca 0x2fc43780e310a6) (w 0x2fe43981d710c6 0xf3c25583791975 0x75c431806f10b6 0x53c68f40e3873e))) (q (q (w 0x6246058c110e56 0x1d43e58ae70b86 0x13ac05187d31006 0xeba094c1d710c6) (w 0x1d7c289878b094e 0x8140e3818b07ea 0x214c1be838508ca 0x170434186850e3a)) (q (w 0x21403f85c31492 0x173c42b86af01be 0x75c43185cd073e 0x4a20aac0bf10ce) (w 0x1a0c3428465044a 0x75c43185cf1492 0x26620e3c0bf10ce 0xa441778c73013e)))) (q (q (q (w 0x73640180750f96 0x1dd4103c64b0475 0x11b454b89a30d06 0x218c03a87cb151a) (w 0x174214dc62503ae 0x3ac1b880c3035e 0xca4094814f071e 0x1704401864b0c92)) (q (w 0x1cc439d8a010302 0x1cac02380570f12 0x1f2c03a800b1346 0x218c2758299013e) (w 0x2fc4338ae703ae 0xe3a094c8730c4a 0x4a40e385cd06e2 0x1d43e580570f12))) (q (q (w 0x27c00586250b82 0x21cc05f88670532 0x212c16f8a5a8253 0x4a421086c90dba) (w 0x2b2443b884f0536 0x1894573800b0b82 0x2fc4338299013e 0x71e0378c2f10e6)) (q (w 0x14f4094837f0399 0x2c0c081c70fd2 0x28040378c2f0532 0x218c43986250b82) (w 0x347441f41c783ae 0x73603785f50d52 0x264050871d14a1 0xe7c24886dd0ba2))))) (q (q (q (q (w 0x1fc03a87cb07ea 0xdf45008803010a 0x17041c2838d09c2 0x189452488530a72) (w 0x218c43980bf10ce 0x161c58942b983ae 0x190442f860f105a 0x144c09481550d8e)) (q (w 0x2b2443b806f10de 0x19ec02e863f01be 0x17041c68a4900b6 0xae452e81d70c4a) (w 0x20fa0aac87310ae 0x30bc0f6832b95ce 0x55435486bb039a 0x215c52488530572))) (q (q (w 0x1894041807f00de 0x5564398a0102f6 0x169c344814f16a5 0x11ac210864b0c92) (w 0x27c14d812918a6 0x2b9c0c48719067a 0x30bc27581c70532 0x1bc35386ab10de)) (q (w 0x218c33d880300ea 0x18942e08a0103ae 0x2fe05f886710e6 0x17405f855b02a9) (w 0xbe202ec1d700b2 0x1c943cd877b02e2 0x12445f480a11346 0x1b741c6820b0d92)))) (q (q (q (w 0x1f2c52485c30b82 0x138429c805d00ea 0x124205fc1d710c6 0x2aa40b840a18142) (w 0x213c05089a30f36 0x18c43178b030e0a 0x1d43e5886f017e 0x1744368ac910ee)) (q (w 0x75c431853909c2 0x198431e40bf90ae 0x21dc04280830d46 0x17bc52b41299592) (w 0x2fc37e8b030252 0x21b4564887710e6 0x1bd205fc85700ba 0x5563828129865e))) (q (q (w 0x1dd411e41718cc2 0xd1c1a589a3044e 0x5643f482ef0a7a 0x1b244258171109e) (w 0x218c43680750f96 0x8f20e3c29903ae 0xbbc1a3834b044e 0x1c143ba884f02b2)) (q (w 0x71c3178b031346 0xa640c38189013e 0x1a9c355886f185e 0x218c03a87cb00de) (w 0x21b4564887703ae 0x297443980bf00ba 0x2c2417f8a5a838f 0x21dc58185c2839b))))))) (q (q (q (q (q (q (w 0x21ca11ec8731592 0x2c34427829f0f9a 0x8f437e870510de 0x17443680bf038e) (w 0x2b9a02ecac910ee 0x2c0c43640bf8c4a 0x71e56488770c4a 0x2b9a11ec1b504e1)) (q (w 0x33f41b6429b838e 0x20c040805b00b2 0xaf414d883e8573 0x21cc02e883d0572) (w 0x2b2443b806f185e 0x219c1578a948537 0x12bc64283a7108e 0x13cc1c7885b0fca))) (q (q (w 0x12940018089098e 0x1d3c1be80950152 0x170412a88570f12 0x14fc39880570e4a) (w 0x62429585390a7a 0x20fc2e187e902f6 0xa6c42782ef15ce 0x1f2c0378c2f149e)) (q (w 0x2b2443b880300ea 0x21cc0e3805d107a 0x1bd214dc1d710c6 0x2a5419988671522) (w 0x78c0ce8ac910ee 0x215a15cc07f0106 0x131c04a80b718ee 0x99c05e810501fa)))) (q (q (q (w 0x78c0ce82b9108e 0x20403f85c302f6 0x75c43181c70106 0x212c02e883d0576) (w 0x265415c42f98d92 0xa2442386c91096 0x17441e82bb05f2 0x190454742b9838e)) (q (w 0x9c437a8ca1033a 0xbe656488770666 0x6740e08ca304c5 0x161c255885a877b) (w 0x1784379839f0aba 0x5f452f43d98cd6 0x190422283170df2 0x69c2e785d104c6))) (q (q (w 0x211c1de83d910ce 0x1b1c435885f05f2 0x1d43e5806f0d8a 0xae441f829d1006) (w 0x1b244258ac910ee 0x216c05e89e685f3 0x1b1c0be826710be 0x200c03a87cb00de)) (q (w 0x173c2228ac910ee 0x69c2e8839f034e 0x218c29c814887bb 0xef41ec443f83ae) (w 0x1b14363886b10be 0xa9c42383dd10ce 0x17441e806f05f2 0x21dc15c883f053a))))) (q (q (q (q (w 0x137c0a442b99592 0x213a17cc1d710c6 0xa6c0e682f90572 0x21bc564887710e6) (w 0xaec4ca81ec839b 0x17441e808300fe 0x67457889b48537 0xf7443386650bb2)) (q (w 0xbbc421829b107e 0x97c364884b05be 0x1c14427886f0512 0xae65648877039a) (w 0x1c6c0ce80c904cd 0xdfc41f873103ce 0x214c573800b0302 0x13cc2828c2f10b6))) (q (q (w 0xdf450484a50d56 0x14fc0bd85c110ae 0x170c29585390a7a 0x1bc14482b90dba) (w 0x20c03f80750f96 0x20f40eb88631006 0x734382884f00ba 0xae64378ac910ee)) (q (w 0xa6c1578b1703d9 0x20f4041807f00b6 0x33ac257429b80ba 0x21ac566885b037e) (w 0x1b1436e80bd01a6 0xa9c21f827304e2 0xa6c41f8ae71086 0x212c15c88470666)))) (q (q (q (w 0x213c02e883d0d92 0x2b2443b81cd0e0a 0x187c67f869e8537 0x21dc04280830c2e) (w 0x2c1c1fe42b99592 0xa6c26384e710a6 0x75c431808500fe 0x299a14dc2b910de)) (q (w 0x9cc2ae80bd01a6 0x20f419982a70df6 0xae6564887700ba 0x214c0a4cca70291) (w 0x21bc14d85e5087e 0xf660fc860e877b 0x78c36281c310d6 0xf740bd883f0576))) (q (q (w 0xef414488670b86 0x20c03f82b9108e 0x1a34349805d107a 0x21bc364884b0536) (w 0x21dc0e68705109e 0x346405442b99592 0x183c3a7841303f2 0x95442f87251716)) (q (w 0x14e429e853f10d6 0x2c3f486c50d8e 0xae4617829305de 0x218c03a87cb00de) (w 0x1a34349805d03ae 0x21bc364884b0536 0x21dc0e68705109e 0x17cc19542b99592)))))) (q (q (q (q (q (w 0x139c17c8853185e 0x75c431806f0572 0x99215cc29b10de 0x211c16c831712f6) (w 0x7e455b8795141e 0x95442f884b0826 0xa4c17786c70d92 0x1640378c2f062a)) (q (w 0x1c14427886f00b6 0x21ac349860f1716 0x2b2443b82b90c3e 0x21b4439829b0d1a) (w 0x1b5c0a44059839a 0xae4429805910de 0x97202dc87310da 0x5ec24a8149812a))) (q (q (w 0x17cc02d42f98716 0xef6439886d0536 0x24c06783dd108d 0x219c55b8795015a) (w 0x212c2f2841303f2 0x1b1c364805b10be 0x2e2c03783bd107e 0x187c43586930c1e)) (q (w 0x21cc14d868d0572 0x20f402c81cd10da 0xef441f405980ba 0x1c144278059053a) (w 0x21bc564887710da 0xcbc31d4059839a 0x2b2443b82b71612 0x1c64439805d107a)))) (q (q (q (w 0x7340eb80590cf6 0x211c56b8af880b7 0x17441e8bdd09e6 0x95404480a88537) (w 0xfd215cc28304ce 0x2a542fb80e30a0a 0x216c26982b9108e 0x7b40f1819d0536)) (q (w 0x1c9441f837d0e9e 0x61c0c485c110ae 0x14e429e853f02f6 0xb7c36e85c30a56) (w 0x1f2c568832f06c6 0x20c040807f00ea 0x2b2443b8863010a 0x1894437805d107a))) (q (q (w 0x16433d871910e6 0x16c61781cd03ae 0xaf4195407580de 0x1c6402d8c2f00ea) (w 0x21cc02c867b0c4a 0x17441e81d700de 0x33a417e4059839a 0x1d60ba819480b7)) (q (w 0x21dc37e8afd10e5 0x21ca03fc0591592 0x16203fc07f038e 0x295c42b40818d52) (w 0x17441e85070a1e 0x213a041c07f00b2 0x155c29c82c10fd2 0x20f40eb886310ae))))) (q (q (q (q (w 0x204617807f00ba 0x21cc02c808300de 0x9c202cc0590d4e 0xa4c3e6405d8666) (w 0x1fe0a88a8280df 0x94a040c1a71759 0x216177808384fa 0x24a44b78ae51271)) (q (w 0x71e26f841c81c7 0x20ba0e6c0591671 0x16400780130022 0xa6e04880d883af) (w 0x202215cca3503ad 0x164008800f0026 0xef636488dc8657 0x4400780130f7d))) (q (q (w 0x24406b43dd80b2 0x119e2298aac887f 0x60a24ac45d1755 0x1e461d4183851e) (w 0x126e01b8c8c851f 0x1f5a250c0230fc1 0x8464e40238046 0x154c03285548963)) (q (w 0x164096806889d3 0x154e3118c908a0f 0x2fec01e803b04f1 0x1645dd8011001e) (w 0x155e02581ea8aab 0x9d22acc04b03d9 0x3c5408b4f0d76 0x1640e680110026)))) (q (q (q (w 0x175637f86f28b53 0x160437989cf0975 0x2e5a30dc05909ee 0x186a31dc6170c1a) (w 0x10bc1cd461b8dfe 0xf3c31ec3f907f6 0x36426c8017122e 0x1ae4159804d1112)) (q (w 0x9c413c82b10d76 0x1574353893912b2 0x3c3fe44d980b2 0x1a8e02c80110026) (w 0x1bfc37b86b98b06 0x1b5e4e2889e8d77 0x227c3b4cb63122d 0x2c6a3b5cc6914ca))) (q (q (w 0x1dac444477d8756 0x1b4c476476b8e7a 0x1dac46a83330f2b 0x19bc334896112ce) (w 0xc5c35c86f30d46 0x1bfc30d89390d76 0x1aa445d86a71252 0x245c5b188888d73)) (q (w 0x15b454c8c01113e 0xcc4199890311da 0x1aee18b86190c86 0x1b5a3b5c27d1375) (w 0x245c3b5888916c6 0x1b5e30c86431532 0x1b5c481832f0f29 0xee425d46d7862e)))))))) (q (q (q (q (q (q (q (w 0x251a3e5c58b0ed7 0x1bcc2c387cd8da2 0x245c27d87cb0cea 0x235436b89391532) (w 0x254c35488bb0d76 0x18644ac86430d72 0x227a35dc96712c2 0x32944448b6315ce)) (q (w 0x117433a46d7922e 0x1aee35d86f50dee 0x2b9a3ebc4c914a5 0x227c13f81870cfe) (w 0x22244df8b630b9e 0x21c43fd8ab1095a 0x15743eb89170992 0x157425583ad0756))) (q (q (w 0x19bc351467f8992 0x19fe33f87e18de6 0x1bca401c6d5128d 0x20fe2c5883d8cde) (w 0x22ec33f89390d46 0x19fe35389290d52 0x13622d4c83f0b51 0x1bdc320866f14d6)) (q (w 0x19fc46a85a90dea 0x256435c895312ce 0x15b447644d98d76 0x136419883331206) (w 0x235435488bb113e 0x254c4b386bb0cfe 0x1da226cc9590d72 0x30042ae88890fae)))) (q (q (q (w 0x240c476866f0de6 0xc5c19883330d46 0x1aa445d86a71252 0x7322d4c5a91272) (w 0x16a437a82710cde 0x19fc46a84d90562 0x1ae44a989670d76 0x162440144d992b2)) (q (w 0x1a8c47686690de6 0x204436b45a98666 0x115449c860d0c2e 0x22ec3538929107e) (w 0x1984351855d0d52 0x16a62d488d51446 0x19fe35185890f99 0x19fc37986690d45))) (q (q (w 0x1a8a2d4c5a912c2 0x16a437a86f708ba 0x183226cc95909b2 0x11541f9882d086a) (w 0xc522d4c459089e 0x16a4351467f826e 0x254c2ae87d7122e 0x40a2d4c6a71252)) (q (w 0x5a40b581330096 0x29f455888888d77 0x190c4e2889f0d76 0x9cc46a85a912c2) (w 0x15743eb89170992 0x1a9c494895312ce 0x24a449c84c91576 0x16a62ae89530d4e))))) (q (q (q (q (w 0x1a8a35dcbe91111 0x1bbc37585a90b16 0x1c0435986b50d62 0x132425545a98dfa) (w 0x1b5e58a89388d6b 0x1ad618b827d0d6a 0xc5c35a855f0dad 0xe7c13e8aed0df6)) (q (w 0x14b45f386ba8d6b 0x24e426489c88d77 0xe7c35a88d50d76 0xdf45f183f28d6b) (w 0x204448b84c9167e 0x1ad425d89390abe 0x22ec35389290a5a 0x10cc2ad46b58d52))) (q (q (w 0xc3c29485230262 0x1b5e2648b0e8d77 0x1da62258427090d 0x148c09884310ab5) (w 0x2582421c7690a52 0x1a8c22d860d15e6 0x148c098855b086e 0x211e1cf89590a52)) (q (w 0xfcc42384530d45 0x1ad44a388430d76 0x1acc380890312ce 0x25642d489530d62) (w 0x1a9c35c84d90dfa 0x12ec1cf83da8d6b 0xe2c23686d71272 0x16a435a891709ba)))) (q (q (q (w 0x136437e86b312ce 0x256449486b912a6 0x1fa447844d98d4e 0x1fa447945a99152) (w 0x18942d48aab1156 0x116c0098a808b53 0x1645cb863b18fa 0x249452489128d6b)) (q (w 0x136435386a90b52 0xee45a745a98e02 0x46421b86b50b52 0x244098852b0ab6) (w 0x136435385290a46 0x24f22d4c059097e 0x1ad6298891f0a6a 0x1b1c45787e911ed))) (q (q (w 0x1640078b4e8d73 0x211e36389428daf 0x1c0435cc6b90c4a 0x1a9c26c86b50d52) (w 0x213e02c8a409097 0x2362429c0910231 0x1fa446c48578d92 0x1894474485b914a)) (q (w 0x1b5a433c6c910c7 0x213c42585a908a6 0x22922d4c4bb097e 0x18c2ad484b8d92) (w 0x21b6098811890d7 0x223a437c5290a46 0x61c448487396fa 0x23a405f889090ef)))))) (q (q (q (q (q (w 0x244e36388ae911f 0x22d24bdc42b082d 0x30bc337897f8d8a 0x17bc28483f2936b) (w 0xfec1ba8a3e9393 0xb0415f804d191e 0x120c2848cf50b66 0x22ea4f4c0590bde)) (q (w 0x1b0c45e49f98d86 0x28162088c2e93ff 0x17642eb84590399 0x1aa436288ba9413) (w 0x28f60db81e8946b 0x30ba520c4fb08cd 0x16244894a458d52 0x27fc35488bb148a))) (q (q (w 0x20b2489c6a91176 0x2634208860d086e 0x22f44578c2f0cde 0x22d445d86c30d8e) (w 0x291633d86a9146a 0x291445b8a2313fd 0x22ec51a88b51226 0x19a437949138d52)) (q (w 0x26342a88a8493ff 0x22d436388af0822 0x244c35680590d8a 0x25fa51acc2f1176) (w 0x28d645d8a350cc2 0x16ea4dac9b51175 0xcbc4254a4582c6 0x289651285e09097)))) (q (q (q (w 0xca2526c8a90776 0xf6a527c7311996 0x293a234c4690712 0x298c36e4a5194ea) (w 0x8dc1a24a5785e6 0x18945284a5b85e2 0x294642087d5101a 0x11a4528863b14ad)) (q (w 0x114c45684d714b6 0x2934512839f078a 0x229c4b98c2f0876 0x28d445b88bb062e) (w 0x228c4da89131172 0x25ca234c8bb1096 0x244c45c88bb1096 0x1b2445d463b9146))) (q (q (w 0x289648986ac9097 0x1b142a4898d1169 0x6ac0c546b98d72 0x1d8c1318a4d834e) (w 0x295c35c84210e6a 0x28943128a010b82 0xcbc61788a714b6 0x18ec42588a5164e)) (q (w 0x228c4da84691166 0xc5c48988410faa 0x11a651a88b71176 0x11a4199884b1149) (w 0x18ee4ef8b1a88d3 0x12aa35cc64b0935 0x21043ea880d0efa 0x1b54452477d9166))))) (q (q (q (q (w 0x1df44b9832f0dab 0x20d421d855d062e 0x22bc48988b90b06 0x30bc2c588ad0b12) (w 0xccc36a477d88d2 0x1624457877d1146 0x293a36ac469185e 0x2a5c56e8be1046e)) (q (w 0x9a445b88a90196 0x229c4b985e70bda 0xccc19788a3037a 0x17840ce81771812) (w 0x207430b86d51412 0x1f5440686150c1a 0x1bc42ae83171082 0x22c422a84590876))) (q (q (w 0x16244578583106a 0x11a4617858b115a 0x29a36ac9131172 0x1b4445a477d97a2) (w 0x30bc2c488af0daa 0x17cc2ab46d188d2 0x1b444fc88bc8aaf 0x1b560fb860e8da3)) (q (w 0x14923eac11505b5 0x138c596480d892e 0x212e2f689dc906b 0x1c7c04d810b0115) (w 0x103c0fe410b9346 0x1c2c03949b58032 0xcb44764073857e 0x2a124eec6cf0d86)))) (q (q (q (w 0x2c6a4fcc0590cc2 0x4c3d54a098512 0x289602c8011001e 0x184a51ac2371891) (w 0x1b0c4b44a5183f6 0x251a52fc96714bb 0x2522531c6c30d9a 0x299e531896f0d8e)) (q (w 0x1ff4534c6c30f9d 0x29ce19086e894d7 0x294a53ac54f0a4d 0x4c44294a7d89a2) (w 0x14a44f385231507 0x3092548c457151f 0x35a54ac0590026 0x2a6e25d84c509fa))) (q (q (w 0x1e762cf8c4f0f39 0x56c05387430eb5 0x1684610812101c2 0x31ba070c4d30922) (w 0x73413c474380b2 0x1642c48b349547 0x1640098c22955b 0x2ae61488c72956f)) (q (w 0x9e2560c21d0331 0x2c62564c27101e6 0x153c0344acb89ae 0x732566c0590aa2) (w 0x199451985d70776 0x4401f85de9467 0x1640e6800f0026 0x2b5e1dd85de95a3))))))) (q (q (q (q (q (q (w 0x6242e1820f04a5 0x494211873495c3 0x2bc612982570b8a 0xb640fb811500d1) (w 0x265a57bc05905ae 0x164034499780b2 0x273e02c89ce80d3 0x132024c0590091)) (q (w 0x1641eb404d80b2 0x26c602c89b087af 0x4a57cc0591775 0x164007401380b2) (w 0x4602c8010801f 0x2c72542c0591509 0x1645a74afd80b2 0x2602c80089607))) (q (q (w 0x251202cc0591855 0x3a584c9510a5a 0xb540fd4b0d8cc6 0x7c610581f09627) (w 0x9c258ac20f1a2d 0xabc06c4b17865a 0x24b258cc05d04f2 0xc040344b1d8d8e)) (q (w 0x1a5c2db43038606 0x2c960a58346963f 0x148c08a840b00d1 0xc240344b298a4a) (w 0x1a4c11143098616 0x19a436b4b2d8d32 0x12ba59cc6f5166b 0xaac5094b4f899a)))) (q (q (q (w 0x2d4e0ca825c8557 0x1bca57ccaf90989 0x19c436b4b5b8e32 0x2dae33786fa96c3) (w 0x203a5bec6691605 0x2e4e009800f0022 0xf0c1e2800f007d 0x2eee2098a509757)) (q (w 0x9d23b1c7630e69 0x2efe0e682a30dae 0x1f3a5e5c45d0021 0x11745e7c00f0026) (w 0x2f6e19682d897a3 0x2f862f086670021 0x2f42600c1cd0bb9 0xbbc1a34bd19796))) (q (q (w 0xe1e33283869817 0x2be256bc67115ad 0x2b5a57cc013077e 0x60438d4ad78bda) (w 0x308e278876a982f 0x22244b38b9512a5 0x162c0e64b95913e 0x30ae0688092984b)) (q (w 0x8ea61dc30f07ed 0x64c12e4c498ee6 0x319611c8a9698b7 0x12aa637c66b0df5) (w 0x28f263bc55f09a6 0x109c1bd4a3d831e 0x1b5a213c39107ee 0x2ba42934c798cc6))))) (q (q (q (q (w 0x5144ed4c8d979a 0x99c131822f075e 0x69c2e7844502fa 0x9142f381ea82fb) (w 0x2f3e0088bce93b7 0x194c2e74c8f8afe 0x51c0754c9d834a 0x24ea0a7c14f0b42)) (q (w 0x137c26689550af2 0x32ae3878a449947 0xc4e03280670625 0x32ee4ac8535127d) (w 0x1f52662c09101b9 0x18d41eb8ce58e86 0x102c5424ce98c1e 0x1b0c3514ceb80d2))) (q (q (w 0x2f3a67ccbcf19db 0x26041314cfd8d86 0x340636487aa99ff 0x9ec141827517f5) (w 0x257c362896a9a0b 0x77c0ed82229a2f 0x1a40b28103058a 0xb5408a85b501ba)) (q (w 0x12ec35584a307de 0xc3c1cb8bcd0a02 0x148c20284530896 0xccc00c80150e32) (w 0x17020efc589065e 0x115c3794d19972e 0x77e0ef85890a46 0x77e0ef82d11799)))) (q (q (q (w 0x148a68dc6c512ad 0x77c3538589061e 0x24d44e0893283bf 0x347e362895e9a3b) (w 0x2582691c6c31739 0x34a64b78d278d96 0x2582695cc7d1a32 0x34aa696c967160a)) (q (w 0x34ae0ef837d061e 0x30b64aa8c2d12d9 0x31f4697cd231a51 0x34ce0ef837d1a63) (w 0x258445d8c69113d 0x17b43558d2312ce 0x88c0ea81789a47 0xdf469185f9031a))) (q (q (w 0xe5c08a80690822 0xb446998019080a 0x77c6958bcd05aa 0x1b0c362896283ab) (w 0x24441d3893283bf 0x24d42b2894e9a47 0x2fc45e493592d2 0x15944a94d339142)) (q (w 0x22ea69ac96f1272 0x34aa69bc89f158e 0x17120eac1d50d4e 0x34e60bc8d2b82f6) (w 0x34e269dc6c312b1 0x16ca69cc2d506fa 0x70469c4d3d8e06 0x10141cb85e50be6)))))) (q (q (q (q (q (w 0x2f3400c83331316 0x2e765ce896e9a73 0x34ba69fc6c3113d 0x187c5734d2f86fa) (w 0x148c2088d2e9a83 0x349a697c1d51a72 0x11546984d278d86 0x7541be8d391a5e)) (q (w 0x22d40c3889a83ab 0x149a697c5c51732 0x641cd80650232 0x34c60ea830f002a) (w 0x34e64888a531265 0x2ea5adc33116b5 0x350e08181050266 0x22b445a8b771151))) (q (q (w 0x641cb48a99166 0x22ce4e08960915b 0x17cc6978ac7113d 0x346445989669a8b) (w 0x1aac2348d451167 0x26342918405115a 0x11a6698837d0b12 0xe5c03281191799)) (q (w 0x22b60ea8019002a 0x245449b84d112a1 0x4b408c44d192ee 0x22446a088e6922b) (w 0x1d2a4a8c6cf11da 0x25440da82a90e66 0x5425d874b973a 0x25442c2874a92a3)))) (q (q (q (w 0x245409586ab0da2 0xcdc00a8bcd0232 0x2f2c29143378676 0xf9419b84110c1a) (w 0x34c423488ad07da 0x25820eac37d03aa 0xcde5d388ed0da6 0x23b219dcca31255)) (q (w 0x1d2e5c484698d9e 0x31f4456c1df1a51 0x258430c896692a3 0x2ddc4b34977972e) (w 0x245c4b089591272 0x7560ea8010973b 0x2f361f283750731 0x328e1f5842f0739))) (q (q (w 0x22ec481856d113d 0x248a694c8ed1a33 0x2922698c91109c6 0x24ac48c896f1736) (w 0x245604789149737 0x4c00788310735 0x25cc46048318a4e 0x234c13e89009183)) (q (w 0x2fc43d948c19182 0x351e5cc87c89a8b 0x6a6a4c4dd125d 0x17ac6794d4b801e) (w 0x35365408aa499e7 0x88a6a7ca611245 0xbbc5ea4197832e 0x354636488e897ab))))) (q (q (q (q (w 0x1614009800f1501 0x235c14188bc9aa7 0x23ac364896a9aab 0x21de43b88a49aaf) (w 0x3566574837700e1 0x4c6adcbb10d45 0x17da6afc98b1abb 0x22b26b0c7150d42)) (q (w 0x323408b8d591abe 0x23fa646c33703aa 0x23d447888fb16ee 0x2e565ca89169ab3) (w 0x132e48c84cb1275 0x33826afcc0d11d9 0x19dc0eb4ce186a2 0x358e266880a8cef))) (q (q (w 0x15ec009800f1726 0x13fc21f4d6592e2 0x25ba6b3c4c50976 0x340a6b4c9630d8a) (w 0x20c26b5c00f08aa 0x12542914831861e 0x25ba418c30f1062 0x35be4778d6d8d92)) (q (w 0x1b0c4b54d718e96 0x30ba6bac96d1ae7 0x1ee40c38d778d56 0x1704312801b0be6) (w 0x35e6009800f0b8a 0x28946bdc6c90d45 0x32346bfc98d1afb 0x4640318a509b03)))) (q (q (q (w 0x32ba6c1cc5d0a4e 0x20c46c08d830726 0x2f3a418c1d5191a 0x148c2088a250d9e) (w 0x20c424a800e995f 0x7546468d81195e 0x287e50f800e9063 0xc3c30982d50a4d)) (q (w 0x6a657c831191a 0x183c3308d818c16 0x2ca40fb8d2106fa 0x26f469080710d46) (w 0x29a40ea8c8d1062 0x34844de80710d46 0x29a64188c8d03aa 0x1b0c699cd3312d1))) (q (q (w 0x31746bc86a29b07 0xdf437885890c1a 0x32bc5348c8d03aa 0x11746768bd09af3) (w 0x29aa6c2cc5d0c1a 0x32340ea8d850726 0x32bc4188a691ad6 0x133424741d59af2)) (q (w 0x24a449c896b1063 0x3236695822294d3 0x24e2657c86d0a51 0x351a695c95309a6) (w 0x1a8c0098011001e 0x256440b889e9a8f 0x205e47688d51206 0x23aa6bcc6c91449))))))))) (q (q (q (q (q (q (q (q (w 0x26dc44f4d858d92 0x32ba6c3c8d512b2 0x36261878a3f002e 0x1fe26c5c66f1af9) (w 0x1b2444747f985de 0x362240bc817171e 0x425c7c1d5093a 0x23b2501c1f51406)) (q (w 0x12540094d899706 0x2e3c24e8a3f0032 0x4a5c7c33703aa 0x1c1c5224d8d88ba) (w 0xd3c1a885ba948b 0x22a645488b6869f 0x222a45bc54d00d1 0x255449588bd17d2))) (q (q (w 0x5c2098cae9b1f 0x364614589b6995f 0x364e28d86f10c19 0x146c306845d0cf1) (w 0x365e418880a9b2b 0x183c30984110cf1 0x28fc0ea4d9983ee 0x36762c384ba9b37)) (q (w 0x1f8e2c4866f0fc5 0x366e0ea849d1b35 0x23546cfc73d1111 0x36726d0c9391176) (w 0x354a6d1c587109e 0x17cc1cb4da58022 0x22f43fc888a9b4f 0x25544b6890512de)))) (q (q (q (w 0x25a4305896e8ff3 0x1624334845e9b53 0x198c0094dab8026 0x328c6d588ad12f2) (w 0x328e6cd837706ea 0x32326d6c1f70c25 0x113c29482d505a2 0x22b46d580130d36)) (q (w 0x366c1bb8375159a 0x754651837d171e 0x7546518acd1b5a 0x7566cd8377171e) (w 0x25721bac5890025 0x328e4b38c8d8d8a 0x7560ea837d1165 0x20c44af89c112c9))) (q (q (w 0x270449149659a3a 0x14a24b2c965124a 0x184c4bc82d51b1a 0x2e3c6cd81d506ee) (w 0x25e63f488fc83ab 0x12741cd4b8f8d8a 0x15742944d1d8866 0x256450b89389b37)) (q (w 0xc646c34a17922e 0x227c46a89030516 0x28fa6d5c8ed12d6 0x1c0c2d98daf8a92) (w 0x3c08c4db18afa 0x351e2c48d469b67 0x240a6dac1871175 0x148a6dbc8ed0636))))) (q (q (q (q (w 0x36e662e83970866 0x17126ddc4ef140d 0x2ebc2e04dbd90ee 0x25cc46088a2975f) (w 0x3c5818aa29147 0x328462e8b8a9b7f 0x294c48b4dc18bca 0x23926e1c93912b2)) (q (w 0x320446d88df14fa 0x37162688dc30d92 0x36e42ae857d0b0e 0x36e60ea83371b82) (w 0x1eac1728c1b0fd9 0x2b240b542e58f72 0x1eae031813d1812 0x6fc0078b0304f1))) (q (q (w 0xc343d58ceb17ea 0xc3c29086ab0946 0x72437a8b8b0c1e 0x17cc4c6866100be) (w 0x36e41f683eb1b62 0x1eae0ea83371b82 0xc644498829114d 0x20946de887304ca)) (q (w 0x240453788b8904b 0x2f441288eb11a6 0xb140a5816b0206 0x1f0c1728808904b) (w 0x36c675809317ea 0xb144128cbd027a 0x148435584a3061a 0x36ac30681c9061e)))) (q (q (q (w 0x17cc1f7866106fa 0xf946ce83eb1b62 0xcdc6e08db907da 0x1bd2172c7ab03aa) (w 0x19840ea82e50e0a 0x149a172cd1d066e 0x7d430943ef922a 0xb961728d7083eb)) (q (w 0x16e2251c45715d1 0x148a3d5c71302ca 0x2942251c6fb0946 0xe6c18780670022) (w 0x218c2e3482590fe 0x171e6af8c1d10ee 0x21fc65086eb03ad 0x171e35585c68dd7))) (q (q (w 0x20942e386eb18dd 0xb940ea837d0bf2 0x1946d945c7866e 0x209462e839714ea) (w 0x23921cbc5ed10fe 0x1f8c6be46eb8d92 0xb942fb83e507d6 0xb9619b85c7072e)) (q (w 0x5a21cbc8670db9 0xf964008103057a 0x35c21f5c18d02f1 0x446c042e585ca) (w 0x209600785c78d46 0x20a6141829910f5 0x218e36786c311d9 0xea433c5391295)))))) (q (q (q (q (q (w 0x49c2474873811a 0x1d8c0c548778926 0x17142e086290ec7 0x24bc29c891a90f7) (w 0x24065e48860914f 0x36cc48ac06303f5 0x1074405494b8c1e 0x29be0088c7f0d46)) (q (w 0x1be2097c12f09d9 0x2ddc46344ed8cc2 0x230c46888cd119e 0x231e36488de9187) (w 0x233634382090d05 0x234602482c703c5 0x148a564c6790c1d 0x24125c5c4110af6))) (q (q (w 0xd02604c8bd0526 0xf42d643418822 0x10441d44c1b8076 0x238c29c88dc8753) (w 0x24401d4d1d91da 0x73436b82769b03 0x253420e89229b63 0x48c1a54db992c2)) (q (w 0x37060a2897c9b7b 0x24e26e3c5790a45 0x245a6e4c9291062 0x24e44b389531642) (w 0x20c446f4b2192b2 0x1bfc6634dcb91ba 0x219e4338958998f 0x37364b38539129d)))) (q (q (q (w 0x246a453c8a71271 0x24265eb89091a92 0x23b4471841d11b9 0x1b244a9441d9212) (w 0x242429c8d189213 0x23cc2b688aa97af 0x34743548bd7112a 0x2cfc49c456d998e)) (q (w 0x24a2484c9090d92 0x237a484c9090d92 0x242447188dd167e 0x59a2b6ccc70ada) (w 0x9241b283690582 0x15b438086a90626 0xfb42f785f51b3a 0xe645e6806500ce))) (q (q (w 0xb94663837d0736 0x223c452416783aa 0x1a9c0b343138d92 0xea457d416785ca) (w 0x59e0b38d7085cb 0x23bc4508c031179 0x191c4e243698e96 0x25644b3889f11aa)) (q (w 0xfb63308cea8733 0x356a2b6c57d1a79 0x15f4291488f8022 0x24244a88a6a9213) (w 0x24260b3830f1a06 0x29ba4a8c0711049 0x202c038880509be 0x262c00847ed8fda))))) (q (q (q (q (w 0xdf468189090fda 0x31f44568167061e 0x340c1be89090fda 0x248a3f6c167061e) (w 0x1aa43f649098a72 0x15f445647ed947e 0x29be2c388ac947f 0xb723f6c6ab0fd9)) (q (w 0x373449242dd83f2 0x2f5e5d98938979b 0x19da4e8c70f13a1 0x2b9c45d467780e2) (w 0x36d444f4c03913e 0x32b665687c29a33 0x5e269ec6c51b71 0x11742f04d4983e6))) (q (q (w 0xdf46a34db588b2 0x233c0c387f69a8f 0x37364af88b51136 0x17142e0861f1a31) (w 0xa0c13b88069b9f 0x374601d803d04f6 0x351e6a381d50945 0x6d413881db02f1)) (q (w 0x351e6a388ac83b7 0x255a6e9cd2f1a6d 0x446564d399a72 0x148c208837d137a) (w 0x37563f68d4702ce 0x10446ea8da71049 0x351c1be85230852 0x149c16986129bab)))) (q (q (q (w 0xdf46b58cac9baf 0x37540b387ed8fda 0x1c41f68cfc9bb3 0x19c2148d030ffa) (w 0x2e1c6ec8da700ca 0x37666a3816703aa 0x376e63e852105b9 0x59c6a38dd50fda)) (q (w 0x10a46eb47ed83aa 0x351c6ec87ed1b4e 0x35ac4a8442982ce 0x3754214837d1bb6) (w 0x10a66a3816703aa 0x294a3f6c3a90025 0x24444ab89331a62 0x34c6271890c92a3))) (q (q (w 0xdd421487ed1159 0x2f45594d478852 0x22ac0c388949b4f 0x241c273891e912b) (w 0x2c7e58f85b49bab 0x10a41bb8d470a45 0x226c6a788b486ef 0x24244a644299222)) (q (w 0x351e6ac88fc9213 0x4a6a7c57b0025 0x2abc44f4d598b0a 0x14746438acc9baf) (w 0x59c219839b1bb3 0x4a0b3c37703aa 0xdda0b3c1670682 0x59c19b81d51bb2))))))) (q (q (q (q (q (q (w 0x28fe0b38a3e9bb3 0x25c468b8d3d1b91 0x14ac1be8a3f14de 0x59e6ec816706ee) (w 0x10cc2f786a70739 0x22b251fc37702ce 0x37641ce85e91b2a 0x28fc0b383770866)) (q (w 0x28fe36288fc82cf 0x10cc6ec80130735 0x59e0b3858906ee 0x245a537cd5112cd) (w 0xec2614d3d88da 0x139c4a64dc9807e 0x36b44564dd99222 0x1be434b845e9bb7))) (q (q (w 0x26cc4ac46978cd2 0xdda6eec939122e 0x20c44914ddf893a 0x365c5c94de192be) (w 0x36726cbcab70022 0x24ca6f1cb6d0b5e 0x1b246e54de19bc2 0x1a41878dda9b97)) (q (w 0x377c0b386bb0a9a 0x5c08c83770866 0x1aec2a6830f0a52 0x10cc6ef839b02ce) (w 0x1a5c0094ddb86ee 0xc3c1be8dad1166 0x311c6ed854d00d2 0x377c1cd81670d76)))) (q (q (q (w 0x1a5e0ea83770866 0x1a5c5348dcb1aad 0xdf435d8ddb1bc6 0x311c0b3852b03aa) (w 0xdde6ef83770866 0xddc6ed8cc70d75 0x59e6ef816703aa 0x23540eac29d136d)) (q (w 0x256444f896b1206 0x1a5e636806886ef 0x14a4215874319ed 0x375426f8d30988f) (w 0x21ae033886a9a63 0x1c26e5c40d0025 0x1b5c3e84dd5881a 0x119c26247d18026))) (q (q (w 0x22de2a588b69bb7 0x3c5c984d70f89 0x2ada6efc0110026 0x26140384de5801e) (w 0x16e41f885b6930b 0x379e00482d88b6f 0x379a6f4c8b70b6d 0x10ac2ad4deb990e)) (q (w 0x14a456688b70276 0x45c4de8c8705b2 0x258457989669bdb 0x45420480689bdf) (w 0xdea204c5250a46 0x311c4de4df1876a 0x10445644c47822e 0x2bea564cc7d03f2))))) (q (q (q (q (w 0x104c1bd860d08b6 0x245c1d3893895f7 0x27fe2c489fe9be7 0xf7455b8d911529) (w 0x37544c54ab797f6 0x37d618b8ab69bab 0x24326fbcd6b1379 0x37d2483c9070a72)) (q (w 0x245a6fac333001e 0x14e44aa4907920e 0x16cc28587aa9bf3 0x1c441b647ab8e26) (w 0x264e18089929bf7 0x2354481864714e5 0x29ce52f86c312b2 0x3aa6fec30317b5))) (q (q (w 0x14a2075c1470286 0xfa425f4dff8262 0x2d412e4e01898a 0x3816067803a9c07) (w 0x12f62bc84f50979 0x380e13d8e0310f1 0x25744a68bd90d05 0x38261da803e9c0f)) (q (w 0x13c425d4e0b81aa 0x383e19682d69c1b 0x15e463688b70b65 0x3846387848309ea) (w 0xe3a5fec54917f9 0x384e02b8b510f12 0x95a70ac12b02c9 0x60c578caf118d6)))) (q (q (q (w 0x17141c28ae718be 0x18ca635c187052e 0xa5c19487af15c2 0xc9458a8d448f5f) (w 0x1f7c63586550f5e 0xa5c2e28ae70846 0x2b845784c6b830e 0x17141c28ae718be)) (q (w 0x95a578c187052e 0x18cc3d88739014a 0x55c2d34633852e 0x17026a2cbeb0f63) (w 0x174270bc38d0c5e 0x68600281a1075e 0xc260ac56b1829 0x83c39681d11032))) (q (q (w 0x1d0440a81850412 0x1b9c1918c5f182a 0x1b9e14e856b0ad2 0x1d240ccb151029) (w 0x2fcc4be42138426 0x59a5f9c9a300b6 0x22da571c37d15c6 0x13d470885b30c6e)) (q (w 0x682708c70f0906 0x43c60f41a18f1e 0x32aa087c7530e36 0xa5c2de47538a16) (w 0xd42e845bd9082 0x15cc49c4035806e 0x240c2118e110f5e 0x1f7c2e286410caa)))))) (q (q (q (q (q (w 0xa5c5788c6b15ce 0x1b0c45d89291a32 0x1574300867b0b7a 0x1e02420c03513ca) (w 0x7dc08b88b71a42 0xb7c16b8b8705b2 0xc5c18d834b1092 0x10e218dc07b00f2)) (q (w 0x2bc631a840b0a96 0xb5c60fc1f700d1 0x32ae184832d180a 0x58603481611bd1) (w 0x1c3c0b0863718d9 0xc6c1a441618906 0x2efa18dc07b00f2 0xc6c42681610cc6))) (q (q (w 0x1dc0e781a7108a 0x1d4c41d41cf80f6 0x73c14e82a1109a 0x10942e0431b8906) (w 0x24a41c68a690ea7 0x1334668873e9077 0x24a449c883b0ae6 0xe7c37085cc908b)) (q (w 0x2efe2ae84f50976 0x2efc49c85711089 0x15c601a89e51032 0x36dc422c74315ed) (w 0x195c2e74bbf862e 0x198c35141a5834a 0xa742b8416182c2 0x6940b08903177e)))) (q (q (q (w 0x2104578831b0d86 0x120c2ae88ad15c6 0x317c60a431b8bfa 0x15a437386e11032) (w 0x1b0c438892912a6 0x69401a89e507a2 0x30540d087408ae3 0x27942b285690ad6)) (q (w 0x37220d0c1a5006a 0xed406a85658022 0x1b8625d84bf0772 0x9d42cb80bd01cd) (w 0x22ec04c82a30922 0x69c3d787d911aa 0x72c1c28031033a 0x82439485c503a2))) (q (q (w 0x14c02a8815030a 0x15ac26f81a10652 0x24a448189530ad2 0x19ec2b886c310e2) (w 0xd44f2860107a2 0x11c42d34055834a 0x235463088888343 0xa2c15086c31a6a)) (q (w 0x157445685fd00aa 0x13d437040558636 0x15602a8d3e8397 0x74631a816715e1) (w 0x22ea02ac0551a75 0x25f2104cbbf18d6 0x16c4d18347027e 0x20ec55984cd19a2))))) (q (q (q (q (w 0x195446a81cb1272 0x22ec5df86e9136e 0x180433d86c318d6 0xd44f2848303a2) (w 0x16e367833d034a 0x16c61b82091031 0x120c0e886010cf6 0x2d5c19e803513ca)) (q (w 0x7440e785bc80b7 0x45460f41cb8906 0x58448141cf85ae 0x58624181d10d86) (w 0x17f402a81cb00b6 0x73c4c4405b915a 0xf5c34b41cb8612 0x7462bd8cec839f))) (q (q (w 0x7440b0405b80b6 0x22b42fe805b053a 0x206432a8bf280b7 0x21820b0c6cf0dd2) (w 0x826480885509be 0x14ac2cf843d131d 0x18d4205847f0872 0xc943718bbf0b9a)) (q (w 0x137c5d18bc502c2 0x1b0c4d38c6b1176 0xcf430083d10cf6 0x69401a89e5053a) (w 0x17f4571820916ae 0x58602d8055115a 0x32ac18b89b711a9 0x2b8431941a58396)))) (q (q (q (w 0x1fec45d8d1915ce 0xc6e0be8a888397 0xe1412e82a311aa 0x654248848f012a) (w 0x11fc21c8c7d0a56 0x69403386350816 0xf4433d81cb05fe 0x69641987fb0c02)) (q (w 0xb6408b89850d45 0x22ec19682ff170e 0x694145829711aa 0x240c26f8ae3178a) (w 0x17f43a586c3134e 0x2d5c0b0805b115a 0x34fc02a805b0412 0x102c23f843880ab))) (q (q (w 0x58621e85cc80b7 0x171417684230f65 0x2b9c14e82530306 0x6960078a948307) (w 0x34d202ac0551a75 0xd220e5c55d1c1a 0x60a03cc07900f6 0x240c35588bb1a32)) (q (w 0x1b0c3fd8871113e 0x49417d407b8c02 0x2b8412b82530846 0x346414b8ae70b8a) (w 0x21c444f86ab1176 0xcf436786c30ff6 0x22b402a867b00f6 0x2294573889080ab)))))))) (q (q (q (q (q (q (w 0x60e2098df080f7 0x168a12bcacd1651 0xbee4be847102a2 0x337a21ccb51071d) (w 0x27f400745718caa 0x1546b945bd822e 0x10f43cd82fa80ab 0xbee5d1859f1346)) (q (w 0x88a319c1150a49 0x2ca232ac1f70326 0x90432a4697916e 0x329c4944655860a) (w 0x1b8629586c3122e 0x6345fa8a6d02f1 0x26f4373ccb10dc7 0x15740fb899d0dc2))) (q (q (w 0x157402a85f30d2e 0x7dc37346e19a76 0x24844338ca68dcf 0x34844de86e7121e) (w 0x339403446e790d6 0x205620586128f5f 0x97240cc1150a51 0x210603487430272)) (q (w 0x1eba430c3e10025 0x4ec16d490f902a 0x20542ad498f822a 0x3c6584815931e) (w 0x263e08a85290822 0x102c29481171961 0x20540fc898f0ab6 0x201240ac55d10c2)))) (q (q (q (w 0x2ca24c7c80b0a72 0x157437086e7102a 0x32c2370c0550be6 0x15245c589bd0022) (w 0x1a82373c55d10c2 0x104438a8485161a 0x45c68985290602 0x7dc03388611962)) (q (w 0x1b8c2ae82570482 0x34ec2ae825703ee 0x1542f986e10dce 0x1b8e2058c7c8dc3) (w 0x1b9e48b8a491251 0x185c31b82570d86 0x157402a85f30dc2 0x1c5636488da8dc3))) (q (q (w 0x20566e480d1097d 0x2a12544c4131039 0x2bc6209837b15da 0x27ba370c6e10e95) (w 0x645dd4b0d8e1e 0x34428b84ba9777 0x30561f08010977f 0x105a630c12b0a49)) (q (w 0x7cc2918dcb00e2 0x19c18281930446 0x1b844564c6b937a 0x195631b86548dc3) (w 0x35ca615c0af1855 0x10943d946e18dc2 0x274c1068ca710ee 0x24a437384e30716))))) (q (q (q (q (w 0x1b0c3fd8871122e 0x180402a85f30cf6 0xc0c57b47b39ae6 0x245a658c32d18db) (w 0x337e02a85f30d86 0x1dc42c83a707bd 0x119c5aa407780fa 0x131c26b89391b8e)) (q (w 0x119c25d407d8a92 0x15242bc84ef1b8e 0x1b0c03e8dc290b3 0x1b8402a85f310b2) (w 0x149a03eccdf0f66 0x104c57881150aa2 0x35841a68d1299cb 0x2fd423087fd0d42))) (q (q (w 0x167c31b824103ee 0x254c2f9852b159a 0x34fe2088010869b 0x37dc3fe4d61939a) (w 0x1ba4320834d1ac2 0x25645718ce5062e 0x139c37080550f66 0x337c03e86c312a6)) (q (w 0x2bf43458c14869b 0x370c1a685bd0ffa 0x254c2738ae319ca 0x1542f986c312b2) (w 0x1f466f87b30dc2 0x231c49c40558e96 0xd3618b827680fb 0x15645680551ae5)))) (q (q (q (w 0x78a345ca530f89 0x31fa370c2b50326 0x18cc03447b38026 0x2fd468987ce8c67) (w 0x2f3a463c1f710c2 0x22dc1eb88c70cc6 0x7dc16d48c78a9a 0x1f3c2088a2099bf)) (q (w 0x33964308c15179e 0x22f43d786090a51 0x4c449584df0e5e 0x10dc31b83d704ae) (w 0x21d4463895519ca 0x14ac4b788370ffe 0x25b46b486c911de 0x3052304c96f120a))) (q (q (w 0x7e416d811507ae 0x33964de8d210f9e 0x18244b78d6983be 0x1544b78b8900aa) (w 0x61c2f988a08c13 0x302465382531232 0x28843e74d73917a 0x35cc3a1842b18fa)) (q (w 0x14ac09d83d710c2 0x25bc16f86c512c6 0x35ce60a87ce9443 0x258c6908db7937a) (w 0x37e26f8c96f0d8a 0x185c11086dd0d2e 0x25b44958a211be2 0x25bc16f86c512c6)))))) (q (q (q (q (q (w 0x45c0fa87ce9443 0x10445e741f58a3e 0x18dc43081f50a52 0x25bc362896304ae) (w 0x95c31b88611b6e 0x25bc36289631442 0x1544b786091712 0x7cc0c88b2c8c13)) (q (w 0x173422182fa9443 0x5440d042fb8ca2 0x1cc44d183290f36 0x25bc46381de8343) (w 0x336c2958ccc8887 0x231e16587ff10ea 0x5d60ca8175121d 0xa8c46b817d1721))) (q (q (w 0x124404a817504ba 0x1b740e38617070a 0x20dc3ff8875118e 0x137c17f824d067a) (w 0x14ac36289631c2e 0x71e4ad88a1186e 0x10dc08b88610f9d 0xcb46558bdb170e)) (q (w 0xf440e348c785fe 0x182402a896d0bfa 0x17cc0cf8918838f 0x67e02a896d038e) (w 0x17cc48c82f913a5 0x67c13d828b1142 0x1b144b188c711ae 0x110c4aa886b09be)))) (q (q (q (w 0xbfc4b7896d0a56 0x35a402a892b0c12 0x182417f805512de 0x71e0fa82da833f) (w 0x94a0cfc6ab033d 0x228457381870db2 0x22f455489190be6 0x37420fac96d09be)) (q (w 0x2e1c098811715e2 0x7d46aa832d17b6 0x255457186c512c6 0x18244ad896d0886) (w 0x1540cf88bd12de 0x329c48c42f98a56 0x7d414b88a10be6 0xbe418088b712aa))) (q (q (w 0x22f44b7860912da 0x67e2958055033e 0x18dc0fb8861038d 0x24ac56681df0602) (w 0x1544b78609033e 0x1f3c31a86e2833f 0x26f46728d210606 0x25bc304819f03be)) (q (w 0x1544b78b8900aa 0x71e2bd8bce833f 0x1e6c238844102c1 0x14e45d1859f1346) (w 0x21d4495833b1c2e 0x22f217cc55d0ffe 0x255417c86ab1952 0x241414e8c37038e))))) (q (q (q (q (w 0x67c4ad896d0cf6 0xf4402a88a112de 0x71c0cf42f98bfa 0x38449d41c780aa) (w 0x2f3c1348585027e 0x235c18b828b034e 0xcf42ae8bdb05b2 0x35ca070c2ff049a)) (q (w 0x45408b83d715e2 0xa5c0fa40e181c2 0x16844b180e1117a 0xcec29c8ae30d8a) (w 0x1544ad896d1256 0x2f3a070c19f0aba 0x34445af41f58b0a 0x24ec6168b510887))) (q (q (w 0x18bc31885c503ea 0x22f40c3829715ce 0x2554070848b0d56 0x1ffc43a82f9038e) (w 0x25bc0cf855d12da 0x17f41e880551142 0x38602a896f1712 0x24ea17cc651137d)) (q (w 0x25544ad81f514fa 0x3842f98919038e 0x15602a819f0aba 0x16ca070c6c31271) (w 0x29aa0cfc54b08fa 0x63c45b8409137a 0x286452f41c78326 0x7d627a84bb073e)))) (q (q (q (w 0xa9469383391089 0x33543a1809504ba 0x105a204c52b0a96 0x11dc67c46099b96) (w 0x102429281150f56 0x2d5c0e381f501c2 0x1546ba85f70bf2 0x21f43648888838f)) (q (w 0x1b8e27a84ba8813 0x1b8a0e3c1c70e95 0x1eae27a85b307ce 0x9920e3c1c71a75) (w 0x6a419446e58dca 0x2fe405287310e36 0x285448188bb0fe2 0x297c361864718ce))) (q (q (w 0xe1466a80350ae2 0x13344188025071a 0x22dc10081f501c2 0x1eaa012cd750a56) (w 0x1542fb80250e26 0x2fc40bd899e83eb 0x5b40fc817915c2 0xeac0ce8a6b0526)) (q (w 0x3484481883b1176 0x191c6338a19142a 0xd452f8d270d86 0x26f40fa80e113ca) (w 0x35d42fb8b57004a 0x34ec3a581c700aa 0x2583a2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372529668),(4,999919526484476058),(5,68723235266605),(6,12396711969873451384904),(7,1687699),(8,1687715),(9,1687747),(13,1080970574069645424),(14,557140423262763411513529344136),(17,188186834760201105790816354310),(18,5152346128015425344555334522896511),(19,855784546662424742),(20,292766964886396967),(21,270246767524896803),(22,6815166954715717609036165467930656),(23,106663500726279),(24,145140366901257),(26,843783),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(32,954869236425367636),(34,145138219417609),(35,145140367032329),(36,13423018121),(38,11275534473),(39,13423149193),(40,12080996517),(42,9372063014658829500635),(43,15089778950057228369924),(44,130306960498860),(45,596758434229871182594478514372),(46,1148520721666203814),(47,1148550412104114359),(48,64684652648380759041949842),(52,13691617436),(54,14942214005766452543494),(55,563016478237302820),(56,113812473921682),(57,1121528812863496361),(58,94569476980901),(59,963826951012294673),(60,35738289111057),(61,837768498012586042),(62,14362820694),(63,16118471665027722502496899308154044420),(64,3800322047248498597929),(65,292766964819337252),(66,562985691240636452),(79,562980743303897113),(80,414379549934198809),(83,10182836931263069331474),(84,10182981046451145187346),(92,98966449619093),(93,954862087519248530),(95,68727060471849),(102,1148548761762881719),(107,100065759912082),(108,117657945956498),(109,117659959230615),(110,117659959222418),(112,14362337366),(113,9371909876321264345110),(114,1013430327111508121),(117,3505277721560429568008),(133,534938005388797035091566414177782688956420),(135,4337617456890683976741180257467438404105977860),(148,1153061708312879291),(151,9445602264933326889115),(164,846777897163456533),(166,7932969249239876427929),(167,29319845722911875658883080),(169,1148524020133863590),(170,1148550412104114363),(173,10625612834976808796184),(174,10625756950164884652056),(176,60480052404303),(178,105563922071704),(179,129758010237125),(180,123158188531868),(181,123158188531864),(184,1148550411902787771),(186,584378731015118026148848926885),(190,17115270955029689704737737296297639940),(193,8670956121172873871555),(197,10773132750418941878306),(202,94569275629730),(203,584364524697841972512619298978),(204,98967590576290),(205,98967590600869),(207,77379554490088964776108233),(208,83817211270733687027493148052182711075061769034579972),(210,13825802280),(215,10846928735012546469922),(216,10847144907794660253730),(217,508967238213836873),(222,100066833784994),(223,126455112851618),(224,126456052383911),(225,126456052375714),(228,1148550411768807614),(229,76775054646251209310044255),(230,1687719),(231,633898146676455121517207363740),(232,123710025195647),(234,4464575972337619755049),(235,15973802190),(237,8597038522894575280291),(239,17047568509),(247,211693924048470051),(248,292768064398008357),(259,752701700135556410725653381160),(260,1008922872884477969),(265,11476992165),(269,1080994768224657576),(279,61026653888559),(281,1148547112294277310),(285,11215908654132681343016),(286,855785096552456355),(291,105564995944616),(292,131953275011240),(293,131954281685160),(299,8670969634171584471212),(310,563012083210788909),(323,572004985794387993),(327,193137990638882247014594314246),(330,46732801286169),(333,117658147291287),(341,869297544701878422),(348,130857454854345),(366,1058450378587398298),(368,486424497642381344),(370,628946084214071732561180844234),(371,265743167897444377),(373,292768064398073901),(380,18445208914385243129858577282233401348),(381,5624939140080568290741132239267611230433357473832917440446468),(385,112163139592379),(388,112163139592373),(390,105565801365684),(391,14228742341),(393,1080966177231274109),(397,2089266472491121455124309776318468),(404,14351918195407746891782),(405,13825998912),(411,1917114),(413,76775017779790702137253977),(416,1062978719642771663),(422,828762947891413055),(423,68010268680583499793031353),(428,2555858464789129534723152861593606),(430,3219781),(431,103913848504373),(436,1144019870952095912),(442,140202699612355),(443,74961887183172110514094142),(448,414379549934592067),(451,1148550411634155686),(455,11953868503918762827842),(459,1080966173539663932),(460,8855473083361713447036),(461,116561924366530),(462,116561924391109),(464,396364600863907862),(468,1062978719441445071),(471,12027664488512367419458),(472,12027736546106405347394),(478,116560715817044),(483,963883583378350274),(484,1035941177416278210),(485,1035945575462789314),(486,1035945575865450695),(487,1035945575865442498),(490,3579091739247060246597),(491,132507057873052),(492,1071986469458370723),(494,15436726374),(496,1085497268340744399),(498,37222765409875244695827945095588642952),(501,779216205366214819),(502,9408924974309382127772),(503,990912328102264981),(516,12483493912),(526,67707742059755866119766074),(531,8560212598639050645640),(532,8634031099580316450922),(540,802213558460706178245289640005),(543,100065961246871),(545,1393910922412575845973544562445481487852765188),(563,126457461932231),(564,12483289212),(567,12396644407632502292552),(568,12396716465226540220488),(569,436899197540294678),(578,1008921229322191048),(579,1080987069898670284),(580,1080987069898653896),(586,1058468521871622306),(589,2089303612203088261587729672962052),(592,210470662604424519479910858758),(593,77077655076579184211435710),(600,2535541387423584383492231933329414),(606,8302021239698682855574),(613,9371909869724328730709),(616,1117015867253129305),(620,140204444532860),(628,123160135155924),(630,9445881516151193452734),(643,112161730027669),(650,18776927656597554358921924727409786884),(664,981901275388715101),(681,7181082669),(682,9408843898520100913206),(683,72845197051658138817970329),(684,70125113957525223174865049),(688,1144037465285902431),(690,8191327264457878945938),(694,77077913344507015027425488),(695,409875950441062425),(696,69825901289551),(724,631424684523288057319761051863),(725,68727060791356),(726,7121298996997744017558),(728,633898146602654643770208157857),(731,77379849651506592546889888),(734,1058466323385245843),(739,1080977173286895684),(746,1148554810150887646),(749,132042519879907102740454599138995672760324),(770,508967237542551600),(772,1053962723154034891),(773,8389533764),(781,140204444491991),(790,999917329071677590),(793,8191345281055277408428),(796,16108069098),(797,17115595513197429609962129429813575684),(798,70125667485961969869537416),(807,8744815157811736830106),(810,8892389092256921264297),(827,76775645036653652596768914),(831,864795044384964757),(837,495234654593806081533271539799),(839,9445881516151059235025),(843,8670983146620136677548),(846,77380144857966264442167465),(849,1687676),(858,1008926177526521949),(860,18777597042969886889139085033091497988),(861,1008928377020252357),(863,563003285574426692),(872,12819267636),(874,1071986469458370733),(875,1687703),(880,58337349310489194053025928),(881,1013431976379097286),(882,572009383236919318),(883,116561655332972),(885,126456320467046),(906,109963646050376),(909,14351864145614343290884),(910,7248076835),(911,14499438098204019703812),(912,1541621601013594069809542570573828),(913,14647012050793696116740),(914,14794631044877875544068),(915,15089787958356128956422),(918,3252489),(919,20771641833508919099024031002103169028),(920,14315015698961427202052),(921,65289410679062857581273236),(922,14610163604140780027908),(923,14794640053176776130566),(924,14942204997467551956996),(925,3186983),(926,391847256133115929),(927,1582216129875072045039775274549252),(928,14610172612439680614406),(929,112162871140533),(930,3219749),(931,1947346557761733500107889383178246),(932,8560194582591139020881),(933,17047175295),(934,3252501),(936,8781713157802905927842),(937,6241755204),(938,8191345281054069194898),(942,1947304454500553425822304321011718),(944,3219787),(945,1541591888941272553707278082113540),(946,3350821),(947,3219805),(948,131956429430987),(949,999917878962151625),(951,3350823),(952,3350833),(956,106663500726277),(958,1338767789881998520019520950681604),(959,30790016966703),(960,106663500726289),(962,12628964172837243437454691235851796484),(963,3252549),(965,3187015),(967,3252551),(969,3187019),(970,12483264619),(974,10231593175419907031917733845840163971639955030020),(975,981891382267494490),(976,1947341606001797778061369811271684),(978,3187039),(983,8080592741425252499626),(984,3579082729849251962909),(985,15034073184),(986,3187055),(988,873790697559441448),(991,1035934577795940454),(992,873787398353469464),(993,873797294629208116),(994,900826588974825544),(995,1148550412104376539),(996,1053948976305422442),(997,1148536666665377993),(998,14630748267),(999,1144020968852832382),(1000,1035949974515990728),(1001,30789882634260),(1002,986391685037899933),(1003,3800466180030908244041),(1004,1148594558451811162241908863297452767048679428),(1006,3247018800928868474900),(1007,463901551099191332),(1008,1153061708111790204),(1009,9408897943914786971846),(1010,48384350740502),(1012,563009333223759925),(1014,1062978719441445059),(1015,38387564173822682861314125),(1016,572017631654584351),(1018,1148547113099509926),(1019,544968543952085028),(1020,628948501622795421774169227326),(1022,106663500726396),(1024,64382716206256697879199880),(1025,14630748219),(1026,1008912980031717472),(1027,873798394140835894),(1028,873803891698974784),(1029,954869784503271508),(1030,999919528363860122),(1031,963876983758012502),(1032,463922444504834121),(1034,8191327264457073377433),(1035,72544035543945052127920296),(1036,999919527357014173),(1038,130857655943341),(1040,1058466322244468931),(1042,131955221348420),(1043,8781708647608557986005),(1044,819738703185780789),(1046,1080994768224878794),(1047,1071983717927633042),(1048,544986138285875268),(1050,544982289525317702),(1052,67707741978670179422249049),(1053,1117010369560150093),(1054,1153061708111790287),(1055,1153061708111732943),(1056,66800678647564632935727268),(1057,8855446083757605028049),(1058,8670956115124821647541),(1059,131956026089584),(1061,1040449724912836774),(1063,140754602934471),(1065,102265051635863),(1067,105565599539264),(1068,8486515704233505497288),(1069,58035302341014279991033914),(1071,14631419994),(1072,1085497268340744387),(1073,1523839),(1075,1035951066443391061),(1077,123160135106733),(1078,121508518387858),(1079,999919527357005970),(1081,106663500767381),(1083,48384216432669),(1084,819747501359702073),(1085,2292100472652267710702864497246212),(1087,1062978720179642575),(1095,128656686465170),(1098,954862088324022309),(1105,9150449851756031451193),(1107,1008923978503004246),(1108,72544183289049822015160372),(1110,2081002),(1113,16108044356),(1115,123709890977964),(1120,9150449851756030926901),(1121,72544183289049822015176758),(1126,62129789599789),(1128,41210124826677110246101892497390469272),(1152,123151611265041),(1155,1008922878186070088),(1156,8634085149369223168093),(1159,71335294313368899676373162),(1161,2039860),(1162,102266058326173),(1178,9372026976514685665375),(1189,71939794188732401416683675),(1192,579425459516347146458310197342),(1202,74962256307222364193259588),(1208,1117015867253227609),(1209,864790092622274615),(1210,864791196093849657),(1211,16108044397),(1212,70729244560189445351637045),(1213,1053963822665654466),(1214,14462598659850004201478),(1215,128654941069364),(1216,2089281327771555914135819929124868),(1217,986402131136774339),(1218,8080606259921722556562),(1219,1040453574143418569),(1220,869299194237984922),(1221,1148538865957069002),(1222,1148547112361484495),(1223,67707668191693884584075357),(1224,111063829340231),(1225,1067459227311104173),(1226,1351788),(1227,1071985916615409820),(1228,1541626551262151142884897198227460),(1229,115708633757849303062952939926953771712516),(1230,1062978719374139562),(1232,62129588461606),(1233,14499483139698522718212),(1234,1071986469458632911),(1235,15033426016),(1236,15034171488),(1237,17047486560),(1238,15033917536),(1239,81919791005781),(1240,1071985916682657962),(1241,60480052453449),(1242,932356736383549611),(1243,463904850238169129),(1244,1071985918763180234),(1245,391847256200241177),(1246,999920078253678739),(1247,2089303614319446410256819423412228),(1248,7584178244),(1249,8560262138234951237668),(1250,60480052191273),(1251,1067474072664383642),(1252,75264524615078472987492548),(1253,1148554810352320734),(1254,1071985917487964323),(1255,1958087),(1256,41210956487186993291531205094705529025),(1258,247727119315271700),(1259,119859250700378),(1260,968391031363518614),(1261,72846303896839356083912840),(1262,106115691372671),(1263,56630755123279),(1264,1040449725718405270),(1265,66524144902149),(1266,5),(1267,1148538315932745878),(1268,633900564638729786918658711745),(1269,1013431976647631002),(1270,1058467972921188506),(1271,77380144655277889508679840),(1272,1148541614467752086),(1273,869299193969549462),(1274,1148524020402397338),(1275,5906276357),(1276,1148550411902861468),(1277,1058467972921286810),(1278,1058466323385409690),(1279,1153061708514418895),(1280,8389533732),(1281,1062978719373959331),(1282,1058466322579882036),(1283,1013430327178879126),(1284,164713781164942721221635172343550213931012),(1285,1071984270166909129),(1286,1153061707843354831),(1287,1148521271623344282),(1288,1071984270166646953),(1289,869297544769233046),(1290,69826572509222),(1291,1035945575462174758),(1292,69826572509254),(1293,1148524020133961878),(1294,572019281593229374),(1295,1058467972988493971),(1296,636374026570346760601007923363),(1297,1148554810352296158),(1298,13825949754),(1299,13540252447865626034180),(1300,3579082731499056455712),(1301,66526292647941),(1302,8191327264457946112150),(1303,8302007728900203421846),(1304,116556353429509),(1305,1148550411701772489),(1306,62129789476909),(1307,68010047216050380687458440),(1308,1153061707239137463),(1309,77380661380308926490812592),(1310,70126220762172394527023240),(1311,128655746375744),(1312,9187514495933093601479),(1313,869299193969451174),(1314,77077323035183657678020761),(1315,70126220802705891154796680),(1316,7248453705),(1317,61028801634383),(1318,88255385108873683681992741),(1319,10323059660070949977251214507322943974006377725956),(1320,8707921659766498492578),(1321,463922444571959369),(1322,3579082729299831595033),(1323,4612172442925433028637),(1324,10847171960179152715815),(1325,4612194960923569881133),(1326,139654083879024),(1327,17047617648),(1328,46734143561769),(1329,1785983),(1330,62129588314185),(1331,2080986),(1332,9150548947436749684804),(1333,139650997174418),(1334,16040386663),(1335,16107651184),(1336,3579091737048506703897),(1337,76775645018617812804952158),(1338,986405430141468826),(1339,391848905400557599),(1340,391843957598109721),(1341,292764765124861984),(1342,463924094242054217),(1343,65289410679062857581273238),(1344,972895730032459922),(1345,121508518387863),(1346,1085498367852232860),(1347,7181344845),(1348,1071985918628880557),(1349,292766415130648598),(1350,8389238857),(1351,77077212341207866380173498),(1352,631421661544606689548570247354),(1353,77378373745326066475860128),(1354,113260973146152),(1355,508966138030923824),(1356,508967238280945737),(1357,8191322753161133211794),(1358,70730351788226115544473747),(1359,1121496923871953046),(1360,140754602934383),(1361,113262449844374),(1362,76775054691294352141205650),(1363,9445881488104787468361),(1364,50583441154121),(1365,68727060734025),(1366,1148554259388391544),(1367,508967238280683561),(1368,423386749323370521),(1369,544987237797502998),(1370,1040437629546848425),(1371,74961887246222505297461310),(1372,292766964684890131),(1373,83019436851287),(1374,4464548966684787482649),(1375,30789882683412),(1376,103915929772194),(1377,7969930299079092404295),(1378,4169256925423215099912),(1379,4563836969),(1380,628946084214071732561113473187),(1381,544992185599729686),(1382,121510733455532),(1383,7248257069),(1384,130857454854350),(1385,60480052191267),(1386,3579091739248066535445),(1387,9408879922918737649830),(1388,544986138151395353),(1389,32989107363881),(1390,4169401061505099178013),(1391,382836758209134617),(1392,3758530605),(1393,15638159557),(1394,572010484829167638),(1395,7248191529),(1396,128656686538949),(1397,8265136757100646998196),(1398,16040648807),(1399,4464621025928227291209),(1401,62129588461638),(1402,83017289105463),(1403,8670956115124821655739),(1404,140202162544790),(1405,628946084214071732561113546947),(1406,1071985916682657955),(1407,3578961118364319522841),(1408,508966136890007593),(1409,13825663122),(1410,7584178212),(1411,1613932),(1412,9150593986731289845845),(1413,7583670308),(1414,72846082535912671397879968),(1415,34155954870290006558810185),(1416,70730351788226115544768659),(1417,860282098304696475),(1418,490928097672495149),(1419,869297544769233062),(1420,631414104577498344616004731026),(1421,17115575208504905251154860534378053636),(1422,119861129748566),(1423,72846377827951733141864608),(1424,594280740356715598430746640452),(1425,4169428084752130842692),(1426,725115278295793720),(1427,77078171666487937311948987),(1428,8670969634721742938284),(1429,855787295843999891),(1430,77682376290325531360313508),(1431,1148520721598955670),(1432,68727060938832),(1433,1153061705090981983),(1434,140203907735703),(1435,53332488659017),(1436,1153061708514181271),(1437,981894677178040405),(1438,7084387493899038818342),(1439,436899747228983364),(1440,436897548205678624),(1441,391853304453718041),(1442,4464575988282216226838),(1443,1040435979876753577),(1444,544987237797257241),(1445,17047388244),(1446,1053941830084010149),(1447,544983389372465174),(1448,423386749323485251),(1449,56826302738952798155849876),(1450,1013430327178879174),(1451,14228119636),(1452,60755311598650549368701076),(1453,631424382291869182459486134455),(1454,7969898772228406386757),(1456,140203773452439),(1457,1153058407294771353),(1458,1148539963521687590),(1459,1121520017173307590),(1460,9445854480807251869865),(1461,1148547112495603902),(1462,1153061707440644286),(1463,15705210964),(1464,116560313409685),(1465,14631256189),(1466,119860995530836),(1467,508965588677877833),(1468,968378385838825619),(1469,1148548761561784510),(1470,1148550412170879122),(1471,65289853509026811628535944),(1472,90713736282165),(1473,139650460000314),(1474,1117009268773986491),(1475,1058450378654703779),(1476,17047175293),(1477,1058469622255935695),(1478,9445854480257496055977),(1479,8633940986351250538549),(1481,14362984534),(1482,594278926082335268977787994182),(1483,131957099831405),(1484,8389484612),(1485,1144042962441273470),(1486,8855491124151589601404),(1487,15705260157),(1488,1035950524204638402),(1489,3579091737048842248221),(1490,122609439637699),(1491,15704998013),(1492,1085498367583789254),(1493,127008023044258),(1494,292768064330965030),(1495,1053942376751988790),(1496,1053948976305422461),(1497,128657222770774),(1498,13825671192),(1499,3579091736499086434333),(1500,8560293671679284551816),(1501,8707921669112951423148),(1502,864790095776915513),(1503,5030592245946530158938772884086931),(1504,8043744303012364673108),(1505,50583441154125),(1506,53332220223565),(1507,7181017129),(1508,53332622901265),(1509,16040845475),(1510,1080987070099226717),(1511,17047339134),(1512,139654017572990),(1513,14315051718962084749330),(1514,4612194960923569856553),(1515,15705227350),(1516,8855491107651666583633),(1517,869298094726373530),(1518,968378385838825625),(1519,4612122919274195558473),(1520,1085494517078212771),(1521,941305654743367768),(1522,884741),(1523,999917878961954969),(1524,436899747094503449),(1525,118780540864369113610452996),(1526,1085496718383702214),(1527,62129789739085),(1529,760190379412465274497683776122182905763226390841354403844),(1530,1071986469458256035),(1531,8744806156658789417129),(1532,414379549934395411),(1533,13825916982),(1534,77380144799411771832705225),(1535,2555821323262962247516906628186118),(1536,127558852657350),(1537,98967321804908),(1538,7121289991998452179101),(1539,963143647135820406458475921412),(1540,9371810779537410564153),(1541,4611978786491785977888),(1542,17046667323),(1543,8404615763150392786267186635441152981788285517828),(1544,1349327128194097621254333777523392255937789956),(1545,119857573224594),(1546,1085497268340744355),(1547,117570471166451539324747780),(1548,1121518367435841689),(1549,58640023550306512717234322),(1550,2080827),(1551,1058458075168858268),(1552,423386749323091987),(1553,999917329072120009),(1554,140202699579559),(1555,970574310756137012088499470342),(1556,3246910714537811582984),(1557,968391028209033363),(1558,9372063005311704744025),(1559,13825900596),(1560,139650191564854),(1561,37782510824075525962006553),(1562,13540261456164526620678),(1563,8388976681),(1564,81917374799913),(1565,70125519893996081396629640),(1566,130857386434599),(1567,508967238213673033),(1568,414379549934395421),(1569,436897548071247901),(1570,14647093112288856678418),(1571,579423041849062757504434585747),(1572,14314961658515886014504),(1573,1035897741606002758),(1574,2292152470062705267505270049783812),(1575,3579091737047499776021),(1576,423386749323518019),(1577,508967237542584389),(1578,436899747296051231),(1579,9777116656828877504516),(1580,563016477834649641),(1581,6936804533563641110676),(1582,13624737989),(1583,60480052076579),(1584,999920078253465757),(1585,499930348118155272),(1586,4169450602749328105513),(1587,7584202769),(1588,62129588052009),(1589,39216972509214149184845335527607869609),(1590,8670956115125022998715),(1591,1148547113099706558),(1592,70125667436420724566597785),(1593,270246767524782099),(1594,30790016950294),(1595,544988887333396550),(1596,132507192090775),(1597,1148544913002586302),(1598,1062978718233223331),(1599,123159128326240),(1600,15033409632),(1601,1148521271623344298),(1602,963140927015837300539846164486),(1603,104466155413658),(1604,414379000178581529),(1605,574473699433001613256558190728),(1606,131957099831408),(1607,1144038015377268862),(1608,7248191533),(1609,68725651284013),(1610,8486331036854419472534),(1611,3579091736499086352409),(1612,8855310942778535420013),(1613,1724175665335251888982071854546948),(1614,58830784684073),(1615,1148554809076883643),(1616,1153061708111863998),(1617,16108044400),(1618,423386199433338905),(1619,66526628192329),(1620,562985691307745321),(1622,7158147440902082281540),(1623,8670969635271498817722),(1624,8670956115125022974135),(1625,1013432526134952063),(1626,1004369243196268566),(1627,3431477241615212781604),(1628,571992890562502694),(1629,1035947767908507733),(1630,65289890294415920855195784),(1631,119859787874450),(1632,17115717210137279049449256822809690116),(1633,77682892866741631346016448),(1634,117659959255191),(1635,1148554809278423230),(1636,1148541614736023739),(1637,4169450585156001128495),(1639,48384216375325),(1640,3247009798679496687645),(1641,48384216539213),(1642,544986138285875220),(1643,544982288182976537),(1644,8006855319020033466514),(1645,1541621604640814286542195166150660),(1646,423386749323370527),(1647,1058449279075852442),(1648,68010268698602296349024441),(1649,8781708647608423366811),(1651,1148550412104376542),(1652,72846562340426815028764842),(1653,8892402629446632571036),(1654,1687679),(1655,3578961118364051087389),(1656,1071983718800384166),(1657,75264413970655471931408546),(1658,9187564034978299257016),(1659,8633923006041897058458),(1660,2080974),(1661,563003285439946777),(1662,17047339133),(1663,17115392637106702296086857554459754500),(1664,873800593164091517),(1665,990912328102273171),(1666,7600806238377971490869),(1667,292768064330965014),(1668,14462751801482010001480),(1669,18610835009308336381578962550992797700),(1670,58638879653950680350498836),(1671,562985691307745300),(1672,562980743303954461),(1673,986391685037899923),(1674,1049443179064270998),(1675,16644915320),(1676,98967321804837),(1677,128658296512614),(1678,1008922877246545978),(1679,136355146342520),(1680,1058467972988494019),(1681,8634040106774604603463),(1682,62129655504975),(1683,1917055),(1684,864793395117490300),(1685,1008923972597653593),(1686,131957099823140),(1687,1053941280126509124),(1688,1008922878186299481),(1689,9372026952322342961277),(1690,1144037465016729695),(1691,98967321804868),(1692,70730646913609991648428120),(1693,15436079206),(1694,900788102779117649),(1695,129207314768035),(1696,68726657818665),(1697,534854176828936405283429826696),(1698,65300292904568686008096193932364480516),(1699,72544183289049822015258688),(1700,842268249215500451),(1701,1080977173287026800),(1702,76775054691295451652833426),(1703,123710025195715),(1704,131953878605936),(1705,1004423127924138146),(1706,9371765743541136859193),(1707,16644522104),(1708,122610245099715),(1709,1053955575522803858),(1710,128656686203026),(1711,17047175292),(1712,1071985918628815011),(1713,64080226505939357669204055),(1714,614085665180629923090601549913),(1715,9187478466035421986971),(1717,1004423677881049235),(1718,17046683707),(1719,17047175294),(1720,2080954),(1722,17047683192),(1723,14295875636),(1724,13825949821),(1725,1687611),(1726,1687738),(1727,1148547112361484474),(1728,106663500800151),(1729,1144046258828411005),(1730,136351925117048),(1731,8486322021405873913912),(1732,17047175226),(1733,140203773485242),(1734,16040845507),(1735,76775054641736061723590748),(1736,544992183921860649),(1737,77077728922103923607298239),(1738,628946084214071732561382187227),(1739,614082944839245334449327145028),(1740,628946084214071732561113473197),(1741,120410080493663),(1742,1148538315999994054),(1743,5608368692594414641205),(1744,7896026217646117584958),(1745,1153061707037999319),(1746,1004423127924138190),(1747,680110070495371349),(1748,139654083887172),(1749,74961887183174310477234300),(1750,1062978718233223341),(1751,1013431426891686082),(1752,113262449852599),(1753,113262181187739),(1754,127008559980710),(1756,8634085149367947952196),(1757,1013430327111753878),(1758,3431387164674863005725),(1759,13825982647),(1760,118477608298061224646672390),(1761,8486466154186136076376),(1762,74961887327304892923986014),(1763,1013430877136019658),(1764,8191327264457073377426),(1765,14698504387),(1766,74962034712087604405026876),(1767,98967321665604),(1769,128654941421636),(1770,9408830389920308936850),(1771,6198664517249993113665),(1772,8634085142771884965977),(1773,8486502191234794717334),(1774,1035945575462174830),(1775,963883583377711193),(1776,74962034856220380506062916),(1777,77077323030681707787894974),(1778,16644685944),(1779,8191340761511590461594),(1780,633895728345142005594366247072),(1781,999919526551707802),(1782,999919526551707795),(1783,1080992561751711814),(1785,963880279742406727),(1786,77078171621434346637320360),(1787,120960977428627),(1789,5152346130130824023819818678747296),(1790,918840439406518426),(1791,999920628009615517),(1792,1049460773398061206),(1793,465520467574573498580266328121),(1794,873798943896707223),(1795,72544183262020521629155434),(1796,968384434159239314),(1797,7933005284633897877655),(1799,869298094726373546),(1801,127960793235004128753373279638735764455428),(1802,105563922063512),(1803,8389304397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1846902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15242d9847719d9 0x17dc01281d10a02 0x2352012c0550e26 0x9e18b8321004e) (w 0x1c7c314809b0e61 0x1c9c11a81a90d0a 0xebc3c687910f16 0x71e248848f070a)) (q (w 0x29ac0c981f702f1 0x71c29589bd1652 0x28742b58d270306 0xf4425380270dd2) (w 0x137c43888330ff6 0x6744b3864717de 0x1ba4152834c838f 0x38c69a80bd14e6))) (q (q (w 0x2854234819d038e 0x254c3238ae31432 0x2d5c36189671206 0x1ba40ce8026838f) (w 0x259c4818647142a 0x34ec0e3855d0d86 0x17dc6ba80250d5a 0x76a013c0550bf2)) (q (w 0x60c2de8a8103f2 0x3b444441c789e2 0xabc0238c4f02ae 0xca413b87290e62) (w 0x134c2568571017a 0xc9419181c701c2 0x72c53986e9062e 0x11a41cf8d2715c2)))) (q (q (q (w 0x6745718bef1432 0x1aac45d82930b9e 0x21c448189530c8e 0x1b0c4b387fb1066) (w 0x9c69d83d1038a 0x35d42fb85f9004a 0x7e40bc402580aa 0x71e1418264804f)) (q (w 0x1aac4f581630171 0xe5423e84a50b6a 0x1b820e8c5010a92 0x11f434380690462) (w 0x41c1fa80b508c2 0x76e15a81630096 0x1d2a0fac28d0dc9 0xad40ce88d5162e))) (q (q (w 0x76e28581da864b 0x76c44481f50649 0x35d437180e10952 0xe7c2ae89670c8e) (w 0x157437141db833a 0x15c3d1854683eb 0x335408f88cd064b 0x25404680bb08c2)) (q (w 0x12c083810507ea 0x164c15e81630a16 0x1b3c0878728869b 0x3a43e98123008e) (w 0x28c14c8c8901ce 0x12a41d5834d1112 0x38441d84cd0ae6 0xe7c0ed88bb03ea))))) (q (q (q (q (w 0x14645718a19142a 0x17dc1e885f9038a 0x20cc3fd80251aea 0x1b0c4b3864710e2) (w 0x214a073c05516ae 0x14410e8cc51c1e 0x58c02581e3020a 0x141c05c823f057a)) (q (w 0x1aac4f584bb025a 0x2854252839f033a 0x14042a48ae31432 0x17e42ae80e703a2) (w 0x1b0c4b380250bee 0x15e4371405180aa 0x9842d688d481cf 0x43e18b819d017a))) (q (q (w 0x58c0258a431979 0x131c26d8889057a 0x39c070810f095a 0x1ba41cf819d062e) (w 0x259c3238a19142a 0x17dc2fc86c300a2 0x34ec01280551aea 0x39e361896680a3)) (q (w 0x2b8c50c88431585 0x34ec27e855d01ce 0xeba091c04b0d56 0x14c3c7887b070a) (w 0x2b4c0d68c110e82 0x7464ee827080a7 0x235402986ab1251 0x286450a819d03a2)))) (q (q (q (w 0x22242b4856b17de 0x1fec419887112a6 0xf440e286470d86 0x34ec15a824d094e) (w 0x1ff2029c12301ce 0x60c17f85bd170e 0x1ba4693874b062e 0x34ec32386c315c6)) (q (w 0x31f2029c05314be 0x1da453586830c2e 0xfd40c185bd08c2 0x28641cf8d270e96) (w 0x191c02584fd15c6 0x14452f86c312b2 0x39e02a85f90bee 0x2b642df85950d05))) (q (q (w 0x2d5c051849315be 0x13ac50c839f0396 0x254c44488bb0532 0x48e69d86470d86) (w 0x7e416f8b8102f1 0xc5c2de87fd170e 0x1ba40ce874b0306 0x191c50a829915c6)) (q (w 0x256444488bb12c2 0x297c09186cb0d86 0x17dc2fc80e700a6 0x15402880251aea) (w 0x39e08786e880a7 0x191c50a84d3095a 0x25644a98d351272 0x17e40298a5f0d86)))))) (q (q (q (q (q (w 0x14401280551aea 0x943b58bce804b 0x1542fb84f50af2 0x49c24687a080a3) (w 0xbbc3f482550842 0x1ffc43a89051812 0x81c3444053917a 0x268c3b8841b0d06)) (q (w 0x2b62087c7a70f5a 0x33e2091ccd70db6 0x254248852b1716 0xaec0cf874304ba) (w 0x7408241cb8a16 0x12b425580bd073e 0x142c02581cb0aba 0x11c075401d8576))) (q (q (w 0x268c3d2872b0aea 0x150c05040eb8e62 0x29ec0a58de88143 0x14642ae80eb0402) (w 0x1a0a075c59307a2 0xca43cd864b08de 0x1ae20e5c7311346 0x3040e5826d02fe)) (q (w 0x3ac25684ab018a 0x74445829f0142 0x133470b89df115a 0x1b2435588ef1256) (w 0x17e40e289050e26 0x21d46ba85f707a2 0x164c31288370ffe 0x25a4500817b15c6)))) (q (q (q (w 0x24ec4b7895b00aa 0x2f3a00ec02500a2 0x14ac2ae85b508ee 0x25405e84911566) (w 0x24ac0838105099a 0x1aac0b1850b0096 0x2e2c5e740c5856a 0x24ac248852b01d7)) (q (w 0xbfc12e86ab012a 0x222c26d88ad1712 0x17e400e82b5018a 0x28040bd8d750bee) (w 0x24ec4b7805512d2 0x355200ec02500a2 0x1b6c03282551bfa 0x122c66a8b710176))) (q (q (w 0x3aa062c095117a 0x234062892b0a92 0x142c0258107020a 0x24ec4b782bd02c6) (w 0x2d2446b408d915a 0x1f7416f857517b6 0x129404a80b904aa 0x43c49585490a02)) (q (w 0x136c04f812313be 0xcf4046888b0532 0x1b240c488ef00a6 0x14449d801d117a) (w 0x14646d48a0115c6 0x35d42fc81c50bee 0x18944ad87ff10ea 0x154012896912de))))) (q (q (q (q (w 0x1aac495401d8b26 0x14e4d7825c80a3 0x14e426f85ab05be 0x28040bd86ab1256) (w 0x25a46ba85f90576 0x744aa896f00aa 0x11c0a7408d804a 0x1e943968577018b)) (q (w 0x2af439887351a4a 0x189429c80a11c2e 0x129c028829f09d6 0x1ffc43a83d10a32) (w 0x564312829f05c2 0x293c15288d681d7 0x25416f856704ba 0x12444ef85ab157a))) (q (q (w 0x21d429c80a11c2e 0x28040bd88370ffe 0x189414f82e109d6 0x3ac49d805102b2) (w 0x17e40e2808d1116 0x25bc4ad8d750bee 0x744aa805512d2 0x8ac613408d804a)) (q (w 0x1fe449d84ab0ba2 0x131c28284f106e2 0x2543c384a5071e 0x95449587351346) (w 0x14ac29c853d0a7e 0x6246d48ae30fd2 0x22f460482ef0b86 0x17dc1e88905011a)))) (q (q (q (w 0x20dc3ff88751aea 0x25a44b7862512b6 0x9400e895500aa 0x124417f8148811b) (w 0x137c5008b8902f6 0x35d415a80510a72 0x1464aa896912de 0x280424882510db9)) (q (w 0x3ae312853909be 0x26c2087c1171855 0x35543208263062e 0x6740da85cf11ae) (w 0x1f3a0a4c1f902f2 0x95a087c10f0306 0x157432081cb903a 0xdec1cf84ab0b9a))) (q (q (w 0x260413341d18826 0x78e25783ab03b7 0x12b446b85671aaa 0x2bc04980bd019e) (w 0x7443e78087022e 0x43c49d8c2d13be 0x5ec47788ad0292 0x21d45008ae30d92)) (q (w 0x22f4075892b0ffe 0x17e42fb808d00a2 0x25bc4ad801d12aa 0x9402a8d7512d2) (w 0x60c2de87ce821f 0x7dc5668df683eb 0x102c53a42079a26 0x1f3c08b82070606))))))) (q (q (q (q (q (q (w 0x5240fa893b03a2 0x5ec4778ae3115a 0x222c27585c30d92 0x22f4075892b021e) (w 0x744aa808d00a2 0x256c4b4896f0c4a 0x17dc2fc8d75004a 0x121c1fa401d80aa)) (q (w 0x45432787d4804b 0x15608b807080a3 0x344a046c1f90fa9 0x274250410f83ee) (w 0xca453b81ae813b 0x26743e741d18e76 0x25f2103c1f7021e 0x876325867d18aa))) (q (q (w 0x1a12115c1a90b9d 0xb8632585cf044a 0xd3600e86610f8d 0x11a63778b130a51) (w 0x279461b89df0f39 0x26dc3dc44a19792 0xc5c7018bfb0f7e 0x4ec6f380cd001e)) (q (w 0x7e428d84130a3e 0xf84307860d07da 0x21ac0ba801d0cc2 0x22fa283c5f3069a) (w 0x1bac3648891136e 0x9ec15383171b56 0x4e409d825d0392 0x18341f680750a36)))) (q (q (q (w 0x7433085070c1e 0x141e2f9834d10d6 0x151e43583ed0039 0x4ec4208a0f0591) (w 0x5d42a380650262 0x5d62f9886b003a 0x156c164c40b13f1 0x15c600881fa8a8f)) (q (w 0x5d42b9c3e10c1e 0x21ac00e86610a0e 0x2efc5814175869a 0xf846c98511096e) (w 0x21040ee810701fa 0x4e409d813515ee 0xaec435854700ca 0x1444068803a896f))) (q (q (w 0x63c0ee810701fa 0x4e409d813504ba 0xaec25b8bbb0a8e 0x2af463f44b790d6) (w 0x2b2c3e245078656 0x3c5fd8b93018e 0x1f440098bb507ba 0x283c0fc83e11b26)) (q (w 0x4c409d8af70f5e 0x15d6435854700ca 0x24e446f8c3311e9 0x1c5448b45ad925e) (w 0x16b4418838b0c9f 0x97413d81c9062e 0x146c6ce81fb031e 0xf84307860d0792))))) (q (q (q (q (w 0x10242a381390276 0x12dc28b85751776 0x7433081750bfa 0x5d61a6886b0a56) (w 0x12de009800f1015 0x151c09d83e1011a 0xd3400e86c911ba 0x12da046c1751252)) (q (w 0x14744c441758022 0x1c142b9832f0df2 0x74330808d10d6 0xc5c0ea408d869a) (w 0x1efc40487b9100e 0x43c57b8c83133a 0x19c5fa81f7060a 0x16c034801d0cc2))) (q (q (w 0x43e04681670bfa 0x1984034840b0c19 0x75432a810e83ab 0xe1431d410f803a) (w 0x279c144880f1b2e 0xfc403898f09be 0x1de43c088090076 0x202c40287bf005e)) (q (w 0x37dc20884130ffa 0x283c18b860d03f2 0xc1c08a88450f5e 0x1984087806500c6) (w 0x43e046834d003a 0x3c0eacd010ff9 0xf843068413096f 0xfb61f6866117ea)))) (q (q (q (w 0x24522a3c10f003a 0x1984307810f182a 0x1f2087c547003a 0x169c63f4547895a) (w 0x1a8c009800f131e 0x15ce15b836d0296 0x3c63f898f0b3d 0x21e418b855d1b0e)) (q (w 0x1c1402f86f50de6 0x36744b885731042 0x11e41f383f117ea 0x73c03484610d36) (w 0x74382834d0cc2 0x2342fe805b0612 0x1d4202dc10f02ce 0x16c0b880630cc2))) (q (q (w 0xfb202dc01d021e 0x2634242406382e2 0x914350806300ca 0x1c1460a805b0be6) (w 0x74330808d021e 0x106c250405b869a 0x202c3dc8d970922 0x1a8c1ee8c7f0b3e)) (q (w 0x3594195800f1726 0x27fc2ae858706ea 0x14433d852b0de6 0x198418387af03f2) (w 0x14631a863707ae 0x22fc031c3850635 0xd442488dd1122 0x1bac4f285c10d92)))))) (q (q (q (q (q (w 0x1574283408d9b56 0x1bcc4ff84090026 0x97413d808d054e 0x198429581390276) (w 0x15744b88546811b 0x24c29280bd01a2 0x43e05a81d50226 0x1bca18dc5870de5)) (q (w 0x23403a86150a36 0x7ec30a408d8cc2 0x43e08783e78826 0xe6c1fa898d079d) (w 0x43c026851307ce 0x1b2468e410f8636 0x27fc00843e78dba 0xf44028808d021e))) (q (q (w 0xf5c34a86170bfa 0x16c34986350c6e 0x14600e834d0cc2 0x3c5c9868b07b9) (w 0x1bcc4ff855d06ea 0x7e4087c31b011b 0xfb62f986610f5e 0x18520eec1dd04b9)) (q (w 0x1bcc4ff851b0ae2 0x102631b86930cc2 0x2c41f7841303a9 0x2d1455989208163) (w 0xaec0ee810287df 0x5ac671813c83bb 0x15741f780bd03ba 0xc6c03e86f303f6)))) (q (q (q (w 0x1f8c00840b18162 0xb7c05880190796 0x102432786e707ce 0x1442f9851107da) (w 0x18dc1eb86950c2e 0x1a4c18d89710c6a 0x741a6866100b6 0xf744db8bfa80a3)) (q (w 0x380c18b800f152a 0xc2c02f86f513fe 0x5ae69f86148163 0x1984058819500ea) (w 0x9740c7808c80eb 0x17cc15a89ef0266 0x25c4028830b00ea 0x1a4c1eb86370636))) (q (q (w 0x74330834d00b6 0x198436a40518d56 0x4c25b405b803a 0x23602886ac80eb) (w 0x1cba058c1710039 0x202c404802f0ef2 0x3c3fe87810f86 0x6562be86f28267)) (q (w 0x23540eec6c9117d 0xc2e529895883f7 0xb221a6c6610de5 0x162424242c980ca) (w 0x32a43fe43e7869a 0xcac60a87c30f72 0x2ca46b587ed131a 0x745de805b159a))))) (q (q (q (q (w 0x95a02dc08d00a2 0x2b321f6c6610daa 0x29f440743ef8daa 0x1fb43e288050f7e) (w 0x161c60a83ef1ad6 0x16c2f983ed0aba 0x74381808d0cc2 0x7541f0800e87db)) (q (w 0xfb43308bf5195e 0x7560468acd003a 0x26342928c151295 0xfb400e866103aa) (w 0xfbe2c48d7c83ab 0x75600e83ed03aa 0x741f7801d069a 0xf9c12086a087db))) (q (q (w 0x19842a48acd0a9e 0x313c61089988813 0x2b845468c510302 0xa4c177825304aa) (w 0xbc3bc880f0ffa 0xcac3c087c3100a 0x35ac60a84d10f8a 0x2634379855d0afa)) (q (w 0x16c2f984090fda 0x19840ea831b07da 0x16e0468051003a 0x73c1f384791af9) (w 0xb2433085490aa2 0x1a820e7c01d0e0a 0x19842fe83e7048a 0x2a520eac01d0e0a)))) (q (q (q (w 0x3c5128c2f18b2 0x15f40ea85f30d46 0xb240e7898d0de6 0x16c382808d00a2) (w 0x16c058801d0cc2 0x17cc6bd807a80b7 0x27fc379855d1b8a 0x1a4c18d861700a2)) (q (w 0x65402d801d0cc2 0x16c349801d0cc2 0x4453e87c480f7 0x23663f83dd1726) (w 0x2342f98ae71529 0x15746b58413185e 0x154412b898d0a4e 0xc6c31b861700a2))) (q (q (w 0x45400e86610d26 0x23602d83d700f6 0x146c4e683750265 0x1fa2058c5890a56) (w 0x1a8c6178011131e 0x2c46b580130656 0x2344b886f30b12 0x198418d861700a2)) (q (w 0x7402d869300f6 0x1442be869680a3 0x16c31b801d00f6 0x741f786f280a3) (w 0x16c349805102e2 0x376a028c01d0cc2 0x21dc39f405b9c02 0x188c2b385d1045a)))))))) (q (q (q (q (q (q (q (w 0x370c1d389b30716 0x20cc3fd89170dce 0x137c4ef8a8710e2 0xcda03dc9591252) (w 0x13c43e8408d80a2 0x2c62c389ff1b46 0x4ce2638da312e1 0x15b42858c6102c9)) (q (w 0x656241857d0b6e 0x73e2c389ff0fa1 0x7564918ca71221 0x4c5c989b30f89) (w 0xf74164c011001e 0x1b5a1f6c64107cf 0x1fa204ce0113fe 0x302c5468bad035a))) (q (q (w 0x23f44a68911119e 0x22d4434882b0fe6 0xfa25bc95712c2 0x13cc08b88d1031a) (w 0x12fc2628af90a52 0x2eb405e819d00b6 0x240c46a88bb04ca 0x228c25b86c5003a)) (q (w 0x1f4421d82010bfa 0x2dec06683170d56 0x12da283cacd003a 0x14464ab893313be) (w 0xdfc1b984010e61 0x2eb40d68b1b0652 0xe9c677843b14ee 0x1a8c46a88bb1272)))) (q (q (q (w 0x25644818953122e 0x1b143fd883310e2 0x72445183170a22 0x1c0c268868d019a) (w 0x17041bf89be8803 0x26cc32886031596 0x24e4288c3a70ba2 0x21c44ac891711aa)) (q (w 0x1002289c6c50ff6 0x2b3410085070d56 0x74381808d00a2 0x245a283c6990d1a) (w 0x1b14494851b9552 0x23f439789228a8f 0x22d4434882b0fe6 0x29a22b8c54712c2))) (q (q (w 0x1b1449489170716 0x34c42a381d48ae7 0x1c0c028852b0a0e 0x33466c4507803a) (w 0x100202dc05b0976 0x22d447e82930016 0x144446a440192c2 0x16c28984008a23)) (q (w 0x26f4028852308ce 0x23434680cd0a0e 0x24244b0405b803a 0x16e02d86ac8803) (w 0xb543e884050f5d 0x151e5bd85250a46 0x254a0eac40103a9 0x15cc45386c500f6))))) (q (q (q (q (w 0x151c0eac1d500f7 0x141c02d86ab18d6 0x1a6438180510bfa 0x74046868d0d26) (w 0x23f41778dcc80b7 0x151e4b088b50a0f 0x227c4e2860315cd 0x1b144ac88bb11aa)) (q (w 0x17cc2a3c0cd0a8e 0x144046868d00b6 0x21ac6234575803a 0xee454d8015137a) (w 0x16b60668e010dae 0x3784031c28900c5 0x248c44d88cf0802 0x21a441587f311fa))) (q (q (w 0x1e442645b792ae 0x17441d5817c8c77 0x235444f8289034e 0x21c44ac89031272) (w 0x33436287fb1066 0x742f983d10d1a 0x15d435585ad0b6e 0x33402d83d10be6)) (q (w 0x1a34381808d00a2 0x1b5c68a405b803a 0x15d42898d388aeb 0x110a2bac5fd09a2) (w 0x61c2698b510c5e 0x24cc6978c3715ce 0x21a43f9894d1136 0x110e5de8961116a)))) (q (q (q (w 0x15c1768c4f04b1 0x18845a8838f0f12 0x154c2698ae70b8a 0x22ec49c889f1a32) (w 0x1fec438890312a6 0x2ef42c3855d0d8a 0x17cc22183d10916 0x144245857507a2)) (q (w 0x161c2c4855d0e06 0x96600e805b0dde 0x241c45386c50615 0x1cba185c9510ae2) (w 0x1fcc47e89230802 0x15c64b088b51056 0x154c4ef848d0f39 0x20ec44f8dcf157e))) (q (q (w 0x24a44a988bb1272 0x1b143fd89591206 0xf442f98bbd0ae2 0x9644b882090616) (w 0x157438180510cf6 0x96600e805b0b0e 0x124203dc07b12a1 0x24cc2008e170942)) (q (w 0x23f44a689231136 0x2fca185c95712c2 0x277c5e389a31b82 0x2e8c256829d193a) (w 0x254c49c883b113e 0x20cc4ac89031252 0x17cc18586c50ff6 0x25c4104807b07a2)))))) (q (q (q (q (q (w 0x161c12c824d0d56 0x74381805b0aba 0x23416580510cf6 0x34e42b184b680b7) (w 0x2c37c80cd062e 0x24cc4d982930c82 0x22d447e894d1222 0x144a03dc95712c2)) (q (w 0x24e44d98641019a 0x9663628959122e 0x1344046805100f6 0x1ee00e805b0162) (w 0x157469c86c51b85 0x2c402884d100f6 0x26ca03dc01d00b6 0x244449984a19542))) (q (q (w 0x1ec2be825912ae 0x16c058808d00a2 0x37d40e4407b803a 0x23402885470cd2) (w 0x96603d85f3003a 0x9642ae86c50885 0x17cc058848b07a2 0x14400e805b00f6)) (q (w 0x7412c85890d46 0x1ee00e82590afa 0x2c62c38409039d 0xe2c41a85951bc1) (w 0x24444998951074e 0x73e4ab894d1246 0x2c44ff83ed0de5 0xc9212cc01d00b6)))) (q (q (q (w 0xc961c5862310ee 0xccc4ff800f156d 0x17cc00e81c9062e 0x966046805b04b2) (w 0x43a204c3330391 0x162405883ed0022 0x1ec12c857d0266 0x15c2087c01d00b6)) (q (w 0xbec0d043ed8412 0x2a1c5d18c9d178e 0x1f9c40f88f5112e 0x686498891b125e) (w 0x17140ab841b1c25 0x22542d0859f0aa6 0xbee479891f1156 0x1e6c44685531345))) (q (q (w 0x48409f84710fb2 0xe144d685a10b3e 0x335441889df1842 0xd417d8a87095a) (w 0xf745de8a310412 0x32b20d0c2090342 0x2a540c3880b196e 0x35ac61780110026)) (q (w 0x2ef42c481a10a56 0x15f4099855d07da 0x43c1e885f30cf6 0x234028807b04b2) (w 0x1ee00e805b0162 0x2ce4551410f8d56 0x43c0ea41a18666 0x14400e805b0162))))) (q (q (q (q (w 0x14420485b683ab 0x7402d80b1011a 0x7542f983d1021e 0x8242ae830a8413) (w 0x4cc05880510cf6 0xf44087801d00b6 0x24e2104c1d50be6 0x33445f942598d8a)) (q (w 0x277c32086f9062e 0xa7464e8bc7138a 0x254c44f883b11aa 0x21c44ac89031252) (w 0x1b1412c87fb1066 0x102409980b10596 0x1ec126808d003a 0x7542f9810f00b6))) (q (q (w 0x32c39f42fb8412 0x2e8c64e8bc713be 0x227c41d88d5095a 0x2564481892912a6) (w 0x240412c87fb1066 0x16240d0855d0d8a 0x7542f9820905f6 0x16c08780b10266)) (q (w 0x289a0d0c01d011a 0x8b432d88770c62 0x26cc1c58a490ba2 0x5f20eac4cd074e) (w 0x69c6f085d1070a 0x17cc0ca889b0a56 0x385c4ef81d51222 0x258446784cd0512)))) (q (q (q (w 0x1fcc47e89231266 0x1b7c4ab88691056 0x43c05880510cf6 0x6842be840900b6) (w 0x21420eac01d011a 0xc9203bc86500ee 0x24a448b86e71076 0x15cc03b86c50ff6)) (q (w 0x120463586328413 0x131c2b686950d36 0x17cc2b9852b0412 0x43c05880510a32) (w 0x164c046805b00f6 0x75400e81a10afa 0x23540318a6880f7 0x25644818929113e))) (q (q (w 0x1b143fd883310e2 0x24a4266893880c7 0x65429580628413 0x2c403d85fd07a2) (w 0x15f4204805b021e 0x75400e808d0342 0x1be42ae8d3880b7 0x26cc3208337065e)) (q (w 0x134c4ab85f31222 0x1440588933129a 0x18e00e805b0e0a 0xdc44ef865b0b99) (w 0x15c3db8789071e 0x34443ef862f1346 0x34bc14b818715ce 0x30dc3f98869116a))))))) (q (q (q (q (q (q (w 0xf4435589571136 0x253426980630bfa 0x24cc245867b0dbe 0x16c38289610162) (w 0x2442031c051003a 0x18c2be8bfd0942 0x2c402889571266 0x18e00e805b0e0a)) (q (w 0x256448b8aa71271 0x17cc046832f0d8a 0x7402d87050162 0x19044e2407b80c6) (w 0x28e437c88d5021f 0x6542c486a2832b 0x1c143628959113e 0xcbc03d80630343))) (q (q (w 0x18e02d801d011a 0x28e437c810f119d 0x1684685859e80f7 0x226c61b807b0aba) (w 0x12441c585f313be 0x10046dc81cf1c2e 0x248c4998961129a 0x19ec4ab88690fe6)) (q (w 0x2ccc4d9410f8e0a 0x15cc433890714a6 0xcbc38285f30082 0x65444f41cf84b2) (w 0x65638286c512b2 0x14408781cf0341 0x18c38281330162 0x16c00e808d065e)))) (q (q (q (w 0x14ac34789d0821f 0x4ce2be87050ae6 0x26cc44d85f31221 0x19044ab893300f6) (w 0x65203dc7050df2 0xcbc03d81330be6 0x144087857d011a 0x7402d87050162)) (q (w 0xf5c1f0405180c6 0x18e1828a2080b7 0x25ac34983e11a3d 0x72a03dc0511bca) (w 0x37fc4c6408d8822 0x27fa058c41100b6 0x14400e8de500f6 0x1ee215852880a3))) (q (q (w 0x24a449c8c891175 0x74337860c821f 0x10dc29141338822 0x6863758958832b) (w 0x104409981951059 0xcdc028801d0cde 0x4cc3518d790267 0x72e20589b88267)) (q (w 0x82c0e7c12519b5 0xad40c7825c83ab 0x3c0088c9884b3 0x170c1028684856b) (w 0xc42085c10b0c52 0x20b210ac997042a 0x2d6c37d42fb8822 0xc46208881c8617))))) (q (q (q (q (w 0x1492192c84919b5 0x24454e85290856 0x102622d8a9087db 0x239a221c66f1349) (w 0x23a446d88df16ee 0x13e406b44a191ca 0x115c1bd8070896f 0xa9c06c451388b6)) (q (w 0x15c621087528a8f 0x5c20681190a51 0x23f414488ce8ae7 0x24cc4dd88828aeb) (w 0x16de22b84168b5b 0x62a2fec1cb1059 0x29404e46218eca 0x14a2319c491013b))) (q (q (w 0x19d2328c5231506 0x256232ac6f30812 0x148a345c9570d8a 0x1942346c54b080a) (w 0x1d2a328c4bb08ce 0x1a3e09983371446 0xf2328c651097d 0x153405d469582e6)) (q (w 0x4140838b1f019e 0x17c402781630a1a 0x32f205dc2ad0bde 0x13c16081630a1a) (w 0x2ec34cc5ef0be2 0x288c3478d6e8177 0x256a347c133066e 0x1c0451c469b8d86)))) (q (q (q (w 0x1bcc3378a248d43 0x1aa409946b98e02 0x1b3e38087e08d97 0x2c8236ac19505f5) (w 0x24e426489170716 0x26cc46d46e192a6 0x190436488df0dcb 0x24ac1c589188dcf)) (q (w 0x195441f87d08e27 0x352a32ac6510d7a 0x1c401246bd8022 0x1b244774025807e) (w 0x1ca637089288e2b 0x22223a0c4370c7d 0x26cc49c410f821e 0x191c4b7474b922e))) (q (q (w 0x24e44d9864792ce 0x119c6b34751922e 0x236a3a9c5250a46 0x354431286c91492) (w 0x2292394c729077a 0x347442d47658fd2 0x1dc66a886250d92 0x1ca639485f51a52)) (q (w 0x1b5a32ac6550265 0x13ec25d878d8772 0x1e3e09986551c02 0x1b9e32086e70e95) (w 0x224446c8bd51149 0x34a43a5cd510d92 0xc5c37986e70bea 0x1e3c3948cc70dfe)))))) (q (q (q (q (q (w 0x4cc365868f0d42 0x19042ea46a19ae2 0xe2c20e85d59366 0x1b2446f88dd11b6) (w 0x1b8220ecd710266 0x24a448b89390baa 0x35c4099868f083a 0x4cc2fa8312883b)) (q (w 0xcdc3678b3c8bab 0x235445d827f034e 0x10742fa85d5113e 0x1a846b8868f0266) (w 0x1c0440b427f8d96 0x17d427d84bb109e 0x35c4350827f0caa 0x1a9c365868f0266))) (q (q (w 0x1cf2099c1a10266 0x2a644aa427f862e 0x17565548918883b 0x195600b85b70a51) (w 0x254a347cd351b85 0x1a6c4ac46a19902 0x1b2e21886a48d37 0x4d609d813506d9)) (q (w 0x156a365c4370d95 0x222209ac6cb026a 0x22f2365c93914aa 0xff2370c88b19f6) (w 0x143c02586bb1086 0x19421587548dcf 0x3c009886f0b6e 0x35c451183368857)))) (q (q (q (w 0x1ca627d87d08b6f 0x16de35485b70ee1 0x16de2db84d91ae1 0x16dc36486b9066d) (w 0x1b3c19b46b99ae2 0x16de6b885b70d72 0x288c4e589ff0855 0x87c2d846b98e12)) (q (w 0x5cc560819906da 0x16c612281eb03da 0x1ae62db86b91711 0xda466383170e95) (w 0x4cc36086a90562 0x142419a86b90b6e 0x1bcc32089b311b6 0x2e0c46f8cc70dfe))) (q (q (w 0xda62db86c911ca 0xfe423b80131b5d 0x331c4278ce1069e 0x1b0416082bf009a) (w 0x1b021a7c70d0a12 0x1ae6386850d0582 0x1bcc1a786410dc9 0x1b244728b8311be)) (q (w 0x16dc1b4870d0266 0xda637f884e869f 0xda45b346cf9706 0x2d9c36486ce86d3) (w 0x13641a7c5b7069e 0x27521a7c34f1abe 0x16de46a889f1a32 0x1b0628682c30d81))))) (q (q (q (q (w 0x1ca2367c3c913cd 0x1b4c3e446e593fe 0x2c3c48c46d3944a 0x25a449d895b12aa) (w 0x382c25d474b9256 0x1d223aac4fb097e 0x29042624749873e 0x2cd41394771897e)) (q (w 0x1b24481478f8df6 0x1e8e258806e8f23 0x194c3d2c1ad0b9d 0xc8c32b86e88ca7) (w 0x12ac2b184028647 0x19244be437386e6 0x1c6c1d583728807 0x8aa32bc7310f26))) (q (q (w 0x5442d0422b8c96 0x14ec66a47938ace 0xaf42ac40a5814a 0x25f4115871a8ab3) (w 0x162115c9a30e62 0x1bc45e840598442 0x1eae2c08c8e8de3 0xda23d6c24d1181)) (q (w 0x120c4e443698af2 0x13be2778b548f6f 0x28ca3e3c29319dd 0x161c54747d38bca) (w 0x2c62c480b08fab 0x1fba15ac0130569 0x162c2aa47d98992 0x16a630d85a88aab)))) (q (q (q (w 0x1ae230dc70b13d1 0x1f6c19246998d32 0x1f7e0e68d04864b 0x923f3c2bb1b61) (w 0x14141f240258072 0x16c638785b087cb 0x1e723f7c0131049 0x1e45f9479d9792)) (q (w 0x20165f28a4e8ff3 0x99406580c919fd 0x1bcc2c181d6900f 0x3012404c66b0dfe) (w 0x1b5c3ef4817860e 0xf9602583e48fbf 0x1e72319c4cd0c65 0xd3c4b540218042))) (q (q (w 0x1e761a788eb0d92 0x3102412c6291921 0x2f1441289a317d6 0x2fe4100899a906b) (w 0x20ee29588b70922 0x1b246c485891449 0x30343ce84d9107f 0x20fc476879d107e)) (q (w 0x443e2479d8f3a 0x164241fc00f0026 0x143c02585f51772 0x210e14d82729083) (w 0x33d2422cc891115 0x1a8a426c2c10a1e 0x21463d98bb519f6 0x1ca429c62512d1))))))))) (q (q (q (q (q (q (q (q (w 0x2da2039c2bf0b62 0x1e746ab45b1857e 0x219621e802090b7 0x7a2433c0e11275) (w 0x1b0c46a48778386 0x3c0098bb090f3 0x21f6511887b8022 0x20fc2f7850f0c79)) (q (w 0xe44288ba11022 0x5d400980111726 0x21f42ae800f07ba 0x244c37e84d913fe) (w 0x16a43eccf910a3 0x22b440cc4111032 0x214443e86af10b6 0xfcc1be8b3e9123))) (q (q (w 0x24642f7c50f0bde 0x25bc29c88111b1e 0x256c495893b12aa 0x17bc48b48958aba) (w 0x254c49486cb1492 0x185c293852b0d86 0x22b402d83e1022a 0x225422a86af10b6)) (q (w 0x224443e844f08b2 0x2254070891310a2 0x21f4448844f08b2 0x21ac3a040e190a2) (w 0x110e4c684430bdf 0x384362892302ea 0xbbc15a86dc8d97 0x384640832b0a72)))) (q (q (q (w 0x14e44bc48518d96 0x110c5cb8c810d8a 0x110e07086cb10a2 0x25a429c82ef0b55) (w 0x1b0c4d5892b120a 0x1cc2221c0e10886 0xc8c3f88329146a 0x132425583ad0fb2)) (q (w 0x259c4b78d35176e 0x20cc43884d90c8e 0x256449489030ff6 0x384221893912a6) (w 0x2fbc1d5838e8647 0x1e0a221c9b30b9a 0x173c22183ad03a2 0xb5430841d18b9a))) (q (q (w 0x262c294886b0e82 0x162411984110cde 0x22f44bf8c2f0d97 0x216c19188bb0d86) (w 0x1a12070c0e10d5e 0x16545f44323846a 0x1ec44d147d98d06 0x1ba41a186868f63)) (q (w 0x351428a43438b4a 0xd0c2b5856912fa 0x5d21a1c687046a 0x2ed23f8c6fd13fe) (w 0x214644286fd13fe 0xd2243ec3ab0b99 0x268a442c31d046a 0x11a430a489185da))))) (q (q (q (q (w 0x225661a865a88d3 0x73436b8b2f17f5 0x228e11983dc912f 0x1f3a455c2331725) (w 0x1b1446747cf9a06 0x365435d48bf91aa 0x230620982e515f6 0x18fe31f8741138d)) (q (w 0x25ba463c1cb00d1 0x198c00843998732 0x382466c1f919d2 0x375c4b340e18d52) (w 0xccc11e48db9206 0x239e0088d5c91bb 0x104429348eb801e 0x284c05e80e2920f))) (q (q (w 0x21043734909855a 0x271444f86e78bea 0x242443c8ca51112 0x34d432387d7122e) (w 0x1abc42d895912de 0x1f5e5a589ab01c2 0x2112420cae71141 0x1b0c3a58d330dce)) (q (w 0x13243eb85391226 0x350a373c9ab1696 0x20fc5da82c10a1e 0x3c4088c970072) (w 0x1ecc0ba86d7112e 0x228c2ae80110026 0x1c0419786f70d96 0x384357885b0dce)))) (q (q (q (w 0x235465288888583 0x1f5e29c86dc8e97 0x1bdc37a85890ce9 0xb043738701065e) (w 0x1aa407086af10b6 0x19c63c8cea8583 0xab41398c6d00ca 0x384357885b065a)) (q (w 0x1d2c426868e80cb 0x222a347c4c91a6a 0x1b0c2ea8be9109a 0x244c264868f0a72) (w 0x26b407082c100ca 0x22b45a586af10b6 0x20fc426885080cb 0x225c3d98811192e))) (q (q (w 0x27fc37b83dd0aba 0x216c032832f0fe2 0xb04385867b0d5e 0x2d34109406581c2) (w 0x175610982d68583 0x2eca347c06510cd 0x1a3c19789391156 0x1abc42d80e100ca)) (q (w 0x13044fe83c880cb 0xd0a068c0d1022e 0x11b454c86270c52 0x245c4d584dd01c3) (w 0x20cc4b38b8d0c8e 0x25643fd896f10e2 0xd0e16187171206 0x1f6457f8b151121)))))) (q (q (q (q (q (w 0x15a4190888512fa 0x2fbc53988d50ad6 0x38448b8b8d0562 0x191c14884e102b2) (w 0x21c441989671112 0x256445d87fb12de 0xd0c4d587171206 0x4464a429180ca)) (q (w 0x306406982b30b0a 0x13ec6a987548563 0x38448b80651592 0x185c158888909c2) (w 0xe6444f864715ce 0x25bc438883312ce 0x240c4ac88bb0ff6 0x38603282911356))) (q (q (w 0x3482068c0d114d5 0xa4646085ef1ab2 0x185c3618a491231 0x13fc14880d11592) (w 0xc52068c0e100ca 0x1b0c37042918442 0x38406882b19356 0xace06b84be81a3)) (q (w 0x1c5c0688b630561 0x119c29140d181c2 0x10443e842b18976 0x3821a1c5ef0a46) (w 0x1aa45a580d11b06 0x38621f852881a3 0x9f613e82851119 0x2a7a142c5851b49)))) (q (q (q (w 0x161425a8399839a 0x34606888ac896b 0x12fc3b583ed0565 0x14a44bd85248567) (w 0x13862c28cf887db 0x34603280d1069e 0x253c4868a651299 0xfe421784868ad3)) (q (w 0x20643e8456b87f6 0x12d625a82848c4f 0x194313858519d9 0x14a2313c0d1115a) (w 0xf845e7468f9ace 0x246452486171736 0x34606886271256 0x12fe3b586d7097d))) (q (q (w 0x24a448b838b1a6d 0x13ec14284be8c4f 0x3466b880d100ca 0x1c2c12285f10d49) (w 0x10dc22f88210ce6 0x4542ad84310866 0x10341df85290a46 0x12d411e81cd1836)) (q (w 0xab41968b7904e2 0x6fa142c06501a2 0x102c594843718fa 0x9c44568c6d00ce) (w 0xa14068832d055a 0xa142c28db0850b 0x3441968065055a 0x1dc4209803a850b))))) (q (q (q (q (w 0x10362ad81150a52 0x17bc57d85bd14d5 0x19435d82850ea6 0x9142f88134896b) (w 0xd0c56441358e16 0x4d41a1c065096a 0x34415f82850ea6 0x1dac67c40d180ca)) (q (w 0xafe032813589f6 0x138415f80d11159 0x10343a940d180ca 0x13841a142bf80ca) (w 0x218401f434380ca 0xafc20586350d1e 0x7040bc42bf80ca 0xafc0fc88cd0336))) (q (q (w 0x1943a9886b0b7a 0x1f0414a87c28337 0x353427f880b0f72 0x35642de86a90022) (w 0x1941a1819b0b0a 0x4d2068c0d1050a 0x34603280d109c2 0x4d62de80111501)) (q (w 0x66e01f803b0989 0x1cfa068c0d11159 0x7063f9882b10d2 0x1a3a068c0d11ae1) (w 0xccc4e7872908ae 0x16a4359831b0dee 0xcbc37b42858b0e 0x1bf43728da2852b)))) (q (q (q (w 0x3442c3834f050a 0x1d444ac406580ca 0x24ec4d98918850b 0xafe32086c312b6) (w 0x20b441085130799 0x104c690854b073a 0x26f45c5801114d6 0x33e415f82fa8637)) (q (w 0x294c48c42bf8a96 0x1b0c4ad893b0996 0x17ec0f0836a8687 0x2fec1438bb483c3) (w 0xa1e1958b93179e 0xdae10b829105b5 0x20fc0ba8a61185d 0x26cc478439d834a))) (q (q (w 0x33e21e6c8fb11ea 0x9f456d440d8af6 0x235c45e88a105de 0x9f631386c3120a) (w 0x17c403986c10091 0x10c07440738e12 0x31c26780a30502 0x20fc6178bfb034a)) (q (w 0x10e0ba8bb51726 0x344a051c00f1761 0x360c6014281842e 0x185c6cc8976896b) (w 0xafc18d44b5896a 0x22b403282bf850a 0xc6c2ae83428637 0x43a142cb4b050a))))))) (q (q (q (q (q (q (w 0x300c2fa83fb0096 0x20b46cc89cf0c2e 0x1044295854b116e 0x1aa467c84771716) (w 0x43e03282850a12 0x12c36188451275 0x21021a1c5f507f6 0x273c30b83430d86)) (q (w 0x152c45b882d1b32 0x11dc5c584110a56 0x2d2c489810f19f2 0x43e03282850a12) (w 0xa1602582c31a85 0xb0e033854b1651 0x22b21a1c45307e5 0x1edc1ce410f821e))) (q (q (w 0x1b5c1e7839b0732 0xe6635480650026 0x1b02143c819050d 0x9f4265c7090be2) (w 0xc3c1e787b7050e 0x7dc31b8dad133a 0x206416183990d2e 0x43e08786a900ca)) (q (w 0x22b213ec8431bd5 0x43e032840d021e 0x143405d81e1020d 0x9f45b886b902c6) (w 0x19438686a91bd6 0xd9a05dc2ad065a 0x58c285819f0606 0x194386827d0176)))) (q (q (q (w 0x36c205dc2ad065a 0xcb415680bb0af6 0xafc45640bb80ca 0x43c354806500e6) (w 0x22b440c804280e7 0x194039831b0d32 0x10e08780bb0d52 0x11dc2d984b5116d)) (q (w 0x14242d8861b19f2 0x19438686a90086 0x10e032840d021e 0x22dc4e7881d1159) (w 0x2d9c23384f70562 0x12fc03280430af2 0x10c03284f70af2 0x692021c6af0f3a))) (q (q (w 0xcac44b83dd0102 0x2ed2039c317185e 0x30bc44b8b930e7a 0x25dc36e4081862e) (w 0xf3429587e88177 0x19bc22b89770a46 0xd3c64f836907ce 0x15f437f86f30c82)) (q (w 0x10c26c891300ca 0x1cc1428080821f 0x2ea039c6d7001e 0x2fc47f40bb85de) (w 0x385414280bb1126 0x14a42958117198a 0x19bc22b85b30b76 0x43c284807308ee))))) (q (q (q (q (w 0x1bcc1998c9f06d2 0x15f41a78cc70dfe 0x1364354891300ca 0x2b9c0d240738086) (w 0x2043e484cb0c3e 0x288c0088013001e 0x1aa426c807313fe 0x15f4663834f1226)) (q (w 0x19402183690dfe 0x176422d85dc8087 0x115c22985d680cb 0x206008803e80e7) (w 0x19b46908afd00e1 0x10c67c88ad137a 0x22b42f7887e8177 0x2ee67c80430176))) (q (q (w 0x66a087c6c51205 0x260a0cdc0130022 0x78635d819f8782 0xd9213ec0430cee) (w 0xfc2ee42858d62 0xafe0098287807a 0x446f680430bc6 0x1c457e88ac8587)) (q (w 0xb0c33385d70782 0x2ec6f680430bc6 0x7344e785d88177 0x2c42161c0431802) (w 0x17bc291407b80f6 0x33da18dc87f0822 0x45c4de886b15d6 0x33e4354831b04fa)))) (q (q (q (w 0xc6c021434f8086 0x14a408b827c8637 0x33ca13eccf90636 0x9f422b807308a6) (w 0x2ec021834f065a 0x19b44e640bb99f2 0xc6e456827d8822 0x2ee67c80bb0086)) (q (w 0x156c0fe813b1a25 0x2064161434f90d6 0x2ec45680430bc6 0x232c5d688b08177) (w 0x1ec4de42c391f2 0x18dc307407b822e 0x22dc291436983ee 0x22b4208866d0622))) (q (q (w 0x2ee05d804319f2 0x344a0c8c1910f5d 0x37dc4358aeb03fa 0x18e40b3819f154a) (w 0x35321ccc5850af6 0x17bc21a8df7033e 0x1adc1cc887f105a 0x11742eb84550af6)) (q (w 0x10c35480bb08b2 0xa1a18dc0430636 0x30021cccd4f001e 0x33e21e6c5911756) (w 0x11742eb431b8636 0xc8446a43e788b2 0x197c568440d9206 0xc6c2f183e7115a)))))) (q (q (q (q (q (w 0xe6218dc0430176 0xe662bd80110af6 0xe642f585e90739 0xe7602186a90af6) (w 0x16441e184b30269 0xa1209ac3e71802 0x18fc19682ad05a6 0xc440de86150436)) (q (w 0x36d422a845d10fe 0xe7409a8cf90bd6 0x10c05d831b115a 0x86e13e8010826b) (w 0x4d64568043026a 0x2ec1f383990799 0x4402181350bc6 0x2ec09a85e307ce))) (q (q (w 0x202405140bb8086 0x283435180110026 0x4d6021857d0dfe 0xf042eb42858176) (w 0xa1c00982ad8ce2 0x10a2143c0bb0086 0xae413e86270d8a 0x2ec3388065036e)) (q (w 0xa1e14380110086 0xa1a169ca65122d 0x10141a742878d52 0x26f400785290822) (w 0x1c218dc015022e 0x1f220f0c04303c2 0x6c320866b0366 0x4c3d981d7107e)))) (q (q (q (w 0xc6c02180bb03c2 0x78602185e9050a 0x78400886b11419 0x2ec021831b050e) (w 0xafc02141e1850a 0x3c05d81e10b12 0x2ec0f085890022 0x1fd453287c8850b)) (q (w 0x5d441f801b007e 0x17a42c48013039a 0x2ec0f08043050a 0x7842c48011001e) (w 0x3c6ad41e18176 0x2b42143c011050b 0x178c37e89ff0cca 0x2ee05d804303c2))) (q (q (w 0x14a429181310ae5 0xafe1e38c0083c3 0x27ea18dc66d05f5 0x1624506434f8b12) (w 0xe7636487648733 0x8ca1e0c79111b1 0x45c1a743c7866a 0x20121a7c7c3185e)) (q (w 0x4c01c43cd951a 0x19bc0464429801e 0x12d661784b38b12 0x65a14dc29b04f1) (w 0x1264049419783fe 0x36e08b80db137a 0xa120ffc6651395 0xa162c4801106ea))))) (q (q (q (q (w 0x12664af861f12d5 0x2c9c338807b11cd 0xafa25fc2850d4e 0x15242918dcb00e6) (w 0x3343388896857f 0xafc25f44cb84be 0x88414042bf850a 0x177c0de82410d3e)) (q (w 0x45c294844b08a6 0x1b14283428180e2 0x23545d68902897f 0x1b440ce81b7097e) (w 0x2b3414085d90d56 0x148a140cad1062e 0x2b44156828100e6 0x199437986fb0e0a))) (q (q (w 0x1a9c14284cb057e 0x19142ed872080e7 0x169414181890efe 0x15c4344868315ba) (w 0x2bbc30c86ab185e 0x1de4017846d160a 0x2e4c00d87c90f02 0x225c00787b3107e)) (q (w 0x442ae8aad06ea 0x7142be84d10b12 0xa0603986a70bfe 0x223a0cfc19f0025) (w 0x2c9c33882ad80f6 0xafe3538281033e 0x33c2267cdd51ab5 0x133c00881b70ce2)))) (q (q (q (w 0x152429189bd1b96 0x1a9c2ff8281057e 0x18e40b3428180e6 0x75a140c0730502) (w 0xafe2c482810cca 0x2f8403486951659 0x75c4178453080a 0x45416882d51b96)) (q (w 0x133e2918525137a 0x12fc46a8d9f1271 0x125c36882c5197a 0x132c2f3804f0d56) (w 0x133c2a88169062e 0x1bcc381832f0d4e 0x199415f80730392 0x34643fb404f8502))) (q (q (w 0x373436288d51176 0x68c1c4873e80e7 0x34642e287c714ee 0x240c45d889f175a) (w 0x254c46a8939122e 0x7263fd88711066 0x724140c4bf12fd 0xafe2c481d68393)) (q (w 0x19ac15f808d03ad 0x65a027c337009e 0x75a046c015061a 0x75a0cbc66b131a) (w 0xafe3358acd0622 0x13e0278197832e 0x19c42e986d70989 0x1a9c0278587164e)))))))) (q (q (q (q (q (q (w 0xf0c040430d866e 0x27ac2778091078a 0x2c9a040c5871b76 0x133e2c384bf8d4e) (w 0x133c33889cf1801 0xcdc0278081061a 0x13cc21f880c8103 0x75c1e284c50976)) (q (w 0x13c33285870996 0x13e0cb83370102 0x2e72040c66b03ad 0x1efa186c4a10d92) (w 0x6c40787c516ee 0xbe42e844a18f92 0xe9c5a289b318a2 0x24e448b896111aa))) (q (q (w 0x28a17cc9590ff6 0xbe42c4801106ea 0x13c268855d1202 0x28e2be85870d4e) (w 0x1624051825f112d 0x28e19b86a71a2e 0x2c9a17cc6c51c0d 0x372c250801108ae)) (q (w 0x1a9c0518523137a 0xc2a250c337009e 0x13cc36b843f08ae 0x1a9c25082b1098a) (w 0x28c29184670a4a 0x28c37d44a1809e 0x133e334888e8997 0x346c2e886c51a45)))) (q (q (q (w 0x6340bc819d142e 0x375403482010392 0xb54447843b080a 0x133c06684cb062e) (w 0x372c08a89bd009e 0x1aac05185230a4a 0x1be20c6c6a70942 0x634382832f099e)) (q (w 0x28c29189bd1b96 0x1bda0c6c3370942 0x33419b41c98e0a 0x13cc048843f16fa) (w 0x12840c682b1098a 0x13c291852508ce 0x28c37b40918146 0x32c4ef83cc831b))) (q (q (w 0x20ac499891112ba 0x295c362826512ae 0x230c1448077173a 0x63418b833312ee) (w 0x80402787191a8e 0x1a9c2688091159a 0x24cc4d98910831b 0xac66ee8d1b0d8a)) (q (w 0x24e448b851112c1 0xf364ac87fb10e2 0x29dc4ef822f1129 0x1b1449988b5119e) (w 0x1dc51f8975006a 0x1b7c15883cd1a36 0x19a444b40778cf6 0x128612f80cd0563))))) (q (q (q (q (w 0x28c25086ab00ed 0x1a9c268818d009e 0x84410c8d1280ef 0x1954294844b0d3e) (w 0xa3a0c6c11700f6 0x2d0c17085a70196 0x2f6456589df074e 0xbdc499891112ba)) (q (w 0x1b7401a89ad0d8a 0x25dc5ce88a91a36 0xd619e88c309a2 0xbe2225c32f0391) (w 0xc2c17cc64112ee 0x112c2958b9d006a 0x13c051809100ee 0xd619b86ab0d4e))) (q (q (w 0x1de120819303d9 0x115c26284f301c1 0xccc33a89cf1b46 0x1a9c38c8b270dee) (w 0x234407b81e483db 0x227c265c4c50976 0x173c4e2839f033a 0x1bdc32086910b9a)) (q (w 0x13c4ac86a716f6 0x18b446844e191aa 0x71c120819d017a 0x138418b8377175a) (w 0x22ec48186a700a2 0x15da270c8d5009e 0xe941ea8c85028e 0x1cc43d386030b9a)))) (q (q (q (w 0x170c17683891346 0x13840bd80830b8a 0x80436f851911aa 0x20cc43887fb094e) (w 0xa4c48b804f12b2 0x254c4b089031176 0xd40f684a10a56 0x28c0488acd009e)) (q (w 0xe7c0ce84ca8107 0xf6a1eac5cd0b9e 0xc5c2308bad0b96 0x129e3208b7b0d3e) (w 0x16fc253817b07a9 0x1fa403782410c2e 0x22d447e88cf0502 0x28c68d86c51222))) (q (q (w 0xf5602786a700a2 0x20c1ea86c51bb1 0x28c02781ed0942 0x24401a8acd0a56) (w 0x6cc4b34083866e 0xbe44a9891712c2 0xcbc2258b7b0c82 0x7b604180350146)) (q (w 0x8941d2814312f9 0x2bcc4d085a71346 0x190c5778c3f0c0a 0x27fc351414388da) (w 0x50c4b38705044b 0x23b4444829905ce 0x254c48b89611176 0x25643fd88711066)))))) (w 0x194426384f3174e 0x28c027808303da 0x24456682010a56 0x1ac6ab006a))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,14794586003383372529668),(4,999919526484476058),(5,68723235266605),(6,12396711969873451384904),(7,1687699),(8,1687715),(9,1687747),(13,1080970574069645424),(14,1144050660432199899),(16,152462619176803634046282378522160112435221),(17,188186834760201105790816354310),(18,4868332967303522188213834308927634),(19,1058448727910678691),(20,292766964886396967),(21,270246767524896803),(22,6815166954715717609036165467930656),(23,106663500726279),(24,145140366901257),(26,77077655085585833307734137),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(32,954869236425367636),(33,136904634491092),(34,145138219417609),(35,145140367032329),(36,13423018121),(38,11275534473),(39,1148544913271070920),(40,1117025214377279707),(41,56826302738948395008458837),(42,8080606256072827879579),(43,15089778950057228369924),(44,15906611389),(45,1085496717511090332),(46,1148520721666203814),(47,1148550412104114359),(48,64684652648380759041949842),(49,77682376290324982141395107),(50,127558852665510),(52,13691617436),(54,14942214005766452543494),(55,563016478237302820),(56,113812473921682),(57,74962034712087604405149756),(58,13825949858),(59,72846340749793457857699976),(60,35738289111057),(61,8634076146023695605907),(62,14362820694),(63,16118471665027722502496899308154044420),(64,140203505017038),(66,562985691240636452),(70,4787228080435482119062525993877651),(78,25692219556204164505796614),(79,562980743303897113),(80,562998337637425177),(81,9408893442514921103560),(82,4464548962836026925085),(83,10182836931263069331474),(84,10182981046451145187346),(88,1148550411903000783),(92,98966449619093),(93,136903896236219),(95,68727060471849),(98,5354796323540203158078810849796121),(102,1148548761762881719),(104,9372067512210538848468),(107,100065759912082),(108,117657945956498),(109,4503237215339999710603413199978643),(110,117659959222418),(112,8191340768108324520087),(113,9371909876321264345110),(114,1013430327111508121),(115,477895936966067005749161418775),(117,4612231016111216959541),(133,4382250257419724846542993154581723137179697156),(135,12885778496),(145,563016479579480089),(148,1153061708312879291),(151,9445602264933326889115),(153,1049465171914481850),(154,1148554809278423252),(164,42207755695471919697598559764458971239),(166,7932969249239876427929),(167,29319845722911875658883080),(169,1148524020133863590),(170,1148550412104114363),(173,10625612834976808796184),(174,10625756950164884652056),(176,60480052404303),(178,105563922071704),(179,129758010237125),(180,123158188531868),(181,1071985918628675747),(184,1148550411902787771),(186,14228766804),(190,17115270955029689704737737296297639940),(193,8670956121172873871555),(197,10773132750418941878306),(198,40047780601113116739883625595343839379),(200,66196215737755668342677667),(202,1067475172176011466),(203,1148547113099682005),(204,98967590576290),(205,122060220776594),(207,127008291455171),(208,15436562534),(210,13825802280),(215,10846928735012546469922),(216,10847144907794660253730),(217,508967238213836873),(222,100066833784994),(223,126455112851618),(224,579387977797812130688010534940),(225,126456052375714),(227,544969643463712790),(228,1148550411030372542),(229,1071985918763294925),(230,1687719),(231,1541621604640814286542194696388612),(232,84566687701793790932905803350810754877836309777481734),(234,1541621604640814286538346405691396),(235,15973802190),(237,17115392637104888870351353074547818500),(238,102266796220470),(239,17047568509),(240,8191340770858446119098),(241,140210958444143052112326877918847865847812),(247,211693924048470051),(248,292768064398008357),(250,5152313937342610045595736629067902),(253,12483739702),(255,1148554810352263390),(259,5152316418058539410215648904888446),(260,963886876812320857),(265,11476992165),(266,8781708630563980001436),(269,1058472920723447971),(270,533581528929089340714594718492362283286534),(274,1153061708514418812),(277,1260132313013666219597906757123945458846187524),(279,61026653888559),(281,1148547112294277310),(285,11215908654132681343016),(286,855785096552456355),(291,105564995944616),(292,131953275011240),(293,131954281685160),(299,8670969634171584471212),(300,7121289988698977624212),(310,563012083210788909),(318,8671010166567828152483),(319,860235361274994713),(320,74962034757124700996173949),(322,140203437842651),(323,15705161922),(327,193137990638882247014594314246),(328,1067458677488124060),(330,1153061707239137467),(333,7896062248093343768728),(341,869297544701878422),(342,8634076146023695663291),(344,1148550412171173942),(345,579423041849193380587272323224),(346,131955220783213),(348,130857454854345),(351,9408897950512729252053),(352,128655008555173),(353,67706930267897632922255398),(356,963883583377621095),(361,900788102779199573),(366,1058450378587398298),(368,62129655570479),(370,628946084214071732561180844234),(373,292768064398073901),(381,8855509141299213754572),(385,112163139592379),(388,112163139592373),(389,77078171666487937311948983),(390,8855491124151589601466),(391,14228742341),(392,1071985918628978861),(393,1080966177231274109),(397,8855495628301308387532),(401,508967238280683567),(402,460536666566192133118213062684),(404,14351918195407746891782),(405,13825998912),(411,1917114),(413,76775017779790702137253977),(416,1062978719642771663),(417,70125667467950870230540484),(422,1153061708514549982),(423,631420452507994005091478945844),(428,2555858464789129534723152861593606),(430,3219781),(431,103913848504373),(436,1085498367852109997),(437,71635939204163181045055642),(441,54832805001733338533670894058663870531),(442,140202699612355),(443,74961887183172110514094142),(448,414379549934592067),(451,1148550411634155686),(455,11953868503918762827842),(459,1080966173539663932),(460,1153061707843330255),(461,116561924366530),(462,6862999512079605137473),(464,396364600863907862),(468,1062978719441445071),(471,12027664488512367419458),(472,12027736546106405347394),(478,116560715817044),(480,12886425664),(483,77077691956549384110817462),(484,1035941177416278210),(485,1035945575462789314),(486,70730646913609996748947577),(487,1035945575865442498),(491,132507057873052),(492,1071986469458370723),(494,15436726374),(496,1085497268340744399),(498,554661520316097153898801971348),(499,127558852796623),(501,779216205366214819),(502,8634076146023695663258),(503,140202699612346),(512,1053965472334954589),(513,970579147049783329211019296774),(516,77077839544019371282784442),(518,864791192537104447),(526,76775054254389657311477833),(531,8560212598639050645640),(532,13825753225),(533,8818597631606459580602),(540,802213558460706178245289640005),(543,100065961246871),(545,802219301670078151718691569733),(549,1148550411030372539),(563,126457461932231),(564,5213210689498272066079103405883554),(567,12396644407632502292552),(568,12396716465226540220488),(569,436899197540294678),(578,1008921229322191048),(579,1080987069898670284),(580,1080987069898653896),(586,1058468521871622306),(588,136355146301549),(589,2089303612203088261587729672962052),(592,1148550411030323383),(593,77077655076579184211435710),(600,2535541387423584383492231933329414),(601,9408897943915122516155),(602,77077691956552682310107188),(603,8302012232498152661138),(606,8302021239698682855574),(607,77077876509567861988696251),(615,9408924976509412196498),(616,1117015867253129305),(620,140204444532860),(628,123160135155924),(630,9445881516151193452734),(631,1013430327111753926),(650,18776927656597554358921924727409786884),(653,900788101369757781),(664,981901275388715101),(675,7896039730096213516434),(681,7181082669),(682,1148540514955935798),(683,72845197051658138817970329),(684,70125113998057619821199513),(688,1144037465285902431),(690,8191327264457878945938),(692,8855491120852114341973),(693,594281344819634416248291901576),(694,77077913344507015027425488),(695,409875950441062425),(696,761933),(698,8633941017688204460089),(725,68727060791356),(726,70730056338524776046198839),(731,6715425583130502144020),(739,1080977173286895684),(746,855787295844139173),(759,1080994217731006676),(766,8855509141299348070602),(772,1053962723154034891),(773,8389533764),(784,15089670863666976956450),(793,2454399369306353465156427847958534),(796,16108069098),(797,105557277474833),(798,70125667485961969869537416),(799,1080994217395060890),(803,1144046255069847655),(807,13423296584),(808,69521425968616984666505402),(809,58830784749615),(811,649855191938840488086616400942280746954380069756047769604),(831,864795044384964757),(837,15705358438),(838,1013431976647581901),(842,106663836426386),(843,8670983146620136677548),(845,17047535718),(846,77380144857966264442167465),(848,1835104),(849,1687676),(858,1008926177526521949),(861,1008928377020252357),(862,131955221348464),(863,563003285574426692),(869,631421964255699459319807991995),(871,631418941350814072843888246934),(872,12819267636),(873,8634004074684419948690),(874,594283158688064761298723397834),(875,1687703),(881,1013431976379097286),(885,126456320467046),(888,131406606360702),(905,1144030867007455301),(906,139650460008573),(909,14351864145614343290884),(910,7248076835),(911,14499438098204019703812),(912,1541621601013594069809542570573828),(913,14647012050793696116740),(914,14794631044877875544068),(915,15089787958356128956422),(918,3252489),(919,20771641833508919099024031002103169028),(920,14315015698961427202052),(921,65289410679062857581273236),(922,14610163604140780027908),(923,14794640053176776130566),(924,14942204997467551956996),(925,3186983),(928,131957301944492),(929,112162871140533),(930,3219749),(931,1947346557761733500107889383178246),(932,8560194581487600410695),(934,3252501),(942,1947304454500553425822304321011718),(944,3219787),(945,1541591888941272553707278082113540),(947,3219805),(948,131956429430987),(951,3350823),(956,106663500726277),(958,1338767789881998520019520950681604),(959,30790016966703),(960,106663500726289),(962,12628964172837243437454691235851796484),(963,3252549),(965,3187015),(966,118210990497943),(967,9408924967160610488503),(969,3579082729849721724959),(970,12483264619),(975,981891382267494490),(976,1947341606001797778061369811271684),(977,20771641845888319491877833751430037510),(978,60480052191279),(981,123710025162878),(982,1116998272918429749),(984,65300292914473113016793498245218304004),(985,15034073184),(986,3187055),(988,873790697559441448),(996,1053948976305422442),(997,1148536666665377993),(998,14630748267),(999,628940038957635722328054972542),(1000,1035949974515990728),(1001,140203907670217),(1002,9408825884121323061434),(1003,563009333559468092),(1006,3247018800928868474900),(1007,113257818300469),(1008,1153061708111790204),(1009,9408897943914786971846),(1010,48384350740502),(1011,7600914342914997690521),(1012,563009333223759925),(1014,1062978719441445059),(1015,16107814980),(1018,1148547113099509926),(1019,544968543952085028),(1020,92796677174373202453330539077414905488675096538169348),(1022,106663500726396),(1024,64382716206256697879199880),(1025,14630748219),(1026,1260139118661004635894923645913445309326950406),(1027,2089303614319446441791364811325444),(1029,954869784503271508),(1032,463922444504834121),(1034,8191327264457073377433),(1035,869297544702107805),(1036,8892389111500925165755),(1038,130857655943341),(1040,1058466322244468931),(1042,7583735853),(1043,8781708647608557986005),(1044,819738703185780789),(1046,1080994768224878794),(1048,544986138285875268),(1050,973055026611777723144559788036),(1052,67707741978670179422249049),(1053,2509134680836454660154442000861187875662774276),(1054,1153061708111790287),(1055,13826064456),(1056,1144006672785440821),(1059,131956026089584),(1061,1040449724912836774),(1063,140754602934471),(1065,1144046255204180077),(1067,105565599539264),(1068,8486515704233505497288),(1071,14631419994),(1073,1523839),(1074,1248973776296375370108051939218249912894717973),(1075,17047404630),(1077,123160135106733),(1078,121508518387858),(1079,999919527357005970),(1081,106663500767381),(1083,574473698252265855907775398024),(1085,15705161853),(1086,60480052453443),(1087,1062978720179642575),(1099,140201558499382),(1107,1008923978503004246),(1110,2081002),(1113,16108044356),(1115,123709890977964),(1119,15704965174),(1121,72544183289049822015176758),(1123,8781708646508911755420),(1126,8892389109849510027427),(1133,8855301938876339044460),(1134,9408681751889541669027),(1139,15705161874),(1141,1917134),(1155,1058466873409659034),(1159,71335294313368899676373162),(1161,2039860),(1178,9372026976514685665375),(1202,74962256307222364193259588),(1208,1117015867253227609),(1209,864790092622274615),(1210,864791196093849657),(1211,16108044397),(1214,14462598659850004201478),(1215,128654941069364),(1216,2089281327771555914135819929124868),(1217,986402131136774339),(1218,8080606259921722556562),(1219,1040453574143418569),(1220,869299194237984922),(1221,1148538865957069002),(1222,1148547112361484495),(1223,67707668191693884584075357),(1224,111063829340231),(1225,1067459227311104173),(1226,1351788),(1227,1071985916615409820),(1230,1062978719374139562),(1232,62129588461606),(1233,14499483139698522718212),(1235,15033426016),(1236,15034171488),(1237,17047486560),(1238,15033917536),(1241,60480052453449),(1242,932356736383549611),(1243,463904850238169129),(1245,391847256200241177),(1246,999920078253678739),(1248,7584178244),(1249,8560262138234951237668),(1250,60480052191273),(1254,1071985917487964323),(1255,1958087),(1259,119859250700378),(1260,968391031363518614),(1261,72846303896839356083912840),(1263,56630755123279),(1264,1040449725718405270),(1265,66524144902149),(1266,5),(1267,1148538315932745878),(1269,1013431976647631002),(1270,1058467972921188506),(1271,77380144655277889508679840),(1272,1148541614467752086),(1273,869299193969549462),(1274,1148524020402397338),(1275,5906276357),(1278,1058466323385409690),(1279,1153061708514418895),(1280,8389533732),(1281,1062978719373959331),(1282,1058466322579882036),(1283,1013430327178879126),(1284,164713781164942721221635172343550213931012),(1285,1071984270166909129),(1286,1153061707843354831),(1287,1148521271623344282),(1288,1071984270166646953),(1289,869297544769233046),(1290,69826572509222),(1293,1148524020133961878),(1295,1058467972988493971),(1298,13825949754),(1300,3579082731499056455712),(1301,66526292647941),(1302,8191327264457946112150),(1303,8302007728900203421846),(1307,68010047216050380687458440),(1308,1153061707239137463),(1309,77380661380308926490812592),(1310,70126220762172394527023240),(1311,128655746375744),(1314,77077323035183657678020761),(1315,70126220802705891154796680),(1317,61028801634383),(1318,88255385108873683681992741),(1320,8707921659766498492578),(1321,463922444571959369),(1323,4612172442925433028637),(1324,10847171960179152715815),(1325,4612194960923569881133),(1326,139654083879024),(1329,1785983),(1331,2080986),(1334,16040386663),(1335,16107651184),(1336,3579091737048506703897),(1339,391848905400557599),(1340,391843957598109721),(1341,292764765124861984),(1342,463924094242054217),(1343,65289410679062857581273238),(1344,972895730032459922),(1346,1085498367852232860),(1347,7181344845),(1348,1071985918628880557),(1349,292766415130648598),(1350,8389238857),(1353,77378373745326066475860128),(1355,508966138030923824),(1357,8191322753161133211794),(1365,68727060734025),(1366,1148554259388391544),(1367,508967238280683561),(1368,423386749323370521),(1369,544987237797502998),(1370,1040437629546848425),(1372,292766964684890131),(1373,83019436851287),(1374,4464548966684787482649),(1378,4169256925423215099912),(1379,4563836969),(1382,121510733455532),(1383,7248257069),(1384,130857454854350),(1385,60480052191267),(1386,3579091739248066535445),(1387,9408879922918737649830),(1389,32989107363881),(1390,4169401061505099178013),(1394,572010484829167638),(1395,7248191529),(1396,128656686538949),(1397,8265136757100646998196),(1398,16040648807),(1399,4464621025928227291209),(1402,83017289105463),(1404,140202162544790),(1405,628946084214071732561113546947),(1406,1071985916682657955),(1407,3578961118364319522841),(1408,508966136890007593),(1410,7584178212),(1411,1613932),(1412,9150593986731289845845),(1413,7583670308),(1414,72846082535912671397879968),(1420,631414104577498344616004731026),(1422,119861129748566),(1425,4169428084752130842692),(1426,725115278295793720),(1427,77078171666487937311948987),(1429,855787295843999891),(1432,68727060938832),(1435,53332488659017),(1437,981894677178040405),(1438,7084387493899038818342),(1439,436899747228983364),(1440,436897548205678624),(1443,1040435979876753577),(1445,17047388244),(1447,544983389372465174),(1448,423386749323485251),(1449,56826302738952798155849876),(1451,14228119636),(1452,60755311598650549368701076),(1454,7969898772228406386757),(1456,140203773452439),(1457,1153058407294771353),(1458,1148539963521687590),(1461,1148547112495603902),(1462,1153061707440644286),(1463,15705210964),(1464,116560313409685),(1465,14631256189),(1466,119860995530836),(1467,508965588677877833),(1469,1148548761561784510),(1471,65289853509026811628535944),(1474,1117009268773986491),(1475,1058450378654703779),(1476,17047175293),(1477,1058469622255935695),(1479,8633940986351250538549),(1481,14362984534),(1482,594278926082335268977787994182),(1484,8389484612),(1486,8855491124151589601404),(1487,15705260157),(1488,1035950524204638402),(1490,122609439637699),(1492,1085498367583789254),(1494,292768064330965030),(1495,1053942376751988790),(1498,13825671192),(1500,8560293671679284551816),(1504,8043744303012364673108),(1505,50583441154125),(1506,53332220223565),(1509,16040845475),(1510,1080987070099226717),(1511,17047339134),(1513,14315051718962084749330),(1515,15705227350),(1518,968378385838825625),(1519,4612122919274195558473),(1520,1085494517078212771),(1521,941305654743367768),(1523,999917878961954969),(1525,118780540864369113610452996),(1526,1085496718383702214),(1527,62129789739085),(1530,1071986469458256035),(1531,8744806156658789417129),(1532,414379549934395411),(1533,13825916982),(1534,77380144799411771832705225),(1535,2555821323262962247516906628186118),(1536,127558852657350),(1537,98967321804908),(1539,963143647135820406458475921412),(1540,9371810779537410564153),(1541,4611978786491785977888),(1543,8404615763150392786267186635441152981788285517828),(1545,119857573224594),(1547,117570471166451539324747780),(1550,2080827),(1551,1058458075168858268),(1552,423386749323091987),(1553,999917329072120009),(1554,140202699579559),(1555,970574310756137012088499470342),(1556,3246910714537811582984),(1558,9372063005311704744025),(1559,13825900596),(1560,139650191564854),(1564,81917374799913),(1565,70125519893996081396629640),(1566,130857386434599),(1569,436897548071247901),(1570,14647093112288856678418),(1571,579423041849062757504434585747),(1572,14314961658515886014504),(1573,1035897741606002758),(1574,2292152470062705267505270049783812),(1575,3579091737047499776021),(1577,508967237542584389),(1579,9777116656828877504516),(1581,6936804533563641110676),(1582,13624737989),(1583,60480052076579),(1585,499930348118155272),(1586,4169450602749328105513),(1587,7584202769),(1588,62129588052009),(1591,1148547113099706558),(1592,70125667436420724566597785),(1593,270246767524782099),(1594,30790016950294),(1595,544988887333396550),(1597,1148544913002586302),(1598,1062978718233223331),(1600,15033409632),(1601,1148521271623344298),(1602,963140927015837300539846164486),(1603,104466155413658),(1605,574473699433001613256558190728),(1606,131957099831408),(1609,68725651284013),(1613,1724175665335251888982071854546948),(1616,1153061708111863998),(1617,16108044400),(1619,66526628192329),(1624,8670956115125022974135),(1625,1013432526134952063),(1626,1004369243196268566),(1628,571992890562502694),(1629,1035947767908507733),(1630,65289890294415920855195784),(1631,119859787874450),(1632,17115717210137279049449256822809690116),(1633,77682892866741631346016448),(1634,117659959255191),(1636,1148541614736023739),(1637,4169450585156001128495),(1639,48384216375325),(1640,3247009798679496687645),(1641,48384216539213),(1642,544986138285875220),(1645,1541621604640814286542195166150660),(1646,423386749323370527),(1647,1058449279075852442),(1651,1148550412104376542),(1655,3578961118364051087389),(1660,2080974),(1661,563003285439946777),(1662,17047339133),(1667,292768064330965014),(1668,14462751801482010001480),(1670,58638879653950680350498836),(1671,562985691307745300),(1673,986391685037899923),(1675,16644915320),(1677,128658296512614),(1678,1008922877246545978),(1680,1058467972988494019),(1682,62129655504975),(1683,1917055),(1685,1008923972597653593),(1686,131957099823140),(1690,1144037465016729695),(1694,900788102779117649),(1695,129207314768035),(1696,68726657818665),(1700,842268249215500451),(1703,123710025195715),(1704,131953878605936),(1706,9371765743541136859193),(1707,16644522104),(1712,1071985918628815011),(1713,64080226505939357669204055),(1718,17046683707),(1720,2080954),(1722,17047683192),(1723,14295875636),(1724,13825949821),(1726,1687738),(1727,1148547112361484474),(1728,106663500800151),(1730,136351925117048),(1732,17047175226),(1733,140203773485242),(1734,16040845507),(1736,544992183921860649),(1741,120410080493663),(1744,7896026217646117584958),(1745,1153061707037999319),(1747,680110070495371349),(1750,1062978718233223341),(1753,113262181187739),(1754,127008559980710),(1758,3431387164674863005725),(1759,13825982647),(1763,1013430877136019658),(1764,8191327264457073377426),(1765,14698504387),(1769,128654941421636),(1770,9408830389920308936850),(1775,963883583377711193),(1777,77077323030681707787894974),(1778,16644685944),(1782,999919526551707795),(1783,1080992561751711814),(1785,963880279742406727),(1786,77078171621434346637320360),(1787,120960977428627),(1789,5152346130130824023819818678747296),(1794,873798943896707223),(1795,72544183262020521629155434),(1796,968384434159239314),(1802,105563922063512),(1803,8389304397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1846902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd601a86a71a2d 0x26cc32080cd0799 0x13c4ac89171272 0x115c6df40838146) (w 0x20a048c0cd0666 0x317425241438d8a 0xe840ed41ed8a92 0x26cc0638ab90c92)) (q (w 0x29dc0f685031106 0x135c1778255012a 0x24444ae88b511fa 0x255c3f988691266) (w 0x20c02788c30286 0x1524291809112ea 0x3852041c0a3006a 0x15242b685b90a06))) (q (q (w 0x1822048c70313d6 0x148c048848108f6 0x1aac04140918a92 0xcdc05180350122) (w 0xa52041c6a71a2e 0x20c027830d0e0e 0x133a048c0350146 0xcbc08b86f91b96)) (q (w 0x1c1c37941438e0e 0x76c334842a83b7 0x148c4f580910286 0xd404180a30a92) (w 0x1524291846709de 0xd6051804f006a 0x2e4a041c2a704e5 0x24641f83dd14a6)))) (q (q (q (w 0x28e30882110d3d 0x161c268855d0121 0x16242be804f0d4e 0xf720a1c4bf0123) (w 0xd402781430cde 0x4c36782c883b7 0x50c320866f0dae 0x50e01a804f03b6)) (q (w 0x1a9c38c80910de5 0x76e0a180351b16 0x153c1e584890fc5 0x13c4c6841103c2) (w 0x50c6be8091006a 0x7ac1898b9483db 0x1f5400a839f0386 0x26344fe841110da))) (q (q (w 0x1bcc1aa83510fa2 0xd4353830b16f6 0x12426381db0266 0x50c048865109e6) (w 0x1f42024c1ed009e 0x13c0f680490cde 0x1263558091006a 0x50e01a84b30d45)) (q (w 0x1a7c1208df50df5 0x12cc0338637090a 0xd4048866104ae 0x76e02786a700a2) (w 0x1b438287931205 0x196c29587bb13fe 0x8b4351843b131a 0x180436f89b30ba2))))) (q (q (q (q (w 0xe9c41988710cf6 0x13c4ac8953122e 0x134449c80350092 0x13c37541ed8d4e) (w 0x8b60f6804903b6 0x1240f681db1af1 0xe742df83da8593 0x237c46c83a700de)) (q (w 0x118432786c9114a 0xf2c4ff87e30e0a 0x263420881e10a56 0x76c027822d0592) (w 0x134401a80910092 0x1f42037c1ed0d4e 0x28a0f0c091009e 0x2b343ea83d7089a))) (q (q (w 0x19844c684110aa2 0x14401a806f03c2 0x1240ed804f0d4e 0xc5c40340498d56) (w 0x8641bf864905ae 0x5ec0f387ef1366 0xa0c05f85c3034a 0xad43c087790036)) (q (w 0xf7441f84291726 0xd3c44b81f7039a 0x95c0a18df70022 0x2442a48d21131a) (w 0x17dc0248859006a 0xd2027c6a7009e 0x1242a4804f1afe 0xda412b404f8d56)))) (q (q (q (w 0x13c3308ce680df 0x12604880350092 0xd435384b31bc9 0x1244b58d850092) (w 0x81452640358d4e 0x12632189a10d0a 0x13e05785050949 0x2462fc804d07ed)) (q (w 0x34b44198c171175 0xfd402585f88287 0xedc1bd41db87e6 0x108420d859e83c3) (w 0x4421483f483db 0x115c4734219939e 0x148c4de8b27045b 0x76a164c2850d4e))) (q (q (w 0x1e120edc45b08a2 0x233c3428bef15ce 0x1b144f2886912ba 0x1fa417b8829135a) (w 0x1f72173c6dd12fe 0x50c19483af012e 0xdc41c787830f16 0x6b4232846b1bde)) (q (w 0x13ac2e786831382 0x256446a86431052 0x20cc4a988bb1112 0x25844b387fb10e2) (w 0x121c10c409792ee 0x76c33a41438ce2 0x12743538b270286 0xa14164854f092e)))))) (q (q (q (q (q (w 0xb9c04b41db806a 0x14ac1e8848b03b6 0x50c32089770402 0x125c24e8b27159a) (w 0xd414282c90a9e 0x7cc4c240978d4e 0x1c641818c830cea 0x25c1998ded0dee)) (q (w 0x125c24e8b270286 0x1a9c1648acd0a9e 0x1a9c68b8285006a 0x13c428280da812f) (w 0x4c01240db806a 0x25e35580968287 0xcda0edc2bd14fd 0xde41f64097812e))) (q (q (w 0x3e41fa421988a6 0x23ac23b84530b6a 0x12944f586ab0172 0x15242be85010a46) (w 0x88a07cc035012e 0x18e416a82d1132a 0x23408c422392ee 0x12c12584a30446)) (q (w 0x4ac0b280690d56 0x16cc2da83fb0e0e 0x2ba40b3847708a6 0x148c31c80f9072a) (w 0x15242be850113d6 0x12b2046c035012e 0x2d441c78783180e 0x1fbc500818103da)))) (q (q (q (w 0x225c01a83d10916 0x1aac25a40978d46 0xbc04bc08d012e 0x1ecc41c801b0ef2) (w 0x2ab41ba800f1726 0x161c2ae86a70022 0x9207cc3ef0b12 0x2634282804f0022)) (q (w 0x148c046840b1a42 0x27c6264025806a 0xf74341856705c2 0xbc00d8625012e) (w 0x190433589e3051a 0x379435187b3176a 0x445028b930402 0x263412b8b27112e))) (q (q (w 0x1a9c04685231a42 0x2e425284f1098e 0xd407c8525004a 0xfdc0088038809f) (w 0x13c0cb8133079e 0x148c3b48d21131a 0x2e425284f1011a 0xd407c8525004a)) (q (w 0x1aac07c808d143e 0x12cc0088142804b 0x682027c08d006a 0x104443740978b9a) (w 0x235414c8a78813f 0x46649c88891176 0x25a095c4b3001d 0x2b341e78a890c82))))) (q (q (q (q (w 0x27c24383f3073e 0x153c0278133006a 0x125c04680f9057e 0x60c2b24097804a) (w 0xd4027809f012e 0x3e401284970a9e 0xc44007404f811a 0x19bc0074097811a)) (q (w 0x94566804f012e 0x8fc1634025811a 0x27a027c1e703d2 0x23407c85c70966) (w 0xd4012839306fa 0x12744c6800e812f 0x96012808d012e 0x343c2fc8a370655))) (q (q (w 0xe401f87f507f2 0x379435180110fbe 0x2e461786d7039a 0x1a9c28084a5012a) (w 0xd42a4898d1a42 0x234012857d13d6 0x25c1be85c6812f 0x15f42a4898d1a42)) (q (w 0x25e355808d004a 0x25c0898df71b65 0x15f42a489eb131a 0x402012c08d004a) (w 0x142046c3e5058a 0x141463840978bca 0x5a4282808c8173 0xd427882b2811b)))) (q (q (q (w 0x4ce23c834281f3 0xfc214847f16fd 0x372c0998011082e 0x22ea0a1c523137a) (w 0x4020b2c2810b6e 0x308c162809501ba 0x11e41fe804b02ca 0x1544282816911ce)) (q (w 0x25c28281430942 0xa1401280350d4e 0x45c099852882cb 0x14140b2807b80f6) (w 0x1a9c01a8025012e 0x2e3c08c4133850a 0x18ec02b41659a2e 0x17041b8838f0f12))) (q (q (w 0x14fc29e8d1b0ba2 0x15e161811913ca 0x24dc44389bb11a5 0x67430b816500ae) (w 0x13412083eb0d3e 0x1eb403483f70402 0x11e42028dd508a6 0x239c18b86d105aa)) (q (w 0x122c06682b90df6 0x26f4291813307a2 0x50c2788525022a 0x943538097050a) (w 0x148c4de822d006a 0xc5c1bb4057850a 0x1cc16f828105ae 0x1264573889c80e7))))))) (q (q (q (q (q (q (w 0xfc0f980731172 0x1341fb83bb0766 0x1b440ce8164809b 0x87c10b82d703ca) (w 0x90434f86170522 0x25c4738479009a 0xb1c56685510a56 0xd406d807a809b)) (q (w 0x3e40264073804a 0x15c25080730266 0xd40128097050a 0x19a4473404d8d4e) (w 0x25c2508073009a 0xa143538035004a 0xcdc14280250896 0x15e10c8528809b))) (q (q (w 0x374a039c7050de5 0x1ee28283fb0096 0x36845d78b990b59 0x1eb44dd40db92ea) (w 0x22e449b888711a6 0x128c06dc31701b6 0x114c23c8c2300f6 0x9404b852315d2)) (q (w 0xd4026837d0d4e 0x63203dc285019a 0x308c66280dd06d6 0x33401280350dae) (w 0x3e406d86fa8233 0x2b3424f8119011a 0x25c066807b0aa2 0xdf43538025050a)))) (q (q (q (w 0x1ee01a804d072a 0x9403d86690559 0xd40268393050a 0x12c400404d866e) (w 0xcdc225802480f7 0x1363558285009a 0x11842828a711769 0x20e401f83f707f2)) (q (w 0xdd43d9832b0852 0x13455680110256 0x1a9c01a8025012e 0xfbc2c485870aba) (w 0x30840c0865681b7 0x1fdc3178631189e 0x25cc17785c104aa 0xcac3bc802f0f02))) (q (q (w 0x1ecc3518b9307ba 0xd3c41c889715a2 0x146455680110256 0x25c02686610c02) (w 0x161c2ae86a7004a 0x36c1c9837d0b12 0x36e35583ef006a 0x14145da827f0de9)) (q (w 0x44214803507f2 0x61c34e81a481f3 0xdf42e085c50c2e 0xd404b870501f2) (w 0x9402f8bfb0d4e 0x2e8401286611aee 0x36c1ba8ad11726 0x13433085870b12))))) (q (q (q (q (w 0x1a9c01a8025012e 0x1bec0278df481b7 0x95c2508115011a 0xd404b8ad10a4a) (w 0x94c0bd8039039a 0x4436b8255012a 0xa4c1778a1f1a42 0x37943518c2f0656)) (q (w 0x1a9c06d80250cc2 0x1a8c6bc804d131a 0x35e2027c04d131a 0x1c1437c808d865e) (w 0x9433086a3009e 0x1aac026898d01b6 0x94330806e809f 0x11e420880a280df))) (q (q (w 0x28c5fa80748147 0x1984566855107ae 0x25c06d804f00de 0x1343538035004a) (w 0x15f43818bfc809b 0x9601a8025009a 0x188201ac569123d 0x1a1438e8789046e)) (q (w 0x190c4d08443155e 0x248430c8b051382 0x247c49188f3124a 0x18a40bf85c2809b) (w 0x32c064822b0936 0x945b7404f8756 0x14ec56a849080df 0x32c29d828e80eb)))) (q (q (q (w 0xeb42cf85a51562 0x25e4ac895311aa 0x2aca051c28904c5 0x1d425589df009e) (w 0x12ac559809708d6 0x25643fd883311aa 0xfda03ac96710e2 0x1fd414340978bda)) (q (w 0xdd4007803f039a 0x173a06dc5890022 0x13245e2804f0c96 0xeb41d580cb1302) (w 0x12ac2d081210192 0x13e26484911566 0x20fc1be8be307ed 0x1442648811091e))) (q (q (w 0xbc01c804f0036 0x3c01f87810ef2 0xf7401281750022 0x13c44b8d78809f) (w 0x2ab406d86a3131e 0x161c5c980250aba 0x441ba800f0f66 0x1fd4369404f8b12)) (q (w 0xfc02780430176 0xdd40e6800f0022 0xb32027c0250b12 0x36e17183450406) (w 0x3e61d583ad1981 0x31a40c081d10b81 0x21540268b050c32 0x190c19e891f1036)))))) (q (q (q (q (q (w 0x1364908923124a 0x9e208cc7691875 0xdca095c2710a8e 0x1d140c54133870a) (w 0x174409989808287 0x4ce2b384a90192 0x25720b2c56719b9 0x59e20089610b56)) (q (w 0x2b3a0b4ca3f1205 0x27dc6678731041e 0x154c05289a28307 0x1b2419240a5950e) (w 0x385c50080eb0416 0x65e09981e2831b 0x6865a785cb04cd 0x6a0e8c0bb066d))) (q (q (w 0x4441f87c90366 0x25a0d9c7b30026 0x1a0c1be81a508c2 0x6c30c89c1155e) (w 0x4c00884290f92 0x19c4320832b139e 0x6ce00781b2812f 0xdc0198b4f103d)) (q (w 0x7962b184aa83c7 0xca438d80c90fc9 0xcc257881e83cf 0x190c3d24033806e) (w 0x248447988c5009a 0x20d402440378cf6 0x25f43a28619160a 0x26844fb8165035a)))) (q (q (q (w 0x1263218c6713be 0x1360d6831d04c5 0x6ca0f2c3ad03c9 0x1904506800f012e) (w 0x25e38c804f0de6 0xdc49141b38cf6 0x1b1402488d4806f 0x385c17081c08093)) (q (w 0x59c3c982f305e2 0x124200896111fa 0xdc34581e313be 0x25c433d8977135a) (w 0xcdc5eb80250366 0xe2c3e98916806f 0xd1412882fc82cf 0x1c944be877b0efe))) (q (q (w 0x1704249820d17d6 0x33440b3848f0b8a 0xa240b28a870876 0xc5c43888d50d46) (w 0xb2c4d686c513ee 0x1bc02786650df6 0x324053410f821e 0x1c943a782651376)) (q (w 0x33440b3cbc51926 0x15d466a872f0367 0x10044b088fd119e 0x27dc0878869129a) (w 0x199437d831703c6 0x25c404b806f009e 0x25e19b8bd7004a 0x1fe410286230b85))))) (q (q (q (q (w 0x1bec18b8cd1068a 0x2940c186a30cd2 0x2a1c329897d0652 0x254c4b081e502ca) (w 0xb2c651804f10e2 0xa2401989f70d16 0x1d8404d8196814b 0x59418e8c270382)) (q (w 0x324c5e288690922 0x840d982890a72 0x1cbc5e28c930716 0x1afc24886c510d2) (w 0x27dc4ef89ad0a72 0x146401980a50512 0x1bc0b488bf0d16 0x25c0128971006e))) (q (q (w 0x1c62019c33717ae 0x33419986f70562 0xcdc019825f009e 0x199403940339a2e) (w 0x1be33886a2806f 0x1ce0278037164e 0x1c8c0f380c918e9 0xcda04bc7350e62)) (q (w 0x21ea039c03300e6 0xcc01b8b270ce2 0x1ce19b8073009e 0x256402481c912cd) (w 0x13c419895312c2 0x82c0e04049865e 0x5941708a01071a 0x1b740f288cf024a)))) (q (q (q (w 0x259466a86c51a36 0x26b429c867b12ee 0xcc0398b6f0092 0x323204dc02512e2) (w 0x2dbc024809b0896 0x13c4b8803300e6 0x70a024cbd7004a 0xcda04dc55902e6)) (q (w 0x18402e40498092 0x173c34540618662 0x1840ce8641014b 0x13c19886fb1bda) (w 0xcdc019804900e6 0xc4423440339a2e 0x1bcc0eb841104fa 0x1b72024cc6f0cd6))) (q (q (w 0xad450080eb03aa 0x940ba86a30596 0x20c419e8cd518a6 0x6c4c787810e32) (w 0x1ecc32086610ef2 0x5d435180130022 0x9411986fb0dee 0x1860278ded0066)) (q (w 0xbc3bc87a302cd 0x3c00880130f02 0xa2418b8cd10922 0x940ba832f0656) (w 0x443d9898f0d46 0x1a8c5fd800f0026 0x186030802512e2 0x18433780b1164d)))))))) (q (q (q (q (q (q (q (w 0x225a030c033009e 0x1ce12f83330466 0x14a44358115118d 0x2c633784111316) (w 0x9403980611726 0x3792030c033009e 0x13c01280610162 0x43406d40618066)) (q (w 0x32400380970eae 0x5dc0de400784ca 0x23a4092818c8163 0x1c1427640db872e) (w 0x347406d8cd4821b 0x192c3d240db91da 0x42e569810a821f 0x1bda0b3c0611af9))) (q (q (w 0x238a0b4c6fb1986 0xdc36a40db81b6 0xf1c208866f10fe 0x13c019806102ce) (w 0xeac2e5810a806f 0x1e5c0998b4f04d6 0x43c03a872712fa 0x20cc3fd8871178a)) (q (w 0x25644b3816511da 0x1464494895311aa 0xc5c21d8601004a 0x941de40758466) (w 0x42c36480da8217 0x19bc379870500ea 0x13c1e3833d006e 0x25c4019806102ce)))) (q (q (q (w 0xde030807d004a 0x27c29481131509 0x1c6403ac4110cde 0x8cc37980370662) (w 0xcc02781670cde 0xce0308d5700c2 0x34f201bc00f0335 0xd470386830d8a)) (q (w 0xda01acca312ee 0x2dea030c033009e 0x344a03ec409066a 0x21ac0fe8c4715d6) (w 0x13c0128071137a 0x9741688008813f 0x1ab407b80f100c6 0x2f840b980d70bae))) (q (q (w 0x12ec593809f002a 0xe640cf832f13ce 0x18463d83c50ce2 0x94019804f0d76) (w 0x6742e8868a8013 0x91c356818f02f2 0x27c2ad84370d3e 0x144435811505aa)) (q (w 0x2c9c2918529065e 0x114c1df844d16f6 0xcc027839f08b6 0x26004802500c2) (w 0x14632086690069 0x1d0c12e82c10321 0x10c4028845e80c7 0x3c403184050a46))))) (q (q (q (q (w 0x5406b8a9b01ee 0x1843568983013e 0x12ec4f380250d76 0x146019804f0012) (w 0x19043348a9b0069 0x1441978b7b1bda 0xcc02780250012 0xf5c4ce400980c2)) (q (w 0x45408b82d500e2 0x27f411986cb139a 0x94004866f0822 0x54a004c0610066) (w 0x190404880a5033a 0x156c28b8433019a 0x279c25d811501a6 0x114438c85230a52))) (q (q (w 0x31ec334845708b6 0x1cc19980cd0dee 0x184019804f0012 0xd619b8009804a) (w 0x263443587410c19 0x1c1401280350822 0x2420486f300fa 0xd6027803300c2)) (q (w 0xd41858075066d 0x13c01980610812 0x940e840098012 0x65418d40338012) (w 0x7fc040841110fe 0x2402780430066 0x15f437d4009804a 0x12dc25d40338012)))) (q (q (q (w 0xd6004857d13ce 0xe7c25d84f505a5 0x25844b389590b9a 0x242be80251252) (w 0x15c2d784ba8087 0x13e004857d0a4a 0x277c504831f012d 0x1a0c36e8cd30a86)) (q (w 0x21f4569826d099a 0x68c3ae834880a3 0x2b5c16940578472 0x32c0ce8057113e) (w 0x10ec13282631376 0x1bec18b8cd10d46 0x20cc438857d0b26 0x824381896712c2))) (q (q (w 0x1c1c48188d50512 0x9400489291272 0x1bc066405780de 0xd2030c0090afa) (w 0x13c08b86a3078a 0x15e19b806100ae 0x3e4504831f0e8d 0x173c1d583ad0ca6)) (q (w 0x317c30e883a80c3 0x3cc44f88db0b6a 0x36445d82af0a16 0x19d413c84510256) (w 0xccc066805d1bda 0x164c28c806111aa 0x1fec43880090afa 0x17341d58b9d1066)))))) (q (q (q (q (q (w 0x240c49c89290412 0x190c01285cf033a 0x1e544b3896112b2 0x378c6e3406192c2) (w 0xccc066845708b6 0x190c021806080c7 0x25844b3805712b2 0x10e00487030e0e)) (q (w 0x18202bc3990d45 0x15c004857d052a 0x15e19b8043044a 0x14a427c8333087d) (w 0x115c6d1840913ce 0x2db43798037139e 0x242be804300ae 0x24ca02bc87b0087))) (q (q (w 0x1863628923099a 0x1be2578c3d04d1 0x31c28a815d0691 0x1d603c806f0196) (w 0x1d203cc6c50085 0x1d652d89a30eb6 0xe0424887e90ef9 0x32403a862b0a82)) (q (w 0x37540b6806f018e 0x334421d85931bee 0x242be86fb062e 0x32c0e0406f8ce2) (w 0x25dc1c682651996 0x1bc295848f12ba 0x23f42ba8cd114b6 0x21a44ae88cf1266)))) (q (q (q (w 0x1e449187f31056 0x1c1c38180250086 0x1bec18b80cd0876 0x15c33880090afa) (w 0x186021802500c2 0x1cc40e080cb1909 0x1be434882b0fe6 0xe04344833f100d)) (q (w 0xbcc178806f19a6 0x332c43487f30dba 0x98424d85d080eb 0x296c0d0831f0192) (w 0x3754037805102da 0x150c2a086db1bee 0x10ec66580750a56 0x1334434882b0fe6))) (q (q (w 0x226a028c0251246 0x173c557819d1632 0xccc0668ded0c82 0x242be8051119e) (w 0x1c1c47e89771266 0x1be004870312ba 0x15d402e8a6d0199 0x1e44ab806f04f6)) (q (w 0x10c2be805700c2 0x1f2202bc0090e0e 0x176009800f0022 0x18a02bc057066d) (w 0x2442030c0090afa 0x18401a83b91556 0x13c2be8117006e 0x1c0c4ae80251246))))) (q (q (q (q (w 0x15c03c83370012 0xccc37b40358086 0xa244bb8050809f 0x27fc499895712ba) (w 0x15f402788cf0086 0xd402e83990012 0xa5447e404380f2 0x242be80790086)) (q (w 0x13e40704043806a 0x273c6d1845713ce 0x13c02186f3006e 0xcdc01a80090afa) (w 0x15044d140359a2e 0x32c064897d181e 0x98c52d82650356 0x334c237403794ae))) (q (q (w 0x19043cc86831366 0xc5c18f80330652 0x242c98ccb006e 0x189426689df0512) (w 0x6c01f89e71726 0x2fec3c08779005e 0x1b5c00783dd0656 0x4435181750026)) (q (w 0x242be80250092 0x31bc3838334805f 0x1c1c01780090afa 0xce01a80090e06) (w 0x1c21184251061 0x2ffc5258d2510fa 0x32c064849b0956 0x2cf413281ad0356)))) (q (q (q (w 0x23b418c828919a2 0x24a443887fb1066 0x256449c82091206 0x150c398400791aa) (w 0x385c0c185ab02fe 0x32424d84cd1402 0xca45ff8ab30956 0x164c36f831f063a)) (q (w 0x21243ed881313be 0x23941de88df099a 0xeac5ff84aa806f 0x99440381ad0196) (w 0x13344ef803704c6 0x204c42488df11ca 0xa242c986df0fb6 0x77442b86c9077a))) (q (q (w 0x1e2c986df000e 0x13d42d78d210791 0x242be8a0713ce 0xa2454588ec806f) (w 0x1c1c0178a248087 0x10c36480090e06 0xbc0038037017a 0x9400487030e0e)) (q (w 0x1c1c01783c10a32 0xbc0fd80090e06 0x29bc00487030e0e 0x1c0c01a802f0066) (w 0x35f2003c0090e0e 0x1e01a800700e6 0x152019c0130d79 0x273434b85291512))))))) (q (q (q (q (q (q (w 0x104433780090afa 0x19bc38182fa806f 0x1c004857d0d1a 0x33240174007806a) (w 0x35f433d800900e6 0xd340174043806a 0xbe004857d00e6 0x15f401a80070fc1)) (q (w 0xd346a840498012 0x124004857d005e 0xbe01a80070086 0x1a8c019808d0219) (w 0x10c004857d005e 0x15f4003883d006a 0x3794003c0350012 0xbc01b8d56805f))) (q (q (w 0x4d2003c035000e 0x1e0048007004a 0x260a0813f04c9 0x31dc2cf837d0e91) (w 0x22b2012c4cd167e 0x17b42eb8c010cda 0xbc1dd8bce805f 0x294435288b2805f)) (q (w 0xce1be830f086a 0x3740c781b503d1 0x1aac5a540358076 0x1aa46ba8867169e) (w 0xde3c6839f017a 0x10e1848c5b00d1 0xfec1fc815f085e 0x12615e804b0e66)))) (q (q (q (w 0x7ac1b1826f0385 0x1ad42968946809f 0x22cc41882e500a3 0x219c5a589ab1aea) (w 0x9140e181ea80ab 0xc3c21a843300aa 0x1560c783f706fa 0x12b40718a011269)) (q (w 0x15202bc8671356 0x15c2f9847f006e 0x2f415e804b019e 0x1414285850f098e) (w 0xfda02ac17b09fa 0x12c2f9847f006e 0x15401d839100ae 0x141428584c7017a))) (q (q (w 0xc240c7817b09fa 0x155c2ac8173009e 0xaf402582450be6 0x5ec02b403781ea) (w 0x142c28284fd006e 0x38a01bc0bd098e 0x97417f89ab1712 0x141428580bd006e)) (q (w 0xde15e80f109fa 0x251a01dc6b5072d 0xec49c895308e6 0x15600385f30077) (w 0x1c1451d81cd0aad 0xbfc02a803b048a 0x142c26380bd05be 0x1c15e84fd0a0a))))) (q (q (q (q (w 0x1c144f7403b806e 0x101c427845e80ab 0x34b202ec4950cde 0x1a423a805d16e6) (w 0x1b5c66284e9027a 0x1c1b3832f0662 0x9740c9817b04b2 0x101c19b405580aa)) (q (w 0xfc41f4806908be 0x1b5c662804f027a 0x1bbc376833106aa 0x13a412e819304b2) (w 0x9202ac00700aa 0x254c4a3852d0abe 0x964b589291272 0x1541b181d916e6))) (q (q (w 0x12c01d825d000e 0x3c428284fd01ea 0xdc15e850f0a16 0x33140e9812a80ab) (w 0xcbc16c83631656 0xdc01d825d00aa 0x3d427e80f1057a 0x17b45b082b8806f)) (q (w 0xbfc431403b806e 0x74c3338dfa80ab 0x97436b80650bae 0x142c28783e300aa) (w 0xbc2f682bd01ea 0x15607880370076 0xeec02ec47507ed 0x18e0e985dc80c3)))) (q (q (q (w 0x17b4025805500c1 0x11e43884055806e 0x5c1cd836d07ee 0x1b5c1dd8a4701ba) (w 0x972032c3090bda 0x154184806500c6 0x142c28786d70776 0x3c407a84fd0a0a)) (q (w 0xaf401b85ed0076 0x282c06e40378096 0xfec05684511422 0x17b436b83bb0092) (w 0x13a01dc0370096 0xe441848069047e 0xee431e404f90e6 0x15600c8011006a))) (q (q (w 0x13c1fc83b30dad 0x2d4077805510e6 0xaf402580b7015a 0x15a027c03b006e) (w 0xd4c1ca86f912e2 0x7ac034824506c2 0x21dc0e1817b0326 0xd41fe8015019e)) (q (w 0x2ee41d9845b089a 0x57c35486d70772 0x13c399804902c6 0xdc05e82bd0096) (w 0x11cc49b40358076 0x1442484049928a 0x246c239891c809f 0x25c4350804f00a3)))))) (q (q (q (q (q (w 0x35d45a7886680ab 0x1c00e40579696 0x1afc5ae85a6803b 0x11cc1cf89470d6a) (w 0x2c7449c4063969e 0x1a84024806300cb 0x25c4350805112e2 0x1460a581630093)) (q (w 0x2f415e804b197a 0xd42fa801d006e 0x24a2031c6ab0076 0x144399406f96ea) (w 0xdc05e82bd0096 0xec01a85f5003a 0x2f402a40518d56 0xec01a85f5003a))) (q (q (w 0x15602880950d56 0x291419885830fcd 0xfd41cf805700e7 0x1aac02a85f5017a) (w 0x12c01b803500c6 0x1d623b86d680af 0x35d443384cd0925 0x15c1be80731696)) (q (w 0x14404a805500ea 0x17d401b80630d56 0x1f2c5334051806a 0xec00e80370dae) (w 0xd602880350bea 0xaf405a815f0e65 0x16340038590806f 0xd451b84c10077)))) (q (q (q (w 0xec0088e090096 0xaf408180ad146e 0x124a028c0350096 0x35d45a589ab09be) (w 0x168435a892880ab 0x25c43508057809e 0xfd41be80550b16 0x113c2f685f5003a)) (q (w 0x15740288bb908b2 0x40c05b8095146e 0x76c0a5804b057a 0x13c4934051806a) (w 0x12a463b405592e2 0x15c027891b123a 0x25c402486a100aa 0x2dc04a8a370093))) (q (q (w 0x52c02582bd0206 0x934489803503b6 0x64c11f855880ab 0xfec23a806900c7) (w 0xdc02585ed0776 0xecc213806880e7 0x15640b9803d0326 0x74056803703d6)) (q (w 0x40c05b800701a2 0xd40258a37057a 0x124c5a5407580e6 0x1a423a83fd06fa) (w 0x744b88075047e 0x28dc02a800701a2 0x40c05b8095006e 0x1cc02582bd006a))))) (q (q (q (q (w 0x1560288035145a 0x1ce26183b51b91 0x1540088013007d 0x12c15e8103015a) (w 0x17d40244075806a 0x10bc03b80688093 0x1e664583f90ad6 0x4c31e40498092)) (q (w 0xaf408180b70bda 0x1d402a80350096 0x34400e807880fb 0x1d403e8049000e) (w 0x14402a801100e6 0x25405b80ad0296 0x40c51b803703b6 0xde01a82bd0096))) (q (q (w 0x155c1fb83910079 0xaf4025824508fe 0x15c0278bc08093 0x12403440518d42) (w 0x12615e804b00ee 0x141428584c700a1 0x33e202ac03709fa 0x14202ac055000e)) (q (w 0x26c0f54057803a 0x1a1a039c2bd0096 0x2f3429c84610c8e 0x124c1be849107ee) (w 0x1c5a589ab0d36 0x15c118824500a2 0x2d40af8b5880eb 0xca03bc035057a)))) (q (q (q (w 0x27cc155817306ae 0x7ac039855907ee 0x15c03a806708ea 0xaf4025804316b2) (w 0x142c28784c7006a 0x15401b84fd0a0a 0x1c44549403380ee 0x5cc50d825b0092)) (q (w 0x1d40f580730ab2 0xd415e804b00ae 0x1414285850f098e 0x3ec056807709fa) (w 0x34d2019c0370066 0x26ac24884ab0a72 0x1440038b4b10ce 0x142c2638033073e))) (q (q (w 0xce01b84fd0a0a 0x26ac24885970955 0x142c2638b4b10ce 0x2472028c4fd0a0a) (w 0x156027891b18ee 0x1544938b090921 0x131c02880070d42 0x141428784fd0a16)) (q (w 0xef2028c033006e 0x106350804f0082 0x1a84020804f1251 0x141428584c7000e) (w 0x6434a4041806e 0x17cc2ab80490ab2 0x12603b82bd048a 0x191c07180e71429))))))))) (q (q (q (q (q (q (q (q (w 0x2f3429c859712de 0x2d2c4d5869b0922 0x1441cf80410092 0x141427e850b098e) (w 0x52c07e80ad006e 0xd402582bd0066 0x9741ad85588067 0x10601a82bd16b2)) (q (w 0x734024c3b300b9 0x10c025803d0722 0xaf4019809500ee 0xe440248012807b) (w 0x1c415a85c28093 0x7ac12280490ffa 0x1040bd818f007a 0x25403b80430096))) (q (q (w 0x275a01ec2bd0066 0x16842b086c713ea 0x14b451440438d6a 0x1264948939128e) (w 0x7460986a10086 0x13f428584c7007a 0x52c01b85050a1e 0xaf4019809516b2)) (q (w 0x19bc160403d806a 0xb5c12e86fb001e 0x15742b0832f05fe 0x1ad402185a1023a) (w 0x12600e86a10092 0x284c37b836100e5 0x4742ae8561065e 0x1a8435a80430b42)))) (q (q (q (w 0x2d640a5803d0092 0x131c28284fd00ee 0xdc287850b006a 0x10e15e8033012a) (w 0x1c04981171711 0x25401e80350086 0x12342d040438066 0x9400385c51a6a)) (q (w 0x5ec021892912a6 0x52c01e80490082 0x13f403b804b16b2 0x131c287850b0a0a) (w 0x25415e8035006e 0x17b403140258066 0x4640f04033804a 0x942f685050a16))) (q (q (w 0x33f201ac0370096 0xde3fe8cbf000e 0x17b451e8061006a 0x1a401282bd0096) (w 0xda01ac0770066 0x10e1c8803d80e2 0x18401a83b7006d 0x12c2f68a3d0086)) (q (w 0xcc0348025057a 0x1b0c696403580ee 0x175c338866d005e 0x3c020817b0776) (w 0x942f68035015a 0x199c21a869e805f 0x276c0e6847f00c2 0xcc034802f048a))))) (q (q (q (q (w 0x12c03b80250bda 0x8fc0cc4025857a 0x732017c1eb03d2 0xce5f382750afe) (w 0x251c4a9852d1251 0x2bb454440358d6a 0x135423940379042 0x19fc16c4041818e)) (q (w 0xe2c48b4043990e 0x13e36189488093 0x1b0c38a80bb14cd 0x2174003887480a3) (w 0x2504330805e80ab 0x1c46488f71286 0x1763f687ce80af 0x25ba030c4b91801))) (q (q (w 0x1a8a031c92b0a72 0x17941fd40718d8e 0xe46ef88390906 0x44009800f007e) (w 0x137c4ec880a80e7 0xfec24187b31072 0x3c01f80390dae 0x379426380110026)) (q (w 0x372465987aa80eb 0x139c3d98ddf098e 0x4c008800f107e 0x1eaa03acde500ea) (w 0x1e66e480778d9a 0x131c0088013001e 0x17cc56381a480fb 0x1aac617807d1bbe)))) (q (q (q (w 0xfd203ec37d10be 0x1e46ef40818906 0xfc01c807d0102 0x131c0088013001e) (w 0x2a0441c407990be 0x44007801d00f2 0x1d46f284c70026 0x1d4260807280eb)) (q (w 0x4c007803f0dae 0x1ce6f284c70022 0x12f46e4807710bd 0x138c3d98b93107e) (w 0x1cc40584df099a 0x4c007803f0dae 0x1ce6f284c70022 0x41426081631071))) (q (q (w 0xe436b82a1176a 0x44009800f007e 0x2ed203ac27b098e 0x2e4c41c84db146e) (w 0x4400780390dae 0x130403bc4c70026 0xfc36b80750f72 0x131c0088013001e)) (q (w 0x2e4c05b8d6280eb 0x30bc5da84c10206 0x1d41958293053e 0xfc01c86d704f6) (w 0x131c0088013001e 0x30bc60587fc80eb 0x9dc0a580b7062e 0x1b5c0e681050206)))))) (q (q (q (q (q (w 0x202c03a84c70072 0x44009800f099a 0x37945c984db176a 0x7342f085f880f3) (w 0x440078013007e 0x2abc15a86a280fb 0x4c00d807d0c82 0x270c0d28011001e)) (q (w 0xa9c0d28c2f030e 0xfc01c8079055e 0x3c6ef8073098e 0x136c5da80110026) (w 0x6e1958de51726 0x1e7a01fc0951a19 0xc843638bcf000e 0x3fc0a586a31816))) (q (q (w 0x131c01c86d7007e 0x44009800f00ea 0x37945c984db176a 0x6e00d8bfb0656) (w 0x58c0d28c391001 0x1aac617801b00ee 0x133426d880b176a 0x1b5c5c98ddf1072)) (q (w 0x4400780130072 0x131c5408de500ea 0x3e008800f0026 0x33e4003807110bd) (w 0x6c2c1883c8037 0xfe26985a08073 0x922038c2a717b9 0xeec5d440738422)))) (q (q (q (w 0x207402d874080eb 0x148c098866d10fe 0x1de4fe84110b0a 0x1e649585351291) (w 0x1f60b1850b03b5 0x36d2040c4110035 0xb6a046c01b037a 0x26f401e409183f2)) (q (w 0x2cc01e40979a42 0x27e1548a128137 0x183c30a842d0829 0x1c7c1c189a2814b) (w 0x19240b086828167 0x2de331801a816b 0x6a063c45d0075 0x34651c80cf8b06))) (q (q (w 0x226206bc6c31141 0x1c06b40d98d8e 0x92410882d681af 0x1c0409440db86c6) (w 0x24e049803c81bb 0x6a070c1b71095 0x1f344b040e38cde 0x1c45640e7973e)) (q (w 0x1c42340ef81ce 0x3ce197836681e3 0x259c52e80f112cd 0xce069803281e3) (w 0x10f43ac878b0761 0xfc2cf8b5102b6 0x34e26984ab167e 0x3d6193822f0dd1))))) (q (q (q (q (w 0xae207bc4f5145d 0x273207cc01b0cda 0x133425540fb9796 0x3fe089803c81fb) (w 0x2482031c06312a9 0x1bfc01c41059976 0x240c0ac88888217 0x10344b7410d92a6)) (q (w 0x46667d88808227 0x251c4a9855f1271 0x34638380d0823b 0x46a00ac0150235) (w 0x21c01e4017802e 0x23e047803c810f 0xf208bc1170079 0x2bc01e40ad815a))) (q (q (w 0x2ae055803c815f 0xf206ac0d50079 0x19ac306403d8222 0x46e003833a8223) (w 0x81a095c00715f5 0x1c02e4131800e 0x4ce00381f480bb 0x4d64a9846d12cd)) (q (w 0x170c2e081810165 0x5060038b72827b 0x25f20a9c8ed1b12 0x23b20adc9a318ea) (w 0x8a4194415d96e6 0x15c45e1415f888e 0x5060a08d7082c3 0x192433e87b10439)))) (q (q (q (w 0x168420f807e82cf 0x5c6c0407f8b3e 0xcb45098989002a 0x4a20b9c8170546) (w 0x1be2094c7050cca 0xdf45d24175819e 0x5e62c2801a82ef 0x60e2f381b90bbd)) (q (w 0x1c0c0c6c0cf0de5 0x6462c5801a831f 0x2e61da83930171 0x6a007c3b9001d) (w 0x3ba0cac1911846 0x192c201410b8216 0x6660c886f2832f 0x1c820cdc6a70175))) (q (q (w 0x1a0c34482050452 0x149c22a801a8343 0x56c46b41a38a4a 0x11940a882a70112) (w 0x167c2d0888b014e 0x1d3445e8837157a 0x137c43a87ff0e6a 0x34fc04b415b84f6)) (q (w 0x9740ad855d0a46 0x170c248817b012a 0x137c47788bd0c4a 0x69600386c512c6) (w 0x148408a83d700b9 0x25a446680970346 0x22f43628963034a 0x24a0d2c00711de))))))) (q (q (q (q (q (q (w 0x10744b441b3815a 0x66e0cd8a66836b 0x115c20a41b79ae2 0x54a0e0c60f0c26) (w 0x2420cdcd6d0336 0x36b456641c3932e 0x14d449141c980ba 0x1b0c4a341d19282)) (q (w 0x7562f6895a83a7 0x14520ebc6ab1179 0x24ec22284ad0ace 0x222c02284f307be) (w 0x1c6c3968c730112 0x2543988735094a 0x343c0c0852b0a7e 0x20dc14982ef0fd2))) (q (q (w 0x11b427388750ffe 0x75c11b862518ca 0x1c4c1bf83891402 0x2a5c0da860b06fa) (w 0xf444b789050c4a 0x1164b6895512d2 0x12920dac85312dd 0x2543f481d78a56)) (q (w 0x1aac45e8c091a1e 0x137c4958b07120a 0x25bc4b68955098e 0xd2c614851483b3) (w 0x24ec0ac8aff1682 0x129400184f10152 0x1e1c04a8047071e 0x1cd4687872d0e9a)))) (q (q (q (w 0x302417780bf104a 0x14fc29e86ab117a 0x20dc29580630a72 0x25bc4aa88750ffe) (w 0xe1be89051232 0xa940a7880511ad 0x26401188a1008e 0x21d439a872d106e)) (q (w 0x4aa0a7c27b0ffe 0x53c0538087033e 0x56c4878d2503f2 0x21ac2f7874d04ba) (w 0x12440d28735012a 0x1aac4958e17070a 0x5ec45e82df05e6 0x1fa436e8c9303be))) (q (q (w 0x17041be80030b86 0x1b2436388ef1292 0x25b44aa88750ffe 0x6d40ec896f120a) (w 0x77a001c969008a 0x2e40bd80af0292 0x40c4ad801d1402 0x1b1c4a4896d13c2)) (q (w 0x12c27886c911de 0x5ec0a4802e808b 0x25b42e48a01003a 0x261c2f68060805f) (w 0x22b4017895b00ee 0x11405e8267033a 0xaf40a688d71aaa 0x25b4275888b0096))))) (q (q (q (q (w 0x1b2447786c71292 0x3844ad402f92de 0x17041be81330292 0x23bc363894902f6) (w 0x170c4b786250d92 0x25a4312896d115a 0x165421c404592de 0x14f439a81a10f0e)) (q (w 0x222c0ea855880c3 0x3134076823f05c2 0x15742b3859904ae 0x1e1c023838f16a2) (w 0x20dc39a81a10e5a 0x122c19e88750ffe 0x1de0bd81c507a2 0x159c0af82291891))) (q (q (w 0x106c5f781ed0d12 0x1b74128824f00ee 0xcf441b85c100c2 0x1b2447786c71292) (w 0xf442e18189038a 0x1ffc43a86250916 0xbdc29f86dc80c3 0x114030893a80ef)) (q (w 0x170c0c388a1115a 0x25a431288bd00ee 0xbc420404592de 0x255445e8045185a) (w 0x25a4001896f0c4a 0x2a340d0402f8d56 0x22f403b8a0115ce 0xbc48c846d0d56)))) (q (q (q (w 0xcf44aa88750ffe 0x25a4001896f0c4a 0x124407581ce805f 0x170c36481610416) (w 0x24ac03184df0fae 0x1ffc4b78625005e 0x25b44b4895510ea 0x326a001c003067a)) (q (w 0x1c0cd402f9886 0x1140038002808b 0x1d8c0b6811680c3 0xb7c66780b985b6) (w 0x7dc31986dd006e 0xdf41c68b8903be 0x189426688310b86 0x1524100896f1256))) (q (q (w 0x146402a8061116e 0x25b429587ff106e 0x1860038969008a 0x27416f81250171) (w 0x124436e837d006e 0x77c24781f71c2e 0x146402a8a011712 0x80429587ff106e)) (q (w 0x2e600386251256 0x3c43b80190c79 0x12c26381930576 0xdf40a48132801f) (w 0x17045c481df02f6 0x2464072800f0b86 0x2e427284e31116 0x15244b7892b0c4a)))))) (q (q (q (q (q (w 0x1144b6801d116e 0x714030893b12d2 0x114001800712b6 0xbc247400f800e) (w 0xe200ec4df17f2 0x31f402e402f8e0e 0x20463e81c88073 0x1765c5801a808b)) (q (w 0x18653381df0a92 0x154405cc1150345 0x114030800307ae 0x299c0ef8b890336) (w 0x336c0c0801c808b 0x123c3eb838d0416 0x185c1eb811f0b86 0x137c3ff883710ea))) (q (q (w 0x6a00ec19b12da 0x3074001801d07c2 0x25540ef8a67067a 0x114031892b0336) (w 0x1a45018130803b 0x22da030c40b0606 0x18e20987ed1b5a 0x2e2070c3010261)) (q (w 0x18fa05cca670a9a 0x39608b82db042e 0x256c076c9c51141 0x2f3c291866d001e) (w 0x32c432086f111ae 0x104c0338a891326 0x19c6a7869680cf 0x7405c83d701ca)))) (q (q (q (w 0x2e1453381df1712 0x1160cd8b89008a 0x4602c8b8b0021 0x256c007864101d9) (w 0x10445c5827d139a 0x2e1c19688d7179e 0x299c02283d70022 0x2e240ef801d0172)) (q (w 0xe407088b6801f 0x2e4007806118fa 0x2e240ef8a67003a 0x4601685a0801f) (w 0x21c436386c300a9 0xb601e8068803b 0xe60c786690035 0x7400f8c57008d))) (q (q (w 0x1162a08bc2803f 0x11e36385cd127d 0x1560a98b731005 0x20ca030c0ff0125) (w 0x20ca033c8370d86 0x7e410a40b98d8e 0x2e441140e1932e 0xa52033c067000e)) (q (w 0x9406c40b98322 0x35e012889f01ae 0x235400386c71191 0x235461880d70516) (w 0x16d206bc0d70516 0x30c206cc47d0a96 0x235436388c9000e 0x3b62bd801a81cb))))) (q (q (q (q (w 0x4041098cc505b5 0x335443340ff84ba 0xadc07f80951696 0x6c23b85b50a56) (w 0x9435580d90612 0x35c40b180ed0a16 0x3c4b740d994ce 0x5f409080d281db)) (q (w 0x2d442d080fd02ca 0x34d444f89390ff6 0x1b0c4d3848f0922 0x34e19e801d00ce) (w 0x11c207fc43b0035 0x1cc42d281851616 0x3fc194828f0f32 0x14dc29d816501ea))) (q (q (w 0x1b0c4d38d35113e 0x25c406988a71456 0x741e8833d0d5e 0x37c0768b5700ce) (w 0x36407280d7004a 0xbfc07940d38d56 0xadc0b1870700aa 0xb2c02a40d7800e)) (q (w 0x24742af891e81b3 0xcbc2ea825c81cb 0x124404a815305fe 0x1c01a80e501db) (w 0x25c4003811d163a 0x16844d440e58d5e 0xb5c03983630296 0x3940ae82ff065e)))) (q (q (q (w 0x25c4003803501b2 0x2b45a940738d5e 0xd941218017002a 0xbfc4fa832f025e) (w 0x1543828007056e 0x9415b80d700e6 0x5606986ab000e 0x13f425d401782f2)) (q (w 0x2b61dc801a80e7 0x5e00a801700e6 0x13f425d819114cd 0x540568017002a) (w 0x5e2f680f8802b 0x1cc2039c0b71509 0x744d140ad803a 0x35e00e873481a7))) (q (q (w 0x1c9206cc01d0e71 0x7403640e5803a 0x7439b406d80ce 0x7439340f380ce) (w 0x19c19440f580ce 0x744be40f9803a 0x19c38d410180ce 0x4860338c4c8207)) (q (w 0x4ae033801d181d 0x126a097c01d0f41 0x740114131803a 0x74258402380ce) (w 0x19c402413380ce 0x745044149803a 0x7466d414b80ce 0x74033809c829f)))))))) (q (q (q (q (q (w 0x56e00e8720813b 0x1d8a0aec01d100d 0x7464d415f803a 0x19c1ac416180ce) (w 0x19c059417d803a 0x19c09e40b3803a 0x740cb413d803a 0x7403f418580ce)) (q (w 0x19c0b3407f80ce 0x740d04067803a 0x59e07c80ac803b 0x62649f8a531215) (w 0xc8a0c9c1170a4d 0x173c4ad41978c96 0xccc14d8a0e8343 0x6d616c8b72834b))) (q (q (w 0x2dcc16c82df0db9 0x42c08c893c8393 0x251c06f86c30336 0x73e0e9819a8233) (w 0x2aac4a141d58216 0x46608c891283b3 0x23dc0edc7e91225 0x1894361819b0e02)) (q (w 0x1bf40e741dd928e 0x242a0e7c1dd1286 0x22040e78b63166e 0x4660ea893d0232) (w 0x46608c86a71239 0xd40858051128d 0x251a028c6a70232 0x22bc02888991a82)))) (q (q (q (w 0x5c40a041198d52 0x251c53381191282 0xccc04288c88233 0x198437a86c902a6) (w 0x61c4a38a670dfa 0x1aa4457811911ee 0x14607780511132 0xa5405c80c701b9)) (q (w 0x76a05cc7010216 0x23dc02889430c4a 0x1a9c533810b006a 0x14405c805480a3) (w 0x299a028c94714ce 0x1b2407640b9831a 0x24f401a84df14ce 0x1444a28947123a))) (q (q (w 0x194003886681bb 0x3b66408d2a80cb 0x4665b583931749 0x19603284d301d9) (w 0x3b62e7826d1499 0x137400380350a35 0x245c08589531252 0xccc57e410b8d4e)) (q (w 0x42c2f484d88283 0xedc05880a4831b 0x19ac2ec85d70776 0x19ac15c40a5800e) (w 0x1364085818d01de 0x22413240b1836e 0x63604086108217 0x2bfc06b80891889))))) (q (q (q (q (w 0xa2412a82eb038e 0xd9c38780da836f 0x58c15382ff065a 0x31bc2c0892c81b7) (w 0x41403c80fd03a2 0x192432684450c8a 0x1e648e8035088e 0x247207ec2f31b79)) (q (w 0x41602889450246 0x2e7c38186610171 0x241a340b994ce 0x10f40234123863e) (w 0x17240c281010d06 0x1e64555846e808f 0x8dc324868901f2 0x48c02380d304da))) (q (q (w 0x150c2a087eb0a62 0x65e3128197123a 0x73e06986c70fd5 0x7464ad8007127d) (w 0x2d1c067819d16ca 0x1b7c19982a504e2 0x23dc00a8b3a83ab 0xa3414488af1102)) (q (w 0x97c02889450506 0x114364814e83b7 0x5444084e50142 0x242c12f87eb049a) (w 0x82c02889451556 0x1b6c24840a191ee 0x6d20efc25103bb 0x2f45b881c7062e)))) (q (w 0x24f40b1807d020e 0x12c0ef84c709be 0x61c4408899057a 0x23dc05088af020a) (w 0x2514555890b0916 0x25c2df00a2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1144050660901912702),(3,2089179),(4,30790016835615),(5,68723235266605),(6,12396711969873451384904),(7,139650929770621),(8,831929559901807484198086836256),(9,1687747),(10,7416460412427028340857),(11,129208120058025),(13,206),(14,2292179704442444985689573819645956),(15,2804229382568962916361),(16,152462619176803634046282378522160112435221),(17,2804202359321729925138),(18,905329640121639065),(19,1058448727910678691),(20,292766964886396967),(21,270246767524896803),(22,7527145383217088184475),(23,140203504967873),(24,145140366901257),(25,8302007728898659770521),(26,123159933780061),(27,8670956110727110565991),(28,17114734817),(29,123160269340878),(30,873801142919995547),(31,4464548966684787662880),(32,436899197472923673),(33,7084405511050086269077),(34,68725383012429),(35,970610881869102117376756138014),(36,109959484973125),(37,4421874812761360698376924258820133),(38,463906499505610799),(39,139652607483994),(40,16711893082),(41,56826302738948395008458837),(42,1786042),(43,9408343939030293413942),(44,15906611389),(45,1085496717511090332),(46,129207717560539),(47,1148550412104114359),(48,8080547691683472654484),(49,8707921672413096992955),(50,123159664599129),(51,153826075097743392959152450351873288142852),(52,13691617436),(54,222656339492894),(55,14631469140),(56,968378385771700377),(57,132506923384988),(58,1085498367583838409),(59,563009333559205917),(60,36225763226429930015687114458030358607),(61,64382716246792943017574548),(63,18112699069061568906826395712779288580),(64,15772377291),(65,855784546662293654),(66,562985691240636452),(67,13020446739),(70,1040454121684271266),(71,106663500800149),(72,1058449279075770522),(73,873787398487720084),(75,8670969634721742938274),(77,959373384130732181),(78,382843905034723349),(79,869297544702009494),(81,544971293200932902),(82,77077692015109374010114216),(83,10182836931263069331474),(84,10182981046451145187346),(85,873787398689071253),(86,1747438439814627332),(87,959373384130699413),(88,2039932),(89,118779507625996565514174468),(90,62129655570511),(91,16175194347),(92,132506252427389),(93,136903896236219),(95,68727060471849),(98,5354796323540203158078810849796121),(99,131406673731798),(102,1148548761762881719),(103,17114603743),(104,140202833617079),(105,1769956437951479812),(106,968380584794800279),(107,1783467236833591300),(108,1823999633479925764),(109,68009198638809090744451225),(110,554663031879308143592979365978),(112,8781708630563979813020),(113,17114718443),(114,1805985234970443780),(115,1917146),(117,4612231016111216959541),(118,5922773123432322260577311881855013),(119,234),(120,1966192),(121,220457316237342),(122,224855362748446),(123,1013428127551529110),(124,213860246470686),(125,1058468521536086179),(126,4612104888930619752477),(127,79),(128,215509513912350),(129,1751936541212688388),(133,279253966913708051),(134,1008911879848820769),(135,62129319632943),(136,1148547663124029642),(137,1144019870683201599),(139,986394983572717723),(140,77077691929527786950647998),(141,8228234261749543411801),(142,1008926177660731487),(144,279803768318201326599764410372),(145,292766964886462495),(148,1148550411634352315),(149,125238534259056937489914694956558242168836),(151,237712598388891330329757057028),(152,255041944849009797557095907332),(153,37782510927670961372438549),(154,1080987064193392713),(158,118780946512572209063673860),(160,9408911463508352622755),(161,14499375053308271304738),(164,18777536133840749202593023269078810652),(165,2454426603986959475601243560665092),(166,7932969249239876427929),(167,188186231035255650212670308356),(169,1523770),(170,1148550412104114363),(173,188186230592479744849797677060),(174,255041945107354301976484962308),(175,188182603630526434778720468996),(176,25692219515670119061798916),(178,436897548205482015),(179,23576857594774246886965252),(180,77078171643962242459238590),(181,1071985918628675747),(184,1148550411902787771),(185,981890834189705397),(186,1153061708313141438),(187,122609439629381),(188,14967070935),(190,38085258972482823352860702),(193,8892402627246200119465),(194,1765473183786131486),(196,69521278309028923471233111),(197,10773132750418941878306),(198,1071986469458632874),(199,140203907727585),(200,17114587351),(201,8117553791814291906722),(202,140202162692297),(203,296761451032527646449303262337248765870135),(204,140754603065559),(205,17047691390),(207,127008291455171),(208,1144040757645918246),(209,14765744282),(210,77076917053675704140742808),(215,10846928735012546469922),(216,10847144907794660253730),(217,7158151941202637955222),(219,164712784183093701661276197320017330798596),(222,100066833784994),(223,126455112851618),(224,8707921668563799654570),(225,71939757079051679130943642),(228,8043636184737349730396),(229,1071985918763294925),(230,1687719),(231,14500122695379051708444),(232,126452293746778),(233,14630772826),(234,77077322877539526966059098),(235,972894630654935133),(236,8855419008824868773961),(237,8043266854380848488503),(238,562998337637687316),(240,1040442578087477443),(246,436900846807654469),(247,211693924048470051),(248,292768064398008357),(269,1058472920723447971),(285,11215908654132681343016),(286,855785096552456355),(310,563012083210788909),(318,8671010166567828152483),(328,1067458677488124060),(366,1058450378587398298),(368,62129655570479),(385,112163139592379),(416,1062978719642771663),(430,3219781),(431,103913848504373),(451,1148550411634155686),(455,11953868503918762827842),(468,1062978719441445071),(491,132507057873052),(492,1071986469458370723),(498,554661520316097153898801971348),(499,127558852796623),(540,802213558460706178245289640005),(568,12396716465226540220488),(569,436899197540294678),(682,1148540514955935798),(695,409875950441062425),(696,761933),(725,68727060791356),(759,1080994217731006676),(766,8855509141299348070602),(861,1008928377020252357),(881,1013431976379097286),(910,7248076835),(925,3186983),(928,131957301944492),(929,112162871140533),(930,3219749),(934,3252501),(947,3219805),(951,3350823),(959,30790016966703),(963,3252549),(967,9408924967160610488503),(969,3579082729849721724959),(986,3187055),(1003,563009333559468092),(1012,563009333223759925),(1014,1062978719441445059),(1018,1148547113099509926),(1034,8191327264457073377433),(1036,8892389111500925165755),(1040,1058466322244468931),(1042,7583735853),(1043,8781708647608557986005),(1046,1080994768224878794),(1048,544986138285875268),(1071,14631419994),(1074,1248973776296375370108051939218249912894717973),(1099,140201558499382),(1115,123709890977964),(1123,8781708646508911755420),(1134,9408681751889541669027),(1155,1058466873409659034),(1208,1117015867253227609),(1224,111063829340231),(1238,15033917536),(1241,60480052453449),(1242,932356736383549611),(1243,463904850238169129),(1245,391847256200241177),(1254,1071985917487964323),(1259,119859250700378),(1270,1058467972921188506),(1272,1148541614467752086),(1273,869299193969549462),(1278,1058466323385409690),(1280,8389533732),(1287,1148521271623344282),(1289,869297544769233046),(1290,69826572509222),(1318,88255385108873683681992741),(1321,463922444571959369),(1324,10847171960179152715815),(1325,4612194960923569881133),(1329,1785983),(1331,2080986),(1341,292764765124861984),(1342,463924094242054217),(1346,1085498367852232860),(1348,1071985918628880557),(1355,508966138030923824),(1365,68727060734025),(1367,508967238280683561),(1369,544987237797502998),(1370,1040437629546848425),(1373,83019436851287),(1374,4464548966684787482649),(1378,4169256925423215099912),(1382,121510733455532),(1385,60480052191267),(1389,32989107363881),(1390,4169401061505099178013),(1394,572010484829167638),(1395,7248191529),(1399,4464621025928227291209),(1402,83017289105463),(1404,140202162544790),(1406,1071985916682657955),(1407,3578961118364319522841),(1408,508966136890007593),(1414,72846082535912671397879968),(1425,4169428084752130842692),(1426,725115278295793720),(1432,68727060938832),(1440,436897548205678624),(1443,1040435979876753577),(1449,56826302738952798155849876),(1461,1148547112495603902),(1465,14631256189),(1467,508965588677877833),(1475,1058450378654703779),(1487,15705260157),(1490,122609439637699),(1494,292768064330965030),(1506,53332220223565),(1513,14315051718962084749330),(1519,4612122919274195558473),(1526,1085496718383702214),(1531,8744806156658789417129),(1537,98967321804908),(1541,4611978786491785977888),(1550,2080827),(1551,1058458075168858268),(1552,423386749323091987),(1554,140202699579559),(1573,1035897741606002758),(1575,3579091737047499776021),(1577,508967237542584389),(1585,499930348118155272),(1591,1148547113099706558),(1595,544988887333396550),(1609,68725651284013),(1616,1153061708111863998),(1619,66526628192329),(1626,1004369243196268566),(1628,571992890562502694),(1637,4169450585156001128495),(1642,544986138285875220),(1647,1058449279075852442),(1655,3578961118364051087389),(1667,292768064330965014),(1668,14462751801482010001480),(1671,562985691307745300),(1683,1917055),(1690,1144037465016729695),(1696,68726657818665),(1700,842268249215500451),(1703,123710025195715),(1712,1071985918628815011),(1720,2080954),(1728,106663500800151),(1734,16040845507),(1736,544992183921860649),(1741,120410080493663),(1747,680110070495371349),(1750,1062978718233223341),(1785,963880279742406727),(1794,873798943896707223),(1803,8389304397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1846902 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5b440a83b50dc5 0x93410587eb02be 0x2abc0068b0080fb 0x1604069879b00fa) (w 0x82c3128a671c2e 0x24b426f893d098e 0x23dc3f582f3099a 0x138c485825f002a)) (q (w 0x1444a284e51102 0x23241538032801b 0x24f44968881001a 0x131c26f84cd09ca) (w 0x772006c051128a 0x5ec153825d012a 0x29c0ee403385be 0x3943a7815f0002))) (q (q (w 0x1972000c0450416 0x1b0c2208c63034e 0x2abc5808ac50d8a 0x1ed439580310002) (w 0x23dc17980ad01a6 0xcc464801503b6 0x1894555890b008a 0x82c02889450fd6)) (q (w 0x299a000c0df049a 0x1b244a3403181a2 0x1b741be81d68067 0x189404a82510b82) (w 0x1a14629815a808b 0x4fc0a385a280fb 0x4f40e481090116 0x1dcc3ba857101f2)))) (q (q (q (w 0x2b9c11d815b0d02 0x13ac06180e88117 0x17441f281af1102 0xdc46c0803d011e) (w 0x1e1c0e4838f06de 0x2b406b86db0e76 0x106c090890b003e 0x2e1c0458689152e)) (q (w 0x2d403e86431282 0x93c0c0825105c2 0xbd417b82df0fd6 0x3ac48e8ae71132) (w 0xcbc0288945127a 0x252447b82e911c2 0x247200fc5c30d86 0x251426f807d8d56))) (q (q (w 0x4940a7408b80a2 0xd41c686c90922 0x22bc04587eb123a 0x82c355808b927a) (w 0x7e00f88af1402 0x40414f80230189 0x34c44080990e56 0xe3400083850922)) (q (w 0x1aac48e80351556 0x25143f582e1016a 0xbc4179893d00a2 0x8e00f82ef115e) (w 0x22bc011800d00f9 0x7e2e1801f05de 0x603e800d0001 0xd24131823914b1))))) (q (q (q (q (w 0x1ef4004831f0ede 0x1894665865d02fa 0x1c7413140098512 0x1b143618008801b) (w 0x1104004c051128a 0x8e3128aaf1602 0x3284047c0cf0e31 0x98c18b80998df6)) (q (w 0x62c3af873b0362 0x1c6465040a1849a 0x4bc0db8593062e 0x1fa404e81270ae2) (w 0x28445782ef1a1e 0xcf433d85c30b82 0x1904011893f0512 0x2524322894100d6))) (q (q (w 0x1a2411b87eb0c9a 0x251431280090882 0x1aac03c406b80a2 0xcfc0c085ab115e) (w 0x1ac00685c3062e 0x189400484410d12 0x2602889450512 0x1b144a0866b0131)) (q (w 0x3465c83171292 0x2514144833d0e3a 0x19ac050400d80a2 0xcf42e18b9f14ce) (w 0x8d413680230512 0x24fc0048685001a 0x19ec02889450c4a 0x49c090812e801b)))) (q (q (q (w 0x343c3f48123013a 0x3420d88af05de 0x2cc411a85c30b82 0x1894004826d0d0a) (w 0x1444a287eb0512 0x343c09381488013 0x189405a8289104a 0x3f42ce8544801b)) (q (w 0x65c340848b0696 0x1d143b3800d01da 0xa2436d8123008e 0x170420d85c305c2) (w 0x189402889450012 0x26dc18f81008047 0x1fa4179815f01a6 0x106c01185ab1926))) (q (q (w 0x170417082890fd6 0x189400485c3016a 0x57a011c051128a 0x18942d587e905e6) (w 0x11c006814280d7 0xa2403586db0246 0x3631285c305c2 0x1d7c44080c301f1)) (q (w 0x22bc0c5800104ca 0x15c42d587e9067e 0x2c043448237001a 0xb8414487eb0046) (w 0x189400485c3016a 0x170a000c051128a 0x1bd2006c6250302 0x8e0668333011e)))))) (q (q (q (q (q (w 0x98c19f86ab032d 0x238401188c90512 0x252419e867b0d92 0x1c7400688af0d86) (w 0x251434186410d12 0x1a22006c62500a2 0xbcc19f80d30836 0x122c1e9838e8047)) (q (w 0x16ac0cb8571001a 0xc7c0c2835d0046 0x2b4c2e8817f04c6 0x140d585c10b86) (w 0x1fac31280090002 0x602889450512 0x2daa002c0c90261 0x284c05e801b196a))) (q (q (w 0x9ec5b98a67065a 0xa0c464829311ee 0x39c0288945125a 0xc44644009923a) (w 0xa4c47b8283001b 0x275a011c051128a 0x23dc13d8009029a 0x220414188c90526)) (q (w 0x2602889450532 0x6c7028ba516d5 0xdf44a088dd1426 0x242c5918b77009e) (w 0xc60a6892d065a 0x381401881190035 0x15c11e8273127e 0x1b14533832d168e)))) (q (q (q (w 0x8c49e8b73173e 0x226446488810012 0xa5c141829911ee 0x1444a288af0526) (w 0x8e355800984f6 0x2cc454b82290475 0x3643bb846d0c4a 0x1c141b240318832)) (q (w 0x2dcc53382ff065e 0x9ec3128943048a 0x82c04540478012 0x11c3eb85c3091e) (w 0xd4004824d11ee 0x8c48e894509be 0x14a023c93d00a2 0x1f5c2e182df02f6))) (q (q (w 0x369c496405389be 0x1e3c03882730aba 0x18944a18a670666 0x232444088e100a6) (w 0x11c144829f0d92 0x247401a800904f6 0x1444a2893d0046 0x23dc01288808047)) (q (w 0x1444a28289051a 0x23dc35580dc804b 0x25140118899053a 0x8e004827b00a2) (w 0x220447b80db1191 0x2264150829d0516 0x762023c051128a 0x58c17f890b161a))))) (q (q (q (q (w 0x11c0ea804e80a7 0x23da027c0090046 0x2324144802500a6 0x11c0288945009e) (w 0x23da012c0090046 0x220414f828d001a 0x8c0288945004a 0x18944a1400d80aa)) (q (w 0x24006807c8047 0x101c4da802c8013 0x2e7a006c1f70036 0x964a38a67005e) (w 0x702016c45d0035 0x1aac457402f983e 0x74c0678948808f 0x405c8942809f))) (q (q (w 0x9447b88c9128e 0x33433580e6804b 0x14e4a386c911c2 0x1b2447080e30199) (w 0x13c4a386c31292 0x2472012c02501ce 0x27cc05e86ab1566 0x24b42ae89450662)) (q (w 0x13e02880530322 0x2af405e80831101 0x1aac48e80351566 0x644496855d127a) (w 0x1444a2802500a6 0x23dc01988e10666 0x6e456d889880af 0x2384199800904f2)))) (q (q (q (w 0x22bc4a382ef0066 0x19455d88f700ae 0x24b40288945004a 0x14e029855d0322) (w 0x13c45780bf128d 0x2ad444c81291286 0xcc470833300a6 0x13e57e80e68067)) (q (w 0x39a029c1910199 0x5cc02a40578c02 0x25040b8805480d7 0x1f5a02bca6700ae) (w 0x24f43128a010096 0x232419e807d004a 0x1702025c94700d6 0x12c4a1401f803e))) (q (q (w 0x2fc457404b80ae 0x1da02bc8990096 0x1ae012893d0c4a 0x13c43c384391259) (w 0x20942e0804501ae 0x11b42cd85951216 0x189436e853d003a 0x24f43f5825504a6)) (q (w 0x714035848b067a 0x22bc004802500ae 0x9400f40458096 0x247200fc0450db2) (w 0x9449e801f01d6 0x1444a2804b115e 0x250c0b880e6803f 0x251c4eb8a67003e))))))) (q (q (q (q (q (q (w 0x6f43fa8940803f 0x12c457804f1a82 0x22641978033128e 0x242a022c01f127e) (w 0x39c00b882d0062 0x2c31281c500ee 0x23840948943008a 0xec22c84550d92)) (q (w 0x24f43f5858f018e 0x24fc02588af067a 0x944a38009003e 0x31ba00bca670322) (w 0x23845338031865e 0x7c49f80170d92 0x5e4a38b9f128e 0x19ec1d186590891))) (q (q (w 0x64438c8463125a 0x1bd408087bb0aba 0xc7406c80d302d2 0x6dc091820d062e) (w 0x44446483ff010a 0x1fac49f80330cd6 0x185c4a082ef1292 0x24f400b88f70526)) (q (w 0x7e0288945004a 0x15740c881891259 0x9449e84e707a2 0x11602889450b92) (w 0x19448e81951215 0x1444a284df09ce 0x12e5338025127a 0x12ac33d841f10c9)))) (q (q (q (w 0x1bd42ae87190b3e 0x83412a8a6702d2 0x1fa41e882ef04a6 0x9449e80090096) (w 0x2e7c00b88f700a2 0x24b40c88168809f 0x945338b9f009e 0x2f4a027c01700a2)) (q (w 0x10ec015812b01f2 0x5443bf8bad0216 0xd1457f88c910be 0xc5c1998c0b19de) (w 0x299c5b987eb009e 0x94c3f4820d04aa 0x24012893d0096 0xae00b88f705de))) (q (q (w 0x299c5cf86610045 0x8e00b88f70fd2 0x134027c0cd1191 0x1fc099801f008a) (w 0x1b0c3f58bdf189e 0x95453386c516e6 0x3fc1778253041a 0x243f4802b1216)) (q (w 0x5c47b8025127a 0x19a00fc04b0046 0x15dc4d9865b0c56 0x3cc03687a90f76) (w 0x6743fa4045809a 0x44418b8453175a 0x48c022893f18de 0x7c2ae80cd1192))))) (q (q (q (q (w 0xac48580ff10be 0x1fa430b820d0046 0x2e7c5b986c30fd6 0xbbc1298a670d8a) (w 0x24f400b88f70096 0x59a00fc009004a 0x29ec464877f063e 0x165c066834b1816)) (q (w 0x299c5b987eb0aba 0x5c47b82ef04a6 0x7c29e853f0012 0x2b2011c025127a) (w 0x14fc00487eb0016 0x9449e801f0a7a 0x2e004800a8057 0x24b41338191009d))) (q (q (w 0x2a40148c210112 0x2dcc0a8815901f2 0x24025825514ce 0x14e400b88f705de) (w 0x2c06b874d0056 0x7c29e853f0046 0x2e3f58025127a 0x12b406685551259)) (q (w 0x3e409181451192 0xd2c6058317044e 0x2dcc011802b0016 0x23dc02582ef14ce) (w 0x2e7c0718009002e 0x11c005c0ff14ce 0x250c03a885e803f 0x19ac65380011216)))) (q (q (q (w 0x7c48e8035173e 0x232400b88f7004a 0x1444a28a670066 0xee4653890a8003) (w 0xc5c13280bd098a 0x162c0668b6b1192 0x25145338b9f16e6 0x73a00fc00900a2)) (q (w 0x324c5e2801102ae 0x1444a284df194e 0x5c47b8025127a 0x13407c87990202) (w 0x1e4c33d8001127e 0x24028894509be 0x5c47b8025127a 0x7b464980208023))) (q (q (w 0x2324066855d14fa 0x10ec00f892d0022 0x449f8a6716e6 0x23dc24784910cf6) (w 0x9449e84df002e 0x4600d8051128a 0x1f200fc0d31a11 0x4600588af0022)) (q (w 0x23240ab804d0241 0x1e4c01f859f14b6 0x19418b83330aba 0x66437a86f3125a) (w 0x1fac00889430e32 0x9449e801711ee 0x2dcc0048051128a 0x6000893f14ce)))))) (q (q (q (q (q (w 0x22bc01286ab0069 0x2e7c07180010016 0x25b2000c94714ce 0x1b1c05840098336) (w 0x4609d83148017 0x153c566830319bd 0x8e0718338802f 0x2012c0b30201)) (q (w 0x1a9c05d800b8016 0x3074003800a8053 0x60a005c02902a6 0x6a40f740298cca) (w 0x29ec3cc80f90206 0x294c1d5801f08e2 0x3041cf802912b2 0x12b45a08c770b4a))) (q (q (w 0x2af4299852f0ade 0xe44a9810d023a 0x136c3fd80070002 0x2224481829f1272) (w 0x7e005896b0cf6 0x20c2014c1791031 0x25ac0498ba506fa 0x14ac6b880291272)) (q (w 0x16c09c84110a52 0x299c4b78d27120e 0x2b92015c00b1252 0x209c494802b017a) (w 0x15ec4a98939120e 0x35c401484110a52 0x198c4b78d2714ce 0x3352014c96f1a4e)))) (q (q (q (w 0x24a44b58939012a 0x17bc1a0402b8016 0x27b400380290af6 0x68c049801b0053) (w 0x14ac24889288067 0x68c00b8033012a 0x24e2019c0071ae2 0x10444fe8529196a)) (q (w 0x24a405e896b0036 0x241c00d40358016 0xfc00b8034807f 0x5e0038d710066) (w 0xce1cf83c31895 0x170403486171b59 0x116410837d0866 0x104c6b8896f0066))) (q (q (w 0x4540398967000e 0xce20980071ae2 0xce019817913d9 0xea023cd4f018d) (w 0x2a2441388b70052 0xcc4f68019008e 0x20841c986ba8053 0x2bbc2558917073e)) (q (w 0x259c49c89531a6a 0x11e005800712d6 0x12401b81e112b1 0x1524494848f06fa) (w 0x104c2958047116e 0x1cc014851d0066 0x35c42098029022a 0x2bc0154029800e))))) (q (q (q (q (w 0xac55d80928057 0x15ec4a98abd1112 0x27f429489390aba 0x5c481801b0822) (w 0x2c014852b12d6 0xac0fc81c28057 0x182015c0071ae2 0x4e42a88091006a)) (q (w 0x35c4014802b0276 0x147c4e6402b800e 0x1c6b8802b022e 0x28544ac402b8052) (w 0x35240ce81cd04fa 0x10dc4b38069043e 0x7e44e68613016e 0x1c6b8811512de))) (q (q (w 0x116c02240338a3e 0xcc08b851f022a 0xda01ac0071ae2 0x4a01bc5c106fa) (w 0x35c40198117006a 0x2a142fe4033800e 0x35c408a851f0066 0x137c4944033800e)) (q (w 0x25ac45b8acd12a6 0x363454440358016 0x27b42938029006a 0x88430940298826) (w 0xea022c1f705b6 0x3ec0c988b702f2 0x1c6b8804508ba 0x22ea022c0810a52)))) (q (q (q (w 0x2f4683404786be 0xce416e404b8126 0x11c02580071ae2 0x22ec003811311aa) (w 0x136c01540479206 0x222400d8939120e 0x35844b58e0501aa 0x2c0038d71008a)) (q (w 0xa44167818c8097 0x12c04981370086 0x1c6b880471ac2 0xd400b4043808a) (w 0xc0c20589cd0326 0x1140038d710602 0x64c01a802a802f 0x1d0c183840b01c2))) (q (q (w 0x1146b88043060a 0x6ca01ac007002e 0x22ec46a8d610096 0xa7c14982891112) (w 0x25ac00b8903006a 0x2c02280071ae2 0x3840e58192802f 0xd63a183070816)) (q (w 0x632021c007001d 0x10c008805903ee 0x5c3618d71008a 0x10c01a803f000e) (w 0x1c6b880170d86 0x366c0104011808a 0x324c00d843b0822 0x123c1c5838d0922)))))))) (q (q (q (q (q (q (w 0x24ac482867b09be 0x14ac36180090006 0x68c45b89ad159a 0x35c400882db03ee) (w 0x1b0c007800b000e 0x6c4fe89710056 0x7dc0d188b7159a 0x35c4022801105b6)) (q (w 0x123a008c00b000e 0x46c495801302ee 0x14ac4f6802d104e 0x1b0c00484130a4e) (w 0x2600380110052 0x17041be8ba50025 0xcc04b87ed0c2e 0x35c400480190d86))) (q (q (w 0x10d44c84011800e 0x104c01b80690b9a 0x353c00140138c2e 0x45428e87ed07ae) (w 0x1c0088d710012 0x2a2446340178016 0x7441be819e8033 0x18c31280130b82)) (q (w 0x190405b80f10006 0x25bc00b85230032 0x45428c84130022 0x2c0038d710012) (w 0x6740dd81a08023 0x87c0078023004e 0x1643a086c3170e 0x190400881170066)))) (q (q (q (w 0x1c6b88009016e 0x4e1d4801a801f 0x148c22e821b0cf1 0x4408b80130c0e) (w 0xcc0038d71016e 0x17400140138012 0x1c05b80130d86 0x3c30940038016)) (q (w 0x45c0fc80030a3e 0x1c6b880090022 0x4408b81f902d6 0xe0038d710012) (w 0x98c0bd819d004d 0xa2418b86170b86 0x4363896b1206 0xc5338055065e))) (q (q (w 0x235457e83d90016 0x1b1c02a8a670282 0x1bea003c0030002 0x26c49440098322) (w 0x21c01e809302c2 0x3e08f87fb15f2 0x24e406580c90049 0x2f400d843b001e)) (q (w 0x170c2e0826503e2 0xa2405181ad0356 0x15453381551206 0x47c30b80070ff6) (w 0x25ac4ac88d507ae 0x2c00180010d8e 0x24e40328472801f 0x24008c00b12d6))))) (q (q (q (q (w 0x26b400086c704c2 0x15453383170072 0x3d43de40138006 0x17442e784450cb6) (w 0x240c18e831f0026 0x299c531860102aa 0x4363867b00aa 0x23544ac800f0006)) (q (w 0x3e00180010d8e 0x170402485e50149 0x71460186ab00de 0x43638a670c2e) (w 0x309463740138006 0x98c63b83171272 0x4363896b14ce 0xe7c005819d0006))) (q (q (w 0x227c1c38bf717da 0x26b448182890026 0x235400780390252 0x1b1c4b5805514ce) (w 0x18dc31a80030002 0xf9c44b400f8016 0x299c02a80cd04be 0xa9c0d240138006)) (q (w 0x14c0968b53037e 0x5e6018743141e 0x9cc008c0bd0021 0x5c2aa801f055e) (w 0x1bd44d686930026 0xccc066805f031e 0x154533800f04be 0x43638617000e)))) (q (q (q (w 0x18dc31a83d70006 0x17041bf815c801f 0x1ec1768b248027 0x5243af80af149a) (w 0xe0c07c89171252 0x4c444836f070a 0x1fec4dd814b0196 0x7c466585c10146)) (q (w 0xa2413280bd0b86 0x2c4b58d91113e 0x3dc024806e8027 0x299c0cc871913e2) (w 0x5e00580010d8e 0x5f43b68aaf0361 0x24e4065801300da 0x332c13280bd002e))) (q (q (w 0x170c051816f0b82 0x6c481843b0512 0x298c3008317065e 0x3c4003805514ce) (w 0xc00086c712d6 0x23c37d40138016 0x299c00bc00b0dea 0x185c00788d50026)) (q (w 0x6600180010d8e 0x1400a81811175 0x25ac3fd810f1be6 0x16005893911aa) (w 0x245c09a8add0039 0x175c04681c50bda 0xe7c00289590062 0x59423981ed1112)))))) (q (q (q (w 0x474032804118ee 0x1fec02a8a67135a 0x23544b580f1000e 0xc00086c71272) (w 0x5d2002c00b067a 0x299c00c80050e0e 0x436388d50026 0x170c30b800f0006)) (q (w 0x2430b85c10c2e 0x1b1c46a801314ce 0x185c00780030002 0x27c0c88010800b) (w 0x3440b989ad1806 0x299c02a80010d8e 0xccc06680170006 0x154533800f000a))) (q (q (w 0x24a002c6170006 0x2bd426240098156 0x2f40048888801f 0x3c49c82651376) (w 0x114c18b8007001a 0x25ac19789030512 0x436380cd11aa 0x6c203840f005e)) (q (w 0x183402a860f14ce 0x60058003000a 0xc00086fb14cd 0x33c22a803a8003) (w 0xc53380010322 0x299c07180050c1a 0xef0006 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h50 h52 h58 h59 h61 h64 h79 h87 h114 h122 h123 h126 h188
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3938,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1057,Z1858,Z2700⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4023,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1378,Z2051,Z2869⟩,⟨⟨Z576,Z4099,Z576,Z576⟩,Z1509,Z2260,Z3297⟩,⟨(R u50 Z854 50),Z1698,Z2414,Z3613⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3960,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1103 70),(R u6 Z1923 6),(R u50 Z2759 50)⟩,⟨⟨Z434,Z4047,Z434,Z434⟩,Z1395,(R u122 Z2162 122),Z2909⟩,⟨⟨(R u6 Z644 6),Z4117,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1541,Z2317,Z3320⟩,⟨Z902,Z1748,(R (R Z2458 u64 64) u176 176),Z3746⟩⟩,⟨⟨⟨Z141,Z3983,Z141,Z141⟩,Z1202,(R u7 Z1968 7),Z2806⟩,⟨⟨Z478,Z4064,Z478,Z478⟩,Z1420,(R (R Z2220 u105 105) u123 123),(R Z3103 u123 123)⟩,⟨⟨(R u7 Z694 7),Z4135,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1590,Z2346,Z3385⟩,⟨(R Z949 u87 87),Z1784,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3999,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1339,Z2011,Z2834⟩,⟨⟨Z528,Z4081,Z528,Z528⟩,Z1482,Z2236,(R u61 Z3225 61)⟩,⟨⟨Z781,(R Z4160 u126 126),Z781,Z781⟩,Z1633,Z2385,Z3489⟩,⟨Z996,(R (R Z1825 u52 52) u164 164),(R (R Z2646 u113 113) u123 123),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3944,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1073 6),Z1883,Z2736⟩,⟨⟨(R u1 Z370 1),(R Z4030 u126 126),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1382,Z2063,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z580,Z4103,Z580,Z580⟩,Z1518,Z2266,Z3307⟩,⟨(R u50 Z863 50),(R u50 Z1705 50),Z2422,Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3968,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1120 7),(R u70 Z1938 70),(R u50 Z2766 50)⟩,⟨⟨Z443,Z4051,Z443,Z443⟩,Z1406,Z2188,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u6 Z653 6),(R Z4121 u126 126),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1558,(R (R Z2328 u105 105) u125 125),Z3351⟩,⟨Z911,Z1757,Z2462,Z3754⟩⟩,⟨⟨⟨Z164,Z3987,Z164,Z164⟩,(R Z1212 u87 87),(R Z1979 u167 167),Z2812⟩,⟨⟨Z490,Z4068,Z490,Z490⟩,Z1426,Z2224,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u7 Z706 7),Z4139,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1612 u64 64) u160 160),Z2356,Z3412⟩,⟨Z957,Z1795,Z2594,Z3898⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4005,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1347 u59 59) u155 155),Z2023,Z2840⟩,⟨⟨(R Z551 u140 140),Z4086,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1488,Z2241,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R Z789 u79 79),Z4164,(R Z789 u79 79),(R Z789 u79 79)⟩,Z1637,Z2390,Z3500⟩,⟨Z1001,Z1833,Z2681,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1086 70),Z1892,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z405 65),Z4034,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1387,(R (R (R Z2140 u41 41) u58 58) u170 170),Z2894⟩,⟨⟨Z612,Z4108,Z612,Z612⟩,(R Z1531 u126 126),Z2270,(R Z3311 u126 126)⟩,⟨Z876,Z1720,(R Z2433 u79 79),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3974,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1163,(R u70 Z1946 70),(R u50 Z2771 50)⟩,⟨⟨Z453,Z4055,Z453,Z453⟩,Z1410,(R (R Z2195 u59 59) u171 171),(R u122 Z3089 122)⟩,⟨⟨(R u70 Z668 70),Z4126,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1567,Z2332,Z3372⟩,⟨Z921,Z1769,Z2479,Z3816⟩⟩,⟨⟨⟨Z190,Z3991,Z190,Z190⟩,Z1286,(R u71 Z1994 71),Z2818⟩,⟨⟨Z504,Z4073,Z504,Z504⟩,Z1457,Z2228,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z749,Z4144,Z749,Z749⟩,Z1620,Z2362,Z3424⟩,⟨(R (R Z977 u52 52) u148 148),Z1799,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3904⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4011 u126 126),(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1370 u89 89) u123 123),Z2034,Z2849⟩,⟨⟨Z557,Z4090,Z557,Z557⟩,Z1496,Z2251,Z3257⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),(R u1 Z1644 1),Z2399,Z3519⟩,⟨(R Z1028 u5 5),Z1842,Z2691,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3956,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1097 70),Z1905,(R u50 Z2754 50)⟩,⟨⟨Z425,Z4039,Z425,Z425⟩,Z1391,Z2156,Z2903⟩,⟨⟨(R (R Z627 u69 69) u79 79),Z4112,(R (R Z627 u69 69) u79 79),(R (R Z627 u69 69) u79 79)⟩,Z1535,Z2276,(R Z3316 u126 126)⟩,⟨(R Z896 u114 114),(R Z1743 u114 114),Z2444,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3978,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1181,Z1952,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z468,Z4060,Z468,Z468⟩,Z1414,Z2214,(R u122 Z3093 122)⟩,⟨⟨(R u70 Z677 70),(R Z4130 u126 126),(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1585 u79 79) u87 87),Z2341,Z3378⟩,⟨Z933,Z1777,Z2485,Z3823⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3995,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2002 71),Z2828⟩,⟨⟨(R Z522 u79 79),Z4077,(R Z522 u79 79),(R Z522 u79 79)⟩,(R (R Z1477 u89 89) u125 125),Z2232,(R u61 Z3167 61)⟩,⟨⟨Z758,(R Z4156 u126 126),Z758,Z758⟩,Z1626,(R Z2380 u126 126),Z3469⟩,⟨Z990,Z1812,(R (R Z2642 u113 113) u123 123),Z3910⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4015,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1374 u89 89) u123 123),Z2043,(R Z2857 u87 87)⟩,⟨⟨Z564,Z4094,Z564,Z564⟩,Z1502,Z2256,(R Z3261 u125 125)⟩,⟨(R (R Z840 u89 89) u113 113),(R u65 Z1679 65),Z2409,Z3551⟩,⟨Z1048,Z1849,(R Z2695 u114 114),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3940,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1060 6),(R Z1876 u5 5),(R u61 Z2702 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4027,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1379,Z2054,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z577,(R Z4100 u126 126),Z577,Z577⟩,Z1510,Z2262,Z3298⟩,⟨Z856,(R u50 Z1699 50),Z2416,Z3632⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3961,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1105,(R u6 Z1924 6),(R u50 Z2760 50)⟩,⟨⟨Z437,Z4048,Z437,Z437⟩,Z1402,(R u122 Z2163 122),Z2910⟩,⟨⟨(R u6 Z648 6),Z4118,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1543,(R (R Z2323 u105 105) u125 125),Z3321⟩,⟨Z903,Z1751,(R (R Z2459 u64 64) u176 176),Z3749⟩⟩,⟨⟨⟨Z161,Z3984,Z161,Z161⟩,Z1204,(R u7 Z1976 7),Z2807⟩,⟨⟨Z480,Z4065,Z480,Z480⟩,Z1421,(R Z2221 u123 123),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u7 Z695 7),Z4136,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1595,Z2348,Z3386⟩,⟨(R Z950 u87 87),Z1786,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4000,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),Z2016,Z2835⟩,⟨⟨Z532,Z4082,Z532,Z532⟩,Z1483,Z2237,(R u61 Z3226 61)⟩,⟨⟨Z784,Z4161,Z784,Z784⟩,Z1634,Z2387,Z3491⟩,⟨Z998,Z1827,Z2678,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3946,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1074 6),Z1886,Z2742⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z4031,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,Z1384,Z2117,Z2886⟩,⟨⟨Z586,Z4104,Z586,Z586⟩,Z1519,Z2267,Z3308⟩,⟨Z866,(R u50 Z1707 50),Z2425,Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3969,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1127 7),(R u70 Z1940 70),Z2767⟩,⟨⟨Z448,Z4052,Z448,Z448⟩,Z1407,(R (R (R Z2191 u41 41) u59 59) u171 171),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u70 Z661 70),Z4122,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1560,Z2329,Z3352⟩,⟨Z913,Z1760,Z2464,Z3756⟩⟩,⟨⟨⟨Z187,Z3988,Z187,Z187⟩,(R Z1214 u87 87),(R u71 Z1988 71),Z2813⟩,⟨⟨Z493,Z4069,Z493,Z493⟩,Z1428,Z2225,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z739,Z4141,Z739,Z739⟩,(R (R Z1613 u64 64) u160 160),Z2357,Z3413⟩,⟨(R (R Z973 u52 52) u148 148),Z1796,Z2613,Z3900⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4006,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),Z2025,Z2843⟩,⟨⟨(R Z552 u140 140),Z4087,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1492,Z2242,Z3245⟩,⟨⟨(R Z790 u79 79),(R Z4165 u126 126),(R Z790 u79 79),(R Z790 u79 79)⟩,Z1638,Z2392,Z3501⟩,⟨Z1002,Z1837,Z2682,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1089 70),Z1895,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4035,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1388,(R (R (R Z2141 u41 41) u58 58) u170 170),Z2896⟩,⟨⟨Z613,Z4109,Z613,Z613⟩,(R Z1532 u126 126),Z2272,(R Z3312 u126 126)⟩,⟨Z882,Z1721,Z2435,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3975 u126 126),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1168,(R u70 Z1949 70),Z2777⟩,⟨⟨Z454,Z4057,Z454,Z454⟩,Z1411,Z2201,(R u122 Z3090 122)⟩,⟨⟨(R u70 Z670 70),Z4127,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1573,Z2333,Z3373⟩,⟨Z923,Z1773,Z2482,Z3817⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3992,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u71 Z1997 71),Z2819⟩,⟨⟨Z510,Z4074,Z510,Z510⟩,Z1462,Z2229,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z751,(R Z4145 u126 126),Z751,Z751⟩,Z1621,(R Z2376 u126 126),Z3441⟩,⟨Z978,Z1800,Z2626,Z3906⟩⟩,⟨⟨⟨(R (R (R u71 (R Z314 u69 69) 71) u79 79) u87 87),(R Z4012 u126 126),(R (R (R u71 (R Z314 u69 69) 71) u79 79) u87 87),(R (R (R u71 (R Z314 u69 69) 71) u79 79) u87 87)⟩,(R (R Z1371 u89 89) u123 123),Z2035,(R Z2854 u87 87)⟩,⟨⟨Z559,Z4091,Z559,Z559⟩,Z1497,Z2253,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u65 Z821 65),(R (R (R Z1661 u41 41) u49 49) u161 161),Z2401,Z3545⟩,⟨Z1035,Z1846,Z2692,Z3929⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3957,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1099 70),(R u6 Z1918 6),Z2755⟩,⟨⟨Z428,Z4043,Z428,Z428⟩,Z1392,(R u122 Z2159 122),Z2904⟩,⟨⟨(R (R Z628 u69 69) u79 79),Z4113,(R (R Z628 u69 69) u79 79),(R (R Z628 u69 69) u79 79)⟩,Z1538,Z2304,Z3317⟩,⟨(R Z897 u114 114),(R Z1744 u114 114),Z2446,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3979,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1184,Z1958,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z472,(R Z4061 u126 126),Z472,Z472⟩,Z1415,(R (R Z2217 u105 105) u123 123),(R u122 Z3094 122)⟩,⟨⟨(R u70 Z679 70),Z4131,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1586 u79 79) u87 87),Z2342,Z3380⟩,⟨Z939,Z1778,Z2486,Z3824⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3996,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1312,(R u71 Z2003 71),Z2830⟩,⟨⟨(R Z525 u79 79),Z4078,(R Z525 u79 79),(R Z525 u79 79)⟩,(R (R Z1479 u89 89) u125 125),Z2233,(R u61 Z3168 61)⟩,⟨⟨Z760,Z4157,Z760,Z760⟩,Z1627,(R Z2381 u126 126),Z3470⟩,⟨Z992,(R (R Z1820 u52 52) u164 164),(R Z2643 u113 113),Z3911⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4017,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1375,Z2045,Z2859⟩,⟨⟨Z566,Z4096,Z566,Z566⟩,Z1505,Z2257,(R (R Z3263 u123 123) u125 125)⟩,⟨Z845,(R (R Z1687 u105 105) u113 113),Z2410,Z3602⟩,⟨(R (R Z1051 u69 69) u87 87),Z1850,(R Z2696 u114 114),(R Z3935 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3941,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1069 6),Z1880,(R u61 Z2715 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4028,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1380,Z2059,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z578,Z4101,Z578,Z578⟩,Z1512,Z2264,Z3299⟩,⟨(R u50 Z858 50),(R u50 Z1701 50),Z2419,Z3633⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3962,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1116 7),(R u6 Z1925 6),(R u50 Z2764 50)⟩,⟨⟨Z440,Z4049,Z440,Z440⟩,Z1403,(R Z2165 u105 105),Z2911⟩,⟨⟨(R u6 Z650 6),Z4119,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1544,(R (R Z2325 u105 105) u125 125),Z3323⟩,⟨Z905,Z1752,(R (R Z2460 u64 64) u176 176),Z3750⟩⟩,⟨⟨⟨Z162,Z3985,Z162,Z162⟩,Z1207,(R u7 Z1977 7),Z2809⟩,⟨⟨Z481,Z4066,Z481,Z481⟩,Z1423,(R (R Z2222 u105 105) u123 123),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u7 Z703 7),Z4137,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1609 u64 64) u160 160),Z2351,Z3388⟩,⟨Z951,Z1789,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3896⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4003,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),Z2019,Z2837⟩,⟨⟨Z534,Z4084,Z534,Z534⟩,Z1485,Z2239,(R u61 Z3227 61)⟩,⟨⟨(R Z786 u79 79),Z4162,(R Z786 u79 79),(R Z786 u79 79)⟩,Z1635,Z2388,Z3496⟩,⟨Z999,Z1828,Z2679,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1076 6),Z1889,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z396 65),Z4032,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1385,Z2135,Z2890⟩,⟨⟨(R Z602 u5 5),Z4105,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1529 u126 126),Z2268,Z3309⟩,⟨Z872,(R u50 Z1710 50),(R Z2430 u79 79),Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3970,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1129 7),(R u70 Z1941 70),Z2768⟩,⟨⟨Z450,Z4053,Z450,Z450⟩,Z1408,(R (R (R Z2193 u41 41) u59 59) u171 171),(R (R u122 (R Z2998 u114 114) 122) u126 126)⟩,⟨⟨(R u70 Z664 70),Z4123,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1561,Z2330,Z3353⟩,⟨Z916,Z1763,Z2470,Z3757⟩⟩,⟨⟨⟨Z188,Z3989,Z188,Z188⟩,Z1269,(R u71 Z1991 71),Z2814⟩,⟨⟨Z496,Z4071,Z496,Z496⟩,(R (R Z1449 u25 25) u157 157),Z2226,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z745,Z4142,Z745,Z745⟩,Z1617,Z2359,Z3415⟩,⟨(R (R Z975 u52 52) u148 148),Z1797,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3901⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4008,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1356,Z2028,Z2844⟩,⟨⟨(R Z553 u140 140),(R Z4088 u126 126),(R Z553 u140 140),(R Z553 u140 140)⟩,Z1493,Z2243,Z3246⟩,⟨⟨Z792,Z4166,Z792,Z792⟩,Z1639,Z2394,Z3505⟩,⟨Z1003,Z1839,Z2683,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),(R Z1900 u69 69),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z421,Z4037,Z421,Z421⟩,Z1389,(R (R Z2143 u58 58) u170 170),Z2897⟩,⟨⟨Z616,Z4110,Z616,Z616⟩,(R Z1533 u126 126),Z2273,(R Z3313 u126 126)⟩,⟨(R Z894 u114 114),Z1730,Z2437,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3976 u126 126),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1172,(R u70 Z1950 70),Z2782⟩,⟨⟨Z459,Z4058,Z459,Z459⟩,Z1412,Z2203,(R u122 Z3091 122)⟩,⟨⟨(R u70 Z674 70),Z4128,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1581 u79 79) u87 87),Z2335,Z3375⟩,⟨Z926,Z1774,Z2483,Z3818⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3993,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u71 Z1999 71),Z2823⟩,⟨⟨Z516,(R Z4075 u126 126),Z516,Z516⟩,Z1468,Z2230,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z752,Z4146,Z752,Z752⟩,Z1622,(R Z2378 u126 126),Z3443⟩,⟨Z984,Z1801,Z2630,Z3907⟩⟩,⟨⟨⟨Z315,Z4013,Z315,Z315⟩,(R (R Z1372 u89 89) u123 123),Z2038,(R Z2855 u87 87)⟩,⟨⟨Z560,Z4092,Z560,Z560⟩,Z1499,Z2254,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u65 Z824 65),(R u65 Z1670 65),Z2406,Z3546⟩,⟨Z1037,Z1847,Z2693,Z3930⟩⟩⟩,⟨⟨⟨⟨Z35,Z3958,Z35,Z35⟩,(R u70 Z1100 70),(R u6 Z1920 6),Z2756⟩,⟨⟨Z431,Z4045,Z431,Z431⟩,Z1393,(R u122 Z2160 122),Z2907⟩,⟨⟨(R (R Z630 u69 69) u79 79),Z4114,(R (R Z630 u69 69) u79 79),(R (R Z630 u69 69) u79 79)⟩,Z1539,Z2306,Z3318⟩,⟨Z898,(R Z1745 u114 114),Z2450,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3980,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1186,(R u7 Z1965 7),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z474,Z4062,Z474,Z474⟩,Z1418,(R Z2218 u105 105),Z3095⟩,⟨⟨Z682,Z4132,Z682,Z682⟩,Z1587,Z2343,Z3382⟩,⟨(R Z945 u87 87),Z1780,Z2487,Z3825⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3997,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1316 u89 89),(R u71 Z2004 71),Z2832⟩,⟨⟨(R Z526 u79 79),Z4079,(R Z526 u79 79),(R Z526 u79 79)⟩,(R (R Z1480 u89 89) u125 125),Z2234,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨Z761,Z4158,Z761,Z761⟩,Z1628,Z2382,Z3472⟩,⟨Z993,(R (R Z1823 u52 52) u164 164),(R (R Z2644 u113 113) u123 123),Z3912⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4018,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1376,Z2048,Z2862⟩,⟨⟨Z574,Z4097,Z574,Z574⟩,Z1506,Z2258,Z3295⟩,⟨(R u50 Z849 50),Z1693,Z2411,Z3609⟩,⟨(R (R Z1053 u69 69) u87 87),Z1851,(R Z2697 u114 114),(R Z3936 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3942,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1071 6),Z1881,Z2729⟩,⟨⟨Z368,Z4029,Z368,Z368⟩,Z1381,Z2061,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z579,Z4102,Z579,Z579⟩,Z1513,Z2265,Z3300⟩,⟨(R u50 Z860 50),Z1704,Z2420,Z3635⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3964,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1118 7),(R u70 Z1935 70),(R u50 Z2765 50)⟩,⟨⟨Z442,Z4050,Z442,Z442⟩,Z1404,Z2170,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u6 Z651 6),Z4120,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1552,(R (R Z2327 u105 105) u125 125),Z3328⟩,⟨Z907,Z1754,(R (R Z2461 u64 64) u176 176),Z3752⟩⟩,⟨⟨⟨Z163,Z3986,Z163,Z163⟩,(R Z1210 u87 87),(R u7 Z1978 7),Z2811⟩,⟨⟨Z484,Z4067,Z484,Z484⟩,Z1424,Z2223,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u7 Z704 7),(R Z4138 u126 126),(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1610 u64 64) u160 160),Z2353,Z3390⟩,⟨Z952,Z1794,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3897⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4004,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2022,Z2838⟩,⟨⟨(R Z550 u140 140),Z4085,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1487,Z2240,Z3231⟩,⟨⟨(R Z787 u79 79),(R Z4163 u126 126),(R Z787 u79 79),(R Z787 u79 79)⟩,Z1636,Z2389,Z3498⟩,⟨Z1000,Z1831,Z2680,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1077 6),Z1890,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u65 Z399 65),Z4033,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1386,(R (R (R Z2138 u41 41) u58 58) u170 170),Z2891⟩,⟨⟨(R Z604 u5 5),Z4107,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1530 u126 126),Z2269,Z3310⟩,⟨Z873,Z1715,(R Z2431 u79 79),Z3645⟩⟩,⟨⟨⟨Z88,Z3972,Z88,Z88⟩,(R u7 Z1130 7),(R u70 Z1944 70),(R u50 Z2770 50)⟩,⟨⟨Z451,Z4054,Z451,Z451⟩,Z1409,(R (R (R Z2194 u41 41) u59 59) u171 171),Z3052⟩,⟨⟨(R u70 Z667 70),Z4124,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1564,Z2331,Z3355⟩,⟨Z919,Z1768,Z2473,Z3810⟩⟩,⟨⟨⟨Z189,Z3990,Z189,Z189⟩,Z1280,(R u71 Z1993 71),Z2817⟩,⟨⟨Z503,Z4072,Z503,Z503⟩,Z1456,Z2227,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z746,Z4143,Z746,Z746⟩,Z1619,Z2360,Z3417⟩,⟨(R (R Z976 u52 52) u148 148),Z1798,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3902⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4010,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1365,Z2033,Z2846⟩,⟨⟨Z554,Z4089,Z554,Z554⟩,Z1494,Z2250,Z3247⟩,⟨⟨(R u1 Z795 1),(R Z4167 u126 126),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1640,Z2395,Z3506⟩,⟨Z1005,Z1841,Z2690,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3954,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1093 70),(R Z1901 u69 69),Z2753⟩,⟨⟨Z424,Z4038,Z424,Z424⟩,Z1390,(R u122 Z2155 122),Z2902⟩,⟨⟨Z625,(R Z4111 u126 126),Z625,Z625⟩,Z1534,Z2275,(R Z3314 u126 126)⟩,⟨(R Z895 u114 114),(R Z1742 u114 114),Z2439,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3977,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1178,(R u70 Z1951 70),Z2783⟩,⟨⟨Z463,Z4059,Z463,Z463⟩,Z1413,Z2205,(R u122 Z3092 122)⟩,⟨⟨(R u70 Z676 70),Z4129,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1584 u79 79) u87 87),Z2340,Z3376⟩,⟨Z928,Z1775,Z2484,Z3820⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3994,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u71 Z2000 71),Z2824⟩,⟨⟨(R Z521 u79 79),Z4076,(R Z521 u79 79),(R Z521 u79 79)⟩,(R (R Z1476 u89 89) u125 125),Z2231,(R u61 Z3166 61)⟩,⟨⟨Z755,Z4153,Z755,Z755⟩,Z1623,(R Z2379 u126 126),Z3446⟩,⟨Z986,Z1806,(R (R Z2641 u113 113) u123 123),Z3908⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4014,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1373 u123 123),Z2042,(R Z2856 u87 87)⟩,⟨⟨Z563,Z4093,Z563,Z563⟩,Z1500,Z2255,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z830 65),(R u65 Z1673 65),Z2408,Z3550⟩,⟨Z1039,Z1848,(R Z2694 u114 114),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3959,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1102 70),(R u6 Z1921 6),(R u50 Z2758 50)⟩,⟨⟨Z433,(R Z4046 u126 126),Z433,Z433⟩,Z1394,Z2161,Z2908⟩,⟨⟨Z633,Z4115,Z633,Z633⟩,Z1540,Z2311,Z3319⟩,⟨Z900,Z1746,(R (R Z2456 u64 64) u176 176),Z3743⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3982,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1200,(R u7 Z1967 7),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z477,Z4063,Z477,Z477⟩,Z1419,(R (R Z2219 u105 105) u123 123),Z3098⟩,⟨⟨(R u7 Z691 7),Z4134,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1589,Z2345,Z3384⟩,⟨(R Z947 u87 87),Z1783,(R u50 Z2560 50),Z3854⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3998,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1322,Z2005,Z2833⟩,⟨⟨Z527,Z4080,Z527,Z527⟩,Z1481,Z2235,Z3211⟩,⟨⟨Z777,Z4159,Z777,Z777⟩,Z1629,Z2383,Z3488⟩,⟨Z995,(R (R Z1824 u52 52) u164 164),(R Z2645 u123 123),Z3914⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4021,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1377,Z2049,Z2863⟩,⟨⟨Z575,Z4098,Z575,Z575⟩,Z1508,Z2259,Z3296⟩,⟨(R u50 Z852 50),(R u50 Z1696 50),Z2413,Z3610⟩,⟨(R (R Z1056 u69 69) u87 87),Z1852,(R Z2699 u114 114),Z3937⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
