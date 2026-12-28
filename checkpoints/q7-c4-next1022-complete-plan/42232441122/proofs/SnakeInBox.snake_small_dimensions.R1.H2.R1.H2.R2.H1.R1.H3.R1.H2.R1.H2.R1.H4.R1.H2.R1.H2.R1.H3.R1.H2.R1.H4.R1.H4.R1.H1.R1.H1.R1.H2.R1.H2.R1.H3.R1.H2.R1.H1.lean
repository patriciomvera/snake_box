import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 286739) (lf 3288703013) (lf 43985364631560) (lf 1135039063399415980)) (node (lf 30238650343447) (lf 103366241058964) (lf 16040714439) (lf 1024091)) (node (lf 10805813403) (lf 1548349) (lf 1794139) (lf 3309863)) (node (lf 99517145063587) (lf 141300197744825) (lf 1153045214564909264) (lf 131953878499386))) (node (node (lf 368669) (lf 1433647) (lf 8560262142083443769480) (lf 132507192058063)) (node (lf 1253401) (lf 35737953558569) (lf 132505178595529) (lf 16980476092)) (node (lf 12819112095) (lf 95509714816837451367415836) (lf 68725987057749) (lf 3342667)) (node (lf 10846928735012546469922) (lf 13624713411) (lf 16040927463) (lf 119861129461846))) (node (node (lf 1543675923) (lf 16040452263) (lf 1053962173398221003) (lf 141303419363561)) (node (lf 119309428072601) (lf 101717107974313) (lf 14497259716) (lf 3195139)) (node (lf 53330676293661) (lf 139100905971869) (lf 12913153249393756454942) (lf 3342703)) (node (lf 26940786647049) (lf 116561655931074) (lf 1925227) (lf 138554572243056))) (node (node (lf 10182981046451145187346) (lf 132504104607913) (lf 1695823) (lf 2040039)) (node (lf 120407060603027) (lf 7084382990303170461848) (lf 119311441764505) (lf 3244303)) (node (lf 2886000675) (lf 106115691405487) (lf 53332690051105) (lf 1376296)) (node (lf 8560118009301034123400) (lf 118210990497987) (lf 7315742765) (lf 8560118009301034123400)))) (node (node (node (lf 1335443) (lf 7315234853) (lf 119311039013063) (lf 1957999)) (node (lf 47830836371475) (lf 34088619008038) (lf 53331750412365) (lf 745531)) (node (lf 12684894365) (lf 68723839311931) (lf 14899962010) (lf 3309873)) (node (lf 98967590576290) (lf 141300197728433) (lf 9445746397715736690848) (lf 136352327729216))) (node (node (lf 1417373) (lf 3154468903) (lf 113813212455107) (lf 1080995317913796782)) (node (lf 252219172996694024) (lf 66524279136297) (lf 132506252353741) (lf 141304224686305)) (node (lf 14966579355) (lf 139101174472891) (lf 68725718556701) (lf 3342673)) (node (lf 127004935774371) (lf 4899512387) (lf 1071984270166769830) (lf 123159932829786))) (node (node (lf 10403111059) (lf 62126769446959) (lf 6241787981) (lf 141303419347153)) (node (lf 7969822186296669536392) (lf 136902151184567) (lf 14295793812) (lf 3350935)) (node (lf 123705863954589) (lf 9298023808194401632412) (lf 123710025195679) (lf 3195259)) (node (lf 97318121824421) (lf 47833655337027) (lf 131407411765419) (lf 97318121824421))) (node (node (lf 117108525670547) (lf 1482805) (lf 5302214727) (lf 1892535)) (node (lf 120409073901723) (lf 34638710399003) (lf 123709622493385) (lf 3195157)) (node (lf 11476983971) (lf 105015911309487) (lf 53332622934048) (lf 117659824472116)) (node (lf 129204361732267) (lf 127008023060679) (lf 68727060930605) (lf 129204361732267)))) (node (node (node (lf 1122313) (lf 15906218155) (lf 128107132035269) (lf 62129856897103)) (node (lf 87421443301523) (lf 12819308727) (lf 53331750395977) (lf 8389500989)) (node (lf 2214846487) (lf 35738221977629) (lf 53332555817045) (lf 3350935)) (node (lf 30239321546787) (lf 9445602264933595545760) (lf 884772) (lf 1638472))) (node (node (lf 385055) (lf 11879702699) (lf 129206375243971) (lf 62129856946257)) (node (lf 119307817394327) (lf 66524816023605) (lf 1080987069898670284) (lf 141303956250817)) (node (lf 8191210140627843104918) (lf 139100906021037) (lf 1826911) (lf 3211615)) (node (lf 127005338427555) (lf 5704851525) (lf 136905372803273) (lf 1835104))) (node (node (lf 46730922074131) (lf 11216124826914795126824) (lf 7315628109) (lf 141303419314353)) (node (lf 17044376608787) (lf 136902151184565) (lf 6308945942) (lf 3178765)) (node (lf 123705863938201) (lf 35738356244527) (lf 122610245099679) (lf 128653061865496)) (node (lf 128105521160359) (lf 56630687899719) (lf 129758144315562) (lf 128105521160359))) (node (node (lf 117110136316053) (lf 32989107363860) (lf 14027448523) (lf 17249018089)) (node (lf 981886983952621714) (lf 105016045559963) (lf 119311307448473) (lf 3211553)) (node (lf 3020202019) (lf 1581121) (lf 141302345490649) (lf 138550545711156)) (node (lf 102816082649251) (lf 1035945575462789314) (lf 139104396091627) (lf 102816082649251)))) (node (node (node (lf 145140367032329) (lf 12684992677) (lf 8560262142083443769540) (lf 13503516619794991923246)) (node (lf 118209782161559) (lf 35737953558581) (lf 12396644407632502292552) (lf 17181941996)) (node (lf 6375596055) (lf 68723570810925) (lf 51133398294605) (lf 3342661)) (node (lf 30239724199971) (lf 1597507) (lf 61029808136231) (lf 128657088397396))) (node (node (lf 1695903) (lf 11745452199) (lf 129207314800843) (lf 62129789829168)) (node (lf 101715094446217) (lf 66524816023593) (lf 6174711828) (lf 1157563659344150720)) (node (lf 53328528793625) (lf 139101174472885) (lf 53332690001999) (lf 3195245)) (node (lf 1384489) (lf 117111478853827) (lf 1117024664621465800) (lf 136355146301546))) (node (node (lf 46731190542357) (lf 132504104607919) (lf 14027432133) (lf 8892402629997261095088)) (node (lf 10404369013426501156891) (lf 106115288604825) (lf 999917878962077846) (lf 3293453)) (node (lf 1008911880453079196) (lf 34638576148527) (lf 1008928926440472734) (lf 98967321215016)) (node (lf 6789194545579406164104) (lf 56630687948871) (lf 62129722712141) (lf 6789194545579406164104))) (node (node (lf 954862087519248530) (lf 103915996881045) (lf 13893198023) (lf 16711884985)) (node (lf 6241394717) (lf 104466222637210) (lf 136904298930329) (lf 3227941)) (node (lf 3557105701) (lf 292768064666533936) (lf 141302345490593) (lf 136351656640566)) (node (lf 837765199746654370) (lf 44535120453641) (lf 139104127639725) (lf 837765199746654370))))) (node (node (node (node (lf 548883) (lf 4094042157) (lf 43985364615176) (lf 1080994218401956012)) (node (lf 47830836387863) (lf 846777897163456660) (lf 16040845519) (lf 1024059)) (node (lf 10537361557) (lf 35738222026805) (lf 423388948615217178) (lf 3309867)) (node (lf 99517413499043) (lf 106115691323553) (lf 1013431976446263456) (lf 138550948364346))) (node (node (lf 630813) (lf 3288719399) (lf 8560262142083443753096) (lf 131407411994831)) (node (lf 18143619768341) (lf 35737953558553) (lf 132506252353743) (lf 141304224751857)) (node (lf 14966595743) (lf 106115557187765) (lf 53332555767837) (lf 3178833)) (node (lf 10847144907794660253730) (lf 13624729795) (lf 15638257863) (lf 136353804124246))) (node (node (lf 14295127719955) (lf 16040583343) (lf 1053962173398212802) (lf 141303419363537)) (node (lf 6789122479188201341064) (lf 101717107974297) (lf 118761551593620) (lf 3219847)) (node (lf 53330676293657) (lf 7084401006900703232156) (lf 12913148743045081579550) (lf 3252619)) (node (lf 252227970163589156) (lf 116561924366530) (lf 495455339819909162) (lf 1966192))) (node (node (lf 99516071190675) (lf 864788446912544936) (lf 5436465223) (lf 2040023)) (node (lf 120409073885339) (lf 9150449853405433594008) (lf 123709622509769) (lf 3260687)) (node (lf 23092294615075) (lf 106115691405471) (lf 53332689952801) (lf 100067638165556)) (node (lf 8560118009301034107016) (lf 127007083520195) (lf 8389533805) (lf 8560118009301034107016)))) (node (node (node (lf 1597587) (lf 7315365933) (lf 128107132035271) (lf 62129856929895)) (node (lf 47832446984211) (lf 34088619008022) (lf 53331750412361) (lf 1702428835981246522)) (node (lf 12684861589) (lf 33539064504365) (lf 122060489179290) (lf 3326257)) (node (lf 98967590600869) (lf 141300197728417) (lf 1153045214162190496) (lf 1572928))) (node (node (lf 1679517) (lf 4228243495) (lf 120410416455883) (lf 1080995317645164718)) (node (lf 252219172996677640) (lf 66524279136281) (lf 132506252353737) (lf 141304224686273)) (node (lf 12819095703) (lf 103916399665325) (lf 105180088500219139439820828) (lf 3277149)) (node (lf 100617059377319) (lf 5167947843) (lf 132506789404873) (lf 138553095848026))) (node (node (lf 84672462880915) (lf 62126769446957) (lf 7315529805) (lf 141303419347121)) (node (lf 7969822190145161576584) (lf 101717107875993) (lf 1761367) (lf 3178761)) (node (lf 106113677910169) (lf 9298023808193998979228) (lf 123710025162959) (lf 3219847)) (node (lf 101716168335525) (lf 56629748359235) (lf 130857723322570) (lf 101716168335525))) (node (node (lf 117110136283283) (lf 33538930286629) (lf 6375989319) (lf 1761463)) (node (lf 120409073868947) (lf 4094124075) (lf 136904298930389) (lf 3227925)) (node (lf 93469629776035) (lf 105015911309471) (lf 436900847076114464) (lf 126455917625396)) (node (lf 102815948431523) (lf 127007486173379) (lf 8389501005) (lf 102815948431523)))) (node (node (node (lf 40134926082057) (lf 11879686309) (lf 128107668906181) (lf 62129856897071)) (node (lf 118207768879251) (lf 105015642742935) (lf 62127843418185) (lf 8389369917)) (node (lf 4228128799) (lf 68723839311925) (lf 53332555817037) (lf 3178821)) (node (lf 56627600613411) (lf 9445602264933595480224) (lf 557092) (lf 117661971955796))) (node (node (lf 647215) (lf 11879702695) (lf 129207314784459) (lf 62129856946225)) (node (lf 88520954912905) (lf 66524279119913) (lf 1744981) (lf 141303956119745)) (node (lf 1318945) (lf 139100906021021) (lf 53332690034775) (lf 3277151)) (node (lf 1035923583082487970) (lf 5704884293) (lf 136905372803241) (lf 136354877866086))) (node (node (lf 46731190509587) (lf 106114751783085) (lf 14027432139) (lf 141303419117745)) (node (lf 50029725442067) (lf 101716973658265) (lf 5839044630) (lf 3195149)) (node (lf 123708011454621) (lf 35738356244511) (lf 1008928926708973774) (lf 131951596797976)) (node (lf 128104984289445) (lf 47834057990211) (lf 130857655943338) (lf 128104984289445))) (node (node (lf 117110136348821) (lf 30789882642452) (lf 14027448519) (lf 17249018073)) (node (lf 1286173) (lf 103916399583387) (lf 136903762026649) (lf 3277089)) (node (lf 3557072931) (lf 35738356260913) (lf 123710025179297) (lf 1474612)) (node (lf 129204361715875) (lf 1035945575865442498) (lf 132507057873101) (lf 129204361715875)))) (node (node (node (lf 110512261243017) (lf 15906218149) (lf 7969930299079227113608) (lf 132507192090855)) (node (lf 963870386017198226) (lf 31339772813353) (lf 12396716465226540220488) (lf 140754468831420)) (node (lf 6375858207) (lf 68723570810909) (lf 68725718605909) (lf 3162439)) (node (lf 56628003266595) (lf 4765294659) (lf 7382818886) (lf 131955623329876))) (node (node (lf 1695919) (lf 12819226795) (lf 129207314768067) (lf 62129789599792)) (node (lf 119307280490633) (lf 66524816023577) (lf 5704810516) (lf 1157561459784024256)) (node (lf 53330676293663) (lf 139101174472877) (lf 53332690001951) (lf 3309933)) (node (lf 26940786663461) (lf 117111747289283) (lf 1117024664621465768) (lf 138554169589866))) (node (node (lf 46732801155093) (lf 106114751766697) (lf 15906513101) (lf 9445818464107209818288)) (node (lf 102815008792731) (lf 136902151184553) (lf 123709622509781) (lf 3326221)) (node (lf 1008911880453079192) (lf 34638576148511) (lf 1004422578034032798) (lf 105564391079976)) (node (lf 8560118009301034123428) (lf 12027664488512367419458) (lf 62129722712109) (lf 8560118009301034123428))) (node (node (lf 1237015) (lf 103366442524836) (lf 14966972619) (lf 141303956185305)) (node (lf 4093878293) (lf 855787295844155546) (lf 136903761928345) (lf 3309861)) (node (lf 3557138469) (lf 292768064666533920) (lf 141302345441489) (lf 1490998)) (node (lf 1053937981860438178) (lf 44535120437257) (lf 139104396091597) (lf 1053937981860438178))))) (node (node (node (node (lf 548899) (lf 7315267629) (lf 119310502125765) (lf 1135037413930401964)) (node (lf 47832447000599) (lf 1499191) (lf 8781650092566125297862) (lf 876635)) (node (lf 12684861595) (lf 35738222026797) (lf 122610245001371) (lf 3178801)) (node (lf 99517413531813) (lf 141300197744801) (lf 1153045214564909216) (lf 1523770))) (node (node (lf 630829) (lf 4228259887) (lf 1663051) (lf 131407411994799)) (node (lf 252219172996694036) (lf 66524816023607) (lf 123709085556937) (lf 141304224751841)) (node (lf 10671579287) (lf 106115557187757) (lf 68725987057741) (lf 3211601)) (node (lf 96218610196643) (lf 111063963566275) (lf 15638257831) (lf 138552827412566))) (node (node (lf 10134659219) (lf 8781505959783715651750) (lf 1679437) (lf 141303419347177)) (node (lf 7969714099905612644488) (lf 106115288719529) (lf 14497259668) (lf 3227907)) (node (lf 10625612834976808796184) (lf 9298023808194401697964) (lf 123710025195735) (lf 3162491)) (node (lf 252224121671548936) (lf 116561924391109) (lf 131407546245323) (lf 2031736))) (node (node (lf 117108257235091) (lf 1080961229026328744) (lf 6376005711) (lf 2039991)) (node (lf 102815008776339) (lf 9150449853405433495704) (lf 119311441666201) (lf 3293455)) (node (lf 11208532131) (lf 106115691372719) (lf 53332555735073) (lf 105565196386356)) (node (lf 10994520702001000833058) (lf 118211393167559) (lf 7584194637) (lf 10994520702001000833058)))) (node (node (node (lf 1597603) (lf 11611234469) (lf 114912455614601) (lf 62129856929871)) (node (lf 47832447049751) (lf 30790016876566) (lf 62127843434569) (lf 2072701)) (node (lf 846764701413228692) (lf 33539064504349) (lf 14698496154) (lf 3277117)) (node (lf 1368103) (lf 7121298999747529801888) (lf 7315431461) (lf 136352864600136))) (node (node (lf 1679533) (lf 7449468967) (lf 129206509478091) (lf 1076488969238724782)) (node (lf 88520954929301) (lf 35737953542185) (lf 1008921229322191048) (lf 141304224555201)) (node (lf 14966579351) (lf 103916399665309) (lf 105181121531399715726917660) (lf 3342685)) (node (lf 127005338443943) (lf 5704818755) (lf 132506789404841) (lf 1785946))) (node (node (lf 1220629) (lf 62126769446953) (lf 6241755205) (lf 132507057660081)) (node (lf 7969822190145161560200) (lf 106115288703145) (lf 52232641372183) (lf 3211529)) (node (lf 123708011454623) (lf 1564735) (lf 123710025162911) (lf 3309947)) (node (lf 101716705222823) (lf 47834058006599) (lf 130857723322538) (lf 101716705222823))) (node (node (lf 99516339658901) (lf 33538661720085) (lf 7449731143) (lf 136354878636214)) (node (lf 837756402579759250) (lf 279256166205571098) (lf 123709622493337) (lf 3162391)) (node (lf 1351717) (lf 864796144030826654) (lf 53332622835744) (lf 128654940913716)) (node (lf 129204227498147) (lf 127008023044291) (lf 8389500973) (lf 129204227498147)))) (node (node (node (lf 145138219417609) (lf 12685025453) (lf 128106595131529) (lf 61030076833871)) (node (lf 100615985504407) (lf 855785096552431766) (lf 62128917192781) (lf 68726725247036)) (node (lf 6375612447) (lf 68723839311917) (lf 68725987057755) (lf 3227973)) (node (lf 56628003282983) (lf 9445602264933327044768) (lf 7248314404) (lf 119860995244116))) (node (node (lf 148439304618014) (lf 12819243183) (lf 120410416439491) (lf 62129722499121)) (node (lf 101715631349909) (lf 66524279119897) (lf 51132995510293) (lf 141303419248833)) (node (lf 53328528793629) (lf 106115557138605) (lf 53332690034767) (lf 3318163)) (node (lf 1035927981531660455) (lf 11953868503918762827842) (lf 132506789159081) (lf 1884262))) (node (node (lf 46732801122323) (lf 106114751783081) (lf 13758980293) (lf 9445818464107210014928)) (node (lf 32437673615379) (lf 136901614280873) (lf 51682885550102) (lf 3244301)) (node (lf 123708011454617) (lf 35738356211759) (lf 1008928926708973726) (lf 136349643374616)) (node (lf 101716705222793) (lf 56630151012419) (lf 1941613) (lf 101716705222793))) (node (node (lf 810733705035423890) (lf 270246767524872212) (lf 14966989007) (lf 17249018041)) (node (lf 2214830101) (lf 105015911211163) (lf 136904298930377) (lf 3178789)) (node (lf 29140078370853) (lf 35738356162593) (lf 141302345490641) (lf 105565330604086)) (node (lf 129205167055019) (lf 1646665) (lf 132507057873069) (lf 129205167055019)))) (node (node (node (lf 11275534473) (lf 15906349229) (lf 8560226109437932765320) (lf 132507192090831)) (node (lf 963870386419859607) (lf 31339772813337) (lf 114912858317001) (lf 17181941948)) (node (lf 3468267126628559306774) (lf 95507501207548606221221916) (lf 51133398294557) (lf 3211591)) (node (lf 56628540137507) (lf 40686628405315) (lf 7382818854) (lf 138552693194836))) (node (node (lf 13825851550) (lf 16040452267) (lf 981897982156300482) (lf 62129655382064)) (node (lf 119309428007061) (lf 66524279021593) (lf 50583239688212) (lf 3162371)) (node (lf 35736342732825) (lf 139101174472861) (lf 52232909938767) (lf 3342701)) (node (lf 22542605918217) (lf 117111747322053) (lf 1117020816129196200) (lf 1917034))) (node (node (lf 46732801187861) (lf 132503030833321) (lf 15906480325) (lf 9445818464106941382832)) (node (lf 120407194837147) (lf 136902151184537) (lf 119311441764553) (lf 3162383)) (node (lf 1335331) (lf 11732412989545260630046) (lf 1843297) (lf 128654135607336)) (node (lf 8560081976655523119240) (lf 12027736546106405347394) (lf 8389501035) (lf 8560081976655523119240))) (node (node (lf 30238247673875) (lf 103366442524820) (lf 16040714443) (lf 1153058409375531192)) (node (lf 6241361941) (lf 103366643761306) (lf 8265118743802991411352) (lf 3162407)) (node (lf 10773132750418941878306) (lf 292768064398032928) (lf 141302345441441) (lf 116560715481146)) (node (lf 1417261) (lf 43985364631620) (lf 139104396091565) (lf 1417261))))) (node (node (node (node (lf 141841429446674) (lf 4094009381) (lf 128106595147973) (lf 1135039063399170220)) (node (lf 30238650327059) (lf 34638307581975) (lf 1712209) (lf 876603)) (node (lf 10805813397) (lf 35738222026781) (lf 14899962058) (lf 3211569)) (node (lf 94569275629730) (lf 141300197728441) (lf 1153045214564843680) (lf 131954281152576))) (node (node (lf 147339658756124) (lf 7449485359) (lf 12175256455500821782594) (lf 1080995317913796814)) (node (lf 252215324504653832) (lf 31339772715033) (lf 132505178579145) (lf 141304224751809)) (node (lf 12819095707) (lf 106115557187741) (lf 68725987057693) (lf 3244369)) (node (lf 100616656707747) (lf 1613893) (lf 131407143297191) (lf 1753174))) (node (node (lf 10403094675) (lf 1450033) (lf 5436448837) (lf 132507057856721)) (node (lf 7969822190145161576596) (lf 106115288719513) (lf 118761551593620) (lf 3326211)) (node (lf 10625756950164884652056) (lf 9298023808194401697948) (lf 123710025195727) (lf 3187075)) (node (lf 252227970163572744) (lf 1630279) (lf 130307900137643) (lf 2064508))) (node (node (lf 99516339626131) (lf 1080969475564880044) (lf 7449747535) (lf 1892567)) (node (lf 120407194820755) (lf 1531963) (lf 136903762043033) (lf 3326223)) (node (lf 11476967587) (lf 106115691372703) (lf 53332622934096) (lf 109963242962996)) (node (lf 102816082665643) (lf 127007486189767) (lf 7584194605) (lf 102816082665643)))) (node (node (node (lf 13020446866) (lf 12684992683) (lf 128107668906183) (lf 62129856929839)) (node (lf 10256632915856673923090) (lf 279253966913847318) (lf 62128917192783) (lf 8389501021)) (node (lf 1302559) (lf 35738221977645) (lf 122060489179290) (lf 3309887)) (node (lf 25841275035683) (lf 9445602264933595545776) (lf 884804) (lf 138551887888456))) (node (node (lf 13691617436) (lf 7449600047) (lf 120410282221763) (lf 1974385)) (node (lf 119307280507029) (lf 35737953542169) (lf 1080978823360118984) (lf 141303956250849)) (node (lf 14966841503) (lf 139100906021045) (lf 105181121517887267174711324) (lf 3162463)) (node (lf 100617059360931) (lf 5167980613) (lf 128108608430249) (lf 138553498501216))) (node (node (lf 29138736029715) (lf 11215908654132681343016) (lf 7315497029) (lf 141303419314385)) (node (lf 1269787) (lf 106115288703129) (lf 6308945990) (lf 3227913)) (node (lf 106113677893785) (lf 35738356244535) (lf 122610245099727) (lf 3342715)) (node (lf 97318121824393) (lf 56630151028807) (lf 1071986469458493610) (lf 97318121824393))) (node (node (lf 117108525703317) (lf 32989107363876) (lf 7449862223) (lf 2039929)) (node (lf 981871590655615122) (lf 105016045559979) (lf 136903762026697) (lf 3162395)) (node (lf 2751766563) (lf 860289795624386718) (lf 53332488618016) (lf 131953475846196)) (node (lf 129205167038635) (lf 963883583378350274) (lf 110016824881924623630434348) (lf 129205167038635)))) (node (node (node (lf 145140366901257) (lf 15906250925) (lf 128107668971721) (lf 61030076833839)) (node (lf 118208171548823) (lf 1515577) (lf 62128917192777) (lf 141304224653501)) (node (lf 4228112407) (lf 68723839311901) (lf 53332555816989) (lf 3293509)) (node (lf 56628540153895) (lf 9445602263833815416992) (lf 1892455) (lf 123159530176596))) (node (node (lf 1433759) (lf 16040468655) (lf 129206509461699) (lf 62129789829200)) (node (lf 119307817394325) (lf 35737953443865) (lf 6174711876) (lf 1157563659344281792)) (node (lf 35736342749209) (lf 106115557138589) (lf 53332690034719) (lf 3342687)) (node (lf 1035927981531652258) (lf 112713432342723) (lf 136904835670185) (lf 131957099724906))) (node (node (lf 29139004497941) (lf 132503030849705) (lf 15906480331) (lf 9445818464107210014896)) (node (lf 10404224882845128286226) (lf 136901614280857) (lf 14967054551) (lf 3260685)) (node (lf 864779649745649816) (lf 35738356211743) (lf 1008928926708908190) (lf 1245208)) (node (lf 128104984289417) (lf 56630687883331) (lf 7584194667) (lf 128104984289417))) (node (node (lf 954848893111279762) (lf 103916265447573) (lf 16040730831) (lf 16712016057)) (node (lf 4093911069) (lf 104466222637226) (lf 123709622395033) (lf 3195173)) (node (lf 3020234789) (lf 35738221944865) (lf 123710025113761) (lf 131953610063926)) (node (lf 129205167022243) (lf 40136939708425) (lf 139104127639757) (lf 129205167022243)))) (node (node (node (lf 13423018121) (lf 8707709976289488486564) (lf 8560262138234951729288) (lf 132507192090799)) (node (lf 963870386419851410) (lf 66524279136309) (lf 123709085573321) (lf 140754468831420)) (node (lf 10805829787) (lf 95509714830349899919622172) (lf 53332555767885) (lf 3227975)) (node (lf 56628540203047) (lf 13356277955) (lf 6912786470) (lf 1736788))) (node (node (lf 1204243) (lf 12819226791) (lf 1053955576194228418) (lf 132507192107241)) (node (lf 101715631349897) (lf 106115288719541) (lf 119311307415701) (lf 3187075)) (node (lf 53328528777241) (lf 139100905971885) (lf 52232909938719) (lf 3285391)) (node (lf 26940786663433) (lf 112163609419970) (lf 1117024664621220008) (lf 136355548954736))) (node (node (lf 10182836931263069331474) (lf 132504104607917) (lf 1062963875027697860) (lf 9445818463007429755056)) (node (lf 102814874558611) (lf 136901614182553) (lf 136903762043093) (lf 3211535)) (node (lf 2617548835) (lf 106115691405495) (lf 53332690051153) (lf 138549740404776)) (node (lf 8560118005452542083208) (lf 113812943986883) (lf 7315742797) (lf 8560118005452542083208))) (node (node (lf 47830433718291) (lf 101167217803412) (lf 14966972615) (lf 1024107)) (node (lf 6241624093) (lf 104466155389082) (lf 9150593986187843141784) (lf 3211559)) (node (lf 95119098552483) (lf 292766964886405152) (lf 141302345375905) (lf 128655343566906)) (node (lf 3288703019) (lf 40136872591368) (lf 1135039063399416012) (lf 3288703019))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2614f82a50ec9 0x1f243ba82b10ec5 0x1dd615887748f97 0x172a3e6c071098d) (w 0x1b7c01a47cf8742 0x1b043a586de8fa3 0x67c3e9c007006a 0x10d41d247d5833a)) (q (w 0x1f6619182f88faf 0x1f6e2fc85f7005d 0xe923eec21105ed 0x5b42c847df878e) (w 0x1af43a386d08fc3 0x1f9600387e3804e 0x1a3f3c43b0ba1 0x182c2ce46bd8d7a))) (q (q (w 0x1b0e36186d28fd3 0x1b7e36f86d3804e 0xba3f5c23f02d5 0x17342e9821d08ae) (w 0x1fbe19987da8fdb 0x1f8e003817b0fc5 0x1fc62e584830a0d 0x12da3f9c1970511)) (q (w 0x21414547f58762 0x1fe61b182f88fef 0x14223fdc0eb0a11 0x12e23fec2f9025e) (w 0x22c3ea47ff809a 0x115c34c4801811a 0x1672402c5071007 0x115c2864807832e)))) (q (q (q (w 0x115c108802e9013 0x203630d85d29017 0x164a407c1f70ba5 0xa6c13948118762) (w 0x14f41ec84ce9027 0x1c7e3a1871e902b 0x11bc2cd48178dc2 0x166a40cc3d9099e)) (q (w 0xcec01743cf879e 0x20761dd84c09037 0x207e2a784390a1d 0xe92410c32f05f1) (w 0x178c2c844298852 0x209619482f89047 0x1bba413c12f06d9 0xef426046ef8e8e))) (q (q (w 0x20ae2fe802e9053 0x20aa416c23f0079 0xce434e482b8bf6 0x20c607582fe905f) (w 0x15b2419c32f0d41 0x1b243734835892e 0xc8c13d46c9806a 0x1cbe3a3872e8dcf)) (q (w 0xa2241bc3d10b35 0x6940ef4839831a 0x197c11b86549077 0x20f619c827c846f) (w 0x20fe16c81550195 0x11f623e84710cb9 0x21063d384df0f3d 0x17ec017833d0d39))))) (q (q (q (q (w 0x206a2fec6990bfa 0x1aac2fe481b867a 0xd1c01483448bfb 0xe8422a83c2868b) (w 0x210e1d8858e868f 0x133a422c05b04e1 0x1afc35e484787a2 0x1afe02d84b88d7b)) (q (w 0x9ba368c6d1004d 0x1a72424c2b10606 0xc0c1bd484b865e 0x213e02d84ba909b) (w 0xdf2428c05704e1 0xa2a429c13b06ae 0x12e242ac357011a 0x18da42bc27101fe))) (q (q (w 0x2141464859892e 0x81c100837e90b7 0x217e04284d290bb 0x50436fc6df0069) (w 0x14ec1ab811c90c3 0x3460a0808b01a2 0x9c2360c74b0d81 0x15c05248638622)) (q (w 0xfdc0534865827a 0x219e2eb858e87ef 0x9fa434c6a30d31 0xec425d486b809a) (w 0x21be1d9858e90db 0xd3c14545df8bbe 0x21ce0cb859e90e3 0x132243ac5d50d41)))) (q (q (q (w 0x2144384877874e 0x6f60de80a690f3 0xebc2c7487b851a 0x21fe24b863c90fb) (w 0x166a440c3010d41 0xc0413748838c12 0x221e1268638910b 0x15a2444c08509a1)) (q (w 0x5e4139488b8286 0x223e0bc8592911b 0x1672448c3c7099d 0x5e41374893833a) (w 0x225e24b8566912b 0x163a40bc8170069 0x5e42c848998baa 0x1341d384c69137))) (q (q (w 0x220e1e38882913b 0x16ea44fc60b0b35 0x18ac2e548a187d2 0x22960cb828c9147) (w 0x1a52453c07b09a1 0x1f8414048a98bc6 0x22b62f1858e9157 0x163a457c5d70b21)) (q (w 0x5b42c948b1874e 0x22d629984d09167 0x1a6a370c6e10069 0xfec0e348b78602) (w 0xf4424b83fc9173 0x22f61d883fc9177 0x210a45fc2d90719 0x93431e48c18bc6)))))) (q (q (q (q (q (w 0x125c1e888bc9187 0x231e187826e918b 0x10fa464c10b1055 0x1d1c36e48cb8742) (w 0x2336082850c8dbb 0xa22467c2150685 0xb41a148d1869e 0x118c26748d38056)) (q (w 0x235e29c856d11ab 0x8740828803005d 0x1a7446cc5090a0e 0xac014860291b7) (w 0x1c6e3a3871a91bb 0x1b7438248df8e0a 0x238e12788e1806a 0x17fe2ff802d0c01))) (q (q (w 0xbfc17b81050fd9 0xe9c243841a8c03 0x534074813091cb 0x23a60b681da91cf) (w 0xbda475c16d04dd 0x12942c148ed83ee 0x23c60c6828c91df 0x23ce00d84fb0195)) (q (w 0x30a47ac16905ed 0x59c0c448f78036 0x11c081807891f3 0x16dc27d867c91f7) (w 0xc04026827091fb 0x240618082f691ff 0xa22481c1f505ed 0x1c52482c2250446)))) (q (q (q (w 0xed436a87158e86 0x1b0c3834907804e 0x242612786c3804e 0x1a38bc7350e2d) (w 0xca434e46c18d82 0x243609183949217 0x1972487c3a707f9 0x1e52488c65708b6)) (q (w 0x1cd436c45158a2a 0x199c2dc46d9804e 0x15c18d82709227 0x8bc1168288922b) (w 0x246610881fa922f 0xbda36ec6dd0069 0x1f6c34d491b83de 0x80c100826e923b))) (q (q (w 0x17cc2fa802e923f 0x248e09482f89243 0x332492c5c70a19 0xa743fb49278036) (w 0x10e431185ca8fef 0x120c23a865c9253 0xbd617a850c9257 0x1742496c49d0835)) (q (w 0x6c065492f8872 0x24ce016834a9263 0x24d60a182af06f5 0x24de0c0818503f5) (w 0x1b9a465c4551195 0x83447c493985a2 0x23ce16f88f291f3 0x20da47ec2df11f9))))) (q (q (q (q (w 0xabc432493b8c16 0x1b16362800690cb 0x9a003c6c7000d 0x1b5401346c78dae) (w 0x9e36d80268dab 0xd236bc6e30069 0x1d3434540358dca 0x1b8e3a7868a8db7)) (q (w 0x1a2a372c7450d15 0x1d1c376468b8e92 0x1bf63a386fc8ddb 0x1ba2372c7470dc9) (w 0x1d2c37b46e98e96 0x1ce63a587388def 0x1b3a345c74b0d15 0x1d0c37546cf8e86))) (q (q (w 0x1be63a186f88dd7 0x1b1a362c7430d89 0x1cfc36b46c78e7e 0xd639a80348daf) (w 0x1a385c7110e15 0x1c4401340078e22 0x1c461af8824804f 0x1fca39ac1770b21)) (q (w 0xdfa39fc34f0542 0x174a15bc143056e 0xe923a1c5cb0422 0xab444a47458876) (w 0x1d2634187848e8f 0x154e2aa80390aa5 0x18ac2aac0370ab1 0x21cc3bd474b8906)))) (q (q (q (w 0x1eda3a6c7610f6a 0x3b23a7c5e30bba 0x17743de48258252 0x272439c58f0bbb) (w 0x11ec1d2409d825a 0x19fc3bf493d88fe 0x1d0c0fc477f8d06 0x24fe01d847b0ba6)) (q (w 0x17324a0c9210b95 0x5aa4a1c1f71242 0x13524a2c23d0482 0xcdc13e44d5810a) (w 0x123c36f494780e6 0x7dc3004949892a 0xd3c18483789297 0x11d423f8420929b))) (q (q (w 0x11fe0f485ce88eb 0x1ec43d385330f59 0x1d1e1818746929f 0x1d963ad82b30ec9) (w 0x1d9415c82b10eb1 0x254628884b88ecb 0x254e28f83b3096d 0x5144aac6c70de5)) (q (w 0x25662ea869892af 0x1a6434e833d0fb5 0x257634487ac92b7 0x1e2a4afc5e10e69) (w 0x1b524b0c7bd12b6 0x93443f49638dd6 0x259e16e867c92cb 0x9ba4b4c71b0e25))))))) (q (q (q (q (q (q (w 0x159a0bac30b02ea 0x1246289830b8922 0x1c4a4b5c4e10981 0xc0c138496d8dba) (w 0x6540c987d292df 0x25ce0a2856e92e3 0x5e42c9889d04e5 0x17bc013873c913b)) (q (w 0xc2e28f830a8e7b 0x1b4a0bac2b302e9 0x23324bac5230a3e 0x11741df802f0742) (w 0x87426284c909de 0x25de0238824919b 0x42c01788030a1a 0x1a6410e88db119a))) (q (q (w 0x11ec46548cd8d3a 0x1a7446c869891b7 0x9c396852e91b3 0x14344bb84c88a5f) (w 0xcf440d880308ba 0x16560bc8594867b 0x25de2f284950c6d 0xc344bcc05d04e1)) (q (w 0x25f609d837a92f7 0x7b42e6497f8606 0x260e02a84b89303 0x1b444ba83b30979) (w 0x70a4c2c6dd0fa2 0x1dea4c3c227045a 0x24d24c4c78b069e 0x1d1c3c5498b8606)))) (q (q (q (w 0x71600b81c4931b 0x256c3c583031129 0x1d844ad878b055a 0x7e24c7c6870f7a) (w 0x25d435f499182d2 0x263e4c787c69327 0xeb436880530d81 0x25d425c84b70766)) (q (w 0x1a724cac6dd0fa2 0x16405549978602 0x1a7419e88d89333 0x263c3b9433d8d32) (w 0x266e23684ce931f 0x1d224cec2b31129 0x13424c7c98f05ce 0x258c030499f8082))) (q (q (w 0x1cae363872a92c7 0x14e43e8452b8a56 0x44c05449a18236 0x148428a49a3822e) (w 0x26960a1837a8a2b 0x114c25643098612 0x26a62f68734934f 0x25ea4b9c94912e5)) (q (w 0xc3442849ab8566 0x40c0238074861b 0x15b4224856890a3 0x51436b86f2935b) (w 0x26c6094850c935f 0x21d24d9c8510a19 0xacc44a85950602 0x225c07c856c936b))))) (q (q (q (q (w 0x12544aa49b7892e 0x15a42b38111028a 0x26e602e84b892ab 0x26c428349bb8a46) (w 0x26f623c843e9363 0x13124dfc30104e1 0x21dc4da49c189c2 0x26d626e84c090ef)) (q (w 0x5e4139804d10ed 0x1d843e282b30f8e 0x270e02684c890ef 0x27160a080fd0ad1) (w 0x15ba1e4c3c9099d 0x18d44b98567022a 0x5c0b181c7031e 0x1b1c36786c50de6))) (q (q (w 0xeb425a87c30daa 0x16442c986ab089e 0x1e2c02d80551022 0x22543a3827305d6) (w 0x1e7c0ba89ab02f2 0x263c3e282b310ee 0x58e3e387610f62 0x58c3b086a71319)) (q (w 0xb9c3a4898f0f8e 0x5d642884c882c7 0xe840c7c455077d 0x1dca31ac4c105d7) (w 0x146425b416382c6 0xecc2f285948a33 0x21de01387288de7 0xf24b9c5450b09)))) (q (q (q (w 0x22ba2a5c54d0a96 0x8741a1454d82f2 0x263e1578844931b 0x1a724d5c0550d89) (w 0x151446c49c78d52 0x272e12f865a9393 0x9c24e6c3a70981 0x8ac14649cf809e)) (q (w 0x46c3e849d18516 0x148425c49d388d6 0x275e16786e693ab 0x1f8a4ecc6d313a5) (w 0x48c0ab47e382e6 0x27441ab86dc93b7 0x27342c749dd8516 0xbf411d8918939b))) (q (q (w 0x5840f2491985f2 0x47c2c141618452 0x16c263879e83cb 0x83c17f4229809a) (w 0x5e43b049df85f2 0x9c4189878b05b6 0xd2a4f0c29704e6 0x278e17c82ff041e)) (q (w 0x1d5c11489e10f8d 0x84417e49e18cf2 0x8a44cb827093cb 0x226c3b042298eae) (w 0x8a24f4c5d513cf 0x19d433c829705be 0x1a6a4f4c9e90453 0x19d414b89e9110a)))))) (q (q (q (q (q (w 0x8a6114876102f2 0x5e4442c31304dd 0xb743b0878b13d3 0x8a43e389e105be) (w 0x223c3b04229852e 0x27ae29c84d493c3 0x13402d84c50f3d 0x27be255858a93db)) (q (w 0x217a1cfc39f07e5 0x12ac21049f187a2 0xc4c4f6827093e7 0xb6c16f878b0eae) (w 0xe9c33c829713c2 0x143233cc7c70452 0x117401749ed81c6 0x27d634c83310666))) (q (q (w 0x27e646689f78d3a 0x1ef24fdc45d0d31 0x27dc3c249fd8d0a 0x1e7a4ffc9f912ba) (w 0x19d41d389ff109e 0x278233cc6790452 0x19e43ab82df074e 0xd0401742298452)) (q (w 0xf643e94679867e 0x16c421149ff87ae 0xac01486049403 0x2816038827c9407) (w 0x1312503c17b0b21 0xc5434a4a0989b6 0x11ec28643158bda 0xecc1d687e49417)))) (q (q (q (w 0x5cc507c05d141b 0x284625b898302f6 0x172a509c1430add 0x65c0e14a158be2) (w 0x9cc2c684bc942f 0x286625a8272897b 0x231a50dc1f50b99 0xd9414a48c782f6)) (q (w 0x14cc44b4a1d8356 0x92448b8638943f 0x3fc07d84b89443 0x3e407a84b89447) (w 0x288e511837b144b 0x11262238449096d 0x3de1be80f706f1 0x25fa422c2b51089))) (q (q (w 0xca417b497f86a6 0x28a60748508944f 0xc76363870d0639 0x1342515c19710b5) (w 0x20042684a2d811a 0x1b1e363870c9003 0x16c433e431f863e 0x1a9c34e470d8d62)) (q (w 0x14cc4444a2f8652 0xa641a7884c9463 0x25e61888978909b 0xbf242ac29910a9) (w 0x90c1b64a3383f6 0x28de0fa82fe946b 0x131a51cc30f04e1 0x5041bd4a3b89c2))))) (q (q (q (q (w 0x1540214a3d8622 0x29061008378947f 0x163c521c451096d 0xcbc1404a458766) (w 0x15bc232849a948f 0x292e11183789493 0x292a526c15f04dd 0x120c2e54a4b8456)) (q (w 0x29461918748949f 0x294e21c861d0b95 0x163a52ac521096d 0xf2c1ff495992b2) (w 0x12da1ffc6bd002a 0x50c052468f8d1e 0x29660c681de94af 0x296e041853f09a1))) (q (q (w 0xf4452ec533099d 0xc6618c826e94bf 0x106a530c6251435 0x16cc33e4a638aee) (w 0x299e04280a494cb 0x1f92534c17304e5 0x1644535c17702de 0x29be356895a94db)) (q (w 0x20c26881150149 0x6544c3859c94e3 0x70c10286d2930f 0x13424b8c9710fa2) (w 0x25c2539c4d308d6 0x25c65358a6d130e 0x1f8a2d4c61b0b51 0x1a523f1c3b3075a)))) (q (q (q (w 0xa7c13749878626 0x29d610681f894db 0x269253bc10501d9 0x115421e49a58576) (w 0x29ee278807494f3 0xefa21fc457087d 0x1b3400c4a7d88ba 0x50c51c80ab1326)) (q (w 0xc041bf499380b6 0xe6c2674a7f8d42 0xc660bd83189503 0x1d2541c24b0dbd) (w 0x148c2b44a858216 0xa641444a878282 0x282e50585089513 0x2a2e035807301dd))) (q (q (w 0x9bc34789790fc5 0xac418989871306 0x21f62f5887c8d1f 0x2a363ed83410d39) (w 0x1a7434c83331055 0xb5416b801c951f 0x86c3f586009523 0x1b243a047eb8b8a)) (q (w 0xcac196802e8e83 0x174254ac27b1527 0x14845084a9783ee 0x63e3e7818e9423) (w 0x1b740b786cb0389 0x16741e8891713fe 0x22c0428289022e 0xcbc17b41c5851a)))))))) (q (q (q (q (q (q (q (w 0x2a6e13086569533 0x2a76210839f0845 0x27a54fc0710989 0x2a8606680cb008a) (w 0x126a551c0eb0a19 0xc4c1384aa590ee 0x2aa618d826e954f 0xde2555c0eb05f9)) (q (w 0x175431986a10602 0x2abe1028378955b 0x18da558c43b0a0d 0x266a559c46508de) (w 0x1cdc2a0499b88de 0x92c31c4ab58d92 0x92454145e98bd2 0x32c02280789507))) (q (q (w 0x270c1384ab7819a 0x1b0e36182509573 0x1a8c55dc5f10d31 0x7840b28188957b) (w 0x17c43504abf83c6 0x179c3684ac1865e 0x70e1ba81c29587 0xdd6228844b0add)) (q (w 0x1c22228c00b00e9 0x281238bc3b50e2e 0x21d42c84ac5859e 0x2b2613d816d158f) (w 0xc7a565c3390d41 0x22c4264431f889e 0x2b3e19486a0959b 0x164230cc7410c31)))) (q (q (q (w 0x21742c8474182be 0x2b4e1808ab895a3 0x167a56ac613049d 0x16425c4ad78342) (w 0xdfc112825095b3 0xf644f54adb86f6 0x178c44d49eb8dba 0x13c4038892695bb)) (q (w 0x1b6436d4adf85a6 0x2b8e27884c495c3 0xc82572c1f70b99 0xcbc56343218d8e) (w 0x2b1e0b381868d8f 0x2b9e03882d304fd 0xff61fe855f108d 0xa7602d829d04e1))) (q (q (w 0x2212574c00900e9 0x4ec43048858562 0x2bae026827c90c3 0x1df2576c0650095) (w 0x59c53a477d8d06 0x8e611c899094eb 0x24fa162c2c51439 0xec314493f8906)) (q (w 0x40c01746278c4e 0x26462f08a068c53 0x78250ec2410079 0x6c0f14aef8036) (w 0x108422c83c295e3 0x2bd61f98af3883e 0x41c57bc01b0191 0x295a0adc15902b6))))) (q (q (q (q (w 0x12c252bc05b055e 0x1ea257cc47108a6 0x145628a87970a36 0xc26151834f0611) (w 0x1e023cbc04901d9 0x16023d4c6830bc6 0x3a57dc4ab09ea 0x38c075802f0fd6)) (q (w 0x77a57ec43b0866 0x11c44d34aff8352 0x2c0e09785869603 0x28863688a210db9) (w 0x2c160cb819d02f9 0x2bba583c61313fd 0x38c17e4aef8b6a 0x4bc09385089613))) (q (q (w 0x2c3608381569617 0x14223cbc1250f2d 0x2c3e219802f01ba 0x10de006843703f5) (w 0x10f623c83a30879 0x299616d86b114c9 0x1a62588c6a712b5 0x17544554a8d951a)) (q (w 0x2c4e11d81f89157 0x17442e5823d03f1 0x2c5e34087ac962b 0x13a41df4b198f8e) (w 0x62258dc4c50992 0x2c00483c3005a 0x248e0978922963b 0x2c7e017842f0a0d)))) (q (q (q (w 0x2a92590c7db0b99 0x1bc2591c567138a 0x51402f86e98dd2 0x15a44cf80f50146) (w 0xb3c13e41458972 0xabc4e74b2580da 0x2ca610c8188964f 0x9ba2e7c5f10b9d)) (q (w 0x2cae0bd85910416 0x2cb630e861f0079 0x2aba520c2071481 0x1aa45474aaf8416) (w 0x1e8634087a0965f 0xccc598c331005d 0xc9c192802e9667 0x7ce0f9803c966b))) (q (q (w 0x19e259bc01d0835 0x1a7434c8b398bf6 0x2cf60c0827a9677 0x276e2c589db0b01) (w 0xba59fc3311235 0x142428380e30866 0xcdc19a802e9683 0x9f4036882a866b)) (q (w 0x19625a1c32f1066 0x2c3a5a2c61f04ae 0xf9426c4b0f8a92 0x2d2627684c4968f) (w 0x9925a5c47307dd 0x4c05342138426 0x1b2c00c4013857a 0x55a5a6c6dd04cb)))))) (q (q (q (q (q (w 0x1be436a4b4f8212 0x195410b82628df3 0x14453542638cba 0x266609e899880a3) (w 0x120c09782430079 0x1a6459c89c696a3 0x2d4e40d869e9673 0x1b525aac35f05f1)) (q (w 0x50c3d84b578e3e 0xfb61f6800e96b3 0x13025adc25503b1 0x1c2456d4b5d8ae2) (w 0x2d86163829496bf 0x28ea5b1c3470839 0x1c3c1ae4a3b80e2 0x1c3e382824e86bb))) (q (q (w 0x2a7a5b2c1850505 0x60457f4b6789c2 0x107422983a495ff 0x232c2864b69876e) (w 0x45c40b4b6b9416 0xa34144891707b6 0x65c2ce846d038a 0x9842d681e0838b)) (q (w 0x9541b28394902f 0x2db630b859c872b 0x4640544b6f832a 0x1f425b8c1390ad2) (w 0x27a5b9c35906b6 0xdb2024c1250092 0x2a4c5844b75847e 0x17342f989211613)))) (q (q (q (w 0xbc219894096ef 0x2dee199802e96f3 0x2df63b788670ed9 0x1da5bfcb330d41) (w 0x2e0613d828105a6 0x1a8434c83290d75 0x16962d2816a9707 0x2a5c439c8730f8d)) (q (w 0x1ec452a879e970b 0x2e2633f87bc970f 0x1e9c3c888470f69 0x1d8456e87729717) (w 0x1d7c4478770971b 0x9ea3b8cb890ebf 0xb5459e4b8f85aa 0x2e4644d8772967b))) (q (q (w 0x2e4e3e387610bba 0x1f1a4f0c9e10ee5 0x1a844394b95970e 0xbc42838439074e) (w 0x11ec5c248739416 0xbc435083a710e6 0x3b428648739416 0x341e1802b170b)) (q (w 0x21cc01c83470012 0x2e6615f827a972f 0x206c3504b9b866a 0x1dbc4278752973b) (w 0x182c40347538f36 0x32c08380788f37 0x24ec3b34b9f8192 0x1da63b587690eda))))) (q (q (q (q (w 0x163a3b5c8670f75 0x1dac3e0474f8e9e 0x104c262474f8e9e 0xac0768a0a8ed7) (w 0x21cc0068009077e 0x40c076476d8072 0x2450584c51743 0x2e5c3b684130072)) (q (w 0x245c2476d90e6 0x4bc093850a90e7 0x1eea439c873170b 0x1dfe3bf87830d0e) (w 0x21ca32dc6b50cb5 0x341e183470056 0x90c11d85cc8f07 0x21ce5c487c68f77))) (q (q (w 0x2e5e3de88670f85 0x1d525d1ca9710e5 0x1d563d187791112 0x7c441688b302d5) (w 0xd1c283812f007a 0x1e0e3c1876d074e 0x8fc459c1f102d5 0xac3b583be974b)) (q (w 0x245b580ed1742 0x1eec01b8783001a 0x1e0e3b68b0b007a 0x2dac17886a110e5) (w 0xf43dd8783174f 0xf123b6c76d1616 0x2e821e2c41108b2 0x1a1c3de4783808e)))) (q (q (q (w 0x1f243ba4ba18f0a 0x1de414c87888eeb 0xb4c13e47758eea 0x1e2641b87b48ef3) (w 0x2ea63bd829f0ee5 0x2e825d5c3a1001d 0xcd41404ba7974e 0x1ed449d87a6975b)) (q (w 0x2ebe3de87910f86 0x2ec601e847b1545 0x2eae3fd8bab0a0d 0x141a5d9c2430b95) (w 0x2e145d9803d127e 0x1a0c3e3493f868e 0x1dca5d9c785170b 0x2ede14b8bb584e2))) (q (q (w 0x1daa5dcc7bb174d 0x141c28482eb0f06 0x63e0c785ca9777 0x63a5dec3b9001d) (w 0x282c24187830ed6 0x24fc5858bbb007a 0x63e5dc876d174e 0x2e9c1a382f50ba1)) (q (w 0x1fec00742f5831e 0x1db449fcab10ed7 0x1f0a5dfc18f174e 0x2d442e54b8d971a) (w 0x2e9c3b68bbd05d6 0x63c5df8bb91762 0x272a0c7c2f51616 0xcd413e42f58d62))))))) (q (q (q (q (q (q (w 0x272e18989a48edb 0x24be0f6892f0079 0x3a5d3c2c304fd 0x1da43b74bb982d6) (w 0x2ef6160827e8ed3 0xa0413d82c300ed 0x2f0635f8756977f 0x58c3c24bc38ee6)) (q (w 0x1fce15487f2978b 0x17342e884390c55 0xefa5e3c7bb03de 0x272c3ab4bc98b6a) (w 0x1f143c587c70ee6 0x22b43e349cb8f62 0x219c3cc4bcb8f86 0x28ce1b48a328f33))) (q (q (w 0x9f25e6c5470909 0xbac2834bcf85a2 0x1f243ba876297a3 0x1f2609487828ec7) (w 0x3a5e9cb6b098a 0x186c2e549819302 0x14325eac2eb0b7a 0x3a5ebc5070f92)) (q (w 0xba5ecc02f00d2 0x39e06e80e71302 0x172a4c0c1f30b99 0x83c5904bdb868e) (w 0x131433c810b0686 0x1a843208bdb077a 0x104c5d98abb0bfa 0x172a5edcba117aa)))) (q (q (q (w 0x11544d88bdd965a 0x2f265d08bdb1792 0x2f6e2a485470079 0x2c525efc18504f5) (w 0xb42e889b103e6 0x2f8649483c3068e 0x18aa3d4c7a90d29 0x2458a4be3806e)) (q (w 0xb4286882517cb 0x20961e183470056 0x17340f48bd90989 0x17425f3c6251302) (w 0x15625f4c5cb047a 0x24a45f08bbb0cce 0x20942834be19742 0x1140074825868e))) (q (q (w 0x1a645ce86ba97d7 0x16e441283bd17db 0x2e845d98bc917c2 0x2f864448756904b) (w 0x2fc63d38bef8ef6 0xb42868be501d9 0x2e841e183470056 0x151c5f3803c81db)) (q (w 0x15c42628bd70866 0x2e844128bbb0d32 0x7625f2cbb301da 0x16ec5908a1d176e) (w 0x85410c820f17ca 0xbac0178679082a 0x1345eb810b0866 0xc042b88547098a))))) (q (q (q (q (w 0x3b435086991776 0x2ecc5e48ba1104a 0x15240f2850881db 0x104c20886990d76) (w 0x10cc17586a11036 0x3b401c89b11196 0x12da076cbb31792 0x5f20f2c4bb01fa)) (q (w 0x38400742158df2 0x18ec1028636882b 0x173450e8bb8840b 0x10e42a385068df3) (w 0x2ede160827a904b 0x2ee63b982b10f15 0x1be2527c439149d 0x94c10f46f983e6))) (q (q (w 0x1fc621c87f09777 0x142a5e4c06f0989 0x1e125f2c12d024a 0xb3413d4be79312) (w 0x2fd62768a9e97e7 0xff25fbc5450a0d 0x1e7c3d384b707a2 0x9ec16b807687fb)) (q (w 0x1cfc3bd4bf98502 0x1e143da87610f16 0x2fa43f888a297f7 0x1e0e01c87829147) (w 0x2ff65eb8b6b1196 0x131213fc67704fd 0xec2aa4bff97ae 0x19c633886988aab)))) (q (q (q (w 0x18aa076c0ed1766 0xf2600c5cb17d2 0x152428548b39166 0x2e8c0074c0381d2) (w 0xd1c602c8331546 0x6bc4594c0781da 0x168412241af807a 0xa0405e827a9813)) (q (w 0xbdc0f5800e9817 0x2e8a606ca93005e 0x1cc0358c0d08aa 0x301c0c78833098a) (w 0x1314035800f01da 0xbac6024ba3980e 0x2e8e0768ba30826 0xbfa602c3231589))) (q (q (w 0x74c1224c0783ee 0x303e4f88756981b 0xf2608c1eb02d5 0x1d3a0d8c8b30362) (w 0x3c0d885471706 0x2a8c4d885070316 0xf041a3802d0b5e 0x3b45d183a70786)) (q (w 0xbdc19888728783 0xef401783c383d6 0x1d3e5b580e30b7e 0x6c40f881d31811) (w 0x7c60d48547007a 0x2f440f88b8310e5 0x3ac007874f0b5e 0x63c1e08b6b01d2)))))) (q (q (q (q (q (w 0xbcc2d241f181da 0x62c00788730d42 0xefc5b58aa3005a 0x7c42d585ad05d6) (w 0x3a0c5c0ed1746 0x42c17c41f19546 0x14140f7802f098a 0x7c42e68455068e)) (q (w 0x16fc209876b0b42 0xf060c580ed031e 0xf042d782eb03e1 0xcc435043c181da) (w 0x16ac2d68bd48b4b 0xf407482fe8b57 0x29842d583c103ee 0x3b40c7818b1252))) (q (q (w 0x1154071802e8317 0x7c21e0c5070a12 0x16ae0768bab11b6 0x1e6442288670ea1) (w 0x2df406287550ea6 0xf0c1e040c58092 0x69460681ae8787 0x151c2a2803d0cda)) (q (w 0x189c2dd82f31706 0x236c4d8850d10e6 0x3b40c585ab0786 0x6be43986a1031e) (w 0x7ac17b83310ee1 0xe9c5e883c10b6a 0x3b42d58ba3031e 0x223c3ae43c1835e)))) (q (q (q (w 0x2e8c1d389e08787 0x1d4642387a68e9f 0x1e443da87538a62 0x1d760d282448eab) (w 0x1d7401e854f0ea9 0x27d417986410ca2 0x21cc3a785b50d42 0xf0446d850d1362)) (q (w 0x62c2d580ed031e 0x251401e418b835e 0x1fec10c800f1296 0x141c21c818f05ee) (w 0x2d040f7850901d2 0x12a0d7c18b01da 0xbcc2e843c1825a 0x141417c45ab8a1a))) (q (q (w 0x3c1e08bb08e9f 0x7bc0fa802f0216 0x16ac2828c0705fe 0x1d3e3a781f08783) (w 0x23b40d780ed031e 0x1dae0c580ed031e 0x1dc654b8505180d 0x1dac2d584550781)) (q (w 0x62c076818f035e 0x3b4476874e8317 0x246c5a041af831e 0x6be076818f035e) (w 0x104c262810b13c5 0x14141a382eb166a 0x63c0768ba308aa 0x63c076877103e2))))) (q (q (q (q (w 0xf060c58671035e 0x86421c86f9001d 0x141c2848b4101d2 0x3b40d783c10ff6) (w 0x3b60c5867110e6 0x26c43f88be90079 0xc940f38bba8317 0xe840c58872835f)) (q (w 0x169401743c181da 0xe8428680e30782 0x1a841e045a581da 0x1ed41fe87b08df3) (w 0xff62a785470f22 0x5cc36a89ab04e1 0x1ec42c98a871322 0x1ef43cf87730f16))) (q (q (w 0x1f1433585310ec6 0xca41fe8b2f0ab2 0xedc1dd86f90602 0xe641d385a5088a) (w 0xf04419818b1362 0x2cc21fec0ed0742 0x278237cc6a10776 0x20cc1d383fd0b5a)) (q (w 0x75c06243fd8782 0x15c42bc85a1048a 0x6b441986990cd2 0xf429885b90b7e) (w 0x1e44d885470a8a 0xe9c37c88330016 0xff435082f30602 0x169428680e3076e)))) (q (q (q (w 0x63c07683a10316 0xf041fe8b830782 0x3140c5877e818b 0x1a820c7c0ed0742) (w 0x63c28689b114ee 0x3b41d0800b018a 0x31607683a10a0e 0x3b617b8231071d)) (q (w 0xf020c7c32305a2 0x1f42062c0c50ce2 0x2cd417d41d78276 0x1ef43cd877a8463) (w 0x2f32122c7b50ec2 0x2a4c5fc43c18946 0x15e60c28b8087fb 0x168601e80e90a1d))) (q (q (w 0x7ea2d2c2190695 0x16fe17c82fd0476 0x13fa338c4350079 0x1d3e26084c900e2) (w 0x240a3b1c35f16c1 0x187c50d476b8f76 0x161c20b85848ee3 0xc9447a8c108b0b)) (q (w 0x132453d84c08f33 0x38c217802e8f37 0xe92447c5090a0e 0x90431548f587c2) (w 0x7dc0b584390b9a 0xda401e4903952e 0x2ec43fd491b86d6 0x1f7619287dc9357))))))))) (q (q (q (q (q (q (q (q (w 0x2d5226bc4d70981 0x4540544a1b966a 0x1cc2644a778232 0x1f3627887cc94f7) (w 0x1322598c5490a11 0xf840074b6180d6 0x2e8e26d84c096fb 0x21425d5c7190769)) (q (w 0x55a5d8c4c909e2 0x9d2080c11f0202 0x9ca5ddc05d0622 0x17bc39d86d900ba) (w 0x1aa459c4bd58566 0xecc2f5858e9673 0x64c1ed859e9813 0x2abc39a4193800a))) (q (q (w 0x2b1e1068ac68e6b 0x30361d388990189 0x117a609c4e90981 0x1aa455d4c158866) (w 0x30662f98c14982f 0x306260dc1ef005d 0x163a60ec5f3018a 0x50c1ba856f088e)) (q (w 0xbdc0718c1a86eb 0x129c22f4c1b85f2 0x1c8c24d4c1f8866 0x308e33c86a09843) (w 0x2dee60d8b3f16f5 0x166a60fc5f1183d 0x22041384c2588c6 0x2a4c1a68c1a984f)))) (q (q (q (w 0xef422f4c2986fa 0x30ae2f98433094e 0x1312616ca931835 0x10ec47a4107820e) (w 0x126c09d856a985f 0x2a041da456b8fa2 0x15440fa803c9863 0x3ac3fd881f05fe)) (q (w 0x118c392856a9867 0x30d654385670da6 0x87a61bc6790d39 0xcac12e81ef030a) (w 0x30662548c189873 0x1742584cb09005d 0x38c2874c3b8866 0x30ee61d8b08987b))) (q (q (w 0x161a61fc433152d 0x17d45a04c418212 0x311621d87429887 0x87a623c0150805) (w 0x25020f6c17f03da 0x312621d83a51106 0x294c01e861f1301 0x31361958bde9897)) (q (w 0x307261cc5f51871 0x119c45e4c1d8952 0xf2c1ce4c4f88da 0x314659a8c1a873b) (w 0x27b46244c5386be 0x82439e4c558876 0xc0c158837898af 0x20442918c5698b3))))) (q (q (q (q (w 0x305262bc7f51086 0x3146118a8d0c9e 0xeb40f2464f8be2 0xb340c281d898b7) (w 0x317e004807698bb 0x318659a83610725 0x11fe490861f08fd 0x55400e8c0d0835)) (q (w 0x2cda631c3930ae6 0x13222b9c57302aa 0x20ac464810516d6 0xbda464cabb0d32) (w 0x18fc24241e783ce 0xbe2242c42b08be 0x3104415463f8476 0x7d455546478c8e))) (q (q (w 0x2cde625803d001e 0x49c07189211895 0x3c0fb88ed05fa 0x1f1c5c487fb1562) (w 0x1d82620c7c70e92 0x9bc3c881790b6a 0x31963b98bb90fea 0x1fec0078a291895)) (q (w 0x1f1c33f87bd1562 0x319c10e8b4098cf 0x1d243e3867f0f7a 0x30d2620c7c71882) (w 0x30d630a859b08d6 0x1c942b5853b0325 0x1b4c4b8871b0d7a 0xeb461a8bbb0da2)))) (q (q (q (w 0x1d844f0817916de 0x260c3fa87910b6a 0x20cc3228a8e8327 0x264431781928ad7) (w 0x64e3de85df0ee6 0x27844b8c1791431 0xe7250cc7730ec2 0x15428386bd084a)) (q (w 0xec440881730976 0x1b4450c85b50f22 0x1e7c2ef81930a46 0xe763b987bd1322) (w 0x109634e86450d41 0x1fd43c84bbb9882 0x1dcc1818c64986b 0x31963cf87850f16))) (q (q (w 0x1e2c1ce8b2f0f61 0x30fc3e2832f1772 0xcc458f87fb001e 0xe7659985fb0666) (w 0x1904328875d0079 0xbc407485bd0856 0x1e6c28388d905e6 0x17ec062832f0a12)) (q (w 0x2c7c3fd800f1666 0x31045dd83330662 0x2eec62087b5073a 0x17ee3278ba0873b) (w 0x315a327cc41073a 0x305c3d88c650a3e 0x18bc3cf8ba10b82 0x13242da87910d1a)))))) (q (q (q (q (q (w 0x9c43b0804d181a 0x193c3b98bb9133a 0x2eec1ce83010f8a 0x59c61d439d9882) (w 0x1a441374167830e 0x16d43b0889b02f2 0x147e3b987f50f22 0x1d5a327c5f3187d)) (q (w 0x13c454f475d856a 0x31042fe839c8f37 0xe5c0a7882a873b 0x11fa4cec6ab0d3e) (w 0xbf4584850501c6 0x1a3a23fcc1d03ea 0xae43b989e112e2 0x11fa347c7610f8a))) (q (q (w 0x2e2460e868f1526 0x151c2a4803d0f3e 0x11fe3c587c71826 0x1c9424d84671849) (w 0x2a1c2b3849b8da6 0x14c43cf8c090a42 0x149c24d856c8d1f 0x126e44581430a4a)) (q (w 0x1d5c3e689e90ee5 0x11fc3d8868f0936 0x1e2c15c8c0d1352 0x14c43da87c50c5e) (w 0xfd43b087c7073a 0xf1c3a6447f8b7a 0xc8c0768c63057e 0x151c2a4803d06c2)))) (q (q (q (w 0x177430f865a8937 0x2e422eec2590baa 0x9642ee87610936 0x152435a84ab007a) (w 0x16f43e3839d0a8e 0x5143d3425988fe 0xf4147854f0222 0xd341b082a9032e)) (q (w 0x14c45aa82f90ef6 0xc8c491826906e2 0x3124625800e828b 0x51407180eb1242) (w 0x147a0a2c3231246 0x1ef40a287730566 0x1484606867f0ad2 0x14c43da87c50f3e))) (q (q (w 0x203c0074145873a 0x11ec2418b8918aa 0x30345b089b50ab2 0xa3e3da83231246) (w 0xaa62a78551166d 0x1e9c5408aa9120d 0x3142c98c550552 0x17542f585ed166a)) (q (w 0x5e4159889b1856 0x12cc14787731726 0x11fc12c87b1028a 0xe7429887b50f8a) (w 0x16f41fa87610f8e 0x1d4a0a2c7c70e92 0x1e443da82598a8a 0xa3e0a2839d0b6a))))) (q (q (q (q (w 0xaa63cf83b11729 0xaa43a7879109ae 0x2ae223fc5b50f22 0x11fc3b98bb90626) (w 0x1f1c3c582a9181a 0x16d43c8828f0f8a 0x3a147c39d028a 0x315430f8c331296)) (q (w 0x154401e83611712 0x14c43a887c70a9e 0xa3c3a487b50f22 0x1f1c0a285b5181a) (w 0x2a3c3c24145873a 0x2ce43b986a90e8e 0xa3c2fe878a851f 0x15ac0a2428f8ec2))) (q (q (w 0x11fe60f8b7a8553 0x1d8415c8a190325 0xd3439a41938f8a 0x64c2e0847f17aa) (w 0x27840bc889b089e 0x1a3431782a90ee6 0xae43cf87b5181a 0x16f414787b10ec2)) (q (w 0x64e3c587c5028a 0xa3c0c985fb1789 0x25b41da4193828a 0x164c2ce8a8108ce) (w 0x45c11281c1037e 0x26b42b680ab014a 0x1d5c0a189a5056e 0x13418087a709e2)))) (q (q (q (w 0x132421289b50982 0xae460681930966 0x1d8429887b50f16 0x16f414787b107ea) (w 0x17f43e2839d028a 0xaa45d04193828a 0x1b6439d85ef0b82 0x2044104878b150e)) (q (w 0x18bc34685310616 0x51412c87b11086 0x16d43c8879f073a 0xffa0dfc7b50326) (w 0x5cc25d805500b6 0x1b5436781bf0ee6 0x2a1c18582090da2 0x9643d888111086))) (q (q (w 0x14c43da879f0762 0x16d43c881b9073a 0x3a0dfc78b0326 0x764217803d034a) (w 0x2f5c2a78551003e 0x308c3a7807104ee 0xe74154827916c2 0x1aa432881930b6a)) (q (w 0x232432280c50992 0x64e0a281bf084a 0x64c3b98bb91571 0xc044648645018a) (w 0x5143e281bf084a 0x23b20a2c1450bfa 0xcac0c2803d174a 0x2d04412800f023e))))))) (q (q (q (q (q (q (w 0x30bc3fd85850a12 0x64e2528580823f 0x1daa08fc11f10e5 0x10444ed41bf8432) (w 0x2fd426284c100e6 0xa7c145422589d2 0xa3e396852c84b3 0x6945ad42a9804e)) (q (w 0xc2e42884c2856f 0x1adc341811f0f09 0x151460687c70b76 0x1d2208fc1450b72) (w 0xffe166839d8dce 0x208c0b685bb023e 0x47e0a287c70f86 0x113407e84b50a55))) (q (q (w 0x2ee4189898704e2 0x2402208c7730f16 0xa2c13881f7069a 0x2ea4026807b17d6) (w 0x19ac06680cb0ef6 0x138c16c81550036 0x2b5431e44258ee6 0x1b4c38584470c6e)) (q (w 0x1afa233c7310e6e 0x142223fc8450d26 0x1d5c23f879f0616 0x10444398c2f084a) (w 0x1dcc341817b0f0a 0x14042a284e3023e 0x178c3e285b90b76 0x1f0c4118bcb0aba)))) (q (q (q (w 0x47e60687c7028a 0x13dc16981931529 0xf1c53180ca8617 0x14c426884cf00f6) (w 0xb4c27b801b0616 0x150400c8a768617 0x1b44369872f0d9a 0x126e2948ad8884b)) (q (w 0x109442e81330b09 0x15741fa85010a62 0x184c24c8636884b 0x1b4436986dd0e4a) (w 0x17a40b88b0689af 0x133c041807f09ae 0xaec24d842509a2 0x302440c830b0eae))) (q (q (w 0x1a0c11287850f3e 0x16ec0dc878b0d6e 0x178c3e285b907ea 0x208c0b68c0d0aba) (w 0x1f1c3da81450f86 0x16ec1ff811f0f4e 0x5143e1882302da 0x286c5d441718f8e)) (q (w 0x1e4349802b04e2 0x1dcc25984b911f6 0x304c3cf4225809a 0x3340658045044a) (w 0xb640aa84f70036 0x22243bd40458f8e 0x29c4180854116aa 0x130c026885104e2))))) (q (q (q (q (w 0x2064233879f09d2 0x1d5c15a891508fe 0x1e142088371008a 0x5c43b9868302f6) (w 0x208c606811f0f4e 0x6e42dc85011796 0x178c3da87c50b76 0x15740a287c30f8e)) (q (w 0xc043ff8282808b 0x1f343cf85211152 0xb4c411816d181a 0x5143e185b90b76) (w 0x33602287b10f8e 0x1b3c2a1801916e1 0x1b4436a8ab30e5e 0x148424d8c091116))) (q (q (w 0x1e7a08fc2bb0bc6 0x1404265811f136a 0x178c15d8ad107ea 0xb043bd411f8286) (w 0xc0429d82831442 0x2064454888b009a 0x148424d8c090972 0xaec568882302da)) (q (w 0xdfa0b8c1430bc6 0x2edc36e83010492 0x29c400c877b0d96 0x270c0dc80ab14ce) (w 0x1e9c0b8879f1032 0x208c0b68c0d023e 0x3343ab81430576 0x16e41fa85bb0372)))) (q (q (q (w 0x1f0c3e387b50f8a 0x33602287b1028a 0x133c2cf822b1341 0x13741cd89cb0f4e) (w 0x1c5426183b509e2 0x1e7c36a86d3009a 0x1484292852704e2 0x5ec5e58c0d130e)) (q (w 0x1dcc5dc83130b22 0x16e41fa878b019a 0x1f1c2f187b50f8a 0x1143d881450f86) (w 0x208c0b6839c808b 0x3363e187c7059a 0x208c25c826d0d29 0x180208fc5e30a42))) (q (q (w 0x2ea43048289069a 0x6340d3859d0ef6 0x2d020b8c1f702d6 0x166c29886090e86) (w 0x10ec1d283c7099e 0xd8c1b0803c844b 0x3ac619881f0617 0x26aa1cecc2f001e)) (q (w 0x2aac17c823b06c6 0x10cc28643ff81d6 0x3c07583ff166a 0x5c41ce87a7044a) (w 0x5b43c28c0d10e6 0x11406685910d06 0x1ed43e187c70bc6 0x5142dc85bb0f8a)))))) (q (q (q (q (q (w 0x3360c2802e808b 0x3841408181001d 0x308c2fc87db0c52 0x2fdc61784330cf2) (w 0x1f6a070c5450a12 0x896350877900da 0x1a5c1ffc4a51829 0x249a208ca8d0cf2)) (q (w 0x13dc169806d02a2 0x31420886a0884b 0x10bc1f944118fb6 0x171c0b5442f8856) (w 0x19c081800f0a16 0xd0413d828103a2 0x14c4558802b1846 0x19e1a08bb717e2))) (q (q (w 0x2e0400480eb1231 0x119e1978ba083a3 0x11fe07189251611 0x2a3435d84250821) (w 0x10963ed86a08823 0x130224dc1a703b1 0xe5401e44d789e2 0x25cc2a385491542)) (q (w 0x1ab40aa84f70b0a 0x2aaa1cac2d90036 0xa3c4c1451f83de 0x5ec1d987e3004e) (w 0x163a147c5910b1e 0x2f5a294c5910fc6 0x1a722a0cb9d0866 0xffc5bf456b8fde)))) (q (q (q (w 0xffc5a945bd818a 0x106a2eec6ad018a 0x2f5c26445e9894a 0xcbc33c845d08ae) (w 0xcf22fdc69d0d32 0x4440a3433d9216 0x1cb429684b68c8b 0x14a43f185e5004e)) (q (w 0x25ec5958bb500aa 0x16f43c283031092 0x1e7c2ae868d0a02 0x308c3b98bb91826) (w 0x1f0c3c580c507fe 0x1e141818bb487ff 0x19c60680e08b7b 0x16ec208859102da))) (q (q (w 0x1f141ff87db0baa 0x19e02281450b72 0x9c13883030dc5 0x1e7c29483b300aa) (w 0x5ec606858f1826 0x19c3b98bb90b22 0xffc2ea87db01e6 0x1a342dc85010b82)) (q (w 0x1e2c0a287c5008a 0x3864198ba080cf 0x1b740d0885507b5 0x126439186fd0e36) (w 0x227c12483ff88c6 0x5cc1d983ad0c72 0x1644433859d0c6e 0x304c3cf80e10ee6))))) (q (q (q (q (w 0x1e2c2ae83f5018a 0x3863de860b0bae 0xcbc2c8816d03a1 0x23743e187bd0bae) (w 0xe9c43341d19742 0x1ef43e181d11826 0x9241cd83fe83a3 0x5cc2238639113e)) (q (w 0x1644433859d0c6e 0x182c07081d10ee6 0x1e2c03387bd0bae 0x16e41fa85bb0372) (w 0x1ed40a287c3008a 0x3cc14740678aba 0x14042ee85d50fb6 0x27fa070c55d0d1a))) (q (q (w 0x18e407f8223139e 0x182c44f87e9051e 0x29a407087bd0bae 0x1e7c02d86bf14e2) (w 0x1e9c15a8c0d1826 0x20bc3ab89c90ee6 0x157403383950d5a 0x1a342dc85bb0a02)) (q (w 0x5143e187c5008a 0x1543f140678f6a 0x384264879e81c3 0x1e141818bb5009a) (w 0x15ac2c8858f01e6 0x303434c85d50fb6 0x1e2c54687731772 0x68406883da83a3)))) (q (q (q (w 0x1c6c35e86dd0db2 0x5f437a86fb0dfa 0x924125848f02be 0x18dc44f87e9075a) (w 0x22bc5cb85df0c72 0x175c13485fb0f3e 0x3463e187bd0c16 0x13943bd88550f4d)) (q (w 0x6c0ec841b0596 0x6e44ca89930eae 0x21540d0439587ea 0x1c4c3d386fd0dba) (w 0xe543cf83b5136a 0x91c12483c70736 0x12542478639113e 0x5cc0bd818d090e))) (q (q (w 0x167431b83a702da 0x1dcc5dc88670b22 0x1ef42eb860b01a2 0x6e43c586bb03a2) (w 0x1142dc83f50b76 0x1ed40a287c30f8a 0x2b22068c0670f62 0x5142dd8339059a)) (q (w 0x3a0e8c0d1008a 0xe560f7851f0fce 0x16721ffc95509a1 0x163425d44118336) (w 0x22045da45dd84e6 0xe2c20b8ab68ca3 0x2e74350802b182a 0x256c16c801b018a)))))))) (q (q (q (q (q (q (q (w 0x1140a285b90b76 0x194220bc1d101a2 0x105c3ab805b056a 0x1dcc3e280450f3e) (w 0x2e0c2a0441783a2 0x31420b84c90a83 0x3440338045028a 0x16741118638882f)) (q (w 0xf6c56b42238c26 0x35451f8089010e 0x18e431e86111292 0x1c743718223049e) (w 0x1b4c01386ff0e0e 0x163c29483b3075a 0x19462c8817302f6 0x238a32dc06f15c5))) (q (q (w 0x252431b863d0c22 0x14245058559021e 0x30344da84c910a2 0x196c2c8817b0446) (w 0x1f6c07986510f3e 0x7443b984170baa 0x16ec0dc85010b82 0x11434685b907ea)) (q (w 0x1ec43da81450f86 0x105e068837100ce 0x1bdc4ba898302f9 0x57c38287070d7a) (w 0x1fa41d68201049e 0x22bc1118b970c72 0x1f0c3de860b0bae 0x1343ae8bb482fb)))) (q (q (q (w 0x1304264830109e2 0x1f142dc80c50d42 0xdc420b817d0f3e 0x1ed403387b101a2) (w 0x1140a285bb0372 0x2e5a022c1d10ee6 0x19fe2608651874e 0x2c21f468f89e2)) (q (w 0x214403a8a0b0a1a 0x1a3c43383a70992 0x1e7c0e8804511ba 0xdc420b87bd02fa) (w 0x16e403387b101a2 0x1f0c3da85bb0372 0x1ffc1404045828a 0x1d63be879c80cf))) (q (q (w 0x62a068c06d0ef1 0x12d42c941458876 0x62e4908a5282fb 0x1304264806f09fd) (w 0x105e12d838c83a3 0xc7221fc09115d9 0xb343b6468f81f6 0x48409580ca8d27)) (q (w 0x1fb410783488d6f 0x51e37881468693 0x9c2365cbb10981 0x17407046e3896a) (w 0xa3237dc4b901c3 0x3a383c085054e 0x5b4408470b82ca 0x5b4435471384f6))))) (q (q (q (q (w 0x1c9633180448e3b 0x1cb63cf83b10f21 0x1ef2397c4eb0981 0x2f043cf47318c16) (w 0x5e402d88128e6b 0x1cee01c8be28e6f 0x2cea3a8c23f036d 0x19945fd47538d46)) (q (w 0x1d760228bb31622 0x1145d987530f85 0x1d763ae8ba08edb 0x1ec23bcc6a7105d) (w 0x1e9c3c8879f118a 0x19e422b85068efb 0x1f9e352869d0d32 0x16dc392877d0f69))) (q (q (w 0x1143f3876d0eba 0x1a9446c47259766 0x1a9c4ad8ba08edb 0x1ed43be87c28fcf) (w 0x1d742db85b31027 0x1d760228663008a 0x201634e88051035 0x161c21c8585095d)) (q (w 0x180c08281090a16 0x87440288d30686 0x1a9434e86990c8e 0x1145d987250eba) (w 0x3143ed8bfc8b0b 0x131428484c10206 0x2ecc2c288cd0cf6 0x1ffc13e4585808a)))) (q (q (q (w 0x11c08180768c8f 0x19ee0b68a5880ef 0x1c9635784ab0b01 0x10641d1847907e5) (w 0xa8c43c4479868e 0x23cc2bf84228ebb 0xd1c02484f50036 0x259a3ffc5070a12)) (q (w 0x1c92402c6b309f2 0x29d42e8481f89ea 0xc0c4c7484597d2 0x21e616f867c90d7) (w 0x232627c82d70cf9 0x2e8243cc4f910f1 0x2162466cbb3157a 0x23143c849018bae))) (q (q (w 0x1dcc435878a918b 0x2be423c486b8eae 0x1dea23cc4fb0a0e 0x241e3c587850eba) (w 0x2e843d38b110cca 0x233423c87571766 0x198c46688130b0a 0x22122c2cbb30eda)) (q (w 0x67c2ce476d9422 0x1b74466c617110b 0x254c59588190da2 0x255630887d0924b) (w 0x259e3098a4b0b39 0x10424b8c2231309 0x4ec2b444118c26 0x16143e249738a76)))))) (q (q (q (q (q (w 0x25f61a9897c930b 0x1af24cac2d915e1 0x1b4c36887d10822 0xe861d08a788823) (w 0x20f221bc03b086d 0x9a43ba49a9857e 0x270e12d8c5c8eeb 0x63a4e4c2b11479)) (q (w 0x7dc3f5418f86c2 0x272e3588afa8fd7 0x13024f0c5c715f9 0xd8407649e997a6) (w 0x15ce2bb857281db 0x2b4223fc47f005d 0xabc4c945ed8bda 0xcde19b8b24855f))) (q (q (w 0x26e24c9c5e7140d 0x254c4c986d312ea 0x282e2d98656940f 0x240250cc45b0961) (w 0x9a443549018c16 0x4b409188f290d7 0x6c2db84750ab2 0x211c3c8412389f6)) (q (w 0x58c43581230f4e 0x26143cf853104d2 0x1a2e34587d090d7 0x1c32435c86b0f09) (w 0x2e12386c2dd09f6 0x1ed443587850fce 0x1564097890c90d7 0x1ac416d82611256)))) (q (q (q (w 0x24ae12b8a0a921b 0x1abc2d884ab046d 0x282e2f187c2846f 0x263e3c5898f0ead) (w 0x2a7250dc2290cf9 0x12ac5328a3d803a 0x13d44f74a5989ea 0x298e2f88ba093df)) (q (w 0xb82538c6a50d32 0x286a170c67d0cca 0x1e2c3a387610b6e 0x263a3a3c6a509ea) (w 0x1d1c257858b09f2 0xd0c0848a710f3e 0x874180826911a6 0x1f9c35286990d3a))) (q (q (w 0x26144358547170a 0x16dc33e47478f0a 0x1d1c3e242db85b6 0x2e143a987728fcf) (w 0x48c483875690d7 0x161443587c30efa 0x19943d38bfb0fce 0x2eca2c2c7b50f0a)) (q (w 0x1f9c2c287730ef2 0x77c11981b68b0b 0x16143e2423383c6 0x1df65468ba08b0b) (w 0x1f9e3b98b850d4a 0x12ac33e8a911539 0x1e12435c6af09ea 0x7dc00747e78fce))))) (q (q (q (q (w 0x30f40c549078876 0x38413749858872 0x112c46a8b22931f 0x2a22538c8470ace) (w 0x14e436e819f06aa 0xc5453885eb0da2 0x12e44dd89730d2a 0x1ec418985210f4e)) (q (w 0x19943bd43158f3e 0x1ed43c583150bd7 0xc563b987c70c5e 0x161418a86a3151d) (w 0xc4c45443158cde 0x1e7c3c587c30a42 0x10ec2d048a98f62 0x25ce4dd89488b43))) (q (q (w 0x109c2e181610b39 0x9c1eb87030e42 0x14ec54384cf0db2 0x92c124848f12e6) (w 0x1f1a0b0c6390c6e 0x109e3b983151152 0x48e2db812308f1 0x58223cc3150f85)) (q (w 0x1cc44bb87bd0bae 0x295c04285ea82c3 0x1e7c18a81230eae 0xc563cf8479118a) (w 0x226c4bb85e715c1 0x75c2b645c3950e 0x1bcc4c986310da6 0x170c30986111136)))) (q (q (q (w 0x158c53f41d7950e 0xab444d863b0baa 0x184c34542ad849a 0x75c29c853b055a) (w 0x14043b081610b82 0x161418a868d05ce 0x11e43cf84270cde 0x5863d387b50f62)) (q (w 0x1e2a0ebc13f0ad1 0x166a0b0c77302c2 0x99405442ad87ae 0x7ee4ef81fa8153) (w 0x16fa132c4a70839 0xc56549802f01c6 0x61441985f708fd 0x86c5e38b3e884f))) (q (q (w 0x9ea213c427030e 0x2a3421384798cea 0x10ec4514427865e 0x1a2e49e85588b87) (w 0x181c22e8ab11362 0x181a2e1c43b0b86 0x10cc54946f39012 0x293c2ac8c011246)) (q (w 0x3c07586f31682 0x19bc2c281850b86 0x8645e382f68e07 0x1c0c0c38ac70436) (w 0x3002381c66f0b0a 0x3ac379850f149e 0xcac21985c3001e 0x2c2c1b645c39526))))))) (q (q (q (q (q (q (w 0x1dc17e82f903ea 0x170c13d828105ae 0x58433284270e06 0x59a213c66f0b0a) (w 0x38c3ed8bf9178e 0xcbc54c8b3d05fa 0x1e7a2e1c1f70012 0xc043e386950a42)) (q (w 0x142c0748a3511da 0x175422b880f0e96 0x60c33281671612 0x170c3d881f70302) (w 0x19bc2c28161084e 0x1fb43a58b4082cf 0x16145c7832b065a 0x904300432b8cde))) (q (q (w 0xcac33281b5047e 0x109c0fb816702d6 0x59e337858502c2 0x2b1c0c382191555) (w 0x12c04e850e8483 0x3ac54982770866 0x62c0158c2c84ef 0x16144d8803d06da)) (q (w 0x10ec0b081670cde 0x187c0fa8b768317 0x19940c5800e8657 0x16140b081670656) (w 0x244025418b8cde 0x2743fd442780c6 0x2d0204ec0eb0096 0x109c04e82791246)))) (q (q (q (w 0x10cc2d5409d81d6 0x2745c78a950be6 0xb5461c818b1356 0x5840b3832b0cca) (w 0x2a8a04ec66f0b0a 0x1ff2285ca950866 0x904213850b04ee 0x2740c580eb1356)) (q (w 0x19bc2c286650656 0x2a4a04ec16102ce 0xf407482fd0c9e 0x7dc1958b770c3a) (w 0x5840b3809d0317 0x3a04ec66f0b0a 0x115c07485070d16 0xc542df883308ba))) (q (q (w 0x16141978b8f030a 0x2b1c1fe41678cde 0x16fc17e802d0052 0x61c10d88328483) (w 0x59c12080e317f2 0x16140b0832f013a 0x11e434d41678cde 0x2aac2df8919041a)) (q (w 0xcbc04e816701d6 0x21cc337858502c2 0x1cc44434167813a 0x1ed43c587c30ec2) (w 0xcbc59e88330baa 0x274337858502c2 0x59e04e887302ce 0x59c3a9809d10e5))))) (q (q (q (q (w 0x10e4286409d82c2 0x204c0918bc082c3 0x1f1c2908773171a 0x27458887b10f3e) (w 0x19bc51785848247 0x48e0918873013a 0x27409187790f8d 0xc8c13e804d13aa)) (q (w 0x1ec4168866f0b0a 0x48e04e81230f3e 0x17d419280e9166d 0x2ac44c28b410a12) (w 0x1d5a0b3c5b3121a 0x1dcc61a86bf0e1a 0x2742fe87c70a42 0x9063cf87b10246))) (q (q (w 0x59c0c385f50729 0x59e19189390316 0x1e420c5c937158d 0xbf403b870d0e26) (w 0x63c49c81670316 0xc8c13e81230d62 0x274168866f0b0a 0x1a6204ec79f0482)) (q (w 0x8741a541238ad6 0x62e331809c82cf 0x1f0c3c889010f79 0xa2a120c7b50f62) (w 0x117c59942778532 0xa843ac43158d42 0x116425844278532 0x1d7a23cc421083e)))) (q (q (q (w 0x12c63ce878f0762 0x38c285c63f05f9 0x6ae0d581e08ad7 0x160460184f902ad) (w 0x2ccc22d88030b0e 0x1a7434c890b0666 0xe42d045858d4a 0x301c00745a1806e)) (q (w 0x16862d080e90ff6 0x3a2d5c0e91661 0x86448145c39562 0x170c01e87eb0ed6) (w 0x1fec28388251682 0x62c2c28a2910e6 0x55427c80c68b87 0x1a9409140c785ba))) (q (q (w 0x170e3aa85c285bb 0x1f9a129c25318c1 0x19bc2e1863f8e8e 0x223c00745c38316) (w 0x161c08085088c9f 0x1a6e11a865c8d17 0x62a114c2290ee5 0x59c17b46b18b56)) (q (w 0xf4251868a8d7f 0x1abc2d988790d62 0x1692358c18b0b86 0xbfc17b81dd01c6) (w 0xdc01d823d143a 0xbc0b381e68b4b 0x24ac488850901c6 0x79e12b85b30b4a)))))) (q (q (q (q (q (w 0x79a2d2c61f10e5 0x16cc43c801f165e 0x170c358818b0d5e 0x86c5a0860483cf) (w 0x2dd4495891103ba 0x199459781e7146a 0x1abc2d98879003e 0x1ac412b80370316)) (q (w 0x1fec32741e78b86 0x7840f181a5030a 0x1ac412b81e705aa 0x1abc2d98879003e) (w 0x6220d2c18b0b86 0x14c45f841e78436 0x19942d98879034a 0x6962e1818b0d5e))) (q (q (w 0x18b601c85a10c59 0x16021e0c3f10781 0x225227cc68b09f2 0x1dcc3b08313084e) (w 0x1994258878b0ef6 0x62c2e18b2f034a 0xff610d83fc834b 0xf2213c6af09f1)) (q (w 0x2f6c21384a30b56 0x59a213c18b0b86 0x38c17f416781c6 0x280c35f44b19242) (w 0x7d425885cc89f3 0x12c60c58b2f10e6 0x2fe2327c1f50c01 0xbdc07180eb158e)))) (q (q (q (w 0xcac439468b85f2 0x170c0d28427165e 0x310c32a41a58316 0x2f6c2d0803d0946) (w 0x223c21583c08657 0x197432a825f0c0a 0x26c473803d0946 0x19945ed87fb0656)) (q (w 0x62c59786af100a 0x97e60e8c508137 0xfc40a98485005d 0xbd4062888f0b0e) (w 0x21ca0a9c4a30d5e 0x2cbc0d2809b04be 0x21ca04dc5c30316 0x2f6c316803d0c3a))) (q (q (w 0x170c0c58b2f0136 0x16942e184b10137 0x170c0c58b2f0136 0x19741c185868137) (w 0x310c0a984a30a8e 0xf45ed88730c3a 0x1abc04d836306c2 0x6942e1818b165e)) (q (w 0x26e0c5866f0c7e 0x276a0a9c5490b41 0x1a741998b33094a 0x16120d2c4f50d4a) (w 0x2f6c3ff425f97b6 0xbd60c585b710f2 0xbd4195cb8d0f8d 0x199404d818b04be))))) (q (q (q (q (w 0x62c2a38ab084bf 0x301c0b38a9685eb 0x1fec17a800f11da 0x54c01e85470872) (w 0x62c04d825f034a 0xf7c3388bcc82cf 0x59c43942f5893e 0x62c04d825f034a)) (q (w 0x17544f3877282cf 0x26c352869911fa 0x15fc550425f8316 0x6c43c82df153a) (w 0xcac1c1c4f50b6e 0x199404d818b04be 0x59e0b380370076 0x1dcc3ab83130539))) (q (q (w 0x1e7c3bd878b0f8e 0x59c0c5809b034a 0xec1c141678cca 0x6c16f86b706da) (w 0x1fdc3ab41a589ea 0x97e3d3877b0ee6 0x19940b3829d869a 0x2ccc17888088707)) (q (w 0xcac352869d0d32 0x59c3328383034a 0x1e9a0b3c09b0316 0x117420c83c7099e) (w 0x2d044128c010a62 0x30b401684a50866 0x21cc0c584f50b6e 0x16dc16a867d0d4a)))) (q (q (q (w 0x59c0c5809b09ea 0xcae2a48b40834b 0xe0e3dd8bc706da 0x181a1e0c5ab06d9) (w 0x76c2e981850866 0x90c11a823f0476 0x69443983830782 0x199416a867d0d4a)) (q (w 0x62c04d84f50b6e 0x51400741a582ce 0x8d62198aa3187e 0x3c558864f17b5) (w 0x1d8444386091296 0x8d42ea87c30f16 0x2a4c43984331546 0x59c0c5868b065e))) (w 0x1a5834a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,224854557343762),(9,4464440851152175808532),(19,224855228514332),(26,222656339492894),(34,136355080093915),(36,117659959255191),(40,210472778704242210344397905941),(51,846776246754574421),(58,138552693702740),(59,116558635663509),(77,9187514497032538194120),(78,9187514499781652824276),(84,117268461085989215634923542),(98,129758010237125),(99,9187491964736656031892),(102,918833841128644764),(104,846776247090651289),(112,382843905034723349),(115,589330793994154389098380648603),(118,9445602263834016809135),(123,292768064398032925),(128,105563922063512),(131,118761551306909),(143,563012082338537525),(145,140754468823227),(162,129758144454851),(163,14462679717496471388184),(169,8670983144968923078815),(173,4543794602070552273357612181078166),(176,129207314800794),(177,123157383282747),(179,5050914272049438183727160855322804),(184,581888342387784778159863308391),(186,959374484850303128),(190,51132995239957),(197,1121522766086627540),(199,9445854468161928601775),(201,9445746397715736666313),(210,5050914272049438183727160855347387),(213,70124486763723117825433736),(215,8707732500335073534116),(216,8523323606392395554974),(222,16926474283279580739584020),(223,8707921651519423094949),(225,19647369110715133164027937),(226,31132496506015176609685545),(232,74961665921339462379929757),(235,436900847075696665),(242,5704810525),(243,130304208838818),(246,71335294173751263377039523),(248,986399382089195682),(249,1058459173606678686),(253,70729171052472615656767642),(258,62129789599789),(265,1080961229026295973),(266,22971509232241996432949276),(273,62129655570479),(274,9335110950575706284185),(276,16711622836),(280,7527140881267734954138),(281,574473698252265855907775398024),(283,9187564045975026213039),(284,102266125508775),(288,1080992568866242760),(290,1053968768857079921),(297,77378779596215884843425952),(300,544969643463712790),(303,963870387896254526),(305,633898146676441610717519790248),(306,72846340844380046826700936),(315,292768064330965014),(319,1121524412467937428),(327,37480685337168473634545692),(334,963875335833026712),(340,37480242601799905119141916),(342,60480052453443),(343,29319587396442198966075417),(347,58337459986447837324140680),(354,869295345141883030),(365,9445854480807251943593),(366,1139547610694820027),(368,633900564306647844700418277528),(373,13624737989),(378,589327468857800593664715899038),(388,4612122903329330618393),(389,113262651236539),(390,265743167897444377),(394,9335115465171859439803),(396,68723235266605),(398,22971952030670855738851356),(399,307042075517297752907060707356),(400,37479504587904174864564252),(405,8670983144968721629343),(410,112163139592373),(411,106115020071065),(414,1153060607526346945),(418,1135012671898730676),(419,14228742341),(420,76171108344352201986490524),(430,14905252970223303507998),(442,436899746557730841),(449,39881627104115277982112060793475784886),(458,71335294313369449834848418),(462,581898015085757913135205277858),(463,1035945575865442501),(464,119860593516741),(481,1053934678895525941),(482,128107333427397),(484,51682885574723),(487,60480052387913),(502,1040449724778561682),(507,22065515956404611486760980),(510,5050906838968482759243235243294866),(511,2292152473993411475381072894853144),(520,2292167324437589231088908049285138),(522,986394981894955163),(523,58337681405931763935813792),(530,139103993036956),(532,932357836096700611),(535,8486488679886291034311),(539,932356736383549611),(542,119860459299015),(543,959354142140342419),(548,5704917069),(552,878300893853974677),(563,139103925936309),(570,8560293671679284551816),(572,594281344819634416248291901576),(574,9445818460806728736944),(575,71637525768281903221612716),(584,436900847008981065),(589,55617340003330373889319048),(606,4021804585967403048980),(618,423386198426705945),(619,117111478845593),(636,623993417288584847418440712362),(645,103366643802266),(650,1008926177526521949),(652,50033483948100),(655,8670956106328527184019),(660,486435492557193234),(661,29017651170518961221894172),(663,37480131907821365444837404),(672,5132063720527615264424618364510357),(677,123710025162926),(678,62129588052009),(681,123160269373654),(682,123160269340847),(693,986391685037940893),(697,557140422709347577403647787169),(700,64080005230593712703373458),(714,59378191736873),(720,8670969634170040967327),(724,8892389116999288537254),(725,123709756498079),(734,6862999479090766323732),(735,8633923006041897058458),(743,9335137999664885350570),(750,490939092386095124),(751,7181344845),(756,68010047270111171422224520),(757,2039862),(758,562985691307679776),(765,1153060607526346933),(766,16980517057),(767,138554573168874),(768,1071985916682657962),(780,4095654622004349616158),(787,131957436268774),(788,112161730027669),(794,118761551651016),(799,616563661100768457226974609528),(802,10625756950164750401559),(803,846777897162866773),(807,1071985916682657967),(808,16108044485),(813,117111478526105),(828,139101912670389),(829,8560118005450527793189),(831,131957100576981),(839,22971952030670855738851349),(841,918840439003750548),(845,77380144857964063808282799),(859,7969853728537095381128),(862,213859441066002),(864,216058464321554),(865,33852727075010494205329436),(866,218257487577106),(867,139100771754020),(868,224855362748446),(869,959377234703319195),(871,3252489),(872,213310356422684),(873,216059135492124),(874,217708402933788),(875,220457316237342),(876,222656205258780),(877,1819522426292879418),(878,213860246470686),(879,2878034374362090684444),(880,217708537167902),(881,3431477241615481241653),(882,1751968431882321978),(883,869297544769216676),(884,2367765),(885,3252501),(886,3186967),(887,3186971),(889,9298240007367009075354),(891,3219749),(892,76473265913203121821540508),(893,414377899593211941),(894,3186983),(899,391843406902771737),(901,106663836426386),(902,1121528811856863385),(903,14314961658515886014504),(904,1139516821147672730),(906,3252549),(907,11252892229117799866434),(909,3187015),(910,101167216762901),(911,3252551),(914,9187564039927511056585),(917,191869879681052),(918,14228717637),(919,136904298897604),(920,128650444660839),(922,116558433845301),(923,382836208453361689),(924,3219821),(925,131957436235935),(926,37480832969676653955743772),(927,463906499706937385),(928,7248076835),(929,130857655943341),(930,1058466322244468931),(932,1523837),(933,8855513642150397731030),(934,126456052383814),(935,74961665921339462379929781),(936,1035932929870848162),(942,391848905669009433),(945,7121285486198660472982),(946,864790095776915513),(948,72544183289049822015160372),(949,1062978717293699247),(950,37783396411918896882688021),(952,1085497268340482223),(954,1116998272918429749),(958,140754468421813),(959,16913350842),(961,113811936993429),(964,126451219882057),(971,102265051635863),(972,7121298999197035692195),(973,117111478722713),(976,119861129748566),(980,1080966173539663932),(996,122608030015637),(997,864791196093849657),(998,959377234703327385),(999,1071986469458452675),(1000,215509513912350),(1001,2877989338365145890834),(1002,31132717844420014532444178),(1003,986402131136774339),(1004,869299194237984922),(1005,139104127639708),(1006,1067459227311104173),(1007,111063829340231),(1008,1351788),(1009,3136257270044453732370),(1010,2804202360970796040210),(1012,62129588461606),(1014,1071985916615409820),(1015,1139541013624758459),(1016,129758144454863),(1017,544992183921860649),(1018,6174711881),(1020,869298094726176922),(1021,122060489056403),(1022,986391685037809818),(1024,31133308234818611608739879),(1025,140754468577483),(1026,1121523865665151129),(1027,60480052191273),(1029,130305752391836),(1030,1085496718316355754),(1031,1071985917487964323),(1032,5704851492),(1034,56630956449871),(1035,72846303896839356083912840),(1036,6912925775),(1037,139101912703165),(1038,118761551667395),(1039,1121528813467713737),(1040,1139515171880214682),(1041,8389533732),(1042,129207717552335),(1043,1004408282839171246),(1044,118761551667401),(1045,139104396091548),(1046,113262516822174),(1047,140754468479157),(1048,986392784549527699),(1049,139104060137653),(1050,508960090515644448),(1051,60480052453449),(1052,91813382127671),(1053,70124486727690471777525896),(1054,1139516820946329748),(1055,68010047216050380687458440),(1056,136903760986196),(1057,7248453705),(1058,1062978718233215141),(1059,56631157776457),(1060,544971292999589924),(1061,140754468430005),(1062,292766415063523360),(1063,46733808017433),(1064,98966449619093),(1065,3578961115065449054239),(1066,391848905400557599),(1067,382836758209077268),(1068,508967238280945737),(1069,391843957598109721),(1070,292764765124861984),(1071,47833453879321),(1072,29319329160039565072105505),(1073,292764765661667348),(1074,292763114783580182),(1075,7584178244),(1076,139104932995308),(1077,5050916748534385542205343203401909),(1078,5704851476),(1079,7248453709),(1080,292766415130648598),(1081,2064618),(1082,16980082797),(1083,185272809914396),(1084,9445854489604955381913),(1085,16926990801120843861770260),(1086,8389238857),(1087,508966138030923824),(1088,16980475965),(1089,16040648807),(1090,60480052191279),(1091,508967238280683561),(1092,51682885427225),(1093,436900847075991577),(1094,30789882683412),(1096,13355434071),(1097,60480052191267),(1099,508960090515800137),(1100,1941572),(1101,7248191529),(1102,972894621258915881),(1103,62129588461638),(1104,74962256302719313584382120),(1106,463901551636062230),(1107,10134208599),(1109,130304745840788),(1110,8389533764),(1111,7584178212),(1112,1613932),(1113,7600900822769125843102),(1114,53332421566486),(1115,140754468831293),(1116,24483441382610166218039332),(1117,4169428084752130842692),(1118,46734613487686),(1119,58337681405927365620793497),(1120,68727060734025),(1121,508966136890007593),(1123,35737886433325),(1124,9445854489604955480217),(1125,128656686538949),(1126,58830784749615),(1127,7084401006900703273116),(1128,292766415130648614),(1129,923343489412317364),(1130,51682885640271),(1131,53332153065504),(1132,140754468716763),(1133,128657827389637),(1134,131957302050973),(1135,2679089),(1136,167680758104094),(1137,23576414886428377191088158),(1138,7969898772228406386757),(1140,8560118009301034123301),(1141,90713736282165),(1142,1058450378654703779),(1143,8302034751047589240992),(1144,91812979466262),(1145,9187383865151929393302),(1146,968384984049549507),(1147,60755311598650549368701076),(1148,12080996517),(1149,116560313409685),(1150,1153058407294771353),(1151,103913848504373),(1152,508965588677959753),(1154,30790016966703),(1155,8670956114574864375954),(1156,22971951976621062603735068),(1157,140754468479163),(1159,108307264643142),(1161,1117024664621342920),(1162,562980743303897113),(1163,61026653888559),(1164,8744810636617775857818),(1165,113262516986039),(1166,1153060608599883932),(1167,30789882748973),(1168,132507057873052),(1169,122608164495519),(1170,17780513771999090816281201862995329052),(1171,65289410679062857581273236),(1172,1062978720179642575),(1174,65289632134584929007206536),(1175,71335294313361752313847966),(1176,65289410679062857581273238),(1177,9298082356639026282652),(1178,3578961118364319522841),(1180,1121502422638174372),(1181,508965588677877833),(1183,1058467972921122978),(1184,1085498367852232860),(1185,8892402629444485013660),(1186,131403384914083),(1187,959372835851509917),(1188,34155733437280435375947804),(1189,1071985916682657955),(1190,4611978784842518552624),(1191,123159933796447),(1192,53332421550100),(1193,6510256205),(1194,14462756321575989264414),(1195,22971951954095916701679640),(1196,17181941828),(1197,140754468823233),(1198,1785915),(1199,7181017129),(1200,140754467766336),(1201,25390246315180194898550802),(1202,4169450602749328105513),(1203,4169428067158132719663),(1204,2679109),(1205,118211795779737),(1206,178675874381854),(1207,292766415130632212),(1208,18777536195744098765383849909132951572),(1210,1769967986112372780),(1211,62129789739085),(1212,382841706212925469),(1213,382838407678042141),(1214,3578961117264740810783),(1215,3578961116714783645727),(1216,8781713157804248031390),(1217,50583239565331),(1219,563009333223759925),(1220,105565330595899),(1221,3578961118364252413977),(1222,8744621485983115149468),(1223,3136257273894019702805),(1224,7181082669),(1225,7583735853),(1226,70125113998057619821199513),(1227,17181941821),(1228,3136239257294674796552),(1229,7449796687),(1230,76473450290566917829034137),(1231,51682885148691),(1232,14462684255184784711726),(1233,283757564930498568),(1234,4464548950739855573017),(1235,1008921229322182856),(1236,1139516820879220884),(1238,53332622811168),(1239,23576414872910430543773720),(1240,14698496159),(1241,986399381149384853),(1242,118211795820740),(1243,508960090515644445),(1244,50583239565341),(1245,53332018634781),(1246,1053954476615459010),(1247,103907607355412),(1248,118211795427476),(1249,7121258459103539544200),(1250,436900845263757333),(1251,139104395993276),(1252,4464548950739855515677),(1253,9187564039927510933697),(1254,14497259628),(1255,270246767524782099),(1256,30790016950294),(1257,1765463285496799278),(1259,869297544567750809),(1260,28714792440736857998065692),(1261,77379554463061318086918296),(1262,14351918205854852505622),(1263,104466155413658),(1264,71637525768281353465749659),(1265,76169411041232688092774554),(1266,1067456478330593434),(1268,8634080649623994278074),(1269,963148483982941124279658594329),(1270,120410080764061),(1271,9445854494552757969056),(1272,463918595274367001),(1273,72846340934460285912662152),(1274,1153060606049755323),(1275,140754468511931),(1276,9445872513348911407301),(1277,140754468577477),(1278,1917019),(1279,31133049908326391303356434),(1280,75264524574546076341141640),(1282,959370087072440473),(1283,1769976782473830453),(1284,123709488275604),(1285,16107151469),(1286,3136257265096450080786),(1287,25692219556208013668950034),(1288,4612122914324044095509),(1289,436899746759057433),(1290,1139543212849717450),(1291,3800281511003091705892),(1292,1080994217730908366),(1293,1153058409375531061),(1294,131405465313438),(1295,4169401060405856100425),(1296,18777536133840749202593023269078810652),(1297,382841706615603229),(1298,5704523805),(1299,1139516821349032106),(1301,3800421123141765767193),(1302,51682885427231),(1303,139104932602043),(1304,436899197472923673),(1305,579413671530262612657850040474),(1306,1076465876877099166),(1307,1058450378587496602),(1308,292764765661798420),(1309,968391031027835033),(1310,4706088545755149215797724698706072),(1311,382835107129638931),(1312,292768064398008357),(1313,59929088598084),(1314,696397),(1315,1139513522209980564),(1316,831929559901820997195992203296),(1317,292766964886396967),(1318,270246767524896803),(1320,106115557138557),(1321,1085497268340744399),(1322,68725986992196),(1324,41377110003993686361746171522268536984),(1325,50033617788953),(1326,53332421566534),(1327,463924094040727625),(1328,1062978720179380399),(1329,139104396091578),(1330,1121528812863496361),(1331,3209985700643312181268),(1332,30789882634260),(1333,2804202359321729925138),(1334,544968543952085028),(1335,139103993340097),(1337,5839118358),(1341,117111143178397),(1342,130305551278274),(1344,51682885541955),(1345,34155032438498081972142108),(1346,851279295821291666),(1347,436900846606229533),(1348,292768064330965030),(1349,8043739782374401204373),(1350,140754468823221),(1351,140754468872379),(1353,112162871140533),(1354,918837140670292132),(1355,1062978718233223331),(1357,77380144857966264442167465),(1358,574473699433001613256558190728),(1359,118761551470745),(1360,534854781291855223646099546248),(1361,120410080764051),(1362,33852911673072115048087580),(1363,562985691307745300),(1366,76468727554745440043253816),(1367,490928097672495149),(1368,129207516225731),(1369,62129655504975),(1370,3542202753600092225566),(1372,959374476796428341),(1373,140754468872427),(1375,70124486750212318741995656),(1376,1139543212647997621),(1377,1747458785142210588),(1378,959372836119945369),(1379,11476992165),(1381,139104060186805),(1382,14295400556),(1383,139104060186811),(1384,486424497642381344),(1385,959374485453471797),(1388,50583239368729),(1389,752701396206807393104721936416),(1390,68727060471849),(1391,7859218298442515480729),(1394,1071986469458370723),(1395,959366237774971033),(1396,810737553594581141),(1397,103366442524693),(1399,72845197051658138817970329),(1401,70125667485961969869537416),(1402,4706088545755149233812123208401032),(1403,65289410679062857111486612),(1404,131956429430987),(1407,70126220762172394527023240),(1408,123159329726664),(1409,9445746390017477181599),(1410,88255385108873683681992741),(1412,8080592741425252499626),(1413,14698406047),(1414,864779649745617045),(1415,8670983144969795371167),(1416,139104932946113),(1417,860289794953273506),(1418,8707921659766498492578),(1419,1785981),(1420,2064602),(1421,1013427027838517396),(1422,954871434978828435),(1424,1139541563380416668),(1427,292766964684890131),(1428,103915929772194),(1429,3758530605),(1430,132507192090782),(1431,139104395993275),(1433,139101912670395),(1434,112163139592379),(1436,139104395993269),(1438,1121499673456353443),(1439,1139539911093215405),(1440,1058467972921122988),(1441,9335137971623916118169),(1442,72846488553457668425375913),(1443,8191327264457946112150),(1444,123709353566356),(1445,963885232645791938),(1446,2878016359963312766985),(1447,864795043109781656),(1448,16040845503),(1451,179775251775516),(1452,123149664657433),(1454,1157548814259364036),(1455,1000289404063883448084546781216),(1456,117111143178387),(1457,70125519893996081396629640),(1458,6936804533563641110676),(1459,118211795656857),(1460,8560212598639050645640),(1461,128657558904986),(1462,58830784684070),(1463,58830784684073),(1465,1765453939111059511),(1467,72846562340426815028764842),(1468,8892402629446632571036),(1470,968384434159239314),(1471,139104060276923),(1472,64080005230591513344573586),(1473,9335169525961855860923),(1474,2064443),(1475,123159530414148),(1476,1917053),(1477,126458200129630),(1478,131953476305021),(1483,16108044356),(1484,869298094457921700),(1485,918840439138066596),(1486,139104060276929),(1487,534854176828936405283429826696),(1488,1917114),(1489,123709488275652),(1490,860290344910356643),(1491,824258248618221716),(1492,100067638714425),(1493,15052921508301967499330),(1494,918840439003709588),(1495,1080992568866160840),(1497,2064570),(1499,846777347407683748),(1500,105565196853305),(1502,824258248953856148),(1503,64080005239605309669081234),(1505,98966247800917),(1506,123157786034344),(1508,118761551274137),(1511,1121502422705283220),(1512,122060489162949),(1515,120410080755861),(1516,7859231816388424515733),(1517,123710025195694),(1518,1085497268340605086),(1519,846777897163530409),(1520,83569192656951),(1522,120410080534679),(1523,105565600006207),(1524,129758144315567),(1525,106663500767381),(1526,9335169525961855860940),(1527,100065759445079),(1528,117659959230558),(1529,869298094323605668),(1530,123709353795737),(1531,123709756727498),(1533,1035933479895220392),(1535,986407079945781434),(1537,1013430326239125663),(1538,959372836052836505),(1539,1058450378587398298),(1541,977384485380456601),(1543,684603774048215095),(1544,842268249215500451),(1545,123709353959620),(1547,139104396075233),(1548,8892389113150192591044),(1549,8670956115124821655739),(1552,14315177848892333588552),(1553,139104060276917),(1554,60480052404303),(1555,1139540451855343636),(1556,4766908536257466244004935591395360),(1557,8892389109851255054537),(1558,8670956115124821647541),(1560,97926459768530172717367365),(1563,140754468569269),(1567,8707921669113622519971),(1570,1071985918628880557),(1571,9740241199025571037208),(1574,842274297536159913),(1575,61028600242249),(1576,8670956115125022998715),(1577,8670956115125022974135),(1580,4464404833902310891568),(1581,5704802333),(1583,954852741670437013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28d41b6823b0ba5 0xff211ac4331806 0x2a4c30380290a3e 0x62c16e8383046a) (w 0x21cc352884a846b 0x59c33281a5046a 0x187c32e41678316 0x6962d881d5007a)) (q (w 0x8d617080bf13dd 0x207c2a38a9d034a 0x1abc33e84ab02a6 0x26c27a81670b62) (w 0x1a6c1b641a58316 0x207c2a48383946a 0x1abc33284ab034a 0x62c04d81670b62))) (q (q (w 0x197c11e84f8834b 0x16c40ea803d0cba 0x151c2a48a9d046a 0x19f459784ab103e) (w 0x13d40b385b10d5e 0x6960d2818b0136 0xe0c2a481210b11 0x21ac2a3872483ab)) (q (w 0x12ac33281d5034a 0x13d40b386af0b62 0x31420b3c18b0136 0x59c27a86b30326) (w 0x2fc20d2c18b0136 0x27c17f88fb018e 0x151c01e81f51062 0x19940a981a50a62)))) (q (q (q (w 0xf2063c1670316 0x1e640d7800f05ea 0x3a407188f9005e 0x64c59a850905ee) (w 0x31c2ff86270ff6 0x1acc04d84f5145e 0xba0a9c1670316 0x15dc59a82530ad6)) (q (w 0x201451e4193894a 0x69635984f505b6 0x117c2c5842f0ae5 0x31433b80ed166a) (w 0x152401e8193034a 0x31c2ff81530a8e 0x26c27a82db145e 0x3160c581670d66))) (q (q (w 0xf42a3849f0b01 0x3141b18361018f 0x59c359809b09ea 0x1dc17e40c58316) (w 0xe5c13e8ac702aa 0xc8c168818f0426 0x13d416d80c51272 0x62c0b386b30136)) (q (w 0x29642a389ca818b 0x59c062870d0b62 0x19bc31f818b0136 0x1f5a04dc6630316) (w 0x198404d40c587d6 0x54e0f582fc81db 0x59e21c8623101d 0x720c9c02b1265))))) (q (q (q (q (w 0x7ec17f40bf817e 0x6be4018aa2834b 0x13220eac6250ba5 0x17ec34e89f9150a) (w 0x8d64fc84c083f7 0x174a11ec2d51899 0x41c0ac425385d6 0x5661cf8478820f)) (q (w 0x1d9a083c1071541 0xbd6126887f1136 0xf21c1c14b117d 0x175c31b40c5818a) (w 0xfc63b282708783 0x96c1c681cb043d 0x1efc49d87b28397 0x87e3c687a30f72))) (q (q (w 0x87c3e582710ed1 0x87e485869d0602 0x1a742fd88dd1319 0x86c32c43fd8d32) (w 0x1a8220cc25d03c6 0x78a213c2f31016 0x1322215c25d030a 0x5d4284442f85d6)) (q (w 0x12c61d3874e890b 0x21415589d113d5 0x37449080e689f3 0x2ac428385090866) (w 0x147e5e8848481cf 0xef422b86cb0a19 0x18e41008b048ad7 0x1dfa2b9c60b0fd2)))) (q (q (q (w 0xf8c1d245778d42 0x113422385668aff 0x15ac10e86028b0b 0x15ae2fd86990d3a) (w 0x16260a182a314cd 0x24c22d2c4d70909 0xb8c0ed45c385b2 0x182e00d81dc8c0b)) (q (w 0xe3e1c980b5071d 0xe4e3db86870f01 0x18e41ed824b16ad 0x25dc2eb83ad091e) (w 0x2404543889f0782 0x1b4c18283788c3b 0x7fc176461f9506 0x20020ffc30506f2))) (q (q (w 0x2d8a176c3d707b2 0x26ec492430595f2 0x18b629d8a2c8c4f 0x12ec0b6804d148d) (w 0x164231fc3b11022 0x14e4267465f9482 0x1af40458a728cdf 0x112454146718dba)) (q (w 0x15ca224c6390c6e 0x1bdc2eb88af140e 0x1fa4316819f0fa2 0xd5414445739032) (w 0xf64337468b833e 0x19c404589d08cdf 0x19c636a86d10d8a 0x221234dc165036d)))))) (q (q (q (q (q (w 0x263c25b46b18c26 0x19bc31686de8d7f 0xa7c59589bb12a6 0x1b2e0708270853f) (w 0x290a381c979051d 0x1dd413a444f889e 0xbd43b047138ee6 0xbd40bc875a85eb)) (q (w 0x5ac0d487b10ee6 0x314007871302da 0xbcc42884e10aaa 0x200c4d8850d1546) (w 0x17541808b33009a 0x2e0c34e84c10992 0x1aec2b585fb13ee 0x2b4c3b740c58f8e))) (q (q (w 0xa942fd89f70d3a 0x1efc3e087870eee 0x2d72062c6bb018a 0x200c4d942f58ca2) (w 0x13042648b3309da 0xbd42fd89f70d3a 0x1aea062c0c50f8e 0xbd64f483fd0ae2)) (q (w 0x1dca062c0c51741 0x1f2c2c8879f0d96 0x1a741808b970f8a 0x175434e832f0d76) (w 0xff65d086bb0d32 0x1b2e15285d70e05 0x246400785050afd 0x291c197883300c6)))) (q (q (q (w 0x6c45f786cb0ee6 0x1e9c1d388af02da 0x1dec3c58b970e5a 0x1ef429885010f3e) (w 0x15242a385450aba 0x2e843e280c507fa 0x100a062c7c30f8e 0x138442840118022)) (q (w 0x200c026850d043e 0x27dc59984c10992 0xbd42fd856b0d3a 0x15cc3d341b18d76) (w 0x1ed43cf87bd0f62 0x2e5c398861c843f 0x1e7c3de878b0f62 0x87c26585310f6a))) (q (q (w 0x19b20d8c1b10ef6 0x1f0c3e381b10a8a 0x242431e40c5818a 0x2fba0d8c497136e) (w 0x245c0d8879109e2 0x93a0d8c5850ef6 0x18e424b89050e2e 0x26442a681b10782)) (q (w 0x16142eb877b0966 0x2f820d8c8671502 0xdc40d8877300e2 0x6c63d387b10ef6) (w 0x2ea415580710ead 0xe9c26084c90362 0x1b7a0d8c77b10ce 0x4fc09c860d0402))))) (q (q (q (q (w 0x1d5c2b683c10c7a 0x1e442708497075e 0x16441d389b50982 0x88410fc5d710ce) (w 0xbd62a8854f007a 0x14c43de87b10362 0x1f8a1fec7c3018a 0x275c5d044039376)) (q (w 0x5b404584030ee6 0x2e5c45784d117de 0x1ef43d8879f0f4e 0x1f0c33385310ef6) (w 0xcf21fec0c507fa 0x38442b433d8d5a 0x2e5c2eb88af051e 0x1ef43cf8ba90ee6))) (q (q (w 0x1ab4417855d0a02 0xa3e3e180c5067a 0xf641eb88010b39 0xbd439887a70b36) (w 0x1ed43bd87bd0f62 0xe9c4da42f58a62 0xbd43e144038b1e 0x93c46f83da85eb)) (q (w 0x2e5c31c83ad0402 0x22bc1e0848f0446 0x175c1fa859b0ae6 0x9043cf8731100e) (w 0x1ed43bd87bd0f62 0xff43e182f506e2 0x1f143e380c5051e 0x17642ed852e818b)))) (q (q (q (w 0x225c31b856d01f2 0x4441454241892e 0x18b43d341138226 0x2141fb84d4851f) (w 0x136c02687570f4e 0x1304264879109da 0x2e5c15283a71826 0x183c31c42f58f16)) (q (w 0x4dc09e8ab51506 0xebc3ab87a714ce 0x1e4427684db009a 0x2acc60984c10992) (w 0x2e5c15285d7074e 0xbd42ae85010f16 0x1aec3e1877b0f7a 0x183c10f81b085eb))) (q (q (w 0x1ec425985010482 0x6c210fc7bd067a 0xcf410f8791136a 0x1ef406288d905ea) (w 0x1c3a0d8cb97074e 0x14ec3b986dd1136 0x199c3d887a70e9e 0x1cc430782010f6a)) (q (w 0x1e4424b83c10c7a 0x175c55988af0f62 0x7045a6421f8f7a 0x158c1e0863d0c1e) (w 0xaac0428a67014e 0x13c43d387570a76 0x2acc10f83f5136a 0x1304264804d0362))))))) (q (q (q (q (q (q (w 0x175c4578b97074e 0xcf41b887bd0f62 0x1dec06288d905ea 0x6c62ea8b9c818b) (w 0x31643980c50f85 0xd429c83d3099d 0x68c37f87010d82 0x1cc10d802e8347)) (q (w 0x97a10fc27d152a 0x1dec3c284cb069e 0x131402680a48483 0x132c151809d09de) (w 0x50c2ae877b010a 0x48c062409d8f16 0x2a343de42f58d1a 0x1e7c02d85730ee6))) (q (q (w 0x1f1435d8a6705ea 0x1ed43bd82a3013a 0x1f0c3c581430aba 0xbd616a8228813b) (w 0xcf63d3894f108d 0x13c139434f8aba 0x29443e343c1856a 0xfde16c883d04fa)) (q (w 0x27c0c081a703bd 0x22bc1c941a7801e 0x2d9401741df8f7a 0x53c22c8393866a) (w 0x6c4938421083e 0x20b41c643fd85b2 0xec01b825503c2 0xe3414981b689ab)))) (q (q (q (w 0x1eaa149c4d503c2 0xfda282c5150a22 0xb6441e40af815e 0x15ae28a87a88a9b) (w 0x1e943d788b50f55 0x127420e456b8ad6 0x7822ecc3e70ae7 0xba2edc1ad04aa)) (q (w 0x116420bc335082e 0xf8c0368421083e 0x4ac0a5800f124e 0x6c57f80af0122) (w 0x27a2fdc5af05b2 0xff403186690cce 0x176c2fd803d07ce 0x2bc16c801b0b5e))) (q (q (w 0xbc12d829287fb 0xa4e5f583b7066a 0xf40d383e515e5 0x69e00681811076) (w 0xf404f82550355 0xa4c20f83df07c2 0x1b405681a717d6 0xb6400d807100c6)) (q (w 0x27e1fb83fd015e 0x116c17c88450aed 0x61413c83a3005e 0x2fac1498233083e) (w 0xe454e81250256 0x25c1fe80950036 0x27c0a5892700da 0x2bd2092c0af05b2))))) (q (q (q (q (w 0x52c56f8125001a 0x6c04f8039012e 0x2e0204fc3fd015e 0x1d2092c1810672) (w 0x69e09282f90976 0x69c18083230ad5 0x1ec1d3834717ca 0x69e092812b0092)) (q (w 0x1e520d5c5050971 0x6ac149c793116a 0x2be45f283478f62 0x49447781a70836) (w 0x105c09685b500f6 0x2b2c1a341a78256 0x129422d845317ca 0x69c5f583b70836))) (q (q (w 0x4ac20b804d00f6 0xd1e3ed8ba0834f 0x6ac03a45059042 0x117c28287b10fb2) (w 0x4b4024858317ca 0x1e9a03ac12b082e 0xe8c03a450589a6 0x69c203840b07e6)) (q (w 0x52c493804d00da 0xb6400d80390122 0x1d604f83fd015e 0x69e3d3894f09a1) (w 0x145452a88e50add 0x134c45a83c70f56 0x101c3d087a4880f 0xa4e3d882930f62)))) (q (q (q (w 0x4cc0aa80ad107a 0xb6400d80751542 0x16dc02280af00f6 0x1d63cd83fd013e) (w 0x26a409981550525 0x1ec16c801b124e 0x27c2db8045015e 0x101e03a879b07fa)) (q (w 0x16dc022807b034d 0x14120d3c3fd013e 0x2bc03d841b078e 0xd9420b440b8036) (w 0xd9624f84a5007a 0xe9c269c4bb0f3d 0x69c1b2840b0a0b 0x101c026806d015a))) (q (q (w 0xb6403a80950f36 0xff40228b1880eb 0x110204ac09f0b6e 0xf141d2845308e2) (w 0xd960a78926834f 0x24b21e2c2d900da 0x7dc017800f076e 0xf9419182fd03de)) (q (w 0x23d21f2c03d06de 0xbc00783b70862 0x8fc0ec89c30302 0xb6400d83e504aa) (w 0x2bc1e280ef0132 0xff404f85b7008a 0x25e03a80970126 0xedc04b81a70835)))))) (q (q (q (q (q (w 0x6140e9802f071a 0xf8441e827b015a 0x25419c8125001e 0x1d43cd8093078a) (w 0xff404f85b7008a 0x1d616c801b015e 0x16d424e8a190d41 0x24e1db841f0836)) (q (w 0x20fc0498579005d 0xf14092800f0672 0x1d4064806300e2 0x19b2049c01b05b2) (w 0xf8c19c838f0d4e 0xf4162825507c2 0x494007814b07be 0x3240318071078a))) (q (q (w 0x1d42e1801b05b2 0xd8448e8ba0812b 0xf419c8095070a 0x3c2e1814b07be) (w 0x18c03883c5024a 0x1d400d82d90192 0x2da406640938126 0x198c2ab80450466)) (q (w 0x3401e82c50cce 0x18c00740958ab2 0x6c16c80750192 0x60415b803c812f) (w 0xf1404a80968133 0x170c0a58099107e 0x2df400d82d900ea 0x18c41f85590132)))) (q (q (q (w 0x52c00d82d90192 0x1e7204ac0750b86 0x25e0d585690a2a 0x16bc2db80450f62) (w 0x20fc298809508ea 0xb640648071009a 0x1d42e181330036 0x133452e40958126)) (q (w 0x25c0d587930f2a 0x20fc04bc2930f62 0xb640648071009a 0x1d42e181330036) (w 0x96c4ca409f8126 0x127401780ad830a 0x6c2d783e70842 0x2da401740af878a))) (q (q (w 0x594007818507be 0x18c1e281e1132a 0x324038818b008a 0x1d400d883f05b2) (w 0x141421140cd815e 0x33412d802f093a 0x20fc04f818b008a 0x324038804d078a)) (q (w 0x2bc00d82d900ea 0x27e04a8075168e 0x25a057cb7d09b1 0x20fc00783a30a0e) (w 0x24c0998071009a 0x52c04f8099015e 0x32403180950b86 0x33603a801b05b2))))) (q (q (q (q (w 0x11e422c842b005d 0xf20b2ca9d083e 0x6c16c85af0bb6 0x27c03a85c30296) (w 0x62c0228164834f 0x2bc06681a7012e 0x24c04a809f0132 0x1c403181330296)) (q (w 0x20fc1e285c3009a 0x1d416c801b0192 0x2561db800e8127 0xbc00d84a7083a) (w 0x25e16c801b0856 0x12e404cc5210f8d 0xe0a04fc79f0f62 0x13dc04f40af86ce))) (q (q (w 0x23da04fc09309e2 0x1d416c806d029e 0x72405781b6819b 0xf41ef8572815f) (w 0x1341fb4165876e 0x9844ce409f813e 0x5920c5c33905b2 0x2dc38584d5015e)) (q (w 0x27c19c809300c6 0x60416c801b03c2 0x3344ca8185005e 0x2be04f82d9107a) (w 0x72433683670529 0x49400781651816 0x954017854d00c6 0xb6400d80af04b6)))) (q (q (q (w 0x139427884fb00ea 0x27c19c80cd0126 0xd9c214803c815f 0x5965df81d3071a) (w 0xce41b782250b7d 0x3bc60581d3071a 0x2dc016833905b2 0x172a0d3c063024a)) (q (w 0x77c3ed81ab8862 0x5b40e9838d06c6 0x69c13d80390c56 0x11419c82d902ca) (w 0x18c092800f016e 0x5b459081de82cb 0x90c11d836103b2 0x59412a838d047e))) (q (q (w 0x20f419c82d9016e 0x2edc3a8416585b2 0x6144e18125082e 0xe4c0178063016e) (w 0x2bc209840f02ca 0x6c04f83390316 0x24c27884fb05b2 0x16bc056409f819a)) (q (w 0xc142bf40ad813e 0x27c2d784f109ee 0x2bfc00780930036 0x27c16c801b0b5e) (w 0x24c1f1800e8127 0x6c2d78aff012a 0x2b4017809f05b2 0x18c1fb4093819a)))))))) (q (q (q (q (q (q (q (w 0x117432c40938126 0x25625385d90c42 0x18c04b83e30e15 0x25401e814b0186) (w 0x24c1308817132a 0x176c57f80ad005e 0x1d4066809f0b5e 0x622031c2d90036)) (q (w 0xb6440b89950352 0x1d600d806304c2 0x107432185cd10e5 0x169c20484188127) (w 0x30c03c8b1d0126 0x1adc09586ab09e2 0x83410c81cb072e 0x52c03a80290436))) (q (q (w 0x98440b8995007a 0x6c16c85db00c6 0x1e638e84ba80eb 0x1d0410081bb0429) (w 0xf6a049c5910c72 0x145c0eb40958736 0x27e2f28ac2812f 0x2b63a288831889)) (q (w 0x1e12057cbdf005d 0x2ccc17c40b792ba 0x1dcc55387c6819b 0x262414441258f16) (w 0xbdc0938a3482cb 0x3b458c418585fa 0x62e27584c48313 0xb6a0d3c14503e1)))) (q (q (q (w 0x1e7a0dbc6b309ea 0x72602680710972 0x72e54e84750b01 0x78a04cc0990f3d) (w 0x2a743298aef0d36 0xb7c0838039006e 0x74e279801b11fa 0x77e01481ef1641)) (q (w 0x78627a85b113e5 0x68a121c5ad0b51 0x85c13342558116 0x3ec105831e84cf) (w 0x9bc2c8859304e6 0x1e7c28886468417 0xcbc50280ed0f5a 0x1a7435287b105ae))) (q (q (w 0x11743144293865e 0x130215bc4c1098a 0x19d410f845d0ce6 0x87e4258833065e) (w 0x1302162c0730989 0x253c5f742d788ba 0x199407686630f4e 0x212c3528293043e)) (q (w 0xa4e1dc84c0843f 0xb5e01782d70d41 0x1a842fc82450f85 0xa4c0078b3d0b2e) (w 0x131403982d700d6 0xb5e359867c848b 0x3ec4b142db85a2 0x5cc0008a6904de))))) (q (q (q (q (w 0x3ee30586048003 0x1d2216fcb0f0879 0xfbc1d1880d03ea 0xc160d682430cce) (w 0x7e418fcc031631 0xc1401e85f5001a 0x128c25585f10f8e 0x16b432b85c70cba)) (q (w 0xc7c11c43678c36 0x90c3338b4a86df 0x17d42e3836706de 0x17c43e38305007a) (w 0x197425186570956 0x2c621b3c5ad0c36 0x186c2e9836f961e 0xf41b385f10bea))) (q (q (w 0x128c25587c7060a 0x186c32b865d0be2 0x199c3d343058b5a 0xdbe1b785ca86cf) (w 0x30c3ab43838c36 0xa34026807b010a 0x161a1c2c77b024a 0xe360a4832d1246)) (q (w 0xe143d3854b0b0d 0x24843268149071a 0x1f1c4a687850706 0x1dec3c582a5031a) (w 0x2cca0a4c7c5048e 0x195434f823908a6 0x5242f885cd0b96 0x16b430d81cd039e)))) (q (q (q (w 0xc14130825704ba 0x12a432a41498cd2 0xc7c3c241cd8be6 0x172c2f887c70d06) (w 0x7340a4824305be 0xc1412e861b0b5a 0x2d3c08082f88293 0x151c58c410182a2)) (q (w 0x1a0c3c281010b0e 0x128c32a85f10f8e 0xbc0a4803d06da 0x98412e8257039a) (w 0x19a42d6861b060a 0xf44948b188203 0x97430d836f04ae 0x2c620a4c6a90c96))) (q (q (w 0xc4c47541cd904a 0x11fc1f7877301f6 0x7d40ea843d0746 0x73401e81ad0486) (w 0x199c2fa86830f0a 0x1e2c334877b054a 0x186c2d686590d6a 0x1aa43e387c50292)) (q (w 0xcac58c40fb8202 0x17d4341878501f6 0x1f1c2d6861b0cb2 0x3ee08086a90292) (w 0x1e7c396851b096d 0x6b63d683a10982 0x105401e81e9005d 0x39c55889810a12)))))) (q (q (q (q (q (w 0x12ac2e685cb035a 0x15d42bd86490946 0x1aa43e3861b01f6 0x37428640e78202) (w 0x17cc254865881bb 0x186c080814901ce 0x114c2e540e78b5a 0x186c2f9865901f7)) (q (w 0x77416688f88203 0x12b42e6840d102e 0x1964080824308e6 0x526130861b0b5a) (w 0x216a0d6cc510f09 0x269c03a87570556 0x199c2e587a708e2 0x1964334877b0f8a))) (q (q (w 0x634130861b0b5a 0x2e1a0a4c0e70292 0xe9c0e841cd8e5a 0x6b20e6c1cd0b1e) (w 0x29ec12f8683069a 0xd344768784835b 0x42c12f800f0d06 0x90a034c07300d2)) (q (w 0x1314202828d031a 0x2140d683b900d2 0x1dec32d87570556 0x16b413081010cd2) (w 0x265439a40698f4e 0x38c17e877311f2 0x1343a483010d26 0x1e7c04c84b90d2a)))) (q (q (q (w 0x1f1c34087ad00d2 0x7342d682610202 0x5242ea89210cce 0x1ec43e287c70d72) (w 0x19e4068406981ce 0x293412a40d18056 0x1e140b288711496 0x215435083011666)) (q (w 0x1ec40dc80d10ee6 0x1e9c3bd878b054a 0x2f9c12f40d18056 0x1a8401583411666) (w 0x28c43d640d181a2 0x1a841078b790203 0x10720a4c5f10b9a 0x1154229894f1122))) (q (q (w 0x17c42e5802f16f2 0x20e4305418d8f4e 0x9740ef820d17ce 0x5243ab801b031a) (w 0x1ec42d6859701a2 0xa942f8861b0b9a 0x1f1403486ab0f16 0x199c3d386690ef6)) (q (w 0x2445f7414981ce 0xbbc1bf81330262 0x6a411c800f084e 0xfbc01e83010486) (w 0x10b44a785530d42 0x17340178b790862 0x1f14355878b054a 0x199c3d386690ef6))))) (q (q (q (q (w 0x196412e8247168a 0x39c2e581491602 0x1a42f8861b0b5a 0x4c60158b7e8123) (w 0x1e2c3c28be718b1 0x308a098c5f10262 0x4c43b941338056 0x196412380910266)) (q (w 0x16b43e281491602 0x172c35580e70cd2 0x1a603485f10c36 0x114c017866701a1) (w 0x19a42cb87c50b96 0x97432a8a9b01ce 0x186c2d680690cae 0xb4c03688f68123))) (q (q (w 0xc4c0a187730eae 0x4ac090837906fa 0x241c1d040d1869a 0x1e7c278843f0986) (w 0x4940a1876d0eae 0xcb4085837f0ee6 0x36c06882f90602 0x172c2388b01007a)) (q (w 0x195407387b10b9a 0x1e2c1528257048e 0x19a43bd87c51536 0x97401780910f8e) (w 0x186c2d680690cae 0x2443e3874901f6 0x1a42d6861b0caa 0x252c418800e8123)))) (q (q (q (w 0x1dcc1898379069a 0x171c58b843b16ee 0x143430d85f10f8e 0xa9434087ad01c6) (w 0x19a43bd87c50f16 0x24449085f10f8e 0x3ee4f687ac81a3 0xc6448285250d85)) (q (w 0x171c5bb8773130e 0x1eb449080f30c5e 0x186c3e282a50d02 0x17c43e385d50f62) (w 0x1eb407180d10a1a 0x1dec0dc878b0d02 0x1f1c49080e70cd2 0x1eb2068c0910be2))) (q (q (w 0x1f1c34081218a1a 0xbec333829c8263 0x171c580807516ee 0x1eb4071813108fa) (w 0x1f1c49086690d02 0x19742f98b350be2 0x3442d6861b04c2 0x1d24048806901ce)) (q (w 0x1a604885f10f8e 0x1d6349845d0991 0xb344a38335015d 0xf44d88b188123) (w 0xe9400f85db07d6 0xb3450284570afe 0xe942d1809108ba 0x9ec0358181001e))))))) (q (q (q (q (q (q (w 0x117422b82cd04fa 0x2f5c58c40d18122 0xc8c048845700ea 0x2c0c1c8407581a2) (w 0x1d3a068c6ad029a 0x176c01e80d10cc2 0x7c1f583ed0b46 0x604007857f074a)) (q (w 0x1d419c827b140a 0x117422b845b16c2 0xf203ac2cd0122 0x346589823b06c6) (w 0xbda073c6250079 0x86c0c3413186c6 0x5260fb82fc8267 0x284a0a6c09b1631))) (q (q (w 0x1ec43c587c3092e 0xbdc093836c8303 0x28cc17c412785fa 0x264c2f38092830f) (w 0x1a9427a8a1a8127 0x1ec42888bc2831b 0xfcc23c41a98f5a 0x23cc005815b0072)) (q (w 0x13ec00d85b7173e 0x6a447e86a3114e 0x1e9c2db8773031a 0xdc4330809b0cc6) (w 0x26c4ae415b8966 0x1e1433084b30353 0x20a433c41ad843e 0x199427787b5048a)))) (q (q (q (w 0x1a8c0d6879f0cc2 0x19f427781a8835b 0x87c3c281ad0cc2 0x1cd20d4c5b705aa) (w 0x56c3c586a711fa 0x1ec43d6894f0a22 0x16dc0d48773031a 0x12cc07684b30cc6)) (q (w 0x4043d3415b85ea 0x6a411441018f62 0x40404e8240835b 0x1e9c0c687b10eae) (w 0x1a8c332877b0cc6 0x1dcc50d86a70f16 0x13bc2db86610352 0x130204ec15b0f3e))) (q (q (w 0x6c083803902b2 0x1a9c0d68661013a 0x19942778a1b0d46 0x6340ad879f0cc6) (w 0x2762db81a90ee6 0x1ec424b890f0981 0x1e443da83d10f86 0x40604e84f30f4e)) (q (w 0xd3a083c5110f59 0x1ed408081598136 0x4063d8809d0f22 0x18da0adc369146d) (w 0x28320c6c611184a 0x16341e0827501fe 0x12ec02d82b514d2 0x286a0d4c05b0bce))))) (q (q (q (q (w 0x9f20d6c4eb0d5e 0x21e2036c06d0586 0x27f43d641cd8d4a 0x1a8c5478a62839f) (w 0x12c00741d190d2 0x2c605882948097 0x248c17c812b09b1 0x41c3cf412b81b6)) (q (w 0x6d611f81b4820f 0x13cc59981af03f5 0x6be07682350d3a 0x1d843e185d70b29) (w 0x7763b983c30ee6 0x77433186610201 0x13141d38b6b10a2 0x1a9407681d10982))) (q (q (w 0x21cc5d0821f035e 0x14c428f4101839e 0x13cc27786611716 0x87c076810109be) (w 0x4060e788731742 0x42c10c82790685 0x1d844b28790835f 0x2a7a0e7c78b0f62)) (q (w 0x1c5d541dd89e6 0x63c1098396800f 0x22720f4c3230dce 0x1c45d341fb8536) (w 0x84e1808424841b 0x8ee6038b51101d 0x28b204cc0990f61 0x24077423f8a7e)))) (q (q (q (w 0x3c600580f08013 0x3a005c00b01dd 0x11c007403f807e 0x3ae075800e808f) (w 0x3a032c065001d 0x37c00740e581ca 0x3e035800e81bf 0x592035c61b1281)) (q (w 0x148434a40ef850a 0x90613483f082cb 0x24a0e9c70d03a5 0x1541394093804a) (w 0x11bc11386dc8487 0x95602e8856848b 0x283a12bc2c905ad 0x9ce25c84b71306))) (q (q (w 0x159c2b4844b10c1 0x9e615580aa84eb 0x166a13ec2c31409 0x2552116c59f045a) (w 0x12242b342958c26 0x39a14ec5350a26 0x301c4a5816701d2 0x804113890881cf)) (q (w 0x1ed20b3c6370c7a 0x3a43fe42ab86ce 0x143423d803c8593 0xb5e164850b0a12) (w 0x1ed20c0c1810f21 0x1e42c942df8e62 0x1e9c383877a80f3 0x20c03f87d285df)))))) (q (q (q (q (q (w 0x1f0c42c87b08107 0x198433181ca85eb 0x1abc2d884f5003a 0x120413141cb8956) (w 0x2d22131c39f0076 0x12ac13181e10172 0x19840e584f50cfa 0x78635785b10cc6)) (q (w 0x78426380b91401 0x16c4357867d0956 0x6220e5c1cb09ea 0x72e0e581e183a2) (w 0x13d433086631539 0x16042c580bf08ea 0xbda05fc4f50cfa 0x278400542639236))) (q (q (w 0x2e943a18037008e 0xbdc0c2812705fa 0x84410e828117f6 0x17fc30380290436) (w 0x19841708665186e 0x2fc25284f50396 0x61611a809a808f 0x8a20e5c2dd0201)) (q (w 0x11c27a867d1192 0xb243b5803c808f 0x4045fd82291526 0x251431542298cca) (w 0x19f41148b18846b 0x11c05f849f094a 0x11c34c84f50cc2 0x2c6416e8784808f)))) (q (q (q (w 0xbba05fc10112ba 0x272a0cbc77b032e 0x17543e182370a96 0x1d840cb889b15ba) (w 0x25720cbc59717f6 0x65c3e386a5030a 0x65e2cb84f50f0a 0x8a63e382691719)) (q (w 0x16c40d687370f3d 0x1d840cb81cb0452 0x95c3b987570ef6 0x13d402382db100a) (w 0x2da023c6610f6a 0x40416e84f5030a 0x198402385b10452 0x5345fa89da830b))) (q (q (w 0x2a5413d810b094a 0x208c0b6867704fe 0x198427a866517f6 0x1dcc0808a8d0f8e) (w 0x11c2d887c3030a 0x1dc0638a8a832f 0x2f3c17e813102aa 0x63c19181e9158e)) (q (w 0x2ecc27a82d11272 0x6143b98a8d032e 0x11e02385b10202 0x7bc0da818302d5) (w 0xee40178c2d001e 0xb143978665077a 0x2ecc58c809b0316 0x1abc11481010ee6))))) (q (q (q (q (w 0x13d433080470d4a 0x18243128788808f 0x31e3c881f504a6 0x1e9c1e886650e99) (w 0x1e4433087b50cc6 0x1f0a023c04702ab 0x2c5a0b5c7b1106a 0x5643da418381da)) (q (w 0x6163ed86f882b3 0x62e26284c100de 0x19943bd82a71455 0x1e9c3da87610eae) (w 0x1d246028188831f 0x63c0808b110f8e 0xa84452418f8cc6 0x1dec3da8757010a))) (q (q (w 0x63c3c587610cca 0x1e6c04d418f8f4e 0x2c6410f80b6832f 0x198c0aa818f032e) (w 0xa6c2f5418f8cc2 0x5e450b877a832f 0x19943b0824d0ee6 0x65c5e28a2f0f16)) (q (w 0x60c3e381d10f86 0x1ed43b0818f0ee6 0x17aa023c661008e 0x1d840c7877303f6) (w 0x11e0aa804709de 0x42c06e843b0095 0x1324070879e81bb 0xe9c4cb8271009a)))) (q (q (q (w 0x175c15888670b22 0x554425877282ab 0x1aec3e2878b0f86 0x1ef435d812282ab) (w 0x16bc3da415582aa 0x21243f189588307 0x1e2c3c287c512f6 0x1e2c181827100aa)) (q (w 0xe9c44c418f8f0a 0x234c2648bed032f 0x1e7c138804d0d3a 0x1dcc5dc8303031e) (w 0x1e143c586bb0f8a 0x1aec3be418f82aa 0xed20aac18f02aa 0x24fa0c7c3dd12d2))) (q (q (w 0x149c298821502ba 0x1d5c0a1818102d6 0x1e2c3d8877315ce 0x2a0a0b5c16d07ea) (w 0x1e9c23684d10a76 0x1d5c00a84e10802 0x1af436789cf0082 0x13436886d50986)) (q (w 0x261c55381730a4e 0x259424b82b10626 0x2e2200ac24b0bc6 0xebc411801502d6) (w 0x22b41d3872d0752 0x73c4b287850496 0x1a0c3d6887f05ea 0x1f1c3c586810bc6))))))))) (q (q (q (q (q (q (q (q (w 0x1ec40aa87c307ea 0x282c3e340158f8a 0x157c540416b82aa 0x1c5400c83b51186) (w 0x17b405586d50d9e 0xaec0a187a7009a 0x1f343ab89b50992 0x149c29083a70f22)) (q (w 0x268c54141818a4a 0x50c49a88d706fe 0xc26e80610f4e 0x13400c83b50986) (w 0x2a9c36786eb0e2a 0xc4c56e89930daa 0x14940c087731772 0x1ec404c85210a4e))) (q (q (w 0xe9c3c587910f8e 0xb45418c288007 0x2942238b410232 0x1342b785311566) (w 0xa0414b81431116 0xe9c3e6827b0eae 0x464033879e8233 0x5b43b98301062e)) (q (w 0x16444c386951712 0x1e143d6858f0006 0x1f143d886830d02 0x1e440b587c70f16) (w 0xe3e18155002a 0xd845f4843318a1 0x19e2cd87b4802b 0xe740b886670f69)))) (q (q (q (w 0x1eb40b6858f074e 0x178c34187850d02 0x1f1443985910f8e 0x4663e387c30bc6) (w 0x59c38a855f1861 0x26520aac5250daa 0x96c11187570306 0x158c5a089490156)) (q (w 0xed454085310a76 0x59c36787150032 0xfd425983710daa 0x1c3a0b5c16d0372) (w 0x18f429d8245044e 0x5ac22389770b0a 0x55434a826d04d6 0x1a043d683710b1e))) (q (q (w 0x5ec0dc86830f0a 0x178c25983f50b22 0xc6c293869482ab 0x4640aa87a682d7) (w 0x16440bc876110e6 0x1f0c2f1877302d6 0x46600187b10f8e 0x5563e385e30805)) (q (w 0x1dec17780850379 0xb3415f804d0ec2 0xc8c3738281052e 0x5c60b687a70e92) (w 0x163c1d387cd0eae 0x4640aa85e31046 0x4663e387c30006 0x178c08c84b10b1d))))) (q (q (q (q (w 0x29aa0aac7c70f86 0x4c055807d027e 0x1343b0877b0382 0xa0414b82cd057e) (w 0x1d240b683230dce 0xe9c1d48a3b0eae 0x178c411858f10fa 0x21fc0aa87c30f8e)) (q (w 0x1f1408c87910f62 0x1f1c3e185e30006 0x226c43e816682ab 0x5543b9816b1046) (w 0x1ec408c8791092e 0xc3e385e306e2 0x47c34741198f86 0x1a0c52282070972))) (q (q (w 0x1e7c04c81650b22 0x1ec43e385e30232 0x46600183710f86 0xb3c3b080510ead) (w 0x5b40268283059a 0x1dec03e887a80a3 0x1dc28684571736 0x41c0b680a1057a)) (q (w 0x275c19b8346823f 0x5b4535811f0eae 0x1e7c02884b90d42 0x9e43bd411f8672) (w 0x18c5db85650eae 0x47c3b081670032 0xdc43d884b90502 0xce43cf805102da)))) (q (q (q (w 0x1dcc2c886d50d9e 0x1e7c1d688430e5a 0x2fcc3b040518b1e 0x16440b6805102ee) (w 0xc19c87c30f8a 0x1092028c1190ee6 0xb3416f828300e6 0x18e43b086a100ea)) (q (w 0xce40b6820102ee 0x29ac03e801280c7 0x1c541da849702ce 0x1c403187570daa) (w 0x12cc1b88283009a 0x5b419c8b990ef6 0xed40dd887e8027 0x1b5403e8715051a))) (q (q (w 0x1d843ab817714d6 0x4c14b82cd059e 0xce45cc877b0966 0x217c3d3401382da) (w 0x1d5c166874d0cce 0x4c1cd8ac504f6 0xce40288b990ef6 0x46400187b10ee6)) (q (w 0x1f142c8816d0b1e 0x88c15540138f86 0x4e42b189491502 0x1d5a028c2b50156) (w 0x1324026805109ae 0x1c541d384b3076a 0x14624b87910daa 0x1344044897107b9)))))) (q (q (q (q (q (w 0x21c08e4063899e 0x1b940d080d516e6 0x88c44f859f0dba 0xad405540758dfa) (w 0xfa420e801b0eae 0xf6c03a87b50b5e 0x157c2b280630f4e 0x3843f184b90a22)) (q (w 0x64028879f075a 0x123c38d86cf0f22 0x1b543698487092e 0x5ec3b081670da2) (w 0x1ec4009817902e6 0x464346800306e2 0x1f0c2c783a70b22 0x1f414640138f8a))) (q (q (w 0x1dcc3628b9b0ef6 0x226c0b782bd0376 0x1b8401a8709049e 0x2acc08a8227135e) (w 0x25dc2c2856f0c7a 0x111422683ab088e 0xdc43d88013004a 0x16440b6858f0006)) (q (w 0xa0a009c7c30f8a 0xce4028c2cf0392 0x1c24127889b0ee6 0x4d45598757006a) (w 0xdc42b78567027e 0x89c010859102da 0x312031c6370c7a 0x1a3419c8b99084a)))) (q (q (q (w 0x1c1429d824480eb 0x5e4270824f0f4e 0x130403a8773090a 0x15b43d6879f0a62) (w 0x18c07c85170a46 0xdc431e8637044e 0x163c1d3859102da 0x3cc01087c50f86)) (q (w 0x2a0401f800680c7 0x11443d38ae902e6 0x1d44da84f10ee6 0x1eb43cf84c90982) (w 0x1f142af85170a46 0x3cc01183a702da 0x1e3e184970f22 0x13c429881d70ead))) (q (q (w 0xfe3d684c10b4a 0xed409a822312d9 0x29745408569031e 0x8c3d887a7129e) (w 0x1e7c01f89b50a02 0x9a43c883a70f62 0x228421140238df6 0x9ec166801d0836)) (q (w 0x1d5c56c879e803b 0xc08c833900a2 0x7626e801c807f 0xfc00e8075129d) (w 0x1443ab813f0ad2 0x1c01187730672 0x121c24b848f0f22 0xe9c00980f300c6))))) (q (q (q (q (w 0x1ec42c8858f02da 0x1f143e181190006 0x4e335877a800f 0x131200ec9bb1419) (w 0x1fc208402391fe 0x1754003403f812e 0x18e07487f880a3 0x10aa03ac615100d)) (q (w 0x1fe2d981dd003e 0x3ac0bf88f11821 0x278c42884c70772 0x1e1411e828b069a) (w 0x1d5c04282a30612 0x1dec33187a703a6 0x1e2c3d887c70b66 0x74402384ef14ca))) (q (q (w 0x260c00e84b6818b 0x21044f88790803b 0x1d5c3bd84b309de 0x198c27e40d58f6a) (w 0x287c0f087c281f3 0x1e9c07687ad020e 0x1e443d880f909ce 0x3e604e818881db)) (q (w 0x352076c04701da 0x198407684f30cca 0x198c2c487a681ab 0x11c532878b0f62) (w 0x1dec06a84c5009a 0x2c2c17f40ed8cca 0x19401e81f701d2 0x24840a287f10ee2)))) (q (q (q (w 0x131407687571792 0x9740f640ed81aa 0x1941a28921005e 0x29940e881dd1792) (w 0x1994062807e820f 0x1dea03fc66105aa 0xba062c665109a 0x3143b9807300fe)) (q (w 0x10ec08387570286 0x3b43c28bff0866 0x29943c587b1098a 0x74458c804701aa) (w 0x1fe0f081d110e6 0x5643c8809d0299 0x198433180470f62 0x31406a89cc818b))) (q (q (w 0x1fc3e187c70bc6 0x203c0c280ea81db 0x14345ff874b01c6 0xcf426082eb0a0e) (w 0x11c076809d0f22 0x31403f810101aa 0x1fe33086630f6a 0x1e9a062ca97034d)) (q (w 0x26c45fb803d018e 0x404175882517fe 0x2fc03f872f09d6 0x303c3c840bf80fe) (w 0x31c0e68b18818f 0x19943bd807f008e 0x2fc04d86630f4e 0x2da063c6610f6a))))))) (q (q (q (q (q (q (w 0x40446087c705ba 0x26c06385b30f86 0x1e4403f80470cc2 0x3e404dc0bf0f3e) (w 0xef439740bf808e 0x31345d940c7805e 0xb5405f82c5018e 0x27403f84f50ee6)) (q (w 0x49205fc0470136 0x9a427a84c5009a 0x2fc332877b0532 0x27403f81b70f16) (w 0x11a03fc0470136 0x11e04d807f01f2 0x20a203fc829005d 0xf41b08c5109d2))) (q (q (w 0x2e243a485ab104a 0x306a04dc68d1632 0x23a42c8409d9856 0x203c2ea83810ea2) (w 0x128421c86590cba 0xd8c1b08b2d007a 0x1a459a8c53013a 0x4642da82611856)) (q (w 0x2e243a480470136 0xf204dc68d1632 0x10cc21c8b3500c6 0x46204ec015018a) (w 0xe9c6098a7b1242 0x1d8444d87730b1e 0x2742ea80470136 0x1d245c4868d1632)))) (q (q (q (w 0x24845d181188137 0x163c0b88073074e 0x1d5c2c8816d0502 0x226c3b98c050646) (w 0x2e243a4809d0baa 0x2fe023868d1632 0x2aa063c2cd0dcd 0x9b43e880a70222)) (q (w 0x59c34a848d07f6 0x245418c852b0da6 0x130206ac681056a 0x38c11840ed89da) (w 0x3543e18c191242 0x31c3b980ed0eae 0x163c43e816d074e 0x175425983710b22))) (q (q (w 0x1e4402387c5013a 0x157405f87610136 0xf41b081f50442 0x2c642d58b89104a) (w 0xb5a04dc7490d1a 0x248405fc0e3064e 0x11c04e809b0232 0x1a3458c8b890e92)) (q (w 0xc740b9801c8137 0x12dc0b283b3040e 0x175449080f30b22 0x16443488a6c803b) (w 0x294c06840c79422 0x31c3b98b09185a 0xdc45c28119003a 0xc9c07181490052))))) (q (q (q (q (w 0x2c640158c530ef6 0x1ec425c8b890e92 0x2643cf80470f8a 0xe52063c09b0d1a) (w 0xbc00a8063125e 0x560628433166a 0x26400e80c71632 0xdc402387b10232)) (q (w 0x1a345c28b890e92 0x168200ec09b0f3e 0x2c62031c54906c6 0x8443794099817e) (w 0x141a04dc0eb05fa 0x10ec62287dd16a2 0x7d41b082f6817f 0x26c05f8b4117b6))) (q (q (w 0x1d2400e80991242 0x26e3468b191712 0x7541e3860900cd 0x3ac01e87450c9e) (w 0x1bcc41282f105e6 0x2cd4192843308ba 0x26449080630136 0x2c645c48749003a)) (q (w 0x1f8445940678d1a 0x17543f68825143a 0x209401e409b83ee 0x19c04d88ed06c2) (w 0x7404c8b1900c6 0x5434687491712 0x1d245c48b190132 0x29242b440158d1a)))) (q (q (q (w 0x18e10882b6803b 0x49a033c0df005d 0x26601b803904c6 0x39406d8431005d) (w 0xd2204dc1f703de 0x1e1205fc7ed03ee 0x2c142c940c58d12 0x224c4ff859a818f)) (q (w 0x3562ce87b481a3 0xbe40d280dd0695 0x36e074803713be 0x37601e836b0349) (w 0xc82072c3bd1369 0x2a2076c37d0406 0x2f243ed40a993ba 0x3e00784c481f3))) (q (q (w 0x2232080c2d906c9 0x1bc08041078566 0x47e5378162823b 0x47421280e51035) (w 0x244c0ed411f823e 0x1942e8884502d2 0xe2440d83bb08aa 0x2c4435084c1098a)) (q (w 0x2e0c5e282d912b6 0x49607c8a6f1622 0x2e0c270811f0f09 0x138407c8a6f1622) (w 0x134208fc4e1024a 0x1f6c2a041118222 0xe9c3d684c900de 0x1ed43d388bb14be)))))) (q (q (q (q (q (w 0x47c3e187b10f22 0x4965378b110bfa 0xe241c38abf1789 0x1754350809d0676) (w 0x29bc2fe8045000e 0x2e0a022cb1112b6 0x14458885fd14de 0x2c442fe8045016e)) (q (w 0x116092801f14de 0x1cc5d640519596 0x340488132813b 0x1cc04e84c9077e) (w 0x11402887db0bee 0x22f43188842808b 0x15402e87e480a3 0x27643b84988123))) (q (q (w 0x1ca205bc6dd1841 0xecc28c41258d92 0x106020828a824f 0x238a099caaf0cbd) (w 0x15bc11385370286 0x1254289863d0ace 0x9414e89770bca 0x4e63698146826b)) (q (w 0x4fe1ab811306f5 0xd720a3c3a90b1d 0xef45ec4035806a 0x253a0a6c4c1098a) (w 0x17a0aac5310b4a 0x13420acc4bb03ca 0x234145811b8236 0x2acc46a8636811b)))) (q (q (q (w 0xd5c3e841659336 0x5a604086dc82cf 0x3a0b5c08b13fd 0x10dc033400f903a) (w 0x7bc04d803d085a 0xa4c0a6406783ea 0x28c07a81388137 0xdec138813f088a)) (q (w 0x28e13b83011666 0x1bc261818b077d 0x230a09cc02b09da 0x9342ca81791172) (w 0x12d451c82a8829b 0x5c635f84b882df 0x12ea08bc1170235 0x204052411b874e))) (q (q (w 0x5b43634081826e 0x150c36b873282ef 0x5fe358829e82f7 0x6064a489570ad9) (w 0x1a820c1c1790415 0xddc0e3418595a6 0x5e3fa801d002e 0x62609d811706f5)) (q (w 0x1b5450686eb02b1 0x5ee232817a82b3 0x1b633c806d015d 0x159c267846304e9) (w 0x63e26e84c4815f 0x69e2c8885d1419 0x15a436880fd10c5 0x125c62340fd935a))))) (q (q (q (q (w 0x5e44ba873d0d9a 0x20443fa8209109e 0x26ec4a988430762 0x6d615888c6835b) (w 0x6ca0dbc0470f89 0xdc06e41b383ea 0x11dc2c140398072 0x84c5cb40dd8906)) (q (w 0x13403783a704e2 0x1f1c27089c10982 0x6ee3b9862f0eae 0x11c6028bf50005) (w 0x6f45d481ba837b 0x1d5c0db862f0cd6 0x6f64e087568377 0x1bc138882b1101))) (q (q (w 0x2d9c3b981bd009a 0x1e2c3ab81b7054a 0x1f1c0dd87c30bfa 0xe9c05641bb8026) (w 0x10ec28640ad8b1e 0x2ecc11d81f0837b 0x2d4428441c18a1e 0x2ecc0e085c905fe)) (q (w 0x2e9441385088383 0x29b20e3cbb3180e 0x246a0e3c1c702da 0x7264078c070872) (w 0xcb421980bf03e1 0x8742e640bf9526 0xd3413b41cb83de 0x4b401e81f505fe)))) (q (q (q (w 0xbc085804b00f6 0x1dcc3c5877b0396 0x36a025c161127e 0x56c01e812f025a) (w 0x64c49f81610096 0x2ecc0e087c7002a 0x7240e3877a8097 0x6dc18087730096)) (q (w 0x2ecc0e087c7002a 0x2ecc3e38015017e 0x6f45d982d70382 0x166c22e87de802b) (w 0x175421d80ad005e 0x7542e987b50c12 0x248408c8bdb03ea 0x5421d80e3028a))) (q (q (w 0x10ec28380471766 0xf40df89448097 0x2b661f87f1005e 0x120c07387e10469) (w 0x17542e2850716a2 0x12c07580e3015a 0x545d980e9165a 0xc2c48d836c815b)) (q (w 0x180457289e10872 0x3ac0fb80ad0ba6 0x2ecc00a80e90096 0x12e1528288802b) (w 0x10a056c6b101a1 0x31c06983b500a6 0x126431b8205013e 0x1b7438c87290dea)))))))) (q (q (q (q (q (q (w 0x5ac1ec83d70d92 0x14e0cf819d015a 0x5643980151631 0x16e2056c0470b75) (w 0x11c27f40bf808e 0x34602382e2818f 0xb92069c0470d75 0x11c3a740db808e)) (q (w 0x1a6023806881cf 0xa003c047000d 0x141c3d64003808e 0x4665dc81b6808f) (w 0x19a096cba9036d 0x13c408e406783ee 0x1b6161806c823b 0x20204cc1310131))) (q (q (w 0x13a403f40818546 0x4be21987ac80ff 0x1eb2098c43b0f59 0x10e43d641458a9e) (w 0x5ae2a287ac82c3 0x1eb20c9c5470f59 0x15443d6419f8a92 0x3a607487ac837b)) (q (w 0x1eb2071c0e30f59 0x3ac3d641bf886a 0x70628487ac81d7 0x3c20e3c5010885) (w 0x140400540f18a02 0x2628080088017 0x24a0e4c5010ab5 0x112c31d40218042)))) (q (q (q (w 0x18541e740938c72 0x7365258b6c8397 0x73e0d285550381 0x7020e8c4f11051) (w 0x74e46d88cb0f06 0x75e02387c90241 0xf20edc52315b1 0x26f20a2c1bd028a)) (q (w 0x30405841dd8746 0x2c62c38581169e 0x1d82060c0eb0381 0x14cc01f41e18566) (w 0x7a60978046807f 0x7020f6c193008d 0x5842e541f181c6 0xf40f981d483ef))) (q (q (w 0x172c097802e83ab 0x7de31181f683e7 0x484023812903a9 0x7560fb812f162a) (w 0x3aa0fdc1310b95 0x3ae07181fb1286 0x10ba100c12f0ba1 0x332081c4250206)) (q (w 0x38c07d847b0616 0x33635084250bee 0x81e090880b05f5 0x10943ed832903a9) (w 0x1a820eac02d0056 0x180c01784c50216 0x59e1aa81668413 0x11a020c04100c1))))) (q (q (q (q (w 0x1314264857108aa 0x70422a8b5c80c3 0x84e03088510242 0x1dea10ec13d1505) (w 0x6dc3c5821f854a 0x7c05f81e28443 0x89e039882a8447 0x5b426483a70b25)) (q (w 0x1c6110820d00e2 0x8363c582b90ec1 0x1c43ab82bb0f15 0x20ac0694071836e) (w 0x8a659685ce8443 0x8c62b882eb008d 0x8d439d815701b9 0x3c17585cb0cce))) (q (q (w 0x75a06ec4db0982 0x34c34e4157825e 0x1cc26d8220846b 0x175445884c90982) (w 0x1312110c69d0d42 0x22c40734237818e 0x39e11086a10baa 0x18dc31e860d1505)) (q (w 0x29c040813d07f6 0x1e14523804d14ce 0xebc457887102da 0x2e5c3de87a7010a) (w 0x1dec3ab87910f86 0x1a8459c85d517ea 0x39c110878b00e2 0x39e0df81ec814f)))) (q (q (q (w 0x2ce409ec669175d 0x89c06941bf814e 0x29c13e81bf046e 0x29c33586a10d3a) (w 0x1cc2ea8acc814f 0x29c0dfc6a1084a 0x7b629987a6814f 0x1f41fc87d50b3d)) (q (w 0x50c50980a50156 0x1e2c3ab877b0f6a 0x1f629b85350f22 0x2cbc05384e90cfd) (w 0x75c0e984c0814b 0x2960528ba0814f 0x2ae11a882b0d41 0x22039c073014a))) (q (q (w 0x260f581530132 0x29609088db0381 0x6fc03988ab0d41 0x132403089fa80e7) (w 0x1e143ae87a680c3 0x29e05384c482a7 0x6fe3c589a50ead 0x1820e9c46700e5)) (q (w 0x19e4197812f03ae 0x1d5c0a9877a80c3 0x6bc06e41538f16 0xd0419781531412) (w 0x74c60b86790bee 0x3940a940dd80e6 0x1cc197867901ba 0x6dc0df87b081bb)))))) (q (q (q (w 0x1cc1978be70602 0x14f426740dd81ba 0x6be3c887a7079a 0xde41bd81370439) (w 0x19ac06e41378f16 0x1cc030813c837f 0x1cc19781bf018a 0xcfc03f8b3901ba)) (q (w 0x1312030c0730682 0xdea03fc0a702ae 0x20a053c75716b2 0x297445a83c9079a) (w 0x1e9c3d883510a66 0x29c3ab87850f22 0x3c0ae807f0f16 0xcbc1808071018e))) (w 0x19ac03080730cf2 0x14d42b6400f81ba 0x7f8916 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25390246369237135664635928),(1,16107962560),(3,16107962476),(4,6936818039963805515867),(5,878288799226093659),(7,9335011877981712195736),(8,75321915809860),(9,1761334),(10,252),(11,30694478234777786460753544253025833594314308223000),(14,101553901355201108105560096),(16,62129789313063),(17,972894630184419381),(19,224855228514332),(26,2877975834164675854366),(28,8633918500242575319194),(31,1260132316170886997734895947051148191239184407),(32,683368291415390315914551558165),(34,9335110973667598205121),(35,14899822682),(36,117659959255191),(37,544971293200932902),(40,508967786493059142),(41,10323081994847708797377073004333816790229132304414),(48,9335065928324066222232),(49,1067471873238196379),(50,959373384130699413),(51,1058457525413044379),(52,132506923622569),(53,1085496718316355740),(54,9334971336238478729369),(56,117110874742841),(57,1139527816599535797),(58,481941790279524393),(59,116558635663509),(60,101167217156164),(62,2564857955629722085796315753926048363781226516),(63,436899196936200224),(64,292764214429425684),(70,47832514355231),(72,25692477869176789232009237),(73,62129789575216),(74,12027664488512367419461),(75,436900847008587801),(76,103366643761311),(77,972894630990676130),(78,29017208394613598349262876),(79,213312839983132),(81,42040669205131645957051981773480042540),(82,128656082157658),(83,8264825927903528583224),(84,1582206232097598239621422518575126),(85,1139533863913488540),(86,131957033582760),(87,269900248483740819541727756332),(88,42539859956986378228501528982605578398),(91,33852911673072115048103966),(95,131957033582792),(96,999905782454829146),(98,1523803),(99,1008925627905540248),(102,76473229064748771183124570),(104,864792845495992472),(105,141303352131776),(106,15435939878),(109,864792845495894168),(111,873801142919995547),(112,382843905034723349),(113,102814874558554),(114,118211795853513),(115,123708951257178),(116,102815008776282),(117,72846562344939210748944474),(118,20604575558747019265028708475305459740),(119,864723567806701606),(120,878304192523100251),(123,292768064398032925),(124,9335119983615833448601),(125,111063225049178),(126,960670790404861398702264516640),(128,65289410719595254026281108),(129,76473229019718273272873115),(131,66524010586132),(136,51682885247007),(137,30790016835615),(139,5838987295),(140,12886376505),(141,13221142548),(142,7859218305039585222809),(143,626470204098517402523754987673),(144,13557252186),(145,140754468823227),(146,185272944148510),(147,6107603021),(149,65289927250957763404357789),(150,12215287865),(151,129206375243866),(152,129206240960602),(153,35738289111085),(154,4169401059855160377369),(155,475403130118024521994706812953),(156,626468692572298988416612409497),(159,292766964886462495),(162,122609976328282),(163,7248355395),(164,1058449279075770522),(166,34156139229631706133078057),(169,963875885857292440),(170,67707742064260016174956639),(172,210472778187746885430145122322),(173,1058448729051619482),(176,129206509461594),(177,123157383282747),(178,62129655439439),(179,1765453939245310007),(180,14351918200356623032343),(181,123710025162842),(183,168796006615221844907463251541642598326300),(184,414377898989256757),(186,959374484850303128),(187,139100771754149),(189,3505286745255714340894),(190,51132995239957),(191,299615645461932315982256594997),(192,18777313066949190254411998454140338200),(193,4575080792545716248617),(194,9335115467920234709045),(195,70729097265501268687995034),(196,3579060199205389139999),(197,76473229033234569377570969),(198,62129655570511),(199,118211795820692),(201,123710025097306),(203,1941701),(207,123710024704090),(209,2069045966235925604254343743389714),(210,8633932013241286017178),(211,2190710707857427637735244473532434),(212,36574175498446683272290329),(213,1071986469458518211),(214,4575269965172488871989),(215,117661166690383),(216,139101912703085),(217,71032878246900520245846178),(218,66524815990829),(219,120),(221,968391030423388184),(222,122609976205402),(224,14899429466),(225,19647369110715133164027937),(226,31132496506015176609685545),(227,1053955576127045723),(228,1004420378473513051),(229,58830784946249),(230,3948067138273618100271),(231,579423646127518638178672263258),(232,117111747322009),(233,1139539362880946357),(234,9335110974216817090650),(235,111063157874778),(237,53332018438169),(238,128656552321223),(239,1139541563380555949),(240,92367097372725),(242,5704810525),(243,130304208838818),(244,129207516110938),(246,117654254510171),(248,122058341326938),(249,8781713157801966272602),(251,1062978720179544154),(253,1071986469458436186),(255,2398355985198490165274),(256,1062978718434410586),(258,62129789599789),(259,71635865421694332984049754),(260,76473413581741750241296556),(261,4575080792545716248612),(262,105564391546937),(265,77681785904452526425702490),(266,22971509232241996432949276),(271,100063678832697),(273,594280739471136761712748036248),(274,9335110950575706284185),(276,9335137998013403054238),(278,6912786479),(280,9482639883113302892634),(281,574473698252265855907775398024),(284,102266125508775),(287,50033617985567),(288,7084306395566346510356),(289,382836758209134611),(297,1071985917353828522),(298,46733002711069),(300,544969643463712790),(303,963870387896254526),(305,927844889882189994),(306,72846340844380046826700936),(307,1080994215583162542),(313,414377898519396386),(315,292768064330965014),(327,117654254182431),(330,1765473183786131486),(340,37480242601799905119141916),(342,60480052453443),(343,29319587396442198966075417),(367,128658296414319),(373,13624737989),(374,3800452665382661447719),(390,265743167897444377),(394,9335115465171859439803),(400,37479504587904174864564252),(442,436899746557730841),(484,51682885574723),(511,2292152473993411475381072894853144),(530,139103993036956),(535,117111613096084),(548,279807698323414913204411940892),(551,7315562573),(552,878300893853974677),(584,436900847008981065),(589,55617340003330373889319048),(606,4021804585967403048980),(617,14227636244),(636,963153924370535372584523120665),(645,103366643802266),(660,486435492557193234),(663,37480131907821365444837404),(708,3579060199205053341716),(734,6862999479090766323732),(749,70126220802706440843501704),(750,490939092386095124),(751,7181344845),(756,68010047270111171422224520),(766,16980517057),(780,4095654622004349616158),(783,65300617398360823012605413912740085788),(787,2170472872558482765659326399291422),(790,53332152868895),(794,118761551651016),(799,1139513522209333321),(802,10625756950164750401559),(808,16108044485),(815,486424498045124653),(823,56631359103055),(824,1764757822353009011385003424333852),(828,139101912670389),(829,8560118005450527793189),(831,131957100576981),(837,463906499505610799),(856,62129319632943),(862,213859441066002),(866,218257487577106),(868,224855362748446),(871,3252489),(872,213310356422684),(873,216059135492124),(874,217708402933788),(876,222656205258780),(877,1819522426292879418),(878,213860246470686),(880,217708537167902),(881,3431477241615481241653),(882,1751968431882321978),(884,2367765),(885,3252501),(886,3186967),(887,3186971),(891,3219749),(904,1139516821147672730),(909,3187015),(911,3252551),(917,191869879681052),(918,14228717637),(924,3219821),(926,37480832969676653955743772),(927,463906499706937385),(928,7248076835),(929,130857655943341),(934,126456052383814),(942,391848905669009433),(945,7121285486198660472982),(971,102265051635863),(999,1071986469458452675),(1000,215509513912350),(1005,139104127639708),(1009,3136257270044453732370),(1010,2804202360970796040210),(1014,1071985916615409820),(1015,1139541013624758459),(1017,544992183921860649),(1018,6174711881),(1025,140754468577483),(1027,60480052191273),(1032,5704851492),(1034,56630956449871),(1036,6912925775),(1037,139101912703165),(1040,1139515171880214682),(1043,1004408282839171246),(1045,139104396091548),(1049,139104060137653),(1050,508960090515644448),(1051,60480052453449),(1057,7248453705),(1058,1062978718233215141),(1059,56631157776457),(1062,292766415063523360),(1063,46733808017433),(1064,98966449619093),(1065,3578961115065449054239),(1068,508967238280945737),(1072,29319329160039565072105505),(1074,292763114783580182),(1078,5704851476),(1079,7248453709),(1080,292766415130648598),(1082,16980082797),(1091,508967238280683561),(1092,51682885427225),(1093,436900847075991577),(1096,13355434071),(1097,60480052191267),(1111,7584178212),(1114,53332421566486),(1115,140754468831293),(1118,46734613487686),(1121,508966136890007593),(1126,58830784749615),(1127,7084401006900703273116),(1128,292766415130648614),(1129,923343489412317364),(1131,53332153065504),(1134,131957302050973),(1136,167680758104094),(1142,1058450378654703779),(1147,60755311598650549368701076),(1154,30790016966703),(1156,22971951976621062603735068),(1157,140754468479163),(1163,61026653888559),(1164,8744810636617775857818),(1167,30789882748973),(1169,122608164495519),(1178,3578961118364319522841),(1192,53332421550100),(1193,6510256205),(1195,22971951954095916701679640),(1199,7181017129),(1200,140754467766336),(1203,4169428067158132719663),(1205,118211795779737),(1207,292766415130632212),(1210,1769967986112372780),(1212,382841706212925469),(1213,382838407678042141),(1214,3578961117264740810783),(1215,3578961116714783645727),(1221,3578961118364252413977),(1224,7181082669),(1225,7583735853),(1228,3136239257294674796552),(1229,7449796687),(1231,51682885148691),(1232,14462684255184784711726),(1234,4464548950739855573017),(1238,53332622811168),(1242,118211795820740),(1243,508960090515644445),(1244,50583239565341),(1245,53332018634781),(1247,103907607355412),(1248,118211795427476),(1250,436900845263757333),(1251,139104395993276),(1252,4464548950739855515677),(1255,270246767524782099),(1256,30790016950294),(1257,1765463285496799278),(1260,28714792440736857998065692),(1261,77379554463061318086918296),(1262,14351918205854852505622),(1266,1067456478330593434),(1272,463918595274367001),(1274,1153060606049755323),(1275,140754468511931),(1278,1917019),(1284,123709488275604),(1286,3136257265096450080786),(1290,1139543212849717450),(1296,18777536133840749202593023269078810652),(1297,382841706615603229),(1298,5704523805),(1299,1139516821349032106),(1311,382835107129638931),(1314,696397),(1315,1139513522209980564),(1317,292766964886396967),(1318,270246767524896803),(1325,50033617788953),(1326,53332421566534),(1327,463924094040727625),(1328,1062978720179380399),(1332,30789882634260),(1333,2804202359321729925138),(1335,139103993340097),(1337,5839118358),(1342,130305551278274),(1345,34155032438498081972142108),(1347,436900846606229533),(1348,292768064330965030),(1350,140754468823221),(1355,1062978718233223331),(1362,33852911673072115048087580),(1366,76468727554745440043253816),(1370,3542202753600092225566),(1372,959374476796428341),(1373,140754468872427),(1375,70124486750212318741995656),(1376,1139543212647997621),(1382,14295400556),(1383,139104060186811),(1384,486424497642381344),(1389,752701396206807393104721936416),(1394,1071986469458370723),(1396,810737553594581141),(1397,103366442524693),(1403,65289410679062857111486612),(1410,88255385108873683681992741),(1414,864779649745617045),(1417,860289794953273506),(1421,1013427027838517396),(1427,292766964684890131),(1428,103915929772194),(1429,3758530605),(1430,132507192090782),(1431,139104395993275),(1433,139101912670395),(1436,139104395993269),(1439,1139539911093215405),(1441,9335137971623916118169),(1444,123709353566356),(1454,1157548814259364036),(1455,1000289404063883448084546781216),(1463,58830784684073),(1471,139104060276923),(1483,16108044356),(1488,1917114),(1495,1080992568866160840),(1499,846777347407683748),(1500,105565196853305),(1502,824258248953856148),(1506,123157786034344),(1518,1085497268340605086),(1523,105565600006207),(1527,100065759445079),(1530,123709353795737),(1547,139104396075233),(1553,139104060276917),(1555,1139540451855343636),(1571,9740241199025571037208),(1575,61028600242249),(1581,5704802333),(1583,954852741670437013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2176902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x13240eb812f1741 0x19e400783bd065e 0x2dc2b6408380e6 0x25f40f6814311ae) (w 0x1e9c3d8862f06a2 0x2e8454680d30f0a 0xc0403880a70eae 0x3941fa8445065e)) (q (w 0x1840398679001e 0x3e5fa878b0106 0x11c090812917b9 0x34c06285f7025e) (w 0x3c19781d3151a 0x59a007c0730cf2 0x124c3bd80618da6 0xc4431c863d0c1a))) (q (q (w 0x97c3b987c306e6 0x2ae411884c480e3 0xd343b9820710a2 0x1754096807104be) (w 0x84c30181fd11ba 0x1c63c587910f7a 0x5ac039c8510381 0x1c40a940839412)) (q (w 0x3c041869d0d42 0x27d40ba812080e3 0x29e59982131006 0x20c03880b782a6) (w 0x2d740e04071801e 0x3ec07182eb01bb 0x1a742128153027b 0x2dc038800f0106)))) (q (q (q (w 0x27f4038c00f0106 0x2de4b787848107 0x18640abc4930c6d 0x296c0d783551442) (w 0x1e9c12f899313e2 0x1d5c3c887c30ef6 0x175409687730f16 0x1c421286a101e6)) (q (w 0x20e00780830b82 0x1b7443284450da1 0x6bc04283551666 0x54c12f899314b6) (w 0x1d5c3e1877b0f4e 0x1c404187730f16 0x5343b04071801e 0x1e2c3c887c30107))) (q (q (w 0x199c05f82330ee6 0x175453e800d03ce 0x7c068812d0d42 0x1dca0a6c00f0982) (w 0x199c05f82330482 0xc040858ae91652 0x7c00780d1029a 0x1c450484db009a)) (q (w 0x2cbc5d0401f836e 0x7e00f8071982e 0x130426288510149 0x7c274800f13fa) (w 0x524014809a817f 0x2ba404d40d1884a 0x2144068810b0662 0x3c0a984c50137))))) (q (q (q (q (w 0x2fe05f801f09d2 0x2ccc10489e50d41 0x53632889b481a3 0x26c3b980b70f15) (w 0x2fc504804d029a 0x7c274800f025a 0x162c08489c6816f 0x2dc35484ab13b6)) (q (w 0x19fa00fc01f09d2 0x19205bc01f09da 0x18d402340bf952e 0x4e401184248213) (w 0x1ba4020402389da 0x213413880f50c8a 0x2f9c3c282770606 0x1dcc3c5877b0046))) (q (q (w 0x3c096855d0966 0x8e05b801f0142 0x83c020c2eb0ba1 0x2de21287db0686) (w 0x2dfa011c0710045 0x109207ac1d101f2 0x2d24026806f137e 0x3c09687730cfe)) (q (w 0x1a6209cc01f09da 0x12ac2c581511056 0x13b401181390d52 0x2c073401f803e) (w 0x98c04c88511636 0x2e017821105fa 0x13244288ae9030d 0x2e005802d08ba)))) (q (q (q (w 0x8e3e181370ead 0x11840d2834d1772 0x2c342c381c90076 0x13244288ae90072) (w 0x2ccc4fb844508b6 0x2c18080a70d2e 0x2e46e801f001e 0x11840d2834d0045)) (q (w 0x2ba418a81c70076 0x3c42884bf08a2 0x2ccc22283330602 0xe9c2648bb90d42) (w 0x1a842bd80a7172e 0x2e84007800b0d32 0x4f4212400b8cfe 0x1e4201cc123014e))) (q (q (w 0xad4111878b0106 0x79c3ab87c30522 0x56c0a482f904ce 0x20e2ea86690ee6) (w 0x1fbc04188511599 0x2c00f800f0baa 0x259c01a80228107 0x1d5c3da81af14b6)) (q (w 0x1e2c08c87c30f4e 0x1a841808b33088a 0x7c14286690106 0x3c005803905ce) (w 0x11c2b884c48047 0x40c06e403983ae 0xe634e803905d6 0x41426482eb0241)))))) (q (q (q (q (q (w 0x2d7403940838216 0x83c34c80410992 0xe404183430fb6 0xc0c55c4039801e) (w 0x1dcc3c581190f0a 0x16f2039c023001e 0x2663b9878b0232 0x2a0a053c023001e)) (q (w 0x6bc31b86390926 0x18243c587c30f22 0xdc08781f904a6 0x15f4006810d01e2) (w 0x13426484c51636 0x3cc01485d5014e 0x1a7421286a10056 0xa600580230072))) (q (q (w 0x42c22883bf00e5 0x3c011802911a6 0x12bc0e480b080e7 0x7e434b803b006e) (w 0x1f3c3a182391626 0x3600682eb04a6 0x1af404f81570da9 0x2c9c0b9830d0d8a)) (q (w 0x1d5c3c2826f036a 0x1e2c08c87c30f22 0xe6400686090ee6 0x234c03984c91636) (w 0x7c01c80290602 0x2e011800b001e 0x36350806304c5 0x2ebc07c818b017d)))) (q (q (q (w 0xbac5a4801f0cd2 0x8e00584ed0982 0xe9c01180b7172d 0x3c5a484c100de) (w 0x2e0db800b09da 0xef404d885101a1 0x126c05640238982 0x77405a80b30842)) (q (w 0x127c0c980470b06 0x34004821b042e 0x19433480d10412 0x1a8401180f500de) (w 0xee41de84c51666 0x262004c4e90982 0x7c0078009009a 0x19ac00584e9098a))) (q (q (w 0xc004c071003e 0x130403780c68017 0x3607180a50992 0xf244e2899f0fc9) (w 0x28402380010a62 0x131426480c705d6 0x2ccc2228271009a 0x12cc00680ab0602)) (q (w 0x26443d387b10f16 0x1dcc0048bb90f22 0x1ef434287bd001e 0x3a45964001836e) (w 0x4bc090800d81d6 0xbac03284c8803f 0x1ac57281ab17de 0x297c3da861b0cd2))))) (q (q (q (q (w 0x1ec43c887a703da 0x1a845998333003e 0x2c00480010be2 0x19040f18bc48003) (w 0x31c05d80bd0fda 0x86402084c90982 0x20c1a188cf041e 0x3c55d85f10d42)) (q (w 0x2e84000800b0012 0x600080c50002 0x11c2708851085d 0x14ba005c1090382) (w 0x2dfa011c569135a 0x34c11485f1025e 0x9c2014c12303ea 0x264401189c501fe))) (q (q (w 0x6ec3d8888b0286 0x1ef43b9878b0232 0x14c40de81450052 0x24259868d0016) (w 0xdd2014c001001e 0x8ac06a40378a26 0xee34280288073 0x15c28b814700f9)) (q (w 0x1f4439c86d30bde 0x2772020c0a10a6e 0xdc02080fd02d2 0x6d433387b50d16) (w 0x1fc001862f0ef6 0x1ec43c8878b0286 0x6ec01d866b036e 0x1a3401487730232)))) (q (q (q (w 0xa6000800f0012 0x25ac01dc2eb03ad 0x15c01140419382 0x2c3ab85310286) (w 0x1dcc259868d0082 0x9c40da86890f62 0x1e2c08c87850606 0x40148773036e)) (q (w 0x552000c00f0012 0x38c0558b33077a 0x2e00785310382 0x17c4350801f1665) (w 0xbe2014c12301a6 0x73a020c0ab01c6 0x744264885115d2 0x1045998333077a))) (q (q (w 0x2aa014c029001e 0x7442628b3300de 0xc3c011404189e2 0xa41a689c9126a) (w 0x2c02087570286 0x3c3b984b30d1a 0x6dc00487b10f16 0xa627880f48017)) (q (w 0x1060f687a717de 0xdc04b8aa50ad9 0xa43ab40378286 0x1ed440a81b5006e) (w 0x1a143de80410cd2 0xfd43d3800b03da 0x1e2c0db87730002 0x24001862f0f62))))))) (q (q (q (q (q (q (w 0x65c350400b801e 0x40728b33136a 0x14e4470400b8016 0xc340118adb06a2) (w 0x13c43ab81431316 0xc0c259868d098a 0x1ec43d3868912fe 0xc3178bc50372)) (q (w 0x9c402681b7036a 0x1e143c583030012 0x63c00781190ee6 0x1e2c1818271009a) (w 0x3c08c87730f0a 0x2462000c0010016 0x2e5a004cc5f00ee 0x442005c0010e5a))) (q (q (w 0x38c0a4400f8a7e 0x4c4599802f0182 0x7ca011c047025e 0x27c2c740298fb6) (w 0x1264541863c806f 0x3a40e04041813e 0x11e3128623007a 0x15e02381df0045)) (q (w 0x79429685e70e55 0x29141d887f51086 0x19604e863a80c7 0x1ae2248a830bce) (w 0x1122038c19f0079 0x11a039c6dd013e 0x11e312862300e2 0xf2038ca4500d5)))) (q (q (q (w 0x64c19980e30a16 0x77c02b8029033e 0x1f648b861880af 0x17042cb8057047e) (w 0xa94627807f8c12 0xf4431888bc8107 0x20c04bc7b50b1e 0xc82041c79f0f4e)) (q (w 0xde407b85991512 0x4cc2f2863300a2 0x20c33387b50b1e 0x1e2c346877b054a) (w 0x146000879f05ce 0x1e44000872d0cd2 0x1e7c3c887a7012e 0x14433580010e5a))) (q (q (w 0x1463c880010e5a 0x79408b86dd006d 0xde117879f0f4e 0x79436981670025) (w 0xdc2c785e70bca 0x1e443c58c4f00a2 0x146000872d0f3e 0x2042023c04700ad)) (q (w 0xde42f3832104da 0x6bc11f8a830892 0x1dea02bc127054a 0x11c02b80838cd2) (w 0x134c0f288370f6a 0x1e443c5868d0f4e 0xb9c000872d0f3e 0x291c3b9405780a2))))) (q (q (q (q (w 0x57c436804d0122 0x179440883cb02da 0x163c2cd859d0bce 0x25e3e187910f6a) (w 0x1ca02bc66700ad 0x11c0418355035e 0x1e2c3d381e5022e 0x144000872d0f3e)) (q (w 0x14404b866700ae 0x1cb43cf87c30016 0x1a24031400b8002 0x1e7c3e187910d1a) (w 0x157400587850002 0x1460978c228017 0x1bb436e8355011d 0x24415484b880af))) (q (q (w 0x2e00581b680c7 0x2242020c7230081 0x121c2c1841b0a62 0xe9c16987611186) (w 0x2405a80bd0172 0x5b4523827b0b1e 0x1ef43e187a7115e 0x1754197800b0f16)) (q (w 0x26419800111ba 0x5ba039c1171445 0x38425c868512f2 0x4645cb85910766) (w 0x1e2c3de879f0ee6 0x1ef42eb87c28107 0x434680090106 0x1c7c39340098aba)))) (q (q (q (w 0x166c0c680950932 0x199c16f87b50c6e 0x1f0c2eb8b970766 0x2426587bd0f3e) (w 0x2c1fa855d0002 0x64c01e40099742 0x38c011850b1246 0xcbc41984250bf2)) (q (w 0x1294097845e8047 0x1b4c04f886e8107 0x19204ac7d10dba 0x24e2f380658126) (w 0x1f6c014802d1845 0x27c437861e8053 0x20cc3b9402d9446 0x3cc12a80978fb6))) (q (q (w 0x291404686dd0082 0x157403f87b50c26 0x45c007837c80ff 0xcbc0bb8bb6801f) (w 0x18cc04485288133 0x1b9429f800f09a2 0x95452280950da2 0x1e9c3cf899b1326)) (q (w 0x288c02040898c26 0x93400786dd006a 0x8c04c81270ec2 0x1ed430980890ee6) (w 0x266c03f877b0cd2 0x17041fa855d0d1a 0x3e17387a70f3e 0x12e4419805d0ee5)))))) (q (q (q (q (q (w 0x1e7c079851d0fb6 0x140a011c0470002 0x35c0b98a6902fa 0x20cc37786bd0ee6) (w 0x27c045846907a6 0x59453984cf0baa 0x49c011806b0a7a 0xfd42ae8047047e)) (q (w 0x1f0c3cf878b0016 0x14a011c2e70002 0x2343388ab504aa 0x20641768021148a) (w 0x166c15686b11126 0x157401187b501aa 0x3c3d3879f07ea 0x2c004878b0f86))) (q (q (w 0x288c04a40238002 0xc440324047806a 0x2bda029c2491496 0x13403d84f70596) (w 0x296c53484d10eae 0x1bfc37281a10a7e 0x291412a86d30da2 0x2643b98053008e)) (q (w 0xfd42ae868d0372 0x8440c877b05ce 0x11a029c7a70f3e 0x9340ca806500e6) (w 0x206401080530ec2 0x1dec33487b501aa 0xfd42ae800f0046 0x1e2c00485c10016)))) (q (q (q (w 0x43e187a70f3e 0x8943ab400f85ce 0x46410682bb065e 0x1e2c0db8009001e) (w 0x245c0998094801f 0x2f9c3bd8a23011a 0x10b41f940238f16 0x6ac22f841b008f)) (q (w 0x13dc036801b094a 0x26643ed87730eae 0xecc02080f312f6 0xb400c8037074e) (w 0xa5437086dd0d9e 0x1e7c4cd860907ea 0x19a43da86130f4e 0x2ef2016c1b90aba))) (q (q (w 0x12e42c8804d02da 0xecc34482a9155a 0x157434682c100f2 0x29141548170806f) (w 0xdc3b983030d12 0xb41a98a230266 0x15743c2879f0d1a 0x2540128040805b)) (q (w 0x28941bf40258dba 0x4540884037860e 0xdc012835306fa 0x184c0168761049a) (w 0x266c01186690f6a 0x1e2c00583f50aba 0x43e187a70f3e 0x23403840238f0a))))) (q (q (q (q (w 0x1e2c5f3877b1446 0x1b400d85e8805b 0x166c3ab83c709ee 0x19a400c87b51332) (w 0x93437087610d9e 0xdc3b983a706a2 0x1c44bd81e51446 0x24a00cc3f50aba)) (q (w 0x308a01bc887049a 0x1a243a085d50106 0xecc36986ff0342 0xa141608079074e) (w 0x293452280628083 0x1043b983030d12 0x1ed406a82ad0266 0x288c01b87610cd2))) (q (q (w 0xb400c803106a6 0x2c1fa855d0d1a 0x1f0c3d3879f0f16 0x3c01187850002) (w 0x17c25c40198012 0x1a2432282a9109a 0x1b4c36a86f10dd6 0x1dec511875d0116)) (q (w 0x8e3c2878b17ce 0x8c33488190f69 0x59453985e70bca 0x1e7c2ae868d0032) (w 0x3c00087c30f4e 0x106c2188046801f 0x17dc03c83a708be 0x19a400d806d094a)))) (q (q (q (w 0xa943ab877b09ee 0xa5c08c820d0576 0x6dc3c5879f001e 0x3e004800b0002) (w 0x25e404b40198cce 0x8e000879f01e6 0x21c3198a0d0b1d 0xa2c1be8203033a)) (q (w 0xd5c089813f0096 0x15743088023004a 0x1dec358879f07ea 0x43e180190f6a) (w 0x1092011c00b0012 0x2084285836d0256 0x291c13d82d300ee 0xb6000832f02ee))) (q (q (w 0x17542f28091184d 0x166c449818d07aa 0x21c43a85288063 0x941ab828b0146) (w 0xb43b989790062 0x201c01083c70ec2 0x1ac401180d50b36 0x138c1fa855d0ef6)) (q (w 0x43cf800b0f86 0x643da8009001e 0x2c12004c00f0cd6 0x1f4401286f712f6) (w 0x21c18381a68033 0x164400c8113027e 0x33c55681ff0b1e 0x1844344816b0382)))))))) (q (q (q (q (q (q (q (w 0x245c33387b5033a 0x1e7c3e183f50aba 0x1dec468887117ce 0x3c00080090f0a) (w 0x1a240b540198016 0x1ed42cd83c709b2 0x21c403d80190cce 0x2c00784e30ef6)) (q (w 0x3c33580090f0a 0x3c335821f0f16 0x2cbc004c1b70f16 0x26e2007cba10017) (w 0x264436840198a3a 0xd411780388043 0x22dc1384023822e 0x962c8858f01c2))) (q (q (w 0x1cf2016c1b50e79 0x25ec0da8025089e 0x18bc346800b0f0a 0x1e2c2f885c10d52) (w 0x1dcc08c80010f3e 0x6dc00780091672 0x197a001c0030013 0x177c010400b8bc2)) (q (w 0x50c07689a4801f 0x50c04280a88043 0xc61698b42804b 0x6e401280358eae) (w 0x162406d8aea804b 0x6440ac40378142 0xa2c144800b0116 0x257c030800b854a)))) (q (q (q (w 0x741aa81248073 0xe429181411446 0x18fc0128761006e 0xc3178269065e) (w 0x243d889530f7a 0x1dec15280010f3e 0x158413940258f16 0x2414544837d0332)) (q (w 0x1b4436986dd02ce 0x943b989bb036a 0x2e843d3828f0a72 0x1e7c00487b112a6) (w 0x1e2c3bd82a50002 0x213c2af8c46806f 0x5a01cc3b10fea 0x199c01b4017896a))) (q (q (w 0x1ca43678016806f 0x1b5402d859304de 0x26ec0838179004e 0x19a401b401792a6) (w 0xde2f08ad0804f 0x10619086d916bd 0x1642b7808102f5 0x1d32023c1430a46)) (q (w 0x1b4c0dc87f313a6 0x1dec46680470082 0x1ed40a180370bbe 0x132c3cf868d0cd6) (w 0x2692023c2e704d2 0x1b4c3d381cd1342 0x76c02380370642 0x1ed42ef868d0286))))) (q (q (q (q (w 0x72023c2690f3e 0x1f44430872912ea 0x7629d866f0d92 0x1fcc0e28c5b13b1) (w 0x1e9c335877b0e9a 0x1d844af8b6f003a 0x18bc02387570062 0x18fc34387b50bbe)) (q (w 0xaec01a40478f3e 0xc0008047041a 0xd600487b10f16 0x13340cd8a3f0d89) (w 0x185c116859d055a 0x1b5429d801d01b2 0x3c37789910bbe 0x11ac2cd401d9376))) (q (q (w 0x94442986dd0c2a 0x1e9c335877b119a 0x1c243668039003a 0x3c36c86d3002e) (w 0x2ee43b989bb1322 0x177c5d08687006a 0xc31780270f6a 0x243d887bd0f16)) (q (w 0x1dea00ec0010f3e 0x19ac0208aa500ea 0x2a1c346856d006e 0xb9c3cf85df04d2) (w 0x16d400d8264804f 0x133c1d3872d078e 0x1b433587a700f2 0xaec15287570ef6)))) (q (q (q (w 0x1e2c0018297041a 0x70a01ac0010f3e 0x235c535800b050e 0xc4012876107a6) (w 0x2fbc045828f1112 0x134426786690ef6 0x2a1c00186670f4e 0x254c5d082690f16)) (q (w 0x1ec43de801d006a 0x2e000879f0012 0x2a1c44480230041 0x863da866f12a6) (w 0x1b4419081890db9 0xc43b0895f16de 0x1a3433780210eae 0x1ed44a98269150e))) (q (q (w 0x201c30a88608043 0x1d843bd895f16de 0x50c3ab80310cd6 0x1ed401087a7004e) (w 0x1a1c4a9863f0016 0xc31780351742 0x243d887bd0f16 0x2e00e80010f3e)) (q (w 0x15c1368a4b1511 0xf4c26985930fa2 0x1b443cf8671141a 0x1e9c04581b50da6) (w 0xf7401980ae8043 0x164c4088591096a 0x84002817314d2 0x19a43bd828f1112)))))) (q (q (q (q (q (w 0x1c6c26784d10b2e 0x2a1c3d381b50da2 0x1ec400e879f12a6 0x245dc80010f16) (w 0x16333800b0ee6 0x16d4165867b0485 0x1dec047801b0b3a 0x189c3ab86170ec2)) (q (w 0x4ec0a18861002e 0x19bc3c88aa50ada 0x18bc3d384d1108e 0x3c37685df1322) (w 0xaba007c79f150e 0x107a010c05b10da 0x139400d80910236 0x1e441e383d50b6a))) (q (q (w 0x18540e5859b1126 0x233412888530fa2 0x1d5c00987610c5e 0x1c2400780170042) (w 0x177c4c886d90da6 0x2ee43b980050f6a 0x18bc00e8a870016 0x1ec43de878b0006)) (q (w 0x1a14000879f0012 0x2852002c1b70f7a 0x142f8861b00a2 0x209c060400b8006) (w 0x29845728b3305f2 0x172c09781fb001a 0x1400185f10c36 0x24034800b178a)))) (q (q (q (w 0x1b62005c0050006 0x26ec59586db148a 0x1a341738ac10ee6 0x1642007c2a50b82) (w 0xdea009c2150e7a 0x4a00bc141060e 0x1cf42c7401392a6 0xc0c52281710dc6)) (q (w 0x1cfc0ce80170026 0x2f9c3c2813301de 0xa9400587b5001e 0x1e2c3cf87b10ef6) (w 0x18bc00480010d1a 0x2e00285c10006 0xf4017816101f5 0xbe417e836b03de))) (q (q (w 0x3400f815b1666 0x7a4611400d8be2 0xac014400f8be2 0x4a409040139846) (w 0x3c0978013165a 0x1400185f11846 0x14a44a9873c801f 0x25e4181827100aa)) (q (w 0x3c5dc8773036a 0x1a343cf87b10f0a 0x170431780090002 0xc002800b001a) (w 0x12005c1b70f16 0x1a243c280031582 0xb42c8400d8016 0x1704317812701c2))))) (q (q (q (q (w 0x12dc4a880190f16 0x1e7c3d887730a22 0xc00280010d1a 0x6dc00680090016) (w 0x242c5378ba08003 0x1312001c0010d5a 0x1092002c4c10076 0x419480cd03e2)) (q (w 0x1141dc80de8013 0x23b433484250992 0x4388835f0652 0x7a2005c71110a2) (w 0x1f6c01785cb0906 0x19c07480e3007a 0x1c4459f8a2703ea 0x289a006c00106be))) (q (q (w 0x60a007c00106be 0x21140ec401382c6 0xe24100812f0472 0x5e000881b0676) (w 0x18f448b891f1211 0x200ec49710b2 0x1c06285d5159e 0x199c063401f8006)) (q (w 0x240008045000a 0x3940d880068043 0xba402140238002 0x1d02012c04f139e) (w 0x7540d1881b10ea 0x27a013c0010b2e 0x9c3da800709f2 0xd6c1ac828d004a)))) (q (q (q (w 0x8c3d3825f010a 0x6e43d8877b0042 0x7c0048785061a 0x1f0c001812d0eae) (w 0x6a425e40218ee6 0x1e7c011c00700b6 0x1f0c3b9812d0042 0x2f12010c0030eae)) (q (w 0xc00f80210012 0x1f41028956803f 0x297c4db88350922 0x7b43c881af092e) (w 0x1092010c7a70c5a 0x13c400d80cb0716 0x22d403d8021023a 0xdc44b0811f0f4e))) (q (q (w 0x1dec09687b10f86 0xb6405085c10006 0x1a2410540218002 0x144402a84b70fc6) (w 0x843cf801912a2 0x1ec400083710d1a 0x863b98003025a 0x41b8868d0415)) (q (w 0x1d84096817902c6 0x8600187730042 0x1241d780110185 0x53c037810d003a) (w 0x1a8421285d501e6 0x11424b81d51036 0x1dec00083710f22 0x74440d84248023))))))) (q (q (q (q (q (w 0xb64008801d823a 0x47c0048bc50372 0xc09687b10002 0x4601087c30ee6) (w 0x7041ad85310301 0x40403d879704b2 0xb6405083710192 0x17942ee804d0036)) (q (w 0x1ed40038b2b0d62 0x1f0c3d884e50cce 0x2422012c78512f6 0x91c4828abf03fa) (w 0x1f431c40278372 0x1ec4e8402982ca 0x1340a586dd11ee 0x255c2ee803d11ae))) (q (q (w 0x17542f3809f03ee 0x16bc2ed80270052 0xa3c0bf89530f6a 0x1e4400d80250f4e) (w 0x243c2897b035a 0x41b8868d05b2 0x1dcc3bd812d0f62 0x8405085c10f86)) (q (w 0xc00f80110f3e 0x2400987608013 0x4b400083710d1a 0x1a004c7730006) (w 0x24008c7bd0bae 0xfa004c7c30006 0x1ed4595881907ae 0x296c52e88b50cd2)))) (q (q (q (w 0x6e433581350f4e 0x4e3b98757056a 0x12005c00b0001 0xef440d4005818e) (w 0x1c2ea86a1030a 0x2f143358013000a 0x243e180010016 0x1d5c15a80030f62)) (q (w 0xc3e180110ee6 0xad401187c2800b 0x1dcc3ab80050f3e 0x7402240058006) (w 0x4e000800b8cd2 0x1d8c47686690365 0x2f14194835f001e 0x1ec445a807b0026))) (q (q (w 0x1408f87a70012 0x2f12007c0030002 0x4007800d0016 0x4400280090006) (w 0xffa005c7c30006 0x19ac3d381ed1326 0x2841b880190a22 0x170434681ac801f)) (q (w 0x1a6400b86a08027 0x17540068001058e 0x4c3c8801b000e 0x240028773001e) (w 0x1ec4005879f0002 0x60a002c7c30006 0x143b0816303c2 0x1dcc00083710d1a))))) (q (w 0xc3e180110006 0x1a842ea8006800b 0x400283390006 0x62fe80008007) (w 0x540008003036d 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h52 h58 h59 h61 h63 h64 h110 h114 h123 h127 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u6 Z1069 6),(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2801 u114 114)⟩,⟨Z480,(R (R Z1320 u89 89) u122 122),(R u71 Z2003 71),(R u61 (R u57 Z3111 57) 61)⟩,⟨(R u70 Z661 70),Z1481,Z2276,Z3505⟩,⟨Z873,Z1620,(R Z2482 u110 110),Z4086⟩⟩,⟨⟨(R u6 Z261 6),Z1110,Z1850,Z2838⟩,⟨Z527,Z1380,Z2043,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u71 Z720 71),Z1506,Z2341,Z3670⟩,⟨(R Z919 u3 3),(R u65 Z1673 65),(R u123 Z2625 123),Z4123⟩⟩,⟨⟨(R u1 Z370 1),(R u71 Z1155 71),(R Z1902 u69 69),Z2890⟩,⟨Z572,Z1403,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3319⟩,⟨Z755,Z1526,(R Z2406 u63 63),Z3825⟩,⟨Z963,(R (R Z1743 u66 66) u114 114),Z2700,Z4163⟩⟩,⟨⟨(R Z443 u2 2),Z1207,Z1958,(R u123 (R u121 Z3027 121) 123)⟩,⟨Z613,Z1422,Z2253,Z3385⟩,⟨(R u1 Z804 1),Z1562,Z2439,(R (R Z4047 u63 63) u127 127)⟩,⟨Z1002,Z1774,(R u50 Z2760 50),Z1002⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u6 Z1076 6),Z1830,Z2806⟩,⟨Z487,(R (R (R Z1344 u25 25) u59 59) u155 155),Z2013,(R u61 (R u57 Z3124 57) 61)⟩,⟨(R u70 Z673 70),Z1485,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3550⟩,⟨(R (R Z896 u66 66) u114 114),Z1628,Z2486,Z4099⟩⟩,⟨⟨(R u70 Z277 70),(R u7 Z1122 7),Z1879,(R Z2854 u127 127)⟩,⟨(R (R Z552 u44 44) u140 140),Z1384,Z2051,Z3304⟩,⟨(R u71 Z727 71),Z1511,Z2348,Z3696⟩,⟨Z928,(R u50 Z1696 50),(R Z2643 u113 113),Z4132⟩⟩,⟨⟨(R u65 Z405 65),Z1172,(R u6 Z1920 6),Z2899⟩,⟨Z577,Z1408,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3328⟩,⟨Z769,Z1531,Z2412,Z3867⟩,⟨Z978,Z1748,Z2742,Z978⟩⟩,⟨⟨Z454,Z1269,(R u7 Z1971 7),(R u123 (R u121 Z3040 121) 123)⟩,⟨Z622,Z1431,Z2260,Z3413⟩,⟨(R u65 Z830 65),Z1571,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4053⟩,⟨Z1034,Z1780,Z2768,Z1034⟩⟩⟩,⟨⟨⟨Z141,(R u70 Z1093 70),Z1837,Z2812⟩,⟨Z501,(R u123 Z1355 123),Z2022,(R u61 Z3167 61)⟩,⟨(R u7 Z691 7),Z1493,Z2330,Z3613⟩,⟨Z900,Z1636,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R (R Z4112 u63 63) u127 127)⟩⟩,⟨⟨(R u7 Z295 7),(R u71 Z1139 71),Z1884,Z2862⟩,⟨Z560,Z1388,(R Z2061 u72 72),Z3308⟩,⟨Z735,Z1516,Z2382,Z3752⟩,⟨Z937,(R u50 Z1707 50),Z2690,(R (R Z4146 u63 63) u127 127)⟩⟩,⟨⟨Z425,(R Z1186 u8 8),(R u6 Z1925 6),Z2903⟩,⟨Z581,Z1414,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3372⟩,⟨Z778,Z1536,Z2421,Z4027⟩,⟨Z986,Z1754,(R (R Z2751 u113 113) u125 125),Z986⟩⟩,⟨⟨Z463,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u71 Z1988 71),(R u123 Z3083 123)⟩,⟨(R Z632 u69 69),Z1457,Z2264,Z3470⟩,⟨(R u50 Z852 50),Z1587,Z2467,Z4061⟩,⟨Z1041,(R Z1796 u67 67),Z2781,Z1041⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u70 Z1100 70),Z1846,(R Z2832 u63 63)⟩,⟨Z510,Z1376,(R Z2033 u8 8),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u7 Z704 7),Z1499,Z2334,Z3641⟩,⟨Z909,Z1640,Z2613,Z4118⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1148 71),Z1892,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z567,Z1393,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R Z3313 u127 127)⟩,⟨Z746,Z1520,Z2387,Z3811⟩,⟨Z951,Z1721,(R Z2694 u114 114),Z4159⟩⟩,⟨⟨Z434,Z1198,(R u70 Z1944 70),Z2908⟩,⟨(R Z604 u5 5),Z1418,(R Z2218 u105 105),Z3378⟩,⟨(R Z789 u72 72),Z1545,(R Z2433 u127 127),Z4032⟩,⟨Z998,Z1763,Z2756,Z998⟩⟩,⟨⟨(R Z472 u66 66),Z1312,(R u71 Z1997 71),(R u123 Z3088 123)⟩,⟨(R u6 Z648 6),(R (R Z1477 u89 89) u125 125),Z2268,Z3491⟩,⟨(R u50 Z860 50),(R (R Z1609 u64 64) u160 160),Z2471,Z4074⟩,⟨(R Z1051 u69 69),Z1806,Z2788,(R Z1051 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u6 Z1071 6),(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2802 u114 114)⟩,⟨Z481,(R Z1321 u122 122),(R u71 Z2004 71),(R u61 (R u57 Z3112 57) 61)⟩,⟨(R u70 Z664 70),Z1482,(R (R Z2298 u41 41) u173 173),Z3524⟩,⟨Z876,Z1621,(R Z2483 u110 110),Z4088⟩⟩,⟨⟨(R u6 Z262 6),(R u7 Z1116 7),Z1851,Z2844⟩,⟨Z528,Z1381,Z2045,Z3301⟩,⟨(R u71 Z721 71),Z1508,Z2342,Z3689⟩,⟨(R Z921 u3 3),(R u65 Z1679 65),(R u123 Z2628 123),Z4129⟩⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R u71 Z1156 71),(R Z1904 u69 69),Z2893⟩,⟨Z574,Z1404,(R (R Z2165 u105 105) u110 110),Z3320⟩,⟨Z758,Z1528,(R Z2408 u63 63),Z3854⟩,⟨(R (R Z973 u52 52) u148 148),(R (R Z1744 u66 66) u114 114),(R (R Z2723 u49 49) u181 181),(R (R Z4164 u63 63) u127 127)⟩⟩,⟨⟨Z450,(R Z1210 u72 72),(R u7 Z1965 7),(R u123 (R u121 Z3028 121) 123)⟩,⟨Z616,Z1424,Z2254,Z3386⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z1563,Z2444,Z4048⟩,⟨Z1003,Z1775,(R u50 Z2764 50),Z1003⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u6 Z1077 6),Z1831,Z2807⟩,⟨Z490,(R (R (R Z1345 u25 25) u59 59) u155 155),Z2016,(R (R u61 Z3129 61) u63 63)⟩,⟨(R u70 Z676 70),Z1486,(R (R Z2326 u110 110) u125 125),Z3551⟩,⟨(R (R Z897 u66 66) u114 114),Z1629,(R Z2487 u110 110),(R (R Z4101 u63 63) u127 127)⟩⟩,⟨⟨(R u70 Z278 70),(R u7 Z1127 7),Z1880,(R Z2857 u127 127)⟩,⟨(R (R Z553 u44 44) u140 140),Z1385,Z2054,Z3305⟩,⟨(R u71 Z729 71),Z1512,Z2351,Z3746⟩,⟨Z929,(R u50 Z1699 50),Z2679,Z4138⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1178,(R u6 Z1921 6),Z2900⟩,⟨Z578,Z1409,Z2170,Z3351⟩,⟨Z771,Z1533,Z2413,Z3868⟩,⟨Z979,Z1749,(R (R Z2747 u113 113) u125 125),Z979⟩⟩,⟨⟨Z457,Z1280,(R u7 Z1976 7),(R u123 (R u121 Z3041 121) 123)⟩,⟨Z625,(R u61 Z1437 61),Z2261,Z3415⟩,⟨(R (R Z840 u89 89) u113 113),Z1572,(R (R Z2459 u64 64) u176 176),Z4057⟩,⟨Z1035,Z1784,(R u50 Z2770 50),Z1035⟩⟩⟩,⟨⟨⟨Z161,(R u70 Z1095 70),Z1839,Z2813⟩,⟨Z504,Z1365,Z2023,(R u61 Z3168 61)⟩,⟨(R u7 Z694 7),Z1494,Z2331,Z3632⟩,⟨Z902,Z1637,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z4113⟩⟩,⟨⟨(R u7 Z297 7),(R u71 Z1142 71),Z1886,Z2863⟩,⟨Z564,Z1390,Z2117,Z3309⟩,⟨Z739,Z1517,Z2383,Z3754⟩,⟨(R Z947 u67 67),(R u50 Z1710 50),Z2691,Z4155⟩⟩,⟨⟨Z428,Z1191,(R u70 Z1935 70),Z2905⟩,⟨Z587,Z1415,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3373⟩,⟨Z781,Z1537,(R Z2429 u127 127),Z4028⟩,⟨Z990,Z1757,(R (R Z2752 u113 113) u125 125),Z990⟩⟩,⟨⟨Z466,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u71 Z1991 71),(R u123 Z3084 123)⟩,⟨Z633,Z1462,Z2265,Z3472⟩,⟨(R u50 Z854 50),Z1589,Z2468,(R (R Z4062 u63 63) u127 127)⟩,⟨Z1043,(R Z1798 u67 67),Z2782,Z1043⟩⟩⟩,⟨⟨⟨Z187,(R u70 Z1102 70),Z1847,Z2833⟩,⟨(R Z524 u67 67),Z1377,(R Z2034 u8 8),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u7 Z706 7),Z1500,Z2335,Z3642⟩,⟨Z911,(R u1 Z1644 1),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z4119⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z1150 71),Z1895,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z568,Z1394,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R Z3315 u127 127)⟩,⟨Z749,Z1522,Z2389,Z3816⟩,⟨Z952,Z1724,(R Z2695 u114 114),Z4160⟩⟩,⟨⟨Z437,Z1200,(R u70 Z1947 70),Z2909⟩,⟨Z609,Z1419,Z2250,Z3380⟩,⟨(R Z790 u72 72),Z1546,(R Z2434 u127 127),Z4035⟩,⟨Z999,(R Z1768 u3 3),Z2757,Z999⟩⟩,⟨⟨Z474,(R (R Z1317 u89 89) u122 122),(R u71 Z1999 71),Z3095⟩,⟨(R u6 Z650 6),(R Z1478 u125 125),Z2269,Z3495⟩,⟨(R u50 Z863 50),(R (R Z1610 u64 64) u160 160),Z2478,(R (R Z4076 u63 63) u127 127)⟩,⟨(R Z1053 u69 69),Z1812,Z2793,(R Z1053 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u6 Z1073 6),Z1827,(R Z2804 u114 114)⟩,⟨Z484,Z1322,Z2005,(R u61 (R u57 Z3122 57) 61)⟩,⟨(R u70 Z667 70),Z1483,Z2317,Z3545⟩,⟨Z882,Z1623,(R Z2484 u110 110),(R (R Z4089 u63 63) u127 127)⟩⟩,⟨⟨(R u6 Z263 6),(R u7 Z1118 7),Z1852,Z2845⟩,⟨(R (R Z550 u44 44) u140 140),Z1382,Z2048,Z3302⟩,⟨(R u71 Z723 71),Z1509,Z2343,Z3690⟩,⟨Z925,(R (R Z1687 u105 105) u113 113),(R u123 Z2629 123),Z4130⟩⟩,⟨⟨(R u65 Z396 65),Z1158,Z1905,Z2896⟩,⟨Z575,Z1406,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3321⟩,⟨(R Z760 u8 8),Z1529,Z2409,Z3865⟩,⟨(R (R Z975 u52 52) u148 148),(R (R Z1745 u66 66) u114 114),Z2729,(R (R Z4166 u63 63) u127 127)⟩⟩,⟨⟨Z451,(R Z1212 u72 72),(R u7 Z1967 7),(R u123 (R u121 Z3029 121) 123)⟩,⟨Z618,Z1426,Z2258,Z3388⟩,⟨(R u65 Z821 65),Z1565,Z2450,Z4050⟩,⟨(R Z1025 u5 5),Z1777,(R u50 Z2765 50),(R Z1025 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u70 Z1089 70),Z1832,Z2809⟩,⟨Z493,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2017,Z3158⟩,⟨(R Z682 u110 110),Z1487,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3602⟩,⟨Z898,Z1634,(R u50 Z2560 50),Z4110⟩⟩,⟨⟨(R u70 Z279 70),(R u7 Z1129 7),Z1881,(R Z2858 u127 127)⟩,⟨Z554,Z1386,(R Z2059 u72 72),Z3306⟩,⟨(R u71 Z730 71),Z1513,Z2353,Z3749⟩,⟨Z931,(R u50 Z1701 50),Z2680,(R (R Z4139 u63 63) u127 127)⟩⟩,⟨⟨Z421,Z1181,(R u6 Z1923 6),Z2901⟩,⟨Z579,Z1412,Z2188,Z3352⟩,⟨Z775,Z1534,Z2415,Z3871⟩,⟨Z982,Z1751,(R (R Z2748 u113 113) u125 125),Z982⟩⟩,⟨⟨Z459,Z1286,(R u7 Z1977 7),(R (R u123 Z3050 123) u127 127)⟩,⟨(R Z627 u69 69),(R (R Z1449 u25 25) u157 157),Z2262,Z3422⟩,⟨Z845,(R Z1585 u127 127),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4058⟩,⟨Z1037,Z1786,(R u50 Z2771 50),Z1037⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u70 Z1097 70),Z1841,Z2818⟩,⟨Z506,(R Z1369 u89 89),Z2025,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z695 7),Z1496,Z2332,Z3635⟩,⟨Z905,Z1638,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4114⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u71 Z1144 71),Z1889,Z2875⟩,⟨Z565,Z1391,Z2135,Z3310⟩,⟨Z743,Z1518,Z2384,Z3756⟩,⟨(R Z949 u67 67),(R Z1715 u2 2),Z2692,(R (R Z4157 u63 63) u127 127)⟩⟩,⟨⟨Z431,Z1194,(R u70 Z1938 70),Z2906⟩,⟨Z592,Z1416,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3375⟩,⟨Z784,Z1539,(R Z2431 u127 127),Z4029⟩,⟨Z994,Z1758,Z2753,Z994⟩⟩,⟨⟨(R Z468 u66 66),(R (R Z1295 u58 58) u154 154),(R u71 Z1993 71),(R u123 Z3085 123)⟩,⟨(R u6 Z644 6),Z1468,Z2266,Z3488⟩,⟨Z856,Z1595,Z2469,Z4064⟩,⟨Z1045,Z1799,Z2783,Z1045⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u70 Z1103 70),Z1848,Z2835⟩,⟨(R Z525 u67 67),Z1378,Z2038,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨(R Z709 u143 143),Z1502,Z2336,Z3644⟩,⟨Z913,(R (R (R Z1661 u41 41) u49 49) u161 161),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z4121⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u71 Z1152 71),(R Z1900 u69 69),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z569,Z1395,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3317⟩,⟨Z751,Z1523,Z2393,Z3817⟩,⟨Z954,Z1730,(R Z2697 u114 114),(R (R Z4161 u63 63) u127 127)⟩⟩,⟨⟨Z440,Z1202,(R u70 Z1950 70),Z2910⟩,⟨Z610,Z1420,Z2251,Z3382⟩,⟨Z792,(R Z1560 u63 63),Z2435,Z4043⟩,⟨Z1000,(R Z1769 u3 3),(R u50 Z2758 50),Z1000⟩⟩,⟨⟨Z477,(R (R Z1318 u89 89) u122 122),(R u71 Z2000 71),(R Z3104 u122 122)⟩,⟨(R u6 Z651 6),(R (R Z1479 u89 89) u125 125),Z2271,Z3498⟩,⟨(R Z866 u2 2),(R (R Z1612 u64 64) u160 160),Z2480,Z4079⟩,⟨Z1057,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2794,Z1057⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u6 Z1074 6),Z1828,(R Z2805 u114 114)⟩,⟨Z486,Z1339,Z2011,(R u61 (R u57 Z3123 57) 61)⟩,⟨(R u70 Z670 70),Z1484,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3546⟩,⟨(R (R Z894 u66 66) u114 114),Z1626,(R Z2485 u110 110),Z4098⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u7 Z1120 7),(R Z1874 u5 5),(R Z2853 u127 127)⟩,⟨(R (R Z551 u44 44) u140 140),Z1383,Z2049,Z3303⟩,⟨(R u71 Z726 71),Z1510,Z2345,Z3691⟩,⟨Z926,Z1693,Z2639,(R (R Z4131 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z399 65),Z1163,(R u6 Z1918 6),Z2897⟩,⟨Z576,Z1407,(R (R Z2167 u105 105) u122 122),Z3327⟩,⟨(R Z761 u8 8),Z1530,Z2410,Z3866⟩,⟨(R (R Z977 u52 52) u148 148),Z1746,Z2736,(R (R Z4167 u63 63) u127 127)⟩⟩,⟨⟨Z453,(R Z1213 u72 72),(R u7 Z1968 7),(R u123 (R u121 Z3039 121) 123)⟩,⟨Z619,Z1428,Z2259,Z3390⟩,⟨(R u65 Z824 65),Z1566,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4051⟩,⟨Z1032,Z1778,(R u50 Z2766 50),Z1032⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u70 Z1091 70),Z1833,Z2810⟩,⟨(R Z495 u3 3),(R (R Z1347 u59 59) u155 155),Z2019,(R u61 Z3166 61)⟩,⟨Z686,Z1492,(R (R Z2328 u105 105) u125 125),Z3611⟩,⟨Z899,Z1635,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z4111⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u7 Z1130 7),Z1883,Z2859⟩,⟨Z557,Z1387,(R Z2060 u72 72),Z3307⟩,⟨(R u71 Z732 71),Z1514,Z2354,Z3750⟩,⟨Z935,(R u50 Z1705 50),Z2683,Z4145⟩⟩,⟨⟨Z424,(R Z1184 u8 8),(R u6 Z1924 6),Z2902⟩,⟨Z580,Z1413,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3353⟩,⟨Z777,Z1535,Z2419,Z3872⟩,⟨Z983,Z1752,(R Z2750 u125 125),Z983⟩⟩,⟨⟨Z460,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u7 Z1978 7),Z3052⟩,⟨(R Z628 u69 69),Z1456,Z2263,Z3441⟩,⟨(R u50 Z849 50),(R Z1586 u127 127),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4059⟩,⟨Z1039,(R Z1794 u67 67),Z2777,Z1039⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u70 Z1099 70),Z1842,Z2819⟩,⟨Z507,Z1375,Z2028,Z3199⟩,⟨(R u7 Z703 7),Z1497,Z2333,Z3639⟩,⟨Z907,Z1639,Z2594,Z4115⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1146 71),Z1890,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z566,Z1392,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R Z3312 u127 127)⟩,⟨Z745,Z1519,Z2386,Z3757⟩,⟨(R Z950 u67 67),Z1720,Z2693,Z4158⟩⟩,⟨⟨Z433,Z1196,(R u70 Z1941 70),Z2907⟩,⟨(R Z601 u5 5),Z1417,(R u123 Z2202 123),Z3376⟩,⟨(R Z786 u72 72),Z1540,(R Z2432 u127 127),(R (R Z4031 u63 63) u127 127)⟩,⟨Z996,Z1760,(R u50 Z2754 50),Z996⟩⟩,⟨⟨(R Z469 u66 66),Z1307,(R u71 Z1994 71),(R u123 Z3087 123)⟩,⟨(R u6 Z647 6),(R (R Z1476 u89 89) u125 125),Z2267,Z3489⟩,⟨(R u50 Z858 50),Z1601,Z2470,Z4073⟩,⟨Z1048,Z1803,Z2787,Z1048⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1105,Z1849,Z2836⟩,⟨(R Z526 u67 67),Z1379,Z2042,(R (R Z3208 u110 110) u125 125)⟩,⟨(R u71 Z714 71),Z1505,Z2340,Z3645⟩,⟨Z916,(R u65 Z1670 65),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),(R (R Z4122 u63 63) u127 127)⟩⟩,⟨⟨Z368,(R u71 Z1153 71),(R Z1901 u69 69),Z2886⟩,⟨Z570,Z1402,Z2158,Z3318⟩,⟨Z752,Z1525,Z2395,Z3823⟩,⟨Z957,(R (R Z1742 u66 66) u114 114),(R Z2699 u114 114),Z4162⟩⟩,⟨⟨(R Z442 u2 2),Z1204,(R Z1952 u110 110),Z2911⟩,⟨Z612,Z1421,Z2252,Z3384⟩,⟨(R u1 Z795 1),Z1561,Z2437,Z4046⟩,⟨Z1001,Z1773,(R u50 Z2759 50),Z1001⟩⟩,⟨⟨Z478,(R (R Z1319 u89 89) u122 122),(R u71 Z2002 71),(R u61 (R u57 Z3110 57) 61)⟩,⟨(R u6 Z653 6),(R (R Z1480 u89 89) u125 125),Z2274,Z3500⟩,⟨Z872,(R (R Z1613 u64 64) u160 160),Z2481,Z4085⟩,⟨(R u6 Z1060 6),(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2800 u114 114),(R u6 Z1060 6)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
