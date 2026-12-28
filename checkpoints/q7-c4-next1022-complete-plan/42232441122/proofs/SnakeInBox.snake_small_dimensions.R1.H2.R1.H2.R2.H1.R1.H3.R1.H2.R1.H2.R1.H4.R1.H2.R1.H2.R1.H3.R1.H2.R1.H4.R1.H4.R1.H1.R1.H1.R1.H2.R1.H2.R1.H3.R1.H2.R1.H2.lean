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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2064519) (lf 286739) (lf 286739)) (lf 56628003282983) (lf 13624713411) (lf 131407546245323)) (node (node (lf 647215) (lf 117659824472116) (lf 647215) (lf 647215)) (lf 12684992677) (lf 113813212455107) (lf 9445818464107210014896)) (node (node (lf 87421443301523) (lf 16913186902) (lf 87421443301523) (lf 87421443301523)) (lf 105015642742935) (lf 8855446076609906933904) (lf 3244303)) (node (lf 6375612447) (lf 103916399665309) (lf 6510338079) (lf 1089543))) (node (node (node (lf 303109) (lf 14228267092) (lf 303109) (lf 303109)) (lf 8486322024707362447494) (lf 117111747289283) (lf 139104127639725)) (node (node (lf 663569) (lf 15704965174) (lf 663569) (lf 663569)) (lf 12819226795) (lf 7315529805) (lf 16712016057)) (node (node (lf 252219172996694024) (lf 16108044400) (lf 252219172996694024) (lf 252219172996694024)) (lf 35737953542169) (lf 52232641372183) (lf 3195173)) (node (lf 1318945) (lf 35738356211743) (lf 53332690051105) (lf 13422362629))) (node (node (node (lf 40134926082057) (lf 2064529) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289417) (lf 98531217785703672605851654) (lf 13503521126143398363182)) (node (node (lf 46732801122323) (lf 116561118134336) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 6375989319) (lf 141304224751809)) (node (lf 7969822186296669536392) (lf 136902151184565) (lf 119311441666201) (lf 3178821)) (node (lf 123708011454621) (lf 864796144299262110) (lf 1153045214564909216) (lf 16644087928))) (node (node (node (lf 9887797121271134814212) (lf 12483625000) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 837765199746654370) (lf 43985364615176) (lf 62129856716849)) (node (node (lf 117110136348821) (lf 136352864600136) (lf 117110136348821) (lf 117110136348821)) (lf 270246767524872212) (lf 62127843418185) (lf 3219847)) (node (lf 2214830101) (lf 105015911211163) (lf 122610245001371) (lf 3244381)) (node (lf 29140078370853) (lf 141300197744801) (lf 15638257831) (lf 13422878792)))) (node (node (node (node (lf 1335429) (lf 11275477032) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 46734143692867) (lf 130857723322538)) (node (node (lf 1695889) (lf 15704948788) (lf 1695889) (lf 1695889)) (lf 1433647) (lf 129206375243971) (lf 9445818463007429755056)) (node (node (lf 118208171548823) (lf 16107913328) (lf 118208171548823) (lf 118208171548823)) (lf 855785096552431766) (lf 6174711876) (lf 3178773)) (node (lf 6375858207) (lf 106115557138605) (lf 123710025195735) (lf 1187973))) (node (node (node (lf 1351813) (lf 1786001) (lf 1351813) (lf 1351813)) (lf 26940786663433) (lf 954875284410613892) (lf 1135039063399415980)) (node (node (lf 1712273) (lf 12886425664) (lf 1712273) (lf 1712273)) (lf 16040583343) (lf 3984911095072614334532) (lf 17181941996)) (node (node (lf 119307280507029) (lf 16913399920) (lf 119307280507029) (lf 119307280507029)) (lf 35737953443865) (lf 51682885550102) (lf 3227943)) (node (lf 35736342732825) (lf 4228309039) (lf 53332622835744) (lf 14362001413))) (node (node (node (lf 110512261243017) (lf 12483493912) (lf 110512261243017) (lf 110512261243017)) (lf 8560118005452542083208) (lf 118211393167559) (lf 132507192058063)) (node (node (lf 46732801187861) (lf 126456722931776) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607917) (lf 14966989007) (lf 141303956250849)) (node (lf 102815008792731) (lf 106115288604825) (lf 123709622493337) (lf 3162439)) (node (lf 8265006124671624773776) (lf 35738356260913) (lf 7315431461) (lf 1105937))) (node (node (node (lf 1286277) (lf 14631108648) (lf 1286277) (lf 1286277)) (lf 4094042157) (lf 128107132035269) (lf 62129789599792)) (node (node (lf 1237015) (lf 123159530176596) (lf 1237015) (lf 1237015)) (lf 103366442524836) (lf 101553901283135817486237712) (lf 3178761)) (node (lf 6241361941) (lf 103366643761306) (lf 14698496154) (lf 3318163)) (node (lf 88253503491431971867082756) (lf 141300197728417) (lf 1071984270166769830) (lf 14362402902)))) (node (node (node (node (lf 1597575) (lf 12215001142) (lf 1597575) (lf 1597575)) (lf 100616656707747) (lf 5704818755) (lf 1941613)) (node (node (lf 1433759) (lf 12483739702) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 129207314800843) (lf 1892567)) (node (node (lf 7895918115861830975622) (lf 15705309280) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772813337) (lf 119311307415701) (lf 3211543)) (node (lf 14966595743) (lf 139101174472861) (lf 123710025162911) (lf 12080021509))) (node (node (node (lf 188423) (lf 15436226662) (lf 188423) (lf 188423)) (lf 252227970163589128) (lf 56629748359235) (lf 1957999)) (node (node (lf 10134659219) (lf 1786042) (lf 10134659219) (lf 10134659219)) (lf 62126769446959) (lf 14027432133) (lf 16980476092)) (node (lf 119307817394325) (lf 106115288719541) (lf 14967038103) (lf 3244337)) (node (lf 87045020344130017658339344) (lf 106115691405487) (lf 123710025179297) (lf 15033475168))) (node (node (node (lf 237585) (lf 14630977560) (lf 237585) (lf 237585)) (lf 129204361732267) (lf 127008023109831) (lf 1080995317913796814)) (node (node (lf 99516071190675) (lf 16913006656) (lf 99516071190675) (lf 99516071190675)) (lf 8855301943827497320592) (lf 14966972615) (lf 1157563659344281824)) (node (lf 120409073885339) (lf 7084382990303170461848) (lf 136904298930377) (lf 3195211)) (node (lf 11476967587) (lf 292768064666533936) (lf 7248314404) (lf 11275395112))) (node (node (node (lf 1679517) (lf 131952670539816) (lf 1679517) (lf 1679517)) (lf 7315365933) (lf 8560262142083443769540) (lf 132507192074417)) (node (node (lf 47830836387863) (lf 136353669906516) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163456660) (lf 132506252353743) (lf 3178765)) (node (lf 12684861595) (lf 35738221977629) (lf 1567305453124878364) (lf 3342701)) (node (lf 99517413531813) (lf 9445602264933595545776) (lf 136905372803273) (lf 15436144742)))) (node (node (node (node (lf 873787397950718084) (lf 12886089792) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875314855) (lf 5704884293) (lf 139104396091627)) (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 1679437) (lf 2039929)) (node (node (lf 1253401) (lf 15705358438) (lf 1253401) (lf 1253401)) (lf 66524816023607) (lf 118761551593620) (lf 3178785)) (node (lf 12819095703) (lf 9298023808194401632412) (lf 1008928926440472734) (lf 1523717))) (node (node (node (lf 1237127) (lf 16107315312) (lf 1237127) (lf 1237127)) (lf 128105521160359) (lf 47834057990211) (lf 7584211023)) (node (node (lf 1220629) (lf 16107651184) (lf 1220629) (lf 1220629)) (lf 91880723694654925561987088) (lf 1695823) (lf 7449862207)) (node (lf 101715631349897) (lf 106115288719513) (lf 136903762043093) (lf 3309885)) (node (lf 123705863954585) (lf 105015911309487) (lf 123709622460577) (lf 1917061))) (node (node (node (lf 368645) (lf 136349643374616) (lf 368645) (lf 368645)) (lf 102816082649251) (lf 1646665) (lf 1076488969238724782)) (node (node (lf 117110136283283) (lf 123158724870216) (lf 117110136283283) (lf 117110136283283)) (lf 32989107363876) (lf 1712209) (lf 1157561459784024256)) (node (lf 120409073868947) (lf 9150449853405299277976) (lf 9150593986187843240136) (lf 3244369)) (node (lf 29139809902627) (lf 106115691421873) (lf 7382818854) (lf 1523719))) (node (node (node (lf 385041) (lf 12483723316) (lf 385041) (lf 385041)) (lf 15906218155) (lf 8560262142083443769480) (lf 141303419314385)) (node (node (lf 47832446984211) (lf 126458199326806) (lf 47832446984211) (lf 47832446984211)) (lf 34088619008022) (lf 132506252353737) (lf 3293453)) (node (lf 846764701413228692) (lf 106115557187757) (lf 53332690001999) (lf 3252619)) (node (lf 1368103) (lf 9445602263833815416992) (lf 1117024664621465800) (lf 16107233392))))) (node (node (node (node (node (lf 548899) (lf 10200743953) (lf 548899) (lf 548899)) (lf 56628540153895) (lf 13624729795) (lf 130307900137643)) (node (node (lf 9961593105864873607174) (lf 14631206964) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218149) (lf 120410416455883) (lf 8892402629997261095088)) (node (node (lf 100615582834835) (lf 15034171488) (lf 100615582834835) (lf 100615582834835)) (lf 12819292327) (lf 8855446076609772716176) (lf 3260687)) (node (lf 6375596059) (lf 139100906021045) (lf 6376054863) (lf 1106053))) (node (node (node (lf 565253) (lf 14362001425) (lf 565253) (lf 565253)) (lf 8486322024707295297670) (lf 117111747322053) (lf 139104396091597)) (node (node (lf 1187977) (lf 131953610063926) (lf 1187977) (lf 1187977)) (lf 16040452267) (lf 6241755205) (lf 16711884985)) (node (node (lf 252219172996677640) (lf 16644915320) (lf 252219172996677640) (lf 252219172996677640)) (lf 66524816023605) (lf 6308945990) (lf 3227941)) (node (lf 35736342749209) (lf 4362592311) (lf 53332689952801) (lf 13422862408))) (node (node (node (lf 79790579942186610048679940) (lf 92369177608216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 6789194545579406164104) (lf 113812943986883) (lf 132507192090855)) (node (node (lf 29139004497941) (lf 117660629778496) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607919) (lf 7449731143) (lf 141304224686305)) (node (lf 7969822190145161576584) (lf 101716973658265) (lf 136903762043033) (lf 3227973)) (node (lf 123708011454617) (lf 864796144030826654) (lf 1153045214564843680) (lf 2064389))) (node (node (node (lf 1286289) (lf 105564391079976) (lf 1286289) (lf 1286289)) (lf 1053937981860438178) (lf 128106595147973) (lf 62129722499121)) (node (node (lf 6641530511650192507012) (lf 16913072200) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103916265447573) (lf 62128917192781) (lf 3227907)) (node (lf 4093911069) (lf 104466222637226) (lf 14899962058) (lf 3277149)) (node (lf 3020234789) (lf 141300197728441) (lf 128108608413863) (lf 14227767303)))) (node (node (node (node (lf 1597573) (lf 12080021521) (lf 1597573) (lf 1597573)) (lf 88858040197222780681601030) (lf 4899512387) (lf 1071986469458493610)) (node (node (lf 1302663) (lf 131953475846196) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 129207314784459) (lf 2040039)) (node (node (lf 118209782161559) (lf 16644784248) (lf 118209782161559) (lf 118209782161559)) (lf 1515577) (lf 6174711828) (lf 3195157)) (node (lf 10805829787) (lf 106115557138589) (lf 123710025195727) (lf 10201636888))) (node (node (node (lf 1613957) (lf 15033171985) (lf 1613957) (lf 1613957)) (lf 26940786647049) (lf 954875284611965060) (lf 1080994218401956012)) (node (node (lf 1204243) (lf 13423296584) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 14027432139) (lf 140754468831420)) (node (node (lf 88520954929289) (lf 16913465464) (lf 88520954929289) (lf 88520954929289)) (lf 66524816023593) (lf 122610110881991) (lf 3309863)) (node (lf 53328528777241) (lf 4228309023) (lf 53332488618016) (lf 14362386518))) (node (node (node (lf 6198790635083801870468) (lf 105563317338136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034123400) (lf 127007486189767) (lf 132507192058031)) (node (node (lf 83417800140907063963435012) (lf 15705047104) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132504104607913) (lf 13893198023) (lf 141303956250817)) (node (lf 120407194837147) (lf 136902151184553) (lf 136903762026697) (lf 3211591)) (node (lf 1335331) (lf 35738356260897) (lf 884804) (lf 1187975))) (node (node (node (lf 1417349) (lf 123156577386536) (lf 1417349) (lf 1417349)) (lf 7315267629) (lf 128107668906181) (lf 62129655382064)) (node (node (lf 30238247673875) (lf 126458065109076) (lf 30238247673875) (lf 30238247673875)) (lf 103366442524820) (lf 114912858317001) (lf 3211529)) (node (lf 6241624093) (lf 104466155389082) (lf 122060489179290) (lf 3342687)) (node (lf 95119098552483) (lf 141300197695665) (lf 132506789404873) (lf 1785991)))) (node (node (node (node (lf 1335443) (lf 1523729) (lf 1335443) (lf 1335443)) (lf 127004935774371) (lf 46734412161093) (lf 7584194637)) (node (node (lf 1695903) (lf 105565330604086) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 129207314768067) (lf 1892535)) (node (node (lf 7896026202252887867526) (lf 131956428636256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524279136309) (lf 14497259716) (lf 3227927)) (node (lf 10671579287) (lf 139100905971885) (lf 122610245099727) (lf 12080685108))) (node (node (node (lf 319495) (lf 1916945) (lf 319495) (lf 319495)) (lf 252227970163572744) (lf 47834058006599) (lf 7584211047)) (node (node (lf 10403094675) (lf 15033909344) (lf 10403094675) (lf 10403094675)) (lf 35737416605737) (lf 15906513101) (lf 909407)) (node (lf 101715094446217) (lf 101717107974313) (lf 999917878962077846) (lf 3309873)) (node (lf 87046200935750735069642768) (lf 106115691405471) (lf 141302345490641) (lf 15435874309))) (node (node (node (lf 368657) (lf 126454038577176) (lf 368657) (lf 368657)) (lf 102815948431523) (lf 7896134315035445444742) (lf 1080995317913796782)) (node (node (lf 117108257235091) (lf 116561655005256) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 16040714439) (lf 1157563659344281792)) (node (lf 102815008776339) (lf 9150449853405433594024) (lf 123709622395033) (lf 3244363)) (node (lf 11476983971) (lf 292768064666533920) (lf 1892455) (lf 12080021511))) (node (node (node (lf 1679533) (lf 136350717116456) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 7969930299079227113608) (lf 141303419347177)) (node (node (lf 47832447000599) (lf 16913170516) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 123709085556937) (lf 3195149)) (node (lf 10805813397) (lf 1423172670715166748) (lf 1567305453124812828) (lf 3211631)) (node (lf 774711505958748292) (lf 9445602264933595545760) (lf 136905372803241) (lf 1916935)))) (node (node (node (node (lf 1089541) (lf 13422362641) (lf 1089541) (lf 1089541)) (lf 100617059360931) (lf 97926090784102505085681668) (lf 132507057873101)) (node (node (lf 139273) (lf 14631223350) (lf 139273) (lf 139273)) (lf 12819243183) (lf 7315497035) (lf 17249018089)) (node (node (lf 18143619768341) (lf 131956831289446) (lf 18143619768341) (lf 18143619768341)) (lf 66524279136297) (lf 14295793812) (lf 3211553)) (node (lf 14966579351) (lf 9298023808193998979228) (lf 1004422578034032798) (lf 1523845))) (node (node (node (lf 1368199) (lf 16643981329) (lf 1368199) (lf 1368199)) (lf 128104984289445) (lf 56630687883331) (lf 7584210991)) (node (node (lf 29138736029715) (lf 16644522104) (lf 29138736029715) (lf 29138736029715)) (lf 91882494582086001678942224) (lf 5436465223) (lf 7382745150)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 119311441764505) (lf 3211583)) (node (lf 123708011454623) (lf 105015911309471) (lf 141302345375905) (lf 16107044869))) (node (node (node (lf 368669) (lf 16912678936) (lf 368669) (lf 368669)) (lf 129204361715875) (lf 43985364631620) (lf 1974385)) (node (node (lf 99516339658901) (lf 126457259802696) (lf 99516339658901) (lf 99516339658901)) (lf 32989107363860) (lf 53331750412361) (lf 3162371)) (node (lf 837756402579759250) (lf 105016045559979) (lf 9150593986187843240088) (lf 3260753)) (node (lf 2751766563) (lf 141300197744829) (lf 6912786470) (lf 1523847))) (node (node (node (lf 647185) (lf 105565196386356) (lf 647185) (lf 647185)) (lf 11879686309) (lf 8560262142083443753096) (lf 141303419314353)) (node (node (lf 47832447049751) (lf 15705227350) (lf 47832447049751) (lf 47832447049751)) (lf 30790016876566) (lf 8265082710607389065360) (lf 3326221)) (node (lf 1302559) (lf 106115557187741) (lf 6510338135) (lf 3187075)) (node (lf 30239321546787) (lf 4765294659) (lf 1117024664621465768) (lf 16643981319))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201735192) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003266595) (lf 111063963566275) (lf 131407411765419)) (node (node (lf 1302673) (lf 123157382692916) (lf 1302673) (lf 1302673)) (lf 15906349229) (lf 129206509478091) (lf 9445818464107209818288)) (node (node (lf 118207768879251) (lf 15436824678) (lf 118207768879251) (lf 118207768879251)) (lf 12819292311) (lf 1744981) (lf 3293455)) (node (lf 4228112407) (lf 139100906021037) (lf 6376054815) (lf 1187845))) (node (node (node (lf 1122437) (lf 14362484822) (lf 1122437) (lf 1122437)) (lf 1384489) (lf 918844288368394372) (lf 139104396091565)) (node (node (lf 1319057) (lf 136351656640566) (lf 1319057) (lf 1319057)) (lf 12819226791) (lf 7315497029) (lf 1153058409375531192)) (node (node (lf 88520954929301) (lf 2064618) (lf 88520954929301) (lf 88520954929301)) (lf 66524279119913) (lf 6308945942) (lf 3162407)) (node (lf 53328528793625) (lf 4362592303) (lf 53332622934096) (lf 14227767301))) (node (node (node (lf 79791760533807327459983364) (lf 98966247473176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034123428) (lf 118210990497987) (lf 132507192090831)) (node (node (lf 46731190542357) (lf 14631305280) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766697) (lf 7449862223) (lf 141304224686273)) (node (lf 7969822190145161560200) (lf 136901614280873) (lf 123709622493385) (lf 3293509)) (node (lf 7084274890716363292816) (lf 860289795624386718) (lf 9445746397715736690848) (lf 2064517))) (node (node (node (lf 1417361) (lf 116559507521576) (lf 1417361) (lf 1417361)) (lf 1417261) (lf 128107132035271) (lf 62129789829200)) (node (node (lf 7822122132367603810436) (lf 117661971955796) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103915996881045) (lf 62128917192777) (lf 3260675)) (node (lf 6241394717) (lf 104466222637210) (lf 14899962010) (lf 3342685)) (node (lf 3557105701) (lf 106115557105825) (lf 16040911047) (lf 14228185172)))) (node (node (node (node (lf 1204359) (lf 12080783412) (lf 1204359) (lf 1204359)) (lf 88859811084653856798556166) (lf 46734412128323) (lf 129758144315562)) (node (node (lf 1433735) (lf 136351522422836) (lf 1433735) (lf 1433735)) (lf 4228259887) (lf 120410416439491) (lf 2040023)) (node (node (lf 100615985488019) (lf 2064602) (lf 100615985488019) (lf 100615985488019)) (lf 35737953558581) (lf 5704810516) (lf 3277077)) (node (lf 10805829783) (lf 139101174472885) (lf 123710025195679) (lf 11274616837))) (node (node (node (lf 1105927) (lf 15033573472) (lf 1105927) (lf 1105927)) (lf 252227970163589156) (lf 1630279) (lf 1135037413930401964)) (node (node (lf 1543675923) (lf 14228602964) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 13758980293) (lf 17181941948)) (node (lf 88520954912905) (lf 66524816023577) (lf 14967054551) (lf 3178801)) (node (lf 53330676293661) (lf 11732417495893667069982) (lf 123710025179345) (lf 1785861))) (node (node (node (lf 7379382255801213173892) (lf 116558433779736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034107016) (lf 127007486173379) (lf 131407411994831)) (node (node (lf 83418980732527781374738436) (lf 131954281152576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7084346957107568115856) (lf 14966972619) (lf 141303956119745)) (node (lf 102814874558611) (lf 136902151184537) (lf 119311307448473) (lf 3227975)) (node (lf 2617548835) (lf 35738356162593) (lf 884772) (lf 10201653272))) (node (node (node (lf 1679493) (lf 126455112319016) (lf 1679493) (lf 1679493)) (lf 4094009381) (lf 128106595131529) (lf 132507192107241)) (node (node (lf 47830433718291) (lf 15705210964) (lf 47830433718291) (lf 47830433718291)) (lf 101167217803412) (lf 123709085573321) (lf 3227913)) (node (lf 10805813403) (lf 1548349) (lf 53332555767885) (lf 3178861)) (node (lf 99517145063587) (lf 141300197630113) (lf 132506789404841) (lf 15033491552)))) (node (node (node (node (lf 1597587) (lf 1523857) (lf 1597587) (lf 1597587)) (lf 100617059377319) (lf 5167980613) (lf 7584194605)) (node (node (lf 1695919) (lf 109963377180726) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 1053955576194228418) (lf 1761463)) (node (node (lf 7896026205551489900678) (lf 136354475212896) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737953558569) (lf 118761551593620) (lf 3277079)) (node (lf 12819095707) (lf 139100905971869) (lf 122610245099679) (lf 12214255621))) (node (node (node (lf 581639) (lf 1917073) (lf 581639) (lf 581639)) (lf 97318121824421) (lf 56630151028807) (lf 62129856897103)) (node (node (lf 10403111059) (lf 15436562534) (lf 10403111059) (lf 10403111059)) (lf 62126769446957) (lf 15906480325) (lf 909375)) (node (lf 119307280490633) (lf 101717107974297) (lf 123709622509781) (lf 3326257)) (node (lf 87046201075363972919820304) (lf 106115691372719) (lf 123710025113761) (lf 15436128358))) (node (node (node (lf 630801) (lf 15704719384) (lf 630801) (lf 630801)) (lf 129204227498147) (lf 8486466154191170060422) (lf 1080995317913600174)) (node (node (lf 99516339626131) (lf 117661166649416) (lf 99516339626131) (lf 99516339626131)) (lf 31339638464533) (lf 16040845519) (lf 1157563659344150720)) (node (lf 120407194820755) (lf 9150449853405433594008) (lf 136904298930329) (lf 3178833)) (node (lf 93469629776035) (lf 292768064398032928) (lf 61029808136231) (lf 12080701492))) (node (node (node (lf 918828892453732484) (lf 16912810024) (lf 918828892453732484) (lf 918828892453732484)) (lf 11611234469) (lf 8560226109437932765320) (lf 132507057856721)) (node (node (lf 30238650327059) (lf 14631485526) (lf 30238650327059) (lf 30238650327059)) (lf 34638307581975) (lf 132505178579145) (lf 3244301)) (node (lf 12684894365) (lf 1423171020843745308) (lf 1567303803253391388) (lf 3285391)) (node (lf 810742502000967812) (lf 9445602264933595480224) (lf 132506789159081) (lf 1917063)))) (node (node (node (node (lf 73733) (lf 13422960712) (lf 73733) (lf 73733)) (lf 127005338427555) (lf 112713432342723) (lf 132507057873069)) (node (node (lf 270353) (lf 123157516910646) (lf 270353) (lf 270353)) (lf 16040468655) (lf 5436448837) (lf 17249018073)) (node (node (lf 252219172996694036) (lf 136354877866086) (lf 252219172996694036) (lf 252219172996694036)) (lf 66524279136281) (lf 118761551593620) (lf 3244321)) (node (lf 14966841503) (lf 1564735) (lf 1843297) (lf 12885426181))) (node (node (node (lf 1630343) (lf 16644186232) (lf 1630343) (lf 1630343)) (lf 101716705222793) (lf 56630687948871) (lf 7449927759)) (node (node (lf 46730922074131) (lf 2064570) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783085) (lf 6376005711) (lf 141304224751857)) (node (lf 7969714099905612644488) (lf 106115288703145) (lf 123709622509769) (lf 3277119)) (node (lf 106113677893785) (lf 864796144299327662) (lf 1153045214564909264) (lf 16107217008))) (node (node (node (lf 630813) (lf 98967321215016) (lf 630813) (lf 630813)) (lf 129205167055019) (lf 40136872591368) (lf 62129856946257)) (node (node (lf 117108525703317) (lf 15705112648) (lf 117108525703317) (lf 117108525703317)) (lf 30789882642452) (lf 62128917192783) (lf 3187075)) (node (lf 981871590655615122) (lf 105016045559963) (lf 9150562459341049888920) (lf 3342673)) (node (lf 29140078338083) (lf 141300197744825) (lf 16040927463) (lf 12885426183))) (node (node (node (lf 385055) (lf 109963242962996) (lf 385055) (lf 385055)) (lf 12685025453) (lf 181424653697099) (lf 141303419117745)) (node (node (lf 84022336846697872777953286) (lf 131955757547606) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 279253966913847318) (lf 8855378520966094717072) (lf 3162383)) (node (lf 2214846487) (lf 139101174472891) (lf 53332690001951) (lf 3219847)) (node (lf 56627600613411) (lf 40686628405315) (lf 1117020816129196200) (lf 16644104312))))) (node (node (node (node (node (lf 1204357) (lf 11274616849) (lf 1204357) (lf 1204357)) (lf 56628540137507) (lf 1613893) (lf 130857723322570)) (node (node (lf 1433745) (lf 126455917625396) (lf 1433745) (lf 1433745)) (lf 8707709976289488486564) (lf 120410282221763) (lf 9445818464106941382832)) (node (node (lf 100615985504407) (lf 1917146) (lf 100615985504407) (lf 100615985504407)) (lf 12282290327) (lf 51132995510293) (lf 3326223)) (node (lf 6375596055) (lf 139100906021021) (lf 12913153249393488019486) (lf 1089553))) (node (node (node (lf 1220741) (lf 1785873) (lf 1220741) (lf 1220741)) (lf 26940786663461) (lf 954873085387358340) (lf 1135039063399416012)) (node (node (lf 1450129) (lf 16912924726) (lf 1450129) (lf 1450129)) (lf 16040452263) (lf 7315628109) (lf 141304224653501)) (node (node (lf 84122774184073) (lf 136355548954736) (lf 84122774184073) (lf 84122774184073)) (lf 66524279119897) (lf 5839044630) (lf 3211559)) (node (lf 53330676293663) (lf 4362592287) (lf 53332622934048) (lf 14228168788))) (node (node (node (lf 79791760605864921497911300) (lf 100065759117336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560081976655523119240) (lf 127007083520195) (lf 132507192090799)) (node (node (lf 46732801155093) (lf 123158187999296) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833321) (lf 14027448523) (lf 141304224555201)) (node (lf 155033153011739) (lf 136901614280857) (lf 136904298930389) (lf 3342661)) (node (lf 8264866511433774596240) (lf 1581121) (lf 1153045214162190496) (lf 1187847))) (node (node (node (lf 1679505) (lf 117659019165736) (lf 1679505) (lf 1679505)) (lf 3288703013) (lf 128107668906183) (lf 62129789829168)) (node (node (lf 7822230220957683957892) (lf 14631469140) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 846777897163456660) (lf 101553310987325458780586000) (lf 3350935)) (node (lf 4093878293) (lf 855787295844155546) (lf 122060489179290) (lf 3162463)) (node (lf 3557138469) (lf 141300197728433) (lf 15503777959) (lf 14362001415)))) (node (node (node (node (lf 1335431) (lf 12214255633) (lf 1335431) (lf 1335431)) (lf 96218610196643) (lf 5167947843) (lf 130857655943338)) (node (node (lf 1695879) (lf 16912908340) (lf 1695879) (lf 1695879)) (lf 7449485359) (lf 129206509461699) (lf 2039991)) (node (node (lf 6715326495144419672198) (lf 126458870415456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772813353) (lf 50583239688212) (lf 3162391)) (node (lf 12819112095) (lf 139101174472877) (lf 123710025162959) (lf 11275378728))) (node (node (node (lf 73735) (lf 15435874321) (lf 73735) (lf 73735)) (lf 252224121671548936) (lf 47833655337027) (lf 1135039063399170220)) (node (node (lf 14295127719955) (lf 14362820694) (lf 14295127719955) (lf 14295127719955)) (lf 35737416622121) (lf 15906480331) (lf 140754468831420)) (node (lf 101715631349909) (lf 66524279021593) (lf 122609976533143) (lf 3211569)) (node (lf 53330676293657) (lf 106115691405495) (lf 141302345490649) (lf 1785989))) (node (node (node (lf 7379454313395251101828) (lf 117657945423896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102816082665643) (lf 127008023044291) (lf 131407411994799)) (node (node (lf 86321931657363) (lf 136352327729216) (lf 86321931657363) (lf 86321931657363)) (lf 8855234388183685070992) (lf 16040714443) (lf 141303419248833)) (node (lf 120407060603027) (lf 136901614182553) (lf 136903762026649) (lf 3342663)) (node (lf 11208532131) (lf 35738221944865) (lf 557092) (lf 11274616839))) (node (node (node (lf 1417373) (lf 15704850472) (lf 1417373) (lf 1417373)) (lf 7315234853) (lf 128107668971721) (lf 141303419363561)) (node (node (lf 30238650343447) (lf 131955623329876) (lf 30238650343447) (lf 30238650343447)) (lf 103366241058964) (lf 132505178595529) (lf 3326217)) (node (lf 10537361557) (lf 35738221977645) (lf 53332555767837) (lf 3309933)) (node (lf 99517413499043) (lf 7121298999747529801888) (lf 128108608430249) (lf 15435874311)))) (node (node (node (node (lf 1597603) (lf 12885426193) (lf 1597603) (lf 1597603)) (lf 127005338443943) (lf 5704851525) (lf 1639371844329504812)) (node (node (lf 927837191354318982) (lf 116560447045686) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 1053962173398221003) (lf 136354878636214)) (node (node (lf 7896026205551422750854) (lf 16913268832) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558553) (lf 14497259668) (lf 3162395)) (node (lf 14966579355) (lf 7084401006900703232156) (lf 1008928926708908190) (lf 12214902838))) (node (node (node (lf 1122439) (lf 16107044881) (lf 1122439) (lf 1122439)) (lf 128104984289447) (lf 56630687899719) (lf 62129856897071)) (node (node (lf 84672462880915) (lf 1917114) (lf 84672462880915) (lf 84672462880915)) (lf 62126769446953) (lf 1062963875027697860) (lf 778303)) (node (lf 119309428007061) (lf 106115288719529) (lf 119311441764553) (lf 3277117)) (node (lf 106113677910169) (lf 106115691372703) (lf 141302345490593) (lf 1916933))) (node (node (node (lf 237573) (lf 131951596797976) (lf 237573) (lf 237573)) (lf 129205167038635) (lf 8486466157489704943750) (lf 1080995317645164718)) (node (node (lf 117108525670547) (lf 14631370824) (lf 117108525670547) (lf 117108525670547)) (lf 33538661720085) (lf 8781650092566125297862) (lf 1157563658807279808)) (node (lf 120409073901723) (lf 9150449853405433495704) (lf 136903761928345) (lf 3211601)) (node (lf 1351717) (lf 292766964886405152) (lf 7382818886) (lf 12214919222))) (node (node (node (lf 253969) (lf 100067638165556) (lf 253969) (lf 253969)) (lf 12684992683) (lf 8560262138234951729288) (lf 141303419347153)) (node (node (lf 47830836371475) (lf 123159664394326) (lf 47830836371475) (lf 47830836371475)) (lf 34088619008038) (lf 132506252353741) (lf 3260685)) (node (lf 12684861589) (lf 106115557187765) (lf 1826911) (lf 3342703)) (node (lf 810742502202318980) (lf 9445602264933327044768) (lf 136904835670185) (lf 16107044871)))) (node (node (node (node (lf 172037) (lf 14227767313) (lf 172037) (lf 172037)) (lf 8486285992611741450374) (lf 117111478853827) (lf 139104127639757)) (node (node (lf 401425) (lf 126456051843126) (lf 401425) (lf 401425)) (lf 11745452199) (lf 6241787981) (lf 17249018041)) (node (node (lf 252215324504653832) (lf 16913317990) (lf 252215324504653832) (lf 252215324504653832)) (lf 35737953542185) (lf 1761367) (lf 3277089)) (node (lf 8191210140627843104918) (lf 35738356211759) (lf 53332690051153) (lf 12885991488))) (node (node (node (lf 1122313) (lf 2064401) (lf 1122313) (lf 1122313)) (lf 128105521225897) (lf 98530627489893313900199942) (lf 7449927727)) (node (node (lf 46731190509587) (lf 109964048269376) (lf 46731190509587) (lf 46731190509587)) (lf 106114751783081) (lf 7449747535) (lf 141304224751841)) (node (lf 7969822190145161576596) (lf 106115288703129) (lf 123709622509721) (lf 3350935)) (node (lf 123705863938201) (lf 864796144299327646) (lf 1013431976446263456) (lf 16643981317))) (node (node (node (lf 630829) (lf 100066832859176) (lf 630829) (lf 630829)) (lf 129205167022243) (lf 43985364631560) (lf 62129856946225)) (node (node (lf 117110136316053) (lf 131954818023496) (lf 117110136316053) (lf 117110136316053)) (lf 32988905898004) (lf 53331750395977) (lf 3195139)) (node (lf 1286173) (lf 103916399583387) (lf 9150593986187843141784) (lf 3195229)) (node (lf 3557072931) (lf 106115691323553) (lf 15638257863) (lf 12886007872))) (node (node (node (lf 647199) (lf 116560312827956) (lf 647199) (lf 647199)) (lf 15906250925) (lf 181424653688898) (lf 9445818464107210014928)) (node (node (lf 84023517438318590189256710) (lf 136353804124246) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819308727) (lf 8855446076609906966672) (lf 3211535)) (node (lf 4228128799) (lf 103916399665325) (lf 6510338127) (lf 1105925)) (node (lf 30239724216359) (lf 13356277955) (lf 1117024664621220008) (lf 2064391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5bc0ad808500e9 0x21ea496c0270166 0x21da497c3130632 0x24c649788930646) (w 0x224a499c30b05d2 0x37c28c49358646 0x24e619d8142926f 0x20a49dc4010c0d)) (q (w 0x1df437f493d8dfe 0x24fe00280830dbe 0x10124a0c2070412 0xddc1b24943891a) (w 0x188430f8074928b 0x252613c8362928f 0x1bc24a5c1d70b99 0x253603086db0ef6))) (q (q (w 0x124c306494f800a 0x1b6e36d800492a3 0x1bca4a9c6dd0182 0x1bce03086e18dc2) (w 0x122c03a46ff8dfe 0x1ec448b8903070a 0x5444a34955905a 0x133c30689171206)) (q (w 0x1fb43d882a9012e 0x7524abc195105a 0x251c48b4959854a 0x5441b189570c12) (w 0x255e41687b11206 0x183c14284af00e9 0x251c306495b8c12 0x255c0b88955122e)))) (q (q (q (w 0xda24abc82d0f62 0x25763068947070e 0x255648b838712a9 0x1ec448b895d06d2) (w 0x251a4abc957105a 0x79c4a6495d870e 0x18c4303494d800a 0x25862b4890292bf)) (q (w 0x258e30384d50ac5 0x55c0a88097128e 0x1ec44b089171206 0x255c12e882d0fda) (w 0x259610182f692c3 0xbe24b3c4170a11 0xecc1b2496981e6 0x25b60ac856492d7))) (q (q (w 0x25be1b2819d0ac9 0x124400c809702b2 0x1ec44aa89030926 0x97412f882d0fda) (w 0x142a4aac96112ae 0xd842b549578172 0x3ec07c894092c3 0x25ce25786a892e3)) (q (w 0x24424bac2030bb1 0x12bc2b4495592aa 0x12bc13c807492ef 0x124c12f801892f3) (w 0x1d4127809692f7 0x5440ab8487091a 0x1d4241809692fb 0x25f400c825304b2))))) (q (q (q (q (w 0x25f60a8815902ae 0x2e44bfc1d705dd 0x260e12f860e9303 0xfe24c2c4170b9d) (w 0x26261988987871a 0x1c043a6c7790e99 0x148c26285d69317 0x7c16e498d887a)) (q (w 0x26463c8898f8042 0x173a394c7790e51 0x175a4c9c0230042 0xe3c03a4435886a) (w 0x8c00f850c932b 0x164c248856a932f 0x266e1c183649333 0x10124cec2cb07ed))) (q (q (w 0xdf41b244818902 0x26860ce83c2933f 0x1c5a4d1c36d07a5 0x108c28947178ef6) (w 0x269e3128074934b 0x25a4d4c42d0bad 0x18cc2ec49ab854a 0x26be21b85da935b)) (q (w 0x269a4d8c6330bad 0x15fc35d49a78c46 0x26d61c686ac9367 0x1ac24dbc15906d5) (w 0x15dc2d449b98706 0xebc1f949bb89ca 0x26fe27285a8937b 0x19861ea86610b51)))) (q (q (q (w 0x1b9c38349c18d76 0x1c1e3b586e78106 0x1d9a3b5c37705d1 0x10dc2eb47678ef6) (w 0x1c0c3ba873c9387 0xbda39ec083075a 0x83c12449c583f2 0x27264cb87a4938f)) (q (w 0xfc24e5c313131d 0xe3417549cd8596 0x27462a985c4939f 0x274e1a481c30285) (w 0x188c03a83910d59 0x2652312c6a90c4a 0x1b1431249958722 0x100425684288c4b))) (q (q (w 0x275e20b85ca93ab 0x148a4ecc0c705b5 0x1b7436d49db886e 0x1b7620384748db7) (w 0x20724eec0c70a15 0xebc40849df93ae 0xc2c18989e187de 0x26124f1c0a7014a)) (q (w 0x1bc403049e583ca 0x1b7636e85ca8de3 0x17624f3c6110b99 0x27ae31889e983f2) (w 0x14324f6c3830d59 0xe841ea49ef818e 0x3ec17c49f1834e 0x5ac28549f38742)))))) (q (q (q (q (q (w 0x139433249f585b6 0x1bfe37f808293ef 0x47236fc77d0dbd 0x1aa24fcc1a90186) (w 0x105c28649fb8d7a 0x27fe20c85ca93fb 0x1ac2500c0b90a19 0x28162e58a038c22)) (q (w 0xfe2503c0df05dd 0x8641214a098662 0x19aa505c0a70146 0x6942d44a0d89ca) (w 0x28461b686b0941f 0xb62509c6310bad 0xadc3334a1586da 0x28660798524942f))) (q (q (w 0xb7250dc1af0b4d 0x10b42394a1d83ca 0x28860f285ce943f 0x1762511c42d0a45) (w 0x2944c44a25840e 0x42c0a14989814e 0xc2c1938805144f 0x50a514c0a50146)) (q (w 0xb62515c10b0672 0x13942d24a2d83ca 0x17dc4ba8808945f 0x28ce06382dc9463) (w 0x172a4c5c98b0105 0x7942e64a358c22 0x28e62038518946f 0x10b45094a3b8172)))) (q (q (q (w 0x28f630886aa9427 0x201429d80df0289 0xc2c189831d101a 0xfba51fc0a50146) (w 0x290e1ce8a4186da 0x1492522c6570c0d 0x252c1774a4781d2 0x292e07482f89493)) (q (w 0x2072526c4070b95 0x75c2e74a4f88e6 0x294e074813a94a3 0x206440889891019) (w 0x2626196831d064e 0x20a52ac4370a4d 0x25c417b47018e02 0xd044c34a5785f2))) (q (q (w 0x20424c3c0a7014a 0xbe2514ca3f1452 0x4f44024a3f8746 0x11ec20f845694b3) (w 0x28c3e5808908f2 0x2d41b24a5b8152 0x297e20b845a94bb 0x2052530c34907dd)) (q (w 0xe745254a6386ca 0x10b421b8a4e94cb 0x19aa527c0a90146 0x7e42ed4a67856e) (w 0x29ae2f88a5a94d3 0x297a536c6150b99 0x293c2914a6f886e 0x1dd438a4a71880e))))) (q (q (q (q (w 0x29ce04180fd0e06 0x78453ac36f05b1 0x9c015851a94ef 0x29ee200849494f3) (w 0x15a253ec77b0df9 0x9f41cb4a7f82e2 0x9c01585189503 0x26ae01d89aa9507)) (q (w 0xe5a542c4b309f5 0x148a543c07100e6 0x15e42d48a898976 0x2a3621b85289517) (w 0xef61df80910779 0xa140b8897300e9 0x1ab41dfc5650ac6 0x1c4037862a951f))) (q (q (w 0x2a4e36088f29523 0x1cb23a4c77b0e91 0x1cb615c808314fa 0x189e31380730c51) (w 0xdac1b1817112b5 0x2a5636288f28c53 0x3a41844a9787ee 0x2a662ec852503f2)) (q (w 0x4341b5897b0ad5 0x15ec2924a9b82ae 0x1b3c27c8686953b 0xddc1bd80e6953f) (w 0x2a8e2c988e69543 0xfc4552c37d11e5 0x75c1568242954f 0x13642394aa98cce)))) (q (q (q (w 0x2ab636388f29557 0x239454c857b11d2 0x23ac31983370d2a 0x2a544774aaf8d26) (w 0x512557caaf152b 0x70c2a983f31542 0x12454c857b11d2 0x1a4c47587a70206)) (q (w 0x2abc19b869511ca 0x2d44cf88f29543 0x23b2558c7e50222 0x15dc4738ab11536) (w 0x23943f287a71532 0x270c4694a998c66 0x18cc54c8aa11537 0x23ac19b869511ca))) (q (q (w 0x4c0884a998d26 0x92c122804903ea 0x15742de4aa18bea 0x15ec47484f70386) (w 0x2a844698a8d0aee 0x5d41bb837900ea 0xb2c1fb83f1031a 0x20843d38a9911de)) (q (w 0x239434988eb0fca 0x3a419b868f0d2a 0x1d2546caaf060e 0xfa430d836502da) (w 0x16a426c86870d06 0x15ec12b8a970342 0x2a7c47688e90c52 0x23bc31882cb0bea))))))) (q (q (q (q (q (q (w 0x20843d389ad0bb2 0xc240fc869511ca 0x1a4c4758337151a 0x2a5c4d788d2952f) (w 0x1a54472869311d6 0xcdc546830903f2 0x70c2a98142951b 0x55c0cf4a978092)) (q (w 0x5b40e34a998376 0x10b45554aa18316 0x2abe0fc82429557 0x17640eb8ab1855a) (w 0x158a559c5cd0cce 0x1e9c47688e712f6 0xdf41b1897b8fca 0x2394082853111e6))) (q (q (w 0x64c4bd83668a63 0x239c3f2810f0b2a 0x23cc1be8a8d14ba 0x1aba298c8e50a62) (w 0x11242758473096a 0xb140de809700ea 0xdf41f883f3057e 0x15043f288210f4e)) (q (w 0x75c16c497b8092 0x2ade0598364956b 0x1de433487310571 0x106c239874309b2) (w 0x75c2e7840707f6 0x7e4104842d0486 0x184c30a89ad1362 0x18cc22c82251566)))) (q (q (q (w 0xf1c40f87a511de 0x50c1f68a8d112e 0xd8a3a1c5410092 0x9340e78223053e) (w 0xfa43a185f50496 0x2a342e987e507da 0x1d0e2a080490286 0x6dc3a1897b11e5)) (q (w 0x23942a080490286 0x2a841f745318a62 0x97c1b1474386ca 0x25c2ca88e692f7) (w 0x2a8e3f288211546 0x23cc1be86c70e85 0x1ac44794ab99042 0xab41f386670c22))) (q (q (w 0x158a55cc6331572 0x2ae454a4abb8916 0x2a841b245318a62 0xab451e86669573) (w 0x18cc479837d07e2 0x23bc1658aa6947b 0x16fa298c531147a 0x1a444754a3d89e6)) (q (w 0x14c64728531154f 0x2ab455eca9d11d1 0x45c0c98364957f 0x2af2560c3e714ba) (w 0x63408b4abd8d9e 0x23cc1be83ef14ba 0x1f9454685310a3e 0x147c54687e51582))))) (q (q (q (q (w 0xc740904a5d8a62 0xfc024884d01e6 0x1242ab81429583 0x2ade55b80189587) (w 0x1ac20e9c1d306c5 0xdf41f781bd128e 0x1e9c32d86d111da 0x297454b8a951042)) (q (w 0xdf43684a979526 0x208432d8aad0e86 0x1d0c55e88ee8e87 0x2a4c54b884d01e6) (w 0x1d0e54688970a62 0x122420284470d2d 0x7b41318ab7083a 0x5bc07380750ed6))) (q (q (w 0x1f9441087a70166 0x2a342988a930a3e 0xd8c1b282c5057e 0x4ea54bc74307ce) (w 0x7440fa4ab78092 0x2afe0798abe957b 0x297454b8ab7109a 0xfb454688970a62)) (q (w 0x5bc07343ed8e86 0x26b447747438166 0x17bc2fa81f911d6 0xb640eb824d0486) (w 0x75c5574a5d8626 0x2a5e16c82fb1582 0x1a92557c37d0d5d 0x21fa560c5f70aae)))) (q (q (q (w 0xfc41b6837714ba 0x23c40248a8d112e 0x23ca52ec3ed1582 0x1a5a562c611155e) (w 0xfb45608a8d0bde 0x922563c5310a3e 0x173412f81d70446 0x2acc31888ed0c52)) (q (w 0x23ac3f288210f4e 0x9242f386dc9567 0x19ac26c85cd03ae 0x23bc5628ac71566) (w 0x297415682cb057e 0x179e1f68a8d0092 0x23cc1be8ab907e5 0x20842fb86a50aa2))) (q (q (w 0x21fa36ec5e707da 0xdb41bb81a1152e 0x2a3444b83f107ee 0x149435c82f894bb) (w 0x23bc56282ad0cce 0x23c418e8a5d0596 0x179c42680f30dba 0xfb42988a8d112e)) (q (w 0x14c605c82da87db 0x9741b145e786da 0xa3414582f68dbb 0x158c4be856494bb) (w 0x23b41b1825d1546 0x239c3f288210f4e 0x184370872e92fb 0x25f447246e18572)))))) (q (q (q (q (q (w 0x213455f83ed07c6 0xfb454688970692 0x1d163b48744952f 0xae424e87330836) (w 0x172c0f386670cca 0x207c3d28ac50b9a 0x2ae41fa4aa3878e 0x1b7e36f80049567)) (q (w 0x17d4340861911e5 0x18cc47688ef0596 0x2ae654b8aa70c62 0xdf44d381c107e9) (w 0x2b1e27c868911e6 0x8242e583fb1545 0x2a5c4d889ad158a 0x11641f6833d10fe))) (q (q (w 0x2ae41128a8d112e 0x2a945638ab29547 0xb2c2fa88210f4e 0xd2454b8aa311de) (w 0x239455388e507da 0x48406181b4952f 0x1c7c3748047023e 0x1c0c37e87750ef6)) (q (w 0x28642bd85830106 0x1e9440f83a90756 0x2a5c07982f90fc6 0x8941e384590616) (w 0xcf443f8a8d112e 0x6d61f68349109a 0x23cc1f6c37d0d59 0x1a1a3f1ca930dfb)))) (q (q (q (w 0x1a22549c6810966 0x1da437c4a978b72 0x280c33546f980c2 0x16a40d083ef055a) (w 0x23cc1be897c9547 0x15ec1be8aa292fb 0x196c47486d109ca 0x6d4469897d11ca)) (q (w 0x28620dacaad0fc6 0x2afc47247e38af6 0x6d41a4884d12fa 0xbda0daca8d112e) (w 0xbda4bec2950526 0x6d454a4a8d8baa 0x2a562458606836b 0x13642d44aa38c36))) (q (q (w 0x2a9e13c8262954b 0x1bf253eca7d0105 0x95c1b141b5836a 0x2ace4a386aa955b) (w 0x1d255cc6110ccd 0xd9255fc61b0c3a 0x180c2b44ac5832e 0x2b260248144958f)) (q (w 0x11e2565c31112d1 0x19343034acd8092 0x252c3b54acf8922 0x2b4e30c86aa95a3) (w 0x183c1b0c3610ad1 0x23b4473864d0922 0x2b5e2bd86ba95ab 0x23ac319868d11ca))))) (q (q (q (q (w 0x23bc0da839d0d16 0x23a436686fc95b3 0x1b2c37e4ad995b2 0x164c2b146fd95b2) (w 0x23b44738ad98922 0x2b76275847295b7 0xecc04b8adb0d2d 0xebc3f288210762)) (q (w 0x25c56a81b50dfa 0x1f9441083b10766 0x1240a141b5836a 0x2b5636283ec8dfb) (w 0x2b6e0d7832107a5 0x275256fc27305a1 0x12b453d49d58056 0x1d0e013874294f7))) (q (q (w 0x7ca550c0a51541 0xa40fa41f38052 0x10ae015842a83eb 0x10a2212c02b0849) (w 0xec10f44298056 0x88e01d8222843f 0x7da0e4c0a50391 0x29c16841f78052)) (q (w 0x45e01c811685a3 0x44a110c03b0441 0xe408a41138072 0x44601c8110822b) (w 0x71a087c039021d 0xdc02641c7814a 0x12e01b804a809b 0xb320e2c0a50389)))) (q (q (q (w 0x29c16742cd814e 0x39e01380e6859f 0x38a072c02701c9 0x2a427e40e3804e) (w 0x13fe05484fe89fb 0x140a27dc0a909f5 0xdc02745038152 0x109e0158426809f)) (q (w 0x114a22ac03d08a9 0xf422b4453807a 0x1406054850088af 0x261a542c0a91509) (w 0x29c56f49878d82 0x2b861a0876a95bf 0x32a55ec2751579 0x7402340cb803e))) (q (q (w 0x13a605084e8808f 0x112021c01d0085 0x284273401d803a 0x106e011841a808b) (w 0x10fa220c0350881 0xcc105443f806a 0x836019820c8417 0x7a207ec03101f9)) (q (w 0x27c15c41e98042 0x33600f80cc8573 0x6c20d9c09d0365 0x27c15d41b1813a) (w 0x3fe01880fe8577 0x2b02273c34f1585 0xc844fc4ac1869e 0x29ae2a58a6a93f3)))))))) (q (q (q (q (q (q (q (w 0x25c24a0c0331281 0x1b8c00249718062 0x1637280048dc7 0x182372c6f700c1) (w 0x1bec03046f58dea 0x1bde381808280c3 0x1c3a041c7050105 0x1dec39246fb8ef6)) (q (w 0x1c163be870a8e07 0x1d42385c77d0e41 0x1df43af470f8efa 0x1bb63bc86ec8e43) (w 0x1c8a389c7790e25 0x1de437147238ef2 0x1c963ba875a8dc7 0x1b92002c7750009))) (q (q (w 0x1dd437b46e58eea 0x20e3b480828def 0x1cd2377c73f0ddd 0x1cfc03047358e7e) (w 0xe601c801880c3 0x62047c08f0031 0xb400c473f8efe 0xde01b8018805b)) (q (w 0x6201dc03b0031 0x22c00c403d807a 0x23604680188117 0x623a8c7c90031) (w 0x1fac00c475b8f96 0x1da63ed80188ebf 0x623bac7d10031 0x1f3400c47798fe2)))) (q (q (q (w 0x1df63ea80188ef7 0x623bfc7e10031 0x1ff400c47c98fea 0x1f363f680188f97) (w 0x623e8c8010031 0x1f7c00c47d58fae 0x1f6e3f280188faf 0x623efc7e90031)) (q (w 0x3404b40198ff2 0x3e0078096801b 0x25a008c011012d 0xbc02340978f06) (w 0x10e0178042808f 0x11a00ec02f0039 0x26c021402f8136 0x7604d801c8087))) (q (q (w 0x12a023c0250099 0x94027404b804a 0x13e14b8ade809b 0x1cfa3c1c0291579) (w 0x1e04016473f8036 0xde0128036805b 0x1d6a3a8c7870ea1 0x1e2404b475b8f12)) (q (w 0x1e261d7899e812f 0x1da23afc7af0ebd 0x1e3c3ba47698f36 0x1de63da87788eeb) (w 0x1df23bdc78b0ef5 0x1e8c3bf477d8f26 0x1ebe3dc87c88eff 0x1f323dcc7c10f95))))) (q (q (q (q (w 0x1f143e847c98f62 0x1f2e3cb87d48f8b 0x1f6a3e6c79f0fad 0x1eac3ef47d18f4e) (w 0x663de80188fab 0xf5a3ebc1e30b99 0x183a3edc1af0652 0x144a3efc60704f2)) (q (w 0x1f86249848b084a 0xbb4175828103e5 0x181c3ef862e8fcb 0x1fae038815a8fd3) (w 0x1fb620084210fd1 0x226a3f8c2730c11 0x1323fac85101e6 0x108c239404d8146))) (q (q (w 0x1ff60cd81108ff3 0x2006047808b0b31 0x267e014802705d9 0x195c55ec0910b31) (w 0x65c0ad4ac389aa 0x2b8e268845695bf 0x101208ac19b0229 0x982572c4d1099a)) (q (w 0x254266860f0fbe 0x2ba655f860695cf 0x2bae12f8abf0c11 0x2bb615182a703a9) (w 0xbaa577c0f30a51 0x1bfa578c0e10716 0x18a2579c4e309ba 0x134423c4af584be)))) (q (q (q (w 0x15ec47a4af78992 0xc4c42f4af99206 0xc9443b485f90ba 0x21ea42fc85f0636) (w 0x217257dc863064a 0x2bee57d832b0646 0x2bf62b684190a11 0x2bfe0d886e50e3d)) (q (w 0x1c02580c6110d51 0xe444a34b038e26 0x1d7a582c6a90d5a 0x20a4008800d001e) (w 0x28404e85a89053 0x334002870c960f 0x1c3615b8a0c800b 0x1a92584c30f12c9))) (q (q (w 0x139446e4b0b869a 0xadc3344b0d9242 0x1d063a48740961f 0x1692588c2b707a1) (w 0x7f449f4b1389be 0x28ec16e4b158402 0x1bfa51dc1e50b9e 0x1dc258bc82f0fde)) (q (w 0x28323b8c61700c2 0x15b45894b198c22 0x15bc2b686f29627 0x1d42008a7e9637) (w 0x146c2a584b5084a 0x29fe1428a790a2e 0x25cc2b480b315bd 0x2a3c53f817700ea)))))) (q (q (q (q (q (w 0x1ab4354828514f2 0x2a3e2668a7a94ff 0xefe35683bf0d51 0x199258ec1e50ba1) (w 0x28b258fc61309c6 0x3401d4b2186da 0x32416d4b238022 0x2c9e0d383d2964b)) (q (w 0x2322594c2550c11 0x2c0c07f4b2b8c66 0x1422581c2f912fa 0x304285440d881a) (w 0x2c6c20686e3165b 0x29f4380893d0de2 0x2c6c20c850e965f 0x143e53e893d0de2))) (q (q (w 0xa3e14782930459 0x2cc604d809f0465 0x7f4117c01d045d 0x1bd436d8b338dda) (w 0x2cd606480c10de2 0x277259bc0c71439 0x103436f4b399636 0x142c06280bd0de2)) (q (w 0x2cee53e893d1636 0x104437880bf0dbd 0x2c6c28585090832 0x1ab259eca7d127a) (w 0x18cc4434b3f86da 0x106437f4b419116 0x2d1626185229687 0x2a2a5a3c3251459)))) (q (q (q (w 0x136c2d44b498362 0x1c6c49e81b109b7 0x2d3605685249697 0x1ee24e5c9cb0f29) (w 0x3c3ba4b4f801e 0x2d4e372876296a3 0x34008800f0ef9 0x104c2304b55901a)) (q (w 0x2d6658d893c96af 0x2d6e44986c51145 0x2d760b780b301c5 0x169a5afc4a30b49) (w 0x1c7a5b0c5a9093e 0x2d960d88b638dee 0x15a25b3c1970ad1 0x10422e4b6996ba))) (q (q (w 0x2dae1b68a028083 0x139451781650b51 0x2dbe064850a96db 0x2d9c2b14b718ade) (w 0x2dce265849496cf 0x26b25bac6150ccd 0x5cc0e44b7783f2 0x16a25bcc1410286)) (q (w 0x227a5bdcb0716ca 0x2bca5bec68b0d1e 0x1a544114b7f8142 0x2e0e25685689703) (w 0x145a5b1cb630365 0x2b407f4b858a76 0x2e2629b8512970f 0x125c5c0b90a35))))) (q (q (q (q (w 0x5a42d34005969a 0x10bc2914b8d835a 0x138c2528664971f 0x2e4e21b845a9723) (w 0x10925cacb5d0a35 0x2e662008b97895a 0x7f42ec4b9b8a26 0xc9418f88ce973b)) (q (w 0x10643098b1c973f 0xb744a986f09743 0x114030875c92a7 0x2e962c485c09747) (w 0x2e9e01a80310a4d 0x2ea60e1853f1455 0x2eae05280a90b8d 0x9c015851d0f4d))) (q (q (w 0x2eb60f28b308a3b 0x2ebe050809f0cd1 0x161a5d8c7550089 0xa141cb47078e0e) (w 0x12a627084a89767 0x1ab2270c0c10dc5 0xb243424bb58d86 0x2c861928b20976f)) (q (w 0x28404d84611035 0x2eee20385129773 0xe25dec1c30289 0x253a5dfc00f0022) (w 0x2ec16d440b8816 0x2f0e21785269783 0x2f1617c829105f5 0x2f1e26081891279)))) (q (q (q (w 0x1daa5e4c193021d 0x77c4a64bcb867e 0x3c00687c8929b 0x255445947c9905a) (w 0x2f3e0c881c4979b 0x145c5ae87e10ad1 0x2eee5dd85ca8fc3 0xd941b482a1154d)) (q (w 0x2f460c585be954f 0x2f4e1b2827706d5 0xd941b582770735 0x2f5e13c836897ab) (w 0x171a50aca150d55 0xffc22b4bd989f2 0x2f7627c847897b7 0x1d25efc1510ad1))) (q (q (w 0x1aa41c28387096a 0x2f8e53f86ad17c3 0x1d25f2c4b50d51 0x24fa5f3c393072a) (w 0x11ea49fc43b087a 0x1bc3164be98be2 0x37c1754beb80e2 0x2fbe0f385cc97db)) (q (w 0x7225f8c5350a2d 0x13342b44bf38322 0x2fde208894e97eb 0x2fee0648bf98832) (w 0x25d25fec1af0b55 0x18643034bff8c66 0x93414c82d09803 0x1ac01280290492))))))) (q (q (q (q (q (q (w 0x301629287aa9807 0xd9a603c2cb0499 0x301a604c19d032e 0xb72603c0250052) (w 0xe8c17b4c0b8a0e 0x303e53c87d0981b 0x29d2608c25d0c11 0xed41844a7583ce)) (q (w 0x1b1c3564c13842a 0xac44be8666982b 0x5ac0b3850a982f 0x5940b0850a9833) (w 0x142260dcc1907a6 0xf4260ec49d093e 0x1aea60fc3d502c6 0x26ca610c6390b06))) (q (q (w 0xc9c4ec49b38c72 0x3a40858c049847 0xa41c682ee980b 0xdf41b14c25804e) (w 0x30a6017811e984f 0x1492615c1570ac9 0x1d342204c2d81f6 0x9c0128bbc985f)) (q (w 0x1f442a3851c977b 0x14760058009000e 0x4ec29f83b3022d 0x1b1c0e18bbd07e6) (w 0xdf40138025000e 0x2b6404b4c318f36 0xa5c08b815d04c6 0xd941b182430326)))) (q (q (q (w 0xbe417d839d03f2 0x24003802901d2 0xc4c0358069004a 0xd243cd837d0f2e) (w 0x273636289cc95b3 0x90c2f683b10445 0xa41658c07139a 0x1e6c1be80250012)) (q (w 0x140c4dd84d69867 0x17bc32685e30f46 0x98c04b82230922 0xd941b1815d053e) (w 0x9340fc82f7073a 0x9403680290486 0xdf43cb806b00d2 0x30cc00c87b10f36))) (q (q (w 0x1b60058009000e 0x13943bf844b08e9 0x181c308866b09b2 0x1c11b82230c9a) (w 0xac012800b0012 0x2c643034237855a 0xa7e2f7864d0f46 0x10ec281c9710a49)) (q (w 0x175c2a087ab0af6 0x1de42fc8633135a 0x124411b8249053e 0x98c04b815d0972) (w 0xf7c15f836506c6 0x6840db806d055a 0xa456c813b0282 0x1a401380250036))))) (q (q (q (q (w 0xc4c34c878700d6 0x1ec43cd837d0f2e 0xd2461980191862 0x1b60058009000e) (w 0xdcc04bc6e50e6d 0x14340b584a3046f 0x31c3c3801b13ba 0x276416e826d053f)) (q (w 0x139401745e3818e 0x178a4ddc5ab0246 0x2c1e38c0f0626 0x1b43bd80070012) (w 0x2c00480070f8a 0x3bc17c406d8f2e 0x12942e745e38756 0x9c41b987390df2))) (q (q (w 0x59c1e387870036 0xc4c51b82dd05b2 0x7843794ad983ca 0x1b456c877483c3) (w 0x1e5c0058009000e 0x1e4c61287c480db 0x24003806d15b3 0x17c4352406d8016)) (q (w 0x1a343ea4b198d96 0xdf436086ac984b 0x1b43e087c51863 0x2c00480070f36) (w 0x1f1435f86ac80db 0x2c004800706da 0xc3428e80c705b6 0x14763cb806d0f3e)))) (q (q (q (w 0x6bc18680c70239 0x1e5c079806d0f3e 0x2c0048007181e 0x1c612851d0f62) (w 0x1e7a28ec00b0012 0x30963cb806d0746 0x8a409180c7181d 0x7e415682430eea)) (q (w 0x6bc61282f707aa 0x1e7c18680250052 0xb4c036811906aa 0x24003851d0f2e) (w 0x27743d3451d8016 0x1b7c5e34c3394f2 0x149c5e18a19039a 0xb6417c8bc505f6))) (q (q (w 0x1eac3d180f31782 0x1f445418bf10a8a 0x2400d800713b2 0x1e1c3c080270016) (w 0x14342518bf69787 0x1e9c06382dd039a 0x3cc07587d517e2 0x6c1d182f905ee)) (q (w 0xdbc3c38781004e 0x1ec46198bc306e2 0x1e7c3cb830d0a3a 0x1c005800900da) (w 0x5140c6811681d7 0x9c01280070282 0x1e2c2a48a82831b 0xd943b4451d81d6)))))) (q (q (q (q (q (w 0x1c08b81930332 0x2f0e28f800b0012 0x1f125e3c3a307a5 0x2fde0058009000e) (w 0x308449e89ff0de5 0x1b0c35880190c22 0x2400d80070d5a 0x30943c387810016)) (q (w 0xf541b780fb14ba 0x30941e982f91836 0x1e5c036879f061a 0x30960d0851d0f4e) (w 0xc34612836d178d 0x6843cb806d0f3e 0x1ca449f820c978f 0xb6438080c1039a))) (q (q (w 0x5ec1b684c105b6 0x2f1417d85250a4e 0x4f407481171786 0x6c0038bf7178e) (w 0x1e1c3c08027004a 0x1e2c036879f061a 0x1e9c3cb851f01d6 0x6341a982250a3a)) (q (w 0x1b4075878b0a3e 0x30745ab4bc385a6 0x10cc2914b578de6 0x7840214bc58b06) (w 0x142422d845d093e 0x1e1c00d8409085e 0x7740218b5683c3 0x6c0f086df03b2)))) (q (q (q (w 0xb6406087870f02 0xb5c2e741d985b6 0xdbc37984130a1a 0x7663c3801b03b2) (w 0xb620f0c3711649 0x1bd436f836f03ba 0x3e422d84130812 0x10cc2918527097a)) (q (w 0x76437486ed14fa 0x1e8c3c387810036 0x1e2c5e1855303c2 0xc3428e87a701d6) (w 0x776036879f0f2e 0x10cc29184bd14bd 0x1e1c3c081dd127a 0x1e2c5e185530f46))) (q (q (w 0x77628e87a701d6 0x76216bc30d13e5 0x6cc38d871d0dda 0x7741cf8a5d07aa) (w 0x154c3d181e105ae 0x1b43cf830d1786 0x1e5c2ce80eb0f16 0xda20ecc51d0f4e)) (q (w 0x1a2c3da41dd84c6 0x1dd418682f70406 0x147c2aa818d069e 0x2400380eb0f16) (w 0x1e7c3cb83a30016 0xf0a0c6c1d900da 0x26c400c41d98552 0xf4c1b686ab0c32))))) (q (q (q (q (w 0x4f429981a1085a 0x1de417c87af01d2 0xc3401380250d22 0x240c687d50a7e) (w 0x3ac3c580070016 0x1b43cf87970746 0x10b44d887788813 0x2400385330d22)) (q (w 0x6417c80e90016 0x14fc18684090d86 0x2c004818d0faa 0xe8c075878b000e) (w 0x1026036879f0f2e 0x1f5420485890ebd 0x1c0058009031a 0x1c004800b0f8a))) (q (q (w 0x1e8c4b387a6831b 0x3a409e85410a76 0x3ac3c58027004a 0x104e54187d08813) (w 0x11ca217c53b1505 0x9741b544338a5e 0x1c761b782da8a3b 0x2c0c49e80c11636)) (q (w 0x3ac3c387810036 0x25f41d1818d0f62 0x1b43cf8797061a 0x18f434887b493e7) (w 0x91c33987bc94bf 0xab427286ad0d62 0xf4c1ea85a906da 0x1acc52f89f3034e)))) (q (q (q (w 0x1ec428f80250052 0xc3417b81f9031a 0x1e5c036879f0746 0xdbc52e8b5893e7) (w 0x16842bf83d307aa 0xd4c4f986bb0b02 0x1e8c17c80e90276 0x9400d85430a82)) (q (w 0xb4c3c38781004e 0x724075878b061a 0xe8c0c687b100d2 0x1f14036879f0f2e) (w 0x150e00380090016 0x942a18a4b0279 0x3ac3c5830d004e 0xe8c0c680690392))) (q (q (w 0x150e036879f0f2e 0x724186840905f1 0x1e5c1d1818d00d2 0x150e2a1806d0f3e) (w 0x1c2a1842f0fa1 0x3ac3c5800b0012 0x1da44d183648a87 0xc340058009000e)) (q (w 0x268e036879f0f2e 0x99c2048b1b0e21 0xbe41e881a101fe 0x147c3c3801b1346) (w 0xb6c06082d902f6 0x1e7c3cb830d0f62 0x6342a1842f0f4e 0xe8c03680eb0f16))))))))) (q (q (q (q (q (q (q (q (w 0x1e7c3cb836506da 0x15943af440980da 0x240038409033a 0x1d7a204c5430016) (w 0x1c2a1840902ae 0x10263cd800b0012 0xdc4217c1ad07a5 0x268e0c589a28a87)) (q (w 0x27ce0d081c9031e 0xf42057c0c1015d 0xdbc16c8a5f84ce 0x3a44f9813c9507) (w 0x1a4013802505f2 0x1e2c036879f061a 0x27ce3cb818d01d6 0x148a592ca790ab1))) (q (q (w 0x1de435d82f70baa 0x155c1a982470bde 0x2c00480070052 0x1e2c18682d3004a) (w 0x1e7c3cb83a301d6 0x6343d8857b00da 0x2c925abc4090f56 0x1a8c592c409031a)) (q (w 0xa6c1528b5996ae 0x45c1e1813d0276 0x9c01280070392 0x1024075878b00d2) (w 0x4ea5e1c06d031a 0x9c0cc813d16b2 0x63c075878b004a 0x17a43da4b599786)))) (q (q (q (w 0x148c31885d5085a 0xb3411f86bb05ee 0x15ec186806b16b2 0x1eac3cb83a30f62) (w 0x1b43cf818d0812 0x9c0cc813b0122 0x63c075878b004a 0xe8c18689c51786)) (q (w 0x2d66036879f0f2e 0x1e5c1d1830d1389 0x17a24e2c06d0f3e 0x17545ab87b5047e) (w 0x18c42918b25085a 0x1a8c1a986bb05ee 0xe8c18682d3138a 0x15ec036879f0f2e))) (q (q (w 0x10243d5818d0f62 0x6844d181c8847f 0x9417c80e90276 0x1e2c1868069004e) (w 0x1e5c1d1818d01d6 0x8fc5ac806d0f3e 0x1e7c1d189f281d7 0x1b6075879700da)) (q (w 0xbbc3e283830f35 0x2c00480070052 0x1b60368793004e 0x10642e584a70a11) (w 0x130c49e86f301d7 0x1e0400d85db0bb2 0xe0c177418d8f0e 0x102630889d6847f))))) (q (q (q (q (w 0x198c1eb46a38d52 0x16ac25e84e88cc7 0x1cc639487308f2f 0xb624d1c28b07a1) (w 0xa444d149c5839a 0x70c52985269347 0x1eac2ae8559086e 0x15763d18027004a)) (q (w 0x181a4f9c29b05a1 0x154c2ae4a5389aa 0x1b40128ba9177a 0x1dec1938ad88abb) (w 0x2c00480070aba 0x157634c85050616 0xc8c3c9c2ed0f25 0xa42ae8b258f3e))) (q (q (w 0x1b22aec30b004e 0xebc3cd4b578d26 0x15745ab87b496b3 0xc9c56c87cc8abb) (w 0x2c0048007065a 0x1f141be879a95b3 0x1e6e0058009000e 0x2ea60368b770611)) (q (w 0x42c602857b0f55 0x1de44e680191752 0x1c004806d0d26 0x2400387c50016) (w 0xc943c78b590016 0xa43cd82e70efa 0x9c0058009000e 0x2b643c5830b00da)))) (q (q (q (w 0xa4592855d0f62 0x181a2aec30b004e 0x1da23cdc4910c8a 0x1a3c3e04ad9875e) (w 0x1b22aec06d0aba 0x29a412447c18d1e 0x17e43d58437164b 0xa42a6853b0f46)) (q (w 0x104a5dec5d3004a 0x1c00580090aba 0x10dc53482428827 0x1e8c3d582cb14d3) (w 0x104c2a6853b177a 0xc943c780250052 0x267c3be83270f16 0x1f443e087b90616))) (q (q (w 0x2c00480070aba 0x240038b570ef2 0xc8c3cf44138016 0x1ee44cf877d0826) (w 0x24003830b0f82 0x28b43ba44138016 0x1e2e34987b48abb 0x1bfa3dac69500d9)) (q (w 0x90a516c3a5074e 0x9401489f316ee 0x196c5ab877900d6 0x2ef600580070012) (w 0x11ca183c30700d9 0x19a43d884d90aa6 0x18cc54e84570222 0xb443d580950122)))))) (q (q (q (q (q (w 0xc1c1218695055a 0x17e45de8ba901d2 0x940148b570ef2 0x1f04036806b0056) (w 0x196c0058009000e 0x44434985fa8223 0x4463e0806d0cb6 0xb7453b80c71669)) (q (w 0x7943c387810036 0x173c20c83078822 0x27943bf85eb0ef2 0x2c004800703ca) (w 0x10c218845c966b 0x1bcc37886eb0db6 0x10c63c387810036 0x118436d86e90085))) (q (q (w 0x10c425084a7081a 0x143406080c70192 0x172c4c2826f03be 0x17b43d18779082e) (w 0x1ef459a878f0bea 0x1e7c3c0801b0222 0x240038a790f4e 0x9c3c984130016)) (q (w 0x6bc08e41118052 0x7e4124855c881b 0x44401280290bb2 0x104c0058009000e) (w 0x87c33e824c8863 0x10b43bf830908ea 0x2a7429189db01d2 0x1aa436187b10af6)))) (q (q (q (w 0x1864304835b04ba 0xe6c21886310f5e 0x267c3d587790efa 0xa41b686950d26) (w 0x1ac034802b004a 0x2c004800700da 0x19dc23a44318222 0x10b43bf86ad0d62)) (q (w 0x15ec3e2852313b6 0x1de4088802b004a 0x1b434a87ab0d26 0x11760058009000e) (w 0x136427c8a6f0f45 0x10dc592878e8abb 0x444012802913ca 0x1a4c3bc86950f56))) (q (q (w 0x2c004800700da 0x1d7a33bca790f4e 0x115c57184cb0ac6 0x157433b877f08ea) (w 0x1eac3bc845d0f62 0xac01286950d26 0x44453c87a700da 0xa401382e70efa)) (q (w 0x9e00480070016 0xe5c01342e78862 0x1ac03482e7133e 0x1dfc26c8474804f) (w 0x26c421b8b0f085a 0x1a4c3d587790c66 0x2c00480070d2a 0x1dd4036802b004a))))) (q (q (q (q (w 0x44401380191806 0x2c00480070f3e 0x1a62fa8c06804f 0x1ec2035c6c50f89) (w 0x1e8a088c6c7153a 0xa403482cb14d2 0x184450a4069804a 0x199a173c1e5146e)) (q (w 0x7e412182ad1602 0x1a400c89ad0c66 0xa43e282e70f1e 0x1eac0138413004a) (w 0x1de44cf877d0d2a 0x1c004806d0d26 0x3a408840298016 0x1eac0138ba90f8a))) (q (q (w 0x1b434987790d2a 0xa400580070012 0x1a403587bc80d3 0x1c00480270052) (w 0x1b40138b590016 0x9c414f8c0e804f 0x2c004800705b2 0x3b449f40298826)) (q (w 0xf1c014406981e2 0x28dc0f283390ef6 0xcc43be83370eea 0x24003802700da) (w 0x1ed43ea40298016 0x2794252830680d7 0x105c02041118b9e 0x126c23e4041886e)))) (q (q (q (w 0x10441fe870f0b96 0x3b41008b15127a 0x6c29385db01e2 0x1dd44c687870f02) (w 0x1eac0058009000e 0x6c034429f8f6a 0x15ca034c7870f02 0x143408e84190352)) (q (w 0x24fc39080bd0a16 0x1e1c3c0801b127a 0xb9e10081fd00d2 0x624090822907a9) (w 0x1a429282e70346 0x1e7c209820103fa 0x1c3ba898d0052 0x1ed43d5800b0012))) (q (q (w 0x2d0c2e74229853e 0x6c15982af0456 0x24fa157c7870f02 0xf54116829503b6) (w 0x48406280bd055e 0x1e1c3c0801b023a 0x1dd4014879f0826 0x1eac0058009000e)) (q (w 0x78c11640bd8f6a 0x18fc0c641218566 0x14942c280bd0352 0x1eac2ec829f131a) (w 0x1dec11481210f6a 0x2400387750b3a 0x104c014879f0016 0x1a1436187c4817b))))))) (q (q (q (q (q (q (w 0xab415b87bd0aba 0x76c2e6822d0c22 0x18c405e863f00d2 0x1dec14f82290bb2) (w 0x1dd4014879f0826 0x16740058009000e 0x442034c7b50f56 0xcd43be8a3703ca)) (q (w 0x29e43d38069017b 0x1e7c013841300da 0x2400387750052 0x2f403640698016) (w 0xa43cf80270826 0x2c00480070eea 0x2c0048c0e817b 0x15ec3d84111800e))) (q (q (w 0x6363da87ab00d2 0x6342918aab0b51 0x156c0d780410efe 0x14143e080bd0ef6) (w 0x9403487b10222 0x1dd4014879f0056 0x1eac0058009000e 0x2a9423940258f6a)) (q (w 0x1bac0768c288057 0x6c37886f30db6 0x24f2020c7870f02 0xf5c07886df051a) (w 0x306c4fc81a91782 0xb740ef804106e2 0x143420c84170822 0x1e1c3c0801b131a)))) (q (q (q (w 0x1e9c063871d044a 0x1df419d877b14f2 0x1b401380250666 0x1e7c00480070016) (w 0x2403584130052 0x112003c0070016 0x1c3c54009897e 0x193c608400780da)) (q (w 0x6e2f986a48017 0xc22012c0f30239 0x77c16e4027866e 0x1b943b185728053) (w 0xb7460c81e70083 0x31c286841913b2 0x12ec2934069864e 0x1d74371804501da))) (q (q (w 0x22035c0610dea 0x8ac37186670eb2 0x59408e812301da 0x3b44a7406b80d6) (w 0x8ac091811f02ca 0x78c0ed806b0cd6 0x1b1c582406b8b9a 0x80414785d880db)) (q (w 0x149c2608524817b 0x63632185e88223 0x6a620c84111299 0x1d7a114c57b0b49) (w 0x1aea115c99b02a2 0x7ca147c585074e 0x5bc18482ef0666 0xe741d1899b0f96))))) (q (q (q (q (w 0x1c1c1803b0072 0xda43018566852b 0x1aec2bb875f02a2 0x1ebc3108947052a) (w 0x1c3ad87690706 0x1b6003806c852b 0x5bc35683dd1335 0x2b4419e81f305de)) (q (w 0x1da214fc769072a 0x23417983c30456 0x1d6c4a3829f0116 0x8ae00386110c42) (w 0x251c14f82950f99 0x1c30886210eb6 0x18cc3498778852b 0x6411587cb052a))) (q (q (w 0xa563d7822b8c32 0x1ac214fc31305b1 0x56a14ac38d052a 0x9f416842af82e2) (w 0xb9e2a6813c8567 0x146a183c54d01c5 0x12d421243fd884a 0x2ce4375802e8827)) (q (w 0x31c0d7871d0246 0x1176003895c8863 0x256a23ec007128d 0x1c03a449b800e) (w 0x12fe003897880eb 0x26522adc0070c49 0x1c4d3455d800e 0x19de0038abe8c4b)))) (q (q (q (w 0xf2314c0070c51 0x1c01d403d800e 0x23e003808e8077 0x22a01cc0070071) (w 0x1c574408b800e 0x1e0600388008e1f 0x2bd2046c0070119 0x1c5754787800e)) (q (w 0x1e3e0038b048f17 0xefa3c9c0071645 0x1c55943bf800e 0x1e8e0038bbe8f3f) (w 0x2f823d3c00717cd 0x1c5f147ab800e 0x1ac41b683d6800f 0x1ed61fd85228f63))) (q (q (w 0x38a3dec2b50dfd 0x15bc2d347c182ee 0x15b41144801835a 0xc3417b44e389c6) (w 0x44006877a928f 0x15923bdc805001e 0x842e8494d97ea 0x1b3c2e340238046)) (q (w 0x443e5494f89f2 0x256e408800f001a 0x257627c85450b79 0x25e623e83950d59) (w 0x1ab435483870c49 0x16540aa8564932b 0xd141a3804a933f 0xa0c4ac8628934f)))))) (q (q (q (q (q (w 0xa1403a49598c02 0xdfc1c0807493b3 0x276250ac2e913f3 0x276617682e902ee) (w 0x2e5a534c25f0c19 0x1ba4117493b9276 0x25f449f8a7d03b6 0xbdc0c285d9086e)) (q (w 0x76e17d80f901e6 0x11f2117c38306c5 0xb2c3404a6f8722 0x2a9619882ea94f3) (w 0xebc552816f1289 0x26b42fa8838954b 0x2aae2ed8437103a 0xe94041872b0415))) (q (q (w 0x89435d828f087a 0x15dc31989ad1362 0x1b0c2df88390bf6 0x1f1c05480a50132) (w 0x1b1c4204ab38ba6 0x173c0e68ab2957f 0xe8c40e840708f2 0x1aec2168437149e)) (q (w 0x15dc31989ad1362 0x28c36185bf1072 0x2afc40c80a9014a 0x11e45ed847a9567) (w 0x1a645598840957f 0x2b4606f85169567 0x2754571c5631051 0x2140448523149e)))) (q (q (q (w 0xe0c5ae4ae9810e 0x19c3588565125a 0x20a44208aeb80ca 0x21404485cb0c22) (w 0x145c5388119010e 0x214044859915d2 0x2acc5d54a718a3e 0x28c523813c9567)) (q (w 0x25c44084af5814a 0x794404833b1556 0x20742038a5b0b9e 0x10ec21b843d149e) (w 0x149407481430a46 0x2ba457a80df16aa 0x21c3c28a71100a 0x174c05280a30132))) (q (q (w 0x147c04480850b32 0x2acc416857b1566 0x15ec2df882c949f 0x29c605480a50aee) (w 0x2a40518a2308f1 0x1a4c4084ab394e2 0x2d52574c83101e6 0x143441080df1442)) (q (w 0x2e404380850112 0x101c511847295eb 0x2ba4402813d15ea 0x29c405480a50146) (w 0x3a441885ef1012 0x29c42928a4f1566 0x293e53885249447 0x5140a180b1022d))))) (q (q (q (q (w 0x2e40638a5894e3 0x296605280a30a1a 0x15a4306835f0d61 0x10942e584010c22) (w 0x205441a8513080e 0x22403388291082 0x8fa559c087010a 0x2614420881503ae)) (q (w 0x143452c80b9101a 0x208252cc0e9082e 0x288c40e8a591566 0x18ec35d4a23949e) (w 0x5642b44a4f8752 0x2ace35e884094b3 0x2052574c36d05c1 0x1d5c2744af58706))) (q (q (w 0x2c160ac83689603 0x2c8e358836d07a1 0xf42592c6110cbe 0x1b144da4b3584d6) (w 0x20942c488289673 0x2242df8a231687 0x2a40528087010a 0x2d66349883096af)) (q (w 0x2e5e41c86bb0c66 0x1d6a5d4c3831405 0x56449f8bbd8396 0x158c2b288310926) (w 0x1e1404488290d26 0x1f1c04c8087010a 0x206440a83a7074a 0x20d4292852301da)))) (q (q (q (w 0x3f25dfc825100a 0x1c042868713169a 0x20845e28525082e 0x4642a98549103a) (w 0x2e5c1d283a7177e 0x2641798695104a 0x16bc36388190f8e 0x73436f4b9796ae)) (q (w 0x3e45c78985127a 0x209440e882101f6 0x1e1429f85530a92 0x20925dfc7c70132) (w 0x2efc40280f30d22 0x18e417c8c0d1062 0xe8c52786bb0c66 0x2d5c5cb88110632))) (q (q (w 0x2d5e36388191072 0xf4c60d82b116c5 0x2e5e3e3809907a2 0x19c2a28aeb07f9) (w 0x2bae05280a90b7e 0x20842a886a31039 0x48a351cbab0a8e 0x1b7c0b286eb005e)) (q (w 0xa420881a903ca 0x31c4ee850d05c2 0x20742a9880501da 0x275c3e380990f0a) (w 0x1ab41b686a90c22 0x170c2bb8bab0a4a 0x12a2076c0a9014a 0x146c37a8571080e)))))))) (q (q (q (q (q (q (q (w 0x2643c280b90186 0x11fc16d87611042 0x1b8c41c8753178a 0x20d40ef81e70c32) (w 0x2e3c30887c70f0a 0x201440e85cd1782 0x3b441085490a8a 0x18442bb8bab0b3a)) (q (w 0x170c356836d0d52 0x2032076c0a9014a 0x1ab4076847f95ea 0x21c04280891686) (w 0x3b605480a50b86 0x152440e84091041 0x3b44c488050aa6 0x2eac35486a3107a))) (q (q (w 0x12a6249856281db 0x2e406382ef1019 0x1a8e1d189688ae3 0xccc034c06916a9) (w 0x1ac40486a31022 0x143428584190822 0x2643c281d70ae2 0x201419684590f8e)) (q (w 0x184435389df0aa6 0x20e404280870112 0x2d5c2bb85bf0b3a 0x206405280a90d86) (w 0x3b435f883d0d8e 0x142a035c6110b9a 0x75c2b882e900d2 0x201404c87850b9a)))) (q (q (q (w 0x184435389df0aa6 0x167404280870112 0x1b0c5ab85770b7e 0x1afc41e80a50152) (w 0x2012034c06b01da 0xe0c5aa836d1846 0x21403486b1102a 0x1afc41e8089010e)) (q (w 0x1adc5cb406b81da 0x2d54191806b0232 0x1ac41b688150706 0x1b1c40c859d00d2) (w 0x22441c85830b0a 0x1b0c5ab8085010e 0x1a607686bf107a 0xbfc035c94b05d1))) (q (q (w 0x2d74496822f0786 0x146c30886a70c06 0x158c249842515d6 0x20842a485650a8a) (w 0x19c414883500d2 0x21c04280650112 0x2d5c2bb85bf0d8e 0x3b435f883d0d86)) (q (w 0x11fa034c0a50152 0x1024358836d1846 0x14f440e85351042 0x1a4412853f100a) (w 0x2a45ab85770b7e 0x1b0c35f883d014a 0x1314332406981da 0x1a442040ed897a))))) (q (q (q (q (w 0xbfe2628b4480d3 0x3c607885850a49 0x1ef223fc3170d45 0x2e2c16d44bd8562) (w 0xb6c06f880c898b 0x69c4e0453f8172 0x8322b8c3a30b02 0x1ca42498159177a)) (q (w 0x1c042b18565181a 0xc642b88829102a 0x1a2c348883d0b32 0x18ec31988351062) (w 0x21c04280890c72 0x1a441687c70132 0x19942d183d28ae3 0x1aa4356861106da))) (q (q (w 0xc6436c86bb1082 0x1a441683c70d32 0x2092351c65b0746 0x1a8c41e868d15ae) (w 0xe8c034882d0ae2 0x1aa22b8c2251022 0x1b8e35e86a38c32 0x15c441c88351082)) (q (w 0x75c4f481d48ea7 0x190c1b68831053e 0x8bc304836316aa 0x124c0ac875b04be) (w 0x20a430c85630aca 0x21042bb8835102a 0xf1c1e180890d76 0x20441d18087010a)))) (q (q (q (w 0x15c441c8753107a 0x1a0c30c86d48ea7 0x1a405480a70d0e 0x1d6c0ac82608ec3) (w 0x56a3dec08700ca 0x18c3de801304be 0x179c1b247bd810a 0x266c3ad8b55016e)) (q (w 0xbe440a80e904be 0x181c30484930f7a 0xe8c1e383c30c32 0x21c04488111052) (w 0xc6441a8841010a 0x15c441c87530c62 0x73c0fa480d9022 0x1a1a496c24d0496))) (q (q (w 0x203441e85f31566 0x15c441c87530c62 0x2592054c0a9014e 0x202418a85718746) (w 0x1ac23a9c8110152 0x20d4406c3830c32 0x2dac14f4989902a 0x26245aa81e5146e)) (q (w 0x210404380850112 0x262640880a91012 0x1b6415b8b3f07a1 0xf1c41e89891072) (w 0x2a440483150746 0x1a2c40880691082 0x1ac2054c7531062 0x185437847539572)))))) (q (q (q (q (q (w 0x270634980a89313 0x15ec4efc6951049 0x2a4034882d0d76 0x2b5e34a80a89567) (w 0x2a2575c68f0151 0x2b416d49df93be 0xdb45aa893f0646 0x1a4c1b1822f1062)) (q (w 0x124c3ad87bd0396 0x20d42b2856302b2 0x166442088290a46 0x277c28f857b0a4a) (w 0xe9440a8aeb107a 0x224559839d074e 0x26404380850f0a 0x2a4034882d0f8e))) (q (q (w 0x136e2bf84da8eb7 0x16aa3dec2690575 0x20824efc4a70942 0x10dc40e854d15fa) (w 0x2d840d788050a46 0x482559c069105a 0x17d440481218656 0x148c2ea8437103a)) (q (w 0x6b40d38a7d0de2 0x20b43e380990f0a 0x48458d4aeb80d2 0x17d43ab88211012) (w 0x175440e84e90a9a 0x1e14402852313b6 0x2bac2d485a70132 0x20d43b08a231566)))) (q (q (q (w 0x18cc41c83c70c62 0x20c43ad863d0c7e 0x20942bd883d1382 0x486034882d15ae) (w 0x13a43aa80f114f9 0x48408c855f08b2 0x288c5598aeb0b52 0x26456b88250af6)) (q (w 0x1d8431f863d0f8e 0x18c441a86331072 0x270441883c70eb6 0x1a3c034882d107a) (w 0xdf440a40a98152 0x1b0405380a507f2 0x3c605488191082 0xd344048b371009))) (q (q (w 0x2d54078830b0696 0x2140448841130e 0x3c60548819010e 0x296a090c68d14d5) (w 0x1a34418854b1462 0x20e4319868f1022 0x208434588310242 0x54071412181e2)) (q (w 0x10942008ae28bab 0x166404380670a26 0x1a340348089010a 0x1d5e09080f11042) (w 0x20143478aef1021 0x15ec21b87570a9e 0x20b4418868d104a 0x2074078882100d2))))) (q (q (q (q (w 0x2812078c68b0242 0x4860548819071a 0x1a4c41287e31021 0x1d5e034882d0d22) (w 0x139420d87450e65 0xa2c13382270572 0x199c3328b1f07f6 0x18cc2e689b10bb2)) (q (w 0x1d143ab88308e8b 0x1a441680a90a0a 0x280c59c88390242 0x20140548819071a) (w 0x1d1619f8bec8243 0x2a440c838d0242 0x1d5e50185cc8243 0xcfc3adc2e903ae))) (q (q (w 0x2a440c8761871a 0x261e1c686b0906b 0x1aa4e0c0a91032 0x270430889b507ba) (w 0x27060548819071a 0x298a502c6111295 0x281417780e50166 0xe344e0883500c6)) (q (w 0x1ac409080a91032 0x21040548819071a 0x14fc52182f880c7 0x28c0a1814501d2) (w 0x2022090c0a7014a 0x204409083491476 0x288c4128a2b1452 0x2a440c80a50146)))) (q (q (q (w 0x18c5aa80f1107a 0x4860448087010a 0xbdc1d483ab1695 0x1c2438286db03f6) (w 0xb740b38b4d019a 0x202440881e5053e 0x2643c283490672 0x2d5405488190f8e)) (q (w 0x224043808500c6 0x20745c785050232 0x15ec078883d0a9a 0x20b4090853b104a) (w 0x299409d40cd80d2 0xb741b680b907de 0x29c05280a3053e 0x4ec1b6853e83f7))) (q (q (w 0xbec1ce80e907de 0x202412181f905ee 0x28c0fd81d703ca 0x2a440c80a7014a) (w 0x18c5aa80f1107a 0x3340448087010a 0x20c40fc8aaa8a7f 0x28c505824d0486)) (q (w 0x59c0024831814e 0x7d416c82dd0396 0x1f1c032878503ae 0x224043808516aa) (w 0xb641d78a40800b 0x20c440481e5102a 0x206405380a5000a 0x2140318b550152))))))) (q (q (q (q (w 0x20b42bd8089010e 0x33429f881100d2 0x20745c785050232 0x14ec412857b0a9a) (w 0x16034882d0242 0x153440e89db16b1 0x48429d88250af6 0xc4c4088069105a)) (q (w 0x2140318b55000a 0x3c441e8089010e 0xfbc2f3813a800b 0xbdc17d839d01d2) (w 0x794404824303f2 0x29405181fb03ae 0xc4c0548819014e 0x21c042806316aa))) (q (q (w 0x336078883d0112 0x324090c4a5046d 0xb6416e85cf04e2 0x2643c281e5146e) (w 0xdf44f180051042 0x205405488191082 0x18c5aa80f1107a 0x160448087010a)) (q (w 0x20241a480cd13c1 0x210440a837d000a 0x2a440c80a7014a 0xcdc1d783ee800b) (w 0xff2066c0a7014a 0x2e441085170a6e 0x7d416e8a33002e 0x20940fc824303ae)))) (q (q (q (w 0xfbc1ce896905ee 0x294051806500ce 0xdf40668811014e 0x224043808516aa) (w 0x20641ee86ac80cb 0x18e433240678152 0x297439640a389ba 0x26ea0fdc7c70132)) (q (w 0x1c040b1816b0dda 0x199c335897d15e6 0x79c50180a303f6 0x2643c282dd05b6) (w 0x1a441680a90f8e 0x1440283270bc6 0x18c5aa80f1107a 0x1a60448087010a))) (q (q (w 0x280c04cca4d0a35 0x1a405c80c71042 0x19c1fa86c51072 0xdf4066881100ca) (w 0x2a440c80a7014a 0x20f40028805064e 0x2140318b5501e2 0x21041128089010e)) (q (w 0xdf43584005902a 0x206451b86111082 0x1440a88090152 0x21c042806316aa) (w 0x58112 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,145),(3,77380587629354282248609936),(4,12396711969873451384904),(5,1062978720179380399),(6,927837191354343568),(7,927837191689978000),(8,927848737300267152),(12,1080970574069645424),(13,9445854494552153850025),(14,145140366901257),(17,884741),(18,3209985700643312181268),(19,7121298996997744017558),(20,30789882634260),(21,534850852799513347361698725920),(22,106663500726279),(23,145140367032329),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,29017651107446572984696836),(33,145138219417609),(34,12396644407632502292552),(35,109961364504713),(37,92369178460297),(38,13423149193),(39,131954281685163),(48,15089778950057228369924),(53,103366442524780),(54,1139539913442074768),(58,112161730035856),(65,14942214005766452543494),(69,106663500832914),(70,106664373272722),(71,113812473921682),(75,11695578040494670872580),(76,14295400556),(81,62129655521359),(87,382835107129638931),(94,463901551099191332),(101,10182836931263069331474),(113,810733705035423890),(114,954848893111279762),(115,954862087519248530),(117,696397),(118,62129655504975),(126,10256632915856673923090),(127,10256777031044749778962),(135,819742003801809042),(136,5839118358),(137,963870386017198226),(138,1004420376862851223),(139,963870386419851410),(144,269891784896059237484499959812),(198,8892389116999288537254),(212,1724175668055445663579429754945540),(216,10625612834976808796184),(217,10625756950164884652056),(218,954869236425367636),(226,864779649745649816),(227,1008894837821505688),(228,1008911880453079196),(233,855787295844130979),(236,1076465876877099166),(237,140210792108084561404427785351983341289476),(238,70729097265496320885670042),(240,382841706212925469),(244,10773132750418941878306),(249,94569275629730),(250,98967590576290),(251,98967590600869),(261,10846928735012546469922),(262,10847144907794660253730),(271,1035923583082487970),(272,1035927981531660455),(273,1035927981531652258),(276,53332488675408),(277,76473302905768810835624082),(279,1139515171880214698),(283,22971952030663157546614788),(287,1139513522209980564),(327,60478978531359),(330,9334926305739763105938),(335,544968543952085028),(343,851282594758877330),(345,1080969476370210990),(348,11215908654132681343016),(349,11216124826914795126824),(358,864788446912544936),(359,1080961229026328744),(360,1080969475564880044),(363,391848905400557599),(371,64382716206256697879199880),(383,7449796687),(387,65592084932391524614971538),(432,986399381887869099),(478,105565935583414),(479,1153060607727722640),(502,140754468479163),(516,15905497161),(517,12629146746706792224430061777502388228),(518,3578961115063435575316),(521,130305551278274),(525,11953868503918762827842),(530,112163609419970),(531,116561655931074),(532,116561924366530),(533,116561924391109),(535,3578961118364319547421),(536,16118613631991428118882242459452178436),(537,552186547448575603512116961416),(538,60480052387913),(543,12027664488512367419458),(544,12027736546106405347394),(553,963883583378350274),(554,1035945575462789314),(555,1035945575865442498),(558,9335119983614021296272),(574,1139541013624488080),(575,47833118335001),(576,932357836096700611),(589,8781708628913437245584),(596,129207516225731),(606,18776927656597554358921924727409786884),(607,1067464723593920656),(610,959374476796428341),(621,53331616145440),(624,982950083301467676342885597188),(625,508960090045980749),(627,9187383865151929393302),(628,12396716465226540220488),(637,1008921229322191048),(638,1080978823360118984),(639,1080987069898670284),(640,1080987069898670280),(641,2089320948200522271119745751318532),(647,132043682994921191422674445203847115751428),(654,1058450378587496602),(664,81917643259957),(673,3578961118364051087389),(685,139104395731088),(686,1139522868864327824),(696,463906499505610793),(746,878300893853974677),(753,30790016819225),(755,103913848504373),(786,1139543212781961360),(787,138554573168874),(788,8781708629464334024848),(816,279808000149081972489715122208),(817,34156176159148650839605280),(827,1085497818096042128),(849,140754468872427),(877,14351864145614343290884),(878,1058450378654703791),(879,14499438098204019703812),(880,1541621601013594069809542570573828),(881,139104932995307),(882,14794631044877875544068),(883,15089787958356128956422),(886,3252489),(887,3350793),(888,14315015698961427202052),(889,14499483139698522718212),(890,14610163604140780027908),(891,14794640053176776130566),(892,14942204997467551956996),(893,3186967),(894,65289410679062857581273238),(895,1582216129875072045039775274549252),(896,14610172612439680614406),(897,3186983),(898,3219733),(899,237713202704200146963289735174),(901,3219749),(902,4169450602749328105513),(903,8892402629445491589264),(905,3252503),(907,3186971),(910,292764765661798420),(912,3219805),(913,3252517),(914,3285329),(916,3252519),(920,2498855),(922,3350833),(926,193137991266166129909121024006),(927,106663500726277),(928,2679109),(929,116560313409685),(930,959372836119945369),(932,3187015),(934,3252551),(936,106663500726289),(937,1139514067401949232),(939,16980082724),(941,139100838887605),(943,119859787874450),(944,139101174407321),(947,3187039),(948,106665111470226),(949,869297544769216676),(952,33853944681715448389173252),(954,873790697559441448),(956,1035934577795940454),(957,927837191354384408),(958,873797294629208116),(959,900826588974825544),(960,8265145765399547363474),(961,12080996517),(963,8781708629464333967504),(964,1139516821147672730),(965,72846562340409221231902864),(967,1153060608599924880),(969,7600842276523591581840),(971,831929559901820997195992203296),(973,1085497268340744399),(975,9445872505650249171088),(977,7600842271575050961040),(979,1139522868595826832),(981,9445872484759595606160),(983,128655880896658),(984,9335115386546978947104),(986,51682885541955),(988,1116999371088609400),(990,11216124833512066236456),(992,851279295821291666),(994,138551485546642),(996,8265069193209423577184),(997,873798394140835894),(998,873803891698974784),(1000,954869784503271508),(1002,963876983758012502),(1003,7248125993),(1005,3578961117264002490393),(1007,130857655943341),(1008,71032472549158379721228440),(1009,53332152868889),(1010,828761848514101396),(1012,9298240007917838893258),(1013,923340188796805266),(1014,76171182144862936817508547),(1016,1071986469458288813),(1018,981884784526155799),(1020,65289853509026811628535944),(1022,1004420374849577106),(1024,436900846606229533),(1030,1139543212647997621),(1044,119860593279134),(1071,819754099503210553),(1174,70124486750212318741995656),(1175,864790092622274615),(1176,864791196093849657),(1177,7084396501100978446393),(1178,7084369445960928378933),(1179,972894630655205529),(1180,65288746528717261354745992),(1181,8781713157804047007941),(1182,14462598659850004201478),(1183,17115575191167699038926681480905146372),(1184,2089281327771555914135819929124868),(1185,986402131136774339),(1186,869299194237984922),(1187,292768064330965030),(1188,1067457577909444781),(1189,1351788),(1190,14698537114),(1191,8892344072204908503200),(1192,1062978719374139562),(1193,947885127744362360206465014053145063809138692),(1194,15033917536),(1195,9999974485),(1196,4807512969243795235155753087295632),(1197,927841590474686518),(1198,9445818456959444754633),(1199,129758144315503),(1200,8191340768108928786603),(1201,1062978719374237898),(1202,463904850238169129),(1203,6174711881),(1204,391847256200241177),(1205,869298094726176922),(1206,122060489056403),(1207,986391685037809818),(1208,2089303614319446410256819423412228),(1209,140754468577483),(1210,60480052191273),(1211,130306826412186),(1212,9445872506752915120272),(1213,1058450378654703779),(1214,61026653888559),(1215,103366240927781),(1216,103366240018453),(1217,1071985917487964323),(1218,5704851492),(1219,139104060186805),(1220,117269973957713831009583108),(1221,12064521930267762491398),(1222,6912925775),(1223,3758530565),(1224,12080054277),(1225,5),(1226,1153060609002528912),(1227,696325),(1228,1058466323385409690),(1229,1139515171880214682),(1230,77380144655278989221634208),(1231,120410952949907),(1232,1004408282839171246),(1233,292766964886396967),(1234,118761551667401),(1235,1121498024188706953),(1236,13355565159),(1237,927846537807249552),(1238,7584145446),(1239,56630687899686),(1240,7584145478),(1241,62128917176382),(1242,140754468479157),(1243,986392784549527699),(1244,139104060137653),(1246,77378373745328265700499616),(1247,508960090515644448),(1249,60480052453449),(1250,270246767524896803),(1251,70124486727690471777525896),(1252,1736709),(1253,100063678734341),(1254,76473450290568017609162921),(1255,1139516820946329748),(1256,77379554490082916455153817),(1257,68010047216050380687458440),(1258,14228742341),(1259,7248453705),(1260,8744675526429528850576),(1261,56631157776457),(1262,50583239565337),(1263,59929893904416),(1266,46734143561769),(1267,1941540),(1268,11208081511),(1269,16040386663),(1270,140754468430005),(1271,46733808017433),(1272,3578961115065449054239),(1273,1080969476504428716),(1274,382836758209077268),(1275,508967238280945737),(1276,918838240383246480),(1277,139104932995308),(1278,5704851476),(1279,7248453709),(1280,9999917124),(1282,1941669),(1283,959370086870974617),(1284,77378373745326066475860128),(1286,508966138030923824),(1287,436900846270406681),(1288,16980475965),(1289,16040648807),(1290,7527113856371033145488),(1291,508967238280683561),(1292,51682885427225),(1293,436900847075991577),(1294,30789882683412),(1295,7969930299079092404295),(1296,4563836969),(1298,60480052191267),(1299,65289927187904618030112904),(1302,1582216135618170727534459600551940),(1303,508960090515800137),(1305,382836758209134617),(1306,1941572),(1307,7248191529),(1308,118761551200325),(1310,8302034751047589240992),(1311,35737886449686),(1314,72544257098552911486075054),(1315,10134208599),(1316,103366240927852),(1317,83017289105463),(1318,1613932),(1319,62128715653167),(1320,1351748),(1321,1062978719642673354),(1322,56630687899670),(1323,17115575208504905251154860534378053636),(1324,120410080764051),(1326,30790016966703),(1327,2398355985748245979173),(1328,58337681405927365620793497),(1331,508966136890007593),(1332,1062978718233223331),(1334,7583670308),(1335,9335119983614289748112),(1336,534854781291855223646099546248),(1337,1582161660512826952449269436645382),(1338,35737886433325),(1339,292764765661798441),(1340,77380144857966264442167465),(1341,128656686538949),(1342,14351918195407746891782),(1343,77380587629354282248519824),(1344,7084401006900703273116),(1345,292768064398073901),(1346,1067476271016558792),(1347,923343489412317364),(1348,51682885640271),(1349,53332153065504),(1350,4095641094161963614263),(1351,128657827389637),(1352,131957302050973),(1353,9445818464106941358256),(1354,1071986469458632909),(1355,633898146602654643770208157857),(1356,557140121141952939102823506070),(1357,7822320267658376437844),(1358,6510272534),(1359,72846562326919315621159088),(1360,123156108107928),(1361,1085498367852372173),(1362,7121289991998452179101),(1363,8744810636617775857818),(1364,455613017697830243396192403493),(1366,1058450378654703789),(1367,1153060608667033787),(1368,6789163017631221293095),(1370,90713736282165),(1371,60755311598650549368701076),(1372,130299712094256),(1373,129207516225741),(1374,1008928926440472751),(1375,574473699433001613256558190728),(1376,1153058407294771353),(1377,8855513642150397731030),(1378,1004407183126257823),(1379,1067482319001313434),(1380,65289410679062857581273236),(1381,391847256133115929),(1382,70125667467947571359850649),(1383,1062978720179642575),(1384,118761551470745),(1385,1153060609002922172),(1386,139104395731131),(1388,7158206000343031234706),(1389,3578961118364319522841),(1390,65289632134584929007206536),(1391,1004404981955256466),(1392,1121502422638174372),(1394,122609439637699),(1395,8781708647607618191522),(1396,851211119455666196),(1398,131403384914083),(1400,959372835851509917),(1403,8560293671679284551816),(1404,123159933796447),(1405,864790095776915513),(1406,6510256205),(1407,1541621599501957116888347532460036),(1408,14462751801482010001480),(1409,151099661696032836200064473421676856606726),(1410,986391685037899923),(1411,6510329873),(1412,463904850171043881),(1413,9445854489604351598745),(1414,1080992566851936337),(1415,508967236401635369),(1416,4169256928723025199145),(1417,436900846606327881),(1418,17115392637100354808231985657279463428),(1419,4665206772184756009858194104090628),(1420,9187564034978299257016),(1421,118780540864369113610452996),(1422,59378191736873),(1423,62129789739085),(1424,103911969431593),(1425,9335115386547381665840),(1426,76468727554745440043253816),(1427,3578961118364319547423),(1428,1071986469458256035),(1429,1035933474995691584),(1430,50583239565331),(1431,1081701851094536381957766235719026983231864836),(1432,30789077336081),(1433,982955523689030385706866073624),(1434,4021682976133348786221),(1437,132043682994921191422822028166384825974788),(1438,16118613646840965749856204609550336004),(1440,1080990366486618164),(1443,66524480446505),(1444,713082782289593981481792012312),(1446,51682885148691),(1447,614080526323379183558149144696),(1448,510089935508051612032952303656),(1449,12876169661212082176004),(1450,927840490963058740),(1453,9482765964655509110838),(1454,98966449619093),(1455,436900846270783557),(1456,53332622811168),(1457,1947304454500553425822304321011718),(1458,1582186419313723367543556622385158),(1459,14698496159),(1460,986399381149384853),(1461,16979435581),(1462,508960090515644445),(1463,50583239565341),(1464,53332018634781),(1465,1053954476615459010),(1466,62129789337645),(1467,11208106087),(1468,554662426678488026637833257096),(1469,16118796193488830916512264412522020870),(1470,16710942774),(1471,2292152470062705267505270049783812),(1472,12281626641),(1473,120410282172570),(1474,118211795427476),(1475,10256777031044749778965),(1476,118211795820740),(1478,436900845263757333),(1479,51682885574723),(1480,508967237542584389),(1481,463918595744276548),(1482,959374484850303128),(1484,13624737989),(1485,118761551651016),(1486,60480052076579),(1487,1116998264529788969),(1488,508953492304863273),(1489,1947311891813782304171306845863940),(1490,9445746396066469306528),(1491,712711),(1492,139100771754093),(1494,30789882683409),(1495,7584202769),(1496,14315105791298295660616),(1497,8744621485983115149468),(1498,139104395993276),(1499,77380144857966262831554733),(1500,13422329873),(1501,14497259628),(1504,270246767524782099),(1506,5839118409),(1508,819740354534367378),(1509,869297544567750809),(1510,1835104),(1511,1004408280825692312),(1512,8302034751047790223515),(1513,104466155413658),(1514,76169411041232688092774554),(1515,1067456478330593434),(1516,9445818456959042003104),(1517,1035945575865442501),(1518,72846340934460285912662152),(1519,120410080764061),(1522,140754468577477),(1524,75264524574546076341141640),(1525,138554371817629),(1526,959370087072440473),(1527,7248191533),(1528,123709488275604),(1529,1008928924963709084),(1532,1724175665335251888982071854546948),(1533,14124447072712326717601454937149063172),(1534,436899746759057433),(1535,62129319632937),(1536,1139543212849717450),(1540,1004406083547381919),(1541,3431477241615212781604),(1542,35737886449702),(1544,1071986469458370735),(1545,7121271975400382472342),(1546,139103321989308),(1547,4169450585156001128495),(1549,382841706615603229),(1550,5704917069),(1551,292768064398032925),(1552,62128246087742),(1553,544982288182976537),(1555,1139516821349032106),(1557,122060489056415),(1558,51682885427231),(1559,14647174204573161676866),(1560,139104932602043)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1312031c1cd0b99 0x314285406586da 0xf5c14682ba80cf 0x37c564406987a6) (w 0x39a042c3430a9a 0x153428b40878026 0x29612f86088113 0xdd2053c9a908e5)) (q (w 0xe0c3ab40a9812e 0x3360e881f2818b 0xbb2078c3a3128d 0xc4416d41638686) (w 0x4c07141fb818e 0xff6101894686eb 0xc3416c453f8746 0x1e1654e89008e5b))) (q (q (w 0x26aa3c9c00f0f25 0x443e647c7800a 0x1f36002800f001a 0x3c00680110ef1) (w 0x2d45e44805800a 0x204619b8c129013 0x29da40ac4d515cd 0x1ecc58b4819863e)) (q (w 0x208604e8b64903b 0x24fa412c0331629 0x840d4482d806a 0x194404a86528353) (w 0x140b780748ca3 0x1e4e00287928ca7 0x1241254831854e 0x20e6024824c906b)))) (q (q (q (w 0x11dc23c84b10851 0x1f12420c457107b 0x140078011001a 0x26a60bb839a927f) (w 0x103606383210819 0x26ae26384ab09fd 0x39c0a249bb8ac6 0x343d149c1820a)) (q (w 0x2d40ad47a3800a 0x278e0f2886093c3 0x280e27c85510b79 0x56403a89590119) (w 0x14249848b02a2 0x288e26887c69417 0x1a12514c2130491 0x142da81c10cee))) (q (q (w 0x28c60ce85c29457 0x29f251dc1c30b89 0x21da520c6f1182e 0x17d441a4a43863a) (w 0x296e0a88368906b 0x298e0ce81950ac9 0x15924f0c19313c1 0x1424580750296)) (q (w 0x5c247826294cb 0xd2c365801a891f 0x29ae21b89b08037 0x29de00286c10f1d) (w 0x25e600289790d51 0x1da2524c6111491 0x14007800d0022 0x2ace15a8b749557))))) (q (q (q (q (w 0x2b5e448897510c1 0x9824abc95705d9 0x2b8e30686070546 0x1400680110455) (w 0x2bae1d186ba95cf 0x145c28d85450849 0x2b160ce8ac495df 0x2bce002801116a1)) (q (w 0xd7403a848b0acd 0x2bd60028387070a 0x2c56002847d0c11 0x2c5e06d833f05d5) (w 0x23324fcc00513f1 0x445a74b378746 0xc845e04b39800a 0x2d0e14081f4967f))) (q (q (w 0x289a5a2c6190c15 0x9c416c4a278676 0x1bd25a5c1e70b9a 0xb742e78167094a) (w 0x1422e4b4f85b2 0x11f6002847c88bb 0x1d224dc0050935 0x140234075800a)) (q (w 0x12e002804a808f 0x156a25fc005097d 0x142ae455b800a 0x189600286248abb) (w 0x18a233bc0050ced 0x140084629800a 0x36002800c8023 0x1c3a007c005001d)))) (q (q (q (w 0x143c3470f800a 0x1e2e002878a8f0f 0x29fa3c7c0050f1d 0x141df4a7f800a) (w 0x1e7e002879e877f 0x1eaa3d3c0050f4d 0x1400347ab800a 0x1b6002806c800f)) (q (w 0x28524cac0051329 0x144ec4a15800a 0x269e00289a693b3 0x29ba4acc00512b1) (w 0x191c0064005800a 0x9b452f4a6f8c8a 0x2cd61388b3494bf 0x26525a8c43711ad))) (q (q (w 0xe1403a4b578d86 0x1d25b2c38716b3 0x5721bdc37b06f2 0x17025bac369032a) (w 0x96c0074b8b8cf2 0x2e5e025847284b7 0x1aa45d5c6230f4d 0x7b41744bbd8d5a)) (q (w 0x171c5e785bc977f 0x215419688ca9787 0xcb418e8892978f 0x212c18c88469793) (w 0xccc4ec4bc99792 0x2f861c28aac979f 0x158c0a8848b00e9 0xe2403a4be38aca)))))) (q (q (q (q (q (w 0x36c31243898716 0x2f9e1c189b905d6 0xbc2532c58d14c9 0x152428b4bf583e6) (w 0x300e13d82ce97ef 0x1c40b984fd0b7d 0x92413d82d089fb 0x3c3ea42d18496)) (q (w 0x1bd23eac011001a 0x9fc16647238e46 0x3a602c6870cfe 0x301e26a819d0552) (w 0x2eae3548bab1769 0x1a120e3c173038d 0x15743574c0f8536 0x305e1d783649827))) (q (q (w 0x90a227c44f0079 0x16bc2894c19857e 0x30a610a8308984b 0xc22619c73300d1) (w 0x55c40243398672 0x30de4ea8474986b 0x10a588c32b1621 0x7c41784c398dd6)) (q (w 0x274627c89d085e3 0x1012514c1ed1451 0x30ee20e84750956 0x30f638786771275) (w 0x30fe4a68a7b0ad1 0x25f421f81851315 0x130c0ed82fb05ee 0x92a0edc2030bb2)))) (q (q (q (w 0xfda17dc2cb0bda 0x171a4c5c2bf076a 0x1b3c51d4c418962 0x64c05a81169477) (w 0x311615283c29887 0x19dc52dc9f914b5 0x1c3a623c6090c36 0x2f8a624c0750916)) (q (w 0x24fa625c2570b26 0x181c23e856902ae 0x974038848b1896 0x25064a082f69897) (w 0x31360a8817706d1 0x1ac2627c38700e9 0xd0c0724c5196ca 0x1b62629c2e905de))) (q (q (w 0x315635886a906fa 0x24922f0c5e103a9 0x15ec48a4c5794d2 0x2ffc4534c5991fe) (w 0x316e494891f10ea 0x317648d843711bd 0x317e47e857b1225 0x3186487857b11f1)) (q (w 0x318e480857b122d 0x319643a8a21111d 0x2efa633c34505d1 0xc0c34b4c69868a) (w 0x2b6c42a430383aa 0x31ae4aa88cb1112 0x1244636c6b11249 0x31be4a6835d0ac6))))) (q (q (q (q (w 0x1ac463784cd18ad 0x21ba637c94d06ba 0x56c2b44c7183ca 0x5c214807118e7) (w 0x31bc04989d50026 0x31de4ed88fa98eb 0xe2463cc33105d1 0x31f62ae86b098f7)) (q (w 0x253263fc46b0a2d 0x4c212807102b6 0x32060498c6f002e 0x145c641c16f02b5) (w 0x11ac0498013129a 0x31be6378c751902 0x159a639c01318e5 0x31cc63ac19d032a))) (q (q (w 0x3206367868498e7 0x10a44ea807118e5 0xa843044c73802e 0x308c4244c858552) (w 0x2162643c8bb115a 0x322647f88a51432 0x9643e38a5103a9 0x27542b1819d001e)) (q (w 0x31ce6398c6f080e 0xa94645c25903a9 0x1c463f8424991b 0x4c61f815b1906) (w 0x32140488c73002e 0x114e295845298e7 0x31bc5318c73001d 0x30fc1ae8c6c8a57)))) (q (q (q (w 0x3c642852b18db 0x10aa295cc6f14c6 0x320a637c4690962 0x5c44f04c738166) (w 0x1a1636286849907 0x4400687eb0851 0xf6435747eb8ad2 0x24d21ecc6c50d0a)) (q (w 0xc344674685925e 0x1dc2342c685114a 0x172c0f3893583c2 0x2ee42e788ed1196) (w 0x32460068018991f 0x31de46e8c771231 0x21e2649c34305d5 0x10040474c9593c6))) (q (q (w 0x31b445b4c9794f6 0x22bc50c884898db 0x342668a589933 0x25b464b85629937) (w 0x32761548606992f 0x158a3f5c9d50fd5 0x31d464e87eb102a 0xb6c43c47eb93aa)) (q (w 0x321463648158616 0x2e646398c7e98eb 0x181a64ec5630aca 0x1bc571493b9276) (w 0x327e5cc856902b6 0x327c650c41f0f89 0x14ac63687eb14c6 0x31cc63f893a993f))))))) (q (q (q (q (q (q (w 0x327c006894d09aa 0x31b43f58a63193a 0xf023f5cc750a56 0x1fac35886a907b6) (w 0x18321edca6318ea 0xf6c63689d506c2 0xd74358893e86c3 0x25b42b2808d011e)) (q (w 0xf6c636852b0952 0x135449f47eb94c6 0x32845318b990c0e 0x31d464d8c6d0a56) (w 0xd8453183db0fd6 0xd745c1807486c3 0xd843588385070e 0x1424479436187b6))) (q (q (w 0x14ae3658bb687b7 0xbaa3f5c2a9181d 0xc744b4493b8712 0x22bc44888491176) (w 0xbb619a82ec9707 0x392607c1d50119 0x31b617782e9066a 0x195a63ac31b12c9)) (q (w 0x18243068c9f8922 0x216a650cc8504ae 0x15ec4884ca39596 0x17d42124ca591f6) (w 0x7761dc81dc994f 0x135a654c5f10849 0x18cc48c4cab8b16 0x340ad4cad9242)))) (q (q (q (w 0x32c60f2888e995f 0x21da659cb990ac5 0x31ca65ac92f0d0a 0x276c4714cb7832e) (w 0x22a65cc901123e 0x190c3034cbb9652 0x15a265ecb990bfa 0x23265fc563196e)) (q (w 0x330603a826101ae 0x52c0aa8cbb00e9 0x32ee12a860c82ab 0x181a661c25b0c11) (w 0xe8c4484cc593aa 0x2e0e5c18cc79152 0x5dc1cb82771629 0x331421185170f4e))) (q (q (w 0x1a8c2ad86b10cde 0x22dc65e846b117a 0x2b7c5378606998b 0x12b4659856916ce) (w 0x331465385f500e2 0x3cc4534cc5916e 0x3a664c85b0a4a 0x712665c58d0b16)) (q (w 0x333636985c30316 0x2b8a667c1f105d1 0x1cc3068b6704b6 0x3346567842913aa) (w 0x1c43278197195d 0x109465986070ad2 0x32be2f78acf1732 0x752669c0910cad))))) (q (q (q (q (w 0x4c5714cd583d6 0x1cc2b48adf15c7 0x2b7e21489d500e2 0x75266bc31305b5) (w 0x3366128808d041e 0x211e1898327108d 0x18241288cc10a2d 0x1832128c64f1986)) (q (w 0x1f92660c6070546 0x1a442cc435786ae 0x2b3c6688c9d0fcb 0x2b7c2b14cd1916e) (w 0x2c401c4adf93aa 0x1aa463e86d899b7 0x17e456f842319bb 0x22dc45e8cc519a2))) (q (q (w 0x326664c889095bf 0x1cc2b48ae302b5 0x22dc21489d500e2 0x2ce45a38af282b7) (w 0x32bc128800d16aa 0x122c3d3858b06da 0x1aa42d78517197e 0x1ac445b8adf193a)) (q (w 0x90a128c8bd02b6 0x17ec58a8831102a 0x9f4140827704a2 0x2e6403a87a708da) (w 0x2e465f81770916 0xdb42d7858b0a2e 0x56c35886a9193a 0x22f466288b715be)))) (q (q (q (w 0x16345e8856482b7 0x11ac23486a90db2 0x122c5cc86b10aba 0x56c0498b6714f6) (w 0x14220adc8bd198a 0x7a20b4c50d02d2 0x172c30a82518e46 0x321c43c44698b9e)) (q (w 0x2056583882a8e47 0x1bc0a7808d04c1 0x23944ed88d284c3 0xd4c09d4adf91d6) (w 0x19a4135866486a7 0x23ec50c885495c7 0x20c46078656968f 0x162c2b14bd18c12))) (q (q (w 0x2b0c2b14c0f8922 0x15946418532990f 0x167c3344c838b12 0x32be19982e8993b) (w 0x22ba595cb2b1199 0x294a662c8b30af6 0xec0134a538922 0x96c5e84cd18072)) (q (w 0x338615e828699bf 0x145a4b1c49112c5 0x64c2b34ce381ba 0x339e1d188a899cb) (w 0xe2672c19b19c9 0x152456840b5816a 0x33ae2c4856299d3 0xbbc174834701c9)))))) (q (q (q (q (q (w 0x33044b18a4499db 0x33be0498c72948b 0x2af2678ccbf0a2d 0x1a6c3544abd812a) (w 0x56e0ad88bd0d37 0x33ce3038cc10cad 0x159a645cc8b001d 0x1f1267ac1570b1a)) (q (w 0x26e467bca5918ae 0x322a67cc15b13aa 0xaaa10dc00f0436 0x4dc1744cfb8bba) (w 0x94c3e24cfd85de 0x33fe4fc807506c6 0x36467f84ad18ad 0xd844dc851701c2))) (q (q (w 0x26e43e2815b19f2 0x33e428b80d902b6 0x1d161bb874498af 0x315c2358b9919ed) (w 0xdaa62bc15b1372 0xe8c44f4cf784be 0x2cdc4514cf99192 0x33fe11d82aa966f)) (q (w 0x1dd2658ccb110e9 0x7523bec77d1442 0x8740074d0184a6 0x31544924d039916) (w 0x1ebc681858b1a0b 0x29645b3856303ee 0x109c4ea80730bde 0x109e0ad8c570852)))) (q (q (q (w 0x94c1b183851249 0x17fc21180751a0f 0x33ea684cc3f02a2 0x3c68182590476) (w 0x32cc68282130b16 0x5643d78d090bde 0xd842138c3f02ae 0x101c3be442782b6)) (q (w 0x1ac41af85e099f7 0x1cc0fb8cfb124a 0x2e642128c3f14b2 0x315c21385eb0bda) (w 0x29643e2442782b6 0x33ee4b687c48bc3 0x1d428b817706c9 0x12b44ea856104ae))) (q (q (w 0x33ec2ee85e10c12 0x56c1b085ff08d6 0x2e642f04d05884e 0x34160ad8d050bde) (w 0x2f8c684c3850d61 0x12b403a4d0b82b6 0x1ac45f08607070e 0x56c1b08d050bba)) (q (w 0x17b465e4d05884e 0x55c1b54cbd8bd6 0x341412f800f1a1b 0x109c567800b197a) (w 0x1f2a213c15b06c2 0xec18583130612 0xe8c4654cbd8072 0x54403a4d059142))))) (q (q (q (q (w 0x343e2b18565095a 0x325c5478a590f5d 0x308c42a4c9782b6 0x4f46448d1191da) (w 0x343a644cc431112 0x33fc10d4d079a0e 0x16240078697041e 0x17ec1af8c550b16)) (q (w 0x2d9c2b489250ca2 0x109c64b8d07151e 0x2494358836102b6 0xd8c1c28c648437) (w 0x32cc68785f504a6 0x325c62b8361080e 0x21ba659c21b02b6 0x101c510c8891442))) (q (q (w 0x83c1554cff98ae 0x344e2c98c769a0f 0x19bc33d8d07001e 0x17d435887ab06be) (w 0x15a45b3892519fe 0xd846598577151e 0x86c2138c9702b6 0x1e1c576800e8437)) (q (w 0xd8c4b682810efa 0x158c2488361080e 0x2f8c12b856502ae 0x19ee62b821b02b6) (w 0x55c4b6828117a1 0x19ec653836304ae 0x2f8c256849104ae 0x56c1b085630aca)))) (q (q (q (w 0x2da213c21b084e 0xd7c306467b8336 0x15841b2477d8ad2 0x1f1433d8c9a97a3) (w 0x95c12e807502ee 0x1df42b08cf706d6 0x2f465e885e08cf7 0x109c0ad83610d62)) (q (w 0x86c0ad836112f6 0x29a42b08cf6992f 0x12b45b2867a994f 0xd842138c970efa) (w 0x2f4210dc21b02b6 0x109e1b0815b12f6 0x1ac42138aad17c5 0x2f52213c15b06c2))) (q (q (w 0xdec235851702ee 0x12b42b089d51732 0x17841b0815b18ae 0x109c1b0815b194e) (w 0x337a2b0c21b0d36 0x12440ad87c51a06 0x55c14084ad1952 0x158c2b28be31a16)) (q (w 0x56c213856112da 0x86c34d89250436 0x258c660801082b7 0xe8c467421b96ce) (w 0x93c6704427914a 0x86c492456186f2 0x1d22f0c15b0802 0x15a40a885e11a12)))))))) (q (q (q (q (q (q (q (w 0x178233dc15b0802 0x15dc6894aad8d62 0x22243db8c8e97a3 0x16644918695196a) (w 0x2ab41be8bd116ae 0x19ec24c841d0842 0x26e410d8b67080e 0x196c0ad84010bc2)) (q (w 0x1ac42108b58955b 0x21fc0f2886496b3 0x794611884297a3 0x21ec1d1887698af) (w 0x173c5e88c57191f 0x27944464c5798d6 0x315c47088f110e6 0x15643498c43027a))) (q (q (w 0x5407380110b26 0xdf45f9836d009a 0x2543f24bf382a2 0x17b43588b5717e6) (w 0x86c5b38407155a 0x5442f08b591372 0x19ec20e84010ad2 0x90464447e582b6)) (q (w 0x16bc2db85dd0556 0x85c4dc86a90d26 0x442bb85f90bfe 0x39c5b3858b0b12) (w 0xdb45ac89b9002a 0x10743f286b106be 0x86c33d856902a2 0x17841b0815b0802)))) (q (q (q (w 0x9062f087e518aa 0xabc3584361917a 0x9041b0856916ce 0x9060ad8401002a) (w 0x158a157cb8b0b7d 0x56e0ad84010482 0x9061b1829707e1 0x421b0c3770682)) (q (w 0x1782200c5930b2a 0x23ea0adc15b0d36 0xe429945e18af6 0x13c465545ff807a) (w 0x1a6e4fc8cec8cf7 0x314a1a9c04d06a5 0x55c2b547e583e2 0xa041cd4aad8022))) (q (q (w 0xda415082629717 0x12340084bf386ca 0x146c06f855e98af 0xcbc42d4c898a26) (w 0xce61d78338992f 0x304236ecc850db9 0x3459c4c118c8e 0x170c23785c09673)) (q (w 0xde40e98d00994f 0x146c183851283a7 0x5442438074860f 0x1012654c5650ac6) (w 0xa9c32b4cb3888a 0x97c0ea84910c12 0x329463b4cdf94d2 0xeec1dc800e994b))))) (q (q (q (q (w 0x33fe64d896c99c3 0x1b4c2de85531999 0xde61bc8948999b 0x159a4a4c52d0a25) (w 0x18cc5754ccd999a 0x247c45388d11a03 0x180c1b44d079252 0x305a685c37b0ad2)) (q (w 0xcbc4224d1386f6 0x38428d4d15864a 0x21fc18988969a2f 0x21f418988949a33) (w 0x347608180389a37 0x14ca49bc54d126d 0x159268fc5890a7a 0x2c343324d218b1a))) (q (q (w 0x146a691c9211222 0xcb44214d2581b2 0x111401e48438656 0x34a629a85129a4f) (w 0x714239812d0a29 0x19cc0c5816d02b6 0x13e42a2895d055e 0x16242de4d2b8aca)) (q (w 0x34b636784f90a7a 0x34be28d854d16b9 0x34c60c5816d0389 0x146c35880b915d1) (w 0x2d3c27082dc95d3 0x28dc5ce881909c3 0x79419285cf0822 0x34ce1b883d2969f)))) (q (q (q (w 0x29f43b68b4b0c2d 0x2cd449a476d864a 0x2d3c31e876d074e 0x173c51b84a5017a) (w 0x138249ac1e5064a 0x104451b8b9d1696 0x13860f283250b9e 0x1dbc37c80c905b9)) (q (w 0x22da5a7c3250c2e 0x24d446586c5155e 0x18440ad8ae911da 0x21bc51b81e5064a) (w 0x1fcc3db89191112 0x2abe32d89251066 0x274636781c313a1 0x2eaa574c4b502b5))) (q (q (w 0x6b42d54bab8d86 0x10fc2ed4d359636 0x2cf20fec00303fa 0x3a42994d378b02) (w 0x80c2ed82fd085a 0x8cc3ed801c9a73 0x78c13582710dda 0x2e7469b87010fae)) (q (w 0x16042bf86b9074a 0x2cd43eb47db8656 0x34ee34a88a0973b 0x24f2066c2750199) (w 0x2c9e37980a9164e 0x34f62038a3502b5 0x22da69fc5450a25 0x24945de86731372)))))) (q (q (q (q (q (w 0x1d340fe4aaf955e 0x1b6c0a380ae83fb 0x122c25b41478e2e 0x1c5e2a98a3a8db7) (w 0x2eb251dc6c30d45 0x176a6a0c80b064a 0x240201ac0350066 0x1294696876d0b0a)) (q (w 0x2f42e7863d11a2 0xc942708935146e 0x350444788f31962 0x2f601a89930cb6) (w 0xd940ac84a90ea1 0xf5c409836d12f6 0x1db604f809d073a 0x1d2696c61b0db5))) (q (q (w 0x2a941b18d4384ae 0x329a552c389075e 0x2eda6a2c0750382 0x13e43678d450c3a) (w 0x2743b683d4976f 0x31ec40b476d813e 0x75c101880f0eda 0x27c04d8b310462)) (q (w 0x205c38b88028edb 0x13e43b6832b065e 0x31ee25385ca8e2f 0xf6e479841907b6) (w 0xf6c2c28c1b0dfd 0x175a6a2c8f31202 0x160c6a24d478d66 0x34e44534d459202)))) (q (q (q (w 0x2e746a2853d0d2a 0x34e601a89930aee 0x95c0f9865305dd 0x27e41b1897b06ca) (w 0x17626a2c39d117a 0x2822100c2010c7e 0x25d449f88a70376 0x18c433886450c8e)) (q (w 0x19c63678389176e 0x23446a2832b1a71 0x34b438b82010ce2 0x15dc5578d3d017a) (w 0x1c0205ec5fd09f2 0x15fc2c08d3703fa 0x80401a89930af6 0x1c5e34a88a683fb))) (q (q (w 0x78c135822d0406 0x23cc48b81fd0fae 0x8b622c883f18c6 0x15ec135c6951185) (w 0x318a69cc8c71126 0x8b418d8d498e2e 0x2f643a80bd0bfa 0x8b630d815b1a59)) (q (w 0x22ca05ec0bd123d 0x7f45e64d2d9372 0x22120feca3b08b2 0x24d459a87db1a5a) (w 0x1f5e3eb80351326 0x351a3edc55b118d 0x1604380874d087e 0x1f5c3ed857b0afe))))) (q (q (q (q (w 0x7f40f185cf0822 0x28ec30c84590cb6 0x205a0fec201006a 0x27404f855b0f62) (w 0x172a0fec61903fa 0x6bc4ef85ab093a 0x1f5e5f08be28f63 0x225a3edc39d115a)) (q (w 0x1f6c4b289df8d2a 0x23a42bd88e50aee 0x34b62ad88c08fb7 0x7f651d81fd0fb5) (w 0xcac18d855b1a71 0x2bca0feca3b03fa 0x1e6c36e836902ae 0x2f8c12b8385160a))) (q (q (w 0x15dc0fe88610c32 0x1b7461a836883fb 0x2f8c12b83850f36 0x2f40fe88b50c32) (w 0x2f655785fd0aee 0x7f66a28935111d 0x1bcc1e9817d1279 0xf6c2928c1b0152)) (q (w 0x18f445386951202 0x223c6a286bb12ca 0x13e4116865b126a 0x1f6e10080351326) (w 0x196c3ed81fd1739 0xd44c984f9045a 0x1db46a041fd91e6 0x350a3b6c4f9045a)))) (q (q (q (w 0xd943edc36302a2 0x223c31884e0986b 0x8b44688671176e 0x23cc01a899309f2) (w 0x17f405e876d03fa 0xee445341fd955e 0x27e46a2836312ca 0x24d449f888f04ba)) (q (w 0x23cc01a8993117a 0x28ac1fa44e18cb6 0xdec32382c30762 0x22f4468893f0d9e) (w 0xe243ed89448587 0x20fc27082c28edb 0x8b40fe858d0b16 0x7f655785fd09f2))) (q (q (w 0x8b44688671111d 0x162c16144e189f2 0xcac19284e10b1a 0x17f427c822d03fa) (w 0x18f459341fd955e 0x12da161c6bb173a 0x186c270c48b09ea 0x2bf41618d450ce3)) (q (w 0x2f3449a888f1002 0xd44c9832b0cb6 0x34f440a88f30402 0x7f405e8aaf0bfa) (w 0xe744b288a68fb7 0x2d3a3b6c76d154a 0x32c4515ca371696 0x1db2593c7c3111e))))))) (q (q (q (q (q (q (w 0x19c632d8b270ce2 0x1cc4bd81f30ed5 0x223c55283af06ee 0xc2c18d8325114e) (w 0x234469e8afd0ce2 0x2abc2fe88bd179a 0x205447987db03fa 0x7f643a80bd03fa)) (q (w 0x313a338c7a70d61 0x21e43edcc3517c2 0x1b146094aa58ce2 0x138630c84e0964f) (w 0x2004161839d1549 0x2bf44c9832b126a 0x28da49ac201006a 0x21ec5a581e5169e))) (q (q (w 0x19c4593899315f6 0x12ec2eb4aa58cb6 0x205449a8aa4964f 0x2f3430c865b15fa) (w 0x2a9630c8670926b 0x173c1b884a50ee1 0x28dc19582d91032 0x21fc5e88d2d1033)) (q (w 0x24d440f87a5154a 0x18640ad84e10cb6 0x284416d49359476 0x17340d480c1169f) (w 0x1be43b786170b96 0x196c40083231696 0x201c3e7878d0c32 0x1f3e0068af28f1b)))) (q (q (q (w 0x21743c6855b10c5 0x21944358afd154a 0x56c2708a3b126a 0x2abc2fe81fd0c32) (w 0x2c8444340bd817a 0x18643618bab0d5e 0x7941928a2a83fb 0x243c57e8aa5110e)) (q (w 0x18640ad84e103fa 0x1ecc43688eb123e 0x17f432d80bd105e 0x34c01e40bd955e) (w 0x34ac0e28cc30a2a 0x1b3c0b6818b02b6 0x303c25486730cde 0x15142b2895d055e))) (q (q (w 0x27404f83d483fb 0x21d44ba8d48855f 0x2f42bb81fd0d66 0x12da0fec5fd155e) (w 0x122c3c6c4f50846 0x7f448f48658c36 0x56c69f85fc83fb 0x28ae4fc8c34926b)) (q (w 0x2d841e9816b0585 0x24dc42d8a1b035e 0x1ffc3e182d31a8a 0x21d4468832b107e) (w 0x223c65888188587 0x21d446882010586 0xb0e5e687c3107e 0x1db200ec01d0465))))) (q (q (q (q (w 0x8da119c937192e 0xb7416c84a502ce 0xc9451b85cf1696 0x21d4119888f1962) (w 0xf1c45e87c3107e 0x17f4432865b0586 0x2f449a815b03fa 0x145a119c91f155e)) (q (w 0x15142e3823782e6 0x345c0708c7e8edb 0x24d60a88d0a9033 0x2a9643c8a3710c1) (w 0x2a9449a8d3d0585 0xb0e2fe88190c22 0xb0c4368a37110d 0x19d433b876d1032))) (q (q (w 0x7f411986110ce6 0x2abc05e88650cb6 0xc245c141fd8bfa 0x2af41c28a63043e) (w 0x1d400980b10b32 0xd643e08565129a 0x1b0c2a68b5d02ee 0x19c42898b890a36)) (q (w 0x1864351815b0d62 0x2f443281fd0ab6 0x32ca05ec5fd155e 0xecc59c41fd8926) (w 0x13a4507421f8762 0x184379875d127a 0x165412e800c8467 0x5644b6899906d6)))) (q (q (q (w 0x19144b0860a8587 0xeec1dc8b390922 0x19d605e892a86b3 0x2474452842707f9) (w 0x1f6a1fec873119e 0x19c444683fd06b2 0x19d42fe815b09c2 0x1e6c59c4359817a)) (q (w 0xff43ed819d0772 0x1384338888d06b2 0x17f405e867502b6 0x19d42ad80bd1176) (w 0x248a1acc0bd1246 0x2f41ac86750c32 0x95c0f88286817b 0x1dfa1acc37f058e))) (q (q (w 0x2c140eb81eb130a 0x27ac0ea43fd850e 0x25b43e281eb1652 0x2f8c2bb825712a2) (w 0x138648f8577017a 0x183233aca5b00e9 0x3044556476d8916 0x19d240cc4930f36)) (q (w 0x122c534476d8eda 0x238c4eb88f290cb 0x254630e8be2926b 0x58a270c57709c2) (w 0xfe24b0c5ff01a2 0x11824f5c3490386 0x95414340438086 0x284c38741eb83d6)))))) (q (q (q (q (q (w 0x22f212ac493080a 0x191c661428789c2 0x1c1a270c79b001e 0xa1c4924a0f8312) (w 0x284e4e2820a850f 0xd6252dc37f199d 0x2a965f183598c3a 0x259c0b484a70ee1)) (q (w 0x24d420b898504de 0x1f0c41f88e311e6 0x24d605e85f50cb6 0x30d2116c4f70459) (w 0x2bce1d78aaf86f6 0x21f41918d1b117e 0x2f42fa88e29643 0x2e645ef86769707))) (q (q (w 0x10dc22f4b9d82b6 0x2ede050809b1046 0x17d45ce8d291971 0x2f4649a8287017a) (w 0x2a945ce89491911 0x24d649a80bd0bea 0x25262498bdf04a9 0x18c0af84150815)) (q (w 0x184433b89470b96 0x13ec1dc87eb114e 0x29644cc8c9b0916 0x2ac0ac896d133e) (w 0xe7441f87ff0f86 0x75c3e38c8a8817 0x18445f185cd0b2a 0x1e2c304849100de)))) (q (q (q (w 0x102a20ac25f1306 0x32d446886d51696 0x267c64d83b90762 0x18c420a87c512da) (w 0x32e4447839d0d76 0x24d448f8d3d1292 0x2f4414380bd0bea 0x55c270440b9706)) (q (w 0x1f143c38cf70cda 0x252465c840b0586 0x2f42fa891f1a7a 0xc22143c8bd050e) (w 0xa1c495440b873a 0x2c143e84287924a 0xb1c12b81eb07fa 0x186440c8be3070a))) (q (q (w 0xff6137877083d7 0x259c4eb8169094e 0x22b44098417130a 0x264c0f584159156) (w 0x2d7236ac5770cb6 0x146c245853b0ce2 0x1b542b285630a26 0x236236ac5770c32)) (q (w 0xff23f5c8d50af6 0x275c57e881982d2 0x270c4728417130a 0x1fac5db86b3179a) (w 0x17d432d89931476 0x1fac51d8c608fd7 0x17d430c815b0daa 0x5541c28c728dab))))) (q (q (q (q (w 0x146c245866f0ca6 0x158c35884a90d52 0x55630c815b0aca 0xa1c05e85770daa) (w 0x17d40aa81ea8dab 0x2614589881883d7 0x22b43f5c41713ae 0x20545e681eb1156)) (q (w 0x55432d8a3b1326 0x1b5414380bd0bea 0x8b45b286ae82ab 0x27c20f5c6190d86) (w 0x1cbc49e88950576 0x78464d86f30772 0x2c843bf88bf1696 0xff240cc19d10fa))) (q (q (w 0x259c4eb89850ade 0x13ec1ec881887fb 0x674248849309c2 0x26e432d87db0c0e) (w 0x18f431f8aa30c32 0x1c462443d98c62 0x1a8a27dc7db17c2 0x1aec1ce84fb0cde)) (q (w 0x196c57e83fd07b2 0xf660f58bcd1326 0x326c12e8b651609 0xff630384930fa2) (w 0x122c12a8a590fa1 0x10043e8425580e2 0x9541fe864714de 0xf6456f859509c2)))) (q (q (q (w 0x56c0f58035102a 0x1e6420a42558c32 0x17d4112865b04aa 0x131419188a884ab) (w 0x19c403a838510f2 0xdb433c81770db6 0x156c35886a90a36 0x95630c815b04aa)) (q (w 0x146c1b683230a61 0x23ac2ad86b11192 0x7ac443890f0fd6 0x18640ad865b1372) (w 0x236c45a87b3105e 0x2f40aa85f504aa 0x31420aac6d5050e 0x19e435441eb8c32))) (q (q (w 0x18640ad81eb0db6 0x55614381551176 0x7ae21f841102d1 0x23b212ac6eb0085) (w 0x1dc21ecc8dd12ce 0x9bc1ec856f0ada 0x2444476898513ae 0x23745ab89931066)) (q (w 0x32921ecc5f50cb6 0x146c4dc80e30a76 0x5445cc86730a26 0x15942b183bf16ae) (w 0x17d40aa896d07b2 0x1be2071c287017a 0x185c4b3876f0ade 0x22da1ecc9111626))))))))) (q (q (q (q (q (q (q (q (w 0xf62071c15501c6 0x26144eb858904de 0x264c41988ed18ee 0xf6632d857711ba) (w 0x232c44483230989 0x56c4dc86b106da 0xf642ad89950ce6 0x2f407188b70bea)) (q (w 0x5544918155050e 0xcf40f88242817b 0x55600980e481c7 0xa1e1bd83b107e9) (w 0x2e5a1ecc0110f91 0xd8a1fec5b10386 0x19b426b4401849e 0xd9220ac483096e))) (q (q (w 0x87c1b244d78542 0x87e0a88569099a 0x1db2270c25706d1 0x219227dc1f303a2) (w 0x153456845318c36 0x19b61be88b68b63 0x1abc1fc81bd0c49 0x13cc2de46738d8a)) (q (w 0x7b46548cfa8cf3 0x313417746d583e2 0x1f140f6825f18a6 0x1db6492896d0952) (w 0x13cc666848b1249 0x17e43b689f90702 0x327a3b6c0bd0bf6 0x4c65d8b2919b2)))) (q (q (q (w 0x7c40fe896113b2 0x1db63b688bc8f93 0x229a3f5c3231089 0x32d407488d1147e) (w 0x16f423286951a3e 0x17e4369892b0a7a 0x75c4a946d3817a 0x97c0ea8b4b03c2)) (q (w 0x7e43e283230396 0x23441ed888f0876 0x2ebc4d889ad0952 0xd449489250c66) (w 0x25b436989011326 0x1db405e892b11e6 0xc220e5c91f117a 0x26b449f81f90772))) (q (q (w 0xccc0748929117a 0x1b4e4808d070a4a 0xa245a581e10dfd 0x223c49f828f0646) (w 0x18cc5d788d107b6 0x264c01a898d1252 0x247c36988f31202 0x15dc2c4858b0b1a)) (q (w 0x2f449585fb0396 0x1b4e14086dc8397 0x72c3b6cd3d1a7d 0x1c5a0e5c0bd0bf2) (w 0x2fc37847178746 0x81433386df0c2a 0x1d3c3a486e70562 0x1424208843f0e96))))) (q (q (q (q (w 0x95c0ea40bf8a16 0x25b45f187c503e2 0x8160fc892503fa 0x341c35d83330815) (w 0x8143c28c6301d2 0x34f44d688bd03f2 0x81649489170c66 0x1c5c18480e90f09)) (q (w 0x1aec0fc8333073a 0x245c31989ad1a0e 0x8142bb892911a2 0xac464e4205923e) (w 0x15fc2c08a7d017e 0x341a05fc633163e 0x116428f80bf0d2a 0xa3c1d28a7c817f))) (q (q (w 0x318c48086bb131a 0x7845a586f1017e 0x176441f87ff0f86 0x2c7c468888f0646) (w 0x24a44d889170c66 0x72c102891f11e6 0x2f42fd85f91256 0x318c29b8532817f)) (q (w 0x2c140ca810f1a0e 0x95c515833306d2 0x2f8c0398a5b06fe 0xc2469287fc821f) (w 0x1aec199839d0e2e 0x249408785771a0e 0x22f449b842d03f2 0x234469e89b1135a)))) (q (q (q (w 0x14ca087c9290c66 0x352435b85371496 0x216a102c57718c6 0xbc5c681ad0246) (w 0xc2437486f10676 0x14944c680e914fa 0xe9c1d286951202 0x81468386bb073a)) (q (w 0x2c7c4d8842d1696 0x223c19185d903f2 0x234448b8633021e 0x24a43e187ff107e) (w 0x2fc48f8459044a 0x24ac2fc85fb0396 0xc4c17c40bf817a 0x22f436a876a821f))) (q (q (w 0x283a0e5c577067a 0x3a4453810f0412 0x167428f8d1f0d2a 0x15ca205c83f0ffe) (w 0x2b8c02046d58eca 0x39c26c850b02be 0x50c23980b90162 0x70c2a98049028a)) (q (w 0x1ba2058c59d0692 0xa40b2802f028e 0xc9c4ee811d023e 0x10ec058885b018e) (w 0x24041ed85850a42 0x13040e5888f0816 0x34f44d889ad085a 0x17e422c85fb044a)))))) (q (q (q (q (q (w 0x1ffc3e180bf1256 0x23cc4948633107e 0x83c60c40b1817a 0x17e43b680b0823f) (w 0x33545f140b1817a 0x7f416187c504be 0x9c45341478b12 0xe740fc80e905ea)) (q (w 0x51c4808525004f 0x7e449288bd073a 0x18cc69e89ad0d76 0x17e42fd80b11252) (w 0x2c648f80bf017a 0x34f44d889bb143d 0x247c2a085771252 0x104421f41478092))) (q (q (w 0x1c0402d874d08d2 0x72e51282091676 0x229c0e58b8911e5 0x2c7c4d889ad0d2a) (w 0x216c2bf85811a7a 0x1f0c3ff883f122e 0x147c22c82250c66 0x51c494891f05a6)) (q (w 0xb0c4bd87c4828f 0x22f41ce81fd06ee 0x18cc69e86bb124a 0x51e0a38929123e) (w 0x34dc216820511e5 0x8241038b4b1362 0x18cc2bf83130bb2 0x247c48b888f114e)))) (q (q (q (w 0x1a543e187ff107e 0x19943088a688397 0xb0c26c89ab0f8a 0x22f41ce847303fa) (w 0x26c435d842d124a 0x18cc02485411a7a 0x51c49481cb123e 0x17e449580bf0162)) (q (w 0x19920e5c0bd0bf6 0x28cc4ee85c90b3e 0x81447980c70a1a 0x223c19389b1085a) (w 0x247c319891710b6 0xdb455a81d4840b 0xb0c3e2897b04be 0x7e445e81fd073a))) (q (q (w 0x26b41938d3d0d76 0x216c44789250c66 0x51c4948205123e 0x24ac2fc85fb0396) (w 0x51e05e80b1017e 0x26b429280270d75 0x247c63189010c66 0x2f42fd81471252)) (q (w 0x324a013c0b1017e 0x122c3d387c90ca6 0x14f42c4856519d6 0x7c403a40b18686) (w 0x54417484af017f 0x2c445b83831372 0x16242b28ceb0686 0x1734329897e8163))))) (q (q (q (q (w 0x1e9c33886110c42 0x17fa0a3c9210916 0x194c0a782ef03da 0x1e9c338862108fa) (w 0x159467581fd0916 0x24620a7c53d0b12 0x202468f842d1362 0x2c40a3814f0d2a)) (q (w 0x16242b28ceb13aa 0x347c34a88088163 0x2c46748d3f08c6 0x22da058c5890aca) (w 0x51e36c897913da 0x17ec0588027017a 0x2c601380bd0bf2 0x1ac464980db08f9))) (q (q (w 0x72e27986da829f 0x7f64bc87a70d4e 0xd0c06d81bf1591 0x7f435842058aa6) (w 0xb0e23e815b03fb 0x115a035c61100d5 0x58a17ac483090e 0x12dc308894b197e)) (q (w 0x1242a9847305ea 0x2ba43d384f30706 0x58e1a1875b0f4e 0x97c2c5858d15cd) (w 0x1f6c33a8be30542 0xf6e038867100de 0x8ac2b3860303a9 0xbbc11c80d502de)))) (q (q (q (w 0x1c4338839505d2 0x32bc64c85770952 0x18441ed894b072a 0x58c16180710ce2) (w 0x2f42fd85f9004e 0x56455340b18162 0x75c45b8c530026 0x1ac43088a910b9a)) (q (w 0x8e61c188b682c7 0x2f42fd80b102c6 0x2f42fc876d004e 0x2c601380bd028e) (w 0x51e0a88ac70ce9 0x35465f84930529 0x187c23e8621028e 0x7b44e7838d0d62))) (q (q (w 0xe3417440d5867a 0x2f42fd833d01aa 0x22da06ac0270162 0x3543588a050ed6) (w 0x17ec058838d067a 0x1aea058c027017a 0xc8c44340d598c2 0x11f435841639192)) (q (w 0x1064020850a8587 0x5e405c80dd11de 0x1eec41b859d02a2 0x79c45c81bf02be) (w 0x1ac430885cd0b96 0x30d21edc88b0586 0x50c53887a30772 0x18cc69e80a68817))))))) (q (q (q (q (q (q (w 0x172c251881c814f 0x79c610850b05ae 0x33e447c8a4f05ba 0x227c464888711d6) (w 0x102c185833b014e 0x2e406e86ad0b66 0x15dc2c4858b0b1a 0x1240a88be302f2)) (q (w 0x1bc0af80710aa6 0x29a205c611037e 0x11a6319866509b2 0x17e42a985fb0092) (w 0x159e45a8487817a 0xb0c35886110816 0x2f42fc85fb07b6 0x43a1edc0b1004e))) (q (q (w 0x1b64356440b8746 0x9c05e83db0b67 0x19d65b288b887b7 0x117445c46e98396) (w 0x1aa2374c6e90e2f 0x34f437486d90e2e 0xf6c01380bd0bf2 0xe8c4b8810e8dd3)) (q (w 0x22bc448898d0876 0x320c19d88a910f2 0x26c40fc842d0486 0xa044c98baf135a) (w 0x224238bc63304fa 0x102e45488790816 0x51409e833b01d2 0x1c5c1cb81bf02ee)))) (q (q (q (w 0x56c0e58b65116a 0x17ec02480b1004e 0x17e42a986e907b6 0x11742b3413d817a) (w 0xf6c013813d0c22 0x15ec575413d8dd2 0x22cc44888af0acf 0xcec05385411152)) (q (w 0x9a38bc6330092 0x4f43b2c6d90d52 0x1c5c558476d817a 0x11a42378667135a) (w 0x17ec4a586330092 0x117445a80bd0bf2 0x1ba409e876d0c22 0x9a09ec02707b6))) (q (q (w 0x9741b446e98d62 0x1db65b288ba8e2f 0x22ea3c2c15b0396 0x1aa23c2c78508ba) (w 0x1e1436c88bb08ba 0x2f42fc813d07b6 0x844121413d804e 0x4f4243892087b7)) (q (w 0x1ba448c8611017a 0x2f401385b3027a 0x13cc5b288b6890f 0x24840248027014e) (w 0x154c24385fb027a 0x4f448c80bd0bf2 0x16ce2a68512814f 0x1d9605e80a70ec9))))) (q (q (q (q (w 0x2444476828f1679 0x2844d888fb0976 0x19942a080331346 0x232c19184690bb2) (w 0xc1c01081df03ce 0x12d452c88890b9a 0x2a441cb807512e6 0x9c3b28611050a)) (q (w 0x4f44908cad0092 0xdb42fd85f90162 0x2f405386d9090e 0x4f4491813d1232) (w 0x29c44c587a28067 0x329c5d2858b0b1a 0x1b1c0e1855313a6 0x228a053c3490092))) (q (q (w 0x23f451386b5021e 0x6f40a180e9153a 0xd2402486b108fa 0x4f605389131116) (w 0x6a437980f71279 0x17342e5815f03ce 0x2a74358861108fa 0x150447788fd15fa)) (q (w 0x18f431f813d0a9a 0x222c3fb87bb106e 0x13fa09ec0a71226 0x10b447e84731332) (w 0x3a469e85d7153a 0x6f40a2814302de 0x124358861f08fa 0x4f405389130692)))) (q (q (q (w 0x25c419c88a2860f 0x3a445c85d903f2 0x14942eb843b087a 0xc1c2a08c5f11fa) (w 0x1eec41b80a7027a 0xc1e2758cf2827b 0x14245815b096e 0x248409e84878aba)) (q (w 0x17e401380330162 0x10ca09ec0bd0bf6 0x13fc2b4856513aa 0x184423444339332) (w 0x17ec2fc80490dd2 0xcc243813d017a 0x121e05e85f9004e 0x1d963198aa90b99))) (q (q (w 0x1e1635886db0ab9 0x26b40fc87650c22 0x124243846f08d6 0x17e401380330692) (w 0x121e09e80bd0bf6 0x9c019866d0d61 0x2ddc3b24487890e 0x12409e84870c22)) (q (w 0x17ec01983490bf2 0x27840a0413d817a 0xe442458569197e 0x1ac4243c37d0aba) (w 0x10ca336c3490092 0x5140a180dd02de 0x10ce30f847d037a 0x29c1a480490cda)))))) (q (q (q (q (q (w 0x10b40d0802a8cdb 0x149407485230286 0x19b463088f91a7a 0x29c48783490092) (w 0x344c07c889e8057 0x20bc2e688b50352 0x2e40b7850d0fde 0x11f40af81bd156e)) (q (w 0x3a43c286110c3e 0x23ac63088f90a4a 0x11bc2a6846b0a82 0x246405383490056) (w 0xcc058813d110e 0x2f42fd85f9004e 0x12424386e88057 0x17ec01380330692))) (q (q (w 0x10cc05e85f90a82 0x29c1a480490a82 0x17ec2fc80270066 0x315445d413d817a) (w 0x17ec2fc8027014e 0x66c2cc4433817a 0x101c23984c9090f 0x22ec2e5842d17c6)) (q (w 0xd2402481430a46 0x17ec2fc80a718b2 0x188430888ff017a 0x4f4219847d037a) (w 0x19b601980270056 0x17340d480f91539 0x344c45285cb0dd3 0x153447888bb02a2)))) (q (q (q (w 0x187c23e815f0cda 0x4f447f84330c22 0x9c01980a7122a 0x20ec3fd85fb0bf2) (w 0xac05e80b1111a 0x2c12015c02b1246 0xc9c424403384ae 0x1b6435440a790f2)) (q (w 0xdb45b28722827b 0x4f609e8d3f0d62 0xc1e24583070db5 0xac0ad8c7d027a) (w 0x2f42fc80270162 0x56c05e85f9060e 0x21544ee88ec827b 0xdb468843079112))) (q (q (w 0x10ce69f88890d62 0x4f42198c55116d 0x9c05e85f902b6 0x2e8a219c02b0162) (w 0x1064133866d8976 0x172c33386651362 0x11b423447658b9a 0x1d9443f85451a7e)) (q (w 0x1e4440584590b3a 0x99c031825088d3 0x17343338b1f135a 0x202c3c88469110a) (w 0x2cb2234c88b1682 0x10640d480610daa 0x34fc0f388ef08db 0x1fdc69e85cd0b96))))) (q (q (q (q (w 0x1b562ce88370f76 0x26c40f3849d0cd9 0x17342e58baf0cca 0x1b54336c6331326) (w 0x57c23484590b3a 0x2c4219861108fa 0x17e42fd8225004e 0xf1c1b946d5817a)) (q (w 0x2f0435687390db2 0x10640d4845d0df2 0x11f40af88ef1172 0xc9c3fb87bb106e) (w 0x184442b85cd03ce 0x180c60488b88ecb 0x15944a685690b32 0x146c5c48b5d02ee))) (q (q (w 0x11a469e85cb0eca 0x10cc308847d02be 0x89401380b10056 0x1b5405e85f90bf6) (w 0x10fc374820a8dab 0x1d1c3a7872b0836 0x137403086f907f6 0x26b40ef81e70516)) (q (w 0x19945c880351362 0x17342e58baf0cce 0x1ba6319866d1326 0x11f40af84690daa) (w 0x2c42198611044a 0x17ec2fc8459004e 0xe8452b4469817a 0x82c21f82b90632)))) (q (q (q (w 0x1c0c3a48a7d0e6a 0x1141fd87550eba 0x26b40ef828b0976 0x199c33280351362) (w 0x15c02e85cd0b96 0x15e336805b00a2 0x15c183856f11d9 0xc1e65682250dd2)) (q (w 0x106c01786ef0e8d 0x6ac06183fb0246 0x21542e589b1064e 0x1414374805700ba) (w 0x32b44448921060e 0x10cc308822508d2 0x17e422c80b10056 0x11b2017c0bd0bf6))) (q (q (w 0x15e2e685cb03ce 0x180c0eb830319ed 0x22d42e887790b12 0x101c20f85650ad2) (w 0x145c69f8b5d01ae 0x167402b88eb0a8a 0x1ecc3f7882f0c22 0x17623e815f110e)) (q (w 0x308c519826d1675 0x305c44f8a4f0bc6 0x1ab45f186d90aee 0xa445a845d02a2) (w 0x1ecc3f7882f018e 0x188423e83271236 0x2d7c40e40c3921e 0x25342cc817b16fe)))))))) (q (q (q (q (q (q (q (w 0x146c6308b5d0aca 0x34f42e581e71712 0x28c3d987ef0b9a 0x18ec181c887121e) (w 0x30c475847d02be 0x174308890f0146 0xac44388531236 0x2f421985f90162)) (q (w 0x352183c027005e 0x34f41818b89051a 0x30c47583070cce 0x57c02e890f0146) (w 0x9c219861108fa 0x214c05e891b0bf2 0x2c401788870056 0x1ac2017c02f1232))) (q (q (w 0x17e40ad81cb0eda 0x176013802f017a 0x31c4ee871d0081 0x30e2e584190642) (w 0x23c4061806d119d 0x167442c883b0f7e 0x30e23e815f0c22 0x1aec45d839d19ed)) (q (w 0x107c2b287b90aee 0x145c69f8b5d01ae 0x17423e80c30a8a 0x223401580270bf2) (w 0x2f449386330162 0x172a015c02f123a 0x1ab202ec5cd0352 0x1b6445d80b188ba)))) (q (q (q (w 0x22ec10f8be28187 0x11f431080c3000a 0x2f4013802b027a 0x9e0178923005e) (w 0x12d42578cbf0a35 0x1ab435483830f4e 0xbe06081a88057 0x2f61c6833d0eb5)) (q (w 0x30e16e85c90a19 0x18dc2ec828b0ccd 0x4f6082803881ab 0x146a0e5c4930435) (w 0x170a10dc56518e6 0x2a6c472421f8382 0x2edc40d428d91d6 0x19dc3cd4303905e))) (q (q (w 0x10ce16283ee860f 0x50a234c33d1275 0xe62236c18f0332 0x1fa21ccc49b04ee) (w 0x1c6c0d945d18922 0x19b60f88cae8bc7 0x19c236ac4a318f5 0x34bc28946e9952a)) (q (w 0x1cd628382da8ddf 0x1d1e46583191141 0x1d6e48881af10a9 0x1d9647d896910a9) (w 0x22e44308a171151 0xbe064802e8edb 0xc3c44647798a16 0x1e160e7803a861f))))) (q (q (q (q (w 0x1ee617481d71309 0x50c538819907e5 0x32423e4c1c30aaa 0x151c28947fb801e) (w 0x1ffe0498cd28ffb 0x88a404c6331251 0x20244e14819854a 0x2ef248ac8e31202)) (q (w 0x2ffc44e49358d7a 0x2a74488486b90d6 0x1b044da493791f6 0x22fc4e188c29277) (w 0x1b6c33849478c66 0xefe35f83be9293 0x28dc1e886151459 0x14244008419129b))) (q (q (w 0x254e15b831f0af6 0x254c2b7856d1299 0x1db24a6c2b7063e 0x25341b686b10c22) (w 0x18cc2bd8523087a 0x1f6443088b31152 0x21e43cc8813115e 0x196c45688b714ee)) (q (w 0x270c47b476d916a 0x2e4c45748d991b2 0x2364455841709ca 0x32e2146c633051a) (w 0x1d0c09d48d998c6 0x2cc0b780e4929b 0x1a1c2dc83f681cb 0x73c11182a7054a)))) (q (q (q (w 0xfde165824b049a 0x7d41fc8283152d 0x92c12681cf1686 0x13e42de45b98596) (w 0x132c22b49538d92 0x25864ea84710806 0x12427385bb08f5 0x15944ea8c430aa2)) (q (w 0x1554585497f8ac6 0x15444a9498b8d9a 0x267e30886649333 0x26d62aa834f0d49) (w 0x22bc42487e31121 0x1b8c45b49d99166 0x12bc31546e3917a 0x158c4d5896093c3))) (q (q (w 0x18cc2b349618aae 0x22cc45788a91122 0x1b8c45c868f116a 0x1a3445e88b714ee) (w 0x17621dfc8bd077e 0x18fc35d45678412 0x268c2ec4a05874a 0x27c1eb49a38c6e)) (q (w 0x168c1ea4a0f813a 0xd2441c4a1f8cd2 0x123e04a848e9073 0x273a229c4d108a5) (w 0xb4c3424a278662 0x9860a882608d0b 0xd82071c2c501c5 0x97c4ac43618762)))))) (q (q (q (q (q (w 0x280e3658a0292b3 0x902301c6031415 0x16d41fe42418762 0x51e0a3807487fb) (w 0x8ca2dcc6cf0b71 0xc842184233960e 0x282e0118a408863 0xbe407d80f91281)) (q (w 0xe2e1c58b169283 0x2fba516c3bf1175 0x2c6c5b74a3f8c2a 0x290657e8a3f0de6) (w 0x292e2a984f91599 0x13fa52bc5f30d01 0x2cb402e4a6f8966 0x2a6e00787d0952f))) (q (q (w 0x1dfa551cb250b95 0x1dfe0068011001e 0x139a552c68f1131 0x2bdc2cc819b0322) (w 0x2aa62ab80490bee 0x1db2558c68f13b1 0x22e445e828d1552 0x28b416986e31562)) (q (w 0x340088a9a851b 0xd342ab8b188edb 0x22f453b88b69537 0xa3614688b49563) (w 0x2a163438a850d01 0x6a52bc2c114ad 0x2afa2dcc34b0b72 0x13e400d8ab58096)))) (q (q (q (w 0x15445ec4ac78aa2 0x2b7e30c88b6959b 0xd46352868f06a1 0x22e426c86330cc9) (w 0x1afc2a88acd0b8e 0x276c4554ae38c22 0xa141cb817515c6 0x22f435f86a90d5a)) (q (w 0x15dc4578ab105a6 0xa3645a8a2d051a 0x28b61a585f70d49 0x30a2571c28d1175) (w 0x24d445e4ae78676 0x2ba468088b895d3 0x22a41df85771122 0x22d457188790d1e))) (q (q (w 0x21e449d88bc877f 0x88a1dfcae3077e 0xa6612682490532 0x22da1dfc3bf1175) (w 0x2afa49dc6bf12f2 0x154427c86a5134e 0x24ec45e49a78d92 0x1554538493b90f2)) (q (w 0x2ba601782d895c7 0x18c43c5806f17c5 0x25b425487c50d76 0x1a3c4534b0b8746) (w 0x234463189251616 0x2da585c699077e 0x1e045628bd31352 0x249467b8b670926))))) (q (q (q (q (w 0x16640cb819b033a 0x2c2e34c83bf1616 0x12442b48151060d 0x2c2c34c83bf124a) (w 0x2c2c35e89949617 0x1bc2585c699077e 0x28141478a7d1566 0x2ace291843d09c6)) (q (w 0x2aca556c4931559 0x1a3c44b4b139002 0xc344a04b1795d6 0x2c5c46049418746) (w 0x23a447786330af6 0x23a658588e511d6 0x258258bc68f166d 0x8ca554c5f71552))) (q (q (w 0x6bc56d8b6106de 0x1aec31e8aa910ae 0x1eec4898459162e 0x317c48d8a050fee) (w 0x317429142339616 0x244c62f88010466 0x8a2119cb0b11d2 0x2cd43b884a1094e)) (q (w 0x20dc3dd8b17146e 0xc7c4898c5f1002 0x23a4585823310e2 0x19942cf89dc8467) (w 0x20544c98ab2863f 0x2e9c2bd86331002 0xefc4aa88e90466 0x3cc5be459f8d32)))) (q (q (q (w 0x236c5548853081a 0xf34334440d921e 0x185450643cd8d76 0x18ec31c881d056a) (w 0x138c2d481a7079a 0x15ec400840d09ca 0x18545bf440d921e 0x1aec3348a17074a)) (q (w 0x1fde15b857b051e 0x2074429c1a70b51 0x18e42e686150cba 0x1ecc27187f70c76) (w 0x7942bd88010fde 0x167c487840d10da 0x8ce4748b0b0466 0x23e43198aeb1549))) (q (q (w 0xc841ea440d91fa 0x2dfc55483a5109e 0x19a433385a30c2a 0x1f9c41187a9097a) (w 0x23f447c8633163e 0x167e47b857f0b02 0xc7a3fbc5f712c1 0x1fdc42783210cc6)) (q (w 0x6b42b783710b56 0x23f447c86330b3e 0x23dc46a840d0aee 0x219c4ba8aa4863f) (w 0x23e431988e9063e 0xc7e585823311fa 0x12f21e6c3cd0b51 0x16042bf893d1a6a))))))) (q (q (w 0x185433482b1079a 0xc7c27289f70c26 0x23e447b88fd0c66 0x8cc3d488230fce) (w 0x224a119c8e91616 0x6ac2d3431f8d1e 0x286418f41ab8ade 0x15ec4a38aa91096)) (w 0x232458588cd118e 0x18fc2331186 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1139541013624791229),(3,9445872513348911407301),(4,12396711969873451384904),(5,1062978720179380399),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,1121528812863496361),(14,79791760677940109869613080),(17,884741),(18,3209985700643312181268),(19,136355080093915),(20,30789882634260),(21,1153060607526346933),(22,106663500726279),(23,25692219556204164505796614),(25,8670956106328527184019),(26,843783),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,29017651107446572984696836),(33,9740241199025571037208),(34,12396644407632502292552),(35,13423018121),(37,11275534473),(38,13423149193),(39,131954281685163),(43,267424065841498089183514771460),(46,32644133314793692962357254),(48,15089778950057228369924),(49,7248076835),(50,959374485453471797),(51,50583239368729),(52,752701396206807393104721936416),(53,130304745865397),(54,139103993340097),(58,13691617436),(65,14942214005766452543494),(66,7859218298442515480729),(67,954862087989067925),(68,117111478493332),(69,106663500832914),(70,106664373272722),(71,113812473921682),(75,11695578040494670872580),(76,14295400556),(81,62129655521359),(82,1071986469458370723),(83,837768496938950713),(84,22971841309666318642970628),(87,382835107129638931),(88,1153060608734486715),(90,106663500800151),(94,139101174407337),(95,918833841128644764),(97,490939092386095124),(98,139100771754020),(101,10182836931263069331474),(102,11476992165),(106,62129655570479),(113,7121258459103539544200),(114,116558635663509),(115,954862087519248530),(117,696397),(118,62129655504975),(120,35737819324454),(126,10256632915856673923090),(127,10256777031044749778962),(135,544969643463712790),(136,5839118358),(137,963870386017198226),(138,1004420376862851223),(139,963870386419851410),(143,58337459986447837324140680),(144,269891784896059237484499959812),(158,968380583385440407),(163,71637525768281903221612716),(167,9335110950575706284185),(170,954852741670437013),(173,129758010237125),(177,8486367063999016386617),(180,5704810525),(198,8892389116999288537254),(212,210470662604424519479910858758),(213,436900846605934617),(216,10625612834976808796184),(217,10625756950164884652056),(218,954869236425367636),(226,864779649745649816),(227,1008894837821472917),(228,1008911880453079196),(229,129758144454851),(233,7121298999197035692195),(236,1076465876877099166),(237,17115270955029689704737737296297639940),(238,579413671530262612657850040474),(240,382841706212925469),(244,10773132750418941878306),(245,98530627521421809893826589),(249,94569275629730),(250,98967590576290),(251,98967590600869),(253,382838957366747161),(254,626468995172742827189925871797),(256,6912598057),(258,8301940156211544694937),(261,10846928735012546469922),(262,10847144907794660253730),(269,8191340774156578275486),(271,9445746397715199697053),(272,1035927981531660455),(273,1035927981531652258),(276,53332488675408),(277,76473302905768810835624082),(278,8892389117548641870029),(279,1139515171880214698),(281,41376886877677680612964098955031355445),(283,118761551306909),(284,139103925936309),(287,1139513522209980564),(288,9445602263834016809135),(296,1541591888941272553707278082113540),(298,14462607681895216250904),(301,1058459173606678686),(304,8080547696631610581147),(309,105565397893184),(323,77378779596215884910551200),(326,616563660879385009243066138677),(327,60478978531359),(330,9334926305739763105938),(332,574473698252265855907775398024),(335,544968543952085028),(343,35738289111057),(345,1080969476370210990),(348,11215908654132681343016),(349,11216124826914795126824),(353,139103993036956),(358,864788446912544936),(359,1080961229026328744),(360,594281343638898662748470952072),(363,391848905400557599),(371,64382716206256697879199880),(374,824258248618221716),(376,6936804533563641110676),(378,8486488679886291034311),(381,72846303896839356083912840),(383,7449796687),(385,126458200129553),(387,1085496717511090332),(391,9150395774467387613225),(399,41376886877677680612964098955032207413),(412,7121285486198660472982),(424,633900564306647844700418277528),(425,41210124826677110246065858751696650388),(427,614076294640320205283031974036),(428,8892389092256921264297),(432,9445854468161928601775),(442,810737553594581141),(444,1067459227311104173),(445,112163139592379),(452,112163139592373),(453,106115020071065),(460,76171108344352201986490524),(478,105565935583414),(479,8486488679886760657016),(486,4169459609949992255553),(492,1008919577906888800),(493,55617340003330373889319048),(502,140754468479163),(507,348489191426502555652509748026813879492744),(510,557140422709347577403647787169),(512,855787295844196525),(516,15905497161),(517,7084387493902797447190),(521,130305551278274),(522,4888637661641823158758130237096132),(525,11953868503918762827842),(530,112163609419970),(531,1116998272918945855),(532,116561924366530),(533,116561924391109),(535,3578961118364319547421),(536,1967604203123953614275295773327364),(537,58337681405931763935813792),(538,60480052387913),(543,12027664488512367419458),(544,12027736546106405347394),(551,1040449724778561682),(553,1004422027338637506),(554,1035945575462789314),(555,1035945575865442498),(558,1139541013624758459),(564,918840439003750548),(566,7969853728537095381128),(574,139104127639708),(575,47833118335001),(576,932357836096700611),(579,1008928926440472727),(583,932356736383549611),(589,1071985916615409820),(596,129207516225731),(606,18776927656597554358921924727409786884),(607,130305752391836),(610,959374476796428341),(619,846779546028302490),(621,53331616145440),(624,1058449279075852442),(625,508960090045980749),(627,9187383865151929393302),(628,12396716465226540220488),(637,584378731015118026148848926885),(638,594279229125663114352330514581),(639,1080987069898670284),(640,1080987069898670280),(641,2089320948200522271119745751318532),(647,132043682994921191422674445203847115751428),(654,1058450378587496602),(661,75264524673640661775818925),(664,8892389109850718036131),(671,463906499438485545),(673,3578961118364051087389),(685,16980517057),(686,139101912703165),(688,8707732500335073534116),(691,60480052191279),(696,463906499505610793),(728,117111478722713),(729,117111478845593),(732,616566985905053824539883282568),(744,76171182144862937220243660),(746,878300893853974677),(752,128657222541407),(753,14462679717496471388184),(755,103913848504373),(767,8191327264457073377426),(769,71637525768281353465749659),(786,139104396091548),(787,138554573168874),(788,1071985916682657962),(808,131957436268774),(809,112161730027669),(816,279808000149081972489715122208),(822,846777347407716521),(824,139104060276917),(825,76473450290566917829034137),(826,1139542660811825264),(827,132507057873052),(828,9445746397715736666313),(829,72846562295390820097409222),(834,1116998272918429749),(845,616558220159672806966648078482),(849,140754468872427),(873,8707921651519423094949),(874,761933),(877,8707921669113823994052),(878,1062978717293699247),(879,14499438098204019703812),(880,1541621601013594069809542570573828),(881,16712081594),(882,14794631044877875544068),(883,15089787958356128956422),(884,9335124487766491750581),(886,3252489),(887,959377234703319195),(888,14315015698961427202052),(889,14499483139698522718212),(890,14610163604140780027908),(891,14794640053176776130566),(892,14942204997467551956996),(893,3186967),(894,65289410679062857581273238),(895,1582216129875072045039775274549252),(896,14610172612439680614406),(897,3186983),(898,3219733),(899,237713202704200146963289735174),(901,3219749),(902,4169450602749328105513),(903,1085498367852232860),(905,3252503),(907,1058449279075868826),(910,292764765661798420),(912,3219805),(913,9150539925947602370620),(914,3285329),(916,3252519),(918,292766964819337252),(920,2498855),(922,3431477241615481241653),(926,193137991266166129909121024006),(927,106663500726277),(928,2679109),(929,116560313409685),(930,959372836052836505),(931,1053947878135767097),(932,3187015),(934,3252551),(936,106663500726289),(937,1139514067401949232),(939,16980082724),(941,1053965468308086817),(943,119859787874450),(944,139101174407321),(946,8634040080383372361783),(947,3187039),(948,106665111470226),(949,869297544769216676),(950,954876382378442836),(952,33853944681715448389173252),(954,873790697559441448),(956,27808430108406515471876102),(957,927837191354384408),(958,8707921669113421209787),(959,927851486079336520),(960,8265145765399547363474),(961,12080996517),(962,106663836426386),(963,1071985916682657955),(964,1139516821147672730),(965,8892402629444485013660),(966,8892393610151810646217),(967,140754468823233),(969,113261375971486),(971,831929559901820997195992203296),(973,1085497268340744399),(975,1153060608599883932),(977,113261375897751),(979,139101912670389),(981,1153060606049755323),(983,128655880896658),(984,436899746557730841),(986,51682885541955),(988,846777897162809417),(990,11216124833512066236456),(992,851279295821291666),(994,138551485546642),(995,113262516822174),(996,42540346742246319529917885509111324808),(997,873798394140835894),(998,927847088032825408),(999,927837192025522216),(1000,954869784503271508),(1002,963883581633183830),(1003,9335110969269954265275),(1005,9335110967619680190651),(1007,130857655943341),(1008,71032472549158379721228440),(1009,53332152868889),(1010,64080005230593712703373458),(1012,9298240007917838893258),(1013,6641512480203614920728),(1014,76171182144862936817508547),(1016,1071986469458288813),(1018,981884784526155799),(1020,65289853509026811628535944),(1021,8855365003568129228912),(1022,136904298897604),(1023,131957436235935),(1024,436900846606229533),(1026,1035941175671111782),(1028,138554572136551),(1030,1139543212647997621),(1032,869295345141883030),(1034,15033155601),(1036,1035932929870848162),(1038,569483248557709473859642834972),(1040,193137990638882247014594314246),(1042,2089281327771039405301756061679620),(1044,119860593279134),(1046,2089303612203088261587729672962052),(1048,131405465313438),(1050,72845197051658138817970329),(1052,70125113998057619821199513),(1054,70125667485961969869537416),(1056,4706088545755149233812123208401032),(1057,756688308402659385),(1059,819738703185780789),(1065,436900846270685215),(1071,819754099503210553),(1074,8707921669113622519971),(1077,8264961092520621432928),(1132,1135033564968698056),(1140,5050889511435263746699719110721620),(1162,1135039061855633511),(1174,70124486750212318741995656),(1175,864790092622274615),(1176,864791196093849657),(1177,7084396501100978446393),(1178,139104932995253),(1179,128657894588438),(1180,65288746528717261354745992),(1181,136904298676276),(1182,14462598659850004201478),(1183,138552290951326),(1184,2089303614319446455301613803405316),(1185,986402131136774339),(1186,869299194237984922),(1188,76473266012294409124085941),(1189,1351788),(1190,524942193886252037197503053960),(1191,8892344072204908503200),(1192,8892398125847206912187),(1193,9187564039927511056585),(1194,15033917536),(1195,828761848245092437),(1196,71637525696214962529476771),(1197,927841590474686518),(1198,9445818456959444754633),(1199,129758144315503),(1201,129758144454863),(1202,463904850238169129),(1203,6174711881),(1204,391847256200241177),(1205,869298094726176922),(1206,122060489056403),(1207,986391685037809818),(1208,2089303614319446410256819423412228),(1209,140754468577483),(1210,60480052191273),(1211,130306826412186),(1212,140754468823221),(1213,1058450378654703779),(1214,61026653888559),(1215,2865984717800814298031905286694189558677184665),(1216,103366240018453),(1217,1071985917487964323),(1218,5704851492),(1219,139104060186805),(1220,117269973957713831009583108),(1221,1121523865665151129),(1222,6912925775),(1223,3758530565),(1224,12080054277),(1225,5),(1226,140754468872379),(1227,696325),(1228,1121528813467713737),(1229,1139515171880214682),(1230,77380144655278989221634208),(1231,130299712094288),(1232,1004408282839171246),(1233,4169428067158132719663),(1234,118761551667401),(1235,5050916748534385542205343203401909),(1236,9298023808193998979221),(1237,131956429430987),(1238,7584145446),(1239,56630687899686),(1240,7584145478),(1241,62128917176382),(1242,9445854489604955381913),(1243,986392784549527699),(1244,139104060137653),(1245,1080987070771192017),(1246,77378373745328265700499616),(1247,508960090515644448),(1248,35893517129199707563795977033854673032),(1249,60480052453449),(1250,270246767524896803),(1251,70124486727690471777525896),(1252,1736709),(1253,100063678734341),(1254,76473450290568017609162921),(1255,1139516820946329748),(1256,8892344075503443386521),(1257,68010047216050380687458440),(1258,14228742341),(1259,7248453705),(1260,1008923976758902936),(1261,56631157776457),(1262,50583239565337),(1263,118211727753270),(1264,1080994218401947820),(1265,102265856106533),(1266,46734143561769),(1267,1941540),(1268,11208081511),(1269,77379554359467530467483801),(1270,140754468430005),(1271,46733808017433),(1272,3578961115065449054239),(1273,1080969476504428716),(1274,382836758209077268),(1275,508967238280945737),(1276,112162871140533),(1277,139104932995308),(1278,5704851476),(1279,7248453709),(1280,9999917124),(1281,9187564039927510933697),(1282,56631157596207),(1283,959370086870974617),(1284,77378373745326066475860128),(1285,1260139118661004635894923645913445309326950406),(1287,35738154893329),(1288,16980475965),(1289,727926879053376380853798895655),(1290,918837140670292132),(1291,508967238280683561),(1292,51682885427225),(1293,436900847075991577),(1294,30789882683412),(1295,279807697917631572432048816176),(1296,128654941421636),(1297,1004412131129745566),(1298,60480052191267),(1299,1139516820879220884),(1300,70126220762172394527023240),(1301,8670956115124821647541),(1302,9445854480807251943593),(1303,508960090515800137),(1304,9445746390017477181599),(1305,382836758209134617),(1306,1941572),(1307,7248191529),(1308,118761551200325),(1309,139104396075233),(1310,8302034751047589240992),(1311,7583735853),(1312,118781131178193871429566468),(1313,6715425557287482589209),(1314,8855500134100697309386),(1315,10134208599),(1316,130304745840788),(1317,72846340934452039373889689),(1318,1613932),(1319,62128715653167),(1320,1351748),(1321,1062978719642771663),(1322,56630687899670),(1323,77380440019383342457020585),(1324,120410080764051),(1325,842274297536159913),(1326,30790016966703),(1327,292768064398008357),(1328,58337681405927365620793497),(1329,14698406047),(1330,8670983144969795371167),(1331,508966136890007593),(1332,1062978718233223331),(1333,62129319895113),(1334,7583670308),(1335,1080994217730908366),(1336,534854781291855223646099546248),(1337,1582161660512826952449269436645382),(1338,35737886433325),(1339,139104932946113),(1340,77380144857966264442167465),(1341,128656686538949),(1342,14351918195407746891782),(1343,9445872513348911407290),(1344,7084401006900703273116),(1345,292768064398073901),(1346,633898146676441619514552549552),(1347,923343489412317364),(1348,51682885640271),(1349,53332153065504),(1350,4095641094161963614263),(1351,128657827389637),(1352,131957302050973),(1353,9445818464106941358256),(1354,1071986469458632909),(1355,32644391713339657538371590),(1356,557140121141952939102823506070),(1357,1121528811856863385),(1358,6510272534),(1359,72846562326919315621159088),(1360,123156108107928),(1361,76468727554722900054884408),(1363,8744810636617775857818),(1364,41377089716630508942843878945678762137),(1365,113262181335198),(1366,71032583243129772234465454),(1367,8670956115125022998715),(1368,16711688378),(1369,1260141845074203492642062701366892953809764356),(1370,4706088545755149215797724698706072),(1371,60755311598650549368701076),(1372,130299712094256),(1373,129207516225741),(1374,123160269340847),(1375,574473699433001613256558190728),(1376,1153058407294771353),(1377,8855513642150397731030),(1378,122608164495519),(1379,41377110003993686361746171522268536984),(1380,65289410679062857581273236),(1381,391847256133115929),(1382,9445854494552757969056),(1383,1062978720179642575),(1384,118761551470745),(1385,1153060609002922172),(1386,139104395731131),(1387,837769597524230247),(1388,7158206000343031234706),(1390,65289632134584929007206536),(1391,139104396091578),(1392,1121502422638174372),(1393,5050877129011264927631459854000264),(1394,122609439637699),(1395,7010587002960048496790),(1396,210470662862764518648861294598),(1397,60479448293431),(1398,131403384914083),(1399,1013427027838517396),(1400,959372835851509917),(1401,8670956115125022974135),(1402,76473229060259465408258235),(1403,8560293671679284551816),(1404,123159933796447),(1405,864790095776915513),(1406,6510256205),(1407,1541621599501957116888347532460036),(1408,14462751801482010001480),(1409,151099661696032836200064473421676856606726),(1410,986391685037899923),(1411,6510329873),(1412,463904850171043881),(1413,5050916747929701244447546739785908),(1414,1080992566851936337),(1415,508967236401635369),(1416,4464621008333893500969),(1417,153825908822534606035408044600449994637316),(1418,1139541563380416668),(1420,9187564034978299257016),(1421,118780540864369113610452996),(1422,59378191736873),(1423,62129789739085),(1425,9335115386547381665840),(1426,76468727554745440043253816),(1427,60480052404303),(1428,1071986469458256035),(1429,1080990367291924544),(1430,50583239565331),(1431,1081701851094536381957766235719026983231864836),(1432,30789077336081),(1433,982955523689030385706866073624),(1434,490928097672495149),(1435,1080969475899916351),(1436,1117005968963780728),(1439,292766964684890131),(1440,1080990366486618164),(1441,103915929772194),(1442,9335137999664885350570),(1443,1053959970750185527),(1444,713082782289593981481792012312),(1445,3758530605),(1446,51682885148691),(1447,1139540451855343636),(1448,981894676842471495),(1449,12876169661212082176004),(1450,927840490963058740),(1451,139104395993275),(1452,76473265913203121821540508),(1453,9482765964655509110838),(1454,98966449619093),(1456,53332622811168),(1457,1947304454500553425822304321011718),(1458,139101912670395),(1459,14698496159),(1460,986399381149384853),(1461,16979435581),(1462,508960090515644445),(1464,53332018634781),(1465,1053954476615459010),(1466,65893504672012992762839186),(1468,554662426678488026637833257096),(1469,16118796193488830916512264412522020870),(1471,2292152470062705267505270049783812),(1472,12281626641),(1474,118211795427476),(1475,10256777031044749778965),(1476,118211795820740),(1477,9298023808193998921884),(1478,436900845263757333),(1479,51682885574723),(1482,959374484850303128),(1484,13624737989),(1485,118761551651016),(1487,1116998264529788969),(1488,508953492304863273),(1491,712711),(1492,139100771754093),(1493,139104395993269),(1494,30789882683409),(1495,7584202769),(1496,14315105791298295660616),(1497,8744621485983115149468),(1498,139104395993276),(1500,13422329873),(1501,14497259628),(1503,846777897163497635),(1505,77379554463061318086918296),(1506,5839118409),(1507,1053947876122501177),(1508,864791194214801465),(1509,869297544567750809),(1510,1835104),(1511,8744675525879773077668),(1513,104466155413658),(1514,76169411041232688092774554),(1515,1067456478330593434),(1517,1035945575865442501),(1518,72846340934460285912662152),(1520,1139539911093215405),(1521,1058467972921122988),(1522,140754468577477),(1523,9335137971623916118169),(1524,75264524574546076341141640),(1525,138554371817629),(1526,959370087072440473),(1527,7248191533),(1528,123709488275604),(1529,8633923006041897058458),(1530,56826302738952798155849876),(1531,123709353566356),(1532,1724175665335251888982071854546948),(1533,14124447072712326717601454937149063172),(1534,436899746759057433),(1535,62129319632937),(1536,1139543212849717450),(1537,1080961229026295973),(1538,633898146676441610717519790248),(1539,131406606360739),(1541,3431477241615212781604),(1542,35737886449702),(1543,129207717552335),(1546,139103321989308),(1549,382841706615603229),(1550,5704917069),(1551,292768064398032925),(1552,62128246087742),(1553,544982288182976537),(1554,1157548814259364036),(1555,1139516821349032106),(1557,122060489056415),(1558,51682885427231),(1559,14647174204573161676866),(1560,139104932602043),(1561,1000289404063883448084546781216),(1562,8670956115124821655739),(1563,70125519893996081396629640),(1564,215506963595273),(1565,8560212598639050645640),(1566,8892402629445357707420),(1567,128657558904986),(1568,9445746394416463519904),(1569,117659959255191),(1570,864796144030769310),(1571,72846562340426815028764842),(1572,8892402629446632571036),(1573,71939757223191609037250731),(1574,986391134141128853),(1576,139104060276923),(1577,64080005230591513344573586),(1578,9335169525961855860923),(1579,986399931912011934),(1581,1135039062929227944),(1583,1080987070233444447),(1585,138553499238495),(1586,138550546071620),(1587,1121499673456353444),(1588,1121499673456353443),(1589,579423645315848384287607341116),(1590,64080005239605309669081234),(1591,128107333427397),(1592,128654135173157),(1594,544992183921860649),(1596,869298094457921700),(1600,72846562344933714600403120),(1602,129758144225455),(1603,72544367756496057944162506),(1604,74961665921339462379929781),(1606,860290344910356643),(1607,864791196093374516),(1609,846776247090618516),(1610,102266662354981),(1614,4169459609950059470896),(1616,594282554151345458040014332077),(1617,9297843608125891338293),(1618,1053968771676029128),(1620,999919526887252140),(1621,71939388288306286689861830),(1622,131957100691567),(1623,846777347407683748),(1625,968384984049549507),(1627,122608030015637),(1630,58639912743720936706351157),(1631,120410080755861),(1632,129758144315567),(1634,123159665131615),(1635,105565600006207),(1636,1135007171856810071),(1637,1013432526403125411),(1639,846777897163530409),(1640,58640023550306512717234322),(1643,544968543952085012),(1645,106663500767381),(1646,9335169525961855860940),(1647,594282554151345458039745708195),(1648,927846539149631651),(1649,118761551274137),(1650,120410080534679),(1651,105565599031351),(1652,123709353795737),(1653,123709756727498),(1654,75263454537274165730443410),(1655,113811936993429),(1656,986407079945781434),(1657,8855500134100697202890),(1658,1013430326239125663),(1659,1058450378587398298),(1660,1035933479626129471),(1662,977384485380456601),(1663,986391134409572499),(1665,8523323606392395554974),(1666,128655746842687),(1667,9298240003516906520670),(1668,139104060137645),(1670,986392784549527711),(1671,999919527021469868),(1674,810731503931039785),(1675,117111143178397),(1676,7822239241349198676025),(1677,7379517383580169338937),(1678,873798943896707223),(1679,8302021239698682855574),(1680,123709756268698),(1681,8855491120852114456684),(1682,117111143178387),(1683,968384434159239314),(1684,123709488275652),(1688,105563922063512),(1689,2398355983549021290525),(1693,15705235510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2176902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24f2206c1851539 0x10f4379840d0402 0x18545b8857b0a46 0x218c27186bb146e) (w 0x2334595857b063e 0x231c3ce87dd102e 0x2c2c11988c91186 0x15ec589420191d2)) (q (w 0x221443d888b1682 0x1e44443888110fe 0x2c2c100880b0fa6 0x8ce21d85d68403) (w 0xf5218fcc6315d5 0x98a206c39f0562 0x5445f9459f97a6 0x51a331c9f900ea))) (q (q (w 0x51e0f889b90c3e 0x7cc1418ca117c1 0x1a7c1744147828e 0xe0c4bc81470fa7) (w 0x1f762498a44828f 0x2d9c3fbcae50b31 0x1f7431784b50952 0x25dc31747dd8926)) (q (w 0x2b1424589f8909f 0x2f8c529859919e6 0x1f743e28159109e 0x215e34c83bf03e2) (w 0xa0c1408ca106c5 0xefc42b81f3019a 0x294c67948578d32 0x1f140ac884f0ad6)))) (q (q (q (w 0x27e41bf848b0fba 0x97453183c28fbb 0xd1c072836906ca 0x215c3ee82e905de) (w 0xefc100868f028e 0x328427d41478d32 0xda40a8847d19da 0x4c1c1822f18d2)) (q (w 0x1a3c62d44fb84be 0x8040a384fb03da 0x2f8a27dc699077e 0xdfc1c0849b1586) (w 0xdfe34c83bf18ce 0x88415282a70c51 0x13ec0ea837f0d1e 0xefc100814704be))) (q (q (w 0xa0458241478d32 0x15aa110c0cd03e6 0xb8c24580b7022a 0xf0a171c15913f2) (w 0x1c4515437f958a 0xc1e00883c3060e 0xc7e468831f114d 0x1a641df8b67060d)) (q (w 0xc1e2498201028e 0x13ee323825d188d 0x1a3c49a83070f89 0xefc100814709f6) (w 0x40405b43078d32 0x4544b647dd81a2 0x2f8a08ac159016e 0x1f7408a82e5158a))))) (q (q (q (q (w 0x122c3be411582b2 0x4546338a150c36 0xd141ac830719fe 0x8040a384fb0d1e) (w 0x296208ac699077e 0x25ba1acca150916 0x8843ee835905c6 0x454183815919fe)) (q (w 0x1a641df868f09f6 0x27e208ac201028e 0x3c0ab83690a62 0x97c27d8c470c8a) (w 0xefc1008147022a 0x1fdc3c041158d32 0x12d425781570ac6 0x7c43318bf31372))) (q (q (w 0x1a641df838318ce 0x1bc066869a828f 0x8865f9836900e6 0x244a171ccad0d75) (w 0x26e2183c90f10d6 0x54467681f30506 0xe0c08a81470442 0x51e34c83bf0402)) (q (w 0x2a9c13a87d30d55 0x51c0ac8b0517e6 0xefc1008383022a 0x15ec17141478d32) (w 0x4540a3892483e7 0x8bc1ce81f2828f 0x26e45488ced03a2 0x1a3c18381150026)))) (q (q (q (w 0x1a641df838318d2 0x45449281470402 0x24d408a8924828f 0x23ea0a3c201028e) (w 0x15a208ac147022a 0x2aa443a41478922 0x229c50c885b12ea 0x20244ed88e30d1e)) (q (w 0x45453b891f18c6 0x1a6461883be83e7 0x7ce0f98925022a 0x2362100ca1910b5) (w 0x156c6318cc91536 0x7ce0f9868f022a 0x4544808a7711f5 0x2c4354411583e6))) (q (q (w 0x88625a842a83e7 0xb42183c2850735 0x1a3408a43598772 0xe6e68282e2822b) (w 0x21ba1dfc30d05f1 0x32b4450891912ea 0x23041df887e8857 0x186e67382f88a63)) (q (w 0x11e423b84b109fd 0x238c20b8c648fa7 0xa7416647dd91e6 0x229a14ec6890cfe) (w 0x223c46888750a7e 0x135c1b4453f923e 0x92a3fbc15109af 0x219e1608857842a)))))) (q (q (q (q (q (w 0x1edc3f988330dfd 0x33d42aa81c48dff 0x12cc4b985c30b7a 0x1aa41f6838716ca) (w 0x2ab20e2c6bf0d5a 0x22a435c0910126 0x21ac0ab896d19ee 0x21b648a891e90d7)) (q (w 0x1f12438c1571a41 0xa0466f48938952 0x224c00789590dba 0x25b42b18c0f17c6) (w 0x4540e28c2b124a 0x70c2aa813e9127 0x1afc0f948d9869a 0x23a608a886d11c7))) (q (q (w 0x15dc474868f0735 0xd343e448939126 0x70c57147c98d9a 0xfb4436434d869a) (w 0x21b608a88930d9a 0x24ea143c2bd050d 0x1a64436828d851a 0x11fc3bd42bd822a)) (q (w 0x21b63e687d512b6 0x1592449cca90119 0x1a1a474c5c31a62 0x328c44748f78536) (w 0x244e453890f9202 0xd8a48ac8710229 0x13c44744935860e 0x26d4347891510da)))) (q (q (q (w 0x45415e86c90be6 0x91c0a88b8a922b 0xa8c418836b06c6 0x100249dc091012a) (w 0x10060a88075060e 0x24ec52b8a930aca 0x24924a3c2c10be6 0x2d5c4a349598c8e)) (q (w 0x1b242f989b5008e 0x251e15e8915022a 0x91c1418be30c59 0x7646228a571526) (w 0x11c3478b57128e 0x45436485f3136a 0xaf448a82c10122 0x7c44b68892928f))) (q (q (w 0xd14125824d041e 0x11c48a82c1128e 0xaf436485f3136a 0x9745f5420f822a) (w 0x2a4c2008bd506d6 0xb042f9893b14ae 0x224e14181f48803 0x10065ab86c90801)) (q (w 0x11c200839d1225 0x83c2c5858d127e 0x1b2434785f3136a 0x100615e811516ae) (w 0x92c2d682a70d0d 0xb0420083450d4a 0x83c2c5858d127e 0x1b242f989b5008e))))) (q (q (q (q (w 0x83e15e811516ae 0xa9e049886b0cb1 0xb34139827d06c5 0x1db44f28b5484e7) (w 0x24fa160c7cf0efe 0x19ea200c58b0b1a 0x443d745ad88aa 0x23a42aa85bc8cb3)) (q (w 0x2d5c10787dc8cf7 0x1a6a107c115057a 0x1b2433d469b8506 0x3c51587ae8cf7) (w 0x21c41e1800d0022 0x100433d84f709e2 0xaf4107868f16ae 0x5441834401822a))) (q (q (w 0x19dc0a8836a89ef 0x1db65f589348cf7 0x249412e867b0c11 0x33b233dc11516ae) (w 0xd8c0a88159019a 0x13ec49247af86ca 0xaf4107840116ae 0xfdc00d420f822a)) (q (w 0x11a1fbc6c90696 0x1b242f985b9136a 0x162c2c682c08803 0x13c44a8867e89f7) (w 0x16e627d886b0582 0x18b465484830b59 0x13c4343867f0592 0x16e40898a990582)))) (q (q (q (w 0x262c34784fb12da 0x4542008b570d92 0x8b61168aae8227 0x11540e0841500e9) (w 0x14ac0ad8ca90b86 0x2492164c4f10d92 0x2d5c1078113045a 0x2492089c2bd022a)) (q (w 0x13ec15382c10c8a 0x2d5c10781130802 0x19ec089c2bd022a 0x2d5c0898959057a) (w 0x170a089c2bd022a 0x13c42c5868707be 0x249432289510592 0xec420082c109f6))) (q (q (w 0x2d5c36481130766 0x44e10782bd022a 0x25141f981c301c9 0x17cc026422d86ee) (w 0xfda026c98b0f92 0x3941b480cd0be6 0x8b41d7804d008e 0x2b841bb834105d6)) (q (w 0xaf4364820f0226 0x45434c828d022a 0x44e2c6886a809b 0xe1c5b284f31785) (w 0x83e2a886bf0d5a 0x8b6007800d0cb1 0x7140f9858b0b1a 0x332c11141c58d7e))))))) (q (q (q (q (q (q (w 0x26d41a782d112fe 0x316c08a85f70092 0x1a3c0268115038a 0x4542c584a8838b) (w 0x33dc27b8a68854f 0x25b415387c512f6 0x44c49f858b0922 0x45402681c5041e)) (q (w 0x110c62b8caa854f 0xe8c48742bd89da 0xa9c49242c191a2 0x45402681c5041e) (w 0x7cc560842a838b 0x1a3c08a804d0d7e 0x2afc2dd8a70854f 0x17dc02489b5069e))) (q (q (w 0xa9c62d82c98aa2 0x254347804d022a 0x229a0e2c1c50122 0x83c34782a78582) (w 0x71608a804d038a 0xb22160c5771a0d 0xd3c23683c3012a 0xa9a164c5510092)) (q (w 0x1a3c0268115041e 0x2d941ae8976841f 0x14fc35f86ad0d52 0x714347820f0592) (w 0x2f8a0e2c04d022a 0x1afc51580730582 0x17dc2a883450d4a 0xd1435286bf124a)))) (q (q (q (w 0x1a3c08a85510bee 0x2f8a107c1c5009a 0x321465083c30b1a 0xb0643883c2854f) (w 0x183c0f8848b0c5d 0xa6c15282a1048a 0x249415382c10552 0xd1435286bf041e)) (q (w 0x1342a885f70d1e 0x316a107c1c5022a 0x83c0e287af0706 0xa84307420f8d1e) (w 0x122c67a81d90786 0x1bc019869a8583 0xa9c16089f90c5e 0x27b2019c11511c6))) (q (q (w 0x83c01989250d7e 0xce08a81c50d1e 0x8f443686470d0d 0x2b320e2c5f11582) (w 0x71409cc3510272 0x44c4cc858b157e 0x1b2434786a509f2 0x1342a880330be2)) (q (w 0x23dc1e141c5822a 0x26642c6820f83b2 0x1b2434784f9038a 0x45402680330be2) (w 0x1a24151876c838b 0x2b0411e886d0d0e 0x163455f81390be2 0x2d5c27c89990b16))))) (q (q (q (q (w 0x17c4364868f0d4a 0x45402685510066 0x63c2e24139838a 0x254a0e2c20f0b1a) (w 0x71409c89a70b16 0x1b242f884f90d1e 0x45402685510066 0x1b3433c8aae8067)) (q (w 0x45402680330aa2 0x236410089008273 0x26dc08b836b0e86 0x15dc2c5893f04ba) (w 0x1a3c45381130272 0x44e01981151862 0x15843e282bd127d 0x5443c1807503a6))) (q (q (w 0xdec2b2836302ae 0x189c328896d0cf2 0x1342a88c310226 0x4e601981150d9a) (w 0xdec14387f700e9 0x2ad20e2c4f30b6a 0x1b342a88a2d1316 0x171c17a83fc83a7)) (q (w 0x1a84120837b096e 0x24fc0e281d302b6 0x189c09c858b0b1a 0x15445168c310226) (w 0x45401986cd009a 0x162c27685bc8227 0xecc1d8893f0273 0xfb402685510226)))) (q (q (q (w 0x44e08a80330d9a 0x3340e180e506d1 0xd8460183f905d6 0x44c57083770682) (w 0x1b340268551145a 0x280a089c1150066 0x2a6c2f88ac70b16 0x45402680330226)) (q (w 0xce08a8699051a 0x17cc4da404d8d1a 0x315c2b141138d92 0x250a0e2c0950126) (w 0x1a2c0264201889a 0x8f61298368841f 0xa1e248864d1305 0xa3612b861d0c11))) (q (q (w 0x2262151c59f06d5 0xe8c45342a78a46 0x25cc52c42bd91a2 0xb26327860e8583) (w 0x1ab400387c10a35 0x1c28942f58056 0xd4611b81c8800f 0xd860068011006d)) (q (w 0x17a21a8c35114e1 0x1c3443743df842e 0x29821fbc91111ba 0x80400843fd836e) (w 0x10063d586ac8403 0x2eca20ac2db1111 0x270c46e44559522 0x7c4126446d91f6)))))) (q (q (q (q (q (w 0x11b448c42c7858e 0x13de5cc851a88db 0x342227dcb6d16f5 0x2e542b2452b8c42) (w 0x12bc37785688a7f 0x1ac445e45618846 0x16b622384048b3f 0x1276251849d0b49)) (q (w 0x1ab42b082850c55 0x2dfa2dac02b0d52 0x16cc29f41a5834a 0x16ce1a486fc8a7f) (w 0x16e64238a431089 0x18b634289311119 0x2afa122c3550489 0x2eb440343558092))) (q (q (w 0x12443346599016 0x17ac01346798676 0x1a1e02482468cf7 0xfc2173c04905cd) (w 0x1aa21fac3f5025e 0x237a22ac6ad08aa 0x17bc1ef468993ae 0x1a6e60e85a487bf)) (q (w 0x32c22087b50a19 0x24f438087050e9a 0x3ec50c8ba70a46 0x29ca350c52501f2) (w 0xadc00e40318062 0x1bbe4d58c36803b 0x1c2c0f446fd8ac6 0x15f62be8c2c83d3)))) (q (q (q (w 0x148a382ca5f0b99 0x3f4088470b8af2 0x1db65bf86688e1b 0x199c3328c1d0979) (w 0xbda3d7cbaf132e 0x1c2a1cfc209073e 0x9d4131470b887a 0x228c189888a8f83)) (q (w 0x226418988808f93 0x1fde0e782228fbb 0x168c33448479072 0x159e31b85668b47) (w 0x225a31bcae90a11 0xbc16d45318a62 0x7fc5b183d490cf 0x78402b41ff856e))) (q (q (w 0x218c197884a80af 0x21240fd887890d7 0x21b626c8a6683f7 0x1a023fdc0110ff5) (w 0x216230ec61d0fe2 0x1a141704317862e 0x79443147f19112 0x754109888907ee)) (q (w 0x8043c087f103ae 0xd7c5ae853b157a 0x25cc5b3856914b2 0x18441b68b650172) (w 0x315435685130a36 0x1b642da802b0802 0x19444543f7924a 0xc6401584010d5a))))) (q (q (q (q (w 0x249c49488cd1146 0x2a8a1fbc6d907ee 0x232c1d189230e8e 0x2bac46545b59142) (w 0x16d645085b50f03 0x1fc62bb8c25080e 0x2d942a4897316d1 0x100435685130a36)) (q (w 0xfdc49287f10056 0xa7a015c8b71242 0x22843a3888910ce 0x23b43f988331246) (w 0x1b64356836d0b6a 0x1b642bb86ad0706 0x261446e43f7916e 0x8341ef81cd0b6b))) (q (q (w 0x1c040ff872910de 0x148c07d842d05ee 0x18ec4b48c1b0a4a 0x23ec11686310c72) (w 0x232c3a38d050f02 0x23b43f988331142 0x16242ce85d30aee 0xac1fb858d0b16)) (q (w 0xae49089251246 0xac1cdc5770735 0x237458684fa8057 0x24443f981190a9a) (w 0x15f45dd8a4f168e 0x244447d86110146 0x22841e388b718aa 0x24842bb802b0d22)))) (q (q (q (w 0x28c5f786fe87bf 0x1bfc38d8b488147 0x2dc405186150de6 0x1a82051c4e30f6e) (w 0x143428584170ade 0x273c2cc80b90972 0x28c444833f158a 0x293c50c80fb168e)) (q (w 0x244445088fb126e 0x205445b837d11da 0x174c34883c70aee 0x28e01583df1242) (w 0xac36383ed116d 0x10ec28185d887bf 0x18aa1fbc5d7087a 0x184413c8d230ac2))) (q (q (w 0x22dc1d88c550556 0x2e22271c5d903f2 0x348c27dc5cb080e 0x138c1c686b10c22) (w 0x16542c9822d057e 0x25d443783f711f6 0x1edc41988a11232 0x138e65686510aee)) (q (w 0x28fc5b886e10ed9 0x4b45504503963e 0x266c1f7824b139e 0xafc2818889067a) (w 0x8b40fc839d0756 0x164c2b385d905c6 0xfdc43788fb0b2a 0x22dc48c837d12ea)))))))) (q (q (q (q (q (q (q (w 0x1fcc41989111142 0x15dc65688ed0f6e 0x24842718027078e 0x249401583df0146) (w 0x5fc0be82f88057 0x348c3488cac8147 0xfde361895c87bf 0x5bc5ae847d1291)) (q (w 0x10e429144e38a22 0x1cac36f80830af2 0x143221cc20d0e4e 0x1cc415c45038352) (w 0x7341458267041a 0x38414180748a23 0x83a2b0c2eb142a 0x1afc354457994fe))) (q (q (w 0xc9c05d82dc8ca3 0x1a861bb88bc8177 0x1b861a482eb139e 0x1cc60f682110491) (w 0x1d23b6c039022e 0x12c4178c38905e2 0x2b2423c8477037a 0xfba3c0c3490092)) (q (w 0x24415f824b0f8e 0xc0411147f1812a 0xc063f8824b07de 0x273a094c1290dc1) (w 0x13ac23a47f38692 0x92a433c44b10c7 0x1d246cc217057e 0x12c4219c3890866)))) (q (q (q (w 0x111c06d847908ee 0x6640db808b1592 0x12451481290202 0x45a471c5ef0692) (w 0x1e0406886930d22 0x236447187a30896 0x4a41a480490bde 0x1d416283008f03)) (q (w 0xc0666d841d0712 0x3c3b684491079 0x1db600b81ed138e 0x1e8c08b82bf10ad) (w 0xc0423b8443088a 0x36c092876d19b6 0xd2402480df01a2 0xc0637087810252))) (q (q (w 0x1d425983650b3d 0x66414c81f105ca 0x1240498abf0326 0x36c0848781020e) (w 0xd2418081b71592 0x5c420459f8252 0x4240db80850b3e 0x4a402483010126)) (q (w 0xe3462940858f02 0x1434479430183da 0x1db620383010b3f 0x11cc4d58ce51219) (w 0x17d41808a3d0eda 0x66e0cc84330336 0x12ac67289871219 0x336c20e84730966))))) (q (q (q (q (w 0x66421980b90336 0x266c23e88b68337 0x310c67284b7121a 0x24023b6c1990866) (w 0x100c3b648418a4e 0x66c231846508ae 0x4040db8ac901b6 0x4a41a480490126)) (q (w 0x1492080c0850f02 0x24320cdc90115f2 0x4045388125139e 0x9c09483490092) (w 0x16c43c080850bee 0x9c513890c8203 0x4043c080850bee 0x9c074819a88af))) (q (q (w 0x66e3c080850bee 0x31b411d830507dd 0x10b44204305871a 0x49418280e908e6) (w 0x40c2d8845701b6 0xd2409480850202 0xed421944638092 0xed627684f30f46)) (q (w 0x118c2cfc4070b3d 0x494182819b076a 0x16c422b80b901b6 0xd2408081070206) (w 0x9c4864101810a 0x2142fb87810207 0x12ac26384968337 0x2b22182cc6f080a)))) (q (q (q (w 0xd2406d83b5837a 0xe420e8adc88af 0xda412b825f00ea 0x1e8c1e2844906ee) (w 0x10742448cb288c7 0x38c0f680750072 0x118c15f82a50486 0x57408583490092)) (q (w 0x17dc013812908ae 0x4240828781010a 0xc14239410b8202 0x1d41f7841d0216) (w 0xba409281f10476 0xc0401c8445139e 0x41422b819b071a 0x17dc01381010b62))) (q (q (w 0x1240948781010a 0x29bc35840858692 0x11dc23985f509d6 0x1f9403a4101883a) (w 0xa541c689d30202 0x34406f84570602 0x1241a480850282 0xfd436086968203)) (q (w 0xafc2228447071a 0x6dc22180111022 0x37c22b8301052a 0x1241a4814101a2) (w 0x22da082c0850b66 0x4141f083b10f3e 0x6dc2218011071a 0x115c18082950b66)))))) (q (q (q (q (q (w 0xd240a080d101be 0x40608080850092 0x9c14c8c3b017d 0x2044348868d0b2e) (w 0x2fe2cc80170022 0x2140a080d10f89 0x41608080490692 0x42e0f6811f001d)) (q (w 0x274c22b80bf0209 0x2142d981b70216 0x42c69380490692 0x50406889d30b32) (w 0x16cc0db80490692 0x17dc08140bf810a 0x12405f8af70bde 0x40448640bf8202))) (q (q (w 0x7c41628838820b 0x11e42758075023f 0x115c02485ef0896 0x110c61d8074824b) (w 0x20e40e7803b03e2 0x9c06884570496 0xd240a080df022a 0x494042804913a6)) (q (w 0x13ac2cf847a8253 0x9c09482c500ea 0x115c4e98105022a 0x2140a080df0172) (w 0x49408080490692 0x14cc22285fe820b 0x100c2b1890c824b 0x4140858101007a)))) (q (q (q (w 0x34405f85b3036e 0x21402483490282 0x12c416380748253 0x66e55f84770fa6) (w 0x17bc46c80111079 0x1241a4814101be 0x41404285b3036e 0x9c0cd42998252)) (q (w 0x4a414c890d022a 0x2fc082810b024a 0x37c06881b70202 0x5044e984570b66) (w 0x2fe04283490092 0x20d423a841d0075 0xd2402482cb09ea 0x12401386fd0077))) (q (q (w 0x15042cc854d0aae 0x4c4178890d0aa6 0x1241a4810b017e 0xb1c01d80748203) (w 0x20e201dc3490092 0x4ec15f87f105ca 0x24fc04280490692 0x155c080890d004e)) (q (w 0x1bf44864101817e 0x1a0c25a8474820b 0x92c418810509ea 0xbc415f81030b32) (w 0x12408080d1001a 0x15342a985570692 0x92a080c0bf0a82 0x4161a48049108e))))) (q (q (q (q (w 0x24a426c88090cd1 0x247c286840708ea 0x40c15682cb11e6 0x4561db83fc8217) (w 0x42c41c810505ca 0x2fc2a685570206 0xd240db813b0122 0x2ada092c0850092)) (q (w 0x2141a480db037a 0xec3688a088253 0x41441c81cf05ca 0x124081810b0496) (w 0x15342a985570692 0x4a40928101012a 0x2fc370813101a2 0x8d408a82228203))) (q (q (w 0x240463185228207 0x15042a98101085a 0x110c4314101817e 0x1b82082c41d0022) (w 0x19ca080c1010172 0x42e1c683490596 0x4561c684b30d61 0x1e143f881030209)) (q (w 0xe3405f80d10262 0xd24024824b0202 0x20e40f8807503da 0x4041a489cf0252) (w 0x1a5c1db83088207 0xa540828cfd046a 0x1d43f980d10602 0x12408182c5057e)))) (q (q (q (w 0x15342ab80850692 0xe3409480bf0a82 0x120400841038202 0x31b411d83ef076e) (w 0xf140a78bf2820b 0x33f411d83ef071a 0x1cc1c6834902ba 0x49606883010262)) (q (w 0x22dc23e84890c0d 0x195c11d83ef0766 0x41409282e90126 0x4c4013838d0692) (w 0x4160688301052a 0xa841d88b15116d 0x41415f83ef0552 0x273c1c683490262))) (q (q (w 0x32bc40c41058692 0x7c407183010866 0xbc403a80d10262 0x40c2358467020a) (w 0x124080838d0216 0x2fc2a685570692 0x17bc08f40e38252 0x107423a410181c6)) (q (w 0x1fcc0688295088e 0x1242f78a29022a 0x40403a80e30692 0x1bbc2d641038252) (w 0x38c2f7854d0aa6 0x24fa05fc0bf0092 0x219c05f81058116 0x1242f78a2911b2))))))) (q (q (q (q (q (q (w 0x40403a80e30692 0x41205fc1030252 0x412085c41d011e 0x42c43380bf088e) (w 0x1242f78a2911b2 0x40403a80e30692 0x1b8205fc1030252 0x1a0a05fc0bf01a2)) (q (w 0x13d44338649096a 0xec22387848207 0x1e4c0db813b01a2 0xb2c17d88390206) (w 0x28a40808075017e 0x4a407185ef11b2 0xee1a48049010a 0x92c12482c503e9))) (q (q (w 0x1ac41c686d8810b 0x89c12840bf92f2 0x1734333806304ce 0x4061fd843e81c7) (w 0x1d2081c6131311 0x2d941b24105999e 0x5d40c581c88217 0x2f4c4d48364822b)) (q (w 0x226c1d188c4823f 0x4a63fa88f4824b 0xda41b1819503b1 0x216c3f188a68263) (w 0x66e107890c8317 0x145a0ecc75b1195 0x2bdc2de41f58a8e 0x13c1214223957e)))) (q (q (q (w 0x25c42ed404f8f06 0x62e0c58900846b 0x20d4133c7f70499 0x24c0488abf0cfa) (w 0x124560834f06a2 0x10b429942998a9e 0x1aec07485770bae 0x1aba150c3a305f2)) (q (w 0x2c8a152c37d07d6 0xab415287cd0746 0x7943ba82470492 0x344dc8b550626) (w 0xd8459c80110f26 0x24fc0eb895b001e 0x172c2e786110ed2 0x44007800d080e))) (q (q (w 0x144c3488027048f 0x9a45a942a58b32 0xf4c5b0816b0aea 0x1dec0d78a1b07aa) (w 0x15dc28282a50a76 0x16641d187510e7e 0x256c3e683190b3a 0x44007800d1672)) (q (w 0x18f44f8850e84d3 0x28dc10682bb005e 0x1cbc2e585cd00c6 0x1bc437987710e06) (w 0x18644dc8b551506 0x1d4439f802d0ff6 0x3c008800d0f8a 0xe8c35d897d1002))))) (q (q (q (q (w 0xc641168c0d15fa 0x1a44402402f8aee 0x1aec01782c78c66 0x2ce413487d11556) (w 0x1f344ad83a30aee 0x3c006859d0b32 0x16742cc868d0022 0x9a63628ad2805f)) (q (w 0x1664178cbe30ebd 0xbee0068011001e 0x1f4462a84090efd 0x91c152855b08ee) (w 0xd845f1852d005e 0x1f1434c83d9007a 0xbe0078011001a 0x91e03782571629))) (q (q (w 0xbec3488027005d 0x1f143b4875f048e 0x1a64008800f001a 0x1f6c3af402f85e6) (w 0x3c3b483c30f8a 0x1fe2152c011001a 0x17c45ee42fb89e6 0xc1602688288603)) (q (w 0x2f8a180c5510601 0x8b43b483518a56 0x3c00687c50ebe 0x1a342ce85990022) (w 0x1d7c17a87c486c3 0x3c0068011060a 0xdc347868b069a 0x1b34007800d0022)))) (q (q (q (w 0xc16346836107b2 0xe8c3468acb0fa9 0x24fa182c3050f9a 0x1dec2aa820f000e) (w 0x20a41b083d9060a 0xc1434787ca860b 0xc16007800d0022 0xf6418286bf127d)) (q (w 0x8ac328430586c2 0xc145aa87c5045a 0x34008836107b2 0x17b40c6422b801e) (w 0xb2c2fa8a9e831b 0x13e42fa8478860b 0xdf405886ae869b 0x1f1411687690d8e))) (q (q (w 0x2c6008800f001a 0xd8616282750485 0x8ac59c8631005d 0x195a017c0b1045a) (w 0x2f8c34882470ab6 0x1aec2bb857b0faa 0x2c41ec822d005e 0x3400780110ebe)) (q (w 0xbe17983c5073a 0x17bc0ad85010db5 0x1d423e8085004e 0xd94130836104c6) (w 0xbc4e6876906c6 0x2c411580370f26 0x1f143bd83490ebe 0xbe0078011001a)))))) (q (q (q (q (q (w 0x3c0068ad919a1 0xf9409d40858022 0xb6c0eb80b90486 0xbc1a4836d05b2) (w 0xdc3d187930ef6 0x256c006800f0022 0x62017cb55010a 0x1f543e2855b058e)) (q (w 0x44007800d12d2 0xde042895b0d6a 0x1f6c058c61f0d61 0x3c006839d0f8a) (w 0x15dc1a842618022 0x3413086bb0f8a 0xdc1168011001e 0x3c01787690ebe))) (q (q (w 0x24fa017c011001a 0x343b4802f06fa 0x1f2a017c011001e 0x2d540178313010a) (w 0x2ce4008800f001a 0xa5449f402f8456 0xbc0068011001e 0x1da43eb822c805f)) (q (w 0x1d7c34a83c30f8a 0x342bb857b0faa 0xb0a01bc011001e 0x1c430f848b0efa) (w 0xe743af822d0fb6 0x3c0068aab0d76 0xbc01b80858022 0x16645f14037927e)))) (q (q (q (w 0x1f2c130c695048e 0x2aac49f86310b3a 0x3c008875f006e 0x1662163c22d001a) (w 0x18a41528be31896 0xb1c17983c3048e 0x24fc555875f045a 0xbc008800f001a)) (q (w 0xde01b86310b3a 0xf43c9818d0459 0x6360078011001a 0x1da42bb8be105e1) (w 0x17a43188655010a 0x44006803d0f26 0xbcc1e185dd001e 0xa9430f8a94807b))) (q (q (w 0x3417982a58ebe 0xf41168011001e 0x1c1a01ec02f031a 0x176426085210412) (w 0x21417c81870bae 0x343a8802d0c66 0x2ce418c8011001e 0xb63e683a30456)) (q (w 0x3c0068b570ed1 0xb43fd818d8022 0xf64017803d100a 0x6341ec402d806e) (w 0x18845f14037806e 0x2142bb8af50d62 0xf0434988050c66 0x15dc3b4875f0fae))))) (q (q (q (q (w 0x1a4c4028633010a 0xb43e5802f045a 0x3400880370032 0x2bca016c93f001e) (w 0x1f143b4837d0162 0x3c008875f045a 0x1ad44b2402f801a 0xc94017895b12ea)) (q (w 0x343e2829516aa 0x8ac59c8011001e 0x15c2017c02d0f9e 0x1f3c01787cd0656) (w 0xde1158b39005a 0x18cc5888b6b142d 0x1f3c01787cd0032 0x1f141158b39005a))) (q (q (w 0x660078011001a 0x13e435783850539 0x8b400c86190d86 0x1da43e2802d005e) (w 0x3c008875f004e 0x662e9822b001a 0x15ec35d863104c1 0x1f2c3bf801907b2)) (q (w 0x1da43af87c5045a 0x3c008800d006e 0x276c35989c28033 0x1a543ea40198032) (w 0x3c01b87cb0032 0x1ad400cc011001a 0xbc042893e805f 0x1d7a00cc0190d6e)))) (q (q (q (w 0x2143b4857706a2 0x8b4008800f001a 0x18c434982a4805f 0x3c00883c7005e) (w 0x8b400c8805001a 0x59c13881208033 0xb642e685cf05ba 0xc943a8873f005f)) (q (w 0x1f3c0f2822b1672 0x1f3414a8b55005a 0x34008800f0032 0x2dd4117400d927e) (w 0x22c115400f8706 0xd9200cc08f011a 0xb60ae84d70786 0x181c31881250d75))) (q (q (w 0x244131847d0912 0x1a3c3468af9005a 0x9d403a86bf0d82 0x36c00781d10032) (w 0x3441748bed041e 0x1ab41c1834705d6 0x12d4329400f8706 0x144a00cc5130a2e)) (q (w 0x1a7c2b084b50d3a 0xb64f689b90706 0x11f401bc0e10a2d 0x21625a8512807b) (w 0x2c635d86331211 0x240c44d87e310a1 0x83c346812191ea 0x1afc007802d0d1e))))))))) (q (q (q (q (q (q (q (q (w 0x1a4c44d400f93da 0x63620f8512805b 0x2672115c65f07ad 0x1241a6422d8692) (w 0x2a1c21242618aa6 0x916343824484c7 0x148c07e807f0881 0x15741f942718a4a)) (q (w 0x192400642758d8e 0x99c12542958c96 0x17cc2a7868f008e 0x52e0a5856884cf) (w 0xa7623484b50a35 0x236047808d0019 0xcf457883890209 0x345b3890c811f))) (q (q (w 0x101402388d9089a 0xcf45f684af0b5a 0x232152c08f096a 0x177c152408b8116) (w 0x3640f6808b080a 0x12bc19e82eb05d2 0x2432046c08f096a 0x23c257829d197e)) (q (w 0xfca046c08d06ee 0x6ee36381bb1462 0x340dd868b1911 0x113422785df11b2) (w 0x22c2d68405008e 0xe341748bed03da 0x12bc2598d25011a 0x23619e808f096a)))) (q (q (q (w 0x1ae1c6833d00d5 0x3211dc23b07f1 0x193c006429d8766 0xb1e19e82ea854b) (w 0x22a178c3b306c5 0x10121a3c2e903da 0x7b4317808b095e 0x88419e82e90506)) (q (w 0x344046803b00d6 0x974100434d858e 0x183c4868b67197e 0x1ac11084030bca) (w 0xd34163808d0076 0xcf416380d1068e 0x96c32782aa80d7 0x87a046c00d043a))) (q (q (w 0x97c1b4421d8d9e 0x12a44b6808a843f 0x2d741bd83648443 0x96e28985170846) (w 0x1aaa06bc0d70115 0x6541e142ab9522 0xd920cac36906c6 0x3c48641dd83ba)) (q (w 0x28fc30a80e2858f 0x11f45cc8a4481c7 0xd361dc851c868f 0xd4636f840f0de5) (w 0xd8631a8b270cc9 0x2ec170816b17f1 0x31c19380290b92 0x2ee06386150a1a))))) (q (q (q (q (w 0x5ae37a8b3317f1 0x321e0ca6516cd 0xb3a1e2c6450c8e 0xb3e1f983f90536) (w 0xbaa1ecc4d50b31 0x22021f0c0db066a 0xe5415543e58af6 0xe3436386ae8557)) (q (w 0x169c0d285a4872b 0xe563128394834b 0x32f21f5c3af10c1 0x21bc23e897b0396) (w 0xdf43c4815102b2 0xfac434886110ea 0xfae42e8afb10be 0xfd640987d90105))) (q (q (w 0x22b201cc10d0071 0x2b7a086c89103f6 0x7ee4fd86bd132a 0x243205bc0b70115) (w 0xb0417a43fd83f6 0x1c356854f16ca 0x1a3c08b42c1841e 0x246453588dd09ce)) (q (w 0x1a34345892111f6 0x55c5ae81c91442 0x101c61f815102b2 0x83c0fd85130a2e) (w 0x30c400782c10d7e 0x3e4838925116e 0x2c34656857b0799 0x152c345892111f6)))) (q (q (q (w 0x2554465800f0a72 0x83c61882c10d7e 0x241c49288b703f6 0xa041728396801f) (w 0x1f8c457411782ee 0x22742bd8898841f 0x62e0c589168583 0x2a12172c54f15a1)) (q (w 0xb2c2a58267012a 0x17cc1a5801b0d96 0x145c06e82c285eb 0x1902204c54f001e) (w 0x19d203fc07d00fe 0x155c28984090846 0x10ce0268908881f 0x103e494868b081e))) (q (q (w 0x2e643f684130c0d 0x112e06f82ec8887 0x3a226c54f0a25 0x1134207868b068e) (w 0x24a42a7890919c6 0x300a1a3c68b0866 0x1d24220429b8536 0x1ed40d884bb0e32)) (q (w 0x148c28485a70b4a 0xea44be86ba8363 0x70c2a985be8753 0x33dc6038982881f) (w 0xfe414d83f28867 0x235c31989f68537 0xfce48489051206 0x572226c0491271)))))) (q (q (q (q (q (w 0x540ae40138026 0x5600a80e682bb 0x22a055c0ab0115 0x56404540b38166) (w 0x346068808a81cf 0x22a069c0d30115 0x54c04540cf819e 0x5360a6808a82a7)) (q (w 0x3a045c0d90115 0x2a6c14c40d994ee 0x38e02f80e282b3 0xd420ffc31503fd) (w 0xa662e685cb03be 0x5ac37d874904e1 0x173c30a81030822 0xc940f28a37130a))) (q (q (w 0x1b4454416b9742 0x282a18ac31904e3 0x22b45fc841901ea 0x297c20380631a2e) (w 0x17342e5861b181a 0x1ba4308847d02be 0x331c57586310c72 0x2eac03688b91152)) (q (w 0xbcc3cc88130fb2 0x22f445888b7062a 0x28dc10643519166 0xe8c6068b2500c6) (w 0x34cc14c444f8c66 0xfd459280f502fa 0x1f6422787270e56 0x18e41d187991026)))) (q (q (q (w 0x22e4527840b147e 0x22f445b831505e6 0xf1c1a888791166 0x22dc51d83a30d76) (w 0x33720bec8b3117a 0x37465f847d0916 0x1aa41f186d8862b 0x4ec51a83518d62)) (q (w 0x14940d0803f01d2 0x22bc2bd89bf08c2 0x101c455853b09ca 0xc5428d80890a2e) (w 0x22f445c88b70d32 0x325201fc59d1162 0x75c2118047049a 0x1b6416c855d07ce))) (q (q (w 0xd4443c80a706da 0x2fc35886a902b6 0x22dc34c8407146a 0xdcc24e80968113) (w 0xb6c36c81e7078e 0x17343568879014e 0x28d40af81771a2e 0x15dc66e861108fa)) (q (w 0x122c4d584e30aca 0x146c28980b9197e 0x1a642ce803f0112 0x22f43cc8813116e) (w 0x16bc356403f9162 0x146c289821b02ee 0x11f41e085cb080e 0x21e2044c6110c42))))) (q (q (q (q (w 0xb6c24580978ce2 0x2aea053c0b9197e 0x2fe57785170b5e 0x29c2458323012d) (w 0x1b445480bf197e 0x1ac41b686a90396 0x22f401f88b30112 0x218201fc8b71162)) (q (w 0x21240b588ab089a 0x1045a680c712ce 0x15c07486130186 0x5f445788910a4a) (w 0x15dc2db85890b5e 0x1e6440987d91162 0x22e40f08a3f0b3a 0x1b1c45483230d86))) (q (q (w 0x284431b4089917a 0x15c30980c30082 0x16743cc88130fb2 0x1b0c45c81e1147e) (w 0x21e436388a90646 0x22f432888bb0ce2 0x25e31982a080af 0x27d2053c0571159)) (q (w 0x2aec02b40bf8192 0x173430886af0112 0x142431b81a906da 0x204c3ec850b165a) (w 0x173a02bc8b7017e 0x15c02081e71816 0x204c2ce88b101d6 0x22645e80bf0f32)))) (q (q (q (w 0x19ac33387250011 0x15cc30a82b50ec6 0x11f40fe40098082 0x22a4458800902be) (w 0x16745d5806d1172 0x2645587991026 0x21e4044832304e1 0x2620384170012)) (q (w 0x173c2e5826f0081 0x204c2ce800902d2 0x15a004c6d50f32 0x260428540578646) (w 0x15c43c87a70b9a 0x184401f88ad0012 0x22a445886190c3e 0x22ec35f857880af))) (q (q (w 0x15e03688b100ae 0x2a1c05340898d52 0x13cc45540a785a6 0x14242038417096e) (w 0x19c424588ad0012 0xfc35880a710f2 0x194445d80890d86 0x22dc458805700da)) (q (w 0xb940264009917a 0x9340248b9880af 0x45c1cb815b04fa 0x144c28b8cf108fa) (w 0x338c1a7800f0812 0x15c55888bd0a9e 0x1344584057809a 0x1a3410788488113))))))) (q (q (q (q (q (q (w 0x22d44488ad700ae 0x22453f86bf1166 0x22c445a86330d1e 0x1a2c37188b9117a) (w 0x2262c0885280af 0x2fea053c691115d 0x30e2858509165a 0x56e0e186cf0459)) (q (w 0x22420b5c63d0869 0x21e402b88bb19ae 0xa6458e825482fb 0x6a602f84a7093e) (w 0x5720fec5ef004d 0x4a05ac0b50326 0x1462009c0b50326 0x164c00640b58846))) (q (q (w 0x8642f441938b2a 0x1644006420f8bda 0x132c2b1421b8b1e 0xcd45f6422d89a2) (w 0x176c14985d684ab 0x34468e814084e3 0x154c525847b07fe 0x9f6024873109f2)) (q (w 0xa6636485470d49 0xa8642880c711cd 0xa9215ac437117d 0x33dc3c3828702ae) (w 0xe3414d82e8850f 0xb960ab896e854b 0x15942b484cd0019 0x2da172c2e509ae)))) (q (q (q (w 0x1a34111431581a2 0x17c42a8804b0d16 0x3012111c4f90d92 0xd3e5ed809509a6) (w 0xd3c180813317ed 0x88c2a886a509f2 0x1b242f8868d0d16 0x14640998be8869f)) (q (w 0x1b2435284f9069e 0x4ce11185510be2 0x4ce09981fb0335 0xd8c1dd83b90019) (w 0x2cc301815c8337 0xda464687df0122 0x15c1b18131032a 0xa0c13c828505de))) (q (q (w 0x576313862f00de 0x195a003c0070099 0x66c098422395da 0x37423e8b588263) (w 0x1321a7c5170a26 0xb1c02b43518b62 0xa040bb8074858f 0x52c24980b68783)) (q (w 0x741b9414b82ee 0x1be437a87390dda 0x760f2832514da 0x106a1fac6d903e5) (w 0x158a1ffc4410e82 0x2aba204cb670b32 0xec4660840b8916 0x10d65b88bf88837))))) (q (q (q (q (w 0x1422220c15712d5 0x29fa21acb2d086a 0x544172444d83e6 0x115e4d28074889f) (w 0x1daa162c2c500e9 0x13844274463867a 0x9741d8836288cf 0x11ae1d98d0c88d3)) (q (w 0x200a240c7970b4d 0x27405c80df004a 0x101c20b881f0a36 0x26c050865908c2) (w 0x205a24bc31b044a 0x2741b6838d0456 0x184441f822b8d62 0x20dc5d7866b0cb2))) (q (q (w 0xc6c24b881b0bd6 0x1a4441d880f1046 0x27c050868b0d26 0x15741344497844a) (w 0x187414b84ab059a 0x182430386810cfe 0x203a166c6430c32 0xf541d1849f8d26)) (q (w 0x205c195809f013a 0x7ec41d82cd0d8a 0x8aa166c497044a 0x19ac5d786590c22) (w 0x20dc112809f0142 0xc6c24f422b859a 0x1a2c41d422b8456 0x2b3a115c22b059b)))) (q (q (q (w 0x55c100800d096a 0x9744bd8c3501ce 0x8ac41f420186c6 0xe3450788168457) (w 0x8ac37f449786da 0x15403c805100ee 0x2eba115c05300f6 0x7ec41b849f8c66)) (q (w 0x154115881d107e 0x1e4029807b00a2 0xe3463c44a780ee 0x2e409188028957) (w 0x27417482ef066a 0x80c4078b3103ae 0x207404f809b0462 0x1ec02880550456))) (q (q (w 0x125c03b807900a6 0x48e41f8bad1016 0xc6c101c695101d 0x8c6253883b0246) (w 0x8ac24bc49f1039 0x14c03d805100aa 0x26f2115c07700f2 0x20dc367881306ee)) (q (w 0xc94405830b0456 0x200c0e1831b101e 0x48c1958817065e 0x16a2091c4a71076) (w 0x48c415822b8af6 0x8c4411809d0142 0x11cc21685268247 0x3a468e84f3083a)))))) (q (q (q (q (q (w 0x124102814100ea 0x8160f881ed0aa6 0x206c118c4171771 0x814176432f903e) (w 0x201c34a8823065e 0x19c441f42058246 0x20dc279866b0c22 0x27c050827d08f6)) (q (w 0x48c40385530092 0x17bc24b883684fb 0x1434203827d0bea 0x1dc02a805100a6) (w 0x2e440f807b00f2 0x48c4038ce9040a 0x204a102cce9065e 0x48c403815b075e))) (q (q (w 0x8144058323102e 0x1a4c41742058616 0xbb65d7827d8c66 0x816102832f906e) (w 0xe3450481c10729 0x207a1cac6cf0596 0x83c18184171a52 0x2ee422f8407085a)) (q (w 0xc1440d809b0142 0x201c13e88370c62 0xe5441f409b8246 0x20da107c123100e) (w 0x205c04d820f0cd2 0x200c193832d1016 0x26e04f80a1040a 0x205c41f806d1065)))) (q (q (q (w 0x26e04d880f0632 0x206c3a28231103d 0x204c09188070076 0xfe41db81c6840b) (w 0x289c1c686c5139a 0xc74407883f0596 0xc2c04d82051006 0x2e020e3c123100e)) (q (w 0x203c102cb070af6 0x20ac0e3880b0626 0x1ac35841c78136 0x2ebc3198833105e) (w 0xc744058803071a 0x20fc176880f0626 0x48c40381c7106e 0x205c18c820280d7))) (q (q (w 0x8ac411406b80d6 0x20ac04e80a100d6 0x814415406b8136 0x71e13c80188137) (w 0x204c41f8b570135 0x1b1c1f6409b865e 0x203c1d18817107e 0x156c41f42038136)) (q (w 0x2843348205906e 0x20ac2d486b9013e 0x2841d188170406 0x27604d880f013a) (w 0xaba101c14d00e9 0x804413420f80d6 0x20dc24f882f1066 0xdf41b283ed0d8a))))) (q (q (q (q (w 0xabc40b4201907e 0x1ae04e806b0402 0x20d204ecbe3104d 0x15dc04e42018692) (w 0x87433b409d902a 0x2742c784f11902 0xb2c41983c5051a 0x1a4440e849f106e)) (q (w 0x1dc02a805100a6 0x48c403807b00f2 0x20ca028c20f102e 0x2843358611159e) (w 0x1a5c4138205013e 0x3404d869900a2 0x83c40b83b10766 0x146409806b073a))) (q (q (w 0x1aea029c2cb0401 0xdf41344055951a 0x1de02882cc80d7 0x1e6028868d1075) (w 0x20ec03b804d104d 0x15ec40a407780a2 0x3c22686bf1056 0x14441d882700ee)) (q (w 0x14641f80791046 0x1de3c188930c11 0x242a03cc2c1054d 0x29e203dc90903f6) (w 0x66c0ca409b8bea 0x1d204ec0910126 0x95c0a981490912 0xf94442409f84be)))) (q (q (q (w 0x5cc0e98bc28143 0x151c27c8acd0272 0x48e364804d03ea 0x1342a386bf000d) (w 0x126c12f8398800f 0xd434887ee809b 0x8fa01acba70fce 0x21d209cc22f019a)) (q (w 0x21ba0a9c03b071a 0x54c43a838b0586 0x253c15241538076 0x70c01d833f0d8e) (w 0xc6c1c688a682e7 0xb0c45041d382a6 0x80619f89cf01b6 0x54c18d81d3114e))) (q (q (w 0x74e1c6820082a7 0x229a0b9c55302e5 0x70c4a741d383a6 0xa5c1f742018aa6) (w 0x11a2102c3b106c6 0xac03688bd06ee 0x162c2c6800d0402 0x81445e402b8d32)) (q (w 0x154c51e83890403 0xe2460a833f0386 0x154c0e1802b147a 0xe2422088bc841f) (w 0x3427685be843b 0x28f41c48c15043a 0x70c0158553041e 0x241a015c173121a)))))))) (q (q (q (q (q (q (w 0xe344e780db0586 0x241a06dc33f121a 0xe2c161420f92f2 0x5840d8421d871a) (w 0x169c291857d03b6 0x21d448087c30f6a 0x2f34284850b18c6 0x6c61e38051006a)) (q (w 0x2a2c00681a10409 0x13a20edc4410972 0x1bc42d481e314da 0x76c53e88210eaa) (w 0x15b42b7857d0752 0x2f3445e8c6310ea 0xf1c0d88901132e 0x23cc01a805108b2))) (q (q (w 0xcfc08c87610d42 0xac0e981530076 0x902015c5b101b6 0xcfc45e815386ee) (w 0x64c3b086990da2 0x1d8445e41b18056 0x9c095847883a7 0x4ae2a086910a66)) (q (w 0x11240e981530019 0x1b440d889bb0256 0xac3b0833f0d32 0x9640734153836e) (w 0x341d884d706c6 0x6c61bb84450892 0x2fd4073812d1875 0x93c12e82590cc6)))) (q (q (q (w 0xcfc1d884d706c6 0x4aa0e9c3770076 0x74c0c9800d09de 0x19ec45e81b70362) (w 0x1d840a9802b0d32 0x64c68784708257 0xddc22082050362 0x1a6433d84f5117a)) (q (w 0x1cc0158541067e 0x34409e813e82a7 0x1b4435082ce83a7 0xec19f807302a6) (w 0xee09587610d32 0xac45e84410361 0x3427789ba82a7 0x64e22082050326))) (q (q (w 0x42608485950a65 0x10a423881931179 0x54c2d8833f002e 0x1d84095803b0712) (w 0x7120c9c02b0a82 0x80400641b18b26 0xcfc0c981d30362 0xec1c481530212)) (q (w 0xac2a087610256 0xec34880268077 0xee06d802b0d32 0x36e01d81731219) (w 0x49c23b89d519d5 0xe240a98d1f05d6 0x36c2c48027147a 0x70c2a085b10d32))))) (q (q (q (q (w 0xcfc015803b02e6 0x2432015c02b0d22 0x7ec0dc85c10b1a 0x166a01dc5550d92) (w 0x2a6c09940db89aa 0xec1e241098226 0x145c2a58b988077 0x152c13341278a36)) (q (w 0x6c1a582cb0c8e 0x14ac03a401b85ea 0x226c007848b0257 0x2912099c68f114e) (w 0x7ec345800f08fa 0x1a3c45381331136 0x54e1c3844e8267 0x1a3c45381331136))) (q (q (w 0x188400c413380ae 0x144c5cc8a450ad2 0x7ec007844d0d3a 0x5ce346868b0066) (w 0x144c2218b99190d 0x5cc346868b0066 0x17442488c868327 0x2abc1d883b3001a)) (q (w 0x2ca0d8c68d0d16 0x12d44c1851b1286 0x29142048ac309a2 0x1cc245856917c6) (w 0x1a3434580330362 0x216a0e2c8bd0363 0x64c2a781d38fc6 0x1a3448080330266)))) (q (q (q (w 0x24940b9868b122e 0x5dc093419382e6 0x31240a8856905ca 0x1a343458033051a) (w 0x3c0c98057024f 0x15c235831e83b7 0x5cc346868f0c0a 0x3c0ed83c50c62)) (q (w 0x76c32284090326 0x5ce3468193001e 0x64e463857b1185 0xd0458c80d90361) (w 0x1a3434580330a96 0x3640b9800f117a 0x3c00d81c48363 0x364345868d0066))) (q (q (w 0x247c58488748037 0x30d41ce8133111e 0x36400d805706f6 0x5cc2a589a50362) (w 0x3c346868b0066 0x55c531811e8037 0x7ec02b8127078a 0x152c28b801b001e)) (q (w 0x1a34345803302e6 0x15c0a9812a81b3 0x1a3c06c8c5b024f 0x5cc2a589a5001e) (w 0x366346868b0066 0x3642fb81590315 0x1a3c346803302e6 0x2b040e941538d16)))))) (q (q (q (q (w 0x54c48b86d71202 0x6c34681730266 0x2694007812701b2 0x1a2c01981730a96) (w 0xf4338401b8d1a 0x1a3c1a8818a807b 0x6c00789a5007a 0x1a2c01981730a96)) (q (w 0xf14387401b8d1a 0x1f845cc803716ce 0x2f6c2a3804b0602 0x1a2c01987fd181e) (w 0xec61e403d8d1a 0x1ff401e8ce30212 0x1a3434580330a8e 0x48c1a287e08077))) (q (q (w 0xec08985f30532 0x1a3434580330a8e 0xf0411180b28077 0x106c304848b023e) (w 0x72c5228c850dba 0x97401d81f5000e 0x303c0198871001a 0x1fa201ec68b0d1a)) (q (w 0x119c61a86030552 0xf425a8075050a 0x21c4006825d189a 0x1ff40fa800700ae) (w 0x1a2c3468c0f0066 0x57201ec01b0076 0xa1414182e90682 0x12e34784b500ea)))) (q (w 0x1d40f782231651 0x72c522808b0916 0x1c01e80370096 0xcc2a387fd03ea) (w 0xec345868d181e 0x3c00f0036 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1139541013624791229),(3,2040027),(4,1843386),(5,1062978720179380399),(6,13825851550),(7,2040042),(8,113262785314974),(9,119857237680279),(10,954870335467126933),(12,1067471873238204571),(14,164715442476816089934236411909166468300804),(17,884741),(18,3209985700643312181268),(19,136355080093915),(20,30789882634260),(21,7416460412427028340857),(22,15503933494),(23,2361435472153429540868),(24,193134968324319696343904960528),(26,7),(27,118761551470749),(28,873798943896756375),(31,131955691044985),(32,29017651107446572984696836),(33,9740241199025571037208),(34,12396644407632502292552),(35,13423018121),(38,76171108344352201986302108),(39,594269254085536595229594140808),(40,17),(41,8892235973167320187033),(42,3800452656585964453943),(43,2039994),(46,32644133314793692962357254),(48,15089778950057228369924),(49,7248076835),(50,959374485453471797),(51,50583239368729),(52,752701396206807393104721936416),(53,1139543212648046779),(54,139103993340097),(58,13691617436),(59,1071985916011389090),(60,1008923976489549878),(61,139102851629168),(63,1648379043718676511),(65,14942214005766452543494),(66,130306625151181),(67,954862087989067925),(68,53331683188767),(69,959373385405841557),(70,71032915225967506482290846),(71,959378883769442473),(75,65289926868105057645559863),(76,14295400556),(77,77380144857966262361792681),(78,864794495098896543),(79,8670884048183659585691),(80,1008923976355536948),(81,30790016835615),(82,1071986469458370723),(83,15503671382),(84,22971841309666318642970628),(85,13020446739),(87,382835107129638931),(88,1080983764249329726),(90,972894631259349140),(91,873787398487720084),(93,20106865618431104442132124938300080132),(94,139101174407337),(95,46733002711069),(97,227806658857729830340989599748),(98,139100771754020),(101,10182836931263069331474),(102,11476992165),(103,873787398689071253),(104,873797844385079445),(105,959373384130699413),(106,62129655570479),(107,959373384130732181),(109,1076482921119531166),(113,34156212890492915874398212),(114,116558635663509),(115,986394983572717723),(117,696397),(118,62129655504975),(120,35737819324454),(126,10256632915856673923090),(127,10256777031044749778962),(128,12027664488512367419461),(129,14315182367881767813124),(130,7527118359970660556956),(133,1139522868662984858),(134,7822257256851179765820),(135,544969643463712790),(136,5839118358),(138,1008911882332151963),(139,864795044787560597),(143,76169411041232688092758165),(144,1008926177661206680),(146,119859653820479),(148,981902378725998615),(149,1139539912032739484),(152,8818471514322138259626),(153,2039862),(156,9334908288042718789780),(158,968380583385440407),(163,129207314800794),(165,581898014126351560573459841174),(166,873801142919995547),(167,9335110950575706284185),(170,954852741670437013),(173,8892344059559786389657),(177,8486367063999016386617),(180,5704810525),(181,6912860233),(190,837769598329126932),(198,118761551634627),(201,1008923977160843328),(202,7084396503850965909674),(205,927844889882189994),(210,18777313066954025293598654321611816964),(212,126597835794832815154867041431360632832004),(213,436900846605934617),(217,10625756950164884652056),(218,954869236425367636),(221,76472860062313302581510303),(227,1067471873238196379),(228,1008911880453079196),(229,129758144454851),(236,1053965470993154081),(238,70729097265501268687995034),(240,382841706212925469),(244,14499375053308271304738),(245,98530627521421809893826589),(249,140754468823227),(251,98967590600869),(253,16980582641),(254,1117020815391006889),(255,10322925855597931044168452111229647224799234228230),(257,7527145383217088184475),(261,10846928735012546469922),(262,10847144907794660253730),(263,140754468683957),(269,123710025162926),(270,1139539911294492825),(271,1058449279075770522),(272,1058467972921122978),(273,8855513642149189288099),(276,53332488675408),(278,14698537159),(279,1139515171880214698),(281,60480052453443),(282,2089303614319594033757801093922820),(283,118761551306909),(284,139103925936309),(285,633895727164397243246023319712),(286,846779545894019226),(287,1139513522209980564),(290,41210773886070370195046334872392351908),(291,1139541563380555949),(296,1541591888941272553707278082113540),(298,959370087005331609),(301,534854479687639174585452495000),(304,8892344063958369771673),(305,60453559871700393809887412),(308,1139543212648046780),(309,105565397893184),(312,6912786479),(313,7084405511049885106344),(314,76472860044298904206246048),(323,8671010166566687301795),(327,60478978531359),(330,132507192058014),(333,633897842784581568847011946656),(334,927847638929727662),(335,544968543952085028),(336,981901277200293909),(337,8633932013241286017178),(341,9445872508402115453085),(345,1080969476370210990),(346,7379562377242963664960),(348,11215908654132681343016),(349,11216124826914795126824),(350,138551351492671),(352,1008923976489754678),(353,139103993036956),(354,918840438735315100),(355,16711893173),(356,1058472919582498986),(360,594281343638898662748470952072),(363,391848905400557599),(369,1080992568865177662),(370,120409141239962),(371,64382716246792943017574548),(376,869298094726267039),(381,68010047306142167665787016),(383,7449796687),(387,9298226471827102138524),(391,9150395774467387613225),(394,7158151941202637955222),(395,9150269673678358126647),(412,7121285486198660472982),(419,136905305038960),(422,1058448729051619482),(423,76473229033234569377570969),(425,41210124826677110246065858751696650388),(426,4706088545755149215797724698714265),(427,614076294640320205283031974036),(428,39881545868002231568036238190529790088),(432,62129655570511),(442,810737553594581141),(444,1067459227311104173),(447,67404698853530776429314222),(461,8855491124152193515702),(463,463906499505610799),(468,51680805052463),(474,534850852614991881575043637396),(478,105565935583414),(479,292768064330965014),(480,112162870960277),(482,132507192090782),(486,4169459609949992255553),(492,1076483471210889374),(493,55617340003330373889319048),(495,8855491120853121826924),(496,846777347407585433),(498,963869282814124084),(501,810740300024061992),(502,140754468479163),(505,8855473106454813671532),(506,76473708756678973456908475),(507,9335137992517187444937),(510,16712081626),(511,252565158334463871949644275778),(512,140754468511931),(517,8670956114575267184827),(518,4169256925424154697760),(519,8302034746649274228889),(521,130305551278274),(522,1053941272878186516),(530,112163609419970),(531,1116998272918945855),(533,1080992568865898664),(535,3578961118364319547421),(536,1967604203123953614275295773327364),(537,8670974128423617978522),(538,1967621538213069760953224364343300),(540,1137470049139714648391864940006532841111339012),(543,12027664488512367419458),(549,959367338091905177),(551,120409141239965),(553,1004422027338637506),(554,77380587588830130530107572),(555,972894630990676124),(558,1139541013624758459),(561,869297544567791780),(566,1053968771004825710),(574,139104127639708),(575,47833118335001),(576,101553901355201108105560096),(579,1008928926440472727),(583,932356736383549611),(589,1071985916615409820),(590,53332622811205),(596,129207516225731),(597,1139516820879220900),(606,18776927656597554358921924727409786884),(607,130305752391836),(610,959374476796428341),(619,103366643802266),(621,53331616145440),(635,117111613096084),(637,118211795820652),(638,594279229125663114352330514581),(639,1080987069898670284),(640,1080987069898670280),(641,210465826310809713809813536774),(647,132043682994921191422674445203847115751428),(648,3763424048353619796005),(664,64080152809053744592830486),(671,8191340774156913901748),(673,3578961118364051087389),(685,16980517057),(686,139101912703165),(688,71636714043979869497786549),(691,62129319632943),(702,53332152868895),(721,4169459609950059102241),(726,1040442578087477443),(729,65289410719595254227607702),(730,128656282918948),(732,819754098429468729),(746,878300893853974677),(752,128657222541407),(753,14462679717496471388184),(755,103913848504373),(769,71637525768281353465749659),(786,139104396091548),(788,1071985916682657962),(790,1116998272919437369),(795,227806659116038301014147858438),(809,112161730027669),(816,279808000149081972489715122208),(822,846777347407716521),(824,139104060276917),(825,76473450290566917829034137),(827,132507057873052),(828,72846340826355751168843929),(834,1116998272918429749),(836,1080973869248774229),(845,436900847076155469),(849,140754468872427),(873,8707921651519423094949),(874,761933),(882,14794631044877875544068),(883,15089787958356128956422),(888,14315015698961427202052),(889,14499483139698522718212),(890,14610163604140780027908),(891,14794640053176776130566),(892,14942204997467551956996),(893,3186967),(895,70725038481830168810995740),(896,14610172612439680614406),(897,3186983),(898,486424498045124653),(899,237713202704200146963289735174),(901,56631359103055),(902,84023554552499612493742098),(905,3252503),(907,1058449279075868826),(910,292764765661798420),(912,3219805),(913,9150539925947602370620),(916,3252519),(918,292766964819337252),(922,3431477241615481241653),(926,193137991266166129909121024006),(929,116560313409685),(930,959372836052836505),(931,1053947878135767097),(932,3187015),(934,3252551),(937,1139514067401949232),(939,16980082724),(946,8634040080383372361783),(947,3187039),(949,869297544769216676),(952,33853944681715448389173252),(956,27808430108406515471876102),(963,1071985916682657955),(964,1139516821147672730),(965,8892402629444485013660),(966,8892393610151810646217),(967,140754468823233),(969,113261375971486),(973,1085497268340744399),(979,139101912670389),(981,1153060606049755323),(983,2292184664665414968970542619787270),(984,436899746557730841),(988,846777897162809417),(990,11216124833512066236456),(992,1053937981793280162),(995,113262516822174),(996,8855256909476933795897),(1001,594281344819634416248291901576),(1006,7896026217644036898873),(1009,53332152868889),(1013,6641512480203614920728),(1023,131957436235935),(1024,436900846606229533),(1030,1139543212647997621),(1036,1035932929870848162),(1040,193137990638882247014594314246),(1042,2089281327771039405301756061679620),(1044,119860593279134),(1046,2089303612203088261587729672962052),(1048,131405465313438),(1054,70125667485961969869537416),(1057,756688308402659385),(1071,819754099503210553),(1074,8707921669113622519971),(1077,7084306412612870471737),(1078,941314451775692841),(1097,130304208838818),(1174,70124486750212318741995656),(1175,864790092622274615),(1177,7084396501100978446393),(1179,128657894588438),(1182,14462598659850004201478),(1184,2089303614319446455301613803405316),(1189,1351788),(1190,524942193886252037197503053960),(1194,15033917536),(1195,828761848245092437),(1199,129758144315503),(1201,129758144454863),(1202,463904850238169129),(1203,6174711881),(1204,391847256200241177),(1208,2089303614319446410256819423412228),(1209,140754468577483),(1210,60480052191273),(1212,140754468823221),(1213,1058450378654703779),(1214,61026653888559),(1217,1071985917487964323),(1218,5704851492),(1222,6912925775),(1223,3758530565),(1224,12080054277),(1225,5),(1227,696325),(1229,1139515171880214682),(1231,130299712094288),(1232,1004408282839171246),(1233,4169428067158132719663),(1234,118761551667401),(1237,131956429430987),(1238,7584145446),(1239,56630687899686),(1240,7584145478),(1241,62128917176382),(1244,139104060137653),(1247,508960090515644448),(1248,35893517129199707563795977033854673032),(1249,60480052453449),(1250,270246767524896803),(1252,1736709),(1253,100063678734341),(1254,76473450290568017609162921),(1255,1139516820946329748),(1256,8892344075503443386521),(1257,68010047216050380687458440),(1258,14228742341),(1259,7248453705),(1260,1008923976758902936),(1261,56631157776457),(1262,50583239565337),(1263,118211727753270),(1264,1080994218401947820),(1265,102265856106533),(1267,1941540),(1268,11208081511),(1269,77379554359467530467483801),(1271,46733808017433),(1273,1080969476504428716),(1276,112162871140533),(1278,5704851476),(1279,7248453709),(1280,9999917124),(1282,56631157596207),(1283,959370086870974617),(1285,1260139118661004635894923645913445309326950406),(1288,16980475965),(1289,727926879053376380853798895655),(1292,51682885427225),(1294,30789882683412),(1295,279807697917631572432048816176),(1297,1004412131129745566),(1298,60480052191267),(1300,70126220762172394527023240),(1303,508960090515800137),(1305,382836758209134617),(1307,7248191529),(1308,118761551200325),(1309,139104396075233),(1310,8302034751047589240992),(1311,7583735853),(1312,118781131178193871429566468),(1315,10134208599),(1316,130304745840788),(1317,72846340934452039373889689),(1318,1613932),(1319,62128715653167),(1320,1351748),(1322,56630687899670),(1325,842274297536159913),(1326,30790016966703),(1327,292768064398008357),(1331,508966136890007593),(1332,1062978718233223331),(1333,62129319895113),(1336,534854781291855223646099546248),(1338,35737886433325),(1339,139104932946113),(1341,128656686538949),(1342,14351918195407746891782),(1344,7084401006900703273116),(1345,292768064398073901),(1348,51682885640271),(1349,53332153065504),(1351,128657827389637),(1352,131957302050973),(1355,32644391713339657538371590),(1358,6510272534),(1360,123156108107928),(1363,8744810636617775857818),(1369,1260141845074203492642062701366892953809764356),(1371,60755311598650549368701076),(1372,130299712094256),(1374,123160269340847),(1375,574473699433001613256558190728),(1376,1153058407294771353),(1378,122608164495519),(1380,65289410679062857581273236),(1381,391847256133115929),(1386,139104395731131),(1394,122609439637699),(1395,7010587002960048496790),(1397,60479448293431),(1398,131403384914083),(1399,1013427027838517396),(1400,959372835851509917),(1403,8560293671679284551816),(1404,123159933796447),(1405,864790095776915513),(1406,6510256205),(1407,1541621599501957116888347532460036),(1408,14462751801482010001480),(1409,151099661696032836200064473421676856606726),(1414,1080992566851936337),(1415,508967236401635369),(1416,4464621008333893500969),(1418,1139541563380416668),(1421,118780540864369113610452996),(1423,62129789739085),(1429,1080990367291924544),(1430,50583239565331),(1431,1081701851094536381957766235719026983231864836),(1434,490928097672495149),(1435,1080969475899916351),(1439,292766964684890131),(1440,1080990366486618164),(1441,103915929772194),(1442,9335137999664885350570),(1443,1053959970750185527),(1445,3758530605),(1446,51682885148691),(1447,1139540451855343636),(1448,981894676842471495),(1450,927840490963058740),(1451,139104395993275),(1452,76473265913203121821540508),(1453,9482765964655509110838),(1454,98966449619093),(1456,53332622811168),(1458,139101912670395),(1459,14698496159),(1464,53332018634781),(1465,1053954476615459010),(1468,554662426678488026637833257096),(1471,2292152470062705267505270049783812),(1474,118211795427476),(1475,10256777031044749778965),(1476,118211795820740),(1478,436900845263757333),(1479,51682885574723),(1482,959374484850303128),(1484,13624737989),(1485,118761551651016),(1487,1116998264529788969),(1492,139100771754093),(1493,139104395993269),(1496,14315105791298295660616),(1498,139104395993276),(1503,846777897163497635),(1505,77379554463061318086918296),(1506,5839118409),(1507,1053947876122501177),(1508,864791194214801465),(1509,869297544567750809),(1510,1835104),(1511,8744675525879773077668),(1513,104466155413658),(1515,1067456478330593434),(1520,1139539911093215405),(1522,140754468577477),(1523,9335137971623916118169),(1526,959370087072440473),(1527,7248191533),(1528,123709488275604),(1531,123709353566356),(1534,436899746759057433),(1535,62129319632937),(1536,1139543212849717450),(1539,131406606360739),(1542,35737886449702),(1549,382841706615603229),(1550,5704917069),(1551,292768064398032925),(1552,62128246087742),(1553,544982288182976537),(1554,1157548814259364036),(1555,1139516821349032106),(1558,51682885427231),(1559,14647174204573161676866),(1560,139104932602043),(1561,1000289404063883448084546781216),(1564,215506963595273),(1568,9445746394416463519904),(1569,117659959255191),(1576,139104060276923),(1578,9335169525961855860923),(1583,1080987070233444447),(1589,579423645315848384287607341116),(1592,128654135173157),(1594,544992183921860649),(1602,129758144225455),(1604,74961665921339462379929781),(1606,860290344910356643),(1607,864791196093374516),(1609,846776247090618516),(1610,102266662354981),(1614,4169459609950059470896),(1618,1053968771676029128),(1622,131957100691567),(1623,846777347407683748),(1627,122608030015637),(1634,123159665131615),(1635,105565600006207),(1648,927846539149631651),(1649,118761551274137),(1652,123709353795737),(1655,113811936993429),(1657,8855500134100697202890),(1659,1058450378587398298),(1660,1035933479626129471),(1665,8523323606392395554974),(1666,128655746842687),(1674,810731503931039785),(1676,7822239241349198676025),(1677,7379517383580169338937),(1678,873798943896707223),(1688,105563922063512),(1693,15705235510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2176902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209200dc05112e1 0x144378403380a2 0xf602886f28077 0x182025c0510de9) (w 0x14437c406180a2 0x36602886e48167 0x20e01a80510105 0x42601a80510ded)) (q (w 0x44e01a80510dcd 0x48e028803514f9 0x49e01a80510e01 0x54e01a80511279) (w 0x56601a80511605 0x20820aec03516fd 0xd42874173806a 0x144597418b80a2))) (q (q (w 0x14458d41b1806a 0x74e028882c838b 0x76e02880350ef1 0x282a054c0510151) (w 0x1c1a0f1c051006a 0x10c20fac051006a 0xd402e420180a2 0x144020405d80a2)) (q (w 0xd402884bc8083 0x8ae0288940840b 0x8c601a80511565 0x2902120c0510ee1) (w 0x144018424f80a2 0x96601a87ae8063 0x99e02880350c6d 0x7fe028803503fd)))) (q (q (q (w 0x140a128c05104a1 0x10e213ec051006a 0x8d2142c03500a2 0x144017423580a2) (w 0x69601a81a4805f 0xa3601a8051152d 0x2ea081c0510205 0x38a05dc03500a2)) (q (w 0x14439e40e380a2 0xd40614297806a 0x1440d440c380a2 0x14400e41a9806a) (w 0xa660288afe803b 0xd601a80510869 0xff2028c0071219 0x2d442eb42a5800e))) (q (q (w 0xd1c48288f50c66 0xabe091803a854f 0x1a3434582a5054d 0x1a2c48242a5800e) (w 0x1c47a42a7800e 0xb1c44142cd8d1a 0x4cc1d18acb000e 0xb34462800710a2)) (q (w 0x83a152c2a5000e 0xb1e00380510d7e 0x2b04166cacb10a1 0xb1c4418bff10d2) (w 0x49402886bf00f6 0x1a34347869911ea 0xa9c15280070266 0x144036800e80f7))))) (q (q (q (q (w 0x2bac462400f80f6 0x2be40998c310c66 0x1a343458905001e 0x7ec00389091162) (w 0x1e003800f921a 0x217c439830f1149 0x1ee073856880a3 0x122c67b814b00e9)) (q (w 0x2d9c0ab836517a6 0x222418988a08267 0x108c5c4414b9246 0xa9606e817883f7) (w 0x1e32153c1231761 0x338c23e42c78c46 0xbb60458516859f 0x82a17ac19d1445))) (q (q (w 0x2412180c1270e52 0x18e40a943038d22 0xc3e34a889a860b 0x50a18dc33b1591) (w 0x2bdc24385990322 0x92413d824a8323 0xc761a483b484f7 0xc7218fc3251439)) (q (w 0x1a540be431d81ba 0x145c62a836d0172 0xb3c0368a770d62 0x61414b417d8a76) (w 0xf8c49642978522 0x22ea192c38f07ce 0xcbe53b855b007e 0xfca1a0c44f0585)))) (q (q (q (w 0xd0453b8c550c22 0x156c036832f06fa 0x23c1ee8138865f 0x11f430f8af101c2) (w 0x29dc2ad8c550f1e 0xc64451408f80da 0x5c40094139919a 0x114030875c8027)) (q (w 0x321a0cc1f00c3 0x175420943458922 0x4fe0d0813e868f 0x50a00ac0150279) (w 0xbe209ec1b9020e 0xd1430540ad815a 0x6e659a87048287 0xf4a1a2c03d0bc5))) (q (q (w 0x21aa051c3a10146 0x35c03a434b9086 0x35e28985170846 0x18243ff84cf1061) (w 0x14fc57c43518c1a 0x62429243778aee 0xdee07d82f90313 0xbfc0768a890cc9)) (q (w 0x26340e6830081db 0x23d448286330bb2 0xe2617986950d26 0xbda1c5ca390b95) (w 0xec414e438f80c6 0xfc40e082c4853b 0x706363855d04ea 0x34242848f0405)))))) (q (q (q (q (q (w 0x27e12e8257013e 0xaa40ce84d50019 0x9d64ba88688407 0xaa645883ed1219) (w 0xaa615486c71219 0x1a5434987ff01b5 0xaa44628aeb1136 0x243436186310aee)) (q (w 0x36c0f9890681b7 0x22c206dc8b1121a 0x1a4c48242c596ae 0xe6632d80b1072b) (w 0x21441c1814f120d 0xcb448688691106 0x3c485832b0646 0xe620a7c2a9118a))) (q (q (w 0x300448643998aee 0x13341cc8909120e 0x36c15488290786 0x22c21ccc19d073a) (w 0x2d5c48643a18772 0xe6415483a1077a 0xece05883028743 0xe6404a83a10b36)) (q (w 0x6762bb839d033a 0x23141d185770765 0xe66162830f0552 0x4e0cd801306d5) (w 0x34a1ccc3991219 0x145c4b48851069e 0x1a4c2d7889b024a 0x1e1c1cc88f503e6)))) (q (q (q (w 0xaa445880db033a 0x73432f85cc8743 0x7fc0d9820d07aa 0x42460687290e3e) (w 0x3ec6108c1b024e 0x4945278aeb12d2 0x239c29286931136 0x15dc2ce89070742)) (q (w 0xaa4462839911ea 0xc6401640fb8ba6 0x2422016c00f1216 0x2314016890d01f6) (w 0x39411f402d8552 0x35a07dc3351336 0x241c458878717c2 0x36c2a28513083e))) (q (q (w 0x220a06dc90d033a 0x7344348a330666 0x1eb401881d30066 0xce21e843b05e6) (w 0x143458784a30089 0x45a683010a16 0x53c3ae83090066 0x2814147811303f2)) (q (w 0x22c421e80e90bb2 0x36c47385d70a4a 0xaa4462819d0b3a 0x242431989c311ae) (w 0x24141cc88f50aee 0x2bac44d82f3005a 0x231401689050c66 0xb648485770552))))) (q (q (q (q (w 0x175c29486350469 0xb2019cb8f086e 0xbb2016c90d058a 0x8dc16140db831a) (w 0x4941e9890706da 0xb448685bf0342 0x231444d83190a8a 0x49e007890b0552)) (q (w 0xb3c05c802510a1 0x231418c88f50a2e 0xf3c007890b0552 0xdb435886110cd6) (w 0xb0a012c2a9118a 0x67c4588b650292 0x36c03b82448293 0x20a404682170c9e))) (q (q (w 0x941e882ad0292 0xb434885450b76 0x243427984ed09b2 0x49444d8319120e) (w 0x231409384f91212 0x96007890b0552 0x241c01281f31161 0x266c4414025921a)) (q (w 0x3a462183bf1162 0x1a444868125004a 0x9615488c51136 0x1ac42df861110d9) (w 0x2c441ea836d0342 0x226c18c802d024a 0x231415b800f1216 0xb41fb89090552)))) (q (q (q (w 0x1de434890d0a8a 0x2432012c8e7004a 0x239c016808d87ee 0xb3c1668882824f) (w 0x1514483847d006e 0x24341ce869111ea 0x63c51e40379136 0x1ac40058b650786)) (q (w 0x151401683bd120e 0x9401b82a9121a 0x17bc03b402591ce 0x9634988e7004a) (w 0x194c0bb821f1161 0x63406b40378716 0x187c23e803700ef 0x241c48686110a8a))) (q (q (w 0xdc310890c806f 0xe144584037920e 0x35e037890d0586 0xdd40fb801315cd) (w 0x14540ea8ce10cae 0x108c24d8351099e 0x2d941c3825f14d2 0x1dc35888b11372)) (q (w 0x24342a2803701ae 0x944738127120e 0x25c29088f48027 0x18cc57585d705f2) (w 0x231444d8319024a 0x151401bc00f1216 0x23448440d78552 0x94482801301ae))))))) (q (q (q (q (q (q (w 0x2432009c8e7005a 0xd12012c909058a 0x28c24c811b02c2 0xdb45b283d305b6) (w 0xd3c212408d877e 0x1c42a480dd0a2a 0x241422884fc8147 0x14d404b8bf10a66)) (q (w 0x23416180a30252 0x28fc1df88b101d2 0x4c016859d0f5a 0x239c486865b05e6) (w 0xe8c0128319120e 0xaa4462800f1216 0x28c23f8850811b 0x2fc447a89070026))) (q (q (w 0x239c046888301c2 0x22c415488c5121a 0x46e4dc88b081af 0x23444180d708fa) (w 0x23d2046c90d120e 0x226c31989c30d2a 0x235c5ab8909011a 0xe5448688b10026)) (q (w 0x102009c08d1136 0x23628485cf03ce 0x35e283871d0081 0x99c2e6836f0481) (w 0x23406b850b03b6 0xe2206bc1e101d6 0x49e01285cd03ca 0x5a406485c905b9)))) (q (q (q (w 0x526133850a8253 0x1120a7c14f1161 0x48c60e87551386 0x167431980ed0cca) (w 0x1844009802511ea 0x4941c186b1072a 0x22c446283a7074a 0x49c09241618552)) (q (w 0xaa446283a7074a 0x1c32093c1611106 0x1c440a989dd165a 0x184c094803d0082) (w 0x16743d68127147e 0x4c01288f5029e 0x23141d383a50746 0x49e0b088830552))) (q (q (w 0x24320a7c1850311 0x30841024127824e 0xf438d81b307aa 0xb5c60d859d0f5a) (w 0xc8c0938a831596 0xaa4462802511ea 0x586009800f1216 0x3e460d861300b9)) (q (w 0xc8c0b08127077e 0xaa4462802511ea 0x586009800f1216 0x8120c4c0eb0025) (w 0x3a41ea85250b0a 0xc6c02481410342 0x154c4348c210676 0xa8416c88d7003a))))) (q (q (q (q (w 0x27740ed84170172 0x28fc02085090a16 0x306c282859d0f5a 0x4c093802511ea) (w 0x2314007890b0646 0x6240b0889b0552 0x7408d8882803b 0x25a4428411b921a)) (q (w 0x220c19983431136 0x58647a8127003a 0x17344eb8a5f00c1 0x16743d68a67031b) (w 0x184407681271836 0xaa446280250236 0x255a0c7c01311ea 0x17340eb8a5f0082))) (q (q (w 0x306c0c7886902c2 0x220c093859d0f5a 0x4c15488c5003a 0x16f2093c11b0c22) (w 0x2f3c2a986a70966 0x275c0eb88d7195e 0x46c308802d0b9a 0xcb442883191136)) (q (w 0x2314093832b10d2 0x243400e88830552 0x624007890b0026 0x472016c691003b) (w 0x312077c1a301de 0x7a40a940c583ae 0x2ea42e68361071e 0x3bc4cd839d0372)))) (q (q (q (w 0xd0c2b3885101ca 0xba405c889b1266 0xe0c062823f195e 0x231401280130a0a) (w 0xb4c007890b0552 0xb4482890d044a 0x1a5400e40139162 0x2414092896481df)) (q (w 0xcac077889b005a 0xaa4462801310d2 0x102009c00f1216 0x143428480c10352) (w 0x7d2077c41713de 0x14f40c388d702d6 0x241401b839f0162 0xbcc1d182f9005a))) (q (q (w 0x7428f865b0b3a 0x9400988830646 0x3c48582a9118a 0x9651f80ee8027) (w 0x4e00e8013061d 0x1daa00ec38d04d1 0x9d419e88b1018a 0x7448489050c66)) (q (w 0x482016c89b120e 0xb410e86910026 0x27a4184402d920e 0x2c4292839d01d2) (w 0x2be41ca80378c66 0x74484801311ea 0x1a540168331120e 0x30e200ec90d005a)))))) (q (q (q (q (q (w 0x142423080bb038a 0x26142e581e503ce 0x226a016c41709ca 0x14cc34a80e9021e) (w 0x3c48585770d6e 0x2c41ce825a8177 0x220c0be85370176 0xcbc458855b003a)) (q (w 0x316483890d0ba6 0x149400d82970161 0x23d457c843b131a 0x17642eb842d018a) (w 0x18cc1e380130f5a 0x6e486855b1212 0x1764127829102a5 0x220c3d6814f0c66))) (q (q (w 0x4c481870b003a 0x31600d88e711ea 0x24240628af90161 0x1ac48340c58026) (w 0x1ae48688b1018a 0x824062c24f02a5 0x1eb42c0857f0bb2 0x3be31980131206)) (q (w 0x4c48187ad0189 0x13744cf8cf2818b 0x25ec04f80c50972 0x1aec52789070756) (w 0x226c484863301de 0x1a5456a836506c6 0xdf42e9801d1106 0x240c00d88e71162)))) (q (q (q (w 0x1ae486806b0026 0xe741be82690161 0x2dc45a581b08163 0x81c10480b10b02) (w 0x12e418982f7120e 0xe741d7829d1136 0x22c400d88e700d6 0x4c48187ad121a)) (q (w 0x3c485801d1106 0x2be4035c3030037 0x2b5445840b18026 0x57414c85a8818b) (w 0x18e450c817281df 0x2fbc0ae85a90cca 0x1ac4161861102be 0xf1c3d68909120e))) (q (q (w 0x240c2be88b106fa 0xea403588f50026 0x3c48583130162 0x226c062801d1106) (w 0x243400d89050d26 0x76400805c8037 0xf4a032c0650d61 0x412035c1a7029e)) (q (w 0xbf2058c7a707c2 0x1bec0918b870526 0x32c0b3842e818b 0x2b60628709015a) (w 0x2e342e784a50481 0xa40ef80631696 0xf458040298646 0x1e9c30f88b6818b))))) (q (q (q (q (w 0x203436c40cb8706 0x6c4588907041e 0x4160078013121a 0xc7c16c81670205) (w 0x10a08dc1e5146e 0x71412086eb09ca 0x259c13789ef03ca 0x2bf44eb8417130a)) (q (w 0x136c041404396e2 0x6b43b783a7074a 0x47612086170a86 0x23d4216853b0175) (w 0x8a42d2845b10a2 0x47436a84df17fa 0xc8c2e785cb03ce 0x22c40f986d90cb6))) (q (q (w 0x414441804311ce 0x1eb44858903118a 0x4c0078907121a 0x101c03240bb8036) (w 0x7cc36c86190176 0xc8c3d6804311ce 0x242c00989031162 0x220c00d88c5001e)) (q (w 0x2ee483890d020a 0x150c16d86b71719 0x263447a411d86e2 0x1a4c34a8123120a) (w 0x240c0d38125074a 0x48600d88c50026 0x93452e833b1135 0x4841e882ad0576)))) (q (q (q (w 0x75c0d788510092 0x4c48182d900d2 0x242c00d88c50646 0x196c0828883001e) (w 0x2be2034c8690bea 0x4c1d4839f0606 0x242c00d88c50646 0x4860828883001e)) (q (w 0x1a544828af91409 0x2314090889b0d26 0x23d2090c0130036 0x1aec17f863d0606) (w 0x49e00989030afe 0x49c06280890245 0x1eb401d865b0242 0x4144418323023a))) (q (q (w 0x6c462800f1216 0x23d2093c0131206 0xf2c09186951516 0x48409383a7024a) (w 0x2cc51b873300d2 0x4743d682410076 0x242c08288830646 0x240c00d88c5001e)) (q (w 0x196c05d88d70026 0x1a61918a748077 0x186401d849918a1 0x243403489071162) (w 0x6c46281051106 0x22c41fa800f1216 0x6c007890d120e 0x15c45d400f8026)))))))) (q (q (q (q (q (q (q (w 0x10341b782ae8027 0x6e102830d07ae 0x7e00f802105c1 0xee0d383a707a5) (w 0xa6a02bc9f90ac1 0x7443e040bb8476 0x4861138510820b 0x102a092c32305b5)) (q (w 0x22f40a38569053a 0x5862498568824f 0x15ac45e843300f5 0xdac101856482cf) (w 0x59e45e81670c0a 0xefa0b5c5e7111d 0x15920b9c0b701d2 0x22f467b8c8d1342))) (q (q (w 0x6240eb829e8313 0xaf4453816b02e6 0x2344447892b06da 0x1244670416b800e) (w 0x320b9c98319ee 0x5cc1a68039028e 0x50a01cc8bd02ce 0x47c183835b0776)) (q (w 0x5cc01c80b702ee 0x59c45e816b069a 0x122c026807a816f 0x22f405b89f90702) (w 0xc52026c12702ce 0x223c45381730072 0xcb4191831910b6 0x24ac09388d1009a)))) (q (q (q (w 0xb940038167117a 0x247a01cc161117a 0x444d8825d0592 0x101c2028ae5085a) (w 0x184433b89290b96 0x55c0a882210396 0x22f401c8493002e 0x136003892a8023)) (q (w 0x1d400686d315d9 0x88a03dc86512c6 0x301c26a82871296 0x1ec30886010ac6) (w 0xf1400880e702a2 0x1ee01c88bd02ae 0x124414e8ce10785 0x183c31480a50c06))) (q (q (w 0x44073825f00f6 0x4645e803902ae 0x1dda01cc31905ed 0x44486407b8226) (w 0x13cc23a4011924a 0x229418b88ce816f 0xd5208fc0071792 0x14dc20941278bea)) (q (w 0x17f20a1c5170a36 0x1c2fd4147800e 0x59e00385f882c3 0x21620b5c0071239) (w 0x1c4464173800e 0x63e00388f08313 0x157a0cec00711fd 0x1c470419f800e))))) (q (q (q (q (w 0x6a600389268347 0x248a0d8c0071149 0x1c36c41b3800e 0x73600388ce8397) (w 0x21ca0e8c0070f7d 0x1c2ac41d3800e 0x7de0038b9e83d3 0x1c8a0ffc00718a9)) (q (w 0x1c3424203800e 0x85e0038c88841f 0xd4a10ec007084d 0x1c0134221800e) (w 0x7f600381fc804f 0x142111c00706ad 0x1c3164051800e 0x1e003814a844f))) (q (q (w 0x1e6c00683bb0265 0x149407481338c32 0x17d433c8879001e 0x154c050822715f6) (w 0x52e44485411102 0x3c21684a91079 0x3142114c5050a46 0x29468e423589ea)) (q (w 0x24c322841f16f2 0x21fc11a812708f6 0x21e444486190452 0x1a541f288810322) (w 0x52c02485f5110a 0xc2c1138afb0022 0x2d5426885bc824f 0x4f427c8a4b0d86)))) (q (q (q (w 0xc2c008814b024e 0x2bec2fa86790092 0x4cc4654127844e 0x41c048800f1152) (w 0x89c19183271096 0x41e2b5800e8123 0x21140938b410bb1 0x58c0fc887b065a)) (q (w 0x4ce57d82270432 0x58c09989af10f9 0x2bec11381f90432 0x52e34982268267) (w 0x147c05089db110e 0x86634a82268323 0x64610c81911101 0x7f443c83590611))) (q (q (w 0x222c292803701d2 0x1243498163024e 0x284099819110fa 0xcb442282191102) (w 0x2bec113830b10f6 0x27cc5238ae68143 0x1a540c988c305a2 0x49e024827b0496)) (q (w 0x3a40c985251185 0x101c11684748267 0x9240eb85cf001e 0x2bec024812709de) (w 0xc9c425830b044e 0x420c8c0a10646 0x64400680918122 0x212c18581270cf2)))))) (q (q (q (q (q (w 0xc8c57d8227064e 0x24405041278142 0x174c59585d88123 0x28419180910323) (w 0x89c10a879303f2 0xb92048c12715f6 0x4ec0e4816d02ea 0x101c28680b9001e)) (q (w 0x148c454842d08ea 0x2de42a688c10326 0x230c024830b0126 0xc8c193884b0d2a) (w 0x28457d822709de 0x28419181910122 0x1a54099812703f2 0x24611380a10646))) (q (q (w 0x9c2fa80371199 0x1a5446181930122 0xc8c57d82270616 0x3a013c5d30142) (w 0x8640c940378ac6 0x22fa048c0a10646 0x284191802713b6 0x86446140278122)) (q (w 0x9e0508323004e 0xc8c01386931191 0x42013c2270142 0xfac0e9409192f2) (w 0x32e06580108143 0x63a093cbc70365 0x346c0d141339a32 0x5b63a381b28277)))) (q (q (q (w 0x6720b1c16302d5 0x4e40d441918fba 0x64e4e581d08273 0xbea04fc25f013d) (w 0x153418e41c98a8a 0x2c619a80b083fb 0x27210cc02104a1 0xfec1ff409d85e2)) (q (w 0x8b62a284568453 0x8c202cc05901c5 0x122c00740e38c66 0x8d6249800e8463) (w 0x3a11bc483001d 0x1244007423b8b26 0x9462c4800e848b 0x3a12dc58b001d))) (q (q (w 0x1654007425f8b1a 0x55e0ab800e84cf 0x3a0a8c151001d 0x39c0074269891a) (w 0x9d62b2800e81cf 0x162007c569001d 0x15ec071405980b6 0x13c5b2819a80b7)) (q (w 0x12423984f309da 0xb542e7404f8aa6 0x7e402784070a1a 0x444548b2b0bb2) (w 0x52c464842d1182 0xc9c425830b15f6 0x38e113802710f6 0x2d9435882cf1195))))) (q (q (q (q (w 0x7242a988a90022 0x2bec0248027085a 0x38c43d83271096 0x23244d888cc81c7) (w 0x230a071c14b01c6 0x22fc466869514d6 0x89c0a588c901c6 0x98415a88c281c7)) (q (w 0xc20e4c42d0d2a 0x176c13883010002 0x29545e281870063 0x7240fb892f13b6) (w 0x21ec193884b01c6 0x89c57d814b1192 0xc42934271804e 0x12e42c2884b0392))) (q (q (w 0x154c27c8abf0a46 0x9c445f85f50092 0x7240fb892f0a3e 0x21ec193884b01c6) (w 0x89c57d814b1192 0xc6113826b004e 0x38e33384a10cd1 0x52e2dc815b00a1)) (q (w 0x56e0d681a7055d 0x6b61518abd04e9 0x26920e4c15b07a5 0x33bc13a426b8a9a) (w 0x3a138ca8f14f6 0x19a13dc037196e 0x8ec00640678ade 0xccc066428784ce)))) (q (q (q (w 0x266c07282eb05de 0x412149c383045e 0x39414cc36909ae 0xa7e2018b728537) (w 0x16fa150c31102e5 0x39c13a42a384b6 0xabe628803e8553 0x147c07483e50a49)) (q (w 0xc4c1608524856b 0x147c2ce80e9056a 0x5043a18106856b 0x12415f892d08de) (w 0x1404006859900e6 0x9c185851f09fe 0x26ac15a80510b72 0x253408341418b3a))) (q (q (w 0xc2c2bd85a90342 0x1442dc80490577 0x13642ce89ab056a 0x26fa15ec1410992) (w 0x41c3a1857b027e 0x132415e81e90276 0xc2c28f82b50282 0x16744d587c90b72)) (q (w 0xaec6218106827f 0x3a0a0c5b90a3e 0x1240a081e9832e 0x26ac09f80930a02) (w 0x1442dc859d09b2 0x5060a8800e827f 0x274413082f500a5 0x16e402882270296))))))) (q (q (q (q (q (q (w 0x229c36385c48297 0x1f1c15f824b08ca 0x29c4224852f001a 0x89c0e189d30332) (w 0x14402485530616 0x229c36380ba84c3 0x2ee12582430782 0x13b400682bf0f8e)) (q (w 0x144113830b09e6 0x1b1c62080ba8487 0x86c45387c7057e 0x90c239840f0b1e) (w 0x274c0cc8a7104c2 0x12411381c3028a 0x2ee2a9830b00a2 0x70c45386c70b8d))) (q (q (w 0x6662dc82270aa6 0x2ec27981c1114d 0x6c40cc830b0296 0xa5205dc051044e) (w 0xfe404d8819036e 0x196c1e38b5b139a 0xb2c2fa824d039e 0x224c45380530092)) (q (w 0xb2c12681cf1686 0xc2c2fa80530092 0x89c02881b10b72 0x27544d5847280a7) (w 0x15040a28743001e 0x61414880ee8137 0x64416085250d76 0x26b458f842d0136)))) (q (q (q (w 0x227c3198a3f1362 0xc9c3ca83c70616 0x1f240af804910ee 0x89c02881fd00a6) (w 0x6c42dc80bb113a 0x101c5008ab68137 0x10b40a5c47501d2 0x64403c813f153a)) (q (w 0x4cc04d85ef0d22 0x124113830b03fa 0x16e405d889d00a2 0x2a7204dc1b100a6) (w 0xc2c099813f0296 0x22740c885ef0092 0x2ec028869100a6 0x1f4a09fc1b10b72))) (q (q (w 0x4fc2a68a710126 0x14c05d80490616 0x16e402886910bde 0x10b403c40938362) (w 0x16e405d86910126 0x5f400340798362 0x6c402985b9044e 0x24c04380148127)) (q (w 0xc2c2a085b3028a 0x16e40288049044e 0x56453809b0362 0x26b44c682970d75) (w 0x540c882c10a4a 0xf1c03c889f0c66 0x1f242dc80bb044e 0x229a00ac1b100a6))))) (q (q (q (q (w 0x540de80070586 0x560d885b9044e 0x89c453837d1121 0xda00ac01500a7) (w 0x54415240798462 0xb2c3398010810f 0xc2c029822700a2 0x3ba049c1b10b72)) (q (w 0x19a430a86130c76 0x5fc1f782ad0cd6 0x28bc4df81a102ca 0x26e27283c70d6e) (w 0x224444b80870585 0x1e544df81a10086 0x5f40218132810f 0x89c00380870582))) (q (q (w 0x227402985b90f2a 0x4ec04987c910ee 0x26a003c1b1002a 0x1c0084015873a) (w 0x21e12d800c800f 0x19ac26c81bb0b86 0xab415f86af0c22 0xc2c00886c713d6)) (q (w 0x24c3e4805300a2 0x16e411380070386 0x96c01b40078362 0x14e0a8827480a3) (w 0x3a049c5410b65 0x87c0bc80cf046a 0x6f443c809b82a2 0xc4c113847d000a)))) (q (q (q (w 0x1c1898889000e 0x6f404d40bb8022 0x6cc009847d000a 0x1605d8227009a) (w 0x1c2dc82a10311 0xdf4358804d800a 0x89c003831310f2 0x1e0038313111e)) (q (w 0x2ee303823100e9 0x42067c63b0609 0x4a099c04d0d56 0x44113813306fa) (w 0x36439b4133800e 0x4ee2b7856d06e6 0x4cc36381ff0025 0x44003804d044e))) (q (q (w 0x1244e08092800f 0x8d4303404d8a82 0x1c2ad80108127 0x1e2c0734007844e) (w 0x22a099c1510126 0x1d94450408b977e 0x5161228036827f 0x15c15483750285)) (q (w 0x9d411b826902a2 0x3a0a1c287006e 0x15c5ae8275099a 0x50c0cf8517010a) (w 0xa741d883ed07ba 0x222202bc03f03fe 0x9c20081f3098a 0x1aa41b680cb007e)))))) (q (q (q (q (q (w 0xbda042c1cb0d5a 0xcc2e6866b0242 0x1edc58688a111f6 0x50416188dd1242) (w 0x1844002823b099a 0xdf41d7829d0e8a 0xf1c2bb803f03fe 0x161ce808500ae)) (q (w 0x15d4019c0d90ec5 0x28bc0b286d50197 0x24843db88dd137e 0x148c24e822881b3) (w 0x1a440a1c8fb0b96 0x174c4d980d908b2 0x1d4656892104ca 0x1aec01f81510586))) (q (q (w 0x12bc30882750a0a 0x23ea06cc0370d62 0xfa0a5c61109f6 0x9d40a582c302a2) (w 0x5bc27b414b8d62 0x8bc01f41658586 0x146c29d805716ba 0x2a445cc84bf0a26)) (q (w 0x23ec13a8037010a 0xdc13a814b02ca 0x15e35885770af6 0x48617b81210b99) (w 0xc2c09086931141 0x19ac0d082ad07de 0x248458685d3137e 0x18441e382e311ba)))) (q (q (q (w 0x187c0a8810a8243 0x21400281210586 0x15c01f80d90d62 0x133414e810a800b) (w 0xb0c30f81510282 0x12fc1b341218d62 0xc2c09f414b801e 0x2d74082876b0662)) (q (w 0x108c0fd851b157a 0x309c13c807504d6 0x41609086b10296 0x41414e823b0285) (w 0x24842e989b31522 0x1422c812105c6 0x184402b80d9007e 0x1604285050d62))) (q (q (w 0x214002837d007d 0x145c0bb86b0800b 0x105202bc62b00ea 0x1ac41b688b71372) (w 0x12b401b40858c22 0x36628b851b0b5e 0x3c13a84ad1849 0x2fb2082c0d916ba)) (q (w 0xc6444841438706 0x4a0bcc8a902df 0x5e4185811f0286 0x47e08f830b0286) (w 0x16bc1ec86070365 0x3c01b86a9032e 0x146c3d38b99096a 0x147c18582eb0a2e))))) (q (q (q (q (w 0x296c00c89b88287 0x85c5cc827b001e 0xda0bcc0df033e 0x1d42578421184a) (w 0x296c4dc86ad0116 0x1e9a045c0e10706 0x9ec0d982c30462 0xca40e981790116)) (q (w 0x50c07080df02e6 0x22e28f81cd0616 0x6720a1c3930cd9 0x22e08f808b0d2a) (w 0xbac28d84230f4d 0x25cc1c1827a82f3 0x8c40d9417d8d5a 0x1d40be81cb058e))) (q (q (w 0x50c0bc80e1045a 0x50e045811f0616 0x9542a680b50f4d 0x74c194817301be) (w 0x73408f808b0286 0x11c0b3824c8117 0x50e0708624816b 0x38403a81f10695)) (q (w 0x1e9c12a82eb05d2 0x5e6045811f0616 0x47c12a82c3024d 0x173a0bec17900e2) (w 0x61628d817f880e 0x5f41c181d7022e 0x92410a82b2822f 0x1a4c0238167016a)))) (q (q (q (w 0xd2c116817d1756 0x1cc185811f0116 0x33a408b817900e2 0x37c0eb8184808f) (w 0x22a205ac11f0896 0x22c05a8849065a 0x2d631281ca8117 0xe0c08bc9b90d5a)) (q (w 0x5e40238071023f 0xf145a240478116 0x59e0e586ac8117 0x144c07085350169) (w 0x1ac43088a4d0a36 0x67c28b40b58d5a 0x1844526821682f3 0x4fa0bec0b50d62))) (q (q (w 0x2d40238ce91a0a 0x9a4028404782fa 0x1a4c656846c80a3 0x72a05ac0471756) (w 0x95405a81790286 0x1a5435886ad008e 0x184404c4047808e 0x26635882c301c2)) (q (w 0x7c41114047808e 0x2d617781ef05de 0x340c09fc39b006d 0x2740ca8095092a) (w 0x5c03981ef04a6 0x151406d80e1045a 0xa8a00bcb57008e 0x8f40cd8d3109da))))))))) (q (q (q (q (q (q (q (q (w 0x38400b822d04a6 0x5e023854501b6 0x36e13d82710a25 0x1ac200bc017116d) (w 0x5c0a1c1670c4a 0x2a3c13a401781c2 0x292435840e1801e 0x5fc28c4017802e)) (q (w 0x37c2a68a0703ae 0x5e04c8047002e 0x11e28d80d917c9 0x5a04cc0db0a2d) (w 0x9ec02340db8472 0x5c3d383830462 0xf14303404781b6 0x8c401b800f032e))) (q (q (w 0x36c4bc81cb0c3e 0x5e00b87a7008e 0x22840798d05021d 0x11e47d888910aa) (w 0x94406dcb5d04e9 0x5c02380df97e2 0x1eac5ca800e808f 0x3ce5b2810512e6)) (q (w 0x2e64082cc2504e9 0xfc0b3c14102a2 0x11e02386ad0586 0x5c02380f3007d) (w 0x5e65488346808f 0x6c40b98acb0339 0x87406f80170312 0x11e00b804701bf)))) (q (q (q (w 0x5f651d8b57116d 0x2d740704047808e 0x5c289817f8a2e 0x135a0c2c0470a8a) (w 0x97c006803f01e6 0x2d740078275048a 0x11c2a280170a2e 0x1bc03b4185830a)) (q (w 0x1da037c2c3043e 0x1bc0bb838506ea 0x2f5c358406f96ba 0x37a03bcb6500ae) (w 0x2ed206fc017030a 0x13e45e185c702ea 0x11c2a280df0d86 0x101c04285ca808f))) (q (q (w 0x1c5fb85130172 0x21600b80470a92 0x8c406c8a6901a5 0xb0c23e8b6501b3) (w 0x1524051834f03e6 0x37e5cd80368147 0x21402380a3007d 0x6165cc860c82eb)) (q (w 0x11c0d980a30025 0x4fa051c17d02ea 0x65404a8d0314f6 0xa0c13c80d3013a) (w 0x2d9402b841f0d62 0x15245fb826b0a26 0x152404c80a3008e 0x11f41574095808e))))) (q (q (q (q (w 0x2545fb826b01ba 0x314204ac0470146 0x4c04ec26b059e 0x25405180470a92) (w 0x18943544085810a 0x1b0c27c85c7037e 0x11c2a480a3010a 0x2d740288aee808f)) (q (w 0x1d413c83690336 0x2d741ba81dc80a3 0x14403984b50a36 0x2a44023801701e6) (w 0x216191803080a3 0x5c02880f30d61 0x59c1614051916e 0x5c02881f301e6))) (q (q (w 0xdc2d78516812b 0x59408240a384f6 0x28e35680a31732 0x5c428d8b99001d) (w 0x309406d40f382ee 0x9dc35481850a36 0x28c079839708fa 0x14604a8051002e)) (q (w 0x25635881c70335 0x28e46581251111 0x2d94353842101b2 0x3c12d809506da) (w 0x2fdc05c801701be 0x144c20080471732 0x2e6413d80510a92 0x1442a48bf70a26)))) (q (q (q (w 0x366535816a80a3 0x6740d481a30d26 0x1da028c051008e 0x144c211806f16ba) (w 0x11e41ed816080df 0x16fc14f812f025a 0x9fc276825b006e 0x1dc02b80950506)) (q (w 0x1bc04e80d30d26 0x108c28b8b650d62 0x15e2a28513083e 0x1440238017007e) (w 0x14400b80570026 0xcb43f54051808e 0x1a5402840578062 0x28a023c17d008e))) (q (q (w 0x1ab41b681f3002e 0x72c200851b0172 0x72c0f981b3008e 0x5c22a4051808e) (w 0x1aa4079847c80ef 0x11c0e580770d5a 0x3740cf405180a2 0x544070851b0a26)) (q (w 0x25610985e880ef 0xdb400b80b90145 0x27602380770286 0x88465285ed0129) (w 0x8440ea40959886 0x9cc0a3868281a7 0x36c52880d281b7 0x2af41ec80950d26)))))) (q (q (q (q (q (w 0xd7c0ab80e708a6 0x12c401b811506ba 0x101c5cc80e116b2 0x27428b851b033e) (w 0x1dc312814316ca 0x6cc00b804700a2 0x4cc0ab83c480ef 0x3e118800f012b)) (q (w 0x27630c86b116ca 0xb8203bc05100ee 0x32540098879004e 0x4dc24d866f049a) (w 0x144c05c819f026a 0x9dc14081850a36 0xdb407983971502 0x5c35186190d62))) (q (q (w 0x22dc03b8051008e 0x2d7427b405180ee 0x37c13a80370a76 0x169c5b080ca80ef) (w 0x50c1b680a28197 0x7645c280dd0172 0x1edc034811d0196 0x1414465888912aa)) (q (w 0x9c02880770aee 0x3142069c017008e 0x72c04586190462 0x6ca045c1f304ba) (w 0x99c143808b01a6 0x11c028801700ee 0x1ac413180648117 0x21e41e286190126)))) (q (q (q (w 0x1c45b8267007e 0x5c045805100ee 0x14434a808b0026 0x2d94211837680a3) (w 0x15dc13a81510286 0x11c5e64065802e 0x7cc04e81ca8117 0x27400b8888813b)) (q (w 0x5441b240d3808e 0xdd40d640db8286 0x108c135851b16ba 0x5c06d8b65070e) (w 0x3740a140db813a 0x1534135851716ca 0x7641b780ca81bb 0xe7463588cb023a))) (q (q (w 0x34c045899301b6 0x5c013850500ca 0x11c02880dd013a 0x14dc0bf8b8880cb) (w 0x5c04e80dd00ca 0x2740d98051008e 0xb9c4244065808e 0x6840d789e30172)) (q (w 0x3a406582d905b6 0x149408e806906da 0x186445788a90d62 0x21e44c7803f179a) (w 0x14428288b7198a 0x5c023802700ca 0x18645a788788117 0x26428b80b9007e))))) (q (q (q (q (w 0x5c023802700ca 0x4c028808b0a6e 0xdc4081401780ca 0x172c24e81e2808f) (w 0x275c476405181da 0xe0c358861111ba 0x3945534065802e 0x784012408b82aa)) (q (w 0x264446e892111da 0x6cc44480851196 0x962ce801700ca 0x22da032c251006d) (w 0x1ec3204025804a 0x2661bd897d00f7 0x9d411881510255 0x2e6128809d80ca))) (q (q (w 0x1a240b4826f0081 0x105c4b380eb130a 0x237c47787bb0b3a 0x54410f40d3802e) (w 0x8d45b280750552 0x26a01bc0370462 0x2c58a845d037e 0x11fc006884d04ba)) (q (w 0x91c01b825f04b6 0x23ac31888e5115a 0x94401b409b8c66 0x22b4318824701b7) (w 0xee4314409b8136 0x97c12d800d04ba 0x2ea06ec247006e 0x1c1401e40bb88fa)))) (q (q (q (w 0x37444b40e18206 0x26e04d88ad0c62 0x272460d810313ad 0xe0c3dc40e58246) (w 0x396072830b000e 0xc6460d80eb01c1 0x48c07287a1112a 0x39631d8639019e)) (q (w 0x32079c5851859 0x96c1c381510e2e 0x5ec12380370176 0x15ca072c63101ca) (w 0x1c842848c1b01d6 0x33c455816f082e 0x45607988ae820b 0x167407281051122))) (q (q (w 0x37400440e5802e 0x5c04d80e50c62 0x2204dc02501a6 0x26e012809b0172) (w 0x1934006815704e9 0x91c01b40e58c9e 0x23ac2bb810581ca 0x23944e188ad0d76)) (q (w 0x272092c01711a6 0x5c45686bb0aee 0x84019409d824a 0x26140b485730c2a) (w 0x3ac20b896713ae 0x185403086688043 0x21f2019c259040a 0x306c23e83231372))))))) (q (q (q (q (q (q (w 0x3084147803302be 0x2401087a111aa 0x292030c59d01d6 0x39c5b2847d0262) (w 0x8c411a809f02a2 0x15dc0328275028a 0x27403086bb0012 0x18601280d30136)) (q (w 0x19644b869311d5 0x19204dc25f0019 0x5c46988e51386 0x48c081825880cb) (w 0x27620b8bc502d2 0x48c10281030ccd 0x4ae2ce8020824b 0x37609580dd1129))) (q (q (w 0x193c326809b01c9 0xa4c1f082c28137 0x3ac01940e58706 0x21f4042812d83c2) (w 0x26c46d898d01ca 0x4ac3d088d5112a 0x37600b859d01ba 0x22bc3cc809d1155)) (q (w 0xe7435a806501ba 0x1961d183a5074e 0xe740328be101b5 0x22b401088aa80cb) (w 0x942ce801700ca 0x2332010c06101a6 0x22fc00b88c10256 0x135c00640218042)))) (q (q (q (w 0x97c12d838702a2 0x26c12381050176 0x196118867080c3 0x36401280610011) (w 0x840d1819d0352 0x9405c80128137 0x2da010c09b0042 0x3443298447083a)) (q (w 0xba451482990506 0x17bc1a18c930092 0x39c25a85ac804b 0xa640f6807513c2) (w 0x94045823f016a 0x2a441c180170d26 0x306c60e818c804b 0x3084437832b14ce))) (q (q (w 0x9447d89c911da 0x842ce80171242 0x3ec682408b8c22 0xe7411780cd05d2) (w 0xe0c01080250116 0x26e40d988cb002e 0x307415882a6804b 0x1994333828f1842)) (q (w 0x22e656859d11da 0x126433280ed054d 0xe94117827900ea 0x1674045839d074e) (w 0x23ec6568a910c22 0x5c46584591242 0x964dc80250042 0x17342e5804103b5))))) (q (q (q (q (w 0x21451f80eb017e 0x24844e488ed1112 0x28440a4408b8366 0x185430981290082) (w 0x24844cb86110b3a 0x6cc444808511da 0x9400b859d0116 0x1143a68758804b)) (q (w 0x26c41b084190202 0x23b448c85cb0cca 0x147c22c859d002e 0x943488cad1242) (w 0x34ea022cba90042 0x2144908919012e 0x1a440d988cb1112 0x84012853d008a))) (q (q (w 0x2b140434025916e 0x18840a8803709ae 0xde1c189b90586 0x21406b4045804a) (w 0x1eec47780451116 0x23aa043c59d002e 0x30ba04bc01700c2 0x3ac046804b0822)) (q (w 0x58c60d8a3f0a46 0x18447c87b31682 0x11642ce86b30d6a 0x11404b86390c66) (w 0x21c01280210c66 0x18c02389c4811b 0x11e091811b0602 0xac433480e30681)))) (q (q (q (w 0x8cc1158047074a 0x18447585d9131a 0x21fc0428a3f051e 0x5c3d288e5008a) (w 0x9401084590b3a 0x3f204bc08d010e 0x4444ee8b2d15d6 0xcc02087130b06)) (q (w 0x12e51f81e10096 0x1d42798231096d 0x11f41ce840717c2 0xcc0af8c1b02d2) (w 0x16740258887131a 0x5c4e4802108b2 0x101c027404b80c2 0x10b401981f902d2))) (q (q (w 0x2bec2eb898d135a 0xc2c02b8163000e 0xa3c03080eb0096 0x11642ce80171392) (w 0x7d457540338042 0x1d9c0814047808e 0x11c50280d50b0e 0xc21f40478bb2)) (q (w 0x40c38187490416 0x2bc1ea805d056e 0x60c0c38181021e 0x11c03e83a70d76) (w 0x284a001c5d90bae 0x2c3c33487030792 0x12ec0818aeb0d76 0xc04083610982)))))) (q (q (q (q (q (w 0x18447c85d70bb2 0x1ea4440808503c2 0x8422c859d0066 0x25c0468087004a) (w 0x1040614003808a 0xbc05f80eb03be 0xdc018887b147e 0xc3ce88c1119a)) (q (w 0xe012859d002e 0x6a4319806102d5 0x2a2018c0250006 0xac44d18c1f01c6) (w 0x40c4ff4033874a 0xde0a98123007a 0x11642ce828f0259 0x1840b5898d03a2))) (q (q (w 0x15dc0a2800c8083 0x77c10589ac808f 0x1cac1b880c905be 0x28fc1868083006e) (w 0xa240238a048097 0x7dc147804a808f 0x154c024813d008e 0x84012830b041e)) (q (w 0x7dc0b981d3131a 0x1840b580410642 0x7340e880250042 0x62400b818f0352) (w 0xc0ce8031008a 0x2ec03986708007 0xc004402188fa 0xf543de83d28007)))) (q (q (q (w 0xc05c80248063 0xe0048b570012 0x31c59f827d05c1 0x9600b88ec8013) (w 0x78a020c003023d 0x28fc07688a10afa 0x22c4908afd16e2 0x222400388cb11f6)) (q (w 0x2a4402080458d26 0x10601280170c22 0x3e40f281df0509 0x7c39680f10752) (w 0x30407e40478af6 0x248408180a30df6 0x2a745b88009008e 0x11448888fb0076))) (q (q (w 0x232c444801f0ba6 0x26e4357836d004e 0xc0e580170082 0x2645b8691004a) (w 0x24642bd880100b5 0x264c012891111f6 0x7e00180091242 0x72c1c182ab022d)) (q (w 0x1684284403b8006 0x1604102810107aa 0xf32020c2e31366 0xe9c1d286b702ba) (w 0xb4127874b0082 0x2c7c01d888903c2 0x24642ec80590bae 0x7c28f8bcd004a))))) (q (q (q (q (w 0x2465689931242 0x1a540b640098006 0x232c45b801f0012 0xc5e640098366) (w 0x962618098803f 0x1a4c45181390a46 0x174c0018c5f11fa 0x1a4c59b402d8d22)) (q (w 0xb43488c5f0d76 0x17c028402d8006 0x48c0af80e10206 0xc642be80bb019e) (w 0x18ec31c87a50746 0x18c42bd88ad048e 0x1060ad85a88077 0x239401d8693112d))) (q (q (w 0xb4004801f0d22 0x8142d1403b802e 0x21fc58f85430036 0x2bac4d985810122) (w 0x6e3d283a30632 0x54c51f811d0079 0x2c7c26e802710fe 0x1aec1e68091074a)) (q (w 0x1e94472857b051e 0x5c01d8691008b 0x7c00480030396 0x7142d5403b805a) (w 0x64c3c8404782b6 0x297c0ad86608097 0x18ec31c80eb0b9a 0x8e01186b30d6a)))) (q (q (q (w 0x2240678993008d 0x8c30a86130cba 0x244013863b0c72 0xb400480030396) (w 0xf32011c01f0076 0x287a027c57f09ba 0x14608e86b7040a 0x2c7c4cb858107ca)) (q (w 0xe9c1d2812480af 0x265c02b86bb1002 0x25e4013804f163e 0x13e00480030396) (w 0x8c00f803b005a 0xe9426e81248047 0x1aec1e68801074e 0x8e3488022805b))) (q (q (w 0x2400181cb0121 0x72c0f988a88077 0x8e01180030012 0x2bf45a580c50081) (w 0x317c47e89db1002 0x72c0f988b88083 0x22d202bc0030012 0x72c02b863303e6)) (q (w 0x15e00180090046 0x23f4502898d0081 0x172a020c8ef18be 0xf4120874b0202) (w 0x3ac021811d1696 0x82a02dc5d70afe 0x904395805f946e 0x3ac1d18b4b0166)))))))) (q (q (q (q (q (q (w 0x200450286bb0052 0x1764020851f00b6 0x264c477891b1116 0x6c4ef4041979a) (w 0x13940f5401b808a 0x54c08980470e9e 0x26c402c8033006e 0x2c7c4c988870bb2)) (q (w 0x160402885810afe 0xb458f89930afe 0x264c58f804f0a3e 0x72c02b80410036) (w 0x8c01d8027179a 0x6e00b80030012 0xdc01a828b1939 0x16040178b7103be))) (q (q (w 0xb651f89ad0afe 0x82c33483ab02b9 0x794393872f0572 0xa445b8824f03be) (w 0x28fc01686bb005e 0x25e4013887b135a 0x231c4668b2b1192 0x5c00d879d1182)) (q (w 0x8c00480030396 0xc0e581f28037 0x2600d80130012 0x1a4400dc5e1003d) (w 0x120430b89d68047 0x1dbc42a81d90f62 0x1604089875d0106 0x142a019c1b90afe)))) (q (q (q (w 0x7140198119015a 0x246431f81530372 0x15fc2bd816d1142 0x1edc34a86b90b02) (w 0x1ccc018403385a6 0x106041803b82b6 0x6e44ba839f15fa 0x1edc0b688a11232)) (q (w 0x1a54004865b1a0a 0x23b4004865b0066 0x8c00b80030036 0x6e00f857f0b02) (w 0x1edc444805b1231 0x9c476857b0d66 0x196c00f80230036 0x232c00b80030012))) (q (q (w 0x148c01286ba8037 0x23ec0b68d051142 0x1a442e980090cb6 0xea011c01b0d26) (w 0xea431e8c750166 0x246457e86bb0372 0x1edc0b68d051142 0x23b445b89551002)) (q (w 0x1bfc054806a804b 0xce38587b70372 0xcc1858be7024d 0xb4c48c80090d6a) (w 0xa4c19a83088067 0x1aec2ec839d03f2 0x2bf407488010066 0x2464502893711f6))))) (q (q (q (q (w 0x9448888ed116e 0x2432d801b0046 0x72019c0170006 0x1a412086ff01ee) (w 0x1c2c57e80331112 0x1edc40088fb126e 0x23b44888919140a 0x8c00b80090cb6)) (q (w 0x9434a80030036 0x6c01180090cb6 0x6e4658003002e 0x7605480b31865) (w 0x8e06389fd0401 0x3fa00dc01b0365 0x15403d40018002 0x1aec29182ff12fa))) (q (q (w 0x1a6a012c57b01e6 0x19460040338ada 0x2400d86190c86 0x15fc2c080408077) (w 0x18f40ad801c8083 0x6e402086bb1002 0x31d401c820901d6 0x22443cc88b50632)) (q (w 0xec45682d3179a 0x331c00b80030cb6 0x22a4004801b101a 0x7600d8009101a) (w 0x2d941b289a10551 0x24c04a800b014a 0x186432186070462 0x29a005c01b0012)))) (q (q (q (w 0x196c5e68891004a 0x9c004800b198e 0x2aa005c003003a 0x3fc083821f046a) (w 0x1b543d8871516ca 0x160402081090932 0xe62bb857f0af6 0x56404980a50155)) (q (w 0x6bc29186310c7a 0x32c02a86bb034e 0x6e41cf85430072 0x23ac43f853112ca) (w 0x9c025865b112e 0x2540058017003a 0x255400d80090c32 0x15dc13a40398006))) (q (q (w 0x1fc000820c8077 0x8c01d86bb0752 0x1c443938773146e 0x2dc4541803d0482) (w 0x2bf401282f705f2 0x6025889f110e 0x6bc2d08b870a15 0x20c38a87330062)) (q (w 0x8e2bf85810212 0x2d941b284d706fd 0x24c05282a9001e 0xe7c01186bb0c62) (w 0x196c012896505f2 0x6c0048619012a 0xa3450887348063 0x6e45b882410b96)))))) (q (w 0xc443b803b95fa 0x12c32d80390002 0x254005801d004e 0x255400d80090c32) (w 0x18006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,76471642482622793765101630),(1,16980385984),(2,76473413536704098525257790),(3,12215287865),(4,16980508864),(5,1139537712204136569),(6,13825851550),(7,1085497268340629691),(8,252),(9,1523832),(10,3914970574574300798128082221465604),(11,16980287680),(12,1067471873238204571),(13,16980459712),(14,1139516271056298105),(15,16980115552),(16,1139541563380506780),(17,152462619197071187462288581266728093548567),(18,4132507569507711516727),(19,1008911881727844409),(20,2454448889930571452782925146513412),(21,7416460412427028340857),(22,18777576760563306437691115472079462404),(23,288261166034354180),(25,53332622876749),(26,29319845709399428381818884),(27,279800141430062018269982982148),(29,42041622292692314662093046762581696516),(30,1769956437951479812),(31,131955691044985),(33,436895897998499844),(37,12215287813),(38,35727302755265821491151527906947334297),(41,14899699869),(44,62129789313063),(45,152464779354850852483749107586235481104388),(46,486435492557193234),(47,88860032481618685627523106),(49,7248076835),(51,53332018438169),(52,66524815990829),(54,139103993340097),(55,5132043906232583077282323377619093),(58,13691617436),(59,999917329072062644),(60,15772401869),(71,9335110964320407085237),(74,1085497268340482203),(79,1058457525413044379),(80,98967321255976),(84,2804179847371376787460),(88,9334971336238478729369),(94,139101174407337),(111,122060287942856),(117,696397),(119,153823748644447766564143091336317650534404),(133,1139522868662984858),(134,7822257256851179765820),(138,117660226871327),(144,9335110969817965232315),(157,29319882602893624255807492),(160,13557522589),(165,8744612478234171506842),(166,873801142919995547),(167,5838987295),(168,12550643867),(171,12550660251),(188,594282856345771753465701400725),(197,1967604204936641326884544569311236),(207,1008925627905540248),(210,2292152473993411290722491982618628),(213,436900846605934617),(217,1917048),(218,954869236425367636),(220,35738289111085),(228,16118471665027723092864779907294920708),(244,14966931615),(255,1139542662959595707),(257,954865387664769084),(268,22971509232241996432949276),(280,15772262603),(288,4132561606654717820932),(290,15772278987),(295,14499649802025619070980),(314,1818778),(333,70729982713722604927254677),(353,139103993036956),(402,636377653310934635438694277256),(407,9335110973667598205121),(412,7121285486198660472982),(422,1058448729051619482),(444,1067459227311104173),(463,463906499505610799),(468,51680805052463),(482,132507192090782),(495,8855491120853121826924),(502,140754468479163),(533,1080992568865898664),(561,869297544567791780),(574,139104127639708),(597,1139516820879220900),(685,16980517057),(691,62129319632943),(730,128656282918948),(824,139104060276917),(922,3431477241615481241653),(930,959372836052836505),(937,1139514067401949232),(939,16980082724),(949,869297544769216676),(964,1139516821147672730),(967,140754468823233),(988,846777897162809417),(1009,53332152868889),(1024,436900846606229533),(1179,128657894588438),(1194,15033917536),(1199,129758144315503),(1202,463904850238169129),(1213,1058450378654703779),(1218,5704851492),(1225,5),(1232,1004408282839171246),(1238,7584145446),(1255,1139516820946329748),(1260,1008923976758902936),(1262,50583239565337),(1267,1941540),(1282,56631157596207),(1298,60480052191267),(1305,382836758209134617),(1311,7583735853),(1352,131957302050973),(1360,123156108107928),(1372,130299712094256),(1406,6510256205),(1443,1053959970750185527),(1445,3758530605),(1454,98966449619093),(1458,139101912670395),(1464,53332018634781),(1509,869297544567750809),(1510,1835104),(1520,1139539911093215405),(1535,62129319632937),(1553,544982288182976537),(1555,1139516821349032106),(1592,128654135173157),(1602,129758144225455),(1607,864791196093374516),(1610,102266662354981),(1622,131957100691567),(1634,123159665131615),(1635,105565600006207),(1660,1035933479626129471),(1674,810731503931039785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2176902 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x18c018c72700bd 0xcc2ec803d0482 0x323c44b8b711696 0x1adc67c83a50746) (w 0x196c4aa80010d6a 0x74013804b0012 0x600580170006 0xd42e5813b0e69)) (q (w 0x3ac5b881df0482 0x231c43d8b4b005e 0x2432d80011182 0xc00e80270096) (w 0x3d40c54001802e 0x172c02e85070c7a 0x8c12080350d76 0x2bf45b8839f040e))) (q (q (w 0xbdc17c89650372 0x224443c88b5004a 0x22a4013804b179a 0x2c0008cc7115a) (w 0x196c0018017003a 0x9140a040018012 0xeec12b800d00ea 0xd345b2836506d2)) (q (w 0x2e30c8095001e 0x400580171159 0x19c200ec0090036 0x22d2011c61900f2) (w 0x6c000800b0d26 0x1a5466240258012 0x18f405481c88073 0xe450286bb1002)))) (q (q (q (w 0xb4c3cc81b901d6 0x257c35d40398016 0x2c411880230aee 0x2c30c88611092) (w 0xc01c832b065a 0x7c004801b0002 0xea012c025003a 0x9401388790f32)) (q (w 0x196c001801d003e 0x6c000800b0c32 0x1c4010401d8012 0x7a41e2401f8ce2) (w 0x19c40118231003e 0x1ae402d401f8c32 0xa401840218af6 0x1a42ec803d0482))) (q (q (w 0x2dc401086b501d6 0x9c43c8693116a 0xe943cc88ad003e 0xc00b801d1166) (w 0x400582f30cb6 0x2c45480090036 0x600d80090002 0xe30c809504e9)) (q (w 0xc0858c851341 0x6c0048619012a 0x2400d8619001e 0x4a001c0010026) (w 0x2400080030016 0x1b445b40018036 0xe00086c707da 0x2004cd150141))))) (q (q (q (q (w 0x18441ef400b817a 0x3e45b800303fe 0x7fc28981790a2d 0x2c001819f116e) (w 0x23c01f400b801e 0x37a007c0010016 0x67c000837d0242 0x1da00bc03f0006)) (q (w 0x5c000837d0242 0x2e01f800b001e 0xdf409080530585 0x1bc28b400f8002) (w 0x1adc5a340178a6e 0x5c4aa80051142 0x2e0058003001e 0x118c0eb89e703fd))) (q (q (w 0xfc00180010016 0x1e3c19286b08017 0xa6c4e740178002 0x6e000838d0ed6) (w 0xbc4ee826d0275 0x21e44568849021a 0x12c00083c71166 0x3c0058003000e)) (q (w 0x22d4319802c803b 0x41e388b910f2 0x9b409d81a4803f 0xea46118a330356) (w 0xf1c45088551112 0x248402580070002 0xf1c01689188043 0x222435986910002)))) (q (q (q (w 0x6d45e680210096 0x2c003801d0002 0x15ec49088fb0006 0x40da8bcd0042) (w 0x22dc00e800b0006 0x3c00d401d803a 0x400e833d0016 0x1ac410c89e68037)) (q (w 0x18cc51285d900b2 0x21240d58691116a 0xb4c11280331122 0x74000838d115a) (w 0x6c001800b1166 0x22e4001801b13b2 0x19c01b401d8036 0x18cc2b385d900b2))) (q (q (w 0x264c4488849116a 0x22cc2bf8581115a 0x6c00e800b0d22 0x6c00189d90006) (w 0x23ea005c01b1172 0x215421586910fc6 0x3c00580031222 0x22d200dc00f1142)) (q (w 0x2764430869117fe 0x224400580030036 0x2e00d88b90036 0x23742a683790031) (w 0xe7400a8a910296 0x46400180050d62 0x16000834906fa 0x1cd42e5861103fd)))))) (q (q (q (q (q (w 0x77c0f380350276 0x6d41e38889005e 0x2f340008993000a 0x3c00580070006) (w 0x75c2da81b4800b 0x140158bcb0e8a 0x16007800b0002 0xf1c4448c71005d)) (q (w 0x1c00ac9930002 0x23744c288ec8033 0xac5e5874503ae 0x2c00080050032) (w 0x3c4904005801e 0x6601f8005800a 0x7c08a83a901dd 0xe441f485ef009a))) (q (q (w 0x172c30886b1002e 0xd409d878f0e6a 0x22ac0ef81e70092 0x10c01780eb16e2) (w 0xf1c1a48879115a 0x264c5e680190002 0x14003800b0232 0xbc43c40178006)) (q (w 0x41e38017192a 0x224400280071326 0x1e00288b7000a 0x22aa00bc0031799) (w 0x1401f88ad0f72 0x1c19f802b071a 0x1445c80010016 0xcbc20f814c800b)))) (q (q (q (w 0x25ec34982c30a36 0x43c483af06fa 0xab455c81fe800f 0xcdc34983ef195a) (w 0x2e00083af06fa 0x2d740038aa1002a 0xc00280010f12 0x6400580088033)) (q (w 0x1e245ae8aa1000e 0xfc00280030002 0x277451f813a800f 0x80c4248879115a) (w 0xf1c5e68993001e 0x1e00180070002 0x1d430384d500f1 0x55c0a8800d08fa))) (q (q (w 0xfbc15687528017 0xdf41d787891542 0x32b445b8001066e 0xc00380050d26) (w 0x340048014801b 0x27c0054007800e 0x1e245f08c2704ba 0xfc004c001075e)) (q (w 0xa441d6400b800a 0x331445786bb029e 0x26b4127873b0d2a 0xbcc34988b50c66) (w 0xf1c43c88ad0f32 0x1400b80090002 0xce2005c00b0006 0x24dc4d680e903f2))))) (q (q (w 0xc00086951232 0x22dc0058007000a 0xe00580050d26 0x12ac0eb838d0ead) (w 0xe00280010006 0xc00280091171 0x4a001c0031242 0x156c0004005801e)) (w 0x6cc00180048003 0x880010006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h50 h52 h58 h59 h61 h63 h64 h110 h114 h123 h127 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3116 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3976 u62 62),(R u1 Z15 1),(R u1 Z15 1)⟩,Z905,(R u65 Z1673 65),Z2729⟩,⟨⟨(R u7 Z297 7),Z4053,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1100 70),Z1879,Z2907⟩,⟨⟨Z501,(R Z4130 u62 62),Z501,Z501⟩,Z1365,Z2062,Z3385⟩,⟨(R u7 Z695 7),Z1513,(R u63 Z2392 63),Z3897⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3994,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z949,Z1724,Z2788⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4072 u53 53),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1150 71),(R u6 Z1921 6),(R u123 Z3087 123)⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R Z4158 u53 53),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1387,Z2188,Z3489⟩,⟨Z739,Z1540,Z2439,Z3915⟩⟩,⟨⟨⟨Z161,(R Z4012 u62 62),Z161,Z161⟩,Z996,Z1769,(R Z2829 u53 53)⟩,⟨⟨Z431,Z4091,Z431,Z431⟩,Z1196,(R u7 Z1976 7),Z3303⟩,⟨Z577,Z1414,Z2258,Z3632⟩,⟨Z781,(R Z1584 u127 127),(R Z2484 u110 110),Z3934⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4034 u29 29),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1051 u69 69),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2869⟩,⟨⟨Z466,Z4110,Z466,Z466⟩,(R (R Z1295 u58 58) u154 154),Z2023,Z3320⟩,⟨(R u6 Z644 6),Z1468,Z2317,Z3745⟩,⟨Z856,Z1623,(R u123 Z2629 123),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3982,(R u65 Z22 65),(R u65 Z22 65)⟩,Z916,Z1695,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z303 71),(R Z4058 u53 53),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1110,Z1884,Z2911⟩,⟨⟨Z507,(R Z4136 u45 45),Z507,Z507⟩,(R Z1369 u89 89),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3412⟩,⟨(R u7 Z706 7),Z1518,Z2409,Z3902⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3998 u45 45),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z957,(R Z1744 u114 114),(R Z2801 u114 114)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4077 u29 29),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1156 71),(R Z1926 u166 166),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z557,(R Z4163 u62 62),Z557,Z557⟩,Z1392,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3501⟩,⟨Z751,(R u63 Z1552 63),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3919⟩⟩,⟨⟨⟨Z187,(R Z4018 u29 29),Z187,Z187⟩,Z1001,Z1777,Z2838⟩,⟨⟨Z440,Z4096,Z440,Z440⟩,Z1204,(R u71 Z1993 71),Z3307⟩,⟨Z609,Z1418,Z2262,Z3642⟩,⟨Z789,Z1589,(R u50 Z2560 50),Z3941⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4039 u45 45),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1071 6),Z1837,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z474,Z4115,Z474,Z474⟩,(R (R Z1317 u89 89) u122 122),Z2034,Z3351⟩,⟨(R u6 Z651 6),(R (R Z1479 u89 89) u125 125),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3756⟩,⟨Z866,Z1629,(R Z2643 u113 113),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3986,(R u65 Z27 65),(R u65 Z27 65)⟩,Z926,(R u50 Z1701 50),Z2753⟩,⟨⟨(R u71 Z311 71),(R Z4063 u29 29),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1127 7),Z1892,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z522,(R Z4142 u53 53),Z522,Z522⟩,Z1378,Z2158,Z3424⟩,⟨(R u71 Z721 71),Z1523,Z2415,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4004,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z976 u52 52) u148 148),Z1749,Z2806⟩,⟨⟨(R u65 Z396 65),(R (R Z4081 u29 29) u45 45),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1172,(R u70 Z1944 70),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z566,Z1402,(R u123 Z2215 123),Z3547⟩,⟨Z760,Z1562,Z2468,Z3924⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4023 u45 45),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1034,Z1789,(R Z2853 u127 127)⟩,⟨⟨Z450,(R Z4100 u62 62),Z450,Z450⟩,Z1213,(R u71 Z2002 71),(R Z3311 u127 127)⟩,⟨Z616,Z1422,Z2266,Z3663⟩,⟨(R u65 Z824 65),(R (R Z1609 u64 64) u160 160),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3946⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4044,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1077 6),Z1846,Z2892⟩,⟨⟨Z481,Z4120,Z481,Z481⟩,(R Z1321 u122 122),Z2045,Z3372⟩,⟨(R u70 Z667 70),Z1493,(R (R Z2352 u45 45) u62 62),Z3817⟩,⟨Z882,Z1635,Z2690,Z3968⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3990,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z933,(R u50 Z1710 50),Z2781⟩,⟨⟨Z315,Z4067,Z315,Z315⟩,(R u71 Z1142 71),Z1905,Z3052⟩,⟨⟨Z527,(R Z4153 u53 53),Z527,Z527⟩,Z1382,(R (R Z2167 u105 105) u122 122),Z3469⟩,⟨(R u71 Z729 71),Z1531,(R Z2433 u127 127),(R Z3911 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4008,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z986,Z1757,(R u63 Z2814 63)⟩,⟨⟨Z421,(R Z4086 u29 29),Z421,Z421⟩,Z1184,Z1958,(R u63 Z3231 63)⟩,⟨Z570,Z1407,Z2252,Z3603⟩,⟨Z772,Z1571,Z2479,(R Z3930 u53 53)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4029,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1041,Z1799,(R Z2858 u127 127)⟩,⟨⟨Z457,Z4105,Z457,Z457⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z2011,(R Z3315 u127 127)⟩,⟨Z625,Z1427,Z2270,Z3691⟩,⟨Z847,Z1615,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),(R Z3951 u29 29)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4049 u29 29),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1093 70),Z1850,Z2902⟩,⟨⟨Z490,Z4126,Z490,Z490⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),Z2054,Z3378⟩,⟨(R Z682 u110 110),Z1509,Z2387,Z3854⟩,⟨Z898,Z1639,(R Z2694 u114 114),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3979,(R u1 Z17 1),(R u1 Z17 1)⟩,Z907,(R u65 Z1679 65),Z2736⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4054 u45 45),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1102 70),Z1880,Z2908⟩,⟨⟨Z503,(R Z4132 u45 45),Z503,Z503⟩,(R u123 Z1366 123),Z2063,Z3386⟩,⟨(R u7 Z701 7),Z1514,(R u63 Z2399 63),Z3898⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3995,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z950,Z1730,Z2793⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4073,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1152 71),(R u6 Z1923 6),(R u123 Z3088 123)⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R Z4159 u53 53),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1388,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3491⟩,⟨Z745,(R u63 Z1541 63),Z2444,Z3916⟩⟩,⟨⟨⟨Z162,Z4015,Z162,Z162⟩,Z998,Z1773,Z2833⟩,⟨⟨Z433,Z4092,Z433,Z433⟩,Z1198,(R u7 Z1977 7),Z3304⟩,⟨Z578,Z1415,Z2259,Z3635⟩,⟨Z784,(R Z1585 u127 127),(R Z2485 u110 110),(R Z3935 u62 62)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4035,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1053 u69 69),Z1828,Z2875⟩,⟨⟨Z468,(R Z4111 u62 62),Z468,Z468⟩,Z1307,Z2025,Z3321⟩,⟨(R u6 Z647 6),(R (R Z1476 u89 89) u125 125),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3746⟩,⟨(R u50 Z858 50),Z1626,Z2630,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3983,(R u65 Z23 65),(R u65 Z23 65)⟩,Z919,(R u50 Z1696 50),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z308 71),Z4059,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1116 7),Z1886,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z510,(R Z4137 u45 45),Z510,Z510⟩,Z1375,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3413⟩,⟨(R u71 Z714 71),Z1519,Z2410,Z3904⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3999,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z963,(R Z1745 u114 114),(R Z2802 u114 114)⟩,⟨⟨Z368,(R Z4078 u29 29),Z368,Z368⟩,Z1158,(R u70 Z1935 70),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z558,(R Z4165 u62 62),Z558,Z558⟩,Z1393,Z2201,Z3505⟩,⟨Z752,(R u63 Z1553 63),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3920⟩⟩,⟨⟨⟨Z188,Z4019,Z188,Z188⟩,Z1002,Z1778,Z2839⟩,⟨⟨Z442,(R Z4097 u53 53),Z442,Z442⟩,Z1207,(R u71 Z1997 71),Z3308⟩,⟨Z610,Z1419,Z2263,Z3644⟩,⟨Z792,Z1590,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3942⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4040,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1073 6),Z1839,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z477,Z4117,Z477,Z477⟩,(R (R Z1318 u89 89) u122 122),Z2038,Z3352⟩,⟨(R u6 Z653 6),(R (R Z1480 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),Z3757⟩,⟨Z872,Z1631,Z2679,(R Z3962 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3987 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,Z928,Z1704,(R u50 Z2765 50)⟩,⟨⟨(R u71 Z312 71),Z4064,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1129 7),Z1895,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z524,Z4143,Z524,Z524⟩,Z1379,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3425⟩,⟨(R u71 Z723 71),Z1525,Z2419,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4005 u53 53),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z977 u52 52) u148 148),Z1751,(R u63 Z2811 63)⟩,⟨⟨(R u65 Z399 65),(R Z4082 u29 29),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1174,(R u70 Z1947 70),(R u63 (R u61 Z3225 61) 63)⟩,⟨Z567,Z1403,(R Z2218 u105 105),Z3550⟩,⟨Z761,Z1563,Z2469,Z3927⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4026,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1035,Z1794,(R Z2854 u127 127)⟩,⟨⟨Z451,Z4102,Z451,Z451⟩,Z1269,(R u71 Z2003 71),(R Z3312 u127 127)⟩,⟨Z618,Z1423,Z2267,Z3665⟩,⟨(R u65 Z830 65),(R (R Z1610 u64 64) u160 160),Z2594,Z3947⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4045,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),Z1847,Z2896⟩,⟨⟨Z484,(R Z4121 u62 62),Z484,Z484⟩,Z1322,Z2048,Z3373⟩,⟨(R u70 Z670 70),(R (R Z1505 u29 29) u62 62),(R (R Z2353 u45 45) u62 62),Z3820⟩,⟨(R Z894 u114 114),Z1636,Z2691,(R Z3969 u53 53)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3991,Z35,Z35⟩,Z935,Z1715,Z2782⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4068 u45 45),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1144 71),(R u6 Z1915 6),(R u123 Z3083 123)⟩,⟨⟨Z528,Z4154,Z528,Z528⟩,Z1384,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3470⟩,⟨(R u71 Z730 71),Z1533,(R Z2434 u127 127),(R Z3912 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4009,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z990,Z1760,(R u63 Z2815 63)⟩,⟨⟨Z424,(R Z4087 u29 29),Z424,Z424⟩,Z1186,(R u7 Z1965 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z574,Z1409,Z2253,Z3608⟩,⟨Z775,Z1572,Z2481,Z3931⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4030 u62 62),(R u6 Z261 6),(R u6 Z261 6)⟩,Z1043,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2859⟩,⟨⟨Z459,Z4107,Z459,Z459⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),Z2016,Z3317⟩,⟨(R Z627 u69 69),Z1456,Z2272,Z3692⟩,⟨(R u50 Z849 50),Z1617,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),(R Z3952 u29 29)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4050,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1095 70),Z1851,Z2903⟩,⟨⟨Z493,(R Z4127 u53 53),Z493,Z493⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2059,Z3380⟩,⟨Z686,Z1510,(R u63 Z2388 63),Z3866⟩,⟨Z900,(R u1 Z1644 1),(R Z2695 u114 114),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3980,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z911,(R (R Z1687 u105 105) u113 113),Z2742⟩,⟨⟨(R u71 Z301 71),Z4055,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1103 70),Z1881,Z2909⟩,⟨⟨Z504,(R Z4134 u45 45),Z504,Z504⟩,(R u123 Z1367 123),Z2117,Z3388⟩,⟨(R u7 Z703 7),Z1516,(R u63 Z2401 63),Z3900⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3996,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z951,(R Z1742 u114 114),Z2794⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4074,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1153 71),(R u6 Z1924 6),(R Z3104 u122 122)⟩,⟨⟨Z554,(R (R Z4160 u53 53) u62 62),Z554,Z554⟩,Z1390,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3498⟩,⟨Z746,(R u63 Z1543 63),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3917⟩⟩,⟨⟨⟨Z163,Z4016,Z163,Z163⟩,Z999,Z1774,Z2835⟩,⟨⟨Z434,(R Z4093 u45 45),Z434,Z434⟩,Z1200,(R u7 Z1978 7),Z3305⟩,⟨Z579,Z1416,Z2260,Z3639⟩,⟨Z786,(R Z1586 u127 127),Z2486,(R Z3936 u62 62)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4037,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1057,Z1831,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z469,Z4113,Z469,Z469⟩,Z1312,Z2028,Z3323⟩,⟨(R u6 Z648 6),(R (R Z1477 u89 89) u125 125),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3749⟩,⟨(R u50 Z860 50),Z1627,(R u123 Z2637 123),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,Z921,Z1698,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z309 71),Z4060,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1118 7),Z1889,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z512,(R (R Z4138 u45 45) u62 62),Z512,Z512⟩,Z1376,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3417⟩,⟨(R u71 Z717 71),Z1520,Z2412,Z3905⟩⟩,⟨⟨⟨Z88,Z4000,Z88,Z88⟩,(R (R Z973 u52 52) u148 148),Z1746,(R Z2804 u114 114)⟩,⟨⟨(R u1 Z370 1),(R Z4079 u29 29),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,(R u70 Z1938 70),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z564,Z1394,(R u123 Z2202 123),Z3545⟩,⟨Z755,(R Z1555 u29 29),Z2466,(R Z3921 u45 45)⟩⟩,⟨⟨⟨Z189,Z4021,Z189,Z189⟩,Z1003,Z1784,Z2844⟩,⟨⟨Z443,Z4098,Z443,Z443⟩,Z1210,(R u71 Z1999 71),Z3309⟩,⟨Z612,Z1420,Z2264,Z3645⟩,⟨(R u1 Z795 1),Z1595,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3944⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4042,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1074 6),Z1841,Z2886⟩,⟨⟨Z478,(R Z4118 u53 53),Z478,Z478⟩,(R (R Z1319 u89 89) u122 122),Z2042,Z3353⟩,⟨(R u70 Z661 70),Z1481,Z2340,Z3810⟩,⟨Z873,Z1633,Z2680,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3988 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,Z929,(R u50 Z1705 50),(R u50 Z2766 50)⟩,⟨⟨(R u71 Z313 71),Z4065,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1130 7),(R Z1901 u69 69),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z525,Z4144,Z525,Z525⟩,Z1380,(R (R Z2165 u105 105) u110 110),Z3427⟩,⟨(R u71 Z726 71),Z1526,Z2421,Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4006 u53 53),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z978,Z1752,Z2812⟩,⟨⟨(R u65 Z405 65),(R Z4084 u29 29),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1178,(R u70 Z1950 70),(R u63 (R u61 Z3226 61) 63)⟩,⟨Z568,Z1404,Z2250,Z3551⟩,⟨Z763,Z1565,Z2470,Z3928⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4027 u53 53),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1037,Z1796,(R Z2856 u127 127)⟩,⟨⟨Z453,Z4103,Z453,Z453⟩,Z1283,(R u71 Z2004 71),(R Z3313 u127 127)⟩,⟨Z619,Z1424,Z2268,Z3689⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1612 u64 64) u160 160),Z2613,Z3948⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4046 u62 62),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1089 70),Z1848,Z2897⟩,⟨⟨Z486,(R Z4123 u45 45),Z486,Z486⟩,Z1339,Z2049,Z3375⟩,⟨(R u70 Z673 70),(R (R Z1506 u29 29) u62 62),(R (R Z2354 u45 45) u62 62),Z3823⟩,⟨(R Z896 u114 114),Z1637,Z2692,(R Z3970 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3992,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z937,Z1720,Z2783⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4069,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1146 71),(R u6 Z1918 6),(R u123 Z3084 123)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4155,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1385,(R (R Z2169 u110 110) u122 122),Z3471⟩,⟨(R u71 Z732 71),Z1534,Z2435,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4010,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z994,Z1763,(R u63 Z2823 63)⟩,⟨⟨Z425,(R (R Z4088 u29 29) u62 62),Z425,Z425⟩,Z1191,(R u7 Z1967 7),Z3301⟩,⟨Z575,Z1412,Z2254,Z3610⟩,⟨Z777,(R Z1582 u127 127),(R Z2482 u110 110),Z3932⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4032,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1045,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2862⟩,⟨⟨Z460,(R Z4108 u53 53),Z460,Z460⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z2019,Z3318⟩,⟨(R Z628 u69 69),Z1457,Z2273,Z3696⟩,⟨Z850,Z1620,(R u123 Z2625 123),Z3953⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4051,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1097 70),(R (R (R Z1876 u5 5) u45 45) u53 53),Z2905⟩,⟨⟨Z495,Z4128,Z495,Z495⟩,(R (R Z1347 u59 59) u155 155),Z2060,Z3382⟩,⟨(R u7 Z691 7),Z1511,Z2389,Z3868⟩,⟨Z902,(R (R (R Z1661 u41 41) u49 49) u161 161),(R Z2697 u114 114),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3981,(R u65 Z21 65),(R u65 Z21 65)⟩,Z913,Z1693,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z302 71),Z4057,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1105,Z1883,Z2910⟩,⟨⟨Z506,(R (R Z4135 u45 45) u53 53),Z506,Z506⟩,(R u123 Z1368 123),Z2135,Z3390⟩,⟨(R u7 Z704 7),Z1517,(R Z2404 u45 45),Z3901⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3997 u45 45),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z952,(R Z1743 u114 114),(R Z2800 u114 114)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4075 u62 62),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1155 71),(R u6 Z1925 6),Z3199⟩,⟨⟨Z555,Z4162,Z555,Z555⟩,Z1391,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3500⟩,⟨Z749,(R u63 Z1544 63),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3918⟩⟩,⟨⟨⟨Z164,Z4017,Z164,Z164⟩,Z1000,Z1775,Z2836⟩,⟨⟨Z437,Z4094,Z437,Z437⟩,Z1202,(R u71 Z1988 71),Z3306⟩,⟨(R (R (R Z604 u5 5) u29 29) u45 45),Z1417,Z2261,Z3641⟩,⟨Z787,Z1587,(R Z2487 u110 110),Z3940⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4038,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1069 6),Z1833,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z472,(R Z4114 u45 45),Z472,Z472⟩,(R Z1316 u89 89),Z2033,Z3328⟩,⟨(R u6 Z650 6),(R Z1478 u125 125),(R (R Z2326 u110 110) u125 125),Z3750⟩,⟨(R u50 Z863 50),Z1628,(R u123 Z2640 123),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3985,(R u65 Z26 65),(R u65 Z26 65)⟩,Z925,(R u50 Z1699 50),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z310 71),(R Z4061 u62 62),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1120 7),Z1890,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z521,Z4141,Z521,Z521⟩,Z1377,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3422⟩,⟨(R u71 Z720 71),Z1522,Z2413,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4003,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z975 u52 52) u148 148),Z1748,(R Z2805 u114 114)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R Z4080 u29 29),(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,Z1168,(R u70 Z1941 70),(R (R Z3208 u110 110) u125 125)⟩,⟨Z565,Z1395,Z2214,Z3546⟩,⟨Z758,Z1561,Z2467,(R Z3922 u45 45)⟩⟩,⟨⟨⟨Z190,Z4022,Z190,Z190⟩,Z1032,Z1786,Z2845⟩,⟨⟨Z448,Z4099,Z448,Z448⟩,Z1212,(R u71 Z2000 71),Z3310⟩,⟨Z613,Z1421,Z2265,Z3651⟩,⟨(R u65 Z821 65),Z1601,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3945⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4043 u53 53),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1076 6),Z1842,Z2890⟩,⟨⟨Z480,Z4119,Z480,Z480⟩,(R (R Z1320 u89 89) u122 122),Z2043,Z3359⟩,⟨(R u70 Z664 70),Z1492,Z2342,Z3816⟩,⟨Z876,Z1634,Z2683,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3989,(R u65 Z33 65),(R u65 Z33 65)⟩,Z931,(R u50 Z1707 50),(R (R Z2777 u53 53) u62 62)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4066,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1139 71),(R Z1902 u69 69),(R (R u123 Z3050 123) u127 127)⟩,⟨⟨Z526,(R Z4145 u62 62),Z526,Z526⟩,Z1381,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3441⟩,⟨(R u71 Z727 71),Z1528,(R Z2432 u127 127),Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4007,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z984,Z1754,Z2813⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z4085 u29 29) u53 53),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1181,(R Z1952 u110 110),(R u63 (R u61 Z3227 61) 63)⟩,⟨Z569,Z1406,Z2251,Z3602⟩,⟨Z771,Z1566,Z2471,(R Z3929 u53 53)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4028,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1039,Z1798,(R Z2857 u127 127)⟩,⟨⟨Z454,(R Z4104 u45 45),Z454,Z454⟩,Z1286,Z2005,(R Z3314 u127 127)⟩,⟨Z622,Z1426,Z2269,Z3690⟩,⟨Z845,(R (R Z1613 u64 64) u160 160),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3950⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4048,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1091 70),Z1849,Z2899⟩,⟨⟨Z487,Z4124,Z487,Z487⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),Z2051,Z3376⟩,⟨(R u70 Z676 70),Z1508,Z2382,Z3825⟩,⟨(R Z897 u114 114),Z1638,Z2693,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3993,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z947,Z1721,Z2787⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4071,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1148 71),(R u6 Z1920 6),(R u123 Z3085 123)⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z4156 u62 62),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1386,Z2170,Z3472⟩,⟨Z735,Z1539,Z2437,Z3914⟩⟩,⟨⟨⟨Z141,(R Z4011 u62 62),Z141,Z141⟩,Z995,Z1768,(R u63 Z2824 63)⟩,⟨⟨Z428,Z4090,Z428,Z428⟩,Z1194,(R u7 Z1968 7),Z3302⟩,⟨Z576,Z1413,Z2256,Z3613⟩,⟨Z778,(R Z1583 u127 127),(R Z2483 u110 110),Z3933⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4033,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1048,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2863⟩,⟨⟨Z463,Z4109,Z463,Z463⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),Z2022,Z3319⟩,⟨Z633,Z1462,Z2274,Z3743⟩,⟨(R u50 Z854 50),Z1621,(R u123 Z2628 123),Z3954⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4052,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1099 70),(R (R (R Z1878 u5 5) u45 45) u53 53),Z2906⟩,⟨⟨Z496,Z4129,Z496,Z496⟩,(R u123 Z1355 123),Z2061,Z3384⟩,⟨(R u7 Z694 7),Z1512,(R u63 Z2390 63),Z3896⟩,⟨Z903,(R u65 Z1670 65),(R Z2699 u114 114),(R Z3975 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
