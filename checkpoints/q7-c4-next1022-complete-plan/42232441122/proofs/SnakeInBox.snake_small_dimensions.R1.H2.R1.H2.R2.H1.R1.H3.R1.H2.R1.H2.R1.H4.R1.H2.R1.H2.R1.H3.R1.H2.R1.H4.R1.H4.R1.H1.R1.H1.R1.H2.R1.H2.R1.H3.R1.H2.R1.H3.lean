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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12080021521) (lf 286725) (lf 286725)) (lf 56628003282983) (lf 5167947843) (lf 139104396091565)) (node (node (lf 1433759) (lf 128654940913716) (lf 1433759) (lf 1433759)) (lf 12684992677) (lf 129207314768067) (lf 17181941996)) (node (node (lf 18143619768341) (lf 131956025983066) (lf 18143619768341) (lf 18143619768341)) (lf 1515577) (lf 119311307415701) (lf 3211553)) (node (lf 6375858207) (lf 139100906021021) (lf 53332689952801) (lf 1089553))) (node (node (node (lf 73733) (lf 15033171985) (lf 73733) (lf 73733)) (lf 252227970163589156) (lf 56629748359235) (lf 16175194347)) (node (node (lf 1812127763) (lf 105565599039546) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 15906480325) (lf 17249050849)) (node (node (lf 6789122479188201341064) (lf 138554572243056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023577) (lf 123159866671256) (lf 3178801)) (node (lf 35736342732825) (lf 35738356244527) (lf 557092) (lf 1089622))) (node (node (node (lf 1630343) (lf 105563317338136) (lf 1630343) (lf 1630343)) (lf 8560118009301034107016) (lf 40136939708425) (lf 62129789599792)) (node (node (lf 83417800140907063963435012) (lf 12885737536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751783085) (lf 14966972615) (lf 3318163)) (node (lf 120409073885339) (lf 103916399583387) (lf 51133398294605) (lf 3293511)) (node (lf 8265006124671490523280) (lf 35738356162593) (lf 495455339819909162) (lf 1105937))) (node (node (node (lf 1417349) (lf 119858042454056) (lf 1417349) (lf 1417349)) (lf 1417261) (lf 8560226109437932765320) (lf 9445818464106941382832)) (node (node (lf 30238247673875) (lf 123159530176596) (lf 30238247673875) (lf 30238247673875)) (lf 32989107363876) (lf 123709085573321) (lf 3244303)) (node (lf 6241624093) (lf 68723839311925) (lf 53332690001999) (lf 3211631)) (node (lf 3020234789) (lf 9445602264933595545760) (lf 7315742797) (lf 1106006)))) (node (node (node (node (lf 9518817198302440767492) (lf 12482723857) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137507) (lf 5704851525) (lf 1135037413930401964)) (node (node (lf 1187857) (lf 12482723894) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 5167996997) (lf 16980476092)) (node (node (lf 252219172996694024) (lf 128657893703776) (lf 252219172996694024) (lf 252219172996694024)) (lf 35737953558569) (lf 118761551593620) (lf 3195173)) (node (lf 14966595743) (lf 139101174472877) (lf 436900847076114464) (lf 12080021509))) (node (node (node (lf 1122437) (lf 15704342545) (lf 1122437) (lf 1122437)) (lf 101716705222823) (lf 47834057990211) (lf 16175194287)) (node (node (lf 10403111059) (lf 119859250413626) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 6376005711) (lf 17248821441)) (node (lf 7969822190145161560200) (lf 101716973658265) (lf 6376104027) (lf 3326257)) (node (lf 87045020344130017658339344) (lf 34638576148527) (lf 7382818886) (lf 15033475168))) (node (node (node (lf 79791760533807327459983364) (lf 123155503644696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994736881380318609451) (lf 43985364615176) (lf 132507192074417)) (node (node (lf 117108257235091) (lf 138551351017536) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607919) (lf 1712209) (lf 3227913)) (node (lf 120409073868947) (lf 855787295844155546) (lf 68725987057749) (lf 3342667)) (node (lf 23092294615075) (lf 292768064398032928) (lf 131407411765419) (lf 12080021511))) (node (node (node (lf 1679533) (lf 131952670539816) (lf 1679533) (lf 1679533)) (lf 4094042157) (lf 1663051) (lf 1024059)) (node (node (lf 47832447000599) (lf 14228062292) (lf 47832447000599) (lf 47832447000599)) (lf 103916265447573) (lf 132505178579145) (lf 3178773)) (node (lf 10805813397) (lf 68723570810909) (lf 12913153249393756454942) (lf 3252619)) (node (lf 95119098552483) (lf 1597507) (lf 7584194605) (lf 835591)))) (node (node (node (node (lf 1204359) (lf 13422362641) (lf 1204359) (lf 1204359)) (lf 96218610196643) (lf 117111478853827) (lf 62129856929871)) (node (node (lf 663569) (lf 704566) (lf 663569) (lf 663569)) (lf 7449485359) (lf 6241755205) (lf 17248936159)) (node (node (lf 119307817394327) (lf 15704342630) (lf 119307817394327) (lf 119307817394327)) (lf 66524279136281) (lf 6308945942) (lf 3162407)) (node (lf 12819095703) (lf 7084401006900703232156) (lf 1153045214564909264) (lf 12482723845))) (node (node (node (lf 1105927) (lf 983057) (lf 1105927) (lf 1105927)) (lf 128104984289445) (lf 98530627489893313900199942) (lf 1974385)) (node (node (lf 46730922074131) (lf 131953878499386) (lf 46730922074131) (lf 46730922074131)) (lf 35737416622121) (lf 6375989319) (lf 141303419248833)) (node (lf 32437673615379) (lf 101716906541208) (lf 14899962010) (lf 3178821)) (node (lf 123708011454623) (lf 12953575611) (lf 132506789159081) (lf 15704563818))) (node (node (node (lf 7379382255801213173892) (lf 10201530392) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129204227498147) (lf 128107132035269) (lf 132507057856689)) (node (node (lf 99516339658901) (lf 123158724870216) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607913) (lf 53331750395977) (lf 3178765)) (node (lf 981886983818403986) (lf 35738222026805) (lf 68725718556749) (lf 3342673)) (node (lf 93469629776035) (lf 106115691323553) (lf 129758144315562) (lf 12482723847))) (node (node (node (lf 647215) (lf 102266661453876) (lf 647215) (lf 647215)) (lf 7315365933) (lf 120410416455883) (lf 1702428835981246522)) (node (node (lf 47832447049751) (lf 835670) (lf 47832447049751) (lf 47832447049751)) (lf 101167217803412) (lf 8855378520966094717072) (lf 3326229)) (node (lf 1302559) (lf 106115557187765) (lf 15101321423) (lf 3219847)) (node (lf 774711505958748292) (lf 13356277955) (lf 8389500973) (lf 16107044871)))) (node (node (node (node (lf 1597587) (lf 704529) (lf 1597587) (lf 1597587)) (lf 26940786663461) (lf 954875284410613892) (lf 61030076833871)) (node (node (lf 1712273) (lf 15704342582) (lf 1712273) (lf 1712273)) (lf 11879702699) (lf 13758980293) (lf 1827007)) (node (node (lf 119307817394325) (lf 131957099724906) (lf 119307817394325) (lf 119307817394325)) (lf 66524279119913) (lf 123709622493337) (lf 3162411)) (node (lf 1318945) (lf 9298010295745849426076) (lf 1153045214162190496) (lf 13422862408))) (node (node (node (lf 581639) (lf 92369177608216) (lf 581639) (lf 581639)) (lf 8560118009301034123428) (lf 113263121064070) (lf 62129722499121)) (node (node (lf 29139004497941) (lf 116561118134336) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446953) (lf 16040730831) (lf 3195139)) (node (lf 102815008792731) (lf 4228341803) (lf 53332555817045) (lf 3342661)) (node (lf 7084274890716363292816) (lf 12819325087) (lf 1925227) (lf 1089656))) (node (node (node (lf 1286289) (lf 102265856147496) (lf 1286289) (lf 1286289)) (lf 129205167055019) (lf 128106595131529) (lf 9445818464107210014928)) (node (node (lf 6641530511650192507012) (lf 13422755912) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855301943827497287824) (lf 101553310987325458780586000) (lf 3293453)) (node (lf 4093911069) (lf 33539064504349) (lf 1826911) (lf 3318163)) (node (lf 29140078338083) (lf 141300197728417) (lf 68727060930667) (lf 13422878792))) (node (node (node (lf 1695889) (lf 12080300084) (lf 1695889) (lf 1695889)) (lf 15906218155) (lf 129207314784459) (lf 8389369917)) (node (node (lf 87421443301523) (lf 16912449622) (lf 87421443301523) (lf 87421443301523)) (lf 34088619008038) (lf 6174711876) (lf 3195163)) (node (lf 6375612447) (lf 103916399665325) (lf 1008928926708908190) (lf 1105925)) (node (lf 1368103) (lf 1613893) (lf 132507057873069) (lf 16912449543))))) (node (node (node (node (node (lf 286739) (lf 12080783412) (lf 286739) (lf 286739)) (lf 56628540153895) (lf 5704818755) (lf 1135039063399416012)) (node (node (lf 1695903) (lf 131953475846196) (lf 1695903) (lf 1695903)) (lf 15906218149) (lf 981897982156300482) (lf 140754468831420)) (node (node (lf 18143619768329) (lf 14630715482) (lf 18143619768329) (lf 18143619768329)) (lf 35737953558581) (lf 14497259716) (lf 3244321)) (node (lf 10805829787) (lf 106115557138605) (lf 53332555735073) (lf 1187973))) (node (node (node (lf 172037) (lf 15033573472) (lf 172037) (lf 172037)) (lf 252224121671548936) (lf 47834058006599) (lf 132507192090831)) (node (node (lf 14295127719955) (lf 109963645616186) (lf 14295127719955) (lf 14295127719955)) (lf 12819226795) (lf 1062963875027697860) (lf 17249050817)) (node (node (lf 7969714099905612644488) (lf 16912449656) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279021593) (lf 119311240331416) (lf 3211569)) (node (lf 53328528777241) (lf 35738356244511) (lf 7248314404) (lf 14630469637))) (node (node (node (lf 1122313) (lf 116558433779736) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 43985364631620) (lf 62129655382064)) (node (node (lf 83418980732527781374738436) (lf 128655746220096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030849709) (lf 16040714439) (lf 3350935)) (node (lf 102815008776339) (lf 105015911211163) (lf 68725718605909) (lf 3342663)) (node (lf 1335331) (lf 35738221944865) (lf 131407546245323) (lf 1187975))) (node (node (node (lf 1679493) (lf 123156577386536) (lf 1679493) (lf 1679493)) (lf 3288703019) (lf 8560262138234951729288) (lf 9445818463007429755056)) (node (node (lf 47830433718291) (lf 14227914836) (lf 47830433718291) (lf 47830433718291)) (lf 32989107363860) (lf 132505178595529) (lf 3260687)) (node (lf 10805813403) (lf 68723839311917) (lf 53332690001951) (lf 3285391)) (node (lf 3557105701) (lf 9445602264933595480224) (lf 7315742765) (lf 14630838362)))) (node (node (node (node (lf 1204357) (lf 12483436602) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 5704884293) (lf 1135039063399170220)) (node (node (lf 139273) (lf 12885426230) (lf 139273) (lf 139273)) (lf 3288719403) (lf 5436448837) (lf 2105583)) (node (node (lf 252219172996677640) (lf 131956428636256) (lf 252219172996677640) (lf 252219172996677640)) (lf 35737953558553) (lf 14295793812) (lf 3227941)) (node (lf 10671579287) (lf 139101174472861) (lf 53332622835744) (lf 12080685108))) (node (node (node (lf 1220741) (lf 15704662122) (lf 1220741) (lf 1220741)) (lf 128104984289447) (lf 56630151012419) (lf 16040943823)) (node (node (lf 84672462880915) (lf 123157785346106) (lf 84672462880915) (lf 84672462880915)) (lf 16040583343) (lf 7449747535) (lf 141304224686305)) (node (lf 1269787) (lf 106115288604825) (lf 423388948615217178) (lf 3277117)) (node (lf 87046200935750735069642768) (lf 34638576148511) (lf 7382818854) (lf 835589))) (node (node (node (lf 79791760605864921497911300) (lf 10201382936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102816082665643) (lf 128106595147973) (lf 132507191877809)) (node (node (lf 99516339626131) (lf 116561655005256) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766697) (lf 53331750412365) (lf 3260681)) (node (lf 837756402579759250) (lf 103366643761306) (lf 53332555767837) (lf 3178833)) (node (lf 11208532131) (lf 292766964886405152) (lf 130857723322570) (lf 12080701492))) (node (node (node (lf 918828892453732484) (lf 11275272232) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315267629) (lf 12175256455500821782594) (lf 876635)) (node (node (lf 30238650327059) (lf 138552693194836) (lf 30238650327059) (lf 30238650327059)) (lf 103915996881045) (lf 132506252353741) (lf 3195157)) (node (lf 12684894365) (lf 95507501207548606221221916) (lf 123710025195727) (lf 3162491)) (node (lf 99517145063587) (lf 4765294659) (lf 68727060930637) (lf 1106022)))) (node (node (node (node (lf 1335431) (lf 13422960712) (lf 1335431) (lf 1335431)) (lf 95668787273862) (lf 117111747289283) (lf 62129856929839)) (node (node (lf 1187977) (lf 14630469686) (lf 1187977) (lf 1187977)) (lf 4228243495) (lf 7315497029) (lf 17248805055)) (node (node (lf 101715094462601) (lf 16107044966) (lf 101715094462601) (lf 101715094462601)) (lf 35737953542185) (lf 5839044630) (lf 3211559)) (node (lf 14966579351) (lf 9298023808194401697964) (lf 1013431976446263456) (lf 12483338298))) (node (node (node (lf 73735) (lf 1187960) (lf 73735) (lf 73735)) (lf 128105521160357) (lf 98531217785703672605851654) (lf 62129856946257)) (node (node (lf 29139004465171) (lf 12483231802) (lf 29139004465171) (lf 29139004465171)) (lf 62126769446959) (lf 7449731143) (lf 1157563658807279808)) (node (lf 10404224882845128286226) (lf 105565532782744) (lf 122060489179290) (lf 3195205)) (node (lf 106113677893785) (lf 12953575599) (lf 16108036296) (lf 16107044869))) (node (node (node (lf 368669) (lf 138548666662936) (lf 368669) (lf 368669)) (lf 129205167038635) (lf 114912455598217) (lf 141303419314385)) (node (node (lf 117108525703317) (lf 13422608456) (lf 117108525703317) (lf 117108525703317)) (lf 7084346957107568115856) (lf 62127843418185) (lf 3195149)) (node (lf 1286173) (lf 35738222026797) (lf 68725718556701) (lf 3195229)) (node (lf 1351717) (lf 141300197744817) (lf 130857655943338) (lf 12483354682))) (node (node (node (lf 9961593105864873607174) (lf 105565196386356) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686315) (lf 129206509478091) (lf 2072701)) (node (node (lf 84022336846697872777953286) (lf 15704342614) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366241058964) (lf 8855446076609906966672) (lf 3227927)) (node (lf 2214846491) (lf 106115557187757) (lf 15101321375) (lf 3277179)) (node (lf 810740302977712260) (lf 13624713411) (lf 110016824881924623630434348) (lf 16107233392)))) (node (node (node (node (lf 1597603) (lf 1187926) (lf 1597603) (lf 1597603)) (lf 22542605918217) (lf 954875284611965060) (lf 61030076833839)) (node (node (lf 1204243) (lf 16107044918) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 15906480331) (lf 16040845503)) (node (node (lf 119307280490633) (lf 15704457322) (lf 119307280490633) (lf 119307280490633)) (lf 66524279119897) (lf 119311307448473) (lf 3195179)) (node (lf 35736342749209) (lf 9298023808193998979228) (lf 7315431461) (lf 14227767301))) (node (node (node (lf 1122439) (lf 98966247473176) (lf 1122439) (lf 1122439)) (lf 8560081976655523119240) (lf 113263053914246) (lf 62129789829200)) (node (node (lf 46731190542357) (lf 12885606464) (lf 46731190542357) (lf 46731190542357)) (lf 91880723694654925561987088) (lf 13893198023) (lf 3219847)) (node (lf 120407194837147) (lf 279256166205571098) (lf 53332555817037) (lf 3162439)) (node (lf 8264866511433774596240) (lf 864796144299262110) (lf 7449976939) (lf 16912449541))) (node (node (node (lf 1417361) (lf 105564391079976) (lf 1417361) (lf 1417361)) (lf 129205167022243) (lf 128107668971721) (lf 9445818464107210014896)) (node (node (lf 7822122132367603810436) (lf 138551887888456) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482805) (lf 101553901283135817486237712) (lf 3326221)) (node (lf 6241394717) (lf 68723570860085) (lf 53332690034775) (lf 3342687)) (node (lf 3020202019) (lf 141300197630113) (lf 62129722712141) (lf 14227767303))) (node (node (node (lf 1302663) (lf 119858847760436) (lf 1302663) (lf 1302663)) (lf 11879686309) (lf 120410416439491) (lf 68726792364093)) (node (node (lf 86871620378758) (lf 123159932829786) (lf 86871620378758) (lf 86871620378758)) (lf 34088619008022) (lf 6174711828) (lf 3244315)) (node (lf 2080595991) (lf 103916399665309) (lf 1843297) (lf 1089543)) (node (lf 30239321546787) (lf 46734143692867) (lf 139104127639757) (lf 16912539772))))) (node (node (node (node (node (lf 548883) (lf 442385) (lf 548883) (lf 548883)) (lf 30239724199971) (lf 46734412161093) (lf 1135039063399415980)) (node (node (lf 1695919) (lf 12080578612) (lf 1695919) (lf 1695919)) (lf 15906349229) (lf 1053955576194228418) (lf 17181941948)) (node (node (lf 252219172996694036) (lf 138553095848026) (lf 252219172996694036) (lf 252219172996694036)) (lf 31339772813337) (lf 118761551593620) (lf 3277089)) (node (lf 10805829783) (lf 106115557138589) (lf 53332622934096) (lf 10201636888))) (node (node (node (lf 303109) (lf 835601) (lf 303109) (lf 303109)) (lf 252227970163589128) (lf 56630151028807) (lf 132507192090799)) (node (node (lf 10134659219) (lf 116560715481146) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 1695823) (lf 17248952545)) (node (lf 7969822186296669536392) (lf 106115288703145) (lf 123159866572952) (lf 3260721)) (node (lf 53330676293661) (lf 35738356211759) (lf 7248314404) (lf 14630821978))) (node (node (node (lf 40134926082057) (lf 10201251864) (lf 40134926082057) (lf 40134926082057)) (lf 10994520702001000833058) (lf 40136872591368) (lf 141303419363561)) (node (node (lf 86321931657363) (lf 131954281152576) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783081) (lf 16040845519) (lf 3178761)) (node (lf 120407194820755) (lf 104466222637226) (lf 51133398294557) (lf 3162443)) (node (lf 2617548835) (lf 292768064666533936) (lf 131407546245291) (lf 10201653272))) (node (node (node (lf 1417373) (lf 11275124776) (lf 1417373) (lf 1417373)) (lf 3020251173) (lf 8560262142083443769480) (lf 1024107)) (node (node (lf 30238650343447) (lf 128657088397396) (lf 30238650343447) (lf 30238650343447)) (lf 30789882642452) (lf 132506252353743) (lf 3293455)) (node (lf 10537361557) (lf 68723839311901) (lf 52232909938767) (lf 3309935)) (node (lf 3557138469) (lf 9445602264933327044768) (lf 8389533805) (lf 15033171975)))) (node (node (node (node (lf 1335429) (lf 12885426193) (lf 1335429) (lf 1335429)) (lf 88858040197222780681601030) (lf 97926090784102505085681668) (lf 1957999)) (node (node (lf 270353) (lf 13422362678) (lf 270353) (lf 270353)) (lf 3288719399) (lf 6241787981) (lf 2105567)) (node (node (lf 88520954929301) (lf 15033368672) (lf 88520954929301) (lf 88520954929301)) (lf 66524816023607) (lf 52232641372183) (lf 3309861)) (node (lf 12819095707) (lf 139100905971885) (lf 53332488618016) (lf 442373))) (node (node (node (lf 1351813) (lf 16107044881) (lf 1351813) (lf 1351813)) (lf 101716168335497) (lf 56630687883331) (lf 16040943791)) (node (node (lf 1220629) (lf 12483084346) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 5302214727) (lf 141304224686273)) (node (lf 32437539397651) (lf 105565532881064) (lf 122610245001371) (lf 3277119)) (node (lf 106113677910169) (lf 11732417495893935505438) (lf 60480052314150) (lf 1089638))) (node (node (node (lf 110512261243017) (lf 128653061865496) (lf 110512261243017) (lf 110512261243017)) (lf 129204361732267) (lf 128107132035271) (lf 141303419347177)) (node (node (lf 117108525670547) (lf 13422477384) (lf 117108525670547) (lf 117108525670547)) (lf 132503030833321) (lf 53331750412361) (lf 3293449)) (node (lf 981871590655615122) (lf 104466155389082) (lf 68725987057741) (lf 3211601)) (node (lf 11476967587) (lf 106115691421873) (lf 130857723322538) (lf 442375))) (node (node (node (lf 385055) (lf 138549740404776) (lf 385055) (lf 385055)) (lf 4094009381) (lf 12175328513094859710530) (lf 876603)) (node (node (lf 47830836371475) (lf 14630469718) (lf 47830836371475) (lf 47830836371475)) (lf 103366442524836) (lf 132506252353737) (lf 3227925)) (node (lf 12684861589) (lf 95509714830349899919622172) (lf 15101321435) (lf 3187075)) (node (lf 99517413499043) (lf 5033730115) (lf 68727060930605) (lf 15704342535)))) (node (node (node (node (lf 1597575) (lf 14227767313) (lf 1597575) (lf 1597575)) (lf 95668720124038) (lf 117111747322053) (lf 62129856897103)) (node (node (lf 1319057) (lf 15033172022) (lf 1319057) (lf 1319057)) (lf 7449468967) (lf 7315628109) (lf 1958111)) (node (node (lf 88520954912905) (lf 983142) (lf 88520954912905) (lf 88520954912905)) (lf 35737953542169) (lf 51682885550102) (lf 3227943)) (node (lf 14966841503) (lf 9298023808194401697948) (lf 1153045214564909216) (lf 12885426181))) (node (node (node (lf 188423) (lf 16912449553) (lf 188423) (lf 188423)) (lf 128105521160329) (lf 113812943986883) (lf 62129856946225)) (node (node (lf 46731190509587) (lf 138550948364346) (lf 46731190509587) (lf 46731190509587)) (lf 35737416605737) (lf 7449862223) (lf 3162371)) (node (lf 10404368998033204142098) (lf 1531963) (lf 14698496154) (lf 3227973)) (node (lf 123708011454621) (lf 12953575583) (lf 16108036264) (lf 16107217008))) (node (node (node (lf 630829) (lf 98967321215016) (lf 630829) (lf 630829)) (lf 102816082649251) (lf 128107668906181) (lf 141303419314353)) (node (node (lf 117110136316053) (lf 128656283091016) (lf 117110136316053) (lf 117110136316053)) (lf 8855234388183685070992) (lf 62128917192781) (lf 3244301)) (node (lf 2214830107) (lf 35738222026781) (lf 105180088500219139439820828) (lf 3342685)) (node (lf 29139809902627) (lf 106115557105825) (lf 1941613) (lf 12885426183))) (node (node (node (lf 1302673) (lf 109963242962996) (lf 1302673) (lf 1302673)) (lf 11611234469) (lf 120410282221763) (lf 8389501021)) (node (node (lf 84023517438318590189256710) (lf 16107044950) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 846777897163456660) (lf 1744981) (lf 3277079)) (node (lf 2214846487) (lf 106115557187741) (lf 14967070927) (lf 3309947)) (node (lf 810742502000967812) (lf 13624729795) (lf 139104396091627) (lf 983047)))) (node (node (node (node (lf 873787397950718084) (lf 14630469649) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663433) (lf 1630279) (lf 13503521126143666798638)) (node (node (lf 1543675923) (lf 983094) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 14027432133) (lf 140753462083774)) (node (node (lf 119309428007061) (lf 138554169589866) (lf 119309428007061) (lf 119309428007061)) (lf 35737953443865) (lf 123709622395033) (lf 3244331)) (node (lf 53328528793625) (lf 1564735) (lf 884804) (lf 14228168788))) (node (node (node (lf 1237127) (lf 10200989720) (lf 1237127) (lf 1237127)) (lf 8560118005452542083208) (lf 1646665) (lf 62129789829168)) (node (node (lf 46732801155093) (lf 119859653066816) (lf 46732801155093) (lf 46732801155093)) (lf 91882494582086001678942224) (lf 14966972619) (lf 3227907)) (node (lf 102814874558611) (lf 105016045559979) (lf 68725987057755) (lf 3211591)) (node (lf 8265006124671624773776) (lf 1581121) (lf 7449960523) (lf 16912523388))) (node (node (node (lf 1679505) (lf 116559507521576) (lf 1679505) (lf 1679505)) (lf 837765199746654370) (lf 8560262142083443769540) (lf 8892402629997261095088)) (node (node (lf 7822230220957683957892) (lf 14227783764) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538930286629) (lf 101553901350691461298487312) (lf 3162383)) (node (lf 4093878293) (lf 35738221977645) (lf 53332690034767) (lf 3342701)) (node (lf 3557072931) (lf 7121298999747529801888) (lf 62129722712109) (lf 14228185172))) (node (node (node (lf 1433735) (lf 123157382692916) (lf 1433735) (lf 1433735)) (lf 12685025453) (lf 129206509461699) (lf 68726725247036)) (node (node (lf 86871553228934) (lf 14630568026) (lf 86871553228934) (lf 86871553228934)) (lf 30790016876566) (lf 5704810516) (lf 3277083)) (node (lf 4228112407) (lf 139100906021045) (lf 53332690051153) (lf 1106053)) (node (lf 56627600613411) (lf 4899512387) (lf 139104127639725) (lf 10201735192))))) (node (node (node (node (node (lf 548899) (lf 1187894) (lf 548899) (lf 548899)) (lf 56628003266595) (lf 5167980613) (lf 1080994218401956012)) (node (node (lf 927837191354318982) (lf 138550545711156) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488486564) (lf 1679437) (lf 140754468831420)) (node (node (lf 252215324504653832) (lf 15033221216) (lf 252215324504653832) (lf 252215324504653832)) (lf 66524279136309) (lf 14497259668) (lf 3178789)) (node (lf 12819112095) (lf 139101174472885) (lf 53332622934048) (lf 11275378728))) (node (node (node (lf 565253) (lf 1187942) (lf 565253) (lf 565253)) (lf 128104447402149) (lf 56630687899719) (lf 16175194319)) (node (node (lf 10403094675) (lf 12482953274) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 5436465223) (lf 17248952513)) (node (lf 7969822190145161576584) (lf 106115288703129) (lf 1794139) (lf 3309873)) (node (lf 53330676293657) (lf 35738356211743) (lf 61029808136231) (lf 15033171973))) (node (node (node (lf 79790579942186610048679940) (lf 119856968712216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 10994736874783114616866) (lf 43985364631560) (lf 132507192074449)) (node (node (lf 99516071190675) (lf 12885884992) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849705) (lf 8781650092566125297862) (lf 3211529)) (node (lf 120409073901723) (lf 104466222637210) (lf 53332555767885) (lf 3195211)) (node (lf 2885984291) (lf 292768064666533920) (lf 130307900137643) (lf 11275395112))) (node (node (node (lf 1679517) (lf 128654135607336) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 8560262142083443753096) (lf 1024091)) (node (node (lf 47830836387863) (lf 131955623329876) (lf 47830836387863) (lf 47830836387863)) (lf 32988905898004) (lf 123709085556937) (lf 3326223)) (node (lf 12684861595) (lf 68723570810925) (lf 52232909938719) (lf 3342703)) (node (lf 88253503491431971867082756) (lf 9445602263833815416992) (lf 7584194637) (lf 15033491552)))) (node (node (node (node (lf 1597573) (lf 12886089792) (lf 1597573) (lf 1597573)) (lf 88859811084653856798556166) (lf 112713432342723) (lf 62129856929895)) (node (node (lf 401425) (lf 14227767350) (lf 401425) (lf 401425)) (lf 4228259887) (lf 7315529805) (lf 2105535)) (node (node (lf 119307280507029) (lf 138553498501216) (lf 119307280507029) (lf 119307280507029)) (lf 66524279136297) (lf 6308945990) (lf 3326245)) (node (lf 14966579355) (lf 139100905971869) (lf 123710025113761) (lf 1089590))) (node (node (node (lf 1613957) (lf 16107315312) (lf 1613957) (lf 1613957)) (lf 128105521160359) (lf 56630687948871) (lf 1080995317913600174)) (node (node (lf 29138736029715) (lf 128655343566906) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 6375989323) (lf 141304224555201)) (node (lf 50029725442067) (lf 105565532881048) (lf 14899962058) (lf 3350935)) (node (lf 123705863954585) (lf 106115691405487) (lf 6912786470) (lf 15704342533))) (node (node (node (lf 6198790635083801870468) (lf 131951596797976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102815948431523) (lf 119311039013061) (lf 132507057856721)) (node (node (lf 117110136283283) (lf 119860189937736) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607917) (lf 62128917192783) (lf 3326217)) (node (lf 981886983952629915) (lf 1548349) (lf 68725987057693) (lf 3260753)) (node (lf 11476983971) (lf 106115691421857) (lf 1071986469458493610) (lf 1105974))) (node (node (node (lf 647199) (lf 12080037940) (lf 647199) (lf 647199)) (lf 7315234853) (lf 12175328519692063703115) (lf 745531)) (node (node (lf 47832446984211) (lf 15033172054) (lf 47832446984211) (lf 47832446984211)) (lf 103366442524820) (lf 8265082710607389065360) (lf 3277077)) (node (lf 846764701413228692) (lf 95509714816837451367415836) (lf 123710025195679) (lf 3195259)) (node (lf 99517413531813) (lf 40686628405315) (lf 8389501005) (lf 15704580202)))) (node (node (node (node (lf 1335443) (lf 14228267092) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 918844288368394372) (lf 62129856897071)) (node (node (lf 1450129) (lf 835638) (lf 1450129) (lf 1450129)) (lf 7449600047) (lf 14027432139) (lf 1958079)) (node (node (lf 101715631349909) (lf 16912449638) (lf 101715631349909) (lf 101715631349909)) (lf 66524816023605) (lf 123709622493385) (lf 3309863)) (node (lf 8191210140627843104918) (lf 9298023808194401632412) (lf 1153045214564843680) (lf 12885991488))) (node (node (node (lf 319495) (lf 16912621692) (lf 319495) (lf 319495)) (lf 6789194545579406164104) (lf 109964519030918) (lf 62129856716849)) (node (node (lf 46732801122323) (lf 109964048269376) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446957) (lf 14027448523) (lf 3187075)) (node (lf 10404369013426501156891) (lf 4228358203) (lf 122060489179290) (lf 3293509)) (node (lf 123708011454617) (lf 12819325103) (lf 15638003880) (lf 983045))) (node (node (node (lf 9887797121271134814212) (lf 11274731560) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129204361715875) (lf 119310502109321) (lf 132506789224625)) (node (node (lf 117110136348821) (lf 131954818023496) (lf 117110136348821) (lf 117110136348821)) (lf 8855301943827497320592) (lf 62128917192777) (lf 3260685)) (node (lf 2214830101) (lf 68723839311931) (lf 105181121531399715726917660) (lf 3277151)) (node (lf 2751766563) (lf 141300197728433) (lf 7584194667) (lf 12886007872))) (node (node (node (lf 1433745) (lf 116560312827956) (lf 1433745) (lf 1433745)) (lf 12684992683) (lf 129206375243971) (lf 8389500989)) (node (node (lf 84023517546408279781031942) (lf 983126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34638307581975) (lf 51132995510293) (lf 3162395)) (node (lf 4228128799) (lf 139101174472891) (lf 14967070879) (lf 3342715)) (node (lf 810742502202318980) (lf 111063963566275) (lf 132507057873101) (lf 1106040)))) (node (node (node (node (lf 1089541) (lf 14630920282) (lf 1089541) (lf 1089541)) (lf 26940786647049) (lf 47833655337027) (lf 13503516619794991923246)) (node (node (lf 1812111379) (lf 16912449590) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 15906513101) (lf 17249050865)) (node (node (lf 119309428007049) (lf 16107110512) (lf 119309428007049) (lf 119309428007049)) (lf 66524816023593) (lf 123159866671304) (lf 3309867)) (node (lf 53330676293663) (lf 35738356244535) (lf 884772) (lf 704517))) (node (node (node (lf 1368199) (lf 102264782405656) (lf 1368199) (lf 1368199)) (lf 8560118009301034123400) (lf 44535120453701) (lf 508967238280806448)) (node (node (lf 46732801187861) (lf 123158187999296) (lf 46732801187861) (lf 46732801187861)) (lf 97318524526761) (lf 16040714443) (lf 3260675)) (node (lf 120407060603027) (lf 105016045559963) (lf 53332555816989) (lf 3227975)) (node (lf 8265006124671624741008) (lf 35738356260913) (lf 7449960491) (lf 1187847))) (node (node (node (lf 1286277) (lf 11274993704) (lf 1286277) (lf 1286277)) (lf 1053937981860438178) (lf 7969930299079227113608) (lf 9445818464107209818288)) (node (node (lf 1237015) (lf 119860995244116) (lf 1237015) (lf 1237015)) (lf 33538661720085) (lf 114912858317001) (lf 3211535)) (node (lf 6241361941) (lf 35738221977629) (lf 53332690034719) (lf 3162479)) (node (lf 29140078370853) (lf 9445602264933595545776) (lf 8389501035) (lf 704519))) (node (node (node (lf 1695879) (lf 12080431156) (lf 1695879) (lf 1695879)) (lf 15906250925) (lf 129207314800843) (lf 141304224653501)) (node (node (lf 1253401) (lf 128657491050586) (lf 1253401) (lf 1253401)) (lf 279253966913847318) (lf 50583239688212) (lf 3178785)) (node (lf 6375596055) (lf 139100906021037) (lf 53332690051105) (lf 1187845)) (node (lf 30239724216359) (lf 46734412128323) (lf 139104396091597) (lf 11275477032))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2496183830d10e5 0x2494445831710dd 0x24a618082ed124f 0x1422495c3171115) (w 0xfcc2e5492d81aa 0x24c633788aa925f 0x1b7a499c6df00e5 0x2403986b90ee2)) (q (w 0x24de104820b126b 0xd1a49cc40911a1 0x15d4297493b86e2 0x1aa49fc47f127b) (w 0x1a124a0c5fd0bf6 0xdfc1a289438d1e 0x50400e806b049e 0x19b448788ab0292))) (q (q (w 0x11c448485310cca 0x24f423f84bd08f6 0x251641187e70f52 0x1ac4a3c2790689) (w 0xedc0a087a90936 0x208c3f38147010e 0x2524346852e9293 0x167a4a2c9450d0a)) (q (w 0x844431494983a6 0x15d443e808703c6 0x1f9c4a2852f06fa 0x167c0e88823028e) (w 0x1db436848638baa 0x253602b86b51297 0x2dc05f894f8012 0x2b41f4850b11c2)))) (q (q (q (w 0xb8c00e81dd03ca 0x21f418b886305c2 0x1e9c1bb837d117e 0xd3c3f388210fca) (w 0x128424381490682 0x1ea4142806b0936 0x174a3d3c1671046 0x21c3d386050c5a)) (q (w 0x1ac24d852f0aea 0x208c3f387a9050a 0x51c1a081670c62 0x1f9624085d08f4f) (w 0x16aa431c6b50011 0x7e448389518c1e 0x12fc154808692a7 0x254c48485cd0ba2))) (q (q (w 0x254e41187e703a2 0x132431d860f120d 0x11d42ce83f90946 0x175c487837f00d6) (w 0x743f289090cca 0x208c3f387a912a6 0x25564a0890e92a7 0x51c0a487a712a5)) (q (w 0x1b4a3d3c34102ce 0x255e02b89538d76 0x18ac04349598dbe 0x17324aec62d12b7) (w 0x1f9c043895f8c5a 0x74c0e849619046 0x16ac170896383f2 0x241c4868965862e))))) (q (q (q (q (w 0x50c00e85cd0c1a 0x21f423b847312c2 0xdfc1be88bf00d6 0x1ea41a7816706ee) (w 0x243c2e888230fce 0x256a4b0c8fb0cce 0x63441187e70556 0x259e1db808692b7)) (q (w 0x25a641187e708fa 0x174a4b5c3b90689 0x25ac1a2895b12d2 0xbe44b1859e92d3) (w 0x225445f85d5061a 0xe744ad83b10b9a 0x1f9c4b4801d068a 0x17324b1c90d0f52))) (q (q (w 0x199c4ad890f1282 0x52409e88fb068a 0x256e41187a912c6 0x23ec4b0866712a9) (w 0x256c0b388230f52 0xa1424d806a92ab 0x25744b0c5cd0ba6 0x256c0b38955028e)) (q (w 0x255641187e70f52 0x243c1c0837f00d5 0x120423b88fb0cce 0x25024adc8230f52) (w 0xee41a649638702 0xedc1a6496992aa 0x23ec23f808712d7 0x1ea44b1890f0cce)))) (q (q (q (w 0x25742e985cd12aa 0xd2c3f3882312d2 0x7944a6495592aa 0x1a2c340494d8012) (w 0x208c3d489630b96 0x15dc2ba808692bb 0x199c47d853712d3 0x1f9c1a0895d121e)) (q (w 0x25764aa82591046 0x25b64ae8699068d 0x199c4878943068d 0x25744b6853711f6) (w 0x25b634586829287 0x142c21a893911c1 0x21c2ce83f907ee 0x4f40b28139003a))) (q (q (w 0x1ea434485d51282 0x96412d88230fce 0x10d64aa894312ba 0x199c47d89690a5d) (w 0x208c3f38435121e 0x14ba21ac95504b2 0xbe249cc5cb098a 0x102427c49438406)) (q (w 0x25be07482fa92bb 0x744b8c1490a61 0x199c47d848112d2 0x96c41187e70f52) (w 0x25ce21a895504b2 0x255421a85c70d11 0x21224bac973121e 0x2b405e80ab01f2)))))) (q (q (q (q (q (w 0x21c486831705c6 0x22fc035887d08e6 0xddc1c0837d003a 0x25d41a7895b0682) (w 0x94c41187e70f52 0x255421a825904b6 0x65a4bac973121e 0x1a3405280c90382)) (q (w 0x11cc24c80870a16 0xddc1c0801d00d6 0x1a044ad8341067a 0x208c3f387a90d12) (w 0x171c12c825b04a6 0x25cc4878955086a 0x7044ba88e08383 0xcf605684fa8383))) (q (q (w 0x24da21ac3430a6d 0x259a4aac0f101de 0x51c043495b8772 0xd141a3824b12cf) (w 0x23ec41187e706fe 0x2424332890f0cd6 0xa944b349738382 0x208c3f38345068e)) (q (w 0x704484866b11f6 0x25d624d868092cf 0xe04035868b0a5e 0x208c3d4897312ce) (w 0x1994487866b11f6 0x21f24b3c1c11212 0xd3c1be834112ca 0x7044848665121e)))) (q (q (q (w 0x25ce25f852e92cb 0x242433588fb12ce 0x25cc4ad49678382 0x23ec41187e712ce) (w 0x256e0e089090cd6 0x256a4b3c2030b55 0x126c29a495b8d2a 0xe041bf806b12ef)) (q (w 0xedc34683470d02 0x19ac47d87e712d2 0x199448787a91046 0x1a224b4c1c11212) (w 0x19944878945928a 0x242433588fb12d2 0x7d43d349798382 0x241c485860f12ca))) (q (q (w 0x1a0445f85ff121a 0xdfc035868d06ee 0x243c3d4897906fa 0x25a40a088230cca) (w 0x704484866b11f6 0x183c4b2801c8f4f 0x2434483890b08ea 0x52434e869f0a5e)) (q (w 0x19ac47d87e7067e 0xddc45f87a712b6 0x208c3d4837f00d6 0x2424332890f0702) (w 0x19ac47d85310382 0x256e3d381c11212 0x1e9c335853111f5 0x256c4a281c11212))))) (q (q (q (q (w 0x19ac33288fb121e 0x1aa0e0c1c11212 0xbca3d3c49b04f2 0x13f42d080ad03a6) (w 0x256e20485a0928b 0x143a4b2c38707cd 0x1cfa2b2c565085e 0x25a6370873f8ed2)) (q (w 0x143c4bcc4b50b51 0x8c172497b885e 0x25fe3c4897d804a 0x168238ac7690e29) (w 0x16a24c0c027004a 0xe240354983884a 0x261616883e68713 0x13f24c3c3b11275))) (q (q (w 0x13fa4c4c0270046 0x11fc29b498b8a92 0x189c272865e931b 0x26461be8346931f) (w 0x167a4c9c2d107c9 0x1dc437c49958bca 0x1bde3b686f68df3 0x1aa4cbc4150a05)) (q (w 0x10742d449998c02 0xa9e15380869337 0x26624cec4270b5d 0xe1c34249998bfe) (w 0x26861be8688933f 0x11224d1c5590b15 0x17542d149a589ae 0x269e26b858a8b47)))) (q (q (q (w 0x26a61e486370b15 0x1b0e03986c30dcd 0xb441ee46e78eb6 0xdc4176475b864a) (w 0x9c011898a9357 0x261619289849317 0x16a24c9c3251325 0x1d8c39649ad884e)) (q (w 0x175431f49af8dc6 0x26c615082148c7f 0x8f24d9c55b0b0d 0x26243cd49b58422) (w 0x26e6183897c936f 0x49a4ddc38705dd 0x19824dec32b036e 0x1a124dfc62709c6))) (q (q (w 0x18042ff806b0716 0x182433146018d02 0x270602d805d0132 0xe224e1c9750905) (w 0x1ab430043898716 0xe5403283928c03 0xfcc24c84188727 0x1ab63b68744872b)) (q (w 0xb8a3a2c4090b39 0x109c28749c5817a 0x218e35b8862938f 0xf8a4e4c0bd09f5) (w 0x199441b49cb8762 0x273e0f1895a939b 0x202a4e8c6d100ad 0x175c3a249d38cda))))))) (q (q (q (q (q (q (w 0xc5c1a882e093ab 0x7e420e85ac93af 0x198411d84610c1a 0x26404b80930b62) (w 0x38407289368b5b 0x3863df877f0112 0x16a44ecc4271035 0xbec4aa881a93b7)) (q (w 0x201c3df877f0112 0x255428a49dd873a 0x22434e85591036 0x186430687bf0efe) (w 0x186440389dd0b4e 0x277e1a883c693bb 0x276c4ee89d90b5d 0xfe42d6881307fa))) (q (q (w 0x162a2d6c82b03a6 0x259440149d9834e 0x201c1868307101e 0x16c306865f0c12) (w 0x26404b809500ba 0x8dc0fc85ab0602 0x167441985ad0602 0x16b60e980970126)) (q (w 0xb8a4edc0bd09f9 0xc1c40349dd8172 0x177c340883693c3 0x16b641585ad0baa) (w 0xf224f1c69f1399 0x16b24f2c19f074e 0xbea2d6c82b13c6 0x279e1d389e381e2)))) (q (q (q (w 0x1cc10682bb0862 0x1b7c38987230e7a 0x1b7e14687bf0112 0x2d4171816109f5) (w 0x1ccc0048057081a 0x1b7c35d86b90da6 0x10fc25382370602 0x18f40fc83eb0916)) (q (w 0x2242d585a90c76 0x1efc3bf80970126 0x135c31d46d3842e 0x103405881068dbf) (w 0x1b1c39b80090096 0x1aec36080e10d6a 0x1c343fe88070d6e 0x79c19487070e12))) (q (q (w 0x8dc36983011006 0x122c21f84a704ce 0x18f40fc81c507d6 0x16742d585a90c76) (w 0x1dfc04b80930112 0x183c10b81d30f7e 0x20ac2d6882f0bae 0x16b607482fc81c3)) (q (w 0x1aee13682670795 0x1c42360c0e90a25 0xbf2369c0571296 0x2564039494b8622) (w 0xf2a4f4c1a512b3 0x1dc435c49eb834e 0x27b600487130d73 0x4124f7c35f05c5))))) (q (q (q (q (w 0x16724f8c1a10172 0x38441349f38bae 0x27d60d3880e81c3 0x20dc4e9c37d13a5) (w 0x27e64e982ec93ef 0x22405880bb129d 0xbca4fdc7bf0efe 0x2b417849d393a6)) (q (w 0x87c08549fd89fa 0x102427e49ff8796 0x102c2ce4a019026 0xbea2f0c5e11407) (w 0x80c2d74a05873e 0x28262ea8688940f 0x4744e94a0b8b3a 0x152441b89f913a7))) (q (q (w 0xbc44e989cc93f3 0x14844fc84fb015a 0x273640b81d30af6 0x1b4402b81a113fd) (w 0x13dc00486b50d6e 0x1efc3bf80890806 0x27da4fcc1d703c2 0x27de0f188030cca)) (q (w 0x27fe41580e10ffe 0x13e427d840313f5 0x14d440f4a0d8bc2 0x1adc36880570a8a) (w 0x29c00484850d6a 0x36c20180190136 0x28344ff82f3128a 0x199441b89d30ffa)))) (q (q (q (w 0x1e402e80590f06 0x74c3df877f0112 0x78c40188170bc2 0x3843ff81e103ae) (w 0x27e440746b59056 0x26c3328837070e 0x14743fe80db0646 0x2b41a7881309f6)) (q (w 0x27f417882ed0812 0x17844e688230d6a 0x20ac02c8783102e 0x1ffc0f1880303a6) (w 0xbc235ac83301c2 0x3a450246b781aa 0x74c4ff82ec8da3 0x3843ff81e31006))) (q (q (w 0x86c17e8806928b 0x11124e6c301020e 0x16724e9c3fd083e 0x3a440349f9880e) (w 0x251405689cd13fb 0xbcc40d80e10ffe 0x1ffc0f1880303a6 0x354179494581c2)) (q (w 0x74c4a287fd139b 0x1ffc35a81e31006 0x3843ff89f701c2 0x18342d540e19056) (w 0x251626b86428d6b 0x1a024d2c4091349 0x1a7c34149f78d3e 0x28361a7868893ff)))))) (q (q (q (q (q (w 0x17542eb89f7105d 0x38433288370b3e 0x156c2c24a0f9056 0x284e15c863c9423) (w 0x25c31085f50cbd 0x3a42884a158132 0x28660d38586942f 0x89250dc1e305c9)) (q (w 0x78c2d04a1d8572 0x28861888806943f 0x288e3fe8a17100d 0x28964058669106d) (w 0x161a513c2090b55 0x25944074a2982ae 0x25c04a8301061a 0x28ae0f182e092cb))) (q (q (w 0x1ca516c4d70b09 0x17542ce496992d2 0x28c60f1859e945f 0xcca519c3f90a11) (w 0xbc251ac32d01aa 0x33c1794a378666 0x28ce0568a329473 0x197a51dc60f0b51)) (q (w 0x19942ea882b0c42 0x28fe10182fc947b 0x2702520c6691015 0x37c05549c1812e) (w 0x291634a85ca9487 0x1672523c5e50cf9 0x175c2cf4a498bca 0x1672526c0e11497)))) (q (q (q (w 0x117c4094a4f87f2 0x294e0e985a094a3 0x203a52ac55b0a21 0x2541ce839f07ca) (w 0x199c41b4a57812e 0x2b406f812094b3 0x2976213851294b7 0x200a370c6e100e5)) (q (w 0xbe24b2c9e112ca 0x20aa52fc2fb12aa 0x29864178a4d949a 0x110a531c95d1025) (w 0xd1a532c42709ae 0x10242214a678152 0x1d12535c4d714d3 0x29be4098a6d8bca))) (q (q (w 0x295c1cf86a3101d 0x29c62f2863a94af 0x24c20e842714a1 0xae43214a518132) (w 0x204a53ac5d514e7 0x17a42cf4a77938e 0x135c2138a6894f3 0x25964b2880694f7)) (q (w 0x1d8c37a4a7d8d46 0x3ce03980f30dc6 0x77c53fc35d05c1 0x1d7e3b6875e9503) (w 0x2a0e015802f0a15 0x2a16015816d1331 0x1b72543c3f30909 0x19b445646dd8eda))))) (q (q (q (q (w 0x2a2e33688a49513 0x23ca546c7f7010d 0xbc2844a8f8cda 0x18a43304a918056) (w 0xfc1534a93858e 0x2a563368870854f 0x10244674a979102 0x23fa54dc59d1533)) (q (w 0x19ac4494a9d8cde 0x2a861cf82f8953f 0x18ea551c49f09dd 0x176626b860f0bb2) (w 0x2a9603380690721 0x162c553c4a70a1d 0x109c28a4aa98ac2 0x59c4ba806a9557))) (q (q (w 0x2ab6298852f050a 0x2abe03380650c0d 0x1cea558c2190b3d 0x1b74390473b8eda) (w 0x133c13382bb00e6 0x179431d863d0b3e 0x180c03486049567 0x1cc36e86c48c07)) (q (w 0x2ad61b883dc8c0b 0xd341a2816712c1 0xfe4264845e956f 0x2aee2ce863b1573) (w 0x2af6472866511d5 0x148e0db85230b21 0x2afe0c181630375 0x8da560c66711bd)))) (q (q (q (w 0x74c1578ac383f2 0x2b162cf863d0b56 0x239a563c66b11c9 0x2afc1ee4ac985a2) (w 0x96c1a24acb868e 0x2b3e23c852e959b 0x26be03989af0759 0x164a568c6150c2e)) (q (w 0x7e417e4ad389ce 0x5c45688ab295ab 0x82c11b804d01f6 0xc1c17e82fb03f2) (w 0x167c0e989ab10ee 0x1aa447588e10bca 0x1f7440a87db0d46 0x223c1de8335042e))) (q (q (w 0x238c2d888e701be 0x17944754ad791d2 0x3f40c5834695b3 0x2b5c533c3d714ce) (w 0x252c4214ad78fba 0x8e412081f9009a 0x23ac2f2859f03a6 0x1a9c35188e911ce)) (q (w 0x299c56b80df111e 0xc44084494b8fba 0x10c026884301d2 0x169c0c0851494cf) (w 0x96c4d84ad795a2 0x183c11b88e5156e 0x17942cf8ac503a6 0x1a2c47388eb11c6)))))))) (q (q (q (q (q (q (q (w 0x205c3ce86a70d46 0x2b6e02689b18fba 0xd3c33e857f0a21 0x23845658a670bca) (w 0x1aa44d888e711d6 0x23a440b86a70d46 0x237456d884301d2 0x1a8c56c49b1911e)) (q (w 0x3744d581d30b3e 0x239c3ce80a702ca 0x26c41eb834705a2 0x2b6602681209597) (w 0x238c2f28ad70c79 0x20543ed86a311d6 0x7340fa4adb877a 0xbec56d82fc95bb))) (q (q (w 0xc1c56c884301d2 0xcd456582ef10ee 0x223c46e88e91296 0xb4447383db055e) (w 0x16aa4a5c9b107ae 0xbf417c80f115a2 0x16c40fc88e311ce 0xb840e98241046e)) (q (w 0x74c56149b1860e 0x2b0e17082fd14ce 0x21da565c3770d0d 0xf7c1a783711362) (w 0xef419a88150fb6 0x23a4026888f11ba 0x2b2c47549b19296 0xbe256dc5d50bca)))) (q (q (q (w 0x143c07885a715a2 0x183434e85590a22 0x18f4568c8150fb6 0x238c4d58877060e) (w 0x223c1de83350462 0x239c56d82af11d2 0x23744a589b105a2 0x74c10a823c8463)) (q (w 0x239455b859f04b6 0x1e74562860d0c1e 0x2b1647187dd102e 0xb144738adb0462) (w 0x252c02689b105a2 0x66456188768463 0xf7c1f2834f06e2 0x1dc439949b1911e))) (q (q (w 0x2b0e56888e28e67 0xabc1de83350c7a 0x26c416888e715b6 0x210c07488e90622) (w 0x252c46e888f0462 0x252e1a783448463 0x2aea4d8c60d0c79 0x14842d485e5083a)) (q (w 0x1a8c3548ad711d6 0x2aee1de88150fb6 0x2b46147828d05f1 0x239a39ac7690e69) (w 0x254c3914adf8d4e 0x238a4a9c2bb00ae 0x1f6c35388e715ae 0x299a56bc3bd102a))))) (q (q (q (q (w 0x238c5598abb02ee 0x1aa447388eb11c2 0x20543ed86a70d46 0x3a447483bd042e) (w 0xbec56b82931086 0xcd446e80e905fa 0xc04447832b1086 0x169c28a4a678462)) (q (w 0x237447180e905fa 0x2ace306869d0ab2 0x2239bc7590e6d 0x2bc36386b98d72) (w 0x2aee08481050096 0x10b455d8177135d 0x238c51385a9085e 0x3a417e82fb0526))) (q (q (w 0x1e6c3ed8ab311ba 0x10f41808335102a 0x223c5338217077a 0xcac421832510ee) (w 0xbdc08242318462 0x2ace1bb868494cf 0x237a55dc3f90885 0x26b4471453d8a7a)) (q (w 0x8c42d94ad78c1a 0x1d6436c4ae18c62 0x282432146d980ae 0xabc2f2894495c7) (w 0x96412d8215047e 0x111c4728043156e 0x2b5c47184270bb2 0x23ac47084d711ba)))) (q (q (q (w 0x205c3ce86a30d52 0x2b8411888cb0fba 0x67421189ae8bb3 0x26ba570c58b0a2a) (w 0xa4c57085630ac2 0x237407482fb05fa 0x1f6c35488e109ae 0xc041de8335102a)) (q (w 0x17641958843111e 0xb8a2ecc2311196 0xbe205cc0b906d2 0x2b7a4d7c297052a) (w 0x156434e45d98bb2 0x19042c58adf8c1a 0x16cc5624ae189ae 0x23840db805115b6))) (q (q (w 0xb140cc88e715c2 0xf7c1f082af05a2 0x1f7440b879d06e2 0x2b162ec82311196) (w 0xf9434e81991345 0x251431d82af0c1a 0x11e42e549a389ae 0x2b9e31085f715cb)) (q (w 0x199433388e511be 0xf7c1ba837300d6 0x1e744d188e705a2 0x8c446585d9102e) (w 0x66457088e69347 0xf7c1f082af05a2 0x23ac2f289a295c3 0x232c2ec8ae106ee)))))) (q (q (q (q (q (w 0x13242c54ae98462 0x2b5c34e865f0ab2 0xb441f2819911ba 0x268c2ea8ae911ce) (w 0x232c570837711d6 0x8da4d1c5d90462 0x1440e980e915aa 0xd3c0db82e11086)) (q (w 0x205c3ce83df07ca 0xcd45614ad58fba 0x2b0c56d863c9587 0xabc56488dd077a) (w 0x268c47088dd15aa 0x8c45628877060e 0x17662ec888f11d2 0x2374360842711c5))) (q (q (w 0x232c2ec832b1086 0x97a118c88f0462 0x1b7403945d984f2 0x268e12983448dbb) (w 0x2b0e2fb85f900d5 0xf82562c18f068d 0x1340944ac982c6 0xc16182896e95ab)) (q (w 0x119256bc47f098d 0xd0c29a4adb809a 0x148e291859695c3 0x14ba118c3b10461) (w 0x1340934ae988fe 0x2bb6034839a95d7 0x2bbe0d38315078d 0x97a578c27305ad)))) (q (q (q (w 0xe52579c1eb03de 0x12645434395805e 0x2afe04a8abe950f 0x7c20f9c02d03e5) (w 0xb40fa41f1805a 0x106e017841a83eb 0x106220bc02f082d 0xfc10a4419805e)) (q (w 0x6f604a81bc842b 0xb5a0fbc02d03ed 0xf407e42d7812e 0x84e01f821281fb) (w 0x6ea07dc03d01f5 0xec02841bb812a 0x13e01d804e80a3 0x6e20dfc095037d))) (q (q (w 0x25c16c41b9812a 0xb4e04b82d285b3 0x37216ac09705a9 0xac06d40dd8056) (w 0x36601580d881b7 0x13ca278c09909e1 0x26427744f38132 0x10e6020843889df)) (q (w 0x10ea21bc041086d 0x1a7c50a443b8082 0x2a8e04c8aa2942b 0x2b72578c09715e1) (w 0x8c0604add84ea 0x12e010804a8183 0x137226dc09109b5 0x8402344dd8122))))) (q (q (q (q (w 0x1260108048808f 0x103226cc09109b1 0xe4219440d804e 0x10c601c84308867) (w 0x83a106c0370419 0xd407b420f806e 0x79e01281e681ef 0x30a15dc08f0575)) (q (w 0x2340d540c38046 0x6a604681a88357 0x3d215ec08f0579 0x183c4d640f5806a) (w 0x27c618a89f095eb 0x255249bc037126d 0x1af40044955806a 0x2635f80088d7b))) (q (q (w 0x15a35fc6d700ad 0x1b6c02b46d58daa 0x1b5e371807280af 0x19c2039c6e500e5) (w 0x1ddc33846db8eea 0x1b963b586708dc7 0x19c23b5c76f0ce1 0x1db438846718ee6)) (q (w 0x1c663b687188e23 0x1baa372c76d0dc9 0x1dc438446eb8ee2 0x1c6e3b8871a8e13) (w 0x1d4a3a3c7710e8d 0x1dc43b547538ee2 0x1b263b486c88ed7 0x1bca376c7690dd9)))) (q (q (q (w 0x1da438546f38ed2 0x1af63b486bc8e17 0x1c92365c7630d95 0x1d8c3a747258ec6) (w 0x263b180088e9f 0x1b5a35fc7630d7d 0x1d6436646d78ec6 0x1d063ac87408d9b)) (q (w 0x1bc2039c75900e5 0x1cbc36746f18e5e 0x1c3e397870e8d9f 0x15a394c72f0e51) (w 0xf400e40578e5e 0x1fe03f801c807b 0x72397c7790039 0xec00e40318062))) (q (q (w 0xfe01f801c8077 0x72020c0410039 0x1f400e407b80f6 0x1d663e0801c80fb) (w 0x723b1c7c30039 0x1f4c00e47698fc6 0x1dbe3e3801c8edb 0x723b8c7eb0039)) (q (w 0x1f2c00e47738f8a 0x1dde3ec801c8eeb 0x723bcc7ef0039 0x1f9c00e47c18fee) (w 0x1f163fd801c8f87 0x723e3c7cf0039 0x1f7400e47cb8fae 0x1f4e3f0801c8f9f))))))) (q (q (q (q (q (q (w 0x21a00ec7f30039 0x4c04340118022 0x5600a80868027 0x12a043c77d010d) (w 0xcc023404b8066 0x1260198048808f 0x11a025c08b0095 0x22c02440478116)) (q (w 0x14601480508093 0x2bc2027c029009d 0xb456e477d8532 0x1cbe00f872e8faf) (w 0xea018c77b0061 0x1e043ac403b8052 0x1d8e3c187628eb3 0x1da2043c783010d))) (q (q (w 0x1e4c3b647698f4a 0x1dbe3c3876e8edb 0x1dca3b8c7ad0ee1 0x1e2c3ba47738f0a) (w 0x1dde3cc87768eeb 0x1f023bcc7b10ef1 0x1ea43e147838f72 0x1ef63de87c48f4b)) (q (w 0x1f2a3e0c78f0f8d 0x1e743e747c38f2e 0x1f1e3d087d28f8b 0x167a00ec7b50039) (w 0xc244a147cb83c2 0x9e42e947cf873e 0x12041fb47d38b96 0xe7c18483c48fb3)))) (q (q (q (w 0x11e420b85028613 0xa040f847dd8902 0x33c3f0c2f105de 0x172c3e9860a8fc7) (w 0x1fae033814a8fcf 0x1f9a3f1c0170fc5 0x17323f7c3f30826 0x19a445447f384e6)) (q (w 0x224a3fdc6670fef 0x3f256ec84701d2 0x19342e54af18326 0xac1784af78c8a) (w 0x177c48c4af9805a 0x177c2ce4afb8bca 0x2bfe0c7814a95fb 0x2c06333866511fd))) (q (q (w 0x3ea260c4c10875 0x199445740fb8326 0x1f4c12e4b038cd2 0x2c1604284bd0ba6) (w 0x742583cac30b95 0x6ea584c2a50552 0x63c0a64b0b8312 0x2c3e2ef8898961b)) (q (w 0x2c46188830f1071 0x2c4442b83231079 0x2c4e07485149623 0x197258ac6650ef1) (w 0x23ca58bc44f08aa 0x3a444c4b198cca 0x2c6e3328511109a 0x2c7626a84cf12b1))))) (q (q (q (q (w 0x173a58fc25b156d 0xc644394b21849a 0xc5c42a4b2390b6 0x13ea591cb23063e) (w 0x102c27c4b258a72 0x1afc3824b278a8e 0xe2c4a04b298352 0x1f2a595c6810d0a)) (q (w 0x5540994b2d8bc6 0x1da2099c1750142 0x207c00a80110026 0x244046858a82ab) (w 0x2cbe24a89d0903f 0x30a598c6ed0da9 0xc4c1e24b338dd2 0xae43204b358572))) (q (q (w 0x14ec2688584966f 0x2ce6264858489a3 0x24d259dc35105c5 0xb9259ec20103fa) (w 0x78c519c5a11466 0x20943f48958967f 0x17cc02b875c9683 0x152c2a389569687)) (q (w 0x2d1e0538afe968b 0x1a025a4c4bd150d 0x142a556c685155a 0x25d42508535168e) (w 0x18ea1c4c38b0712 0x11221c5c5e709aa 0x4401f4045808a 0x2fc171403f802a)))) (q (q (q (w 0xf1a5a3c35912eb 0x2d361a88b4b833e 0x16925a7c2510b99 0xffc27c4b518812) (w 0x2d4e05b84fa87ff 0x27445a283ff0d7a 0x2d5636e86e11266 0x27445a2840b09fd)) (q (w 0x88227fc6dd1266 0x2bba5abc291052a 0x1241114b5986a2 0x2d760f189d696b7) (w 0xffa0e7c1cf04b9 0x1b8435e89d1168a 0x1ae25afc6dd1266 0x1ae25b0c9d107fe))) (q (q (w 0x102c20189d1016a 0x24cc5a284fb09f2 0xd3c3424b638dba 0x1a141c48aac96cb) (w 0x2d8449943898d02 0x12cc2874b618dba 0x28ae18c8a2a96cf 0x14425b4c47909dd)) (q (w 0x2cc40614b6b813a 0x26e64dc878c9663 0x1dba5b6c0130f05 0x15844994b6f8026) (w 0x108c2234b718302 0x28409a44cd899a 0x152429e40a182f6 0x54009877482f7)))))) (q (q (q (q (q (w 0x112229ec8030022 0x69c1e34b73880a 0x3340b74b7586ae 0x2de62f887ca96ef) (w 0x3621acc35913b9 0x161a4eec165014e 0x1c125bdc58b091a 0x14d20d4c1a90dae)) (q (w 0x176c31d4705831e 0x56c2c544d389a6 0x16125bec4d7145a 0x2fc27d4b7f89aa) (w 0x17325c1c54b1703 0x1bb40614b8584ee 0x1c16382852e970f 0x162a59ac3511669))) (q (q (w 0x2c725c4c81f0352 0x2b42854b8b8122 0x6940af8586971b 0x2e4620f850e971f) (w 0x2e4e26a84930c75 0x2e562c281790b19 0x17a45cbc6c90da9 0x109c2214b998bce)) (q (w 0x2e761ad8a2a9737 0x105a5cfc9dd0a15 0x2e8e1f98ba18932 0x2e9618e81a70791) (w 0x2e9e14882950449 0xf825d4c54109f1 0x15c3a84bab869e 0xe401a8512975b)))) (q (q (q (w 0x25404c8598975f 0x2ece20284429763 0x2ed6048808f0c81 0xe425dbc1e31495) (w 0x17944344bb9850a 0x71c13282469777 0x2efe3558684977b 0xf8a5e0c2cf0cbd)) (q (w 0xfe42814bc3859e 0x4c00a803c978b 0x2be05782e2978f 0xbf25e4c41f0a25) (w 0x24ca5e5c2fb0526 0x13ea5e6c4b10302 0xc9c4d54bcf8a92 0xe44ab8bcc97a3))) (q (q (w 0x25360ee894c97a7 0x208c00980110f49 0x19a40e088aa97ab 0x24c60e0893097af) (w 0xbec5e583a70db9 0xd940d083ca97b3 0x2f165e2859c97b7 0xd1c1a582a30bb1)) (q (w 0xd3413b839a97bb 0x2d941714bdf868e 0x2f862ea8a3096cb 0x78c5f1c36105c1) (w 0x2c4e2b08b1297cb 0x1b021f8c3f10875 0x50429a4be7884e 0xe04250806a97d3))))) (q (q (q (q (w 0x1aa5f5c68106fe 0x24d25f6c38d071e 0x182249ac42d085e 0xbba5f7c06700ca) (w 0x7942cf4bf181aa 0x17c41b1867c97e7 0x6260c481bc97eb 0x725fbc4bd0a69)) (q (w 0x100c4a74bf98bca 0x77405f8bfb8816 0x13e45fecb5303ca 0x300633287b097ff) (w 0x1e4a601c66f0ed1 0x19a43de4c058cde 0xc2615c8308980f 0x482604c2030441))) (q (q (w 0x21a605c0df0332 0x199c3b44c0d8ae6 0x3400787bd181f 0x2a0c3e24c118016) (w 0x3c006800b0a92 0x305612c85cc9827 0x1a1253fc1e514fd 0x13dc2ce4c178d5e)) (q (w 0xacc4d7863c9833 0x30760ed86bc9837 0x307e32083c10b19 0x30860b0815d09f5) (w 0xf1c0ad815709f5 0x123427c4c239842 0x26bc3204c258916 0x5641e24c278566)))) (q (q (q (w 0xc6c4e241598792 0x2d361d18b4c9853 0x2c35186650f79 0x1db2615c00f001a) (w 0x199433687bd1596 0x30ac007800d0016 0x189c03180610c0e 0x2b2e043862b0f62)) (q (w 0xc041838af90f15 0xb41c382f29857 0xddc1a24c2d8056 0x1ef43b68c2f8762) (w 0x3400586650cda 0xa9431687b1001e 0x3460747b19596 0xd32565c00b001e))) (q (q (w 0x303e0a385330b92 0x15dc618c1470a61 0x19a43b68acb1867 0x30d6007800d0016) (w 0x3c03185c30909 0x30dc3828c02986f 0x1a0434283770f26 0x2c0418c350f7a)) (q (w 0x24d2601c00d001e 0x1a2c6014c398752 0x1cac1b547b18f62 0x80c2d64c038d7e) (w 0xc94193876f0ee6 0xb461582f10ee2 0xac007800d0016 0x1a8c60387929877))))))))) (q (q (q (q (q (q (q (q (w 0x3c006800b0762 0xd3c2ea867c980f 0x144261ec3450b9a 0x24fc5654c3f81e2) (w 0x3c3de8c35010e 0x30f412c800b001a 0x1db460986650ef2 0x1ea43de8c070cd2)) (q (w 0x2c00786a90d46 0xf440904acb801a 0x1e1c3c2832b046e 0xbe417d820301d2) (w 0x3f46158771042a 0xecc1da87830f42 0xb4565869d073a 0xa4007800d0016))) (q (q (w 0x1ec63d8878f0056 0x3c407789350a1d 0xbe417d820b0412 0x7c00587710f42) (w 0x1e043bd800f001a 0xddc6024acb8ab2 0x2c2ba87690d0a 0x3016351800f001a)) (q (w 0xb843c981d51871 0x1dbc342834f06ee 0x1444287832b01de 0x7c0b881ad0242) (w 0x1e043bd802b0052 0x30b43ba86a30ab2 0x1e4e006800b001e 0xce4603c1dd0391)))) (q (q (q (w 0x24d436b872d075a 0x3c407782f7085e 0x1dec00f85110a1e 0xa2461ac3bd0f02) (w 0x2bc46028793010e 0x156456587710f42 0x30b43ba878f0f62 0x1e4e006800b001e)) (q (w 0x1e3c3c98a170ee5 0x3c3d887a10ab2 0x10ca3c9c00d0016 0x30ac3dc4af18e7e) (w 0x2b2a3c9c78f0f26 0x30ec3ba8559186a 0x3c3d087711856 0x21c144800d0016))) (q (q (w 0x1e0c60885770aea 0x3c3c9878f0f62 0x11aa3c9c00b001a 0x255428843ed87da) (w 0x1ec635f872a88d7 0x1234221436d86da 0x77c4ab47b9880e 0x2b2e1ae8bd283bf)) (q (w 0x69c18180bd0209 0x1e3c07487930f2e 0x30462ad8a16980b 0x1f1a609cc130f51) (w 0x3c541879d180a 0x2712602c00b001a 0x27243ce4c2b86c2 0x1ae45e64c2d9506))))) (q (q (q (q (w 0x144c5e48a17038a 0xb8417d8bcb05fa 0x1e843cc80e9015e 0x27143e28a910a2e) (w 0x3c006801f0016 0x1a124e2c7810ef6 0x27141a78c358d42 0x1e3c1818c050f52)) (q (w 0x1ee24e2c7930f2e 0x1af449986d50846 0x1e640f28bc90d72 0xac00f85050a2e) (w 0x1e843c0877b005e 0x30e65e486b88f73 0xbf41d381c50f71 0xb8405c82fb1796))) (q (q (w 0x1e840748361015e 0x27143de8c2b0f8a 0x343c987970606 0x1ea4616800b001e) (w 0x3f23dcc78f180a 0x2c0928129030a 0x2a424e2c02b0052 0x30163dc87850a32)) (q (w 0xe7c615c3470ed9 0x3f40c582fb0322 0x3c006800b01be 0x1e3c3c987970606) (w 0xaf42f5867c985b 0x1b744ab87210aa2 0xe9c3b8897b1266 0xf1c1e586bb074a)))) (q (q (q (w 0x2fc61681230332 0xe6c1b082e305c2 0x3400f800b0f7a 0x17c0158029001e) (w 0xb6c3c0877b00c2 0x30143ce87b90f0a 0x1e4c3cb878f0606 0x1a7425c8c368bd7)) (q (w 0x15b4340852f0b22 0x109c3b844b98d42 0x143c20e845f0f32 0x3400585590b1e) (w 0x30de0178029001e 0xa94043862b04bd 0x5341a68c370d3a 0xf1c1ce86a10972))) (q (q (w 0x340058c35069e 0x1e5c181806100be 0x6bc0cc878f0f26 0x277a25cc7b90f0a) (w 0x1db24efc303073e 0x2c0cc89df0972 0x1e5c3c7800f001a 0x24d410744b98f26)) (q (w 0x1b8405b81c50e2a 0xd3c25882e305c2 0xbf4288851302e2 0x37c07e8c2d1796) (w 0x2c2f584b90246 0x1dec0158029003e 0x1e4c3cb83030f02 0x1e743c787b90f0a)))))) (q (q (q (q (q (w 0x27141968217180a 0xb6c3c987b90f0a 0x17ae0cc81228973 0x1c564ab8c2516e5) (w 0x7c17b81c51871 0x77c02349c58ef6 0x13e42218445091a 0x1e0400f83fb083e)) (q (w 0x764023871483bf 0x7c0ef86b903aa 0xb8405b87810ef6 0xb7c2d041d585c6) (w 0xd744ab840509fa 0x7563c0801f03aa 0xb820efc35f12e9 0x1b5435c835d03b2))) (q (q (w 0x3bc221840507f6 0x108c28785130952 0x75436286c90dba 0x1e643c0877b003e) (w 0x1e1425c851d03be 0xc0c602879d0f72 0xfee3c987970f1e 0x108c28784a914d1)) (q (w 0x1e043bd83fb1266 0x1e1425c851d0f32 0xfee602879d0f72 0x75220fc30313cd) (w 0x6ac38087030d92 0xfec1d28ad10792 0x14743cc81df083e 0x1e4c3cb83030972)))) (q (q (q (w 0x1e3c2bd87b90f0a 0x2c320eacc050f3a 0x9644b543fb8ada 0x19bc3bc876d091b) (w 0x2c3404387690cd6 0x2c2b885730ada 0x12e602f800f001a 0x3c00681d50f8d)) (q (w 0x2a443e241d58016 0x1c565cb80468e07 0xb8a4b5c35d1689 0xd3c615497586ba) (w 0x3400583c713be 0x1e5c3c78303001e 0x10bc3b849e78f26 0x2b445aa85610a1e))) (q (q (w 0x7c00583c504ce 0x1e043bd800f001a 0x107c0ef81d50f52 0x1e841cf82f9038a) (w 0x1e3c181835105c2 0x48a548c7930f2e 0xa41e38199185a 0x1ee43c283030056)) (q (w 0x1e5c1a8878f073e 0x18402f83350722 0x1332586c79305b6 0x1bbc36e86cb008e) (w 0x86456880c30dd2 0xbe417d83c5013a 0x6940cf82e105c6 0x2c3428d8799078e))))) (q (q (q (q (w 0xe7c1a88a910f8a 0x1dec007800d0016 0x1e4c3cb83030f02 0x7543d487b90f0a) (w 0xf1a365c78f0f42 0x279a548c35f034a 0x6640de81870306 0x279e05b80a2830f)) (q (w 0x7c171896b09f5 0x1aec170496b8f02 0x15fc5a2835d161b 0x10ca5b9c781003e) (w 0x2dcc27c83eb126e 0x1b8409b873f13ce 0x156c5b885610df2 0x7c17e85110a26))) (q (q (w 0x77c20f87810ef6 0xc0c3d081d50f52 0x30163c987970f1e 0x30ae28685af0f59) (w 0x18c430e85bf180d 0x7241ae8248980f 0x183c0ee8c2d85c2 0x1d942d58c07003a)) (q (w 0x10bc49980730e36 0x30ac2878771126a 0x7c60280ef05ee 0x107c36587810ef6) (w 0x3c006800b0f3a 0x1e5c3c783030f42 0x2a0c28f843d0f26 0x99c1e2451f83aa)))) (q (q (q (w 0x30de1ae82e1180f 0x27b621489ed041d 0x2d542b0850f126a 0x30e63c0877b003e) (w 0x1eb261dc3b70689 0x3bc61b8c390412 0x107c28f82fb05f2 0x1ea4541879d03be)) (q (w 0x1e3c18187a103aa 0x1eb228fc7930f2e 0x147c1d282f90416 0x1e3c3c987970606) (w 0x2aa460585108a3f 0x1eb601580290ac2 0x309417e8c2b0b09 0x2d545a2895703f6))) (q (q (w 0x1e043bd801f1266 0x1ea454081df083e 0x1e3c18187a103aa 0xbe2605c7930f2e) (w 0x1eb460583a503fe 0x1e7428f8217065a 0x1ee43c282db1506 0x1ea43c987970606)) (q (w 0x147e3c787a103aa 0x2f2c1e480df0bd5 0xac01483a515a2 0x1e143c987970606) (w 0x48a2f5c78f0f72 0xa417d80df030e 0x1e5c181805f0056 0x7543dc87850f26))))))) (q (q (q (q (q (q (w 0x2c345a241878f1e 0x161c1a38933069e 0x6640de81831552 0x37c17b81231856) (w 0x17c0158029003e 0x1ee43c287810ef6 0x61c1ce85eb083e 0x1ea43c783030a3e)) (q (w 0x1db43c9879703aa 0x2c007800d0d96 0x2b2c17047ad8f42 0x2dc27c89c5080a) (w 0x30145b8896b16e6 0x1eb417e85110a26 0x1e043bd801f03be 0xc0c28f81870bd6))) (q (q (w 0x7543d4878f0f42 0x1c0c36587930f2e 0x147c005800f001a 0x75626b8640830f) (w 0x10163b980e90f8d 0xd3c1e381990246 0x34005802d05e6 0x1e5c0158029001e)) (q (w 0x37c0c3878b0f26 0x13e228fc78f05f6 0x102c2ce85eb892a 0x1e2c1808af88d97) (w 0x15c46064703830e 0x147e381851e8f5b 0x179431d84c90b21 0x19943bc8621003a)))) (q (q (q (w 0x1ef425c869d0c1a 0xac01682f306fa 0x1db41ce81870f16 0x1e3c3c98797073e) (w 0x3c006800b0a3e 0xf2c50b81aa8f73 0x1bfc3ab82b70ad2 0x24cc36e86d712ae)) (q (w 0x199c2a9855112f6 0x1e843b8867d0f3a 0x7c00585e50a12 0x1dec017800f001a) (w 0xe9c1d287030f02 0xd3c3c987970f1e 0x1e2c015802d05e6 0x1ef400e857b030e))) (q (q (w 0x343dc86a10d4a 0xbe28f800b001e 0x30f437fc3410a61 0x96429685ce8eaf) (w 0x15dc2ba8087091a 0x1de43b486210eae 0x199433385d50f6a 0x34005867d148e)) (q (w 0x1ef4609834f001e 0x1db401782f306fa 0xb428f839d073e 0xac007800d0016) (w 0x1e2c3c987970f1e 0x3a417f402f830e 0xdf4179451f8ee6 0x1d5e015802d0b9f))))) (q (q (q (q (w 0x1d123dcc40307dd 0xf2a4b5c6810baa 0x19f42c689c58c72 0x1c0c3d48c13034e) (w 0x21a541c7930f2e 0x21e315862d181e 0x182c04386ff0b99 0x1840318a830972)) (q (w 0xb41798631073a 0x1da433287790056 0x1db43ab87bd0cce 0x1e3c3c98797073e) (w 0x3c00681870f16 0x1d143ce40618016 0x1e1428e85190f32 0x291c2f280611826))) (q (q (w 0xe7c3b687570f7a 0x1e3c01781870f16 0x3400587930f2e 0x1eb434e4061801e) (w 0x109c26d40638d4a 0x69430e858d0b52 0x1cc3a589d10eca 0x2fd42f7897b0dba)) (q (w 0x7c3d48c130cfa 0xe9c1d287810ef6 0x1ef460085b90f42 0x1e2c1cf876d0eae) (w 0x1e3c3b88061030e 0x2c00687930f2e 0xfec2464087801e 0x21c35280630d3a)))) (q (q (q (w 0x1843da8c010c42 0x1d5c3de839d00be 0x1e4c3cb839f0eda 0x3c0c3878b0f1e) (w 0xbca02fc00b001a 0xb402f8061869e 0x17e0c3878b0056 0xae43c383290809)) (q (w 0xbcc1a782fb078a 0x1e2c015802d05e2 0x17c3c78703030e 0x3400587930f2e) (w 0x12a426d4063801e 0x69c50c80878b1a 0xac016806087f7 0x1e82030c1870f16))) (q (q (w 0xccc07f81ab099a 0x1c8c15e8217043a 0x27444ab86dd0e02 0x1e4c3c0877b003e) (w 0x61c3c582f100c6 0x1e12202c02b005a 0x6940d087a90a32 0x68601787930f2e)) (q (w 0x1464202819f0f51 0xa3415e82170666 0x18c01787930f2e 0xb40c3878b05e2) (w 0x6844ab87230056 0xbe20d0c781003e 0x10163c7870300be 0xf144ae81a10f89)))))) (q (q (q (q (q (w 0x1e5c381805f078e 0x2c03084050f26 0xbea25cc00f001a 0xbc419487730206) (w 0x123c224821d0f0e 0xb420284b9080e 0xf1c0c3878b0056 0x2c03083c504d6)) (q (w 0x17c3c7800f001a 0x133638187930f2e 0x160c26ec4a709b9 0x8742048449088a) (w 0xa340d082bd0f3a 0x255c3a6872300c6 0xf1413583c702b6 0x1e4c3cb805f00c2))) (q (q (w 0x133424a801f0e06 0x17c3c782f90f02 0x8645a8421d8e06 0x1c8c0d082bd0f3a) (w 0x7c25c815b12ae 0xa341e380630f02 0x1841e2821d080a 0x1c0c3c9879700be)) (q (w 0xf14133859e8343 0x1c0c3c9879700be 0x68225cc061043a 0x68610e84b913f2) (w 0xa401685b10475 0xb428d8a36843b 0x61c3c587930056 0x2ac43b7402b805e)))) (q (q (q (w 0x1ed420281f9043a 0x1841e282af00c6 0x1c0c3c9879700be 0x2c00681a10eee) (w 0x308c3cb4405801e 0x12e6381805f0f26 0x1c0c17d80ef0f8d 0x1e3c007800d0016)) (q (w 0x2cbc5b044cd80be 0x144c25881fb0dba 0x3a40cd8a1705fe 0x1e5c3c0877b003e) (w 0x17c3c787030f26 0x88c0fd86bc85ff 0x30427e859b0806 0x7c36486ed0092))) (q (q (w 0x12e417f81870ef6 0x1dbc158802b0f3a 0x6843bb84cd0f42 0xf1c20283c504d6) (w 0x1e4c3cb805f00c2 0x34005878f0e06 0x12542c241fb801e 0x1b8436a8561091e)) (q (w 0x14743d4819f03f6 0x1e7425c82ff0f0a 0x7c3b7802b0562 0x101413587810ef6) (w 0x1ddc3d084cd078a 0xbc03083c70342 0x17c007800d0016 0x7e3c987970e06))))) (q (q (q (q (w 0x9040fc83290a3d 0x1e8400f85b1043a 0xf1415781a10eee 0x1e5c014802d00c2) (w 0x1c0c0c3878b0f26 0x18c3da805f0f1e 0x2e007800d0016 0x832006c28d0789)) (q (w 0x714170400f8da6 0x36149800c803f 0xa623f86230b95 0x1a72015c54909f1) (w 0xacc5c5402d8986 0x17e33a84f8805f 0x882030c1a70209 0x1442031c2b503c2))) (q (q (w 0x143a0c3c0e70ace 0x7ee21381a18ab6 0x41210ec36705c1 0x774172429381d2) (w 0x7840eb894e856b 0x41a202c59f05ff 0x1abc595421f843e 0x8045ab85aa8973)) (q (w 0x88413589568987 0x1442266cb3d1266 0x133228fc5130962 0x101617f84050986) (w 0x25ec216846f07dd 0x102c201894c899b 0x1bfe1b0867c8da7 0x12e2381c6a10d01)))) (q (q (q (w 0x19bc3b644b98016 0x2e2c07887c68eaf 0x1cbc31d863d056e 0x13fa3b4c1530062) (w 0x1aec30b810501ca 0x35c3b987c5034e 0x74c17980ad01a2 0x1e943b8859f0c2a)) (q (w 0xc43ac872f0d42 0xc341c7868502a6 0x743b189410baa 0x1dee00587830bea) (w 0xc8417780d10ee5 0x1da45ec47818602 0x133c15982b713a2 0x1dec31d863d0716))) (q (q (w 0x1a843e187a50f82 0x1d6439786850d46 0xe3c0a985d50062 0x17d400e87631282) (w 0x1a8c3e187810016 0x1d8c4a0838f0d0a 0xb823b4c00b0f06 0x5a41f1477b860e)) (q (w 0x1e16351899e8f03 0x52a3c3c27504b9 0x9f416b478b82ce 0x1e4e24c84828f1f) (w 0x3623cbc51b0245 0x169c5c947998a36 0x2f2c28982fd17a6 0x3a405c8a1705f6)))))))) (q (q (q (q (q (q (q (w 0x2ff427d479d860e 0x1ea60ec89568f43 0xbdc1048c3716c5 0x16a428985af0c2e) (w 0x107c3df80890efe 0x30b449a47ad92f6 0x13e45a982f70f42 0x1c6c3b5853914aa)) (q (w 0x297c1d2839f1266 0x29342dc87ad085a 0x16c4413882f12f6 0x107c3df80890efe) (w 0x1ed600589628f5b 0x25824a0c00b1281 0x2c035494d8016 0x1e9e00587a680d7))) (q (q (w 0x2662300c00b0c01 0x2c56149618016 0x26660058ab692c7 0x1fa020c00b0081) (w 0x2c01e407f8016 0x1ee005807a807b 0x1f24cfc00b160d 0x2c58f407d8016)) (q (w 0x2a0e0058b2a946f 0xfa1c4c00b0711 0x2c556403f8016 0x2ac60058bc6955b) (w 0x2faa55bc00b17d9 0x27ac3fe400b8016 0x1064344851b069e 0x16ac3068635125e)))) (q (q (q (w 0x8ec50a81f9105e 0x16842ea81d301c2 0xc0404b805d0b3a 0x26420e846107f2) (w 0x29824f5c8270126 0x167c2ea85cd0cba 0x16a40e987d70c1a 0x209c2d781f90476)) (q (w 0x26404b809313d6 0x1eb440349eb85b6 0xf2a3d6c3011036 0x175431a8689069e) (w 0x1b3c0eb804a94c3 0x1034398873910c6 0x38c2208a190922 0x1dfc082810b0a1a))) (q (q (w 0x2e341f581a70f7e 0x412220c3f909ea 0x1b3e28580ad13fa 0x1b3a4fec3eb0a1d) (w 0x872367c3f9034e 0xadc4ac421d83ca 0x69c50683c69587 0x250c4784a0d8642)) (q (w 0x21cc3e788709597 0x215642a887f10de 0xbec10180e91095 0x220257ccacb05f2) (w 0x5b406c4b078c1e 0x6942a58586961b 0x2cae18182f8963f 0x4c00a80110ee5))))) (q (q (q (q (w 0x2fdc2984b2f8ffa 0x17c0ef86d2967b 0xd8437f8b5305c2 0x942d2405f862e) (w 0x1ac42cc4b51804e 0x2a8444f459989da 0x1f025abc8c9116a 0x201c0098011002a)) (q (w 0x2f1e2f789f896e7 0x2fae27685170b21 0x2fb64a0838f0d09 0x1a14340838112c1) (w 0x257e12c895e97ef 0x1aa5fec6c30ecd 0xdec0354c01850a 0x302e1768c0586f2))) (q (q (w 0xbc4176816d1801 0x303612d85d09803 0x2e825ffc54917fd 0x1b145ad492f925e) (w 0x26bc49a86dd03ae 0xbe40be85ab084e 0x2d6e17e80ef01d2 0x196a5d0c37d0689)) (q (w 0x25455a4c0f85a2 0xfc42334ab5812e 0x3542834c1388ca 0x30b629781549857) (w 0x4a409380a501f9 0x30e633381548253 0xec41cc4c3d8ada 0x2544e54c4187ca)))) (q (q (q (w 0x188441549cb812e 0x26404b8a3c9887 0x311610a823a947b 0x30b2623c1490a69) (w 0x552616c5590ab6 0x15242a188230ada 0x312603b807500f2 0x136a625c74d09b5)) (q (w 0x31360ab8bad975a 0x1dc03a80791879 0x313e1b082e2987b 0xb82628c0c90a49) (w 0x5241a54c5386d2 0x1a241a783c498ab 0xf1262bc5d50c6a 0x2a42984c5984d6))) (q (q (w 0x317604d876298b7 0x288a62fc9c50b15 0x26404a85970ab2 0x147453b4a239036) (w 0x165c2ac8bb11446 0x209c40d8099012a 0x3186240852e94ef 0x18ea631c6a114ed)) (q (w 0xbca632c4a9096a 0x318c52c4c6781b6 0x15a6373856894b3 0x2f2c4b7851f0302) (w 0xc8440380e9142e 0x2964354880f1066 0x1ff42bd87bf0112 0x12d45b346e79036)))))) (q (q (q (q (q (w 0x1b9e3738a22896b 0x26404a8c490b2d 0x298a511cc63106e 0x1b9c5d88a598a3a) (w 0x37c0914a239446 0x294427d8513015a 0x1b9a528c0950126 0x29444134a5994b2)) (q (w 0x206c27c83f914b2 0x14745374a518dce 0x294404c8c490b26 0x1b9c352882f012a) (w 0x1b9e5118c63106e 0x288e2f682b70c79 0xb8a528c2b31585 0x1b043fe4a59971a))) (q (q (w 0x201c2c984270a32 0x26404a868d104e 0x206c53b86e7102e 0x29be3af89d094c7) (w 0x2b417180d51005 0x2b0e0ad83c694ef 0x204c28b8c3d0b25 0x264373881714c6)) (q (w 0x1b9e6318837012a 0x972531c5f50d01 0x1dc02d87630292 0x5c12d814a96cf) (w 0x2d9e03a805916ce 0x7c25c6c5e913a1 0x123c2c64bb18396 0x1cdc3934c3d892a)))) (q (q (q (w 0x31261938bf08e6f 0x1a22504ca090b3d 0x2b42834c63870e 0x31ae249836c98d3) (w 0x18f2636ca4f0a15 0x2ff430f4c6f8bae 0x31ce3df808918e3 0x140a63ac1c50b3d)) (q (w 0xfd46164a0f941e 0x1e440d843b0a1e 0x1b9c411807700ea 0x148422f4c2d883a) (w 0x20ac2e5839518ef 0x26404985d50bae 0x31da63cc6e701fe 0x31ee2ce8c7787f2))) (q (q (w 0x3fc04c809318f2 0x2f450086e7185a 0x73c11d4a01902e 0x173434487ff06fa) (w 0x20ac2ea81d3008a 0x1d144ad84d70812 0x16c40985b313aa 0x18c404b809300ee)) (q (w 0x201a022c6e71046 0x202c5068c79873e 0x1a24351837d101e 0x1b9c41185d50d02) (w 0x2804401804518f6 0x3fc04c8093185a 0x204a022c8170dce 0x24c3a2859d18ee))))) (q (q (q (q (w 0x107440b80ff0132 0x280641386e70b52 0x2f4c31c854b0b19 0x317c0068a0d0796) (w 0x1a8c1a7880f034e 0x17542f486810d12 0x205c044877f1402 0x18341c585a90b56)) (q (w 0x1b9c4118827008a 0x1bcc17b80f6808b 0x2f4c370893513e2 0x3457784b10302) (w 0x7c40781a718be 0x1a041a786a3015e 0x1dfc2ea85e90d12 0x16a42d587bf0112))) (q (q (w 0x1b9c41188270716 0x3ac4f882ba81ef 0x1b743948057041a 0x1cc439c871110c6) (w 0x135c267828d081a 0x18f463a81e507d6 0x28c42cf859d0c76 0x16ac2d4838b01ee)) (q (w 0x209c3df80890efe 0x11427a86e71046 0x203c3518b6481ef 0x142c056881b0d9e) (w 0x1d429e86e71046 0x1bce1fc807900ee 0x1672220c4411035 0x2982379c0450de6)))) (q (q (q (w 0x1a04351880f034e 0x14f407b86f30baa 0x208c03b807500f2 0x110441140f78dce) (w 0x1b3c40d44418dce 0x69c530859d0de7 0x27c602286e71046 0x11062cf84410b39)) (q (w 0xdf41e38c791015 0x11042ea8689069e 0x203c0d389f10b52 0x209c02280f70f0a) (w 0x203a022c6e71046 0x20cc022832114fa 0x3de10685ae808b 0x19f4405834f1395))) (q (q (w 0x1bcc40b44418cd2 0xc8437388230a92 0x27440bf8bd893e3 0x201c60d8b8b09aa) (w 0x291c2c68c6506ca 0xc8435d89f11432 0x1efc044877f034e 0x20dc2f2859d132a)) (q (w 0x20cc3738823008a 0x11062f2844093e3 0x3a4082857f142d 0x1b9c411881b100e) (w 0x205c28580ad0aff 0x203c51084410a92 0x1b9c411883313e2 0x20dc2f2859d07f2))))))) (q (q (q (q (q (w 0x28842bf4441808a 0x152440b850b015a 0x16741fc86e71046 0x20cc02288370bca) (w 0x14f43ce88068aff 0x1d43bf8079064a 0x1b9c411808900ee 0x109c36088068f3b)) (q (w 0x1e742da84611026 0x264049881b185a 0x209c41983f90c62 0x25404b83b107ba) (w 0x19a41a7826d1016 0x16744ca857f0cfa 0x1acc02288370bca 0x11437386310882))) (q (q (w 0x1cac1fd836a808b 0x2ec4ab86bf0e9a 0x9b433484fb1392 0x167c2ce867d0816) (w 0x114044877f0e8a 0xdae37388230a92 0xfea05dc0bb09f5 0x2ec4ab874d12ba)) (q (w 0x17bc51e86a7101e 0x2243bf836b0be2 0x208c2a48045105e 0x27021b5c8170dce) (w 0x26404b86610c42 0xdae1b5883687f7 0x1d14220c5d513ed 0x205c022882f06d6)))) (q (q (q (w 0x42c3c289f48aff 0x75c10d880313f6 0x1ffc2d78a310f96 0x119c22f85b1083a) (w 0x167407083f90806 0x15fc40984410b3e 0x20ac2f080990126 0x209c4198a21142a)) (q (w 0x205c022882f06d6 0x283a0ebc6e71046 0x1a042ea859d07f2 0x1144178a150d3e) (w 0x1c8c15e421b83ae 0xf1c1e58957051e 0xf2c14782bc86d7 0x2e41b54441878e))) (q (q (w 0x2243bf81e306c2 0xc842f785f1034e 0x20dc41986e71046 0x16721b5c0450436) (w 0x206c0eb836b0d9e 0x1b9c41188070616 0x1b742178b1286d7 0xa3c1d3872108cf)) (q (w 0x85c1e383cb0882 0xbc41798333069e 0x1aec056836b1006 0x201c18580e9020a) (w 0x2241de81a71036 0x3fc37388230f7e 0xdae0e98045104e 0x110652083711395))))) (q (q (w 0x203c022882f0d4e 0x15fe10d883706d6 0x218c4e5834f015d 0x2e433489d11016) (w 0x204c18d8bc707fa 0x7743ff85b11066 0x15fc29e81e303ca 0x1a9c51e83fb0b3a)) (q (w 0x1dfc03c836b101e 0x1efc044807700ea 0x86c41b8045105e 0x20dc51e859e86d7) (w 0x168419086f287f7 0x20cc3738823101e 0x11441783fb0d4e 0x1160eb821b06d6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372529668),(5,9445872484759595606160),(6,292766964886396967),(7,12628761323979081256974991411682344964),(8,927837191354343568),(9,927837191689978000),(10,927848737300267152),(14,1080970574069645424),(15,270246767524896803),(20,1085497268340744399),(21,68725986992196),(22,1153043564290695358),(23,18777313034759424133576833969275584516),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,7600842276523591581840),(32,109414427410578),(34,1187865),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,92369178460297),(40,109961364504713),(43,15089778950057228369924),(47,2535600809754395955412047551840260),(48,3578961115063435575316),(49,292764765124894758),(53,112161730035856),(57,14942214005766452543494),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,831929559901820997195992203296),(80,1270064574820999191),(87,270246767524782099),(92,562980743303897113),(93,50583239368729),(96,10182836931263069331474),(97,10182981046451145187346),(108,810733705035423890),(109,954848893111279762),(110,954862087519248530),(112,128657424261157),(121,1582161660512826952449269436645382),(122,10256777031044749778962),(123,88859848086236092325756962),(125,14966522007),(126,10604437650),(148,7969822190145497145480),(153,1270046982970499095),(170,981897980142665818),(172,292768064398032925),(189,981901275388715101),(195,50033617788953),(196,1008928924963709084),(208,53332421566534),(212,1582186419313723367543556622385158),(213,10625756950164884652056),(220,864779649745649816),(221,1008894837821505688),(222,1008911880453079196),(223,1008911880453079192),(224,15033917536),(231,837765199746654375),(234,508967237542551600),(239,382841706212925469),(243,10773132750418941878306),(248,94569275629730),(249,98967322140834),(250,98967590576290),(251,98967590600869),(253,463924094040727625),(262,10846928735012546469922),(263,10847144907794660253730),(265,11678318759),(266,11678310562),(270,68723235266605),(271,16926769440191959347150868),(280,954869236425367636),(329,3209985700643312181268),(339,927846537807249552),(346,30789882634260),(349,11215908654132681343016),(350,11216124826914795126824),(361,864788446912544936),(362,1080961229026328744),(363,1080969475564880044),(364,1080969475564880040),(383,1541626550355567458638367574507524),(386,391847256133115929),(388,4169256927623446454313),(414,9999974485),(428,265743167897444377),(438,2515206977083842388215272709423108),(452,77380587494242993550344336),(453,62129789739085),(457,1135012671898730676),(458,14228742341),(502,12175256455500821782597),(504,13826056389),(511,50583239761987),(514,1148594558451811162241908863297452767048679428),(518,11953868503918762827842),(523,112163609419970),(524,116561924366530),(525,116561924391109),(527,391848905400557599),(536,12027664488512367419458),(537,12027736546106405347394),(538,8191340768108928786603),(539,13423403202),(540,13826064583),(541,13826056386),(544,1153027619626819709),(563,64635800623417374229290706573256163334),(565,2089320948200522271119745751318532),(582,129205167055002),(602,7449796687),(604,1139539913442074768),(608,14966907074),(609,463901551099191332),(614,817072466263005420091039318083),(616,436900847008981065),(617,508967238213673033),(620,12396644407632502292552),(621,12396716465226540220488),(622,12396716473473078755399),(631,1008921229322191048),(632,1080978823360118984),(633,1080987069898670284),(639,132043682994921191422674445203847115751428),(655,5839118358),(657,77379554490085115948499137),(670,927840490963058740),(690,56630956449871),(692,237713202851774099552966148102),(716,8892344072204908503200),(721,15905357860),(726,391843957598109721),(743,1139513522209980564),(748,1067481766225600674),(752,7181344845),(757,59929088598084),(768,139104395731088),(769,138554573168874),(770,9777125665127778091014),(799,1067415241476407344),(824,1801508027783397434),(854,3187019),(858,16039862310),(859,959367887847719065),(860,14499438098204019703812),(861,292764765124861984),(862,14647012050793696116740),(863,14794631044877875544068),(865,15089787958356128956422),(868,3252489),(869,696397),(870,3318025),(872,3210026235240592629785),(873,1724175668055445663579429754945540),(874,14610163604140780027908),(875,14794640053176776130566),(876,14942204997467551956996),(877,1819522426292879418),(878,14351918195407746891782),(879,508967238280945737),(880,14610172612439680614406),(881,1837536824802361402),(882,1751968431882321978),(883,1843345),(885,3219733),(886,3252501),(888,3350805),(891,3186971),(892,3219739),(895,563009333223759925),(897,16980476129),(898,14698496159),(900,3219749),(901,3252517),(903,3350821),(904,3186983),(906,188180185631259202587132502020),(908,3186987),(909,3219755),(914,3285297),(916,3350833),(919,106663500726277),(921,3219781),(922,3252549),(923,2662705),(925,3187015),(927,3252551),(928,3318087),(930,7248453705),(931,3219787),(935,3285329),(937,3219805),(939,873800593164091483),(940,106663500726289),(941,72844901930781155104465056),(943,3187055),(945,106663500726417),(948,76473302905768810835624082),(949,1769982830391803962),(950,873800593164091450),(951,873790697559441448),(952,106663500726374),(953,873787398353469464),(954,873797294629208116),(955,900826588974825544),(956,1053948976305422442),(957,544968543952085028),(958,131954281685163),(960,77378373754336014173970581),(961,106663500726392),(962,16980123829),(963,837765199679496354),(965,851282594758877330),(967,1080969476370210990),(969,981897982089142466),(971,64382716206256697879199880),(972,65592084932391524614971538),(976,227806659448066174745609027588),(978,1008912980031717472),(979,1067464723593920656),(980,973043842424403098267788902404),(982,317179225356922733021904988807172475854901),(984,11695578040494670872580),(986,9335119983614021296272),(988,46734210809923),(990,1135013769598091388),(992,106663500726326),(993,873803891698974784),(994,954869784503271508),(995,106663500726358),(997,7248125993),(999,463906499706937385),(1001,130857655943341),(1003,12080996517),(1004,1058466322244468931),(1006,8670956121723435049160),(1008,828761848514101396),(1009,959367887847751827),(1010,1062978719374139562),(1011,9298240007917838893258),(1013,923340188796805266),(1015,76171182144862936817508547),(1017,1071986469458288813),(1019,119859250700378),(1021,14631256189),(1039,6510329873),(1066,864793395117490228),(1073,14351864145614343290884),(1170,864790092622274615),(1171,105565196853305),(1172,864794493554991161),(1173,864757652734263349),(1174,972894630655205529),(1175,8781713157804047007941),(1176,15033172059),(1177,14462598659850004201478),(1178,17115575191167699038926681480905146372),(1179,2089281327771555914135819929124868),(1180,1062978719374237898),(1181,869299194237984922),(1182,14698537162),(1183,15772377295),(1184,1139541013624488080),(1185,463904850238169129),(1186,508966138030923824),(1187,1067457577909444781),(1188,1351788),(1189,104466155388989),(1190,8781708628913437245584),(1191,1541626551262151142884897198227460),(1192,62129588461606),(1193,1541621601013594069809542570573828),(1194,2089303614319446410256819423412228),(1195,14499483139698522718212),(1196,1582216129875072045039775274549252),(1197,5704851492),(1198,6174711881),(1199,129758144192687),(1200,1139543212781961360),(1201,1085497818096042128),(1202,1153060602559537209),(1203,60480052191273),(1204,12064521930267762491398),(1205,140754467594313),(1206,139104261865660),(1207,391847256200241177),(1208,122060489056403),(1209,131406539481295),(1210,292764765661798420),(1211,130306826412186),(1212,56631224819782),(1213,6912925775),(1214,3758530565),(1215,12080054277),(1216,5),(1217,60480052387913),(1218,77380144655277889508679840),(1219,106115422920858),(1220,696325),(1221,68725986992133),(1222,1058467972921286810),(1223,9445818463006959984816),(1224,1139515171880214682),(1225,77380144655278989020307616),(1226,8389533732),(1227,118761551667401),(1228,8781708629464334024848),(1229,13355565159),(1230,56630687899686),(1231,8892402629445491589264),(1232,139104060137653),(1233,1058450378654703789),(1234,508960089911664648),(1235,508960090515644448),(1236,279808000149081972489715122208),(1237,869297544769216676),(1238,60480052453449),(1239,61026653888559),(1240,131399223705648),(1241,436899747497435168),(1242,70124486727690471777525896),(1243,1736709),(1244,8120606725),(1245,1139516820946329748),(1246,68010047216050380687458440),(1247,9445818460806728720560),(1249,9445872496305608679618),(1250,34156176159148650839605280),(1251,56631157776457),(1252,50583239565337),(1254,959370086870974617),(1255,46734143561769),(1256,14315015698961427202052),(1257,47833655304200),(1258,62129588314185),(1259,544971292999589924),(1260,436900846270685209),(1261,46733808017433),(1262,98966449619093),(1263,292766415063523360),(1264,79722713653301),(1265,391847256200241183),(1266,3578961115065449054239),(1267,382835107129638931),(1268,132042519879907102740454599140095184388100),(1269,42041541423052744066468423796575969333),(1270,138849662660683214131357996978021152636932),(1271,292764765661667348),(1273,7584178244),(1275,16980517100),(1276,7248388169),(1278,51682885541955),(1279,139104396083388),(1281,7248453709),(1282,292766415130648598),(1283,56629546901545),(1284,16980082724),(1285,16980082756),(1287,128657156243601),(1288,436899747497435216),(1289,508967238280683561),(1290,139104396075153),(1291,51682885427225),(1292,436900847075991577),(1293,30789882683412),(1294,4169256925423215099912),(1295,4563836969),(1297,563012083210788909),(1298,16912957585),(1299,60480052191267),(1300,436900847075696661),(1301,66524480446505),(1302,508960090515800137),(1303,1941572),(1304,7248191529),(1305,972894621258915876),(1306,959372286162698389),(1307,8781708629464333967504),(1308,959370086870974611),(1309,62129588461638),(1310,1153054005489803373),(1311,463901551636062230),(1312,12483436669),(1313,84672328654871),(1314,129758144487626),(1315,68727060791356),(1316,8389533764),(1317,7584178212),(1318,128657424261233),(1319,1613932),(1320,18776927656597554358921924727409786884),(1321,1351748),(1322,53332421566486),(1323,9334881243347290644535),(1324,959374476796428341),(1325,6789122479187260792853),(1326,56630687899670),(1327,17115575208504905251154860534378053636),(1329,140754468872427),(1330,4169428084752130842692),(1331,19042647941986087101210644),(1332,46734613487686),(1333,508960089911664710),(1334,68727060734025),(1335,13540252447865626034180),(1336,68727060938832),(1337,508966136890007593),(1338,1067415239463018537),(1339,7859002108066604220472),(1340,7583670308),(1341,4169428084752130941001),(1343,35737886433325),(1344,292764765661798441),(1345,1153060608599924880),(1346,9335137999112042094736),(1347,128656686538949),(1348,12483125350),(1349,116560715669588),(1350,927837191354318968),(1351,15704178747),(1352,3578961118364051087389),(1353,9445818460806795616425),(1354,102266661855284),(1355,128655344173108),(1356,981894675970039877),(1357,981894677178040405),(1358,128657491050555),(1359,14630608950),(1360,292766415130648614),(1361,1067476271016558792),(1362,923343489412317364),(1363,51682885640271),(1364,53332153065504),(1365,463922444504735766),(1366,1153060607727722640),(1367,131957302050973),(1368,7600842271575050961040),(1369,140754468479163),(1370,7121298999197774028945),(1371,1139522868595826832),(1372,7969898772228406386757),(1373,108307264643142),(1374,138554170310740),(1375,123156108107928),(1376,119860995530836),(1377,3431387165774643134493),(1378,1004407183126257823),(1379,128657088274516),(1380,77378373754336014710841499),(1381,387343656572870697),(1382,1058450378654703779),(1383,129207516225741),(1384,30790016966703),(1385,8302034751047589240992),(1386,65289410679062857581273236),(1387,71939757236704607144108230),(1388,60755311598650549368701076),(1389,70125667467947571359850649),(1390,981868287690989591),(1391,140750239948895),(1392,986399381887869099),(1393,1139514067401703472),(1394,1071986469458632909),(1395,132506923524301),(1396,129207516225743),(1397,65289410679062857581273238),(1398,9298082356639026282652),(1399,3578961118364319522841),(1400,14647174204573161676866),(1401,8633891473697612832933),(1402,508965588677877833),(1403,1157557611157856458),(1404,684581231979323433),(1405,131957099831405),(1406,8389484612),(1407,1004404981955256466),(1408,15705260157),(1409,15704998013),(1410,8781708647607618191522),(1411,8633886936558853742644),(1412,131403384914083),(1413,1008928922883293336),(1414,851279295821291666),(1415,128651249950774),(1416,92369178271801),(1418,1053948976305422461),(1419,72846562344929316084162736),(1420,15704498262),(1421,1053925884077785175),(1422,18777313034753681551403172248500092932),(1423,436900846606229533),(1424,8781713157803979694253),(1425,864790095776915513),(1426,53332421550100),(1427,6510256205),(1428,1541621599501957116888347532460036),(1429,292768064330965030),(1430,7181017129),(1431,927837191354384408),(1432,1703910586891928834940339568640004),(1433,14315051718962084749330),(1434,4169256928722958065705),(1435,508967236401635369),(1436,114905475432540),(1437,292766415130632212),(1438,14698537114),(1439,972894621258915881),(1440,252563344871812350326308306948),(1441,2515296122368746694291070814126084),(1442,118780540864369113610452996),(1443,382838407678042141),(1444,128657827389637),(1445,3578961118364319547423),(1446,3578961116714783645727),(1447,1071986469458256035),(1448,884741),(1449,50583239565331),(1450,1081701851094536381957766235719026983231864836),(1451,9298023806540972490790),(1452,3578961118364252413977),(1453,140210792108084561404427785351983341289476),(1454,544971292999589929),(1455,1081701851094394400135758054752536393450307588),(1456,1025949988098067842281918759070915489685356548),(1457,16118613646840965749856204609550336004),(1458,1153060596586291220),(1459,8670956109625988178065),(1460,71032657030107717078442184),(1461,51682885148691),(1462,62266837830567208183529592),(1463,510089935508051612032952303656),(1464,970574310756137012088499470342),(1465,113261375897654),(1466,37782510824075525962006553),(1467,7859159740101682217107),(1468,8388976681),(1469,53332622811168),(1470,508960090515644445),(1471,508960090515800141),(1472,50583239565341),(1473,53332018634781),(1474,1071986469458387117),(1475,14647093112288856678418),(1476,16118796193488830916512264412522020870),(1477,2292152470062705267505270049783812),(1478,117269973957713831009583108),(1479,436900845263757333),(1480,51682885574723),(1481,508967237542584389),(1482,53332488618015),(1483,9777116656828877504516),(1484,9777283325749218115588),(1485,463918595744276548),(1486,563016477834649641),(1487,959374484850303128),(1488,1139515171880214698),(1489,13624737989),(1490,3578961118363514118169),(1491,499930348118155272),(1492,50033483948100),(1493,9445602264933326913597),(1494,2271830445472209030954462866440196),(1495,712711),(1496,94569275646117),(1497,382849953959583814),(1498,7584202769),(1499,62129588052009),(1500,8744621485983115149468),(1501,1080956277935153192),(1502,1342130966160039973),(1503,139104395993276),(1504,77380144857966262831554733),(1505,77380144655278989490102432),(1506,14497259628),(1507,8389238857),(1508,47833655304214),(1509,30790016950294),(1510,118478235523397875182731270),(1511,68725986992148),(1512,869297544567750809),(1514,8265069193209423577184),(1515,15033409632),(1516,963140927015837300539846164486),(1517,4611978783192714027033),(1518,8744810636617775857818),(1519,76169411041232688092774554),(1520,15905234985),(1521,562985691307745316),(1522,562985691307745321),(1523,463918595274367001),(1524,120410080764061),(1525,9445818456959444754633),(1526,9445872506752915120272),(1527,138554371817629),(1528,959370087072440473),(1529,7248191533),(1530,68725651284013),(1531,1153060609002528912),(1532,8855310942778535420013),(1533,1724175665335251888982071854546948),(1534,13540261456164526620678),(1535,2535541386515709355094152174419972),(1536,8744675526429528850576),(1537,1541621604640814286542195166150660),(1538,918838240383246480),(1539,2398355985748245979173),(1540,3800281511003091705892),(1541,7527113856371033145488),(1542,1062978718233223331),(1543,77380144857966264442167465),(1544,436899197472923673),(1545,8560262142083779338376),(1546,1071986469458370735),(1547,139103321989308),(1548,59379869720597),(1549,4169450585156001128495),(1550,119988322769652000655196164),(1551,34156213124709237045862463),(1552,5704753181),(1553,382841706615603229),(1554,5704917069),(1555,4169324484366434754607),(1556,544982288182976537),(1557,118761551470745),(1558,1630353),(1559,139101174456490),(1560,122060489056415),(1561,14698373279),(1562,16980385980),(1563,292768064398073901),(1564,981897980142665853),(1565,103366643802282),(1566,59929893904416),(1567,51682885427231),(1568,42540407510239411852214801802470883484),(1569,132507191353450),(1570,70124191575281692797321352),(1571,120410080764051),(1572,959372836119945369),(1573,14462751801482010001480),(1574,18610835009308336381578962550992797700),(1575,562985691307745300),(1576,8265118743252429873299),(1577,562980743303954461),(1578,986391685037899923),(1579,76468727554745440043253816),(1580,4021682976133348786221),(1581,122060488761491),(1582,106663500718099),(1583,279807395686172165174993551392),(1584,129207516225731),(1585,139104060186805),(1586,62129655504975),(1587,64080005230588764028600466),(1588,14497259541),(1589,20605244888168064547345541649697734660),(1590,14295400556),(1591,62129789820976),(1592,274854729019061305799199555590),(1593,43827656615652311932715038),(1594,7248076835)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ba0ebc5e51461 0x205a10dc5e5147a 0x16743a283f9141e 0xdae50a86810baa) (w 0xfe40708c2d08bd 0x1a042ea859d0b3e 0x264049836b1026 0x252435b40e1942a)) (q (w 0x175402287fd0652 0xdae4b588170d02 0xfee1fc8a770a15 0xdac29e89e10b3a) (w 0x1d403c896b102e 0x175402287fd00ee 0x20cc342834f0d02 0x1e14539880e86d7))) (q (q (w 0xdac3ff8a311006 0x20bc26b86810baa 0xdae373882301c2 0x2b522bfc309100d) (w 0x1ade194851b01aa 0x2b6406f8a05100d 0x25402287fd0652 0x7e455088068d83)) (q (w 0x24c36082eb046e 0x1ff4194880b012e 0x15fc3ff8965008a 0x203c1a7837d1016) (w 0x38441787850d0a 0x55462d80fc8aff 0x206c2888a550ab2 0x1ff404a8ad901be)))) (q (q (q (w 0x1d43738823008a 0x14f2360c07900ee 0x1e403b807516ca 0x14f44f086c1015a) (w 0x1e403b80750afe 0x27840568b648d83 0x1e403b80750a7a 0x1bce36c86da8d9f)) (q (w 0x25d427d85470a72 0x1b9c41180890efe 0x1b4c2cf472b83be 0x1dfc05b8c1909f2) (w 0x1caa3cec7bf0112 0x16e43ce82e306a2 0x16c02e85d50c0e 0x14e4372496583be))) (q (q (w 0x175c2f389d109f2 0x79405b879d0da6 0xe443bd82e3066a 0x77c4b28687069e) (w 0x22402d80590efe 0x20bc40786730f7e 0x2784373882301c2 0x1e403b80750a7a)) (q (w 0x259628d850681c3 0x201c36780e1102e 0x1143fe86c10656 0x2f8434040e18afe) (w 0x15fc29e80e10ffe 0x204c03c807700ea 0x28c2070c83306d6 0x31041f3436b8436))))) (q (q (q (q (w 0x25c04a805b00b2 0xcac1b587fe8aff 0x20dc02287fd0afe 0x1e403b80750a7a) (w 0x147c5ec880686d7 0x1bbc061809d1036 0x153c4e886bf05c6 0x1bfc0f285490a9a)) (q (w 0xdac40783610b3e 0x1dfc03c853d13c2 0x1efc044807700ea 0x208c41b821b008a) (w 0x2f3c40b436b8dce 0x37c09080ad01aa 0x8dc0fc880705fa 0x254049859f03a6))) (q (q (w 0x1b9c411821b012e 0x86e02287fd0652 0x86e10d830d100d 0x12cc2bfcb5b1035) (w 0x209c10185ab0b5e 0x1efc044877f100e 0x86c3ff831f0d83 0x2243bf857e8437)) (q (w 0x80c2d584b30f7e 0x209c2bfc2030b5e 0x110410d880e8d9f 0x20cc070883706d6) (w 0xca44a4824081c3 0x1143fe80970126 0x86c36787fe8437 0x20cc18683611006)))) (q (q (q (w 0x86e07086a7101e 0x15242ce83fb102d 0x208c186821b0cfa 0x203c02287fd0dce) (w 0x201c41980e10d4e 0x177c621865c8437 0x86c04c80970baa 0xdae12d85cc8437)) (q (w 0x8dc33282151056 0x15fc0e987ff0652 0x201c18688270b3e 0x1ff404b809300ee) (w 0x86c322864d008a 0x203c41986691016 0x30a1fdc0e10d4e 0x1bbc240825b18ba))) (q (q (w 0x55435f8af70b9a 0x15342a7882b05c6 0x1bfc33286670a92 0x14f418b8361043a) (w 0x1d43bf807907f6 0x1b9c411808900ee 0x86c322864d008a 0x203c41986691016)) (q (w 0x1ffa1fdc0e10d4e 0x2b452144419462 0x201c1a3839d05f6 0x120412d8b670ec6) (w 0x19a417181551016 0xe6c18b83610cce 0x16c02c80790a7a 0x203c419807700ea)))))) (q (q (q (q (q (w 0x19342e68af70d4e 0x19141fd85df1056 0x38441788370436 0x205c06a850a80b3) (w 0x1143fe867512ba 0x1934497881300b2 0x38410d864515ee 0x20bc1fd85df1056)) (q (w 0x20bc10d85b1106e 0x1b043ff4059906e 0x1643ff421b80b2 0x1a9c407821b063e) (w 0x1660708833105e 0xc9c52083b11569 0x1acc41b80450ffa 0x38437380590c62))) (q (q (w 0xb8c04e80c28437 0x7e4403830705fa 0x1afc3ff86ef046e 0x153c0e981e303ca) (w 0x19f42cf85490a9a 0x28941d883dd069e 0x25404980890efe 0x20cc0228823012e)) (q (w 0x18c435988370bca 0x14f407086e700b2 0x1e403b80750436 0xfec195844087f7) (w 0x1794359821b0a7a 0x1e441b80590c62 0x1ff4373807700ea 0x2f1202cc0e1008a)))) (q (q (q (w 0x86e02c86890baa 0x1143fe811d18d9 0x1a242ea821b07f7 0x1814023421b80b2) (w 0x166c22184490846 0x107c26b8c2707f6 0x141c28d881b1026 0x86c1a7877b14ee)) (q (w 0x1b9c41187bf0112 0x1a7c41780450ffa 0x85c1808833101e 0x16435182db065a) (w 0x1eb44f5421b81c2 0x203c33986e71046 0xfee07080590d46 0x11c1fd89a51025))) (q (q (w 0x179c2f489570d8e 0x29342dc872b0f3a 0x19cc02280890efe 0xcb410b869f105e) (w 0x77c373882305b6 0x164351880f0602 0x2e64023444181c2 0x102426b84490e8a)) (q (w 0x20bc02280890efe 0x208c07080590d3e 0x10ac2d4457f8dce 0x82430a86bd0857) (w 0x48c06f82fd17b2 0x1b544e880ad016e 0x175c2f385e90e56 0x25404980890efe))))) (q (q (q (q (w 0x19cc02287fd0f7e 0x203c0ef869f105e 0x181607080590d46 0xfe4307899b08bd) (w 0x18143ce859d0e56 0x11042bf8813104e 0x85c10d881703be 0x26404982db065a)) (q (w 0x203c34f882f0ce6 0xc0407080590d46 0x1ec41b74099866a 0xf140ac80630437) (w 0x2243bf83a503fe 0x1a7c41782b90ce6 0x38402c86a3101e 0x1b14024822480c7))) (q (q (w 0x18c63986dd0406 0x16e425584d513ca 0x181c321863d128a 0x1ffc34482b90baa) (w 0x264401832906fa 0x1efc044805b00ba 0x1143fe86e71046 0x1a8c407869f105e)) (q (w 0xcd418080e100b2 0x2c7453a405d900e 0xd4c1aa89e50d12 0xc2415c81ff069e) (w 0x208c3df80890efe 0x201c180880f0dce 0x205c28d85b280c7 0x16434f80450ffa)))) (q (q (q (w 0x15fc409409981c2 0x2b4091809907f6 0x74c17181a50476 0x14f44eb835113be) (w 0x37c03187ff0652 0xe7c17c82fb03f2 0xc0402e880b100e 0x24c03b807500f2)) (q (w 0x1b9c4118097012a 0x1a7c41780450ffa 0x38402c86a3101e 0xbac504405d9066) (w 0x4840e989d71006 0xbec0fc80df046e 0x2540498a5705f2 0x17402287fd012e))) (q (q (w 0x1a8c4078833061a 0x2822031c0e100b2 0xb94401809986fa 0xbec06f8121015a) (w 0xc3402287fd012a 0x164351880f1066 0x74c031880b01c2 0x24c04b805d046e)) (q (w 0x74c04c805882b3 0x1f5c4a5877a844b 0x5641ce82250a7a 0x1d403c823703a6) (w 0x20cc04b809300ee 0x25e031880b00ba 0xd7c1df8b1d15c5 0x2b44ba82e3069e))))))) (q (q (q (q (q (q (w 0x1dfc17e80df0242 0x1efc04a80930112 0x1143fe86e71046 0xc3402e869f105e) (w 0xe9404b81f91066 0x164351880f074e 0x894176408981c2 0x164044880306fa)) (q (w 0xbe4031880b00ba 0x20cc186809703f2 0x38402c86a3101e 0x29cc2c184fa80c7) (w 0x2b406a85d5102e 0x1143fe82ef0d12 0xf24373882300ba 0x1ffc15c83c5069e))) (q (q (w 0xc3434f882f00c6 0x164351880f1066 0x296c172408981c2 0x22429e81e305f6) (w 0x24c03b807500f2 0x17402287fd012a 0x1a8c4078833061a 0x18c3ff80e100b2)) (q (w 0x8841018826808b 0xae4419830d03c6 0x1a7c41780630ffe 0x38402c86a3101e) (w 0x1de0e681f080eb 0x200c1be8ba105da 0xe741cf880b00ea 0x203c02d8063008a)))) (q (q (q (w 0x17407080590d46 0xca41784045900e 0x2f8a02dc0d500b3 0x67c4f4405d862e) (w 0x1d618182e080c7 0x4c01f407986c2 0x22602282a6807f 0x4c00880150f85)) (q (w 0x19a44524093808a 0x4400a8770812b 0x1e1a04bc0450026 0xa840e740e1839a) (w 0x73e01c8bcc82b3 0x2a02112c4c51609 0x1eac5a042a78626 0x6a604681a88627))) (q (q (w 0x1b4a196c0391269 0x9417f436f804a 0xbfe0118bfe804b 0xfee022816500d5) (w 0xfa220c5e317e5 0x1316154803f808a 0x9022bfc04d047d 0x74c4ca4605809a)) (q (w 0x119424e84188d83 0x1ef2362c43b08c6 0x11400980150022 0x1b4e33589048d9f) (w 0x14ba373c66f1209 0x125c279472b872a 0x1dfe2978763896e 0x5ec470854311f5))))) (q (q (q (q (w 0x220c583887e8f0f 0x1140088ab08f3b 0x1ec633389008f5b 0x1efe185839f16e9) (w 0x22c23fec6691141 0x200e33487ff8bca 0x2162403c1e310b1 0x2812405c8b103ae)) (q (w 0x1994440480f8606 0x205e14083449027 0x163c0da89630cbd 0x9cc169458f808a) (w 0x208e02685209037 0x1b72413c45d08c2 0x19f2415c9d11836 0xf12417c3651586))) (q (q (w 0x221a419c363056e 0x8240f348378cd2 0x20dc438492f8406 0x25ae3368880926b) (w 0x79c10687110e0d 0x266e267863a92eb 0x21c24d2c97b14bd 0x13411b49c18cde)) (q (w 0x278633588809397 0xd2a2bfc5b10afd 0x63429849e98282 0x28a4f8c19513d7) (w 0x255c35c80b5025a 0x1ac09d853093eb 0x97a4fdc04508f2 0x1a02500c01b08fa)))) (q (q (q (w 0x972504c04517da 0xc3452f4a0d8546 0x25ec50ac39f141f 0x289634b85ca9443) (w 0x4c00880150ed9 0xcf41784a3d808a 0x172c152825c867b 0x543b44a418ba2)) (q (w 0x2b12521c0450022 0x545b74a4d832a 0x11d42974a57808a 0x173252dc04500d6) (w 0x2eb2530c0451282 0xbba53ac585171e 0x301253bc0d1064e 0x15dc5464a7d808a))) (q (q (w 0x2db2540c0450aea 0xbca546c045002a 0xc540574ab18506 0x2ad614081f4862b) (w 0x7942cf827105c1 0x1ed602287b49587 0x25324a0c0451281 0x114035494d808a)) (q (w 0x146022805080d7 0x1e9a027c045009d 0x11430047a7808a 0x258602289608c03) (w 0x258a542c0451509 0x1144cc4963808a 0x5602280149333 0x4a008c0450021)))))) (q (q (q (q (q (w 0x1144cf4013808a 0x28de0228a36933f 0xe22541c0451505 0x1145564389808a) (w 0x2ade0228ab6955b 0x12e2005c0450015 0x1145fb44b9808a 0x2b8e0228bec958b)) (q (w 0x300257bc0451815 0x3244b24045808a 0x188c3128010960b 0x2c1e12783448c47) (w 0x2504128868b0b99 0x2ab4041852f150e 0x34c0a8814b15fe 0xfec58284110eea))) (q (q (w 0x146c28184150a0e 0x2c4e1368c0682a3 0x234a58ec27118b1 0x238c432884b0d6e) (w 0x1aac5624b4190fe 0xbb451a82f296cb 0x2db634f8ac496cf 0x23b25b7c66b11e5)) (q (w 0xdfc0354b758cce 0xdcc0354b998702 0xee40a64bad86ea 0x229a5e2c3450696) (w 0x6641e34bcd8cde 0x95e12b8012979f 0x1a042ffc5ff156d 0xae45d24bd38d0a)))) (q (q (q (w 0x284629c8a1097c3 0x2f8e336866b1151 0x2fb642683211185 0x2fde19083111115) (w 0x2fdc420830d1079 0x268e1bf89a297ff 0x14bc0a0847900d5 0xe0c0354c018a62)) (q (w 0x19341434c05870a 0x30945d94c078caa 0x15be2b789fa9767 0xb524fdc1f105e9) (w 0x199446a4c0b84f6 0xb5a613c8db1833 0x9ee11f823d04f6 0x111622284dd0891))) (q (q (w 0x5400880130f8d 0x30b62408a4089bb 0x2efa620c70b0da9 0x1b525dfc6810bfe) (w 0xd841e34c438e7e 0x316e24085ca98b3 0x11825e9c69f17a5 0x55c0d44c5d872a)) (q (w 0x6940d3871498e7 0x118424b83f68e2b 0x2a1c29a4c77881e 0x5f44b44c79967a) (w 0xbf417c89af0862 0x80c2d584b316b6 0x80430d85aa92d3 0x161c0bf810896b7))))) (q (q (q (q (w 0xeac4994109833a 0x150c47e419d8752 0x2a407e43a9922e 0x29f44f44c7b8316) (w 0x1ac23c899e93d3 0x31f649b82f8933f 0x248a63fc6690ed9 0x320e48d8c818cca)) (q (w 0x321644189f31101 0x7a4143822b03a1 0x10541a1814100d6 0x16d42d9872b167a) (w 0xcfc59e422b8aea 0x204c443422b8456 0x32265cc8688990f 0x23ca645c6651221))) (q (q (w 0x246a646c8f513e6 0xca406d4c8f8cca 0x2472648c2ed05e6 0x109c46b4c939496) (w 0x2bd448b48d79226 0x221a64ac8f9123a 0x248264bc86d143e 0x24f264ac8db192a)) (q (w 0x7b457b4c99872a 0x141c51a812913ba 0x326e03583b1037a 0x326c64ec6a50b21) (w 0x105c22a84590b62 0x15d449e8471096e 0x2cf40a080830036 0x219a115cc990456)))) (q (q (q (w 0x168457e888103c6 0x326e0a585349933 0x5c00d841900ce 0x327e1158083072a) (w 0x213a650c9c711e5 0x276e473888313b6 0x245c651c60f12cd 0x248448e886d113e)) (q (w 0x84e10981d0994b 0x21e44408af510e9 0x27cc48e487590fe 0x32a657d859c994f) (w 0x329e6548ca71241 0x742654c4550a0d 0x52c59e4cab83d6 0x6c00b841700ce))) (q (q (w 0x52a656c0830456 0x2cf42838caf82ca 0x32b422a8083002e 0x326a115c22b193e) (w 0x6342994b3d802e 0x2cf659e8c9b832a 0x2c0c45a866d1239 0xe540338b3c993f)) (q (w 0x173259ec01b0832 0x2142656c2ab0546 0x32c647b889d142e 0x9540448a5303a1) (w 0x2482659c1950026 0x2bee57d891d0bae 0xfe41ca8cb30a5d 0x4a59ecb3d0456)))))))) (q (q (q (q (q (q (q (w 0x742659c3b70772 0x32a420b4cb584aa 0x31e40a58caf00ce 0x20459e801b002e) (w 0x8ac4f88013195a 0x27c41db8012967b 0xe5a115cb3d0456 0x106a1cbc06700d2)) (q (w 0x32ba20dc451093a 0x1a4c3404b3d814e 0x32de1ca8c9f0a5e 0x5400887eb0831) (w 0x249449547eb8a6a 0x227418188c69257 0xedc65b492b9256 0x32ee57e87789973))) (q (q (w 0x24f400a80110d9e 0x32f61ca8c9b07f2 0x32f265fc0110039 0x244265cccb90456) (w 0x1a22650c8d51942 0xe5465c8535067e 0x12742774cb7996e 0xca41774cb988a2)) (q (w 0x22bc4f988b0997b 0x105c1cb8cbc9983 0x330e33488b0872f 0x22cc662c6691245) (w 0x201e4038870998f 0x11545d186930a5d 0x31e43408b3d0a0e 0x32de65b89f1193e)))) (q (q (q (w 0x332654383f300fd 0x54665cb150d9d 0x1a244f883b7127a 0x31e40a48cc9067e) (w 0x231219fccb70456 0x22ec45b88c115ea 0x333660282f2996f 0x2b2e4488acb10bd)) (q (w 0x333e00884bd188d 0x33464b88cc90a5d 0x1faa155c2ab0b95 0x89429747eb872a) (w 0xe5464d82ab0fd6 0xaae656833e844b 0x14c45d18b3d1951 0x2f0404947eb8a5e))) (q (q (w 0x35c3b9806b174a 0x1dbc0f1853d1856 0x7432f85b1055e 0x442d0859d0bca) (w 0x1b3a3b9c01517aa 0x24fc5d2ca3d0cd2 0xaac19f89f11937 0x1a0434987ea99a7)) (q (w 0x8ac11289f119a6 0x2b842e84225867e 0x2b86112833f072a 0x300412986970b99) (w 0x141a112c33f044a 0x1dce367839d0ee6 0x1dca669ca490039 0x11e45d184550d02))))) (q (q (q (q (w 0x15d42b685cb1972 0x8ac1fc86930d36 0x27c411282ab067e 0x13e4475422595c2) (w 0x4c0088cba8457 0xbba155c6cf002a 0x19a451e433f980a 0x1dce33488b28d37)) (q (w 0x227c48b894310d9 0xd6c1ab887293e3 0x335627c88a495c3 0x250a43ac8751105) (w 0x13e43e24cd7861e 0x94c31085cc99b3 0x15d43158ad699b7 0x227c182885295af))) (q (q (w 0x105a66ec8f9110e 0x94c2e844178b62 0xedc2ba801499bf 0x338e332891899c3) (w 0x27cc4724ce59242 0x33a627c88e719cf 0x23e2675c69f193d 0x20c543499d933a)) (q (w 0x27c2676c52f0fd6 0x227c464830f073e 0x27c645a892310da 0xaaa677c0110295) (w 0x197a678c5750aee 0x27dc64f4cf38592 0x33de0f1888699eb 0x168267ccba30a5d)))) (q (q (q (w 0x2c3c2ce4cfb900e 0x11542288590961f 0x14bc676839499fb 0x63e0c78b3c99db) (w 0x23e448b89c711b5 0x229c4e388ac99ff 0x340e3348d019146 0x33e42ac8d0599fe)) (q (w 0x342659e82f29a0f 0x29c685cb4f00f5 0x343629887eb07f6 0x1a3432f82991035) (w 0x11e41ca85071a1a 0x33d431085cb0b9a 0x341c2d8845108aa 0x1734009825c9037))) (q (q (w 0x2f0432f85770592 0x114440d86a70d3a 0x1884112893f1a0e 0x2b84515481b99ea) (w 0x295c51e8a8d0a7a 0x63c29a4ae18022 0x33403e418f8a5e 0x1b3a683c06b04ba)) (q (w 0x342c0354d0f95c2 0x1732685c13b028a 0xe542e54d1184ae 0xe4413b8a609a27) (w 0x10542838ab702da 0x180434486451a26 0x16dc22a881b14c6 0x188c2e5481b99ea)))))) (q (q (q (q (q (w 0x33e429a870515fe 0x105c2d880670932 0x227a311ccf51036 0x206e429851101d2) (w 0xbca67ac4bf150d 0x293a119c2ef0466 0x2d3c0354d1395f6 0x345e31185b49a2b)) (q (w 0x16742d585e51225 0x34642d589169a33 0x1ec0f481d103f2 0xfec053860d0b92) (w 0xfe428387eb1a1a 0x16cc22a872b082a 0x14c42978d170c46 0x19a44564d0d993e))) (q (q (w 0x1ea68cc5ab1a2f 0x9342e64d1b828a 0x200c33e4d1d8c5a 0x49419581bc9007) (w 0x7a40e84d1f8f2e 0x2bfc00b8a409a43 0xe5403380690a6a 0x4c6694d238832)) (q (w 0x344403e4cd38d9e 0x334669862d1a4b 0x334e0088cd29a4f 0x742694c3f91a3a) (w 0x34a40354d2b8422 0x10541fc85071a4e 0x2b5c68685771a46 0x16cc22a844b08a2)))) (q (q (q (w 0x1f2225c623193e 0x20f2311c24d1a56 0x1742686c3070636 0x241a693c5cb054a) (w 0x19b448d4d298a92 0x34b634686809a57 0x1f82697c44b19da 0x69c62f47e18666)) (q (w 0x22ec50b884098bf 0x34ce1cf88b89a63 0x348e1ca8d230a5d 0x1faa052c0a50079) (w 0x112c69186810d1a 0xc041714d239a5e 0x62c4ee8151024e 0x2adc2bb85310306))) (q (q (w 0x11e4344834f08b2 0x141c0568083150e 0x1c141ca8ba308aa 0x22ca093c44b1a46) (w 0x57c27c41519a56 0x34cc447444b89fa 0x23141cf889a9a47 0x310662081e69a5f)) (q (w 0x34ce2d0859d0bd2 0x1a7269ac39f0675 0x34de5438cf50aea 0xf7c1f1832b157d) (w 0x2916522852e9a73 0x34ee477854911b9 0x208269ec6691155 0x1f412e4d3f903e))))) (q (q (q (q (w 0x33326a0c065027e 0x5b43c04d438196 0x1b3c01587c48f03 0x225a6a2c01317aa) (w 0x225a5cdc88d1736 0x2b2a6a3c88d138e 0x229c44888bb073e 0x352e2138a069a93)) (q (w 0x2e6a564c1671591 0x223444a889109ae 0x3536310869c9737 0x225c44c8af51121) (w 0x1aa6a7c88d1136 0x3546008813f1a3a 0x126454386211a15 0x15dc04187050a62))) (q (q (w 0x355633488a69aa7 0x18ea6abc13b00d5 0x2252135c64104d6 0x34d645588bf1a6a) (w 0x22ac6acc66d1211 0x23c450b884a9ab7 0x14419782369abb 0x109421089369abf)) (q (w 0x9f41cc4421813a 0x24e623f89388733 0x14ca6b0c0d30a0d 0x2292299c1930316) (w 0x358e45a88ab0a92 0xbb2054c0a90079 0x23926b2cc05064a 0x359e48e89090056)))) (q (q (q (w 0x30aa0adc15b0795 0x1ec5d24d698a32 0x243c53288da9ad7 0x35b648b88f91242) (w 0x245a6b7c4f91171 0x34ec47c4d299a52 0x35c633488ea9a77 0x35ce460839f112d)) (q (w 0x202e334880b10e1 0x31e454380831679 0x2cd44454d75831e 0x141a6bbc89b10ae) (w 0x287c42c4d79831e 0x267e310899e9af7 0x319a64ec56d1939 0x332a633c37117a2))) (q (q (w 0x35fe0a38d7d8026 0x14ba65accb50025 0x360e1ca8d818ada 0x1f403f807b19a5) (w 0x36146068d129b0b 0x26841ca8c4707f2 0x1ec6a24d87824e 0x197a6a2c07d00fe)) (q (w 0x32d414d8d898d1a 0x16840e980130c52 0x106c49e8d530a5e 0x311c6c18d871a8a) (w 0x49c1ca83f91342 0x2c2414d865e8837 0x23926a2c013196a 0xba411b4d838a92))))))) (q (q (q (q (q (q (w 0x95410882c7068a 0x1aa6c3c1eb0026 0x10546c28a7d160e 0x1ef26c5c3f90b66) (w 0xd1412782531976 0x361a65dca7d00d6 0x16dc3828d8b127a 0x32ec24c841500a2)) (q (w 0x30ac28380d7019e 0x106c1fc82251342 0x267c3bc4051824e 0x1a402887bd15fa) (w 0x8941fc8d8b1976 0x33c06b81271342 0x3602028c41b0a0e 0x32ee02884551746))) (q (q (w 0x294c2db80590a49 0x294e1b88c4880b3 0x11542808cbb00b1 0x14620d83f900a2) (w 0x2c1a02cc25b0699 0x224220dc06b06e6 0x2c6447c4b079a8e 0x32ee35885229633)) (q (w 0x21b46c0ca31110d 0x33de67b886c9b0f 0x1dba113c2270559 0x213250fc775143e) (w 0x78c3bd4d8b9852 0x246c44088671132 0x16742ef8cf69b1b 0xdfc3444d8f8b42)))) (q (q (q (w 0x364e0938c011b23 0x14c424c814100d5 0x2141094d958a5e 0x14bc6ca8a87049e) (w 0x1a3465c8d449b2f 0x354c6cb85750ada 0x27cc00e4d45824e 0x2d24623877907f2)) (q (w 0x27dc6784d5399a2 0x311c6a9807d07f2 0x354e0938cd11692 0x93c1a2837f194d) (w 0x21326cbc3f91b2a 0x276c6738c2913e6 0x31ec64281231962 0x1ac0de841501ba))) (q (q (w 0xd3c689837f185e 0x15b40098255068a 0x11646cb85590aea 0x8941fc85b308aa) (w 0x51c6a9801700a2 0x3760938c790282 0x365412788171a89 0x33ca22cc127044a)) (q (w 0x363240bc6290d4e 0xd3c4edcc970cca 0xfe46788255068a 0x144112845913ee) (w 0x116606e81271aa6 0x95410882c70559 0x2e8c49e80130c52 0x51c06e84590b62))))) (q (q (q (q (w 0x354c093822518f2 0x116664c8c9681bb 0x4a617c2110559 0xa0450f8a371612) (w 0x8941fc834512e2 0x14c40a3852f08fe 0x3740938c0104a6 0x257c6694c9780a2)) (q (w 0x11fc64b8417028e 0x14bc2988d930932 0x257e06e812707f2 0x15dc0a4848d199d) (w 0x14d41a085d0992f 0x339e29683469963 0x49c11286210b96 0x287a679c95f01ba))) (q (q (w 0x16250fc3f9192e 0x287a606cc0d0a5a 0x3744af8c0d00a2 0x32c2028c225024e) (w 0x33cc02884170932 0x257a028c12701ba 0x105e112812719ce 0x172c34886871b09)) (q (w 0x30341fc8417188e 0x89409380dd12be 0x325c6c2441780a2 0x32c424c8b99181a) (w 0x257c028841707f2 0x14606e8127044a 0x1c1449c8d270029 0xc34187885a81bb)))) (q (q (q (w 0x92c1138286824f 0x1ac1618d88882f 0x2bf465044998c52 0xfe424c840f19fe) (w 0x15d400a8cb90ab2 0x50406e856d0e0a 0x344c02883f30a6a 0x126602883f301ba)) (q (w 0xafc3438691082d 0x16d4207806b06fe 0x15d400a8b6d0b66 0x50424c8705044a) (w 0x89602883f30a6a 0xfcc11280dd193d 0x1e2c344441780a2 0x89420b85350e0a))) (q (q (w 0x89602883f30032 0xa1c60386570b2d 0x12663c58d08882f 0x1441f982250a5d) (w 0x22044e788e480a3 0x2422112c8d510ce 0x32dc46147059b06 0x273e33288c292bf)) (q (w 0x24821a4cbad0691 0x8446904a1f9986 0x236c4d68916981b 0x9f41564cb191f2) (w 0x32e627c88e4996f 0x339e42e8203111d 0x335266cc01319b1 0x1aa66ac22b0cd2)))))) (q (q (q (q (q (w 0x9f41f24bc39786 0x18a434e4cf387c2 0x540a385369a13 0x351618f89429a27) (w 0x97a6a9cbc100d5 0x97e1a3834b0546 0x1fa6c1c47b0029 0x354292447b88f6)) (q (w 0x30526c4c5030a16 0x445464d938c4a 0x165c22d85949b2f 0x16441ec85929b33) (w 0x142c3cc850287b3 0x50423a806a8f33 0xd1a6cdc5310a5e 0x51c0094d9d94fa))) (q (q (w 0x197a6cfc34d055a 0x109c47c4da18c4e 0x335c52b4da391b6 0x2a365b98097151a) (w 0x2a3223dc47b1279 0x24f61ce83b70772 0x2a3631482c90559 0x2342667cccf12e1)) (q (w 0xe6a6d2c8cb0a92 0x4449e4da78282 0x236a49ec3b9076e 0x6cc1984da59b4a) (w 0x251a198c3df07c6 0xc3c444494786e6 0x4fc2984da990b2 0x36b606b850a9b57)))) (q (q (q (w 0x1aa6d7c2bb0c81 0x146c4964dab9b56 0x36c6067850a925b 0x27726d9c47500f9) (w 0x6e26dac50b0a36 0xfb26dbc18302c6 0x1aac5df44af895e 0x36e60d2858c977f)) (q (w 0x36ee20585ef0b39 0x1c0fe84310b5d 0x36f613a807683fb 0x255c10d8b4b1265) (w 0xfe451780508437 0x370628b85029b7f 0x128a6e1c13713cd 0x1aac5314dc588f2))) (q (q (w 0xe401b85ae9b8f 0x372e2fb8dc49b93 0x36626e6c25300d5 0x2f026e7c06b036a) (w 0x13b43588dcf0bf2 0x125624a859c9b9f 0x8ae475840b0456 0x372a6e8c4db0b19)) (q (w 0x16726e5c5f700a2 0x69c61e858d0916 0xd140a08dcc9ba7 0xf8a6ebc3471bab) (w 0x189416483af0b1e 0x30146ea893a875f 0x354e4b18d528b1f 0x375623c84e90945))))) (q (q (q (q (w 0x1a226ecc969140d 0x17d46ea4ddb956e 0x377e25385a89bbb 0x16841af84931685) (w 0x28c418f82e1054e 0x37860088a56854f 0x36c42858d0b195d 0xf22657c53118c2)) (q (w 0x128a6f1c08d011e 0x17dc23c84e9082a 0x379e53e8dd69bcb 0x32a26f4c1690a0d) (w 0x2162654cdad01ae 0x16226f5c8711462 0x37b649984db033e 0x1e0a6f7c9fd0819))) (q (q (w 0x37b262dca3718b6 0x16144ab84a70e9a 0x94c0f782869be3 0x37d612985cc9be7) (w 0x37ce1bc82cd1be5 0x37de46d895d11d5 0x1e924f4c9e900d5 0x165a6fcc7c50a92)) (q (w 0x1d144754dfb82d6 0x29c1794dfd91b6 0x380633488a29bff 0x380e35881b11309) (w 0x2612224c0470891 0x18946884e058d62 0x381e3e180930c4b 0x4a616c01b1859)))) (q (q (q (w 0x14c2312c0290c4a 0x1212704c59702c6 0x11c2224e0b80fe 0x30a44ab86c70e9a) (w 0x235447284090aa6 0x17bc33d88290f5e 0x17e46f944458bbe 0x372e2758dca8bbf)) (q (w 0xc943588c0507bd 0x375a6f9cdcb05a2 0x109c2234e0d975a 0x22e048808b1032) (w 0x2fa2707cd5511f1 0x316c3c189630902 0x2342c64be9946e 0xc5c1e24e118122))) (q (q (w 0x2e643434e1386a2 0x385e18b8a589c2b 0x386619281ef046d 0x6e270dc01517a9) (w 0x36642c881830a3a 0x31e42854e1d89da 0x258454281671c3f 0x2a163428a630d02)) (q (w 0x2240da8e1900d5 0x372c6f98e051c06 0x92c1a24df385a2 0x386615183469c07) (w 0x37ee3278dfb12c1 0x1d346f6856303f9 0x255c202873b10c6 0x193456241fd93a2))))))))) (q (q (q (q (q (q (q (q (w 0x193434444059342 0x67c6e84ac58d0a 0x27444ab86dd0e9a 0x30ae28d8c2a9bdb) (w 0x1d3426d84ab1bbd 0x15342a7858b12ae 0x2962710ca19034e 0x5046484e2386c2)) (q (w 0x389e12d81d09c4b 0x155a714c30705f5 0x1d5602b85578eaa 0x11462c984511b81) (w 0x1cc5c587271b5d 0x2ee2a980ba9b5f 0x19f2084c04b0211 0x15244ca84fb05be))) (q (q (w 0x1f4c6004e2b8bca 0x38b649b82fc8fa7 0x2502717c513085a 0x38c63448cbd01a2) (w 0x11d623884750875 0x140a719c9410d11 0x94c62a4e358a36 0x21c418d883e98ab)) (q (w 0x15c2ab8b529c6f 0x16740f2840b06de 0xdbc2ce45578b3e 0x1ed43424e398b3e) (w 0x126c0c7850a9c77 0x1a041be8ab70942 0x5d40d54e3d8d0a 0x390605b836e9c7f)))) (q (q (q (w 0x1c4436e841f0419 0x18cc5ca89329c87 0x81c2d54b958c2e 0x13362668862840f) (w 0x18f21acc35913a1 0x391630b85ab051a 0x3b4075843101ed 0x18545c5813113ce)) (q (w 0x391415d863d0c86 0x1c4c391873d0dc6 0x102c201895700ae 0x7740f2859d1c72) (w 0x34c4b240eb8b3e 0x342c1a183ba81ef 0x1b8e04a88ea8263 0x1204098c1310a61))) (q (q (w 0x1a745128cad0b9a 0x391e35286210ada 0x39263278e0912c5 0x16dc17682351be5) (w 0xec46028dcf01c2 0xa465685cd1c8e 0x1a946e5869d1c92 0xbd211ac6210ada)) (q (w 0x380446d4dcb8666 0x5400887c49b9f 0x28226f9c3b91966 0xe746a24e478d3e) (w 0x1dc43e1876f0f82 0xde462a8dd70fca 0x18840348b4f04a6 0x1442db8dd500d6))))) (q (q (q (q (w 0x26923f2c99f0bbe 0xc343e38cd90806 0x1d643e187c11bf2 0x1f143b880310e5e) (w 0x333c23f84810f7a 0xe741dc85cb04b6 0x5046f389e9091a 0x18843f2806700ca)) (q (w 0x1ef23f2c2351c8e 0x1a6409849a598fe 0x442bb85308263 0x12044d28c559bfe) (w 0x347413b827518ff 0x391c01485cd0b96 0x37540358b4f0fca 0x336631080510b6e))) (q (q (w 0x172c68e827718fd 0x2d3c0f780290b9a 0x31fe4cf8e470c42 0x14c266cc7e519b2) (w 0x351631285771a16 0x156406f85111c1d 0x26946ffc5310156 0x35144d280cb1a82)) (q (w 0x19c0328c2d0b9a 0x391c31087e519b2 0x163c23c8a448fcb 0x16345ea458f8762) (w 0x1b3c00a80111bf2 0xf7c0cc81ad0766 0x333266cc32707ce 0x347413a8c5501b6)))) (q (q (q (w 0x1ac60286210b9a 0x195c2718b4f19b2 0x18846a9806b0992 0x301435382351c8e) (w 0x1f9402885b71baa 0x9746a1807c81b7 0x30b431081f10b9a 0x375406d858f00ca)) (q (w 0x36e3f280510b6e 0xed462ac5770d39 0x163e2c78c7e99b3 0x163c033893f09dd) (w 0x36c2d882d10cbe 0x1f943538cd90c4a 0xcca06dc2350c42 0x1dc02282f301a2))) (q (q (w 0x17e44b1837b13d2 0x100c6ec437b8bee 0x229442c88890b1f 0x16743348dc91012) (w 0x1f964f88d171302 0x3444d2813f1bfd 0x14d40b382f293d3 0x27a606889e90902)) (q (w 0x31fe22f893f0875 0x59c6e54d438832 0x350c240818f0a6a 0x7c44f4804f0a42) (w 0x1a64156801293d3 0x358a6a1c5310aee 0xc043f24d458cd2 0x351433e4d5385ea)))))) (q (q (q (q (q (w 0x3444a48d529b97 0x13c2908c7e9aa7 0x27c46e5834f1aa6 0xdec4f4801b0832) (w 0x193c2ea85b7087a 0x36c2fb85f912c6 0x30021bdce47046a 0x27a66f384198d32)) (q (w 0x269263fc0d11979 0x8cc065818f0902 0x8bc2e38d428197 0xbcc022818f02ca) (w 0x6c21b8ad703d6 0x37f46e5834f0196 0x17541bd85b113d2 0x17e44b1864f0ca2))) (q (q (w 0x8d431080db0bee 0x1a6429840cb9c8e 0x8ce66681650f02 0x11fc00983b31519) (w 0x2ec40f880770ba6 0x1de3108cd90466 0xc944c2816905dd 0x17dc065838500ee)) (q (w 0x193432889630bf2 0x9d45b3407781b6 0x1dc3108b850b9a 0x36e654806a8197) (w 0x2dcc0678af914ad 0x1424180839d0766 0x138c22d83e707c6 0x30141678bc10376)))) (q (q (q (w 0x19406586a719b2 0x37946e0892d01b6 0x14403b86210b6e 0x120406789a48197) (w 0x7bc5a785cb05e6 0x5a413b894c82d3 0x1ac2ef86211c8e 0x5a4034899e82d3)) (q (w 0x1dc02880cb1b5a 0x15b463f85248197 0x16dc29a852f02ce 0x36b465485071746) (w 0x1dc065896301ae 0x14c46858ae080ef 0x1a3401489f118c2 0x1a4603824d0c42))) (q (q (w 0xe4c3108b4f03e6 0x315457040cb99b6 0x34744f884810262 0x1a452280290b9a) (w 0x336c06581698c42 0x298413b89fe8197 0x32e06580650c42 0x1b3c5ea8df91671)) (q (w 0x15b464b868d0cbe 0x96c16985590aee 0x17346c985310902 0x5043108a450052) (w 0x7c603b80cb133e 0x7c434f8ddd1c29 0x21c20f8c5b700a2 0x166c33b866905c2))))) (q (q (q (q (w 0x2c8c4f887e519aa 0x38220f9c9f11a8a 0x7cc2b686a509da 0x1744504233887a) (w 0x27c4334880710e2 0x3754119806a846b 0x32c0f885b700a2 0x375a065c9f700ee)) (q (w 0x172c4cf847906ea 0x7c631083b119b6 0x2f042718d1d1749 0x8ce31086a719b2) (w 0x34ea13ac5851a79 0x23e213ac2750a22 0x2ac06f82750a22 0x15642b684c90f02))) (q (q (w 0x1a7440b82c900fa 0x1734506825d1a82 0x30b43108cd90c4a 0x180411986a7133e) (w 0x32e2db80cb03e2 0x1f0c018872f00bd 0x37e43ac87750f8a 0x325c00a86cf0467)) (q (w 0x96460085750aee 0x336c3478a370b9a 0x106212ec6210d4a 0x44119427599b6) (w 0x15b46c980150d9e 0x28dc34e85750aee 0x1dc310825d04ea 0x2da42e5423393ee)))) (q (q (q (w 0x197c34e85750ada 0x8cc35382d10762 0x8ce06585b10c42 0x269212ec6691111) (w 0x14c46858d510c4a 0xa42e584790902 0x120406e42758c42 0xb4e4e38d1681bb)) (q (w 0xb4c1bdc9c7122d 0x9d42ac8e0f05a7 0x32c2d8869f1b9e 0x13ec04a42758466) (w 0x11e424081308833 0x1a7451285cd195a 0x156416941318c42 0x16c47078dcf0262))) (q (q (w 0x27dc13a82330196 0x1a741d98ba484eb 0x1a9c66c856d131e 0xa45b442d38c42) (w 0xa6310869d144a 0xa6014857509dd 0x2b9c0148a6305a5 0x9d435382d10cbe)) (q (w 0x188406585b10466 0x1dbc5f287bc8197 0x15dc70386250eea 0x300464b80dd127e) (w 0x8ce03b8b2319b6 0x188413acdf51801 0x1dc44e387c685a7 0x189464b80dd0eee))))))) (q (q (q (q (q (q (w 0x16c416985590aee 0x8d2169c69f0466 0x1dc2d882d30d3e 0x10de59e850a846b) (w 0x934603459b9a16 0x5bc28d81be8bbf 0x1dbe09f80cd0a0a 0x19dc438877b1111)) (q (w 0x166a3e1c59f0cd2 0x188463085311b8a 0xb4c32980cb00a2 0x177c12682268b37) (w 0x33428542278caa 0x2e9403e822700d6 0x1a4c31280dd1b8a 0x16dc2cd85750aee))) (q (q (w 0x194c1698393046a 0x14403b86210d3e 0x4c609882278196 0x13bc32f82c71749) (w 0x1dbc4cf42358b6e 0xe4c06e807d02d2 0x8d42d88d0f0c4a 0x15d4573862100a2)) (q (w 0x89c09885770ada 0x253a098c0770196 0x2e440ee8b8f16d6 0xb841718ac3178e) (w 0x1f1c3de831706c2 0x1dd43d280310e5e 0x18943bb8e070eb2 0x15642bb856d192e)))) (q (q (q (w 0x16c406e893f04ea 0x89c54281310466 0x4c606580770c42 0x197a0b4c4370a61) (w 0x18842db802905a2 0x2e7452b40298d4e 0x89e0088a3d0a7a 0x8ce40b845b0a05)) (q (w 0x16c411982270d9d 0x24fc0b4856d0052 0x1804028807715ce 0x4c43538cd90196) (w 0xa609881f10c42 0x1f0c4ae82df10ed 0x37f46e784190cfa 0x10f42d881f28197))) (q (q (w 0x1fac0b440cb8196 0x7c6298813b0263 0x16c46f5866913e1 0x1dc0f885591a0a) (w 0xa44b185f50baa 0x27c42d88dfc83e3 0x1dc0658d630cd2 0x7c401485f50baa)) (q (w 0x32c2b68e488197 0x1dda065c0290c9a 0x25c26e8013138e 0xedc51b807c83e3) (w 0x16c45188a5683e7 0x12040f9853d03e2 0x14d42ac8577192e 0x175403b8c01127e))))) (q (q (q (q (w 0x32c0a086210bf2 0x326a065c02912c6 0x7c666c869d0766 0x6cc113c32b07c9) (w 0x141c22a85250b6e 0xab211ac7810a16 0x58c11785350b8e 0xb4e1ef83e30662)) (q (w 0x227c28880ef1c71 0x1fe4475888711f2 0x34fc169834f1b96 0x15d45d283b3046a) (w 0x54c2ea81f10ab2 0x6d42cb41f199b2 0xec470641b58ada 0x32c0da81f105a7))) (q (q (w 0x193c2fa89630bee 0x1dc014864d0ca2 0x69c14940298c42 0x2424426889900ef) (w 0x112c4ac40cb9186 0x178c2b185af052a 0x33fc21389ad0812 0x1fe43dd88db1bfa)) (q (w 0x23ac4bd85e1106a 0x2de471041b5922e 0x230c4848867109a 0x33aa0f8c9110f5e) (w 0x58c70e43318052 0x10662b68d990a62 0x235221bc029193d 0x121222dc8e512ba)))) (q (q (q (w 0x2ab421b459b9b06 0x26b43bb45df8662 0x4c008801509ba 0x183431480970bef) (w 0x19563368d008ca7 0x17fe4fb85ff1589 0x177c2ac86551941 0x2d7443346558052)) (q (w 0x197e33688811186 0x2d6c50d84f71bd9 0x2c7c2f0897b0bc6 0x37ac42c887119f6) (w 0x228445588a7114a 0x1e443e888ad115e 0x17fc32f8b231a7e 0x177c2ac8a850c62))) (q (q (w 0xa432a843d0b62 0x2ab22efc331086e 0x10dc2ef85ff8ada 0x82c03143318662) (w 0x226462c8bc71656 0x1ebc461890911aa 0x247444088290fda 0x23cc4bd85df9222)) (q (w 0xbdc52e46559222 0x226432a84270b5e 0x195648888f311aa 0x29742ce83fd12a9) (w 0x16bc4d686190b76 0x227c47c865f884e 0x1eec41a891711b6 0x249c32a876f8cca)))))) (q (q (q (q (q (w 0x23ca32ac6a50d3e 0x1dc42940cb8196 0x2324487889f11f2 0x1f0e06586650f4b) (w 0x19946fb47e5815a 0x230c02f88e48fd7 0x220441487ed0f5e 0x19524a7c7eb123a)) (q (w 0x22044618317043a 0x227a32ac69f123a 0x1dbc32a465f8cbe 0x247232ac69f0052) (w 0x116e22d87058e0a 0x34ec33281b5121d 0x116c4c2c7eb036b 0x1a9401486551b12))) (q (q (w 0x116e34f864d00a2 0x195646183611b19 0x28c24c7c91d1102 0x227c43689670b76) (w 0x263c3328917110e 0x1a7c22d85b10b77 0x1f94285498f8052 0x1a9434f892d1622)) (q (w 0x1f962d8864d00a2 0x1c1465c830d0b1d 0x230c47288671132 0x244441487ed0f5e) (w 0x16bc21689688b1f 0x227c436830d0406 0x20d448b88c911f2 0x1a7c33287bb0ff2)))) (q (q (q (w 0x1f942c785b1087a 0x116c21e85b1131e 0x116e34f86a50052 0x369469d866506f5) (w 0x17a1bdcca1129e 0x1ebc46188e50e0a 0x1f9648e88810fda 0xe7465085610bbd)) (q (w 0xc5c306821d0d3a 0x242446a88f3135a 0x244448e88811186 0x2a14014876f0bbf) (w 0x199467f498f88b6 0x263c4d2c5591942 0x263e22d8a850052 0x220446183611c2d))) (q (q (w 0x14bc5d1876f123a 0x2a14014898f0ada 0xa42dd476f88b6 0x1dbc2d8845b150a) (w 0x177c0da894e8b77 0x6d62dd845b0052 0x1024534857d1971 0x23544798ca1084e)) (q (w 0x177e488890911ca 0x6d61988b6d0369 0x1d145d984450ea9 0x109c0f28cb90896) (w 0x2354479895b0812 0x220441487af11ca 0x112c3aa44459222 0x37f411584090bc6))))) (q (q (q (q (w 0x19943dd883511d6 0x199446d476f8fd6 0x11145b6876f8ede 0x16dc10b81b50af6) (w 0xcc401486310a4e 0x2db43f241b58b76 0x2fc0fe44459052 0x286c4bd80b709ee)) (q (w 0x8ac201844116b6 0x243c44388f910da 0x20d448b88c911d6 0x19946c787bb0ff2) (w 0x18c422281fd9646 0x2db421e85bb0052 0x106419881b50b62 0xdea0dac45b036a))) (q (q (w 0x1564198802916da 0xdee2dd81b50ada 0x1f940f18673054d 0x22043d788c310ce) (w 0x2db40fe42a79a7e 0x18c42b68559054e 0x6d41bd843d0b62 0x6d619880290b76)) (q (w 0x1b744ab82b117b5 0x163426d874b0e9a 0x7f60d38b791ba6 0x414100850d0b5d) (w 0x142c4ab80ad1266 0x69c0fe854d0a9e 0x21345bc85630ac2 0x24b443381f117da)))) (q (q (q (w 0x36fc6c4843d0b62 0x230c48488f3123a 0x244441487ed0f5e 0x2a140da80290c62) (w 0x2b43d241f188b6 0x8066df8d8883fb 0x2c44285866503f9 0x8042d88dbf125a)) (q (w 0x7c422d8a85036a 0xd0c0f7841683e3 0x125c34e8a7d00d6 0x6e42cb864f0c8e) (w 0x14bc0a381410b6e 0x15b42988beb1ad2 0x6d422d833103e2 0xcc45b6898483e3))) (q (q (w 0x7f601481f10bbe 0xcc40148b6d0b1d 0x7f42d8843d03e2 0xa9e33288f88403) (w 0x1a741ce8c230435 0x2cb44b3897b0c1a 0x8ac44f831f16b6 0x2324475890f10da)) (q (w 0x1eec3fc8835122e 0x2db419a8665054e 0x116c0da82db0662 0x8040fe85b103e2) (w 0xd0e07889588563 0x2c7c5ad8b2d12f6 0x21b4115889f0a22 0x245c46488eb121e)))))))) (q (q (q (q (q (q (w 0x34fc15387bb0ff2 0x80415885590cca 0x10140f881fd0b62 0x29ba0fec331036a) (w 0xa5430e844b0be2 0x26b420487450b5e 0x106446a4201884e 0x24746dd897b0402)) (q (w 0x20a43d788e511e6 0x7c401486311222 0x7f422d81b5080a 0x22c40842018662) (w 0x16c43b7408b904a 0x6d420281f10a4e 0x8040fe857b0662 0x6d420c85b6836b))) (q (q (w 0x32820dac1fd08b6 0x327c1d8869d0ab2 0x16c446a89ad0c1a 0x2a1401488f31222) (w 0x327a0f8c1b50d4e 0x16a20fec6a7150a 0x10341f5897b0c3a 0x255c02b87610e72)) (q (w 0x28c462984c30bde 0x220464c831903c6 0x219c5bc87af1052 0x14b425142019222) (w 0x195c167869d01b6 0x2afc1f186510c92 0x8041b88a531276 0x16dc21e81fd0762)))) (q (q (q (w 0x13d43188dbf03e2 0x1a9c542891d11e6 0x5a206dc029036a 0x183466c869d0762) (w 0x14bc46a8ba3135a 0x23cc06d856d17d6 0x6d435380291222 0x183466c816881b7)) (q (w 0xa40fe81b483e3 0x8064ce88da83fb 0x227c5558b9112a9 0x18642d7869d0ab2) (w 0x23e44d684270c1a 0x19943dd891711b6 0x16c404581fd0762 0x36c0da86a7150a))) (q (q (w 0x2c2c08b850a852b 0xb2411a83df07c6 0x259a08bc6a70766 0x1a7444f82358c1a) (w 0x17541b88d808563 0x15dc3678233022e 0x245c43682b10aea 0x1a9c5428dbf0cca)) (q (w 0xec414a85b701b6 0x26b208bc1b503fa 0x245c46d88f903e2 0x7c63538a850cca) (w 0x189c0fec6650d9d 0xec40a3869d0c52 0x2fac2978ba303e2 0x2a1408b856d0a62))))) (q (q (q (q (w 0x36e06d81b50d4e 0x10da08bc66d114d 0x22620f8c1b50c02 0x1612119c69d046a) (w 0x8cc2ac8587189a 0x16c44bd886716f2 0x177c6dd84fb0812 0x247448487051ace)) (q (w 0x20a43d788e511e6 0x8d635386311222 0x36944e38adf1359 0x16c411887eb1a52) (w 0xa5615383b10d4e 0x199448b82b110d9 0xc3c4b442b18d4e 0x143c216889f0663))) (q (q (w 0x1eec3fc891710da 0xac42ac8d3f0cca 0xa9c14a85b7087a 0xec406d8029046a) (w 0x6d430081b503e2 0x14bc1d9859a83e3 0x13ac2728cd90d3a 0x15b43538cbb0c8e)) (q (w 0x219c2d888d4846b 0x24444798233135a 0x8ce353869d0c1a 0x8cc11a85b10561) (w 0x15b430084370762 0x36c0da802903e2 0x36e3e7889c8053 0x6d634e8621191d)))) (q (q (q (w 0x27da0f8c029198d 0x7c40a882338bea 0x11fc3e941f18052 0x365c49f8c8e846b) (w 0x7c449183b70772 0x316c64742958052 0x25c40da864d0c8a 0xa40f88923052a)) (q (w 0xedc64b8be8836b 0x123214aca810c52 0x320c6c989630282 0xa40f881b51502) (w 0x2cf2014c1f116da 0x6d6298850b031a 0x7c629e835b1479 0xac667382f9111d))) (q (q (w 0x15a21bdc47100d5 0x58c677440582fe 0x14c42cb84178306 0x10de4b8807a8833) (w 0x111631483b30d39 0x38e206dc0db1229 0x21c445288a1105e 0x116e33487ff1012)) (q (w 0x1412261cd17122d 0x163e2988517167a 0x327a2cdcc931241 0x8bc1ee45b795d2) (w 0x16ee16583dc845f 0x177e1d983b50d9d 0x103405981e70b41 0x4b438387310146)))))) (q (q (q (q (q (w 0x255449b8daf0dba 0x1fe43dd8a270416 0x10bc1c585ab106a 0x23e448785a9085a) (w 0xa0c6b289dc825b 0x140c68583fb0a36 0x14c463081310a16 0x36fc345852f08f2)) (q (w 0xa42d985b50d66 0x4c40c184508c8b 0x16cc32285170a62 0x300a228cc9f0052) (w 0x200c322c26d02ba 0x26547158dbb09f6 0x202445588a51ac6 0xef433487911162))) (q (q (w 0xa435984510c8f 0xb8419b8a5e8c93 0x193e20187a1060e 0x38a219fc325067d) (w 0x255c36e819d01e2 0xc1c5618b4713a2 0x2cf4144833f110e 0x20d43fc87bb0d9e)) (q (w 0x8bc6904651916a 0x182c03d894d0596 0x4ec0c181450b8e 0x14bc23c86511a16) (w 0x25ec44f8c610a62 0x23ac2ef88f90456 0x16dc2da8649122e 0x8be01486b308a2)))) (q (q (q (w 0x2fe22dbc26d1805 0x18f2324c0110026 0x27d42f4859f04ce 0x327c345822e8ca3) (w 0x20ac2a98802845f 0x136432182b7077e 0x283c1d386c30ea2 0x16744bd830d0806)) (q (w 0x229c4448e451b76 0x202445288a10ffe 0x19a46e487911162 0xa42d9843d0caf) (w 0x8bc354857b08a2 0x2b0c3aa474d9a2e 0x1c20184f91a66 0xc341cf8a151846))) (q (q (w 0x23e4115897b113e 0x15ec2da82170a4e 0x1fe43dd80291242 0x114447588b5106a) (w 0x245c11786a91192 0x18ac64f422b8e9a 0x11462168954845f 0x4c23a6c0830261)) (q (w 0x1d86115869d13d6 0xfac31e83bf141d 0x22844538889085e 0x16742d488b11012) (w 0x19a433b8dc91302 0x34623b7c8031a2e 0x35ac0358d2103f2 0x51409d84790b92))))) (q (q (q (q (w 0x16d463085310a5e 0x1a6c316860d0052 0x327c3a687610c5a 0x26c493845a8e9b) (w 0xa1431182f31b92 0x191c656860b0506 0x63459e84790d36 0x318449f85310a5e)) (q (w 0x327c2da869d073a 0xa43a6822b1a2e 0x191c6a2876e88b7 0xa43a6845b0c1a) (w 0x1cc4206859c88b7 0x1fe409686dd0bd2 0x24b4429412d906a 0x297c7148311110e))) (q (q (w 0x2554105812d0756 0x23e4217842d142a 0x36fc1c585ab0b52 0x20d43fc87bb087a) (w 0x227c27a8917121e 0x85c2d987610c1a 0x22d401489210b6a 0x10b41f7412d88b6)) (q (w 0x11a44648a150806 0x327c49f852f0bbe 0x1a7447c889f12f6 0x22d441a87f90f76) (w 0x1944499462391d6 0x10b44aa85110ac6 0x289c10588f9085e 0xe2c2d585a9113e)))) (q (q (q (w 0x4b447586230c1a 0x20d448b88b5121e 0x116c49087bb0ff2 0x163a096c22b0052) (w 0x14c467e8d990306 0x163e49f8c9e88b7 0x195c66c83b30d35 0x10f434e858f1a2e)) (q (w 0x8ac096845b0af6 0x345a2c7c0290b66 0x3662323c57b0cae 0x327c316869b0362) (w 0x8bc22d843d0c8e 0x16cc115812d0b1e 0x5c42b4458f8052 0x327c288862d0d9e))) (q (q (w 0x10b444f820b12aa 0x25ec2d585a9045e 0x245c311860d11f2 0x163c3dd87f9106a) (w 0x8ac096857b08b6 0x4b601485270b66 0x1f2115c8091805 0x2222117cd111aa2)) (q (w 0x14ba22dc8591812 0x2bd4457456f8ade 0x22b445888a3114e 0x20c040862e8b1f) (w 0x191e4a08d0a8c47 0x3184297813b08f2 0x98c5310262 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14794586003383372529668),(5,1153060606049755323),(6,292766964886396967),(7,12628761323979081256974991411682344964),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,270246767524896803),(18,188186834760201105790816354310),(20,16175145179),(21,68725986992196),(22,1153043564290695358),(23,18777313034759424133576833969275584516),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,113261375971486),(32,109414427410578),(34,1067465274222354596),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,11275534473),(40,129758010237125),(43,15089778950057228369924),(44,1058450378587398298),(45,959366237774971033),(46,563016478237302820),(47,2535600809754395955412047551840260),(48,3578961115063435575316),(49,16118471665027722502496899308154044420),(53,13691617436),(57,14942214005766452543494),(58,292766964819337252),(59,29319661151888348744458260),(60,562985691240636452),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,831929559901820997195992203296),(68,113262516822174),(69,1638417),(73,927847088032825408),(74,116560715817044),(75,113261375897702),(76,139100771754020),(80,1270064574820999191),(82,106663500767381),(84,106663500800151),(87,270246767524782099),(92,562980743303897113),(93,68725181227033),(96,10182836931263069331474),(97,10182981046451145187346),(101,70730425453575527052279828),(108,810733705035423890),(109,65975060226089),(110,129758144454851),(112,102266259726501),(117,6227577690312936834306428315733884538658531787455148624756740),(121,1582161660512826952449269436645382),(122,10256777031044749778962),(123,117111478526105),(125,14966522007),(126,10604437650),(132,653661660588331639428962574361),(139,12483125334),(147,864783495552507959),(148,7969822190145497145480),(150,9298208473923280388217),(152,626469599635688664952007729338),(153,1270046982970499095),(168,15704998008),(170,981897980142665818),(172,102266125508775),(173,3431387164674863005725),(180,8191340774156578275486),(189,981901275388715101),(195,50033617788953),(196,1008928924963709084),(199,120410080755861),(206,118477608298068373619736582),(208,53332421566534),(212,193137990638882247014594314246),(213,10625756950164884652056),(218,8191340774156578316474),(220,864779649745649816),(221,1008894837821505688),(222,1008911880453079196),(223,1008911880453079192),(224,15033917536),(231,14462675234789779685392),(234,508967237542551600),(235,68727060471849),(239,382841706212925469),(243,10773132750418941878306),(248,62266542709692423493099581),(249,8781708631663357321362),(250,98967590576290),(251,98967590600869),(253,463924094040727625),(254,1135020367473262699),(256,1135017065582485542),(259,60480052125731),(262,10846928735012546469922),(263,10847144907794660253730),(265,783719804926460067),(266,11678310562),(269,760190379412465274497683776122182905763226390841354403844),(270,68723235266605),(271,16926769440191959347150868),(274,8634031099580316450922),(275,77378373754329416634466457),(277,3772716372510245954504401409507332),(279,39549320105165723766838341101239386267),(280,954869236425367636),(281,16980517099),(282,8781708647058667856059),(299,1058459173606678686),(302,12483272758),(303,8633923006041897058458),(309,62129789599789),(314,8781713157805322231995),(317,594281343638898662748470952072),(329,3209985700643312181268),(330,8892389112050680815736),(339,16912310358),(341,9298212968723794608196),(344,7822176148620734611512),(346,30789882634260),(349,11215908654132681343016),(350,11216124826914795126824),(361,1058466322647097531),(362,1080961229026328744),(363,1080969475564880044),(364,1080969475564880040),(383,309514329408655927135516622854),(386,391847256133115929),(388,4169256927623446454313),(393,30830486434547406045691932),(394,292766964684890131),(406,2089303612203088261587729672962052),(408,20106662702720855225334605857175945220),(414,828761848245092437),(415,918840439003750548),(417,118431225203044805401133884715480045895684),(420,7527140881267734954138),(428,7869763110936541615660325146853380),(437,1071986469458370723),(438,2515206977083842388215272709423108),(439,210470662604424519479910858758),(445,986402131472122012),(452,9445872496855834173626),(453,62129789739085),(457,1135012671898730676),(458,14228742341),(459,41874738836952595795633343026619949204),(460,9298010295745849467036),(468,1135026959710658645),(471,5192893616666457123424463413010607),(492,8302034751047790502077),(502,12175256455500821782597),(504,13826056389),(509,112161730027669),(511,50583239761987),(514,237713202851774099552496386054),(518,11953868503918762827842),(523,927843789497966747),(524,633893310382808795047899119790),(525,7527140881267734896796),(527,391848905400557599),(528,17115291237435968183102322621240442884),(533,60480052387907),(536,12027664488512367419458),(537,12027736546106405347394),(538,8191340768108928786603),(539,8191340763710613635231),(540,13826064583),(541,13826056386),(544,7181082669),(546,1153054010657743023),(548,9740241199025571037208),(549,5704810525),(552,2089303614319630877697556518928388),(556,1135035761038786628),(557,56221249181991674248036388),(563,64635800623417374229290706573256163334),(565,2089320948200522271119745751318532),(570,120410282221767),(573,120410416103570),(582,129205167055002),(586,6241755204),(588,6863004037123065208978),(599,12175278980096028401733),(602,7449796687),(604,139103993340097),(608,14966907074),(609,16912957542),(610,131405465313438),(614,4337944131452902094995284308697456700360278020),(616,436900847008981065),(617,508967238213673033),(620,12396644407632502292552),(621,12396716465226540220488),(622,113261375897686),(631,1008921229322191048),(632,1080978823360118984),(633,1080987069898670284),(639,132043682994921191422674445203847115751428),(655,5839118358),(657,77379554490085115948499137),(665,120410080534679),(670,927840490963058740),(683,20605224672615081920334336379657961476),(690,56630956449871),(692,237713202851774099552966148102),(695,8670983146620136554655),(703,72845197051658138817970329),(711,1080992566852665402),(716,8892344072204908503200),(717,1135039063197188132),(721,15905357860),(726,391843957598109721),(731,1541621604640814286538346875453444),(733,58337681405931763935813792),(743,1139513522209980564),(748,1067481766225600674),(751,1135020368748601468),(752,7181344845),(757,59929088598084),(763,7600959373961925083239),(767,140754468741339),(768,16980517057),(769,138554573168874),(770,70125113957525223174865049),(785,131957436268703),(786,8892393622247377756318),(799,1067415241476407344),(802,1541621604640814286538346405691396),(803,5132038960215044953374242639151259),(804,72543150109230114643353709),(807,11053754745931045751564626964215473402006049177604),(809,1085498915661873310),(810,70729244807920411481030709),(815,623959260448306862422692593668),(824,1801508027783397434),(845,927843789497942141),(854,3187019),(858,16039862310),(859,7859218298442515480729),(860,14499438098204019703812),(861,292764765124861984),(862,14647012050793696116740),(863,14794631044877875544068),(864,11073986673),(865,15089787958356128956422),(866,70125667485964718849933448),(868,3252489),(869,696397),(870,3318025),(871,1135020367473262716),(872,3210026235240592629785),(873,138553095848043),(874,14610163604140780027908),(875,14794640053176776130566),(876,14942204997467551956996),(877,1819522426292879418),(878,14351918195407746891782),(879,508967238280945737),(880,14610172612439680614406),(881,138552693702740),(882,1751968431882321978),(883,138553095847995),(885,3219733),(886,3252501),(888,3350805),(889,2515281261344770740849067579015172),(891,3186971),(892,3219739),(895,563009333223759925),(897,16980476129),(898,9298212978621948969053),(900,3219749),(901,3252517),(903,3350821),(904,3186983),(906,1967581918086851471303006681636868),(908,3186987),(909,3219755),(914,3285297),(916,3350833),(917,122060489261253),(919,106663500726277),(921,3219781),(922,3252549),(923,2662705),(925,3187015),(927,3252551),(928,3318087),(930,7248453705),(931,3219787),(935,3285329),(937,3219805),(938,2515256503451195987853398637674500),(939,873800593164091483),(940,106663500726289),(941,72844901930781155104465056),(943,3187055),(945,131956429430987),(948,76473302905768810835624082),(949,1769982830391803962),(950,873800593164091450),(952,106663500726374),(953,12483272824),(954,873797294629208116),(955,900826588974825544),(956,1053948976305422442),(957,544968543952085028),(958,131954281685163),(959,1080987070771192017),(960,9445602264932790018197),(961,106663500726392),(962,16980123829),(963,1008926177526521949),(965,851282594758877330),(967,1080969476370210990),(969,981897982089142466),(971,64382716206256697879199880),(972,7859218306689590853778),(974,1080992565509873716),(979,130305752391836),(980,973043842424403098267788902404),(982,113261375897751),(984,131956026089584),(986,1139541013624758459),(988,46734210809923),(990,1135013769598091388),(991,4612122903329330618393),(992,106663500726326),(993,76170960720860013924909076),(994,954869784503271508),(995,106663500726358),(997,7248125993),(999,463906499706937385),(1003,12080996517),(1004,1058466322244468931),(1006,8670956121723435049160),(1008,7084364968206871494804),(1009,959367887847751827),(1011,9298240007917838893258),(1015,76171182144862936817508547),(1017,1071986469458288813),(1019,119859250700378),(1021,14631256189),(1022,105565599539264),(1025,1080966173539663932),(1027,837768498012176421),(1029,1080966177231274109),(1031,292766415063523350),(1033,128654941069364),(1035,1085497266528592047),(1037,1134990677303345239),(1039,6510329873),(1041,8265118742702741332105),(1043,574471885896671213276527886505),(1045,10323059660070949977251214507322943974006377725956),(1047,4612172442925433028637),(1049,4612194960923569881133),(1051,138550545178676),(1066,864793395117490228),(1073,14351864145614343290884),(1082,1080992566852616244),(1131,1080973869248602183),(1170,864790092622274615),(1171,105565196853305),(1172,864794493554991161),(1173,105565196329013),(1174,959377234703327385),(1175,88255385108873683681992741),(1176,15033172059),(1177,14462598659850004201478),(1178,138550948823092),(1179,2089281327771555914135819929124868),(1180,129758144454863),(1181,869299194237984922),(1182,113262516986024),(1183,15772377295),(1184,139104127639708),(1185,463904850238169129),(1186,508966138030923824),(1187,1067459227311104173),(1188,1351788),(1189,104466155388989),(1190,1071985916615409820),(1192,62129588461606),(1193,1541621601013594069809542570573828),(1194,2089303614319446410256819423412228),(1195,14499483139698522718212),(1196,1582216129875072045039775274549252),(1197,5704851492),(1198,6174711881),(1199,1080992566852714560),(1200,139104396091548),(1201,132507057873052),(1202,117111478493332),(1203,60480052191273),(1204,17115270955029689704737737296297639940),(1205,128654940528692),(1206,139104261865660),(1207,391847256200241177),(1208,122060489056403),(1209,131406539481295),(1210,133713241975774695026109751330),(1211,130306826412186),(1212,56631224819782),(1213,6912925775),(1214,3758530565),(1215,12080054277),(1216,5),(1217,60480052387913),(1219,106115422920858),(1220,696325),(1221,68725986992133),(1222,1058467972921286810),(1224,1139515171880214682),(1225,77380144655278989020307616),(1226,8389533732),(1227,118761551667401),(1228,1071985916682657962),(1229,508967238280945743),(1231,1085496717510803612),(1232,139104060137653),(1233,1139539911093215405),(1234,138554170400968),(1235,508960090515644448),(1236,279808000149081972489715122208),(1237,869297544769216676),(1238,60480052453449),(1239,61026653888559),(1240,131399223705648),(1241,436899747497435168),(1242,70124486727690471777525896),(1243,1736709),(1244,8120606725),(1245,1139516820946329748),(1246,68010047216050380687458440),(1247,9445818460806728720560),(1248,102266661724212),(1249,9445872496305608679618),(1250,34156176159148650839605280),(1251,56631157776457),(1252,50583239565337),(1253,60755311630180695435149465),(1254,959370086870974617),(1255,128655746375744),(1256,14315015698961427202052),(1257,47833655304200),(1258,62129588314185),(1259,544971292999589924),(1260,436900846270685209),(1261,9298212954429740056636),(1262,98966449619093),(1263,292766415063523360),(1264,128654940790836),(1265,391847256200241183),(1266,3578961115065449054239),(1267,382835107129638931),(1269,122060489089183),(1270,138849662660683214131357996978021152636932),(1271,292764765661667348),(1272,1135012671697256572),(1273,7584178244),(1275,16980517100),(1276,7248388169),(1277,56826302738952798155849876),(1278,51682885541955),(1279,139104396083388),(1280,7637866384454172639403),(1281,7248453709),(1282,292766415130648598),(1283,56629546901545),(1284,140754468823221),(1285,16980082756),(1287,164713781164942721221635172343550213931012),(1288,436899197473169488),(1289,508967238280683561),(1290,164713781164942721221635158832751331819524),(1291,51682885427225),(1292,436900847075991577),(1293,30789882683412),(1294,4169256925423215099912),(1295,138554572750960),(1296,20106662739857545209746029765353062404),(1297,563012083210788909),(1299,60480052191267),(1300,436900847075696661),(1301,66524480446505),(1302,508960090515800137),(1303,1941572),(1304,7248191529),(1305,972894621258915876),(1306,959372286162698389),(1307,1071985916682657955),(1308,959370086870974611),(1309,62129588461638),(1310,927843789497942074),(1311,463901551636062230),(1312,8707921659766498492578),(1313,626469297404112141561766363294),(1315,68727060791356),(1316,8389533764),(1317,7584178212),(1318,122608164495519),(1319,1613932),(1320,18776927656597554358921924727409786884),(1321,959372836052836505),(1322,53332421566486),(1324,959374476796428341),(1325,999919526887129244),(1326,56630687899670),(1327,17115575208504905251154860534378053636),(1328,1139541563380416668),(1329,140754468872427),(1330,4169428084752130842692),(1331,19042647941986087101210644),(1332,46734613487686),(1333,508960089911664710),(1334,68727060734025),(1336,68727060938832),(1337,508966136890007593),(1338,1248973776296375345347739848630633495015849988),(1339,869298094323507353),(1340,7583670308),(1341,4169428084752130941001),(1342,112162871140533),(1343,35737886433325),(1344,122610244763768),(1345,140754468823233),(1346,1153060609002791125),(1347,128656686538949),(1348,12483125350),(1349,116560715669588),(1351,15704178747),(1352,3578961118364051087389),(1353,9445818460806795616425),(1354,102266661855284),(1355,128655344173108),(1356,981894675970039877),(1357,981894677178040405),(1358,128657491050555),(1359,14630608950),(1360,292766415130648614),(1361,1067476271016558792),(1362,923343489412317364),(1363,51682885640271),(1364,53332153065504),(1365,463922444504735766),(1366,140754468716763),(1367,131957302050973),(1368,1067456477927940244),(1369,140754468479163),(1370,103915929772194),(1371,139101912670389),(1372,7969898772228406386757),(1373,108307264643142),(1374,138554170310740),(1375,123156108107928),(1376,119860995530836),(1377,3758530605),(1378,139104396058812),(1379,128657088274516),(1380,9445602264933326889115),(1381,92364748603448),(1382,1058450378654703779),(1383,129207516225741),(1384,30790016966703),(1385,8302034751047589240992),(1386,65289410679062857581273236),(1388,60755311598650549368701076),(1389,70125667467947571359850649),(1390,981868287690989591),(1393,1153060608734486709),(1394,1071986469458632909),(1396,129207516225743),(1397,65289410679062857581273238),(1398,9298082356639026282652),(1399,3578961118364319522841),(1400,14647174204573161676866),(1401,8633891473697612832933),(1402,508965588677877833),(1403,918837140670292132),(1405,138554573144173),(1406,8389484612),(1407,1004404981955256466),(1408,15705260157),(1409,15704998013),(1410,117111478493331),(1411,13422542902),(1412,131403384914083),(1413,1008928922883293336),(1414,851279295821291666),(1415,128651249614902),(1417,292768064398008357),(1418,1053948976305422461),(1419,72846562344929316084162736),(1420,16913350742),(1421,1053925884077785175),(1422,490928097672495149),(1423,436900846606229533),(1424,8781713157803979694253),(1426,53332421550100),(1427,6510256205),(1428,1541621599501957116888347532460036),(1429,292768064330965030),(1430,7181017129),(1431,927837191354384408),(1432,1703910586891928834940339568640004),(1433,14315051718962084749330),(1434,4169256928722958065705),(1435,508967236401635369),(1436,114905475432540),(1437,292766415130632212),(1438,102265185853589),(1439,972894621258915881),(1440,48360796298718158344486936),(1441,2515296122368746694291070814126084),(1442,118780540864369113610452996),(1443,382838407678042141),(1444,128657827389637),(1445,3578961118364319547423),(1446,3578961116714783645727),(1447,1071986469458256035),(1448,884741),(1449,50583239565331),(1450,1081701851094536381957766235719026983231864836),(1451,9298023806540972490790),(1452,3578961118364252413977),(1454,544971292999589929),(1455,1081701851094394400135758054752536393450307588),(1456,1025949988098067842281918759070915489685356548),(1457,16118613646840965749856204609550336004),(1458,139104395993275),(1459,7859177769894965215396),(1461,51682885148691),(1462,16980517051),(1463,15704219734),(1464,970574310756137012088499470342),(1465,113261375897654),(1466,14630756438),(1467,7859159740101682217107),(1469,53332622811168),(1470,508960090515644445),(1471,508960090515800141),(1472,50583239565341),(1473,53332018634781),(1475,14647093112288856678418),(1476,16118796193488830916512264412522020870),(1477,2292152470062705267505270049783812),(1478,117269973957713831009583108),(1479,436900845263757333),(1480,51682885574723),(1481,508967237542584389),(1482,65134463980601726161449550596540596230),(1483,9777116656828877504516),(1484,139101912670395),(1485,1008916275277627446),(1487,959374484850303128),(1488,1139515171880214698),(1489,13624737989),(1490,1135020368278700190),(1491,499930348118155272),(1492,50033483948100),(1493,9445602264933326913597),(1494,112163139592379),(1495,712711),(1498,7584202769),(1499,62129588052009),(1500,8744621485983115149468),(1501,1080956277935153192),(1502,1342130966160039973),(1503,139104395993269),(1505,633898145421887363423929630876),(1506,8043627195683057139858),(1508,47833655304214),(1509,30790016950294),(1510,12482994262),(1511,725115278295793720),(1512,869297544567750809),(1513,16980517045),(1515,15033409632),(1516,963140927015837300539846164486),(1518,8744810636617775857818),(1519,76169411041232688092774554),(1520,4169401045560502591513),(1521,14631256171),(1523,463918595274367001),(1525,9445818456959444754633),(1527,138554371817629),(1528,959370087072440473),(1529,7248191533),(1530,68725651284013),(1531,105561236906009),(1533,1724175665335251888982071854546948),(1534,13540261456164526620678),(1535,105563317805113),(1536,1058467972921122988),(1537,1541621604640814286542195166150660),(1538,112163139592373),(1541,1080961229026295973),(1542,788225053955530915),(1543,77380144857966264442167465),(1544,436899197472923673),(1545,8560262142083779338376),(1546,1071986469458370735),(1547,139103321989308),(1548,128656283246664),(1549,4169450585156001128495),(1550,119988322769652000655196164),(1551,34156213124709237045862463),(1552,5704753181),(1553,382841706615603229),(1554,5704917069),(1555,138554170212424),(1556,544982288182976537),(1557,117111478722713),(1559,71938096822548198619160739),(1560,122060489056415),(1561,14698373279),(1562,16980385980),(1563,292768064398073901),(1564,981897980142665853),(1565,103366643802282),(1566,59929893904416),(1567,51682885427231),(1568,1541591888941272553707278082113540),(1569,12064512921968861904900),(1570,70124191575281692797321352),(1571,120410080764051),(1572,959372836119945369),(1573,14462751801482010001480),(1575,562985691307745300),(1576,8265118743252429873299),(1579,76468727554745440043253816),(1580,4611978786491785977888),(1582,70125519893996081396629640),(1583,279807395686172165174993551385),(1584,129207516225731),(1585,139104060186805),(1586,62129655504975),(1587,64080189725060445274079378),(1588,14497259541),(1589,20605244888168064547345541649697734660),(1590,14295400556),(1591,62129789820976),(1592,274854729019061305799199555590),(1593,193137990638882247014325854214),(1594,7248076835),(1595,8560212598639050645640),(1596,128657558904986),(1597,1269911),(1598,17115392637106702296086857554459754500),(1600,16912416875),(1601,16913350776),(1602,1080992565509521460),(1603,138554170048564),(1604,139104060276923),(1605,15704498278),(1606,131957099511876),(1607,15704498296),(1608,64080005230591513344573586),(1610,1135039063197810812),(1611,1058468522676936851),(1614,1085491219953025232),(1615,16913350842),(1616,128656283091038),(1617,508965588677615657),(1618,1135039063197548668),(1619,138554573144132),(1621,815245002385178787),(1622,129758144225455),(1623,39549320105166630940858935885182746805),(1624,138551887888494),(1625,113262516986019),(1626,7600900822769125843102),(1627,71938096881094993976311974),(1630,846776247090618516),(1631,72543150109230114912059504),(1632,1080992565912174650),(1633,131953878605936),(1634,16912416827),(1635,16912957560),(1636,1053953926456688786),(1637,623992509561211466720308609170),(1639,986391134409572499),(1640,8634076146023091626146),(1641,76171182000725206135717956),(1643,544992183921860649),(1644,1153052361188974751),(1646,1135006072345428030),(1647,1062978718233223341),(1648,8228234252408057192606),(1649,131957099831408),(1650,138554573144176),(1652,1080992567657201732),(1654,8634125687269736620218),(1656,9298212978072663474244),(1657,9445602264933327020192),(1658,131407344656581),(1659,1135006073419169829),(1660,122060489162949),(1663,138551887888478),(1665,109963646050398),(1666,138551888396382),(1667,527424119110546807894410805397),(1668,1153054010657718447),(1669,589330793994154389098380648603),(1670,83571004350517),(1672,8781713157804248031390),(1673,67103463590368790980288686),(1674,8781713157804113813660),(1677,986394981894971547),(1678,129758144094381),(1679,304928894237698004548296326711805285138568),(1680,779216205366214819),(1681,954868679756472379),(1682,589330793994095836804391616658),(1683,129758144315567),(1685,15704457275),(1686,16980476127),(1687,1080969471201894459),(1688,864774697647603767),(1689,2292100472652267710702864497246212),(1690,67706930285865849527287834),(1691,9445786928462243078334),(1692,633893007081312119729128022171),(1695,15033155601),(1699,109957471723574),(1700,864793394311512120),(1701,463918595274367017),(1702,1153054011530395838),(1703,131957100445750),(1704,584378731015203607185213055123),(1706,12483272790),(1707,986400480124199067),(1708,128657893621819),(1709,128657894359136),(1710,83569729585207),(1711,495234050795114205149765337240),(1712,118761551274137),(1713,9298167936026860560442),(1715,9298212978621948969028),(1716,123709353795737),(1718,9298240000218908033092),(1719,954868680293384256),(1720,138552692867131),(1721,105559961886779),(1722,1053962722549907605),(1723,72542633483240881168760885),(1724,986407079945781434),(1725,837761894231523381),(1726,76170960639796321621098642),(1727,5111746642254896061063819489927314),(1729,986399931912011934),(1730,9298239983723683659844),(1731,1135006073419169900),(1732,1008923427942727861),(1733,70727768802648049156849717),(1736,139104060137645),(1738,999919527021469868),(1739,113261375897720),(1740,9445782428162425692320),(1741,999919526887252140),(1742,918838790139060378),(1743,4827755765672994872631162500858019),(1744,9445818463005819134128),(1745,1135017065582485575),(1747,623987975572856566946932818075),(1748,837761897788293177),(1749,999919527491109011),(1750,117111143178397),(1752,117111143178387),(1753,8080597253820570157202),(1754,8006846305224648720539),(1755,105563922063512),(1756,436899746759057437),(1757,8389304397),(1758,11476992165),(1759,15638159557),(1760,123709353959620),(1761,5719862363128656155833301779791891),(1762,8707921669113823994052),(1763,139104396075233),(1764,843783),(1765,76170591731932043859034172),(1766,1058458075168858268),(1767,138551888396360),(1768,831929559901807478700528697376),(1769,436899746557730841),(1771,8670956115124821655739),(1773,139104060276917),(1775,60480052404303),(1776,927837192025522216),(1777,35738289111057),(1778,8892389109851255054537),(1779,8670956115124821647541),(1780,118761551306909),(1781,837768498012586042),(1782,10231593172695321704153828685558786582712783257604),(1783,97926459768530172717367365),(1784,83817211293039876411506375148610189863020934958465028),(1785,7822347333791999443028),(1788,67707668191693884584075357),(1789,633901773564603450791548403901),(1792,109963646050376),(1793,855787295844196525),(1794,72846082535912671397879968),(1797,8633995072433504403602),(1799,16912957526),(1800,6510313489),(1801,4464404833902310891568),(1803,7859195747452049653813),(1804,846779546028302490),(1805,1008919577906888800),(1807,1053962723623387284),(1809,7859195749651072876597),(1810,4442372646602786243496596137533586),(1811,1058448727910678691),(1812,544969643463712790),(1813,563012082338537525),(1814,17115392637104888870351353074547818500),(1815,17115575208501882678234295197388374020),(1816,9335110950575706284185),(1817,139103993036956),(1818,117111478845593),(1819,6862999526923884249145),(1820,32644133314793692962357254),(1821,1153060608734486715),(1822,1153060607526346933),(1823,10625756950164750401559),(1824,210470662604424519480112185350),(1825,529493819865623307419030501083280069230598),(1826,62129655570479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2176902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c9c56181df0d7d 0x21c44508671062e 0x1e4440488ab114a 0x25ec2018a0e8ca3) (w 0x21dc43c886f0b42 0x378c4eb887f0f92 0x35bc4bd864e8caf 0x2884447464f9176)) (q (w 0x100447187db11ba 0xaf42f3859d0816 0x1c7c38c86d90e42 0xcec0ab81c7048e) (w 0x384c1a883c705c6 0x24ca0e3cb131bc6 0xd0c17d424781e2 0x21bc593897b1846))) (q (q (w 0x1f2443e887710f2 0x195c58981c710fe 0x22e20e3c97f1bc6 0x1f54406888b0c9e) (w 0xa2c19d43439182 0xa2e1a88e13038e 0x25ec1448b45048d 0x24c1a18ac305f6)) (q (w 0x222c45c88bf1176 0xa2c46087d5101a 0x1754117424792fe 0x20145b98e390687) (w 0xd0c075464f8f9a 0x23043ea880d0126 0x34d405b864f073e 0xcdc19c8b4705c6)))) (q (q (q (w 0x149c1238d231a5e 0x3ae095897f0b72 0x21bc144839f038d 0x16e407588730a7a) (w 0x4ec32340eb8256 0x11e4240853101d6 0x1944493852f08fe 0x10f42dc86730a4e)) (q (w 0x4b409880290b66 0x4c1088caa81d7 0x171c09d813f0ed2 0x14bc23c8ddb1282) (w 0x3ac2988c61127e 0x2dca075c12d042e 0x12520e3c093073e 0x2b946ed42478922))) (q (q (w 0xd0e3518a82866f 0x2822075c12d01d6 0x36d428144958d16 0x4b43458aac8c8f) (w 0x1a8455640eb81d6 0x3ae09680eb0c9f 0x216445082b908b5 0x16d222dc8ad1162)) (q (w 0x220a075c02901d6 0x38e2328c79d18de 0x175c5a9865783be 0x229445788711142) (w 0x1d363e888b11012 0x205446e8a5f111d 0x195a3b0c8e30fb6 0x22bc43888a10bae))))) (q (q (q (q (w 0x1f444588809114a 0x22641cf828a8caf 0xa2e336896b1186 0x1d343b7c4f705c5) (w 0xa2c45288711982 0x3bc051474d924e 0x229c32b859f05be 0x175414588711112)) (q (w 0x249c3a6834f0d12 0x14c4351812b0c8e 0x16cc0968ced155a 0xa42da821701d6) (w 0x25542b185108517 0x39144a8897b16c6 0x175c201860f144e 0x22944578889114e))) (q (q (w 0x22b445888091156 0x288232bc0270fa2 0x230c47988990806 0x244441487ed11ca) (w 0x1dc41f474d804e 0x22ac4508889114e 0x23c430788f48f43 0x32c33687a08f4b)) (q (w 0x30ac3e6c0ad17fe 0x17023e9cced0a16 0x292c307865704ca 0x22c445785d713e6) (w 0x8246994265915a 0xe7c2258b2705f2 0x239446188990e9a 0x244441487af1212)))) (q (q (q (w 0x195e132866d1232 0x1d36461830d1131 0x1f4c13286570cda 0xb6c3c2852f08d2) (w 0x3ac2d9812d0516 0x3ae01485b5042e 0x2ab2132ca4b1161 0x25bc426428b8d46)) (q (w 0x1f3c433465791e6 0x1f4e48888c31132 0x231444d87cf10d1 0x19b443347d59226) (w 0x22044eb88c28fcb 0x1ffe33689188fd7 0x3ae096864f01d5 0x2fc71c412d998e))) (q (q (w 0x8bc6cb481189f6 0x2dc408422f9a16 0x1dbc2ce481189f6 0x221449583511022) (w 0x4c447488310fea 0x4b42ea88c71166 0x7ac179413181d6 0x4fc3c1813102ca)) (q (w 0x2ab411789410cfe 0x318401485b501d6 0x11e40968531127e 0x3bc17d41318a5e) (w 0x4b41a18130845f 0x19fe38781e68263 0x13ec387c0bf1c81 0x22cc0988d2a8edf)))))) (q (q (q (q (q (w 0xacc1e2413181d6 0x204419685a89023 0x2274495839f045e 0x14c40a287830386) (w 0x183441887b718c2 0x18b43158d9702e2 0x22cc463888506a2 0x2454014891f11ee)) (q (w 0x14c2408c0eb0262 0x20424a7cc611a36 0x5440968131092a 0xd0c096413181d6) (w 0x3ae07581510262 0x1a72096c62319b1 0x199448b4131836a 0x69c08544959222))) (q (q (w 0xbb40e9895a9023 0x236c2048d6c930b 0x26760098cbe931f 0x23ba4f4cdc51bb5) (w 0x175c44049f5935a 0x1f563ea88b0941b 0x216c10181e30445 0x19b448842239116)) (q (w 0x2f5c4874a21915a 0x291621d8460944b 0x20f2368c30b0da1 0x174252bc841073e) (w 0x230a070cd2701c2 0x19b43bc4a5f8cda 0x175c36f4a6f947a 0x2a0e24d86068dbf)))) (q (q (q (w 0x2a0c34481670721 0x210c368888e951b 0x225a56bc8dd1172 0x2d0c71c4adf9aba) (w 0x2b965938ae19586 0x20d417181df016e 0xc5c33487bb0ff2 0x16e43188351198a)) (q (w 0x19a44644837906e 0x35c4512883715cf 0x17617f805c906f 0x358c450887109f6) (w 0x229445a87d11156 0x327a57cc8091166 0x239241bcaf9106e 0x20a45724af98cda))) (q (q (w 0x19cc3188baf0cda 0x77c05b8a8f12fa 0x34ac1a8831705c6 0x2be46ac8a5f12d6) (w 0x82c2d5496b906e 0x1b7430dc61b12fb 0x2c9c561897b13a2 0x22240ef841f14bf)) (q (w 0x22844578871062e 0x22943e888ab114e 0x1e4440488ad1166 0x3b45aa496b92d6) (w 0x2b965728ac30006 0x20de41b823312d5 0x15c4e887490999 0x2c9c56181dd1c82))))) (q (q (q (q (w 0x175c71c44cd816e 0x25ae48f88310fea 0xfbc287856108dd 0x2c4630a893288df) (w 0x1ab4431842d08dd 0x179c71c4b2393a2 0x7940ee8e411646 0x2d0e1a882e305c2)) (q (w 0x2d6e30b800d0b55 0x1edc5a180b705c5 0x23dc48a88310fea 0x149c48f835111d2) (w 0x185c1034b438b72 0x2d8e0cf8586840f 0x24ac4424b698ac6 0x2de45c18b4296f3))) (q (q (w 0x243444288c71a56 0xf2a41bc83711d2 0x218a5a1c08d011e 0x2d544e886150856) (w 0x2b0c71c81dd0bce 0x1f7c40c879f16b6 0xd4417180bf016e 0x10ae4eb8317169a)) (q (w 0x1b821d1c3a31695 0x190a5a5c4ff183a 0x99c13786bb0b02 0x181619586048b03) (w 0x2744499820710c5 0xd0c48d4b7992ae 0xfcc3c94b858cda 0xfb624483ec87e7)))) (q (q (q (w 0x24aa3c9c0851401 0x1224257492b85b6 0x12be2b6864e8913 0x3382222c6a70889) (w 0x325c4b84195832a 0x7ce31681f29403 0x290a5cec3171521 0x543244a438026)) (q (w 0x1c5601087148c93 0x3542115c7910455 0x19cc6e549399272 0x2ece28d8d1e9763) (w 0x1d825e0c01519a5 0x207c53a47618f36 0x86e6f1821a94eb 0x31f2415cb511055))) (q (q (w 0x2f1e17d80f101de 0x1c5253bc38514ed 0x19346fd4715811a 0x24e60a289388c9b) (w 0x29d25d9c04d1765 0xb6c41b40238046 0x17a45f948379166 0x255c5a28b8094eb)) (q (w 0x2f6e5938a7517ab 0x2e163348b851245 0x2b6a41bc8b3106e 0x331a56dc51d09da) (w 0x20de41b8be5895e 0x1f125f4cb531c71 0x4c3bb4bed8026 0x1b7a5f9c011002a))))))) (q (q (q (q (q (q (w 0x1dac49946df8c1e 0x2fb2603c0f117f3 0x196a5f6c011002a 0x5ba551c6611546) (w 0x824196416f827e 0x302620f8b2b0a1e 0x2ada60ec95512a1 0x31361778c2d959e)) (q (w 0x3444a08c2d0d11 0x285c4288c4d185b 0x314e50b88510652 0x11e456c8c7b0a69) (w 0x38c41c78ab70312 0x3743c141898652 0x31c06889411a22 0x15d42bb86910312))) (q (q (w 0x214406d886b18a6 0x2824463889d142e 0x271c46c866d1236 0x22cc3b98923122a) (w 0x37647b8837110a 0x31343688c2d10a1 0x62644e88c71166 0xca41c7c6d110a1)) (q (w 0x231c459889d0312 0x62406d886a8313 0x3742ac88c71166 0x248c47b866d1236) (w 0x20dc44288b30ee6 0x8f414d821481b7 0x2e1445940dd8482 0x1c3c17040db81b6)))) (q (q (q (w 0xe2c216840c8313 0x37ca14dc9ad0b52 0x390c3984837876e 0x16a42d5829b085e) (w 0x7cc24085d290d7 0x344a0f9c62d04b2 0xee40494b858902 0x2e1421b4c2d876e)) (q (w 0x164626c0810aee 0x5242464c53828e 0xee462941f383e6 0x18f262dc6cf18ab) (w 0x36e44ab4c6f8566 0x31fe0cf858a98fb 0x16a20d1c1a30b0d 0x29443204c93885a))) (q (q (w 0x4de37e8136992f 0xf2264bc4d7192d 0x2e2a64cc3a50566 0x2ff430e4c9b86ba) (w 0x207c2c284ab17fb 0x160c31f8688903f 0x18fe1e283c9069e 0x29f4035814104bd)) (q (w 0x32a6332889884bf 0x15dc21b4cab913e 0x25de4bb860a886f 0x7cc0098cb318a5) (w 0x25c46cd877898a7 0x314c62684dc9973 0x26164c288da989b 0xd1265dcaf31b79))))) (q (q (q (q (w 0x38ec3404cbf9b7a 0x3356142839a999b 0x7da66dc29f047d 0x175c44d41f78502) (w 0xc0c17d4ce19132 0x226c36f888c8607 0x339e44c8897112a 0x2422675c03f04f5)) (q (w 0x234648588d113aa 0x16842ea83f913d1 0x127427949e98b3e 0x8ea279c46508c6) (w 0x136a676c1f903a6 0x7d406e4cef8ea2 0xd2e70c834a83eb 0x1ebc3f6882912b1))) (q (q (w 0x19c032860a99f7 0x2040418b8499fb 0x25c402c807a970b 0x2cba5c2cb85028e) (w 0x366c03e4d0197ce 0x343e4b882550496 0x165a689c2591331 0x13942b5866107a2)) (q (w 0x4c0088b148ad7 0x9f46d34b15802a 0x345e6cf8345069a 0x232268cc0691801) (w 0x19c5764d1b8cca 0x94c2fc85cc95db 0x349e28788f49a3f 0x332a694c50f1121)))) (q (q (q (w 0x226a665c0130022 0x15d44c64d2b85f2 0x34ce3c080d8931b 0x221a69ac5771749) (w 0x2324487885316b2 0x15d469a4d3b916a 0x216633488589a6b 0x226c48587bf1161)) (q (w 0xe7c69d47bf909e 0x228269dc8b5113e 0xafc1564ae795ce 0x131466d42bf849a) (w 0x1f3c51e44c599d6 0x28f266dcde116e6 0x5244c64ceb838e 0x7cc21b87750a7a))) (q (q (w 0x6f66f481bc886f 0x1dd600880150075 0x26362ba862b0469 0x34f62ba85770029) (w 0x23121f8c3f109e5 0x28f2279c9210f7e 0x13740498b2f0da2 0x34ec46447bf96e6)) (q (w 0x295e52b883e9a77 0x19526a0c4ef0cb9 0x314428146558cca 0xdcc16083dc98a3) (w 0x7fc20389588583 0x33dc2d08b9d083e 0x2324443886d1656 0x243c44f88f911b6)))))) (q (q (q (q (q (w 0x7fe3dd88350ff2 0x7fc203c6551025 0x19562eb863a83ff 0x37aa409c69f1509) (w 0x204c64f4a858cd2 0x2045438168973b 0x24526a1c52f010a 0x23dc48d891f15ea)) (q (w 0x2bd400e4d4591b2 0x445f98d518ef2 0xedc659809709ba 0x6562bb8575032a) (w 0x329c005c00b0d09 0xb8c43a4d5387f2 0xd3c6accd45124e 0x257a6aecab30d0a))) (q (q (w 0xc1c6278a591756 0x35146a78c9510ea 0x149408c811d1aba 0x36242858503015a) (w 0x6542b6868d1aa6 0x2eae1a88e16832b 0x257a1c4c6a30711 0x35142c788751756)) (q (w 0x15b41c48d539b12 0x19a464a4d5d832a 0x6546ae858f8b1e 0x38f45578bb89abb) (w 0xe2434686810d0a 0x6546ae83f9194e 0x21d4711895e832b 0x1dc25dcc927192a)))) (q (q (q (w 0x743e3877715ea 0xe641f247718ef2 0x255444f439987c2 0x16a42d786191722) (w 0x236c48e84271556 0x1eec41a861991f2 0x32cc1a24777922e 0x219a3e3c01304aa)) (q (w 0x244447988d51a96 0x1f1c0fa84069967 0x19720fac06915da 0x197616682410506) (w 0x7d42778653080e 0x18620fac1f500d6 0x1212203c9170f76 0x5b429a834b1a7a))) (q (q (w 0x2c3a277c5750282 0x22c20386651966 0x186630689ac880f 0x34c08d81f50eed) (w 0x142c2818525023a 0x15dc2ba85591b12 0x65401488130ada 0x101c1638cf083eb)) (q (w 0x204c2ac81f507f2 0xa434686951546 0x7d60ca85750ada 0x332a203c4ef1c3d) (w 0x2a8c0fa82c91a7a 0x15dc2ba868d0d2a 0x65401488130ada 0x1a9c1648aa283eb))))) (q (q (q (q (w 0x7d464f46538c52 0xbd20cac1951026 0x67c52841f581aa 0x162c12386110eef) (w 0x28b45be86550c86 0x241c48984d70bae 0x1eac3f488d31222 0x252c6ac47ab8116)) (q (w 0xedc6878ba1076e 0x2042858169015a 0x2140ca852f150e 0x252e6c48bb88fd3) (w 0x6542978085150e 0xb0c6a047e98fd2 0xd1466a839b15da 0x2141db81411a1e))) (q (q (w 0x14c46c48c9f0c52 0x6542978085150e 0xe6e3f480291026 0xc640f289531289) (w 0x153c3d788d51232 0x7043328a5905ce 0x121c3e3834f0cfa 0xb046cd806b0ee2)) (q (w 0x2b44ee811d0232 0xa24040850b0a06 0x5044b883b3077a 0x32540458afb0a62) (w 0x2a1c6c4828b10ea 0xe6c222852f010a 0xe6c1458c9f032a 0x1e9c3444119832a)))) (q (q (q (w 0x4c6a842c18682 0x11c404b84dd17e6 0x1a3c6c183451732 0x25c40a081470582) (w 0x2ab408c85310a5e 0x2e8c6a942c1832a 0xb060ca852f0582 0x6542978ba31295)) (q (w 0x11c420d42c18582 0x51c6c187710026 0x327c1d889710282 0x14c408c82c10516) (w 0x84a160c1950a5e 0x93c32e834503ee 0x11c425b847b00d6 0x277408e811b1afa))) (q (q (w 0x25c4014850b0a06 0x14c40a38d830282 0x7de40981950a5e 0x1982173c6271af9) (w 0x9840ff82cd0d1e 0x129423884b700d6 0xb9c0fb839d1afa 0x360c0a089710052)) (q (w 0x14bc08c8531028e 0xb044098d89032a 0xec4173869c83ef 0x360c5d181f70d4e) (w 0x14c42978971028e 0xb044098119032a 0x221c5d588b48233 0x26b446d41f79192)))))))) (q (q (q (q (q (q (q (w 0x46464f41ff91f2 0xe6208cc2c11026 0x140c09d89dd023a 0x189c20b81690a16) (w 0x1a9c40985310d3a 0x23cc4d688d48583 0xe666588c8b0cca 0x23e446d865f1239)) (q (w 0xe6e48b87bb106a 0x2ff220dc7670c39 0x226420f897b135e 0x372433288f31102) (w 0x322c04589cf124e 0xe6631883990736 0x654556869f1a89 0x46608c8c830232))) (q (q (w 0x65408c864f0735 0x141225bc6650737 0x2f24716465d9746 0x26b407483150c2a) (w 0x107c32e8519109a 0x230c1b082e3015a 0x23cc46a89191102 0x12dc48887af1052)) (q (w 0x14bc493839b1a9e 0x36da18ac1950232 0x14c464e85970a32 0xedc684439b8d4a) (w 0x13ac27284851b06 0x51c29786a50736 0x199464a439b8a62 0x65408c864f0736)))) (q (q (q (w 0x23cc5f38d4e896f 0x244408c8d69109a 0x4641cd8315096e 0xe6c64a8c19032a) (w 0x327c0ca81190c9e 0x320c0ca81190c9e 0xc560ca81190c9e 0x14641a283711a65)) (q (w 0x140c2858d0f053e 0x1a7469b84bf0c5e 0x14bc29883b10292 0xc54327858f0d52) (w 0xb9a14fc119032a 0x5240a3869d1b06 0xb9e22286a90762 0x4c434e856b150d))) (q (q (w 0xb02098c6a90a5e 0xed403583e30706 0x5a4275864b0276 0x189c67a84170832) (w 0xa422282e70262 0x14bc3278531053e 0x46418a86a9032a 0x4c65cd889a8233)) (q (w 0x110c595842105c5 0x135c5a6839f06a2 0x23d44538879101e 0x4c44e388ef1176) (w 0x656045892712fe 0x5b429a8ba30a15 0x1a04342894102ce 0x137214fc1190d1a))))) (q (q (q (q (w 0x7cc5f98097138e 0x15dc2ba85590583 0x156468181f685cf 0x7de08c829f05ce) (w 0x373c2ac83f90329 0x15b408c82e70986 0x36220cac1f7053e 0x7421384d71576)) (q (w 0x445f9809709ba 0x7cc6298d3d1c36 0x15b42bb85750232 0x49c4e38d4883ef) (w 0xb9e06a8396824f 0xb9c29287dd1af1 0x1a5409887ef024e 0x7dc2618dcf0ab2))) (q (q (w 0x36241fc8119053e 0x3452093c56d032a 0x324069807d1282 0x1f640c7852508f2) (w 0xfe4662850b0a06 0x109c26b88b30886 0x23dc48f81f30c5a 0x2364540890d122a)) (q (w 0x15d421c8119024e 0x314428540d38ada 0x15641608d04824f 0x15d406988130aee) (w 0x271c6aa40d38232 0x7cc1c484c28263 0x15dc2ba8119012e 0x2df45c4419581a6)))) (q (q (q (w 0x3c42d486150c2e 0x109c55580e909ae 0x13745b98031003a 0x386c0088bf30026) (w 0x15d42ac81f31a7a 0x7de1de856d0aee 0x162c0ba81030351 0x2df426b8615088e)) (q (w 0x24844d684271556 0x1fe448788db11f2 0xe2414481310207 0x46406981f7077a) (w 0x38042ac856d032a 0xe241de85590206 0x34c2b6819503ee 0xe245d281190512))) (q (q (w 0x15dc2ba811903ee 0x3782081c19501a6 0x13741688427140e 0x2a8c5b98bf3012e) (w 0x188401486a70ca6 0x15b42bb85750206 0x5a2069c11901a6 0x34c040810399f2)) (q (w 0x3642098c11903e6 0x8d404b41958bfa 0x464069869d0772 0x18ac62a809683ef) (w 0x24f20fbc11903ee 0x16cc3ba803f0476 0xa0c1dc82350f8e 0x9d434e8cd504fe)))))) (q (q (q (q (q (w 0x30040ca86b300ca 0x17da11ac11901a6 0x8d4306862b18aa 0x65409886b303ee) (w 0x7de08c80d31802 0x7dc1d883731bad 0x34c08c8c0100d2 0x25043458d0a83ef)) (q (w 0x40c23c82358276 0x2ab42988c610a5e 0xeea13ac0d30232 0x4c4069869d13d6) (w 0xa7e0fb82750d66 0x130c30689ad11f1 0xb060fb8275053e 0xb0433489ad114d))) (q (q (w 0x9d414f84c30c1a 0x7dc13a8dcf03ee 0xb0649f8118853f 0x474685827f07b9) (w 0x4ec1a783fb01b2 0x140c0938479082e 0x14bc2988a590a16 0xfe4183811d8fb2)) (q (w 0x10e44438d6d113e 0xfe408e4127974a 0x109c26b83070886 0x229c45888711112) (w 0x380433484391156 0x130c5d283b5024e 0x9d406981310232 0x4760fb82c1053e)))) (q (q (q (w 0x49e0fb82750985 0x23d2098c4d714e1 0x18344fa8131135a 0x183409381ff1c02) (w 0x4760fb8275023a 0xa344e884250db9 0x7542d5838b0b52 0x14c2093c4d704d6)) (q (w 0x33e46c44131973e 0x24ba08ec0d3023a 0x2f2c23341d58e16 0x316a0fbc0e90622) (w 0x30040f9898d032a 0x30020ffc0d30232 0xa3631082759a3e 0x40a14fc11901a6))) (q (q (w 0x47414f82c181a6 0x4ec4b18d0a853f 0x3184297853108f2 0x1884069829f05cf) (w 0x2f1a08ec119023a 0xff430a8345073a 0x8ec5e089ad04fa 0x75c2cf8de103a6)) (q (w 0x1d64397801d060e 0x2fcc3ba84dd0c92 0x2dcc129803f012e 0x7fc5008c53086e) (w 0x24fc3278c0103e6 0x47408c80d318c2 0x2a146c341ff8b66 0x34c0ff8102853f))))) (q (q (q (q (w 0x2fcc68084dc83ff 0x40c0f98b73012e 0x47449f81ff1ad2 0x4c20ffc0d30232) (w 0x60c2c9851919f2 0x11e4278853103fe 0x47408c893f0a5e 0xa5c695431581a6)) (q (w 0x12cc38386dd0c2e 0x16ac2d78dc903ce 0x7e410b85d50b3e 0x84c2618bff0b9a) (w 0xb6c0f6868b03a2 0x94428c808b062a 0x1ec2c986a90386 0x5140c1841904c2))) (q (q (w 0x2040b88c550ade 0x3184327853103fe 0x34c297847909e2 0x47608c811d127e) (w 0x188417382750205 0x40e0698119023a 0x263408ecc551b2d 0x40c08c81f303ff)) (q (w 0x84a160c2c104eb 0x1acc1ee81310656 0x2534530827f0506 0x105c0c68d0b0d3a) (w 0x20c6c4808104ea 0x11e409d806b04a2 0x14c40a287830a5e 0x46408180d318c2)))) (q (q (q (w 0x34c67c88f70c32 0x40c48a82c111b2 0x248c13a87728277 0x4ec069864f028b) (w 0x18b434e40d38206 0x8cc0a2413b8766 0x34e081811901a6 0x40e00c84110f31)) (q (w 0x105424d86470a69 0x311c3e3807c8233 0x40c08c84851732 0x40e2bb857501a6) (w 0x23c444b80771181 0x24ba0a2c9071682 0x183c4a8863d04ce 0x20f4408888a831b))) (q (q (w 0x1a3471e4275912a 0x180c55781030583 0x1e6218acd2d0207 0x19c20a8bdf0292) (w 0x5045278798872f 0x101c5ef439b8292 0xedc06983970736 0xb8a1cbc31515f6)) (q (w 0x199440d439b9a1a 0x2472203c5c10f4a 0x90c20388f31636 0x50429a834908d2) (w 0x156428187990a36 0x104418a8afb076e 0x15dc5d687c700fa 0x321a1a4c0d30aea))))))) (q (q (q (q (q (q (w 0x2b41a3834f0736 0x1e642858149160a 0xe6e0698067082a 0x2eb41a48149068d) (w 0xc541db83970736 0xe5e5ff87c28693 0x248448b860f0ca9 0x87a203c6650737)) (q (w 0x219c4ca864301d2 0x23cc4268899123a 0xc0419284071232 0x128c14c84c907ba) (w 0x24ec1b8852d068a 0x6ec28580ad072e 0xedc2bb8067082a 0x30ac18a8afb0206))) (q (q (w 0x92c12f410381a6 0x40c53e87c7068a 0x15dc2ba83b70692 0x1e6403384ee8207) (w 0x15d400880d30a16 0x2cba10fc3f90aee 0xc56615825f942e 0x1de42eb859d043e)) (q (w 0x4c26e8b73003a 0x34c0818d3d0022 0x40e2bb85750ab2 0x87e03384150f31) (w 0xd262da804f08c1 0x2abc203c689193d 0x40c285879902da 0x1a24653441781a6)))) (q (q (q (w 0x31e457f878b155e 0x40c2bb841707f2 0xe245528688882f 0x63c242849b193e) (w 0x106600c85750a16 0x9040fc85ad1071 0x9dc3498a2b055a 0x1a041a7827d0502)) (q (w 0x16742ea8ce10d12 0x2ffc1978c85191a 0x115c0358ca70712 0x31e4283813f08aa) (w 0x10641fc84151aea 0x40c0698417160a 0x9de0818c9e8483 0xe26248848b0b09))) (q (q (w 0x90220bc3f50981 0x2ac2120c2770582 0x29ba13bcddb156e 0x90469e80110026) (w 0x40e2bb85750206 0x181a120cd3d1af9 0x1a043428119050a 0x12b41f641199c7a)) (q (w 0x10662d489168583 0x40a210ca7d0f8d 0x1a3408c41038d2a 0x40c48d8c8101a6) (w 0x46631b83ca8207 0x10e66ed82770c0d 0x2962233c0e9020d 0xc4403b44918636))))) (q (q (q (q (w 0x1374597809316e6 0xc2c14940779c36 0x2e645054293834e 0x5043cc83f9043e) (w 0x329c06989710a62 0x25c4069879907f2 0x87e08185310282 0x14bc6d8849b1c15)) (q (w 0x9142e044a39342 0x213a256c60f1c8a 0x9d425688f508ce 0x1c3438c86cd0096) (w 0x167c0e181e70e0e 0x360c0a280cb0946 0xd145b383b7042e 0xa0c056846904c2))) (q (q (w 0x2ffc2ea8a8304f2 0x142c2978147157e 0x14c4145837d1342 0xb6c19a843d09ea) (w 0x40c10f80d3125a 0x1ef43328cb88197 0x343c0e841459b36 0x514009821103d6)) (q (w 0xfec23884750692 0x142c0698db1125a 0x14c40a3852f0ec6 0x9e66878c3a828b) (w 0xd24114c2291a41 0x7b425d8af7050e 0x360c7058485049e 0x514034837904f2)))) (q (q (q (w 0x14c46d88763028e 0x87c069892d0a5e 0x32e06586030206 0x26820a2c3b71c05) (w 0x87c06583f9145e 0xec411482d886f3 0x7b41a2828715ee 0x33446ca8279049e)) (q (w 0x180c069841514fa 0x87c08180cb06f2 0x2b4149889c8197 0x142c463822991ee) (w 0x24b4428890d0516 0x87c0818c8101a6 0x9da143c0cb1236 0x365446388510452))) (q (q (w 0x1054486828b1856 0x246c1438c8101a6 0x32e10f81030196 0x2baa098ce350261) (w 0x40c098421f8656 0x32c64f422981a6 0x1f544f987d284ef 0xcbc10a8cc104f6)) (q (w 0x20c032814b002e 0x115c22a8a87151a 0x141c2978d4312ca 0xfe408185310516) (w 0x34c11480cb1aea 0x142a114c0cb193e 0x32c081828b0f9a 0x9dc0698229125a)))))) (q (q (q (q (q (w 0x327c6ba84388207 0x40c0658229082a 0x32e065815101a6 0x141a081c0d31b82) (w 0x1aa40b181b9022a 0x12ec2c8859308ca 0x2a1c028808309c2 0x193c29786030206)) (q (w 0x32c2b685170a62 0x1a3466640cb81a6 0x21e414988728207 0x45643e883b10de) (w 0x4545d58d311115 0x23da08ac9270f42 0x22cc463889d071e 0xd0c2ac8115822a))) (q (q (w 0x25046ed4151815a 0x63c23c81511b5a 0x140c285851b0206 0x97a0a8c0cb01a6) (w 0x6e606985030a36 0x137406581f316e6 0x15d42ac80cb03e6 0x25dc68842298aee)) (q (w 0x27743cc807d00ca 0x97e281851b0a16 0x1ac1f182851a39 0x45406682c51616) (w 0x15d42ac834904be 0x140c28d81510aee 0x11e424080ad01a6 0x142c0c784170ec6)))) (q (q (q (w 0x1a34065862d0452 0x7c4248425f8d32 0x2a04367853d165e 0x34c281851b04be) (w 0x8a40a885770aea 0x182c2408d2483e3 0x19e03380650fce 0x93603e824d1819)) (q (w 0x32c0698349174a 0x105c03585770aea 0x63c24084790ec6 0x30ac6d68db10a16) (w 0x54406580d303e2 0x249c44241518452 0x4c4069418f9256 0x52a0f8c1510263))) (q (q (w 0x1da114c08103e6 0x51c6f38d970762 0x16ac26140778196 0x376c657860d04bf) (w 0x11840fc822d008a 0x3ac21d821303a2 0x5a403d81ed04a2 0x1ac056822900ee)) (q (w 0x30ac6d68db10a16 0x14c423c876303e2 0x34c49f8c610a5e 0x8e203bc1510196) (w 0xc6c2d64151865e 0x23e44298887113e 0x222471b85ac83e3 0x7c433488a7107e))))) (q (q (q (q (w 0xe2c18d835883e3 0x214c443889f03ee 0x20d448788b511f2 0x420fbc9210f76) (w 0xea13bc98d18aa 0x14434883f11a22 0x146c07b89410d02 0x32c20885770aea)) (q (w 0x1a34342427b81a6 0x11542838b0d050f 0xb6603b827b01a6 0x1f418dca2f1a21) (w 0x33ac4b78b728693 0x249c1a484dd165e 0xd6418d878286b3 0x282a18dc41107f2))) (q (q (w 0x336c0494359961a 0xc6c31684c5012e 0xcbc1ac850708ae 0xd0c081827b05b2) (w 0x1dc2bb857507f2 0x334a081c0d30196 0x9ee2bb857503e6 0x15d469a862d0691)) (q (w 0x1044081827b0aee 0x32c03b83f901a6 0x1ac0ca814a8207 0x6540b38a0a832b) (w 0x34c20a83f90196 0x59e081853100ee 0x215c41c86d110b5 0x6561708d4903c6)))) (q (q (q (w 0x2ab4298823502cd 0x40c20a84110196 0x17320b3c0d300ee 0x4c12b862d145e) (w 0x10441fc80cb1b0a 0x8d60b380d300ee 0x33da13dca2f169d 0x1342d088070cd2)) (q (w 0x3ac1fc851b07e2 0xc6e6ab853085b3 0x8ec11e82cb065d 0x115c28341e983d2) (w 0x7dc40581e9047b 0x18342d581f9006e 0x5c41fc84c304f6 0x105418d826101d6))) (q (q (w 0x315408182d8806f 0x34c03b823502ce 0x36401b41e98196 0xc6c0328cc703d2) (w 0x59c11a8c5500f6 0x40c20a84110196 0x40c57480d300ee 0x6546bd40378196)) (q (w 0xd3c55a80dd10aa 0x249c2ce85d50d12 0x231c1cf8b5881b3 0x22144598851113a) (w 0xcbc06c8103921a 0x20ec62f887281b3 0xb8a0b3c88310fa 0x3640b3845718d2))))))))) (q (q (q (q (q (q (q (q (w 0x17543448051069e 0x40c1fc89270b3a 0x1dc0698343160a 0x440f98559002e) (w 0x32c2ba80370aee 0x34c582803680a3 0x16742f28d3a81b3 0x2eec436410389e6)) (q (w 0x8ec683823c82cf 0x105420882bf055a 0x6540fc81f0832b 0x24d40f18167058a) (w 0xfe42ce85a103a6 0xecc1fc81031b7e 0x331c31680170206 0x440f9805101b2))) (q (q (w 0x32c2ba80370aee 0x14603b83f901a6 0x28bc06cc9390a61 0x1440658037082a) (w 0xde03b83f901a6 0x28d2028c68d1411 0x93417981bb07c6 0x1a3434c80451856)) (q (w 0x9fc142828300ce 0x18b403e8d110c16 0xdc02885770aea 0x34c03b8411082a) (w 0x32c0288cd30196 0x34c03b841107f2 0x40e2bb8575006e 0x2c140df816f1281)))) (q (q (q (w 0x34c1a18ddb156e 0xa0c51c4167819e 0x1ac590816f850a 0x3ec055852d027e) (w 0x33c008862d160a 0x32c2ba85770206 0xdc0698077082a 0xbbc0f58332819f)) (q (w 0x25043b480d705e6 0xa2c6ed8ab71856 0x126429840fb81a6 0x1f4688860b0506) (w 0x2ba404081f30c5a 0x34c208841501f6 0x8b41f841038196 0xbcc0e882130a02))) (q (q (w 0x9440f6894d05da 0x1ec18d80eb00ca 0x2ba41fc8bc118aa 0x34c208841501f6) (w 0xdc06781030196 0xfe45e0419580ee 0x104420a80fb15d2 0x33c08180d30196)) (q (w 0x97a081c077006e 0x9440f681d103f2 0x40c62a807b0636 0x2ba407d81950c1a) (w 0xdc20a84110196 0x3ee0698077019e 0x40e00b894f02cd 0x40c06c816f0c15))))) (q (q (q (q (w 0xdc07d80cb019e 0xde0698077082a 0x20431680670451 0x28bc68540679782) (w 0x19c0c185950d16 0x24fc28b8dc107f2 0x34c327853118c2 0xdc2b6852f08f2)) (q (w 0x29c28340678196 0x34c298851700ce 0x1e0201bc0370ada 0x45435382c90766) (w 0x2b458681650696 0x140c3cc850b0a36 0x19e01b855901a6 0x90203bcb9d006d))) (q (q (w 0x15d401b881300ce 0x8444ed40678aee 0x1f1c12a834f1a2e 0x15dc2ba8813076e) (w 0x327c01b862907f2 0x104403e80371026 0x35e2065c06701a6 0x196c2278609128e)) (q (w 0xb241d980290cc2 0x105440980cb0d4e 0x18a40338b4901a6 0x19c1fc82ab006e) (w 0x15dc2ba80371026 0x2b41cb8c8280cf 0x34c49680371026 0x33e03380cb8a16)))) (q (q (q (w 0xecc1f282e907c5 0x142c06786a70592 0x34c49681bb006e 0x33e0338dad0aee) (w 0x15dc01b881303f9 0x34f400987790aea 0x33e2bb8575019e 0x113c0f588170665)) (q (w 0x35e424c8bef05de 0x31e46158aff0f16 0x35d45a480371026 0x1054208807d0842) (w 0x19c2ba857701a6 0x33c1fc82ab019e 0x15dc2ba80371026 0x126c40b8aec80cf))) (q (q (w 0xedc1a3848509d2 0x204c0698149188e 0x4403b8019006e 0x33e2ba80670aee) (w 0x8ea06cc0671b62 0x5bc58b40fb809a 0x35e409f806b0586 0x33c20a8c79188e)) (q (w 0x4431480d91692 0xdc2ba857700ce 0x33e098806781a6 0x146c232804d08b1) (w 0x9f458b850681b3 0xdc0698345050a 0x40e6ca8cd1049e 0x33745878afd0cad)))))) (q (q (q (q (q (w 0x24ac4b74131924e 0x221447b8851113a 0x2774081839d0262 0x2a1c25d84e301b2) (w 0x204c014852f0a62 0x34c06783f9006e 0x25c407e40d980ce 0x14dc4b88d7e8207)) (q (w 0x36467a86290c4e 0x104403380371026 0x1de03b80d3019e 0xaaa06cc04d0f2d) (w 0x34dc3138537028e 0xfe440983b10d3a 0x4c601b86a7088a 0x26fc32c82cf0c11))) (q (q (w 0x1a9c67a8a8709c6 0x1dc0988c9e82cf 0x19c01b8813019e 0x30bc6d98a7c80ef) (w 0x33e6878279058e 0x1da098c3010f85 0x2b409840cb8196 0x29f40f682f305da)) (q (w 0x204c20a8cd11b2a 0x30ac03380cb006e 0x3112098c07701a6 0x52c0f782cd002e) (w 0x7ac24c414b80d6 0x20c0a5813f1992 0x1e2a0a5ca87010a 0x52c19982ef0fc6)))) (q (q (q (w 0x20c0698415006e 0x141c22b8d75150e 0x30ac06581311aea 0xdc014852f0a62) (w 0x32e03b806701a6 0x13c313864b1489 0x1d6c34e83e31b06 0x11141d88371028e)) (q (w 0x34c49680370d4e 0x1184168804e8263 0x13a424d84750cc6 0x13c6028bc2809f) (w 0x14c455f8131036a 0x24b46d680290a5e 0x32c35380d300ee 0x14ba027c067006e))) (q (q (w 0x32c027841502ce 0x204c069802900ce 0x2764597404f806e 0x118423184c90a36) (w 0x386c04987750082 0x7cc62982771a7a 0x34c01b8029009e 0x19e2bb85750ab2)) (q (w 0x2dda03bce3501a5 0x2b408a40cb827e 0x19c2ac80770a16 0x2dac0ee8b2280cf) (w 0x1dec2f785f1171e 0x24941b0859d05c6 0x24c39780310eb2 0x386c36784dd012e))))) (q (q (q (q (w 0x314c13b843716e6 0x204c293829503e6 0x156401b804f0b72 0x10441fc85770aea) (w 0x196a03bc0d300ce 0x4564b1806b0586 0xb1c1088453047d 0x18942ea829f1526)) (q (w 0x6fc19780cb00fa 0xe4c03384110aee 0x1a3408a881300ee 0x18840698de50052) (w 0x45407b8037009e 0x13c6f286210d1a 0x19e01b80d30052 0x1dc01b88131a69))) (q (q (w 0xb0c58b406780ce 0x169203bc96300d6 0x1754199804503a6 0xfe422786591526) (w 0x45406b8dad0a0e 0x37943108c2b0d1a 0x19c06980370052 0xabc1e54045809e)) (q (w 0x16742ea867b162e 0x13242308c1307f2 0xc8450c81a70b16 0x48a065c0130eea) (w 0x2cbc06a851b037a 0x24c3ba84c10196 0x1eb470d86cf0026 0x19c0228a811a7a)))) (q (q (q (w 0xa402786211026 0x15d42ac80d3006e 0x113c28340458aee 0x45433087810a16) (w 0x379431082c90766 0x19e01b86a701a6 0x17540f18c0f1bc1 0x6e41fc859d0b42)) (q (w 0xdc5b980290d4e 0x32c18a853c8197 0xa4033862116e6 0x19c26e803701a6) (w 0x15642ba8577008a 0x11601b8029009e 0x13c0f9808102d2 0x1f4517862480cf))) (q (q (w 0x37942838077027e 0x7cc1fc8081167a 0x14c40278c610c42 0x34c0338037008a) (w 0x114146803680cf 0x204c367869b009e 0x11401b862105ce 0x116027893f00ce)) (q (w 0x2faa027c3b10d35 0xdc022856d0d4a 0x2344470403781a6 0x232c57a88e2808b) (w 0x1672033c8dd11ce 0x32843bd80670e1e 0x1eac04588751b92 0x35646a2895f19ce))))))) (q (q (q (q (q (q (w 0x1a14340834f0baa 0x32543328ca080ef 0x156401b868d00ee 0x1704160859c80ef) (w 0x32e33688b08117 0x77443540d39232 0x28c452589f30c1e 0x237445c88e30bae)) (q (w 0x22a07bc7db11c2 0x1ab427f82450c22 0xdbc4e880ed0e32 0x144438781c11706) (w 0x27cc19a8baf0a1e 0x175c5a885e10882 0x10c208aca4b03ba 0x2c7c26789d10e76))) (q (q (w 0x1e9445d8a3b0caa 0x100c08a88f111de 0x27cc22085e116a2 0x34fc07b81238bae) (w 0x29d459386f28263 0x1ebc4848e2b1706 0xcd469f813111ca 0x274407688628263)) (q (w 0x144415b8a5118ea 0x324c2d48b1f085e 0x21e432885ab0716 0x1e74506887310fe) (w 0x22043e4878910fa 0x51e69f813110ee 0x274436e841f1135 0x2e0c593897b0882)))) (q (q (q (w 0x246446288831226 0x1fc43d9890b11ea 0x34fc144814711ce 0x3bc10689508297) (w 0x2d141b788ad0e26 0x1dbc6ad8b830cda 0x59e0ee8baf0a22 0x22ec38783171675)) (q (w 0x2d440b387df114e 0x292c4f98bb70882 0x3de69f80f70bae 0xc5c1a884cd05c5) (w 0x244445787eb1706 0x1fb448488f31186 0x34fc07b88e50f5e 0xa240a580d3152e))) (q (q (w 0x59e57c88a481ef 0x2d144ab8c250b09 0xcb449981c903b2 0x10bc58f841f01de) (w 0x156429380f682d3 0x1de03b843d006e 0x1d2438f82450115 0x178400180570db2)) (q (w 0x20c43db896b0882 0x247c2eb89150c1e 0xa24293850f0117 0x23a42ac88f7163e) (w 0x231c06d8335006e 0x1dc48d890d110a 0x19b44554077806e 0x25143bb858a82df))))) (q (q (q (q (w 0x22820c1c4d70846 0xadc00741958cda 0x284c31e8c7512aa 0x10b42eb860f12a2) (w 0x2c7c2f0897b11ae 0x2604033850f0a22 0x1144af87ab1942 0xadc33f400f9a7e)) (q (w 0x284c31e8c750e72 0x27cc30789510536 0x239c47185d71496 0x11647088e51172) (w 0x227c033c97b1839 0xdf414341b5922e 0x1dc33281b50373 0x22b40338888836b))) (q (q (w 0x6d40ddc66d00cf 0x262469f89f30806 0x1dc16d80450a22 0x32a0dac0370ab2) (w 0x6d433289210372 0x76c2cf41b580ee 0x2de419685e90373 0x6f621680f101de)) (q (w 0x2c7c4bd8b271132 0x246448488c31222 0x143c2888baf036a 0xb6c14480451312) (w 0xdc2ac8d3f00ee 0x10c415b8c4280ef 0x175c20184cf0c7a 0x2c7c51d86550716)))) (q (q (q (w 0x1e9445d8c8d0dbe 0x237447788f311ea 0x34fc03b88f10f3e 0x254203bc0370ab2) (w 0x13f20dac97b08a2 0x1cfc060843313fa 0x143c49986e10dd6 0x3bc0788a17175e)) (q (w 0x2d7442e41bf8a22 0x23a445c88a510ee 0x228c403895a83b3 0x7a4336822483d3) (w 0x383a0ecc03703b2 0x2db41cc41e98a1e 0x1dc5b68c8300ee 0x2a8c16381d883e3))) (q (q (w 0xa431485750d3e 0x7c464f81f100ee 0x1dc5e989a483b3 0x136c63f41d983b2) (w 0x15c4ab87511266 0x6e20f8c5e10882 0x24cc19689570bc6 0x227c21780ef01e2)) (q (w 0x245c4878b1f0bc2 0x7de144891d1192 0x2c7c6dd8bf51be1 0x199448488c30e0a) (w 0x14445d78d3f03ee 0x2af414489890a1e 0x76421e86310ab2 0x2c6401b807716da)))))) (q (q (q (q (q (w 0x7c20fbc07716da 0x26241448a95163e 0x654287842f175e 0x18c469f8a8902de) (w 0x2f4c0b381d9087a 0xdc2ac807703ee 0xe7c0778c0882cf 0x22bc44088990a22)) (q (w 0x1ebc41488c31222 0xa242ac8bd302ce 0x327a0b3c1f700ee 0x27420b3c16703ee) (w 0x2c7c5b486dd06c6 0xb1c67641f18a92 0x1f9402689d71656 0xe7c6148cd7108a))) (q (q (w 0x2f4c43c889106a2 0x237445388bb11e2 0x36c0b38e0f006e 0xdc01481d903ee) (w 0x1cdc15d407780ee 0x254414d82670432 0x175c52589f30c7a 0x239c47181678c1e)) (q (w 0xef401b88e111ca 0x7de3518ab283b3 0x19b4456842d00cd 0x13ea033c07703ee) (w 0x6f40fec54b1452 0x244444c897b164e 0x2ebc4c480671212 0x7642888d3f0a1e)))) (q (q (q (w 0x34c03b85590512 0x227a033c07703ee 0x19940dac917036a 0x14442878d3f1312) (w 0x10bc0ba8c728423 0x144428785870202 0x2424488870509f6 0x8461de82110fda)) (q (w 0x3392109c6651241 0x15640ec80670422 0x19e01b80770512 0x285c078854b0351) (w 0x227c21785850b16 0x1994108c917121e 0xef42888baf0a1e 0x24243828584844b))) (q (q (w 0x19842648abd044a 0x18a435382c90052 0xa242ac80670c02 0x45a033c03700ee) (w 0x23cc03b82a703ee 0xdc371406780ce 0x3c4196850e80ef 0xbe417d820901de)) (q (w 0x1e6c4478d23061a 0x2294112c8b9102a 0x156446e88e30453 0x7cc01b80db0512) (w 0x10bc603422d80ce 0x229c444850f0a22 0x16a211ac7d1115a 0x2d3461b8b550c2a))))) (q (q (q (q (w 0x310211ec39f061a 0x167c2ce8b130712 0x8f42d48c570483 0x1f3c17c8b1f0412) (w 0x23bc45d830d073e 0x34a4478879f0fbe 0x34fc11a8d270a1e 0x16e40f980db0ce6)) (q (w 0xdc2ac828900ce 0x10b450a423d8a4e 0xe44838895085e 0x7c4f68b54849b) (w 0xe41a88c37166a 0x133c259863a849f 0x2c9c2ea8183037e 0x3c4127887f066e))) (q (q (w 0xc341cf82f901de 0xe43168289112e 0x156458f85111312 0x2d345b580f2837f) (w 0x21bc1a88c2905c6 0x144079c511124e 0x6fc217842d142a 0x34fc11a8989049a)) (q (w 0x16e40f980db0ce6 0xdc2ac828900ce 0x902028c0390a4e 0x10ac43c83370baa) (w 0xe7c3e782f90412 0x23bc4488b1f061a 0x18b402888f10f3e 0x36c3398d3f046a)))) (q (q (q (w 0xa2403385b903e6 0x14629380370ab2 0x10bc216830d178d 0x23d4489889b1a5e) (w 0x34fc11a80510f66 0x16e40f980db0ce6 0xdc2ac828900ce 0x1ea2028c23d0a4e)) (q (w 0xce40d481c916f6 0x249c4398bc71706 0x6fe499888b0f2a 0x2c9c4a081530379) (w 0xcb44aa81bf066e 0x3bc078842f085a 0x222c4608511142e 0x22fc45d8795118a))) (q (q (w 0x8d411e803900a2 0x18b42dc82890a4e 0x7cc06d8d3f0ce6 0x8b401b855900ce) (w 0x10b450a80f280a3 0x8cc02840f3885e 0x8a446e405180ce 0x7c42f68bb0837f)) (q (w 0x2da42c283891716 0x22d46b18b1f0056 0x7c64c488ab1162 0x2854114c669113d) (w 0x262469f81f1045b 0x383c217842d15ce 0x130c0df81e90072 0xe2467741f18512)))))))) (q (q (q (q (q (w 0xac5b485850d86 0x358c0f4842f084e 0x1f4440488ad116a 0x34fc116423d9156) (w 0xe4217842d1312 0xa2411e84c303d2 0x1b8c7078ae70c62 0x8b60f986e283d3)) (q (w 0x36c02881e903e1 0xdc2ac806703e6 0xdc1a1822c80a3 0x28920f8c06700a2) (w 0x8b603380510686 0x143c4bd81bd0a21 0x84426a81fd047b 0x1fe444f850f0a22))) (q (q (w 0x248441a89170f76 0x10bc0788c7283fb 0x143c2888a170b0e 0x1f44456888909f6) (w 0xa240fe85490cd2 0x15241084241877a 0x143c2888baf0b0a 0xb2401486610992)) (q (w 0x156411682410d4e 0xd0c1de862d0512 0x7c403381f300a2 0x7cc02883431c1e) (w 0x185c2d5405180ce 0x3c449b8b27037a 0x19e077842f085a 0x14442878031163e)))) (q (q (q (w 0x1d6439784dd0ab2 0x44009803717da 0x7c669e85770aea 0x1e1429e8b8300cd) (w 0x144428781f10126 0x1d6439780310ab2 0x13740098d3d0022 0xdc2ba857717da)) (q (w 0x2c9c52f8ae083e3 0x2e0c28880ef01e2 0x745e9853d060e 0xc42ac8b7303e2) (w 0x34f400887590e5e 0x15dc5f684dd0026 0x386c33980370aea 0x15d42bb80971502))) (q (q (w 0x55c03341f180a2 0x13ec288850f0b0e 0xfe459c84608423 0xa44e384f917e6) (w 0xc401d8211003a 0x4402087590e5e 0x25c01b8bed0026 0x1b3c6fc8b730083)) (q (w 0x137401b855903e2 0x4c69e80111c36 0x1462bb857500a2 0x2c9c4ab858114f1) (w 0xd4c1e241f19162 0x8b66f18a5112ae 0x2d8406081c513ad 0x1bbc02a854709f6))))) (q (q (q (q (w 0x98c19d42418dae 0x2742128c353078a 0xbe412886d10482 0x1b7437e813503e2) (w 0x308c6f186d71266 0x158c1868989175e 0x308c11641f18ac2 0x4c212acb27045b)) (q (w 0x3c4738045087a 0x18a434f869c8263 0x10b4217846a84bf 0x149c1de813084c7) (w 0xedc12f81f30512 0x22e2098c03700a2 0xedc12f813103b2 0xdc144805103e6))) (q (q (w 0xef414481be8263 0x4c401b88e911c6 0xd0c30081d88263 0xdc14481311172) (w 0x774435859c8263 0x11452585d7176e 0xef447087db102a 0x238c47288e70c1e)) (q (w 0x7cc1db825f03b3 0x97e144803700a2 0x14bc13bc76318b9 0x274c21d88cb009a) (w 0x2854158804707d2 0x348c18687cf0da2 0x1e6c042888f15ae 0x158c37086c911c6)))) (q (q (w 0x158440a82890fb6 0x3ac1de88e10262 0x23a412f88a500a2 0x324c50a4047806e) (w 0x97e34f8aac8263 0x239a023c051008e 0xd0c30088e502ce 0x238447180471172)) (q (w 0x52a023c0370512 0x3e144800f087a 0x15842208b8312b1 0x2444483887f0ac6) (w 0x297 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,14794586003383372529668),(5,140754468511931),(6,292766964886396967),(7,326709956706762329544092470221666461106263),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,270246767524896803),(17,18611159567480911990221438536504410133),(18,188186834760201105790816354310),(20,16175145179),(21,68725986992196),(22,1153043564290695358),(23,18777313034759424133576833969275584516),(24,106663500726279),(27,1794261),(29,106663500726409),(30,106663500767378),(31,113261375971486),(32,36391795041363753610337862578193752119),(34,594281949282526201460137033780),(35,9335061428021832114260),(36,145140366901257),(37,145140367032329),(39,7600927858111456460925),(40,15034212571),(43,15089778950057228369924),(44,1058450378587398298),(45,959366237774971033),(46,2535600811265553229930334355849222),(47,2535600809754395955412047551840260),(48,3578961115063435575316),(49,16118471665027722502496899308154044420),(51,1260132316170805863142604788109206274128789508),(53,13691617436),(57,14942214005766452543494),(58,292766964819337252),(59,138553163464788),(60,562985691240636452),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,831929559901820997195992203296),(68,113262516822174),(69,39879274027646286761844073456969564188),(73,927847088032825408),(74,116560715817044),(75,113261375897702),(76,139100771754020),(80,1270064574820999191),(82,106663500767381),(84,106663500800151),(87,270246767524782099),(92,562980743303897113),(93,68725181227033),(96,10182836931263069331474),(97,10182981046451145187346),(101,131953878499435),(103,328071750747896491133785790964051609985170),(105,131957100331120),(108,64382716246792943017574548),(109,1008926727282835576),(110,8560118005452407849096),(112,1062978718233215141),(117,128108004597946),(121,1177091278429653811970008373507479593071664436891736915972),(122,10256777031044749778962),(123,326709956706762329543834193256949576581192),(125,70125113921492577663877273),(126,10604437650),(129,999919526350143639),(132,653661660588331639428962574361),(138,304924073757739568465836170770719885869072),(139,12483125334),(140,34156249946124945677811744),(142,8670956116224131842168),(145,21925022504793709994706569633714993916435132432400),(147,18777576760563305625786658455459774468),(148,7969822190145497145480),(150,9445813958307418218655),(152,164714944563979873228935272135920806051844),(153,1270046982970499095),(155,14757800614821955338267),(157,1153050712122859695),(162,103366643802285),(163,2676407965341797003625205515776668472485412910),(165,2609492111138543014598026569354680443984723972),(168,574462213309378542743309287576),(170,981897980142665818),(172,102266125508775),(173,3431387164674863005725),(180,5172926508575579578770737886144487167161043982282319728787460),(183,123157785436256),(189,981901275388715101),(193,10323059685935401072495588114324082314340445765636),(195,50033617788953),(196,210470662862764518648861294598),(198,722991139082044855525206032421),(199,12886376505),(202,105565599391808),(206,118477608298068373619736582),(208,53332421566534),(209,436900847075696665),(212,193137990638882247014594314246),(213,10625756950164884652056),(218,5111474263406066120340132124033028),(220,7248125987),(221,460547850716560656763512291332),(222,10323003920458451389989735423097688210424880742404),(223,524944611959076526363637350446),(224,15033917536),(227,7600923345164905734203),(231,14462675234789779685392),(234,119989687873757699518029861),(235,68727060471849),(236,594281949282526143735575093294),(239,382841706212925469),(243,10773132750418941878306),(244,5111763974926824682827090116943966),(248,21924598693979791527242311585028744853290976919570),(249,129207314636975),(250,7859159753297432445081),(251,16980123835),(253,463924094040727625),(254,41875550200164344276721822897449467950),(255,1058466321506091128),(256,1135017065582485542),(259,62129319567395),(262,10846928735012546469922),(263,10847144907794660253730),(264,153824745626336408367410609131127201382404),(265,138554572144747),(266,11678310562),(269,92796677174373202453330539077414905488675096538169348),(270,68723235266605),(271,65289410719595254227607702),(273,58034637911416916545019912),(274,4300346241523046211910294605094958),(275,77378373754329416634466457),(276,16911917110),(277,460536666566192133118213062684),(278,4382250253265745382847603369402527911329710084),(279,391847256200241171),(280,954869236425367636),(281,16980517099),(282,460551175225702647240203812880),(286,153824745565471843559021556800973875232772),(288,6076829151735839880060143715080153567661664468675996841721860),(291,761933),(294,4543559361724910961001947161821188),(295,380851211911278796573069536892758458235551868439169040098072484511748),(296,2398355985198490165274),(298,4382250255259729358343962897592727232105725956),(299,1058459173606678686),(302,12483272758),(303,139104395968731),(305,255044061059602535053017612292),(306,1080966172331425828),(309,62129789599789),(314,67706930132721471561302024),(315,594281344819616400200514977928),(316,999919526417490095),(325,139103120875713),(326,1085496717712515259),(329,3579060199205053341716),(344,7822176148620734611512),(346,30789882634260),(349,11215908654132681343016),(350,11216124826914795126824),(351,71939757092565227463319718),(361,1058466322647097531),(362,1080961229026328744),(363,1080969475564880044),(383,309514329408655927135516622854),(385,292768064330965014),(386,391847256133115929),(388,4169256927623446454313),(393,30830486434547406045691932),(406,2089303612203088261587729672962052),(408,20106662702720855225334605857175945220),(414,828761848245092437),(415,918840439003750548),(417,16980467905),(437,1071986469458370723),(438,2515206977083842388215272709423108),(439,210470662604424519479910858758),(445,986402131472122012),(452,53332622811205),(453,62129789739085),(458,14228742341),(461,1135039055815073872),(465,3578961117264740810783),(468,1135026959710658645),(471,5192893616666457123424463413010607),(492,8302034751047790502077),(502,1486237360290619461),(505,119860593516741),(511,50583239761987),(514,237713202851774099552496386054),(515,129758077092026),(518,11953868503918762827842),(524,138546787500102),(525,15053047628335269134382),(527,391848905400557599),(533,2454451367624149528023047069982773),(536,12027664488512367419458),(537,12027736546106405347394),(538,8191340768108928786603),(541,13826056386),(544,7181082669),(546,132506050896047),(548,9740241199025571037208),(549,5704810525),(557,72542633564363948510609444),(567,6693457641813151671963850465902659),(573,120410416103570),(580,1486240109874995269),(582,129205167055002),(586,16913350758),(599,16980386011),(602,7449796687),(604,139103993340097),(608,14966907074),(609,16912957542),(616,436900847008981065),(617,508967238213673033),(620,12396644407632502292552),(621,12396716465226540220488),(622,113261375897686),(655,5839118358),(657,77379554490085115948499137),(665,120410080534679),(670,927840490963058740),(683,20605224672615081920334336379657961476),(690,56630956449871),(692,237713202851774099552966148102),(695,8670983146620136554655),(703,72845197051658138817970329),(704,34155733500341276325027877),(716,8892344072204908503200),(717,1135039063197188132),(721,15905357860),(731,1541621604640814286538346875453444),(733,58337681405931763935813792),(743,1139513522209980564),(748,1067481766225600674),(751,1135020368748601468),(752,7181344845),(757,59929088598084),(767,140754468741339),(768,16980517057),(770,70125113998057619821199513),(781,58830784749615),(785,131957436268703),(799,5131729437421790239823887369437232),(802,1541621604640814286538346405691396),(804,8855364992571938938989),(806,76473450488750043196801213),(808,8855491096656617046064),(810,62129789821008),(824,1801508027783397434),(845,927843789497942141),(854,3187019),(858,16039862310),(859,7859218298442515480729),(860,14499438098204019703812),(861,292764765124861984),(862,14647012050793696116740),(863,14794631044877875544068),(864,11073986673),(865,15089787958356128956422),(866,70125667485964718849933448),(868,3252489),(869,696397),(871,1135020367473262716),(872,391848905669009433),(873,138553095848043),(874,14610163604140780027908),(875,14794640053176776130566),(876,14942204997467551956996),(877,1819522426292879418),(878,14351918195407746891782),(880,14610172612439680614406),(881,138552693702740),(882,1751968431882321978),(883,138553095847995),(886,3252501),(888,3350805),(889,2515281261344770740849067579015172),(891,3186971),(892,3219739),(895,563009333223759925),(897,16980476129),(898,9298212978621948969053),(900,3219749),(903,25692219556204164505796614),(904,3186983),(906,29319255323512129057988617),(908,3186987),(909,3219755),(914,3285297),(916,3350833),(917,122060489261253),(919,106663500726277),(921,3219781),(922,3252549),(925,3187015),(927,3252551),(928,3318087),(930,7248453705),(931,3219787),(934,1053947874042003513),(935,3285329),(937,3219805),(938,2515256503451195987853398637674500),(939,873800593164091483),(940,106663500726289),(943,3187055),(944,7821797832506932183096),(945,131956429430987),(949,1769982830391803962),(950,873800593164091450),(953,12483272824),(956,1053948976305422442),(957,544968543952085028),(958,131954281685163),(959,1080987070771192017),(962,16980123829),(963,1008926177526521949),(967,1080969476370210990),(969,932356736383549611),(978,131948845293654),(982,113261375897751),(984,131956026089584),(986,1139541013624758459),(988,46734210809923),(990,1135013769598091388),(991,7600923351763050021016),(992,106663500726326),(994,954869784503271508),(997,7248125993),(999,463906499706937385),(1003,12080996517),(1008,7084364968206871494804),(1017,1071986469458288813),(1019,119859250700378),(1021,14631256189),(1022,105565599539264),(1023,131957099724859),(1025,1080966173539663932),(1027,837768498012176421),(1031,292766415063523350),(1039,2271904730337821753430038127296518),(1041,8265118742702741332105),(1043,574471885896671213276527886505),(1045,1260139118661004635894923645913445309326950406),(1047,4612172442925433028637),(1049,4612194960923569881133),(1051,954876383519531092),(1068,102265856696360),(1073,14351864145614343290884),(1131,1080973869248602183),(1170,864790092622274615),(1171,105565196853305),(1172,864794493554991161),(1175,88255385108873683681992741),(1176,15033172059),(1177,14462598659850004201478),(1179,2089281327771555914135819929124868),(1181,869299194237984922),(1183,15772377295),(1184,139104127639708),(1185,463904850238169129),(1186,508966138030923824),(1188,1351788),(1190,1071985916615409820),(1191,1058467972920918175),(1192,62129588461606),(1193,1541621601013594069809542570573828),(1194,2089303614319446410256819423412228),(1195,14499483139698522718212),(1196,1582216129875072045039775274549252),(1197,5704851492),(1198,6174711881),(1200,139104396091548),(1201,132507057873052),(1203,60480052191273),(1204,17115270955029689704737737296297639940),(1205,72539976877387333704581138),(1206,139104261865660),(1207,391847256200241177),(1208,122060489056403),(1209,131406539481295),(1210,133713241975774695026109751330),(1212,56631224819782),(1213,6912925775),(1214,60480052191279),(1215,12080054277),(1216,5),(1217,60480052387913),(1218,76169706180129018990264405),(1219,106115422920858),(1220,696325),(1221,68725986992133),(1222,129207314800827),(1223,9298240000218908033109),(1224,1139515171880214682),(1225,77380144655278989020307616),(1226,8389533732),(1227,118761551667401),(1228,1071985916682657962),(1229,508967238280945743),(1230,8855365003568129228912),(1231,1085496717510803612),(1232,139104060137653),(1233,1139539911093215405),(1235,508960090515644448),(1236,279808000149081972489715122208),(1237,869297544769216676),(1238,60480052453449),(1239,61026653888559),(1240,131399223705648),(1241,436899747497435168),(1242,70124486727690471777525896),(1243,1736709),(1244,8120606725),(1245,1139516820946329748),(1246,68010047216050380687458440),(1247,9445818460806728720560),(1248,102266661724212),(1249,9445872496305608679618),(1250,34156176159148650839605280),(1251,56631157776457),(1252,50583239565337),(1253,60755311630180695435149465),(1254,959370086870974617),(1255,128655746375744),(1256,14315015698961427202052),(1258,62129588314185),(1259,544971292999589924),(1263,292766415063523360),(1264,128654940790836),(1265,391847256200241183),(1266,3578961115065449054239),(1267,382835107129638931),(1268,9335110967619948552228),(1271,292764765661667348),(1272,1135012671697256572),(1273,7584178244),(1275,16980517100),(1276,7248388169),(1277,56826302738952798155849876),(1278,51682885541955),(1279,139104396083388),(1281,7248453709),(1282,292766415130648598),(1284,140754468823221),(1287,164713781164942721221635172343550213931012),(1288,436899197473169488),(1289,508967238280683561),(1290,164713781164942721221635158832751331819524),(1291,51682885427225),(1292,436900847075991577),(1293,30789882683412),(1294,4169256925423215099912),(1295,138554572750960),(1296,15704997990),(1297,563012083210788909),(1298,16913268832),(1299,60480052191267),(1302,508960090515800137),(1303,1941572),(1304,7248191529),(1305,972894621258915876),(1307,1071985916682657955),(1309,62129588461638),(1310,927843789497942074),(1311,463901551636062230),(1312,8707921659766498492578),(1313,76473302905775407905489054),(1315,68727060791356),(1316,8389533764),(1317,7584178212),(1318,122608164495519),(1319,1613932),(1320,18776927656597554358921924727409786884),(1321,959372836052836505),(1322,53332421566486),(1323,864793393237581848),(1324,959374476796428341),(1325,999919526887129244),(1326,56630687899670),(1327,9774940820072153036500698411665818992525705265156),(1328,1139541563380416668),(1329,140754468872427),(1330,4169428084752130842692),(1331,19042647941986087101210644),(1332,46734613487686),(1333,508960089911664710),(1334,68727060734025),(1336,68727060938832),(1337,508966136890007593),(1338,7583735853),(1339,106115020071065),(1340,7583670308),(1341,4169428084752130941001),(1342,112162871140533),(1343,35737886433325),(1348,12483125350),(1349,116560715669588),(1351,15704178747),(1352,3578961118364051087389),(1353,9445818460806795616425),(1356,981894675970039877),(1357,981894677178040405),(1358,128657491050555),(1359,14630608950),(1360,292766415130648614),(1363,51682885640271),(1364,53332153065504),(1366,140754468716763),(1367,131957302050973),(1369,140754468479163),(1370,103915929772194),(1371,139101912670389),(1372,7969898772228406386757),(1374,138554170310740),(1376,119860995530836),(1377,3758530605),(1378,139104396058812),(1379,128657088274516),(1380,9445602264933326889115),(1381,92364748603448),(1382,1058450378654703779),(1383,129207516225741),(1384,30790016966703),(1385,8302034751047589240992),(1386,65289410679062857581273236),(1388,60755311598650549368701076),(1389,72846340934452039373889689),(1390,981868287690989591),(1391,10201383006),(1393,1153060608734486709),(1394,760201606302902028934430483999791542288530662150390202372),(1395,138551351525440),(1396,129207516225743),(1398,1135019818925662388),(1399,3578961118364319522841),(1400,14647174204573161676866),(1401,8633891473697612832933),(1402,508965588677877833),(1405,138554573144173),(1408,15705260157),(1409,15704998013),(1411,13422542902),(1412,131403384914083),(1416,970579147049783329211019296774),(1417,292768064398008357),(1418,1053955574180593789),(1420,16913350742),(1422,490928097672495149),(1423,436900846606229533),(1426,53332421550100),(1427,6510256205),(1428,1541621599501957116888347532460036),(1429,292768064330965030),(1430,7181017129),(1431,927837191354384408),(1432,1703910586891928834940339568640004),(1433,14315051718962084749330),(1435,508967236401635369),(1439,972894621258915881),(1441,35738154893329),(1442,118780540864369113610452996),(1443,382838407678042141),(1445,8861301564168602036473839121754099790638955413508),(1448,884741),(1449,50583239565331),(1450,1081701851094536381957766235719026983231864836),(1451,9298023806540972490790),(1453,4169428067158132719663),(1455,1081701851094394400135758054752536393450307588),(1456,1025949988098067842281918759070915489685356548),(1457,436900847075991583),(1458,139104395993275),(1460,436899747228819487),(1461,51682885148691),(1462,16980517051),(1463,15704219734),(1464,970574310756137012088499470342),(1465,113261375897654),(1466,14630756438),(1468,1260132313013666219597906757123945458846187524),(1469,53332622811168),(1471,508960090515800141),(1472,50583239565341),(1473,53332018634781),(1474,8670969634170040967327),(1475,14647093112288856678418),(1477,2292152470062705267505270049783812),(1478,117269973957713831009583108),(1479,436900845263757333),(1480,51682885574723),(1481,508967237542584389),(1482,65134463980601726161449550596540596230),(1483,9777116656828877504516),(1484,139101912670395),(1488,1139515171880214698),(1491,499930348118155272),(1492,50033483948100),(1494,112163139592379),(1495,712711),(1497,4543787174429467893747834472808596),(1498,7584202769),(1502,1342130966160039973),(1503,139104395993269),(1506,8043627195683057139858),(1507,2089303614319446441791364811325444),(1509,30790016950294),(1510,12482994262),(1511,725115278295793720),(1512,869297544567750809),(1513,16980517045),(1514,973050190465723346070513254404),(1515,15033409632),(1516,963140927015837300539846164486),(1517,118781131178193871429566468),(1518,8744810636617775857818),(1519,76169411041232688092774554),(1520,4169401045560502591513),(1521,14631256171),(1522,123709756489848),(1524,32644391713339657538371590),(1526,954876382378442836),(1528,959370087072440473),(1529,927851486079336520),(1530,68725651284013),(1531,105561236906009),(1532,2515281261344844527826462063067142),(1533,1724175665335251888982071854546948),(1534,277332120402480537225142599686),(1535,105563317805113),(1536,1058467972921122988),(1537,1541621604640814286542195166150660),(1538,112163139592373),(1541,1080961229026295973),(1544,436899197472923673),(1545,8560262142083779338376),(1546,1071986469458370735),(1547,139103321989308),(1549,4169450585156001128495),(1551,34156213124709237045862463),(1552,5704753181),(1553,382841706615603229),(1554,5704917069),(1555,138554170212424),(1556,544982288182976537),(1557,117111478722713),(1558,927847089173913664),(1560,122060489056415),(1561,14698373279),(1562,16980385980),(1563,292768064398073901),(1564,981897980142665853),(1566,59929893904416),(1567,51682885427231),(1568,1541591888941272553707278082113540),(1572,959372836119945369),(1573,14462751801482010001480),(1574,8670956116224131842134),(1575,562985691307745300),(1577,1058466322781266083),(1578,1058466322781266079),(1579,76468727554745440043253816),(1580,4611978786491785977888),(1584,129207516225731),(1585,139104060186805),(1586,62129655504975),(1587,64080189725060445274079378),(1589,20605244888168064547345541649697734660),(1590,14295400556),(1591,508967238280683567),(1592,274854729019061305799199555590),(1594,7248076835),(1595,8560212598639050645640),(1597,1269911),(1598,7971227162410973512882173492985860),(1600,16912416875),(1601,16913350776),(1604,139104060276923),(1605,15704498278),(1606,131957099511876),(1607,15704498296),(1608,64080005230591513344573586),(1609,60480052453443),(1611,1260141844076897085450833022281252627005095940),(1612,4169256925424154697760),(1613,153823748380749206129370996172214910369796),(1615,16913350842),(1617,508965588677615657),(1618,1135039063197548668),(1620,15704498230),(1621,16913350710),(1622,129758144225455),(1626,7600900822769125843102),(1627,71938096881094993976311974),(1629,1053941830285353125),(1630,846776247090618516),(1631,855787295844139173),(1633,131953878605936),(1638,140754468823227),(1639,986391134409572499),(1643,544992183921860649),(1644,1153052361188974751),(1647,1062978718233223341),(1648,131957099700278),(1649,131957099831408),(1652,1080992567657201732),(1653,7600923351763050020927),(1657,9445602264933327020192),(1659,1135006073419169829),(1661,579387977797812130688010534940),(1662,138554573168797),(1663,138551887888478),(1671,999919526350282923),(1672,8781713157804248031390),(1673,1071985916682657967),(1676,1058467972921270459),(1677,138551350878272),(1679,1085498367852109997),(1687,1080969471201894459),(1692,633893007081312119729128022171),(1695,15033155601),(1699,109957471723574),(1702,1153054011530395838),(1709,128657894359136),(1711,495234050795114205149765337240),(1712,118761551274137),(1713,9298167936026860560442),(1715,9298212978621948969028),(1716,123709353795737),(1721,105559961886779),(1723,72542633483240881168760885),(1732,1008923427942727861),(1733,70727768802648049156849717),(1739,113261375897720),(1740,9445782428162425692320),(1741,999919526887252140),(1742,918838790139060378),(1744,9445818463005819134128),(1745,1135017065582485575),(1748,837761897788293177),(1749,999919527491109011),(1757,8389304397),(1761,5719862363128656155833301779791891),(1763,139104396075233),(1764,843783),(1766,1058458075168858268),(1768,831929559901807478700528697376),(1769,436899746557730841),(1773,139104060276917),(1775,60480052404303),(1776,927837192025522216),(1777,35738289111057),(1782,10231593172695321704153828685558786582712783257604),(1783,97926459768530172717367365),(1788,67707668191693884584075357),(1794,72846082535912671397879968),(1799,16912957526),(1800,6510313489),(1801,4464404833902310891568),(1805,1008919577906888800),(1810,4442372646602786243496596137533586),(1811,1058448727910678691),(1812,544969643463712790),(1813,563012082338537525),(1815,17115575208501882678234295197388374020),(1817,139103993036956),(1818,117111478845593),(1820,32644133314793692962357254),(1823,10625756950164750401559),(1826,62129655570479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2176902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x279c15682af0ca1 0x2544286832d03f2 0x297a0b3c2891476 0x9ee44d88831706) (w 0x158c499876b02ce 0x3c0a5897b0382 0x4ac5a1807d0386 0x343c243892714b6)) (q (w 0xdf41c0837f0a62 0x25c413c834f1732 0xa2402880370a4e 0xedc19a83bd0ce6) (w 0x59e5d7898903e6 0x209448885e10295 0x2f6c2c081e68297 0x328c513827d9496))) (q (q (w 0x21ba141cbb51312 0x24cc386828317b6 0x2ebc4c48bb500e6 0xa0e2b183bd124e) (w 0x158c141882d04f5 0x2ebc0a5897b0382 0x9ee1de89271312 0x158c141cbdb1265)) (q (w 0x20a448489191102 0x52c4bd827b050f 0x18341528ba1001e 0x149c4c48baf02ce) (w 0x7cc1de80370512 0x325a007c047076e 0x2e0c045416789a6 0xa561be82788117)))) (q (q (q (w 0x22e19a808b0a1d 0x22c2b185610505 0x247c41887f50f6e 0x243448d8295110a) (w 0x14429381f3001e 0x21c2007c0470512 0x158c499866d17b6 0x2ebc4c4828901ee)) (q (w 0x183c5da8af512f6 0x26240dd85108117 0x183c5da8a3b085a 0x284c0c6820c81ef) (w 0x19b413285d718ea 0x158c039870d0e2e 0x356c04582db01ee 0xa243078951176a))) (q (q (w 0xef4510897b175e 0xdc00780db0a4e 0x8f444c408b808e 0x2ebc4c48289163e) (w 0xe7c12a40f79052 0xef43a688990377 0x3dc2b189331312 0x20a448488af164e)) (q (w 0xa24510897b0116 0x11c00780db175e 0x22e00780d3006e 0x8bc0f8824f0a1d) (w 0xe7c550841f168e 0x241c456889710fe 0x34e1de8927104a 0x16a42ab86351c25))))) (q (q (q (q (w 0x22541268b47073e 0x262441088ab10fa 0x3de1de8927175e 0x34fc28780f30469) (w 0x21ba079cbaf077a 0x24cc36d82830376 0x249c5d7898900e6 0x8be2b08563077a)) (q (w 0x200440289df1011 0x3dc079822f011a 0x1012046c98901a6 0x934287851312f6) (w 0x262448388211156 0x8b449940d3975e 0xca411f40f39312 0x234c43282af009a))) (q (q (w 0x108c2598b370c82 0x7c428780f3099e 0x212c0fc80f101de 0xe7c3688aa105f6) (w 0x22b444b8b27061a 0x37207bcbaf104a 0x215c194804d136a 0x13244f481d3004a)) (q (w 0x39c076858b107a 0x132441340e7833e 0x1f2c32183f910ae 0x29444ab85e90b3a) (w 0x351c59380e71266 0x1074216842f142a 0x14442878b1f046a 0x2ebc4c480eb0ce6)))) (q (q (q (w 0x36c02880d30b72 0x149c1448037008e 0x8b6201846e81cf 0xe7c50a800503e1) (w 0x47c17741f18ac2 0x9dc22e85210236 0x120423c843b156e 0xdc2978763072a)) (q (w 0x7c453d888d0237 0x158c2b080730db6 0x2ebc4c4808501ce 0x19cc2dc808d01ee) (w 0x3ac06d808b01a6 0xdc023800f00a2 0x315a045c5270512 0x2024321830d073e))) (q (q (w 0x2440478bb5100a 0xdc00780db0116 0x7c4131850e8117 0x22c444d830d1542) (w 0x34c045882d1226 0xa242938989175e 0x11c01b800f01b6 0x21fc0a58114801f)) (q (w 0x2ebc4c488251222 0x39e38481e68117 0xaec4a987231706 0x71431e821904ce) (w 0x2ed452585d70bc2 0x47e307895101ef 0x19c44c414b9312 0xa1c5c185110a1e)))))) (q (q (q (q (q (w 0x7040a588291102 0x26245d7808b12f6 0x8be1bb827880cf 0xa5411780671189) (w 0x11c144852703e6 0x8d6028825f001e 0x38a211ec28b0329 0x24cc44c80f10756)) (q (w 0x24444408bdb12f6 0x356c11e8829115e 0x2ebc4c4828900a2 0x2a2211ec03701b6) (w 0x2624144816f023e 0x47c3c288c2823f 0x6744f1411f847a 0x21cc4938bdb1266))) (q (q (w 0x676445880d1312 0x3bc2d7822d126d 0x672116c5630a1a 0x29ec4bd88b70236) (w 0xd0c46088a1117e 0x3c1448085023e 0x14412f8baf01d6 0xdc023823501b6)) (q (w 0x22c41a187fe808f 0x97c0078047118a 0x30fa007c23500a2 0xdc55e40478ac6) (w 0x67600781f3023f 0x1c1448e8a471231 0x199413e8920846b 0x1cc49982630e1a)))) (q (q (q (w 0x11c51389671686 0x25ec5d78989061a 0x227a11ec5a90b56 0xa2411a823d0cca) (w 0x9364e788c8847b 0xa941a2834f047a 0xedc359869d0c1a 0x52e0a58212847b)) (q (w 0x167c7158c210b6d 0x247448c840b0cfa 0x52c4148d670e0a 0x12540e0823d077a) (w 0xcd41448afb1312 0x3c02881f3006e 0x9b42cf414b833a 0x262461089d104e2))) (q (q (w 0x17842208bd48427 0x21b41948ad8847b 0x69c4e88853165a 0x136c2c68199034a) (w 0x13ec20480ad184e 0x178441a898909f2 0x2cb4067886c849f 0x221c1278b450a5e)) (q (w 0x24cc36e8751047a 0x243c44f80470d86 0x25c40f98289106a 0x18a404081030c62) (w 0x37244c483b700a2 0x7cc24a866512f6 0x33e02884451a36 0x33ec3a881a51ba1))))) (q (q (q (q (w 0x102c5b48bf50d86 0x1c1448e88c30812 0x33c41489091ace 0xdc24a8dc912f6) (w 0x14422286310512 0x3c0ce814b03e6 0xdc00786e2819f 0xc340dd414b819e)) (q (w 0xcc4436419d9312 0x118422e8521009a 0x8b4289841d085a 0x24cc3a4819d03fa) (w 0x2c9c023897b0d86 0x22d44c7889f14f6 0x26244908835121e 0x25620cecbaf0986))) (q (q (w 0xd5c5fa8b691012 0x9b4334822a8377 0x7f66dd89951c56 0x36ec4bd81bb1986) (w 0x200c6108549175e 0x1cac0ce8bd70a92 0x130c64f85b90efe 0x3c14485271312)) (q (w 0x14406780eb006e 0x2ff409841bb8296 0x227c46485610ac6 0x1eec3fc890f116a) (w 0x8b4717422b906a 0xc3405a8749045b 0x20244448ded0d86 0x15844c4866917ea)))) (q (q (q (w 0x152427d8baf0ac6 0x1ff4015840b0812 0x130c115825597ae 0x111464f85b903d2) (w 0x149c0a581bb0c62 0x33c01b800f0512 0x169c17e40cf80a2 0x284128414b8a26)) (q (w 0x36c0f98c828143 0x3e01b800f019e 0x2d4a067c03711ba 0x195471c81230afa) (w 0x48e0ef85d713aa 0x21e445d88f50f4a 0x149c40c87df11e6 0x97c0e081f30512))) (q (q (w 0x8bc49380cf001e 0x2c62067c051052a 0x33e06781f3001e 0x33c0078a8f114d) (w 0x22541cf88be8377 0x75436a41e99156 0x167c2058b130856 0x29842ea81530b3a)) (q (w 0x20404282571a22 0xe7c18688190f3e 0x8ae630807c83ab 0x14bc15f84791b55) (w 0x1a3c556422f8c5a 0x9dc411845c84af 0x8ba132c3950ec6 0x7e466b885f04ae))))))) (q (q (q (q (q (q (w 0xe7c17c81d50456 0x22ec44888f1061a 0x23bc47a88a70686 0x3c316803711ba) (w 0x144067825f0376 0x33c0078e0e8377 0x3e00788f70376 0x1952067cb130b3d)) (q (w 0x144c3ef41bb8c22 0x18f201ac039006a 0xbe2eb8655005e 0x255c30984b51265) (w 0x17846f18c23005e 0x292c58985d716a2 0x75633688888073 0xe7c4d784b501e5))) (q (q (w 0x8be2b0850e81e7 0x1b7443180ef0a3d 0x97e307897c84af 0x238c45c888f03b2) (w 0x2e0c01741d98c62 0x14f402384410c1e 0xbe6188b73012e 0x1b42b181150435)) (q (w 0x292c2f080391626 0xe66f18c23066a 0x1b614b860f0115 0x18f4159827b028d) (w 0x1b431885d713aa 0x14401784a50072 0x7044db8673001e 0xdc49380350a4e)))) (q (q (q (w 0x19c12f888a805f 0x149c0ec802f1182 0x2942017c0370c62 0x262431e863b184a) (w 0x30c404b4067976a 0x22e384827c80db 0x289c105803916e2 0x2ed4131830d12ce)) (q (w 0x28ec4a8897b16e6 0x1440368c310c1e 0x149c0e08673001e 0x784432406d9312) (w 0x52427d8c91168a 0x264449980ad02ca 0x74c1ce83a50b9e 0x225c0238a4b0072))) (q (q (w 0x7041be8673104a 0x24ca01cc9890a4e 0x289c10582630116 0x254451d80471946) (w 0x25d2045c60f176a 0x284c31e8c75056e 0x22c670859f1c8a 0xb6c01c860f12a2)) (q (w 0xe64c486310382 0xc344948ce11291 0xdf403684a50072 0xdc16d8631008a) (w 0x254410580f68073 0xe4460888b0c1e 0x1140e080351312 0xbc16d8631006e))))) (q (q (q (q (w 0xe661884dc805f 0x1f7c40c85270245 0x23bc01b88dd061a 0x11645d86310f4a) (w 0x63421887410e19 0x175c52589d50806 0x11451d8631191a 0x25441058039094a)) (q (w 0xbc46e889111e2 0xbe01b800f00a2 0x4c403885610449 0x229445c888f0c1e) (w 0x20543ed88e111c6 0x2f6c0c640398f36 0x24cc38485d71496 0x25444c480470416))) (q (q (w 0x1163078bb512f6 0xd40b78a8903aa 0xdc01781170072 0x20a43f68bf8805f) (w 0xe9417c4039808e 0x149c01c806d8416 0x244446189090ce6 0x10bc1174039866a)) (q (w 0x3cc002824080e3 0xbe450a89af1846 0x22bc1cf81310da2 0x244402380710072) (w 0x23cc46188990e9a 0x1ebc3f688291212 0xbe01b802f11ca 0xdc4738b6d1515)))) (q (q (q (w 0x22e5b689128073 0x26242d7850d02d1 0xbdc61b8b5481ef 0x52c2df80f70412) (w 0x1c402389891706 0x7240608b4a81ef 0x10b4286832d163e 0x1b7437489890b5e)) (q (w 0x255208ac0ef01d2 0x16f408a85a70f72 0x11c4c4814b0b7e 0x2db441680f700e2) (w 0x4565c18dc281ef 0x2e844c88af31c49 0xe7408a888306fa 0x24dc37c82fb0136))) (q (q (w 0x20b4434893312aa 0x259c5b683350a4e 0xdc07b85ab1926 0x3de03880471312) (w 0x2f4c499823d10e5 0x186c07b88c5101a 0xd403880471312 0xbc04580390382)) (q (w 0x2f4c462408b801e 0x22c07bc927061a 0x2db444d408b805e 0x297a045c02f0116) (w 0x2024438819503be 0x11c0658bd30cda 0x2a2407b8989006a 0x22c0ea803902de)))))) (q (q (q (q (q (w 0x2db408b4039805e 0xe6017803911ea 0xcd45938ac30de5 0x20a43d786730a4e) (w 0x23945e988811706 0x82c572408b806e 0x22c4578aa1101e 0x2f4c4408b8300e2)) (q (w 0x226448c874d1222 0x20a448488f31186 0xe447287af0fda 0xbe3398037005e) (w 0x28a01ccc311b2d 0x3bc05b86bf026e 0x1edc4b58a750bc2 0x149c02386311062))) (q (q (w 0x24345c180db066a 0x22e47b803711d2 0x2b427d854b00cd 0x175c2cf81d30b9e) (w 0x23a4486860f0fea 0x11c44288c7006e 0x23dc0458915121a 0x246c252803701b6)) (q (w 0xdc06d8039113a 0xe6028800f005e 0x36c01c8b6d123d 0x1a72017c037005e) (w 0xa2c017403992e6 0x764472402f80a2 0x1994022889e8117 0x36ec7228cfa808b)))) (q (q (q (w 0x8d45b4836506c6 0x114382891d1186 0x22c24a803512f6 0xbc3188afb0382) (w 0x327c0178b19006e 0x3bc060408b805e 0x1afc37782fb12de 0x308c065cb2717ea)) (q (w 0x45661886ce81ef 0xdea08bc00f00a2 0x14bc13081238282 0x40c1278b450a62) (w 0x20c3a5891d106a 0x1b7411e8887022e 0x1c4023861b1266 0x14441a890f123a))) (q (q (w 0x40e01a8989092a 0x33ec3a380b50459 0x13ec02383a516e2 0x15245fa8b271052) (w 0x102401180f7061a 0x20a402f8b2717ea 0x152401584fb0cca 0xc344c4897b0382)) (q (w 0x125429380350206 0x22c08f824d1956 0x327c0178b19005e 0xbc64f4023805e) (w 0xbc0118c8280bf 0x95c0778bca8047 0x22e36a89d10d7a 0x1a9c34e86270229))))) (q (q (q (q (w 0x247448b80451242 0x3c02887f9121e 0x9b467d40458762 0x11c72289950816) (w 0x19f4038889902ba 0x33a427d86651916 0x7042a4863115f6 0xbc0118abd008a)) (q (w 0x30c470d4103806e 0x242c353869d0c4e 0x4561d8800f00a2 0x16ac2018b53126d) (w 0x199444c8881008e 0xac64580711c22 0x319a08bc5491316 0x24ec1a281411976))) (q (q (w 0x183401b811706e2 0x338c1d886a70d3a 0x3c0228103022a 0xbc0118abd12e2) (w 0xbc58c803700a2 0x18140e582148047 0x8e011805e805f 0x3334600868f1345)) (q (w 0x19f2022c0510046 0x19244ca8e2b0c8a 0xdc5f686cf066a 0x26641298c0080bf) (w 0x291c1b280668207 0x13ec367864900be 0xdc5f684f91726 0x40c3068621003a)))) (q (q (q (w 0x1d6402085630ac2 0x386c39780311bf2 0x1b3c5b980150026 0x8c5c28037001e) (w 0x24fc022805112e2 0x17406540418046 0x543ac80310e5e 0x308c27d80110026)) (q (w 0xec4616830d073a 0xee43678037106e 0x540098e1b1bf2 0x3c3678b730022) (w 0x1041dc8037008a 0x11fc21a85d2808b 0x1440208697008a 0x24fc62640418046))) (q (q (w 0x7fc011800f0082 0x3ca020c023001e 0x82c07781310482 0x2a8417d8071008e) (w 0x1d641868c230da2 0x24c00e872f0062 0x440098e1b012e 0x33ac5b98a3d17da)) (q (w 0x9941fe88ca808b 0xcb42b0876107de 0xbec10580ef037e 0xc341cf82f90562) (w 0x22e447188a5111e 0x11a43cd881511c2 0x1bf409a825080bf 0xbec07780090116)))))))) (q (q (q (q (q (q (q (w 0x18fc2148a508013 0x2420184f907de 0xc346118b2701e6 0x22b448988971ae6) (w 0x262441289071182 0xc3410582f880cf 0x32e45f81e901a6 0x34e1cf83a517f1)) (q (w 0x46c132880708b5 0xdc4588a7b1146 0x120421d80eb0686 0x143a079c2330a5e) (w 0x4c410585a703e2 0x1c44c480d305f2 0xe7c6f140d3861a 0x16e418680f301a6))) (q (q (w 0xd403380cb0ce6 0x253c0e1805f08d2 0x10ec007804502e2 0x8cc29780eb0902) (w 0x10401180510686 0x21ca069c527006e 0x99402189270446 0x29ec45b84610236)) (q (w 0x1d8c06580d3118a 0x17c01a8067072a 0x253c0e180eb0876 0x3c240804502e2) (w 0x8cc1a1852f08d2 0xdc020802300a2 0xe846bb40438a4e 0x46c132808d10de)))) (q (q (q (w 0x226c4448a7b111a 0x19c021888b112a 0x253c0e1805f006a 0x120421d804502e2) (w 0x149c29780eb08d2 0x1042dc8037001e 0x1441a182330ce6 0x32c48340438046)) (q (w 0x169c2258126808b 0x14ba02fca6b0812 0x10ec02f88cd04ca 0xe7c5508acb18c2) (w 0x1e7c1a188bb061a 0x5c446e87df1032 0x23d447880eb114e 0x137444880370466))) (q (q (w 0x8c02088ef001e 0x8c574804300a2 0x3dc27d404380a2 0x22d46b18889061a) (w 0x17e45587911012 0x84c58f8a4704a9 0xe9449986dd12ae 0x2fd4038805d00be)) (q (w 0x5c427d84f90816 0x22d46b18889147a 0x22ac3c887d11012 0x116022889480bb) (w 0x3bc37c80a116bd 0xbec10582091266 0xe7c5508de31846 0x8a401a8071008e))))) (q (q (q (q (w 0xc34114405f9312 0x2b9c371805d00be 0x383c26186e3008a 0x22c40ae81fc808b) (w 0x1a9c6a6405d9006 0x358c02e84fa80bf 0x185c4be405d916a 0x1cac3bf819c80cf)) (q (w 0x149c490889f00ce 0x14407580230b72 0xdc02080430986 0xef4512805d0cd2) (w 0x104022805f00ee 0x8c293800f0b72 0x383c01b804300a2 0x177a02ec0410086))) (q (q (w 0x11402e83b50d36 0x8c2dc800f0a4e 0x2ba401b80430082 0x13e2007c02300a2) (w 0x3c06d40238312 0x89a007c0370082 0x11c4ac4041835a 0x2b0c5c18b2700e2)) (q (w 0x2f643a54043860e 0xe6c2f0804589b2 0x247418687f9106a 0x183c2d4842f036a) (w 0x245c464892115ea 0x20d43dd891d113e 0x1a9435486a1157a 0x14601b800f0af6)))) (q (q (q (w 0x366c0a2824b196d 0x2040428cb500fa 0x1761db800f0ada 0x16bc17e897b0379) (w 0x20a448c874d1222 0xd3c33e86650aa6 0x1740fc82a1068a 0xa242cf8dbb03a6)) (q (w 0x2bec01a8989076e 0x1a8455e856d12e2 0xdc00786a50d52 0x2c640288ca900a2) (w 0x112028c00f0d42 0x25ec18685e1036a 0x24841cd841913aa 0x20d448e89171192))) (q (q (w 0x1a2c02840459312 0x320c00786a1193e 0x3a028c00f0d42 0x1ca43a8405d8bfe) (w 0x178413384d90576 0x166c1cd863d077a 0x16a42178afb008a 0x1834144857b15ea)) (q (w 0x24843fc803711d6 0x245c44f88f90c52 0x248c10b891d001e 0x1a74314805d194a) (w 0x144007856d076e 0x1c6257800e808b 0x22a022c045193e 0x154c4bd8a0f074e)))))) (q (q (q (q (q (w 0x288c31d867d184a 0x2bec03bcc93144e 0x226446188f30e9a 0x23943d787ed1052) (w 0x19cc01b8c8b0cca 0xd141a786290c1a 0x15b41db869d054a 0x18a40228ce3001e)) (q (w 0x3c2b683b70d3a 0x362c440408d80a2 0x30a442740a191ca 0x28452588e71106) (w 0xf6429181d30a3a 0x14bc03e84971612 0x2eb41b883731b36 0x18a44b88037011a))) (q (q (w 0x1a741528345069e 0x144007856d076e 0x1145818045191e 0x283c1d38568808b) (w 0x10b4217861b04c6 0x15ec293889f0b56 0x1fe43dd8835001e 0x183c46488f90b52)) (q (w 0x146490891d122e 0x3c35286a90d42 0x1a744b986ce811b 0x15b402883b1025a) (w 0x48c2984051801e 0x198432c827f0a5e 0x30cc36784e50c4e 0x3c2b680510052)))) (q (q (q (w 0x327c022808d00e2 0x30c458a405180e2 0x3c02880450ada 0x2863328050811b) (w 0x274467d80f117b1 0x32e41487ed0f5e 0xffc32183bf178d 0xd941b180cb184a)) (q (w 0x306c41487af0cfa 0xbdc19685ae81a7 0x20cc0a583a701de 0x11ec06580770386) (w 0x154c2a88679199e 0x12940418c1b01a6 0x239441487ed0f5e 0x23cc44c8077806e))) (q (q (w 0x1aa4461867315f6 0x1d3400786a51232 0x11404680a11222 0x23600786a900a2) (w 0x5400880130ef1 0x19cc0468c9e8197 0x58c1bd408d80a2 0x9fc2cb852f0a62)) (q (w 0x139431386590cc2 0xa6007856d0052 0xc343398afb00ed 0xa447989111232) (w 0x30cc065889900a2 0xa6050808d008a 0xa446183b10071 0x3c2b680a10196))))) (q (q (q (q (w 0x327c0468c33008a 0x3202014c0510ce6 0xa6014891b00e2 0xe6007856d0205) (w 0x24cc5b0855112ad 0xbec10480f101de 0x11641782f91066 0x18ec4d68c2509b1)) (q (w 0xe436e860d0e96 0x306c022839d074e 0x25ec186800f0af6 0xf1431a8c928073) (w 0x179401c4045978e 0x1cbc018801d09ba 0x25c0498b730eb2 0x1b3c5f680150022))) (q (q (w 0xdc0f98c5318aa 0x14624985ea8073 0x12d46328c930012 0x3bc196850f0ad2) (w 0xbec105820901e2 0xe7c1868c2316ae 0x20d43dd87f9116a 0x245c47c88c911d6)) (q (w 0x154c4e84009913e 0x36ec1098a4703b6 0x143c077832d132a 0xe9436e85690a22) (w 0x1f444bd857b074e 0x25445388090f22 0x15a42874077915a 0x2f1c10580f1085a)))) (q (q (q (w 0x25ec03b82f905f6 0x1f4440488a7115a 0x19a4186857b0f22 0x15ec004825d0ffa) (w 0xe403bc5270013 0x3c35286a90d42 0xa401c8a1f006e 0x3c35086a90d4a)) (q (w 0x3094028863a811b 0x28600a899c80a3 0x236014893f0119 0x15b401c8d1905a5) (w 0x34e3188071001e 0xef4007803700ed 0x21b203bc07101a6 0x30141f182cb12ce))) (q (q (w 0x1440458b47110e 0x324c3fc87bb106a 0x33ca06dc261144e 0x6c42b780db0602) (w 0x18b456786cf02e2 0x227c2ef869d0c1a 0x245c45a88f91192 0x34c038803711d6)) (q (w 0x1de007856d00ee 0x36e2a98c211005 0xf92028c0510115 0x1441808da90596) (w 0x9846498a2701b6 0x6c466c856f0c1a 0x222451e8171076a 0x1f4440488a7115a))))))) (q (q (q (q (q (q (w 0x4ec03b88a50f22 0x18c406980710012 0x3c2b68527006e 0xa404680770cd2) (w 0x15b414680388013 0x33fa01bc071001e 0x82c4bd8adb0ad2 0x28145ab885301e2)) (q (w 0xc34630843b0da2 0x23e4464889f13e2 0x20d43fc8917116a 0x242bd85271242) (w 0xa4038803701d6 0x196a01cc00f0ada 0x742028c5f90fe6 0x4fc2ea822b1292))) (q (q (w 0xeec29882a3195a 0x1442b7899f0112 0x3ac66186210d3a 0xe4007856d006e) (w 0xde014808d0012 0xe649085df00bd 0x4ec0508c551985 0x3c2b680710072)) (q (w 0x17c66c804e80a3 0x4ec01c80510c42 0x3c2b68071006e 0x2ba4014808d0012) (w 0x26014800f0ada 0x2401481f30239 0xe61858850806f 0xde49180370ee5)))) (q (q (q (w 0x13e004800f0d42 0x24027805d006d 0xdc4c68be4806f 0x2600780290012) (w 0x3e0bb817505f5 0x1cc2b084290a1d 0x83c38987170d72 0x3e40d68ad88053)) (q (w 0x12845208c9e806f 0x137c28e846104ca 0xf5400886b715aa 0x26ec02682d1058a) (w 0xdc177838306e2 0x253464f40378656 0xe144dd82150552 0xbbc1c1837102b2))) (q (q (w 0xcac17881eb0656 0x10743fd8418809f 0x2434e8c770c1a 0xf607c8193007a) (w 0x6401b84c10059 0xf5c01e87ad01fa 0xdc417881eb079a 0x48416289bb067e)) (q (w 0xbbc027823f07aa 0xf72016c04d0656 0x204162823f0112 0x85411f4037810a) (w 0x14e44824037806e 0x1e1c401403d8f0e 0x243c52a8904809f 0x16c4027c04f11f2))))) (q (q (q (q (w 0xed404440518012 0x1a9c4df857f1326 0xdc4028804f05a2 0x147406f834f070e) (w 0x2419581110a36 0x1762ad821080a3 0x43c195805105dd 0x30142dd806a80a3)) (q (w 0x1ac165803680e3 0xde052840f180a 0xb601680c701f9 0x127c1a380e1080d) (w 0x7bc17583f500d6 0x29401b80dd08c6 0x20c609818b0322 0x6b456a80d1009a))) (q (q (w 0xde028832b005a 0x1adc01b801b0d89 0x1340168083035a 0xe1c648402d80a2) (w 0x13f4371403783d6 0x13a03bc037068e 0x14cc03b834f06e2 0x31ec06f83f9072a)) (q (w 0x13ea027c0370322 0x295446f403d807a 0x289401e807791ba 0x117c3b185330103) (w 0x37c01b8ad3009e 0x64403881930b62 0x14cc6318080806f 0x117c273849f092e)))) (q (q (q (w 0x37c01b80a5081e 0xde0c88071015a 0x289449d803d0dc5 0x31ec2c985330f0a) (w 0x10ec1fa81910326 0x2b40688037089a 0x20c07c81ad15aa 0xb4028832b009a)) (q (w 0xac55c858c805b 0x295420e89050f0e 0x2dd447c402b8a26 0x289403b8a250056) (w 0x6dc08689bb0057 0x13401681290332 0x2402880df0656 0x2b04475402d9856))) (q (q (w 0x13e0048578806f 0xf42c3878711d5 0x237c28681a080a3 0x2894028803d11ba) (w 0x35405689bd0056 0x664026832b024a 0x243c2802d043e 0x134017823e8057)) (q (w 0x6cc56c402f8656 0x146016832b01a2 0x289401e82310129 0x1c401e88ea80e3) (w 0x146c28e8009144a 0x261c3fb40718056 0x14e44d940778cce 0x20647588f9120a)))))) (q (q (q (q (q (w 0x1dc0a7837105dd 0x6b40048a250102 0x146c0288ad90332 0x2b4015851d005a) (w 0xae3c2832b00e2 0x23aa016c193009d 0x1e1c482890f0a72 0x1c649888fa80a3)) (q (w 0x31d413382191881 0x10c203bc59f0c7a 0x14fc0d1408187d6 0x2262f38b8c8107) (w 0x22aa046cadd11d9 0x22fc44a88490da2 0x2960048892812b 0x2440e40d38ab6))) (q (q (w 0x37624e859681b7 0xf2a070c9550b5d 0x3ae4f28c991936 0x3ce032825314c1) (w 0x2db400e86170379 0x16ac018853f0a76 0x1cbc3ac842d12aa 0x4cc236852a81ef)) (q (w 0x24cc26a86f90e8e 0x3e62c28587103e 0x17d434f89c30b95 0x3dc07c86170142) (w 0x156c19a85b90062 0x25542d5860d008e 0x1cbc3ac81a1085a 0x15940088013002a)))) (q (q (q (w 0x240aa8a5516e6 0x1b3a050c09709ba 0x55405080f78cce 0x1c0a050ce1b0012) (w 0x30e207ccc35050a 0x19ac06540fd8012 0x1ef425c80ca8207 0x4c00886670cd6)) (q (w 0x4360048155002a 0x43470d81fb09b9 0x172087c00902aa 0x1f1426e801d0a72) (w 0xbc0d98bb305a2 0x443ac872f0062 0x43470d80150026 0x1eb45b9800902aa))) (q (q (w 0x17660884dc805f 0x2dcc00481551c36 0x10c033801c8223 0xbc3e285b109ba) (w 0x1d6439780311766 0x2dcc0868e1b1b2e 0xac29e81b30f5a 0x4c008810f17e6)) (q (w 0x1ad434e402f802a 0xf441ed842d12aa 0x8dc0d08a550aca 0xb940e984dd009e) (w 0x14f4183802f015a 0x444597802b0656 0x443ac803b0e5e 0x386c6cb80150026))))) (q (q (q (q (w 0x2dcc0048155021a 0xbe0878bf3007e 0x146c0568b250f89 0xec10f832b0242) (w 0x386c00a80130022 0x1eb40048155021a 0x44402e8b2e8223 0x240aa810d1c36)) (q (w 0xbc0878bf316e6 0x1760e3802f812e 0x32c66686a10141 0x55402e876d0cd6) (w 0x4407e87bd0012 0x386a02ec013002a 0x32f459781a7186a 0xd74134853d0792))) (q (q (w 0xd3c02e802f0126 0x2d8425889788143 0x25c1058209021b 0xbe417d817f013a) (w 0x1cbc018815d0142 0x3f43de805d0eb2 0x2b400980150022 0xbc049830d09f6)) (q (w 0x30dc08640a19b2e 0x48410483290a7a 0x2740808b2f012e 0x1eb417c82fb15a2) (w 0x1d6401d872f0062 0x2b400980150022 0x5e427d81570332 0xc3402e83c5078e)))) (q (q (q (w 0x2846cb802f0126 0x5400980110f82 0x30dc1048bfa8143 0x2d4c27c80bf1656) (w 0x1cbc018809709f6 0x4c00a80110eb2 0x24c6cb830d00ba 0x285c26e410d805e)) (q (w 0x1ef41be8cbd165e 0x4427d80ad0cce 0x28400481550026 0x28600a810d0a7a) (w 0x1db4004866f02a9 0x5400880130142 0x5400980110f82 0xb7c2d186868143))) (q (q (w 0x13dc71f83c7069e 0x14e470d86a1017a 0x1c0471485430f7a 0x2dcc1868c3712ae) (w 0x17401780931b2e 0x4439787590a82 0x2842a280150026 0x137205ec00902aa)) (q (w 0xb9427e836f01de 0x1d640188e29017a 0x17400a80130022 0x240aa80a10a8a) (w 0xbc0498b73061a 0x282408140bd9b2e 0x386c35080bd0a7a 0x2842a187bd0a72))))))))) (q (q (q (q (q (q (q (q (w 0x54008800902aa 0x2db43ab40a18026 0x4c008800902aa 0x2f743df40bd802a) (w 0x376c0a6805b1486 0x1a403281ef071a 0x5405087c50012 0x19601780130022)) (q (w 0xf1c63a83551881 0x2dcc0d38b1305f2 0x16c11b8b2f0602 0x2f1424381d30eda) (w 0x176455786071496 0x17545218e1b0196 0x1cbc01f8689186a 0x2410b87590076))) (q (q (w 0x7405087c500ba 0x24c0098011002a 0xbc29e806505ae 0xdf43ab4065817a) (w 0x240aa853d00ca 0x1960098011002a 0x1f143d680d90b65 0x5400980110142)) (q (w 0xcb404b40698332 0x4040cd84dd0a26 0x7740348b2f015e 0xb8411d80ad0566) (w 0x1e3c17183c5078e 0x1cbc01f834f156a 0x7402e87590076 0x365c18b82db017a)))) (q (q (q (w 0x44032802f0126 0xb5a01dc0150026 0x98c014403f84fe 0x306c20f80ef18ea) (w 0x29540d08b731656 0x175470d84dd0ab6 0xc5c01d8689186a 0xc405e801d00ca)) (q (w 0x24c10b87590e5e 0x1740048155005e 0x365c00980150022 0x7407e86ce803b) (w 0x1f3c4d0876c803b 0x4c3c2809316e6 0x746f08011002a 0x4452181028023))) (q (q (w 0x882008c00902aa 0x24c1018b2b077e 0xd3c34186a316e6 0x78c51882e10baa) (w 0x3784008853d0632 0x55407b8d97003a 0x9c463540118012 0x167c2d082e502ba)) (q (w 0x9c41b6401385c2 0x5617282e102ba 0x20fa008c011012d 0xc74110401d8cde) (w 0x1044281402f8572 0xee00488bc8063 0x574598405d8cde 0x77400182b505c2))))) (q (q (q (q (w 0x1a613982d480cb 0x23b2049c0fb02a1 0x87a04bc66f0012 0x42050c1b70a3a) (w 0x1ee03d807f00fa 0x1f647f8a4b1201 0x1ea03fc66f1149 0x17a403b40bd819a)) (q (w 0x16c4049407794ea 0x1ae420089568197 0x18546ef863a819b 0x15c42b9801081ef) (w 0x3f63e788fc81f7 0x22ba081c66710c1 0x4360048be3153a 0x229a055c0ab00f5))) (q (q (w 0x19bc4444097812e 0x18ac3168010821f 0x2c04369891c8223 0xa041758390822b) (w 0x34c448411782da 0x6942c540d3912a 0x47600487b08237 0x22c208fc3b107c1)) (q (w 0x47449041218cde 0x48e0048900823b 0x10ca092c29d1815 0x156c09141278e76) (w 0x4a62a489c88247 0x4961f3812507c1 0x23e2096c3a911c5 0x4c6482890f0ab6)))) (q (q (q (w 0x2d8a099c567187d 0x5c0a641378a72 0x6600c814c802f 0x1ea04dc09b00f5) (w 0x31c03d40a7814e 0x326064807a818f 0x1ea062c0c500f5 0x4f403d413b8286)) (q (w 0x4f62a4867c80f7 0x1da01ec4f50079 0x37245bc407780aa 0x1165a18044827f) (w 0x167c2ce81dd0199 0x50e00487fa8283 0x22920a2c7fb1169 0x16741fc870f0a16))) (q (q (w 0x22cc493859f05c6 0x5b443888090fa2 0x282438185d51282 0x1fec45a8685069e) (w 0x51e25c86a10012 0x4320a1c1431169 0x2a4a0a3c143028e 0x31f45ca41498b62)) (q (w 0x18a0a5c6150c66 0x18e2c28587091e 0x1a720a6c0090229 0x1054284414f81f6) (w 0x13943538da082a3 0x58e30b8b1082b3 0x157429d84cb0b09 0xee2ad803a82cb)))))) (q (q (q (q (q (w 0x190c133829112a5 0x49417641698c76 0x12fc2414125870e 0x6ea0b6c5cd0ba2) (w 0x157c09b416f899e 0xda42a7867c826f 0x6265c18bfa82f3 0x62e267855d0b09)) (q (w 0x6265a9818909f1 0x161a0c6c3251355 0x10742894087810e 0x6563578ab28323) (w 0x199c41485f51069 0x244321866b105a 0x34fa047c5d5011e 0x20d2048c8210ab6))) (q (q (w 0x23c04887030cce 0x1aa047c0db1032 0xcc4ac409180f6 0x12a019c08f0042) (w 0x860478021172e 0x4ec09c847700d5 0x172a025c25b04a6 0x4e4025894112da)) (q (w 0x36e1dc8345068e 0x66e33385a911f9 0x51c0cec7fb0dcd 0x21b41b888588347) (w 0x40a0d8c02b070e 0x219a081c02b0012 0x180471988691496 0x21b41768a7703a6)))) (q (q (q (w 0xac19381b10206 0x1abc2cc81248207 0x4960db802b064e 0x6c600486671125) (w 0x147409281b3913e 0x36a2092c103061e 0x227c01583710cd2 0x6d6081830f070e)) (q (w 0x13ec44f80ad1375 0x225429c83270cce 0x40c187888f024a 0xc3c0da80a51892) (w 0x54460241038206 0x49628d80d51892 0x68c08fc371023d 0x2419381b70d52))) (q (q (w 0x6760ce814482a3 0x156c47041a3866a 0x32fc17a41b591be 0x2b40a183710762) (w 0x1440da814389f6 0x240988b750012 0x1a614c8068836b 0xf740cc858700e1)) (q (w 0xdc41d8834500d2 0x1440d181b5028a 0x31c4fd40698012 0x6b41678019002e) (w 0xec408f8ac907be 0x241938371130e 0x1a40ce80178d4e 0x24015832702a2))))) (q (q (q (q (w 0x22ea00cc785024a 0x24da01dc8bf0076 0x23c4aa4069811e 0x47e04789d0818f) (w 0x1b52092c08f12ad 0x23c02b4145811e 0x54604786d880af 0x1ca0d1c08f0d7d)) (q (w 0x1b5a039c035011e 0x1b0a0d6c035011e 0x1b720dac035011e 0x1b820ddc08f006a) (w 0x24ca0dec035011e 0x218a0dfc035011e 0xd435e41c3806a 0x72e01a86b8838f))) (q (q (w 0x2d820eac0351715 0x6a20ecc035011e 0x23c19641a9806a 0x73e04781ce83e3) (w 0x7ce047803517b1 0x7f601a808f06dd 0x9601a808f0049 0x7fe01a808f05fd)) (q (w 0x84604780351055 0x84e01a808f12d1 0x86e01a808f141d 0x87e04780351429) (w 0x38e2111c08f1805 0x1d52112c08f006a 0xd43874227811e 0x23c5284229811e)))) (q (q (q (w 0x23c4a9422b806a 0x4fe047813e845b 0x8be01a808f192d 0x59a118c08f178d) (w 0x10a0b3c035011e 0x60a021c035011e 0x8a0c1c08f006a 0x15a2011c08f006a)) (q (w 0x22a11ac035011e 0x98a045c035011e 0x23c620423d811e 0x560478014847f) (w 0xa601a808f0051 0x90601a808f17f5 0x3aa070c08f01c1 0xd463840eb806a))) (q (q (w 0x23c009424b811e 0x19604780648027 0x33604780350199 0x93601a808f17d1) (w 0x1da044c08f0111 0xd40a04077811e 0x23c0b14141811e 0x23c0314163806a)) (q (w 0xd40a54063806a 0x23c0b4414b811e 0x93e0478b2882d3 0xd601a808f0311) (w 0x47a047c92f0b41 0x9bc11f41898376 0x946204895b0b3a 0x23ba12ac9ad119d))))))) (q (q (q (q (q (q (w 0x271c4674095812a 0x16a212ec8fd04af 0x240a12fca2703e2 0x243447b855b0012) (w 0x1a4713809a84c3 0x185c637406983f2 0x2204183889884c7 0x2e8445442659236)) (q (w 0x146c282426790f6 0x6ec07681c284d3 0x9c60cf822a81db 0xaf2139c6ed0289) (w 0x305a13bc0730e4e 0x48c47a4279870e 0x9ee6b089408247 0x59e0d2819f02cd))) (q (q (w 0x1fea13ec6a31411 0xd3c33e427f868e 0x504497427f84fe 0x17942cf8833105e) (w 0x6d438487670c3a 0x3c41058c93037e 0xbec17c821b01de 0x240c47e88ed061a)) (q (w 0x22f41ce87a30cca 0x129433388930762 0x1fec1dc83b70022 0x1e603c887a8503) (w 0xa04141cd13029d 0xe7c4494281822a 0x1443348142850f 0x1c20a1c90511be)))) (q (q (q (w 0xc6450d40718012 0x7d619381f48513 0xe2420680ed0e61 0x1d12076c59d1c8a) (w 0x102145ca690c66 0x8ac1e54041876a 0x16ac511892e851b 0x48e091890a852b)) (q (w 0xa6626c80570ea1 0xd1a14dc40b1751 0x27417d429d8276 0x33e58e80ce853f) (w 0x69c15d80730e4d 0x16142c682910abe 0x179c26a853b0c86 0x59602a81650716))) (q (q (w 0x160c1e5816101d5 0x58607281f281d7 0x2bbc0a2809d170d 0xc341718c371c52) (w 0x56e1b2815a83e7 0x2c0435286210501 0x129c11542918ce6 0x16a40b8863b0c7a)) (q (w 0x18b4315812d0022 0xf2a096c7a30c1a 0x18d40b183c502ee 0xe9c00783c682ef) (w 0x18ec253819a801f 0x13620cdc163037e 0x190c0dd874b14da 0x49451182b70c2a))))) (q (q (q (q (w 0x1e8c0bd800f0336 0x98c46f85530aa2 0x199c3d1417b8bca 0x33340874263824a) (w 0x224c0d8889f0d42 0x1a8457141b18012 0x226c35d813e8543 0x1e342ea85f50b3e)) (q (w 0xd3c146889a8547 0x2dec151868913ee 0xd0c4458bf7034e 0x20c071842d0366) (w 0x29540d081870aca 0x20f4449889d0f1a 0x34c0048891112a 0x2c1a071c1b1112e))) (q (q (w 0x38c28c851b01a6 0x22640048a9e81c7 0x2262071c0e30363 0x184c0df428d8cd6) (w 0x105405e806a8547 0x18ea05ec5030a0e 0xa9625a8c65154e 0x211c45e80191535)) (q (w 0xc1c188830d10f6 0x19a411142a79206 0x6442380bb1b76 0x29b446787a305b6) (w 0x13ea05dc8bd04da 0x21ec16f82a98cf2 0x30415440bb8176 0x68c377823f0006)))) (q (q (q (w 0x187a001cdbb04da 0x19942558ba70406 0xc5098a73143a 0x4943af86c70092) (w 0xa9c45e8365023e 0x233c6dd88930032 0x9b43d185e514da 0x1fea001c0ff05b6)) (q (w 0x19b447f40498522 0xa406582568523 0x86400682af10c2 0x74c5b581f9038a) (w 0x275c1718aa1078a 0xef43d188ed0746 0xb6c449839f061a 0x1bd2014c90306a2))) (q (q (w 0x32e07a82bd0e4a 0x432014c0291151 0xa447d86ab14c6 0xa64548669120a) (w 0x24143558a630521 0xf1207ac8a90cd2 0x335c2b08c3704ee 0x23ec1cf800f00da)) (q (w 0xa407a889311fa 0xd4448183170c62 0x22431d40299152 0x49207ac0b303aa) (w 0x190431e826f091e 0x9de4ef889284af 0x32a148c6691209 0x3410c809d0202)))))) (q (q (q (q (q (w 0x2a845028c37078a 0xa400789d705c6 0xc5c13b8893073e 0x24041a883351206) (w 0x27450288928053 0x2242ce8401038e 0x1c7c38e871902a2 0x32e48183170f46)) (q (w 0x68c04484010b39 0x1bec37e86f7038e 0xcec0b9809f026a 0x1e8c0ee80cb177a) (w 0xacc336815706a2 0xa461b83c7078a 0x275c18b835105c6 0x6fa014c2871206))) (q (q (w 0x95c32085a9094e 0x18f45c9822c813f 0x5d40bf85888197 0x50413f812b0146) (w 0x1c8439182470376 0x28c415d822d0c6e 0x211c07281068203 0x29c2d78bb3041a)) (q (w 0xfa41f580a900f6 0x1c4439a827f081a 0x47c0a281710cf2 0x122c0ea88cf0042) (w 0x2b340808643128a 0x3dc065860f11fe 0xb740ee82df1c8a 0xd9c1b4834f0f46)))) (q (q (q (w 0x38ac46f8a3110c2 0xd6c45483b111f6 0x237a03dc59f117a 0x74c1a7800303ea) (w 0x13ec0ae8222814f 0x237c028840b0cd2 0x28fa054c6730f46 0x63443080cb811a)) (q (w 0x240c45e88930622 0x29c3fb8101908e 0x1ec43d899503a6 0x91c2c6407b917a) (w 0x224a053c1d50066 0x42c08280a701ca 0x2b406a8847034e 0x1e8c17682f30602))) (q (q (w 0xc840128108814f 0x211c05886c7037e 0xc20184fb024a 0x237c0288a6d0816) (w 0x1e8c72280f7014e 0x23ec4818673069e 0xd8443d836306ca 0x962cf81d300f6)) (q (w 0xe0018d6911bd 0x29d4627815f0421 0x1ee2f280f7061a 0xf2c0ad85830aa9) (w 0xa540bd863709ea 0x66c384875300f6 0x39141868679001e 0x23f42ce848b0b3e))))) (q (q (q (q (w 0x6fa053c5e51206 0x8fc0928943074e 0x291c5fa86ff06ca 0xc343d1848b014e) (w 0x167c07b859d1c8a 0x29e48185e511fa 0x291c37f8365047d 0x1ec07340b18bca)) (q (w 0x2c433c800f0336 0x17942cf8e45061a 0x211c07281ba80f7 0x79c00182fb0e0e) (w 0x1bfc01283bf10f6 0xadc03d8247148e 0x1e8c0538a730c86 0x3dc2ce8e45061a))) (q (q (w 0x240c2f288fd0b3e 0x211c02d88608007 0x17940ee859e80f7 0x5ec02d808c814f) (w 0xc3417e82f9077e 0x29c43d81d31126 0x2184321859f18ea 0x16e2f2890314e6)) (q (w 0xefc092848b0c85 0x10fc20640a786ca 0x5ec123805b09ea 0x58c39980a7148e) (w 0x16bc0ed82f9074e 0x8242ce859f144e 0x179447e8003000e 0xe481830d0f46)))) (q (q (q (w 0x224a003c0ef03e1 0x21ec481805b860e 0x2c6529819c814f 0xc3418888bd108e) (w 0x29c48186731126 0xec435383de81cb 0x240416887fb06e2 0x39e05383010bca)) (q (w 0x167c27c826d0151 0xb6c45e80e7027a 0x237c3398051014e 0x292054c8fb01ca) (w 0x2a648180a9061a 0xc4445e802b108d 0x2c2015c903061a 0x50c45e88470ce6))) (q (q (w 0x2184191831f117a 0xc0448186730152 0xc3c44940a9814e 0x2402058c90310c2) (w 0xdc470284091492 0xac45e88cf036e 0x2c44818893061a 0x224a015c0a70152)) (q (w 0x240c01588470622 0x211a015c673033a 0x224c18880b19ad2 0xc8405840e59206) (w 0x39446f40b19206 0xae05380a90056 0x2412053c5e51201 0x2f4408040a984f2)))))))) (q (q (q (q (q (w 0x23f44ca81d30ff6 0xf7a072c0a9077a 0x2a2073c2d1064a 0x2a607289010092) (w 0x1fda072c0491209 0xf4c34289050502 0x19345624101879a 0x1aa427281590cc2)) (q (w 0x165c1e78684820b 0x41e1d980fb0d52 0x183c08384e104a9 0x23b447e81051202) (w 0x4414884b911fe 0xed41d980fb1152 0x242080c1010762 0x12c00884730f26))) (q (q (w 0x1fda025c25904a6 0x404354814f1a26 0x12e448240919602 0x24140ca810d0122) (w 0xebc0a740918122 0x392080c6b10d3a 0x37340b641058c02 0x10405c8846820f)) (q (w 0x18b4157822d0022 0x18f42ce848b0c56 0x1e8c2f28a711602 0x218453a860d077a) (w 0x2e625c86228083 0x444084c1f70219 0x259c02089050172 0x1aa4306889300ce)))) (q (q (q (w 0x21ec082890111fa 0x240c02d80910152 0x21ea020c0a910f6 0x333447f405b8162) (w 0x8f410f89511152 0x23f4287897b085a 0x23b42ac87a30d42 0x240c02088bd1202)) (q (w 0x24400189048123 0x10445e88931202 0x145430a80e08123 0x2a65c884270b52) (w 0x2412058cbbf01c9 0x2a844548b650502 0x52443088fd0406 0x1a9407d869509da))) (q (q (w 0x10445e830d0122 0x972048c8931206 0x24647680910ab2 0x2f2024c0491201) (w 0x266412980318062 0x16a05cc517146e 0x10445e8903062e 0x2f6001889280b7)) (q (w 0x10445e80e1920a 0xa841be810c81cb 0x122082c703186a 0x414072c90501ca) (w 0x22a40058a588257 0x30d4350834f0052 0x237c02d8041117a 0x2e072812b10f6))))) (q (q (q (q (w 0x22a40248b651209 0x10445e89010052 0x124058887a8093 0x4b414040499202) (w 0x17942a985510ff6 0x19cc02088bd09ea 0x124005866511fe 0x2c611a823c80b7)) (q (w 0x16e024805b148d 0xa02072c5e50091 0x19cc02480e51362 0x16c1ab83bf1152) (w 0x13ea02dc041117a 0xe9c05840238046 0x224c15985ab0b52 0x175431e82a511fa))) (q (q (w 0x1e8c34e87030c1a 0x23b41ce80910af6 0x241402088bd0092 0xc34449405b80b6) (w 0x384350805a8123 0x16e0248041117a 0x10445e80bd0091 0x12d412f88fc8163)) (q (w 0x6ac1e48c990456 0x15ec3d181250e02 0x3bc182841f1846 0xc5c02d8c370606) (w 0x10445e804911da 0x89205ec00b1206 0xc0c0778c230bce 0x23b418b80bd00b6)))) (w 0x240c02088bd0092 0xbd8016 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,8043343428219233116215),(3,2089303612203420357026451801956356),(4,219),(5,123709688594516),(6,292766964886396967),(7,292766964886462495),(8,13825851550),(9,37479061852534507508629508),(10,2515288684753323362628344580702212),(11,8892199941072571662489),(12,110513872085145),(14,102264782675992),(15,270246767524896803),(16,2804229382568962916361),(17,414377898989256757),(18,4543799530858203914327251019669565),(20,981834201152577589),(21,119855156772921),(22,123160269275287),(23,4169256917176676548633),(24,972894630990676130),(25,23576857594774246886965257),(26,29319845709399428381818884),(27,138553096568916),(28,684613118420525111),(29,123158187991104),(30,9298167939319422689300),(31,1080994215583162542),(32,123709689438298),(33,2454426607009606151594038027206660),(34,153825742669010369283623185235772034179076),(35,53332152868895),(36,123709688774746),(37,8670884048183659610267),(39,123160269275294),(40,1135030266031145053),(43,1842014031989407748),(44,1058450378587398298),(45,123709688594495),(46,12885426235),(47,1085496717712302270),(48,3578961115063435575316),(49,2211022835578804753153437133537284),(50,207996898256790615364697522180),(51,62129319632943),(52,319897662477796611213955866735391352799236),(53,13691617436),(54,463906499505610799),(56,1835104),(57,222656339492894),(58,292766964819337252),(59,4169459581358998519812),(60,65893098559863261267157028),(61,65894316297214388838137880),(62,1080992568059838500),(63,116560715538516),(64,12027664488512367419461),(65,436900847008587801),(67,101553901355201108105560096),(68,1747458785141817348),(69,14456896080715849821265948052142915588),(70,119856968712215),(71,88255385167422128642162727),(72,981851245260578873),(73,574464933835212551674983137444),(74,1008911882130751584),(75,1523798),(76,139100771754020),(77,13020446739),(79,2292184663152892491260220405940228),(80,8301940162808614428822),(82,737334),(83,1080983765725847642),(84,34155954856778656981114884),(85,873787398487720084),(87,270246767524782099),(88,123709688881242),(92,71939757250212107021435067),(93,539779640229658288376089387045),(94,1013429768966037557),(96,10182836931263069331474),(97,10182981046451145187346),(98,873787398689071253),(99,255041945107354298127053152260),(100,959373384130699413),(101,65892065443115941126135849),(102,118779507625996565514174468),(103,35738289111085),(105,15033163830),(108,64382716246792943017574548),(109,1139539910958997663),(110,9445746397714998403232),(113,14564368438),(115,77380144655278989490167977),(117,18777313064474821370054286383360901124),(118,10323059694102676481100635812127673057380512489476),(121,1139541563380555949),(122,528137011038042190021131675939854327373828),(123,62129655570511),(124,16980385965),(125,15101321390),(126,8043185775841915625513),(128,596759038692803493612544819387),(129,7416460411875393216569),(130,16980385973),(131,71335294308874646770376860),(132,16980459713),(134,1917114),(135,12482994230),(136,16040943774),(138,16913350874),(139,864795044787560597),(140,34156249946124945677811744),(141,436900846270685213),(142,16913399920),(143,1747438439814627332),(144,131953878499419),(145,131956428636255),(146,1769956437951479812),(147,14352026299393808851010),(148,563003285439946777),(152,1135030266030424159),(153,50033617985567),(155,436899197338787871),(157,873801142920011931),(158,563009333559468092),(159,18777434721792730981080334739743850500),(160,118780946512572209063673860),(162,1783467236833591300),(163,15101018170),(165,18777597057830004023334032751785771012),(166,2064618),(167,1153052361591603374),(170,981897980142665818),(176,117570913942362951726129177),(177,1765473183786131486),(178,4169401059855160377369),(179,2292184664363626235929054750711812),(180,2292179704442444985689573819645956),(183,62129588412495),(187,970579147049810382147214082104),(188,563009333559205917),(193,153825576393833772428268017088235651170308),(195,50033617788953),(196,23576857594774246886965252),(197,508960090381574223),(198,869297544567791780),(199,12886376505),(200,13355376662),(206,16913219770),(208,53332421566534),(212,23576414872910430543773720),(214,220457316237342),(216,1916982),(217,2064438),(218,224855362748446),(220,7248125987),(221,213860246470686),(222,217708537167902),(223,215509513912350),(224,15033917536),(225,1751936541212688388),(229,1769950939722170372),(231,1765463285496799278),(234,279803768318201326599764410372),(235,68727060471849),(236,15287846149475393329291325197680525316),(239,382841706212925469),(243,10773132750418941878306),(244,1008911882130292799),(248,255041944849009797557095907332),(249,164712784183093701661276197320017330798596),(250,7859182273494592553113),(251,16980123835),(253,463924094040727625),(254,3136257270044453732370),(255,4612122914324044095509),(256,1135017065582485542),(259,62129319567395),(263,10847144907794660253730),(264,18777536133840749202593023269078810652),(265,255037411377276326786543984644),(266,11678310562),(269,2454426603986959475601243560665092),(270,68723235266605),(271,2454426603986959475601243359338500),(275,307038147393944822736010575876),(276,382843905034723349),(277,279798025736176287515788148740),(278,188186230592479744849797677060),(279,18777576745702282867593065236229488644),(280,255041945107354301976484962308),(281,16980517099),(286,31133308234814762579714052),(288,25692219515670119061798916),(291,761933),(293,4095654622004349616158),(294,486439342995578908),(295,188186230407953749620159610884),(296,210472778962546168621902823428),(302,981894676238516311),(303,272377941692619929274804224004),(304,15033368671),(305,14500122695379051708444),(306,128654940913721),(307,76472601726818826393698356),(308,959377234703098004),(309,62129789599789),(312,2292152469157117802024758612819972),(313,1247538881176502276),(314,67706930132721471561302024),(317,9335119983615833448601),(318,139103993077941),(321,9445804951658321920187),(324,66524010586132),(325,508967786493059142),(326,15704219702),(328,138553095569467),(329,3579060199205053341716),(332,237708971168674597677161480196),(333,6107603021),(334,7158192487895150117023),(335,279253966913708051),(337,14462756321576257962014),(338,62129655439439),(385,292768064330965014),(388,4169256927623446454313),(393,30830486434547406045691932),(414,828761848245092437),(417,16980467905),(437,1071986469458370723),(452,53332622811205),(502,1486237360290619461),(505,119860593516741),(518,11953868503918762827842),(524,138546787500102),(525,15053047628335269134382),(527,391848905400557599),(536,12027664488512367419458),(537,12027736546106405347394),(548,9740241199025571037208),(549,5704810525),(580,1486240109874995269),(582,129205167055002),(616,436900847008981065),(620,12396644407632502292552),(621,12396716465226540220488),(690,56630956449871),(743,1139513522209980564),(824,1801508027783397434),(854,3187019),(861,292764765124861984),(864,11073986673),(868,3252489),(869,696397),(872,391848905669009433),(882,1751968431882321978),(886,3252501),(888,3350805),(895,563009333223759925),(897,16980476129),(906,29319255323512129057988617),(908,3186987),(909,3219755),(921,3219781),(922,3252549),(925,3187015),(927,3252551),(930,7248453705),(931,3219787),(935,3285329),(949,1769982830391803962),(957,544968543952085028),(958,131954281685163),(962,16980123829),(967,1080969476370210990),(986,1139541013624758459),(999,463906499706937385),(1003,12080996517),(1008,7084364968206871494804),(1019,119859250700378),(1021,14631256189),(1131,1080973869248602183),(1170,864790092622274615),(1175,88255385108873683681992741),(1176,15033172059),(1188,1351788),(1198,6174711881),(1200,139104396091548),(1201,132507057873052),(1203,60480052191273),(1207,391847256200241177),(1213,6912925775),(1215,12080054277),(1216,5),(1217,60480052387913),(1218,76169706180129018990264405),(1219,106115422920858),(1220,696325),(1226,8389533732),(1227,118761551667401),(1228,1071985916682657962),(1229,508967238280945743),(1232,139104060137653),(1235,508960090515644448),(1236,279808000149081972489715122208),(1238,60480052453449),(1241,436899747497435168),(1244,8120606725),(1248,102266661724212),(1250,34156176159148650839605280),(1251,56631157776457),(1253,60755311630180695435149465),(1254,959370086870974617),(1264,128654940790836),(1266,3578961115065449054239),(1271,292764765661667348),(1273,7584178244),(1275,16980517100),(1276,7248388169),(1278,51682885541955),(1279,139104396083388),(1281,7248453709),(1284,140754468823221),(1288,436899197473169488),(1289,508967238280683561),(1291,51682885427225),(1292,436900847075991577),(1299,60480052191267),(1302,508960090515800137),(1303,1941572),(1304,7248191529),(1305,972894621258915876),(1307,1071985916682657955),(1318,122608164495519),(1319,1613932),(1321,959372836052836505),(1322,53332421566486),(1323,864793393237581848),(1324,959374476796428341),(1326,56630687899670),(1328,1139541563380416668),(1330,4169428084752130842692),(1331,19042647941986087101210644),(1337,508966136890007593),(1338,7583735853),(1340,7583670308),(1342,112162871140533),(1343,35737886433325),(1352,3578961118364051087389),(1356,981894675970039877),(1360,292766415130648614),(1364,53332153065504),(1370,103915929772194),(1371,139101912670389),(1379,128657088274516),(1382,1058450378654703779),(1384,30790016966703),(1388,60755311598650549368701076),(1390,981868287690989591),(1391,10201383006),(1398,1135019818925662388),(1399,3578961118364319522841),(1400,14647174204573161676866),(1408,15705260157),(1411,13422542902),(1417,292768064398008357),(1423,436900846606229533),(1426,53332421550100),(1427,6510256205),(1429,292768064330965030),(1433,14315051718962084749330),(1435,508967236401635369),(1439,972894621258915881),(1448,884741),(1449,50583239565331),(1453,4169428067158132719663),(1458,139104395993275),(1460,436899747228819487),(1461,51682885148691),(1462,16980517051),(1463,15704219734),(1469,53332622811168),(1471,508960090515800141),(1472,50583239565341),(1473,53332018634781),(1479,436900845263757333),(1481,508967237542584389),(1488,1139515171880214698),(1494,112163139592379),(1510,12482994262),(1511,725115278295793720),(1513,16980517045),(1519,76169411041232688092774554),(1520,4169401045560502591513),(1521,14631256171),(1528,959370087072440473),(1530,68725651284013),(1535,105563317805113),(1544,436899197472923673),(1546,1071986469458370735),(1549,4169450585156001128495),(1551,34156213124709237045862463),(1553,382841706615603229),(1557,117111478722713),(1562,16980385980),(1566,59929893904416),(1573,14462751801482010001480),(1579,76468727554745440043253816),(1580,4611978786491785977888),(1586,62129655504975),(1590,14295400556),(1591,508967238280683567),(1604,139104060276923),(1609,60480052453443),(1630,846776247090618516),(1638,140754468823227),(1643,544992183921860649),(1647,1062978718233223341),(1659,1135006073419169829),(1662,138554573168797),(1663,138551887888478),(1673,1071985916682657967),(1679,1085498367852109997),(1687,1080969471201894459),(1692,633893007081312119729128022171),(1711,495234050795114205149765337240),(1716,123709353795737),(1732,1008923427942727861),(1740,9445782428162425692320),(1742,918838790139060378),(1745,1135017065582485575),(1763,139104396075233),(1769,436899746557730841),(1773,139104060276917),(1783,97926459768530172717367365),(1811,1058448727910678691),(1813,563012082338537525),(1817,139103993036956),(1818,117111478845593),(1826,62129655570479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2176902 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x224a070c6cb0015 0x1c0c48240bd817a 0x25bc42340e58162 0x2f443d83291126) (w 0xa62095c8ed00b6 0x29cc2cf87451626 0x16c611857b0f46 0x12407285d5054a)) (q (w 0x2c4768041117a 0x2c4c113833c8093 0x2184095859f03a6 0x15ec3d18c230092) (w 0x2c405e887b00b6 0x17540058041117a 0x10445e809101ca 0x262005c0e11206))) (q (q (w 0x74c03e404183a6 0xe1c0f581f48093 0x22f4423886110f6 0xc34188830f060e) (w 0xd0c148405b9206 0x22a443d8029117a 0x19c2048cccd1412 0x5c45ad842f035a)) (q (w 0x4441a785a911da 0x22a451b8acd0c1a 0x240c2dc8029062e 0x24041a188bd0ce6) (w 0x26647e80910d3e 0x842058c25b1741 0x87c2ce80cf0802 0x17540a9839f008e)))) (q (q (q (w 0x1a2c2e68a611126 0x240400588fb0f46 0x22f4481897b0d3e 0x23f447680910686) (w 0x26443d80b11152 0x16e02d88928123 0x224c3e786d100f5 0x22a402d8091039a)) (q (w 0x26443d88ed0162 0x16e47e8343117a 0x1b04034407b833a 0x324c0b88901085e) (w 0x44431085ab0b52 0x224c03d8a370c1a 0x241400d87a311da 0x1e202dc8fd00b6))) (q (q (w 0x7e471381d303d6 0x22f466b82f910c2 0xe740ce83b11126 0x23f4482802b1206) (w 0x1a3c504406980b6 0x22a43478ccc80f3 0x16c03c887b0052 0x16e0348343117a)) (q (w 0x2b406a8293108d 0x16e43c2811480d3 0x1e413e88fe80f3 0x265405d813c80f7) (w 0x24600588fb0bca 0x672012c0250b39 0x285c423409980f6 0x23b402f80170ab2))))) (q (q (q (q (w 0x23fc35383b101ce 0x2641b8889300f2 0xef404888de802f 0x5c480807b120a) (w 0x2414360818c80f3 0x5c480809900f6 0x21840658892802f 0x26403c8a53002e)) (q (w 0x1ec482802b11fa 0x5c0eb887a802f 0x17940bc407990c2 0x23b203dc00b11f6) (w 0x16740a287351bde 0x5a426b857d14ea 0xb842f2867d0a9a 0x13d41de88fb0f46))) (q (q (w 0x2c03c821700f6 0x1e600b887b0056 0x1e433b800b0049 0x9471588de804b) (w 0x5c43d800b11f6 0x17c2ac8388804b 0x19cc08a84f90762 0x23ec2a480251202)) (q (w 0xd9c12740798016 0x156417080470b0e 0xec402f81ff11da 0x45409484fb014a) (w 0x1e8c2a48b8300f2 0x5c43d83bd11f6 0x2404005802b0ce6 0x146c0184017804a)))) (q (q (q (w 0x9742888d1f011a 0x16c02f86210ab2 0x5c46f866511fe 0x9448088ed0762) (w 0xd0c48240178fee 0x7dc5f188ff002e 0x27a00bc017120a 0x5c47e4025845a)) (q (w 0x16e1c4840c802f 0x2b406a8061108d 0x5c45e800b11f6 0x240455b89fe80c3) (w 0x121c2f785e7120a 0x30543fd40798baa 0x129c031407b9602 0x47a031c5850a1e))) (q (q (w 0x18c2b081bb0bde 0x23f4449815300da 0x19cc3d18b6917be 0x12c1b082e104de) (w 0xdac16d85cd0b96 0x23ec01586ff0baa 0x1fec00b88bd0016 0x2cca031c8ed1602)) (q (w 0x129400f81d90376 0x67c5688b2b053e 0xf14577889302aa 0xe741dc8c591522) (w 0x1fec3d1807b00c6 0x1bfc13785d505c6 0xac00588fb05c2 0x7e00b88bd06c2)))))) (q (q (q (q (q (w 0x1bfc5808621014d 0x7e00f8017117a 0xac3d1821d023d 0x23ec00f854d0a9e) (w 0xac10e40638016 0x27417e889280f7 0x69c0dd80c3001a 0xd8401582e3033e)) (q (w 0x18c2a48017117a 0x153c03d81450dda 0x2c47d801f0a9a 0x3c449400d8f46) (w 0xf2c62c828f0376 0x22f41b08063001a 0x266a006c02b002e 0x25ec476401f8c2a))) (q (q (w 0x98a006c8fd001a 0x2fd45938087034a 0x22f400588fb12ba 0x6ec3a581bf002e) (w 0x1ee0928c4a80c7 0x5c45e80031201 0x1e420640039126 0x18c0f3808f0b3e)) (q (w 0x16ac64989ad17ea 0x1d9430e8967144e 0x6ec03987070e62 0x3443d866512f6) (w 0x22f402388fd00da 0x2c47d802b002e 0xc318889311da 0x34034887a8007)))) (q (q (q (w 0x5c45e88ed1126 0x19cc001805111f6 0x14433a8c6d0016 0xe00586730006) (w 0x233c4808a6511f9 0x28bc6ed841517a6 0xc482850b07f2 0x182006c00b11f6)) (q (w 0x354423832115ba 0x240c00b88bd001a 0x25242e7400d91da 0x3427d88de8057) (w 0x7844f281d480a3 0x1f415c8a731836 0x175434f8e331202 0xccc344868501a2))) (q (q (w 0xc48287a305d2 0xc3405680510a96 0x22f400588fb1126 0x240c00688df002e) (w 0x2584024406190c2 0x241434482ed1c66 0x1a7c48040498006 0x22a408683091412)) (q (w 0xc482834f06fa 0x299a031c017117a 0x211c5f0802f034e 0x1a7c0e980d11202) (w 0x18c34282ed0092 0xc482886100c2 0x23ec449830d015a 0x240c00b88bd0016))))) (q (q (q (q (w 0xabc4e58846805f 0x7e41e383c5034e 0x45c550839f005e 0x1a24454834f05d2) (w 0x1024467830d1342 0x224c27e8003120a 0x2c47d8017117a 0x3446f80ad1206)) (q (w 0x2adc2fd810c8093 0x1aec010406186fa 0xca442381a70216 0x74c01782ed042e) (w 0x1242ea80610b3e 0x224c18684fd0812 0x22f402885470a96 0x237c0018905002e))) (q (q (w 0x240c00588fb001a 0x32f4046402f815a 0x22f418682fb005e 0x1264498903002e) (w 0x211c1948ad91531 0xd3c1e38199034e 0xbc17d80df0092 0x2c47d8893061a)) (q (w 0x3446f8017117a 0x12940df40519206 0x36c12c876b02aa 0x22a400189050b72) (w 0x18c5b6807c80c7 0x22a41be85cf03a6 0xe7c1d283a704ce 0xb6c00b88bd073a)))) (q (q (q (w 0x18e0178003120a 0x9ca024c8930092 0x69c48080c1056e 0x1841e383c513ee) (w 0x152c14f8049069e 0x14427c84fd0a8e 0x1e8c449830d00c6 0x241416d8017117a)) (q (w 0x23ec00688df0006 0x2412006c9030016 0x22a2024c00317a6 0x224c00b88bd01fa) (w 0x23f2028c00d10c2 0x173c0e982210406 0xc482802f00a2 0x240415c8903063e))) (q (q (w 0x218400b88bd0092 0x47a006c893001a 0xbe2c2811b048e 0xa24170815d0111) (w 0x224a024c1e31462 0x22f40bf81810606 0x146006887b002e 0x161c08f815f13dd)) (q (w 0x67c028806196f6 0x29d4722801f037e 0xc01486e50ed6 0x22f4006887b062e) (w 0x240c00588fb002e 0x162200fc8fd0f46 0x57c31c85a9039e 0xb8c5ad83cb02ee))))))) (q (q (q (q (q (q (w 0x2241af8a91034a 0x1b943b588fd003e 0x2c47d80290f46 0x21ec00b88bd062e) (w 0x7e4818003001a 0x23f2031c61318dd 0x12242e080698c1e 0x6fc38d8747048a)) (q (w 0x7744f98a750052 0x175c63280630b3e 0x22f4006887b003e 0x1702028c051002e) (w 0x1c64356824507da 0xd7c5c782e280f3 0x22f418b800b11f6 0x3443d8903002e))) (q (q (w 0x23ec1c489f280fb 0x1a403c40878016 0x1f4043811f02de 0x167c0ee806300a2) (w 0x29d400f89f30bae 0x2c47d80290f46 0x3443d8017117a 0xc5b689048017)) (q (w 0xa4454800b1202 0x5c45e800d10f6 0x2e18b8a7e8007 0x3645c8539117d) (w 0x210200bc0cd037d 0xa00fc8bb1822 0x9c2014c0090cde 0x240014051834a)))) (q (q (q (w 0x74c0fc8e2680c7 0xe742ea859f05f2 0x199c49188c9061a 0x240ce83b10006) (w 0x67444f8a3706d6 0x1a600480030cce 0xd1a03cc30d05f1 0xdd416881011a72)) (q (w 0x31a03ec6a70762 0x21e3dd88f912f6 0x21a046c6a50505 0x199c47c813113fa) (w 0x67404680878006 0x3bc00b40918012 0x4425288f901e2 0x2c4c04883b70772))) (q (q (w 0x8242cf859d05f6 0x232418680790416 0x67466b886d00fa 0x258c0a985d50f76) (w 0x199c4918917113e 0x23e200bc0090006 0x199c17b809194aa 0xe7404681c10006)) (q (w 0x1d9a046c009033a 0x16ac259861d036a 0xe941d3808d0b5e 0x16e4436807d1192) (w 0x199c4b18631033a 0x1ca03ec0090006 0x18743b282fd02fa 0x16bc2d584b3052e))))) (q (q (q (q (w 0x5c03e830f0406 0x18c449185b9122e 0x240018667113e 0x16741fe8230802f) (w 0x3641af8bce80fb 0x84438380c9125e 0x10040dd88db11d6 0x1f442983e90806)) (q (w 0x1eec4b7821b01e2 0x2c4c60d859d00f2 0xc3417d80df0b3e 0x2364918cd710da) (w 0x92c38b8a13041d 0x23e4078808d00e6 0x1e40e28c1b05f6 0x2324252830d0b3e))) (q (q (w 0xedc1dc83b10022 0x1a40ce85b9073a 0xc3338923023a 0xca411b40738012) (w 0x7744368887009a 0x10b421380070426 0x214c17b85af0402 0x23e43dd80f101d2)) (q (w 0x644263404d83a6 0x70204cc08501f6 0x127c04c80918122 0x266412985c700d6) (w 0x245c10a808d009a 0x232401f830d1836 0x33f408e8069033a 0x5c44f80731246)))) (q (q (q (w 0x23e425280850baa 0x26600480030cce 0x1c00c81dd110d 0x227c3dd80671b46) (w 0x2954429891711f2 0x70460881a1008e 0x23e444f811d033a 0x6600480030cce)) (q (w 0x26400c86a9029d 0xc333889f00e6 0x2142ea80170012 0x67200cc5d50b3e) (w 0x5c44f80731a26 0x2400186670baa 0x169c0d084d8810b 0x14c15b80770c86))) (q (q (w 0xd7c52c88ea80a7 0x14c497821103be 0x1c1c02682fd14ba 0x6ec04684870ea2) (w 0x3dc03583f9036a 0x39144cc82530b3a 0xc3448b82150b3e 0x1eec0ce88c9007e)) (q (w 0x248c67e811d00d2 0x5c44f88f900e6 0x2400186670baa 0x64042801102e2) (w 0x21b405088da807f 0x1f406f808710a6 0xbe417d896f19ae 0x3dc0d6872d075a)))))) (q (q (q (q (q (w 0x248c3dd866f1c8a 0xef4001866711f2 0xc3338171122e 0xda029c59d0012) (w 0x294c0818371130a 0xc1c188888710a6 0x4401f80530602 0x67444f8019010a)) (q (w 0x248c00b811d0baa 0x5e00480030cce 0x37c42980c50155 0x41c47c82fb12de) (w 0x232423e8473061a 0xe741dc83b10022 0xc333889f1246 0x1a42e5804b04b2))) (q (q (w 0x5c2e68009033a 0x1854022808c8023 0x1a94354811d1192 0x1c12f81a11262) (w 0x82410580f101de 0x199c3dd82f905f6 0x7240f840198006 0x3bc02682f70b5e)) (q (w 0x22a01fc8f90f76 0x169c27d80b500ee 0x144c29481f1085a 0x2e401b829b0a22) (w 0x297417e88db0412 0x1a9408e877d007e 0x96410a82430f76 0x3c1de88f90032)))) (q (q (q (w 0x172c0258347069e 0x1b400b85cd00d2 0x245c34e819d113e 0x2400186670022) (w 0x6d420d85aa807f 0x6844bd8631047a 0xfc0e081310d66 0x16e41de800f00da)) (q (w 0x245c47c889f0f76 0x172c0258347069e 0x67400b85cd00d2 0xc33380110d3a) (w 0x134288400f8012 0x474098877b00ce 0x17c35483d7110e 0x6400788c9130e))) (q (q (w 0x96410a869d113e 0x199c491891711f2 0x441a3834f0006 0x173403485cb0096) (w 0x3e004819d002e 0xc1c4648987110d 0x172c025800f061a 0x5c03489230b9a)) (q (w 0xc333819d113e 0x12c2e5400f8012 0x5c034819d0b9a 0x38d442940118012) (w 0xf467f8a1711d6 0x199c47c819d0382 0x227c05580ad0006 0xfcc01680030cce))))) (q (q (q (q (w 0x3ec2ac8069097a 0x6740078011091a 0x6600b85cb0012 0x23240ee806d000d) (w 0xd3c1ba892505c2 0x293444f8917110e 0x1eec0d085111b3a 0x11dc03580110ab2)) (q (w 0x23e449181c104a6 0xee40b880030cce 0x3ec2e584bd009e 0x5c00c85cd04b2) (w 0x3e004819d001e 0x106467b80931b45 0xc5c2d581f905c2 0x23243c78887156a))) (q (q (w 0x6741a78bad14fa 0x248c310862d0c1a 0x240018667122e 0xd1423b800f0036) (w 0x67408883b90b92 0x1062008c009001e 0xc333800f0c1a 0x103c1fb40178012)) (q (w 0x199c48b80171b46 0x1ac00bc0090006 0xee41a381390033 0x24007819d0222) (w 0x10bc0638510805b 0x1eec2ac850f0b56 0x23e400789170c1a 0xf600480030cce)))) (q (q (q (w 0xf40cb816b0031 0x67400781110772 0xfda00cc3e90012 0xf65d686a901ba) (w 0xdc46d844b04a1 0x1eec1fc8413081e 0x121c00480030cce 0x259c57682db07ee)) (q (w 0x245c30685ab0412 0x4440c98185007a 0xc333819d001e 0x44c6af40378012) (w 0x1f5c04982390476 0xf43c7803714fa 0x21b4316801b042a 0x440c9818512ce))) (q (q (w 0x1834310819d0222 0xc333800f122e 0x6406f80910012 0x337c01683410366) (w 0x199c0ce80110ba2 0x97a008c0090006 0x1eec47c801980ce 0x47408881710c1a)) (q (w 0x199c00789170c42 0x26c00dc0090006 0x3c08883b900b2 0x221a01bc009033a) (w 0x7440e981eb05c2 0x259c2d5886d03f2 0xc33389170c1a 0xd0401ec009001e)))))))) (q (q (q (q (q (q (q (w 0x4440d980370276 0x44004819d001e 0xdc44434037869e 0xfe18683071192) (w 0x199c4918037113e 0xde004819d0006 0x4401b8acd0539 0x67400781110772)) (q (w 0x107420c40118012 0x3c00186670c1a 0xfc49140378012 0xc333889f007f) (w 0x362022c009033a 0x2dc42988eb035e 0x28a025c0ad015e 0x23c097840d016a))) (q (q (w 0x136431d826b0112 0x6ec39c87510e0e 0x1c217842d036a 0x13610582090032) (w 0x82c05981e50049 0x6c2d582e30ef6 0x2eb41b88487110e 0x248c3dd819d077a)) (q (w 0x245c08881710c1a 0x18842da8217023a 0x3c02281b3069e 0x6e00480030cce) (w 0xb8c02580f50381 0x5c43dd819d0016 0xd3c2da85b30222 0x245c30685ab0416)))) (q (q (q (w 0xc33389230366 0x240078621023a 0x29540264025808a 0x944438a7d090e) (w 0x1c217825f0376 0x16ac2d482090416 0x67447c801b1192 0x4440b8860d0f76)) (q (w 0xc3338917023a 0x3c31085b3087a 0xdc00881b30012 0x1a2c6cc80908037) (w 0x240018667033a 0x64c06f85b3001e 0x3c3108111030a 0x4601b80110036))) (q (q (w 0xd1412985c90059 0xdc0ce81110772 0xa740088009001e 0x4441dc8011159a) (w 0x46004819d001e 0x1ac2e18037002d 0xd143108cfd050a 0x4441dc80110b8a)) (q (w 0x5e004819d001e 0xfc00b803d0275 0xd141a6834f113e 0x4441dc80110b8a) (w 0xc333800f033a 0x231a007c14d0012 0x465ff889d0072 0x228200bc233001d))))) (q (q (q (q (w 0x19ac001401b80ba 0x26e43db40038012 0x9601382408013 0x9d2003c0f1000d) (w 0x2d440a040278022 0x60008064805b 0x3c01481f710e1 0xe64f08062806f)) (q (w 0x135c2c584d100a1 0x157429f8032807b 0x1c544d3858d0abe 0x2cdc22384431726) (w 0x135c32082b304d6 0xfe29f822a8067 0x1122022c58d187a 0x11402881a71726))) (q (q (w 0xf42af81bd0d92 0x19041598033084a 0xce26b8b370c76 0xe201ec037031d) (w 0x270400786a1199a 0x81c0da404580c6 0x10c439e87430396 0x6d40448e448097)) (q (w 0x12c3a1873b016a 0x13e420181370862 0x21e2025cb250a72 0x18c022887d14aa) (w 0x58c0dc81ca809b 0x2c7c5b5863303aa 0x185c5928a11026e 0xba027c1a1085a)))) (q (q (q (w 0x16c2ce85e90c66 0x18540b181bb0e66 0x5f44d4402f8c2e 0x10b4027802f02ea) (w 0x21fc3c488790342 0x220c01b8873007a 0x11443e8039002e 0x156c43c403780c6)) (q (w 0x18c022887d006e 0x156c11e886e806f 0x1e242d585a910f2 0x18c022887d10fe) (w 0x21e201bc04d006e 0x21fc031803703f6 0x1d0a01bc04510fa 0xe621980c10de2))) (q (q (w 0x8bc125829718ad 0x13440d084230306 0x67c26b811b00c6 0x494151403d934e) (w 0x17742ed81a502ce 0xfe29d803e808b 0x622001c0031235 0x265a026c1a5033e)) (q (w 0x19ac48d40518a36 0xd0c335826480a7 0x1660078063031e 0x7ca02dc55b0479) (w 0x6fa02fc3171522 0x18544c140658abe 0x1ae1be8bf080d3 0x98401d830d01a5)))))) (q (q (q (q (q (w 0x30ac1868b0680e7 0x6c0088d6900e6 0x1ce008830100d6 0xc0403580291165) (w 0x1682008c0730022 0x1054134406b87f2 0x1de0fd891480e7 0x3622039c0d500e5)) (q (w 0x1a2461a85d5149e 0x35c2ea8c6c80fb 0x1f82042c6891c66 0xbcc0f682f303de) (w 0x74c0358508810f 0x1ae06a851b139a 0x19ac426829311e5 0x2b40318931003e))) (q (q (w 0x181a045cc350362 0x1a242858415010e 0x1ac0458bd300fa 0x229a035c08500fa) (w 0x22c203ec83f1822 0xe7c03e40859a5e 0xf1c0d3801c80fb 0x7c45f401d812a)) (q (w 0x2aa401f401f9116 0x34c4488a19030e 0x69c4c083cb00fa 0x740f48a57010a) (w 0x18c5e98105003e 0x1ac1be834f0022 0x228c054803c803b 0x156c3c888b11112)))) (q (q (q (w 0x24c4014803f80c6 0xdf408685b900c6 0x740398bd31ad2 0x2f34008806b156e) (w 0x46035837d00c6 0x4400ec66f1141 0x46035806306fa 0x371c014cb650219)) (q (w 0x14413d8c8880d7 0x181c2508a5880a3 0xdc38180f900b2 0x1ce61a834f0022) (w 0x1ed403ec66f028d 0x1c0c61a806300e6 0x14ec6e9406b80d6 0x21628d805080e7))) (q (q (w 0x1cc041807b0b15 0x5d40224073834e 0x269c01e84230306 0x26ca01ec06309a2) (w 0xf2022c1a50a7e 0x11452a81a1138e 0x179c4fc403d80c6 0xcc0b1812500f7)) (q (w 0x135c2c681a511e2 0x156c2af88cd0016 0xdc01d81230a52 0x2db44bf80631262) (w 0x21e008806b031e 0x107c077802f0031 0x234c216888d005f 0x68452a88d7007a))))) (q (q (q (q (w 0xf65b6806309ea 0x49447881630065 0x28b44d3853f033e 0xf446688f509a2) (w 0x18c49880370016 0x1ac0c78b6d12fe 0x230201ec0870022 0xf445d88b7138e)) (q (w 0x1dc47b403d810e 0x1ac01e88d9121a 0x271460f403d80c6 0x52c54881a506be) (w 0xc203bc0890bce 0x594422851b01e6 0xc621e84f5081a 0x1341af81190b19))) (q (q (w 0xc40028401005a 0x16bc30681f91c4e 0x16740e980810b52 0x12439f80770b3e) (w 0x6ec0df81bd0e62 0x1653a879f087a 0x23c400280671121 0x1574335852911e6)) (q (w 0x48c038855b0abe 0x2db401b80630076 0x1ac008818f007a 0x1cc042884e800b) (w 0x2c48c89130aca 0x2db43d988c50cd6 0xdc01e8071087a 0x1ac0088063000a)))) (q (q (q (w 0x10b4017828c8063 0x10f427a88c31222 0x140388a550a1e 0x19ac0188037007a) (w 0x1ac0c7897f00c6 0x21456f40498022 0x2dac028802680e7 0x179c04480210386)) (q (w 0x2cfc51981dd01da 0x11453a802f01c6 0x295421e803709ea 0x143c216856512fe) (w 0x44035818f00c6 0x77403380068043 0x1cc01080131116 0x1c452a83350ce6))) (q (q (w 0x142878037007a 0x63c4bf803100c6 0x4e024801100d6 0x1840ea84a702c1) (w 0x860d380830b16 0x16140c584d50099 0x18dc07540278b0e 0x69c010858b0b52)) (q (w 0x2144224021804e 0x22443cf806d0042 0x23d453a8b6f11e2 0x1403880131176) (w 0xdc031806b031e 0x1601e8b6d0022 0x227450b808510a1 0x1447b800304c2))))))) (q (q (q (q (q (q (w 0x192001c06b007a 0x16342c5853f024a 0x10b40174005809a 0x19c0038a548027) (w 0xbe001810c800f 0x68452a843d0025 0x222401f88ad0ab6 0x19bc03184f5114e)) (q (w 0x16e400b89310242 0xdc0318009005e 0xc008806b031e 0x1ec03480048023) (w 0x4400d401389ae 0x185c00940038006 0x8ac32140118066 0xa2a009c08909b2))) (q (q (w 0x4a00dc9ad084e 0x22450140138e96 0xbe0df81bb024a 0x6ec01780550025) (w 0x129c254850e8027 0xc62a28b80805f 0x2c7c08f854716fd 0x2600487888067)) (q (w 0x136a01ec0810b39 0x1042e7403f8e9e 0x19ac4728b25015a 0x18c0018931021a) (w 0x3440154041820a 0x23742ad8a171086 0xdf4719800300c6 0x10447089a10baa)))) (q (q (q (w 0xc4478003020a 0x12629c89308057 0x136015810500c6 0xca028c10500e1) (w 0x17a42ad81a1024e 0x257448988f10316 0x1bbc319803e8067 0x2dac02d80c10b56)) (q (w 0x684508804512f6 0x16a201fc55b1822 0x62c2f4804b0296 0x167c019803f11ea) (w 0x13ec4c4829b12ba 0x4fa019c4f90806 0x62c58f8b6b14f2 0x226c0698891112e))) (q (q (w 0x2b42e781d30066 0x13e427d81370806 0xb6c028829b1312 0x10400b8063009a) (w 0x6a2019c02b020a 0x11c460815700ce 0xec45d80ff0b0e 0x1340c5888b003e)) (q (w 0x5c03188c5164a 0x41401988bf0082 0x1fc031401f8056 0x18c00180490057) (w 0xe2019c01f020a 0x68452a804501de 0x4840c580971822 0x13e420184fb12ba))))) (q (q (q (q (w 0x3bc02780188073 0x19bc453855b14aa 0x4dc4c480390242 0x43c03180171262) (w 0xcc015801d00c6 0x10416d80630006 0x19200cc01f020a 0x4c461401d8aba)) (q (w 0x6c09980670aca 0x246444c88f31222 0x260456380310cd6 0x15ec03180030052) (w 0x3332009c019006e 0x18c009807d0d42 0x7941ae80748027 0x5140178af08037))) (q (q (w 0x143c170835d1422 0x2fc205840303fa 0x13ec27c8b530ab6 0x1ebc46188f312ba) (w 0x7e498866b0a72 0x2264479806d0085 0x24c4335801f1186 0xc0c78ac71312)) (q (w 0x64009803700c6 0x1e00381a0803f 0x162c1e083c300bd 0x4940ea81630c82) (w 0x18e401e85a88053 0x1bc4f280050c6e 0x1cec00080070052 0x91c294811f0042)))) (q (q (q (w 0x600d801100da 0xf041e1829f05c5 0x1dc2c68643005a 0x157c00e81bb03aa) (w 0x6c000818b004e 0x1cfc040400180da 0x18e40de85a90b3a 0xf2c0c583a70c6e)) (q (w 0x114548835f0b1a 0x403681a50a7e 0x238c473801b0022 0x647088b9111e) (w 0x225c1d2820500f1 0x17cc0c5813f0626 0x8a43ae84030b3e 0x15c5a984f9006a))) (q (q (w 0x2c29c8b25026e 0x1614d80311262 0x934114805d0029 0x22fc0068b2509f2) (w 0x4018829b000a 0x63c01b80630012 0x19cc00f80170b72 0x600c80130006)) (q (w 0x16031801700a5 0x1c6410482490391 0xd44044802503fa 0x93453a8b5309f2) (w 0x19c3db866b0046 0x227402c88e91702 0x247c48a88e90a72 0x44638013121a)))))) (w 0xc0318019006e 0x422000c001000a 0x780010686 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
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
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  intro h44 h50 h52 h58 h59 h61 h64 h110 h114 h123 h127 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3983,(R u1 Z6 1),(R u1 Z6 1)⟩,Z905,(R u50 Z1699 50),Z2794⟩,⟨⟨(R u71 Z311 71),Z4058,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1100 70),Z1895,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z528,Z4136,Z528,Z528⟩,Z1375,Z2158,Z3470⟩,⟨(R u7 Z706 7),Z1517,Z2444,Z3901⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3999,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z973 u52 52) u148 148),Z1749,(R u127 Z2834 127)⟩,⟨⟨(R u1 Z379 1),Z4077,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1148 71),(R u70 Z1950 70),(R u127 Z3293 127)⟩,⟨⟨Z574,Z4163,Z574,Z574⟩,Z1394,(R (R Z2272 u107 107) u124 124),Z3545⟩,⟨Z751,Z1536,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),(R Z3920 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4019,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1003,Z1803,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z442,(R Z4096 u115 115),Z442,Z442⟩,Z1191,(R u71 Z2002 71),Z3326⟩,⟨Z616,Z1462,Z2334,Z3649⟩,⟨Z791,Z1595,(R (R Z2723 u49 49) u181 181),Z3941⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4039,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1057,Z1848,Z2910⟩,⟨⟨Z477,Z4115,Z477,Z477⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z2042,Z3385⟩,⟨(R u6 Z653 6),Z1494,Z2387,Z3820⟩,⟨(R u50 Z858 50),Z1636,(R u50 Z2759 50),(R Z3960 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3987,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z913,(R u50 Z1707 50),(R Z2804 u114 114)⟩,⟨⟨Z315,(R Z4063 u91 91),Z315,Z315⟩,Z1110,(R u6 Z1912 6),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4142,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1380,(R (R Z2167 u105 105) u122 122),Z3489⟩,⟨(R u71 Z721 71),Z1522,(R (R Z2459 u64 64) u176 176),Z3907⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4005,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z982,Z1757,(R u127 Z2841 127)⟩,⟨⟨(R u65 Z405 65),Z4081,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1155 71),(R u7 Z1967 7),(R u127 Z3300 127)⟩,⟨Z579,Z1415,(R u61 Z2279 61),Z3551⟩,⟨Z760,Z1545,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3924⟩⟩,⟨⟨⟨Z163,Z4024,Z163,Z163⟩,(R Z1028 u5 5),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2892⟩,⟨⟨Z451,Z4100,Z451,Z451⟩,Z1198,Z2011,Z3353⟩,⟨Z625,(R Z1478 u125 125),Z2341,Z3670⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),(R (R Z1612 u64 64) u160 160),Z2742,Z3947⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4044,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1071 6),Z1852,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z484,(R Z4120 u124 124),Z484,Z484⟩,Z1307,Z2049,Z3412⟩,⟨(R u70 Z670 70),Z1500,(R Z2406 u63 63),Z3854⟩,⟨Z872,Z1640,(R u50 Z2766 50),(R Z3967 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3991,(R u65 Z25 65),(R u65 Z25 65)⟩,Z925,Z1721,Z2809⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z4067 u91 91) u107 107),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1120 7),(R u6 Z1923 6),(R u127 Z3245 127)⟩,⟨⟨Z560,(R Z4153 u115 115),Z560,Z560⟩,Z1385,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3498⟩,⟨(R u71 Z729 71),Z1528,(R Z2482 u110 110),Z3911⟩⟩,⟨⟨⟨Z88,(R Z4009 u124 124),Z88,Z88⟩,Z990,Z1768,Z2859⟩,⟨⟨Z425,Z4086,Z425,Z425⟩,Z1168,(R u7 Z1976 7),Z3310⟩,⟨Z592,(R (R Z1425 u91 91) u124 124),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3632⟩,⟨Z775,(R u127 Z1564 127),Z2692,Z3930⟩⟩,⟨⟨⟨Z189,(R Z4029 u124 124),Z189,Z189⟩,Z1037,Z1837,Z2898⟩,⟨⟨Z459,Z4105,Z459,Z459⟩,Z1207,Z2022,Z3372⟩,⟨(R Z631 u69 69),Z1482,Z2346,Z3696⟩,⟨(R (R Z840 u89 89) u113 113),Z1621,(R (R Z2751 u113 113) u125 125),Z3951⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4049,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1077 6),Z1880,(R (R u61 Z3129 61) u63 63)⟩,⟨⟨Z493,(R (R Z4126 u107 107) u115 115),Z493,Z493⟩,(R (R Z1319 u89 89) u122 122),Z2060,Z3420⟩,⟨Z686,Z1508,(R u127 Z2416 127),Z3868⟩,⟨(R Z894 u114 114),(R u65 Z1670 65),(R u50 Z2771 50),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3995 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,Z952,(R Z1744 u114 114),Z2818⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4072 u91 91),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1139 71),(R u70 Z1938 70),(R u127 (R u123 Z3256 123) 127)⟩,⟨⟨Z566,Z4158,Z566,Z566⟩,Z1390,Z2262,Z3517⟩,⟨Z739,Z1532,(R Z2487 u110 110),Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4015,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z999,(R (R Z1797 u107 107) u115 115),Z2875⟩,⟨⟨Z433,Z4091,Z433,Z433⟩,Z1181,(R u71 Z1994 71),Z3319⟩,⟨Z609,(R u61 Z1443 61),Z2330,Z3641⟩,⟨Z786,(R u127 Z1576 127),Z2700,(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4034,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1045,Z1841,Z2906⟩,⟨⟨Z468,(R Z4110 u124 124),Z468,Z468⟩,Z1214,Z2033,Z3378⟩,⟨(R u6 Z647 6),Z1487,Z2382,Z3756⟩,⟨Z850,Z1629,Z2755,Z3956⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4053 u107 107),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1093 70),Z1886,(R u61 Z3168 61)⟩,⟨⟨Z501,(R Z4130 u107 107),Z501,Z501⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3443⟩,⟨(R u7 Z695 7),Z1512,(R Z2430 u107 107),Z3896⟩,⟨Z898,Z1693,Z2783,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3984,(R u1 Z15 1),(R u1 Z15 1)⟩,Z907,(R u50 Z1701 50),(R Z2800 u114 114)⟩,⟨⟨(R u71 Z312 71),Z4059,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1102 70),(R Z1900 u69 69),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z532,(R Z4137 u124 124),Z532,Z532⟩,Z1376,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3471⟩,⟨(R u71 Z714 71),Z1518,Z2450,Z3902⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4000,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z975 u52 52) u148 148),Z1751,Z2835⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z4078,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R u71 Z1150 71),(R Z1952 u110 110),(R u127 Z3294 127)⟩,⟨⟨Z575,(R Z4165 u124 124),Z575,Z575⟩,Z1395,(R (R Z2273 u107 107) u124 124),Z3546⟩,⟨Z752,Z1537,(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3921⟩⟩,⟨⟨⟨Z141,Z4021,Z141,Z141⟩,Z1004,(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z443,Z4097,Z443,Z443⟩,Z1193,(R u71 Z2003 71),Z3328⟩,⟨Z618,Z1468,Z2335,Z3651⟩,⟨Z792,Z1601,Z2729,Z3942⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4040,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1060 6),Z1849,Z2911⟩,⟨⟨Z478,(R Z4117 u115 115),Z478,Z478⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),Z2043,Z3386⟩,⟨(R u70 Z661 70),Z1496,Z2389,Z3823⟩,⟨(R u50 Z860 50),Z1637,(R u50 Z2760 50),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3988,(R u65 Z21 65),(R u65 Z21 65)⟩,Z916,(R u50 Z1710 50),(R Z2805 u114 114)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4064 u91 91),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1113 7),(R u6 Z1918 6),(R u127 (R u123 Z3242 123) 127)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4143,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1381,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3491⟩,⟨(R u71 Z723 71),Z1523,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3908⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4006,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z984,Z1758,(R u127 Z2846 127)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4082,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1156 71),(R u7 Z1968 7),Z3304⟩,⟨Z580,Z1418,(R (R Z2298 u41 41) u173 173),Z3602⟩,⟨Z761,Z1546,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),(R Z3927 u115 115)⟩⟩,⟨⟨⟨Z164,(R Z4026 u115 115),Z164,Z164⟩,Z1032,Z1828,Z2895⟩,⟨⟨Z453,Z4102,Z453,Z453⟩,Z1200,Z2013,Z3355⟩,⟨(R Z627 u69 69),(R (R Z1479 u89 89) u125 125),Z2342,Z3689⟩,⟨(R u65 Z821 65),(R (R Z1613 u64 64) u160 160),(R (R Z2747 u113 113) u125 125),Z3948⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4045 u124 124),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1073 6),(R Z1874 u5 5),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z486,Z4121,Z486,Z486⟩,Z1312,Z2051,Z3413⟩,⟨(R u70 Z673 70),Z1502,Z2410,Z3865⟩,⟨Z873,(R u1 Z1644 1),Z2767,(R Z3968 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3992,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z949 u91 91) u115 115),Z1724,Z2810⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4068 u91 91),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1127 7),(R u6 Z1924 6),(R u127 Z3247 127)⟩,⟨⟨Z561,(R Z4154 u115 115),Z561,Z561⟩,Z1386,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3500⟩,⟨(R u71 Z730 71),Z1529,(R Z2483 u110 110),Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4010 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z992,Z1769,Z2862⟩,⟨⟨Z427,(R Z4087 u124 124),Z427,Z427⟩,Z1172,(R u7 Z1977 7),(R Z3316 u124 124)⟩,⟨(R Z601 u5 5),(R (R Z1426 u91 91) u124 124),(R (R Z2326 u110 110) u125 125),Z3633⟩,⟨Z777,(R u127 Z1569 127),(R (R (R Z2694 u114 114) u115 115) u124 124),Z3931⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4030,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1039,Z1838,Z2902⟩,⟨⟨Z460,(R Z4107 u115 115),Z460,Z460⟩,Z1210,Z2023,Z3373⟩,⟨Z633,Z1483,Z2348,Z3743⟩,⟨Z845,Z1622,(R (R Z2752 u113 113) u125 125),Z3952⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4050,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1086 70),Z1881,Z3158⟩,⟨⟨Z495,(R Z4127 u107 107),Z495,Z495⟩,(R (R Z1320 u89 89) u122 122),Z2061,Z3425⟩,⟨(R u7 Z688 7),Z1509,(R u127 Z2418 127),Z3870⟩,⟨(R Z895 u114 114),(R u65 Z1673 65),Z2777,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3996 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,Z954,(R Z1745 u114 114),Z2819⟩,⟨⟨Z368,(R Z4073 u91 91),Z368,Z368⟩,(R u71 Z1142 71),(R u70 Z1941 70),(R u127 Z3257 127)⟩,⟨⟨Z568,(R Z4159 u124 124),Z568,Z568⟩,Z1391,Z2264,Z3519⟩,⟨Z745,Z1533,(R u50 Z2560 50),Z3917⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4016,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1000,(R (R Z1798 u107 107) u115 115),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z434,(R Z4092 u107 107),Z434,Z434⟩,Z1184,(R u71 Z1997 71),Z3320⟩,⟨Z610,(R (R Z1449 u25 25) u157 157),Z2331,Z3642⟩,⟨Z787,(R Z1581 u91 91),(R u61 Z2702 61),Z3935⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4035,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1048,Z1842,Z2907⟩,⟨⟨Z469,Z4111,Z469,Z469⟩,Z1269,Z2034,Z3380⟩,⟨(R u6 Z648 6),Z1488,Z2383,Z3757⟩,⟨(R u50 Z852 50),Z1633,Z2756,Z3957⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4054,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1095 70),Z1889,Z3178⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z4132,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3445⟩,⟨(R u7 Z697 7),Z1513,Z2435,Z3897⟩,⟨Z900,Z1695,Z2787,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3985 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,Z909,Z1704,(R Z2801 u114 114)⟩,⟨⟨(R u71 Z313 71),(R Z4060 u124 124),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1103 70),(R Z1901 u69 69),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4138,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1378,(R (R Z2165 u105 105) u110 110),Z3472⟩,⟨(R u71 Z717 71),Z1519,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3904⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4003 u115 115),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z976 u52 52) u148 148),Z1752,Z2836⟩,⟨⟨(R u65 Z396 65),Z4079,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1152 71),Z1958,(R u127 Z3298 127)⟩,⟨Z577,Z1412,(R (R Z2274 u107 107) u124 124),Z3548⟩,⟨Z755,Z1539,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3922⟩⟩,⟨⟨⟨Z161,(R Z4022 u107 107),Z161,Z161⟩,(R Z1025 u5 5),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2890⟩,⟨⟨Z448,Z4098,Z448,Z448⟩,Z1194,(R u71 Z2004 71),Z3351⟩,⟨Z619,(R (R Z1476 u89 89) u125 125),Z2336,Z3661⟩,⟨(R u1 Z795 1),(R (R Z1609 u64 64) u160 160),Z2730,Z3944⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4042 u115 115),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1063 6),Z1850,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z480,Z4118,Z480,Z480⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z2045,Z3388⟩,⟨(R u70 Z664 70),Z1497,Z2393,Z3824⟩,⟨(R u50 Z863 50),Z1638,(R u50 Z2764 50),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3989,(R u65 Z22 65),(R u65 Z22 65)⟩,Z919,Z1715,Z2806⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4065 u91 91),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1116 7),(R u6 Z1920 6),(R u127 (R u123 Z3243 123) 127)⟩,⟨⟨Z554,(R Z4144 u124 124),Z554,Z554⟩,Z1382,Z2188,Z3495⟩,⟨(R u71 Z726 71),Z1525,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3909 u91 91)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4007,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z985,Z1760,(R u127 Z2847 127)⟩,⟨⟨Z421,(R Z4084 u115 115),Z421,Z421⟩,Z1158,(R u7 Z1971 7),Z3305⟩,⟨Z586,(R (R Z1423 u91 91) u124 124),Z2317,Z3610⟩,⟨Z771,(R Z1558 u63 63),(R (R (R Z2617 u49 49) u52 52) u179 179),(R Z3928 u115 115)⟩⟩,⟨⟨⟨Z187,Z4027,Z187,Z187⟩,Z1034,Z1831,Z2896⟩,⟨⟨Z454,(R Z4103 u107 107),Z454,Z454⟩,Z1202,Z2016,Z3357⟩,⟨(R Z628 u69 69),(R (R Z1480 u89 89) u125 125),Z2343,Z3690⟩,⟨(R u65 Z824 65),Z1615,(R (R Z2748 u113 113) u125 125),(R Z3949 u91 91)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4046,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1074 6),(R Z1875 u5 5),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z487,(R Z4123 u107 107),Z487,Z487⟩,(R (R Z1317 u89 89) u122 122),Z2054,Z3415⟩,⟨(R u70 Z676 70),Z1505,(R u127 Z2411 127),Z3866⟩,⟨Z876,(R u1 Z1647 1),Z2768,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3993,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z950 u91 91) u115 115),Z1730,Z2812⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4069 u91 91),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1129 7),(R u6 Z1925 6),(R u127 (R u123 Z3254 123) 127)⟩,⟨⟨Z564,(R (R Z4155 u115 115) u124 124),Z564,Z564⟩,Z1387,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3501⟩,⟨(R u71 Z732 71),Z1530,(R Z2484 u110 110),Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4011,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z997,Z1773,Z2863⟩,⟨⟨Z428,Z4088,Z428,Z428⟩,Z1174,(R u7 Z1978 7),Z3317⟩,⟨(R Z602 u5 5),Z1428,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3635⟩,⟨Z781,(R u127 Z1570 127),(R (R (R Z2695 u114 114) u115 115) u124 124),Z3932⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4032,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1041,Z1839,Z2903⟩,⟨⟨Z463,Z4108,Z463,Z463⟩,Z1212,Z2025,Z3375⟩,⟨(R u6 Z635 6),Z1484,Z2351,Z3749⟩,⟨Z847,Z1627,Z2753,Z3953⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4051,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1089 70),Z1883,(R u61 Z3166 61)⟩,⟨⟨Z496,(R Z4128 u107 107),Z496,Z496⟩,(R Z1321 u122 122),Z2117,Z3427⟩,⟨(R u7 Z691 7),Z1510,(R u127 Z2422 127),Z3871⟩,⟨(R Z896 u114 114),(R u65 Z1679 65),Z2781,(R Z3973 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3997,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z957,Z1746,(R Z2830 u63 63)⟩,⟨⟨(R u1 Z370 1),(R (R Z4074 u91 91) u124 124),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1144 71),(R u70 Z1944 70),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z569,Z4160,Z569,Z569⟩,Z1392,Z2267,Z3521⟩,⟨Z746,Z1534,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4017 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1001,Z1799,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z437,Z4093,Z437,Z437⟩,Z1186,(R u71 Z1999 71),Z3321⟩,⟨Z612,Z1456,Z2332,Z3644⟩,⟨Z789,Z1587,(R u61 Z2714 61),Z3936⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4037,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1051 u69 69),Z1846,Z2908⟩,⟨⟨Z472,(R Z4113 u107 107),Z472,Z472⟩,Z1280,Z2035,Z3382⟩,⟨(R u6 Z650 6),Z1492,Z2384,Z3817⟩,⟨(R u50 Z854 50),Z1634,Z2757,Z3958⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4055,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1097 70),Z1890,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z526 u91 91) u107 107),(R Z4134 u115 115),(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3446⟩,⟨(R u7 Z703 7),Z1514,Z2437,Z3898⟩,⟨Z902,(R u50 Z1696 50),Z2788,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3986 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,Z911,(R u50 Z1705 50),(R Z2802 u114 114)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4061,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1105,Z1905,(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z4141 u115 115),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1379,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3488⟩,⟨(R u71 Z720 71),Z1520,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3906⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4004 u115 115),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z981,Z1754,(R u127 Z2840 127)⟩,⟨⟨(R u65 Z399 65),(R Z4080 u107 107),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1153 71),(R u7 Z1965 7),(R u127 Z3299 127)⟩,⟨Z578,Z1413,Z2276,Z3550⟩,⟨Z758,Z1540,Z2613,Z3923⟩⟩,⟨⟨⟨Z162,Z4023,Z162,Z162⟩,(R Z1027 u5 5),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2891⟩,⟨⟨Z450,(R Z4099 u124 124),Z450,Z450⟩,Z1196,Z2005,Z3352⟩,⟨Z622,(R (R Z1477 u89 89) u125 125),Z2340,Z3663⟩,⟨(R u1 Z798 1),(R (R Z1610 u64 64) u160 160),Z2736,Z3946⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4043,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),Z1851,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z481,Z4119,Z481,Z481⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),Z2048,Z3390⟩,⟨(R u70 Z667 70),Z1499,Z2395,Z3825⟩,⟨Z866,Z1639,(R u50 Z2765 50),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R u65 Z23 65),(R u65 Z23 65)⟩,Z921,Z1720,Z2807⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4066 u91 91),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1118 7),(R u6 Z1921 6),(R u127 (R u123 Z3244 123) 127)⟩,⟨⟨Z557,Z4145,Z557,Z557⟩,Z1384,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3496⟩,⟨(R u71 Z727 71),Z1526,Z2470,(R Z3910 u91 91)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4008,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z986,Z1763,(R Z2855 u115 115)⟩,⟨⟨Z424,Z4085,Z424,Z424⟩,Z1163,(R u7 Z1973 7),Z3306⟩,⟨Z587,(R (R Z1424 u91 91) u124 124),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3613⟩,⟨Z772,Z1562,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3929⟩⟩,⟨⟨⟨Z188,Z4028,Z188,Z188⟩,Z1035,Z1836,Z2897⟩,⟨⟨Z457,Z4104,Z457,Z457⟩,Z1204,Z2019,Z3359⟩,⟨(R Z630 u69 69),Z1481,Z2345,Z3692⟩,⟨(R u65 Z830 65),Z1616,(R Z2750 u125 125),(R Z3950 u91 91)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4048 u91 91),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1076 6),(R Z1876 u5 5),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z490,(R Z4124 u107 107),Z490,Z490⟩,(R (R Z1318 u89 89) u122 122),Z2059,Z3417⟩,⟨(R Z682 u110 110),Z1506,Z2412,Z3867⟩,⟨Z882,(R (R (R Z1661 u41 41) u49 49) u161 161),(R u50 Z2770 50),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,Z951,(R Z1742 u114 114),Z2813⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z4071 u91 91) u115 115),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1130 7),(R u70 Z1935 70),(R u127 (R u123 Z3255 123) 127)⟩,⟨⟨Z565,(R Z4156 u115 115),Z565,Z565⟩,Z1388,Z2260,Z3505⟩,⟨Z735,Z1531,(R Z2485 u110 110),Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4012,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z998,(R (R Z1796 u107 107) u115 115),Z2869⟩,⟨⟨Z431,Z4090,Z431,Z431⟩,Z1178,(R u71 Z1988 71),Z3318⟩,⟨(R Z604 u5 5),(R u61 Z1432 61),(R (R Z2328 u105 105) u125 125),Z3639⟩,⟨Z784,(R u127 Z1575 127),(R (R (R Z2697 u114 114) u115 115) u124 124),(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4033 u91 91),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1043,Z1840,Z2904⟩,⟨⟨Z466,Z4109,Z466,Z466⟩,Z1213,Z2028,Z3376⟩,⟨(R u6 Z644 6),Z1485,Z2353,Z3754⟩,⟨(R u50 Z849 50),Z1628,(R u50 Z2754 50),Z3954⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4052,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1091 70),Z1884,(R u61 Z3167 61)⟩,⟨⟨Z500,(R (R Z4129 u107 107) u124 124),Z500,Z500⟩,Z1339,Z2135,Z3441⟩,⟨(R u7 Z694 7),Z1511,(R u127 Z2424 127),Z3872⟩,⟨(R Z897 u114 114),(R (R Z1687 u105 105) u113 113),Z2782,(R Z3974 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3998,Z35,Z35⟩,Z963,Z1748,(R Z2832 u63 63)⟩,⟨⟨(R u1 Z373 1),(R Z4075 u91 91),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1146 71),(R u70 Z1947 70),(R u127 Z3292 127)⟩,⟨⟨Z573,(R Z4162 u124 124),Z573,Z573⟩,Z1393,(R (R Z2270 u107 107) u124 124),Z3524⟩,⟨Z749,Z1535,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R Z3919 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4018,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1002,Z1800,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z440,Z4094,Z440,Z440⟩,Z1190,(R u71 Z2000 71),Z3323⟩,⟨Z613,Z1457,Z2333,Z3645⟩,⟨Z790,Z1589,(R u61 Z2715 61),Z3940⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4038 u107 107),(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1053 u69 69),Z1847,Z2909⟩,⟨⟨Z474,Z4114,Z474,Z474⟩,Z1286,Z2038,Z3384⟩,⟨(R u6 Z651 6),Z1493,Z2386,Z3818⟩,⟨Z856,Z1635,(R u50 Z2758 50),(R Z3959 u107 107)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4057 u115 115),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1099 70),Z1892,Z3199⟩,⟨⟨Z527,Z4135,Z527,Z527⟩,(R (R Z1347 u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3469⟩,⟨(R u7 Z704 7),Z1516,Z2439,Z3900⟩,⟨Z903,Z1698,Z2793,Z3982⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
