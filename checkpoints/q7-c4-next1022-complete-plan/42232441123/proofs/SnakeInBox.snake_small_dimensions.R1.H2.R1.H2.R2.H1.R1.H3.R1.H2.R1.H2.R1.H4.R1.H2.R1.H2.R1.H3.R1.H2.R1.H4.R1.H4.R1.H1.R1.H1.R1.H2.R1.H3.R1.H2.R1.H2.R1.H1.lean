import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2457642 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (lf 16040452263) (lf 14966972615) (lf 13355938164705535279146)) (node (node (lf 14429708439) (lf 1884262) (lf 14429708439) (lf 14429708439)) (lf 1515577) (lf 122610110881943) (lf 1153052362329948336)) (node (lf 4228128799) (lf 11732412989545260630046) (lf 68725718605853) (lf 17249067257)) (node (lf 1035923583082487970) (lf 119310502125765) (lf 12986944728738600517712) (lf 3408183))) (node (node (node (lf 13691617436) (lf 119858042454056) (lf 13691617436) (lf 13691617436)) (lf 3691405331) (lf 1728595) (lf 7315742765)) (node (node (lf 12416458889) (lf 126458065109076) (lf 12416458889) (lf 12416458889)) (lf 1531963) (lf 66526426865737) (lf 16712114357)) (node (lf 14966579351) (lf 6644359235) (lf 139103053766813) (lf 3416479)) (node (lf 1400875) (lf 12175328513094859710530) (lf 1859683) (lf 3260753))) (node (node (node (lf 10134659219) (lf 128654940913716) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608782372) (lf 14430134467) (lf 69826438324271)) (node (node (lf 120407060603027) (lf 139652607492186) (lf 120407060603027) (lf 120407060603027)) (lf 102816351084699) (lf 14564368585) (lf 2072701)) (node (lf 15235080355) (lf 11953868503918762827842) (lf 69825498701915) (lf 3244303)) (node (lf 3020251173) (lf 5436448837) (lf 893027) (lf 3440987))) (node (node (node (lf 117108525670547) (lf 1523770) (lf 117108525670547) (lf 117108525670547)) (lf 31339772796951) (lf 121510330671253) (lf 140203773485231)) (node (lf 6241361941) (lf 139100906021045) (lf 121510733373595) (lf 210015244632158)) (node (lf 98967590600869) (lf 118211393167559) (lf 140202833862863) (lf 3178785)) (node (lf 15906349229) (lf 5436465223) (lf 130857387475110) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (lf 167129056133164) (lf 1712209) (lf 130307900334251)) (node (node (lf 118209782145171) (lf 2080894) (lf 118209782145171) (lf 118209782145171)) (lf 66524279119913) (lf 972895731106496662) (lf 811059)) (node (lf 6375596059) (lf 140200551866543) (lf 68725987057693) (lf 141304224751841)) (node (lf 92919941079177) (lf 119311039013061) (lf 141302345490653) (lf 3440955))) (node (node (node (lf 1695903) (lf 136350717116456) (lf 1695903) (lf 1695903)) (lf 12550840499) (lf 5704933395) (lf 8389500973)) (node (node (lf 972878684649324680) (lf 139652204838996) (lf 972878684649324680) (lf 972878684649324680)) (lf 32439015923739) (lf 136903762043093) (lf 1135043461982617780)) (node (lf 10805829789) (lf 14161584323) (lf 139103322218701) (lf 3547567)) (node (lf 96218878664867) (lf 129206375243971) (lf 811043) (lf 3375445))) (node (node (node (lf 12013723795) (lf 102266795671606) (lf 12013723795) (lf 12013723795)) (lf 103916265447589) (lf 8043744303020015894674) (lf 17114718443)) (node (node (lf 120409073901723) (lf 138553498501216) (lf 120409073901723) (lf 120409073901723)) (lf 846779546229620890) (lf 16711950553) (lf 1711436585126035516)) (node (lf 29139809902627) (lf 117111747322053) (lf 69825498701903) (lf 3178773)) (node (lf 7315234853) (lf 14027432139) (lf 7315677221) (lf 3375457))) (node (node (node (lf 14295670933) (lf 119859250413626) (lf 14295670933) (lf 14295670933)) (lf 11437260579666835947542) (lf 8117540287063797563540) (lf 17248936173)) (node (lf 12684861595) (lf 139100905971869) (lf 999920078253801626) (lf 141304358887647)) (node (lf 10847144912193109418018) (lf 127007486173379) (lf 122610245099679) (lf 3457321)) (node (lf 7449468971) (lf 6375989323) (lf 843817) (lf 3539315)))) (node (node (node (node (lf 17717329929) (lf 3506559) (lf 17717329929) (lf 17717329929)) (lf 97318457409704) (lf 114912858317001) (lf 129207851638955)) (node (node (lf 14563860629) (lf 126457259802696) (lf 14563860629) (lf 14563860629)) (lf 12416639145) (lf 53332287348821) (lf 2007251)) (node (lf 10805829787) (lf 860289795624386718) (lf 123709890978005) (lf 3162371)) (node (lf 97318121808009) (lf 972888033719779464) (lf 123709890961617) (lf 3227973))) (node (node (node (lf 1543675923) (lf 102266661453876) (lf 1543675923) (lf 1543675923)) (lf 12282388643) (lf 6107586627) (lf 139104127639757)) (node (node (lf 50031738724379) (lf 128657222615126) (lf 50031738724379) (lf 50031738724379)) (lf 11584834533905444192282) (lf 15101272279) (lf 141303956283577)) (node (lf 1335331) (lf 14161633475) (lf 9298167940976811344076) (lf 3178765)) (node (lf 129204227498147) (lf 129207314800843) (lf 7181459523) (lf 3490133))) (node (node (node (lf 1220629) (lf 117659958689846) (lf 1220629) (lf 1220629)) (lf 6936804533563976614036) (lf 12544200349672429731860) (lf 16040911055)) (node (node (lf 981886983818403986) (lf 138553901154406) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064504349) (lf 51133398278171) (lf 141304224522429)) (node (lf 3557105701) (lf 1630279) (lf 69825364418591) (lf 3211543)) (node (lf 11611234469) (lf 14027432133) (lf 1892455) (lf 3514795))) (node (node (node (lf 47832446984211) (lf 136351925076026) (lf 47832446984211) (lf 47832446984211)) (lf 101717107859607) (lf 9003002018649834291348) (lf 17248936113)) (node (lf 14832378013) (lf 1135011022429847708) (lf 53332555817045) (lf 140754603065566)) (node (lf 100617059377319) (lf 1035941177416278210) (lf 140202699579551) (lf 3211569)) (node (lf 11879702699) (lf 7449862223) (lf 991273) (lf 3424633)))) (node (node (node (node (lf 147339658756124) (lf 1376296) (lf 147339658756124) (lf 147339658756124)) (lf 3557187619) (lf 14027432137) (lf 1062978719843958954)) (node (node (lf 14563860617) (lf 139651399532616) (lf 14563860617) (lf 14563860617)) (lf 136901614280873) (lf 66526963769431) (lf 1728691)) (node (lf 10671579287) (lf 1144019320927797406) (lf 121510733455565) (lf 3227907)) (node (lf 792726454291169416) (lf 58829979623499) (lf 9445746397716005191840) (lf 3244363))) (node (node (node (lf 1812127763) (lf 117659824472116) (lf 1812127763) (lf 1812127763)) (lf 6863008549520194945170) (lf 14698586323) (lf 1135037413930401964)) (node (node (lf 10404368998033204142098) (lf 123159932829786) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399648923) (lf 123709622493385) (lf 1153058410180837560)) (node (lf 11476967587) (lf 5704818755) (lf 9298154428528259072156) (lf 3293453)) (node (lf 129205167055019) (lf 1679437) (lf 15504007331) (lf 3424599))) (node (node (node (lf 1243039678521843730) (lf 128655075131446) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 9002857884217955877012) (lf 134705007239381) (lf 140203773485287)) (node (node (lf 6241361947) (lf 139653681234026) (lf 6241361947) (lf 6241361947)) (lf 68723570810909) (lf 12765570287405265141786) (lf 1153060608667254972)) (node (lf 99517413531813) (lf 12027736546106405347394) (lf 123710025195679) (lf 3162395)) (node (lf 12685025453) (lf 15906480325) (lf 131407143297191) (lf 3457387))) (node (node (node (lf 10671546515) (lf 1736788) (lf 10671546515) (lf 10671546515)) (lf 855785096552530070) (lf 12617969311018801217558) (lf 17248690353)) (node (lf 8117414157133615939732) (lf 69823216705583) (lf 51133398294605) (lf 140203706269886)) (node (lf 127005338427555) (lf 48933703852103) (lf 9371954918371161129118) (lf 3473717)) (node (lf 11745452199) (lf 16040730831) (lf 61030076801099) (lf 3219847))))) (node (node (node (node (node (lf 548883) (lf 3473789) (lf 548883) (lf 548883)) (lf 16040583343) (lf 16040714439) (lf 131407546245323)) (node (node (lf 14429905047) (lf 1917034) (lf 14429905047) (lf 14429905047)) (lf 31339772813353) (lf 122609976533143) (lf 140753461969072)) (node (lf 6375612447) (lf 105015911309487) (lf 53332555767885) (lf 141304358969569)) (node (lf 1035927981531652258) (lf 110514274869385) (lf 12986944728738600517664) (lf 3424567))) (node (node (node (lf 385055) (lf 123156577386536) (lf 385055) (lf 385055)) (lf 3959840803) (lf 5839167571) (lf 68726792478797)) (node (node (lf 828750302433935496) (lf 128657088397396) (lf 828750302433935496) (lf 828750302433935496)) (lf 34638710399003) (lf 66526963769417) (lf 16980549845)) (node (lf 14966841503) (lf 6644392003) (lf 123709890928845) (lf 3449251)) (node (lf 58827831877675) (lf 120410416455883) (lf 843875) (lf 3342673))) (node (node (node (lf 10403094675) (lf 136351522422836) (lf 10403094675) (lf 10403094675)) (lf 11363464596172608782356) (lf 14430134419) (lf 69826438291535)) (node (node (lf 120409073885339) (lf 126458870415456) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844221098) (lf 16711885013) (lf 208915598770268)) (node (lf 12013887651) (lf 112713432342723) (lf 53332690001999) (lf 3260687)) (node (lf 4094009387) (lf 6241755205) (lf 811077) (lf 3490139))) (node (node (node (lf 117110136283283) (lf 109963645616186) (lf 117110136283283) (lf 117110136283283)) (lf 34638441930775) (lf 134705007206549) (lf 140203773452495)) (node (lf 6241624093) (lf 139100906021037) (lf 122610245001371) (lf 210015244632126)) (node (lf 1368103) (lf 127007486189767) (lf 140202833862815) (lf 3211553)) (node (lf 8707709976289488486564) (lf 6376005711) (lf 1071983720075411622) (lf 3391859)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (lf 11879702701) (lf 53331750412361) (lf 130307900137643)) (node (node (lf 118209782210711) (lf 116561655005256) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974313) (lf 999917878962077846) (lf 679987)) (node (lf 4228112407) (lf 140200551866527) (lf 68725718556749) (lf 17249050849)) (node (lf 101716705222823) (lf 114912455598217) (lf 123710025179345) (lf 3277117))) (node (node (node (lf 1695919) (lf 138549740404776) (lf 1695919) (lf 1695919)) (lf 12148170915) (lf 6107619411) (lf 16980484331)) (node (node (lf 972878685320429704) (lf 119861129461846) (lf 972878685320429704) (lf 972878685320429704)) (lf 11584834534455804051498) (lf 14564384981) (lf 2039929)) (node (lf 15100813471) (lf 15235326147) (lf 139103322218653) (lf 3383707)) (node (lf 102816082665643) (lf 129207314784459) (lf 7181492323) (lf 3391829))) (node (node (node (lf 12013756563) (lf 1490998) (lf 12013756563) (lf 12013756563)) (lf 103916265447573) (lf 1744981) (lf 16040943823)) (node (node (lf 120409073868947) (lf 139653010145376) (lf 120409073868947) (lf 120409073868947)) (lf 855786745484361882) (lf 16711885001) (lf 1711436585126035516)) (node (lf 3557072931) (lf 112163609419970) (lf 69825498701855) (lf 3227925)) (node (lf 7315365933) (lf 13758980293) (lf 892997) (lf 3408225))) (node (node (node (lf 117110136348821) (lf 123157785346106) (lf 117110136348821) (lf 117110136348821)) (lf 11437233557518980268054) (lf 9003002018649834406036) (lf 16040960209)) (node (lf 14832345243) (lf 851282596235411612) (lf 990912328639266970) (lf 141304358887615)) (node (lf 96218610196643) (lf 127008023044291) (lf 140202699612367) (lf 3162411)) (node (lf 4228243495) (lf 7449731147) (lf 8121016393) (lf 3252619)))) (node (node (node (node (lf 13490266249) (lf 98967321215016) (lf 13490266249) (lf 13490266249)) (lf 1466419) (lf 14027448525) (lf 1071986469458690250)) (node (node (lf 10805764233) (lf 128656283091016) (lf 10805764233) (lf 10805764233)) (lf 136901614297257) (lf 48934106603593) (lf 2007219)) (node (lf 10805829783) (lf 1144019321196298414) (lf 123709890977997) (lf 3187075)) (node (lf 101716168319113) (lf 972891882211819656) (lf 141302345474209) (lf 3227975))) (node (node (node (lf 1812111379) (lf 1474612) (lf 1812111379) (lf 1812111379)) (lf 12282388627) (lf 6107586579) (lf 139104127639725)) (node (node (lf 50031738740763) (lf 136353804124246) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559979) (lf 136903762043081) (lf 141303956054201)) (node (lf 2885984291) (lf 15235375299) (lf 8265136760400524181660) (lf 3195149)) (node (lf 129205167038635) (lf 129207314768067) (lf 7181459491) (lf 3539285))) (node (node (node (lf 46732801122323) (lf 119858981978166) (lf 46732801122323) (lf 46732801122323)) (lf 9002857885867424759972) (lf 12544182333624451366932) (lf 16040911023)) (node (node (lf 2214830107) (lf 139653412798566) (lf 2214830107) (lf 2214830107)) (lf 68723570860085) (lf 12765570287955625001034) (lf 1153060609204256988)) (node (lf 95119098552483) (lf 56630687899719) (lf 123710025195735) (lf 3227927)) (node (lf 12684992683) (lf 14832771277) (lf 7449927751) (lf 3391845))) (node (node (node (lf 47832447049751) (lf 138550948364346) (lf 47832447049751) (lf 47832447049751)) (lf 105015642841239) (lf 1761367) (lf 17248919761)) (node (lf 12684861589) (lf 1135011022027194524) (lf 53332555817037) (lf 140754603065534)) (node (lf 127005338443943) (lf 1035945575865442498) (lf 9371954918371161194702) (lf 3375413)) (node (lf 11879702695) (lf 14027448523) (lf 598057) (lf 3449251)))) (node (node (node (node (lf 1417373) (lf 109962437656616) (lf 1417373) (lf 1417373)) (lf 3557187603) (lf 15101206733) (lf 1071985919098699946)) (node (node (lf 14564139159) (lf 117661971955796) (lf 14564139159) (lf 14564139159)) (lf 16711622837) (lf 66526426882121) (lf 134155586912434)) (node (lf 12819095707) (lf 1597507) (lf 139103053766869) (lf 3293443)) (node (lf 828755251310133384) (lf 58829979639883) (lf 9445746397716005126304) (lf 3260747))) (node (node (node (lf 3422740499) (lf 119858847760436) (lf 3422740499) (lf 3422740499)) (lf 1482805) (lf 14295916739) (lf 1957999)) (node (node (lf 102815008792731) (lf 126458467762266) (lf 102815008792731) (lf 102815008792731)) (lf 105015911276715) (lf 136904298930389) (lf 136905573990584)) (node (lf 15235063971) (lf 46734412161093) (lf 9298167940976408625308) (lf 3326221)) (node (lf 129205167022243) (lf 5436448843) (lf 15772442819) (lf 3490135))) (node (node (node (lf 10537312403) (lf 136351656640566) (lf 10537312403) (lf 10537312403)) (lf 9002857885867424645268) (lf 134704738771141) (lf 131407411994831)) (node (node (lf 2214830101) (lf 138555109113976) (lf 2214830101) (lf 2214830101)) (lf 11658617006051033448476) (lf 122610379350219) (lf 1139544861982818492)) (node (lf 94569275629730) (lf 113812943986883) (lf 123710025162959) (lf 3195163)) (node (lf 15906250925) (lf 15906611405) (lf 130857387704518) (lf 3285391))) (node (node (node (lf 12282159251) (lf 1753174) (lf 12282159251) (lf 12282159251)) (lf 828762948696850582) (lf 12617996333166656798742) (lf 140753462198480)) (node (lf 1302559) (lf 69823216705567) (lf 68725718605909) (lf 141304359002361)) (node (lf 127005875298467) (lf 5436416071) (lf 9371954918370892693662) (lf 3506485)) (node (lf 12819226795) (lf 13893198023) (lf 61030076801067) (lf 3375485))))) (node (node (node (node (node (lf 548899) (lf 3506557) (lf 548899) (lf 548899)) (lf 8781505959783715651750) (lf 16040845519) (lf 131407546245291)) (node (node (lf 100615985488019) (lf 2031736) (lf 100615985488019) (lf 100615985488019)) (lf 66524279136309) (lf 999917878962176198) (lf 140753327751344)) (node (lf 2080595991) (lf 105015911309471) (lf 68725987057749) (lf 17249067233)) (node (lf 89462576903014139050622984) (lf 119311039013063) (lf 12986944728738600452128) (lf 3359035))) (node (node (node (lf 148439304618014) (lf 126455112319016) (lf 148439304618014) (lf 148439304618014)) (lf 3959840787) (lf 6107603027) (lf 68726792478765)) (node (node (lf 972865490509791368) (lf 136353669906516) (lf 972865490509791368) (lf 972865490509791368)) (lf 33539064487963) (lf 123709622509781) (lf 16980549813)) (node (lf 8191210140627843104918) (lf 13356277955) (lf 139103322218709) (lf 3482023)) (node (lf 58827831894059) (lf 129206509478091) (lf 876643) (lf 3227987))) (node (node (node (lf 12013707411) (lf 138550545711156) (lf 12013707411) (lf 12013707411)) (lf 11363446580124630417428) (lf 14698569923) (lf 13503516619794991923246)) (node (node (lf 102815008776339) (lf 128657893703776) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844221082) (lf 136904298930377) (lf 208915598770236)) (node (lf 15235113123) (lf 117111478853827) (lf 69825498701911) (lf 3293455)) (node (lf 7315234859) (lf 7315497029) (lf 811045) (lf 3277149))) (node (node (node (lf 12147990677) (lf 116560715481146) (lf 12147990677) (lf 12147990677)) (lf 34638307680279) (lf 134704470204565) (lf 140203773452463)) (node (lf 10805813403) (lf 139100906021021) (lf 999920078253867210) (lf 210015244501054)) (node (lf 56628540137507) (lf 127008023060679) (lf 122610245099727) (lf 3277089)) (node (lf 1433647) (lf 7449747535) (lf 991335) (lf 3424627)))) (node (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (lf 11879702697) (lf 53331750395977) (lf 131407411962027)) (node (node (lf 963870386419851410) (lf 117661166649416) (lf 963870386419851410) (lf 963870386419851410)) (lf 12416639157) (lf 999917328870719638) (lf 203416228479026)) (node (lf 6375596055) (lf 140200551833775) (lf 68725718556701) (lf 17249018081)) (node (lf 97318121824393) (lf 972891882211819716) (lf 141302345490641) (lf 3277119))) (node (node (node (lf 13825851550) (lf 139649252048936) (lf 13825851550) (lf 13825851550)) (lf 12148170899) (lf 5839151171) (lf 15906726093)) (node (node (lf 972878685320413320) (lf 123159664394326) (lf 972878685320413320) (lf 972878685320413320)) (lf 11584834534455804051482) (lf 123709622509769) (lf 206716306915384)) (node (lf 15100813469) (lf 13624729795) (lf 139103053717709) (lf 3211529)) (node (lf 129204361732267) (lf 120410416439491) (lf 6913024067) (lf 3424597))) (node (node (node (lf 14161240211) (lf 109963377180726) (lf 14161240211) (lf 14161240211)) (lf 134702859493557) (lf 51132995624981) (lf 16040943791)) (node (node (lf 837756402579759250) (lf 128658296356966) (lf 837756402579759250) (lf 837756402579759250)) (lf 1548349) (lf 9150593986187843240136) (lf 141304224653533)) (node (lf 29140078370853) (lf 116561924366530) (lf 69825364451415) (lf 3277077)) (node (lf 90673421238059478307651620) (lf 14832738507) (lf 892965) (lf 3440993))) (node (node (node (lf 954862087519248530) (lf 126456320278586) (lf 954862087519248530) (lf 954862087519248530)) (lf 105015777091751) (lf 9002984002601856041108) (lf 16040960177)) (node (lf 10805813397) (lf 1135011022429913260) (lf 999919527894007962) (lf 141304358756543)) (node (lf 100616656707747) (lf 127008023109831) (lf 140202699612319) (lf 3309867)) (node (lf 7449468967) (lf 6375989319) (lf 8121016361) (lf 3375481)))) (node (node (node (node (lf 13423149193) (lf 100066832859176) (lf 13423149193) (lf 13423149193)) (lf 3691421747) (lf 14027448521) (lf 1071986469458690218)) (node (node (lf 12416458903) (lf 136352864600136) (lf 12416458903) (lf 12416458903)) (lf 16711622839) (lf 66526426882133) (lf 1859795)) (node (lf 12819112095) (lf 1144019321196298398) (lf 139103322218715) (lf 3195139)) (node (lf 101716705222793) (lf 972891882211803272) (lf 9445746397716005191888) (lf 3342663))) (node (node (node (lf 3422724115) (lf 109963242962996) (lf 3422724115) (lf 3422724115)) (lf 12550824099) (lf 102157552558725185994768402) (lf 16980484301)) (node (node (lf 50031738707987) (lf 138552827412566) (lf 50031738707987) (lf 50031738707987)) (lf 105016045559963) (lf 14564384969) (lf 140754200461528)) (node (lf 6644129827) (lf 8338874188302428700867) (lf 9298167940976811344028) (lf 3244301)) (node (lf 102816082649251) (lf 981897982156300482) (lf 15772475619) (lf 3359063))) (node (node (node (lf 46732801187861) (lf 123157516910646) (lf 46732801187861) (lf 46732801187861)) (lf 9002857885867424759956) (lf 121510330785941) (lf 17114718415)) (node (node (lf 1946378261) (lf 136355146301546) (lf 1946378261) (lf 1946378261)) (lf 68723570860077) (lf 12765570287955625000986) (lf 1153060609204256956)) (node (lf 99517145063587) (lf 56630687883331) (lf 123710025195727) (lf 3277079)) (node (lf 15906218155) (lf 15906513101) (lf 61029808365639) (lf 3359083))) (node (node (node (lf 1252030385236402194) (lf 139650460008506) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 105015642742935) (lf 12617996333166656897094) (lf 17248919729)) (node (lf 14832345237) (lf 1564735) (lf 68725987057755) (lf 140754602934462)) (node (lf 127005875314855) (lf 1646665) (lf 8265145767599913156766) (lf 3391797)) (node (lf 12819243183) (lf 14027448519) (lf 1925227) (lf 3506553)))) (node (node (node (node (lf 1679517) (lf 116559507521576) (lf 1679517) (lf 1679517)) (lf 3959873587) (lf 15101206729) (lf 1941613)) (node (node (lf 12416360585) (lf 119860995244116) (lf 12416360585) (lf 12416360585)) (lf 16711622825) (lf 53332287332425) (lf 16980582645)) (node (lf 14966579355) (lf 4765294659) (lf 121510733455517) (lf 3326211)) (node (lf 828759099802173576) (lf 58829979607107) (lf 9445746397715736690848) (lf 3342667))) (node (node (node (lf 5570224147) (lf 123157382692916) (lf 5570224147) (lf 5570224147)) (lf 33538661834789) (lf 14295916691) (lf 69826438324327)) (node (node (lf 120407194837147) (lf 136354072559706) (lf 120407194837147) (lf 120407194837147)) (lf 105015911276699) (lf 15101272277) (lf 140754200232120)) (node (lf 11476983971) (lf 5704851525) (lf 1826911) (lf 3162383)) (node (lf 837765199746654370) (lf 6241755211) (lf 15772442787) (lf 3359067))) (node (node (node (lf 12147925139) (lf 138550679928886) (lf 12147925139) (lf 12147925139)) (lf 1499191) (lf 134704738771093) (lf 131407411994799)) (node (node (lf 4093911069) (lf 139654620758136) (lf 4093911069) (lf 4093911069)) (lf 103916399665325) (lf 122610379350171) (lf 2089087)) (node (lf 98967322140834) (lf 118210990497987) (lf 140202833862871) (lf 3244315)) (node (lf 12684992677) (lf 8707854109071898132676) (lf 130857387704486) (lf 3309935))) (node (node (node (lf 14429642899) (lf 1785946) (lf 14429642899) (lf 14429642899)) (lf 855785096552431766) (lf 12617996332616565440534) (lf 140753462198448)) (node (lf 2214846491) (lf 69823216672815) (lf 51133398294557) (lf 17249067261)) (node (lf 127005875364007) (lf 5973286921) (lf 9371950412022486253726) (lf 3522869)) (node (lf 16040452267) (lf 14966972619) (lf 13355938164705535475786) (lf 3391869))))) (node (node (node (node (node (lf 141841429446674) (lf 3539325) (lf 141841429446674) (lf 141841429446674)) (lf 26941189365801) (lf 8781650092566125297862) (lf 130307900334283)) (node (node (lf 118208171532435) (lf 2064508) (lf 118208171532435) (lf 118208171532435)) (lf 66524279136297) (lf 999917878962176150) (lf 811091)) (node (lf 4228112411) (lf 140200551866551) (lf 68725987057741) (lf 17249050873)) (node (lf 97318121824421) (lf 114912455614601) (lf 12986944728738332016672) (lf 3391803))) (node (node (node (lf 1433759) (lf 128654135607336) (lf 1433759) (lf 1433759)) (lf 12282405043) (lf 5704933443) (lf 8389501005)) (node (node (lf 972878685320429716) (lf 138552693194836) (lf 972878685320429716) (lf 972878685320429716)) (lf 34638576115739) (lf 119311441764553) (lf 16443416757)) (node (lf 158331889238044) (lf 13624713411) (lf 123709890928797) (lf 3514795)) (node (lf 10994736874783114616866) (lf 120410282221763) (lf 811075) (lf 3277139))) (node (node (node (lf 10403111059) (lf 139650057355316) (lf 10403111059) (lf 10403111059)) (lf 11363464594523139899412) (lf 14698569875) (lf 16040943847)) (node (node (lf 120407194820755) (lf 136354475212896) (lf 120407194820755) (lf 120407194820755)) (lf 855787295844155546) (lf 15101272265) (lf 208915598639164)) (node (lf 8338730055520019054755) (lf 117111747289283) (lf 53332690001951) (lf 3326223)) (node (lf 7315267629) (lf 7315628109) (lf 7315677253) (lf 3318163))) (node (node (node (lf 14295474325) (lf 117660227125306) (lf 14295474325) (lf 14295474325)) (lf 11437260579666835947558) (lf 9003002018649834406084) (lf 9372022478413690945710)) (node (lf 10537361557) (lf 139100905971885) (lf 999920078253867162) (lf 1720444884026638398)) (node (lf 56628540203047) (lf 118211393151171) (lf 140202699612375) (lf 3227943)) (node (lf 4228243499) (lf 5302214727) (lf 843849) (lf 3506547)))) (node (node (node (node (lf 13020446866) (lf 3441023) (lf 13020446866) (lf 13020446866)) (lf 11879686313) (lf 1513254010252525640) (lf 131407411765419)) (node (node (lf 12416376981) (lf 123158724870216) (lf 12416376981) (lf 12416376981)) (lf 136901614297269) (lf 1777753) (lf 2007267)) (node (lf 6375858207) (lf 140200551833759) (lf 105180088500219139439820828) (lf 1157564759124410592)) (node (lf 101716168335497) (lf 936859236700815496) (lf 123710025113761) (lf 3350935))) (node (node (node (lf 1204243) (lf 100067638165556) (lf 1204243) (lf 1204243)) (lf 12550856883) (lf 5839151123) (lf 15906726061)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 11584825526706189451290) (lf 136904298930391) (lf 141303956283609)) (node (lf 123156108132508) (lf 14161600707) (lf 139103053717661) (lf 3227913)) (node (lf 102815948431523) (lf 129206509461699) (lf 6913024035) (lf 3473749))) (node (node (node (lf 7748434236364146507923) (lf 116560447045686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996881045) (lf 12544200349672429731908) (lf 17114718439)) (node (node (lf 981871590655615122) (lf 136354877866086) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504365) (lf 1794139) (lf 141304224653501)) (node (lf 3020234789) (lf 116561924391109) (lf 69825364418639) (lf 3162391)) (node (lf 11879686315) (lf 15906480331) (lf 1603340847549022244) (lf 3490145))) (node (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (lf 105015777091735) (lf 9003002017000365523092) (lf 17248936145)) (node (lf 12684894365) (lf 1135011022429913244) (lf 1810525) (lf 140203773386943)) (node (lf 127004935774371) (lf 963883583378350274) (lf 140202699579599) (lf 3457325)) (node (lf 7449600047) (lf 7449731143) (lf 991305) (lf 3408249)))) (node (node (node (node (lf 368669) (lf 102265856147496) (lf 368669) (lf 368669)) (lf 3959857203) (lf 15101206735) (lf 1071986469458493610)) (node (node (lf 12416376969) (lf 138551887888456) (lf 12416376969) (lf 12416376969)) (lf 12416622761) (lf 53332287348809) (lf 1859763)) (node (lf 14966595743) (lf 1144019321196232862) (lf 123709890977949) (lf 3219847)) (node (lf 828759099802173604) (lf 1663051) (lf 8302034753247350751392) (lf 3162443))) (node (node (node (lf 5570207763) (lf 116560312827956) (lf 5570207763) (lf 5570207763)) (lf 12550824083) (lf 14430150867) (lf 16980484269)) (node (node (lf 10404224882845128286226) (lf 139652339056726) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399648939) (lf 16711885015) (lf 140754200461496)) (node (lf 11208532131) (lf 1613893) (lf 9298167940976811278492) (lf 3260685)) (node (lf 129204361715875) (lf 1053955576194228418) (lf 15504007363) (lf 3408215))) (node (node (node (lf 1243022086335799314) (lf 126456051843126) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 9002839869819446395028) (lf 121510599237829) (lf 17114718383)) (node (node (lf 4093878299) (lf 138554169589866) (lf 4093878299) (lf 4093878299)) (lf 68723570810925) (lf 12765570287955624935450) (lf 1153060609204125884)) (node (lf 99517413499043) (lf 56630687948871) (lf 140202833862875) (lf 3326231)) (node (lf 11879686309) (lf 14832738501) (lf 131407143526567) (lf 3391851))) (node (node (node (lf 1252047977422446610) (lf 1638472) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 855785096552530086) (lf 12617996333166656897046) (lf 15906513073)) (node (lf 14832607389) (lf 69823216705591) (lf 53332555816989) (lf 1153061708313116862)) (node (lf 100617059360931) (lf 44535120453701) (lf 9371954918371161194654) (lf 3424565)) (node (lf 16040468655) (lf 14966989007) (lf 59930565173291) (lf 3187075)))) (node (node (node (node (lf 1679533) (lf 117659019165736) (lf 1679533) (lf 1679533)) (lf 3691405347) (lf 1008921229322191048) (lf 8389501035)) (node (node (lf 14564139157) (lf 123159530176596) (lf 14564139157) (lf 14564139157)) (lf 1116994424628740264) (lf 66526963769429) (lf 16712114389)) (node (lf 12819095703) (lf 5033746499) (lf 139103053766861) (lf 3350935)) (node (lf 828759099802157192) (lf 12175256455500821782594) (lf 9445746396616225063072) (lf 3178833))) (node (node (node (lf 5570256915) (lf 126455917625396) (lf 5570256915) (lf 5570256915)) (lf 33538661834773) (lf 14698602707) (lf 69826438324303)) (node (node (lf 102814874558611) (lf 138553095848026) (lf 102814874558611) (lf 102814874558611)) (lf 105015911211163) (lf 136903762026697) (lf 1153058410180837560)) (node (lf 12013854883) (lf 5704884293) (lf 53332690034775) (lf 3211535)) (node (lf 1053937981860438178) (lf 7315497035) (lf 1053968771877191842) (lf 3391835))) (node (node (node (lf 14295408787) (lf 139650191573046) (lf 14295408787) (lf 14295408787)) (lf 34638441930803) (lf 134705007206597) (lf 140203773485263)) (node (node (lf 4093878293) (lf 139654889193596) (lf 4093878293) (lf 4093878293)) (lf 103916399665309) (lf 121510733439179) (lf 69826438225983)) (node (lf 98967590576290) (lf 127007083520195) (lf 123710025162911) (lf 3277083)) (node (lf 15906218149) (lf 5436465227) (lf 127008761233574) (lf 3482023))) (node (node (node (lf 12282224791) (lf 1835104) (lf 12282224791) (lf 12282224791)) (lf 855784546461073558) (lf 122610110881991) (lf 130857723101360)) (node (lf 2214846487) (lf 69823216672799) (lf 68725718605901) (lf 141304359002337)) (node (lf 819750800968704162) (lf 114912455614661) (lf 53332690051161) (lf 3359031)) (node (lf 12819226791) (lf 16040714443) (lf 13355938164705535475754) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22944598491118d 0x127c24a88ac91c3 0x226c24c889e91c7 0x20ca470c8e111c6) (w 0x94c471c84b050a 0x126c44748e58502 0x128c44648e78932 0x11b2473c8e7115a)) (q (w 0x238435648e980d2 0x23b60ba85de91d7 0x177a477c0830911 0x1c8c40048f182de) (w 0x23d639f802491e7 0x9438a87f90e7d 0x5940b388f7800e 0x59e1d6833482cb))) (q (q (w 0x1b8a47cc3650909 0x1a5c47648fb85ee 0x23f635186da91db 0x23fe1d8856b09c9) (w 0x18c631986310041 0x240639e87f70f3d 0x1dfa481c6fb0de1 0x1fdc398477f9016)) (q (w 0x241600380190e22 0x241e2dd83b30c31 0x1cca388c711000d 0x1cfc484c0190e2e) (w 0x7841e780209217 0x18c2486c6150c36 0x147c010490f85ca 0x244e39587a89223)))) (q (q (q (w 0x1ed248ac5b50d35 0x32c27349139226 0xb1409184e6922f 0x246e21e869a9233) (w 0x247618585710df1 0x59248fc05108a1 0x1bc20b2c07300e2 0x248e32a89218dfa)) (q (w 0xb0a492c3cf0da5 0x1c0437849278d26 0x24ae101802c9253 0x1f563fd880b0fa9) (w 0x24b62d2861f0bf9 0x186a497c6a10d35 0x6ec30d49318c8e 0x24ae201892a9267))) (q (q (w 0x24d621b84a9090d 0x1c5c38a85a7000d 0x24961e689248e2f 0x14dc1e683db0c31) (w 0xb4c120493781ee 0x1c3435a4939842e 0x89c147827a9277 0x10dc2538488927b)) (q (w 0x1e4e3f58792927f 0xd942ef49418e82 0x1ee43f9880e9287 0x251e23a86e7128b) (w 0x1e1249fc365127d 0x252615587858e56 0x1ad23b3c7eb0ecd 0x13d4363494b8976))))) (q (q (q (q (w 0x253e2b3848c929b 0x1fb44a8c80b1011 0x1a8414c86ba92a7 0x255e3ff87aa92ab) (w 0x9ea393c7270f61 0x1ab23d8c2270516 0x1fbc356495392a6 0x1eac390c72112b3)) (q (w 0x1ca6394877c8f57 0x1dd23bec3b309d9 0x18ec2ee47218e42 0x25762b4848c92b7) (w 0x10dc252855d090d 0x12b420e859c92bf 0x258e29e848692c3 0x1ad24b2c5410dc9))) (q (q (w 0x10dc24449678966 0x25ae25486b492d3 0xa3c35d496d8d3e 0x1a7c35a496f8d42) (w 0x25ce25486b892e3 0x1bca4bac7ff0ff9 0xec427649778c9e 0x202c3f049798aca)) (q (w 0x1da24bdc68d0ee6 0xa3c13c47258e4a 0x1a8435b4769844e 0x2024372497d851e) (w 0xfbc370472b8e56 0x1fe43ad480988ea 0x9405c873f0eb7 0x260611482c492ff)))) (q (q (q (w 0x260e37283f10dc5 0xc624c2c691090d 0x1a8435a49878246 0x1d663fb87589313) (w 0x262e18c81fb0591 0x82391c7230fe1 0x1ffc3e947f18c6e 0x1dd63ff87748fa7)) (q (w 0xb21f2c3e50dc1 0x5d43d8498d83fe 0x263e1b285da8f63 0x15bc4c8c6630de1) (w 0x265620186829327 0xb124cbc5450dc9 0x17724ccc22f060e 0x23cc3d6499b82ea))) (q (q (w 0x23ce4798776933b 0x1ad23f8c6350fe1 0x190c370499f891e 0x268606582ca8c87) (w 0x18524d1c2810d6d 0xb4c15649a58d2e 0x9438f8746934f 0xf8e1f183e48e3f)) (q (w 0xf963a787f70ec1 0xc043a187db0f19 0x12dc35d4301804a 0x1a843a7c29b0e8f) (w 0x26a624786ba8f1b 0x1ee23dac80b0f69 0x251423a47b98fe6 0x26ae3248928928b)))))) (q (q (q (q (q (w 0x1b0c4d6c9510ff5 0x1a8414d86b6935f 0x26ce4ab87ee9363 0x9ea4dac64f0bb9) (w 0x8a448a49b782f6 0x26ee32885da9373 0x66a4dec16d04f5 0x7dc33d49bf82d6)) (q (w 0x83434149c18d0a 0x271620e83929387 0x176a4b4c4ab12d1 0x131c2ce49c786c6) (w 0x244629089109393 0x272e2f385e91035 0x272c44885f31049 0x273632986829397))) (q (q (w 0x5fa4e7c3d70699 0x27462ed85df0ca6 0x18e24e9c00d06d6 0x27561ed80210a56) (w 0xed24ddc36d1375 0x5e42ee49d7924a 0x1fc24edc65313b3 0x1b5c36a89dd8a5e)) (q (w 0x10e427349df8d46 0xbbc00d82ec93c3 0xc9c1e5834c85db 0x1e5e3fb879685df) (w 0x1f724f1c03f0171 0x9432287450f8e 0x1f7621f89788c8b 0x11d24bcc61f0d85)))) (q (q (q (w 0x1c4c38849e586a6 0x1c4e39880188e23 0x1c52398c90b0049 0x187c36247158ff2) (w 0x279e38386b69217 0x1b824f4c42d0e21 0x16fc34d49eb8a8a 0x27be37e86d293db)) (q (w 0x13b24f8c6fd0da9 0x145436b49f3876e 0x27de0bd85de93eb 0x11424fcc17b0bc5) (w 0xa6435b49fb8846 0x27fe149827a93fb 0x113a500c53f0b01 0xcf42274a038846))) (q (q (w 0x281e3da87ec940b 0x113a504c2cd0d8d 0xd4c19e84751226 0x1ffc3f143538846) (w 0x2c2df49138f6e 0x26c0274a0b8012 0x20c0554a0d813e 0x28462da8612941f)) (q (w 0x113a3d5c7ab08a1 0x1e0a509c8110e4e 0x250401247838fe6 0x285630682ca9283) (w 0x1f2a50bc08312d1 0x26b43704a1992ea 0x26b43634a1b8d86 0x25ce34f8972943b))))) (q (q (q (q (w 0x1ad250fc2d30d8d 0x288e34f8a218986 0x17fa512c2950d75 0x32c4f947d58faa) (w 0x10dc47c4a278016 0x1f3e3e887ce9453 0x921bdc37b0b01 0x59413347418e82)) (q (w 0x34224416584d2 0x10dc24244498012 0x26ce4d9844e9457 0x11b2516c16f0bb9) (w 0x8e434d4a2f811e 0x28ce32786f09463 0x12c0664a358dfa 0x2c02389f2946f))) (q (q (w 0x28e6041848693e7 0x13b2514c4a71451 0x20443704a3b8c22 0x1ad251ec7bb0fa2) (w 0x1a6a51fc69d0e0e 0x19643784a41845e 0x1eb63f987ac9487 0x1b22522c6470bb5)) (q (w 0x85c1204a479002 0x1d0c3ed87549493 0x11d23aac02500ea 0x1fc2489c68d1226) (w 0xc9c1db4a4b81e6 0x1cf63fb873c949b 0x2332527c0e909d5 0xeda528c5a30b4a)))) (q (q (q (w 0xcc627384e90662 0x294e005800d1461 0x223252ac11f0919 0x12a42354a578bce) (w 0x8544244a59886e 0x12dc35a4a5b842e 0x297e0ec82ea94bb 0x1a74530c29d0d6d)) (q (w 0x299634e8a5c94c7 0x281624e84251409 0x2194431886b10d2 0x29a638086b494cf) (w 0x29ae10686570d05 0x195c536c3090de5 0x1f8e3f1868c94df 0x280a538c3d5083d))) (q (q (w 0x48c18b4a738922 0x7400f82ea94eb 0x14a4295802094ef 0x14bc296802094f3) (w 0xfd4201867e94f7 0x16e44fb4a7d86de 0xc54013831293ef 0x47c09189348627)) (q (w 0x3a44928020862b 0x278453fc4e503c2 0x2a0621c851b0dae 0x212a541c17b04fd) (w 0xbdc1564a8591f6 0x5d413b4a87843a 0xb0c074890c9513 0x17944504a8b8596))))))) (q (q (q (q (q (q (w 0x2a3e3168612951b 0x1be2548c42b1139 0x6ec1614a938ace 0x24064808024952b) (w 0x1b1254bc63d0dc1 0x176a3fec7ff0ffa 0x4c1ca4a9986be 0x2a7627a86c29537)) (q (w 0x2a7e00984cb0155 0x2a8609f813d0585 0x57a551c0130145 0x39c0364aa58272) (w 0x132c35e4aa78086 0x1afe26586be9553 0x1e42555c1b90585 0x269416147918fd6))) (q (q (w 0x1c5638a8006934b 0x1eda556c4b70d79 0x13d444e4aaf92ea 0x153421584749563) (w 0x643e387389567 0x2ad607082428e73 0xbfc55bc54b0dc9 0x7bc0f682669573)) (q (w 0xb5c283801883db 0x2aee36286c305b2 0x142455ec2d90d8d 0x2afe2ae86f48a13) (w 0x92560c1d5037d 0x1a9436a473d8e7a 0x2b160d982c29587 0x2b1e316862f0041)))) (q (q (q (w 0xb12564c42b1135 0x1ff43f74acb823a 0x2b36009819c8ffb 0x2aec31286230031) (w 0x9439f87f90e66 0x222a311c5090c7e 0x1ffc3eb47338bde 0x1dde3f987768e7f)) (q (w 0x1aea3ebc0130159 0x1ff435647f98996 0xd94256838c8ffb 0x1f663ef87d89577) (w 0xe4a567c43f0909 0x16d42f14ad18026 0x19f41fc868495a7 0x2b5e26486bc95ab))) (q (q (w 0xbca56cc36d0bc5 0x3dc29d8adb803e 0x2b7e1178a8895bb 0x2962526c3cb1499) (w 0x7445524a598d3e 0x24c62da8930954b 0x27f24edc5b913b5 0xa7454f49fd8d42)) (q (w 0x2a0e1188a82953f 0x1afa570c29d1551 0x111c5134ae3853a 0x27ce22389f2944f) (w 0x24ca475c8eb118d 0x1c6400349338b7a 0x1c6e38d80068e33 0x62003c71d000d))))) (q (q (q (q (w 0x1cd400c471d8e6e 0x6639d80188e6b 0x9239bc7430049 0x1dbc0e640258e8a) (w 0x1cee3d28434839b 0x1a3221ac7a70869 0x1f9434647438fc2 0x1dbe3f3868c8e8b)) (q (w 0x732346c7e90d19 0x1f443dd41cd8fbe 0x1e9e3e887c28f4b 0x1d0a3ddc80b0f79) (w 0x1ffc3c347439016 0x1ef63ff87be8f0f 0x1d123dfc7ff0fc5 0x1fdc3b547458fe6))) (q (q (w 0x1cbe3f5872e8ed7 0x1d4a3a5c7eb0e95 0x1fac38c47538fd6 0x1cee3f5873a8e33) (w 0x1e823cdc7db0f35 0x1f6c38e47a18fb6 0x1cde3ed87368e3b 0x9238dc7c70e35)) (q (w 0x1e3c3ab40258f8e 0x1e3c780068eaf 0xd4a00cc78f0031 0x16dc4e943538926) (w 0x184c0ea861a8f1f 0x1f1e1d983348f87 0x95c12a81dd02b5 0x14743e180208fa3)))) (q (q (q (w 0x54449c47db89b6 0x20e424c88428fbf 0x73c30a47e1907a 0x1f9604482788fc7) (w 0x246a3edc5190fb5 0x3d423347e7845a 0x14dc23347e988da 0x1f7c41747eb8fd2)) (q (w 0x1fde0fc802c8fe7 0x2323ffc5b70bb5 0x16ec34d480b8242 0xa42b9491b8876) (w 0x8ac34d45738aee 0x9c2bd45778b7a 0x2b9617b86e493a7 0x2362573c11d0199))) (q (q (w 0x2b944254ae98c3e 0x2bb617b884a95d7 0xdca577caeb10c1 0x2b1c3094af18802) (w 0x6ec563861495e7 0x2bde0bc85e295eb 0x230257cc5f11059 0x19fa57dc8cb09ea)) (q (w 0x17944574afd8712 0x208c24c881e95ff 0x2c0e3568b018be2 0xe4a582c1bb1515) (w 0xb2583c3f70802 0x2c2e2b78b098ae2 0x2c3646384f51179 0x2302587c1ad0c2d)))))) (q (q (q (q (q (w 0x2c4646588b70a7e 0x2c4e2a085451155 0x2c4c45c854d1159 0xa8c26a4b119622) (w 0x204c14288149627 0xa1c144882e962b 0x13c45894b15962a 0x108c10b81510482)) (q (w 0x20cc43f887b10fa 0x254437288791032 0x1fbc3f687750f7a 0xa244194b138d5a) (w 0x2c4e5898b179032 0x23da58cc42b08ed 0x1d6c47a4b1b8b52 0x2c7e2f88816963b))) (q (q (w 0x135422887ad0f81 0x1d9409380d301b6 0x16042c183e30e6e 0x23da590c42509e2) (w 0x16a426a803307de 0x1ef422884750b4e 0x1f2c3d687b90e8a 0xbec17c8b210f9a)) (q (w 0x109427886e50dc2 0x1d840934b23842e 0x35438880b3164b 0x16a426a85830066) (w 0x1ef43e784510b4e 0x203440887ad0e8a 0x109410b8b23101e 0x21c4459884309e2)))) (q (q (q (w 0x2c8e45288c7117a 0x2372593c2cf1209 0x169c58d4af995f2 0x2c444708b129637) (w 0x2be45918b1f15f2 0x22ba589c8e11622 0x231258fc8b10cb2 0x14fc591c8c30cb2)) (q (w 0x2ca62d185a5163e 0x227c44e853f1135 0x20ec29f88389657 0x168c457483b907a) (w 0x17c440f4b2d8f7e 0x2cc62f88812965f 0x233a589c6f51625 0xcfc2274b338bd2))) (q (q (w 0x1c443898503166b 0x16a402a8053059e 0x1efc1228a490b4e 0x140e10b89570eea) (w 0xbe45904b379346 0x1f2c40686e505f6 0x22d4456869d166e 0x2c860a88425116e)) (q (w 0x2cde1ac80070f29 0x1e6c3b24b3987ce 0xf7c3cdc1270742 0x1ed43e485810b06) (w 0x14c0598b3908ea 0x169419e833f00aa 0x134c2d185a70b52 0x1efc22789fb09aa))))) (q (q (q (q (w 0x109410b89570f7a 0x1c743b24b3b89e2 0xeec1678b3d824e 0x13542698a490162) (w 0x1d1434687c10e52 0x1a360a88425042e 0x27ec19e8053166d 0x16a42d385a3089e)) (q (w 0x2d41dd8b26966f 0x13542698a490162 0x1ea43d987bb0e52 0x1a342d385a9166e) (w 0x1a361f08151084a 0x2d409383e500e9 0x1d121f2c0ff0162 0x13543e087ad166e))) (q (q (w 0x3fc346828307ca 0x11dc2c0858307c2 0x2cec3db87cb08ea 0x1a36212821709e2) (w 0x1b5c39a84ef1669 0x14c16682cf0e32 0x85c1228a4900aa 0x1efc2d385a91346)) (q (w 0x1a7410b89570eea 0x2c84346887e8f67 0x1efc40649a39622 0x21fa593cae51643) (w 0x2cfe43d8b3b8922 0x268e43e88191346 0x1d523a9c7530e81 0x17cc59c4b4185f2)))) (q (q (q (w 0x268e4d188789687 0x2d162d185a91671 0x1efc11185e91671 0x268c4194b47968a) (w 0x2d2614a86b69347 0x2da0e6c6210399 0x34e07f803901a6 0x113c1ba833f081d)) (q (w 0x13543e087ad14ce 0x1cdc3d1875f01a6 0xf8407f81ef0e3e 0x16042c186e50dc2) (w 0x1f2c406847508ee 0x21a421284f10f6e 0x1886432886b0922 0x2dc10c87190eb9))) (q (q (w 0x11dc5a281050f7e 0x2c7405b4b4b88ea 0x4041f581ef163b 0x1f2437286e10b06) (w 0x2d2c3d287b51022 0xdd419c805500a6 0x113c4fd84d509a6 0x18844ab87bd14ce)) (q (w 0x219c27884250922 0x219443a883110d2 0x1bd458889a310d6 0x5443d949a39626) (w 0x2cda3d9c8c91046 0x1ecc27884d307ce 0x1ee43a287bd08ea 0x108c407880d0f5a)))))))) (q (q (q (q (q (q (q (w 0x1a3441643e7842e 0xf9e1f386e51196 0xcf419c8031168d 0x27ec23a847709a6) (w 0x1eb43dc87bd089e 0x1b94278880f101a 0xf9c4238813107a 0x21ec43e8b3b0846)) (q (w 0x2d2a1f3c8791622 0xdd419c805500a6 0x29cc4fd84d509a6 0x255c3de87b914ce) (w 0x1b943108425101e 0x21a443384f10922 0x21ac43288751062 0x17c446346219622))) (q (q (w 0x22f2589c8230f67 0x1efa59bc8210be2 0x2d144098b3b842e 0x2cbc4594b47968e) (w 0xc7c19e8b46969b 0x1144269844f0062 0x22925a3c7bd09e2 0x2d1c5a7c81d0be2)) (q (w 0x2d34215847508ee 0x1eb43dc8b13166e 0x2be4372880f101a 0x2c4431083e711c2) (w 0x168c2d28b2287cf 0x2be626586b48c43 0x108c227833d1036 0x209432c88269647)))) (q (q (q (w 0x2c8a5a3c5a30b4a 0x240c5a3876f0e4e 0x85c346882b0d3a 0x20d2591c4f10846) (w 0x113c19e8b5195f2 0x20fc32c884096a7 0x7325aac5a30b4a 0x1cd41d08207029e)) (q (w 0x1c5438c88f50f32 0x1dbc11182a50552 0x2c405a831f0776 0x1c9c3dd84d509a6) (w 0x3fc5a987a90f5e 0x11dc2c0858307c2 0x108c3db87cb08ea 0x1d2402b414f89e2))) (q (q (w 0xce405881cd8e22 0x113c26a8223044a 0x255c3de87bf08a2 0x1a744818b55029e) (w 0x13c45918813108a 0x53e43e842310fe 0x113c19e8af91119 0x168c2d28b1e840f)) (q (w 0x13c410387a90e86 0x1a744818425042e 0x22d44558839115a 0x1964451414f829e) (w 0xaa62d185a51142 0x21e20a7c14f10f1 0x53e0a78749967e 0x1fbc3df86210de1))))) (q (q (q (q (w 0x20f414482170d5a 0x2092310c823118e 0x2d1c37847998be2 0xa141f247af8d1a) (w 0x160c581847709aa 0x1f243f687a50f4e 0x20a43d787430ede 0x85c21184f10d1a)) (q (w 0x1ab428187ee87cb 0x1ebe0a882890d1b 0xf94410c821117a 0x17c442143e58846) (w 0x18841f28b1f9026 0x109434643e58846 0x20e4456828902a2 0xf94459881f1156))) (q (q (w 0x1efc15486f087cb 0x85c14486ad0fde 0x226c41b88a50856 0x23841f2881d113a) (w 0x14fc43e414f829e 0x1ea410342a990fe 0x10942788b290e86 0x22ac456869d1206)) (q (w 0x85c59f82a9116a 0x1ebc40f42079076 0x1094310853f1166 0x22ac21188208553) (w 0x238441d82a91172 0x53e0a78b2b040e 0x1694436865910dd 0x1e8420742078b46)))) (q (q (q (w 0xdd419f80d30ebe 0x1e9c533844f09aa 0x13c43a1876f0f52 0x2194434842510d6) (w 0x2d2452d40d387c2 0x11dc2c0858301a6 0x13c43db87cb08ea 0x14fc4328491084a)) (q (w 0x1a74434886b10ce 0x1afa069c903040e 0x1efc5338a5b052a 0x109427880d312ae) (w 0x1a74435886510d2 0x134a069c903040e 0x81e3de84d51696 0x21cc06985f110e1))) (q (q (w 0xf9c0a788171062 0xd62069c9a305ea 0xbe437083ef1282 0x226425f86b4829f) (w 0x168c34f85f3029e 0x11d4085880d0b4e 0x53e21587b708ee 0xa04154c4c30d71)) (q (w 0xb341f3ca4907cb 0x13bc0a8869f0dae 0x135415183e68c43 0x53c3ba87bd0c42) (w 0x221c0a8842b0d3e 0x91c0188058829f 0x13dc2798713059e 0x2c409342a3842e)))))) (q (q (q (q (q (w 0x1d9415184d50b06 0xfbc39b873d0e9a 0xa8e08582f90dc2 0x1e9c40684771112) (w 0x244c3e487730f4a 0x53c3a1876f0f7e 0x54410b842b0896 0x1c543a88074829f)) (q (w 0xab401882830166 0x1b5c16682471492 0x1ddc3dc878708ee 0x1a7c4cb880f101a) (w 0x169c0a882170856 0x18ac36940318b52 0x1a7c01888d907cf 0xc627788870b4a))) (q (q (w 0x2034279c6e51111 0x10ac01884f78f7e 0x2d45a14031842e 0x1ef423a84d509a6) (w 0x10ac407880d0f72 0x13cc2d485a70b46 0xc410b842b09ee 0x2412018c819029e)) (q (w 0xc4419414f816a 0x13ce14a86b88063 0xc443f44f78986 0x21ec43e869f133e) (w 0x16943df40319622 0x11dc15186e48c43 0x1ed44a887cf08ea 0x1fb43fa87750f7a)))) (q (q (q (w 0xa2424c8b030fde 0x1a1c2258151110a 0x2c44444887d1032 0xa2458142a390fe) (w 0x1d0c3f688850d1b 0x9e235fc2170856 0xd4403785db0d2e 0x244c23b88250502)) (q (w 0x205424c85e51606 0xbd431d86bf1052 0x1fb43728ae50dc2 0x20343b787a50e86) (w 0x1afe10b842b0f7e 0x1afc46e868d1059 0x85c21587430fda 0x2c4443f82a3166e))) (q (q (w 0x34c0188b4d163e 0xdba018c5730542 0x203437040d38806 0x1a3617b82688547) (w 0x2e402c874b0eb9 0x124424b888a8d7f 0x227c249888e8ea3 0x53412047518ea2)) (q (w 0x20c13c4241859e 0x10140908578859f 0x1e86514893f131e 0x1efa206c40d0b01) (w 0x20862d887af8862 0x20de21b84ab1471 0x17c4351896b1109 0x17c44b688da9077))))) (q (q (q (q (w 0x3a41dc0311076 0x22762dc886980fa 0x24fc3d089038b6e 0x17bc2f2881b104a) (w 0x20ac351896b1052 0x1c62412c0311076 0xf7c1d044338866 0x1e7409385850776)) (q (w 0x16a438a80070ec6 0x2d405983230b4a 0x1d1426a84d30162 0x22f421284f10a82) (w 0x85c52e8007914a 0x1f3c40687bd101e 0x1a74003483b9022 0x20443de87cf1076))) (q (q (w 0x1e10b880f101a 0x1a7425b84f315dd 0x21f241dc8850542 0x221c003883b0a82) (w 0x20ee2f88818800f 0xa24120c2170481 0xc441d800692d7 0x5442814007904a)) (q (w 0xa2424f86ad0fde 0x23042128a6511ba 0x1c41688df1152 0xc2003c8250062) (w 0x1ecc00388c914ca 0x103a003c0071046 0x1c41940318f3e 0x841938a4e800f)))) (q (q (q (w 0x11bc25f83d90696 0x10e434e851b08d6 0x10c573450383c2 0x3cc010892509d6) (w 0x78421c8a810a06 0x1a7428d86d70da6 0x1ece1fe8a4c8a07 0x1b52281c2a10a05)) (q (w 0xcc35f48258c62 0x1b4c53f84e6924b 0x7a44bf499f8dae 0x221c281887892ff) (w 0x5445244503800e 0xff43158a4c9347 0x3a407984eb08de 0x78421c82eb133e))) (q (q (w 0x1a8c28d86d70da6 0x17c440e4a4f8542 0x293e5278b4e94bb 0x299e41585f111b5) (w 0x29fe12180d50559 0x1c2818a4f14cd 0xb4402a82428a07 0x108c23b4a4f842e)) (q (w 0x16f40d886149503 0x2c7e29087f09607 0x1a74591c6d70daa 0x2ca416689a29653) (w 0x2064370880f0eee 0x2ca625b84f29347 0x2c8a595c1511031 0x203c3bb8a49059a))))))) (q (q (q (q (q (q (w 0x2ca443d4b238d3a 0x22c259bc69d150a 0x2c8c59b4b3f8b4a 0x268e4d185451656) (w 0x21ec43b833d14e5 0x2bbc59484f30996 0x1dcc3bd89510e4e 0x1b4c16684ef1492)) (q (w 0x1dee34e82a10daa 0x29241668b1f0dad 0x11fc3ff4b238eee 0x1a7431586b5076e) (w 0x10fc4cf84eb0aca 0x16842ed4b2b8d3a 0x108c23a874306a2 0x2204595887b0922))) (q (q (w 0x1ed440c82170bd2 0x1b5c1668a490ee6 0x148436b80e90d3a 0x1a743bd87f1003a) (w 0x1dee40c81510c76 0x148417581d90cf9 0x18ec34e86d50da6 0x10fc43d4b2b8542)) (q (w 0xb3415680af09ce 0x2c8c3c48b1f0dae 0x14f42a286df1656 0x54434e82170ef6) (w 0x1ada3bdc8191346 0x1dee3bd82810d3a 0x16024d1c49f0d59 0x28e442d4b1f87c6)))) (q (q (q (w 0x7b43a980769647 0x17c4442407784d2 0x1dee3bd87539032 0x2cae16680af0559) (w 0xb259bc1e90e61 0xd942444b4386da 0xa244424b47896a 0x2d362f7881a9697)) (q (w 0x10fc0418487096a 0x2d4e29e8545103e 0x3a5aac083168d 0x22da5abc2310466) (w 0x1a745a44b598846 0x1c3bd888896b7 0x1bc4b140078a06 0x1e0440682690dca))) (q (q (w 0x1dee17d8b408a07 0x1c524b1c13d0379 0x221a213c4270852 0x18f44624007800e) (w 0x1e003887e9683 0x1c5a5aec5451501 0x17cc5a847178b52 0x16944204b518d3a)) (q (w 0x2cc45a8884296bf 0x1e00388451026 0x2212409c549163d 0x287c40087231346) (w 0xaba58fcb4b0a0a 0x1dac2d880b9034e 0x1cd438c87430eb2 0x524029844d0e26))))) (q (q (q (q (w 0x29245278243078e 0x1e1c50f86c512d6 0x1fbc3f689750eea 0x1dae144821705a6) (w 0x10fc4478b551185 0x1ab447584a10bda 0x215446382890ed6 0xbec22584cf163e)) (q (w 0x1dae40c82f905ee 0x2004475c7770fbd 0x1414598ca1f163f 0x2ab4554888c96a3) (w 0x108c3bd84769553 0x91c0298aa90a8a 0xbdc10b81510be6 0x204c40087b90eee))) (q (q (w 0x1fec4a888050f9e 0xa042828a1f05a6 0x123c35e477b96a2 0x2d44140877b1553) (w 0x2514321477b9032 0xfbc23a4aad8a9e 0x153e2a7880896c3 0x1c3b5877b10fd)) (q (w 0x10a402984508ed7 0x11440a484268ef7 0x2e402a8809848e 0xb4c47a875b0ef6) (w 0x20043bb87ad042e 0x2e25b1c505143e 0x85c527824300a6 0x293c1418b22949f)))) (q (q (q (w 0x127c21f88f50eb6 0xb4c5b1848f11c2 0x20043bb844b099e 0x2c523adc505143e) (w 0x1d6c41489a316a6 0x141450f88010e46 0x1d6e2a4854b0a7a 0x268e21f84b71471)) (q (w 0x109a591c055048d 0x15412384510266 0x1cdc47a875f0172 0x1ddc3d684cf0ef6) (w 0xaac0f482ad1002 0x1b8c16982170f0a 0x254437285490a96 0x2d4e2828a1f0ff6))) (q (q (w 0x21ea5b1c5fb034d 0xa0435e4b659346 0x123c39b875f149e 0x152c2a4875b16a6) (w 0xaac37186e503d2 0x1ddc3c28951055a 0x141450f88010ff6 0x1d6e267821705a6)) (q (w 0x9040e289490ee5 0x2e402982469293 0x17ec0d38017029a 0x1e1415682ab026a) (w 0x20043fd87770e8a 0x23ac3c44017842e 0x85c16981e90556 0x1b94475880e8bf7)))))) (q (q (q (q (q (w 0x1dac3ad887e949f 0x4042c1475b800e 0x1d6e3ad88888ed7 0x161e1f181270b0d) (w 0x1d6439b87610a92 0x1d6640787cd0ebe 0x2294484872112d5 0x14f42a4883711ea)) (q (w 0x23d24b5c2f905f6 0x203c3e687630b0e 0x7144f182ae8b0f 0x1d644b585871212) (w 0x1e2417c82fb042e 0x6141be80108ec7 0x71c0b487790e4a 0x14321814d0482))) (q (q (w 0x1d9c39d87370e3a 0x2e43ae875f0e5e 0xbe417b82fb007e 0x40028434829b) (w 0x1ce438e876d034e 0x188c0a682af038a 0xbec10b857f0dc2 0xb4c362850905f2)) (q (w 0x203c3c48a1f0a0e 0x5362f8885a800b 0x142417b80050ec6 0x287c28382d30d8a) (w 0x5a63148908800b 0x287c283896b0b0e 0xbe428482d30d8a 0x53617b814d05f6)))) (q (q (q (w 0x1c74019875f0171 0x71e10b82410486 0x71c3b985c10e85 0xdf617d821705a6) (w 0x69c09a897b0fbd 0xabc0e287390eda 0x15fc370862306fa 0x133c10b8005029a)) (q (w 0x1b1428482f905f6 0x1e2450f850705a6 0x17c44594005901e 0xe423b4005800a) (w 0x1ed405c814d885e 0x9040e28773055e 0x85c3ac85871212 0x15143c482f905f6))) (q (q (w 0x58c2da85dc8483 0x8243218185119e 0x1cb43b888f50022 0x18a43bc89090e4a) (w 0x125c46a81510fbe 0x133c31182410932 0x1b1428482f905f6 0x151450f850705a6)) (q (w 0x1440789eb0c76 0xabc05789e0800b 0x12008c909038a 0x226a002cb1f11d6) (w 0x23d4008884f1346 0xb4c29e85490a8a 0xbe417b82fb042e 0x1b1428481688023))))) (q (q (q (q (w 0x161c50f850705a6 0x1e2417c82fb0022 0x13bc16986c50a12 0x464008a1f0a0e) (w 0x420b4c5f7034d 0x25c443c401191d6 0x160028011091e 0x14f42a288371165)) (q (w 0x119c192800e8023 0x25a434982310466 0x91a0c2c08304f2 0x2d2c002420982a2) (w 0x13da120c0070eb6 0x1a7c1f2437d8d3e 0x1c002824110f2 0x20dc40f40058eb6))) (q (q (w 0x612120c53d0a8a 0x141c20641858956 0x16002881887cb 0xab2206c2171291) (w 0x20343bb8787038e 0x23d42fd86e3101e 0x1b14283840d1212 0x152c10b82d3143e)) (q (w 0x1e1453f41c78a92 0x142440087fb0eee 0x133c0e38a4e886b 0x161e3a5805889ef) (w 0x1b94019854b0d7d 0x1e144a88243055a 0x13dc40087fb0eee 0x13de267821705a6)))) (q (q (q (w 0xab439a80330b0d 0x20343bb87870486 0x10340e386e5101e 0xb4c50f86c50a0e) (w 0xb4c21a41c7842e 0x71e0e3840d842e 0x216a21ac40d09ed 0x1a7c15440118022)) (q (w 0xcc02c40118022 0x1cd43a58151048e 0x14243628507038a 0x25d410b82d3143e) (w 0x1ddc3c382ad0556 0x44372880f101a 0x10d414082830512 0x4610b82d310f2))) (q (q (w 0xaac37181c9166d 0x1dd43c389511492 0x54610b87ef0fda 0x544356896d1051) (w 0x287c36285070afe 0x15242a5840d05a6 0x25fa0a8c545103e 0xab415586e30066)) (q (w 0x1ddc3c289510486 0x15240a888010ff6 0x103410b82d30a96 0x242c01181a682a3) (w 0x1c743b6875f0172 0x4cc01985070e72 0x287c15682ab0382 0x25d43c38a490486))))))))) (q (q (q (q (q (q (q (q (w 0x1b94407880d0eee 0x85c169840d02a2 0x9061208b1482a3 0x207c12089731051) (w 0x91a120c2810a8a 0x10d601982a98b9a 0x1d2c21a80590551 0xaac28381c50e6a)) (q (w 0x287c28486c5055a 0x20343bb89750f0e 0x54412086e5101e 0xb4c0028011103a) (w 0x1d6c2678217000e 0x143c38e87c4800b 0x16002887e8023 0x22220a8c4c308d5))) (q (q (w 0xdf446e4005800a 0x906141828910be 0x287c154c9ad0dc9 0x13de27a8541086b) (w 0x2c92287c0f10159 0x160c06dc73d01b6 0x13d443e45499026 0x1ca44038a1f0aff)) (q (w 0x21fc00280070fbe 0xeec2c245879032 0x1e743b283a1024e 0xc8c058871f0e6e) (w 0x135437083eb0bf2 0x1eec4a887cf09a6 0x20043fd88050e8a 0x2c342128541143e)))) (q (q (q (w 0xbec10b88a5117a 0x141455843a185f2 0x12dc04189848777 0x161629e8b111652) (w 0x1e6a2e0c693059d 0x113c2c185810782 0xc8c0588aa90b9b 0x134c26a83eb0bf2)) (q (w 0xbec10b84250e8a 0x1b8443c85410f5a 0x25443e7887d0a82 0x20043fd88050f76) (w 0xe861d083bb143e 0x214a2fdcb4b0b0d 0xdf4576464386fa 0x1400383a10bf6))) (q (q (w 0xe862c382890502 0x1b841f580b51635 0x1eec4a884d309aa 0x287c40087fb0e8a) (w 0x161444f84fb084a 0x22e442a88c706fa 0x1c17d82f90742 0xa241418005042e)) (q (w 0x26b450f43a18b0e 0x16141dd84348bf7 0x13dc42988bd0c86 0x1b9427d85fa886b) (w 0x231c1be8585113e 0xe8421a88b910aa 0x1400382830512 0x1c421bec8190b0e))))) (q (q (q (q (w 0xf7c3b085cd0b66 0xc8c2c18581024e 0x13cc2e088b6824f 0x2cc093848f0922) (w 0x134c26a80b1016a 0x1d1442f88dd0b0a 0x109414082830512 0x2304465821716a2)) (q (w 0x1fec3dd88010f5a 0x2bec50f88050f9e 0xf7e24c88b68743 0x9044168afb1661) (w 0xbd41d082419152 0x2aa409343a1905a 0x217c46e858509a6 0xa0414182890e8a))) (q (q (w 0x232c10b8b51084a 0x1eec40087ad1182 0x287c40287cf0ff6 0x2d4059824115f6) (w 0x1e141d082ad0162 0x230457d8a1f0ff6 0x85c002837d105a 0x107a002c00705a6)) (q (w 0x18a436240078792 0x49e03080f88167 0x23d2120c21d0d19 0x20ca144c2fb05f2) (w 0xb4455a4005800a 0xdf62f8882285a3 0xe86425883710f5 0xb4221ac63711f9)))) (q (q (q (w 0x20dc57642d1842e 0x17b446844f390f6 0x161e073846e8b0b 0x13aa2e0c17d0bc5) (w 0x17c441545cd823a 0x17ee1b587fe8bdb 0x1a6a321c7bd09b1 0x1afe118868d8b7a)) (q (w 0x1c9622382330d35 0xeda2e6c5cd09c9 0x1c1c443472987f6 0x1d12002c0050ea6) (w 0x1a7c512472d8b46 0x12cc47c472f8986 0xc8619083588e77 0x1aea3a5c42308e9))) (q (q (w 0x8223acc69f0986 0x11d2104c46b00a2 0x130c512475b885a 0x8223aec69f15da) (w 0x287c261843909de 0x20343bb897510fa 0x1d7427b86e5101e 0x82634f82d3042e)) (q (w 0x1d7621b84391621 0xab2141c2830741 0x1ddc3c28243124a 0x10340e388010ff6) (w 0x152c2a284f30506 0x112c104853d0a82 0x141698753042e 0x8264798242838f)))))) (q (q (q (q (q (w 0x20c13c86930d75 0xa54247849110f6 0x15145b2887c8507 0x20242a4853d0a82) (w 0x1f3c14188130512 0x20143d6877712a2 0x141450f88010ff6 0xbec17c887915da)) (q (w 0xa0e169821705ea 0x109c05c81491645 0x1db43af80170852 0x1ddc012873711ea) (w 0xaac0f482ad1002 0x42410b87fb0f0a 0xab437289830dc6 0x287c3fd878512a2))) (q (q (w 0xa0c27b88790a0a 0xb4c3a98217038e 0x5a2002c819000a 0x1443f4017826a) (w 0x426255846a800b 0xd2a0a4c0051111 0x20ca0b4c3270796 0x12b447c41498292)) (q (w 0x7a627c844e838f 0x1efa00cc0190f45 0x1a4424242838b56 0x157c2ad802c8513) (w 0xe8626286b485f3 0x1d0a206cb210dc5 0x1ad2213c8f50e2e 0x1dba214c69d0e12)))) (q (q (q (w 0x1eec26944f38e4e 0x7040d344f78ff6 0x125454041c18266 0x1c9e21284d48a93) (w 0xe423b0c6470bb9 0x7ac13547638026 0x16e400741eb84d2 0x198c37c47658b6e)) (q (w 0xa3c13b47678ade 0x16a410c87be8ee3 0x2ce16b80b28ef3 0x1d1216bc5b51489) (w 0x823cdc5a90432 0x139c27680f7079a 0x74c165479d8d22 0x74c17947a3858a))) (q (q (w 0x17a441647c58596 0x20262158744900f 0xdca429c41d0b3d 0x30c27548bd864a) (w 0x841ec86d291d7 0x23ce17182e514f6 0x23e617382e90041 0x23de1aa835711ed)) (q (w 0x249600e801b0c71 0x28c4a4c117025d 0x25ae1fe84ea92d3 0x24124b8c7430ff5) (w 0x1544b9c33f0672 0x25fe315861292f7 0x2b40548113025d 0x268e26486b4930b))))) (q (q (q (q (w 0x278e2d385a90e21 0xb1a522c5611245 0x113a524c123023a 0x171e4ab87bf0b8e) (w 0x1b0a527c647131d 0x18522e3c9750b8e 0x7b43714a7f8372 0xb4c3fe42fd85fa)) (q (w 0x2ac62ab86f49553 0x2ad607180df13f5 0x2ada58dc49513f5 0x1d0c3f64ab785f6) (w 0x1c743c582da963f 0x1e2e039847685b7 0x291a3b5c5470ed5 0x168c4894a478e8a))) (q (q (w 0x2c9624a86ac9647 0x135417a80af0589 0x11ba594c5410dca 0x17141224b318872) (w 0x9a408686e4848b 0x18fc39e410d85fe 0x82610486c485ff 0xb2259bc3390e31)) (q (w 0xc241654b4b837e 0x80c18c4b518372 0x2d9625086ac96a7 0xb2a5b3c6fd0de9) (w 0x25242434b698372 0x141450f4b6b814a 0x2dbe0b985e096db 0x2dc621284fb08a1)))) (q (q (q (w 0x1b1a5b9c29b04ad 0x1c0c4c44b7589f6 0x2de60ff818096ef 0x40608081030dc9) (w 0x40e32f856b0df1 0x2dee27284050c25 0x2df61d8864b0c25 0x2dfe215853f08ed)) (q (w 0x1bca5c0c54d0dc9 0x153423b4b83860e 0x2e1e33c819e970b 0x2e125c4c63d0dc5) (w 0x22c13f4b858856 0x2e36037827e9717 0x166a5c7c569090d 0x1bf43794b918cd6))) (q (q (w 0x2e5632c86f29727 0x29fe2da865d14fd 0xfb623c83ed08ed 0x160223cc6ff0da5) (w 0xa640ad4b978a8a 0x6f25ccc25504b2 0x1c2c3694b9b83a2 0x2e7e31d85e2973b)) (q (w 0x2925d0c3cb0769 0x13042334ba38982 0x1b825d3c349174b 0xf641a54ba98a9a) (w 0x3dc07582c69757 0xc7618e875a975b 0x27823adc2151645 0x9524b5c43912d6))))))) (q (q (q (q (q (q (w 0x942591c0690d4e 0x1cc2128c25b0d26 0x16042c1840b01ba 0x5cc2ee40dd87ca) (w 0x107425c859484b7 0x18c417486d687cb 0x1b4c17287f08817 0x36458e4baf8dae)) (q (w 0x136626c84d3020e 0x29e43f882e30da9 0x1efa58ecbaf0a56 0x1c6438b80b70446) (w 0x1cdc3a088f50ebe 0x41c01980d503de 0x134c39386e507d6 0x194c17c40b78f7a))) (q (q (w 0x11043ff84850e2f 0xb410589cc8e6f 0x8409085890ab6 0x273c293893f1452) (w 0x107455d873707ae 0x11aa5d8c365095a 0x263c007868f0082 0x156c016865313b6)) (q (w 0x10dc49f8a290242 0xd9425687371762 0x17840f9867e9767 0x156c2034bb58ca6) (w 0x44c2454bb78ca2 0x2edc016855f0b2e 0xd3417783d9176a 0x2aec5d887371766)))) (q (q (q (w 0x1cde20e8365095a 0x24fc4c787ff1139 0x8a45914abb86ca 0x10c621884329763) (w 0x10ce1ed80f70041 0x10dc34f84a908cd 0x2ed63d388109767 0x3a5dbc5c90f7d)) (q (w 0x2eee11a8bb9846e 0x1b8423a83ef06b1 0xb7c01043ef8a8a 0x6ec30c4bbd85ba) (w 0x9ec5bc8278977f 0xb8411482c29783 0x2f1614986b69787 0x22f61c988bd0729))) (q (q (w 0x2f1e353806908d5 0x2b405580410119 0x126024869a9793 0x2c862158b211701) (w 0xd2a5e5c32b1755 0x32c2754bcd8656 0x6600c840e979f 0x1b5a5e8c0cb0591)) (q (w 0x1a743694bd38dfe 0x2f5e1d984e497ab 0x153a48bc447122d 0x2d822a7c7b512a2) (w 0x111434d4b6187e2 0x2f6e09e82ca97b3 0x1b0c1cb861d0c25 0x2bc4c04bdd89a6))))) (q (q (q (q (w 0x142c19d844e97bf 0x143628686c68677 0x1b945f0c10b08ed 0x2f9600480cc97c7) (w 0xdc25f3c29d0d75 0x4dc0ad4be9865a 0x2d762488b5c97d7 0x1b0a3b8c2270ee1)) (q (w 0x108c2828475155e 0xc941a64aaf8a8a 0x2fbe50e86e297db 0x9aa5f8c00d06dd) (w 0x9aa5f9c8010f06 0x1a43eb4bf5842a 0x9da5fbc2970982 0x10fc4a74bf982da))) (q (q (w 0x1a43538258929f 0x2ff60dd861497f7 0x1b6a5ffc4c108d5 0x56a600c6a505c2) (w 0x12645bf415b8272 0x300e14d86ba96ff 0x5fa602c16312b5 0xb4c362413f827e)) (q (w 0x1a414b8256980f 0x302e16982089813 0x89c041828d04f5 0x8bc1838276981b) (w 0x30464ab8a72981f 0x304e2a084f50b01 0x29ca60ac4370d35 0x150c23a4c178a0a)))) (q (q (q (w 0x306602f804e8a87 0xe5260dc9c70059 0x2e6a60ec39107ea 0xfec5f44b9b8272) (w 0x258e0fc896297d3 0x2b4a00bc1c5002d 0x16f45df4ad38cb2 0x1f9e35387e6977f)) (q (w 0x96a57bc5b915ed 0xc8c5a24c1f8ca6 0x2ce618f8b38968b 0x2e620c2c4370309) (w 0x1b740024b998d42 0x81e2158206800b 0x14c6298801d0a69 0x1f9229ac0e70041))) (q (q (w 0x8ec00247e58466 0x3086100802c800b 0xc3c611c30d0059 0x309e08f892a984b) (w 0x157424386f10512 0x1c0c55f8691095e 0xe4c1e8834c9853 0x17a44154c2b8722)) (q (w 0x30be32b802c985b 0x221a618c5610ac6 0x179c44b4c338d3a 0x30de262838c986b) (w 0xa2261cc6550059 0x19843794c3b86c2 0x30fe32f86f0987b 0x60261ec30d1879)))))) (q (q (q (q (q (w 0x310614982cb027a 0x2a2a621c0f305e5 0x2a2e349868f0372 0x4bc07680130151) (w 0x311e0b88276988b 0x14ea624c081090d 0x13b427280eb07ae 0x13ec45c4c4b85de)) (q (w 0xb21ddc3bb113e 0x309c3784c4d8102 0x11c0664c4f8dea 0x314e00d853a98a3) (w 0x31561c6832d06e5 0x13b427280eb0199 0x316608f831098af 0x1b0a3f9c7f31029))) (q (q (w 0x31762118c5b92e2 0xa22500c4911401 0xf341db428986ca 0x20c410e882e98bf) (w 0x318610e8c5a905f 0xb2631c6a11065 0x194c0164c658cca 0x7bc1f5864498cf)) (q (w 0x1eec37286e109a6 0x3240164c6992a2 0x176c200898c98d7 0x31b6091868f0bba) (w 0x1b9a637c3971259 0x66a638c7bf101a 0x31240164c7382de 0x31d6265838c9893)))) (q (q (q (w 0x9e263bc1cf0421 0x31e634981210246 0x1a63dc079001d 0x18a400c400787e6) (w 0x2e5c19f80df06ae 0x27ec23a86c30d8e 0x1ee44ba87cf1406 0x203c40688110f5a)) (q (w 0x15141a984910846 0x5e401640198a0a 0x31f608f804e972f 0x31fe01689db001d) (w 0x20d2043c087001d 0x19543784c818bde 0x32161b084849907 0x80c643c1230059))) (q (q (w 0x322e06182c89913 0x13ec3614c8d8d26 0x32461fd85da991f 0x1be2628c11918a1) (w 0x22413f4c938cca 0x341d781be992b 0xfec19683b4875f 0x102e20586d2992f)) (q (w 0x185c2de81fb0379 0x14642754c998c26 0x148c29380209937 0x1ffc100817e8a47) (w 0x2b2a64ec6970bbe 0x3ac6284acb8246 0x13b44a784e5193f 0x1772650c3ff087e))))) (q (q (q (q (w 0x309e13d85df184e 0x18525c8c6691721 0x14144bc4ca38c62 0x7840ef8250994b) (w 0x32a607b82f0994f 0x32ae591825703ba 0x1a3c1ec83db08dd 0x15b40164cad8d2a)) (q (w 0x962658c56b195f 0x7740af4cb383be 0x32ae0348caa996b 0x5540074cb7851a) (w 0x1a6421d843d04ae 0x12ac2364cb98d4e 0x14640104cbb886e 0x18ac30b4cbd8a3a))) (q (q (w 0x283e1488a0e997f 0x26d42ed83631319 0xd8c2f04cc18c9e 0x2c92662c6511987) (w 0xb6a58fc423163e 0x17943cc42db8396 0x331e02f8bfe8f33 0x3326325864d0059)) (q (w 0x46c17181af0585 0x1912665c0cf0042 0x21ea666c6e31306 0x10042f14ccf886e) (w 0x334634a86630df2 0x1f52669c07f0059 0x1f562d2890b0c3e 0x303a58ec70b1639)))) (q (q (q (w 0x1bf45d74cd58522 0x33661718a7a99af 0x8266dc3990e61 0xb961728cdd85c6) (w 0x337e164811b019d 0x962670c6650de5 0x1a64348815705ce 0x6de0db802c99c7)) (q (w 0x34e2ee80d30bbd 0x1b4c672c63511f1 0x17a44574ce78dae 0x14b447c4ce9903e) (w 0x29a2675c6d50da6 0x33946754ced897e 0x2afa675c9df0d46 0x1a8c5e94cef8dfe))) (q (q (w 0xb8c5624bd38a4a 0x28ae2548a2a958b 0x1a5430d87c312c5 0x30c1d5802099e3) (w 0x10e44f08cf389ca 0x33ce67984e699eb 0x2ecc07983d90041 0x5d413d4cf794b2)) (q (w 0x95403287f099f3 0x33ee35282e11802 0x30e65378c390de5 0x19fa17fc64105fd) (w 0x33fe3268cfd841a 0x1232680c3070df1 0x2a2681cb0b0882 0x3192682c015099a)))))))) (q (q (q (q (q (q (q (w 0x148c2354c658cc6 0xfd41b74d07897a 0x17740be8c1a87eb 0x342e4ba8a9c9a13) (w 0x3436113828b188d 0x16e4016866315b1 0xa2c5444d0f82f6 0x110c0074d11844e)) (q (w 0x2a0c2ec8d03091a 0x15c4045830f004e 0x19ec0ed82109a27 0x19446334d158d06) (w 0x224221848c98cf 0x32262028c889a2f 0x178a68cc1f50d01 0xc140164d1b86d6))) (q (q (w 0x347e1b68d1d8606 0x3a5c5c30f1715 0x31943b28d219a36 0x3192691cb8b192a) (w 0xdac007408b8116 0x349603f827c98cb 0x198c6614d27861e 0xb41b38d029987)) (q (w 0x34a61af88ec86cf 0x2e4a642c4a71909 0x9d42f14b938cae 0x2d0c00785b706ce) (w 0xc3418786eb1a1e 0x3194681800e86cf 0x1be4649808b1506 0x176464a436786ce)))) (q (q (q (w 0x340e68b82330df2 0x340c186830f1685 0xd9c5194d039a2e 0x308c37943679a06) (w 0xd9c2b785710c9e 0xb40be8c949847 0x120c57b4c958466 0x340e0be827f1a46)) (q (w 0x340c34b82311a41 0x15c42b78c9502fa 0x308c37686e91612 0xd9e1b38b098ade) (w 0x6fa5a6c5f11699 0x8bc1658acb03a6 0x1bf46754c23823a 0x2c6058814e992b))) (q (q (w 0x53e35380691975 0x1214243836d1899 0x33ae0ac8250989b 0x11ac1eb8a7b11f2) (w 0x1a94255814f00d2 0x333c2558bc6829f 0x1a3c34b82569a07 0x348632c86f89a1f)) (q (w 0x10ac29f849908e9 0x272620e89c89a47 0x90a639c15518e5 0x119c028848f0e42) (w 0x2934275472188de 0x2b0a695c43912d6 0x2f5a696c2e70c6e 0x13ec45d4bd7888a))))) (q (q (q (q (w 0x11c0464d2f91a2 0x4641654d318232 0x2ef46454d33823e 0x18543168ac71917) (w 0xeac5794d358452 0x3cc1644d378042 0x141443f4d398186 0x34f636188791a77)) (q (w 0xf7e46583df11b9 0x22dc4658c171151 0x35062dc869a9a7f 0x350e4618545115d) (w 0x237c45a85451191 0x351e61688d09a8b 0x21926a4c29904a5 0x20aa6a5c8670846))) (q (q (w 0x1b22c2c8db0b0a 0x353605480ab01da 0x231a4d3c217134d 0x239c44a88b3092e) (w 0x39e07380cc91cf 0x353e091811b09d1 0x354610181fb0c29 0x354e45085e91039)) (q (w 0xc246aac30b0059 0x35660da81469aaf 0x356e00e801f05e1 0x357644984a11145) (w 0x357e44c85e711a5 0x35862228447001d 0x1392073c04301cd 0x22126b1c56b1ac2)))) (q (q (q (w 0x12744564d6591c6 0x35a614b82549acf 0x21ba6b5c32506dd 0x89c12b4d6d8b4a) (w 0x35c6193800e9adf 0x2b26b9c02b0621 0x222a6bac0a504de 0x234a6bbc49b092a)) (q (w 0x2f3a6bcc8990bd6 0xb41fe8bcf888e 0x245c6b884e49af7 0x80c5878c989ae3) (w 0x35fe5de82589afb 0x3ac6c0c11b0199 0x46c52684ec9b07 0x360c2764d858052))) (q (q (w 0x232424c88b49b0f 0x34661018d189b13 0x1474276800b1b01 0xd3c0b4834b0872) (w 0x13c007434f87ae 0x362e16988329b03 0x1bc26c6c28d1add 0x3dc12c4d8f8406)) (q (w 0x108c45a4d9181ea 0x145c0104d93914e 0x2c1d98d869b2b 0x8a46bf4d87888a) (w 0x2b3e2b38ace9aff 0x159c567892b0de1 0x33241d88616959f 0x16f46c04d97805a)))))) (q (q (q (q (q (w 0x48c6c24d998d2e 0x22c42a288c49b0b 0x36760d986189b37 0x2d2e181822f1695) (w 0x273a6cfc9791105 0xf5c2724da18a22 0x20a26d1c1690696 0x39a6d2c8950be6)) (q (w 0x296c4174da7823a 0x23444f28896905f 0x2c0c0074da9916a 0x13946d384ea9b57) (w 0x21ec4f5887e9b5b 0x1ec0074daf9112 0x826d9c27f1b63 0x36ae05e80c71b56))) (q (q (w 0x36d62de81b70c29 0x29326dbc2d3055d 0x117c4e74db987fe 0x5c414882769b77) (w 0x17944684dbd805a 0x19840d686149b7f 0x37060978ba2835b 0x370e2358693009d)) (q (w 0x371630981fd0c31 0x3a6e3c5051185 0x141444d40418082 0x8744894dc9915a) (w 0x37360d680209b97 0xabc15681e7034d 0x373e0db814683cf 0x22a25bdc3b116f5)))) (q (q (q (w 0x35e446e4b5996b2 0x21ac28288649af3 0x10fc4ae4dd190e6 0x374e023800e92bb) (w 0x3756441863d1101 0x23e13b808f04fd 0x1b1c6ebcd8b10c1 0x376e4ab8a029bb3)) (q (w 0x94a558c7031561 0x371c4684ddd8536 0x37266e488b49b8f 0x1d444468d671135) (w 0x1a6c09d87d09acf 0x4ee113828f1ade 0x29346b7c02901cd 0x377e21c8dad1a56))) (q (q (w 0x274a6f0c17d04ed 0x17a443649d38056 0x192469b4de3902e 0x35666ac802c9bcb) (w 0x379e31e801913d5 0x220a6f4c5051145 0x6ec1654deb8c3e 0x16e45cb8d589bdb)) (q (w 0x10142f14b97846a 0x1a8c4794def8802 0x37c606482ca91e7 0x37b26f9c16b0409) (w 0x8d454a4ded846a 0x37d61608618952b 0xb26fbc70114dd 0x11142e68b7b1b8a))))) (q (q (q (q (w 0xfdc202868096f7 0xa1e14388188d03 0x179c4674df99096 0x108c4f24dfb912a) (w 0x37f6250888e93cb 0x33726ffc1f303c5 0x1b8266ec8fd068e 0x128c44f4dd59baa)) (q (w 0x169446b44a39116 0x224c2f988269c03 0x23166f488c4904f 0x37a644b85f31055) (w 0xb2a701c2290d35 0x1a6a702c235035e 0x7e46ff4e07844e 0x38260e986189bff))) (q (q (w 0x602576caed1111 0x25e44664dff9bfe 0x383625884849c17 0x383e01680c909d9) (w 0x7ec0df4e11888a 0x2ef4709c9810592 0x37f270ac4ed079a 0x314a251c4a3093e)) (q (w 0xeb40164c53803e 0xeb61d6800e9bfb 0x11ba70bc7a31979 0x19345454e1980d2) (w 0x386e5f4848c9517 0x3652545cd511515 0x35445554d958a26 0x1a4c3ce82c49557)))) (q (q (q (w 0x14ea3cec6930f46 0x32f46ca80f7079a 0x245c3d182c509da 0xe9c0104e1d8196) (w 0x111427384e50186 0x32c70a89169c3f 0x26bc3714e158452 0x2f4611b8bd09c43)) (q (w 0x8d4165820518d5 0x350c5c48d9a98d7 0x2442395c9510e56 0x15ac6414b8985c6) (w 0xeb61d68d629a87 0x358e4458505111d 0x2f3a6cdc0c305e5 0x358c44b4e23876e))) (q (q (w 0x389665e89e09ac7 0xaaa713c60b0591 0x13b2714c2d3042e 0x10e44744e2b81d6) (w 0x18c59848e98982 0x13bc63784e49c5b 0x31be39f897512f2 0x1b62717c51107c9)) (q (w 0x1a9c4744e318e16 0x56e0e8815a91d3 0x82286c2d90a19 0x16ec3e34e338366) (w 0xb0c0618e328f8f 0x23e436d4e33858a 0x14641ee4e358d4a 0x18b41d584190692))))))) (q (q (q (q (q (q (w 0x8a45de8e3287bb 0x33d665e8cf49c67 0x2c1271bc2371c39 0x3892582c5bd046a) (w 0x78a71cc0c90f46 0xb7410781b302b2 0x8a464580209c77 0x38f606184ec9917)) (q (w 0x8dc70e8c7d0059 0x38761d58bbe98fb 0x38fe2dd83b30f85 0x2df4016864d1b69) (w 0x18bc71d4db58b7a 0x141c31386c29c77 0x38663538e188a0f 0x20f25fcc23117f1))) (q (q (w 0x20e241ec86b042e 0xb22720c867042e 0xb8c0d98d9d0d2e 0x2b1c3268b0e9c87) (w 0x3a46958b309c8b 0xf9c36987f11496 0x391e28d86a313be 0x1d0a724c1ab0585)) (q (w 0x7ec1624e4b842e 0x1a4c64680c31c9b 0x393e11a82c8991b 0x3872728cac71b69) (w 0x13045e34e1d8c5a 0x2a2e3478a8a978f 0x22ba729ca4b0da5 0x33d272ac8c30932)))) (q (q (q (w 0x4b43eb4e578f86 0x3966263829700ca 0x2ffa72dc3ab05c9 0x32c0074bff8872) (w 0xa8e59d82a29cbb 0x2cee0fc813d0305 0x2ffa151c4230545 0xcf46b14e5f80ce)) (q (w 0x11143e34d6388a6 0x39862b386f08f8f 0x1a540658a3b17a1 0x16ec1d98b7a9477) (w 0x362e6c586c496f7 0x398e1848b05001d 0x231443c8ca510fd 0xc343794e659b3e))) (q (q (w 0x231646288d69ccf 0x385a734c00b076d 0xc1c61c4e1789ba 0x39ae17a86f69873) (w 0x1bc2716c6a71c59 0x2b1c5be4e6d8c92 0x39b637e8e6c9cdf 0x23fa72bc3b11cad)) (q (w 0x38ae1d88e6f1c56 0x1e8a738c2371c2d 0x46c0734e7389ba 0x32da73ac9e11662) (w 0xf342764cb7844e 0x39e6088802c9cef 0x3c71bc4471c6d 0x8743a14e7b8616))))) (q (q (q (q (w 0x229c45a885d0846 0x47c0554e7d90e6 0xec43e14e7f822a 0x13b41e684e68f87) (w 0x32824f9c04713e6 0xa46b94ca18806 0x3a0602e800e9ae7 0x3172741c3ff076d)) (q (w 0x327c2764c5d8a0a 0x248c0164c9f89ca 0x228c31e88a89d0b 0x12145f48c9e9d0f) (w 0x220c31e8dae97d3 0x2f042dd80408c7b 0x15dc113813b0d36 0x121a5e0c28f0d42))) (q (q (w 0x3a5f4c43f17d2 0x1e943b74e89826e 0x3a3610e884a9d17 0x3a3e0eb81d904b1) (w 0x1b5a748c0410fa1 0x24445ea8ce599ca 0x3a4e34e87071a5a 0x205a74ac5e91045)) (q (w 0x13cc2274e978bd2 0x22642f9882c89e7 0x111c74184ec9d33 0x132c4e54e9b8016) (w 0x3a7e2f388769d3b 0xcf42794ea19102 0x132c7504ea38b46 0xa7414d81489d4b)))) (q (q (q (w 0x1adc754c8611d4f 0x3a5c35081489d57 0x3abe1a988969d5b 0x22047568ae11d3d) (w 0x3ac614e81489d5b 0x3ab47554eb390c2 0x67c006815e9d57 0xe4420a867906e6)) (q (w 0x1aea33cc013072a 0x28945774ea79d4e 0x21d443985450032 0x3a9443c8ea710ce) (w 0x52433c8e9e944b 0x1a843588c4b10c2 0x314c7528a250d22 0x247c12a46799d56))) (q (q (w 0x19e248fc2130d16 0x3ac46018a25896e 0x3a5a752ca250d76 0x1aec7528eb30532) (w 0x1f5c0a44a25944a 0x3d407888611d2f 0x121c64f83cd0a76 0x1a8435786b117d2)) (q (w 0x3aac33c843f144a 0x1abe25b8be68cf3 0x19e6440867910fd 0x1aec358c4cb1d3d) (w 0x3a9644086a1144b 0x6841c686730c29 0xec410b8db706e6 0x218431d8bd7015e)))))) (q (q (q (q (q (w 0x18f42738c4b09ca 0x1a3c3488c631b5e 0x1fec35d89510f0a 0x21e42828dd91d3e) (w 0x19e444486b10d7a 0x18f644088871d4a 0x17a41ca8013102d 0xedc6da8e970ce6)) (q (w 0xfec007801d01ca 0x11c6288119065a 0x312c2728be9154e 0x1af4243848509ce) (w 0x10fc7528679096e 0x223a31ec8810c7a 0x18f443f46798bce 0x1ac60a488608c7b))) (q (q (w 0x206231ecea90c79 0x351415147858bd2 0x228a151c8df116a 0x24b44584817925a) (w 0x1d143ec88170846 0x39943ecc8011006 0xf34741832d129e 0x13b4273882f072e)) (q (w 0xb408d811f061e 0x1bd434886a11866 0x26ac52887011a86 0x18f449486570c76) (w 0xe5c21084ec9007 0xc443ec87450236 0x1f6614a8801105e 0x46c08f8e1b09d9)))) (q (q (q (w 0x223e21f84b3005a 0x26ac52887d91cc9 0x29a444786b70c76 0x350c49486571006) (w 0xa6c31e87010dea 0x18f438088030d6e 0x132c448463d910e 0x18f43868ad68fb3)) (q (w 0xe4c1928da09007 0x27242ca80a1072a 0x272c458c70d083a 0x18f440184c9053a) (w 0xd44204838c8c7b 0x22c645886bc9007 0x22c2496c70d098a 0x35cc37c48b18e1a))) (q (q (w 0x2fa614e86bc95af 0x2fa24c4c4c91311 0x10bc4f44be98992 0x350c32b888e93d3) (w 0x3a72447c6f10dea 0x1bec35a86b7053a 0x107a6d0c63d0d3a 0x52256ac68515aa)) (q (w 0x76456a4ae395c6 0x148448887f10daa 0xfcc68a4daf8a3e 0xcc414e8e830056) (w 0x111407486b709d2 0x267c36b87f10c6a 0x267e34e870717aa 0x267c6d78ae310c1))))) (q (q (q (q (w 0x1a7474987071b42 0x105c198499f8c7a 0x1fc407780e90b36 0x14544fa8bd514ee) (w 0x1a747498707133e 0x2be46d7499f8c7a 0x1a7438383e70a2a 0x1fe231ec63d133e)) (q (w 0xcc0f3499f8536 0x2b8e2f288808067 0x2a5a6d0c5e51199 0x17944694daf8a8a) (w 0x14144b88a1e9c37 0x7842194971842e 0x287e1938ba08867 0x33b21d7c02b075d))) (q (q (w 0x8ec6b24ba18d3e 0x2bd62de8af499db 0x30da741c17d1685 0x1a942054c37883a) (w 0x326e21c8c9a8817 0x352260cc43d1831 0x11cc6814d498d42 0x27e62dc89f89a07)) (q (w 0x33da663c43d198d 0x361c5eb4cf783c2 0x35ee6bd89169b0f 0x2e4a6dbc2171b6d) (w 0x19847314e978612 0x124e24989e49cc7 0x397a4f2c01b1c89 0x85c6054e458a3a)))) (q (q (q (w 0x28062788a009817 0x53a64ec00d1939 0x8d46ac414f886e 0x366634a8d989ab3) (w 0x377a6e1c43d1b85 0x15ac7154ddf88c2 0x33ee1148cfa9c57 0x3772611c0271845)) (q (w 0x8a47094ddd8d42 0x397e1b58e0c9c27 0x2ab265bc6a7196d 0x12ec214435786ae) (w 0x34666580d08853 0x31f209dc6a10275 0x12641f74aad8196 0x35441e78c9687df))) (q (q (w 0x178c01681fb0c36 0x29e46734c7d931a 0x332e352870b1a5a 0x264c378857118f9) (w 0x196473085b5172a 0x31f62198cf6972b 0x36620a7c297029d 0x18cc7214cf78b76)) (q (w 0x308e0918c228c67 0x3426ccc4411cbd 0x1a9c65540d18012 0x37060098dc09957) (w 0x2da311c6410c45 0x18f444240b7884a 0x397e02a84509c87 0x2b46263841d15a1)))))))))) (q (q (q (q (q (w 0x398643c842310f5 0x21ec211897110fd 0x8e24b8c86110f2 0x29a211cc00b001a) (w 0x1c1c5314e9d8996 0x3a7461a89cb1d4b 0x221a61ac9711866 0x8ec61a81491d4a)) (q (w 0x3a946f14c3592e2 0x25c64b88c3510e6 0x15ec0908117153d 0x2c1e2658013160e) (w 0x30d638086570de5 0x19f24b8c9711101 0x2202538c68314e2 0x25c64b88de38b46))) (q (q (w 0x21dc386841d1381 0x124c6c5802d0c3a 0x1dbc3a187a50ff6 0x108c10b823b110e) (w 0x155429e887910f6 0x270672189710ab2 0x21da753c4c510a5 0x108c3b787a50926)) (q (w 0x85c43c8ea714ae 0x2f540f082eb01de 0x1a7428a86d70476 0x25c429e89c10e12) (w 0x378c44088611c86 0x2f023b7c8850927 0x3a7474f47a59a1a 0x27061868c3492e3)))) (q (q (q (w 0x1d124b8cc6312e1 0x2224575880f1d1a 0x295e29e887b0846 0x20cc52b828f1449) (w 0x25c631e897118c6 0x25d43df8a09123d 0x28963db8a0992ae 0x21e252bc7b916b9)) (q (w 0x218a4b8c76f12e2 0x2bae29e8e9d06a6 0x2bac43a801915dd 0x14f474988731ba2) (w 0x219c432886b0c7a 0x15b44e0802c95d7 0x28945ae4bd58ad6 0x21d453a876900de))) (q (q (w 0x21cc6e88bd513a6 0x21ac2488d4b1d26 0x2bac147886710ca 0x1dbc63189711062) (w 0x22042d188810c7a 0x33944f7476f910a 0x1bf469689111063 0x66c0f9818290cb)) (q (w 0x874593486b833e 0x25c6386898890eb 0x37dc4f7cd550de9 0x1c046a18caf0e02) (w 0x1aac3b78a259bee 0xecc0dd800e95d7 0xedc00681be964f 0x3d45568b27964e))))) (q (q (q (q (w 0x2b74629853b0592 0x32427384ed079a 0x3bc6464bd5804e 0x2bac4444caf825e) (w 0x1d0c3fd8e6499cb 0x2b746464d0d94a2 0x2a2c3178ac719e6 0x379c42c4a8b8d22)) (q (w 0x343410a885710aa 0x221c43c887b0846 0x318c672802d1516 0x1a44349869d17aa) (w 0x201a42cc6ab0ede 0x234c01683031b7a 0x3396348869317aa 0x228c4f58c6f1019))) (q (q (w 0x31be450889f1d0e 0x3a54686cde71105 0x351c6748c6f1102 0xb41818a8b1b7a) (w 0x1dbc5ea885919ca 0x2bac34986910d56 0x13c59348598d3a 0x13ac179801d01e6)) (q (w 0x48c56e82cb0f46 0x274c565811d0242 0x1aac3b788590af6 0x2bac34e86930d22) (w 0x141410a8c5a90b3 0x2d6446f885f15d2 0x20b2545c8a91196 0x10542f484cb1536)))) (q (q (w 0x39ba416c8d31abe 0x21fa574c3b11c7a 0x1a446378b279a1a 0xd4463a4c6f9102) (w 0x1ee46d48475082a 0x12442118a97101e 0x23444538d4511ae 0x2ba44168c6f1192)) (w 0x1aac3b78c4b0d1e 0x1a7457588590d22 0x82d90f6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1008898684031033397),(3,123159329726664),(8,29017651170518961221894172),(11,1342132618984276011),(12,115759333264102050484641877),(18,222656339492894),(24,1747441190875791432),(25,52178243255081260601996605983754985491),(32,106663500767381),(36,1099002567986438291),(59,51509836397080758508655971241354838034),(67,968380583385489559),(69,9408915964910835785879),(71,855784546461073557),(88,27505866598602031528951835),(89,208915598319661),(91,69293757475227655951596053707677515797),(104,76472601789873624123146395),(105,8523413693230766112934),(109,351306061917175829),(110,479138343779741987957084058753565821599774),(115,102265185853589),(128,210015244001311),(129,1148547112294277310),(132,9003002018100078592148),(134,115463853326510728799469599),(147,66498779238544706291056787),(157,9187424405246566531220),(159,819753550150434983),(164,1144037462735388731),(166,12617996333166656446483),(167,1139528917520392361),(168,9187577547977010069652),(173,11476992165),(178,6287802019077125185725624383627314),(179,68312389428000567644946627),(180,13624737989),(194,8117535783462827917495),(214,9408902456311715061933),(219,1058459173606678686),(224,1342130966160039973),(227,8523409194030192017609),(230,2435204423603860971538),(243,6369414459848786694579663816376346),(244,102762052371028396944760900),(245,11437233557518980341782),(246,11437481256048577101871),(259,38094199978327063972382305031269435786983974862866),(260,37782916629923850497703956),(284,878304194133917875),(288,11437553315291949621270),(290,11363640236558076231700),(296,846777897163456660),(301,1071983720075223209),(321,1878059875398467634),(323,92367097372727),(324,9039945049691890835657),(337,42208100588053018892130434807633502261),(340,209465488687166),(359,968378385838825650),(360,11363613216609780801565),(363,15772475590),(365,4021732515179359797276),(370,139101912670395),(374,138551150198964),(375,14228742341),(380,123710025162926),(382,115463853326510728799469615),(383,1751970081485447198),(384,2877975834164675854366),(393,139650796044470),(394,1121514519010992287),(398,12617996333166656790595),(400,12027736557651680100423),(408,70730351792736862132076698),(413,102763306749625409194270793),(423,67103537435890781596934330),(425,3800452668132514504777),(427,4685936913868196036687),(435,140203236450487),(445,106389051217826615441039431),(446,123156577591392),(464,1153058410180911305),(470,9408830389920308936850),(471,932356736383549611),(477,1008926177526521949),(494,1058466323251175625),(495,9372063005311704744025),(497,210015244394575),(498,9445746397716005167305),(499,1153060609204248796),(502,12617969311018801291286),(503,520008287764393781459795698734764506284098),(506,963885232645791938),(517,1153060608600146101),(518,4685968444562810060850),(531,124824616492546812467724306),(532,139104932864213),(536,218259165700130),(537,15906611389),(538,1139531666299519149),(548,981902380739748003),(572,9408979022453854183644),(585,616563660879385009243066138677),(593,1008922878186299481),(620,57491017589530227767376192838092308498),(633,29622077177831479294066738),(635,14056842373115293614154),(641,8438017250203577189429330403844146),(643,208915598680141),(644,1711436584387518493),(646,1711436583582212125),(647,8154433759264740901000),(657,123709890928812),(664,1135030266232520916),(666,112161730027669),(673,103366736641765695558377542),(676,12618117933655130808342),(679,15237582610421116452943),(697,1144037465621479638),(699,1099007515789009059),(703,119855156830301),(706,1135043460975624316),(707,73752592523266994365243547),(736,8781690634857772146863),(739,126035128795223068785655858),(742,990912328639266975),(758,138549740404857),(765,130857387614403),(784,229255355711538),(785,940872817863847750216039440414),(792,139104127639708),(793,9335110958272690364570),(798,9187514498682141180090),(801,15385007945872021471258),(802,4095654622004349616158),(828,123158724927584),(832,1153051261945897136),(838,1099007515788984483),(855,136905573982377),(856,1144037463138140328),(863,1099007515789025443),(904,213859441066002),(905,213310356422684),(906,216058464321554),(907,1076487319635878103),(908,218257487577106),(909,222655534088210),(910,220457182003228),(911,224855362748446),(912,40545916528978670063829794310695854130),(913,3449209),(914,1099002568590680211),(915,12765570287955625025562),(916,1053954476615459010),(917,124830224987388032318431294),(918,231454110531634),(919,16711852215),(920,2878034374362090684444),(921,116561655308372),(922,217708402933788),(923,127008694264009),(924,222656205258780),(925,9187519002281500098761),(926,213860246470686),(927,3416427),(928,217708537167902),(929,227055728476210),(930,231453774987314),(931,136905573982392),(932,123159665344601),(933,12617996333166656921670),(935,136905573982389),(936,1008922878186037335),(937,2031784),(938,2877935295169348952082),(939,3350807),(940,16711852216),(941,255044061096568095639962312757),(942,1144037464950333535),(944,129208120262822),(945,972888033719779497),(946,15504007314),(947,1148544913002586302),(948,1121500773102297238),(949,106389051208817217095852063),(951,69521499755592179791642744),(952,1121500773102297254),(954,3416373),(955,3449141),(956,229253677752355),(957,12544200349672429494291),(958,8670969634171383210138),(959,3383607),(961,3449143),(962,1376359),(963,3416379),(965,103366625961301253300871199),(966,16711868597),(967,1040449724510290088),(968,3252549),(969,3252551),(971,3187019),(972,15436415097),(973,231452701007907),(974,9039904515644231999642),(976,628943363761993171978040287433),(977,855786745484386458),(978,616565172442469870657806442671),(979,3514715),(981,36573400640615597048528916),(982,3449173),(983,1878054926790713394),(984,1040432131384615062),(985,128657827389637),(986,3383639),(988,3449175),(989,3383643),(990,3416411),(991,229254751731762),(993,8781708649257691111597),(994,623979210749974885395479101594),(995,1058466322244468931),(999,3514721),(1000,73751264213560905136619668),(1001,3416421),(1002,563010433741979690),(1003,7969898764534040232084),(1004,1121522765615906888),(1005,71939757254721205549359317),(1006,1058466323385409690),(1007,11363757331797856657449),(1008,9150593984536293089332),(1009,8781713157805590323373),(1010,968378385838825619),(1011,124259109609619),(1012,9002984002601856041117),(1013,5111771402567281864138860839665860),(1016,16980484252),(1017,762626076966171254961583095862),(1019,113261174644894),(1020,136905573867704),(1022,4612231013361833705528),(1023,130857387475139),(1025,972888033584619591),(1027,139649252048999),(1028,1896069325300359218),(1029,1004420376862843026),(1033,115465402853035462873514063),(1035,109416420706182284243009610),(1040,1878059874593038386),(1042,9445872510601205874844),(1043,128656283598954),(1046,5050926651450015541003293728342196),(1047,102266796671027),(1048,9445881522748867182773),(1051,122060220833975),(1053,1376377),(1054,1008908583192756275),(1065,9445746396616225005728),(1068,5050926651450015527489745932894388),(1074,1148557009576747189),(1076,118210520432791),(1077,69520023849408354581758088),(1082,4685914399168258334775),(1095,633902378322629632040380342487),(1102,1040456322922332311),(1112,9187491980684004360393),(1118,69521204585165703364550792),(1122,9298212978621948969053),(1136,1117015867253227609),(1137,100067638714425),(1138,73751411792017094171631673),(1139,1117015867253129305),(1140,986405429872984245),(1141,8117553796212875288733),(1142,1040440377856123049),(1143,972895731106496695),(1144,1040455772025462947),(1145,9445872493556225515707),(1146,215509513912350),(1147,31133049908326391303356434),(1148,139101912670389),(1149,1720444884026351671),(1150,1139540462862508220),(1151,9408897944465281007823),(1152,185272944148510),(1153,127008828481687),(1154,2804202360970796040210),(1155,1062978719374139562),(1156,216059135492124),(1157,208915598762044),(1158,8781708649255677542556),(1159,1139541013624758459),(1160,139103053766828),(1161,29622150964808873643917362),(1162,1099007517198532786),(1163,999920078253678739),(1164,544759813722670512407171031194),(1165,1099007515990450354),(1166,1148548761293119647),(1167,6896623436807041948625028531265587),(1168,140204713033950),(1169,140204712902863),(1170,138554371817629),(1171,1103486374928408746),(1172,140204444598494),(1173,131404995747998),(1174,1121520017173340361),(1175,1121520566123536562),(1176,129208120066218),(1177,1071985917487964323),(1178,1121518367436087446),(1179,623992812530671267157087068330),(1180,11363757331797856657444),(1181,136905574064344),(1182,1121496924677259414),(1183,1040449725718405270),(1184,179775386009630),(1185,1040455773166575782),(1186,14130629347210840129606),(1187,314470018906910242585545588798),(1188,123160268906652),(1189,1153058410180911317),(1190,1711436584387829820),(1191,1148538315932745878),(1192,3383679),(1193,210564597612600),(1194,136903694655657),(1195,3416405),(1196,228706539470904),(1197,127008760971375),(1198,986406529182982294),(1199,1148541614467752086),(1200,9445746397715669524640),(1201,102266125508775),(1202,1720444883154198590),(1203,1153058410180829385),(1204,67708073975024211654246536),(1205,990912328840634522),(1206,140754200223957),(1207,136903694672053),(1208,16711950517),(1209,3136257265096450080786),(1210,3416445),(1211,140754603008190),(1212,208915598762076),(1213,25692219556208013668950034),(1214,140754199961781),(1215,1139541563380875466),(1216,855787295844245658),(1217,210015244378174),(1218,8265114223706931101832),(1219,1144036913717887150),(1220,140754200305845),(1221,628931273101677823104461815962),(1222,113262516822174),(1223,1071983720075550921),(1224,1153061707843354831),(1225,1153061707843297487),(1226,1153035867709300912),(1227,1720444883154165822),(1228,1148521271623344282),(1229,1071983720075288745),(1230,3121493),(1231,136905573867701),(1232,8080529691030267969683),(1233,140754200461537),(1234,71939794188723605458084010),(1235,11585118262331840045082),(1236,136905573728345),(1237,140204444573918),(1238,3137917),(1239,210564866211932),(1240,17181909173),(1241,13909259411126936551492),(1242,140203236540582),(1243,8523224525002509672598),(1244,9003069580890380656821),(1245,127008761372879),(1246,6789226075724801400982),(1247,6789190041979644567688),(1248,140204444147887),(1249,1153052360450629801),(1250,1013428676904665224),(1251,1071983720075485385),(1252,1153045214564786336),(1253,15436677288),(1254,1153048512159940783),(1255,121510263562434),(1256,8523413684433464918178),(1257,1144037465621446831),(1258,1067481769648562348),(1259,77380587606835733886230722),(1260,1071983720075223203),(1261,15503581347),(1262,139104127525077),(1263,140754468643004),(1264,999920078253891738),(1265,26106159122),(1266,129206173687981),(1267,139104933019832),(1268,213860850753570),(1269,1720444884026662999),(1270,73753109108662251763941538),(1271,9445881505703886545070),(1272,1148557009576886460),(1273,70730351788228314701947027),(1274,9445872510600535040188),(1275,127006882062499),(1276,1071983718196240547),(1277,12544200349672563974164),(1278,140754199945385),(1279,9187302805307043135638),(1280,12986944727088997507152),(1281,12544200349672563974212),(1282,12544222869869992517705),(1283,3088727),(1284,69290958643848673845179311053771284562),(1285,128658297348243),(1286,8006832785628465414291),(1287,7969961814379067605128),(1288,1071986469458731210),(1289,14130620340011451170884),(1290,72241988714110318246510746),(1291,118211795796151),(1292,3121505),(1293,4686036005156035477596),(1294,210564866080828),(1295,119860593516741),(1296,140754200461525),(1297,17181909205),(1298,140204444442811),(1299,70730351788226115544768659),(1300,1040453574143418569),(1301,1121518367436087494),(1302,1071983720075174051),(1303,73752444949314404689059991),(1304,604183051228544081255485161618),(1305,140754603008222),(1306,140204712976606),(1307,837767947586076827),(1308,999917878962176183),(1309,71032767724088454567911571),(1310,188574767890526),(1311,16980582616),(1312,1099002567986733239),(1313,1153061708111864030),(1314,140204712927439),(1315,37782916801080429493321778),(1316,1004406083547381919),(1317,139104127262869),(1318,128656686538949),(1319,1058472921193439433),(1320,15705358435),(1321,73752813870676832989659316),(1322,8191322758108935610527),(1323,15532730520548271628310),(1324,1121517267924459668),(1325,102266795630643),(1326,116559507824724),(1327,851282596235452572),(1328,140754200461481),(1329,140754468937897),(1330,140754468937943),(1331,138555109474428),(1332,140204444647640),(1333,1153061706299465897),(1334,1153061708312830127),(1335,140754602647727),(1336,9445804945609732980912),(1337,12544222869869724082244),(1338,1144036913717919918),(1339,112712626946228),(1340,139103322218668),(1341,139103053717676),(1342,8707827083075684679856),(1343,1062978720179380399),(1344,12617996333166656921622),(1345,1040435979809480854),(1346,1720475121737383995),(1347,11585127268431583174682),(1348,8523251547150365376681),(1349,42208100612814845313260423490503983157),(1350,126458065264724),(1351,1071985919098724554),(1352,981901272838471763),(1353,1148548761561784510),(1354,1058450378654703779),(1356,1071983720075436227),(1357,972891882211803305),(1358,1711436585126076507),(1359,1121506819476553878),(1360,855787295844130979),(1361,7416419872882147115156),(1362,12080996517),(1363,116560313409685),(1364,37783396461460141648576565),(1365,71335294344894647226482863),(1366,5111716931694100839933007115747475),(1367,314474552895283164455555997766),(1368,1148554809278423230),(1369,12618144953603694714950),(1370,12544182334724164263965),(1371,1720444883153936415),(1372,1720444883153903647),(1373,1071983719337337033),(1374,1711436584051974173),(1375,1153061707440644286),(1376,1067481766225600674),(1377,1153060608666992821),(1378,9335110951675620638893),(1379,15906726044),(1380,963886874597425235),(1381,1004406083547447455),(1382,905324691983769766),(1383,77380661281220939132428446),(1384,123708548628649),(1385,1148547113099509926),(1386,9445795938410344022192),(1387,9408911456362869244086),(1388,8781690634858913194150),(1389,1135019818724262044),(1390,9298167940976408502452),(1391,8523251548799699968169),(1392,140754200109225),(1393,1884281),(1394,1720444882952609847),(1395,1004404981955256466),(1396,71032730830600308625367227),(1397,77078208514932391540342996),(1398,139650191056955),(1399,1720477324451766366),(1400,1035950524204638402),(1401,1071985919098699932),(1402,1071985916481134748),(1403,1071983718196175011),(1404,140754200461513),(1405,9371954915616207380573),(1406,8781713147908308115632),(1407,126458199482454),(1408,1008923975550443609),(1409,1071986469458256035),(1410,1071985916682657955),(1411,76775977033006586390978729),(1412,1148544913539522743),(1413,140202699579566),(1414,9150593986731625611357),(1415,8781713157803979694253),(1416,1144037465285902431),(1417,136354475606112),(1418,819754099503210553),(1419,98967321780281),(1420,12617996334815991488534),(1421,12544330956260780974100),(1422,139104597319867),(1423,4464553466435654320178),(1424,4685914397519326462002),(1425,959370087072440498),(1426,1693419986183954488),(1427,70730425160826707665150037),(1428,63477654977974575030106340879084773458),(1429,11585406543835483824178),(1430,15385620503041577467954),(1431,117659019452502),(1432,9003002020299101733012),(1433,136354877866025),(1434,12544200349672429731917),(1435,1787975785941057554),(1436,3763473600595984924690),(1437,126456052408487),(1438,342297763150807068),(1439,128657222557782),(1440,8634085102639039438944),(1441,1040449724778659998),(1442,445897599628140562),(1443,1040449725517078678),(1444,140754200461495),(1445,579413671530262612657850040474),(1446,13423149177),(1447,136353670299732),(1448,9408897926320587399322),(1449,1144045709810909342),(1450,1040449725517078711),(1451,13020618931),(1452,1144031967324389459),(1453,140754468937911),(1454,12618144956902162472982),(1455,128654940856372),(1456,12618072894360322195535),(1457,90069069184355891866329122),(1458,1693419986049638456),(1459,140204712902846),(1460,8670825501388973662362),(1461,554662427527155346519071293576),(1462,14020088499304699224117),(1463,1071983718196175017),(1464,12544348970109601751060),(1465,9187577526534184140948),(1466,1711436583985127484),(1467,1148554809278398645),(1468,1035932928931324066),(1469,1062978719441445059),(1470,1062978719844098255),(1471,12618117935304666701846),(1472,1720444882751512638),(1473,1153061708312830135),(1474,12618144953603694714902),(1475,9482567807375242461320),(1476,1139532216457994427),(1477,9408807852129016660127),(1478,855784546461073431),(1479,8080646800015889784982),(1480,8818611144054810575008),(1481,140204712640687),(1482,1153061708111864023),(1483,8523323606392395554974),(1484,75262569062031781549850772),(1485,102266259726501),(1486,1139544861982859484),(1487,1040455772025438319),(1488,140204444393673),(1489,7859218286896368222344),(1490,9003002017000365564100),(1491,9003002017000365596873),(1492,1720444884026613847),(1493,130305551278274),(1494,995399983804268701),(1495,1153060609204125883),(1496,959370087273791669),(1497,1121517267924459716),(1498,3137883),(1499,1878060973500547109),(1500,106665178718370),(1501,13020651699),(1502,112162871140533),(1503,1062978718233223331),(1504,75264303276668684913254568),(1505,1139515171880214698),(1506,1153058410180567209),(1507,990909030104375477),(1508,65289890294415920855236744),(1509,130307363242181),(1510,124808261599429),(1511,990912328102273171),(1512,986391685037899923),(1513,1148557008301629628),(1514,343041848743425162644217741496249736380575),(1515,1058467972988494019),(1516,1099002568590778546),(1517,7010605019007691284634),(1518,63145348102836858871132214381618356306),(1519,855787295844245531),(1520,103366625961301253300936735),(1521,945889557857503962288917987359),(1522,837759151493054619),(1523,136905573990569),(1524,140754200305833),(1525,94569275646117),(1526,116561924382917),(1527,4686036005154961473596),(1528,963883583378350243),(1529,14056671215985736597526),(1530,11437233557519181594646),(1531,959377233696596128),(1532,855785096552456355),(1533,959370086871089316),(1534,8781713157805590405283),(1535,9003002020299101773972),(1536,1139540462862295221),(1537,136905573990581),(1538,127008760520743),(1539,1711436585125765173),(1540,9002970474208640180388),(1541,4612172439626495467540),(1542,118209782390950),(1543,1148520721666203814),(1544,15385021457220995031108),(1545,106390158162085375443140688),(1546,1099002568322490546),(1547,12544348973408069525572),(1548,959364587500781715),(1549,8781690634857973399710),(1550,972891332455989384),(1551,127008761045161),(1552,131405465313438),(1553,8634080632029593223327),(1554,140201558532279),(1555,69823804871354847736512678),(1556,1148554810620649687),(1557,7969948313477736579208),(1558,138549740404839),(1559,140203773247646),(1560,140203773403359),(1561,16712114300),(1562,140204444205231),(1563,1121520015763882180),(1564,1153061704890245278),(1565,9039904513996642443465),(1566,1153061708111470767),(1567,1153061708111790287),(1568,41376886793488085464959554867162308762),(1569,1135011022027194517),(1570,554662427010529426012456075414),(1571,7010591510958326538409),(1572,8191327264458147479726),(1573,76170591776986187913904325),(1574,8523395679932775022766),(1575,1153061707239186583),(1576,102265051635863),(1577,1135030266232471725),(1578,569517707961677441962534838468),(1579,67103463608383188885553298),(1580,860289795624386711),(1581,4612172461069388365874),(1582,37782916801083178608140338),(1583,1053963822665654466),(1584,37782916801080429493313591),(1585,16712114228),(1586,1040449724778561682),(1587,16040911006),(1588,8376949635118416150647697652203550),(1589,4827755765672994872631162500858019),(1590,1103512766093451455),(1592,38387453497865138430525490),(1593,8523224523902394065032),(1595,97318457401512),(1596,1103504516601798815),(1597,106663500832919),(1598,1121526613773295805),(1599,1040444776640659602),(1600,109963243364404),(1601,140754602934479),(1602,8191322759759008489673),(1603,122609372487854),(1604,16040845503),(1605,8080592741425252499626),(1606,9039890987802718232733),(1607,1711436585126027349),(1608,1071983720075485387),(1609,1148544913472209071),(1610,140204712829109),(1611,119860459299015),(1612,71939794188730202729169068),(1613,986405430141468826),(1614,8523287581994631192744),(1615,8191340772507713486999),(1616,77077839544019371282784442),(1617,9335124487216131555484),(1618,1711436585058967637),(1619,1067454278904684692),(1620,1135028614817333420),(1621,76170481055971205189116082),(1622,1067477920552427668),(1623,74054971579132193306583198),(1624,140202699612334),(1625,73753219599959565679304852),(1626,103915929772194),(1627,9298154425777735000245),(1628,7859263336088862007444),(1629,1098996520874180756),(1630,121510733455532),(1631,1139541563380678826),(1632,9408879933364098293918),(1633,1148544912465666214),(1634,127007486189734),(1635,1098999269653291155),(1636,16040943774),(1637,16980385973),(1638,115457101723629448165965854),(1639,14295916630),(1640,9408879925118163730598),(1641,113261980008599),(1642,1148520721598980262),(1643,1148557009576755387),(1644,1139532216055341243),(1645,264946674347497482404600463388),(1646,626468994619286449688080244892),(1647,539799590273130441112164728978),(1648,1153061707843092655),(1649,9335002860335821774996),(1651,1153060609204125877),(1653,6936804533563641110676),(1654,136351656124469),(1655,1148557008301646014),(1656,8781708641010212880551),(1657,71032583247640519694049452),(1658,8670969634171584471212),(1659,1058470717337813140),(1660,8523224525002509721750),(1661,1139531664554655925),(1662,1071986467646333097),(1663,1062978718635778217),(1664,1148548761762881719),(1665,120960709206197),(1666,5030592243528567785193078642622612),(1667,9003024534998502178964),(1668,8781690634857973473438),(1669,1878069771338784859),(1671,1022418282630906004),(1672,1040435979809628329),(1673,77077839584549566758051999),(1674,1153052360450621608),(1675,999917328065290387),(1676,1153051260939133103),(1677,8781690634858913095846),(1678,113262516986039),(1679,8523364145387923792055),(1680,1148547113099706558),(1681,12618117935304666701894),(1682,855785096552431775),(1683,1148519072331514015),(1684,8523301092793580413097),(1685,8634067138824910708890),(1686,140754468380845),(1687,9298194960917522522197),(1688,117659959255191),(1689,842270998262964375),(1690,71939757254719004244091050),(1691,8781708649257690824860),(1692,8080516175283046555797),(1693,123153691680853),(1694,1711491017931202668),(1695,841876001768709347782824009796),(1696,1099005316765728931),(1697,140754602909903),(1698,9372081019710214209631),(1699,138553901514876),(1700,9187325324955051434148),(1702,65289816507438525834215560),(1703,990912328102305951),(1704,1062978719843868847),(1705,126458065649748),(1706,1148531167496462510),(1707,140201558532283),(1708,68311909709049317496742046),(1709,138552223965370),(1710,8634031099576356520025),(1712,14698569890),(1713,56497301542740262866765085903688450068),(1714,136351657132089),(1715,1008923978503880793),(1716,9002857884217955917972),(1717,963883583378350277),(1718,128655343509562),(1719,113811936993429),(1720,67103500542408131735937186),(1721,113812272791734),(1722,7969853727987406635144),(1723,954873080286224471),(1724,1144050660230627454),(1725,8117553783566612283539),(1726,8707921659766834151599),(1727,9002929945110730014868),(1728,63475763668198435427893396),(1729,995400533492850834),(1730,8634062630276407222431),(1731,8670969634170376544442),(1732,9298167937122211668057),(1733,1711466822836781115),(1734,1098978926540390548),(1735,1153061707239121071),(1736,9003006503005659103389),(1737,1135024768069632083),(1738,123709890977964),(1739,8707921669111542005918),(1740,1040455223880638659),(1741,76170407160909068781322395),(1742,8707921672961711890605),(1743,208922913775708),(1744,128658296479850),(1745,8191340772507579359426),(1746,136352864993400),(1747,122608030015637),(1749,589330793994154389098380648603),(1750,8117553796212875280533),(1751,14093884488297558581335),(1752,106664910143639),(1753,7158192485145767100578),(1754,1062978719373877406),(1755,11585118260682169860122),(1756,131407344656581),(1757,134705007075522),(1758,7600914342914796363934),(1759,138553901154425),(1760,554661520316097154998514925716),(1761,66498890031595840227934355),(1762,1062978719843958959),(1763,9298194964216057405525),(1764,9298167937128117018710),(1765,242664660703714292890971103287),(1766,77077728922105571733528732),(1767,581900130373797246123438792862),(1768,9298167936026860560442),(1769,106663500800151),(1770,1720503715952058462),(1771,102266662002749),(1772,1711470125062791260),(1773,15384998937023834923076),(1774,1121499673456427172),(1775,8634062631925674623125),(1776,8523251547150365376687),(1778,9408897947763815579804),(1780,138551888248956),(1781,15704498285),(1782,1058450378587398298),(1783,1040455773703495846),(1784,8080529691030267969695),(1785,71938096822548198619160739),(1786,71335294344902343807885467),(1787,140204444180655),(1788,100066833408057),(1789,136354878521464),(1790,986399931912011934),(1791,584377218714082317750443999394),(1792,138554169589859),(1793,1099002567986733237),(1794,855786745148760218),(1795,1099002567986700469),(1796,8707921672961711906989),(1797,14020579464784290562140),(1798,1013431976379171014),(1799,67103463608385388982788270),(1800,67103463590368790980288686),(1801,70729097265500169176367258),(1802,4746633558828370686730265003573395),(1803,67405768890801585246396594),(1804,990909030104334517),(1805,139653412798585),(1806,1058466322714157219),(1807,8191345281054673428652),(1808,4686036005156035461182),(1809,579422437386238531228627591315),(1810,999919528095088794),(1811,71637525696215513090637978),(1812,11585118262331840045098),(1813,9408897947763815891151),(1814,8117553797861740028051),(1815,9445746397715938058441),(1816,1139540463198109884),(1817,8670956115124821647541),(1818,1139540462862434485),(1819,9298158932676165722259),(1820,67103463621887390765170847),(1821,1058448728917385385),(1823,1071985918628880557),(1824,963872586918969395),(1826,1098998719897477277),(1827,140754468692181),(1828,7010609527555859275949),(1829,1860040527677186101),(1830,6936818042713390014618),(1831,846779545692692634),(1832,1058466319895347356),(1833,9445872510600199250069),(1834,8486511197878789914713),(1835,589330491430671611160809824443),(1836,1013420429225042077),(1837,9335110967619613073595),(1838,986394983572717723),(1839,102762089264516544363667485),(1840,14363033683),(1841,9408897930169482076306),(1842,1711496516295360637),(1843,1153061708312797359),(1844,1053955576194228371),(1845,1153061708313116735),(1846,140204713009374),(1847,1058470171944542364),(1848,67405768890801585246396563),(1849,67405768890788940661276845),(1850,604181842671807983931708924090),(1851,8191349784655307579546),(1852,113261375922331),(1853,631425590553520425547173478559),(1854,1022614642672521157640169947234),(1855,972882535221813384),(1856,106664775925909),(1857,8523364145387386757278),(1858,1148557008099983518),(1860,106663836426386),(1861,188572821504050),(1862,12214296627),(1863,9002826357371229806740),(1864,604173378862733952191225413783),(1865,139104932815029),(1866,123156577443936),(1867,140204712616111),(1868,139651399876734),(1869,72241951798120116749811859),(1870,140204444647625),(1871,1638503),(1872,1884360),(1873,31133234452349765762490418),(1874,16980582569),(1875,9445854485756329402528),(1879,623982230666068842732703113301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457642,get4 s2457642 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457642 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4c44c8b07100d 0x22dc46588df0a0a 0x235e29e88d31152 0x221c4408b2710f1) (w 0xaa61548d3c952f 0x179c44b8b071859 0xb1417a82a911a2 0x30c30e84eb15ba)) (q (w 0x1dbc54b8e6f16fa 0x1a4c348868f0d56 0x216446b83fd0a7a 0x21ec34e8aeb105a) (w 0x20b62dd8bd88553 0x108c24885d30eb5 0x18ec582475b8a8a 0x216637286e105ea))) (q (q (w 0x27ac0f7875b0601 0x12441ab8019132e 0x310413f43578846 0x13a3adc22f04f2) (w 0x8dc56587a31886 0x42c52b87cc91af 0xd5c00c89970ed6 0x6644084910a0a)) (q (w 0x192c4168933001d 0x6443f410b8762 0x21e4355876f0542 0x221c43d8aeb1112) (w 0x1fc436a40199066 0x2ebc28f852105ca 0xaa400c83578e0e 0x186a00cc6ab0ede)))) (q (q (q (w 0x398c2dd82a98766 0x38423e6c6610372 0x132c5f34a578766 0x8dc0658b50952f) (w 0x2e2436a47cd8f9a 0x282c3924aeb8da6 0x27fe11789fe8e4b 0x1bd2593c2150e89)) (q (w 0x6fa5a8c56d0616 0x30c7094b7d8f46 0x39ea5c4cbbd0042 0x2640274bd98ada) (w 0xeac5de409980ba 0x3106416800e985b 0x31be32681b91a69 0x6411486a11881))) (q (q (w 0x13a63ac6ab0ede 0x1a6a03cc05d00f2 0x8a43508c75088e 0x31d600c86ab0ede) (w 0x21618280850ed1 0x19fc15981870ee1 0x35ec66484331b2e 0x32c1d884ed07ee)) (q (w 0x24f23b8c085005a 0x1824020867f030e 0x1a843b88bd104aa 0x332414c85bb0452) (w 0x1a541d884ed07ee 0x1826042802d0196 0x10430b82b30ed1 0x18246a48d0f0866))))) (q (q (q (q (w 0x8a40168d7b0762 0x21466482990b76 0x21418187a4810b 0x1a54355876f001e) (w 0x1a5403c40858b76 0x8a463a8c410196 0x1aac3b780190d42 0x282475788d08c13)) (q (w 0x1bc2118a810f6e 0x93c0c8804f071e 0x21aa0c8c6950b42 0x19fc43c81910132) (w 0x10cc209853d15e2 0x38dc16284ef139e 0xc640168d7b1c66 0x16ec34a86091992))) (q (q (w 0x32c14c86bb091e 0x3a4c63a80851882 0x1dbc00c86a10452 0xeac64540858d56) (w 0x2144e981b909da 0x1a8471d8c410196 0x64355876f0452 0x13b2042cc750d2a)) (q (w 0x32c34a8a3b185a 0x1a5411480788133 0x84433f40798196 0xb141fb84330323) (w 0xc640168d7b0f46 0x1e466480990196 0x1a540428bc11882 0x64350822918ea)))) (q (q (q (w 0x2644e986ab0ede 0x8a43508c751882 0x1e600c86ab0ede 0x3241648e1d1779) (w 0x31bc69a864b005a 0x21611485bd0376 0x640428a2500f1 0x221a03cc6ab0ede)) (q (w 0x174c4f540859bd6 0x28244068889155e 0x124404288870a0a 0x1a8443f842314a2) (w 0x6474980790532 0x1c044fe40859102 0x26404288788133 0x36bc44140858032))) (q (q (w 0x1b0c3fd8951100e 0x351c74a85051bd6 0x6474980791102 0x1aac3b78a25010a) (w 0x2cda00cc0851aa6 0x1d142278221043e 0x6443d40798f5a 0x2164c6827a8033)) (q (w 0xbca209c0831379 0x77c0b045d383c2 0x1dc635780188c13 0x1e961178303188d) (w 0xcae1c8832b1855 0x139a403c14104fd 0xb1a49ec4ed18be 0xa543a349bd837e)))))) (q (q (q (q (q (w 0x282614a86bc8e8f 0x220a346c2350d19 0x8340ce4a25994a 0x1b1430f88c49477) (w 0x25446ea48c58d8e 0x5ac5664b378ff6 0x1f4016800f041a 0x121c14e8bd506ba)) (q (w 0x255421f8c3b090a 0x2f0634e86930966 0x7e403e8d3900d9 0x32bc5668a9f015a) (w 0xa74009802d041a 0x15a434984b312aa 0x3a843b88bc10aca 0x17cc40c406d8032))) (q (q (w 0x19ec0fb8210815b 0x141443c47718d0a 0x30b672682c89783 0x1b461dc7851101) (w 0x1b435786b080db 0x310600c874f0032 0x311e10681710339 0x20c14a8085059d)) (q (w 0x15a462fc565010b 0x1a4c00c806d0c7a 0x332430a4c6f9882 0x37445768e290342) (w 0x1e1c69e8dd90c3a 0x2bbc4444c7592ea 0x221c63a880d1917 0x25446454c758d1e)))) (q (q (q (w 0x221a672c7fb195f 0x31d46728ce99cca 0x1a746378c630ad2 0x18f429e8c410d42) (w 0x186a036c01900da 0xa45ea4c418402 0x1c0444786b498df 0x31d600c806d0ace)) (q (w 0x1c044478acf0de9 0x1a4c34e86a118de 0x1b42b3863d087e 0x165200ccc750032) (w 0xb941ea888f8992 0x1c2428a89f515d6 0x9c0148a568e13 0x38dc6f6800e93eb))) (q (q (w 0x33ca52bc9f50192 0x7d43414acf9b2a 0x7542e982c895d7 0x31d66ca8e1e98df) (w 0x57a672ce490041 0x1c345f44cf383be 0xb0a687c0191a1b 0x34d610881cf03b2)) (q (w 0x1b12687cd0f1395 0x13a269cc6e5135a 0x2ef415a8433079e 0x268611b89a0856b) (w 0x30b45e88235001d 0x35260ea8bd09a8f 0x2bae5a98aeb0631 0x343c49dc4c51275))))) (q (q (q (q (w 0x7646cd4d4b8032 0x8d463582c30596 0x4c14e8d4c98d7 0x357e1fd838c9a9b) (w 0x343a3d2c2930f49 0xb2496c019125a 0x15542ac89cb0f4a 0x28223d2c019125a)) (q (w 0x6438687a5098a 0x3a9c7398d948f4b 0x1af445e8aeb0142 0x1e9468784c5083a) (w 0x1c3449685550ab2 0x1e966a586930032 0x24b6064811f0f39 0x154c25788b11a1d))) (q (q (w 0x18f23d2c0190f4a 0x318c3d284930aa6 0x124e00c86ab1a96 0xb2355c7031345) (w 0xc2418587a59a86 0x1c0c2ab8ab10c7a 0x177a00cc0190926 0x3242249c5dd0806)) (q (w 0x30842ed463d87fe 0x37c401648b18bbe 0x32462ee8179027a 0x295e52b8a7f0059) (w 0x343e0fc81fd0bb9 0x59a6a5c229125d 0x1a741ab416786d2 0x352c56e82c686af)))) (q (q (q (w 0x308422281bf0192 0x177c2ed800f0ca6 0x365e1ab8c530032 0x3c0618d610ef9) (w 0x295e71b8a57158e 0x324458832d001d 0x19fa6cdc4e509ce 0x14ec0f983db07a6)) (q (w 0x13b432980c30bba 0x366c6cb832d1c22 0x6452b800f088a 0xbca52bc3571c6e) (w 0x3dc1984da9933e 0x177c1b78da9003a 0x1e8c16282cb027a 0xb432380c90f3a))) (q (q (w 0x3411a89db1922 0x36a61ab801914ae 0x358e6b38d6308a1 0x21e46b1805116e5) (w 0x221c46288010f5a 0x174c49784210d42 0x30c1668d3514fa 0x5bc09e8aa10596)) (q (w 0x3c7448235160a 0x124c60d85db06d2 0x36a4014802b0ca2 0xd5c71b80190eca) (w 0xb4064879c925f 0x295c11a89db1a82 0x24bc21f87651376 0x24be00c83571c6e))))))) (q (q (q (q (q (q (w 0x3d411b8c2d1559 0xf341d9853b001e 0x352c27384ed15ba 0x263449585dc94af) (w 0x111c52b4a7d9162 0x295e06489f5001e 0x29fa556cd4b17a9 0x2ab40168b970c12)) (q (w 0x182611a80191a96 0xb22513ce77144d 0xfec4fc4b73835e 0x196c4994b9787fe) (w 0x3dc5e84bd58762 0x29f229dc53b037e 0x2ba252bc01914ae 0x295e1ab8a571ac2))) (q (q (w 0x108c3a285c71c01 0x1b8c43d880f101a 0x23642d28a8a95d3 0x35343a84a8b908e) (w 0x2a2c43d8ae9091e 0x32744ae863b10f2 0x13bc007832d0bb6 0x13b42738213046e)) (q (w 0x295c17a8d4b155a 0x29f408f83050192 0x1d461ab892f0032 0x176c27683691cb9) (w 0x35843a886510c7a 0x151443d47518032 0x221c69c887f14af 0xb3421f8ae99112)))) (q (q (q (w 0x5bc30e82c90c12 0x2f542ee86150186 0xbd432381bb15ea 0x8d41ab8019125e) (w 0x7456d46098ea2 0xcc656e833115b7 0x25d44438a2510f1 0x2a2c43f86e3101a)) (q (w 0xb2409e85dd0c76 0x32430482f50662 0x6453e8aad087e 0x24bc68e8357046a) (w 0x23144434bd58ea2 0x1b8c64ec80d12ea 0x4f416482cd1112 0x8d42ed85df0c76))) (q (q (w 0x358e14c87f89a9b 0x8d416481391bb9 0x51c12487f89b53 0x9242ec867e8493) (w 0xb7415a84190422 0x358c6d482b3177a 0x10fc5ea8d4d06de 0x29f40648aad0d22)) (q (w 0x341ab892f05ea 0x643a889db046a 0x5ec18c42498c12 0x276c12480290926) (w 0x92600c892f0ea2 0xad60658a27122d 0x314c01583a30a75 0x32c48b82b509da))))) (q (q (q (q (w 0x1a542dc85b50eca 0x92600c83570492 0xdba29dc69d0e11 0x18522ecc6b5098a) (w 0x1762304c1b30c5e 0x2b3c63a8691087e 0x1c3432382d70c12 0xc14686817e8bb3)) (q (w 0xcb43ce85df0e13 0xb470886b50192 0x19f434286530b22 0x31d438681d90866) (w 0x176415a8d9b001e 0x1d4600c8d610492 0x4fa384c7090589 0x324384822f1a1a))) (q (q (w 0x176c45885df0ca6 0x1c263a880190492 0x164416186930d69 0x82c4e681ab14fa) (w 0x1c22497c70d004e 0x1d444978e11065a 0xad40078c751b36 0x92400c85d91ac2)) (q (w 0x24f434889a28e13 0x344ed802d0192 0x6438685d90e12 0x365444745d98492) (w 0x105c341867b03b6 0x642ec870d0ca2 0x9bc4ff45d98492 0x38dc68a831904da)))) (q (q (q (w 0xac0078651082e 0x9b6386853b0052 0x1a5413682b5001d 0x1adc2da85b90b6e) (w 0x9242ec870d0d1e 0x10142ed42498032 0x163435a426d8802 0x7cc2ee453b8b16)) (q (w 0xecc007458b83ee 0x19740dc861b1342 0x17665be82ca8b1b 0x1c26090812311ad) (w 0x1d462bd8c651161 0x249429d85d3124d 0x162c386867d0d06 0xb43a886531a1e))) (q (q (w 0x14ee1368a7d0016 0x3c0168d0f1341 0x9b41ab8a7d0a76 0x21fa29dcd611a96) (w 0x1cfc4438817144a 0x2a2c370880d12ea 0x365c31d84eb072e 0x1564136853d0bb6)) (q (w 0xd5c6b08d4b0e12 0x32409185691846 0x1d4600c82490a76 0x314c56e81bf1491) (w 0x3c3a8832d0b9a 0x9c2ac80c90e12 0x352c1ab82490a76 0xb229dc0191ac2)))))) (q (q (q (q (q (w 0x21ea2c6ca7d0b1a 0x21e4443887f155e 0x184c6b3861d1112 0x1c2400783b306be) (w 0x30c2c685590ad2 0xb5c30483511a6e 0x35846a5853b0c8e 0x64124826d06ae)) (q (w 0x163664e86e08a77 0x163446c87d511bd 0x324416681a10c76 0x48c56582cb1bda) (w 0x276c01685590192 0xd5c136853b046a 0x14ee124853d0032 0x1b822c6c15b0591))) (q (q (w 0x276c0164709943a 0x3c11b85d88ea3 0x7e44d04817804e 0x235e18c85d8911f) (w 0x268a46cc91115b9 0x14ec34789278e1a 0x122404b86ba925f 0x1a3c1b284b30656)) (q (w 0x2b74711432b8d2a 0x92c35d49a395b6 0x120c23f804f0497 0x17844c6888e88ff) (w 0x274c61689a308fe 0x32c46b802b0ca6 0x1a5434782490eca 0x16d42dc85b70d2e)))) (q (q (q (w 0x24bc1ab80190a76 0x223e219867e88ff 0x314c0ba82111696 0x32c6bd85e10bb2) (w 0x3c20083f7080a 0x92462f857b13a6 0x16d42dc85b70d2e 0x11fc1ab80190a76)) (q (w 0x48c40b4357925e 0x16e42da83570192 0x64124853b0b6e 0x198c1b485da8493) (w 0x11fe1848c9286af 0x1994007835f0ffd 0x355c3328c908a77 0x24be2dc8235005a))) (q (q (w 0xb41b7866515ed 0x37dc3d249ff801a 0x26f23d2c2490e02 0x8a4273833118a6) (w 0xa45ec85d9088a 0x324185856d004e 0x267c1b785de937b 0xb2c21f8331027a)) (q (w 0x16e411a8d41058a 0x1e7437d89bd001a 0x3245a88d211562 0x1e94014856d0616) (w 0x186a3cec0190492 0xcb445847a58cba 0x309c5444a1d8c7a 0x96a149c1750526))))) (q (q (q (q (w 0x18f4276425b8cba 0xccc518465d84da 0x13b449e800b001a 0x289618886ef0236) (w 0x289e34f84c314d1 0x28c60b48bcb0c35 0x1f1e3e38e2d001d 0x28c60b48a310c2d)) (q (w 0x300a556cdad08d5 0x11b2557c4c30d3e 0x10e45564ab180be 0x3b4078846a955b) (w 0x16ec72e4acf825e 0x197c1d88e5709da 0x1be256ec4390ad6 0x8bc70b4af7861a))) (q (q (w 0x37f45cb800e9697 0x8d46a04b7d98ae 0x2f2e3278928972f 0xdba5eac7010d6d) (w 0x198c56b4bd98b6e 0x31d61b785da98bf 0x24f4276832d0ffd 0xb22648c6f90236)) (q (w 0x8a46bf82dd03a2 0x29b6536802c993b 0x34de2db83571c21 0xedc49e801d18a1) (w 0x1fcc4244d41993e 0x107c44782c69093 0x146426e81ab0416 0x187c46d488f997a)))) (q (q (q (w 0x307c3a94d4b91aa 0x2cc402f800f0b6e 0x2b6c20f867e8ea7 0xb2c16180c30ba6) (w 0x1a3c3498d0f0b16 0x1bb44478e190ea6 0x193c536802d0dfa 0x15ac2b68557125e)) (q (w 0xeb23a9ca270872 0xb21d6c63d0b72 0xc1c11786631c72 0xd5a447c47f1a02) (w 0x7846a443578b6e 0x17840bf820f0cfe 0x32c27683f307f6 0x2d346d2492f801e))) (q (q (w 0x16e42ee816f14db 0xb421c8cbd125e 0x139448b83ac925f 0xc2c0168357125e) (w 0x11fc447864f0df2 0x1d4e51384390ea6 0x11fc6d181691a6d 0x3c0658c9a911f)) (q (w 0x193c45887ff179a 0x15ac2b687511ad6 0x10e43a98169111e 0x1d4e3518cd68ea3) (w 0x223e1848e71001d 0x59e2db81670059 0x5cc2ee8bd90bc1 0x1bf4723492f8cca)))))))) (q (q (q (q (q (q (q (w 0x2f666cf88869663 0x24bc5364cd792ea 0x289c2b6856b005a 0x46c3478a7c94db) (w 0x34de21c84e71cea 0x39d469b868f0c79 0x1be269bc43909ca 0x5a469b8d498c9e)) (q (w 0x29b43a8843909ca 0xc4462f892e9a9b 0x358c1488cf89ac7 0x13b46c1811b0096) (w 0x1be43a88439193e 0xfec2f0404b94da 0x358c1868175005a 0xa46484d638df2))) (q (q (w 0x1d446b1804a9ad7 0x12e21c8a6d1ad6 0x317c0ff836f0bc1 0x25626bdc6f90622) (w 0x25666d28cd7162e 0x32de0058cb71af5 0x317c6bd85b714f9 0x2df40164d7b8df2)) (q (w 0x256465b8d7b061a 0x10e437c8d6b0096 0x289c4738a6d0ea2 0x193c6a6851b09de) (w 0x34dc38286f48097 0x12c28884e502d2 0x12e53687510872 0x34846c38e2b18e9)))) (q (q (q (w 0x16d43a8843914da 0x24f2025c04b0cb2 0x12ac24240c7818e 0x11fc48e802d06da) (w 0x12c32785670872 0x13940b48d368ea3 0x193c54985670872 0x3052536c7510096)) (q (w 0x350451b848708b2 0x10e42f1836b127a 0x2a4c4c6851d0ace 0x317c68b8b7c982b) (w 0x31d62b3802b06da 0x1d9449e80431975 0x31d460a868f0b6e 0x2a4c536834f0872))) (q (q (w 0x12c2b387510c9e 0x159c21c864f1ad6 0x2474016434f8096 0x16d42b3847f1cae) (w 0x34dc69047518cb2 0x29b60e7867e923b 0x1464563841f0c2a 0x368c48e851d197a)) (q (w 0x34843a88d870cb2 0x10e471587050ace 0x12c1a78b950b6a 0x20fc16988d08097) (w 0x6d46ab82c2869f 0x22423a8c235005a 0x24762f288918bde 0x12c5138dfb0096))))) (q (q (q (q (w 0x73c0ec8bd08097 0x3a6c27683f30cfe 0x21da0e7c0cb056a 0x5640cf42b58bd6) (w 0x179c44a43f3841e 0x17ae14682788bcf 0x185a44ac1f10cfd 0xf4444a4a6d94da)) (q (w 0xf460b4834b0c2e 0x197c1d8893315b9 0x2f45638daa912b 0x2f5c27284e70756) (w 0x2e5621c8ba495bb 0x17c5d2c4c108d1 0x1a4c6468ce497af 0x2e565ca804a982b))) (q (q (w 0x2762646ccc70095 0xd7c19a4cb78d1e 0x27664ec800e9977 0x2112672c5811191) (w 0x2f5a68bc8731c96 0x16025ebc04b0872 0x2bc21e0c3c30782 0x1b0c2f64d37865a)) (q (w 0x2c5435687ef12ea 0x35363b28cba962b 0x137465e8e05111d 0x36561148e169b07) (w 0x12a6cbcbbd0ea1 0x10e45e34d9b91d2 0xd3e1a7886c9b53 0x24f25a5c3071695)))) (q (q (q (w 0x21b26e8c3fb065a 0x2aa6468883f1552 0x373e349868f1b9d 0x377601483b118ad) (w 0x32ca558c4c11561 0x27646584cb38866 0x176a4ecc5b50cb2 0x1f6c022846b0702)) (q (w 0x12c21c85b5122a 0x15ac2b6802d0cc2 0xe066878614808b 0x1dfc135884910b9) (w 0x20bc3f787ed0eea 0x1f6e00988bc84d7 0x3a424c6a71811 0x302665d89b502f2))) (q (q (w 0x17944688e550ff9 0x233430f88d09bc7 0xb34466cde30bca 0x4c45e8419182a) (w 0xc24598856b0096 0x1e64471856708ba 0x11746de879888bb 0xc24349856d0ad6)) (q (w 0x1e6222eca27110a 0x117260ac3910026 0x12c21c84e31812 0x30b222ecb950d1e) (w 0x2cc4033845d0f8a 0x2e941848b950d26 0x14ea22ec04b0872 0x5e634789b502f2)))))) (q (q (q (q (q (w 0x11a46d68d371829 0x159c02584390982 0x19cc6ff802089c7 0x5c41c6815d074e) (w 0x23c69b8177001e 0x13042348dad00ce 0x12c18686f30872 0x2cc417686570ace)) (q (w 0x302c0288ba4811f 0x21c446d8d4b19da 0x117404784e31086 0x5e43498b310872) (w 0x23e513804b172a 0x210c46d8d4b0411 0x2ac0288281119a 0x19fc1c2838708da))) (q (q (w 0x353419a82cd0866 0xb1c34b86930426 0x6ac70b8d831016 0x289c21c83091696) (w 0x195c2b38b310096 0x32f410584db09ba 0x1d946044179811e 0x23342f2834e8357)) (q (w 0xa7c053420991c6 0x4c623434f9b82 0x1e64104845d8522 0x25240bc88850356) (w 0x289c2b3851d1662 0x10e4025808f09b6 0x23e2b6856b005a 0x19fc14f838b1791)))) (q (q (q (w 0x31ac105817702d6 0x6d42e982f31292 0x289c18487510186 0x15b42b585671662) (w 0x5e602584c10cae 0x29c5d18013053d 0x6d6260880b0357 0x1e64104cb331051)) (q (w 0x3940da845d09c7 0x377c5738aad196e 0x289c2b384c102f2 0xd1400786570f66) (w 0x5e60478d2b0096 0xc340bb823104fd 0xc340bb82048ce7 0x5dc4a481b482ef))) (q (q (w 0x32f4230820b0352 0x195c00781790a3a 0x23c1a28a270ace 0x3652047ccb10096) (w 0x367c67241798612 0x1fbc3fa89750f9e 0x160450c8d9e836b 0x6d435688c711b6)) (q (w 0x1d466cd808e836b 0x12a3e2c64f0bc1 0xe2c5d148299b52 0x5dc33f89491016) (w 0x32f410581a91966 0x365c6ef88290a3a 0x159c32b800f0456 0x23c353856d0ad6))))) (q (q (q (q (w 0x12c3a88349068a 0x2b6c1db408f9962 0x2f3c11b8309058a 0x5de0058b310196) (w 0x2ac20d4cbd7011d 0x1d46047804b0872 0x187423d8b151165 0x57466b81e30f6e)) (q (w 0x176c6878c1f06a2 0x138a0aec2ed0416 0x2bc41c881e38026 0x216c2f888148723) (w 0x1f843c08ced17ea 0x307c0ae816319ae 0x12c03d8391136a 0x289c32b85670a7a))) (q (q (w 0x223c5988cbd09de 0x15ac2b6802d0016 0x1bc22c868f0012 0x6a426e8463009e) (w 0x1d443498439011e 0x1ab20aec04b11d2 0x323404741a9962e 0xa7c2e084e28723)) (q (w 0x2e8c0538dc10706 0xe44347845b08f7 0x36b451386571292 0x5dc02387b30872) (w 0x12c0ae8d2b0182 0x15ac2b6808f005a 0x1ab466b87ee82ef 0x170600981988723)))) (q (q (q (w 0xdfc33f475182e6 0x5cc3a885e103be 0x2c041c847e18416 0xe463f08885162e) (w 0x11ea3f0c5e51ca9 0x10e41c885bf0092 0x12c32b8567144e 0x117c230845709de)) (q (w 0xb40058cbd02ba 0x23c004856b0ada 0x5dc28e89491662 0xdfc0ea867e8093) (w 0x1c940be85e1040a 0x117c0258657061a 0x2fca0bbccbd0416 0x236c42d8979043a))) (q (q (w 0x6d458088d510e2 0x1f9c50587c502c6 0x1bc140840906fe 0x32cc0278cab0cfe) (w 0x5e40bb8bf70416 0x2b3c2778cbd09ba 0x14f421c84c1178e 0x15b401686570ace)) (q (w 0x2cc4025815d0ad6 0x18c11686a7144e 0x2e92024c08f0092 0x139c37c830901ce) (w 0x195c013804b0872 0xc2437c408f8092 0x1d8a0aec0490cae 0x1ffc27181778982))))))) (q (q (q (q (q (q (w 0xedc28e80cd1ba2 0x12421c815d18ae 0xac0478519004e 0x336513804b0cae) (w 0x5e609784c1069d 0x2c4f9893d01ce 0x14740ae8af7019a 0xac0138657011e)) (q (w 0x289c024804b0872 0x33620a8d5e811f 0xe34009836309c5 0xb40aec415072a) (w 0xc2c37c41b58982 0x289c04781b483ab 0x19bc1c641b58096 0x75427686f51ba2))) (q (q (w 0x13040da80c90616 0x6d6024804b0872 0x1be4337864f18a9 0x314408d84870dea) (w 0x11a4066806701ce 0x10e427284e70982 0x3360da80490096 0x1be21a7c3110df1)) (q (w 0x3744276437f8092 0xdfc22fc11b0723 0xd3c6b584e302ee 0x23c0248a270872) (w 0x2e8a1a7c04b036a 0x313c512811508c6 0x4c1ca866f0dea 0x1954271802d02ee)))) (q (q (q (w 0x289c21c834f0c9e 0x3340da808f0092 0x138a066c04b0982 0x1bd4327866f0fb6) (w 0x574016830f0df2 0x12451380cd106e 0x23e02584c1011e 0xe4a066c1751985)) (q (w 0xeb420a84c103c6 0x139448b8a4d07f6 0x12c0478a270872 0x2a4c046415d8092) (w 0x73a0dacd011c6e 0x34c4046823718de 0x6d4184802d190a 0x3404598804b0872))) (q (q (w 0x32f423081d502f2 0x124680815d0a3a 0x12c0478349144e 0x195c32a8e0e82bb) (w 0x12421c815d1b72 0x306c271415d811e 0x2ffc1c9868f0026 0x5746ef8a270982)) (q (w 0x1054015802907f6 0x10e404784e5149a 0x5e20dac04b0092 0x5e621c8d731a82) (w 0x330c5be82751831 0x2d5c20384e309c2 0xb41c1838b0026 0x4bc0bc830d1aea))))) (q (q (q (q (w 0x289c21c86f91b0a 0x377c02583450092 0x6d422b851d02ba 0x4c5d14179811e) (w 0x327c73c84e3036b 0x36e432b865509da 0x5746ef81790c9e 0x23c0248a270872)) (q (w 0x2f1c025408f8096 0x23a0aec439011e 0x39720bcc04b11d2 0x1a9c6bf8c9d02ae) (w 0x82c1c5867e839f 0x28dc0168ba31966 0x32f428e86a7025e 0xd146a0893d08c2))) (q (q (w 0x361437c41d58872 0x11840e7843903aa 0x14640258179068a 0x124047815d197a) (w 0xd1423081cf15ae 0x32f428c804b02f2 0x756024808f02ba 0x13b473c8bf709c5)) (q (w 0x193c6dc86570caa 0x5e4513843903aa 0x756024808f0096 0x19fc6c284150059) (w 0x12c21c8af70df2 0x327c612880683c7 0x193c6dc86550b7e 0x381c6598e8f03c6)))) (q (q (q (w 0x11840e781d5044e 0x32f428c8179068a 0x124025843902ba 0x32c2024c08f0d4e) (w 0x3792047c0490f9a 0x1a3c0338ac7035a 0x10e4260846708d2 0x304093415d8096)) (q (w 0xb40ae8048824f 0x32c20aec56d0ad6 0x57465e84db13ca 0x3944007415d8092) (w 0x15b40248cc71c8a 0x5e6025815d068a 0x6b633a81f10c29 0x1e620e7cac71b99))) (q (q (w 0x276400781b71be6 0xd142b6856b0c92 0x2c040d441b78096 0x238c102816304d6) (w 0x25403d860b033e 0x57c275806f0126 0x2406081271b86 0xbb42b38439036e)) (q (w 0x116c3768b31011e 0x19240d6815d08ca 0x5e434781cf0036 0x24e024804b07ba) (w 0xe2c3fb81990f31 0x19fc30a838102be 0x15b42b580931b6a 0x6c32481ad02ba)))))) (q (q (q (q (q (w 0xf740bc868f039e 0x289c44280490096 0x84105867c8127 0x17945544095958e) (w 0x187467688850fc2 0x1bcc6a8883318da 0x30f404a8e450d1e 0x1241ee86490126)) (q (w 0x23c0258a270ace 0x136c4f2408f9662 0x32c40478093997a 0x14ec69b408f8092) (w 0x11bc71687c71b5a 0x15dc3e685670096 0x2bf204ac6a70872 0x49e56380210416))) (q (q (w 0x13ac3038cff09c5 0x11ac1c481270182 0x3c03187e7008a 0x19242bb8095068a) (w 0x289c02486a707ba 0x24c21c808f0096 0x29f2022ccb10092 0x9c0158d210b6a)) (q (w 0x124049cae3011f 0x289c4424095808a 0x23fc0164095812a 0x1143248add012a) (w 0x1be2093c4390092 0x57632488951aae 0xb420a83b114d9 0x192465e851d158e)))) (q (q (q (w 0x1240258095024e 0x130402f81aa82f3 0x1be408a830f18b2 0x12c0ae8179001e) (w 0x38fc04a8045144e 0x192428e8ac71606 0x2560938cbd0092 0x18c027811f0df1)) (q (w 0x5e40078dab045a 0x12c1ee8439012a 0x2b1c5818e3f008a 0x32f402486490a3a) (w 0x1c147174045824e 0x11602580450aae 0x1772024c5a51c95 0x12e5f381730d1e))) (q (q (w 0x2c4c2828b151b49 0x21e44138de90c3e 0x16dc6d9404f91c2 0x13c117817d1482) (w 0x13e1848b930d52 0x202a04ac5ef10c5 0x3c468284eb1cd2 0x4bc07280ed003a)) (q (w 0x13342b6856b1792 0xa7c00a8567008a 0x39947008d1681cb 0x1fbc3f6842312ea) (w 0x36944ac81a91b92 0x2d3c072830d1726 0x27fc6b0892f009e 0x159c470856d0ad6))))) (q (q (q (q (w 0x268c616404f808a 0xc2406582371726 0x19f2072c00b008a 0x57c10281df0dda) (w 0x5cc3a88657154a 0x2c7a076c9db041a 0x220c43d8b170b4a 0x49e5a7882f110a)) (q (w 0x5f418682331b65 0x2c07280ed024e 0x11402789db0a76 0x2192027c56b0ace) (w 0xf3c5e740e58d4a 0x2ef420c867f0866 0x32c4d0898103e2 0x33a2076c6570612))) (q (q (w 0x1d2c3db812792ea 0x5765b7835110f6 0x1fb43da874b10f5 0x195c0ae883a82f3) (w 0x3944708879110a 0x1142b3853d009e 0x3960b88cd4809f 0x576442804f1239)) (q (w 0x5c60278e971b7d 0xf8420780ff1201 0x305c2c085830782 0x152443f81710a0a) (w 0x255c3da87cf0e96 0x7943f787ed0fea 0x238443c815d06ea 0x3fe022853d0ace)))) (q (q (q (w 0x6a4592845d11c5 0x159c470887901fe 0x382a07fc04502ba 0x25d46df85e51b8e) (w 0x25a20b8ca8d0fde 0x2e24161801d049e 0xfcc0cf81f902d6 0x3940468013159a)) (q (w 0x2c941408799041a 0x8a40768a8d02e2 0x159c027856d01fe 0x11474b830902ba) (w 0x2214027856715fe 0x2184725883281cb 0x3fe2828dd881db 0x3940aecae30edd))) (q (q (w 0x13e0278567008a 0x178453883851399 0x7fc0fa8c6d0d6a 0x13c00c8c350e02) (w 0x13e2b580450cae 0x212a072c04510f1 0x1ab414385dd02fa 0x159c29e80e502f2)) (q (w 0xd442da8c1f0cc2 0x2384442804f05ae 0x1f340ae80450ace 0x5760228567009e) (w 0x29f20b5c5e51185 0x642da856d0ad6 0x16d412d4171808a 0x5740b88c3482f3))))))))) (q (q (q (q (q (q (q (q (w 0x315a027ccb1009e 0x244a0aec445065a 0x5742f141718b4a 0x28d20aec00b0b6e) (w 0x195c490419f809e 0x380473e41ab809e 0x1fbc3f689751cca 0x35ec5668df8836f)) (q (w 0x31820e7c6ad0502 0x352c21185a50a0a 0x21c446a88db10b6 0x6dc0e788c7114a) (w 0xc340ff81f5011e 0x13c649847f0cca 0x6ac23988e1004e 0x151c3c5408f808a))) (q (q (w 0x7560478ae2839f 0x73c3a088f70a85 0x88410f87b900f2 0x352c6528c5d1002) (w 0x23542d584230a0a 0x195c57b885b11b6 0x233c3b788a50f9a 0x6ac04781d5118e)) (q (w 0x13c022847311c2 0x195c549407983ca 0x13c23f8079115e 0x21da047c5e50612) (w 0x253c1b281ab8bde 0x10fc013815d1a82 0x195c54981ff0056 0x13c03c808f10f6)))) (q (q (q (w 0x13c049407995c6 0x127c0b5407980f2 0x1e603c8884811f 0x64332804f1251) (w 0x124a03cc04500f2 0xfb2049c5b902de 0x57639e871100e2 0x73e113807f0bd5)) (q (w 0x2b8a0eac215163d 0x2d4474241e3833e 0x1140f1876f0dfa 0x67e0cf8079009e) (w 0xe3a0f1c1d1037d 0x4c1b184151896 0x17bc04988971ac2 0x79602780450bda))) (q (q (w 0x10541c78337182d 0x21dc00987ad06c6 0x17c42f788011032 0xc2c016887f194a) (w 0x1e4327804f0df2 0xc2c01681e51106 0x1e4327804f0df2 0x79643d819f01ca)) (q (w 0x35842ee816f1bf1 0x6dc3568c910d2a 0x317c32786f90622 0x238403c804f03ca) (w 0x6de5718045033e 0x796064830b0589 0x4f4607828b0f31 0x3240f282cb0662))))) (q (q (q (q (w 0x193c32a802d137a 0x13c6808307045e 0x6dc022819f00f2 0x1ee03d876483cb) (w 0x327a0cfc19f110d 0x33467c86951ac6 0x2d5c37c830f1336 0x16e43e8420586ae)) (q (w 0x33045a6420b8d1e 0xa0410281a90416 0x1c8c58d86ad00a2 0x11473288010f5a) (w 0xc3c016835716ae 0x1e4327804f0df2 0x114470819f1a76 0x21ec07281e5036e))) (q (q (w 0x7aa072c88515c6 0x1c4c38c815d00e2 0xa140ea415d8e6a 0x3920dbc5a5033f) (w 0x1be20eac04f1cda 0x13c07281e58c92 0x32c08541eb9aae 0x38ac276868f0d2e)) (q (w 0x197c1d889331ac2 0x42e072804f03d6 0x17720f5c30f0059 0x99c425420592c6) (w 0x238c35687ed0efe 0x3a04551421f905e 0x99c140828702de 0x141410e85c70f02)))) (q (q (q (w 0x21fc443884b10c2 0x17741b78163043e 0x21e443d842305ae 0xbd46c38c59022a) (w 0x348432c85b5005a 0x3944708079009e 0x2b8c02281d50216 0x7540f581e483ab)) (q (w 0x756027807901ca 0x79605c8133055d 0x16d449887c30409 0x2b1c64c42058762) (w 0x23fc2768c530182 0xec432f80451bba 0x197c1028ae2843f 0x221408580e503aa))) (q (q (w 0x3744040895c81cb 0xe444a7410b89da 0x352421f811f0236 0x13c0728079005a) (w 0x5bc4da41d595c6 0x16d44c781aa840b 0x2b8c0ea80e50cb2 0x754027892283ab)) (q (w 0x32846b98a928443 0xa421f8c74849f 0x385446c8bd084b7 0x3c48b8c53037e) (w 0x9ae03c804f008a 0x59c13585b90bb5 0xa403c836d0cc6 0x8840278c4b03aa)))))) (q (q (q (q (q (w 0x2b8c02280e5087e 0x3c563890680f3 0x24cc06180cb057e 0x197c1d887dd0206) (w 0x1e60ea80e500f2 0x13c07281d5049e 0x28c0c48b788197 0x4bc606828d04a2)) (q (w 0x32a407380c10d52 0x327c004872518a6 0xfec62b84e509da 0x87c12d8029008a) (w 0x3066508a93087e 0x8840608083129d 0x13c07281d50196 0x32449e407980f2))) (q (q (w 0x32e6898b8a8183 0x1c0403cc0791109 0x394519801881cb 0x13e0228079009e) (w 0x13a03cc6571ccd 0x199437840e58e0a 0x59e6c78abe8207 0x155c07286570de1)) (q (w 0x155c51941d5809e 0xc1c37a421f809e 0x87e072821e8443 0xad2127c5e510ad) (w 0xb444081151392 0x39402785570dea 0x3946a1821f03aa 0x4ac4e485e684b7)))) (q (q (q (w 0x87c467804f0aae 0x96c0ea802d01ca 0x19f2072c0e51a86 0x620eac62f0fc6) (w 0x39402285571796 0x125443c4045809e 0x1c2c1f2404f90f6 0x1ba4375812481cb)) (q (w 0x2bbc4d68dd8843f 0x277c33488fc84b7 0xa1e34e89e684d7 0x8440f881f50585) (w 0xfe4202859c856b 0xd3e005808c8663 0xd5e0aa816d0335 0x236a1bfc00f011a))) (q (q (w 0xe1646883818bca 0xe3a1c4c3d90cfd 0xeb61b1838b8822 0xb41bf83611855) (w 0xdfe0068155137e 0xf7621284231155 0x15ea1f6ca070a91 0xe2a1fcc575008a)) (q (w 0xd0e1a1802d06b6 0xcd634b86990669 0x10641d686510711 0x1d54001835886b7) (w 0x1e542118a8108ea 0x4841fc43898e3e 0xeb64b18c408717 0xfee349868f0525))))) (q (q (q (q (w 0x22fc46484f1114d 0x202446044078776 0x116e11a8b7288af 0xb6a230ca8510c1) (w 0x1b0c36383bf01ae 0x13d421584d509a6 0x119640087c115ca 0x11ee0778111025d)) (q (w 0x13363d18c430589 0x28a26ec55d0b29 0x138603f812900ca 0x14662af84af090d) (w 0x21e229dc58b1399 0x2a422a1c88709f6 0x194468a454787ba 0x20542f9884c8aaf))) (q (q (w 0x15ae19e88968acf 0x11822b6caed10c1 0xf7444d45758c76 0xac2ab43dd8a8e) (w 0x15b22a3c36f07ea 0x2d4a2abc2f50586 0x15ee16482c30236 0xf722d5c61d0d89)) (q (w 0x1d2a2dfcb59008a 0x21d443945e78a9a 0xb5c2b38e651c02 0x1ee44ba847506a2) (w 0x15144cb880f101a 0x21ec6b3887f0ada 0x25c414d82871112 0x11d63508e61133e)))) (q (q (q (w 0x1fc46c880eb0b19 0x1c1c5d782e10daa 0x11922b3c2290d42 0x305c3d487ad12a2) (w 0x21f44cf8877067a 0x212c444887910f6 0x2c44350823b110e 0x11d43ce856712e2)) (q (w 0x1a843a7897110fe 0x1c04418840688cb 0x119427786a1008a 0xc944e8447592e2) (w 0x11d626184748acf 0x300a2b3c5b70acd 0x2f0223ac6a108ea 0x21fc23a89550986))) (q (q (w 0xa64143888712e2 0xff41c5447588ea 0x33e427384eb0902 0x5f453a84e68903) (w 0xa3c277827b0ed2 0x1636203879d044e 0x16340be811b062d 0x4ec048827b0ed2)) (q (w 0x1e74113828f12de 0x5ec0694091880e 0x4ee34a84451ac2 0x33e424080470ec9) (w 0x267c09d80910526 0x13bc4b88407096e 0x1a845ea822712de 0x1d6423a828f050e))))))) (q (q (q (q (q (q (w 0x237a023c475051e 0x3314016409195f6 0xcf460887b68277 0xd4443b88790e96) (w 0x267c43f8d9f05ae 0x1a8435d848f0eb2 0x27ea23ac971008e 0x21e43b5858301b6)) (q (w 0x204c4f5899703de 0x20143d689510f9e 0x21fc23a88010ff6 0x1a8435d848f0eb2) (w 0x2f544448971008e 0xdec3a540db8d42 0x1ea44ab87b50f96 0x229c44b856b14e6))) (q (q (w 0x25c44cf80db1192 0x1a8435d848f008e 0x21ea023c2870eb2 0x2222023c0470f1a) (w 0x25c4023887f14ae 0x1a843a786a117aa 0x14da06dc29b008f 0x7c10842878036)) (q (w 0xd42e3437b883e 0x8fc4f187be806b 0x1c743a6803500ae 0x72c06f83c50e26) (w 0x10945ba86c3089e 0x8201ac97512ae 0x16ec1eb83271c12 0x11aa02bc43301ee)))) (q (q (q (w 0x203c37340df999e 0x263c0408c6688eb 0xa3c2324481968e 0x2dc3704465808e) (w 0x120c09088b0816f 0x20403e8c7e8ad7 0x29c41bd8d148b1b 0x1f41bf800e86f7)) (q (w 0x12d400982970102 0xdfe07b853880fb 0x2f9a1f6c3ed1649 0x29622e3c4c30d3e) (w 0x11a2f5c46d07ae 0x149423540478532 0x78423c42998d46 0x2922f6cbd30a4a))) (q (q (w 0xf9a303c067025a 0x13144e2462f8a4a 0x19be386894a8ccb 0x19d65c2854d1479) (w 0x17b236dc6310db5 0x15740b345ed8d46 0xb8466f8bc282cf 0xf6c36b46eb8452)) (q (w 0x74401087071586 0x1e74032805d0dd6 0xa6c5d8825304aa 0x17611482e10d3a) (w 0x119c23583d90a69 0x1bae01583188537 0x115653d845519c5 0x35cc37984050de9))))) (q (q (q (q (w 0x1c6659088388e23 0x14ae36b852b1049 0x30fa38fc7030d69 0x1b92392c02d0ac2) (w 0x31123a7c6e103de 0x28e40418a0f022e 0x33401647638026 0x21f2066c30d061e)) (q (w 0x1d96444830d808a 0x2e0203ec35d00f9 0x316a3b4c54d128a 0x12f414c476b884a) (w 0x157437b476f80d2 0x193c4c7478b8e0a 0x1f0e14682ce8f1b 0x1f1e433821d10a1))) (q (q (w 0x15c41b28b6f0059 0x16d457945718ade 0xefc0e280b08f9b 0x134c36481350646) (w 0x1f0440082ad0556 0x16d43b041358f12 0x11a43488470838b 0x11a60ba81c4877f)) (q (w 0x19ea238c5ef1131 0x13aa3b0c62d0836 0xf243e640bd817a 0x191c00e862d0cfe) (w 0x1da621587688f13 0x178c4c6812314a9 0x1c2445a47dd98ca 0x9b445847e1916e)))) (q (q (q (w 0x1ac293846a8fc7 0x15ac24245278d4e 0x12142ad87f78912 0x201e2db836b0ab7) (w 0x20261af83450719 0x2a722d6c5ad0f5d 0x393a3d7c4f509ee 0x11143be480b8376)) (q (w 0x1df64d48450888b 0x204e647899d16e1 0x3a40acaa70999 0x150450d406180c2) (w 0x1e745318530904f 0xb0c08d83189053 0x1c1c41448318592 0x33e2414c79d0a62))) (q (q (w 0x3dc235483791da 0xc0c5b4484380ce 0x216e1eb846c90af 0x1bc43798a6f190d) (w 0x110c220800e90cb 0x186c1e783b48887 0x110421f83cf8c2a 0x196c56c48678d2a)) (q (w 0x168c10a845690e3 0x211c469885f1002 0x15fc5f786cb0fc2 0xc54588887f110e) (w 0x8543b5431585ea 0x217c46088a90b46 0x115e5f7884711a6 0x25443718e1b11b9)))))) (q (q (q (q (q (w 0xe161c286c50ff6 0x229a2bfc2cd05ea 0x10ac21288b512da 0x21cc16f88448d97) (w 0x1b2c3df821d042a 0x150437385a3101a 0x22fc46488d110ba 0xb7c18946cb91be)) (q (w 0xc5420384568dcf 0x15fc36586e705ea 0xe1218ac2cd05ea 0xc5418282ed12fa) (w 0xb342198d4f1722 0x19a431d861d05ea 0x1032176c1150246 0x13b445388bf084a))) (q (q (w 0x20ac5e286910d3e 0x25f442285e9042e 0x21cc2d188df0702 0x1ac1dd431591a2) (w 0x13bc07c8d4f1722 0x18ec30e82f51c42 0x1ae08a81230236 0x1ac37189ad1b15)) (q (w 0x222431d861d05ea 0x19a408d8123062a 0x1ae18282f50c76 0x1ae035830510c1) (w 0x664277809d01f1 0x3e218ac29f1c42 0x1324261809f0a62 0xc5634983150d6a)))) (q (q (q (w 0x13bc5c885e51619 0x33cc18a86b71c42 0x1a4c34c822909da 0xc4c40582c90306) (w 0x18ec30e82f51102 0x46c33686690c0a 0xbb403581150246 0x180c326864b005a)) (q (w 0x1924323862b158e 0xc543248888862b 0xe1611482c8862b 0xa741c043bb8626) (w 0x33cc2f4882b032e 0xeec189880b0306 0xbb4035831511a2 0x180c324802d0236))) (q (q (w 0x181432586470cda 0x1ae563862b0c9a 0x1b0a0cbc0290dd5 0x1a8c58e42ed89ee) (w 0xc5634f866e8627 0xe0600685b901a5 0x319c1ddc2911a49 0x1ee03d8c26880f)) (q (w 0x33e2206c7b11a22 0x1ee0ba8a8900f6 0x115e20081210059 0x14c61b783f51329) (w 0x351c61681431771 0x15fe2b1802c8287 0x15fa301c40507f1 0xa3412a457f8ac2))))) (q (q (q (q (w 0x8b4007464b80ca 0x48c1fc422b8456 0x196032850e845b 0x1c7a287cb050885) (w 0x149471844af895e 0x19be30186f28cdb 0x135416680af058d 0x1b2e4ba87bd0d8e)) (q (w 0x1cec373c4050fed 0x19f2259c4b306ca 0xbaa0f9c20103e6 0xf4c3b8882913fa) (w 0x3dc00f85290a5a 0x132c56a45298e0e 0x840ec86850b22 0x1b5407b86b50a52))) (q (q (w 0x14a6383869d0da6 0x1646417872d1101 0x4fa342c7071361 0x14c406985db0402) (w 0x2742069c6970472 0x3a11cc69b0892 0x1a54224c5b9141a 0x274211cc5310472)) (q (w 0x342db869b065e 0x251c59f42398472 0x49417a8e9918e2 0x193c6338b110ae6) (w 0xd441b48a710c76 0x2e5c11b89d1001e 0x1a5c34c821301a6 0x2be404d83dd0472)))) (q (q (q (w 0x1ad424786b7096e 0x29ec488862b13aa 0x1fc407880eb0c6e 0x1a1434e87070a52) (w 0x34e383869d1692 0x2be211bc70716b5 0x34c4e587070d3a 0xfe432b892881a7)) (q (w 0x48c3784239805a 0x3a94069432f8de6 0xda63838a6481a7 0x1a5434b85b70891) (w 0x1adc51f82110b16 0x1fc407587070d3a 0x1126294863701a6 0xad610982b5105d))) (q (q (w 0x1f62375c4cb1035 0x13cc19e86eb0bd2 0x29441ee8d53091e 0x1a1427782b50d6a) (w 0x1c1c34e8449046e 0xda453d80d30866 0x14a431586371222 0x15fc5b340d39d4a)) (q (w 0x270c01642379726 0x16dc52942b598ce 0x13ac27383fd076e 0x265c40f406d80da) (w 0x193c4e543699046 0x1c1c34e8a208893 0x2ebc5a4856c89e7 0x1b7434e870701a6)))))))) (q (q (q (q (q (q (w 0x20342f983688bd3 0x1443746378f7e 0xf72002cb5f0b4a 0x21da036c42100da) (w 0x20bc002806d0c6e 0x2ebc31a84c9052a 0x1b7435a87f101d2 0x3a94294862b09e6)) (q (w 0x1adc06986d719ce 0x12dc2f4869d0e0e 0x1634e87070d6a 0x291411b807903d5) (w 0x8e4224832e80db 0xa5474c87070e22 0x2ebc00284c9096e 0x1ad435b8ea501a6))) (q (q (w 0x199a002c7070d3a 0x12069c029004e 0x1c1c34e86b50996 0x14947298298800b) (w 0xe6c66d41eb93be 0x21e407f887e846f 0x13c450240ff910e 0x11260b789428533)) (q (w 0x13ce612836d13f1 0x14a632f86610059 0xa4a2f4c56f1905 0x3a8a149c6990d2a) (w 0x30b40df4637893a 0x40c6aa46618592 0x2112081c6f51322 0x380445388730546)))) (q (q (q (w 0x2c01480c68547 0x12cc4c740c7888e 0x20dc53a845e888f 0x5d4149807f0776) (w 0xa8a149c29d008a 0x118440689751cca 0x2045c742a39516 0xa8c22fc43f096e)) (q (w 0x11c3298c670526 0x924002863b1a1a 0x21ea259c019008a 0x21fc093880d132e) (w 0x114093ca8b0ada 0x117c1248005008e 0x194e68680450032 0x327c0738593014d))) (q (q (w 0x1a3c31e865d09ca 0x13245f485550d76 0x24e0498d61053a 0x39e02289bb024d) (w 0x39c34786af024d 0xb40498047000a 0x11412480190ca6 0x16dc357836e8127)) (q (w 0x5cc2ee85e10d1e 0x1a5c54440e78056 0x24c149899b062e 0x11412484b301ce) (w 0x2c1a049c29d0032 0xd7c00780c70ab2 0x306c2ee85db02de 0x1a3c3488447008a))))) (q (q (q (q (w 0xa8a063c29d0ff2 0x1a8412480051a1a 0x1a44223804507f6 0xa7404987f90d1e) (w 0x12c06340e78032 0x24c26580e70c76 0x24e2e3804b8032 0x232a063cc670bc1)) (q (w 0x2612073c8c31682 0x48c53e412780d2 0x31942418a828493 0x8c411987dc8527) (w 0x28e409180851256 0x8ce25b88ef06da 0x212149c7e50525 0xa4c09182330d2e))) (q (q (w 0x12dc51c88ef06da 0x26dc2214085852a 0xa5404180850d32 0x1b5c2978824810b) (w 0x158c2b08c208467 0xc1c38186f50de6 0x318c54b4293981e 0xc5e27a88268547)) (q (w 0x11aa1b7c0691b19 0x306a259c0670a3a 0x2c922b0c02d0cb6 0x158e24a84231366) (w 0x164e21184950a9d 0x18f637284ef135d 0x21ea329cd2f1141 0x246c007465d8a9a)))) (q (q (q (w 0xc3c39246678fce 0x2c2c4f74685987a 0x1bae58584848d77 0x1c1e43e842510f1) (w 0x122e1b084b50915 0x2632392c54310f9 0x24046472d861e 0x2600480ce811b)) (q (w 0x3a005c00b019d 0x10c007402f805e 0x33e21e800e8087 0x3a026c04d001d) (w 0x16c007405f80be 0x226044800e80b7 0x3a062c0c5001d 0x18c00740bf817e))) (q (q (w 0x18e21d80ce801f 0x24b2067cd2916ad 0x1964508443d8242 0x1f0e11387c28e77) (w 0x11923ecc22f10ad 0x14940724047808e 0x1196220880681cb 0x192a3e6c6470f99)) (q (w 0x10e4259464b844e 0x1f766b08d708967 0x104a3f0c0c5102d 0x7dc0d642318462) (w 0x7de0228888835b 0x3a42209c4410dd5 0x342b344418456 0xf4632683d08acf)))))) (q (q (q (q (q (w 0x113a375c0630d35 0x28e21bbc37706f2 0x16e402043798962 0x10741fa40418b6e) (w 0x263453585b70bc2 0xcbc2ae857f0492 0x28d432789770e22 0x12be61484ae87eb)) (q (w 0x1d8a3f2c57f0de9 0x21b23b1c291096a 0xd45b847e78bca 0x4042c1403592ae) (w 0x2e7c37047f78a96 0x15e2241c53d0906 0x122451c84010246 0x12dc04182cf0032))) (q (q (w 0x1a4c3488295010a 0xf1436148078d3e 0x1fbc4ba850b0ac6 0x10fc22343c5964a) (w 0x158e2618466888f 0x15dc0074817864e 0x207e1fe822c8aef 0x348a411c4fb0069)) (q (w 0x25ea412c5db06a2 0x1dee58d844f0ef6 0xd9434886e70511 0x258a144c68f131e) (w 0x191c34781c503aa 0x209e61382768dcf 0xd2a317c70b0c5d 0x464005482987ae)))) (q (q (q (w 0x464004482b9ba6 0x105433d482b9056 0x1bde2bf86f6908b 0x2d5a423c55117c5) (w 0x20c41b8cf906d6 0xdac1b6858c90af 0x1a5447884428b1b 0x20448187e290df)) (q (w 0x223e4378489090a 0x1ac244ac29110ad 0x64023879d0096 0x15940164899808a) (w 0xe1c33f48a78ad2 0x319c0fa8c4716de 0x2a2467c811f005a 0xe1e0ba8cc5019e))) (q (q (w 0xd944fb844316a9 0x1e7421c893c9153 0x22c64e785949157 0x178a45fc1750bc1) (w 0x27e404482750b6e 0x29bc2bf86f09183 0x2192465c705118f 0x40e380810307ee)) (q (w 0xf92466c5011579 0xd140bb43e58a46 0x17c05448cf86ba 0x26604c89ca91a3) (w 0x37dc35dc5e90d75 0xa3459148d98e02 0x3a046d880a891bb 0x131c5688395064a))))) (q (q (q (q (w 0x23860098357083a 0x4ac0aa89bf0059 0x1f405480ab1d02 0xd741b08013091e) (w 0x49e14b812680fb 0x10ac3d785f918b5 0x318c38f436189ea 0x1f9667087e48e3f)) (q (w 0xa4a471c04d13d9 0x1c0c3794293852a 0x23b663686f091d3 0x23a647487030d56) (w 0x15fa476c8ed0de5 0x1c7a477c6f11cce 0x13241498861042e 0xa4e38188c7105e))) (q (q (w 0x37aa38fc70311dd 0x1b241cb861d1afa 0x21e443e84fb09a6 0x16fc3a287c11002) (w 0x11443082d30dba 0x194c2c8813491e3 0x15fc47885a31176 0x16fc16982f50a7a)) (q (w 0x30a461986f30de2 0x1aac34f869d18c6 0x1b7447482930e3e 0x1c0c4638861008a) (w 0x4d42648b76826b 0xb4c1618860826b 0x13bc5234293859a 0xc2c2cc882f1bae)))) (q (w 0x29446f58115061e 0x1c0c32a89ab005a 0x1bd409a82030992 0x1a7c2df8c330e06) (w 0x30c436e84af0d56 0x2ddc09a864f026a 0x15fc4f741358992 0x407)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2072825),(3,123159329726664),(4,981874339568910491),(5,981891931754954907),(7,959373385405841557),(8,29017651170518961221894172),(11,1342132618984276011),(12,136904634491092),(18,222656339492894),(23,13020446739),(24,1747441190875791432),(25,52178243255081260601996605983754985491),(26,15385147558010829865045),(32,127008827957397),(33,106663500800149),(34,2089179),(35,1144051210053648565),(36,1860045475479511093),(37,1121524964774281385),(38,116011497177243),(39,117661972242521),(43,1058467421688979645),(45,106663500816533),(46,139104932552885),(47,117111008805013),(48,959373384130732181),(49,14295916706),(50,8154433759266351587464),(53,131407546245311),(54,1153061709319774391),(59,51509836397080758508655971241354838034),(60,140754602614959),(61,1040432681274720425),(62,4564074539119003485916808726519897),(66,136904701567159),(67,968380583385489559),(68,968380584794800279),(69,9408915964910835785879),(70,963870386755453079),(71,1035951067718426709),(72,9372081019710482661469),(73,136904902926505),(74,109963646017594),(76,1148554809613811893),(86,1376329),(88,27505866598602031528951835),(89,208915598319661),(91,8458710629299623772347559611744277),(94,8117553796212875059357),(95,873801142919995547),(96,579423041849166354041236054175),(98,873801142920011931),(99,127006881923230),(101,77077839584549566758142111),(102,9408879919619531792553),(103,1040442027123564713),(104,76472601789873624123146395),(105,1144045712696983711),(109,16711999669),(110,479138343779741987957084058753565821599774),(111,9003002018649833898070),(114,1139534415682773193),(115,9371999958216127406176),(118,1860088912765796434),(127,14020660526284887507124),(128,210015244001311),(129,9408961004756474142907),(132,9003002018100078592148),(133,70730351788231063749517466),(134,115463853326510728799469599),(147,67707815851225314084749448),(154,17114800353),(157,1040442026519478430),(159,819753550150434983),(161,8080547705979137286298),(164,1144037462735388731),(166,12617996333166656446483),(167,1139528917520392361),(168,9187577547977010069652),(173,11476992165),(174,255943100278764931458342713504720158945348142357528604),(178,6287802019077125185725624383627314),(179,1153061707440644271),(180,13624737989),(181,126458870571104),(184,32342234058941789287006258),(187,959377234837668009),(188,129208119845033),(194,8117535783462827917495),(200,8781713142958693646504),(203,139651869827254),(207,4464553466435654311989),(212,1693452427213086808),(213,1638521),(214,1157554312018534575),(218,7859218291844841652372),(219,4464593998832300646453),(224,1342130966160039973),(226,15772475558),(227,8523409194030192017609),(230,2435204423603860971538),(231,104465887043743),(234,1153052362262986925),(241,1053937981793280162),(242,427441509965115563361383630296997228150802),(243,6369414459848786694579663816376346),(244,102762052371028396944760900),(245,77380587606839582848098514),(246,11437481256048577101871),(249,140753327480999),(251,1794174),(257,9445881507353153986734),(258,1148544913740472483),(259,38094199978327063972382305031269435786983974862866),(260,136354878259320),(261,69823841733316148160954516),(271,77682892826165798889537686),(272,1153061707239088311),(277,13020602547),(278,1008928926440472767),(280,968375087236718755),(281,9445872510601206079676),(283,32342123319908009335046172),(284,9408960997058751873182),(288,11437553315291949621270),(290,11363640236558076231700),(292,1040455773703487679),(293,9187577545776375963797),(295,126456051998774),(296,846777897163456660),(301,56221766037640847205056604),(309,1139542112129949884),(310,127008761438415),(321,1878059875398467634),(323,9298167940976811278509),(324,1103508916796055753),(329,7010564482210179031093),(332,1531277205727518793),(333,604186376143618027993171329179),(337,136902687924276),(340,8781708649257691013290),(346,9445773411616248111262),(359,968378385838825650),(360,11363613216609780801565),(363,15772475590),(365,4021732515179359797276),(370,139101912670395),(374,37782916783066031587999818),(375,14228742341),(380,123710025162926),(382,115463853326510728799469615),(383,1751970081485447198),(384,2877975834164675854366),(390,2089050),(393,139103322153147),(394,16711950549),(395,4686036005156035502171),(398,12617996333166656790595),(400,12027736557651680100423),(405,9187519005030279184585),(407,140754603065503),(408,9445809449759787311264),(410,909835989534924979),(413,102763306749625409194270793),(417,7564070400960079577224),(423,963877534856102039),(425,3800452668132514504777),(427,6789226077374068842632),(429,8523328119890110709896),(432,2535576055790125327142042586505266),(435,140203236450487),(436,115460680878404795820916776),(439,1098995419349164196),(443,102762089251004096147169351),(444,1013431976379170999),(445,77380034114434932579614888),(446,123156577591392),(447,9298154428528259072189),(448,1040449175089889443),(450,846779546430947482),(451,8707903644818099069097),(452,465523227511554482182720107717173505802270),(453,1008928926440472727),(456,8634076146023964139674),(464,1153058410180911305),(470,71032730740510171787002023),(471,932356736383549611),(477,855784545857093791),(479,990910679573102740),(480,12986944728738331992133),(482,4612231001816760426552),(487,71939757254718455763452074),(488,8707921658667725242543),(494,119861130461267),(495,9372063005311704744025),(497,210015244394575),(498,9445746397715535306924),(499,1153060609204248796),(502,4464535452037144838166),(503,520008287764393781459795698734764506284098),(505,828761848849703048),(506,633902378470208089876736688297),(508,1008928926440472734),(509,1121531012893302953),(515,8818584103212975202470),(517,1153060608600146101),(518,69822255308822209512153254),(521,9408812373322172489902),(531,124824616492546812467724306),(532,139104932864213),(536,218259165700130),(537,15906611389),(538,1139531666299519149),(542,1103502317779673239),(544,73751633161954827477205143),(545,14430134434),(546,1058467972921188506),(547,9187519004480791830729),(548,8523413693780588830883),(554,9335047913926831808675),(555,122608902586519),(557,846779545894019226),(558,110513200947369),(559,136903896260767),(560,1720477324451766382),(562,1040455223477985475),(564,129208119910569),(568,139651399532665),(570,1891581669866717246),(572,9408979022453854183644),(573,123157987205275),(575,1148544913472184495),(576,1040455773166649545),(577,945856013819046017100032434303),(581,999917328669417622),(585,127008761307302),(593,1008922878186299481),(601,1098998720098902173),(614,76169337240741745947525269),(620,57491017589530227767376192838092308498),(622,77380661308244735987212496),(624,6789226077373397704840),(625,16644882600),(633,77077802691061419875950755),(635,14056842373115293614154),(641,8438017250203577189429330403844146),(643,208915598680141),(644,1711436584387518493),(646,1711436583582212125),(647,8781708643209840148667),(652,9187491976835109216406),(657,123709890928812),(659,8302007727800892956829),(660,140203773485214),(661,9445872510601206177980),(664,9445696846024066744496),(666,112161730027669),(669,1153048513368162479),(673,138552692940891),(675,77379775814978605770358952),(676,12618117933655130808342),(679,15237582610421116452943),(683,9371792766241902772287),(685,69823805024494829400899782),(688,8671010170415716090014),(689,9187577547977010069700),(691,1040439828905640104),(693,8523413698179575169175),(694,139650460467263),(696,77077802691065819533222057),(697,1144037465621479638),(698,1720506461778788479),(699,73753145925589205517770901),(701,76775607935975732257636522),(703,140202833862830),(706,1135043460975624316),(707,73752592523266994365243547),(709,127008761061551),(710,127008023044247),(712,15533194440244534345810),(713,15237582628563058335823),(725,208923115102268),(726,1878057675569782834),(735,117661972283475),(736,905320293467472036),(739,16711852201),(742,990912328639266975),(745,1135037410910306460),(748,70729171052474814881349786),(755,103367843459921467104993350),(756,140754602877135),(757,616567892009077700153914794132),(758,1148557008301629613),(765,130857387614403),(769,1076483471210889374),(771,8302007727797335933064),(772,1071985919098577069),(784,229255355711538),(785,940872817863847750216039440414),(791,1139544861915750613),(792,139104127639708),(793,9335110958272690364570),(795,31133418937804901367488562),(798,8154032906459023130686),(801,15385007945872021471258),(802,4095654622004349616158),(805,1098981675453816989),(814,117656267776091),(816,70729097265498519908925594),(818,1121520015763882120),(819,73753145984137649068589218),(822,1139540463198052540),(823,77380661303742785492861086),(825,1148518522038804630),(826,4685968440714922221590),(828,123158724927584),(832,1153051261945897136),(834,9445881512851987226807),(838,1099007515789058211),(855,136905573982377),(856,1144037463138140328),(861,1153061706769326254),(863,1099007515789025443),(869,8458235278461229534261077261115474),(877,9335151508813493272732),(883,9445836476856116134059),(885,1099002568187986082),(891,9445881514501254660270),(899,14631469139),(900,4686036005155095937084),(904,1153061706232447158),(905,213310356422684),(906,216058464321554),(907,1076487319635878103),(908,529892743161939813487335604274),(909,222655534088210),(910,220457182003228),(912,40545916528978670063829794310695854130),(913,3449209),(914,138553096568925),(915,12765570287955625025562),(916,1053954476615459010),(917,124830224987388032318431294),(918,1148531167496429735),(919,16711852215),(920,2878034374362090684444),(921,116561655308372),(922,217708402933788),(923,127008694264009),(924,222656205258780),(925,1148547663124029642),(926,213860246470686),(927,3416427),(928,217708537167902),(929,227055728476210),(930,231453774987314),(931,136905573982391),(932,123159665344601),(933,12617996333166656921670),(935,210015244501039),(936,8523301082347682996388),(937,1148557007966085307),(938,2877935295169348952082),(939,3350807),(940,16711852216),(941,616563659809352239834249511062),(942,1144037464950333535),(944,1153052362262978765),(945,8265109734403975078057),(946,1032282),(947,1148544913002586302),(948,4685882870672667492414),(949,37782916801080430097506354),(951,1139534415078768821),(952,1153051260938977448),(954,3416373),(955,3449141),(956,229253677752355),(957,56494644220228533257190909979924987938),(958,841874491349169418482467094548),(959,3383607),(961,3449143),(962,1376359),(963,3416379),(964,129208120090800),(965,1148548761964437694),(966,1148544913740849353),(967,1040449724510290088),(968,3252549),(969,3252551),(971,3187019),(972,15436415097),(973,231452701007907),(974,136903896236219),(976,628943363761993171978040287433),(977,855786745484386458),(978,8671010170415783207082),(979,3514715),(981,36573400640615597048528916),(982,3449173),(983,37782916796577929981739082),(984,1040432131384615062),(985,128657827389637),(986,3383639),(988,3449175),(989,3383643),(990,3416411),(991,229254751731762),(993,118210252169397),(994,140203236311206),(995,963872587053187123),(998,129208120066204),(999,3514721),(1000,73751264213560905136619668),(1001,3416421),(1002,563010433741979690),(1003,7969898764534040232084),(1004,1058448729051619482),(1005,69521204585165703364550825),(1006,8191345281054807646370),(1007,11363757331797856657449),(1008,8633950029289935356063),(1009,1040455773703422110),(1010,1153061707843379390),(1011,126456320434234),(1012,9002984002601856041117),(1013,5111771402567281864138860839665860),(1016,16980484252),(1017,762626076966171254961583095862),(1019,115465402853035462873514015),(1020,136905573867704),(1022,4612231013361833705528),(1023,130857387475139),(1025,972888033584619591),(1027,9372067520456876023991),(1028,8523368656685273522371),(1029,1058449279075770522),(1033,4612172457220829257748),(1034,76170148910995636475019413),(1035,75264635273027666491039939),(1039,1008928926440448191),(1040,1878059874593038386),(1041,1878069770197860437),(1042,846822926480880820563458351191),(1043,8523413676736950714534),(1044,121509458256066),(1045,119857237680279),(1046,1099007516393103538),(1047,102266796671027),(1048,76773726363573865208463530),(1051,8523287575947384266902),(1053,1376377),(1054,1008908583192756275),(1057,9002984002601855983773),(1058,1153052362329940169),(1059,115465033918149040544563231),(1060,959366238378991780),(1065,9445746396616225005728),(1067,1040449723772100777),(1068,14094370921041806483550),(1069,73752629430267590873817236),(1074,1153061708312985787),(1075,8781708643209840279722),(1076,118210520432791),(1077,69520023849408354581758088),(1079,1040449725584162985),(1080,8671010170416655884454),(1082,4685914399168258334775),(1095,1040450275608412329),(1096,126457259958374),(1098,127008022913193),(1100,1121524965109883092),(1102,1040456322922332311),(1107,122610245099694),(1108,127008023060663),(1109,616564869915907603014637543578),(1112,633893310382795286448174571714),(1118,69521204585165703364550792),(1119,1071983718196240553),(1120,71939609631215274062962839),(1122,114857251076368393546211388),(1123,1153061708313141435),(1125,140203706294459),(1126,1711436583984865309),(1127,968391031363494057),(1128,65289853445964869355618440),(1131,5152311451789907329214400867582106),(1132,140204444410043),(1134,959370087005331634),(1136,8301940157861751857321),(1137,73753109108653454597046427),(1138,73751411792017094171631673),(1139,1117015867253129305),(1141,8117553796212875288733),(1142,1153061708783010023),(1143,1153061708313141431),(1145,9445872493556225515707),(1146,215509513912350),(1147,31133049908326391303356434),(1148,139101912670389),(1149,1720444884026351671),(1150,1139540462862508220),(1153,127008828481687),(1154,2804202360970796040210),(1155,1062978719374139562),(1156,216059135492124),(1157,208915598762044),(1158,8781708649255677542556),(1159,1139541013624758459),(1162,1099007517198532786),(1164,544759813722670512407171031194),(1165,1099007515990450354),(1166,15436677241),(1167,6896623436807041948625028531265587),(1168,140204713033950),(1169,140204712902863),(1170,138554371817629),(1171,16712106209),(1172,140204444598494),(1177,1071985917487964323),(1178,1121518367436087446),(1179,623992812530671267157087068330),(1180,11363757331797856657444),(1181,136905574064329),(1183,1040449725718405270),(1184,179775386009630),(1190,1711436584387829820),(1192,3383679),(1193,210564597612600),(1195,3416405),(1197,127008760971375),(1199,1148541614467752086),(1200,9445746397715669524640),(1202,1720444883154198590),(1203,1153058410180829385),(1205,990912328840634522),(1208,16711950517),(1209,3136257265096450080786),(1210,3416445),(1211,140754603008190),(1215,1139541563380875466),(1216,855787295844245658),(1217,210015244378174),(1219,1144036913717887150),(1220,140754200305845),(1221,628931273101677823104461815962),(1222,113262516822174),(1223,1071983720075550921),(1224,1153061707843354831),(1225,1153061707843297487),(1228,1148521271623344282),(1229,1071983720075288745),(1230,3121493),(1234,71939794188723605458084010),(1235,11585118262331840045082),(1237,140204444573918),(1242,140203236540582),(1244,9003069580890380656821),(1245,127008761372879),(1248,140204444147887),(1251,1071983720075485385),(1253,15436677288),(1254,1153048512159940783),(1255,121510263562434),(1256,8523413684433464918178),(1257,1144037465621446831),(1258,1067481769648562348),(1259,77380587606835733886230722),(1261,15503581347),(1262,139104127525077),(1263,140754468643004),(1264,999920078253891738),(1268,213860850753570),(1272,1148557009576886460),(1274,8670969634170376511647),(1275,127006882062499),(1280,12986944727088997507152),(1281,12544200349672563974212),(1282,12544222869869992517705),(1284,140754200232119),(1289,14130620340011451170884),(1290,72241988714110318246510746),(1291,118211795796151),(1293,4686036005156035477596),(1294,1040455772361220254),(1295,119860593516741),(1297,17181909205),(1299,17114800341),(1300,1040453574143418569),(1301,1121518367436087494),(1302,1071983720075174051),(1303,73752444949314404689059991),(1304,1071985917353828522),(1306,140204712976606),(1308,999917878962176183),(1309,828758550046359688),(1312,1099002567986733239),(1313,1153061708111864030),(1316,1004406083547381919),(1317,139104127262869),(1318,128656686538949),(1319,1058472921193439433),(1320,15705358435),(1324,1121517267924459668),(1325,102266795630643),(1326,116559507824724),(1327,851282596235452572),(1328,140754200461481),(1331,138555109474428),(1332,140204444647640),(1333,1153061706299465897),(1335,140754602647727),(1336,9445804945609732980912),(1337,12544222869869724082244),(1338,1144036913717919918),(1339,112712626946228),(1340,139103322218668),(1341,139103053717676),(1342,1040455772562514078),(1343,1062978720179380399),(1345,1040435979809480854),(1347,11585127268431583174682),(1350,126458065264724),(1351,1071985919098724554),(1354,1058450378654703779),(1355,136905573867689),(1356,1071983720075436227),(1357,972891882211803305),(1358,1711436585126076507),(1359,1121506819476553878),(1360,855787295844130979),(1362,12080996517),(1365,71335294344894647226482863),(1367,16711852213),(1369,12618144953603694714950),(1370,12544182334724164263965),(1371,1720444883153936415),(1372,1720444883153903647),(1373,1071983719337337033),(1376,1067481766225600674),(1377,1153060608666992821),(1378,9335110951675620638893),(1379,15906726044),(1380,963886874597425235),(1381,1004406083547447455),(1382,905324691983769766),(1383,73752740110732033130766494),(1384,123708548628649),(1385,1148547113099509926),(1389,138552223965364),(1391,8523251548799699968169),(1392,140754200109225),(1393,1884281),(1394,1720444882952609847),(1396,76776087713466073731285052),(1397,9445876994406671106206),(1398,139650191056955),(1399,1720477324451766366),(1400,1035950524204638402),(1401,1071985919098699932),(1402,1071985916481134748),(1404,140754200461513),(1407,126458199482454),(1410,1071985916682657955),(1412,1148544913539522743),(1413,140202699579566),(1415,8781713157803979694253),(1416,1144037465285902431),(1419,98967321780281),(1420,12617996334815991488534),(1422,139104597319867),(1423,4464553466435654320178),(1427,1896069324696117301),(1428,63477654977974575030106340879084773458),(1429,11585406543835483824178),(1430,15385620503041577467954),(1431,117659019452502),(1434,12544200349672429731917),(1435,1716000116324687966),(1436,3763473600595984924690),(1437,126456052408487),(1438,342297763150807068),(1439,128657222557782),(1441,1040449724778659998),(1442,445897599628140562),(1446,13423149177),(1449,1144045709810909342),(1450,1040449725517078711),(1451,13020618931),(1454,12618144956902162472982),(1455,128654940856372),(1456,12618072894360322195535),(1457,90069069184355891866329122),(1458,1693419986049638456),(1459,140204712902846),(1461,554662427527155346519071293576),(1462,14020088499304699224117),(1463,1071983718196175017),(1464,12544348970109601751060),(1469,1062978719441445059),(1471,12618117935304666701846),(1472,1720444882751512638),(1473,1153061708312830135),(1474,12618144953603694714902),(1475,9482567807375242461320),(1478,855784546461073431),(1483,1099005316765802659),(1484,75262569062031781549850772),(1485,102266259726501),(1486,1139544861982859484),(1488,140204444393673),(1491,9003002017000365596873),(1492,1720444884026613847),(1493,130305551278274),(1494,995399983804268701),(1497,1121517267924459716),(1498,3137883),(1499,1878060973500547109),(1501,13020651699),(1502,112162871140533),(1503,1062978718233223331),(1505,1139515171880214698),(1507,990909030104375477),(1509,140204444541150),(1510,124808261599429),(1513,1148557008301629628),(1514,140204444647608),(1516,208924122628188),(1517,7010605019007691284634),(1518,63145348102836858871132214381618356306),(1519,855787295844245531),(1520,103366625961301253300936735),(1522,837759151493054619),(1525,94569275646117),(1526,116561924382917),(1528,963883583378350243),(1531,959377233696596128),(1532,855785096552456355),(1533,959370086871089316),(1534,8781713157805590405283),(1536,1139540462862295221),(1538,127008760520743),(1539,1711436585125765173),(1541,4612172439626495467540),(1542,118209782390950),(1543,1148520721666203814),(1545,106390158162085375443140688),(1549,8781690634857973399710),(1550,972891332455989384),(1551,127008761045161),(1553,8634080632029593223327),(1554,140201558532279),(1555,69823804871354847736512678),(1557,7969948313477736579208),(1558,846779546229661850),(1559,140203773247646),(1563,1121520015763882180),(1564,1153061704890245278),(1565,1884328),(1566,1153061708111470767),(1569,1135011022027194517),(1571,828762948495548552),(1572,8191327264458147479726),(1574,8523395679932775022766),(1585,16712114228),(1587,16040911006),(1588,8376949635118416150647697652203550),(1593,8523224523902394065032),(1595,97318457401512),(1596,1103504516601798815),(1597,106663500832919),(1598,1121526613773295805),(1600,109963243364404),(1604,16040845503),(1605,1720514708115996766),(1607,1711436585126027349),(1609,1148544913472209071),(1610,140204712829109),(1611,119860459299015),(1612,71939794188730202729169068),(1613,986405430141468826),(1617,9335124487216131555484),(1619,1067454278904684692),(1622,1067477920552427668),(1623,1860126296564482142),(1626,103915929772194),(1628,7859263336088862007444),(1629,69823804956933137469309123),(1630,121510733455532),(1631,1139541563380678826),(1633,1148544912465666214),(1634,127007486189734),(1636,16040943774),(1637,16980385973),(1638,115457101723629448165965854),(1639,14295916630),(1640,9408879925118163730598),(1641,113261980008599),(1644,1139532216055341243),(1646,626468994619286449688080244892),(1651,1153060609204125877),(1653,6936804533563641110676),(1654,136351656124469),(1655,1148557008301646014),(1656,8781708641010212880551),(1657,130304208838818),(1658,8670969634171584471212),(1659,1058470717337813140),(1660,8523224525002509721750),(1661,1139531664554655925),(1662,1071986467646333097),(1664,1148548761762881719),(1665,120960709206197),(1667,9003024534998502178964),(1668,8781690634857973473438),(1669,1878069771338784859),(1670,16711950505),(1672,1040435979809628329),(1674,1153052360450621608),(1676,1153051260939133103),(1677,8781690634858913095846),(1678,113262516986039),(1679,8523364145387923792055),(1680,1148547113099706558),(1681,12618117935304666701894),(1683,1148519072331514015),(1686,140754468380845),(1688,117659959255191),(1689,842270998262964375),(1690,7010605019008362463400),(1692,4686036004055584063548),(1694,1711491017931202668),(1695,841876001768709347782824009796),(1698,9372081019710214209631),(1704,1062978719843868847),(1707,140201558532283),(1708,68311909709049317496742046),(1709,138552223965370),(1710,8634031099576356520025),(1712,14698569890),(1714,136351657132089),(1715,1008923978503880793),(1716,9002857884217955917972),(1718,128655343509562),(1719,113811936993429),(1721,113812272791734),(1723,954873080286224471),(1724,1144050660230627454),(1728,63475763668198435427893396),(1730,8634062630276407222431),(1732,9298167937122211668057),(1736,9003006503005659103389),(1737,1135024768069632083),(1740,1040455223880638659),(1742,8707921672961711890605),(1743,208922913775708),(1744,128658296479850),(1745,8191340772507579359426),(1747,122608030015637),(1751,14093884488297558581335),(1752,106664910143639),(1755,11585118260682169860122),(1757,134705007075522),(1759,138553901154425),(1762,1062978719843958959),(1763,9298194964216057405525),(1764,9298167937128117018710),(1765,242664660703714292890971103287),(1767,74055377348943474150629534),(1770,1720503715952058462),(1771,102266662002749),(1772,1711470125062791260),(1773,15384998937023834923076),(1776,8523251547150365376687),(1781,15704498285),(1782,1058450378587398298),(1783,1040455773703495846),(1786,71335294344902343807885467),(1787,140204444180655),(1788,100066833408057),(1792,138554169589859),(1793,1099002567986733237),(1798,1013431976379171014),(1801,70729097265500169176367258),(1803,67405768890801585246396594),(1804,990909030104334517),(1805,139653412798585),(1808,4686036005156035461182),(1810,999919528095088794),(1811,71637525696215513090637978),(1812,11585118262331840045098),(1818,1139540462862434485),(1823,1071985918628880557),(1824,963872586918969395),(1829,1860040527677186101),(1836,1013420429225042077),(1837,9335110967619613073595),(1838,986394983572717723),(1839,102762089264516544363667485),(1842,1711496516295360637),(1845,1153061708313116735),(1855,972882535221813384),(1856,106664775925909),(1857,8523364145387386757278),(1861,188572821504050),(1862,12214296627),(1863,9002826357371229806740),(1870,140204444647625),(1871,1638503),(1873,31133234452349765762490418),(1875,9445854485756329402528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457642 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc437983091615 0x10e434f869a895f 0x401946538f3a 0x15143b2403380b2) (w 0x32448c46ab8a7e 0x13ac1fe802c8e07 0x1c0e3818c2d09ce 0x221a38fc6470c29)) (q (w 0x2aca3b2c87d09ea 0x15c451448e986a2 0x1d2c6ed87b691e3 0x24060668d1091ff) (w 0xac01383f908fd 0x1c3434f83a088ff 0x15b42c884749223 0x7c1ed877088eb))) (q (q (w 0x222431d84748b23 0x15f40138acb1a2a 0x373a1eec53d07ba 0xb45758ded075a) (w 0xf741ae855f1b02 0x3ac3b88161124a 0x325c1bf85390036 0x262400281350032)) (q (w 0x25c04e8911052a 0x1a3c61b859d0802 0x164449d86930d22 0x1af41ca80a10b3e) (w 0x276386841d098a 0x14e400d89250ee1 0x345401686470ab2 0x1a3c2c8809d0a76)))) (q (q (q (w 0x167c2ce84011276 0x1461b83950142 0x131438686bd083a 0xcc468a409d9222) (w 0x12242ce83dd0056 0x19941bf80970142 0x36ec2b383250032 0x1409a86910d26)) (q (w 0x1af414a8989083a 0x27448884c50e1a 0x199204bc70d0742 0x25c75380a117da) (w 0x2444262870d0d7a 0xf643b84097813a 0x107404e8097003e 0x347416140978e1a))) (q (q (w 0x18641ff83b4813b 0x243440540a18c2a 0x58611486670376 0x11aa198c0810a31) (w 0x18c466e437f80be 0x10ec235846700ce 0xeb65dd869a8743 0xcdc2c088030e95)) (q (w 0x21f21eeca730922 0xf721ffc6e10cba 0x396c381443b8996 0x11d66b08e5d09d6) (w 0x28600685bd0141 0x2782262c05f08d9 0x146628880c90ab2 0x157e6f08cd304f1))))) (q (q (q (q (w 0x3cc05e83b31b01 0x237a05ecd6101ee 0x1b5a048c0910d8e 0x8ca2c8c6d3121e) (w 0x1d0a119c59119b2 0x1392111c5a90446 0x13aa2c8c5cd07f2 0x19766b087dd0f66)) (q (w 0x1d2a332c3250ffd 0x1c7a3a5c4d3168a 0x343440c471f8b6a 0x132435e82810fbe) (w 0x8ec15080ff0e1a 0x3fe3ba89750d82 0x7043b8c0230171 0xbdc43a8e29007e))) (q (q (w 0xbec0d38e288fbb 0x1afc01780b90046 0x139c29e87dd1096 0x1db43af81e7015e) (w 0x52c2e487390e3a 0x253434f8787042e 0x2cc2fa83c70a12 0x13bc5bd80ff0872)) (q (w 0x301c30e82d30d8e 0x6f4518402f92ea 0x326c2e6840517ca 0x368c00e801f0b22) (w 0x12fc1a5816907a2 0x1442378a5908d6 0x10e45bd802f048e 0x1a7c3ba82170542)))) (q (q (q (w 0x1b1c277861d01fe 0x25d46038deb05a6 0x25d4169894d10fa 0xc5407f401d90fe) (w 0x9b4124401d803a 0x69e00e81f6805f 0xb4c36083150121 0x3fc0d3801d12ea)) (q (w 0xff45d98238803b 0x38a40d086171462 0x192437982f50246 0x4d43808ba11356) (w 0x187416986c709de 0x301c6f5878701fe 0x21fa00ec01d12ea 0x2464ba82d3129a))) (q (q (w 0x1b1a058c0b1055d 0x1b0404888b90eca 0x246022897505a6 0x134421881331b6d) (w 0x20842fb80b0834f 0x2fc40bf40b18f0e 0x176c20b841d0b16 0x7de33d867d0bba)) (q (w 0x1e2c20b8113185d 0x257c17a84dd0b32 0x21ec156855d094a 0x1c9443e842b09a2) (w 0x1143c386c1042e 0x1b1c27780910e0a 0x2202089c97505a6 0x192432788830506)))))) (q (q (q (q (q (w 0x35442fb88828473 0x168430e82f51c52 0x16cc31280b08493 0x15fc12486f28163) (w 0x301c08982390f7e 0x1e1c048870512ea 0x39ac1554249842e 0x220c30a81a10492)) (q (w 0x1efc2d082390162 0x1143c3821710fa 0xf1c30e80910e0a 0x25d416986c7180e) (w 0x70471440918226 0x85c0d38bb68163 0xb4c3638c070f0e 0x1dc400b411392ea))) (q (q (w 0x2e40838e29134e 0x85c22680530f7e 0xb4c3638c070f0e 0x79c27d89750a1a) (w 0x1d7c3a6876d0066 0x2cc3bc871d0e72 0x301c1e38787042e 0x25d416986c701c2)) (q (w 0x17d43ba82d3048e 0x85c4ba8c071bd6 0x1d34059871c802f 0xb4c3638c07078e) (w 0x113401b805912ea 0x25d436380e1002e 0x1dd410b82d3048e 0x14040898734802f)))) (q (q (q (w 0x72416986c7078e 0xce00b8975180e 0x1db4217842d0e35 0x242c2e481e70f7e) (w 0xde0e4878712ea 0x2e401181070161 0x85c48581e7007e 0x1db438e875f0f0e)) (q (w 0xb4c36383c70e72 0x5c4ba8c070392 0x269c09984d10047 0x1b1c00b87871c52) (w 0x79201fc97505a6 0xbec01980230002 0x17243af87bf007e 0x7243c382170e3a))) (q (q (w 0xb4c36383c7002e 0x21ea011c975180e 0x4cc43c8185006e 0x36dc1408ced05ea) (w 0x8c06c82d1055a 0x5c3c38775042e 0x7436384ef180e 0x8a00bc97505a6)) (q (w 0x22244ba80170a1a 0xecc5dd40178122 0x8e2da8a4e803b 0x29e2019c34508d9) (w 0x7c4108403783a6 0xfe30a867d03aa 0x1662da86470c56 0xdba048c34508cd))))) (q (q (q (q (w 0x56468340b18d4e 0x2e603486a71092 0x366424815500c5 0x26d41c085b71b61) (w 0x34443d880cd181a 0x36405c40e182ea 0x44e05f80208173 0x232c53786550405)) (q (w 0x16e426241338e0a 0x193c47641598d1e 0x69e2858b34830b 0x31320e0c69f0dd5) (w 0x23b45ea41c99616 0x18520f2c70103ab 0x7920f3caa519e6 0x2e1a0f8c659053a))) (q (q (w 0xbbc30a8a9b1736 0x4a440a8af3158e 0x5bc63d8a9f0152 0x1a8434e86930bba) (w 0x158473f8ae10d3e 0xa7426581790b6a 0x80e1af86470026 0x8e61ff879d08c1)) (q (w 0xcf42a2850511fd 0x21ec43c887710fe 0x1a7c4448d67110e 0x1e2464b42478d3a) (w 0x2ac02d818d15e6 0x121c08e81171b02 0x2d0c25b845f0102 0x5bc68682470bf6)))) (q (q (q (w 0xa7410186470bba 0x1a440f885b502f2 0x45e16b83510d26 0x9c014809d1061) (w 0x2ec1d48020831b 0x2ee0dd81b3018a 0x35dc44684a11135 0x309c020825483e3)) (q (w 0x5d4688828b0f62 0x9942134203844e 0x25442c986e50e9e 0x91e3da854900e2) (w 0x7d64e681f512ed 0x8ac113834f0151 0x2e400982970256 0x8c2124c06917ee))) (q (q (w 0x1e458542318522 0x1bc46a88b0a80f3 0x12d444742658de6 0x21bc0e3428386ca) (w 0x319c68441c786ca 0x210c47982ea8557 0x2f4c3b786a308ce 0x12f437f85ed0a4a)) (q (w 0x3340678276855b 0x2e141318b80819f 0x13040348032855f 0xce11586990d26) (w 0x1094278849f0f55 0x125455a82da85a3 0xac40e18b6285b7 0xe43b687bf150e))))))) (q (q (q (q (q (q (w 0xfc403b8025007a 0xbdc12082fd021a 0x1e1c10e88fb15ca 0x1e3c44e8488804b) (w 0xe625a848106ca 0x21a01ec82b0911 0x380a0e1c5b70b72 0xff41e742418a1e)) (q (w 0x1a1437b42b18c36 0x28217bc649187a 0x225a19ecbbf079a 0x343404b434f8bde) (w 0xdbe33c88c2812f 0xe0643f86ab10f5 0x1c0a1e3caab1061 0x21a424343d18872))) (q (q (w 0x358472e84ea87e3 0xe9c1728c42884f 0x6fc2e6846f1492 0x340138439197a) (w 0x37b405e8020885b 0x32416287a30756 0x1f840a2869a8863 0x30409180c90596)) (q (w 0x113621c8bbb0052 0x113435386a315b5 0x385c2e683b71596 0x2eec01480c10246) (w 0x10c42e640c18872 0x10e409181211c2e 0x3602218c0c11776 0x47c21c868d00be)))) (q (q (q (w 0x38945dd87a30182 0xa7a226c0c90862 0x63e05380a5031e 0x118c22c8d81028e) (w 0x774226868f0d3e 0x47c182818d05ba 0x38943d181b3022a 0x2eec060843113c2)) (q (w 0x3060648439008a 0x27842318459031d 0x1a9c0648123022a 0xbca0a3c69f087a) (w 0x1e8c16285d9017a 0x51a05ec0c9004e 0x1a8c21e80bd060a 0x30400686930d4e))) (q (q (w 0x17043958d78828f 0x29414f81950326 0x29c20c7c7fb014e 0x367c2c2820f036a) (w 0x12142ef80d3031e 0x13bc2318459028e 0x278471284450722 0xbd40918115060a)) (q (w 0xa421c870f017a 0x1a3c060800d0192 0x1a7c21e86a70d26 0x2f602286a30a32) (w 0x24204dc09b145d 0x367c24788e709de 0x203439189750d5a 0x1a5c54c40d3901e))))) (q (q (q (q (w 0x25d4311887e828f 0x51c47386ad0fde 0x3754441863b1066 0x34c4448d650dc2) (w 0xe0444388851aca 0x2f406080fb0872 0xda207dc0450a32 0x17c41ef88e702ee)) (q (w 0x367c40087230d5a 0xe44277888701a6 0xbd40918d8513c2 0x359444280fb0bb2) (w 0x3406480270872 0x11428c80bd0182 0x8bc18285d881a7 0x34064802701a6))) (q (q (w 0x78452440d38182 0x173465e81b31b3a 0x10e44fa83b30b76 0x229c08540fb8182) (w 0x324013843901a6 0xe4451540d381f6 0x2742085c439114e 0x1144448dd50126)) (q (w 0x367c3fd89510702 0x13bc1998a41110e 0x10e44f084ed0722 0x146405e80c1001a) (w 0x32407d80d30216 0x5fc4ad410b804e 0x5de26180d2828f 0x37543708093028d)))) (q (q (q (w 0x2f620a3c0451112 0x1974233418f89de 0x51c4068975031e 0x308c2ec869702ee) (w 0x34c085853d0246 0x3406480270872 0x34e07d80bd0182 0xe9c21682e50869)) (q (w 0x146c2e689e10cba 0x34064843901a6 0x34e07d80bd0182 0x48c27683330d35) (w 0x3ec06982290bb2 0x324060800d017a 0x4205ec439004e 0x13041df401181c6))) (q (q (w 0x34e03380f88183 0x3e65ab82711b01 0x32ea06cc69901b1 0x32e45e340fb8b6e) (w 0x124a085c069052e 0x4fe015869b027e 0x33aa007c00f08d5 0x89c46e4147852e)) (q (w 0x63e00f828682ef 0x64601586550321 0x18a084c4370211 0x2d5c13f419388aa) (w 0x7763cb8712832b 0x70611481bb0381 0x24a41bd83f71a29 0x68c11b42718e02)))))) (q (q (q (q (q (w 0x18d436c41a3834a 0x24fc328856a846f 0x292143c98f1452 0x95214fc12b18f6) (w 0x3d635280f505d2 0xb76015802707f1 0x184a199c3351775 0x1d6a19ac6f3103e)) (q (w 0x270461c8121023a 0x7d468a4369860e 0xa443eb437b8c9e 0xd242088394874f) (w 0x66c0eb819c87bf 0x5b46d888d08337 0x8460e83450336 0x66e009829107be))) (q (q (w 0x67608881190155 0x75e1b184150725 0x4c14b8065024d 0x21ec24c887e80cb) (w 0x2cec3268614824f 0x36c413d41838306 0x4a404643df8522 0x4a600987d70152)) (q (w 0x1046347869508d5 0x116a216c6a30da5 0x29ec28d82e501a2 0x15a43f140d18a5a) (w 0xf42218ca2906ca 0x1b6c06188eb003a 0x7635184390a36 0x1fb42d6877f02c9)))) (q (q (q (w 0x15448241658fde 0x3a4415405580a6 0x9c18585d887a3 0x10f63808976886b) (w 0x193c5e582dd04e1 0x1cf40184271826a 0xbfc389403187c6 0x64234804a87c7)) (q (w 0x114406a84d48097 0x1ef440787ad09fa 0x3141624445901a 0x114419c80b6889b) (w 0x1ee44ab880f1406 0x109431040b78f6e 0x23b45344455842a 0x214222cc7010c9e))) (q (q (w 0x14141c08ae50876 0x3fc40687cb0f6e 0x2db440087ad0896 0x10ee43f82a31112) (w 0x6404985b5088d 0x10ec645854110fa 0x112c43080ff101a 0x24e151887f1112)) (q (w 0x4c34781e710d5 0x18ec11d86af053a 0x22242a08dd50dc2 0x15041518dd510b2) (w 0x112c049879d10fa 0x79e141887f1112 0x220442585a3164d 0xa8c14181e7101e))))) (q (q (q (q (w 0x24c3ce887d084a 0x2a941e341e78896 0xf1e4358cb519e6 0x20341b981970d95) (w 0x3442c81bb1856 0xf1e212844b078e 0x1a4c1e38b371b3d 0x2a5c14e80130d1e)) (q (w 0xa8c11d85050996 0x24c3ce887d0a82 0x79c43f88890896 0x205409482f2878f) (w 0x39fc59487a30bb2 0xb44a887bb033a 0x307c6cf81d70ff6 0x4c3478693022e))) (q (q (w 0xf1c2658a97053a 0x1e7443e842503ce 0x1414151823b0126 0x21fc44486c10896) (w 0x14c3cd8b388127 0x1ebc41988131002 0xd4416b8deb1b3e 0x1e7443e80b70bce)) (q (w 0x21ec12d84910846 0x22242258505008e 0xdd443f83810ba2 0x18ec6f5831680a7) (w 0x111c4c782d710fa 0x112c029832b06ca 0x24c61d887f1112 0x1eb4502887680a7)))) (q (q (q (w 0x375a049c505101e 0x1b1c00c879d008e 0x24c43e41298896 0x141440689750252) (w 0x72c3a780dc8127 0x160c36186c701fa 0x1eec3e5880109aa 0x28143d489570f5a)) (q (w 0x10942a08877093a 0x37604988890a0a 0x22640a481170d5d 0xe044308019008e) (w 0x1e742b680930dca 0x112c02980dd10fa 0x21f2029c87f1112 0x112c21281490096))) (q (q (w 0x168c63440938d42 0x294443e85f50a82 0x2adc3a183fb0096 0x85c35088890292) (w 0x20343fd809318c6 0x141422580ff16da 0x24e631805310fe 0x135408383eb0601)) (q (w 0xf7206ec74f09a6 0x21ec2658491016e 0x1f24502880710ee 0x37437041078f52) (w 0x3764a887bb0dca 0x21f42128541020e 0x141404988610f3a 0x97443f88890896)))))))) (q (q (q (q (q (q (q (w 0x40459e409380a6 0xcec01a8583101a 0xa543fc8877093a 0x109404980530a12) (w 0x72c3e487a90a82 0x22243fd86c30d8e 0x1df201ac87f0a0a 0x406147825500a2)) (q (w 0x1b1c16680351066 0x37411787a90ff6 0x14c12e850510c2 0x22242a084250126) (w 0x89c080403590fe 0x1fec3638dd9059a 0x14c43f85050f52 0x16bc38a40938126))) (q (q (w 0x1d0c2fc832318d2 0xfac05a82a711ea 0x1d3c55b84d309aa 0x25443dd86e50dc2) (w 0x150401a82a10126 0x21fc4448505084a 0x21840258148806b 0x21f400c879d008e)) (q (w 0x66029844b006a 0xd638083690441 0xb3c13d856f0e59 0x1d1c34886931472) (w 0x6414a84b70106 0x643808a08808f 0x1bd463c866e8097 0xa94751888080a7)))) (q (q (q (w 0x135401a88610d8e 0x1ea43d687bb1002 0x109443f8505140a 0xe0400c804510fa) (w 0x21dc025848f008e 0x1ada01ac04b0996 0x2304246404780a6 0x12e279836d0886)) (q (w 0x62029c6f90031 0x14c61289910e02 0x6432780350032 0x1bbc0234053806a) (w 0x24e04282950dd2 0xd40428295008d 0x11e00c87010032 0x24c02386ed03a9))) (q (q (w 0x6401a829500a6 0x116425b8270806b 0x1c045308af90032 0xbc5e540478032) (w 0x11e02380190d1e 0x11e023843d0031 0x1c0443b8ae10f09 0xd4c44040539102)) (q (w 0x6443f850500a6 0x14e43d80470702 0x259c41786371069 0x318c41f870111b2) (w 0x21f4212887f0a0a 0x11c01a8019008a 0x1a3c74e408580a6 0x37ac324887704ca))))) (q (q (q (q (w 0x1b2450287010c3a 0x1ea446c886105a6 0x14143a287431002 0x11443e842510fe) (w 0xe5c27b40938032 0x375c30e861b0d92 0x12bc13286f303f6 0x26ac324853d1616)) (q (w 0x11443e85a114a2 0x236452d40b58e02 0x40653786ba81bb 0x141405a80dd0125) (w 0x11443e842510fe 0x14c02380350032 0x6404c8035810a 0x1a8400c8e9d008e))) (q (q (w 0xd604b8019806a 0x62023c9270031 0x302c43040539a1a 0x18740528051102a) (w 0x14ec0f984870b1e 0xb42ee82810b1a 0x319c35e855b14fa 0x1a3c22586c11376)) (q (w 0x542648c630d26 0xcc4386803500a6 0x5600c80470d22 0x21601a80531395) (w 0x1fc0554015802a 0x342a340938256 0x25e2ee85db02fe 0x323c430879d10f9)))) (q (q (q (w 0x37ac406897501fe 0x222431d86470472 0xa54225804718c6 0x1c3426480850d7a) (w 0x26600c8135002a 0x218441782670fe5 0x1e0c2e982c30aae 0x186c40089250eee)) (q (w 0x151c149832d0d8a 0x18740b181ff03f2 0x7dc2ee85db012e 0x1af414082950132) (w 0x14c3868015010a 0x1a3c3498c630992 0x1b0400c8135008e 0x3a041054015806a))) (q (q (w 0x5201ac5b90b6e 0x28200ac01912e2 0x660dd8a9515b6 0x1f3c3f689510fed) (w 0x8c422140478fea 0x13e426940538ec6 0x117401640858732 0x22424440978336)) (q (w 0xd944fb84650886 0xd943e24099895a 0x22fc2008c24814b 0x2ae51a864f12ee) (w 0x18ac32483350de1 0x308c5ed827e816b 0x185c15986d481bb 0x248c05a83fd0d1e)))))) (q (q (q (q (q (w 0xb432a81010c56 0x1d4a05ac30b0612 0x1a0449140ff99b2 0x25d43de8bdc820f) (w 0x4a634385a1022f 0x2dea0b1c2271229 0x7628d801d0d9e 0x277a0cdc5ef1099)) (q (w 0x2eec23a40ff81fe 0x1a8c119851b003a 0xb402f829e803b 0x4c0cc875102de) (w 0x18c353800e82df 0x66635186da801f 0x1cc20cec275184d 0x1ab43f6854f078a))) (q (q (w 0x9a408783ec83ab 0x11445d407380e6 0x47406e41e791a6 0x8bc32a86030716) (w 0x248c61240dd860e 0xf4416141f396ce 0x7fe353866683ef 0x42a04bc4c1012d)) (q (w 0xe7a032c4c100ca 0x16c41de83e903ba 0x44a085c5ff0c02 0x2ec01683a5075e) (w 0xbf205dc1b90366 0x10bc3df4113842a 0x82e1e882ca83bb 0x3a118c22f013a)))) (q (q (q (w 0x3e03186a70122 0x24620e870506f5 0x5ec0dd88710139 0x89c2da89b90886) (w 0x8e63278d00813b 0x10d212dc6fd12ed 0x3a40044269823a 0x2a546f6811d04e3)) (q (w 0x34629780d084eb 0x176a085c1a50215 0x6962da865b06da 0x192437e80b50de5) (w 0x26940d98a7a816b 0xa3e35182330d9a 0xd0207fc6fd01fd 0x16e410242938782))) (q (q (w 0x1a9c0348d68840b 0x26644158278852b 0x8a414683070c96 0x20c2b7848a853b) (w 0x1da151c7c3184a 0x260c10e80250002 0x3e40628e828003 0xb3c13f8a83013e)) (q (w 0x28e4246836b1a3e 0x772012c083045e 0x2ff203bc8f70436 0x444567409f8b7a) (w 0x17c43481b51b02 0x221a07cc8cf1776 0x5443c41b5800a 0x21fa0eec005110e))))) (q (q (q (q (w 0x1cbc0ee421d953a 0x1a7c261837e854b 0x82c55042a780c6 0x246c153420b827a) (w 0x662e98018859f 0x24d2169c0f705e5 0x2544372838110d2 0x1b1c58787fb09b6)) (q (w 0x38fc0a182cd0866 0x221c2778511197a 0x1a7c21c868d003a 0xa9a00ec0451112) (w 0x2d4c00e84eb0766 0x11417a82a50632 0x1a7c21c868d017a 0xf341e5846e803b))) (q (q (w 0xbce3088385177a 0x2ef2184c52916a5 0xc8e1c28617195a 0xc8c0d982b31731) (w 0x360408f82f30612 0xa943468e030aee 0xbce34f82291236 0x165a191c5ab110d)) (q (w 0x12fc1c6432b8976 0x13d406d837306de 0xf24195838109a6 0xcf45df83970796) (w 0x20344ba87bd0646 0x45418588890dc6 0x18ec64483090052 0xb345de82df02c2)))) (q (q (q (w 0x18c21b81c11016 0xa9417986950842 0x1a7c114891b05ea 0x7443e805d110e) (w 0x1a7c25485ea80bb 0x130c42d82a681b7 0x33da0b0c0630d3e 0xa94184811f00be)) (q (w 0x70634f8063075a 0x63c08f82d31315 0xa9402f82a71b02 0x7418a8bbb00c6) (w 0x243c30b418f80ba 0x185a169c1fb185a 0x18431881990566 0xb4c016811f19ee))) (q (q (w 0x65c0c7863314f6 0x18c1d68bbb054a 0x8ca0ccc1c10d3e 0x6620e0c69f0df6) (w 0x1b441534199944e 0x26aa159c69f0466 0x63c56d83b507fa 0x66430882c90566)) (q (w 0x7434f8bbb075a 0x1faa0c7c06300ba 0xea419384c3062a 0x1a7c0c78063003a) (w 0x186c03586188333 0x246c15d85bb0332 0x63e002869f031e 0x6660dd84330679))))))) (q (q (q (q (q (q (w 0x4d40cb806b079d 0x6ec2de800d054a 0x2222035c18f003a 0xac44d541359a72) (w 0x1ac5748d570cbe 0x16f4006801d05ea 0x1a7c34684370376 0x202c487861d059a)) (q (w 0x1456d400d831e 0x6ec405800d0142 0x3600e805d031e 0xf3c15889ab032d) (w 0x16f408d82a50612 0x1a3421c82bd1236 0x7600682bf0d3e 0x1760cb83fd1251))) (q (q (w 0xed450f83cd08dd 0x1a7c563861700ba 0x10c05f811b0612 0x246c00e80631cba) (w 0x3415f869f057a 0x12fc518400d854a 0x1a7c208801d88de 0x1ae18a853680bb)) (q (w 0x18c34b8ac500ba 0x18240068021160a 0x74235405d8042 0x3458280630d3e) (w 0x745d6805c803b 0xf3430b405d801a 0x7402e80a187b6 0x16ec02184cc803b)))) (q (q (q (w 0x18545de82e50d2e 0x2845638b05134a 0x17600e800d175a 0x1a5c5dd88170c35) (w 0x3458280630d3e 0x10c165405d80ba 0x7402e80a19236 0x760068b050d3e)) (q (w 0x17648d8e5d0595 0x17434b82a91775 0x34582869f003a 0x109c160882c803b) (w 0x32f401683fd12d6 0x6e40d980bd19ea 0x2c1434f82ce831f 0x130c23642a9801a))) (q (q (w 0x10c01082a907ae 0x18c48d81b3017e 0x740068b050d3e 0x246c02f81608553) (w 0xaa416280f70042 0x34582801d0366 0x3a2c23b41618d3e 0x58415342a98856)) (q (w 0x1a7c0068b051236 0xf6c1e6861282c3 0xe82158c4670fd6 0xace147869f0986) (w 0x171c0bf85e31875 0x1a5c0068b05054a 0x5fe00e81b902c2 0x18c29184c30561))))) (q (q (q (q (w 0x34582818f0366 0xc9400e86970d3e 0x158c0b08bbb02fe 0x1a7c0068b0500c6) (w 0x5845dd817f064a 0xadc5dd800d0566 0xa6a00ec01d02c2 0x2b1c0b0c01b175a)) (q (w 0x343028c7d058e 0x1a7c21b84a9003a 0x241c196803c82ff 0xb1c34b8bbb1b3a) (w 0x1aa01ec1b30586 0x1a7c34682b900ba 0xf417181b3003e 0x3421b84a902fe))) (q (q (w 0x26c2c486b880bb 0xcb429b8489090a 0x2eec6ce890700ae 0x1a7c02e87a30d2e) (w 0xf417181b3003e 0x3421b84a902fe 0x2eec1938d9c803f 0x119c52c80a10d2e)) (q (w 0x12a400681b3003e 0x5fc34f84370d1a 0x16ec1d48df4803f 0x272a01ec0431236) (w 0xccc1ae836b0d5e 0x8448d83470752 0xeb2021c69f003e 0x10c02bcbbb142a)))) (q (q (q (w 0x7c01080db007a 0x10dc346801d001a 0x15e200fc17f0d3e 0x341c2098081080a) (w 0x122424284b300ce 0x16ec19383251b8a 0x10dc25487e90036 0x2fc02b403d8d3e)) (q (w 0x1a340bf801f007a 0x74006869f086e 0x19d424b887e803f 0x18ec444887710f6) (w 0x7c00e806f0c92 0x87c35a403d90fa 0x49466440438a52 0x3c401e80430ae6))) (q (q (w 0x1fa423583450a46 0x18640c7801b003e 0x3400e80570b76 0xf6261869f0d1a) (w 0xc9c3078bad08dd 0x3400e8057007a 0x21ea01ec0670d3e 0x6cc1634043803e)) (q (w 0x8cc1d086d114f6 0x1ae0c7890680bb 0x186449b832708cd 0x2412040c5bb058e) (w 0x13542d4807101ae 0x1d143de81cb08fa 0x203450d87090f72 0x10ac44386e1101e)))))) (q (q (q (q (q (w 0xd4431d88891096 0xccc23384ef0c92 0x183c01083b9068e 0xe0402180810366) (w 0xa94261831500ba 0x246c109831b003e 0x15c035887d007a 0x1a7c346800d003a)) (q (w 0x10e34f8562807b 0xd1c01080f302a1 0xb1c0f084330086 0x3402b803d0c0a) (w 0x58201ec69f003a 0xb04006869f0986 0x1a7c48d8ac7007a 0x135c5da86e08087))) (q (q (w 0x14dc0e088891622 0x7c00e863b09de 0x2bc18a856310fa 0xea41cb868d00d6) (w 0x16ec0218619064e 0xf434f891b0582 0x15c5d6858680af 0xb040218619064e)) (q (w 0x3434f891b0b76 0x1a341538043807a 0xb9429b40578d3e 0x14b4384888680bb) (w 0xb344448b1100ba 0xb0c02b831509de 0x3974062860d0a52 0x10c5dd83ad017e)))) (q (q (q (w 0x3434f868d007a 0xf600f801d0c76 0x37b454a80e90031 0xf541e48bbe8033) (w 0x10a42cb8019177a 0x4440cc82750976 0x10e454a80e90012 0x3401e80631bda)) (q (w 0x1a7c12583be8087 0x240148a1f0332 0x10e45df8a9501d2 0x3401e80631bda) (w 0x37b40748ac70986 0x3401e8063152a 0xf403184390032 0x190c4064019801a))) (q (q (w 0x1d745df83ff072e 0x640e086311112 0x37b407480af0086 0x10e443e8063152a) (w 0x18ec00f803d0842 0x21fa006c00d003a 0x21e200cc87909e2 0x144438015001a)) (q (w 0x18741cb82ec801b 0x10040c585e0802b 0x40c68a81e50d06 0x2f2c3808df710ca) (w 0x171c0ee401d8c9e 0xf655781dc803f 0x21da021c31503b9 0xd842f9887b1576))))) (q (q (q (q (w 0x150418b82150c76 0x220c43f88191066 0x212c26184591112 0x10c00f81dd054a) (w 0x3401e8005110e 0x16dc72e88d680af 0x176015813f0d2e 0x2b6c4e98abb1799)) (q (w 0x50c45584c50ca6 0x319c0028bbb1cba 0x10e45cb805d005a 0x2f4006869f003a) (w 0xf40ee8a230d66 0x21da002c2a5003e 0x287465d801d815a 0x10e400285b70ace))) (q (q (w 0x77400f8043017a 0x15c43e8759054a 0x37ac0da400583ba 0x78a002c00d000a) (w 0x1461d400d8272 0xd2002c6b1003e 0x68c2fe401f8d2e 0x289c0ee40358bfe)) (q (w 0x15c01e800480af 0x160ee85c70086 0x5d42f780cf10ed 0x10e32788ee807b) (w 0x3c41eb80970a71 0x24c2ce8595072a 0x11420e84c70afe 0x299a02bc0130522)))) (q (q (q (w 0x16c6c0405d800a 0x185405d861280b7 0x1c65dd844c80d7 0x20616182710595) (w 0x1fb43da8b1910f5 0x11443e81270d5a 0x26e6998080812f 0x17640df801b1055)) (q (w 0x2c13482388143 0x8bc022801b015b 0x2b200dc3071506 0x6c0df82c301d2) (w 0x11454185d9009a 0x14271822f060e 0xfdc69a867e8037 0x175c3f08d01005a))) (q (q (w 0x1a6c0a081810b6e 0x8bc183827f0036 0xb0c14685d28037 0x8bc18382791582) (w 0x882026c01b124a 0xb2c08e8d010cd2 0x6c026813d0102 0x8bc183827f008a)) (q (w 0xc1c14882788037 0x6e00d804d845e 0x2062ec80a103ed 0x286183829117f1) (w 0x1446d87d511a9 0x34041fb8190815b 0x20ac6ac89250caa 0x28409c81af0232))))))))) (q (q (q (q (q (q (q (q (w 0x204105809b028a 0x8bc02283070036 0x356466887988177 0x1a6c050813900fe) (w 0x204105809b028a 0x8bc02283070036 0xe2c6f78208817b 0x18ec680857f1616)) (q (w 0x68410580bd015a 0x20404d81450142 0xb14166801b008a 0x1411783070176) (w 0x26e09982dc8037 0xc1c11881fd1a02 0x20c00d80450056 0x238c074800a8143))) (q (q (w 0x7e40be82c30596 0x9c050827f0ce6 0xc1c11780450036 0x14dc1c183be8037) (w 0x12ac2ae837116d6 0x17c04d8045142e 0x3a456d86a90016 0x340416182cb049a)) (q (w 0x9c339820103f2 0x6c34880450056 0x8bc183827904fe 0x1340c0400b800a) (w 0x2c117830704fe 0x2c0b684e28017 0x14117830704fe 0xae6f5821c8017)))) (q (q (q (w 0x3404611826d0059 0x2c541817d0c9e 0x1a3c183822f04fe 0x82c6f7400b8036) (w 0x2c2416e83f90102 0x1143278d010242 0x1360998307045e 0x195c680808305b9)) (q (w 0xa4410440838266 0x340429e8b0b012e 0xa04026813300de 0x20c040820b181e) (w 0xc1c005801b0d1e 0x6e002822f008a 0x20c00d865519a5 0x1c1417b400b8016))) (q (q (w 0x8540b28b2c8037 0x22f2026c7ef0ba2 0x2212037c013098e 0xf3a040c0050bca) (w 0x7ec56987a5065a 0x290c091857f131a 0x572041c0450b6a 0x220204bc5a70b52)) (q (w 0x6c3248d730106 0x6e09980810e0a 0x1c1400d897715c5 0x20600288848037) (w 0x4a43db401b8036 0x21ec2158d231b96 0x8c42581270702 0x206443b835102ea))))) (q (q (q (q (w 0x17c42f785db038a 0x2184443864910fa 0x16d4022887f0eca 0x20e00d85e51102) (w 0x6aa04dc01b10fd 0x2b62da80a1949e 0x564998015013d 0x221c68587b71049)) (q (w 0xb6c36340bb90f6 0x1f043d387ad100a 0x189c39d839709a6 0x7fc43c80bb0c3a) (w 0xe0443d842b002a 0x179444085b5015a 0x192443e88330452 0x6c44380830542))) (q (q (w 0x2b6022809b0eca 0x1f043d6879b0ef5 0x18a439d839709a6 0x21f443d80bb0c3a) (w 0x2b43b288870c92 0x21e424f80450e0e 0x17bc43b80230136 0x220401183810b6a)) (q (w 0x6c2f788770bca 0x2eec6218d808177 0x1be4062812100e2 0x11fc6ab802d06be) (w 0x18c14389c70bb6 0x221c43e80150356 0x11404d87650036 0x182405d80ad0476)))) (q (q (q (w 0x5632480830b6a 0x5421580a110f5 0x562da804510fa 0xe0469081a51aad) (w 0x6c04180150a7a 0xf3464c401595c6 0x2b0c20588f90de6 0x6c05a86491a5a)) (q (w 0xcd2038c62b0dfa 0x1924347892104ca 0x20e31586fd0036 0x328c2dd89d7197d) (w 0xbac0ec81d3020e 0x2d4324804501ee 0xf9c038862b0036 0x20c4f886fd0106))) (q (q (w 0x54442401b8c56 0x128a00ac0050036 0x14452401b80a6 0x20e00288b280e3) (w 0x1aa204dc00511b5 0x1438740a1800a 0x2d600288d4815b 0x359205dc00511cd)) (q (w 0x22413f4005800a 0x1a5c2dc817d0b6e 0x266c34b807a8113 0x1174382805680f7) (w 0x1da41c8887c80af 0xbd408d8123017b 0x9f41a886991112 0x11a441b8cf91a4e)))))) (q (q (q (q (q (w 0x1fc2f2888102ea 0x49c58b80050502 0x13b443e40bf88e6 0x33e623813a818b) (w 0x21ea06bc4e910f9 0x1ec44a8c67017e 0x2c5c2f288810502 0x4c06740bf800a)) (q (w 0x319c03d40cf82ea 0xa040028b1700f7 0x20dc1a880bc81b7 0x33e417a869908d2) (w 0x1fc1dd81230236 0x21ec0ba849b01b6 0x2c5c01e888910ae 0x33a01ec281000a))) (q (q (w 0x24e00984c70126 0xa04049803d10ed 0xf605f8b17000a 0x20205acd5d0169) (w 0x362404d404f809e 0x1b637e806c8137 0x18ba05ec5b90891 0x8d406840cf8d46)) (q (w 0x36e25e860681a3 0x271a074c6a519cd 0xa2c1ab40f18ca2 0x3de328884481e7) (w 0x20a081c5b71a35 0xa344704083965e 0x4462638248820f 0xf7a08cc69502b1)))) (q (q (q (w 0x9cc0ce411b96ae 0x21621280848247 0x1d22022c0450539 0x2a34038401b8036) (w 0x49638581ea80e3 0x1e8201cc2830071 0x109422241298862 0x4ee36088c48273)) (q (w 0x44a09ec70507e9 0xa5c03e4113850a 0x2de21580b680fb 0x21f204bc689012d) (w 0x10fc43e413f8872 0x50e6b0887c8283 0x21f20a2c3ab10f9 0xe8c43e41518766))) (q (q (w 0x5762b2887c82b3 0x21f20b0c3b110f9 0x144c43e41658a22 0x60628a887c82ff) (w 0x21f20c5c51710f9 0x155443e418f8aa6 0x6662ac887c8323 0x21f20cec56910f9)) (q (w 0x146c43e41a18a3e 0x69626f887c8347 0x21f2064c0c910f9 0x148443e40c38186) (w 0x6e628e887c836b 0x21f20e0ce5d10f9 0x139443e41cb89ce 0x766275887c83a7))))) (q (q (q (q (w 0x220eec4cf0769 0x133c2994009899e 0x796267857c83c7 0x1920f5c28d09c1) (w 0x16dc08c41118222 0x48e13781228233 0x1aa055c6fd0155 0x1a8c092406b813e)) (q (w 0xe65aa8038824b 0x2da09ec06d0279 0x1a1c04b40b78a9a 0x12f409f8124812f) (w 0x4b40c5859683ef 0xf601e8ae283f3 0x319a063c173018d 0x54c33f805f053e))) (q (q (w 0x2024107816f03be 0x2b441b18013083a 0x8340af875082a7 0x165c0908457011a) (w 0x4b406d8067074e 0xd240a985230042 0x2b440098111072a 0x123c0278127083a)) (q (w 0xba4101408d8102 0x329c34780210c72 0x344423483870246 0x5ec41341218516) (w 0x18d46ad415f8b72 0x95418183870242 0x16dc020802d0882 0x3314091811f0d1e)))) (q (q (q (w 0x89c0af827b04ee 0x13ec21281168243 0x1bf403c81f2822f 0x1d40a684d480f3) (w 0x10ac1ac87950eae 0x32c016407587c2 0x2c243b386f91926 0x36c467c801e8197)) (q (w 0x16e42db8227051a 0x7ee37f87e482df 0x30943318b090095 0x7f638286f68097) (w 0x7fe1aa833911fd 0x72a100cc25039d 0x8263d98a4d1ade 0x82e0e98da703b1))) (q (q (w 0xb2109c16f0d35 0x320aec19d02ba 0x2e0a006c385185a 0x37637e81f301ba) (w 0x32a0cec14303a5 0x2cac0e540cb8096 0x8861968728843f 0x8c620b81910b35)) (q (w 0x8ce1c984031179 0x62e0bf818b0041 0x2e7211ac18f06f1 0x107433d42398d22) (w 0x92e0e081ca8493 0x21ca0cec1810339 0x2502126c85d0016 0x1d3c42383ef16c2))))))) (q (q (q (q (q (q (w 0x99621584991752 0x74a134c0c303b1 0x12c4232426d828a 0x8406181ca84df) (w 0x9ce17c8c4884e3 0x182413ac1450041 0x9d430942778c26 0x9f629e81d284eb)) (q (w 0xfc213fc19903a5 0x12c417c844304de 0xa162dc8a2c84df 0xa6e0a885bb0c25) (w 0x30c14d8af50381 0xa9627d876a853b 0x3ea153c1450c31 0x43c5f040fb868a))) (q (q (w 0xac66fc8080821f 0x444159c1ab0101 0x51a088c2b1029e 0x23e40bb414785ce) (w 0xd24060414f8222 0x14b4034801d0183 0x62408d401d829e 0x36c46c0847b0146)) (q (w 0x3640aa846f068e 0x2c40348177003a 0x44411382810d46 0x760a7852d1996) (w 0x1a8c23786651755 0xca45d540b180d2 0x30603480c08223 0x9a42a089531ba9)))) (q (q (q (w 0x259407384608237 0x9f46ea40e78ada 0x46c3f6895101ce 0x2c40b4816b0d5a) (w 0x2ec040801d1c32 0x23f436b87f10cd2 0x2d32058c6a31a06 0x11c404080b101b2)) (q (w 0x2e0445640b18102 0x4441df40bb92ca 0x2c666580b081b3 0x2d342f282031121) (w 0x325405880810d46 0x2c431588fc8163 0x1a40a38b4c8163 0x2c60588a7b0102))) (q (q (w 0x4fc105820908cd 0x2f7c26a40e78d46 0x10ac05d854d05ea 0x116c0c680088237) (w 0x1fc447e4009835e 0x53e2ee8798828f 0x2ea437085411159 0x4dc135814e82d3)) (q (w 0x13040408411001e 0xcc5fd8069052a 0x2f0c2b641378162 0x254c05d414f85ea) (w 0x1e620c6c1271112 0x53c0c68869127e 0x64c0ab846d068a 0x56c09b81a314f6))))) (q (q (q (q (w 0xcc665829517f6 0x1a8c03481770982 0x32540588081003a 0x4fc073846a803b) (w 0x17940f340338d46 0x20406081aa8163 0x7600e88f90a5a 0x2fac09781890145)) (q (w 0x28e13c827b061e 0x15d2073cb5f0e31 0x90c3b9867d12a2 0x1fc433682cd14be) (w 0x1c2c002805100ce 0x4be189801d105e 0x11ac1df81110471 0x149435180e7025e))) (q (q (w 0x20bc0fb80cf097a 0x15b4238801d0626 0x4bc64040cf8626 0x7429286a30212) (w 0x33e0408471019e 0x63c0cb83b703a5 0xb940d780090586 0x10b2004c0211776)) (q (w 0x10742cf812d0fe2 0x149425e80cf0e16 0x12f406c82ac819f 0x292c351852508f2) (w 0x1494067847917a6 0x12e442940d98d46 0x1bfc3f880ef01b2 0x1a8c0678bd308f2)))) (q (q (q (w 0x101412440cf8a4a 0x4b409587f103ca 0x1494072841d0b3e 0xacc0fb84bd0e16) (w 0x129421b812481b3 0x33e067806d01b2 0x32614e80c91991 0x184a06cc14503b2)) (q (w 0xa3a072c5bb0752 0x5a405d863b05ea 0x33c00e80bf12a6 0x39e0d18a7b05c6) (w 0x51a084c215049d 0x2e9c23582e500ce 0x68c088c6a30982 0xe7426c41258566))) (q (q (w 0x18fc21582650006 0x1b7c41c88411b5e 0xc7c26c412d83de 0x1de403b40038006) (w 0x1e4c00183ef0baa 0x2acc087854f0e82 0x1ed44a887bd0856 0x4b443d81ef0dbe)) (q (w 0x25443f787bd0542 0x1de35687ed0f6a 0x21fc03b80e70221 0x1fb44a880bb02d2) (w 0xacc1ba81270d5a 0x49400e80cf017e 0x4a4481893e80ef 0x44406880f881cf)))))) (q (q (q (q (q (w 0xacc3cc84a70d46 0x33c03b80e7019e 0x1de44480810566 0xec1ac85d50f7d) (w 0x1d0400187150f26 0x211c5598b1911ea 0x153c3a786e50dc2 0x1fb43de89510f6a)) (q (w 0x333c09386ad0fde 0x4c421b8421017e 0x204001c13f00c6 0xa841598375003a) (w 0x222403b80cf0eba 0x68c26080328077 0x1de0a880fa8067 0x2b8c351891516ae))) (q (q (w 0xe04159803315de 0x1ab401d87ed12a2 0x7406780bf024e 0x168c3c983208067) (w 0x10ac5b087bf0e82 0x21ec10b82fb1a46 0x5a443f81ef10c2 0x1ed401988330176)) (q (w 0x1ab43f787ed12a2 0xec1598375024e 0xce00e80cf017e 0x17940a482831101) (w 0x74067803310c2 0xce040803b0566 0x2c6417a816d1719 0x25443da86e515de)))) (q (q (q (w 0xc35681490fda 0x1a6405f8ccf024e 0x10dc09f875d00c6 0x7406780330102) (w 0x222401d82b306ea 0x8b2019c0ff0007 0x1bf44bb8a350e22 0xc06780330077)) (q (w 0x30941fb837a81a3 0x1bf40f980ab12ee 0x1232068c0d10006 0x2d5c37c836b0116) (w 0x12e0658b090096 0x107c39089dd1a31 0x263405281030696 0xcbc18882cd14ee))) (q (q (w 0x25dc32789df1326 0x2fc41986a30dfa 0x10dc025882f019e 0x344019801d0006) (w 0x834538400395c6 0xec4c98b0b0ae2 0x7637e8a350c9e 0x231a001c0030101)) (q (w 0xdea019cd570cc6 0xec0668c25082a 0x50c125403b84b6 0x22e0a081d28097) (w 0x1912065c18f0302 0x672066c07303da 0x30c40540cf9266 0x54417280210096))))) (q (q (q (q (w 0x33e0c080cf028a 0x7a2068c63104e9 0x219a073c425067e 0x90422181970376) (w 0x91a07cc6a51c06 0xb8404e40fb8846 0x6ec2bd409d8d4a 0x27470180f90886)) (q (w 0x16d4352822905c2 0x2dbc17c81c6813b 0x6dc41940f986ca 0x21e4441887b1096) (w 0x4460018ccb01ff 0xe541af89cf0b3d 0x123c0098ad10256 0x66415a4125883a))) (q (q (w 0x1fc407782310b36 0x1c2c0c086d70da6 0x19ec31a834c81df 0x2b44633839506be) (w 0x1c2c24781250026 0x16944514125883a 0x1b643b082e48253 0x18ac385860914f2)) (q (w 0x212a096c5b50c8e 0x260c43c887b019a 0x1fb44a8877f08c2 0x162066c82f000a) (w 0x1c2c35681f1024a 0x4940668888824b 0xc2e8812d0ada 0x44466580050bea)))) (q (q (q (w 0x33c5c08afe824b 0x1b8c29e863b0c12 0x2c7434781250dca 0x8cc33d40cf8222) (w 0x123c0f8841d0026 0x21ea097c6ad0f32 0x3a7c124863b1752 0x29e436c82e501b2)) (q (w 0x33c17a8881158a 0x49409787ed12a2 0xc3858ccb000a 0x18ac58e86930d22) (w 0x2182067c8890222 0x60411c86d9043e 0x132098c62b0e16 0x226c42888af084a))) (q (q (w 0x14f409888331702 0x25443c389830dca 0x14417856d0fda 0x222466587ef0006) (w 0xc092812f019e 0x332c002862b0e16 0x12c42ca404d8222 0x30c0e080090836)) (q (w 0x6040c781cb1b32 0x2658e86910e16 0x26ec5a68c1f04e5 0x1a3c356848f0512) (w 0x1cdc0cd40cf8d22 0x220c22a88328223 0x33c3f7811110f2 0x1340018009000a)))))))) (q (q (q (q (q (q (w 0x265718ccb163a 0x3832067ca77046d 0x63c06580cf0442 0x1c2c66581810282) (w 0x20cc21280488197 0xbf4666887910c2 0x1fb44a8877f021a 0x12641780050ba2)) (q (w 0x222c0e3871701f1 0x4362f885ef103a 0x99c23086951809 0x143c0880d0a06) (w 0x16944414125905e 0x49408684250f7e 0x1402486ad091e 0xc6658111105e))) (q (q (w 0x15b402688890196 0x14aa004cae30012 0x1b9c38583e7006e 0x191c2da812d0c2a) (w 0x2b8c004862b0e16 0x5d420340098102 0xde58e868f1336 0x266c01b830518cd)) (q (w 0xde41d8b1d0d1e 0x266c2f085b70a61 0x3bc20e866b0cee 0x5d40c0870b0da6) (w 0x319c110827e8093 0x1a3c348899b0bbe 0x20ec0c081750092 0xdc6658181019e)))) (q (q (q (w 0x50411a40498e16 0x2b4443b40498092 0x5c45b2881906a2 0x85c2a687ed0be2) (w 0x13c21285a501da 0x20cc430803d10f6 0xc66588791106 0xde0048049006e)) (q (w 0xdc04c88951699 0x125457f40378012 0xde01b8ae28093 0x13621284fd1cbd) (w 0x16201bc0371111 0x2401b870b08d2 0x2b0a004c08115c6 0x127c43f403785c2))) (q (q (w 0x2443f405990f2 0x32e00483808133 0x482067c2270425 0x1dfc00040ed82ea) (w 0x63f787ed12a2 0x960128b550129 0x32c0a080390565 0x150404c409595c6)) (q (w 0x3b405f4095812a 0x14d412a40998502 0xb841148e130342 0x33a065c6a519f6) (w 0x652067c1410d4a 0x5f404481030906 0xbd431d802502ba 0x50404a86e50dc2))))) (q (q (q (q (w 0x21dc1418818804b 0x21ec044c5ef0be2 0x1fb44a88ab901f6 0x2443f800310f2) (w 0x21d443040ed9096 0xfcc63984230196 0xa0405f801310f6 0x17c435688190506)) (q (w 0x25442580ed0566 0x21fc0018879093e 0x32e44185a50012 0x1efc18082250ea9) (w 0x127c211884716ba 0x3b64a8874f0f6a 0x9406788950291 0x1b8431f80ed10f6))) (q (q (w 0x1fbc3f689510dca 0x21fc0018879012a 0x97444185a50012 0x26440c40258196) (w 0x9415985f10d5a 0x21e443f849f0196 0x9657180090006 0xa642c080470061)) (q (w 0x220c00c8085093e 0x1f3c3a7887910fe 0x1fd44ab87bd12a2 0x2400187ef0fda) (w 0x21ea018c025012a 0x98c12f82830552 0x1ab417a8d111096 0x1e7c17f8034810b)))) (q (q (q (w 0xe6c20780fd10c2 0x16042c185cb05c2 0x39c48f872709a6 0x1ef439f87cf089e) (w 0x204409c87ad0e8a 0x2144b2880f101a 0x206414080bf0d4a 0x16942f888810d5a)) (q (w 0x10942f2849f0bde 0x21fc44180190566 0x254012803110f2 0x6644480090006) (w 0x961158e8104ad 0x220200cc0190101 0xc643f887b1b5e 0x10944b284f11425))) (q (q (w 0x7447408258806b 0x38d40da80d10362 0x18540a2822b11f2 0x191c2da897f0536) (w 0x2b8c35280190c56 0x261c0da804a810b 0x9dc5dd82e5058a 0xa6c0648a7f013e)) (q (w 0x191c2da8613028a 0x204ac0190c56 0x21fc42588610a96 0x118457780cd08e6) (w 0x17d42e880950ada 0x1ab43f689510032 0xc0048085017e 0x1c2000c88915c6)))))) (q (q (q (w 0x425187490046 0x23c00480190006 0x425187490046 0x600c80090006) (w 0x840b081b504d1 0x50c18281b3005a 0xb9440582c50592 0x50a042c7d9045e)) (q (w 0x6840a280d9177e 0x21631580c9010a 0x1a940b181a51c69 0x11a43098149028a) (w 0x2b8c31586470b6a 0x24000808510c2 0x46a000c0810032 0x254c3f7887b0f7a))) (q (q (w 0x2b8a042c7490d5a 0x240018085013a 0x300427782e10002 0x2472042c0190c56) (w 0x1f340c18671159a 0x3a041e685bb01ca 0x95407a815503c6 0x21414082b111ca)) (w 0x1a9400080090006 0x18ac01b8c0105c2 0x218444482290032 0x858102))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17047724122),(1,2072789),(2,12215287865),(3,123159329726664),(4,17047724257),(5,1148556459149582519),(6,70729097265500169579045018),(7,8117540287063193460898),(8,29017651170518961222033452),(10,2089195),(11,229256563482677),(12,17047724266),(13,8265096208759537999961),(14,77078356093388578629271721),(15,1040456320841851048),(17,129208120172745),(18,9002884907465188868258),(21,1711496516294647899),(23,127008761438399),(24,14094348423388057297003),(25,9445881510652963971259),(26,38386973850990726257082430),(27,1153060608666984629),(28,127008023134409),(29,633902378470208089328860078266),(30,12080586809),(31,9445804952208749117608),(32,127008827957397),(33,1153061707843379383),(34,9408938459267593593013),(35,13909417042062166655007),(36,1035945570160287829),(37,8191345267310241005658),(38,12544195846072802123805),(39,14363033689),(41,1008924527521357993),(42,25692477869176789232009237),(43,9408974508406517194921),(44,123159530381401),(45,63475763668198435629252758),(46,16912810108),(47,117111008805013),(48,959373384130732181),(49,14295916706),(50,1008923428009713833),(53,8781713157805590405275),(54,140204712927415),(55,69521536626559030136479913),(56,15436775508),(57,767559397573095418553797328927),(58,2121229752659214568640411246865997993638615450919427620887),(59,71032915257503700668145754),(60,140204712845495),(61,1040432681274646686),(62,557138005263550230214252765273),(64,120),(65,14362673238),(66,1144053405788315706),(67,968380583385489559),(68,15503908985),(69,999920077985366106),(70,1040449175157022809),(72,1148544913673625768),(73,8523409182483239329961),(75,465557787540856938013341818338611957055516),(77,1135030265761988697),(79,1071986469458370723),(80,138554908508340),(81,42373686081012660804066724775032176788),(82,1148544913002537126),(85,1148557008704037033),(86,141304291885280),(88,126452293902426),(89,208915598319661),(90,1053958874459881561),(91,103670074919330373360607317),(92,1013427026294882473),(93,14094321396286896169022),(94,1040449724912836771),(95,123157382897721),(96,990909029768831157),(97,102814874558554),(98,999914579554418778),(99,1040440377319170206),(100,1062978717226328154),(105,8117526762517664342170),(107,999920077112557658),(108,71335294317885145298198618),(109,1013427024684040328),(110,77078356106899379390472375),(111,9003002018649833898070),(112,1148544910854889641),(116,140754468700341),(120,127008761307337),(121,824258248953847944),(122,9335047897981899915421),(123,1153051262482768073),(124,8781690634309157331113),(127,8634040113376775274617),(128,140754602877115),(131,1013420429359358121),(132,1035927977973948467),(133,492747146377226122766426051674968863113244),(135,12617969311018801160223),(137,115463853326546462927396911),(139,1032513932521261816586825326677),(140,1040456322989596868),(144,8523301086746266476710),(145,1040455771555815575),(147,123159664599129),(148,128657088340052),(153,17114603707),(154,9371508998777810174012),(157,14020579461491594338364),(158,9408979015306290086057),(159,14295916634),(160,14430134362),(161,14161297498),(162,129206375243866),(166,12617996333166656446483),(168,129206240960602),(169,69823768090472635128193193),(172,113813212455002),(174,122609976328282),(175,1040432681274720419),(176,129206509461594),(178,123709890928730),(179,1153061707440644271),(180,14094321396286896324699),(181,126458870571104),(183,127008828219573),(188,129208119845033),(191,123709890863194),(194,140754603122919),(197,123709890592858),(199,123710025162842),(200,123710025097306),(207,4464553466435654311989),(211,12544348968460132958285),(212,1693452427213086808),(213,1638521),(214,1157554312018534575),(220,121510330343514),(225,1040456322922045591),(226,15772475558),(228,9408879927867479834798),(229,999920077649428570),(230,2435204423603860971538),(231,104465887043743),(233,999920077649821786),(234,1416267481396513542438483257125509646218674204),(235,1040450275071565960),(236,990907380299677786),(238,927853687049044059),(241,8265136757101452034139),(245,824258248282710152),(249,140204712902839),(250,1153061707843240111),(252,8302034751047790207066),(253,1148557008704381118),(254,1148548761964232878),(255,31133308257342108713263171),(256,1148531166959542431),(258,140203236073635),(259,38094199978327063972382305031269435786983974862866),(270,1711491012092592219),(273,227054654545955),(277,13020602547),(281,72241804197143180798926984),(290,11363640236558076231700),(291,8376949639651592794768331418034206),(292,1153052362330087625),(294,9408974513349151113270),(296,846777897163456660),(301,140204712976574),(306,520008283728179409310059735687137512194114),(308,8117513259417175564378),(310,8670969634721139105882),(311,1040455223410540706),(312,67103500501872435883507802),(315,71939794188743396600021082),(321,127008023060649),(322,130857387237539),(323,1040455773166674121),(324,1103508916796055753),(329,7140210394950764425551133496877122),(332,1531277205727518793),(335,68010047220550132426768520),(337,1148536115969843381),(338,4612172461069321281586),(339,8707921672961913077850),(341,1040455772226904222),(343,945889557857490451490035671095),(360,4464548965035050205204),(363,15772475590),(375,14228742341),(384,2877975834164675854366),(390,2089050),(398,12617996333166656790595),(407,140754603065503),(417,7564070400960079577224),(423,138551887888505),(429,8523328119890110709896),(435,140203236450487),(443,102762089251004096147169351),(446,123156577591392),(448,15034138719),(450,846779546430947482),(452,465523227511554482182720107717173505802270),(453,1008928926440472727),(477,855784545857093791),(482,4612231001816760426552),(497,38387490431875784340914204),(498,9445746397715535306924),(505,828761848849703048),(518,69822255308822209512153254),(520,1022438076189417620),(538,77077654918930103683768474),(555,122608902586519),(558,110513200947369),(564,129208119910569),(575,9408879932265459048623),(593,1008922878186299481),(643,208915598680141),(646,1711436583582212125),(657,123709890928812),(659,8302007727800892956829),(673,138552692940891),(679,15237582610421116452943),(687,8523323608043005337778),(694,139650460467263),(703,140202833862830),(710,127008023044247),(713,15237582628563058335823),(735,117661972283475),(756,140754602877135),(765,130857387614403),(769,1076483471210889374),(798,8154032906459023130686),(802,4095654622004349616158),(816,70729097265498519908925594),(900,4686036005155095937084),(905,213310356422684),(911,129758144553130),(913,3449209),(921,116561655308372),(922,217708402933788),(923,127008694264009),(927,3416427),(929,227055728476210),(930,231453774987314),(932,123159665344601),(933,3858494442074848869453247879760616882411470866),(935,210015244501039),(954,3416373),(955,3449141),(959,3383607),(966,1148544913740849353),(968,3252549),(972,15436415097),(982,3449173),(983,37782916796577929981739082),(984,1040432131384615062),(986,3383639),(988,3449175),(989,3383643),(990,3416411),(991,229254751731762),(995,963872587053187123),(999,3514721),(1000,73751264213560905136619668),(1001,3416421),(1005,69521204585165703364550825),(1011,126456320434234),(1016,16980484252),(1022,4612231013361833705528),(1023,130857387475139),(1028,8523368656685273522371),(1029,1058449279075770522),(1041,1878069770197860437),(1044,121509458256066),(1047,102266796671027),(1048,76773726363573865208463530),(1053,1376377),(1054,1008908583192756275),(1059,115465033918149040544563231),(1082,4685914399168258334775),(1095,1040450275608412329),(1098,127008022913193),(1108,127008023060663),(1112,633893310382795286448174571714),(1126,1711436583984865309),(1140,12618469232568276025431),(1144,77077802691061421352493225),(1146,215509513912350),(1152,9408879919618994905257),(1156,216059135492124),(1162,1099007517198532786),(1166,15436677241),(1170,138554371817629),(1180,11363757331797856657444),(1183,1040449725718405270),(1192,3383679),(1195,3416405),(1200,9445746397715669524640),(1209,3136257265096450080786),(1210,3416445),(1216,855787295844245658),(1219,1144036913717887150),(1222,113262516822174),(1230,3121493),(1258,1067481769648562348),(1261,15503581347),(1268,213860850753570),(1280,12986944727088997507152),(1300,1040453574143418569),(1306,140204712976606),(1309,828758550046359688),(1320,15705358435),(1326,116559507824724),(1333,1153061706299465897),(1338,1144036913717919918),(1350,126458065264724),(1351,1071985919098724554),(1356,1071983720075436227),(1358,1711436585126076507),(1372,1720444883153903647),(1373,1071983719337337033),(1379,15906726044),(1380,963886874597425235),(1384,123708548628649),(1391,8523251548799699968169),(1393,1884281),(1398,139650191056955),(1399,1720477324451766366),(1400,1035950524204638402),(1407,126458199482454),(1420,12617996334815991488534),(1423,4464553466435654320178),(1439,128657222557782),(1446,13423149177),(1451,13020618931),(1456,12618072894360322195535),(1458,1693419986049638456),(1464,12544348970109601751060),(1471,12618117935304666701846),(1472,1720444882751512638),(1473,1153061708312830135),(1492,1720444884026613847),(1493,130305551278274),(1501,13020651699),(1502,112162871140533),(1533,959370086871089316),(1541,4612172439626495467540),(1545,106390158162085375443140688),(1549,8781690634857973399710),(1551,127008761045161),(1555,69823804871354847736512678),(1558,846779546229661850),(1587,16040911006),(1588,8376949635118416150647697652203550),(1593,8523224523902394065032),(1595,97318457401512),(1623,1860126296564482142),(1633,1148544912465666214),(1636,16040943774),(1637,16980385973),(1655,1148557008301646014),(1656,8781708641010212880551),(1662,1071986467646333097),(1669,1878069771338784859),(1681,12618117935304666701894),(1688,117659959255191),(1694,1711491017931202668),(1695,841876001768709347782824009796),(1698,9372081019710214209631),(1718,128655343509562),(1728,63475763668198435427893396),(1736,9003006503005659103389),(1737,1135024768069632083),(1743,208922913775708),(1744,128658296479850),(1752,106664910143639),(1759,138553901154425),(1763,9298194964216057405525),(1764,9298167937128117018710),(1771,102266662002749),(1781,15704498285),(1788,100066833408057),(1792,138554169589859),(1805,139653412798585),(1808,4686036005156035461182),(1811,71637525696215513090637978),(1824,963872586918969395),(1829,1860040527677186101),(1836,1013420429225042077),(1842,1711496516295360637),(1856,106664775925909),(1862,12214296627),(1863,9002826357371229806740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457642 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x31a2047c54110fd 0x10942f284f1008e 0x1ab43f6887910fe 0x17d40478059008f) (w 0x160408889000a 0x150401a85c310e9 0x21e4212887f1096 0x204576888900b2)) (q (w 0x240018005010a 0x2062000c0010032 0x17942f8888108d2 0x604080010032) (w 0x32002c00310f1 0xdc3f88d9101d6 0x3a435282e10452 0x206400e8ae28013))) (q (q (w 0x2466580010be2 0x112004c0010dfa 0x36352800105c2 0x179440e80ab1141) (w 0x6600180010be2 0x17bc431803b0fcd 0xd600080790dfa 0x89419c80d50399)) (q (w 0x88c227845109aa 0x1fb44ab87bd0f7e 0x180a01bc5a50fde 0xf4c33d86550402) (w 0xa0407a87f103c6 0xc3401a80370d5a 0x7cc29e82270476 0xc36e80790b7e)))) (q (q (q (w 0x437e80e909de 0x332c004800d0032 0x224c01d8da08033 0x1bf403c80190bde) (w 0x332c004800d0002 0x2400a80008013 0xc741bb80748013 0x14fc6918b7f1402)) (q (w 0x162006c4f1089e 0x20400480031996 0x6637e81008013 0xce37f803303f5) (w 0x4f401ac0911699 0xc42019c0010066 0x8cc3ed81fd0052 0x4c263841d14d6))) (q (q (w 0x1bfc0998799123a 0x64014c0330002 0x258448e40378002 0x59c01b8311022a) (w 0x1bfc014855d19de 0x403680330002 0x85442540298102 0x20cc35687ef0f7e)) (q (w 0x1b742df8009017e 0x28d2019c0030002 0xcc2d0825b005e 0x2d32017c0010052) (w 0x17a4197898d014a 0x96c3278019003a 0x401780290dfa 0x76014800300b2))))) (q (q (q (q (w 0x1fbc52881090f7d 0xbe2df80bf0d5a 0x29443df8019105d 0x109405f86ad0fde) (w 0xa400e802f000a 0xc36e80091066 0xa402c8001061a 0x15412240058006)) (q (w 0x400a80048033 0x2e0c01d8b4c800b 0x1bf403c864f0156 0x7600080050052) (w 0x81a017c003151a 0x21b4278829903fe 0x85c41e821b1c82 0x294406e853d0f7e))) (q (q (w 0x109400a807903e6 0x20cc4ab830d009a 0x1fbc00280010012 0x7435687ed0f6a) (w 0xbc0148009017e 0x6c1b387988013 0xc00280090e92 0x1e32000c0290002)) (q (w 0x202001c0390d2a 0x109456440018002 0x2654c8bba800b 0x91a00ec13f00ed) (w 0xa621189511572 0x172017c4691699 0xa4404940338002 0x40cf885d006f)))) (q (q (q (w 0x38040008033069e 0xee0008833116a 0xde41d803701fd 0x1ff41dd83051bad) (w 0x3fc148817500f6 0xec6f58037169a 0x63c0a08486806f 0xcc141834e8077)) (q (w 0x208c3f740458002 0x163401d86ad009b 0x114258883b111e 0xea01bc03d006e) (w 0x21342c68215054a 0x17c440d8895111e 0x225c05a8deb0b4a 0x123c250804f0e6e))) (q (q (w 0xde0008833006e 0x5ec5ab81431229 0x16d42ed81c506be 0x23a42ed403b8c8e) (w 0x11632385b50076 0xd7c1778a8f0699 0xcc0098ad1072a 0x191c2da84c7083a)) (q (w 0x156000834f006e 0x11a401d804d0351 0x23d4089884a809b 0xf142c988471212) (w 0x1ed43bf89510846 0x1434444805d90f6 0x1fbc3f689750166 0x284026803d0d5a)))))) (q (q (q (q (q (w 0x402a8833006e 0x1340178036809b 0x2cc02e87ec805f 0x1ab43f789750a1a) (w 0x67c0398096809b 0x16fc42f81a7042a 0x2cc286804d116e 0x255c4ba877f0f6a)) (q (w 0xf435687ef0fda 0xbe01780551066 0x191c0bc828504dd 0x1cdc01b8b4d009b) (w 0x156027802f805e 0x1cdc02685f11035 0xdc01784a100aa 0x27542ca402f90f2))) (q (q (w 0x1a0c33d857f03b6 0x54263841d03ea 0x1efa01bc7050c9e 0x21da026c0171ada) (w 0x20bc02687ef16ca 0x1c1409980150086 0xc342128037007a 0x1fb45b2404d9066)) (q (w 0x380443988971c96 0xc34212804d0002 0x20cc01e8133002a 0xdc399802f006e) (w 0x2da017c081005e 0xee01d804509f6 0x2b8a022c0011b7d 0x2b1c064402f805e)))) (q (q (q (w 0xbc040404d8186 0x34fc01d8dc8805f 0x6201dc8a90002 0xe2200cc5a7034e) (w 0x1d3c0148593108e 0x25446a28d93116a 0x237c35687ed0f6a 0x15614180011192)) (q (w 0x6634385a90031 0xb446f5823f0ff9 0x410b883d10e6 0xdd402a803280db) (w 0x17202ac5d1005e 0x25cc444844f0076 0x1fb434582190436 0x8c4ba850d0166))) (q (q (w 0xee35687ef12ae 0xec00c8b1f10f5 0x34f40598deb0046 0x255c41980a100aa) (w 0x1ab43f7877512ea 0x665718001005e 0x854036800b10b9 0x10940158e010f7e)) (q (w 0x25d400c830d002a 0xbc41986ad0fde 0x21e401780590002 0x660d5802f017e) (w 0x202017c1410071 0x21c63340198032 0x104460f403b927e 0x7e406d806708ae))))) (q (q (q (q (w 0x2b441ca83490042 0x10740b2801302a6 0x2aec09340558972 0xe202ec7230d5a) (w 0xec07c4039886e 0x12e420e8809017a 0x19e00088868077 0x153c423874f0c89)) (q (w 0x2544215854d1752 0x13bc06f406d8f6a 0x24fc1448d9f0082 0x11cc0118287094e) (w 0x21ec046806c8083 0x1ce30f806d8ba2 0x2ea45c0810f07c5 0x23427f806d0856))) (q (q (w 0x254403986c310f6 0x21dc05988cd0f6a 0x6aa036c9750bde 0x1b600c806d0076) (w 0x1ce0938c1310fd 0x1cc02080070c25 0x16d4323867b0812 0x2b410e802b0c3a)) (q (w 0x1fd44ba87cf00da 0x20cc00c87ef0fda 0x1e00080671076 0x1c356808d1075) (w 0x21da020c5ef10ee 0x20ec00c80410076 0xa0c43b403b8bde 0x1ab42f7803b024e)))) (q (q (q (w 0x1e444883b000e 0x15143c8831d0525 0x38c1e180110e6a 0x8f44f487be8023) (w 0x57201dc14b0b8a 0xd9449f81c3018e 0x31da020c2871452 0x1074124867f035a)) (q (w 0x1b62da86470c2a 0x15600c80550355 0x16942e7803b0e25 0x21fc44180110a0e) (w 0x367c3fe82d910f6 0x1fb43da87d31bd6 0x25d405987f50f9e 0x4609386ad0fde))) (q (q (w 0x72c030838b1b01 0x9dc035809f0372 0x191c2da813f01ee 0xb34713401d803a) (w 0x1ff40dc82690186 0x2400e861d158e 0x218400885b50c8e 0x49c35687ef002e)) (q (w 0x4fc22583750082 0x20cc02a80ad0356 0x1c03380010032 0x225a003c8891076) (w 0x2600085ef006e 0x1efc72582150499 0x10ac35687ef0fda 0x225c47888b50136))))))) (q (q (q (q (q (q (w 0x380401980090bde 0xc3400c864f002a 0x2600080071066 0xaa008c035000d) (w 0x200200bc30d002a 0x2d34327801700ba 0x2400380190022 0x766eb86c48023)) (q (w 0x10745d585fb1119 0x10ac107867d0d06 0x11ac23687450a46 0x302c49c80510b8a) (w 0xdc431402b8eee 0x1c8c356848f0056 0x18c417801d1002 0x8146f58043030a))) (q (q (w 0x193c00a81330e0a 0x17bc0088833061a 0x7600c80070012 0x307c08c88290821) (w 0x17ec47881c900be 0x1c8c356848f024e 0x5c102880100c6 0x7400380190c9e)) (q (w 0x179444080090022 0x260008638800f 0x2b2008c00105e1 0x449240178002) (w 0x760008dc68033 0x2a015c0010a85 0x402b400b8002 0xce234803e8003)))) (q (q (q (w 0x220a003c0070101 0xbc25140318062 0x1074037402f8e92 0xee0b98a3a806b) (w 0x1a01fc4f5113d 0x9b2003c081007a 0xbec372403d8282 0x13ec44f40418aa2)) (q (w 0x9c2021ca9d0d86 0x5040c7818b007a 0x15611580b8807b 0x3a02bc07d15a1) (w 0x10a007c0070972 0x1a02ec7ef12ea 0xf94458405f8546 0xe5419283f30afe))) (q (q (w 0x131c568801314d6 0x1c14b8705083a 0xa340af87d080c3 0x1a9c113806500d2) (w 0x2b8a031cae3000e 0x191c019406b9152 0x34f430e8e650b6a 0x49c35687ef12ea)) (q (w 0x5c571806300d6 0xe601c8ae28067 0x1fb44a8838115dd 0x18e44481270d5a) (w 0x1ab201cc0330072 0x3994400872300b2 0x18c01c8ae30046 0x17435640238066))))) (q (q (q (q (w 0x1ab400181268067 0x37ac10e88010e46 0x8c00a830d15c6 0x5d414581208007) (w 0x38844444023800e 0x1ffc6f5863b0073 0x3a04277835f05ae 0xbd453a80a70b2e)) (q (w 0x9c09581cf00fe 0x131c14682ab02be 0x89c001841d02de 0x2972013c00715c6) (w 0x1904085405d89f6 0x10421181d50e9e 0x218416a887b10f2 0x1fbc3f689510e7e))) (q (q (w 0x1063fe80e30d5a 0x107425c880900a9 0x319c67e802c80ab 0x2b8c02a800280c7) (w 0x2b1c0364055800e 0x1c25c813f0a4e 0x3c40ee8cf080d7 0x18b45638527038a)) (q (w 0x16d420e84b91012 0x1ac03680070c8e 0x8444ed800e80d7 0x8ac3538e8f0a46) (w 0x1a420e84b91012 0xb3409a4069800e 0x14f408e80d300df 0x148c06085970042)))) (q (q (q (w 0x1ce003812b0972 0x55c29e806f17f5 0x1c25c800f0b2e 0x3c2778038801f) (w 0x18ec633812b00e6 0x202411580690cfe 0x15b4003841d0972 0x9c02a806b1bd6)) (q (w 0x82007cae30006 0xe600385230182 0xe40ef81e117f5 0x1ac0078019000e) (w 0x12e4404822b00aa 0x1c001841d15c6 0x18c740829e801f 0x2b4463981d706be))) (q (q (w 0x107426382970026 0xc5718019800e 0xc72c8ac68073 0x2202ac0070072) (w 0x4c1f9839507b2 0x1c20e84c7052e 0xc01c80550013 0x1b0c02088888073)) (q (w 0x1ab43f7888312ea 0x25445c080828083 0x367c02ac7fb1112 0x37ac020406380ba) (w 0x1cdc0318041809e 0x1b400780270ada 0x18e57180030072 0x13c3568caf0fd9)))))) (q (q (q (q (q (w 0x1a656381f90a7a 0x1a402e80550d85 0x131c020861d0ada 0xe457180630e6e) (w 0xc20e8027001e 0x25d401586c2804f 0x9c02786ad0fde 0x2b8c00780030e6e)) (q (w 0xc01b80630c3a 0x13ec01f400395c6 0x19c00181aa801f 0x9e02b80068007) (w 0x1032015c16f184d 0x20ec003822702ea 0xde001828115c6 0x34f4732861d0e3d))) (q (q (w 0x2bbc0de880d12ea 0xe0401d8c7307e6 0xa0414180650026 0x1c0018df900ce) (w 0xdc4448ae30356 0x6456380088073 0x6ac004c0071cb2 0xdc57180391bf2)) (q (w 0x56406b40198006 0x2bfa01bc17f0322 0x10541c783511a46 0x4c22e81eb005a) (w 0x2a3422783370f72 0x399440087ad1202 0x194002800f002a 0x6402f8127061a)))) (q (q (q (w 0xd0c6d84039800e 0x8412880a300fe 0x4600382270022 0x144008803902d5) (w 0x20043d68a8d16e2 0x49c032830d1cca 0x17c480801508ba 0xa041f980f30032)) (q (w 0x11400380130006 0x4600380191202 0x6448e80e1000d 0x62008c0110073) (w 0x601c80110002 0x29441528e8d10c1 0xc340338deb00e2 0x3442740118032))) (q (q (w 0x2c64130810510aa 0xe0426a80590f8e 0x140018067001e 0x1d2a006c019061a) (w 0x1d0c0948b3f029a 0xe0400284d5001a 0x1f3c00885d10506 0x20143d687b90f76)) (q (w 0x16400788010ff6 0x1846f58065043a 0x19c00c830d002a 0x6ac00383750002) (w 0x3c4187855e8003 0xa043cc801f0556 0x400c8df9044e 0x45a680070006))))) (q (q (q (q (w 0x18ec29e87088003 0x36433d80c509de 0x4026862d028a 0x41668bbd0832) (w 0x14f431e4003800e 0x19ec06281d90c3a 0xb4664841502c2 0xc4c082f5060a)) (q (w 0x360038001009a 0x463fd89510061 0x367a00cc5e50039 0x2c400b800d0022) (w 0x3cc0a18a8d0032 0x4c029802308ba 0x5aa006c00700ca 0xa9a008c49f005e))) (q (q (w 0x202c2de8bbd0c5a 0x4454640198376 0x19443c4011805e 0x16c13b401d800e) (w 0x183c30881510c16 0x261c18c80c5023e 0xc1c28c2d1302 0x402682290286)) (q (w 0x40268019000e 0x211c1804003800e 0x1d3c21180290b26 0x254443d887f0dca) (w 0x20043fd83810f72 0x6fc41882cd0276 0x2b8c141803b18e6 0xa84008801d0006)))) (q (q (q (w 0x19400b80010452 0x3414b801307e6 0xaa001c889000e 0x8a448e8adf02ea) (w 0x3600382970002 0x48a001c0030355 0xa5c56f87b102de 0x41c0064011800e)) (q (w 0xd2006c0070006 0x2401e804d006e 0x4c1f98e590042 0x12200bc007052e) (w 0x8a405c8a8d004e 0x6600380090002 0x1b1200fc18f0115 0x2bfc2118453133a))) (q (q (w 0x8a405c8a8d0032 0xe5419b80090002 0x37ac00984c7083a 0x94c02882cd000e) (w 0x34c40aa86910152 0x2bc401b804b03a6 0xbbc00b801f006a 0xe5401083250316)) (q (w 0x107472c8ad107e6 0xa5c0098009098e 0x411480030172 0x19c0d58007001a) (w 0x7bc2f283888007 0x5a42a6884716c2 0x203470d80050176 0x2a344118aff0f6e)))))))) (q (q (q (q (w 0x97400d801100a6 0xc03283750002 0xabc4254005800e 0x45c3db880d10f6) (w 0x17d40938541008e 0x21ea006c6470b6a 0x1edc406839d04ca 0x37ac68587af1106)) (q (w 0xa0c43f8541001a 0x7421285e515c6 0x2224003806506ea 0xe0d58003000a) (w 0x6ac001800915c5 0x2b8a001c83b00ce 0x1940d540058112 0x2a741be4009800e))) (q (q (w 0x37e435687ef12ea 0x4005830d0012 0x49c00180151bd6 0x61c0124009800a) (w 0xd0c3478cc306b6 0x10d45de8c1b005a 0x13541f980af0cc2 0xe043dd82050026)) (q (w 0xcc3fd82811bf2 0x3c2df80430356 0x14093847f0012 0x8a46f58ae30c9e) (w 0x54005830d0dba 0x19c00380010006 0x20400180010266 0x0)))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h50 h52 h58 h59 h61 h64 h76 h96 h114 h120 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2457642 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1155 71),(R u71 Z2002 71),(R Z2724 u61 61)⟩,⟨⟨(R u76 Z507 76),(R (R Z4096 u32 32) u96 96),(R u76 Z507 76),(R u76 Z507 76)⟩,Z1375,Z2203,(R u120 Z2909 120)⟩,⟨(R u7 Z694 7),(R Z1555 u32 32),Z2339,(R u120 Z3295 120)⟩,⟨(R Z947 u67 67),Z1827,(R Z2456 u64 64),Z3574⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4039,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1232 57),Z2064,(R u50 Z2760 50)⟩,⟨⟨(R u76 Z570 76),Z4117,(R u76 Z570 76),(R u76 Z570 76)⟩,Z1428,Z2237,(R u121 Z2976 121)⟩,⟨(R u71 Z730 71),(R u1 Z1656 1),Z2365,Z3331⟩,⟨Z1004,(R Z1875 u5 5),Z2488,Z3692⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4058,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1291 u58 58),(R u121 Z2104 121),Z2821⟩,⟨⟨Z613,Z4139,Z613,Z613⟩,Z1471,(R u76 Z2264 76),Z3158⟩,⟨(R u65 Z834 65),(R Z1715 u2 2),Z2385,Z3385⟩,⟨(R u6 Z1063 6),(R u6 Z1918 6),(R u52 (R u50 Z2542 50) 52),Z3737⟩⟩,⟨⟨⟨Z454,(R (R Z4077 u32 32) u96 96),Z454,Z454⟩,Z1325,Z2161,Z2847⟩,⟨(R u6 Z651 6),Z1514,Z2311,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R (R Z897 u66 66) u114 114),Z1777,Z2416,Z3469⟩,⟨(R u70 Z1103 70),(R u7 Z1965 7),(R (R Z2645 u116 116) u123 123),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),Z2011,Z2733⟩,⟨⟨Z516,(R (R Z4101 u32 32) u96 96),Z516,Z516⟩,Z1390,(R Z2220 u123 123),(R u57 Z2927 57)⟩,⟨(R u7 Z701 7),Z1575,Z2345,Z3302⟩,⟨Z980,Z1836,Z2464,Z3593⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4045,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1249 121),(R u57 Z2074 57),(R u50 Z2771 50)⟩,⟨⟨(R u76 Z577 76),Z4122,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1445,Z2252,(R Z2998 u114 114)⟩,⟨(R u76 Z766 76),(R u65 Z1675 65),Z2369,Z3339⟩,⟨Z1031,Z1884,(R u57 (R u50 Z2497 50) 57),Z3707⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4063,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1306,Z2112,(R u120 Z2834 120)⟩,⟨⟨Z622,Z4145,Z622,Z622⟩,(R Z1479 u125 125),(R u76 Z2268 76),(R (R Z3183 u58 58) u61 61)⟩,⟨Z847,Z1730,Z2390,Z3412⟩,⟨(R u6 Z1076 6),(R u70 Z1935 70),(R u50 Z2548 50),Z3758⟩⟩,⟨⟨⟨(R u76 Z463 76),Z4081,(R u76 Z463 76),(R u76 Z463 76)⟩,(R Z1345 u59 59),Z2165,(R u120 Z2887 120)⟩,⟨(R u70 Z667 70),Z1526,(R Z2326 u125 125),Z3245⟩,⟨(R Z924 u3 3),Z1784,Z2421,Z3512⟩,⟨(R u7 Z1126 7),(R u7 Z1973 7),(R u52 (R u50 Z2651 50) 52),Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z3885,(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,(R (R Z1210 u72 72) u96 96),Z2038,Z2745⟩,⟨⟨(R u76 Z557 76),Z4107,(R u76 Z557 76),(R u76 Z557 76)⟩,(R u76 Z1409 76),Z2224,(R u121 Z2933 121)⟩,⟨(R u71 Z714 71),(R Z1581 u96 96),Z2356,Z3317⟩,⟨Z989,(R Z1849 u116 116),Z2472,Z3635⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4049,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1257 121),(R u57 Z2081 57),Z2787⟩,⟨⟨Z590,Z4127,Z590,Z590⟩,(R Z1454 u61 61),(R u76 Z2256 76),Z3091⟩,⟨Z792,(R u65 Z1684 65),Z2376,Z3372⟩,⟨Z1037,Z1892,(R u57 Z2505 57),Z3713⟩⟩,⟨⟨⟨Z421,Z4067,Z421,Z421⟩,Z1316,(R Z2140 u58 58),(R u120 Z2838 120)⟩,⟨⟨(R Z631 u69 69),Z4156,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1487,Z2283,Z3200⟩,⟨(R u50 Z860 50),Z1746,Z2401,Z3424⟩,⟨(R u70 Z1089 70),(R u70 Z1944 70),Z2594,Z3763⟩⟩,⟨⟨⟨Z490,Z4087,Z490,Z490⟩,Z1356,Z2169,(R u120 Z2894 120)⟩,⟨(R u70 Z674 70),(R Z1531 u96 96),Z2330,(R (R Z3258 u123 123) u125 125)⟩,⟨Z929,(R Z1795 u67 67),Z2427,Z3546⟩,⟨(R u71 Z1139 71),(R u7 Z1978 7),(R u52 (R u50 Z2662 50) 52),Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4035 u32 32) u96 96),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1225 57),(R u120 Z2049 120),(R Z2751 u125 125)⟩,⟨⟨(R u76 Z562 76),Z4112,(R u76 Z562 76),(R u76 Z562 76)⟩,Z1416,Z2229,(R u121 Z2944 121)⟩,⟨(R u71 Z723 71),(R Z1585 u96 96),Z2360,Z3321⟩,⟨(R Z1000 u116 116),Z1860,Z2484,Z3665⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4053,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1263,(R u121 Z2096 121),(R Z2804 u114 114)⟩,⟨⟨(R Z602 u5 5),Z4132,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1460,Z2260,(R Z3101 u123 123)⟩,⟨(R u65 Z824 65),(R u50 Z1701 50),Z2380,Z3378⟩,⟨Z1045,Z1905,(R u121 Z2529 121),Z3719⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),Z4072,(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,Z1320,Z2155,Z2843⟩,⟨⟨(R u6 Z642 6),Z4161,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1500,(R Z2302 u61 61),(R Z3208 u125 125)⟩,⟨Z882,(R Z1769 u3 3),Z2412,Z3441⟩,⟨(R u70 Z1097 70),(R u70 Z1950 70),Z2639,Z3806⟩⟩,⟨⟨⟨(R u76 Z501 76),(R (R Z4091 u32 32) u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1371 u123 123),(R Z2194 u59 59),(R u120 Z2905 120)⟩,⟨Z682,Z1549,Z2334,(R (R Z3263 u123 123) u125 125)⟩,⟨Z937,Z1804,Z2432,Z3568⟩,⟨(R u71 Z1148 71),(R u71 Z1994 71),Z2712,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3877,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1156 71),(R u71 Z2003 71),Z2729⟩,⟨⟨(R u76 Z510 76),(R (R Z4097 u32 32) u96 96),(R u76 Z510 76),(R u76 Z510 76)⟩,Z1377,Z2214,(R u120 (R Z2910 u116 116) 120)⟩,⟨(R u7 Z695 7),Z1571,Z2340,Z3296⟩,⟨(R Z950 u67 67),Z1829,(R Z2458 u64 64),Z3575⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4040,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1234 57),(R u57 Z2067 57),Z2761⟩,⟨⟨(R u76 Z574 76),Z4118,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1431,Z2240,(R u121 Z2978 121)⟩,⟨(R u71 Z732 71),(R u1 Z1659 1),Z2366,Z3333⟩,⟨Z1013,Z1880,(R u57 (R u50 Z2490 50) 57),Z3696⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4060,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1292 u58 58),(R u121 Z2106 121),Z2823⟩,⟨⟨Z616,Z4141,Z616,Z616⟩,(R Z1476 u125 125),(R u76 Z2265 76),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z835 65),Z1720,Z2387,Z3386⟩,⟨(R u6 Z1065 6),(R u6 Z1923 6),(R u52 (R u50 Z2544 50) 52),Z3739⟩⟩,⟨⟨⟨Z457,Z4078,Z457,Z457⟩,Z1328,Z2162,Z2849⟩,⟨(R u6 Z653 6),Z1516,Z2317,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z898,Z1778,Z2418,Z3470⟩,⟨Z1105,(R u7 Z1967 7),(R Z2646 u123 123),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1193 120),Z2016,Z2736⟩,⟨⟨Z519,Z4102,Z519,Z519⟩,Z1403,(R Z2221 u123 123),(R u57 Z2928 57)⟩,⟨(R u7 Z703 7),Z1576,Z2346,(R u120 Z3304 120)⟩,⟨Z982,Z1838,Z2466,Z3602⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4046,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1251 121),(R u57 Z2076 57),(R u120 Z2781 120)⟩,⟨⟨(R u76 Z578 76),Z4123,(R u76 Z578 76),(R u76 Z578 76)⟩,(R Z1450 u61 61),(R u76 Z2253 76),Z3052⟩,⟨(R u76 Z772 76),(R u65 Z1676 65),Z2371,Z3341⟩,⟨Z1032,Z1886,(R u57 Z2499 57),Z3708⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z4064 u32 32) u96 96),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1307,Z2117,(R u120 Z2835 120)⟩,⟨⟨Z625,Z4146,Z625,Z625⟩,(R Z1480 u125 125),(R u76 Z2269 76),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u50 Z854 50),(R (R Z1742 u66 66) u114 114),Z2392,Z3415⟩,⟨(R u6 Z1077 6),(R u70 Z1938 70),(R u52 (R u50 Z2553 50) 52),Z3759⟩⟩,⟨⟨⟨Z466,Z4082,Z466,Z466⟩,(R Z1346 u59 59),Z2166,(R u120 Z2888 120)⟩,⟨(R u70 Z668 70),(R Z1528 u96 96),(R Z2327 u125 125),Z3246⟩,⟨Z925,Z1786,Z2422,Z3517⟩,⟨(R u7 Z1127 7),(R u7 Z1974 7),(R u52 Z2655 52),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u76 Z187 76),Z4032,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1216,(R u120 Z2040 120),(R Z2747 u125 125)⟩,⟨⟨(R u76 Z558 76),Z4108,(R u76 Z558 76),(R u76 Z558 76)⟩,Z1410,Z2225,(R u121 Z2934 121)⟩,⟨(R u71 Z717 71),(R Z1582 u96 96),Z2357,Z3318⟩,⟨Z991,(R Z1850 u116 116),Z2477,Z3645⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4050 u32 32) u96 96),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1258 121),(R u57 Z2083 57),Z2788⟩,⟨⟨Z596,Z4129,Z596,Z596⟩,Z1456,Z2257,Z3097⟩,⟨(R u1 Z798 1),(R u65 Z1685 65),Z2377,Z3373⟩,⟨Z1039,Z1895,(R u57 Z2506 57),Z3715⟩⟩,⟨⟨⟨Z431,Z4068,Z431,Z431⟩,Z1317,(R Z2141 u58 58),(R u120 Z2839 120)⟩,⟨⟨(R u6 Z635 6),Z4157,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1488,(R Z2297 u61 61),(R Z3205 u125 125)⟩,⟨Z872,Z1754,Z2409,Z3425⟩,⟨(R u70 Z1091 70),(R u70 Z1946 70),(R u52 Z2600 52),Z3776⟩⟩,⟨⟨⟨Z493,Z4088,Z493,Z493⟩,Z1360,Z2170,(R u120 Z2899 120)⟩,⟨(R u70 Z676 70),(R Z1533 u96 96),Z2331,(R (R Z3259 u123 123) u125 125)⟩,⟨Z931,(R Z1798 u67 67),Z2429,Z3563⟩,⟨(R u71 Z1142 71),(R u71 Z1988 71),(R u52 (R u50 Z2663 50) 52),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4036,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1226 57),(R u120 Z2051 120),(R Z2752 u125 125)⟩,⟨⟨(R u76 Z563 76),Z4113,(R u76 Z563 76),(R u76 Z563 76)⟩,(R u76 Z1417 76),Z2231,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨(R u71 Z726 71),Z1640,Z2361,Z3325⟩,⟨(R Z1001 u116 116),Z1866,Z2485,Z3666⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4054,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1269,(R u121 Z2098 121),Z2806⟩,⟨⟨Z609,Z4134,Z609,Z609⟩,Z1465,Z2261,(R (R Z3102 u116 116) u123 123)⟩,⟨(R u65 Z828 65),Z1704,Z2381,Z3380⟩,⟨Z1048,(R u6 Z1909 6),(R u121 Z2531 121),Z3722⟩⟩,⟨⟨⟨(R u76 Z448 76),Z4074,(R u76 Z448 76),(R u76 Z448 76)⟩,Z1321,Z2157,Z2844⟩,⟨⟨(R u6 Z644 6),Z4165,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1502 u32 32),Z2304,(R Z3209 u125 125)⟩,⟨(R (R Z894 u66 66) u114 114),Z1773,Z2413,Z3443⟩,⟨(R u70 Z1099 70),(R u70 Z1951 70),(R (R Z2641 u116 116) u123 123),Z3823⟩⟩,⟨⟨⟨(R u76 Z503 76),(R (R Z4092 u32 32) u96 96),(R u76 Z503 76),(R u76 Z503 76)⟩,(R Z1372 u123 123),(R Z2195 u59 59),(R u120 (R Z2906 u116 116) 120)⟩,⟨Z686,Z1550,Z2335,Z3291⟩,⟨Z939,(R u52 Z1805 52),Z2433,Z3569⟩,⟨(R u71 Z1150 71),(R u71 Z1997 71),Z2713,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3878,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1158,(R u71 Z2004 71),Z2730⟩,⟨⟨Z512,(R (R Z4099 u32 32) u96 96),Z512,Z512⟩,Z1379,(R Z2217 u123 123),(R u120 (R Z2911 u116 116) 120)⟩,⟨(R u7 Z697 7),Z1572,Z2341,(R u120 Z3298 120)⟩,⟨Z972,Z1830,(R Z2459 u64 64),Z3589⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4042,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1235 57),(R u57 Z2070 57),Z2762⟩,⟨⟨(R u76 Z575 76),Z4120,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1434,Z2250,(R u121 Z2979 121)⟩,⟨Z735,(R u65 Z1670 65),Z2367,Z3335⟩,⟨Z1019,Z1881,(R u57 (R u50 Z2493 50) 57),Z3701⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4061,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1293 u58 58),(R u121 Z2107 121),(R Z2829 u56 56)⟩,⟨⟨Z618,Z4142,Z618,Z618⟩,(R Z1477 u125 125),Z2266,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z837 65),Z1721,Z2388,Z3388⟩,⟨(R u6 Z1067 6),(R u6 Z1924 6),(R u52 (R u50 Z2545 50) 52),Z3746⟩⟩,⟨⟨⟨(R u76 Z459 76),Z4079,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1334,Z2163,Z2850⟩,⟨(R u70 Z661 70),Z1517,(R Z2323 u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z913,Z1780,Z2419,Z3472⟩,⟨Z1110,(R u7 Z1968 7),(R u52 (R u50 Z2649 50) 52),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u120 Z1196 120),Z2022,Z2739⟩,⟨⟨(R Z526 u67 67),Z4103,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u76 Z1404 76),(R Z2222 u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u7 Z704 7),Z1578,Z2348,(R u120 Z3307 120)⟩,⟨Z983,(R Z1846 u116 116),Z2469,Z3610⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4047,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u121 Z1252 121),(R u57 Z2078 57),(R u120 Z2782 120)⟩,⟨⟨(R u76 Z579 76),Z4124,(R u76 Z579 76),(R u76 Z579 76)⟩,(R Z1451 u61 61),Z2254,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨(R u76 Z778 76),(R u65 Z1679 65),Z2372,Z3352⟩,⟨Z1034,Z1889,(R u57 Z2502 57),Z3710⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4065,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1308,Z2124,(R u120 Z2836 120)⟩,⟨⟨(R Z627 u69 69),Z4153,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1481,Z2270,Z3198⟩,⟨Z856,(R (R Z1744 u66 66) u114 114),Z2394,Z3417⟩,⟨Z1079,(R u70 Z1940 70),(R u52 (R u50 Z2554 50) 52),Z3760⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4084,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1353,Z2167,(R u120 Z2889 120)⟩,⟨(R u70 Z670 70),(R Z1529 u96 96),(R Z2328 u125 125),Z3247⟩,⟨Z926,Z1789,Z2424,Z3524⟩,⟨(R u7 Z1129 7),(R u7 Z1976 7),(R u52 Z2656 52),Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4033,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u57 Z1220 57),(R u120 Z2043 120),(R Z2748 u125 125)⟩,⟨⟨(R u76 Z559 76),Z4110,(R u76 Z559 76),(R u76 Z559 76)⟩,(R u76 Z1411 76),Z2226,(R u121 Z2942 121)⟩,⟨(R u71 Z720 71),(R Z1583 u96 96),Z2358,Z3319⟩,⟨Z994,(R Z1851 u116 116),Z2482,Z3651⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4051,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u121 Z1260 121),Z2086,(R u120 Z2793 120)⟩,⟨⟨Z599,Z4130,Z599,Z599⟩,Z1457,(R u76 Z2258 76),(R (R Z3099 u116 116) u123 123)⟩,⟨(R u1 Z811 1),Z1687,Z2378,Z3375⟩,⟨Z1041,(R Z1900 u69 69),(R u121 Z2525 121),Z3716⟩⟩,⟨⟨⟨Z440,Z4069,Z440,Z440⟩,Z1318,Z2150,(R u120 Z2840 120)⟩,⟨⟨(R u6 Z638 6),Z4159,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1490,(R Z2299 u61 61),(R Z3206 u125 125)⟩,⟨Z873,Z1760,Z2410,Z3427⟩,⟨(R u70 Z1093 70),(R u70 Z1947 70),Z2606,Z3801⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),Z4089,(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,Z1365,(R Z2191 u59 59),(R u120 Z2900 120)⟩,⟨(R u70 Z677 70),Z1534,Z2332,(R (R Z3260 u123 123) u125 125)⟩,⟨Z933,Z1799,Z2430,Z3564⟩,⟨(R u71 Z1144 71),(R u71 Z1991 71),Z2700,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4037,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1229 57),(R u120 Z2054 120),Z2753⟩,⟨⟨(R u76 Z567 76),Z4114,(R u76 Z567 76),(R u76 Z567 76)⟩,(R u76 Z1421 76),Z2234,(R u121 Z2973 121)⟩,⟨(R u71 Z727 71),(R u1 Z1644 1),Z2362,Z3327⟩,⟨(R Z1002 u116 116),Z1869,Z2486,Z3670⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4055,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1274,(R u121 Z2100 121),Z2817⟩,⟨⟨Z610,Z4137,Z610,Z610⟩,Z1466,(R u76 Z2262 76),(R (R Z3103 u116 116) u123 123)⟩,⟨(R u65 Z830 65),(R u50 Z1707 50),Z2382,Z3382⟩,⟨(R Z1051 u69 69),(R u6 Z1914 6),(R u121 Z2532 121),Z3733⟩⟩,⟨⟨⟨(R u76 Z450 76),Z4075,(R u76 Z450 76),(R u76 Z450 76)⟩,Z1322,Z2159,Z2845⟩,⟨⟨(R u6 Z647 6),Z4166,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1512,Z2306,Z3211⟩,⟨(R (R Z895 u66 66) u114 114),Z1774,Z2414,Z3445⟩,⟨(R u70 Z1100 70),Z1952,(R (R Z2642 u116 116) u123 123),Z3824⟩⟩,⟨⟨⟨(R u76 Z504 76),(R (R Z4093 u32 32) u96 96),(R u76 Z504 76),(R u76 Z504 76)⟩,(R Z1373 u123 123),(R Z2196 u59 59),(R u120 (R Z2907 u116 116) 120)⟩,⟨(R u7 Z688 7),Z1552,Z2336,(R u120 Z3292 120)⟩,⟨Z942,(R u52 Z1819 52),Z2434,Z3570⟩,⟨(R u71 Z1152 71),(R u71 Z1999 71),(R Z2721 u61 61),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3879,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1164,Z2005,Z2732⟩,⟨⟨Z513,(R (R Z4100 u32 32) u96 96),Z513,Z513⟩,Z1384,(R Z2219 u123 123),(R u57 Z2926 57)⟩,⟨(R u7 Z700 7),Z1573,Z2343,(R u120 Z3301 120)⟩,⟨Z978,Z1832,(R Z2460 u64 64),Z3591⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4043,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1246 121),(R u57 Z2072 57),(R u50 Z2770 50)⟩,⟨⟨(R u76 Z576 76),Z4121,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1440,Z2251,(R u121 Z2982 121)⟩,⟨(R (R (R Z760 u8 8) u12 12) u32 32),(R u65 Z1673 65),Z2368,Z3337⟩,⟨(R Z1027 u5 5),Z1883,(R u57 (R u50 Z2496 50) 57),Z3703⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4062,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1294 u58 58),(R u121 Z2109 121),(R u120 Z2833 120)⟩,⟨⟨Z619,Z4144,Z619,Z619⟩,(R Z1478 u125 125),(R u76 Z2267 76),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z840,Z1724,Z2389,Z3390⟩,⟨(R u6 Z1073 6),(R u6 Z1925 6),(R u50 Z2547 50),Z3756⟩⟩,⟨⟨⟨(R u76 Z460 76),Z4080,(R u76 Z460 76),(R u76 Z460 76)⟩,(R Z1344 u59 59),Z2164,Z2858⟩,⟨(R u70 Z664 70),Z1525,(R Z2325 u125 125),(R (R Z3237 u59 59) u61 61)⟩,⟨Z916,Z1783,Z2420,Z3501⟩,⟨(R u7 Z1124 7),(R u7 Z1971 7),(R u52 (R u50 Z2650 50) 52),Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3883,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u120 Z1202 120),(R (R Z2034 u8 8) u56 56),Z2742⟩,⟨⟨(R u76 Z556 76),Z4105,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1405,Z2223,(R u121 Z2932 121)⟩,⟨(R u7 Z706 7),Z1579,Z2351,(R Z3313 u96 96)⟩,⟨Z985,(R Z1848 u116 116),Z2470,Z3613⟩⟩,⟨⟨⟨Z368,Z4048,Z368,Z368⟩,(R u121 Z1255 121),(R u57 Z2080 57),(R u120 Z2783 120)⟩,⟨⟨Z580,Z4126,Z580,Z580⟩,(R Z1453 u61 61),Z2255,Z3090⟩,⟨(R (R Z789 u72 72) u96 96),(R u65 Z1681 65),Z2374,Z3353⟩,⟨Z1035,Z1890,(R u57 Z2503 57),Z3712⟩⟩,⟨⟨⟨Z417,Z4066,Z417,Z417⟩,Z1312,(R Z2138 u58 58),(R u120 Z2837 120)⟩,⟨⟨(R Z628 u69 69),Z4155,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1486,Z2276,Z3199⟩,⟨(R u50 Z858 50),(R (R Z1745 u66 66) u114 114),Z2399,Z3422⟩,⟨(R u70 Z1086 70),(R u70 Z1941 70),(R (R u50 Z2566 50) u58 58),Z3762⟩⟩,⟨⟨⟨Z474,Z4085,Z474,Z474⟩,Z1354,Z2168,(R u120 Z2893 120)⟩,⟨(R u70 Z673 70),(R Z1530 u96 96),Z2329,Z3257⟩,⟨Z928,(R Z1794 u67 67),Z2425,Z3531⟩,⟨(R u7 Z1130 7),(R u7 Z1977 7),(R u52 (R u50 Z2661 50) 52),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4034,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1223 57),(R u120 Z2045 120),(R Z2750 u125 125)⟩,⟨⟨(R u76 Z561 76),Z4111,(R u76 Z561 76),(R u76 Z561 76)⟩,(R u76 Z1415 76),Z2228,(R u121 Z2943 121)⟩,⟨(R u71 Z721 71),(R Z1584 u96 96),Z2359,Z3320⟩,⟨(R Z999 u116 116),Z1852,Z2483,Z3661⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4052,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 Z1261 121),(R u121 Z2093 121),(R u120 Z2794 120)⟩,⟨⟨(R Z601 u5 5),Z4131,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1459,(R u76 Z2259 76),(R (R Z3100 u116 116) u123 123)⟩,⟨(R u65 Z821 65),Z1693,Z2379,Z3376⟩,⟨Z1043,(R Z1901 u69 69),(R u121 Z2528 121),Z3718⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),Z4071,(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,Z1319,Z2154,(R u120 Z2841 120)⟩,⟨⟨(R u6 Z641 6),Z4160,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1499,(R Z2300 u61 61),(R Z3207 u125 125)⟩,⟨Z876,Z1763,Z2411,Z3430⟩,⟨(R u70 Z1095 70),(R u70 Z1949 70),Z2633,Z3803⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u12 12),(R (R Z4090 u32 32) u96 96),(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,(R Z1370 u123 123),(R Z2193 u59 59),(R u120 Z2901 120)⟩,⟨(R u70 Z679 70),Z1547,Z2333,(R Z3262 u123 123)⟩,⟨Z935,Z1800,Z2431,Z3566⟩,⟨(R u71 Z1146 71),(R u71 Z1993 71),Z2707,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4038,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1231 57),(R Z2059 u72 72),(R u50 Z2758 50)⟩,⟨⟨(R u76 Z569 76),Z4115,(R u76 Z569 76),(R u76 Z569 76)⟩,(R Z1423 u96 96),Z2235,(R u121 Z2975 121)⟩,⟨(R u71 Z729 71),(R u1 Z1653 1),Z2363,Z3328⟩,⟨(R Z1003 u116 116),(R Z1874 u5 5),Z2487,Z3689⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4057,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1275,(R u121 Z2102 121),Z2820⟩,⟨⟨Z612,Z4138,Z612,Z612⟩,Z1468,Z2263,(R Z3104 u116 116)⟩,⟨(R u65 Z832 65),(R u50 Z1710 50),Z2383,Z3384⟩,⟨(R Z1053 u69 69),(R u6 Z1915 6),(R Z2537 u114 114),Z3735⟩⟩,⟨⟨⟨(R u76 Z451 76),Z4076,(R u76 Z451 76),(R u76 Z451 76)⟩,Z1323,Z2160,Z2846⟩,⟨⟨(R u6 Z650 6),Z4167,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1513,Z2307,Z3231⟩,⟨(R (R Z896 u66 66) u114 114),Z1775,Z2415,Z3446⟩,⟨(R u70 Z1102 70),(R u7 Z1962 7),(R (R Z2644 u116 116) u123 123),Z3830⟩⟩,⟨⟨⟨(R u76 Z506 76),(R (R Z4094 u32 32) u96 96),(R u76 Z506 76),(R u76 Z506 76)⟩,(R Z1374 u123 123),Z2201,(R u120 (R Z2908 u116 116) 120)⟩,⟨(R u7 Z691 7),Z1553,Z2337,Z3293⟩,⟨(R Z945 u67 67),Z1826,Z2436,Z3572⟩,⟨(R u71 Z1153 71),(R u71 Z2000 71),(R Z2722 u61 61),Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
