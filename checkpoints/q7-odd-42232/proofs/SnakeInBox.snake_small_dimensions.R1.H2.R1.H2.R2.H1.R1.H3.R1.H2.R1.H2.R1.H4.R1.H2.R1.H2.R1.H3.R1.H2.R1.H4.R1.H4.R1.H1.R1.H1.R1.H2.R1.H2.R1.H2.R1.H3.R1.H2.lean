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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139650191573046) (lf 286739) (lf 286739)) (lf 1400999) (lf 14832771277) (lf 132507192074417)) (node (node (lf 83417800140907063963435012) (lf 131957099724906) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 66524279021593) (lf 53332287348761) (lf 141303956250849)) (node (lf 6241624093) (lf 35738356244511) (lf 53332690034775) (lf 3162439)) (node (lf 11342766243) (lf 56630687899719) (lf 1117024664621465768) (lf 17046683655))) (node (node (node (lf 1122437) (lf 119859653066816) (lf 1122437) (lf 1122437)) (lf 12953460905) (lf 62128917192783) (lf 16644735156)) (node (lf 47832447000599) (lf 136901614182553) (lf 123709622509769) (lf 3178761)) (node (lf 6375596055) (lf 1581121) (lf 1843297) (lf 3309933)) (node (lf 252224121671548936) (lf 48933166964805) (lf 7584194667) (lf 98966247473176))) (node (node (node (lf 109962438189188) (lf 117661971955796) (lf 109962438189188) (lf 109962438189188)) (lf 1499191) (lf 48933972254741) (lf 1040475)) (node (lf 48930482233367) (lf 104466155389082) (lf 9150562459341049888920) (lf 3326223)) (node (lf 123158188531864) (lf 9445602264933595480224) (lf 9445746397716005126304) (lf 12482723845)) (node (lf 8560118009301034107016) (lf 128107668906181) (lf 131957302051020) (lf 117659019165736))) (node (node (node (lf 1204243) (lf 123159932829786) (lf 1204243) (lf 1204243)) (lf 31339772813337) (lf 51682952798278) (lf 141304358887647)) (node (lf 7969822186296669536392) (lf 95509714830349899919622172) (lf 68725987057749) (lf 3227943)) (node (lf 3557138469) (lf 5704851525) (lf 130857454854310) (lf 16643981317)) (node (lf 4094009381) (lf 119860459299010) (lf 140203907735783) (lf 131953475846196)))) (node (node (node (node (lf 1204357) (lf 117660227125306) (lf 1204357) (lf 1204357)) (lf 1958055) (lf 15906611405) (lf 141303419347121)) (node (node (lf 99516339626131) (lf 136355548954736) (lf 99516339626131) (lf 99516339626131)) (lf 136901614297269) (lf 53332287332425) (lf 1157564758855909568)) (node (lf 14832345243) (lf 69823350956063) (lf 69825498701903) (lf 3342667)) (node (lf 15503532199) (lf 98530627489893313900199942) (lf 7449976939) (lf 12482723857))) (node (node (node (lf 73735) (lf 136352327729216) (lf 73735) (lf 73735)) (lf 132503030833321) (lf 62128917192777) (lf 17249018041)) (node (lf 84022336846697872777953286) (lf 9150418326558640242840) (lf 119311441666201) (lf 3326217)) (node (lf 53328528793625) (lf 292768064666533936) (lf 436900847076180048) (lf 3342703)) (node (lf 128104447402149) (lf 396356904081195016) (lf 7315742797) (lf 117657945423896))) (node (node (node (lf 1286277) (lf 128657088397396) (lf 1286277) (lf 1286277)) (lf 30790016876566) (lf 48384216432660) (lf 745531)) (node (lf 3246879176145877778440) (lf 68723839311931) (lf 122610379350171) (lf 3277077)) (node (lf 11208532131) (lf 5033730115) (lf 884804) (lf 14227767301)) (node (lf 15772000427) (lf 128107132035209) (lf 1957999) (lf 11275305000))) (node (node (node (lf 10403094675) (lf 139652607492186) (lf 10403094675) (lf 10403094675)) (lf 66524816023607) (lf 122609976533143) (lf 140754603065566)) (node (lf 10404368998033204142098) (lf 106115557187741) (lf 68725718556749) (lf 3309867)) (node (lf 99517413531813) (lf 117111478853827) (lf 130857387475110) (lf 17046683653)) (node (lf 12684992683) (lf 7315497035) (lf 16040943847) (lf 102266795671606)))) (node (node (node (node (lf 1597587) (lf 128655343566906) (lf 1597587) (lf 1597587)) (lf 35737416605737) (lf 7449747535) (lf 9445818464107210014896)) (node (node (lf 117110136316053) (lf 139654620758136) (lf 117110136316053) (lf 117110136316053)) (lf 101717107875993) (lf 48933972287513) (lf 3162371)) (node (lf 12684861589) (lf 140200686117051) (lf 105785658228184424664121374) (lf 3195229)) (node (lf 15503646887) (lf 127008023060679) (lf 131407546245323) (lf 14362001425))) (node (node (node (lf 1122313) (lf 117661166649416) (lf 1122313) (lf 1122313)) (lf 33538661720085) (lf 123709085556937) (lf 141303956185273)) (node (lf 118209782161559) (lf 4094124075) (lf 123709622493337) (lf 3260685)) (node (lf 53330676293657) (lf 292766964886405152) (lf 436899747296051232) (lf 3309947)) (node (lf 128104447385737) (lf 110514274869385) (lf 7584194605) (lf 136349643374616))) (node (node (node (lf 1679517) (lf 139652204838996) (lf 1679517) (lf 1679517)) (lf 104465954168998) (lf 14564368581) (lf 8389369917)) (node (lf 101715631349911) (lf 35738221977645) (lf 122060556427418) (lf 3195163)) (node (lf 1351717) (lf 13624729795) (lf 1892455) (lf 14630821978)) (node (lf 15771984035) (lf 8560262138234951729288) (lf 62129856897103) (lf 105565196386356))) (node (node (node (lf 29138736029715) (lf 136354475212896) (lf 29138736029715) (lf 29138736029715)) (lf 35737953542169) (lf 122060220711062) (lf 1153061708313116862)) (node (lf 120409073868947) (lf 106115557138589) (lf 105181121517887267174711324) (lf 3326257)) (node (lf 810742502202318980) (lf 954873085387358340) (lf 136904835915977) (lf 14227767303)) (node (lf 12684992677) (lf 6241755205) (lf 62129856946225) (lf 117659958689846)))) (node (node (node (node (lf 73733) (lf 139650460008506) (lf 73733) (lf 73733)) (lf 11216124826914660876304) (lf 7449862223) (lf 9445818463007429755056)) (node (lf 1237015) (lf 101716973658265) (lf 66526426767385) (lf 3227907)) (node (lf 2214846487) (lf 12819325111) (lf 140202833862871) (lf 3211615)) (node (lf 22542605918217) (lf 126458200129735) (lf 1071986469458493610) (lf 15704342545))) (node (node (node (lf 79791760605864921497911300) (lf 131954818023496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 270246767524872212) (lf 123159329734856) (lf 1024107)) (node (lf 117659959230615) (lf 104466222637226) (lf 136904298930329) (lf 3211535)) (node (lf 123708011454617) (lf 141300197728417) (lf 141302345441489) (lf 11275378728)) (node (lf 8560118009301034123428) (lf 128107668906183) (lf 8389500973) (lf 100066832859176))) (node (node (node (lf 139273) (lf 131955757547606) (lf 139273) (lf 139273)) (lf 104465886920854) (lf 14295802005) (lf 8523735103)) (node (lf 101715631349897) (lf 68723839311901) (lf 53332555817045) (lf 3227941)) (node (lf 3557072931) (lf 46734412128323) (lf 6912786470) (lf 15704342533)) (node (lf 3288703019) (lf 12175328519692063703115) (lf 13503584177088541573198) (lf 119858847760436))) (node (node (node (lf 29139004497941) (lf 131956831289446) (lf 29139004497941) (lf 29139004497941)) (lf 66524279119897) (lf 66526426882133) (lf 141304358969537)) (node (lf 2214830101) (lf 851282596235411612) (lf 121510733455565) (lf 3178821)) (node (lf 56628540153895) (lf 47833655337027) (lf 136905372803241) (lf 15704342535)) (node (lf 1450155) (lf 13758980293) (lf 62129655382064) (lf 128655075131446))))) (node (node (node (node (node (lf 548883) (lf 105565599039546) (lf 548883) (lf 548883)) (lf 1564843) (lf 15906513101) (lf 141303419363505)) (node (node (lf 83418980732527781374738436) (lf 136355146301546) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106115288719541) (lf 66526426882121) (lf 141303956250817)) (node (lf 10805813403) (lf 69823350956091) (lf 53332690001999) (lf 3227975)) (node (lf 100616656707747) (lf 47834057990211) (lf 1117020816129196200) (lf 10200743953))) (node (node (node (lf 1220741) (lf 126456722931776) (lf 1220741) (lf 1220741)) (lf 16174686377) (lf 53331750395977) (lf 2039929)) (node (lf 47830836371475) (lf 7084382990303170461848) (lf 136904298930391) (lf 3211529)) (node (lf 6375858207) (lf 35738356260913) (lf 53332690051153) (lf 3342701)) (node (lf 252227970163589128) (lf 40136939708425) (lf 68727060930667) (lf 100065759117336))) (node (node (node (lf 368669) (lf 119860995244116) (lf 368669) (lf 368669)) (lf 34638307581975) (lf 51132995510293) (lf 1040443)) (node (lf 48930482233365) (lf 1548349) (lf 9150593986187843141784) (lf 3178773)) (node (lf 1335331) (lf 9445602264933327044768) (lf 9445746397715736690848) (lf 12483338298)) (node (lf 1342104577746755618) (lf 128106595131529) (lf 131957302050988) (lf 123156577386536))) (node (node (node (lf 1543675923) (lf 128657491050586) (lf 1543675923) (lf 1543675923)) (lf 66524279136309) (lf 51682952798230) (lf 141304358887615)) (node (lf 7969822190145161576584) (lf 95509714816837451367415836) (lf 53332555767837) (lf 3309863)) (node (lf 88253503491431971867082756) (lf 5704884293) (lf 1071984270166769830) (lf 16644087928)) (node (lf 7315234853) (lf 128656552321218) (lf 16175194343) (lf 136351522422836)))) (node (node (node (node (lf 1335429) (lf 119859250413626) (lf 1335429) (lf 1335429)) (lf 1958079) (lf 8707854109071898132676) (lf 141303419314385)) (node (node (lf 117108525670547) (lf 16107143280) (lf 117108525670547) (lf 117108525670547)) (lf 106115288719529) (lf 66526963769429) (lf 1157564758855778496)) (node (lf 10805813397) (lf 11732696719620923932702) (lf 69825498701855) (lf 3178833)) (node (lf 127005875314855) (lf 98531217785703672605851654) (lf 61030211084363) (lf 12885426193))) (node (node (node (lf 188423) (lf 12885917760) (lf 188423) (lf 188423)) (lf 132504104607917) (lf 101553310987325458780586000) (lf 16712016057)) (node (lf 84023517438318590189256710) (lf 9150449853405433495704) (lf 136903762043033) (lf 3178765)) (node (lf 53330676293663) (lf 292768064666533920) (lf 436900847076180000) (lf 3252619)) (node (lf 128105521160359) (lf 396360752573235208) (lf 7315742765) (lf 123155503644696))) (node (node (node (lf 1417349) (lf 131955623329876) (lf 1417349) (lf 1417349)) (lf 279253966913847318) (lf 50583239688212) (lf 13946306041454304903226)) (node (lf 3246879176145877762056) (lf 33539064504365) (lf 121510733373595) (lf 3211543)) (node (lf 11476967587) (lf 40686628405315) (lf 884772) (lf 14228168788)) (node (lf 129204227498147) (lf 8560262142083443769540) (lf 62129856929895) (lf 139649252048936))) (node (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 66524279136297) (lf 122060287959238) (lf 140754603065534)) (node (lf 10404369013426501156891) (lf 103916399665325) (lf 68725718556701) (lf 3178801)) (node (lf 774711505958748292) (lf 117111747289283) (lf 136905372803303) (lf 17046741118)) (node (lf 15906218155) (lf 5436448837) (lf 17114718443) (lf 105565330604086)))) (node (node (node (node (lf 1597603) (lf 131953878499386) (lf 1597603) (lf 1597603)) (lf 62126769446957) (lf 5302214727) (lf 8892402629997261095088)) (node (node (lf 6641530511650192507012) (lf 17046683772) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614297257) (lf 66526426865689) (lf 3187075)) (node (lf 14832345237) (lf 12953575607) (lf 105785658223678075989245982) (lf 3277149)) (node (lf 1035927981128999074) (lf 127008023044291) (lf 130307900137643) (lf 14630469649))) (node (node (node (lf 40134926082057) (lf 123158724870216) (lf 40134926082057) (lf 40134926082057)) (lf 32989107363876) (lf 132505178579145) (lf 136904835801273)) (node (lf 118209782145171) (lf 279256166205571098) (lf 119311307448473) (lf 3293453)) (node (lf 87045020344130017658339344) (lf 141300197744829) (lf 123710025179297) (lf 1089543)) (node (lf 101716705222793) (lf 119311039013063) (lf 68727060930637) (lf 10201563160))) (node (node (node (lf 1679533) (lf 123159664394326) (lf 1679533) (lf 1679533)) (lf 104465954168982) (lf 14564368533) (lf 68726725247036)) (node (lf 119307817394327) (lf 35738221977629) (lf 120960977551514) (lf 3277083)) (node (lf 29139809902627) (lf 111063963566275) (lf 61029808136231) (lf 15033475168)) (node (lf 15772115115) (lf 8560262142083443769480) (lf 69826572574799) (lf 109963242962996))) (node (node (node (lf 46730922074131) (lf 15033401440) (lf 46730922074131) (lf 46730922074131)) (lf 66524816023605) (lf 1777753) (lf 140203706269886)) (node (lf 102265051635858) (lf 864795044787683500) (lf 123709890978005) (lf 3277117)) (node (lf 1368103) (lf 954875284410613892) (lf 136904835915945) (lf 14362001415)) (node (lf 15906218149) (lf 7315497029) (lf 62129789829200) (lf 119858981978166)))) (node (node (node (node (lf 172037) (lf 109964048269376) (lf 172037) (lf 172037)) (lf 11879686313) (lf 1712209) (lf 2040021)) (node (lf 30238247673875) (lf 106115288604825) (lf 123709622509781) (lf 3260675)) (node (lf 4228128799) (lf 140200551866551) (lf 140202699612375) (lf 3318163)) (node (lf 26940786663433) (lf 126458200121538) (lf 129758144315562) (lf 16643981329))) (node (node (node (lf 110512261243017) (lf 136352864600136) (lf 110512261243017) (lf 110512261243017)) (lf 12685090997) (lf 131956429430988) (lf 1024091)) (node (lf 117659959222418) (lf 104466222637210) (lf 136903761928345) (lf 3244303)) (node (lf 105563922071704) (lf 141300197630113) (lf 9445746397716005191888) (lf 12080021509)) (node (lf 8560081976655523119240) (lf 119310502125705) (lf 110016824881924623630434348) (lf 102265856147496))) (node (node (node (lf 270353) (lf 136353804124246) (lf 270353) (lf 270353)) (lf 1515577) (lf 990910679573102740) (lf 8523604031)) (node (lf 6789122479188201341064) (lf 68723570810925) (lf 68725987057755) (lf 3326245)) (node (lf 29140078370853) (lf 5704818755) (lf 131407277777063) (lf 15704563818)) (node (lf 3288703013) (lf 120410282221763) (lf 132507192090855) (lf 123157382692916))) (node (node (node (lf 46731190542357) (lf 136354877866086) (lf 46731190542357) (lf 46731190542357)) (lf 35737953443865) (lf 48934106603545) (lf 141304358904033)) (node (lf 6241394717) (lf 864795044384964764) (lf 121510733455517) (lf 3227973)) (node (lf 56628540137507) (lf 56629748359235) (lf 132506789159081) (lf 16107044871)) (node (lf 1450151) (lf 14832738507) (lf 132507192107241) (lf 131953610063926))))) (node (node (node (node (node (lf 548899) (lf 109963645616186) (lf 548899) (lf 548899)) (lf 1958059) (lf 14832738501) (lf 141303419347177)) (node (node (lf 99516071190675) (lf 15704490090) (lf 99516071190675) (lf 99516071190675)) (lf 101717107974313) (lf 48934106505241) (lf 141303956119745)) (node (lf 10537361557) (lf 35738356211743) (lf 69825498701911) (lf 3162443)) (node (lf 127004935774371) (lf 56630687883331) (lf 1117024664621220008) (lf 12080021521))) (node (node (node (lf 1351813) (lf 128655746220096) (lf 1351813) (lf 1351813)) (lf 16174817457) (lf 62127843418185) (lf 17249018089)) (node (lf 47832446984211) (lf 9150449853405433594024) (lf 123709622509721) (lf 3227913)) (node (lf 1318945) (lf 35738356260897) (lf 53332690051105) (lf 3285391)) (node (lf 252227970163572744) (lf 44535120437257) (lf 62129722712141) (lf 102264782405656))) (node (node (node (lf 630829) (lf 123159530176596) (lf 630829) (lf 630829)) (lf 34088619008038) (lf 50583441154116) (lf 876635)) (node (lf 3246879176145877778452) (lf 35738222026805) (lf 1794139) (lf 3195157)) (node (lf 2617548835) (lf 9445602263833815416992) (lf 9445746396616225063072) (lf 12885991488)) (node (lf 1342130966965354539) (lf 128107668971721) (lf 130307833036972) (lf 128654135607336))) (node (node (node (lf 14295127719955) (lf 131956025983066) (lf 14295127719955) (lf 14295127719955)) (lf 35737953558569) (lf 48384350666774) (lf 141304358756543)) (node (lf 7969822190145161560200) (lf 106115557187765) (lf 68725987057741) (lf 3162411)) (node (lf 95119098552483) (lf 97926090784102505085681668) (lf 127558852591782) (lf 1015813)) (node (lf 7315365933) (lf 1679437) (lf 17114734831) (lf 12080611380)))) (node (node (node (node (lf 1597573) (lf 123157785346106) (lf 1597573) (lf 1597573)) (lf 1071961176731369638) (lf 5436465223) (lf 141303419314353)) (node (node (lf 99516339658901) (lf 139654083887216) (lf 99516339658901) (lf 99516339658901)) (lf 106115288719513) (lf 53332287332377) (lf 1157564758318907584)) (node (lf 12684894365) (lf 106115691405495) (lf 69825364418639) (lf 3211601)) (node (lf 12282290339) (lf 118210990497987) (lf 7449960491) (lf 13422362641))) (node (node (node (lf 319495) (lf 139650862661696) (lf 319495) (lf 319495)) (lf 132504104607913) (lf 101553901283135817486237712) (lf 16711884985)) (node (lf 100615582834835) (lf 9150449853405299277976) (lf 123709622493385) (lf 3195149)) (node (lf 35736342732825) (lf 292768064666468384) (lf 436900847076114464) (lf 3187075)) (node (lf 128104447402121) (lf 396360752573218824) (lf 8389533805) (lf 128653061865496))) (node (node (node (lf 1679493) (lf 136353669906516) (lf 1679493) (lf 1679493)) (lf 105015777091735) (lf 414379549934518292) (lf 8389501021)) (node (lf 101715094462613) (lf 33539064504349) (lf 122610245001371) (lf 3277079)) (node (lf 11476983971) (lf 13356277955) (lf 557092) (lf 14362001413)) (node (lf 129205167038635) (lf 7969930299079227113608) (lf 62129856929871) (lf 100067638165556))) (node (node (node (lf 84672462880915) (lf 128657893703776) (lf 84672462880915) (lf 84672462880915)) (lf 66524279136281) (lf 122060287959190) (lf 140754602934462)) (node (lf 120407060603027) (lf 103916399665309) (lf 105180088500219139439820828) (lf 3211569)) (node (lf 810740302977712260) (lf 117111747322053) (lf 132506789404873) (lf 12080021511)) (node (lf 12685025453) (lf 6241787981) (lf 17114718439) (lf 109963377180726)))) (node (node (node (node (lf 106663500726404) (lf 136351925076026) (lf 106663500726404) (lf 106663500726404)) (lf 62126769446953) (lf 6375989319) (lf 9445818464107209818288)) (node (lf 7822122132367603810436) (lf 136901614297241) (lf 66526963769417) (lf 3195139)) (node (lf 14832607389) (lf 140200686117047) (lf 123710025195735) (lf 3342685)) (node (lf 1384489) (lf 117661167575234) (lf 130857723322570) (lf 15033171985))) (node (node (node (lf 79790579942186610048679940) (lf 126457259802696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 32989107363860) (lf 132506252353741) (lf 1153058409375531192)) (node (lf 100065759912082) (lf 103916399583387) (lf 136904298930377) (lf 3326221)) (node (lf 87046200935750735069642768) (lf 141300197728441) (lf 123710025113761) (lf 1089553)) (node (lf 128105521225897) (lf 128107132035271) (lf 68727060930605) (lf 139648178307096))) (node (node (node (lf 112161730035844) (lf 126458199326806) (lf 112161730035844) (lf 112161730035844)) (lf 101167352037526) (lf 14832804037) (lf 2089087)) (node (lf 119309428007063) (lf 68723839311925) (lf 122060489179290) (lf 3277089)) (node (lf 2751766563) (lf 1613893) (lf 7382818886) (lf 15435874309)) (node (lf 129205167022243) (lf 8560262142083443753096) (lf 61030076833871) (lf 116560312827956))) (node (node (node (lf 46731190509587) (lf 139653010145376) (lf 46731190509587) (lf 46731190509587)) (lf 31339638497305) (lf 53332287348821) (lf 141304358969585)) (node (lf 119857237680274) (lf 864795044787683484) (lf 123709890977997) (lf 3277119)) (node (lf 30239321546787) (lf 954875284611965060) (lf 128108608430249) (lf 14630469639)) (node (lf 15906349229) (lf 7315628109) (lf 62129789829168) (lf 123157516910646)))) (node (node (node (node (lf 303109) (lf 116561118134336) (lf 303109) (lf 303109)) (lf 12953460909) (lf 53331750412361) (lf 2039989)) (node (lf 47830433718291) (lf 136902151184553) (lf 119311441764553) (lf 3326211)) (node (lf 6375612447) (lf 17114325179) (lf 123160269373654) (lf 3342687)) (node (lf 26940786647049) (lf 1646665) (lf 130857655943338) (lf 1015825))) (node (node (node (lf 92369178402948) (lf 13422788680) (lf 92369178402948) (lf 92369178402948)) (lf 12685058197) (lf 131956429430984) (lf 1024059)) (node (lf 18143619768341) (lf 855787295844155546) (lf 9150593986187843240136) (lf 3260687)) (node (lf 123156108116120) (lf 7121298999747529801888) (lf 8302034753247350751392) (lf 12080685108)) (node (lf 8560118005452542083208) (lf 128107132035269) (lf 132507057873101) (lf 105564391079976))) (node (node (node (lf 401425) (lf 14362312790) (lf 401425) (lf 401425)) (lf 35737953558581) (lf 1761367) (lf 69826438225983)) (node (lf 7969714099905612644488) (lf 68723570810909) (lf 68725718605909) (lf 3162407)) (node (lf 3020234789) (lf 46734412161093) (lf 128108608413863) (lf 16107044869)) (node (lf 4094042157) (lf 129207314784459) (lf 140203907735787) (lf 126455917625396))) (node (node (node (lf 46732801155093) (lf 15436054630) (lf 46732801155093) (lf 46732801155093)) (lf 66524816023593) (lf 53332287348809) (lf 141304358904001)) (node (lf 4093878293) (lf 1564735) (lf 1008927826794610844) (lf 3293509)) (node (lf 10846928731713944436742) (lf 47834058006599) (lf 136904835670185) (lf 16643981319)) (node (lf 1564849) (lf 15906480331) (lf 141303419363561) (lf 136351656640566))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116560715481146) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1564839) (lf 15906480325) (lf 132507057856721)) (node (node (lf 117108257235091) (lf 139653681234026) (lf 117108257235091) (lf 117108257235091)) (lf 101717107974297) (lf 66526426882073) (lf 141303419248833)) (node (lf 12684861595) (lf 69823350956087) (lf 53332690001951) (lf 3195211)) (node (lf 12282306727) (lf 56630687948871) (lf 1925227) (lf 12214255633))) (node (node (node (lf 1613957) (lf 131954281152576) (lf 1613957) (lf 1613957)) (lf 106114751766697) (lf 62128917192781) (lf 17249018073)) (node (lf 47832447049751) (lf 9150449853405433594008) (lf 136903762043081) (lf 3260681)) (node (lf 35736342749209) (lf 35738356162593) (lf 53332555735073) (lf 3309935)) (node (lf 97318121824421) (lf 396360752573235268) (lf 8389501035) (lf 116558433779736))) (node (node (node (lf 9887797121271134814212) (lf 126458065109076) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 34088619008022) (lf 50583441154068) (lf 876603)) (node (lf 3246879172297385738248) (lf 35738222026797) (lf 122610379350219) (lf 3227925)) (node (lf 23092294615075) (lf 4765294659) (lf 7315431461) (lf 13422862408)) (node (lf 12550774955) (lf 119311039013001) (lf 131957301805228) (lf 131952670539816))) (node (node (node (lf 10134659219) (lf 14630748250) (lf 10134659219) (lf 10134659219)) (lf 35737953558553) (lf 423386749323493398) (lf 140203773386943)) (node (lf 1269787) (lf 106115557187757) (lf 68725987057693) (lf 3195179)) (node (lf 99517145063587) (lf 112713432342723) (lf 1071984270166769830) (lf 1089660)) (node (lf 11611234469) (lf 5167996997) (lf 140203773485287) (lf 139650057355316)))) (node (node (node (node (lf 1335443) (lf 126456320278586) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 6376005711) (lf 9445818464107210014928)) (node (node (lf 117108525703317) (lf 16644014200) (lf 117108525703317) (lf 117108525703317)) (lf 136902151184567) (lf 66526426865737) (lf 1157561459784024256)) (node (lf 14832378013) (lf 12953575611) (lf 69825364418591) (lf 3342673)) (node (lf 15503515811) (lf 127007083520195) (lf 495455339819909162) (lf 14227767313))) (node (node (node (lf 581639) (lf 116561655005256) (lf 581639) (lf 581639)) (lf 1482805) (lf 101553901350691461298487312) (lf 141303956185305)) (node (lf 118207768879251) (lf 1531963) (lf 136904298930389) (lf 3244301)) (node (lf 53330676293661) (lf 292768064398032928) (lf 436900846807679008) (lf 3219847)) (node (lf 128105521160357) (lf 128106595147973) (lf 7584194637) (lf 131951596797976))) (node (node (node (lf 1417373) (lf 14228095060) (lf 1417373) (lf 1417373)) (lf 105015642742935) (lf 14832836821) (lf 8389500989)) (node (lf 88520954929289) (lf 68723570860085) (lf 122060556427466) (lf 3162395)) (node (lf 93469629776035) (lf 13624713411) (lf 7248314404) (lf 14362386518)) (node (lf 12550758563) (lf 8560226109437932765320) (lf 69826572574823) (lf 102266661453876))) (node (node (node (lf 1220629) (lf 131956428636256) (lf 1220629) (lf 1220629)) (lf 35737953542185) (lf 118761685827734) (lf 1153061708313116862)) (node (lf 120409073885339) (lf 106115557138605) (lf 105181121531399715726917660) (lf 3309873)) (node (lf 810742502000967812) (lf 918844288368394372) (lf 132506789404841) (lf 12482723847)) (node (lf 15906250925) (lf 7315529805) (lf 1974385) (lf 116560447045686)))) (node (node (node (node (lf 1089541) (lf 12483264570) (lf 1089541) (lf 1089541)) (lf 11215908654132547092496) (lf 7449731143) (lf 9445818464106941382832)) (node (lf 7822230220957683957892) (lf 106115288703145) (lf 66526963769369) (lf 3219847)) (node (lf 8117414157133615939732) (lf 17114341567) (lf 140202833862875) (lf 3162463)) (node (lf 26940786663461) (lf 126457260597442) (lf 130857723322538) (lf 15435874321))) (node (node (node (lf 79791760533807327459983364) (lf 128656283091016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 30789882642452) (lf 132506252353737) (lf 1040509)) (node (lf 117657945956498) (lf 105015911211163) (lf 123709622395033) (lf 3162383)) (node (lf 123708011454621) (lf 141300197728433) (lf 141302345474265) (lf 10201636888)) (node (lf 6789194545579406164104) (lf 114912455614601) (lf 8389501005) (lf 98967321215016))) (node (node (node (lf 1216014782356914182) (lf 128657222615126) (lf 1216014782356914182) (lf 1216014782356914182)) (lf 855785096552431766) (lf 121510330671253) (lf 8523735135)) (node (lf 101715631349909) (lf 68723839311917) (lf 1810525) (lf 3195173)) (node (lf 3020202019) (lf 4899512387) (lf 7382818854) (lf 15436128358)) (node (lf 1417261) (lf 12175256455500821782594) (lf 69826438291535) (lf 117659824472116))) (node (node (node (lf 46732801122323) (lf 128658296356966) (lf 46732801122323) (lf 46732801122323)) (lf 66524279119913) (lf 48934106603593) (lf 141304358969569)) (node (lf 1286173) (lf 864795044787617948) (lf 123709890977949) (lf 3350935)) (node (lf 56627600613411) (lf 1630279) (lf 136905372803273) (lf 15435874311)) (node (lf 8707709976289488486564) (lf 14027432139) (lf 62129789599792) (lf 126456051843126)))) (node (node (node (node (lf 565253) (lf 117660629778496) (lf 565253) (lf 565253)) (lf 16174686381) (lf 62127843434569) (lf 1745077)) (node (lf 47830836387863) (lf 136902151184537) (lf 119311441764505) (lf 3350935)) (node (lf 4228112407) (lf 17114325175) (lf 139653010940118) (lf 3178861)) (node (lf 252227970163589156) (lf 44535120453701) (lf 1941613) (lf 17046683665))) (node (node (node (lf 109961364447364) (lf 139651399532616) (lf 109961364447364) (lf 109961364447364)) (lf 846777897163456660) (lf 1744981) (lf 1040491)) (node (lf 13745439023113) (lf 103366643761306) (lf 9150593986187843240088) (lf 3293455)) (node (lf 123158188531868) (lf 9445602264933595545776) (lf 9445746397716005191840) (lf 12214902838)) (node (lf 8560118009301034123400) (lf 114912455598217) (lf 132507057873069) (lf 116559507521576))) (node (node (node (lf 663569) (lf 139652339056726) (lf 663569) (lf 663569)) (lf 31339772813353) (lf 52232641372183) (lf 69826371108926)) (node (lf 7969822190145161576596) (lf 95507501207548606221221916) (lf 53332555767885) (lf 3211559)) (node (lf 3557105701) (lf 5167980613) (lf 130857454854342) (lf 16107217008)) (node (lf 7315267629) (lf 129207314768067) (lf 16175194347) (lf 128654940913716))) (node (node (node (lf 46732801187861) (lf 139653412798566) (lf 46732801187861) (lf 46732801187861)) (lf 66524816023577) (lf 66526963769431) (lf 141304358772929)) (node (lf 6241361941) (lf 35738356244535) (lf 1826911) (lf 3342661)) (node (lf 10847144904496058220550) (lf 56630151028807) (lf 1117024664621465800) (lf 1015815)) (node (lf 1958065) (lf 14027432133) (lf 132507192074449) (lf 12214829110))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213442d847510e1 0x122c23c8852912b 0x210423f8844912f 0x1f4244ac895112e) (w 0x1f3244bc26304d2 0x226644b87eb04e6 0x226e23f84831065 0x226c42984951061)) (q (w 0x1fae13987ea9137 0x15a44ec06f00d9 0x1cbc35c489f8d72 0x228600380570d2a) (w 0xe4423548a382f6 0x229e17282ba914b 0xd4a454c72d0e15 0x22a435b48ab86ee))) (q (q (w 0x22b60a8854a9153 0x1cb435548af8b3e 0x22ce02386911163 0xf7c2cd48b5800e) (w 0x1a463488006916f 0x155a45cc69300ee 0x1a5c35648bb8b96 0x1ae635c8697808e)) (q (w 0x21ca45ec63710e5 0x21d245fc8610c76 0xc7443a48c1917a 0x230e1ef88610c82) (w 0x7cc462c207029d 0x5445f80ef00aa 0x165c2ce83fd1186 0x230e3a982b90416)))) (q (q (q (w 0x22fe46180f1117d 0x16740fa83fd00a9 0x17ac46048c38b2e 0x1d4c45f81071186) (w 0x231e18e82c0917f 0x22fe45e8875117e 0x22ce00381611165 0x22fa464c3810aa9)) (q (w 0x10242ca48bf83a6 0x23360bc82449197 0x1342467c0a1048d 0x1bc22348d181e2) (w 0x29c05288a291a7 0x235e2d0854891ab 0x134a46cc1790aad 0x18e443948db87fa))) (q (q (w 0x22fe45f88dd90da 0x167246fc6750cd1 0x16d402348e183aa 0xd842a645b38b66) (w 0x2396167823291c7 0x1c0a473c49d08dd 0x23a635d87038e56 0x1552475c3910ac9)) (q (w 0x23b61c384610832 0x8da473c39111cd 0x23be39d801d0036 0x1532370c72b0dc1) (w 0x11c2478c01f003a 0x13cc26848f38a36 0x23de1ef84d491eb 0x112247cc28304a5))))) (q (q (q (q (w 0x19aa47dc01f0036 0x16b42a548fd8bc2 0x1b4639786d091ff 0x11b2367c72d0d9d) (w 0xe442af49018a2a 0x241618682529207 0x1562483c5cf0aad 0x173c2aa49098702)) (q (w 0x23e618a88f89217 0xb02486c5090cbd 0x13fc297490f81e2 0x15c34f86c09223) (w 0x1b0639687168d3f 0x1bd635e87250de9 0x95238bc5dd11bd 0x5cc122491382e6))) (q (q (w 0x245e1bb8568922b 0x158248cc47911f5 0x12dc2a1491b8ada 0xa6c09c80e2923b) (w 0x248618a866c923f 0xc5c338c5e50ce1 0x11b41d984709247 0x249e2028372924b)) (q (w 0x19a4494c20b0cd9 0x24b614582509257 0x178c497c18f0ac1 0xbd402782f29263) (w 0xd3c1fc837285e7 0x1c16396870485eb 0x8d2499c3610a91 0xe04230493580fa)))) (q (q (q (w 0x1a463498690926f 0x238a349c07d088d 0x1aac023493982be 0x24ee2d089328d57) (w 0x9cc49ec2c50465 0x2506162832a927f 0x91a4a1c0790469 0xcc24a2c305014e)) (q (w 0x11924a3c1e103b6 0x22c436e49498142 0x9b412448b1808e 0x253627f852a9297) (w 0x1a5235cc6b900ad 0x1c36f86958e5e 0x16a41b18548929f 0x254e0bc855892a3))) (q (q (w 0x2844aac2ff048d 0xd5c1bc83a892af 0x256e1af854892b3 0x17e24aec5c90aad) (w 0x10a42f9495f8852 0x258e1f184d492c3 0xf3a4b2c1290a5d 0x17242aa496786ee)) (q (w 0x25ae1b0844492d3 0x118a4b6c2150be9 0x11e4231496f8142 0x25ce04c846292e3) (w 0x8da4bac1310a55 0xddc1e6497782be 0x25ee0af854c92f3 0x25f616a815f0471)))))) (q (q (q (q (q (w 0x155a4bfc37708c1 0x3e4295498182f6 0x261624986929307 0x261e058828d01c5) (w 0x8ca220c4410a99 0x10a4294498982be 0x8da4c6c4891317 0x23a402b498f80fa)) (q (w 0x26462cf854891d3 0xaaa4c9c15f0a95 0x25d2048c2a50122 0x17243354975892e) (w 0x265e1bb8968932b 0x266621484950a51 0x25ba4cdc5cb0aa9 0x16b4329499d89fe))) (q (q (w 0x26862d68548933f 0x152a4d1c099048d 0x177433949a58b42 0x26a61aa8548934f) (w 0x36a4d5c9a308d9 0xe0423249ad8132 0x1aee35d8056935f 0x26c612388d50489)) (q (w 0xe9a4d9c47312d5 0x262a4dac3810852 0x1ac15d498b88fa 0x26e61b083a6936f) (w 0x24ca4ddc3610899 0x16b42f949bd8b5a 0x258a4dfc6730b92 0x91a4b1c01100d6)))) (q (q (q (w 0x127445249c184d2 0x271610a85f89387 0x26e24e3c1730ab1 0x1b324dcc4290702) (w 0x15c05486bd0e4a 0x56c16882328153 0x19a4188868e8d9b 0x140423049c98ce6)) (q (w 0x27361a783e29397 0x185a35bc72d0d6d 0x19aa4e7c2230bca 0x274e2f289d1863a) (w 0x27563ef86470f9d 0xe7e1d0839f0a51 0x10e21d0c2ff0489 0x11d422249d78806))) (q (q (w 0xcd4199825093b3 0x14bc206846093b7 0x121423249dd8a06 0xe0423349df8142) (w 0x278e0c5825093c3 0x213c4f2c63710a1 0x152a4f4c67913cf 0x1cb438049eb832e)) (q (w 0x15c35b86ea8e03 0x18e42f5884893db 0x27c631b884e93df 0x17062e080530b85) (w 0x13fc4cc84db109d 0x1464422851b1086 0x170e10482070ce6 0x5cc2e189091081))))) (q (q (q (q (w 0x170e3df8189108e 0x5cc2e1890710a1 0x170e3df8189108e 0x98c3ea82e50679) (w 0x41c46149f384b6 0x118a083c2c10572 0x13fc23149f58a0a 0x27dc4ae867293ef)) (q (w 0x27de0c3825092bb 0x15f431a49f98516 0x20bc4fec68513f7 0x11cc2408485108a) (w 0x280620d83cc93ff 0x213a501c6391091 0x247a502c8490c72 0x225424387a70076))) (q (q (w 0x247e426884108e6 0x6da503c3771401 0x146c3394a0982e6 0x210c506c5eb1417) (w 0x213c31c863b1092 0x19144244a0f9082 0x19b428d85eb1086 0x283c4f34a118cd6)) (q (w 0x8cc0a881b8941f 0x8ca509c2c3066e 0x8b44254a1582a2 0x286610082b8942f) (w 0xae250dc2e50c41 0x16b44274a1d83aa 0x15a510c54b143f 0x288e21688a99152)))) (q (q (q (w 0x28962be84a70c69 0x174402b86f50615 0x1bd60b982488617 0x2640db817312b9) (w 0x2e24aec54b02a2 0x22542d6895d0076 0x283c22e867f109e 0x212c2ba884713f2)) (q (w 0x27c4428857d0af6 0x289e2e4867292bb 0x26de4fc89b70175 0x283c22e895d066e) (w 0xec4a587a692bb 0x5440dc81c102e6 0x212c42785ad0a96 0x1fbc33c867d109a))) (q (q (w 0x252e4ae809913f2 0x5bc0f881e70571 0x7040df895d8292 0x27fc30e87a70076) (w 0x18744ae49ff8e96 0x257601d81c1037e 0x26da4a5c94b13cd 0x252c19b8a0f08ba)) (q (w 0x54450c81b69297 0x3224dbc5ad0a96 0xec3d380a104da 0x26dc4274a198062) (w 0x212c19e81251432 0x11744a5891f0af6 0x1fbc507857d109a 0x252404149b793f2))))))) (q (q (q (q (q (q (w 0x1bec1b28003070a 0x1abc392872b0d92 0x58407f80470d62 0x8cc1f285490ca6) (w 0x27cc02a85ad046a 0xce417387d5109e 0x26dc16182e505d2 0x211c426891f1096)) (q (w 0x1d2c2ba857d0af6 0x11741ce878f0e92 0x252c4fc87ef141e 0x19f4510884a9293) (w 0x28640e0815113ce 0x4944f4884d123e 0x1fbc507845d067a 0x247e4a4894b13f2))) (q (q (w 0x1e9a4a5c67913c9 0x704124803b0142 0x8cc509815102e6 0x213c4a5884d13e6) (w 0xb0c17283390faa 0x1fbc5078949123e 0x28540e0491f93f2 0xec25d80e29293)) (q (w 0x247e110891e9297 0x5ba4dbc03b01b5 0x41404b49f38296 0x15f44ae4a1380d2) (w 0x29c185855692bb 0x212c1248907048a 0x15d42bd8173108e 0x8cc0a881c1036e)))) (q (q (q (w 0x1f544ae884d04c6 0x1d2c19f82c305ca 0xc84157878f0ee2 0x247c4fc87ef141e) (w 0x12ec31a430b8076 0x884185495d8afa 0x252401880c88617 0xb0c050857d13fe)) (q (w 0x1f541308343024a 0x1fbc3d3833f05ca 0x544504494993f2 0x121c11982491432) (w 0x1f541308949109a 0xd0c16182e5024a 0x1e9c050891f067e 0x27e43f78a0f0616))) (q (q (w 0x19ac2e485f48617 0x213c2d6863710a2 0x8b4425820f123e 0x1bc11a430b8616) (w 0xae24a4c2c3123f 0x74c15c49ff8586 0x1cbc37682169413 0x1bea50cc0470d5a)) (q (w 0xd9435786fb8e56 0x19f44f34a21808e 0x26743394a299096 0x28ac4f7884e9457) (w 0x1e9c507848713ce 0x21344fc87ef0536 0x19b2185c30b053a 0x1c6c37e499d933a))))) (q (q (q (q (w 0x1a5634a80068dfb 0x28424f7c51508d5 0x283e42789e513d2 0x25a61c089690cd5) (w 0x25a442385e71405 0xc2c417866b109e 0x27944f48a0f1082 0x100c30b4969909e)) (q (w 0x136c42149e98c22 0x13fc28d899909b7 0x20bc4228429137e 0x210e4b4884d0616) (w 0x170c10681d31405 0xc2c41781950442 0x211a2e1c969109a 0x168c42485e71192))) (q (q (w 0x170c21485c90be6 0x213c42288431082 0x168e185882f0cfe 0x170e023871b0d65) (w 0x168e42785a313c9 0x1ace03c82dd0469 0xcfa2d1c5a31451 0x210e2d182e50442)) (q (w 0xd0c33781251221 0x257c2f9820f0b92 0x1774335466f8852 0x212c31c88491223) (w 0x213424a85a30cde 0x16b4185882f12d2 0x274c425466f909e 0x19be2d1866f137f)))) (q (q (q (w 0x6da507c5190cd9 0xfc0a880a10dea 0xb0c09c82330f4e 0x1bd63a5833f0686) (w 0x285c4ca8a1f0be9 0x283c42086f5041e 0x1f54131866f108a 0x25a4426830b1086)) (q (w 0x19be2d189f90fde 0x1ab442786b30b65 0x77c10b86ed0e5e 0x1d2421485f30bee) (w 0x26fc3d383210f1e 0x96c2d18995032a 0x19bc14d82970faa 0x16ce185882f10a2))) (q (q (w 0x2114507899d1081 0xa6c3d384990b66 0x2134185882f0cde 0x168c4fc87ef12d2) (w 0x15a185c9f110a2 0x16fc02a45a38d6e 0x71c10645b38b7a 0x1ab601d80e48cdf)) (q (w 0x279235bc261119d 0xc2e427830b0622 0x13f437ac05305f5 0x9c419547a7822a) (w 0x121c4b748438262 0x2656251846a92d3 0x273217ac02705e9 0x8c509499d87f2)))))) (q (q (q (q (q (w 0x5b6012816c937f 0x5ba0b5c02502d5 0x9c1ba416f804a 0xdbe013836e86eb) (w 0x5c21b9c02706e5 0x8c04b4171804a 0x2560118094812f 0xdc2049c0230125)) (q (w 0x9c4934371804e 0x79e0f389f2924f 0xe2040c01b0101 0x17c21640398032) (w 0x10be02f842e885b 0xda01ac0190069 0x17c21540198032 0xd9600f8364806f))) (q (q (w 0xe221c5c02f0715 0xb40be4389805e 0x5fe016817e82fb 0x85a0b1c01d02c5) (w 0x6c041421780ba 0x20e02d81348037 0x862099c05b0265 0xac055413580ba)) (q (w 0x86633e89228157 0x2572215c2a11295 0x172c46449238542 0x228e01688a29297) (w 0x278246ac02b11a9 0x1a64003495d8906 0x1a6e34d80068d33 0x11a003c69d000d)))) (q (q (q (w 0x1abc023469d8d62 0x11e35a80468d5f 0x15a358c6bd00ad 0x1cc432540578d7e) (w 0x1ad639686dc8c97 0x1b1235ec72d0dc9 0x1cbc36b46bf8e5e 0x1b5e39786e68d8b)) (q (w 0x1c4236ec72f0e0d 0x1cac35246e58e5e 0x1b1e39586c68d4b 0x1a6236cc72b0db1) (w 0x1c9435346998e56 0x1a6e392869a8d4f 0x1ac234ec7250d39 0x1c6c02b46b18e4a))) (q (q (w 0x1aa637b86a880af 0x1bc236dc6f70db5 0x1bdc00346e78dee 0x11e37b8046800f) (w 0xd201cc0290071 0xa400c40358052 0xa602c80388033 0x6201ac0590069)) (q (w 0x8401f401980b2 0xf6010803c8073 0x79a01fc0210081 0x5c00a4041804a) (w 0x1bc6399801483cf 0x5237bc0210029 0x1d4400a47078e6a 0x1c6e3a180148e23))))) (q (q (q (q (w 0x52392c7390029 0x1cdc00a472b8eae 0x1cbe39e80148e5b 0x52398c7470029) (w 0x1dac00a47518eb6 0x27863b18014939b 0x524f2c7530029 0x1cfc00a47678ece)) (q (w 0x27e63a2801493e7 0x52508c74b0029 0x1d7c00a4a138e9e 0x287e23b8936942f) (w 0x2332514c15d0a95 0xcc2132c2ff04ca 0x167213dc13104f6 0xd4a515c59503d6))) (q (q (w 0x9bc4c44a2d87be 0x13ec5158054945f 0x57c4724a31898e 0x165451585c691cb) (w 0x1f5c23f87e29467 0x12043d84a358fb6 0x1612240c87110b6 0x28de2b085690772)) (q (w 0x28e64f2847f1425 0x1ea623f84970f51 0x28ee31d863d1015 0x1eaa518c4f91461) (w 0x1ea63d48853090e 0x12023d5c8e50f99 0x18dc40c44818f52 0x165251ec63d0f53)))) (q (q (q (w 0x200251fc5fd0c0a 0x29063e5887f12a6 0x290e2d685a71101 0x221a522c5a70a91) (w 0x18e44314a478b4e 0x18e440848638c76 0x15b42af4a498c7a 0x29362d985949497)) (q (w 0x53a527c18f0ad1 0x692528c2050412 0x1fe2529c2810066 0x18e43a84a558b4e) (w 0x296631c885694af 0x296e21384210d71 0x166252ec1d5020d 0xb145174a5f8392))) (q (q (w 0x1edc13187b8945f 0x9ac13b87cc94c3 0x9dc3e84a6194c2 0x9cc3db4a638f7a) (w 0x25da531ca6304fa 0xd8c2224a6580fa 0x1b52534c4df14cf 0x16ac5144a6b8d3a)) (q (w 0x17c02d852e94db 0x29c61fa86aa94df 0xca2539c6c70d5d 0x1ae253ac21504de) (w 0x11f44174a77883a 0x11dc4194a7988ea 0x20da53cca79108a 0x17da53dc8810852)))))))) (q (q (q (q (q (q (q (w 0x56c1194a7d842a 0x854194415b8596 0x29fe20d85288597 0x2282540c2c50469) (w 0x2c42364a8382ee 0x1c8a543c49f150b 0x1a4a391c5bb008e 0x9dc0ad4a89891a)) (q (w 0x138c26f86969517 0x2a3e2ed855e951b 0x2a462d784270be5 0x8d2549c0330759) (w 0x4ac1954a9580fe 0x165a54cc2c5152f 0x296c2f941cb8396 0x2a761b0854e9537))) (q (q (w 0x111a1acc3590889 0xd6434c8a9f80ee 0x1aec44f86ab151a 0xd8c2264aa18b46) (w 0x168c44f86ab151a 0x2a862458aa09547 0x2a9602c805d0349 0x2a9e41682ff1001)) (q (w 0x20b2554c2c51085 0x640d04aab945e 0x1a443528177155b 0x1fc03b86ab0d5e) (w 0x2ac63218892955f 0x2ace35583590d29 0x2a34223807b00e6 0x2ad624585a3113e)))) (q (q (q (w 0xea255bc56d1205 0x1d434a4ab986c2 0x11141b1835b0d56 0x168c44f8a8d088e) (w 0xd8c35c4abb8916 0x168c559889e957b 0x2afe20b84609567 0x28f2560c2771311)) (q (w 0x1a5a561cab1055e 0x54c45a4ac58b72 0x3820adc23302b6 0x10742974ac78162) (w 0x2b2e03184629593 0x13b4389c69d0e25 0x48c281889e89db 0x47c08d80c8959b))) (q (q (w 0x10741be83aa959f 0x136e27084da883b 0xcaa568c47f10bd 0xfdc21c4ad38262) (w 0x2b5e045811695ab 0x250a56cc5b91451 0x1a40494943859a 0x6341284adb820a)) (q (w 0x2b7e0c8856895bb 0x2b8629783ed0a55 0x4cc358c6b10da9 0x2b8e01983a88dab) (w 0x17ca48bc173122d 0x14ba212c4250b4a 0x11f4214898b01f6 0x4cc2138a6a8b4b))))) (q (q (q (q (w 0x4ce29585290232 0x29ae271807f088d 0x2b961a683af06dd 0x240a573c5b10be9) (w 0x242c43e49038ae2 0x2bae02f8a5a95d3 0x14aa041c6b10105 0x1182358c12f01fe)) (q (w 0xfe41b74aed86f2 0x5dc2ab4aef869e 0x2bce2548a8495e3 0x1aaa452c4a11149) (w 0x1c3a45cc2371172 0xac2324af5808e 0x12944c34af7805e 0x57c55249878272))) (q (q (w 0x17c02e85f6954b 0x17c62f8819e95f3 0x1a6257dc15f1349 0x16b43e34afd80ee) (w 0x8ae115861495ff 0xf42580c13901c9 0xd5c45a4b038076 0x2c1e0388234960b)) (q (w 0x22ca1bcc37908c9 0xfec02a48b382b2 0x2c2626884d5022a 0x2c2e31e88bf1019) (w 0x168a586c31b0571 0xcc2587c247060a 0xb02588c2d9025a 0xbea589c2bb03d2)))) (q (q (q (w 0x1a4a58ac2c103d2 0x10dc2a24b1788f6 0x2c6e1a6839a9633 0x2c761c283871141) (w 0x171258fc57707a9 0x152a590c051009e 0xb5c3294b2382c2 0x190c3a14b258b72)) (q (w 0x2ca631e8742964f 0x22d2595c6370ed5 0xe52596c36306b6 0x179c3354b2f8ae2) (w 0x1a4e23a86929663 0x25ba599c13f01c9 0x18f43b34b3588f6 0x2ce633b8b2a966f))) (q (q (w 0x1d4a59dc2d51311 0x845634b3d89c2 0x25ec3924b3f8046 0x6f40fd81c09683) (w 0x2d1601080251687 0x2d1e3b586370ecd 0x1daa5a4c1fb0ac1 0x25c43a74b27964e)) (q (w 0x2d3611681c09697 0x2645a7c12501b5 0x2d4e59f8a1296a3 0x1d5a5aac5e50cd5) (w 0xe443ab4ab7956e 0x840128b4c96af 0x2d662218236969b 0x3045adc0dd0e6d)))))) (q (q (q (q (q (w 0x264011802108e6 0x18ec38840c1824a 0x345afc76716bb 0x165a5b0c0090016) (w 0x18ec3b34b6383a6 0x2d9e2798b5e96cb 0x2da60c3831304ad 0x19b25b5c4290a61)) (q (w 0x8841064b6d8a2e 0x2dc607e844696df 0x3e422341018202 0x2dce080832b01f6) (w 0x2dd61f583ed0889 0x24325bbc479088d 0x9e449a45d38ba6 0x2640588b4a921b))) (q (q (w 0xc061808a989697 0x2c00486390ecd 0x2a662f5875b001a 0xb7e34e86f305bd) (w 0xc445bccb370e85 0x2c004800d0ce6 0x2df61888b2896f7 0x2dea5bfc3870aa9)) (q (w 0x5640a34b7b9532 0x2c0068b789703 0xd241eb4b798012 0xf5e266859c8693) (w 0x18e43a881d30582 0x2dec54c8b6116f2 0x24005800d0ece 0x2c004876716fa)))) (q (q (q (w 0x845804a99801a 0x26143a54b018046 0x1a7634e86f296f3 0x243b342e185c2) (w 0xf52379c00d0016 0x9c01084370942 0x2df614d8b0096f7 0xfb61af83ed074d)) (q (w 0x1dac5c1c6370de5 0x2d3254cca99170b 0x15dc31a4b4d8af2 0x12444dd4b878d06) (w 0x1cfc12e89349377 0x2c006876705aa 0x1d2c54c87450012 0xb5449a4b898c36))) (q (q (w 0x2e3603e80c49717 0x28425c7c8cf0e9d 0x140c5644b918c36 0x138424684469593) (w 0x74c52b4b9380fa 0xbf417f871b0572 0x12416a82fb1086 0x2a643a2822f0096)) (q (w 0x3400580090e7e 0x3400580090ece 0x2c0048b64972b 0x19143ad4b65801a) (w 0x2e660a288b4972f 0x1acc12483790b6e 0x194c5928233160e 0x126c3a3874f0142))))) (q (q (q (q (w 0x116c16a8473095a 0x2d9438884f30ece 0x1ccc0138023002e 0x2a643a2825d0e6a) (w 0x3400580090e7e 0x27845bc8b950ea6 0x24005800d1712 0xddc55c874696cb)) (q (w 0x145448084710942 0x8c24d845a9573 0xdf41f64b79804e 0x1a5434c889f0d5e) (w 0x12b43a3816106f2 0x9c011801708b6 0x2de43a787350e66 0x924182814509ae))) (q (q (w 0x2c1c11986b3048e 0x2de43a780a105aa 0x9743b38b8b1422 0x340058a990e8a) (w 0x1d4c5b284d70012 0x1d3c243873f172a 0x1d9c5c58a1116f2 0x2e543a98b6509ae)) (q (w 0x2c0048b8913c2 0x2a643a2825d001a 0x8c22d437d8e7e 0x13cc5ae43ed804e) (w 0x12c43b383ed16bb 0x1cdc006800b0012 0x2d96117862106fa 0x25025c4c0090175)))) (q (q (q (w 0x19a24a0c25d05fe 0xb4c54a4b958cf6 0x251612e8944952b 0xaec5cdc51701e9) (w 0xbf417f871b0cda 0x124006800b0012 0x2e7654c87450e7e 0x1c4428b85eb0cd1)) (q (w 0x1d9c31c863b0ea2 0x19dc006800b0012 0x2d965b28b830ed6 0x1c6c463c1d3118d) (w 0x1c4432286490ea2 0x2c004851701ea 0x16725cfc049001a 0x1b840bf4ba183a6))) (q (q (w 0x2e8e10085968dc3 0x2e9615c82050ce5 0x2417e82ff0e36 0x1d1439f800d0016) (w 0x9741234ba79532 0x844d180dc9753 0x1cdc39f825d0046 0x268e54c874506fa)) (q (w 0x2ac1ae86970d95 0xcac0f1812b088a 0x194c1198a95048e 0x1d1c3a584e1153e) (w 0x268c23984a9093e 0x1d9c17d82d5174e 0x3400580170012 0x97411787350096))))))) (q (q (q (q (q (q (w 0xdf439b873f0e8a 0x12409f845d0ea6 0xb02055ca9916ca 0x231c5cb435d83a6) (w 0x12407a86490e36 0x2c055851b0e22 0x2ae5c28009001a 0x127c07ac13f01b9)) (q (w 0x1b2e02480230042 0x340058009166d 0x2cde01a841c9347 0x1b0c36485a30d4e) (w 0x1cd439982350036 0x91c052894506fa 0x9745b2875308fe 0x1d3c39f8a990e8a))) (q (q (w 0xb543b346a78156 0x2c00486a70d87 0x2a643a2843f001a 0xb4c097832a8d4f) (w 0x2e5e09f80da8d93 0x1b243538195054a 0x8c01082470132 0xdf439b822f0092)) (q (w 0x278454c874504ba 0x1d4c006800b0012 0x1a3a353c73f16ca 0x13fc33686730bc2) (w 0x9240bc875708c6 0x11fc54c874504ba 0x1d3c5b2875313c2 0x1a9c17e873f0156)))) (q (q (q (w 0x1b26004800d0016 0x1b245cbc099172d 0x1cdc02480230042 0x6541528b6506fa) (w 0x4d2364c22f1532 0x8d419880ff16d6 0x8d25b5c04305a6 0x245b5801b0d86)) (q (w 0x1afc21f800d0016 0xc9400d823496d7 0x27b45b54ba7825e 0x1ccc35f8ba71592) (w 0x227a35fc43f0e6a 0x1ccc35f86a3166e 0x1aea35fc47f0e6a 0x119428183810dc2))) (q (q (w 0x4052824908c6 0x1d1c35386c90d7e 0x1cdc39a87330966 0x11fc12e894506fa) (w 0x34005800913c2 0x2ac3a78b650ea6 0x1afe39f8a990e8a 0x8ca032c07700c9)) (q (w 0x149454682d1128e 0xe2a364c735002e 0x1b2422283471146 0x1aec075870300ca) (w 0x140456685030da2 0x5c124846308ca 0x2a544a287350e66 0x1d3c5b2875308fe))))) (q (q (q (q (w 0x1d1439f825d0156 0x17b4339438b9532 0x117c2ac87570d93 0x159a368c2fd09fe) (w 0x13843b346e18312 0x15d41e7841b0a52 0x84006800b0012 0x2e024f6c753004e)) (q (w 0x16362f785d90b1a 0x8cc0a382d10389 0x163450b85cb02b2 0x15c36b87270aae) (w 0x1cac58e8387113e 0x1b44230837713da 0x5c1c580a50486 0x268c32a87350e66))) (q (q (w 0x278423f874b128a 0x1d4c006800b0012 0x1d1439f825d0e9e 0x1afc25e839d1532) (w 0xca20e2c0ab16ca 0xe2e168823303b6 0x2c741c1894f02fd 0x5c550850308c2)) (q (w 0x5fe23f87350e66 0x5fc0a286c30465 0x91c12280a50716 0x1d2c54a8945038a) (w 0x2c00489e10d7e 0x1d3c5b28753001a 0x1d1439f825d0156 0x25c20bfc7391532)))) (q (q (q (w 0x8428189dd16a2 0x14a20e2c47f0046 0x2dd412282490da2 0x2a84546869702ea) (w 0x1cd43998017113e 0x11fc3668a95128a 0x2ac3a78b650ea6 0x2a643a2873f04ba)) (q (w 0x5fc0ca82a5038a 0x1cdc11786bf0e96 0x244f08a9906fa 0x2d943a9800d0016) (w 0x3d20bfc0ab0e9e 0x8c01082470132 0x2a643a2825d0092 0x1cfc5b2837d0e6e))) (q (q (w 0xe2e0558b88838b 0x8c010817f01ea 0xdf439b8a990092 0x12409f40f596ca) (w 0x37431680da82ff 0x1cdc01180210716 0x2d9407a817f06fa 0x1a9c25e40f59532)) (q (w 0x9142a984608717 0x6ec2ba872b0cbe 0x2401284bb054a 0x8bc010800d0016) (w 0xc1c1be873704ba 0x141454c87450e7e 0x2d943a980f50ed6 0x163623980ab0e9e)))))) (q (q (q (q (q (w 0xc1c0558b650715 0x1d1439f80f50ed6 0x197a1c5c7471532 0x97448a46a78b92) (w 0x2a643a2873f060e 0x158235fc0f50ed6 0x9140bc87570d4e 0x2415086330e4a)) (q (w 0x1cdc12e800d0016 0x1d1439f830706fa 0x3d43b585051532 0x2ac3a78b650ea6) (w 0x6d42b146338d7e 0xddc2a9858d0eae 0x9142e484610716 0x1afc31982a50cbe))) (q (q (w 0x1cfc183825d045e 0x1dac2828a990e8a 0x1d3c5b2875301ea 0x91a055c4730156) (w 0x1240118021172e 0x2d941be873704ba 0x1cfc07a876b060e 0x2ae0558a990e8a)) (q (w 0x3d43b583070389 0x2ac39f8a990e8a 0x3d626e84468157 0x284c07a89010e21) (w 0x37439680a1017a 0x2c00481250182 0x2640118021001a 0x65c596854c8183)))) (q (q (q (w 0x1cdc14c872502ea 0x24043a780a1014a 0xb5c11f863b0e22 0xcac19782c305b2) (w 0x8c00b80250182 0x2a643a287350e66 0x1cfc1238099048a 0x24005800d0ece)) (q (w 0x2ac39e861f0e96 0xd8c53980808183 0x2945b989d9088e 0x1cfc39a80170142) (w 0x3d60558a990e8a 0x13fc09f897516b5 0x2c9407a8a1308da 0x3043a984e10916))) (q (q (w 0x2430f87670e96 0x8c010800d0016 0x1cf454c87450092 0x1cfc12380990156) (w 0x6d630e87628183 0x306055873d0182 0x716055861d0e79 0xfd422280c30895)) (q (w 0x227c34b83630a92 0x5c2ac8557082e 0x6d2061c7350e66 0x2a643a2873f04d2) (w 0x3040dac0ab0e7a 0xdf62f586728183 0x2e6c339438b973e 0xc8c15d85f50b92))))) (q (q (q (q (w 0x1dac17e80490586 0x1d1417f871b060e 0x34005873f1532 0xe2c3a8444b8012) (w 0x2c17e87670c72 0xc1c3b58009001a 0x2a643a2873f0182 0x19b4192894c8ac7)) (q (w 0x1d1450b868f133e 0x343b3875305fa 0x2ea2c6c0090016 0x18ec06e87110a36) (w 0x13fc09f89750e6e 0x1dac02480230042 0x1d1439f80c1060e 0x1d2c3b384e11532))) (q (q (w 0x27842b187530c3e 0x24055873d0c3a 0x295a319c00d0016 0x163431986730bba) (w 0x27843a584e10916 0x1cf430e861f0ece 0xc1c3b582fd0156 0x1cfc54c87450182)) (q (w 0x1d4c004800d0016 0x13342cc40c18ac6 0x177433988c703a6 0x167c3af87510e22) (w 0x194c4cf86390c76 0xb0c006800b0012 0x1cb4050824a8ac7 0x18ce2cf89328b1b)))) (q (q (q (w 0xe2e1c58b3d133d 0xbf430f874b14ae 0x1cf43b383070ed6 0x2a643a2873f0156) (w 0x1a9e006800b0012 0xaec38884cd0b29 0x194c2b1863b0b3e 0x1c6c3b382fd09c2)) (q (w 0x34005800905fe 0x1dac353875f0bba 0x2a643a2873f060e 0x187c50846bf8ea6) (w 0x2ac39e86bf0d87 0x19ec004800d0016 0xbf42ee866b0ce6 0x1d1439f83070ed6))) (q (q (w 0x295c353875f1532 0x3400580090ece 0x1dac33d8b9c8d4f 0x2a643a2873f060e) (w 0x19ca35fc6a70586 0x14ac27f86d18bca 0x1d9c35f875309c2 0xbf419280c108e6)) (q (w 0x2a643a283070ed6 0x24006800b0e7e 0x1cf4353861f0e96 0x296c3a943258156) (w 0x285c2d6844b0bf2 0xb6416b8323064a 0x5c18287670d4e 0x1d1439f87350e66))))))))) (q (q (q (q (q (q (q (q (w 0x3400580091532 0xd8c0318b988647 0x111c123824506b6 0x2c9416c854b0a92) (w 0x1d2c27085ad133e 0x1cd439980170c3e 0xc8c0da80ab0e7a 0x1d1439f80c108e6)) (q (w 0x2c00487671532 0x26f43b34325801a 0x24005800d0897 0x1afe5c7872c8d4f) (w 0x1a9c50884b10936 0xc943a98323036a 0x2c004873f0182 0x12dc35f46d7801a))) (q (q (w 0x1d4c36b87310942 0x2406081b5064a 0xc8c39f800d0016 0x15ec4b38464864b) (w 0x1d3c39682ab0142 0x8425084b7086e 0x3042398a99004e 0xc943af873f038a)) (q (w 0x24005800d047e 0x2ac39e8023004a 0xaac49987468557 0x187c3a584e10ea6) (w 0x2ac39e82c30ece 0x1afe004800b001a 0x3d40bd8ab71425 0xaac35787530d32)))) (q (q (q (w 0xd6c1b180630bba 0x9143b587510e62 0x24cc2238445048e 0x5c35f86370c72) (w 0x1d7c19187350e66 0x30423981b5064a 0xb6430f874b0e7e 0x1cf4161876705ae)) (q (w 0x24005800d0156 0x1d9c3278a990e8a 0x3d6004800b001a 0x1cf2155c9b30181) (w 0x1b5e05586bf8c3e 0x1cfc0da83230489 0xaac36b8a108e4f 0xaae006800b0012))) (q (q (w 0x149c48ac40d085d 0x66c1b083ad0752 0xc9436b81350e96 0x3ec34b870d0dda) (w 0x3d419481df0656 0x1d1419180c108e6 0xfd400b81b51532 0x1cfc12287350556)) (q (w 0x2a72293c1b50646 0x1b5c09a874b032e 0xaac07d86970dda 0xcac1928735002e) (w 0x3d419485270e4e 0x6d454c87450646 0xca40ed854a826b 0x6d454c87450646))))) (q (q (q (q (w 0x4d2155c0f50a4e 0x4d629382ab12b6 0x84012857b0375 0xaac4f587248557) (w 0xc943af872702e6 0xc8c07a8329041e 0x1cc40da8a990e8a 0x34004800b026a)) (q (w 0x2a645b987448a4f 0x30423981b50646 0x1cdc2548a128e4f 0x6d4123809b014a) (w 0x3400580090182 0x1d4a04dc3230e7e 0x12a4250872d0262 0x1d14006800b0012))) (q (q (w 0x2aca4a6c0c11532 0x10540ba85a314e2 0x49c4b4824b08ca 0x1cd439980170142) (w 0x11cc0da8a990e8a 0x240e289e10182 0xc8c39f800d0016 0x6840ba8698838b)) (q (w 0x204224854706b6 0x5c35286c70032 0x1c9c0e280ab0e66 0x1d3c39286d70e96) (w 0x4d4398809b129a 0xcac293832903be 0x2a643a2832301ea 0x1cfc0608473036a)))) (q (q (q (w 0x206006800b0012 0x140c1f783f50a51 0x4ac04086bb0d5e 0x71439b84b70ea6) (w 0x1c9436b874b0e4e 0x77c39a8733002e 0x1d3c04d83290a4e 0xcac09a8731129a)) (q (w 0x24060847301ea 0x6d4191800d0016 0x1632040ca990e8a 0xaac0e081730532) (w 0x25343a780810af6 0xcac10781350e62 0x8401280f50652 0x2ac39e8a990e8a))) (q (q (w 0x1d7c191873f036a 0x340058009064a 0x26e14282508103 0x8ca055c8b102f9) (w 0x2df439b40c1828a 0x243a78a39090e 0x3d6239800d0016 0x119209ac3150cd5)) (q (w 0xe0409c8175935a 0x843a784c1097a 0x4d20dac7470046 0x5cc12c41358cfa) (w 0xaae2f3876a838b 0x19ca191c1311719 0x129448043258636 0x2c448244c18162)))))) (q (q (q (q (q (w 0x19cc2fe866c8a4f 0x2c0425b81b48b1b 0x6d60408021130e 0x17f63b382e51651) (w 0x9e434cc73d047e 0x2401281b50e5a 0x96c011800d0016 0xe2a36bc623087e)) (q (w 0x18dc3a8876b0636 0x1d9c16182f70c72 0x1d14139873d047e 0x2c00480250dae) (w 0x12c0248023001a 0x6da36bc25b0102 0x1c9e0c589e303fa 0x943a2827d0e72))) (q (q (w 0x1cfe12d80810042 0x22c618a830d164d 0x253e39f894d8102 0x278c39282770d31) (w 0x1b5c3ab873f129e 0x340058009004a 0x1b5e12d80810046 0x8fc3b382e51479)) (q (w 0x1c9413b8b550e7a 0x2c004802513c6 0x20412d8023001a 0x1cfe04083130d0e) (w 0x1ce42b7818b0379 0x9439f874504fa 0x1cfe12d80810042 0xbf41278b4f0659)))) (q (q (q (w 0xcb604080230042 0x8401282230381 0x2c4252846e929f 0x241bb83811426) (w 0x259e040800d0016 0x10bc01a86a90e1d 0x15541d383a90822 0x24cc1b085b712ce)) (q (w 0x1d9c4a7857b0e8e 0x9f413f87390e6e 0x96c006800b0012 0x6da217c75f0a42) (w 0xa0439c822d030e 0x10bc4fc81b50e5a 0x1b5c3af873f0e56 0x340058009004a))) (q (q (w 0x10fc12d80810042 0x242fe41b58c46 0x2d52217c00d0016 0x16b43b5875f0cfa) (w 0xbe4329830d0c6e 0x204025804909c2 0x243b3842f0586 0x1c6a217c00d0016)) (q (w 0x18e431e87511412 0x2c00487670bfb 0x20421788b1001a 0x158a217c1b50ea6) (w 0x138431b876b0636 0x1cf411f876705ee 0x1d4c217874504e6 0x2c0048025036a))))) (q (q (q (q (w 0x12c0248023001a 0x1d1a0dac25b0102 0x15f450b842f8896 0x34004800b0af2) (w 0x1b5e27084448d53 0x9bc39c86a91689 0x3412d861d0e5e 0x19aa354c00b0012)) (q (w 0x94433c873f8412 0x1aa44fc894f862a 0x96c005800d0012 0x1d8c5c1876b0102) (w 0x26bc3a741b5836a 0x20412980990162 0x2042558b3e8d53 0x261e2588b7c92cf))) (q (q (w 0x1d3c1c089c70379 0x12cc24f87470afe 0x268e2a88021004a 0x13fc28289210ed5) (w 0x4943a784d70a56 0x840728b3f07da 0x261c3a980810046 0x9dc39c82790e6e)) (q (w 0x278412d861f0e5e 0x2c0da8a110c36 0x6da4d6c009001a 0x1d3c1168381138e) (w 0x12cc24f89a30e8e 0x1ce40108025135a 0x1cbc13c873704ee 0x186c4f0825b0c3e)))) (q (q (q (w 0x2c00481b51422 0x22c44f149ad801a 0x1cbc13b87390102 0x284430d89e10c3e) (w 0x340058009036a 0x268c07248b184b6 0x8c010822d0676 0x14c450087308677)) (q (w 0x4943a784d70702 0x8c0728b3f07da 0x261c3a98081004e 0x6dc0b9855906ee) (w 0x9e439b89ad0676 0x9dc39c8021004a 0x1cac12d861f0e5e 0x284430d89e11162))) (q (q (w 0x340058009036a 0x1d1c1c0874e930f 0x15644c384b3093e 0x26b419d81b702e6) (w 0x8401288b10e56 0x9e439b82770e72 0x278412d861f0e5e 0x240da8a110c36)) (q (w 0x1d1219dc00d0016 0x187c397833b04e6 0x6d4508861b13c2 0x6d6006800b0012) (w 0x1d3c1c0817f02e9 0x12c4259849f0e8e 0x4fa0bac0230042 0xcee07283ed16ce))))))) (q (q (q (q (q (q (w 0x124011802102ea 0x5d60058009001a 0x12401180210675 0xcee0058009001a) (w 0x6dc458c9890e49 0xbf41278329041e 0x340058009004a 0x261e0da80810042)) (q (w 0xb544c389e31161 0x12c40bf80db0ece 0x840ba87570676 0x1d140da80810046) (w 0x24006861f0e5e 0xbec2fe41758016 0x24006804b0092 0x187c3b3833b8016))) (q (q (w 0x17f6004800d0016 0x210a458c31b0e35 0x17f417e876705aa 0x1cb430f872f0e8a) (w 0x34004800b02ea 0x2dc12945fd8ea6 0x2ca24c3c0090102 0x261c59580810636)) (q (w 0x2400581750ece 0x2d9c5bc4175801a 0x2400685fd02ea 0x8459941758016) (w 0x1d9a2fec0490046 0x1cbc0ba874b1726 0x2c004800d0c3a 0x268e27089d8930f)))) (q (q (q (w 0x1d3c3a383610ece 0x1cdc4b385fd0976 0x5d43a58521130e 0x17f60058009001a) (w 0x261e335820904a1 0x2ca44d6c0810636 0x17f43a98b2b0cee 0x3400580090ece)) (q (w 0x8401287268bfb 0x4944db47278102 0xb1449a832b0e6e 0x241c3b5831b0e86) (w 0x7f40db8173049e 0x8c010802505fa 0x1c9c39587450102 0x93e00680090016))) (q (q (w 0x24d612881870101 0x204393857f049e 0x6d42fe81750e96 0xc64128424f8bde) (w 0x28bc0cf871b02e6 0x93c392815f042a 0x2c00487450102 0x2aba127c1b5001a)) (q (w 0x5c11b86cd00fa 0xd6c0af87350e66 0x1cac2a683630e4f 0x57c49c87310ada) (w 0x26ce006800b0012 0x1a4401a837b0751 0x5c34b86ab0d46 0xd24dbc7350e66))))) (q (q (q (q (w 0xd641d686910d42 0x1fc4db83ef07ea 0x564224807700fa 0xd842a488e303c6) (w 0x15ec2b787470e56 0x93c3af89b30e72 0x1d2c3a28733002e 0x34005800902ea)) (q (w 0x1934222424f836a 0x28fc26688c686b3 0x1d7c2ee8b550ce6 0x1c443b5831b0716) (w 0x1d2c040863b0c6e 0x12402582f702ea 0xb0c3b386390ea2 0x8c127873d047e))) (q (q (w 0x340058009004a 0xe2e33d89ac849f 0xe2c3a984e10ac5 0x5d43a580810636) (w 0x24005800d0ece 0xeb62d3875a8717 0x243b3838b1655 0x1cb21c5c00d0016)) (q (w 0x2404c80b10646 0xc8e040800d0016 0x11942ac80991225 0x179419243ef8102) (w 0x27d427f876b0ac7 0x1d4c06d80991696 0xf4421b84bf02fe 0x9c0118021079e)))) (q (q (q (w 0x278422e874b0102 0x5fe006800b0012 0x2643ab819104a9 0x5fc1bb846507de) (w 0x5d42fe824f0102 0x1cac1c083ee82ff 0x24e439c81bd0316 0x204010817f0e8e)) (q (w 0x1cbc12781750e96 0x340128023047e 0x5fe1c5800b0012 0x8c439b832d0d51) (w 0x83c471844900fa 0x6f40c581c10e56 0x941b089390e72 0x1d2c3a280810042))) (q (q (w 0x34005800902ea 0xc64040418b849e 0x2041918252865b 0x5d43a58745036a) (w 0x1cc45bd8753065a 0x1cbc0bf8a130316 0x24012838b047e 0x93c011800d0016)) (q (w 0x9417b823e82ff 0x62e02580490046 0xca2191c31f0101 0x2b0439c81c1041e) (w 0x6d4010802505fa 0xb1412785fd13c2 0x24006818b0e5e 0xe2e3a187450016)))))) (q (q (q (q (q (w 0x94451781870e71 0x62c39780810716 0x1d140058009001a 0xe2a0bfc17f0e86) (w 0x119404c8253065a 0x1d5a0c5c08106ee 0x29f42e485cf0abe 0x9c01083cf0836)) (q (w 0x242c5ab8a12865b 0x1c9419683770316 0x93c0bf8a17168a 0x1d14006800b0012) (w 0x1cac4e382508317 0x241bb83910646 0xcb6040800d0016 0xf3c1e884a10875))) (q (q (w 0x9c010804d065a 0x10ec29c866a865b 0x106c53e85c90646 0x8402683cf07a2) (w 0x2c0048a17004e 0xc8c129438b801a 0xe2c1bb84650132 0x62c3b5832d0e9e)) (q (w 0x5fc5a287250102 0x340058009049e 0x5fc50b842f0e8a 0x2c00481750e96) (w 0x16b43b34175801a 0x187c4c9872e82ff 0x2450b86a71422 0x285c0bf800d0016)))) (q (q (q (w 0x5fe006800b0012 0x1cdc0c5c49f167d 0x5cc0d08033072a 0x342ed8a8f0ac2) (w 0x2c9a127c7470102 0xe8c0d04323862a 0x253412881730ab2 0x2844040824f0e56)) (q (w 0x34005874706c2 0x169c3b3424f8012 0x2c004824f0eb6 0x25ec2a5815f001a) (w 0x5fc0da817502be 0x2401286990e8e 0x5d4011800d0016 0x1ce40c381bc82ff))) (q (q (w 0x204010802502fe 0x2d342258a16804b 0x5fe0058009001a 0x1cbc0bf89390e49) (w 0x2c004800d0c3a 0x3400580091722 0x94a0bfc74702ea 0x15fa127c9050646)) (q (w 0x19b4339867d0ab6 0xcb604083150647 0x13fc4ae81910ead 0x27843a3832d0102) (w 0x944006800b0012 0x945c1876b062a 0x5d4040817f0e9e 0xcb404c824e865b))))) (q (q (q (q (w 0x202127c1750102 0x146c191418b8316 0x18ec31b87110ed6 0x18f438d830d04a2) (w 0x2400680810ece 0x5fc0ba824f0016 0x8245d14025804a 0x1dac18a893482ff)) (q (w 0x93e0ba80811706 0x202191c57d1689 0xc544c3432d929e 0x5d40408b830ed6) (w 0x19f40c885808717 0x93c19682510716 0x2045c1876b062a 0x10ec1e7424f82ea))) (q (q (w 0xe2e0c88080865b 0x1cac2ac83770659 0x2433e867f0716 0x84006800b009a) (w 0x93c39f8173004e 0x2e0c3b5831504a2 0x960ba8081004a 0x13604f809d1639)) (q (w 0x1d7c3a8867d1221 0x243b385ad0b4e 0x20418a800d0016 0x1cbc3928993170a) (w 0x2c00482830516 0x5d60128081001a 0x2c00482c90ecd 0x289c2aa424f801a)))) (q (q (q (w 0x11ac2368377049a 0x1d12196c0810a36 0xe2e3a18175145e 0x85417e86d10ebd) (w 0x1c94098827b0656 0xe46006800b0012 0x19b4079853709a1 0x1d1c0198ab9049a)) (q (w 0xcb41c887530942 0x187c3a580490a36 0xe2c39e82870e5a 0x94040872516c2) (w 0x93c006800b0012 0x6d40ba87450e86 0x9363a186430ed6 0x243b385ad12d9))) (q (q (w 0x5d43a2800d0016 0x19cc2e485e5142e 0x24392831b0a36 0x934040800d0016) (w 0x1384361424d96c2 0xcb6006800b0012 0x153449c83f30e4d 0x9361268b848717)) (q (w 0x12c41c8c61f0559 0xe8e27983ed095e 0x243b382d50471 0xfbe0af800d0016) (w 0x10be1c0836115c5 0x2a0c0d0815d0185 0x32c04f809d025a 0x1cd43998017018e)))))))) (q (q (q (q (q (q (q (w 0xf62225c44906b6 0x1b742a483e90b16 0x2a0c44f835b0696 0x15642aa809f013a) (w 0x1cd4399801708ca 0x2c004872511da 0xfa6126874f001a 0x1cd439980170099)) (q (w 0x13bc562854a809b 0x3141b18199025a 0x1cc22384490896 0x5c44f8b1d0dca) (w 0x5dc02687350e66 0x3240cd832e8333 0x118c0cc81270246 0x1d140da8177009a))) (q (q (w 0x2439288ed02ea 0x9343a7800d0016 0x93c458419987d2 0x48c3b5832b0ce6) (w 0x2c00481270a1e 0x49e27f8081001a 0x8440ce8abd0a99 0x66e39a8733002e)) (q (w 0x66c0cf81551639 0x314064807b00e6 0x6d439a8733002e 0x2439281750e8a) (w 0x9343a7800d0016 0x8440ae819e833b 0x67409680c28423 0xfa44768463024e)))) (q (q (q (w 0x9343a785570b92 0x131439681990422 0x2c00487250a42 0x6d40ba8745001a) (w 0x49e28b8b948187 0x66c22384eb0ecd 0x5540d0819f017e 0x664061809f009a)) (q (w 0x6d439688ed07d2 0x2439281750e8a 0x1314290800d0016 0xe2a026c24d0e9e) (w 0xa1c397899302be 0xe8c3a5804d017f 0x1d1401281b50102 0x2c004872502ea))) (q (q (w 0x2fc040404d801a 0x5d43a28025036a 0x3400580090e4a 0x30e03e83ee817f) (w 0x2c004804d16bd 0xe44012404d801a 0x66616a8232825b 0x4b41438b3b0e5d)) (q (w 0x940da80810ece 0x284439281750e8a 0x186c004800d0016 0x3400580091422) (w 0x1cbc532872c825b 0x6d40408289052a 0x2c0048725004a 0x19a20cdc12d001a))))) (q (q (q (q (w 0xf442c0860b0bfe 0x1dac1f48377079a 0x8427f85050a02 0x12fc3a98551004e) (w 0x10bc398843f009a 0x4b40cd80bf0e5a 0x2c392824d0e9e 0x14ba0cec00d0012)) (q (w 0x1cc40ce8461140e 0x1cb425f8131085e 0x4b421f819b017e 0x9c010804d0ea6) (w 0x2439281750e8a 0x9343a7800d0016 0x2c0048b66804f 0x48402b404d801a))) (q (q (w 0x1a541bc88ed126e 0x3040be86df0dc6 0x15643b382d5160e 0x1d3c25687470702) (w 0x5c0268b7907da 0x6d412087350e66 0x1cb40ca81750e8a 0x9c142872f0522)) (q (w 0x2c0048081004a 0xbf419d404d801a 0x1cb43b382d51086 0x1cbc02687530522) (w 0x2040128027050a 0x1d140058009001a 0x2e2c379404d82ea 0x1cb4026874b036a)))) (q (q (q (w 0x1cbc0ba87450522 0x2040128027050a 0x9e004800d0016 0x1c940af864f0a95) (w 0x2401280810516 0x27e43b3800d0016 0x8cc006800b0012 0x27e4145872502be)) (q (w 0x2c0408025036a 0x2c32026c009001a 0x18f43b5871b03a6 0x3400580090c6e) (w 0x8bc19082fb0102 0x18e43a8804b0092 0x1d9c006800b0012 0x24006800b009a))) (q (q (w 0x15e16d8232809b 0x5743b385b90a95 0x13439e82850e4a 0x2c00480250102) (w 0x5cc48d40bf801a 0x24529819f0e62 0x14c2060c00d0016 0x10dc3a98131065a)) (q (w 0x1d5c2b686130836 0x1cf41418745004e 0x4b60128081009a 0x4b43a383610d85) (w 0x176c060820f0a9a 0x152c2cf85ad0ebe 0xa1439286390ea2 0x1cf40da828913c2)))))) (q (q (q (q (q (w 0x1d9c0128081009a 0x1d5c006800b0012 0x13435f40c1804e 0x3042a383591422) (w 0x3400580090ece 0xc6c5cf867282eb 0xcb43b5871b0ea6 0x2432986370c7a)) (q (w 0x66e040800d0016 0x8543af85db02ea 0x18e43a880270eae 0xa0c3a282850e4a) (w 0x94040804d0e7a 0x3400580090ece 0x15b45a4812c833b 0x167c2d6875f0bb6))) (q (q (w 0xaaa096c0270eae 0xea20cdc19b0c6e 0x1c340198a93122a 0x151c09686970e8e) (w 0x9ec0cd85ad0b6e 0x1d44060819d1622 0x1d5c39a80170c72 0x1c941418745004e)) (q (w 0x204026873d050a 0x1d9c05f81b5004a 0x9e004800b001a 0xd8c1ad80731169) (w 0x152c2a4844702aa 0x1c9439a8733002e 0x1d1416c80bf050a 0x1d9c01280810506)))) (q (q (q (w 0x1d2c004800b001a 0x13439e80270c3e 0x1d9c013865102ea 0x5e006800b0012) (w 0x2c340e983ad0a95 0x12c024876705f6 0xa544f0893f0e36 0x1c940af828d0e8a)) (q (w 0x1cdc143872f0522 0x2c0408025002e 0x2c5a38009001a 0x2d8a00bc009001a) (w 0xa3436540258bd2 0x125c39b818b0162 0x1d4c30d89e11472 0x204006800b0012))) (q (q (w 0x28441f6876716ba 0x11cc006800b0012 0x30c3a24027802e 0x2414a828f0e5a) (w 0x9c040800d0016 0x11dc5a987368067 0x3400580090922 0x1c6a024c4730102)) (q (w 0x18dc3b5863d135a 0x2401987671672 0x259a019c00d0016 0x11d439b8a13052a) (w 0x340058009091a 0xc8c398404b8102 0xcc39c82930092 0x2c004804b0ea6))))) (q (q (q (q (w 0x9c00b8081001a 0x57c22089768067 0x284c59f82910e4a 0x1cdc040847308f2) (w 0x278400b80270926 0x3400580090066 0xce29a83cc804f 0x1ce439b8ac701e9)) (q (w 0x9cc13b827913f2 0x84006800b0012 0x96c23980810046 0x1ce44fe89f8809b) (w 0x9d413887310ea6 0x1d2c39680490096 0x2c004861b12ce 0x1d8c12d8473001a))) (q (q (w 0x11ec5c840bf809a 0x1d8c006800b0012 0x2fe05f874f009a 0x1d1413783230e71) (w 0x12c39887531602 0x1cdc30d874b0092 0x96c0268763017e 0x340058009004e)) (q (w 0x284a013c01708e6 0x124c23c8737158e 0x187430f89e10e96 0x84006800b0012) (w 0x5c23980810046 0x1b0a010c0270e7a 0xa1c4f0872d0926 0x9c39e80210512)))) (q (q (q (w 0x340058009002e 0x15e431a40098102 0x3605080c48017 0x8da00bc28b04ad) (w 0x55445a402182b2 0x9e2a5802382ba 0x27c231811d0189 0x67c0ef86968093)) (q (w 0x118a025ca83113e 0x9a026c465082a 0xd2a025c0230096 0x206476838507b2) (w 0x2fe1b1835b1165 0x14a2060c2d50ca5 0xc2432f40c38a0a 0x179c2b440f58a1e))) (q (q (w 0x5d61318232825b 0x3720c5c27f15a5 0xff41f1419b8966 0x68600488c2833b) (w 0x16ca02ac00900a9 0x2408341b58012 0x560048014820f 0x2932126c0091461)) (q (w 0x2452e424f8012 0x260048b0884eb 0x15a144c34708c1 0x84c35c405782c2) (w 0xb6e46688548557 0x1f343e882650f9d 0x1f7a191c7b70fba 0x444049432d8b96))))))) (w 0x4bc271852a8677 0x717 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,999919526484476058),(5,9445854494552153850025),(6,26599578017222485155717140),(10,13020446866),(11,7121298996997744017558),(12,145140366901257),(13,10182981046451145187346),(16,30789882634260),(17,1541626550355567458638367574507524),(18,129758144553147),(19,2190688424029140566354199616471044),(20,145140367032329),(25,557140423262763411513529344136),(26,145138219417609),(27,12396644407632502292552),(28,13423018121),(30,11275534473),(31,13423149193),(32,12080996517),(35,15089778950057228369924),(36,3247018800928868474900),(37,1148594558451811162241908863297452767048679428),(38,48384350740502),(42,13691617436),(43,68723235266605),(50,382835107129638931),(64,6693457643626540405895441571938371),(65,237708062813895730297963675654),(72,74961259993875254596665493),(73,810733705035423890),(74,954848893111279762),(75,954862087519248530),(77,855784546662424742),(84,193134967733996863837343711238),(85,1541596840701429704235576933351428),(95,1724175668055445663579429754945540),(96,563009333223759925),(97,4685909894469522219088),(122,572017631654584351),(128,48384216375325),(131,1071985916682657962),(147,1148550412104376539),(150,1148547113099509926),(153,1260124148895640681673680682831406977297547268),(154,1148550412104114359),(173,847518162059437576351500300422174919658356740),(177,10773132750418941878306),(181,94569275629730),(182,98967322140834),(183,98967590576290),(184,98967590600869),(186,544968543952085028),(190,1324087979945549858),(191,15839617191),(197,4464548950739855573017),(204,562985691307745316),(205,64382716206256697879199880),(206,130307833028802),(208,1071985916615409820),(218,132507057873052),(226,104465886789671),(229,1071986469458256035),(243,106663500726277),(264,292764765124894758),(267,1369129474381414440),(268,140203907596481),(277,77380144857966262831554733),(294,8781708647608557986005),(295,1085498367852232860),(306,463906499706937385),(314,1071985916682657955),(317,3578961117264002490393),(324,423386749323485251),(341,18776927656597554358921924727409786884),(357,4169256928723025199145),(365,69521130221648381806567465),(367,1541621604640814286542195166150660),(368,2515206977083842388215272709423108),(377,105565801365684),(378,14228742341),(384,3578961116714783645727),(389,954869236425367636),(401,69520319015335080343437364),(402,1148548761762881719),(406,8633886936558853742644),(413,851279295821291666),(420,12175256455500821782597),(428,563009882711302212),(430,129205368479898),(434,11953868503918762827842),(439,112163609419970),(440,116561655931074),(441,116561924366530),(442,116561924391109),(444,396364600863907862),(446,140203504943294),(452,12027664488512367419458),(453,3579091737048842248221),(463,3579091739247060246597),(464,292766415130648614),(491,8781708647608423366811),(526,3579064714900919623688),(530,508967238213673033),(533,9187383865151929393302),(534,12396716465226540220488),(576,1117015867252736089),(608,1013430327111508121),(621,981901275388715101),(630,1947341606001797778061369811271684),(659,7932969249239876427929),(689,1148550411030323383),(710,1148550411768807614),(721,1751943138014003206),(722,4169401061505099178013),(736,16108069098),(737,14942204997467551956996),(745,572019281593229374),(760,34156250072220786166644772),(793,15905497161),(805,14905536733287201587258),(823,8781505965831096737958),(824,1153061708514443454),(840,14351864145614343290884),(841,3579082729299831595033),(843,14499483139698522718212),(845,14794586003383372529668),(846,11695578040494670872580),(847,1842015130561413126),(850,3252489),(853,14315015698961427202052),(854,65289410679062857581273236),(855,14610163604140780027908),(856,3579091737047499776021),(857,562980743303897113),(858,3186983),(859,391847256133115929),(860,193141617342540602708081033220),(861,1783468335405596678),(862,3186987),(864,3187039),(866,3219749),(867,3252501),(868,140203236507838),(870,292764765661798441),(871,3186971),(872,140203907596478),(874,193137990159253389199483731974),(875,563003285641535556),(876,3252517),(877,3350821),(880,1071984270166769833),(883,3350833),(888,106663500726279),(890,923343489412268188),(891,106663500726409),(893,3252549),(894,3318085),(896,3187015),(897,3252551),(898,3187019),(899,106663500726289),(905,12876169661212082176004),(907,1148554810352296158),(909,873800593164091450),(913,2515296122368746694291070814126084),(914,873790697559441448),(917,1035934577795940454),(919,873797294629208116),(920,900826588974825544),(936,1053948976305422442),(947,106663500726396),(979,8265136757100646998196),(980,139650460000314),(981,55012766183314555660582953),(1013,7084369445960928378933),(1057,3578961118364319522841),(1073,15705260157),(1098,1117015867253227609),(1099,864790092622274615),(1100,864791196093849657),(1101,1008923977697927257),(1102,84672462872597),(1103,1765453936896114694),(1104,193138594659056679163395096580),(1105,2089281327771555914135819929124868),(1106,1040455223880638665),(1107,869299194237984922),(1108,1517755957390737414),(1109,111063829340231),(1110,1351788),(1111,1941669),(1114,1541626551262151142884897198227460),(1115,1062978719374139562),(1116,947885127744362360206465014053145063809138692),(1117,62129588461606),(1118,15033426016),(1119,15033917536),(1120,17047486560),(1122,105014770303139),(1123,140203504656538),(1124,60480052453449),(1125,1071985918763180234),(1126,463904850238169129),(1127,391847256200241177),(1128,999920078253678739),(1129,81919791005781),(1130,2089303614319446410256819423412228),(1131,7584178244),(1132,60480052191273),(1133,1067474072664383642),(1134,15705309280),(1135,1148554810352320734),(1136,1071985917487964323),(1137,5704851492),(1138,562982392772861993),(1139,1040449725718405270),(1140,1472719961117032454),(1141,1044962121573015718),(1142,56630755123279),(1143,12080054277),(1144,5),(1145,1148538315932745878),(1146,1013431976647631002),(1147,1058467972921188506),(1148,1148524020133961878),(1149,5906276357),(1150,1153061708514517182),(1151,8389533732),(1152,1013430327178879126),(1153,1121527164602867913),(1154,869297544769233046),(1155,69826572509222),(1156,56630687899686),(1157,69826572509254),(1158,544982288182976537),(1159,986392784549527699),(1160,1153061708514549950),(1163,130857386434599),(1164,66526292647941),(1165,1085498367583789222),(1166,77379554490082916455153817),(1167,81917643259957),(1168,1153061707239137463),(1169,1153058407294771353),(1170,999917328803635350),(1171,121510263562434),(1172,140754603073758),(1173,17181958366),(1174,869299193969451174),(1175,130857454854307),(1176,132506722295971),(1177,7248453705),(1179,463922444571959369),(1180,46734143561769),(1181,62129588314185),(1182,292766415130632228),(1183,544971292999589924),(1184,292766415063523360),(1185,265743167897444377),(1186,391848905400557599),(1187,292764765124861984),(1188,103913848504373),(1189,508965588677877833),(1192,7181344845),(1193,56629546901545),(1194,292766415130648598),(1195,3210026235240592629785),(1196,396364600863907848),(1197,7248388169),(1198,4464575988282216226838),(1199,508966138030923824),(1200,508967238280945737),(1201,8634076146023561093267),(1202,3579091737048506425369),(1204,544987237797257241),(1205,50583441154121),(1206,508967238280683561),(1207,423386749323370521),(1208,544987237797502998),(1209,83019436851287),(1210,4464548966684787482649),(1211,30789882683412),(1212,7969930299079092404295),(1213,4563836969),(1214,4611978783193049669652),(1215,109407715917911),(1216,60480052191267),(1217,3579091739248066535445),(1218,544986138151395353),(1220,32989107363881),(1221,4169401061505434837065),(1222,4169401061505434820681),(1223,382836758209134617),(1224,1941572),(1225,7248191529),(1226,1121520017173307590),(1227,16040648807),(1228,4464621025928227291209),(1229,62129588461638),(1230,15705137349),(1231,68727060791356),(1232,8389533764),(1233,563003285574426692),(1234,7584178212),(1235,1148550411903025342),(1236,1613932),(1237,8191327264448214138935),(1239,463919145969852438),(1240,17115575208504905251154860534378053636),(1242,34155954870290006558711876),(1244,34155954870290006558810185),(1245,414377899861418004),(1246,68727060734025),(1247,116560313409685),(1248,544971293200932886),(1249,1040453574143418569),(1250,508966136890007593),(1252,77078171666487937311948987),(1253,436899197540294726),(1254,1144020968852832382),(1255,9445881516150992011433),(1256,140754603065531),(1257,140754603090107),(1258,128655344173108),(1259,130307161989320),(1260,436899747228983364),(1261,1157531219791372454),(1262,436897548205678624),(1263,391853304453718041),(1264,1116999371088609400),(1266,1008912980031717472),(1267,17047388244),(1268,9445818464106941358256),(1271,1013430327178879174),(1272,14228119636),(1273,873798394140835894),(1274,572010484896292886),(1275,104465954169001),(1276,873803891698974784),(1277,9445854480807251869865),(1279,104466155388989),(1281,128657088553044),(1282,15705210964),(1284,129205368488123),(1285,1148548761561784510),(1286,1148547112294342846),(1287,1153061707440644286),(1288,954869784503271508),(1289,963876983758012502),(1290,90713736282165),(1292,188186230592470735450714275844),(1293,1117009268773986491),(1294,1058450378654703779),(1295,463922444504834121),(1296,1703910595355922394420617379184644),(1297,277323052425806766472993832966),(1298,9445854480257496055977),(1300,7248125993),(1301,130857655943341),(1302,1058466322244468931),(1303,35738087759913),(1305,1080994768224878794),(1306,9150593984536293089332),(1307,74962256325246108887744678),(1309,14631256189),(1310,17047175293),(1311,1157557611157856458),(1312,9371981917425580884038),(1313,131957099831405),(1314,8389484612),(1315,1144042956669296749),(1316,15704998013),(1317,1085498367583789254),(1319,130857387475107),(1320,16040362147),(1322,1053942376752324662),(1323,1053948976305422461),(1324,128657222770774),(1327,1071986469458493613),(1328,819754099503210553),(1329,864790095776915513),(1331,50583441154125),(1332,53332220223565),(1333,436897548071247901),(1334,7181017129),(1335,53332622901265),(1338,4169256928723025174569),(1339,16118532512258951235297370969856851972),(1340,1008922878186037335),(1341,8855491107651666583633),(1342,508967236401635369),(1343,941305654743367768),(1344,292766415130632212),(1345,17115392637100354808231985657279463428),(1346,999917878961954969),(1347,999917329071923353),(1348,436899747094503449),(1349,544967994061987881),(1350,118780540864369113610452996),(1351,1085496718383702214),(1352,62129789739085),(1354,382841706212925469),(1355,3578961118364319547423),(1357,18777576772942704948729304929297022980),(1359,414379549934395411),(1360,1349327128194097638585494327518717753792970756),(1361,132044181597475706154202741436719023833092),(1362,30789882683409),(1363,9371810780636921716795),(1364,3578961118364252413977),(1365,9371810749846099763241),(1366,79791760677936261377589272),(1368,17046667323),(1370,164712784203381056677191303495649297743876),(1373,20106541040451789145164954039392190468),(1375,499951241590923343),(1376,66524480446505),(1377,2080827),(1381,423386749323091987),(1382,118478309418473756358213638),(1383,3246910714537811582984),(1384,9371909829042063024217),(1386,123159329726664),(1387,66498779238544706291056787),(1388,8388976681),(1389,98966449619093),(1390,104465954168995),(1391,130857387475127),(1392,436900846807654432),(1394,128106796474565),(1395,62129789337645),(1396,1035897741606002758),(1397,279803768318192311703793876996),(1398,423386749323518019),(1399,13624737989),(1400,60480052076579),(1401,999917328266616985),(1402,12433447803443052937220),(1403,5906292743),(1404,7584202769),(1405,62129588052009),(1406,982950083301467676342885597188),(1407,1080956277935153192),(1409,70125667436420724566597785),(1410,12629146746706792224430061777502388228),(1411,270246767524782099),(1413,15033409632),(1414,1148521271623344298),(1415,963140927015837300539846164486),(1417,104466155413658),(1418,58035449955533356006604954),(1419,414379000178581529),(1420,77380144799410672119652512),(1421,126458200121541),(1422,2089303612202645521708964930174980),(1423,75264524574546076341141640),(1424,15906717853),(1425,7248191533),(1426,68725651284013),(1431,9187528014428489965762),(1432,1153061708111863998),(1434,423386199433338905),(1437,562985691307745321),(1440,7158093394406944571445),(1441,1044936279962452104),(1444,130857454854321),(1450,140754603090110),(1452,3431477241615212781604),(1457,130857723322555),(1460,869295895434567830),(1462,1153061707440677054),(1463,8781519478278843605158),(1464,414379549934460957),(1465,3247009798679496687645),(1467,544986138285875220),(1471,60480052453455),(1475,9187564034978299257016),(1481,563003285439946777),(1482,1148550412104376542),(1488,130857655943355),(1489,130857723322535),(1490,1148539963522384059),(1492,292768064330965014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1846902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30e21384df0185 0xe2a1c8c25d0489 0x2a5405f43a388ea 0x30454f823306b2) (w 0x153a1acc27305aa 0x1ffa1d4c01f003a 0xe8641588170742 0x17b41d6c3170cd5)) (q (w 0xfb62db895a87d3 0x15bc1f7c1890ac1 0x10dc256853a882b 0x102408a8054885f) (w 0x112e31b88008883 0xdf223dc485126d 0x23140834485863a 0x1ca2248c59103e6))) (q (q (w 0xbb402a44938d3e 0x7542cd44af85d6 0x156e247896a8a73 0x168c0aa86a11559) (w 0x91408f8381163a 0x55612480a50142 0x40c0b581a70679 0x94415c82bb029a)) (q (w 0x13c1868283047e 0x53408288a6829b 0x2c6c1ea414d861a 0x19c05d41a787a6) (w 0x134a2c5c0e501c6 0x169c499459181e2 0x16e657a842c8b67 0x8ca2fec2d50469)))) (q (q (q (w 0xb3c11a45ff85ba 0x193607882be859f 0xcc234ac1df0651 0xf7c2674699842a) (w 0x103c20c85f28d4f 0x1afe20c8abe8d53 0x1b0e34f871d0a21 0x1b2e2da82130be9)) (q (w 0x11b236ec0fb0655 0x5142a546e3893e 0x1bce1a883968dcb 0x152a388c3071199) (w 0x11d44fa472783c2 0x1bbe37e86ee8e53 0x17d237ec5e11235 0xc54496472d8b42))) (q (q (w 0x1cd62d085f28e67 0x13842ad47378852 0x1cf64a3854a8e73 0x264a03dc07b088d) (w 0x170c325473f8b5a 0x1d0e0ea85968c97 0x11343a2c06f047d 0xb8a226c36102a2)) (q (w 0x52c0b542e38d3a 0x7840ee819e8d3b 0x1d1e18d825083bb 0xe420ccc2730331) (w 0x8ca3a5c30702f2 0x1ca442e474f84ba 0x1b5a394c84f1126 0x21c03647538916))))) (q (q (q (q (w 0x1d6e03580b68eaf 0x2d23afc63d100d 0xa2c5b4476380d6 0x10562f184148517) (w 0x1b3220ec47d0839 0x16c36a46cd84de 0x1dae0168a828dab 0x2fa3dbc02f1639)) (q (w 0x7401140bf803a 0x8e5378132803b 0x2c8a099c10500a9 0xec0df48b18b56) (w 0x230e01d81c09167 0x19a2462c6770cd1 0x146628c89138416 0x283a48ac1fd037d))) (q (q (w 0xdca28cc6770a32 0xe6c1e883d307fe 0x2dc23d8011107a 0x18ac14a803d0f66) (w 0x94412c82930c5a 0x13fc30d885d10fa 0x11ee3228884852b 0x19b428b88670bd6)) (q (w 0x205a316c6770cd6 0x145c433831d0c92 0x24d646c87c89237 0x244a4a6c647102d) (w 0x18b633b862d1236 0x1f2441e89230f65 0x205c51789611552 0x172c18a831b1056)))) (q (q (q (w 0x233a48dc2fd0b42 0x248c49a494f84ba 0x258441e894f0f66 0x253249ac5a10b96) (w 0xbf449a882b0622 0x19163228866926b 0x82c334894f8a36 0x246c3ff893510ba)) (q (w 0x18b4439861d0fca 0x246e445888510fa 0x1f2249ac94f0cd9 0x2cd43d989231326) (w 0x11841c0883d129f 0x217414a84750ffe 0x19b427f8209126a 0x22142d0891b0cd6))) (q (q (w 0x18743f2861b109e 0x21f4445862d10e6 0x246e23a8936852b 0x97c0af85f11325) (w 0x235449185570f92 0x1d944b784630f66 0x246c41e84750f3a 0x11841c3838509fe)) (q (w 0x17c6495847509fe 0x146c49ac64910cd 0xe9c1bb846b12b7 0x20f424483610852) (w 0x2aa43d984ab1246 0x17ac335496785fe 0x20aa4d6c31d130f 0x19ac40b831712ce)))))) (q (q (q (q (q (w 0x17c442e85eb135a 0x186c427861d0fca 0xc5c162882a8be3 0x17ac4d6866b102e) (w 0x26224b3c61d0fca 0x259c2f887c904be 0x261a2f8c61d0fca 0x17c43ff8967863e)) (q (w 0x21f431688731116 0x256c42e4295852a 0x15e44e789d7129e 0x165c2cf89930f92) (w 0x1c5c27f85dd0406 0x186c42789d3102e 0xc7c3ff861d0fca 0x22144e9894c8be3))) (q (q (w 0x18b414a8b550be2 0x17c60e98106852b 0xec09f810b01c1 0x9943d987c90856) (w 0x17c440b82ff1552 0x94c3ff891b107a 0x1f94439882b09fe 0x253630d884f0c3a)) (q (w 0x504085803b01c1 0x25bc3d9494f827e 0x1f244a7842b12b7 0x253444285cb11b2) (w 0x20f423a82530ffe 0x21cc44584ff1236 0x11d44b9861b109e 0x21cc30d884f10ba)))) (q (q (q (w 0x17c423d494d89fe 0x1eca23dc649102e 0x11ec43346499512 0x1994330894d0a36) (w 0x19d433c86270c52 0x253623a846088f7 0x25344a7c9ab10b9 0x253a4b9c2fd04ba)) (q (w 0x19cc17e89730a02 0x253e1bb825d132e 0x192626c8a850c91 0x192442e84751395) (w 0x19261bb894f0ffe 0x27641aa8a7f0795 0x140450f883d08ea 0x1364324846b10ba))) (q (q (w 0x18743f2861b109e 0x42420284fc8a03 0x192617a84d5099e 0x10ea4a7c4751371) (w 0x100427e43f787ee 0xfdc26a84cf0212 0x85413781a492e7 0x1fc05f803b0f92)) (q (w 0x111c4ec8a9f0f66 0xc43ce877f1512 0xae24c4c85d08ea 0x26b618e89ab839e) (w 0x1ac07989b38dee 0x4244c4846d071a 0x135426784d70f4e 0x20ac43987e5109e))))) (q (q (q (q (w 0x26de10185969313 0x272e2f589c78ce6 0x13f41f1804f0b8e 0x273e33a861b07f6) (w 0xc742e3804f01e5 0xf8c2f58673138e 0xbec4d649e380d6 0x278c028805301e6)) (q (w 0x273c268806b0dee 0x26241a8839b08da 0x192430e83cb07aa 0x222c280886712e6) (w 0x189431386791056 0x19d443e847b10e6 0x140630d862d052a 0x21742358377074d))) (q (q (w 0x12241b08429129e 0x222c23d8501107a 0x21cc14a86750c4e 0x186c43e884f0c5a) (w 0x1f4c060881a852b 0x1f54060881c88f7 0x11ee2d6847b137a 0x20e2242c4851485)) (q (w 0x187423d884b1266 0x11ee33c82950c36 0x11ec1ea838d1365 0x135c3d380f3090a) (w 0x1354267806b0212 0x186c30e864912e6 0x11b43128679052a 0x121618f8adc88f7)))) (q (q (q (w 0xec61d883b70815 0x140600a84850169 0x136c42284dd10c1 0x1f8419687dc89b7) (w 0x1f640608820865b 0x80c2ce44dd8c76 0x208631d88648c5b 0x187433c84dd0b5a)) (q (w 0x137630d829509b6 0xae4430c06b01e5 0x14c1fd82fb09a2 0x17ac10283e300a2) (w 0x253e31e880290cb 0x26263e780c11005 0x18f44d9c5ad1025 0x273e2d687e0937b))) (q (q (w 0x19e430e866310c9 0x24ac26e847b06a2 0x1f3a331c46b08da 0x13c27e48658c7a) (w 0x13440b783fb13c7 0xf43b1800f0372 0x189430d861d0a02 0xd44236892b0c52)) (q (w 0x271c1f1450188d6 0x53c0b8805303e6 0x1404057803b002a 0x81c18f820303fa) (w 0xd441ea86630ce6 0x19244b9847b0de6 0x11b4495862509ba 0x11ee30d861d08d6))))))) (q (q (q (q (q (q (w 0xf2c26ec3510735 0x3ca280c2f507ee 0x135426786298212 0x97413787b88cc7) (w 0x1eae3d587b884df 0x1eea3dcc15f0f75 0x1f624e3c8130e7e 0xfec1f147d98c76)) (q (w 0x27b631c87de93d7 0x2c7c1e9834d124d 0x14ec14f829d007a 0x15dc21b84b5170e) (w 0x27f631b87e493eb 0xf7c1ca4a018c3a 0x1f9c28b87d8940f 0x280630e87e51402))) (q (q (w 0x53a50bc6370fcd 0x124400a4a27831e 0xf7407780f100aa 0x2dbc0b84a3187be) (w 0x81c2b04a398292 0x294e50087da949b 0x296e30e86390fc9 0x186c3ea84e114a5)) (q (w 0x2532529c61d0fca 0x240c2af87d706ee 0x1f6c27f861b0faa 0x187433586251402) (w 0x101c4bf83ca9207 0x11d42ca8a330806 0x186c3ea87d70a02 0x296c3ef87db09fe)))) (q (q (q (w 0x146c3ec45018c3a 0x189431389030a02 0x18743f28a010cd6 0x1f9418e88648a03) (w 0x1406280861d0fb3 0x1f84280898d0fa5 0x294c27f861b0faa 0x140630e8a010fb6)) (q (w 0x2192481c56b1499 0x1f94280867513a6 0x18743f28a170c3a 0x4dc0da86148a03) (w 0x17ac50b48658a6a 0x296c3ef8501129b 0x19ca280c61d0fca 0x140452d87df129a))) (q (q (w 0x18743f286370fce 0x18dc3e787e7063a 0x140630e87e50c7a 0x1862356c2a10d59) (w 0x4e42a1494d8af6 0xb6436e8652931b 0x280631e87e48dbb 0x9140bc817b02c5)) (q (w 0x1f3a50bc6af0db2 0x15ec4594a019402 0x1f644fe87e69167 0x27f60e685968fb3) (w 0x1342526c0ef057d 0x15d4475444f889e 0x294e1a883e091d7 0x2e14e86830015))))) (q (q (q (q (w 0x190c31b830d102d 0x29762ee824e94b7 0xbfc532c2691361 0x29ce1098ae694e3) (w 0x29fe2cd82050b29 0x222c541c6371119 0x18dc32088669527 0x224c31d88688c83)) (q (w 0x18dc4e64a998c82 0xc1c32f4a9d8ece 0x2ab627c84d2953f 0x2e92557c47d126d) (w 0x4244304ab3863a 0x11c425480b4956f 0x1ac42dc4ab988d6 0x5e443545b98a52))) (q (q (w 0x82412c47f58fea 0x9c45834abd8cd6 0x9440688258957f 0x26be24189ae958b) (w 0x2b1e27d84f900a9 0x8ca564c2070df9 0x2b4e0b0854b03ca 0x153407e83f30d5d)) (q (w 0x15256ec233046e 0xaec571c1cd01de 0x8143354ae78572 0x1a560f2869495eb) (w 0x2da580c30d04a1 0xc6c3a382590522 0xba417380549613 0x2c762f6866a9623)))) (q (q (q (w 0x133c07783dd00a9 0xbbc02a4b2789a2 0x18140fb42ef85e2 0x11e423242f18c1a) (w 0xa3614689049653 0x2cae2ef82230c25 0x8fc06d810d027d 0x2cce3478668965b)) (q (w 0x2cde41e8639106d 0x29fa59cc28513ed 0x1b643574b3d87be 0x2d160fe8614967f) (w 0x1aba5a3c30d0575 0xb541954b4b8e06 0x2d3e0c38256969b 0x9625a8c1590d21))) (q (q (w 0x2bc0364b53830e 0xb2e13e82ca96af 0x85a07cc0f90da9 0x8544af46eb8dd6) (w 0x2d762f3867296b7 0x134a48ec4371239 0x47c4744b5f933a 0x55412482450712)) (q (w 0x5560bc8557082e 0x4a429581210191 0x21d428a885e8253 0x26325b0c48b08f2) (w 0x14c17c498d8d0e 0x1ac05d4b6580a2 0x2da62578a4c96cf 0x2dae2cb85bd036a)))))) (q (q (q (q (q (w 0x2dbe02a83dd049d 0x1c6a5bac8a30489 0x44415f4b798c7a 0x18e44474b7b81de) (w 0x15225c0c88316fb 0x27b43f24b839486 0x2e2631c8876970b 0x2e2e42c88d710ad)) (q (w 0x224c5c6c63f1109 0x222c4d28884971f 0x21d456888909723 0x1f1c4c987e095a3) (w 0x18dc31c8886972f 0x21e41c088389733 0x1f2c39f87e69073 0x217428288729737))) (q (q (w 0x25ec3f24b9d9126 0x264c3f34b9f8f92 0x2e9e3e58a47174b 0x15324bdc97b0f95) (w 0x2e9c4494bab82a2 0x2ebe31b887c975b 0x21d24bdc97b0fcd 0x2ec644988510dae)) (q (w 0x2e325d9c6370f91 0x57c3e24b8d8c6e 0x2ed62a68a450fbe 0x2ede02880f309a5) (w 0x2ee641b893710ad 0x1f0a18ac3151665 0x252c3e947f58fea 0x1f4e3ee87d70fbe)))) (q (q (q (w 0x2e0c44588d71109 0x216c23e88709707 0x3ca23ec89b1076 0x191c442489b820a) (w 0x21425ddca49102e 0x1a1c30a4b6196c2 0x26de10589b6977b 0x28f45dfc643102d)) (q (w 0x2e3e5cc8b8e9783 0x16844454bc38a72 0x53a521ca43110a 0x2f1e1038bc5839e) (w 0x21f442e894b1115 0xdc25e4c83d110a 0x1f225e5c3af069a 0x2f363f2882b145e))) (q (q (w 0x123c4244bcf902e 0x291c4994bd1906e 0x2f4e428883f1126 0x1faa44dc0691135) (w 0x97441447eb912e 0x1c8a12ec7eb0ffa 0x29143a847eb952a 0x2f5624488528ea3)) (q (w 0x10e249cc9391091 0x29d25ebc3bd07fe 0xd341ca4a7585aa 0x2f6e31e881297b3) (w 0x1f9a5eec3af17b1 0x223a5efc80104c6 0x1f3a5f0c8150c7a 0x18542bf4be38f72))))) (q (q (q (q (w 0xc745c74be58d16 0x252c4134be79776 0x206e40f881b1046 0x217a411ca570ecd) (w 0x1f0223bc83f08ee 0x205a16dc7f105b6 0x12ac3b147c19562 0x224a52bc47108d6)) (q (w 0x133a5f4c8870c72 0x82c2ca4beb933a 0x2fbe31e889297db 0x2fce5e08bf19032) (w 0x22445fac637111d 0x2f9e4db8be697ef 0x2fe635388d10029 0x18dc5cdcb9b1119))) (q (q (w 0x2ff623c844497f7 0x2ffe427885d111e 0x1f22314c62909a9 0x1ffc415887d04ca) (w 0x82c5a24c01902e 0x300e31e8814968b 0x1ffc43e88cd0f91 0x62e16a818a980b)) (q (w 0x3004191863d138d 0x30063d488168647 0x1f82603c14f0029 0x13dc02a47d38fa6) (w 0x441ef86289813 0x302e28d846a8c53 0x1ffc606c6b70f65 0x244a607c85d0fca)))) (q (q (q (w 0x23343fc4c118a36 0x1ed2609c8770f8a 0x20b444987e70316 0x224a0c5c8751122) (w 0x166a60ac88d1342 0x18e44404c17839a 0x2e0a60dc88b1833 0x7f40fb4c1d86aa)) (q (w 0x11541b94c1f8406 0x242442e4c21880a 0x21b2484c83d10fa 0x3012611c8490ea6) (w 0x1ffc415826b05fe 0x301640b888f0f92 0x14ec612c4f3124d 0x1852613c5170cf6))) (q (q (w 0x57c3f24c29844a 0x205c181882a9857 0xdbc20284ce985b 0x2f8c2a6436f95de) (w 0x295652a8548985f 0x30c61e083bd0a75 0x225e44b825d0f99 0x1182619c19104b1)) (q (w 0x2bbc51f4c35870a 0x20f261bc56d1662 0x30e642e887d126e 0x20144048aaf101d) (w 0x30e461dc63d1616 0x145c28d8c3d88fa 0x2eec61b836f09fe 0x2b044f04c3f97ce)))))))) (q (q (q (q (q (q (q (w 0xb26392871b0592 0x45c1008ac50281 0x1c6c0e48b6e8e37 0x133430f845905e6) (w 0x19ac51f859705ea 0x309c2ee81350b1a 0x2eec61f83c1077a 0x23943e8471b97ce)) (q (w 0x1eac12382ff0f7a 0x1f8a3deca61185e 0x20543fe88291282 0x50407080990f7a) (w 0x27e23dec2a5024a 0x1b40e5872f0592 0x162c08b80b916de 0x116417982a50f7a))) (q (q (w 0x163417a84cd0c3e 0x17741aa8c050b2a 0xef4613857b0786 0x30fc1e083af1816) (w 0x1c6c5f38bbb186e 0xb2433e866a8593 0x30845dd85dd17ce 0x1c6e44d84d28593)) (q (w 0x165a3dec21f0419 0xb245f948e583a2 0x200c18387e88593 0x1a2409d85409283) (w 0x17b40c4856893c3 0x964148875a9583 0x29fa562c18704a2 0x26cc2a74c2185ea)))) (q (q (q (w 0x153e3e08ac317c6 0x2cc43308ba30259 0x153e30f854e9747 0x30842a78ba316b9) (w 0xd542c28581075e 0x153e5dd82c917ce 0x15d457785e90b29 0x2f8e31e880e9747)) (q (w 0x165a4e5c9cb1775 0x194a610c5eb0392 0xa6c09f49bd937a 0x2fca0cdc19b01c2) (w 0x239400a49cb9396 0x30be0c0814e984f 0x165261bc5eb14bd 0x2e261fc2f50bd6))) (q (q (w 0x1b40db892d0536 0x133410081f90d1e 0x165c335801502de 0x30842f588e50b2a) (w 0x302c61f84590c3e 0xebc1e183c117ce 0x2eec2a78ba30afe 0x522a7c9cb0592)) (q (w 0x30524e5c1c9185e 0x190c4074ba39782 0x30fe3218812985f 0x2fca620cc2f0b9e) (w 0x308402a454f8a9e 0xf7429e81031887 0x133c26883c1077a 0x3116612851706de))))) (q (q (q (q (w 0x1e8e13182790f45 0x153c62283551745 0x15a2164c2c91776 0x191c441454f8402) (w 0x311617f881c9747 0x52623c0670029 0x2e8c40a4c49949e 0x112407f84449747)) (q (w 0x311662287ee9897 0x15242d88b3f02c5 0x13844204b3f8a9a 0x18f44064c4d90a6) (w 0x31465378794989f 0x310c629c0ed0029 0x207c17f82da98ab 0x1fc216dc8090fe2))) (q (q (w 0x1fec3fb87f91296 0x3b462147ed8fda 0x1fde31e88088fe3 0x315e2fb81df0be5) (w 0x3166406864710d9 0x316e42b896f0f59 0x317601c82a7036d 0x301e2cb8209180d)) (q (w 0x317e3f382731059 0x301a630c1d1029d 0x8740fb4c6383a2 0x2034270880698cb) (w 0x2a9c40c4c67902e 0x308e6118884954f 0x221443686d71091 0x944066825898d3)))) (q (q (q (w 0x47e08f889e98d7 0x2172636c515099d 0x20f2637c84f17fa 0x21744458873136a) (w 0x2ff440449b590fa 0x19dc5b64c71900e 0x3136626885c96db 0x29e44188bd51081)) (q (w 0x203436b88069063 0x21ca36bc831102e 0x13845e648318c7a 0x28bc3ea4a799062) (w 0x187453c87bf103a 0x2172517cb6d18ce 0x20c6418863d13b2 0x20c6418863d109d))) (q (q (w 0x203440389d91011 0x20c65b68a2f1062 0xcfc1a0829f0279 0x18743358b6503fe) (w 0x15f460588310cf2 0xdc45e580510782 0xb245b6835506e6 0x271c3e7483197ce)) (q (w 0x186c41849c78c7a 0x99440042c98592 0x206443f87cb105a 0xb261648bf284cb) (w 0x20643e58aab0fcd 0x173c46c48319782 0x222c3e487ff13b3 0x17745b74a2f90fa)))))) (q (q (q (q (q (w 0x2aae5e289cc94f3 0x2f125b2c517099d 0x2f0c54e4bcd8302 0xb2417a859116ca) (w 0x2f0e611888296cb 0x18e43ff895b10b9 0x8f411d8b2d1786 0x22545e2818d0176)) (q (w 0x15340a882e509fe 0x302c0e782b9099e 0x5429c83c31796 0xd542c88b6506e2) (w 0x8ee5f382c905ea 0x2e3a1e1c18d1789 0x164400a85390476 0x284a11dc2c905ea))) (q (q (w 0x28443b389e51346 0x2846270884892b7 0xdc211dc61d0475 0x8ee493823b0782) (w 0x2e3a1e0c517171d 0x187c11d49278a36 0x2cb60ea82c08477 0x220441286990f89)) (q (w 0x2d9652c885c8d33 0x2f2e3e489930fc9 0x8325eacc2b0f91 0x2d0439741a98352) (w 0x308e528866a9683 0x2f12615c63918d1 0x2f746244c73831e 0x2bbc2c885e10a36)))) (q (q (q (w 0x57c0ba4c758ada 0x220c3ef87c50ff2 0x15242d38bd498ef 0x31d45c74c798a9a) (w 0xb2460e856d06de 0x31ee2c88a9c98eb 0x31d6164802518e9 0x267463ec5910029)) (q (w 0x30a2640c2c918ff 0x31da614c5e50cfa 0x634641cb9f0c72 0x30a417d821f041a) (w 0x17940e782b90586 0xef45af80ef06aa 0x31d411d8be70b06 0xef660e82c91902))) (q (q (w 0x73c0c082230419 0x2f9c60e83bd0bca 0x53a1decc810592 0x6be0c18251035e) (w 0x8321dec3bd171d 0x2ee443b4c758302 0x23440f88c069773 0x2c9c0e682b9039a)) (q (w 0x301e1de82c917ce 0x166a640c0f1118d 0xaea642c4d3056a 0x13341ae4c87899a) (w 0xfe45734c85990a 0x14e42668b2c87f3 0xb246438c069913 0x301c6448c7d17ce))))) (q (q (q (q (w 0x32145f382c9077a 0xef41648be7180e 0x28746438c7a877b 0x256a603cbe70592) (w 0x2db428d8c810c36 0xef41aa8c0712b7 0x301e5f382c9143a 0x2f9c60383f9099d)) (q (w 0x186c17a43f98592 0xb246448c7b077a 0xef41aa895b17ce 0x256e5f382c91912) (w 0x19b2603cc631539 0x2c9c0f88c070c4a 0x2f9c1fc895b11a2 0x208a1fcc3bd0592))) (q (q (w 0x2f9c4ce85911356 0x2e3a411c3f90592 0x19d44e9495b87f2 0xdc42be8170980f) (w 0x1894611861b03e2 0x8ec5f38c7f12b6 0xb2441183f9077a 0xb261108c748477)) (q (w 0xdc60e381a903ed 0x21dc42b8bd1126d 0x123c41943bd906e 0xb9c0e38c6487f3) (w 0x208e53f8b8e8c4b 0x316a4adc23b069e 0x36c4848a550c72 0x6b40c38b6708b2)))) (q (q (q (w 0x71c10681730356 0x11f42c180550436 0x13fc1aa836906d6 0x6ae614813f0bca) (w 0x87c0fb84af0c41 0xef2484c055038e 0x16cc4264bd1948a 0x30e45e888831076)) (q (w 0x15340a8890906ce 0x13fc1aa81ab112a 0xb0c2578c828357 0x15bc1aa836b0572) (w 0x1ffc4b487b286cf 0x2f0c5be863910ba 0xae4310823d01ba 0x6445b38367097a))) (q (q (w 0x15bc01f85690402 0x179409f81ab0ada 0xd345f383551852 0x146c28b8bd709fe) (w 0x134c0778a7f12b6 0x161206ec23b069e 0x37460e41ab9582 0x37611d834f14fe)) (q (w 0xd3c06e8a7f1775 0x125442240dd8476 0xab4129423d905e 0xd3c06e84ce86cf) (w 0x301c5c740dd8476 0x37411d834f14fe 0x8ec1a78a7f1776 0x1f1449c87de81bb))))))) (q (q (q (q (q (q (w 0x7e419f456f906e 0x284443645b38572 0x206e40d88249213 0xd3c06e8a7f1839) (w 0x2c4c56340dd8476 0x131c53f423b8992 0x8ec06e434f81ba 0x24e61a78bbb17ce)) (q (w 0x31ba1e0c34f0781 0x249c44a8b811856 0x37426b83550782 0x21ca1a7c939069e) (w 0x131c41143c1989e 0x18e4412482381ba 0x29fc15d8bba924f 0x101449c84fd022a))) (q (q (w 0x2db406e84c9098e 0xd3e4118be7069e 0x222a411cb110579 0x1254436493997b6) (w 0x305c5c7495b906e 0x20f4464887c9423 0x7b41064bc390ba 0x2f5e22a80dc97a3)) (q (w 0x308e4418bfd1091 0x283e50785371815 0x31c2611cc2310ad 0xbd45084c2b8c7a) (w 0xd3c32484f700aa 0x3cc06e840517ae 0x13dc17a84d50022 0x2f5c1b9834f0c92)))) (q (q (q (w 0x19c2508c0dd080a 0xd5460b8b830cf6 0x284427b805505ea 0x10145eb834f0c92) (w 0x2f8217acbe701ba 0x283c17a8bff1856 0x2f9c1aa86491422 0x1014572834f09ae)) (q (w 0x192206ecbd701ba 0x2f9c06e8a1116da 0xbea06ecbd7069e 0x9f446642f583e2) (w 0x223c41587ff069f 0xafa507c87d0f92 0xfe2508c2bb0406 0x278a11ec23d0916))) (q (q (w 0x5dc0a343f980a6 0x177c2f8414782a6 0x30224f1c9b702a7 0x26dc5044b8389ea) (w 0x15041e2853e97af 0x2600482ba878b 0x2229fcb830789 0xfec27e40099626)) (q (w 0x13545638b83022a 0x3c44688b130576 0x2f9e4cd888a8a83 0xf6c02a4c09910a) (w 0x30ae26884cf01de 0x165a62dc38d06a5 0x318e0ea814f0412 0x319641784e11065))))) (q (q (q (q (w 0x31be26683530029 0x20f2638c0ef05f5 0x2b1c2684c6598ca 0x31fe270887498f7) (w 0x1a2429d84b713c1 0x20ac2e78a9e93c3 0x2a4c31b887d0ffe 0x1eec13587e8953f)) (q (w 0x48e091876a990b 0x326090811d0191 0x1dae23883b908d9 0x22044368a7b0be5) (w 0x322e3218806990f 0x11aa189c313067d 0xc3415c433f893a 0x323e5c1853a991b))) (q (q (w 0x10dc25085150456 0x13cc2174c918d0e 0x2b7457e8236885f 0x264c57886cd15bb) (w 0x57c13b854d06b6 0x1c7c56985ba95fb 0x1faa38fc2770b46 0x175c38f83090d2a)) (q (w 0x15344c983f315fa 0x2b723f5c15f04ee 0xd6c4c98af115a6 0x2b760af82770a9a) (w 0x1c842e1807f046d 0x14c22ddc2770b76 0x1522390ca8d025e 0x156257ec3630b6e)))) (q (q (q (w 0x5de00281770712 0x6255dc50b1575 0x79435281a504f6 0x1aec514815d03be) (w 0x142432e8af11576 0x28a213dc27d0a16 0x2a5c44f465d8d2a 0x37254bc69705c6)) (q (w 0x2e0a649c3551322 0x1284648853b0b7e 0x5da648c687086e 0x3ac03241778e06) (w 0x102a075c6cf0d22 0x12dc4c646cf87ba 0x1e1413b8aa4931b 0xbc01685588f0b))) (q (q (w 0x1c7c287885c805b 0x175c41583f31922 0x1fac4c9854d0b92 0x1f944278bd515ba) (w 0x161c2f787850c6e 0x2a9601688f109fe 0x3c45c186a70e0d 0xae450e82bb039a)) (q (w 0xc0c19887890586 0xc0e02e805b05fa 0x16f41ee84f50815 0xae40e6805495bb) (w 0x536177830d029a 0x4de02a81370a7d 0x1a1c09b85bf0455 0xc0c1974137886e)))))) (q (q (q (q (q (w 0xc4a115c05d00b6 0xa0c17781370c02 0x1e1c115878b0d0e 0x17402c81a302f2) (w 0x1e2c4c687828347 0x10dc0d1827d0502 0xc0e1fa85488457 0xc4e427836317fe)) (q (w 0x143c23c8b730d71 0x1806427885d0626 0x11ac1bb86570aa9 0x18023c1c4ff0942) (w 0x19743c1885d0a1a 0x2b9a286c02d11e2 0xbf46168601895e 0x4de2ef81368f07))) (q (q (w 0x20ac3c1827d0a19 0x2b741158637026e 0x13fc5c78c93154a 0x2aea115c583086e) (w 0x9ec32b865d15e2 0x1e7442788730a12 0xb4478839d0c6e 0x2aec0bb86ba84f7)) (q (w 0x23c428285090a16 0x2cc6134177805a 0x1416235846d071a 0x95429280990189) (w 0x1f940398283088e 0x5e438f804b0ffe 0x67c1ad801902e6 0x77c350854d034a)))) (q (q (q (w 0x10c0228a2902ba 0x142c24581770b46 0x213c41588730a12 0x17bc13d86370f3a) (w 0xb44788587073a 0x11621685308033 0x2e743ff8af30f65 0x6413582810c6e)) (q (w 0x8ac27f8b8f0b06 0x16fc3028c8e8033 0x10dc25085df0a0a 0x6600c8bb28097) (w 0x1ce2de80dd15b9 0x1f9200cc019175d 0x227a0bbc7830fd6 0xb8c34b832b0232))) (q (q (w 0xc4c4b8847916e6 0x175c3ff804b10ba 0x1f943c1865f119a 0x161c2f786370fd6) (w 0xb4478843700e6 0x1972025c6430642 0x17bc0258ad902ee 0x23c421b80730b0e)) (q (w 0x12e4f88321005a 0x10dc03981a30f09 0x67e57182b882ef 0x1cc31b81371055) (w 0x5dc0258137886e 0x12e5c785830032 0xae446683190ffd 0x1f940e984af0f06))))) (q (q (q (q (w 0x161c5e086370fd6 0x27c4190802d11e2 0x18dc3ce41778bde 0xc3c43283408347) (w 0x1a1c58885df044a 0x6965e086371056 0x67e177819f114d 0x12c0d181770349)) (q (w 0x2e3c2c1843700e6 0x9f40d281368097 0x160c21b80730096 0x175c54b404b971e) (w 0x4de321865f0cba 0x31443c7848b0f29 0x14a42068a2282ef 0xf74219840b09ae))) (q (q (w 0x19643c185550b7a 0xe2c53481370612 0x22f43f587e50916 0x161c1ce85ef0c6e) (w 0xb4478827d0642 0x160c649817713e2 0x4de0258019171e 0x53417e88cd0ffd)) (q (w 0x2b4c2dd419f833e 0x1d943f28bd51326 0x6960aa89528347 0xd6c11f82830ffe) (w 0x5ac223844500de 0x10cc205853909ae 0x67c02985bd07ba 0xe742f781a305ca)))) (q (q (q (w 0x67e3bf87650b0e 0x1f9418682e51411 0x67c13582770ffe 0x20ac2458c9314d2) (w 0x160c5e08637117a 0x27c409b804b171e 0x2ecc00c804b02ee 0xf74219840a8033)) (q (w 0x4de20685548097 0x153416983f30e45 0x264c13e82330d9a 0x6600c8bae833f) (w 0x68e27f833f1739 0x16e02d805d065d 0x10cc1b684f90815 0x67a02ec5bd07ba))) (q (q (w 0x20ac30f87e517aa 0x18dc3b2879d0f92 0x3f4170419f8b0e 0x2b4c11b823307e6) (w 0x2f5413b89930a9a 0x1e743e4861f0fca 0xc8432186370eca 0x2e3c00c85ef033e)) (q (w 0x67e4c987ba8033 0xf7c62d41df8f9e 0x9ee5638b268457 0x227c216812b0a59) (w 0x227c21689648503 0xb8e2eb8b7e85c3 0x11c34b870f05c1 0x28741ee8b1085c3))))))))) (q (q (q (q (q (q (q (q (w 0x3c41ae42ef8a72 0x6600c8bf4867f 0x1a5c206870d0501 0x5a40fb42818a52) (w 0x2e0c5934505839a 0xbac11485048a1b 0x14b621a8adc8a0b 0x166a2ddcb6900a9)) (q (w 0x14e232bc5bb07ba 0x24cc427465987ba 0x9ec31b865d907a 0x15ec4f1859f0b7e) (w 0x2012366c4ff0032 0x2bc236471f8c7a 0xf7c5154783802a 0xd4c4cb824e8f0b))) (q (q (w 0x1b345e0478787be 0x1e2e2ef88e48d9b 0x71c0fb479593f2 0x2e3a0fbc2eb02d2) (w 0x16fc28246cd8d9a 0x1fae0438b568a0b 0x156c62583f50e45 0x123c1b088e303c6)) (q (w 0x1e7441e884f0cba 0x15ec2f786370eca 0x1ca0f1c5870032 0x78c5fa4073886a) (w 0x123e5888ae683c7 0x642bd86371079 0x1e441c083aa90cb 0x27ba02cc05f00b2)))) (q (q (q (w 0x120c42e8c6d0de6 0x11aa02fc4f308e6 0x145424d8c6d0de6 0x17c61c479189e6) (w 0x642bd87910c6e 0x17e43281e30d9a 0x134a3c8c61f03c5 0xf7c3c380ef09f6)) (q (w 0x2f94199864c919b 0x72c20d87670c2a 0x14a42df8229039a 0x21cc2bd84d7158e) (w 0x3dc1af8b048667 0x6d41c885490dca 0xc645a287ff0b3e 0x1842c883dd0872))) (q (q (w 0xbf43ce877f0eca 0x152c0a88bc692a7 0x25960ea85970b3e 0x20ac3458ad312a5) (w 0x1d9c18c830f112e 0x197c2e4833312ca 0x324c46687e505fa 0x15ec0f1879110fa)) (q (w 0x21cc24a86cd0032 0x66432805f0c6e 0x1d9c13a85fb0f15 0x324c4668019067e) (w 0x2f040f1863710fa 0x17e3fb885c8033 0x2fd20f1c2fd04ad 0x6da00ccb8f0032))))) (q (q (q (q (w 0xd02199c29702d2 0x297a2fdcb11061e 0xf32366c1b50bbe 0x14cc09c803d1926) (w 0x71c15c43418682 0x1e4610182ba8a67 0x278a432ca4d01de 0x259627b8953836a)) (q (w 0x27344c6c1d30c99 0x164c26a4a098f16 0x122c1ac87e70b76 0x6d413d810910a2) (w 0x21d44f184090b7e 0x1e043b4879f12ca 0x18f440c84d71126 0x224c416889117d2))) (q (q (w 0x3bc0da878a9447 0x1a9c4e681d5057e 0x297e5cc8a2991a2 0x28f400c8a231126) (w 0x254a511c0191126 0x224c31c8887022a 0x2a963c589cc92a7 0x18e444386a711a2)) (q (w 0x143463f4add9126 0x2b742cf81f50ca6 0x18e4443885112a6 0x278a4a9c8930586) (w 0x254c13d8add8b7e 0x28f44498639110e 0x254e00c88931446 0x112511c15f16b1)))) (q (q (q (w 0x1a5c2d1870d0256 0x25945cc40458d56 0x135c5b849659126 0xabc3b4879f05be) (w 0x5ac0a5865695c7 0x20040aa8a408297 0x1bc0a5823f0506 0x1d4c2cf835b088e)) (q (w 0x1da43cf8ae30ca6 0xb9411783210f02 0x18e44438afd0916 0x21fc3e58ad909ae) (w 0x53420489e28297 0x160c1ce814a829b 0x52e4a980191122 0x52c2bd8739107d))) (q (q (w 0x238a0a5c0191122 0x1f2c2bd883f089a 0x20040a5825b04d6 0x122c31c8887029a) (w 0x135c4b2887507f2 0x254c17288931122 0x224c52f801910a2 0x187c4a982e50032)) (q (w 0x57c32782328297 0x20fc2bd87cb1326 0x224424587e712d6 0x3c43c38014829b) (w 0xc345a38a1d0212 0x18e4443814d17be 0x22444b288751926 0x52c449895310fe)))))) (q (q (q (q (q (w 0x20fa0aac4d70032 0x9dc3e5857b0ab6 0xb9c5c18875029a 0x224c4a9889102aa) (w 0x135c00c814b0fce 0x2b1c56e8b988297 0x64449814b10a2 0x27342de86588297)) (q (w 0x234451486a71622 0x224c4a9814b1732 0x644498a3d0032 0x2e0c3668be88297) (w 0x1b320aac4c709ee 0xafc2dd84cd01de 0xd620b5c07303a6 0x1e7c3f3897b1446))) (q (q (w 0x224413e87810ed2 0x12bc0b5426b8f96 0x2d845cc807304d6 0x1f9a039c89110a2) (w 0x116c30f806f12fa 0x224c0aa8073095a 0x22443e5882d04fa 0x10b4208813680e7)) (q (w 0xe2c29486970e1a 0x21445b08afd09c2 0x4de27f87690f3e 0x4dc30f8b3b0fcd) (w 0x324c56c807310ea 0x22442f7882d04fa 0x1f2c449814b10fe 0x1ce2c1839d0032)))) (q (q (q (w 0xd0414183771481 0x4de18782e50b66 0x167c52385df1779 0x4dc5d24155844a) (w 0x187c5d241378f96 0x8940aa813682d7 0x224c0a58687086e 0x4de03980190b06)) (q (w 0x556172830f0575 0x3c40da87871549 0x5320aac15501de 0x221c0aa87e704ee) (w 0x21442708c930c72 0x53600c887f1122 0x28220aac5ff1441 0x167c58880dd119a))) (q (q (w 0x1f9c5d6899300ba 0x4dc43a814d0c3e 0x1f2c449887f00e6 0x224c51e85830032) (w 0x13fc49b40738032 0x145442f88910906 0x52c2bd883f10fe 0x235209bc0730032)) (q (w 0xd845d8414b8baa 0x224443a849510a2 0x15ec41f861f029b 0x185456a859884d7) (w 0x1841038aaa8507 0xd5c355869102a6 0x152407b815102b2 0xa0c2cf81b50a96))))) (q (q (q (q (w 0x1e7c11185df03a6 0x15c1f687810ed2 0x233431c8887107e 0x1f9c62f8639110e) (w 0x5343458c9304d6 0x4dc448889310fe 0x64039857b107e 0x53600c8893147a)) (q (w 0x177c19f82751399 0x224c1878b99119a 0x20fc43a873910a2 0x28f4448887f1126) (w 0x15ec09b8c93029a 0x6600c889300e6 0x14ea039c63710b9 0x2a7209bc4f50862))) (q (q (w 0x59c5c18c2b11a2 0x3bc04a414d82d2 0xddc4858a9284d7 0x28ca141c4a108d6) (w 0x73415f84cb0416 0x2e0c5c684af0c02 0x1a9c4e5434189ea 0x170410d81f68823)) (q (w 0x278421880550822 0xd0446884d101de 0x642bf8581029a 0x1e9431e87b283ef) (w 0x1136250846a8683 0x11320fbc1f71781 0x13de250853b076a 0x1ae22adc65b048d)))) (q (q (q (w 0x20ac3f280f500fe 0x2a4c31b85cf15f2 0xd8c5bb802d05c6 0xa0c0398bfd003e) (w 0x2fdc26b8b8303ae 0x7c34484f6803f 0x22e2141c0190afe 0x53c5698a9502a2)) (q (w 0x2a74139814303aa 0xc4c3f2838502e6 0x242c48386a71056 0x2e3431b85cf15f2) (w 0x1cc478802d1526 0x27c400f88d10506 0x7dc00c8bf70afe 0x95a00fcbaf1782))) (q (q (w 0x2f0448381730632 0x25c414280991526 0x2fdc4f88073153e 0x2b4c54a86b883ef) (w 0xc4c3f280f504e6 0x18dc2e78af91056 0x23c401682e31526 0x2ebc0fb89f100e6)) (q (w 0x160400f84ff0a2a 0x2f5a00fc01917ee 0x290c0db81f783e2 0x155c2f981730b3e) (w 0x18dc44585cf0436 0x4cc07980d7175e 0x23d408580690126 0x116c20d83c90c3e))))))) (q (q (q (q (q (q (w 0x30c41e281370a76 0xb0206bc4ad09e6 0x74c54f8319158a 0x13fc28a8bc1171a) (w 0x15fc2c0801f01ae 0x1ffa00fc0190d12 0x26e17e83070136 0x11141ad88e90711)) (q (w 0x5a40e6814e81af 0x135c4688b27153a 0x142c5c6822b01ae 0x117404d865f0ba6) (w 0x122c3ce877f073a 0x35e0b9888b0b9e 0x2a7c32f828503c5 0x35c3948b9d0132))) (q (q (w 0x242c4838bbf02e6 0x20ac43985cf1926 0x35e4f886371116 0x241c32f81730135) (w 0x18dc445882b0b9e 0x18845d780d709fe 0x16042bf8bf7003e 0x7540d7409b8032)) (q (w 0x35e115833f002a 0x1ac409780cb0f65 0x1a8435582910052 0xb8c04c85a304ae) (w 0x35c039847f08c6 0x2a7c32f82fd0612 0xddc5c68ad30346 0x324c548890b177e)))) (q (q (q (w 0x1f94139855702e6 0x20ac43985cf0c3e 0x222c3b2877f0f3a 0x2ebc1ce81950c6e) (w 0x15fc2c0801f0136 0x91a00fc01917ee 0x4e456d409b84c6 0x116c29e861f11ea)) (q (w 0x12b4279836d0862 0x154107833281af 0x23420d84310bee 0x4e401d80e5079a) (w 0x9b42ad410b852e 0x1ffc5808bc082d3 0x42a0d7c29702e6 0x5a40d7410b896e))) (q (q (w 0x1cc22f810b0f66 0x222c2e78bf7089a 0x42e0b9837709fe 0x13ba0b4c4ff0899) (w 0x315c0d7c0470e2a 0x25c20d8b7701ee 0x38c1e6806f00ce 0x4e425b803b01ca)) (q (w 0x1a8207bc5210536 0x3ec014864301d6 0x2c5c06280c70042 0x3dc3d9807d04f2) (w 0x11e4287845f070a 0x1f940b480730626 0x242c48383770216 0x16040ca84c51926))))) (q (q (q (q (w 0x7c5fb857f073a 0x173c3ce877f0eca 0x644f886371116 0x2d9c6468860818b) (w 0x6dc071804103e2 0x89c14d81390076 0x11ac082813315b6 0xddc0b9861f11ea)) (q (w 0x324c485890708b6 0x31406b84ad09e6 0x7c2bf858109fe 0x31600c86371116) (w 0x1ffa06bc5150899 0x5cc04c8243002e 0x24b42c5401785fa 0x1ecc14d81390076))) (q (q (w 0x5c2318473090e 0x5cc17e80d700e6 0x242c483865f06ee 0x18dc062888b0b9e) (w 0x645fb857f0b02 0x8fa062cbaf003e 0x53415d854104d6 0x35e14b851505ca)) (q (w 0x222a075cadb08b5 0x25cc4bc40f78c6e 0x13fc07b8c931216 0xec30f8baf0952) (w 0x2cfc1ad838881f7 0x2ad435d80430e06 0x296c12840439302 0x10c30f884e820b)))) (q (q (q (w 0x241c0b981050ffe 0x14242858a911216 0x1dfc3ce88730f66 0x6542e786370eca) (w 0xa5c117845d073a 0x10e07d80f7175e 0xb9419f8a1d0ecd 0x2e345e082fd0456)) (q (w 0x173c31b8c930cbe 0x10e0218a93175e 0x2aec1bb81a3109d 0x155c0bd8ad31216) (w 0x1ffc2e7850904c6 0x1e7443e88730fca 0x2a1431b87650efe 0x14e207bc4a909fe))) (q (q (w 0xfdc54e85f30b3e 0xf34115833f0836 0xddc5c68bc105fa 0x12a4649890b0cbe) (w 0x18dc43e85cf0076 0x3140218a9301ee 0x16042bf8bf7003e 0x148c2f940f78032)) (q (w 0x11244c789850a8e 0xddc0d189f100fa 0x1f9413c84971216 0x173c31b88730f66) (w 0x28540a740fb975e 0x1d9c50e81d50586 0x2f0411582fd067e 0x9e4649865f02e6)))))) (q (q (q (q (q (w 0x1f9444285cf120e 0x18fc31b887d0f66 0x3dc0218a9301f6 0x7c5fb857f0b02) (w 0x197a021c019018a 0x241c23f8463002e 0x21cc5ce885d0b9e 0x10c549863710fa)) (q (w 0x7c00c8bf70b02 0x50c00a4017818a 0x73436c864d02c6 0xb645c786af0456) (w 0x135c5c1899f164a 0x214425784f715fa 0x18f430f81371032 0x16040ca882d0d12))) (q (q (w 0x223447f87690f3e 0x145400b8c931126 0x8bc00c857f0942 0x8ac5e68782803f) (w 0x14542508b8f147a 0x28f418780d68087 0x160400f861f0086 0x223447f81511926)) (q (w 0x642bf80171126 0x3fc22184ec803f 0xb54060823507e2 0x1da43cf882d18be) (w 0xbf44ff40438fce 0x311c123823503aa 0x20045ef806f0132 0xec26080e501c6)))) (q (q (q (w 0x1f9c250829b0272 0xfac10b85f8818b 0x1c6438e86970dce 0x2434328898481af) (w 0x13cc07588f481ef 0x3143da80f710a2 0x20640218b8f0456 0x7c3f3863d02c2)) (q (w 0x160426285150942 0x14842d68bf70afe 0x6444688ff182a 0x7e00b8c931126) (w 0x111c02a84d70821 0x8fc0378085011a 0x12dc14c8137095e 0xddc01980e2818b))) (q (q (w 0x13fc23184610132 0xa6425b803b018a 0x144401480c88067 0x1aac34b86c10d46) (w 0x1ee275807a818b 0x75c4a381250a7d 0xe7426284ff018a 0x55c3db40c58a42)) (q (w 0x118404f809d0d72 0x9fc03d80c508c6 0x23b45c780330f6a 0x2064428847915fa) (w 0x20b4344863d0c3e 0x2fdc2bf8581032a 0x324c3c087690f3e 0x6444688ff02a2))))) (q (q (q (q (w 0x7c42f889310fe 0x2f1c50e4033802e 0xb9435389cd013b 0x2e3c51e84d709fe) (w 0x21404c844712e2 0x394071847900de 0x4e425b803b10a2 0xa5c0a888930c3e)) (q (w 0x2c9c0278094813f 0xc3c59c409591a2 0x25427f89691002 0x1bc428844709ae) (w 0x28f4172823f0c3e 0x27c3da8487171e 0x15fc2c08033052e 0x223447f815117ee))) (q (q (w 0x7c42f88930032 0xc344fb4033802e 0x39407180670176 0xa6c09c84b70076) (w 0x2d1c4b48800812b 0x8d402482c30a22 0x12b422d806f15b6 0x23b406b885109e6)) (q (w 0x9e424386b301ee 0x10c19080950f6a 0x1f9c31e81611032 0x324c00f885f0066) (w 0x15fc2628c1511fe 0x1e7c5fb8581032a 0x224c2d6887f0ed2 0x148400c8017111a)))) (q (q (q (w 0xce30f8850803f 0x267c16188d3047d 0x187c42884e10916 0x160414c88ff02a2) (w 0x224c00c888d17ee 0x10e00b801f10ea 0x1a9428980290251 0x1aac35786a90d82)) (q (w 0x138403d8afd12ea 0xcc13f84970b5a 0x1e7c1ce84c508ba 0x16b413f873d0ed2) (w 0x141c35c40958262 0x1ec57e88ed12ea 0x1e043b4879f09c2 0x16b413f873d092e))) (q (q (w 0x25442f80330262 0x16040ca80430f6a 0x224c43f8bf70afe 0x7c43a8019111a) (w 0x2b342304043802e 0x12741a3818b10be 0x116c1b284730966 0x1abc34b806f0df6)) (q (w 0x1394273823510a2 0x324c06084d709c2 0xb542a58161182a 0x20b402187e718be) (w 0x1e7c5fb857f073a 0x224c2d687810ed2 0x7c43a8019111a 0xb943a24043802e)))))))) (q (q (q (q (q (q (q (w 0x23fc51e8151088e 0xa5c01984e10916 0x21d4446889317ee 0x111c11886528067) (w 0x16b4270848b11fe 0x25607887ea80f7 0x172412282fd020d 0x60c2ab880117be)) (q (w 0x27e0ea814f02e6 0x25604a822b1399 0x13fc2e48a2b04f5 0xd4c1bb84610aaa) (w 0x228c12440c587be 0x35e23283850193 0x118c400850717be 0x21c0368099015a))) (q (q (w 0x3144e6806101e2 0x25442f8ad111da 0x54440c8b8f013e 0x1e7c47f8c930c7a) (w 0x1f9c03d88510ed2 0x16042bf80430066 0x224c43f801f10ea 0x5c00c8bf7111a)) (q (w 0x38e187833e812b 0x1932075c22b139a 0x2ab207dc0f10f22 0x3c407d8b1107ba) (w 0x3ac42f80c5139a 0x20646498b8f013e 0x125c2a5863d02a2 0x1ec42880950f6a)))) (q (q (q (w 0x21d402180330fce 0x223444985ad003e 0x16045fb801710fe 0xe6a00bc0190afe) (w 0x9cc540401987b6 0xce0e6864c803f 0x10e13483051361 0x2562a580bf0a91)) (q (w 0x5f2062c077017d 0x3ee35a85a3128a 0x213a040c0810d21 0x177409340ff8ebe) (w 0x23b42dc4105802e 0x41e53788f115b2 0x2972085c4bf0799 0x80c2c6412787ba))) (q (q (w 0x17742cb8595098e 0x1c7c41e4129802e 0x27cc17e834e8267 0x22dc39589f90e4a) (w 0xbac0198ae7161a 0x177402981cb039a 0x160c0258055002e 0x1652025c12901ba)) (q (w 0x50e2ee805507ba 0x5c0a185050095 0x50e07788c68097 0x1d9a025c0170096) (w 0x308453c414d96f2 0x42a0b4c017029f 0x19ac505839b0c16 0x118c3fb410b802e))))) (q (q (q (q (w 0x225404c80ad180a 0x134427f851b00da 0x1e2c0468c53002a 0x12c59e8129020a) (w 0x42a0c1c169002e 0x60c01e85830406 0x165c59e80dd020a 0x17a085c0170bba)) (q (w 0x146c04c818388c6 0x534268806d09fe 0x1e2c0a6808918a6 0x2cf4085857b047a) (w 0x41400b804b02d2 0x19f41d6404b8252 0x5c094c5dd0217 0x50c0da404b8096))) (q (q (w 0x1fa41ad81a482d3 0xb43c488070f76 0x2f8c47885490c7a 0x96c4b3818b980a) (w 0x44e0898115047e 0x2bc27f88950305 0x3b403684d10132 0x19a20c1c08d029a)) (q (w 0x131c33441a38a36 0x1774089869d0b3a 0x1674101866a8227 0x60e0c181a587be) (w 0xdcc0f1c39b0799 0x60c01e84bf034a 0x18f463341838346 0x96c143818a834b)))) (q (q (q (w 0x694329418b847e 0x83e18f866a834b 0x23604688ad0315 0x23401e84bf03c5) (w 0x83c60281a50586 0x44c0c1801306e6 0x167c2c1839d02d2 0x16f42df81b50c0e)) (q (w 0x177402586050346 0x8fa046c017020a 0x131c31641138362 0x18142ee866b0cd2) (w 0x1c6c1ef814c82d3 0x25c442340898112 0x44c070414d92ba 0xf5c08b41138532))) (q (q (w 0x53404c81130282 0x19ac334820309fe 0x22604481a300be 0x59c335820718c1) (w 0x19740d282c30112 0x12f40a181690266 0x6d42cf808d0af6 0x177402586050346)) (q (w 0xeb2044c017020a 0x12c30280890bba 0x1884025c61f002e 0x23628b86688113) (w 0x1ffc082c63d0fd1 0x50e49b887c8227 0x49a0a6c5dd0cd1 0x2cec3b3412780a2)))))) (q (q (q (q (q (w 0x1e543c5872f0e4a 0x5c5318c81167a 0x27f413d41678096 0x2abc50941698bba) (w 0x2cf439889e50e56 0x13fc28d878b1902 0x2240b3857b02d2 0xbc20b4c0170cf6)) (q (w 0x72c0b681838392 0x5a4179857b0bba 0x22456380170096 0x72e3c58c548317) (w 0x5c0c586a709a2 0x30da0c5c08900ba 0x5020f1cac7098e 0x22c22d81170966))) (q (q (w 0x60c02a820f81da 0x78c59e805d002a 0x15ec0c5878b02da 0xbcc33d808901ba) (w 0x62e00b804b02d2 0x193c3e781750fd1 0x1f9211ec54b0c7a 0x8f44158817127a)) (q (w 0x5444d3831f112e 0x12c00b82f30306 0x8f60448ac702d2 0x1a9c26886cf0395) (w 0x182c06e8017047a 0x60c0e481a88397 0x34c03641838c1a 0x22c22d81170986)))) (q (q (q (w 0x540c1805501da 0x1e2c0f18b3d0d9e 0x160c0e5851b0cca 0x182c0b482f30316) (w 0x12c00b85dd0cf6 0x534069c08901ba 0x88c30a414d802e 0x19aa0b4c5830872)) (q (w 0x60e17985dd183e 0x540c1820f14f1 0x1e2c0b682f3167a 0x177406e81690af6) (w 0x5340f18517024e 0x5c025808901a6 0x1ac456588b48113 0x2b4c1f68aed02b2))) (q (q (w 0x9cc16a8233046a 0x1bc40f38a130ece 0x1e54383872f13ca 0x32043c5847d0e62) (w 0x2cf433484ff0a2e 0x68c04481670af6 0x12c00b85dd01a6 0x22600b85dd0216)) (q (w 0x77c31e89671809 0x19a427f8c3d0af6 0x18140d1859f0096 0x23404480170bba) (w 0x22430280170bba 0xc7413a80148097 0x18144e9804a811b 0x5a025c0170112))))) (q (q (q (q (w 0x224302804b075a 0x32025c0170bba 0x110c2a640898262 0x141c62586b881a7) (w 0x197461c83610b56 0x1e743bf8765107a 0x213c24588ed12a2 0x12c5dd412790fa)) (q (w 0x59e18e858c829b 0x26bc2a4835711a9 0x156446485d50b12 0x1ffc42e81698702) (w 0x1d943ce887d107a 0x2243d9416d8c72 0x20ac43987ff10ba 0x5c0b3814c8307))) (q (q (w 0x62e4b5883c82cf 0x21220d4c639109e 0x1de43ac882506b2 0x6a444287df0f32) (w 0x20f41b08bfe8353 0x1ffa0e5c639109e 0x2424442416982d2 0x18e4093887283c7)) (q (w 0x31da093c1cb189a 0xf8a0e5c82505aa 0x134c0288b090022 0xb0456382fb0402) (w 0x79e5628b130576 0x11f40f3816d1771 0x5520b6c0170b06 0x57c23f82890b6e)))) (q (q (q (w 0x215c5da8ad91326 0x1e643ac886d0f8a 0x55653188850fbe 0x11c16986b10471) (w 0x16a414483650dfe 0x22c423f89930a9a 0x1f9442e87c917aa 0x1d943ce882b10e6)) (q (w 0x298c28d84ff0c72 0x15ec0aa839d087e 0x12c21f816d073a 0x146c27f867b029a) (w 0x55600b81670cca 0x319462686390285 0xd620a1c3bd0352 0x1d64412884903c6))) (q (q (w 0x5b644287df0ef2 0x22c447684430b71 0xc4c3e48c7912ee 0x213c43987e510ba) (w 0x18e43b2887d1056 0xe742bd8a6302da 0x55444a81770286 0x13fc33d804b0bde)) (q (w 0x50e00b81670a36 0x111a093c1270779 0x215c0f18afd020e 0x209443688490f8a) (w 0x2a5a083c877110a 0x23b45368697023e 0x1f241c5846304fa 0x213c439885d0626))))))) (q (w 0x1d943bf887d1056 0xe742bd81070c72 0x187c44a8177024e 0x13fc28d8143045e) (w 0x17bc00b867b02ce 0x12e0a682af0096 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15089733908562725355524),(4,999919526551707802),(5,1121528812863496361),(6,26599578017222485155717140),(10,13020446866),(11,1144050660432199899),(12,8486488679886291034311),(13,10182981046451145187346),(14,188186834760201105790816354310),(15,544971292999589908),(16,30789882634260),(17,153823748644487387899619223978443234533380),(18,129758144553147),(19,2190688424029140566354199616471044),(20,145140367032329),(22,843783),(25,8670956106328527184019),(26,145138219417609),(27,12396644407632502292552),(28,13423018121),(30,11275534473),(31,13423149193),(32,12080996517),(33,164713781164942721221635140805158682804228),(34,10231593172696983279723284674338700832033847951364),(35,15089778950057228369924),(36,3247018800928868474900),(37,636376142485881677006698446969),(38,48384350740502),(42,13691617436),(43,68723235266605),(44,963826951012294673),(45,35738289111057),(46,8892389109851255054537),(47,14362820694),(50,382835107129638931),(57,14362337366),(61,4612231016111216959541),(64,35536438324862173962203848261769441026495007997956),(65,237708062813895730297963675654),(68,240186967199421528763531468820),(70,9408911463508822417554),(72,74961259993875254596665493),(73,810733705035423890),(74,32644133314793692962357254),(75,954862087519248530),(77,544969643463712790),(78,1058449279075778723),(79,42207755695471919697598559764458971239),(84,193134967733996863837343711238),(85,1541596840701429704235576933351428),(95,210470662604424519479910858758),(96,563009333223759925),(97,38387564173822682861314125),(98,210470662604424519480112185350),(100,17115392637104888870351353074547818500),(105,51132995239957),(107,140210958444143052112326877918847865847812),(110,129758010237125),(113,1058466321908850835),(117,42207755774710661493520277765537153150),(122,572017631654584351),(123,563016479579480089),(124,23576414814361985717805062),(125,64635476057815345143897599566411857926),(127,14228602964),(128,48384216375325),(130,102266796220470),(133,140203907727553),(137,12483739702),(145,17115737467781734501344177469438164996),(148,140203907702977),(150,1148547113099509926),(153,13423296584),(154,1148550412104114359),(155,77379554490088964776108233),(163,463899901496205347),(165,18445208914385243129858577282233401348),(166,74962293196215708548546681),(167,9408924974860212068508),(169,132506923286715),(173,847518162059437576351500300422174919658356740),(177,10773132750418941878306),(180,3691705593568300901959476369817604),(181,1144031411797065769),(183,98967590576290),(184,98967590600869),(186,544968543952085028),(187,1008922872884477969),(190,1324087979945549858),(191,15839617191),(193,4543789647589942958682190763196436),(197,900788101369757781),(204,563016478237302820),(205,37222765409875244695827945095588642952),(206,130307833028802),(207,837761896915877941),(208,1071985916615409820),(209,1153061708313092311),(210,8265096210405852545084),(211,70126184012817579743191176),(213,77078171666485189002461382),(215,2515256503451195987853398637674500),(218,132507057873052),(226,104465886789671),(229,5030616995679154590192902064652341),(238,274750366615412774),(239,837768498012586042),(241,1053965472334954589),(251,1062978717226475685),(264,292764765124894758),(267,1369129474381414440),(268,140203907596481),(277,8670956121172873871555),(285,8228243272802927886523),(294,8781708647608557986005),(295,1085498367852232860),(302,9150449851756030926901),(306,76775275912596254239293566),(311,819747495520706613),(314,1071985916682657955),(320,83817211293039878405429500942092774176884608907395076),(324,423386749323485251),(325,106115154387094),(326,869297544701878422),(330,140204444532860),(341,18776927656597554358921924727409786884),(356,8781519478278843605155),(357,4464621008333893500969),(359,562982392772861972),(365,569517102687011803016435777592),(367,1541621604640814286542195166150660),(368,10231593175419242215090792381270862381148887105540),(375,71335294313372198815359139),(377,105565801365684),(378,864795044384907420),(384,3578961116714783645727),(385,6241755204),(389,954869236425367636),(393,1117010369560150093),(394,631424382291869182459486134455),(401,72544035543945052127920296),(402,1148548761762881719),(406,8855491124149307170868),(413,851279295821291666),(415,1058466321707524243),(416,12483493912),(420,12175256455500821782597),(428,20771641833508919099024031002103169028),(430,129205368479898),(434,11953868503918762827842),(435,614076294935477124259111960726),(439,999919527222878402),(440,4827797863794579862468903344382121),(442,116561924391109),(444,396364600863907862),(446,140203504943294),(452,12027664488512367419458),(453,3579091737048842248221),(456,292768064330965030),(463,3579091739247060246597),(464,7084387493899038818342),(465,3579091736499086434333),(468,884741),(472,71334740848004541286244489),(478,579425459516347146458310197342),(480,15033909344),(481,102816619462819),(500,140754603008193),(502,8389238857),(503,130857454854313),(507,131956429430987),(508,123160135106733),(522,16175128745),(526,436896997912944648),(530,508967238213673033),(533,9187383865151929393302),(534,12396716465226540220488),(535,77380144799411771832705225),(544,130306960498860),(549,139650191564854),(551,999919528363860122),(571,9371909869724328730709),(573,631424684523288057319761051863),(574,1117015867253129305),(576,1117015867252736089),(578,140200082071715),(583,8670956115125022998715),(584,71637525696214962395234467),(585,1652863946211852294),(599,112162871140533),(608,1013430327111508121),(621,1008926177526521949),(622,126458200154311),(630,1947341606001797778061369811271684),(640,2039860),(646,8670983146620136677548),(652,140204444491991),(659,7932969249239876427929),(662,8892389113150192591044),(665,104466222637229),(668,1062978718233223331),(672,999919526551707795),(679,130857387475115),(689,1148550411030323383),(695,8634031099580316450922),(709,65289890294415920855195784),(712,990912328102273171),(721,1751943138014003206),(722,4169401061505099178013),(729,9445602264933595570360),(736,16108069098),(737,14942204997467551956996),(760,130857655845051),(765,9445651806178696888480),(766,562985691307745300),(786,1062955627482292388),(788,8670969635271498817722),(790,130857655943359),(793,15905497161),(800,1785983),(802,14630748267),(804,1008928377020252357),(805,20937856214873769768975810266994442244),(812,8707921669113622519971),(817,999919527357005970),(823,8781505965831096737958),(824,1153061708514443454),(840,14351864145614343290884),(841,3579082729299831595033),(842,490928097672495149),(843,14499483139698522718212),(844,594281948101736375078309265440),(845,14794586003383372529668),(847,1842015130561413126),(850,3252489),(851,1058467972988494019),(852,62129655504975),(853,14315015698961427202052),(854,75263602169766953224446100),(855,14610163604140780027908),(857,562980743303897113),(859,391847256133115929),(860,193141617342540602708081033220),(862,3186987),(863,61028801634383),(865,311989907624873321229017284614),(866,3219749),(867,3252501),(868,140203236507838),(869,563012083210788909),(870,1085496716369961116),(872,140203907596478),(874,23576414814361985986265094),(875,67707742059755866119766074),(877,3350821),(878,4612172442925433028637),(880,1071984270166769833),(881,999917329071677590),(882,7248076835),(885,1747431843080536104),(887,2662705),(889,126457461932231),(890,923343489412268188),(891,106663500726409),(893,3252549),(894,1148550411634417830),(896,3187015),(898,3187019),(904,4685936901221731721257),(905,12876169661212082176004),(907,1148554810352296158),(909,990912328102264981),(912,65300292904568686008096193932364480516),(913,2515296122368746694291070814126084),(915,7248257069),(916,9371909876321264345110),(918,62129789820976),(921,1148524020133863590),(922,62129789821008),(923,508967238213836873),(927,68727060471849),(929,1071986469458370723),(931,1148520721666203814),(933,4685936901221664596009),(935,292766964819337252),(936,8633950013894020800580),(939,959351393294139539),(941,117658147291287),(943,116560715817044),(945,100065961246871),(949,1049460773398061206),(962,1071985918628880557),(965,132506990764195),(977,819738703185780789),(979,8265136757100646998196),(980,139650460000314),(981,55012766377005623722573878),(987,255041944848955752161738883076),(988,837761893560393765),(990,8892402604704533921958),(992,17047175292),(1001,72544183289049822015160372),(1004,12819267636),(1014,72544183289049822015176758),(1016,77077728922101723442667667),(1018,8486511180289757937703),(1019,117660227444822),(1037,72544183289049822015258688),(1040,131956026089584),(1041,7527140881267734954138),(1048,1144019870952095912),(1052,8855473093253559672903),(1057,3578961118364319522841),(1072,102265051635863),(1073,15705260157),(1074,120409141239965),(1098,1117015867253227609),(1100,864791196093849657),(1101,12483518613),(1102,84672462872597),(1103,1765453936896114694),(1104,193138594659056679163395096580),(1105,2089281327771555914135819929124868),(1106,1040455223880638665),(1107,869299194237984922),(1108,1517755957390737414),(1109,111063829340231),(1110,1351788),(1111,1941669),(1112,7181082669),(1113,72845197051658138817970329),(1114,1541626551262151142884897198227460),(1115,1062978719374139562),(1117,62129588461606),(1118,15033426016),(1119,15033917536),(1120,17047486560),(1121,70125113957525223174865049),(1122,1148554810150887646),(1124,60480052453449),(1125,1071985918763180234),(1127,391847256200241177),(1128,999920078253678739),(1130,2089303614319446410256819423412228),(1131,7584178244),(1132,60480052191273),(1133,1067474072664383642),(1134,15705309280),(1135,1148554810352320734),(1136,1071985917487964323),(1138,130857723322531),(1139,1040449725718405270),(1141,1040449724912836774),(1142,56630755123279),(1143,12080054277),(1144,5),(1145,1148538315932745878),(1146,1013431976647631002),(1147,1058467972921188506),(1148,1148524020133961878),(1149,5906276357),(1150,1153061708514517182),(1151,8389533732),(1152,1013430327178879126),(1153,1121528814340202687),(1154,869297544769233046),(1157,69826572509254),(1158,544982288182976537),(1159,986392784549527699),(1160,1153061708514549950),(1161,140754602934463),(1162,8560149538896472227976),(1163,130857386434599),(1164,66526292647941),(1165,3800466180030908244041),(1166,77380144799411770624311449),(1167,81917643259957),(1168,1153061707239137463),(1169,1153058407294771353),(1170,999917328803635350),(1171,128655746375744),(1172,140754603073758),(1173,17181958366),(1175,130857454854307),(1176,132506722295971),(1177,7248453705),(1178,14630748219),(1179,463922444571959369),(1180,16107651184),(1181,62129588314185),(1183,544971292999589924),(1184,7084387493899240202298),(1185,265743167897444377),(1186,391848905400557599),(1188,103913848504373),(1189,508965588677877833),(1190,77380144848943669944123561),(1191,105565599539264),(1192,7181344845),(1194,292766415130648598),(1195,3210026235240592629785),(1196,396364600863907848),(1197,8634085142771884965977),(1198,4464575988282216226838),(1199,508966138030923824),(1200,508967238280945737),(1201,8634076146023561093267),(1203,140754603040951),(1204,544987237797257241),(1205,50583441154121),(1206,508967238280683561),(1207,423386749323370521),(1208,544987237797502998),(1209,8855446083757605028049),(1210,4464548966684787482649),(1211,30789882683412),(1212,7969930299079092404295),(1215,109407715917911),(1217,3579091739248066535445),(1218,544986138151395353),(1219,140754603040958),(1220,58035302341014279991033914),(1221,4169401061505434837065),(1222,1058466321573306515),(1223,382836758209134617),(1224,1941572),(1225,7248191529),(1226,1121520017173307590),(1227,16040648807),(1228,4464621025928227291209),(1229,62129588461638),(1230,15705137349),(1231,68727060791356),(1232,8389533764),(1233,563003285574426692),(1234,7584178212),(1236,1613932),(1237,104466222637219),(1238,140200350539939),(1239,544992185599729686),(1241,1080966173539803194),(1242,594280740356715598430746640452),(1243,15839617215),(1244,34155954870290006558810185),(1245,414377899861418004),(1246,1080966173539663932),(1247,116560313409685),(1248,544971293200932886),(1249,1040453574143418569),(1250,508966136890007593),(1251,1080966177231274109),(1252,77078171666487937311948987),(1253,8670843508090297680018),(1255,1080962875004919860),(1256,140754603065531),(1257,140754603090107),(1258,128655344173108),(1259,130307161989320),(1260,572019281995685929),(1261,1157531219791372454),(1262,436897548205678624),(1263,391853304453718041),(1265,132506990764219),(1267,17047388244),(1268,9445818464106941358256),(1269,128657693171906),(1270,128654941069364),(1271,1013430327178879174),(1272,14228119636),(1274,633900564638729786918658711745),(1275,104465954169001),(1277,9445854480807251869865),(1279,104466155388989),(1280,12483723316),(1281,128657088553044),(1282,15705210964),(1283,8670956120623252308167),(1285,1148548761561784510),(1286,1148547112294342846),(1287,74961887183172110514094142),(1288,12617998490),(1290,90713736282165),(1291,140208964095034664983155132568022842212356),(1292,188186230592470735450714275844),(1293,1117009268773986491),(1294,1058450378654703779),(1295,463922444504834121),(1298,9445854480257496055977),(1299,127005002858659),(1301,130857655943341),(1302,1058466322244468931),(1303,8855473083361713447036),(1304,71637525768281353465708699),(1305,1080994768224878794),(1306,9150593984536293089332),(1307,74962256325246108887744678),(1308,589317796381210907221628854435),(1309,14631256189),(1310,17047175293),(1311,1157557611157856458),(1313,16108044397),(1314,8389484612),(1316,15704998013),(1317,1085498367583789254),(1318,986391685037899933),(1319,130857387475107),(1320,16040362147),(1321,119860459299015),(1322,1053942376751988790),(1323,9187478466035421986971),(1324,128657222770774),(1328,819754099503210553),(1329,864790095776915513),(1330,164713781164942721221635172343550213931012),(1331,50583441154125),(1332,53332220223565),(1333,436897548071247901),(1335,53332622901265),(1336,164713781164942721221635158832751331819524),(1337,62129789476909),(1338,4612194960923569856553),(1339,16118532512258951235297370969856851972),(1341,8855491107651666583633),(1342,508967236401635369),(1343,15839617226),(1345,139654083879024),(1347,999917329071923353),(1348,436899747094503449),(1349,544967994061987881),(1350,118780540864369113610452996),(1351,1085496718383702214),(1352,62129789739085),(1356,2080986),(1357,18777576772942704948729304929297022980),(1358,139650997174418),(1359,76775645018617812804952158),(1360,1349327128194097638585494327518717753792970756),(1361,132044181597475706154202741436719023833092),(1363,9371810782839703584831),(1364,3578961118364252413977),(1368,17046667323),(1369,140202632249531),(1371,121508518387863),(1372,8191322753161133211794),(1374,1153061705091571862),(1375,292766964684890131),(1376,140203236311209),(1377,2080827),(1378,963874786144231579),(1379,121510733455532),(1380,1148550411634417855),(1381,423386749323091987),(1383,3246910714537811582984),(1384,9372063005311704744025),(1385,3758530605),(1386,123159329726664),(1387,66498779238544706291056787),(1389,98966449619093),(1390,132506923262125),(1391,130857387475127),(1392,436900846807654432),(1394,128106796474565),(1395,8670956115124821655739),(1396,1035897741606002758),(1397,279803768318192311703793876996),(1398,423386749323518019),(1399,13624737989),(1400,60480052076579),(1402,140754602672299),(1403,5906292743),(1404,7584202769),(1405,62129588052009),(1406,8389304397),(1407,1080956277935153192),(1409,70125667436420724566597785),(1411,270246767524782099),(1413,15033409632),(1414,1148521271623344298),(1415,963140927015837300539846164486),(1416,112163139592379),(1417,104466155413658),(1418,58035449955533356006604954),(1419,414379000178581529),(1420,77380144799410672119652512),(1421,126458200121541),(1422,140754603008190),(1423,75264524574546076341141640),(1424,15906717853),(1425,7248191533),(1426,68725651284013),(1427,8670969634721742938284),(1428,544983389372465174),(1429,8892393622248250540201),(1430,1058450378587398298),(1431,9187528014428489965762),(1432,1153061708111863998),(1433,77078171666487937311948992),(1434,423386199433338905),(1435,15705112648),(1436,104465887043753),(1438,129758144454851),(1439,2292100472652267710702864497246212),(1440,7158147440902082281540),(1441,1044936279962452104),(1444,130857454854321),(1445,12064512921968861904900),(1446,4611978786491785977888),(1447,855785096552456342),(1448,117570471166451539324747780),(1449,104465886945430),(1450,140754603090110),(1453,4169450602749328105513),(1454,1148547113099706558),(1455,1053963273782206618),(1457,130857723322555),(1458,15705227350),(1459,117659959255191),(1461,72846562340426815028764842),(1462,1148554809278423230),(1463,8892402629446632571036),(1465,3247009798679496687645),(1466,17115392637106702296086857554459754500),(1467,544986138285875220),(1469,986391134141128853),(1470,16643981419),(1472,16644915320),(1473,123709890977964),(1474,15704948788),(1475,9187564034978299257016),(1476,128658296512614),(1477,1080992567791370308),(1479,2081002),(1480,131957099823140),(1481,563003285439946777),(1482,1148550412104376542),(1483,1080962877890625644),(1484,17047568509),(1485,9372026952322342961277),(1486,1144037465016729695),(1487,98967321804868),(1488,130857655943355),(1489,136355146842232),(1491,9371999930724578738301),(1492,292768064330965014),(1493,1351748),(1499,8117553793464096211090),(1501,1917114),(1504,17047175295),(1505,1035945575462174830),(1506,102815478612131),(1507,105015911153827),(1508,8855491124151589601404),(1509,98967321804908),(1511,864793395117490300),(1512,8781505966930407014566),(1513,1144042962441273470),(1514,98967321804837),(1515,129758144200891),(1516,117661167575237),(1517,131953878605936),(1518,128107467563205),(1519,9371765743541136859193),(1520,16644522104),(1521,126456320467046),(1523,1080932087471333446),(1525,1053964373361123525),(1526,129758144315583),(1527,17046683707),(1528,17047175294),(1529,2080954),(1532,8670969634721742938274),(1533,1144046258828411005),(1534,544986138285875268),(1536,17047175226),(1537,136351925117048),(1538,74961887183174310477234300),(1539,140204444623035),(1540,1080992561751711814),(1541,1148538315999994054),(1542,5608368692594414641205),(1543,7896026217646117584958),(1544,1153061707037991103),(1545,70730646769477211386265656),(1547,1062978718233223341),(1548,131957099831408),(1549,16108044400),(1550,16108044485),(1552,140203572158637),(1553,74962034856220380506062916),(1554,1013431426891686082),(1555,1071986469458428050),(1556,1148550411970019521),(1557,8191345281054673428652),(1559,126456320483430),(1561,127006345191574),(1562,463922444571959363),(1564,8486466154186136076376),(1565,69521499733066483328065630),(1566,74961887327304892923986014),(1567,131953878622320),(1568,1080990366889402479),(1569,1148547663123808412),(1570,7822284278442500808763),(1571,106663500767381),(1572,1071983718196330642),(1575,123157785583712),(1576,123151611265041),(1578,631420755329857318444950896795),(1580,128657894359136),(1582,41210124826677110246101892497390469272),(1583,9371810779537410564153),(1584,129203757678755),(1585,1062978717226401955),(1587,1008922877246545978),(1588,8634085149367947952196),(1589,855784545655660693),(1591,67405695009240350505263250),(1592,66195773024908397774209179),(1593,127006143709347),(1594,8781505959783380099235),(1595,74962034712087604405026876),(1597,999919528095088794),(1598,8117553791814291906722),(1600,1148547112294113427),(1601,74962034712087604404715580),(1602,6863008542919232012345),(1603,72544183262020521629155434),(1604,71335294331400890976002211),(1605,116560715833428),(1609,15638159557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1846902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x532083c6391871 0x12e00b804b13a6 0x1e3208fc63910b9 0x217202cc79700b2) (w 0x274a093c84f08f2 0x5c0a681438cfa 0x191c404404b8096 0x5560258be0829b)) (q (w 0x2e044f1860513a5 0x12e025801702aa 0x1f920aac4c91625 0x59e427885d162e) (w 0x116a0b6cbe310f9 0x23d425681a99136 0xec4bc41e789e6 0x8e618b868e841f))) (q (q (w 0x8f600b804b06fa 0x79a11fc3170ce5 0x12c2bf823d1926 0xf7446541e79776) (w 0x3f607e82de8487 0x2eea12bc1e105bd 0x27043f4423d847a 0x26418f863d1006)) (q (w 0x12c2bf80170ed6 0xc7c3f4426385fa 0x11e4476835b14ca 0x200c4d988090a92) (w 0xb43a08789100e 0x98c33982fd0c7a 0x19fc0f3804b0ce6 0xbda131c017047a)))) (q (q (q (w 0x98a0f4c1a103d2 0x2f8c5dd80170bd6 0xc7c4e087fe84c7 0x15542e4867305fa) (w 0x302c23683770132 0x6ba135c87d0942 0xd6c5fe8b3f15a6 0x9a45328b73000a)) (q (w 0x19cc17e831f0ffe 0x1e743bf87650a42 0x6be2f58bba800b 0x222c0ca84c5000a) (w 0x23b443e867f1056 0x9ac42e81270626 0x213c02585810afe 0x8f433f882b03ce))) (q (q (w 0x16131887d002e 0x24aa0f3c38511a9 0x19ca002c017000a 0x239462a423d862a) (w 0x13541fd84d084c7 0x2042035c06b12c6 0x204c40288091296 0x129405a426b901e)) (q (w 0x9ee14380b684db 0x1f8213fc3f10605 0x19ca141c32d0e5a 0x2243d24285863e) (w 0x203440187e91012 0x21542e588588113 0xa664d28812852f 0xb7e42b88cf0f59))))) (q (q (q (q (w 0xb8e3ef893f1049 0x58a002c00517c1 0x1fc06242e58db6 0x135217bc44705e3) (w 0x21f2181c4cf156e 0xc4e43b83098c72 0xc0e23586f30605 0x145dd87171781)) (q (w 0xc0e181846c862b 0x2fc20a4c1490029 0x145dd8717062a 0xcce33c8920862b) (w 0xd3e33c83170cd9 0x26d21b9c61d0009 0x217423a883d06c2 0x2324402437d90e6))) (q (q (w 0xeb62e4863d1012 0xf164288361107d 0x14181862f1255 0xf5e1be884e8793) (w 0x2172208c4090b8d 0x224a221c83d1192 0x2324226c88b0b9e 0x2232243c83d10ba)) (q (w 0x1bcc52b44a5987e 0x2012254c4d1099e 0x2f6c2d6863d1266 0x26221ebc3d70ebe) (w 0x2f6c2d6863d18ce 0xf5c2be8bcf096f 0x54318848487af 0x2cc235838d1256)))) (q (q (q (w 0x141e4876b094e 0x17241d684428167 0x200c53a87ce875b 0x2f3c5ed863d0f76) (w 0xbf433483ad0afa 0x2cc1eb8b6d0cee 0x141b983150666 0x172446240b397e6)) (q (w 0xd8436b83339192 0x18f44048807100a 0xdf21d6cbf3000a 0x213c41e885d0666) (w 0x2fcc0028315075a 0x142be89c68667 0x5e41a783a086fb 0x1f243ff87e504be))) (q (q (w 0x14199857d06fa 0xdcc0598bf3062a 0x24ac33c832282f3 0x2cc0bc83c90afa) (w 0xdcc18a800517e6 0x160b680050c36 0x20fc059c96110e9 0x97e321887e82f3)) (q (w 0x203a18ac96b107d 0x276425243239586 0x2b0c3dd87e90646 0xcce2d087de8647) (w 0x21ca1b9cb9d1871 0x100430c437d9616 0x4540878344875b 0xeb620483ac868b)))))) (q (q (q (q (q (w 0xd161d6834509f9 0xeb63da8b930fcd 0xec324897307a9 0x1c5c5dd43c98976) (w 0xf5630e84b717e6 0xd3c1ea829517e5 0x43c09d434f97e6 0x3092087c5430a76)) (q (w 0x36458f83d3069a 0x1a0421b891d0a76 0x99c4ab410f821e 0x2db433b89128277) (w 0xd3e1a7863d0f52 0x1a1425c829f0c69 0x1f041a7829487ab 0x43c31a434f869e))) (q (q (w 0x1b2087c681086e 0xa8431a43d781da 0x12ec35644438972 0x21d44dc883e890b) (w 0x20b2252c85f10fe 0x12de3da87e71552 0x129642884a51119 0x2e4c162890d111d)) (q (w 0x12f631e882a8973 0x11c35587090101 0x29a45698159018a 0xb544de408180ee) (w 0x1df42d08094818b 0xf6204ac8890f36 0xd2e1a584610a06 0xf66283812b0a55)))) (q (q (q (w 0x1fe03f84e316ed 0x2a8434885071869 0xa6c46144ef8d56 0x11060fa844089ef) (w 0x9721a4c3e70691 0x18a4353425d845e 0x141624d89ee87cf 0x1b32046c5eb0119)) (q (w 0x11d4061450f809e 0x12460ea84908187 0x27d223dc51908f5 0x164c51845118d06) (w 0x14ee18785b28a33 0x66a29ec0411471 0x2be454d419b8966 0x9e1d480268a7f))) (q (q (w 0x1ae2170ca6f05c1 0x2945ba45438752 0x294a2adc247014e 0x80c2ce89b707fa) (w 0x15ee33582070ad2 0x179c33b86690a2e 0x179c0d1857a8b07 0x14f629e816e8347)) (q (w 0xbda0cdc03b0335 0xd3c44742f788f2 0x15ee1a788150c7a 0x18422c6c5b11645) (w 0x167c4c945958af2 0x15dc49186110f76 0x19ac0fe8a1f100a 0x1a4c3d286750bca))))) (q (q (q (q (w 0x319c600880d09fe 0x16a631e8809100e 0x312201c4030875 0x16a431e880318ce) (w 0x2ac42bd8295018b 0x31440b857b018a 0x172c39b40c58af6 0x16ce33a8b548b53)) (q (w 0x2e1a2dbcb170f69 0x19aa14fc29f0976 0x6be33c8317035e 0x2b0a25dc63d0529) (w 0x3140d78c01035e 0x97c25d880e818b 0x1842062c0c5101e 0x16520d7c61713ae))) (q (q (w 0x16b4446425f8446 0x165601e81a68977 0x15ec06285171585 0x16ee25a8b188b73) (w 0x31428b85b91801 0xa744fd40c58af6 0x16e60628be08af7 0x22ea2dec291169d)) (q (w 0x16e428045d391aa 0x1756039885e8b73 0x1ffa2dcc5b917c1 0x301c2dc45ff8c6e) (w 0x167c4f146018c46 0x181e3e58ba71326 0x43609f810d10c9 0x6d459387a710c9)))) (q (q (q (w 0x16e45c789e30b7e 0x180428f86010c46 0xc742f585f08c03 0xfe61fc84108c2b) (w 0x16e431c86151091 0x185444046298c46 0x185443b4631933e 0x138416a86308c7f)) (q (w 0x18c430a88248c63 0x188c2dc8b0b0c72 0x267a314c6290c02 0x20b444684e105aa) (w 0x18a431b88c110a2 0x29cc35546298c02 0xe1c06180f50b46 0x2e741d1847508c2))) (q (q (w 0xa54226888b1126 0x20ac3b2877f0f3a 0x2174439887d109e 0xd92061c6010c52) (w 0x23242aa8a91070a 0xe1c07d86f881eb 0x3ee2aa855701ea 0x74c04683df0b39)) (q (w 0x27b4046cc810bd6 0x30c3f286370fce 0xb82061c6230b72 0x2a22300c13115c2) (w 0x17da291c5f30a46 0x14ba193c65f064e 0xc9c29746298256 0x227c39082aa864f))))))) (q (q (q (q (q (q (w 0x17dc193850b0a12 0x17de1c28554864f 0x1762318c2d30d2d 0x219402a44938926) (w 0x1ffc31c87f88bb3 0x171c20888da8c9b 0x193e51788928823 0x19462ef81d316d5)) (q (w 0x1ca2061c61d0185 0x195e14789050132 0x196e2be851f0791 0x2cd43d988d90f92) (w 0x246c41e86570bfe 0x21f44498b9d089a 0x230406186230b72 0x264c3e5465793ce))) (q (q (w 0x2e6c32d85b68cbb 0x13842808637094a 0x23044f384750cae 0x188c2dc808d094b) (w 0x1ffc59a87b28b6f 0x196e27086528caf 0xc4414a82b90586 0x1cfc3df46899486)) (q (w 0xc2c3ea884b109e 0x1a2c34488dc8d17 0x19e4188866b040a 0x188c2dc85b7094a) (w 0x2dba252c61d0186 0x123c02880530bbe 0x30c31185b9061a 0x195c14f83728b6f)))) (q (q (q (w 0x1ed21b9c475173a 0x18dc18a8a89053e 0x140423a837309c2 0x22fc06184a50b6e) (w 0x2e3c4f386230b72 0x129431185b9180e 0x296214fc5d50187 0x30c14f885d011a)) (q (w 0x11ba061c6230b72 0xc9a14fc0af072e 0x10a44b085af0b62 0x2304193c489062b) (w 0x222c512844d107a 0x1d94449879d0efe 0xa84346882b10fa 0x210c34a863086e7))) (q (q (w 0x1424183889f0a46 0x2a4454f87ff0a16 0xc5441e8a250526 0x1ecc2268271091a) (w 0x224c3ce877f1116 0x20ac43e87e50eca 0x30c1b988c10d1a 0x2a7418c833e84e3)) (q (w 0x318c0fb8170862b 0x264c2cf8b3d062a 0x9c43f2864f0f92 0xa7e14f8a9c84e3) (w 0x11a4516840706e9 0x134c4df810d01be 0xf7c59e83f90d4e 0x82c644846a862b))))) (q (q (q (q (w 0x75429c85970de6 0x18dc499883e86e7 0xc5414f83730b3e 0x9c406184ab0542) (w 0xc560fa8410853f 0xeb217dc1f505f5 0xa7c1b9c8c10c6e 0x2d4236429f84e2)) (q (w 0xa7c491837288df 0x133a14fc2710d1a 0x5c21b9c46b0de6 0x146426744a583e6) (w 0x9c2284c3f909a2 0x18744f3829f17f6 0xd443b184d484e3 0x27da14fc46b08da))) (q (q (w 0xa4c512450b8632 0x9c61388b8e8a47 0x11be236806b08dd 0x14e626a89eb09a1) (w 0x10422d7c6431005 0x16740db81f3099a 0x80c0fe820b136e 0x954058803904a2)) (q (w 0xa4c2918b8f030e 0x1a340618271069e 0x2c430e88308163 0xc9c40240b184e2) (w 0x173c3a0876f0f12 0x322c6178c3f0c86 0x24ec43641b78b5e 0x2fc212ac86f1066)))) (q (q (q (w 0x6de13888c1036e 0x197a193c68d1245 0x148e62086431282 0x206455384b710e9) (w 0x6dc30e83270a46 0x2c4138834f09fe 0x2c41388322836f 0x2c41388265036e)) (q (w 0xffc21d40b1836e 0x1eca0dbc3d307a2 0x1c3c21642658c6e 0xa4e149850a84e3) (w 0x1f9441e807d1375 0x5bc5a1407d8f66 0xb4439185488647 0xd8426f84e31086))) (q (q (w 0x20f43ce807d060e 0x1ecc3f2882b0ffe 0x1f631b85ef0eca 0x88c1038bab0371) (w 0x18dc41e836102a6 0xa8403e88bc864f 0x15e42c389f1064e 0x187414980b1171e)) (q (w 0x167c4f18bd280fb 0x1f4428883f1266 0x263400a407d8162 0x175c300429f853e) (w 0xb4c14f84ff0cbe 0xc1c42182c305a2 0x20ac3ff877f091a 0x21f43b287b30fca)))))) (q (q (q (q (q (w 0x22ca14fc5ef109e 0xa840a98223040e 0x6d41618a4c85a3 0xc1c0ea878b1086) (w 0x1ecc41587ff053e 0xa4c16888bd0c6e 0x129c30e839d0a02 0xa4e06180b100fa)) (q (w 0x8040578b7b012d 0x434459842b01ca 0x1874150803b0446 0xa4c5c74097894e) (w 0x224c04b83ac81cb 0x1874072885110ea 0x1f605880c300fa 0x213c41e8361173d))) (q (q (w 0x54a072c637012f 0x39430342938632 0x1c443ff40e5812e 0xa7e43e882b0f92) (w 0xa861ef85df1741 0x20ac3e4874b0ffd 0x2e3a168c87d0fca 0xc9e05882938526)) (q (w 0x18dc415826f053d 0x9bc303889284df 0x1f4280861d064e 0x2e3a03ecbf30162) (w 0xa3c12882090be2 0x52058c07d061a 0x38c54e426f87be 0x1f425483f9167a)))) (q (q (q (w 0xd1214fc0c30162 0xc9e341822d0af2 0xd1644589611079 0xd1431b81791119) (w 0x16740bcc59f0b92 0xcfc54e83df116e 0xeb6460830f03a6 0x1ffc3d98261131d)) (q (w 0xc3c17742618fca 0xa7e03e829f0a12 0xa7405884a9064e 0x22177c0c300fa) (w 0x11b41e48763061e 0x2c4253857d170e 0xc9e061807d053a 0xbbe19382ef171d))) (q (q (w 0xc3c2f881791911 0x5220bcc8c1075a 0x6fc0e08207067e 0x15e415084ab0072) (w 0xa740bc800b045a 0x2e06182ef00fa 0x5442cf865b04c1 0x26fc0dc848514fe)) (q (w 0x824161833907ba 0x17c415c848f0582 0x2304187822103a6 0x2c4005857d144a) (w 0x30c03e829d0616 0xa7a005c61d171e 0x54a058c07d02f2 0x2c603e80b1061e))))) (q (q (q (q (w 0x2f14203822b0029 0x14c1ee81710b36 0x74c2f8848f0412 0x1f4071861d061e) (w 0x2e3c06180b10016 0xc74336400b97e6 0x146c23d862700fb 0x38e188866c8163)) (q (w 0x2c433a8c110cd9 0x30c005851b069e 0x2c6243887c8017 0x28b2061c5ff1001) (w 0x1a9c27a83750732 0x110460b4149953a 0x5c61ef86a71706 0x12445eb81f118c5))) (q (q (w 0x23442678b270292 0xcc50e814882f3 0x13d4588830f1706 0x11dc49b883e8293) (w 0x2c431b887f10be 0x8742fd40b193ce 0x200459a87b483e3 0x185a10ec85110be)) (q (w 0x30343f2422b83fa 0x3bc17a426190ba 0x82416082b90376 0xbec299429d840a) (w 0xa862998054853f 0x1ffc415830704c1 0x1adc3da42619126 0xbbe42f88010fce)))) (q (q (q (w 0xbba168c2d11125 0x18b2130c2610c6e 0x185a177c3dd0416 0xc2e2bb81b30bbe) (w 0xae2115c20b0455 0x18641028b2105f6 0x6ce2bb81b30c2e 0x8740398b3504c9)) (q (w 0x104312805480e7 0x2c440f885d8843b 0x16520f8c4310a6a 0x1a1425a857b07aa) (w 0xb040f68c7084cb 0x2c9a0f6c20d0572 0x2a72193c05309ea 0x5c417d82f518c6))) (q (q (w 0x242a080ef15ce 0x14645084171864e 0x82c2e381f51466 0xc9c0b8833f936e) (w 0xdd65c7861d0016 0x3bc26682fb14fd 0xcfa1d6c2b90582 0x18740e983ad05de)) (q (w 0x982177c375171e 0x15e4221426185fa 0x2b74286433f8d02 0x17121bac2ef0016) (w 0xa7430889e9053e 0xdd45c743ad8446 0xa4e14982ee86eb 0x97a130c26102a5)))))))) (q (q (q (q (q (q (q (w 0x187414e83ad1642 0x171214ec2230af2 0x10d40dd825f03e6 0xa7411582070416) (w 0xcfc01c822304c2 0xbbc340861d0af2 0x140407282930016 0x6ca072c2ef0c3a)) (q (w 0x6ce2bb822b0616 0x3642dd81551705 0x69c11581b30546 0x12d42bb84370c6a) (w 0x1a041ba829301ca 0x36630e800b05de 0xb041a181390eb5 0x2414128820103f6))) (q (q (w 0x2c342830d051e 0x2e3c0a4817881cb 0x123a0a4c0d90016 0x170410e4155864e) (w 0x240aa82b901de 0x144409b830f1622 0x18740a484b50013 0x4de06c800b0d0a)) (q (w 0xc3c0588153171d 0x151409c80728163 0x18ac29d8b1109ea 0x279c06181f104ca) (w 0x4dc27f80b1096a 0x2c06c868501ca 0x18740b88b8e80e7 0x28ac5c740b18a2a)))) (q (q (q (w 0xdcc5c180b10416 0x14544ca86f30946 0x43a058c00b00e6 0x128c05882ef0aee) (w 0x2c600580730a2a 0x71c061c30f0571 0xdcc27a8b831622 0x2c434280090a2a)) (q (w 0x2c03985150946 0x14541a740098c3a 0x188c2808009018a 0x18e43e240098016) (w 0x2db418e834e80e7 0x2600580090a2e 0x2e2b282090abd 0x1a9c00a85e904e9))) (q (q (w 0x22058c5410012 0x3161fc8b8f004a 0x2c606280b1171d 0x316004856b0015) (w 0x133c00583510029 0x1024200861281b3 0x3bc2b084fd03f6 0x3141a884d50bc6)) (q (w 0x242b5801501b2 0x242b589310a82 0x82c2b040b18162 0x36600480c5840e) (w 0xfe44db40e58162 0x22da087c0b109a2 0xadc00a86a707f2 0x2e3c058810f01e2))))) (q (q (q (q (w 0x31cc2528024821f 0x15cc08780090c3a 0x3965c7800901ca 0x2c4004856b01b1) (w 0x11d442e40b181ca 0x14437a40d990e6 0x36606c884e81cb 0x28ca087c3830d21)) (q (w 0x17a409bc01507be 0xcc22080248293 0xc9c286814911a2 0x92019c0090162) (w 0xcc2868c7303e6 0xce5c780b10012 0x14340e685bf0b2d 0xcc0588b8f0bb6))) (q (q (w 0x8142b040338012 0x7fc5a440b18402 0x1674487826e8293 0x28420a9c5e903a6) (w 0x74c2ce84cd062a 0xcc5c780250bd2 0x118442c40338012 0x5c6058890e82ab)) (q (w 0x1ffa0a9c0c502a5 0x2e3a0bcc82b060e 0x24019856b02a6 0x24019856b1262) (w 0x13341ed88228067 0x6ce100890e82a7 0x15ba0f8c4410c25 0x20f204bc0970c72)))) (q (q (q (w 0xc7436441fb9276 0x541c7855e83ff 0xcc004821d8bda 0x18740c480968457) (w 0x242f6808d0ac2 0x24ba115c0330456 0xc740b8425f8bda 0xcc004825f0456)) (q (w 0x23430e809682e3 0x240b885710ae6 0x17b452740338066 0x167204bc013072a) (w 0xf7c33141718bd2 0x97e1a8800a8457 0xfba130c3950015 0x2aa43f242658bd2))) (q (q (w 0x205c41588730f66 0x9d614488b484df 0x832147c4bd1005 0x245210dc1c90436) (w 0x233c3d24293840e 0x150a14ec8090fd2 0x2c6c0db42a387da 0xbbe09887a4856f)) (q (w 0x1fa2183c31f1865 0x266441b430b8f56 0x2742186c88310da 0x145c18ac68f0bda) (w 0xc4411d43278c36 0x102c58882b8867f 0x1704130825f0162 0xcfc1888517087a)))))) (q (q (q (q (q (w 0x7c415e4327864e 0x13240e3821f0872 0x223a0f8cac709f2 0x184a19fc8830b4e) (w 0x3bc17d80e50872 0x2c40a482c10572 0x274433e86650c3e 0x52628b83270bc2)) (q (w 0x7fa0e5c6390395 0x2f6400541498292 0x1a3a0a4c14905f7 0x13e426481c71046) (w 0xdc402a4327958e 0x1a3c2058b110442 0xd4426980ef0b82 0x16142f6843d1582))) (q (q (w 0xc7458e83270292 0x15a21a1c61b0a2e 0x17b40c48343072a 0xd0e0a4861b0b0a) (w 0x16141a18bdd1581 0xd0e0ff81490c36 0x1574077866f00a9 0x3741a984d30816)) (q (w 0xd442a782c0869f 0x1814305834f099a 0x178418e88fd0c1a 0x3920a4c3430292) (w 0x164450883e30c3e 0x274c00a867d01e2 0x52604b83430292 0x52411dc31d0475)))) (q (q (q (w 0x2f540ba414983fe 0x31dc31c87ff0fca 0x72e0e589ec8687 0x2eec0a4c08d0291) (w 0xdc62f683ee869f 0x2f3a0efc63d03bd 0x19f41f443759492 0x4bc2118a768707)) (q (w 0x20ac295852907b2 0x1d943bf887310ba 0x4be0998a4918a2 0xa94261810301b5) (w 0x116c0798b670c3e 0x1c6c269834d0322 0x4412f855f0ac2 0x19a201fc261007e))) (q (q (w 0x36e2f686c90472 0x4ec3ff41038c36 0x2a099c85d1056 0x2edc09b41ab8356) (w 0x6ac1ca801107be 0x179c12681490c36 0x2cc209bc097069e 0x6ae0b88a3f0406)) (q (w 0x80459886050b2d 0xf7c1ca812d040e 0xfc0d5c5e70356 0x93409b8383082a) (w 0xd3c2f381490c36 0xe54103812c807f 0xfc5ae83e7026f 0x2d7201fc34f0292))))) (q (q (q (q (w 0x13cc28b86a7026e 0x7fa01fc34f007e 0x2eec01f81378a36 0x8e63b1844e8293) (w 0x13cc47a849b0351 0x4dc1f3836f0206 0x40e0a4803f0a36 0x3141ee860504c5)) (q (w 0xf9c2f384cf09a2 0x6d44db41a996ba 0x2d7409b81a909f6 0x5240d181030a36) (w 0x2c4415d403f807e 0x40e1a984cd07b6 0x102c00a8b111355 0x2f2a09bc4cd01e2))) (q (q (w 0x68e63b81498c72 0x80402087470372 0xb041618337066a 0xe6408181371422) (w 0x187c01f857f087a 0x1a3c2e08a430a36 0x21ea081c61b0a2e 0x216c44188891296)) (q (w 0x307408141379076 0x18e45e441038cd6 0x146c28b8a43190e 0xfc18e81030b92) (w 0x14a431c8a7a8207 0x40c26b88bf1792 0x146c28b847d09fe 0x2f22081c61b007e)))) (q (q (q (w 0x146c0d4c26b0c7a 0x184a081c103007e 0x97e11481c103e6 0x2324576814b0ab1) (w 0x22143ff838112ba 0x21f43b2885d107a 0x98663782ba8297 0x6bc3098665053d)) (q (w 0x2844078826084d7 0x394130c9ad063a 0x19940fc82c0853f 0x171407786130c1e) (w 0x87c135433780aa 0x10e419b804f04d7 0x12c1cc85e5053e 0x186c30f8103007e))) (q (q (w 0x1d4214fc5170a36 0xd541b580e5135a 0x87c4c88612869b 0x52c1a6843900aa) (w 0x11f427f85e518a2 0x186c025851b0a2e 0x52e1aa8103007e 0xdac07289ad1681)) (q (w 0x9ac02a421f86aa 0x2b14330821f0872 0x145c0a5831b13a6 0xfc30d804b0a36) (w 0x164430f80ef0206 0x50c14f899d16be 0x8940d741438206 0x2e020a5c5e50cfa))))))) (q (q (q (q (q (q (w 0x50e5dd861b0286 0x145c2f2831d03e1 0x146c23e84ff025e 0x50c56381d709ae) (w 0xfc30d804b0a2e 0x12c28b814b0206 0x40e081803f0c36 0x9fc2e6812b0555)) (q (w 0x169439a85f90a5e 0x21e421485a11332 0x20d443b885510d6 0x4be02c87550eee) (w 0x40c30d868f1255 0x52e18e86728287 0x40c5dd81af8bca 0x18e464341438286))) (q (q (w 0x2f244e485c903e3 0x50c10c803f1486 0x87e5dd861b0206 0x2eec135c9db1619) (w 0x19b43b18209040a 0xdcc238849f1416 0x13440a18317043e 0xfc08184cf0de6)) (q (w 0x87e33e866c8287 0xa8a14fc1030cd9 0x215c41b80a711da 0x18e412388770ef2) (w 0x9a402c8bc90dba 0xbf418d8a430fda 0xfc347881b053e 0x11f40a18ac703ae)))) (q (q (q (w 0x232441b429f8c36 0x2f0c5c4863910ae 0x20f40b488848547 0x21f43b2879d10ba) (w 0x2514476849282d3 0x18e442b87df0ff2 0x2e2402c8927005a 0x17bc32a82a302d2)) (q (w 0xfc08185630c3e 0x16630d847d053e 0x277c29880a70da9 0x29ec4d788ed0702) (w 0x18e416e8857106e 0x2e24329802d117e 0x11f45218bc90fa6 0x87a016c3210fda))) (q (q (w 0x290c0f8421f8622 0x8f414fc5c903e3 0x87c26b8bc9005a 0xfc081814300b2) (w 0xb65dd861f0c36 0x16634789291391 0x3540dc423d8c36 0x356238846b18ba)) (q (w 0x23641bb81730f92 0x172430185550aae 0x21f430d8a0b0cda 0x3172151c7ff007e) (w 0x8a40b980990dc6 0xbf450783910136 0x20ac30d804b0546 0x26e3ff803f0fca))))) (q (q (q (q (w 0xe7c58781210a25 0x1c642c4855506fe 0xb4c1af86970d56 0x5443a7854d0a96) (w 0x195426287ff0136 0x1e743b2845d03ae 0x20f401f887d0efe 0x221441587e504e6)) (q (w 0x8f42b184d710e6 0x40c0a18ac7005a 0xddc0b980d48137 0xe9a06ac5550aae) (w 0xbf420d83910aa6 0x4862e48a0b0c26 0x151c090815101a9 0x3040cc82290b3e))) (q (q (w 0x1f7c41287f90396 0x40c5c48639106e 0x35601f861b0096 0x26c06a863912b5) (w 0x135c081823d0ac6 0x2eec0a1802d158e 0x221439b888a8137 0x172414f8873107a)) (q (w 0x40c188821f1416 0x227a06ac09b005a 0x14c434b837f023a 0x172c4cc84251336) (w 0x86444541218852 0x1ecc13c89430242 0x20f444287e5102e 0x1d943ce877f10e6)))) (q (q (q (w 0x11cc24f8a4910fa 0xfc04d80d50606 0x2b1c0eb84d70206 0xb630f802d0286) (w 0xb6016861b1701 0x23242e4832502d1 0xfc43e883d10ba 0x12c422d409b8206)) (q (w 0x2b1412c82ad019a 0xc6c4ce820904a2 0x18e404d40cd864a 0x13cc577845a81ab) (w 0x17441bc80c88243 0x1eb446480a1157e 0x1bc4a281210962 0x209424182d5046a))) (q (q (w 0x215c41b88810fbe 0x35443b87590f32 0x226404d803f0fda 0x13cc47a84cf019a) (w 0x26e30d8103005a 0x28633d831d0ce1 0xb4050861f0135 0x186c5c08bbb0206)) (q (w 0x28633f80e28137 0x40c04d803f0352 0x26c0818219005a 0x13cc26786f30a0a) (w 0xb6081803f005a 0x146c27f808d1879 0xb428b803f0c36 0xb42f58b328137)))))) (q (q (q (q (q (w 0x17ac11f861b0136 0x52a064c09b005a 0x356016809b0bba 0x256420e8a710ffd) (w 0x6e401880390522 0x5445ea82230376 0x1f9410c882b127e 0x20f43bf879d0eca)) (q (w 0x20f41c0855902e6 0x35440b88730096 0x26c064803f10fa 0x186c23e885d0c36) (w 0x3042928b4c8063 0x18f46278c3b1006 0xc7c4db88990b3e 0x19a43ec867d05fa))) (q (q (w 0x3542ee803f0ce6 0xb404d80c90062 0x23cc18f82388063 0xfc181849f072e) (w 0x26c2ee8a0b07ce 0x32406a8031005a 0x23401640318c3e 0x3560ef8bca8193)) (q (w 0x171c0f781f30376 0x19cc10382630b3e 0xb4353857f07ba 0x226c09084b10072) (w 0x13cc26788f50192 0x186c01f809b0062 0xe630f802d0bd6 0xc401c85dd1729)))) (q (q (q (w 0x2cca016c09b005a 0x300a018c5eb047e 0x186c016888f0192 0x16444d68014805b) (w 0xfe2ba81b88073 0x15a41a9820102a5 0x116a04dc369071e 0x29841008a37123e)) (q (w 0x3240a487de8193 0xb0c19a89db007e 0x243c508820103f2 0x14f4639801501e2) (w 0x1a3c521805306da 0xf8c5888038807f 0x19ac347809b007e 0xe618e802d0c36))) (q (q (w 0xfe18e868f0cd5 0xce42c5409b8c36 0x118452c40c9866a 0x8040fc81bb1796) (w 0x38e52180c90572 0x5cc233855910a9 0x38c1468c6b0132 0x1ce0398bca81c7)) (q (w 0x290c10081f90376 0x32428580728207 0x264c08182b9066a 0x116c04980e3146a) (w 0xddc1da83b10766 0xdb420580511486 0xf0c16481a280e7 0x98400a82c3056a))))) (q (q (q (q (w 0x1334078807306a6 0x290c2e0851b09fe 0xdb4335861b0072 0x26c029853d005a) (w 0x12cc22d4053863a 0x1e8c11a4073810e 0x2e1412880b9113a 0x73c100801500e6)) (q (w 0x98416082c3066a 0x14c26983db0032 0xe428d802d06da 0x6618e866b0136) (w 0x2c4401cc8650541 0x26c18e801900a7 0x21f42e587348033 0x187c00c409b9116))) (q (q (w 0x160401e83ce8033 0x1dfc5a887e48193 0xec2c040e39722 0x40e1cd83cb079a) (w 0xd4a00cc0191775 0xee42b04121871e 0x54624818f0287 0x1c6c22d81210293)) (q (w 0x3241fb84d28297 0x186c12c87330eb6 0x15d41f74153805a 0xfc41f5852882d3) (w 0xc74193866a8333 0x6600c8bbb0c36 0x18fa0d1c23b1775 0x22b452841a98612)))) (q (q (q (w 0xddc1a980150453 0x290c2e481a90aaa 0x199c16084cd0bda 0xd2211cc019040a) (w 0x8e45dd423d8826 0x243c5dd4239983a 0x6410286670472 0x8e62aa887c8033)) (q (w 0x6630d80191701 0x3609882670019 0x8fe3f281750ffd 0x18e43ef81750ff1) (w 0x545288151047e 0xb0c34782e71856 0x82c559866d18d6 0x234401684b308b6))) (q (q (w 0x27242678209133a 0x294211fc0190c36 0xf6c3d18015142a 0xb0c3478b11170a) (w 0x82c559866d04b2 0x2b6c22d849d0eb6 0x27244ce8209047e 0x186c26784d111a2)) (q (w 0x302211fc019005a 0x290c5e5887d041e 0x83c4ff8652841f 0x2b1c0e3831d1486) (w 0x135c27c84b30876 0x28620e3c02d047e 0x22042fa8a911326 0x22fc31c88f10f32))))))))) (q (q (q (q (q (q (q (q (w 0x194c4f680c105ba 0xe240388048841f 0x1be438080e30b46 0x109c604834706ca) (w 0x125c2f988d70842 0x1ecc43e85cb0f46 0x1e743bf88730fca 0x290c442888b0eca)) (q (w 0x11540ff81c68093 0x122038c019047e 0xe7421f8071041e 0x172452181d709ae) (w 0x8fc4e48ac703fe 0x12630d802d0032 0xc6c33680530d1d 0x186c11f84f90092))) (q (q (w 0x187c30d8b810032 0xd4429c40199776 0xb0c11a8b848093 0x332029c8991566) (w 0x14c5c04071950e 0x1bc30d80a100e2 0x116c47a861f15b6 0x13cc28b84ad099e)) (q (w 0x26745dd802d0032 0x642798517099e 0x1f5c00687d08033 0x363ed87a10f9a) (w 0x289a029c08d0031 0x1540e888e503e6 0x23c1ef83dd002a 0x12cc039845b0296)))) (q (q (q (w 0x1ce1ef812080e3 0x8040588575146d 0x28638d859d08b6 0x2e456f81910285) (w 0x336229814900da 0x54027841111c9 0xb3c0c140938126 0x3644c800d0112)) (q (w 0xcf410681890551 0x2f84240800d062e 0x7240fa81ef060e 0x19c09e80551842) (w 0x116c03780930116 0x28426683dd019a 0x14c28d861b00e2 0xb400c85e700e6))) (q (q (w 0xc7c5a940678c3e 0xf7c1fb810280e3 0x1ce259845b0e36 0x22612e863d0539) (w 0xbf43ec831704de 0x1c404580550436 0x6b46308c47002a 0xf341e580c90362)) (q (w 0xf7c1ee83f709ba 0x19c03984530e36 0x186c28d802d00a6 0x3182045c0190bd6) (w 0x5402a81650302 0x3cc26983df07ba 0x171c1ef8c268127 0x146028804f1466))))) (q (q (q (q (w 0xf41fb84dd079d 0x3cc04984d30b02 0xb3413a409380a2 0x205c42e85490042) (w 0x25a440440218efe 0x78401080a18c7a 0x8d41a08113046e 0x152c0ac82748043)) (q (w 0x1dfc42e858d0a92 0x8403c80a11116 0x314450083410226 0xcf412d8be111de) (w 0x80c0fc8af50d1e 0x167417c859f07ca 0x13345158a7f1466 0x120427f80b900da))) (q (q (w 0x642f5861b0a36 0x1a3a010c13d00c2 0x1e60c389670e66 0x146c05c83d70041) (w 0x54c201817e8043 0x259c03c868f0192 0x441cd8021063e 0x1cc2f5808b0126)) (q (w 0x6428d805300ce 0x8630f861b005a 0x8400c85eb0499 0x6430d80308043) (w 0x23407940218042 0x19e15381b880a7 0x24ba039c133102d 0x179c6248015075e)))) (q (q (q (w 0x171c0f989ca8117 0xdb41b480dd0b02 0x17ac4c885968127 0x24c15b86f703a2) (w 0xda404584510a36 0x640108355005a 0x6430d80310c36 0x28657f87c88127)) (q (w 0x2845ea815f139d 0x15a2050c5490a9a 0x32610380c515ca 0x2c606e80b10b2d) (w 0x336124830b0ffd 0x6240c88be114c2 0x7bc0f5820d02e6 0x32606480b10b8e))) (q (q (w 0x324c050803b034d 0xdb421d80b906aa 0x16042ca40a188a2 0x32405080ad00f2) (w 0x28cc266806d0132 0x2342f5845108b2 0x6430d851b0876 0x24c016802106da)) (q (w 0x1fc46108c7a8043 0x186c010803080f3 0x14a010c61f0032 0x145c47a85eb00a2) (w 0x1e2028c0190042 0x1a422d83551322 0xb447a84ad00a2 0x145c27984cf07ba)))))) (q (q (q (q (q (w 0x5200cc0190042 0x8609086fd031e 0x1460b985590351 0x10cc01c82f50376) (w 0xb4111803b034e 0x146c0478453063a 0x14e00c861b0096 0x102c2cf81cb1795)) (q (w 0x15415a8bd080d3 0x162c1db80690072 0xb402981930122 0x43418e80190bca) (w 0x146c266808f08a6 0x31aa029c3770c36 0xddc18e805300a2 0x146266801306a6))) (q (q (w 0xbd401d83c30685 0xe6c4d683d10586 0x12c5c08051002a 0xb430d84cd0042) (w 0x23c229851b0032 0x14458a8a1080a3 0x2842028c31d011e 0x1460288adb0676)) (q (w 0x52452583510041 0x97c19140218bca 0x15415a87bc80a7 0x64c03480ef0072) (w 0xd4c1d983bb00a6 0x12c18e85e50026 0x186c15384cd0032 0xd0a009c02d0966)))) (q (q (q (w 0x73c16181ed0302 0x17940098015135a 0x116c010861b063a 0x4e016801900a2) (w 0x186c0098ac506cd 0x116c25980b7063a 0x4e28d802d00a2 0xf1c1538b430685)) (q (w 0x104100833704b2 0x2c4c16082c301ca 0xc742f280131422 0x12c28d84b3016e) (w 0xb4028845b0042 0x186c5c080190c36 0x15b40c7821c8027 0x6040df40218dfa))) (q (q (w 0x2c8430983c70646 0x83201cc223009e 0xd9a020c1b90082 0x4c5dd405180e2) (w 0x8ec00c85e50216 0x66c15280de8027 0x4e0098bba80a7 0x7b40c681811905)) (q (w 0xc744d681cf0586 0x186c00c85e506aa 0xc7c0c6825880d3 0x540348bba80f3) (w 0x42c009802d06d2 0x832009c0190bca 0x4a034c31f031a 0x30a407240138c3e))))) (q (q (q (q (w 0xaec1f1843307fa 0xb40788591063a 0x4c5dd80110032 0x1ec412e89568027) (w 0x205442d88290ffa 0xc7c02840918fc6 0x187c0d1801280a3 0x24e2b6804a8027)) (q (w 0x304a050c03b0375 0x2e612e80d50b4e 0xf1c008819d0c25 0x2e401c829301e6) (w 0x116c259826f054e 0xc7c18e8ac91136 0x19cc17e81fd0fb2 0xb404984cf09a2))) (q (q (w 0x6410c85e50c36 0x4c0d740398026 0x12cc58140b98032 0xd0452480728193) (w 0x32405a88f300e7 0x124142821906ea 0x2e433184fb01e6 0x24c2f280390026)) (q (w 0x12630d802d0032 0x14e09f84b300a5 0x2d6016849d08dd 0x14e444d805300e6) (w 0xa14024801100d6 0x86401c84fb0172 0x64009802d0bca 0x291416f40398c36)))) (q (q (q (w 0x12644c8c0f14aa 0x1ec43fe825d119d 0xbf402487e310b6 0x4c5f580388093) (w 0x150450580ba80d7 0x19ca039c31d064a 0x1cc02980b50092 0xc9403584fb08ae)) (q (w 0xe41aa861b0026 0x2eec00c85e5005a 0x2eec10f80188073 0x4e30f80130072) (w 0x7e42cb4039811a 0x6d40a740498c12 0xb4259845b011e 0x3b456b40538032))) (q (q (w 0x1ce0ef8c0480d7 0x29fc100859f0082 0x1bc08b84cd0b3a 0xa9c24082f3001a) (w 0x2dc01080510122 0x146c30d809300d6 0x124332803905e6 0x50400c85dd005a)) (q (w 0x310a006c01300a6 0x1740068021836a 0x3600c802d0026 0xbf413780890fb1) (w 0x14c4b389110083 0xe428d861b0026 0x143a006c00d0032 0x34028cac7098e))))))) (q (q (q (q (q (q (w 0x1ca006c0190026 0x540e88c7500d2 0x186c00c85dd0116 0x332034c02d06d2) (w 0x70444c820d02e6 0x33c06880ad0b26 0x1b40b784d30132 0x1a400780ed00d6)) (q (w 0xbcc30d80930b3e 0x3422c86650072 0x8402785dd0092 0x64009802d00ba) (w 0xb6c23f852e801f 0x6ec44c80cd0fea 0x8040928099015a 0x106c1df81170eae))) (q (q (w 0x165c058801502de 0x3c3c5861304c6 0x186c28d84ff0126 0x116401c82f306d2) (w 0x13c2ee8049001a 0x4c016805d0042 0xe430d8be10032 0x13340e8859c801f)) (q (w 0x5040358117002a 0x177422c8021001e 0x341b4801300ba 0x6401c82f3005a) (w 0x19ac4c889b6801f 0xd5400985dd001e 0x640288019001a 0x62006c61f0026)))) (q (q (q (w 0x36009800d0252 0x116c24e80410ce5 0x864016861b00a6 0x226c00c85dd050a) (w 0x4c046800d09a2 0xe60628b5c801f 0x177402e899104c5 0x3426880130d4e)) (q (w 0xb400783550032 0x13ec010400d8c3e 0x64009805d001a 0x19ec217400d805a) (w 0xb400c800d0a2e 0x3e12a8844801b 0x212c417894b108d 0x18e41de40139082))) (q (q (w 0x152200cc1371792 0x62010c58f047a 0x13fc006803f0bda 0x1f0a00ccbbb0a36) (w 0xb643687db15f6 0x1f5457d81690f7d 0x159a01fc5ed1092 0x15d40c4846106ee)) (q (w 0x25da016c853005a 0x1b82020c15f01a6 0x191c3dc40498aea 0x11840a64051934a) (w 0x15d40c4856706ee 0x1dc087405180a2 0x1a5c1808235113e 0x5640b08a690d56))))) (q (q (q (q (w 0x1fc2308273058a 0x215c412881105c6 0x275402887590ef2 0x5dc2f6803f005a) (w 0x204a01fc4ff112a 0x14e44080518c8e 0x64006851b007e 0xfe18a8ba3062a)) (q (w 0x235c2e5815901f5 0x211c2d08993134a 0x1dc44228841103a 0x70c2e6802080d3) (w 0x28c35e87051546 0x22fc03f80bf0d56 0x2bdc230897105e2 0x254445888d7055e))) (q (q (w 0x26940ac85a10752 0x1aac380838880d7 0x266c39a838b0842 0x21544298297103e) (w 0x25441d4835b00d6 0x1a42d088d71162 0x29a4325406b82ee 0x215c03d807f0b1a)) (q (w 0x1ac424875910da 0x1ae15781770caa 0x1b9435580a30d21 0xe1c4b882130556) (w 0x2a442fb85550716 0x1f743eb82830aae 0x1f6c19683330fa2 0x1f543ef876d0e76)))) (q (q (q (w 0x1fea035c17700d6 0x168c3e385bd128a 0x26435580410f5e 0x9cc458828105c2) (w 0x1fc534846311da 0x209c3f0887902aa 0x1d7443788591102 0xc74035884b0ef6)) (q (w 0x5f445d404182ee 0x2fc40786df014a 0x31645358647151a 0x56457b897105ee) (w 0x207c178801e80d7 0xea403587731012 0x269446b8afb1162 0x7e0bb80690b42))) (q (q (w 0x9cc16280810469 0x21dc40882e300fe 0x1de44368857104a 0x5dc00f88490eb2) (w 0x2254020805313aa 0x1a3c55e87fe803f 0x13fc262801e8083 0xfc00c839d001a)) (q (w 0x70c01040198a36 0x11c2e187090dd2 0x25445889510002 0x21ec2e5879b0ec2) (w 0x131423088890b42 0x13fc28d885b0746 0x16e4157800d109a 0x220c43887e31052)))))) (q (q (q (q (q (w 0x146c44a803f0032 0x84c3894001801a 0x26642d2895f09e2 0x91437280068033) (w 0x1e13482ff014a 0x2640038c330fdd 0x1fba00fc7710e92 0x118c003801f063e)) (q (w 0xa2400c83650dfe 0x168446b863d0332 0x207440387710e92 0x5dc26288451082) (w 0x3427f851b112a 0x66323880c800f 0x27140ae80a315d5 0xd6c02487bb003a))) (q (q (w 0x24ec46b8951100a 0xe2c32382990b42 0x2bdc47d85ed0032 0x5dc4b8846106ee) (w 0x3428d889509fe 0x200a003c315000e 0x53418a80070c8e 0xc5402883150a36)) (q (w 0x204431e8884800f 0x1e18a80070033 0x1e00383151745 0x1b9446a82130155) (w 0x172c45d896d0bea 0x23b441c83850b42 0x11844b8838b12a2 0x4bc1de88f10026)))) (q (q (q (w 0x3e0bb800f1036 0x1b9437f821305c9 0x22ec07a896d0bea 0x16844d288d70b96) (w 0x212440e884b108e 0x23b42e94013908a 0x26443e8041003b 0x3444a831d0c72)) (q (w 0x1fa200fc0070a36 0x76323880f003a 0x160425f803d07a1 0xc7c1298071050e) (w 0xd541ad801f003a 0x23ec007817711ae 0x25c404c846106ee 0x13fc000822f0026))) (q (q (w 0x1c006851b112a 0x7e31c888a803b 0x55c2a5401d803a 0x1ae43db85b10043) (w 0x6da01fc0a7014a 0xa1c2c084bf007a 0x1fe418f82531672 0xe2c4768a69007e)) (q (w 0x2204436882510ee 0x2bdc1bb8099003a 0x4c47d846112e2 0x5dc000822f001e) (w 0x13fc003851b112a 0x84c5a54001801a 0xd6c21085f50712 0x266c39a8a910b42))))) (q (q (q (q (w 0x207c5c585a90716 0x214c42b8859052e 0x442a874d1082 0x3444a84ff02ee) (w 0x22ea000c51b000e 0x2e02003c8ed03ce 0x15cc1b840018002 0x191c3e785a1033e)) (q (w 0x203423a8808801f 0x2430e800e8027 0x6400680010066 0x14c00680010066) (w 0x6000800d0066 0xb02007c00d0c41 0x15a41a98201099a 0xd8459b4019802a))) (q (q (w 0x3c4036806f0892 0x118404c83770032 0x24ca00ec4ff12e2 0x37400e883b067e) (w 0x25c44a85e50c0a 0x418e8a0513a6 0x2df201ec00d0a36 0x179401e82fb003a)) (q (w 0xc745028097112a 0x47c006851b0002 0xd84611401d8a36 0x281400e883703c6) (w 0x765dd800d0a36 0x184c22083fd0b21 0xaec0fc84af0866 0x179418e80f1121e)))) (q (q (q (w 0x106230805e807b 0x24c410e803d1775 0x4007801d0126 0x13fc08383bc801f) (w 0x3428d800f112a 0x10b4314401d9702 0x11c34b870f113e 0xe8c1c389511162)) (q (w 0x22143f2882b10fa 0x5dc45f801d073a 0x281447d846115ee 0x3427f85ef112a) (w 0xf6007851b0002 0x103421681191151 0x268c294852b0332 0x5dc45f803d09c2))) (q (q (w 0xe74230897115ee 0x146c44a8a05003a 0x3427f80010bde 0x1a5c2d58020807b) (w 0x294053889f0f6e 0xb843d94021870e 0x96c14381730422 0x1c412982590f92)) (q (w 0xe1c4a880210ffe 0x20ac43e88730716 0xa02010c099110a 0x78c1c58afd164a) (w 0x8431c886d104a 0x11844b88af702ee 0xf418e8a0511f6 0x3c44a85ef09fe)))))))) (q (q (q (q (q (q (w 0x400e839d0a36 0x2e0428d8b65001a 0xb5c355400f9776 0x13841c583d90b46) (w 0x2448185b2803b 0x3400085e5001e 0x3e0068a048003 0x8631c81fb1115)) (q (w 0x8444081e30619 0x229c07880188043 0x26140114019949e 0x1f1403f827700ae) (w 0x18e43ef802d09c2 0x37400c8b971796 0x23ec19085c11486 0x11841bb804912e2))) (q (q (w 0x6cc2b3401989fe 0x293c0108019043a 0xc5c27f846106ee 0x17b41c1851b112a) (w 0x2e04007800d0002 0x6628d8b651776 0x76c0cb86ef042d 0x235c2fa88bb01ea)) (q (w 0x211c2e585a1134a 0x3442288491096 0x260c22340218642 0x1c3ff402d89c6) (w 0x22ec0e2800790fa 0x26447d863910fa 0xf64b8846102ee 0x2f41c3811901f1)))) (q (q (q (w 0x111c4b884610a56 0x1de4436887703c6 0x8460d8321007a 0x2254000831709fe) (w 0x8628d8019001a 0x25bc05384e30da9 0x1ffc1c385290a5e 0x18e401ec87d10e6)) (q (w 0xc844b88af708c2 0x21b40f18528808f 0x185c20d8a05008e 0x19f4112804b026a) (w 0x427f80210bca 0x146c00c800d112a 0x665c0851b16ca 0x64004867907d1))) (q (q (w 0x102000c00d0002 0x2cc4103812d06ee 0x225404684ff0d1e 0x66000800d0a36) (w 0x6aa010c00d01fd 0x17ac28d8a8f1496 0x146c27f8040808f 0x40238377011a)) (q (w 0x3428d88950032 0x29c3db84608033 0x914123817b014a 0x1d243f78c4504d2) (w 0x2a2023c81d0f1e 0xd5451640499596 0x18456580150892 0x96c5a78a6280a3))))) (q (q (q (q (w 0x2104023880680a7 0x742da81a4808f 0xf64294819915d6 0x205c633838b1346) (w 0x7647d880d1026 0x1a6538863d0ffd 0xa3c47d8177003a 0xbc02f8387070a)) (q (w 0x259c0b680470082 0x9c200ec8950d1e 0xf64294869f0332 0x1041c383811346) (w 0x1e24407881718ce 0x1a2023c80d0ede 0xe1c1c288fb02ee 0x11c0b68041005e))) (q (q (w 0x3fc02f828f0bde 0x404680fe808f 0xf640244069801a 0x1041c3844712e2) (w 0x319c4ba87890ede 0x2341e04049901a 0x12e418080a880d7 0x26412087e500a6)) (q (w 0x844391802680a7 0x96413e817314d2 0x161c0298b390f92 0x1ac1c5863d0132) (w 0x5dc47d831f00a2 0x25c404c8079001a 0xbc1bb8387070a 0x5b402485ef0082)))) (q (q (q (w 0x74023824100d2 0x23444a80190b72 0x3427f851b0002 0x146c000808d00be) (w 0x66000808d051e 0x2baa00ec08500d9 0x14a4053810103ba 0x1fa464287bb034a)) (q (w 0x2034409881718ce 0x1afc36a402791f6 0x2a2c575853f0a5e 0x1f92020caf714d6) (w 0x29c3d98041003a 0x222c3ff87c912de 0xf0431e89710132 0xf7c2668c49004e))) (q (q (w 0x8042cb859d0b3e 0xddc0968ac102e6 0x23ec230897115ee 0x22542f5808d09fe) (w 0xe0c00683210a36 0x7603480010032 0x13fc00e897f15bd 0x3428d88950bd6)) (q (w 0x146c046805f0002 0x234601401d8002 0x76000801d111e 0x1184476803f12e1) (w 0x25c401e8427005a 0x1d943bf87ff08c2 0x9e445879d10fa 0x14ac1c380a701f1)))))) (q (q (q (w 0x111c230897112de 0x18f43b7880f0fd2 0x9e190802709c2 0x2bdc29484e10079) (w 0x185c20d846112e2 0x9c33e82250096 0x22542f584ff06fa 0x742dc80190642)) (q (w 0x4046851b001a 0x23428d805f00d2 0x59c01140278002 0xac40a340238eca) (w 0x8c26f815b09de 0x1f2453582771516 0x23e414580510fca 0xe1c1c2809900f2))) (q (w 0x205c230897106ee 0x1e7443e87650efe 0x17ac09a83211116 0x16e4034802706fa) (w 0x225400c801d011a 0x13fc000800d0a36 0x33 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1148546562874138843),(2,1049465171914481850),(3,313090020019466090866111522459939586048004),(4,136904634491092),(5,15571148998),(6,17114554581),(7,140203437809748),(9,8265105217602691178554),(10,13020446866),(11,1144050660432199899),(12,77078171594422096600465495),(13,10182981046451145187346),(14,9408956497308086427867),(15,16107044971),(16,140202430906452),(18,129758144553147),(19,9408956493459728588982),(20,145140367032329),(24,9408956502256626958558),(25,136903896236219),(26,145138219417609),(27,12396644407632502292552),(28,1148547113166889182),(33,164713781164942721221635140805158682804228),(34,10231593172696983279723284674338700832033847951364),(35,328070421560453148744980250808293826216024),(38,48384350740502),(42,13691617436),(43,68723235266605),(44,77078171666480240596091067),(45,35738289111057),(46,8892389109851255054537),(47,14362820694),(50,382835107129638931),(51,41210773863784427099555458809431621784),(52,1148541065248858196),(61,4612231016111216959541),(62,140754602934459),(63,4464548962836026925085),(65,237708062813895730297963675654),(70,140203504918715),(77,1080990362728489040),(78,1058449279075778723),(79,42207755695471919697598559764458971239),(80,70125113921492577663877273),(84,193134967733996863837343711238),(89,76775054254389657311477833),(96,563009333223759925),(97,106115490078890),(98,15571148991),(100,70125556755956282309288089),(107,140210958444143052112326877918847865847812),(108,1008923978503258201),(109,9408956502256358523102),(114,112712828297396),(117,42207755774710661493520277765537153150),(123,563016479579480089),(126,1541621604640814286542194696388612),(128,48384216375325),(130,102266796220470),(137,12483739702),(144,1040442578087477443),(145,17115737467781734501344177469438164996),(147,963886876812320857),(150,1148547113099509926),(157,391848905669009433),(177,10773132750418941878306),(181,1144031411797065769),(182,15436562534),(183,98967590576290),(184,129208120066218),(186,544968543952085028),(187,1008922872884477969),(188,864791192537104447),(197,900788101369757781),(204,436900846807654469),(208,1071985916615409820),(213,631422266487194901971287589064),(218,132507057873052),(241,1053965472334954589),(244,8781708630563980001436),(248,8855491120852114579566),(251,1062978717226475685),(253,900788102779199573),(255,140203236507835),(267,1369129474381414440),(268,140203907596481),(276,16040353900),(277,8670969634170376503442),(284,126452159594566),(289,1071985918763294925),(295,1085498367852232860),(299,1541621604640814286538346875453444),(306,129208187412649),(309,77682892619015061048213670),(310,8302012232498152661138),(317,7896039730096213516434),(319,761933),(322,140203706269879),(324,423386749323485251),(327,12886425664),(330,140204444532860),(341,18776927656597554358921924727409786884),(357,4464621008333893500969),(360,76775275912594055081820284),(375,6862873395893990015009),(378,864795044384907420),(393,15705358438),(418,8855337943483162656865),(421,54832805001733338533670894058663870531),(428,20771641833508919099024031002103169028),(430,129205368479898),(434,11953868503918762827842),(446,1835104),(464,7084387493899038818342),(482,1144030867007455301),(499,1058467972921188538),(502,8389238857),(508,1080994217731006676),(544,15906611389),(549,139650191564854),(550,1144046255069847655),(583,8670956115125022998715),(585,311994743918519647698459688966),(599,112162871140533),(605,1144046255204180077),(608,1013430327111508121),(621,1008926177526521949),(630,1947341606001797778061369811271684),(635,70125113998057619821199513),(645,102816686727337),(652,8744815157260907405467),(659,7932969249239876427929),(662,8892389113150192591044),(672,999919526551707795),(673,267418625343227898729127346182),(685,2089303614319446441791364811325444),(705,1148554809949610209),(710,7583735853),(721,1751943138014003206),(729,140204444623038),(732,8486488679886760657016),(760,130857655845051),(763,60480052453443),(766,562985691307745300),(778,17114685627),(793,15905497161),(800,1785983),(802,14630748267),(804,1008928377020252357),(806,15704965174),(808,1085496717510926517),(812,8707921669113622519971),(813,563009333559468092),(814,1144006672785440821),(817,999919527357005970),(840,14351864145614343290884),(843,14499483139698522718212),(844,594281948101736375078309265440),(845,14794586003383372529668),(847,1842015130561413126),(850,3252489),(851,1058467972988494019),(852,62129655504975),(853,14315015698961427202052),(855,14610163604140780027908),(857,562980743303897113),(860,193141617342540602708081033220),(863,61028801634383),(865,311989907624873321229017284614),(866,3219749),(867,3252501),(868,140203236507838),(869,563012083210788909),(872,140203907596478),(878,4612172442925433028637),(885,1747431843080536104),(893,3252549),(894,1148550411634417830),(915,7248257069),(927,68727060471849),(929,1071986469458370723),(931,1148520721666203814),(943,116560715817044),(962,1071985918628880557),(965,132506990764195),(987,255041944848955752161738883076),(1019,117660227444822),(1040,131956026089584),(1041,7527140881267734954138),(1057,3578961118364319522841),(1072,102265051635863),(1073,15705260157),(1098,1117015867253227609),(1103,1765453936896114694),(1104,193138594659056679163395096580),(1105,2089281327771555914135819929124868),(1106,1040455223880638665),(1109,111063829340231),(1111,1941669),(1117,62129588461606),(1119,15033917536),(1127,391847256200241177),(1134,15705309280),(1135,1148554810352320734),(1136,1071985917487964323),(1139,1040449725718405270),(1141,1040449724912836774),(1142,56630755123279),(1145,1148538315932745878),(1147,1058467972921188506),(1149,5906276357),(1151,8389533732),(1152,1013430327178879126),(1157,69826572509254),(1163,130857386434599),(1164,66526292647941),(1170,999917328803635350),(1173,17181958366),(1178,14630748219),(1180,16107651184),(1181,62129588314185),(1188,103913848504373),(1190,77380144848943669944123561),(1191,105565599539264),(1192,7181344845),(1194,292766415130648598),(1199,508966138030923824),(1206,508967238280683561),(1208,544987237797502998),(1215,109407715917911),(1219,140754603040958),(1221,4169401061505434837065),(1225,7248191529),(1227,16040648807),(1228,4464621025928227291209),(1231,68727060791356),(1232,8389533764),(1233,563003285574426692),(1234,7584178212),(1236,1613932),(1241,1080966173539803194),(1243,15839617215),(1249,1040453574143418569),(1262,436897548205678624),(1281,128657088553044),(1282,15705210964),(1283,8670956120623252308167),(1285,1148548761561784510),(1286,1148547112294342846),(1288,12617998490),(1291,140208964095034664983155132568022842212356),(1292,188186230592470735450714275844),(1293,1117009268773986491),(1302,1058466322244468931),(1309,14631256189),(1310,17047175293),(1313,16108044397),(1320,16040362147),(1324,128657222770774),(1331,50583441154125),(1336,164713781164942721221635158832751331819524),(1342,508967236401635369),(1343,15839617226),(1345,139654083879024),(1352,62129789739085),(1356,2080986),(1369,140202632249531),(1372,8191322753161133211794),(1377,2080827),(1378,963874786144231579),(1379,121510733455532),(1381,423386749323091987),(1383,3246910714537811582984),(1384,9372063005311704744025),(1386,123159329726664),(1389,98966449619093),(1395,8670956115124821655739),(1396,1035897741606002758),(1397,279803768318192311703793876996),(1400,60480052076579),(1403,5906292743),(1404,7584202769),(1406,8389304397),(1411,270246767524782099),(1413,15033409632),(1414,1148521271623344298),(1415,963140927015837300539846164486),(1416,112163139592379),(1426,68725651284013),(1428,544983389372465174),(1429,8892393622248250540201),(1430,1058450378587398298),(1431,9187528014428489965762),(1432,1153061708111863998),(1436,104465887043753),(1438,129758144454851),(1453,4169450602749328105513),(1454,1148547113099706558),(1457,130857723322555),(1458,15705227350),(1465,3247009798679496687645),(1472,16644915320),(1473,123709890977964),(1474,15704948788),(1476,128658296512614),(1479,2081002),(1484,17047568509),(1486,1144037465016729695),(1488,130857655943355),(1492,292768064330965014),(1501,1917114),(1507,105015911153827),(1511,864793395117490300),(1515,129758144200891),(1519,9371765743541136859193),(1523,1080932087471333446),(1526,129758144315583),(1527,17046683707),(1529,2080954),(1532,8670969634721742938274),(1534,544986138285875268),(1536,17047175226),(1537,136351925117048),(1538,74961887183174310477234300),(1547,1062978718233223341),(1548,131957099831408),(1583,9371810779537410564153),(1587,1008922877246545978),(1588,8634085149367947952196),(1598,8117553791814291906722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1846902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xe1c08c80bd0151 0x5dc295880f1596 0x111c230897115ee 0xdf400c84e10c7a) (w 0x742dc889509fe 0x1a4046851b001a 0x17c00080270482 0x66000808d0a36)) (q (w 0x4b42ce8571140d 0x146c1038203018a 0x7600680090bd6 0x2f3a011c57304c9) (w 0x8c33c808d0c3a 0x7400680091662 0x2012011c0010032 0x204c00585711316))) (q (q (w 0x20344048c6712fe 0x2400e85b30c7a 0x146c000808d0032 0x66011800d09fe) (w 0x64009863d01b1 0x34000808d00d2 0xd4433140018a36 0xaca008c0110ad2)) (q (w 0x4e163832903b2 0x96200cc5f714e1 0xd2a00ec25104f6 0x1b140b1402386b6) (w 0x85c50c86ed00fe 0x5142fa819703b6 0x2be44d285a112a2 0x9e47d85cb1176)))) (q (q (q (w 0x2942ac80231145 0x6aa011c50708be 0x1b2410380390dfa 0x406d81ff1776) (w 0x234007402d88ba 0x7e013801e801f 0x152c03d810104ad 0x221444083630ca6)) (q (w 0x7c3cc8c6903c6 0xc4c45f80590642 0x117444a8a4311f6 0x234016800d055e) (w 0x1c9a007c00f0002 0x23ec08086ab03ca 0xc7400086d0803f 0x9e010800f801e))) (q (q (w 0x400780311775 0x141c2498018807b 0x205c3ff882b0a06 0x1e743b2877f10e6) (w 0x1c2401180d68033 0x11434f826900ea 0x18f459287890fd2 0x2bdc283850311f6)) (q (w 0xd8c1b084e1088e 0x64585894f1346 0x2eec2c3804702da 0x17bc2f28219050a) (w 0x19542628027007a 0x3c22e800d112a 0x2e02007c02d0002 0xb400785b9011a))))) (q (q (q (q (w 0xc4a007c00d08ba 0x6600081ff011a 0xd12011c08d11b9 0x15541bb8ab903e2) (w 0x282c2e485411486 0x3c046801916ca 0x9ac0118001063a 0x19b410482050d1e)) (q (w 0x3c0008b651416 0x2d9200cc31d011a 0xc7400c85e51416 0x5200cc00f011a) (w 0x645dd40238456 0xb60008031004f 0xc601c8605136d 0x249429880af05dd))) (q (q (w 0x184c0118ad50836 0x20340fe878b17da 0x1b7450b854a8047 0x2c941ac80230b3e) (w 0x200c3f4826915fa 0x1dbc3c4881718ce 0x340b680050e82 0xbf401086690062)) (q (w 0x17ac14282191416 0x22bc59540218002 0xe5c1dd83b30376 0x91c04c88f308da) (w 0x1ffc4158c0504d2 0x81c17e8219050a 0xc400283e703fa 0x18f42f58a0b0cd2)))) (q (q (q (w 0x3c02f8021000b 0x400c8027005a 0x201c245880c8043 0x4002805e8047) (w 0x8c013802d001e 0x1600680190042 0x19b433985e50d1d 0x3c18e8c02801f)) (q (w 0x3e002888f0002 0xc5c33985eb1701 0x160008005001e 0x3400280331775) (w 0xe4597812c801f 0x1b241038011001e 0x1400485ed0066 0x2182008c001001a))) (q (q (w 0x171c23684d1009e 0x167431783f907fa 0x440078039136e 0x17b410188df0cd2) (w 0x1400480330d92 0x1dca000c001001a 0x16017802b1652 0x168c34880a50099)) (q (w 0x3a4009400f8d56 0x29434d800f0da6 0x343af400f848e 0x145c0ff8bba8023) (w 0x2c3c38540138002 0x145c3394019806e 0x62010c31d0002 0x23b41348951000e)))))) (q (q (q (q (q (w 0x222c04d82391276 0x1e74442887d1056 0x150a003c4791232 0x1b2c2fb88ed0086) (w 0x1e64440882510ee 0x194c31c84eb09d2 0x290c0038ab30586 0x1432684791232)) (q (w 0x19fc33d8521140a 0x428b8013001a 0x2eec5b280210b92 0x48c16540059702) (w 0xe1c1c2855708c6 0x1f943e4855500ca 0x21f4415888b024e 0x213c3ce885d0eca))) (q (q (w 0x47457887b6800f 0x18e43cc86990f8a 0x2e145c4846300ca 0x280c23c84651232) (w 0x340038a59001a 0x2640738ac51702 0xb0400e82c304b6 0x1504586874704b2)) (q (w 0xc7c009867f0cf6 0xa1410482050b92 0x2eec0008517000a 0x23cc136846a800b) (w 0x21f2003c0010a2e 0xddc31c888517ce 0x1418e8541000e 0x433d851703fe)))) (q (q (q (w 0x4c2aa88768027 0x282c2e4800706ee 0x145c18e81ff0a82 0x1e5dd80050002) (w 0xddc23584a103f5 0x2214445887d0aaa 0x428b800d109e 0x1f14521896c8027)) (q (w 0x1eb407b87df1672 0x19fc31c8849104a 0xa142e480130982 0x1c28b831f0d92) (w 0x433d800d000a 0x1b2433d80131832 0x428b82850b92 0x2e04003831f000a))) (q (q (w 0x428b807c800b 0xcba002cbbb000a 0x92a003c2150106 0x29f2009c465122e) (w 0x1f2400386bf081e 0xddc1ca84610aea 0x5cc053812d0ac2 0x4ec1d0895516e6)) (q (w 0x1e743bf881704d2 0x2174093882b109e 0x1eea00cc5e70ffe 0x11842ba86a9000e) (w 0x1b742b08377072a 0x2bdc02d812d1366 0x233c05381730c7a 0x148423c8013048a))))) (q (q (q (q (w 0x2d741f382fd0bce 0x1fdc13480010a2e 0xf9c00c894f0022 0x23428b8b5d05fa) (w 0x1484002867f0cf6 0x64082800d0002 0x2d741f382fd0a42 0x19fc006808d0a2e)) (q (w 0x26da003c0050002 0x213c41e80118c66 0x145c4528b5d001a 0x4440240138002) (w 0x2294009875f16ba 0x18f400680010a2e 0x14003808d0026 0x433d808d1272))) (q (q (w 0xfd45fe4007800a 0x1aa42fb800f07e6 0x1edc23086c30d7e 0x91c0bd80a7014a) (w 0xbfc1348b730742 0x1e743b2877f102e 0x2174093882b109e 0x1aaa007c7ff10fa)) (q (w 0x7c4cf815709d6 0x1edc23c88ff15fa 0x1b0c4b88461014a 0x148432a83050b46) (w 0x1e243a0876f11da 0x203c3af880908f2 0xe1436184608023 0x44123855b014e)))) (q (q (q (w 0x2024407847911da 0x19543a0876f0f12 0x18f43af82690a42 0x19540078105129e) (w 0x1a9c1cb400f8a42 0x240447984a10a6e 0x2832008c0010a2e 0x9a404c824705fa)) (q (w 0x234262800f0022 0xa3c00680010cfe 0x44c000867f011a 0x2340038939011a) (w 0x1e000867b000a 0x1400385eb0509 0x24aa003c0010a2e 0x1e00380010a2e))) (q (q (w 0x223c601808d0009 0x160c5dd4005800e 0x1400680090066 0x187c5ef40018002) (w 0x46c08c8246800b 0x260008016800f 0x3628e80010a3d 0x6fc0de822702dd)) (q (w 0x21cc26c884e801f 0x2282008c4db10ce 0x1e12009c37b06fe 0x20f200bca2d132e) (w 0x43cf401986c2 0x11a4005401d8f26 0x214427088928017 0x860508066803f))))))) (q (q (q (q (q (q (w 0xd72011c1d5057d 0xff41f040278632 0x52015c5970b3a 0x614475402d80da) (w 0x218c3228884805f 0xc40008b8e8063 0x222c0008820806f 0x21d201cc88b1506)) (q (w 0x19dc4c3401f803e 0x5e4449403d863a 0x1060308014807f 0x52021c0f10029) (w 0x40754015810e 0x30040008a3a808b 0x10642d14047902e 0x12e13f8a668093))) (q (q (w 0x1a1c11684371299 0xe341b480c8809b 0xf601e8036809f 0xa52028c583006d) (w 0xf400080511476 0x14630d8032807b 0x14e2fc81db1431 0x14ac210812b0d71)) (q (w 0x1e7c3b487810a52 0x2745fc40598916 0x152c0a8805909fe 0x18e444388190b5a) (w 0x194444640598002 0x1f9c31c888700b2 0x21f202cc0011032 0x2cc446405b889a)))) (q (q (q (w 0x1460288a9880bf 0x144023406197e6 0x684011405197de 0x19630f87e68047) (w 0x105c23185070555 0xd424f83ab10be 0x1a9458380630f6a 0x1aac357845b0d22)) (q (w 0x56426b84e700de 0x9cc16a80c10bfa 0x12543cf87690f02 0x84c2d68b5b0852) (w 0xd5c1af88ff00ca 0x17c4d08355078a 0x224c41685ad12be 0x224443a888d073a))) (q (q (w 0x17e25d8892806b 0x1bc06084d708b5 0x187c3f38c5f0bfa 0x122c42889a9105a) (w 0x224c448887508e6 0xcc456782aa80c7 0x217c098884313ba 0x116c001849d0036)) (q (w 0x1bec037802906ca 0x1abc2fe86a50d8e 0x317c16a873f0b1a 0x139c272861f0fce) (w 0x1e0426b801f09c2 0x224c43a879f0ed2 0xe1aa882d107e 0x2bf402c83f917ad))))) (q (q (q (q (w 0xb0c16c861f10a2 0x194c5928b990fce 0x21a42a480030182 0x21d431e863b1032) (w 0x18c449882d1122 0xe446803500be 0xc3c53f83dd091d 0x5404f8b988037)) (q (w 0x2447f804f02a2 0x224447380e110fe 0x18f440c863b10d2 0x3a00ac03b093a) (w 0x23fc0048151013e 0x2a007c8910aa2 0x3c43f89c30aea 0x2641248173171e))) (q (q (w 0x149c4008bdf002a 0x125c3da803b0536 0x206431d88691122 0x21fa005c8930c7a) (w 0xd54022809f005e 0x18ec43481510a92 0x224c2d6863d1032 0x16b44488b8f0a96)) (q (w 0x2baa007c893111a 0x1bec1b282890a0e 0x1da43c086af00a6 0xe7421f83210f3e) (w 0x1243754015832a 0x2a440cc85f90a0e 0x1e042a4801507d6 0x152c0b081950642)))) (q (q (q (w 0x194a00ac79f0b5a 0x217a014c2dd09ce 0x57c3e5800f002a 0x16b43f380290a96) (w 0x1972007c893111a 0x1f9c0078ad10016 0xc44985ad10ea 0x14a005c61f111a)) (q (w 0xa447f899307da 0x20fc214861f0fce 0x21d43cf87690016 0xc44985ad0642) (w 0x1ec07e400b911a 0x18f402581e1088e 0x7c245865b0a96 0x224c2d6800b10a2))) (q (q (w 0x223443a879f0ed2 0xe00183211122 0x167c2d6804d1119 0x96c28580048017) (w 0xb02002c0511122 0x13dc22d861f15b6 0x152c2a4815106aa 0x12b427985510012)) (q (w 0x21fc2ba8264801f 0x74c1878221001e 0x2e6451e80510016 0x174573400b9532) (w 0xc02e8b11061e 0x2e6451e80510016 0x5ac3e5400b9532 0x2a6400d859f0016)))))) (q (q (q (q (q (w 0x5aa005ca3d1732 0x2e6451e801b0b3e 0x464065400f9532 0xe94118889f018e) (w 0x1a5c0298653083e 0x9e4359805709da 0x8d200ac63b0932 0xcf403782c3000a)) (q (w 0x12c414d813908b6 0x16110830f09e6 0x14b40da80ef1045 0x143da8015111a) (w 0xfb41aa861f0fce 0x1e043cf854b0a92 0x167c21f83210ed2 0x20fc02888910036))) (q (q (w 0x148400787cb0016 0x2a645cc830f03a6 0xba45084005947a 0x1400181b501de) (w 0x2e6451e80510036 0x74c06140039532 0xc50d8b99147a 0x72001c051147a)) (q (w 0x163ce863b0c6e 0x2e0238a3b1269 0x3e3c086370efd 0x7a200ac63b0efd) (w 0x1dd200dc1a103aa 0x3e0078001002a 0x18ec3f980010895 0x762ef824e802b)))) (q (q (q (w 0x1600780050025 0x122400080110315 0x20f401e8873109e 0x15c414a400f8c36) (w 0x8040154011801e 0x179c2b0855f071e 0x3c00880370002 0xcaa007c061052a)) (q (w 0xc2003c305000e 0x4632088690bd6 0x2a009c64110d1 0xc2009c013063a) (w 0x219c31e880b0be2 0x2242008c0130022 0x18ec007401380a2 0x10241fd8598801f))) (q (q (w 0x3e0078010803f 0x3a008c61b0066 0x440238ac30002 0x2fcc187835c801f) (w 0xd745f940118002 0xe4c57440298002 0x167c60b402b86ee 0xd54202854900aa)) (q (w 0x2fcc449802b145a 0x74445800107be 0xf7c0008bf301de 0xbe10582bc8057) (w 0x74c53f859d0882 0xf7c0008bf30056 0x7340fa802e8057 0xbe0068b83167a))))) (q (q (q (q (w 0xbc3c28b830019 0xac47b800117e6 0x28b41b48648801b 0x2664230883d06ee) (w 0x222c42e8873173a 0xbe0078001111e 0x6400b812110f9 0x13cc427844506aa)) (q (w 0xf7c26b802f1706 0x7400684c90056 0x2fcc1ef800d01de 0x424508400d8002) (w 0x2d8a00ccbf3022a 0x45f98019036a 0x1554002883c8033 0x240ac8021000e))) (q (q (w 0xb44119887d00b6 0x9a401287e505ea 0x1104257820703fa 0x7c16087ff0586) (w 0x1d940e980271422 0x400c8bf3111e 0x44415800d0082 0x7540114005801e)) (q (w 0x160008bf3000a 0x2fcc00281151421 0x132c47040058002 0x45f980050086) (w 0xd5400b4005801a 0x122c42740078a92 0x223c5c18ac710e6 0x82c1ae4009801e)))) (q (q (q (w 0x1f92006c00117e6 0x2645d440179292 0x2f1c5964019805a 0x5d200ec00117e6) (w 0x6400ec01d02a2 0x401f87ff002e 0x20ac3f2888f0586 0xc645964017801e)) (q (w 0x40138bf28033 0x2fcc0138016803f 0x2400240178002 0xbb41ee801b18fa) (w 0x2fcc00b82eb095e 0x160008011001a 0x14134801f0ffd 0x3c44780111056))) (q (q (w 0x6c1218c7c800b 0x2625782ed07ba 0x165a001c0010005 0x2ea2007c1cd03ea) (w 0x2640e982c105fa 0x3c02a8111005a 0x18dc3f3882d002a 0xc07280270002)) (q (w 0x2fcc00680050c6e 0x7400a400f8002 0xb0c3f3800f0032 0x2fcc00286370026) (w 0x18dc00180090002 0x340008bf3000a 0xe0008bf31422 0xf7c5f9820b1741)))))))) (q (q (q (w 0xe01480010006 0x242c0e9817110f9 0x15241aa835306ee 0x2cf42cf81b50072) (w 0xc1ef80ef0c6e 0x22aa002c00117e6 0x1c02a8555080e 0x21fc2e4859f07be)) (q (w 0x2cf40e981710b3a 0x2fcc00183df01de 0x2942002c001000a 0x1e32c805503ee) (w 0x3bc003859f0451 0x45f980050086 0x14643a140078006 0x10c0ea80070b3a))) (w 0x45f98003000a 0x2c30a8a988003 0x370002 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h50 h52 h58 h59 h61 h64 h79 h87 h114 h122 h123 h126 h188
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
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
  have u72 := (R u87 (R u71 Z302 71) 87)
  have u67 := (R u87 (R u71 Z309 71) 87)
  have u103 := (R u87 (R u71 Z313 71) 87)
  have u23 := (R u87 Z1110 87)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4076,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u87 (R u71 Z1148 71) 87),(R u70 Z1946 70),Z2892⟩,⟨⟨Z442,Z4158,Z442,Z442⟩,Z1395,Z2230,Z3307⟩,⟨(R u6 Z653 6),Z1537,Z2383,Z3642⟩,⟨(R u87 Z925 87),Z1754,(R Z2695 u114 114),Z3977⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4093,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u87 Z1194 87),Z2019,(R (R u122 (R Z2998 u114 114) 122) u126 126)⟩,⟨Z484,Z1421,Z2254,Z3351⟩,⟨(R u7 Z704 7),Z1587,Z2435,Z3816⟩,⟨(R (R Z975 u52 52) u148 148),Z1801,(R u50 Z2754 50),Z4016⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),Z4113,(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,Z1322,Z2132,(R u61 (R u57 Z3117 57) 61)⟩,⟨Z534,(R (R Z1480 u89 89) u125 125),Z2273,Z3390⟩,⟨(R (R Z790 u72 72) u79 79),Z1637,Z2485,Z3911⟩,⟨Z1003,Z1839,(R (R Z2800 u114 114) u126 126),Z4038⟩⟩,⟨⟨⟨Z368,Z4132,Z368,Z368⟩,Z1378,(R (R (R Z2191 u41 41) u59 59) u171 171),Z3245⟩,⟨Z577,Z1505,Z2341,Z3501⟩,⟨(R u50 Z863 50),(R u50 Z1707 50),(R (R Z2642 u113 113) u123 123),Z3933⟩,⟨(R u6 Z1074 6),(R (R Z1900 u69 69) u103 103),Z2837,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4080,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u87 (R u71 Z1155 71) 87),(R u70 Z1951 70),Z2900⟩,⟨⟨Z453,Z4162,Z453,Z453⟩,Z1405,Z2234,(R Z3312 u126 126)⟩,⟨(R u70 Z668 70),Z1544,Z2390,Z3670⟩,⟨(R u87 Z931 87),Z1768,(R u61 Z2702 61),Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4099,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1202,Z2028,(R u122 Z3091 122)⟩,⟨Z495,Z1425,Z2258,Z3359⟩,⟨Z746,(R (R Z1609 u64 64) u160 160),(R (R Z2456 u64 64) u176 176),Z3825⟩,⟨Z981,(R (R Z1823 u52 52) u164 164),(R u50 Z2759 50),Z4022⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4118,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R (R Z2141 u41 41) u58 58) u170 170),(R u61 (R u57 Z3124 57) 61)⟩,⟨(R Z552 u140 140),Z1485,Z2306,Z3417⟩,⟨(R u65 Z821 65),(R u1 Z1647 1),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3917⟩,⟨(R u87 Z1034 87),Z1844,Z2806,(R Z4046 u126 126)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4139,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1382,Z2214,(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z602 u5 5),Z1510,Z2346,Z3524⟩,⟨Z882,Z1721,(R (R Z2646 u113 113) u123 123),Z3937⟩,⟨(R u70 Z1091 70),(R u6 Z1915 6),(R u87 Z2845 87),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4085,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1174,(R u7 Z1968 7),Z2907⟩,⟨⟨Z463,Z4166,Z463,Z463⟩,Z1409,Z2238,Z3317⟩,⟨(R u70 Z676 70),Z1564,Z2406,Z3743⟩,⟨(R u87 Z942 87),Z1780,Z2729,Z3995⟩⟩,⟨⟨⟨Z141,Z4103,Z141,Z141⟩,Z1286,Z2048,Z3096⟩,⟨Z510,(R u61 Z1437 61),Z2262,Z3376⟩,⟨Z758,(R (R Z1613 u64 64) u160 160),(R (R Z2461 u64 64) u176 176),Z3871⟩,⟨Z993,Z1829,(R u50 Z2766 50),Z4029⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4122,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1370 u89 89) u123 123),(R u122 Z2157 122),(R u61 Z3168 61)⟩,⟨Z559,Z1492,(R (R Z2325 u105 105) u125 125),Z3443⟩,⟨Z845,(R u65 Z1679 65),Z2594,Z3922⟩,⟨(R u87 Z1043 87),Z1849,Z2812,Z4050⟩⟩,⟨⟨⟨Z424,Z4144,Z424,Z424⟩,Z1387,(R (R Z2222 u105 105) u123 123),(R Z3262 u123 123)⟩,⟨Z625,Z1519,Z2354,Z3551⟩,⟨(R Z897 u114 114),(R Z1743 u114 114),Z2681,Z3957⟩,⟨(R u70 Z1100 70),(R u6 Z1923 6),Z2863,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4089,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1186 u23 23),(R u7 Z1978 7),Z2911⟩,⟨Z474,Z1415,Z2243,Z3321⟩,⟨(R u7 Z691 7),(R u87 Z1571 87),Z2414,Z3752⟩,⟨Z954,(R (R Z1797 u67 67) u103 103),(R Z2750 u125 125),Z4005⟩⟩,⟨⟨⟨Z164,Z4109,Z164,Z164⟩,(R (R Z1295 u58 58) u154 154),(R (R Z2059 u72 72) u103 103),(R u61 (R u57 Z3110 57) 61)⟩,⟨(R (R Z525 u67 67) u79 79),(R (R Z1476 u89 89) u125 125),Z2268,Z3384⟩,⟨Z784,Z1629,Z2478,Z3906⟩,⟨Z999,Z1833,(R u50 Z2771 50),Z4033⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4128,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1374 u89 89) u123 123),(R u122 Z2163 122),(R u61 Z3226 61)⟩,⟨Z570,Z1497,Z2330,Z3491⟩,⟨(R u50 Z854 50),Z1698,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3929⟩,⟨(R u6 Z1060 6),(R Z1876 u5 5),(R Z2830 u23 23),Z4054⟩⟩,⟨⟨⟨Z433,Z4154,Z433,Z433⟩,Z1391,Z2226,Z3297⟩,⟨(R u6 Z644 6),(R Z1532 u126 126),Z2360,Z3632⟩,⟨Z907,Z1748,Z2691,Z3969⟩,⟨(R u87 (R u71 Z1139 71) 87),(R u70 Z1938 70),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4077,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u87 (R u71 Z1150 71) 87),(R u70 Z1947 70),Z2894⟩,⟨⟨Z443,Z4159,Z443,Z443⟩,Z1402,Z2231,Z3308⟩,⟨(R u70 Z661 70),Z1538,Z2387,Z3645⟩,⟨Z926,Z1757,(R Z2697 u114 114),Z3979⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4096,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u87 Z1196 87),Z2022,Z3052⟩,⟨Z487,Z1422,Z2255,Z3352⟩,⟨(R u7 Z706 7),Z1589,Z2437,Z3817⟩,⟨(R (R Z976 u52 52) u148 148),Z1803,Z2755,Z4017⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4114,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1339,Z2135,(R u61 (R u57 Z3118 57) 61)⟩,⟨Z540,Z1481,Z2274,Z3412⟩,⟨Z792,Z1638,Z2486,Z3912⟩,⟨(R (R Z1025 u5 5) u23 23),Z1841,(R (R Z2801 u114 114) u126 126),Z4040⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4135,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1379,(R (R (R Z2193 u41 41) u59 59) u171 171),Z3246⟩,⟨Z578,Z1506,Z2342,Z3505⟩,⟨Z866,(R u50 Z1710 50),(R Z2643 u113 113),Z3934⟩,⟨(R u6 Z1076 6),(R (R Z1901 u69 69) u103 103),(R u87 Z2839 87),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4081,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u87 (R u71 Z1156 71) 87),Z1952,Z2902⟩,⟨⟨Z454,(R Z4163 u126 126),Z454,Z454⟩,Z1406,Z2235,(R Z3313 u126 126)⟩,⟨(R u70 Z670 70),(R Z1558 u23 23),Z2392,Z3689⟩,⟨Z933,Z1769,Z2703,Z3989⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4100 u126 126),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1204,Z2033,(R u122 Z3093 122)⟩,⟨Z496,Z1426,Z2259,Z3372⟩,⟨Z749,(R (R Z1610 u64 64) u160 160),(R (R Z2458 u64 64) u176 176),Z3854⟩,⟨Z986,(R (R Z1824 u52 52) u164 164),(R u50 Z2760 50),Z4024⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4119,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1347 u59 59) u155 155),(R (R (R Z2142 u41 41) u58 58) u170 170),(R u61 Z3129 61)⟩,⟨(R Z553 u140 140),Z1486,Z2311,Z3424⟩,⟨(R u65 Z824 65),(R (R (R Z1661 u41 41) u49 49) u161 161),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3918⟩,⟨Z1037,Z1846,Z2807,Z4047⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4141,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1384,(R (R Z2217 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z604 u5 5),Z1512,Z2348,Z3545⟩,⟨(R Z894 u114 114),Z1724,Z2678,Z3938⟩,⟨(R u70 Z1093 70),(R u6 Z1918 6),(R u87 Z2847 87),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4086,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1178,(R u7 Z1971 7),Z2908⟩,⟨⟨Z468,(R Z4167 u126 126),Z468,Z468⟩,Z1410,Z2239,Z3318⟩,⟨(R u70 Z677 70),(R u87 Z1565 87),Z2408,Z3746⟩,⟨(R Z948 u67 67),Z1786,Z2736,Z3997⟩⟩,⟨⟨⟨Z161,Z4105,Z161,Z161⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z2049,Z3098⟩,⟨Z516,(R (R Z1449 u25 25) u157 157),Z2264,Z3378⟩,⟨Z760,Z1617,Z2468,Z3897⟩,⟨Z994,Z1830,Z2767,(R Z4030 u126 126)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4124,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1371 u89 89) u123 123),(R u122 Z2159 122),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z560,Z1493,(R (R Z2327 u105 105) u125 125),Z3446⟩,⟨Z847,(R (R Z1687 u105 105) u113 113),Z2613,Z3924⟩,⟨(R u87 Z1045 87),Z1850,Z2814,Z4051⟩⟩,⟨⟨⟨Z425,(R Z4145 u126 126),Z425,Z425⟩,Z1388,Z2223,(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z627 u69 69) u79 79),(R Z1529 u126 126),Z2356,Z3602⟩,⟨Z898,(R Z1744 u114 114),Z2682,Z3959⟩,⟨(R u70 Z1102 70),(R u6 Z1924 6),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4090,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u87 Z1190 87),Z2011,(R u122 (R u121 Z2975 121) 122)⟩,⟨Z477,Z1418,Z2250,Z3323⟩,⟨(R u7 Z694 7),Z1573,Z2420,Z3756⟩,⟨Z957,(R (R Z1798 u67 67) u103 103),(R (R Z2751 u113 113) u125 125),Z4009⟩⟩,⟨⟨⟨Z187,Z4110,Z187,Z187⟩,(R u122 Z1308 122),(R (R Z2061 u72 72) u103 103),(R u61 (R u57 Z3111 57) 61)⟩,⟨(R (R Z526 u67 67) u79 79),(R (R Z1477 u89 89) u125 125),Z2269,Z3385⟩,⟨(R (R Z786 u72 72) u79 79),Z1633,Z2482,Z3907⟩,⟨Z1000,Z1834,Z2777,Z4034⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4129,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1375,(R Z2165 u105 105),(R u61 Z3227 61)⟩,⟨Z574,Z1499,Z2332,Z3496⟩,⟨Z856,(R u50 Z1701 50),Z2627,Z3930⟩,⟨(R u6 Z1069 6),Z1883,Z2833,Z4055⟩⟩,⟨⟨⟨Z434,Z4155,Z434,Z434⟩,Z1392,Z2227,Z3298⟩,⟨(R u6 Z648 6),(R Z1533 u126 126),Z2362,Z3635⟩,⟨Z913,Z1749,Z2692,Z3971⟩,⟨(R u87 (R u71 Z1142 71) 87),(R u70 Z1940 70),Z2886,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4078,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u87 (R u71 Z1152 71) 87),(R u70 Z1949 70),Z2896⟩,⟨⟨Z450,(R Z4160 u126 126),Z450,Z450⟩,Z1403,Z2232,Z3309⟩,⟨(R u70 Z664 70),Z1540,Z2388,Z3661⟩,⟨Z928,Z1760,(R Z2699 u114 114),Z3983⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4097,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u87 Z1198 87),Z2023,(R u122 Z3089 122)⟩,⟨Z490,Z1423,Z2256,Z3353⟩,⟨Z739,Z1590,Z2439,Z3823⟩,⟨(R (R Z977 u52 52) u148 148),Z1812,Z2756,Z4018⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4115,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R (R Z2138 u41 41) u58 58) u170 170),(R u61 (R u57 Z3122 57) 61)⟩,⟨(R Z550 u140 140),Z1482,Z2276,Z3413⟩,⟨(R u1 Z795 1),Z1639,Z2487,Z3914⟩,⟨(R (R Z1028 u5 5) u23 23),Z1842,(R (R Z2804 u114 114) u126 126),Z4043⟩⟩,⟨⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z4136,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,Z1380,(R (R (R Z2194 u41 41) u59 59) u171 171),Z3247⟩,⟨Z579,Z1508,Z2343,Z3517⟩,⟨Z872,Z1715,(R (R Z2644 u113 113) u123 123),(R Z3935 u126 126)⟩,⟨(R u6 Z1077 6),Z1905,(R u87 Z2841 87),(R Z4061 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4082,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u87 Z1158 87),(R u7 Z1965 7),Z2903⟩,⟨⟨Z459,Z4164,Z459,Z459⟩,Z1407,Z2236,(R Z3314 u126 126)⟩,⟨(R u70 Z673 70),Z1561,Z2399,Z3690⟩,⟨(R u87 Z935 87),Z1774,(R u61 Z2715 61),Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4101,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1207,Z2034,(R u122 Z3094 122)⟩,⟨Z503,Z1427,Z2260,Z3373⟩,⟨Z751,(R (R Z1611 u64 64) u160 160),(R (R Z2459 u64 64) u176 176),Z3866⟩,⟨Z987,(R (R Z1825 u52 52) u164 164),(R u50 Z2764 50),Z4027⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4120,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1354,(R (R Z2143 u58 58) u170 170),(R u61 Z3166 61)⟩,⟨Z556,Z1487,Z2317,Z3427⟩,⟨(R u65 Z830 65),(R u65 Z1670 65),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3919⟩,⟨Z1039,Z1847,Z2809,Z4048⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4142,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1385,(R (R Z2219 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨Z613,Z1513,Z2351,Z3546⟩,⟨(R Z895 u114 114),Z1730,Z2679,Z3947⟩,⟨(R u70 Z1097 70),(R u6 Z1920 6),(R u87 Z2850 87),Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4087,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1181,(R u7 Z1976 7),Z2909⟩,⟨Z469,Z1411,Z2240,Z3319⟩,⟨(R u70 Z679 70),Z1567,Z2409,Z3749⟩,⟨Z951,(R (R Z1794 u67 67) u103 103),(R (R Z2747 u113 113) u125 125),Z3999⟩⟩,⟨⟨⟨Z162,Z4107,Z162,Z162⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),Z2051,(R Z3103 u123 123)⟩,⟨(R (R Z521 u67 67) u79 79),Z1462,Z2266,Z3380⟩,⟨Z761,Z1626,Z2470,Z3901⟩,⟨Z995,Z1831,Z2768,Z4031⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u72 72),Z4126,(R (R u70 (R Z280 u69 69) 70) u72 72),(R (R u70 (R Z280 u69 69) 70) u72 72)⟩,(R (R Z1372 u89 89) u123 123),(R u122 Z2160 122),Z3211⟩,⟨Z563,Z1494,(R (R Z2328 u105 105) u125 125),Z3472⟩,⟨(R u50 Z849 50),Z1693,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3927⟩,⟨Z1048,Z1851,Z2818,Z4052⟩⟩,⟨⟨⟨Z428,Z4146,Z428,Z428⟩,Z1389,Z2224,Z3295⟩,⟨(R (R Z628 u69 69) u79 79),(R Z1530 u126 126),Z2357,Z3610⟩,⟨Z900,(R Z1745 u114 114),Z2683,Z3961⟩,⟨(R u70 Z1103 70),(R u6 Z1925 6),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4091,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u87 Z1191 87),Z2016,(R u122 (R u121 Z2976 121) 122)⟩,⟨Z478,Z1419,Z2251,Z3327⟩,⟨(R u7 Z695 7),(R u87 Z1575 87),(R (R Z2430 u79 79) u103 103),Z3757⟩,⟨Z963,Z1799,(R (R Z2752 u113 113) u125 125),(R Z4011 u126 126)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),(R Z4111 u126 126),(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,(R u122 Z1314 122),(R (R Z2062 u72 72) u103 103),(R u61 (R u57 Z3112 57) 61)⟩,⟨Z528,(R Z1478 u125 125),Z2270,Z3386⟩,⟨(R (R Z787 u72 72) u79 79),Z1634,Z2483,Z3908⟩,⟨Z1001,Z1837,Z2782,Z4035⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4130 u126 126),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1376,Z2170,Z3231⟩,⟨Z575,Z1500,Z2335,Z3498⟩,⟨(R u50 Z858 50),Z1704,Z2630,Z3931⟩,⟨(R u6 Z1071 6),Z1886,Z2834,Z4057⟩⟩,⟨⟨⟨Z437,(R Z4156 u126 126),Z437,Z437⟩,Z1393,Z2228,Z3299⟩,⟨(R u6 Z650 6),Z1534,(R Z2381 u126 126),Z3639⟩,⟨(R Z919 u23 23),Z1751,Z2693,Z3973⟩,⟨(R u87 (R u71 Z1144 71) 87),(R u70 Z1941 70),Z2890,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4079,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u87 (R u71 Z1153 71) 87),(R u70 Z1950 70),Z2897⟩,⟨⟨Z451,Z4161,Z451,Z451⟩,Z1404,Z2233,Z3310⟩,⟨(R u70 Z667 70),Z1541,Z2389,Z3663⟩,⟨(R u87 Z929 87),Z1763,Z2700,Z3985⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4098,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1200,Z2025,(R u122 Z3090 122)⟩,⟨Z493,Z1424,Z2257,Z3355⟩,⟨Z745,Z1595,Z2450,Z3824⟩,⟨Z978,(R (R Z1820 u52 52) u164 164),(R u50 Z2758 50),Z4021⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4117,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R (R Z2140 u41 41) u58 58) u170 170),(R u61 (R u57 Z3123 57) 61)⟩,⟨(R Z551 u140 140),Z1483,Z2304,Z3415⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),(R u1 Z1644 1),(R u50 Z2560 50),Z3916⟩,⟨(R u87 Z1032 87),Z1843,(R (R Z2805 u114 114) u126 126),Z4044⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z4138 u126 126),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1381,(R (R Z2195 u59 59) u171 171),Z3257⟩,⟨Z580,Z1509,Z2345,Z3519⟩,⟨Z873,Z1720,(R Z2645 u123 123),(R Z3936 u126 126)⟩,⟨(R u70 Z1089 70),(R u6 Z1912 6),Z2843,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1163,(R u7 Z1967 7),Z2906⟩,⟨⟨Z460,(R Z4165 u126 126),Z460,Z460⟩,Z1408,Z2237,(R Z3316 u126 126)⟩,⟨(R u70 Z674 70),(R u87 Z1562 87),Z2401,Z3696⟩,⟨(R u87 Z937 87),Z1775,(R (R Z2723 u49 49) u181 181),Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4102,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1269,Z2035,Z3095⟩,⟨Z504,Z1428,Z2261,Z3375⟩,⟨Z755,(R (R Z1612 u64 64) u160 160),(R (R Z2460 u64 64) u176 176),Z3868⟩,⟨Z992,Z1828,(R u50 Z2765 50),Z4028⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4121 u126 126),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1365,(R u122 Z2155 122),(R u61 Z3167 61)⟩,⟨Z558,Z1488,(R (R Z2323 u105 105) u125 125),Z3441⟩,⟨(R (R Z840 u89 89) u113 113),(R u65 Z1673 65),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3920⟩,⟨(R u87 Z1041 87),Z1848,Z2811,Z4049⟩⟩,⟨⟨⟨Z421,Z4143,Z421,Z421⟩,Z1386,(R (R Z2220 u105 105) u123 123),(R Z3261 u125 125)⟩,⟨Z616,Z1518,Z2353,Z3550⟩,⟨(R Z896 u114 114),(R Z1742 u114 114),Z2680,Z3951⟩,⟨(R u70 Z1099 70),(R u6 Z1921 6),Z2859,Z4066⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4088 u126 126),Z35,Z35⟩,(R Z1184 u23 23),(R u7 Z1977 7),Z2910⟩,⟨Z472,Z1412,Z2242,Z3320⟩,⟨Z682,(R u87 Z1569 87),Z2411,Z3750⟩,⟨Z952,(R (R Z1795 u67 67) u103 103),(R (R Z2748 u113 113) u125 125),Z4003⟩⟩,⟨⟨⟨Z163,Z4108,Z163,Z163⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z2054,(R u61 (R u57 Z3106 57) 61)⟩,⟨(R (R Z522 u67 67) u79 79),Z1468,Z2267,Z3382⟩,⟨Z781,Z1628,Z2473,Z3904⟩,⟨Z998,Z1832,(R u50 Z2770 50),Z4032⟩⟩,⟨⟨⟨(R (R u7 (R Z298 u5 5) 7) u23 23),Z4127,(R (R u7 (R Z298 u5 5) 7) u23 23),(R (R u7 (R Z298 u5 5) 7) u23 23)⟩,(R Z1373 u123 123),Z2161,(R u61 Z3225 61)⟩,⟨Z565,Z1496,Z2329,Z3489⟩,⟨(R u50 Z852 50),(R u50 Z1696 50),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3928⟩,⟨Z1057,(R Z1874 u5 5),Z2823,Z4053⟩⟩,⟨⟨⟨Z431,Z4153,Z431,Z431⟩,Z1390,Z2225,Z3296⟩,⟨Z633,(R Z1531 u126 126),Z2359,Z3613⟩,⟨Z902,Z1746,Z2690,Z3967⟩,⟨Z1105,(R u70 Z1935 70),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4092,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u87 Z1193 87),Z2017,(R u122 (R u121 Z2982 121) 122)⟩,⟨Z481,Z1420,Z2253,Z3328⟩,⟨(R u7 Z703 7),(R u87 Z1578 87),(R (R Z2433 u79 79) u103 103),Z3810⟩,⟨(R (R Z973 u52 52) u148 148),Z1800,Z2753,Z4013⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4112,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,(R Z1316 u89 89),Z2117,(R u61 (R u57 Z3116 57) 61)⟩,⟨Z529,(R (R Z1479 u89 89) u125 125),Z2272,Z3388⟩,⟨(R (R Z789 u72 72) u79 79),Z1635,Z2484,Z3910⟩,⟨Z1002,Z1838,Z2783,Z4037⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4131,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1377,Z2188,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z576,Z1502,Z2340,Z3500⟩,⟨(R u50 Z860 50),(R u50 Z1705 50),(R (R Z2641 u113 113) u123 123),Z3932⟩,⟨(R u6 Z1073 6),Z1895,(R u87 Z2836 87),Z4058⟩⟩,⟨⟨⟨Z440,Z4157,Z440,Z440⟩,Z1394,Z2229,Z3300⟩,⟨(R u6 Z651 6),Z1535,Z2382,Z3641⟩,⟨(R Z921 u23 23),Z1752,(R Z2694 u114 114),(R Z3975 u126 126)⟩,⟨(R u87 (R u71 Z1146 71) 87),(R u70 Z1944 70),Z2891,(R Z4075 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
