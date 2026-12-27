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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 126457259802696) (lf 286739) (lf 286739)) (lf 15906218149) (lf 8707854109071898132676) (lf 9445818464106941382832)) (node (lf 46731190542357) (lf 66524816023593) (lf 53332287332377) (lf 3178761)) (node (lf 4093878293) (lf 35738356211759) (lf 69825364418639) (lf 3178861)) (node (lf 56628003266595) (lf 47834057990211) (lf 131407546245323) (lf 10201563160))) (node (node (node (lf 1122437) (lf 128657222615126) (lf 1122437) (lf 1122437)) (lf 91882494582086001678942224) (lf 101553901283135817486237712) (lf 1040509)) (node (lf 47832447000599) (lf 101716973658265) (lf 123709622493385) (lf 3326223)) (node (lf 1269911) (lf 35738356260913) (lf 53332555800657) (lf 12483338298)) (node (lf 26940786663433) (lf 48933166964805) (lf 7584194605) (lf 116560312827956))) (node (node (node (lf 109962438189188) (lf 15033401440) (lf 109962438189188) (lf 109962438189188)) (lf 12148056213) (lf 14832836821) (lf 8523735103)) (node (lf 48930482233367) (lf 855787295844155546) (lf 122610245001371) (lf 3227943)) (node (lf 106113677893785) (lf 9445602264933595545760) (lf 557092) (lf 17046683653)) (node (lf 128105521225897) (lf 8560262142083443769540) (lf 61030076833871) (lf 126456051843126))) (node (node (lf 663569) (lf 35737953558581) (lf 118761685827734) (lf 141304358904001)) (node (lf 7969822190145161576584) (lf 95509714830349899919622172) (lf 68725987057693) (lf 3211591)) (node (lf 3020234789) (lf 5704851525) (lf 132506789404841) (lf 14362001425)) (node (lf 102266125508770) (lf 5436448837) (lf 62129856716849) (lf 139650460008506)))) (node (node (node (node (lf 1204357) (lf 139651399532616) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 6375989319) (lf 1745077)) (node (lf 83418980732527781374738436) (lf 101717107974313) (lf 66526963769417) (lf 3326217)) (node (lf 10537361557) (lf 11732696719070832541742) (lf 140202833862875) (lf 3309935)) (node (lf 88859811084653856798556166) (lf 98530627489893313900199942) (lf 130857723322538) (lf 102265856147496))) (node (node (node (lf 73735) (lf 139652339056726) (lf 73735) (lf 73735)) (lf 132504104607913) (lf 132506252353737) (lf 1040491)) (node (lf 100615582834835) (lf 136902151184537) (lf 136904298930377) (lf 3277077)) (node (lf 1826967) (lf 292768064666468384) (lf 436900846807679008) (lf 14228168788)) (node (lf 252227970163589128) (lf 396356904081195016) (lf 8389500973) (lf 126455917625396))) (node (node (node (lf 1286277) (lf 15436054630) (lf 1286277) (lf 1286277)) (lf 34088619008038) (lf 14832803989) (lf 141304358887647)) (node (lf 3246879176145877778440) (lf 35738222026805) (lf 120960977551514) (lf 3211569)) (node (lf 1335331) (lf 4765294659) (lf 7382818886) (lf 14362001415)) (node (lf 8560118009301034123428) (lf 8560262142083443769480) (lf 110621361578709332567834670) (lf 139650191573046))) (node (node (lf 14295127719955) (lf 35737953558569) (lf 53332287348821) (lf 141303956119745)) (node (lf 1270064574820999186) (lf 103916399665325) (lf 105181121531399715726917660) (lf 3195211)) (node (lf 95119098552483) (lf 117111478853827) (lf 136905372803273) (lf 15704342545)) (node (lf 3288703013) (lf 7315497029) (lf 62129655382064) (lf 119859653066816)))) (node (node (node (node (lf 1597587) (lf 126458065109076) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 1712209) (lf 17249018073)) (node (lf 117110136316053) (lf 106115288719513) (lf 119311441764553) (lf 3260685)) (node (lf 14832378013) (lf 12953575607) (lf 140202699612375) (lf 3219847)) (node (lf 127005875298467) (lf 127007083520195) (lf 7584194667) (lf 128654135607336))) (node (node (node (lf 1122313) (lf 131956025983066) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 1744981) (lf 876603)) (node (lf 118209782161559) (lf 9150449853405433495704) (lf 9150593986187843240136) (lf 3195163)) (node (lf 35736342732825) (lf 141300197744829) (lf 9445746397716005191888) (lf 15033475168)) (node (lf 128104984289447) (lf 128107132035271) (lf 131957301805228) (lf 139650057355316))) (node (node (node (lf 1679517) (lf 15704490090) (lf 1679517) (lf 1679517)) (lf 105015777091735) (lf 52232641372183) (lf 140754603065534)) (node (lf 119307817394327) (lf 35738221977645) (lf 53332555817037) (lf 3211583)) (node (lf 11476967587) (lf 13624729795) (lf 130857454854342) (lf 17046683655)) (node (lf 8560118009301034107016) (lf 120410282221763) (lf 140203907735787) (lf 117660227125306))) (node (node (lf 84672462880915) (lf 66524279136281) (lf 53332287348809) (lf 1157561459784024256)) (node (lf 120409073885339) (lf 864795044787683500) (lf 121510733455565) (lf 3342673)) (node (lf 810742502000967812) (lf 954873085387358340) (lf 1117024664621465800) (lf 98966247473176)) (node (lf 7315365933) (lf 14832738507) (lf 141303419363537) (lf 131954281152576)))) (node (node (node (node (lf 73733) (lf 14228095060) (lf 73733) (lf 73733)) (lf 35737416605737) (lf 62127843418185) (lf 141303956185305)) (node (lf 7822230220957885309060) (lf 136901614297241) (lf 123709622509721) (lf 3211535)) (node (lf 1319067) (lf 140200551866551) (lf 1843297) (lf 11275378728)) (node (lf 126456052375714) (lf 126457260597442) (lf 7315742797) (lf 100067638165556))) (node (node (node (lf 79791760605864921497911300) (lf 126458870415456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 32989107363860) (lf 50583441154068) (lf 8389369917)) (node (lf 963870386017198226) (lf 279256166205571098) (lf 1794139) (lf 3195173)) (node (lf 10625756950164750401552) (lf 141300197695665) (lf 9445746397715736690848) (lf 16107217008)) (node (lf 128104984289445) (lf 128107132035269) (lf 69826572574823) (lf 116560447045686))) (node (node (node (lf 1216014783430656006) (lf 139654083887216) (lf 1216014783430656006) (lf 1216014783430656006)) (lf 101167352037526) (lf 423386749323493398) (lf 141304358969585)) (node (lf 6789122479188201341064) (lf 68723839311901) (lf 53332555767885) (lf 3178821)) (node (lf 2751766563) (lf 46734412128323) (lf 1071984270166769830) (lf 12482723857)) (node (lf 102815948431523) (lf 119860459299010) (lf 139654084813030) (lf 128655343566906))) (node (node (lf 29139004465171) (lf 31339638497305) (lf 48934106505241) (lf 3219847)) (node (lf 120409073868947) (lf 1564735) (lf 53332690034775) (lf 3162463)) (node (lf 56627600613411) (lf 47833655337027) (lf 7449976939) (lf 116558433779736)) (node (lf 15906218155) (lf 15906513101) (lf 141303419314353) (lf 116561655005256))))) (node (node (node (node (node (lf 548883) (lf 128656283091016) (lf 548883) (lf 548883)) (lf 15906349229) (lf 5436465223) (lf 9445818463007429755056)) (node (lf 46732801155093) (lf 66524816023577) (lf 66526426865737) (lf 3211529)) (node (lf 6241361941) (lf 69823350956087) (lf 12913288357932669026382) (lf 3309933)) (node (lf 56628540137507) (lf 56630151012419) (lf 131407546245291) (lf 139648178307096))) (node (node (node (lf 1220741) (lf 131955757547606) (lf 1220741) (lf 1220741)) (lf 106114751766697) (lf 101553901350691461298487312) (lf 1024107)) (node (lf 47832446984211) (lf 136901614280857) (lf 136904298930389) (lf 3178773)) (node (lf 1564827) (lf 35738356260897) (lf 53332555735073) (lf 12885991488)) (node (lf 26940786647049) (lf 48933703852103) (lf 68727060930637) (lf 117659824472116))) (node (node (node (lf 368669) (lf 139653010145376) (lf 368669) (lf 368669)) (lf 846777897163456660) (lf 14564368581) (lf 8523604031)) (node (lf 48930482233365) (lf 103366643761306) (lf 122060556427466) (lf 3309863)) (node (lf 123708011454621) (lf 9445602264933327044768) (lf 7248314404) (lf 17046741118)) (node (lf 128104984289417) (lf 7969930299079227113608) (lf 61030076833839) (lf 128655075131446))) (node (node (lf 1204243) (lf 31339772813353) (lf 999917878962077846) (lf 141304358772929)) (node (lf 7969822190145161560200) (lf 106115557187765) (lf 68725718556749) (lf 3227975)) (node (lf 3557105701) (lf 5704884293) (lf 136904835915977) (lf 14630469649)) (node (lf 128654404575394) (lf 6241787981) (lf 62129789829200) (lf 109964048269376)))) (node (node (node (node (lf 1335429) (lf 117661971955796) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 7449731143) (lf 16644735156)) (node (lf 99516071190675) (lf 101717107974297) (lf 66526963769369) (lf 3178765)) (node (lf 12684861595) (lf 106115691405495) (lf 15101321435) (lf 3342703)) (node (lf 100616656707747) (lf 98531217785703672605851654) (lf 129758144315562) (lf 105564391079976))) (node (node (node (lf 188423) (lf 123159932829786) (lf 188423) (lf 188423)) (lf 105564995944616) (lf 123159329734856) (lf 1040475)) (node (lf 118207768879251) (lf 136901614182553) (lf 123709622395033) (lf 3211543)) (node (lf 1827007) (lf 292768064398032928) (lf 436899747296051232) (lf 14362386518)) (node (lf 252227970163572744) (lf 396360752573235208) (lf 110016824881924623630434348) (lf 128654940913716))) (node (node (node (lf 1417349) (lf 139653412798566) (lf 1417349) (lf 1417349)) (lf 34088619008022) (lf 14295802005) (lf 141304358887615)) (node (lf 3246879176145877762056) (lf 35738222026797) (lf 122060489179290) (lf 3309873)) (node (lf 2617548835) (lf 40686628405315) (lf 7382818854) (lf 14630469639)) (node (lf 8560081976655523119240) (lf 8560262142083443753096) (lf 110621361578709332567638062) (lf 105565599039546))) (node (node (lf 10134659219) (lf 35737953558553) (lf 48934106603593) (lf 141303419248833)) (node (lf 1270064576834273307) (lf 103916399665309) (lf 123709890978005) (lf 3342667)) (node (lf 99517145063587) (lf 117111747289283) (lf 136905372803241) (lf 1015825)) (node (lf 7315267629) (lf 7315628109) (lf 141303419363561) (lf 123158187999296)))) (node (node (node (node (lf 1597603) (lf 128657088397396) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 53331750412361) (lf 17249018041)) (node (lf 6641530511650192507012) (lf 136902151184567) (lf 119311441764505) (lf 3293453)) (node (lf 12684861589) (lf 140200686117047) (lf 14967070935) (lf 1089543)) (node (lf 100066833784994) (lf 127008023060679) (lf 68727060930667) (lf 131952670539816))) (node (node (node (lf 40134926082057) (lf 136354072559706) (lf 40134926082057) (lf 40134926082057)) (lf 33538930286629) (lf 48933972254741) (lf 745531)) (node (lf 12282159251) (lf 9150449853405299277976) (lf 9150593986187843240088) (lf 3277083)) (node (lf 53330676293661) (lf 141300197728441) (lf 8302034753247350751392) (lf 15436128358)) (node (lf 101716168335497) (lf 128107668906183) (lf 1957999) (lf 102266795671606))) (node (node (node (lf 1679533) (lf 139653681234026) (lf 1679533) (lf 1679533)) (lf 105015642742935) (lf 51682952798278) (lf 140754602934462)) (node (lf 101715094462601) (lf 35738221977629) (lf 68725987057755) (lf 3277119)) (node (lf 11476983971) (lf 111063963566275) (lf 130857454854310) (lf 10200743953)) (node (lf 1400875) (lf 129206375243971) (lf 140203907735783) (lf 119859250413626))) (node (node (lf 1220629) (lf 35737953542185) (lf 66526963769431) (lf 3162371)) (node (lf 12550627475) (lf 864795044787683484) (lf 121510733455517) (lf 3195229)) (node (lf 810742502202318980) (lf 954875284410613892) (lf 1117024664621465768) (lf 100065759117336)) (node (lf 11879686315) (lf 15906480331) (lf 141303419363505) (lf 136352327729216)))) (node (node (node (node (lf 172037) (lf 139652204838996) (lf 172037) (lf 172037)) (lf 62126769446957) (lf 62128917192781) (lf 141303956054201)) (node (lf 1237015) (lf 106115288703145) (lf 136903762043081) (lf 3244303)) (node (lf 1319063) (lf 17114325179) (lf 53332690051153) (lf 12080685108)) (node (lf 1384489) (lf 126458200121538) (lf 7315742765) (lf 102266661453876))) (node (node (node (lf 110512261243017) (lf 128657893703776) (lf 110512261243017) (lf 110512261243017)) (lf 30789882642452) (lf 48384216432660) (lf 68726725247036)) (node (lf 1253401) (lf 103916399583387) (lf 122610379350219) (lf 3227941)) (node (lf 12953329817) (lf 141300197630113) (lf 7315431461) (lf 16644087928)) (node (lf 128105521160357) (lf 114912455598217) (lf 62129856897103) (lf 117659958689846))) (node (node (node (lf 139273) (lf 16644014200) (lf 139273) (lf 139273)) (lf 855785096552431766) (lf 122060287959238) (lf 141304358969569)) (node (lf 7969714099905612644488) (lf 68723570810925) (lf 68725987057749) (lf 3227973)) (node (lf 3020202019) (lf 5704818755) (lf 130857387475110) (lf 12885426193)) (node (lf 129204227498147) (lf 128656552321218) (lf 139654017663206) (lf 131953878499386))) (node (node (lf 46731190509587) (lf 66524279119913) (lf 66526426882073) (lf 3227907)) (node (lf 1286173) (lf 35738356244535) (lf 53332690001999) (lf 3211615)) (node (lf 30239724216359) (lf 47834058006599) (lf 61030211084363) (lf 117657945423896)) (node (lf 12685025453) (lf 14832738501) (lf 9445818464107210014896) (lf 117661166649416))))) (node (node (node (node (node (lf 548899) (lf 136352864600136) (lf 548899) (lf 548899)) (lf 8707709976289488486564) (lf 6376005711) (lf 2040021)) (node (lf 46732801187861) (lf 66524279021593) (lf 48933972287513) (lf 3227913)) (node (lf 6241624093) (lf 69823350956079) (lf 12913288357382577635406) (lf 3342701)) (node (lf 56628540203047) (lf 56630687883331) (lf 131407411765419) (lf 98967321215016))) (node (node (node (lf 1351813) (lf 136353804124246) (lf 1351813) (lf 1351813)) (lf 132503030833321) (lf 123709085556937) (lf 1024091)) (node (lf 10256777027746147745798) (lf 106115288604825) (lf 123709622493337) (lf 3195157)) (node (lf 1826971) (lf 292768064666533936) (lf 436900847076180048) (lf 13422862408)) (node (lf 252227970163589156) (lf 396360752573235268) (lf 68727060930605) (lf 119858847760436))) (node (node (node (lf 630829) (lf 128658296356966) (lf 630829) (lf 630829)) (lf 1499191) (lf 14832804037) (lf 69826438225983)) (node (lf 3246879176145877778452) (lf 104466155389082) (lf 122060556427418) (lf 3195179)) (node (lf 123708011454617) (lf 9445602263833815416992) (lf 1892455) (lf 12482723847)) (node (lf 128105521160329) (lf 8560226109437932765320) (lf 69826438291535) (lf 131953610063926))) (node (node (lf 1543675923) (lf 31339772813337) (lf 122060220711062) (lf 141303956250849)) (node (lf 32437539397651) (lf 106115557187757) (lf 68725718556701) (lf 3260743)) (node (lf 3557138469) (lf 97926090784102505085681668) (lf 136904835915945) (lf 15033171985)) (node (lf 1417261) (lf 7315529805) (lf 62129789829168) (lf 116561118134336)))) (node (node (node (node (lf 1597573) (lf 119860995244116) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 7449862223) (lf 2039929)) (node (lf 117108257235091) (lf 136901614297269) (lf 66526426767385) (lf 3195149)) (node (lf 14832345243) (lf 12953575611) (lf 140202833862871) (lf 3252619)) (node (lf 127004935774371) (lf 98531217821735768159698950) (lf 130857655943338) (lf 116559507521576))) (node (node (node (lf 319495) (lf 126458467762266) (lf 319495) (lf 319495)) (lf 131953275011240) (lf 131955422757064) (lf 1040443)) (node (lf 12282175639) (lf 9150449853405433594024) (lf 136904298930329) (lf 3277079)) (node (lf 999903581619568790) (lf 292766964886405152) (lf 123710025113761) (lf 14630469637)) (node (lf 97318121824421) (lf 396360752573218824) (lf 132507057873101) (lf 131953475846196))) (node (node (node (lf 1679493) (lf 131957099724906) (lf 1679493) (lf 1679493)) (lf 30790016876566) (lf 990910679573102740) (lf 141304358756543)) (node (lf 84122774184073) (lf 68723839311931) (lf 1810525) (lf 3326257)) (node (lf 23092294615075) (lf 13356277955) (lf 6912786470) (lf 15704342535)) (node (lf 8560118005452542083208) (lf 1663051) (lf 110621361574202983892762670) (lf 109963645616186))) (node (node (lf 10403094675) (lf 66524816023607) (lf 66526426882133) (lf 1157564758855909568)) (node (lf 12550643867) (lf 106115557138605) (lf 123709890977997) (lf 3178833)) (node (lf 99517413531813) (lf 117111747322053) (lf 132506789159081) (lf 17046683665)) (node (lf 4094009381) (lf 14027432139) (lf 132507192074449) (lf 126456722931776)))) (node (node (node (node (lf 106663500726404) (lf 131955623329876) (lf 106663500726404) (lf 106663500726404)) (lf 35737416622121) (lf 62128917192783) (lf 16712016057)) (node (lf 7822122132367603810436) (lf 101717107875993) (lf 123709622509769) (lf 3326221)) (node (lf 14832345237) (lf 17114341567) (lf 17114587355) (lf 1089553)) (node (lf 126455112851618) (lf 127008023044291) (lf 62129722712141) (lf 11275305000))) (node (node (node (lf 79790579942186610048679940) (lf 14630748250) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 33538661720085) (lf 51132995510293) (lf 8389501021)) (node (lf 14429642899) (lf 1531963) (lf 9150562459341049888920) (lf 3277089)) (node (lf 53330676293657) (lf 141300197728433) (lf 9445746397716005191840) (lf 15704342533)) (node (lf 128105521160359) (lf 119310502125705) (lf 62129856929895) (lf 105565330604086))) (node (node (node (lf 112161730035844) (lf 136355548954736) (lf 112161730035844) (lf 112161730035844)) (lf 104465954168998) (lf 51682952798230) (lf 1153061708313116862)) (node (lf 119309428007063) (lf 68723839311925) (lf 53332555816989) (lf 3309887)) (node (lf 93469629776035) (lf 1613893) (lf 1071984270166769830) (lf 12080021521)) (node (lf 25841543503907) (lf 129207314784459) (lf 140203773485287) (lf 123157785346106))) (node (node (lf 29138736029715) (lf 35737953542169) (lf 53332287348761) (lf 3187075)) (node (lf 14698111123) (lf 864795044787617948) (lf 1008927826794610844) (lf 3277149)) (node (lf 1368103) (lf 954875284611965060) (lf 1117020816129196200) (lf 102264782405656)) (node (lf 11611234469) (lf 14027432133) (lf 141303419347177) (lf 12885917760)))) (node (node (node (node (lf 303109) (lf 119861129461846) (lf 303109) (lf 303109)) (lf 62126769446953) (lf 62128917192777) (lf 136904835801273)) (node (lf 30238247673875) (lf 106115288703129) (lf 119311441666201) (lf 3260687)) (node (lf 1564833) (lf 17114325175) (lf 53332690051105) (lf 12214902838)) (node (lf 26940786663461) (lf 1646665) (lf 8389533805) (lf 105565196386356))) (node (node (node (lf 92369178402948) (lf 131956428636256) (lf 92369178402948) (lf 92369178402948)) (lf 12685090997) (lf 50583239688212) (lf 2089087)) (node (lf 18143619768341) (lf 104466222637226) (lf 122610379350171) (lf 3162407)) (node (lf 15100813465) (lf 7121298999747529801888) (lf 884804) (lf 1015813)) (node (lf 128104447385737) (lf 128107668906181) (lf 62129856897071) (lf 119858981978166))) (node (node (node (lf 270353) (lf 139654620758136) (lf 270353) (lf 270353)) (lf 104465886920854) (lf 999917878962077846) (lf 141304358969537)) (node (lf 7969822190145161576596) (lf 68723570810909) (lf 53332555767837) (lf 3342661)) (node (lf 3557072931) (lf 46734412161093) (lf 136905372803303) (lf 13422362641)) (node (lf 129205167038635) (lf 1679437) (lf 1974385) (lf 136351925076026))) (node (node (lf 46732801122323) (lf 66524279119897) (lf 53332287332425) (lf 3260675)) (node (lf 2214830101) (lf 35738356244527) (lf 69825498701911) (lf 3318163)) (node (lf 56628003282983) (lf 56630151028807) (lf 7449960491) (lf 119856968712216)) (node (lf 15906250925) (lf 15906480325) (lf 8892402629997261095088) (lf 119860189937736))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13422788680) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719399) (lf 7449747535) (lf 2039989)) (node (lf 83417800140907063963435012) (lf 106115288719541) (lf 66526426865689) (lf 3260681)) (node (lf 10805813403) (lf 11732696719620923932718) (lf 123710025195735) (lf 3285391)) (node (lf 88858040197222780681601030) (lf 56630687948871) (lf 130857723322570) (lf 100066832859176))) (node (node (node (lf 1613957) (lf 14362312790) (lf 1613957) (lf 1613957)) (lf 132504104607917) (lf 132505178579145) (lf 1024059)) (node (lf 10268893331) (lf 136902151184553) (lf 119311307448473) (lf 3227925)) (node (lf 1564823) (lf 292768064666533920) (lf 436900847076180000) (lf 14227767301)) (node (lf 252224121671548936) (lf 3246987285079943315464) (lf 8389501005) (lf 123157382692916))) (node (node (node (lf 9887797121271134814212) (lf 131956831289446) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 34638307581975) (lf 121510330671253) (lf 69826371108926)) (node (lf 3246879172297385738248) (lf 1548349) (lf 999920078253801626) (lf 3178801)) (node (lf 1008911880453062808) (lf 1597507) (lf 61029808136231) (lf 14227767303)) (node (lf 6789194545579406164104) (lf 8560262138234951729288) (lf 69826438291503) (lf 12214829110))) (node (node (lf 1812127763) (lf 66524279136309) (lf 1777753) (lf 141303956250817)) (node (lf 50029725442067) (lf 106115557187741) (lf 105180088500219139439820828) (lf 3342663)) (node (lf 88253503491431971867082756) (lf 112713432342723) (lf 128108608430249) (lf 15435874321)) (node (lf 3288703019) (lf 6241755205) (lf 62129789599792) (lf 117660629778496)))) (node (node (node (node (lf 1335443) (lf 123159530176596) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 4058707078566841499718) (lf 17249018089)) (node (lf 99516339658901) (lf 106115288719529) (lf 123709622509781) (lf 3244301)) (node (lf 12684894365) (lf 140200686117051) (lf 17114603743) (lf 3187075)) (node (lf 127005875314855) (lf 118210990497987) (lf 1941613) (lf 119858042454056))) (node (node (node (lf 581639) (lf 128657491050586) (lf 581639) (lf 581639)) (lf 131954281685164) (lf 131956429430988) (lf 876635)) (node (lf 14429659287) (lf 9150449853405433594008) (lf 136903761928345) (lf 3162395)) (node (lf 1318945) (lf 106115691421873) (lf 141302345474265) (lf 14630821978)) (node (lf 101716705222823) (lf 128106595147973) (lf 132507057873069) (lf 12080611380))) (node (node (node (lf 1417373) (lf 136355146301546) (lf 1417373) (lf 1417373)) (lf 279253966913847318) (lf 1761367) (lf 140754603065566)) (node (lf 119307280507029) (lf 33539064504349) (lf 53332555817045) (lf 3277117)) (node (lf 11208532131) (lf 13624713411) (lf 131407277777095) (lf 1015815)) (node (lf 8560118009301034123400) (lf 12175328519692063703115) (lf 132507192090855) (lf 116560715481146))) (node (node (lf 10403111059) (lf 66524279136297) (lf 48934106603545) (lf 1157564758855778496)) (node (lf 14698127515) (lf 106115557138589) (lf 123709890977949) (lf 3211601)) (node (lf 774711505958748292) (lf 918844288368394372) (lf 136904835670185) (lf 92369177608216)) (node (lf 7315234853) (lf 13758980293) (lf 132507192074417) (lf 128655746220096)))) (node (node (node (node (lf 1089541) (lf 136353669906516) (lf 1089541) (lf 1089541)) (lf 62126769446959) (lf 53331750395977) (lf 16711884985)) (node (lf 7822230220957683957892) (lf 136901614297257) (lf 136904298930391) (lf 3162383)) (node (lf 14832607389) (lf 12819325111) (lf 17114587351) (lf 10201636888)) (node (lf 126456052383911) (lf 117661167575234) (lf 8389501035) (lf 139649252048936))) (node (node (node (lf 79791760533807327459983364) (lf 139652607492186) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 32989107363876) (lf 50583441154116) (lf 8389500989)) (node (lf 14429905047) (lf 4228358203) (lf 9150593986187708924056) (lf 3178789)) (node (lf 10625612834976674545680) (lf 141300197728417) (lf 9445746397716005126304) (lf 15704563818)) (node (lf 128104447402121) (lf 128106595147913) (lf 62129856929871) (lf 109963377180726))) (node (node (node (lf 647215) (lf 16107143280) (lf 647215) (lf 647215)) (lf 104465954168982) (lf 48384350666774) (lf 140203706269886)) (node (lf 101715094446217) (lf 68723839311917) (lf 68725718605909) (lf 3350935)) (node (lf 1351717) (lf 4899512387) (lf 127558852591782) (lf 12214255633)) (node (lf 10994736881380318609451) (lf 129207314768067) (lf 131957436268774) (lf 126456320278586))) (node (node (lf 46730922074131) (lf 66524816023605) (lf 66526426882121) (lf 3195139)) (node (lf 14698373275) (lf 864795044384964764) (lf 1826911) (lf 3342685)) (node (lf 30239321546787) (lf 1630279) (lf 1925227) (lf 105563317338136)) (node (lf 12684992683) (lf 14832771277) (lf 141303419314385) (lf 139650862661696)))) (node (node (node (node (lf 565253) (lf 123159664394326) (lf 565253) (lf 565253)) (lf 91880723694654925561987088) (lf 101553310987325458780586000) (lf 1153058409375531192)) (node (lf 47830433718291) (lf 136902151184565) (lf 136903762043033) (lf 3293455)) (node (lf 1826977) (lf 1581121) (lf 53332689952801) (lf 12482723845)) (node (lf 22542605918217) (lf 44535120453701) (lf 7584194637) (lf 109963242962996))) (node (node (node (lf 109961364447364) (lf 136354475212896) (lf 109961364447364) (lf 109961364447364)) (lf 103915996881045) (lf 414379549934518292) (lf 8523735135)) (node (lf 13745439023113) (lf 104466222637210) (lf 121510733373595) (lf 3211559)) (node (lf 15101075617) (lf 9445602264933595545776) (lf 884772) (lf 1089660)) (node (lf 101716705222793) (lf 128107668971721) (lf 69826572574799) (lf 123157516910646))) (node (node (node (lf 401425) (lf 17046683772) (lf 401425) (lf 401425)) (lf 1515577) (lf 122060287959190) (lf 141304358904033)) (node (lf 7969822186296669536392) (lf 95507501207548606221221916) (lf 68725987057741) (lf 3162439)) (node (lf 29140078370853) (lf 5167980613) (lf 132506789404873) (lf 14227767313)) (node (lf 129205167022243) (lf 7315497035) (lf 62129856946225) (lf 12483264570))) (node (node (lf 29139004497941) (lf 35737953443865) (lf 66526963769429) (lf 3350935)) (node (lf 6241394717) (lf 69823350956091) (lf 69825498701903) (lf 3342687)) (node (lf 56628540153895) (lf 56630687899719) (lf 495455339819909162) (lf 123155503644696)) (node (lf 12684992677) (lf 15906611405) (lf 9445818464107209818288) (lf 123158724870216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205c4128469107d 0x11fc236881e90c3 0x202c239880e90c7 0x1e72430c86110c6) (w 0x1e62431c26704da 0x218e43187b504ee 0x219623984770ffd 0x219440f84890ff5)) (q (w 0x219e34c805890cb 0x16433b87110d31 0x60c0c28869800e 0x21b61c9845a90d7) (w 0x1bb2437c2e3057d 0xddc1a948718e1e 0x21c434b487388a6 0x19cc387868a90e3))) (q (q (w 0x21de0038875808e 0x1a43cc3d70b15 0x19d403e86738ce6 0x21f62da854a90f7) (w 0x11c33cc6790d19 0x210234cc69910ff 0x189442048818c42 0x220442148839056)) (q (w 0x221e09182bc910b 0x163410183f300a9 0x3dc44148898b12 0x222c18d82c49117) (w 0x21d2446c8811086 0x152243ac00702ca 0x1454442488f86fe 0xc6c15f48919106)))) (q (q (q (w 0x224426588829127 0x22561ff85869123 0x922445c88b1121 0x284125489182fe) (w 0x226618682be912f 0x5444dc0f90989 0x210c41583d70a2a 0x77c39886210c4a)) (q (w 0x131244ec88b111a 0x228615f889f8256 0x3e418d8117057d 0xf5400a8055113a) (w 0x1894421882b07ae 0x77c0ee87310c42 0x195a445c88b111a 0x227618d888d8a2e))) (q (q (w 0x10e2445c88b1081 0x28c43548a380e6 0x229e2c8853c914b 0x2102454c17f0a95) (w 0x222e445883b0c46 0x1632455c6590c9d 0xd842a048ad83be 0x22c62488460915f)) (q (w 0x1b8a459c37f0751 0x22d634d86e38e1a 0x152245bc3930aad 0x22e61c38453081a) (w 0x1b02458c3931161 0x742a046c18e1a 0x144423248bb803e 0x22fe27584c4917b))))) (q (q (q (q (w 0xd12460c3d70995 0x144c23248c38452 0x123c286845e918b 0x23261438256918f) (w 0x10ea465c30f10dd 0xd0a466c01f0036 0xccc15f48cf8452 0x167429f48d184ae)) (q (w 0x1ac638886b091a7 0x1b1c357c70f0d5d 0x235e283845e91ab 0x154246cc3770a91) (w 0xc6415f48db8726 0x237e0c7855291bb 0x152a470c30b04ad 0xdfc2a648e38b72))) (q (q (w 0x239e2dc854891cb 0xb12474c4ff0c8d 0x13dc29448eb81f2 0x23be07c84ca91db) (w 0x19fe02c867f0d41 0x230a350c70f0df1 0xa6c46746f98536 0x1a7438386d29187)) (q (w 0x23c62e888aa919f 0x154a479c1750491 0x51407048f58abe 0xc4c32948f7854a) (w 0x23ee1fd837291f3 0x95247ec3150ca5 0x13c17848ff851e 0xfbc1b942f185e6)))) (q (q (q (w 0xd8429e42f3869e 0x240e04182389203 0x19ca482c37f08a5 0x20c21c46738cea) (w 0x241e0b188ae8ceb 0x8da345c68b008d 0x152a484c2770592 0x24362d9890b82ea)) (q (w 0x8e2487c2c9064d 0x7a4196491180fe 0x28422b491383da 0x245e138824c922b) (w 0x16248cc4f70a4d 0x246e09986998d32 0x1afc33bc7110ced 0xd8c29e46bf800e))) (q (q (w 0x5fc2a645998b32 0x247e17d824a923b 0xd7c29e49218142 0x24960ce83249247) (w 0xd12493c5b30a95 0x10742f44929850e 0x24b620e85e29257 0xf12497c3db0995)) (q (w 0x16cc2a4493186ee 0x24d627c85249267 0x179249bc361086d 0x28422a4939843a) (w 0x24f623684549277 0x149a49fc09b08a9 0x58c11d4941826a 0x25161bb83c29287)))))) (q (q (q (q (q (w 0x114a4a3c1630a81 0x60c2a5494986ee 0x253607e85269297 0x3824a7c4870ce9) (w 0x15024a8c0b10522 0x58c11b44338866 0x255620e852492a7 0x1624abc0830475)) (q (w 0x163c29e48b5916a 0x256e0b1853e92b3 0x19424a0c48b1281 0xddc499495d8b66) (w 0x1074244852492bf 0x258e2da854892c3 0x24ea4b2c5d90b0d 0x167431d496789ee))) (q (q (w 0x25ae2ce853c92d3 0x14fa4b6c09b0495 0xd5429e496f8b22 0x4407c892e92e3) (w 0x25b64b6845e925f 0x115a4b9c09b01b1 0x1a6c02c497586fe 0x92c45282488d37)) (q (w 0x25e6233893692ef 0xdfc4bdc41d0749 0x2556238895492fb 0xe92037c06f057d) (w 0xa9419e497f86c2 0x163c2d985889303 0x26162ce89009307 0x178a4c3c5d50c9d)))) (q (q (q (w 0x195c2d989898b3a 0x2636136824a9317 0x17a2436c49110d9 0x5d42a6498f843a) (w 0x10741bf897e9323 0x7560ea814c92ff 0x57e0af82d1046d 0x195c327830f0ce1)) (q (w 0x265627c84529327 0x1a5a4cbc34f07b5 0x145c32946978e1e 0x194a4cdc31b1333) (w 0x11f449b499d863a 0xe841cf8524933f 0x268617d82488743 0xc444d1c0ad04ad))) (q (q (w 0x269e2348436934b 0x26a6199833104a9 0x14a44d5c40308a5 0x11e422b49ad89f6) (w 0x63c12a49af8142 0x26ce310881a9363 0x26de32e89b59032 0x17944dcc19d0a7d)) (q (w 0x1b7a4ddc5b30b3a 0xe2436386df8e1e 0xd2420181e9043e 0x14f42a485e30bca) (w 0x159c408859d0a7e 0x1d7c3a389bb0f1a 0x198440a85b30ff2 0x1b1a4ddc7e51032))))) (q (q (q (q (w 0x13124dec0590d2e 0x20343e789bf81ee 0x18ec3128627099a 0x270e31088189383) (w 0x99c3d082e30679 0x42c44449c584be 0x952085c2c5057a 0x9540c788111216)) (q (w 0x13f422a49c7851e 0x19ac21486009393 0x272c4e4880e9397 0x2054114809b0ada) (w 0x16cc0c788110b72 0xa3c4708255138e 0x271c47287f8938f 0x9540c7881102ea))) (q (q (w 0x13dc22a48e5851e 0x249e4938656938f 0x238404d89c7938e 0x9540c7881102ea) (w 0x2396472881b051e 0x23824e5c1290ca5 0x202c14789cd816e 0x26943bc48e591ca)) (q (w 0x239405b880b08f6 0x272a472c28f11c2 0x15bc30f49cf8cba 0x203c3fc86698cd2) (w 0x11e6233847508f2 0x239440b89cf1369 0xf0a472c28f11c2 0x178c1aa89cf8822)))) (q (q (q (w 0x188c40949d18a7a 0x204c311881893a7 0x1de401d88f693ab 0x202c233886108f6) (w 0xddc4e748f7902e 0x2766312880c93af 0x84c4edc175038d 0x277e288865693bb)) (q (w 0x17942a5815713b9 0x26ec0e449dd8a7e 0x152c109820702ea 0x55c44e85b30bca) (w 0x205440c859d0a7e 0x202c1ce831f0cc2 0x27864da880b1332 0xcd411b81570391))) (q (q (w 0x55c11b49e3858e 0x279e114881493cb 0x27a615f81190679 0x27a44f5c2e30c15) (w 0x27b60ef82bc93d3 0x27be31585131019 0x14fc4f8c59d1031 0x1084438805893e7)) (q (w 0x164467830690e3 0x27de2dd85bd13eb 0x27a64da865d13d1 0xafa4fcc1750499) (w 0x27f619a89fb8242 0x192444e49e993d2 0x27fc4f7881a93ff 0x20441c989e908ca))))))) (q (q (q (q (q (q (w 0x26d21c9c80b13c2 0xe4e40583931332 0x26c0e38175138d 0x27024e3c53f02ae) (w 0x2e40378129058e 0x21842ce89c70076 0xe4c22786631032 0x20542b3881111ca)) (q (w 0x270c40d856f0ada 0x271e2d9865680df 0x20642ce812913ba 0x16e44f889dc93c3) (w 0x27a44f0881a93d3 0x204440a806f0386 0x1de2037c5670ada 0x7440ba803b122e))) (q (q (w 0x167429f81570392 0x198440b88151032 0x26c47287b90cba 0x7d415e406f80de) (w 0x73c0a7817103fe 0x181c3bc803b03a2 0x26d20e1c72908f2 0x2032037c9fd00de)) (q (w 0x149c23cc4d30a2a 0x27742d9865709ee 0x9c406449178b3a 0xc401d87790142) (w 0x206448b880e93bb 0x245e19e812f0cc6 0x277448b89e91035 0x159c408833d025e)))) (q (q (q (w 0x1bc47b856d102a 0xe4c2b78817089e 0x22248bc8e50f72 0xd940018385122a) (w 0x1c1c38686a90db6 0x40c02386910d1e 0xf7429e863b02ca 0x1542ce8239046e)) (q (w 0xb943d08819138a 0xb1c17182e7066e 0x205c47b8815122e 0x159c2b7856d1022) (w 0xe743af87270e52 0x23943dc8393089e 0x27cc40a491580de 0x7440ab89b50cc2))) (q (q (w 0x26dc40b88f713ba 0xe4c227833d025e 0x245403788e50f72 0x23de32e89b280df) (w 0x93401d80a10ef1 0x278c0ab817503a2 0x23dc40b89c5046e 0xb8c19b87a11032)) (q (w 0xe4c48a806f058e 0x2042037c8e50f72 0x27940e848f78ab2 0x195c28a89d8922b) (w 0x20642ce85e50b66 0xec25780e0922f 0x84c48b89b4938b 0x1be0378229102a))))) (q (q (q (q (w 0x5c248bc03b01b1 0x42404b49e182a2 0x12bc30f49e380da 0x27ac1a049e98ade) (w 0x27ae03789e90276 0x70c48a80310191 0x4bc16380a10ade 0xb8c3d082650686)) (q (w 0x23943dc8779067e 0x27740ab89da8387 0x205c23d8237049a 0x4bc3d082650386) (w 0xcfc1a182c705c6 0x27ac3bc80a100de 0x70e47287b90726 0x206c32885b30bc9))) (q (q (w 0x1bc40c859d0c42 0x70c11488150426 0xb1c039823880df 0xe4e16382bc8387) (w 0x16cc2a581851375 0x1ee41ce831f113a 0x202c2b3881111ca 0x27bc4fd8464922b)) (q (w 0x245440d88e706ee 0x204403783331016 0x24562b688150ace 0x15242ce837713a1) (w 0x198c4fb88190966 0xc7c3af87470c7a 0x190c22a49bb889e 0x28412589bb1036)))) (q (q (q (w 0x204440a891508f6 0xad42b3856d038a 0x23943dc82a50ef2 0x1bc12f82a7102e) (w 0x8241038248838b 0x1c44364821f122b 0xb6c20d80470d1a 0x27042f285e305ba)) (q (w 0x167444e85b30c92 0x1c9c3318819101e 0x1e8418f819b0ebe 0x97c47287b90536) (w 0x1a36405806f136a 0x1a3c36dc70d0db5 0x26d24ddc04706ca 0x1a344e8c8150cc2))) (q (q (w 0x276e4b386568d1b 0x11641bb854711ed 0x16cc4ed881b0c8a 0x1b2247bc1750142) (w 0x19e610f80470cf2 0x270420d82dd05b6 0x19242ce85e50bc6 0x276c40a8819101e)) (q (w 0x1d7c39386610cc6 0x83447b89b5063e 0x11ec050824d0496 0x1de40cd81c50d1a) (w 0x1ee414d87a1054a 0x97c153881711ca 0x266440541c580de 0x1c9e4b386528d1b)))))) (q (q (q (q (q (w 0x16233bc677000d 0x11ec39348cf919e 0x1de40e289b50d1a 0x1bc1538817054a) (w 0x116a037c8e50f72 0x26dc4cc41c58a0e 0x1942346c8191366 0x274a47bc37f1266)) (q (w 0x206447b88110baa 0x47c1a148f78ca2 0x1bc47b87f89267 0x26cc4db868d1016) (w 0x134c406468d9032 0x13dc288896111ef 0x1fe4407841d1316 0x259e346881700de))) (q (q (w 0x195c27b847912c1 0x1a3440b806f0ff2 0x2586447881088f3 0x178c2c988130baa) (w 0x202c23c841d0b66 0x198c40c880f12ce 0x1a4a23cc06f0ff2 0x26ca2c9c0470dfa)) (q (w 0x27d223cc81908f2 0x27d2349c45906f6 0x8e2349c69309f6 0x92203fc07f05ba) (w 0x27424b3c211041e 0x4641a0447988f2 0x262e23c82e310de 0xd0c32a812f11d9)))) (q (q (q (w 0x24ac2f182130b66 0x174432848ed883a 0x20543118813136f 0x205c244847911da) (w 0x23b603787f90d1a 0x14a24e0c8190b3a 0x19542ff84f70822 0x16cc2e9896093a3)) (q (w 0x4bc4cc880b13a2 0x270440a82290686 0x122440c88ed0b1e 0x205c23c806f0ff2) (w 0x143432948ed8d1a 0x2844fc81c692c3 0x8dc3bc803f02ae 0xcfc1a182c7028a))) (q (q (w 0x27c42f249c18e52 0x270410989e712ba 0x23b440789611016 0x1bc4c587a104ce) (w 0x23943dc868d102e 0x83434948ed88f2 0x202c050824b049a 0xad43af87471336)) (q (w 0x1ee412f8479063e 0xa943bc848d11ca 0x1bc3fc881b11da 0x202a349c68d102e) (w 0x1a4c40789610e4e 0x23b41528779091a 0x1a3440b806f0ff2 0x206c23c88e50f72))))) (q (q (q (q (w 0x1a5c02c406f9386 0x16b42d7805488f3 0x1a3609282be891b 0x225a349c03b01c5) (w 0xc3c4d9469784ca 0xec1e4406f80de 0x1be03788188e4f 0xbda3a3c03b01c1)) (q (w 0x45c27a87b980a6 0x4d413a832691cb 0x25760f9822e91db 0x78a4c5c47b1275) (w 0xbca4cdc16b02da 0xfbc4cb42f3804e 0x26ce01189e2932f 0x5c20b7c02502dd))) (q (q (w 0x9c1ba4171804a 0xdbe013836e86eb 0x5ca1b9c02706e5 0x8c04c4173804a) (w 0x25e01180968133 0x24a04ac0230129 0x9c1b840938046 0x23ee01388fa86e3)) (q (w 0x21a4e0c1f513c1 0x6401c40878036 0x108603084208073 0xd2211c0610845) (w 0x6401b40358032 0xde030841e8033 0xe2a1b2c01f06c9 0xbc1c6438b805e)))) (q (q (q (w 0xe260178388871b 0x6220c3c02d030d 0x740b34189805a 0x87e02f821e82cf) (w 0x4e2044c01b0111 0x17409b413980ba 0x88602f8220826f 0x2692052c02b0149)) (q (w 0xaac4e2441f8522 0x271615589e8934b 0x223a468c31911a1 0xb443549d18b6a) (w 0x229601588a490d7 0x1a33dc67b000d 0x1a4402340078cfa 0x1a3e34780468cfb))) (q (q (w 0x162023c695008d 0x1a7c02c46918d3a 0x1a5638786bc80b3 0x1ae234ec7110d49) (w 0x1c44362469f8e22 0x1ae638886e88d4b 0x1a1235ec7110de5 0x1c3435346858e1a)) (q (w 0x1aee38686ba8d4f 0x1a1a33dc70d0cf5 0x1c1c37246878e0e 0x1e38380068d8b) (w 0x1a4233ec7070cf9 0x1bf402c46918e0e 0x1a2636b868880b3 0x11a366c6d70d99)))))))) (q (q (q (q (q (q (q (w 0xa401c40478dae 0xd601480348073 0xe200cc0290031 0x16c01a402980b6) (w 0x6602d8018806b 0xf201cc021007d 0x84020403d8042 0x10601289c0807f)) (q (w 0x5236bc0210029 0x1cbc00a46e58e2a 0x1bce39080148dd3 0x5237ec7190029) (w 0x1c5c00a47078e66 0x1c3e38d80148e1b 0x52388c7250029 0x1d0c00a472f8e6e))) (q (q (w 0x274e39d80149383 0x524edc7310029 0x1c7400a473f8e7e 0x2786391801493bb) (w 0x524f1c7290029 0x1ce400a49e78e56 0x27ae235890493d3 0x24ea4f7c1610a7d)) (q (w 0x9a444849f188ea 0x9fc19649f385f6 0x7e42c649f5826a 0xf5c1a941f98b0e) (w 0x27e6139895293ef 0x134e37484d313b5 0x276e4ed847313cd 0x1dee239848b0ef5)))) (q (q (q (w 0x18944fec6270fa5 0x207c23d877e93ff 0x2843de477b8ef6 0x9a43b94a018efa) (w 0x9ac3b7427f84fe 0x1f8213fc27f0f0e 0x1e1e313876f8c42 0x280e2f585f50b0d)) (q (w 0x1e5c425891d0f91 0x16742cb884c940b 0x1894311882e940f 0x189c31187d89413) (w 0x28362af85509417 0x1622507c48d0b0d 0x6aa508c1df091a 0x1cba509c2850066))) (q (q (w 0x188c4104a158c46 0x106c20a8698942f 0x286e0ef810a9433 0x1e724fcc2c913f1) (w 0x1e123c5c78b04f6 0x1e2e3c5828104ee 0x202a50ec0831285 0x10da50fc80d09f2)) (q (w 0x288e26c8a2186c6 0x2896030805d0a51 0x1a3a513c3eb0d15 0x9cc1924a298d4e) (w 0x11c43fc4a2b843a 0x11ac3ff4a2d88d2 0x200a516ca2d101e 0x179a517c84d083a))))) (q (q (q (q (w 0x1b7c36c4a31843a 0x28d610e83249467 0x149251bc4170a49 0x5e44344a398822) (w 0x2c422f4a3b82fa 0x16ac0238704947b 0x28fe24086748e0b 0x28da520c4cf126d)) (q (w 0x136443f4a4389b2 0x173c2a844d989ba 0x167c20d85e2948b 0x292601983ac948f) (w 0x1622525c0850471 0xd842a14a4d83b6 0xd661ac8436949f 0x19ec528c07d0871))) (q (q (w 0x219c34584d906b2 0x294e23f84790d36 0x2956105820f0349 0x295e02d805f0355) (w 0x69a52cc2c911d9 0x1a140bc8a5b8032 0x1f4345868f0ce6 0x54c0f04a5d810a)) (q (w 0x1a2c26c835894bf 0x11e4433869b0cf6 0x298e316885e94c3 0x299634583590ced) (w 0x136421c808100ee 0x299e23f847910ce 0xea246dc55f11b5 0x1ec33b4a6986c2)))) (q (q (q (w 0x10dc1b1835b0d16 0x11e443384d90872 0xd8c34c4a6b88fe 0x11e4532886694db) (w 0x29be205845294cb 0x29c653182b50f0d 0x37a539c5a910fd 0x104c2944a758162)) (q (w 0x29e6032845494ef 0x1bd251bc4df146d 0x219a37ac4e70cfa 0xdec1d54a7b89f6) (w 0x19c0744a7d8826 0x23de26d88f680cf 0xc9a53fc4731051 0x2a0e1668a81826a))) (q (q (w 0x1a62542c3ed0855 0x16a44f74a8787ca 0xb3e16789109513 0x1b6084806d0125) (w 0x4dc049c6910d69 0x1ad609284c8826f 0x178a488c0330751 0x14a220cc4190b2a)) (q (w 0x11c420e895501fe 0x255604284388b2b 0x1a9c0444a8b89ba 0x1ad635a84c2951b) (w 0x2a3e1a683af06dd 0x4e250cc0611431 0x40c29340938126 0x1a1434741398266)))))) (q (q (q (q (q (w 0xd3c1f7836e9523 0x2a560bc854a9527 0x1a2a54bc49d1479 0x1bc243dc23b10f6) (w 0xac22b4a99808e 0x12644a84a9b805e 0x58c52b4951828a 0x18402f85e694af)) (q (w 0x177e2ef81a4953b 0x19ea54fc16312dd 0x89c2ff4aa180fa 0x2a960a280e29547) (w 0x8e2553c03b078d 0xde422b407580ea 0x92c106824c86f3 0x21d60ae88749553))) (q (q (w 0x132c08b83f100a9 0x222c3ea4aab898a 0xc6415e4aad8c4e 0xb64098832c955f) (w 0xafc0fb82c49563 0x19d623786749567 0x21a255ac34d0735 0xf2a434c385070e)) (q (w 0xdfc4d74ab78ad2 0x2aee0b2853e9573 0x2af62d482d70c75 0x8409d80ad01b1) (w 0x18b43904abf8046 0x2b0e234893a9583 0x1d0a562c6270e41 0xd6c43b4ac78c42)))) (q (q (q (w 0x5740428ac986c6 0x10dc565ca5102ca 0x1cde3118736959b 0x2b3e187865d0ca5) (w 0x1c82568c5d50ca1 0x11bc49d4ad38c66 0x2b5e313873e95ab 0x1cc256cc2d512a5)) (q (w 0x8453a4adb89b6 0x8bc0e84add8046 0x2b7e0258021004a 0x1d0c570c6210e7d) (w 0x2b06560874295c7 0x362572c22903a1 0x2ba604d8ae7825e 0x194a575cadd13cd))) (q (q (w 0x4941604aed8a1e 0x236c3994aef8256 0x2bce21483ca95e3 0x2b96010802515c9) (w 0x10fa4c1c9830e5d 0x92257ac23b0a76 0x36c38b4af78606 0x8423380c115f3)) (q (w 0x306097809b0046 0x1cfc57dc6250dd1 0x24005800d15fb 0x2c06312873e95ff) (w 0x14aa581c4eb15f9 0x14243294b05883a 0x85c4b385e4960f 0x2c2e24e845e9613))))) (q (q (q (q (w 0x414586c1010871 0x3fc07e8438820b 0x10da587c105064e 0x10e2588c3e107c6) (w 0x16fc4744b1388da 0x2c56266843891d3 0x71a58bc27d1205 0xaa406c4b19866a)) (q (w 0x1ca258dc0230042 0x2c6c38686051586 0x4a408f87310e56 0x194c27b850f0a2e) (w 0x3400580090cba 0x13dc4c54ac3862a 0x1b4c31383069637 0x24ec27d8b1d8d22))) (q (q (w 0x194c33187310e7e 0x284554824b1636 0xc7c38a871308f6 0x274c13383150c7a) (w 0x3400580091586 0x2aa458e824a9637 0x2b1258ec7150e26 0x2c7404d812d01ee)) (q (w 0x2427c84fb0dd2 0x99c18f800d0016 0x3dc57d4b1d8276 0x26c09686270de6) (w 0x276c39f8b1d08aa 0x2433186490e62 0xc5431e800d0016 0x2bea58ec13b089e)))) (q (q (q (w 0x1cfc004800d0016 0x1c5c58e86530a2a 0x2b0c4e983151636 0x2c6e006800b0012) (w 0xc5458ec66315d9 0x2c862c282c4963f 0x194a591c5150985 0x2c6c38e4b258a2a)) (q (w 0x3dc59084ca9637 0x2431386f31643 0x1cdc57d800d0016 0x2c6c4f385170e7e) (w 0x340058009062a 0x19f436782de8e6f 0x7b4080862705bf 0x167429f84390c76))) (q (q (w 0x2c6e26d843706c6 0x27a4304872908fe 0x145c32986610e7e 0x3400580170012) (w 0x1c6c18a831f0e2a 0x2c6c3944b278e62 0x198439f89e90c12 0x3400580170012)) (q (w 0x2c6e38d831f0e2a 0x494374886f15a5 0x276c58d86530a2a 0x274c18a8731164e) (w 0x3400580091586 0xc5439b8b1d0e36 0x2b5c39047378e3a 0x240068657061e))))))) (q (q (q (q (q (q (w 0xe1c2a44ac38016 0x1cde39b8ac295a7 0x532561c5590e65 0x145457f4b1b82ba) (w 0x8455247378e6e 0x253c3944aa58046 0xb8433e86ce963b 0x2c004873e85c3)) (q (w 0xa9455246cf801a 0xd7c1f183a4964f 0x2ca631086ce87c7 0x1cde39b8b2b8e86) (w 0x187a596c1930aa5 0x240a597c6670ad2 0x1cfc16a871d04c2 0x1c8c004800b001a))) (q (q (w 0x2cc630287290e6e 0x1caa481c2d51205 0x18144f14b33912e 0x29de27d8a76966b) (w 0x20c26d84810871 0x14ac2028a86966f 0x1c4c00b89410c76 0x2a1e09a848b0e2a)) (q (w 0xafc54380f709a5 0xbe417d83010de6 0xbdc11b88ed1226 0x12c02482d500fe) (w 0x4d428c82610462 0x274c38e87370e46 0x3400580091662 0x3400580090e7e)))) (q (q (q (w 0x2c0048b0089a7 0x52c43b4a87801a 0x9341bc85a71603 0x2af411b807500fe) (w 0x1c9439580a10c76 0xb5423384a1091e 0x1ba4275873f089a 0x9c0118017150e)) (q (w 0x1c8c13087150e26 0x2c004871d0e6e 0x2c742698731001a 0x2c0068b3113a6) (w 0x29a43924a878012 0x235c232849506ee 0x123c2264a698a0e 0xf8a58ec0270046))) (q (q (w 0x19ec433868f06f6 0x1c940b283790cee 0x8c00b844d0942 0x1cac38a8713004e) (w 0x9340a584cd163a 0x1d411b807f1552 0x2c7439580a105aa 0x98439f890313c6)) (q (w 0x3400587370e46 0x1cc454384cd0012 0x1cac23d871d09a6 0x1cfc48189e3163a) (w 0x134c3988a87099a 0x2c0048b3113a6 0x1cdc3918261001a 0x8c22643798e3a))))) (q (q (q (q (w 0x13ac57d43e3804e 0x129439f83e309a7 0x1c5c006800b0012 0x15b45794a8786f2) (w 0x182a579c0270042 0x1bca543c231150e 0x49c17d8afb857e 0x2404d81210496)) (q (w 0x1c8c130800d0016 0x243a598c71d0e6e 0x193a487c26105f6 0xb4c5254b398cbe) (w 0x1bcc34686529497 0x2c00482f905f6 0x1cdc391871d001a 0x2cf618d86529677))) (q (q (w 0x189437986e90a12 0x2c004873f0c4e 0x2ca43a1865b001a 0x2bb2543ca87167f) (w 0x1b040c44b4185f2 0x2d16130824a9687 0x124c39289370e51 0x26c06080db093a)) (q (w 0xde438b80230042 0x1c8c38e8261064e 0x1aac0524b478e6e 0x2d1c0f4806509b2) (w 0x1ca411b8239064a 0x92c04d80db0926 0x1c540118021002e 0x1c7439b872304c2)))) (q (q (q (w 0x2a1c39883790e2e 0x10241c64b49889e 0xd433b83a70306 0x105c521835d06b2) (w 0x136443f86870d8a 0x5c05286ab0d5a 0xd2052c7150e26 0xbdc15f43599522)) (q (w 0xe362b0855286bb 0xe9e06d811f08bd 0x105e01180210926 0x2bc0108023074d) (w 0x2bea1d3c3790e2e 0x24193890f058e 0x1c74130800d0016 0xd72355c7370e46))) (q (q (w 0x8c439b804b0092 0x2d1c16880a48d5b 0x1ba426284cd14a2 0x364156862b0336) (w 0x47412582490e86 0x1ab417c812b0636 0x113c11880230042 0x1cc4525849d0e4a)) (q (w 0x241d3849f08ce 0x105c394800d0016 0xde438b8a87015e 0x1cdc391871d04c2) (w 0x1ab62e88670814b 0x29407b8a410dd1 0x105c394849d0e4a 0x119c5438731015e)))))) (q (q (q (q (q (w 0x241bc8717074e 0x2d22052c00d0016 0xbec164890f025e 0x1c8c38e80a50e42) (w 0x2456b40a58e6e 0x29f21d3c00d0016 0x11e434386c5806a 0x245404486a30d52)) (q (w 0x1c543898239064a 0x11cc12580a306f2 0x1c8c1308a870e62 0x294395871d0e6e) (w 0x1a8e16a873e8d0f 0x3400580090d0e 0x1a1e39b87230862 0x243e1698133064d))) (q (q (w 0x474355c1190d55 0xab406c8a41825e 0x26c48786870336 0x8c401180210496) (w 0x1c8c13083790e2e 0x2c00489d30e6e 0x1c745438731001a 0x195c2e986708d0f)) (q (w 0x1ccc22a84f70ca6 0x1c8c130824d02fe 0x1cc44e984730e6e 0x1c74052872b150e) (w 0x34005868705f2 0x4641ae490f8012 0x243c04d80d906bb 0x12c02480230042)))) (q (q (q (w 0x1a1c17c83790e2e 0x3400583a70de6 0x1cdc0cd82ad0012 0x2c14110490f8462) (w 0xb4c11c832d0206 0x1a8c11c4a438086 0x2c0048a430112 0x290e34e8431001a)) (q (w 0x4cc19180890471 0x29dc4de8a4294fb 0x1c54389869d14fa 0x1b14433469d8862) (w 0x1c54389869d0d06 0x2d0c34d468388e6 0x115422b84fb06fe 0x1a0c00080a3049a))) (q (q (w 0x1c943438301121e 0x1c5c38a8713094e 0x274c239826106f2 0x1cc4006800b0012) (w 0x1c8c052872b150e 0x1a2000c71d0e6e 0x244c11b468380fa 0x5c28e84d905a2)) (q (w 0x21ac1c5469d8e2a 0x1a0c34e84370692 0x1ac434d80eb0dc6 0x115c27c8a7b09f6) (w 0x1c4c00b824d08aa 0x1cc42398a4b0e2a 0x984052872b150e 0x1a7639b87230e3a))))) (q (q (q (q (w 0x175407b81e30589 0x1ba42a687330cae 0x2427b84f908a2 0xbe4025800d0016) (w 0x149426d873e8d8b 0x242b383c50822 0x9c010800d0016 0x15f458d490f8e62)) (q (w 0x75a2bec5dd0b96 0x57411b814d05a2 0x152c2be89e90b6a 0x219c02c86a50e12) (w 0x243c3838869070e 0x91c362845306ee 0x1c4c00b869d0146 0xe9c379863d0e2a))) (q (q (w 0x244e984730e52 0x1cac398800d0016 0x1cdc391871d04c2 0x2a1c00084b1073a) (w 0x7a4192414d814a 0x6220ebc2d1046e 0x114c43483810d7e 0x1c4c00b8a5309f6)) (q (w 0x8da168c4730e2a 0x75c168814b0d46 0x53412582490146 0x274c00087291496) (w 0x1cc4006800b0012 0x984052872b150e 0x1c6439b87230e3a 0x24543518324829b)))) (q (q (q (w 0x1c8c130814d0602 0x3400580090e6e 0x2ba449e414d8e3a 0x8c01084fb135a) (w 0x1b1429242d188e6 0x5dc5888249049a 0x219c52984d910fe 0x1bcc38a8713002e)) (q (w 0x24006800b074e 0x1cc4239815f1496 0x984052872b150e 0xe0639b87230e3a) (w 0xe04180817b0491 0x5340cd82ad05a2 0x1c5c11880010e52 0x1cdc391826106f2))) (q (q (w 0x34005800913a6 0x2943958a870e62 0x290406d40018e3a 0x8c010824b0136) (w 0x1c5c39b872304c2 0x2cc20a6c71d06f2 0x8c4025804905ee 0xd7406d42d18e6e)) (q (w 0x40a682f905a2 0x12c02480230042 0xde438b87370462 0x3400583a70de6) (w 0x4741ae40018012 0x3621aec04b0092 0x8416880db0c2e 0xd741bc87170046))))))))) (q (q (q (q (q (q (q (q (w 0x2c1d386f30002 0x1cdc1188009001a 0xb4620e85e68003 0x1c1c4f4837f11cd) (w 0xab430e85590c02 0x3400580090336 0x1d0c052872b0462 0x12c21aec7370002)) (q (w 0x1c6415583818d0e 0xe741cb842b06ba 0xde438b800d009a 0x1d0c18180a5150e) (w 0x1cdc391871d0002 0x9242a38452809b 0x72c2b387070c8e 0x2401284af055a))) (q (q (w 0x8c4010800d0016 0xc0c1bc871704c2 0x13f439b87230e3a 0x2a1c39880010e86) (w 0xd7623380a50e56 0xc0c0528a870701 0x1c8c38e80010e86 0x1c921c0c7250e6e)) (q (w 0x191a026c35d009a 0x186c02683a78b66 0x1cc427e835d0702 0x1c7400087430606) (w 0x1c8c54380a50e56 0x49c06d80d90e6e 0xde438b80210046 0xddc561404d823a)))) (q (q (q (w 0x92422985b30a8e 0x13411581c10c8e 0x1cc427e82610096 0x1c7400087430606) (w 0x1c8c54380a50e56 0x36c23380d90e6e 0x1c5c0108023024e 0x984479811d06f2)) (q (w 0x1c7400087430606 0x23ca026c7370e46 0x1c8c38e830304c2 0x15f600087430e6e) (w 0x5fc39983a70aa5 0xaac30e86fd0492 0x984006800b0012 0x1c7418183790e2e))) (q (q (w 0x1d0c27e87370e46 0x1cac54387310002 0x15521d3c57d014a 0x151c1ae87330382) (w 0x16cc229838106ee 0xe9c15686470492 0xc0c13082310afa 0x13f439b87230e3a)) (q (w 0x2a1c39880010e86 0x29623380a50e56 0x26c06c812f0d55 0x98401180210496) (w 0x1d0c18183790e2e 0x1cdc391871d0002 0x532026c0a5009a 0x1c8c00087430606))))) (q (q (q (q (w 0x6026871d0e6e 0x1ba2026c4d70871 0x2f44f3804d11ae 0x30406d870d0142) (w 0x340058009025e 0x13604d80230042 0x5dc0ce8ac90a81 0x28c38b82a10dfa)) (q (w 0x1ba446b872b0142 0xb6416b82430c4a 0x134193832b058e 0x1c4c0118017004a) (w 0x92439b87230e2a 0x1cfc38e824b0136 0x1ca4004800b001a 0x136000871b0c12))) (q (q (w 0x10e41b18a29010d 0x2840518b0f134e 0x1c8c38e8715002e 0x2be2052c0010e6e) (w 0x117c27b811f1282 0x11fc55e80a513ce 0x1ca4026873109b6 0x2c00486090e7e)) (q (w 0x1c8c0118021001a 0x26c000871b0e6e 0x1cea026c71d0496 0x1c6c02680bd8c0e) (w 0x181c38d404d8002 0x30c21e40c18002 0xd8c29e83eb086e 0x152c205886710fe)))) (q (q (q (w 0x1c5438980170a9a 0x1c7413680bc8187 0x438d87370e46 0x1d0a026c04d017b) (w 0x1cdc39183031682 0x1ba20a6c04d0e3a 0x25a426684d7137e 0x3400580090a1e)) (q (w 0xd7609286568383 0xc8415f85e50b66 0xc0c3a182f9058e 0x1cdc39182fb0de6) (w 0x24006800b0e3a 0x1ca42ce81c106f3 0x197c39f89e90c12 0x1bcc000871b029a))) (q (q (w 0x24006800b05f6 0x1c7402683030e86 0x24620a6c7370e46 0x19c44b486530646) (w 0x1cc417c872313d2 0x24005800d0e7e 0x1c5c09480da8703 0x8427b811f1282)) (q (w 0x136c39b87230046 0x1cc430487290e7e 0x1c6c30389d3029a 0x3400580090002) (w 0x195c2e88a14874f 0x136c23f8381074e 0x182439f89d30e52 0xbe4000871b0c0e)))))) (q (q (q (q (q (w 0x1c8c02683030e86 0x34005871d0e6e 0x1360a687310012 0x1ba42e885150cad) (w 0x188c31287390e5e 0x34005800912d2 0x284127414d858e 0x2b6c4b443818e1a)) (q (w 0x182439481c18382 0x1bcc39f83030e86 0x1c74000871b05f6 0x2c00487370e46) (w 0x13042c343a7801a 0x18942c782bf0dd2 0xbe426d863b029a 0x2417d86f30e7e))) (q (q (w 0x1ce42e8800d0016 0x1c741818743074e 0x10f639887370e46 0x10f42aac60913c5) (w 0x3400580010e36 0x194432b865f0012 0xc0c3a182f90ba2 0x1ce439b87230e3a)) (q (w 0x2439f8a15074e 0x2cea1d3c00d0016 0x1c7418187430cbe 0xe9c16387370e46) (w 0x195c2e881e2887b 0x1cc426d852709ee 0x119c39f804b087a 0xbe415e8323009a)))) (q (q (q (w 0xbec37983030e86 0x2c38e87370e46 0x18243948009001a 0x438d83a7058e) (w 0x27a42ce83788647 0x2439f83a70646 0x2c02191c00d0016 0x9241ad836300ca)) (q (w 0x14fc29e84390496 0x16744b48abd05b2 0x5c304872909b6 0x438d87150e26) (w 0x1342338323017a 0x1cfc39b87230e3a 0xde6006800b0012 0x341d3c9850e7d))) (q (q (w 0x1c3221ec0090016 0x1294247857d9666 0xc8c05e843d13c6 0x1c7402683790e62) (w 0x10f6006800b0012 0x1c4424a84ab0af9 0x2f41bc8731087a 0x340058009009a)) (q (w 0x115a1bcc3230e3a 0xac4050856d1262 0x12ac214872b0e1a 0x1cdc0138021092a) (w 0x1c74060804d08ce 0x3412183790e72 0x8c01280090016 0x1c9221ec0010e36))))) (q (q (q (q (w 0x136c398843d1202 0xb1c39f86090e52 0x2c00680010e36 0x2bc44f3457d8012) (w 0x1cc433d80a50306 0x1942e8843d0d1e 0x1cbc388835b06c6 0x10dc12582490e86)) (q (w 0x188431189010872 0x1c5438980170afa 0x2f41bc87390646 0x1ca438e804d08ce) (w 0x1cfc16b82d90c12 0x34000871b058e 0x1cdc39180090016 0x2c006873f0c6e))) (q (q (w 0x25e402640a58012 0x15f6304871a887b 0xc8c12446178002 0x278a30dc71d017a) (w 0x2c004843d0c2e 0x100c211443d801a 0xeb41d485230c3b 0x88439481a106c2)) (q (w 0x1b241bc82070c2e 0xc9c07f887f0dde 0x119c052832503d6 0x1cdc3918323009a) (w 0x10f41f58017017a 0xc8c38e82490e2a 0x67452741a1817a 0x1b2430b82210e52)))) (q (q (q (w 0x5c21e80ff10fe 0x81c19383790e2a 0x29419281a10c36 0x2f439b87230646) (w 0xc940f4853e833b 0x2f439b87230646 0x6721d6c0a50342 0x6760d083ad1246)) (q (w 0x84012856d0395 0x6844dc86fc8343 0xde439c861b02ea 0xc8c05283250426) (w 0x1c4405e87370e46 0x34004800b033a 0x1cdc5878722875b 0x13423380bd0646))) (q (q (w 0x1c5c24e89e6887b 0x2f4125809d0146 0x340058009009a 0x1cc204ec3230e3a) (w 0x127424a870d026a 0x1c8c006800b0012 0x299230dc04d0e6e 0x10240bb8479144e)) (q (w 0x2844c5824f08ae 0x2f438a8713002e 0x3044e9804d08ce 0x1c74006800b0012) (w 0x5dc33d40c18646 0x10ec29d835b034e 0x1a143538019010e 0x3040008713002e))))))) (q (q (q (q (q (q (w 0x85430b8729087a 0x27430d872b0dfa 0xc940f5819d0e22 0xc8c0528327075a) (w 0x119c05e87370e46 0x2c004871d009a 0xfac2924177801a 0x1a6c34784fb07ca)) (q (w 0x1c5c255873102ee 0x854394843d0182 0x1c4c00b86fd0c2e 0xc941d681eb0e2a) (w 0x1c4430d872b013a 0x119c0528327033a 0x340058009009a 0x1cdc39180bd0646))) (q (q (w 0x5d41508380809b 0x1342b681a103a2 0x674388861b0e56 0x29419283270426) (w 0x1cdc3918021004a 0x1c7405e80010e36 0x241bc87390646 0x952000c00d0016)) (q (w 0x81c192404d8512 0x2960a58236813b 0x1c5a04ec20d0139 0x1cac4ed847b164e) (w 0x119c006800b0012 0x3061898650817b 0xdfc0a2897308ad 0x8439584b50962)))) (q (q (q (w 0x3020bbc7250046 0x249448440c18cc2 0x67618c87210592 0x95412e80b10565) (w 0xbe40ce41a18002 0x183400081750342 0x3400580090dfa 0x9720cec2310e46)) (q (w 0x5d412e41a1832a 0xc8e2ea8742849f 0x195a1bcc65d15bd 0x126446b43818632) (w 0x2c447043ad8162 0x195c2f58652887b 0x2a942558176896b 0x5de000802112a2))) (q (q (w 0x90c39f82e31589 0x1c3413e86178e36 0x2c004802502ee 0x10c412f8023001a) (w 0x7043a1461b8c1a 0x1cfc16382f50c42 0x1c8c13b871b0486 0x2c00480250c36)) (q (w 0x12c0248023001a 0x8bc0e341c184be 0x1c8c1408719031e 0x40258021004a) (w 0xc2c560461b84be 0x186c00086878626 0x9ec30b469d8bba 0x186c34e89b10dfa))))) (q (q (q (q (w 0x942ee81c10e66 0x8c006800b0012 0x1e1a0e0c25f0002 0x1c6c121873f05c6) (w 0x26c437e827b15da 0x340058009004a 0x19ac000825f0046 0x73230dc0010622)) (q (w 0xa0438c8561031e 0x84012861b0e46 0xca230dc25f0002 0x8417c825315ce) (w 0x84c4d180010046 0x8401281d1039a 0x126423043298002 0xddc1bf89e70162))) (q (q (w 0x4006800b0012 0xd434486f088c3 0xe941d484070846 0xd842d384610a92) (w 0xca42b687251202 0x1c5c121873f058e 0xa04141871b0e32 0x2c004802504ee)) (q (w 0x146412f8023001a 0x260c48043298e72 0x1c9431181e10a96 0x15b439f82e302ea) (w 0x8a45728243038e 0xa1413e87190e36 0xca44f081770e1a 0x70439c861b0e0e)))) (q (q (q (w 0x340058009004a 0x97c02580230042 0x27820bbc60d0862 0x94141827d0c2e) (w 0x8c006800b0012 0x2afc00041c184be 0x7060e0871704be 0x18843a183190299)) (q (w 0x90c39f82f509b6 0x70439182770e36 0x2401281770e62 0x124011800d0016) (w 0x53612f80010096 0x15bc4f483a70e49 0x34004800b0ad6 0x70632c837882ef))) (q (q (w 0xd84194c4db086d 0x12b4392873f0e62 0x5dc0e0861f138a 0x9cc13a87190e2e) (w 0x3412f86070e1e 0x95a0bbc00b0012 0xc4c32e81c19396 0x2ca43a1817713c2)) (q (w 0x97c0a6873b0002 0x5360058009001a 0x5de000849f15b9 0x7321bcc4a5164d) (w 0x15c4395837f1322 0x9425384930e4a 0x1d0a1d3c5450042 0x149c27b84fd11f2)))))) (q (q (q (q (q (w 0xf8c097872b099a 0x8c01080e315ba 0x1c5c1bc87310002 0x1c3c13d871904fa) (w 0x18144e9825f0c12 0x34005814d13c6 0x26440e344238012 0x1c94395822906fe)) (q (w 0x108c2538493074e 0x9ec38c8021004a 0x1824387827d0e2e 0x278c30289d304be) (w 0x340058009029a 0x434389b08847 0x1824387827b0e32 0x5344f1860513a6))) (q (q (w 0x97c006800b0012 0xcec1d380e288c3 0xcee01180210452 0xdfc29589cf0e21) (w 0xf8c097872b099a 0x9c01180e315ba 0xddc1bc87310002 0xcec0e381750a9a)) (q (w 0x9413e87170846 0x1c3c13d87190042 0x1184383825f0c12 0x5344f1860513a6) (w 0xde6006800b0012 0x124c392837f0e55 0x5d42a68379094e 0x1c1c211833b038e)))) (q (q (q (w 0x1c64010802508c2 0x1c3c13e871704f6 0x18144e9825f0c12 0x2c004814d13c6) (w 0x9dc3914025801a 0x274c304870f004a 0x240a689e30c0a 0x1152012c00d0016)) (q (w 0xafc562414d89f2 0x49c090873f05ee 0x24006804b0092 0x152c383433b8016) (w 0x5d432b85b30baa 0x1d0c12b82550252 0x188c39780010c42 0xde6006800b0012))) (q (q (w 0x2b1c00083191589 0x24005873f06f2 0x136c4d34379801a 0x57c0418a5c874f) (w 0x1c5438980170476 0x10da211c35b02c6 0x10441e244618c6a 0x185e04f88688933)) (q (w 0x1ce43978661136d 0x2439f859d0b2e 0x4189800d0016 0x2c05b81a08c37) (w 0x186c59541a18002 0xa3c38786fd12b6 0x340058009050e 0x1cfa30dc3790002))))) (q (q (q (q (w 0x340058009059a 0x9444e38548859b 0x144422d845f06ee 0x27e439142518002) (w 0x682343c7210c36 0x1a2609a832705f2 0x1c9401980b714d1 0x9443448731092a)) (q (w 0x1c3430487290a8a 0x2bfc343871b0516 0x241bc80010dfa 0x1c84166800d0016) (w 0x1d0c012861b0e46 0x682128c7210c5a 0x94400085450632 0x2426d85548343))) (q (q (w 0x108a128c00d0016 0xb362a0890707d2 0xaca0d0c1a11655 0x128c25284238c12) (w 0x2442251c4eb07c6 0x30a252c37f06c2 0x69c0d48161042a 0x32c04f81311476)) (q (w 0x1c543898017018e 0xf3a343c43b06b6 0x1ae429e83df0af6 0x28ec433835b0696) (w 0x15342a4809f02fa 0x1c54389801708ae 0x2c00486fd1172 0xf7e0d0872b001a)))) (q (q (q (w 0x1c5438980170c2d 0x13a4539853e8af7 0x3141b1819f0262 0x1dc21c843b0d0e) (w 0x5c43388690d7a 0x5e42bd87150e26 0x186c391802502fa 0x2c00486fd1172)) (q (w 0xf7c0d0872b001a 0x68c5368540833f 0x1c4c00b8219042a 0x56443441a38e2a) (w 0x68c19581a50422 0x314064808100ee 0x9438a8713002e 0x2437e861b0e46))) (q (q (w 0x684395800d0016 0x8640b081a48193 0x1d0c59c87388423 0x4c406185c70b7a) (w 0x22e422a84f70192 0x1cac2a585b307be 0x1c340cf82110342 0x2437e85190972)) (q (w 0x186c391800d0016 0x142459c40c3804a 0x16f43a187390193 0x1cfa108c5b30b8e) (w 0x2fc0d1843909ca 0x15ec0ac81a7034a 0x67c2a580c30422 0x9438688b907be)))))))) (q (q (q (q (q (q (w 0x2437e861b0e46 0x12e428c800d0016 0xb3205fc1a10e56 0xa2c387895b02c6) (w 0x128c39480bf0187 0x1c8c1bc80250002 0x2c00486fd0c36 0x30c00040bf801a)) (q (w 0x186c3918379004a 0x3400580090dfa 0x2405f8afc8187 0xc2205fc00d0016) (w 0x108c1bc419f919e 0x69e16a82368347 0x68c1458ad90e1d 0xde401280010e7e))) (q (q (w 0x278c37e861b0e46 0x1814004800d0016 0x34005800913c6 0x1c3c50e870c8347) (w 0x94000828d0532 0x2c00486fd06f2 0x193a108c1a3001a 0xf1c2b985f70bda)) (q (w 0x1d0c1ef83770786 0x8427b84fd09f2 0x12cc3988545004e 0x12943888431017e) (w 0x68c10880c30e1a 0x2c37e81a10e56 0x14a210ac00d0012 0x1c4410a845313ae)))) (q (q (q (w 0x1c342598135094a 0x68c21882110186 0x9c01080bf0e62 0x2437e861b0e46) (w 0x684395800d0016 0x2c0048b02817f 0x22e402c40c3801a 0xb5405281870d86)) (q (w 0x15342a4820f0e7e 0x1cac250872506fe 0x1c4c0618b1d07c6 0x1c8c01282450e2a) (w 0xa24387819b0c36 0x240008379017e 0x1532061c00d0016 0x1cac19d837f049e))) (q (q (w 0x1cfc16a88ed05f2 0x30c39882950e1a 0xde405f82890e1e 0x2c004800d0002) (w 0x686392861b0e46 0x68e289839908c9 0x42a281a1016e 0x144c22f41a1801a)) (q (w 0x8460008491016e 0x13dc27e86570e85 0x16cc1e284110a52 0x6d42a6854b06ee) (w 0x9c010825d02ea 0x1c3430d8723026a 0xde400080bf052a 0xcec00680090016))))) (q (q (q (q (w 0xbe40d082110e56 0x1c8c39f82d511da 0x1c3c14a870d0c36 0x41bc80bf0512) (w 0x1cc4006800b0012 0x340058afd0186 0xdfc4ca40278012 0x9448186ce8187)) (q (w 0xa5438680270e52 0xa24387861b0e46 0x2c0008379017e 0x14fa013c009001a) (w 0xa3c37e81630c6e 0x2c00483790002 0x244f0873f001a 0x58c11b800d0016))) (q (q (w 0x944f0828f0dfa 0x34005800106f2 0x158446f40bf8012 0x1bcc07b88dc8343) (w 0x189431387430dd2 0x3400580090c42 0x8c418f82f70002 0x2fc39f804b0092)) (q (w 0x2fe004800d0016 0x14fa108c2db046d 0x1bf40b0873f0b52 0x405f871b0512) (w 0x34005800906f2 0x1c440ba88f4842b 0x2c0048a13034a 0x9442954219801a)))) (q (q (q (w 0x10442148731026a 0x9c399855f0bfa 0x2fc38d82870e46 0x1552127c3790002) (w 0x1504127872506c2 0x1ce42e782190426 0x1cbc29f858f0b3a 0x274c14486fd0c46)) (q (w 0x2fc38d8025051a 0x2439f83790002 0x9c399800d0016 0x278c05f857c8433) (w 0x1cfc10c853b08c2 0xb36006800b0012 0xc6419dc50f0cad 0x9443a186f30e62))) (q (q (w 0x2431d86210c4e 0x946000800d0016 0x87439c85cf059a 0x188c39780270e66) (w 0xa1c39182890dfa 0xde400080bf0e36 0x3400580090e7e 0x173c115824e87bf)) (q (w 0x12c2c7859d0e72 0x2fc38d8289050e 0x9c399800106f2 0x94431083228457) (w 0x292430e83a8849f 0x21fc39286ef0066 0x16742d3853b0456 0xf7c55889f5049e)))))) (q (q (q (q (q (w 0x5c311872f0432 0x1c8c01387330e2a 0x1c6c14486fd050e 0x941bc8001017e) (w 0x2c006873f042a 0x1dc43b40338012 0x10e40ac836306b6 0x1c4c00b853f0a7a)) (q (w 0x85414486fd0e2a 0x4143872305b2 0x2c006873f06f2 0xcc30487290012) (w 0x18e416680bf0e36 0x2c004873f0066 0x13dc22c4017801a 0x1cac32b83770136))) (q (q (w 0x6742ea855b04ba 0x2a7c0d2872f02ea 0xc640138733043a 0x274c01289090de6) (w 0x58c14887230532 0xa2c38782950dfa 0x41bc80170e2e 0x96004800d0016)) (q (w 0x195c17b812511b9 0xc6401287390ba6 0x9c399804b0092 0xa644e989090de6) (w 0x1bf40b182910e46 0x1c5c145870f052a 0x2c0008379002e 0x2c5718009001a)))) (q (q (q (w 0x105a00bc009001a 0x276c24587170162 0x24398860513a6 0x134c000800d0016) (w 0x244f183e30e7e 0x5c233800d0016 0x11ac5758716804b 0x340058009090a)) (q (w 0x5da013c4670002 0x11a438b89e70532 0x3400580090902 0x2cfc39840338002) (w 0x12601280170066 0x1bf40b184331285 0x11b44f38add052a 0x121c38b800108ce))) (q (q (w 0x1244e98017004a 0x96006800b0012 0x2f2024c52d0785 0x278438c871714ea) (w 0x2413b827b04fa 0x8c010800d0016 0x8612f84670002 0x1cc438c866913c1)) (q (w 0xcc13c82750e22 0x5dc394870d004e 0x3400580090c0a 0x8439d825f08ce) (w 0x242378b348047 0x8439d800d0016 0x2b7a011c0230e56 0x9cc38c8af30ade))))) (q (q (q (q (w 0x1c443988aa50e46 0x181439480270066 0x8439d80230e2e 0x2c004802504be) (w 0x8600b8467001a 0x274c38684870aa9 0x1c6c1bc828d0516 0x2c00480170042)) (q (w 0x96a000c001001a 0x57411d4009851e 0xa3c18589b08017 0x5840ac8876801b) (w 0x152a010c53f002f 0x21fa011c17d14aa 0x28ec43381a503d6 0x115c2048454804b))) (q (q (w 0x840118024804f 0xd6c43a4021802e 0xb5431d402586c6 0x12e2ea855a8067) (w 0x2a02058c267046d 0x84c0e540bd8506 0x5de0fd822e817f 0x36a0cec3ef07b1)) (q (w 0x2b2c21c4215894e 0x45c08682c08433 0x93e00088888457 0x123202ac00100a9) (w 0x408542518002 0x5600080148217 0x286a13ac001141d 0x450842798002)))) (q (q (w 0x60008aaa8523 0x842166c34908a5 0x86c34c421182ca 0x1e744f9879a8647) (w 0xde63c287a90f32 0xea609984dd0a4d 0x921efc2610491 0x294411b84611496)) (q (w 0xf8e13b82d50066 0x102600f801d0a85 0x16c220bc3d30b15 0x26843e344238ac2) (w 0x87a219c7f50fbe 0x4598d96 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,999919526484476058),(3,14794586003383372529668),(4,7121298996997744017558),(5,30789882634260),(6,1040437629345521833),(10,13020446866),(11,1541626550355567458638367574507524),(12,145140366901257),(16,140209296686012104765858006526542892548100),(17,463901551099191332),(18,1724175668055445663579429754945540),(19,48384350740502),(20,145140367032329),(25,563009333223759925),(26,145138219417609),(27,12396644407632502292552),(28,13423018121),(30,11275534473),(31,13423149193),(32,12080996517),(35,15089778950057228369924),(36,557140423262763411513529344136),(37,1148547113099509926),(38,855784546662424742),(42,13691617436),(44,1824000733125672966),(51,1270064574820999191),(54,98966449619093),(55,954869236425367636),(58,270246767524782099),(63,562980743303897113),(67,10182836931263069331474),(68,10182981046451145187346),(73,237708063293524587013294129158),(74,954848893111279762),(75,954862087519248530),(76,954862087519273109),(78,292766964886396967),(82,270246767524896803),(88,544968543952085028),(94,4464548950739855573017),(95,8560050449808729636913),(96,1148550412104114359),(97,3800466178381707927625),(100,1148550412104376539),(130,48384216375325),(133,1071985916682657962),(155,193137990638882245914814185478),(156,3579091737047499776021),(166,436899197540294678),(175,292764765661798441),(179,10773132750418941878306),(183,94569275629730),(184,98967590576290),(185,98967590600869),(187,131954281783473),(195,10846928735012546469922),(196,10847144907794660253730),(206,119860392140994),(207,311984466277949306299178156038),(208,1085498367583641769),(209,8486488680435711230102),(211,562985691307745316),(224,1153061705091580087),(225,103913848504373),(226,1013430327178879174),(234,211693924048470051),(235,292768064398073901),(252,130857655943341),(264,68723235266605),(266,64382716206256697879199880),(268,1866199586675087462135693534347268),(271,11215908654132681343016),(272,11216124826914795126824),(277,995399983804268701),(295,1071985916615409820),(296,132507057873052),(314,1085498367852232860),(316,1071985916682657955),(319,819747501359243321),(328,8892402629444485013660),(358,423386749323485251),(359,265743167897444377),(360,508967237542551600),(367,1541621604640814286542195166150660),(368,2515206977083842388215272709423108),(376,105565801365684),(377,14228742341),(401,18776927656597554358993982321447714820),(404,563003285641535556),(413,140203706294462),(428,188180185631259202587132502020),(430,140203706007707),(434,11953868503918762827842),(439,112163609419970),(440,116561655931074),(441,116561924366530),(442,116561924391109),(444,69520319015335080343437364),(448,1148548761762881719),(452,12027664488512367419458),(453,12027736546106405347394),(454,1085498367583527078),(457,104466155388989),(464,3579091739247060246597),(467,563003285574426692),(468,3579091737048842248221),(470,1013430327111508121),(495,292768064330965030),(497,20771641833508919099024031002103169028),(516,884741),(523,1062978718434615466),(524,508967238213673033),(527,12953510041),(528,12396716465226540220488),(529,8744806156658789417129),(537,7084387493899038818342),(542,7932969249239876427929),(556,14905257468874591666216),(572,1751943139087745030),(588,8560194582591139020881),(602,1148550411768807614),(620,118780540864369113610452996),(713,14942204997467551956996),(714,4169401061505099178013),(716,7181344845),(751,34156250072220786166644772),(825,14351864145614343290884),(826,414379000178581529),(827,14499438098204019703812),(828,1541621601013594069809542570573828),(829,14647012050793696116740),(830,14794631044877875544068),(831,1842015131635154950),(833,382835107129638931),(834,3252489),(837,14315015698961427202052),(838,122608298721467),(839,14610163604140780027908),(840,1805986334616190982),(841,65289410679062857581273236),(842,3186983),(843,391847256133115929),(844,193141617416390629397702426628),(845,1783468336479338502),(847,3219749),(848,3187039),(851,3252501),(854,77682892866741631346016448),(855,3186971),(856,3219739),(858,14765744330),(860,3219787),(861,3252517),(862,3219805),(864,3252519),(870,3350833),(875,106663500726409),(877,3252549),(879,3187015),(881,3252551),(882,106663500726289),(889,873800593164091450),(890,1947341606001797778061369811271684),(892,77380144655277889508679840),(894,873790697559441448),(898,2515296122368746694291070814126084),(899,1035934577795940454),(915,70125667467947571359850649),(927,106663500726396),(931,65289410679062857581273238),(951,139650460000314),(957,1008923974476701785),(963,17047175293),(965,864790095776915513),(988,923343489412268188),(1072,1117015867253227609),(1073,864791196093849657),(1074,1008923977697927257),(1075,1765453937969856518),(1076,2089303612203088261581132468895748),(1077,255039224581488759048977383428),(1078,1040453574143418569),(1079,869299194237984922),(1080,277323052425806766474067574790),(1081,7453367418514316132439),(1084,1062978719374139562),(1085,947885127744362360206465014053145063809138692),(1086,62129588461606),(1087,14499483139698522718212),(1088,15033426016),(1089,15034171488),(1090,17047486560),(1091,103366643761307),(1093,15033917536),(1094,140203706212542),(1095,60480052453449),(1096,463904850238169129),(1097,140200350539930),(1098,1071985918763180234),(1099,391847256200241177),(1100,106115490078874),(1101,999920078253678739),(1102,140203706212539),(1103,120960977461402),(1104,990912327162749082),(1105,81919791005781),(1106,2089303614319446410256819423412228),(1107,7584178244),(1108,60480052191273),(1109,1148554810352320734),(1110,1071985917487964323),(1111,5704851492),(1112,1040449725718405270),(1113,3800425643785031548936),(1114,1472719962190774278),(1115,1044962121573015718),(1116,56630755123279),(1117,5),(1118,1148538315932745878),(1119,1013431976647631002),(1120,1058467972921188506),(1121,77380144655278989020307616),(1122,120410953269398),(1123,1148541614467752086),(1124,869299193969549462),(1125,1148524020402397338),(1126,5906276357),(1128,77682892619015061048082582),(1129,8389533732),(1130,2498843),(1131,1013430327178879126),(1132,13355565159),(1133,1085498367583903945),(1134,1148521271623344282),(1135,1071984270166646953),(1136,869297544769233046),(1137,69826572509222),(1138,8265136757100646998196),(1139,69826572509254),(1140,572019281593229374),(1141,986392784549527699),(1142,3578961118364319522841),(1143,999919527357014163),(1144,1148554810352296158),(1146,1085498367583789222),(1147,981901275388715101),(1148,1153061707239137463),(1149,121510263562434),(1150,140754602934465),(1151,869299193969451174),(1152,7248453705),(1154,463922444571959369),(1155,46734143561769),(1156,544971292999589924),(1157,11208081511),(1158,16040386663),(1161,292764765124861984),(1162,30790016966703),(1163,60755311598650549368701076),(1165,16118471665027722502496899308154044420),(1166,56629546901545),(1167,292766415130648598),(1168,3210026235240592629785),(1169,7248388169),(1171,1148539963521687590),(1172,77378373745326066475860128),(1173,508966138030923824),(1174,508967238280945737),(1175,8634076146023561388179),(1177,9445737374571818320048),(1178,3579082731499056455760),(1179,50583441154121),(1180,508967238280683561),(1181,423386749323370521),(1182,544987237797502998),(1183,83019436851287),(1184,4464548966684787482649),(1186,7969930299079092404295),(1187,4563836969),(1188,109407715917911),(1189,60480052191267),(1190,3579091739248066535445),(1191,544986138151395353),(1193,32989107363881),(1194,414379549934395421),(1195,382836758209134617),(1196,1941572),(1197,7248191529),(1198,131954281685163),(1199,16040648807),(1200,1153061707440644286),(1201,62129588461638),(1202,9372026983113165684938),(1203,61026653888559),(1204,68727060791356),(1205,8389533764),(1206,8191327264448214138935),(1207,7584178212),(1208,1613932),(1210,463919145969852438),(1211,17115575208504905251154860534378053636),(1213,4169401058205624746052),(1214,34155954870290006558711876),(1215,34155954870290006558810185),(1216,58337681405927365620793497),(1218,68727060734025),(1219,1153061708111864030),(1220,68727060938832),(1221,544987237797257241),(1222,544971293200932886),(1223,508966136890007593),(1225,77078171666487937311948987),(1226,436899197540294726),(1227,15705137349),(1228,140754602877118),(1229,1053941830084010149),(1230,140754602934455),(1231,53332488659017),(1232,292766415130648614),(1233,104465954168985),(1234,9187383865151929393302),(1235,436899747228983364),(1236,1157531219791372454),(1237,423386749323583567),(1238,436897548205678624),(1239,391853304453718041),(1240,1040435979876753577),(1241,116560313409685),(1242,17047388244),(1245,1703910595355922394420617379184644),(1247,122060556427451),(1248,1144020968852832382),(1249,14228119636),(1250,1153058407294771353),(1251,140202632265839),(1252,572010484896292886),(1254,968380035307602103),(1256,508965588677877833),(1257,1116999371088609400),(1258,15705210964),(1260,119860995530836),(1262,873798394140835894),(1263,1148548761561784510),(1264,873803891698974784),(1266,90713736282165),(1269,463922444504834121),(1270,1058450378654703779),(1271,7248125993),(1272,436900846740365337),(1273,463906499706937385),(1274,3578961117264002490393),(1275,1058466322244468931),(1276,35738087759913),(1277,104466222637207),(1278,119859250700378),(1279,14631256189),(1280,8043600154838470156311),(1281,1157557611157856458),(1282,9371981917425580884038),(1283,131957099831405),(1284,15705260157),(1285,15704998013),(1286,1085498367583789254),(1291,128657222770774),(1292,279803768318201326599630012420),(1295,8043744303012364673108),(1296,50583441154125),(1297,53332220223565),(1298,53332622901265),(1301,4169256928723025174569),(1302,1008922878186037335),(1303,8855491107651666583633),(1304,508967236401635369),(1305,2679109),(1306,4169256928723025199145),(1307,4612122919274195558473),(1308,941305654743367768),(1310,999917878961954969),(1311,436899747094503449),(1314,1085496718383702214),(1315,62129789739085),(1317,382841706212925469),(1318,1071986469458256035),(1320,414379549934395411),(1321,1349327128194097638586099159381420941080838148),(1323,30789882683409),(1324,3578961118364252413977),(1325,79791760677936261377589272),(1327,102266125508775),(1328,1081705935646520989771220476756733326664974340),(1329,17046667323),(1331,164712784203381057282023166198836585611268),(1333,20106541040451789218996968529527357444),(1335,499951241590923343),(1336,2080827),(1340,423386749323091987),(1341,118478309418473755217362950),(1343,9371909829042063024217),(1345,37782510824075525962006553),(1346,123159329726664),(1348,8388976681),(1349,436897548071247901),(1350,14647093112288856678418),(1351,128106796474565),(1353,13624737989),(1354,60480052076579),(1355,999917328266616985),(1356,12433447803443052937220),(1357,5906292743),(1358,7584202769),(1360,982950083301467676342885597188),(1361,77380144857966262831554733),(1363,70125667436420724566597785),(1364,30790016950294),(1366,15033409632),(1367,1148521271623344298),(1369,104466155413658),(1370,126458200121541),(1371,75264524574546076341141640),(1372,463918595274367001),(1373,7248191533),(1374,68725651284013),(1380,1724175665335251888982071854546948),(1382,1866199586674497094258944697745412),(1383,1148554809076883643),(1384,1153061708111863998),(1385,60480052453455),(1386,423386199433338905),(1388,562985691307745321),(1392,106663500726399),(1398,140754602959038),(1399,122608164495530),(1402,32946623181771707779555348),(1403,571992890562502694),(1411,1153061707440677054),(1412,4169450585156001128495),(1413,999917328266371222),(1414,414379549934460957),(1415,3247009798679496687645),(1416,48384216539213),(1417,544986138285875220),(1418,121501941145620),(1419,544982288182976537),(1420,636359517837179882269350068360),(1423,17114603713),(1424,8818602135206086820027),(1425,140202498285770),(1426,140754602909886),(1430,8781695141205104722082),(1431,9187564034978299257016),(1435,563003285439946777),(1438,140754602934459),(1442,292768064330965014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1846902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248a230c3910aad 0x1284298446f8b4e 0x45c02a44818852 0x3d4262448587fe) (w 0x1c2a251c513091b 0xbac02a44a58cfe 0x77c2c544d385d2 0x155626d8acc8a5b)) (q (w 0x296a2adc483126d 0x21a423c81590d02 0x2842a5837f12ce 0xcf20acc24d0146) (w 0x54c083816f035a 0x90c12a82bd057e 0x41e027830b050e 0xc2c083810910dd))) (q (q (w 0x42607c84c8820f 0x10822bdc6ef0841 0xb5411c457d9532 0x185e16e82368bdb) (w 0x95a30dc0f90585 0xc9230ec25d036a 0xf5c261466983d6 0x101420685e28d0f)) (q (w 0x1a762068a6e8d13 0x140a351c28f1361 0x1792352c67f0dfe 0xc8a2d2c5a50436) (w 0x3fc1934323842e 0x1afe249845e8d57 0xe620a5c14b0a7d 0x7b429f46c586a2)))) (q (q (q (w 0x1ba62d0868a8d9f 0x14aa386c4691391 0xf22387c3eb07ca 0x23d2388cab7156a) (w 0x16442f147138ba6 0x173238bc41d0e2b 0x136c2ad45cd894a 0x1c6e489853e8e33)) (q (w 0x10e238ec5bd043d 0xc3c32840818102 0x1744391c6610e43 0x1ca62ce895a8e4b) (w 0xa8425380910d25 0x1cae0c582548123 0x90a397c1df0b11 0x55c21f873180e6))) (q (q (w 0xe0c2a4443f86c2 0x1cce0a8816e8707 0x69a39bc31904a9 0x98411b41a784ee) (w 0x209a39dc2d50e73 0x1c3640c885f0e1a 0x1f3a3a1c47f0651 0x9cc0af48758c4e)) (q (w 0x4de02e813682bf 0x92434c02f10d1 0x7400b4025803a 0x7600d8554802f) (w 0x73a2aac59b1575 0xec0e8459b8076 0x222632d864e90ef 0x125c286812708bd))))) (q (q (q (q (w 0xdca467c65b12c2 0x23ce1e383c907ea 0x4a412e48f58736 0x243e32d8aec9207) (w 0x24464d288a90f29 0x2446488888f100d 0x98448888970f01 0x49c08e87f50f8e)) (q (w 0x181c3d78315063a 0x16cc17c88cf104e 0x233e32d812b0c9e 0x243a488c6310fbd) (w 0x225a467c849119e 0x18bc41a491984c2 0x248e23489048c5f 0x98c0b185df12b5))) (q (q (w 0x22944e2854b0f2a 0x1cf449d84550f02 0x248c40384690ed6 0x114c1c3838509ee) (w 0x201a2efc46909ee 0x27cc3ca89c512fe 0x1fd43ef89190f02 0x194c17c83150636)) (q (w 0x20d22efc4690bbe 0x116c28889198c66 0xd8420e83a506ee 0x127c4e2880708fa) (w 0x1f7c17d8a590f02 0x266418a831b0fea 0x181c3d786051032 0x181c3d785df104e)))) (q (q (q (w 0x1f7a492c6051032 0xc5418d87f50592 0x24c630387af1332 0x24943ca826312a5) (w 0x20642ef88271262 0x177e30387af0c0a 0x194c2d9890b1205 0x215c2ef87c70ca2)) (q (w 0x240e42488cf1082 0xc643fa89f90fbd 0x1ebc3ca89030626 0x215c2ef87c70c0e) (w 0x240e42488cf1082 0x240c14b831d0381 0x210442b85df0f8e 0x23c20e0c849119e))) (q (q (w 0xc6c48845df8256 0x18ba2efc5df10a2 0x1744481c8510a2a 0x7042ef86510ca6) (w 0x177e08982f68383 0x37408582bf03ba 0x2b5431987810fbe 0x47c28a8125106a)) (q (w 0x181c12b87c709ee 0x24fc48186051032 0x181440c882708d2 0x1e02481c4f71082) (w 0x145c4814911947e 0x1844309864d0c92 0x11a4229464d8cba 0x24964b688269207)))))) (q (q (q (q (q (w 0x240e17c82611206 0xbe448184f91249 0xddc130895f0cae 0x133c51e89109207) (w 0x209c23489949223 0xddc48187c71222 0xd5451c83c09207 0x27ac4038469134e)) (q (w 0x240c22d882709f2 0x1ebc3028819099e 0xfec27a49038c0e 0xbcc26584c3021a) (w 0x2496234897e9223 0x13d2498c3ed085d 0x132c261810d07ee 0x9cc0d549439262))) (q (q (w 0x9401d8795043a 0x269c5288781010a 0x1dac3a78a3f0872 0xc641384690062) (w 0x1334018812108bd 0x1ebc40c84cb0986 0x195a018c7f51082 0xbec4764273824e)) (q (w 0x2bc16487c70f02 0x161411587df016e 0x13d41ed82730c96 0x181c3d7860507e2) (w 0x117c32e87f51082 0x484262422b8c22 0xd441cd845f0456 0x181c1e083cb0062)))) (q (q (q (w 0x240c41a89431222 0x184432e87f510ae 0x212432688410c1e 0x181446781c10cb2) (w 0x116c1bb83a48063 0xd8420e8925104e 0x1934018880708fa 0x70432c861110ae)) (q (w 0x212440c88cf1082 0x48426540318c0a 0x203c26b882a8383 0x11f44bd422b91ee) (w 0x1894418464d86c2 0x9ac17d8a82919f 0x1e743cc87710f36 0x1e6609386528ee3))) (q (q (w 0x1f2a3cec6270f95 0x1f6a481c79b0066 0x254631389258b3a 0x1e224b6c04f09e9) (w 0x1ca43c4497382c6 0x11a449a49798fb6 0x25ee31287a4926b 0x1eaa4c1c3f107b5)) (q (w 0x12a41e049918c46 0xd3447d49958ad2 0xa9c01e8ab70792 0x12a459785310552) (w 0x1eba4ccc5690852 0x1c24dbc6070c46 0x7324dcc0b501ea 0x14544bd49bd831a))))) (q (q (q (q (w 0x2726095865092f7 0x272e094812b04ad 0x1ebc310897b0f61 0x29c00a497b8c0e) (w 0x1eac5908656939f 0x189c3cd897b136e 0x18943d286210f62 0x1ec418d86070f5e)) (q (w 0x1ebc31386210f36 0x6fc01e497b8c0e 0x49c03841bf8e22 0x26de05a80148e23) (w 0x11e24ebc1450a71 0x18ea4edc68b1612 0x59a355c2d90d56 0x1a24f1c17f0306))) (q (q (w 0x10542f149e780f6 0x27ae2de886893d3 0x283e04680ab01b9 0x16222cdc56d0b35) (w 0x3c41614a1183ba 0x285609184c49427 0x159c45b4a1b8256 0x1ec0728068916f)) (q (w 0x131250ec87f0cee 0xf5402a84ef01de 0x28a61a883d8944f 0x18b4310830b0fbd) (w 0x28ee2e882749473 0xbec520c26d12ed 0x29260f0858a9487 0x215c527c62110b1)))) (q (q (q (w 0x1884315883494ab 0x217c31288368c57 0x13f449d4a5b8c56 0x1cfc31089c094bb) (w 0x29a6181864694cb 0x2412536c4f10991 0x4ac3464a6f88e2 0x29ce09088bc8d1b)) (q (w 0x4e42be4a758996 0x7fc0b8457d8a4a 0x25d623b897494ef 0x29f627984f100a9) (w 0x59429f81f1046d 0x4041f4868e9503 0x2a1e11b823b0a82 0x2a460ee80f100a9))) (q (q (w 0x20ca54cc2bd057e 0x19a254fc83f099e 0xc2c12a466983e2 0x2aae312881c954b) (w 0x2ac617382e500a9 0x1ed249ac4cf1269 0x1dca3dac28304e2 0x1dce3da877704da)) (q (w 0x130c07883d500a9 0xbb402a4777898a 0x17d410242ed85de 0x11b422b42ef8bf2) (w 0x1ed62858a268bf3 0x193a513c51708c9 0x188c4014ab78ce2 0xf5c5244abf900e))))))) (q (q (q (q (q (q (w 0x2b0635d868e9493 0xc9a561c30b057d 0xe5400a4ac585aa 0xe362e9838c872b) (w 0x2b1e18e80ad04b5 0x2b2e18e80b304b9 0xcea563c295158d 0x2ac038433b863a)) (q (w 0x2b5e17983c4959b 0xc2256dc2811469 0x1b1c10f43098daa 0x4cc09a83588dab) (w 0x2b7610e892a86b3 0x195a56fc0b508c9 0x11cc2294ae38baa 0x5ac4de4ae589f2))) (q (q (w 0xf141f68352937b 0x265c2644ae786ce 0x259c45a838895d3 0x5fc2a5840b02b2) (w 0x8a42b081ce82b3 0x210c2838828916b 0x275a575c47f08da 0x135c4164aed8cd6)) (q (w 0x4841624af19092 0x134c5094af3824e 0x1541ea82749427 0x2bee435824895f3) (w 0x216a379c6270de5 0x2bfe4278afd8c46 0x2112580ca070a79 0x229c4104b038c46)))) (q (q (q (w 0x18a44284b059046 0x214258ec85f1637 0x2172593c85712de 0x2172594c84f0c52) (w 0x214a53fc84314fe 0x20a2595c6210c46 0x2cc6421881b08d2 0x216441184fd1079)) (q (w 0x1e5c39487b09667 0x209c27e8840966b 0x251c3d74b3990be 0x55c2a049478f2a) (w 0x2cfe31088489677 0x217c40d83291085 0x2d0e31087949683 0x2c6a2cbc59712b5))) (q (q (w 0xebc22d4b1b8c42 0xc4c55b4b47877a 0x1eac4e8879e956f 0x21423cfc7a90f46) (w 0x2c043d1c857114e 0x2094238883e8f53 0x2142402c865100a 0x282c412c7df0c62)) (q (w 0x2196575881a907f 0x1f743e78b170ee9 0x2c0631687de95d7 0x2cac58e4b498f0e) (w 0x21442c88856963b 0x274442b4a07940e 0x201c4288849104e 0xebc1a683709697))))) (q (q (q (q (w 0xee41fa8374869b 0x1fd44fc8794875f 0x2d3e3ef8b4d8f5e 0x18c63f0863110a5) (w 0x18c431686290fb1 0x1f6623e881e8c63 0x1f6a5a8c2d51455 0x99c3d84b538c4e)) (q (w 0x189c42d4b558f92 0x25cc3cd4b578fba 0x19bc2ff857096b3 0x1ebc1648b1696b7) (w 0x1fb44e887f096bb 0x1f7a3f1c7e70fc6 0x48423247ed94c6 0x214c311885e96bf))) (q (q (w 0x2d8e313885e96c3 0x2d9e5a48b658fc2 0x21745b4c62110b5 0x2db611c87b096d7) (w 0x10da59acb3510b1 0x209c42d8b6f88da 0x2cec1024b719032 0x2dce09184ca9677)) (q (w 0x2dd64208473104d 0x1fd442489f30f29 0x118a5bbc7df0f8e 0x189c3ee44638382) (w 0x2124448879496f3 0x9fc3f94b7b8f8e 0xbcc5b9427f8f16 0x2f616a80bc8f17)))) (q (q (q (w 0x2ddc1bc862712f1 0x286c222878a86f3 0x1fce3b787de8f17 0x275a3c5c12b0f15) (w 0x1e7c3d649d78cc6 0x1eb627780548f3f 0x22425b9c3d716e5 0x12ec4b24b7784de)) (q (w 0x17662ec858896fb 0x144422d4b7f83ba 0x2e0e34b87809703 0x217c3d880bd0f05) (w 0x2f6421885d0fee 0x2e1642c896b10bd 0x21325c3c1dd0b15 0x2e2e42b8b898c46))) (q (q (w 0x2dbc42788a710a9 0x229c4094855960a 0x1e9a42ac855102a 0xbec5bd47718ee2) (w 0x1e543e387f504de 0x23ea3d3c7df10b6 0x58c3d748a789d6 0x1f7c17f87f4960b)) (q (w 0xdbc1fd84c296f7 0x123c46b4b8d9526 0x21244828806971f 0x145425a4b91904e) (w 0x293400a4b938f16 0x2e5607780f500aa 0x2d9a5cbc1db0b15 0xbcc35a4b939726)))))) (q (q (q (q (q (w 0x24942a14b9991f6 0x18243f68a7116b2 0x150c28a8ae28a87 0x1e2c1aa85731732) (w 0x29b22a1c83f1726 0x2a4c1b78b8d024a 0x1f5a1b7c5671732 0x21242a58a938c4e)) (q (w 0x2e660aa81750a96 0x15400a8b9b82d2 0x16cc2c280ef01ea 0x1e2c26184c50cae) (w 0x2e4c2b8891106da 0xdbe41f854306de 0xdba2a1c9510c75 0x5521b7c911088a))) (q (q (w 0xdbc5b3495182d2 0x2d245c2436f8a2a 0xdbe1b78b66973b 0xef41dc81190a65) (w 0x229c2848b8d098a 0x229c1aa8b9c914f 0x1f7a1b7cb9306de 0x20e2453c62d0c42)) (q (w 0x1ac00a4b8d89b6 0x10ec08184369727 0x2b065608166973b 0x2e7e2a0853d0b42) (w 0x202a575caeb0f35 0x1f525d0c81f09b6 0x28943b24ba38c4e 0x2e9e2e88654974b)))) (q (q (q (w 0x1f043e189d10f75 0x1f423dbc7b70f8a 0x3bc02a47bb8c4e 0x179c0f585e28f83) (w 0xe415781c693a3 0x20e444787fe8073 0x22e40c280589753 0x1fda5d5ca9b0a96)) (q (w 0x131a5d6c7b104ee 0x1f3a263c1290242 0x2ebe3ef87d509b6 0x214441d83291025) (w 0x2ece07f832c9763 0x209a5dac5070985 0x201a5dbc81916de 0x209c42b884112fa))) (q (q (w 0x2dbc3e8497d9092 0x196c5834bb98f9e 0x2e365c68848960f 0x20f642b84db1079) (w 0x202a5d0cba1104d 0x1f6651687fb0fb2 0x1f7c3ea83290f9d 0x189c42043298fb2)) (q (w 0x1fec26d8b4c8ff7 0x1f944fc87a0945b 0x2ebc3038a2d0f1a 0x269c413478d960e) (w 0x20623d0c7fb0c4e 0x1f423d0c7a10c4e 0x1e843ea87cf134e 0x2c923c6cb070f1a))))) (q (q (q (q (w 0x15bc5c0878d0cba 0xd541b8834d077a 0x1e6a1a6c78b06de 0x1e36313837192f2) (w 0x2d9c1b786050699 0xdbe2e88af8869b 0x2c723d0c5091639 0x77c16247e58a22)) (q (w 0x205641e881492f3 0x1eba41eca17104d 0x1e524fcc79512b6 0x188c5d84a2d960a) (w 0x2d360ec8154960b 0x1e443e181630161 0xb123c8c84f0f56 0x2ba25d8c1df01ee))) (q (q (w 0x552574c34d01ee 0x2eee0c582550376 0x1c25dec9bf0699 0xaec2c54bbf8252) (w 0x130415f4bc18992 0x44c5df8a649787 0x25e416281dd00aa 0x25e25dfcbc10982)) (q (w 0x2ef2260c52d0982 0x2f0e3c5834d1786 0x2f0c5e2c1090029 0xd345748bbd0982) (w 0x14545df44c18f16 0x2ef42608bc107de 0xfbe574834d0f16 0x1ad2260c4830ffd)))) (q (q (q (w 0x203a1f7c3ef069e 0x1fba3fcc7f90912 0x136c5d447e38fc6 0x76416247ff9742) (w 0x12f45598a7c83b3 0xd341fd8373097b 0x2d9a1a6c3ef0f16 0x145443c8a7d03ba)) (q (w 0x2dc21a6c34d07de 0x14542668b410c42 0x142c289834d10c2 0xfba1a6c3ef06aa) (w 0xd3441f878b097a 0x1e861a687a086e7 0x218457f8b05176d 0x13341aa87a10fca))) (q (q (w 0xd361b9834d07de 0xfec2b4860506e9 0xd321b9c3ef069a 0x2df458e47a18c0a) (w 0xfec3d083750ac6 0xd361b9834d07de 0xd321b9c6230fdd 0x2ac4160434d8a2a)) (q (w 0x1e865a988568583 0x162a3f2c3fb06e9 0x15a41ba4ae983ee 0x2c162b183748ad3) (w 0x2d0640184891075 0x21225becb871639 0x2e864138807111e 0x2e025d4c44507dd)))))))) (q (q (q (q (q (q (q (w 0x2ee25dbc9610a5e 0x2ef65b88bb98c4e 0x13bc02a82f316f9 0xfec5d4834d1222) (w 0x2ef45944b7d87de 0x2ca450189649653 0x2df423181190a72 0xebc54784cd06aa)) (q (w 0xbcc2658375077a 0xfec5d4834d1222 0x3dc26543af87de 0x2ea41a682f308c7) (w 0x2dc45dc8b569407 0x24441d78bb71406 0xd34266878b06aa 0x2ea41f783fb151e))) (q (q (w 0xbcc4b28630875f 0xfbc1fd83af0ad2 0x24422b4cb7d1752 0x1e2c1d78569160e) (w 0x2caa1d7cba9069a 0x2dc42778055170e 0xdd41de845b1222 0xd34266835505e6)) (q (w 0x2ea41f783fb151e 0x118c41f437596ce 0xd341ba8ae3132e 0x2c121a6c78b075e) (w 0xd341f783fb088a 0x2b8c41f434d875e 0x274c5bb86fc86eb 0x22421dec9dd0e0e)))) (q (q (q (w 0x1fd43e383ef8502 0x13be424879510b6 0x13063fc847f0981 0x11922b4c05312d9) (w 0x13b43d646318d8a 0x14dc1df85348f17 0x600082be877f 0x229bc78b077d)) (q (w 0xfc427a47ad9566 0x29f43c581170ff3 0x226c55982bf0996 0xf4402a496d81f2) (w 0xf4626284c301e2 0x17624e9c38f06a5 0xf5c4b245d983be 0x201c1bf88269407))) (q (q (w 0x2c1653e84c4951f 0x1f1c3fa85b914d1 0x29a652a86211092 0x179a594cab11585) (w 0xecc22f4b7d843e 0x125422e43b388ca 0x2ea628584c488bb 0x213441d8a2f0bc5)) (q (w 0x2ede188833e9077 0x12025dcc49108b5 0x2a8411d448189d6 0x2a540af8a87950e) (w 0x9ec2a0835b12b6 0x2a042d54aa182c6 0x1c0613d84790e02 0xfa40118aa10b8a))))) (q (q (q (q (w 0x58c13d854112b6 0x2a545408a869543 0x9ec2a0835b12b6 0x21411d4a8782c6) (w 0x9ec2d587030b26 0xd8c2d3853c8b57 0x5e41c4854c8e07 0x27d400c4179800a)) (q (w 0x7ac0f886850356 0x29ac34d89ef02c2 0x13fc3228305152a 0x19a44f746458502) (w 0x7d60fa87328cd3 0xebe1aa8959075d 0x1a0a0bcc6e302f1 0x3ae357867301d6))) (q (q (w 0x2bb2341c3d50801 0x9ec52b46af8956 0xb42a647558eaa 0xfa4380402d805e) (w 0x256c01185410b8a 0x2064516827b150e 0x17743aa86210f5e 0x8e01688bb0aee)) (q (w 0x3e43c586870dc9 0xaf44f682bf03ba 0xbfc1968759058e 0xbfe02f805d05f2) (w 0x16b41ea84ed0801 0xaf40ee80548dcb 0x41e176830b020e 0x50e02a81430a6d)))) (q (q (q (w 0x19ac0a185af1545 0xbfc19541438852 0x2eda17fc05f00ba 0xa1c17681430bde) (w 0x1d5c17f875b0cd6 0x17c02d81a902fe 0x1d6c35787528353 0x10a40d48281050a)) (q (w 0x1abe1f5853c85ff 0x1d4e40c836316e2 0x1d4c2368b0f0d31 0x1d6e40c8757904e) (w 0x116c1bb863f0a91 0x1d6a4acc4f7092a 0x19a44ac88270a02 0x2a62280c02d1176))) (q (q (w 0xbe45bd875b89a6 0x5f42e3854a92b3 0x1f1c09f89288b8f 0x50c2d985ef1152) (w 0x140209fc66b05da 0x4fc3fa89590502 0x1b9417f86210b8e 0x13dc58e83af0046)) (q (w 0x29aa011c5750852 0x191431f8669152a 0x1dac40c884109fe 0xb445d839d0c42) (w 0x5e434d42ff8b8e 0x22ec27e84ff14d6 0x3120bcc5c7005a 0x10e412c851d0136)))))) (q (q (q (q (q (w 0x1f1c3d78077050e 0x5d40bf87010042 0x6ac0d2835b0032 0x5840f586810a82) (w 0x11e4021804513de 0x210427f847f02f2 0x18843b588190fea 0x15dc1ce85dd05fe)) (q (w 0x662e3802d1176 0x2ce43e38a970f01 0x6413782850c42 0x8c27b8b1d0aea) (w 0x125405b88d68033 0x6600c8b428043 0x8e2d6834d0dc9 0x14f200cc019167d))) (q (q (w 0x122c387852b07c2 0x2a843d74045826a 0x843ab416192b2 0x191c44885c50f8e) (w 0x188455087af12b2 0x10a401185770bba 0xc7c2e3802d1176 0x2a240b086688043)) (q (w 0x8c2bb85dd0042 0xc7c01688bb0852 0x6a43aa40219386 0xaf20b0c4290046) (w 0x16cc54341799522 0x1fd409f81430f5e 0x22ec21480230c42 0x58401089c3005a)))) (q (q (q (w 0x8658e85750032 0x50e176817910dd 0x1eba010c50b0041 0x10a401187f5027e) (w 0xa0413d850b0c42 0x8658e85750042 0x191c33485c50d31 0x1d7c23f87648047)) (q (w 0x100c438413f974a 0x109c20084cd0a4a 0x25642a485ad07aa 0xea451180230c82) (w 0x220455087af08fe 0x15dc1ce85dd0c42 0xb445d8281063e 0xebc09f89c30b8e))) (q (q (w 0x8400c8b1d0aea 0xbe444887c68047 0x16aa083c143020e 0x1ebc516895b1502) (w 0x56448e41438e7a 0xd6c12182870f8e 0x5bc21c843700e6 0x109c200852d099a)) (q (w 0x41c02985ad07aa 0xe742ee814305c6 0x41e3a7873d0aee 0xc2c17180f7057d) (w 0x9bc13d87c70f5e 0x11fc1d78a23020e 0x2d2431088810fea 0x8c0108b1d0aea))))) (q (q (q (q (w 0x64010813f1386 0x109c20040199686 0x100c2a4402187aa 0xb4c1f487048047) (w 0xa0411b815f0a82 0x6459f410792b6 0x13dc5dc8b388033 0x17402f832a827f)) (q (w 0x1ebc516810680bb 0x1dac3ca87f50c12 0x17e2bb86210e7a 0x8dc1f4810105c1) (w 0x256c2a08a810476 0x18243d78a2d04f6 0x188439e876b0f2a 0x177402f831f0c5a))) (q (q (w 0x1e2200ccb1d0032 0x274a02fc79b12b6 0x29f43bb410787ae 0x57e16683648287) (w 0x25b20b0c5c515a5 0x2acc58241798a26 0x645b441a581ee 0x7740b682048033)) (q (w 0x6ae3c587768353 0x6a617482250351 0x1884403855b1031 0x24340aa41eb899a) (w 0x2b8411dc169149a 0x21e40f5889b04b3 0x15b40d584f703ba 0x7ae59f84f70032)))) (q (q (q (w 0x156a12cc1dd04b1 0x9644008811171a 0x9662b486871136 0x162a170ca1300a9) (w 0xf5c23142ff87aa 0x140617f82e08803 0x16ae07881170585 0xbfe2d582ff09e9)) (q (w 0x2b842d5c71112d9 0x2b822e2c11501e2 0x13d41ea84cb01f2 0x100417f81df0b8a) (w 0x7ac12c877709ee 0x7ae00c856d09ee 0xe212cc0f7117d 0x16ac18b808d0332))) (q (q (w 0x25b430d82e503fe 0x7742008ae101f2 0x13dc0a181a9044a 0x13dc0a181dd0476) (w 0x642b681eb167e 0xf5408a805483d7 0xbfe1ea852c8477 0x171640389011031)) (q (w 0x163c2d781430c42 0x13dc00c856d03d6 0x171e31387cc83d7 0x8122f7c3d703f1) (w 0x9d231fc16903b6 0x19061eb835312be 0x1be20f5c1eb1691 0x4c52446458cd6))))))) (q (q (q (q (q (q (w 0x7ae0f58b1c8cd3 0x2b320d4c5af0351 0x7ac5b446e5811a 0x2e741f5870483d7) (w 0xd8445781ef0ab6 0x201c40c85c50906 0x1774310873d0ed6 0x2da42bb80190ada)) (q (w 0x17165588a988907 0x188440346f98616 0xeaa380c0190ada 0x18402d876106fe) (w 0x2ed436281c480b7 0x13ac2338477104e 0x2ed4362845a80c3 0x7162758507091e))) (q (q (w 0x71431080611721 0x120c0f580190ada 0x13cc26440618e02 0x11de1eb864101e2) (w 0x17fc5ad83310c35 0x77452684110e7e 0x29f429285af044a 0xcc6420856d099a)) (q (w 0xa4402785130285 0xa44251873e8523 0xbe432385b30662 0x21241d784771722) (w 0x7ac00c856d0906 0x18431088410912 0x2ec439f42918e02 0x11dc5c8829102f2)))) (q (q (q (w 0x21244208489075e 0x7ac00c856d0c42 0x2d2403087010906 0x1863dd88268033) (w 0x2da20f5c2f904b5 0xc9200ccb1d0032 0x71a148c2c904ee 0xb0a198c29b02da)) (q (w 0x1e2c23bc1dd01ee 0x132c08a87f88907 0x49c0ef89c100e2 0x123e07b82bf0586) (w 0x2c14251c1dd0585 0x120c20080f7091e 0x217c5b086270fc2 0x27b409182c2891f))) (q (q (w 0x226c34389c103be 0x217c382cb2b0e03 0x217c3c38019091e 0x15b43cb448f8032) (w 0x156c11b880902c6 0x2702387c7b1175a 0x134c1f8852d11de 0x45c12884010e1e)) (q (w 0xb1c3118853099a 0x217440d89bf10be 0x3e45cb89c08e1f 0x2d3400a4711897e) (w 0x16cc2a585ab02ea 0x15b4388842b0bfe 0x8dc03981630f2e 0x14c275866f0472))))) (q (q (q (q (w 0x214c0a185af0802 0x2eb44df885f0c46 0x7fc0fd82e90f62 0x214c42e870f0286) (w 0x1e1c42f82c70c46 0x64425885f091e 0x217c2418b2a891f 0xb7c2668b0c8907)) (q (w 0x17fe15a87410eda 0x5460b781510a01 0xa1c3e481591409 0x10e403981510486) (w 0x18ec3a1858f06b6 0x1d443a0876d0bfe 0x11fc1718231063e 0x133431188530e06))) (q (q (w 0x54642587971512 0x27b407c84011381 0x5be171830b1586 0x21742ba839d02a1) (w 0x20220a8c48f0032 0x21740a8856d0e32 0x10fc45741518032 0x9bc3cb856d1012)) (q (w 0x5bc3e4815104be 0x15a423f862310a6 0x217426684831086 0x206c24782e310be) (w 0x6442f87050032 0xb0a0a8c48f05c6 0x18240a8416f8e22 0x58c31b823682a3)))) (q (q (q (w 0x20242b6879712b6 0x217423f87b1126e 0x3e43208014887f 0xc2c56189ed021a) (w 0x188c429843f16aa 0x21742418843075e 0x54442f848f1096 0x2022086c4cd0032)) (q (w 0x9ec3cb856d0ab6 0xb943c58843087e 0x217c247885d021a 0x133400c81510f62) (w 0x774200816e821b 0x29f459582e50b5e 0x217c247810d1036 0x16b417f410d8032))) (q (q (w 0x1a1c55889c102a3 0x434595889b0e02 0x1e1c00c885f091e 0x8a086c01910be) (w 0x21fc3778421080e 0x1c0c26d83a90a4a 0x1d043b6881b10ca 0x2b643d8416f89ee)) (q (w 0x142c421816f0c12 0x17743fb82811512 0x217c086884b10ba 0x15d41ce80190f2e) (w 0x120e285810c82df 0x10fa247c2e30d19 0x136c24787b104f6 0x43400c885d1036)))))) (q (q (q (q (q (w 0xb3430b89ba887f 0x1504289882914fe 0x9ec4ad85a70b52 0x10c430487b102c6) (w 0x5bc2418843087e 0x13dc42e87410eda 0x643cb885f021a 0x217c3c38575073a)) (q (w 0x29bc414416f8032 0x120c421884b0a26 0x13dc0b7856d1012 0x209a00cc019021a) (w 0x1094298410d8c42 0x226c532416f89da 0x5b40b5878b07a2 0xf46078809484f7))) (q (q (w 0x116c1bb88e714a9 0x134c23b443f892a 0x26fc276878b1636 0x1dd4313878088ef) (w 0x123e24a845a8907 0x123a23bc4771691 0x169e24a85310762 0x11e22d4c6430495)) (q (w 0x21434586730302 0x2a7447187af14a2 0x58452a86210b72 0xd8c1ad8b13005a) (w 0x4342368b6f003e 0x13343c581e5087e 0x19b42d3401f96d6 0x10fe00c8571003e)))) (q (q (q (w 0x2a04525815710f5 0x9dc0a481df02aa 0x1ebc1c2817514ca 0x238c34387f50ea6) (w 0x18842dc8a9d11ce 0x22ec0168a551636 0x7c44d843f021a 0x645b585711386)) (q (w 0x142c59f8b4908ee 0xefc08c88be803f 0x7c28583bf89d6 0x7e00c866d0ae2) (w 0xbe4181804d0f8d 0x168403d868a809b 0x85c0c085e50cee 0x1b8437386df0cfe))) (q (q (w 0x10e421b835b0712 0x5b40ee8154887f 0x133444d877714ca 0x23a458d8107087e) (w 0x1cf41ce844f009a 0x291c23f876b0e9e 0x10fe0ba88570b72 0x29a4323828903d5)) (q (w 0x10fc3868b390136 0x239c4718b0102ea 0x1fd442085b9075e 0x7ae4e1862110ae) (w 0x238c32381750099 0x188442b87f50b72 0x182c59f81eb09ee 0x15cc2b88b6b003e))))) (q (q (q (q (w 0x77c5dd404d8032 0x7ae0838179002a 0x4e409980cb0f01 0x1a0434582950052) (w 0x58404d847904b6 0x7ac086847308aa 0x29a432382f9060a 0xddc58d8a81027e)) (q (w 0xebc52388e71602 0x1ebc13b854b02ea 0x1fd442085b90c12 0x215c39e874f0ed6) (w 0x2cfc1ce819b0c42 0x15c42b9801f009a 0x55200fc01916d6 0x99c125404d83be))) (q (q (w 0x154109833082c3 0x23c20884250bce 0x51401d80e30786 0x9c42d441eb8536) (w 0x1f1c5528b4884b7 0x7aa182c29b02ea 0x96c18241eb8956 0x43422881eb0f02)) (q (w 0x215c2dc8b6b091e 0x7ae0ba837709ee 0x13a212dc4f7091d 0x2744023c0470dee) (w 0x25c2088b1301f6 0x3841e1807300d6 0x514255803b01c6 0x1a02182c519054a)))) (q (q (q (w 0x3fc014862d01d6 0x19d406280c70016 0xc143c0808304fa 0x1d4c2368451070a) (w 0x7ac3d7825b021a 0xebc47388e306ee 0xe742b9819b0972 0x1cf400f8b6b0ae2)) (q (w 0x215c2dc876b0e9e 0x2e00c89c30c42 0x51401d812101c1 0x182445f806d054a) (w 0x128427583af089a 0x15cc27b800b018b 0x2e00c801f0ae2 0x1f1a063c507091d))) (q (q (w 0x5d404d82470012 0x142c062400985f2 0x434004893d1032 0x238c3238377018e) (w 0x2c42b85b911ce 0x2dac2b885730c42 0x2e59f801f0032 0xafc4b683d10485)) (q (w 0xa6c28382e304f6 0x31e036844c818b 0x2512075c62110ad 0x3ac1d788e71286) (w 0x182459f849d09ee 0xd6c1c440ff8076 0x1a6c02186e3173e 0x10e4a5818514ce))))))))) (q (q (q (q (q (q (q (q (w 0x20620f5ca3904a9 0x7ac3e380430c12 0x291c47388e302ea 0x1dac420878109fe) (w 0x16e4310873d0e9e 0x8c4227839d0336 0x3fc0758b3f0536 0x5e44f6873e8087)) (q (w 0x2d2417c810705c6 0x18841d786471636 0x10c52a8b3f0b72 0xddc09f88188087) (w 0x60c54088e714d6 0x13fc133854b030a 0x21043d787c70b72 0x1cf43a7876b1092))) (q (q (w 0x127427b8a3d0c42 0x178c2c7852c81d7 0x5e4208893114ca 0x2d2417c83c3020e) (w 0x239c32383771636 0x16e401d849d075e 0x295407586211092 0x2dac00f800b0086)) (q (w 0x3ae00c85730ae2 0x253c29d851b0bc5 0x270c041843b12ae 0x122c4738377027e) (w 0x21043c087af04fa 0x3fe59f85b90c42 0x77c16389e502a9 0xbe40bc873f13da)))) (q (q (q (w 0x191c0ba8b49020e 0x16e4471827d075e 0x21243c087af10a2 0x295407f86290c42) (w 0x15c42b980eb0086 0x64005801f16d6 0x2600486468087 0x16e4471847308aa)) (q (w 0x21244208b39104e 0x15cc0218a550c42 0x2c00f801916d6 0x28643658b7c8017) (w 0x52400a401f80b2 0x77435d861b02ce 0xb6458e868f020e 0x13343c58969157a))) (q (q (w 0x206c26985a70e06 0x189c304816f0fc2 0x15cc0cd87f70cda 0x216446987410eda) (w 0x141c00583af10be 0x8c400c8571092a 0x3ae05780e08087 0xa6c24a81450076)) (q (w 0x1e1c18680c481ff 0x15cc021860901fe 0x642b8800b10be 0x40c21a86f48087) (w 0xb54019823907ce 0x1d043b687f7175a 0xbe41c940c58f62 0x2e4c125823903be))))) (q (q (q (q (w 0x1f245aa80730136 0xec1d680e301c2 0x1ec424a82a5028a 0x178c38e85e881ff) (w 0x1bfc43f86cd07c2 0x18e44a7413f8df6 0x31c45f4149962e 0x1e0c0a4881b09d6)) (q (w 0x31458e810701fe 0x1ec431381650fc2 0x12e428384950086 0x16745b585710ae6) (w 0x21644698b850a32 0x2c1d7885f0032 0x133409e85348087 0x134c12180730872))) (q (q (w 0x31e25582a102de 0x26c1bb804901c1 0x31c27b845508a6 0x12615084ab0076) (w 0x31e34586a10a05 0x14da040c4e50101 0x31c0f28913025e 0x31e28c84b909ee)) (q (w 0x1bbc2de80370bc5 0x3fe345887f08f2 0x3fc2d2815b13d5 0x31c22a8453013e) (w 0x1243c182830102 0x206c23687031172 0x19b431386090fc2 0x15c41ce85730fee)))) (q (q (q (w 0x1d443a0876d16d6 0x55c1d785190b3a 0x212c00c885911a6 0x2c021882910be) (w 0x133427b89be8093 0x26c21c893d0f0e 0x38c070846d00e6 0x514255803b1036)) (q (w 0x31e14d885f0c12 0x226c3bb804f0129 0x206c21c84cd0a16 0xb8c121860900e6) (w 0x1e0c23d8b1d0f0e 0x15cc024829b018e 0x234c0ab8b6b0ae2 0x20a442f801910b2))) (q (q (w 0x2d52024c00b0086 0x18e402882391652 0x10c458989b3012e 0x26fa04ac0730f62) (w 0x206c04bc4eb0a16 0x38c070806b012a 0xa940a284ab0076 0x1f22035c82910be)) (q (w 0xb1c2818ac31316 0x1134039806d0472 0x4fc40d84eb0942 0x11ec03f81491172) (w 0xc7c035878304fa 0x189c0b287e1018a 0x10c41480490f62 0x12e45c288d3075e)))))) (q (q (q (q (q (w 0x2dac2b9819b0ae2 0x167442587410eda 0x64005885910be 0x182440d40438a32) (w 0xb1c45182428093 0x206c26d847f12d2 0xa8446981570c12 0x6442c8b6b0ae6)) (q (w 0x2c021884310be 0x1a24350850480d7 0x20438189410d16 0x124245859d09b6) (w 0x1d043b684b9089e 0x4d42ce82830e36 0x276c14487c880ff 0x25a403982c70486))) (q (q (w 0x20438184391172 0x1d443a0876d09b6 0x1c6c24588d302ae 0x12409a859d0506) (w 0x1ac3c1807f1052 0x217c4258b6b0ae6 0x10c421801910b2 0x83453d406b8016)) (q (w 0x2f441484530a9a 0x119c25384910692 0x1cc36d844d06ca 0x8e440d868f10fe) (w 0x133426d84df09c2 0x5945c283af0066 0x1ec45d682d50a7e 0x15c41ce87f700d6)))) (q (q (q (w 0x1d443a0876d16d6 0x216442f859d1096 0x2c02188430032 0x10e4171873080d7) (w 0x11fc469878702ae 0x2dac14d804909b6 0x126421885910be 0x234c21c82350c75)) (q (w 0x1fe2ce84db08fe 0x42a04ac0f90dc9 0x2d542d9824905f2 0x5d40c5854b0f92) (w 0x270205ec1df02aa 0x50a04ac095020e 0x152427b85b303f2 0xf5c1a9837708a6))) (q (q (w 0xe14435824c818b 0x1f245aa80c788ae 0x234038809b0152 0x3144e0806301f2) (w 0x2544148a7f1172 0x55c3f08b1d017a 0x1db446983af0c4e 0x1ec403f881b0e82)) (q (w 0x15cc2b8806b0092 0x217c42580431086 0x2c00c8b6b10b2 0x3fe1868178812b) (w 0x226209fc1071382 0xf54536416f81f2 0x270407c816f1562 0x2f409f8829018a))))) (q (q (q (q (w 0x55c3f083af163a 0x1e0c245853f0c4e 0x1ec403f881b012a 0x10c421806b0092) (w 0x212c42c885f0b3a 0x15c42b98b6b0016 0x7ec0e3400b8032 0x77430d401983fe)) (q (w 0x122c243880e8087 0x14fc012853c8093 0x25603e802480d7 0x1792062c1810a95) (w 0x5be2de854b040e 0x5bc10f8a190bd1 0x14f41b1887f0d92 0x20620bcc53f02ca))) (q (q (w 0x1744064418b90ea 0xc6c00040c98016 0x17442c384bb097e 0x606485690016) (w 0x189c3c488910f65 0xa2c17c87a71526 0x45c12184b504be 0xdbc39984bb022a)) (q (w 0x174400085890b0e 0x15b406485690016 0x15a41b7800a8003 0x13d41ea8a3a838f) (w 0xac418e84b483d7 0x161c39984bb0486 0x71c08a81170b12 0x2c2e8856d0002)))) (q (q (q (w 0x2a62000c0c90ad2 0x7ac02881170636 0x12c40558014838f 0x5ac0de80e301b2) (w 0x45408b81110486 0xa840e3866903d6 0x2a0c3f340ab8ad2 0x6f640f88270fa2)) (q (w 0xd840fcc5c7100d 0x12d417c81bd16de 0x7840b5824304be 0x161c1cc84bb1702) (w 0x7ac08a81170b12 0x12dc0e386690906 0x174400085750156 0x3242b484cd0016))) (q (q (w 0x189c0e387ce8003 0x440c80c90016 0x12ec18a86548003 0x174400086610b0e) (w 0xbe41f740018016 0x1c1c4f086fd13ba 0x10c54c8aaf10f2 0x14c52681dd05d2)) (q (w 0x8402a800b0ba2 0x86000834d0aea 0x174402a83d50b0d 0x2ac0d480208157) (w 0xc6c3ad40218016 0x86005802100a2 0x1312055c6f30e7d 0xf5c05580f50a2a))))))) (q (q (q (q (q (q (w 0xdbc2e88a4d0b0e 0x32601080010016 0x428a8b950989 0x1744010866900a2) (w 0x6064804f0016 0x8618a85150ca9 0x174400080c98cc2 0x149c5d140018016)) (q (w 0x71e28a864e8353 0x71a0f5c5f50ba2 0x2c2e880010bea 0x174450840018c12) (w 0x430541fb8016 0x1e6c0d387ca84b7 0xa863138b5904f7 0x1f1c158c6270f65))) (q (q (w 0x1ad2198c24b060b 0x1744327434987ae 0x29f428a877686df 0x7ee12d800b03f6) (w 0x15b418e82a10f4d 0x12d4005800103f6 0xa8600585150016 0x1f4213dc62704f5)) (q (w 0x2b1456f83591166 0x14ec25a875905f2 0xcc13b80ab0732 0x9ec3cd87cb0c82) (w 0x189c24488bb08de 0x7e42798ba31526 0x174453e8a4d03ca 0xa842ba819b099a)))) (q (q (q (w 0xd3412d865f03f6 0x88213dc00b0002 0x245409980e911aa 0xc9419382b90f8e) (w 0x74c25a82f9063a 0x55c05582ef00c6 0xb2413b89090c82 0x1fd43ef87af1082)) (q (w 0x794526827b1092 0x177425c84f314fa 0xbc412d834d0ba2 0x2c32f85750336) (w 0x60fd82a10002 0x1a1c26286831729 0xd3400585d10002 0xdbc00585150bee))) (q (q (w 0x32400585150016 0x2a000c00b0ba2 0x18c2000c00103d6 0x441f40ab8766) (w 0x48c05584ca8003 0x12d2055c511024e 0xd5c45240c98636 0x17042bc89750a7a)) (q (w 0x4ce1bf854d111e 0x600580c90001 0x1f1a064c937100d 0xb543c841338266) (w 0x145400041eb8fde 0x16c3ae40018016 0x11b4413405b8ece 0x45ab41fb9032))))) (q (q (q (q (w 0x2c25a800b0636 0x132a000c00b0a2a 0x25b400a422187e2 0x2a4c424425b8636) (w 0x150c2a5884884f7 0xb1c199801902ea 0x13342c08223040a 0x132c58281db02d2)) (q (w 0x2d40908015098a 0xedc05589df0b66 0xecc5a38b81020e 0xc5433840198922) (w 0xcf408d82568543 0x23641a942c9851e 0x16cc26580f5002a 0x55c4698b5285df))) (q (q (w 0x18fc1778585040a 0xb1c53e8223069a 0x1162102c4cd0a86 0x1ecc0c285e51756) (w 0x152c3ed87590fa2 0xb24102858f0c4e 0xc7c0cd8543058e 0x88c0f284cd0b66)) (q (w 0x21e41cd420594fa 0x111c10181f70786 0xec09d80e3067a 0x814233877b054a) (w 0x29f42788223085e 0x242c4a842058cae 0xf542c2801500aa 0x131459180f501de)))) (q (q (q (w 0x195c2d982050d0e 0x88c19e42058032 0xa841028a928593 0x42b985710ce2) (w 0xc5432b42058016 0x1e40b3854085df 0x1adc36c806906ca 0x21ac00f847901ca)) (q (w 0x1cf44a58185114a 0x291c2a5876b0e9e 0x21042a48385070e 0x23fc3e3401f904e) (w 0x16cc2a58175003e 0x66c53e81e505de 0x215c18f8431073a 0xc5442480190fbe))) (q (q (w 0x1f1c0f2801e80d3 0x5d407788ff00aa 0xf5432b85b30a96 0xc5403484c50986) (w 0x81442b88490fbe 0x2c338831f0032 0x15c41ce85730336 0x195a00cc4310002)) (q (w 0x6c431f40698246 0x54178816902aa 0x16143da80f50c12 0x130c34388bf0b02) (w 0x198c45f806909d6 0x42b9800b0032 0xa8432b4019907e 0xf5444a40e58016)))))) (q (q (q (q (q (w 0x81608082de8363 0x25da072c00101c9 0x8641338237056e 0x7b416f421986b6) (w 0x1f3c4698a4700fe 0x1c7c3ed87590faa 0x5ac12142b78b66 0x2c3415b42f18536)) (q (w 0x1f3c5d7847f0a86 0x4841d942b78faa 0x189c15b434d898a 0x640728671063e) (w 0x20c57a42b78002 0x9c417887af02f2 0x1e0407d8115022e 0x2bc00a87c709ea))) (q (q (w 0x119456f88ff07aa 0xc7c0cd810714ea 0x11fc3b5874f0e7a 0x20e26688411032) (w 0x5ac178803b1631 0x1ebc00a87810536 0x21ac10c806300ee 0x1d3c39e88ff0f8e)) (q (w 0x2c4c03981750ed6 0x209c5b88387070a 0x11fc3ef84cd0106 0xddc4fb88411032) (w 0x7a42f2408382ea 0x5e650e85a10a7e 0xe1c1c28867114a 0x6141a68219904e)))) (q (q (q (w 0x23fc3e380831296 0x291c2a483af02ea 0x1f7c40c88410a96 0x1cf43a7876b1092) (w 0x16cc32582b710ae 0x15c42b9800b01ca 0x20fc00086710032 0x1f2c4c687b28107)) (q (w 0x2ac00540e58c4e 0x290419d87b28537 0x14f423688b906b6 0x1f3c3e589250fa2) (w 0x189c016871f0eb2 0x38215bc65705f2 0xada070c11d024e 0x6400086570536))) (q (q (w 0xa6e00580830cc6 0xc844ed84e50a85 0x1bc401b85e90436 0x9b41ad8a410cfe) (w 0x1c0c29e846d1172 0x24943e887b302de 0x1f6c3ac87cf0f96 0xade313802d0e3e)) (q (w 0x7de12781f705e9 0xbd624a88d91701 0x16140ed878b098d 0x2b2c0dd801502aa) (w 0xddc4fb82550c3a 0x152c1d7854902ea 0xe7417a82b70b66 0xa6c32585b30a32))))) (q (q (q (q (w 0x6400085710ae6 0x20fc00580830cc6 0x2ac32b41bb9526 0x2e041bb85490b66) (w 0x11a14dc849092a 0xd6c5b78b9f1502 0x9b45208b0f000a 0x195c17c833b0f8e)) (q (w 0x1dac3a7873d0a32 0x9541448b5c800b 0x290c3e38ac70f02 0x15242a5838502ea) (w 0x12e400285b30c96 0x1d3c39e88570336 0x198c3fa87df0ed6 0x7ec3a988b91092))) (q (q (w 0x15cc2b8829b104e 0x20c00c88190002 0x160dd88490016 0x1ecc1c383851149) (w 0x189c2a487590fa2 0x39445d8a930a96 0x16cc17c8315063a 0x14329864f0156)) (q (w 0x193c00540198016 0x12445c04047800a 0x1b641b2853c8107 0x1d3c00f84790b42) (w 0xe1452181850ed6 0xddc0418827070e 0xe74523854b0a92 0x21043b5874f0e7a)))) (q (q (q (w 0x26743e384311092 0x15c400580470b66 0x215c00285730336 0x7e00c87df0002) (w 0x864023c0ab0ca5 0x26743e3894b030a 0x16cc523854b0a92 0x210400f88190c9e)) (q (w 0x1d3c3b588490fbe 0x2c00c88570e7a 0x24f200fc0050002 0x1f1c0c288a50d4a) (w 0x152c2a48385133a 0x11c0fd88271172 0x212440c864f0b66 0x6439e874f0ed6))) (q (q (w 0x1400f8519077e 0x2c31e84b90ae2 0x2adc32b40058002 0x7e3ac82de8033) (w 0x20e3c587b50985 0x1e4a055c3e70d5d 0x3963f887c513e6 0x252002c00516ad)) (q (w 0x188c4244095810a 0x1b140e041bb908a 0x125c46b821988b6 0x20fc4788b488537) (w 0x86422f42b7800a 0xbd60a780148433 0x20fc47882b716c9 0x188442542b7800a)))))))) (q (q (q (q (q (q (q (w 0xd6632e88f8869b 0x121c4c65d11f9 0xd844be43938c0e 0x21044138469100e) (w 0x1f4444787cc875b 0xede2d983af8c4e 0xefe40d83611011 0x11e10c8619008d)) (q (w 0x1f821a1c22d0685 0xeb440c43d18c4e 0x10d61ff85b087df 0x201c21fc88f104d) (w 0x215c2dc885e888f 0x130c3628b5e88b3 0x24043e64477898a 0x21d45a9859d0c4e))) (q (q (w 0x2ebc48143ef87de 0x123e5a9859d0c4e 0xfbe1f7856f169e 0x1410c86191339) (w 0x12c405b83b28963 0x16cc1db84468963 0x1f2c5a8879a876f 0x2d3c5a986270f12)) (q (w 0xbe432783b70ade 0x12c41f78b070cb6 0x141c982b706b2 0x16cc444435996ce) (w 0xd8419483b7911e 0x189c3e887cf0f9a 0xeb2194cb67000a 0x20644038827076e)))) (q (q (q (w 0x2d9c00282b70652 0x142b7878c8653 0x5fc1c48432876f 0x1e543e387af04c6) (w 0x14194856f076e 0xe4c1ac8b67056e 0x11e023800484c7 0xecc3cc865d06f1)) (q (w 0xd6413180470ade 0xe4c15b800516ce 0x1613d80050c0a 0x2022023c92d1085) (w 0x3944234263926e 0x2ce45c840e58fb6 0xca65568840856f 0x180a1a6c34d1091))) (q (q (w 0x4441a2435987ee 0xffc1ac4111822e 0xd1408884f4868b 0x24444a183ca8223) (w 0x20fa1a2c4af0076 0x181c2478b6711e2 0xd640188b6686b3 0x2c1a1accb670712)) (q (w 0x1ecc3c38379863a 0x1f4425687751572 0x187c25487cd092e 0x1431387d70cca) (w 0x16bc2ed438986b2 0x1e2c0df86030c02 0x6fe33284290a62 0x6fc29c811d160d))))) (q (q (q (q (w 0x2ae43e684a90852 0x1f5c33280050eea 0x2b643c443938fa2 0xe4c15182ab0f36) (w 0x97c31387cb0f66 0x6fa151c3590712 0x241c3e684a906f2 0xa64313879b0f12)) (q (w 0x14151828d052e 0x6fe1ac838910ea 0xa6c214811b0a71 0x19940df849708be) (w 0x241c3e641bf86b2 0xa9c313879b0f12 0x21d40df8999053e 0x6fe1ac86650712))) (q (q (w 0x1dd2135c26b1241 0x13341b886750556 0x187c29a860712f6 0x12a408e876f0cb6) (w 0x193c2d9888f0f9a 0x1dbc3e88b070cb6 0xd6400286270fae 0x1e620dfc875037e)) (q (w 0x117c313876f0cb6 0x6fe1ac81bf092e 0x6fe0df87ed0062 0xa3625682ab0c3d) (w 0x212c421897f1011 0xa5e40d88591052 0x1fd214cc3770931 0x740d3429b8c4e)))) (q (q (q (w 0xa8e0c2854a853f 0x13ec1e743598b86 0x219a1a5c34b08a6 0x2742a543718b76) (w 0x16f406243798b7a 0x21426e8b12818b 0x16ec1c18672810b 0x5742cf8a530d16)) (q (w 0x21da035ca8100d6 0x3143394383854a 0x31643f868b10ce 0x6721c4c2030909) (w 0x10a44ca419d869e 0xece2498a0e8727 0x2972061c4710185 0x144453a43b788ea))) (q (q (w 0xf3e18888fe8797 0x16aa00fc71f003d 0x11c422943ef81f2 0x11c621887fe87ff) (w 0x276a242ca250af9 0x28c57d44098812 0x2724327448f8496 0x12a62ea865b0933)) (q (w 0x12c62ea85170c9d 0x216a00dc01b0909 0x6fc3ee8627037e 0x12d62d08aba890b) (w 0x12d443f84d912a9 0x10a439344bb9446 0x14543f944298956 0x121401884bf8c4e)))))) (q (q (q (q (q (w 0x1f7c24284bf14c6 0x2692242c485097e 0x1e0a25fc129023e 0x12bc59744d98cea) (w 0x4ac49942a98552 0x13a633382a70452 0x2d5a27fc59d10b1 0x100c00d4503890a)) (q (w 0x43608688288a63 0x1f1a29bc1990399 0x196459e45758c42 0x77c00a457d8a2a) (w 0x4c0f145a787ae 0xfbc1edc5a707b6 0x15a427a82c3022a 0x131426583f111ca))) (q (q (w 0x183428185a781ee 0x44c03883da8b53 0x2acc26482f700a2 0x4a409588e5058a) (w 0x140c2d4868d024a 0x177c03843db8c1a 0x10d22d4c68d1566 0x100412d45ab8ad2)) (q (w 0x96e07b89790a2a 0x85c2f245b98636 0x170e18d8b248b83 0x78a2edc3850a91) (w 0x12942e541e39566 0x42608489c0894b 0x17de3e386230f85 0x3dc161815109a5)))) (q (q (q (w 0x181c1ed415183be 0x238404d870c87b7 0x12fc1a245ff8526 0x22a43ca83458ade) (w 0x17fc2ba8ad50f02 0x2ce422c8923100e 0x1834281884910be 0x12fe4da888507b6)) (q (w 0x13622bac95b0f2d 0x188414b8b35068a 0x11a425f84db12f6 0x170a14bc885136a) (w 0x183428182970cba 0x2b543c0429787b6 0x136c31d43458f8e 0xa5e3038296897f))) (q (q (w 0x2be40ca84e91641 0x14402985ad05fe 0xc2c14982550b8a 0xbfe1ed860d0a06) (w 0x2ce41a282a9056d 0xaa43c142b788d2 0x136c3108263147e 0xbfc4bd8469056e)) (q (w 0x140c44583db052e 0x15f458e89b50c1a 0x98e14b860d0a06 0xaf214bc99b03e9) (w 0x98c08641f583ea 0x209c12d8a168553 0xf6c13182a9061e 0x26fa131c60d0a06))))) (q (q (q (q (w 0xd440e042a98b56 0x1e1215bc45b08be 0x1312134c26104d2 0x48417fc4cb1306) (w 0xf1c1fa842e868b 0xadc1a243db8792 0x144c2d342b788be 0x169a1a2c2630c0e)) (q (w 0xd844a344d98c0e 0x1884281c819100e 0x120c09a81a88afb 0xd145b341a989b6) (w 0x98c14989cc868b 0x3fc53245a7868a 0xd1423b85ab1406 0x15ac08845ff84c6))) (q (q (w 0x255a088c6670452 0x1ebc3e3878104ca 0x17fc15485d884cb 0xa9c23b81110553) (w 0x1eb2088c263068a 0x126c22f8121061a 0x2c72153c263068a 0x98c28982a70222)) (q (w 0x98c28982a88223 0xaa62008014854f 0x5440b9819702a9 0x15a407f82a903be) (w 0xa9c289826308ee 0x4442d3834504c6 0x545c983ee81ff 0x4440ef8af28223)))) (q (q (q (w 0x126c22d845f071e 0x2c7413180ff0a26 0x1d343b4869881ff 0x13c2d841118e6a) (w 0x3fc5b3415180a2 0xc6c12d85d681ff 0xc3c3294173913a 0x6fc56784d8832f)) (q (w 0x3fe13180ff0a22 0xc5c559878b1751 0x25e400a425b81ee 0x98e20080f712da) (w 0x2dfc0ee83890585 0x209c5c187ae854f 0x80610081708553 0x1e5c16a826912a5))) (q (q (w 0x18843fb87c90f62 0x142c13142698a06 0x1fd418182a8868b 0x1e0a154c85f0f8e) (w 0x20a43e487b10d2e 0x20a154c2a90c42 0x142c07b89bf054e 0x96e12d80fe854f)) (q (w 0xa9e58e82a701fd 0x11de02984ed0eed 0xaa613182f90551 0x9a4332856b0519) (w 0xbcc1cd83930552 0x7742d78b8710f2 0x181c07f825b0356 0x3fc2858b1d054e))))))) (q (w 0xc3423b85c484b7 0x96e12d80ff163a 0x96a134c0f70f59 0x1eb212dc0ff0a16) (w 0x117c146c0f7024e 0x3fc12d8507092e 0x12dc60d090a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117025214377279707),(2,1049465171914481850),(3,14794586003383372529668),(4,477895936966067005749161418775),(5,1144050660432199899),(6,1040437629345521833),(10,13020446866),(11,188186834760201105790816354310),(12,77078171666487937311948983),(13,152462619176803634046282378522160112435221),(14,2535541387423584383492231933329414),(15,460536666566192133118213062684),(16,1153061708313092289),(17,60480052404303),(18,210470662604424519479910858758),(19,48384350740502),(20,145140367032329),(22,843783),(24,140204444532860),(25,563009333223759925),(26,145138219417609),(27,12396644407632502292552),(28,41210124826677110246101892497390469272),(30,11275534473),(31,13423149193),(32,12080996517),(33,8670956106328527184019),(34,4464548965584269221913),(35,76775054254389657311477833),(36,1008922872884437017),(37,1148547113099509926),(38,1058448727910678691),(42,13691617436),(44,1824000733125672966),(45,1035945575461879825),(46,35738289111057),(47,837768498012586042),(48,14362820694),(51,1270064574820999191),(52,140203706269851),(53,90553272439858168497290313581567324279365373668671492),(54,98966449619093),(55,954869236425367636),(58,270246767524782099),(63,4612231016111216959541),(64,562998337637425177),(65,1058469622390153388),(66,4464548962836026925085),(67,10182836931263069331474),(68,10182981046451145187346),(72,7859218298442515480729),(73,237708063293524587013294129158),(74,25692219556204164505796614),(75,123709756711099),(76,954862087519273109),(78,292766964886396967),(82,270246767524896803),(85,761933),(88,544968543952085028),(94,42207755695471919697598559764458971239),(95,8560050449808729636913),(96,1148550412104114359),(97,463924094040727625),(98,153824745240926052197010093175284676214788),(99,17115595513201056166055522691388145668),(100,900788101369757781),(112,972882535221764232),(114,72544035543945052127821936),(117,7969961814928219381896),(127,1121522766086627540),(130,48384216375325),(131,8670956121172873871555),(132,628940038957635722328054972542),(133,1071985916682657962),(134,17047404630),(136,70726071508521988609376284),(153,3691705593568300901959476369817604),(155,23576414872910430409523206),(156,3579091737047499776021),(159,42207755774710661493520277765537153150),(161,8670969634171584471212),(164,563016479579480089),(165,7248076835),(166,436899197540294678),(168,16108069021),(172,17115270955029689704737737296297639940),(175,802213558460706178245289640005),(176,544969643463712790),(179,10773132750418941878306),(183,62129655570479),(184,98967590576290),(185,9408920467960976040123),(187,131954281783473),(188,4382250257419724846542993154581723137179697156),(195,10846928735012546469922),(196,10847144907794660253730),(197,14228602964),(203,1153061707239137467),(206,14631395525),(207,311984466277949306299178156038),(208,1085498367583641769),(209,8486488680435711230102),(210,999919528095236283),(211,563016478237302820),(212,4543720310856381604701629596737601),(213,8670983146620136677548),(216,1071985918763294925),(221,15705358438),(222,554661822215587186933974368281),(223,9187514498682141180090),(224,122060489179287),(225,103913848504373),(226,8486515704233505497288),(227,140754603065563),(234,211693924048470051),(235,292768064398073901),(236,855786745148760218),(241,8633932013241084690586),(245,5030616995679154590192902064652341),(250,855787295844139173),(251,8781708630563980001436),(252,13423296584),(253,963886876812320857),(256,130304208838818),(258,1541621604640814286542194696388612),(264,68723235266605),(266,64382716206256697879199880),(268,8486502193434690511048),(271,11215908654132681343016),(272,999920628009640090),(277,1008926177526521949),(285,8670965130571285889173),(295,1071985916615409820),(296,132507057873052),(300,1013431976647631035),(301,1144051209986597076),(305,1058467972921147579),(306,6715425574334409383972),(308,122060489081019),(309,391848905669009433),(313,140203706269847),(314,1085498367852232860),(316,1071985916682657955),(317,15436562534),(319,74960485185585412803067961),(326,122060489056407),(328,4464404833902310891568),(331,128655008555173),(332,8560194581487600410695),(333,12885426235),(335,20771641845888319491877833751430037510),(336,9482775008147238813887),(337,60480052191279),(344,102266796220470),(347,1053964373293990103),(352,7527140881267734954138),(356,58337681405931763935813792),(358,423386749323485251),(359,265743167897444377),(360,508967237542551600),(367,1541621604640814286542195166150660),(368,8080592741425252499626),(374,112163139592373),(375,140203706269889),(376,7121289988698977624212),(377,14228742341),(378,106663836426386),(383,1053964373293809818),(386,12483739702),(388,14905536699748875419694),(401,2292105426830756147328236197560324),(404,1835104),(408,837769590410248214),(413,140203706294455),(417,633897842784590576046535147680),(418,1058469622188589243),(420,129207382008003),(421,54832805001733338533670894058663870531),(422,17047535718),(428,58830784749615),(430,140203706007707),(434,11953868503918762827842),(439,1153061708514549982),(440,118478899786350504053964806),(441,128655746375744),(442,1148544913472209082),(444,4169428067158132719663),(448,1148548761762881719),(449,70125113998057619821199513),(452,15906611389),(453,12027736546106405347394),(454,1148550411634155686),(458,1040449724778561682),(464,3579091739247060246597),(467,563003285574426692),(468,3579091737048842248221),(470,72544035688075634574065749),(471,7896107285736133083239),(473,7933059319581545537683),(475,572010484828921881),(478,614087779878332905628848242750),(479,1144030867007455301),(485,1148538315932778694),(487,106115154387110),(488,139650460008573),(493,72544109475053028991615112),(495,292768064330965030),(497,20771641833508919099024031002103169028),(503,999919526350061715),(511,436900846740512838),(512,1058467972921188539),(516,153825576008423417467642046620293482545158),(523,1062978718434615466),(524,508967238213673033),(527,12953510041),(528,12396716465226540220488),(529,8744806156658789417129),(532,72846340934452039373889689),(537,7084387493899038818342),(538,131957301944492),(542,7932969249239876427929),(543,963838497361027145),(547,963880279742464103),(556,1144046255069847655),(558,8302034750497564967062),(560,1044962120633442470),(561,122060489179323),(567,8389238857),(568,569520125813280597887402352725),(571,8670983146620136825019),(572,1751943139087745030),(576,77380144799411771832705225),(577,12483493912),(582,122060556427411),(583,2089303614319446441791364811325444),(588,17181958382),(593,1058449279075852442),(594,311994743918519647699533430790),(596,1148554809949610209),(600,1153061708111864023),(602,7583735853),(605,973055026611777723144559788036),(606,8228243272802927886523),(607,563009333559468092),(608,1008922878186299481),(611,120960977551511),(617,112162871140533),(620,75263897412275216032727227),(628,1121528813333258409),(631,74961887183172110514094142),(639,1144046255204180077),(640,71335294313368899676373162),(662,1062978718233223331),(664,1248973776296375370108051939218249912894717973),(667,574473698252265855907775398024),(673,1080966173539663932),(682,7181082669),(685,66526628192329),(692,123160135106733),(698,1144006672785440821),(701,14462751801482010001480),(702,954873084246294655),(713,14942204997467551956996),(714,4169401061505099178013),(715,68726657818665),(716,7181344845),(717,72845197051658138817970329),(722,563012083210788909),(724,552179292971226124911725691027),(725,1080994217731006676),(732,140203504918715),(736,508967238280683567),(737,140754602909883),(738,8670956115125022998715),(739,109963646050376),(742,311994441502579288906634756102),(749,60480052453443),(751,864795044384964757),(758,562985691307745300),(759,1071985918628880557),(763,15704965174),(764,544983389372465174),(782,1049443179064270998),(789,1785983),(791,14630748267),(802,72846082535912671397879968),(806,508960089911664710),(820,8707921669112951423148),(825,14351864145614343290884),(827,14499438098204019703812),(828,1541621601013594069809542570573828),(829,14647012050793696116740),(830,14794631044877875544068),(831,1842015131635154950),(834,3252489),(835,1058467972988494019),(836,62129655504975),(837,14315015698961427202052),(838,14966816955),(839,14610163604140780027908),(840,1805986334616190982),(841,65289410679062857581273236),(842,3186983),(844,193141617416390629397702426628),(845,1783468336479338502),(846,61028801634383),(847,3219749),(849,1040437629546848425),(850,311989907624873321230091026438),(851,3252501),(853,4612172442925433028637),(854,77682892866741631346016448),(856,3219739),(858,14765744330),(860,3219787),(862,3219805),(863,999917329071677590),(864,3252519),(866,126457461932231),(871,7248257069),(874,14314961658515886014504),(875,106663500726409),(877,3252549),(884,117269973957713831009583108),(890,1947341606001797778061369811271684),(892,8670956115125022974135),(897,8389304397),(902,9371909876321264345110),(905,1148550411634417830),(906,62129789821008),(907,508967238213836873),(912,1153061708312879291),(913,1148550412104114363),(914,1148550411902787771),(916,68727060471849),(917,855785096552456355),(919,1071986469458370723),(923,1148520721666203814),(924,292766964819337252),(925,562985691240636452),(927,106663500726396),(931,65289410679062857581273238),(941,8670956115124821647541),(952,554655172902200414873576251444),(953,864791194214801465),(963,17047175293),(965,123709890977964),(974,105565599539264),(975,72544183289049822015160372),(976,16107651184),(977,131957099823172),(979,74961887183174310477234300),(980,16108044356),(982,999919526551707802),(986,1058469622188695724),(987,72544183289049822015176758),(988,923343489412268188),(989,117660227444822),(992,120410214858907),(1004,1008923978503880793),(1009,72544183289049822015258688),(1010,121510263587013),(1017,17047175226),(1021,15033172027),(1026,1117015867253129305),(1034,1080987070099226717),(1042,15704998012),(1053,72544183262020521629155434),(1054,15705227350),(1055,1917114),(1066,74962256307222364193259588),(1072,1117015867253227609),(1073,864791196093849657),(1074,76775017779790702137253977),(1075,1765453937969856518),(1076,255041944849009797556290584580),(1077,255039224581488759048977383428),(1078,1040453574143418569),(1079,869299194237984922),(1081,7453367418514316132439),(1082,116560715817044),(1086,62129588461606),(1087,14499483139698522718212),(1089,15034171488),(1090,17047486560),(1091,103366643761307),(1093,15033917536),(1094,140203706212542),(1095,60480052453449),(1097,140200350539930),(1099,391847256200241177),(1100,106115490078874),(1101,999920078253678739),(1102,140203706212539),(1103,120960977461402),(1104,990912327162749082),(1106,2089303614319446410256819423412228),(1107,1523839),(1108,60480052191273),(1109,1148554810352320734),(1110,1071985917487964323),(1111,5704851492),(1112,1040449725718405270),(1114,72846303896839356083912840),(1115,1040449724912836774),(1116,56630755123279),(1117,5),(1118,1148538315932745878),(1119,1013431976647631002),(1120,1058467972921188506),(1121,77380144655278989020307616),(1122,120410953269398),(1123,1148541614467752086),(1124,869299193969549462),(1125,1148524020402397338),(1126,5906276357),(1127,131956026089584),(1128,77682892619015061048082582),(1129,8389533732),(1131,1013430327178879126),(1133,1085498367583903945),(1134,1148521271623344282),(1135,1071984270166646953),(1136,869297544769233046),(1137,69826572509222),(1138,8265136757100646998196),(1141,986392784549527699),(1142,3578961118364319522841),(1145,70125667485961969869537416),(1146,574473699433001615455245844616),(1147,981901275388715101),(1148,1153061707239137463),(1149,121510263562434),(1150,140754602934465),(1154,463922444571959369),(1157,11208081511),(1159,140204444491966),(1160,1008928377020252357),(1161,292764765124861984),(1162,30790016966703),(1163,60755311598650549368701076),(1164,14630748219),(1165,16118471665027722502496899308154044420),(1167,292766415130648598),(1170,1080966173539803194),(1171,1148539963521687590),(1173,508966138030923824),(1175,8634076146023561388179),(1176,131956429430987),(1178,436899197473169488),(1179,50583441154121),(1180,508967238280683561),(1181,423386749323370521),(1182,544987237797502998),(1183,83019436851287),(1184,4464548966684787482649),(1185,8855446083757605028049),(1188,109407715917911),(1189,60480052191267),(1190,3579091739248066535445),(1192,779216205366214819),(1193,32989107363881),(1197,7248191529),(1198,131954281685163),(1200,1153061707440644286),(1201,62129588461638),(1202,9372026983113165684938),(1203,61026653888559),(1204,68727060791356),(1205,8389533764),(1207,7584178212),(1208,1613932),(1209,837761893560393765),(1212,1058450378587398298),(1213,2039860),(1216,58337681405927365620793497),(1218,68727060734025),(1219,1153061708111864030),(1220,68727060938832),(1221,544987237797257241),(1223,508966136890007593),(1224,128654941069364),(1225,77078171666487937311948987),(1227,15705137349),(1230,140754602934455),(1231,53332488659017),(1232,292766415130648614),(1233,104465954168985),(1234,9187383865151929393302),(1235,436899747228983364),(1236,1157531219791372454),(1237,423386749323583567),(1238,436897548205678624),(1239,391853304453718041),(1240,1040435979876753577),(1241,116560313409685),(1242,17047388244),(1243,118210520432791),(1244,120410952859795),(1246,70126220762172394527023240),(1247,122060556427451),(1248,1144020968852832382),(1250,1153058407294771353),(1251,140202632265839),(1252,140754603065567),(1253,14966784183),(1255,106663500783767),(1256,62129789599789),(1258,15705210964),(1259,77077323035183657678020761),(1260,119860995530836),(1263,1148548761561784510),(1265,88255385108873683681992741),(1267,382821912990105619),(1268,508967238280945743),(1270,1058450378654703779),(1272,436900846740365337),(1275,1058466322244468931),(1276,98967321804908),(1277,104466222637207),(1278,119859250700378),(1279,14631256189),(1280,8043600154838470156311),(1283,16108044397),(1284,15705260157),(1285,15704998013),(1286,1085498367583789254),(1290,122060556427455),(1292,279803768318201326599630012420),(1293,14765744319),(1295,8043744303012364673108),(1296,50583441154125),(1297,53332220223565),(1299,140202162569366),(1300,119860459299015),(1301,4169256928723025174569),(1302,98967321804837),(1303,8855491107651666583633),(1304,508967236401635369),(1305,2679109),(1306,4169256928723025199145),(1307,4612122919274195558473),(1313,164713781164942721221635158832751331819524),(1314,1085496718383702214),(1315,62129789739085),(1318,1071986469458256035),(1319,139654083879024),(1320,414379549934395411),(1324,3578961118364252413977),(1325,2080986),(1327,102266125508775),(1328,1081705935646520989771220476756733326664974340),(1334,986405430141468826),(1335,463924094242054217),(1336,2080827),(1337,1148538315932745883),(1339,103915929772194),(1340,423386749323091987),(1341,118478309418473755217362950),(1342,121510733455532),(1343,9372063005311704744025),(1346,123159329726664),(1349,436897548071247901),(1350,14647093112288856678418),(1351,963880279742406727),(1353,126456320467046),(1357,5906292743),(1358,7584202769),(1359,9150593986731289845845),(1363,70125667436420724566597785),(1364,30790016950294),(1365,119861129748566),(1366,15033409632),(1368,112163139592379),(1369,104466155413658),(1370,126458200121541),(1374,68725651284013),(1375,15705112648),(1376,1541591888941272553707278082113540),(1378,4611978786491785977888),(1380,1724175665335251888982071854546948),(1381,140200014823571),(1384,1153061708111863998),(1387,70125519893996081396629640),(1389,4464621008333893500969),(1390,4169450602749328105513),(1391,122060220711059),(1393,1148547113099706558),(1394,544988887333396550),(1395,8560212598639050645640),(1396,1062978718233239725),(1397,74961223073362758620119098),(1399,122608164495530),(1400,1035947767908507733),(1401,12550750359),(1403,571992890562502694),(1406,16643981419),(1407,16644915320),(1409,128658296512614),(1410,999919528095088794),(1411,1148554809278423230),(1412,4169450585156001128495),(1413,999917328266371222),(1415,3247009798679496687645),(1416,48384216539213),(1417,544986138285875220),(1418,121501941145620),(1422,2081002),(1423,17114603713),(1426,140754602909886),(1427,131957099823140),(1429,17047568509),(1430,8781695141205104722082),(1432,9371954913422955495513),(1433,9372026976514685665375),(1435,563003285439946777),(1436,1144037465016729695),(1437,8707709976289488486468),(1438,140754602934459),(1440,8634085142771884965977),(1442,292768064330965014),(1445,8855491124151589601404),(1449,131953878605936),(1450,9371765743541136859193),(1451,16644522104),(1455,122060220711067),(1457,17046683707),(1459,2080954),(1461,17047683192),(1462,9371756706650638450708),(1463,544986138285875268),(1465,1058467972921188543),(1466,1008923972597653593),(1467,544992183921860649),(1468,136351925117048),(1475,1062978718233223341),(1476,131957099831408),(1477,16108044400),(1479,1013430327111753878),(1480,8486466154186136076376),(1481,106663500767381),(1482,71939794188739549450485915),(1484,8486340036906580205678),(1485,69520097595852802864996462),(1486,48384216432669),(1488,1035945575462174830),(1491,9445881516151193452734),(1494,9371810779537410564153),(1495,1008922877246545978),(1497,3431387164674863005725),(1506,8117553791814291906722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1846902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1424583831b037d 0x2c7207fc0ff04b6 0x51c09641bf84c6 0xc3426c41478172) (w 0x88449741bf837e 0x210423488268443 0xa9e02887b884b7 0x2062154c8e50989)) (q (w 0x88444d425b84b6 0xc5c1a240f981f2 0x201c23584388443 0x1f221c9c8271032) (w 0xe4c31087f707be 0x25ec0ba8193134a 0x1fd41308a348727 0x98642b87c70f2a))) (q (q (w 0x21643fb8a2b0f2d 0x2694130c2610c42 0x25ec1c98557072e 0x13340398099058e) (w 0xbe4093811d0086 0xd1400a8a1b07de 0x6ac02782210802 0x10e07f81bf0c0e)) (q (w 0x264021849f11ad 0x541f78127061a 0x181c0278401068a 0x14e2021c1bf0356) (w 0x47404c860f095a 0x10041a2801507de 0x10b40d5804f0c0e 0x10c2b181bf08ee)))) (q (q (q (w 0x634130404381fe 0xb0c16381ff02aa 0xbe418b830d01ee 0x3fc0d5897b04c6) (w 0x2c7402181df037e 0x7742d785888087 0x2c742e781ab0133 0x10e07f8043037e)) (q (w 0x78c16241ab8a16 0x4a409585a8837f 0x1ad447282be83c7 0x4ac0f1801507ae) (w 0x6ac303804301ee 0x25e458e41ab963a 0x10c0d580f70256 0x1fd418187c68357))) (q (q (w 0xd4c1fd85c483c7 0x6ac09586b50722 0x2c741eb804301fe 0x210c1ff88088443) (w 0x193442042619052 0x9843108857100e 0x15f4130430380de 0xa4e14989ca84c3)) (q (w 0x96e40c825b0871 0x188440d8b310871 0xf5435a84cd04b6 0x5403885c500e6) (w 0x25e428581290442 0x6ac09580f7163a 0x1ad2110c0430a26 0x96e1eb83530fca))))) (q (q (q (q (w 0x16140398b150d69 0x96c00a88eb00e2 0x15442ab819300de 0x2c744bc80ff0252) (w 0x6ac149812b01ee 0x142c28982210fb2 0xc0c130425b8086 0x13dc110825b06ee)) (q (w 0x4ac07b886f0a16 0x88602185130356 0x2acc30786150685 0x6ac08f82210aca) (w 0x10c09580f701fe 0x173c4bc8b2c8443 0x4ac07b8293163a 0x8842ae81ab09d2))) (q (q (w 0x6fa021c04301fe 0x9a20d5c0f70636 0x10c110c5150636 0x96e52c87ae8087) (w 0x1f7c3fa88410f02 0xa4e14d87ca84c3 0x972181c46f0811 0x2ad41ed43438242)) (q (w 0xc6c07b8146868b 0xf6e2e988aa8727 0x18141f7c6710b85 0x10b609d898087ff) (w 0xffc187851504d1 0x69618c81a484d3 0x9a628a825904d1 0x195a0f5c62303d5)))) (q (q (q (w 0x11ae2e983ff8636 0x2642134c51504d2 0x9a441f41eb83d6 0x17e313805e84d3) (w 0x2b8a034c0690989 0x18141504477942a 0x12162ea864f15c6 0x162458281db0325)) (q (w 0x15842fa8123063a 0x12141cb804b0aa2 0x1454571864f16e6 0x2b8a24bc2690baa) (w 0x125c28488bf0246 0x1444034426984d2 0x1a42a78b5e80d3 0x1a61348511098a))) (q (q (w 0xf340e9857f1075 0x3dc33884cb0582 0x264c2d985c30636 0x9a42888a0709e2) (w 0x1a641f860500d2 0x14445c78121117d 0x97c12685f683a7 0x26c08d8175067a)) (q (w 0xe540f984650aae 0x19c40ec8ab10582 0x13c42e1831b01ee 0x69407c89bf14fa) (w 0x74c03485110c0a 0x2272034c83f04d2 0x20fc03482690ba6 0x6962ea889c80d3)))))) (q (q (q (q (q (w 0x2b8c2428127171d 0x74e03482690a22 0x21043ef825b0fe9 0x18dc4b9823683b3) (w 0x76402f87710c4e 0xecc13f805f8906 0xc7408e8561055a 0x7cc00a85fd0c12)) (q (w 0x9442158589149a 0x11dc2798a7d09e2 0x2dcc17c85d50c0a 0x197c2888ae3034a) (w 0x1a425881d30cc2 0x188c41d406984d2 0x74e28a89be834b 0x1984329425b907e))) (q (q (w 0x213445c830284d3 0x21143a688211006 0x16c5a586ab0c46 0xc6450387b704da) (w 0x19c43f18b2505f2 0x96c53e81e500d2 0x200a13fc605100a 0x2c0c3118821111e)) (q (w 0x4cc42842c19742 0x1cf43b58827100e 0x259c25241339092 0x188c41087c31172) (w 0x2c0c02d8863005a 0x177431e82c10266 0x4ce07b8ab280b7 0xc64304806900b5)))) (q (q (q (w 0x96c53e827f0266 0x14aa02dc605100a 0xdfc4d7816f026e 0x200c4268a2f1172) (w 0x222c31182dd1042 0x1e7c581863b005a 0x1edc4028a071696 0xc3c134402d863e)) (q (w 0x16cc50381a484ff 0x2d2c0168019034b 0x96c02d827f099a 0x182430280690a2a) (w 0x5b40e84019907e 0x3540e4402d844a 0x16e232845b0072 0x22a41bb81750f2a))) (q (q (w 0x16cc2f985490a96 0x212430289df0ca6 0xe206ac7c700d2 0x8940ba809b0d7e) (w 0xbe427783df02c2 0x1fd4302800101aa 0x3563e380690f5e 0x15241be85050741)) (q (w 0xd7c43f86fb0af2 0x1ce42a0853f05a6 0x12e43e380d502ae 0x1cf422781e50c7a) (w 0x201c03488490ed6 0x4ca06ac7f50f5e 0x35442842c18632 0x5cc16084cd1082))))) (q (q (q (q (w 0x96c53e80690032 0x5d402d40d58a2a 0x16e2a4854b06ee 0x10441ef85470749) (w 0x16cc4ef85fd05f2 0xb4c0ab805a85a7 0x69c112858f0a76 0x1fbc3e181eb0066)) (q (w 0x2c0c31188030f56 0x1a430280010a2a 0x16c3118b4080b7 0x1a40b982c101aa) (w 0x96c00c8a7d099a 0x1c5c42b405b907e 0x694420880710a2 0xc3c13f89df0b66))) (q (q (w 0x35602d80190a2a 0x21fc103837d10cd 0xb444b1887d02e7 0x23f20d2c5b50832) (w 0xb3c0d288570cc2 0x1ebc3ef878104fa 0x1d3c420880710a2 0x282c424873d0ed6)) (q (w 0x16c06a82190926 0x29f40f2851500d2 0x66304801904b6 0x96400c860515fd) (w 0x95a00cc83f0a2a 0x16e400c405b8516 0x181433881c681ab 0x9ec2d9843e834b)))) (q (q (q (w 0x69e03480d5034a 0x69c313888f0fa1 0x3540d2827b0b66 0x69606a81f900d2) (w 0x194c5b981270345 0x1a43028671034a 0xbba0d1c5150032 0x9ea0d1c1a30a2a)) (q (w 0x207a0d2c06901aa 0x10744c441a7911e 0x71c4478822838f 0x111c2e385b3034e) (w 0x3540d185b3034a 0x291c0b98548834b 0x10744e882d10a96 0x1f7c3c0827d059e))) (q (q (w 0x1d3c420880710ae 0x5ce3d7873d0ed6 0x1f6c20e89250bc5 0x69e2d986270faa) (w 0x1a1c262839914e5 0x5cc0d385c6838f 0x124c0d185b304f6 0x1a406a81a50432)) (q (w 0xa8432741738a2a 0x18240b941a393be 0x14542e883fe82e7 0x8942fe41a58032) (w 0x132c5828a850b5e 0x17c04680d8834f 0x293401f83bd055a 0x2c140d388630b5e))))))) (q (q (q (q (q (q (w 0x474091831d024e 0x145417c8b73062a 0x1a43028001034a 0xfe00c81730ba2) (w 0xf5407782511729 0x17e34384c3098a 0x174428a803f0cad 0xfe304801902e6)) (q (w 0x16cc5d083af1525 0x7142dc81230cae 0xfc00c88bf00d2 0x2640a140198a2a) (w 0x216c06a8b78807f 0x278a00cc6050032 0x16d443e85e503d2 0x15cc01e83c480d3))) (q (q (w 0x5ce1c8835281ab 0x6961f383e10a49 0x9720d3c5491091 0xc6c09941c58136) (w 0x1d1a099c1d314fa 0x4cc41f41e5854a 0x81e1a882fe83d7 0x117c002839b0781)) (q (w 0x129c2dc8121090a 0x130c49881eb0d0e 0x2e62112c019098a 0x195c0b481db0b66) (w 0x1b5c077812300aa 0x141cd83c501aa 0xf5434381d3090a 0x18140f584c31262)))) (q (q (q (w 0x894036844d0922 0x3d400c8515098a 0x5a63048515098a 0x9ea112c2af0391) (w 0x96e2d982598a92 0xddc53e839b0bde 0x1400c842f0782 0x145424284f10266)) (q (w 0xa860b4844103d6 0xddc150825b0345 0x4cc002842f0782 0x121422084f10032) (w 0x18140f5851502d2 0x5a624281ea8267 0x2cea150c7c11609 0xabe06e83330672))) (q (q (w 0xd141578b9b0079 0x117c2d985810ce2 0x140ed86570ca6 0xa8450d81190242) (w 0x130c26285b9002a 0x5a422284430896 0xd540f586050a2a 0x64099836d06d2)) (q (w 0x1454222848c82d3 0x392099c13302d2 0x39612b87a71312 0xe6c1e3803b01ae) (w 0x231c20880050b66 0x4842998ae30cae 0x16e409e8b1f0246 0x1814250844d00da))))) (q (q (q (q (w 0x22fc00c84eb0d0e 0x1b60f581330a12 0x16cc5cd82b301c9 0x198c2258657042a) (w 0x14cc29a84110776 0x46409081db15c6 0x16e404180151436 0x1a1c30284a100da)) (q (w 0x142445f801909d6 0x3d430481eb0266 0x1b60998509117e 0x37410a803b0559) (w 0x35e2af80008107 0x2a9a072c03b0395 0x124415b40f5894e 0x17c41e041198032))) (q (q (w 0xffc2658653040e 0x35c25380f70636 0x1454302801900da 0x46407c83928267) (w 0x74c2798a7d0582 0x1b413f85150266 0x193a07cc83f0a2a 0x265c23141198cc2)) (q (w 0x3e641f80f90a2a 0x17ea099c03b0429 0x174402f4169844e 0x17e07c851500da) (w 0xfe03685d1007d 0x20e253808d0105 0x120c0de80a10561 0x218c04182610662)))) (q (q (q (w 0xbe408e831d024e 0x2d422f40838cae 0x545ab80830922 0x14543028019007e) (w 0x13cc1288a4d0bde 0x29f403680f90ba2 0x5a201fc60900be 0x29f4128803f0cc2)) (q (w 0x181406b805f09e6 0x1b407c85d10032 0x142432f8480807f 0x6600c806d007e) (w 0x21a42d0815b0a7d 0xfe1c280a3018a 0x10e202fc01913a9 0x4da036c4dd129a))) (q (q (w 0x1494294893b09ba 0x212442087c7070e 0x28613682488107 0x23ca062c0190315) (w 0x290a06bc4b3007a 0x20e43df8387070a 0x189c3e340f9805e 0x22e401f893c826f)) (q (w 0x20c20d806d08a6 0x1cf43a787c708a6 0x1b642b876b1092 0x288c01f85bd0a95) (w 0xe1c1c2886b08d2 0x114c29380fd0146 0xfe2348439127a 0xb2c19281e70571)))))) (q (q (q (q (q (w 0x3f64988ad68107 0x3e422988b90d49 0x233441c87650faa 0xd6c1a540f99536) (w 0x6f634f816682d3 0x28c2a6816910d5 0xdcc3fa416988a2 0x1a2c0f886ce83a7)) (q (w 0x21fa082c8cd020a 0x76e2cc8555010a 0x1fc0f68627003d 0x172a00fc70311a6) (w 0x5a406341e78e12 0x9b403d86eb018f 0x1d643d986990cfe 0x13ec4668627157a))) (q (q (w 0xd8c26d84391536 0x7ae556879d074e 0x1faa033c0670105 0x7c63ea87bf05f6) (w 0x2862103c043107d 0x1c542aa85e50412 0x17e43a442158b22 0x114a113c02f0056)) (q (w 0x28c013426189f6 0x1d22013c4790ce6 0xae017802b08ae 0xc8a150c0ad00b5) (w 0x23342f285e31622 0xc8c19242af953a 0x25bc25d80688567 0x614433869f0b22)))) (q (q (q (w 0x2a7445c887d119a 0xc0412440698b6a 0xe1c13042b7830a 0x17741f7883e84c3) (w 0x188c03487c68573 0xb0628a846a80d3 0x92c44b80a3010d 0x288c55e867d0d52)) (q (w 0xb041f742cb961e 0x3943ca42c1907e 0x16cc2f988a91742 0x54c0a386570ca6) (w 0xafc16282eb052e 0x6ac07b831b001e 0x219c0ed87af0a2a 0x2104428826106b2))) (q (q (w 0x23340dd8b8b0ed6 0x1ec063400f8056 0xc0453d81110d72 0x2af451187690872) (w 0x6c165826d09b6 0xf8c5118abd06c2 0xe9c21c86230ed2 0x233445c888b09b6)) (q (w 0x12e4015800f04da 0x17c0e985f70376 0x218415c8b8b0002 0x224a000c2c10032) (w 0x441e400f81ee 0x24dc55f4001907e 0xf44798ba108e2 0x1cdc25989d50512))))) (q (q (q (q (w 0xaa41cd81530542 0x3dc0078013058a 0x19c42f585d30356 0xe0418c85b30ca6) (w 0x400c88610a2a 0xc741504001907e 0x60008afe8037 0x58201ec5d30231)) (q (w 0x2c9c01282150146 0x1d3c39e876b0f46 0x1ebc3e3885710a2 0x145401e89930b66) (w 0x209442087af010a 0x31e171800e80f7 0x19ec01380a31551 0x20fa013c68f0d16))) (q (q (w 0x209c000807b018e 0x6444d4407b80be 0xc4c07b800f037e 0x403d88f9107e) (w 0x1fc3d5400f8a2a 0xf44458623109a 0x17c00080c70a2a 0x215a007c83f001e)) (q (w 0x2144424806904d2 0xc3c28a874f1082 0xd8c0f68110807b 0x984080816f11a6) (w 0x2c4c3118b030c76 0x136c2ee8a0710aa 0x3c4ea803d1116 0x17e00c88610002)))) (q (q (q (w 0xf402f827f1711 0x2184000800f13aa 0xf641e80190a2a 0x17e1c1814f0331) (w 0x195a01ec03d107d 0x23e433083130bae 0x401e800f0a2a 0x1454131800195fe)) (q (w 0xc64131400f8636 0x1acc0748082807b 0x92c0518007004e 0x9b40c28248800f) (w 0x20e43f581f101f2 0x13341aa843680d3 0x2b8a03dc68713ee 0x54c0c94083863a))) (q (q (w 0xe5c2c4804b018f 0x17542af85610bea 0x10cc12482b081d3 0xb2c21c40f990c6) (w 0x1f7c5d787b304da 0x4463ea871f0eb2 0x44408cc0a1026d 0xa4c0ba80f90462)) (q (w 0x62c03080e90aa6 0xbe418a8b730ce2 0x145457185d50c9e 0x64007800110c2) (w 0x21fc0f583a881d3 0xa7c088830110ce 0x2dbc1b18abd04c2 0x1f7c5d787b30872)))))))) (q (q (q (q (q (q (q (w 0x1f5438f87450eb2 0x1a603487be81f3 0x28c358806714c1 0x92c0c2818310ce) (w 0xbec4d0805d161e 0x233409b802b04c2 0xac13681368057 0x1a4149818b01f2)) (q (w 0x2184030827b0316 0x1f6c080801e8057 0x19845d340678a86 0x2ebc0338b1280d3) (w 0x16f415140678fbe 0x271c4a5817881f3 0x1bac0b485f9070a 0x3e4036867f10ce))) (q (q (w 0x1dac42b87c71446 0x145400085770972 0x19c13088cd044e 0x2184007827b0652) (w 0xca403386270032 0xac03480c5063e 0x12e431e8577001e 0x3a400c85150002)) (q (w 0xac18a800f00c2 0x15dc31e84b901d2 0xae00c800f0002 0x1b632b86ad0ca5) (w 0x1454000802b063a 0x19e03387d481d3 0x1ec1e7841f01ad 0xeb42a5837702ea)))) (q (q (q (w 0x19c3138861034e 0x9ec0c5831f000a 0x1a432b85b300c2 0xac04180e90626) (w 0x3c00080190a2a 0xae00c88748003 0x6007800116ad 0x3dc0d5801305fd)) (q (w 0x1f5a007c83f0a2a 0x2bc58540618a92 0x130449b81f880cf 0x236c26284cd018a) (w 0x2b8c2ea81230346 0x145400085b90032 0x83c34c40d7801e 0x1142a68abd081a))) (q (q (w 0x1d643e587df0352 0x22ec24187d50e8a 0x2dcc4dc8014808b 0x5d405f832a81d3) (w 0x76205fc119026a 0x189c3d380bf02d6 0x143fd80e90536 0x13d408a82f9076a)) (q (w 0x131424184cb07aa 0x19c3b980190246 0x2dcc06b88bd0732 0x1b4093845f0b72) (w 0x2fe0008515001e 0xddc05f804500c1 0x119c062827b099a 0x22f41cc806708be))))) (q (q (q (q (w 0x16e45b980d7024e 0x132c1ea84f501f6 0x3c0368123098a 0x11600c80010a2a) (w 0xe642b484350cd1 0x2bc03388bd038e 0x862030c5b90032 0x2baa05fc019096e)) (q (w 0x1f543ed87df003e 0x2aa4528806a803f 0x1f1c13287af04ce 0x189c54e873d1082) (w 0x454178801f0f42 0x133427a80fb022e 0xf5404d8121098a 0xf2c46280d5002a))) (q (q (w 0x964017837715be 0x250c18f827b0316 0x2fc08389df0b66 0x11418a806900c2) (w 0x145448885b901ae 0x7e000800f0032 0x1243bc847f0efd 0xc540348061003e)) (q (w 0x14540008019008a 0x277a00fc0d7001e 0x22f41bb831d04b6 0x16e406b801f016e) (w 0x2bf4000c001001e 0x2de42dc8001109e 0x81a000c00110b6 0x154200fc0010032)))) (q (q (q (w 0x2b8c5b983970c1e 0x3fc00f85d50c9e 0xbe00c80010a2a 0x15a42d58a5f0b11) (w 0x158c2a984c5008b 0x17541ed8123005e 0x145407f801f15c6 0xbe00c80010086)) (q (w 0x117c02286190aa5 0x48c093802f098a 0x193c57183db0086 0x6407f801f0baa) (w 0x2672000c0010a2a 0x24c195401f8a2a 0x178a017c21d02f6 0x1eca022c6891356))) (q (q (w 0x6e3cd87750036 0xbc34e84051461 0xe5c22985670f2a 0x5d4025855306ee) (w 0x9b41358433161e 0x20643b5874f0fbe 0x1f1c41381fb0fea 0xbc3c440498baa)) (q (w 0xe5c22985670d12 0x2494355855306ee 0x189c54d805d0096 0x11b4124889702ea) (w 0x2dcc17c85d50a32 0x9b4000850915c6 0x1243ce802b0f76 0x142457182f916e6)))))) (q (q (q (q (q (w 0x3c331865f0b72 0xac400c80010a32 0x2dcc17c85190092 0x642dc850915c6) (w 0xae00780010cc6 0x26c46b852f1429 0x1f7c136891f005f 0x2b8c33187c70fea)) (q (w 0x92a024c0010a12 0x9b457182f9005e 0x1243ce80010a12 0xac400086630b72) (w 0x3c2dc802b0092 0x432f85b90f42 0xfac5b7402b801e 0x1a242ed800707d2))) (q (q (w 0x21a422986a50d3a 0x92c0c281830146 0xbec1368b0f0866 0x1dac39e874f0fbe) (w 0x209c0fd87f51032 0x1a2a003c7c71092 0x4144b4815b09ca 0x21a423688d30e06)) (q (w 0x1a9449e84530146 0x146431e830108f2 0x1d6438f87451172 0x1f5c43a87d108da) (w 0xe143528452805f 0xbc124848f030a 0x1f443eb846d1172 0x18f438f87450eb2)))) (q (q (q (w 0x189c43a826d0a32 0x18f400382b10f3a 0x1a1c1cc40078a32 0x235c45e84950a5e) (w 0x1f7a017c0010a12 0x52024c26d123e 0x16143da80b512a2 0x5d40bf89df0f12)) (q (w 0x26c125824d05f2 0x428481c107ae 0x1c01787d704da 0x433185b90972) (w 0x26c02486270032 0x198c2dc8007005e 0xa4c25c80190002 0xc1400086630b72))) (q (q (w 0x16e401587a10b72 0xae000865f001e 0xf600085090079 0x22e42a5820d033d) (w 0x18f417c86570b66 0x12623687590e8a 0xabc2d186370565 0x1d1438f8b0f1172)) (q (w 0x6a02ec46d0eb2 0x16cc02e82770506 0x1f443eb80490676 0x20c12287cf0fbe) (w 0x5d40e2893c8037 0x12e445c854b0d4a 0x16cc18e85190c7a 0x1caa024c0010676))))) (q (q (q (q (w 0x1e5439f87af0512 0x5f4565807b0522 0x5d41bb82fd042e 0x14242a585490092) (w 0x6440c874f0ed6 0x419d85b3063a 0x20c424882703f6 0x4284803d0036)) (q (w 0x6400d86270032 0x1424007802b007a 0x2dc017401b8002 0xbe00085090106) (w 0xf4331801b0525 0x3c015802f0002 0x3c015803d0f42 0x1b1200dc0010cbe))) (q (q (w 0x235c45e84cb092a 0x14244b081270246 0x2c7c003402b8002 0x261c2dc802b003e) (w 0x12e400c80010a12 0x2e42003c00f0036 0x61445c84290d4a 0xe6c13584330f02)) (q (w 0x1744136865516e6 0x7ec3fa87c70f4e 0x267442487df104e 0x12e442b876b0e9e) (w 0x1c01585190c7a 0x261c00c85b9000a 0x4284800f0036 0x16e41b78b52803f)))) (q (q (q (w 0x1c00f80010a12 0x1a200fc00f0036 0x2d4a015c857062a 0x4284802b0b72) (w 0xac2e880208057 0x3c00d8007003e 0x216c1108b78800f 0x12a441f4007800e)) (q (w 0x1c00c80ff0086 0x21401240018002 0x1924325812c800f 0x14941aa8298801f) (w 0x6623689a715ca 0x29c00dc13b122d 0x364093833c803f 0x5b40d680550282))) (q (q (w 0xec57382ed0486 0x7c4e04021854a 0x26f42ab8021004b 0x86152803b0ace) (w 0x26f401083910049 0x86152803b0ace 0x4342fc86091369 0xddc04d860716d6)) (q (w 0x94c0cc4025815e 0x20d2015c1cf067a 0x1ea2017c22b099e 0x6640e7403d92ca) (w 0xbcc1fe803d0452 0xf60b583c506aa 0x115438688d31665 0xf2024c10d110a))))))) (q (q (q (q (q (q (w 0x1242b68427004a 0x26c152803b0152 0x127425384ab08ce 0x941e2403d82ae) (w 0x12401d856d084e 0x26c01e801506ce 0x127425384ab08ce 0xac176816b02ae)) (q (w 0x15b42cd8383029e 0x344152803b0452 0x940ab8048804b 0x119c25584a7093a) (w 0x1e1c38640258136 0x9412182e3110a 0x127425384ab0136 0x150a012c2a5019e))) (q (q (w 0x53441a402b8456 0xae01588271082 0xac33083151185 0x119c04d82c705c6) (w 0x34424e84a70956 0x6201ec0250002 0x210441a84cf09f2 0x27fc42d8819104e)) (q (w 0x418a833d0372 0x34401d803d0486 0x12ac06784a7093a 0x6601282a5095e) (w 0xf400c830f13f5 0x118400a4019804a 0xc5419e4025814e 0x26f40688025035a)))) (q (q (q (w 0x642b382a50076 0xc540948374804b 0x9600c802505c6 0xcbc19a8ad1107d) (w 0x94121838305c6 0x642b380cf054a 0xf617188a6804b 0xcf41c881ad0aad)) (q (w 0x90c0538127002a 0xa9401d89bd01a2 0xf406780190ace 0x33c00c80250042) (w 0xbb416480548033 0xf241e383f50043 0x543498391011e 0x6405381270276))) (q (q (w 0x159c152803b137a 0xec1208536804b 0x4ec3498025015a 0x23d2024c019054a) (w 0x4ec04880490026 0x9400c803b015e 0xf0c47d85328093 0x218421d405d884a)) (q (w 0xaa030c2bf0316 0x131c03082c705c6 0x26c1aa82f311f6 0x218400981270242) (w 0xbe01784388057 0x202c030c14d1019 0x131c034c329005e 0xac1e1893107ee))))) (q (q (q (q (w 0x26c009805d10c2 0x84094856f0ada 0x2184034402b824e 0x10941fb83ed098e) (w 0xac5c983670786 0x84039856f0136 0xbc0c54021824e 0x131c430832910de)) (q (w 0x49c09481210a66 0x203c00280608057 0x16430880b00de 0x1600288611629) (w 0x26d45b585f90219 0xd44015800513ae 0x841bb83b10736 0x4a43498073011e))) (q (q (w 0x26c152803b0276 0x1242b780250032 0x2e000800a800b 0x1200ccaab104d) (w 0x276440c40058c12 0x1605780048043 0xbc293822b1031 0x5b41118382804b)) (q (w 0x1409d81e48057 0x1761b380148093 0x18601d8427078a 0xca4012802f143d) (w 0xb40308054804b 0x92016c2a50076 0x17c0e740618016 0x179a02fc2a50076)))) (q (q (q (w 0x205426d841108b2 0x10ec1aa8439078a 0x44da8885069a 0x1841098229004a) (w 0x8fc188842c80d3 0x184034838300be 0x129c25584af08ce 0x4ec06c8049093a)) (q (w 0x17e002803b054a 0xa940478141122d 0x136c59c4061800a 0x434442843908a6) (w 0xddc0128001136a 0x129c255846700be 0x114a012c049093a 0x43444284390a3a))) (q (q (w 0x129c2558467136a 0x2b94406405f893a 0x10e2034c02f1016 0xca40348817153e) (w 0x12ac233805f0002 0x12425384af093a 0x1bc43a405f804a 0x2062034c329005e)) (q (w 0x41948069005e 0x12425384ab08ce 0xe0c00982f4805f 0x8a42b6859b005a) (w 0x238a034c061054a 0x217c22c870d0012 0x10e440a84db0a3a 0x1a44da8885069a)))))) (q (q (q (q (q (w 0x119c02f8377005e 0x124253849d0956 0x9409780d90116 0x26002803b054a) (w 0x1cc15280050035 0x159c01540098012 0x3f40b9401b8012 0x242b384a70956)) (q (w 0x26f400a80490076 0x24152803b0ace 0x941c88014804b 0xec2b389bd00ba) (w 0x6c02a8009054a 0x22c00f401b80c2 0xbd200dc2a50036 0x364045802d0722))) (q (q (w 0x8a445a83830276 0x242b389bd0036 0xa9401d800500c2 0x7341118170800b) (w 0x133c40c4009839e 0x6e11588351082 0xafa00fc59f0dd1 0x201a012cab30bbe)) (q (w 0x188441b402b86c2 0x1f1c1db885e805b 0x10c52d402f8f02 0x1db2024c62107a2) (w 0x42202ec7630002 0x2ba402a405f8692 0xe2408b83fb069e 0x206c26d885e80c3)))) (q (q (q (w 0xbe017882680d3 0x2c7453e85cf0131 0x7f4117406b94b6 0x1fdc00087e880df) (w 0x20e2e988da80f7 0x892042c1f30459 0x135c41b408f81ca 0x12ac0f240919036)) (q (w 0x3bc2644093828a 0x29e1f685868133 0x14ca054c30d03c1 0x77c16140b58236) (w 0x1a1c44d8014817f 0x33e44382c2818b 0x2802068c28f11c1 0x356229845709f2))) (q (q (w 0x16242c683f307b1 0x16ec01185e281af 0x8b40f982bc8047 0x2cc00a40e5867a) (w 0x1c603880148167 0x2142074c18d116d 0x2c72077ca090c5e 0x41607780ff8002)) (q (w 0x3f2017c02f1081 0x1bc029858b1452 0x14e0e8895d045e 0xd02037c001119d) (w 0x1bc42b40fd861e 0x25e2037c857149e 0x11b422941078256 0x1a603488428213))))) (q (q (q (q (w 0x243a088caf11021 0x4d43c041158636 0x116a08cc8410fea 0x78c42f411b8a2e) (w 0x4de59b877c8247 0x20d442084f9104d 0x4600880b88283 0x52031c0630029)) (q (w 0x23400a408b8116 0x560798014811b 0x161a05cc1290519 0x443240f38baa) (w 0x53e2e78274828f 0x17a035c06b16cd 0x409f405f8002 0x210420e8856827f))) (q (q (w 0xe7c1d1843682a7 0x5b600089fe82d3 0x1c20b8c7df0fe6 0x2aa4433417380e6) (w 0x27fc3ef417990fe 0x1034105847882f7 0x11634e804482fb 0x2d9a0bfc0ab1441)) (q (w 0xf9448d416d82da 0x21ba0c5c5250a4e 0xa1c18588e10242 0x19842e987208323) (w 0x15840c78558833f 0x6a6287864e8347 0xda407a41ab8cbe 0x145c03340f5871e)))) (q (q (q (w 0x6b62b288de80cf 0xc20dcc4a90209 0x45400081b913fe 0x6e62de8370822b) (w 0x10a0ddc50f1679 0x13f403d41c18c0a 0x82c33c407b89f2 0x7162f185e903d2)) (q (w 0x1f220e3c0f71141 0x1054145806502f2 0x25042928783010e 0x1a3c35387b10ea2) (w 0x97c23f876d0e82 0x40e387e082f3 0x73e0008b66839b 0x1c20e8c27308bd))) (q (q (w 0x272c32b408b8116 0x74e24c8613063a 0x21620ecc65d0931 0x70452d4047808e) (w 0x5c20edcb670383 0x29f20e0cb630382 0x204a0f0c05f170e 0x20d20f1c82f09ae)) (q (w 0xf5c03841e58c42 0x26608b81130132 0xd920f4c5671095 0x1ec20f5c38b1466) (w 0x102c19141f18c12 0x1a1403a80350756 0x1384345868f0ce6 0x9dc16a803302ba))))))))) (q (q (q (q (q (q (q (q (w 0x12243b687410ea2 0x86c2ce8add083a 0xd5c1af88d303e2 0x24ac023896b077e) (w 0xe7442f87f70b3a 0xd642e884310b2 0x1132023c4ff10bd 0x1cc01981f1899a)) (q (w 0x18243d88bad0bda 0x11fc40d89710fee 0x217c42e884308ce 0x26b4191832c83e7) (w 0x12440448829026a 0x1cc1b2844d0006 0x1a3c2f686a70db6 0x1ec45d682d5096a))) (q (q (w 0x136c27084df0c12 0x1d043a884cd00d2 0x202442f88430eda 0x1f22001c3550fee) (w 0x5c3cb82890812 0x97c3b6875100ee 0x21c2008062802f 0x13dc34481df002e)) (q (w 0x1a9c12181790a02 0x1a3c03985690b56 0x1c0c1ad8439039a 0xb1c16c86091036) (w 0x2af459581570f62 0xc29f80330c76 0x18943f088370a7a 0x210c3b687410c4e)))) (q (q (q (w 0x7cc42f87f710ba 0xe42c8035008e 0x55c04680bd1655 0x212c00588d301ea) (w 0x20dc42e88b101be 0x124431387e10c4a 0x2f400440178076 0x1514469800b02ae)) (q (w 0x4a4436400990ba 0x5d458e80091096 0x2d5400b809b049a 0xec152843d0f92) (w 0x20dc42e848b0f06 0x217c31387e10c4a 0x2f4074884a8013 0x55c29e8355027e))) (q (q (w 0x189c3f08625106e 0x2c7429f885f0b3a 0x217c42c859d10ba 0x1b6c28d815e8017) (w 0x5e26f868f038a 0x5bc3c181e90705 0x50c50c80cb0446 0xd9416684f70a3e)) (q (w 0x71434286db0052 0x1db43a087510d1e 0x66c1ce8431063e 0x82c36a402982ae) (w 0x291c0d285e902fa 0x8d4119802907c2 0x1d4429e80170c76 0x1f843128837063e))))) (q (q (q (q (w 0x14fc0b2819b0c4e 0x1db42ce8431073a 0x138431d40178e82 0x5c414402985ba) (w 0x58c3cb8b1d0016 0x16743d880290a7e 0x15d2005c85f10b2 0x1ec40058a7f0012)) (q (w 0xc42f859d1086 0x712004c60910b2 0xa4469895b08de 0x202420e86090f62) (w 0x210c3b687410012 0xc42f859d063e 0x1fc102400990b2 0x189c0bf81ed0872))) (q (q (w 0x1a423f84bf0a7e 0x217c2ce80091036 0x2164421876d0e82 0x26001831f10ba) (w 0x2262005ca8b1591 0x2c21b401781ee 0x17a005c47f14a2 0x14b40f040358a5a)) (q (w 0xf545588016808f 0x296a023c04700bf 0x71a03bc787012e 0x2412884f305ce) (w 0x1e1c0e0804700ee 0x2a023ca5b1656 0xd8c0f682df02ba 0x3ec29f8437097e)))) (q (q (q (w 0x1d443b6858f04a2 0x70442e847f0e82 0x14fc31b80b08017 0x1d6a00ec47f003a) (w 0x743d882e10152 0x2fc02787510eda 0x1be43e482e701e2 0x2cac3c38a5b00a2)) (q (w 0x2174421847f0872 0x11c034881b0382 0xddc4fb8070803b 0x3dc1318129009f) (w 0x6c42d98549061a 0x53c01a884b09ea 0x2452d805f0a5a 0xd5421c80730382))) (q (q (w 0x11fc005801d086e 0x2174421800900d2 0x2cac3c3831f0382 0x26023881b14e2) (w 0x296c285830d04c5 0x263c38b2b0012 0x1dac312862100b9 0x7632f81ba8017)) (q (w 0x14a01ac4e31441 0x18440e840478076 0x1462ea85170962 0x20743be847501a9) (w 0x1f1a029c625155a 0x209c420814113e2 0x18943c0405380a6 0x4029c0530efa)))))) (q (q (q (q (q (w 0x6b42a8837700a2 0x17608a85650baa 0x42a034c6590931 0xec02380e10082) (w 0xcc03d888a80ef 0x15441bb84530b3a 0x2aac000801b0baa 0x24d203dc7d90002)) (q (w 0x210441a881902a6 0x1dc03d8807104e 0x25ec30384990c22 0x76402881150002) (w 0xaac034806f0c0a 0x1de02e85650baa 0x1f64413814108a5 0x1ee000811513fe))) (q (q (w 0x11c02082010b11 0x1a403b860700f6 0x14402e86050556 0x15442a98377031a) (w 0x408a85d503b2 0xa540ca40478aca 0x152028c25d04ae 0x77400a80ed07a6)) (q (w 0x1524416405d83be 0x27fc48c40698c4a 0x18843a7407782e2 0x18943a7407b8ea2) (w 0x93c0ef81f6810f 0x4043874a8153 0x2442f407b80f6 0xf400b88a6810f)))) (q (q (q (w 0x3f201eca5b010e 0x198c03b808785c6 0x2f6000829d028a 0x203a065c2b500ed) (w 0x90a06ac80d09f2 0x5c4171830f03ea 0x35406fc43900e6 0x50455580010036)) (q (w 0x35630688610002 0xcf409785271105 0xb8c18782bd010a 0x6c06580d502f6) (w 0x21630688610002 0x198414e813b010d 0xa7405e808500ee 0xf43048001000a))) (q (q (w 0x73c1718016807b 0x4ec05780dc802f 0x90401e849d053a 0x21e09d80ea810b) (w 0x117c346851716cd 0x2141218087019a 0xf601e849d053a 0x5c01e82e300ed)) (q (w 0xf600588a4802f 0x21fa042c00b0d15 0x2c34740878016 0x2f60058592815f) (w 0x16603d800b00b1 0x32e03d800b0d21 0x33603d800b0cfd 0x356005807b08f1))))) (q (q (q (q (w 0x38603d800b0d35 0x3a603d800b10cd 0x19da075c07b0ce5 0x1ec50c40f180f6) (w 0x3ee00586f481eb 0x102207ec00b10d1 0x562085c00b00f6 0xb7a097c07b0016)) (q (w 0x1ec04a413b8016 0x2c19140958016 0x2c33c413f80f6 0x53e005848e8287) (w 0x1e03d800b000d 0x9e03d800b004d 0xfa0a9c00b1581 0x173201fc00b00f6))) (q (q (w 0x7a0acc00b00f6 0x2c0dc401f8016 0x2c0c5417980f6 0x2c0e2407b80f6) (w 0x5ee4f185408017 0x54a0bec0d50109 0xd84457853d03de 0x252c07e854882ff)) (q (w 0x6b62de85c08317 0xf544bc809900a9 0x1ad407b82bf1566 0x4ac09481b9897a) (w 0x152c42541bb81fe 0x36c0d982ac838b 0x1ac0e240db81ba 0x36c01786210006)))) (q (q (q (w 0x117c2d9815502ea 0x1124220858900e2 0xba41c481ff0c0a 0x49c18b830d019e) (w 0x2c1455981dd023a 0x407f81bb098a 0xbda001c09701ee 0x2acc15f81bf0132)) (q (w 0x230458e402f81ee 0x4c07b802f0256 0x405c86090006 0x1eb40dc81be805f) (w 0x3dc05c802f061a 0x1c2001c0030026 0xd0c46e402f939e 0x1b040c3406b8632))) (q (q (w 0xafc4ff409781c2 0x45409b882a8133 0x20d405d86210382 0x2ee0f281c08173) (w 0x261441840cf822a 0x11e023810481b7 0x25ea05cc0b912f5 0x19743f480dd8066)) (q (w 0x20d42ce86210382 0x20c432c80ba81c3 0x267c3fe40bb81c2 0x2e43be80bb138a) (w 0x203205cc0cf1056 0x20d205cc0b90c0a 0x2e400d81150092 0x165c41a40498c0a))))))) (q (q (q (q (q (q (w 0x181c3d280490f1e 0x20bc392816c8173 0x2e641a8a5b0172 0x5c418c873b0f79) (w 0x19642e886510c4e 0x1fa40b1883514b6 0x1e3c30387a50172 0x65a05cc1050092)) (q (w 0x2ee32e88cb024a 0x2e4418859d01b9 0x296c08a801b0fd2 0x1ca43c740cf8c0a) (w 0x12605c88310092 0x1243d280bb00ed 0x12641a8a5b019e 0x37a05cc1a914b5))) (q (q (w 0x6c23f8a5b0c4e 0x20cc41a880d1056 0x408640bb8092 0x2ab45ba40198032) (w 0x278a00cc01908e6 0x322067c54b0b4a 0x206423e80010036 0x181440381151082)) (q (w 0x37618c82788193 0x37e06485630061 0x15441c880c701ad 0x31e00085d50aa6) (w 0x37c08285d503a6 0xc601880470192 0x267a023c0cd0de1 0x32640c88410036)))) (q (q (q (w 0xafa018c03103b5 0x19454640d7802a 0x75c0b088ed015e 0x39206fc26d0472) (w 0xb8c18583410cd6 0x2072070c1450516 0x4240f18ae30a1a 0x102c2db81110122)) (q (w 0x6c20685bb0b7e 0xb645d94091901a 0x20cc0a4880c81cb 0x174405c40ff8092) (w 0x2e652d8a090cbe 0x3a42f1840300d1 0xda034c54502f2 0x17a406a86ed130a))) (q (q (w 0x21c2d2821b0b76 0x138c39688f700d2 0x16740d6880d09ca 0x43602c83088213) (w 0x20b205ac1290169 0x5d4493884b0002 0xa2412a89b10a1e 0x4ea088c63d0632)) (q (w 0x121c04080350c4e 0x1cb411880170efa 0x12441989850ffa 0x10e200bc7e903da) (w 0x26201ac2350c72 0x26c4d9816105f2 0x20ac0a2809301c6 0xec01a846708fe))))) (q (q (q (q (w 0x58c3be878f054a 0x1fa400b87a501fe 0x20cc4c287fd0862 0x296a00bc2c70092) (w 0x189c41a4035963e 0x7bc1f280868103 0x3a204cc5e70bca 0x2642f385490806)) (q (w 0x18ec1aa81f08133 0x167403982350a7a 0x87c06a86c681c7 0x3d42f440ff92b6) (w 0x1cb40b7802301fe 0x3fe41582db05ba 0x11fc08ac6091019 0x4ea08ec0491066))) (q (q (w 0xd8c31384390202 0x474396880d0036 0x1824080c82b0f4a 0x3fc3d288d303da) (w 0x20341b1817c81ff 0x1cb40b780230c12 0xb543d282d705b2 0x2c240ac40ff81fe)) (q (w 0x92208ec26d0b3a 0x188408e41378296 0x47602488330c46 0x167449c898f080e) (w 0x52628786708277 0xbe40acc65715a2 0x1adc34a81890492 0x2b420b0c23102ce)))) (q (q (q (w 0x37c28c82f90ce2 0x25408180ab01f6 0x1e9416a85ed0066 0x177429f853d02c2) (w 0x4ec416826d063e 0x16dc41780570b66 0x86c39685bf106e 0x167408e84070bd2)) (q (w 0x24202bc0491066 0x5744b487a50c12 0x4dc29f82f90642 0x47420385e900ae) (w 0x124419826d0b3a 0x20bc2ea815880af 0x2bdc17c88370c46 0x9b418f814b026e))) (q (q (w 0x582048c0491066 0x14fc5048a5b0baa 0x169409d826d063e 0x15c2f28091042e) (w 0x124419859d105a 0x3d407d40918bba 0x17b401980950206 0x14f404883e10f4a)) (q (w 0x17944c482170a7e 0x9b42ce80570b4a 0x15e02488330e5a 0x12d42f681030215) (w 0x2462ce802304da 0xcb4072852309cd 0x33c08485e10862 0x1a434f86bd0122)))))) (q (q (q (q (q (w 0x14fc0b7826d0c72 0x20cc02b853d07c2 0x5f204ac59d0092 0x2544b48abd05b2) (w 0x14f40b7872d07c2 0x2562ce80570046 0x25a401982d902a5 0x2440de40cf8b3a)) (q (w 0x14fc0b780cf00d2 0x35435b40698b3a 0x1a4055803302ce 0x2544c785e90436) (w 0x14fc011816f0e5a 0x124419859d00ae 0x16740ae853e80d3 0x1e9430481088123))) (q (q (w 0xf842f440918122 0x25616c8321010e 0x5e404a809112d1 0x14fc4a5815b0492) (w 0x15c03481830a7a 0x20cc136872d0b3a 0x28c07e40578092 0x9dc20f87e880d3)) (q (w 0x9f43be82670f7a 0x1fa2048c0491066 0x2443d24095806a 0xcfa055c6090123) (w 0x296c171830f0cc2 0x1674418822913fe 0x402067c09104be 0x12fc29f843703da)))) (q (q (q (w 0x24411887e9019e 0x2034419847f0036 0x2ae41580490156 0x1f4c52d83191345) (w 0xa0c31387bd0efa 0x20cc12f80ab04da 0x143be40ab8092 0x20cc13682710fd2)) (q (w 0x182405d40058092 0x2ac3c782810fd2 0x24412f80491066 0x1fa407087bc8157) (w 0xa14140826f0efa 0x2ee02488330f1e 0xb8c3fe864501b5 0x44401640cf828a))) (q (q (w 0xb604880ab0176 0x9b400280cf0fd1 0x124419802d0f7a 0x1604880ab0176) (w 0x143be82830129 0x1dc05580491066 0xb62ce8830800b 0x1604880050229)) (q (w 0x29a048c0b91069 0x18243d2409587f2 0x7942878836814f 0x15c05c88308157) (w 0xd43f487bd106a 0xe042ea80ee8173 0x2ee41a86270fa6 0x2e431580ab106e))))) (q (q (q (q (w 0x152c0a58096819f 0x1f4c1c085b31272 0x5bc41b80230c4e 0x2ac41a859d0c42) (w 0x20c401a87e9048a 0x2e40678091105a 0x182449e880c806b 0x20cc18988c90136)) (q (w 0x2ec28b881d09ee 0x16c3be40918092 0x6c49e89410136 0x13dc4158609101a) (w 0xd405d8517103a 0x1f4c18c80491066 0x1e3a02dc7e90102 0x1412e818f12a6))) (q (q (w 0xb5404087d30632 0x1fa402d87a5106a 0x20cc01a8019127e 0x13dc28b881d0092) (w 0x1ca441a405b8176 0x67c41880910f4a 0xc6402d86a30f1e 0x3ba02dc0810fa6)) (q (w 0x64403b40818aee 0x20bc39280768123 0x12fa040ca5b0102 0x20ac2ce88d3002e) (w 0x1ef418f8115006a 0x14f200bc8350122 0x5c418409181fe 0x1ca43d240178102)))) (q (q (q (w 0xa2040c78f002e 0x2ae01a882b0b3a 0x124436d815f1039 0x12d429e80e3015e) (w 0x1074290851b0ffa 0x167431d84df0016 0x20ac3968239046e 0x66c0558431063e)) (q (w 0x1e9400280350102 0xd4048400b802e 0x2032005c00b0c6e 0xd4415800b00fe) (w 0x12441980170f4a 0x20c439280ee8017 0x2e4fe8a5b0016 0x20d203fc1430131))) (q (q (w 0xb34013400b8016 0x14fc29e815d034a 0x20c4108859d0052 0x145c0cf881d0032) (w 0x343de862b106e 0x20cc415872d0f1e 0x13dc002800b105a 0x12401a86270fa6)) (q (w 0x3600b87a5106a 0x20b40cf88d31061 0x58c31387d30016 0x20d400b87a5001a) (w 0xc3c571400d94b6 0x189c3e98a5b002f 0x20d4005882d001a 0x103a005c8351412)))))))) (q (q (q (q (q (w 0x20742ee837b0b92 0x13dc28b86710826 0x1b432880e90e12 0xbe418080bd010e) (w 0xf3439d80df03de 0x16c2ea80f30f7a 0xb5441b872d105a 0x2c3f4858f105e)) (q (w 0x12441980351056 0x1ff4033877c801b 0x20cc244848b0032 0x296c01a882b0092) (w 0x17741f285308053 0x13dc338852508a6 0x1ea033c06d0ca2 0x1ee29284530806))) (q (q (w 0x7bc11c806714b5 0xcc1ce82d5046e 0xd441580050052 0x282400587e90092) (w 0x207428b806c80cf 0xd452d8a0900ce 0x27fc18d800b0092 0x1744016406794b6)) (q (w 0x1fa40198a5b1412 0x13ec40e402d8016 0x27fc2098525113a 0x20601a882b14b6) (w 0x177402c81e7111d 0x1ef44168671056e 0x1241c08ae30caa 0x1400587e9006a)))) (q (q (q (w 0xc6c3118a090c42 0x296c4ff889d103a 0x29bc0b4800c8123 0x28dc09c852508a6) (w 0x227440e809109ee 0x296c31189ff0c42 0x1ff404082d50472 0x20ac002803300ce)) (q (w 0xb400587e9006a 0xe043de400d8052 0x1ef448a817c805b 0x14741c0832d1226) (w 0x296c4ff872d09ee 0x2c3f482d5046e 0x3426f84e1000a 0x212019c0351056))) (q (q (w 0x1384002872d0422 0xd4415800d09be 0x206002821080cf 0x207412685170059) (w 0x22404e8a7900ca 0x296c4ff813501aa 0xb5400280290472 0x19c26d800b0fd2)) (q (w 0xcc04080af0d4e 0x20ac00684df09c2 0x352016c72d006a 0xb41968ac50412) (w 0x2c3f482d500ce 0x4fc2f2402d800a 0xb42d985d11062 0x1fa452d8a090e5a))))) (q (q (q (q (w 0x20ac26f84e10016 0xb60068635006a 0x16cc2e889e91061 0xd44158a5b1412) (w 0xce016800d0c6a 0x27fc45c889d1039 0xcc016802914b6 0x24ec044402d905a)) (q (w 0x1a9c44e881d14f2 0x1b427b8081015e 0x16c3de80df05f2 0x138426f8033005a) (w 0xa411c800d09b6 0x2c3f4872d05aa 0x12441980351056 0x296c50489ff000a))) (q (q (w 0xba014c0a7001b 0xe440c68053002a 0x283438980c706ee 0x1ff441880830abe) (w 0x17544ff855b00ae 0x6c21c80731412 0x20ac014880d08fe 0x1ef400587e9006a)) (q (w 0x1244198a5b00b6 0xb6043857a8053 0x1e9401a86090035 0xadc023402f801a) (w 0xa841c387bd0842 0xf7453784530a4a 0x250426985dd0efa 0x194427b868d0ce2)))) (q (q (q (w 0xc6c40e801900da 0x20ac00587e9113a 0x140248833006a 0x343d28a5b1412) (w 0xbc014882d13fe 0x16941bc807a801b 0x207400c82c70c76 0x194c27b85170d1a)) (q (w 0x174441886710636 0x1cb4017800d0b66 0xd4415800b0fd2 0x282400280491066) (w 0xa441689ff14b6 0x70442e4005906a 0x3631280308017 0x128a014c11705ed))) (q (q (w 0xbe2788a7d1562 0x10c006c00d0009 0x400640318c0a 0x36018817114e2) (w 0xc6000801d00ed 0x752019c5d30345 0x1bb406a80eb0302 0xe1401684211226)) (q (w 0xddc0198849120a 0x26b45728529013e 0x250426a84d108aa 0xc442081190282) (w 0x11ec39e8001000a 0x1e043fa8283104e 0xb6006885b0bba 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089179),(1,14698586299),(2,1785946),(3,299610809168303994013571391506),(4,139650929770621),(5,17046683768),(6,249),(7,9482775003194067206294),(8,963877534856052887),(10,106665178579099),(11,9408897950512796147899),(12,123159664599129),(13,123159933780061),(14,140203907621051),(15,1747458785141817348),(16,14631469140),(17,62129655570511),(18,7084405511050086269077),(19,14623272711456427610953262666508107780),(20,995401083450196140),(21,109959484973125),(22,631422265712246976899129213052),(23,71032546349645472971841690),(27,12396644407632502292552),(28,41210124826677110246101892497390469272),(30,255041945107354298127053152260),(31,20106865603577033228744244070416048132),(32,12080996517),(34,508966137427058767),(37,1148547113099509926),(38,1058448727910678691),(39,581898014384605974856144683079),(40,8486358058451780968598),(42,13691617436),(44,27179728942),(46,1058457525413044379),(47,1058466322579988667),(48,1058467421688979645),(49,13020446739),(52,255041944849050336551080484868),(53,1148521271623344294),(54,77078171643962242459238590),(55,1966192),(56,873787398487720084),(58,270246767524782099),(59,1786042),(63,153825908822482603485301593843814029819908),(69,7158151941202637955222),(70,959373384130699413),(71,41210773886070370195046334872392351908),(73,8301940162808614428822),(74,130857656000717),(75,2877935295170020171810),(80,544971293200932902),(82,270246767524896803),(84,8781708630563979813020),(88,544968543952085028),(89,106664910143639),(90,1013430876934635671),(95,1058449279075770522),(96,1148550412104114359),(97,463924094040727625),(98,8670969634721742938274),(99,77077692015109374010114216),(100,1008926177526513737),(101,26911293486),(102,27448164398),(104,869297544702009494),(106,26105987118),(107,873802793932513442),(110,9408911463508352622755),(120,1769950939722170372),(124,62129319632943),(130,234),(131,1058468520529256602),(134,4648930821984250937390),(141,140202229817542),(145,1144019870683201599),(151,255037411377276326786543984644),(153,64382716246792943017574548),(160,1008926177660731487),(163,8228234261749543411801),(164,9482775008147238805696),(165,7248076835),(166,436899197540294678),(167,255041945107354301976484962308),(168,16108069021),(183,62129655570479),(185,873787398487719957),(187,131954281783473),(189,88255385167422128642162727),(191,210472778962546168621902823428),(195,10846928735012546469922),(197,33249260460524893710204932),(200,106115422937269),(206,14631395525),(207,1148550411634352315),(208,1085498367583641769),(210,436900846807654469),(211,126452159594566),(213,140203907727585),(216,1071985918763294925),(225,103913848504373),(227,120960977436859),(245,252565158334463871949644275778),(285,8670965130571285889173),(316,1071985916682657955),(339,112712828297396),(358,423386749323485251),(430,140203706007707),(434,11953868503918762827842),(444,4169428067158132719663),(448,1148548761762881719),(454,1148550411634155686),(523,1062978718434615466),(529,8744806156658789417129),(558,8302034750497564967062),(606,8228243272802927886523),(617,112162871140533),(714,4169401061505099178013),(738,8670956115125022998715),(782,1049443179064270998),(789,1785983),(838,14966816955),(913,1148550412104114363),(919,1071986469458370723),(923,1148520721666203814),(965,123709890977964),(1081,7453367418514316132439),(1093,15033917536),(1094,140203706212542),(1099,391847256200241177),(1102,140203706212539),(1103,120960977461402),(1108,60480052191273),(1110,1071985917487964323),(1116,56630755123279),(1120,1058467972921188506),(1125,1148524020402397338),(1128,77682892619015061048082582),(1157,11208081511),(1182,544987237797502998),(1188,109407715917911),(1212,1058450378587398298),(1221,544987237797257241),(1230,140754602934455),(1236,1157531219791372454),(1243,118210520432791),(1252,140754603065567),(1256,62129789599789),(1267,382821912990105619),(1270,1058450378654703779),(1276,98967321804908),(1299,140202162569366),(1302,98967321804837),(1314,1085496718383702214),(1325,2080986),(1334,986405430141468826),(1339,103915929772194),(1342,121510733455532),(1351,963880279742406727),(1368,112163139592379),(1389,4464621008333893500969),(1393,1148547113099706558),(1394,544988887333396550),(1399,122608164495530),(1401,12550750359),(1417,544986138285875220),(1423,17114603713),(1442,292768064330965014),(1459,2080954),(1461,17047683192),(1462,9371756706650638450708),(1467,544992183921860649),(1475,1062978718233223341),(1480,8486466154186136076376),(1486,48384216432669),(1494,9371810779537410564153),(1506,8117553791814291906722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1846902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xc627b804f08a5 0x1fd43d782770471 0x1cc1638ab109a6 0xf541eb8071038e) (w 0x45b3885b0992 0x1cc5894033801a 0x3440c885b104e 0xafc0308030806b)) (q (w 0x2d9c03888c1061a 0x144c01988270002 0x2062018c0711182 0xc403984cd0872) (w 0x45b38033005e 0x144c49e88268063 0x17141f884cb09ee 0x45b3809b10b6))) (q (q (w 0x45b3830d001a 0x17c26440339032 0x10c01780328087 0xbe0008b670062) (w 0xc600080f716cd 0xc601885131181 0x4ac15f806110e5 0x45b388c109ee)) (q (w 0x3dc018882707ae 0x2bba018c00116ce 0xce0ee8b870406 0x29f4420847f1031) (w 0x10e006885b0f16 0x230426480310066 0xc60008b6707ae 0x77416182030b15)))) (q (q (q (w 0x188421c881a8067 0x4a40388073006a 0x29f42898b6b0032 0x41c5e284cd0f16) (w 0x340008b670066 0x3430540338996 0x11e0008b6c806b 0xb0c26980030069)) (q (w 0x2d9c01983d50b0a 0x70c3d740038002 0x1c404d8b448067 0x2d9c44f8978806b) (w 0x12605481170002 0x48c3e38033006a 0x1fd43d780030002 0xd618b89788067))) (q (q (w 0x13e0008b670166 0x13c03883170049 0x45b38033006a 0x2f14021802e8067) (w 0xb9455883d5115a 0xbe001800116ce 0x132c21c812902e5 0x2f1440c84cd0086)) (q (w 0xbac1ea8a6d0152 0x2d9c01982e909a6 0xce000802f0006 0x1f1c01a804f0115) (w 0x9dc13687810f5e 0xbc3fa80330506 0x340008b6710b6 0x2a40d88bc4805f))))) (q (q (q (q (w 0xce26982eb07aa 0x40018b6705c6 0xd40048bac806b 0x401786210016) (w 0x260008008806b 0x7740398af300e1 0xd41638029008e 0xbc3108b670012)) (q (w 0x80c2c440358002 0x4a4038404383ba 0x31402180550226 0x188400482a7006a) (w 0x45b38003005e 0xbc31080090092 0x188400480330006 0xc0008b67005e))) (q (q (w 0x132c11d80708007 0x7740e3812b024e 0xc15f82c3017e 0x2302001c00116ce) (w 0x20a2004c0030256 0x51c28983531292 0x2d9c15f84bd00c2 0xf5c26488c109ee)) (q (w 0xc01886210016 0x2d9c07b80090002 0x5d402640018002 0x163c29f824902ae) (w 0x216c3fa826d05f2 0x1dc18780050c4a 0x1cbc006800114b6 0x296c06e87c704f2)))) (q (q (q (w 0x4002862500ee 0x6445c803c8007 0x3442d873d104e 0x209c0a08019059a) (w 0x34002862510b6 0x296c00e888d0013 0x92c18d800100ee 0x1fd413680a10a7a)) (q (w 0x163c03b8a5b0e46 0x189442d88490f8e 0x2e0068001000a 0x216c41380190299) (w 0x91c446802f801a 0x7444580050c4a 0x403b8a5b05f2 0x172c066870a8063))) (q (q (w 0xc42a6854b0816 0x15dc39187f50602 0x177403b8a5b0c56 0x2c00080050c4a) (w 0x1431287c71092 0x157c063400b8002 0x1824010853d0056 0x296c2c7819b13f2)) (q (w 0xae00080050c4a 0xbe4413851715c5 0x216c52d824915ca 0x5d400080050c4a) (w 0x108c5228377001a 0x9b40158795071a 0x740cf888b0fea 0x1dc52d87c70016)))))) (q (q (q (q (q (w 0x4002862510b6 0x2e00685af0b5a 0x6844fc84d30d19 0x1dc1c080050c4a) (w 0x1aa00ec00114b6 0xae4fc84d3032a 0x95c017c09b005d 0xac28b802d052a)) (q (w 0x3040d5888b003a 0x296c00583190702 0x18942c7800300ee 0x2e2d68001000a) (w 0x7629e8357029d 0x403b831b14b5 0x19440a486568057 0xac52d8031801a))) (q (q (w 0x227452d40338016 0xca01ac00100ee 0x24c40340338002 0x26c00487810f2a) (w 0x92c44b8b77003a 0x32c36983070492 0x18cc315816f0046 0x1894413885b0e7a)) (q (w 0x26006831f000a 0x5940f58595004d 0x28c3d7800702ba 0xb340d280451196) (w 0x640928ae5029a 0x2c7c00b888b0282 0x1dc52d80091092 0x216c29f88270e7a)))) (q (q (q (w 0x14f400080050c4a 0xd744654007801a 0xcc00382670f5e 0x296c3e3802b006a) (w 0x2c037858f00ee 0x4002862510b6 0x145c0174007801a 0x64444589f901a2)) (q (w 0x1dc0028625163e 0xe04018800114b6 0x296c00580070632 0x1e2c7800100ee) (w 0x4015865714b5 0x1fd446587ae8013 0x19c2005c26d04ce 0x34430e81af0bfa))) (q (q (w 0x3412b825d032a 0x162402e8586802f 0x76000800700ee 0x322011c65114b5) (w 0x6dc40380d9011a 0x64c3c081b50ace 0x3442d82451316 0x95c11e82a6804f)) (q (w 0x12c01387c711a2 0x1457283770aa2 0x4ba013c00d10b6 0xfc037402b84de) (w 0x129c2b680210036 0x1e5401d83c3078a 0x1f1c4c587810056 0x5c5c880c3070a))))) (q (q (q (q (w 0x2b941bb80271092 0xc6c08f868d0046 0x6741ec8129012a 0x222c27b80030e7a) (w 0x209c42d850f0032 0x7400286250a2e 0x296c03b80070012 0x1c2c3800d0002)) (q (w 0x19c40168194802f 0x34468825d00a2 0x134c099860a8037 0x3408f868d0226) (w 0x262c01587810f2a 0x30c547801b0f8e 0x74001873d0a8a 0xf4c02a8129068e))) (q (q (w 0x2b942c3831b03ba 0x189442d88271116 0x143c4e484f7000a 0x1dc00b85890a2e) (w 0x24003800114b6 0x28b411b4003801a 0x19c43d782770ac2 0xb1c17384d30fea)) (q (w 0xc42485510d1a 0x14312885b1392 0x7741e9805506a2 0x5c2c4850f0b0e) (w 0x452d8077000e 0x25a001c00d0012 0x2a3c1c3808f048a 0x58c5798a27104e)))) (q (q (q (w 0x2940d38379145a 0x9dc2a58175046e 0x1fd40bb87af14ee 0x1dc1638ab109a6) (w 0x216c2e8806f0b66 0x189452d85d51092 0x16140098001000a 0xaf400683d30006)) (q (w 0xc03b831b0b0a 0x69a003c00114b6 0x296c00185d50b66 0x2600080050c4a) (w 0x24547836706a5 0x296c00185d51092 0x2600080050c4a 0x5e2d9890b04b9))) (q (q (w 0x289c00dc00900a9 0xc6c15f812101da 0x760008a5b00ee 0x2e006800b10b5) (w 0x2c3e3890b0e6d 0x212403b85b304be 0x189452d80030baa 0x52a005c001000a)) (q (w 0x2b6c0c38131003e 0x16408686c3064e 0x22e43fa837901aa 0x11ec2a581751352) (w 0x2dc4ce8781104e 0x18cc3158129015a 0x174403785b30e7a 0xc2ea884910b6))))))) (q (q (q (q (q (q (w 0x1431287c7058e 0x5c006800114b6 0x212403b831b0f8e 0x189452d80030baa) (w 0x1152011c001000a 0x114c2a58387007a 0x1cf427b850f0032 0x1754424885b0b66)) (q (w 0x18944138a5b0006 0x660068001000a 0x64096810f0035 0x296c03b831b144e) (w 0x5fa00dc3470002 0x844038467173a 0xfd41b58367016a 0x189439e835500c2))) (q (q (w 0xd4c1ee8001000a 0x60c45482a70462 0x175442485b30a96 0x189452d8003163e) (w 0xe2010c001000a 0x23c0e481cb01a6 0x5dc01084d30082 0x4c1228199163e)) (q (w 0x1dc00388a90f2a 0x175442485b30ba2 0x143128a5b0006 0x182a009c00d0002) (w 0xd4c4658ab106d6 0x6c094801300da 0x7415d800b0046 0xc6c003858b170e)))) (q (q (q (w 0x340008a5b00ee 0x4e07c818a800f 0x26dc011801b904e 0x77c15f800b00c6) (w 0x16cc39e8af30242 0x21242e8806f0636 0x189452d80030baa 0x9e0008077000a)) (q (w 0x1bc2d9873d0035 0xc2ea88490ba2 0x4002862514b6 0x25e40318a270037) (w 0x403b8a5b0636 0x8dc3d7402b804e 0x5d40aa815702d6 0x16cc454854b0f2a))) (q (q (w 0x1431285d51092 0xb60008a5b0006 0x8c01580150576 0xb1c003800100ee) (w 0x1fd417187ae8057 0x1f1c017c26d04ce 0xc6c42d802b002e 0x296c00185d51092)) (q (w 0x403b80050c4a 0xae0068007004e 0x1c01589ed01ad 0x452d80770636) (w 0x16cc1bb81a6800f 0xc00286250baa 0x216a015c00114b6 0x2a017c00d005e))))) (q (q (q (q (w 0xbc3e3861d0242 0x1dc18d80050c4a 0xc2e885d50ae6 0x2e006800114b6) (w 0x4ca018c4950235 0x1f43c08819027a 0x209a019c07300ea 0x1b4019818b08ca)) (q (w 0x15cc2b8802b0e7a 0x8c2d9854b030a 0x1ebc11c80770636 0x175442485d10016) (w 0x143128a5b0006 0xce00682c70002 0x145c41383850031 0x296c00185d51092))) (q (q (w 0x6600080050c4a 0x5ec07389e706c9 0xdc2f189d1003e 0x35436e86f10d6e) (w 0x1a41c38385019a 0x4e0c281830026 0xf74009845d104d 0xcc28c823109a6)) (q (w 0x152c2a4801900da 0x1dc18d85b30e7a 0x14312884900de 0x17542b8839d0056) (w 0x452d80030ba2 0x4e006800b0046 0x3c15d84170029 0x69c00c8653066e)))) (q (q (q (w 0x152c0ab8175009a 0x2ac417187af0162 0x1dc18d85b30026 0xc2ea884910b6) (w 0x4002862514b6 0x1c0058023058e 0x1fa007c00d0056 0x2c40c2807902ca)) (q (w 0x1b2009c54b0472 0xac03b831b0042 0x452d81290046 0x113200cc00d004e) (w 0x1f405a88190772 0x1894008801b0956 0x17442ea8571000a 0x9140008a5b0006))) (q (q (w 0x1b4018800d004e 0x1ebc01480250472 0xb1c2b8801909a6 0x16140ee81210046) (w 0xc6c015812915e6 0x17542e8800b00ee 0x143128a5b0006 0x3c2008c00d0002)) (q (w 0xf743d786d10026 0xc7c55882e3060e 0x60c0c2824b0022 0x26c01383470a96) (w 0xb1c0058023001e 0x16cc39e86330c56 0x212442d806f00ee 0x15cc0cd80050c4a)))))) (q (q (q (w 0x17442ea802b000e 0x340008a5b0006 0x7742c2801c800f 0xac03b831b057a) (w 0x1c0008a5b0006 0xc6c00389ed01ae 0x1e000807714b6 0x16040158a270011)) (q (w 0x17440a8820300aa 0x1c2c182bd15e6 0x1dc52d80030636 0xb400a40098002) (w 0x5c3e3802f0012 0xaf457982c5058e 0x1dc18d80070b06 0x296c00185d51092))) (q (w 0x41400080050c4a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  intro h50 h52 h58 h59 h61 h64 h79 h114 h122 h123 h126 h188
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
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
  have u72 := (R u79 (R u71 Z301 71) 79)
  have u67 := (R u79 (R u71 Z308 71) 79)
  have u87 := (R u79 (R u71 Z311 71) 79)
  have u103 := (R u79 (R u71 Z312 71) 79)
  have u15 := (R u79 Z686 79)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4107,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1102 70),Z1952,Z2910⟩,⟨Z434,Z1393,Z2236,Z3351⟩,⟨(R u6 Z650 6),Z1539,Z2399,Z3810⟩,⟨Z911,Z1757,Z2729,(R Z4030 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4127,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1186,Z2034,(R u61 (R u57 Z3106 57) 61)⟩,⟨Z484,Z1415,Z2260,Z3390⟩,⟨(R u79 (R u71 Z723 71) 79),Z1589,Z2446,Z3912⟩,⟨Z957,Z1801,(R u50 Z2766 50),Z4052⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),(R Z4145 u126 126),(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,(R u122 Z1315 122),(R u122 Z2155 122),(R u61 Z3226 61)⟩,⟨Z534,(R Z1478 u125 125),Z2317,Z3501⟩,⟨Z777,Z1636,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3937⟩,⟨Z995,Z1846,Z2818,Z4071⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1376,(R (R Z2220 u105 105) u123 123),Z3299⟩,⟨Z578,Z1505,Z2345,Z3644⟩,⟨(R u50 Z858 50),(R u50 Z1707 50),Z2680,Z3995⟩,⟨(R (R Z1051 u69 69) u87 87),(R u6 Z1918 6),Z2869,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1118 7),(R u7 Z1976 7),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z443,Z1403,Z2240,Z3359⟩,⟨(R u70 Z664 70),(R Z1560 u15 15),Z2411,Z3824⟩,⟨Z921,Z1768,(R (R Z2748 u113 113) u125 125),Z4034⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4131,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1207,Z2054,(R u61 (R u57 Z3116 57) 61)⟩,⟨Z503,Z1420,Z2266,Z3417⟩,⟨(R u79 (R u71 Z730 71) 79),(R (R Z1611 u64 64) u160 160),(R (R Z2460 u64 64) u176 176),Z3918⟩,⟨(R (R Z976 u52 52) u148 148),(R (R Z1823 u52 52) u164 164),(R u50 Z2771 50),Z4057⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4156 u126 126),(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u122 Z2162 122),Z3245⟩,⟨(R Z552 u140 140),Z1482,(R (R Z2327 u105 105) u125 125),Z3546⟩,⟨Z792,(R u1 Z1644 1),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3959⟩,⟨Z999,Z1850,Z2828,Z4076⟩⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z1380,Z2224,Z3309⟩,⟨(R (R Z602 u5 5) u15 15),Z1512,Z2353,Z3663⟩,⟨Z872,Z1721,Z2690,Z4005⟩,⟨(R u6 Z1069 6),(R u6 Z1924 6),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4117,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1130 7),Z2011,(R u122 Z3090 122)⟩,⟨Z463,Z1407,Z2251,Z3376⟩,⟨(R u70 Z674 70),(R u79 Z1566 79),Z2420,Z3868⟩,⟨Z939,Z1775,(R u50 Z2754 50),Z4043⟩⟩,⟨⟨⟨Z141,Z4136,Z141,Z141⟩,Z1269,Z2117,(R u61 (R u57 Z3123 57) 61)⟩,⟨Z510,Z1426,Z2270,Z3443⟩,⟨Z751,Z1617,Z2482,Z3924⟩,⟨Z984,Z1831,(R (R Z2805 u114 114) u126 126),Z4062⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4160 u126 126),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1354,Z2188,(R (R Z3259 u123 123) u125 125)⟩,⟨Z560,Z1492,Z2331,Z3608⟩,⟨(R u65 Z824 65),(R u65 Z1679 65),(R (R Z2641 u113 113) u123 123),Z3977⟩,⟨Z1003,Z1883,Z2834,Z4080⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1385,Z2228,(R Z3316 u126 126)⟩,⟨Z616,(R Z1529 u126 126),Z2360,Z3696⟩,⟨(R Z896 u114 114),(R Z1743 u114 114),(R Z2694 u114 114),Z4016⟩,⟨(R u6 Z1077 6),(R u70 Z1940 70),Z2893,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4121 u126 126),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1174,Z2023,Z3095⟩,⟨Z473,Z1411,Z2256,Z3384⟩,⟨(R u79 (R u71 Z714 71) 79),Z1573,Z2435,Z3906⟩,⟨(R (R Z950 u67 67) u87 87),(R (R Z1795 u67 67) u103 103),(R u50 Z2759 50),Z4048⟩⟩,⟨⟨⟨Z164,Z4141,Z164,Z164⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R (R (R Z2140 u41 41) u58 58) u170 170),(R u61 Z3168 61)⟩,⟨(R Z524 u67 67),(R (R Z1449 u25 25) u157 157),Z2276,Z3489⟩,⟨(R Z761 u15 15),Z1631,Z2486,Z3932⟩,⟨Z990,Z1837,Z2811,Z4066⟩⟩,⟨⟨⟨(R (R u7 (R Z298 u5 5) 7) u15 15),Z4164,(R (R u7 (R Z298 u5 5) 7) u15 15),(R (R u7 (R Z298 u5 5) 7) u15 15)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2195 u59 59) u171 171),Z3295⟩,⟨Z574,Z1497,Z2340,Z3632⟩,⟨(R u50 Z849 50),Z1698,(R Z2645 u123 123),Z3987⟩,⟨Z1035,(R (R Z1900 u69 69) u103 103),(R (R Z2857 u87 87) u103 103),Z4085⟩⟩,⟨⟨Z427,Z1389,Z2232,Z3320⟩,⟨Z625,Z1534,Z2383,Z3750⟩,⟨Z902,Z1748,(R u61 Z2702 61),Z4021⟩,⟨(R u70 Z1093 70),(R u70 Z1947 70),Z2903,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4108,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1103 70),(R u7 Z1965 7),Z2911⟩,⟨Z437,Z1394,Z2237,Z3352⟩,⟨(R u6 Z651 6),Z1541,(R Z2406 u15 15),Z3816⟩,⟨Z913,Z1758,Z2730,Z4031⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4128,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1200,Z2035,(R u61 (R u57 Z3110 57) 61)⟩,⟨Z490,Z1417,Z2261,Z3412⟩,⟨(R u79 (R u71 Z726 71) 79),Z1590,Z2450,Z3914⟩,⟨Z963,Z1804,Z2767,Z4053⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4146,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1316 u89 89),(R u122 Z2157 122),(R u61 Z3227 61)⟩,⟨Z540,(R (R Z1479 u89 89) u125 125),(R (R Z2323 u105 105) u125 125),Z3505⟩,⟨Z781,Z1638,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3938⟩,⟨Z996,Z1847,Z2819,Z4072⟩⟩,⟨⟨Z368,Z1377,(R Z2221 u123 123),Z3300⟩,⟨Z579,Z1508,Z2346,Z3645⟩,⟨(R u50 Z860 50),(R u50 Z1710 50),Z2681,Z3997⟩,⟨(R (R Z1053 u69 69) u87 87),(R u6 Z1920 6),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4113,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1120 7),(R u7 Z1977 7),(R (R u122 (R Z2998 u114 114) 122) u126 126)⟩,⟨Z450,Z1404,Z2242,Z3372⟩,⟨(R u70 Z667 70),Z1561,(R u79 Z2412 79),Z3825⟩,⟨Z926,Z1769,(R (R Z2751 u113 113) u125 125),Z4035⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4132,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1210 u72 72) u87 87),(R (R Z2059 u72 72) u103 103),(R u61 (R u57 Z3117 57) 61)⟩,⟨Z504,Z1421,Z2267,Z3424⟩,⟨(R u79 (R u71 Z732 71) 79),(R (R Z1612 u64 64) u160 160),(R (R Z2461 u64 64) u176 176),Z3920⟩,⟨(R (R Z977 u52 52) u148 148),(R (R Z1824 u52 52) u164 164),Z2777,Z4058⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4157,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u122 Z2163 122),Z3246⟩,⟨(R Z553 u140 140),Z1483,(R (R Z2328 u105 105) u125 125),Z3550⟩,⟨(R u1 Z795 1),(R (R (R Z1661 u41 41) u49 49) u161 161),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3961⟩,⟨Z1000,Z1851,Z2830,Z4077⟩⟩,⟨⟨(R u65 Z396 65),Z1381,Z2225,Z3310⟩,⟨(R (R Z604 u5 5) u15 15),Z1513,Z2356,Z3670⟩,⟨Z873,Z1724,Z2691,(R Z4011 u126 126)⟩,⟨(R u6 Z1073 6),(R u6 Z1925 6),Z2890,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4118,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1163,Z2016,(R u122 Z3091 122)⟩,⟨Z468,Z1408,Z2253,Z3378⟩,⟨(R u70 Z676 70),Z1567,(R u79 Z2421 79),Z3897⟩,⟨(R (R Z945 u67 67) u87 87),Z1780,Z2755,Z4044⟩⟩,⟨⟨⟨Z161,Z4137,Z161,Z161⟩,Z1280,Z2132,(R u61 (R u57 Z3124 57) 61)⟩,⟨(R u79 Z512 79),Z1427,Z2272,Z3446⟩,⟨Z755,Z1626,Z2483,Z3928⟩,⟨Z985,Z1833,Z2806,Z4063⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4161,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1365,(R (R (R Z2191 u41 41) u59 59) u171 171),(R (R Z3260 u123 123) u125 125)⟩,⟨Z561,Z1493,Z2332,Z3610⟩,⟨(R u65 Z830 65),(R (R Z1687 u105 105) u113 113),(R (R Z2642 u113 113) u123 123),Z3979⟩,⟨Z1004,Z1884,Z2837,Z4081⟩⟩,⟨⟨Z421,Z1386,Z2229,Z3317⟩,⟨(R u79 Z618 79),(R Z1530 u126 126),Z2362,Z3743⟩,⟨(R Z897 u114 114),(R Z1744 u114 114),(R Z2695 u114 114),Z4017⟩,⟨(R u70 Z1086 70),(R u70 Z1941 70),Z2894,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4122,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1178,Z2025,Z3097⟩,⟨Z474,Z1412,Z2257,Z3385⟩,⟨(R u79 (R u71 Z717 71) 79),(R u79 Z1576 79),Z2437,Z3908⟩,⟨Z951,(R (R Z1798 u67 67) u103 103),(R u50 Z2760 50),Z4049⟩⟩,⟨⟨⟨Z187,Z4142,Z187,Z187⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R (R (R Z2141 u41 41) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z527,Z1462,Z2304,Z3491⟩,⟨(R u79 Z771 79),Z1633,(R u50 Z2560 50),Z3934⟩,⟨Z992,Z1838,Z2812,Z4067⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4165 u126 126),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1373 u123 123),(R (R Z2217 u105 105) u123 123),Z3296⟩,⟨Z575,Z1499,Z2341,Z3635⟩,⟨(R u50 Z852 50),(R u50 Z1701 50),(R (R Z2646 u113 113) u123 123),Z3989⟩,⟨Z1037,(R (R Z1901 u69 69) u103 103),(R (R Z2858 u87 87) u103 103),Z4086⟩⟩,⟨⟨Z428,Z1390,Z2233,Z3321⟩,⟨Z633,Z1535,Z2387,Z3752⟩,⟨Z903,Z1751,Z2703,Z4022⟩,⟨(R u70 Z1097 70),(R u70 Z1949 70),Z2907,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4110,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1105,(R u7 Z1967 7),(R u122 (R u121 Z2975 121) 122)⟩,⟨Z440,Z1395,Z2238,Z3353⟩,⟨(R u6 Z653 6),Z1543,(R Z2408 u15 15),Z3817⟩,⟨Z916,Z1760,Z2742,Z4032⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4129,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1202,Z2048,(R u61 (R u57 Z3111 57) 61)⟩,⟨(R Z496 u15 15),Z1418,Z2262,Z3413⟩,⟨(R u79 (R u71 Z727 71) 79),(R (R Z1609 u64 64) u160 160),(R (R Z2456 u64 64) u176 176),Z3916⟩,⟨(R (R Z973 u52 52) u148 148),(R (R Z1820 u52 52) u164 164),Z2768,Z4054⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4153,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1322,(R u122 Z2160 122),Z3231⟩,⟨(R Z550 u140 140),(R (R Z1480 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),Z3519⟩,⟨Z784,Z1639,Z2594,Z3951⟩,⟨Z997,Z1848,Z2823,Z4073⟩⟩,⟨⟨(R u1 Z370 1),Z1378,(R (R Z2222 u105 105) u123 123),Z3307⟩,⟨Z586,Z1509,Z2348,Z3647⟩,⟨(R u50 Z863 50),Z1715,Z2682,Z3999⟩,⟨Z1057,(R u6 Z1921 6),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4114,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1127 7),(R u7 Z1978 7),Z3052⟩,⟨Z451,Z1405,Z2243,Z3373⟩,⟨(R u70 Z668 70),(R u79 Z1563 79),Z2414,Z3854⟩,⟨Z928,Z1772,(R (R Z2752 u113 113) u125 125),Z4037⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4134,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1212 u72 72) u87 87),(R (R Z2060 u72 72) u103 103),(R u61 (R u57 Z3118 57) 61)⟩,⟨(R u79 Z506 79),Z1423,Z2268,Z3427⟩,⟨(R u79 Z735 79),(R (R Z1613 u64 64) u160 160),Z2470,Z3921⟩,⟨Z978,(R (R Z1825 u52 52) u164 164),Z2782,Z4059⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4158,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R Z2165 u105 105),Z3247⟩,⟨Z555,Z1485,Z2329,Z3551⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),(R u65 Z1670 65),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3969⟩,⟨Z1001,Z1852,Z2832,Z4078⟩⟩,⟨⟨(R u65 Z399 65),Z1382,Z2226,(R Z3312 u126 126)⟩,⟨(R u79 Z609 79),Z1518,Z2357,Z3689⟩,⟨Z882,Z1730,Z2692,Z4013⟩,⟨(R u6 Z1074 6),(R u70 Z1935 70),Z2891,Z4096⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4119,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1168,Z2019,(R u122 Z3093 122)⟩,⟨Z469,Z1409,Z2254,Z3380⟩,⟨(R u70 Z677 70),(R u79 Z1570 79),(R u79 Z2424 79),Z3901⟩,⟨(R (R Z947 u67 67) u87 87),Z1786,Z2756,(R Z4046 u126 126)⟩⟩,⟨⟨⟨Z162,(R Z4138 u126 126),Z162,Z162⟩,Z1286,Z2135,(R u61 Z3166 61)⟩,⟨(R u79 Z513 79),Z1428,Z2273,Z3472⟩,⟨Z758,Z1628,Z2484,Z3929⟩,⟨Z986,Z1834,Z2807,Z4064⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u72 72),Z4162,(R (R u70 (R Z280 u69 69) 70) u72 72),(R (R u70 (R Z280 u69 69) 70) u72 72)⟩,(R (R Z1370 u89 89) u123 123),(R (R (R Z2193 u41 41) u59 59) u171 171),(R Z3261 u125 125)⟩,⟨Z563,Z1494,Z2333,Z3611⟩,⟨(R (R Z840 u89 89) u113 113),Z1693,(R Z2643 u113 113),Z3983⟩,⟨Z1005,Z1886,Z2843,Z4082⟩⟩,⟨⟨Z424,Z1387,Z2230,Z3318⟩,⟨(R u79 Z619 79),(R Z1531 u126 126),(R Z2381 u126 126),Z3746⟩,⟨Z898,(R Z1745 u114 114),(R Z2697 u114 114),Z4018⟩,⟨(R u70 Z1089 70),(R u70 Z1944 70),Z2896,(R Z4100 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4123,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1181,Z2028,Z3098⟩,⟨Z477,Z1413,Z2258,Z3386⟩,⟨(R u79 (R u71 Z720 71) 79),(R u79 Z1579 79),Z2439,Z3910⟩,⟨Z952,Z1799,(R u50 Z2764 50),Z4050⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z4143,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,(R u122 Z1308 122),(R (R (R Z2142 u41 41) u58 58) u170 170),Z3211⟩,⟨Z528,(R (R Z1476 u89 89) u125 125),Z2306,Z3498⟩,⟨(R u79 Z772 79),Z1634,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),(R Z3935 u126 126)⟩,⟨Z993,Z1839,Z2813,Z4068⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4166,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1374 u89 89) u123 123),(R Z2218 u105 105),Z3297⟩,⟨Z576,Z1500,Z2342,Z3641⟩,⟨(R u50 Z854 50),Z1704,Z2678,Z3991⟩,⟨Z1039,Z1905,Z2859,Z4087⟩⟩,⟨⟨Z431,Z1391,Z2234,Z3323⟩,⟨(R u6 Z644 6),Z1536,Z2388,Z3756⟩,⟨Z905,Z1752,(R u61 Z2715 61),Z4023⟩,⟨(R u70 Z1099 70),(R u70 Z1950 70),Z2908,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4111 u126 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1116 7),(R u7 Z1968 7),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z442,Z1402,Z2239,Z3355⟩,⟨(R u70 Z661 70),(R Z1558 u15 15),Z2409,Z3823⟩,⟨Z919,Z1763,(R (R Z2747 u113 113) u125 125),Z4033⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4130 u126 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1204,Z2049,(R u61 (R u57 Z3112 57) 61)⟩,⟨(R u79 Z501 79),Z1419,Z2264,Z3415⟩,⟨(R u79 (R u71 Z729 71) 79),(R (R Z1610 u64 64) u160 160),(R (R Z2458 u64 64) u176 176),Z3917⟩,⟨(R (R Z975 u52 52) u148 148),(R Z1821 u164 164),(R u50 Z2770 50),Z4055⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4154,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1339,Z2161,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z551 u140 140),Z1481,(R Z2326 u125 125),Z3545⟩,⟨(R Z791 u72 72),Z1640,Z2613,Z3957⟩,⟨Z998,Z1849,Z2824,(R Z4075 u126 126)⟩⟩,⟨⟨(R u1 Z379 1),Z1379,Z2223,Z3308⟩,⟨Z587,Z1510,Z2351,Z3651⟩,⟨Z866,Z1720,Z2683,Z4003⟩,⟨(R u6 Z1060 6),(R u6 Z1923 6),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4115,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1129 7),(R Z1979 u167 167),(R u122 Z3089 122)⟩,⟨Z459,Z1406,Z2250,Z3375⟩,⟨(R u70 Z673 70),Z1564,(R u79 Z2418 79),Z3866⟩,⟨Z933,Z1774,Z2753,Z4039⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4135,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1213 u72 72) u87 87),(R (R Z2061 u72 72) u103 103),(R u61 (R u57 Z3122 57) 61)⟩,⟨(R u79 Z507 79),Z1424,Z2269,Z3441⟩,⟨Z739,Z1615,Z2473,Z3922⟩,⟨Z982,Z1828,Z2783,(R Z4061 u126 126)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4159,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1347 u59 59) u155 155),Z2170,(R (R Z3258 u123 123) u125 125)⟩,⟨Z557,Z1487,Z2330,Z3602⟩,⟨(R u65 Z821 65),(R u65 Z1673 65),Z2626,(R Z3975 u126 126)⟩,⟨Z1002,(R Z1876 u5 5),Z2833,Z4079⟩⟩,⟨⟨(R u65 Z405 65),Z1384,Z2227,(R Z3313 u126 126)⟩,⟨(R u79 Z610 79),Z1519,Z2359,Z3690⟩,⟨(R Z894 u114 114),(R Z1742 u114 114),Z2693,Z4015⟩,⟨(R u6 Z1076 6),(R u70 Z1938 70),Z2892,Z4097⟩⟩⟩,⟨⟨⟨⟨Z35,Z4120,Z35,Z35⟩,Z1172,Z2022,(R u122 Z3094 122)⟩,⟨Z472,Z1410,Z2255,Z3382⟩,⟨(R u70 Z679 70),(R u79 Z1572 79),(R u79 Z2427 79),Z3904⟩,⟨(R (R Z949 u67 67) u87 87),(R (R Z1794 u67 67) u103 103),(R u50 Z2758 50),Z4047⟩⟩,⟨⟨⟨Z163,Z4139,Z163,Z163⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R (R Z2138 u41 41) u58 58) u170 170),(R u61 Z3167 61)⟩,⟨(R u79 Z519 79),(R u61 Z1432 61),Z2275,Z3488⟩,⟨(R Z760 u15 15),Z1629,Z2485,Z3930⟩,⟨Z987,Z1835,Z2809,Z4065⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z4163 u126 126),(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R Z1371 u89 89) u123 123),(R (R (R Z2194 u41 41) u59 59) u171 171),(R (R Z3263 u123 123) u125 125)⟩,⟨Z567,Z1496,Z2335,Z3613⟩,⟨Z845,(R u50 Z1696 50),(R (R Z2644 u113 113) u123 123),Z3985⟩,⟨(R Z1028 u5 5),Z1895,(R (R Z2855 u87 87) u103 103),Z4084⟩⟩,⟨⟨Z425,Z1388,Z2231,Z3319⟩,⟨(R u79 Z622 79),(R Z1533 u126 126),Z2382,Z3749⟩,⟨Z900,Z1746,Z2700,Z4019⟩,⟨(R u70 Z1091 70),(R u70 Z1946 70),Z2902,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4124,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1184,Z2033,(R Z3103 u123 123)⟩,⟨Z478,Z1414,Z2259,Z3388⟩,⟨(R u79 (R u71 Z721 71) 79),Z1587,Z2444,Z3911⟩,⟨Z954,Z1800,(R u50 Z2765 50),Z4051⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4144,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,Z1312,(R (R Z2143 u58 58) u170 170),(R u61 Z3225 61)⟩,⟨Z529,(R (R Z1477 u89 89) u125 125),Z2311,Z3500⟩,⟨(R u79 Z775 79),Z1635,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R Z3936 u126 126)⟩,⟨Z994,Z1842,Z2814,Z4069⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4167 u126 126),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1375,(R (R Z2219 u105 105) u123 123),Z3298⟩,⟨Z577,Z1502,Z2343,Z3642⟩,⟨Z856,(R u50 Z1705 50),Z2679,Z3993⟩,⟨Z1048,(R u6 Z1915 6),Z2863,(R Z4088 u126 126)⟩⟩,⟨⟨Z433,Z1392,Z2235,Z3328⟩,⟨(R u6 Z648 6),Z1538,Z2390,Z3757⟩,⟨Z907,Z1754,(R (R Z2723 u49 49) u181 181),Z4024⟩,⟨(R u70 Z1100 70),(R u70 Z1951 70),Z2909,Z4105⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
