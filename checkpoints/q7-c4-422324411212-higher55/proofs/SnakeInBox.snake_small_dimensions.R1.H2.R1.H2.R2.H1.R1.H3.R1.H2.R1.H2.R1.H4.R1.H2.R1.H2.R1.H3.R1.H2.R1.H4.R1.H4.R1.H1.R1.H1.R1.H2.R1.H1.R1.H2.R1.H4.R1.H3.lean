import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2473764 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16912449541) (lf 155653) (lf 155653)) (lf 56628540137507) (lf 13624729795) (lf 7315677221)) (node (node (lf 1302663) (lf 16912449553) (lf 1302663) (lf 1302663)) (lf 4094009381) (lf 50033081278531) (lf 139104396091597)) (node (node (lf 118208171548823) (lf 119860189937736) (lf 118208171548823) (lf 118208171548823)) (lf 270246767524986900) (lf 5839151123) (lf 1925339)) (node (lf 1302559) (lf 4094124085) (lf 139103053766869) (lf 3309863))) (node (node (node (lf 172037) (lf 13422362631) (lf 172037) (lf 172037)) (lf 1384489) (lf 954875284410613892) (lf 130857454854310)) (node (node (lf 1204243) (lf 98967321215016) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 7315628109) (lf 7449960527)) (node (node (lf 252219172996694024) (lf 123159664394326) (lf 252219172996694024) (lf 252219172996694024)) (lf 279253966913945622) (lf 120960574849172) (lf 1153060608667254972)) (node (lf 8191210140627843104918) (lf 95509714816837451367415836) (lf 53332690001999) (lf 3342663))) (node (node (node (lf 1122313) (lf 2031623) (lf 1122313) (lf 1122313)) (lf 128105521160359) (lf 127007486189767) (lf 1117020816129196200)) (node (node (lf 46730922074131) (lf 116560312827956) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715651750) (lf 14966989007) (lf 62129789829168)) (node (node (lf 50029859659795) (lf 138553498501216) (lf 50029859659795) (lf 50029859659795)) (lf 3825655849) (lf 51133398278171) (lf 3227913)) (node (lf 1008894837687255184) (lf 4228341791) (lf 122610245099679) (lf 1089543))) (node (node (node (lf 1286277) (lf 14227767313) (lf 1286277) (lf 1286277)) (lf 58827831861283) (lf 114912455614661) (lf 62129722712109)) (node (node (lf 7822230220957683957892) (lf 128655075131446) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1080961228892078224) (lf 101553901350691461298487312) (lf 9445818464107209818288)) (node (lf 2214830101) (lf 136901614280857) (lf 51133398294557) (lf 3326229)) (node (lf 3020234789) (lf 4094042145) (lf 1153045214564942032) (lf 14227767301)))) (node (node (node (node (lf 1204357) (lf 1105937) (lf 1204357) (lf 1204357)) (lf 88859811120685952352403462) (lf 5167947843) (lf 6577225764)) (node (node (lf 1695903) (lf 100065759117336) (lf 1695903) (lf 1695903)) (lf 11879686315) (lf 12175328513094859710530) (lf 1135037413930401964)) (node (node (lf 118209782145171) (lf 131954818023496) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447573) (lf 51132995624981) (lf 2072701)) (node (lf 4228112411) (lf 33539064504365) (lf 123709890928797) (lf 3260715))) (node (node (node (lf 1220741) (lf 14362001415) (lf 1220741) (lf 1220741)) (lf 26940786647049) (lf 47833655337027) (lf 136905372803303)) (node (node (lf 1812127763) (lf 116559507521576) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 14832738507) (lf 132507192090855)) (node (node (lf 101715631349897) (lf 16644751446) (lf 101715631349897) (lf 101715631349897)) (lf 105015777091735) (lf 51682885648406) (lf 141303956250849)) (node (lf 6509830175) (lf 139100906021037) (lf 6376087639) (lf 3342667))) (node (node (node (lf 110512261243017) (lf 10200743953) (lf 110512261243017) (lf 110512261243017)) (lf 128105521225897) (lf 127008023044291) (lf 61030211084331)) (node (node (lf 46732801155093) (lf 126455917625396) (lf 46732801155093) (lf 46732801155093)) (lf 7583703087) (lf 14966972615) (lf 141303419363561)) (node (node (lf 10404368998033204142098) (lf 138553901154406) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825639449) (lf 423388948615282714) (lf 3260685)) (node (lf 3422855203) (lf 516151) (lf 1843297) (lf 10200743941))) (node (node (node (lf 1679517) (lf 14630469649) (lf 1679517) (lf 1679517)) (lf 129204227498147) (lf 128107132035269) (lf 68726792478797)) (node (node (lf 47830433718291) (lf 109963645616186) (lf 47830433718291) (lf 47830433718291)) (lf 3557187603) (lf 132505178579145) (lf 811059)) (node (lf 6241361941) (lf 1116994424494424216) (lf 68725987057749) (lf 3195163)) (node (lf 95119098552483) (lf 34088887386144) (lf 1153045214564843680) (lf 14630469637)))) (node (node (node (node (lf 1335431) (lf 11274616839) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 5704884293) (lf 60480052543558)) (node (node (lf 139273) (lf 117657945423896) (lf 139273) (lf 139273)) (lf 12684992677) (lf 1679437) (lf 62129856929839)) (node (node (lf 7896026205551422750854) (lf 119860995244116) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103366442524820) (lf 46734747664404) (lf 8389361724)) (node (lf 12819112095) (lf 68723570860061) (lf 139103053717661) (lf 3309873))) (node (node (node (lf 73735) (lf 15033171975) (lf 73735) (lf 73735)) (lf 252227970163589128) (lf 56630687899719) (lf 136904835915945)) (node (node (lf 5570256915) (lf 126455112319016) (lf 5570256915) (lf 5570256915)) (lf 12819243183) (lf 15906480325) (lf 131407411994799)) (node (node (lf 828746454143238280) (lf 128657491050586) (lf 828746454143238280) (lf 828746454143238280)) (lf 104465954168982) (lf 122609976533143) (lf 3187075)) (node (lf 6509830169) (lf 851282596235411612) (lf 6376054863) (lf 3277149))) (node (node (node (lf 237585) (lf 12080021521) (lf 237585) (lf 237585)) (lf 8560118005452542083208) (lf 8486466157489704943750) (lf 495455339820105802)) (node (node (lf 83418980840616371454885892) (lf 138550545711156) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7583703081) (lf 53331750412361) (lf 132507191877809)) (node (node (lf 837756402579759250) (lf 16644964464) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974313) (lf 999920078253801626) (lf 3211535)) (node (lf 6644129827) (lf 4228309023) (lf 53332622835744) (lf 12080021509))) (node (node (node (lf 385041) (lf 15435874321) (lf 385041) (lf 385041)) (lf 1053937981860438178) (lf 8560226109437932765320) (lf 7584194605)) (node (node (lf 47830836371475) (lf 123157785346106) (lf 47830836371475) (lf 47830836371475)) (lf 3959840803) (lf 8855378520966094717072) (lf 17181909224)) (node (lf 10537361557) (lf 32439015923739) (lf 68725718556749) (lf 3277089)) (node (lf 774711505958748292) (lf 4765294659) (lf 811075) (lf 15435874309)))) (node (node (node (node (lf 1597603) (lf 12214255623) (lf 1597603) (lf 1597603)) (lf 127005875364007) (lf 117111747322053) (lf 131407277777063)) (node (node (lf 1187977) (lf 128653061865496) (lf 1187977) (lf 1187977)) (lf 1433647) (lf 6241787981) (lf 7584211023)) (node (node (lf 18143619768329) (lf 131955623329876) (lf 18143619768329) (lf 18143619768329)) (lf 1499191) (lf 14765695172) (lf 17249050813)) (node (lf 14966579355) (lf 8389107757) (lf 1826911) (lf 3178821))) (node (node (node (lf 1122439) (lf 15704342535) (lf 1122439) (lf 1122439)) (lf 101716705222823) (lf 56630687948871) (lf 132506789159081)) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 5436465223) (lf 1076488969238724782)) (node (node (lf 50029859676187) (lf 126458870415456) (lf 50029859676187) (lf 50029859676187)) (lf 1515577) (lf 122060220711062) (lf 3260675)) (node (lf 123705863938201) (lf 1135011022027194524) (lf 123710025195679) (lf 3187075))) (node (node (node (lf 9887797121271134814212) (lf 12482723857) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 32438747504683) (lf 43985364631620) (lf 1071986469458493610)) (node (node (lf 117110136316053) (lf 117659958689846) (lf 117110136316053) (lf 117110136316053)) (lf 132503030833321) (lf 62128917192781) (lf 141303419314353)) (node (lf 2214830107) (lf 136901614297257) (lf 68725987057755) (lf 3178773)) (node (lf 1351717) (lf 105015844192414) (lf 141302345490641) (lf 12482723845))) (node (node (node (lf 9961593105864873607174) (lf 16107044881) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315234859) (lf 1663051) (lf 8389500973)) (node (node (lf 84023517438318590189256710) (lf 16644522042) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538661834789) (lf 5704933443) (lf 140754200363192)) (node (lf 14832378013) (lf 270248416591036442) (lf 123709890977997) (lf 3326245)) (node (lf 56627600613411) (lf 6644392003) (lf 6913024035) (lf 16107044869))))) (node (node (node (node (node (lf 286725) (lf 16912523388) (lf 286725) (lf 286725)) (lf 56628540203047) (lf 111063963566275) (lf 7315431461)) (node (node (lf 1433735) (lf 16912621692) (lf 1433735) (lf 1433735)) (lf 7315234853) (lf 58829979639883) (lf 139104396091565)) (node (node (lf 118209782161559) (lf 123158724870216) (lf 118209782161559) (lf 118209782161559)) (lf 252230719546621972) (lf 6107586627) (lf 1925307)) (node (lf 2214846491) (lf 4094124077) (lf 121510733455517) (lf 3162411))) (node (node (node (lf 303109) (lf 13422878792) (lf 303109) (lf 303109)) (lf 26940786663461) (lf 954875284611965060) (lf 1071984270166769830)) (node (node (lf 1543675923) (lf 100066832859176) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 3984911095072614334532) (lf 7449960495)) (node (node (lf 252219172996677640) (lf 126458199326806) (lf 252219172996677640) (lf 252219172996677640)) (lf 252231819058266134) (lf 120960574849172) (lf 141304224751857)) (node (lf 1318945) (lf 103916399665325) (lf 6510338135) (lf 3162443))) (node (node (node (lf 40134926082057) (lf 2031751) (lf 40134926082057) (lf 40134926082057)) (lf 128104447402121) (lf 127008023060679) (lf 1117024664621220008)) (node (node (lf 46732801122323) (lf 117659824472116) (lf 46732801122323) (lf 46732801122323)) (lf 1450033) (lf 16040730831) (lf 508967238280806448)) (node (node (lf 50031738740763) (lf 128658296356966) (lf 50031738740763) (lf 50031738740763)) (lf 3825655833) (lf 51133398212635) (lf 3178765)) (node (lf 1335331) (lf 516155) (lf 1008928926708908190) (lf 1187845))) (node (node (node (lf 1417349) (lf 14228267092) (lf 1417349) (lf 1417349)) (lf 10994520702001000833058) (lf 128106595147973) (lf 8389501035)) (node (node (lf 1237015) (lf 131953610063926) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 123709085573321) (lf 9445818464106941382832)) (node (lf 4093911069) (lf 136901614182553) (lf 68725718605901) (lf 3162391)) (node (lf 3557105701) (lf 279256166004293664) (lf 1013431976714698912) (lf 14228168788)))) (node (node (node (node (lf 1335429) (lf 1187975) (lf 1335429) (lf 1335429)) (lf 100616656707747) (lf 5704818755) (lf 59380205125668)) (node (node (lf 1695919) (lf 102264782405656) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 129206509461699) (lf 1957999)) (node (node (lf 118209782210711) (lf 16644636744) (lf 118209782210711) (lf 118209782210711)) (lf 101716973625493) (lf 46734814781461) (lf 68726792364093)) (node (lf 3468267126628559306774) (lf 33539064504349) (lf 139103322218701) (lf 3309867))) (node (node (node (lf 1351813) (lf 14362402902) (lf 1351813) (lf 1351813)) (lf 252227970163589156) (lf 56629748359235) (lf 132506789404873)) (node (node (lf 3422740499) (lf 117659019165736) (lf 3422740499) (lf 3422740499)) (lf 4058562945784431853606) (lf 14027432133) (lf 132507192058063)) (node (node (lf 6789122479188201341064) (lf 138552827412566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107859607) (lf 47834259308566) (lf 141304157634784)) (node (lf 2214830105) (lf 139100906021021) (lf 52232909938719) (lf 3178833))) (node (node (node (lf 6198790635083801870468) (lf 10201735192) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6789194545579406164104) (lf 127008023109831) (lf 59930565173291)) (node (node (lf 46732801187861) (lf 128654940913716) (lf 46732801187861) (lf 46732801187861)) (lf 3288703017) (lf 16040714439) (lf 132507192074417)) (node (node (lf 87421711769747) (lf 131957099724906) (lf 87421711769747) (lf 87421711769747)) (lf 31339638497305) (lf 423388948615217178) (lf 3293453)) (node (lf 2886000675) (lf 516143) (lf 53332622934096) (lf 10201636888))) (node (node (node (lf 1679533) (lf 14630920282) (lf 1679533) (lf 1679533)) (lf 102816082649251) (lf 128106595131529) (lf 68726792478765)) (node (node (lf 30238650343447) (lf 116560715481146) (lf 30238650343447) (lf 30238650343447)) (lf 3959873587) (lf 132506252353741) (lf 679987)) (node (lf 6241624093) (lf 1531963) (lf 53332555767837) (lf 3244315)) (node (lf 99517145063587) (lf 34088618950688) (lf 1153045214430625952) (lf 14630821978)))) (node (node (node (node (lf 1597575) (lf 11275395112) (lf 1597575) (lf 1597575)) (lf 127005875314855) (lf 97926090784102505085681668) (lf 60480052543526)) (node (node (lf 270353) (lf 119856968712216) (lf 270353) (lf 270353)) (lf 15906218149) (lf 5436448843) (lf 7584211047)) (node (node (lf 1253401) (lf 123159530176596) (lf 1253401) (lf 1253401)) (lf 101167217803412) (lf 414377900465750036) (lf 68726725247036)) (node (lf 14966595743) (lf 4094074925) (lf 8265136760400524181660) (lf 3178809))) (node (node (node (lf 188423) (lf 15033491552) (lf 188423) (lf 188423)) (lf 252227970163572744) (lf 47834057990211) (lf 128108608430249)) (node (node (lf 3025491222364862709779) (lf 128654135607336) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040468655) (lf 8707854109071898132676) (lf 1080995317913796814)) (node (node (lf 828750302635278472) (lf 131956025983066) (lf 828750302635278472) (lf 828750302635278472)) (lf 101167352037526) (lf 14899929286) (lf 3195139)) (node (lf 87046200935750735069642768) (lf 1135011022429913260) (lf 6376054815) (lf 3318163))) (node (node (node (lf 368657) (lf 12080783412) (lf 368657) (lf 368657)) (lf 8560118009301034123400) (lf 1646665) (lf 495455339820105770)) (node (node (lf 117108257235091) (lf 102266795671606) (lf 117108257235091) (lf 117108257235091)) (lf 91882494582086001678942224) (lf 62127843434569) (lf 141303419347177)) (node (node (lf 981871590655615122) (lf 138554572243056) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974297) (lf 1810525) (lf 3244303)) (node (lf 11208532131) (lf 105015911309487) (lf 53332488618016) (lf 12080685108))) (node (node (node (lf 647185) (lf 15436226662) (lf 647185) (lf 647185)) (lf 1417261) (lf 1044945627757707400) (lf 68727060930637)) (node (node (lf 47832446984211) (lf 126456320278586) (lf 47832446984211) (lf 47832446984211)) (lf 3959840787) (lf 8855446076609906966672) (lf 140754200363192)) (node (lf 12684861595) (lf 279256166205636650) (lf 68725718556701) (lf 3195173)) (node (lf 810742502000967812) (lf 5033730115) (lf 811043) (lf 15436128358)))) (node (node (node (node (lf 873787397950718084) (lf 12214919222) (lf 873787397950718084) (lf 873787397950718084)) (lf 6715398561535624495238) (lf 7822338331541218279556) (lf 128108608413863)) (node (node (lf 1319057) (lf 131951596797976) (lf 1319057) (lf 1319057)) (lf 3288719403) (lf 7315529805) (lf 7584210991)) (node (node (lf 2066179465188917542920) (lf 16644735060) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 31339772796951) (lf 120960574849172) (lf 16980484317)) (node (lf 12819095703) (lf 8389107741) (lf 53332690034775) (lf 3342661))) (node (node (node (lf 1237127) (lf 15704580202) (lf 1237127) (lf 1237127)) (lf 97318121824393) (lf 98530627489893313900199942) (lf 136904835670185)) (node (node (lf 84672462880915) (lf 100067638165556) (lf 84672462880915) (lf 84672462880915)) (lf 12819226791) (lf 7449747535) (lf 1974385)) (node (node (lf 32437539397651) (lf 128657893703776) (lf 32437539397651) (lf 32437539397651)) (lf 3825655861) (lf 122060220711062) (lf 3293443)) (node (lf 725166411895472272) (lf 1564735) (lf 123710025162959) (lf 3219847))) (node (node (node (lf 1286289) (lf 12483436602) (lf 1286289) (lf 1286289)) (lf 58827026571307) (lf 360328107062231048) (lf 1941613)) (node (node (lf 117110136348821) (lf 119858981978166) (lf 117110136348821) (lf 117110136348821)) (lf 797232803100295312) (lf 62128917192777) (lf 9445818464107210014928)) (node (lf 1946378261) (lf 136901614297241) (lf 53332555816989) (lf 3195157)) (node (lf 2751766563) (lf 105015844126878) (lf 123710025113761) (lf 12483338298))) (node (node (node (lf 1302673) (lf 16107315312) (lf 1302673) (lf 1302673)) (lf 3288703013) (lf 43435877294147) (lf 139104396091627)) (node (node (lf 84023517546404981246148614) (lf 138550948364346) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 33538661834773) (lf 5704933395) (lf 2072811)) (node (lf 12684861589) (lf 279255615845777434) (lf 139103322218715) (lf 3162407)) (node (lf 30239724216359) (lf 3615931174303144902723) (lf 7181459523) (lf 16107217008))))) (node (node (node (node (node (lf 286739) (lf 139271) (lf 286739) (lf 286739)) (lf 88858040197222780681601030) (lf 1613893) (lf 7248560196)) (node (node (lf 1695879) (lf 92369177608216) (lf 1695879) (lf 1695879)) (lf 7315365933) (lf 58829979607107) (lf 1135039063399416012)) (node (node (lf 100615985488019) (lf 126457259802696) (lf 100615985488019) (lf 100615985488019)) (lf 270245118056103956) (lf 6107586579) (lf 1794235)) (node (lf 2214846487) (lf 4094124061) (lf 123709890928845) (lf 3195179))) (node (node (node (lf 565253) (lf 14227767303) (lf 565253) (lf 565253)) (lf 31338833174565) (lf 1630279) (lf 127558852591782)) (node (node (lf 1812111379) (lf 102265856147496) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 14027432139) (lf 7449927759)) (node (node (lf 101715094462613) (lf 128657222615126) (lf 101715094462613) (lf 101715094462613)) (lf 279253966913847318) (lf 1761367) (lf 141304224751841)) (node (lf 2214846489) (lf 103916399665309) (lf 6510338127) (lf 3195211))) (node (node (node (lf 79791760533807327459983364) (lf 16912449543) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104447385737) (lf 118211393151171) (lf 1925227)) (node (node (lf 29139004497941) (lf 119858847760436) (lf 29139004497941) (lf 29139004497941)) (lf 3288719401) (lf 13893198023) (lf 62129789599792)) (node (node (lf 50031738707987) (lf 131956831289446) (lf 50031738707987) (lf 50031738707987)) (lf 31339772715033) (lf 50033349713947) (lf 3195149)) (node (lf 2617548835) (lf 4228309039) (lf 1008928926440472734) (lf 1089553))) (node (node (node (lf 1679493) (lf 14362001425) (lf 1679493) (lf 1679493)) (lf 10994736874783114616866) (lf 110514274869385) (lf 7315742797)) (node (node (lf 17044108140563) (lf 16644489270) (lf 17044108140563) (lf 17044108140563)) (lf 3959857203) (lf 132505178595529) (lf 9445818463007429755056)) (node (lf 6241394717) (lf 833265998702641304) (lf 68725718605853) (lf 3211543)) (node (lf 3557138469) (lf 34088887451696) (lf 1153045214564941984) (lf 14362001413)))) (node (node (node (node (lf 1597573) (lf 10200743943) (lf 1597573) (lf 1597573)) (lf 127004935774371) (lf 5167980613) (lf 7248314404)) (node (node (lf 927837191354318982) (lf 109961363914776) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685025453) (lf 981897982156300482) (lf 62129856929895)) (node (node (lf 6715326495144419672198) (lf 138551887888456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103915996881045) (lf 50583239802948) (lf 8389492828)) (node (lf 10805829787) (lf 68723570860085) (lf 139103322218653) (lf 3178801))) (node (node (node (lf 1613957) (lf 14630469639) (lf 1613957) (lf 1613957)) (lf 216195324652584968) (lf 47834058006599) (lf 132506789404841)) (node (node (lf 5570224147) (lf 119858042454056) (lf 5570224147) (lf 5570224147)) (lf 11879702699) (lf 14832771277) (lf 132507192058031)) (node (node (lf 720660063086346376) (lf 123159932829786) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015642742935) (lf 51682885550102) (lf 141304157569248)) (node (lf 53328528777241) (lf 139100905971885) (lf 6376087631) (lf 3211601))) (node (node (node (lf 7379382255801213173892) (lf 11274616849) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034123428) (lf 7896134315035445444742) (lf 59930564976683)) (node (node (lf 83417800140907063963435012) (lf 131953475846196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62125695672361) (lf 16040845519) (lf 141303419363537)) (node (node (lf 120407194837147) (lf 16644915306) (lf 120407194837147) (lf 120407194837147)) (lf 3825541145) (lf 423388398255423514) (lf 3326221)) (node (lf 3422871587) (lf 516127) (lf 53332622934048) (lf 11274616837))) (node (node (node (lf 918828892453732484) (lf 15033171985) (lf 918828892453732484) (lf 918828892453732484)) (lf 129204361715875) (lf 1044949476249747652) (lf 8389533805)) (node (node (lf 47830836387863) (lf 117660227125306) (lf 47830836387863) (lf 47830836387863)) (lf 3691405347) (lf 132506252353737) (lf 6577340466)) (node (lf 3394471143134332141588) (lf 33539064487963) (lf 68725987057741) (lf 3277083)) (node (lf 99517413499043) (lf 32989107322912) (lf 843875) (lf 15033171973)))) (node (node (node (node (lf 1335443) (lf 12080021511) (lf 1335443) (lf 1335443)) (lf 127005338427555) (lf 117111478853827) (lf 56631426072614)) (node (node (lf 401425) (lf 123155503644696) (lf 401425) (lf 401425)) (lf 15906349229) (lf 5167996997) (lf 62129856897103)) (node (node (lf 18143619768341) (lf 126458065109076) (lf 18143619768341) (lf 18143619768341)) (lf 103366241058964) (lf 50583239688212) (lf 68726725247036)) (node (lf 10671579287) (lf 4094074909) (lf 9298167940976811278492) (lf 3277117))) (node (node (node (lf 319495) (lf 15435874311) (lf 319495) (lf 319495)) (lf 101716168335525) (lf 56630151012419) (lf 136905372803273)) (node (node (lf 10134659219) (lf 131952670539816) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 1695823) (lf 1080995317913796782)) (node (node (lf 828750302635262088) (lf 16644784218) (lf 828750302635262088) (lf 828750302635262088)) (lf 855785096552431766) (lf 14899929238) (lf 3219847)) (node (lf 123705863954589) (lf 1135011022429913244) (lf 123710025195735) (lf 3285391))) (node (node (node (lf 630801) (lf 12214255633) (lf 630801) (lf 630801)) (lf 8560118009301034107016) (lf 44535120453701) (lf 486447590205374506)) (node (node (lf 117110136283283) (lf 109963377180726) (lf 117110136283283) (lf 117110136283283)) (lf 132503030849709) (lf 62128917192783) (lf 132507057856721)) (node (node (lf 981886983952629915) (lf 16913465468) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614297269) (lf 53332555817045) (lf 3260687)) (node (lf 11476983971) (lf 105015911309471) (lf 123710025212113) (lf 12214255621))) (node (node (node (lf 385055) (lf 15704342545) (lf 385055) (lf 385055)) (lf 3288703019) (lf 1044949476249747592) (lf 68727060930605)) (node (node (lf 47832447049751) (lf 128655343566906) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 5839167571) (lf 17181909176)) (node (lf 10805813397) (lf 279256166205636634) (lf 105180088500219139439820828) (lf 3227941)) (node (lf 1368103) (lf 5033746499) (lf 7181492323) (lf 15704342533)))) (node (node (node (node (lf 1089541) (lf 12482723847) (lf 1089541) (lf 1089541)) (lf 8486285992611741450374) (lf 918844288368394372) (lf 131407143297191)) (node (node (lf 1450129) (lf 16644243480) (lf 1450129) (lf 1450129)) (lf 3288719399) (lf 6241755205) (lf 7449960551)) (node (node (lf 252219172996694036) (lf 138552693194836) (lf 252219172996694036) (lf 252219172996694036)) (lf 30239992635415) (lf 14765695124) (lf 16980353213)) (node (lf 14966579351) (lf 68723570810925) (lf 6510338139) (lf 3162439))) (node (node (node (lf 1368199) (lf 16107044871) (lf 1368199) (lf 1368199)) (lf 128104984289447) (lf 98531217785703672605851654) (lf 1117024664621465800)) (node (node (lf 1220629) (lf 102266661453876) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 5302214727) (lf 62129722499121)) (node (node (lf 50031738724379) (lf 131956428636256) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813353) (lf 1794139) (lf 3326211)) (node (lf 1008894837821505680) (lf 4228341815) (lf 123710025162911) (lf 57349))) (node (node (node (lf 1417361) (lf 13422362641) (lf 1417361) (lf 1417361)) (lf 58827831877675) (lf 40136872591368) (lf 7584194667)) (node (node (lf 6641530511650192507012) (lf 123157516910646) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1080961229026328720) (lf 101553310987325458780586000) (lf 9445818464107210014896)) (node (lf 4093878299) (lf 101716973658265) (lf 51133398294605) (lf 3227925)) (node (lf 3557072931) (lf 105015575691422) (lf 141302345490593) (lf 13422362629))) (node (node (node (lf 1433745) (lf 2031633) (lf 1433745) (lf 1433745)) (lf 4094042157) (lf 50033081294923) (lf 132507057873101)) (node (node (lf 100615582834835) (lf 116561655005256) (lf 100615582834835) (lf 100615582834835)) (lf 29140480991253) (lf 6107619411) (lf 2072795)) (node (lf 14832345237) (lf 855787295844155546) (lf 123709890977949) (lf 3211559)) (node (lf 56628003282983) (lf 13356277955) (lf 7181459491) (lf 2031621))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1187847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811084653856798556166) (lf 4899512387) (lf 7248560164)) (node (node (lf 1433759) (lf 98966247473176) (lf 1433759) (lf 1433759)) (lf 3984766962290204688420) (lf 12175256455500821782594) (lf 1135039063399415980)) (node (node (lf 118208171532435) (lf 128656283091016) (lf 118208171532435) (lf 118208171532435)) (lf 270246767524872212) (lf 1744981) (lf 138554170359994)) (node (lf 2080595991) (lf 8389107771) (lf 139103322218709) (lf 3244331))) (node (node (node (lf 1122437) (lf 14228185172) (lf 1122437) (lf 1122437)) (lf 26940786663433) (lf 43435608825923) (lf 130857387475110)) (node (node (lf 3422724115) (lf 109962437656616) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 13758980293) (lf 7449927727)) (node (node (lf 101715631349909) (lf 131955757547606) (lf 101715631349909) (lf 101715631349909)) (lf 105015777091751) (lf 51682885648454) (lf 141304224686305)) (node (lf 53328528793625) (lf 139100906021045) (lf 6510338079) (lf 3244363))) (node (node (node (lf 79791760605864921497911300) (lf 16912539772) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 101716705222793) (lf 127007486173379) (lf 61030211084363)) (node (node (lf 46731190542357) (lf 123157382692916) (lf 46731190542357) (lf 46731190542357)) (lf 62125695688745) (lf 16040714443) (lf 62129655382064)) (node (node (lf 10404224882845128286226) (lf 16644882534) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825639465) (lf 423388948615282762) (lf 3244301)) (node (lf 2885984291) (lf 4228309023) (lf 1004422578034032798) (lf 1187973))) (node (node (node (lf 1417373) (lf 14362484822) (lf 1417373) (lf 1417373)) (lf 102815948431523) (lf 128106595147913) (lf 7315742765)) (node (node (lf 30238247673875) (lf 138550679928886) (lf 30238247673875) (lf 30238247673875)) (lf 3557187619) (lf 132506252353743) (lf 811091)) (node (lf 4093878293) (lf 1116994424628641944) (lf 53332555767885) (lf 3162395)) (node (lf 88253503491431971867082756) (lf 34088887451680) (lf 9445746397716005126304) (lf 14362386518)))) (node (node (node (node (lf 1204359) (lf 10201653272) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 5704851525) (lf 1892455)) (node (node (lf 1187857) (lf 116558433779736) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 1053955576194228418) (lf 7584211051)) (node (node (lf 7895918115861830975622) (lf 117661971955796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366442524836) (lf 50583239802900) (lf 8389492796)) (node (lf 10805829783) (lf 68723570860077) (lf 139103053717709) (lf 3260721))) (node (node (node (lf 1105927) (lf 14630838362) (lf 1105927) (lf 1105927)) (lf 252224121671548936) (lf 56630151028807) (lf 136904835915977)) (node (node (lf 3422773267) (lf 123156577386536) (lf 3422773267) (lf 3422773267)) (lf 11879702695) (lf 14832738501) (lf 131407411994831)) (node (node (lf 828750302635278484) (lf 126458467762266) (lf 828750302635278484) (lf 828750302635278484)) (lf 104465954168998) (lf 423386199232135190) (lf 3162371)) (node (lf 6509830173) (lf 139100905971869) (lf 6376087583) (lf 3342673))) (node (node (node (lf 7379454313395251101828) (lf 11275477032) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560081976655523119240) (lf 8486430125394151096454) (lf 58830516477995)) (node (node (lf 83418980732527781374738436) (lf 16644472884) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7583703085) (lf 1712209) (lf 141303419363505)) (node (node (lf 120407194820755) (lf 138554169589866) (lf 120407194820755) (lf 120407194820755)) (lf 11511025036863824265240) (lf 14967087323) (lf 3162383)) (node (lf 3422904355) (lf 4228341815) (lf 436900847076114464) (lf 11275378728))) (node (node (node (lf 253969) (lf 15033573472) (lf 253969) (lf 253969)) (lf 837765199746654370) (lf 936859236700815496) (lf 7584194637)) (node (node (lf 47832447000599) (lf 119859250413626) (lf 47832447000599) (lf 47832447000599)) (lf 3691405331) (lf 8265082710607389065360) (lf 141303956185273)) (node (lf 10805813403) (lf 33539064422427) (lf 68725987057693) (lf 3178785)) (node (lf 99517413531813) (lf 1597507) (lf 876643) (lf 15033475168)))) (node (node (node (node (lf 1597587) (lf 12080701492) (lf 1597587) (lf 1597587)) (lf 127005875298467) (lf 117111747289283) (lf 495452590436827174)) (node (node (lf 663569) (lf 126454038577176) (lf 663569) (lf 663569)) (lf 8707709976289488486564) (lf 5436448837) (lf 62129856897071)) (node (node (lf 31337759301653) (lf 128657088397396) (lf 31337759301653) (lf 31337759301653)) (lf 846777897163456660) (lf 121510330671253) (lf 17249050845)) (node (lf 12819095707) (lf 8389107765) (lf 9298154428528259072156) (lf 3350935))) (node (node (node (lf 581639) (lf 15436144742) (lf 581639) (lf 581639)) (lf 128104447402149) (lf 56630687883331) (lf 136905372803241)) (node (node (lf 10403094675) (lf 16644374568) (lf 10403094675) (lf 10403094675)) (lf 12819226795) (lf 5436465227) (lf 1080995317913600174)) (node (node (lf 1269787) (lf 138553095848026) (lf 1269787) (lf 1269787)) (lf 104465886920854) (lf 14430027926) (lf 3227907)) (node (lf 123705863954585) (lf 1135011022429847708) (lf 123710025195727) (lf 3252619))) (node (node (node (lf 630829) (lf 12215001142) (lf 630829) (lf 630829)) (lf 1400875) (lf 44535120437257) (lf 495454789460115498)) (node (node (lf 117108525703317) (lf 116560447045686) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 53331750395977) (lf 141303419314385)) (node (lf 1286173) (lf 101717107875993) (lf 53332555817037) (lf 3293455)) (node (lf 93469629776035) (lf 105015844192430) (lf 141302345490653) (lf 12214902838))) (node (node (node (lf 647215) (lf 15704662122) (lf 647215) (lf 647215)) (lf 3020251173) (lf 1044949476249731208) (lf 8389501005)) (node (node (lf 84022336846697872777953286) (lf 131953878499386) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339638579237) (lf 6107603027) (lf 16712007864)) (node (lf 12684894365) (lf 279256166205571098) (lf 123709890978005) (lf 3309861)) (node (lf 30239321546787) (lf 6644359235) (lf 6913024067) (lf 15704563818)))) (node (node (node (node (lf 73733) (lf 12483354682) (lf 73733) (lf 73733)) (lf 8486322024707295297670) (lf 954873085387358340) (lf 130857454854342)) (node (node (lf 1712273) (lf 138548666662936) (lf 1712273) (lf 1712273)) (lf 4228259887) (lf 7315497029) (lf 61030076833871)) (node (node (lf 252215324504653832) (lf 119861129461846) (lf 252215324504653832) (lf 252215324504653832)) (lf 279253966913945638) (lf 14295793812) (lf 141304224522429)) (node (lf 14966841503) (lf 68723570810909) (lf 53332690034719) (lf 3211591))) (node (node (node (lf 1630343) (lf 16107233392) (lf 1630343) (lf 1630343)) (lf 101716168335497) (lf 127007083520195) (lf 1080992019110232232)) (node (node (lf 29138736029715) (lf 109963242962996) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 14027448519) (lf 62129789829200)) (node (node (lf 32437673615379) (lf 16644833376) (lf 32437673615379) (lf 32437673615379)) (lf 31339772813337) (lf 51133398278219) (lf 3211529)) (node (lf 1008894837821472912) (lf 4228341807) (lf 122610245099727) (lf 1105925))) (node (node (node (lf 1679505) (lf 13422960712) (lf 1679505) (lf 1679505)) (lf 58827831894059) (lf 43985364615176) (lf 68727060930667)) (node (node (lf 7822122132367603810436) (lf 126456051843126) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1080961229026295952) (lf 101553901283135817486237712) (lf 8892402629997261095088)) (node (lf 6241361947) (lf 136901614280873) (lf 68725718605909) (lf 3277077)) (node (lf 29140078370853) (lf 4094107681) (lf 141302345474209) (lf 13422862408))) (node (node (node (lf 1695889) (lf 2031761) (lf 1695889) (lf 1695889)) (lf 7315267629) (lf 58829979623499) (lf 132507057873069)) (node (node (lf 100615985504407) (lf 117661166649416) (lf 100615985504407) (lf 100615985504407)) (lf 270246767524986916) (lf 5839151171) (lf 2072763)) (node (lf 14832607389) (lf 1548349) (lf 121510733455565) (lf 3227943)) (node (lf 56628540153895) (lf 13624713411) (lf 7315677253) (lf 2031749))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x212c4abc34310ad 0x256606d80d900da 0xc4a4adc0d90a3d 0x124128495d83d6) (w 0x258606a851e92bf 0x1e24b1c1030a6d 0x1eec3a849658ea2 0x259e00380790e66)) (q (w 0x240a4b4c2010406 0x110c299496b881e 0x25be1cb870e92db 0x1ee43d549718cda) (w 0x76430349738e9e 0x1cbc3dc874292eb 0x1a4bbc00700b2 0x1cc4061872f8e5e))) (q (q (w 0x25ee346861292f3 0x1d1602c87350e89 0x25ac48947518ea2 0x25f60ff831e92d7) (w 0xc0a4bfc0ef0641 0x3244634981817a 0x3cc4b44983912a 0x1014304498581ea)) (q (w 0x262615f808c930f 0x262e2f786630ca1 0x263610686310c49 0x263e2f7865d0ca5) (w 0x1e624c4c4cb1311 0x98a4c8c7a30f72 0x45419049938536 0x2656171830107ce)))) (q (q (q (w 0x1cd439985f1000d 0x265e27b86ec8e6b 0x18224ccc5ed0c0d 0xe3417f499b881e) (w 0x1ed43c4499d85ca 0x18bc31247898eda 0x1ca4378499f8886 0xcca4d1c6291343)) (q (w 0x13dc28849a586aa 0x26a62128624934f 0x14da4d5c4430c49 0x1edc3bf49ad8886) (w 0x1e410487530eff 0x26c62f68608935f 0x1c424d9c42f0c21 0xd7c37b49b58ab2))) (q (q (w 0x26e62128536936f 0x8c30449bb88ba 0xd4419949bd804a 0x27061ac8332937f) (w 0xcca4dec5ed1379 0x27161ac89c38426 0x1f324e3c5690a29 0x105c28c49c9845e)) (q (w 0x27361c387109397 0x14424e7c3550661 0x17b430a49d189ea 0x1fc43ee843113a7) (w 0x27244eac2130c76 0x275e011801f0dee 0x8c0108397060d 0x1da63dd876893b3))))) (q (q (q (q (w 0x26da4edc19f07b9 0x7fc3e649dd8c76 0x27863f8863b13bf 0x18a431b89df0fe1) (w 0x1d9e3dc876693bf 0x27860fa899f13c1 0x185a4f1c4190a31 0x18d437846178d3a)) (q (w 0x279e341806c93cb 0x14d24f0c9e10de1 0x18ec4e449e98b6a 0x1bd24f5c023003e) (w 0x18a437849ed86aa 0x27c615d808c93df 0x48a4f9c59d0b99 0x26fa4fac021003e))) (q (q (w 0x110c30f49f78426 0x27ee168823293f3 0x18d43e689fd8ff2 0x7c37a86f106b2) (w 0x84c31049ff8046 0x280e34986129403 0x7d44ea4a058bda 0x281e2f6861093ab)) (q (w 0x1a044f34a098d26 0x67c15d83da93cf 0x17b4336860a9417 0x1c9439488010ff2) (w 0x1fc409181b10fda 0x8c010801f0886 0x7c22e4a0d804a 0x109450687dd004a)))) (q (q (q (w 0x28363f280e30a6e 0x8400f81b10245 0x28461aa86f6941f 0x113a509c66d0e19) (w 0x27843ea4a1587fa 0x11743ee89ff13d6 0x14dc2128025003e 0x38c3f28a0d0de2)) (q (w 0x27ae19c86f493c3 0x27144ffc9bd0fe1 0xd0c1a687d50f9a 0x275a4e2c0e313c2) (w 0x1f444d2835503ea 0x1fb4392880113b2 0xc1a4ebc7d5141e 0x8cc011802107c2))) (q (q (w 0x7c37a83590f9a 0x27d44f687d10046 0x271407789d70faa 0xd343e643e181c6) (w 0xce437b89a513aa 0x275c1a487d093af 0x276626d85d093af 0xf824f0c38d06e9)) (q (w 0x3bc3ea80e313ae 0x844e343e1938a 0xe1c1ba49c5804a 0x275e336870e938f) (w 0x10c430849f5870e 0x1ff2507c5f5141b 0x18c44ff43e187c2 0x7c4ef822e942f)))))) (q (q (q (q (q (w 0x68c09949df8046 0x1f344ef89fc9433 0x277e011801f142e 0x27224fec62913fd) (w 0x8c00f89c9942e 0x277c3ea89a503ea 0x1f241b086f701c6 0xd8437b49df87c2)) (q (w 0x28761b086f49437 0x287e21885a30a4d 0x1f54510c2e30605 0x1f44011802106b6) (w 0x288e1f087c913be 0x28960118021060d 0x1f4401180211441 0x7d44e449df93be))) (q (q (w 0x38c011801f0666 0x277c3ea8a230dee 0x285c3e649c98ffa 0x6f250bc34113bf) (w 0x4cc09881750322 0x743948635009e 0x1f2407187c30f7e 0x18bc4ff4a2187c2)) (q (w 0x288e168822c93ff 0xd3c1108a210ff2 0x1d8c0fa87310f26 0x1f5407d89cf134a) (w 0x7c00087bd142e 0x1bdc1f080e30046 0x1ff44e483390fa2 0x3ee31b8a208003)))) (q (q (q (w 0x1fe44ea8a230f99 0x273c4d281f501f6 0x8c00f8a170faa 0x419c86f701c6) (w 0x63e889c90ffa 0x277a07dc3390ded 0x1ff400080fb068e 0x7d419940019392)) (q (w 0x272400089ea87c3 0x7d431040018ffa 0x272633187f48f7b 0x4ca4eac4250c4d) (w 0x1aac30f45dd8bba 0x1b9415986da93bf 0x28861de83e6942f 0x24d2511c4410c3d))) (q (q (w 0x48a513c6fd0b3a 0x28ae1a58a298086 0x1082516c6ad0dc5 0x1ab410d4a2f895e) (w 0x64224861f0c4a 0x106e257841a9463 0x18824efc44b13bd 0x94a519c6ad042a)) (q (w 0x1aa44a64a358426 0x28de2f685ef128e 0xece1da80670765 0xed61ff84a70841) (w 0x25da3d1c7b90f45 0x4f40a2848508fe 0x97413085490a8e 0x28ee20786049473))))) (q (q (q (q (w 0x1c4251ec0c90601 0x198c3864a3f872e 0x290e21885269483 0xba4397c7310e5d) (w 0x2916064850e8e63 0x1d0c02c4a4789ea 0x292610983368e87 0xf9a525c1b10241)) (q (w 0x1a743094a4d8702 0x274606489d0949f 0xfaa528c6b90dc1 0xc82529c1a9078e) (w 0x136c35f4a5585c6 0x296634486de94af 0xf92295c0ef0a55 0x1d4403c4a5b84f6))) (q (q (w 0x29761e4831e8ea3 0x1cca52fc1b107d9 0x197430247338f76 0x187a531c5ef14c3) (w 0xb8c52e4a658d16 0x29a617586ec94cf 0x1c3a535c3c90641 0x2f41894a6d8cc6)) (q (w 0x18a439186f294df 0x1994208860494e3 0x7fc30a4a738bde 0x154c202852094eb) (w 0x29e6393872094ef 0xc8253dc6fd0b8d 0x29fe0778a7d877a 0x1172540c6ff1105)))) (q (q (q (w 0x1812541c4070852 0xd6412a4a85881a 0x1b1a543c09d0132 0xd541874a8989b6) (w 0x2a3611186c09517 0xd34091822907c5 0xf8e34e86108453 0x2762547c5ef0c0d)) (q (w 0x15542874a918362 0x2a5610b86249527 0x143a54bc2170c4d 0xd7c3794a9989ea) (w 0x2a764cd885e9537 0x2a7e2f7865d0c0d 0x28d2550c42508e1 0x2a8e04e809906b2))) (q (q (w 0x1432552c59b0b95 0x198c3034aa789ea 0x2aae207850c9553 0x14a2556c2d10d81) (w 0x6c42e64aaf81de 0x2ace0f183029563 0x2ad6202842508dd 0x171a55bc2d10461)) (q (w 0x2ae603f807b0a9e 0x1f1c228842108e1 0x26403f880b00be 0x13d45214471813e) (w 0x2af60ff884e9577 0x184a55fc38106e9 0x4ca560c5ed0402 0x103c3064ac38206))))))) (q (q (q (q (q (q (w 0x2b1e0f182fe958b 0x1974564c6fb10ed 0x2b36555885e9597 0x2b3e37884f70c5e) (w 0x280c43d86351599 0x213c0ff84f70bda 0x280e4f6835f10ae 0x3242898ab50c21)) (q (w 0x27c04c835b1096 0xb8c3764ab58d26 0x18fc55a885715a3 0x88443985ed0d76) (w 0x21ec31a8a9c956b 0x21cc2f681e3156a 0x2ad62078514953b 0x18ec425885f0192))) (q (q (w 0x214c54e884f06c6 0x1bc456788731406 0x21ac27b887f0dea 0x218c2a985d70b6a) (w 0x136c2e54a039572 0x2b3e0ff8612953b 0x11d2569c0c90605 0x26456ac4430c5e)) (q (w 0x196c3024ad7813e 0x1c8c31486e295b3 0x182256dc09f013a 0x153c2c94add83c6) (w 0x280e02f805b1406 0x147a56fc1e31331 0xbfa570c0bd080a 0x38c4dc4ae385c6)))) (q (q (q (w 0x2d420e851e9373 0x17c3e3810d002e 0x18423e3c07b1016 0x170a572c68d0bea) (w 0x1fc03d85810b0e 0xd6c0994ae79406 0x26c04c8ae98206 0x2bb639686f095d7)) (q (w 0x214a577c54f0b85 0x154c1aa8af1947e 0x2bba579cae71106 0x2bcc37a8aef8bae) (w 0x2bce43f807f00f6 0x2bba57ac0d90269 0x432577c07f00f6 0x1ec4058125016a))) (q (q (w 0x2be6509887a95ef 0x28745784afb8c6a 0x1f1e3788afb0f8e 0x213c43985ed14e9) (w 0x19b443d86370c52 0x1f1c29b84250e1a 0x154c43f88570de2 0x2bcc57388831406)) (q (w 0x1c423e3cab915de 0xd8457a4a03871a 0x217a55cc09b0132 0x197c3864ae788de) (w 0x36406a810c95df 0x1822578c07b1016 0x1d4c03c4af383b2 0x2bee2188a068ea7))))) (q (q (q (q (w 0x1afa55ecabd0c25 0x1a4c43d4afd8d1e 0x2c06106862095ff 0x154c43f872915f1) (w 0x17c2ca85e91106 0x1f1c04f809b00b6 0x1b7c354887695f3 0x27c04e865b0cc6)) (q (w 0x2c16394887e9607 0x2c1e4258ab910a5 0x2af2584c71715f1 0x27bc5284abd8c6e) (w 0x27c04e807d00fe 0x14cc27e886694a3 0x282432984251472 0x17bc403808f0f86))) (q (q (w 0x217a585c68f0cba 0x2c2c439862f14ae 0x294443d865d0d1e 0x1c6c378885b10ee) (w 0x154c2ce86ff0df6 0x161c437886b0f8e 0x21da38dcb0915f2 0x1a2c34e86e10cf6)) (q (w 0x114233dc09f013a 0x1fc23a8477082a 0x202e04f80991016 0x17a238dc71b10fd) (w 0x1c6c2c985970e2e 0x27c04d805b00be 0x6c42e945938f8e 0x103c22c459789b6)))) (q (q (q (w 0x28ea528c4db0e37 0x2c262f68af98cda 0x5c224810d0a75 0x2c3638088769617) (w 0x1c1442d4b0f8d3a 0x1c144e6885a9623 0x2c5638283da9627 0x164c2a98b131105)) (q (w 0x1c32589c5930dfa 0x10c45044b178aa6 0x10942188ae69633 0x1812573c09f0132) (w 0xb443634b1b880a 0x2c7e0fa8614963b 0x1c6a590c6351015 0xbfa38dc4db0862))) (q (q (w 0xb42904b2385ca 0xffc2474b258052 0x1d3e3dc874e964f 0x2ca62f685ef1285) (w 0x2cae17282e311a5 0x147a596c4f71555 0x1432597c029005a 0xf44f84b3189ee)) (q (w 0x115622a85ca93e3 0x2cce17583bd063d 0x23d259ac5ed1475 0x5ec06f4b37870e) (w 0xf6a59cc313061e 0x64c29a4b3b833e 0x14da59ec175037a 0x40c59e813308ce)))))) (q (q (q (q (q (w 0x1ac1d84b3d86b6 0x12e42934b3f80d2 0x1b25a0c5a10ba2 0x1b22c5c58b0b1a) (w 0x240a2c6c5910b1e 0x4740d888af0086 0xf0c1f24591823e 0x1ba43084b4385a2)) (q (w 0xf6404383d6968b 0x66c0cf853487af 0x2d1e10b833687b3 0x2d2617583cf06e9) (w 0x1e725a5c213065d 0x1ac343479d8f72 0x17b430946858d0a 0x2d3627e89108d0f))) (q (q (w 0x1bda245c48b0805 0xdfc3874b4f8c76 0x2d4e2cc853296a3 0x1be24b9c97300f1) (w 0x3bc4474b558c76 0x2d662a985cc96af 0x4ca5adc5590e19 0x109423a4b5d8092)) (q (w 0x197448b4b5f899e 0x2d8e3758aae96c3 0xc7a5b2c0bd0601 0x1a5b3c29f053a) (w 0x109429947338e66 0x2dae2ac891096d3 0x18125b6c65f0e1d 0x13f42934b6f8dce)))) (q (q (q (w 0x1d2a5b9c5a916e3 0x1c423a5c0590f66 0x1e25bac56f073e 0x19fc036474f8e9e) (w 0x7d44d44b778cfa 0x2de61fe86249353 0x1b925bdc33f12fd 0xee25bec6dd0986)) (q (w 0xd241f343b980d6 0xa2416e4b7f8362 0xbb40f386069703 0xb41da4b838dd2) (w 0x2c9e2538b26876b 0x7ca0f8c02b03e1 0xb421141f38056 0x1076016841c8847))) (q (q (w 0x872210c02d0841 0xf410f421d807a 0x6f604d81bc843f 0x44216ec09d05b9) (w 0xf410d41118076 0x43e01d810e8437 0x2622086c03b0219 0x9d44c94989807e)) (q (w 0x13601c804c84eb 0x12a0e0c09b0381 0x26c0df404b8072 0x6ee04d81ba837f) (w 0xb7a170c09d05c1 0x27416d42df813a 0x38601480e085b7 0x37206fc02901bd))))) (q (q (q (q (w 0x27c27840dd8052 0x13ce04f84f289e3 0x13a277c09f09dd 0xb420f404f8072) (w 0x113e01f844e883f 0x1142226c03f0899 0xb45174451807e 0x28be3188aa29327)) (q (w 0x285220dc02d0835 0x2745c04a15807e 0x33601080cc9547 0x137a023c01f008d) (w 0x25c27044df812e 0x7e00f804489c3 0x104a022c09709b9 0xdc21e4413804a))) (q (q (w 0x10ee01b843a887b 0x812104c0350411 0xd41034205806a 0x3de01980f6840f) (w 0x3420f3c02303cd 0x8406740d18042 0x6ce04981b2819f 0x3e2169c09505a5)) (q (w 0xd8c5ae40f98066 0x2d761b18b5489bb 0x283a30bc5f50c2d 0xa44ac4b818d1a) (w 0x2c2e0098b0a92b3 0x26124b4c03512d1 0x4c51849858066 0x265619f89949463)))) (q (q (q (w 0x1a5c2c5ef132d 0x1ce400347378e6e 0x1cee39d80068e73 0x162003c73d000d) (w 0x1d1c02c473d8e92 0x1663a680588e8f 0x1e23a4c75500f1 0x1ee43b140798eae)) (q (w 0x1d563dc877a8e9b 0x1d6a3abc7b90f05 0x1eec3b9475b8f76 0x1dce3dd87848ec7) (w 0x1d023bdc7bb0f49 0x1edc3ae47418f6e 0x1dd63db87748ebb 0x1e3a39bc7b70e6d))) (q (q (w 0x1ed439c47838f6a 0x1cf63da873c8e73 0x1cea3a4c7b50e91 0x1ecc03c473b8f66) (w 0x1d863cb876080f3 0x1a3bcc7970ef1 0x1e5c02c40078f2e 0xee01d801a80b3)) (q (w 0x6a042c0850035 0xbc00d47858f7e 0xe601c801a805f 0x6a01ec03d0035) (w 0x20400d403f807e 0x20e041801a8103 0x6a3c7c8090035 0x207c00d4797905e)))))))) (q (q (q (q (q (q (q (w 0x1ece409801a8f4b 0x6a3dac8370035 0x205c00d47b7901e 0x1eee411801a8f73) (w 0x6a3dfc83b0035 0x20cc00d48099086 0x204e423801a901f 0x6a40bc81b0035)) (q (w 0x20ac00d481b904e 0x6e41f801a903f 0x232007c00f0119 0x4c04640118022) (w 0x11e01880468027 0x11a00fc031003d 0x24400f40478122 0x136013804c803f))) (q (q (w 0x13a025c0270095 0xab4551404f804e 0xab600e8784811b 0xe2017c7c1005d) (w 0x1f143c74039804e 0x1e3e3f587968f0b 0x1eca3cbc7db0f49 0x1fcc3da47a58f9e)) (q (w 0x1ed63e587b68f67 0x1eea3dbc7d30f71 0x1fdc3df47b98fbe 0x1efe3ff88088f77) (w 0x204a3f5c7ef101d 0x1f5c40b48039006 0x203e3f1881a9013 0x6a409c7e7103d)))) (q (q (q (w 0xb8c5c1401b8ff6 0x206e0f08998902f 0xbac1de834112f9 0x6c41a683ec903f) (w 0xef41a083e49047 0x4c4232851e904f 0x1bdc0818b3d0a6e 0x20be1a38ac69057)) (q (w 0x18bc37b483385ca 0xc4414881f0906f 0x20fe06a883b8626 0x22ea421c1e31339) (w 0x2882423c88706b6 0xd5444d88e30362 0x189a4cec33906c2 0x542510c03f007a))) (q (q (w 0x5441f4aa380d2 0x2cf60848330907f 0x2e0e28f817d0a31 0x2e1e1a683411111) (w 0x2e1c45183431109 0x13e04c804e9713 0x17125c5c19d021d 0xc4a5c6c0850102)) (q (w 0x17125c7c02b0052 0x198c4a54b91810e 0x17bc3024b938cda 0x2e5e3318604972b) (w 0x1a343284b999652 0x24ec2ac89309737 0x293e2fa8a4e973b 0x14da5cfc1b10b9d))))) (q (q (q (q (w 0x2c925d0c03f0076 0x19603280610b2a 0x75a5d1c2150c4d 0x23825d2c2b9057a) (w 0x297c4424ba78cc6 0x13543a84a5f915e 0xe1c1f24ba989b2 0x132423a4bab877a)) (q (w 0xff429b4bad8982 0xbac18f4baf8a3e 0x289e513893e9763 0x2ece2ce85a3123d) (w 0x2ecc49685a91241 0x20ce1c08832976b 0x2ede4b2877b0911 0x248a3b4c76912c9))) (q (q (w 0x1cdc3d34bb98bda 0x17b448a4bbb8912 0x159c208850c977b 0x2f0637d8930977f) (w 0x1e825e1c8331159 0xdc25e843d000e 0x2f1637d893a8f43 0x199c1434bc78bde)) (q (w 0x2f2e17286ec9793 0x4c00780110f1d 0xd6c37a486b90d6 0x22bc41988c6979b) (w 0x2f4637d8b28979f 0x1d1a5e9c62f0de1 0x1bec4594bd58eba 0x25da5ecc5ef17af)))) (q (q (q (w 0x1bec4654bdb828a 0x23225efc5ef17bb 0x20cc5ec4be18c52 0x13f417286ed17b3) (w 0xb2c12e8bc897c7 0x22fa5e4c1e10706 0x10dc21488c917a6 0x1d1c5e48bdc97cb)) (q (w 0x1cdc428855b0aae 0x2f9e3e8881517ca 0x4f43a38bc90911 0x172c2a484bd0926) (w 0x1cdc3d38be70a8e 0x149c17882f317ca 0x20544288bdf0dda 0x13f45f188a10fa2))) (q (q (w 0x2f8e41988b897bf 0x2f3c5ef8be591a2 0x33c39c875e979f 0x22b441988c48e73) (w 0x230a5e7cbcf17bf 0x2f3c5f3c8ab1066 0x1bec4a64bcf976a 0x2fae27e86ec97d3)) (q (w 0x2f6449a8bed85ca 0x2f3c5f28929119e 0xb1e16386c4979f 0x11325ecc6fb1295) (w 0x17d43764bef8996 0x2fce19d830097e3 0x524067875d0ed5 0xf9c0ac80a50306)))))) (q (q (q (q (q (w 0x566180837516fe 0x1d76168834707c9 0x1d0a549c0c91525 0x136c48347a38f46) (w 0xb443624bf59296 0x2fe60ff8a4e97ef 0x822411c2d11045 0x8261198231038a)) (q (w 0xe240efc1df05fd 0xe2608183308467 0x172a5fdc2d107c9 0x2ff62ab84d789ae) (w 0x259a5ffc3810601 0x1bb2600c1fd03f2 0x17ee2fd8c038a06 0xc0a602c1030a69))) (q (q (w 0x292a603c60915c2 0x20d43a84a4b8086 0xe0452f4c0990e2 0x228c102835b053a) (w 0x1df40718a7d0672 0x77421287330a6e 0x140c6038a4f0c22 0xb9434e8bf10a0a)) (q (w 0xce42f788110f9a 0x2bf626d8afc94bf 0x229c45a8c0b8cba 0x297c4588bd313de) (w 0x20cc45688b70dea 0x2f5c45c4a5f979e 0x2f0449b4a5f94be 0x297e4198a5e97af)))) (q (q (q (w 0x11fc32a836f0a95 0xe143a386650aae 0xc7c4234c0d8bde 0xf941f382230362) (w 0x17ec2828737181a 0x214440a87d10dda 0x30360ed83390bde 0x88c4668a4f17c1)) (q (w 0x211c0d883eb05a2 0xf0c19c8c0d05d6 0xf8a5f0c59d1792 0x232445f855308aa) (w 0x101431489e50a32 0x17bc54f8609119a 0x1bd43788be10de2 0x141439b44558b3a))) (q (q (w 0x228422a88ce97c3 0x297c46888c517ba 0x297e071853488ab 0x22bc0f185ef180d) (w 0x1bd45e2833905ca 0x11544a088c7127e 0xd6c19088a288ab 0x1d9437a80f90672)) (q (w 0x7441fc88850e66 0x151c5bf81450286 0xe04376837506e6 0x1f3417285250786) (w 0x155427b859d1022 0xfe645b88ad1152 0x303627b85551555 0x1cba607ca9d1135))))) (q (q (q (q (w 0x1822608c4f909f6 0x142e18186e70a16 0x1d12119c2e50465 0xfe2609c56b0ace) (w 0xfe622a8bcf1066 0x2f3e49c86931279 0xfe460ac833115d 0x305e354861e87f3)) (q (w 0x10440a284b71775 0x17bc2a485470b96 0x1bb428685f10be6 0x1f445ddc55509ee) (w 0xa1a60cc59d102a 0x137c0f08671059a 0x12dc39787ab0e86 0x103c1b8813d06da))) (q (q (w 0x151c2e5840b0822 0x155427b850d0a92 0x1f4460c82f305e2 0x23142ce8851102a) (w 0xfe445088c1118e 0xe040ac428788aa 0x2f8a0acc2e50786 0x18321b6c2870dfa)) (q (w 0x136435f43f983c6 0x10c22f44558cde 0x4c007803c97c7 0x306e37e89549833) (w 0x2940a4829b0ed1 0xdd41b9830107ca 0x1da617283c30702 0xb941c580cb0601)))) (q (q (q (w 0x307627a86ec8717 0x11ec33784d90945 0x1cf420582d30ace 0x1dac3b687370f06) (w 0x1dc05281c70292 0xdd41b98b230602 0xf0c1c0876907ca 0x221203bc38b05ca)) (q (w 0x6a41f3447b81de 0x13d429444a38702 0x1e0e2f789248ed3 0x1e260a4878904c9) (w 0x215c4258aeb10cd 0xa84154822a983f 0x30862f7894c8543 0x2dfa611c1031359))) (q (q (w 0x7c1174c258702 0x9ba3a0c74103f2 0x13ec399426f83aa 0x304c5228c2789f2) (w 0x30ae1e18c249853 0x30b649e868f1275 0x1cd2617c5a30ed1 0x17b44cd47358be6)) (q (w 0x30ce31589f89863 0x48a61ac40f08b9 0x1a3c4664c37818e 0x1a4c4644c399196) (w 0x1bf44684c3b919a 0xa1e143836d187b 0x24ea1b6c5b10a4d 0x16c42944c3f8e02))))))) (q (q (q (q (q (q (w 0xc0406181489883 0x280a1c5c2e50716 0xd1c4214c438ad2 0xa1c62188af188b) (w 0x14040548528988f 0x312e08181309893 0x1472325c64b04c9 0x13444b24c4d817a)) (q (w 0x314626885d0989f 0x14a2629c69d128d 0x135a62ac0a30a02 0x2f5406744d78ada) (w 0x315e00887be97ab 0x524536807504c9 0x1d2c39e878b0eda 0x9dc0e380a50ada))) (q (q (w 0xc04501837506e6 0xb941c68b751646 0x1e9262cc7cd109a 0x1bd445b4c5b8022) (w 0xf0c6228c590672 0x1ec262cc53d050e 0xdd22bac5750e7a 0x8cc3d8c57502be)) (q (w 0xe34501870f0942 0xd1c43687ed05ca 0xa1c62c88af0786 0x522119cc470a7a) (w 0x1a623c1870152 0x12243d48059100a 0x20162ac8a028f53 0x22b2421c843050d)))) (q (q (q (w 0x210c62cc8af100a 0x2daa421c233050e 0xd1c4214b6b8ad2 0x8ce119828718b2) (w 0x2732421c7011195 0x443db4c598ad2 0x3176429800f0026 0xe1c62fc1b107cd)) (q (w 0x318e33c870e98c3 0x8cc4674c65871e 0x31a61e18c6098cf 0x31a2635c2eb14f9) (w 0x19e440d4c6d8672 0xb1e34d82c69037 0x2f344438c6d0de9 0xc8462389c698db))) (q (q (w 0x1d9c37a82eb0672 0x15b442887d10e86 0xdca3b3c3cf0ade 0xe3e1c7870f04f2) (w 0x22ec17583cf0ece 0x14f463389cd18da 0x1d9e1198287118e 0x23144e3c5591399)) (q (w 0xa1c11988c70ece 0xa1e05e8ab28467 0x174a3b3c7011165 0x2472623c0970126) (w 0x1bf44564c678dfa 0x5c405b80dc98db 0x31c610c862698df 0x31ce2e884990b99))))) (q (q (q (q (w 0x11723a4c7490ee1 0x7d44ea47718086 0x31d609e854893ab 0x170a0acc34702b1) (w 0x156c63a4c778992 0x31e641988b698eb 0x1a438084c5091d 0x31bc06e83fd0aa2)) (q (w 0x107263dc51d0a32 0x1d4263ec3fd08c6 0x17ec13241a7834e 0x33c3ac87570e5e) (w 0x31fe2f686ec8eb3 0xf0c3aec3810eb9 0x17440718a189903 0x27e250cc4fd0a52))) (q (q (w 0x13d42934c838c5e 0x321e0fa8a04990b 0x22ac644c5ed17d5 0xd6c41b882b1162) (w 0x9dc3ac4c8b909e 0x2c8c18082a30396 0x4f41b9833b14ba 0xe041e18375028a)) (q (w 0xf6463b475985ca 0x30141c481030a6e 0x229c26d8a191156 0x228c1ad8c8b009e) (w 0x221437e88ad0eb2 0x20443e682e51856 0x31e445c8723116a 0x1d6628388330466)))) (q (q (q (w 0x22e43ac859d18d9 0xcec1c547599066 0x1cdc3b2876b01ee 0xfdc0c381d10e66) (w 0x149c62487690dda 0xe2e1c082e509ea 0x22c450cc4251411 0x31b60818c230a6e)) (q (w 0x2c8c251827700ed 0xb941c083c306e6 0x4cc0ba81bc80ef 0x31b42e0804f0262) (w 0xcec4518c050206 0xe2c45580770672 0x20443e6884d0a7a 0xb941c0837306ea))) (q (q (w 0x1de1e18c2b110a 0xb9403b8bbb1159 0x1c8c45a88110f9a 0x38c19d832080ef) (w 0x221460285351146 0x16642d188ab184a 0xf0c3ac88a900ee 0xb9411988331172)) (q (w 0xe344eb407798f2 0x1d6604b8ba88717 0x14d428e80b518f5 0x31b627f85269777) (w 0x5624d9c6a51365 0x56603b8c43100a 0x22b41c68a6d0ecd 0x1de0ac8077100a)))))) (q (q (q (q (q (w 0x6ca0acc1d10c95 0x1dc60a464b8e92 0x1d262c0851c80ef 0x3e23b3c1d91301) (w 0x2f429048058146 0x10a62148c6c9303 0x231260ac3c318bd 0x233a63bc59d0dfa)) (q (w 0x129c20e4c7b80ee 0x322e28c84a787fe 0x17e62fc81f90c25 0xfaa646c1ff1761) (w 0x1b1a647c34d0362 0x25943ac87450cde 0x20543e8869b0d32 0x20dc4644c9190a2))) (q (q (w 0x8c40fd81fd108e 0x2ea43a2873f003e 0x22fc64886c509b2 0x323c42888150fa2) (w 0x6a41f28383070a 0xf0c45082d107d6 0x25943378744803f 0x2a24362869b0d32)) (q (w 0xe0c0d4801f09b6 0x1f441f283eb070a 0x22841688851102a 0x3c40c5401f8786) (w 0x1d3c39781a9027e 0x20ac20988c30f32 0x214c3e888c70a0e 0x4fe45f8851102a)))) (q (q (q (w 0x4ec118c2f306e9 0x7f45d48c01070a 0xbcc376413b89aa 0xe143a18c110e5e) (w 0x230409d81a907d2 0x13544d883f1027e 0x1b1411281fd0ce2 0x17b422a8a05155a)) (q (w 0x232434985f91412 0x20543e888bf106e 0xb44647888710a2 0x22ec19c88c70786) (w 0x1a3c5ee413b8682 0x7c09d84db0d8a 0x31dc45082d1118e 0x234463d8723119a))) (q (q (w 0x7e03b88c70466 0x28143368a8d1331 0x17442b781a68277 0x4fe26d8a9d09ae) (w 0x69e2b783910e21 0x23141c38a6d1085 0x31a2119c9cd0ab2 0x18a437b4391869a)) (q (w 0x184437385269057 0x8cc46348438862 0x24ca00fc077003e 0x19bc1fc42338dfa) (w 0x25e43a14a8d8822 0x4f42ae897692f3 0x2ea62a68547028a 0x114608c0590f5d))))) (q (q (q (q (w 0x31ee2c3851c98ef 0x324604d809f0bd1 0x26c04f87c70bd5 0x1f8c2c385228f8f) (w 0x3242016c029005a 0x5d42f547c78f8e 0x324e2078a629923 0x325604b80950d89)) (q (w 0x147254fc1e3153d 0xff420e4c978aee 0x147c2c28c7c9933 0x10c61a4c9b8a3a) (w 0x327e27a88a8993b 0x228c3aa820714b9 0x6cc2f68bcd0ede 0x13d406486ed110a))) (q (q (w 0x60c1648c7b1152 0xf9405e815b038e 0x17241808b2307ce 0xb941ba83730e4a) (w 0x1d5645a83810786 0x228c3a680f90641 0x22140d98bcd0ede 0x60c63d88a90192)) (q (w 0x1d5405e815b014a 0x17244f5830107ce 0xf0c17283750e4a 0xd2451e41b38702) (w 0x20cc0d988b88eab 0x5b20d9c01f18f2 0x31140d9416d827a 0x27ae21685268edf)))) (q (q (q (w 0x31e60e3827704c9 0x6cc3b7838b1169 0xe2e05a80dc8367 0x2602650c4f70a91) (w 0x117c42e4981880a 0x17aa651c0970122 0x132450a4ca58daa 0x1aa43104ca78a6e)) (q (w 0x44009803a9953 0x25ee2fa897a9957 0x19dc33c840712ed 0x1ba417386070c12) (w 0xc1c17f80c5017e 0x942656c3970692 0xc8a657c21306b2 0xc02658c321054e))) (q (q (w 0x25bc0f34cb3871a 0x12740b5874b0eee 0x1c3c64a8281038a 0x26f4502813b0e1a) (w 0x17b433689990c0a 0xd54197413b8d26 0x17cc17386ec996b 0xe761ce8c62996f)) (q (w 0x21bc008800f0fd5 0x318e24a84128fd7 0xbfa65cc1930375 0x32f63038cbb8dd2) (w 0xe6c1cc849918ed 0x2ab224cc70f0e1a 0x12ee33684990976 0xc8465883c70e9d))))))))) (q (q (q (q (q (q (q (q (w 0xe6c0d583ec98ef 0xb4425d86c6997f 0x72c13144bb8cda 0xff422842638546) (w 0x114627684748547 0x2a4a660c0c90a21 0xebc0364a9389ee 0x10e44b34cc3875a)) (q (w 0x18d423b4cc5886e 0x332606c8310998f 0x7945474ccb86c2 0x19e41cc8714951f) (w 0x333e0c981bc999b 0x4aa668c6fd0f1d 0x19b400d4cd381fe 0x1044205897699ab))) (q (q (w 0x336627a8aaa99af 0x18c400d8a9f0f49 0x3400580090c52 0x4c40c781bc99b7) (w 0x16a45574cdd826a 0x338627a8aae99bf 0x312a413c2d1104d 0x6a625c029004e)) (q (w 0x8aa671c72912e2 0xd8c37a4ce585a2 0x95415782dc99cf 0x18c013802b04a2) (w 0x17c42f9872e80c7 0x40608081bc99d3 0x33ae37685ff0a19 0x1c32676c6a91865)))) (q (q (q (w 0x16c44f54ceb99d6 0x5ac0b38a9893d7 0x5940b08a9899df 0xf920b0ccef07ce) (w 0x128a0b2c3eb02c6 0x32465944a38782 0x121e1f9848699df 0x1e52678c5710e19)) (q (w 0x1bfc40147958e7a 0xf44075832099e7 0x33d6350874e87a3 0x263a67bc21b0c4d) (w 0x1bfc3cb4cf98d1e 0x241cb83811006 0xcec180800d0016 0x1f8c06487d705c6))) (q (q (w 0x166c5574cfb965e 0xe5c51e4cfd89fa 0x33fe2058736947b 0x442680c6310ded) (w 0x4c409a8d03831e 0x341601480270012 0x293619d83bd1499 0xcec1e380f50641)) (q (w 0x243df4d0785c6 0xf92684c00d0016 0x7ec18f4d0b872e 0x1eea687c3c51a1b) (w 0x1bc466d8d118df6 0x336e006800b0012 0x1c9466d897d0f65 0xd8c3d282e30676))))) (q (q (q (q (w 0x1f2c68485251a0a 0x34005800919f6 0x28fa66dc7d70792 0x88c6854d138abe) (w 0xb8c19d82ff063e 0x200c68ac3970792 0xd8c3d287d719b6 0x1f2c68485251a0a)) (q (w 0x34005800919f6 0x1f6c0718a7c99b7 0xb8c19d86ff0a6a 0x340058cdb1026) (w 0x2ea2682c7d70012 0xdcc2fe82770c9e 0xe042fd86ed1646 0x1bfc37d87db0fee))) (q (q (w 0xcec3e287c1003a 0x16643eb83c905c6 0x16d43c7802d09ee 0x2c66d88131a0a) (w 0xf9a016c009001a 0xc84071812d0346 0xcec01480270792 0x33ec3e587d705c6)) (q (w 0x340168803072e 0xc82016c0090016 0x15a451f427781c6 0xe4c52d82fe8bf7) (w 0x77e1c981de8c9f 0x1f6e16884db0d89 0x1943c78d130fc5 0x2437f87051006)))) (q (q (q (w 0xc7a032c00d0016 0x1c143cb47f783ea 0x2934032879694b7 0xc84071812d0346) (w 0x33ec3e5802d0792 0x2c004833b05c6 0x1f5c0148027001a 0x1fcc4d187fa805b)) (q (w 0x1e941f281ff05a2 0xc4c18a835f06fe 0x3400580090056 0xb43e987d70052) (w 0x13dc2af850e80cb 0xdfc62f87b48fe7 0xc4c18a87ef06c2 0x2401587ff00ca))) (q (q (w 0x1f4c014800d0016 0x1963eb831f005a 0x1c423fdc72313dd 0xce45c74ba98abe) (w 0x196032802d0fa6 0x19603283c90fad 0xa401583a70629 0x1f5c1758a5a98bf)) (q (w 0x1e3c00680090016 0x154c59287e30abe 0xbac3cb8c5f1006 0x24005800d00ca) (w 0x1c4401687d30fae 0xbac3cb8c5f1006 0x24005800d00ca 0xac18a837f0fae)))))) (q (q (q (q (q (w 0xb601687d30052 0x1bb2032c4b909c1 0xf92270c2ef09f6 0x71417f47d7853a) (w 0xa9c3eb4a5b839a 0x1f5e15d821c854f 0x32ba592c2b105b9 0xb4013802b0c62)) (q (w 0x181432e8d108057 0x1f7c584840f1006 0x17b431b863b0036 0x24005802b0f66) (w 0x17ec401402b801a 0x1edc39487230fde 0x2c0048b8f0de6 0xac0318339001a))) (q (q (w 0x1e92015c7ff0672 0x2e3c3db802b068e 0x2c004800d0672 0x18e2b48aa68057) (w 0x203a3efcc4b0059 0x2401587ff965e 0x14a2015c00d0016 0x2912625c4fd0b36)) (q (w 0x1f8a62fca3d0dd6 0x2e3c3db8b2f0bf6 0x17ee0058009001a 0x14d4657c0e30239) (w 0x336e01585cd0b32 0x2cbc3f1855519a1 0x2c00685fb1006 0x1edc0648cdb0012)))) (q (q (q (w 0x6c459787e3171e 0x2400587df0f6a 0xb243ac47df801a 0x745bf83eb0726) (w 0xcc41dd81b10f82 0xb401580e301da 0x240058b8f0f6e 0x15ac2e8811d001a)) (q (w 0xac06481b1148e 0x1c8c00d8b8f0f6e 0x2c00485fb1006 0x168c59787e3001a) (w 0x33722fdc7df0fce 0x9e0308029004e 0x1f2a014c0e3185d 0x1bd42e485fb004e))) (q (q (w 0x1862b48c5e804f 0x2e3c3db8ce30de9 0x1fbc0058009001a 0x1c9437a45fb804e) (w 0x9c3f785fb1006 0x9e006800b0012 0x1efa2fdc42b08b9 0x340058009004e)) (q (w 0x1ede0d8811c804f 0xf823efc5a90a51 0xb9c39743e181c6 0x1f063e0801d05d2) (w 0x1f8e20385f10c11 0x78c55986e91335 0x1f7e27e87de8fcf 0x1d0a3f7c13b0035))))) (q (q (q (q (w 0x1efa3e0c40b0f82 0x17ea3e9c7d306aa 0x10c464e45fb8086 0x2cbe1ad87be9567) (w 0x2e3e0a183c10315 0x317e27e859b0a4d 0x13f464ec5a91485 0x336e2188c5e99a3)) (q (w 0x338e1c981e5060d 0xb401383590f7d 0x1f3c006800b0012 0x144420887c08f7f) (w 0xc0c18386eb072a 0x1efc0f187c5003a 0xac67180c90056 0x18b4500401d8192))) (q (q (w 0x2c00e87fe8057 0x1c3a00ec009001a 0x1f4a3dfc6790732 0x24013802d003a) (w 0x1f2a00ec00d0016 0x24013801d165e 0x26016800d0016 0x2e1ac86370df1)) (q (w 0x472006c0c90fcd 0xb9c181401d81de 0x76c4bb402783ba 0xa84309402d83c2) (w 0x16cc29442a183fa 0xe5c38a47c181da 0x1f162d185ca8e2b 0xc4418a835f03e1)))) (q (q (q (w 0x1a4c51087b28f97 0x5423e7c0090d16 0x12c420e417382e6 0x30a439f80468fa7) (w 0x6c40138ce30246 0x23c3e180478192 0x24036473f900e 0x1ffe00489e680db)) (q (w 0x2dda4f3c0091671 0x242c54b2f8012 0x1636004858c8b17 0xfa510c0091441) (w 0x245d0403f8012 0xf6004803c9673 0xea042c0090109 0x24040403b8012))) (q (q (w 0x2dde0048b8c8103 0x3062041c0090105 0x246554b8d8012 0x260048cc29743) (w 0x1d4260cc3f118d9 0x32344764c29859e 0x3bc44b4c6d9246 0x31b418f832103fe)) (q (w 0x330e0bd80dc9957 0x173267dc19b021d 0x1f12682c1af0ad6 0xc7a684c4d90ace) (w 0x31fa688c2e30676 0x3c3da4d1785c6 0x1ed642580110026 0x346606a80db02a5))))))) (q (q (q (q (q (q (w 0x1cda68dc6011975 0x183268ec4e105da 0x43268fc0250046 0x34864b689ad033a) (w 0x4400780131011 0x58c3a84d2390ae 0x135c2e585cd09a2 0x135e33b8a8482c7)) (q (w 0x18b4542c2110c41 0x349e27685e09a4b 0x54265dccbb0c11 0x1544382818d02de) (w 0x2f862818be09a53 0x34ae1af83610095 0x1b2696c631136d 0x37a1d2c3a3074a))) (q (q (w 0x5f60be841b002e 0x106e19987d70661 0x34be4698bf911e9 0x234a698c65d0ca1) (w 0xa8c23b4d33870e 0x36428e4d3588ea 0x220c37e886a9a6f 0x101428685690aaa)) (q (w 0x218c27a852715ce 0x2b9e03e807b00fe 0x16642d185e310dd 0x44269cc09f0136) (w 0x1ec09a8133016a 0x143269dc09b0132 0x220a69ec40f0abe 0x296269fc7250276)))) (q (q (q (w 0x27402e805f15b6 0x157c3864a59813e 0x350e33686049a83 0x137a6a2c7ad09bd) (w 0x158c3864c119822 0x35260d283e69a8f 0x352e18980b513cd 0x21fa6a6c3c912fd)) (q (w 0xf926a7c7c70e4a 0xe1c3874d518732 0x21cc56b8acc9aa7 0x1f1c394887b1a7e) (w 0x16d4435855f09ee 0x219c589887f0bc6 0x26c03e807b00fe 0x2b366a78883013e))) (q (q (w 0x27ee021834d13f5 0x149a66cccd91599 0x34e423a8d55884a 0x13d404f80991626) (w 0x34fc4394acd959a 0x2b3443f862f1a73 0x21ea566ccd910be 0x2b365668b05960a)) (q (w 0x21ca66cc0c9060d 0xd344278a2f0276 0x355e1c38b109a7f 0x35661a182e31a99) (w 0x1ca443d8d5713ad 0x2b342af886b10fe 0x220c03e807b00fe 0x1c142e34acd9a9e))))) (q (q (q (q (w 0x2b3656687c69ab7 0x1f0c614c2c91851 0x1bda6aec807011e 0x2d40704d5f86b6) (w 0x26402d81350266 0x15cc3884d618136 0x164a6b2c39b1ac7 0x164e56688630aee)) (q (w 0x1c0c43b868f1609 0xb8c1804b058f8e 0x2d926b4c3971acf 0x164c60f851d05c6) (w 0x218c4258ab918ba 0x1fc03e807b159a 0x34e65178d389ad7 0x1b041688d6d909e))) (q (q (w 0x220c38188770cbe 0x1f1c394887b1a9e 0x2bc464c85369adf 0x218c28e851900be) (w 0x31726b8c593159a 0x35bc42b8d711ad2 0x1ec03f851d017a 0x220c582845300fa)) (q (w 0x2b34431887f1a9e 0x1ec03f8d5b0b26 0x26c2c9809f0bc6 0x255e69f8956960b) (w 0xcec1a38d6d10ad 0x255c4258ab918ba 0x21fc394887b160a 0x220c03e807b00fe)))) (q (q (q (w 0x1f1c56688631a9e 0x25646a6884a960b 0x215c02e805f1572 0x34fc5f98c5c9a7f) (w 0xe1c03e885705d6 0x14942e38c97017a 0x353c441807f00f6 0x27c56688630bc6)) (q (w 0x2c1442d809b0b26 0x1ca469c887a9a7f 0x2ae44254d398f8e 0x1d741f2885312ae) (w 0x34fc69c884f05a2 0x21ec6a78883070e 0xf0c56688630e52 0x1d76582885b0f8e))) (q (q (w 0x307c427895717f5 0x220c1c383191a72 0xf0c394887b1a9e 0x1d74582885b0f8e) (w 0x256419d8c5c92af 0x1ec02e807f00be 0x26ea4acc85700fa 0xc841f380e30232)) (q (w 0x215c17589591ad6 0x146428e840512ae 0x218c1e1875d10ce 0x216c1c38593159a) (w 0x21fc6a78883160a 0x19b45ca8b0c8233 0x2643178477080a 0x4ec4398ad70b8e)))))) (q (q (q (q (q (w 0x353c441872910f6 0x1f1c43f807f00f6 0x27c08c885f0bc6 0x170a08cc09b0b26) (w 0x147457b85350dfa 0xd8c425897f10ce 0x1bdc19d82e30e5a 0x277431d8c5d0de2)) (q (w 0x46403e807b00fe 0x11de58988570792 0x7cc318821f0495 0x14dc57b8af10dee) (w 0x147420e801907fa 0x1f402e805f0a32 0x164e589809d0132 0x168c3aec1b10ba1))) (q (q (w 0x255e1b18d3a8f8f 0x164c43387c71096 0x21bc23b885f09b6 0x212a23bc6bb0232) (w 0x168c27a8957155e 0x215c08c886f10ce 0x205a3e3c47710c6 0x35743a383d10eea)) (q (w 0x136426a827d0d7a 0x34142e883e707d6 0x8841e4808f0f86 0xd0c08c886f0362) (w 0x205e4db88528d7b 0x88442f873f0c76 0x2c4239fc11910de 0x14ec071832105d6)))) (q (q (q (w 0x136c2078459084a 0xd0c08c886f0e7e 0x16642ce886b10ae 0x1f403d807f0d7a) (w 0x215c1e4811910de 0x14ee3e3847710c6 0x21cc3498acb14ad 0x2774396863110be)) (q (w 0xd8c6b08a1d136e 0x21bc23b853b1096 0x11de43f86bb0232 0x7641b18ad31095) (w 0x34440fa824f04a6 0x27404c833b05c6 0x218c35ec8170a77 0x18dc42b8ad70b26))) (q (q (w 0x1af631b86bc8b27 0x212c1a18b6312fd 0x18dc4db473f9572 0xb8c52f83208f8f) (w 0x219c3e38c5d0676 0x1ec03f85990b46 0xf2408c886f00fa 0x93c3b3851c902f)) (q (w 0x344429d81f510c6 0x27404c833b05c6 0x1af4431453b9626 0x87c2c988670e7e) (w 0xd7c12a825303d6 0x1f440b853b10a6 0x215c1e4809d0132 0x21fc23b887b0c6e))))) (q (q (q (q (w 0x2d6c380886a843f 0x11de2f68ace84ab 0x14ee34586a910e6 0x1ec03e807f04a9) (w 0x95632d811910de 0x1a222c9c2c50e9d 0x220c02e805f04aa 0x1a263478aac84ab)) (q (w 0x2d6c4358d570e1d 0x1ec08c886f00fe 0x21ca35ec88300fa 0x1d4a39fc629157a) (w 0x4cc39b884b01d6 0xbb417780e30856 0x1f0c52e83250c2a 0x201c04d8099011e))) (q (q (w 0x1cfc35286a70792 0x21cc42f85ed03fe 0x1cac31486ef0c6a 0x21dc29d86df0dc2) (w 0x1af4336866310f6 0x27c04e888304aa 0x87c42783410232 0x1c8c33d408f90ae)) (q (w 0x2b2212ac69310f6 0x2b6c43d853b8d1e 0x1a2c43f825510e6 0x197443b467b811e) (w 0x1fec43d86fb155a 0x19ec047821f109e 0x1af63388742811f 0x11dc439808f10fd)))) (q (q (q (w 0x215c10f884f0cf6 0x87e08c801e811f 0x7c418787190de9 0x87c1aa832f042e) (w 0x17437f885b07b6 0x88443f807d00f6 0x74c0f8467b811e 0xf6c187832f0e7f)) (q (w 0x1ec02e805b076e 0x1564520405d80fa 0x1c0c382887710d6 0x21bc03e807b00fe) (w 0x76418747678232 0x17bc536860706fe 0x18a458147c38cc6 0x20aa403c66d10f6))) (q (q (w 0x214c43d881786aa 0x220c403896f155a 0x19ee047887f0cf6 0x19ec4278a2f10fd) (w 0x32d4429467b811e 0x1ec42d83db1856 0x201e08c886f00fa 0x1d9e37f87671105)) (q (w 0x307c30981f5100e 0x17b404783190a4a 0x201e43f867b10e6 0x21bc2d1850715cd) (w 0x323c58348538232 0x213c30482d103c6 0x202c237863b080a 0x214c4318b2110f6)))))))) (q (q (q (q (q (q (q (w 0x17b4437809f0132 0x217c08c886710e6 0x168c4218611084a 0x17b443f880710ce) (w 0x464437867b10e6 0x1861a4806088df 0x11bc1e1876710b5 0x19ee2d28c5088df)) (q (w 0x9fe13f828507d9 0x1d9e4398b2115fd 0x217c07184310a59 0x26c04c8b210266) (w 0x11d204dc60f0a4a 0x18d4403ccc70546 0x26c4318abb10be 0x1fc307869310f6))) (q (q (w 0x1494237809f0132 0xd6c08c886f0b46 0x321204dc08f10fe 0x1bec396480b8b46) (w 0x1a3c43b8119179a 0x26c439882b10f6 0x23c237887f06b6 0x18bc6aa861e8137)) (q (w 0x13d408c886f0b46 0x215e087841a90a7 0x18d423880170032 0x1ec439869310f6) (w 0x11bc43f868b10a6 0x218c04d8525011e 0x220c2b485cc88e3 0x21bc517887304aa)))) (q (q (q (w 0x15a454048538232 0x317400f8a4710b6 0x218c429847106aa 0x21fc03e807b00fe) (w 0x6c42d1808f08de 0x464437809b1096 0x1bfc52c872c80fb 0xd5410f885b0e06)) (q (w 0x46441b862f17a6 0x23c03e8767145e 0x149443f846f0d16 0x11341fe851880fb) (w 0x2c4c03f86290c3e 0x48c4c0845c843f 0x21ec10f88730862 0x213c1a680431522))) (q (q (w 0x14942378b130d16 0x26c42581b10b46 0x1f442f811910de 0x196c303421f90fe) (w 0x18dc54386df03b2 0x21cc34985ed10f6 0x27c04e8471945e 0x21fc237868b011e)) (q (w 0x187c212880a8ecf 0x21ec55988730c52 0x213c10f8a9110c6 0x212c03e885f0ece) (w 0x46443785a30136 0x1f6237887f0d16 0x109443d86290c3d 0x103c5f1845d09b6))))) (q (q (q (q (w 0x21bc641885f0086 0x219c237868b0232 0xc6443f807d183e 0x1c042e1409b811e) (w 0x46403d807f0a66 0x10c207845d084a 0xc6403e8c1f10ce 0x21cc34e8877011e)) (q (w 0x87e43f846f0136 0x331c23a83fd0841 0x21ec10f885f0c6a 0x218c04d88730d26) (w 0x11bc04f809900be 0x2c3c439409990fe 0x107429a8ad70b86 0x1fc02f80170212))) (q (q (w 0x2c4c28c811900f6 0x21dc381805c80bf 0x1761aa869d04aa 0x20ac43d853b0e59) (w 0xd544f6805d10e6 0x26428e805f01ba 0x11bc08c805b109e 0x1f44338aeb1626)) (q (w 0x21fc238887f011e 0x274047846f0d16 0x2dbc286405b813e 0x17e00b80dc80bb) (w 0x270a03dc2e316f5 0x714303407d81c6 0x74c4f3407f8be6 0xa7c169408f802a)))) (q (q (q (w 0x38204cc3e707da 0x82c197409b802a 0x27e3ca83a0813b 0x14d208cc3c91a21) (w 0x1c3a10fc51d016a 0xd741894255871a 0x26521d0c0d9053f 0xe1c413446f8792)) (q (w 0x352c00a841a88e3 0x5406e453b93ce 0x40c1a983328ecf 0xc1c17480ce8f2b) (w 0x15642e5484b85fe 0xcec571484f8b3a 0x24aa42dc39710a7 0x2e3242fc91d185e))) (q (q (w 0x16c4f848638022 0x22dc109894690cf 0x21ce0ce833690df 0x3c00980111441) (w 0x21ee511887780b6 0x4400780130f65 0xad413747b380b6 0x56613c815884df)) (q (w 0x349213cc3f318c5 0x17d41f1487f8d5a 0x1e861fa87a087c7 0x28f20efc34703bd) (w 0x17bc69848838692 0x25663f88c0892af 0x30024ddc2e519dd 0xbd40d949f1806a)))))) (q (q (q (q (q (w 0x288e01b8cc48367 0x3472016c0230059 0x22c35a4a2f8dd2 0x199c54746b38d66) (w 0x28f63228b988d6b 0x1da523c3431a99 0x8843b7407785ea 0x218e02d88628edf)) (q (w 0x66c4c44a59857a 0x11d4255842094bf 0x3c401442188e6 0x2a0602d80110026) (w 0x6fc0ba80490261 0xd243db41bf837a 0x83c19747b78192 0x244c2af892c950f))) (q (q (w 0x17b43024a8f96d6 0x16c0078ba09567 0x2af61de8c609573 0x221c45e8ac98686) (w 0x2e40a84acb9176 0x6c41a18120959b 0x2b5e33688f695a7 0x2b6e19d83471145)) (q (w 0x29f2571c1e31149 0xbac45d4a7d8676 0x17bc5cb4ae7917a 0x2bc621883e295d7) (w 0x188257bc4c910cd 0x10941f14aff8432 0x2c166a988bc9607 0xb6a583c1a90eb1)))) (q (q (q (w 0x4ec4664b0d8512 0x350c3738aaa961f 0x12a589c40f1623 0x91e403805b048e) (w 0x59c21c86791821 0x1c3438887c50822 0x13d45538a990a4e 0x201e2b485a31576)) (q (w 0x2c8632d84cf0db5 0x1b925b7c1070101 0xb3c1f24b7b8c72 0x1a744654b8d8732) (w 0x30060ba81ba9743 0x43a566c1951599 0x18cc4d54c09802e 0x304631886209357))) (q (q (w 0x100626284010919 0x1e5a246c75b0ec9 0x16c008800f0026 0x16142c4806c8eb7) (w 0x17b456e4c1f80b6 0x314605a810c95bb 0x297c3104c638a6a 0x297e02d83330c4a)) (q (w 0x316e02d801318b5 0xc5a662c62f08d9 0xeda149c2950526 0xe9214ac29102fe) (w 0x1ca44f243a580b6 0x17a425684f099df 0x7fc49c44ad8bca 0x4c62b4d1d91ba))))) (q (q (q (q (w 0x17bc5544c5780b6 0x34960bb8cc89553 0x16c2c1857f00d9 0x2b0e1ab8ac28aff) (w 0x18ac35584410c45 0x1b602d806c9a63 0x1324c4c05b1311 0x16c025404d80b6)) (q (w 0x1ffe02d87fe8097 0x162a597c05b165d 0x16c2c6458b80b6 0x4e02d80128b1b) (w 0x42007c05b001d 0x16c004401180b6 0x16e02d8d2a8013 0xd0417681f714b9))) (q (q (w 0x34e623f87509a57 0xeae1d583a900d9 0x4236bc6d70bc9 0x2fbc312426d84da) (w 0x7ac1874bef8c42 0x34fe1688c8e9a77 0x2a926a5c219065d 0x32e42f04aa58aaa)) (q (w 0xd6437b4cb98bd6 0x33d26a7c63b1a9b 0x13c0994cf58d46 0x355e60f851c9aab) (w 0x21ea6adc6330c45 0x7c243dc6210432 0x279e4f380df00ce 0xb726aec351150d)))) (q (q (q (w 0x358612982510516 0x19622e806508bd 0x4c00780111025 0x35a60bb81ba9027) (w 0x1124225800f007d 0x35b61a88b4a9ad7 0xb6a3bac7750e8d 0xa3e37186db051e)) (q (w 0x35be35886af1571 0x30da6b8c0c10059 0xac43704c378356 0x35d622486269ae7) (w 0x189c35586ad0021 0x35e61cb83e69aef 0xcda6bdc449007d 0x175c28c4d7d8a62))) (q (q (w 0x36062a985189aff 0x360e28f8b8301b9 0x356a6c2c65f1559 0x4f45ed4d5b8886) (w 0x2c1e58383ea97b7 0x2418bc1ef062d 0x36428e84af0b1a 0x2f409a4d8792b6)) (q (w 0x36062028d809b13 0x17aa6c5c4ed0bd1 0x11626c6c4ab095e 0x157c49744598862) (w 0x298c4a74d8f9292 0x2e4c3064d9192a6 0x24a42d1893e9b27 0x254c530894e9b2b))))))) (q (q (q (q (q (q (w 0x2514218890894c3 0x2514527894a9b2f 0x249c6cb85269b33 0x253c5c089489b37) (w 0x34fc44b4d9d9256 0x168c49e4d9f9162 0x168c4914da1924e 0x168c4a04da39272)) (q (w 0x2b744684da59256 0x369e4a48add9172 0x252c4938d9707c5 0xd7c1874da9928a) (w 0x36b65c986049b57 0x36744a94daf9652 0x1b826cecdaf121a 0x314c4a64db18e56))) (q (q (w 0x253451e895498a7 0x253457589549b67 0x232c0f188b29b6b 0x2ca46dbc609147a) (w 0x36ee59486089b73 0xf6a6dec6fd1b65 0x37060458dbf8112 0x13d44754dc38e0a)) (q (w 0x34744574dc591da 0x246427a89269a3b 0x24f4612889a9b8f 0x225a6e4c8f7119a) (w 0x372e47988c9184a 0x17d43094dcd9272 0x4cc0ba80e09b9f 0x6420e40e18262)))) (q (q (q (w 0x278617289e09ba3 0x14ca6e9cdad1b21 0x7c47d4bbb9776 0x375e0b881509bab) (w 0x23cc6ecc13b11ed 0x37546eec01f1bb7 0x219c15b81d69bbf 0x65c2a84de18022)) (q (w 0x36ea6f0cde1033e 0x19744a94de383b2 0x374a6f2cb93129e 0x298c4a94de79652) (w 0x9ae13581d69bd3 0x36c615882bf1b61 0x36c46c9cd931b21 0x364a6d8c6fd03b2))) (q (q (w 0x11342da8db10c52 0x7642a886fd1746 0x1a42558de102a2 0x6400a8405083a) (w 0x370c59382bf010e 0x364c2318ba29b27 0x378c6f04d93857e 0x364c6e18b27080a)) (q (w 0x36c639686f49b27 0x2c9a6c9c7011b25 0x67c0cb85510e02 0x37846c980109bc3) (w 0x107a6c9c7051b86 0xeda6e1c46307fa 0x178a6f1c06900d6 0x10146de4deb9a52))))) (q (q (q (q (w 0xaec15f8dc30c4e 0x11a425584229b7b 0x108c00b8aa29bdb 0x4ec4a84aa3883e) (w 0x22f4030888a9bdf 0x7c47588fb11e2 0x7c42e2830f0206 0x378c2a883d70666)) (q (w 0x2a8c39486ef00d6 0x18d431b86e10846 0x22c6f683b51b26 0xaec15f82b1010e) (w 0x1c3a030cdbd0dfa 0x7645454dbd9726 0x1bf42028dd29be3 0xaec15f86271652))) (q (q (w 0x375a030c0611b86 0x2cec2a840b7816e 0xf6a1dac061076a 0x18603083b5032e) (w 0x33da1dac33b11c9 0x1c140304cf78c62 0x11a425584ee80c3 0x253c34e894889df)) (q (w 0x374e00f88f89b87 0x189c6ebc3fd0899 0x154405b851c9be7 0x22c0438b271beb) (w 0x2246f04df780c2 0x22640d882289bc3 0x36ec51e88b31276 0x1642114ca3d166e)))) (q (q (q (w 0x8a445c889f069a 0x285429b80e30206 0x18d431b8629017a 0x1714370872b0a3a) (w 0x37ca2c8c40509de 0x22c2028db30c56 0x22c2c885b50576 0xac46fb83bb07ae)) (q (w 0x1846f083db057e 0x2f965f288fa9be7 0x18a439489ed1b72 0x10142c88df30c6e) (w 0xafc04583d70776 0x37841ed8df70562 0x10146da4df380c2 0x7c2f788f49b6b))) (q (q (w 0x27b43188d911b5a 0x37e639684051b6a 0x105429b81090105 0xd6437a4dfb88c6) (w 0x18f46ffc63f1bfb 0x1cb42e28df91bf6 0x118c6eb4df98116 0x36443138dae9bf7)) (q (w 0x16d40458dfb080a 0xaec6fb8df31bf2 0x364c1ed83d7057e 0xfa030c0611bc2) (w 0x14cc55c8109088a 0x3c59c4d938a6a 0x2e844644daf8026 0x378657188bc9743)))))) (q (q (q (q (q (w 0x14da6f9c6311b39 0x147462880d51af6 0x7643064df79a6e 0x18637e80609bf3) (w 0x380659383ff0109 0x380e39586e10c79 0x4d2030c70500c1 0x2afa194c12d0652)) (q (w 0x2abc4454abf85ca 0x1dc2702cdc511da 0x31b44554e078862 0x1dbc4684c6d91b2) (w 0x1542704c8fb1172 0x197c12a4acd959a 0x21de35b88769c17 0x34be4798d2f1149))) (q (q (w 0x239c4a48bf91171 0x381c44c4e0d929e 0x241c4598943124a 0x147405a85369c0f) (w 0x25546f789469c1f 0x18638080609bdf 0x1812530c70d14c1 0x18ac6d94e119652)) (q (w 0x38566f2870c9c27 0x384e2a989551c26 0x18d470bc62f1bcd 0x18425784231c26) (w 0x2542709c6fd080a 0x298270cc9551a86 0x189c5944a619bca 0xafc39586e11c32)))) (q (q (q (w 0xa5a70cc2b10576 0x1cb44f683b315e6 0xf5c59482b1056e 0x107470c86350c5e) (w 0x31f42bf8581080a 0x15dc04584ef095e 0x215a15bc0611c26 0x1b8402786ef0652)) (q (w 0x1cb46fe43298c6e 0xf5c0de83290c7e 0x6420a86271c06 0xac427782b7002e) (w 0x22c04382bf0576 0x14cc2c085170aee 0x12bc63e8e130b06 0x28dc5cb42b780c2))) (q (q (w 0x374a194c94d12aa 0xa2c14682d9062a 0x189a194c3290dc2 0x18f432186b70426) (w 0xf5c39580890652 0x36fc27743b387b6 0xadc2bf85170766 0x384c20285810aee)) (q (w 0xece03084af18fa 0x15fc28b872b0651 0x18420285810aee 0xca670983b308d2) (w 0x1adc54b80bb1441 0xf5c044819b032e 0x10541948de707b6 0x160428b84050766))))) (q (q (q (q (w 0x1842578c7d1c26 0x2e6447d4197856e 0x2694194c01f11ea 0x1f5c1ed83d70336) (w 0x18fa1d9c6370c52 0x1adc19383590c4e 0xf5c39680890dea 0x107400c83b307b6)) (q (w 0x384c2c08577080a 0xadc03084af18fa 0x1cb44f642b7832e 0x18bc19483d70767) (w 0x65c15b86350c76 0x384c2c08577080a 0xafc6b9419780c2 0x1842a78196856f))) (q (q (w 0xd4c18940618e02 0x23b4077888a832f 0x160e1a8831289df 0xc54187835301bd) (w 0x190e158824a8c7b 0x1cae48e84f51255 0x2ae22bec57d00d9 0x1ec44f48578336)) (q (w 0x28de49588d111ce 0x24ea54bc5bf1571 0x1072579c9250b46 0x2a5c29b4b978c6a) (w 0x1c140304a978a66 0x251434e894a80c3 0x1a4c34789429733 0x2b2c4634b999732)))) (q (q (q (w 0x1c445208b369ae7 0x264e2bb89929b7f 0x23d26e9c1e311a1 0xf0c47d4dfd8786) (w 0x1c2c5a488f49c07 0x18145d38dbf147a 0xf0c4794e139652 0x178c0c68df49c33)) (q (w 0x17bc3044e1b8aa2 0x178270ec8f51bc2 0x340c098446988d2 0x24aa681c135107e) (w 0x387e4868949141a 0x36d2710c3cf11ad 0x2cac5734db58dfa 0x14dc05a8b3895cf))) (q (q (w 0x388e1e488d29657 0x426dac7011b69 0x2e8c6f585b90b6e 0x131c5934a219442) (w 0x37ae2028de69747 0x14ca712c13b11c5 0x7bc1874e278b6a 0x38ae0f481d69c53)) (q (w 0x2a043d980110fdd 0x15a449c47ef801e 0x38be05a803a9c5b 0x288a702ce0511a5) (w 0x2392718c20301e6 0x1dd40f34e3385d6 0x24842b4890e8eeb 0x243c52188fc9c6b)))))))))) (q (q (q (q (w 0xef46364e37922a 0x29d2636c8ed11b2 0xa941324e398862 0x22a2152c37906ea) (w 0x22621bcc88f1046 0xc3a411c925155e 0x6542a84e3b86a2 0x38fe2d188d89c7b)) (q (w 0x23aa71ec19d1c79 0x390647d88f10ad2 0x390e47a8a4f11e5 0x232a05cc0b90075) (w 0x2332722c8f50366 0x392647b8e478366 0x113a725cc010bc9 0xf0c4744e4d8992))) (q (q (w 0xcbc09283369c9f 0x22cc1c888989ca3 0x394e47a894f1276 0x197c72ac9cd11ed) (w 0x395e388870d166e 0x39661c383971179 0x1c441c38a3f1179 0xc3c1b080de9cb7)) (q (w 0x38b44a440df862a 0x254c2b4893c9c5b 0x38d671a892a9cbb 0x237a72fce2d1229) (w 0x2e0447a4e61877a 0x23a447988f711da 0x22c441988c89703 0x2b3656685349cc7)))) (q (q (q (w 0x3996377835b1971 0x13c404484c11be9 0x39a62da8e1a9ccf 0x379a735cd97124d) (w 0x39be2028e6d8e02 0x36d420f862f0c6a 0x36a609d8da8883f 0x17ac37a81271971)) (q (w 0x2e5c39480690956 0x107c64b89931cde 0x37e45d24e719b6a 0x379406a8a210106) (w 0x386c2db85b910ee 0x391243bcc970e02 0x37943188a21972a 0x21dc739c6290e02))) (q (q (w 0x386c73485b71bf6 0x18a4253841d0956 0x10144c98e710c5e 0x394a43bcdb5083e) (w 0x11da70dce0d147a 0x22e44738e698d26 0x1fba738c94912a6 0x39d604180850102)) (q (w 0xc3c39f8cb51c35 0x39de3808ccb0dde 0x332c73b89ed1c35 0x1ac2028de30e02) (w 0x73bcb970c6e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,188421),(3,15089733908562725355524),(4,139101912670389),(5,1153058409979240617),(6,3136275286093304504345),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,3209985700643312181268),(15,123157383282747),(19,30789882634260),(20,83019638169685),(21,1085498367583641769),(22,188186834760201105790816354310),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(34,12396644407632502292552),(35,16118613631988707925049090059454693380),(37,11275534473),(38,13423018121),(39,13423149193),(44,15089778950057228369924),(45,136901614280841),(46,59379802611780),(47,878300893853974677),(48,1062977619862528191),(49,563003285574426692),(50,101553901350688712183808008),(54,13691617436),(59,123156577083445),(60,14942214005766452543494),(61,391847256133115929),(62,1040432681274646551),(63,7248076835),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,16107577515),(71,7822248249101296885912),(76,91882494631631095138156576),(77,954862087989067925),(78,855785096552456355),(79,2515206976177037316018260806860804),(91,102265185853589),(92,106663500800151),(102,10182836931263069331474),(103,10182981046451145187346),(104,10182981059645553156114),(110,810733705035423890),(111,75263454537274165730443410),(112,64079857652126527008161928),(123,10256632915856673923090),(124,10256777031044749778962),(125,16712007737),(128,8265109707462920052887),(134,819742003801809042),(135,963857191877664914),(136,963870386419851410),(140,3691421734),(157,8389533799),(159,1393950398656808399067026775367510177429372932),(172,1342132618984276011),(176,391859900986621981),(177,1393928620086824383383787193400215114419847172),(178,34088618950685),(182,27808651428806301539606548),(185,851282594758877330),(190,8154415753665008828565),(203,824258248618221716),(211,68725986779165),(217,131952670105653),(221,88521290514584),(222,123156108132508),(223,67707262318292115997835414),(224,123156108116120),(239,29140413947945),(243,10773132750418941878306),(248,94569275629730),(249,98967590576290),(258,10846928735012546469922),(259,10847144907794660253730),(260,727939572774482331711354249224),(269,819750800968704162),(270,1035923583082487970),(271,999920077985456275),(276,38884584385570988015886932426237657108),(280,279256166205440019),(281,139104327958618),(291,338961285152716275350657272241308573245592),(298,68726724976693),(305,1342104577746755623),(309,842269348727128227),(310,1058459173606678686),(311,102266125508775),(314,1342104578082299938),(315,680077632351952946),(316,1459212463790161989),(319,59927142178848),(323,671067134360961065),(327,77380144857964063808143528),(329,1067454278904684692),(330,1135028614817333413),(335,815244452293714068),(336,3800470662737129971748),(337,1035945575865442501),(338,737844302162181460226912567322),(339,32989107314727),(342,106663500726277),(347,9445818463005819003055),(355,62127776063529),(361,11216124826914795126824),(365,97318457409704),(366,131953275027628),(367,131953275027624),(368,131953275011240),(395,6936804533563641110676),(404,623992510446790296845466009668),(438,47834259382342),(444,64079267230193384946303036),(452,968378385838825625),(453,810733705035440277),(455,562984042241605677),(456,563003283695018009),(462,8389042221),(464,959366237774971033),(466,112162871140533),(469,139101912670395),(473,9298280541413258485941),(474,136351656124469),(476,1135019818724262044),(488,252231819058208793),(491,12819316918),(492,14429970591),(496,101167350997015),(497,7181492294),(508,59378191736873),(512,119860459299015),(521,11953868503918762827842),(525,8486331036854419472534),(526,112163609419970),(527,9298208472273543274690),(528,8560244123836442230920),(529,116561924391109),(532,51682885574723),(541,12027664488512367419458),(542,12027736546106405347394),(550,963883583378350274),(551,1035941177416278210),(552,8892375602350102462600),(554,62129789739085),(556,463918595744276548),(564,77379849651506592546889925),(567,32989040255001),(568,563012079788154921),(571,60480052191273),(573,6198790603742216781847),(579,12175256455500821782597),(581,1058459725174702275),(582,2285845),(588,309517654360614360320334495748),(593,436881603206488095),(595,13624737989),(598,77380107905923623541080224),(605,37783101259502969465995268),(619,68726054035529),(622,9187383865151929393302),(623,12396716465226540220488),(624,53881774465043),(631,7896044216645155479575),(632,1080978823360118984),(633,1080987069898670284),(645,3136320322089578283044),(661,391858252256043033),(669,569516497928940579173858312344),(698,1947341606001797778061369811271684),(702,1013431426891743404),(703,121510733455532),(705,824258248953856148),(709,139103322218668),(710,139103053717676),(712,103678890822494178623503682431821234213348631437958099356605464638),(713,117570913870297109673148422),(715,508960090381426713),(750,77681785949476976015360136),(764,60480052076579),(765,3800358079344857653273),(779,58830784872486),(798,64080005239605309669081234),(801,57732997076640522871013512),(805,1947304454500553425822304321011718),(807,279253966779727917),(829,53331616145440),(834,138554573168874),(835,7382818854),(836,62129655603241),(857,131957436268774),(858,7181082669),(862,117269973957713831009583108),(875,72846377827951733141807264),(906,68726725247029),(909,4169428084752130941001),(917,1135024768069632083),(919,14351864145614343290884),(920,117570471166459236979884036),(921,14499438098204019703812),(922,1769969080590188548),(923,14647012050793696116740),(924,1703885825068828578298268649308164),(925,14942159955973048942596),(926,14794631044877875544068),(927,94569275646117),(928,982955523689030385706866073624),(929,14315015698961427202052),(930,14499483139698522718212),(931,14610163604140780027908),(932,139102919499924),(933,14942204997467551956996),(934,3186967),(935,14351918195407746891782),(936,1582216129875072045039775274549252),(937,14610172612439680614406),(938,382838957232504857),(939,3186987),(940,2292152470062705267505270049783812),(941,927843789497942074),(942,53332622835737),(944,3350805),(945,3219749),(947,810737553594581141),(948,51682885672982),(951,1080962870575276073),(952,328801260268757017),(953,3219755),(954,1541591888941272553707278082113540),(956,3350821),(957,3219787),(959,3252519),(961,128657222557782),(962,106663500726289),(964,17614096474918247351157474233877225490),(967,981891382267494490),(970,968374537346662553),(971,873800593164091450),(974,3187015),(976,30830375736082308503060484),(977,12212086874558538317828),(978,873790697559441448),(980,17613853160288775911932482322849480708),(984,1070562369525483363074759698381384218103119876),(985,1035941175671111782),(986,927837191354384408),(987,436895896656093206),(988,900826588974825544),(989,1053948976305422442),(990,130857454854183),(991,1024045),(992,47834258989081),(993,101167217483883),(994,53332488675408),(995,136905372377257),(997,9187325324954648723604),(999,873787397950546031),(1001,130305551278274),(1003,1035932928931324066),(1005,508967237542551593),(1007,6107619350),(1009,4899495972),(1011,3136275286093304504340),(1013,8265069193209423577184),(1015,76171182108818195604684958),(1017,68725584338964),(1019,752135226389880882),(1021,139104932995303),(1023,139104396091548),(1025,1135013769598091388),(1026,10256777031044749778965),(1027,309518863544760454524155592708),(1028,873798394140835894),(1029,53332153114694),(1031,954869784503271508),(1033,963883581633183830),(1035,1121528813870047413),(1037,68726389317673),(1039,56628808704041),(1041,70730056338524778193895479),(1043,508939747201572905),(1045,136905372786872),(1047,32988906012713),(1049,3959857193),(1051,136904701452472),(1053,828761848514101396),(1055,959367887847751827),(1057,495452590168531017),(1059,9187311813598091051032),(1061,683368291341603338520738627608),(1063,68725987041360),(1065,32989040255012),(1067,113262516879511),(1069,68723168157732),(1071,9298122900026426138646),(1073,113261375971486),(1075,113262516822174),(1077,981897980142665818),(1079,1116993324109840424),(1081,1004407182790541471),(1083,76170923831890312561180858),(1085,8781695141206379913374),(1087,132506654728361),(1089,562996686222671897),(1195,62129789821002),(1196,569483248557709473859642834972),(1197,117111143178393),(1198,828761848581218452),(1199,70125113957521374682841241),(1200,117111143178387),(1201,118210789040281),(1202,14462598659850004201478),(1203,1582191371073917402547305542893572),(1204,2089281327771555914135819929124868),(1205,1008922878186094661),(1206,127008492937417),(1207,8389492789),(1208,8389533749),(1209,12433456811741953523718),(1210,11073847394),(1211,1541626551262151142884897198227460),(1212,115708633757849303062952971453800430747652),(1213,62129588461606),(1214,3800308533151081578537),(1215,3210012722792375926809),(1216,120960573808661),(1217,8264952076524132671509),(1218,2089303614319446410256819423412228),(1219,13221249060),(1220,131404995747998),(1221,68726859587658),(1222,1121523314097201315),(1223,62129789820970),(1224,2711877),(1225,1013431426891686082),(1226,279256165937225753),(1227,53882177364018),(1228,7248601124),(1229,53881774612516),(1230,616566681939406775034495598651),(1231,1121523315238314150),(1232,136905372795105),(1233,136905372786913),(1234,1121496924677259414),(1235,50033483874324),(1236,127558851551271),(1237,1040449724912836774),(1238,127008023060630),(1239,2068998914540794743476858210353158),(1240,6912770084),(1241,56631426146377),(1242,68725987041340),(1243,136904768397481),(1244,14428987415),(1245,4612068856835065946137),(1246,843781),(1247,824258248953872534),(1248,1121496923871953046),(1249,1040432681274646678),(1250,68725986992133),(1251,68725987041339),(1252,128651249950725),(1253,120960574922947),(1254,8389361723),(1255,1121500773102297238),(1256,391859901389250585),(1257,6912786470),(1258,130857386434599),(1259,8389533756),(1260,508960090515644448),(1261,122608365781166),(1262,136902688022697),(1263,1085495069049020623),(1264,562984042241630234),(1265,120960574922953),(1266,140754200436937),(1267,524942193923181557990164701330),(1268,123709756727446),(1269,47834259382345),(1270,140754199961781),(1271,140754200436967),(1272,2089281327771039405301756061679620),(1273,53332488708128),(1274,8389533755),(1275,1040432131384615062),(1276,1071984270166909129),(1277,508946892819038233),(1278,136905372803077),(1279,136904835670021),(1280,1071984270166646953),(1281,68725651234869),(1282,7584145446),(1283,7382818886),(1284,7584145478),(1285,122608365813927),(1286,495452590436966473),(1287,495454789795766345),(1288,136904768413877),(1289,8389533788),(1290,1035941177416278213),(1291,9445818463007429755055),(1292,13355589735),(1293,136904768397465),(1294,140754199945369),(1295,463924093772251209),(1296,72544183090872744565112900),(1297,2089303612203088261587729672962052),(1298,32989107363845),(1299,139104865747039),(1300,2693476858882863341588),(1301,2693463348083981230100),(1302,77380144830941916288123055),(1303,119989023840512291612180484),(1304,72846340961481333518287016),(1305,1085495069048692899),(1306,70126220762173494508462216),(1307,76170222661939284124074046),(1308,17780331217934466373546237974989029380),(1309,59380205264969),(1310,126452226678852),(1311,8389361717),(1312,8389484636),(1313,463922444504809545),(1314,414377900465627161),(1315,47832447205401),(1316,1040435979809530006),(1317,3578997143861528305686),(1318,32439284441120),(1319,7181492262),(1320,508960089911664710),(1321,436879953871896607),(1322,279253966913970198),(1323,508967238280945737),(1324,131405465313438),(1325,270246767524896803),(1326,30790016974886),(1327,8560329686730864517286),(1328,9298240005709620805700),(1329,7584178244),(1330,127558852591727),(1331,30790016999462),(1332,53881573171255),(1333,30790016974870),(1334,8389484604),(1335,101167217803285),(1336,1139547611097522360),(1337,7181344845),(1338,463924642386993193),(1339,117107921231941),(1340,9335137998564702781628),(1341,1139533315634217118),(1342,265742618141802518),(1343,3209999211993493815321),(1344,1135020367473262716),(1345,47833655304200),(1346,1071984270166581417),(1347,855785096552505513),(1348,508966138030923824),(1349,1121499673590669476),(1350,508953492304863273),(1351,1008926177526521949),(1352,508960090515644441),(1353,436899197338689561),(1354,1044962120432017571),(1355,986406529183105182),(1356,50583374045204),(1357,1153058409375244457),(1358,508960090515800137),(1359,62129588052009),(1360,8560226109437798056007),(1361,7822320315492702863515),(1362,436899197473169488),(1363,50583374045252),(1364,8389484580),(1365,50583239802953),(1366,62129789829161),(1367,423386199232012313),(1368,53332622934041),(1369,7248601156),(1370,50583239729172),(1371,508937546970218504),(1372,113261375897751),(1373,463922444504834121),(1374,4612122900030594408473),(1375,34088820318234),(1376,60480052191267),(1377,7932924203346387214472),(1378,59379332751396),(1379,270246767524986921),(1380,563003283695132697),(1381,56221766037654591100428340),(1382,67103500542410880850542748),(1383,495452590436704297),(1384,53881573138485),(1385,436879402102603784),(1386,9187518998432739565704),(1387,1080966173539803194),(1388,15905603652),(1389,100066832883765),(1390,9297969753449839779908),(1391,59380540547113),(1392,14294753301),(1393,837761893560393765),(1394,62129588461638),(1395,102266796671027),(1396,9187446923243293974664),(1397,8389484612),(1398,1135044011403051232),(1399,68727060914268),(1400,58830785011785),(1401,1053965472469172319),(1402,7859141737248246145160),(1403,1004412131129745566),(1404,563012082405646409),(1405,60480052453449),(1406,508966138702209097),(1407,1071984270166646959),(1408,1071984270166532259),(1409,13355540583),(1410,837768495126904884),(1411,153823748380741776977793541939238533120004),(1412,563012082741190729),(1413,69823657405494696363671704),(1414,97318457401512),(1415,1080962875004870708),(1416,4612194975768520499268),(1417,563012082002993225),(1418,120409342460062),(1419,14832083052),(1420,62129319895113),(1421,13221331042),(1422,62129655382057),(1423,91816133935174),(1424,9445818464106940571729),(1425,270248416993779748),(1426,131954214576300),(1427,128656686538949),(1428,15705358435),(1429,968382784556253333),(1430,50583642480713),(1431,132507057873052),(1432,50583642480708),(1433,32439351566374),(1434,59380540809289),(1435,1053944575775555645),(1436,118210520432786),(1437,122608365813934),(1438,968378385838825619),(1439,112712626946228),(1440,436896998114320416),(1441,508939747201581097),(1442,60480052314163),(1443,1040435979809480854),(1444,32989308706842),(1445,1040435979876753577),(1446,981901272838471763),(1447,136902688047273),(1448,12684599404),(1449,14430027871),(1450,1153058407294894249),(1451,7822104082230603603991),(1452,121502545199136),(1453,68726725288027),(1454,1153058407294771353),(1455,1044945623596015687),(1456,1053958868621434964),(1457,423386197420040217),(1458,671069333585567794),(1459,252231819058356271),(1460,14899929159),(1461,981901275388715101),(1462,68727060914236),(1463,968380583385489559),(1464,51683154124870),(1465,6107619398),(1466,68725986730013),(1467,8265145765399547363474),(1468,1044962120365007014),(1469,77380144848943669944123561),(1470,9445818463007429746864),(1471,436883252742365209),(1472,72544183289049822015209530),(1473,14295793821),(1474,58829979689010),(1475,100065759141929),(1476,100066833662009),(1477,1004420374849577106),(1478,563012079989489709),(1479,3468397745861227175958),(1480,1008928926440472751),(1481,131957099831405),(1482,7248633924),(1483,9187564044324349452482),(1484,131957100691567),(1485,4169450608248899780682),(1486,8634085152667758051421),(1487,436900847076114457),(1488,1053968768722395188),(1489,131407344656581),(1490,131403384914083),(1491,1053942376752324662),(1492,68725584339004),(1493,562982392772878384),(1494,1044957722989633672),(1495,968391030960472212),(1496,279255616248537126),(1497,119861129519199),(1498,123159933796447),(1499,2150128559605563465813169839144966),(1500,126458199302230),(1501,67103500542410881588691096),(1502,126458065084500),(1503,53332018872397),(1504,139102851514458),(1505,981877083783782453),(1506,139103254167648),(1507,139103254110304),(1508,58827831877673),(1509,53881573171253),(1510,140754199961753),(1511,1080990369439408224),(1512,16980426851),(1513,140754200355017),(1514,1703910586891928834940339568640004),(1515,119855089795162),(1516,139104327958634),(1517,15121510078609214046209153087049875460),(1518,139100301377588),(1519,981883686088294459),(1520,14647124667723489001476),(1521,360328106927792153),(1522,1135009372759720060),(1523,963869287578779707),(1524,16980574314),(1525,53882177380402),(1526,441402797100326965),(1527,8560329699376322068646),(1528,58830784970802),(1529,270246217769173012),(1530,8855491107651666583633),(1531,62129789599785),(1532,58830784749609),(1533,508940846780317737),(1534,436900847008981065),(1535,265743167897616404),(1536,88521290481813),(1537,53882177216562),(1538,122060220588185),(1539,7858754358953634054180),(1540,963877533245440151),(1541,62129588412489),(1542,53332421550153),(1543,72541157423977005262118936),(1544,1121527164602491046),(1545,118780540864369113610452996),(1546,436882153163653145),(1547,1085496718383702214),(1548,51682885541955),(1549,16644792444),(1550,53881908928562),(1551,123709890928812),(1552,16644915299),(1553,1040449724912951449),(1554,436883252675256345),(1555,14499523693536048365572),(1556,2292105426830165765949484571869188),(1557,53330273804313),(1558,1080992568462663776),(1559,53332153114646),(1560,56630553681956),(1561,1085498367583903945),(1562,46734143701000),(1563,382836756598431752),(1564,1080992565509873716),(1565,1080990366486618164),(1566,120408603852852),(1567,123160000020576),(1568,47834259382294),(1569,563003285439995957),(1570,68723436593193),(1571,6510313489),(1572,51682885197843),(1573,53332421566486),(1574,14765694997),(1575,970574310239565118282926260230),(1576,819742003801809045),(1577,136355147202671),(1578,51682885148691),(1579,1117005968963780754),(1580,68725986992187),(1581,7600842277073078861864),(1582,927840490963058740),(1583,53332421566534),(1584,4612122901680063184921),(1585,8191322742713088147605),(1586,8389091373),(1587,120410751336532),(1588,563003283695140889),(1589,32439351566358),(1590,69521130672074322757730360),(1591,98966449619093),(1592,1071983718196240559),(1593,53332622811168),(1594,3579091738697908314141),(1595,963140926683791400864667795462),(1596,1342130966160039973),(1597,139103322153108),(1598,128106796474565),(1599,6912884786),(1600,62126366826537),(1601,1121527164602867913),(1602,51682885673030),(1603,11208106087),(1604,56630956449842),(1605,120960574906568),(1606,3800308534800416170025),(1607,436883251936960537),(1608,9445746396615687774357),(1609,62129588314185),(1610,7584202769),(1611,123709756711060),(1612,112163609436357),(1613,1049462422531268756),(1614,463920795237367881),(1615,954855485818429480),(1616,423388948615307290),(1617,13422329873),(1618,77380144853461015077814432),(1619,8486506694834220736662),(1620,1085496718383702182),(1621,4665484103397357041798155862425641),(1622,309507074673070050851986391044),(1623,680074332206211092),(1624,252231819058339862),(1625,4611951761595285520404),(1626,1121500773102297254),(1627,5503361059),(1628,9445746396615687766168),(1629,306277763768557604),(1630,486421748863377444),(1631,562980742968352793),(1632,382851052867067929),(1633,851279295821291666),(1634,9187518994583979081924),(1635,9187564030580252770440),(1636,959370087072440473),(1637,1121513417821560985),(1638,8389361709),(1639,123160268906652),(1640,56630956449865),(1641,55617339931267281554931848),(1642,8855310942778535420013),(1643,1724175665335251888982071854546948),(1644,3136216739298148646937),(1645,463924094040727625),(1646,8264970093125491130504),(1647,409875400349900825),(1648,423386199433338905),(1649,30789882716180),(1650,508937546970218532),(1651,140754199847065),(1652,1751954682080706564),(1653,563000536661114930),(1654,1085496718316462281),(1655,136905372737737),(1656,68726725189709),(1657,873801142919905404),(1658,14352066847730554765318),(1659,616566079247609626062098907298),(1660,7584178218),(1661,963875333819523218),(1662,436899197472923673),(1663,119989023854011543407607812),(1664,136904701313193),(1665,4340963073255496175081492915060872),(1666,53332622876701),(1667,47832447229983),(1668,508960090045980749),(1669,562984042040303664),(1670,2287648496959042740265),(1671,252231819058339881),(1672,34088551882790),(1673,68725584338997),(1674,68723168157737),(1675,56630352207925),(1676,8043739782374401204373),(1677,490946789235949621),(1678,8486511180289757937703),(1679,884741),(1680,8523364146486831153298),(1681,927841590474686518),(1682,7859141737248313286809),(1683,9445818456959444811977),(1684,8191345281055142977682),(1685,3691323427),(1686,136904701288617),(1687,8634112156677161943098),(1688,1085494517682479270),(1689,837769594638147638),(1690,70126184003807081819349128),(1691,120960574726297),(1692,145655974592827369775372087065332959723524),(1693,846777897163497635),(1694,562999986905301065),(1695,508960088367898649),(1696,68726725238869),(1697,68727060840516),(1698,14462751801482010001480),(1699,68726725238861),(1700,279256166004154393),(1701,1040435979876753583),(1702,136904768413865),(1703,136902688039081),(1704,562984042040262701),(1705,8389492795),(1706,7379526384184972222614),(1707,123709353722004),(1708,47832447229977),(1709,8781690628810659405990),(1710,855784546662473897),(1711,136904768413849),(1712,72544109294885952004866184),(1713,68725181480989),(1714,8389304349),(1715,270246767659229204),(1716,103914654646424),(1717,8523364145386782736542),(1718,1040435979809628329),(1719,1076489519061254295),(1720,14124589081765086717061592231679492102),(1721,67706708906968752166248500),(1722,1071983719337189542),(1723,8892371083904719020190),(1724,562984042040303648),(1725,1040449724778561682),(1726,8228216240208503824550),(1727,1157548814259364036),(1728,14294949957),(1729,959374484850278546),(1730,563012083211132969),(1731,9335011869184880877721),(1732,828750302635163669),(1733,9445818456959444656288),(1734,1153045213423902880),(1735,9298194960917522522197),(1736,1135039063197188164),(1737,8191322743263917785246),(1738,136354475982943),(1739,8855473093253559672903),(1740,1080992568865325094),(1741,72544035643031935813140562),(1742,76171182126845789596090436),(1743,69519433418459216568131646),(1744,1080987070233444447),(1745,1035951073959657567),(1746,1135030265761988703),(1747,9298194940031231033412),(1748,72544183289049822014709863),(1749,1121499673456353444),(1750,1080992561818779716),(1751,968387181260587166),(1752,1135044011402985656),(1753,1135043461244567620),(1754,16644792517),(1755,70730646760470013406888004),(1756,8634112153377687183428),(1757,128658296045604),(1758,131957099831356),(1759,128655343722588),(1760,13893099706),(1761,1135035764393869423),(1762,963886880972759098),(1763,1080981572541087827),(1764,72543814155991269300371518),(1765,69520097627368100155105342),(1766,69521499606954696363524158),(1767,60480321019942),(1768,112163609419939),(1769,1135006070465699877),(1770,9298167921732807360636),(1771,963883583378350277),(1772,1080966173539754042),(1773,1080990366889386042),(1774,72544035688060240069460093),(1775,76171182108828090672513192),(1776,837768498012176421),(1777,138552223965370),(1778,138554573144173),(1779,1135039063198056516),(1780,1135039055815073860),(1781,1135039063198056645),(1782,128107333427397),(1783,138555110064358),(1784,1121499673590669349),(1785,5111783786803968368772227985121348),(1786,67103500542409781338914974),(1787,571994797002983810091447500958),(1788,11073847364),(1789,1049456374747553989),(1790,128655343566911),(1791,77380440014876993648132279),(1792,1053953926456688786),(1793,138550948364351),(1794,64685353606639510147022906),(1795,579425459516293085672676081732),(1796,9298239979326845288572),(1797,563012083009413173),(1798,9298212981918471094396),(1799,990910129817305235),(1800,128658296373316),(1801,70730646787499307752259610),(1802,1135039063197196380),(1803,76171514195262914430574660),(1804,126456320278591),(1805,5111746645580106111759157063516228),(1806,8633913994994082414650),(1807,76170813101875824142696546),(1808,954863182198333499),(1809,102266795712570),(1810,1080963974516498486),(1811,123709756727494),(1812,846777897163530409),(1813,779216205366214819),(1814,9298194964216057405525),(1815,106663500767381),(1816,17115575191170419306506276129692844036),(1817,136351656140851),(1818,9298167937128117018710),(1819,69521130789177803707940946),(1820,3800470679781305147433),(1821,846777347407683748),(1822,990912328102043799),(1823,963870382325751862),(1824,9298167936026860560442),(1825,1053968769124614182),(1826,8855491099960051826794),(1827,1080962877890625595),(1828,1080966177231274096),(1829,77379554490089510639173781),(1830,1035950523265114306),(1831,109963645616191),(1832,855784545655660693),(1833,76170960720856716464554090),(1834,1080966173539827804),(1835,1080992565912641628),(1836,102266662002749),(1837,102266662002780),(1838,9298240000213002199125),(1839,9298194964223439454301),(1840,1035927976698961979),(1841,1035926881616838715),(1842,616564567795137668498136162460),(1843,4868323064690234347309129371549882),(1844,62129319632937),(1845,8855473100956046852167),(1846,1135039062929530948),(1847,1135039062929531077),(1848,9298240003516235317372),(1849,623997044029325859486864670788),(1850,9298240003517040574610),(1851,23021427558809858166959943939729719288605812670645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473764,get4 s2473764 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473764 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8745c8c08b1721 0x5405a8551066e 0x390a73cc0dd18de 0x39e472881f5003e) (w 0x36e47064e438e02 0x390e3808e431ca3 0x374081801f1a5d 0x16fc22785371c1e)) (q (w 0x14743808e43159a 0x390e0fa8a4e9c1f 0x1a42578e771c1d 0x18d431b8b97094e) (w 0x107c03084051cde 0x394a707c8771b6a 0x34dc737cde5172a 0x18a431884050e02))) (q (q (w 0x39de317841d095e 0x39244528a9f1179 0x1c0473cc01f1c8a 0x18a43188e771cf7) (w 0x36d420f88771c1e 0x9ac008441f8dfa 0x245c5fc88d684d7 0x236243bc9151152)) (q (w 0x248c455892517f2 0x39de2b489169c1f 0x2db273ec705083d 0x397448c4b6d872e) (w 0x39fe1e488e29cbb 0x22e2740c68f12a5 0x99c0eb4dd39ba6 0x9ac10a80109d07)))) (q (q (q (w 0x132426686269d0b 0x3a2634786c09d0f 0x1822745c3c911c1 0x2ce45bb4e8d9ba6) (w 0x130426686e096ef 0x23040f188a89d1f 0x380c5758dfc9d23 0x1b5e36b85e29d27)) (q (w 0x253474ac6631aa5 0x1c0438288f912aa 0x17bc4a74e978dfa 0x3a6e6dc8dd29d33) (w 0x19dc0af88750ae9 0x38347098a3d1b7e 0x18241418e9b13da 0x2ca431b89fd0c0a))) (q (q (w 0x101429e85070c52 0x17aa709c7290b92 0x384e3948e131bda 0x1bd40ba81270375) (w 0xd8472841278a3a 0x1a437a81bb1cca 0x384c2ed81270846 0x16e431b8635080a)) (q (w 0x24aa2edc6290e52 0x253c486894915e2 0x3a5c38285da95e3 0x36da2edc6fd0e02) (w 0x2ca47068e1b1a6e 0x384e6dc8af09b6f 0x40c114ce930451 0x384e70985371baa))))) (q (q (q (q (w 0x22c2c882291c05 0x1b2436c821d1c7a 0x27b469b8cb5139e 0x147405e8db71c26) (w 0x18dc31a83fd080a 0x1c042ed87050c52 0x18473e801907fe 0x7c70e42299d2e)) (q (w 0x1ac6f181f101be 0x1014114842300d2 0x18d431b8019002e 0x1c0438285db1d2e) (w 0x22ca114c6fd1cfa 0x232a1fccb9507f2 0x37941fcc3f9172a 0x6467b8dea8b23))) (q (q (w 0x39dc49d45db87fa 0x243457e89408d93 0x15a446b46d9929e 0x16e40094deb91ba) (w 0x133435b4e138b6e 0x2a5e2e08a969c3b 0x39244748afd11e1 0x39966f2801f1c8a)) (q (w 0x2f345c589cf1cf1 0x1cb470e863f19ee 0x101420a8a971be6 0x384c1fe8019002e) (w 0x7c45a8863c952f 0x108c732806900d6 0x18f62028d911bca 0x18bc10e8cb51bb9)))) (q (q (q (w 0x6400b85db0c7a 0x379a2edc4051b22 0x2a5c2ed863d8c62 0x2a5e2028e131c3a) (w 0x2cda093c1270bd5 0x254a6eecdbd0f86 0x37744a788b90d12 0x37766f2863f1ce6)) (q (w 0x1bbc6ee86311cd9 0x13c40438405024e 0x2a5c0458415082e 0x37dc6f28a20824f) (w 0x86465a85909443 0x2886043863f1442 0x1bd467383590219 0x171429b8a210e5a))) (q (q (w 0x5c2028415024e 0x21c04583fd0032 0x37c7394127952e 0x18fc0f880691bc6) (w 0x18c47084a2180d6 0x379420284231442 0x6400b84051c2e 0x1b644a94127824e)) (q (w 0x18409346d99bca 0x8a473e87011d2e 0xcdc6db41278e0a 0x37d40438e3d043a) (w 0x5c69484050dae 0x18dc1ff80190e0a 0xbac60e42298c52 0x288649588e7123a)))))) (q (q (q (q (q (w 0x37c7284a9791f6 0x8740f883371bc6 0x21c0a68e3d00d6 0x18a41148aa30846) (w 0x5c20286350c6e 0xffc00c87050aa2 0x53673385e281bf 0x1adc67b89cf1cf5)) (q (w 0x37d404480871c7a 0x19c3e541f18c7e 0x2de0a880b702e6 0x105c0a68df303e1) (w 0xff420284150a66 0x6438280171a52 0x178a0a6c0df07fe 0x33da0a8cd291bda))) (q (q (w 0x18f431f8e65139e 0x2240438e3d0d6e 0x176a0b9c4051546 0x1acc6ef80b7010e) (w 0x5440b9863b0c5e 0x154438280df029a 0x3a5c38086fd024e 0x5c00c83ff07fa)) (q (w 0x153c030c0611cfa 0xae415a8626816f 0x49e4e688f081bf 0x229c482881f11a9) (w 0x7fc6cc414d91d2 0x54645a894511c6 0x108a0b9c6350845 0xd5470d41f18c5e)))) (q (q (q (w 0x1c14194883b06c2 0x18dc5cb80190e02 0x160428b84af080a 0x8a66da80610aee) (w 0x1c1420f84151b39 0x8a463e85330e02 0x160405b84af080a 0x28fc46540b780c2)) (q (w 0x22a40ff88d68453 0x244c26d88fc8653 0x23640ff8dce87ff 0x107e4558923124a) (w 0x36ca2edc397119d 0x298231ec4050e02 0x101438085531652 0x184257863d02e6))) (q (q (w 0x39ba05bc6fd016e 0x1c04732872d143a 0x7c42c085770e0a 0x3a5c31786290c62) (w 0x101403084af016e 0x251c1f1894c80c3 0x7c62bb851882e7 0x315a2bcc5790af9)) (q (w 0x10c4495457d801e 0x6ac3a8463d921a 0xe3417283728357 0x29862fb86108d67) (w 0x29f40c380a912d1 0x1afa054c2eb157e 0x61e4a5893b17ea 0x2a8e479869d11e9))))) (q (q (q (q (w 0x104a5cbc1e31551 0x5bc0dd4c578f36 0x1e8c243416f831a 0x1274140816b097a) (w 0x2aa451e8a6d1316 0x1bf44a4418d9482 0x104433b86048503 0x101456c80b68f47)) (q (w 0x33de1cf8d6295b3 0x1852165c2cb1aa1 0x1812694c037006a 0x1a9c3434d518942) (w 0x13a42594d6383fa 0x367625c861089d3 0xfaa62dc00f18b5 0x15f26d9c093012a))) (q (q (w 0x18426dac3d507a6 0x5ca6dbc6a50872 0x1a7443e87fd031a 0x23ca0b9c947129a) (w 0xe743a14dcf939a 0xe8e1d18e289bbb 0x1734353818502c5 0x9cc421852d0e22)) (q (w 0x58e21885530afe 0x241c34e818d07c5 0x25520c2c7dd10ba 0x5ce29e870102e6) (w 0x63647882e5118d 0x5ca651c40f1945 0x142c37641738dfa 0x1fae00987ea8a17)))) (q (q (q (w 0x2da6efc4f511ad 0x4ec49540b78526 0x4ec48e4de7924e 0x273444f4ded9232) (w 0x5dc1884df39116 0x4ec49e4df782ea 0x386e714806c9c2f 0x3644ad80b70afd)) (q (w 0xa4c2bf40b79a6e 0x16fc2e088668527 0x15fe60287950712 0x16fe148828d0495) (w 0x1b02728c4f51795 0xa7634b8687053a 0x24ac71a89cd11d9 0x399e2e681269ccb))) (q (q (w 0x36fc7208e950d91 0x39be40f88e49cdb 0x23ac1948bb111ad 0x24547168dce9ce7) (w 0x38b673789469b9f 0x238a737cad70e19 0x335273bcdc714d2 0x2b5a66ac00f0022)) (q (w 0x39ee3868711070e 0x39f60c8819b0265 0x23325cdc5f51735 0x7bc71d4e938702) (w 0x3a6e2f688c89d2f 0x1e226a8c49d1aa1 0xf941f3829b0306 0x245434689568307))))))) (q (q (q (q (q (q (w 0x248c34689268537 0x24ec0d888988f13 0x238440f88b29d3b 0x22d2750c9431d3f) (w 0x2514751c8e3103e 0x3a9e55688a49d4b 0x30744944ea991ee 0x3aae4c289d2983b)) (q (w 0x241a756c69d122d 0x1a744924eaf8d3a 0x22cc53a88e09d63 0x3ace757869d0862) (w 0x229c4838bf911a9 0x2ca47598a0d1d6b 0x3ade71088ea9d67 0x107a75cc0170219))) (q (q (w 0x103c6dc4eb19d62 0x3ac67598eb09b73 0x23ac46b881f1151 0x3a7e74f88f49d67) (w 0x3a544744ebb87c6 0x207c4734ebd920e 0x3b0647d8ebf9172 0x3ac429984251d75)) (q (w 0x3ac60b986370c6a 0x24744758e95122d 0x3b0e2078a3c9d77 0x3af2762cd5311d9) (w 0xe045634db99b72 0x23ec45c88d105ca 0x1bd419c8ebb1b72 0x18dc31a8eb113da)))) (q (q (q (w 0x3b0c4a44db982e6 0x36e44a18915120a 0x1826dcc1730c6a 0x15dc2f085190daa) (w 0xd1464646d59b72 0x2aec49543cf879e 0x3af62078b949d63 0x23d400f89ed1d3d)) (q (w 0x3a7e299842507c6 0x1a746a98a0d11d9 0x2ca474f81850cc6 0x5cc31a86d50c6e) (w 0x3b43a74ec38a7a 0x69c3a1852d1ac6 0x2264703840d1036 0x22cc43a88390fea))) (q (q (w 0x34dc49285a30862 0x168c4d98163003e 0x20e443a89251276 0x61476188f50fea) (w 0x36e4594853d1d3e 0x5cc31a86370daa 0x387c581853282c7 0x58c0d3c94f1b86)) (q (w 0x58e0b98b290c6a 0x23cc4a18e951291 0x36fa0b1c163081b 0x1ca473685190aa6) (w 0x58c369806102e6 0x5cc5948635034e 0x327c4554163881a 0xc3c0ec899a834f))))) (q (q (q (q (w 0x3641b08d02881b 0x1b5673188f28da7 0x252a0b1c70102c5 0x327e1aa813b0f86) (w 0x39da537c1d914dd 0x2ab44544d038276 0x5cc0b18c9e9b73 0x37643808b291a06)) (q (w 0x1a244a74c9f82c6 0x18ec45c87011bca 0x5cc3498afb121a 0x327c495816312a6) (w 0xa2c1468314993f 0x37b459a89089c0f 0x37946a94e1f8276 0x58c6ec87011d3f))) (q (q (w 0x14cc2128a069d87 0x58c4a98c9f0d26 0x2fe44714c9f9d86 0xeca761c94b116a) (w 0x1c04342806103e2 0x3b1e10e8cb48767 0x5cc64f81630765 0x39c409d8ec28767)) (q (w 0x58c1d98ec38e02 0x1840f88db08767 0x327c0b187010d0a 0xece0b983b306be) (w 0x254c4868b191255 0x3b267018c24993f 0x23ec4a0889f11a2 0x3b3634989529d97)))) (q (q (q (w 0x387e6f28e1f0db1 0x3b3e724813b1c11 0x327a1d9c1630766 0x3b345034c9f9b52) (w 0x58c3808c9e9b53 0xece0b983b30c76 0x1c042128b99140d 0xece0b183b30a66)) (q (w 0x1a12054c3bd0151 0x7c40308c9f8e02 0xcf41a588889da3 0x197c55688b09da7) (w 0x252438089431732 0x3b561d98163128a 0x250c76a835f0f85 0x5cc1d989490e02))) (q (q (w 0x250c705894482e7 0x58c0b988c90e02 0x5ce1d9894911e6 0xece4528e6911a5) (w 0x2ab2344c65d0d11 0x1c944f64e0b8cba 0x3b5e00f88f29dab 0x234c76b8e691c91)) (q (w 0x372276bc01f114a 0x1bf40b94ed99cfe 0x3b6e084841a82e7 0x232a76ecaad1141) (w 0x2a7c47a4edf8cba 0x23da770c8a5117a 0x201c47d4ea59d4a 0x24ec5fc88dc9dc7)))))) (q (q (q (q (q (w 0x201c46c4bf9915e 0x227a772c7d510aa 0x38847394ce199c2 0x3ba60b986f09dcf) (w 0x24ac6d28abb1219 0x3bb64e688d09dd7 0x1bda777c2e51105 0x1c0475d4ef182e6)) (q (w 0x3bd62a989cc9de7 0x228a77bc7011c19 0xd8c37b4ef998d6 0x18143458b209df7) (w 0x17b42078afb08b2 0x2c863808dbe88b3 0x39b46dfc99b1219 0x373c4a44ebb9d76))) (q (q (w 0x3bf62b48e5a9b9f 0x3b9c4754eff9de6 0x11dc3808aa29dcf 0x3b9c62c88d3114a) (w 0x3bfc19c835506be 0xd7c77b4aa39de2 0xd8c44f4ee786aa 0x3b9c4688dd5184a)) (q (w 0x3bc455188fb1c06 0xd7c3808bf89547 0xd8c44a4ee786aa 0x231c0c6801f0eaa) (w 0x244c47883871dce 0x3bc46e78aa31282 0x3b9e728892a9547 0x385e4a08e171271)))) (q (q (q (w 0x3bc61aa835f1ce1 0x24544648eef112d 0x220c4454ef791e6 0x1ec61c787b09dff) (w 0x243c175834312fd 0x3c064478e2111ae 0x32781c7290de5 0x1ca4774400d8696)) (q (w 0x1b8c33f86b89dd3 0x22404382470dca 0x17840bc85790376 0x91e39484ed0bd2) (w 0x331c23a83fd1325 0x13b46c585e10252 0x3ba455141298e52 0x19fe0c781ba8af3))) (q (q (w 0x1b8e21284cf08d9 0x340a4c9cded1229 0x3b3a681c5ed0af2 0x362e37b835906aa) (w 0x340e2bc81731a06 0x37b6175834314fd 0x340c774c9f51289 0xd543794d038af2)) (q (w 0x15e46818dda9e0b 0x3c1e1a18c6a9a07 0x233253ec2eb14f9 0x3c1c44d8a7d1436) (w 0x5cc6c5813b11c6 0x340c29a80e30af2 0x15e46ed85791dd2 0x1be409482468af3))))) (q (q (q (q (w 0x116448641298e52 0x24ac4a487290252 0x234477886f68253 0x2a8c0b981291796) (w 0x13d44a485ed11f6 0x4a62bc891d1256 0x25240b989a11b51 0x15e40948533084a)) (q (w 0x318444741299546 0x235c44783431226 0x30ac44742479c42 0xe1c3aa88c688b3) (w 0xd0c4434579831a 0xd8c37c4a7d8676 0x280e72f8a029547 0x3bf447885791129))) (q (q (w 0x244c634888e8af3 0x243a630c57911d6 0x103c4744b5796ae 0x362e32e8a569a07) (w 0x2afa6e4c3c31b91 0x362c4824ddb8786 0x397e49c89451286 0x2232774cc2b1119)) (q (w 0x393c48188bf184a 0x4a637e81289de3 0xfa277ec0a50549 0xa9c3094f0985a6) (w 0x6a42e646978d2e 0x24c04a83ec9e17 0x5f628b817c9e1b 0x1462243c495090d)))) (q (q (q (w 0xd4c2bf44958b02 0x32ce1728cb28aff 0x1dba66ac01319a9 0x4c3f7476f85ea) (w 0xdb621c836c8fdf 0x11a24cc0970931 0xd746c340478692 0x3c3e2e480769b0f)) (q (w 0x361276dc0151db5 0x7944cc4f118d1e 0x32c2874f138ce2 0x2efc78987451826) (w 0x32c2b5850e9e2b 0x246c72889289e2f 0x251c2f6812911f2 0x1c247364f198252))) (q (q (w 0x1c2471a89cc9e37 0x3c6e3808f1a9c6b 0x20cc4424c6798ce 0x3c761c082e50eaa) (w 0x319c78d86fd1dcd 0x3b9e37e88fa98cf 0x1ce2633cf1b18ce 0xcec429830103ba)) (q (w 0x4c00887b88e73 0x1a346c547b9801e 0x3c7e284830090a7 0x17140ce819309b9) (w 0x1376024863b175a 0x23ca2e2cdd911f5 0x3c8648a89231ca2 0x17b44798a031291)))))))) (q (q (q (q (q (q (q (w 0x1ec2501cc670dfa 0x27341e18d530942 0x21843f0891d0702 0x13b450b47b185ca) (w 0x1cda50bc7290c6a 0xdcc1828747038e 0x13ec27c8509071e 0xe042b885730dda)) (q (w 0x20a449589cd0786 0x1ec472888650fca 0x280c17285c90a7a 0x196c4b744f98dfa) (w 0x23ec6ec88fb142e 0x1f9655d88e889f7 0x1d6c47586fd09f6 0x16e42cc84f911da))) (q (q (w 0x3c8478c8a030b6e 0x1d2c3c5815889f3 0x15c42b9838f0d66 0xa6470c89cd1aa6) (w 0x1fc443887b31292 0x172429e87b10bda 0x1bf437485b70b72 0xe3c2f688f2871f)) (q (w 0xe3e78c8a0309f2 0x13d44a385ed1795 0xe3c47c891b1252 0x13ee37e8ef289f3) (w 0x231c46885691dd9 0x21c66f589cc8f63 0x280e71a84f514d2 0x280c4958ce111cd)))) (q (q (q (w 0x280e5018eea98cf 0x1bb41758ee511b9 0x137475f8e3509ea 0x1aec2cc8c671406) (w 0x38c3b48e3499c3 0x217c4a04769939e 0x33844e780e30ed2 0x2e4459d85990f62)) (q (w 0x3b0a3b4c1290dfa 0x16646338a0309ba 0x13ec37e87690252 0xa44e744dd89f2) (w 0x217e466893d0f63 0x30bc0718c870669 0x2e4459d8359118e 0x13d42cc85289407))) (q (q (w 0x217c50189cf01c6 0x1da40948b911676 0x280e37e872c90bf 0x1da442f801f13da) (w 0x249c6438cb490bf 0x2cec26e885f1186 0x13e427d87691722 0x1bf477144dd8252)) (q (w 0x23c442c87d90d76 0x184a3b4c8ed11d6 0x149c21c8437130a 0x1da447b8693185e) (w 0x3714094859911a6 0x23ac47888590fb2 0x2cec3d8476991da 0x23b447588f11722))))) (q (q (q (q (w 0x13e426e88bd0ed2 0x29a446f44dd8252 0x2cec61780e3139e 0x23cc46484f51722) (w 0x137449c89151246 0x13762f6812909f2 0x137626e86fd1b9d 0x201a27cc7011285)) (q (w 0x21f43fe87698276 0x251c60d8929127e 0x22fa26ec4dd1236 0x196c4668a171576) (w 0x166461e8d530276 0x16e42db8c5d1192 0x1ec646181291182 0x2aec32d8a1711a9))) (q (q (w 0x29a469188e71aa6 0x266c0c2480789ea 0x1c0429d81d915e2 0x3c145e6800b0c6a) (w 0x14f4394880706aa 0x4a42db85b90b32 0x1c046de418589f6 0x19bc0224807870e)) (q (w 0x1eb41688aad0d8a 0x10dc4ee87331172 0x254c7668da90872 0x201c4008845121a) (w 0x1bb455d82f305e2 0x4a42cc85c9030a 0x6162f684fb09ea 0x354c33187011249)))) (q (q (q (w 0x1ec437e81851256 0x354c33184f8830b 0x34d20c2c1850502 0x1ca427686f900b6) (w 0x23ec6ec87e50c6a 0x166437e88f311da 0xa0609488eb0b6e 0x22f227cc34114b9)) (q (w 0x29a20c2c1850502 0x389447342818bda 0x16de31a86f689f7 0x38c429347b186b6) (w 0xcec6838d110642 0x217e31d8efa8fcb 0xf9250bc2c90d81 0x1d3c02c83cd072a))) (q (q (w 0xfc420987990f36 0x18241508a091b6e 0x19bc16883470bda 0x1d62150cadf0ce2) (w 0x6a42e844138ce2 0x6b60d685cc8f33 0x2594078c0f10e6d 0x30bc6b185f90e8e)) (q (w 0x3c4c5468f151e2e 0x13d429384370872 0x10dc5304af18b46 0x136c61486c494c3) (w 0xf1416483ea9837 0x30f634488a88593 0x1cda633c919122e 0xbb467f4c8785de)))))) (q (q (q (q (q (w 0x3386376850d05de 0xcca26ec70509b9 0xcca67fc03b007a 0x1edc4444d3590ce) (w 0x221a3dbc8bb11ba 0x19744714deb85c6 0xcec52a4e2591c2 0x38c676f88cc94ab)) (q (w 0x38d619d83411141 0x39464a28e0b1161 0x2262543c3d3150d 0x24ec4a589071522) (w 0x3b0e72889429d7f 0x397a76fcb99140e 0x2d5270fce1f1732 0x2a7c45c4b5586b2))) (q (q (w 0x397e4a788d112a6 0x3b8e4648c2511e5 0x35826e5ce191b95 0x219c4e74ee590c6) (w 0xd6c76d80e09dd7 0x2292776c57f0206 0x3bac4d24ef38fb6 0x3c161e687589dd7)) (q (w 0x2d5470fc7011c3d 0x387a5aac6fd0e5a 0x119c37c4e1f8dfa 0x40c1ad8eed0a6e) (w 0x3bb47678ef69ddb 0x2d5470f89ed1baa 0x1c1426e86fd0e5a 0x3b3e77888e896ab)))) (q (q (q (w 0x3bb6447834311ad 0x223c4608c2511d5 0xe043aa4ef19d6e 0x23c44898895118e) (w 0x38c53587b69def 0x372c50484250a6e 0x3bdc07d8ae71de2 0x2774573885f1db2)) (q (w 0x1c1426e8e1f0c76 0x11dc46940fb96aa 0x280c50e47b7914a 0x3ec5aa87051dae) (w 0x24e470c8d9e9407 0x11cc25584f29b3f 0x1bf473844f388ea 0x1c147528d9f0276))) (q (q (w 0x3ee07d8b551406 0x8a2501ca3f1175 0x1c42114c70d0cc6 0xe5c19d86ed1e3e) (w 0x198c4654b5585c6 0x387e75a89049b97 0x1b9436d82b305b5 0x223c1a488c09d6b)) (q (w 0x3bec765857918c2 0x39b46ea45798c6e 0x3ec38086fd0af2 0x7c3ad45798e0a) (w 0x318631b8efa8eb7 0x76437b86351d75 0x1c04594857f0a76 0x137438283550f8e))))) (q (q (q (q (w 0x137607d85790dfa 0x3aee07d87c70af1 0x22ba76bc1b11ccd 0x3b6647888dd103e) (w 0x3b642b48ed71be5 0x3bb47394df39d82 0x37ce6f98eb79d6e 0x145276bca1b1b9e)) (q (w 0x399c20781a31b12 0x3b0476c8eb30ad2 0x5346e78df306c2 0x3aec76b8635009e) (w 0x3ec2bc86fd09ba 0x3ee38281290b32 0x137616b820f04a5 0x40c1ad8d350711))) (q (q (w 0x20e443a87508af3 0x3ab448a47518fea 0x232458788d09a6b 0x2fce1718bf2961f) (w 0x226a6c4c4fb11bd 0x248a6e7c8970276 0x377c46c4de79bce 0x270443383309bbf)) (q (w 0x18fc3784df386b2 0x17144794e6799ce 0x1c141c781848b8b 0xa34372418581f6) (w 0x3ab63318e8a871f 0x22e471a82e312f9 0x3ace4a488e711a2 0x254c45c8689129d)))) (q (q (q (w 0x3b5e2fa86529d77 0x3bb609d84771169 0x4a26e7cdcf113d 0x3ec0c285b50e0a) (w 0x1ca431b8aa281f7 0x61655c8df28253 0x1892551ceaf1209 0x18926f9c44d007a)) (q (w 0x187a265c6210996 0x37ca262c4c7098a 0x37ce318844d131a 0x29663128a590c3d) (w 0x1892757c68f122d 0x1ada778c6310422 0x3c56312861f057a 0xf601e803f0c49))) (q (q (w 0x1ada78bc68f12ad 0x26243104f19857e 0x194278fca5910ce 0xee2790c5ef0d1e) (w 0x1a3c48343b980d2 0x8fc37b4f239212 0x112c2994f2588ea 0x3abe75789189e4f)) (q (w 0x226c45a800d1211 0xad415c86209e53 0xacc15786208573 0x1324266861e9e57) (w 0x3cbe08c88d09e5b 0x42798c3c911cd 0x37dc0de4f339466 0x3cd61b088369bef))))))) (q (q (q (q (q (q (w 0x3cde47e8a91111d 0x2d2a4f3c9e71075 0xd6460886251312 0x23ea4c4c6310426) (w 0x23dc45288f51b0a 0x234c6ac888a9e73 0x138c7924f3b917a 0x1bc2792c4cb0882)) (q (w 0x297c5a54f3d8e4a 0x296279fc21306b2 0x1ac45424f41889a 0x3d0e31d86f0950b) (w 0x22521d1c35f0745 0x3d1646e88f11bda 0x18437b4f479242 0xd84149836112b6))) (q (q (w 0x147a149cd3701b2 0x17b471c40d381a6 0x5d40bc851c9e93 0xe5c5f94f4b837a) (w 0x3d361a3888497e7 0xf92151c2a309e5 0x84c6b04f4f8702 0x3d4e0d783e69ea3)) (q (w 0x1a127aac2110c45 0x25527abc0610dfa 0x23727acc94d0cc6 0x29b447a4f5b9666) (w 0x3d7e37583749ebb 0x24827b0cafb11d9 0x3d844744f6395f6 0x127424b85ca9ec3)))) (q (q (q (w 0x9e44c88486892f 0x6c41a1801c9323 0x254c5cd8948803b 0xed44674f65929e) (w 0x3d9e5038948876b 0x24827b4c3491965 0x22ba54cc9131532 0x3dae49d88c7153e)) (q (w 0x23c27aac6331ea9 0x27546424f5b9eb6 0x91c48e49d5863e 0x21c4473424791d6) (w 0x2a163188a8490e3 0x1d127b6c5ef0dd9 0x324c4744f6f8706 0x3dce207890a9ee3))) (q (q (w 0x22327bac20d0995 0x3cc6204f778362 0x1b027bcc74f0e5e 0x2c1a330c2cf0cc2) (w 0x3cc0664b0782ca 0x1d7c517832112fe 0x3334205873d0e8e 0x33360b084f5177e)) (q (w 0x1cdc7bc80f31961 0x2432658c7470e86 0x30944474f799b16 0x86a7bdc9131182) (w 0x3b6449c41d583aa 0x3b667308dcc8437 0x2a6a710ce211ef5 0x3bfc45e4f7d8c62))))) (q (q (q (q (w 0x3dfe1c388bc9dff 0xfaa3dec7bd063d 0x192e16881fb0c96 0x33c224cc4991639) (w 0x443dd46738ce6 0x1d1a3ddc013001e 0x2272334c6690cd6 0x28ec486466b8686)) (q (w 0x18bc6f28e991477 0x3dcc48d4cf1923a 0x79c3bc87ae9ee7 0x10422f4779808a) (w 0x1b1425c864a9f03 0x7d4311464b82ca 0x3e163938d269f07 0x3e1e46982551175))) (q (q (w 0x149a7c4c39717f5 0x1e427f85a10866 0x81c3be87810e66 0xd84692813480f3) (w 0x2f842ba443381b6 0xbe41cf86ed0e8e 0x17bc5208a6d1aa2 0xe7e55481dd0d6a)) (q (w 0xefe16283bf191d 0x16865a5821314bd 0x1ad60f5820b04a1 0x1df627b84f5123d) (w 0x6aa3c0c13b1265 0x6ae1f283e7058a 0x37da537ca6f0a21 0x273c0998d259cfa)))) (q (q (q (w 0x17240278c4b01c6 0x5040c54d5186aa 0x38c3a787370352 0xccc6db8a610776) (w 0x7d40fc81fd065e 0x21e45cc8d99128a 0x5062cd87f9107a 0x1d1c0a08f351aa1)) (q (w 0x21e411086450e86 0x23da0a0c3550ff2 0x354663a81f98dfe 0x13f42cd85ef0282) (w 0x19146f286650cce 0x13f42cd8d509b6f 0x50424880089aa3 0x17bc0ec81e1061e))) (q (q (w 0xd6c3e189531aa2 0x5062f78db70c0e 0x22d442f8d011b35 0x13f42cd85250282) (w 0x18c479f414186b6 0x166e20c85228923 0x36438f8d518012 0x5045ec4db79996)) (q (w 0x17243968bcc8283 0x349409a41418282 0x1bdc11b8245065e 0x8de1ad80d90742) (w 0xc02122c6310de5 0x17f43764bd9872e 0x1cbc1ca87428bfb 0x1bb465b830705d2)))))) (q (q (q (q (q (w 0x3e2e233804e9a4b 0x24dc4a085551239 0x88c3ba4f8d951e 0x2664360807f04f6) (w 0x9ee1f8843a80ff 0x1af20d6c55b0359 0x18dc37b43f18cde 0x133411f8d5a8d7b)) (q (w 0x41c3a485c3175a 0x34844d6896d016a 0x14d472685368e93 0x147c6c180b5002e) (w 0x3e3e39186f09c9b 0x163c20e4f918c6e 0x3144086851d002e 0x3e5650a85329f27))) (q (q (w 0x3e5e7c98089033a 0x3e5c653cca70a69 0xd7c1ac8f999c9a 0x1bc437a8ce70c62) (w 0x3b8c49c4f9b9e86 0x2e6434388971c32 0x7cc12581f50df6 0x107416e80190dfe)) (q (w 0x13406e806900ce 0x1c5c28e4ee38212 0x3e442e1808b1dc6 0x42c7cd86ef0e4a) (w 0x1bf43188ca71f2e 0x37428e4ee38c76 0x14cc63e80690b1e 0x329c7cb81091dc6)))) (q (q (q (w 0xf6a771c63b0c62 0x22c04e8f9d8dfe 0x3e7e1fe8a15007e 0x170c04e808b1675) (w 0x105c03086ff19fe 0x2470d4fa18962 0x1c9428e80db1f42 0x4240858f9f0a66)) (q (w 0x18ec3778631194e 0x1c7c7144e1b9f36 0x3e5c7718e1b0b1a 0x3e6c377863b194e) (w 0x1c5c28c4e1b8c62 0x386e7cd8e1b1dc7 0x3b8e0358c7d1dc5 0x19747128e8b14a9))) (q (q (w 0xf2452a4e319c62 0x3e7e45f88d51f2f 0x238a718ce3114ad 0x3e8673f88cd14aa) (w 0x3e8e4638f9711b9 0x2e647cf8fa11c62 0x14dc718c0e30df6 0x329a771c7251dc6)) (q (w 0x3b8c2c685191c62 0x90c19a4e318e4a 0x333c2e18ae907b2 0x329c2648b83092a) (w 0x38c40818c0512c6 0x1bbc3188e1b1b0e 0x3e6c3928f910c76 0x38c661588d29c37))))) (q (q (q (q (w 0x29ac771c8bb1112 0x1c9437f8ae71f46 0x1bdc1ac83391f36 0x38c70d8efb136e) (w 0x3e8e0ce8c509f3f 0x23ca771cee311b9 0x3b627d2c8f71412 0x1bfc5cc8fa50c22)) (q (w 0x14dc21286fb1652 0x3e6c3928f911f3e 0x3bec4db86f706b2 0x540f94f9f9c36) (w 0x3e9e034806b01ba 0x8d47d38b790839 0x14cc0ce8f92846b 0x29747714b798a6e))) (q (q (w 0x93c0fa86ff15ce 0x87c2e1808705ba 0x1074034806b01ba 0x8d45bc83fd0896) (w 0x3e4428c851d0dfa 0x1d240268339136e 0x1bdc1ac87251f3e 0x87e70d8efb1f36)) (q (w 0x87a11ac59d1539 0x35ca10fcf9b0e2e 0xb767658ae717b2 0x1c2c3a18ce90c09) (w 0x1734639845701ce 0xe6c091811d0ba2 0x6c41e483e70732 0x234444388c71176)))) (q (q (q (w 0x20543e88851117e 0x1e3433d874e823b 0x2641e683cb08af 0x222446e81b116fe) (w 0xb8c0f2881911aa 0x2667868301060e 0xb0c12781f514b9 0xf2418183eb03b2)) (q (w 0x227c47381b105c6 0x88404c83971282 0x47439686bb009a 0x1bdc19c86f1017a) (w 0x1a420e4099843e 0x2d46c180dd07fa 0x2642cc85330a6a 0x4340ce85328133))) (q (q (w 0x107400b83fd175e 0x26428e851f095e 0x3762a98e5a8133 0x47616e80bd0a3a) (w 0xb0e46e859d11b5 0x329c50a808918a1 0x22fc65988e885bb 0x1aa4575893a8e93)) (q (w 0x18840fa83248f1b 0x225449080ef0792 0x28441b0833911ba 0x2bae37887290dee) (w 0x12741f982ef12ed 0x25fc3df8a6d02d6 0x17bc38686511a56 0x1aa43c6893b0cc6))))))))) (q (q (q (q (q (q (q (q (w 0x1fb419c8aeb0d16 0x26dc457886d1062 0xd8444a89210792 0x250450888dd0dee) (w 0x5ae37887290ff6 0x23aa1f9c5bd0a69 0x28b224ec8ed1016 0x2ac44904a2d9e56)) (q (w 0x1df45a64aeb9122 0x3b8e2758eb4969b 0x24444988ebd1201 0x3e4e207890c9f23) (w 0x24c27cdc7f30a22 0xc927cfc9370cc6 0x239a7d4cbb109de 0x3d7447d4ba7974e))) (q (q (w 0x388e1e18e229ebb 0x238446a8ba71d79 0x1df44874fab91ae 0x3e7c7c8477d969a) (w 0x34ce69988e6969b 0x29a2405c80b048d 0x168c70288230bde 0x202c2128c171f56)) (q (w 0x18a43fd816b1cca 0x29a447d480b9346 0x305c7d58e6d1d32 0x208e2d18527084a) (w 0x7ec39b80f50ea5 0x31ac4f585f10146 0x1bb42888f5b1a56 0xd0443688310fda)))) (q (q (q (w 0x25ac46e88f105d6 0x208c45789031226 0x202c1b08a711cca 0x3992405c9a30c52) (w 0x60c1ba482389ea 0x198c33c856f1a56 0x14046a989cd06e6 0x208c48783870682)) (q (w 0x14f46e28ddf0dd6 0x244a0c1c72b0efa 0x1bf40c1892109ea 0x60e71181a70efa) (w 0x168c7028aaf10e1 0x3cd47a341a79cca 0x14064d181831016 0x69c4458c59113d))) (q (q (w 0x202c79a82470a02 0x22620d3c9a30306 0x2fac2f789d50d52 0x223c448889305d6) (w 0x2ed471188891116 0x208e2aa85cc8a03 0x21c60d88aaf11b6 0x29a43c186a90f79)) (q (w 0x235a3c1c8d905d6 0x2ed43c18aaf10e2 0x23b455788d28f07 0x14045da8e230f06) (w 0x248455788dc8f07 0xce428087830f7b 0x69c37e8a71176a 0x18a40c1880b1e6a))))) (q (q (q (q (w 0x2ed43de41839346 0x268c0c187050efa 0x268c7c68bb51562 0x69e0c187050dfe) (w 0x3e6c48e8a41122d 0x305c09580bd169a 0x173407184250346 0x3cd402785290a4e)) (q (w 0x3e343be862906c2 0x333428745019346 0x223c44f8b89154e 0x140440688490f92) (w 0x3e343be82f50792 0x140444447839346 0x2ed437f81a70f06 0x14060c187051346))) (q (q (w 0x224479a8aab11fd 0x3e343be8501121e 0x60c38286ff1346 0x25ac5534501834e) (w 0x248444a89131e6a 0x1bfc7c681a70a02 0x60e4d181830e0a 0x23c433187031275)) (q (w 0x14320d3c9cd0e1a 0x69a280c91312d6 0x1e0e4d189411f1a 0x117c03284b912e5) (w 0x240c4b5804308ba 0xf440fa81fb133e 0xd0c43688311eb6 0x237447882eb112a)))) (q (q (q (w 0x1e0c38281a70ae2 0x1aec45789131282 0x18a44d181831436 0x3e4c2688be280cb) (w 0x7ec4cf8965121a 0x2ccc1e88c2703ea 0xd0c69582eb0dda 0x239c48e88fb1d32)) (q (w 0x2004422889f1172 0x1c143808e6d1102 0x18a44d181831436 0x6c44f9418380ca) (w 0x1e0e44f893709a3 0x1d0c41685931159 0x9fc2ce85a50b4e 0x174c62383eb0936))) (q (q (w 0x27146b2870d0b9a 0x244213fc3c90362 0x164e0d8827f13e6 0x6c42c982c30b99) (w 0x286c5c489a31f1a 0x1c0c44c45938c52 0x2d6c4e686631116 0x18a450d85931126)) (q (w 0x3e343c189a31f1a 0x286c4d180650306 0x7ec62740658c52 0x34ac1e88be3184e) (w 0xbac207850d1762 0x21a447788ad1202 0x134441687e911b6 0x1fec03241839c46)))))) (q (q (q (q (q (w 0x174e1758b848b27 0x36c2908dd10f95 0x1c8434187ff0d02 0x198c72947bd8e46) (w 0x2d8c52347c98e1e 0xb6c3c686de8f97 0x1f4c20e806b0956 0x101459c8d211466)) (q (w 0x28c428e851901aa 0x268c3fd894102d6 0x5ae41583610c52 0x2b323c6c7051261) (w 0x2e722e0c7050b82 0x1aa42e08f9f172a 0x12ac79982db0dbe 0x129c20e89df00d6))) (q (q (w 0x2ce46908a330fa6 0x146406a80db080a 0x268c3fd8a310a3a 0x156441583610c52) (w 0x17062a9859302d6 0x2ddc04087051be9 0x7469947d39c02 0x198c762401d8f92)) (q (w 0xe1c445480b924a 0x1c1440587c9003a 0x1fec28e80bd0e02 0x170441583611346) (w 0x762a9859302d6 0x236c48f87cb1125 0x15642e0801d176a 0x5ac41583611346)))) (q (q (q (w 0xc9200ec5530b26 0x3bc1f58121044e 0x89e0d883c91256 0x17066908a291219) (w 0x89c28e80bd01aa 0x227c45c88e70362 0xce41b0816b003a 0x154c2c987fb1056)) (q (w 0x5ae2d187ca803b 0x36943e5422791da 0x18a44db801c8f93 0x20ec05a89e6803b) (w 0x18a4508801c816b 0x227c3e488e6803b 0x1fee52f832e8f93 0x34c455c480b842e))) (q (q (w 0x25ce558888e90e3 0x3dba4cfc59d126d 0x273447749c5870a 0x222a4eacab10b3a) (w 0x268c09389d5139a 0x27564158361003a 0x27564ea801d1641 0x16745208e9d0b99)) (q (w 0x279c7cf870c93cf 0xd844d187030e12 0x7441589d50e0a 0x69e00e89a3034e) (w 0x34dc2cac4af0b29 0x2756219829312b6 0x5760d7815d07d9 0x1bb21f6c0a719d5))))) (q (q (q (q (w 0xfb406682fb19d2 0x127c3a1873d0ebe 0x1c34286828502ce 0x1942142c4f71752) (w 0x1c8217dc4830d3e 0xfb62c38c7b1986 0xbb419281fb0ee9 0x1d0c63b83c505c6)) (q (w 0x17a40bc81ba878b 0x3e3458841798bc2 0x17a6488840f126e 0x37da34fc4db17c5) (w 0xd8457483890322 0x4c4080813493cf 0x4061b0843301b2 0x164a4f9c70311dd))) (q (q (w 0x25e252fc82b06aa 0xe5454683030be2 0xf940fb86ed0726 0x78c1e482e314ba) (w 0x29620fbc34705a2 0x24da4bcc531033a 0x24aa538cf931662 0x17023e4c5c90f92)) (q (w 0x268c4a087c90362 0x22e419c889f017a 0x170406a83648b83 0x1f2439489408b83) (w 0x115c1694b1193de 0xfac486827d16ce 0x3e5c07189ad16fe 0x2a040d881810792)))) (q (q (q (w 0x21144d089df1282 0xce444f86bb1102 0x2344171887f0442 0x239c31485c106be) (w 0x21fe0718f9688af 0x2c444d08099135a 0x18a4473835f11a2 0x16642678b9e9623)) (q (w 0x12bc20e896d15aa 0x115c0258a310a3e 0x1bdc44f85531622 0x147222bc9410f92) (w 0x3b023e4c51f095e 0x28c64a48e0d0e06 0x152a590cf2f11cd 0x1d1c0a3855708fa))) (q (q (w 0xe4c1ca876b0ea6 0x26540568be101d6 0x24dc4cf86ed1f2e 0xf2444088451002) (w 0x804101870505c6 0x227c765836b1642 0x17b447388d11282 0x1bdc31b872c8407)) (q (w 0x2c861b18ce708fb 0x2c4439642038406 0x340431883630de2 0x36c2101c2031292) (w 0x80c588c35f0f8e 0x250469f89528407 0x2d3645c889f0792 0x20ac22b85c10a39))))))) (q (q (q (q (q (q (w 0x80c5188b4d0c52 0x3e343c1420391ce 0x3e4c34f44579282 0x254c3968bd3121a) (w 0x227c48e88b900ca 0x1c1476580fb1282 0x3b2c696820308ae 0x80c22b80fb0e0a)) (q (w 0x80e1af882a80cb 0x114222bc47d0de9 0xd6c67f44518c6a 0x11f60098011001e) (w 0x18922e0c6fb0f75 0x1a7e01f88630c52 0x1e0e19b83bb1af1 0x1e0c4018f9d066d))) (q (q (w 0x218c4d28c5d0692 0x3c00880131572 0x11f43da87eb0362 0x218c1ed83368f07) (w 0x32b454047bb9572 0x316c0f187bb0dfe 0x1ca4228800b0f72 0xbc23e87b50f06)) (q (w 0xfc3c28039055a 0x31740088013001e 0x11f655c8863134a 0x34f23c1c629182d) (w 0x155428647bb89ee 0x218c31280fa9463 0x44009800f007e 0x15544d087ea969b)))) (q (q (q (w 0x203c20784f70a1a 0x21ac0098011001e 0x207c3cb4b4d969a 0x316c3dd88030dfe) (w 0x1ecc23e8d230c6e 0x2d3431480fb10d6 0x44009800f101e 0x339c53a8c5a969b)) (q (w 0x1ecc218847d1a46 0x4c59c881313de 0x1ecc2f6800f0022 0x345462e4b6393de) (w 0x348c01c8c5b0da6 0x4c5a68b3908fa 0x2a04630800f0022 0x31725a6cb630e46))) (q (q (w 0x1ca437c835f1ab2 0x11f4691816b0fd6 0x13f466f4b638c6e 0x3d2434f87b296cf) (w 0x2d343da8b6318b6 0x440098b391026 0x1a7e23e8d23001e 0x168c42f875d0f69)) (q (w 0x2ce423a8813099e 0x1ee422887eb0c6a 0x3c01f80390d3e 0x30ba5a6c0110026) (w 0xe42104b6381de 0x44009800f007e 0x108634f87b90c6a 0x200c36986ff0eb5))))) (q (q (q (q (w 0x348c67e884f0f6a 0x133c4098b4d08fa 0xfc22887eb08ea 0x1a7c3dc86350072) (w 0x4c008800f0842 0x4b40b587b48eb7 0x3c01c8ab90a2e 0x1f4a28bc0130022)) (q (w 0x1e3c7a585170e02 0x204c21084730eb6 0x1fac31a847d1a46 0xe434f87b908a2) (w 0x44009800f007e 0x4c008800f1672 0x11460088dae8843 0x108400d87cf0fb5))) (q (q (w 0x11f6008800f0026 0x114423e8df30f49 0x44007801308a6 0x11f458c87b288fb) (w 0x3c00984210036 0x11f622888130022 0x78c69280c50f69 0x316c19c835b0e86)) (q (w 0x2ac4e083330e5e 0x115465b8f130dda 0x261440489a518ba 0xdb429485ed0c26) (w 0xab40178ab910c6 0x4c210801b0f0a 0x29842d18011001e 0x1252156c4511026)))) (q (q (q (w 0x1e3c27987ef15b2 0x1b9c27a84fd101e 0x4c007803f0072 0x114440984210022) (w 0x1ee42e4860f055a 0x18bc01e403f88fa 0xf401f87b2807b 0x44009847d0f72)) (q (w 0xf43d98693001e 0x3c00984210036 0xf623e87b90022 0x1bd201fc7011ead) (w 0x1ec40942ad86be 0x1ed223ec3c908a2 0x614691847d19ce 0x1c140d987968a2f))) (q (q (w 0x4400984210a2e 0x192c293469f801e 0x16a452e87df01ea 0x11f434f886b09fa) (w 0xbc1e482e30f9e 0x1144409803d0f0a 0x4c210801b05a2 0x316c1a38011001e)) (q (w 0x342c679402f8a2e 0x32043cb83370776 0x20241a3801b05a2 0x218c28b8c5b005e) (w 0x3c00984211572 0xeec685402f8022 0xd1c68a8809066e 0x2ae44318c5b05a2)))))) (q (q (q (q (q (w 0x3c00984210036 0xbc3928a810022 0x4c223ec03d0fd6 0x291c05e87b506c6) (w 0x61469182e317e6 0xbc3928a8108fa 0x4400780391572 0x204c01e87eb0026)) (q (w 0x18c473a402f88a2 0x3c01c835f1dca 0x317421080130022 0x1f3c5564039805e) (w 0x4c210801b19aa 0xe462d8011001e 0x1ba456740398e12 0x1e920c2c1ff063e))) (q (q (w 0x1ecc3498477055a 0x3bac69184210036 0x1c9455c802f18ba 0xf43f580391006) (w 0x11460098011001e 0x3df462d86890b81 0xe4401872508a2 0xf43f5802f18ba)) (q (w 0x3c00984210036 0x13dc522400f8022 0x4e144824e8023 0x241a007c00f0af9) (w 0x3e2c29c401b8cba 0x279c3ca81030486 0x2eb4279402f9436 0x110c317896d0073)))) (q (q (q (w 0x24e45488904807b 0xc42144c897128a 0x1a24455442186aa 0x103c4464451924a) (w 0xbfc78e8e9088fb 0x117228bc2f50702 0x18122becab71352 0x237c2f686fb1c4a)) (q (w 0x22ea2e0c8d5081e 0x30dc016464b9066 0x434050899b14e6 0x10c29985370b7a) (w 0x215440c8a1d1112 0x1bc431b88a30672 0x1c9437a86fb11c2 0x18dc46988a30c96))) (q (q (w 0x1c9437885c10dfe 0x237c46a842b084a 0x192e27b8c9c8b83 0x192c46c85c107c5) (w 0x170646a88df0bda 0x1bd434fc3090f79 0x170446b858718f6 0x1bec47086f10c6a)) (q (w 0x170639286fd11b6 0x1d6e31486310365 0x40c5618193037d 0x2f520dfc049180a) (w 0x1401382ff02ce 0x36463d416783ba 0xa3e516828e8f0b 0x360a3c7cc911971))))) (q (q (q (q (w 0x1fdc3124797802e 0x1ece06d806c8f4b 0x1ed628c851d0832 0x24da3dcc3530711) (w 0x1aac00747bd8b52 0x18b465446ad8d5a 0x9bc65447cf8426 0x1b7c25287030cb2)) (q (w 0x9be354806b0cfa 0x2040428083001d 0x20e34789508103 0x21646d855511b9) (w 0x132e31084cb0d6d 0x296233ec59d1225 0x1a3c44c47d39e5a 0x36c2c4851c8fd7))) (q (q (w 0x1fde0c785e28fdf 0x200e00785bd0a6a 0x202629b89790a65 0x1ac13383a506f9) (w 0x10744b0808084cf 0x14cc2dd8808874b 0x2e94310480f8892 0x1ac41604813842a)) (q (w 0x856007821504da 0xb064aa89cd11f1 0x11b621f841508d9 0x4e0f480131c55) (w 0x19620f4c5f71805 0x3b1a200c7010802 0xd5420d80870336 0x20ec0f683b68bef)))) (q (q (q (w 0x274a427c1970622 0x224a431c13b1b2e 0x2422435c8c5148a 0x2a744824961965a) (w 0xbf42894985928a 0x241217ec6ed1336 0x26a6484890d0276 0x144c0ec80bd053d)) (q (w 0x103c17e8b0f0c12 0xfc43988774853f 0x19bc215829f0ac2 0x18247b381c90ce2) (w 0x1a4c2f686ed0c0a 0x2204422889f1292 0x88435d87251002 0xa7e68084f7081e))) (q (q (w 0x2824174842b0e6d 0x158443687750e8e 0x19bc59681c90aaa 0x103c4cd86050ce2) (w 0x13dc37689bd1a52 0x8120e4c2210bda 0x1dd417182f70d2e 0x19c403f42f7839a)) (q (w 0xbe417b407f9e26 0x335c3bf86090eea 0x15742b0807f0e8e 0x9d217bc1cd0bda) (w 0x1974744898f1472 0x1cdc3c387a70912 0x151c64a80af097a 0x1bb469481cd1942)))))))) (q (q (q (q (q (q (q (w 0x13dc50286931412 0x17b42058411004a 0x35c0bf851c85f3 0xbf61cb8cd882ff) (w 0x102639984090e89 0x157c244c9d71265 0x2d9c49346978e22 0x182a398c89b11c6)) (q (w 0x1d1466b8965078a 0x1efc37482ed05de 0x31043e08d650ce6 0xf161a1866d12fe) (w 0x182e34a8d9d0d7d 0xcda339c6331a99 0x2f3234ac191031e 0x282c01747338e4a))) (q (q (w 0xbe1ad83890f2a 0x1d063a3874119ad 0xc1c174839519ad 0x9e6718303004e) (w 0x48409180a301a1 0x1bd431a872c81a3 0xd442d047758dee 0x2c9c2a847a78c5a)) (q (w 0x18c477d49c18a32 0x235c19484f893af 0xe429943299152 0x282e2d188c28073) (w 0x29e2516c3c3191d 0x2242784a798b0e 0x2a0659d83db0bc6 0x2ae665a8cfb1349)))) (q (q (q (w 0x22c223ec47d111d 0x198c4594ac38276 0x2ce600f88a4959f 0x25925a6cd8d18f9) (w 0x13344044b77938a 0x2e76317844312da 0x2e7e49185a9125d 0xea5d2cb290dd9)) (q (w 0x10947c1403b820a 0x2ee05d8080975b 0x222a5eac3c311dd 0x13dc4604c0394d2) (w 0x13dc5184c27918a 0x22a441988ea9463 0xf3c4974c419182 0x22b444988ef11b6))) (q (q (w 0x13dc1758ba4988f 0x313c51888f0989f 0x23742aa818298b3 0x313c6818c588307) (w 0x313c0c18888989f 0x230a0c1ca5f188e 0x23b44908891184a 0x20cc4534c4f9c46)) (q (w 0x23b262cc8bf11d2 0x13f468b4be797ce 0x17b453a88ad1142 0x3e3c31b86fd0862) (w 0x228c41988d298b7 0x18dc62d8c5d9176 0x18dc36a86ff1f1e 0x2f9c37f8f8f0c52))))) (q (q (q (q (w 0x53437f8f8f0c6e 0x18d431486370dfe 0x1bfc45e4c5b9f1e 0x18dc45088bb103e) (w 0x2c0c29b4c779f1e 0x25f407186fb1166 0x3e3c31b83c914aa 0x18dc56d8c5b05c6)) (q (w 0x1bfc62e4b039f1e 0x31dc7c786371606 0x1bfc41988f29607 0x18a458188c91162) (w 0x236a581cf8f0c6e 0x24ba62dc8d909fa 0x240445688db1c72 0x23b262ec6e709fa))) (q (q (w 0x23644558923103e 0x674628851e98ef 0x2de6299853716f2 0x25f4647c3e31165) (w 0x31ea648ce230dd6 0x3e3c31a85870d3e 0x2ff433d89588d3f 0xb141c283d10cf7)) (q (w 0x6c451683e71792 0x24e444b89430b3a 0x24bc48288b111e6 0xb1671186eb1922) (w 0xb1446f83e311c1 0xce45bc84250d3e 0x31dc7cc86fb0dea 0x18dc37f86fd18ba)))) (q (q (q (w 0x1c8c7c786350c52 0x1c8c50e8b02858b 0x27c2162c2c518bb 0x78c60349f181da) (w 0x231441988ee9923 0x18dc5f384fd115a 0x27b437f86fd1f1e 0x301a661c723058a)) (q (w 0x1b9c00f88bd15c6 0x1bfc37a83390dd6 0x1c8c7c7863713da 0x30046524ccd858a) (w 0xfb62c38c7b07da 0x329c084810b199a 0x18a466189ed1c9a 0xb145e68f8f0c6a))) (q (q (w 0x13dc44942c58e46 0x13dc4544ca5911e 0x13dc47e4cc3915a 0x13dc48a4ccd9202) (w 0x19f44884cd5925e 0x1bfc28b88ea8cfb 0x2f34652834b0dd6 0x1bf41628cc30e46)) (q (w 0x78c4cd8f8f0c6e 0x333431b8cc30dce 0x1bf41628f8f0c6a 0xd2c4f68c268697) (w 0xd2e37e82c50e46 0x335431b86eb0651 0x3e3c31486fd058a 0x7fc27c43298696)))))) (q (q (q (q (q (w 0xca427b88db09f3 0xb146618cd50696 0x3e3c31486370dd6 0xb8c27c42c58dfa) (w 0x20cc37f888a8653 0x17ec6b8434b801a 0x10c2078511186e 0x1bec4658a73069a)) (q (w 0xb14618881510a2 0x2c0c5e6834b110e 0x3304442434b8e46 0x2f34207834b1142) (w 0xb1431b87231606 0x3444b434b9f1e 0x18dc1a588c91162 0x2c0c5e68f8f0c52))) (q (q (w 0x1c8c50e434b8e46 0x60a28bc34b09f3 0x18d431b8b890df6 0x1bf428385171f1e) (w 0x34ba0c1c34b0dfe 0xbac4cb43cf879e 0x23ca1e7c3cf114a 0x222a1e7c3cf14d2)) (q (w 0xf3c44b8885191a 0x170437d86f50672 0x1c8c7118bd10306 0xb147c786290c6e) (w 0x60e28b834b0dfe 0x14ec0ec86fb1b75 0x18dc28b818306aa 0xd2c2078f8f0c52)))) (q (q (q (w 0x7644d841838a0e 0x141c62383550a76 0x18a44978637081e 0x13e437e86ff1f1e) (w 0x31620c1c34b0306 0x18dc39186ff143a 0xd2e7c786350306 0x31644f68c8d11a9)) (q (w 0x1c8c37f88e91c9e 0x22341a68629120a 0x18d40c188a70696 0x8720c1cf8f0c6e) (w 0xcc41978b8b002a 0xf3e19e83228697 0x60c7c786371d6d 0x29d464744f98dfe))) (q (q (w 0x18d431b8b79084a 0x18a427c86fb1652 0x29a445245179f1e 0x266e5948a748a77) (w 0x266c2188b3311d9 0x7fc5948c03068a 0x18dc28b8b290a76 0x3e3c31486fb058a)) (q (w 0x18d431b814d0dfe 0x5367c786290dfe 0xf8c63b842516f1 0x170447082c31486) (w 0x13e437d814d11aa 0x3e3c31a86290c6e 0x2c0c37f82c50dfa 0xf4463a867a829b))))) (q (q (q (q (w 0x16740d88bc9077e 0xb1437a869f1272 0x225c1a28635120a 0x1bf449786371162) (w 0x237c37f88f305d6 0x60c48a86fb1286 0x3e3c31487231606 0x241a0a6cc5d029a)) (q (w 0x20fc37d8ab91c86 0x23f45e68c5906aa 0x18a431b8723120a 0x5340c18f8f0c6a) (w 0x1c8c4f6814c89f3 0x145c64e8be68a2f 0x3e3c31b82c509f2 0x3e3c31486371cc6))) (q (q (w 0x18dc28b8bdf0a2e 0x23b228bc6fd1f1e 0x145c47788f3193a 0x1bf47c7862909f2) (w 0x28b2162c6ff058a 0x232c4638a4f0446 0x18246f081e3110e 0x1bec1f68b291672)) (q (w 0x101465381090216 0x18a431b8c411c9a 0x2f340c18f8f0c6a 0x1bfc391814d058a) (w 0x18a431b86ff0daa 0x53439189ed1f1e 0x60e2418d38829b 0x23ac4458a931179)))) (q (q (q (w 0x3884475422391de 0x1adc0448b0a858b 0x8344d543ed9c3a 0x253c7bc894089f3) (w 0x247228bce5712a6 0x5e229dc89f148a 0x170622784bf0112 0x19ee468800d1171)) (q (w 0x1a7e1a4834d1141 0x1c8e34f8f4d110d 0x19ee48e867b1219 0x232c41fc6891199) (w 0x2a4e394863e9337 0x28fa33dc67b113d 0xf241f24b03951e 0x30ec1e481849617))) (q (q (w 0x238a0c2c60f1142 0x2ce60a6893d0e66 0xec25bcc3630489 0xc360bd8291061a) (w 0x25721d8c4490c3d 0x3dc447b495d86be 0x23da5c5c8f511d6 0x1a244534bc99cee)) (q (w 0x2494605892697a3 0x23da5efc8ff1242 0x324c7674be79b92 0x302e3878da49807) (w 0x38146de8e991441 0x2a6a510cde51816 0x3ea605c6310e5a 0x3cec4764c319a5a))))))) (q (q (q (q (w 0x2d1c7118a371aa6 0x3ec0408705021e 0x4341ac82529883 0x31044d589e9009a) (w 0x3ec040820d0c62 0x2f9c60186c8821b 0x1b6479f82c50a2e 0x18843458c310e0a)) (q (w 0x1bf407d8631041a 0x3b2c1c38efe858b 0x2d1c5108ae7048e 0x4341628443021e) (w 0x1adc1598f19010e 0x3dd4106898d0c42 0x30c431887050102 0x43607d86fd1bca))) (q (q (w 0x3bc4312821307d9 0x643188d7b0762 0x22404386b68033 0x3ec31889891402) (w 0x36f44b78f7e848f 0x1bf46f28e23146e 0x6412387051862 0x3b2a00cc0fb021a)) (q (w 0x1bf4382810d9cda 0x24747c9805c848f 0x123c56685530e1a 0x93c0f9806b00ce) (w 0x41c00782111e56 0x25b44f48f27009a 0x18c438282470b6a 0x1bf46f28c3101f6)))) (q (q (w 0x6600c8017002a 0x379474c8a3b1239 0x27447b488ec80bb 0xd243a440678192) (w 0x41c2078066820f 0x354c44540678192 0x7ce6a988ea820f 0x2c140f98067020d)) (q (w 0x3794618870500ba 0x227a02ec0190dfa 0x220c5824067820e 0x3a6454b410795ce) (w 0x91c08381f2848f 0x1743398de500ce 0x3ec38286fd0032 0x199862)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,188421),(3,15089733908562725355524),(4,139101912670389),(5,1153058409979240617),(6,382846104058011673),(7,13825851550),(8,414381199201837081),(9,8560068465856640999560),(12,75264487762128770266636440),(13,1053952271551668296),(14,1121528813870030941),(15,123157383282747),(19,1724175668962730360130656872218628),(20,83019638169685),(21,1085498367583641769),(22,188186834760201105790816354310),(23,75263897380731874753028249),(28,72544109475052479235801224),(29,873798943896756375),(30,75264487748620720365183112),(31,131957033492677),(34,12396644407632502292552),(35,1967604203123510833862484647002116),(37,11275534473),(38,13423018121),(39,13423149193),(44,15089778950057228369924),(45,136901614280841),(47,878300893853974677),(48,129758010237125),(49,563003285574426692),(50,9298280532614346637436),(54,13691617436),(59,123156577083445),(60,1137470049139714648391864940006532841111339012),(61,391847256133115929),(62,1040432681274646551),(63,2292184663153925504425847890771972),(64,13020446866),(65,136355548881003),(66,8265123229802445840438),(70,16107577515),(71,7822248249101296885912),(76,41376927442495678953537795379854385304),(77,954862087989067925),(78,855785096552456355),(79,2515206976177037316018260806860804),(84,2089281327771703560158649436471300),(90,64079857656638373778096279),(91,70428415481231484552388761),(92,106663500800151),(93,873787398487720084),(102,10182836931263069331474),(103,10182981046451145187346),(104,683368291194011359987143745544),(105,117111142949011),(110,121508518592637),(111,127006881996971),(112,64079857652126527008161928),(120,982950687764291913615419686916),(123,10256632915856673923090),(124,10256777031044749778962),(125,136904634491092),(128,75263897380746718025556104),(134,76170960720871011323904152),(135,963857191877664914),(136,963870386419851410),(140,3691421734),(142,5111721881639983700226384067534904),(147,1008908579501768796),(148,1121528813467279513),(157,8389533799),(159,1393950398656808399067026775367510177429372932),(160,5050914257843157575931106899484759),(166,16980582641),(168,8855491124149441855600),(172,1342132618984276011),(174,436879953401978907),(176,391859900986621981),(177,76171219015830337924849850),(178,34088618950685),(179,13958435557536798704387263746931818500),(181,53332152868889),(182,27808651428806301539606548),(183,10805797016),(185,1049465171914481850),(188,9445746397715199410328),(190,995405482033348757),(191,117110673219737),(193,17780270328602092265278209970992627716),(194,72542190761405651926573108),(195,72544183262020521629155434),(198,1008908583192756275),(203,824258248618221716),(211,1121528813870030973),(213,869832518884972318384687090490374396116516868),(214,436900847008587801),(217,131952670105653),(221,88521290514584),(222,123156108132508),(223,67707778903695621344272537),(224,123156108116120),(228,67706081406879536461291593),(234,819750801170038951),(239,29140413947945),(243,10773132750418941878306),(244,56630956286002),(248,123709756711108),(251,2292122759804325955214099691388932),(252,139104327958586),(257,1121528813870031017),(258,10846928735012546469922),(259,10847144907794660253730),(260,727939572774482331711354249224),(266,71032915225967506482290846),(269,8486511182489721307232),(270,1035923583082487970),(271,1139547609352544425),(273,65894279426253039810125882),(275,7896044186408585715737),(276,128654941069404),(280,279256166205440019),(281,139104327958618),(282,508960090381574217),(283,75263897371723026096529561),(290,1153058409308160169),(298,68726724976693),(305,1342104577746755623),(307,7010605020657361379482),(309,7600900822769125843102),(310,1058459173606678686),(311,8892389116999288594608),(314,1342104578082299938),(315,680077632351952946),(316,1459212463790161989),(317,12027664488512367419461),(319,4421981279231774985878226969485337),(320,56630352240695),(322,2535529008929885763787269200723972),(323,671067134360961065),(324,72544035688067934771265630),(327,77380144857964065351925928),(329,1121516718034165913),(330,1135028614817333413),(333,8486457099156984594506),(334,62129655570479),(335,349851649980091319784667272969057341087768),(336,153824745423487547484224522447169618231300),(337,4868352778576129051264676372455560),(338,737844302162181460226912567322),(339,32989107314727),(342,140754199945385),(347,9445818463005819003055),(348,127558852403371),(352,138555109621852),(353,1008926175513010230),(355,62127776063529),(356,508937547909816352),(357,562984042040238121),(361,11216124826914795126824),(365,97318457409704),(366,569517405213673166895515369621),(367,131953275027624),(368,131953275011240),(379,10323081994847210336873694343757227993800720302084),(380,34155954856781406968389701),(381,3984978661712818036815),(382,4612068855185597038617),(390,103916332425365),(395,6936804533563641110676),(404,56628540252201),(421,4665506394781947418004091710013592),(438,56630687973455),(444,64079267230193384946303036),(452,968378385838825625),(453,810733705035440277),(455,77380144848956864553525421),(456,563003283695018009),(462,8389042221),(463,309517352129172953714269405188),(464,959366237774971033),(465,1121499123700572329),(466,7859231819688435949730),(469,139101912670395),(473,6863008542918695510074),(474,136351657132089),(476,138552223965364),(479,436881602602410009),(482,1393950396995090872549645169438861080364367876),(487,2029380566378843783190),(488,252231819058208793),(491,12819316918),(492,14429970591),(496,101167350997015),(497,7181492294),(504,14315182367881767813124),(505,123709487833238),(508,1053941280126369860),(511,8265096218101628436561),(512,8781713157804114108586),(516,7971157823259966379557825250639876),(518,6936804533558607257673),(521,2292182185460642676182743250944004),(525,8486331036854419472534),(526,112163609419970),(527,70730646913600100204658774),(528,1121499673590669460),(529,116561924391109),(532,51682885574723),(537,9187437914944326279304),(541,12027664488512367419458),(542,12027736546106405347394),(550,963883583378350274),(551,1035941177416278210),(552,1053959971824083030),(554,62129789739085),(555,1135044010328916137),(556,7822104087728161775669),(564,77379849651506592546889925),(566,8560329698827103183043),(567,32989040255001),(568,563012079788154921),(571,60480052191273),(573,6198790603742216781847),(574,954873082366435352),(579,1486237360290619461),(580,1080983765725691964),(581,1058459725174702275),(582,2285845),(584,136904701305001),(586,139102919499972),(587,53332622811205),(588,309519165960678290370242879492),(590,7896161328929782153274),(593,436881603206488095),(595,13624737989),(598,77380107905923623541080224),(605,37783101259502969465995268),(610,127558852665547),(613,8855491125252241866918),(616,53332488708121),(619,68726054035529),(622,72846340749794557503545480),(623,12396716465226540220488),(624,53881774465043),(628,72846488485888830205403332),(631,7896044216645155479575),(632,1080978823360118984),(633,72544109475047531433476232),(636,1040449724912836771),(637,1135039059707355190),(640,8265096218100487651410),(645,3615944675205281366052),(661,391858252256043033),(669,76170148739824210112299061),(698,1947341606001797778061369811271684),(700,9187446935889221238937),(702,574473997863792153206343409672),(703,986406528176529561),(705,824258248953856148),(709,139103322218668),(710,139103053717676),(712,9298240005715124355140),(713,75264524642102268499763368),(714,9298167940976811221148),(715,508960090381426713),(717,990909029768831124),(720,1044962119492493481),(731,136905372541112),(735,6973698017312745242760),(736,633894821650777284176990716056),(738,1135039062929260602),(745,481935193612443703),(749,136351522463805),(750,77681785949476976015360136),(756,76170591758967934468964425),(763,75264118597542821405933727),(764,60480052076579),(765,3800358079344857653273),(766,58829375422499),(773,508966138433781839),(779,58830784872486),(798,9298122893429356421191),(801,57732997076640522871013512),(805,463920795237392457),(807,279253966779727917),(816,62129789820973),(820,119688268318817900818464772),(821,136349642858551),(829,76170148956027783652507772),(830,1008926177526276180),(831,88521156264087),(834,138554573168874),(835,7382818854),(836,7584178217),(842,100616455331999),(843,1080983765725651004),(847,98967321255961),(854,132507192058014),(857,562984042241630250),(858,70124486763725866201800840),(862,136905372401833),(873,616558824954601489610138919048),(874,1035930180957569126),(875,8892380105951139299488),(881,1044945627622547527),(906,68726725247029),(909,4169428084752130941001),(913,98967322034233),(917,1135024768069632083),(919,14351864145614343290884),(920,8855401025766601654363),(921,1139547610023387289),(922,1769969080590188548),(923,14647012050793696116740),(924,114345842633481314923178852187587846651908),(925,14942159955973048942596),(926,14794631044877875544068),(927,94569275646117),(928,631451774330938548614813922127500289810216061792625410052),(929,14315015698961427202052),(930,14499483139698522718212),(931,14610163604140780027908),(933,14942204997467551956996),(934,3186967),(935,14351918195407746891782),(936,579387977797812130688010534940),(937,14610172612439680614406),(938,382838957232504857),(939,3186987),(940,2292152470062705267505270049783812),(941,1121524415822520373),(942,53332622835737),(944,3350805),(945,3219749),(947,810737553594581141),(948,37782732329133344192331780),(951,131945355190313),(952,328801260268757017),(953,3219755),(954,1135044010329055416),(956,15952379017738504635807383276040265762),(957,3219787),(958,119861130461267),(959,3252519),(960,1080983765725798490),(961,1121528814138876102),(962,1139534415078531225),(964,8855473100950074122326),(966,128655410675802),(967,9445746396615687733397),(970,968374537346662553),(971,959374485857140888),(972,53332622835743),(974,3187015),(976,30830375736082308503060484),(977,68726054101069),(978,70126220825157360784171058),(979,1085494516071702697),(980,17613853160288775911932482322849480708),(984,1121528811856781465),(985,959378882964062357),(986,990909029500231852),(987,6863008542918494183482),(988,968378385771700377),(989,68725584339017),(990,1135026961187070039),(991,1024045),(992,47834258989081),(993,101167217483883),(994,53332488675408),(995,136905372377257),(996,14295867540),(997,51682885427225),(999,1085496718316200105),(1001,1044962122109862046),(1003,1035932928931324066),(1005,508967237542551593),(1007,6107619350),(1009,4899495972),(1010,140211955365149796132934671836471697211396),(1011,3136275286093304504340),(1013,1053925883272618008),(1015,123709353795741),(1017,68725584338964),(1019,8302034753246813479063),(1021,1044962119492493478),(1023,139104396091548),(1025,8302025743298780053678),(1026,10256777031044749778965),(1027,131956093198395),(1028,1044962121573056710),(1029,1044962119492493475),(1031,1044962122244219075),(1033,1044962118888358051),(1035,1121528813870047413),(1037,68726389317673),(1039,56628808704041),(1041,436900847009046560),(1043,508939747201572905),(1045,136905372786872),(1047,32988906012713),(1049,3959857193),(1051,136904701452472),(1053,828761848514101396),(1055,1080962873796493353),(1057,495452590168531017),(1059,9187311813598091051032),(1061,683368291341603338520738627608),(1063,5111627789432175134144791531692180),(1065,508965588677959753),(1067,113262516879511),(1069,68723168157732),(1071,136902687924377),(1073,72544035579940308739874854),(1075,113262516822174),(1077,65893098681461552395755602),(1079,1116993324109840424),(1080,72846303932862655343345815),(1081,1004407182790541471),(1083,8634112170970813104212),(1085,8781695141206379913374),(1087,10133889077),(1089,562996686222671897),(1195,62129789821002),(1196,569483248557709473859642834972),(1197,117111143178393),(1198,1121495824360300692),(1199,70125113957521374682841241),(1200,8855337936884884791381),(1201,118210789040281),(1202,14462598659850004201478),(1203,1582191371073917402547305542893572),(1204,2089281327771555914135819929124868),(1205,1008922878186094661),(1206,127008492937417),(1207,8389492789),(1208,8389533749),(1209,7822104087728833134676),(1210,11073847394),(1211,1541626551262151142884897198227460),(1212,8560329704325131124887),(1213,62129588461606),(1214,3800308533151081578537),(1215,3210012722792375926809),(1216,120960573808661),(1217,8264952076524132671509),(1218,72544035579927663953559644),(1219,13221249060),(1221,68726859587658),(1223,62129789820970),(1224,3320792278522405650501),(1225,1135039062929473620),(1226,279256165937225753),(1227,53882177364018),(1228,7248601124),(1229,1080992565509390377),(1230,616566681939406775034495598651),(1231,1135026961187086431),(1232,136905372795105),(1233,136905372786913),(1234,1121496924677259414),(1235,50033483874324),(1236,1135039062929375304),(1237,1040449724912836774),(1238,127008023060630),(1239,2068998914540794743476858210353158),(1240,6912770084),(1241,56631426146377),(1242,68725987041340),(1243,136904768397481),(1244,14428987415),(1245,4612068856835065946137),(1246,843781),(1247,824258248953872534),(1248,70730351792736862601855130),(1249,1040432681274646678),(1250,14499483149046451929092),(1251,68725987041339),(1252,128651249950725),(1253,120960574922947),(1254,8389361723),(1255,1121500773102297238),(1257,6912786470),(1258,76171514123193772030501000),(1259,136904701190297),(1260,508960090515644448),(1261,122608365781166),(1262,136902688022697),(1263,1085495069049020623),(1264,562984042241630234),(1265,120960574922953),(1266,140754200436937),(1267,75263897380730225351139464),(1268,123709756727446),(1269,47834259382345),(1270,140754199961781),(1271,140754200436967),(1272,140210792108072177469972740118175998410756),(1273,129207246733370),(1274,8389533755),(1275,1040432131384615062),(1276,1071984270166909129),(1277,508946892819038233),(1278,136905372803077),(1279,136904835670021),(1280,1071984270166646953),(1281,819754096617291830),(1282,7584145446),(1283,7382818886),(1284,7584145478),(1285,963869282814124084),(1286,495452590436966473),(1287,495454789795766345),(1288,136904768413877),(1289,8389533788),(1290,1035941177416278213),(1291,62129789829167),(1292,13355589735),(1293,136904768397465),(1294,140754199945369),(1295,463924093772251209),(1297,2089303612203088261587729672962052),(1298,32989107363845),(1299,139104865747039),(1300,2693476858882863341588),(1301,2693463348083981230100),(1302,436881602669518873),(1303,119989023840512291612180484),(1304,53332421550148),(1305,1085495069048692899),(1306,70126220762173494508462216),(1307,76170222661939284124074046),(1308,17780331217934466373546237974989029380),(1310,126452226678852),(1311,8389361717),(1312,8389484636),(1313,463922444504809545),(1314,414377900465627161),(1315,47832447205401),(1316,1040435979809530006),(1317,3578997143861528305686),(1318,32439284441120),(1319,7181492262),(1320,508960089911664710),(1321,436879953871896607),(1322,34088551882774),(1323,508967238280945737),(1324,1044962120969011358),(1325,270246767524896803),(1326,30790016974886),(1327,9187564043225374564520),(1328,60480052453443),(1329,7584178244),(1330,127558852591727),(1331,30790016999462),(1332,53881573171255),(1333,30790016974870),(1334,8389484604),(1335,6789217017392416718885),(1336,9298140907827865813077),(1337,7181344845),(1338,463924642386993193),(1339,117107921231941),(1340,9335137998564702724284),(1341,1139533315634217118),(1342,98966247514167),(1343,3209999211993493815321),(1344,4868335444392526574082664338669728),(1345,47833655304200),(1346,1121525515335098537),(1347,842274297670394025),(1348,508966138030923824),(1349,1121499673590669476),(1350,508953492304863273),(1351,1008926177526521949),(1352,508960090515644441),(1353,77682671438253803947229352),(1354,1044962120432017571),(1356,8265105231896812158996),(1357,1153058409375244457),(1358,508960090515800137),(1359,62129588052009),(1360,8560226109437798056007),(1361,1053968770064572488),(1362,436899197473169488),(1363,50583374045252),(1364,8389484580),(1365,50583239802953),(1366,62129789829161),(1367,423386199232012313),(1368,53332622934041),(1369,7248601156),(1370,50583239729172),(1371,508937546970218504),(1372,75263528301732462565982354),(1373,463922444504834121),(1374,4612122900030594408473),(1375,34088820318234),(1376,60480052191267),(1377,1035920281661481000),(1378,59379332751396),(1379,270246767524986921),(1380,563003283695132697),(1381,56221766037654591100428340),(1383,1053934680170930216),(1384,53881573138485),(1385,436879402102603784),(1386,9187518998432739565704),(1387,1080966173539803194),(1388,1049465171712974946),(1389,100066832883765),(1390,9297969753449839779908),(1391,59380540547113),(1392,14294753301),(1393,837761893560393765),(1394,62129588461638),(1395,102266796671027),(1396,9187446923243293974664),(1397,8265105198911329108054),(1398,1135044011403051232),(1399,68727060914268),(1400,153825908822534603919713929170171885305860),(1401,1053965472469172319),(1402,7859141737248246145160),(1403,1004412131129745566),(1404,563012082405646409),(1405,60480052453449),(1406,508966138702209097),(1407,1071984270166646959),(1408,1071984270166532259),(1409,1008926177526521909),(1410,837768495126904884),(1411,18777313034758517697484563225004523524),(1412,563012082741190729),(1413,32989107380272),(1414,97318457401512),(1415,1135039062929211444),(1416,1135044010328891561),(1417,563012082002993225),(1418,120409342460062),(1419,14832083052),(1420,62129319895113),(1421,13221331042),(1422,62129655382057),(1423,91816133935174),(1424,1135044010328793241),(1425,270248416993779748),(1426,131954214576300),(1427,128656686538949),(1428,15705358435),(1429,968382784556253333),(1430,50583642480713),(1431,132507057873052),(1432,50583642480708),(1433,32439351566374),(1434,59380540809289),(1435,1053944575775555645),(1436,9335173981724404875318),(1437,122608365813934),(1438,968378385838825619),(1439,112712626946228),(1440,436896998114320416),(1441,508939747201581097),(1442,60480052314163),(1443,1040435979809480854),(1444,32989308706842),(1445,1040435979876753577),(1446,9445782428160882155680),(1447,136902688047273),(1448,12684599404),(1449,14430027871),(1450,563003835195777077),(1451,7896161310237211942935),(1452,121502545199136),(1453,68726725288027),(1454,1153058407294771353),(1455,1044945623596015687),(1456,1053958868621434964),(1457,436896998315450393),(1458,671069333585567794),(1459,50033617985561),(1460,14899929159),(1461,981901275388715101),(1462,68727060914229),(1463,968380583385489559),(1464,51683154124870),(1465,6107619398),(1466,68725986730013),(1467,1582216134409097342975539515801604),(1468,1153058409308037273),(1469,77380144848943669944123561),(1470,9445818463007429746864),(1471,436883252742365209),(1472,72544183289049822015209530),(1473,14295793821),(1474,58829979689010),(1475,100065759141929),(1476,100066833662009),(1477,8855491114255045312570),(1478,563012079989489709),(1479,3468397745861227175958),(1480,123160269340847),(1481,131957099831405),(1482,7248633924),(1483,68726657818665),(1484,131957100691567),(1485,508966138702258250),(1486,1121527714358681801),(1487,1035947775424774239),(1488,1053968768722395188),(1489,131407344656581),(1490,128658296160306),(1491,1135035761172521014),(1492,68725584339004),(1493,562982392772878384),(1494,1071984270165729319),(1495,968391030960472212),(1496,279255616248537126),(1497,119861129519199),(1498,123159933796447),(1499,2150128559605563465813169839144966),(1500,126458199302230),(1501,67103500542410881588691096),(1502,126458065084500),(1503,53332018872397),(1504,139102851514458),(1505,981877083783782453),(1506,139103254167648),(1507,139103254110304),(1508,72543445338206685969121378),(1509,53881573171253),(1510,140754199961753),(1511,1080990369439408224),(1512,900812292035010632),(1513,140754200355017),(1514,119859250413631),(1515,119855089795162),(1516,562980743304069140),(1517,15121510078609214046209153087049875460),(1518,139100301377588),(1519,8855491120853054718038),(1520,14647124667723489001476),(1521,360328106927792153),(1522,1135009372759720060),(1523,8855446063963777990768),(1524,16980574314),(1525,53882177380402),(1526,441402797100326965),(1527,8560329699376322068646),(1528,58830784970802),(1529,68723168157716),(1530,8855491107651666583633),(1531,62129789599785),(1532,8634085132879434408032),(1533,508940846780317737),(1534,436900847008981065),(1535,265743167897616404),(1536,88521290481813),(1538,122060220588185),(1539,7858754358953634054180),(1540,963877533245440151),(1541,76171514195261264558989481),(1542,53332421550153),(1543,72541157423977005262118936),(1544,1121527164602491046),(1545,118780540864369113610452996),(1546,436882153163653145),(1547,1085496718383702214),(1548,51682885541955),(1549,153825908700793101251322232788104696086532),(1550,1117010361909420082),(1551,123709890928812),(1552,16644915299),(1553,1040449724912951449),(1554,436883252675256345),(1555,981901279079587892),(1556,2292105426830165765949484571869188),(1557,53330273804313),(1558,1080992568462663776),(1559,53332153114646),(1560,1121516717967057065),(1561,1085498367583903945),(1562,46734143701000),(1563,382836756598431752),(1564,1080992565509873716),(1565,1080990366486618164),(1566,954855487563456596),(1567,123160000020576),(1569,563003285439995957),(1570,68723436593193),(1572,51682885197843),(1573,53332421566486),(1574,14765694997),(1575,67707741942652379801518166),(1576,819742003801809045),(1577,136355147202671),(1578,51682885148691),(1579,15052921508301967499330),(1581,981902378725433398),(1583,53332421566534),(1584,136905372278937),(1585,8191322742713088147605),(1586,8389091373),(1587,1080992567657824340),(1588,563003283695140889),(1589,32439351566358),(1590,69521130672074322757730360),(1591,98966449619093),(1592,1071983718196240559),(1593,53332622811168),(1594,3579091738697908314141),(1596,1342130966160039973),(1597,139103322153108),(1598,128106796474565),(1599,6912884786),(1600,62126366826537),(1601,1121527164602867913),(1602,51682885673030),(1603,119988322814695694584037380),(1604,56630956449842),(1605,120960574906568),(1606,3800308534800416170025),(1608,7858754358953634054185),(1609,62129588314185),(1610,7584202769),(1611,123709756711060),(1612,112163609436357),(1613,1049462422531268756),(1615,138554573168859),(1616,423388948615307290),(1617,109956867629073),(1619,1035946125218586774),(1620,1085496718383702182),(1621,4665484103397357041798155862425641),(1622,309507074673070050851986391044),(1623,680074332206211092),(1624,65108619976677221860663165035908726302504646808223748),(1625,562982392772861972),(1626,1121500773102297254),(1627,5503361059),(1628,9445746396615687766168),(1629,306277763768557604),(1630,486421748863377444),(1631,562980742968352793),(1632,382851052867067929),(1634,9187518994583979081924),(1635,9187564030580252770440),(1636,959370087072440473),(1637,1121513417821560985),(1638,981901280421765192),(1639,123160268906652),(1640,56630956449865),(1641,55617339931267281554931848),(1643,1724175665335251888982071854546948),(1645,463924094040727625),(1646,8264970093125491130504),(1648,982954013269756257299236700164),(1650,508937546970218532),(1651,140754199847065),(1652,1751954682080706564),(1654,1085496718316462281),(1655,136905372737737),(1656,623997044287593795017282060412),(1658,14352066847730554765318),(1659,68725181423645),(1660,7584178218),(1664,136904701313193),(1666,53332622876701),(1667,47832447229983),(1668,508960090045980749),(1670,2287648496959042740265),(1671,252231819058339881),(1672,34088551882790),(1673,68725584338997),(1674,68723168157737),(1676,8043739782374401204373),(1677,490946789235949621),(1678,8486511180289757937703),(1679,884741),(1683,9445818456959444811977),(1684,6913015815),(1685,3691323427),(1686,136904701288617),(1689,1135009372893061174),(1690,1053968770869878868),(1691,120960574726297),(1693,846777897163497635),(1695,508960088367898649),(1696,68726725238869),(1697,68727060840516),(1698,14462751801482010001480),(1699,68726725238861),(1700,279256166004154393),(1701,1040435979876753583),(1703,136902688039081),(1704,76472675617394961736442004),(1705,8389492795),(1706,7379526384184972222614),(1707,123709353722004),(1708,47832447229977),(1709,8781690628810659405990),(1710,855784546662473897),(1711,136904768413849),(1712,72544109294885952004866184),(1713,6912598057),(1714,8389304349),(1715,270246767659229204),(1716,103914654646424),(1717,8523364145386782736542),(1718,1040435979809628329),(1719,1076489519061254295),(1721,67706708906968752166248500),(1722,1071983719337189542),(1723,8892371083904719020190),(1724,562984042040303648),(1725,1040449724778561682),(1726,8228216240208503824550),(1727,1157548814259364036),(1728,14294949957),(1730,563012083211132969),(1731,1139527815861182617),(1732,1135039062929227830),(1733,508967238213836873),(1734,1153045213423902880),(1735,9298194960917522522197),(1736,1135039063197188164),(1737,8191322743263917785246),(1738,136354475982943),(1739,8855473093253559672903),(1740,1080992568865325094),(1741,72544035643031935813140562),(1743,69521499606948099293847654),(1744,1080987070233444447),(1745,1035951073959657567),(1746,1135030265761988703),(1747,9298194940031231033412),(1748,1135039055815041094),(1749,1121499673456353444),(1750,1080992561818779716),(1752,1135044011402985656),(1753,4161208337),(1754,1117005970104869047),(1755,77682819084254640201965721),(1756,7822176154120037957716),(1758,131957099831356),(1759,9298059801251386400804),(1760,13893099706),(1761,1135035764393869423),(1762,963886880972759098),(1763,1080981572541087827),(1765,1053941277240696884),(1766,69521499606954696363524158),(1767,1135039062928982040),(1769,1135006073419169829),(1770,9298167921732807360636),(1771,963883583378350277),(1772,1080966173539754042),(1773,3959857178),(1774,117270416530940167951876100),(1776,837768498012176421),(1777,138552223965370),(1778,138554573144173),(1779,1135039062929490006),(1780,1135039055815073860),(1781,810731499501805592),(1782,47832715681817),(1783,138555110064358),(1784,1121499673590669349),(1786,67103500542409781338914974),(1788,11073847364),(1789,1049456374747553989),(1790,128655343566911),(1791,77380440014876993648132279),(1793,138550948364351),(1795,99517682000020),(1796,9298239979326845288572),(1797,62129789820969),(1799,8634112172070324731990),(1800,128658296373316),(1801,1013432526403297454),(1802,1135039063197196380),(1803,1135039062929571936),(1804,126456320278591),(1805,9335174025711783157929),(1806,1080995317913739438),(1807,8634112164373743337544),(1809,12483739711),(1810,1080992565644075062),(1811,123709756727494),(1812,846777897163530409),(1814,1117019163639373865),(1815,106663500767381),(1816,6863008503882072891417),(1817,136351656140851),(1818,98967321255991),(1819,69521130789177803707940946),(1820,3800470679781305147433),(1821,846777347407683748),(1822,990912328102043799),(1823,963870382325751862),(1824,9298167936026860560442),(1825,11208056935),(1826,8855491099960051826794),(1827,1080962877890625595),(1828,1080966177231274096),(1829,77379554490089510639173781),(1830,69521167687169557600305304),(1832,8855473075661239574630),(1833,76170960720856716464554090),(1834,1080966173539827804),(1836,102266662002749),(1837,102266662002780),(1838,9298240000219713241181),(1839,9298240005715124355196),(1840,1035927976698961979),(1843,9445854494003337691289),(1844,62129319632937),(1845,8855473100956046852167),(1847,1080966173539663930),(1848,9298240003516235317372),(1849,524942798422984821012014022712),(1851,72543445338204482248130619),(1852,8855491120851175506088),(1853,131953878605916),(1854,860288694569083016),(1855,131953610063935),(1856,1135039055815106667),(1857,842268249215500451),(1858,8523323606392395554974),(1859,127008559980710),(1860,62129655603248),(1861,128655075131455),(1862,9297969753449839738948),(1863,9445818463006825767088),(1864,954862088324022309),(1865,1080962874132111419),(1866,8389484603),(1867,846777347407716521),(1868,138554169589859),(1869,126455917600820),(1870,1053965468308422689),(1871,1135039063197196347),(1872,8634112154477198655547),(1873,8855256902879259975739),(1874,8855473085561676562544),(1875,6862945462287141273658),(1876,8855274917277635280954),(1877,2089303614319594033757801093922820),(1878,1053942376752324671),(1879,1080992567657357396),(1880,76170222400688170646282313),(1881,76170812957749643903467582),(1882,77380144848956864553386152),(1884,878301993499820183),(1885,1135039063197548668),(1886,59380809244745),(1887,72544183262020524447711326),(1888,9297996782747138359399),(1889,8855491124148501856358),(1892,76169189383016742027436057),(1894,1135039055815106663),(1896,9298240005168388858069),(1897,819738698890780713),(1898,1139547610023387317),(1899,495455339820146730),(1900,569520124780181895205763203131),(1901,8486470648993630453907),(1902,6641584533402626654260),(1903,1080992568865783878),(1904,8633913994994082783290),(1905,633898146602654643769402818728),(1907,120409006506042),(1908,7379382229958327230517),(1909,9187406390848056967318),(1910,8855193828844842573879),(1911,562996686625349657),(1913,56221249227056260575731770),(1914,14832083003),(1915,67707668155674983572176946),(1916,6715371480007026475030),(1917,136904768299161),(1918,6044420523312590522178867751460883),(1920,7896161326734449999931),(1921,1121528813937500344),(1922,2292152470063332465818672010674180),(1923,32439284211734),(1924,752701396096126923164906487840),(1925,53332622934047),(1926,4026990609),(1927,92365486776373),(1928,68727060914217),(1929,62129319616557),(1930,8855491125252242129094),(1931,7584178250),(1932,1080995317913600191),(1933,1008926727282835581),(1935,1044962120968954014),(1936,62129655603274),(1937,1080992566852051016),(1938,75264192600716090231300265),(1939,127008492937423),(1940,72542928631195542101860405),(1941,127558852419759),(1942,127558852796623),(1944,138550679928895),(1945,8892375605648972603550),(1946,1121523314298626201),(1947,64080447821814102357688404),(1948,76171182126821597252534330),(1949,6863008549518382391354),(1950,139104932921569),(1951,1121523866067722409),(1952,70126220897294129324114078),(1953,140754200109225),(1954,8264979114618329497687),(1957,123159597818014),(1959,279255616248520752),(1960,594281345077744705445953872008),(1961,436883252742389789),(1962,8781690621113876734121),(1964,138555110015085),(1966,1135035761440555066),(1967,373832857959227418),(1968,7896107285735126392890),(1969,8265105175822188937289),(1970,76171182126845783555539018),(1971,1135033558256959558),(1973,8634085131779922862176),(1974,7181320242),(1977,136353670561861),(1979,900803494867959841),(1981,67707668128637988081483835),(1982,1153058409308135593),(1984,75321915809860),(1986,9335137992517187502281),(1987,6863008549516570624054),(1988,4612194959273899761705),(1989,128106460676233),(1990,1135030266031145053),(1993,1135017065582338117),(1994,8486502191234996043973),(1995,3691421718),(1999,1135035763588440154),(2000,1080963978207559702),(2001,1004402782663532693),(2002,1080990366888935482),(2003,923336890731659413),(2004,64684394222759312779304998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473764 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ec38289a30219 0x6637e8c310032 0x3ea02ecb9d13f1 0x6600c83631a02) (w 0x3d02033c2111821 0x15447098f2d0b72 0x7c42bb8c6f094e 0x3746fa4107992e)) (q (w 0x3c79684c50e0a 0x7ce6eb8796821b 0x187c0868089089a 0x34b44eb810700ca) (w 0x18c468083590dfa 0x15dc5dd41078032 0x275c31880990b6a 0x43668083591a5a))) (q (q (w 0x640868067020d 0x138c272872c820f 0x1104311823f08ea 0x153c1eb81a0848f) (w 0x2e0c71781c10e0a 0x2040a785190a3e 0x388c7d48f868343 0x118436f865b0e0a)) (q (w 0x1bf4032872d0342 0x16e44e041a18de2 0x2040a781a10aee 0x7d41068239087e) (w 0x3c02e86210c3e 0x275c0838067048e 0x1bf469686310de2 0x6468083590672)))) (q (q (q (w 0xc0c5828a3680cf 0x375c232824f03b2 0x388c57382110566 0x38742dc85b50fa6) (w 0x15446f287051e5a 0x1ca405e8c6f1746 0x275c64b81f10aee 0xd6419c86fd1a5a)) (q (w 0x6431886f11a02 0xc0c6b9410780ce 0x1c1412781d915ce 0x146428e8465017a) (w 0x34b4312870501ba 0xd644eb80650672 0x3404083872d0d9e 0x6403386f10dfa))) (q (q (w 0x187423a40dd8c62 0x1cb436680dd047e 0x1bc437e8d01020e 0x3e1a06ec0670c62) (w 0x388c573831f174e 0x2fba0a7c1f50e0a 0x4340a7862503e6 0x19439686ab01ba)) (q (w 0x34b44eb86fd020e 0x1bc468083590672 0x19e03380190c62 0x22ea06ece3f11b9) (w 0xd2445d410792de 0x2642086ca7d1112 0x182c7b286bf09b6 0x25246e1894f14c6))))) (q (q (q (q (w 0x1bf4283853d12a6 0x14642028e10829f 0x53a0d0c70d0aa6 0x1bf470b8de51652) (w 0x70637e8aec829f 0x2f42028bd91b21 0xb8c0e08c9703e2 0xd7c1ac8b0f1b12)) (q (w 0x6403386f70672 0x2c5c28c41c18dfa 0x1bf40f88de5029e 0x1bf434281c100c2) (w 0x24920a7c0670032 0x7064a18907141a 0x135c29680ed0ea1 0x10c42d18b75073a))) (q (q (w 0x32d40828b1483e7 0x18540fa8ab9134a 0x22640b588e109ba 0x641af8293009a) (w 0x1a740a786371652 0x4160338aa30862 0x2e840f98efb1131 0x1a7435286a7020a)) (q (w 0x370c0a786371652 0x4160338aa30dfa 0x53c0f9c6371341 0xb1635e814e848f) (w 0x1a7474e8e8b1af1 0x1943078ba10672 0xb141b1835f06b2 0x36466e42c58dfa)))) (q (q (q (w 0xfb61238a928763 0x53a21fc21f15d9 0x18bc02e444d8e02 0x11860cf8f1e80bb) (w 0x11966bd8531168d 0x112c602819f0af1 0x2cf4232448f92c6 0xd6c6028963091e)) (q (w 0x18bc22187a488cb 0x135e2a98c4c891f 0xbfa271ca3f17e6 0x1bfc7244517872e) (w 0x2d5230ec9d70c17 0x138c38789191a36 0xcec30e8953072e 0x138e23288e3119a))) (q (q (w 0x23da30ec7031295 0x1c0c70a46738e0a 0x23da35bc9531cf6 0x157c4998705100e) (w 0x1ade4a989190d6e 0x34dc08085df15e9 0x28c4119410186c2 0x1adc2078725127a)) (q (w 0x34b402781011232 0x17448484e3143a 0x145c305895289c7 0x233417188b503c6) (w 0xce41b1836111c6 0x2e4a35bcbcd0dea 0x1b261cb8cbd0e06 0xd1c0f182f51c92)))))) (q (q (q (q (q (w 0x6f236cc9d7116a 0x4cc0988e7d01ae 0x1bfc4a940d78662 0xbd44eb8e490db2) (w 0x24cc0a086d28db3 0x249c4eb8293009e 0x1d264668f3509c6 0x2f466e83af0621)) (q (w 0x103c55385111cba 0xd844938d01009e 0x24644668f351212 0x1b6449e87491b8e) (w 0x5441d474989c6 0x6e40db884f0222 0x24cc09a81310e0a 0x2a9c288855f017a))) (q (q (w 0x249c48c8dc7081e 0x1c944a9890909c6 0x1d24680804f0d6e 0x1b644668f3506c2) (w 0x2bd42ef8d368223 0x34040278111026b 0x233479a83610e92 0x8ca088c6b70db2)) (q (w 0x4444a285ed17d6 0x3a920dcc8e305c6 0x3f420d44e38dfe 0x353c30540fd802a) (w 0x24ca0dcc2f50372 0x36dc07d8e770282 0x23dc39285ed127a 0x4444a286ff143a)))) (q (q (q (w 0x6e446641418a4a 0x138a0dcc9530282 0x254c42f8111179a 0x35c7c586f689c7) (w 0x35e081835b12c6 0x25144718e7f12f9 0x17b40f1850a8bbf 0x25142ef80d71232)) (q (w 0x249c42f88b5068e 0x138c39281110372 0x78c117450b92a6 0xccc07081f50082) (w 0x40c1ad80fd01ae 0x44428582e311c6 0x217c45a834705ea 0x138c39281b9124e))) (q (q (w 0x5cc499404192a6 0xbac1a085de81fb 0x1c9447b802f11c6 0x1044668a1d0dfe) (w 0x6e4493885f116a 0x10ca020c11112a6 0x364427852308d6 0x27342a9855f1232)) (q (w 0x6cc4668a1106c2 0x6e6020870911ee 0x6e449980b701f5 0x23341b081111422) (w 0x44475288f70366 0xd6c3e1861c816f 0x1b220dcc041016e 0x6e446681e3068e))))) (q (q (q (q (w 0x10605b88b50082 0x2dc23b87031731 0x22d4088894511c6 0x3762020c85f0082) (w 0x1c0449940b78e06 0x8be6bf8c048373 0x14642a989cd016d 0x2de0888953128a)) (q (w 0x13f429783e110c5 0x24244a284310372 0x16642d480fc8373 0x40c65340fd8372) (w 0x249c38180fc8373 0xd6c37b89530372 0x2bea07ec0410222 0x24244a280fd1732))) (q (q (w 0x44402081b9124e 0x8cc66d894481fb 0xc6448480fd1672 0x44402081b9124e) (w 0x65e06c819681fb 0x125449984fd1b35 0x138e292872d1b42 0x1ccc1f180b71295)) (q (w 0x10c407e8bcd09c6 0x1044848111128a 0x2ba470d804e816f 0x1bdc0208ccf0e5a) (w 0x2f341178c0506b6 0x3f405b89271706 0x3f60808a1c816f 0xe92080c04f0da6)))) (q (q (q (w 0x5c0698d37095e 0x5fc03640d3802a 0x25740f78081082e 0x3641b083a11992) (w 0xe96219806c845f 0x2dc08080d3045d 0x34e06c851f0082 0x233405b8bf311c5)) (q (w 0x2fac499422f81a6 0x254c10f8495124e 0x2dc47182e3045e 0x25142f6851f017a) (w 0x8be06988cd0222 0x4444a283291169 0x34c46680b711c6 0x38c7d0422f845e))) (q (q (w 0x32244934329994e 0x233417189450652 0x2dc020811111c6 0x254a194c22f01a6) (w 0x325c05e8bf30dfa 0x8ce1948232892b 0x1be40ff83631169 0x39fc119872d1a22)) (q (w 0x23341948933092a 0x238c088894501a6 0x17b456c40b7816e 0x8bc1948933016e) (w 0x254a05bc111128a 0x3ec49989191a26 0x3012069c111016e 0x23dc1ea85790b76))))))) (q (q (q (q (q (q (w 0x249c3dc855f139a 0x246407d89330c96 0x25140208909016e 0x254c4f6872d0222) (w 0x19a2069c0d3119a 0x1c34215839b145e 0x252c1f18bf10e22 0x251443c883d0ff2)) (q (w 0x8bc3818e54845f 0x254c2af80d311c6 0x246407d893309ee 0x4440208909016e) (w 0x3b6c4f380e081a7 0x386081835b009e 0x1adc3928c0d1279 0x24cc48c80411212))) (q (q (w 0x34c08880b701f6 0x2cf404e80808083 0x34e35784f2816f 0x2522117c7311265) (w 0x363c48a42339d82 0x22542ce88928653 0x12561688a2c8857 0x22b2271cd9f1289)) (q (w 0x13ce45c88a91a82 0x142e4a081b1113d 0x223444a842b181d 0x177e020889a8857) (w 0x24aa305c4f713e5 0x252449b890d19a2 0x1ade58c891e8d5f 0x1b26499892f1202)))) (q (q (q (w 0x22a2369c5551e15 0x227a36cc8ad0abe 0x1cc644788931752 0x254c45c89fb1219) (w 0x43e00a810e8e93 0x54a00ac01502a5 0x2840404017802e 0x42608480808143)) (q (w 0x2020a5c14b0101 0x80c52f408181aa 0x54e2c38f8481ab 0xbf217dc5f505f5) (w 0xbac53f42fd8692 0x1e960c68ef68f2f 0x3e222c9c2030b25 0xcec58547d3868e))) (q (q (w 0x213e76c88f2900f 0x1fa070c46501c1 0xd340d5405780ae 0x6ae2128b5280ff) (w 0x13c425f85bb0a65 0x218e32f8afc897f 0xee01d814b0175 0x16d42bb8e3d1be9)) (q (w 0xfc458e414b93d2 0x294c0b28b070e9e 0x30c181495d85a2 0xd5c0df498985d2) (w 0xa1614287f2837f 0x6b469f86711e09 0x20746b18ea90d8a 0x1a4c45282d10fb2))))) (q (q (q (q (w 0x176429941ad91ee 0x2b5431784430072 0x277402585d997a6 0x19c40f08ac48fe7) (w 0x1d04065802683c3 0xd1c54689890c12 0x3c4c42f88a515c6 0x17b43ec8859103a)) (q (w 0x44c22988f311ee 0x1304725402791d6 0x3ea260c4f10112 0x4a46ec44f18526) (w 0x1bf447d84570e83 0x339a4c4c36311e6 0x1d0447d898d8e4a 0x22c6b0474191e6))) (q (q (w 0x12431d84730546 0x1d041b188f31ec2 0x23a40e488ea8547 0x7d4151885f043e) (w 0x1a4c7d28a05084a 0x23bc3a0814d11ee 0x17140e4c8f31312 0x3a9a151c3630d7a)) (q (w 0x11ce47a868d0cba 0x1da431a8f0311e1 0x17163ec88591bb2 0x5340e483b30281) (w 0x22f41b085c511f6 0x13dc2f6831915a2 0x3ec477864b11d2 0x104a0a0c8f311d6)))) (q (q (q (w 0x3aa436286d31a0a 0x23ec39988f11ac6 0x23dc6ec869305a2 0xd6c6a785b7114a) (w 0x192c474814111a6 0x1f6440e88ed0b52 0x23cc07d88eb11de 0xbc01388bc8283)) (q (w 0x5340e4873301c2 0x318439480e0804f 0x23ec6ec8bcd0b6e 0x23cc469835b004e) (w 0x2b4445e40278282 0x39a447b8729143a 0x23cc2f68741114a 0x23dc31a88e88283))) (q (q (w 0x22f47348a1b165a 0x15541518ad1114a 0x17b4013814111e2 0x23ac47784f711e6) (w 0x15c66b402781f6 0xbdc287850d018e 0x1bb42708a051582 0x207447b86931cd2)) (q (w 0x13dc2f687d910b2 0x1d1a0a0c88b11d6 0x35943df867719c2 0x53447d855f0e1a) (w 0x1f6442c881d0282 0x9c47584f70bda 0x50647980fb11de 0x3b54151c6fb1dc1)))))) (q (q (q (q (q (w 0x23dc6ec88fb1a9e 0x27b42af8e5a8767 0x104e0a6872911f6 0x37fc79e43b38766) (w 0x104c6ec88fb0e4a 0x23cc47788eb0766 0x5060a088d301f6 0x155427b82f90a19)) (q (w 0x155426843b38b3a 0x9c445814111e2 0x9e47580fb11de 0x22943388d630eb1) (w 0x222c61481c90d82 0x6c40d781a909aa 0x216440e85cd0b96 0x23cc34984550fb2))) (q (q (w 0x312c53080f08283 0x1b1447687590e8e 0x358c2fc89630ce2 0x22943db8ea905a2) (w 0x1f6442c881d0392 0x156c7d2842508aa 0x23ec2ce86930282 0x3c647b88f31bb2)) (q (w 0x3d843e58d4f11a5 0x222c0d6821f11da 0x376447d802701e2 0x167447988f70d26) (w 0x87c31d8b8081e3 0x23dc01388f308e6 0x23c439286f10df6 0x23cc6ec88fb01e2)))) (q (q (q (w 0x506113888a81e3 0x3c40d6c6fd11dd 0x3c64798dd911f6 0x14620e4c663162d) (w 0x23d433181c91636 0x23ec47985ed0e02 0x104e01380f1029a 0x7fc71183410649)) (q (w 0x274a239c8f311a6 0x11cc0718537084a 0x171647988d303fe 0x18dc08689a10239) (w 0x4760a68c610f8e 0x9c08e85c51149 0x1716078814d11f6 0x23ec47885591cb5))) (q (q (w 0xbc558888a8d1b 0x23c42ac859d0d1a 0xd6422b474191f6 0x222a4c4c8a50f6f) (w 0x23a445e8de1195a 0x33bc4f68bcd0016 0x23bc2e287410e52 0x1f6442c881d0826)) (q (w 0x104e078814d11f6 0x222c31a8cad11d1 0x2c37888bd1bc2 0x216440e89ed179a) (w 0x17160a688fb0fb2 0xd1c65d8ae1060d 0x88445e8de11cb2 0x2e4459d834a860f))))) (q (q (q (q (w 0xa4c1aa8a1102c6 0x1ca40a688fb060e 0x3c401384130b8a 0x287c47440278442) (w 0x13f434683550eea 0x23c40a6802711de 0x3c447985c50e52 0x1ca44c4841311da)) (q (w 0x9e078814d0b8a 0x14b44e980ad13e1 0x10a475540ad8a4e 0x216421889b30a5a) (w 0x234c47985ed0fb2 0x104c47685a3004e 0x217c0b5888a82c7 0x274a183c8d311da))) (q (q (w 0x34ac07a80f31446 0x1f6442c8d6308e6 0x23cc46981ff11da 0x58c4748307114a) (w 0x23a20b1c0270826 0x104c47685ed1c72 0xc1e479802711a6 0xce445e83611f51)) (q (w 0x18d437c8e231a2a 0x23cc45281ff060e 0x234c209814d11f6 0x58c4788729004e) (w 0x356445e430781e2 0x4a437c888b06be 0x23c439483070c6e 0x104c47680f102c6)))) (q (q (q (w 0x185a013c02711a6 0x3442078c52d07c2 0xb7a0b1c8d31c46 0x9a414b81d7055e) (w 0x22941b1895e852f 0x7d40ec888b1a2a 0xcec68885171106 0x22f44698e2315ce)) (q (w 0xc1e2218e2685bf 0xbf645e8de105f9 0xb7c6af888b1a9e 0xbf216fcf3d11f6) (w 0x222c79d86f706b2 0x32c217ecf3d11f6 0x2fbc68383ef0c9e 0xcec28b81f5038a))) (q (q (w 0x234c7118ae702c6 0x15cc2b882fd1abe 0x216440e8f3d11f6 0x149445e80270fb2) (w 0x3ce20b1c2df09ea 0x3cfc310868b1ade 0x42408582171e66 0x388c52a41c5804e)) (q (w 0x3c9c07181c511a6 0x157c47785b513d2 0x23b479e880f11f6 0x22f4478802702c6) (w 0x71637d88f482c7 0x25c447d82df94c6 0x103c31488f7117a 0x9c0b1862f11d2)))))))) (q (q (q (q (q (q (q (w 0x71654f81c482c7 0x23ea17ec0c10a21 0x298c47a434b835a 0xb7c47b43e18e02) (w 0x23ba16fc0271346 0xb7c47d855f07c2 0x23a44d188f7081e 0xf1216fc02711e2)) (q (w 0xc1c4768dc509de 0x234c711855f11de 0x3cf4508888b11f6 0x23dc16f862f1e6a) (w 0x207447881631346 0x141c01387d910b2 0x1a6c3a783f082c7 0x136c6148c1b0d8e))) (q (q (w 0xf862d3879885bf 0x17242aa81ad1c81 0x222a0b1c50702c6 0x136c01389d70eba) (w 0x3bca1f7c8f10b4a 0xfbe47883ef0d32 0x1f6442c881d05bd 0x23c426d83ef07c2)) (q (w 0x1d1468789648827 0x216440e83e50726 0x275c45282d10fb2 0x1a643624473804e) (w 0x294c239857189aa 0x2b9c4698e2305a2 0x3cd41ad88a5117a 0x9c41b833913ae)))) (q (q (q (w 0x171637d8e7888e7 0xd5431786f10e5a 0x5ac4698027106e 0x884025803d11da) (w 0x23c444586bb004e 0x10fc11388d28c2f 0x222c30b88a51a9e 0x104c474862f08e6)) (q (w 0x23c40b188eb004e 0x156c1a542278d76 0x10fc0a044138ade 0x23c4013863113ae) (w 0x15b42ab834a8283 0x89e4788413044e 0x1c0447d8e591eb9 0x53447d855911de))) (q (q (w 0x89c47b801d11e2 0x25c447b401d804e 0x89e013801d1346 0x23dc11381c511f5) (w 0x1bc431888a51346 0x71600e8027117a 0x1fbc65c84ab097d 0x2f408f42278a32)) (q (w 0x104e021851d023f 0x404445822709de 0x18c419c88a5038a 0x2f4c37886f511d2) (w 0x23ac00e89a30aa6 0x716469802702c6 0x1f7c477811f192d 0x40444584ef0086))))) (q (q (q (q (w 0x34b4452834111d2 0x74013816311d6 0x12ea08fc8ed11a6 0x1f6442c811f08a6) (w 0x23ec4d188f70b92 0x34b445281c50e4a 0x1fca08fc027003a 0x39c53544739346)) (q (w 0x183437485f1005a 0x23bc2b285630c0a 0x207456b84a70296 0xd0439288fb10b2) (w 0x101446981c5114a 0x34dc239888b0a32 0x34b44d1811f0aa6 0x9c0b188eb003a))) (q (q (w 0x22f46268bf281cf 0x71439288fb01ce 0x58c475855311a6 0x25c447d40e7803a) (w 0x268c15188f6823f 0x9c00e80e70922 0x268c47b88bd023e 0x18320a5c027003a)) (q (w 0x1c3c1bf81c59be2 0x19b42a98519080a 0x23ec01389a311ee 0x39c0a589ed0e4a) (w 0x7600e816311d6 0x2694073c19b021d 0x9a40eb414b865e 0x7c460f870703da)))) (q (q (q (w 0x75e73788fa82c7 0x52e1aa82170295 0xcbc4d2819b1811 0x1c946f1426986aa) (w 0x2bd407f806d037a 0x13c09882910866 0x2f3406c81971996 0x6f61aa883713ae)) (q (w 0x20dc47489fb11ed 0x6f444581d9004e 0xd544158d2d114a 0x2b5c38942a3804e) (w 0x2a2c1bf871911f6 0xd5441589ed0546 0x75a151c01d004e 0x20ac00e86f50e4a))) (q (q (w 0x388c69f41d7804e 0x20ac47b88f1094f 0x75c44582a3004e 0x75c69688a483af) (w 0x165c47441d7804e 0x5ac476803d0adb 0x23c400e80270d76 0x69c47d456f9116)) (q (w 0x9c2b788f7029a 0x75c02d82a311a6 0x18360d283ea8adf 0x7473d43c7878e) (w 0x9c2b789a311f6 0x1bec34488f48d1b 0x75c1af88a50e27 0x9c2b789a311ee)))))) (q (q (q (q (q (w 0x3cd408041d78d1a 0x75c346c9d70adf 0x28fa0ebc0270546 0x1c4c47d42a3803a) (w 0x22f44d188f70546 0x9c4eb88a503ae 0x29740fd895c8547 0x216440e88070726)) (q (w 0x22f419e8ae70fb2 0x53447b82d103ae 0xf2401389d7114a 0x23a41f781fb91a6) (w 0x53447b82a311e2 0xfbe51f88fa8547 0x75c45e801d0546 0xb442b881fa8547))) (q (q (w 0x53439288f711e2 0xa8c5e989d7114a 0x22f400e83ef004e 0x1c942e241fb83ae) (w 0x47e45e88f7023e 0x7ec1ad8bcd1056 0x7ee0eb802713ae 0x23a43178f3d0c2d)) (q (w 0x9c0a688f713f6 0xfba151c1fb1116 0x75c1f7c8bd003a 0x75c6f088a50546) (w 0x5042d088d28547 0x9c31882450e4a 0x234c1ac82a3029a 0x23b479e88f102d6)))) (q (q (q (w 0x18c40fd888b043e 0x75c1f780270546 0x9c0d38e5a8283 0x75e0a688fb003a) (w 0xd8c37882f5023e 0x286c45e411f8dee 0x742b6411f823e 0x23c40eb88f71116)) (q (w 0x26aa0fdc11f1e7a 0x110c01c804b047e 0x75c0138f3d03f6 0x23ba0fdc6f7023e) (w 0x23b427786fd0fbe 0xf120fdc11f03f6 0x1f6442c881d1c46 0x75c0fd88fb11ee))) (q (q (w 0x23b427783191b8a 0x504475811f1116 0x1fcc58988e8848b 0x9c56b8715117a) (w 0x23dc0a088eb003a 0x7ec47d824503ae 0x74286411f823e 0x23a4122c40f03f7)) (q (w 0x23ac013811f0c5e 0x350c1a542a38282 0x75c47b86e709ee 0x9c31788e9081e) (w 0x47c151814111d6 0x50412288ea823f 0x320c02580d2848b 0x34e31784650886))))) (q (q (q (q (w 0x1272151c6e70a19 0x1f142678cc5084a 0x34c47682a3080a 0x23d4110824511d2) (w 0x75c08f88d30bde 0x7437385c9004e 0x2292069c14111d6 0x234c01380d30922)) (q (w 0x1b9c0fd40d3823e 0x50447588e9081e 0x23ec4b888bc83f7 0x7ec3178f3d1422) (w 0x23dc01380d311e2 0x34e08f88d303ae 0x9143058af91dcd 0x75c47b80d31716))) (q (q (w 0x34e0a088eb11d2 0x34a0fdc35b106d 0x88a122c027106e 0x34c0fd853d06aa) (w 0x504013811f11a6 0x2f4a08fc8f1048a 0x47c0d641418e4a 0x9e01380d30282)) (q (w 0x23ec00e81d71cdd 0x12bc20e401d804e 0x245c6a08930804f 0x2e40ca801681a7) (w 0x2e40ca80148173 0x2e63318898802b 0x47e45c834d113d 0x47c567834d0171)))) (q (q (q (w 0x279c3258924823f 0x3ec7cf8a1d0e52 0x198c4a18de50a0e 0x10cc3948cdc832b) (w 0x245c0d6c0d9179a 0x16dc0278907032a 0x3d645d38dcb1056 0x37943318341068e)) (q (w 0x656567811f0672 0x25044f38bb31d61 0x3ec111ca1d0e52 0x13c48681ad123a) (w 0x234441585b71292 0xd041a38f59174e 0xce46f281951172 0x198c483411f823e))) (q (q (w 0x9163318916832b 0x24ea151c6631249 0xf162d1834b8cc6 0xfbe33186790ea1) (w 0x12761ab81031385 0x72277c2ed0bf9 0x157c142456d803e 0x15c62c2851c850b)) (q (w 0x4722d0cc611725 0x9142e2c6f706b2 0xdac2d080b91376 0x2e22fecb930c6e) (w 0x16862d085fd0692 0x3c3a2fec6631285 0x2df435c45a18b42 0x268c7ac460b8dba))))))) (q (q (q (q (q (q (w 0x3e7a30bcb930e12 0x1c247ac46dd8e0a 0x1c562ac8a3e8e27 0x7411485590db9) (w 0x372c384834b0b42 0x185c5c98713102e 0x40c52580b88453 0x16f400745a181c6)) (q (w 0x42c1f946178b76 0x2e4c0d38f588dbb 0x275c05c47138e12 0xe5c68a8995159e) (w 0x3d641e487131b96 0x8a63848229174e 0x17f2389c7050039 0x13b45bd45fd8452))) (q (q (w 0x2e4c39483c48e33 0x10c459486148e83 0x290a3aec2290bfa 0x2f343a082ff0dd6) (w 0x1c2408f839703c6 0x32b23a0cacf0bfa 0x272433181e310ea 0x1d7401a87410172)) (q (w 0x1ca40054741959e 0x1e663a08b930ebb 0xf140828b711f3d 0x198c3cc834b0382) (w 0x114c1148b290e12 0x1d042fe84310a4a 0x70639489ec820b 0xf160828dcb1726)))) (q (q (q (w 0x2b3c05680431505 0x21d450689b3058a 0x3ec14980b901e2 0x10c41148b291392) (w 0x4146e583550bfa 0x2b61e2834b0b46 0xd2c0568c5f1f3d 0x17f42188709078a)) (q (w 0x3c666d85fc815b 0x2e4c094852b0171 0x2b45d385fd0862 0x3c41a584fd0e12) (w 0x3c453a8ace81e3 0x17f421882291652 0x3c638480ad174e 0x2b3c12382c515f5))) (q (q (w 0x2e9c0788f9f14ea 0x2ca43848431015a 0x262056c5fd0452 0x26631b87c718c2) (w 0x7fc53a89b90649 0x8a45948acf023e 0x2e9c2fe80ad0546 0x262078c7091d5a)) (q (w 0x114c5c980f1048e 0x8a407d80ad0546 0x2e40d88a2881e3 0x2f451f8dcb0afe) (w 0xd2c28c851f0aa6 0x3c43db811f159e 0x2b4151822901f6 0x168465341058e12))))) (q (q (q (q (w 0x1edc567811f020a 0x8a422987090696 0x3c607880ad0546 0x2684082c06103e1) (w 0x284400f8712823f 0x3ec08f80f0858b 0x3c632d8b930452 0x16742ac8ab10171)) (q (w 0x1ca4027834b13ce 0x114c5c989ed0f8e 0x3c47cf80ad0546 0x344c122411f8e12) (w 0xa8c22982291c9a 0x1c240788f9f015a 0x15e21e2c11f1b96 0x13c09984c90326))) (q (q (w 0x30141ad810312c6 0x114c5c983c518c2 0x3e7a1e2c0ad0546 0x372c38480f10e2a) (w 0xff42e0452b823e 0x12bc65c45798a66 0x1c422bfc06909d6 0x168602f851d0aa6)) (q (w 0x14740d280bd0235 0x16840ab858907de 0x3c02189b30532 0x38c08585bb159e) (w 0x108c65385790016 0xd2c394857f083a 0x2e4c05c83490a56 0x17f41148b290cee)))) (q (q (q (w 0x2b41518453078a 0x6e408f8dcb072e 0xa8c2298229078a 0x3184567411b815a) (w 0x2ca45c9860903c6 0x180c42d411f8452 0x1c2408d8ba7023e 0x914606834a823f)) (q (w 0x1f1c50e81010e52 0x114c5c9811f1b96 0x1c2408d80f11f3e 0x3e7c3dd8244823f) (w 0xc920dcc70901e2 0x1a9c352875101d6 0x198c33c84771d5a 0x47c05c83430cee))) (q (q (w 0x2e9c2fe8acf03fe 0x14ca1e2c7090236 0x146416e8ca71f46 0x8a42a983ef8a3a) (w 0x14ae1cd87108847 0x47c0dc8423078a 0x114c05682a30236 0x2e920dccb930f8e)) (q (w 0x2e9c6e582e30452 0x108c38842298e12 0xe5c11484f7048a 0x46c08f81b91b96) (w 0x2b415180f11f3e 0x3322056c4530e12 0x2b47ac40f186a6 0xaa430840ad8e12)))))) (q (q (q (q (q (w 0x3b4294411b8c2a 0x65208fc4fd0b56 0x3d645c980ad13ca 0x353c16241b98e12) (w 0x8a475683e68453 0x173438585591f3e 0x18d437b83390696 0x6543848f591726)) (q (w 0x2b240eb4245815a 0x16747cf8ba70e0a 0x1ca41a581b1048a 0x1c247ac8b930372) (w 0x9142ce8f9f0452 0x6e4394834b0362 0x2e4c3848f590c6a 0x286a0dcc0ad032a))) (q (q (w 0x2b40ca8b930c6a 0x1c247ac81b90172 0x345442f8ace83af 0x2b40ca81d71b96) (w 0x1c247ac81b90172 0x75c3d88ba683af 0x6547ac81b90172 0x2b63848b93015a)) (q (w 0x25ba05cc96f117d 0x35c4614195815a 0x6545d088c9141a 0x18dc02781ad0172) (w 0x1bdc2db87291652 0x2b41ad8bcd1056 0x318408081068173 0x211a05cc0b9015a)))) (q (q (q (w 0x16dc089836112de 0x236a05cc0ad0172 0x1c3206bc8bb0e2a 0x2b40dcc6051b02) (w 0x8a647085ef03af 0x3822122c6311401 0x3924151c01d13ea 0xb164fa88cc8553)) (q (w 0x3b4c44383451175 0xf1637d88e68697 0x2732211ca6911a9 0x20cc45a45798abe) (w 0xafe15f88568b43 0x107e4928789083d 0x3aca2d5c5dd0a69 0x38d40c245c19e62))) (q (q (w 0x1020c2c8c91176 0x1c0c6f242a38546 0x232a301c96f0bbb 0x180c45087030d12) (w 0x10477d82a30c07 0x1c0c75d46159e7a 0x3bec15186150d4f 0x25c445d42a39e7a)) (q (w 0x10430186a68c2b 0x3cc452a46038552 0x14dc4b180e31b12 0x25c44a48a09084a) (w 0x180c3188b0f0082 0x1d6c00e46038546 0x1a2437d8e448e17 0x339c37f870b1142))))) (q (q (q (q (w 0xa8c30187251cce 0x38c2d542a38082 0x388c1f28d3318d6 0x180e4fa88b88b57) (w 0x1c9402085ab05a2 0x16ae2328631003a 0x239a301c3410c05 0x1042d5860313ea)) (q (w 0x18c40278725003a 0x286c50e836108ca 0xe1c34b45ab8546 0x1c9414f89368c07) (w 0x44c4d48603053f 0x18fc4c980fb0082 0x287439283611436 0x16ae00e85ab0546))) (q (q (w 0x4ec33683290e19 0x26a414f87050082 0x104089863f1326 0x286c50e872506c2) (w 0xa7e2d587050546 0x1a24194c7031261 0x1c1450986d90abe 0x180c3818c668c07)) (q (w 0x286c31885ab0082 0x1c0c75d829f0546 0x1c942d5829f0c62 0xa7e1518a1b143a) (w 0x175c2c28c7d0a65 0x286c14f8d3712b6 0x178a14fc2a3143a 0xa8e3f785350cfe)))) (q (q (q (w 0x8561eb82150e0d 0x1c0c1358de51bf1 0x18c430d82e1042a 0x16f4298844f1dd6) (w 0x41404082a30b76 0x161425584b10a3a 0x101463e83fd00d6 0x58a10ac725053e)) (q (w 0x112430d808104ce 0x3622135cc1f0e4a 0x373c1d1801d1e0e 0x318c1ec826b0c7e) (w 0x540718c1f0e4a 0xa8e0f887ef0a6a 0x16fc107820b1b25 0xf4c0b142e19c52))) (q (q (w 0x186c007826b0102 0xb8431f8f270892 0x307c00a82a30dba 0x147c0f885190a6a) (w 0x13437782151afe 0x85639287ef053e 0x196c1928d5311cd 0x58c38381f5052e)) (q (w 0xf64133801d1c46 0xc24185808118c6 0x107407180150a3e 0x175c2c28c1f0a6a) (w 0x1c943f7829f0aee 0x26dc37b83391422 0x204c4014015901e 0x107418580810956))))))))) (q (q (q (q (q (q (q (q (w 0x112c00a85190a3a 0x5610a86f7101e 0x99e28c82dd0a39 0x8ce00e89cd0465) (w 0x379459481b91d75 0x8cc3818725136e 0x26dc00a82670aa6 0x1c9414f82151422)) (q (w 0x1b420b8108802b 0xac412581ef03d6 0x189a10ac20f1aba 0x18fc10c8d4b057e) (w 0x31441aa8a11042a 0x175c6bf800f0a3a 0x14cc29b85bb0b7a 0x1fbc14f804d002a))) (q (q (w 0x3ae420e851e802b 0x14dc2de821598a2 0x3a0c0b142338a66 0x186c28f80810616) (w 0x18fc1198c7d0892 0xd7c2c28c1f0b0e 0x1bc437a822713da 0xb1200ac29f002a)) (q (w 0x18c41b241639966 0x1bc400a829f1c9a 0x1c0c2c842678dea 0x1a42558cb884d7) (w 0xa7c133817d18fa 0x58c5f2417d8de2 0x2d3428c42678b0e 0xcdc1e9801d04ce)))) (q (q (q (w 0x186c256800f0a62 0x1b7431f8c010896 0x326c05e817d06b2 0xce43788015053e) (w 0x363425f417d8dea 0x146428e8c010bd6 0x1d9c5954267853e 0x1ac42c8405f80be)) (q (w 0x17c28f840518e2 0x18fc13385890b0e 0x1bd400a829f06b2 0x16f42dd800f0de2) (w 0x15c2133c17d0a66 0x16f4133823318a2 0xa7c0be85330a6e 0x397c0b1801c82fb))) (q (q (w 0x37c3588f1906fa 0x2f4391863f18e2 0xd2418040df98de 0x373c00e82e50702) (w 0x37c3188a87161e 0x392206fc0bd0dde 0x28f44b8894b0e06 0x99e381894e82c7)) (q (w 0x58c4a98e0914c6 0x1bdc4048359161e 0x5ec0078c5101be 0x14dc02f85bb0b7a) (w 0x10140be87250a66 0xa7c00a851d0a32 0x1464202826a80bf 0x540be87250552))))) (q (q (q (q (w 0x354c5ff88d081bf 0x2341be801d15ce 0x4346f2824f164a 0x18c42488a850422) (w 0x329c1f98d6b01be 0x3e9c1dc87671c5e 0xff420e806900d6 0x147405e8c6f00be)) (q (w 0x1c9414f804d0a32 0x147a02fc01502fa 0x14d4299838b1932 0x17c2eb85850b12) (w 0x17e14f801502fa 0x23615c8b0d0dbd 0x11d419586cd0c45 0x3bf206fc9ad0886))) (q (q (w 0x252a002c0cf000a 0x168400e416394da 0x1c9437a86ff06b2 0x5f40b1895282fb) (w 0x8463198a3482c7 0x1f0a135cecd1291 0x41437b429786aa 0xb763178b988547)) (q (w 0xb861b084330761 0x332c3f5834d0c19 0x158c1bf8751079a 0x1c3c3df80d30aca) (w 0x1a6434d88cb0e1a 0x22cc498897105a2 0x34e6f2894b129e 0xc2e5cc86310d1e)))) (q (q (q (w 0x1d7c4b281a501a1 0x15942b1873d0e8a 0x20f438687bf1a82 0x1a842ef88790ff2) (w 0xd34021896f0d46 0x177c48488b51266 0x18c40698de50616 0x34c7408b9905ba)) (q (w 0x72068cb990c62 0x37944a787051aa6 0x3a7c74040d381a2 0x1a3c068867301a6) (w 0x15544b040d181a6 0xb765fa8aa481a7 0x3912185c0411e51 0x1bfc3478b990c62))) (q (q (w 0x18c406882f50616 0xc2e7578b990c5e 0x16745fa85550b95 0x24c450e8725185a) (w 0x18bc37e80410d1e 0x3afa195c0d11732 0x1d1a1d1c9310b3a 0x1cdc28680c70aba)) (q (w 0x14442f885f30182 0x226420786ed03c2 0x21d449888b3120e 0x3db44a588390fea) (w 0x1bf41858c390656 0x2e64317863101a2 0xd345fd43b19d5e 0xd54206837f1bfa)))))) (q (q (q (q (q (w 0x1bfc00e82eb11c2 0x1ba4068800d1872 0x241c31888b31296 0x18221dccb990c5e) (w 0xf5e1aa83d394de 0x3c8c207868f11c6 0xbac3748b990c5e 0xc2c61c86ff003a)) (q (w 0xf6675783b101a2 0xcac1ec83b91131 0x3abc1d8830b1872 0x24cc34789308617) (w 0x146401689868657 0x2ac42a9855b0aae 0x20f428185050dce 0x177c31888b510f2))) (q (q (w 0x249c02f8c2d0b3a 0x18bc27b8eaf09fa 0x34437e832b1732 0x1bfc72243b18d1e) (w 0x30e456d8c908773 0x30b41d182e108ca 0xec4459892500be 0x1bac27b84fd1d5e)) (q (w 0x18bc318804f0dce 0x34437e832b1732 0x201c1c9895c8763 0x1fd441c88e11d16) (w 0xe4e1a382d110ea 0xee21ecc0e30fbd 0x13c2e483a305c2 0xc2c06886fd0c5e)))) (q (q (q (w 0xe8e5cc86310762 0x27b444c879711c1 0x744198c3906c2 0x1bd449283390dfe) (w 0xe8c49d872500be 0xec418580d10c5e 0xe8e5cc86311166 0xee609184d70b99)) (q (w 0xcac616859d0362 0xec418580d10dfa 0xd343178f230086 0xe8c34788b50bbe) (w 0x30e21f9cb990c62 0x2abc471817d13da 0x1c9402f89270b52 0xe8c34785df07e6))) (q (q (w 0x1bf41958b990c5e 0x3461d8830b01a2 0x1674411417d8de2 0x5f43928c2d1d3a) (w 0x1bf41958eaf0d1e 0x320c54e8f2282fb 0x30b42aa859d0d16 0xcac0688b991e7a)) (q (w 0x151a185ceaf0dfa 0x125c60c80f5176e 0x20e44708a310fbe 0x15542ce84f710ea) (w 0xe8c0fd82dc8747 0x3cf4616830b124a 0x2e640688eaf02fa 0xcac34c869b0d1e))))) (q (q (q (q (w 0xe4c61c417d8dfa 0x275c1ad83611166 0x1a6434d868f0dee 0x2e640688f3d185a) (w 0x34fc21f88b285bb 0x2384745816b124a 0xe4e3478ebe8617 0x32dc115811f135d)) (q (w 0x284461c81e309fa 0xd341c9803d124a 0x183c459804b05a2 0x21d441c86990d36) (w 0xc2c18c832b0b3a 0x3cf461682dd0fd6 0x1a3c37e817d1732 0x1fac185824501a2))) (q (q (w 0x5f479e8c2d05ba 0x1a3c5cc80d10d16 0x47c4b8894e823f 0x19d4544417d8d1e) (w 0x5f461c42cd859a 0x2cdc2b1878c82fb 0xf9465f83c70ea2 0x3a2c45982d1171a)) (q (w 0x5f41aa835f11c2 0x47c4a786990d36 0x1a3c37b83390fd6 0x38544a7417d81a2) (w 0x5f6347817d023e 0x5f41b18d011731 0x34450d8c3885bb 0xd6c74587d28617)))) (q (q (q (w 0xb740be830b1166 0x1bdc347811f129e 0x58c1b2411f81a2 0x1cb41cb82f50082) (w 0x34437b87090de2 0x1dfc3344163823e 0x31452d820712de 0x238c73f8bf31a22)) (q (w 0x1bdc0b1822106b2 0x1fe45cc860f01a2 0xe5c4a586a310f2 0x31608f85df0692) (w 0x47c4a58e950039 0x2eb429741638e0a 0xcac27e85a9064a 0x177c34580ef02c6))) (q (q (w 0x238c5cc86f70672 0x30e40688a111cfe 0x17a0b1c11f018a 0x1cb40b1892708e6) (w 0x3440628c390de2 0x1c2408f80411732 0x58e0688a10818b 0x103c4a585ef1b59)) (q (w 0x1045cc87f31e46 0x5f60628eaf023e 0x81e4a585ef1791 0x81c38287df0655) (w 0x5f449380ef018a 0x47c2ef816311c6 0x1c145d4832a82fb 0x30e4777839711ee))))))) (q (q (q (q (q (q (w 0x3abc08f85df02fa 0x30ac0fc40c5818a 0x3cf461681631872 0x3144a985df01a2) (w 0xf445bb4163823e 0x745fe82eb133a 0xd9401e86ff1e46 0x1bdc21f83390096)) (q (w 0x10443c87f9107a 0x252c35086a30bbe 0x30b42ce816311c6 0xcac0688b991e7a) (w 0x47c06289530dfa 0x5f655885de807b 0xf475785550b3a 0x3cf461686fd0656))) (q (q (w 0x47c062895301a2 0x58c55788e2807b 0xcac2d484fd0bbe 0x249c06289530dfa) (w 0x147a01ec11f007a 0x2f453b4027804e 0x136c0918be30b2e 0x3161a680430362)) (q (w 0x34647f8a911121 0x7208fc85f113d 0xacc7a841638dfe 0x151a0fcc245146a) (w 0x21c2e342458f42 0x266c45042b38116 0x228216ec6fb0702 0xb741e181b317f6)))) (q (q (q (w 0x33bc00e8e470672 0xc2e381801c85bb 0xc9627585851971 0x14cc29b819d0429) (w 0x6c41a68120842b 0xcae05e84208243 0x1002092c125194d 0x32121b2c2db00d6)) (q (w 0x2a9c20285cb0dc6 0x238c6f689268727 0x167449e43a39136 0x4ec49743b19266) (w 0x385c1d8859d133e 0x19b46c7870c8763 0x4ec49b43c78276 0x379c5cf85a907e7))) (q (q (w 0x25245b48da8881b 0x264c07d840d078e 0x14ac3a1440d8b32 0x157c3d18d630e9e) (w 0x206c2f685af0b5a 0x22d44998953128a 0x103441e87f910f2 0x1872206c99301f6)) (q (w 0x254c4e6801d1482 0x3ec49989530abe 0xf1c13544339326 0x4e4650444b9326) (w 0x1eb43a787450ac2 0x19c425c80450f56 0x2ab46b186c50cde 0x24dc4a48f6705a2))))) (q (q (q (q (w 0x200442288811172 0x1034219844b078e 0x172422980fb1326 0x24dc6f68712878f) (w 0x239c49580ef0fbe 0x27d400e440d913e 0x112e20687050867 0x112c3368aad09e5)) (q (w 0x1fcc3178a11081a 0x22a2225c3c71e6a 0x247443087e10976 0x125e3368d40889f) (w 0x350427987e90931 0x24da227c44f0cda 0x227c473892b16ce 0x28442e48453089e))) (q (q (w 0xf1c79a87f30c5e 0xf4380844b0d32 0x1c04103444b8896 0x1fcc225822f0e0a) (w 0xf1c3178f351422 0x8be380803c840f 0x81c3968bd301f5 0x373c5c4827e878f)) (q (w 0x1944c98e171b12 0x3e345e98a1d13da 0x81e103872d078e 0x22b4462876f11dd) (w 0xf1e2cf86d284ff 0x112e3ca87d70711 0x17b4227c5410dd9 0xe341e183e88933)))) (q (q (q (w 0x177a256c0950126 0x135c180834912e2 0x12c651f82e5071a 0x12fe48c87550bbd) (w 0xb941c684b112e2 0x24b409487308963 0x1c041c687091786 0x141c62187551752)) (q (w 0x3e3226bc38d05ca 0xb6c39487cf023a 0x9bc25282af0db6 0x1964380840100d6) (w 0x18a43548ca9182e 0x171208ec70906d6 0x9be258836b0c6e 0xdac5e184990da9))) (q (q (w 0x278413782e505ea 0x95c25880ad023a 0x25bc32d83c30d66 0x25bc0568701147e) (w 0x17b4227891084df 0x474137891501f6 0x95c25880ad09ae 0x28fc32d86b313c2)) (q (w 0x476172896f0786 0x2212137c0750291 0xbd41a588a3067e 0x11867968460867f) (w 0x126642087fd12cd 0x562252cc790d65 0x62435989e104de 0x142406186ed0292)))))) (q (q (q (q (q (w 0xe34388825505ca 0x14152855f19ee 0x1d2c3b6875f0f16 0xb941ce8cb70e7a) (w 0x9542508021095a 0xc141c6871102d2 0x9540568645071a 0x33a46ee400585ca)) (q (w 0x1bb400280bf1082 0x1284010811d095a 0xc14388816904aa 0x246a002c2e5071a) (w 0x47400285090a3a 0xc143888553017a 0x1292002c2e5071a 0x2c40a480750312))) (q (q (w 0x1db41728a6d054a 0x8c3a5878b0e7a 0xe3438884a1095a 0x150400282550506) (w 0x71c0af86010dda 0xb941e186b313c2 0x9541c68711000a 0x147c0bf8594800b)) (q (w 0x3646648d370526 0x1c04123402386c6 0x7641bf8daa80eb 0x1bca058c6070e1e) (w 0x307c4f141498e4a 0x19dc3a5415980da 0x5a6388870d0736 0x5a42b285630e95)))) (q (q (q (w 0x5fe6e18f6682d3 0x62649b8b731255 0x91e43c866d0d8d 0x21f404a80970c52) (w 0x95665486fb1102 0x78c04a80910459 0x91c428825503ea 0x1bec4408095012e)) (q (w 0x25c0d38246845b 0x1bec1168881012a 0xf2442a422d90fa 0x25c32e86c2848f) (w 0x1d4435d803d012a 0x154038805100de 0x220212ac05300e6 0x95443c814d034e))) (q (q (w 0x3c32137c87d045a 0x2144141c397068e 0x8b412a426f84de 0x9bc440814d10f2) (w 0x105428c422d90fa 0x9be1cb8f0c84ab 0xdf43828171002d 0x8742fb8e2f056a)) (q (w 0x108465a89cf03a6 0xeec42c82471516 0x3c346d9837f070e 0xa0c428822d0442) (w 0x112c0e9879482e3 0xdfc545864b10ca 0x15411689590442 0x1c4029807300a2))))) (q (q (q (q (w 0xd34424833900de 0x21a45d4834110aa 0x13c0d6886101f6 0x212442a85b710ba) (w 0x5c419c834d0682 0x8b4110828310a2 0x8b409d895882e3 0x14c039805100aa)) (q (w 0x5c443c806f00e2 0x6b63498c9482e3 0x21e210ec6ff10b1 0x5c4440814d035a) (w 0x14402a822d12b2 0x1bc038805300e6 0x2ba40c98f4a82e3 0x13c1704193980a))) (q (q (w 0x91e37d803c845b 0x355a0b8c17110f9 0xa0e06c83a103de 0xd6442a83c907d5) (w 0x21f404a80930672 0x215204ac171109a 0x2194026816b03f2 0x275c21f88371092)) (q (w 0x5c4426887d0c62 0x168c2e841f990da 0x2172182c093012e 0x7e44308b4f1946) (w 0x18c40a680950292 0x2560b8884d10fa 0x254440833b04dd 0x2194182886c812b)))) (q (q (q (w 0x25424888548293 0x2560b8884d10fa 0x18c404a89b710a1 0x2560b8884d10fa) (w 0x22020fcc13b10f1 0x21f2182c8790276 0x1ca4182438d8dea 0x15404a89590e4a)) (q (w 0x1c4029807300a2 0xc161c6887d00de 0x21f40b88b4f1099 0xe34606885c871b) (w 0x21f443080fb10d2 0xe36182886d012a 0xe341cdc21f08ad 0x21f40b8884d060a))) (q (q (w 0x214419c826e860b 0x213443e830506be 0x293410e426f82e2 0x214442a826f1102) (w 0x24c182835f06b2 0x87643e8171109a 0x15404a81ad12b1 0x1c4029807300a2)) (q (w 0x9be43c81ad80de 0x9ba182c87d029a 0x21f40b8884d0c6e 0x6b44d0887884df) (w 0x21f20d6c87d04de 0x173a0fcc1f91342 0x6b443685a30ab2 0x8744328093012e)))))))) (q (q (q (q (q (w 0x522049c3051102 0x10c422d4149843a 0x1544ac8091012e 0x1c4029807300a2) (w 0x101410e886500de 0x25407d814903e2 0x246049886910fa 0x24442e863b03f1)) (q (w 0x256418288810292 0x5c4426887d012a 0x154037807100e6 0x26a2028c05300a2) (w 0x24aa029cb0f13ba 0x53449a40558f7a 0x282c463406f9266 0x1ce435891080e3))) (q (q (w 0x34a2048c2ed190d 0x2e1c55b40938bda 0x25c440a8a1b1422 0x205204ac0350062) (w 0x24c41a8d2d12de 0x208461a8824812f 0x25440a862f002a 0x19b404b881112e2)) (q (w 0x1ca4392883d108a 0x24c41a8031006e 0x25635d872d002b 0x25e00a87151061) (w 0x20b44b787010bf9 0x20d40d38815012e 0x211404a883d0126 0x534548883c812b)))) (q (q (q (w 0x25400a88310b3a 0x20441a08ab6802b 0x203423289d71032 0x20d401a8031002a) (w 0x2540a6883d0126 0x5402e8820802b 0x20b200ac093106a 0x5604a80150dfa)) (q (w 0xb8c5bc83cf1021 0x119450e8819102a 0x20d400a80350066 0x18c437840958126) (w 0x24c41a8015012f 0x27bc55b883c8293 0x20d400a80350062 0x524408834d0126))) (q (q (w 0x30d200ac095101a 0x2564128031006e 0x14b20a4cab71021 0x544148033006e) (w 0x7c4202845c82e3 0x16a42d1882d1062 0x20a4018803702e2 0x211200ac095002a)) (q (w 0x33bc0a0883d12e2 0x544108093106a 0xdc0908830806f 0x2044508880d102a) (w 0xc40198d4f1abe 0x20d400a88210c5e 0xd408c40378126 0x2e240a4883c812b))))) (q (q (q (q (w 0x205479a89a313ba 0x208401a8031012a 0x20640498835002a 0xcc5694095806e) (w 0xcec19140318062 0x203479a881505c6 0x206404a88310062 0x20d401a8033006e)) (q (w 0x5600a88210126 0x2102018c6ad10f5 0x16ec7934015802a 0xd637e88e68067) (w 0x239201bc19906f9 0x24e47c89470502 0x24ca04ace3311f1 0x107208cc5df16ce))) (q (q (w 0x14720a4c5190afe 0xcba0b8cc1f0f66 0x1002073c33301ce 0x36fa0d6c6590952) (w 0x2aa40fcc91d1d32 0xba422a8976843b 0x1bb465b8f1314c2 0x14400a85ed0d26)) (q (w 0x221a137c8e30faa 0x1444b4428182d6 0x540288a38860b 0xe3602887428647) (w 0x1d1a1cec0510e89 0x14402c43a180a2 0xf3e028874a80b3 0x1d3a200c0510e79)))) (q (q (q (w 0x1d4a20ac051002a 0x2592225c01500a2 0x1cba22bc01500a2 0x5439b445b802a) (w 0x1e00a800688bb 0x1d62252c0150e75 0x1442ba44a9802a 0x12c600a8734895b)) (q (w 0x12ea26bc0511825 0x14409f44bb80a2 0x144656413f802a 0x14401644f3802a) (w 0x545f0402d802a 0x27e028809e8a13 0x33d2295c0510ed1 0x33a2296c01500a2))) (q (q (w 0x1445ed4541802a 0x1440544571802a 0x540288c288153 0x15fe00a8ce08aeb) (w 0x162600a805115e1 0xa8602880150541 0x11e00a8051008d 0x1f922c8c0150e71)) (q (w 0x144658459580a2 0x540fb459f802a 0x541cf41f780a2 0x14403f439f80a2) (w 0x7f802a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,188421),(2,8389091381),(3,1842008533760098308),(4,139101912670389),(5,1153058409979240617),(6,382846104058011673),(7,13825851550),(8,414381199201837081),(9,8560068465856640999560),(10,7),(11,981891931754954907),(12,1121524964774281385),(13,1053952271551668296),(14,16711630906),(15,123157383282747),(17,76171514123193772030632089),(19,995412629060599956),(20,83019638169685),(21,1085498367583641769),(22,2804202359321729925138),(23,75263897380731874753028249),(24,8892375605648637223070),(25,127008694264015),(26,120408738070582),(27,8228103644170304176287),(28,72544109475052479235801224),(29,7158160948402228273300),(30,136905305702511),(31,131957033492677),(32,136905305038960),(34,12396644407632502292552),(35,29319587396435601023770628),(37,11275534473),(38,13423018121),(39,13423149193),(40,17),(41,76171514195260711111295028),(42,1135026967227105375),(43,279807698138767307039261720580),(44,1842014031989407748),(45,136901614280841),(46,136904701567177),(47,9187559536327413899464),(48,129758010237125),(49,563003285574426692),(50,9298280532614346637436),(51,1121524965579645097),(54,13691617436),(55,139102851563610),(56,1008923976355536948),(57,65894279399216044856524882),(58,136904298946729),(59,123156577083445),(60,1137470049139714648391864940006532841111339012),(61,391847256133115929),(62,1040432681274646551),(63,1582216134711365682366193227472900),(64,959373385405841557),(65,136355548881003),(66,8265123229802445840438),(70,596759038729728527849284264104),(71,7822248249101296885912),(72,14647012062340782800900),(73,1117019163908816978),(74,136351925583923),(75,140754200354985),(76,616566985609860894360715313321),(77,954862087989067925),(78,855785096552456355),(79,307032101584111000490510352388),(80,13020446739),(84,255039224581506782245928886276),(86,15704498285),(88,9187293793157032804450),(90,64079857656638373778096279),(91,7932973754488771240105),(92,75264524655613615191072822),(93,873787398487720084),(98,7858821935489375084569),(102,10182836931263069331474),(103,10182981046451145187346),(104,64684910731621416945041494),(105,8855337936885220335701),(106,1121528813870284981),(107,8043600170233981837366),(110,1008923976489754678),(111,5213176025363635754041924124074120),(112,616561847343072620913102225561),(115,7896035226495579611288),(120,959370087005331609),(123,10256632915856673923090),(124,10256777031044749778962),(125,136904634491092),(126,9187446939737377677448),(128,75263491484806059574755481),(130,1062977620265361621),(131,819754096617422902),(132,968380584794800279),(134,100067638968377),(135,963859941059395735),(136,1121528264113987696),(140,9187559532472209956919),(141,56631426072623),(142,136897586749493),(143,9298280519969090273304),(144,436871705521209352),(146,69521167628621112438628501),(147,1008908579501768796),(148,1121528813467279513),(154,77681785904440981620727944),(157,8389533799),(159,20771479586613303409025472035519930372),(160,1139547610426384585),(164,633898146196772224354859106456),(165,75264155630643657657573528),(166,16980582641),(167,1121528264315855017),(168,8855491124149441855600),(169,9335137992517187444937),(172,1013427027637010588),(174,436879953401978907),(176,391859900986621981),(177,16980582458),(178,34088618950685),(179,13958435557536798704387263746931818500),(180,14942425699688890105860),(181,53332152868889),(182,27808651428806301539606548),(183,10805797016),(184,1013427027838410924),(185,1049465171914481850),(188,9445746397715199410328),(190,9187559474197087109212),(191,1135035764393869382),(193,17780270328602092265278209970992627716),(194,8855473083362519089204),(195,72544183262020521629155434),(196,1135026967227105350),(198,1008908583192756275),(201,75263897380746718159773832),(202,15704498229),(203,959367338091905177),(208,1053968770937102444),(211,1121528813870030973),(213,14429184071),(214,8781713157805254959274),(217,131952670105653),(220,117106377850978),(221,88521290514584),(222,75264155626141707432009881),(223,8265109729454964678809),(224,1121528813467394229),(226,9187325326054763888708),(228,14832083051),(234,819750801170038951),(235,128657155661922),(239,29140413947945),(240,508953492036362281),(243,10773132750418941878306),(244,56630956286002),(248,123709756711108),(249,136905372737705),(251,34155290719931214380474372),(252,9298212972024074043428),(253,1121523314298642585),(257,1121528813870031017),(258,10846928735012546469922),(259,76171514195250817655021736),(260,727939572774482331711354249224),(264,69822882502625414641688712),(266,64987622036106006844850328),(269,8486511182489721307232),(270,9298212972024073904164),(271,1139547609352544425),(273,2810232856299727161998060675945290646931808329),(275,5192891137763879500168802485051544),(276,1053959423007891510),(278,75263897371732371945357465),(279,136905305579631),(280,279256166205440019),(281,557138005300457229711450751128),(282,508960090381574217),(283,75263897371723026096529561),(290,16949563720568893953039920751840477188),(291,139104932986991),(298,120960574890179),(305,1342104577746755623),(307,138551015473258),(308,75263528355776758612803736),(309,1135039062928752751),(310,1058459173606678686),(311,4868228946184119695452655673843740),(314,1342104578082299938),(315,680077632351952946),(316,1459212463790161989),(317,12027664488512367419461),(319,8855419042366013898842),(320,6641512467010951766068),(321,1013427026294808729),(322,37782289553197740387778564),(323,671067134360961065),(324,72544035688067934771265630),(327,77380144857964065351925928),(329,1121516718034165913),(330,1135028614817333413),(331,1121496924676923499),(333,8486457099156984594506),(334,62129655570479),(335,9187559536327413792921),(336,2292167327157967500153549350010884),(337,9187541521929172852920),(338,737844302162181460226912567322),(339,32989107314727),(340,9298280541410708324520),(342,140754199945385),(345,122610177982639),(347,9445818463005819003055),(348,127558852403371),(351,131405465510039),(352,138555109621852),(353,1008926175513010230),(354,1080962875004510260),(355,62127776063529),(356,508937547909816352),(357,562984042040238121),(358,4612194978516494032937),(361,11216124826914795126824),(365,97318457409704),(366,626472923812613588726480011432),(367,18777313027335109329249156593069637636),(368,9187487472134024011912),(379,10323081994847210336873694343757227993800720302084),(380,34155954856781406968389701),(381,486447590541058127),(382,382851052866838547),(386,255039224581488759049782706180),(387,1040455223679312073),(389,16712032314),(390,103916332425365),(395,6936804533563641110676),(401,264947581558443104826602905604),(402,77380144799406823090389144),(404,119859317653594),(405,1121499673590669333),(415,819747501359177781),(421,819754098428944425),(434,589330793994064302261084176552),(438,56630687973455),(444,64079267230193384946303036),(452,968378385838825625),(453,810733705035440277),(454,1747438439814627332),(455,77380144848956864553525421),(456,563003283695018009),(457,70125113565666970448879701),(461,9187487473235683377321),(462,1769956437951479812),(463,4612167956369712259076),(464,1783467236833591300),(465,8855401025766601654331),(466,75263491502819907724320904),(469,139101912670395),(472,9298240003519054299231),(473,508963389252001877),(474,136351657132089),(476,64378878986198456652210184),(479,436881602602410009),(482,129204831092790),(483,53332421550111),(487,1823999633479925764),(488,252231819058208793),(489,6789217024539443740740),(491,75262384594547058150096964),(492,10134184023),(496,6510215199),(497,7181492294),(502,636376444459082163632461275336),(503,69521352163624641044594840),(504,14315182367881767813124),(505,1135026960448938074),(508,1053941280126369860),(511,8265096218101628436561),(512,1805985234970443780),(516,7971157823259966379557825250639876),(518,9298280527116788498556),(521,66498778720573566753120278),(522,213860246470686),(525,8486331036854419472534),(526,112163609419970),(527,72544183289049820807102550),(528,1121499673590669460),(529,7379517338497575354427),(532,51682885574723),(533,72543814300117452492341272),(537,136901680930929),(541,12027664488512367419458),(542,12027736546106405347394),(543,75264487753124319992651945),(549,217708537167902),(550,136905305579689),(551,441403896880316443),(552,1053959971824083030),(554,62129789739085),(555,215509513912350),(556,7822104087728161775669),(557,1751936541212688388),(558,1787965338231652356),(560,127558852796607),(562,1121523315238166681),(564,77379849651506592546889925),(566,8560329698827103183043),(567,32989040255001),(568,563012079788154921),(569,75264155680200847087018136),(571,60480052191273),(573,6198790603742216781847),(574,954873082366435352),(579,1486237360290619461),(580,1080983765725691964),(581,1058459725174702275),(582,2285845),(583,616563962963207331043430817842),(584,136904701305001),(586,508960088166572057),(587,68727060783189),(588,614041835974208503625103327248),(590,1040449723704877209),(593,436881603206488095),(594,1823994135250616324),(595,6863008512681051496473),(596,279803768318201326599764410372),(598,237712598388891330329757057028),(600,216060678782980),(605,4612194977966671077380),(607,75264487662990744390901810),(608,5192891137763879473142256918266005),(610,127558852665547),(613,8855491125252241866918),(616,53332488708121),(619,14499577742232557813764),(622,72846340749794557503545480),(623,12396716465226540220488),(624,53881774465043),(625,72544035688060239264022630),(628,72846488485888830205403332),(631,58829375463459),(632,1121522765750771865),(633,4612014810339660210180),(636,1040449724912836771),(637,1135039059707355190),(640,8265096218100487651410),(644,1787979085415464964),(645,1135030261601239073),(651,562980743304069156),(661,4612149942521160179716),(662,213862461562910),(669,76170148739824210112299061),(672,213861655527428),(694,1121519465001287848),(695,75264155626139508274430105),(696,225328059175747842285173432324),(698,34155032438489284604035076),(700,68725584339003),(702,574473997863792153206343409672),(703,119989503572968293127348228),(705,824258248953856148),(708,2292184663154700456853418486865924),(709,139103322218668),(710,139103053717676),(712,13958232743344887075583355979930157060),(713,9187564043225374572725),(714,17115717207659887223258626933163048964),(715,508960090381426713),(717,990909029768831124),(719,970194041381436912129270509420465324856410116),(720,1080956277062328373),(731,136905372541112),(736,9298194941131548328060),(745,481935193612443703),(748,9187559539625948684424),(749,136351522463805),(750,138554572759149),(751,136905304703000),(756,76170591758967934468964425),(763,75264118597542821405933727),(764,60480052076579),(765,3800358079344857653273),(773,633898146602663654818626011310),(778,819754096617463862),(779,123710025162926),(798,9298122893429356421191),(801,57732997076640522871013512),(805,463920795237392457),(807,279253966779727917),(816,62129789820973),(821,136349642858551),(829,76170148956027783652507772),(830,1008926177526276180),(834,138554573168874),(835,7382818854),(836,7584178217),(838,9187518997331482943641),(842,100616455331999),(847,98967321255961),(851,1135039060043432060),(854,132507192058014),(855,9298194960925039591548),(858,70124486763725866201800840),(859,8043744248586941710409),(862,136905372401833),(868,8855473103156010352730),(875,8892380105951139299488),(878,123709488029855),(908,77380144848953015792959657),(909,4169428084752130941001),(913,98967322034233),(917,1135024768069632083),(921,1139547610023387289),(927,94569275646117),(932,76171181973689311363891225),(934,3186967),(938,382838957232504857),(939,3186987),(941,1121524415822520373),(942,1121528813467394217),(944,3350805),(945,3219749),(952,328801260268757017),(953,3219755),(954,1135044010329055416),(956,15952379017738504635807383276040265762),(957,3219787),(958,119861130461267),(959,3252519),(960,1080983765725798490),(961,1121528814138876102),(962,1139534415078531225),(967,9445746396615687733397),(970,968374537346662553),(971,391845606932799513),(974,3187015),(977,68726054101069),(978,8265096210409543893088),(979,1085494516071702697),(980,17613853160288775911932482322849480708),(986,990909029500231852),(987,1135044010328907945),(988,968378385771700377),(989,68725584339017),(991,1024045),(992,47834258989081),(993,101167217483883),(994,53332488675408),(995,136905372377257),(996,14295867540),(997,51682885427225),(999,1085496718316200105),(1005,508967237542551593),(1007,6107619350),(1009,4899495972),(1011,3136275286093304504340),(1015,123709353795741),(1017,75264487748615771623170200),(1019,8302034753246813479063),(1021,1044962119492493478),(1023,139104396091548),(1026,10256777031044749778965),(1029,1044962119492493475),(1031,1044962122244219075),(1035,1121528813870047413),(1037,68726389317673),(1039,56628808704041),(1043,508939747201572905),(1045,136905372786872),(1047,32988906012713),(1049,3959857193),(1051,136904701452472),(1053,828761848514101396),(1055,1080962873796493353),(1057,495452590168531017),(1061,683368291341603338520738627608),(1063,69521499606955797754609766),(1065,508965588677959753),(1071,136902687924377),(1073,563012083009724489),(1075,113262516822174),(1079,1116993324109840424),(1080,72846303932862655343345815),(1081,1004407182790541471),(1083,8634112170970813104212),(1087,10133889077),(1195,62129789821002),(1197,117111143178393),(1201,118210789040281),(1205,1008922878186094661),(1206,127008492937417),(1207,8389492789),(1208,8389533749),(1209,7822104087728833134676),(1210,11073847394),(1212,8560329704325131124887),(1213,62129588461606),(1214,3800308533151081578537),(1215,3210012722792375926809),(1216,120960573808661),(1217,8264952076524132671509),(1218,72544035579927663953559644),(1219,13221249060),(1221,68726859587658),(1222,1139547610023272601),(1223,62129789820970),(1225,1135039062929473620),(1226,279256165937225753),(1227,53882177364018),(1228,7248601124),(1231,1135026961187086431),(1233,136905372786913),(1234,1121496924677259414),(1235,50033483874324),(1236,1135039062929375304),(1238,127008023060630),(1240,6912770084),(1241,56631426146377),(1242,68725987041340),(1244,14428987415),(1246,843781),(1247,824258248953872534),(1249,1040432681274646678),(1250,14499483149046451929092),(1251,68725987041339),(1253,120960574922947),(1254,8389361723),(1255,1121500773102297238),(1257,6912786470),(1258,76171514123193772030501000),(1259,136904701190297),(1260,508960090515644448),(1261,122608365781166),(1262,136902688022697),(1263,1085495069049020623),(1265,120960574922953),(1266,140754200436937),(1269,47834259382345),(1270,140754199961781),(1274,8389533755),(1275,1040432131384615062),(1277,508946892819038233),(1278,136905372803077),(1279,136904835670021),(1281,819754096617291830),(1282,7584145446),(1283,7382818886),(1284,7584145478),(1287,495454789795766345),(1288,136904768413877),(1289,8389533788),(1290,1035941177416278213),(1291,62129789829167),(1292,13355589735),(1293,136904768397465),(1294,140754199945369),(1295,463924093772251209),(1298,32989107363845),(1299,139104865747039),(1300,2693476858882863341588),(1301,2693463348083981230100),(1302,436881602669518873),(1304,53332421550148),(1305,1085495069048692899),(1306,70126220762173494508462216),(1311,8389361717),(1312,8389484636),(1313,463922444504809545),(1314,414377900465627161),(1315,47832447205401),(1316,1040435979809530006),(1318,32439284441120),(1319,7181492262),(1320,508960089911664710),(1322,34088551882774),(1323,508967238280945737),(1324,1044962120969011358),(1326,30790016974886),(1329,7584178244),(1330,127558852591727),(1331,30790016999462),(1332,53881573171255),(1334,8389484604),(1336,9298140907827865813077),(1337,7181344845),(1338,463924642386993193),(1340,9335137998564702724284),(1341,1139533315634217118),(1344,4868335444392526574082664338669728),(1349,1121499673590669476),(1350,508953492304863273),(1351,1008926177526521949),(1352,508960090515644441),(1354,1044962120432017571),(1356,8265105231896812158996),(1357,1153058409375244457),(1358,508960090515800137),(1359,62129588052009),(1360,8560226109437798056007),(1363,50583374045252),(1365,50583239802953),(1366,62129789829161),(1367,423386199232012313),(1368,53332622934041),(1369,7248601156),(1370,50583239729172),(1371,508937546970218504),(1373,463922444504834121),(1374,4612122900030594408473),(1375,34088820318234),(1377,1035920281661481000),(1379,270246767524986921),(1381,56221766037654591100428340),(1384,53881573138485),(1390,9297969753449839779908),(1391,59380540547113),(1394,62129588461638),(1395,102266796671027),(1396,9187446923243293974664),(1397,8265105198911329108054),(1398,1135044011403051232),(1399,68727060914268),(1401,1053965472469172319),(1403,1004412131129745566),(1405,60480052453449),(1407,1071984270166646959),(1408,1071984270166532259),(1409,1008926177526521909),(1412,563012082741190729),(1415,1135039062929211444),(1416,1135044010328891561),(1417,563012082002993225),(1420,62129319895113),(1423,91816133935174),(1424,1135044010328793241),(1425,270248416993779748),(1426,131954214576300),(1427,128656686538949),(1428,15705358435),(1431,132507057873052),(1432,50583642480708),(1433,32439351566374),(1434,59380540809289),(1439,112712626946228),(1440,436896998114320416),(1441,508939747201581097),(1442,60480052314163),(1443,1040435979809480854),(1444,32989308706842),(1445,1040435979876753577),(1447,136902688047273),(1448,12684599404),(1451,7896161310237211942935),(1452,121502545199136),(1453,68726725288027),(1454,1153058407294771353),(1455,1044945623596015687),(1456,1053958868621434964),(1457,436896998315450393),(1458,671069333585567794),(1459,50033617985561),(1461,981901275388715101),(1462,68727060914229),(1463,968380583385489559),(1464,51683154124870),(1465,6107619398),(1471,436883252742365209),(1474,58829979689010),(1475,100065759141929),(1476,100066833662009),(1479,3468397745861227175958),(1482,7248633924),(1483,68726657818665),(1484,131957100691567),(1485,508966138702258250),(1491,1135035761172521014),(1492,68725584339004),(1493,562982392772878384),(1495,968391030960472212),(1496,279255616248537126),(1497,119861129519199),(1498,123159933796447),(1500,126458199302230),(1502,126458065084500),(1503,53332018872397),(1504,139102851514458),(1506,139103254167648),(1507,139103254110304),(1509,53881573171253),(1510,140754199961753),(1511,1080990369439408224),(1512,900812292035010632),(1513,140754200355017),(1514,119859250413631),(1515,119855089795162),(1516,562980743304069140),(1518,139100301377588),(1519,8855491120853054718038),(1522,1135009372759720060),(1523,8855446063963777990768),(1524,16980574314),(1525,53882177380402),(1526,441402797100326965),(1528,58830784970802),(1529,68723168157716),(1531,62129789599785),(1532,8634085132879434408032),(1533,508940846780317737),(1534,436900847008981065),(1536,88521290481813),(1538,122060220588185),(1539,7858754358953634054180),(1540,963877533245440151),(1541,76171514195261264558989481),(1542,53332421550153),(1546,436882153163653145),(1547,1085496718383702214),(1548,51682885541955),(1550,1117010361909420082),(1551,123709890928812),(1552,16644915299),(1553,1040449724912951449),(1554,436883252675256345),(1555,981901279079587892),(1557,53330273804313),(1559,53332153114646),(1561,1085498367583903945),(1563,382836756598431752),(1565,1080990366486618164),(1566,954855487563456596),(1567,123160000020576),(1570,68723436593193),(1572,51682885197843),(1575,67707741942652379801518166),(1577,136355147202671),(1578,51682885148691),(1579,15052921508301967499330),(1581,981902378725433398),(1584,136905372278937),(1586,8389091373),(1588,563003283695140889),(1589,32439351566358),(1590,69521130672074322757730360),(1591,98966449619093),(1592,1071983718196240559),(1593,53332622811168),(1594,3579091738697908314141),(1596,1342130966160039973),(1597,139103322153108),(1598,128106796474565),(1599,6912884786),(1600,62126366826537),(1602,51682885673030),(1604,56630956449842),(1605,120960574906568),(1606,3800308534800416170025),(1609,62129588314185),(1615,138554573168859),(1616,423388948615307290),(1619,1035946125218586774),(1620,1085496718383702182),(1621,4665484103397357041798155862425641),(1623,680074332206211092),(1626,1121500773102297254),(1627,5503361059),(1631,562980742968352793),(1632,382851052867067929),(1635,9187564030580252770440),(1636,959370087072440473),(1638,981901280421765192),(1640,56630956449865),(1641,55617339931267281554931848),(1643,1724175665335251888982071854546948),(1650,508937546970218532),(1651,140754199847065),(1654,1085496718316462281),(1655,136905372737737),(1656,623997044287593795017282060412),(1660,7584178218),(1664,136904701313193),(1666,53332622876701),(1668,508960090045980749),(1670,2287648496959042740265),(1672,34088551882790),(1673,68725584338997),(1674,68723168157737),(1676,8043739782374401204373),(1678,8486511180289757937703),(1679,884741),(1683,9445818456959444811977),(1685,3691323427),(1686,136904701288617),(1690,1053968770869878868),(1691,120960574726297),(1693,846777897163497635),(1695,508960088367898649),(1696,68726725238869),(1697,68727060840516),(1698,14462751801482010001480),(1699,68726725238861),(1700,279256166004154393),(1703,136902688039081),(1704,76472675617394961736442004),(1705,8389492795),(1706,7379526384184972222614),(1707,123709353722004),(1708,47832447229977),(1709,8781690628810659405990),(1710,855784546662473897),(1711,136904768413849),(1713,6912598057),(1715,270246767659229204),(1716,103914654646424),(1718,1040435979809628329),(1722,1071983719337189542),(1723,8892371083904719020190),(1726,8228216240208503824550),(1730,563012083211132969),(1731,1139527815861182617),(1732,1135039062929227830),(1733,508967238213836873),(1737,8191322743263917785246),(1738,136354475982943),(1739,8855473093253559672903),(1740,1080992568865325094),(1745,1035951073959657567),(1746,1135030265761988703),(1747,9298194940031231033412),(1752,1135044011402985656),(1754,1117005970104869047),(1755,77682819084254640201965721),(1756,7822176154120037957716),(1758,131957099831356),(1760,13893099706),(1761,1135035764393869423),(1766,69521499606954696363524158),(1767,1135039062928982040),(1769,1135006073419169829),(1770,9298167921732807360636),(1773,3959857178),(1778,138554573144173),(1779,1135039062929490006),(1780,1135039055815073860),(1781,810731499501805592),(1782,47832715681817),(1783,138555110064358),(1788,11073847364),(1789,1049456374747553989),(1793,138550948364351),(1795,99517682000020),(1796,9298239979326845288572),(1797,62129789820969),(1799,8634112172070324731990),(1803,1135039062929571936),(1804,126456320278591),(1806,1080995317913739438),(1807,8634112164373743337544),(1809,12483739711),(1810,1080992565644075062),(1814,1117019163639373865),(1815,106663500767381),(1816,6863008503882072891417),(1818,98967321255991),(1819,69521130789177803707940946),(1820,3800470679781305147433),(1821,846777347407683748),(1825,11208056935),(1828,1080966177231274096),(1830,69521167687169557600305304),(1832,8855473075661239574630),(1833,76170960720856716464554090),(1836,102266662002749),(1839,9298240005715124355196),(1840,1035927976698961979),(1843,9445854494003337691289),(1845,8855473100956046852167),(1848,9298240003516235317372),(1849,524942798422984821012014022712),(1853,131953878605916),(1854,860288694569083016),(1858,8523323606392395554974),(1859,127008559980710),(1860,62129655603248),(1862,9297969753449839738948),(1863,9445818463006825767088),(1864,954862088324022309),(1865,1080962874132111419),(1867,846777347407716521),(1868,138554169589859),(1869,126455917600820),(1872,8634112154477198655547),(1873,8855256902879259975739),(1874,8855473085561676562544),(1879,1080992567657357396),(1882,77380144848956864553386152),(1885,1135039063197548668),(1886,59380809244745),(1887,72544183262020524447711326),(1889,8855491124148501856358),(1892,76169189383016742027436057),(1894,1135039055815106663),(1896,9298240005168388858069),(1898,1139547610023387317),(1899,495455339820146730),(1902,6641584533402626654260),(1903,1080992568865783878),(1905,633898146602654643769402818728),(1908,7379382229958327230517),(1910,8855193828844842573879),(1914,14832083003),(1916,6715371480007026475030),(1917,136904768299161),(1920,7896161326734449999931),(1924,752701396096126923164906487840),(1928,68727060914217),(1930,8855491125252242129094),(1931,7584178250),(1933,1008926727282835581),(1935,1044962120968954014),(1936,62129655603274),(1938,75264192600716090231300265),(1941,127558852419759),(1942,127558852796623),(1944,138550679928895),(1945,8892375605648972603550),(1946,1121523314298626201),(1947,64080447821814102357688404),(1950,139104932921569),(1953,140754200109225),(1954,8264979114618329497687),(1959,279255616248520752),(1960,594281345077744705445953872008),(1961,436883252742389789),(1962,8781690621113876734121),(1964,138555110015085),(1967,373832857959227418),(1969,8265105175822188937289),(1973,8634085131779922862176),(1974,7181320242),(1977,136353670561861),(1979,900803494867959841),(1981,67707668128637988081483835),(1982,1153058409308135593),(1984,75321915809860),(1990,1135030266031145053),(1993,1135017065582338117),(1994,8486502191234996043973),(1995,3691421718),(1999,1135035763588440154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473764 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e600a805100f1 0x16ae00a805119ad 0x10220b3c05102cd 0xfc2204c051002a) (w 0x14417b43f180a2 0x1444e242f7802a 0x15e02880568b5b 0xb7e00a805105bd)) (q (w 0x60e02880150305 0xa1600a80510509 0x5a224cc0510931 0x54048405180a2) (w 0x24ac5f988c2802b 0x4cc0d183ea8123 0x10541c6416981c6 0x16fe17b8a048b77))) (q (q (w 0x3d4a2e2c45b0719 0x117422545cf872a 0x180e3bf844a8bfb 0x152c284855b0741) (w 0x7d4343460d8a9a 0x29b44aa461b8666 0x20e041894c8c3b 0x20a311c0ad0e19)) (q (w 0x12f45cd4083807a 0x19a62fa86930c22 0x3a0d4c1a90ae9 0x19ce4ef86ad15fe) (w 0x19d6378872900c9 0x13a233fc5ad08ad 0x13a62c786810832 0xa0645d82811185)))) (q (q (q (w 0x1472343c2610ae1 0xd7418b468f8102 0xf34076818a862f 0xe7421d8139034a) (w 0x1eac3d6879d082a 0x1afc1678493008a 0x12f434986c1053a 0x1c7c18b413987ea)) (q (w 0x3e520c5c0d90b1a 0x36dc50e429d8b86 0x87c4ee8e6a862f 0x11ac1d2435d829a) (w 0xe961b086f70832 0x329a116c5b70459 0x147428c80bd195e 0x12bc63e8214879b))) (q (q (w 0x2042fb8c08842b 0x14dc0cf8af68833 0x10ee29a89a5139e 0xfb2249c749113d) (w 0xe4445843ed8e02 0x12be4a48939112e 0x30040c8818f0661 0x97c12e81828bef)) (q (w 0x82630182088d2f 0x26b431586ab12f1 0x25f2301cc3312da 0x1dfc1024345868a) (w 0x73c15542058896 0x197c52b41cd839a 0x24c44968933007a 0x1ac650989328557))))) (q (q (q (q (w 0x1bac5a7833917b1 0x24b2359c0c90a1e 0x8843f48f3d008e 0x1acc49b863b08a6) (w 0x1b1e6498bc08d67 0x3243598ab51201 0x24cc584892e8d67 0x1acc46287c71a5a)) (q (w 0x1b4c4ee89008da7 0x2402369c6b3118a 0x23141af8b4f0d8e 0x1b4c49b806f0d66) (w 0x1b4e4298bc08d67 0x24ba36ac16b11b5 0x24dc36cc13b1a02 0x4a449983630dc7))) (q (q (w 0x224c4c686b31126 0x6ac54e470b8d66 0x6ae38d891f14a2 0x24040d589d7125d) (w 0x1acc449806f10be 0x17a20d5c70b125a 0x17a638581ab0a0e 0x224c2f4885f1201)) (q (w 0x2c4c48045e98d66 0x28fc50d88c48e17 0x6ac49b86b31126 0x6ae2f489330c6e) (w 0x24b426d8bb50b95 0x17a649989dd1202 0x24cc2f487250dc5 0xd7c35e82ad06be)))) (q (q (q (w 0x24dc36c8932855b 0xd7c156821f0f8e 0x2402156c1ab1222 0x124449745e9969e) (w 0x236c1ac85e91632 0x2c6449746b382d6 0x224c1b189d70bd2 0x87c496891f0d66)) (q (w 0x24cc35889370e4a 0x24da358c1ab1222 0x2314358814d147e 0x18dc37842ad855a) (w 0xab437846b1855a 0x1ac42cb89328d67 0x339c4498f431202 0x17c35b46bd855a))) (q (q (w 0x18c449786bd125a 0x240435889330d66 0x6ac48882ad1e86 0xb8c523891e8357) (w 0x18dc46d88c500be 0x1bd4378835906be 0x25bc46242ad9e86 0x19b409d892f1a5a)) (q (w 0x1ca43928933126e 0x236a156c92d055a 0x2f43db86b197e6 0x154c10f851d126e) (w 0x1ace15685c90356 0x10c435bc1f513a5 0xd641dd85e9065e 0x35641cb88db16fe)))))) (q (q (q (q (q (w 0x247c156814d126e 0x353c36a46bd8d66 0x24cc1568b191202 0x1af6359891f0d7a) (w 0x247c156c6d50559 0x1af449784910d66 0x1af66f6801c8d67 0x1acc36acd2d1189)) (q (w 0xab41f7891e8db3 0x44c0d585530db2 0xab635988c513ba 0x87c3e38781126d) (w 0x277436486d9925e 0x9a2364c6b3118a 0x18dc35a80810d6e 0x1b6448f84310d92))) (q (q (w 0x1341af85e9055a 0x1acc462811313ba 0x261c29046b5925e 0x17b435a858303b2) (w 0x23140d58553125e 0x3d422c1c2ad0d66 0x18c46b68a350562 0x13415685830406)) (q (w 0x1acc462835f13ba 0x87c49b42ad8226 0x17a458c813b123e 0x24cc4eb892f06c6) (w 0xab44498efb0c6e 0x1be41ac86b0855b 0x2a6c44988c50192 0x24cc31b87290252)))) (q (q (q (w 0x3e3449b89110276 0x25a2c1c2ad0356 0xab40d58f8d0e52 0x24da04bc583125e) (w 0x1b5404b893312e2 0x1ba04bc583125e 0x24420d5c0970da6 0x25c03782ad0d8e)) (q (w 0x17a631d89010b07 0x23120d5c1ab125d 0x8843f4804713ba 0x2444480885f1126) (w 0x24b40d5892d055a 0x6ae04b85e91e7a 0x6ac3188f3d012d 0x16942d382de8bd3))) (q (q (w 0x170c2668d5a8b4b 0xe4299819d047e 0x247c5a784430a6e 0xab448888db16c6) (w 0x24b40d58631029a 0x240442f88930bd2 0x6ac24880970b06 0x25e617891e8073)) (q (w 0x3e3439680d500e5 0x2f5469f41ab8efa 0x1bc37f8039115a 0x172428386f30356) (w 0x6ae0fd88930c5e 0x8fe01c8d3f1159 0xeec19b81f519c9 0x3e34071806f047e))))) (q (q (q (q (w 0x2314039809703c6 0x224c0d5833906aa 0x1df401c88ad03f6 0x1622039c5c90a0e) (w 0xa430d40978d26 0x1fa404b88c506aa 0x1bc3498039115a 0x1bfc13f4029925e)) (q (w 0xa42958936812f 0x247c3f48073125e 0x103c03189368053 0x1bc5318bc080c7) (w 0xa4480840f00c6 0xe404b4029923e 0x12544564063829a 0x7403788930072))) (q (q (w 0x18c37f802f0dfe 0xca2014c0290b92 0x231400e83550f86 0x24dc7c68a3f139a) (w 0xa62e485070052 0xe449982070e15 0x24dc28385c91f1a 0x24c41c3830a80c7)) (q (w 0x24bc23b869d0e22 0x28fc46280630b26 0xa446d8039115a 0x24dc28385c91f1a) (w 0x22b434489308053 0xa437d806f0072 0x22b43448bc08053 0x172415540638072)))) (q (q (q (w 0x101422f40738d76 0x10c38685530a32 0xe445680fd1126 0x40204bc4db0cda) (w 0x4fc44940fd837a 0xb1c34c82cd01fa 0x1fa404b8bb514ae 0xa448885c9115a)) (q (w 0x24dc09d892f0cda 0x136c01c804f00c6 0x240403987031202 0x1cb44b88bd3118a) (w 0x18c49b813b125e 0x236a031c5c90d76 0x22b434e829708ee 0x24bc19480738072))) (q (q (w 0x1bc49b8933034e 0x3e7c4b7409780c6 0x24dc04b88c50e06 0x22b204bc06300de) (w 0x25c00e80390722 0x3f6031806f126e 0x3f444983610459 0xa448885c90072)) (q (w 0x7400f80631266 0xa62e48039012e 0x24dc01c8b971159 0x2ab2031c6ff1262) (w 0x24bc4d18933007a 0x24b401c88ad00e6 0x1bfc7cf89370052 0x18e03188c51262))))))) (q (q (q (q (q (q (w 0x24b450e87290911 0x18a039c9370052 0x1bec49b40638e06 0xb445568bab007a) (w 0x22b44f688db170e 0xe435d827f003a 0xe1c5fd409780c6 0x2f54392834d126e)) (q (w 0xa449688ad012e 0x44c0318039003a 0x24dc1c38072812f 0x25c4498a1d0e4a) (w 0xa4496803904fe 0x1ce35d8063003a 0x1cc336865d17ad 0x70440f88da80e7))) (q (q (w 0x7445689a3125e 0xe4039893300c6 0x2312014c029125a 0x1bc49b8029188a) (w 0x7401c88ad00e6 0xa2c129402980c6 0x1c3cd403984a2 0x11d2031c1dd04f2)) (q (w 0x315a037c44109ca 0xb9c1748609000e 0x111424540738dd2 0x240c7b18938812f) (w 0x2ab452b88a681fb 0x86c1b18f44827f 0x1c045368af28357 0x7ee382801d070e)))) (q (q (q (w 0x1c0410dc0ad1aa5 0x1712116c705003a 0x2ed2061c0c30196 0x1c0c47d41fb83f6) (w 0x75615a81d4847f 0x9463828ec90039 0x2a72129c30701f5 0x9fe4a08f8d133e)) (q (w 0x3a62145c6a717c9 0xb8c6038833047e 0xce41b088d11ba6 0xa5e47388b90dee) (w 0x15bc14b86290515 0xaae3818e988517 0x170408086351ce1 0x397a145c28b052e))) (q (q (w 0x4d414bc2a90e06 0x18bc314804f0e5a 0xa2c5e6835b1abe 0xe9460f851a826b) (w 0x13f4297863d0eea 0x2694495805501c6 0x20ec0f681d30f2a 0xa4c06c81970052)) (q (w 0x4d44a4828b06b6 0x18d4150895283a7 0x2502150c80108a6 0x243431f8729143e) (w 0x22e449584fd0542 0x219a150c0291292 0xe242648333033e 0xa8460289630206))))) (q (q (q (q (w 0x2f341ad8d5f0a0e 0x374c46881350516 0x1ca46ea413583a6 0x1c1409a42a19c12) (w 0xa2c5e681d30542 0xa7c1f686ae826b 0x339c77d863710be 0x339c396813513ae)) (q (w 0x4d609a8efb0c6e 0x2bb20e9ca1912c5 0x114c2e4844d0c7e 0x17c31e8a068517) (w 0x9ac229828b1c2e 0xd5472f428b9292 0x1c0434282a31ce2 0x153c0b942ad889a))) (q (q (w 0x284403087050a32 0xab409a80650d0a 0x1c1470440618e02 0x1cb47a1406180c2) (w 0x26a4156806102e7 0x1edc03240618516 0x18409a86af00be 0x29544dc8a068517)) (q (w 0x3cc41718beb1256 0x114c6a7805311ce 0x25242f6826b0516 0x1eba145c0610052) (w 0x28b40b2804500b2 0x12e4381801d1c06 0x1b143388de50cde 0xb441358801155a)))) (q (q (q (w 0xa2c45c834d12a6 0x9ac5038135113e 0x17c57640599292 0x16422986af0c7e) (w 0x1ea02cc28b00c2 0x124446888e71e62 0x16409a889f1a5a 0x1af444f40619256)) (q (w 0x24ac38188e7026a 0x2ada03dc0611d76 0x2434134804303ea 0xd5441d88370102) (w 0xd3403d82970296 0x22e402c8135113e 0x374a030c95300c2 0x17c39689fb13da))) (q (q (w 0x22e409a889f121a 0x176402f806512a6 0x18402c81350096 0xa2e02e805e80f7) (w 0x18403d863115da 0x4d433a405980b2 0xc64030c0590c52 0x2f45ac852080f7)) (q (w 0x243430484051456 0x8846e988d11b4a 0x1ec473850b102e 0x227c02c89a31282) (w 0x20cc47d82ab026a 0x239c02c881711a2 0x3064039429780f6 0x1ba43048607093e)))))) (q (q (q (q (q (w 0x1504304407388a6 0x2fc663838d080a 0xbfc18184cf072a 0x1cc2e88c7303be) (w 0x369449582970a0e 0x205c468869f1ba6 0x12c03d88e70a16 0x1644d189410442)) (q (w 0x1ce4008135113e 0x101428f80bd1455 0xaac06f890d0c12 0x23ec03986f10dee) (w 0x142c4688dd31066 0x12c03d88e7102e 0x18a409a889f0442 0x182039c0591346))) (q (q (w 0x1cc45c40618922 0x101456e406180c2 0x16431a8cc71422 0x4d402580611292) (w 0x48c4c0877080e7 0x1cc486863d0086 0x17342e88553099e 0x252428585a30a4a)) (q (w 0x1edc45c834d00c2 0x1ce09a889f0b92 0x142c0308b590799 0x17243db88b9069a) (w 0x4d444f80731256 0x14d4071812080f7 0x2434021807b0b32 0x1edc45c8135113e)))) (q (q (q (w 0x1ce039892b0b92 0x27941508705133d 0x1643db86351422 0x2d7c2e8407b8b92) (w 0xa8403d870302fe 0x142c31a89e51422 0x1643db81350096 0x1ce03980610b92)) (q (w 0x252472684051361 0x27940e08dd3026a 0x2504394800b00c2 0x290a03dc05900e6) (w 0x7c4014805509fa 0x1ec49589b1080a 0x27940058dd3121a 0x1cc4a087290382))) (q (q (w 0x2e030894900b2 0x16409a86370ce9 0x38e445c40738016 0x25242f6892b00e6) (w 0x1ce00588e700c2 0x239c2f68a751171 0x161411984251292 0x2c03083ef00ca)) (q (w 0x18dc4868073026a 0x2c02c81350cea 0x4d431a867480c3 0x2e030800b00b2) (w 0x3ec2f689970051 0x166005891d1292 0x3247c989a70051 0x2c48e8061913e))))) (q (q (q (q (w 0x741c0899480cb 0x227c79880650e0a 0x1c0475d406591ce 0x1ee00580d500e7) (w 0x115c4cb82fd0961 0x180435f40bf89ee 0x1a642698a6913f6 0x6940758b8e81bf)) (q (w 0x343406f80bf0b5e 0x2fe27b834305d6 0x22e403d8029047e 0x35469689531d76) (w 0x3e4c400806511a2 0x3cc4486800b123a 0x29c2032c8e7113e 0x9ac37684e10b7e))) (q (q (w 0x17b4473880112a6 0x3ec01484f71292 0x16203dc00b123a 0x1f1c03d40df85c6) (w 0x1ee06f88d11172 0x1432090c8e700ca 0x17ec61b802d0aba 0xbbc09080431362)) (q (w 0x3ec01484f700b2 0x227c1a180651292 0x2c48e8f93121a 0x28c44a0405991ce) (w 0x287437b863f0e52 0xa448e8f9306c2 0x8846d3800b01f6 0x2c48e80591f26)))) (q (q (q (w 0x1f7a032c8e700f6 0x24ac1a082d102d2 0x13c473829f1e62 0x3544a983610442) (w 0x16446880650016 0x254c486853d04fe 0x2344032800b01aa 0x3543808cf080f7)) (q (w 0x1bdc03d89370016 0x19402c88d106c2 0x78c373860880f7 0x7d419e8a668243) (w 0x254a091c6291952 0x4840fc812303ee 0x3e4c400807b03c6 0x194473800b123a))) (q (q (w 0x1ec4eb88b880f7 0x6202cc05900ca 0x9fc4a940198e02 0x3ec40b807280cb) (w 0x16424880590016 0x7e2039c00b01f6 0x1cc00c8dd30e02 0x3e4c1e940738016)) (q (w 0x2474039802909ee 0x1641ac8e990016 0x2474039806080f7 0x18603d88d10016) (w 0x24ac03081030c35 0x24744a48dc30c96 0x1cc014890d0016 0x164248805906b2)))))))) (q (q (q (q (q (q (q (w 0x253c6e9821c80c3 0x37a203dc00b00c2 0x2c48e8f93102e 0x1ee03d894f00b2) (w 0x5d475d81c10135 0x2ba420d813101c2 0x13c02c835b0206 0x1ec4a4864b1256)) (q (w 0x1cc014890d00c2 0x19ea03dc00b123a 0x3a64030807b07ae 0xa427b80591f26) (w 0x186005891d00e6 0x3e4c4a485ed07a5 0x2474039802909ee 0x1ee02c83550016))) (q (q (w 0x3e4c18980bd0a21 0xa41aa891d09ee 0x26e02c800b00e6 0x124404d81d90925) (w 0x1ee02c807b102e 0x227c03d8cc111a1 0x1cc01484f71f26 0x318403dc00b123a)) (q (w 0x192c14f892a8137 0x12444a4809b00ca 0xa4486800b123a 0x26e02c807b00e6) (w 0x17cc06183470fcd 0x2a3430487e303c2 0x24747c9880112a6 0x30e48688b90016)))) (q (q (q (w 0x32144a484250f05 0x243449580551576 0x184039800b123a 0xccc73e8af680c3) (w 0x40c1c48963180a 0x13c6e980c300c2 0x16403d835b0136 0x88c4a4406191a2)) (q (w 0x2434005891d01aa 0x26c027807b00e6 0x1502061c05900c2 0xe341e9851118aa) (w 0x784553855d0ac2 0x19414f892b00aa 0x26c45c80c312a6 0x13dc03d835b00c2))) (q (q (w 0x3e4c02c80730052 0x2c48e8801121a 0x186766861a80b3 0x3cd420585f11d19) (w 0x1844a4843d0922 0x164229891d06b6 0x4541f540618016 0x7342d58511022e)) (q (w 0x150434d83cb0dda 0x1f04074857508ae 0xc6c1f24065871a 0x29a43768ad1013e) (w 0x3cc07a85410aea 0x227c03088e71e62 0x2474400838d00ca 0x624005872b12a6))))) (q (q (q (q (w 0x24ac01487df01c6 0x56c2a440618f3e 0x2a9a032c5610a1e 0x2812039c4110aba) (w 0x254c4008ecd00ae 0x102c2f8860480af 0x19c402b843d00f7 0x164229879f00c2)) (q (w 0x154032818912a6 0x24ac01480730e56 0x2472030c00b123a 0x142a03dc00b00f6) (w 0x15542e6872d16ba 0x1b0c45c80450b92 0x1e743d58a65155a 0x2524317807b087a))) (q (q (w 0xe7433882cf00ae 0x164229880100c2 0x1940c4842512a6 0xa4039872b00aa) (w 0x116005891d1256 0x164248885f0819 0x1545fb88b880ab 0x1a6421c84b91292)) (q (w 0x24ac4a98189008a 0x239c74c8ad0808b 0x6410382a880ab 0x11402c80198e0a) (w 0x177456f40458016 0x234445c89491c12 0x1740058059040e 0x252202bc04500b2)))) (q (q (q (w 0xb8c19d8c7f091e 0xa427b88e71e62 0x2344005891d04a6 0x164022805713ba) (w 0x11602c80571a9e 0x239a02bcd4f00b1 0x2774468805701be 0x1cb45e9405780b2)) (q (w 0x374c17c89b080c3 0x15c0148f8d040e 0x1844a480fb0762 0x2c48e8953008a) (w 0x357c473404580b2 0x18d4005853b05c6 0x19d202bc059008a 0x18d44688a111436))) (q (q (w 0x15a039c059008a 0x3e3448e802909ee 0x15e039800b01f6 0x375402b8bf104cd) (w 0x247401484f71292 0x1cc17a800b01f6 0x15c522811e80af 0xa427b805900e6)) (q (w 0x2c07d8f8d123a 0x15e02c804519de 0x9440148f8d0021 0x15c06a88d1123a) (w 0x464a080450016 0x164676846500a9 0x2c02b80d511a2 0x156008889f008a)))))) (q (q (q (q (q (w 0x23ec3828f8d0725 0x247402a892b00ee 0x15c06a88d10c6a 0x1644a080450016) (w 0x2c02e872a80ab 0x3692005c05700b2 0x15c02c859912da 0x15c42f805480af)) (q (w 0x164008889f0016 0x2e02c804519de 0x19745568a691145 0x2ca427e8ea51d42) (w 0x347c09c88848023 0x3b7c78b865d0d12 0x1167528ea11ca2 0x1a2429c80e31df1))) (q (q (w 0x3a8c5048ea1084a 0x2514344894280ab 0x1142cc80551162 0x7401e8011083e) (w 0x17240a686ff0df6 0x18ec37e802908a6 0x1c9437a83391e7a 0x1bfc16e40118282)) (q (w 0x3cf431d87250dea 0x4600580111daa 0x6140a681b302c5 0x4450e8733029a) (w 0x1c940a08f3d0c76 0x20fc5ee40118016 0x53400e875b1142 0x3cf46738a1d0dfe)))) (q (q (q (w 0x1160a687251cce 0x121423f825d0b89 0x15e13b853680ab 0x249a02cc6ff0015) (w 0x17bc25f805f17d6 0x53437e894b0052 0xb9400580110df6 0x1ce02c801d0702)) (q (w 0x245a03bc75b1e79 0x1bb427b85451e2e 0x2ca403dc2e51bb6 0x1bec37e802900ee) (w 0xce45b24077803a 0x1dc2c386f50a3a 0xb94005872500e6 0x1ce02c801d0702))) (q (q (w 0x27b4493811911c5 0x5340228587044e 0x238a03bc7250dfa 0x1dc48c89ed0ba6) (w 0x1bec37e894b0052 0x2c392814d119a 0x1cc02c801d0022 0x2264649888e80ef)) (q (w 0x27e6498c3c8137 0x245c459840f017d 0x31ac000809b013e 0xa400e83c3008a) (w 0xd7c19c86fb0dfa 0x238434488a28137 0x1bd437d835f0136 0x2f7204dced50e4a))))) (q (q (q (q (w 0x26c460840f14c6 0x241c7be8bd08137 0x108a04fc7250df6 0x27c48285f513da) (w 0x1bec37e8907199a 0x74392809b117e 0x1e3c25584c08137 0x26c2c385190a3a)) (q (w 0x11402c807300ee 0x2c0a687250022 0x13dc55589028023 0xa2039c55f008b) (w 0x24f40398a63187e 0x1ce283896b01aa 0x3ec0148a8f0089 0x2c0a022c50700e6))) (q (q (w 0x47400e40738a0e 0x231c039870500ef 0x4744634045808a 0x141c38280d5003a) (w 0x35403988c68137 0x231a039c09b0a0e 0xd8404dc8af1a2a 0x357c2db885f11ba)) (q (w 0xcac54c409f8c6a 0x231c1bf80ef11ba 0x248458187110fbe 0x22542838a8f0052) (w 0x141c07d8045013e 0x123c68e407380e6 0xb8c688898310be 0x1bdc19c82f517e6)))) (q (q (q (w 0x18d403988dd0792 0xf241a2409f808a 0x24e450d889511ba 0x35437b835f115e) (w 0x11431a809f118e 0x1c0c5fc40bf8a0e 0xd7c28380d51272 0x18d437b809f118e)) (q (w 0x2fc175801d008a 0x344c014409f91ba 0x27c37b8355118e 0x3ea04fc0450c6a) (w 0x141c039809f00ba 0x640224073808a 0x6603987090a0e 0xa403984971279))) (q (q (w 0x1c0c05640198032 0x1ce381856c808b 0x15a404fc7030c45 0x30e2428014817f) (w 0x273400e80bf0031 0x51a00cc0190ad2 0x221205fc0a502b6 0x2a8464240df957a)) (q (w 0x4562e58aeb099e 0x8601280210a25 0x45e4ee8cef040d 0x27a08cc9dd040d) (w 0x47e38280290abe 0x1da090c1b30039 0x741628123823e 0x1c242838119023e))))))) (q (q (q (q (q (q (w 0xa208cc01919de 0x125c484411f8f76 0x8b408c8029023e 0x46455588be823f) (w 0x8b4014855f09ee 0x3fc09941238246 0x273400e40ff836e 0x235417685aa8263)) (q (w 0x19e406080c70dda 0x143423e85ff081e 0x46428389fd0a1e 0x3504014855f09ee) (w 0x141c07d8029143a 0x268c39489ed0de2 0x3b8a00cc1230032 0xae41be40c180d6))) (q (q (w 0x28c19040c79e3e 0xe1c1a08bfa8233 0x47a091c8d91156 0x13cc42540198032) (w 0x206c47e84010ebe 0x22a47488cef068e 0x24541cb87e105ea 0x244451f85630aca)) (q (w 0x64384899301f6 0x1d7423788d6823f 0x264c08f8129111e 0x47e00c83970e12) (w 0x1de0ca870300ed 0x4a623f855d0a8d 0x14da099c0770021 0x18ac54a880f0212)))) (q (q (q (w 0x40430a41098886 0x4d600c88d713ae 0x3144518f7d020d 0x1c2439681351112) (w 0x1aec2e4801911ae 0x1aec6c488d50cda 0x1c0411440c58e12 0x239c00c88d7020f)) (q (w 0x15645014135829a 0x237409a80d68273 0x1bdc1b086f10e52 0x237206bc14d11ce) (w 0x1bc41b087290272 0x53447388db0dee 0x1bf406b872c826b 0x2a7c47040d78de2))) (q (q (w 0x53437d813991c6 0xd8c0a3c8a30283 0x238a0adc3611176 0x22ec09a816392e2) (w 0x4d60ad88e706c2 0x4d406b872902c5 0x22ec378815b11ce 0x388c7a740d786c2)) (q (w 0x4e209ac8bb11a6 0x64473814d0e06 0x4d445d88a311ae 0x239c0a688e305a2) (w 0xd8c45188d70032 0x2a7209cc33906c2 0x237407d80850586 0x239c0a688e30022))))) (q (q (q (q (w 0xd20adc8d70032 0x172a01ac8d70032 0x136c01a80850586 0x4446e883711aa) (w 0x239c09c814d11c6 0x1ea201ac8d70032 0x89425c83f502ba 0x11543628671014a)) (q (w 0x281450485490a8e 0x298c55986090a26 0x228c17c82d10bf2 0xb0c46a84f710be) (w 0x1a4c2f688db010a 0xd446f80fb02b6 0x238c00888dd0faa 0x235c00c88e7029a))) (q (q (w 0x18a44b88110806b 0x287409988ba814b 0x22ec05286f08223 0x44403940a5943a) (w 0x294229863f0172 0xd43788a1d19ce 0x2940a088e6814b 0x287445d8ce71146)) (q (w 0x1bd419c8134814b 0x1bc431a88e305a2 0x235450e8ce71146 0x25c447386ff014a) (w 0x29446a863511c6 0x29650e86f11176 0x1ca05cc0d70ded 0x25c45d388e30e52)))) (q (q (q (w 0x2940a388e712de 0x2c6446c40d785ea 0x237406288e7043e 0x238c46a88df0266) (w 0x35c31b8b4f1a02 0x29405c86ef006a 0x10146a188e681af 0x17b469b851f0316)) (q (w 0x18dc68088e311be 0x36405280b90dde 0xc5c6c440a5806a 0x2942b781010c6a) (w 0x22ea01ac0b9006a 0x222201ac03501ae 0x21446e803509a2 0x3ec46d80190022))) (q (q (w 0x37455840a591ae 0x2224052821f0b92 0x2c4445d40b9806a 0x277403b88ba81af) (w 0x172403b80d68223 0x239a05cc0b911ce 0xd410f83ef0222 0x35e05c8553014a)) (q (w 0x239c2ac81070051 0x238a052c0b9014a 0x2354052814d13b2 0x35c2e480dd0362) (w 0x9ba052c0351112 0x1bf446d8c5b0ab6 0x22ec46c88df029a 0x41c03b88e6820f)))))) (q (q (q (q (q (w 0x35c05289dd1176 0x1c246c440a58172 0x29446e801103e6 0x34b430a88e2814b) (w 0x2e605280111346 0x22243ea8453008d 0x2e446e8221006a 0x1c14718404791ae)) (q (w 0x23542078515010a 0x10fc46b80c9008e 0x222405286310d76 0x11e05c88dd006a) (w 0x23542cb86fd0109 0x222402388bb0fe6 0x6447388dd006a 0x18c435d843f11ae))) (q (q (w 0x8a2023c0b9014a 0x2e4052809919da 0x534473801911ae 0x5ca023c04711c6) (w 0xa2042c7090172 0x23545ad8a57045e 0x2e446e866d010a 0x2a4446e40858d76)) (q (w 0x11c06e80351112 0x1bfc71840d78172 0x35c46a89dd1176 0x2e446e808511ce) (w 0x19a042c0351112 0xa471880d78e06 0x22ec0d885cd0ab2 0x238c0a6820311ce)))) (q (q (q (w 0x237402380dd010a 0xd444480a50172 0x69c4d18072808f 0x239c00c88d70452) (w 0x312039c047029a 0x1c2446e88e300c2 0xf47128aac80c3 0x1bec47180471146)) (q (w 0x1cc03088e700e6 0x1f5422984ba80c3 0x172447180471146 0x10142be40858022) (w 0x22240218b8903e2 0x4400c88d71146 0x351a052c035008e 0x32fc074802d0cda))) (q (q (w 0x16a44fd87df0852 0xb445c480a511b6 0x236400880471146 0x822016c0351112) (w 0x2ab44f587c10d36 0xb445c4860f18b6 0x236402388a30086 0x19b476880351112)) (q (w 0x235c38488e3005a 0x21446a80110032 0x6446b808500be 0xb603980610022) (w 0xd444486ff094d 0xf12030c0471146 0x238a039c8d70032 0x64473814d155a))))) (q (q (q (q (w 0x389402388a311ae 0x239c0a68073007a 0xc2a039c8d70032 0xd444488dd0722) (w 0x1cc11480471146 0x1c0c4e688d2810b 0x16ea052c0730452 0x158c2b2836d0f82)) (q (w 0x206c3ea88db18b6 0x236402388a31ac6 0x1cc052855307de 0x1ca44f280351112) (w 0xb446f870909f6 0x1cc1148701010a 0x4403088dc805b 0xb4473814d11c6))) (q (q (w 0x274c08d8204805b 0x6743fb40358bda 0x18635486de808f 0x1ce1be82b904e1) (w 0x1a3a042c6171809 0x95434740a59396 0x24cc37d83f28173 0x13b40bc40c5925e)) (q (w 0xa6014893481bb 0xe32074c0a70231 0xe746a2410798e6 0xccc047841a8223) (w 0x46e13e81108233 0x171209ac691142d 0x23e209cc48508fe 0x543c34141803a)))) (q (q (q (w 0x12140e386ed04ea 0x3c844c786070a7e 0x6402c40158bde 0x2a9c2028114828f) (w 0x12444c941158aaa 0x223a0adc00b0032 0x19f42e681b118c2 0x1d7448987051f1a)) (q (w 0x1bfc005801902b6 0x22fc522888c82b7 0x57627b859d153a 0x45608a855515d5) (w 0x6448b8f8d1481 0x34d450741638016 0x23f448b89a3122a 0x23020b4c72913ca))) (q (q (w 0x3c4448c4173947e 0x243c48b88a902d2 0x1bfc0b1800b0032 0x25ca0b1c70502b6) (w 0x5a600c891301c2 0x5a431a8a1102e5 0x6448b8aef1232 0x2c00c8f8d0cfa)) (q (w 0x24647578d8482d3 0x23020b9c019122e 0x6439489ed00ee 0x58c0b4817302eb) (w 0x2c00c88a90e0a 0x56e381815b0dfe 0xa2a0b1c96f1db9 0x2ab445541699346))))))))) (q (q (q (q (q (q (q (q (w 0x7141fc4173924e 0x1464387840506fe 0x5fe05686230aa6 0x1c0c0bf41858922) (w 0x2c4587417f82b6 0x1dc594817f03e6 0x1c2438180ad030a 0x1f0c0c3417f82b6)) (q (w 0x205c41b8703007a 0x616022817f06aa 0x231a0c3c5590c45 0x6265ad870f072e) (w 0xa40bf8045030a 0x5fe59481d6808b 0x116022815b0e06 0xf46cc8a051d85))) (q (q (w 0x1620adc00b029a 0x25d471d4045808a 0x1163828044830b 0x178a0d9cb5b1c2d) (w 0x3e20dbc4cd0986 0x218c02c40f9891a 0x244c48c8703122e 0x34b46dc41c591fa)) (q (w 0x246432f8b6d1182 0x7363818917007a 0x73406a81951181 0x6560a380590e06) (w 0x177c44c8d8b1119 0x34449341cd807a 0xa4056818883af 0x19c37f800b0e06)))) (q (q (q (w 0x1ac20e40678e06 0xf741068f2500e6 0x1c0c02284cb001e 0x31a035c9a30c62) (w 0x1ae318806b0116 0x14bc52e80ef1bd5 0x3c54265842503ea 0x2962039c089010e)) (q (w 0x1ac1fe861f036e 0x13f42d480731802 0x146405e8c6f0122 0x434318802d0a3a) (w 0x188c2a9802913ae 0x2c056870f06fe 0x6544d180d70dfe 0x19e02280670e06))) (q (q (w 0x172c2e684db1eed 0x11404c872c80d7 0x1ce0ca86310de2 0x1cc044c9a300bd) (w 0x1bfc033805d032a 0x1c0c0c340679a5a 0x22ba039c6ff0016 0x24649d893d1b0a)) (q (w 0x1cc04cc7050051 0x1c0c0d3803d0122 0x1ce37f800b00ce 0x19c0b981950112) (w 0x1cc4d18703007a 0x22ac34489268113 0x16a40448473124a 0x114033856f0e06))))) (q (q (q (q (w 0x24603981951346 0xfac26781a30bc5 0x1e2c13a40c78d86 0x1f344598cf900a2) (w 0xf41b580c705a2 0x188c2a980b90386 0x2e2438783990792 0x11401680670ade)) (q (w 0x1c0c0ca80731346 0x262a06bc6ff0016 0x177c1d08a470186 0x35c4a587f9124e) (w 0x158c387803d0732 0x15bc23986230aca 0x114016870300ce 0x2c0ca80731346))) (q (q (w 0x75401b40c38dfe 0x118479684cb001e 0x1c3c1bf80c30566 0x15bc00584730c5e) (w 0x268c022853d00ce 0x1c0c37f819500e6 0x189c7438dfa806f 0xdf40ea85190c42)) (q (w 0x30e0ca8067008a 0x30c0cc8d190a39 0xacc4ed87031c3a 0x1cc0ca89a300be) (w 0x1bfc0058b51008a 0x2ab400a88b28187 0x30c2b78b89018e 0xdc68f853d0aa6)))) (q (q (q (w 0x268c01e870d0792 0x19c37f800b032a 0xb4039836b0e06 0x1f2c2ef4015808a) (w 0xb40488089002a 0xdc03989a3008a 0x1bfc00580ad0132 0xa1c28d40158e06)) (q (w 0xfe41cf84051166 0x141c68f870d0aa6 0x2d9c461403785c6 0xde0148037110e) (w 0x58c0204073867e 0x5400889a3007a 0x2282044c70300ce 0x22401b80730696))) (q (q (w 0x19c022802d02d2 0x65400885c9002a 0x24f201bc7050e06 0x1bfc00581871ed6) (w 0x1c0c01b801500ce 0x156404d40738132 0x540338045005a 0x1cc0a6800b006e)) (q (w 0x1cc0a6800b0e1a 0x2b402c40158132 0x2a00ac0150e06 0xde381814d030e) (w 0x2acc4cc80630535 0xb8c63f85030a0a 0x71422989dd1182 0x244c01b891916c2)))))) (q (q (q (q (q (w 0x1c140148045005a 0x245438189170fc2 0x264a01bc147002a 0x47c38488c10f8e) (w 0x51c01b801100c7 0x1dc0294037802a 0x2c0f9805f08a6 0x62404c4067843e)) (q (w 0x87c00580ad0f8e 0x5401b80670e06 0x2b400a81b280e7 0x53c01487030016) (w 0x5403380730e06 0x2ab201bc037043e 0x2464033c8a916c2 0x1c0c01e8037028e))) (q (q (w 0x22600a81a080e7 0x16438180ad00e6 0x11401b887680b3 0x5340058019002a) (w 0x22201bc70300b2 0xdc039c703015a 0xde02c814d0016 0xe5c44b82931191)) (q (w 0x2d6c387816b0052 0x248c022802d1272 0x5340058663006e 0x16638180151286) (w 0x1f7c01485770825 0x287470f889701de 0x23244f288b10672 0x1dc39481f30dea)))) (q (q (q (w 0xb40a6800b00b2 0x544918703008a 0x2c44584059806e 0x1bfc03b8b0f0d12) (w 0x251432e8b290022 0x1c0c00a894300b2 0x217c52b89048113 0x5ac34488971162)) (q (w 0xf44918045005a 0x250c02c89450cba 0x22449c80370e06 0x4ec0054059802a) (w 0x1140a880590dfe 0x42044c0150e06 0x1bfc6f240919dda 0x2c40c4409b8e06))) (q (q (w 0x5459486ff0016 0x2240a7809b0052 0x2bec029409b8e06 0x4437f80771bce) (w 0x1c0c01e80890136 0x14e02c8015006e 0x14c0a680730015 0x56c18e852880a7)) (q (w 0x383c2d48beb0032 0x2ca4022802d10ee 0xdc3be8703002a 0xde02987050052) (w 0x1c1452081f31f19 0x2c0298917006e 0x14c00a89930e06 0xfba00ac1470dfe))))) (q (q (q (q (w 0xde28e8519024a 0xd7c01b82151c99 0x11637a86f119ce 0x2c029c0150261) (w 0xc641f78553029a 0x164080801e80b3 0x16600a801d0632 0xc6401b855300a5)) (q (w 0x1bd467789a30022 0x352403f40378e52 0xf0c4e689b30ac6 0x22843e888bf1036) (w 0x221c4648e9b1cb2 0x1c045e689ed0052 0x7cc03b8037005a 0x444d18cef0e52))) (q (q (w 0x14e02f8015003a 0x443848077161d 0x2265a188a080e7 0x1cc41b83390242) (w 0x5400e8e591c92 0x1e5c442409b8022 0x11c456140b197f6 0xb402d80110bb2)) (q (w 0x5400e809b06aa 0x30c05881228187 0xb41b0801d0022 0x5404d83551c46) (w 0x541d1801c8163 0x1a94250807e8187 0x2440d28d531cf6 0x17644a283e70596)))) (q (q (q (w 0x1fe445a83870186 0x16c1b080110bbe 0x26c1aa802d1c46 0xa202dc015003a) (w 0xe1c05840918e02 0x5400e801100b6 0xf0c5fd8ac280b7 0x10d42b840b1870e)) (q (w 0x1a94132861106ee 0x2e403f878b0386 0x12842a981a500a2 0x39ec1f38701018a) (w 0x26c5368dbd1aa6 0x1fe42ef83870786 0x251440d8d630bda 0x5400e80b1116a))) (q (q (w 0x16e008805b106e 0x2c62ef834d1169 0xa5414883a50a45 0x373c0cb80f101b2) (w 0x2b0c1a0834d005a 0x16c19c88370162 0x4438480150136 0x744fa801080b7)) (q (w 0x294540409b802a 0x27340718553139e 0x5400e80110fbe 0xa464f82a2818b) (w 0x17dc1348219018a 0x18fc0a5883b0102 0x30c72483551422 0x1c2400a8041124e))))))) (q (q (q (q (q (q (w 0x26c02d805f0022 0x4744bf888680b7 0xb47118ae70672 0x1cc2488d0113ae) (w 0x16c0088015003a 0x2dcc4fa8d968137 0x26c69689dd0052 0x5400e801100b6)) (q (w 0x379a03ac05b00ea 0x1c2469689dd00be 0x474461409b8022 0x30e0088015003a) (w 0x30c02f844300ad 0xb47118ae70672 0x5403984911a02 0x15e02d80750136))) (q (q (w 0x14c0148cd11185 0x1bc432d80ad020a 0x279445f86f50672 0x268c03b88c90e52) (w 0x746a9801100ae 0x31b2029c011002a 0xbac6558c6b08f6 0x16e00a801d005a)) (q (w 0xd840168e23006e 0x1bd419c80530382 0x15c4d1872903e6 0xc647804037802a) (w 0x15e5fd891880a7 0x14c50e805f8e52 0x5400e83870786 0x14e01b80110032)))) (q (q (q (w 0xe1c1e1805f1799 0x4400c8015003a 0x4641ec802880bf 0x17c1aa890f01f6) (w 0x644548053005a 0x15a029c0370022 0xe1c1e18053034e 0xdc4548015003a)) (q (w 0x10ca029c0110032 0x2f343948919002a 0x223c0088019006e 0x14c1a0834d005a) (w 0xdc00880191152 0xa7c3948a1c80a7 0x5d4739891480bf 0x5400e83c3034e))) (q (q (w 0x45c02f888f069a 0x6445480530e12 0xd3402b80370022 0x14c08b805f111e) (w 0x741c383c30e12 0x4400c88a9002a 0x3a4428b4053806e 0x14c46082e5068e)) (q (w 0x4400c80371152 0x18a029c015003a 0x246202bc0110032 0x230402b81a713ea) (w 0x7401b80530266 0x460088019002a 0x4401bc0150ad9 0x4402c802c80a7))))) (q (q (q (q (w 0x1660a1837680af 0x182425a8c79082a 0x14641c68405053a 0x1442a985650f16) (w 0x22bc0938d63070e 0x31944de80290022 0x742f681b90cee 0xa408589c7002a)) (q (w 0x5fc32287010876 0xf0c00a801d0016 0x14c02b8015003a 0xe4400e4057829a) (w 0x24e44588897002a 0x4402989d500ae 0x14e0a6800b009e 0x244c07d8b6b1399))) (q (q (w 0x4400a801d00a6 0x14e0a6800b0032 0x14c19c863f0ded 0x18d44fa85de80af) (w 0xd8417086f7009e 0x5400e8005118e 0x4444a80191226 0x2c8444a405f8016)) (q (w 0x2f1202fc05f0022 0x22bc2ef80638d12 0x1ce008805f029a 0xbac0c6802f0059) (w 0xa42f684f70dda 0x87c49c80fb1226 0x225400a801d13ae 0x1d6039805f0022)))) (q (q (q (w 0x217c0a68bcf01f9 0x1d402f889500e6 0x225403989d70022 0x1bf4014405f8022) (w 0xd6403e87de80e7 0x44c37e80291e8a 0x44490801500be 0x231c40b8c0a80eb)) (q (w 0x1d400580051e8a 0x17c0898015003a 0x3d1203ac0111242 0x248402f8113002a) (w 0x353c07e407d8022 0x1d40088bcf00fa 0x57c7af8a4280fb 0x2dcc33b8679095a))) (q (q (w 0x10c41e1870f139a 0x24e43f68b4f1206 0x741c3892100ea 0x2c00c81fb002a) (w 0x1f6008807d029a 0x248400a83590355 0x1d603e80750022 0xd7c03ec005118d)) (q (w 0x26e0088015003a 0x26c005821f0f49 0xd7c00a801100ea 0xe6a04dc05f0226) (w 0xbcc17b40c38022 0x13dc3768501140a 0x3ec5e785ed0052 0x5400e87ed1272)))))) (q (q (q (q (q (w 0x64005814d127a 0x29a400e40c59226 0x1244063c02d002a 0x26c0618b4f018a) (w 0x31600880750442 0x244c00c8bc70015 0x4403a809b0186 0x31427b807281af)) (q (w 0x244c00c800b01ae 0x4403a809b0186 0x26e01e8e0a80eb 0x2d0a062c93d1276) (w 0x31437d800b070e 0x17c1a68015003a 0x4403a88af127a 0xf8c61f40c59056))) (q (q (w 0x248427e84310052 0x1d43ba890300a6 0x440a680c51272 0x16b40d2845681af) (w 0xfac0fe84b90936 0x184c55686c507ca 0xb441e18bcf0c22 0x5400e80d7127a)) (q (w 0x1d4457834d0fda 0x31449c86e700be 0x106420d40d78022 0x1dd402940fd9076) (w 0x1052080c011029a 0x5941f884b9034a 0x282455686c507d6 0x40449e8bcf05a2)))) (q (q (q (w 0x1fb406289391ac6 0x17c03a88af069a 0x5400e80110786 0x9a40738e2e818b) (w 0x76411581f5134a 0x231c1bf84211516 0x44c4198f4507ca 0x24841e1805f069a)) (q (w 0x5400e82d1018a 0x39e03a8011115e 0x12bc3ba8a431205 0x2c00f81fb034e) (w 0x2484073893d029a 0x5400e80d7018a 0x1d402f81130022 0x35e0d3800a818b))) (q (q (w 0x2c03e80e7829a 0x5400e8011029a 0xd5440f802c80fb 0x7403e8939003e) (w 0x4403a88af002a 0xd345d5407d818a 0x1f449e82d100be 0x740088075115e)) (q (w 0x18c457405f802a 0x4403e893d00ea 0xd54016805f0016 0x320400e405f818a) (w 0x22bc03e893d002a 0x1d402f8011118e 0x80c4ee81cc80bf 0x1aec04d406380be))))) (q (q (q (q (w 0x13f45574075910a 0x226403a85de80fb 0xb401480e700fa 0x18a03ac05f0b46) (w 0x168c016807500fa 0x4fa031c02900be 0x28a448440758cba 0x6c403a80b1116a)) (q (w 0x17c2d180111d7e 0x1f6c4464075807a 0x2f403a85df110a 0x52c41b883b007a) (w 0x18c2488355102e 0x1a32031c52500be 0x540318075837a 0x1bec4e3800a80c7))) (q (q (w 0xa400a805f003a 0x354c005406380c6 0x5400e86fd1bca 0x18e07380630e02) (w 0x209c1fb83830b3d 0x5845348d091a56 0x13d464285df110a 0x45ab80ef01ea)) (q (w 0xb471182eb18d6 0xce41af836106aa 0x168c2928015003a 0x446d8407d80be) (w 0x1bf403180d500fa 0xf6c0278e7c80fb 0x26944e789f70432 0x1f401487df01c6)))) (q (q (q (w 0x26e79a8361002a 0x17442e6855507fd 0x3563188d54818b 0x11742b882590895) (w 0xbac5a4837303a2 0x13642ab87c481cf 0x3c5425a83df01ce 0x18940fa8b330df6)) (q (w 0x3d406281a301aa 0x1094071800101e6 0x29a45b987df07ee 0x7404d802d1c46) (w 0xa402f85a3002a 0x1041b0807d0efa 0x442928f35029a 0x1f6c47e400180c6))) (q (q (w 0x1554035409b9152 0xa402f85a31e6e 0x356031800100fa 0x168c29280110229) (w 0xa4000805f0c5e 0x277402540e780fa 0x39e06a800101ce 0x223c4ee84951151)) (q (w 0x5400e80d501ce 0x6031800100be 0x448c855502f9 0x1f4014805f0b46) (w 0x2732000c063029a 0x39e00580d59f1a 0x74031807d0002 0x2bb2000c011002a)))))))) (q (q (q (q (q (w 0x39ea031c0d70022 0x5402f80290ab2 0x3c6c01f851880fb 0x4403e8e7b0aa6) (w 0x18c06b80150016 0x4437d8bde807f 0x18e000803f029a 0xb2460a84d50cfd)) (q (w 0x6c41e885d118e6 0x2774031407d8686 0x5424a801c80c7 0x35e02f814d124e) (w 0x3cd447f82470fb5 0x22ac02f80d71122 0xfc0a6892700c6 0x1a5c32840018002))) (q (q (w 0x197475f40638ca6 0x35e014859d027e 0x1fcc02f80110dfa 0x410f814d00ea) (w 0xfc37d8015007e 0x6c42aa888e80eb 0x442ce80c500d6 0x5343f9807500be)) (q (w 0xfc37e80290002 0xa42aa82348203 0x41637e8b610036 0x31d40a2854107e1) (w 0x13dc6508a690042 0xa404d85550b3a 0xb409f81050e02 0x40479a89d708ca)))) (q (q (q (w 0x17c00a801d00ea 0xa2010c001007e 0x246402f86fd01a6 0x53400080410fe6) (w 0xee203ac021007e 0x10c37e80290b3a 0x1d410f80b1116a 0x177c3f981b11212)) (q (w 0x53402f80210082 0x152a000c001007e 0x2462010c60d0aae 0x2ac421540438136) (w 0x167400880430aaa 0x91a021c05f0052 0x601f8001029a 0x261201fc0fb01a9))) (q (q (w 0x10471b85550766 0x39a03ac05f0b3a 0x8dc3be8075029a 0x4400a801d005e) (w 0x4278802910be 0x339c0c58d3680eb 0x15542f689848137 0x6bc0d440b1977a)) (q (w 0xc4c14a852281ab 0xb8400a846b1992 0x3641b086f70022 0x14c711805a8203) (w 0x419c835f06aa 0x2e2402d4053802a 0x24202dc0151c46 0x2c1c3805f136a))))) (q (q (q (w 0x342086c015003a 0x432068c6931086 0x25f406f410d8df6 0x2e2402f84af01bf) (w 0x2c00e802d05d6 0x53400a8e230022 0x54073801c822b 0xffc2e540e78022)) (q (w 0x1ac06941179232 0xa42ce8011022e 0x312035c05f01f6 0x155444789190362) (w 0x17c008806b0b3a 0xb2035c0fb0052 0x2e2400a801d191a 0x255a062c0151c46))) (q (w 0x1c3cd860504f2 0x80463f85030a0a 0xf445a865d063e 0x1f3445983bd022a) (w 0x2ca42298b89018a 0xb41758001021a 0x1e4ee8015003a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16711999669),(2,8389091381),(3,616554894801985089948420366420),(4,139101912670389),(5,16913473660),(6,382846104058011673),(7,13825851550),(8,2040033),(9,8560068465856640999560),(10,2039995),(11,981891931754954907),(12,16711131221),(13,1053952271551668296),(14,16711630906),(15,123157383282747),(16,240188780735765429095137230852),(17,76171514123193772030632089),(19,995412629060599956),(20,1785946),(21,1085498367583641769),(22,16711598134),(23,75263897380731874753028249),(24,8892375605648637223070),(25,127008694264015),(26,31132717862433863353253918),(27,136904231518376),(28,8560118007651766681736),(29,7158160948402228273300),(30,136905305702511),(31,76171514150221419188822075),(32,136905305038960),(33,616566683157031543871051595886),(34,633900564232856376352167084201),(35,1013430876397363351),(37,11275534473),(38,13423018121),(39,13423149193),(40,1824026574669053956),(41,9187564026181132394648),(42,2170443155347414701820859834843140),(43,9187514494832575053881),(44,3357586677581343965215),(45,9187514494281611280536),(46,136904701567177),(47,2039904),(48,72846488553457669969150128),(49,2231332483792551035163357045030916),(50,423388398456815645),(51,8634031081983633637460),(53,9187559539075991535768),(54,13691617436),(55,8892375605649040023688),(56,1008923976355536948),(57,2072666),(58,1121496924677283993),(59,16711131189),(60,16949624555404702550051583945848537092),(61,70729982375903699640213557),(62,279803768797875225360024674308),(63,1582216134711365682366193227472900),(64,959373385405841557),(65,16108044399),(66,1013428125940695193),(68,54407860497606826472702004),(70,596759038729728527849284264104),(71,7822248249101296885912),(72,1925210),(73,1117019163908816978),(74,136351925583923),(75,1058464123825193155),(76,1531994),(77,9335174014714384818329),(78,855785096552456355),(79,12550381660),(80,13020446739),(82,990909029768667298),(84,255039224581506782245928886276),(86,15704498285),(88,594280739913930634739785121883),(90,64079857656638373778096279),(91,7932973754488771240105),(92,990909029500231842),(93,873787398487720084),(95,1270046982769172501),(96,77380144848956865694507176),(97,1121514519010934953),(99,136901412274258),(102,10182836931263069331474),(103,10182981046451145187346),(104,529898788713442650912516194377),(106,34155733423786129503821828),(107,39881586512057762114467093701727207521),(110,77380144799411770624295064),(111,27916871147259131625032139590014001202),(112,616561847343072620913102225561),(115,138555176992980),(116,279253966913708051),(120,959370087005331609),(123,10256632915856673923090),(124,10219883542897330675730),(125,136904634491092),(126,41376886852917065331591816653401505944),(127,8301863596116719902856),(128,9298280526568307990681),(130,76473192121724871119839329),(131,117269383594331885975863300),(132,8892371098751414640823),(134,2040043),(135,963859941059395735),(136,277323052425806766473933455364),(140,569516497928940579173858214038),(141,2271830445472209030963810124660740),(148,3948026620172300861517),(154,62129655603247),(156,264946674236677399775751061508),(160,1523770),(164,633898146196772224354859106456),(166,16980582641),(167,1121528264315855017),(168,8855491124149441855600),(169,9335137992517187444937),(172,1013427027637010588),(173,9187532517475273900070),(174,495230422984353926770596733013),(179,1703910590519628748094148406607876),(182,27808651428806301539606548),(183,10805797016),(184,1013427027838410924),(188,9445746397715199410328),(193,264946674236686412472698241028),(194,6936800029963744804962),(201,75263897380746718159773832),(203,959367338091905177),(214,8781713157805254959274),(221,88521290514584),(223,8265109729454964678809),(228,14832083051),(233,968374535467180135),(235,72543445284144793038602326),(243,10773132750418941878306),(244,56630956286002),(253,1121519466879885407),(264,69822882502625414641688712),(269,15704498235),(271,1139547609352544425),(280,279256166205440019),(290,16949563720568893953039920751840477188),(305,1342104577746755623),(310,1058459173606678686),(317,12027664488512367419461),(320,7896026217646117363764),(321,1013427026294808729),(322,562999986904825860),(324,72544035688067934771265630),(327,77380144857964065351925928),(338,737844302162181460226912567322),(339,32989107314727),(347,9445818463005819003055),(351,131405465510039),(352,138555109621852),(361,11216124826914795126824),(365,97318457409704),(367,279803768207655986089246818308),(368,9187487472134024011912),(381,486447590541058127),(386,255039224581488759049782706180),(390,103916332425365),(395,9335174014715727093913),(401,264947581558443104826602905604),(402,77380144799406823090389144),(430,626472923997135069909250605127),(434,589330793994064302261084176552),(444,64079267230193384946303036),(453,810733705035440277),(454,1747438439814627332),(455,77380144848956864553525421),(456,563003283695018009),(462,1769956437951479812),(464,1783467236833591300),(469,139101912670395),(474,136351657132089),(479,436881602602410009),(483,53332421550111),(487,1823999633479925764),(488,252231819058208793),(492,10134184023),(496,6510215199),(503,69521352163624641044594840),(516,118779507625996565514174468),(526,112163609419970),(532,51682885574723),(543,75264487753124319992651945),(550,136905305579689),(551,441403896880316443),(552,1053959971824083030),(554,62129789739085),(555,215509513912350),(556,7822104087728161775669),(557,1751936541212688388),(560,127558852796607),(562,1121523315238166681),(564,77379849651506592546889925),(566,8560329698827103183043),(574,954873082366435352),(579,1486237360290619461),(584,136904701305001),(588,74956278805445373977673746),(590,1040449723704877209),(593,436881603206488095),(594,1823994135250616324),(596,279803768318201326599764410372),(610,127558852665547),(619,14499577742232557813764),(622,72846340749794557503545480),(623,12396716465226540220488),(625,72544035688060239264022630),(628,9335137985918976737481),(631,58829375463459),(636,1040449724912836771),(644,1787979085415464964),(662,213862461562910),(696,225328059175747842285173432324),(700,68725584339003),(703,119989503572968293127348228),(709,139103322218668),(710,139103053717676),(712,13958232743344887075583355979930157060),(714,17115717207659887223258626933163048964),(715,508960090381426713),(717,990909029768831124),(720,1080956277062328373),(722,34155733500347324779692036),(725,25692219515670119061798916),(731,136905372541112),(733,23576857594774246886965252),(743,436883252473929757),(748,9187559539625948684424),(749,136351522463805),(751,136905304703000),(766,23576488659887275137712132),(769,132506655056073),(773,633898146602663654818626011310),(779,123710025162926),(782,138555108974652),(801,57732997076640522871013512),(807,279253966779727917),(816,62129789820973),(820,508966138702258255),(821,136349642858551),(825,8892375605649576747166),(835,2170443155649904483204641665015812),(836,7584178217),(839,990909029030469794),(842,100616455331999),(854,132507192058014),(875,8892380105951139299488),(878,123709488029855),(908,77380144848953015792959657),(913,98967322034233),(927,94569275646117),(934,3186967),(938,382838957232504857),(939,3186987),(944,3350805),(945,3219749),(953,3219755),(954,1135044010329055416),(956,15952379017738504635807383276040265762),(957,3219787),(962,1139534415078531225),(970,968374537346662553),(977,68726054101069),(979,1085494516071702697),(986,990909029500231852),(987,1135044010328907945),(988,968378385771700377),(991,1024045),(993,101167217483883),(995,136905372377257),(996,14295867540),(999,1085496718316200105),(1005,508967237542551593),(1007,6107619350),(1015,123709353795741),(1021,1044962119492493478),(1023,139104396091548),(1026,10256777031044749778965),(1029,1044962119492493475),(1031,1044962122244219075),(1037,68726389317673),(1047,32988906012713),(1049,3959857193),(1053,828761848514101396),(1057,495452590168531017),(1063,69521499606955797754609766),(1071,136902687924377),(1079,1116993324109840424),(1080,72846303932862655343345815),(1081,1004407182790541471),(1087,10133889077),(1197,117111143178393),(1201,118210789040281),(1206,127008492937417),(1213,62129588461606),(1218,72544035579927663953559644),(1223,62129789820970),(1226,279256165937225753),(1227,53882177364018),(1228,7248601124),(1234,1121496924677259414),(1236,1135039062929375304),(1238,127008023060630),(1240,6912770084),(1241,56631426146377),(1246,843781),(1247,824258248953872534),(1249,1040432681274646678),(1251,68725987041339),(1254,8389361723),(1259,136904701190297),(1262,136902688022697),(1265,120960574922953),(1270,140754199961781),(1275,1040432131384615062),(1279,136904835670021),(1288,136904768413877),(1290,1035941177416278213),(1293,136904768397465),(1298,32989107363845),(1299,139104865747039),(1300,2693476858882863341588),(1304,53332421550148),(1305,1085495069048692899),(1313,463922444504809545),(1314,414377900465627161),(1316,1040435979809530006),(1318,32439284441120),(1319,7181492262),(1323,508967238280945737),(1326,30790016974886),(1329,7584178244),(1332,53881573171255),(1337,7181344845),(1340,9335137998564702724284),(1341,1139533315634217118),(1365,50583239802953),(1366,62129789829161),(1368,53332622934041),(1375,34088820318234),(1379,270246767524986921),(1381,56221766037654591100428340),(1394,62129588461638),(1395,102266796671027),(1407,1071984270166646959),(1408,1071984270166532259),(1420,62129319895113),(1423,91816133935174),(1425,270248416993779748),(1426,131954214576300),(1427,128656686538949),(1428,15705358435),(1431,132507057873052),(1432,50583642480708),(1434,59380540809289),(1439,112712626946228),(1440,436896998114320416),(1442,60480052314163),(1443,1040435979809480854),(1445,1040435979876753577),(1447,136902688047273),(1453,68726725288027),(1459,50033617985561),(1463,968380583385489559),(1464,51683154124870),(1465,6107619398),(1471,436883252742365209),(1474,58829979689010),(1476,100066833662009),(1482,7248633924),(1484,131957100691567),(1485,508966138702258250),(1492,68725584339004),(1495,968391030960472212),(1496,279255616248537126),(1497,119861129519199),(1500,126458199302230),(1503,53332018872397),(1509,53881573171253),(1523,8855446063963777990768),(1524,16980574314),(1525,53882177380402),(1526,441402797100326965),(1528,58830784970802),(1533,508940846780317737),(1534,436900847008981065),(1538,122060220588185),(1542,53332421550153),(1546,436882153163653145),(1547,1085496718383702214),(1550,1117010361909420082),(1551,123709890928812),(1552,16644915299),(1553,1040449724912951449),(1554,436883252675256345),(1555,981901279079587892),(1557,53330273804313),(1559,53332153114646),(1565,1080990366486618164),(1572,51682885197843),(1575,67707741942652379801518166),(1577,136355147202671),(1584,136905372278937),(1588,563003283695140889),(1589,32439351566358),(1592,1071983718196240559),(1593,53332622811168),(1594,3579091738697908314141),(1597,139103322153108),(1598,128106796474565),(1602,51682885673030),(1604,56630956449842),(1605,120960574906568),(1616,423388948615307290),(1620,1085496718383702182),(1623,680074332206211092),(1626,1121500773102297254),(1627,5503361059),(1638,981901280421765192),(1640,56630956449865),(1641,55617339931267281554931848),(1651,140754199847065),(1654,1085496718316462281),(1666,53332622876701),(1683,9445818456959444811977),(1691,120960574726297),(1693,846777897163497635),(1695,508960088367898649),(1696,68726725238869),(1700,279256166004154393),(1703,136902688039081),(1704,76472675617394961736442004),(1705,8389492795),(1707,123709353722004),(1710,855784546662473897),(1711,136904768413849),(1713,6912598057),(1715,270246767659229204),(1716,103914654646424),(1718,1040435979809628329),(1722,1071983719337189542),(1723,8892371083904719020190),(1726,8228216240208503824550),(1731,1139527815861182617),(1733,508967238213836873),(1737,8191322743263917785246),(1738,136354475982943),(1745,1035951073959657567),(1754,1117005970104869047),(1760,13893099706),(1766,69521499606954696363524158),(1773,3959857178),(1778,138554573144173),(1782,47832715681817),(1783,138555110064358),(1788,11073847364),(1795,99517682000020),(1797,62129789820969),(1804,126456320278591),(1809,12483739711),(1814,1117019163639373865),(1818,98967321255991),(1825,11208056935),(1832,8855473075661239574630),(1833,76170960720856716464554090),(1836,102266662002749),(1840,1035927976698961979),(1858,8523323606392395554974),(1860,62129655603248),(1863,9445818463006825767088),(1865,1080962874132111419),(1867,846777347407716521),(1882,77380144848956864553386152),(1886,59380809244745),(1899,495455339820146730),(1908,7379382229958327230517),(1914,14832083003),(1924,752701396096126923164906487840),(1931,7584178250),(1941,127558852419759),(1945,8892375605648972603550),(1962,8781690621113876734121),(1964,138555110015085),(1967,373832857959227418),(1974,7181320242),(1977,136353670561861),(1981,67707668128637988081483835),(1984,75321915809860),(1995,3691421718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2473764 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1c062c355169d 0xf4705891881a7 0x245c45480e7029a 0x43c07e40e7821a) (w 0x37040cd85c30a66 0x7d421289a5196a 0x4400a86130c22 0xd5429e80011652)) (q (w 0x18d407ec10d007a 0x1c06980e71422 0x86c00540078a7a 0x5400e86fd01a7) (w 0x29a401640e7821a 0x459480c6821f 0x39c014800709ee 0x12f42fe40c7821a))) (q (q (w 0x32842a3814307ea 0x1bb41798b4513fe 0x1bdc1ed82990b3a 0x70c0478cb50336) (w 0xd540628119016a 0x2c0a6803d018e 0x141c00c855509ee 0x740738029000e)) (q (w 0x434594805f002a 0xf472840078002 0x40868943029a 0x2d3c1aa80110eea) (w 0x2512047c00706aa 0x31a400540b59a7e 0x277445880b5029a 0x23c0168e610686)))) (q (q (q (w 0x5400e8007112e 0x10c003c00100be 0x4340a6803d0dfa 0x23c0a680fc811f) (w 0x5427186fd0052 0x23e0a680010022 0x221445385530b2d 0x138c02d81ff07de)) (q (w 0x388c0a8831f0086 0x53401e805f0022 0x43437e80070002 0x23c01682eb1712) (w 0x138a021c015003a 0x16e0008011002a 0xb471182eb01bd 0x16c37a89ed0672))) (q (q (w 0x4400a801d0e5a 0x16e021800b00be 0x14c00a87c31ca5 0x10c005805b0022) (w 0x79a021c10d000e 0x12943bb86070cc2 0x241c5f582f105e6 0xd7421884370fba)) (q (w 0x742d184fd0a4e 0x2ca411082f5002a 0x2ecc37e800a80a7 0x16e02f801103f6) (w 0x23e0eb8cd10511 0x23fc4d4801b00a5 0x1ac04789051212 0x4401e814f0052))))) (q (q (q (q (w 0x10c02d800700be 0x34a00dc10d0002 0x5400e801b029a 0x1f1c021401b821a) (w 0x16e061806a80a7 0x10c1af801b00a6 0x8a003c001000e 0x44170804f0136)) (q (w 0x295c47e401b800e 0xf40058de50032 0x7403a810e8047 0x4345948007002a) (w 0x400d80fb199a 0xf408286be8087 0x136c086801b0046 0x1c020805f0086))) (q (q (w 0x1c50d80010c7e 0xf403380408047 0x1c011885f021a 0x38c61784508087) (w 0xbc0ad81f5134a 0x6427b8a69005a 0x7407d80290086 0x10402f8011002a)) (q (w 0x8c42f810d1652 0x40200cc0070002 0x1c0118019062e 0x2c00d803e8033) (w 0xd8400c814d0b6e 0x5400e8001000e 0x4401b80018022 0x6600887b6800f)))) (q (q (q (w 0x318400c80771595 0x2c000805f000e 0x8200dc015029a 0x10b416f40238ae2) (w 0x2dcc2ab855b07c2 0x1cb42e586fd0052 0x368c491890509b6 0x4467389d70fe2)) (q (w 0x225a017c01b00be 0x5400e805f1856 0x1c6a7802f0922 0x6c00089451192) (w 0x3ba2017c0070922 0x7402f859d01a2 0x353c00c8073002a 0xb7a00cc02f000e))) (q (q (w 0x26cc22a8143027a 0x1a4c47f8bb91bb6 0x1bf401489bd1912 0x4400c8ce70e5a) (w 0x12446a7801b00be 0x74172802f000e 0xf0c5bf4019802a 0x642ef8e93006f)) (q (w 0x402f8015003a 0x30ec42140198036 0x644618071117e 0x1c6a78491005e) (w 0x6600d80010022 0x258a017c491000d 0x446af819308ce 0x74c447403f8032)))))) (q (q (q (q (q (w 0x30c48c88c11856 0x6c02f8015003a 0x1c1ac80190002 0x233424885a08087) (w 0x400a801d128a 0x35a029c0430036 0x17c37e86fb007a 0x124402585d90022)) (q (w 0x19e00c801b08ca 0x2c72c80050111 0x1244232872300ce 0x640008015003a) (w 0x4400a8dcc80cf 0x30c31f40718002 0x1c46af835b007e 0x6c00a80671c32))) (q (q (w 0xfe02980430032 0xe04232849106f1 0x14c01f88c1122a 0x17c00a801d0086) (w 0xc0201fc0190002 0x233474980c905ca 0x6c02d40438bbe 0x14e00c8359005e)) (q (w 0x30142cc81d31309 0x155400d80530082 0x141c01780fb0052 0x14e00c803f00be) (w 0x6c00a80430039 0x14c017800100ae 0x3840ae803f0032 0x64000801100a6)))) (q (q (q (w 0xbc07d80290aaa 0x6601f805f0a0e 0x7400c8d4f003d 0x660008011002a) (w 0x213c7bd85ed132d 0x388c57380fb0052 0x440008019003a 0x7c42f805d002a)) (q (w 0x540088001003a 0x4431d843e805f 0x7400f802f0036 0xbe0008011002a) (w 0x147c20e887f175d 0xbc00c802d0f92 0xe0419d8301017a 0x64573802d003a))) (q (q (w 0x2fea01fc001002a 0x741de80011cb2 0x10e00c802d002a 0x233402f803d0fb5) (w 0x2c37d80010036 0xb471a88a10086 0x22fc00d88cd0032 0x10fa005c001005e)) (q (w 0xfc464800b0c62 0x2e00d80010022 0x1c10f872d0089 0x6c008800b0c1e) (w 0xa2005c02f0032 0x309423e8a31089a 0x388c4eb801b1ef6 0x400c802f0016))))) (q (q (q (q (w 0x5400e801100be 0x15ac2b385a4807b 0x22fc443859700fa 0x2f9c7bd803d0fa2) (w 0x2c71189d70036 0x640168ae7005e 0x74008805f0002 0x261201ec007002a)) (q (w 0x245401485550b3a 0x6c02f803d01f6 0x2a201ec00b005e 0x3334613842f137a) (w 0x2c430986ed0c22 0x1674020869303d2 0x2b9c00d805f00d6 0x64016802f0002))) (q (q (w 0xf430780fb0052 0x2e00a801d0016 0x2322017c59500f1 0x217c45f8b1913ae) (w 0x2334003805f0502 0x400588c30036 0x13d4017403d8032 0x3cc07a83bd08b2)) (q (w 0xcec1c082a718d6 0x1c1b1812e805f 0x31ac0718301017a 0x29340d1800115ce) (w 0xcec00a801d0702 0xfe00c802d007a 0x164427f85f11795 0x173c01f802f0a0e)))) (q (q (q (w 0x1c11085a3006e 0x3a452e8a2500be 0xef40008ae70602 0x741c08b2303ba) (w 0x64016833b002a 0x10247c0402f807a 0x217c3b2812b11fe 0xa9c40284a90346)) (q (w 0xd8c25185cf149a 0x1c0088c4f132a 0x3a405e8a2500be 0x7740f283bd0602) (w 0x31ac07183811646 0x545738a5d003a 0xb401e833b0002 0x6c01789270032))) (q (q (w 0x322c32c40018016 0x51409e8138800f 0x43fe88f9129a 0x433588e48017) (w 0x204013868e8023 0x13f46248548802b 0x273438181408033 0x2554000891b0ad2)) (q (w 0x190200dc001127e 0x44a3401d8002 0xb6000889c804f 0x246a017c001119d) (w 0x449440378002 0xfe000890a807b 0x2542020c00112a9 0x447240438002))))))) (q (q (q (q (q (q (w 0x14e000894c808b 0x24fa02bc0010ff9 0x445b405b8002 0x17e000836880bb) (w 0x2fa2033c00106cd 0x4513406b8002 0x1d6000886e80e3 0x176a03bc0011bdd)) (q (w 0x460e40798002 0x2260008e2c80fb 0x3d62047c0011b69 0x47b9409b8002) (w 0x2c600082c08153 0x24a05ac0011841 0x424c40938002 0x25600080948187))) (q (q (w 0x3652062c0010c39 0x41da40c78002 0x60008c528193 0x2e64021898f00a5) (w 0x40c1ab833281a3 0xe45928b4a81a7 0x21c201cc2130422 0x18cc4e1803909ba)) (q (w 0x35e2a880288073 0x3fc10980490071 0x163c4f140398092 0x1be315806e8093) (w 0x16aa06fc6171b25 0x13dc0944025804a 0x1a6034832481c3 0x59a032c4f700c9)))) (q (q (q (w 0x15dc01440038006 0x3ce2bd802881cf 0xa207ac5b50051 0x160401440fb8b72) (w 0x3f629e81548053 0x170a00bc53d002d 0x14f438341018a7a 0x43629e85c6820b)) (q (w 0x1ee2001c2e70005 0x1fea087c7950576 0xd0402e41158c56 0x19740214117808a) (w 0xbc42b8411980a6 0x151a08ec6ed1942 0x2a08ec11d090a 0x15c208fc14105e2))) (q (q (w 0x2afc19182610a06 0x4861e182e506e6 0xb94090844f157d 0x19942f78057005e) (w 0x4860a083c30cce 0x115c203842707f5 0x9840a185710a12 0xdcc1ba864d04be)) (q (w 0x199c1d0839d0bde 0xdc42a641238cca 0xbcc17881390cae 0x199c2f781230dd6) (w 0x31d409e8f5e8247 0xfa412f82d2824b 0x30540d88657069a 0x34dc274802d08f2))))) (q (q (q (q (w 0x19742f78123007e 0xf0c09283cf0f22 0x48e33380570cca 0x48c32480590a59) (w 0x199402b8125071a 0x48400483c30cce 0x1c402d837f0e3a 0x16637f814100e6)) (q (w 0x152c0a1813d0b75 0x48e35086a30c8e 0x151c13085030045 0x15141bd40238cae) (w 0xefc01641278dd6 0xbc74b80f100ba 0x47c0c183730702 0x152463a80450286))) (q (q (w 0x8c326812714d2 0x1c842a9858d0246 0x1cc0a083c300b2 0x15c32d86ff00e2) (w 0x199c33285ef00b6 0x16602981190136 0xdac2a4811f0dd9 0x16c2ce83c3024e)) (q (w 0xbcc1788138823f 0x31d408f854306f6 0x17bc02b864d024e 0x16c2ce80530cce) (w 0xd34784411f8786 0x34dc0168c150362 0xf3c1b787910242 0x97c130855b0042)))) (q (q (q (w 0x15c08f86570046 0x199c332865d0bde 0xdac02d859d00a6 0x16404d87170786) (w 0x1534375837a8043 0x156c1ce84570286 0x1a8c32486470246 0x15c010859d0d42)) (q (w 0x16c02986670cca 0x1bfc0a040218786 0x26c01b80210047 0x166558805a8043) (w 0x359a08fc3a701e1 0x48601780450192 0x8604d802100e5 0x140c1ba868706e5))) (q (q (w 0x155408e41238dda 0x16c02b807100e6 0x49e02985ef0dd6 0x17bc094c99700e5) (w 0x199c04d8021024e 0xfa010c0530cca 0x8a093caab1846 0x1522010c09b0042)) (q (w 0x482011c6eb0b3a 0x1a4004412b86fe 0x2f409580d900d3 0x29e42c387270a3a) (w 0x8432d809b0232 0xdc05a81288257 0x26c04a812b0253 0x2b437f80408257)))))) (q (q (q (q (q (w 0x133436d412b8256 0x161c04d413189ce 0x11a426384b28267 0x4f609980208277) (w 0x143209fc4490805 0x13dc2a981090152 0xfa084c03701e6 0x1c9c2a980dd1556)) (q (w 0x301401b80f309ee 0x4ac010809b0dba 0x4740a040dd827a 0x199c2d481438dfe) (w 0x26c05a80f30cca 0x154c010805300ae 0xdc06e803d09ea 0x2640a040dd827a))) (q (q (w 0x3cc02089cd027b 0x10a401f41458aa6 0x50e3328142828f 0x26c2c58273016a) (w 0xf427a855300ae 0x3742cc8145006e 0x50a0a2c0530042 0x1b8435680270bea)) (q (w 0x26c2c5827305aa 0x3d430b85bd09ee 0x15c32d8037028a 0x175c2cc855300a6) (w 0x4cc01080dd0baa 0x38408e40dd8042 0x2aac01b40e189ee 0xb6a07ac4f7007e)))) (q (q (q (w 0x1b8436d828d0c5a 0x47604584e70d56 0x178453d8d7d18e1 0x1b2c04382b70432) (w 0x4740958eb505b6 0x8439380dd0e42 0x64452441338cb6 0x29220a1c5e7031e)) (q (w 0x3c0a1819f033a 0x474095813305ae 0x8439380dd0e42 0x67c43941338cb6) (w 0x1ab430c86950bce 0x4ac09986e10dca 0x196c06e80210e4e 0x17c027812c8267))) (q (q (w 0x13e19b83310426 0xc9c097800d0059 0x36017860f00ea 0xce40178ac700b9) (w 0xd5c3aa802c80bf 0x34199805f025b 0xb94276803f009e 0xb94096400d805e)) (q (w 0x2d2c15f802a809f 0x172015c02f009e 0xb94006802b105e 0x5dc0bd8141005e) (w 0x13ac03683ab0012 0x474095837f0266 0x37401087270e42 0xd5c026400d8cb6))))) (q (q (q (q (w 0x1c64316824d049e 0xbc419805d00ea 0xa441d6828d0282 0x4ac307800d0752) (w 0x196c01087270e42 0x43c59f400d81ba 0x31c46ba814918fa 0x3c35686730432)) (q (w 0xae30185190dba 0xbc17280b50dd9 0x50463d80d9009f 0x1bfc015803d09fa) (w 0x3743938721023a 0x3401b80730256 0x50202fc0210cb6 0xac01e84fd009e))) (q (q (w 0x1c9c390811d0dfe 0xdc039812b01ba 0xae010865b001a 0x13e00786ad18e1) (w 0xdc02f80690055 0x196c3938721001a 0x3604d80dd0042 0x16a40a98a43007d)) (q (w 0x9c01e810d09fa 0x8404d8073001a 0x258c034838a8057 0x31ec0bd87270a6e) (w 0x13b4231838e80bf 0x5ec02f8a1502b2 0x1c9c3908c7b0a32 0x37432d802b00bf)))) (q (q (q (w 0x4ac010809b001a 0x17ac0818d688057 0x1784039810d066e 0x21c39082af021b) (w 0x47639384ed056e 0x47437082bd0219 0x1c9c39084ed056e 0x20cc017410d810e)) (q (w 0x3041d580090282 0x476393805d003a 0x5041728755006d 0x34c03e412d805e) (w 0x504172812d005a 0x34e01780370bea 0x1c9c390837f0dfe 0xcba097c20f0cb6))) (q (q (w 0x241a884eb056e 0x474097820f0e4e 0x14c043802b021a 0x3743938721004e) (w 0x4ac010809b0cb6 0x90c07f402b801a 0x4b4069802d0482 0x182c37084eb0756)) (q (w 0x1ae4007805306fe 0x474013812b0056 0x26c06e87270e42 0x21e32d8021001a) (w 0xb411c823b19a5 0x4b406981b502f6 0xa341bf83ab00da 0x34c37f8b3e81a7)))))))) (q (q (q (q (q (q (q (w 0x1c84013811d010e 0x196c06e872700a6 0x8404d802b001e 0xb6a043c00d0256) (w 0x1b8436d828d0c72 0x2fb401e40d389da 0x1bfc02f814100e6 0x14c2fa802f010e)) (q (w 0xac09586b901a6 0x26c39380dd0e42 0x34013865b0042 0x26fc0cd832e80bf) (w 0x1b6c16d8249047a 0x241d684eb0dc2 0xac00786b900be 0x1c9c390812b001a))) (q (q (w 0x196c06e809b0042 0x8f409885e08057 0x3a3c2f0405f89ce 0x139c1a8832f00be) (w 0x3a3c09d86e080bf 0x17c06082db003a 0x1bfc00483ad1b82 0x139c04587270e42)) (q (w 0xf0c1728122803b 0x15c37f80730282 0x199c33280270bea 0x1c9c390837f00a6) (w 0x26c015801d005e 0x8409580dd001a 0x16a4070400d8cb6 0xae21b845a803b)))) (q (q (q (w 0x2d2006c00d0231 0x34ec040405f8df6 0x93431c804c810f 0x8c4061408b8496) (w 0x18c241800b070a 0x194c12f865100ae 0x26e0a08053001a 0x34e01f8ebd006d)) (q (w 0xdc322800d1669 0xda06ec03f0b0e 0x17d40798587132e 0x1b74602817881ff) (w 0x3842cc85a9007a 0x9cc02b8141012a 0x37427680ff0dfe 0x3cc2a987270bea))) (q (q (w 0x3762c58587006e 0x3cc2c38b85006d 0xf207fc6ff012a 0x154c0848057003a) (w 0x9cc2c3803701e6 0x50406e80270b16 0x191405a80ff0dfe 0x18ac75e803e803b)) (q (w 0x3ce59a803e81bb 0x386070825d1dad 0x15c32880550ca5 0x33a02ac645001a) (w 0x1f7c03940cf81d2 0x446c3811681d3 0xa442c6851c81ff 0x42619c83130622))))) (q (q (q (q (w 0x92c0cd82b107b5 0x2dc105810d8666 0x27205bc417014a 0xf6a04ec20b021a) (w 0x14a086c32d0c86 0x1d40078a4f012e 0x4341978d5d03ea 0x1aa04bc05d0216)) (q (w 0xccc01381f5149e 0x274040809713ee 0xce4004830d016e 0x364016834d00ba) (w 0x9a035c0ff0212 0x25e4fb83331c86 0x1d60fa8a4f00e9 0xafc6ba8999004d))) (q (q (w 0x25c03a832f1b82 0x21c0ec8053001a 0xce4035830f0df6 0x364016834d00ba) (w 0x3a5a035c0ff0212 0x1bfc0354087875a 0xd3402e80870b1a 0x42406c802d009a)) (q (w 0x3a4035c03d01fe 0x2de6a88310812f 0x2dc06d804900d9 0x3fc04b80870b1a) (w 0x16342cd40b78672 0x36407882910012 0x1741a6802d032e 0x25e07f8097016e)))) (q (q (q (w 0x27dc0138cd100e5 0x25c071834d00ba 0x124035803f01fe 0x36c1884049805a) (w 0x21c024800900da 0xce4016834d00ba 0x3f4039404981fe 0x28405d80f70302)) (q (w 0x14843c984170e9a 0xbd411081eb069e 0x44c04b80e30632 0x16341d78009023e) (w 0x3fc07881970522 0xcca035c04901b2 0x3c4148806b0e7e 0x25c0718049032e))) (q (q (w 0x2e52024c0ff0672 0x14b4083406b880a 0xf9c1c1838500c6 0x1c404a814107a2) (w 0xb40d886ff00e6 0x3402b80491a6e 0x14c02283c9016a 0x2ac4016406380b6)) (q (w 0x18c014859d0aa6 0x1ac4ad406380b6 0x18e006805300c6 0x34029806b0a31) (w 0x1bec0318587010f 0xc542028df880c7 0xcca04bc00d0a42 0x8841a88075195e)))))) (q (q (q (q (q (w 0x17203ac0bd00a6 0x25c05e80751452 0x16c01681b10092 0x50203ac063007e) (w 0x25e1bf83a7182a 0x16c016804900ea 0x141407280b280eb 0x4e4005809b05e6)) (q (w 0x70c1398385090a 0x1ed41f38651017a 0x180c000851d0172 0xf0c029800d00ae) (w 0x46c1f5400b8282 0x31cc5a085d1182a 0x2c01e84fd18ea 0x50403980710786))) (q (q (w 0x6c402b80490dfe 0x114c35d805b005a 0x172005c075016a 0x2d45568071830a) (w 0x10c00680630106 0x16c01680970016 0x5c2005cd370092 0x1a453c86830d02)) (q (w 0x1b2024c00b0e4e 0x1a240384069814a 0x2d4021800d00a6 0x274344805c80db) (w 0x31ec1868309014a 0x1341d380090086 0x2c024806d00a6 0xeb41d7815900c6)))) (q (q (q (w 0x2c031804900da 0x16a005c00b0f0a 0xb40d8859d0b9a 0x16341d680f100b6) (w 0x2c2a985870052 0xf2005c6fb00c6 0x1bec043402996ce 0x17c5f540498b0e)) (q (w 0xbc172803d00e6 0x17e37f81410016 0x28c06784a301f1 0x4846158f97024a) (w 0xf0c0178381008a 0xd2031c59d0282 0x128c2f689b30006 0x1094013864f17fa))) (q (q (w 0x7c0168963093a 0xb9428388331856 0x16c2ce83c3005e 0x16c03181410632) (w 0x141c00585250092 0x2c7c19a4003807e 0x132408085ed033e 0x40c6028027084a)) (q (w 0x174016849d12c6 0xce406483470692 0x124039802f0006 0xe37f805f0016) (w 0xb40df80c900c5 0x1cc4198c2b00ba 0x50402d805f0a4a 0x1240058507005e))))) (q (q (q (q (w 0xfea001c6ff0006 0x34a005c4350902 0x1bec0298003001a 0x12dc0e38778803f) (w 0xd64c786bf0cc2 0x110c7aa861712d9 0x29cc01a86068093 0x172417a8f170d12)) (q (w 0x10c029800d08a6 0x7c05a8083006e 0x1ec039401f8006 0x2d40a0801f005e) (w 0x1bec00186ff0086 0x1bfc04a8128803f 0xa3a01ac6fb0006 0x154276862b0d16))) (q (q (w 0x3af417882f3007e 0x1ffc0ab84f70dda 0xdc029800d0e4e 0x17e3d380b50006) (w 0x1c8400480dd0181 0x74006872700be 0x1bfc039814100a6 0xbc3d38003006e)) (q (w 0x3db2004c01f006a 0xc01b84f705ca 0x50402980730012 0xbcc02a40098dfe) (w 0x384376856105e2 0x14c2fa800d00ae 0x349c079403589ee 0x403980350b32)))) (q (q (q (w 0x1bfc0a08009004e 0x3400180370e4e 0x1bec029801f003a 0x1bb405580248013) (w 0x31c27a8c2f1a0a 0x7601b805b007a 0x30c01285a71a09 0x7409f84f90142)) (q (w 0x101420581c7096e 0x181c33081350d7e 0x16c6c5803f172a 0x194423c8653006e) (w 0x10c05a8e0b00ba 0x14c041800d0006 0xb3c00e401f8012 0x3447448a630396))) (q (q (w 0x17d40068043149e 0x5b200ec053004e 0x98c24380cb072a 0x1dec1ce84d703ce) (w 0x3543cf87630ee6 0x1b0433081c704f6 0x25ec76b8b9b1c16 0x2e54539860715ca)) (q (w 0x362c334801d0a4a 0xdc021805b00ae 0x24041800d0006 0x14c00f80270bea) (w 0x1d843d7401d8df6 0x29c24184df019a 0xf1c05f401f8b96 0x15fc287876b1942))))))) (q (q (q (q (q (q (w 0x167402b804514d2 0x7a012c55509ee 0x3034287854700b2 0xbd403286ed177e) (w 0x13dc2ce801d0d76 0x16c00180370aaa 0x3034122401f8012 0xf46428019196e)) (q (w 0xbc522802d024e 0x167402b860f003e 0xdc012855509ee 0x66001800900b6) (w 0x4440e7825b0185 0x3b5c1e385cb0816 0x2bc5df850d05f6 0x2fc459a802300ca))) (q (q (w 0x14c02b80270002 0x642aa84f70b3a 0x2d400e80210d76 0xc01b807300a6) (w 0xe37d800900b6 0xe2004c7030019 0x157c598401986ae 0x13b4315808c803b)) (q (w 0x26b45b786ac803f 0x13b423684f90092 0x2c9c28c40218c5a 0x5bc06b8091098a) (w 0x194a011c0e70bc6 0xeda012ca4f04c6 0xc02040358006 0x10600180768073)))) (q (q (q (w 0x312024c0030161 0xc00d40558006 0xe00181048037 0x1540a0870300a5) (w 0x1e40178039000a 0x1d5c15240058072 0x158c2b2838d0ae2 0x7ac60f8068805f)) (q (w 0x1202ac00503de 0xbcc22d40598172 0x18e1e08d4880bf 0x65c07882911aad) (w 0xc12032c00501b2 0xbac5d8832101d6 0xd4c405883a80d3 0x14315801901b2))) (q (q (w 0x2cbc70380608033 0x164040803b183e 0x11b46548031042e 0xc600284ed0c56) (w 0x1410983510229 0x16407d8f328077 0x13b431580e70046 0x178c2308b468047)) (q (w 0x85c7998695008e 0x11e276862b00b2 0x12c03780030045 0xe01d80190062) (w 0x305c00f8f2b06c9 0x13b431586a900c2 0x9b40d680068033 0x2cbc0278449002a))))) (q (q (q (q (w 0x1aa401987ef0dba 0x17c017401f800a 0x8e2b28563071a 0x37a017c7a70009) (w 0xb64045820b041e 0x1fbc02a830f006a 0xd600282830dba 0x7ac0ac82d90115)) (q (w 0xa0c05c87ef0416 0x43c042404f800a 0xa0c0024059800a 0x14742a9809e80bf) (w 0x2b2030c00501b2 0x1200cc65b0032 0x7b4002406d86a2 0x1ce184800480e3))) (q (q (w 0x1203ac0db0009 0x27dc00240779ada 0x1ee3e1800480f3 0x12042c7ef0009) (w 0x5400240818102 0x1669b8004802b 0x307c36786d10bc1 0x28cc009824f0c2e)) (q (w 0x5402a820d1602 0x4e316880f010a 0x24402ac21b0071 0x50402d89c7010f) (w 0x21c0a0408b8072 0xd60368034810f 0xc7c10081e90045 0xe1c0ac82730092)))) (q (q (q (w 0x25402281410786 0x1a2046c0570072 0x24c4d985050a06 0x1140a083c30bda) (w 0x23401f8057004e 0x9c04280350022 0x22c02f802d0c8a 0xd6043814100aa)) (q (w 0x1b402781470045 0x24c17886790aa6 0x16a45f58d53139a 0x21c01a803d09fa) (w 0x19141c380270bda 0xe4045814100aa 0x15e40a0403580ae 0xd40438039006e))) (q (q (w 0xbcc178802a806b 0x15cc03e838d190a 0x354c4e686790cee 0x15c01e80270bda) (w 0x22402e402b8072 0x16cc2d88456809f 0x206c2b9839d0056 0x17b43d1803d1ac6)) (q (w 0x12401c8057004e 0x16403280370282 0x1740458141009e 0x2c011402b806a) (w 0x18c0ed807f0a12 0x14641d084051362 0x17b42a985650ac6 0xd3440d83c3070e)))))) (q (q (q (q (q (w 0x24402480570072 0x2e01686450282 0x21a011cd530071 0xe1c00580371752) (w 0xd402e814100aa 0x2e01c802b004e 0x1efc09c402b8132 0x14fc37684ef05de)) (q (w 0x1e2c01240358aca 0x3400087bf00a2 0x9c2f6870300a6 0x15c015800b06d6) (w 0x3bd400240018072 0xe403081410072 0x2e0178000800b 0xb4005801118d1))) (q (q (w 0xe402d8141000a 0x441c8805c8023 0x504002802d00b6 0x13400940118072) (w 0x4e00080050042 0x4c010cded0079 0x14016800b008a 0x152005c0110282)) (q (w 0x440018141003e 0x158c03f401f8002 0x3b44e6842d0f7e 0x15404887df16e6) (w 0xc01f801f007a 0x44002802d0002 0xf0c1c3800b00ba 0xe01c80570282)))) (q (q (q (w 0x1aa42a98257000d 0x86c4e683730cb6 0xe1c00086031aa6 0x25401080390786) (w 0xb40a08003008a 0x2d6c04c4003800a 0xe402d80030012 0x2604c8002800f)) (q (w 0x1bc02981c9008d 0x401d80310096 0x2e01c8007000a 0x1b5c7428071183d) (w 0x35d419b8531002a 0x6ec10c8c7115fe 0x23c04286ad001e 0xc00280330dba))) (q (q (w 0x2e0058001000e 0x204007c06b0a41 0xe4039807a8023 0x100c2128b70802b) (w 0x14a00fc5a908f2 0x8605a800d0caa 0x95c010806b003d 0x86006805306fa)) (q (w 0x111c313832700f5 0xe4000808f0d56 0x1794366861e804b 0x7c1fe85e30dae) (w 0x5bc00b81990a9a 0x1d400a8021026e 0x4401284fd0b52 0x1c0c0298007001a))))) (q (q (q (q (w 0x2c01e8001000a 0x14c00780030012 0x7240018703001a 0xe4001870300a6) (w 0x2dcc2128d76801f 0x46000821707aa 0x3c00883d9168d 0xc000800b007a)) (q (w 0x1ec029400b8012 0xc009870300ce 0xe40058005000e 0x2400580450052) (w 0x4f2001c005005a 0x16048800d0046 0xe40018037003a 0x1f3c00d80190152))) (q (q (w 0xe40018001001a 0xc6a08036800f 0x1e00380050072 0x157c0068ced01e9) (w 0x40018037000a 0x142af870d0072 0x601c8003006e 0xf43ef80ef0509)) (q (w 0x1400180370002 0xe402b8007008a 0x102001c0430003 0x19b401c40078002) (w 0x23c03b40098006 0x24011400b800e 0x3e381800d8282 0x2d6c02d401180a6)))) (q (q (w 0x24003800b0066 0x382c02e400b8072 0x400880030106 0x1f7c01e4001801e) (w 0x1e4071800d0016 0x600380050002 0x2d438680351e2d 0x440028001008a)) (q (w 0x24001803900ae 0x1e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h63 h64 h108 h114 h125 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2473764 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3935,(R u1 Z5 1),(R u1 Z5 1)⟩,Z913,(R u65 Z1679 65),(R u50 Z2548 50)⟩,⟨⟨(R u71 Z308 71),Z4011,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1074 6),Z1863,Z2793⟩,⟨⟨Z507,Z4104,Z507,Z507⟩,(R (R Z1292 u58 58) u154 154),(R u57 Z2080 57),(R u125 (R u121 Z3148 121) 125)⟩,⟨Z686,(R u32 Z1482 32),Z2361,Z3505⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3955,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z951,(R Z1744 u114 114),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z368,Z4032,Z368,Z368⟩,(R u7 Z1120 7),(R u6 Z1925 6),(R u63 Z2820 63)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4124,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1345 u59 59) u155 155),(R (R Z2168 u105 105) u122 122),(R Z3210 u122 122)⟩,⟨Z735,Z1506,Z2387,Z3651⟩⟩,⟨⟨⟨Z141,(R Z3973 u60 60),Z141,Z141⟩,Z986,Z1778,(R Z2697 u114 114)⟩,⟨⟨Z425,Z4052,Z425,Z425⟩,Z1158,(R u71 Z1993 71),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z593,Z4145,Z593,Z593⟩,(R u32 Z1380 32),Z2283,Z3353⟩,⟨(R Z791 u96 96),(R u32 Z1537 32),Z2421,Z3897⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3993,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1022,Z1826,Z2757⟩,⟨⟨Z472,Z4072,Z472,Z472⟩,(R Z1215 u96 96),Z2035,Z2909⟩,⟨(R u6 Z644 6),Z1417,Z2336,Z3420⟩,⟨(R u50 Z858 50),(R u32 Z1601 32),(R Z2482 u108 108),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3941,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,(R u50 Z1699 50),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z312 71),Z4017,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1086 70),(R Z1875 u5 5),(R Z2804 u114 114)⟩,⟨⟨Z516,Z4109,Z516,Z516⟩,Z1307,Z2124,Z3158⟩,⟨(R u7 Z700 7),Z1486,Z2368,Z3522⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3959,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z963,Z1748,Z2678⟩,⟨⟨(R u1 Z379 1),Z4037,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1129 7),(R u70 Z1940 70),Z2833⟩,⟨⟨Z570,(R Z4129 u60 60),Z570,Z570⟩,Z1354,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3307⟩,⟨(R u32 Z749 32),Z1516,(R u63 Z2394 63),Z3670⟩⟩,⟨⟨⟨Z187,Z3979,Z187,Z187⟩,Z995,Z1786,Z2704⟩,⟨⟨Z437,Z4057,Z437,Z437⟩,(R u32 Z1172 32),(R u71 Z2002 71),Z2890⟩,⟨⟨(R Z602 u5 5),Z4156,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1387 32),(R (R Z2299 u61 61) u173 173),Z3376⟩,⟨(R u1 Z800 1),(R u63 (R u32 Z1541 32) 63),Z2435,Z3903⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3997,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1037,Z1837,Z2761⟩,⟨⟨Z478,Z4078,Z478,Z478⟩,(R u57 Z1226 57),Z2049,(R u57 Z2927 57)⟩,⟨(R u6 Z651 6),(R Z1427 u96 96),Z2341,Z3443⟩,⟨Z872,(R (R (R u32 Z1611 32) u64 64) u160 160),(R Z2486 u108 108),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3945,(R u65 Z26 65),(R u65 Z26 65)⟩,Z931,(R u50 Z1710 50),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4022,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1100 70),Z1905,Z2810⟩,⟨⟨Z526,Z4114,Z526,Z526⟩,(R (R Z1318 u89 89) u122 122),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z720 71),Z1491,Z2374,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3963,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z976 u52 52) u148 148),Z1754,Z2682⟩,⟨⟨(R u1 Z386 1),Z4042,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1144 71),(R u70 Z1950 70),Z2845⟩,⟨⟨(R Z577 u108 108),Z4135,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R Z1371 u89 89) u123 123),Z2214,Z3318⟩,⟨(R u32 Z758 32),(R Z1528 u96 96),(R u63 Z2399 63),Z3746⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3983,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1001,Z1798,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z446,Z4061,Z446,Z446⟩,(R u32 Z1181 32),Z2016,Z2895⟩,⟨⟨(R Z627 u69 69),(R Z4162 u60 60),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1403,(R Z2324 u105 105),Z3384⟩,⟨(R u1 Z811 1),(R u63 Z1553 63),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3907⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4003,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1053 u69 69),Z1848,(R u50 Z2766 50)⟩,⟨⟨Z487,Z4082,Z487,Z487⟩,(R u57 Z1234 57),Z2060,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R u70 Z664 70),Z1445,Z2346,Z3472⟩,⟨(R Z894 u114 114),(R u1 Z1644 1),(R u57 (R u50 Z2496 50) 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3949,(R u65 Z33 65),(R u65 Z33 65)⟩,Z942,Z1730,Z2627⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4027,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1110,(R u6 Z1920 6),(R u63 Z2814 63)⟩,⟨⟨Z532,Z4119,Z532,Z532⟩,Z1322,(R (R (R Z2164 u105 105) u108 108) u122 122),(R u125 Z3188 125)⟩,⟨(R u71 Z727 71),(R u32 Z1496 32),Z2382,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3969,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z982,Z1763,Z2692⟩,⟨⟨(R u65 Z405 65),Z4046,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1152 71),(R u7 Z1965 7),(R Z2858 u127 127)⟩,⟨⟨Z584,Z4141,Z584,Z584⟩,Z1375,(R (R Z2221 u108 108) u123 123),Z3323⟩,⟨Z778,(R Z1533 u96 96),Z2412,Z3866⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3987,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1006,(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2749 u113 113)⟩,⟨⟨Z463,Z4067,Z463,Z463⟩,Z1202,Z2025,Z2903⟩,⟨(R u6 Z635 6),Z1410,Z2332,Z3412⟩,⟨Z845,(R (R Z1583 u96 96) u127 127),Z2469,Z3911⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4007,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1067 6),Z1852,(R u50 Z2771 50)⟩,⟨⟨Z496,(R Z4087 u60 60),Z496,Z496⟩,Z1274,(R u57 Z2072 57),(R (R Z3103 u108 108) u123 123)⟩,⟨(R u70 Z674 70),(R (R Z1453 u61 61) u157 157),Z2357,Z3496⟩,⟨Z902,(R u1 Z1659 1),(R u57 Z2503 57),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3936,(R u1 Z6 1),(R u1 Z6 1)⟩,Z916,(R (R Z1687 u105 105) u113 113),(R u50 Z2560 50)⟩,⟨⟨(R u71 Z309 71),Z4012,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1076 6),Z1866,Z2794⟩,⟨⟨Z510,Z4105,Z510,Z510⟩,(R (R Z1293 u58 58) u154 154),(R u57 Z2081 57),(R u125 (R u121 Z3149 121) 125)⟩,⟨(R u7 Z688 7),(R u32 Z1483 32),Z2362,Z3517⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3956,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z952,(R Z1745 u114 114),(R Z2643 u113 113)⟩,⟨⟨(R u1 Z370 1),Z4033,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1122 7),(R Z1926 u166 166),(R u63 Z2821 63)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4126,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1346 u59 59) u155 155),(R (R Z2169 u108 108) u122 122),Z3301⟩,⟨Z739,Z1512,(R u63 Z2388 63),Z3661⟩⟩,⟨⟨⟨Z161,(R Z3974 u60 60),Z161,Z161⟩,Z987,Z1780,(R Z2699 u114 114)⟩,⟨⟨Z431,Z4053,Z431,Z431⟩,Z1163,(R u71 Z1994 71),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z596,Z4153,Z596,Z596⟩,(R u32 Z1381 32),Z2285,Z3372⟩,⟨Z792,(R u63 (R u32 Z1538 32) 63),(R Z2432 u127 127),Z3900⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3994,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1025 u5 5),Z1828,(R u50 Z2758 50)⟩,⟨⟨Z474,Z4073,Z474,Z474⟩,(R u57 Z1220 57),Z2042,Z2910⟩,⟨(R u6 Z647 6),Z1421,Z2337,Z3422⟩,⟨(R u50 Z860 50),(R (R u32 Z1608 32) u160 160),(R Z2483 u108 108),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,Z926,(R u50 Z1701 50),(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨(R u71 Z313 71),Z4018,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),Z1890,Z2806⟩,⟨⟨Z519,(R Z4110 u60 60),Z519,Z519⟩,Z1309,Z2126,Z3178⟩,⟨(R Z709 u143 143),Z1487,Z2369,Z3524⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3960,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z973 u52 52) u148 148),Z1749,Z2679⟩,⟨⟨(R u1 Z382 1),Z4038,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1132 u151 151),(R u70 Z1944 70),Z2838⟩,⟨⟨Z574,Z4130,Z574,Z574⟩,Z1356,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3313 u96 96) u127 127)⟩,⟨(R u32 Z751 32),Z1517,Z2395,Z3689⟩⟩,⟨⟨⟨Z188,Z3980,Z188,Z188⟩,Z998,Z1789,Z2707⟩,⟨⟨Z440,Z4058,Z440,Z440⟩,(R u32 Z1174 32),(R u71 Z2003 71),Z2892⟩,⟨⟨Z607,Z4158,Z607,Z607⟩,Z1389,(R (R Z2300 u61 61) u173 173),Z3378⟩,⟨(R u1 Z804 1),(R u63 (R u32 Z1543 32) 63),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3904⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3998,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1041,Z1841,Z2762⟩,⟨⟨Z480,Z4079,Z480,Z480⟩,(R u57 Z1229 57),Z2051,(R u57 Z2928 57)⟩,⟨(R u6 Z653 6),Z1428,Z2342,Z3445⟩,⟨Z873,(R (R (R u32 Z1612 32) u64 64) u160 160),(R Z2487 u108 108),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3946,(R u65 Z27 65),(R u65 Z27 65)⟩,Z933,Z1715,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4023,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1102 70),(R u6 Z1909 6),(R u63 Z2811 63)⟩,⟨⟨Z527,Z4115,Z527,Z527⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2142 u58 58) u170 170),(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨(R u71 Z721 71),(R u32 Z1492 32),Z2377,Z3581⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3964,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z977 u52 52) u148 148),Z1757,Z2683⟩,⟨⟨(R Z391 u137 137),Z4043,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1146 71),Z1952,(R Z2853 u127 127)⟩,⟨⟨(R Z578 u108 108),Z4136,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R Z1372 u89 89) u123 123),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3319⟩,⟨Z761,(R Z1529 u96 96),(R u63 Z2401 63),Z3756⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3984,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1002,Z1799,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z451,Z4063,Z451,Z451⟩,Z1186,Z2017,Z2896⟩,⟨⟨(R Z628 u69 69),Z4163,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1404,Z2329,Z3385⟩,⟨(R u65 Z821 65),Z1571,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3908⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4004,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1057,(R Z1849 u108 108),Z2767⟩,⟨⟨Z490,Z4084,Z490,Z490⟩,(R u57 Z1235 57),Z2061,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u70 Z667 70),(R (R Z1450 u61 61) u157 157),Z2348,Z3489⟩,⟨(R Z896 u114 114),(R u1 Z1647 1),(R u57 (R u50 Z2497 50) 57),Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3950,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z945,Z1741,Z2630⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4028,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1113 7),(R u6 Z1921 6),(R u63 Z2815 63)⟩,⟨⟨(R Z548 u140 140),(R Z4120 u60 60),(R Z548 u140 140),(R Z548 u140 140)⟩,Z1325,(R (R Z2165 u105 105) u108 108),(R u125 Z3192 125)⟩,⟨(R u71 Z729 71),(R u32 Z1497 32),Z2383,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3970,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z983,Z1768,Z2693⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4048,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1153 71),(R u7 Z1968 7),Z2859⟩,⟨⟨Z586,Z4142,Z586,Z586⟩,(R u32 Z1376 32),(R (R Z2222 u105 105) u123 123),Z3325⟩,⟨(R Z786 u96 96),Z1534,Z2413,Z3868⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3988,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1008,(R (R Z1821 u44 44) u164 164),Z2753⟩,⟨⟨Z466,Z4068,Z466,Z466⟩,(R Z1210 u96 96),Z2028,Z2906⟩,⟨(R u6 Z638 6),Z1411,Z2333,Z3413⟩,⟨(R u50 Z849 50),(R (R Z1584 u96 96) u127 127),Z2470,Z3912⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4008,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1069 6),Z1853,Z2781⟩,⟨⟨Z498,Z4088,Z498,Z498⟩,Z1275,(R u57 Z2074 57),(R u125 (R u121 Z3136 121) 125)⟩,⟨(R u70 Z676 70),(R (R Z1454 u61 61) u157 157),Z2358,Z3498⟩,⟨Z903,(R Z1661 u161 161),(R u57 Z2505 57),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3939,(R u1 Z15 1),(R u1 Z15 1)⟩,Z919,Z1693,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z310 71),Z4015,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1077 6),Z1869,(R Z2800 u114 114)⟩,⟨⟨Z512,Z4107,Z512,Z512⟩,(R (R Z1294 u58 58) u154 154),(R u57 Z2083 57),(R u125 (R u121 Z3150 121) 125)⟩,⟨(R u7 Z691 7),(R u32 Z1484 32),Z2366,Z3519⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3957,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z953,Z1746,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z373 1),Z4034,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),(R u70 Z1935 70),(R u63 Z2823 63)⟩,⟨⟨Z556,Z4127,Z556,Z556⟩,(R (R Z1347 u59 59) u155 155),Z2170,Z3302⟩,⟨(R u32 Z745 32),Z1513,(R u63 Z2390 63),Z3663⟩⟩,⟨⟨⟨Z163,Z3975,Z163,Z163⟩,Z993,Z1783,Z2700⟩,⟨⟨Z433,Z4054,Z433,Z433⟩,(R u32 Z1168 32),(R u71 Z1997 71),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z599,Z4154,Z599,Z599⟩,Z1383,Z2294,Z3373⟩,⟨(R u1 Z795 1),(R u32 Z1539 32),(R Z2433 u127 127),Z3901⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3995,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1027 u5 5),Z1829,(R u50 Z2759 50)⟩,⟨⟨Z475,(R Z4074 u60 60),Z475,Z475⟩,(R u57 Z1223 57),Z2043,Z2911⟩,⟨(R u6 Z648 6),(R Z1422 u96 96),Z2339,Z3424⟩,⟨(R u50 Z863 50),(R (R (R u32 Z1609 32) u64 64) u160 160),(R Z2484 u108 108),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3943,(R u65 Z23 65),(R u65 Z23 65)⟩,Z928,(R u50 Z1705 50),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4020,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1097 70),(R Z1900 u69 69),Z2807⟩,⟨⟨Z521,Z4111,Z521,Z521⟩,Z1312,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z714 71),Z1488,Z2371,Z3545⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3961,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z974 u52 52) u148 148),Z1751,Z2680⟩,⟨⟨(R u1 Z383 1),Z4039,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1139 71),(R u70 Z1946 70),Z2839⟩,⟨⟨(R Z575 u108 108),Z4132,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1365,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3314 u96 96) u127 127)⟩,⟨Z752,Z1525,(R u63 Z2396 63),Z3690⟩⟩,⟨⟨⟨Z189,Z3981,Z189,Z189⟩,Z999,Z1794,Z2710⟩,⟨⟨Z442,Z4059,Z442,Z442⟩,Z1176,(R u71 Z2004 71),Z2893⟩,⟨⟨Z610,(R Z4159 u60 60),Z610,Z610⟩,(R u32 Z1392 32),(R (R Z2302 u61 61) u173 173),Z3380⟩,⟨(R u1 Z806 1),(R u63 (R u32 Z1544 32) 63),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3905⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3999,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1043,(R Z1846 u108 108),(R u50 Z2764 50)⟩,⟨⟨Z481,Z4080,Z481,Z481⟩,(R u57 Z1231 57),Z2054,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z656 u142 142),Z1434,Z2343,Z3446⟩,⟨Z876,(R (R (R u32 Z1613 32) u64 64) u160 160),(R u57 (R u50 Z2490 50) 57),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3947,(R u65 Z31 65),(R u65 Z31 65)⟩,Z937,Z1721,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4024,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1103 70),(R u6 Z1912 6),Z2812⟩,⟨⟨Z528,Z4117,Z528,Z528⟩,(R (R Z1320 u89 89) u122 122),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z723 71),(R u32 Z1493 32),Z2379,Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3967,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z979,Z1758,Z2690⟩,⟨⟨(R u65 Z396 65),Z4044,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1148 71),Z1958,(R Z2854 u127 127)⟩,⟨⟨(R Z579 u108 108),(R Z4137 u60 60),(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1373 u123 123),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3320⟩,⟨Z769,(R Z1530 u96 96),Z2409,Z3823⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3985,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1003,Z1800,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z457,Z4065,Z457,Z457⟩,Z1193,Z2019,Z2897⟩,⟨⟨(R Z630 u69 69),(R Z4165 u60 60),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1405,Z2330,Z3386⟩,⟨(R u65 Z830 65),Z1572,Z2463,Z3909⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4005,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1060 6),(R Z1850 u108 108),Z2768⟩,⟨⟨Z493,Z4085,Z493,Z493⟩,Z1269,(R u57 Z2067 57),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u70 Z670 70),(R (R Z1451 u61 61) u157 157),Z2351,Z3491⟩,⟨Z898,(R u1 Z1653 1),(R u57 Z2499 57),Z3929⟩⟩⟩,⟨⟨⟨⟨Z35,Z3951,Z35,Z35⟩,Z947,(R Z1742 u114 114),Z2639⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4029 u60 60),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1116 7),(R u6 Z1923 6),(R u63 Z2817 63)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4121,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1336,(R (R (R Z2166 u105 105) u108 108) u122 122),(R u125 Z3194 125)⟩,⟨(R u71 Z730 71),Z1499,(R u63 Z2385 63),Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3971,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z984,Z1769,(R Z2694 u114 114)⟩,⟨⟨Z421,Z4049,Z421,Z421⟩,(R u71 Z1155 71),(R u7 Z1971 7),Z2875⟩,⟨⟨Z590,Z4143,Z590,Z590⟩,Z1377,Z2276,Z3327⟩,⟨(R Z789 u96 96),(R u32 Z1535 32),Z2415,Z3895⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3991,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1013,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u50 Z2754 50)⟩,⟨⟨Z468,Z4069,Z468,Z468⟩,(R Z1213 u96 96),Z2033,Z2907⟩,⟨(R u6 Z641 6),Z1415,Z2334,Z3415⟩,⟨(R u50 Z854 50),(R (R Z1585 u96 96) u127 127),Z2471,Z3915⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4009 u60 60),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1071 6),Z1854,Z2782⟩,⟨⟨Z503,Z4102,Z503,Z503⟩,Z1277,(R u57 Z2076 57),(R u125 (R u121 Z3137 121) 125)⟩,⟨(R u70 Z677 70),(R Z1475 u89 89),Z2359,Z3500⟩,⟨Z905,(R u65 Z1670 65),(R u57 Z2506 57),(R Z3933 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3940,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,(R u50 Z1696 50),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z311 71),Z4016,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1079 u150 150),(R Z1874 u5 5),(R Z2801 u114 114)⟩,⟨⟨Z513,Z4108,Z513,Z513⟩,(R (R Z1295 u58 58) u154 154),Z2117,(R (R u125 Z3155 125) u127 127)⟩,⟨(R u7 Z697 7),(R u32 Z1485 32),Z2367,Z3521⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3958,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z957,Z1747,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z376 1),Z4036,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1127 7),(R u70 Z1938 70),(R u63 Z2824 63)⟩,⟨⟨Z565,Z4128,Z565,Z565⟩,Z1353,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3304⟩,⟨Z746,Z1514,(R u63 Z2392 63),Z3665⟩⟩,⟨⟨⟨Z164,Z3976,Z164,Z164⟩,Z994,Z1784,Z2703⟩,⟨⟨Z434,Z4055,Z434,Z434⟩,Z1170,(R u71 Z2000 71),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z601 u5 5),(R Z4155 u60 60),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1386 32),(R (R Z2297 u61 61) u173 173),Z3375⟩,⟨(R u1 Z798 1),(R u32 Z1540 32),(R Z2434 u127 127),Z3902⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3996,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1035,Z1835,(R u50 Z2760 50)⟩,⟨⟨Z477,Z4075,Z477,Z477⟩,(R u57 Z1225 57),Z2045,(R u57 Z2926 57)⟩,⟨(R u6 Z650 6),(R Z1426 u96 96),Z2340,Z3441⟩,⟨Z866,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2485,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z929,(R u50 Z1707 50),Z2594⟩,⟨⟨Z315,Z4021,Z315,Z315⟩,(R u70 Z1099 70),(R Z1901 u69 69),(R u63 Z2808 63)⟩,⟨⟨Z522,Z4113,Z522,Z522⟩,(R (R Z1317 u89 89) u122 122),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u71 Z717 71),Z1490,Z2372,Z3548⟩⟩,⟨⟨⟨Z88,Z3962,Z88,Z88⟩,(R (R Z975 u52 52) u148 148),Z1752,Z2681⟩,⟨⟨(R u1 Z385 1),Z4040,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1142 71),(R u70 Z1949 70),Z2844⟩,⟨⟨(R Z576 u108 108),Z4134,(R Z576 u108 108),(R Z576 u108 108)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2196 u59 59) u171 171),Z3317⟩,⟨(R u32 Z755 32),Z1526,(R u63 Z2398 63),Z3696⟩⟩,⟨⟨⟨Z190,Z3982,Z190,Z190⟩,Z1000,Z1795,Z2719⟩,⟨⟨Z443,(R Z4060 u60 60),Z443,Z443⟩,(R u32 Z1178 32),Z2011,Z2894⟩,⟨⟨Z619,Z4160,Z619,Z619⟩,(R Z1399 u60 60),(R u125 Z2305 125),Z3382⟩,⟨(R u1 Z809 1),(R u63 Z1547 63),(R (R Z2459 u64 64) u176 176),Z3906⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4000,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1051 u69 69),(R Z1847 u108 108),(R u50 Z2765 50)⟩,⟨⟨Z484,Z4081,Z484,Z484⟩,(R u57 Z1232 57),Z2059,Z3096⟩,⟨(R u70 Z661 70),Z1436,Z2345,Z3469⟩,⟨Z882,Z1640,(R u57 (R u50 Z2493 50) 57),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3948,(R u65 Z32 65),(R u65 Z32 65)⟩,Z939,Z1724,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4026,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1105,(R u6 Z1918 6),Z2813⟩,⟨⟨Z530,Z4118,Z530,Z530⟩,(R Z1321 u122 122),Z2161,(R u125 Z3187 125)⟩,⟨(R u71 Z726 71),(R u32 Z1494 32),Z2380,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3968,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z981,Z1760,Z2691⟩,⟨⟨(R u65 Z399 65),(R Z4045 u60 60),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1150 71),(R u7 Z1962 7),(R Z2856 u127 127)⟩,⟨⟨Z580,Z4138,Z580,Z580⟩,(R (R Z1374 u89 89) u123 123),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3321⟩,⟨Z772,(R Z1531 u96 96),Z2410,Z3854⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3986,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1004,Z1812,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z460,Z4066,Z460,Z460⟩,Z1196,Z2022,Z2902⟩,⟨Z633,Z1409,Z2331,Z3388⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1582 u96 96) u127 127),Z2464,Z3910⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4006,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1063 6),(R Z1851 u108 108),(R u50 Z2770 50)⟩,⟨⟨Z495,Z4086,Z495,Z495⟩,Z1271,(R u57 Z2070 57),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u70 Z673 70),(R (R Z1452 u61 61) u157 157),Z2356,Z3495⟩,⟨Z900,(R u1 Z1656 1),(R u57 Z2502 57),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3952,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z950,(R Z1743 u114 114),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4030,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1118 7),(R u6 Z1924 6),Z2818⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4123,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1344 u59 59) u155 155),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3200⟩,⟨(R u71 Z732 71),Z1500,Z2386,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3972,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z985,Z1775,(R Z2696 u114 114)⟩,⟨⟨Z424,Z4051,Z424,Z424⟩,(R u71 Z1156 71),(R u71 Z1991 71),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z592,(R Z4144 u60 60),Z592,Z592⟩,Z1378,Z2281,Z3352⟩,⟨(R Z790 u96 96),(R u32 Z1536 32),Z2419,Z3896⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3992,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1019,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2755⟩,⟨⟨Z469,Z4071,Z469,Z469⟩,(R Z1214 u96 96),Z2034,Z2908⟩,⟨(R u6 Z642 6),Z1416,Z2335,Z3417⟩,⟨Z856,(R u32 Z1599 32),Z2477,Z3916⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4010 u60 60),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1073 6),Z1860,Z2783⟩,⟨⟨Z506,Z4103,Z506,Z506⟩,(R (R Z1291 u58 58) u154 154),(R u57 Z2078 57),(R u125 (R u121 Z3138 121) 125)⟩,⟨(R u70 Z679 70),Z1481,Z2360,Z3501⟩,⟨Z907,(R u65 Z1673 65),(R u50 Z2547 50),(R Z3934 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
