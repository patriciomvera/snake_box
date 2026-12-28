import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2173218 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (lf 127005338427555) (lf 11806208975238779568176) (lf 196819964190790)) (node (node (lf 1433735) (lf 12483354682) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 128106595147973) (lf 62129856897071)) (node (node (lf 7896026205551422750854) (lf 123155503644696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855785096552530070) (lf 132506252353743) (lf 1720444884026638398)) (node (node (lf 14966579351) (lf 136352327729216) (lf 14966579351) (lf 14966579351)) (lf 35738222026805) (lf 122610245066907) (lf 3424565))) (node (node (node (lf 303109) (lf 3416479) (lf 303109) (lf 303109)) (lf 128104984289447) (lf 5033746499) (lf 136905372803303)) (node (node (lf 1812111379) (lf 15704580202) (lf 1812111379) (lf 1812111379)) (lf 91880723694654925561987088) (lf 120410416439491) (lf 140203773485263)) (node (node (lf 828750302635278472) (lf 128654135607336) (lf 828750302635278472) (lf 828750302635278472)) (lf 35737953542169) (lf 14698569875) (lf 3482023)) (node (node (lf 123708011454621) (lf 131955623329876) (lf 123708011454621) (lf 123708011454621)) (lf 12685107357) (lf 1008926177527169180) (lf 3375425))) (node (node (node (lf 40134926082057) (lf 12483338298) (lf 40134926082057) (lf 40134926082057)) (lf 129204227498147) (lf 5704851525) (lf 131407546245347)) (node (node (lf 46732801187861) (lf 12483436602) (lf 46732801187861) (lf 46732801187861)) (lf 12148170915) (lf 14027432133) (lf 1657386792661942320)) (node (node (lf 2214830107) (lf 139650057355316) (lf 2214830107) (lf 2214830107)) (lf 101717107875993) (lf 118211594469526) (lf 3260687)) (node (node (lf 15235113123) (lf 126458870415456) (lf 15235113123) (lf 15235113123)) (lf 69823350956063) (lf 140202833862863) (lf 3244369))) (node (node (node (lf 1679505) (lf 16107217008) (lf 1679505) (lf 1679505)) (lf 12684992683) (lf 127007083520195) (lf 13429734148749316948012)) (node (node (lf 30238650327059) (lf 15704662122) (lf 30238650327059) (lf 30238650327059)) (lf 846777897163571348) (lf 16040730831) (lf 2040040)) (node (node (lf 1302559) (lf 117660227125306) (lf 1302559) (lf 1302559)) (lf 11584834534455803985946) (lf 8120868937) (lf 3309863)) (node (lf 1368103) (lf 140200551866543) (lf 15101321425) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 106115691421881) (lf 1612349146650951718)) (node (node (lf 1695919) (lf 13422878792) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 1044949476249747652) (lf 132507192090855)) (node (node (lf 2214797333) (lf 136349643374616) (lf 2214797333) (lf 2214797333)) (lf 1515577) (lf 8265082710607389065360) (lf 17114579134)) (node (node (lf 35736342749209) (lf 119860189937736) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977645) (lf 14698586317) (lf 3359031))) (node (node (node (lf 1351813) (lf 3539327) (lf 1351813) (lf 1351813)) (lf 128105521160357) (lf 15235326147) (lf 136904835915945)) (node (node (lf 12013707411) (lf 16644104312) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 981897982156300482) (lf 9372026984762366017742)) (node (node (lf 10404224882845128286226) (lf 100067638165556) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119897) (lf 186922681532436) (lf 3178761)) (node (node (lf 8265006124671624773776) (lf 123159664394326) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 12953559213) (lf 53332690034719) (lf 3522881))) (node (node (node (lf 7379382255801213173892) (lf 14228168788) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167055019) (lf 117111478853827) (lf 131407411962027)) (node (node (lf 117108257235091) (lf 13422960712) (lf 117108257235091) (lf 117108257235091)) (lf 12282388627) (lf 15906480325) (lf 1085498367919587536)) (node (node (lf 4093878293) (lf 116560447045686) (lf 4093878293) (lf 4093878293)) (lf 106115288703129) (lf 5839167561) (lf 3162391)) (node (node (lf 29140078370853) (lf 139653010145376) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405495) (lf 122610245099679) (lf 3473751))) (node (node (node (lf 1417373) (lf 17046741118) (lf 1417373) (lf 1417373)) (lf 15906250925) (lf 118211393151171) (lf 15906726093)) (node (node (lf 87421443301523) (lf 16644186232) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 14966972615) (lf 16712007864)) (node (node (lf 2080595991) (lf 128655343566906) (lf 2080595991) (lf 2080595991)) (lf 103916399648939) (lf 6510157849) (lf 3457321)) (node (lf 56628003282983) (lf 7084410014100092207262) (lf 15504007363) (lf 3539301)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (lf 10920724719606218145828) (lf 869299194305118384) (lf 131407277777095)) (node (node (lf 401425) (lf 14362402902) (lf 401425) (lf 401425)) (lf 16040583343) (lf 1044949476249747592) (lf 140203907735783)) (node (node (lf 101715094462613) (lf 102265856147496) (lf 101715094462613) (lf 101715094462613)) (lf 66524279136309) (lf 14430150867) (lf 3162371)) (node (node (lf 53330676293657) (lf 131954818023496) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187765) (lf 1794205) (lf 3506487))) (node (node (node (lf 188423) (lf 1187973) (lf 188423) (lf 188423)) (lf 8560118009301034123400) (lf 14161633475) (lf 132506789159081)) (node (node (lf 14161207443) (lf 10201735192) (lf 14161207443) (lf 14161207443)) (lf 132504104607917) (lf 5167996997) (lf 9372026984762097385646)) (node (node (lf 120409073885339) (lf 116560312827956) (lf 120409073885339) (lf 120409073885339)) (lf 66524279021593) (lf 1761367) (lf 3195149)) (node (node (lf 11208532131) (lf 136353804124246) (lf 11208532131) (lf 11208532131)) (lf 7084401006900703232156) (lf 69825364451415) (lf 3211591))) (node (node (node (lf 630801) (lf 14630821978) (lf 630801) (lf 630801)) (lf 1417261) (lf 954875284611965060) (lf 1071986469458493610)) (node (node (lf 117110136316053) (lf 14362484822) (lf 117110136316053) (lf 117110136316053)) (lf 1482805) (lf 6376005711) (lf 1085498367650955440)) (node (node (lf 12684861595) (lf 126456051843126) (lf 12684861595) (lf 12684861595)) (lf 136901614280857) (lf 8120967255) (lf 3162395)) (node (node (lf 88253503491431971867082756) (lf 139653412798566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691372719) (lf 140202699579551) (lf 3318163))) (node (node (node (lf 253969) (lf 10201653272) (lf 253969) (lf 253969)) (lf 8707709976289488486564) (lf 7896134315035445444742) (lf 1080994218401956012)) (node (node (lf 118208171548823) (lf 98966247473176) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579666835849238) (lf 1712209) (lf 876635)) (node (node (lf 10805829787) (lf 109964048269376) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 6376087579) (lf 3244331)) (node (lf 88859811084653856798556166) (lf 9371810785588483047582) (lf 1053968771877191842) (lf 3457383)))) (node (node (node (node (lf 873787397950718084) (lf 3162491) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920724719606218129416) (lf 869298094524989600) (lf 1071984270166999206)) (node (node (lf 1450129) (lf 15033491552) (lf 1450129) (lf 1450129)) (lf 62126769446959) (lf 12175256455500821782594) (lf 140203907735727)) (node (node (lf 101715631349909) (lf 117659019165736) (lf 101715631349909) (lf 101715631349909)) (lf 31339772715033) (lf 14698602707) (lf 3227907)) (node (node (lf 123705863954585) (lf 119860995244116) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665325) (lf 1843405) (lf 3178813))) (node (node (node (lf 1237127) (lf 12080685108) (lf 1237127) (lf 1237127)) (lf 96218878664867) (lf 4899512387) (lf 1080992019110232232)) (node (node (lf 29138736029715) (lf 12080783412) (lf 29138736029715) (lf 29138736029715)) (lf 8855301943827497320592) (lf 14027432139) (lf 62129856716849)) (node (node (lf 837756402579759250) (lf 126455917625396) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297269) (lf 118211661586583) (lf 3326221)) (node (node (lf 11476983971) (lf 128657491050586) (lf 11476983971) (lf 11476983971)) (lf 69823350956091) (lf 123710025195679) (lf 3195211))) (node (node (node (lf 630829) (lf 15436128358) (lf 630829) (lf 630829)) (lf 4094009381) (lf 56630687883331) (lf 7584194667)) (node (node (lf 7822230220957683957892) (lf 15033573472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916265447603) (lf 7449862223) (lf 1728691)) (node (node (lf 1319069) (lf 139650191573046) (lf 1319069) (lf 1319069)) (lf 136901614182553) (lf 8120885273) (lf 3178785)) (node (node (lf 99517413531813) (lf 136355548954736) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117023) (lf 9371950412022486253726) (lf 3490145))) (node (node (node (lf 1302673) (lf 12080701492) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 4899528773) (lf 62129856929871)) (node (node (lf 118209782210711) (lf 109961363914776) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091735) (lf 101553310987325458780586000) (lf 1941693)) (node (node (lf 10671579287) (lf 123158187999296) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 14967070875) (lf 3260721)) (node (lf 100617059377319) (lf 35738356260897) (lf 23891312676) (lf 3342701))))) (node (node (node (node (node (lf 286739) (lf 3457393) (lf 286739) (lf 286739)) (lf 127005875298467) (lf 11806208975238779568160) (lf 196819964190758)) (node (node (lf 1695879) (lf 12885426183) (lf 1695879) (lf 1695879)) (lf 12819243183) (lf 128107132035271) (lf 69826572574799)) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (lf 828762948696850582) (lf 123709085556937) (lf 140203773386943)) (node (node (lf 14966841503) (lf 139650862661696) (lf 14966841503) (lf 14966841503)) (lf 35738222026797) (lf 999919527894007962) (lf 3473717))) (node (node (node (lf 565253) (lf 3359103) (lf 565253) (lf 565253)) (lf 101716168335497) (lf 13356277955) (lf 132506789404873)) (node (node (lf 1234000593027235859) (lf 16107044871) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 91882494582086001678942224) (lf 129206509461699) (lf 140203773485231)) (node (node (lf 828750302635262088) (lf 131952670539816) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524816023605) (lf 8043744303020015894674) (lf 3514795)) (node (node (lf 123708011454617) (lf 136353669906516) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138605) (lf 1826911) (lf 3408193))) (node (node (node (lf 79791760533807327459983364) (lf 12885991488) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167038635) (lf 5704884293) (lf 131407546245291)) (node (node (lf 83418980732527781374738436) (lf 12885426193) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12148170899) (lf 1712333) (lf 1657386792527724592)) (node (node (lf 1946378261) (lf 102266795671606) (lf 1946378261) (lf 1946378261)) (lf 136901614297257) (lf 122060220711062) (lf 3293455)) (node (node (lf 8338730055520019054755) (lf 128657893703776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 34638576148527) (lf 140202833862815) (lf 3391829))) (node (node (node (lf 1286277) (lf 16643981317) (lf 1286277) (lf 1286277)) (lf 15906218155) (lf 118211393167559) (lf 16175177963)) (node (node (lf 47832446984211) (lf 16107044881) (lf 47832446984211) (lf 47832446984211)) (lf 828761849185206420) (lf 13893198023) (lf 16712007864)) (node (node (lf 2214846491) (lf 119859250413626) (lf 2214846491) (lf 2214846491)) (lf 105016045559987) (lf 5704851481) (lf 3375401)) (node (lf 30239321546787) (lf 140200551866527) (lf 15101321377) (lf 3424613)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (lf 8486322024707295297670) (lf 106115691421873) (lf 131407277777123)) (node (node (lf 927837191354318982) (lf 14227767303) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 936859236700815496) (lf 140203907735787)) (node (node (lf 2214797321) (lf 139648178307096) (lf 2214797321) (lf 2214797321)) (lf 35737953558581) (lf 8855378520966094717072) (lf 140203706269886)) (node (node (lf 53330676293663) (lf 123158724870216) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977629) (lf 1794261) (lf 3408183))) (node (node (node (lf 1613957) (lf 1089543) (lf 1613957) (lf 1613957)) (lf 6789194545579406164104) (lf 13624729795) (lf 128108608430249)) (node (node (lf 14161191059) (lf 17046683655) (lf 14161191059) (lf 14161191059)) (lf 132504104607919) (lf 1053955576194228418) (lf 9372026984762366017710)) (node (node (lf 10404368998033204142098) (lf 102266661453876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953443865) (lf 14295916693) (lf 3211529)) (node (node (lf 8265006124671624741008) (lf 126458199326806) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 12953559197) (lf 69825498701911) (lf 3547567))) (node (node (node (lf 7379454313395251101828) (lf 14362001413) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129205167022243) (lf 117111747322053) (lf 131407411765419)) (node (node (lf 117110136283283) (lf 14227767313) (lf 117110136283283) (lf 117110136283283)) (lf 12550824099) (lf 1941709) (lf 1085498367919587504)) (node (node (lf 10478020867438799962132) (lf 117659958689846) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 136902151184565) (lf 8120885333) (lf 3227927)) (node (node (lf 3020234789) (lf 128658296356966) (lf 3020234789) (lf 3020234789)) (lf 106115691405487) (lf 140202699612367) (lf 3490135))) (node (node (node (lf 1679517) (lf 1105937) (lf 1679517) (lf 1679517)) (lf 12684992677) (lf 127007486173379) (lf 15906726061)) (node (node (lf 100615582834835) (lf 17046683665) (lf 100615582834835) (lf 100615582834835)) (lf 1396149973103861798) (lf 16040714439) (lf 1040491)) (node (node (lf 4228112407) (lf 131953878499386) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 8120967193) (lf 3522857)) (node (lf 56628540153895) (lf 9371810785588751548590) (lf 15504007331) (lf 3359079)))) (node (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (lf 10920688686960707141640) (lf 869299194305118368) (lf 131407277777063)) (node (node (lf 663569) (lf 14630469639) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 1044949476249731208) (lf 132507192058063)) (node (node (lf 101715631349911) (lf 105564391079976) (lf 101715631349911) (lf 101715631349911)) (lf 35737953558569) (lf 14698586323) (lf 3187075)) (node (node (lf 87046200935750735069642768) (lf 136352864600136) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557187757) (lf 15101239501) (lf 3522871))) (node (node (node (lf 319495) (lf 10201636888) (lf 319495) (lf 319495)) (lf 8560118009301034107016) (lf 15235375299) (lf 136904835670185)) (node (node (lf 14161240211) (lf 11274616849) (lf 14161240211) (lf 14161240211)) (lf 132504104607913) (lf 5436448837) (lf 1974385)) (node (node (lf 102815008776339) (lf 117659824472116) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719541) (lf 1540282755446259734) (lf 3244301)) (node (node (lf 11476967587) (lf 139652339056726) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 123710025195735) (lf 3227975))) (node (node (node (lf 368645) (lf 15033171973) (lf 368645) (lf 368645)) (lf 3020251173) (lf 1630279) (lf 1062978719843958954)) (node (node (lf 117110136348821) (lf 14630469649) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674337476644) (lf 6375989323) (lf 1085497268139327664)) (node (node (lf 1286299) (lf 128655075131446) (lf 1286299) (lf 1286299)) (lf 106115288604825) (lf 6510272537) (lf 3244315)) (node (node (lf 95119098552483) (lf 131957099724906) (lf 95119098552483) (lf 95119098552483)) (lf 106115691372703) (lf 8265145767599913156766) (lf 3408225))) (node (node (node (lf 385041) (lf 11274616839) (lf 385041) (lf 385041)) (lf 1433647) (lf 8486430125394151096454) (lf 1957999)) (node (node (lf 118209782161559) (lf 100065759117336) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036613654) (lf 62128917192783) (lf 876603)) (node (node (lf 10805829783) (lf 116561118134336) (lf 10805829783) (lf 10805829783)) (lf 102816351084699) (lf 1558297154224209946) (lf 3309867)) (node (lf 96218610196643) (lf 9371806279240076607646) (lf 7315431461) (lf 3539303)))) (node (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 1597507) (lf 1044962122311188646)) (node (node (lf 1712273) (lf 15435874311) (lf 1712273) (lf 1712273)) (lf 35737416605737) (lf 129206509478091) (lf 140203773485287)) (node (node (lf 6789122479188201341064) (lf 119858042454056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136297) (lf 14430134467) (lf 3293443)) (node (node (lf 123708011454623) (lf 123159530176596) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665309) (lf 1843357) (lf 3277117))) (node (node (node (lf 1368199) (lf 12214255621) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 5167947843) (lf 1117024664621220008)) (node (node (lf 29139004465171) (lf 12214255633) (lf 29139004465171) (lf 29139004465171)) (lf 8855301943827363070096) (lf 13758980293) (lf 62129722499121)) (node (node (lf 981871590655615122) (lf 128654940913716) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719529) (lf 122609976533143) (lf 3162383)) (node (node (lf 12013854883) (lf 131956025983066) (lf 12013854883) (lf 12013854883)) (lf 35738356211759) (lf 123710025162959) (lf 3440973))) (node (node (node (lf 9887797121271134814212) (lf 15704342533) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315365933) (lf 98530627489893313900199942) (lf 7315742797)) (node (node (lf 7822230220957885309060) (lf 15435874321) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103916265447573) (lf 14027448523) (lf 15168323762)) (node (node (lf 12684861589) (lf 105565599039546) (lf 12684861589) (lf 12684861589)) (lf 7084382990303170461848) (lf 6510256201) (lf 3211553)) (node (node (lf 774711505958748292) (lf 139654083887216) (lf 774711505958748292) (lf 774711505958748292)) (lf 105015911309487) (lf 1843297) (lf 3514795))) (node (node (node (lf 1433745) (lf 12214255623) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 40136939708425) (lf 62129856929839)) (node (node (lf 6715326495144419672198) (lf 116558433779736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642841239) (lf 114912858317001) (lf 1933500)) (node (node (lf 12819095707) (lf 126456722931776) (lf 12819095707) (lf 12819095707)) (lf 846779546229620890) (lf 14698569931) (lf 3309873)) (node (lf 127005338443943) (lf 35738356162593) (lf 195720318058532) (lf 3285391))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 11806208975238511067168) (lf 1612349146650951718)) (node (node (lf 1433759) (lf 12886007872) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 114912455614601) (lf 69826438324327)) (node (node (lf 13745439023113) (lf 128653061865496) (lf 13745439023113) (lf 13745439023113)) (lf 855785096552431766) (lf 132505178579145) (lf 17114710238)) (node (node (lf 8191210140627843104918) (lf 116561655005256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026781) (lf 15101288661) (lf 3506485))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (lf 128105521160359) (lf 13624713411) (lf 132506789404841)) (node (node (lf 10134659219) (lf 16107233392) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 129207314800843) (lf 140203773452495)) (node (node (lf 50029725442067) (lf 136350717116456) (lf 50029725442067) (lf 50029725442067)) (lf 31339638497305) (lf 1744981) (lf 3547567)) (node (node (lf 7084274890716363292816) (lf 139652204838996) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138589) (lf 53332690034775) (lf 3440961))) (node (node (node (lf 110512261243017) (lf 13422862408) (lf 110512261243017) (lf 110512261243017)) (lf 102816082649251) (lf 97926090784102505085681668) (lf 130307900334251)) (node (node (lf 86321931657363) (lf 12886089792) (lf 86321931657363) (lf 86321931657363)) (lf 12550856883) (lf 15906513101) (lf 132507192107241)) (node (node (lf 4093878299) (lf 105565330604086) (lf 4093878299) (lf 4093878299)) (lf 136901614297241) (lf 999917328870719638) (lf 3391763)) (node (node (lf 1351717) (lf 131956428636256) (lf 1351717) (lf 1351717)) (lf 34638576148511) (lf 122610245099727) (lf 3490133))) (node (node (node (lf 1417349) (lf 16644087928) (lf 1417349) (lf 1417349)) (lf 11879686309) (lf 127007486189767) (lf 132507057873101)) (node (node (lf 47832447049751) (lf 16107315312) (lf 47832447049751) (lf 47832447049751)) (lf 846776247694688404) (lf 14966972619) (lf 2039992)) (node (node (lf 2214846487) (lf 123157785346106) (lf 2214846487) (lf 2214846487)) (lf 105016045559979) (lf 8120868889) (lf 3408169)) (node (lf 56627600613411) (lf 140200551833775) (lf 123709957996704) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 106115691389089) (lf 128108608643271)) (node (node (lf 139273) (lf 14228185172) (lf 139273) (lf 139273)) (lf 12819226791) (lf 8560226109437932765320) (lf 132507192090831)) (node (node (lf 84626873552489231146975240) (lf 98967321215016) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 31339772813353) (lf 8855446076609906966672) (lf 140203706269886)) (node (node (lf 35736342732825) (lf 126457259802696) (lf 35736342732825) (lf 35736342732825)) (lf 11658630518499585654812) (lf 14698586269) (lf 3424567))) (node (node (node (lf 1105927) (lf 1106053) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 14161600707) (lf 136905372803273)) (node (node (lf 10403111059) (lf 17046757502) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 1053962173398221003) (lf 8855513644349823500462)) (node (node (lf 102815008792731) (lf 105565196386356) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023593) (lf 14295802005) (lf 3227913)) (node (node (lf 2617548835) (lf 128657222615126) (lf 2617548835) (lf 2617548835)) (lf 12685058221) (lf 69825498701903) (lf 3342661))) (node (node (node (lf 237585) (lf 14362386518) (lf 237585) (lf 237585)) (lf 837765199746654370) (lf 918844288368394372) (lf 1071986469458690250)) (node (node (lf 99516339658901) (lf 14228267092) (lf 99516339658901) (lf 99516339658901)) (lf 12550824083) (lf 1695823) (lf 8892402629997261095088)) (node (node (lf 10805813403) (lf 119858981978166) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 5839167513) (lf 3277079)) (node (node (lf 3557105701) (lf 131956831289446) (lf 3557105701) (lf 3557105701)) (lf 106115691405471) (lf 140202699612319) (lf 3359067))) (node (node (node (lf 1679533) (lf 1187975) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 127008023044291) (lf 16175177933)) (node (node (lf 118207768879251) (lf 17046839422) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973103861782) (lf 16040845519) (lf 1040475)) (node (node (lf 6375596055) (lf 136351925076026) (lf 6375596055) (lf 6375596055)) (lf 105015911276715) (lf 8120770585) (lf 3162411)) (node (lf 56628540137507) (lf 9371810785588751548574) (lf 15772442819) (lf 3408231)))) (node (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (lf 10920724715757726105608) (lf 869299194305052832) (lf 131407143297191)) (node (node (lf 1187977) (lf 14630838362) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 50032947060803) (lf 132507192058031)) (node (node (lf 101715094462601) (lf 109962437656616) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558553) (lf 14295916739) (lf 3195139)) (node (node (lf 106113677910173) (lf 139651399532616) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187741) (lf 1843413) (lf 3359035))) (node (node (node (lf 581639) (lf 11275378728) (lf 581639) (lf 581639)) (lf 10994520702001000833058) (lf 8338874188302428700867) (lf 1117024664621465800)) (node (node (lf 7748434236364146507923) (lf 11275477032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7084346957107568115856) (lf 7315497029) (lf 62129856946257)) (node (node (lf 120409073901723) (lf 119858847760436) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974313) (lf 122609976631495) (lf 3260685)) (node (node (lf 12013838499) (lf 123159932829786) (lf 12013838499) (lf 12013838499)) (lf 35738356244535) (lf 123710025195727) (lf 3293511))) (node (node (node (lf 368669) (lf 15033475168) (lf 368669) (lf 368669)) (lf 3288703013) (lf 56630687899719) (lf 1071985919098699946)) (node (node (lf 6641530511650192507012) (lf 14630920282) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674337476628) (lf 6375989319) (lf 1859795)) (node (node (lf 10805813397) (lf 131953610063926) (lf 10805813397) (lf 10805813397)) (lf 136902151184553) (lf 8120885321) (lf 3277083)) (node (node (lf 99517145063587) (lf 136355146301546) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117047) (lf 9371954918371161129118) (lf 3440993))) (node (node (node (lf 647185) (lf 11275395112) (lf 647185) (lf 647185)) (lf 3288719399) (lf 8486466157489704943750) (lf 62129856929895)) (node (node (lf 118208171532435) (lf 102264782405656) (lf 118208171532435) (lf 118208171532435)) (lf 101717107957911) (lf 62128917192781) (lf 745531)) (node (node (lf 12819112095) (lf 117660629778496) (lf 12819112095) (lf 12819112095)) (lf 855787295844221098) (lf 14967070931) (lf 3178801)) (node (lf 100616656707747) (lf 1581121) (lf 23891640388) (lf 3391851)))) (node (node (node (node (lf 73733) (lf 3195259) (lf 73733) (lf 73733)) (lf 92919941079177) (lf 4765294659) (lf 1071984270166769830)) (node (node (lf 1204243) (lf 15436144742) (lf 1204243) (lf 1204243)) (lf 62126769446957) (lf 129206375243971) (lf 131407411994831)) (node (node (lf 720660063086346376) (lf 123156577386536) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524279136281) (lf 14430134419) (lf 3416479)) (node (node (lf 106113677893785) (lf 126458065109076) (lf 106113677893785) (lf 106113677893785)) (lf 12685107381) (lf 1745101) (lf 3309885))) (node (node (node (lf 1630343) (lf 12214902838) (lf 1630343) (lf 1630343)) (lf 129204361732267) (lf 5704818755) (lf 1925227)) (node (node (lf 46732801122323) (lf 12215001142) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 1679563) (lf 1657386792662171728)) (node (node (lf 981886983818403986) (lf 131953475846196) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115288719513) (lf 122060220809414) (lf 3211535)) (node (node (lf 15235080355) (lf 136354072559706) (lf 15235080355) (lf 15235080355)) (lf 35738356211743) (lf 140202833862871) (lf 3178833))) (node (node (node (lf 1286289) (lf 15704563818) (lf 1286289) (lf 1286289)) (lf 11879686315) (lf 113812943986883) (lf 7584194637)) (node (node (lf 1237015) (lf 15436226662) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 14027448519) (lf 2039929)) (node (node (lf 1286293) (lf 109963645616186) (lf 1286293) (lf 1286293)) (lf 9150449853405433495704) (lf 8120967253) (lf 3227941)) (node (node (lf 810742502000967812) (lf 139654620758136) (lf 810742502000967812) (lf 810742502000967812)) (lf 105015911309471) (lf 53332689952801) (lf 3539297))) (node (node (node (lf 1695889) (lf 12214919222) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 4899512329) (lf 69826572574823)) (node (node (lf 7895918115861830975622) (lf 117657945423896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642742935) (lf 123709085573321) (lf 2089087)) (node (node (lf 14966579355) (lf 128655746220096) (lf 14966579355) (lf 14966579355)) (lf 855786745484361882) (lf 14698569883) (lf 3375413)) (node (lf 127005875314855) (lf 35738221944865) (lf 195720318058532) (lf 3375473))))) (node (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (lf 6715398561535624495238) (lf 11806208974138999439392) (lf 196819494158374)) (node (node (lf 1695903) (lf 13422362631) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 128106595147913) (lf 69826438291535)) (node (node (lf 2214797335) (lf 131951596797976) (lf 2214797335) (lf 2214797335)) (lf 855784546461073558) (lf 132506252353737) (lf 17114710206)) (node (node (lf 1318945) (lf 117661166649416) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 1843419) (lf 3522869))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (lf 128104984289445) (lf 14161584323) (lf 136904835915977)) (node (node (lf 10403094675) (lf 16643981319) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 129207314768067) (lf 140203773452463)) (node (node (lf 50029859659795) (lf 139649252048936) (lf 50029859659795) (lf 50029859659795)) (lf 66524279119913) (lf 5704818709) (lf 3383707)) (node (node (lf 8264866511433774596240) (lf 119861129461846) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12953559221) (lf 53332690034767) (lf 3473729))) (node (node (node (lf 6198790635083801870468) (lf 14227767301) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129204361715875) (lf 112713432342723) (lf 131407411962059)) (node (node (lf 99516071190675) (lf 13422362641) (lf 99516071190675) (lf 99516071190675)) (lf 12282388643) (lf 1679557) (lf 132507192107185)) (node (node (lf 2214830101) (lf 109963377180726) (lf 2214830101) (lf 2214830101)) (lf 106115288703145) (lf 6510272597) (lf 3227925)) (node (node (lf 3557072931) (lf 136354475212896) (lf 3557072931) (lf 3557072931)) (lf 69823216705591) (lf 140202699612375) (lf 3359063))) (node (node (node (lf 1679493) (lf 17046683653) (lf 1679493) (lf 1679493)) (lf 12685025453) (lf 127008023060679) (lf 132507057873069)) (node (node (lf 84023517438318590189256710) (lf 16643981329) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 846777897163456660) (lf 16040714443) (lf 16712007864)) (node (node (lf 4228128799) (lf 126456320278586) (lf 4228128799) (lf 4228128799)) (lf 105016045559963) (lf 8120967241) (lf 3424553)) (node (lf 30239724216359) (lf 140200551833759) (lf 15772475619) (lf 3506533)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (lf 26940786663461) (lf 7121298999747529801888) (lf 128108608643239)) (node (node (lf 270353) (lf 14362001415) (lf 270353) (lf 270353)) (lf 16040452263) (lf 1044945627757707400) (lf 132507192090799)) (node (node (lf 88520954929301) (lf 100066832859176) (lf 88520954929301) (lf 88520954929301)) (lf 31339772813337) (lf 8855446076609772716176) (lf 140203706269886)) (node (node (lf 53330676293661) (lf 128656283091016) (lf 53330676293661) (lf 53330676293661)) (lf 11658617006051033448476) (lf 1794253) (lf 3473719))) (node (node (node (lf 73735) (lf 1089553) (lf 73735) (lf 73735)) (lf 8560118005452542083208) (lf 15235342531) (lf 136905372803241)) (node (node (lf 12013723795) (lf 10200743953) (lf 12013723795) (lf 12013723795)) (lf 132503030833321) (lf 1679437) (lf 9372026984762365821102)) (node (node (lf 102814874558611) (lf 109963242962996) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023577) (lf 117112082825364) (lf 3178765)) (node (node (lf 2885984291) (lf 131955757547606) (lf 2885984291) (lf 2885984291)) (lf 12685058205) (lf 69825498701855) (lf 3162439))) (node (node (node (lf 368657) (lf 14630469637) (lf 368657) (lf 368657)) (lf 1053937981860438178) (lf 954875284410613892) (lf 1071986469458690218)) (node (node (lf 117108525703317) (lf 14362001425) (lf 117108525703317) (lf 117108525703317)) (lf 6863008549520194945170) (lf 5436465223) (lf 1085498367919390896)) (node (node (lf 10537361557) (lf 123157516910646) (lf 10537361557) (lf 10537361557)) (lf 136901614280873) (lf 6510272585) (lf 3490073)) (node (node (lf 3557138469) (lf 136354877866086) (lf 3557138469) (lf 3557138469)) (lf 140200686117051) (lf 140202699579599) (lf 3391835))) (node (node (node (lf 918828892453732484) (lf 10200743943) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906349229) (lf 127008023109831) (lf 16175177901)) (node (node (lf 100615985504407) (lf 92369177608216) (lf 100615985504407) (lf 100615985504407)) (lf 1396146674501730326) (lf 8781650092566125297862) (lf 1040443)) (node (node (lf 6375858207) (lf 139650460008506) (lf 6375858207) (lf 6375858207)) (lf 105015911276699) (lf 1794139) (lf 3195179)) (node (lf 56628540203047) (lf 9371810785588751483038) (lf 15772442787) (lf 3424615)))) (node (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (lf 10920724719606218145800) (lf 869299194036617376) (lf 1071984270166999238)) (node (node (lf 1319057) (lf 15033171975) (lf 1319057) (lf 1319057)) (lf 35737416622121) (lf 50033081278531) (lf 140203907735759)) (node (node (lf 88520954912905) (lf 116559507521576) (lf 88520954912905) (lf 88520954912905)) (lf 66524816023607) (lf 14295916691) (lf 3219847)) (node (node (lf 106113677910169) (lf 117661971955796) (lf 106113677910169) (lf 106113677910169)) (lf 12953559227) (lf 15101239453) (lf 3391803))) (node (node (node (lf 1122439) (lf 12080021509) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 1613893) (lf 1117024664621465768)) (node (node (lf 1220629) (lf 12080021521) (lf 1220629) (lf 1220629)) (lf 8855234388183685070992) (lf 12249124497688531386436) (lf 62129856946225)) (node (node (lf 120409073868947) (lf 123157382692916) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974297) (lf 122609976631447) (lf 3293453)) (node (node (lf 15235063971) (lf 126458467762266) (lf 15235063971) (lf 15235063971)) (lf 35738356244511) (lf 140202833862875) (lf 3162443))) (node (node (node (lf 630813) (lf 15435874309) (lf 630813) (lf 630813)) (lf 4094042157) (lf 56630151012419) (lf 1941613)) (node (node (lf 7822122132367603810436) (lf 15033171985) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387139475112755220) (lf 7449731143) (lf 1859763)) (node (node (lf 12684894365) (lf 136351656640566) (lf 12684894365) (lf 12684894365)) (lf 136902151184537) (lf 5839069209) (lf 3490077)) (node (node (lf 99517413499043) (lf 139653681234026) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117039) (lf 9371954918370892693662) (lf 3473761))) (node (node (node (lf 9961593105864873607174) (lf 12080021511) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449485359) (lf 1646665) (lf 69826572574827)) (node (node (lf 118209782145171) (lf 105563317338136) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091751) (lf 62128917192777) (lf 1702429935492874298)) (node (node (lf 14966595743) (lf 119859653066816) (lf 14966595743) (lf 14966595743)) (lf 855787295844221082) (lf 14967070923) (lf 3211569)) (node (lf 127004935774371) (lf 35738356260913) (lf 23891640356) (lf 3309933)))) (node (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (lf 101716705222823) (lf 5033730115) (lf 1071983720075411622)) (node (node (lf 1543675923) (lf 15704342535) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 129207314784459) (lf 131407411994799)) (node (node (lf 828746454143238280) (lf 126455112319016) (lf 828746454143238280) (lf 828746454143238280)) (lf 35737953542185) (lf 14698569923) (lf 3449251)) (node (node (lf 123705863938201) (lf 128657088397396) (lf 123705863938201) (lf 123705863938201)) (lf 12685107373) (lf 1745053) (lf 3350935))) (node (node (node (lf 1122313) (lf 12482723845) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 5167980613) (lf 13355938164705535279146)) (node (node (lf 46732801155093) (lf 12482723857) (lf 46732801155093) (lf 46732801155093)) (lf 12550840499) (lf 15906480331) (lf 1657386792662171696)) (node (node (lf 1286173) (lf 136351522422836) (lf 1286173) (lf 1286173)) (lf 136902151184567) (lf 122060220809366) (lf 3244303)) (node (node (lf 12013887651) (lf 139652607492186) (lf 12013887651) (lf 12013887651)) (lf 69823350956087) (lf 123710025162911) (lf 3211601))) (node (node (node (lf 1417361) (lf 16107044869) (lf 1417361) (lf 1417361)) (lf 11611234469) (lf 118210990497987) (lf 7584194605)) (node (node (lf 47832447000599) (lf 15704342545) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163571364) (lf 14966989007) (lf 25233924152)) (node (node (lf 1548445) (lf 116560715481146) (lf 1548445) (lf 1548445)) (lf 1531963) (lf 6510256153) (lf 3309861)) (node (lf 810742502202318980) (lf 140200551866551) (lf 1585320401457250336) (lf 3375461))) (node (node (node (lf 1302663) (lf 12482723847) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 5436416009) (lf 62129856897103)) (node (node (lf 7896026205551489900678) (lf 119856968712216) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 855785096552530086) (lf 132505178595529) (lf 8523735103)) (node (node (lf 12819095703) (lf 131954281152576) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 14698504347) (lf 3391797)) (node (lf 100617059360931) (lf 96716463925156082222497824) (lf 1892455) (lf 3408241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x268c4d88547138d 0x15742a589a893bf 0x265c2a8899a93c3 0x277e4ef89e193c2) (w 0x278e18883171259 0x278c4a283231251 0x15442aa898a93cb 0x26a42b3898693cf)) (q (w 0xcb448749e793ce 0x25124f5c94513d3 0x34429749ed8646 0x27c60fe861a93df) (w 0x186a4f9c0f30a81 0x147400c49f583ee 0xd0409049f78a36 0x10a4212864c93f3))) (q (q (w 0x27f637a896493f7 0x1cf24ffc73d00ed 0x1403b8715103e 0x24da500c1ed03de) (w 0x119c29e4a0385be 0x281e36f89c6940b 0xdda4f8c6d713e1 0x1ba504c2bf0722)) (q (w 0x1802505c66b0cd2 0x139c3824a0d8fd6 0x195c0e285f6941f 0x284e41287889423) (w 0x285e1758a159016 0x16c388881b0e5d 0x6250dc0051433 0x194a50ec5ed0bde)))) (q (q (q (w 0x1250fc5ed094e 0x19d430147118e22 0x1c5e38b87309443 0x1cf639e873180b6) (w 0x288e35186a10115 0x4cc4da86ed1392 0x17b42f78019026e 0x226442a86530ca2)) (q (w 0x127c0374a2591b2 0x215437689b5073e 0x7140e14a2791b2 0x12f40374a2983c2) (w 0x236442a8151073e 0x4c45054a2b944a 0x272451286ed136a 0xa4404586a109ce))) (q (q (w 0x5ec46c889910aa 0x1bb41f089c8944b 0x129c25189b50116 0x4ea516c8d91132) (w 0xa340e14a2f82a6 0x1294037808b04da 0x28b400c8a2f0262 0x28943278655097e)) (q (w 0x287446c837502f6 0x287a512c8551132 0x236442a81311416 0x5f438489c89463) (w 0x28c44da8a2f0dda 0x2894165836f0032 0x1502512c8551132 0x10dc2974a3188be))))) (q (q (q (q (w 0x28d650586fa9467 0x236442a8a25025e 0x21545058a2a944b 0x2896512815111b2) (w 0x195413784bf00dd 0x16445054a2b8c9e 0x289a51cc653146f 0xb3400c4a278742)) (q (w 0x289c1bd8a3b8596 0x1bb44da8a39094e 0x289446c889910aa 0xe841cf806e9473) (w 0x236442a849d147b 0x29061d08a0a947f 0xb3400c8a3f0ca6 0xf8c1bc837d0596))) (q (q (w 0x289446c889910aa 0x290251fca391392 0x28fc511864f10aa 0x226446c8a391392) (w 0xb3451680189487 0x290c1bd83790596 0x272451f8a230caa 0x236444c88551472)) (q (w 0x126c51e4a2d944a 0x27241f183e10116 0x236444c8855144e 0x28b436b837b06fa) (w 0x29043284a27944a 0x226442a83e31446 0x1b5c1bd837d11b2 0x289e5138a25145a)))) (q (q (q (w 0xe7c51cc58f00dd 0x272437689b50742 0x28b436b837b144e 0x289646c8855144a) (w 0x289e290851f0031 0x1bb44da83a11471 0x289412188d910aa 0x140e78a18945b)) (q (w 0x28363938a0c9433 0x73437283591239 0xb4c16a80bf1202 0xc2c180894e9473) (w 0x18cc3704a3d8612 0x253c0f5891d147f 0x1fac30181e1060e 0x262c51c877d0e4e))) (q (q (w 0x28f44ef89370a92 0x1c242ce81811336 0x19cc511869b1382 0x1b544fb864d1352) (w 0x24dc46c889910aa 0x28f622589de9473 0x290e36d86490e0d 0xb52522c5e70db5)) (q (w 0x290a523c71d0efe 0x290403789791472 0x21541d08397073a 0xdfc125824311b2) (w 0x2724512836506d2 0x172c0454369945a 0x16440374a2d8b9a 0x2154521c58f1473)))))) (q (q (q (q (q (w 0xdb436d4a4991b2 0x191437d4a4b8e0e 0x293e32186fa949b 0x1bb44e48a4d1496) (w 0x28941218a49136a 0x14f44ef4a4986d2 0x28941b48a4e9497 0x282c1b486fa949b)) (q (w 0x294646c885502a6 0xc24529c1eb05d5 0x18cc37289c1123a 0x37c1764a558c4e) (w 0x152452a898a94af 0x29563ef87270f12 0x18cc49b81cd1239 0x11040e2898b05ca))) (q (q (w 0x1b8452a85f50bee 0x14544cd815d13be 0x29661d989a90db2 0x76c0e682e5126d) (w 0x295431985f7123a 0x1f9252ac8550dc2 0x29544ef4a5b8e42 0xecc32b899b1352)) (q (w 0x29762a4898a94ab 0x2ac28b899b14aa 0xf7c4a78a590032 0x195c5058a5106ee) (w 0x1bb44e48a4d0c9a 0x27dc51389a9136a 0xda452486d50db2 0x90c46c889910aa)))) (q (q (q (w 0x1c1a1b4ca250496 0x292651283690c96 0xf8c04584e50e09 0x92446c88991492) (w 0x192e51283690c96 0x28e2524c0b705ad 0x215437689b5093e 0xda4512824311b2)) (q (w 0xf8c2e8870e86d3 0xda432589c8944b 0xf8c507808a86d3 0x15fc1bd83770476) (w 0x1bac4e488990aee 0x21542c8806f073e 0x1bc44da858f11b2 0x160a325c3691386))) (q (q (w 0x283e11f8371144e 0x1c4c072873b00ed 0x13e42a287bd1352 0xc5c17686bd01ba) (w 0x271a513c8d7112e 0x24744c58a27147e 0x7bc0f584410886 0x1f8440086030bea)) (q (w 0x1c7438f87890fd6 0x202c406880f0e4e 0x28e640287f0944f 0xbac3018a4d8f1e) (w 0x110451f898a94a3 0x280252ac7df0bea 0x26a452cc0e501c6 0x1e2417680dd0a8a))))) (q (q (q (q (w 0x7ac48e8a550e4e 0x235c44b885314a2 0xc241858a0290a7 0x280c4298a069407) (w 0x1bec32b826d144e 0x281e410880c90a7 0x214c4e24a278fc2 0x1a9427586971382)) (q (w 0x272420d87050ce6 0x1bc2c5899b0dd6 0x163c46c88550b22 0x13341d986f1136a) (w 0x11642a289a894ab 0x1fac176860101ba 0x17d43ef87270f12 0x214c136843d1406))) (q (q (w 0x13ac34b89c50df6 0x1bac4e487050ce6 0x1644037858b1336 0x26d42c788d910aa) (w 0x1c12429c4cd0de2 0x19644294a038d2e 0x1bac4e48a03138a 0x297e2f586da90a7)) (q (w 0x295400c88531382 0x4dc1d9889910aa 0x28b4507837b0afa 0xf844bc808b129e) (w 0x22641e783e307be 0x1bc1cf86eb1392 0x163c46c88550b22 0xda44e186f1136a)))) (q (q (q (w 0x98c37d464b8c96 0x1bc1cf864b06ea 0x163c46c88550b22 0xda44e186f1136a) (w 0x160c1b787088c97 0x1bac4e485cb0942 0xda44e186f1136a 0x215416580190db2)) (q (w 0x192e32582cd1132 0x22a429c4370bf1 0xde2507c3e307c2 0x28b42bc8a558476) (w 0xe7c3258a0f0e12 0x21542c7859100de 0x1bc44da88d91132 0xda44e186eb1392))) (q (q (w 0x192e412876286d3 0x29861088a2d8fd6 0xa7c0f581cd0c06 0xf843834a638616) (w 0x299e2f5801894cb 0x1952534c2910115 0x13ac5344a6b8496 0x29b6288853e94d3)) (q (w 0x1faa537c4410bf1 0x181c3be8a71904a 0x29ce18681eb05ae 0x189c30d86d50a81) (w 0xe9c37d4a7588ce 0xaf419c830294ef 0x29ee1d3841894f3 0x1502503ca070efd))))))) (q (q (q (q (q (q (w 0x20243d94a7d8a22 0x29fe233861a8f67 0x29f2540c7e10bf1 0xcfc3724a8388ce) (w 0x8400f82d6950b 0x1e563938794950f 0x6241bca87106d 0x204a543c2c9058e)) (q (w 0x1c745404a89900a 0x171c2a24a81901a 0x203c40888009517 0x2a3e538880a951b) (w 0x202c411c8251045 0x2a4e52d87829523 0x1f0a54ac34f0dcd 0x114c2a047c39042))) (q (q (w 0x1f1639187c4952f 0x2a6615e83350605 0x2a6e410877f05ad 0xea40374a9d901a) (w 0x174434c808a953f 0x1e1e39287869543 0x1062551c6730c31 0x2a243b44aa58566)) (q (w 0x14442de853e9513 0xaf41998300954f 0x2aae509877c9553 0x1e2439387630429) (w 0x1b842418472955b 0x14fc2a1851b09ba 0x852557c5bd0bca 0x2ac63bf871d0eca)))) (q (q (q (w 0x1b8a559c6910e0d 0x1b2a55ac62906aa 0x1c843b44ab78d22 0x204c51c86029573) (w 0x2af616283009577 0x105a55fc39d06ed 0xe5c1bb4ac18566 0x60c1f84ac3858a)) (q (w 0x2b1e3198a94958b 0x2b2640788110f49 0x1c9c565c80b0dbd 0x1d4640d8750959b) (w 0x1e82567c71f101d 0x150a568c789104a 0x18b43704ad388ce 0x1d3e3ed874e95ab))) (q (q (w 0x1f8256bc66f00dd 0x16cc29f4ad99042 0x2b76410877e95b7 0x1b9254eca9d0dbd) (w 0x1e641c64adf8696 0x2b8656e87a28f33 0x1802571c3390dc9 0x18843704ae588a6)) (q (w 0x2ba6146808a95cf 0x2a863838aa10e11 0x1c12575c4670c2d 0x2bbe2e78aed8d4a) (w 0xdda578cad90ec9 0x1862579c2c507be 0xf2455e4af583fa 0x2bde33e8602957b))))) (q (q (q (q (w 0x2aa257cc67d0c01 0x19b456b4aa987aa 0x2bee2d6870095af 0x1daa57ec8110ecd) (w 0x1fac303476b8e4a 0x11ca565cacb0e4e 0xc243724aff8846 0x2b6e28c8ada9603)) (q (w 0x17ea581c6d70c9d 0xe4416f45fb8cae 0xa9c2074b05857e 0x2c261a38ac0960f) (w 0x1f7a585c4550c01 0xa7c10c4b0d94e2 0x2c4613582e2961f 0x1f7a3e3c8250f8d))) (q (q (w 0x20843b24b13904a 0x2c5e3458704962b 0x1b8a58cc5e70c2d 0xd443724b1b86a2) (w 0x2c7e18486e6963b 0x1b7a590ca370df5 0xbaa591c71d101a 0x80c1814b2583c2)) (q (w 0x2ca60f0861e964f 0x1dfa595c2bf1489 0x118c2a14b239646 0xc02597c5bb165b) (w 0x7d41814b318db2 0x2cd60f9822e9667 0x2b5a59bc2b30821 0x68c5524b3982b2)))) (q (q (q (w 0x1c8440986de954b 0x188c30c47698ed2 0x2c5658a877e9677 0xb8259ec4650c2d) (w 0x68c0904b3f874e 0xf543844b4186a6 0x1a5c27f86d09687 0xf5c34c870c968b)) (q (w 0x1bec1d48a428e1b 0x2d1c3378a42968f 0xf42a288909693 0x1a543684b4b8072) (w 0x2d3e263844e969b 0x132c5a8c59b00dd 0x1c241ec8a6896a7 0x12f42544b558e0a))) (q (q (w 0x2d6619d82fe96af 0x8c254fc3ab153d 0x2bc07d4b5b83fa 0x1bec2cf8ad696bb) (w 0x2d7c2ce8a9e96bf 0x109425d844e96c3 0x1ede40d87b696c7 0x2d5a5b2ca930bed)) (q (w 0x10c636d84310af6 0x1c425b3c0bf05a9 0x11042fa47118e26 0x2da637588ec8e27) (w 0x16a5b5c1cd14dd 0x18ac30b472f8e5e 0x1c4e32c871296db 0xc8c5b7c38105a5)))))) (q (q (q (q (q (w 0x2dce06e854496e3 0x10125bac3810805 0x18125bbc18b077a 0x39417646058ce6) (w 0x28343fe40e5877a 0x1cf403b4a0d8d7a 0x1c5640f87148e7b 0x17d25bcc6590be9)) (q (w 0x196e32d8b7b8886 0xbb25bec1eb0c0d 0x2e0606f8b7f876a 0x1af25c1c4f70d85) (w 0xaf416f4b8589ee 0x1f8c2fb4b878672 0x1c943d44b898e3e 0x1ea625585828e4b))) (q (q (w 0x203438e87e10bed 0x2da65b488e09717 0x187a5c6c2030c35 0x20943be4b8f8406) (w 0x2e4e33986009723 0x1afa5cac37f05a5 0x22d44628b97853e 0x1b3a5ccc34f0696)) (q (w 0x26c04c868b0cc6 0xe7457183e89737 0x1b94204807b00f2 0x15dc21984a8973b) (w 0x1f403086510c9e 0x704218864c973f 0x2e7c1b2824d037e 0x17c38387050df6)))) (q (q (q (w 0x4ea5cfc07d00f6 0x152c4744ba18166 0x2940808ae31747 0x2e96468807910da) (w 0x48a5d3c54b11a1 0x23a457180ff06a2 0x1e44368ba5174e 0x93a5d2c097012a)) (q (w 0x2304383837d0d36 0xefc1da88dd11da 0xbbc17681eb0766 0x122a5d3c07b00be) (w 0x152422988c9089e 0x1e4439187cb0a66 0xd5c45a88c5174e 0x2bc091830906b2))) (q (q (w 0x4c00a80a5015a 0x18441888bd0202 0x25c04a807910da 0x37446688d10136) (w 0xd1406c81228e47 0x174418872301d6 0x22c2391c097012a 0x234439187918a9a)) (q (w 0x2e8c46685a3174a 0x2362391c8cd11a2 0x73416b47cb8a8e 0x2e9e14f8216974b) (w 0x17e23c8c3510f21 0x122a5d4c437039a 0x1524464862708ea 0x21b40308831089e))))) (q (q (q (q (w 0x234404d809500fa 0x36400a86e1119a 0x1e442a688b1023a 0x25c04a805d1062) (w 0x1b9439188d1119a 0x1c8e46688d11746 0x21b441885e914cd 0x10bc214848c8f23)) (q (w 0x4c00a85f094cf 0x2eae0f686029747 0x22c45d6c0f30241 0x2ec62f3864c975f) (w 0x2ece079833d0241 0xb5c5dac5270bf1 0x11fe23f86c2976f 0x7341698a9314dd))) (q (q (w 0x2eee40887ee9773 0x20443c64bbd904e 0x2efe37688d48f1b 0x2f0647687230b66) (w 0x22d45e1c1eb0c05 0x2fc16b4bc58c66 0x119c3138490978f 0x17d25e4c09b012a)) (q (w 0x27ec3ef8bcb8cae 0x2f143f5844f0e4e 0x20c42458491086e 0x27ee04d809500c2) (w 0x231445c8a631169 0x4841ab835106b2 0x157c45889fb0a76 0x2f2446e86b10cfa)))) (q (q (q (w 0x25c04a807d00f6 0x1bac47086b3119a 0x156c46449fb91da 0x157447489fb179b) (w 0xb1412649fb919a 0x5c2f686550db6 0x8225e7c07b00be 0xc0418385ef0686)) (q (w 0xecc46082c50db6 0x1c7c41387010dde 0x114c29d86010fde 0x23845e7844f0916) (w 0x2374358867d0dd6 0x21b403088311792 0x26c04a807d00f6 0x2f3e47686b30b46))) (q (q (w 0x23245e7855d11d1 0x27ec45e88cd0ab6 0x1742d085190aee 0x1c8c5e088d900c2) (w 0x26431086d093f7 0x2643694bcf8136 0x2f325e8c6630136 0x2f442ae88e90c5a)) (q (w 0x23644fd88e516d2 0x16824fdc8cd1782 0x1c8c4fd85bd0b8e 0x2382391c06100ba) (w 0x171c46a8b9b0de2 0x17dc589878893f7 0x2e6e0f581cd05d6 0x29f25e0c1cd0bed)))))))) (q (q (q (q (q (q (q (w 0x2ebc45e4bd181e6 0x2541848317065e 0x32c1724baf812e 0x2f56339870697a7) (w 0xbac3018bd78766 0x23825ecc7890fd6 0x2f5435f4bdb973e 0x15a44644bdd8766)) (q (w 0x19643398bda97bf 0x2f6e36186c10cae 0xdfc23e85fb0df5 0x22e40e682d30432) (w 0xc245ef88b1163a 0x1d9c14f88c90dca 0x1c7438f877f0fc2 0xa7c5ed87ff1002))) (q (q (w 0x28ca2fdc8c909ee 0x15a4458471f816e 0x17ec46283570ecf 0x16f446c8bc91192) (w 0x2e4a2fdc6e511ca 0x122c5cf8a3388a6 0x195c32c843711c2 0x2540e68bc10bf2)) (q (w 0x1df439387eb0136 0x1c863c187210fca 0x2f1414f8bd70809 0x22c445e88c50322) (w 0x22e458e833915be 0x1c743f587a30e42 0xc243be877f0e4e 0x1f845088bd28e43)))) (q (q (q (w 0x19c436d871d143a 0x101437d82bf0f46 0x20c41d98b9d07d2 0x1e4436806100be) (w 0x1b9419c830900f6 0x1bea3f2cadf118a 0x2e4e1bf8a118cae 0x1e843fe84071732)) (q (w 0x19cc30187eb0e4e 0x7ac14f87e50e0e 0x22c445e88c50322 0x239458e833915be) (w 0xdd23d0c6e50612 0x1bec4608643058a 0xd6c169837f0702 0xfd445c83090206))) (q (q (w 0x8443258bd88fcb 0xd1445e864b83d6 0xc2414f87e51162 0x2e5420a47e5841a) (w 0x1c0c35687e5118a 0x26404b807d00f6 0x22e446e830911ca 0x2f645898bc08fcb)) (q (w 0x22f437d81eb0cae 0x2c4e184833f0812 0x22f41ef8b6f1181 0x2c4c462829f0c96) (w 0x22e40e687e50e0e 0x239431c87210f42 0x83437086e50612 0x37454b464b91ba))))) (q (q (q (q (w 0x14442fd864a8e43 0x14ba2fdc5bd11b2 0x54052864b889a 0x21b4030883101f6) (w 0x5406a47a180f2 0x150457f84730a5e 0xd3c1a186290f42 0x17ec45a83590c66)) (q (w 0x17441886e50dc2 0x17ee288807d10da 0x23043d0c5ef14d5 0x19cc33a838111c2) (w 0x18dc1a98601118a 0xbaa3f2c8dd11ca 0x1f9416a4a6b8766 0x34406488b90032))) (q (q (w 0x119c08e84a9016e 0x20c4229853b08be 0x25403e886d00c2 0x1c9c3f585c7012e) (w 0x203438e877f1016 0x1dfe47483090dbe 0xed437c84151189 0xbb446086530766)) (q (w 0x17bc36d8a3b037e 0x642548b7911c2 0x37407684370892 0x20c43bf8a7d0916) (w 0x25c04a807d10da 0x22f4288809b0132 0x1f8440587270f12 0x159c464880d0e3a)))) (q (q (q (w 0x17ec47483090dbe 0x239439180610b8e 0x1c762de88d913f6 0x1c74393c56b1161) (w 0x27ec39185fb11d2 0x1c9a38ec5bd11b2 0x1244296853b023a 0x26c04b80950926)) (q (w 0x27ec39185fb11d2 0x1c9a3bfc5bd11b2 0x19d430047e58682 0x2a5e23386369183) (w 0xbd436d87910c6d 0x1f9454b8a7d01ee 0x2324288877f0e3a 0x27ec2fd88e90ace))) (q (q (w 0x1c7639185bd11b2 0x14ec3bfc52d0915 0x25c04a81210246 0x1c7439387230136) (w 0x17ec47485671192 0x27ec2de88d90e46 0x1c760e682d28bf7 0x1e42c585950ba9)) (q (w 0x482393c72300fa 0x1c9a3f2c0f3068a 0x34409145fb8bf6 0xc4418e88b91162) (w 0x1c9e04b80950612 0x1ff24fdc2bf06ed 0x16542e947fd904a 0x1c8c03e80790b16)))))) (q (q (q (q (q (w 0xf7c38345fb8bf6 0x2a5e19186de8e47 0x20c43c88a1d0d59 0x1e4603e807b10da) (w 0x129c50f83730b05 0x37417643738db2 0x162c2ae88cc96df 0x4dc3c886da972b)) (q (w 0x19642fb47918afa 0x5409b87a8973f 0x2f5e2888a0497a7 0x1f625b7cb6f0a7d) (w 0x2d0c46247d98fb6 0x1c9e3938baf117a 0xbaa39fc73f00ed 0x148a52cc2ed14b2))) (q (q (w 0x29ea291c013002e 0x29ee04c80970696 0x194a5d7c5110a79 0xec41b283630862) (w 0x1b943848409173a 0x17c02e807d0df6 0x2f6e40288028863 0x22d25efc67d11c9)) (q (w 0x64414f88b106b2 0x2f8618484030802 0x198c46e868511c1 0x26433986cf179e) (w 0x2f6c3d34bcf8136 0x10244628be10d7a 0x13dc32c86fb06fe 0x1a6c46488e10ce2)))) (q (q (q (w 0xecc02f80610c4e 0x1d9a470c8e50ce6 0x1d9e464863906b2 0x22e45718bc51179) (w 0x22d43f187ef1782 0x2c4c4624be38c66 0x1afc5cc829f1172 0x22d45f188111002)) (q (w 0x1b8437287670c66 0x192a3b3c8dd11ca 0x1fbc16a8bc5016e 0x1e9445e88110f02) (w 0xec445c8be107be 0x2e7436a85ed118a 0x1bec218837f0812 0x20c403087670cae))) (q (q (w 0xc241d9805f00ba 0x1ab446e88e50ce6 0x1c2437286e111c2 0x10c603d807d0e0a) (w 0x7ac1698b9117b1 0x22e41ef81cd117a 0xdfc2048b9d0762 0x1b1446e88b50df6)) (q (w 0xc2421886910c5e 0x1c2437286e10e0a 0x17c02e8bbf11da 0x17e2ca88d90bf6) (w 0x1b6a218c39d07d1 0x5c217864b859e 0x1f223b3c473002a 0x1a4438247c99472))))) (q (q (q (q (w 0x180433987048fdf 0x1b7c40988050fe2 0x144429e84530e4e 0x17c47486ed11da) (w 0x2322393c5fb11aa 0x1c9c46e8bd70ace 0x165446c805f11d2 0x154446847278bf6)) (q (w 0x236402f88e90e4e 0x17942d0405f8b2a 0x25c02e806100be 0x236202fc5fb0136) (w 0x1c9e02f8587172a 0x1c12464c0ad06ed 0xb2409c48e18d36 0x17603c805d058a))) (q (q (w 0x2a1e418886d150d 0x2c4e00a80ad0f51 0x1e223c9c7ab0f25 0x190436d47ab959a) (w 0x3ec5ae86fb1626 0x190617c83570812 0x179c46e81cd14e5 0x22d405f8b130db6)) (q (w 0xd5445880fb16ba 0x29ec37288b906ae 0x1e4436807d00c2 0x293457c4a7b917a) (w 0x11cc31688e505da 0x374436807d002a 0x2f7a472c8dd08a6 0x20143f88609179e)))) (q (q (q (w 0x22d40f582ed0f1e 0x237447280fb06b2 0x114c06e807910da 0x2f3245ac309117a) (w 0x1b9437088b51792 0x23141df858711b2 0x14fc29e845314f6 0x1c9c474858b119a)) (q (w 0x17ec02f88d10a32 0x10ac2c148b5917a 0x22d645a88ec918b 0x17602e88c5150d) (w 0x17436d8a1d16d1 0x14fc45a80f70a7a 0x23442fd805f0a32 0x160a02ec83110da))) (q (q (w 0x18b43c886ad0c8e 0x184436b842f08e6 0x19041f4853d0dc2 0x18403e886d0e0a) (w 0x14fc37282f900f2 0x23442fd87090a32 0x1c9c474805d00be 0x231451d464780f6)) (q (w 0xfa432386db06de 0x1c14372864105f2 0x14fc29e805d0e12 0x20c4436807d00c2) (w 0x14642fd807b00f2 0x1c9c474805f11a2 0x18640887e280bb 0xc1a03cc2c50db5))))))) (q (q (q (q (q (q (w 0xa7c361407b858a 0x1f2a2fdc65700fb 0x162c466805d0b0e 0x197c2fb405f80be) (w 0x191e1d9870e8c83 0x7260e4838905a5 0x17d2393c53113bd 0x12aa3c8c601161a)) (q (w 0x11543c847cb884a 0x231654982d2916b 0x1cea468c6f113a9 0x1bc44de473b9036) (w 0x2396578821491bb 0x15123b3c7670a89 0x23145e04a1d82fe 0x1bcc4d64a7b839a))) (q (q (w 0x2b362e88708950f 0x283c5664af187ce 0x14c402e4b0d8116 0x1bc26186ce80bb) (w 0x102c045882d15ae 0x102e1eb83a90756 0x2482589c4c30a11 0x2e4648d8b698de2)) (q (w 0x29ec18f830d1289 0x195c3318b959722 0xdfc1f482830d9e 0x2ee453e888c9733) (w 0x22144448875063e 0x22c5cec039007a 0x18bc5898b9907ca 0x16f42e3837f0c5a)))) (q (q (q (w 0x1c142e785d10816 0x1422205c05d0e0e 0x2e6636586d10cda 0x1b82205c40b0dc1) (w 0x10243724bbf8c5e 0x156c4464bc58e12 0x222444c8b611793 0x16f42e8808b105a)) (q (w 0xb4402e83b1178a 0x57c20586990d2e 0x2abc53685a0978b 0x1744384817502fe) (w 0x1b41d48b9d0116 0x1a64348837f178a 0x2efc02e840b0d2e 0x10ac2554aaf82be))) (q (q (w 0x5fc2c18545173b 0x1c245a5808b02f6 0x2abc2e385190b1e 0x1a5c345805d0a62) (w 0x2592557c40b0d32 0x2efe4af895d0ab6 0x25cc4bc855b12e1 0x2e565ca8bbf0702)) (q (w 0x2efe013802b0a5d 0x2e525e2c51116be 0x22625cac3d707ca 0x2e5404588891792) (w 0x16f42e785d1178a 0x1b1438287070b8e 0x195c02e86e10c5e 0x2b5455786fb0cc6))))) (q (q (q (q (w 0x225437888a0955f 0xaa434c86d0972b 0x2f3637a89989793 0x173c5014bcf92be) (w 0x2f865ca8b0c97bf 0x1ea532c69914c9 0x29945f0407b87be 0x2abe5ef805d155e)) (q (w 0x283c328801116ad 0x1bec383840b06ca 0x2f7c02e86630d16 0x2ba601d8ae88817) (w 0x1d9a205c40b155d 0x1a6404583e702fe 0x1c243828b4b141e 0xb4420585c70a32))) (q (q (w 0x2f7c56a805d0a62 0x163c5ce440b95ce 0x5ec0bf85830a8a 0x2c5c5a586990116) (w 0x171c28c87090e0a 0x1d9e5ef805d0a62 0x1744557c17f0a7d 0x146c23985429697)) (q (w 0x2b9c0bf8ad51696 0x2f7c02e808b0ba2 0x17d422089889697 0x2d742a04b9d8de2) (w 0xb9c17283510db2 0x261423c85fd038a 0x2b545af815d1262 0x195c56b815f08a6)))) (q (q (q (w 0x2e7437c8bc51092 0x20143ef87f10c0e 0xbac5ec878f104a 0x2141d987670816) (w 0x2c4c367865707ca 0x1c142de8bdf15aa 0x2d2c141869900ba 0x2e4223ccb0103d6)) (q (w 0x1bd44dc4b918cc6 0x198c5c88479173b 0x1c142de8b130d9e 0x1d9c5a586990506) (w 0x2e4602e8ad517be 0x2e444b484791221 0x16f458986cf0cc6 0x2d2c34c82830e0a))) (q (q (w 0x17456a8bdf141e 0x254c378894c88f3 0x2c4c367866308f2 0xa0c1f287050b7a) (w 0x2f7c3b38b4b0d32 0x267223cc05d15aa 0x2b5c1d78b5f0ab6 0x216449c89c1131a)) (q (w 0x1b3c2058ae708f2 0x16f45ef8ad51626 0xa0c34c805d0e0a 0x16f45cc862f1696) (w 0x2d2c34c82830e0a 0x2a845ef8ad500ba 0x2a5202ecbdf00ba 0xed417544798c5e)))))) (q (q (q (q (q (w 0x220454ac313141f 0x1bec1d3839d110a 0x20143c786e10d8a 0x1c1c33986030fe2) (w 0x21f423c887503d6 0xec205887914f2 0x2b9c02e889d0072 0x10c61d3843088f3)) (q (w 0x10c437d86631729 0x20443c8a7908f2 0x17401c803b00fe 0xc0202ec40b0ece) (w 0x35a205c3d301de 0x10c617182df02b6 0xfba23cca8f0c0d 0x1b41d847678306))) (q (q (w 0x16645a84aa180d6 0x167c2ce806e9627 0xdec1ee8ba09697 0x2d4616286db06ea) (w 0xfaa5c6c5eb1719 0x19c21f5c3ed010a 0xc1a1f6c06b00d2 0x7f417f4b918406)) (q (w 0x1dd440d87ae972b 0xf244a4477588b6 0x1ebe191831112e6 0xdf41ba81511455) (w 0x2e8628386d09733 0x14f25e2c4a30869 0x15ac234899b0b76 0x3dc47d808b0032)))) (q (q (q (w 0x21244fb80f301f2 0x3625ecc88d119a 0x103c5f0c391072a 0x117427e84910442) (w 0x68c00c81230116 0x23ec07580450816 0x277c2aa8559130a 0x212436e8bd9132e)) (q (w 0x7e455e888d119a 0xcec16282ff03ea 0x2f8e31986e897b3 0x17145f2c6ed1331) (w 0x1fae3fe87ea97cf 0x8843fec3970821 0x1b8c19d82c505fe 0x2f6619d8bd91346))) (q (q (w 0x2d025f4cb051261 0x156447d8beb808a 0x2fb64d1899713be 0x2fbe0b8814d034d) (w 0x1c3a5f8c5190db5 0x1bc44cf4bf38b8e 0x288c5fbc99917eb 0x1c1c38485d10b8e)) (q (w 0x2fe622f853c9447 0x2d3a464c2cd1191 0x118c27d848b088e 0xab40ce808b00de) (w 0xe5c2088413054e 0x11444688cd1092 0x2ff64cb80f117f7 0x104c464817301f5))))) (q (q (q (q (w 0x2f644468bfd072e 0x2ff615f83749193 0x114090819717f5 0xdd25fdc8c9132e) (w 0x1b644fb8bff8496 0x22c2e489989803 0x22344668be70dda 0x105c1ca81a697cf)) (q (w 0x16f458682a70822 0x1c1c38484ed0ba2 0x300e5f78376961b 0x104414a8a110d7d) (w 0x204c4028803072e 0x252418e867d0dbe 0x1ff2508c8fb17b2 0x269450889a10566))) (q (q (w 0x2fec5f189a3161a 0x28464cb888d119a 0x27de36a89f513ed 0x18ac4fb88c90a81) (w 0x265c508899d08ce 0x2f82464c849111a 0x37c47d4a11814a 0x2f860228120961b)) (q (w 0xdd25fdc24f06e9 0x772602c1bb0372 0x53c06c4c078366 0x18cc4ef4c09814e) (w 0x48c50884129817 0x232442487270346 0x267a508cbe3008a 0x28445f64c0d8cb2)))) (q (q (q (w 0x2846464853117c6 0x23ec5f185591345 0x1bea464c8c91422 0x2fb632b8a11872e) (w 0x107415084f30ee9 0x17d435f86bd039e 0x119c58c47758bee 0x19f433b899d133e)) (q (w 0x287c51d4b198ce6 0x90c5214a3b86ea 0x195c32c899f1476 0x266444688cd1092) (w 0x1dd457c4a3b8dda 0xdd23bacaf703de 0x1c5c3bb4b039606 0x265a150c2a100b6))) (q (q (w 0x1c5e44688cd1446 0x123bbcc030829 0x156438b47158e2a 0x18c433186ca8e2f) (w 0x19f44cf89a10566 0x1dda511c6730d0a 0x1b5c4d08ba1072e 0x187430b8b19043e)) (q (w 0x288c4ce84670c56 0x1c5c4d288cd0ce6 0xd544d1835311f6 0x16cc29e4a239192) (w 0x267c4cc8c011633 0x223442486eb0dda 0x2be422983971743 0x222c51d87749803))))))))) (q (q (q (q (q (q (q (q (w 0x1fc440187e11196 0x20344108813100a 0x1c5c4d2899b0dbe 0xe5c60083f511f6) (w 0x1b7c40988050fe2 0xd1c4988717134a 0xd544d1835311f6 0x252423b88c90612)) (q (w 0x265c511820d17b2 0x23344248b488eeb 0x1f864d286ed1332 0x1dd44d088fb0e2e) (w 0x23241aa89a306a6 0x2f9c5b982ee8eeb 0x185c30d828b03c2 0x1ddc5f786d706f2))) (q (q (w 0x2fea3bbc8cd082a 0x186c36b85e70bd6 0x87e15382ad043e 0x27dc10f8ba10eed) (w 0x1dd44ce862b08ce 0x1e24424888d132e 0x1b7c1cb880b104a 0xd4c47d8717134a)) (q (w 0xd544d18bd91292 0x23ec2ac88c90612 0x23241aa89a306a6 0x132c0ac806e843f) (w 0x1bec208841304d2 0x21244668355072e 0x200c40287d68e2f 0x1dde2b3899a8eeb)))) (q (q (q (w 0x1cde02d87d10e6d 0x1e261a9856d11f5 0x9f613e827b05d5 0x268c10f85671309) (w 0x16f438447f18e2e 0x2016131824e9007 0x2c4a39dc73b00ed 0x233442487fd055a)) (q (w 0xdd23f8c7f11336 0x1e243f847fd8486 0x1c5c4d1821f130a 0x1994333806e843f) (w 0x1e2659c86fa8e2f 0xdda3f8c6eb133d 0x54c1bb48c982fa 0x1fd641087f493ef))) (q (q (w 0x48a3c0c8110f01 0x119c2444a23808a 0x2ce61878a569477 0x187a5b9c5190a79) (w 0xd543724ba18bce 0x10640ac8a0a97b3 0x1afc3758295133e 0xa5646688491002)) (q (w 0x1b7c0e287af17d1 0x20443f1880f0bee 0xe5c5f686fb052a 0x87c1e789a50cfa) (w 0x26744d08bd91346 0x1bac590899e852b 0xa5420486ed1332 0xf3c4d288cd1092))))) (q (q (q (q (w 0x13843694295843e 0x137c36847af8d96 0x67420c47e389da 0x204633186fa901f) (w 0xa5410f83cf0fc1 0x129451b864c852b 0x267c4cc85e70d3a 0x233442486eb0dda)) (q (w 0x23341e583cd0116 0x87c1e789a5111a 0x11bc30f421f852a 0x1f8627d848a852b) (w 0x23360c883210805 0xae251bc2c51729 0xac5b14b2184ba 0x1f2e25d87ca96c7))) (q (q (w 0x2fba5f3c0271811 0xa40ed4be9812e 0x77601481dc83b7 0x1132228c02b08a1) (w 0xac227444d8056 0x82601d8208889f 0x6a2105c03b0415 0xa40ef41a9812e)) (q (w 0xae604c82b883bf 0x40206dc02701b5 0xec10341018072 0x3fe01c80fe840f) (w 0x3ea07ec03901f9 0xf453440fb8072 0x69e04b81a694d3 0x11a024c0370091)))) (q (q (q (w 0x25c0d54047806e 0x69604b81a48357 0xad215dc0990575 0x26415b42b58132) (w 0x36601380d8856f 0x35206bc02701ad 0x26c28540d5804e 0x143604d850c8a17)) (q (w 0x143a284c09b0a11 0xdc025409b8136 0x11ce01e84728097 0x11d2238c03d08e1) (w 0xe45ae4475807a 0x2d3e0158b4e8a1f 0x2c8257fc03d15fd 0xd2c58240998132))) (q (q (w 0x2d7612f8c069643 0x13e200ec01d0085 0x8c22240438126 0x116e01a845a888b) (w 0x7420f8c03303e1 0x7c06141d18042 0x64e04781928187 0x39a151c0910545)) (q (w 0xafc55f40e78062 0x102e19e840a89f3 0x2e4255fc35917c1 0xd645f14b91858e) (w 0x2fee33a8b0a97df 0x2f4a5aac03d16a9 0x25c3c44bd38a42 0x1e260198a00812f)))))) (q (q (q (q (q (w 0x1238cc7190009 0x1cd402d40058e36 0x1cce399805a8e37 0x1da02dc73900b5) (w 0x1d0c03b47358e82 0x28e3a280a280ef 0x12da0a5c7570295 0x206437b44b78f76)) (q (w 0x1bde40e86f68e73 0x1f320a5c7db0295 0x20843cb4741904a 0x1d1641087ce8e87) (w 0x1d22051c8210145 0x206c3b647499036 0x1ce640d87388eaf 0x1ee23b6c81f0edd))) (q (q (w 0x207c37b476f903e 0x1cb6404872c8def 0x1d2a3a3c8090e8d 0x20243ae474b9012) (w 0x1c6640487188ebb 0x1c6a3bcc7fb0ef1 0x1fec39a471b8ff6 0x1e5e3e887b48e6b)) (q (w 0x1da002c7d10009 0x1e7c02d40778fa2 0xe601c801880b7 0x62041c0830031) (w 0xdc00c402d805a 0xee01d8018806f 0x6201ec03d0031 0x20400c407f80fe)))) (q (q (q (w 0x1e7e43580188103 0x623dac86d0031 0x220400c47b9912a 0x1f3643a80188f77) (w 0x623e7c89d0031 0x21e400c47d190e2 0x1fee44480188fb7 0x62404c8a10031)) (q (w 0x22a400c4819915a 0x207644c80189037 0x6240fc87d0031 0x223400c4821910a) (w 0x21ae4488018904b 0x22a00cc8a50031 0x3c045400d801a 0x46008808a801f))) (q (q (w 0x72045c82d0115 0x12200ec08d005e 0x940234049804a 0x12e012804a808f) (w 0x2d7204cc27f0131 0x20ac016482d8052 0xde0128036805b 0x1ed23cfc82f0f3d)) (q (w 0x20c404547b59062 0x21b61e48ac28117 0x1eea3dcc8510f71 0x20d43e647bb9082) (w 0x1f3e42c87ce8f9b 0x1f6a3e8c8330fa1 0x21143fd47db9072 0x202642e88088ff7))))) (q (q (q (q (w 0x206a40cc8691031 0x215440e481b90ca 0x207e41e881e903b 0x2092410c8431041) (w 0x213443548259092 0x66430801890a3 0x1dd62ef87750d85 0xbac435cad10801)) (q (w 0x21c61da831303d6 0x21d60c8832b080d 0x21e632682630ca9 0x21f61da83130801) (w 0x76a440c31f0e39 0x221617182e104d6 0x222601e803b0c3d 0x2236014802705cd))) (q (q (w 0xb3c01c803b0609 0x24cc2a8893e9123 0x154c4844895926e 0x214244cc9c71362) (w 0x23f244ec81d0aa2 0x193a450c5510ad6 0x3dc18048a584ba 0x22b60ae852e9153)) (q (w 0x5c0df84a90ca9 0x26a42ac89009403 0x37c4a648a19142 0x241674ac391fe) (w 0xc4c4794b5d800e 0xc544774c018656 0x12a600cc01121e 0xb040ed404b812a)))) (q (q (q (w 0xb7a04ac2e105ce 0x300e16086db036e 0x402603c5e90c2d 0x228444c4c098302) (w 0x24242b489929133 0x15ac47c48a1938e 0x15b44804c0f9316 0x22864508c0f0ace)) (q (w 0x1b6a607c18101f9 0x175a608c5150bda 0x1b6a609c08300fe 0xb8a60ac5ef0582) (w 0x175a60bc029004e 0x2142ea4c19810a 0xee41e389449837 0x13a407d8540983b))) (q (q (w 0x13a423a4c1f810e 0x308e0c885de9843 0x309601e80390a81 0x139432a88790499) (w 0x1c5c32648798112 0x92c38b864e984f 0x30ae100861e9853 0x30b6145828f0385)) (q (w 0x4ea617c177034d 0xc6c4774c3182fa 0xcc44794c33863a 0xb82619cc33121e) (w 0x1cf261ac0d3074a 0x2e6261bc4f509e6 0x10bc2a04b998496 0x13a42484c39984a))))))) (q (q (q (q (q (q (w 0x17440084c3b89be 0x8f43284c3d8b9e 0x1bbc3768962987f 0x22061c088809883) (w 0x310e4868311121d 0x310c18d83271251 0x24b2622c6df1887 0x2432623c913064e)) (q (w 0x311e623832d0646 0x312625e84c70869 0x1cfa625c2c70411 0x1bd44df4c4d8e96) (w 0x1b92628c6ef189f 0xa7c4384c5386ae 0x3400787b898ab 0x1bea46ac8d50022))) (q (q (w 0x167c2ce8a0b153e 0x316631386e098af 0x1b9262dc7470e65 0x315c4ea4c5d868a) (w 0xbb2474c86511d2 0xc7c2004c5f878e 0x153c4c24c61853e 0x29744cd4c638a8e)) (q (w 0x57c2d04a5d98c6 0x274c27b898e98c7 0x319e14f86c098cb 0xc02634c29f10e9) (w 0xa7c2004c6b81e6 0x31be079853e98db 0x1c7c16b4c718a22 0x1c7e56c8add0bf2)))) (q (q (q (w 0x21f4485834512b1 0x73438f4c7390ea 0x236c44d873c98eb 0x198402d87f898ef) (w 0x31e654982d68ff3 0x276a63dcaab1101 0x31f64e8829f0c42 0x17f263fc6890c2d)) (q (w 0x2c8c1694c81839a 0x197427a86bc9647 0x44006803a9907 0x321e0bb8414990b) (w 0x1bbc644c58b1349 0x30416a4c8b98a2 0xe040c58402991b 0x324657082d4991f))) (q (q (w 0x20ca649c0bf119a 0x19f44bd4c9598a6 0x326622085fc992f 0xbb413e8c4d01cd) (w 0x9dc13d8210989b 0x234048821884ef 0x80c2378c8484f7 0x327623385409937)) (q (w 0x80c2a285c51909 0x327264dc5191936 0xed44ac4c9f81e6 0x31f2651c9831943) (w 0x1e8c1758c7303d6 0x22043be8add1426 0x317437086e512b2 0xe046494c738702))))) (q (q (q (q (w 0x16445058b4698fb 0x31746508c729927 0x21a44768c931306 0x27746498983063e) (w 0x249c47688690aba 0x23b637786f313ae 0x23b4639c55f1215 0x23b66458c510dde)) (q (w 0x2722645c7650421 0x23b64768ca18dde 0x2502652c62315d5 0x23b64768ca78dde) (w 0x47a654c51918dd 0x316c0614cab81e6 0x32b6007881a98b7 0x2682657c00f0f99))) (q (q (w 0x48a658c99d0cfa 0x15444d94cb382b2 0x4400787da996b 0x142245cc8b9001a) (w 0x285c36f4cb78972 0x182265dc1eb1973 0x31ba65ec8131472 0x852598c0f31662)) (q (w 0x32fe0178033039a 0x1b6a660c2050c3d 0x1eac1764cc38bde 0xe044664cc581ba) (w 0x30e3a380c2998f 0x1d1e21184810899 0x3182664c4dd0a19 0x1ec422d4c618702)))) (q (q (q (w 0x332e3138aea8f63 0x47c09081550351 0x31f61908c7c999b 0x39a61bc093186d) (w 0x15744d24ccf813e 0xcac0c8840499a3 0x33561c08c6c99a7 0x335e193831f1301)) (q (w 0x3206221865d1901 0x336651a83a91625 0x212266dc1a31765 0x73413d4cdd8b2a) (w 0x24c04886c099bf 0x16fc2dd8c8499c3 0x33662cd8cd899c7 0x296c5cfc1cd173d))) (q (q (w 0xc845b34ce58f06 0x339e2d98ca896cf 0x6be0d78253046d 0x2bfa129ca0705a9) (w 0x1862503c54109d2 0x68c0914ce98d12 0x3c008803899d7 0x33be022848e99db)) (q (w 0x33c60fe8343045d 0x33ce176827905dd 0x135626a816f13fd 0x33d62f485eb1011) (w 0x1c3a67bc17901f5 0xbfa67cc5cf0d4a 0x179c63f4cfb8672 0x28660e38a1898ff)))))) (q (q (q (q (q (w 0x2364007800d1039 0x33f61b4896491b3 0xdd24fec36913f9 0xcdc44c4cff87be) (w 0xef439d4d018672 0x1ffa679c2ed19e6 0x34165cb8d0395b2 0x2012683c6770bea)) (q (w 0x34264fd837b0512 0x1b7a685ca710c05 0x343e35e8d0d951a 0x34461bb826106f9) (w 0x11d2523ca470f15 0x141c24844238846 0x345637889d69a27 0x345e1d683af00dd))) (q (q (w 0xb823e4c7c90c0d 0x73c2fb4d1981a2 0x34760bb81a89a37 0x2efa68fc1750e11) (w 0xe5c1674d218db2 0x157c4244d23874e 0x16f442a8d211a4b 0x240038d229a4f)) (q (w 0x2d7416c86e49a47 0x34a62a3884896bb 0x286a695c6ef1081 0x211250dc443087a) (w 0x18bc31687cd1772 0x34b60058009000e 0x1bec34b86a10ce1 0x19c1f183630116)))) (q (q (q (w 0x1c24382829100ca 0x34be313847086c7 0x34c62e586f50f71 0x34a2699c69b0e0d) (w 0x34a642688551a42 0x33262478cc90925 0x162c69ac6ed0f71 0x34e6331864c9a6f)) (q (w 0x48c08f81730351 0x21242a4884c9a77 0x210269ecd290b2a 0x1bb44344d3f8dea) (w 0x34fe1628d3e9a83 0x2c2f08c210915 0x3502610c02b004a 0xd141a882cf06c6))) (q (q (w 0x24003854d1066 0x34f43fd8c591842 0x161c42487b90dca 0x2c00480070b2a) (w 0xec21b1cd29109a 0x19403182c5067e 0x1e94200406585b2 0xb660e6829f1712)) (q (w 0x1f4243ec29f10f9 0x158c3e84c218a9a 0x9c0128caa9a53 0x11cc28785409a7b) (w 0x2c0038c1f0b7e 0x21c2394c1f8db2 0x307c29f853d0a1e 0x35062b18c94983f))))) (q (q (q (q (w 0xa7c6a1c1eb0421 0x32541a28843107a 0x1e1c16b80bf1066 0xc2469088490ed6) (w 0x351614f8210992b 0x1e0c0f588431572 0x194169883d1a46 0x2f0432b86fb06fe)) (q (w 0xc240e68c950fd2 0x1b943e687cf0032 0x2c31986270c5a 0x11fa032c0070012) (w 0xb4c1bf86fb0cae 0x1dac3c387ff0432 0xa7c5b587e915b2 0x2400587cd039a))) (q (q (w 0x21146908849000e 0x1b9223fc84300ca 0x11fc6948c9586b2 0x212400380090016) (w 0x11fe03288451a42 0x1f7c34281eb1a15 0xb142fc885d107a 0x1bec3dd81cd0cc6)) (q (w 0xdfc1c087cf0f9a 0x34b4310862f10d2 0x2c0423f886100ba 0x1c004800b1086) (w 0xd8c69088490882 0x21246a08065108a 0x1b8403288451a42 0x11fe2af885480cb)))) (q (q (q (w 0x48c08f80f10351 0x342e0318027004a 0x2c56a8621183d 0x20e415e83630db2) (w 0x349c3824c1f80ca 0x2bdc30188690ce6 0x7ac175878f1472 0xd443e8830906c6)) (q (w 0x20f415f8841076a 0x1c1a787cd057a 0xd2c421800b0012 0x21121b1c0651072) (w 0x21643138d278ac6 0x212460f801906c6 0x1c1a887d11a42 0x19441c800b0012))) (q (q (w 0x3484424847f0dc2 0x2400383510fa2 0xd8e03288390016 0x2d7223fcd2b10d1) (w 0xaf41b1888d057e 0x206a032c0651072 0x34f442843638ad6 0x347468f81a896bb)) (q (w 0x347e2e08a02983f 0x34860c1817d06f1 0x7345c5cb8b0dbd 0x34ae1bf86fa9a53) (w 0x68c20b4d2d85a6 0x32963448ca49a83 0x206a6a3c6631421 0x1c0328d498dbe)))))))) (q (q (q (q (q (q (q (w 0xbaa6a5c00b0012 0x4744194d4d877e 0x3740138025020e 0x9243274107830e) (w 0x157429788249a9f 0x206c36c802b004e 0x2c004800700ca 0x21426a9c8551aa3)) (q (w 0x348c4464d558a7e 0xc5c18888211072 0xf44182488d8612 0x16dc3844d2383f2) (w 0x21242a5884c9aaf 0x19440d85950b7a 0x354c0058009000e 0x194446881a9ab3))) (q (q (w 0xba40058009000e 0x1ee42c38d52911b 0x35644348d5b8dda 0x35660058009000e) (w 0x2c00480071ab5 0x357638488689ab7 0x356e6ac83b31ab6 0x21542ca854b1091)) (q (w 0x1c032881b1aa2 0x1b646aa800b0012 0x284c6ad82ed01ba 0x1c4468d4b1016) (w 0x1966ac800b0012 0x2bea083c1070805 0x34fc3dc46838d06 0x24032881f0b0e)))) (q (q (q (w 0x323a032c0070016 0xa1415b43b7876e 0x1960328d52911b 0x21741e786f31081) (w 0x13b4384808b0d42 0x305c41c4afb8116 0x323e0328309061a 0x9c01483a705c9)) (q (w 0xe5c1ba4d3f80ca 0x29426a8c3cf1a97 0x1b7a528c1eb191e 0x7ac18d8c8f9576) (w 0x1bcc6a887ba9aa7 0x1940058009000e 0x2bec14586a310ba 0x35462ae881a95f7))) (q (q (w 0x9c01283570235 0x46c2a987d08237 0x6040bb8855109a 0x1c38485c30ba2) (w 0x46e1ec800b0012 0x35561ec85c30e11 0x14c444e4d5995f6 0x24003811b1036)) (q (w 0x46e57d8d590016 0xf6408d8acd10a1 0x2c004800715f6 0x22a566c7050237) (w 0xf5c1ec88411a62 0x1c0058707079e 0x46e566811b0012 0x1262420c79305dd))))) (q (q (q (q (w 0x46c23f441f883e 0x9c0128cea88ff 0x2b362888bbe8933 0x4ec2c5855d1091) (w 0xbb41d9837702f2 0x194031800701ba 0x11fc1cb883d0622 0x284c1a9849910aa)) (q (w 0x9c012811f1016 0x20f418886df06a6 0x2efe38d879a95f7 0x1594675cd371049) (w 0x34c600380090016 0x2c00480071a69 0x2bec69887d09a6f 0x21a40058009000e))) (q (q (w 0xd4c24c4afb8236 0x1cdc25a85f88933 0x6c12d838d0f3a 0xb4c0a483f5105e) (w 0x2b6456e8d2905ae 0x73418886df101a 0x1c57d87cd06be 0x11fc41e800b0012)) (q (w 0x34c6103861e95f7 0x2bee57d8d3f1071 0x33aa69fc62d0dd1 0x2c00480070a8e) (w 0x7345b282d699d7 0x2fc37283550f9a 0x2c00480071092 0x21326acc30f0cae)))) (q (q (q (w 0x3564297851119d6 0x9c42a8c530fa2 0x46c434883d0056 0x28440148b210fb6) (w 0x240058afb10ca 0x34d2015c47f000e 0x21a4015847f8b0e 0x2c00480070236)) (q (w 0xd6c3198d268057 0xb4466e86e50dc2 0x215208dc1030056 0xdf23edc11b0aa6) (w 0x2bee618808b0516 0x46c42a8acd1a49 0x2c00487db10a2 0x1c1b1811b800e))) (q (q (w 0x22a1b1c00b0012 0x149466e47db89c2 0xd8e1b188551a4b 0x212242ec6f110b9) (w 0x46c40d83630aca 0x46e00380090016 0x4021b1c6290dcd 0x1c08f812302e6)) (q (w 0x2dd2693c027004a 0x32325bac30b076a 0xc2c0724c8d8716 0x1c2a5881a81cb) (w 0x3494424800b0012 0x30240bf87089a4b 0x11fa604c11d0202 0x11fe0058009000e)))))) (q (q (q (q (q (w 0x22c28581990bc9 0x216457386a518b2 0x1c24339829114a2 0xdf26acc0670e0a) (w 0x1eec6adc24907c2 0x1ee437886f51012 0x170c2db8c310116 0x2c00480070b82)) (q (w 0x35626afc06500c6 0x357e6af87090766 0x17042e185b715f5 0xed438487070f76) (w 0x2c00480070766 0x210c41e806500c6 0x357c4344afb8056 0x349c1ac87cd08fe))) (q (q (w 0x2c00480070a62 0x20f408d88331a4a 0xd646ac87cc88ff 0x2c00480070dca) (w 0x94662811e9a4b 0xac421830b004e 0x349e41e811b1066 0x4742a1819914d1)) (q (w 0x35664188027004a 0x44c07887db0bc9 0x349440d8d271ab2 0x1c143848afb0522) (w 0x11fc428883d0b7a 0x20cc003800b0012 0xa441f841138236 0x44c69b88688fb7)))) (q (q (q (w 0x2423f885115b6 0x193a56dc0070016 0x146469a4afb850e 0x2423f88511a4b) (w 0x44c43480070016 0x1b8430686da9a4f 0x119c422856110ca 0x2df43e64d3780ca)) (q (w 0x2400386e506b2 0x34dc3e78d490016 0x205c693853d08a6 0xbb43c787931472) (w 0x21441858adb01ba 0x1c005800908fe 0xefc08d883319ba 0x210c41e811310d2))) (q (q (w 0x349429f4adb8056 0x2b6c2d98d3499bb 0x11fc428811310d2 0x44e003800b0012) (w 0x168223fcacd1049 0x1c143848a6916e6 0x44c031883100ce 0x9241be4067959a)) (q (w 0x1eec6ad885c9063 0x18c61880650dea 0x171c3dc85cf0116 0x1c005800900ce) (w 0x240038d5080cf 0x22e08988550016 0x218442ecad50ff5 0x294456c867d14de))))) (q (q (q (q (w 0x1f3417681cd0f16 0x179c1ac80dd0f9e 0x22c36d8d0b023a 0x1bac3dc88090a32) (w 0x2c00480070dda 0xc2c0328027004a 0x18c0d4811b1066 0x19c43483bf0226)) (q (w 0x11fc0158843107a 0x19e0058009000e 0x9c08e8d1d19b9 0x2c0048063004a) (w 0x44c03380f1000e 0x3574015811b1066 0x18c01581131a3a 0x94013811d02ea))) (q (q (w 0x19c08d883301e2 0x1c60f8c0880cf 0xac0318027004a 0x19c089811b1066) (w 0x46e0fd861c8117 0xe2416982550801 0x22c675886888ff 0x19c426811310aa)) (q (w 0x2164573886080cf 0x1f3420081eb053e 0xb8c172834f06fe 0x2c00480070052) (w 0x210c41e8065004e 0x22e03388390056 0xa4172837f020d 0xac4218065004e)))) (q (q (q (w 0x20f417680671072 0x21142b18848820f 0x21644288a75159a 0x1f343e881eb01be) (w 0xa4171834f06a2 0x9c0058009000e 0x374033883900ca 0x20f417581e105da)) (q (w 0x41c3d28acf1a92 0x41e0058009000e 0x2b34426845510b9 0x1c0048ae70f9e) (w 0x42429441138016 0x135c4ff87310886 0x20ac00d86070c06 0x44c412401b905e))) (q (q (w 0x2b9c3e786070036 0x6240c688610116 0x100414b829f0536 0xdfc3e687d10806) (w 0xb8c172834f06a2 0x1e9440b86df10ca 0x1e343c987c31472 0xa4083878b0f1e)) (q (w 0x9c0058009000e 0x20e4015884300ca 0xc2460b401b80ce 0x6c033883900ca) (w 0x22e1ce82e48037 0xa400d83b50f76 0x9c0058009000e 0xac421883d00ca))))))) (q (q (q (q (q (q (w 0x100200dc0671072 0x20ca014c27904ea 0x213444e85590932 0xae0058009000e) (w 0x822033c3d50e0d 0xf7c3874107851a 0xcf40798abc8213 0x62614182b88227)) (q (w 0x305a0c6c62919e1 0x1a34326406580ca 0x317400d4275894a 0xa5e542801a84f3) (w 0x18c01380251a75 0x12662298aca80c7 0x2bea21cc4390bf1 0xf54401482b851e))) (q (q (w 0x20ae4158208905f 0x34b241ec28f0e0d 0x3e418348458cae 0x21660e68a9a9093) (w 0x72e14d81cb0421 0x353a14dc17901f9 0x18a42ec5e70d3e 0x21542a98833068a)) (q (w 0xa5c43240638036 0x2c0048007113a 0xa5c0318864852f 0x1654566889d109a) (w 0x20940058009000e 0x18e0058009000e 0xa7c10c810b080d 0x195c6958ad50032)))) (q (q (q (w 0x1d943d18c791782 0x158c05f87fb10b2 0xd1419f87d11086 0x6c0058009000e) (w 0x20ca085c1cd00c6 0x1c2b1854916ba 0xa5e00d800b0012 0x1fea085c10b0dc9)) (q (w 0x20d41a1829717c6 0x2c00480070216 0x2162085c0630036 0x1b7c4068ad9176a) (w 0x34f41a087cd039a 0x20cc00d854b10a2 0x42c40d80630aca 0x18e0058009000e))) (q (q (w 0x20d44198cab0055 0xc8c19383291042 0x940058009000e 0x96184801b004e) (w 0x1c1908a851041 0x219400d800b0012 0x9e44194027804a 0x18c0128865004e)) (q (w 0x940328838804b 0x20945668850804f 0x206c3e885650ab2 0x20e40138339066e) (w 0x2c0048007004a 0xcec18240078036 0x2e0e382d68013 0x6e0f482770c05))))) (q (q (q (q (w 0x96221843d1431 0x3362013c6eb1011 0x1b64612402b800e 0xb941a781da80c7) (w 0x1bd43dd406585c2 0x5743dc8065057e 0x282c1d7866b1486 0x2072085c0070f6a)) (q (w 0x167c58988250aba 0x206c3da8a0b0cd6 0x187a085c0070216 0x9a0f4c5e70d36) (w 0xc4459142778216 0x42c378880884f3 0x20ce0ac81a6852f 0xe9c14bc2970df5))) (q (q (w 0x1c3da8b490f72 0x20642f18708906b 0x1ed451a81a7004e 0x56400383a700fe) (w 0xe9c20884150692 0x164414b87b89073 0x1bcc3dd4297874e 0x1bec13b8819079e)) (q (w 0xa5c51a88091072 0x9de00383a70f6a 0x42c13484cb0ce1 0x9dc41a83a70df6) (w 0xa5e156822a84ef 0x1682338c25f0499 0x12a23bfc15d0efe 0x1c03144bb8976)))) (q (q (q (w 0x1ed625f84aa80c7 0x20d60af815306f1 0x282a41cc0071481 0x1c5154843800e) (w 0x1be003806e909b 0x2d2242ac0071485 0x1c54f4861800e 0x21a60038b6090cb)) (q (w 0x2d4a505c00715ad 0x1c5af4a19800e 0x10c600384309457 0x2c4a38bc0070e2d) (w 0x1c5a54a41800e 0x25e00380969487 0x2222528c0071871 0x1c01e4889800e))) (q (q (w 0x29be0038c24807b 0x20a01dc0070075 0x1c4484083800e 0xe600380389123) (w 0x309a03fc00700fd 0x1c6094a9b800e 0x2060038080953f 0x30a2566c0071731)) (q (w 0x1c64d4ad7800e 0x2bee0038c8495b7 0x324a589c007168d 0x1c62b4b23800e) (w 0x28d60038a34968f 0x338a5a4c00719d9 0x1c68b4b4b800e 0xa7614e873c800f)))))) (q (q (q (q (w 0x2d4e17180ab0861 0x24f44968c551255 0x2d7648689391252 0xbfc181817f01f9) (w 0xc2c1754b5f8db2 0x4400687d096c3 0x303a3e8c8b1001e 0x289c5bc48b18162)) (q (w 0x842fe4a278dbe 0x4440f4b998046 0x207e45e800f001a 0x22f635383d70e0d) (w 0x17445dac3d90e11 0x303e0fd86189813 0x282c609c39f0df5 0x4ea60bc59b1482))) (q (q (w 0xafc68c414d829a 0x132c0af806e983f 0x1b7c54686be984b 0xd440234c27853e) (w 0xe6c0374c29869e 0xafc16f83998732 0x30e612586528737 0xc0262bc01501ad)) (q (w 0x2ff263cc303020e 0x2d944404c85873a 0xeac4214b65839a 0x326e15986ca9927) (w 0x32ae24884230925 0x40266cc6ed11a9 0x33760918121014a 0x1132671cc05040d)))) (q (w 0x340c2fa4ceb8852 0x33b627b84410d7a 0xdea678c429089d 0x10bc2394d0b826e) (w 0xb8c05284309a2f 0x33662d98cd89a4b 0x1af25eecbdd0801 0x268c4d109b2)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(3,112162871091344),(4,7121298996997744017558),(5,1387139475112747028),(6,927837191354343568),(7,927837191689978000),(8,927848737300267152),(12,1080970574069645424),(13,108209781791902498289950756),(14,145140366901257),(18,1724175668055445663579429754945540),(19,1053948976305422463),(20,11806208974138999431207),(21,129207717339280),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,12396644407632502292552),(35,92369178460297),(36,109961364504713),(37,13423149193),(45,15089778950057228369924),(46,140204444623063),(47,145),(48,3449189),(49,968380584526364818),(50,75262569062031781549850772),(51,140203706032311),(55,112161730035856),(59,14942214005766452543494),(60,124258908332215),(61,1148520721598955670),(62,13577312604387119996969),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,842272648067317908),(74,6936804533563573993620),(75,16174776481),(76,131954281685163),(77,1080987069898653896),(81,1878015339741216787),(97,14647093112288856678418),(106,810733705035423890),(107,954848893111279762),(108,954862087519248530),(109,954862087519273109),(114,11437373174605322559519),(115,10256777031044749778962),(125,819742003801809042),(126,963857191877664914),(127,963870386419859607),(128,963870386419851410),(131,1035932928931324066),(132,1148548761762881719),(133,8744815143515535458450),(137,968380035307593881),(141,8781695141206178521257),(165,15827576648814569930772),(166,981873240057274514),(196,1080969476504428716),(198,9187518980837935972488),(201,10625756950164884652056),(210,864779649745649816),(211,1008894837821505688),(212,1008911880453079196),(213,1008911880453079192),(215,1342130966160039973),(228,11363487114170745593897),(229,10920765256401179451430),(232,10773132750418941878306),(237,94569275629730),(238,98967590576290),(239,98967590600869),(244,1148547113099509926),(248,10847144907794660253730),(259,819750800968704162),(260,1035923583082487970),(261,1035927981531652258),(271,954869236425367636),(297,1697890048626040852),(314,8892393622247847977167),(315,873804442729988242),(316,544968543952085028),(317,1333096278779002897),(318,1396176911138742319),(330,8781690634858913194150),(331,58337459977440638203625608),(333,963855542610223250),(334,153820591362847165308878712191096675418116),(336,1541621601013594069809542570573828),(337,11216124826914795126824),(346,864788446912544936),(347,1080961229026328744),(348,1080969475564880044),(349,1080969475564863656),(364,279807092273981522863165186089),(433,136904701313193),(436,15033917536),(441,71335294326897291684176051),(460,918838240383246480),(461,7527113856371033145488),(475,96717644530287048760139807),(501,1144019871287689398),(502,131957302050973),(517,869295345343127705),(527,12175256455500821782597),(529,1035945575865442501),(536,64079857656643871470452882),(540,195717969240100),(546,11953868503918762827842),(550,112163609419970),(551,116561924366530),(552,116561924391109),(557,12027664488512367419458),(568,963883583378350274),(569,1035941177416278210),(570,1035945575865442498),(572,207264854622246),(575,96725429056287803458363437),(588,896282853212880934),(603,15495751454661412470852),(605,981897982089142466),(616,1657386792527847503),(618,118478235523397875182731270),(636,104466155479194),(644,1008921229322191048),(645,1080978823360118984),(646,1080987069898670284),(647,819753549076562071),(657,981902380739748003),(765,13577871053489693007913),(770,1612420065150943270),(800,195720653414436),(803,140203706269759),(805,68312057278507104712540306),(813,195720251088973),(824,837765199679496354),(833,14093884491595690663998),(891,1769983929903431738),(902,1148550411030372527),(904,14351864145614343290884),(905,1603343596932210761),(906,14499438098204019703812),(907,1085497818096042128),(908,14647012050793696116740),(909,14794631044877875544068),(910,1387141674337476649),(911,15385543939646875410468),(912,118211593429015),(913,140203705983159),(914,3547457),(915,136354475966551),(918,3252489),(919,14315015698961427202052),(920,14499483139698522718212),(921,14610163604140780027908),(922,14794640053176776130566),(923,14942204997467551956996),(924,1751969531393949754),(925,14351918195407746891782),(926,1582216129875072045039775274549252),(927,14610172612439680614406),(928,3383643),(929,3416379),(930,3416411),(931,128106796474565),(932,3186967),(933,3252503),(935,3514649),(936,3186971),(939,3186987),(942,3252517),(947,9371950397727291424942),(948,19932323896),(949,3547433),(950,3219755),(951,3219787),(954,34156139337734041719144480),(955,1008922872884396105),(956,3285297),(959,554663031731783739946193559688),(960,3449141),(963,3547445),(964,2089281327771555914135819929124868),(966,3449143),(968,495455339551440964),(969,3547447),(970,3383611),(971,3318087),(972,14314961665113761087516),(975,106663500726289),(976,1071985917487964323),(980,579423041849166354041907200154),(981,20871847992),(983,1085497268139319472),(984,14462634706242028232770),(985,3252551),(986,1067481768373346498),(987,3187019),(988,981891382267494490),(989,873800593164091450),(993,3416405),(994,3514709),(995,3383639),(996,188573156950054),(997,128656686538949),(998,873790697559441448),(999,1035934577795940454),(1000,927837191354384408),(1004,3514721),(1005,9372022455321329320094),(1008,7637875394953573073032),(1009,1085495068512084144),(1010,9187446923243293974664),(1013,3023207),(1015,140203907670238),(1016,128657088569428),(1018,3416427),(1020,277331515939561721611654660100),(1021,900826588974825544),(1022,8670825501939333480621),(1025,140202833797310),(1026,1067481766225600674),(1028,1053948976305422442),(1031,7121289990348714778777),(1032,16175161532),(1036,1144020968852832382),(1037,1116999371088609400),(1038,1008912980031717472),(1039,927841590474686518),(1040,873803891698974784),(1041,3383679),(1042,954869784503271508),(1045,71335294362929935181734050),(1046,12080996517),(1047,1148541614467588279),(1048,8670825501388973662362),(1049,123156108132504),(1050,104466155389085),(1051,169336870731781),(1052,1067482316988178576),(1054,140200484659367),(1056,1950089428668301334),(1057,130307899752592),(1058,1387168612372357156),(1060,7932955736241568268447),(1062,71939757254702510428618896),(1064,963876983758012502),(1065,23892369444),(1066,14698250384),(1068,1878031834496180244),(1070,1062978720179380399),(1072,132505849569424),(1074,112163139592336),(1076,132505446916240),(1077,11474167581912007639088),(1078,106115422937242),(1080,31132238202054700417024041),(1082,96717644530287597978984473),(1084,71939757254721204609564834),(1086,96718234826097957422948393),(1088,1387144423317872681),(1090,6789217068525479542932),(1092,8781690634857503539346),(1094,1080995314088116392),(1096,480378166082176798266108428434),(1098,1117015867252965428),(1100,136354475983000),(1102,8265105222005637136505),(1104,136354475868312),(1106,8781713157805590323373),(1108,7932955736791659724947),(1110,117112082825373),(1112,1004420378809008279),(1114,4058770141606545268804),(1116,927840490963058740),(1118,140203236270255),(1120,1612350796187099206),(1122,1607818056078630948),(1124,8228103644170304241823),(1126,96717644530288698296016921),(1128,136355146301531),(1130,981897980142665818),(1132,8265069193209423577184),(1134,136354072559723),(1136,140203505017054),(1138,13171227492750291402760),(1140,1117009818529235050),(1142,1144037462735388731),(1263,136354475983060),(1264,123159665344633),(1265,864790092622274615),(1266,864791196093849657),(1267,123159665246329),(1268,6715371514092491055158),(1269,7084369471803746623542),(1270,7084369445960928378933),(1271,959382182505652377),(1272,8560329690579088072873),(1273,968389381894627481),(1274,8560329705973257412771),(1275,855787295844221085),(1276,6752269527285920612488),(1277,855787295844245658),(1278,15033172059),(1279,14462598659850004201478),(1280,589330491430653589614870552739),(1281,140203907596495),(1282,1040453574143393993),(1283,69521462844087434034585750),(1284,869299194237984922),(1285,132507057225872),(1286,4169459615997910188102),(1287,11437274092115052650534),(1288,15839273147),(1289,3383607),(1290,3088695),(1291,1697891148137685030),(1292,130307228795024),(1293,1724175665335251888982071854546948),(1294,8191322758108935610527),(1295,1062978719374139562),(1296,1612350796187099174),(1297,7416419872882147139732),(1298,1148548761293119647),(1299,544997684500004920),(1300,8338730055519816704037),(1301,132505446875280),(1302,2941225),(1303,119857371898002),(1304,968389382096052374),(1305,196828622020711),(1306,129205234008208),(1307,8523251548799699968169),(1308,3481959),(1309,8560329699926614810820),(1310,9150593984537971728581),(1311,16711753897),(1312,15100903568),(1313,14295597200),(1314,129208120131762),(1315,1400652473219588116),(1316,1387190602604912676),(1317,9150593988936488075462),(1318,2941239),(1319,131407411642539),(1320,8375790198843614871698),(1321,11437445230550160171049),(1322,7010609527555657932954),(1323,11437373172956122243097),(1324,421967250557172199599835668075926960259076),(1325,3481957),(1326,123159531028567),(1327,127007687327907),(1328,13245014472893621649444),(1329,34156213151715989725290537),(1330,140203907309743),(1331,8560311681679344820360),(1332,1076469725167599760),(1333,1396220891603853350),(1334,122060220833942),(1335,968389381626019986),(1336,3383655),(1337,31132422646974139901181972),(1338,9187518998432269516950),(1339,15839273141),(1340,1121496924677259414),(1341,486421748863377449),(1342,118211795796118),(1343,8560329705974398525606),(1344,25300598820),(1345,1040449725718405270),(1346,16711688375),(1347,128657222451259),(1348,3088681),(1349,9408825884121859932310),(1350,3088753),(1351,3088743),(1352,3137913),(1353,2924853),(1354,11437274092114985426982),(1355,206716306726965),(1356,824258248953872534),(1357,72846562340430664325890192),(1358,544966344794472468),(1359,76775054691294352141205650),(1360,923343489412317364),(1361,1044962122310926447),(1362,72846082535912671599206553),(1363,1148541614467752086),(1364,1148524020133961878),(1365,2548021),(1366,11474127037969012654088),(1367,999917328870662303),(1368,11400340061674174447624),(1369,140203907670206),(1370,136904701386921),(1371,9408924974860010840240),(1372,3481897),(1373,207265324654630),(1374,869297544769233046),(1375,9187383865151929393302),(1376,8892199942722040438944),(1377,8043600154838470156311),(1378,9371950397727291392174),(1379,136902688022697),(1380,3088705),(1381,544992184458739750),(1382,589330491430527478378198753424),(1383,3449209),(1384,2629943),(1385,1040453574143320214),(1386,16712081609),(1387,596759038692807993911825105040),(1388,3416421),(1389,4685778901167257960827671687643280),(1390,3416373),(1391,16711688373),(1392,2629941),(1393,16711606453),(1394,196825936937063),(1395,16712081639),(1396,927846537807249552),(1397,8781695141208057897161),(1398,140203236507855),(1399,140203236450511),(1400,140202162446495),(1401,1148521271623344282),(1402,8781695141208057634985),(1403,1612358493171146790),(1404,1612358493171146822),(1405,7600842276523591581840),(1406,3449129),(1407,1035941177416278213),(1408,2039865),(1409,71939794188723605458084010),(1410,869297544769216676),(1411,58337681405931764070031520),(1412,8892199942721839112352),(1413,1612349146651091017),(1414,7822104082230603603991),(1415,89464679908407982143340552),(1416,6973698021711395790996),(1417,129757070499984),(1418,2531625),(1419,140203907703006),(1420,1013430327111729350),(1421,136904768397465),(1422,16711590041),(1423,16712007737),(1424,1121502422638174372),(1425,129207314686096),(1426,1396207697866981431),(1427,8523224525002509672598),(1428,1071983720075411495),(1429,1058472920119468213),(1430,999917328669417622),(1431,1013428127551529110),(1432,8191322747112879743129),(1433,6789226075724801400982),(1434,70124486727690471777525896),(1435,8892199942722308997289),(1436,11437373172956055117849),(1437,8892402627248079315110),(1438,8781695141208057831625),(1439,869295895300423828),(1440,8301904120816382165128),(1441,140202632290487),(1442,9408924972659309617328),(1443,129206912032912),(1444,7600842271575050961040),(1445,68010305569549354142023824),(1446,8892375605649106927791),(1447,14228693186),(1448,68312352435422232300568732),(1449,64080853794336300875415704),(1450,1148539964126404752),(1451,119860593516738),(1452,7121298996998348021926),(1453,70126220762173494508462216),(1454,4868347815329774526725513747595316),(1455,64685316704144714168991890),(1456,11437274093764252966950),(1457,14228742341),(1458,486424497843773481),(1459,11363577191111565156377),(1460,128654135484456),(1461,1603328201487458345),(1462,8781690634857973596329),(1463,93699942342891860847427639),(1464,11363739320698083385380),(1465,122060489285830),(1466,11806208973589176557600),(1467,96717644530285399425548319),(1468,195720653922372),(1469,195720318197837),(1470,1612345296145539113),(1471,11437274092115052650518),(1472,93694961046369001632358425),(1473,13577312604388260913200),(1474,13577312605488510935113),(1475,1121499673590669476),(1476,28253716516),(1477,66527701696548),(1478,1044962120432017571),(1479,8781690634857772146851),(1480,1040435979809480854),(1481,892989),(1482,8523251547150365376681),(1483,13577312605488510672937),(1484,23891640325),(1485,32644797438128138798669865),(1486,128657491050555),(1487,1603343596931948585),(1488,1071985919434211494),(1489,128658297348243),(1490,1387139475112796180),(1491,89464679908407982143356936),(1492,195726290624553),(1493,1612349146650828835),(1494,7932928714642595979400),(1495,122060220833990),(1496,1071986469458731210),(1497,7932969247039242313864),(1498,140202632290463),(1499,13135468935899433574436),(1500,3136275288292529184809),(1501,3449191),(1502,3137895),(1503,11695578040494670872580),(1504,195720317935657),(1505,1612349146650828841),(1506,71032730776550515221758147),(1507,11363577186163292930073),(1508,9408924972659376513193),(1509,23892697156),(1510,119860995194939),(1511,119860996030548),(1512,968391031162069145),(1513,70730351788226115544768659),(1514,17114316911),(1515,1040453574143418569),(1516,16711688361),(1517,3481969),(1518,7464719092842147810406290069848112),(1519,140203907539151),(1520,7416419872882147139734),(1521,136902688047273),(1522,119860995547220),(1523,116560313409685),(1524,123156108107928),(1525,8301940162808614428822),(1526,12953542765),(1527,136902687924377),(1528,124259512541362),(1529,1148548761561784510),(1530,128657088274516),(1531,128657491918932),(1532,999917328870744259),(1533,13208377722364716834889),(1534,855787295844245674),(1535,8670825501939333480611),(1536,819747501359243321),(1537,945859288190328995),(1538,855787295844130979),(1539,1071984270166769859),(1540,140202162528415),(1541,8597191662327154942121),(1542,1053958868621434964),(1543,8781695141208057569449),(1544,129206912049330),(1545,15839223981),(1546,129206710608035),(1547,132506252173456),(1548,9371954918370892693679),(1549,9371954918371161129135),(1550,864791192536604731),(1551,7859159754946901352601),(1552,7158066367311622365269),(1553,12986944728737795022873),(1554,130304812875920),(1555,36574175502958527894716457),(1556,1121498024188706953),(1557,8781690634857772081315),(1558,8818561578617231671459),(1559,1008928922883293336),(1560,1004422574141300882),(1561,819747501359702073),(1562,7859182271295569412253),(1563,2292152470062705267505270049783812),(1564,8707921672961711890595),(1565,1044957722989633672),(1566,9408843898519362584720),(1567,8781713157803979694253),(1568,14631256191),(1569,819754099503210553),(1570,1693453527530406009),(1571,864790095776915513),(1572,1017928978265587907),(1573,8486326531056171548839),(1574,3456766605433942619774236396733917710283571206),(1575,139652607492155),(1576,17047437371),(1577,16711688345),(1578,34155954726159423440871465),(1579,954870333856481429),(1580,16711999689),(1581,1703910586891928834940339568640004),(1582,16711606425),(1583,11437553315291949621270),(1584,96718234826099056934559785),(1585,1008926177527169213),(1586,8855491107651666583633),(1587,13577312605486631624745),(1588,96718234970215894344867865),(1589,7932955736791659724953),(1590,96718234826099057001693225),(1591,999917328870596761),(1592,999917329071923353),(1593,1143997876692328533),(1594,15385543939646875410473),(1595,4665206772184756009858194104090628),(1596,69520023853916902279889046),(1597,1400655222199984169),(1598,29319587364915352709799961),(1599,1085496718383702214),(1600,13134590733973505613865),(1601,1657386792662081613),(1602,104466155479210),(1603,8228117156068765073567),(1604,139652674601044),(1605,15347943297296510533668),(1606,11363577191111296720925),(1607,544996034964029478),(1608,1445688469493293076),(1609,1067482317256630416),(1610,16711491737),(1611,8486367034861421453376),(1612,1603340846676647972),(1613,8892402629997260972201),(1614,1040449725517078678),(1615,8523364151435908800665),(1616,139653009899579),(1617,9371810780636921716795),(1618,8892389116449197318345),(1619,139650056806452),(1620,999919528229396633),(1621,70126184003807081819349128),(1622,614080526323379183558149144696),(1623,510089935508051612032952303656),(1624,8855473099851636269140),(1625,828748653367820424),(1626,1144031961552986209),(1627,1008921229322182856),(1628,544969643530838054),(1629,4464575970687949660201),(1630,1697917539570991142),(1631,1333096279584350215),(1632,8781690634857772146863),(1633,129206710583459),(1634,680110068347633719),(1635,96717644530288698228908057),(1636,72544109475046431921832072),(1637,9187550532427432255689),(1638,67706930276892741375017096),(1639,10256777031044749778965),(1640,1144030862041358433),(1641,96717644530288697490612249),(1642,792315779695403474408115183657),(1643,1116998264529788969),(1644,68010305569566946797797503),(1645,8302003213204337139848),(1646,64684320570944889677881480),(1647,1333096279584350225),(1648,202317723713553),(1649,57430913249739798144680103),(1650,1391674414445535273),(1651,1013430327111508121),(1652,8892389116999288766630),(1653,124808261599429),(1654,4169459615997507575881),(1655,8560194582591139291289),(1656,124808798503109),(1657,7890624882221308542132586534797318),(1658,1053969321632612458),(1659,819740354534367378),(1660,1148544913002586302),(1661,9187334333254019203238),(1662,15033172026),(1663,9408686257138436554922),(1664,1008923976691802293),(1665,3023205),(1666,13171484235866900537385),(1667,38387564223372722847621161),(1668,586854307718535750471763902618),(1669,8080520683831013228691),(1670,24764162104),(1671,4464621033075992297528),(1672,855786745484386458),(1673,8892375602350102462600),(1674,139653681234011),(1675,1035952722691031239),(1676,7859159753297432559769),(1677,195720317935661),(1678,1008928924963709084),(1679,140203907621071),(1680,1004406083547381919),(1681,7121271975400382472342),(1682,64079857656643871470452887),(1684,544994932298260521),(1685,1933373),(1686,1387238431360720932),(1687,75264229494198190269325506),(1688,589329282504743889796995547298),(1689,140203505017022),(1692,1085498367852429514),(1693,67706930276891641863372936),(1695,136905372541112),(1696,8301904132363334844569),(1697,89464310932993562019962916),(1698,89464679908407982143356964),(1699,132506923311291),(1701,869299194237960362),(1702,11437553318590484504614),(1703,8781713157805590405295),(1705,544996034964021289),(1706,140202833617055),(1707,140202833830078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2173218,get4 s2173218 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2173218 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6428e80d705c9 0x1041958b0e89b3 0x349e19d8b94961f 0x34d61f881b906f9) (w 0x312e1808c4b0609 0x1b9a14ec2990539 0x147436d4d37868a 0x352621584729a7b)) (q (w 0x180c3f987931a99 0x1cba6a8c31303d6 0xcb436f4d598cbe 0x33ee15e8cfa9ab7) (w 0x3ea6aec2570545 0x3526afca8518a6 0x2ab41774d61802a 0x2cee3488b3a955b))) (q (q (w 0x1b926b1c1ad0bed 0xf3c3834d65869e 0x35a615f86da9acf 0x35ae1a680d11445) (w 0x2a2a6b6c1f505fd 0x3441724a8b8a32 0x35c6125864e9adf 0x1b0a6b9c0f31551)) (q (w 0x2b942454d75986e 0xe3e5df838e95cb 0x1fca5dfc1b303b5 0x78455148419082) (w 0x35de0dd82069547 0x96612c82570421 0xb8a6bcc3bf16c1 0x31e26bdc0d1069a)))) (q (q (q (w 0xaf42188d250026 0x1045588bc69afb 0x3cc19b83029563 0x144436d4d7f857a) (w 0x360e18582d29b03 0x21d26c2c3c705d5 0x21d614f8add0f46 0x2ba257dc00f15f5)) (q (w 0x3c4444ae980be 0x361e02f800d0022 0x361a14dc0ad0535 0x444104b3d967a) (w 0x208602f800f001a 0x3c00680110f9d 0x137424947cf80be 0x179c67a4d89891e))) (q (q (w 0x33de0568cf699eb 0x3522338c1b30ce1 0xb1467f4d4989c6 0x348e19d8d2299ff) (w 0x30aa61cc5ef1871 0xd426a4c2b8bd6 0x294636a8a5089ab 0x72243cc4ed10f1)) (q (w 0x215c63b41c9863e 0x280636b8a0090af 0x9263bc3271a51 0xc7c16c40218042) (w 0x1aa404486aa804b 0x1aa616488a885b3 0x341a26cc51109b1 0x157c48146ab8cb2))))) (q (q (q (q (w 0xec01c83069153 0x30f4007800d103e 0x2bea683c05f0ba2 0x3e429f4afb80be) (w 0x362e1478afa9a53 0x8ca6c6c0450461 0x5fc5344d8f808a 0x1244260844e9b23)) (q (w 0x365623a8d93891e 0x1ab2523ca4714ad 0x1a8c3834d978522 0x366e35087049b33) (w 0xf946cc4d9d8b9e 0x22045708cd49b3f 0x6e41044cd5863e 0x47a6d0c34306fa))) (q (q (w 0x6a40d58155008a 0x368e0fc82fe8357 0x369626d84b90a19 0x360a454c8a91381) (w 0x345a44da7839a 0x36443824da980be 0x4e26d5c05f0e12 0x54c09c4dad815a)) (q (w 0x5fc1f44daf8b06 0xc2c18f890e9b63 0x36d60e689109b67 0x12aa6dbc30b16fd) (w 0x110445a4db9897a 0x36ee2538470916b 0x1e426dec4e915d1 0x7dc11747918882)))) (q (q (q (w 0x2d660fc8b589b7f 0xbca6e0c0e900fd 0x136c65b4dc3878e 0x3d607a807e89b7) (w 0x106265bc6eb1275 0xf5c45c4dc58562 0x1142454dc787b2 0x372e0d185e49b93)) (q (w 0x37361f383e51171 0x24aa6e7c6f31275 0x374e1e78dd18dea 0x24a26eac6f11275) (w 0x6ac0904dd7863a 0x36363188d8c9bb3 0x25026edc4630a79 0x1bac4a04ddd8dda))) (q (q (w 0x36b60bc8dac9bbf 0x3f26f0c6a70e1d 0x3dc1834de3802a 0x29fe3158a7e9bcb) (w 0x379e00b84a3049d 0x37a6271842b0951 0xb82591c05f1645 0x17c1ce8a3502ba)) (q (w 0x16440038a349bd7 0x26ea6f6c05f0b1e 0x26f26f7c96b0dea 0x157c47f4df18aba) (w 0x1b9437a83511be7 0x167c4cc855d137a 0x37b451a859b136a 0x9326fac05f0dea)))))) (q (q (q (q (q (w 0x37e62f78df78512 0x1a2c54d86510e0e 0x18cc0244a9b80be 0x31c48d86e30456) (w 0x2d462a82dd05b6 0x5fc0bd894d0416 0xa44350800d07ce 0x1ee44db8df70ca2)) (q (w 0x1b5c2f785ed0bce 0x17c1bf835f0daa 0x31546b2891a85bb 0x3c4db83e7129a) (w 0xa2c6fb86a10d36 0x62416e86530c9a 0x17c4bb837f06be 0x1ee62a389a685bb))) (q (q (w 0x13b435188d50ba2 0x37bc16e87090e0e 0x26d452189991536 0xe9c00384bd1482) (w 0x37d41d6815f0df2 0x37b41af8c510dea 0xc5c52c42dd80be 0x37e43284a59876a)) (q (w 0xb746f84a9b8c9a 0x290c5208999136a 0x37b437a8df5075a 0x443dd42dd80be) (w 0x1eee02f800f001a 0x23d26f8c55f11e9 0x15742af896d163a 0x2594521895f1beb)))) (q (q (q (w 0x1bec1ce83ad1482 0x25926fbc05f05ba 0x167c4af859b1bea 0x17c16e8df71086) (w 0x34008810a85bb 0x36744ef410b80be 0x2772085c3e30216 0x2e2c6fac9bd0dda)) (q (w 0x92c0e280650216 0xdec17283090512 0xb7415f8deb13f6 0x54c0ae859f0b36) (w 0x195c37c88430cd6 0x42e02f8ded1bee 0x180a16ec3bf0e01 0x1ba5dec701177a))) (q (q (w 0x37ae02f85930b2e 0x186c603828f040d 0x1cec3cc4df78dae 0x5ac12b83f70292) (w 0x84416982d709ae 0x181c17582ef0036 0x284c3b587870c06 0x17e43ef87e914e2)) (q (w 0x6e18681eb039a 0x23223ccc8e50bf1 0xa2c38748c98306 0x3ea538c3e106ea) (w 0x15744ab4df9814a 0x54c6d64dfb929e 0x14642c18a8b1bfb 0x364430c4dff89ce))))) (q (q (q (q (w 0x364602f83030c36 0x32be02f8011195d 0x380602f839f10a9 0x380e02f88430c9d) (w 0x252244c6270911 0xb9a702c0cd0692 0xe62703c26f04da 0x147407d439980be)) (q (w 0xf8c534853d0a86 0x17c2de88030e0a 0x120e24185e49c13 0x382e4608a4d05d9) (w 0x142e2f284c30a15 0x38364ed83bf12fd 0xc1a521c05f1485 0x32b2707c7071b16))) (q (q (w 0xb92656c05f0022 0x1c37d8e1184da 0xd046354e1380be 0x385e0a8813a9c2b) (w 0x36a4538828b06fa 0x3e4387853d09d6 0xb1455385bd01ee 0x75401c4a718a22)) (q (w 0x1b6428a851705c6 0x3866288852e954f 0x17c2c6858900dd 0x163633186508b13) (w 0x18725d6c3411759 0x34008800f007a 0x187270dc05f15f6 0x96c1694e1d88ca)))) (q (q (q (w 0x28ba12dc1cf0bee 0x28be1bd837502f6 0x210a41cc05f1071 0x17c426484380be) (w 0x1be02f806e909b 0x122534c05f14d1 0x17c023404980be 0x215602f8854808f)) (q (w 0x2192430c05f10c1 0x17c5aa486580be 0x21a602f886896ab 0x2862505c05f1415) (w 0x17c5154a1980be 0x1c5e02f87169457 0x30f2520c05f1481 0x17c0084c3d80be))) (q (q (w 0x3602f800c8023 0x2b32007c05f001d 0x17c56b4acd80be 0x2b6e02f8ada95af) (w 0x2d1a589c05f1625 0x17c51a4b4780be 0x2d2602f8b48946b 0x1a5a5c05f1695)) (q (w 0x17c015400780be 0x305e02f8c168057 0x30a21cdc05f0735 0x17c6124c2980be) (w 0x17e02f8c92984b 0xdd2649cddf1275 0x1bc0bd839f047e 0xe4460f4ddf8276))))))) (q (q (q (q (q (q (w 0xc5c18e897511fa 0xcb44ba4c1f8612 0x7d45828e1f9232 0x2462582c3090362) (w 0x3444ba8aa7065a 0xc0c17f8b5f0792 0x145442886d9160a 0x2c1618485110a2e)) (q (w 0x7d45afc3c905fd 0xc9c191891912ea 0x214436c8b051266 0xc2428885170a2a) (w 0xc4460f8932960b 0x2c162888b051296 0x1bc44d64c1f8dbe 0x144c4d3824b1c43))) (q (q (w 0x144428b851510a2 0x2e2c51482ea9c47 0xecc36c8b050daa 0x145442883df1296) (w 0x202c50985110a2e 0x1c22514ce23183e 0xdd41be83a11862 0x1b6428985171452)) (q (w 0x1a845ab4a299c46 0x19644d6864f1872 0x1b544d78a290cae 0x145c28a88510a26) (w 0x290a514c5111c46 0x307e5158b05873e 0x1bb44d94a299452 0x144428989a71452)))) (q (q (q (w 0xe841cf806e9453 0xe541c9806e9863 0xdec0bd813a872b 0x389635387069c47) (w 0x1b640eb83ad05c9 0x38a637a89609c4f 0x144428989a71452 0x17041eb800e9453)) (q (w 0x38ae38287070306 0x2e12716c247001d 0x19b40034b858cae 0xdfc0ea82de8cdb) (w 0x38c614f8cd29c5f 0x1a719c3e51bc1 0x19b437d8e358b3a 0x1bc44b1466d9456))) (q (q (w 0xc744a24e378de6 0xc5c4794e39865e 0x1b9a71cce3911ee 0x1ff271dc6330686) (w 0xd0c02347fd873e 0x2b841694e3d868a 0x2cc1bd4e3f8802 0x1b6437d8263145e)) (q (w 0xe8c03740b3873e 0x2cbc57443a3874a 0x35fc0798c6b0816 0x7f41814e41857a) (w 0x391606682e09c87 0x299438386971b51 0x2af619e8abc9c8f 0x104c156815900dd))))) (q (q (q (q (w 0x93a724c3550822 0x9fc16582b70cc6 0x1bc0a9883506ee 0x4ea725c4cb04d2) (w 0x2fa40b882cd0b0e 0x1bc131837906ea 0x1054208815906ae 0x2062725c4cb1c96)) (q (w 0x8b2726c2c30582 0x15120dac1bb036a 0x1b0a727cc3d0a36 0x1a9c6d44e5197b6) (w 0xf9417f4e538d4a 0x18ac30e4e55840a 0x396613282b69caf 0x35c72dc06903b5))) (q (q (w 0x17a401c44318862 0xcd46d14e5d8bd6 0x99415c4da3857a 0x35a15cc231045e) (w 0xe940d34e5f82ba 0xaf419a8e429cc3 0x3400788509cc7 0x1a9414a4e658022)) (q (w 0x399e10185eb001e 0x11b4237800d0079 0xaf419a8b949cd3 0x151428e807e9cd7) (w 0x2145c886151c9e 0x18562e880f907ce 0x36a23aec75d0e65 0xc0a727c69f0d3a)))) (q (q (q (w 0xaf419983d11b52 0x1512736c3d315d2 0x3a737c0f70a3a 0x39c627681830522) (w 0x39ce00680111031 0x397273ac2830d9d 0x11b430f4e7781ee 0x21261f388489cf3)) (q (w 0x39ee2b2856111f1 0x394c72e8e790071 0x39f642483071bca 0xf273fc0f91ca5) (w 0x3bc1824e8188da 0x3872742c3e71d07 0x17043824e1d8d4a 0x3a161a08e849d0f))) (q (q (w 0x27c6315846113e1 0x352744c1f90609 0x4206ac52f115a 0x1c1a745c3e507ce) (w 0xcf41824e8d8d32 0xf9c5344e8f81e6 0x3cc2a188030e0a 0x3a4e53485429d23)) (q (w 0x1c2438283e71cfe 0x341c73380629d2b 0x17443538703187a 0x361a031ce950b9e) (w 0xf947338b4914a2 0x173c2e880630e0e 0xf9470740639d2a 0x18c07b82c9001a)))))) (q (q (q (q (q (w 0x18e74a85cf0ba2 0xb2400682051bc9 0x39f429d8c2a9693 0x187a683c205060e) (w 0x341c36b82c71d02 0x17442e78b49040a 0x2e7c32c8d049693 0x17442e78da89a0b)) (q (w 0x1232683cbd71506 0x119c72b4e7d96c6 0x31b61968c6c9caf 0x36a274ac0d11c31) (w 0x14fc2378e9781e2 0x7641734e998a7a 0x131c52180071d37 0x2baa74ece9501a2))) (q (q (w 0xb8a74fc5e70d36 0x1a6c3874ea18dae 0x3a9628385e49d47 0x36fa753c4c70745) (w 0xe8c7224dbf83aa 0x39341724e4580de 0x22e15f808a9c9b 0xeb4754c66f0df5)) (q (w 0x105419e81a69d57 0x21b41e481350822 0x21541d485910b0e 0xacc31282309d5b) (w 0x39ce0078e729d5f 0x27fa758c5bf0b76 0x26ca1e1c3c3078a 0x15742a589c90b66)))) (q (q (q (w 0x73418f8214878b 0x5e405681009d67 0x3ade1d0806e9d6b 0x26a44cb855f11f9) (w 0x151c2a689009d73 0x23ec2a9899a9d77 0x245a75cceb91d76 0x1fc44d24ebb973e)) (q (w 0xb941a680d69d7b 0x1bac4ee4ebf85be 0x32d44ee4ec193aa 0xab41384cb59392) (w 0x27242a389a49d87 0x1bac4e54ec59366 0x2ef60f58bbc9d8f 0x3462764c6eb13a9))) (q (q (w 0xccc16f4ecb8692 0x271463e89069d9b 0x3b3e4b5897f127a 0x47c090815501b1) (w 0x25ec63089389da3 0x1b6a769c91f12ce 0x271a0ddc61f0376 0x279c4c989b10a9e)) (q (w 0xf9c1f2800e9dab 0xf161e289a49daf 0x3b6614882890c9d 0x25b44af856511e9) (w 0x24646ad89749db7 0x3b7e37589d29dbb 0x2422770ce390dbd 0xf8c0074ee38a9a))))) (q (q (q (q (w 0x9140e14ee587c2 0x26542ad89c89dcf 0x276a775c9a51dd3 0x275a5bcc9d716f2) (w 0x25a2776c96f0de6 0x3bb4777c6ef0dd6 0x147c29080829ddb 0x3bce15e8b3e9de3)) (q (w 0x26024f6c9e313d9 0x27b64f689570616 0x26a2510c1eb1441 0x3400c4ef58ab6) (w 0x34c63148d309def 0x25aa77cc34d05c1 0x3bee4b4896d144e 0x36a407b84690079))) (q (q (w 0x29ba77ec53f175e 0x3bfe2e28011001a 0x3c064ac83111281 0xb8a6dacdb51255) (w 0x2241f44f03857a 0x3c1e375897c9e0b 0x25b4784c6ef13b9 0x3c363578d869e17)) (q (w 0x3c3e1488c3f1535 0x3bfa129c2530dbd 0xc5c36f4f118a32 0x54c0bd81389e27) (w 0x192e003864a9e2b 0x542e58e8b0df6 0x160c776851f002e 0x33c400a851f1e2a)))) (q (q (q (w 0x3c5e2638b63169e 0x21c0bd87cb0b05 0x3c5678a85828f97 0x3c5a78cc11d06b5) (w 0x36b42c14f178b16 0x2241f94dad8a86 0x39d61488e7487e7 0x3c5278dc3a305c1)) (q (w 0x2d8c5a780150a3e 0x21e40084f1d8b16 0x131c5a78cf1002e 0x15dc78781830b16) (w 0x3c0a78bcf171e3a 0x152c47e4f1d866e 0x10342f24f1f8aca 0x3c861488704881b))) (q (q (w 0xb921f9c08707e5 0x35a791c15d02be 0x3c9617282df066e 0x257c793c6ef1349) (w 0xb041618a6e9e53 0x3cb62e2800e9e57 0x2ba400882910c3d 0x2692797c1830b8a)) (q (w 0x25ba798c9c918e6 0x129c78a4f3391da 0xc6c65d4f15802a 0x3c5628f8f149977) (w 0xb7c17382c301ad 0x193427686b09e6b 0xdc42c14f378aee 0x3ce62e38b7286e3)))))))) (q (q (q (q (q (q (q (w 0x29ba79dc58b169d 0x3cf636d82cd0596 0x27223e5c1830f95 0x157448e4f3f99a2) (w 0x3d0e12186529e83 0x3c5c7a2cc1310a9 0x273434289d29e2f 0x19f433b89ca8d0b)) (q (w 0x3409c46858d0a 0x3d266da85f89e8f 0x3d2e4ae856712c9 0x278e4f189ed1251) (w 0x271c484855f1345 0x3d3e377896c9e9b 0x36a21e3c3c71291 0xc0417f803903fe))) (q (q (w 0x3dc2f780389ea3 0x207a7a9c5410db6 0x9043294f559aa2 0x38b43274f578bde) (w 0x2945374f598bde 0xefc4a14f5b8a82 0x76416f4f5d92b6 0x3d8604286b09ebf)) (q (w 0x47408f83530351 0x3d963518c3e9ec7 0x259a7b3c1d30455 0x1bbc4b54f698dde) (w 0x3da67b4867d1ed7 0x3db6188832911e5 0x3dbe326828b0ca5 0xb8a7b8c55911e1)))) (q (q (q (w 0x1bcc4ea4f73868e 0x3dde37589529eeb 0x25ca7bcc35d1109 0x171c4ef4f7b876a) (w 0x3dfe05280389efb 0x3b8e4d88ee31345 0x22266c38c2b1111 0x25227bacf7512d9)) (q (w 0x1d740e84f7b9ef6 0x1b640ff83068ebb 0x886110840e9f03 0x3c7c4cb855911f5) (w 0x31a44b94ee39dc6 0x270a634c8fb122e 0x3e0401d4f1f8de6 0x3e0636c830715f6))) (q (q (w 0x3e0e15e833505bd 0x260a64bcc9712fd 0x70a7c2c9410646 0xefc4ad4f879c5a) (w 0x259c1dc897a9f13 0x328e651896e9f17 0x11ca7c6c0ad0071 0x3e4629f8f8f89d2)) (q (w 0x2a527c9c0ef1b51 0x11cc2a14a9583d6 0xb7c1a880d69f2b 0x3bd44cb4f9785ca) (w 0x258252eca5d130e 0x3bd64b2895f0a8e 0x25847ccc55711e9 0x1b6c0db88849f37))))) (q (q (q (q (w 0x3c0e15e83391e06 0x247c4bd88811271 0x272c62a89209f3b 0x24a27cfc97d12a6) (w 0x18227d0c90d1786 0x31544ac4fa38cfa 0x27444ed89271306 0x81417f4fa592de)) (q (w 0x3ea633e8d509f4f 0x25a260cc0891831 0x3dbc3584fab8cee 0x3b9c00746b18c9a) (w 0x3eb633a8b969dcf 0x3ebe15f83911d95 0x25527d8c24b06f9 0x1fc7864e0d9c1a))) (q (q (w 0x25627d9c0810106 0x22ac49389410036 0xb2c7d94fb591d6 0x3b9c100800e9f6f) (w 0x187a773c2cb0bd6 0x1b6a7dcc4e909da 0x4d41be4fbb859a 0x254c1df897c9f7b)) (q (w 0x28f651e806e9f7f 0x2ffa7d8c2cb1f61 0x13b43674bff8596 0xc6c4894fc189be) (w 0x262a4f5c9eb062e 0x26027e1c55d0ac2 0x245a7e2c957077e 0x187a7e3c931039a)))) (q (q (q (w 0x33b27e4c2870516 0x26127e5c6590cee 0x10523bbcfc30eee 0x9fc2084fc38556) (w 0x15344834fcd86ea 0x29727e7c9a1135e 0x16e40084fd18c66 0x13b43574fd38b6a)) (q (w 0x17142e480109fab 0x3f662c589de9faf 0x15dc7b78fd31fae 0x255a7e9cf3b0852) (w 0xaf47924fdb8036 0x29561cf8a549fbb 0x3f627efcfd71dda 0x3f7c79d4fe18b0e))) (q (q (w 0x171c78b857910aa 0x25c27e9cfd31fc2 0x24544c68947152a 0x153c4ca4fdf92ba) (w 0x18b42c584509fc3 0x3bb27f1cfd3098e 0x11443138f371826 0x162c79d8c190852)) (q (w 0x3f4c26388550b0e 0x34144984c139fc6 0x3cde48b899f12e6 0x10a43258c5d1d71) (w 0xe7c79d8015002e 0x355c42a858b0df6 0x15d42638f171826 0xe541bc464b9fa6)))))) (q (q (q (q (q (w 0x28845268a949827 0x275c4c1895912de 0x1142510c9d1124e 0x21526abc58b098e) (w 0x1ac47768fe594aa 0x189c2a08cf11b52 0x17242c58d570902 0x3f8c32585c70b8a)) (q (w 0x15dc2ba84c71e2e 0x1142240cfd30af2 0x189c22845758c5a 0xf401c85428c97) (w 0x263c2b389c29aaf 0x245c0f589489fa7 0xe6415f8f969fc7 0x266c27b89848733))) (q (q (w 0x1b642be8d109fcf 0x3fae60e8ca29fd3 0x142a792c0071e49 0x3bb27f6c08702e6) (w 0x3fbe09c80870d62 0x239c4e78fdb1249 0x36b44ef4fdb914e 0x161c2c887471e8a)) (q (w 0x131c227851f0902 0x3fba3a3c58b16c6 0x164400a8cf11e8a 0x147c2ba8b630b06) (w 0x12042c584c7089e 0x120478b87090e8e 0x4409a85828903 0x162c32545758a3e)))) (q (q (q (w 0x192e26384810e8e 0x1d1e18681eb1561 0x27ec1bd8289049d 0x2ac6250801093f7) (w 0x3f0a78bc3db0019 0x1a3c6a74fc38796 0x32b60068cac9a9f 0x10d2722c3491c89)) (q (w 0x13ac3584fef88be 0x1ac625384350c9a 0x3a685c2cd1a15 0xb2c1be8293026a) (w 0xf741ed800e9fe3 0xdbc25085829fe7 0x3fde2e58a029feb 0xdd27e2cfc513b9))) (q (q (w 0x250a1c9c39304c6 0x23c27fcc9110636 0x25227fdc3270662 0x251a7fec9310622) (w 0x27ba7ffc92f0622 0x33417345138a26 0x4006075803893df 0x27be18489ef1865)) (q (w 0x400e4b9854b12e9 0x23ba802c6ef12bd 0x270a803c32d065e 0x15b44c250098aba) (w 0xf273dce7b11f6 0xb5a805c0f708be 0x19843fb87370182 0x94442a4661864e))))) (q (q (q (q (w 0x162c25a899f0cc2 0x203456c8add0bf2 0x31dc0e683270dbe 0x237c42d893b1242) (w 0x3a92330c6b30dd6 0x134c20f47f78346 0x134e06e8542883f 0x40225dfc25f177d)) (q (w 0x1202752c99f0b0e 0x3a92240c4371796 0x198633086eb0cda 0x2f2e01a80330c0d) (w 0x2402752c24300dd 0x33f2806c94f1952 0x403e2ae8cfd8dde 0x25ca808c55d11ad))) (q (q (w 0x1bbc488501390c2 0xdd40988ea4a02b 0x4044465501786ee 0x405c3fe8eb6a023) (w 0x405e47689649d6f 0x1fe280cc4cf0c01 0x7242fc838b096a 0x203456c8add05a6)) (q (w 0x404c63b832d1ab6 0x211c08589311f8e 0x18f4359900f1196 0x3465750138b0e) (w 0x404c7a08916995f 0x1012330c6610b0e 0x22ba7a0c08f0122 0x7410c50138ad6)))) (q (q (q (w 0x19862c58660a037 0x3fbe2f684a71fdd 0x2b362f782cb1599 0x129434683710ca1) (w 0xdc61ee83db195a 0xb5a80ec0070df5 0x1e2c80fcadd0a4e 0x3f147ed81eb16c2)) (q (w 0x26044d189cf12ae 0x3f164928cd7039a 0xf7436a82751959 0xb1475b837107b6) (w 0x407449f835f1f8a 0x21521b8c6610b1e 0x1294346858d0486 0x3adc0c183db195a))) (q (q (w 0x24fc1b88fc5058a 0x19842c7835f203a 0x162c43086611e9e 0x21541588eac86e3) (w 0x19841b88ec89d5b 0xdc43318ec886e3 0x15ec7a143718cc2 0x353c2ba46618daa)) (q (w 0x9d62f684a704ea 0x353e6ab80ed0a7d 0xd4c75bc1a30831 0x74c12082709f8b) (w 0x407622089729fb7 0x90c6858fdb1035 0x3bfe6918efe9037 0x1dda6b6c2c71ad9))))))) (q (q (q (q (q (q (w 0xdc431885870b16 0x9d41cf881aa043 0xdea13ac2af0cc6 0xe7c1218f430dae) (w 0x408e42a85770af2 0x40847a7827510a9 0x198c811427586e2 0x9d681082751e9e)) (q (w 0x3eea1b8c6eb131d 0x408476450239746 0x764115427584ea 0x4c06b5021868e) (w 0x1c5c3478c3ea04b 0x236600888d88e2f 0xdda11dc23b06e9 0x60c6434c3f8512))) (q (q (w 0x17e45498d82990f 0x40a6165837aa04f 0x26540e68631124d 0x203456e856105a6) (w 0x40ae4a08f850dbe 0x2772816c55d1391 0x2724515902f99a2 0x40aa818c58704ea)) (q (w 0x25bc4c189410702 0x305c4e4502b934a 0xe7c2c4502fa05e 0x40be13a902f2062) (w 0x162c2c780072055 0x9d4818902f13ba 0x40ae2ae89dc84eb 0x9d2817c5611329)))) (q (q (q (w 0x2fe4795427590c2 0x5540ab82e0a063 0x40ce12581c282af 0x2c6281ac31105d9) (w 0x3a9c7654b198a32 0x11247954ea79d2a 0x2692753ce951d4e 0x381c2c44f2b8a96)) (q (w 0x26842b28906a06f 0x40ee286848aa073 0x21540ec839b1dd9 0x37b431b834d0b1e) (w 0x15ac482439b84ea 0x37b41cd86eb19fa 0x67c511439b8b0e 0x3cd281ec34d019a))) (q (q (w 0x162c42a859103b2 0x3b2279ac347074e 0x257a1cdc39b1bda 0x1bbc81fc9650aba) (w 0x410e2c88a34a083 0x161c821839f2081 0x2b92820c58b10aa 0x13c4572c67d0902)) (q (w 0x2b645ed8a390d7a 0x411633e880d1026 0x411e498854b1265 0x411e8238a972005) (w 0x1b7c8238ce713c5 0x18dc022839b208a 0x26724f1c2750c6a 0x99c11550478aba))))) (q (q (q (q (w 0x1644421504984d6 0x410c7008f4ea097 0x15744bc4e01a082 0x411454b504192e6) (w 0x32de2c58cb72082 0x161c37d8657008a 0x18d41cd8e011dbe 0x380476382750c6e)) (q (w 0x140c6188968a087 0x2b6451c8ae50dde 0x24ec54b880d1026 0x16144f1865912fa) (w 0xe6c7008edf008a 0x9d431a90430c6e 0x25a24f1ce011d8e 0x163c65b8c310cb2))) (q (q (w 0x38040228edf0dde 0x410c31b86350736 0x3804763827513c6 0x26824f1ce011d92) (w 0x27142c58cb78aba 0x163c4324e018b0e 0x380613a8e00a087 0x160c6d681370105)) (q (w 0x114c6d2850d09be 0x2b6451c8af915ca 0x2b9628c880d1026 0x40346d6c1971dfd) (w 0x3b418881211bf6 0x40c2ae881d126e 0x37ee28c8353008a 0x2ecc0798dad1951)))) (q (q (q (w 0x2b9436f8dfb1ffa 0x1141cd85191fde 0x18dc31a89e30b0e 0x192c4ef8e0104ea) (w 0x164433582ad1fb6 0x161c2c5858f10aa 0x410c13a863713c6 0x1bac4e1439b93c6)) (q (w 0x162c2ae87f095cb 0xe6e1cd858715ca 0x161c4e0858b208d 0x206c7a7439b8736) (w 0x163c42a8865055a 0x278c32585191fde 0x9d431a839b0c6e 0x17b43584bb3a096))) (q (q (w 0x215415686611036 0x192c377896d072e 0x277a330c2750c6e 0xd4c0228123019e) (w 0x9d431b86350b0e 0x2ecc3308843033a 0x82a13ac9e30736 0x104231ac2870372)) (q (w 0x3b22330c855055a 0x3b6a13ac39b04ea 0x162c7a282750dde 0x24dc2b588f08737) (w 0x1434270864c8d63 0x1bac482481b9b4a 0x15ac2b2899a93c7 0x278c2b287f09767)))))) (q (q (q (q (q (w 0x23ec2ae890093c7 0x19ac4f14dad9766 0x1b7a4f1c58b10aa 0x278c1cd4dfb865e) (w 0x842fa427584ea 0x412c1cd49e38bee 0x64a13ac2751d92 0x15944d2439b82ca)) (q (w 0x2f40104e019216 0x27742c58cd08043 0x9d613a85871392 0x2092764c0ed0071) (w 0xf8c7728011001a 0x3bfe2e387049db7 0x2aba7a7c353082d 0x36ac29f4aaf8b8e))) (q (q (w 0x277c79c85190b8e 0x410e1f28706a01b 0x1ea67a380110f51 0x447328b0b0ff5) (w 0x1a643e7800f001a 0x162c8064b0b8ce6 0x9d62c382751e8f 0x1632806ca9512ad)) (q (w 0x24e2822c2890aee 0x2522823c90d03d6 0xfa2826cfe305d6 0x29345be504f82ea) (w 0x273a829ca9520a3 0x3724771500da01a 0x4156156840e9b93 0x1c3a82bc17b0e1d)))) (q (q (q (w 0xd1c78d50598d5a 0x3a5e74b853e9e37 0x416e0ba817f0241 0x14fc5348dff1b51) (w 0x1c241488519155e 0x24446a18942955f 0x21c04286ac9a87 0x139c21a80829bff)) (q (w 0x319c4be505d89d6 0x3e0a633c9d31242 0x157c479505f83b2 0x418e01c853ea0c3) (w 0x24444ad829f1a85 0x160a6a1c96712d6 0x21c00a84a10272 0x12861f2870e8273))) (q (q (w 0x26ba782c0871e09 0x417a832c9ab0cea 0x2a544915067875a 0x2734834c97f12aa) (w 0x41b627384aaa0d7 0x17d42fb802105a9 0x860608020a0df 0x21542bd866b1ead)) (q (w 0x3d5e18c82ee8af7 0x24fa6fecdfd0b05 0x35246fe5071861a 0xf1c4af50738a7a) (w 0x254c829897c878f 0x2ee2829c9691242 0x17b47bf50758702 0xaf478186db18f2))))) (q (q (q (q (w 0x14fa781c339182a 0x3d42839c51920e6 0x2ee27a8c2bd1cda 0x24644ba8933063e) (w 0x41e65688a94a0ef 0x2f0a83dc54712c9 0x26523f5cb970fd6 0x221283ec9a50882)) (q (w 0x18cc839507f9efe 0x3bde0078ef6a103 0x420e342867513ad 0x1c243828f051b2d) (w 0x3d860438f60a10b 0x276a843c5491321 0x156c4ae50899ed6 0x36a40068ed0a117))) (q (q (w 0x21ae4358b60a11b 0x38fa847c0a901ad 0x3aac42a5091853e 0x30742d58bbca127) (w 0x25d44a28913192e 0x1bbc4ac4bbd9306 0x28e457b8ec4983b 0x30740f58a950f1e)) (q (w 0x42563778926992f 0x25e25decbbd192e 0x272448e894f1f52 0x256a5decbbd192f) (w 0x25bc48889431f52 0x340c2fb4bbd977a 0x275c32c8b97212f 0x426e32c8b96a133)))) (q (q (q (w 0xb7a84ecded1dd9 0x2c741368e07211e 0xd2c2c883a710aa 0x163c2554e079626) (w 0x423e84082748957 0x297279acb1d1e69 0x2972847c633211e 0x18b4844509f8b0e)) (q (w 0x2582850c275213e 0x3ca4476907ba0f6 0x428e47689669e53 0xb1c5f885ef0955) (w 0x14f421584e3007a 0x146429f80f71bfa 0x42942c38f28a14b 0x2c8c7764f29a13a))) (q (q (w 0x9d47e88f28a14b 0x10641e981a6a14f 0xd0c43282ad0cc2 0x69e42a85910b1e) (w 0x3ca43199073214d 0x2ef2794c58704ea 0x42848518eed1646 0x427413a909f0c5a)) (q (w 0x2ef613a8fd11e52 0x2c8c3da4fd1a0e6 0x3ea484447b59626 0x24444a1895b2146) (w 0x1ed4799909f91da 0x37f429e842b09c6 0x42747e8862d0a7e 0x2ef428c82751e52))))))))) (q (q (q (q (q (q (q (q (w 0x26847068ece8f6b 0x2ef484087b49c1b 0x31e23dac58704ea 0x9b437d4bbd81ee) (w 0x163c42a80071e53 0x420619c8d7c9fa3 0x3f4458e8e07210a 0x9d43da90931bda)) (q (w 0x3cd47c19084a13b 0x163c7e88007213a 0x1ed413a90931bda 0x1f341848bb89e6b) (w 0x209436c8c790ff6 0x3b5c3d48da9001a 0x1ea66e683e71d16 0x54290906d0b05))) (q (q (w 0x36478c86e48f9b 0x36c40ba817b0f9a 0x16441bf87a907d2 0x280c02586fb0b1e) (w 0x18b458b88610d8a 0x1ed438287090522 0x4e2362cf3504ea 0x11c2458b4f0a3e)) (q (w 0x365c27086e506ae 0x1c145aa85911646 0x18e43da82750e12 0x3b3c4d041398d8a) (w 0x246468289ac8f53 0x25a23e6c93312ea 0x2444495895b1a0a 0x31745578eb89b9b)))) (q (q (q (w 0x3a2e3da82750e0a 0x24f44bf8c7b20d1 0x31ee491896b139a 0x73410a8a2d1785) (w 0x28b64a2891303d6 0xa7c767c1cd1c7d 0x3e0e2a389189e33 0x3c6448b9069923a)) (q (w 0x2b847ce4a2d945a 0x2d7463d8a2d1da6 0x36d4848895a945b 0x2d7401f8a2d1222) (w 0x11d479d837f0916 0x164478a850d146a 0x42141d986730b1e 0x2abc63d87091e0a))) (q (q (w 0x4e474587050c72 0x1b941848f350d8a 0x272a09cc2750f6a 0x423c09c46c58de6) (w 0x4e62c5858704ea 0x1b9a3dacae51391 0x53c06b4a2d86b2 0x153447b40d7814e)) (q (w 0x41e47184aaf92ea 0x2d7618a8b8095cb 0x19c43294b8195a2 0xc3c52346719ede) (w 0x2c344cb4a47817e 0x263c5dc8920961b 0x3a2e09c86e09773 0x23ec6638ad11671))))) (q (q (q (q (w 0x266c4cb89731262 0x1ebc2844b399292 0x282c37d82670da6 0x1ebe2c7859110aa) (w 0x33b2769c58715aa 0x157c4834ced8cb2 0x250463e8982920f 0x36cc8264f159216)) (q (w 0x272279ac9731262 0x1ea27cec9b30a8e 0x25c23d4c97f0772 0x41364bc897d19da) (w 0x402e29f900b0a79 0x25cc47d8b5d1291 0x33b44c6506d932e 0x270483cc9cd1396))) (q (q (w 0x1ea44b55085933a 0x27042a389aa8f53 0x1bcc4cf508f933a 0x42760f78602a123) (w 0x27fa850ce8b13bd 0xa430150a38cfe 0xf9415c46038d02 0x101a15ccd6d03ea)) (q (w 0x363a853c08f0122 0x9bc6124d8f86a6 0x109621284ba984b 0x53225dc5371161) (w 0x2246f3414d82e2 0x22c62de8eb08a6f 0x27b26f3c3331de5 0x12c420f49ed85a2)))) (q (q (q (w 0x12c61af8fea883f 0x3a4256bc5ef15ad 0x14446ed4e918b7a 0x2e3e2f58b8e9bb7) (w 0x420a758c51f1fdd 0xab48104ef38bfe 0x3a9e2888ea69fd7 0x40c238bc0690e2d)) (q (w 0x81456d4fef8db2 0x29c61ef8a7095b7 0x39026fbc0171bed 0x17a47974e41866e) (w 0x27be4f78c429e5f 0x3812684c2bf1a11 0x1b47094e0580d2 0x1be637c8e4a9c27))) (q (q (w 0x2d220ddc5eb0375 0x144477e4b498d4e 0x27ee15f89fa9c97 0x3eda77ec3cb1f99) (w 0x30943304fb78dae 0xcce1998f508cc3 0x1eba5dec2c91779 0x377c09e47af8b0e)) (q (w 0x21ae185886a827b 0x195476c84bf1bd1 0x2ba430f8d870512 0x170438381831bbf) (w 0x1a6c38285b70bce 0x3f367558a409ea3 0x2bbc38285d11bbd 0x1a6c77f85e71a66)))))) (q (q (q (q (q (w 0x37961648de49bbf 0x3a72779c6b31de5 0x11b47974e9d869a 0xe961d28e049dff) (w 0x2d2237cc6f91421 0x17247884b4987ca 0x3c461668fb69c0b 0x309a5dec0131779)) (q (w 0x4c09e4c27865a 0x3c9615e8f24827b 0x3d8a0d3c587034d 0x197c68d4f2f808a) (w 0x3d8e2c390a09a37 0x2ce2262c4c50a19 0x18bc5164b399ef6 0x1bcc2c6899e9f6f))) (q (q (w 0x2c2c2bb885504c2 0x1e0c32b8a390df6 0x3edc48b888116ca 0x172c4b98eb915aa) (w 0x2c2a810cf270b9a 0x99c3c186cf1472 0x282c48a86fb1102 0x164442a85490a12)) (q (w 0x1bcc8294b0b8b1e 0x3a3422a83e5208a 0x2c2c41089710d32 0x2c2e81085cb0b9a) (w 0x40c64c3838120ed 0x2b547db8b0b12ea 0x3d8c81082d11d72 0x23b43178ed29617)))) (q (q (q (w 0x2c2e77a82d11616 0x245c6348ae11101 0x1b92570c9730702 0x2ce45708c698686) (w 0x245a59cc99b05a2 0x31745f78f7b19aa 0x19645064ed392e6 0x3c4124a0d8cea)) (q (w 0x2ce47698a5c9f6f 0x2fbc8434b399342 0x2972769c2d118f6 0x1a8c7cf502197de) (w 0x2d941d986590e0e 0xe0440f890f19aa 0x31542a3891c99ab 0xe04769902119aa))) (q (q (w 0x4400787fa99ab 0x317466a4ed3801a 0x3e7e2a3897899ab 0x19d46764cd599aa) (w 0x31548108918a0a7 0x31744a54c558702 0x33544d7897518aa 0x2ce42e585cd1d72)) (q (w 0x3e7262acf631616 0x2c2c59c8c550dde 0x22045558a949617 0x2c2e5858ef49557) (w 0x2ce600680111f6d 0x26ca62ac3d71d19 0xd5c69f4cd58dde 0x1c1c35190909a7f))))) (q (q (q (q (w 0x3e764af8b3907ae 0x10527dbc54d0fa1 0xf5c3838285184a 0x3edc73250219626) (w 0x172c2c88c2f2042 0xf5c6cc4c2f8b9a 0x3e746298c2e9b33 0x2c2c85285cb0b9a)) (q (w 0x2c2e2c3908f1ec6 0x277a617c54912b9 0xd047444f9d9616 0x3e742db8f0a9f6f) (w 0x38c22dbcb0b1ec6 0xd3c3c689170f4a 0x2c6c37188fb20da 0x2832371cf7b12e6))) (q (q (w 0x265c4c28fe708aa 0x1fac3198916941b 0x1b8e4b989490dc6 0x1b8c1f2883d19f5) (w 0x267c33a8659141a 0x2ce484989a11bda 0x266c74585cb0b9a 0x1b8e2db89311e4e)) (q (w 0x3a3434c90451b9d 0x172c2e690931172 0x424c653483d9d16 0x37b478f483d907a) (w 0x2462506c547126e 0x19644c387eb158e 0x37b44d6867520a6 0x26a44ba89af1296)))) (q (q (q (w 0x373a506ca0d1266 0x173450688b91b3e 0x3f446be4b0b8b96 0x2c2c6348339163a) (w 0x20f641e8e8b141a 0x20f465085470dc5 0x20f466a85b70dc6 0x1faa371c5b70dc6)) (q (w 0x1b8c77a483d8cb2 0x24e46f686c48dc7 0x1b162db86e312ce 0x22e438386a31b9d) (w 0x24ac2e585cd1b8e 0x381c4958ca71d16 0x16de4ef85b70d8a 0x8cc11782810415))) (q (q (w 0x1b1656a8ed28467 0xb141808da1060d 0x30c450586fa8dc7 0x16dc506c58f0b22) (w 0xf8476d4b0b8dba 0x18cc5168eb898d3 0x32862538654945b 0x3cda653cf9f12e9)) (q (w 0x2fec33a8985145a 0x2fee5dd8997133e 0x200435e8a2d1fcd 0x267c33a8bfb1e6e) (w 0x1afa5fdc99d1342 0x151c5fd4cd58532 0x261c51687cc99f7 0x26bc4d6905320ca))))))) (q (q (q (q (q (q (w 0xda45fd8cfb1356 0x3d1482586571616 0x24da3e6c6dd0b6e 0x28b649989310a8e) (w 0x3532585c6eb1359 0x245c18f89491fc6 0x17341f1870897f7 0x35f616282fe99f7)) (q (w 0x36861dd82990809 0x30da6e7cd11049d 0x15fc1bc4e078712 0x141628286d29db7) (w 0x2efc0ed826b1a15 0x3c7e6f687cc9deb 0x1b40348bbf0731 0xe6615f89fb06f6))) (q (q (w 0x27124fdc6850e01 0x3e5a64bc9c1192e 0x21547e882631a16 0xafc1ce86fb07da) (w 0x3cde2a383689e4f 0x3c7c36e8f270b6d 0x1f363e690930f9a 0x151c75e4f1f9646)) (q (w 0x1ed678f87b51e3e 0x163c78fce490df1 0x1ed4793c3cf072e 0x1ed63e686dd0b6e) (w 0x3d8e20c83cd1065 0x26cc3e68b231615 0x16dc3e68f270f6a 0x3b6c7a145b78dba)))) (q (q (q (w 0x1f3657483028f6b 0x31e276dd04b1e89 0xd1463585c51fe6 0x32a61628ca901e6) (w 0x2cca7bdc4c908a1 0x9ac0ef4b3381e6 0x10ac67b85829f3b 0x3e7e28c853d0a7e)) (q (w 0x27ee4fd86eb1f7d 0x36a7f3d061129d 0x414c4eb502182b6 0x27444e489db132a) (w 0x254c32c8954a08b 0x418618582eca097 0x4182826d04d12fd 0x414c4a350658766))) (q (q (w 0x254c4a8894f12aa 0x28e43008ec6a0db 0xbc2763c6850f1e 0x3747639061208e) (w 0xefc29e853f08a6 0x180439090609d8f 0x1e345dd90791f42 0x3b1c2d189fb104e)) (q (w 0xd44826906d077e 0x411437386850612 0x243a390cc970c72 0x254c4a289551a0a) (w 0x3b1c78350479252 0x3412763c685208e 0x276c49389d71de6 0x41364a089d11306))))) (q (q (q (q (w 0x41b618483511d8e 0x41de18583131219 0x1a1476390471e0e 0x41e61ce8c029d8f) (w 0x41b483c8ec72099 0x3b1e29e845f14de 0x1bac4e58d511241 0x3c1e7838685208e)) (q (w 0x15e41cc504786a2 0x411c783839d20f2 0x20f21cccca90a32 0x256449389d71de6) (w 0xe644e8898313b6 0x325465487211d8e 0x3af476d85b70a32 0x156c4c743999db6))) (q (q (w 0x3812390c6eb1386 0x20f62e285c9001e 0x18cc75e87212089 0x1c8676d83430dce) (w 0xaea654c6390dc1 0x3fcc7f8837504ce 0x6f40e08ca908c6 0xb145b9842f14de)) (q (w 0x24120e0c51900f2 0x1bac4e1898f0ad2 0x123c2148d928577 0x29440de83069c0b) (w 0x122c2648cf094a3 0x1e415d8f45098a 0x16dc2e280470a32 0x25040e29080898b)))) (q (q (q (w 0x275c7798d052132 0x27444c189db124e 0xf6c528853b098a 0x1e439081c1107a) (w 0xb642db8519058a 0x36e20e0c3991db6 0x33dc07d8583010e 0xb6628c853f1f3e)) (q (w 0x22a457c89071389 0x267457c89a0898b 0x27ec4138bbb098a 0x3ec2a084531e62) (w 0x70416c85a30b92 0x3b6c2db85190732 0x13bc2c7809a8383 0xe6682289a48137))) (q (q (w 0x16dc28c90230381 0x36e42c141c19db6 0x36e0ae80da898b 0xa446a48d170ca9) (w 0x3cc7db85410512 0x22a6377908a8e43 0x240c49c8c7d12cd 0x22a467e49079f16)) (q (w 0x1c8479888a9a00a 0x3a2c2e28519107a 0x202390c5b70382 0xfbc14482911942) (w 0xc1436b82c70592 0x15a447a43058606 0x23b44fdc96512ba 0x1c8478186391a6e)))))) (q (q (q (q (q (w 0x1c860e085b70a32 0x2ef422f81ff0075 0x3cc1a28541060a 0x23b46f843058a32) (w 0x38ec18285191e06 0x70474585c9107a 0x257a528c5b70e42 0x1ea4528893115c2)) (q (w 0x3c0c2e4883d060a 0x1c8471d85191d16 0x3c0c80b81c10b6e 0x14643908e3b0382) (w 0x38ec7818f330b6e 0x16dc0e085190e42 0x1b9a182c1c11dda 0x22a477547218c72))) (q (q (w 0x22a62ad89948f53 0x25ea3d4c1c10f51 0x3d743804907920e 0x257a528cf690dde) (w 0x25cc47d8931198e 0xe045b34ae1878e 0x266c4bc8901126e 0x3c544e44b6792ca)) (q (w 0x31f64b78ca3134a 0x3f9c1768c5f1f11 0x2be4229854101ba 0x2d9c58f8ae1120e) (w 0x1e043c68bbb0e4a 0x31f452888271052 0x18cc5638bef1c1a 0x168c2db85190f52)))) (q (q (q (w 0x1ea618281c11d16 0xf1e4ce83c71e69 0xf1c22088ed1e91 0x209c3c68fdf00c2) (w 0x168c31c8b1b14a2 0x1ea418281c11d16 0x3ccc1a88720878f 0xf1e3d481c1078e)) (q (w 0x256c4888d511285 0x15042438120920f 0x317c20280dd030e 0x25444b38313053e) (w 0x121e4bd8f8b123e 0x2b8633e86ef120d 0x209c3c68519090e 0x121e52888290e4a))) (q (q (w 0x121c58dd06b12d5 0x1e3484f83510dce 0x3a2c2d18a51104e 0x16dc3d483050382) (w 0x3d6c7264487878e 0x8447588453038a 0x2ae451c84810c0e 0x1b9c3c5878f15b2)) (q (w 0xa7c0f5837f182a 0x28841a88a950626 0x276c4ac89271f4a 0x25bc79989d11306) (w 0x16dc28c83c7090e 0xf1e3d483050382 0x3e2c48f8e311205 0x1432240c9c112f6))))) (q (q (q (q (w 0x121e248848f0982 0x1c9458d8ae10901 0x294441388290f1a 0xf1c0e08e8b0b46) (w 0x242a240c7a9060a 0x276c4ac892715ca 0x25bc65189d11306 0x1ea41e38c970902)) (q (w 0x23ea0e0c1c1060a 0x23e2182c55b0ad2 0xc1618289850abe 0x28c21e3c2cb1985) (w 0x702240ca6f01f6 0x30fc1bd47a9941a 0x36a436b83069053 0x1c5c32983ef15f6))) (q (q (w 0x1bec42a857704c2 0x17242e281c10cc6 0x1c5e2db87a91d16 0x1c5e38b87a91dd9) (w 0x3ccc476890712cd 0x1bec13386cf0ce6 0x1ebc2848a0b0c5e 0x2b542c7859110aa)) (q (w 0x3a2c2e281c10e2e 0x70484985b70f52 0x253c54a891c8383 0x8c2284c96512f2) (w 0x1f34635471783f2 0x69a3d4c0f3068a 0xcfc1e482c518d6 0xf2437c85b70382)))) (q (q (q (w 0xab47b141a78382 0xe5c62988550cc2 0x2f1a19fc3551626 0xcfc0e04661861e) (w 0x42143c88370867f 0x195c59183990d0a 0x3af40e088611626 0x39ca1b8c1c11646)) (q (w 0x17147eb800f004e 0xf2c1b884530a8a 0x1464591902301f6 0x314c19f86f9079a) (w 0x9e0d385b70382 0x9c2408f2d05b1 0x314c81183cd0796 0x16dc28c8b230df2))) (q (q (w 0x9e19f81a70382 0x216c44f88df0e79 0x3bb459181c0834f 0x29a45b94027804e) (w 0x171c382870919f6 0x16dc01385c71d16 0x7061e78708804f 0x24ea16cca471215)) (q (w 0xcfe375899f1772 0x33721b8cc951951 0x9a1ccc3570346 0xb644a044818b0e) (w 0x20a216cc9b312b2 0x9fc1ba45b7a042 0x1864275861a8d0b 0x3fa403c8ce28e7b)))))))) (q (q (q (q (q (q (q (w 0x1e462c788551862 0x1ebe27384e30c2d 0x1f3630d8d8b0c2d 0x1aba1b9c84306e5) (w 0x10ac2bf861714aa 0x3f2c3fd485b90aa 0x206400c881d104a 0x20662f585e919ea)) (q (w 0x25ca481c343146d 0x90c3da4907955e 0x30c442a85911086 0x7ec2ba47b58b1e) (w 0x3c44230885b0c36 0x21547f486db0f6a 0x15d652e84810c52 0x2f4c01e80370919))) (q (q (w 0x179c2c78f3b0a1a 0x29742ba85e90bd6 0x3ef22bac4810c52 0x216e30f88890372) (w 0x8040dc8fbd1c35 0x1abc698491f8c32 0x189c2308df692f7 0x1e436d8f1114ba)) (q (w 0x120442a87b51fd2 0xf424445758aea 0x3cec2868bd31032 0x17a42f585e70b1e) (w 0x1aba2bac4810aea 0x288630d8617051e 0x2654518c5631215 0x2ac404d4a37934a)))) (q (q (q (w 0xb34788905d08d6 0x11447f486db0596 0x224043858f10aa 0x26e2ba84810f6a) (w 0x2484228c29f10d5 0x24ec4be89d31f7e 0x3ad455f8eb890d7 0x6a47f489030b06)) (q (w 0x1ebc2c888550f22 0x21c04d86270e7a 0x26e24085750112 0x20c09b8d1110a9) (w 0x26c36b85e90bd6 0x14f204dc4810aea 0x15d636d82cb1d02 0x1cf62f485eb20c5))) (q (q (w 0x14643da8bd30ae9 0x2f4c39e45758b1e 0x163c28c85750bce 0x15d4237853c8aeb) (w 0x26e240809b0a32 0x26c2bacab50df1 0xf430d409b8902 0x283404d473d8076)) (q (w 0xdcc2158a208137 0x1b6c1b785910b06 0x3eea3c8c73d0a3e 0x1fc3ed47af8a42) (w 0xdb459183731c06 0xa44146861e86e7 0xdcc7d9842b12f6 0x1e41b785830b22))))) (q (q (q (q (w 0xdbe3d787910db6 0xdbc28f8edb1f65 0x21ac4a9436f8f5e 0x114449343738dd6) (w 0x276c4c1894112b2 0xdec1bf839d06e6 0xecc0f081f70372 0xb2c52f857b1fe6)) (q (w 0xdce240809b06de 0xdca228c2910d5d 0x186457483cd026a 0xb2c52f857b08a2) (w 0xdce04d848106de 0x241c600833f05b1 0xe841ce80d9023a 0x6e41bd8ebd06fe))) (q (q (w 0xf3409a817f02ea 0x12c23888890c3e 0x11441b986290c4e 0x3fcc52f8bf10af6) (w 0x1ebc1b780170596 0xb6604d83b30902 0xdc01e848d1031 0x163c5a7850d17a6)) (q (w 0xb642f385eb0bd2 0x163c5e9433f8902 0x189c16c85e71032 0x186216cc481067e) (w 0xcfe3e68ae914d2 0x1ebc36d8ff50105 0xdbe04d82d91de2 0x30c411fc23f06f5)))) (q (q (q (w 0xdce165858f10aa 0xdca2bdc62714b9 0xdbc16586db0afa 0x187417b86e686df) (w 0x28441f88e6f0af6 0x26c6188d0b100a 0x12f42f38089010e 0x4dc2c184e309ce)) (q (w 0x12042f585e90106 0x283416c836f0daa 0x90c333864e8137 0x26e2c3809a85b3) (w 0x3bc42c082031a69 0xbde04480870db2 0xbdc36d80791aed 0x13a427686170c52))) (q (q (w 0x26c24080891f72 0xdbe6e7837c85ef 0xa4431384711855 0x3c122837d067e) (w 0x3bfc2bc8fe4848b 0x3ecc78685870bae 0x3b6c240809b0f5e 0x28842308a5c8afb)) (q (w 0x16e424087af00fe 0x26c17b857d0b92 0x17240c187b50af6 0xbdc04d857d0b72) (w 0x34bc42d457d8902 0x60c7d886af123e 0x2fc42c08245010a 0x15f400b82cb14be)))))) (q (q (q (q (q (w 0x26c24082f70f5e 0x13a42768616848b 0x916506824485ef 0xdcc2748d3105ed) (w 0xf2c2bc8f0d1faa 0x26c24085750792 0xdce1228b23048a 0x93a2bccbbf06f5)) (q (w 0x3f844e4457d84ba 0x60c2ba84808b03 0x91604d8373048a 0x21403f82cd06dd) (w 0x916506824486e7 0x3cc22dcc3f106dd 0x1b542a080ed0576 0x91440c860d0bce))) (q (q (w 0x16e460c84810c4e 0x179c2f586d70136 0x9142c38819026e 0xaee24086e10c4e) (w 0x1b842c3857b0901 0x171478b8de48af7 0x161c40c82bb0af6 0x26c37086270c1e)) (q (w 0x209215dc481048a 0x17ac2f488511842 0x2d459085b68af7 0x15ec09b8ef5001a) (w 0x189c025839901fe 0x16d45428ab50dc2 0x1b5c36a809b0b66 0xaec24082450bd6)))) (q (q (q (w 0xe5c4028d0a81ff 0x26c60c8a9f1626 0x9142f385eb0bd2 0x15ee24080ff0576) (w 0x206400683cb0ae9 0x1b84313857b0b8a 0xaec24082450136 0x45402340ff81fe)) (q (w 0x119c70285410dce 0x283407f41158daa 0x4d40c1837281ff 0x17a42f585e701fe) (w 0x26e240809b048a 0x3fe352846b0c2d 0x3fc19f8de10021 0x130c28642458e7a))) (q (q (w 0x1fec5a7848d0577 0x20c30e867319da 0xf401d8037104a 0x17a467a8019103a) (w 0x161c04d8481048a 0x11bc59e8a5c8077 0x17ac04d86a50c2e 0x161c01d800f0902)) (q (w 0x9161f08de08077 0x26c1228aed0019 0x2bb4240446b8902 0x33b440445758136) (w 0x3b4c00c86730d36 0x4446c8d871672 0x120404d82450aea 0x1c122bac58708d6))))) (q (q (q (q (w 0x189c04d85750c16 0x55c0d445758902 0x1b6c28c8a5c82af 0x189c2ba85eb0596) (w 0x1204122846b0076 0x301a01dc5870136 0x11ae353808108c2 0x1cf401e80371c09)) (q (w 0x172c240846b0022 0x33d2235c09b0076 0x6439e867319da 0x236459c8e1b1da6) (w 0xf8471245758022 0x120423585750af7 0x26c01d85cb0b0e 0x3b94353891e88d7))) (q (q (w 0x15d62f582cb001e 0x11ac2dac57b0019 0xec2e584810aea 0x340c03e446b8136) (w 0x7a440486590e26 0x32bc00c803d09ee 0x2bec59c88211da6 0x161c2bd801111b2)) (q (w 0x11ac31386290b96 0x13de04d803b0902 0x11c42bac6a71855 0x13da238c017001e) (w 0x11ac31384710b6a 0x120401d85c70b96 0x3c9c04d403b8136 0x1a4470d403b8076)))) (q (q (q (w 0x18845328ff708d7 0x33ec04d84810076 0x129c6d7403b8136 0x10c444244718a3e) (w 0xd0c6c88b948863 0x1a7c60744f783fa 0x11ae310846a8af7 0xc6406f884116f9)) (q (w 0x1c8206fc45503d6 0x192c37345b586b6 0xd4481b83510a26 0xb3c608451381a2) (w 0x251a167c015002e 0xda2dbc8f30ad2 0x26b22dcc00d0022 0x23ba305c9050aa6))) (q (q (w 0x108c243460f863e 0x192e1638a5e8847 0x1b9e1da8b811c61 0x37f2390c18f0805) (w 0x339444044ab8956 0x3fe2f480fe8e7b 0xab4207821b04e1 0x9c61f087088437)) (q (w 0x123631b80470919 0x2f8211dc3e10475 0x37fc82b479186a6 0x138c21584c48f5f) (w 0x3db46eb88f0898b 0x27b44f2893e8f6b 0x20166128e108ff7 0x206645b8cdf1165))))))) (q (q (q (q (q (q (w 0xf940ff82c7060d 0x2106022822c903b 0x3872262c4c50b05 0x11408e485183fa) (w 0x105408c841090b7 0x21ae0bf870e8233 0x270c49b8b9f1239 0x46e315811a9207)) (q (w 0x257a483c37f1b05 0x162c7be491fa122 0x25ec01d891e92f7 0x1cf4487491f8b16) (w 0x1bcc83d473d9252 0x28866818b82941b 0x25ec01d85c71419 0x26b2506c91f0b16))) (q (q (w 0x171c50689c30a8e 0x40c4499491f923e 0xc247448c46941b 0x19543138dba948f) (w 0xa34144833f03d2 0x1a8c2e685cb0b8e 0x34cc2c584810bce 0x162c48f897b0902)) (q (w 0x171c2a38e64867f 0x17342e5858b1672 0xcfc2e585cd11b2 0x171e14f901a867f) (w 0x1c9a1c1c3830e61 0x369473e45cb8b16 0x1c9e34c87048b9b 0x27a248fc3d70e11)))) (q (q (q (w 0xcfc138497b862e 0x172c543896084e3 0x117c25549e984e2 0x162c3bb8f390a7e) (w 0x22413889e90a32 0x284c5b749e9867e 0x40244cf4a519016 0x277c233877694ab)) (q (w 0x37842f3828d0c3e 0xcfc4f486a30b16 0x214238808094bf 0xc5c5288f1288e3) (w 0x14642c589731292 0x29442ae896494a3 0x12847ec8bf30766 0x9c44f48d990d46))) (q (q (w 0x2dbc4a84a87867e 0x2abe28c8b6e953f 0x21ec494838120dd 0x284c56c8f41155e) (w 0x2b7440b87251016 0x35d2557c6df101a 0x278c22182a101c2 0xbb465d85f51a36)) (q (w 0x220c4618945125a 0x2f6c56c8273155e 0x20dc4058a131026 0x279436f880d15ba) (w 0x6d4022877684e7 0x2a7c139850916ce 0x20344058add1426 0x1b6c60a89e50dbe))))) (q (q (q (q (w 0x3d647018657027e 0x214044858b0bde 0x146409c84a11b32 0x2fcc14482830766) (w 0x24020dac33f0d46 0x15942ae853f01da 0x294428c81b508e2 0x297c7ec8bf30766)) (q (w 0x27a46cc86a30942 0x6d6543833f04e2 0x29440da855d1389 0x12847ec8bf30766) (w 0x1c9c4f486a31b32 0x207404041b5867e 0x2522139c0890956 0x2422150c9731e26))) (q (q (w 0x9c47ba44718abe 0x156c4c944ab836a 0xa344d181e908ce 0x20762c586a317e6) (w 0x26c413884ab20e6 0x6d419f89c70b96 0x255c828900c906f 0x11423849e9939e)) (q (w 0x2d8c24989e9124a 0x114c29f8dfd1b4a 0x4e428c858b1346 0x26044b684ab103a) (w 0x271c2e589b104e2 0x20dc19f8727036a 0x26c419f85190a7a 0x14f209cc5cb036a)))) (q (q (q (w 0x37946d782730856 0x12841f286a31b16 0x146404280890272 0x9c419f85cb1362) (w 0x4e619f891f036a 0x12040dac6a70e09 0x4e619f858b0272 0x3b4c4048ced0031)) (q (w 0x2ce446c8011001e 0x9ce2a5888e84e3 0xbaa238c7970ebd 0x93a0f7c1ef0776) (w 0x6c410543bb84be 0x36d46a144a19b1e 0x172e2ee86c08957 0x81a2eec1eb042d))) (q (q (w 0x1a0484e47278372 0x5ec2628a8a8ebf 0x2702262c51902fe 0xe041b045098a12) (w 0x185630a88488f2f 0x120438286110dc1 0x20262c58f47067e 0x173430d86d51b5d)) (q (w 0x3c2dc82710c4e 0xec09c800d15f6 0x1a6c3398aed0fde 0x3d1c240833f0e0a) (w 0x297209cc8090b16 0x1f2c2c18da50912 0x1204382869b0fde 0x4e40bd88090b16)))))) (q (q (q (q (q (w 0x9c619f8f470e12 0x1434244858b14b9 0x9c428f858f1e76 0x120419f8aed0fde) (w 0x1314404858b1e8e 0x1c14384869b0272 0x162c7a38481067e 0x9c67918f968273)) (q (w 0x3d3a19fc6992085 0x2a3c7894489832e 0x161c09c44c58c02 0x16e679088028273) (w 0x1736489833111ed 0x3bda3e5c3df0e11 0x229436547ef8022 0xc5448446678cce))) (q (q (w 0x3c4c54882dc862b 0xf1609c83c49013 0x253c40ec55d1291 0xf143758a54906f) (w 0x4e476085870b16 0x59c0b282ec878b 0x36a43518a0082cb 0x173c2e880af0072)) (q (w 0x1a424c53d0a82 0x247e37d88a58b32 0xc4c0f58a611785 0x34c1a88cb29363) (w 0x138427685e49383 0x11d400a810093d3 0x7540fa822e88eb 0x11d2500c0390202)))) (q (q (q (w 0x11d61058089010a 0x29461d18e9b00dd 0x1244247819d0982 0x297e1a980451446) (w 0xa9c1188ae9081d 0x82a530c089010a 0x2984118840f05fa 0x7ec153823094c3)) (q (w 0xe8c82a806e950f 0x124424784c11517 0x1fc5118461019a 0x36fc074817f032e) (w 0x3a63158353008a 0x381457a8aeb0201 0x124406880c709c2 0x3a46d4846514be))) (q (q (w 0xd4c022862b150e 0x1bc1568a6081d3 0x13067bf84470746 0x3c50084631b25) (w 0x298600b81d5166a 0x36a408082a70e2d 0x1304247845d08be 0x3340878a611efe)) (q (w 0xd4c02280d1018e 0x14ec83144c181d2 0x11d4076845f0a72 0x363c11881d503f2) (w 0x3a41a98045054e 0x76451e447594be 0x124c00980eb0466 0x118c22e84dd1402))))) (q (q (q (w 0x67456384751b52 0x13045118a5f0346 0x11d60748353008a 0x8cc0ec84c300dd) (w 0x3bc02280871956 0x288c06680f101d2 0x8ce1a98475032e 0x35ac11980171b29)) (q (w 0x11d404380f1032e 0x3afa119c0e9008a 0x11d60ea82c1074e 0x140c260cb4f0915) (w 0x1b452089de8e2f 0x65c51180cd1516 0x8cc319835302fe 0x28f60d189de9403))) (q (w 0xd4c0228a0119ba 0x3c6a500c2330c66 0x14bc08084c70586 0x35ac0688aa7032e) (w 0x3c6a080c3531402 0x344553852f098e 0xa0186a6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14942159955973048942596),(3,13691756725),(4,7121298996997744017558),(5,1387139475112747028),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,255036201971791824994812690438),(14,145140366901257),(16,25692219556204164505796614),(18,34156139193601260115107881),(19,1121522766086627540),(20,11806208974138999431207),(21,15772426433),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,136903896236219),(30,109414427410578),(33,12396644407632502292552),(35,11275534473),(36,13423018121),(37,13423149193),(45,15089778950057228369924),(46,140204444623063),(47,130307900055741),(48,3449189),(49,1148544913002389558),(50,75262569062031781549850772),(51,140203706032311),(55,13691617436),(59,14942214005766452543494),(60,124258908332215),(61,1148520721598955670),(62,13577312604387119996969),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,102816485245076),(74,6936804533563573993620),(75,16174776481),(76,131954281685163),(77,1144051209248342203),(81,1878015339741216787),(89,119860928929965),(97,14647093112288856678418),(106,7859258839086237155474),(107,116558635663509),(108,954862087519248530),(109,116560313385109),(111,3800421132487614603289),(114,11437373174605322559519),(115,10256777031044749778962),(116,69822882543156711306502295),(122,968380583385489559),(125,819742003801809042),(126,963857191877664914),(127,1148545463832142019),(128,529899092457841359874067472535),(131,1035932928931324066),(132,1148548761762881719),(133,1925301),(137,968380035307593881),(138,616564265785075222772851482792),(140,7121298999746992742549),(141,8781690621113876734121),(156,2089179),(158,8043699248328822980763),(165,15827576648814569930772),(166,119857573224594),(171,67706930276905387436548254),(178,1396146674501689375),(196,1080969476504428716),(198,9187518980837935972488),(201,10625756950164884652056),(210,864779649745649816),(211,579387977797812130688010534940),(212,1008911880453079196),(213,554657893206664477826278998166),(215,1342130966160039973),(218,140203236507823),(221,1071983719001669795),(224,140202632290491),(228,1387144422915153961),(229,10920765256401179451430),(232,10773132750418941878306),(237,94569275629730),(238,98967590576290),(239,98967590600869),(244,1148547113099509926),(247,11437445232199427612719),(248,10847144907794660253730),(259,819750800968704162),(260,1035923583082487970),(261,1035927981531652258),(269,4787126568747871563520468321624224),(271,954869236425367636),(272,576938395988393139866659250336),(281,70125113998060368600178839),(285,9408686257138100986029),(287,6936818042713255731354),(290,1148544913472184495),(297,544968544019193876),(300,10920747242002669969446),(301,1603450795893104685),(312,75263454537274166670033042),(313,117655865040903),(314,136355080093915),(315,873804442729988242),(316,544968543952085028),(317,1333096278779002897),(318,1396176911138742319),(330,8781690634858913194150),(331,58337459977440638203625608),(333,117658147291287),(334,18776927656597554358921924727409786884),(336,13872906412115916431444),(337,11216124826914795126824),(346,864788446912544936),(347,1080961229026328744),(348,5172608730274814856774245351186568),(349,131956429430990),(359,8670929088578986623156),(364,8892402629447102455981),(366,14093884489946221781047),(379,1044962122311393487),(386,116561655562337),(394,9150269673678358126647),(409,62266837916149347347841170),(415,140203907276975),(433,136904701313193),(436,15033917536),(439,70729171052474814881349786),(440,1121528264047263897),(441,70729318639943150436868250),(449,973043842867233055622014566404),(455,188185324230183448801647394820),(457,8744625990132565426349),(458,112163139592379),(460,616562149537548458132774264968),(461,10625756950164750401559),(465,112163139592373),(466,869294245160394905),(475,96717644530287048760139807),(477,1053937981793280162),(481,118477608298068373619736582),(482,136355147145435),(483,129206710657187),(501,1144019871287689398),(502,131957302050973),(505,1144028117624897718),(517,869295345343127705),(518,8302034746648737341625),(527,1486240109874995269),(529,4868352778576129051264676372455560),(530,119860593516741),(536,524942193923226597285644402834),(540,195717969240100),(546,11953868503918762827842),(550,112163609419970),(551,116561924366530),(552,9372026984762365821119),(557,12027664488512367419458),(565,77078208564475834859372702),(568,2679077),(569,1035941177416278210),(570,64080189698032250372980882),(572,207264854622246),(575,96725429056287803458363437),(576,136904634491092),(577,8597196170324090609824),(579,72544109475047531433476232),(580,7121298993149453263001),(582,5030631862445380626379100524970136),(588,896282853212880934),(592,38552277329681633377334761016601665689),(597,49186304191857217071967586744120328248),(600,1144019870682701883),(603,15495751454661412470852),(605,122609707712663),(608,7822356346489550684296),(610,4464607518426269229111),(616,1657386792527847503),(617,122060220710935),(618,14462675234789779685392),(620,64987548177061670326337688),(621,123159329726664),(635,75264192600716638376313001),(636,104466155479194),(642,8892393620597171101872),(644,767592345856569750032133455968),(645,8855450587356359884960),(646,1080987069898670284),(647,819753549076562071),(649,1121516718034165913),(657,981902380739748003),(667,932356736383549611),(698,1148544911861473443),(700,6936818042712920203418),(701,8671014676765800259753),(702,1053939631262097570),(704,1144037464077221975),(708,14698586284),(710,1085498367852232874),(730,5050914272048737108356674610331800),(731,900819991233568822),(732,1148541614937530543),(739,6004246909176448154298186335551512),(741,111225344864155834132070433),(742,7084306412612870471737),(750,89464310932993562019962888),(765,13577871053489693007913),(769,886461786363329514319882158127),(770,1612420065150943270),(773,1053959970750283873),(775,6198790591647723200536),(778,77077839584549566758142111),(794,126456052408487),(800,195720653414436),(803,140203706269759),(805,127007687368867),(813,195720251088973),(816,11363577185613537116185),(819,8892402629447505428653),(822,16174981301),(824,8707921672961711882405),(833,14093884491595690663998),(834,7010609527555859292335),(852,968378385838825619),(853,4685981960308554997801),(856,1008905282779029556),(866,9187564029478928891976),(881,616563659809352239834249511062),(883,279803768539647832125214105625),(891,1769983929903431738),(892,1121502422839550120),(902,1148550411030372527),(904,14351864145614343290884),(905,1603343596932210761),(906,14499438098204019703812),(907,68009899696158581745795208),(908,14647012050793696116740),(909,14794631044877875544068),(910,1387141674337476649),(911,15385543939646875410468),(912,96717644530288698296041501),(913,140203705983159),(914,3547457),(915,819750801170038951),(918,3252489),(919,14315015698961427202052),(920,14499483139698522718212),(921,14610163604140780027908),(922,14794640053176776130566),(923,14942204997467551956996),(924,1751969531393949754),(925,14351918195407746891782),(926,450664582160376052728679850038),(927,14610172612439680614406),(928,3383643),(929,3416379),(930,3416411),(931,255041340459927509380091904025),(932,3186967),(933,3252503),(935,3514649),(936,3186971),(939,3186987),(942,1541591888941272553707278082113540),(943,1612350795918270511),(947,9371950397727291424942),(948,19932323896),(949,3547433),(950,3219755),(951,3219787),(954,34156139337734041719144480),(955,123159531028601),(956,3285297),(959,554663031731783739946193559688),(960,3449141),(963,3547445),(964,2089281327771555914135819929124868),(966,3449143),(968,7416460405278793474198),(969,3547447),(970,3383611),(971,94903075195733588503248922),(972,2509009418146170568712),(975,106663500726289),(976,1071985917487964323),(980,75263565298804501731590297),(981,20871847992),(983,77077876491556762013655195),(984,14462634706242028232770),(985,3252551),(986,819754098429468729),(987,3187019),(988,981902373021237333),(989,927843789497942074),(993,3416405),(994,3514709),(995,3383639),(996,188573156950054),(997,140202632241335),(998,8560329705973794521246),(999,1035941175671111782),(1000,927837191354384408),(1004,3514721),(1005,9372022455321329320094),(1008,7637875394953573073032),(1009,1085495068512084144),(1010,9187446923243293974664),(1013,34156213174254879254175785),(1015,1080977171944816752),(1016,128657088569428),(1018,3416427),(1019,8892344075503443386521),(1020,277331515939561721611654660100),(1021,1116998272919437369),(1022,1058450378587521197),(1025,140202833797310),(1026,1067452629435916436),(1028,4686017990756586233911),(1031,7121289990348714778777),(1032,16175161532),(1036,1333164457022914577),(1037,72544257098550713670836428),(1038,954863184681639990),(1039,927841590474686518),(1040,927847088032825408),(1041,3383679),(1042,954869784503271508),(1044,846779546229661850),(1045,71335294362929935181734050),(1046,12080996517),(1047,1148541614467588279),(1048,8670825501388973662362),(1049,123156108132504),(1050,104466155389085),(1051,1008922876978339894),(1052,130307900022971),(1054,122610245099694),(1056,70125113921492577663877273),(1057,15906726044),(1058,1387168612372357156),(1060,5172596346644030301652822017982643),(1062,8781708649255677542556),(1064,77077581330128137985908905),(1065,23892369444),(1066,1794220),(1067,569483248557709473859642834972),(1068,1878031834496180244),(1069,7416352313939464470676),(1070,1062978720179380399),(1072,16175030465),(1074,13691789501),(1076,16174981313),(1077,1148548761762652311),(1078,106115422937242),(1080,31132238202054700417024041),(1082,93393688966275664114425881),(1084,8670987650768714547362),(1086,96718234826097957422948393),(1088,1387144423317872681),(1090,6789217068525479542932),(1092,589329282504779927391449628818),(1094,1080995314088116392),(1096,480378166082176798266108428434),(1098,1117015867252965428),(1100,136354475983000),(1102,8265105222005637136505),(1104,136354475868312),(1106,15101042869),(1108,1144024264971395157),(1110,117112082825373),(1112,1013432526134689918),(1114,4058770141606545367113),(1116,927840490963058740),(1118,140203236270255),(1120,1612350796187099206),(1122,1607818056078630948),(1124,1004406083547447455),(1126,96717644530288698296016921),(1128,136355146301531),(1130,981897980142665818),(1132,1008919577906888800),(1134,136354072559723),(1136,140203505017054),(1138,13171227492750291402760),(1140,1117009818529235050),(1142,1144037462735388731),(1153,107603032030833776471711840),(1155,11364045565472476143652),(1167,15839535285),(1213,819747499278868537),(1240,33249260361445702042460196),(1248,9187437914944326279304),(1263,136354475983060),(1264,123159665344633),(1265,881445952104505549421138804742),(1266,864791196093849657),(1267,123159665246329),(1268,131406740709536),(1269,864791195288543289),(1270,1116998272918429749),(1271,56826228893425309376782393),(1272,8523301092793580413097),(1273,968389381894627481),(1274,8560329705973257412771),(1275,855787295844221085),(1276,6752269527285920612488),(1277,1008916280177262650),(1278,15033172059),(1279,14462598659850004201478),(1280,64382421152940855871611031),(1281,140203907596495),(1282,1040453574143393993),(1283,69521462844087434034585750),(1284,869299194237984922),(1285,16175177884),(1286,4340930889232252548855429352398907),(1287,11437274092115052650534),(1288,15839273147),(1289,3383607),(1290,3088695),(1291,1697891148137685030),(1292,15906644140),(1293,1724175665335251888982071854546948),(1294,8191322758108935610527),(1295,1062978719374139562),(1296,13171484234766650777648),(1297,7416419872882147139732),(1298,1148548761293119647),(1299,544997684500004920),(1300,117112149319766),(1301,16174981308),(1302,1008923978503716916),(1303,8043627195683594125458),(1304,1143997876692230217),(1305,196828622020711),(1306,15772123292),(1307,1144030867007668350),(1308,3481959),(1309,8560329699926614810820),(1310,9150548947441380761753),(1311,16711753897),(1312,1843372),(1313,1745068),(1314,129208120131762),(1315,475426405814336795575019577401),(1316,1387190602604912676),(1317,9150593988936488075462),(1318,2941239),(1319,131407411642539),(1320,61662338072320388378099860),(1321,11437445230550160171049),(1322,1053965472335077482),(1323,11437373172956122243097),(1324,3456780219553411529659257967419328784758784004),(1325,3481957),(1326,123159665344712),(1329,34156213151715989725290537),(1330,140203907309743),(1331,8560311681679344820360),(1332,131404995747998),(1333,1396220891603853350),(1334,122060220833942),(1335,968389381626019986),(1336,77077323017168709748220087),(1337,31132422646974139901181972),(1338,9187518998432269516950),(1339,15839273141),(1340,1121496924677259414),(1341,486421748863377449),(1342,118211795796118),(1343,8523413693780588830886),(1344,25300598820),(1345,1040449725718405270),(1346,16711688375),(1347,70126220802706440843501704),(1348,3088681),(1350,3088753),(1353,2924853),(1354,11437445232199628939305),(1355,206716306726965),(1356,824258248953872534),(1357,71939794188730202729169068),(1358,544966344794472468),(1360,923343489412317364),(1361,1044962122310475815),(1362,72846082535912671599206553),(1364,1148524020133961878),(1365,3800322045599231156265),(1366,16926990801121394355781640),(1369,140203907670206),(1371,9408924974860010840240),(1372,3481897),(1373,207265324654630),(1374,869297544701878422),(1376,8892199942722040438944),(1377,8043600154838470156311),(1378,9371950397727291392174),(1379,136902688022697),(1380,3088705),(1381,544992184458739750),(1382,1071985916682657955),(1383,3449209),(1384,2629943),(1385,1040453574143320214),(1386,16712081609),(1387,8892402629444485013660),(1388,3416421),(1389,69823546725023656029962390),(1390,3416373),(1391,16711688373),(1393,16711606453),(1395,16712081639),(1396,113262516822174),(1397,8781695141208057897161),(1398,140203236507855),(1399,140203236450511),(1400,140202162446495),(1401,1148521271623344282),(1403,1612358493171146790),(1404,1612358493171146822),(1405,113261375971486),(1406,3449129),(1407,1035941177416278213),(1408,2039865),(1409,71939794188723605458084010),(1410,14295736507),(1411,58337681405931764070031520),(1412,8892199942721839112352),(1413,128657222787158),(1414,7896161310237211942935),(1415,89464679944441726964629529),(1416,6973698021711395790996),(1418,2531625),(1419,140203907703006),(1420,123709756727494),(1422,16711590041),(1423,16712007737),(1426,1396207697866981431),(1427,8523224525002509672598),(1428,1071983720075411495),(1429,1058472920119468213),(1430,999917328669417622),(1431,1013428127551529110),(1432,8191322747112879743129),(1433,64986552030362042941857945),(1435,8892199942722308997289),(1437,9408924972110828871846),(1438,71939646596776409353797790),(1439,869295895300423828),(1440,8301904120816382165128),(1441,140202632290487),(1442,9408924972659309617328),(1443,15772328129),(1444,9408879931715770310831),(1445,8302039254095380144290),(1446,8892375605649106927791),(1447,14228693186),(1448,68312352435422232300568732),(1449,64080853794336300875415704),(1450,140202632339649),(1451,119860593516738),(1452,7121298996998348071081),(1453,70126220762173494508462216),(1454,11437373174605591011353),(1455,7121285486749557342374),(1456,11437274093764252966950),(1457,14228742341),(1458,486424497843773481),(1460,128654135484456),(1461,1603328201487458345),(1462,8781690634857973596329),(1464,11363739320698083385380),(1466,11806208973589176557600),(1467,96717644530285399425548319),(1468,13135225826743652696132),(1469,195720318197837),(1470,1612345296145539113),(1471,11437274092115052650518),(1474,13577871053491706536009),(1475,1121499673590669476),(1476,28253716516),(1477,66527701696548),(1478,1044962120432017571),(1479,1071983718196240547),(1480,1040435979809480854),(1481,892989),(1482,8523251547150365376681),(1483,13577312605488510672937),(1484,23891640325),(1485,32644797438128138798669865),(1486,128657491050555),(1487,1603343596931948585),(1488,1071985919434211494),(1489,128658297348243),(1490,1387139475112796180),(1491,89464679908407982143356936),(1492,195726290624553),(1493,1612349146650828835),(1494,7932924203346387214472),(1495,122060220833990),(1496,1071986469458731210),(1497,123159530381337),(1498,140202632290463),(1499,13135468935899433574436),(1501,3449191),(1502,8486470648993630453907),(1503,11476992165),(1504,195720317935657),(1505,1612349146650828841),(1506,71032730776550515221758147),(1507,11363577186163292930073),(1508,9408924972659376513193),(1509,24025817095),(1510,119860995194939),(1511,119860996030548),(1512,968391031162069145),(1514,17114316911),(1515,1040453574143418569),(1516,16711688361),(1517,3481969),(1518,7464719092842147810406290069848112),(1519,140203907539151),(1521,136902688047273),(1522,119860995547220),(1523,116560313409685),(1524,123156108107928),(1525,8301940162808614428822),(1526,12953542765),(1527,136902687924377),(1530,128657088274516),(1531,128657491918932),(1532,999917328870744259),(1533,6288071918720998303148382148370485),(1534,855787295844245674),(1535,1058450378654703779),(1537,945859288190328995),(1538,855787295844130979),(1539,1071984270166769859),(1540,140202162528415),(1541,8597191662327154942121),(1542,1053958868621434964),(1544,129206912049330),(1545,7527140881267734954138),(1547,16175079611),(1549,9371954918371161129135),(1550,139650191024182),(1551,16174981307),(1553,12986944728737795022873),(1554,1941693),(1555,4464621033075992174633),(1556,136901614280841),(1558,8818561578617231671459),(1559,900822185894649914),(1560,13691756731),(1561,819747501359702073),(1562,7859182271295569412253),(1563,2292152470062705267505270049783812),(1564,1062978718233223331),(1565,1044957722989633672),(1566,1148540514955976878),(1568,14631256191),(1569,819754099503210553),(1570,1693453527530406009),(1571,864790095776915513),(1572,1017928978265587907),(1573,69520245219352135603650710),(1574,3456766605433942619774236396733917710283571206),(1575,139652607492155),(1576,17047437371),(1577,16711688345),(1578,140203907358895),(1579,954870333856481429),(1580,16711999689),(1581,1703910586891928834940339568640004),(1582,16711606425),(1584,96718234826099056934559785),(1585,1008926177527169213),(1586,8855491107651666583633),(1587,911196413097157770067122667600),(1588,9408794353975390855252),(1589,7932955736791659724953),(1590,96718530190178667869995049),(1591,999917328870596761),(1592,999917329071923353),(1593,1143997876692328533),(1594,15385543939646875410473),(1595,66527701671977),(1596,69520023853916902279889046),(1597,594280739175997867031923064944),(1599,1085496718383702214),(1600,13134590733973505613865),(1601,1657386792662081613),(1602,104466155479210),(1603,1004408832393609375),(1604,139652674601044),(1605,15347943297296510533668),(1606,11363577191111296720925),(1607,544996034964029478),(1608,1445688469493293076),(1609,139653681676340),(1610,16711491737),(1612,1603340846676647972),(1613,8892402629997260972201),(1614,1040449725517078678),(1615,8523364151435908800665),(1617,9371810782839703584831),(1618,8892389116449197318345),(1619,1008923977160761408),(1620,1121528264047263912),(1622,1117005968963780728),(1623,927837192025522216),(1624,8855473099851636269140),(1625,828748653367820424),(1626,1144050659828088958),(1627,1080980466922553441),(1628,544969643530838054),(1629,544992183921860649),(1630,1697917539570991142),(1631,1333096279584350215),(1632,8781690634857772146863),(1634,680110068347633719),(1635,96717644530288698228908057),(1636,72544109475046431921832072),(1637,9187550532427432255689),(1638,67706930276892741375017096),(1639,10256777031044749778965),(1640,1144030862041358433),(1641,96717644530288697490612249),(1642,13577312605488510672943),(1643,1116998264529788969),(1644,68010305569566946797797503),(1645,8302003213204337139848),(1646,64684320570944889677881480),(1647,1333096279584350225),(1648,202317723713553),(1651,1013430327111508121),(1652,8892389116999288766630),(1653,124808261599429),(1655,8560194582591139291289),(1657,7890624882221308542132586534797318),(1660,1148544913002586302),(1662,15033426016),(1663,1148521271623344298),(1664,1008923976691802293),(1667,9408879927317589729454),(1668,71637488735172821102379162),(1670,24764162104),(1671,4464621033075992297528),(1672,855786745484386458),(1673,8892375602350102462600),(1674,139653681234011),(1676,7859159753297432559769),(1677,195720653479981),(1678,1008928924963709084),(1679,140203907621071),(1680,1004406083547381919),(1681,869295345141883030),(1682,64079857656643871470452887),(1683,8523265061247782371497),(1684,999917328870596767),(1685,1933373),(1686,1387238431360720932),(1689,140203505017022),(1691,136904768413849),(1692,1085498367852429514),(1693,67706930276891641863372936),(1694,124259243802771),(1695,1121528811856863385),(1696,8301904132363334844569),(1698,89464679908407982143356964),(1699,132506923311291),(1701,869299194237960362),(1702,11437553318590484504614),(1703,8191322758108666937497),(1705,544996034964021289),(1706,140202833617055),(1707,999917327796682898),(1708,117269973957713831009583108),(1709,206716306726953),(1710,11216124833512066236456),(1711,1121502420691771538),(1712,878300893853974677),(1713,195720317820963),(1714,16711590057),(1715,140203706032315),(1716,124258908332213),(1718,855785096552456355),(1719,7859159751647963676825),(1720,8781713157805590405283),(1721,9408807857626910466201),(1723,819753550150434983),(1724,11437553318590417379366),(1725,7859128224800700661913),(1726,855786745887121574),(1727,968374537346662553),(1728,124259244089522),(1729,11363487116369903132708),(1730,11437553315291949621286),(1732,1044948926493917320),(1734,72845197051658138817970329),(1735,70125113998057619821199513),(1736,574474002033287802400930152614),(1737,8560244123836442230920),(1739,8855513644349823500479),(1740,140203504705711),(1741,140203504943311),(1742,140203504885967),(1743,140203504623791),(1744,96718234826095758131191840),(1745,855784546662473897),(1747,11363487116369903132713),(1748,113261375897751),(1749,140202632339607),(1750,123159530635385),(1752,7084410014100092207255),(1753,819747495520706613),(1754,837768498012176421),(1755,11437274092114985525270),(1758,1004412131129745566),(1760,873787398823288983),(1761,11437553315291882373142),(1762,8892199941622528843936),(1763,9408767325230800994356),(1764,614082944839254345500363096233),(1765,1013431975909269657),(1766,579413973687899006572616859706),(1768,102266661724212),(1769,9408708777335394623540),(1770,128654940790836),(1772,4543757461148995402351227949990024),(1773,999917329072120009),(1774,139650057068596),(1775,140203505017047),(1776,1148544913472209071),(1777,963877533245440151),(1779,106115154485396),(1780,119860459299015),(1781,15101239468),(1782,15772377269),(1783,131956026589296),(1784,837753100084879418),(1785,981868288160776277),(1786,139654621511800),(1788,819742003801809045),(1789,206716306726937),(1791,1080995317913796767),(1792,1144030863786229881),(1793,1071985919098437788),(1795,153823748380749206129370996172214910369796),(1796,9408852905718080520344),(1797,279806791444515198704328040470),(1799,77076621914775524683792534),(1801,99517749108884),(1802,7932955736241568293017),(1803,981888633220063378),(1804,118211795779732),(1807,7896071247043240837177),(1808,128657222492246),(1809,539799590273130441112164728978),(1810,140203236245679),(1811,950359038788657300),(1812,117660227166294),(1813,1148548761964257443),(1814,1058459173606678686),(1815,6789217068525546659901),(1816,96718234970215894479085593),(1817,1148544913472151727),(1818,14295736501),(1819,14631256171),(1820,864791194214801465),(1822,136901614297225),(1823,19647332235249631598346276),(1824,68010010358604226440372377),(1825,8523224525002509721750),(1826,7527140876319328665753),(1827,9408924949568222904471),(1828,9187397389146964590761),(1829,67103316047930951925514398),(1831,1076489519061254295),(1832,1914091971287842864),(1833,1148549312122437783),(1834,9408879910273146044591),(1835,8781690628810659405990),(1836,1080961229026295973),(1837,92370051023005),(1838,127008827957394),(1839,116558434312338),(1840,67706967192911531851628696),(1841,1040432131384615062),(1842,963883581633183830),(1843,77077544364569200577241246),(1844,8523364145386782736542),(1845,1040435979809628329),(1846,927847638929694901),(1848,131406606360739),(1849,1144027566728003710),(1850,1085497266528575663),(1851,1040456322922242199),(1852,8781690634858913095846),(1853,116561655562361),(1855,9408915964910835785879),(1856,1040449724778561682),(1857,7010591510957521100953),(1858,9408663729243554046105),(1859,140203706294479),(1862,140203907334319),(1863,7932969250889076621465),(1864,1148541614467506329),(1865,8818543584560760995990),(1866,968391031027835033),(1867,8191322758109472342169),(1868,8523395679382683369625),(1870,968391030021103769),(1871,9408897951063156121801),(1872,1022418282630906004),(1873,1148547113099706558),(1874,1058458075168858268),(1875,7933059328929609195673),(1876,16174776493),(1877,16174719149),(1878,1085487919673073847),(1879,72846303896839356083912840),(1881,10920765254751643549704),(1882,117659959255191),(1883,8301904131263823216793),(1884,123159665344664),(1885,107602220121856116385284149),(1886,139653681938516),(1887,524943402849046212464709173394),(1889,71333744647247422305935524),(1890,1144037465017450622),(1892,968380583385440407),(1893,7859182273494592667801),(1894,7121289989799294681252),(1895,19647332235249631598346281),(1896,64079857652126527008161928),(1897,927851486079336520),(1898,136354475983048),(1899,1148531167496429731),(1900,1062978719843868847),(1902,13872915419314231648342),(1903,131957099847792),(1904,1693459025222631545),(1905,136353804877976),(1906,1148531167496462499),(1907,8523323606392395554974),(1908,1144037464077221973),(1909,1144037464883134590),(1910,17047568570),(1911,15704998015),(1913,1144042955796766823),(1916,6936791021115222990996),(1917,74962256307206961366515768),(1918,7121289991998519263407),(1920,9371765743541136859193),(1921,75264303276668684913254568),(1922,932350688801276086),(1924,139654620708923),(1925,139654621249656),(1927,8707921659766834151599),(1929,206716306726967),(1932,34154552760099022431494185),(1934,824258248618221716),(1935,9187397389146964590779),(1936,140202632274095),(1937,99517749035165),(1938,64080595535415668374732946),(1940,12617883813),(1941,1144030862041358423),(1943,554657892357997149697965473940),(1945,9371954898027645567102),(1947,123157852381269),(1949,14698455234),(1950,1017931727380168891),(1951,1144037464882528377),(1952,1441187619047669777),(1953,8707921672961711890605),(1957,1008916280177008698),(1958,1117015867118518392),(1960,140203505017057),(1961,71032324948175945540755634),(1962,4178627041120646882134491092492329),(1963,11437229046221966090262),(1964,8781713157804248031390),(1966,7084387493899240202298),(1967,6936804533563976687785),(1968,1144046262788341919),(1970,9408902456310104449197),(1971,55617081735402543207702664),(1973,131953878622320),(1975,1062978719843958959),(1976,810731503931285556),(1977,7121258461852318597268),(1979,128655075303478),(1980,5030513005693503166717893411012756),(1981,130306356609221),(1983,106663500767381),(1984,522472963416333114554352582802),(1985,963862685744275496),(1986,9371810779537410564153),(1987,581900130373797246123438792862),(1990,106663500800151),(1991,1035950523265114306),(1992,69521167673658758919635094),(1993,927842140230459543),(1994,69521425950597087592202390),(1996,837753099413692474),(1997,963872585039814714),(1998,103915929796773),(2000,108205576281092440699232308),(2001,13208440776058034765862),(2003,8523251547150365376687),(2004,4685981958109330333737),(2005,8633913965853333643322),(2006,111225344855154132972478505),(2007,959372836052836505),(2008,1058450378587398298),(2010,628928552723350185825186381882),(2011,7010587002960048496790),(2012,1040455773703495846),(2016,1085497267535339696),(2017,8892199941622730186912),(2018,8301904131263286288537),(2019,954862088324022309),(2020,1040455772025512107),(2022,16175079605),(2023,1080981572541415536),(2024,14698324133),(2025,1053965471529771114),(2028,136354476024022),(2029,71335294173751263377039523),(2030,64080005239605309669081234),(2033,7822239234750920949799),(2037,7121258459103539544200),(2038,8855450587355956895895),(2039,999917328266600627),(2041,927846539149631651),(2044,6863008542919232012345),(2045,810731503931039785),(2046,7822239241349198676025),(2047,7379517383580169338937),(2048,873798943896707223),(2049,963886881375723584),(2050,116560715833428),(2051,756688308402659385),(2053,8191322758109136871586),(2055,123153826127957),(2056,123159530381329),(2057,83571004678161),(2058,102265856712744),(2060,1612349146651041871),(2062,954868679018324032),(2063,15384967401379002228772),(2065,1053968770736283795),(2066,954852741670437013),(2067,2509049960989318357028),(2068,846779545692692634),(2069,1144050653250461781),(2070,1144037459111125077),(2071,1144024264971591765),(2073,71032730672951778725888163),(2074,11437526295343385714710),(2076,1080980469003001968),(2077,594278926303858354391889772680),(2078,8301940156211544694937),(2079,1008922877246775354),(2080,1008922877649428544),(2081,140203705950383),(2084,6973698017312745242760),(2085,1080992565644075062),(2087,7084410014100092207265),(2089,4169446102449846394953),(2090,58337681405931763935813792),(2092,631421964218832994419017760942),(2093,860288694569083016),(2095,846777347407716521),(2096,11437274093764252966934),(2098,11437841548966569091094),(2099,100617462063273),(2100,1008923975550148648),(2104,9150395774467387613225),(2106,25692367184212046687674409),(2107,810740296265965623),(2109,1008923976758108218),(2110,1144030867007455301),(2111,58639691468378040452792471),(2116,139654084378736),(2117,900822186565738554),(2118,524948843125923952685883793544),(2119,1035951073960558694),(2122,139649251500072),(2123,24764055588),(2125,13577312605488443564073),(2129,970579147049783329211019296774),(2131,1441187618913452049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2173218 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18cc1a98a3d1445 0x40415e8a010466 0x297e22e848a947b 0x111c736845d0fc1) (w 0x764113806f081e 0xe9c23a8fdd1efe 0x280451e80cd021e 0x8cc08080eb057a)) (q (w 0x288a080c04506a6 0x1f861a980cd033a 0x16f4500c4cb0b41 0x28f61d3853d0df6) (w 0x122c7f5844700dd 0x298604484df0416 0x36a42ea82a71f89 0x3c4079804514c2))) (q (q (w 0x117c28d8a3d074e 0x1f8407684750072 0x18cc13a81011d4e 0x146c29e80e90466) (w 0x1f8423a803908be 0xe60808ea701da 0x3a622384c30915 0x7641568c0b1b1d)) (q (w 0x2d042a180e900de 0x3443f0847504ee 0xd4c01c811f018e 0xe9c08c4101808a) (w 0x65c22e8011054e 0x1f8423a82770f22 0xe408f80c701a2 0x3bb208cc04506a6)))) (q (q (q (w 0x4641eb83cb146a 0x65c22e8011074e 0x1f8423a82770f22 0xd4c08f80c701a2) (w 0x4060808039008a 0x4662e981390bad 0x1752119c45f08ba 0x1b6413a8119147a)) (q (w 0x3afc315863314c2 0x7641568d8f1e4a 0x40411980e900de 0x2d041d3847504ee) (w 0x47c06380d10fc2 0x1e440cb804506a6 0x128411840398072 0x10d2074c353008a))) (q (q (w 0x772080c6d70db2 0xd4c7578d8f03ee 0x8ce02280390566 0x97c135905b0435) (w 0x2bec0cb823304da 0x2a1c1598eaf1b1e 0x276a10dc04506a6 0x18a427b42338dda)) (q (w 0x1bec1cf8a4084bf 0x262c2b1890084ef 0x1bb44dd4447860a 0x12864fe89b488eb) (w 0x358c12a820f0eb9 0x116a12ac5f70d7e 0x41416b441d883a 0x1dac3c382ef042a))))) (q (q (q (q (w 0x4163ef87e91426 0x3b422e9c1fd14fd 0x19ac52045d781e6 0x260c6d389268c67) (w 0x31746298c9512b2 0x1f8632e8d588ebb 0x545368f8f0a81 0x144429780d5014a)) (q (w 0x542ce844c81ab 0x2bfc5d7490181f6 0x240648080870302 0x2404503ca0714d9) (w 0x18a41a7834301aa 0x28fc37086e5192a 0x14445034a3d8a22 0x29867af806e940f))) (q (q (w 0x3104543cc4f12dd 0x8fe165823e9517 0x2a3e37586ed1371 0x240606a8901140d) (w 0x2dd2548c1811bf1 0x242a54fc3811922 0x12c41754aa78ad2 0x25341df8976955f)) (q (w 0x2ad656189a69563 0x256455fc6ef1285 0x328c2588f5c9587 0xdd40bd87da8963) (w 0x54c2bc4ae186f6 0xe7437d8a0b1e46 0x33f44e44579857e 0x2bd6377896295cb)))) (q (q (q (w 0x23fa57fcbe51349 0x10c2589c90b0dda 0xe0a218c885014a 0x1bb44ac4383870a) (w 0x63c0a28406870b 0x256409c894c828b 0x234c09c88ea9637 0x2c8e0ac81a49643)) (q (w 0x39dc27b4b358bca 0x13de31482bd1cc6 0x1f94635817502ad 0x26520abc351057a) (w 0xfb450047e58dda 0x14ec0c087cc9673 0x20b404c822a96cf 0x368470384068133))) (q (q (w 0x90c7014b6f96ee 0x33644584b7380d2 0x1bb44584b819aae 0x2ee62888a6e9707) (w 0x152c41285951139 0x39940078011001a 0x44537889d995a 0x23625e9c00f001a)) (q (w 0x209446a855d1706 0x22746ab85110a32 0x3c0068cad17a6 0x2c06580889d8022) (w 0x2e025c1c6e51139 0x2e06008800d001e 0x284c38383b316c1 0x8444d887630ce6)))))) (q (q (q (q (q (w 0x2f4e0f5829f039a 0x32bc410881f1172 0xd5c3d483510f9e 0x3b4c3e88a7517de) (w 0x23642ea855b0abe 0x36a457d8b831702 0x29bc28c86d91aae 0x44006800f113a)) (q (w 0x156c3624a759602 0x22e2362c89d11b2 0x1e7c01683510036 0x1b94008800f001a) (w 0x11043d4881f0dde 0x1f3c2b18caf0fa2 0x1b845738ed30c5e 0x1fbc3628ad51162))) (q (q (w 0x29bc36c8d5714ea 0x44006800f113a 0x22c63168d128d8b 0xf42a48d931da5) (w 0x20943628e65006e 0x29be0078011001a 0x29d656c8add176d 0x7340f582110eca)) (q (w 0xa7c53786270f9e 0x208440f88b9195e 0xd5c1a2835106b2 0x642a687d10612) (w 0x23642a48ed31162 0x20943628e650a8e 0x4401b803d113a 0x423200cc00f001a)))) (q (q (q (w 0x15343e88019163a 0xdc41286c51cca 0x22740078011001a 0x31747aa88208033) (w 0x23642a987d118a6 0x3994739867d0b2a 0x346d4803d14fa 0x28fc6578011001e)) (q (w 0x6444e8c590f9e 0x207c53188b88d8b 0x314c62e83511042 0x154c38287d10ce6) (w 0x29f473288d90232 0x28fc6578da9007a 0x44007800d1706 0x227400c8c590f9e))) (q (q (w 0x1b1600c85950d8a 0x39942a7859511b1 0x44007800d1772 0x1b163628ed30032) (w 0x154c76988b111b1 0x399401e80370aae 0x4444e80191772 0x1b143f7800d001e)) (q (w 0x5542ca81a8904b 0xdc6d48121023e 0x64008800f001a 0x620aac8250fa2) (w 0x2b9c3e748b18b2a 0x343cf802d0036 0x1fbc44e8011001e 0x123c21b86ef0d8a))))) (q (q (q (q (w 0x23642a78ed30c5a 0xd6445c8caf1162 0xf401b815506a2 0x20943e886c50fde) (w 0x645dc8e65103e 0x340078011113a 0x3b4c2a788d8805b 0x399401b8d3f0732)) (q (w 0x4444e80191772 0x1b143f7800d001e 0x3aca01bc8250fa2 0x2b643b585f908fa) (w 0x181c0e687ed0fe6 0x32bc45c81eb08aa 0x325458e87cf1da6 0xb4739846b15aa))) (q (q (w 0x399440f80371042 0x4444e80191772 0x1b143f7800d001e 0x1f4462e88250fa2) (w 0x382a006c89d104a 0x18c4248400f88aa 0x18cc13b40118a0e 0xb632c898e8033)) (q (w 0x16e201bc3ad0df5 0x3024006403d8b7a 0x23d20aacd991b3a 0xb7a1ccc8ff0dea) (w 0x30ec24343ad977e 0x119c3138bd708d7 0xe747118c8488fb 0x1fc0064487857e)))) (q (q (q (w 0x19203fc0830102 0x1bc138815d0366 0xafc51782631486 0x2061ce86fb0996) (w 0x196034815d00c9 0x1bc68480a71c25 0xafc0098065146a 0x1961ce86fb0996)) (q (w 0x20e09c858b0135 0x26ea032c0650102 0x20638086ed0cfa 0xb8204dc6ed136d) (w 0x2241f842718672 0x290c2958e268b73 0x1c1c27687088a57 0x17b425446339e0a))) (q (q (w 0x1b1632786510b32 0x1b3c21985010951 0x246a219c651109a 0x28d23cfc9771102) (w 0xf9c00647cf8b36 0x1fbe1ad86e48fa3 0xac51f810305a2 0x208637a8988903f)) (q (w 0x1b941ad86290902 0x209608185250ac6 0x1b82426c82112b9 0xb442b1895d104a) (w 0x207e40f802b0032 0x142a412c6b7080d 0xf3c37c48b1a09e 0x342e08d9a9173))))))) (q (q (q (q (q (q (w 0x28be1a98ac091b3 0xc401982ef10f5 0x17442e7800c94df 0x2eb40bb81aa9583) (w 0x6ae0228c6f01e6 0xf941f388510019 0x260c09c897690a3 0x316a573c6ef0dea)) (q (w 0xc00582d30292 0x1140084003838e 0x4619b8c6a8017 0x23f44c38563132d) (w 0x26cc09c89a691fb 0x33a24c3c6ef0dea 0x1a4c0064afb8bce 0x2a4c5b546958d2a))) (q (q (w 0x2c060e6830d178e 0x2dae1ca83cd0829 0x1932116c82d0459 0x179c33286cd0972) (w 0x3bbc5bc46658d12 0x2982366c80d15b2 0x20b61a38c350746 0x28725bccf2b1365)) (q (w 0x147c03f4a1d8306 0x89c20c451f8a42 0x187c50e8ae8844f 0xf3400645219d02) (w 0x2e0e34f800c9703 0x257a5d6c3cd06e9 0x158c4c94bb78dea 0x2ee673d89091346)))) (q (q (q (w 0x2d4a5e3cee308ce 0xbdc3e64b538db2 0x1f3613681da85ef 0x11c111821d1d41) (w 0x1a5417b8d930c3a 0x3b84784461d8c46 0x28ec21b8efb0d9a 0xa2c1be80070a06)) (q (w 0x394c00684510baa 0xc241118e5709da 0xb0c69282e51ee6 0x29430e80ad01ee) (w 0x364c02382f70bce 0x2ee429e85410302 0x88e00a8bc71dc6 0x1144145837d1dd9))) (q (q (w 0x395c2768e53001a 0x179c0238223043a 0x2b416182f71b26 0x60400a80a50c3a) (w 0x3b8c5dc853d0a82 0x2824776421d978e 0x41fc2f3835d0812 0x1432111c5410db6)) (q (w 0x113c24584df0bc2 0x4c17281db00da 0x54052861d0586 0x1504023853d0302) (w 0x341038fb8814b 0x4c11180a48813 0x3dc00a80ad0586 0x18ac7718bc70a82))))) (q (q (q (q (w 0x3d32052cbb9043a 0x159475e421d9b5a 0x32144b642239626 0x114411189dd0dde) (w 0x3f2466086230d3e 0x3472e80fb05ee 0x16cc2dd85bd014a 0x2f1c2a0853d0302)) (q (w 0x29610e8bb91dc6 0x137e28c85bd1be9 0x1bec72f88051481 0x14646fa45b3874e) (w 0x186c0fb80468bc3 0x21ac07d461d9b26 0x2342366c2030c26 0x178430e86cd03d2))) (q (q (w 0x1b544de84df15a6 0x147428d807f0a32 0x394c0bf880289bf 0x16f456986cd0c3e) (w 0x147403f861d043a 0x3b8c05286d50a36 0x42222f0cbb9178e 0x19c45ed86570d7a)) (q (w 0xd7436f8d251026 0x122c27885b31866 0x1c5c7d8844f0952 0x3e40bf81790d5e) (w 0x2ee47718087010a 0x19cc023807f043a 0x19c632c8d0e889f 0x1b7c4098bdb18ce)))) (q (q (q (w 0x11441848fa68d9b 0x13c427086cd001a 0x393c33980470982 0xccc27e84c088a3) (w 0x187c22780fb08a2 0x18ac02385190db2 0x187431190390bc2 0x1b5428d851d00fe)) (q (w 0x2f1c5dc821d09be 0xd72199c0a51dc6 0x80c0d88b530b66 0x187431586d90666) (w 0x1b5428d851d00fe 0x2f1c5dc821d014a 0x1a7c11143339dc6 0x2cbc2df800d1112))) (q (q (w 0x1b542f083330a86 0x137c28e851b0a32 0x2f1c5dc821d014a 0x2d9c29e40a59dc6) (w 0x14f42dd82238a82 0x32199c5e908da 0x40a2227c3d907ae 0x2a544b744518496)) (q (w 0x27444c18959124e 0x1be43348e488983 0x1ba26fc3971422 0xe4e1bb839302a6) (w 0x2742270c3951e3d 0x1bac4dc45b38dda 0x28fc64a84468bc3 0x26ec37889d28c3b)))))) (q (q (q (q (q (w 0x1be601d8bf68d9b 0x1c1c38bc6a31581 0x26946ce8c690e12 0x297401d89990dda) (w 0x3237cca3f0df2 0x21ae3848e250ba2 0x21aa468c6290dc1 0xf84006486b95de)) (q (w 0x2bbc43589d387c6 0x2d9e6f989b49627 0x34825e3c3ed0df5 0x187437c4a4f949e) (w 0x25dc37689828c3b 0x2f8625e8de88df3 0xd8a5f2c3851299 0x5ec1f8436386b2))) (q (q (w 0x26220bdc37b06ea 0x8cc4dd47e58fca 0x2fc66ee89348467 0x25725f9c2cd1a79) (w 0x22943e74bf78dea 0x346c32f82549803 0x26cc51f858084ab 0x21c04483ee8b03)) (q (w 0x20c61ed883087df 0x32604cad5088d 0x146c03f4c0b8306 0x12fc2544c0f8a3a) (w 0x146425fc64f0caa 0xa5260ac6d50a36 0x139c32942958d3a 0x308636a8c198c9e)))) (q (q (q (w 0x1cc2615c2bf06f5 0x2e6a619c7150876 0x25644938c35861a 0x21c2dc4c3b93a2) (w 0x19fc80c86bc8b73 0x313e22f89f2987f 0x3242cc31f10b1 0x3a0a346c68d0d1e)) (q (w 0xb3403f468f8682 0x170e2e1800c98b7 0x5741a58ac70129 0x106414182b68697) (w 0xbe47494c5f8826 0x16f41f386e50e0a 0x13b408c4c679006 0x1c243838dff18d3))) (q (q (w 0x2bbc63388b098fb 0x200c2de803d1626 0x17042e148b198b2 0x33419b82e08b87) (w 0xfe01f848a98cf 0xb0616082c300fd 0x29da161cc630df5 0x2a544db4c638cc6)) (q (w 0x325e0668cb29923 0x32566cacd181d 0x2bc66ce8d9f15e2 0xd2a2e0c5c10019) (w 0xe9c53b8a350cd6 0xebe1d78bc68697 0x1092500ca010df5 0x2f1e7a18b7309ce))))) (q (q (q (q (w 0x17065a18d550b81 0x249a650c3a91b89 0x32ae48d8ca38dda 0x68c650cca11481) (w 0x40544934cad91de 0x2442657c3d50792 0x249a659c6ef072e 0x99c4468cb30e0e)) (q (w 0x32bc20b8413195e 0x223647781a3195a 0xade1628685056d 0x103c15b825d06e9) (w 0xca444642b7858a 0x243462383091886 0x53407583008d0b 0x1c1a075c86d056e))) (q (q (w 0x5365a1840b18d2 0x23b4488839701d5 0x2442075ccaf029a 0x3ac162814d8dea) (w 0x313c48a40eb9236 0x1b6416388910ace 0x3cc63586a9157a 0x3ae657891d01d6)) (q (w 0x249c15bc6eb1241 0x1ff442a488d8272 0x23b448882c5111a 0xc2465780eb0272) (w 0xca44778c471886 0xe4a075c685121a 0x3aa1c9c4cb184a 0x311c47689111d5a)))) (q (q (q (w 0x3ae34281391886 0xb1463585511231 0xc24486832911de 0x24746218c470792) (w 0x3ac48d814d0d0a 0x1a161d28a0a81d7 0x2b6a446c33f0b81 0xaf46bf80f30816)) (q (w 0x23be1ec800c9123 0x21ae45e8aef10d6 0x121a55ec1590a15 0x22c1bd80a7029e) (w 0x88a0a7c2bf073a 0x189c2338a0509da 0x24a438e890e8447 0x38dc5ce8968890f))) (q (q (w 0x1c1c0c187048e3b 0x2a3c68a89be95b7 0x2e762e1870895df 0x4e438e4cad9d1a) (w 0x2d605a807e995f 0x32ce4bb83b912c5 0x347c656833f0fa1 0x32be6578eec995b)) (q (w 0x24d447f8b011331 0x1c72580c9891236 0x2532660cadb0d16 0x1202661c6ed1602) (w 0x1b843108cd98b16 0x339637a89b699c7 0x20842a48a0d12e9 0x30bc4b04821979a)))))))) (q (q (q (q (q (q (q (w 0x18b4317882112be 0x2972410cce30dc2 0x1b843168a0d982e 0x165428448219042) (w 0x2f363f987930a9e 0x2df40a6c14d1235 0x208460f8bcd08aa 0x1b84317862119c6)) (q (w 0x250c37a894c88ab 0x307c6718455179b 0x33944b344559042 0x1b843108ce308aa) (w 0x26aa22ac821183e 0x25d44a589191556 0x18bc22a89611266 0x208460f86e10c42))) (q (q (w 0x18b44108c1f109a 0x34b222acce30dc2 0x2e6c3c5865715ba 0xc340f583bf1a9a) (w 0x251c4c68995039a 0x2086497891512e2 0x3acc23dc47b0bf1 0x2b640f58b7d039a)) (q (w 0x1e3c51c8ab90f16 0x1b843178cab122b 0x2f024c6c05d19c6 0x263448784871726) (w 0x115402e88211b66 0x1b8431786210c5a 0x121e3c58add15b2 0x734186847b0429)))) (q (q (q (w 0x244c4a281eb16fa 0x28e455c878b15b2 0x2084243847b8f1e 0x1884316845500ba) (w 0x338c5f886e10c5e 0x2fc2243c45500ba 0x1bb448d498d99c6 0x1b8431783bf14a6)) (q (w 0x41f47da4aab99c6 0x249c2608a95183e 0x115402e862d1556 0x1b843178db30c42) (w 0x253c2ad8bfa9557 0x1b843178c17183e 0x208455589591586 0x1b8431786210c5a))) (q (q (w 0x115402e8487131a 0x6c60f901c9557 0x7ac1868aaf12b6 0x220c4618913128a) (w 0x2084243898d1556 0x1884316845500ba 0x26a243c6e10c5e 0x2744370862119c6)) (q (w 0x188422a805d090e 0x99c219409b8dc2 0x198c54d443384c2 0xac52e44558e3a) (w 0x26c671862d0e3a 0x1b843168a0d0dc2 0x26a243c09b10d2 0x2a846754821963a))))) (q (q (q (q (w 0x16824c6ca2b0db6 0x3532506c06d00d2 0x24d40f58313122a 0x25344db89bf12ee) (w 0x35347da4a2b9236 0x41dc0f58915152a 0x1b8431784411946 0x338c51583851bba)) (q (w 0xe16370862f0c42 0xc3423d8aaf0035 0x2514496844103d6 0xe1444188c31226) (w 0x28ac2d986e10c5e 0x1b84317862119c6 0x11ee3768a36870b 0x18b4292838518ba))) (q (q (w 0x158c47f45b38dc2 0xe1462e8ce30b66 0x30222d9cb1d070b 0xe147e685b30a4a) (w 0x1b843168ce30fca 0x18b4671884c870b 0x157c4c545b38dc2 0x18b447c85b3182e)) (q (w 0x60472347e58dc2 0xd1416283df0602 0x18bc2bc809b0f96 0x26243f28bf70dc2) (w 0xe1467186e10c5a 0x1bec55082c28af3 0x2c7462e809a8fcb 0x18b42a488fc8137)))) (q (q (q (w 0x15e402e85250dc2 0x330204dc3850136 0x18bc04d88b919c6 0x139422a43858dc2) (w 0x149468f8a0d1406 0xe1400686970e0e 0x26c45c8ce318aa 0x312a1c2c6e10c5e)) (q (w 0x115600680ef07a6 0x1c722bcca850135 0x26c671806518c6 0x15e46718cc291f3) (w 0x23e41c28525146e 0x314c370862f0c5a 0x261c4b0409b8136 0x338c1cc80df070b))) (q (q (w 0x1b84310862d1202 0x1b843168ce3109a 0x1b84671862f029a 0x338c5e78ce3179a) (w 0x240424340df8136 0x18b431080df133a 0x11ea06fc09b0dc2 0x1045568b0d00ba)) (q (w 0x24c47e38fe3064a 0x245c4ce894911f6 0x37c60f89851332 0x1b8431686210c5e) (w 0x2f3a020c09b19c6 0x19406fc09b19c6 0x106020866d0082 0x314c020414d9042)))))) (q (q (q (q (q (w 0x155c47f4041829a 0x338c62e86f5134e 0x3e620a6c5b30082 0x16cc0a6896118ba) (w 0x307c52e414d8082 0x1b84316814d182e 0x338c60f8afe829b 0x1760a6805d0136)) (q (w 0x35450382f51319 0x18845e785110dca 0x26c67186e10c5a 0x174020814d18ba) (w 0x37a020c04115c6 0x2d1c38e409b80ba 0x338c020805d0136 0x21e42748b8e8083))) (q (q (w 0x23840c181190c66 0x1762f38d330d36 0x29fa04dcdf112bd 0x157c48240d583ee) (w 0x12820a6c9c301bf 0x357c74942f58a32 0x355440185bd1c56 0x1c721ccc51d181e)) (q (w 0x36740e0847b8a32 0x1c241ec83d7001a 0x25343a3891a890f 0x26dc4cc8989126a) (w 0x37c4cf457991fe 0x30b40e285790de2 0xd546cc83d70e0e 0x17442e786e5001a)))) (q (q (q (w 0x1b6436a82f5090e 0x2a142888519181e 0x1f9206fc86b0732 0x2c4c23d43999672) (w 0x3ec2a1447b9bbe 0x11bc5c7448788de 0x1a8c00645799dae 0x12ec7c045b38d42)) (q (w 0x146c38485d10b9e 0x38b460a47478a3a 0x8a41ad4821981e 0x1c1c37086e5185a) (w 0x1b6436a85d1001a 0x1c243a380df181e 0x1c3c2758542909b 0x213404385cf01f6))) (q (q (w 0x2f3a3a3c51d0e8e 0x111e2888519088e 0x10406f847b0b69 0x111e28884470c3a) (w 0x16d62a182f90dc9 0x111c1ef8af10731 0x144406f87470082 0x3c147ca44478a32)) (q (w 0x21362de8e091b62 0x213476b84eb0b69 0x111c2de803d0e0a 0x303c06f847b0e8e) (w 0x21c59a40df8a36 0x18e2223c47309ba 0x56423dc5e50a02 0x13740d2847a89bb))))) (q (q (q (q (w 0x2af40d2447b8dc2 0x11ec02084dd8a16 0xd0c223854301f2 0x243223dc51b0dca) (w 0x244a3a3c92d0656 0x1d1e3a383250642 0x1d1c47b860f11e1 0x1b6436a825e8c1f)) (q (w 0x21360ba850a84bf 0x18841f7887989ba 0x23e659189e887df 0x14e407c8b8f09ba) (w 0x13763108c0f1722 0xfbc7f9846f0b69 0x303c23d86e109ba 0x21c24343ef81be))) (q (q (w 0x28dc28c8cc288f7 0x28da243c0df0a22 0x144428c86291986 0x137637083ef01be) (w 0x111c2a18fed01f5 0xfbc28e851b0c5e 0xfbc3f786e109ba 0x3ec470b8bfe87df)) (q (w 0x147460788211ce2 0x2e4424344478a32 0x303c36a88891ce2 0x12ec29a851d0a36) (w 0x18e41f785bb0b7e 0x8e452044878082 0x1b9411482398386 0x1b6436a848703e6)))) (q (q (q (w 0x16ec2df800d181e 0x142a114c6e107de 0x66e043819b0b7e 0xfbe0ef8f9d1e51) (w 0x1b5400682010471 0x66e0cd8c0f0db2 0xfbc0cd85bb08f5 0x2a14370851d0c72)) (q (w 0x10411486e506aa 0x37e06f8ae48337 0x66c06f85110609 0x5ea0cdcc5301bf) (w 0xefc71f42018496 0x14741a285d68453 0x16f438242398a22 0x24e44588ddc860b))) (q (q (w 0xd560208519126a 0x29040598fab1b99 0x1bbc78c837f0f9e 0x2cc52043ef877e) (w 0x734813838112de 0x144428c83ef20fa 0x2ce1aa86e50612 0x1b8402088b10c71)) (q (w 0x146405986f886ab 0x645b440b386aa 0x246c49386ef1222 0x2ce1aa85190166) (w 0x1f3c258837f1c7d 0x73435589530032 0x243c4ac829f0882 0x25244a289471252))))))) (q (q (q (q (q (q (w 0x12c11c85110166 0xd5406f86e50612 0xbd402083550466 0x37c64a85190336) (w 0x8e4599804a8167 0x37c60786d9068a 0x17fc0208ca88337 0x2ce06f8c950166)) (q (w 0x24d206fc0410d99 0x246c33a806514c6 0x2b409d42338de2 0xa2c67f837d0742) (w 0x37fc35680ad9c1e 0xf7c3e5870709da 0x28fc4c44239858a 0x19644d388b505eb))) (q (q (w 0x26dc3668ba317e6 0x3a1aac71d0de2 0x269c63e89890766 0x1654007ca3f156a) (w 0xd544cc8c95147a 0x2bbc11c86cd0616 0x1943788935136e 0xf3c1c943558e3a)) (q (w 0x298c48d43939422 0x24d44bb835507df 0x19436686f1136e 0x1c7457782cd0726) (w 0x11ee28b902286ab 0x1c1c50983b314a5 0x298c10886730ec6 0x2f4c4904487839a)))) (q (q (q (w 0xc2c02086cd15de 0x12ee38e80651276 0x1c1c1f085c31e6d 0x137638e8aef0e0a) (w 0xdc2285cf370e39 0x28fc4c7451d97de 0x142c13b8657116a 0x2fcc4d684dd0ce6)) (q (w 0x254c4cf84bb1746 0x10411c86f11396 0x11ee38e8aef08f6 0x26dc4a6867506a9) (w 0x2bbc11c86cd1372 0x25f21aac0410e3a 0xe4c1aa86f108f6 0xb36577871d059a))) (q (q (w 0x28441e784cb09c1 0x20d409d837886ab 0x37fc006828b184a 0xb34384870709da) (w 0xb3638e804115de 0x69400689e91d0d 0x269a0d2c3e307c2 0x23fc0d288030a9a)) (q (w 0xd5413b851d07da 0x414c17a43938082 0x2664119839306d2 0x8e44a689b70d9a) (w 0xd5437889770082 0x3a119c71d15de 0x26dc0208c95147a 0x26dc33a83ef129a))))) (q (q (q (q (w 0xd544bb830b0d9a 0x2bbc0208239129a 0x1c7403286f1126a 0x3e11985950466) (w 0xa7c0f5830b090d 0x325451e860a8467 0x16541b482331242 0xd544be80410d9a)) (q (w 0x1c74032893b15de 0x267c64a814c8727 0x1c7411c89530726 0x3c57789cb0082) (w 0xfb40d282cc829b 0x24840a682770a3a 0x19449d86cd0466 0x8e44a9835512fa))) (q (q (w 0x2bbc4e580410e3a 0x28845cf400f801e 0x26240a6c29f0cb2 0x25dc032893518b2) (w 0x320d2c3551236 0x2bb40da82cd87c6 0x23440d241b58e12 0x10436681a59372)) (q (w 0x6d41f085c306d2 0xe4e38e8aef001e 0x1bec32b909700f9 0xa7c0e68e3f06fe) (w 0x31646328c951242 0x254c4be830b0c16 0xda41c986f11276 0xecc1ef83e10b86)))) (q (q (q (w 0x104366835500ca 0x2bbc00781b51626 0x153c4c743558e3a 0x2c4c4d6836918b2) (w 0xd5471285c30de2 0x1c74577800f036a 0x38942e18369034a 0x3c36681b506aa)) (q (w 0x3e38e8aef0082 0x3c09c80831dd9 0x6962368c06801f 0x6d62f485eb00fd) (w 0x7721aac55312c1 0x1240c68b5b04ca 0x18a41a18be30c96 0x6361118aea8093))) (q (q (w 0x6320eec0d11a75 0x119c08a8b8d181e 0x3a0429d8b90822b 0xb1c16485208447) (w 0x31bc0c187a914d2 0x88a1b4c9f308de 0x1b5c3d442238d52 0x11bc111818306d2)) (q (w 0x88e1a28c6f13e6 0x88c36c8b27181d 0x11d2111c34501e6 0xda64ed8f6b0106) (w 0x6d430680ed0a81 0x3b60768e5c836b 0x6363138c9d031a 0xda409c8b131bdd)))))) (q (q (q (q (q (w 0x46427287a08727 0x17456d83e10812 0x1a6c6998f5111c2 0x34cc1ef83ef8bce) (w 0x4e41c98def001e 0x22e46f7439386c6 0xda409c83630726 0xe4e2cf8a3486d3)) (q (w 0x2c7449e4409960a 0x72458a81ca88eb 0x7447241c9863e 0x1ccc3fc872d0bee) (w 0x3aca0e5c8e310be 0x2ae422984c3007e 0x28d43c18a731862 0x72c09f8c8d0182))) (q (q (w 0x18f420489a10886 0x10dc0e6831f08ee 0x238c451835f0036 0x20c06f81eb0392) (w 0x40c62e895518f6 0x25fc1688369139a 0x314c23a8bef1246 0x37e1868c74807f)) (q (w 0x32a20e4c0d11e39 0xfe64a803f06d2 0x3b420e5cb47001d 0xd140258bbd02ae) (w 0x3446f3415781e6 0x11d61418e5886d3 0x31e223dc0cd1bcd 0x6f636b8303037a)))) (q (q (q (w 0x132c50c8a430b41 0x1bec0ae8fd104da 0x1a7459e4487874e 0xb2c62d44bb801a) (w 0x12ee2bd84ba89bb 0x11d620c84750825 0x1c2438386a30b85 0xf8c1f088d88a17)) (q (w 0xf9c46c450b8a16 0x1a8447745219b3e 0x14d66cc87050e12 0x27e229ccc3d0a79) (w 0x367c2e0454d808a 0x17442e788208af7 0x1c122dac5430a82 0x4c07e45c191f2))) (q (q (w 0x3ee00980fa81fb 0x4ea009c0130275 0x5406c413b802a 0x27604e807e802b) (w 0x1fa058c0b100fd 0x29c03f40d98592 0xb2628b807e814f 0x1fa055c0ab00fd)) (q (w 0x2a403f40af815e 0x4de09b807e8153 0x1fa063c0c700fd 0x31403f40c98192) (w 0x3de07b807e818b 0x1fa099c13300fd 0x32c03f412f825e 0x32e16380d880ff))))) (q (q (q (q (w 0x32a06cc5150591 0x1a6c5d842c993e2 0x4615e80108a2b 0x29c228bc2c51061) (w 0x303c80545d78272 0xcce28d83328c17 0xdca306c2bd18cd 0xb1c59943738266)) (q (w 0x18be28d8bf88c53 0x14e2325ca4713c9 0xba403145398a36 0x1aa60be87ae80c7) (w 0x3d4a355c30b153d 0x10463e46cd8196 0x8a618582288df3 0x2122082c3190209))) (q (q (w 0x4e411c47a98272 0x55e11181568473 0x393a12ac05904a9 0x17ac7bf47af8302) (w 0x71c61948318bd2 0x2e72424c5f70bea 0xb5a290c5211b3e 0xd040d5485f817a)) (q (w 0x16fc0788ad29113 0x22d6620896e9163 0x18c4369866f1431 0x1042369c2b30a0e) (w 0x398245cc3d50676 0x2aa445c8b0902e6 0x23d20b9c2b307aa 0x7e45a548b98ad6)))) (q (q (q (w 0x23666078d7f18de 0xc1a470c6ed12dd 0x3102472c1fd0592 0x10cc3e748ef8b16) (w 0x1a2c2cd8a410b32 0x1b12219c1390cc6 0x4e452082611d0e 0x21243ad45998f9e)) (q (w 0x40d420180e30326 0x284c39280e514ae 0x202c40b81cf15b2 0x176c36f8b8b101a) (w 0xc2c41f88bf10fe 0x165440f895e81cb 0x25b47a8851d11ea 0x24ac012891101ca))) (q (q (w 0x1f3c1bf896b0216 0xecc4b085211286 0x4fc38287070b7a 0x256c2cc86571086) (w 0x161c62040258866 0x1cec22b871081cb 0x278c30181610fc2 0x1eec0e380bd0c02)) (q (w 0x1a8413c825312ce 0xdfc339869b0d46 0x1c9464687cf004a 0x205c56c8add1472) (w 0x21fc36f880d1026 0x250c185883f117e 0x256c085892b0a42 0x25bc015843312d6))))))))) (q (q (q (q (q (q (q (q (w 0x64e2ca895f01ca 0x298c47a8c951221 0x259c339895f103e 0x25b47a880250b2a) (w 0x25ac4a1892b0326 0x25bc21985210216 0x32bc015895b01ca 0x64e3188bc8804b)) (q (w 0x14760d1833d082d 0x250c5f782331221 0x259c01388b518ba 0x23d2013c96b0bb6) (w 0x1b164ae856306e2 0x1b123adc02512c9 0x37c2362c95f0082 0x257c0128965163a))) (q (q (w 0x256c013809a8f77 0x24ac01289650082 0x9c0aa907a804f 0x257c36280250f76) (w 0x2594629809a804f 0x1fac19c89428137 0x19d432c89111b9a 0xe623ddc95b12d2)) (q (w 0x26c37287bb158e 0x1044b58025004e 0x22d4362848112ce 0x258c2c580278902) (w 0x2b544fd409b91c2 0x4121cccc530bb6 0x2a145cf894303d6 0x24ac6da8b4712d2)))) (q (q (q (w 0x23d41cc896b15be 0x259c488802718a6 0xe6671a8392820b 0x1b943dd810306b6) (w 0x2bc41aa46c592d6 0x26c37287bb0d8a 0x414013896b12ce 0xe4c56e89068137)) (q (w 0x24ac6da84ab0eca 0x2c7418487bb1286 0x26c47a86e518ba 0x4144ad8967004e) (w 0x26e3ad804112d6 0x3e6a082cdab175d 0x26c51f895d192a 0x9e04d8027147a))) (q (q (w 0x3f204dc4671631 0x80c17f8a7902fe 0x113207ec339057a 0x11f44fd4355898e) (w 0x9c359855312c2 0x25aa226c8f512ca 0x1b94614844d0082 0xfba226cb1d004a)) (q (w 0x25bc0a689691bbe 0x24ac020896b11de 0x9c1b18911089a 0x944b2895b12ba) (w 0x31740138c5918a6 0x11f63138618889b 0x25942b48c5912b9 0x165422688f5004e))))) (q (q (q (q (w 0x1134845895e889b 0x1b84012862712ca 0xf5402e4027804e 0x12202ecddf1a66) (w 0x68c517404989ee 0x12ae3158274889b 0x17f2263cd9105fd 0x13de39787e1039e)) (q (w 0x4ea2fec1d705c9 0x4a362cf8d02f2 0x359a0bcc6c502f2 0x13fc36446c58d22) (w 0xf4c006475b8c46 0x112c29747bb87a2 0x1b544fa8c0e8fd7 0x3c407682f6903f))) (q (q (w 0x3b640f85410a7a 0x3217bc81f0a81 0x3241fc5bb0b7e 0x17a430f48b58506) (w 0x23865c780f705fa 0x299447ac5c30e09 0x117c2248cee91f3 0x23f6064811e91f7)) (q (w 0x3462480c1cd1559 0x16fc6944907866e 0x244e2dd8dda921b 0x3a5a48ac34d03b9) (w 0x3762490cac11bb6 0x1146c681f31d92 0x1c220f9c2a9010a 0x17a407b4923859a)))) (q (q (q (w 0x256e3778026927b 0x315a285c50b001d 0x22145a980ab1cb6 0x19ac35640ab8db6) (w 0x1c1443c8a4118b2 0x247c0208b1d0b86 0x19456f8ae30c66 0x2b6c821800c90f3)) (q (w 0xf842e149699d0e 0x16624bec7070e0a 0x166600787cf184a 0x37fc7828c5d0b81) (w 0x8cc49a45c19b2e 0x2b9c4db894d1236 0x17042908c7b0dea 0x28fc43c850b004e))) (q (q (w 0xa4409c8ad518b2 0x365a285c5990e12 0x3164384840d09fa 0x142c29a86e515aa) (w 0x1a8c007440d8b32 0x1664206850b8b86 0x14d609d84dc881b 0x21322e0cb17001d)) (q (w 0x1a84007484d810e 0xa442e0884d001a 0x142c20685990e12 0x1a04851440d8b32) (w 0x9dc83a80268a17 0x166620689830cae 0x10d621a85bb0959 0x3cf423684cb0a7a)))))) (q (q (q (q (q (w 0x1f3c2c382771ef6 0x1d74440837f12de 0x166464c87e90f0e 0x250449381cd134a) (w 0x314c2068983132a 0xc2464a85db0166 0x312421a45998dca 0x6479e846d0a7a)) (q (w 0x256c13b80831ef6 0xdc40da85950b32 0x20e2ed80b30dc2 0x2362059c6d50369) (w 0x2c7404141b58c52 0x8061008c0e8107 0x1a9c1b8c5c31245 0x24fa21ac97d0d4a))) (q (q (w 0xf8456045998aca 0x1ac22e0c7050e0e 0x23c42cc89310b2a 0x9c22ccc7ef127e) (w 0x11d416f4271857a 0x16ec006475d874e 0x3cc4868c711a46 0x21e63158b5a8fdf)) (q (w 0x3482a81f92091 0x161c81649238f76 0x139432a497f8272 0x3fcc5968e71130b) (w 0x31ac63c81bd0496 0x27420dec2c501e6 0x27040ee498b9de6 0xe0471f41dd86a2)))) (q (q (q (w 0x254c39e8944931b 0x26ec33b89b88e7b 0x17a42f5807e8cef 0x22404285d880ff) (w 0xf741ed800c931f 0x6400749c186ea 0x314420480249397 0x12a24e6c00f081a)) (q (w 0x139e327865309ce 0x3c00c8cd9150d 0x314401349e598b2 0xaf407e80aa93e3) (w 0x8dc3cb40ab8672 0xec41cd82510282 0x140ad87590ee6 0x38c0c3811d0e22))) (q (q (w 0x78c0f383ff01ba 0x256425889b31b6e 0x8444858c5d0106 0x1e543d18439161e) (w 0x2b7452d8ab91426 0xc7c44087830efa 0xdfc4a0829f039a 0x1f3c60080271306)) (q (w 0x219c45580190056 0x2654493804b0bb6 0x1acc007863d13ca 0x1402089da800b) (w 0x1455389c8800b 0x147744083932a 0x9c258898c81c7 0x256418681cd0812))))) (q (q (q (q (w 0xa7c0078b1d1282 0x314c4c1804113b6 0x37c64540fd924e 0x37e0f5830d039a) (w 0x20c07180fd1349 0x3a041c08318ba 0x3462071c0830696 0x12042c480d11622)) (q (w 0x1944f840fd86a2 0x38c44ed40fd81fa 0x1e343d281418082 0x242c03284c10962) (w 0x27244938ae301fa 0x3f60718983000a 0x1e9458e81411215 0xafc26084b10f1a))) (q (q (w 0x38c4c180fd057a 0x316400289c9124e 0x316404140e38106 0x50626e86da81fb) (w 0xc944c18c531215 0xecc61d41e3863e 0x250454284df17da 0x79e00780fd01c6)) (q (w 0x1d9411bc52710b1 0x25647da81eb0422 0x249c14f8941039a 0xd140de8ec484a3) (w 0x31cc0f3898304a2 0x3c0f18c511e66 0x2504041804113b6 0x26944e8892701c6)))) (q (q (q (w 0x3f424080051392 0x9a0f1c1cb0107 0x3c3c388810812 0x250404181e31306) (w 0x14ba0f3c92701c6 0xdec61085ef014e 0x90c60889c116a2 0x144764251858a)) (q (w 0xe7c128400581c6 0x362128c59f1486 0x37c33986d51ae2 0x9c12889591786) (w 0x17e432b8437000a 0x79c3f487f31782 0x276c007829f0b16 0x249c0718941039a))) (q (q (w 0x260c04180fd13a2 0x283a002c04103c6 0x56c037408395a2 0x17bc27340df84d6) (w 0x32429740e3802e 0x3e9c7c9830081fb 0x1cb42e3838c82b7 0x78e39b87330f3a)) (q (w 0x79e0e683270c82 0x18f4577897f1911 0x1024668425193ba 0x277412889d71392) (w 0x26942c58c5084a3 0x9444b789c92056 0x616464818484a3 0x14ba1a5c4dd06f5))))))) (q (q (q (q (q (q (w 0x31aa1cdc4491ac2 0x41e15e8d7f020e 0x3adc20b8c251ce9 0x170a155c2ab0346) (w 0xffe383870507ae 0xffc6aa86a10019 0x28fc45444399b32 0x13064e48005134a)) (q (w 0x13062608a3d0009 0x130626085810009 0x130626089cd0b0a 0x265400283591461) (w 0x28fc37284c1134a 0x179c6524005800a 0x137e160882c8983 0x15842aa8a291195))) (q (q (w 0x34251864c8a4f 0x184c1018205018e 0x393c18144a38bce 0x230a2c0c5e70c3e) (w 0x23c1bf83a7104a 0x232c06888ae8b0b 0x171e2ac854b0b13 0x32744588f87181d)) (q (w 0x157408888c711ae 0x179c46580a50ac2 0x184e2e388cf0dba 0x231c5418a9117ad) (w 0x184c06888af0ada 0xb7c2e388cf052a 0x78410688190bce 0x714048808d042e)))) (q (q (q (w 0x22c446b461384f6 0x231c4658e2d0aba 0x149c5148b530386 0x233c14a8a45181e) (w 0x184c16d85e70b8e 0x784106881905d2 0x714048808d042e 0x1ebc2a041c384f6)) (q (w 0xb6e236861f0a7a 0x1b6416085c7119e 0x83440c85e70386 0x244046821703c2) (w 0xb6e2f382da8387 0x232c174c4490a5d 0x233c2aa854b118e 0xb6e36c82c105b6))) (q (q (w 0x184e36f8ac9214d 0x22bc05285591451 0x291430988c30692 0xb6c17282e306fe) (w 0x7840e281c30dba 0x23440c821704f6 0x22ba0e1c20d0122 0x15542b688cf1afe)) (q (w 0x393a16dc623118e 0x29430f8a7d01f2 0x19062f38d7f08ce 0x15642e38f1d115d) (w 0x18ec36e8641119e 0x7840e288bb05b6 0x206410b827b0386 0x1b7436f88131572))))) (q (q (q (q (w 0x70e1068091011a 0x230c2048881117d 0x235c2ad88cb168e 0x193c1308a4085b7) (w 0x338436186730cae 0xb6c3e780910126 0x1d9457e8add1002 0x238c2f388b71032)) (q (w 0x239c31388c70c42 0x22ba16dc20d0386 0x156c2b488cb03ba 0x188656f8c0111ae) (w 0xb6a320cb871175 0x189c463804b0c42 0x70e10681c311ce 0x232a16dcea7119d))) (q (q (w 0x2d1c310c8cf0a8e 0x22ec45788c30446 0x70c1868325063e 0x210c53b475991ae) (w 0x22bc46183a50efb 0xc6610683190626 0x2d1c6f3815d1401 0x88c3104787874e)) (q (w 0x230c19588af03ba 0x22ec6f688d70f0e 0x12c3ac88b70632 0x12e0e1820d0c4e) (w 0x128c2c086111c05 0xb7c421840b177e 0xe9c6f383a5057a 0x230c45788bb116e)))) (q (q (q (w 0xcb4198831b064e 0x70c18485e7041a 0x31746d988b683bb 0xac60088c30c1e) (w 0x70c0ee88e70096 0x1da466f404b841a 0x77647383270387 0x12e415a88651021)) (q (w 0x1b2c364866704fe 0x1a24331864f0c9a 0xad6025820d0bce 0xc666708aa3042d) (w 0x1b7c4098bdb1572 0x179c048808d065a 0x102e15a88e30096 0x22ec45b847b0ef9))) (q (q (w 0xcc418d8327115e 0x195c2c286fa88f7 0x1c943618ce11032 0x204c40b8bdb1572) (w 0x102c461847b0dbe 0x238c10680910126 0x157c457440b856a 0xac1ab88cb11ae)) (q (w 0x2f8223dc6e9168e 0x2dcc30b864d10aa 0x338445f86570ce6 0x2b7440088810d86) (w 0x22dc40c876515fa 0x179c10680910126 0x11ec46182b511c6 0x128e025840b11ce)))))) (q (q (q (q (q (w 0x10140e283b50c81 0x201c57e872504f6 0x1bec32b86c31002 0x22fc048808f0126) (w 0x2f6c18c44b980ca 0x2343d287a715fa 0xc6602585e70122 0xc64853837f0971)) (q (w 0x230c15a88e30946 0x12c20588e708f6 0x12c20588e7163e 0x1b7c544827a8097) (w 0x206218cc327056b 0xb6c457440b9512 0x15ac2a888cb118e 0x235c16dc55d0ace))) (q (q (w 0x128e2c983a288f7 0xdfc1d386131185 0x16222c0c2e50973 0x234a2c2c5610ada) (w 0x157446b809b0de2 0x171c46780d11196 0x2a0a2c4c585118e 0x22bc052810d01ba)) (q (w 0x1b7c40a874f0b12 0x171c4678585118e 0x2340478581016e 0x134038804b034e) (w 0x13c03a805100e6 0x3904463410d8dba 0x235c2e38585119e 0x22bc171858185b6)))) (q (q (q (w 0xcb419888bb1186 0x434171c3090636 0x43400788e6821b 0x12c007410d8096) (w 0x77645b81dd0b13 0x1bac475410d821a 0x22bc2c08de68b8f 0xcb419888bb1186)) (q (w 0x4340e282b50636 0x22da15ac58911ce 0x4340e282b50632 0x22ea086c58911ce) (w 0xc9c18d88b7057a 0x12c15f8cae856b 0x23aa025c1dd021a 0xc342ee410d8dda))) (q (q (w 0x12c42b8091011a 0x13c03a804d00a2 0x22ea0eec07100e6 0x1bb4469431983d6) (w 0x23ac2c0c04b19b2 0x1bbc45f4589881a 0x2a143a388188bbb 0x22ec62e88af15c6)) (q (w 0x200457e8bbb1786 0x104471820d19c2 0x134028804b10ae 0x1c4039804f00ea) (w 0xdfc1848ece8c1f 0xe4c37288c3116e 0x3c0488b470732 0x183c33987070766))))) (q (q (q (q (w 0x2a6a308c58111d6 0x1b425e865106ca 0x1dd432b86fb0586 0x1c1c38285a30c22) (w 0x24c3078673001e 0x1044718091011e 0x23ac09c858911ae 0x157c46545818b02)) (q (w 0x239c19681c28b13 0xcdc809460f8b02 0x184c1bf861185be 0xaf42c088e7065a) (w 0xcb413d81c511ae 0x185e45b858111ce 0x239c55c88131ab5 0x185c18c46218b02))) (q (q (w 0xcb43078621042e 0x12c42b8091011a 0x13c03a804d00a2 0x1604473807100e6) (w 0x160416d88e68633 0x19cc03388ba8c1f 0x2f6c55c86c103ba 0x22dc19386df1026)) (q (w 0x235c18c88c30c1e 0x160447380910126 0x1bc40d3406791d6 0x19c590802b03bb) (w 0x1c40398075009a 0x1bea033c04f00a2 0x204c1bf8bdb0bf6 0x230c1968d5b0c26)))) (q (q (q (w 0x1604473809300ce 0x1d9480f879880cf 0x310c40c81eb039a 0x3f3465688b71176) (w 0x1604473820d011a 0x134028804b10ae 0x1c4039804f00ea 0x238c47588691196)) (q (w 0x1574473431980ce 0x232c18c88d70b02 0xc6603388e310d2 0x238c7e6866d2021) (w 0x19e2c088e700ce 0x230c196820d0815 0x19c2c088e70632 0xc64461832d0dbe))) (q (q (w 0x239a033c58111ce 0x3b320e1c5810386 0x184218cc2bd074e 0x22ec15e827b038a) (w 0x1604473821703d6 0x12c42b8091011a 0x13c03a804d00a2 0x22dc25c807100e6)) (q (w 0x1da42c088e70386 0x235a046c58111ce 0x70c45b808d1f9a 0x70e6868ce0811b) (w 0x160447388e30cfa 0x134028804b10ae 0x1c4039804f00ea 0x2d7a033c08d00ce)))))))) (q (q (q (q (q (q (w 0x6c4171408d858a 0x12c1068d7f020e 0xc9c45b82b50612 0xcc4457831b1176) (w 0x12e2c088e700ce 0x232c46b84a3120d 0x12c467854b0aa2 0x22dc45d88c3115e)) (q (w 0xc9c18d832d0662 0x16044738067056a 0xab40fa8f668097 0x11240378f7f00cf) (w 0xab47b341078896 0x6c42c9806e8363 0x297a10bcf7f03ea 0x85c6f5892309fa))) (q (q (w 0x22ec083c0ef020e 0x22dc0918311019e 0xe402281a317d6 0x155445788cb118e) (w 0x12c45985590a96 0x368c45b42178612 0x16ec194889d0f76 0x24344f9853d115e)) (q (w 0x12c459851b08be 0x9ee10b88cf0dba 0x22dc465859309bd 0x12c45983290aca) (w 0x22bc0228cda856b 0x12c459827b056a 0x22ba13dc217119e 0xc4418e88b70072)))) (q (q (q (w 0x12c459827b1176 0x165c2c98a5084f7 0x22ec18888b70b0a 0x158445788cb0fde) (w 0x9ec46385270ada 0x12c4598217119e 0x7646f542178612 0xad6465827b9af6)) (q (w 0xaf40da88cf0a96 0xc8c45788bb116e 0x85c461832f062e 0x85e184804b1166) (w 0xb8e6bd81d501b1 0x11ea205c5dd11d5 0x117c47e447b842e 0x18a460789f3008a))) (q (q (w 0x233c46388cb01e6 0x22ec2a885670aba 0x22dc1948311115e 0xc2402588b308f6) (w 0x6aa23dc21711ae 0x233c46388cb05c6 0xaf42a885670aba 0xc8c45788bb116e)) (q (w 0x11ec461832f062e 0x22cc184821711ae 0x6ac46342178096 0x235c60782db0ace) (w 0x22cc19a81b50c52 0xad446b41b58096 0x6d446785510a96 0x6d615e804b1166))))) (q (q (q (q (w 0x235c15ac5951195 0x6d4457856b0aca 0x14f40ea8c0e836b 0x1eea16dc4631a4a) (w 0x385453e8c7109d2 0x233c465901301e6 0x12c45985510aba 0xf241ea840a88f7)) (q (w 0x159472588ca8817 0x22bc07c81f91696 0x385418082ff1ada 0x41a251c04b1166) (w 0x1145f58a23019e 0x22bc46588c70346 0x233c2ac854b0aaa 0x11ec46b840b0946))) (q (q (w 0x41e02588b30676 0x37ac2c9886520a9 0x152c45788cb0346 0x12c459833b0ab2) (w 0x3a3c6918b4a8817 0x11ee19d80f31662 0x231c22488ad0735 0x22bc2b2856d1196)) (q (w 0x102c23d88ce8737 0xe6c163804b1166 0xb1e0da86d90196 0x158446787ef1195) (w 0xbec5f588c70aaa 0xe6c02588b3058e 0xb1e0da86d90196 0x159c4678c4f118d)))) (q (q (q (w 0xe6c16388d70aa2 0x41c06586d9036a 0x6d637981a6820f 0x233c1a085110355) (w 0x154445788c71196 0x235c2b585670aba 0x41e083804b1166 0x303c63785bd0219)) (q (w 0xd04673862911a6 0xb1e083804b1166 0xad217dc595020d 0x41c16388af0aca) (w 0xad610b86de820f 0x233c2a582fb1195 0x4bc0374107820e 0x3c4c5648f40858f))) (q (q (w 0xe6e1a98d8c85f7 0x41c45d821705f5 0x102e2b088ca85f7 0x11ee59086f5117d) (w 0x25c5a2844f0829 0x238a04bc6310566 0x204c5ed80970d86 0x23ac37d8657056a)) (q (w 0x22cc04880930dde 0x1bd459040978096 0x204c5ed8ce10cfa 0x1412251c2170dbe) (w 0x238c31882b31416 0xeac02588b30946 0xe6a04bc09710ca 0x1b4c5d9439b8566)))))) (q (q (q (q (q (w 0x22cc1cd88af10d2 0x359c47544a38096 0x2f6c36086730cfa 0x128c47186df1026) (w 0x2440498097117e 0x290c8084097842e 0xdfc46f8b030486 0x429c33986750cae)) (q (w 0x2f6c39286c10d86 0xed44098817117e 0x24c17d86df0766 0x41c45d82170122) (w 0x25f2251c8e31186 0x23ac5ed86c10ce6 0xed41df8813117e 0x24404982fb0dbe))) (q (q (w 0x128c08388bb042e 0xdc2251c8c311c6 0xdc647c8a650d2e 0xdc445f84330369) (w 0x1c4028804d009e 0x6d6251807500e6 0x23ac25cc3bf05f5 0x230c08388bb036a)) (q (w 0x41c25c88ba836b 0xa4c1a6822c8973 0x24840f982a90d32 0x233c514804511f6) (w 0x232c2b58551115e 0x1c9420283b30aba 0x85c048808f102e 0x12c45984a30c62)))) (q (q (q (w 0x6d446b84b911d6 0x25e15a80971186 0x18ac3488bc911e9 0x2bec0d385c70a0e) (w 0x22cc04b88db0c56 0x1cc02680710096 0x6d6027807500a2 0x69c40986591ca1)) (q (w 0x13c30c85e70dbe 0x1c4028804d0126 0x85c048807500e6 0x22cc04b88db0c56) (w 0x85c0e140938096 0x238c04986730387 0xdcc2ee4093836a 0x1a543488a1d11d6))) (q (q (w 0x17a433981c311c6 0x119c36a85e70bd6 0x15444678a7f1cae 0x25c46d809311ae) (w 0x231a049c04b1166 0x101204bc0930ace 0x85c048808f077e 0x32048c1071176)) (q (w 0x102c46341b58a02 0x25c46b85950126 0x85c53587068127 0x24c0f081071176) (w 0x22ec5928092812f 0x23ac37f8217020e 0x284c0e18673012e 0x70e10b86df1016))))) (q (w 0x6843688b6b0369 0x65407a81848343 0x39a426e812f079a 0x235c2a888cf034a) (w 0xb641ca806f0342 0x179c04981f703f6 0xacc3328c7f0d12 0x61602588b30c4a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,51176981748309780735517639422895063044),(2,17047691390),(3,13691756725),(4,7121298996997744017558),(5,8892344063958369771673),(6,13825851550),(7,2040042),(8,968378385771700377),(9,981874339568910491),(10,954870335467126933),(12,15772426427),(13,255036201971791824994812690438),(14,145140366901257),(16,25692219556204164505796614),(18,15101018170),(19,16711630906),(20,11806208974138999431207),(21,15772426433),(22,1053952271551668296),(27,15839174829),(28,905329640121639065),(29,136903896236219),(30,140202833797295),(31,136905305038960),(32,2040049),(33,12396644407632502292552),(35,11275534473),(36,75264155635162100826185880),(37,335889),(45,15089778950057228369924),(46,9408897950512930308279),(47,130307900055741),(48,3449189),(49,140203236450487),(50,16711639221),(51,58337460022478833701904520),(55,13691617436),(59,14942214005766452543494),(60,124258908332215),(61,1148520721598955670),(62,13577312604387119996969),(63,1040456322788008085),(64,115461271192207011437330494),(65,11843102461736662786086),(69,102816485245076),(70,869297544769233062),(72,1441221707867627537),(73,11141062673),(74,6936804533563573993620),(75,1396256088190296081),(76,594269254085536595229594140808),(77,1040455223679312073),(78,13020446739),(81,1878015339741216787),(82,1117019715409453208),(83,106663500800149),(84,106664641708181),(85,5050891987919620750803703489167512),(86,42373990401343590016781148455217520798),(87,106664641708183),(88,116011497177239),(89,1049465722005807257),(90,63475763668198435427893396),(97,14647093112288856678418),(98,873787398689071253),(99,873797844385079445),(100,959373384130699413),(101,13020618931),(106,8523413693780588830883),(107,116558635663509),(108,14295916706),(109,116560313385109),(111,112162870960277),(113,8707921668563799457955),(114,15101018239),(115,10256777031044749778962),(116,4706088541220902511881684694409369),(117,810740300024061992),(118,8560329699925943459993),(122,968380583385489559),(123,968380584794800279),(125,819744752983539863),(126,7859258839087176761497),(127,1148545463832142019),(128,909835989534924979),(130,1148539965200310423),(131,12281913361),(132,1148548761762881719),(133,1925301),(134,17046396945),(137,968380035307593881),(138,616564265785021177927317250216),(140,1008928926440472734),(141,8781690621113876734121),(151,873801142919995547),(153,873801142920011931),(155,986394983572717723),(156,2089179),(157,981891931754954907),(158,8043699248328822980763),(160,124258908389563),(162,96717644530285398955630619),(165,15827576648814569930772),(166,34156102444234348421357609),(167,981887535252062372),(170,140203504885953),(171,5050874653434450910525082240876697),(173,69823066997088299727077529),(178,1396146674501689375),(185,631422266081186361973753061528),(188,119857237680279),(189,628931575333132726761755623594),(194,72846451641933680610320401),(196,1080969476504428716),(198,9187518998432873783449),(201,9408924959464767217833),(205,9187446938639141363892),(210,1071984270166909123),(211,579387977797812130688010534940),(212,1008911880453079196),(213,4543792128910888874160349630505113),(215,1342130966160039973),(216,58337459977440638203617416),(221,1071983719001669795),(222,4766935774263393062232304699900057),(224,140202632290491),(225,8121098257),(228,959367338091905177),(229,16711852225),(232,10773132750418941878306),(237,94569275629730),(238,579383444325988575828605386780),(239,98967590600869),(241,221503818843612977563841553227363353740928805626839044),(243,266417865569217863180886218741043876209406529759215620),(244,1148547113099509926),(247,11437445232199427612719),(248,10847144907794660253730),(256,42207755764805931921340195514508263598),(259,819750800968704162),(260,1035923583082487970),(261,1035927981531652258),(267,8120639505),(269,596757225156414555084433989785),(270,136354475966616),(271,954869236425367636),(272,576938395988393139866659250336),(273,1121523315238166681),(275,70427050282542497671717024),(276,38385793119740276307787812),(281,77073190428499767684669481),(283,15384967401379606208553),(284,9408920470160737263799),(285,9408686257138100986029),(287,846779545894019226),(290,1148544913472184495),(296,139654621560958),(297,544968544019193876),(298,7464808181607998797261232524099588),(300,10920747242002669969446),(301,1603450795893104685),(303,1121523314969731241),(312,1121499673590669460),(313,117655865040903),(314,136355080093915),(315,15839535291),(316,544968543952085028),(317,8301994199407677218969),(318,1396176911138742319),(330,8671010170416655884454),(331,58337459977440638203625608),(333,117658147291287),(334,18776927656597554358921924727409786884),(336,13872906412115916431444),(337,11216124826914795126824),(341,72846082603469414788882585),(347,128654135779368),(348,5172608730274814856774245351186568),(349,131956429430990),(352,13020602547),(353,1062972671993217228),(355,7527145383217088184475),(356,1040442027123564713),(358,1148531167496462510),(359,8670929088578986623156),(364,8892402629447102455981),(365,302206469128563479075290871228422291652759),(366,14093884489946221781047),(369,7859263334439393239193),(372,959382182841311380),(378,1121516165324816456),(379,8560329699925943459990),(381,66524816064529),(386,140203706294487),(394,9150269673678358126647),(396,106115154485412),(409,1044962122244219075),(415,140203907276975),(421,873801694353637530),(426,13423386818),(433,136904701190297),(436,959372835784401049),(439,70729171052474814881349786),(440,140203907621051),(449,118779765975004035110010884),(450,14362820694),(455,188185324230183448801647394820),(457,15772328124),(460,15772328117),(461,8892235973167320187033),(465,112163139592373),(466,869294245160394905),(470,6936804533563976671400),(471,131957100290205),(475,96717644530287048760139807),(477,1053937981793280162),(481,118477608298068373619736582),(482,136355147145435),(483,129206710657187),(501,1144019871287689398),(502,131957302050973),(503,77077692010596427929927848),(505,1144028117624897718),(511,140203706294465),(516,15772328123),(518,17114800353),(526,12027664488512367419461),(527,1486240109874995269),(529,4868352778576129051264676372455560),(530,119860593516741),(536,524942193923226597285644402839),(537,140203907703009),(538,140203236532411),(540,140203504967873),(546,11953868503918762827842),(547,71032620118606270661353630),(550,8892344059559786389657),(551,140201558548671),(552,1058449279075770522),(554,569514684872257055256409866393),(557,12027664488512367419458),(565,72544109475056877282312328),(568,2679077),(569,1035941177416278210),(570,72542670466868098660343968),(572,207264854622246),(573,12483280913),(574,9187550532427432140966),(575,96725429056287803458363437),(576,136904634491092),(577,8597196170324090609824),(579,106115020136597),(580,7121298993149453263001),(582,5030631862445380626379100524970136),(588,896282853212880934),(592,15034171488),(597,1117020815391006889),(600,1144019870952112191),(603,15495751454661412470852),(605,71032952232065437472727198),(607,71939757254718455763452074),(608,1085496718316462281),(610,4464607518426269229111),(611,70126220951325229083672742),(616,1657386792527847503),(617,122060220710935),(618,14462675234789779685392),(620,64987548177061670326337688),(621,123159329726664),(622,13020651699),(624,1121508470354854075),(627,71335294344911141041881258),(635,7870456373679777930733653311225860),(636,104466155479194),(644,767592345856569750032133455968),(645,118478899786350502980222982),(646,1080987069898670284),(647,819753549076562071),(649,1121516718034165913),(650,1148547663124029642),(651,1058448729051619482),(654,8301904132363267735705),(655,14698569890),(656,140203504967863),(657,981902380739748003),(661,117112149811363),(666,8043622687684577951899),(667,932356736383549611),(668,1148536115768615086),(678,7416415369282519769238),(698,1148544911861473443),(700,77077802691061419875950755),(701,1148547112696815799),(702,1053939631262097570),(708,116554742308881),(710,1085498367852232874),(716,7084369478403971285044),(729,140203773485214),(730,9408911463510231793814),(731,900819991233568822),(732,1144028117692047542),(736,140203706212539),(737,140202833862830),(741,111225344864155834132070433),(742,7084306412612870471737),(745,8523413693780588945577),(747,9408852905719825391799),(752,128657491222618),(766,6936791021115491508372),(769,886461786363329514319882158127),(770,1612420065150943270),(773,999917328266616994),(774,846777347407585433),(778,77077839584549566758142111),(782,1121519466746175657),(788,7932928714643200041113),(791,122060220735683),(793,1148531717319377078),(794,126456052408487),(803,140203706269759),(805,58035449914994360276951097),(813,195720251088973),(816,11363577185613537116185),(822,16174981301),(824,4464621033075925188664),(827,8855491117548680634458),(833,14093884491595690663998),(834,8892398102754710847641),(838,132507192090782),(839,7010586999661312336025),(842,132507192058014),(852,9408920470160737034395),(853,2398342472200383365140),(856,1008905282779029556),(866,1148550411634352315),(870,8670938104025383977143),(881,616563659809352239834249511062),(883,279803768539647832125214105625),(891,1769983929903431738),(892,77078208532950088920252606),(902,1148550411030372527),(904,14351864145614343290884),(905,1603343596932210761),(906,14499438098204019703812),(907,1148549312391405783),(908,14647012050793696116740),(909,14794631044877875544068),(910,15705260218),(911,15385543939646875410468),(912,96717644530288698296041501),(913,140203705983159),(914,3547457),(915,819750801170038951),(918,3252489),(919,14315015698961427202052),(920,14499483139698522718212),(921,14610163604140780027908),(922,14794640053176776130566),(923,14942204997467551956996),(924,1751969531393949754),(925,14351918195407746891782),(926,579413973540325053982940028982),(927,14610172612439680614406),(928,3383643),(929,3416379),(930,3416411),(932,3186967),(933,3252503),(936,3186971),(939,3186987),(941,8892402629997193978057),(942,72542670448852051554533536),(943,1612350795918270511),(947,9371950397727291424942),(949,3547433),(950,3219755),(951,3219787),(955,123159531028601),(956,3285297),(959,554663031731783739946193559688),(960,3449141),(964,2089281327771555914135819929124868),(966,3449143),(968,7416460405278793474198),(969,3547447),(975,93095331755526077289029685),(976,1071985917487964323),(980,631420452360492119442897518771),(981,20871847992),(984,14462634706242028232770),(985,3252551),(986,819754098429468729),(987,3187019),(988,981902373021237333),(989,113262651236535),(993,3416405),(994,3514709),(995,3383639),(996,188573156950054),(997,140202632241335),(998,130303403532450),(999,15772426428),(1000,1148531167496429742),(1004,3514721),(1005,9372022455321329320094),(1008,14315182367881767813124),(1009,1085495068512084144),(1010,71334888480509423072526516),(1013,959382183109795988),(1016,128657088569428),(1018,3416427),(1019,8892344075503443386521),(1020,277331515939561721611654660100),(1021,1116998272919437369),(1022,1058450378587521197),(1025,140202833797310),(1026,1067452629435916436),(1028,4686017990756586233911),(1031,7121289990348714778777),(1032,16175161532),(1037,72544257098550713670836428),(1038,954863184681639990),(1039,8560329699926816112809),(1040,8781708643209840279710),(1041,3383679),(1044,846779546229661850),(1045,71335294362929935181734050),(1047,1148541614467588279),(1048,127008827957397),(1049,123156108132504),(1050,104466155389085),(1051,1008922876978339894),(1052,130307900022971),(1054,122610245099694),(1055,123710025162926),(1056,70125113921492577663877273),(1057,15906726044),(1058,1387168612372357156),(1060,65305546098163960627262069445190795268),(1062,8855450587355957158047),(1064,77077581330124838779936937),(1065,23892369444),(1066,1794220),(1067,569483248557709473859642834972),(1068,1878036782298505236),(1069,7416352313939464470676),(1070,1062978720179380399),(1071,11363577186163292930067),(1072,16175030465),(1074,13691789501),(1076,16174981313),(1077,140203236450497),(1078,106115422937242),(1080,31132238202054700417024041),(1082,93393688966275664114425881),(1084,69822882502625414641688712),(1086,96718234826097957422948393),(1088,1387144423317872681),(1090,6789217068525479542932),(1092,554662125111192489521459830937),(1094,1148550411231699127),(1096,69823546725029154662031513),(1098,1117015867252965428),(1100,136354475983000),(1104,136354475868312),(1106,15101042869),(1110,117112082825373),(1112,8523409190180961378457),(1114,113262516904094),(1116,837753101695590458),(1118,140203236270255),(1120,1612350796187099206),(1122,1607818056078630948),(1124,1004406083547447455),(1126,96717644530288698296016921),(1128,16711999657),(1130,981897980142665818),(1132,68010010277532835138257049),(1134,136354072559723),(1136,71939609631215274062962839),(1138,8523301090044801261718),(1140,1117009818529235050),(1142,1144037462735388731),(1143,14295711871),(1150,64382458059931005006037128),(1152,16926990855166239285886984),(1153,107603032030833776471711840),(1155,7859159752747676745881),(1158,1013428127752708255),(1161,1013428127954231497),(1162,554661519984109810914585419912),(1167,15839535285),(1168,77076954059766487835852953),(1182,8523418197379008184471),(1197,16711630975),(1204,140203706294455),(1213,819747499278868537),(1214,140203706294459),(1218,8781708649257959547050),(1219,14362001467),(1221,9371999958209550753903),(1223,1144036915530088623),(1240,33249260361445702042460196),(1248,7600905337914900496554),(1253,16711950523),(1257,140201558532283),(1263,136354475983060),(1264,123159665344633),(1265,881445952104505549421138804742),(1267,123159665246329),(1268,131406740709536),(1269,864791195288543289),(1270,1116998272918429749),(1271,56826228893425309376782393),(1273,968389381894627481),(1275,855787295844221085),(1278,15033172059),(1279,14462598659850004201478),(1280,1008926177527038108),(1281,140203907596495),(1282,1040453574143393993),(1284,869299194237984922),(1285,16175177884),(1287,11437274092115052650534),(1288,15839273147),(1289,3383607),(1290,3088695),(1291,1697891148137685030),(1293,1724175665335251888982071854546948),(1295,1062978719374139562),(1297,7416419872882147139732),(1298,1148548761293119647),(1299,544997684500004920),(1300,117112149319766),(1302,1008923978503716916),(1305,196828622020711),(1306,15772123292),(1308,3481959),(1309,8560329699926614810820),(1310,136903627808937),(1311,16711753897),(1312,1843372),(1313,1745068),(1314,129208120131762),(1316,1387190602604912676),(1317,9150593988936488075462),(1318,2941239),(1319,8818602135753762234527),(1321,11437445230550160171049),(1322,1053965472335077482),(1324,3456780219553411529659257967419328784758784004),(1325,3481957),(1328,61662153604879651886669980),(1331,8560311681679344820360),(1332,131404995747998),(1334,122060220833942),(1335,170436516577287),(1338,1878047777616207908),(1341,486421748863377449),(1342,118211795796118),(1343,8523413693780588830886),(1344,25300598820),(1345,1040449725718405270),(1349,17047437498),(1350,3088753),(1351,15705260159),(1353,2924853),(1355,206716306726965),(1356,824258248953872534),(1357,71939794188730202729169068),(1358,544966344794472468),(1360,923343489412317364),(1362,72846082535912671599206553),(1368,8043645207329901330495),(1369,140203907670206),(1371,9408924974860010840240),(1372,3481897),(1373,207265324654630),(1375,102266796236854),(1376,140202699579566),(1378,9371950397727291392174),(1381,544992184458739750),(1382,8781708643209840148667),(1383,3449209),(1385,1040453574143320214),(1387,8892402629444485013660),(1388,3416421),(1389,17114710175),(1390,3416373),(1391,16711688373),(1392,628945780359091657592909742250),(1393,16711606453),(1394,17047486560),(1396,113262516822174),(1398,140203236507855),(1399,17047568602),(1400,140203504885943),(1401,1148521271623344282),(1402,119859250716762),(1403,1612358493171146790),(1404,1612358493171146822),(1406,3449129),(1408,539805937576373744988202942519),(1409,71939794188723605458084010),(1411,58337681405931764070031520),(1413,128657222787158),(1417,140203236450491),(1421,100064014581814),(1422,16711590041),(1428,1071983720075411495),(1429,1058472920119468213),(1430,999917328669417622),(1431,1013428127551529110),(1434,8302034746648669962392),(1435,8892199942722308997289),(1437,9408924972110828871846),(1439,869295895300423828),(1440,8301904120816382165128),(1441,140202632290487),(1443,15772328129),(1444,9408879931715770310831),(1446,8892375605649106927791),(1447,14228693186),(1450,140202632339649),(1451,119860593516738),(1452,7121298996998348071081),(1454,11437373174605591011353),(1456,11437274093764252966950),(1457,14228742341),(1458,486424497843773481),(1459,1008926173499703381),(1462,8781690634857973596329),(1463,29231292870764793461557929665854694666255722397700),(1464,11363739320698083385380),(1466,11806208973589176557600),(1467,96717644530285399425548319),(1468,1144031967324389497),(1469,195720318197837),(1471,11437274092115052650518),(1472,927847638929727662),(1473,1076489519061647518),(1474,13577871053491706536009),(1476,28253716516),(1477,66527701696548),(1478,1044962120432017571),(1479,1071983718196240547),(1482,8523251547150365376681),(1483,13577312605488510672937),(1484,23891640325),(1487,1603343596931948585),(1488,1071985919434211494),(1490,1387139475112796180),(1491,89464679908407982143356936),(1492,195726290624553),(1493,1612349146650828835),(1494,7121289991998116544671),(1495,122060220833990),(1497,123159530381337),(1498,140202632290463),(1499,116560715538516),(1500,136353670561944),(1501,3449191),(1503,11476992165),(1505,1612349146650828841),(1506,71032730776550515221758147),(1507,71335294344911140572061869),(1509,24025817095),(1510,119859251167286),(1512,968391031162069145),(1514,17114316911),(1515,1040453574143418569),(1516,16711688361),(1517,3481969),(1518,7464719092842147810406290069848112),(1519,140203907539151),(1522,139652607950902),(1523,116560313409685),(1524,123156108107928),(1526,12953542765),(1530,128657088274516),(1534,855787295844245674),(1535,1058450378654703779),(1536,15772426421),(1537,945859288190328995),(1538,855787295844130979),(1541,122609372487854),(1542,1053958868621434964),(1543,14430134434),(1545,7527140881267734954138),(1546,8781708643209840279722),(1547,16175079611),(1548,1062978719843999914),(1549,9371954918371161129135),(1550,139650191024182),(1551,16174981307),(1553,12986944728737795022873),(1554,1941693),(1555,4464621033075992174633),(1557,846779546430947482),(1560,13691756731),(1562,3984960624771434192937),(1563,2292152470062705267505270049783812),(1564,1062978718233223331),(1567,13578415989046484197455),(1568,14631256191),(1569,819754099503210553),(1570,1693453527530406009),(1571,864790095776915513),(1574,3456766605433942619774236396733917710283571206),(1577,16711688345),(1578,140203907358895),(1580,16711999689),(1582,16711606425),(1583,72542670466868098928804000),(1584,96718234826099056934559785),(1585,132506923311285),(1588,1076483471210889374),(1589,7932955736791659724953),(1590,96718530190178667869995049),(1591,999917328870596761),(1592,999917329071923353),(1595,66527701671977),(1596,69520023853916902279889046),(1600,13134590733973505613865),(1601,1657386792662081613),(1602,104466155479210),(1603,1004408832393609375),(1606,11363577191111296720925),(1607,544996034964029478),(1608,767592345634749387456918249513),(1609,139653681676340),(1610,16711491737),(1611,828761847775830152),(1612,1603340846676647972),(1613,8892402629997260972201),(1614,1040449725517078678),(1615,8523364151435908800665),(1616,1085491218207932576),(1619,1008923977160761408),(1622,140203907621047),(1623,1917114),(1624,8855473099851636269140),(1625,8043645209528924586047),(1626,1144050659828088958),(1627,1080980466922553441),(1628,544969643530838054),(1629,544992183921860649),(1630,1697917539570991142),(1631,1333096279584350215),(1634,680110068347633719),(1635,96717644530288698228908057),(1636,72544109475046431921832072),(1637,9187550532427432255689),(1638,67706930276892741375017096),(1639,10256777031044749778965),(1641,96717644530288697490612249),(1642,13577312605488510672943),(1643,1116998264529788969),(1644,16711991515),(1646,64684320570944889677881480),(1657,7890624882221308542132586534797318),(1660,1148544913002586302),(1662,15033426016),(1663,1148521271623344298),(1664,1008923976691802293),(1667,9408879927317589729454),(1668,71637488735172821102379162),(1672,855786745484386458),(1674,139653681234011),(1676,7859159753297432559769),(1677,195720653479981),(1678,1008928924963709084),(1681,869295345141883030),(1683,8523265061247782371497),(1684,999917328870596767),(1685,1933373),(1689,140203505017022),(1691,136904768413849),(1692,1085498367852429514),(1693,67706930276891641863372936),(1696,8301904132363334844569),(1698,89464679908407982143356964),(1699,132506923311291),(1701,869299194237960362),(1702,11437553318590484504614),(1703,8191322758108666937497),(1705,544996034964021289),(1706,140202833617055),(1709,206716306726953),(1710,11216124833512066236456),(1714,16711590057),(1715,140203706032315),(1716,124258908332213),(1718,855785096552456355),(1719,7859159751647963676825),(1720,8781713157805590405283),(1721,9408807857626910466201),(1723,819753550150434983),(1724,11437553318590417379366),(1726,855786745887121574),(1727,968374537346662553),(1728,124259244089522),(1729,11363487116369903132708),(1730,11437553315291949621286),(1732,1044948926493917320),(1736,574474002033287802400930152614),(1739,8855513644349823500479),(1742,140203504885967),(1743,140203504623791),(1744,96718234826095758131191840),(1745,855784546662473897),(1749,140202632339607),(1752,7084410014100092207255),(1755,11437274092114985525270),(1758,1004412131129745566),(1760,873787398823288983),(1761,11437553315291882373142),(1763,9408767325230800994356),(1764,614082944839254345500363096233),(1765,1013431975909269657),(1768,102266661724212),(1769,9408708777335394623540),(1770,128654940790836),(1773,999917329072120009),(1774,139650057068596),(1775,140203505017047),(1776,1148544913472209071),(1777,963877533245440151),(1779,106115154485396),(1780,119860459299015),(1781,15101239468),(1785,981868288160776277),(1789,206716306726937),(1791,1080995317913796767),(1792,1144030863786229881),(1793,1071985919098437788),(1796,9408852905718080520344),(1804,118211795779732),(1807,7896071247043240837177),(1808,128657222492246),(1810,140203236245679),(1812,117660227166294),(1815,6789217068525546659901),(1817,1148544913472151727),(1819,14631256171),(1820,864791194214801465),(1822,136901614297225),(1823,19647332235249631598346276),(1825,8523224525002509721750),(1826,7527140876319328665753),(1831,1076489519061254295),(1833,1148549312122437783),(1834,9408879910273146044591),(1841,1040432131384615062),(1843,77077544364569200577241246),(1845,1040435979809628329),(1846,927847638929694901),(1852,8781690634858913095846),(1855,9408915964910835785879),(1858,9408663729243554046105),(1862,140203907334319),(1863,7932969250889076621465),(1864,1148541614467506329),(1866,968391031027835033),(1868,8523395679382683369625),(1870,968391030021103769),(1871,9408897951063156121801),(1873,1148547113099706558),(1874,1058458075168858268),(1875,7933059328929609195673),(1876,16174776493),(1877,16174719149),(1881,10920765254751643549704),(1882,117659959255191),(1884,123159665344664),(1885,107602220121856116385284149),(1886,139653681938516),(1889,71333744647247422305935524),(1892,968380583385440407),(1893,7859182273494592667801),(1895,19647332235249631598346281),(1898,136354475983048),(1900,1062978719843868847),(1902,13872915419314231648342),(1903,131957099847792),(1905,136353804877976),(1906,1148531167496462499),(1907,8523323606392395554974),(1909,1144037464883134590),(1916,6936791021115222990996),(1918,7121289991998519263407),(1920,9371765743541136859193),(1921,75264303276668684913254568),(1925,139654621249656),(1927,8707921659766834151599),(1929,206716306726967),(1934,824258248618221716),(1936,140202632274095),(1937,99517749035165),(1943,554657892357997149697965473940),(1949,14698455234),(1951,1144037464882528377),(1953,8707921672961711890605),(1957,1008916280177008698),(1960,140203505017057),(1963,11437229046221966090262),(1964,8781713157804248031390),(1968,1144046262788341919),(1970,9408902456310104449197),(1975,1062978719843958959),(1976,810731503931285556),(1979,128655075303478),(1980,5030513005693503166717893411012756),(1985,963862685744275496),(1986,9371810779537410564153),(1990,106663500800151),(1992,69521167673658758919635094),(2000,108205576281092440699232308),(2001,13208440776058034765862),(2004,4685981958109330333737),(2006,111225344855154132972478505),(2007,959372836052836505),(2011,7010587002960048496790),(2012,1040455773703495846),(2016,1085497267535339696),(2017,8892199941622730186912),(2018,8301904131263286288537),(2019,954862088324022309),(2020,1040455772025512107),(2022,16175079605),(2023,1080981572541415536),(2025,1053965471529771114),(2028,136354476024022),(2029,71335294173751263377039523),(2039,999917328266600627),(2041,927846539149631651),(2044,6863008542919232012345),(2045,810731503931039785),(2046,7822239241349198676025),(2047,7379517383580169338937),(2048,873798943896707223),(2049,963886881375723584),(2050,116560715833428),(2051,756688308402659385),(2055,123153826127957),(2058,102265856712744),(2063,15384967401379002228772),(2066,954852741670437013),(2071,1144024264971591765),(2073,71032730672951778725888163),(2074,11437526295343385714710),(2077,594278926303858354391889772680),(2078,8301940156211544694937),(2079,1008922877246775354),(2080,1008922877649428544),(2084,6973698017312745242760),(2085,1080992565644075062),(2090,58337681405931763935813792),(2092,631421964218832994419017760942),(2093,860288694569083016),(2095,846777347407716521),(2096,11437274093764252966934),(2098,11437841548966569091094),(2099,100617462063273),(2100,1008923975550148648),(2104,9150395774467387613225),(2119,1035951073960558694),(2122,139649251500072),(2125,13577312605488443564073),(2131,1441187618913452049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2173218 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbac47583b31565 0x85c0c288bf1b0a 0x24c0f081071176 0x24404b88ea830b) (w 0x284c34481851186 0x1b7c40b87251016 0x2460e188e3042e 0xdfc1d986631605)) (q (w 0x283c85382fb117e 0x1c944058a131176 0x70c47186df102e 0x323c33981070c6a) (w 0x24c0f0809110ae 0x1cc03a804d042e 0x246027805100e2 0x230c0e18d4711c5))) (q (q (w 0x361423d40918122 0x41c45d8091117e 0x202c509809303c2 0x323a048c2170dbe) (w 0x1b141e7885717aa 0x13404981e1042e 0x144038807300ea 0x82a0c2c8eb009e)) (q (w 0xdfc60281071d1a 0x24e0498217214e 0xecc0498691012d 0x23ac0c288c305f6) (w 0x24465788170e4a 0x202c50981c311c6 0x69c37582170dbe 0x1cc03a804d0122)))) (q (q (q (w 0x246027805100e2 0x22cc04888d111cd 0x2f6447340938096 0x25e02588b30122) (w 0x41e04886e511cd 0x22fc46b801903b9 0x2fc46986ab0b12 0x22ec51e88cb0902)) (q (w 0xd641a188b7115e 0x25c4618107069e 0x239c02588b3011e 0x13402880930122) (w 0x1c4039804f00ea 0x234c206810c809b 0x24447380930902 0x13c2a388d6809f))) (q (q (w 0x13e02688cb119e 0x22ca028c55311ad 0x244473804b192a 0x23ac20680508097) (w 0x239c02588af0dda 0x12e02688cf0122 0x13c025858b11a5 0x1365608e988097)) (q (w 0x13e0cb8dc10f21 0x1464dd80411379 0x142038c6311935 0x25b435988610dea) (w 0x198c37d8041072e 0x21c4e0817a80e7 0x12740374075810a 0x92c1218133025a))))) (q (q (q (q (w 0xf8c4648708811f 0x364441882e08123 0x7f473583351cc6 0x2d9c4cc4093857a) (w 0x2ac2188c78812f 0x2ae19c86d90daa 0x188c5a682831565 0x220c629886e820f)) (q (w 0x21cc7598cbf064a 0x225a086c033005e 0xd4299412d8a9e 0xd47d1417b8062) (w 0x10445141858066 0x6862ff8cd8832b 0x222a0d3c32310ed 0x684453858b0a96))) (q (q (w 0x15442ca88968343 0x6d629882731116 0x1694002840d112d 0x1f2429941c38b62) (w 0xd40da88a70386 0x68444980330062 0x6d6377887e8343 0xd433e8cbd0dbd)) (q (w 0xd456541c38066 0x7ce45381dd8066 0x204c105ca391795 0x8b62ae8896842f) (w 0x225a141c567110d 0x11a42b5853d0b76 0x3e40068c0f01ee 0x223c1808da31ada)))) (q (q (q (w 0xa4e19a82bd0342 0x39b4565832f1105 0x225c443888b1226 0xd42b5856d0aca) (w 0xa4c0d0888f0066 0x21dc19481dc8527 0x2b2a149c86f0526 0x21bc14988730662)) (q (w 0x69a149c033006a 0x1eec57488831afe 0x3a3c140851c834f 0x340d380110c96) (w 0xa060d0888f01e6 0x4842f284850a85 0x2cbc14081990b7e 0xc240d0888f01e6))) (q (q (w 0x31ac0c181a68333 0x2f4422f84630196 0x225c2ae888b18e2 0x223c0ee83090332) (w 0x2b2a0ccc2930342 0x31c448685bb0502 0x158444b888b1452 0xd40cc88870ace)) (q (w 0x68444782930066 0x69e1a086288333 0x220c43983911549 0xc4418b831b10ee) (w 0x370c43f86df0612 0xc4105878f1026 0x82e0cc887b0066 0x220c43980390505)))))) (q (q (q (q (q (w 0xc4418b831b10ee 0x21ec105889703ba 0xc740ee420b8332 0x66443d820b10de) (w 0x3ebc2b0888a8417 0x370c01c887f110e 0x21dc441887310de 0xc5c18d831d0f26)) (q (w 0x6140e187f30622 0x66443d820b1146 0x225a0c2c0330062 0xbcc1d985671006) (w 0xcc01887f30f26 0x61445581a1111e 0x367422787068333 0x182444f86730387))) (q (q (w 0xc5c44181991182 0x6144558033006a 0x77445181a1111e 0x159c44b8e9110f6) (w 0x61445581a1111e 0x220c01c88768333 0x77636f8f130622 0x14fc0d58d231581)) (q (w 0x3cc0d38e91181e 0x1b7c18481dd10f6 0x68444781851156 0x221c019803508f2) (w 0x35cc43d41998332 0xcb418d88771106 0x66443986df064e 0x22ac10b81a1111e)))) (q (q (q (w 0x20bc44b4199830a 0x1b7c18e856b10f6 0x6644378dfb1106 0x22ac0d0888f042e) (w 0x22340b94199830a 0x21ec43b888310e6 0xc74194832f0662 0x1a2c0e141738206)) (q (w 0x70e378889e8357 0xd42de86050e09 0x1e3c51c81a1111e 0x6640b9803305e2) (w 0xc445381851156 0xd42b58896806b 0x280c0064035914e 0x21ec1f383e51582))) (q (q (w 0x68444783b3006a 0x229c0c288ab0332 0x229c0c288ab1006 0x15ac44b81a1111e) (w 0x1bd443f4035914e 0x21dc00883df02e7 0x7cc18b832310f6 0x224c0d0888f1106)) (q (w 0x229c0c288ab0272 0x224a01ac03510de 0x6ac44f81390de2 0x2b020d0c1a1111e) (w 0xc417741ab867e 0x6640d0803483bb 0xd645381851156 0x1e4c01980311ead))))) (q (q (q (q (w 0x61601a8b1d10de 0x21cc0c28ae310f5 0xd443b8bcb0fe6 0x61601a88771aca) (w 0x29ba0ccc6e50069 0xd40cc83090686 0x4345e587f30f26 0x2f2c3f9876b030a)) (q (w 0xc344804035806a 0x21ec43b836310e6 0xbc0188223163a 0x43601a889b0066) (w 0x225a0c2c5631115 0x316444385950ad2 0x43443780351136 0x221c086886f030a))) (q (q (w 0x43601a889b18b2 0x43444785491115 0x223c206812c830b 0x1bb4449412d821a) (w 0x4340bd888e8333 0x317443d417b8f8e 0x224c28988771af2 0xcc509817b0b62)) (q (w 0x314c441812d1156 0x223c2ab886f030a 0x72443d412d821a 0xc7c18981c510ee) (w 0x4b43b18ba70426 0xd8c4418873053e 0x6542ab886f18a6 0x226c019802f030a)))) (q (q (q (w 0x436086888f006a 0x221c01a8c591135 0x152c453410d821a 0x3b2096c88b021a) (w 0x2812076c62b08ce 0x5ee233862b103e 0x16f40bd8561110d 0x43445380351136)) (q (w 0x616096888f1116 0xd444d862b0505 0x229a0cac10d114e 0x686445810d0aba) (w 0x229a0c2c185112e 0x7ce445810d0ac2 0x38cc60780f91ccd 0x8b42de8a0515a6))) (q (q (w 0xd444d81f3110e 0x223c445810d114e 0xecc40141f3825a 0xc44058a1305e2) (w 0x434453831b0066 0x223c0d088970dbe 0x7cc43d831b025a 0x434453818510e6)) (q (w 0x202c50981dc825b 0x17140cc41858066 0x2e3c4708c0f0a8a 0x2e9c23788a30d2a) (w 0xf6c1ee8883001a 0x226c019802f0792 0x4405241a1806a 0x43401a889b0342))))))) (q (q (q (q (q (q (w 0x204c55c812d1156 0x22ac0da818510f6 0x32fc43b40a5825a 0x1b7c4098ab9014a) (w 0x662052c10d114e 0x21bc43b88831122 0xcc4193832d10f6 0xd444d80a50636)) (q (w 0x4b4455810d114e 0x222c08688a704e6 0x221c0768272814b 0x229c01a889b0ac2) (w 0x294439888b021a 0x4b65c6893c814b 0x222c052856510dd 0x29fa052c10d114e))) (q (q (w 0x2945418467025a 0xd444d862b03fa 0x179c375889e825b 0x226c31581fd0c36) (w 0x15644374185806a 0x4344538e430682 0x223c01a889b0592 0x156445341a1825a)) (q (w 0x36420eec88f021a 0xd040ad90010bd6 0x11840d081dd10de 0xb24096818508ca) (w 0xd444d81fd0c56 0x3cc2aa888e825b 0x21ba0adc10d114e 0x4b4443815b0ada)))) (q (q (q (w 0x221a0adc10d114e 0x229c09681858ada 0xb140da412d821a 0x4b443783411c86) (w 0x4b601a889b02b6 0x85443b81c50391 0x1b7c4098ab9197e 0x4344538033005e)) (q (w 0x1564437802f814a 0x229c0968873065a 0xcb4017415b821a 0x434453812d10e6) (w 0x6d62b5886e8343 0x68608688a70342 0x6620f9c02f10e5 0x61401a889b0136))) (q (q (w 0x68444b81f310de 0x21cc196815b111e 0x26e08688a7025a 0x224c05285d702e5) (w 0x4b604d88ab0272 0x2946388b490099 0x225c0da80351136 0x22ac08688a7025a)) (q (w 0x56e0ee812d8136 0x18ac42882c905fd 0xbc43981fd0682 0x4344538555110e) (w 0x26c45580351136 0x56c437812d111e 0x40040ca80fe805f 0x39540ea8897001a))))) (q (q (q (q (w 0x72454c8e8504f6 0x21cc43b81fd057a 0xbc184832d0646 0x434453815b10de) (w 0x22ac01a889b014a 0xd0415c402f8136 0x2cec0f9862b008a 0x15542ac888710de)) (q (w 0x1b5404d88ab07ea 0x80c08688a71452 0x226c052802f01b2 0xb8c437409b806a) (w 0xc8c197887310ee 0xbc36c809b065a 0xbe052810d114e 0x21ec18b87ab14dd))) (q (q (w 0xbe08688a7005e 0x223c2b380ed110d 0x21ec3d582ee8137 0xcc01880d11bce) (w 0x220c052810d114e 0x43445381b5005e 0x28a464f88868063 0x15442b3886f111e)) (q (w 0x229c01a889b0ad6 0x26a019c0a5021a 0x229c01a889b0aa2 0x21cc0da809b821a) (w 0x29bc3c78ab9197e 0x229c01888770066 0xe9c0494031821a 0xc74194887b10ee)))) (q (q (q (w 0x43445380351136 0x21ba019c02f1106 0xce0ca80330136 0x21bc43b836910f5) (w 0x21cc19883270636 0x43445380310066 0xc60178883014a 0x161c5a381c31125)) (q (w 0xbc4418031112e 0x1c34006402f814a 0xd240688b3e8063 0xd24650875c8067) (w 0x20fa01ac1a30072 0x24e2838dcb0556 0x245c2ae80351239 0x104a019c0390066))) (q (q (w 0x42546aa8419116a 0xd2428184fd0746 0x68c01c82bf1222 0x29615f90148137) (w 0xb0436c80d105d1 0xfcc0c185d881ff 0xaac20980930b86 0x317a049c1a31b96)) (q (w 0x1bec086c41904d2 0xd242c38093025b 0xe404d81a3057e 0xe40524093874e) (w 0x67434284748137 0xe9c50086fb13de 0x249c052c1390692 0xcc04980ff0136)))))) (q (q (q (q (q (w 0x29460e40338072 0xe415f8ff90a4a 0x24e2ed80330636 0x26e0d18fcd0259) (w 0xd241d38093129e 0xc6c07f89490072 0x29601a80938066 0x4b64a78ecb1039)) (q (w 0xc6c0528093074e 0x161c09640338066 0xafc55f4093874e 0x24e09c89590126) (w 0x24e04982bf1799 0x25242ae8035129d 0xd61d380931d96 0xe9c01c83490135))) (q (q (w 0x26e07f8eca8127 0xf2c5fe827f081d 0x34407f8b3e814b 0x1bd44b7412d8692) (w 0x24c09689e082b7 0x5ce0858a8e825b 0x6161d383a51401 0xe9c62f810d006d)) (q (w 0x4b47538184806f 0x3c3c207410d8072 0x29442a8577054a 0xd241e2883d1086) (w 0x33142a140a5874e 0x103c06383b308be 0xb7c42a826503ae 0x2941d383491fde)))) (q (q (q (w 0xd401986dd019a 0x16440524033825a 0x1b740198b3f1fde 0xf12019c12d0692) (w 0x3fbc5df87cd143e 0xb9c59f8c030582 0x31a01ac519074e 0x296235845f1806)) (q (w 0x2947f7848705bd 0x45c0878c9d04ea 0x14644308033006a 0xd2436e83a7021a) (w 0xc2019c12d0072 0x24c019403197be 0x24e14a8b82806b 0x29631585e70975))) (q (q (w 0x81a066cacd1ad1 0x175425f8085002e 0x1c9a086c65509ca 0x12fa086c10d1f92) (w 0x38a087c65509ca 0x1208bcc39097a 0x12c3c4412d92b6 0x656025872e830b)) (q (w 0x1cca0ccc04b0e61 0x12c02d41a18096 0x6d6025873680b7 0x1da0e1c04b0e35) (w 0x1cd203bc02f0096 0x1cea0eec02f0096 0x1cfa0f9c04b005e 0x27fa105c02f0096))))) (q (q (q (q (w 0x1c42109c02f0096 0xbc38c4215805e 0x8b60178714842f 0x9ce017804b1899) (w 0x135213ac02f186d 0xbc679427f8096 0x12c1c742818096 0x12c017801a8507)) (q (w 0x12c01783c28037 0x12c0178a588527 0x12c01789e2854b 0x12c01780208553) (w 0xbc025829c8043 0xaae02587f8853b 0xad6017804b1435 0xa15cc02f16dd))) (q (q (w 0x12c3f040038096 0xb9e025838285c7 0x212212ac04b04a9 0x142a174c04b005e) (w 0x13da017c02f0096 0x12c0f142f18096 0x12e02581e683c7 0x6520f3c1f30329)) (q (w 0x1bb400242f3842a 0xbfe1c5872085f7 0x310c492907112ad 0x1a8c35082cc8603) (w 0xc363828803059b 0xc6e4ee8c8f13a1 0x275449d831112a5 0xcec3dd8b06863b)))) (q (q (q (w 0x32144b143258112 0x17bc3294331926a 0xd0e0c0850e8673 0x4721a7c3e50fa1) (w 0x3c8438443639d92 0x253a08cc119001a 0xaf448343698b6e 0xe0e2e78dda86e7)) (q (w 0xc1a06cc52b01b1 0x414536438f8196 0x4646cb8ada820b 0x46620686f90082) (w 0x19cc33e87070009 0xf0e0c18dbc872b 0x3b0a1e2c7b30415 0x229451a43f390ca))) (q (q (w 0x26f437a896c8817 0x190c383440f8272 0x28d420783cf106a 0x1aa429a440f8df6) (w 0x106609c8c1306ea 0x103c4ea813911b9 0x40608084dc881f 0xb0c13082cf09cd)) (q (w 0x1bec0af8aa10762 0x246c43a879e8863 0x11f2230c9770702 0x26dc58085e70d3a) (w 0x114461a8357040e 0x54c0ac891b18be 0x2d1c51a866b0c3a 0x19449a83970082)))))))) (q (q (q (q (q (q (q (w 0xf244a683b30cae 0x13841e583cd001a 0x81e0078a110996 0xbd223cc6ef0009) (w 0x325447f42f58ac6 0xe6400742f585ea 0x28fc2b4898888f7 0x26d223ecc9511fe)) (q (w 0xbd44cc847d0b2a 0x23fc629815685eb 0x176c17a84770abe 0x6f44dc41578a4a) (w 0x88c1a28af50dd6 0x26246f9800505ea 0x8020abc7b902ae 0x332c0c6869f0db2))) (q (q (w 0x156c4c48547134e 0x26dc47f837f0bce 0xa7c7d4855f0452 0x81c49a8977039a) (w 0x246c0078c4100ca 0xbd40ab894d0bb6 0x14600286dd00a2 0x26646208409001d)) (q (w 0x3102028c00500a2 0x26d4002800f0032 0x151c4da405180a2 0x269c5a38999081a) (w 0x55e028800f02aa 0x26c471f83b30729 0x25a0c6c31f053e 0x7340c6894d18ba)))) (q (q (q (w 0x55c4bb82f51236 0x26dc1bf80411376 0x103416184bd0a2a 0x148c055409780a2) (w 0x21c44a68f0315e2 0x24d40328b1d004e 0x12f428a89b7012e 0xa7c028840d0586)) (q (w 0xbd448d815712ee 0x25e1bf80411376 0x2e243d2880117b9 0x24d40e6831f0157) (w 0x25c32b8669000e 0x25dc14f805106fe 0x26ec17a891b02ae 0xfbc4db40978082))) (q (q (w 0x9d433986810b82 0x20045bb8b9700fa 0xe2409f884f0f4a 0xe040138af3129a) (w 0x195c0e6831f0156 0xbd448d829f0df6 0x25dc02089bb136a 0x1034500815302ae)) (q (w 0x78a0c6c051012e 0x1e046408c990cc2 0x25340c6806115fa 0xe041c4802715e6) (w 0x213c0e6831f0156 0x246c0ab8977053e 0x266402089bb05ea 0x54c09f86fb0cae))))) (q (q (q (q (w 0x14404b840d1402 0x1e346ef8c90831b 0x334c37387a5134e 0x25341a883b511fe) (w 0x1941388095004e 0x19ac0ae818d126a 0x26d404b86fb1402 0x25dc14f8051081a)) (q (w 0x26ec17a891b02ae 0x31744a640958082 0x118471f88ff076a 0x9c1bf81cd063e) (w 0xe642048393126a 0x14420689b5012a 0x246c0ab8977053e 0x3c02089bb05ea))) (q (q (w 0xcdc1ce83ac80a3 0x32cc1dc8331057a 0xfd416883b31562 0x25e2ae8998812b) (w 0x1f3a0abc051137a 0x1bac20089b906fe 0x26f4196829f012a 0x253204ac91b00a2)) (q (w 0x25a43df82e710fa 0x53c339804312c6 0x1f4389865b0cf2 0x26e41368263172e) (w 0x1bec3e78a410cae 0x22940a7c9b5109e 0x55c4da8095137e 0x205c56c8bdb0e4a)))) (q (q (q (w 0xcb436f880d1026 0x246c02889bd1332 0x68c50040959376 0xd241d38037074a) (w 0x288a01bc09512ee 0x1b747ec40958682 0x112c27d849282af 0x8bc1328230831b)) (q (w 0x7d480088fc837b 0x1bc6c48449037a 0x6360228341031a 0x11241918499091d) (w 0x3440648975112a 0x26ac0f081f5032e 0x23943478121023e 0xd044ef905b01de))) (q (q (w 0x1b7444c89e7008a 0x112c261849283c7 0x340fc81bd00de 0x6360228341031a) (w 0x277c06781590129 0x33e36e889913ce 0x22644f381e30319 0x56606786dd13be)) (q (w 0x47c69d80672001 0x289c4d6418d8682 0x9a44ba80e30646 0x74c11581b104ba) (w 0x344064889503ea 0x112c224806f031a 0x1141a089df086e 0x33c0ab86dd1132)))))) (q (q (q (q (q (w 0x279c0ac8631135e 0x38c11f8cae831b 0x8ac824809904d2 0x2661a081f503a6) (w 0x11746f48f6f0019 0x19ac2f6881b0916 0x26480086f1135a 0x15340bc859d1486)) (q (w 0x3444d380450352 0x4ec4368e288133 0x19c07e41b1934e 0x1141a08a430362) (w 0x277c51488990132 0x18c406781570dba 0x14bc0c689e702b2 0x63436e89df1452))) (q (q (w 0x1a041e2845a80cf 0xc8c6478acb0cfe 0x3244ba88950836 0x7840fa819701a2) (w 0x3bc3478121023e 0x26ac033816120b6 0x564318862b135e 0x22644ef8341008a)) (q (w 0x19e4f384770dba 0x2dc0688ba51129 0xcb436e889913be 0x2666ad880d15ba) (w 0x214c5148a490a5d 0x203456c8add039a 0x246419380cf8dbe 0x3be36e806713be)))) (q (q (q (w 0x26c06887eb0745 0x22644f380ef112a 0x3be36e89df1452 0x57c0eb844b00dd) (w 0x346478e88850a5e 0x47e68080ff01a2 0x1b7c4068ad91751 0x2264514811f112a)) (q (w 0xcb436e89e713be 0x19c48c80ef12ea 0x47c04c852e823f 0x25d436e89df1452) (w 0x19e033891901de 0x388204cc2431c41 0x269c5218d2b0cd6 0xb5c0e689190956))) (q (q (w 0x1b7c129880d15ba 0x2dc4a583110dba 0x2a72077ca290a5e 0x55e48c811f839a) (w 0xc44129837f1d51 0x130c037850d02b3 0x22b407784931b12 0x14bc05b8157008a)) (q (w 0x3be4a583111452 0x25d44b0809907e5 0xae20abc38b070e 0x16a40b285df0d76) (w 0x2648328374831b 0x25841c6818d01ce 0x1b5c2f7809d130e 0x70c3cd874906fe))))) (q (q (q (q (w 0xe1204cc84b0cba 0x55c1788099178e 0x71432b865d1486 0x1f64392825b0bea) (w 0x2b6456e871f1426 0x20344058815102e 0x289c36f8253135a 0x18c425589af134e)) (q (w 0xc44514884b0dba 0x266224844b086e 0xa043cd82930719 0xbc40cc81c305da) (w 0x290c797815701ba 0x162c4d3859f0a5a 0x17d40e286570cba 0x2b7438f8a1304b6))) (q (q (w 0x94c406880b15b2 0x108c04384cd0dbe 0x10dc514884b135e 0x40c04c80450896) (w 0x55e4d483110bfe 0x55c0ac859f00dd 0x13fc24841578896 0x2adc4d9415988ca)) (q (w 0x19bc79d89a70dda 0x40c4d480990892 0x1bc15781571356 0x636225894b0b3e) (w 0xe044b08f3b178d 0x21041a9826912ea 0x26ca0d8c045045e 0x5dc4ba8ea31a9a)))) (q (q (q (w 0x374797811d009e 0x13e17582ef0766 0x14b40d881e103ee 0x2b6450985f9038a) (w 0x2034405806f0bce 0x1b7c2cf8253135a 0x26ac0c689af144e 0xc44081809902ae)) (q (w 0x112c21b89a91296 0x2dd204cc0450892 0x2d426e89610106 0x370408e818702e2) (w 0x56410d800d12ea 0x7dc0f0862b008a 0x284c027408383f6 0x289c36f89ad1016))) (q (q (w 0x7840fb8083135e 0x112421b83111452 0x1374688404f808a 0x5c45ba808392c2) (w 0x1a40c381a902ea 0xecc041415792ea 0x37475a90611b6e 0x284c392815710b6)) (q (w 0xc4436f880b102e 0x20e4ba84491296 0x1a402781bd06a6 0x290c31580451296) (w 0x333c3a5820a809f 0xbbc13e84d702d6 0x28e43038c8f05d6 0x1b7c4058a131026))))))) (q (q (q (q (q (q (w 0x2dc04c40698622 0x20c1a9829682af 0x1a40e281e11486 0x26402789ab0bf2) (w 0x2b6421b80450206 0xc440ab86df101a 0x2462027c0ef1296 0x252c188804f019e)) (q (w 0x7145408edc809f 0x10dc00382e51df2 0x1a651480d10a5e 0x1141a68c971229) (w 0x14bc22580688107 0x225407f803301a2 0x279c5148067009e 0xce36e889913be))) (q (q (w 0x32d2027ca271389 0x1b74019855119fa 0x19c09c84a080cf 0x47a019c0330aa2) (w 0x9040714067864e 0x1a62ce8a430b16 0x2662fc843701f9 0x162c618813d047d)) (q (w 0x3f4067c59d1486 0x165401940e38b3e 0x275c51389da81df 0x32422f877e81fb) (w 0x47e2348bc48193 0x4f605e80c105e5 0xdba0a8c15102f1 0x1ec20abc08507c6)))) (q (q (q (w 0x18045d58c3f045a 0x17e20acc7ed0ffe 0x1034096416b846e 0x50c094412d9396) (w 0x88c02441298142 0x2d24560404984be 0x342dd8b348287 0x22240d38c0e82e3)) (q (w 0x6a61a9880e831b 0x23340d0809f0185 0x202c509847f206a 0x2b7416a88170e4a) (w 0x101a061c317101a 0xbc0b3c40102ce 0x59420141b18d6e 0x1c944058a13077a))) (q (q (w 0x401c2e641d3902e 0x19441b286fa83c7 0x1a5c3318a0309ca 0x7d61f183e1001a) (w 0x29120fbcfc11405 0xe0476741fb857a 0x4e401d89430962 0xa7c1a889290612)) (q (w 0x1044aa8359121e 0x2f94100c357128a 0x2b7442285f6840f 0x7946a2876515b2) (w 0x346c09e41e5839a 0x110c21e8ad910b2 0x63c1c5814a8447 0x296c68d81a1028a))))) (q (q (q (q (w 0x217c05e87830f0a 0x74394872d042a 0x88c3b287a30432 0x73414f843d0886) (w 0x1cac32f8198828b 0x30400e86bf1906 0x170429482190ce6 0x252c3e2876b0ffe)) (q (w 0x151c3f387e915b2 0x25440f281450bf2 0x40c41d847718b2 0x251414f8309129e) (w 0x734103812d06ae 0xd6448783511252 0x764a4804112aa 0x151c31c8b131295))) (q (q (w 0x1044a7801d0dc2 0x2524103812d06b2 0x2ac32b87e4803b 0x73400e89430702) (w 0x4b41a889290612 0x25541ac890f053e 0x8041ab89450082 0x18e200ec6e5040e)) (q (w 0x10c2055c04108ee 0x10242f38393184a 0x2554055814d12a6 0x251437080410b16) (w 0x2c744948c95121e 0x4b44a7801d18a6 0x1a436a80988157 0x195c3c1843114b6)))) (q (q (q (w 0x1cf45b28881059e 0x18b44aa812d1286 0x73462989450dc2 0x2c744948c95121e) (w 0x742c580ab128e 0x7600e800f0812 0x23cc096855f129d 0x252a034c949003a)) (q (w 0x23cc0348a3d0aa6 0x4b44a74099803a 0x741b440998132 0x40e0968c590157) (w 0x1a2055c12d0155 0x51637e8be50b16 0x1941cc86330231 0x26400e81cb06b6))) (q (q (w 0x256403486e50206 0x20cc20a4103828a 0x1c1c53d828506fe 0x2b7c227904b1252) (w 0x264487801d168e 0x1b941848041081a 0x2b042e880ab0706 0x25640818069020a)) (q (w 0x11ec1ad40ab828a 0x1a400e86e50156 0x38942e1401d8132 0x266607854480d3) (w 0x269a055c2cb2065 0x40e02889bd0a96 0x4163848a03069d 0xcfc5608551134d)))))) (q (q (q (q (q (w 0x1444de8cad136a 0x152c4cc4119820a 0x26f42ed8032828b 0x1de43a6414d80a2) (w 0xa404f80e70546 0x11fc2008cc7041e 0x25341da8a0f16fe 0x1bbc1db89bf0232)) (q (w 0x284c3928b7105aa 0x2034405881715ba 0x258c1c083230d66 0x14c436f8051137a) (w 0x53402889bd0646 0x26fc2198cae8053 0x258c01486ef136a 0x4662908cae8053))) (q (q (w 0x5360288a971379 0xa64dd835f0051 0x25320d0c0ed11fd 0x2e45bf88ff012a) (w 0x10fc10b8989013e 0x6d417185f50876 0x213c3b987710eae 0x1444de80b70646)) (q (w 0xb8c21d85f4813f 0x1d543a882170386 0x58c050812b0ea6 0x71c04f81af06c2) (w 0x61c0a38381109e 0x318448d82990de6 0xa423f84030802 0x202c509874315b2)))) (q (q (q (w 0xe0416a88170e4a 0x203456e8b710646 0x27e02889bd029a 0x28602885671379) (w 0x2b7416a80b70129 0x1444de83230702 0x26d40c888ff030e 0xed44a68caf0a42)) (q (w 0xfd404f8cb3137e 0x1e7c0a6880d06be 0x14844da80a11312 0x26fc1da894d195e) (w 0x2b741af83f51966 0x25604f814d101a 0xcc2b5818d11fd 0x26244da8051137a))) (q (q (w 0x101c14f891b0ace 0x32bc29089b5012a 0xe0440b87250052 0x53402889bd0646) (w 0x32cc4df83b5129a 0xa61af83f5013e 0x8e438486a70b85 0xc1a04ac52112fa)) (q (w 0xa3c28b837502a2 0x5e204fc2c50516 0x2861ba837d0742 0x23fa05cc56b11fd) (w 0x15ac4c489990136 0x1444de85670aba 0x4ae2b389888137 0x2622041c0390105))))) (q (q (q (q (w 0xaf413d41478aaa 0xcbc48d894d11fe 0x1444de832d062e 0x14436f89bc829b) (w 0xffc352800c82a3 0x2e020b1c8bd1aaa 0xe5c57a41798796 0x126c29b82c68323)) (q (w 0x924121808f001a 0xac1ff8aee811f 0x6d6148883e835f 0x26f42ca85611331) (w 0x6d420a41c380a2 0x23fc4d381a30fee 0xea415885650a96 0x6bc2ca8a411332))) (q (q (w 0x1444de81c31312 0x60c276800c836b 0x210c2f041c38522 0x9dc57a41cb8b36) (w 0x70465741cb8396 0x26fc0d78bb50b66 0xe5c71b41cb8396 0x7942f1841483cb)) (q (w 0x170c14286a31372 0x7960e581af0e06 0x2a2a100c5e30395 0x20fc1428415072e) (w 0x8040f281cb035e 0x1abc00c8a8a8403 0x72c2768201131e 0x6d60da81e5035e)))) (q (q (q (w 0x6d20f2c2911815 0x6be0d781cb0386 0x26f40d78f1312ed 0x209c56781b580a2) (w 0x2a2c00c8a8e8387 0x284c15241cb8dfa 0x19c440584cf08b2 0x253418b8f13098a)) (q (w 0x213c01489351b46 0x26f432c8c271236 0x16546e4420180a2 0x131421b84f108a6) (w 0xc8c4a68a270ce2 0x8044b18331012a 0x155461389891236 0x6bc4bb89a70cb2))) (q (q (w 0x26e44dd8051137a 0x1a9c14586a3136e 0x26fc2de85c30d32 0x13b40f286730396) (w 0x31dc25982828397 0x31b409f82590bea 0x246c32b884300fa 0x179c0f081fd0c9a)) (q (w 0x2044dc89b71742 0x2ae441187250dd6 0x202c40b8ad917b6 0x213c36f880d1026) (w 0x1acc02889bd137e 0x24d40a6814480fb 0x25dc02889bd0646 0x72c2d1807d035e))))))))) (q (q (q (q (q (q (q (q (w 0x1f60d7897706be 0x13a403e8c171375 0x1d9c1f889a709ca 0x6bc2e1883f11aa) (w 0x2bd203ec1830766 0x305c1f5414d87b6 0x1f40d789bf029a 0x16f42aa89a683cb)) (q (w 0x80602889bd03ca 0x41c48d8cbb136d 0x8044c485070326 0x26f40f283e5129a) (w 0x41e03e83b300a2 0x2d7447f8595006d 0x83436f880b1426 0x25dc0148935062e))) (q (q (w 0xde02889bd035e 0x23fc81e840b195d 0x1b7c4058a1316ba 0xa449a8317134e) (w 0x26f40d7897712c6 0xdc48d814700a2 0xf844d3894d12c6 0x41c03e85bd07ca)) (q (w 0x12fa01bc051137a 0x19dc4db85e71cf2 0x70c040c2dd0102 0x26fc2ec814d129a) (w 0xa341448107006e 0xecc0c1807d0112 0x72c2d181af12ee 0x2041248676806f)))) (q (q (q (w 0x6d4405882305ba 0x16ec41f81cb0b46 0x26fc0d78977077e 0x205c0a8407d8b7a) (w 0xa1c1988b610f26 0xc5c1df807d03c2 0x16f44df883f006e 0x6bc4bb8051137a)) (q (w 0x2aec54b407d86be 0xa1c4db83310cfa 0x1444de81e1040a 0x1782040c35f12ee) (w 0x20418380a10492 0xdc03e894d058a 0x6bc2de89bf107e 0x16f44df8af51376))) (q (q (w 0x1f60b989be806f 0x305c4b140818b7a 0x20449a81078052 0xde01b81af12ee) (w 0xdc4d385950289 0x32ba01bc051137a 0x16544cc4081873a 0x6bc0838976828b)) (q (w 0x3f3449a41079376 0x512083c9bb020e 0x17cc16b41038206 0x5360ec8a40828f) (w 0xb7c1a6856511fd 0x51415f839d029a 0x1c720a8c051137a 0x5460a881738216))))) (q (q (q (q (w 0x80c12582951381 0xaf42f38b2b181e 0x176c1ce814e8327 0x204c5ed880d15b2) (w 0x41c36f88170e4a 0x25dc0a8891b065a 0x1444de8145035e 0x5cc00c85e1137e)) (q (w 0xa400c8962829f 0x53c49a89bf0bc2 0x2520a8c1af12ee 0xa44b186b307be) (w 0x25dc083814f126a 0x5120b9c151035e 0x51602889bd0aca 0xecc53484d320c1))) (q (q (w 0xc3440187051bfe 0x1acc01b8173129a 0xc8c36f880b1426 0xa44b181510206) (w 0x25dc083814f126a 0x41e02889bd035e 0x303c4018aed1dc9 0x40c0a288ff009a)) (q (w 0x54401b8107048a 0x53c49a802912c6 0x55a01bc1af12ee 0x2f5c4c4404d82fa) (w 0x1444de85670066 0x2bd2081c037136a 0x5c01985110282 0x26f401b89bf0bde)))) (q (q (q (w 0x3d842ea410780a2 0x1444019414189da 0x51601b8051137a 0x24843518247097d) (w 0x262447f85110706 0x26f42b3856b0066 0x5c01b89b500a2 0x33a083c1070bde)) (q (w 0x11044cc40cf8b3e 0x26e1d3809a829f 0x2b02018cbb50061 0x26d2018c03118aa) (w 0x76a04dc0370136 0xafc17282e1068e 0x61417741518722 0x5ce3178ec882af))) (q (q (w 0x25c71b8b471371 0x1444de8037136a 0x167c1318418830b 0xf3c37d8a430b3a) (w 0x6be4348397168e 0x2d1c0c285ff15de 0x1c1c5278c68830b 0x6d61cb83cf0382)) (q (w 0x31a464386c71421 0xe5c1e787090e0e 0x26d40c280968383 0x61602889bd006e) (w 0x5e414a81e11971 0x23520e1c5e70766 0xddc1ba81330492 0x39e20e5cbff09ba)))))) (q (q (q (q (q (w 0x2406580f91c9e 0x7f414a87bb1a4e 0x40c4cc40098bce 0x26d402889bd0aba) (w 0x303c03c40f9806e 0x61407c89b68207 0xdc2a889b481f3 0x2b020f2c051137a)) (q (w 0x2e143264201917a 0x29427684e51312 0x179c01b89b50baa 0x69411282208407) (w 0x15020d2c46d0c3e 0x21c0c081cb08da 0xe5c0e18bff181e 0x244a683111516))) (q (q (w 0x26c49a86eb1372 0x80402889bd137e 0x269c0c289b701f2 0x2f6c101420583ca) (w 0xc4436f8813040a 0x1bac4dc8009129a 0x8044df809b126a 0x26dc07c81e5134e)) (q (w 0x80e02889bd030a 0x1444de80a50255 0x6144db8037136a 0x5dc0d281ca814b) (w 0xe5c0e180a5010e 0x253418886ef12c6 0x19cc33b85e70012 0x26f404d89350406)))) (q (q (q (w 0x269c10089bf00a2 0x6144db80f903ca 0x327431d40098d66 0x1b646bb846d0c36) (w 0x60446481cb10da 0xe5c04383cd02fa 0x8044df86b315ea 0x179c07c81e5134e)) (q (w 0x203456c8b9f1372 0x1444de83270dbe 0x26c49a80091236 0x432052c185136e) (w 0x13947dc87a10206 0x2942ea846f09da 0x2b645cf89b90bce 0x2bd419386df101a))) (q (q (w 0x24d401b80091236 0x26fc02889bd0136 0x3e40f289a70402 0x258a004c185136e) (w 0x246c4768c7717da 0x26f404d8935006e 0x7944d3820100a2 0x2960c289b701f2)) (q (w 0x2941598191190d 0x7944d38201137e 0x2960c289b701f2 0x40e15986250fc5) (w 0x21a42fc814f1311 0x203432b8ad90eb6 0xc9c36f81cd18ee 0x175434a81031236))))) (q (q (q (q (w 0xdc00489bb014a 0x1444de809b126a 0x3e40f289a70402 0x306a004c185136e) (w 0x269c10080090112 0x26dc01b80f903ca 0x7d43834009830a 0x90c521409b8d16)) (q (w 0x241c05c40a59606 0x1444de82bd073a 0x3207cc037136a 0x173c596410388c6) (w 0x436008834f01e6 0xaf4003860d14c1 0x2454b8976829f 0x35c20bbc051137a))) (q (q (w 0x10947b241818bde 0x262447f89210706 0x26f42b3856b0a5e 0x51401b89b500a2) (w 0xcc2cf88431486 0x61601b8051137a 0x7140ec89eb1715 0x32bc32c808b01f2)) (q (w 0x19b44dd81851372 0x290c02889bd0012 0x34405c407d80fa 0x26f401b89b500fa) (w 0xdc4da809700a2 0xca03ec051137a 0x26f401b862b1d3e 0x26d44dc812b00a2)))) (q (q (q (w 0x2e602889bd006e 0x19c169814905c5 0x246a07cc1cd18ee 0xa439c80f90172) (w 0x5dc4068add0dfa 0x25dc03e89350646 0x213c02889bd0012 0x424830894c8173)) (q (w 0x258c2d1816d02de 0x284c00489770052 0x1f449a81771016 0x167428680c88257) (w 0x41c1c1852f008a 0xcc4cc88ff028a 0x159c4c4855d0ad6 0x2b6435985f5086e))) (q (q (w 0x1ce407c891b1372 0x203456e86fd0052 0x1f449a832302ee 0xdc4da800912ee) (w 0x3264278051137a 0x1aec300827f0bbd 0x63c30184070362 0x324171838b05fe)) (q (w 0x1ce437b80b9136e 0xdc4da8029109e 0x28e400489770646 0x1c9440a87d91026) (w 0x1f449a8177102e 0x2e602889bd0dfa 0xbfc3398c830329 0x26d4427816f0256))))))) (q (q (q (q (q (q (w 0x1c944098bdb006e 0x203456c8d1b102e 0x1f449a832302ee 0x1444de800912ee) (w 0x3e633d8cd48193 0x7c44a6864716c1 0x18fc33986750212 0x1dbc3b08235083e)) (q (w 0x258c10980770eda 0x202c50987f50052 0x2e7c1918a271a36 0x203456c85f7038e) (w 0x196426885a301f2 0x5dc4098bdb0172 0x244bb807d126a 0x18fa083c051137a))) (q (q (w 0x1d5c3db8235083e 0x41c09580c90ce6 0x289c68d87f50052 0x2b642fb81c70646) (w 0x2e432c80f9101a 0x24d40bb881317b6 0x25dc02889bd00fa 0x51429740c98012)) (q (w 0x323416a8999016e 0x244bb83230716 0x203456e8051137a 0x3e603e893502ee) (w 0x262401981a1136d 0x13d421f86751846 0x1f644098bdb1906 0xdc4da8a27102a)))) (q (q (q (w 0x26f400489770646 0x2b645cf891b00a2 0x1f449a8177101a 0x106c26e80e2820f) (w 0x266422288ff028a 0x258c2ae85670ad6 0x26d403e89350052 0x25dc02889bd006e)) (q (w 0x16c3d684370012 0x10dc06480f9020e 0x213c68d80b9144e 0x26f400489770646) (w 0x5dc4068ad900a2 0x25a02dc07d126a 0x258c02d89bb183e 0x26f401b89b50052))) (q (q (w 0x24d4004897700a2 0x10244cc405b80fa 0x258c02d8aef0aba 0x25dc03e89350052) (w 0x26f401b89b50012 0x144ee400980a2 0xa6013896c800b 0x101c6d0838903cd)) (q (w 0x100a01bc29d0616 0x452028c18b0782 0x22024c6270092 0x25e01d807d85f6) (w 0x17b407b8f910d99 0x1940cd8079078e 0x326096861c8173 0xb140078a450171))))) (q (q (q (q (w 0xdea05cc0650336 0x38e2f68645025e 0x210c1628079078e 0x50408740f99072) (w 0x33fc17e84630a86 0x92c0558bff1fe6 0x3e436a8c0f0a36 0x3e6335883903be)) (q (w 0x303c083c24b022d 0x346cf85d4821f 0x4cc3714115825a 0x118c08a808507ba) (w 0x17b430580f70d9a 0x3e40878079078e 0x19402080c90076 0x3c05c8049025a))) (q (q (w 0x35f412482088093 0x32401d82c50142 0xf7462e8de280f3 0xec02485230162) (w 0x122c04382ba8173 0x1e41a28e3d1bc6 0x2c421684270172 0x1040648639025a)) (q (w 0x1e601d80490a46 0x82442182491069 0x21e16283071056 0x21c058c3df05f5) (w 0xb1436d852300f2 0x32401d80490012 0x194404f820880f3 0xd9c1b584bd060e)))) (q (q (q (w 0x54c4218a350b42 0xbea043c2c5016a 0xb1405086490e0e 0x317406d80870012) (w 0x1b542f785ed00ca 0x4b401d80c900f2 0xec058800880f3 0x280203cc079010f)) (q (w 0x34cc17d409f93ee 0x1e401d8009010e 0x1240968eb880f3 0x12600780791a6e) (w 0x33a03cc5ef0155 0x32043c049058a 0x13b4026839f0476 0x1c1c3e58a430812))) (q (q (w 0xf7c02482c5010e 0x126024858b00fa 0x136204803b020d 0x20e4421815308a1) (w 0x1b5c071404d809a 0x2862048096810f 0x1c141b6898513a5 0x21c01d807d0e0e)) (q (w 0x210c204804d1072 0xde416682fa8157 0x210c0a988390c86 0x102401d80090156) (w 0x30d47c189168157 0x24c42a389328163 0x7484789fd0162 0xfbc1d986570012)))))) (q (q (q (q (q (w 0xdec32180971ace 0x2ac04f86db181e 0x21c02481530076 0x19402688391086) (w 0x3f3a026c4090c3a 0x8cc834403f807e 0x1f401f801d194e 0x8cc48b40878082)) (q (w 0x7403e808712e6 0x1245168041007e 0xec0268a1100ca 0x12f4161401d8812) (w 0x74050908f0a2a 0x187402684090076 0x1c5c384401d8812 0x7417d85c1059a))) (q (q (w 0x64204803b0012 0x89c23a400f801e 0xee0d983ba803b 0x16c00786f5004d) (w 0x1bd402d403f8272 0xfc23c40418272 0x29f2007c00f004e 0xb047f7845f0686)) (q (w 0xfe09c805a804f 0xd72016c02d1321 0x6dc0ec8ec901ee 0x14bc17082e50852) (w 0x12024c00f0a22 0x285c789404d96f2 0x31405a4065862e 0x193c047864c80fb)))) (q (q (q (w 0x4e40568722810f 0x21404483df058a 0x255c18a8980811f 0x2a6a04bc00f1c72) (w 0x1c04fc707097a 0x26c3458eab0df6 0x2d5c2c640a18cc6 0x9840fb8e030bda)) (q (w 0x4e40af83b104ce 0x284331809b0d16 0xea404f88648143 0x26c33186fb0142) (w 0xd3c1c7409b8d16 0x1dda04fc46308be 0x286007821d031a 0x3c44c80831da9))) (q (q (w 0x2ae00786368107 0x2422056c00f139d 0x3c49f40b1801e 0x2e600789a2816b) (w 0x264a062c00f13bd 0x3c4ec40c9801e 0x36e0078956819f 0x2602071c00f13a9)) (q (w 0x3c43140f9801e 0x43e00789c6820f 0x23a208ac00f1249 0x3c44c4117801e) (w 0x4b600788a08257 0x335a097c00f1129 0x3c76a4133801e 0x5160078f0a8283))))) (q (q (q (q (w 0x27b20afc00f1dc5 0x3c246416d801e 0x5de007821c82df 0x292a0c2c00f1771) (w 0x3c1284191801e 0x66e0078f78832b 0xc6a0d0c00f081d 0x3c18041a5801e)) (q (w 0x6ce00787fa8363 0x1f2007c00f0639 0x3b242a0407d9d92 0x70e3778028836f) (w 0xc0a0e5c6eb01c5 0x19520efc0f30682 0xa4436b80cb0856 0x7e47db81df0512))) (q (q (w 0x303c63789f3107e 0x2e520efc0f3034e 0xb2443c81bd0312 0x634019418983fa) (w 0x7962c18008837b 0x6cc0c68567125d 0xcbc4788937188e 0x6ca0f8c033125a)) (q (w 0xca447b8c47037a 0x25c20dec1f10646 0xc8c4bc81bd0ace 0x18ac0c441bd83e2) (w 0x303c4f94189808a 0x1bc402d41f5834e 0x3ac08a405b8272 0x4e67c2800481d7)))) (q (q (q (w 0x120fbcf4b0051 0x3f4c07141f99e02 0x80e7fe80b88403 0x2d2102cfff0191) (w 0x40fc01442078d62 0x83680180f88413 0x31206ac5eb01a9 0x69c46c40838106)) (q (w 0x24e2f38092834f 0x25208fc5ed023d 0xdc40e0409586e2 0x53e19b814e8383) (w 0xad2107c3d116b1 0x18ac10d40238046 0x60e0c1884c842f 0x4f203acbad00e9))) (q (q (w 0x284062401f803e 0x1f6607807c8143 0x115209ec2a10171 0x3fc0134219867a) (w 0x86e36c87a8804f 0xba210ec7770171 0x400142219732 0xe02982548003)) (q (w 0x22029c5190011 0x127c00442238a3e 0x89e2538008844b 0x22114c5c50011) (w 0x161c004422f894a 0x8d62e480088467 0x2211bc58f0011 0x4d400442418b16)))))))) (q (q (q (q (q (q (w 0x4c60988008826b 0x22122c57f0011 0x4dc00442478b22 0x4de2b784a88013) (w 0x4ea128c56f0959 0x15bc009413b8ade 0x94e2b785a08027 0x70204ac3df0129)) (q (w 0x60404341c18062 0xe02a8002810f 0x1566bf828d0021 0x95641f82db0019) (w 0x25ec06d83130229 0xc246a087b484bb 0x105c0d18f7084bf 0x9862e183d7016a))) (q (q (w 0xa9c13083531ee1 0x3752130c5c3016a 0xfc3858bb50b66 0x3e8433983fe84cb) (w 0x58c49982611272 0x204c51c880304ca 0xf3c0158cae84c3 0x1c5c0da426184c2)) (q (w 0xfc13086f11276 0x24ac1e787090e0e 0x5f400642618082 0x13b4130886d011e) (w 0x24ac1e787070e12 0x1b7c05a40418082 0x374c01f40418082 0xab46f58930811f)))) (q (q (q (w 0x2d40d8825f0a96 0x23e04780411266 0x170c0d189e90e09 0x1020becdc707ae) (w 0x10605a817d0f6a 0x1060208803011d 0x23e3da844d0361 0xfc020857b1ba9)) (q (w 0x5f66ea803e8083 0x106020812f02aa 0x7c2082c1ab0209 0x10405a81b30a42) (w 0x640be412f82fa 0x193a0d5c03f1ba2 0x3d9411e81370bda 0x290c387866b1582))) (q (q (w 0xfc1c1859d069e 0x290c33580a483e3 0xe0c2ce89d31862 0x2ebc38b80a4847b) (w 0x24c2052c59d1862 0x19ac052425f8aba 0x24c41c189d31486 0x5f405a89330aba)) (q (w 0x24bc22981ab126e 0x29601f86f51256 0x1804339823d04bd 0x24e42a88933014a) (w 0x4bc36f88131472 0x6ac49b817d016a 0x24bc01f86f51256 0x6ac49b80b50ace))))) (q (q (q (q (w 0x4be2b380b4814b 0x2d474f85511265 0x3754052812f125e 0x394c594417d807e) (w 0x8f606e80f105de 0x150c60785751581 0x1664059823d193a 0x18ac23380631252)) (q (w 0x6f436f880b1426 0x5f402080b50bb6 0xcc052812f125e 0x24da020c0b50bb6) (w 0x1c22020c0410356 0x21c27c406380d2 0x179c7a8805d07be 0x17602086570d36))) (q (q (w 0x1c3c6f086150019 0x2682034c14319f2 0x1a40194087981a 0x33a052c041057a) (w 0x294059c0e30cb2 0x29602e8ab300c6 0x11bc2bc88e10131 0x2661a786a50286)) (q (w 0x17405283df195d 0x2bc40848cae80bb 0x158401640a59582 0x3cc6388b2d010e) (w 0x2ebc0bb40878166 0x1ab42758087123e 0x2b0432b8af1014a 0x21e082805d0082)))) (q (q (q (w 0xa1c32884bd026d 0x1b6c2f680f7060e 0xfc3518f591042 0xf940428089057a) (w 0x296235812c8113 0x303c36d85f1085e 0x11c05582bd03fe 0x14ec052410980aa)) (q (w 0xaf43878109060e 0xf946d180470156 0x195c044891f00aa 0xa2c6428cae80ab) (w 0x21c1f2808900aa 0x17408286570082 0x2cc48f803280ab 0x15602a86570082))) (q (q (w 0x79a02ec05b01c5 0x12043c18f0316 0x72c00240898dd6 0x1bec11b8864814b) (w 0x8d4114800c8167 0xb9419a8bbe8213 0x321427c80d705c2 0xec03a412f873a)) (q (w 0x20a401d4075810a 0x8dc037403b9856 0x1044602857c810b 0xf241ba808d1dfa) (w 0x38c02e8088811b 0x303c0b9853e82fb 0x6ae123808482e7 0x2c2034c09900d1)))))) (q (q (w 0x1bc407141e7861e 0x29e09d80a683ff 0xe6a09dc34f1005 0x23c3fb800b0786) (w 0x2e3da81b10366 0x2ba415384830461 0x3374231853b001a 0x6cc0d18b4102fe)) (w 0x23e0d880450612 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,762596454446163486473525157912),(1,13578406981847363199015),(2,17046683768),(3,13691756725),(4,873801142919979098),(5,72846082571938169814458425),(6,13825851550),(7,1053942380443287609),(8,968378385771700377),(9,734173611150237787),(10,954870335467126933),(12,15772426427),(13,3800335555848357453865),(14,72544146228914193658323104),(15,25692477869176789232009237),(16,382843905034723349),(17,3136257265096450080786),(18,15101018170),(19,7933059328928870998195),(20,12483231802),(21,15772426433),(22,1080992566852034632),(23,1765473183786131486),(24,140203907539137),(25,15034138745),(26,7416460412427028340857),(27,435580206586457830787699883951266627551236),(28,905329640121639065),(29,70729097265500169579045018),(30,140202833797295),(31,2089050),(32,17114234932),(33,12396644407632502292552),(35,11275534473),(36,37721205625882265114491194417385496724),(37,32521712105617414939073024748662582545093570527236),(38,139652339761278),(39,72543813863217157588418616),(40,96718751479049958212435999),(41,14430134362),(42,9408920470157582508084),(45,2089067),(46,17114677368),(47,130307900055741),(48,3449189),(49,140203236532414),(50,544971293200932902),(51,66524010586132),(52,1148544913002389682),(55,13691617436),(56,8892402629995180597417),(57,132506923311224),(58,76775423468534994893578399),(59,222656339492894),(60,1058448727910678691),(61,1148520721598955670),(62,64986920942716722097635481),(63,1040456322788008085),(64,15705022645),(65,123159665090729),(66,11544002650),(67,240183944479044117070688296964),(68,17046634603),(69,102816485245076),(70,70729281737447805239615666),(71,557133773543521187753503170617),(72,1148521271623303327),(73,8818602140153620512926),(74,140202833567927),(75,105565331324985),(76,1148544913002455223),(77,17114734827),(78,13020446739),(79,77076954005717243785429142),(80,8265096213708280242297),(81,1878015339741216787),(82,17047568504),(83,5977456734395329323099),(84,106664641708181),(85,131957033582760),(86,15436021862),(87,106664641708183),(88,10201530392),(89,15839273050),(90,12080578612),(92,14228062292),(97,4203855182707205555881144170591536161208107012),(98,15034138836),(99,873797844385079445),(100,13422755912),(101,13020618931),(102,71939757254716805422211253),(103,16107110512),(106,1040449724912836771),(107,116558635663509),(108,14295916725),(109,12214796342),(111,112162870960277),(113,15704457322),(114,15101018239),(115,10256777031044749778962),(116,4706088541220902511881684694409369),(117,98967321255976),(118,1040449724912836761),(119,14363041913),(122,968380583385489559),(123,968380584794800279),(124,12885884992),(125,819744752983539863),(126,76775645036595923336593464),(127,959377233696678041),(128,909835989534859443),(129,968384434159337630),(130,140203907539127),(131,983045),(132,122609976328282),(133,1925301),(134,9408807862024956977305),(135,15033368672),(137,968380035307593881),(138,11275272232),(139,117110941352042),(140,140202833559735),(141,8781690621113876734121),(143,8670938104025987973315),(148,1270046982769172501),(149,15034138776),(150,15034024088),(151,64080079044597103669428376),(152,102814874558554),(153,105556941905961),(154,102815008776282),(155,927853687049044059),(156,1144019870549000249),(157,1148541614467694775),(158,1693470021010243668),(160,15034138824),(161,1148544913539522743),(162,17047175288),(163,11363685279701376868372),(165,15827576648814569930772),(166,123707206213797),(167,918834941445611673),(168,7121285485099551572116),(170,140203504885953),(171,51509674117993261667902205147517960196),(172,566248636133214547722942521167604653113348),(173,139650460008539),(175,14363033752),(177,140203236532417),(178,1396146674501689375),(179,11806208974138999439391),(181,126043651159447278675370020),(182,105565330546741),(183,594280739766361240182206038168),(184,68010010390128873471983768),(185,999917328266444953),(187,15034122392),(188,113262651236539),(189,1040453574143320233),(190,1917048),(192,1071986469458370723),(193,1080987619050381471),(194,14228717720),(196,594281041739521186713465856153),(198,67707778903700019390783641),(200,1008928376550473926),(201,71032915266498804355358901),(202,17047486590),(204,1769956437951479812),(205,475423987888901578975092080788),(208,140200686092408),(210,9371981886635362418726),(211,8302003207706644914329),(212,7121289985950198505625),(213,1409114),(215,1148544363112439995),(216,100067639099449),(217,105565331554361),(218,9408897946663968579771),(219,7933045816481526595737),(221,1071983719001669795),(222,1008911881727844409),(224,140203907358907),(225,12483289208),(228,959367338091905177),(229,15704514680),(232,10773132750418941878306),(233,13909137798541888380959),(237,94569275629730),(238,220457316237342),(239,8670983142769429913753),(241,864783497633407033),(242,999914579554418778),(243,684613117883637813),(244,1148547113099509926),(247,11437445232199427612719),(248,77077802709075819861975223),(249,213860246470686),(250,968382783818113177),(251,123158725607482),(252,1144014372990861369),(253,1058472920119435445),(255,15704457307),(256,128657894473834),(257,954863188640956473),(258,900819993112412217),(259,123157383151668),(260,123159530913850),(261,217708537167902),(262,117661972824128),(263,869295345343258793),(265,215509513912350),(266,1751936541212688388),(267,72846303955395498699202713),(268,69520835555694890955636889),(269,77077691938533336736612531),(270,123159531028564),(271,954869236425367636),(272,118790096345335697382801426),(273,14161297498),(274,129206375243866),(275,129206240960602),(278,1769950939722170372),(279,129206509461594),(281,1843290),(283,1679450),(284,9408920470160737263799),(285,9408686257138100986029),(286,51512757423111031642626292230807552055),(287,846779545894019226),(288,1744986),(290,13624369242),(291,1286234),(296,1053955576194228315),(297,1008922878455021659),(298,2509126512898866218748596343723545113155272855),(300,10920747242002669969446),(301,1603450795893104685),(302,100066832949305),(313,51509836397080758508655971240012611602),(314,279803768318201326599764410372),(315,15839535291),(316,544968543952085028),(333,117658147291287),(334,279798025736176287515788148740),(340,13134568215973757943826),(341,33853944816841030470172676),(347,128654135779368),(356,1040442027123564713),(359,8670929088578986623156),(364,8892402629447102455981),(369,1747458785141817348),(379,8560329699925943459990),(383,96717644530288698027581469),(386,140203706294487),(396,106115154485412),(402,7121289989798891954336),(409,1044962122244219075),(412,1062978718233084067),(421,873801694353637530),(423,140201558532279),(426,13423386818),(433,64986920870658028279595144),(440,140203907621051),(441,959370087005331609),(449,1148536116775346377),(460,15772328117),(461,8892235973167320187033),(471,131957100290205),(502,131957302050973),(516,15772328123),(526,12027664488512367419461),(538,140203236532411),(540,140203504967873),(547,71032620118606270661353630),(552,1058449279075770522),(557,12027664488512367419458),(568,2679077),(569,1035941177416278210),(580,7121298993149453263001),(603,15495751454661412470852),(608,1085496718316462281),(610,4464607518426269229111),(611,70126220951325229083672742),(620,64987548177061670326337688),(621,123159329726664),(622,13020651699),(644,767592345856569750032133455968),(646,1080987069898670284),(668,1148536115768615086),(701,1148547112696815799),(710,1085498367852232874),(729,140203773485214),(730,9408911463510231793814),(732,1144028117692047542),(736,140203706212539),(741,111225344864155834132070433),(745,8523413693780588945577),(766,6936791021115491508372),(774,846777347407585433),(793,1148531717319377078),(822,16174981301),(833,14093884491595690663998),(838,132507192090782),(907,1148549312391405783),(914,3547457),(928,3383643),(930,3416411),(933,3252503),(936,3186971),(943,1612350795918270511),(955,123159531028601),(966,3449143),(968,7416460405278793474198),(985,3252551),(986,819754098429468729),(993,3416405),(994,3514709),(1004,3514721),(1005,9372022455321329320094),(1016,128657088569428),(1022,1058450378587521197),(1025,140202833797310),(1026,1067452629435916436),(1028,4686017990756586233911),(1032,16175161532),(1041,3383679),(1044,846779546229661850),(1051,1008922876978339894),(1055,123710025162926),(1057,15906726044),(1068,1878036782298505236),(1070,1062978720179380399),(1076,16174981313),(1077,140203236450497),(1078,106115422937242),(1112,8523409190180961378457),(1116,837753101695590458),(1122,1607818056078630948),(1142,1144037462735388731),(1143,14295711871),(1153,107603032030833776471711840),(1167,15839535285),(1204,140203706294455),(1221,9371999958209550753903),(1257,140201558532283),(1268,131406740709536),(1269,864791195288543289),(1273,968389381894627481),(1278,15033172059),(1284,869299194237984922),(1285,16175177884),(1287,11437274092115052650534),(1288,15839273147),(1289,3383607),(1290,3088695),(1298,1148548761293119647),(1305,196828622020711),(1306,15772123292),(1308,3481959),(1309,8560329699926614810820),(1312,1843372),(1313,1745068),(1314,129208120131762),(1318,2941239),(1321,11437445230550160171049),(1322,1053965472335077482),(1331,8560311681679344820360),(1338,1878047777616207908),(1345,1040449725718405270),(1350,3088753),(1353,2924853),(1372,3481897),(1376,140202699579566),(1378,9371950397727291392174),(1383,3449209),(1387,8892402629444485013660),(1388,3416421),(1390,3416373),(1392,628945780359091657592909742250),(1394,17047486560),(1396,113262516822174),(1400,140203504885943),(1403,1612358493171146790),(1404,1612358493171146822),(1413,128657222787158),(1421,100064014581814),(1431,1013428127551529110),(1435,8892199942722308997289),(1440,8301904120816382165128),(1441,140202632290487),(1443,15772328129),(1447,14228693186),(1450,140202632339649),(1457,14228742341),(1462,8781690634857973596329),(1464,11363739320698083385380),(1467,96717644530285399425548319),(1468,1144031967324389497),(1469,195720318197837),(1471,11437274092115052650518),(1477,66527701696548),(1479,1071983718196240547),(1483,13577312605488510672937),(1487,1603343596931948585),(1488,1071985919434211494),(1493,1612349146650828835),(1497,123159530381337),(1499,116560715538516),(1501,3449191),(1503,11476992165),(1505,1612349146650828841),(1517,3481969),(1523,116560313409685),(1524,123156108107928),(1530,128657088274516),(1535,1058450378654703779),(1536,15772426421),(1543,14430134434),(1545,7527140881267734954138),(1546,8781708643209840279722),(1547,16175079611),(1548,1062978719843999914),(1551,16174981307),(1554,1941693),(1555,4464621033075992174633),(1557,846779546430947482),(1560,13691756731),(1567,13578415989046484197455),(1570,1693453527530406009),(1585,132506923311285),(1595,66527701671977),(1600,13134590733973505613865),(1601,1657386792662081613),(1602,104466155479210),(1606,11363577191111296720925),(1607,544996034964029478),(1609,139653681676340),(1614,1040449725517078678),(1616,1085491218207932576),(1623,1917114),(1624,8855473099851636269140),(1627,1080980466922553441),(1629,544992183921860649),(1636,72544109475046431921832072),(1638,67706930276892741375017096),(1639,10256777031044749778965),(1662,15033426016),(1667,9408879927317589729454),(1668,71637488735172821102379162),(1674,139653681234011),(1677,195720653479981),(1678,1008928924963709084),(1681,869295345141883030),(1684,999917328870596767),(1689,140203505017022),(1692,1085498367852429514),(1698,89464679908407982143356964),(1699,132506923311291),(1701,869299194237960362),(1703,8191322758108666937497),(1705,544996034964021289),(1709,206716306726953),(1710,11216124833512066236456),(1716,124258908332213),(1718,855785096552456355),(1719,7859159751647963676825),(1728,124259244089522),(1729,11363487116369903132708),(1739,8855513644349823500479),(1743,140203504623791),(1749,140202632339607),(1752,7084410014100092207255),(1774,139650057068596),(1779,106115154485396),(1791,1080995317913796767),(1792,1144030863786229881),(1793,1071985919098437788),(1796,9408852905718080520344),(1804,118211795779732),(1807,7896071247043240837177),(1808,128657222492246),(1815,6789217068525546659901),(1826,7527140876319328665753),(1855,9408915964910835785879),(1864,1148541614467506329),(1866,968391031027835033),(1870,968391030021103769),(1874,1058458075168858268),(1885,107602220121856116385284149),(1886,139653681938516),(1900,1062978719843868847),(1903,131957099847792),(1907,8523323606392395554974),(1909,1144037464883134590),(1929,206716306726967),(1937,99517749035165),(1951,1144037464882528377),(1953,8707921672961711890605),(1960,140203505017057),(1970,9408902456310104449197),(1979,128655075303478),(1990,106663500800151),(2006,111225344855154132972478505),(2007,959372836052836505),(2017,8892199941622730186912),(2018,8301904131263286288537),(2019,954862088324022309),(2022,16175079605),(2029,71335294173751263377039523),(2039,999917328266600627),(2041,927846539149631651),(2045,810731503931039785),(2050,116560715833428),(2055,123153826127957),(2063,15384967401379002228772),(2066,954852741670437013),(2071,1144024264971591765),(2077,594278926303858354391889772680),(2080,1008922877649428544),(2090,58337681405931763935813792),(2092,631421964218832994419017760942),(2095,846777347407716521),(2096,11437274093764252966934),(2099,100617462063273),(2125,13577312605488443564073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2173218 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5742968015169d 0x7200ac0450916 0x2ba4118822b01be 0x140c27e800d054e) (w 0x540d881b30612 0x48c5a0817f011e 0x6c402281b30346 0xab452040158612)) (q (w 0xc240d18417003b 0x2c00a81b10366 0x3a005c0db0f6a 0x6cc5a3800f8de2) (w 0x15741014015807e 0x2c4a78015011f 0x1a4c10b401581b6 0x18c4159828f01d2))) (q (q (w 0x23c4a740df8736 0x3dda005c0db0016 0x6cc0fc800b168e 0x1bc4120400b802a) (w 0x1bd43778b1a802b 0x23e0d983971286 0x2c1028567129d 0x747e2400b81b6)) (q (w 0x6cc005808f0362 0x1932005c0db0f6a 0xeac0d4401d845e 0x3a60788790811f) (w 0x210c12380411bb9 0x104649800b0622 0x210a078c00b0622 0x1bac37680e3048e)))) (q (q (q (w 0xa2091c1f901e2 0x104c1e7815d8dea 0xfc421805f033a 0x3c418481b30246) (w 0x3e091803f001e 0x2c3da81e70169 0xacc0478a0a80bf 0x3e007805e811f)) (q (w 0x1bb4119855d126d 0x2c18880411282 0x37c038405f8406 0x3c6376824081bf) (w 0x2c18880411282 0x894037400b80be 0x353a02fc64d05b2 0x17e56b805f0bda))) (q (q (w 0x762f3869d0039 0x48e12486a30c9d 0x284401f800b02b9 0x1bea0bfc00f0366) (w 0xe5c0e1400f801e 0x5fc0fc81b3001e 0x914609400b8016 0x3e1218f4302f2)) (q (w 0x8da0bcc05b0009 0x241bd417f8dda 0x3a0cec6d70bda 0x3a20d4c19d1832) (w 0x14c02f40e9832e 0x89c2f6864c80bf 0x65c56b8008832f 0x3d9452140098262))))) (q (q (q (q (w 0x13c4e141b19582 0xb601685f4809f 0x205c39282ff0185 0x16a410940c38646) (w 0x9744f580f88367 0x3a742ca808283cf 0x290a041c09703ce 0x2c40e4837304d6)) (q (w 0x419c52140978656 0x25c08a41c98106 0x25e07c80830392 0x34c03781d903c5) (w 0x1c1b982e105be 0x25c04182bd0612 0x260c19689268107 0x20e2ce8082812f))) (q (q (w 0x4162024c07f0091 0x8ec4e98ac11a0e 0x12454140d38706 0x14fc6d5853c8093) (w 0x78e1cc817c8393 0x17c20f3c6ed0009 0x3324533852d0bfa 0xe0c034850d0156)) (q (w 0xdcc82f8047057a 0x80e376819483f3 0x75c17281d90335 0x1bb468a419b85ca) (w 0x4b62ca812c83b3 0xb20a0c5950281 0x1b7c4068ad90ace 0x50474a8437009e)))) (q (q (q (w 0x78c041866d025a 0x1bb40ad402d8b2a 0xb61cc802c809f 0x20e2ca82030481) (w 0x4aa055c0ab1991 0x1fc055412d8b2a 0xaf482f86db008e 0x32ba023c5950cda)) (q (w 0x11c096802701a6 0x290c2ce80d90a5a 0x11e041866d005a 0x290c0cd80270255) (w 0x9e0238595005a 0x36436d81f90255 0x9c15e8a430b3a 0x20c2ca866d005a))) (q (q (w 0x360402485f0804f 0x75c29784490066 0x3fc6b78a4301b2 0x78c2ca802701a2) (w 0xe640408399005a 0xb660b8cae804f 0x622012c6f50049 0x4d434640478682)) (q (w 0x102402e40098012 0x802024c08301de 0x20c01f84090de2 0x117c080407f8b2a) (w 0x94406984dd0892 0xe0c60f803f1486 0x1fc204859d1862 0x7ba024c0830092)))))) (q (q (q (q (q (w 0x32ba03fc75f149a 0x39fc2a240818092 0x264065870f08da 0x4da034c0690286) (w 0x380c32a806b09c6 0x1a6c01f81bf0376 0x3862035ca450bce 0x2a40578a8306aa)) (q (w 0x3bc2888d8100d6 0x12404182cf0bce 0x1a2035c081004e 0x165403580330a22) (w 0x28cc32a40698106 0x17bc36d81bf0436 0xfc2ce81370a22 0x3d4006406b8706))) (q (q (w 0x19ac0d88f650a7e 0xe0c03581371486 0x1ae288803f0b3a 0xfc37a896703ee) (w 0xb3c36f88131472 0x6f404180ef0102 0x12401380690b2a 0x117c35185388103)) (q (w 0x2574019806b03e2 0x204c51c89670ace 0x20465786df13fa 0xfc02481bd00d2) (w 0x1bd401385950106 0x1240ae8083007e 0x3422013c083007e 0x4ba024d02501ae)))) (q (q (q (w 0x1bc411940118022 0x1ae376823280d3 0xb8c021829d0d85 0x16e41258c148103) (w 0x20e6b480cd181e 0x269204cc39d0325 0x2a6013806b205e 0x2b82055c317141d)) (q (w 0x35a40418c0f0496 0x179c15f839d0132 0x26603580048107 0x1ef404040a98152) (w 0x2c2c2a587f08103 0x2940138b79004e 0x4615f8010815f 0x28ec009862b03b5))) (q (q (w 0x1bc28184c90466 0xafc01d826d00ea 0x1d613b83ed073a 0x2cbc64e8ee7181d) (w 0xb7c02481111162 0x9dc1f680750116 0x1f02024c39d057e 0x10e20e80430f66)) (q (w 0x3dc14587db06f9 0xbdc08d84dd1f1a 0x18ac2df883f0666 0x1d6233817b01aa) (w 0x30fc0e884710839 0x28e4001909b0c02 0x204c0d68ad917b6 0x2e2c07e81a5101a))))) (q (q (q (q (w 0x275c32c80050dbe 0x22e4e889db1316 0xc5c48581a712b1 0x1240458097065e) (w 0x2a423b802705a2 0x260c00280af0a62 0x30fc021404980d6 0x262c4e886bd0c02)) (q (w 0x110c03a8bdb1472 0x1b7c07e89271026 0x1244a0813918ee 0x275c4d289db0cb2) (w 0x2bc298806b000a 0x2a423b85db004e 0x3f1c6a24043995e 0x11c08a4049922e))) (q (q (w 0x6641718b7a808f 0x2c2045c21303e6 0xc840b68133008e 0xb24263404781f2) (w 0x2be2f3862b03fa 0x7cc04580590101 0x9c035804c80b3 0x10146ae8402809b)) (q (w 0x32e0e6816a8103 0x5ba066c06b13b5 0xbe4277825516c6 0x2cbc27e846301e6) (w 0x441ee83db001a 0x159448540d1858a 0x187c04988b101a7 0x249c0e68d4503c2)))) (q (q (q (w 0x179c04180751282 0x204c55c80cd08ce 0x2a4021804d0dbe 0x1d60358027134a) (w 0x2694646810b1281 0x8c2fa4093804e 0x95c0f680e10d6e 0x74c03282ed080a)) (q (w 0x24c02c83bd02ca 0x2b6423b85db0cfe 0x284c5ed880d15ba 0x219c40b87251016) (w 0x27444ac875f134a 0x204c51c80cd00ea 0x2a402180270dbe 0xd34069402380d6))) (q (q (w 0xafc1ce814d05be 0x1502032c027134a 0x1e41768c0f01ba 0xb5c16a81c507ee) (w 0x115c360865d003e 0x203456e84cf187e 0x2eac4058a1317b6 0x204c51c860108a6)) (q (w 0x111c2a040938dbe 0xbb406e8b2f0a86 0x24c02c8161077a 0x249c0328941191a) (w 0x2f0c0f0800308a6 0x1d7c01181a50c02 0x33423b85db12b2 0x2f6c4068add15b2))))))) (q (q (q (q (q (q (w 0x202c50988131472 0x269443380a90dbe 0x2744021804d004e 0x20fa001c06b00ea) (w 0x4600880d107b6 0x12a011c1df01a5 0x21646408167017e 0x1640118927053e)) (q (w 0x1a040088941191a 0x11dc2ed86730cfe 0x2f6c4068add15b2 0x205c39288131572) (w 0x2694433835f0dbe 0x3fcc607401193a2 0x3cc4f98b2f060e 0x78422980d3058a))) (q (q (w 0xc00881a50c02 0x1ac4d2807513a2 0x1b7c4098a39019a 0x2a4021804d004e) (w 0x2e82008c0e50007 0x1bd4119402388ce 0xe001801112de 0xc008c06b1305)) (q (w 0xc5c03589588007 0x77c485404b8006 0xcbc025806b012e 0x44001804d0086) (w 0x1141b140038132 0x1ac60b815a8023 0x1bea001c0030466 0x9c75e4043873a)))) (q (q (q (w 0xc0ca8cfd0aba 0xc0e581948097 0xc572404b8096 0x1340138cb6809b) (w 0x257c041804880b3 0x8c3778b6d03c2 0xc0ca802708ce 0x2ae43bb804b0bce)) (q (w 0x19cc18b8f131026 0x19601380030066 0x303c19681fb0091 0x8c5c7891703c2) (w 0x1ddc2f384670ba6 0x12633988131572 0x356c03ac5d3122d 0x1944a480490eee))) (q (q (w 0x12c2f380030066 0x172a024c02700b2 0x320c17f8037053a 0x42c5ed87251262) (w 0x1a0c2d78813102e 0xefc18b88091e26 0x1d410e4037908e 0x34a40064065972e)) (q (w 0x195c42e801d0212 0x204c0298bdb00ca 0x20c0de86df0dda 0x401401b89490066) (w 0xc0ca80270092 0x164026804b0bce 0x8dc0038a34801b 0x15740064007848e))))) (q (q (q (q (w 0x2bc4a4400d809a 0x356c7898309122e 0x2b3c3bb855d0dbe 0xc013800d104e) (w 0x12a006c04d0096 0x15744b940498216 0x360268027001a 0x91c11b8c311469)) (q (w 0x1bb4377896b009b 0x16600181950096 0x1bb4377804d12cd 0x12c00680590cfa) (w 0x33f202cc003032a 0x168c0c84065996e 0xc1c079817680eb 0xb1403a87010766))) (q (q (w 0x14c4a481e108a6 0x401401b8c8f15f2 0x204c51c899d0066 0x1bb436f880b1046) (w 0x164032855d037a 0x12c006804919fa 0x41040138003032a 0x12a006c003004e)) (q (w 0x1bb40068145009a 0x33f2006c003032a 0x1dec04040378006 0xda024c077010e) (w 0x8dc75240378aba 0x241ce8c2b048e 0x16bc024404d8cc6 0x89c04e40498b5a)))) (q (q (q (w 0x30c407381e508a2 0x12bc2b5874d00a6 0x16bc02481dd132e 0x1c942d185ad0b56) (w 0xdfc4144049902e 0x9cc02f80510212 0x60426e809d00fa 0x1c043398687032e)) (q (w 0xbb4529825b0092 0x208c509872503de 0x202c40b8ad915ba 0x267409e8931101a) (w 0x1acc423899b1292 0x14c479f8bb302ee 0x9c3bb80c50982 0x1340de86630012))) (q (q (w 0x403c001800d0096 0xefc00180271e7e 0x9c00188371e7e 0x13637782088093) (w 0x9c79f90410092 0x91c03740498006 0x30c41bd80518486 0x198c0048237058a)) (q (w 0x14c013900480a7 0xdc006804b0092 0xde00180271e7e 0x79412182270695) (w 0x198c0048c310356 0x30c402883788093 0x9240ce8ed880a3 0x88c0248051158a)))))) (q (q (q (q (q (w 0x198c0048c3108a2 0x70c11b804b001a 0x70a004c037000a 0xdc002800900a6) (w 0x2472004c04b001a 0x2b644cd89370196 0x9c3768f3e801b 0x240f380090006)) (q (w 0xf8c00980a68007 0x98c4028c851856 0xfc1ce82bf1482 0x1a941a74009923e) (w 0x32ba01bc96900c6 0x1267e683af0012 0x282c79181530075 0xee1ce82bf0086))) (q (q (w 0xafc04885b30b81 0x1240624043873a 0x60a024c003004e 0xfa426c8d971162) (w 0x24137826d0c66 0xf41d78a410392 0x247c2de8803060a 0x2952004c0031f9a)) (q (w 0x9c004804b8de2 0x260248003007e 0x1264ce8cbb122d 0x7847898a150155) (w 0x1a6c02180230412 0x20dc82080c50eee 0xc0048c01004e 0x300402180c48047)))) (q (q (q (w 0xc01380090087 0x3fbc717840280a3 0x4842e8818702e6 0x14e1a68045199a) (w 0x14c284855d0091 0x8241da8b7f01ba 0x205c509872500a2 0x5dc0118f131016)) (q (w 0x20dc18b80c50eee 0xc0048c012082 0x1b45204009804e 0x309c4d04023829e) (w 0x2a347d64049922e 0x26ac70f89190dbe 0x1242a589ad135e 0xdc02a86730046))) (q (q (w 0x57c7e68c0112d2 0xc01380c5041a 0x5c2011c00905a2 0xf41f3818509fa) (w 0x9c4018e910276 0x4343bb40378006 0x24011803702ee 0xa004c003004e)) (q (w 0x6ca011c00900ba 0x37fc51240378b4e 0xc02180228093 0xc01f815d004e) (w 0x10d465740098012 0x92011c0031ea2 0x152c71040198032 0x4c11f402597ea))))) (q (q (q (q (w 0x9dc0cf8a41184a 0x7244e98c0f13d2 0x200c18280491c12 0x9c1b880250b7a) (w 0x92009c003007e 0x10e001803f004e 0x5c2f2850708e5 0x36c460781750a86)) (q (w 0x18cc0e48d9707d2 0x16f44018305007a 0x8c00180130086 0x4e001803f0032) (w 0xc00980950231 0x73c1c48d828027 0xc009805c802f 0x4e001803f0032))) (q (q (w 0x9c009804b007d 0xff406140198006 0x8f42da402387f6 0xf634d85e708ce) (w 0xbc2ef80230d81 0x204c5ed8199006e 0x8e13a88150fb2 0x303c22f811f2075)) (q (w 0x181c0f08079013a 0x88402287b308b6 0x3f1c10584370876 0x30fc2fa802f038a) (w 0x12bc32e8c831716 0x211c23b85310046 0x204c51c8bdb1336 0x20344d08ad91a36)))) (q (q (q (w 0x3c4c4058a1303de 0x131422985b48047 0x177c83086b901ba 0x62c1de8b770b66) (w 0x284c01f81610b52 0x1c9440a87d91016 0x42017cf13102e 0x78403c81731a3a)) (q (w 0x1d2c20d8ccf05de 0x14c4109820b045a 0x13cc2ef4011816e 0x3f1c05d80110b4e) (w 0x413c82d5038a 0x15c09f818f0716 0xfc5db802f0046 0x1f644cd88471766))) (q (q (w 0x268456c8d1b102a 0x26740f7880d15ba 0x5dc0628777007a 0x202c50981bd0082) (w 0x6820809b1e26 0x20dc000855d13f9 0xc01f80270032 0x1ea000c0090026)) (q (w 0x2dc46a2820903c2 0x15747e389171342 0x204c56e8ab9001a 0x41407986df101a) (w 0x5dc06290410142 0x10401381bd0002 0x600980030012 0x5a006c09b03fd)))))))) (q (q (q (q (q (q (q (w 0x29d2008cd1b1526 0x7a40be4017839a 0x5c3b2821103c2 0x119c08a81cd053e) (w 0x32407c804701da 0x28a00cc0cf0ab6 0xaa401080e1024e 0x8656c85f70bea)) (q (w 0x18042f68453036d 0x1e945608bbb0246 0x6045bb8c0f02e6 0x8432b86b50d76) (w 0x16a40c585b30bbe 0x2b74646803f02c2 0x7c24b85728047 0x360c16a81c70252))) (q (q (w 0x3745f3811c805f 0x1e34124906106f2 0x1b040b988011582 0xdfc1fe83f917fe) (w 0xba01bc1870082 0xaa432e82e30ea2 0x274c01b82d5017a 0x13342d3867f0bbe)) (q (w 0x1d14011808b04ea 0x323403f8ad91a36 0xfc02086f515ba 0x180421085728047) (w 0x5a407081ed042a 0xbb417582e30d6e 0x16a41de802116ee 0x8656e8c8d0e8a)))) (q (q (q (w 0x115c00f81470a51 0x30fc3008bab1906 0x1c94010808b0cfe 0x1f743c68bbb17b6) (w 0x11401187d50fae 0x323437a81150052 0x1bc403f80e3002e 0xfc08380db0016)) (q (w 0x1f0c05c855b0192 0x10456c8d1b15ba 0x32c08a4017815a 0x10456c8017031a) (w 0x324062817701f2 0x5e08780b90ab6 0x125405e8ccf02ad 0x1f1422184b70a52))) (q (q (w 0x1840cc82e30e96 0x84c0f9820b0fce 0x15ca00fc08b04ea 0xaa421087df0e82) (w 0x5a4070860102b2 0x177c17686b90d76 0x16a40c583bd16ee 0x1fb43e987a30f16)) (q (w 0x16d438b85428043 0x114c17680dd0047 0x1804360817d07f6 0x7c2d3867f0bbe) (w 0xfc083802104ea 0x1ffc3f687d30f16 0x562008c01100fe 0x10f42ef86bb0d72))))) (q (q (q (q (w 0x52c2948571024a 0x323420387850f8a 0x440c780c10716 0x41c02080db0016) (w 0x1f4c3d180ad007e 0x78404f80228023 0x73414f821102fa 0x63407981150266)) (q (w 0x6400b87650022 0x5dc07c8041019e 0x3242a3855f018a 0x3408780b90ab6) (w 0xfc01380130002 0x245a000c0030012 0x1bbc6a9895f043e 0xe4a4899d1962))) (q (q (w 0x3aea004c02b0001 0x364cf8931043e 0x275a008cffb01d5 0x4015806b00d2) (w 0xab47ed81a88027 0x8dc421806f0486 0x5e0008397048e 0x66078801302ed)) (q (w 0x28243fe80d702a1 0x259200fc001057e 0x3c03740219172 0x42f3801d046e) (w 0x1574001400f9086 0x1bb41208247001e 0xe0098cfd0002 0x4078855d043d)))) (q (q (q (w 0x1dda00ec01319fa 0x32011c0351f5e 0x2b6448180f10aba 0x8c0008c45101a) (w 0x640098001003a 0xc76f400d8006 0x1344778003801a 0x2001c0130006)) (q (w 0x4154521400d968e 0xf241cb833b0033 0x2e7c482401d8002 0x7415b82070ad6) (w 0x2fa436f880d15b2 0x4436800d19fa 0x4200ec0130006 0x2fa400e83090032))) (q (q (w 0x41cb83c910da 0x4647780030026 0x93a00cc1310109 0x352c19290551ada) (w 0xf2443682c517d2 0x32bc000833b072e 0x4c0088176803b 0xb143fe80188023)) (q (w 0x1bb400083c910da 0x8e00188ef0033 0x4c00180190411 0x348c08140238046) (w 0x9e07981f501d2 0xca011c6ef0045 0xc00980010226 0x460118caf0022)))))) (q (q (q (q (q (w 0x41e48b47003d 0x418c81d50042 0x41e48d4a803f 0x7c5df80210053) (w 0x4418c82bd0026 0x7e37780030002 0x86001817f029d 0x1b43298253044d)) (q (w 0x2efc06381db0bda 0xce425e8e448057 0x845df802b03ae 0x4c30683731086) (w 0xc646f382bd074e 0x4400f80030002 0x7c009801c803f 0xa4657401d8006))) (q (q (w 0xc6400e8021977e 0xc00882bd0002 0xe4010401d803e 0xc6415e80130eee) (w 0xc00e8373003e 0xe0008011074e 0xe00180231dbd 0x3cfa007c247001d)) (q (w 0x460018013001a 0x4479f801513ad 0xca001c0030026 0x40b1801190d6) (w 0x6bc65740138006 0x45a38013002b 0x554019401d8006 0xc01f804b0002)))) (q (q (q (w 0x8621c8000803f 0x27a460781a301f5 0x2d540e485431b2e 0x200c2de830507b2) (w 0xc00880008047 0x45a3801e8023 0x400a801e8057 0x46008802b0006)) (q (w 0x8400081630045 0x9200ac0030022 0x8401f8015003a 0xca008c0030022) (w 0xc008857b15e2 0x8e465740158002 0xc0088013002a 0x1bb400b81c28007))) (q (q (w 0x4e0018011800a 0x140a286ed001d 0x407c3f6400f8006 0x2b40f5801b15ee) (w 0x23b400680b9001e 0x14067800b01b6 0x2d40098115039a 0x640a2400d8006)) (q (w 0x34007c003000a 0xc00281cb001b 0x560aa805c8027 0x4e00180010026) (w 0x6601f802103fd 0x4e00180130132 0x5e37680170289 0x4c1d381a10021))))) (q (q (q (q (w 0x292008c0030002 0x4c00883a70342 0x6aa008c0030002 0x4e00080b30cde) (w 0x7600083970119 0x200cc0190009 0x380400c401f8062 0x66008801f00d6)) (q (w 0x40d183531941 0x8c43480188047 0x5dc00cc0010022 0x404780b28047) (w 0x9600880230dda 0x3baa013c02701bd 0x8c0478027004a 0x64008801f0002))) (q (q (w 0x46008800110d2 0x38c001805b0111 0x1bf400180168033 0x840da815c802f) (w 0x400b8005007e 0x72c00bc0030022 0x5c07181790006 0xf2459b40178006)) (q (w 0x86000833b072e 0x204410783a90499 0x34e42c686d70bde 0xacc367807109b6) (w 0x2433180210002 0x9600980168047 0x122406940278dda 0x8c4d2868d07a6)))) (q (q (q (w 0xacc03988690136 0x5c0108caf0002 0x37c4ca4021804e 0x198c4d2815f0a92) (w 0x400888690136 0x9c0128d150047 0x32ba012c021002e 0x8c00080250382)) (q (w 0x8600b80270042 0x26cc0e0809b195d 0x400b80110042 0x3c0e54011804e) (w 0x2c2002c003000a 0x34cc10c80b90abe 0x43c0088d9f168e 0x2d0c1ea870709da))) (q (q (w 0xc002817d0002 0x13a007c013000b 0x1404d800f1a8e 0x5e657800f8002) (w 0x10540dc82b1049d 0xa6c5f483071f86 0xb14014801d067a 0x5c1cb83c910da)) (q (w 0x3e0008005001e 0x5c089886902ed 0x160008005001e 0x2ae412c81490555) (w 0x19c4098279096a 0x31dc7e381eb0036 0x245c4ce88ed0dbe 0x157441b88471262))))))) (q (q (q (w 0x2c00881d90c7a 0xc00f86b3000a 0x13043f8400f93fa 0x3c79f87770aba) (w 0xcc001801f13fa 0x443480030026 0x4e052800f8006 0x400980730019)) (q (w 0x400a800d801e 0x2312009c0c5001e 0x6840e68b9f06fe 0x344348117019e) (w 0x3c08a80b50026 0x1400880010016 0x4631803a800b 0x140018c63195e))) (q (q (w 0x16c052800b8002 0x79a006c00b01c6 0x2c00083a70342 0x340028007000a) (w 0x2002c02d0003 0x1600280018012 0x400280030031 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h50 h52 h58 h59 h61 h64 h110 h114 h122 h123 h126 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2173218 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,Z937,(R Z1609 u64 64),(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u71 Z309 71),Z3952,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1142 71),Z1828,Z2813⟩,⟨⟨Z526,Z4024,Z526,Z526⟩,(R Z1371 u123 123),Z2045,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4099,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1482,Z2315,Z3566⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3875,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z984,(R u1 Z1653 1),Z2678⟩,⟨⟨(R u1 Z373 1),Z3970,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1184,Z1889,Z2846⟩,⟨⟨(R Z578 u108 108),Z4043,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1387,(R u121 Z2109 121),Z3335⟩,⟨⟨Z781,Z4119,Z781,Z781⟩,(R u126 Z1517 126),(R u110 Z2377 110),Z3614⟩⟩,⟨⟨⟨Z161,Z3912,Z161,Z161⟩,Z1037,(R u50 Z1707 50),Z2727⟩,⟨⟨Z440,Z3988,Z440,Z440⟩,(R u121 Z1251 121),(R u70 Z1944 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4062,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1409,(R (R Z2220 u108 108) u123 123),Z3386⟩,⟨⟨(R u65 Z837 65),Z4141,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1544,Z2416,Z3691⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3932,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1091 70),Z1775,(R Z2777 u62 62)⟩,⟨⟨Z486,Z4006,Z486,Z486⟩,(R Z1318 u122 122),(R u71 Z1994 71),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z686,Z4080,Z686,Z686⟩,(R Z1449 u25 25),(R u44 Z2237 44),Z3505⟩,⟨Z898,Z1575,(R u110 Z2463 110),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,Z947,Z1614,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z313 71),Z3956,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),(R Z1846 u108 108),Z2833⟩,⟨⟨(R u44 Z540 44),Z4029,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1375,Z2059,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z745,Z4104,Z745,Z745⟩,Z1492,(R u110 Z2360 110),Z3572⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3886,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z992,(R u65 Z1676 65),Z2682⟩,⟨⟨(R u65 Z402 65),Z3974,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1196,(R Z1900 u69 69),Z2853⟩,⟨⟨(R Z601 u5 5),Z4048,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1391,(R (R (R Z2142 u41 41) u46 46) u58 58),Z3351⟩,⟨⟨Z789,Z4124,Z789,Z789⟩,(R u126 Z1522 126),Z2386,Z3619⟩⟩,⟨⟨⟨Z189,Z3918,Z189,Z189⟩,Z1045,Z1721,Z2739⟩,⟨⟨Z451,Z3992,Z451,Z451⟩,(R u121 Z1258 121),(R u70 Z1950 70),(R Z2906 u128 128)⟩,⟨⟨(R u6 Z650 6),Z4066,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1413,(R u44 Z2225 44),Z3422⟩,⟨⟨Z856,Z4146,Z856,Z856⟩,Z1561,Z2421,Z3721⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3938,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1099 70),Z1783,(R u126 Z2787 126)⟩,⟨⟨Z501,Z4010,Z501,Z501⟩,Z1322,(R u71 Z2002 71),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨(R u7 Z697 7),Z4085,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1459,(R u44 Z2241 44),Z3512⟩,⟨Z905,Z1581,(R u121 Z2528 121),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z973 u52 52),(R Z1635 u128 128),Z2626⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3960,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),(R Z1850 u108 108),Z2837⟩,⟨⟨Z556,Z4034,Z556,Z556⟩,Z1379,(R u121 Z2093 121),Z3317⟩,⟨⟨Z758,Z4109,Z758,Z758⟩,Z1508,(R u126 (R u110 Z2365 110) 126),Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3902,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1002,(R u65 Z1684 65),Z2692⟩,⟨⟨(R u65 Z409 65),Z3980,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1204,(R u6 Z1912 6),Z2857⟩,⟨⟨Z616,Z4052,Z616,Z616⟩,Z1395,Z2170,Z3373⟩,⟨⟨(R u65 Z821 65),Z4129,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1528,Z2394,Z3644⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3922,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1057,(R Z1745 u114 114),(R Z2750 u125 125)⟩,⟨⟨Z463,Z3996,Z463,Z463⟩,Z1269,(R u7 Z1967 7),(R Z2910 u128 128)⟩,⟨⟨(R u70 Z667 70),Z4071,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1417,(R u44 Z2229 44),Z3441⟩,⟨⟨Z866,Z4157,Z866,Z866⟩,Z1565,Z2427,Z3756⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3944,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1105,Z1794,(R Z2802 u114 114)⟩,⟨⟨Z507,Z4016,Z507,Z507⟩,(R Z1347 u59 59),Z2011,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u71 Z714 71),Z4090,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R u61 Z2292 61),Z3521⟩,⟨Z921,Z1585,(R Z2537 u114 114),Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3865,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z977 u52 52),(R Z1639 u128 128),(R Z2642 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3964,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1172,(R Z1874 u5 5),Z2841⟩,⟨⟨Z565,Z4038,Z565,Z565⟩,Z1383,(R u121 Z2102 121),Z3321⟩,⟨⟨Z772,Z4114,Z772,Z772⟩,Z1512,(R u126 (R u110 Z2369 110) 126),Z3598⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3908,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1031,(R u50 Z1696 50),(R Z2696 u114 114)⟩,⟨⟨Z424,Z3984,Z424,Z424⟩,Z1213,(R u70 Z1935 70),Z2869⟩,⟨⟨(R Z627 u69 69),Z4057,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1405,Z2211,Z3380⟩,⟨⟨(R u65 Z830 65),Z4135,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1538,Z2412,Z3663⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3928,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1074 6),Z1760,(R u50 Z2754 50)⟩,⟨⟨Z472,Z4000,Z472,Z472⟩,Z1296,(R u7 Z1978 7),(R u121 Z2944 121)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4076,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1421,(R u44 Z2233 44),Z3469⟩,⟨⟨Z882,Z4162,Z882,Z882⟩,Z1570,Z2434,Z3762⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3948,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1127 7),(R u44 Z1801 44),Z2809⟩,⟨⟨Z519,Z4020,Z519,Z519⟩,Z1354,Z2033,(R u126 (R u110 Z3204 110) 126)⟩,⟨⟨(R u71 Z723 71),Z4094,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),(R u110 Z2306 110),Z3548⟩,⟨Z929,Z1590,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R u1 Z15 1),(R u1 Z15 1)⟩,Z939,(R Z1610 u64 64),(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u71 Z310 71),Z3953,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1144 71),Z1831,Z2814⟩,⟨⟨Z527,Z4026,Z527,Z527⟩,(R Z1372 u123 123),Z2048,Z3257⟩,⟨⟨(R u71 Z732 71),Z4101,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1483,(R Z2328 u125 125),Z3568⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3880,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z985,(R u65 Z1670 65),Z2679⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3971,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1186,Z1890,Z2847⟩,⟨⟨(R Z579 u108 108),Z4044,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1388,Z2112,Z3337⟩,⟨⟨Z784,Z4120,Z784,Z784⟩,Z1518,Z2382,Z3615⟩⟩,⟨⟨⟨Z163,Z3914,Z163,Z163⟩,Z1039,(R u50 Z1710 50),Z2730⟩,⟨⟨Z443,Z3989,Z443,Z443⟩,(R u121 Z1252 121),(R u110 (R u70 Z1946 70) 110),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4063,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1410,(R (R Z2221 u108 108) u123 123),Z3388⟩,⟨⟨Z840,Z4142,Z840,Z840⟩,Z1545,Z2418,Z3708⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3933,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1093 70),Z1777,(R u126 Z2781 126)⟩,⟨⟨Z490,Z4007,Z490,Z490⟩,(R Z1319 u122 122),(R u71 Z1997 71),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z688 7),Z4081,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1455,(R u44 Z2238 44),Z3508⟩,⟨Z900,Z1576,(R u110 Z2465 110),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,Z950,Z1615,Z2621⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3957,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1152 71),(R Z1847 u108 108),Z2834⟩,⟨⟨(R u44 Z545 44),Z4031,(R u44 Z545 44),(R u44 Z545 44)⟩,Z1376,Z2060,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z749,Z4105,Z749,Z749⟩,Z1493,(R u126 (R u110 Z2361 110) 126),Z3574⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3897,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z998,(R u65 Z1679 65),Z2683⟩,⟨⟨(R u65 Z403 65),Z3977,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1198,(R Z1901 u69 69),Z2854⟩,⟨⟨(R Z602 u5 5),Z4049,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1392,(R u110 Z2150 110),Z3352⟩,⟨⟨Z790,Z4126,Z790,Z790⟩,(R u126 Z1523 126),Z2388,Z3620⟩⟩,⟨⟨⟨Z190,Z3919,Z190,Z190⟩,Z1048,Z1730,Z2742⟩,⟨⟨Z457,Z3993,Z457,Z457⟩,(R u121 Z1260 121),(R u110 (R u70 Z1951 70) 110),(R Z2907 u128 128)⟩,⟨⟨(R Z656 u46 46),Z4067,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1414,(R u44 Z2226 44),Z3425⟩,⟨⟨(R u50 Z858 50),Z4153,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1562,Z2422,Z3722⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3941,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1100 70),Z1784,(R u126 Z2788 126)⟩,⟨⟨Z503,Z4013,Z503,Z503⟩,(R (R Z1344 u25 25) u59 59),(R u71 Z2003 71),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u7 Z703 7),Z4086,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,(R u44 Z2242 44),Z3515⟩,⟨Z907,Z1582,(R u121 Z2529 121),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z974 u52 52),(R Z1636 u128 128),Z2627⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3961,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,(R Z1851 u108 108),Z2838⟩,⟨⟨Z559,Z4035,Z559,Z559⟩,Z1380,(R u121 Z2096 121),Z3318⟩,⟨⟨Z761,Z4110,Z761,Z761⟩,Z1509,(R u110 Z2366 110),Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3904,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1003,(R u65 Z1685 65),Z2693⟩,⟨⟨(R u65 Z412 65),Z3981,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1207,(R u6 Z1918 6),Z2859⟩,⟨⟨Z618,Z4053,Z618,Z618⟩,Z1402,(R (R Z2196 u41 41) u59 59),Z3375⟩,⟨⟨(R u65 Z824 65),Z4131,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2409,Z3645⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3923,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1063 6),Z1746,(R Z2751 u125 125)⟩,⟨⟨Z466,Z3997,Z466,Z466⟩,(R (R Z1291 u25 25) u58 58),(R u7 Z1973 7),(R Z2911 u128 128)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4072,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1418,(R u44 Z2230 44),Z3445⟩,⟨⟨Z872,Z4158,Z872,Z872⟩,Z1566,Z2430,Z3759⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3945,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1110,Z1795,Z2806⟩,⟨⟨Z510,Z4017,Z510,Z510⟩,(R (R Z1348 u25 25) u59 59),Z2019,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u71 Z717 71),Z4091,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1471,(R (R Z2298 u41 41) u46 46),Z3524⟩,⟨Z925,Z1586,(R u50 Z2560 50),Z3792⟩⟩⟩,⟨⟨⟨⟨Z35,Z3866,Z35,Z35⟩,Z979,Z1640,(R Z2644 u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3967,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1174,Z1881,Z2843⟩,⟨⟨Z574,Z4039,Z574,Z574⟩,Z1384,(R u121 Z2104 121),Z3325⟩,⟨⟨Z775,Z4115,Z775,Z775⟩,Z1513,(R u126 (R u110 Z2371 110) 126),Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3909,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,(R u50 Z1699 50),(R Z2699 u114 114)⟩,⟨⟨Z427,Z3985,Z427,Z427⟩,Z1215,(R u70 Z1938 70),Z2875⟩,⟨⟨(R Z628 u69 69),Z4058,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1406,Z2214,Z3382⟩,⟨⟨(R u65 Z832 65),Z4136,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1539,Z2413,Z3674⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3929,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1077 6),Z1768,(R u50 Z2759 50)⟩,⟨⟨Z473,Z4003,Z473,Z473⟩,Z1307,(R u71 Z1988 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4077,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1422,(R u44 Z2234 44),Z3470⟩,⟨⟨(R Z894 u114 114),Z4164,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1571,Z2435,Z3763⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3949,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1129 7),Z1803,Z2810⟩,⟨⟨Z521,Z4021,Z521,Z521⟩,Z1360,Z2038,(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z726 71),Z4096,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1479 u125 125),(R u110 Z2307 110),Z3550⟩,⟨Z931,Z1595,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z942,(R Z1612 u64 64),(R (R Z2617 u49 49) u52 52)⟩,⟨⟨(R u71 Z311 71),Z3954,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1146 71),Z1832,Z2817⟩,⟨⟨Z529,Z4027,Z529,Z529⟩,(R Z1373 u123 123),Z2049,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z735,Z4102,Z735,Z735⟩,Z1484,(R u110 Z2356 110),Z3569⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3881,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z986,(R u65 Z1673 65),Z2680⟩,⟨⟨(R u65 Z396 65),Z3972,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1191,Z1892,Z2849⟩,⟨⟨Z587,Z4045,Z587,Z587⟩,Z1389,Z2117,Z3339⟩,⟨⟨Z786,Z4122,Z786,Z786⟩,Z1519,Z2383,Z3616⟩⟩,⟨⟨⟨Z187,Z3916,Z187,Z187⟩,Z1041,Z1715,Z2733⟩,⟨⟨Z448,Z3990,Z448,Z448⟩,(R u121 Z1255 121),(R u70 Z1947 70),Z2886⟩,⟨⟨(R u6 Z641 6),Z4064,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1411,(R Z2222 u123 123),Z3403⟩,⟨⟨Z845,Z4143,Z845,Z845⟩,Z1546,Z2419,Z3713⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3934,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1095 70),Z1778,Z2782⟩,⟨⟨Z493,Z4008,Z493,Z493⟩,(R Z1320 u122 122),(R u71 Z1999 71),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z691 7),Z4082,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1456,(R u44 Z2239 44),Z3509⟩,⟨Z902,Z1578,(R (R Z2486 u108 108) u128 128),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,Z1619,Z2623⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3958,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),Z1848,Z2835⟩,⟨⟨Z548,Z4032,Z548,Z548⟩,Z1377,Z2061,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z751,Z4107,Z751,Z751⟩,(R Z1505 u62 62),(R u110 Z2362 110),Z3575⟩⟩,⟨⟨⟨Z88,Z3898,Z88,Z88⟩,Z1000,(R u65 Z1681 65),Z2690⟩,⟨⟨(R u65 Z405 65),Z3978,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1200,(R Z1902 u69 69),Z2855⟩,⟨⟨Z609,Z4050,Z609,Z609⟩,Z1393,(R u110 Z2161 110),Z3353⟩,⟨⟨(R u1 Z795 1),Z4127,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u126 Z1525 126),Z2390,Z3641⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3920,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1051 u69 69),(R Z1742 u114 114),(R Z2747 u125 125)⟩,⟨⟨Z459,Z3994,Z459,Z459⟩,(R u121 Z1261 121),Z1958,Z2908⟩,⟨⟨(R u70 Z661 70),Z4068,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,(R u44 Z2227 44),Z3427⟩,⟨⟨(R u50 Z860 50),Z4154,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1563,Z2424,Z3733⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3942,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),Z1786,(R u126 Z2793 126)⟩,⟨⟨Z504,Z4014,Z504,Z504⟩,(R (R Z1345 u25 25) u59 59),(R u71 Z2004 71),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u7 Z704 7),Z4087,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1465,(R u44 Z2243 44),Z3517⟩,⟨Z913,Z1583,(R u121 Z2531 121),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z975 u52 52),(R Z1637 u128 128),Z2639⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3962,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,Z1857,Z2839⟩,⟨⟨Z561,Z4036,Z561,Z561⟩,Z1381,(R u121 Z2098 121),Z3319⟩,⟨⟨Z768,Z4112,Z768,Z768⟩,Z1510,(R u126 (R u110 Z2367 110) 126),Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3906,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1025 u5 5),Z1687,(R Z2694 u114 114)⟩,⟨⟨Z417,Z3982,Z417,Z417⟩,Z1210,(R u6 Z1924 6),Z2862⟩,⟨⟨Z622,Z4054,Z622,Z622⟩,Z1403,Z2207,Z3376⟩,⟨⟨(R u65 Z826 65),Z4132,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1535,Z2410,Z3649⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3924,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1069 6),Z1754,(R Z2752 u125 125)⟩,⟨⟨Z468,Z3998,Z468,Z468⟩,(R (R Z1292 u25 25) u58 58),(R u7 Z1976 7),(R u121 Z2942 121)⟩,⟨⟨(R u70 Z670 70),Z4073,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1419,(R u44 Z2231 44),Z3446⟩,⟨⟨Z873,Z4159,Z873,Z873⟩,Z1567,Z2432,Z3760⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3946,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1116 7),Z1798,Z2807⟩,⟨⟨Z513,Z4018,Z513,Z513⟩,Z1351,Z2025,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u71 Z720 71),Z4092,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1476 u125 125),(R u110 Z2303 110),Z3545⟩,⟨Z926,Z1587,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3867,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z980,(R u1 Z1644 1),(R Z2645 u123 123)⟩,⟨⟨Z368,Z3968,Z368,Z368⟩,Z1178,Z1884,Z2844⟩,⟨⟨(R Z575 u108 108),Z4040,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1385,(R u121 Z2106 121),Z3331⟩,⟨⟨Z777,Z4117,Z777,Z777⟩,(R u126 Z1514 126),(R u126 (R u110 Z2372 110) 126),Z3603⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3910,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1034,(R u50 Z1701 50),Z2700⟩,⟨⟨Z431,Z3986,Z431,Z431⟩,(R u121 Z1246 121),(R u110 (R u70 Z1940 70) 110),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z631 u69 69),Z4059,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1407,(R (R Z2217 u108 108) u123 123),Z3384⟩,⟨⟨(R u65 Z834 65),Z4137,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1540,Z2414,Z3689⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3930,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1086 70),Z1773,(R u50 Z2765 50)⟩,⟨⟨Z474,Z4004,Z474,Z474⟩,Z1312,(R u71 Z1991 71),Z3052⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4078,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1426,(R u44 Z2235 44),Z3491⟩,⟨⟨(R Z896 u114 114),Z4166,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1572,Z2444,Z3764⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3950,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1130 7),(R u44 Z1814 44),Z2811⟩,⟨⟨Z522,Z4022,Z522,Z522⟩,Z1365,Z2042,Z3211⟩,⟨⟨(R u71 Z727 71),Z4097,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1480 u125 125),(R u110 Z2309 110),Z3563⟩,⟨Z933,Z1601,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,(R Z1613 u64 64),(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u71 Z312 71),Z3955,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),Z1835,Z2823⟩,⟨⟨(R u44 Z534 44),Z4028,(R u44 Z534 44),(R u44 Z534 44)⟩,(R Z1374 u123 123),Z2054,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z739,Z4103,Z739,Z739⟩,Z1487,(R u126 (R u110 Z2358 110) 126),Z3570⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3883,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z990,(R u65 Z1675 65),Z2681⟩,⟨⟨(R u65 Z399 65),Z3973,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1194,Z1895,Z2850⟩,⟨⟨Z593,Z4047,Z593,Z593⟩,Z1390,(R u44 Z2132 44),Z3341⟩,⟨⟨Z787,Z4123,Z787,Z787⟩,(R u126 Z1520 126),Z2384,Z3617⟩⟩,⟨⟨⟨Z188,Z3917,Z188,Z188⟩,Z1043,Z1720,Z2738⟩,⟨⟨Z450,Z3991,Z450,Z450⟩,(R u121 Z1257 121),(R u110 (R u70 Z1949 70) 110),Z2889⟩,⟨⟨(R u6 Z644 6),Z4065,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1412,(R u44 Z2224 44),Z3415⟩,⟨⟨(R u50 Z854 50),Z4144,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1547,Z2420,Z3716⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3937,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1097 70),Z1780,Z2783⟩,⟨⟨Z496,Z4009,Z496,Z496⟩,(R Z1321 u122 122),(R u71 Z2000 71),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u7 Z694 7),Z4084,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1457,(R u44 Z2240 44),Z3510⟩,⟨Z903,Z1579,(R u121 Z2525 121),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,Z1634,Z2624⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3959,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),(R Z1849 u108 108),Z2836⟩,⟨⟨Z554,Z4033,Z554,Z554⟩,Z1378,Z2063,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z755,Z4108,Z755,Z755⟩,(R Z1506 u62 62),(R u126 (R u110 Z2363 110) 126),Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3901,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1001,(R u65 Z1682 65),Z2691⟩,⟨⟨(R u65 Z408 65),Z3979,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1202,Z1905,Z2856⟩,⟨⟨Z612,Z4051,Z612,Z612⟩,Z1394,(R (R Z2167 u108 108) u122 122),Z3372⟩,⟨⟨(R u1 Z798 1),Z4128,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u126 Z1526 126),Z2392,Z3642⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3921,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1053 u69 69),(R Z1744 u114 114),(R Z2748 u125 125)⟩,⟨⟨Z460,Z3995,Z460,Z460⟩,Z1263,(R u7 Z1965 7),(R Z2909 u128 128)⟩,⟨⟨(R u70 Z664 70),Z4069,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1416,(R u44 Z2228 44),Z3437⟩,⟨⟨(R u50 Z863 50),Z4155,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1564,Z2425,Z3735⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3943,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1103 70),Z1789,(R u126 Z2794 126)⟩,⟨⟨Z506,Z4015,Z506,Z506⟩,(R (R Z1346 u25 25) u59 59),Z2005,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u7 Z706 7),Z4089,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1466,Z2276,Z3519⟩,⟨Z916,Z1584,(R u121 Z2532 121),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z976 u52 52),(R Z1638 u128 128),(R Z2641 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3963,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1168,Z1863,Z2840⟩,⟨⟨Z564,Z4037,Z564,Z564⟩,Z1382,(R u121 Z2100 121),Z3320⟩,⟨⟨Z771,Z4113,Z771,Z771⟩,(R u126 Z1511 126),(R u110 Z2368 110),Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3907,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1027 u5 5),Z1693,(R Z2695 u114 114)⟩,⟨⟨Z421,Z3983,Z421,Z421⟩,Z1212,(R Z1926 u46 46),Z2863⟩,⟨⟨Z625,Z4055,Z625,Z625⟩,Z1404,Z2209,Z3378⟩,⟨⟨(R u65 Z828 65),Z4134,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1537,Z2411,Z3661⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3927,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1071 6),Z1758,Z2753⟩,⟨⟨Z469,Z3999,Z469,Z469⟩,(R (R Z1293 u25 25) u58 58),(R u7 Z1977 7),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z673 70),Z4074,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1420,(R u44 Z2232 44),Z3456⟩,⟨⟨Z876,Z4161,Z876,Z876⟩,Z1569,Z2433,Z3761⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3947,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1120 7),Z1799,Z2808⟩,⟨⟨Z516,Z4019,Z516,Z516⟩,Z1353,Z2028,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨(R u71 Z721 71),Z4093,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1477 u125 125),(R u110 Z2304 110),Z3546⟩,⟨Z928,Z1589,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3868,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z982,(R u1 Z1647 1),(R Z2646 u123 123)⟩,⟨⟨(R u1 Z370 1),Z3969,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1181,Z1886,Z2845⟩,⟨⟨(R Z577 u108 108),Z4042,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1386,(R u121 Z2107 121),Z3333⟩,⟨⟨Z778,Z4118,Z778,Z778⟩,(R u126 Z1516 126),(R u126 (R u110 Z2374 110) 126),Z3613⟩⟩,⟨⟨⟨Z141,Z3911,Z141,Z141⟩,Z1035,(R u50 Z1705 50),(R Z2723 u49 49)⟩,⟨⟨Z437,Z3987,Z437,Z437⟩,(R u121 Z1249 121),(R u70 Z1941 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z633,Z4060,Z633,Z633⟩,Z1408,(R (R Z2219 u108 108) u123 123),Z3385⟩,⟨⟨(R u65 Z835 65),Z4139,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1541,Z2415,Z3690⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3931,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1089 70),Z1774,(R u50 Z2766 50)⟩,⟨⟨Z484,Z4005,Z484,Z484⟩,(R Z1317 u122 122),(R u71 Z1993 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4079,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1428,(R u44 Z2236 44),Z3495⟩,⟨(R Z897 u114 114),Z1573,(R (R Z2459 u46 46) u64 64),Z3775⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3951,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1139 71),(R u44 Z1817 44),Z2812⟩,⟨⟨Z525,Z4023,Z525,Z525⟩,(R Z1370 u123 123),Z2043,(R u61 Z3226 61)⟩,⟨⟨(R u71 Z729 71),Z4098,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,(R u110 Z2311 110),Z3564⟩,⟨Z935,Z1608,Z2594,Z3827⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
