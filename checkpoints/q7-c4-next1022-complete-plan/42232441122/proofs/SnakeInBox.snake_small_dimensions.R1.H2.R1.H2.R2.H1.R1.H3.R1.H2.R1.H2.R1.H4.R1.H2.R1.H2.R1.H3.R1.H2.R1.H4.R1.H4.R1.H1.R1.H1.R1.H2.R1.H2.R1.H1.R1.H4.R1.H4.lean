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
private def s2156026 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13422362641) (lf 286725) (lf 286725)) (lf 128104984289445) (lf 129207314768067) (lf 1040475)) (node (node (lf 1433759) (lf 117659958689846) (lf 1433759) (lf 1433759)) (lf 1387141674136010772) (lf 120960574849172) (lf 3227927)) (node (node (lf 101715094462613) (lf 139653412798566) (lf 101715094462613) (lf 101715094462613)) (lf 103916399583387) (lf 53332690034719) (lf 3162463)) (node (lf 123705863954589) (lf 12953575609) (lf 1117020816129196200) (lf 14228168788))) (node (node (node (lf 172037) (lf 16643981329) (lf 172037) (lf 172037)) (lf 1053937981860438178) (lf 14832771277) (lf 2089209)) (node (node (lf 1234000593027235859) (lf 139650460008506) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 104465954168982) (lf 8120885321) (lf 3457321)) (node (lf 102815008776339) (lf 103916399665325) (lf 122610245099727) (lf 3457383)) (node (lf 93469629776035) (lf 5167980613) (lf 16175177963) (lf 17046741118))) (node (node (node (lf 1122313) (lf 136349643374616) (lf 1122313) (lf 1122313)) (lf 8707709976289488486564) (lf 14966972619) (lf 16712081633)) (node (node (lf 99516339658901) (lf 128656283091016) (lf 99516339658901) (lf 99516339658901)) (lf 35737953542169) (lf 6241869851) (lf 3391803)) (node (lf 10805813397) (lf 35738356211759) (lf 15101321425) (lf 3424633)) (node (lf 1368103) (lf 98530627489893313900199942) (lf 69826438291503) (lf 13422362631))) (node (node (node (lf 1417373) (lf 100067638165556) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 8855446076609906966672) (lf 3227913)) (node (node (lf 100615582834835) (lf 136353804124246) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297241) (lf 14832853205) (lf 3211591)) (node (lf 10805829787) (lf 140200551866543) (lf 131407143297191) (lf 1187973)) (node (lf 127005875298467) (lf 128106595131529) (lf 1974385) (lf 16643981319)))) (node (node (node (node (lf 1204357) (lf 14362001425) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 1679437) (lf 745531)) (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (lf 103366442524836) (lf 1540282755446259734) (lf 3440925)) (node (node (lf 828746454143238280) (lf 136355548954736) (lf 828746454143238280) (lf 828746454143238280)) (lf 103366643761306) (lf 69825364418639) (lf 3490145)) (node (lf 123705863938201) (lf 7121298999747529801888) (lf 131407546245291) (lf 14630821978))) (node (node (node (lf 1220741) (lf 92369177608216) (lf 1220741) (lf 1220741)) (lf 7315267629) (lf 8707854109071898132676) (lf 17114800369)) (node (node (lf 10403111059) (lf 119859653066816) (lf 10403111059) (lf 10403111059)) (lf 1515577) (lf 8120967253) (lf 3309867)) (node (lf 981871590655615122) (lf 12685107357) (lf 140202699579551) (lf 3342701)) (node (lf 3020234789) (lf 112713432342723) (lf 15906726061) (lf 10200743943))) (node (node (node (lf 7379454313395251101828) (lf 102265856147496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228243495) (lf 16040845519) (lf 3187075)) (node (node (lf 6641530511650192507012) (lf 119860995244116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737953443865) (lf 14832853147) (lf 3309885)) (node (lf 14832607389) (lf 69823350956063) (lf 23891640388) (lf 3539321)) (node (lf 56628540153895) (lf 118211393167559) (lf 140203907735783) (lf 14362001415))) (node (node (node (lf 253969) (lf 116560312827956) (lf 253969) (lf 253969)) (lf 62126769446957) (lf 1745091) (lf 3260685)) (node (node (lf 118209782161559) (lf 128657491050586) (lf 118209782161559) (lf 118209782161559)) (lf 136901614280873) (lf 123709890928845) (lf 3440973)) (node (lf 12819095707) (lf 9371810785588751548590) (lf 1071984270166769830) (lf 11275378728)) (node (lf 8486322021408760414342) (lf 1044945627757707400) (lf 1657386792662171728) (lf 10200743953)))) (node (node (node (node (lf 1335431) (lf 15033171985) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 7315497029) (lf 15839494332)) (node (node (lf 663569) (lf 116560715481146) (lf 663569) (lf 663569)) (lf 846777897163456660) (lf 122060220711062) (lf 3227941)) (node (lf 50029725442067) (lf 35738221977645) (lf 123710025195727) (lf 3391845)) (node (lf 8265006124671624773776) (lf 13356277955) (lf 1071986469458493610) (lf 15436128358))) (node (node (node (lf 73735) (lf 105563317338136) (lf 73735) (lf 73735)) (lf 11611234469) (lf 6375989319) (lf 17114734785)) (node (node (lf 29138736029715) (lf 131954281152576) (lf 29138736029715) (lf 29138736029715)) (lf 66524279136309) (lf 8120868889) (lf 3506485)) (node (lf 2214830101) (lf 12953559213) (lf 9371950412022486253726) (lf 3408241)) (node (lf 95119098552483) (lf 954873085387358340) (lf 69826572574827) (lf 12080021511))) (node (node (node (lf 368645) (lf 117659019165736) (lf 368645) (lf 368645)) (lf 11879702695) (lf 62128917192781) (lf 3350935)) (node (node (lf 30238650343447) (lf 131955623329876) (lf 30238650343447) (lf 30238650343447)) (lf 106115288719541) (lf 999920078253801626) (lf 3440961)) (node (lf 2214846487) (lf 106115691405471) (lf 1892455) (lf 3359103)) (node (lf 96218610196643) (lf 127008023109831) (lf 140203773485263) (lf 15033171975))) (node (node (node (lf 647215) (lf 128654940913716) (lf 647215) (lf 647215)) (lf 132504104607913) (lf 1761427) (lf 3211535)) (node (node (lf 6715326495144419672198) (lf 126458870415456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136902151184537) (lf 15101304989) (lf 3342673)) (node (lf 14966841503) (lf 1581121) (lf 136904835915977) (lf 12214902838)) (node (lf 26940786663461) (lf 50033081278531) (lf 16175194345) (lf 12080021521)))) (node (node (node (node (lf 1597603) (lf 15704342545) (lf 1597603) (lf 1597603)) (lf 129204361715875) (lf 13758980293) (lf 17114718431)) (node (node (lf 1712273) (lf 126456320278586) (lf 1712273) (lf 1712273)) (lf 1396146674501730326) (lf 5839167513) (lf 3326247)) (node (lf 87421711769747) (lf 106115557187765) (lf 140202833862871) (lf 3539301)) (node (lf 2885984291) (lf 1630403) (lf 7584194667) (lf 16107217008))) (node (node (node (lf 1122439) (lf 119856968712216) (lf 1122439) (lf 1122439)) (lf 12685025453) (lf 14027448519) (lf 2040001)) (node (node (lf 83418980732527781374738436) (lf 117661166649416) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 31339772715033) (lf 8120770585) (lf 3424567)) (node (lf 10805813403) (lf 7084401006900703232156) (lf 6510321697) (lf 3539313)) (node (lf 774711505958748292) (lf 56630687899719) (lf 69826572574799) (lf 12482723847))) (node (node (node (lf 9887797121271134814212) (lf 128654135607336) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226795) (lf 123709085573321) (lf 3514795)) (node (node (lf 47832447049751) (lf 123159664394326) (lf 47832447049751) (lf 47832447049751)) (lf 106115288719529) (lf 12839366271999406604316) (lf 3178821)) (node (lf 6375596059) (lf 140200686117047) (lf 1612349146650951718) (lf 3539327)) (node (lf 127005338443943) (lf 44535120437257) (lf 9372026984762366017742) (lf 15704342535))) (node (node (node (lf 1695889) (lf 102266795671606) (lf 1695889) (lf 1695889)) (lf 1482805) (lf 5704818709) (lf 3522835)) (node (node (lf 1253401) (lf 139653010145376) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 1826911) (lf 3490135)) (node (lf 53330676293661) (lf 11806208975238779568176) (lf 132506789159081) (lf 12885991488)) (node (lf 10920724719606218145800) (lf 129206375243971) (lf 25233924152) (lf 12482723857))))) (node (node (node (node (node (lf 286739) (lf 13422960712) (lf 286739) (lf 286739)) (lf 128105521160357) (lf 981897982156300482) (lf 1040443)) (node (node (lf 1695903) (lf 119858981978166) (lf 1695903) (lf 1695903)) (lf 11363464596172608667668) (lf 1761367) (lf 3162395)) (node (node (lf 101715094462601) (lf 131957099724906) (lf 101715094462601) (lf 101715094462601)) (lf 104466222637226) (lf 69825498701911) (lf 3318163)) (node (lf 106113677910169) (lf 12953575585) (lf 1117024664621220008) (lf 14362001413))) (node (node (node (lf 303109) (lf 16644186232) (lf 303109) (lf 303109)) (lf 3020251173) (lf 15906513101) (lf 2089201)) (node (node (lf 10134659219) (lf 109964048269376) (lf 10134659219) (lf 10134659219)) (lf 101167352037526) (lf 5839069209) (lf 3522857)) (node (lf 120409073901723) (lf 103916399665309) (lf 140202699612367) (lf 3506535)) (node (lf 1351717) (lf 5704851525) (lf 132507057873101) (lf 1187847))) (node (node (node (lf 79791760533807327459983364) (lf 139648178307096) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433647) (lf 16040714443) (lf 16175079617)) (node (node (lf 117108525703317) (lf 136352864600136) (lf 117108525703317) (lf 117108525703317)) (lf 66524816023605) (lf 6376087579) (lf 3178813)) (node (lf 12684894365) (lf 35738356211743) (lf 15101206689) (lf 3449251)) (node (lf 56627600613411) (lf 113812943986883) (lf 110621361574202983892762670) (lf 13422878792))) (node (node (node (lf 1679517) (lf 102266661453876) (lf 1679517) (lf 1679517)) (lf 8781505959783715651750) (lf 8855446076609906933904) (lf 3178765)) (node (node (lf 118207768879251) (lf 139652339056726) (lf 118207768879251) (lf 118207768879251)) (lf 106115288703145) (lf 121510733455517) (lf 3227975)) (node (lf 10805829783) (lf 140200551866527) (lf 130857454854342) (lf 10200743941)) (node (lf 127005875364007) (lf 1044949476249747652) (lf 62129856946225) (lf 16644104312)))) (node (node (node (node (lf 1335429) (lf 14362484822) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 5436448837) (lf 1941725)) (node (node (lf 139273) (lf 136351656640566) (lf 139273) (lf 139273)) (lf 103366442524820) (lf 14967038103) (lf 3490077)) (node (node (lf 828750302635278472) (lf 139654083887216) (lf 828750302635278472) (lf 828750302635278472)) (lf 104466155389082) (lf 69825364418591) (lf 3514795)) (node (lf 123708011454617) (lf 1597507) (lf 130307900137643) (lf 15033171973))) (node (node (node (lf 1351813) (lf 98966247473176) (lf 1351813) (lf 1351813)) (lf 4094009381) (lf 1695823) (lf 17114800353)) (node (node (lf 1237139) (lf 123158187999296) (lf 1237139) (lf 1237139)) (lf 35737953558581) (lf 6510256153) (lf 3391797)) (node (lf 981886983818403986) (lf 106115557138605) (lf 8265145767599913156766) (lf 3285391)) (node (lf 3557105701) (lf 117111478853827) (lf 1080994218401956012) (lf 10201653272))) (node (node (node (lf 237585) (lf 105564391079976) (lf 237585) (lf 237585)) (lf 7449468967) (lf 8781650092566125297862) (lf 3195139)) (node (node (lf 7822122132367603810436) (lf 123159530176596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524816023593) (lf 121510733373595) (lf 3350935)) (node (lf 8117414157133615939732) (lf 69823216705591) (lf 23891640356) (lf 3187075)) (node (lf 56628540137507) (lf 127007486189767) (lf 140203773485287) (lf 14362402902))) (node (node (node (lf 385041) (lf 117659824472116) (lf 385041) (lf 385041)) (lf 62126769446953) (lf 1745043) (lf 3293453)) (node (node (lf 118208171532435) (lf 131956025983066) (lf 118208171532435) (lf 118208171532435)) (lf 136901614280857) (lf 15101305045) (lf 3359055)) (node (lf 14966579355) (lf 9371810785588751548574) (lf 130857387475110) (lf 12080021509)) (node (lf 8486322024707362447494) (lf 1044949476249747592) (lf 1657386792662171696) (lf 10201735192)))) (node (node (node (node (lf 1597575) (lf 15033573472) (lf 1597575) (lf 1597575)) (lf 129204227498147) (lf 7315628109) (lf 2089087)) (node (node (lf 1187977) (lf 117660227125306) (lf 1187977) (lf 1187977)) (lf 1499191) (lf 6510272597) (lf 3309861)) (node (lf 50029859659795) (lf 35738221977629) (lf 140202833862875) (lf 3424613)) (node (lf 8265006124671490523280) (lf 13624713411) (lf 129758144315562) (lf 15704342533))) (node (node (node (lf 188423) (lf 109961363914776) (lf 188423) (lf 188423)) (lf 12684992683) (lf 7449731143) (lf 17114603713)) (node (node (lf 46732801122323) (lf 136352327729216) (lf 46732801122323) (lf 46732801122323)) (lf 35737953558569) (lf 8120967241) (lf 3522869)) (node (lf 4093911069) (lf 12953559197) (lf 1843297) (lf 3441009)) (node (lf 99517145063587) (lf 954875284410613892) (lf 69826572574823) (lf 12080701492))) (node (node (node (lf 368669) (lf 119858042454056) (lf 368669) (lf 368669)) (lf 12819243183) (lf 62128917192777) (lf 3416479)) (node (node (lf 47832447000599) (lf 136353669906516) (lf 47832447000599) (lf 47832447000599)) (lf 101717107974313) (lf 1810525) (lf 3473729)) (node (lf 4228128799) (lf 140200686117051) (lf 196819964190790) (lf 3383707)) (node (lf 100616656707747) (lf 7896134315035445444742) (lf 140203773485231) (lf 15033491552))) (node (node (node (lf 9961593105864873607174) (lf 131953475846196) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8855234388183685070992) (lf 1794243) (lf 3244303)) (node (node (lf 7895918115861830975622) (lf 128657893703776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614182553) (lf 14832804045) (lf 3391829)) (node (lf 8191210140627843104918) (lf 35738356260913) (lf 136904835915945) (lf 12482723845)) (node (lf 10920724719606218145828) (lf 120410416455883) (lf 16175177961) (lf 12080783412)))) (node (node (node (node (lf 873787397950718084) (lf 15704662122) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167055019) (lf 14832738507) (lf 17114718399)) (node (node (lf 1204243) (lf 128655343566906) (lf 1204243) (lf 1204243)) (lf 105015777091735) (lf 6510272585) (lf 3375401)) (node (lf 102815008792731) (lf 106115557187757) (lf 123710025162911) (lf 3359079)) (node (lf 11208532131) (lf 1613893) (lf 7584194637) (lf 16643981317))) (node (node (node (lf 1237127) (lf 123155503644696) (lf 1237127) (lf 1237127)) (lf 12684992677) (lf 14966989007) (lf 1974497)) (node (node (lf 99516071190675) (lf 119860189937736) (lf 99516071190675) (lf 99516071190675)) (lf 66524279136297) (lf 1794139) (lf 3473719)) (node (lf 10537361557) (lf 1564735) (lf 6510223393) (lf 3252619)) (node (lf 810740302977712260) (lf 56630151012419) (lf 69826572574767) (lf 12483354682))) (node (node (node (lf 1286289) (lf 131952670539816) (lf 1286289) (lf 1286289)) (lf 16040452267) (lf 123709085556937) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 126458199326806) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106115288719513) (lf 15101305051) (lf 3227973)) (node (lf 4228112407) (lf 105015911309487) (lf 131407277777095) (lf 1105925)) (node (lf 127005875314855) (lf 128106595147973) (lf 9372026984762366017710) (lf 15704580202))) (node (node (node (lf 1302663) (lf 105565330604086) (lf 1302663) (lf 1302663)) (lf 1387141674337476644) (lf 1531274456545656852) (lf 3195157)) (node (node (lf 18143619768341) (lf 128658296356966) (lf 18143619768341) (lf 18143619768341)) (lf 11584834534455803985946) (lf 53332690034775) (lf 3359067)) (node (lf 53330676293657) (lf 11806208975238779568160) (lf 136904835670185) (lf 13422362629)) (node (lf 10920724719606218129416) (lf 129207314784459) (lf 16712016057) (lf 12483436602))))) (node (node (node (node (node (lf 548899) (lf 14227767313) (lf 548899) (lf 548899)) (lf 6789194545579406164104) (lf 1053955576194228418) (lf 876635)) (node (node (lf 1695919) (lf 123157516910646) (lf 1695919) (lf 1695919)) (lf 103916265447573) (lf 6376054855) (lf 3244315)) (node (node (lf 88520954912905) (lf 136355146301546) (lf 88520954912905) (lf 88520954912905)) (lf 104466222637210) (lf 69825498701903) (lf 3342687)) (node (lf 123705863954585) (lf 12953559217) (lf 1925227) (lf 14362386518))) (node (node (node (lf 565253) (lf 17046683665) (lf 565253) (lf 565253)) (lf 3288703013) (lf 14832738501) (lf 2089185)) (node (node (lf 10403094675) (lf 116561118134336) (lf 10403094675) (lf 10403094675)) (lf 855785096552431766) (lf 8120885273) (lf 3162411)) (node (lf 120409073868947) (lf 12685107381) (lf 140202699612319) (lf 3539303)) (node (lf 3557072931) (lf 5704884293) (lf 132507057873069) (lf 1105937))) (node (node (node (lf 110512261243017) (lf 98967321215016) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 14966972615) (lf 1144050660901912768)) (node (node (lf 117110136316053) (lf 139651399532616) (lf 117110136316053) (lf 117110136316053)) (lf 66524279119913) (lf 12765570287955624935450) (lf 3195197)) (node (lf 12684861589) (lf 69823350956087) (lf 1013431976714698912) (lf 3473785)) (node (lf 30239724216359) (lf 118210990497987) (lf 132507192090855) (lf 14227767303))) (node (node (node (lf 1679533) (lf 105565196386356) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 1761493) (lf 3195149)) (node (node (lf 100615985504407) (lf 123159932829786) (lf 100615985504407) (lf 100615985504407)) (lf 106115288703129) (lf 14832853197) (lf 3293511)) (node (lf 12819112095) (lf 140200551833775) (lf 130857454854310) (lf 10201636888)) (node (lf 6715398561535624495238) (lf 936859236700815496) (lf 62129856716849) (lf 17046683655)))) (node (node (node (node (lf 1597573) (lf 14630469649) (lf 1597573) (lf 1597573)) (lf 8560118009301034107016) (lf 7315529805) (lf 1941693)) (node (node (lf 270353) (lf 139650191573046) (lf 270353) (lf 270353)) (lf 101167217803412) (lf 14430036119) (lf 3490079)) (node (node (lf 828750302635262088) (lf 139654620758136) (lf 828750302635262088) (lf 828750302635262088)) (lf 1548349) (lf 105784551419033653416149022) (lf 3539297)) (node (lf 7084274890716363292816) (lf 4765294659) (lf 130857723322570) (lf 15033475168))) (node (node (node (lf 1613957) (lf 100065759117336) (lf 1613957) (lf 1613957)) (lf 7315365933) (lf 5436465223) (lf 17114800321)) (node (node (lf 1269907) (lf 126456722931776) (lf 1269907) (lf 1269907)) (lf 31339772813353) (lf 8120868937) (lf 3424565)) (node (lf 1286173) (lf 106115557138589) (lf 9371954918371161129118) (lf 3342703)) (node (lf 3557138469) (lf 117111747322053) (lf 1957999) (lf 11274616839))) (node (node (node (lf 368657) (lf 109962437656616) (lf 368657) (lf 368657)) (lf 7449600047) (lf 1712209) (lf 3219847)) (node (node (lf 7822230220957683957892) (lf 126458065109076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524816023577) (lf 14967070875) (lf 3375425)) (node (lf 1302559) (lf 106115691405495) (lf 23891312676) (lf 3219847)) (node (lf 56628540203047) (lf 127008023060679) (lf 131407411994831) (lf 14630469639))) (node (node (node (lf 647185) (lf 119858847760436) (lf 647185) (lf 647185)) (lf 106114751783081) (lf 1794263) (lf 3326221)) (node (node (lf 118209782145171) (lf 136354072559706) (lf 118209782145171) (lf 118209782145171)) (lf 106115288604825) (lf 123709890928797) (lf 3178833)) (node (lf 12819095703) (lf 9371810785588751483038) (lf 132506789404873) (lf 12080685108)) (node (lf 8486322024707295297670) (lf 1044949476249731208) (lf 1657386792661942320) (lf 11274616849)))) (node (node (node (node (lf 1335443) (lf 15435874321) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 100344827939109294114947140) (lf 8523735103)) (node (node (lf 1319057) (lf 119859250413626) (lf 1319057) (lf 1319057)) (lf 1396149973103861798) (lf 5839167561) (lf 3162407)) (node (lf 10404224882845128286226) (lf 11658630518499585654812) (lf 123710025195679) (lf 3457381)) (node (lf 1335331) (lf 1614019) (lf 130857655943338) (lf 15704563818))) (node (node (node (lf 319495) (lf 116558433779736) (lf 319495) (lf 319495)) (lf 15906218155) (lf 100949364644900102929465414) (lf 2040049)) (node (node (lf 46732801155093) (lf 139650862661696) (lf 46732801155093) (lf 46732801155093)) (lf 35737953558553) (lf 6510157849) (lf 3359031)) (node (lf 4093878293) (lf 12685058221) (lf 53332689952801) (lf 3457393)) (node (lf 99517413499043) (lf 954875284611965060) (lf 62129856897103) (lf 12214255623))) (node (node (node (lf 630813) (lf 123156577386536) (lf 630813) (lf 630813)) (lf 16040468655) (lf 101553310987325458780586000) (lf 3449251)) (node (node (lf 30238650327059) (lf 139652204838996) (lf 30238650327059) (lf 30238650327059)) (lf 101717107974297) (lf 53332555817045) (lf 3522881)) (node (lf 6375612447) (lf 106115691372719) (lf 196819964190758) (lf 3441023)) (node (lf 127004935774371) (lf 8486466157489704943750) (lf 140203773452495) (lf 15435874311))) (node (node (node (lf 1302673) (lf 136351522422836) (lf 1302673) (lf 1302673)) (lf 8855301943827497320592) (lf 1794195) (lf 3326223)) (node (node (lf 7896026202252887867526) (lf 131956428636256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 9150449853405433495704) (lf 14832803997) (lf 3490133)) (node (lf 1318945) (lf 35738356162593) (lf 128108608430249) (lf 12483338298)) (node (lf 10920688686960707141640) (lf 129206509478091) (lf 8892402629997261095088) (lf 12214255633)))) (node (node (node (node (lf 1089541) (lf 16107044881) (lf 1089541) (lf 1089541)) (lf 129205167022243) (lf 15906480331) (lf 17114587327)) (node (node (lf 1543675923) (lf 131953878499386) (lf 1543675923) (lf 1543675923)) (lf 105015642742935) (lf 8120967255) (lf 3408169)) (node (lf 102814874558611) (lf 106115557187741) (lf 140202833862863) (lf 3408231)) (node (lf 11476967587) (lf 5167947843) (lf 7584194605) (lf 16644087928))) (node (node (node (lf 1368199) (lf 128653061865496) (lf 1368199) (lf 1368199)) (lf 15906218149) (lf 16040730831) (lf 1974465)) (node (node (lf 117108525670547) (lf 123158724870216) (lf 117108525670547) (lf 117108525670547)) (lf 66524279136281) (lf 6376104027) (lf 3506487)) (node (lf 12684861595) (lf 35738356244535) (lf 12986944728738600452128) (lf 3375481)) (node (lf 810742502000967812) (lf 56630687883331) (lf 69826438324327) (lf 12885426183))) (node (node (node (lf 1417361) (lf 136350717116456) (lf 1417361) (lf 1417361)) (lf 12819226791) (lf 132505178579145) (lf 3383707)) (node (node (lf 84023517438318590189256710) (lf 128657222615126) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101717107875993) (lf 123709890977949) (lf 3342661)) (node (lf 6375596055) (lf 105015911309471) (lf 131407277777063) (lf 1089543)) (node (lf 100617059360931) (lf 128107132035271) (lf 9372026984762365821102) (lf 16107044871))) (node (node (node (lf 1433735) (lf 109963377180726) (lf 1433735) (lf 1433735)) (lf 1387141674337476628) (lf 14832803989) (lf 3227925)) (node (node (lf 88520954929301) (lf 131956831289446) (lf 88520954929301) (lf 88520954929301)) (lf 105016045559979) (lf 53332690034767) (lf 3391835)) (node (lf 87046200935750735069642768) (lf 11806208975238511067168) (lf 1117024664621465800) (lf 13422862408)) (node (lf 128104447402149) (lf 129206509461699) (lf 16712007864) (lf 12885426193))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14228267092) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 1053962173398212802) (lf 876603)) (node (node (lf 927837191354318982) (lf 128655075131446) (lf 927837191354318982) (lf 927837191354318982)) (lf 103915996881045) (lf 52232641372183) (lf 3277083)) (node (node (lf 720660063086346376) (lf 139653681234026) (lf 720660063086346376) (lf 720660063086346376)) (lf 855787295844155546) (lf 69825364451415) (lf 3408225)) (node (lf 106113677893785) (lf 12953460897) (lf 131407546245323) (lf 14630469637))) (node (node (node (lf 1122437) (lf 17046839422) (lf 1122437) (lf 1122437)) (lf 4094042157) (lf 15906480325) (lf 2089153)) (node (node (lf 1220755) (lf 117660629778496) (lf 1220755) (lf 1220755)) (lf 104465886920854) (lf 6510256201) (lf 3244331)) (node (lf 837756402579759250) (lf 12685107373) (lf 140202699579599) (lf 3178861)) (node (lf 29140078370853) (lf 97926090784102505085681668) (lf 15906726093) (lf 1187975))) (node (node (node (lf 6198790635083801870468) (lf 100066832859176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449485359) (lf 16040714439) (lf 3162371)) (node (node (lf 117110136348821) (lf 117661971955796) (lf 117110136348821) (lf 117110136348821)) (lf 66524279119897) (lf 14832853195) (lf 3277117)) (node (lf 14832345237) (lf 69823350956079) (lf 7315431461) (lf 3506553)) (node (lf 56628003282983) (lf 127007083520195) (lf 132507192090831) (lf 14228185172))) (node (node (node (lf 918828892453732484) (lf 109963242962996) (lf 918828892453732484) (lf 918828892453732484)) (lf 62126769446959) (lf 1794261) (lf 3244301)) (node (node (lf 118208171548823) (lf 126458467762266) (lf 118208171548823) (lf 118208171548823)) (lf 101716973658265) (lf 14832853149) (lf 3342663)) (node (lf 10671579287) (lf 140200551833759) (lf 127558852591782) (lf 11274616837)) (node (lf 8486285992611741450374) (lf 8560226109437932765320) (lf 62129722499121) (lf 17046757502)))) (node (node (node (node (lf 1204359) (lf 14630920282) (lf 1204359) (lf 1204359)) (lf 10994736874783114616866) (lf 6241755205) (lf 1810621)) (node (node (lf 401425) (lf 105565599039546) (lf 401425) (lf 401425)) (lf 103366241058964) (lf 122609976533143) (lf 3211553)) (node (lf 1269787) (lf 35738222026805) (lf 123710025195735) (lf 3375461)) (node (lf 8264866511433774596240) (lf 5033746499) (lf 130857723322538) (lf 15435874309))) (node (node (node (lf 1105927) (lf 102264782405656) (lf 1105927) (lf 1105927)) (lf 11879686315) (lf 6376005711) (lf 17114734817)) (node (node (lf 1220629) (lf 128655746220096) (lf 1220629) (lf 1220629)) (lf 31339772813337) (lf 5704851481) (lf 3473717)) (node (lf 1946378261) (lf 12953559221) (lf 9371954918370892693662) (lf 3375473)) (node (lf 88253503491431971867082756) (lf 918844288368394372) (lf 62129856929895) (lf 11275395112))) (node (node (node (lf 630801) (lf 116559507521576) (lf 630801) (lf 630801)) (lf 11879702699) (lf 62128917192783) (lf 3227907)) (node (node (lf 1237015) (lf 128657088397396) (lf 1237015) (lf 1237015)) (lf 66524279021593) (lf 14698504347) (lf 3408193)) (node (lf 2214846491) (lf 106115691405487) (lf 195720318058532) (lf 3416479)) (node (lf 88858040197222780681601030) (lf 127008023044291) (lf 131407411994799) (lf 14630838362))) (node (node (node (lf 385055) (lf 123157382692916) (lf 385055) (lf 385055)) (lf 106114751766697) (lf 1761475) (lf 3162383)) (node (node (lf 118209782210711) (lf 139652607492186) (lf 118209782210711) (lf 118209782210711)) (lf 136902151184553) (lf 15101305037) (lf 3244369)) (node (lf 14966579351) (lf 9371810785588483047582) (lf 132506789404841) (lf 12214255621)) (node (lf 1384489) (lf 50032947060803) (lf 1657386792527724592) (lf 11275477032)))) (node (node (node (node (lf 1597587) (lf 15436226662) (lf 1597587) (lf 1597587)) (lf 102816082649251) (lf 14027432139) (lf 1720444884026638398)) (node (node (lf 1450129) (lf 123157785346106) (lf 1450129) (lf 1450129)) (lf 1396149973103861782) (lf 8120885333) (lf 3227943)) (node (lf 10404368998033204142098) (lf 11658617006051033448476) (lf 123710025162959) (lf 3506533)) (node (lf 2617548835) (lf 13624729795) (lf 1941613) (lf 16107044869))) (node (node (node (lf 581639) (lf 117657945423896) (lf 581639) (lf 581639)) (lf 11879686309) (lf 14027448523) (lf 2040033)) (node (node (lf 46732801187861) (lf 116561655005256) (lf 46732801187861) (lf 46732801187861)) (lf 66524816023607) (lf 8120967193) (lf 3408183)) (node (lf 85837127663781805736280084) (lf 12685058205) (lf 6510321745) (lf 3482023)) (node (lf 99517413531813) (lf 1630279) (lf 62129856897071) (lf 12214919222))) (node (node (node (lf 630829) (lf 126455112319016) (lf 630829) (lf 630829)) (lf 11745452199) (lf 114912858317001) (lf 3482023)) (node (node (lf 47832446984211) (lf 119861129461846) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297269) (lf 53332555816989) (lf 3547567)) (node (lf 2080595991) (lf 106115691372703) (lf 196819494158374) (lf 3473791)) (node (lf 100617059377319) (lf 1646665) (lf 140203773452463) (lf 15436144742))) (node (node (node (lf 1433745) (lf 139650057355316) (lf 1433745) (lf 1433745)) (lf 8855301943827497287824) (lf 1744981) (lf 3391763)) (node (node (lf 7896026205551422750854) (lf 136354475212896) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9150449853405299277976) (lf 8265136760400524181660) (lf 3473751)) (node (lf 53330676293663) (lf 35738221944865) (lf 136905372803273) (lf 12885426181)) (node (lf 10920724715757726105608) (lf 120410282221763) (lf 2039929) (lf 12215001142)))) (node (node (node (node (lf 73733) (lf 16107315312) (lf 73733) (lf 73733)) (lf 837765199746654370) (lf 14027432133) (lf 140203706269886)) (node (node (lf 1812111379) (lf 136351925076026) (lf 1812111379) (lf 1812111379)) (lf 104465954168998) (lf 6510272537) (lf 3424553)) (node (lf 120409073885339) (lf 12953559227) (lf 140202833862815) (lf 3424615)) (node (lf 11476983971) (lf 5704818755) (lf 13429734148749316948012) (lf 17046683653))) (node (node (node (lf 1630343) (lf 131951596797976) (lf 1630343) (lf 1630343)) (lf 15906349229) (lf 13893198023) (lf 1843393)) (node (node (lf 117110136283283) (lf 126457259802696) (lf 117110136283283) (lf 117110136283283)) (lf 35737953542185) (lf 6241869899) (lf 3522871)) (node (lf 14832345243) (lf 69823350956091) (lf 15101321437) (lf 3408249)) (node (lf 810742502202318980) (lf 56630687948871) (lf 69826438291535) (lf 12886007872))) (node (node (node (lf 1679505) (lf 139649252048936) (lf 1679505) (lf 1679505)) (lf 16040452263) (lf 132506252353737) (lf 3211529)) (node (node (lf 87421443301523) (lf 131955757547606) (lf 87421443301523) (lf 87421443301523)) (lf 136901614297257) (lf 121510733455565) (lf 3162439)) (node (lf 86441664369572614550798358) (lf 140200551866551) (lf 128108608413863) (lf 1089553)) (node (lf 127005338427555) (lf 128107132035269) (lf 9372026984762097385646) (lf 16107233392))) (node (node (node (lf 1695879) (lf 116560447045686) (lf 1695879) (lf 1695879)) (lf 1387139475112755220) (lf 121510330671253) (lf 3211543)) (node (node (lf 84122774184073) (lf 136354877866086) (lf 84122774184073) (lf 84122774184073)) (lf 105016045559963) (lf 69825498701915) (lf 3342685)) (node (lf 106113677910173) (lf 11806208974138999439392) (lf 1117024664621465768) (lf 14227767301)) (node (lf 128104984289447) (lf 129207314800843) (lf 1040491) (lf 12886089792))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x234c470849311ed 0x12a424b88d8921f 0x231c24e88ca9223 0x243e48789119222) (w 0x244e15882b710c9 0x244c43d82c310c1 0x127425088bc922b 0x236425988b8922f)) (q (w 0xb2c4234917922e 0x21ea48dc87b1233 0x6cc146491d8586 0x11a423580c50036) (w 0x215441d886f121e 0xaa416582cd0586 0x120c2fc87d30f1a 0x24860ea8566923f))) (q (q (w 0x248e23784710035 0x1ca492c609112d 0x1d3433849278ce2 0x73400380730c96) (w 0xc6418249298396 0x16a42d380669257 0x24be38d8552925b 0x23da498c621121d)) (q (w 0x68c2a549338c42 0x1ad249bc597126b 0x24ee39e89398ea6 0x119c487493d852a) (w 0x198a4a0c46d127f 0x250e02c86470e96 0x10042c94945800e 0x191e3238006928f)))) (q (q (q (w 0x199602c864d0cc9 0x174404346718ce2 0xfec03349498ba6 0x1e3430088e5064e) (w 0x2b4094494b9026 0x7040d181a0929b 0x1aac2aa827b129f 0x1cfc32e86530e36)) (q (w 0x24cc16185f90e7a 0x163c2d685cb11e2 0xfe44a681210036 0xc94455806710de) (w 0xc3409e831f064e 0x164c40987d30f1a 0x486472860111f2 0x1804472811f1259))) (q (q (w 0x174422188f90b26 0x1f4c3c68261010e 0x23e2499c1691026 0x2394043860106c2) (w 0x204c3e9840107fa 0x180431088f892a3 0x9740d0495391ca 0xffc0338087047a)) (q (w 0x254400d8953023e 0x24cc2c78595083a 0x1f4c409830302d2 0xd8c18149558f1a) (w 0x255e472860111f2 0xc0c49989510b29 0x253c2a5495192ae 0x194c35a8711052a))))) (q (q (q (q (w 0x17e439e873f0cba 0x22144558597056e 0x24cc1af83530b1e 0x254400d83030676) (w 0x1f4c472860111f2 0x25464aa88f70f1a 0xc0c499892d0b1d 0x204c3c68951023e)) (q (w 0x24b40904933815a 0x24cc09e88130f1a 0x8fc20e80668243 0x164a11fc58f0b2a) (w 0x252447c894b125a 0x4f40908123047e 0x204c3e9878d1266 0x24b419483088243))) (q (q (w 0xca44a549338b26 0x204c3c689330612 0xc9c03349338242 0x204c3c683f90652) (w 0x252e194892c87f3 0x23e409083630615 0x1e344a549519266 0x23e44a889490b1e)) (q (w 0xc243e988131266 0x139403341218242 0x11d4239801a9267 0x1e3430088e512a3) (w 0x2556090821d0fa6 0x250e00381ad1285 0x11a446580b70166 0x255e40887d10f16)))) (q (q (q (w 0x221432681cd124d 0x2ac00382a70c96 0x65c4ab801b0136 0x9f40e083bf077a) (w 0x1aac2aa855304f6 0x1cfc32e86530e36 0x23dc48f82c30e7a 0x20443e8878b0c42)) (q (w 0x1e343e9892311b2 0x24be32e892e8c9b 0x172c0a6864d11e1 0x1f4c2c685ad1292) (w 0x1936204886f1026 0x9f24abc3ad121d 0x22aa4acc6530d56 0xc944a580670c9a))) (q (q (w 0x204c3c68329063e 0xbf4186821d042a 0x19364aa88f90242 0x6c4adc469121d) (w 0xd8c3108305015a 0x248c32688131292 0x2544472860111f2 0x1e343e98121043a)) (q (w 0x6c4a9895a9293 0x8744a88923015a 0x2b63c687d30242 0x65c1d282691289) (w 0x15242a585ef01ae 0x1c443998297052a 0x197432986550d6a 0x247c39e873f0e82)))))) (q (q (q (q (q (w 0x112c47b844d056e 0x1f443c5861d0c42 0xa5a48fc33b1022 0x247c465495381a6) (w 0x23641c584690732 0x195c38a438b825a 0x247e3a285490e2b 0x256e300893111f1)) (q (w 0x256a4aec4951179 0x22ac1c5801b08d6 0xd7c1a98087110a 0x23d4056830506c6) (w 0x16342cb892d0b42 0x239430088f91292 0x1e34326892312a2 0x86c10e88130fa6))) (q (q (w 0x120c49840ad8242 0x2bc13f438b88ee 0xfe4235801a8c9b 0x8743e9878d0c22) (w 0xfe609080ad0b16 0xfe420d84f500cd 0x48410a88130f1a 0x1e3449140ad815a)) (q (w 0x23621fcc21d0fa6 0x23e409083f90716 0x2b605688cb12aa 0x1aec090c7370e41) (w 0x36406b89288717 0x1aee3a7873e87f3 0xe6c2a647218e22 0x2546236890e9293)))) (q (q (q (w 0x1884302894111c9 0x2b447985ff11f2 0x119c2368930815b 0x1c6c3a9869a9263) (w 0x7240d5855503e6 0x6824aac2ab04d6 0x21a49bc9370382 0x15cc2b3495b84c2)) (q (w 0x8742ca495f83aa 0x256e223895a92c3 0x1c6a4b1c3a30a99 0x15c42b349658ea6) (w 0xb5c1514967879a 0x1aee35d86aa92d3 0x159a371c73b0dc5 0x1c442a6496b879a))) (q (q (w 0x1a5e39d869692db 0x25b24b7c7370e89 0x1cca4b6c73f0ca6 0x1cf24b8c7410e86) (w 0x1d4c3a8497392ca 0x1aba4bbc73d12eb 0x9fc2a687158e2a 0x25ee17485fc92f3)) (q (w 0x1bd2379c74f0de5 0xb4c15146598cb2 0x1d3c355827e8deb 0x19a4bfc73f12fb) (w 0x196c35943318662 0x26062d685648d67 0xa824b7c96f0d41 0x7dc3b3498385a2))))) (q (q (q (q (w 0x261e32b86a0930b 0x15524c4c2d70541 0xc124c5c7450242 0xc7c182498d864a) (w 0x1dce3018772931f 0x18843c584b70f35 0x15ec4bd49918c4a 0x19543a085f89327)) (q (w 0x7243b349958da2 0x1b424cbc78f0af6 0x17e24ccc7410e86 0x267632e899b8e7a) (w 0x1d2c34147518ea2 0x1d0632a87408d07 0x265e0e08967132d 0x267e35a87530d99))) (q (q (w 0x1a6a4d0c3cd0921 0x1d3c388469b9272 0x26963a786aa9347 0x26124bfc97f0bf1) (w 0x2616011801f0af6 0x1b3a361c6c30629 0xedc2a949a7934a 0x26ae12e80869353)) (q (w 0x1a724d6c3cd0ac5 0xd7c18249af9346 0x26ce0ed85649363 0x15524dac34d0541) (w 0x16cc2a949b78b66 0x260e1ac89829373 0x26ee01280230a99 0x26f639f86530e22)))) (q (q (q (w 0x1e1a4dfc4650efd 0x27063cf860108da 0x1e2a282c5050c2d 0x1a7a4e1c79b0c6e) (w 0x26f42fc469f8e86 0x1a8e32d86a2937b 0x266c32e871b0aad 0x26464c889c08cbb)) (q (w 0x1e0a4cdc9af1375 0x127c4e149919322 0x17f24c8c991094a 0x26d43b949af85ae) (w 0x1cc32886748ee7 0xa2233ac7050ca3 0x9b41c449c18632 0x1c063a587009387))) (q (q (w 0x1b124e2c3b90aa5 0x7042ac46c58e9a 0x26164cd8984938f 0x11943c584a70efd) (w 0x9ac0fd499b8c6e 0x272e4b4876e9393 0x1d9c3c781c10392 0x27364c98571130a)) (q (w 0x1a7431a89c90f2d 0x1d9c13f86ab0ca6 0x7c17582f30ed6 0x26443b180230042) (w 0x27263cd86390eee 0x17f24e7c5fd0f35 0x272a4e4c79b1392 0x26164c281c1132e))))))) (q (q (q (q (q (q (w 0x26144cbc99b0ef5 0x26163cd89c9019e 0x27343c1849b0ef5 0x18dc3c580cf130a) (w 0x1daa4c2c79b1392 0x8c010898512f2 0x7040fa4979804a 0x194c3b7869d12d2)) (q (w 0x1e5c38882b304d6 0x264c2bb89bb0ece 0x265c0fac023003e 0x18e43bb82a9139e) (w 0x1e5e067879b12f2 0x1dec3cb849b0f05 0xaa406789cf03ea 0x1e2c31c877712f2))) (q (q (w 0x17f20fac79b0c6e 0x1e6c4bc87978552 0x129c4df8782930b 0x26142bd877b0936) (w 0x7d43b582bf0ece 0x1e2c31c877712f2 0x17e20fac79b0c6e 0xa524bcc6530e7e)) (q (w 0x26f40fa49858382 0x266e0f082a2932f 0x1aaa4e4c1c10ad5 0x844bf497992f2) (w 0x1ddc161876a9397 0x42c084818b018a 0x7d44c88763019e 0xf2424849cd8552)))) (q (q (q (w 0x1dba4e8c517139f 0x74c15149d3856e 0x1d6c00e892313ab 0x27660e8820893af) (w 0x1d8c17380cf13ad 0x274c2fc49d79322 0x1c44329873f13ae 0x42c0c587771376)) (q (w 0x1d8c067804505ce 0x1e2a4e9c1f51322 0x7d44e989d78952 0xb9c08480c50efe) (w 0x26443b180cf008a 0x276e24b877e93a7 0x1140678109018a 0x1e0c4c8876305ce))) (q (q (w 0x7d24e9c1f513a6 0x8c4e9876b1396 0xb0c4de49cb8552 0x26f64e981f50ed6) (w 0x26f43bb818b13ad 0x272c08584650efe 0x1d8c02281f5019e 0x12743c549bd9322)) (q (w 0x1e2e0fa89bd0f06 0x843c589cd12fd 0x274c3b581f50046 0x276c4c88763008a) (w 0x1d8e4de878303ea 0x1dec0fa84ad137d 0x12840fa478b8ec6 0x1e2c3c187630ef6))))) (q (q (q (q (w 0x195c3a285f88ec7 0xb2c4cb46578d42 0x1a860fa87630ece 0x158a3bdc56d0ac9) (w 0xcbc145478b8796 0x1e7c15487729323 0x1dac15d876f1306 0x1d8c3b38997058a)) (q (w 0x33c350877703ea 0xbb40c5810a83eb 0x1d8e27389328d43 0x19a3b3c4250765) (w 0xb6414f476b89e2 0xcc619983308edf 0xeca3b9c1db0415 0x191a3bbc3930832))) (q (q (w 0x198c02c46478c92 0xb0c187827a8c93 0x24ce187837a8cc7 0x260e0bb834306f9) (w 0x114c2f4892f0e5d 0x19c4039492f8772 0x192e3a6864a8ce3 0x15224cbc5990a91)) (q (w 0x7242ab49bd874a 0x272e2cb8610937f 0x34c4e6c33d052d 0x275e22985ee93a7) (w 0x152a4edc2d70511 0x1b5232ac6550e26 0x1c442a5465b8cb6 0x15aa329c73f0ca6)))) (q (q (q (w 0xb7c3b946d583c2 0x17aa388c0970126 0x124c40949dd84d6 0x278613581f893bf) (w 0xaa4166810b0fd5 0x15524f1c0950126 0x3a408549e58396 0x3a416d810a93cf)) (q (w 0x9fc23c854c93d3 0x9ec38a896293d7 0x1d0c38f49638356 0x1ae24f6c7550e3f) (w 0x7242aa46b98e86 0x27c605a827e93df 0x24c1e6857107d5 0x165c2a449f38132))) (q (q (w 0x27de0d5854a93eb 0x9ea4fcc33b0529 0xb8408549fb8356 0x25404989fd81d2) (w 0x2806062810c93ff 0x17e2501c7530e5d 0xbac5004a058586 0x152a500c0950126)) (q (w 0x68c2a64a078b32 0x1c2c3844a098736 0x282e30088268e13 0x7ea339c67300e5) (w 0x1cdc39a43d987b2 0x1cde2d9881e8e6b 0x1fca506c1d50ac9 0x282a500c7eb1402)))))) (q (q (q (q (q (w 0xf52507c80f0c42 0x1e41f583ed0756 0x284604c80930f4e 0x202a509c1210ded) (w 0x283c4118465093a 0x282a507c4eb1026 0x203c50784f70c4a 0xc1202fc05b00be)) (q (w 0xbb41c44a0b8152 0x1fac07487f6941f 0x1afe36b86be942b 0x17a4cec99d0d69) (w 0x1c4a50bc80b08da 0x9ac2f747138e86 0x286e2bb8a109433 0x201c50b84db13bd))) (q (q (w 0x152a02fc05f09c2 0xc4413d4a178b3a 0x120c48741a7834e 0x10161c98404943b) (w 0x19ba50fc6051209 0xd7c153466f8e96 0x26ae01e89aa9443 0xa52511c60911d1)) (q (w 0x289e1598a25867a 0x28a61ab80e50541 0xa3414481450195 0x28b60b8836c9457) (w 0x28be03180650671 0x19a277c4ef0ed5 0x25323b5c4f509e6 0x2536181830906ba)))) (q (q (q (w 0xda61b5808106d1 0xdae03180610b55 0xa7a518c1e1054d 0x1d2c36f4a3383b6) (w 0xc0c09e823e8dbf 0x1e044914a358616 0xc7406649238f8e 0xfac0ff83890632)) (q (w 0x43404383c308b2 0x114514818b0036 0x129445b883501c2 0x248c463890f0942) (w 0x1f1c40387810bee 0xa7c0e981d7136a 0x280c38d41ff85b2 0x18e4469471b8bd2))) (q (q (w 0x18fc48741ff83fe 0x280e02286a09247 0x231c48784a5106a 0x4e40c74a3791a6) (w 0x11b4464418f82c2 0x23544638a398c02 0x19340864a3b8c4e 0x82c10483870346)) (q (w 0x1aac35a82990382 0x1cfc39e874f0ea6 0x17f21c3c2b10bf2 0x874181464d8af6) (w 0x1ad622d85448d57 0x15ec51d863f1439 0x28f61188302943b 0xe24505816301ed))))) (q (q (q (q (w 0x7fc51d8483063e 0xe1c4694a3f8f8e 0x2874067887f0bfa 0x24ac43480f5008a) (w 0x7fc50580f702ce 0xe143e38a3b0906 0x1141f640f5947e 0x120c31c8a3683ff)) (q (w 0x42a07ac0f51476 0x67c1814385808a 0x6f60ce81bc870f 0x282e052813b0199) (w 0x233a50ec57b121d 0x86c1814a378b32 0x20d42528a3a947f 0x3d417788d305da))) (q (q (w 0x1b6e39d86da81eb 0x232a325c64b000d 0x1c0c3354a3b8966 0x18fc51d466b80b2) (w 0x18e446980f5116e 0x290625088c681eb 0x936126824b0529 0x1ca521c2350441)) (q (w 0x85418140738cde 0x29162cb85ea8cdf 0xc12523c5ff119d 0x1d0c3564a4982d6) (w 0x1d0e022810c8d5b 0x248a525c3cd07c5 0x3d41a988d51472 0x17342c640f58c72)))) (q (q (q (w 0x24d44e0492387fe 0x28e61e8856a926b 0xdea526c45707c9 0x9d2527c17b0582) (w 0xb43bb4a51845e 0x101620c84048eef 0x63a505c0291415 0xac0dd418f812a)) (q (w 0x6e601581b88377 0xeba1dac02d0769 0xb41d943af805a 0x79e01e81e68767) (w 0x7a20f6c03d03d9 0x2540c841e9807a 0x6fe01581be8323 0x3da13ac09704e9))) (q (q (w 0xf40f240f78076 0x7ae01e81ea83cb 0x3c2079c03b01e5 0xfc4ad40f18076) (w 0x64e04a819292b7 0x632023c039008d 0x25c13b418d812a 0x9ce04b827284ef)) (q (w 0x32a066c0290199 0xa406440cb8052 0x118604c84608193 0xec2024c0390091) (w 0xfc1e943b1805a 0xf5601f83d487a7 0x1d9a231c09908c5 0x15cc3884767805a)))))))) (q (q (q (q (q (q (q (w 0x294604b8a508e23 0x10a0dec2310379 0x24422a401f803e 0xe9e01283a68087) (w 0x73a1e0c0370781 0xcc06d41cf806a 0x6be01181ae81b7 0x5f205cc0210171)) (q (w 0xcc06e417d811a 0x115616d8a2881bb 0x24a2514c5af1389 0xcc1fc4929806a) (w 0x1e327800687f3 0x162327c66900b1 0x19b402c46678cce 0x19a633c80a080b3))) (q (q (w 0x4da050c6770141 0x1a2c09b466d8d12 0x57e346815e826f 0x10d220ac6e90829) (w 0x1c2c37c44358dd6 0x4de38581368cef 0x19a20afc70b02bd 0x1d4c37d46698dae)) (q (w 0x10d63a984348cf3 0x1bf2344c74f0d81 0x1d3c050468b8e9e 0x1a363a586948143) (w 0x19ea34ac74b0d49 0x1cec330467b8e9a 0x19f639d867c8cc3 0x1a42340c73b0d01)))) (q (q (q (w 0x1cec00346918e76 0x193e395864e800f 0x1a62352c7030dc9 0x1b2c02c46998d96) (w 0xee01d801a80b3 0x6a03fc07f0035 0xbc00d46c18eb6 0xe601c801a805f)) (q (w 0x6a01ec03d0035 0x1ec00d403f807e 0x1f603e801a80f7 0x6a365c7a50035) (w 0x1f3c00d46d78f4e 0x1ba63dd801a8dcb 0x6a375c7af0035 0x1eac00d46f98fae))) (q (q (w 0x1bf63d9801a8df7 0x6a381c7c30035 0x1f9c00d470b8fb6 0x1cee3f1801a8e57) (w 0x6a3a5c7d30035 0x1efc00d474d8f6e 0x1d4e3e3801a8e9f 0x6a3adc7cb0035)) (q (w 0x3c043401b8fbe 0x460088086801f 0x7a009c013010d 0x11a00fc08b0062) (w 0x9c0244047804e 0x21e1278a508093 0x1b02015c02b0379 0x1d74017401d803a))))) (q (q (q (q (w 0x9e0138038805f 0x1b5a01cc75f0d95 0xd344c741bd8ec2 0x1b2e3c486e48d83) (w 0x1baa36bc7750dd1 0x1e4437c46e58ed2 0x1bae3b286fa8dd3 0x1c0a37cc76d0df9)) (q (w 0x1e5438546fb8efa 0x1c0e3d0872a8dfb 0x1d2a385c79d0e75 0x1dc43a6472b8f1a) (w 0x1d2e3bc874e8e77 0x1d6a3a6c7810ea5 0x1e6400d474f8f0a 0x1d4e4cf83788037))) (q (q (w 0x1d6e0bd82c906fd 0x1d762c682350b29 0x1d7e19e82b306f1 0x17f23b0c2bf13f5) (w 0x8ec0dc47658ae2 0x1da605f828d0516 0x1db601f803d0ad5 0x21023b8c063024d)) (q (w 0x1dd647b88e1093e 0x1d3a3b4c0150ed1 0x20da3bcc72b093a 0x20ea3bec49d096e) (w 0x1df63be88d9094a 0x1e2641c80d31105 0x1e4616482b31059 0x1e4442382b51051)))) (q (q (q (w 0x12604980488f23 0xf923bac77d0ee9 0x5bc079477d875a 0x1fc03d852e8f2b) (w 0x24044df888c8f33 0xd2c43d47a590be 0x11141ea47a7867e 0x1ebe0ef856a8f57)) (q (w 0x1ece12d825f0341 0x20a23dbc16b0251 0x20b23ddc2bd0576 0x1eee3dd8847059e) (w 0x1efe063832d0515 0x1f0e228844f0ce1 0xfaa3e3c21d1469 0x22523e5c43b088a))) (q (q (w 0x1d823e7c6030c02 0xac44234761861e 0xb1443047d3908a 0x17e43e9c7d30576) (w 0x212c16288648faf 0xb2c16188448fb7 0x172c46d47db8fb6 0x182447747df91ba)) (q (w 0x1b2a3f3c6030fc7 0x203c009800f0022 0x263e33e8666901f 0xde24cfc44707a5) (w 0x22da51ac26b057e 0x294e2498a518936 0x2576529895d1195 0xa82529c26b0bd9)))))) (q (q (q (q (q (w 0x9ac1bc4a5581d2 0x210c170888c94af 0x242a52cc75b0ebe 0x1f543384a5b8aee) (w 0x1f6c2fc4a5d902a 0x167c02c872894bf 0x29861db89b88e53 0x153a531c5c50ac5)) (q (w 0x25e413d4a658356 0x166c22885e892f3 0x4c007803c88a3 0x29a605b827c94cf) (w 0x202a535c2130b1d 0x27fe3fb87eb13fe 0x91e123824b03e5 0x92e045808f03f5))) (q (q (w 0x29b645a833d1119 0x87a537c4ab1085 0x15b44d64a71833e 0x29d6301887694e7) (w 0x1c2a4c7c98f0171 0x443724a778022 0x23342d988d094f3 0x29f624e88e294f7)) (q (w 0x3c00980110df1 0x24f42fc47f38fe6 0x322540c1c914ff 0x7da541c13b014a) (w 0x2a1601880350356 0x23d2543c30d1395 0x19f405c48f58b62 0x2a262cc88ae8cfb)))) (q (q (q (w 0xf0251ac30f1469 0x15c44d646e18dc2 0x42c0a081909517 0x2443e14a8d8212) (w 0x37604e80dc8f87 0x2352547c4670fcd 0x24345478a918952 0x1c32547c60311f2)) (q (w 0x1984333470d8cb6 0x17bc00f859b0b3a 0x279c471853b0936 0x2234421817502f2) (w 0x1d6c1bf8a590082 0x261c36781fb0ebe 0x1d8435789a50e6a 0xc3c412879f0356))) (q (q (w 0x18d4485826b057e 0x2a3c42f8639116a 0xeba29dc60311f2 0x15521c9c3930832) (w 0x5ec1be41c38386 0x14ec53a46af8592 0xb1415f88b28a77 0xe942cd8a648ebf)) (q (w 0x27a60c589e893cf 0xb43c084eb0901 0x6ac12540298052 0x24404785ec805b) (w 0x281e0d58a0694b3 0x1a33ac6750a19 0x88c1074a8f8166 0x1aec13e41998332))))) (q (q (q (q (w 0x12e425188e0841f 0x1aee2e285648447 0x2a4e00880130075 0x2a5614b82490531) (w 0x1caa4a1c1a51285 0x2a5e4098011001e 0x249254cc0ad112d 0xd7c1814925815a)) (q (w 0xb5c16a87749537 0x2a541a18072953b 0x268c3984a95852e 0x1524550c9dd153f) (w 0x9645214aa38b62 0x17e2552c3050612 0x2aa62f48aa792e2 0x8ce18282330615))) (q (q (w 0xf524acc9590d6d 0x117c1f54aab8722 0x2abe3028906955b 0x2ac619a833700cd) (w 0xa2a509ca130aad 0x6b42a54ab3818a 0xe941cf8944956b 0x2ade2b883d2928b)) (q (w 0x1b2a4aac5b312a9 0x58c0c84ab98c02 0xde255dc10d0212 0x6ac13586550da2) (w 0x2af639a89d68cab 0x184255fc26b03e5 0x194c2fc4ac193ea 0xa52561c1ab0ca7)))) (q (q (q (w 0x86c2c74ac5868a 0x99c12685ea958f 0x2b26254878c849b 0x4ce1be813306f1) (w 0x2b2e2dc85090c2d 0x9ca282c5b90a09 0xc7c1814acd84aa 0x17e21a9c353159f)) (q (w 0x72415d8ad19316 0x2b561df855295a7 0x1b1a56bc6bf0531 0x119c55c46c78c9e) (w 0x2c00484930e9a 0x11dc0144ad9801a 0x2b6e2b985fc8053 0x24ce155833d1265))) (q (q (w 0x1c2a534c31314d1 0x340058009092e 0xa631b80290f02 0x2ae256ec26106dd) (w 0xa43a78ab988da 0x1e84004800d0016 0x1e0456480298c4a 0x18843ce478188ca)) (q (w 0x86c18547818f02 0x2c0048ab88f3b 0x1e063c087a1001a 0x1e34310849d0e15) (w 0x2c3c087850052 0x19a2004c009001a 0x8941bc400b8166 0x1e82006c31104f6))))))) (q (q (q (q (q (q (w 0xa43c6800915b2 0xa3a004c7810f0a 0x9141bc4029864a 0x1e060cb827a8cd3) (w 0x79a124c2490cd1 0xd7c30f466984ba 0xb6c07489b48f0b 0x94e129827485b7)) (q (w 0x171e1ff85c70b19 0x25f23c6c0ef054d 0x173c56347a18356 0x26d60d2827e92fb) (w 0x2ae616c834d1465 0x71e0e382470aa9 0x91e1d2839f1285 0x16b42d9856b0dd1))) (q (q (w 0x1c0c01e803f1287 0xd2430b4ac78012 0x17fc37e450b8a16 0x2b6630186d69593) (w 0xa9414782d30371 0xd144c6873b0276 0xc9401e803b0676 0x1d8c2684adf8012)) (q (w 0x1b2c08f83090b16 0x2b7c30b860109f2 0xc9456485a9125a 0x240de86030dae) (w 0xaa43df874c8daf 0x263256fc5f90952 0x6e4147813b0702 0x2b6419b893505c6)))) (q (q (q (w 0x1caa49ac73f1346 0x24d631f893515be 0x1c0c49a86390e15 0x1bec55e86d2926b) (w 0x1cac23083e50d5e 0xa3c06383b30c6e 0x1bac37281b904d6 0x9c03f82eb05d2)) (q (w 0x2419b801b007e 0x4ec4c68ad8957b 0x1d2c1a28abd0516 0x1f4381893506de) (w 0x169c2d4859700f6 0x6f449683370b42 0xec01e89690e76 0xba40dc4abd8012))) (q (q (w 0x2af256cc28b051e 0x3040844abd8c42 0x1f0c06886eb05ce 0x17ac4ee82690dca) (w 0x9c017801d1552 0x1d1439a812d0076 0x34600482b70bf2 0x2b1e2d08ac70035)) (q (w 0xa3c06084b70dd5 0x1894395854b0346 0x17e439f89a3066e 0x24b42cb8ac7056e) (w 0x2455e870b037a 0x24d63138934958f 0x1d2c39e89750dad 0x16a40de892d126a))))) (q (q (q (q (w 0x1b5e00487030b2e 0xb3414580c10dd5 0x250c36b4adf8552 0xf401f87030bf2) (w 0x6c49a874b15be 0x1c2c2cb85a90b42 0x6f44968337157a 0x1abc37546d78012)) (q (w 0x1b9419d82d504d6 0xec37a82a70546 0x2a5237ac009007a 0x99c134864901a2) (w 0x2aa42f58451089e 0x1cac37a873b158e 0x7449a86250e96 0x16a42cb802f0072))) (q (q (w 0x1c2c0de892d025a 0x1cd42d0801b157a 0x196c39e89390e8a 0x15aa00ec0090e92) (w 0x742fc40d18b96 0x165c49a874b15be 0x6f449683370b52 0x1b5c0048abd0e16)) (q (w 0x25e2228cac9003b 0x4fc09446d78562 0x1384254874c8deb 0x114430886010d96) (w 0x1c2c31f872b065e 0x114631387030c72 0xeba365c231043d 0x244a5472b884e)))) (q (q (q (w 0x24b6004892c926b 0x19a11fc009047d 0x243b140678012 0xcc600483308ec7) (w 0x13ba4a1c0091455 0x243b544ef8012 0x1db6004876c8ed7 0xf201fc009007d)) (q (w 0x2403f403d8012 0xee004803a80ff 0x1e6203dc00900f5 0x2403e47998012) (w 0x1f1e00487c680fb 0x2a4a4a5c00914cd 0x2455849798012 0x28ae13486708013))) (q (q (w 0x29e14680a71285 0xa7c151816d01e5 0x2a4e155829494cf 0x44009800f0dd5) (w 0x2ac3ca46eb8fd6 0x2fc06381288f2b 0x17e43908996952b 0x3c009873a8e43)) (q (w 0x15924cbc7f70022 0x4e40944ab183b2 0x11d4239873a957b 0x17e44b885ea958f) (w 0xbac023497184d6 0x19443964adf85d2 0xc8419180668ca3 0x164a191c2890643)))))) (q (q (q (q (q (w 0x19a4150472d843a 0xc941814ae18546 0xcce199892c95c7 0x2aae1f58aab07d9) (w 0x14c424b8467100d 0x1d404a80990a8a 0x2b96309848300f2 0x3da573c601101d)) (q (w 0x2ba6086810b0146 0x1e43008467101d 0x2b92575c07700ea 0x2b9624e881300be) (w 0x1522576c38703c9 0x114c1d185e9153e 0x2a7e09283088747 0x204a114c22906f1))) (q (q (w 0x28c4a14aef8952 0x28544054943851a 0x278e15b89e3059a 0x202c50ac50f15cd) (w 0x1d403c854515ca 0x17c04c809500ee 0x1804236880e95cb 0x272e19289ca95cf)) (q (w 0x254a572cae5104d 0x18945724af1868a 0x1c12572c6371046 0x67c185470580b2) (w 0x99c5154af386de 0x2bd617085fc9457 0x43408580a30199 0x16e04a809300b6)))) (q (q (q (w 0x127c57bc4651015 0x15ec2fe82f30fd6 0x202a57ccae51026 0x2be440184650936) (w 0x204a57ccae51026 0x2be44038ae50956 0xc94538820495f7 0x206c2c78611050e)) (q (w 0x16cc1d185970b32 0x15cc40188170bbe 0x43402d897b1326 0x201c57d87eb05e6) (w 0x17403c805f15f2 0x25c04a809300ee 0x178457288130c26 0x208c5728aee80b7))) (q (q (w 0x2545758806812b 0x202a02dc05b012b 0x140c04bc80f08da 0x1e41d1c6170c02) (w 0x1dc03a8ae51026 0x1d443fb834512f7 0x1e430080968ea3 0x127404bc07500ee)) (q (w 0x6f2575cae51026 0x208a577c47508e6 0x16c40f8aeb0c6a 0x18d453f882280b7) (w 0xd142d981c9103e 0x1fdc02d87ef0566 0xc942d0861094ff 0x180c2ff87fb1036))))) (q (q (q (q (w 0x2b0c54386d695d7 0x1e457587f30356 0xacc02f807700ea 0x19143fb805b0fde) (w 0x2b941b886131046 0x15c44eb8802950f 0x2bb44d185650e62 0x1dc2cb860d0a96)) (q (w 0x207c1358ae51026 0x2bba4ebc7ef0c6a 0x275c2c78aeb843a 0x1fcc30181ab0ff6) (w 0x1d41b8836f00f2 0x16c3f780770c26 0x1fec5758ae293af 0x16c440d89d70c06))) (q (q (w 0xdbc5438635103e 0x203c2d6861306e2 0x1d403b80790c02 0x249a4ebca7f102e) (w 0x6ac0e283170d8a 0x152c56285050352 0x180c38986b912ea 0x165c2f587330e5e)) (q (w 0xde40bb830d0c22 0x1e8c044813306fa 0xacc1a28ae51026 0x9ac4eb805f0fee) (w 0x202a044c05b0fde 0x114c281880313e6 0x1cd44ba85ed0c2e 0x9ac04486d30d9a)))) (q (q (q (w 0x1fdc1a28ae51026 0x207c4eb805b0fde 0x1afc56240898c6a 0xacc0e485550e4a) (w 0x1b162ce86488353 0x205c04487511045 0x1fbc15989d70352 0x14ea02dc7f700b6)) (q (w 0x1d944ae408995ca 0x1abc0de89ff08d2 0x2ac14f826b03c2 0x18d44c482d7103e) (w 0x25ec3ac865b0526 0x2b9440981ef0112 0x184c1b882f906da 0x22602d807500ee))) (q (q (w 0x207a0dec2cb0bf1 0x184431a859713ba 0xafc52b881e8d9b 0xc3419287f30c6a) (w 0x1e404487fb0d9a 0x1cd402f807700ea 0x208c3ac865b0eae 0x25ec3aa8741037a)) (q (w 0x2260cd81b880bf 0x204c2fc849d13c5 0x25d41d146cd95ca 0x208c1d1c6cd0e7a) (w 0x1e402f87ef0e22 0x2b94409807700ea 0x1e41d1405f80b6 0x2b94409807700ea))))))))) (q (q (q (q (q (q (q (q (w 0x1d403c8ae68747 0x2b944ef46cd80ee 0x6ac3578a008e5f 0xe6c3f7854d04d6) (w 0x207c50883e50af6 0x24c39788071436 0x2b9440588130132 0x27142a983b71006)) (q (w 0x1d64389871f0cb6 0x202c28186170eaa 0x205c1d188230d9a 0x17e572881300be) (w 0x784049c1bf0341 0x25842d085df0e22 0xc2c57184cf0b26 0x203c40d8aef043a))) (q (q (w 0x17403c86010bfe 0xcec309807700ea 0x17c19f87fb00b6 0x286c39b405d812a) (w 0x201c1708765102e 0x127c24988030fd6 0x204c04b84830936 0x16c02e809515ca)) (q (w 0x16c31c87fe80b7 0x1764f6861680b7 0x17e2408469075d 0x201a03ac2e51565) (w 0x204c254849d15ee 0x16c03bc82315ca 0x1e618f861080b7 0x170a04ac5c90ef5)))) (q (q (q (w 0x65c2a540978ca2 0xb9c06287428133 0xebe0e9829e8747 0x163a2e1c0c5051d) (w 0x26a41f24651843a 0xc5e36383168d5f 0x6e2363c3250c21 0x188403b46cd833a)) (q (w 0x1c9202dc05b104e 0x7044c0407795ae 0x8ac11381f28e23 0x1cbe1a28a928457) (w 0x1cde06282e70519 0xa8a064c0150191 0xa7a3a8c0e905aa 0xaac13d475986be))) (q (q (w 0xd2e1a582948ef7 0x9ac4d286cf0eb5 0x1e8e008894a8eb7 0x23fa3f5c05b1355) (w 0x1db23f7c85d03b6 0x16c00780130022 0x1d2a3c5c78b0fef 0x16c008800f0026)) (q (w 0x3c00986e88ff7 0x1b2a3ffc05b0022 0x95c53846cb833a 0x69e15f81a69007) (w 0x2b0a3c7c78f14b9 0x8c1234807858a 0x91e15f86548047 0x17662ec80850bb5))))) (q (q (q (q (w 0x176e02d813b00cd 0x2a8a32ac2b515e1 0x16c3d1480b8b32 0x82a409c25f0f47) (w 0x1141064817808a 0x207e0b6895a9037 0xfa41f5841f0765 0x254a413c3d51047)) (q (w 0x105c230494b92b2 0x3c4bc4437886e 0x16f40d4495380b6 0x25e60ea820892b3) (w 0x1ea4bdc1770f85 0xaf443040eb81d6 0x26a608f83089313 0x21da4d5c60110ed))) (q (q (w 0x175c30f49d78bfe 0x278e07682a693bf 0x100a4b5c57512d5 0x20e21cbc43f072e) (w 0x124c46b49f38956 0x28061db849093ff 0x164c2c6825b043d 0x3c009801c843f)) (q (w 0x1804486401d80b6 0xd1430b4a1191da 0x16cc02e89b69437 0x185c4f6855480bb) (w 0x13a4276806693db 0x97c0f244ed80b6 0x4d403986c294bb 0x10cc0ad822706e6)))) (q (q (q (w 0x71c0f9827b04fe 0x15542ab82950532 0x259449c86a30d66 0x6ac2a6870f0e32) (w 0x29220adc2ad0392 0x96c30f443382e2 0x1592361c3610606 0x16c1518567103e)) (q (w 0x16c0098a78903f 0x1d8c1fd84d09493 0xca419382ff00ce 0x24b42c74a7180b6) (w 0x15c41f14a7980b6 0x19ee33d868e94ff 0x2a1e06082e50515 0x1daa190c05b0641))) (q (q (w 0x4c53b476b80b6 0xb7452a4a7780b6 0x2b0e09e81289547 0xea56bc1431565) (w 0x11a4235828d0366 0x138c26f806695cb 0x16842c844df80b6 0x4401f856889c7)) (q (w 0x16c3d1800f0026 0x152c116827a8ad3 0x10443334591835a 0x9ec13f854d026a) (w 0xc0c0b486f495cf 0x16c49a46f58612 0x24b602d892c926b 0x19a11fc05b047d)))))) (q (q (q (q (q (w 0x16c4ad406780b6 0x11e02d804692b7 0xcc23b1c05b0ec5 0x16c277433180b6) (w 0x4e02d801289df 0x42007c05b001d 0x16c3e3401180b6 0x2602d80088f8f)) (q (w 0x2b7a191c05b0645 0x16c1994adf80b6 0xcce4eb887080b7 0x5a419382110605) (w 0x8a24ebc12900ce 0xc645594229845a 0xadc15e88a7106e 0xb2c453422d8552))) (q (q (w 0x66c0e989c110a2 0xb2c42849c18552 0xd3406288a715ca 0x2704151829f14ce) (w 0x119423584690e9e 0xd3414f49c18552 0xb0c42888a703a6 0x1d3c4e0886b058a)) (q (w 0xaa4232846b08d2 0xac4116886a9383 0x8b623289c11102 0x175430f84450ad5) (w 0x299e11685f89383 0x235c10e860511b9 0x11ac234874f08ce 0x253c14a4aeb88ca)))) (q (q (q (w 0x220419d822d0ca6 0x11ac234874f06be 0x299c39e893908ca 0x2bc240422d95d6) (w 0x5e426b866d129f 0x99c45c87c3075a 0x17a42f5845304d2 0x53431285ad11b2)) (q (w 0x1edc094876b0c3e 0xca4193810f00ce 0x8b4181830b061a 0x235c3e4878308d6) (w 0x1d1439a874108ce 0x2bac1a988a714ce 0x2202087c46511be 0x21ac0d182a70dae))) (q (q (w 0x2b8c0d0830d02ce 0x186c0e083030616 0x17443ef80110aaa 0x23742c785ad0ba6) (w 0x237c08785970b32 0x48423584690e9e 0x11945758a670e8a 0x1804471410f8c46)) (q (w 0x119c46b810f045b 0xc9c033410f88ca 0xc6c03342698652 0x31c147431b863a) (w 0xc240b48128863b 0x6d419a828e86a7 0x43c30488928cdb 0x43e232846711ae))))) (q (q (q (q (w 0x21aa10cc2190021 0x267c2b347b7940a 0x6cc14447df8aca 0x277a533c30d133f) (w 0x181444a49df86ca 0xaf443d4aeb8c0e 0xadc4164aed859a 0x17f2576caed1062)) (q (w 0xc9c3374aef85be 0xde44d3827a8cdf 0x11cc23a86e8934f 0x2bc621380668dd3) (w 0xcae196832b00cd 0x295422a89d10fd5 0xa8a57bc75101d2 0x3041454af983b6))) (q (q (w 0x17542eb895295f7 0x2bfe21c83d295fb 0x82c104823704e9 0x3c008874e84eb) (w 0x50c0c64b018026 0x442ea8a389607 0x3c01f45d583c2 0x2c1e1e783d1160b)) (q (w 0x199a584c2d31465 0x17344a946918d22 0x11bc3814b0b8b9e 0x254c1514b0d88e2) (w 0xd5c3f582d106aa 0x5c41308010961f 0x4c3814b118892 0xf3c2b54703801e)))) (q (q (q (w 0x1e361b3878c9627 0x2c5625884ad1065 0x278c57e8b130075 0xa924f1c78d054e) (w 0x75c1534b1783ae 0x2c6e189837e9633 0xa9c4f1848f0f5d 0x1664550448f83c6)) (q (w 0x38417b49e3940e 0x14a429387a285ef 0x295e1658a568f47 0xa424bdc97b06f9) (w 0x172c30f4291836e 0x25e60d98978963b 0x2bee033832b15f5 0x241c1f5859914b5))) (q (q (w 0x1ddc1d9858d083e 0x443814a5b8b2e 0x2c7e28d85170e07 0x2c860d582bf03ed) (w 0x2c8e0b380a901ed 0xc2a592c25d06dd 0x26a2593c16d02ce 0x24a414a49a98642)) (q (w 0xac415189969653 0xca40334b2b8552 0xbfe17f8610965b 0xec420f83db0895) (w 0x682597c4670766 0xbfc268455f8abe 0x2cc6134861085ff 0x20da599c2ff07e6))))))) (q (q (q (q (q (q (w 0x2cd646c88c70956 0x2cde24984991075 0x2cdc41a849f1195 0x148c5994b35966a) (w 0x2ce6503884e966f 0x32a59dca4711a9 0x2cf6144828f05ce 0x148459fc511121d)) (q (w 0x184418f86448a43 0x11b459f8b329683 0x23e453e890c9667 0x2cce2338b3294fb) (w 0x2d0e39685d90895 0x238c47c849311a9 0x235424988e2968b 0x21dc12388b4968f))) (q (q (w 0xec4485885f14b6 0x240c2de89ec848f 0x202c47d49ed91fa 0x27b402e88ad10ae) (w 0xbf40d081c1048e 0x1b1c30881bf061a 0x17645a184f90c72 0xf841ed85710af6)) (q (w 0xec4032841f0e5a 0xcec1cd83b30eee 0x1765998b370032 0x91e46284a31085) (w 0x2404405c5ff11f5 0x91e12388e290af 0x172456c2e9133d 0x17c4597405d88ce)))) (q (q (q (w 0x267e00c805d0eee 0x267a4f6c5ff1209 0xec24cfc46d167e 0x17400c899f0aee) (w 0x148c268405d88ce 0x49c29084d08a47 0x5400c83b300c6 0x18e402e80830eee)) (q (w 0x18c093852306da 0x6400a83b30eee 0x17602e80850106 0x3321b6c2d10511) (w 0x1486084810b0282 0x230c470849b11ed 0x119c02e4917922e 0xd9c1b2801080bb))) (q (q (w 0x1fac12c81a0933f 0x5a42684a5b8022 0x296e52d8b2f82e2 0x1342599c0190761) (w 0x540938b378c3a 0x15fc0d98a2e967f 0x18dc308863b0c7e 0x2cfc23687af0a5e)) (q (w 0x44093826109a2 0x2cbc0318a5b002a 0xf6c00c83b30eee 0x163a52dc05d1666) (w 0x240a599c26104b2 0x143c3224b3f8bfe 0x2d2657685f89687 0x23845a5c4991081))))) (q (q (q (q (w 0x42459d896d1692 0x80c2bc8b4301ee 0x3340d081a3037e 0x1fac39680150d8e) (w 0xd6c1b0834f042e 0x24a4b6c1710022 0x85c4b6857b0d8e 0xbfc0b880110fd6)) (q (w 0xec4031806507c2 0x641cd83b30eee 0x68202eca5b00ba 0x119c02e496d842e) (w 0xf6c1c883b080bb 0xf7c20f83b48723 0x231425388f8876b 0x11cc23a807c87b7))) (q (q (w 0x2284303890687bf 0x180c2ff889a94b7 0x125c4864a5b94b6 0x1741ef4b4d91c6) (w 0x3c3b883b2969f 0x11d403f47718026 0x1dc459b4b5188e6 0x296c3bb8b2f16a2)) (q (w 0x22e23b8c05d169e 0x247259bc497095a 0xaac45949139226 0x1ca2489c9131116) (w 0x3c564491d94d2 0x129c46c4ac98026 0x2d56007801a96a7 0x11cc23684750f31)))) (q (q (q (w 0x187402e863b16af 0x2d663b8877705fe 0x2d0c2888ac91699 0xbfc30e8b2f0c8a) (w 0x1745ac8b3b00f2 0x1ddc17f861d169e 0x18dc5ab40798ee2 0x1dc417f861d00f2)) (q (w 0xa2a03cc05d0eee 0xac443b42ff85ce 0x119c03c4771911a 0x290652088b680f3) (w 0x2b2644f86031219 0x238a5a1c5dd0fed 0x16325a6c8c50942 0x19410f4b4f84c2))) (q (q (w 0x2d443bb80130766 0x2cbe3bb8b2f169e 0x2cba107c20f0bf1 0x17602e807908ce) (w 0x177a597c47500f5 0x18425a7c5770ae2 0x1e43bb859305fa 0xadc2fc405d80ba)) (q (w 0x176233805c80f3 0x1d9a17ec321051d 0x138402e8b5788e6 0xb54146405d80ba) (w 0x12c424b883696b3 0x2d76169828c96b7 0x5260a38149051d 0xa3c14482d50195)))))) (q (q (q (q (q (w 0x23e453788d496bf 0x2d8e29d88a096c3 0x177a540c2bb1501 0x8542c7859307fe) (w 0x247c2fc4b339666 0x2d9654888f8923f 0x164a5b3c4a910a9 0x136c3224b69842a)) (q (w 0x109427083b296d7 0x2dbe288844a96db 0x23f647e85bd1205 0x23f42d985b111f5) (w 0x210425588d291fb 0x180c44f4b7191ee 0x20dc250883296e7 0xec0ee8952906f))) (q (q (w 0xea5bac2a1053e 0xbde153829f05ee 0x21e25bbc2130b25 0x10125bcc88f068a) (w 0x6dc14444058886 0x15140b0812696f7 0x268c2a74b7d89a2 0x163c12b87f696ff)) (q (w 0x248c292861901a2 0x2042ef4b81963a 0x2e160d882049707 0x22725c3c6031131) (w 0xb1c4164b898c06 0x96c2c9482d8562 0x11242684b8b8b1a 0x2df25c6c1270432)))) (q (q (q (w 0x144c52d4b7d8a2a 0x28e051803a8a27 0x2d2e4708b4b11a5 0x1fde3fb87af0ed9) (w 0x49c26885131281 0x2db423a83b300c6 0x87a093c4670eee 0x49c2c68593171a)) (q (w 0x18c3bb847516da 0x49e23383b300ca 0x6ba289c625121d 0x2df44a846918d22) (w 0x2db41da83b300c6 0x49c233877708ea 0x2df63d983de824f 0x29464638a511195))) (q (q (w 0x2d6c46384a51069 0x10142684b4b9696 0xb0c45a44058c3e 0x8640d04b5b90ee) (w 0x5bc0b384d0971f 0x29b653688a09723 0x22e2054c0a90075 0x88e41b8223094a)) (q (w 0x254a41bc46d1125 0x7245134b9381ca 0xa2417580ca944f 0x2d4c4634b95851e) (w 0x224a4aec95d1172 0x2d4e44b88910926 0x15625cbc621024d 0x20c5c645598b66))))) (q (q (q (q (w 0x87c2c98475169e 0xa7a10fcb8b0b1a 0x16cc0d44b4f83c6 0x2e665c880f2971b) (w 0x2e5c1d8821f14b5 0xcdc0048419066a 0x119c5b681270c22 0x28bc23383b2843f)) (q (w 0x2db43088639043e 0x2e2c2ef4127824e 0x1cb403f821f8b1a 0x10662928010866b) (w 0x28be3fb8b7d1685 0x10624b6c96d0021 0xc0410b84050a46 0x148e24b88da8833))) (q (q (w 0x14542684b6d919a 0x25644404b978246 0x236c42888a711ba 0x22bc0de88589103) (w 0x14942024b9b920a 0x1b1c09344058246 0x440e8896c8a4b 0x2e763b3852483a3)) (q (w 0xbf25cfc31900e9 0x11fc26f8321147a 0x1745ce8525084a 0x874185447f824e) (w 0x13342ae861e89bf 0x106620c830b0342 0x10641c389c112d9 0xc042684419880a)))) (q (q (q (w 0x157422481a10a4b 0x112c180855e9383 0x2d0a2afc9c109a2 0x270603e807f00f6) (w 0x1bf43a585ad13c5 0x1be43b6801b0dca 0x49c02e8b810832 0x15b41c8877708ea)) (q (w 0x11fc1d88575037e 0x106623383b300ca 0x270451785110abd 0x2b1a2afcb9708ea) (w 0xf417b81ab0dae 0x25f4524870b0df2 0x2e5c2af89230e5a 0xc3418f84191682))) (q (q (w 0x15b42ba81bf0c22 0x11d4093847f00ba 0xe443bb83b50762 0xbde23383b300ca) (w 0x6c37e8b2b0e41 0xec03e807f00f6 0x106638586f9007a 0x144e23684670a25)) (q (w 0xac10081fd04c5 0x2e5c5b781d10022 0x10642898b410bb2 0x11d423f805d0736) (w 0x119c1c88777076a 0x74617b857f024e 0x164c19a86190a49 0x1ddc23a81d10b1a)))))))) (q (q (q (q (q (q (q (w 0x49c30882f708ce 0x74431d890e83a3 0xec20e8c46d08ce 0x43459a41fd8ae2) (w 0x11b42fd862d0322 0x18ac2338475019a 0x49c23f805d080a 0xec41f083b300c6)) (q (w 0x223217bc1d108ce 0x1f9442f887702b6 0x56c4434335904a 0x21c440c87d910b2) (w 0xa8442b83350bfe 0x64408680f30723 0x2e441c843b5819a 0x18e42fd8637076a))) (q (q (w 0xbe402e839b05ee 0x7f423a846d024e 0x15ec1f080630eee 0xecc23f81d10762) (w 0x56c4cb42f788ce 0x1ec37486e5054e 0xec017803900fe 0x1cb45c586f9007a)) (q (w 0xec43bb857b05ee 0x119c23a81d103fa 0xbe423f805d0736 0x77c008402f824e) (w 0x11242b5403992da 0x48c185405d888a 0xac4152873a824f 0x74601d803d0552)))) (q (q (q (w 0x7f64438345115d 0x682152c95700cd 0x80e0e9829f0406 0x238a17bc3010b25) (w 0xaec42543018936 0x22f21c8c91b056e 0x22ca1dac4a9095a 0x213a1f0c88b068a)) (q (w 0x22da202c8690356 0x20ca1dac3b51476 0x237446784950932 0x11fe1708b988833) (w 0x1384017c473005d 0x56e0ad888a8a4b 0x21a22afc49b1189 0x213c46788a513c6))) (q (q (w 0xc1e18d83068bb3 0x1b9601f803b0921 0x29b2119c4c90465 0x245af44c98f4e) (w 0x23fc0ad885c8dd3 0xba0adc7e11042 0x29da017c52516ae 0xb9457d4525801e)) (q (w 0xd741ad80108df3 0xf861f0890c8dfb 0x162e268858b0611 0x1d2e16282cf1055) (w 0x1db643482b110fd 0x1e9e46f849711a1 0x22f64528497114d 0x246e16582cd1051))))) (q (q (q (q (w 0x22da491c4a911e5 0x255e58a88350972 0x25b60b081390319 0x28be05b83130505) (w 0x69c5738a8f04fd 0x4844d288070386 0x268c2a6839f0e8a 0x6ac16285f90e7e)) (q (w 0x1c9c2c8859e8387 0x24722c8c2c500e6 0x16fc2c883490452 0x1d2432d89a50386) (w 0x1d140908987038e 0x268c2a688070822 0x6ac16285f90e7e 0x70c31e88ae8387))) (q (q (w 0x21c442c8467119e 0x20643ec879311f6 0xba0e1c5e10bfe 0x8c43664591884e) (w 0x233c31d89228b3f 0xe6c4fa802e8d9b 0x180c363889a8e4f 0x17fc36684e10be6)) (q (w 0xfec21441c38386 0xdc01a85568be7 0x247610a80668d9b 0x2a62209c4130a91) (w 0x28ee25489f58c06 0x229251ec4a91021 0x180c4244a778c7a 0xc0c08f891c951f)))) (q (q (q (w 0x28f4402491d860a 0x2a660048610947b 0x2b1e48e866f1659 0xfec22e84e50851) (w 0x132c184445d8b42 0x2bee216855295cf 0x17c410a8ae709c5 0x16840048a990ec6)) (q (w 0xc4c208872889c7 0x269413d81a70a9a 0xb2c0de873f1346 0x21a42028a77100e) (w 0x20143bf889109c6 0x16142f086031476 0x18ec2d0802f08ba 0x10460078a48834f))) (q (q (w 0x18ec0d38b67109d 0xdf20d3c1c30b02 0x1fa20e1c08d011e 0x7c0fd44e3896e) (w 0x69e23381a68e53 0x1492385ca9f0e15 0x2b5251dc35d06b6 0x251c38545bf8b7e)) (q (w 0x1d8c2f8821514d6 0x9fa2f8c0091532 0x2a4c35b89a508f2 0x222c1f0815b0392) (w 0x6ac45988d311fe 0x14920adc85d0ebe 0x2b1c1ad835d0b8e 0x17c443a82f902b6)))))) (q (q (q (q (q (w 0x69c2c0802f08ba 0x119c31e81a716e6 0x27b20adc1a713da 0x56e0d3815b0b42) (w 0x19a0d3cb371481 0xfec2c943e19352 0xfec396445d87c2 0x6c410982408b03)) (q (w 0x171e3c081ce8363 0x15e4236863b122d 0x6dc102415b82b6 0x5406545f185c6) (w 0x251e0098a968e17 0x24324d4c2590609 0x18ec47c4a419522 0x56e0ad84671482))) (q (q (w 0x11760dc819d08b9 0x20ba520c4ad1189 0x50c1454a498c06 0x8740d04a6b8282) (w 0x2a46158829694ef 0x136254bc02b0409 0x235226cc0590dfe 0x12c441f46ff892e)) (q (w 0x3044964a9f91a2 0xc943638ad585fe 0x2b5656a861095cf 0x18342f9c45b0be5) (w 0x1d0a58ac4db0012 0x2cae17380c10312 0x24b40178b150c21 0x29845b64b1589b6)))) (q (q (q (w 0x116c4b283e50f4e 0x6dc2a580670e1e 0xa240db8af10346 0x259626d86110b2e) (w 0xfce1f983f707a9 0xf941f9860d0851 0x2422d804509b6 0x2cac4b280090b22)) (q (w 0x721f9c2e7008a 0x96410e85110a2a 0x47c56383e10b16 0x18c54c833700c2) (w 0xfcc5a5401d89b6 0x11b40ad857d0afe 0xf860ad864508ce 0xf861f0863f1281))) (q (q (w 0x191458a801d16e5 0x27b41f0815b0afa 0x11d4228401d87c2 0xcbc14481b308e6) (w 0x56c2bf801d05c6 0x225c2548890803b 0xfce0ad8b6a87c3 0x1e9a1fbc92d0c21)) (q (w 0x162c0a5850f0186 0x18445c48189023e 0xd6c48e459187ee 0x24760858ae912a6) (w 0x1abe2d987270d5d 0x1d144d1812116da 0x247415485f90e7e 0x144428a80c30a82))))) (q (q (q (q (w 0x47c2c5814b0a1e 0x143e0c48063008a 0x4842f4844d0d5d 0x1cfc3a289a30e6a) (w 0x125c43545418b66 0x281445e491d90d2 0x150448ec46d123a 0x15f42bf8045003a)) (q (w 0x2506233854182b6 0x165c2878965970e 0x15fc2c883f70c22 0x143e1f9815b0afa) (w 0x19122c8c3451521 0x2e22287c15b0a1e 0x2e22530c5f304d2 0x1c9c3228a61126a))) (q (q (w 0xb0c2fc873f1346 0x56c2be88b110e6 0x1c9e28783f3003a 0xef41a283f91521) (w 0x218c44988790b7e 0x11b416e8603111e 0x26dc4dc81c1040a 0x48449c89bb14b2)) (q (w 0x1d1439e89a30e6a 0x16cc11c823b0e7e 0x164443c4239923a 0x24e4301888f10c6) (w 0xb7406785f90e7a 0x51408681070552 0x2e1c11c83390312 0xbc2f9826908ce)))) (q (q (q (w 0xfcc2bf8045003a 0x56c2be87270a1e 0x165c49a89648473 0x1914393850f0472) (w 0x136c308423982b6 0x149410d83088673 0x47c2c585110a2a 0x136c19c892d16e6)) (q (w 0xfce0ad82390c8a 0xbc2f9826916e5 0x24d45b943f989b6 0x8e41f9864507f2) (w 0x2cfa11cc15b0afa 0x165c0ad82391282 0xce611c83391016 0xfce45284a91155))) (q (q (w 0xce60ad83390c89 0x180c22d82691135 0x1d144d181210d5e 0x22bc4388a050e7e) (w 0x11423385410b32 0x15fc00e8239167e 0x202c0ad857d0672 0x27b40ad86450472)) (q (w 0x115c10f401d8472 0x13941fd802f0852 0x2542017c33100b6 0x184400e863f09c2) (w 0x43406189508473 0x11411c892d030e 0x15f400e863f05da 0x74017815b0afe))))))) (q (q (q (q (q (q (w 0x23ca017c15b0afa 0x1194523415b8bfe 0x8e631f815b0952 0xbc11c863f127d) (w 0x67c0f6401d803a 0xbc4f6423984ae 0x12dc415401d803a 0x10f42c6402f90de)) (q (w 0x232a19cc43708c2 0x20ea1fcc4b70962 0x143e1fc88350952 0x7423684671695) (w 0x152c0118548803b 0x15f60a8817c8a83 0x235424b846d11c5 0x7600e890d08ce))) (q (q (w 0x17aa011c0b30045 0x1cd42db8555048a 0x9bc1c442458242 0x5940b6810a8b17) (w 0x5f6347817c8b23 0x240c42c8a53115d 0x103e20784128be7 0x104e45782b7110d)) (q (w 0x8a00ec5130039 0x16a45bb4023816e 0x21d2263c763098e 0x16f44624513855a) (w 0x2c3c5ba45bd9182 0x1abe01d89688d1f 0x241a393c01116a9 0x2e0a405c8fd0b5e)))) (q (q (q (w 0x2e24485483b8106 0x254c007852090f3 0x1d4e3a98a92911f 0x2d4a449c59913b9) (w 0x3b4570491d8c06 0x24fe2cc887081db 0x229c42889e311b9 0x2564442494190d6)) (q (w 0x23e442a88ab11e6 0x256617985fc92a3 0x2596052813b0195 0x25a645384991061) (w 0x164a4ddc2b513a5 0x252a4e9cb8b0d96 0x23e24a5c0b5055e 0x258c42c49ed94de))) (q (q (w 0x12ac41f48c19182 0x24743108b4492c7 0x29860e68554923b 0x17061a385c10c2d) (w 0x9d2578c5b5124d 0x9d61d781d306ca 0x2c56046808f06fd 0x206a29ac53506f9)) (q (w 0x122c3ca481b85da 0x5860b08abc8917 0x88a3cac519163d 0xb444c842238bee) (w 0x244e13c8912957b 0x43a264c2f90991 0x15444054b1f8906 0x17c613785f09017))))) (q (q (q (q (w 0x123a57bc2d515ed 0xb44347448f8bae 0x1a3e4eb812a8baf 0x2ca23a9c2ab0ea5) (w 0x35e14b80d901ae 0x2a1a06cc5e11015 0xd94247432d865a 0x3b600a80ec891f)) (q (w 0x1a3a405c2cb12e1 0x167455a468f802a 0x275e211846092e3 0x3c00980110df5) (w 0x2a1e24988aa8df7 0x247648786371239 0x7b255ac2dd162d 0x836106820904a2))) (q (q (w 0x9462bd89591669 0x229a4acc57b12b1 0x124c43748a7950e 0x28a2543c86b10d2) (w 0x114e2d784530e36 0xa841d784750075 0x21fc19d82df08e6 0x35a38dca1b0c2e)) (q (w 0x21fa06bc3450556 0x16fc1de80d715de 0x1d5435c871f1372 0x20143bf857b0e36) (w 0x23442d98503114a 0x28a655089f68e37 0x1641a48313134d 0xe9c36c86dd00e6)))) (q (q (q (w 0x71c4dc85bf071a 0x1c4c34f871f0a9a 0x16742cd826b057e 0x2c6a0e3c5b31452) (w 0x142c2e087c302f2 0x1b4439987550bda 0x9ac514859d038e 0x1c6c4278405057e)) (q (w 0x140c2d98a5107ae 0x232c45288d511a2 0x23343bf88050f8a 0x71e31a8621118e) (w 0x1b6648e80ad0926 0x22e236ec5ff11b9 0x27c400f425184a2 0x7ec51786650cbe))) (q (q (w 0xafc0d5826b13ce 0x1ab44b8825110a2 0x20243c187130d3e 0x11d43a7401f91be) (w 0x185a2c0cac70b02 0x11cc2c0833b0a6a 0x9ac51485ed0b2e 0x9444a08851057e)) (q (w 0x7c36887330eaa 0x16cc46c81c7123a 0x237c46d862111c6 0x236425386350db2) (w 0x71c45381c70db2 0xef42a9401f950e 0xd04133837c838f 0x11cc01e86ae84a3)))))) (q (q (q (q (q (w 0x2cbc1b743bd88ea 0x25944c6847307be 0xa2c3b18ae70a6b 0x160619282e9036e) (w 0x6e411e8b330cdd 0x14d22c0c3bd0b02 0x1604014828905d6 0x7c1dec3bd064a)) (q (w 0x2ccc22e4535923a 0xc2408f892d172a 0x541928ae3115a 0x7c29a845d843a) (w 0x14d631a8621123a 0x2cec249815b1689 0x11720adc6210a6a 0x247431a83bd0c6a))) (q (q (w 0x56c47186dd003e 0xa8a00fc6390c42 0x27520adc03b007a 0x8f40df43bd81d2) (w 0x14d611d81be88bb 0xa5a00fc46d003d 0x24fc43945818556 0x184421482688cbf)) (q (w 0x22244f188468d5f 0x1b66430888710f6 0x23122ecc5d911a1 0x107c230471b894e) (w 0x20d2230c3eb07d2 0x20ca25ac4a7096a 0x12d625a88b70956 0x16f442681a910f9)))) (q (q (q (w 0x26a418441a9917e 0x221451388548b7b 0x82a3a7c8971156 0x2064338483383ae) (w 0xfb2338c7930fb2 0x18dc00f47938bf6 0x1f664a58842803f 0x17fc46788c110e1)) (q (w 0x85c239807c906b 0x1f6443b484788ea 0xc2a3ecc8e3111a 0x167c5ca484d908e) (w 0xc14181811f024a 0xc0a430c32510a3 0xbcc40b424f849e 0x111c2b348178af6))) (q (q (w 0x8cc3b144478aca 0x159c40985628467 0x21ee2d4861090e7 0xfec30882f709a1) (w 0x229217bcac70b4e 0x205c59a487d92d2 0x7542b285dd04aa 0x11d417b84731382)) (q (w 0x8cc00f895d0ae6 0x10642ff8a6e84ab 0x258a056c5d9015a 0x23e22ecca6f0b62) (w 0x23522ecc5d911ea 0x10642ec88d10b62 0x67c09340ad815a 0x117220cc56b0fee))))) (q (q (q (q (w 0x2df426786af15c6 0x10642ee884d108e 0x11cc1e983b11382 0xbdc23a825508c6) (w 0x49c2b4445d803e 0x49e2b281df033e 0xc0c1938ae3037d 0x49c2ee884716fa)) (q (w 0x11742b884731382 0x95400f847505ee 0x64408380ac84ab 0x956119825485ef) (w 0x173423987c700fd 0x278c42f445d88ea 0x11fa231c877120e 0x1b54518829f0886))) (q (q (w 0x12bc421447f83c2 0x1e4441a88d5118a 0x644066810710fa 0x15ac1c3830d0652) (w 0x11fc07b895f0092 0x11d400f845d00fe 0xbda267c2550106 0x110c268811f1416)) (q (w 0x3dc4af8049099e 0x7c22e807f08fe 0x218412a808308ea 0x95403f801f12be) (w 0x18341c342f788ea 0x43405644cf888e 0x133c2b980490bf6 0x20c1b581911416)))) (q (q (q (w 0xc944568850815b 0x10fc35784d1015a 0x1fc1d882f715fe 0x7c12a845d08ea) (w 0x1d4a056c23308e6 0x7f442c82f784d6 0x7f643888af1206 0x22d21d8c6d90bfe)) (q (w 0x1b1c1d8890b08c6 0xc3453f83b3084e 0x1fc23f838712be 0x7041e5847508e6) (w 0x10f42e685ad088e 0x20c05685710f16 0x8cc12a801f010a 0x159a056c63908da))) (q (q (w 0x2b2119c03d007e 0x11cc11940ad8c6a 0xdbc2fd82a28467 0xec01e807b0c72) (w 0x11d4119847307be 0xc2408f892c807b 0x29c4263821d0c22 0x17fc0fe88868467)) (q (w 0x223417b885e83fb 0x7f448588b510ee 0x67c184830d064a 0x1bf419d81c103aa) (w 0x7c056803d0466 0x95613085dc83fb 0x1fac1a8812303f9 0xf411982550aca)))))))))) (q (q (q (w 0x1f620fec0ad003e 0x41c43e8791106a 0xc341948325019a 0x5940cf83091676) (w 0x15ac1a8812302da 0x15c402483d30fee 0x8cc12a81fd0ae6 0xf400c86fd08da)) (q (w 0x2b419d801f08ea 0x1fac4ad8564807b 0x2d4401e40cd90e6 0x8ce108830883fb) (w 0xbde221843f0da9 0x784223857112b9 0xf4042808306de 0x2b40fe801f08da))) (q (w 0x163a01ec6350c72 0xf2056c2150b4a 0x784579403d8c6e 0x2140418b51099a) (w 0x17601e801f00ba 0x9842b883d30f5d 0x4410b830b019a 0x3fb))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696116740),(4,13691756725),(5,15975263202939601338387),(6,96725429056287803458363437),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,136355080093915),(15,136904634491092),(17,25692219556204164505796614),(19,106663500726409),(20,102816485245076),(21,12080996517),(22,1333096279584350225),(23,1008905282779029556),(28,8523323606392395554974),(29,106663500767378),(30,9372067507812156735675),(31,109414427410578),(33,12396644407632502292552),(35,11275534473),(36,13423149193),(44,15089778950057228369924),(45,130307900055741),(46,76775977010482540470337723),(47,990909029701714068),(51,13691617436),(57,14351918195407746891782),(58,959372836119945369),(59,1616823056242884630),(60,206716306726967),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,131954281685163),(68,94569275646117),(73,6641602579141110317219),(74,1148550411634417830),(75,2555858464789129534723152861593606),(76,195720317820963),(80,1878015339741216787),(81,106663500767381),(83,954864288220348568),(84,106663500800151),(86,1085498367852109997),(92,10182981046451145187346),(100,810737553594581141),(101,954848893111279762),(102,1044962120968954014),(104,1148547113099509926),(107,421971238565700394553513316454088336080900),(108,1144042955796766823),(109,10256632915856673923090),(110,10256777031044749778965),(117,968380583385489559),(118,8486470648993630453907),(120,819742003801809042),(121,963857191877664914),(122,954869236425367636),(123,963870386419851410),(135,14295179350),(144,3481959),(147,589329584920760822978772951203),(153,11806208975238511067165),(155,129660688624812113319378964),(164,121508182917277),(173,873799495061880978),(175,129660762420795607546544150),(176,119857573224594),(190,14462679717496471388184),(198,864779649745649816),(199,123156108107928),(200,1008911880453079196),(201,1008911880453062808),(204,1342130966160039973),(211,117661972889721),(212,5152311464786523990869415664615489),(215,10773132750418941878306),(216,71335294173751263377039523),(220,94569275629730),(221,98967322140834),(222,206716306726953),(223,98967590600869),(225,1441187619047669777),(227,1612349146651091011),(231,10846928735012546469922),(232,58639912743720936706351157),(242,819750800968704162),(243,1035923583082487970),(244,1035927981128999074),(245,1035927981531660455),(246,1035927981531652258),(250,188421),(254,5050891984292548062992041134768282),(255,8560226109437798326425),(257,8597038522894575280291),(262,574473698252265855907775398024),(263,544968544019193876),(268,1058459173606678686),(271,76775645045663053291045066),(273,117661167190137),(276,11806407135271785529389),(277,10920747242002669969446),(278,139652338770006),(281,846779545894019226),(284,126456052408487),(287,1071985916615409820),(290,1914091971288031279),(291,1144031966519296126),(292,11806208974138999431207),(293,1333096278779002897),(294,911217564834510601242796285999),(295,855787295844212911),(296,96718234826095758131191840),(297,1080969476504428716),(298,9372026984762365821119),(308,13691756731),(313,1080961229026328744),(314,5172608730274814856774245351186568),(315,1080969475564880040),(328,6936804533563641110676),(338,74961665921332865108639900),(365,968380035307593881),(379,1040445327000658083),(382,918837140468826260),(383,846776247090618516),(384,1144031961552789577),(387,7527140881267734954138),(395,188185324230183448801647394820),(397,112163139592379),(398,959370086870974621),(400,112162871140533),(401,918837140670292132),(405,112163139592373),(406,106115020071065),(408,13691789501),(409,139653681676340),(410,628928552723350185825186381882),(412,8855500134100294574284),(421,11437553315291949621286),(425,65893504672012992762839186),(436,1144019871287689398),(437,131957302050973),(438,869298094457921700),(450,7416419872882147139734),(453,2941239),(456,864791195288543289),(457,13624737989),(459,119860459299015),(465,7859218298442515480729),(467,11953868503918762827842),(471,855785096552456355),(473,116561924366530),(474,123159531028601),(478,7932928714643200041113),(480,12027664488512367419458),(490,1035945575865442498),(492,732884986698327732906499579940),(493,1144037464077221973),(496,1008922877246775354),(505,1008922877649428544),(507,129207381754012),(508,123159530381337),(514,954862088324022309),(519,23891517517),(520,927837192025522216),(521,8633941017688204460089),(522,126941195970631135958483012),(524,39549218653499694947247361649548746898),(537,122608164495519),(538,124825649582289029129912390),(539,131956429430987),(547,127558852665510),(552,873804442729988242),(553,34156139382774986936344649),(554,106115154305177),(560,72544109475047531433476232),(581,14966522007),(583,9408879931715770310831),(602,116561655562337),(611,129207449116835),(612,1144019870682701883),(620,237712598388855283939478208516),(623,1058450378587398298),(625,83571004678161),(630,123709890928812),(631,15101305004),(642,14093884491595690663998),(645,14093884489945752018975),(647,123159530635385),(649,9150395774467387613225),(656,64079857652126527008161928),(657,1035945570160394325),(658,1117005968963780728),(666,103915929796773),(669,1144037462735388731),(672,881445952104505549421138804742),(684,13208440776058034765862),(687,1144024264971395159),(702,10625756950164750401559),(704,11437274093764252966934),(709,58337681405931763935813792),(712,860288694569083016),(719,11476992165),(734,103366643802266),(735,1612358492499927119),(736,14093884486097931083823),(737,959370086870974617),(739,6247710084803767866956607194988583),(746,77077544364569200577241246),(747,62266837916149347347841170),(749,112161730027669),(760,7121258459103539544200),(761,911196413097157770067122667600),(803,14351864145614343290884),(804,14315015698961427202052),(805,14499438098204019703812),(806,136902688047273),(807,14794631044877875544068),(808,1071986469458370723),(809,66527701696548),(810,11437553330685716389913),(811,19932323896),(812,3514709),(813,3547457),(814,544992184458739750),(815,1080992565509857332),(816,3252489),(817,11363739320698083385380),(818,14499483139698522718212),(819,14610163604140780027908),(820,1035932928931324066),(821,14942204997467551956996),(822,99517413482644),(823,129205368479917),(824,579387977797812130688010534940),(825,14610172612439680614406),(826,1947346557762028715567063146561542),(827,3514711),(828,3383643),(829,2367765),(830,14647093112288856678418),(832,3252503),(833,3186971),(836,3416379),(837,3416411),(838,3186983),(839,981896879892824219),(840,1541591888941272553707278082113540),(842,3186987),(843,3252519),(844,3350823),(845,2548009),(847,3449129),(848,8301904120816382165128),(849,3547433),(850,3318087),(853,1058450378654703779),(854,3449141),(857,3547445),(858,8302034753246612496544),(860,3449143),(861,1085496718383702182),(863,3547447),(864,106115422937242),(865,1148539963388158127),(866,117269973957713831009583108),(867,129757137559733),(869,102266259726501),(870,24025817095),(874,1071983718196240547),(875,544968543952085028),(877,3252549),(878,128657222787158),(879,3187015),(880,14462634706242028232770),(881,3252551),(882,999917327796682898),(884,64080595535415668374732946),(885,927837191354384408),(889,3416405),(890,8154442768665032343698),(892,918840439003775129),(893,927851486079336520),(894,927846539149631651),(895,1144030862041358423),(896,3187039),(897,1144027566728003710),(898,12949956637506920382468),(900,3514721),(901,954852741670437013),(902,2892097),(904,127558851878951),(905,3449189),(906,2924853),(909,1144024264971395157),(911,3449191),(912,544997684500004920),(915,8855365003568129228912),(916,732940295017623062850151153688),(917,130305551278274),(918,1062978718233223331),(919,11437553318590417379366),(922,3481969),(923,959366237774971033),(925,873798394140835894),(928,3449209),(929,7416419872882147139732),(933,810731503931039785),(934,954869784503271508),(935,767590531287221683573232558176),(936,968374537346662553),(940,1148520721666203814),(941,93393688966275664114425881),(942,130857655943341),(943,1116998264529788969),(944,1387144423317872681),(945,14832853164),(946,136904701452472),(947,121510263562434),(948,959367887847751827),(949,14832804012),(950,7822239241349198676025),(951,869299193969451174),(952,9371765743541136859193),(953,70126220762173494508462216),(954,136354475983000),(955,14228742341),(956,8265105222005637136505),(957,11363487116369903132708),(958,7859249836836194402440),(960,11363464596172608692259),(962,1148548761762881719),(964,8043600154838470156311),(965,8781695141206379839646),(966,1148536114761744543),(967,569483248557709473859642834972),(969,9187415407943923212424),(970,1013432526134689918),(971,16712007737),(972,76775054691294352141205650),(974,1058450378587496602),(976,1878031834496180244),(977,1148540514955804839),(978,108208232837426736717086790),(979,1080981572541161584),(981,1035950524204638402),(985,131403384914083),(987,13872915412714007478337),(989,819747501359702073),(991,959372835851509917),(993,2292152470062705267505270049783812),(995,1071985916682657955),(997,1044957722989633672),(999,14631256191),(1001,819754099503210553),(1003,1693453527530406009),(1005,864790095776915513),(1007,8560329699376322068646),(1009,139652607492155),(1011,17047437371),(1013,113262516822174),(1015,9150409311109021220904),(1017,927840490963058740),(1019,71939609590682877617750162),(1021,927847088032825408),(1023,1035941175671111782),(1025,102266125508775),(1027,66527701671977),(1029,4464621033075992174633),(1031,981897980142665818),(1033,131405465313438),(1037,70125113998057619821199513),(1039,8560329686730864517286),(1041,8560244123836442230920),(1043,574473699359205628662618013832),(1046,819738703185780789),(1049,70124486763723117825433736),(1051,120409006194746),(1053,1144046262788341919),(1067,139653682085990),(1084,139654084378736),(1085,129207381754029),(1088,579425459516257064573312426070),(1095,524948843125923952685883793544),(1097,13577312605488443564073),(1110,1121499673456353443),(1118,963886881375723584),(1150,1080992568865448047),(1159,136354475983060),(1160,123159665344633),(1161,1116998272918429749),(1162,864791196093849657),(1163,136354475983048),(1164,6715371514092491055158),(1165,756688308402659385),(1167,66527701794872),(1168,1044962120431902883),(1169,1053965466228047957),(1170,15033172059),(1171,14462598659850004201478),(1172,2089281327771555914135819929124868),(1173,869299194237984922),(1174,15906726044),(1175,34156213174254881401921609),(1176,17114595547),(1177,11806208973589176557600),(1178,130307900022971),(1179,1603411770881630247),(1180,3383607),(1181,3088695),(1182,1697891148137685030),(1185,7822248249101095469207),(1186,1724175665335251888982071854546948),(1187,1008919577906888800),(1188,23892369444),(1190,8043627195683929669788),(1191,120960574849045),(1192,628944270382426771672642936928),(1193,113261375897751),(1194,38387564200831634094071849),(1195,116561655562361),(1196,136902687924377),(1200,1071985917487964323),(1202,116558635663509),(1203,1121523315238314150),(1205,1040449724912836774),(1206,105563922063512),(1207,3088681),(1208,195720653479981),(1209,3088743),(1210,3383679),(1211,3137913),(1212,70126220762172394527023240),(1213,29231292870764793461572785248373097691872525074436),(1214,1062978720179380399),(1215,544966344794472468),(1216,127558852329583),(1217,96717644530285399425548319),(1218,1396207697866981431),(1219,3481897),(1220,6715425557287482589209),(1221,207265324654630),(1222,104466155479194),(1223,1703910586891928834940339568640004),(1224,106115221594260),(1225,136902688022697),(1226,21542936632),(1227,927841590474686518),(1228,3088705),(1229,1040432681274597526),(1230,20871847992),(1231,1148531167496429731),(1232,1040453574143320214),(1233,3416421),(1234,3416373),(1235,19647332235249631598346276),(1237,139650057068596),(1238,1071984270166909129),(1239,136904768413877),(1240,1148521271623344282),(1241,1071984270166646953),(1242,1387139475112747028),(1243,1612358493171146790),(1244,1612358493171146822),(1245,11437373174605591011353),(1246,195720318197837),(1247,1612345296145539113),(1249,58337681405931764070031520),(1250,1612349146651091017),(1251,1612380483202375750),(1252,130857387474983),(1253,120958829895789),(1254,11437274092115052650518),(1255,999917328669417622),(1256,1013428127551529110),(1257,1062978718233215141),(1259,1080994217730908366),(1260,70124486727690471777525896),(1261,1121499673590669476),(1262,13577312605488510672937),(1263,1148544913472151727),(1264,89464679908407982143356936),(1266,1612349146650828835),(1267,13134590733973505613865),(1268,8302003213204337139848),(1269,13135468935899433574436),(1270,1144037460855996501),(1271,1612349146650828841),(1273,981868288160776277),(1274,15033426016),(1275,195720317935657),(1276,1396220891603853350),(1277,1387141674337476649),(1278,9187446923243293974664),(1279,981902373021237333),(1280,122060220317767),(1281,8301940162808614428822),(1282,206716306726965),(1283,1603343596931948585),(1284,23892369573),(1286,1071984270166532259),(1287,58337681405927365620793497),(1288,139654621511800),(1289,188573156950054),(1290,68010305569566946797797503),(1291,195720653414436),(1292,13577312604387119996969),(1293,14093884489946221781047),(1294,8597191662327154942121),(1295,136355146301531),(1296,1148520721598955670),(1297,128657491050555),(1298,11437274092115052650534),(1300,4169459615995359830057),(1301,18776927656597554358921924727409786884),(1302,9371950397727291424942),(1304,1040435979809480854),(1305,1040435979876753577),(1306,96718234826099056934559785),(1307,1053958868621434964),(1308,1071983719337287846),(1309,9150512907099087233144),(1310,123159530381329),(1311,1058450378654703791),(1312,1144024264971591765),(1313,1067481766225600674),(1314,1657454962584436784),(1315,128657088569428),(1316,102264782970904),(1317,8560329699926614810820),(1318,7637875394953573073032),(1319,96717644530288698296016921),(1321,13577312605486631624745),(1322,968378385838825625),(1323,96718530190178667869995049),(1324,202317723713553),(1325,17047568570),(1326,1076460377775333538),(1327,1693459025088544889),(1328,1612349146650828847),(1329,1085496718383702214),(1330,1603340845535633449),(1331,828761848581218365),(1332,11363577191111296720925),(1333,101167217778845),(1334,9371810782839703584831),(1335,1143997876692328533),(1337,1085498367583903945),(1338,139650056806452),(1339,1058448727910678691),(1340,130857655681180),(1341,8855473099851636269140),(1342,1144050659828088958),(1343,9187518994583979081924),(1344,544992183921860649),(1345,98966449619093),(1346,1333096279584350215),(1348,1053947873505157184),(1349,1121527164602867913),(1350,67706930276892741375017096),(1351,102265856712744),(1352,11437526295343385714710),(1353,11437274093764252966950),(1354,8043739782374401204373),(1355,55617229322867031479206024),(1356,129757137698997),(1357,1148521271623344298),(1358,1008923976691802293),(1359,1080980469003001968),(1361,968378385771602073),(1362,8744810636617775857818),(1363,24764162104),(1364,4464621033075992297528),(1365,70126184003807081819349128),(1366,8892375602350102462600),(1367,139653681234011),(1368,1071984270166581417),(1369,959370087072440473),(1370,7010587002960048496790),(1371,75264229494198190269325506),(1372,1040437629345521833),(1373,67706930276891641863372936),(1374,106115154485396),(1375,89464679908407982143356964),(1376,195727835234372),(1377,981888633220063378),(1378,11437553318590484504614),(1380,139654621249656),(1381,14093884491595019575358),(1382,1080995314088116392),(1383,106115624296618),(1384,544996034964029478),(1385,544996034964021289),(1386,8670960609927751868569),(1387,7859141737248313286809),(1388,9187325324954648723604),(1389,136904701313193),(1390,9372022455321329320094),(1391,136901614280841),(1392,8486331036854419472534),(1393,104466155479210),(1394,7859141737248850108564),(1395,8670960609377996054681),(1396,64684320570944889677881480),(1397,14631256171),(1398,864791194214801465),(1400,970579147049783329211019296774),(1402,136904768413849),(1403,68010010358604226440372377),(1404,1040432681274646678),(1405,1612349146651041871),(1406,1148549312122437783),(1408,963883581633183830),(1409,864795043109781656),(1410,7600954881358488158366),(1411,8523364145386782736542),(1412,1040435979809628329),(1413,1076489519061254295),(1414,139652406460542),(1415,927847638929694901),(1416,131406606360739),(1417,1071983719337189542),(1418,1441187618913452049),(1420,855784546259771542),(1422,1148547113099706558),(1423,14430150777),(1424,10920765254751643549704),(1425,117659959255191),(1426,9371810785588482990238),(1427,102815747006615),(1432,129757137699003),(1434,123159665344664),(1436,107602220121856116385284149),(1437,139653681938516),(1438,64080005230591513344573586),(1439,131957099847792),(1440,76775940211583180506628283),(1442,1144037465017450622),(1443,1144031967324389473),(1444,1693459025222631545),(1445,136353804877976),(1446,1144031966519083129),(1447,1040435979876753583),(1449,1008923978503766074),(1452,824258248618221716),(1453,9371810779537410564153),(1454,824258248953856148),(1455,64080005239605309669081234),(1456,1144037464882741374),(1457,9371954898027645567102),(1458,1144037464882528377),(1460,1062978718233223341),(1464,1117015867118518392),(1467,1062978718233108643),(1468,7084387493899240202298),(1469,846777897163530409),(1471,229255422705700),(1474,55617081735402543207702664),(1478,4685981958109330333737),(1479,8670897547437199876254),(1481,927842140230459543),(1482,75263454537274165730443410),(1485,13873068564792917426282),(1487,959372836052836505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2156026,get4 s2156026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2156026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11cc23686370f31 0x106210bc475007a 0x137c2ee8127156e 0x13340fe808102e2) (w 0x11d410b801908da 0x18d401e801f00ba 0x157c47c403d8c72 0x49e310803c80bb)) (q (w 0x1d920feca6b0321 0x173c558421785d6 0x34c03b89be870f 0x216c1dc81c90572) (w 0x20fc48184531112 0x127c4a34077925e 0x5e41bd40d39602 0xec60c18a0e8573))) (q (q (w 0xf4e3128621122d 0xf7e45182c310cd 0xf9a20cc2d50541 0xe121f3c57f008e) (w 0x2624415438585da 0x245443a4453905a 0xb43f6445d9226 0x11410344638fe2)) (q (w 0x41e0228106840f 0x187a23fcb7f0e7d 0x281c42a44cd82da 0x1ca2267c8f310de) (w 0xadc48c455f84d6 0x15ce49188ce8ad3 0x10622d2c4970f91 0x1a94349441981ca)))) (q (q (q (w 0x7341a082948bb3 0xa561188220839b 0x7921a0c13312f5 0x16dc5304693833e) (w 0x1abe3a788f08d4b 0x2e5236cc2b70cb9 0x25cc03c47298292 0x1894498474f8aa6)) (q (w 0x212c16788308ea7 0x1e662268a188f23 0x2102393c0130e4d 0x25dc50d42b5856a) (w 0x12a443f47af80f2 0x216240bc8850fb3 0x54414b482d900e 0x186c0b9415182a6))) (q (q (w 0x8f403348358c32 0xc8e1458323018e 0x43241fc49f1085 0x211e06382eb15ae) (w 0x212e1ea801701ed 0x3dc0d981d30411 0x204425484d8076 0x19a425c1ed010a)) (q (w 0x61c20f832b0522 0x1143a183eb07d2 0x1fac1c4429185da 0x214040826d0416) (w 0xe2414e81ec8fd7 0x82a14ec7eb0416 0x19a3f5c1d904da 0x107c428c32b0b16))))) (q (q (q (q (w 0xf1c06083eb07d2 0x5b40c1807b0e86 0xbb4022897901be 0x26b407b40df8aea) (w 0xfac05d843d1366 0x37c4a983cb0522 0xbb402285750fd6 0x19c137829c81bf)) (q (w 0xa7605183a90656 0x4442683c91045 0x107e00c81b313b2 0x254c07b826d1065) (w 0xa741f483c3078a 0x30407e841f0146 0xbb402280c50176 0x123442540f781be))) (q (q (w 0x206c10581b303ae 0x37c176804504da 0x6dc15241d78522 0xfb400a80e1041a) (w 0xf241e18439109a 0x61c4c981d712a6 0x3dc3a182910316 0x3de06f82ed008a)) (q (w 0x19c21084230c21 0x2aac10681b7050e 0x37c07280450106 0x60c3a180c101ce) (w 0x209a0ebc2ed01ee 0x60c1d181d70032 0x11407b808301ce 0xcbc59e40df81be)))) (q (q (q (w 0x1d9c2a240f78366 0x243c0ebc45b07ca 0x21440b7857b0032 0x116c487420d82da) (w 0x83405183a907ca 0x8360b688510af6 0x9b60b78545121d 0xf7413684ef121d)) (q (w 0x3044288065041a 0x1140b681830e86 0x83606f857b05da 0x2ba4136c18b121d) (w 0x15ec1768045041a 0x314572420d81be 0x836176820d050f 0x1d0a143c2ed050d))) (q (q (w 0x37c2bd82ed04da 0xf0c526426d850e 0x19c1c483a9161e 0x2d7c05181b70402) (w 0x30407e832f01ee 0x834070828704da 0x37e02282ed01be 0xbb406081870e85)) (q (w 0x17c41d48066830f 0x21421d81ed07ca 0x3dc237803a83db 0x37c23280e3030e) (w 0x275c21086108077 0xfa41f2857908ae 0x287440d40df8752 0x37c03381b704de)))))) (q (q (q (q (q (w 0x114419786a10922 0x2ec062818701ee 0x114176803b0212 0x3dc1cc845081c7) (w 0x42405d80c5030e 0x38c01d804505da 0x14ac3a9852e81c7 0x14b2100c3c50786)) (q (w 0x15ec0f6801d0c4e 0x9bc40d86e90aea 0x80406f8067036e 0xcbc07b845101c6) (w 0x2ec06281870d42 0x60c02282ed0212 0x2c1200ec03b070a 0x1fac1f58591078e))) (q (q (w 0x120201dc04505da 0x249447240df875a 0x8940f8869081c7 0x3de2a585eb0132) (w 0x1b120c3c38d0781 0x2dec03341ed8b36 0x1f3c3f188a083e3 0x17fc30088e88403)) (q (w 0x22744dc8898841b 0xd1445442258c06 0x1e2446b426d9106 0x29b42648b78850f) (w 0xc0c0b48adc8523 0x180c44a429d8612 0xbb63008838854b 0x1d4c41243859086)))) (q (q (q (w 0x29742b3438d901a 0x29540b281fc8747 0x208a0fec2eb13fa 0x1ad21d4c3cd072a) (w 0x21c10243c389d2 0x28043a743c78056 0xa5c30b80cf09f2 0x85453c43dd868a)) (q (w 0x28543ca43eb80c2 0x18043ca441f8dca 0x10ee22d877c8873 0x3c00986250ef1) (w 0x1c0a228c5250022 0x203c22884578c02 0x2c0424b874d08ce 0x4400780130a4a))) (q (q (w 0x12a421c894688a3 0x1194236874d101e 0x3c29284510dca 0x1baa228c0130022) (w 0x14b4255862d151a 0x1b940138953128e 0x3c008845108da 0x203c37284390026)) (q (w 0x4c007801108da 0x3c008841e8873 0x17ec230441f8026 0x107c4a384a70df6) (w 0xfc01385e10872 0x4c007801108a2 0x1b94314852c883f 0x3c008845108da))))) (q (q (q (q (w 0x107c39386410026 0x15dc556441f88a2 0x125441186fa8873 0x107c5808027007e) (w 0x44009800f0e9a 0x268c4d289ea891b 0x7240f9869d0993 0x12342b887ff0356)) (q (w 0x265c3f9841104d6 0xb8417582f30ff6 0x126437582a905e2 0x125437d84390036) (w 0x107c5808493128e 0x9c01f84510e9a 0x6e008800f0026 0x7c3158457101d))) (q (q (w 0x1bac00d888f042e 0x125424c89470df6 0x1d3420f8b010926 0x44009800f004e) (w 0x1b441be401b88a2 0x1c0c56283450d72 0x5d40a081910c56 0x9c4a9810b0212)) (q (w 0x11440098011001e 0x1194069414186e2 0x34e00d84510c56 0x1bac0698b8d0e05) (w 0xacc13581c90282 0x1ffc2fe857b0822 0x1cea069c4510eca 0x4400780d302b6)))) (q (q (q (w 0x18e43fd40d38026 0x1182069c45101a6 0x9c06985fb0c6e 0x44009800f007e) (w 0x1142007c5e108a2 0x2c0424d89470c6e 0x3c37d801b08ca 0x1c9c31a8450801f)) (q (w 0xe642b3400f801e 0x180445440118fbe 0x22d423381270027 0x2b8a00dc6390c42) (w 0x4a404081690442 0x2fc06385a7154a 0x22b45bd828b0646 0x2b8a013c32505d2))) (q (q (w 0x167c063803f86a6 0xc94144828b0ed2 0x22d400d801281a7 0x2322009c6390c42) (w 0x2d1a00dc60113fe 0x23e417583251566 0x2c320a0c6370c42 0xc9401f415b915a)) (q (w 0x5040ad859e807f 0xa2c06080bb007e 0xbac1448ab3024e 0x1b920a0c621064a) (w 0x11bc03f807b0a5a 0xa2c05d8ab3024e 0x1ec007415b85d6 0x50203dc07f00fa))))))) (q (q (q (q (q (q (w 0x188431b815b0036 0x2ec01f8289033a 0xa2c0608ab3024e 0x5044fa832505d6) (w 0x51c56c401b8c6e 0x138401e407d80c2 0x1f40658ad880ff 0x1f6394819d0462)) (q (w 0x1dac118847d051d 0xc9403f86f500fa 0xfa03ec6210036 0x1b1c030823508ce) (w 0x1cac240407f80fa 0x119c2b28aab152a 0x2144eb846908ca 0x17ec14e836f164a))) (q (q (w 0xc240b482d715be 0xa2c2338a948283 0x2b8c18481690282 0x188431c8637064a) (w 0x50603e86c70c6a 0x290c56c80c71259 0x56e1928257033e 0x24b42d380c700bd)) (q (w 0x6a403b89508323 0x91c42b88fd1102 0x34c2fd89af0fbe 0x1194233802708d2) (w 0x18e431b801b0322 0x1b1c2cb86350c42 0x1e4c06940138026 0x108c2338027008e)))) (q (q (q (w 0x2b62013c01b084e 0x19c2d580c7043a 0x5040ad8013004e 0x1f43638635064a) (w 0x214201401380fe 0x18c1b5836f0b2a 0xa7401f801902d2 0x167c0dc8ae30612)) (q (w 0x23aa013c325047a 0x1de30b86010b66 0x87403d846f1669 0x1fe4b2836b0612) (w 0xb5c013828f172a 0x18dc00d832505d2 0x1b1c31a86210c72 0x9e009812700fa))) (q (q (w 0x235a069c49f05d9 0x1fc0654141845a 0x1b1c00980270516 0x18dc00d832500fa) (w 0x180447240138c6a 0x119c01e402781a6 0x20fc47c403d8c42 0x188401e801b004e)) (q (w 0xf431081410c6e 0x6c23880128037 0x6e042836e8027 0x9e3b5847d0cd9) (w 0x1f6454876110a5 0x1ed203fc367001d 0x32e01980350532 0x34e2948527001d))))) (q (q (q (q (w 0x263a0a0c8030b29 0xc4da827b026a 0x66c0f24003834a 0x6462e48a7282b7) (w 0x16320d4c2d514a9 0x17142d185f5082e 0x1efc19581f083cb 0x1bfc471422d85c6)) (q (w 0x11d4239807a848f 0xbb61a8800e85af 0xc0a178c5cf001d 0x1824448435386a2) (w 0x234c25788c286cf 0xf341ccc9571082 0x50406844119696 0x143c5b841418b96))) (q (q (w 0xe142588b3a882f 0x11b428c8a10870b 0x18440b18b02883f 0xecc3b3842703ae) (w 0x10e62368a108847 0x208c2b381d5008d 0x157426680f088a3 0x34450f445783c2)) (q (w 0x268421c845108ae 0x1ec23688ed083e 0x105a20fc47108de 0x17a443c44398c4a) (w 0x1d144e987350b2e 0x1eec17a85f91286 0x100c1f2844d0c7e 0x17740eb84df0766)))) (q (q (q (w 0x3bc0b1816d02ce 0xe645a580830102 0x16b4023807b082e 0x17cc2cc8aa888af) (w 0x11d62fc87450e6a 0x2d3a211c42307c9 0x11d400782550552 0x11c211844d087a)) (q (w 0x75a211cb0b0b5a 0xa7c1f283b30706 0x108c2eb82d108b2 0x11b42b5845701e2) (w 0x2a7c21c8575008e 0x11c403d84510ada 0xe6420b841f08de 0x3c62458b4b0822))) (q (q (w 0x66c053863f05e9 0x11442ba80f103c2 0x105c237847100f6 0x29e5a584110732) (w 0x3c3fb85cf0709 0x29c24889d10a36 0x11c4237846d0872 0x10441cc8417083e)) (q (w 0x128c46140a79696 0x3c611188e11082 0x77c10c85cf04c5 0x87418441d7801e) (w 0x2f605e807a83bf 0x23a2168c64d1175 0x174c06943858bfe 0xd8c1b0800e8733)))))) (q (q (q (q (q (w 0xe5e20d839686c3 0xdba208c4a71175 0x5a6184830302d2 0x3de4b8859d01ed) (w 0x107e31b895913d9 0x210c47c849f11c5 0x119431b82f30847 0x15ec2fe841f11aa)) (q (w 0x176471805d083f 0x3a21cc35b0f39 0x11bc03d443d82e2 0x1074201445188e2) (w 0x11b420ec58f0b2a 0x173451c445788de 0x163c221859288eb 0x6e041801a88fb))) (q (q (w 0x122e2da8afb0bd1 0x58e0b28163054d 0x3a246c2bf0f41 0x147c007416f82de) (w 0xb5414544a38a3a 0x1f1c22844af8182 0xe8e1d18562899b 0xd641a68a8f10bd)) (q (w 0x93e12782728a1f 0xe24127822f0605 0x93e31f87da845f 0x8bc0b080e10541) (w 0x14ec424831f0d82 0x742070c50f0c4e 0x21620b0c6ab08e6 0x1d4c42f81d18bfe)))) (q (q (q (w 0xc7c360812502c2 0x3843a9853b1092 0x1f6c3e982a90a1e 0x93c42282c71052) (w 0xfa070c7db0c7a 0xa418480a50276 0xecc1f140a5864a 0x2bac511889a824b)) (q (w 0x83455788ee82c3 0x5863a98160845f 0x93e454833f1129 0x1b520b0c16114b5) (w 0x3a139c99f07a2 0x115a1d9c5d10ba6 0x1aaa10cc4510432 0x86458884df1586))) (q (q (w 0xf46236847108a2 0x269a238c21d02d1 0x9740f54473868a 0x1476310822e8a1f) (w 0x14743a9803d14b5 0xf3e1e78562807b 0x33228ec0c51575 0x266c22840cd82e2)) (q (w 0xa2a28fc2e101d2 0x30c2404525866e 0x14be0628b588a57 0x2ddc109847d0805) (w 0x11a4279876b0b52 0x3b40fe85208adb 0x3b607482e10092 0x5020fec0c11579))))) (q (q (q (q (w 0x8c401f41418eba 0x51c3b584e1017e 0x3c2e6878a807f 0x51e2e68460817f) (w 0x98a05fc387017d 0x4e40ef42318436 0x149c10c41398286 0x3ca0a1c4910a52)) (q (w 0x5409440f3802a 0x5600a812a84c7 0x1ea00bc0170251 0x2ac03d409b8136) (w 0x4a6235807a8157 0x1ea05dc0bb00f5 0x47403d41198232 0x476234812880f7))) (q (q (w 0x15b4094c4c705ad 0x5062e581408257 0x3b21c3c2ab08e5 0x15c07b40ed8a3e) (w 0x11860f0811c81ef 0xd0403981ed1431 0xd0613589830266 0x2682235c0b304fd)) (q (w 0xea2239c51b01ce 0x15c41e683e908ca 0x20ba1d4c993008e 0x119c3e743e9896e) (w 0xf762d983dc898f 0x20da290c2c3123d 0x1f3c2638891092e 0x227a294c6251142)))) (q (q (q (w 0x7a294c5290c6e 0x33c244456d88ce 0x3ce0b680f28aef 0x2d4c26386211141) (w 0x11b43e7416d8c6e 0x5b60b686211142 0xf345458047028d 0x1d92023c5710a3e)) (q (w 0x59c00b414785c2 0x59c13140178152 0xd5c0074017802e 0x248422840a986aa) (w 0x145c28d800e86ab 0x7d4382850c86af 0xb5455941f582ba 0x3c5938a308a37))) (q (q (w 0x1cb410e82f70dfa 0x2bc22bcc97d023a 0xef4228457b8b6e 0x11c62388450877b) (w 0x16522c8c5750ee5 0x1bf44e78b110882 0x3a452a8ae1043a 0x48411287a48b3b)) (q (w 0x36448042258e8a 0xbac423851c81b3 0x23ac2d888e885d7 0xd741ad800e8a3b) (w 0x9742b245a38606 0x16c6181829d02d2 0x100a2e4c7b30bbd 0x175e2c785930886)))))))) (q (q (q (q (q (q (q (w 0x24022eec7e702d9 0x18dc1ed45f1938a 0xf6c23288d487b7 0x18dc47c88c50602) (w 0x15b400985dc8603 0xc0410b842287b7 0xea2211c3db0c6e 0xc041ed8423042e)) (q (w 0xf6e31b8b448753 0x5ac3b084df02d9 0x1a7424889a5019a 0x7044098abf01ce) (w 0x159c1d185cd16c2 0xf6c1e68047135a 0xc042b881ab0c6e 0x217c31c88b5057e))) (q (q (w 0xf448583a910ee 0x10dc2b08a7e808f 0x1cb42c783ad0342 0x16c430682690a6a) (w 0x15c429d816d043a 0xf431b83a90c72 0x336023811d0602 0x8742bc89350b45)) (q (w 0xc3c3ad87608747 0x210c22383a302da 0x474066814703c2 0xea443b88f910be) (w 0x242c45a83010ae2 0x11c01e86390c6e 0x18e445a40478c6a 0x11e424640cd857e)))) (q (q (q (w 0x7240f9869d028f 0x21dc0d5888d066a 0x2d1219ac85f04d6 0x22d419a82e10b3a) (w 0x1f9c5b18a6f0c72 0x18d4485803d019a 0x217c1d488770602 0x18dc47c88d51202)) (q (w 0x472066c047003e 0x18442d481bf14ee 0xa0c1d6894e866b 0xa0e19a830d04d2) (w 0x1dac30782151299 0x2234141833589ea 0x1d840e081c902da 0x6ac35186b3157e))) (q (q (w 0xf44858467057e 0x3341808639116a 0xea443b80471202 0x18dc29d428390be) (w 0x11f42e443018752 0xca408e821d047e 0xcd619a86110a6a 0x27bc2d686510239)) (q (w 0xc040b68335111a 0x1c6439289f70b2e 0x21dc01e84670506 0x11c480885f0752) (w 0x175a023c635019a 0x2e4c15040cd8032 0x157c18a4283969e 0x19ac33386c90cc2))))) (q (q (q (q (w 0xc060d582c5142e 0x5ca18ac467045d 0x19a452a43a38866 0x107c38d43a98ea2) (w 0x119447c804711aa 0xf6c02e804687b7 0x43c40240478c6e 0xf6e25684a100bb)) (q (w 0x2ec00783fd0b19 0xff62ae81e103c6 0x107e2b58b0b0545 0x108e40280c50fd1) (w 0x114223cc4a5092e 0x20044088473171e 0x201405384ad0952 0x119423c88090bee))) (q (q (w 0x118c23c880908ea 0x22c0fc81c103de 0x14ee12581a3011e 0x11a440484971009) (w 0x2c522aec01908a2 0x43a2afc5f91332 0xb943f480a7094a 0xa34186855f0ffa)) (q (w 0x68c29d85f7051e 0x261c0f784630496 0x2022053c5f90e8a 0x126c29dc80508ca) (w 0x200431b8811094e 0x158605388210ae2 0x20122b6c9db0fe9 0x1ff22e4c8090926)))) (q (q (q (w 0x177615f85d78c72 0xacc2eb45f38ac2 0xbac28f85c88baf 0x18e43fe82c90fd2) (w 0x1fc42eb87f51022 0x7bc2b880490be6 0x156c53c42eb8ac2 0x11542cf83fd083e)) (q (w 0x2af41968289125a 0x1fa43fa87f1065e 0xb3c15d82c50ffa 0x158415481ef0596) (w 0x208431b82ea865b 0x195c01642eb865a 0xcb641082c5005b 0x261c0fc81c10d75))) (q (q (w 0x23c04585f90e8a 0x18f43fe82cb05d6 0x7e21fec6351042 0x261c20fca590e22) (w 0xb2c2fc87450e6a 0x2074175808f0116 0x106c2c9445587fa 0xa24094859f09ee)) (q (w 0xcbc49683f7018a 0x1fd43f881fd157a 0xb3c15d82c50fd2 0x7bc31f80a70552) (w 0xe5a053c4550ffa 0x18442b1858d0ec6 0xc342cb85ad07d6 0x2c542f78a590ff2)))))) (q (q (q (q (q (w 0x269436987330ec2 0x118c34e89870d3e 0x7bc04780910fe2 0x18e43fe83fd103a) (w 0x4a617580a71042 0xcfc29e870d0385 0x134c310804709fe 0x1fe404680910c22)) (q (w 0xcf42b641fd8026 0x196c125837d0346 0x17bc39987390d3e 0x23404881fd0b2e) (w 0x7f600987f9011e 0x1b4c34f8735083d 0xbac047808b0da2 0xc340fe838c872f))) (q (q (w 0xe5c1be8b15067e 0x4c31b87f91022 0x2074047808d0252 0x208431c87fd07fa) (w 0x29c4108797014e 0x25bc12540a785d6 0x7f616281298bf2 0xbae254849d0a75)) (q (w 0x13a406f433f9022 0x157c3fe432b8656 0xa3c1c6c30d065e 0x12b425c8422872f) (w 0x11b4302880c87fb 0x19c41cb84791012 0x1ac0258069014e 0xe5e026806d009e)))) (q (q (q (w 0xff44048af71001 0xff6175881108f2 0x1fd43fe87e9051a 0xaa415d82cb059e) (w 0x20821cbc397051b 0xe5e0538397007a 0xcb4053c0a70079 0x2092196c3970fe2)) (q (w 0xff455e43978bfe 0xb3c3fa87fd0fd2 0x68c09482bb0596 0x4a60538821065a) (w 0x68c09481fd0fe1 0x29e0538821065a 0x1fd2094c6011049 0x180c3fc41fd8392))) (q (q (w 0x118a1fec013065b 0x7bc1fe87f10bba 0x16cc52c87330d3e 0x29c3c78635103a) (w 0x134036804b009e 0x20921fec06900d6 0xff61fe841f8c42 0xb2211c4ab1009)) (q (w 0x11561fe88210596 0x118e14482d509c5 0x2084165855f061a 0x92c0d1881107fa) (w 0x1fc41fe88210596 0x261c3a281bc89a7 0x7f20dec3fd1042 0x11540de81f909a6))))) (q (q (q (q (w 0x1e3c047808b0596 0x1b4025804f014e 0x2084034806b009a 0x189c3fe41bd87fa) (w 0x20943128825037a 0x20743118824837b 0xff4016882083fb 0xdb6197836c805b)) (q (w 0x1fd412581a308c5 0xff441081f90392 0x29c3c7808f0116 0x134036804b009e) (w 0x1fc41c6806900d6 0x195c1fe8821005a 0x2042016c3fd1042 0x2962016c02d0c76))) (q (q (w 0x7e62d9808b954e 0x1e3c1fe8821103a 0x1b4025804f014e 0x6f4034806b009a) (w 0x66c146402d805a 0x29c0f787510752 0x1fd416287f10552 0xb416787e90576)) (q (w 0x146a053c3fd1042 0x201440088110656 0x125c250849d08f2 0x1ff43f480a71012) (w 0xb2c16787f10fea 0x208401682c50576 0x74c5c2402d87fa 0xeac03380a304de)))) (q (q (q (w 0x9bc5c240a7875a 0xfb42ba87aa837b 0x19c1e1845b0876 0x29c05181d3037a) (w 0x30c3fa80a38aba 0x280c3f8810d0562 0x200400e80450316 0x125c25087e9100a)) (q (w 0xb43f68483094a 0x12c402e40a78552 0x1144f4405d814e 0xb43f6805d0fd2) (w 0x1fa202ec0a71012 0xac415e87f1003a 0xb43f6805d0fea 0x1741ed880080bb))) (q (q (w 0x29e0d9811c80bb 0x125c402810d8e6e 0x1fd43f883bd1012 0xb3415b82c30fd2) (w 0xb43f6805d0ffa 0xcb4412405d8552 0x17602e833e837b 0x1142125c49d1011)) (q (w 0x2012146c9430366 0xd640de42bd88ca 0x12c415e41bd869a 0x1fb455182bd8fd2) (w 0x30c05142cf805a 0x62c0228a030e86 0x12843f488051002 0xb3c40484a5092e))))))) (q (q (q (q (q (q (w 0xb641758811037a 0xef2051c02d0fda 0xb43f6818b85ba 0x26540e141bd857a) (w 0xb7408e83af0676 0x129424b87e9100a 0xb43f681bd1012 0x28e05187fd00ba)) (q (w 0x6f603c89990385 0x6f20e1c05d03f1 0x6f605187f500ba 0x20920fcc4ad1009) (w 0x18f4313881d0386 0x28f43b586108387 0xc3440c8303042a 0x17bc58a85af0b2e))) (q (q (w 0x1fe439a865b0bda 0xcec19e87450e92 0x23c04881bd0bf2 0x1ff405187f500ba) (w 0x18944124091903a 0x28c3fa81bd068a 0xaf631d87fd0122 0xcfa167c49d021d)) (q (w 0xe5a0e1c1c3057a 0x15d435d86710c5e 0xb43f681c3102a 0x13c035804b00d2) (w 0x159215ec04d00da 0x1fb40e188150aea 0x17404542eb805a 0x207417585ad0117)))) (q (q (q (w 0x25ac40442bd857a 0x205415e8811093a 0x70e01687ed0386 0xaf60e184a11001) (w 0x23c046834506f9 0xbae05187f500ba 0x70c400810f03f1 0x189404841c3857a)) (q (w 0x7044db88250c4e 0x2042048c5e10386 0x187c31287a30496 0x1fd402e89f90386) (w 0x1fb40ec81c10146 0x70a0fcc1c3005a 0x17405187f5130a 0x20540fc88250c2a))) (q (q (w 0x48404585ad0122 0x17e439e89390e8a 0x3ac1d1408b80ba 0x2c1c03d835102fe) (w 0x204424e8809079e 0x2b418d80670c86 0x17140e181d503b2 0x15bc13881e514c6)) (q (w 0x209203dc02d0fda 0x1ec3fc834b0c62 0x70405187f500ba 0x7e4412407b8386) (w 0x171403d87fd05d6 0x1d2432d873d1272 0x22c40e805d0bf2 0xc3419d830280f7))))) (q (q (q (q (w 0x289458a81bd0ff2 0x196c39e89390fea 0x28c11c85f90e92 0x1740e181c100f6) (w 0x22c31e881c80bb 0x7f202ec05d0ffa 0x17433885ff0116 0x1a4035806d0096)) (q (w 0x2082025c04d009e 0x2042026c04b083e 0x18dc2328967096a 0x195454988090382) (w 0xd141be86d10d72 0x1fc43f487fd0fea 0xba417982ef05be 0x2084047808d0552))) (q (q (w 0x13401687ed0096 0xb456d87ec809b 0x1360258821009a 0x13e02586371041) (w 0x2084016864d0fd9 0x129c400405d8096 0x13c408880500ba 0x18dc408404f88ca)) (q (w 0xbcc3f484650846 0x208401687ed009e 0x18ac094402d8096 0x2084026801f101a) (w 0x124c408401f8096 0xb44028809003e 0x12c3108820803f 0x119c406402d8252)))) (q (q (q (w 0x23b200fc01f005a 0x5a2016c8eb0c6a 0x12e04080830b46 0x18443b58451121d) (w 0x24b43128621042a 0xc1418186ab0236 0x46c1fb404d86c6 0x2c24169881e809f)) (q (w 0x1ef2034c1db00bb 0x18e43de406b8c66 0x1ee31b87d080db 0x140c01980370911) (w 0x22e3a987e50fa2 0x23601a80370ab1 0x48404686350fb9 0x1d4c3f2808b0dee))) (q (q (w 0x119c3e2408b8c6e 0x22c3f084830b4a 0x141c31287e48117 0x1b3439186770912) (w 0xcc01b849d0fa2 0x1f42046c08b0f9a 0x141c27d80470c56 0x23c5098488811f)) (q (w 0xcc01b808d0fc2 0x22e04587cd006a 0x1f9400986030f71 0x1f02046c7b10c42) (w 0xb7c3e2864d094e 0x1cbc3d687b508ca 0x1afc3de87d11642 0x1c9431c86370d46)))))) (q (q (q (q (q (w 0x23431a87dd136e 0xd401886210fca 0x1f12046c08b0f92 0x23e3e884a908ca) (w 0x1eb2048c4a90fa1 0xb3416587a9077a 0xd401b865d0552 0x1f243de808d0fc2)) (q (w 0x1b643da40a38116 0xd401b87bd0146 0x23c31f808d0fc2 0x2343f0808b0f92) (w 0x188430087e48117 0x23423687cc811b 0x23e30087cc811b 0x2343e4849b00f5))) (q (q (w 0x18dc24f87d080f7 0x2343e48af50f52 0x1f5403d87c10ae2 0x140c24440a38116) (w 0x1af433b86210fca 0x85c3d882ab0532 0x18dc3e8849f0f52 0xcc01b80a30f6a)) (q (w 0x1f2404587d5006a 0x1b403d87c1011a 0xcc24b87e08067 0xf341aa40378f8a) (w 0x12b43e0406d8aea 0x22c3ea806d00f7 0x1f243e280330fc2 0x12a43f0408d806e)))) (q (q (q (w 0x1f82051c7c50066 0x2b63e28033095a 0x277c22880ef0ba9 0x1f0404885191342) (w 0x1f8404587d5015a 0xdc3e487c50066 0x261c4f0806a8123 0xaec01a80310e8a)) (q (w 0x1f742fc80330fc2 0x1f5405187d10322 0xaec01b87c90116 0x2343d680910f6a) (w 0x1f8403d80330fc2 0x23a01bc7c50066 0xdc3f2806b88da 0x1f1401987e10b4a))) (q (q (w 0x159a03dc465006f 0x22c3ea857503b6 0xcc25287e0811b 0x207c141408f8f92) (w 0xf2c04787a905ba 0x76c2ba807b011a 0x1f2203dc08b0faa 0xcc3f080e90942)) (q (w 0x23425c87a8811b 0xcc3f0807b0f82 0x1ec25c87c0811b 0x2be203dc0330fc2) (w 0x23403d87a905ba 0x14ba03dc08b0faa 0x2a140fb87b10346 0xc42fc8745130e))))) (q (q (q (q (w 0xdc01987e1006a 0xb2c25287a90063 0xcc3f0807b0f5a 0xc601887ac806b) (w 0xd601a806b0f91 0x15d402282dd04e9 0x1f043d480950062 0x1f941b884a1094a)) (q (w 0xcc3f0810f006a 0x1f5401b811d03c2 0x4343d440318116 0xb0c16687ad0f62) (w 0xcc3f080310596 0x26740654031806e 0x1f8401887b5056e 0x1d2403c40318066))) (q (q (w 0x167c01440358d7e 0xb3c3f0406b95c6 0x1f42019c0370066 0xc43de80330c7e) (w 0x2f408c814a8063 0xb9406289908067 0x12a431f8854806f 0x1ee00e8037109e)) (q (w 0xcbc44280750fb1 0x1d603d82bb0c7e 0x244203dc6091141 0x15fa01bc63f006e) (w 0x273c045c4490ad6 0x56c1f183e501fe 0xe22046c0850792 0x15ac2c98acd04aa)))) (q (q (q (w 0xb941e680890b3e 0x8ba044c32f003a 0x106c0468089043e 0x13dc0328421084a) (w 0x18444c882890182 0x189c19782e50bee 0x22600e803708ca 0x1d414481a30ca5)) (q (w 0x2241728597065e 0x2b8c11285f88113 0xf141c180bb033a 0x14b424883b7079a) (w 0x7401b862700ea 0x3f419782890306 0x1d604482e51322 0x273c0ad808b0f95))) (q (q (w 0x3f403a80850792 0x17dc4c88289020a 0xcbc01b801d05ca 0xdc236863d0112) (w 0x11d417840378c7e 0x2262ba80be80eb 0x22e15180f3053d 0x236396841b0199)) (q (w 0x1922047c01f1251 0x7c3324091803e 0x28e00f8666812b 0x19aa02cc01f00b1) (w 0x7c32740ad803e 0x7c0188072817b 0xc400f867280e7 0xc400f8926817f))))))))) (q (q (q (q (q (q (q (q (w 0x33601886468197 0x192a003c031000d 0xc43e140eb8062 0x3f600f831681e7) (w 0x3fe00f80310ce9 0x41600f80310a81 0x8a08cc01f09b1 0x28aa011c01f0062)) (q (w 0x35a08dc031003e 0x7c4a240d7803e 0xc404b41298062 0x7c0014097803e) (w 0x56e00f81ec8007 0xd0207bc01f01ed 0x15ea0b4c01f0062 0x7d2018c031003e))) (q (q (w 0x7c180417f803e 0x60e0398090803f 0x11a048c0cd0121 0xc4c15c40cd8c02) (w 0x2174289888a8323 0x2b4448041bd8fa6 0xac444341c3921a 0x270a0eac90510e2)) (q (w 0x2a604282d90152 0x12c446e83bd1079 0x22520ecc2d3092e 0x52a0f2c86d15c6) (w 0xd9403f414b8186 0x11940f0801080ff 0x2b940844011823a 0x42606282e7008a)))) (q (q (q (w 0x16c410e82350b55 0x1844120876a83db 0x7de2e6859483eb 0x4720fcc1b316b9) (w 0x1a5c0e74027804e 0x180c02341fd817e 0x87e31b88e4842f 0x256420842258956)) (q (w 0x18dc47282251072 0xbcc24d82d0844b 0x239446b849f1072 0x894464863708ca) (w 0x20e431c80ec844b 0x14cc11283d70956 0x167447440ed88ee 0x147c17082a50bfe))) (q (q (w 0x22ec4f98047044a 0x11c2076c9ff01da 0x124c46b8a8b0b9e 0x239c18684a71176) (w 0x6ac1358b8d070e 0x4c31c886d1152 0x220c429803d0f9e 0x17dc016822501da)) (q (w 0x9340b440ed808e 0x24e432d87310a0a 0x1c3c38c89a312ea 0xc4430885970a96) (w 0xab41358387061a 0x21b4454826d0356 0x1e1c3e780130c72 0xb4112888310a6))))) (q (q (q (q (w 0x87404941698bee 0x15e408e85a903c2 0x6ec0fa40938026 0x8544be808d04ee) (w 0x5a43b5860b0c1e 0xf431c82250126 0x2363e780130c6a 0x220c51485970669)) (q (w 0x2344738b8d0b66 0x18d400988a910da 0xf43e78639005a 0x214c2fb80ed1192) (w 0x188410f8047044a 0xb625488c88027 0x8a4206842f02fd 0x4cc4ee8a53052e))) (q (q (w 0xf6165826b068a 0xf42dd85b901fd 0x24e432d837d02aa 0x1d1439e87490e6a) (w 0x18ec475826b0bf2 0x4c47682cb0a66 0x1d0a01ec8ef068a 0x8dc105408d85ba)) (q (w 0x6ac4bf40938412 0x17dc087890e81db 0x68c23f85f882d3 0x6ee1ea877c82ff) (w 0x5a424e89f514f9 0x1d4c07141f58bee 0x38e0b4849d03ea 0x8ca076c2c501d9)))) (q (q (q (w 0x1dac27082690d1e 0x77c524416989e6 0x24b4061813b1086 0x8bc25280e30c4a) (w 0x1894233810f023a 0x1c8448541f581c6 0x13ac3084209920e 0x245a0fac1f501c6)) (q (w 0x82e31f863908ca 0x31c116838100d5 0x1ae49685a70f7e 0x2941c0803f1321) (w 0x2d043b582150cde 0x18e431e846700d6 0x163a01fc6270c7e 0xee42d68557126e))) (q (q (w 0x2dc048406b938a 0x4f400b40918166 0x4f61af87c6814b 0x1a4a10fc19b03cd) (w 0x3ac370422584ae 0x1cc42a989e50916 0x6c20e40eb8e3a 0x10c02c86f08453)) (q (w 0x29da116c13300b3 0x51c2a6423783a6 0x90631080cc828f 0x45604f812f0229) (w 0x172c58e827308a1 0x92e24780d2825f 0x7ac287825f0f8d 0x39408541e983d2)))))) (q (q (q (q (q (w 0x27414b40e5830a 0x2afc34d8a92830b 0x28c04e867c83d7 0x24e40068a91149e) (w 0x9f43a4865b0e7a 0x93615b873f134a 0xdfa0bec09502f9 0xdea0a9c37902a6)) (q (w 0x1cf449c834302a2 0x1e4212ac7490cb6 0x110c40942719236 0x9ce2c9858f1076) (w 0x232413ac49711ad 0x21b441c810d077a 0xaa416182cd1106 0x4c47685f900f2))) (q (q (w 0x4c13a88ec84ef 0xa0e24b88c884eb 0xa7e301862311dd 0xab60098a0511d9) (w 0x220a14fc29f11d5 0x2c44e68839011a 0xe8400388bb013a 0x2b40ad8549073a)) (q (w 0x1e1c35486a70d2a 0x4c47680af0586 0x56c1ce8548813b 0x1a1c3418007017a) (w 0x53c04f81170d0a 0x69404e819905f6 0x5d4098830f0f0e 0x28d442982670c0e)))) (q (q (q (w 0xa7c006837b06f2 0x1cf449c86891346 0xc3c13e87490cb6 0x1cfc4d286630586) (w 0x3600988ed055a 0x27600984b311d9 0x269413e80af0119 0x4c47682c3061e)) (q (w 0x23940bd883902ea 0x23bc19e88830c4a 0xbe41b8800d049e 0x22ec03e82ad0e7e) (w 0x23bc31288e5013a 0x269417c8371049e 0x1f600682ad0e7e 0x38c25b818b1071))) (q (q (w 0x214c472801311da 0x189403e837f04d6 0xc3c3a4865b053e 0xab400988ed0586) (w 0x93c477833d1106 0x3617c8371001a 0x76c2e7816f054d 0x294181407d8892)) (q (w 0x177c12d84391632 0x1784224822f00fa 0xc0c05282a680fb 0x23612d825f0872) (w 0x2761858329002d 0x43441c409f8606 0x23b416582cd10a6 0x17e447640a58026))))) (q (q (q (q (w 0xd3c17640ad8026 0x2f625c88388163 0x21b208bc2610879 0x10cc4c6830d13f6) (w 0x1f4007885302d6 0x25d450d8883011a 0x2b439f873d134a 0x16b427c863f1152)) (q (w 0x23bc10682010892 0x1f630c863b11d6 0x214c4368ae71071 0x1f416582c3059a) (w 0x14fc4778201041a 0x22a400988ed0c32 0x1e4454407d8c7e 0x23600988ed0c7e))) (q (q (w 0x22520a7c7550e82 0x23ba0b5c86d001a 0x45c03e416f8c4a 0x102c07e407d8892) (w 0x4b41158549100e 0x165c4968a1914ae 0x7040ed858d10a6 0x1dc47488e70ad6)) (q (w 0x261c4ba865b0bfe 0x1cf43a489a30e6a 0x1e1c2fc873f0e8a 0x178400988ed11de) (w 0x21b4052828281fb 0x22a400988ed0586 0x1f427c80fd0c7e 0x29631f88a905f2)))) (q (q (q (w 0x29407ec63b11d5 0xdbc46b8441088a 0x128c1ab880f145a 0x2960b8833b0c7e) (w 0x107208bc35b0549 0x1dc28e88e71626 0x220c0a780779436 0x18744778531022e)) (q (w 0x21412e82590c76 0x22a419d8171014a 0x29603e84f90c7e 0x286c03b821b0a39) (w 0x13e4046873d12ea 0xd1428b835700fa 0x1464477863f1152 0x1afc3a480ac80ef))) (q (q (w 0x70412b81e51526 0x29415b834500ee 0x23b428c88ef06ae 0xbe431f88a90026) (w 0x16cc4c58a0480ef 0x78c12b88e703ca 0x22a400988ed0382 0x86c1c2408d85f2)) (q (w 0x220c04682a7013e 0x23bc1ab80a500ee 0xa94475863f0a32 0x1de31d851911de) (w 0xa2046c09d0b45 0x27616a898d12ca 0x23a43e3811d0505 0x1f430185ff112a))))))) (q (q (q (q (q (q (w 0x4c476807711ae 0x1f1c08e4077814a 0x1de03b816e80fb 0xc341fb81810111) (w 0x196c2ff837b11d2 0x17e4477874904da 0x13ac2a281750c4a 0x22a444182b700ee)) (q (w 0x27e00988ed0c7e 0x2aa42d68a0d0239 0xadc18686110b2e 0x4c476863f1152) (w 0x2254134804e814b 0x472027c1730c06 0xde4132804f03ae 0x113403b8543014a))) (q (q (w 0x196c275845b08b2 0x17e42ff88e90e92 0x23ac1368883056e 0x18fc454809f08be) (w 0x21b2027c01311da 0x27342c08895131a 0x9b402780cf1646 0x1cf449c862511de)) (q (w 0x220c15b84650bf2 0x4c476863f1152 0x15142cb8798809f 0xdf418681750c22) (w 0xadc03b826d14ae 0x4c47684eb1106 0x5bc31f88a904d6 0x1d143a487350cb6)))) (q (q (q (w 0xadc31d88eb0bf2 0x23b431f88a91106 0x13c04fc8530026 0x7b408e404f9192) (w 0xda447489350b4e 0x18fc0b786130bfe 0xdbc0b283c2814b 0x23a4308897d04d2)) (q (w 0x189447783690bfe 0x29431f84eb00ee 0x13e464804f0c76 0x23240278575013d) (w 0x25b42de880e809f 0x874019409f82c6 0x16ac033808908d2 0xac103809f0786))) (q (q (w 0x18fc2d18087046a 0xae0ed857500ee 0xce0ed8575088d 0x13ac019802b0c21) (w 0x2c0a015c57500d2 0xeb422d816303fe 0x18fc01582690786 0xae0ed857500ee)) (q (w 0x2254006805d10d9 0x22a42ba81db0056 0x1844a6402b8c7e 0x29dc10e8535037e) (w 0xa9450388e9023a 0xce42988eb10da 0x1f42b583cb0df9 0x165c2f585ad0a3a))))) (q (q (q (q (w 0xa9408e88eb0d8e 0x268c39a84610066 0x17e4135873f0e8a 0x13ac01588530596) (w 0x4c47688eb02de 0x13c464863f1152 0x1894117402b8c76 0x31c0ef816a8067)) (q (w 0x21b2027c5db028a 0x12040fc839b0a42 0x13e00988ed009e 0x474027880b10a5) (w 0x24b431288ef0b66 0x23b431f88a90b4e 0x23ac27685970026 0x13e01985a90066))) (q (q (w 0xfdc54c832702d5 0x22a4032806109d6 0x23455a405d8c7e 0x1bf42ef80c9037e) (w 0x9cc22184810342 0x87439683ad047e 0x225436382690652 0x47447786110c06)) (q (w 0x13c02e84ed0c4a 0x232431d803311ce 0x121c46b40338056 0x1ebc3a7829707ba) (w 0x24e44ba826d0b66 0x220c15b85f90e7a 0x13e00988ed1152 0xcc07e863f02de)))) (q (q (q (w 0x5f2015c02b11ce 0x95420480fb0262 0xc34134837b04fa 0x1d2432d873f134a) (w 0xce39e89390b02 0x17603180c300bd 0xfdc02e8465050d 0x25c42c088950066)) (q (w 0xac2998787001a 0x1cfc4d184eb0526 0x17fc47488c91272 0x3f415b85f90e7a) (w 0x22a400988ed068a 0x195441c40338c7e 0x13ac49c802b00ba 0x23b415b85f90e7a))) (q (q (w 0x232423288d70026 0x1f3a02fc63f1152 0x21b402f892d0d8e 0x13ac2ff88e90066) (w 0x146c05e40339192 0x22ec00988ed064a 0x232401988830056 0x286202fc603112a)) (q (w 0x9ac53281ab07b2 0x22a4161865280c3 0x165c00988ed0c7e 0x8dc08e40698c22) (w 0x214c0198883041a 0x261c308859700c2 0x1cfc4d187450e6a 0x18ec47582c30bf2)))))) (q (q (q (q (q (w 0x1a40d1802b1176 0x2324275805f10da 0x4c4768603112a 0x235a030c63f1152) (w 0x23ac2d989c508ca 0x1d1409088c90c76 0x17c43682c30bf2 0x18fc454802b1176)) (q (w 0x80a02fc01311da 0x8742c182f70dfa 0x169c08e80110e5a 0x17c473822f0023) (w 0x232431d806104d2 0x4c01988830c26 0x5bc30188950056 0xa2019c2750057))) (q (q (w 0x12b4476405f8276 0x18645d802b0026 0x272a034c03300da 0x68c0db854b09de) (w 0x23a410a84ee80fb 0x3f42cb85990d8e 0x2362588838810f 0x268c03e828905ce)) (q (w 0xac19282770e7e 0x4c476863f1152 0x2254301816e813f 0x168a04fc09f014b) (w 0x166404388e908fa 0x1cd42d989dd0b2e 0xb2c07e85f90e8a 0x4c476863f1152)))) (q (q (q (w 0x1894100832511de 0x168a043c09f10a6 0x11440f0821d08ea 0x23a428e8892815b) (w 0x178404388e7015a 0x17e43a287350066 0x18fc45482cb01fa 0xc94477801311da)) (q (w 0x27c42986250402 0x1aac2d68228810f 0x114423787af043a 0xc9431288ef007a) (w 0x4c476863f1152 0x220c04f88530906 0x5ba043c033010e 0x21e0528087070a))) (q (q (w 0xf43d785831301 0x7040f784830bc2 0x255447389a10e5e 0x1cf449c8297019e) (w 0x23bc1a280fd0bf2 0x22a4043886d0586 0xcc00988ed0c7e 0x13c473403d80ee)) (q (w 0xa4c01e885300d2 0xf6477863f01fa 0x1bf41db89c7054d 0x3a422889d10922) (w 0x225403b85b3011a 0x17e43a28121001a 0xac043886d0586 0x23b431f88a901fa))))) (q (q (q (q (w 0x23bc01e88830026 0x232006c03300c2 0xcc03b89a101d2 0x220c00988ed0056) (w 0x239a015c061007a 0x36312802b001a 0x23b4015c46501c5 0xc72019c00d0026)) (q (w 0x5a201ec92d0c1a 0x87423e404f89ea 0x6e2034c45100c3 0xc64147828b05c6) (w 0x21e047829880ef 0x3447280330059 0x1142006c01311da 0x5c15040138d56))) (q (q (w 0xb541af84af1362 0x3a429389ce802f 0x7c2016c1a900fe 0x56a019c009095e) (w 0x201c076827b026a 0x11c486408d8356 0x23e0b6889e808f 0xdfc12883110305)) (q (w 0x3204fc11b0556 0x90400640a5819a 0xc8a066c127017b 0x21ec0df40ed8642) (w 0x29207dca770a6a 0x296066862108ce 0x2f2066c19d0529 0x7741ab40bd8ea6)))) (q (q (q (w 0x5b405e821681fb 0x30429240a5814a 0x30641a83b2817b 0x11a08bc7530019) (w 0x24f403c4127848e 0xad44594135856e 0x4ee0528aed1116 0x53e069861d147d)) (q (w 0xed41e4846f0249 0xf2403f82a6824b 0x2940c5841682c7 0x5a6052857e82cb) (w 0x21020b5c0a511fd 0x29443a416d814a 0x5c605288d282df 0x23820b9c0a5121d))) (q (q (w 0x294461417b814a 0x606052890882fb 0x24120c1c0a51115 0x2943224199814a) (w 0x68605288b2833b 0x23da0dfc0a50f35 0x29442e41d7814a 0x78e05282f483bb)) (q (w 0x1d7a0f2c0a50ee9 0x2943f741ed814a 0x7e60528b4083e3 0x29f20ffc0a5122d) (w 0x2945644201814a 0x81e0528b9a8407 0x244a106c0a51695 0x29451d4217814a)))))))) (q (q (q (q (q (q (w 0x8a605283e68437 0x3c2115c0a5082d 0x2940e140f1814a 0x6f605281bc8387) (w 0x752117c0a508b9 0x29400841d5814a 0x296301808e8023 0x28ca11ac5ff0331)) (q (w 0x76c2c8809304a6 0x76e0c580e28127 0x20ac3ed818b045d 0x9060718865059a) (w 0x20c43ed81db045d 0x76e12082c3058e 0x24a120c4d10019 0x32049c0450aea))) (q (q (w 0x772127c7530c0a 0x2d6c02340e181c2 0x94e3b8804684a3 0x66212bc76d02e1) (w 0xbc0b742598826 0x96e1f0808e805f 0x47212ec8bd0341 0xb54019412b8256)) (q (w 0x9601281288067 0x242025c3530095 0x92c09740218042 0x5e3a980168123) (w 0x11a094c16502e5 0x15d401d412f969a 0x600080028077 0x32001c05101ed)))) (q (q (q (w 0x11b4006405188ce 0x59616b800c81ef 0x32125c3fb0019 0xffc006425f8802) (w 0x9b626d800c84c3 0x3213ac4dd0019 0x145400642778a22 0xa0e272800c84f7)) (q (w 0x32143c4e10019 0x47c00641238246 0xa4e265800c823f 0x101a006c4e70019) (w 0x12ec20142958976 0x98e25d8262853f 0x13da00ac4bb0029 0x14c00142a58976))) (q (q (w 0xf1c13485a28007 0x1141f2845b08b2 0x1f6c0c5825c80a7 0x8bc43282c71062) (w 0xad63008050855b 0xab40ed8625116a 0x62413a8544855b 0x17ac20685ec8313)) (q (w 0x60c15981dc84eb 0xd8435542b38ad2 0x21a2034c45100d2 0x5bc24e84a9021e) (w 0x272215cc62510de 0x33c073829915fa 0x22c05582a281cf 0xa8e51b88d08157))))) (q (q (q (q (w 0xfd403381491531 0x11442c686cb0426 0x187c3c2807f08fa 0x54060407f81a6) (w 0x164c14f80630326 0x79c04e8019033e 0x3bc15082d3043e 0xecc30d878d0832)) (q (w 0x189c08b807f0ba2 0x22c200ac4650c4a 0x174c10c40639512 0x66203fc081010a) (w 0x17fc0234085849e 0x30611a8046813b 0xa2c14782d30b3d 0xc94571898d12ca))) (q (q (w 0x204066804a81a7 0xc242de80cc8103 0x664042809c819b 0x526157816c81df) (w 0x1b1a0c9c6050331 0x3f422841e784da 0x8ba07ec2a70922 0x12a412b42138c7e)) (q (w 0x7562ff81d48433 0x87e0c1821301c5 0x60c10982191109 0x1632109c21f08ca) (w 0x77c0b2421984c2 0xae44d5421f823e 0x98615c8a74849f 0x93c130821f10c5)))) (q (q (q (w 0xac4117892d00b6 0xac415c83330426 0x16c10f424f8426 0x18040cc808f125a) (w 0x93c11785ff0c06 0x1824047405b84a6 0x8bc313805a849f 0x114c0a4816e80b7)) (q (w 0x12a443741498426 0x84c158822f0c7e 0x1804143426184ae 0x218c18f8611051f) (w 0x21dc02d822f0c06 0x98410982b10572 0x163412580668427 0x8662e6821884c3))) (q (q (w 0x95a105c20b045d 0x18fc0eb820b094e 0x82e109817d045e 0x2da40588293060d) (w 0x180412940b1842a 0xa0c12bc22f0c4e 0xa7e30082828527 0x80a11cc239152d)) (q (w 0x16c313863f03f2 0xa4e1098293045e 0xce4007803b0761 0x1142ba87eb0432) (w 0xa8623e80b08077 0x6c401d82030472 0x11410982a903aa 0x52402d820b0c7e)))))) (q (q (q (q (q (w 0x19c13786130662 0x8bc0de8293001a 0x8bc31382530c02 0x8bc14983310c22) (w 0xee117863d00b6 0x1d2432d81910499 0x1404065405b8586 0x2e60c280b88293)) (q (w 0x1ea0c2c20f008d 0x2bc24083ad04d2 0x616028830d030a 0x17e439f89a31582) (w 0x1420c8c4eb008e 0x74c3b741b18c0a 0xacc1c881a0837b 0x11a09dc13b021a))) (q (q (w 0x189455d41d5856a 0x1240b680c5017a 0x68415481ef0592 0x22e0e9808a8093) (w 0x82e232811d021a 0x434109c46501e1 0x1260ea804903ba 0x4ea086c62503c9)) (q (w 0x37a117c2a90416 0x146c11d80090ed6 0xb240b6852f018a 0x4ec024822f03ba) (w 0x6dc13840498342 0xa2c14480c700ce 0x4ec15480090a36 0x82c13841b78092)))) (q (q (q (w 0x4ee154813b0092 0xeb43128601025d 0x31458f848100a2 0x6dc02484eb0276) (w 0x22d4165885e825f 0x124097802a8277 0xa3c36380a48093 0x188c02380ef0b42)) (q (w 0x78c05382fc825f 0xfdc2d380ed018e 0x45a053c3250d8e 0x3bc0ce80a7049e) (w 0x29e077812b025e 0x25a076c46503fd 0x27740e281c9089e 0x1cc455f89831432))) (q (q (w 0x1c644d186a30cb6 0x68c1cd826b0a9e 0x4242e1848103ba 0x60c308859701da) (w 0x184c0eb81810b0a 0x126c0be4097818a 0x5ec04b800901be 0x4ac06281d708ca)) (q (w 0x684024819d014e 0x75204bc12f01de 0x25e04b80a78c4a 0x272076c3950e55) (w 0x2140ce81990c46 0x21431280c0810b 0x2763008046810b 0x31c14584651539))))) (q (q (q (q (w 0x1fc00a410987ee 0x2140958108802b 0x5203fc0a7012e 0x80c31281ff0122) (w 0x24606280de802b 0x24408683250405 0x183c306801508ca 0x21403f83250012)) (q (w 0x3b42404015812e 0x119430880f1018a 0x1fc27581fe80ff 0x180403d407f88ca) (w 0x25e0fa801480f7 0x844119804b04c5 0x25e23280968097 0xeb431d85ab0c21))) (q (q (w 0x13ac08e84810cda 0x1fc04b81e5014f 0x5204bc015163e 0x1fc06280a70056) (w 0xbdc0fb407f812e 0xf41cd817e812f 0x165c00a80490902 0x1fc1fb80c70c22)) (q (w 0x12623281e4807b 0x1fe02683b307d5 0xf0a013c0270079 0xa542208083031a) (w 0x14400c860d0852 0xcdc1d6845b023a 0x238a01ec00909e6 0x210c44688a11376)))) (q (q (q (w 0x223401a8083916a 0x1442328601116a 0x18940138325002a 0x67c13940358092) (w 0x169c14280ab03c2 0x47424084690c76 0x84c23283ad007a 0xd4013800909e6)) (q (w 0xd6232810d0092 0xc9401ec07b00a1 0x24458f83d3004e 0x9c00484f3006a) (w 0x77c08e4009802a 0x514064811c802b 0x64200aca83002a 0x5600a84810736))) (w 0x24e415a88770106 0xec2758b490e7a 0x119418a82130012 0x2783aa)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,762596454446163486473525157912),(1,13578406981847363199015),(3,1787965338231652356),(4,14295761077),(5,15975263202939601338387),(6,14832345178),(7,13825851550),(8,594282251772240032903401529527),(9,1058464122684276923),(10,2832514543027294860117466243570817033740681269),(11,9408686257138436579481),(13,1144028117692047542),(14,905329640121639065),(15,32521712105617414939073024748662582545093570527236),(16,25692477869176789232009237),(17,382843905034723349),(18,3136257265096450080786),(19,9371959416471485333656),(20,102816485245076),(21,15034130553),(22,9408807862024956977305),(23,123157383151668),(24,1765473183786131486),(25,918834941445611673),(27,7416460412427028340857),(28,8523323606392395554974),(29,12215287865),(30,17047396538),(31,1058463023373967541),(33,12396644407632502292552),(35,17046683768),(37,76773726363568916399358043),(38,1148547110213738655),(39,121510330589347),(40,1744986),(41,21925033667418303841316604366341754015352737808537),(44,237708971168674597677161480196),(45,513165915857813178208147481761662129053700),(46,990909029432926361),(47,842272647127736475),(48,1062978718568767651),(49,1080992566315163712),(51,13691617436),(52,9408902456310976970939),(53,886472671197013395021574627401),(54,127008023060649),(57,213860246470686),(58,8818602140153620512926),(59,7121285485099551572116),(60,206716306726967),(61,17047175259),(62,13135095193213844398245),(63,1148547110213738669),(64,9371999935123900637343),(66,15705047160),(67,51509674117993261667902205147517960196),(68,1058472919515340958),(69,7896035226495780937880),(70,960734562238186423153659813892),(71,12483231802),(73,594281041739521186713465856153),(74,1769956437951479812),(75,8671010159969147633827),(76,195720317820963),(77,13020446739),(78,17046634587),(79,435580206586457830787699883951266627551236),(80,1878015339741216787),(81,1783467236833591300),(82,12483289208),(84,7121289989798891954336),(86,8671010164367529828535),(88,4787230565081010859887823536103514),(92,6288230345423433221739562450223125),(93,873797844385079445),(94,101167217746073),(95,217708537167902),(96,17047568504),(101,215509513912350),(102,1053945679448416410),(104,1148547113099509926),(105,7822275273998669881496),(107,51510160957727098944520668512461955076),(108,9371999958209550753903),(109,10256632915856673923090),(110,10256777031044749778965),(112,98967321255976),(113,15034138745),(114,8301863596116719902856),(115,6288178396375452449857225391276087),(117,566248636133214547722942521167604653113348),(119,1917048),(121,279803768318201326599764410372),(122,954869236425367636),(123,1761370),(125,71032509312023993857130659),(126,8302003215953586217110),(127,29017724957496355705962526),(130,13134568215973757943826),(131,7416352313939464470676),(135,14295179350),(138,1270046982769172501),(139,2089050),(140,29017651170514561027768324),(141,279798025736176287515788148740),(142,1745058),(143,102814874558554),(144,3481959),(145,102815008776282),(146,574471886007369695966189420665),(147,139652339761278),(148,123159530889385),(153,11806208975238511067165),(154,544971293200932902),(155,129660688624812113319378964),(156,1058448727709327517),(157,9371810772940340797497),(158,9408911463508352622755),(160,9408897950511454011578),(161,9408911463510231793814),(163,126043651159447278675370020),(164,14462684255185053270062),(165,66498779238544706291056793),(167,9408897946114279833787),(168,1396146674501689375),(169,11806208974138999439391),(173,1747458785141817348),(175,129660762420795607546544150),(176,1917114),(177,77076954005717243785429142),(178,1327194),(180,131957033582760),(181,15436021862),(182,10201530392),(183,12080578612),(184,14228062292),(185,15034138836),(189,14362280022),(190,13422755912),(192,16107110512),(193,12214796342),(194,628940038736270287091039404085),(195,12027664488512367419461),(196,8302034746646321111130),(197,118209782292633),(199,123156108107928),(200,628941549893544770738999197749),(201,15704457307),(204,15704457322),(208,12885884992),(211,117661972889721),(212,968378385771700377),(215,10773132750418941878306),(216,1745003),(220,94569275629730),(221,4665484111559673008133428018167944),(222,869299193969451171),(223,983045),(225,9371981886635362418726),(227,1612349146651091011),(230,11437445232199427612719),(231,10846928735012546469922),(232,128654135779368),(234,17047396472),(235,15033368672),(236,70728912771031233823850581),(237,1008911881727844409),(238,11275272232),(239,1058449279075770522),(242,15034138776),(243,1062973219668402266),(244,8671005645374336860327),(245,2292073236158162344431903274483748),(246,105556941905961),(248,824250549083619368),(252,9372026983112427405499),(254,23576045938032805247467550),(255,15034138824),(256,139653010866302),(259,1693482115638034538),(260,76775645036595923336593464),(262,14363033752),(263,544968544019193876),(267,105565330546741),(268,1062978720179544154),(269,927846539149631608),(271,1058449279075721306),(273,117661167190137),(274,100067035119783),(276,594280739766361240182206038168),(277,15034122392),(278,3568249913653813016475691937403954669386301444),(280,71939757092571824734462118),(282,15704514680),(283,8670811988390464225443),(287,1071985916615409820),(288,999920077112557658),(290,1914091971288031279),(291,1144031967324389497),(292,11806208974138999431207),(293,129206375243866),(295,12483231835),(296,1144019870549000249),(298,13909137798541888380959),(299,100067638468665),(300,1053947878135644217),(301,123159530913850),(302,117661972824128),(303,129206240960602),(304,8781713157801966272602),(305,734173611150237787),(308,13691756731),(310,15101304922),(314,1657386792661917744),(315,123710025097306),(317,123710024704090),(321,14832738394),(323,14832803930),(326,64987585052535419571470487),(328,1144019870952112191),(334,76775607953990680858509482),(335,14832738431),(336,4787230565080937023368633322389594),(337,1080992567657341012),(338,8265136757101452034139),(342,864790092622331961),(346,1745023),(348,17114234932),(365,968380035307593881),(383,846776247090618516),(394,17047568597),(427,123710025162926),(432,140201558532283),(435,116560715538516),(437,131957302050973),(438,106115154485412),(453,2941239),(457,13624737989),(460,1148549312391405783),(467,11953868503918762827842),(473,140203773485214),(474,123159531028601),(480,12027664488512367419458),(483,594269254085536595229594140808),(488,8670974135571718824094),(490,1035945575865442498),(494,63476924878059469701095522684021178423),(495,7379562419576443043897),(500,837753101695590458),(501,130857655820461),(505,1008922877649428544),(507,129207381754012),(508,123159530381337),(514,954862088324022309),(519,23891517517),(522,126941195970631135958483012),(538,124825649582289029129912390),(539,131956429430987),(552,1761442),(555,1071985918360535210),(565,11363577186163292930067),(569,8523409190180961378457),(570,1058472920455176358),(574,129758144356522),(581,13578415989046484197455),(582,1878036782298505236),(599,846777347407585433),(611,14295711871),(612,1878047777616207908),(614,1071985918360404155),(615,107603032030833776471711840),(623,1058450378587398298),(631,15101305004),(645,14093884489945752018975),(653,959370087005331609),(657,1035945570160394325),(660,15101018170),(661,990909029164490905),(697,1053965472335077482),(699,1540314091997552710),(702,10625756950164750401559),(704,11437274093764252966934),(709,58337681405931763935813792),(719,11476992165),(721,927844889882189994),(734,103366643802266),(735,1612358492499927119),(736,14093884486097931083823),(739,6247710084803767866956607194988583),(748,2679077),(749,112161730027669),(760,108208232837395946498875465),(808,1071986469458370723),(809,66527701696548),(812,3514709),(813,3547457),(815,1080992565509857332),(817,11363739320698083385380),(823,129205368479917),(827,3514711),(828,3383643),(829,2367765),(832,3252503),(833,3186971),(837,3416411),(838,3186983),(844,3350823),(850,1612350795918270511),(853,1058450378654703779),(854,3449141),(855,767592345856569750032133455968),(857,3547445),(860,3449143),(864,106115422937242),(865,1148539963388158127),(875,544968543952085028),(877,3252549),(878,128657222787158),(879,3187015),(881,3252551),(889,3416405),(892,918840439003775129),(894,927846539149631651),(896,3187039),(900,3514721),(901,954852741670437013),(905,3449189),(906,2924853),(911,3449191),(918,1062978718233223331),(922,3481969),(933,810731503931039785),(935,4464607518426269229111),(940,1148520721666203814),(949,14832804012),(955,14228742341),(957,11363487116369903132708),(960,11363464596172608692259),(979,1080981572541161584),(983,4686017990756586233911),(987,13872915412714007478337),(995,1071985916682657955),(1003,1693453527530406009),(1005,864790095776915513),(1027,66527701671977),(1035,1008922876978339894),(1046,8633832897761170505781),(1097,13577312605488443564073),(1150,1080992568865448047),(1170,15033172059),(1173,869299194237984922),(1174,15906726044),(1177,11806208973589176557600),(1178,130307900022971),(1180,3383607),(1181,3088695),(1188,23892369444),(1200,1071985917487964323),(1202,116558635663509),(1208,195720653479981),(1210,3383679),(1217,96717644530285399425548319),(1219,3481897),(1233,3416421),(1234,3416373),(1243,1612358493171146790),(1244,1612358493171146822),(1246,195720318197837),(1254,11437274092115052650518),(1256,1013428127551529110),(1262,13577312605488510672937),(1266,1612349146650828835),(1267,13134590733973505613865),(1271,1612349146650828841),(1274,15033426016),(1282,206716306726965),(1283,1603343596931948585),(1284,23892369573),(1293,14093884489946221781047),(1296,1148520721598955670),(1298,11437274092115052650534),(1312,1144024264971591765),(1314,1657454962584436784),(1315,128657088569428),(1317,8560329699926614810820),(1321,13577312605486631624745),(1327,1693459025088544889),(1331,828761848581218365),(1332,11363577191111296720925),(1339,1058448727910678691),(1340,130857655681180),(1341,8855473099851636269140),(1344,544992183921860649),(1352,11437526295343385714710),(1357,1148521271623344298),(1362,8744810636617775857818),(1370,7010587002960048496790),(1372,1040437629345521833),(1374,106115154485396),(1375,89464679908407982143356964),(1381,14093884491595019575358),(1383,106115624296618),(1384,544996034964029478),(1385,544996034964021289),(1386,8670960609927751868569),(1425,117659959255191),(1432,129757137699003),(1436,107602220121856116385284149),(1439,131957099847792),(1458,1144037464882528377),(1487,959372836052836505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2156026 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1cb201ac1b1120d 0x2bc240811d0726 0xfdc496830d041e 0x2e2024c4eb00ba) (w 0x83c098857d0cf6 0x22842c0830f1266 0x22d444680490522 0x24e432d82b510ee)) (q (w 0x11dc2fc873d0e92 0x3e4004803b0a66 0x1260ea8315004e 0x6441fb839b0a55) (w 0x21dc041c035030a 0x2401d84eb056a 0x9e3128049004e 0x2402024c2c30559))) (q (q (w 0x25c30088c500d6 0xf7a035c21d0b46 0x17c2048c5f90942 0x8fc46280110b5a) (w 0x1ac02e82b504d2 0x1442758315043a 0x48403d810f023a 0x24439f87451346)) (q (w 0x241118051021e 0x1f6a008c1d5004e 0xd202ec2a90116 0x1743008877002a) (w 0x13ac01380110012 0x24a00ac11d00a2 0x944041402785ba 0x2400a82b510ee)))) (q (q (q (w 0x27401e801109d6 0x189431d846500a2 0x38a00ac1ff0023 0xad410040358022) (w 0x1d6201ec01108ca 0xaa412b82bf03e2 0x56a02ec2b9022e 0xe2c0e6406b8626)) (q (w 0x119400a407b8d4a 0xd62328034802b 0x20e01e81170326 0x22e02781e901f5) (w 0x74c048c16907c5 0xeb439682a7086e 0x9a449a816707aa 0x2a6c26f83b30ba2))) (q (q (w 0x64311835f027a 0x6ac0f54093843a 0x22406881dd0382 0xcec1b08363087e) (w 0x4f43e389610306 0xae42a885cb00ba 0x52c591810680bb 0x13c19481390186)) (q (w 0x9a421b81ba8113 0x24b41fb872d08fa 0x22c0f280450112 0x6840c0805d0126) (w 0x54041821d006a 0x119408e8019009e 0x2401e80110c46 0x2401a824e8013))))) (q (q (q (q (w 0x2a92004c03d022e 0x69a008c70b12ca 0x6a406940158012 0x13bc278804a8033) (w 0x180407b40358c22 0x12e4b08164807b 0x92c134821f00cd 0x13e1f5804b8096)) (q (w 0x14a202ec92d04c1 0x46c2f740838c06 0x115a044c15b0086 0x1334228801b043a) (w 0x92c2c38b308037 0x173400781230482 0x9b4027808b8b9e 0x5601e8014809f))) (q (q (w 0x3a02cc0590bd9 0x173c2e6808b04f6 0x24e19280ac8117 0x2400a8a4111a9) (w 0x25e15b8a24802b 0x3c194811f0b79 0x9ec13b83eb00ba 0x13e136804f0116)) (q (w 0x12540bd405d8c02 0x2400a817102fa 0x114410e829c8117 0x6e19280930036) (w 0x22c00a803d008d 0x2263768088802b 0x2436e8497148d 0x22e0608009048e)))) (q (q (q (w 0x1142049c3730f01 0xd619281e7006a 0x292c13185750371 0x19c22d842701ee) (w 0xc94066823d0102 0x1142040c03506d6 0x40423989d10072 0x20401482890022)) (q (w 0x46192803506d6 0x17e410381d904b1 0x1b8c3774029919e 0xe9401ac1870086) (w 0x15242f489b90916 0x1d144d187350242 0x233c47d80290e7e 0xf5c29980090bfe))) (q (q (w 0x23f459f82350906 0x2400a808b0022 0x165c30081e68053 0x20b443840298052) (w 0xf9201cc2350bfe 0x16b4529844d1292 0x7ec0e080410ad6 0x216413581ab157e)) (q (w 0x1cd44c38b3f0b32 0x1f6c39f87451346 0x3bc031865f14be 0x1061e6806d0072) (w 0xf040e786990dcd 0x26e424583dd073e 0x9144ba89390a92 0x6944d187350242)))))) (q (q (q (q (q (w 0x2b4439f87450e7a 0x21c40248a050ca6 0x291c2ff88af11f6 0xe40f788fd0906) (w 0x1041eb8b3f046a 0x2400a808b0052 0x274437e80fc8073 0x12c441e80e908a2)) (q (w 0x26e41ee83b7110e 0x24e459f859911f6 0x1d1439e812112ea 0xa8c32f80490bf2) (w 0x10401c80ef00c6 0x5404580090052 0x6bc2ec81868053 0xc44985530916))) (q (q (w 0x65c4d187350242 0x8240e1873f0e8a 0x166402385f90ca6 0x240448580d9120e) (w 0x210c0c5888c8073 0xe409d82cd056e 0xf5c00482790022 0x11c0458483002a)) (q (w 0xd2008c029116a 0x24042f485530916 0x1b439a812101b2 0x82442f8745074a) (w 0x21dc12888070bf2 0x235448585990022 0x120c0148047120e 0xf5c29980090116)))) (q (q (q (w 0x12a008c161002a 0xc22014c1e70b52 0xa41fb8589023e 0x1804192826d03ce) (w 0x243d340298022 0x2402e88cc806b 0x10624b87b68073 0x16cc300804f0a45)) (q (w 0xd400885b30072 0x26403587808073 0x268c039808d03fa 0x12e2fc873f134a) (w 0x99c2f682750459 0x71c06b804b068e 0x13c4668ad10b7e 0x196c4b886010a16))) (q (q (w 0x1cd409089751272 0x1d1439e87491346 0x21a402485f90e7e 0x243bf88c70052) (w 0x4400a83d70a66 0x1eba031c039006a 0x56a025c04b01fe 0x1704122850d0e02)) (q (w 0xf02025cad10096 0x1a3436f81cf000a 0xdf4082826b02b6 0x5740aa8a910016) (w 0x1bc1a4861702b2 0x4842a9865b0096 0xdcc2e3400595a2 0x185c52985ed0d1a))))) (q (q (q (q (w 0x10c4216815b0f5e 0x2b4400280710916 0x29a402788db0aa6 0x1e0c43580490c02) (w 0x4844ba8939092e 0x1d244d189a50e6a 0x10439f87450e7a 0x4400a83d70a66)) (q (w 0xa40318039006a 0x5aa002c00904ba 0x140c085b300ba 0x9c0ee400b8022) (w 0x2540ad89bc804f 0x16201ac0cb00e6 0x166c2a4403984ea 0x12142a94041874a))) (q (q (w 0x170401c87330e3e 0x25c4534803504ce 0x12628589a3134a 0xe6c0fe81970a99) (w 0x116c125842904d6 0x10c49680670bda 0x25c401a8055025a 0x1bb413683d70a66)) (q (w 0x24c0fe404380e6 0x29a40ad89dd0bd6 0x19bc02187190d66 0x1cc24286170676) (w 0xe2021c50b0c02 0x99c12481330622 0x71c06b8043068e 0x1c743988553136e)))) (q (q (q (w 0x14cc02486b70d9e 0x1804027816b07ae 0x151c2f54043837e 0x2cc13e847b06e6) (w 0x46433f80db08d6 0x12240208a69012a 0x19dc399849912e2 0x1c7c4d186f3134a)) (q (w 0xefc50d871d0e46 0x10c2848acb0b7e 0x5ac28581bf0a66 0x592020c601009e) (w 0x2dc14081a3046e 0x10e4b880350626 0x6240b2892d00c1 0x170400784f908b2))) (q (q (w 0x269402140498486 0x10e28586011346 0x26dc0fe819502c9 0xaac28580430e3a) (w 0x114072804903da 0x4430082a9042e 0x19dc2bb4043802a 0x86c0078723156a)) (q (w 0x10ac28485bf077e 0x77402280e50086 0xb0410b81ed02da 0x13c0b580410552) (w 0x6fc00880150c02 0x240b881810342 0x9c0b6404182de 0x684160821703da))))))) (q (q (q (q (q (q (w 0x10e02e8010804f 0x1140298a090409 0x9ac0ee820d05ba 0x14cc534803904ca) (w 0x1ab4004817107ae 0x154c1db871312e2 0x60c0c089b70382 0x5bc35c85bf01ae)) (q (w 0x1c7c0b581c70342 0x164a01cc1bf02f6 0xe6c3bb85490b2e 0x7740228053078e) (w 0xaa416081ed02da 0xe40b781a10012 0xedc0e080d70306 0x154c4db81c70b7e))) (q (q (w 0x1c7c39a804302d6 0x1d543ab87130d72 0x2c014816f0082 0x6fc0d0818102f6) (w 0x20c0088015000a 0xd402b8088800b 0x14093400b80e6 0x6ac0a340058012)) (q (w 0xe601e80048053 0x1ddc11440419216 0x3a414d844b051a 0x3c4e884590792) (w 0x10e00c835d06b6 0x11cc024c4b11085 0x2afc0e0856b00ea 0x1b443b885f0356)))) (q (q (q (w 0x261c02083cd0036 0x4400285f90e8a 0xe400488d5002a 0x12e32884508037) (w 0x1522027c12d125a 0x72c06a85e3004a 0x4d414b837d044e 0x2c1a1815104aa)) (q (w 0x14cc2d685b5009e 0x1cd439f89a307ae 0x1d2432d873d1272 0x223435288d50f3e) (w 0x484020801b1202 0x1400485f90e8a 0x9601c80150022 0x1f414482e70091))) (q (q (w 0x2446a89a3064a 0x14e53b8450809f 0x166c010827f0346 0x1cfc4d2848b0776) (w 0x4842a989e50e6a 0x124202ac5f90e8a 0xa5c06789d107a2 0x154005814d0686)) (q (w 0x217c027887714d2 0x27bc0e08003076e 0x1a9401281c30aa6 0x1041eb8533111a) (w 0x1cd439f89a51346 0x1cf449c87450242 0x23543cf80150bf2 0x240400880050012))))) (q (q (q (q (w 0xd5a001c0390036 0x4600c804306b6 0x7a00cc18b0091 0x12344f38153016a) (w 0x2c00c885f04d6 0x16dc008887714d2 0xf5c29985ad0b6a 0x1cd439f89a51346)) (q (w 0x1d2432d8745130e 0x23543cf82f90bf2 0x1bf4228400b9202 0x12407489d1054e) (w 0xc00581c30382 0x10401c88d50036 0xe00a80050012 0xf342b5400b8106))) (q (q (w 0x228430480f68023 0xe00280030016 0xe00180391169 0xadc002803d1119) (w 0x62c421400b8006 0xb34005803d0276 0x22d2001c003000a 0xe0028003007a)) (q (w 0x18ec0018039008d 0x2407b81728007 0x180c12d40058006 0x21bc01488548017) (w 0x2d9200ac9a31196 0x1400180090c02 0x34a001c005013a 0x24192835f002e)))) (q (q (q (w 0x17c0ef40058006 0xc9423a84510336 0x5c4968068802f 0x1340a786c3001e) (w 0x18940b94017864a 0xa00cc0030012 0x18142b9401b8c4a 0xc08b80090036)) (q (w 0x2334540884e803f 0x1e449d8096804b 0x5c008825b0382 0xfcc0b983b50b96) (w 0x7c3128009102e 0x5a409240398006 0x1fc2ed843705fe 0x3c0ef896107ea))) (q (q (w 0xecc0a786c308a2 0x8ac3118325009a 0x2400f862502e6 0xdea01ec0390006) (w 0x42c0ba845114ce 0x92020c2e7008a 0x33c02086af0952 0xf412d833d139a)) (q (w 0x1cf43a489390cb6 0xed4115803900f2 0xfcc40b82b702e6 0x9600480030c4a) (w 0x6c115802d0769 0xc00480250032 0x93a012c0850033 0x13f40a44005800a)))))) (q (q (q (q (q (w 0xf9408180bc805b 0x89421b877714f2 0x1b400881410286 0x188c00b85cb079a) (w 0x129c0be81730456 0xc012862503ae 0x4600c800902e2 0x10dc3bb8ad50121)) (q (w 0x25841e48263027e 0x1b0c228800f03be 0xc9402683b3029e 0x5cc1158623022e) (w 0x18940eb84a702fa 0x240b88003004a 0x45c12780110032 0x45a008c0190006))) (q (q (w 0x640088003000a 0x6b4188877a800b 0xdd41bb805a8023 0xf340738142802f) (w 0x11bc04d40198b96 0x1c2a681a314ee 0x15541dd81c1074e 0x1b6c04f8031086a)) (q (w 0xd84118800e800f 0x33c0e081430792 0x57c1d9813504ca 0x1c0a683431306) (w 0x135c04a80a30002 0x12fc25e85390a6e 0xf5c08b840f0982 0x1d1409087470e7a)))) (q (q (q (w 0x268c4b887490cb6 0x603c873f134a 0xc429e80170bd9 0x1d1439a8095005a) (w 0x1e07987470e12 0x155c007c1c100a5 0x2fc1ce86e30782 0x194c24585490346)) (q (w 0xf5c24180070b36 0x48439a88cb0efe 0x23444d189710e8a 0x1cf449c81cd0e7e) (w 0xedc0a1400780f2 0x16042f280cf0e9e 0xd0c4c183b30a7a 0x45c0a6850102ee))) (q (q (w 0x1d1c384873d1272 0x5e03c87490cb6 0x1a0406e800f0531 0x14f2007c483017e) (w 0x68c00784fd089e 0x5e418986d704fa 0xd9c0008017000e 0x232c3bf83f9022e)) (q (w 0x269446887470e12 0x6446681cd0e7e 0xae41158173076a 0x1e439e893903b6) (w 0x2492000c3f30c46 0x7c40b80010952 0x6c00181170012 0x7045104001800a))))) (q (q (q (q (w 0x23443318abf04b6 0x542548405109e 0x1cfc3a289a5130e 0x4a431180e90bf2) (w 0x4115817307e6 0x1415c800903b6 0x42000c01b0006 0x1322003c9710e2a)) (q (w 0x344077400f8356 0x3c34e81f30382 0xf340ee81ab04d6 0x5f40d0802700da) (w 0x282007c181094e 0x41401180d50226 0x464d1854b0a92 0xecc00885970095))) (q (q (w 0x26945348117029a 0x841f884c48023 0x1dec13e81a5022a 0x4e1868012802b) (w 0x166c0ad86830029 0x4c13e80b3020a 0xd421584fd06c2 0x25c434584d50022)) (q (w 0x2694534807b1346 0x23c08b82b90c12 0xec30281990c12 0x5c408b81bf0306) (w 0xa40ee401182d6 0xae44d180110316 0x5c40b9822b0342 0x374043401183ae)))) (q (q (q (w 0x105423d83ef0166 0x56c3408659074a 0x2fc38b8713012a 0xd407980cb00e6) (w 0x19e4262401389aa 0x3ac082838f0e1e 0x179c0ab80d50aa6 0x260c29e82970bca)) (q (w 0x135428081770686 0x1c7438386cf0d6e 0x50c1cc8490802b 0xedc14b80cf002f) (w 0x154c2f680ef06ea 0x4c27e85b50a7a 0x13540df801501e6 0x1c7438386b7022e))) (q (q (w 0x1e003807b0e62 0x14f42f385e501d5 0x11ec2618111073e 0xdfc3588659026e) (w 0x5e405b831314d2 0xae40c1803b000e 0x5ac08b84d5037e 0x5a003c7070d9e)) (q (w 0x7cc07781c102c6 0x7740f681ab04d6 0x1a74003818b01d2 0xae40c0800f0022) (w 0x12ac0b9822b0342 0x5c4253817d0926 0x6c000862303ae 0x600180050012)))))))) (q (q (q (q (q (w 0x3d442740038c7e 0x29ec3018ad31122 0x2ce2002c87f119a 0x1e467886901ea) (w 0xaa004c74b01c1 0x854150400f8006 0x34141892d00ce 0x87c1fb400d8002)) (q (w 0x34008c001063e 0x461438010801b 0x24ac337896500ed 0xad411540138002) (w 0xfa444b40158006 0x418f821e802f 0xa0c05880668033 0x24b400081f90432))) (q (q (w 0x6c25480048037 0x430080110032 0x3d2002c00313ea 0x430080510952) (w 0xed2008c00313ea 0x21c200cc037173e 0x18442ff8597100e 0xc7c0e88601050e)) (q (w 0x12a4003401b8002 0x1cfc4d184cf0036 0x4400c80010fae 0x1400a80030002) (w 0x1c0028b3e800f 0x1400584c7000b 0x1aac08e40058006 0x1e000834d063e)))) (q (q (q (w 0x1dac1328a4503f1 0x2ae42c5838911fa 0x41a6831f05b2 0x12dc503883c8017) (w 0x1cd400581d1005e 0x17e439f87451346 0x1b0400389f5031e 0x2e00180050002)) (q (w 0x2a42c581bd0441 0x2c15480090023 0x1b040c78acf000e 0xc000831f069a) (w 0x2b3a003c4c7000a 0xd34360818f0022 0x58400082d9063e 0xc003822a8013))) (q (q (w 0xd343558164800f 0x2e3008001063e 0x96a008c005098e 0x4400180050016) (w 0xb6c071400b8c06 0x1c00280030002 0x4a003c00b02c2 0x5c000834d007e)) (q (w 0x46000836d0366 0x4e000834d159d 0xc008859f002e 0x14000800706da) (w 0xa7c01940118c06 0xcbc00284af07ee 0xa9412f40158002 0x2ec0dc80650b26))))) (q (q (q (w 0x106c37c40178b3e 0x167c00b81b50b26 0x146c49683f7002a 0x2af41978003095e) (w 0x44002800106da 0xc0044011800e 0x582004c0050022 0x24009c59f0026)) (q (w 0x14003800106da 0x7400940098022 0x441b68003076a 0xcbc00280090a36) (w 0x2cfa002c001000e 0x2d92002c0050016 0xe0028003001e 0xe00186270001))) (q (w 0x11c300800d0149 0x1600180010c4e 0x400286270181 0x18f400040038006) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  intro h44 h50 h52 h58 h59 h61 h64 h105 h114 h122 h123 h126 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2156026 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3991,(R u1 Z6 1),(R u1 Z6 1)⟩,Z990,Z1895,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u71 Z311 71),Z4067,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1294 u25 25) u58 58),(R (R Z2169 u108 108) u122 122),Z3425⟩,⟨⟨Z556,Z4157,Z556,Z556⟩,Z1462,Z2386,Z3750⟩,⟨Z769,(R u128 Z1620 128),(R Z2697 u114 114),Z3918⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4009,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1053 u69 69),(R u70 Z1946 70),(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4089,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1371 u89 89) u123 123),(R u44 Z2231 44),Z3512⟩,⟨Z618,Z1512,Z2419,Z3789⟩,⟨(R (R Z840 u89 89) u113 113),(R u50 Z1705 50),(R u126 Z2781 126),Z3938⟩⟩,⟨⟨⟨Z141,Z4029,Z141,Z141⟩,Z1105,(R u71 Z1999 71),(R u128 Z3307 128)⟩,⟨⟨Z459,Z4108,Z459,Z459⟩,Z1387,(R u61 Z2286 61),Z3591⟩,⟨(R u70 Z670 70),Z1539,(R u128 Z2469 128),Z3860⟩,⟨Z898,Z1768,Z2824,Z3955⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4048,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),Z2061,Z3353⟩,⟨⟨Z503,Z4129,Z503,Z503⟩,Z1411,(R u126 Z2361 126),Z3644⟩,⟨(R u71 Z714 71),Z1575,Z2639,Z3902⟩,⟨Z939,Z1841,Z2859,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3995,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,Z1905,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z315,Z4073,Z315,Z315⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2196 u41 41) u59 59),Z3454⟩,⟨⟨(R Z577 u108 108),Z4162,(R Z577 u108 108),(R Z577 u108 108)⟩,(R (R Z1479 u89 89) u125 125),Z2399,Z3762⟩,⟨Z778,Z1634,Z2730,Z3922⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4015,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1073 6),Z1952,(R u128 Z3295 128)⟩,⟨⟨(R u65 Z405 65),Z4093,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1375,(R u44 Z2235 44),Z3524⟩,⟨(R Z628 u69 69),(R u126 Z1517 126),Z2427,Z3817⟩,⟨(R u50 Z858 50),Z1720,(R u126 Z2788 126),Z3943⟩⟩,⟨⟨⟨Z190,Z4034,Z190,Z190⟩,(R u7 Z1127 7),(R u71 Z2004 71),Z3318⟩,⟨⟨Z468,Z4114,Z468,Z468⟩,Z1392,(R u105 Z2309 105),Z3603⟩,⟨(R u70 Z679 70),Z1544,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3864⟩,⟨Z907,Z1777,Z2837,Z3959⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4052,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1178,(R u121 (R u105 Z2098 105) 121),Z3376⟩,⟨⟨Z510,Z4135,Z510,Z510⟩,Z1416,Z2366,Z3674⟩,⟨(R u71 Z726 71),Z1582,(R Z2645 u123 123),Z3906⟩,⟨Z948,(R Z1849 u108 108),(R (R Z2880 u52 52) u64 64),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3999,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1035,(R u6 Z1924 6),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4079,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1321 u122 122),(R (R Z2221 u108 108) u123 123),Z3491⟩,⟨Z587,Z1492,Z2410,Z3776⟩,⟨Z789,(R u65 Z1670 65),(R Z2750 u125 125),Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4019,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1089 70),(R u7 Z1976 7),(R u128 Z3299 128)⟩,⟨⟨Z424,Z4098,Z424,Z424⟩,Z1379,(R u44 Z2239 44),Z3569⟩,⟨(R u6 Z644 6),(R u126 Z1522 126),Z2434,Z3827⟩,⟨Z872,(R Z1743 u114 114),Z2808,Z3947⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4038,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1142 71),Z2025,Z3328⟩,⟨⟨Z480,Z4119,Z480,Z480⟩,Z1402,(R Z2326 u125 125),Z3616⟩,⟨(R u7 Z691 7),Z1563,Z2594,Z3880⟩,⟨Z925,Z1789,Z2846,Z3963⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4058,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1207,(R u121 (R u105 Z2106 105) 121),Z3384⟩,⟨⟨Z521,Z4141,Z521,Z521⟩,Z1420,(R u126 Z2371 126),Z3696⟩,⟨(R u71 Z732 71),Z1587,Z2681,Z3910⟩,⟨Z952,Z1863,(R u128 Z2890 128),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4005,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1043,(R u70 Z1938 70),(R u128 Z3245 128)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4084,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1346 u25 25) u59 59),(R u44 Z2227 44),Z3506⟩,⟨Z607,Z1508,Z2414,Z3783⟩,⟨(R u1 Z798 1),(R u105 (R u65 Z1681 65) 105),(R u50 Z2754 50),Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4023,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1097 70),(R u71 Z1991 71),(R u128 (R u126 Z3303 126) 128)⟩,⟨⟨Z443,Z4103,Z443,Z443⟩,Z1383,(R u44 Z2243 44),Z3575⟩,⟨(R u70 Z661 70),Z1528,(R u44 Z2448 44),Z3832⟩,⟨(R Z894 u114 114),Z1754,Z2814,Z3951⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4043,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1150 71),Z2042,Z3337⟩,⟨⟨Z493,Z4124,Z493,Z493⟩,Z1406,(R Z2353 u62 62),Z3632⟩,⟨(R u7 Z701 7),Z1567,(R (R Z2619 u52 52) u59 59),Z3886⟩,⟨Z931,Z1812,Z2853,Z3969⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4063,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1269,(R u44 Z2132 44),Z3410⟩,⟨⟨Z527,Z4146,Z527,Z527⟩,Z1428,Z2382,Z3722⟩,⟨Z755,(R Z1609 u64 64),Z2692,Z3914⟩,⟨(R Z976 u52 52),Z1884,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3992,(R u1 Z15 1),(R u1 Z15 1)⟩,Z992,(R Z1900 u69 69),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u71 Z312 71),Z4068,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1295 u58 58),Z2170,Z3441⟩,⟨⟨Z561,Z4158,Z561,Z561⟩,(R (R Z1476 u89 89) u125 125),Z2388,Z3756⟩,⟨Z771,(R u128 Z1623 128),(R Z2699 u114 114),Z3919⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4010,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1063 6),(R u70 Z1947 70),(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R u65 Z396 65),Z4090,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1372 u89 89) u123 123),(R u44 Z2232 44),Z3515⟩,⟨Z622,Z1513,Z2422,Z3791⟩,⟨Z845,(R u50 Z1707 50),Z2782,Z3940⟩⟩,⟨⟨⟨Z163,Z4031,Z163,Z163⟩,Z1110,(R u71 Z2000 71),(R u128 Z3310 128)⟩,⟨⟨Z460,Z4110,Z460,Z460⟩,Z1388,(R u61 Z2292 61),Z3598⟩,⟨(R u70 Z673 70),Z1540,(R u128 Z2481 128),Z3861⟩,⟨Z902,Z1773,Z2832,Z3956⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4049,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,Z2062,Z3372⟩,⟨⟨Z504,Z4131,Z504,Z504⟩,Z1412,Z2362,Z3645⟩,⟨(R u71 Z717 71),Z1576,(R (R Z2641 u113 113) u123 123),Z3903⟩,⟨Z942,(R Z1846 u108 108),Z2863,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3996,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1002,(R u6 Z1918 6),(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4074,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1318 u89 89) u122 122),(R u105 Z2209 105),Z3456⟩,⟨⟨(R Z578 u108 108),Z4164,(R Z578 u108 108),(R Z578 u108 108)⟩,(R (R Z1480 u89 89) u125 125),Z2401,Z3763⟩,⟨Z784,Z1640,Z2736,Z3923⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4016,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1074 6),Z1958,(R u128 Z3296 128)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z4094,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1376,(R u44 Z2236 44),Z3564⟩,⟨(R Z631 u69 69),Z1518,Z2430,Z3823⟩,⟨(R u50 Z860 50),Z1721,(R Z2802 u114 114),Z3944⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4035,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1129 7),Z2005,Z3319⟩,⟨⟨Z469,Z4115,Z469,Z469⟩,Z1393,Z2311,Z3613⟩,⟨Z682,Z1547,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3866⟩,⟨Z913,Z1778,Z2843,Z3960⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4053,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1181,(R u121 (R u105 Z2100 105) 121),Z3378⟩,⟨⟨Z513,Z4136,Z513,Z513⟩,Z1417,(R u126 Z2367 126),Z3680⟩,⟨(R u71 Z727 71),Z1583,(R (R Z2646 u113 113) u123 123),Z3907⟩,⟨Z949,(R Z1850 u108 108),(R (R Z2881 u52 52) u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1037,(R u6 Z1925 6),Z3211⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4080,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1322,(R u44 Z2224 44),Z3495⟩,⟨Z593,Z1493,Z2411,Z3778⟩,⟨Z791,(R u65 Z1673 65),(R (R Z2751 u113 113) u125 125),Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4020,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1091 70),(R u7 Z1977 7),(R u128 Z3300 128)⟩,⟨⟨Z431,Z4099,Z431,Z431⟩,Z1380,(R u44 Z2240 44),Z3570⟩,⟨(R u6 Z647 6),(R u126 Z1523 126),Z2435,Z3828⟩,⟨Z873,(R Z1744 u114 114),Z2811,Z3948⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4039,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1144 71),Z2028,Z3331⟩,⟨⟨Z484,Z4120,Z484,Z484⟩,Z1403,Z2329,Z3617⟩,⟨(R u7 Z694 7),Z1564,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3881⟩,⟨Z926,Z1794,Z2847,Z3964⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4059,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1212,(R u121 (R u105 Z2107 105) 121),Z3385⟩,⟨⟨Z522,Z4142,Z522,Z522⟩,Z1421,(R u126 Z2372 126),Z3708⟩,⟨Z735,Z1589,Z2682,Z3911⟩,⟨(R Z973 u52 52),Z1880,(R u128 Z2896 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1045,(R u70 Z1940 70),(R u128 Z3246 128)⟩,⟨⟨Z368,Z4085,Z368,Z368⟩,Z1354,(R u44 Z2228 44),Z3508⟩,⟨Z609,Z1509,Z2415,Z3784⟩,⟨(R u65 Z821 65),Z1693,(R u50 Z2765 50),Z3933⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4024,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1100 70),(R u71 Z1993 71),(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z450,Z4104,Z450,Z450⟩,Z1384,Z2276,Z3577⟩,⟨(R u70 Z664 70),Z1534,(R u44 Z2453 44),Z3854⟩,⟨(R Z895 u114 114),Z1758,Z2815,Z3952⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4044,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1152 71),Z2048,Z3339⟩,⟨⟨Z495,Z4126,Z495,Z495⟩,Z1407,(R u126 Z2358 126),Z3635⟩,⟨(R u7 Z703 7),Z1571,Z2626,Z3896⟩,⟨Z933,Z1828,Z2854,Z3970⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4064,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1291 u25 25) u58 58),(R (R Z2142 u41 41) u58 58),Z3413⟩,⟨⟨Z528,Z4153,Z528,Z528⟩,(R Z1449 u25 25),Z2383,Z3733⟩,⟨Z758,(R Z1610 u64 64),Z2693,Z3915⟩,⟨(R Z977 u52 52),Z1886,(R u128 Z3096 128),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3993,(R u1 Z17 1),(R u1 Z17 1)⟩,Z998,(R Z1901 u69 69),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u71 Z313 71),Z4069,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1307,(R u44 Z2175 44),Z3445⟩,⟨⟨Z564,Z4159,Z564,Z564⟩,(R (R Z1477 u89 89) u125 125),Z2390,Z3757⟩,⟨Z772,(R u128 Z1628 128),Z2700,Z3920⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4013,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1069 6),(R u70 Z1949 70),(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R u65 Z399 65),Z4091,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1373 u123 123),(R u44 Z2233 44),Z3517⟩,⟨Z625,(R u126 Z1514 126),Z2424,Z3792⟩,⟨(R u50 Z854 50),(R u50 Z1710 50),Z2783,Z3941⟩⟩,⟨⟨⟨Z187,Z4032,Z187,Z187⟩,(R u7 Z1116 7),(R u71 Z2002 71),(R u128 Z3315 128)⟩,⟨⟨Z463,Z4112,Z463,Z463⟩,Z1390,(R Z2298 u41 41),Z3599⟩,⟨(R u70 Z676 70),Z1541,(R Z2483 u108 108),Z3862⟩,⟨Z903,Z1774,Z2833,Z3957⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4050,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,(R u121 (R u105 Z2093 105) 121),Z3373⟩,⟨⟨Z506,Z4132,Z506,Z506⟩,Z1413,(R u126 Z2363 126),Z3649⟩,⟨(R u71 Z720 71),Z1578,(R (R Z2642 u113 113) u123 123),Z3904⟩,⟨Z945,(R Z1847 u108 108),Z2869,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3997,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1003,(R u6 Z1921 6),(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4076,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1319 u89 89) u122 122),(R u105 Z2211 105),Z3465⟩,⟨⟨(R Z579 u108 108),Z4166,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1481,Z2404,Z3764⟩,⟨Z786,(R u1 Z1644 1),(R (R Z2747 u113 113) u125 125),Z3924⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4017,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1077 6),(R u7 Z1965 7),(R u128 Z3297 128)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z4096,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1377,(R u44 Z2237 44),Z3566⟩,⟨Z633,Z1519,Z2432,Z3825⟩,⟨(R u50 Z863 50),Z1730,Z2806,Z3945⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4036,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1130 7),Z2011,Z3320⟩,⟨⟨Z472,Z4117,Z472,Z472⟩,Z1394,(R u105 Z2315 105),Z3614⟩,⟨Z686,Z1561,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3868⟩,⟨Z916,Z1780,Z2844,Z3961⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4054,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1194,(R u121 (R u105 Z2102 105) 121),Z3380⟩,⟨⟨Z516,Z4137,Z516,Z516⟩,Z1418,Z2368,Z3689⟩,⟨(R u71 Z729 71),Z1584,Z2679,Z3908⟩,⟨Z950,(R Z1851 u108 108),(R (R Z2884 u52 52) u64 64),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,Z1926,(R u61 Z3226 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4081,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1344 u25 25) u59 59),(R u44 Z2225 44),Z3498⟩,⟨(R Z601 u5 5),(R Z1505 u62 62),Z2412,Z3780⟩,⟨Z792,(R u105 (R u65 Z1675 65) 105),(R (R Z2752 u113 113) u125 125),Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4021,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1093 70),Z1979,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨Z437,Z4101,Z437,Z437⟩,Z1381,(R u44 Z2241 44),Z3572⟩,⟨(R u6 Z650 6),(R u126 Z1525 126),Z2444,Z3829⟩,⟨Z876,(R Z1745 u114 114),Z2812,Z3949⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4040,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1146 71),Z2033,Z3333⟩,⟨⟨Z486,Z4122,Z486,Z486⟩,Z1404,Z2330,Z3619⟩,⟨(R u7 Z695 7),Z1565,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3883⟩,⟨Z928,Z1798,Z2849,Z3967⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4060,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1213,(R u121 (R u105 Z2109 105) 121),Z3390⟩,⟨⟨Z524,Z4143,Z524,Z524⟩,Z1426,(R u126 Z2374 126),Z3713⟩,⟨Z739,Z1595,Z2683,Z3912⟩,⟨(R Z974 u52 52),Z1881,Z2908,Z3985⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,Z1048,(R u70 Z1941 70),(R u128 Z3247 128)⟩,⟨⟨(R u1 Z370 1),Z4086,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1365,(R u44 Z2229 44),Z3509⟩,⟨Z612,Z1510,Z2416,Z3786⟩,⟨(R u65 Z824 65),(R u50 Z1699 50),(R u50 Z2766 50),Z3934⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4027,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1102 70),(R u71 Z1994 71),(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨Z454,Z4105,Z454,Z454⟩,Z1385,(R u61 Z2279 61),Z3578⟩,⟨(R u70 Z667 70),Z1535,(R Z2459 u64 64),Z3858⟩,⟨(R Z896 u114 114),Z1760,Z2817,Z3953⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4045,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1153 71),Z2049,Z3341⟩,⟨⟨Z496,Z4127,Z496,Z496⟩,Z1409,Z2359,Z3641⟩,⟨(R u7 Z704 7),Z1572,Z2627,Z3897⟩,⟨Z935,Z1831,Z2856,Z3971⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4065,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1292 u25 25) u58 58),(R u105 Z2150 105),Z3415⟩,⟨⟨Z554,Z4154,Z554,Z554⟩,Z1456,Z2384,Z3735⟩,⟨Z761,(R Z1612 u64 64),(R Z2694 u114 114),Z3916⟩,⟨Z981,Z1890,(R (R (R Z3102 u108 108) u122 122) u123 123),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3994,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1000,(R Z1904 u69 69),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4072,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1312,Z2188,Z3446⟩,⟨⟨(R Z575 u108 108),Z4161,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1478 u125 125),Z2394,Z3759⟩,⟨Z777,(R u128 Z1633 128),Z2729,Z3921⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4014,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1071 6),(R u70 Z1950 70),(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z4092,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R (R Z1374 u89 89) u123 123),(R u44 Z2234 44),Z3521⟩,⟨(R Z627 u69 69),(R u126 Z1516 126),Z2425,Z3810⟩,⟨Z856,Z1715,(R u126 Z2787 126),Z3942⟩⟩,⟨⟨⟨Z188,Z4033,Z188,Z188⟩,(R u7 Z1120 7),(R u71 Z2003 71),Z3317⟩,⟨⟨Z466,Z4113,Z466,Z466⟩,Z1391,(R u105 Z2307 105),Z3602⟩,⟨(R u70 Z677 70),Z1543,(R u50 Z2560 50),Z3863⟩,⟨Z905,Z1775,Z2835,Z3958⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4051,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1172,(R u121 (R u105 Z2096 105) 121),Z3375⟩,⟨⟨Z507,Z4134,Z507,Z507⟩,Z1415,(R u126 Z2365 126),Z3651⟩,⟨(R u71 Z723 71),Z1579,(R (R Z2644 u113 113) u123 123),Z3905⟩,⟨Z947,Z1848,Z2875,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1027 u5 5),(R u6 Z1923 6),(R u128 (R u126 Z3200 126) 128)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4077,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1320 u89 89) u122 122),Z2214,Z3470⟩,⟨Z580,Z1482,Z2409,Z3775⟩,⟨Z787,(R u1 Z1653 1),(R (R Z2748 u113 113) u125 125),Z3927⟩⟩,⟨⟨⟨Z88,Z4018,Z88,Z88⟩,(R u70 Z1086 70),(R u7 Z1967 7),(R u128 Z3298 128)⟩,⟨⟨Z421,Z4097,Z421,Z421⟩,Z1378,(R u44 Z2238 44),Z3568⟩,⟨(R u6 Z638 6),(R u126 Z1520 126),Z2433,Z3826⟩,⟨Z866,(R Z1742 u114 114),Z2807,Z3946⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4037,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1139 71),Z2019,Z3321⟩,⟨⟨Z474,Z4118,Z474,Z474⟩,Z1395,(R u105 Z2320 105),Z3615⟩,⟨(R u7 Z688 7),Z1562,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3875⟩,⟨Z919,Z1786,Z2845,Z3962⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4055,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1200,(R u121 (R u105 Z2104 105) 121),Z3382⟩,⟨⟨Z519,Z4139,Z519,Z519⟩,Z1419,(R u126 Z2369 126),Z3691⟩,⟨(R u71 Z730 71),Z1585,Z2680,Z3909⟩,⟨Z951,Z1857,(R (R Z2885 u52 52) u64 64),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R u70 Z1935 70),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4082,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1345 u25 25) u59 59),(R u44 Z2226 44),Z3501⟩,⟨(R Z602 u5 5),(R Z1506 u62 62),Z2413,Z3782⟩,⟨(R u1 Z795 1),(R u65 Z1679 65),Z2753,Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4022,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1095 70),(R u71 Z1988 71),(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨Z440,Z4102,Z440,Z440⟩,Z1382,(R u44 Z2242 44),Z3574⟩,⟨Z656,(R u126 Z1526 126),(R u44 Z2446 44),Z3830⟩,⟨Z882,Z1746,Z2813,Z3950⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4042,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1148 71),Z2038,Z3335⟩,⟨⟨Z490,Z4123,Z490,Z490⟩,Z1405,Z2333,Z3620⟩,⟨(R u7 Z697 7),Z1566,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3884⟩,⟨Z929,Z1799,Z2850,Z3968⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4062,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1214,Z2117,Z3403⟩,⟨⟨Z526,Z4144,Z526,Z526⟩,Z1427,Z2377,Z3721⟩,⟨Z749,Z1601,Z2690,Z3913⟩,⟨(R Z975 u52 52),Z1883,Z3052,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4008,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1051 u69 69),(R u70 Z1944 70),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z373 1),Z4087,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1370 u89 89) u123 123),(R u44 Z2230 44),Z3510⟩,⟨Z616,(R u126 Z1511 126),Z2418,Z3787⟩,⟨(R u65 Z830 65),(R u50 Z1701 50),(R Z2777 u62 62),Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4028,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1103 70),(R u71 Z1997 71),(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨Z457,Z4107,Z457,Z457⟩,Z1386,(R u61 Z2284 61),Z3579⟩,⟨(R u70 Z668 70),Z1538,(R u128 Z2464 128),Z3859⟩,⟨(R Z897 u114 114),Z1763,Z2823,Z3954⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4047,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1155 71),Z2054,Z3352⟩,⟨⟨Z501,Z4128,Z501,Z501⟩,Z1410,Z2360,Z3642⟩,⟨Z709,Z1573,Z2630,Z3901⟩,⟨Z937,Z1837,Z2857,Z3972⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4066,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1293 u25 25) u58 58),Z2161,Z3424⟩,⟨⟨Z555,Z4155,Z555,Z555⟩,Z1457,Z2385,Z3749⟩,⟨Z768,(R Z1613 u64 64),(R Z2695 u114 114),Z3917⟩,⟨Z984,Z1892,(R u61 (R u57 Z3116 57) 61),Z3990⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
