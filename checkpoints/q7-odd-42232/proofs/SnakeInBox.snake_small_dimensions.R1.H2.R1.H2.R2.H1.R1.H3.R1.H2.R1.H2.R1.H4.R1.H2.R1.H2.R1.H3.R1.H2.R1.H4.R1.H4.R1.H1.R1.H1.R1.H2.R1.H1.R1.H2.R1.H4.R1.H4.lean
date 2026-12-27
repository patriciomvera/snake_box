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
private def s2473764 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 119858847760436) (lf 286739) (lf 286739)) (lf 8560118005452542083208) (lf 981897982156300482) (lf 62129856929839)) (node (node (lf 1695903) (lf 131956831289446) (lf 1695903) (lf 1695903)) (lf 1080961229026328720) (lf 120960574849172) (lf 3195139)) (node (lf 31338296188951) (lf 33539064487979) (lf 123709890928845) (lf 1187845)) (node (lf 6644080675) (lf 32989107322912) (lf 7248314404) (lf 16912449543))) (node (node (node (lf 303109) (lf 16644489270) (lf 303109) (lf 303109)) (lf 3020251173) (lf 8707854109071898132676) (lf 1076488969238724782)) (node (lf 5570207763) (lf 270246767524986900) (lf 15101255833) (lf 3211535)) (node (lf 120407194837147) (lf 33539064504349) (lf 53332690001999) (lf 14228168788)) (node (lf 3557105701) (lf 46734412161093) (lf 132506789404873) (lf 14362001425))) (node (node (node (lf 40134926082057) (lf 126457259802696) (lf 40134926082057) (lf 40134926082057)) (lf 15906218149) (lf 62127843434569) (lf 811091)) (node (lf 46732801155093) (lf 279253966913847318) (lf 1794139) (lf 3309861)) (node (lf 12684861595) (lf 139100905971885) (lf 1004422578034032798) (lf 16912523388)) (node (lf 56628540203047) (lf 47834057990211) (lf 495455339820105802) (lf 92369177608216))) (node (node (node (lf 1679517) (lf 128657222615126) (lf 1679517) (lf 1679517)) (lf 12819226791) (lf 5704933443) (lf 68726792364093)) (node (lf 47830836371475) (lf 3825639449) (lf 68725718605909) (lf 3342663)) (node (lf 12819095703) (lf 34638576148511) (lf 843875) (lf 14227767303)) (node (lf 252227970163589156) (lf 43985364631620) (lf 7584194605) (lf 102265856147496)))) (node (node (node (node (lf 1335429) (lf 131953475846196) (lf 1335429) (lf 1335429)) (lf 32438747504683) (lf 6241787981) (lf 7584211023)) (node (node (lf 139273) (lf 16644915306) (lf 139273) (lf 139273)) (lf 3557187603) (lf 47834259308566) (lf 3293443)) (node (lf 252219172996694024) (lf 279256166205636650) (lf 139103322218653) (lf 10201636888)) (node (lf 6644129827) (lf 5033746499) (lf 495452590436827174) (lf 11274616849))) (node (node (node (lf 1351813) (lf 117660227125306) (lf 1351813) (lf 1351813)) (lf 7315267629) (lf 5302214727) (lf 62129789829168)) (node (lf 3422773267) (lf 103916265447589) (lf 15101239497) (lf 3227925)) (node (lf 1286173) (lf 4094074925) (lf 6510338079) (lf 14630821978)) (node (lf 99517413499043) (lf 97926090784102505085681668) (lf 128108608430249) (lf 15033171985))) (node (node (node (lf 7379382255801213173892) (lf 138551887888456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 62128917192777) (lf 17249018089)) (node (lf 83418980840616371454885892) (lf 104465954168998) (lf 50033349713947) (lf 3309863)) (node (lf 14832345237) (lf 1135011022429913244) (lf 53332622934048) (lf 10200743943)) (node (lf 100616656707747) (lf 98531217785703672605851654) (lf 1071986469458493610) (lf 109961363914776))) (node (node (node (lf 385041) (lf 123159932829786) (lf 385041) (lf 385041)) (lf 3288719401) (lf 5839151123) (lf 68726725247036)) (node (lf 84023517438318590189256710) (lf 101717107974313) (lf 53332555767885) (lf 3178833)) (node (lf 1318945) (lf 4228309023) (lf 7181492323) (lf 14630469639)) (node (lf 252227970163572744) (lf 14027399367) (lf 8389500973) (lf 119858042454056)))) (node (node (node (node (lf 1597575) (lf 109963377180726) (lf 1597575) (lf 1597575)) (lf 58827831894059) (lf 7315628109) (lf 7449960527)) (node (node (lf 1187977) (lf 16913465468) (lf 1187977) (lf 1187977)) (lf 3959840803) (lf 122609976533143) (lf 3227913)) (node (lf 12416458905) (lf 279255615845777434) (lf 9298167940976811278492) (lf 12080685108)) (node (lf 11476983971) (lf 13356277955) (lf 131407277777063) (lf 12214255633))) (node (node (node (lf 188423) (lf 128655343566906) (lf 188423) (lf 188423)) (lf 3984766962290204688420) (lf 16040730831) (lf 132507192107217)) (node (lf 10403094675) (lf 103366442524836) (lf 14295834777) (lf 3211543)) (node (lf 2214830101) (lf 8389107741) (lf 6376054863) (lf 15436128358)) (node (lf 1368103) (lf 954875284410613892) (lf 136904835670185) (lf 15704342545))) (node (node (node (lf 630801) (lf 126458065109076) (lf 630801) (lf 630801)) (lf 4228243495) (lf 132506252353743) (lf 2072811)) (node (lf 117110136348821) (lf 104465886920854) (lf 423388398255423514) (lf 3260715)) (node (lf 2080595991) (lf 4228341791) (lf 15101321437) (lf 12080021511)) (node (lf 127005338427555) (lf 127007486173379) (lf 62129722712109) (lf 123155503644696))) (node (node (node (lf 9961593105864873607174) (lf 16644784218) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695672361) (lf 1744981) (lf 141304224751841)) (node (lf 118209782145171) (lf 136901614297257) (lf 68725987057693) (lf 3277149)) (node (lf 2214830105) (lf 105015844192414) (lf 7315677253) (lf 15435874311)) (node (lf 101716705222823) (lf 1663051) (lf 139104396091597) (lf 131952670539816)))) (node (node (node (node (lf 873787397950718084) (lf 123157516910646) (lf 873787397950718084) (lf 873787397950718084)) (lf 837765199746654370) (lf 14832771277) (lf 132507192090855)) (node (lf 1204243) (lf 33538661834789) (lf 16711868629) (lf 3260685)) (node (lf 50031738740763) (lf 4094124077) (lf 53332690034775) (lf 12483338298)) (node (lf 2751766563) (lf 1613893) (lf 127558852591782) (lf 13422362641))) (node (node (node (lf 1237127) (lf 116561655005256) (lf 1237127) (lf 1237127)) (lf 11879686309) (lf 16040714439) (lf 8892402629997261095088)) (node (lf 46730922074131) (lf 1499191) (lf 16711950489) (lf 3277083)) (node (lf 6241361941) (lf 103916399665309) (lf 123710025195679) (lf 16107217008)) (node (lf 56628003282983) (lf 56629748359235) (lf 61030211084363) (lf 2031633))) (node (node (node (lf 1417361) (lf 138552693194836) (lf 1417361) (lf 1417361)) (lf 12819243183) (lf 8265082710607389065360) (lf 1925307)) (node (lf 47830433718291) (lf 3825655849) (lf 53332555817037) (lf 3350935)) (node (lf 10805829783) (lf 516151) (lf 17248821469) (lf 12482723847)) (node (lf 8486285992611741450374) (lf 8486430125394151096454) (lf 68726792478797) (lf 16644243480))) (node (node (node (lf 1302663) (lf 131956428636256) (lf 1302663) (lf 1302663)) (lf 97318524526761) (lf 46734747664404) (lf 141304157569248)) (node (lf 1253401) (lf 136901614182553) (lf 139103322218715) (lf 3187075)) (node (lf 123705863954589) (lf 34088887451696) (lf 7248560196) (lf 16107044871)) (node (lf 128105521225897) (lf 12175256455500821782594) (lf 1135037413930401964) (lf 102266661453876))))) (node (node (node (node (node (lf 548899) (lf 123157382692916) (lf 548899) (lf 548899)) (lf 8560118009301034123400) (lf 1053955576194228418) (lf 7584211047)) (node (node (lf 1695919) (lf 16644882534) (lf 1695919) (lf 1695919)) (lf 3691421747) (lf 1761367) (lf 3219847)) (node (lf 144128933447761928) (lf 33539064487963) (lf 139103322218709) (lf 1089553)) (node (lf 2886000675) (lf 1597507) (lf 1892455) (lf 16912539772))) (node (node (node (lf 565253) (lf 138550679928886) (lf 565253) (lf 565253)) (lf 7315234859) (lf 1695823) (lf 1974385)) (node (lf 1812127763) (lf 252230719546621972) (lf 16711868617) (lf 3244303)) (node (lf 837756402579759250) (lf 68723570860085) (lf 6510338135) (lf 14362001413)) (node (lf 3557138469) (lf 5167980613) (lf 132506789404841) (lf 14362484822))) (node (node (node (lf 79790579942186610048679940) (lf 128656283091016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433647) (lf 62128917192783) (lf 811059)) (node (lf 46732801187861) (lf 279253416822489110) (lf 51133398278219) (lf 3326245)) (node (lf 10805813397) (lf 139100905971869) (lf 1843297) (lf 1187847)) (node (lf 88858040197222780681601030) (lf 56630687883331) (lf 495455339820105770) (lf 98966247473176))) (node (node (node (lf 1679533) (lf 131955757547606) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 5704933395) (lf 8389492828)) (node (lf 47832446984211) (lf 31339638497305) (lf 51133398294557) (lf 3162443)) (node (lf 14966579351) (lf 4228341815) (lf 876643) (lf 14228185172)) (node (lf 216195324652584968) (lf 40136872591368) (lf 68727060930637) (lf 109962437656616)))) (node (node (node (node (lf 1597573) (lf 16644472884) (lf 1597573) (lf 1597573)) (lf 58827026571307) (lf 7315529805) (lf 7584210991)) (node (node (lf 270353) (lf 138554169589866) (lf 270353) (lf 270353)) (lf 3959873587) (lf 51682885550102) (lf 3326211)) (node (lf 252219172996677640) (lf 279256166205636634) (lf 139103053717709) (lf 11274616837)) (node (lf 3615787041520735256611) (lf 6644359235) (lf 56631426072614) (lf 11275477032))) (node (node (node (lf 1613957) (lf 119859250413626) (lf 1613957) (lf 1613957)) (lf 4094009381) (lf 7449862223) (lf 508967238280806448)) (node (lf 5570256915) (lf 103916265447573) (lf 16711950549) (lf 3277077)) (node (lf 2214830107) (lf 4094074909) (lf 52232909938767) (lf 15033171973)) (node (lf 99517413531813) (lf 117111747289283) (lf 136905372803273) (lf 15033573472))) (node (node (node (lf 7379454313395251101828) (lf 117661971955796) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 101553310987325458780586000) (lf 17249018041)) (node (lf 83418980840616371656237060) (lf 104465954168982) (lf 423388948615282762) (lf 3162411)) (node (lf 14832607389) (lf 1135011022429847708) (lf 436900847076114464) (lf 10201653272)) (node (lf 127004935774371) (lf 127007486189767) (lf 1941613) (lf 116558433779736))) (node (node (node (lf 647185) (lf 126458467762266) (lf 647185) (lf 647185)) (lf 62125695688745) (lf 6107586627) (lf 16980484285)) (node (lf 100615985504407) (lf 101717107974297) (lf 68725987057749) (lf 3211601)) (node (lf 2214846489) (lf 105015911309487) (lf 6913024067) (lf 14630838362)) (node (lf 97318121824421) (lf 13490512009) (lf 139104396091627) (lf 123156577386536)))) (node (node (node (node (lf 1335443) (lf 116560447045686) (lf 1335443) (lf 1335443)) (lf 58827831861283) (lf 14027432139) (lf 7449960495)) (node (lf 1319057) (lf 3959840787) (lf 122060220711062) (lf 3178765)) (node (lf 6789122479188201341064) (lf 855787295844155546) (lf 9298154428528259072156) (lf 12214255621)) (node (lf 93469629776035) (lf 13624713411) (lf 130857454854342) (lf 12215001142))) (node (node (node (lf 319495) (lf 131953878499386) (lf 319495) (lf 319495)) (lf 11879686315) (lf 13893198023) (lf 132507192074417)) (node (lf 84672462880915) (lf 103366442524820) (lf 16711852185) (lf 3162395)) (node (lf 4093911069) (lf 68723570810925) (lf 6376054815) (lf 15704342533)) (node (lf 30239321546787) (lf 1630279) (lf 1080992019110232232) (lf 15704662122))) (node (node (node (lf 630829) (lf 128657088397396) (lf 630829) (lf 630829)) (lf 7449468967) (lf 132505178579145) (lf 2072795)) (node (lf 6641530511650192507012) (lf 1515577) (lf 999920078253801626) (lf 3309867)) (node (lf 4228112411) (lf 516155) (lf 15101321425) (lf 12080701492)) (node (lf 127005875298467) (lf 127008023044291) (lf 8389501035) (lf 126454038577176))) (node (node (node (lf 1302673) (lf 138553095848026) (lf 1302673) (lf 1302673)) (lf 7583703085) (lf 51132995624981) (lf 141304224686305)) (node (lf 118209782210711) (lf 136901614297241) (lf 68725718556749) (lf 3318163)) (node (lf 53328528777241) (lf 105015844126878) (lf 7315677221) (lf 15436144742)) (node (lf 97318121824393) (lf 58829979623499) (lf 139104396091565) (lf 16644374568)))) (node (node (node (node (lf 1089541) (lf 126456051843126) (lf 1089541) (lf 1089541)) (lf 1053944579064430763) (lf 15906513101) (lf 132507192058063)) (node (lf 1543675923) (lf 33538661834773) (lf 14430150809) (lf 3293453)) (node (lf 50031738707987) (lf 4094124061) (lf 53332690034767) (lf 13422362629)) (node (lf 3557072931) (lf 4899512387) (lf 1071984270166769830) (lf 13422960712))) (node (node (node (lf 1368199) (lf 117661166649416) (lf 1368199) (lf 1368199)) (lf 12685025453) (lf 16040845519) (lf 9445818464107209818288)) (node (lf 46732801122323) (lf 279253966913945638) (lf 16711753881) (lf 3178789)) (node (lf 6241624093) (lf 139100906021045) (lf 122610245099727) (lf 2031621)) (node (lf 56628540153895) (lf 47834058006599) (lf 61030211084331) (lf 2031761))) (node (node (node (lf 1679505) (lf 119861129461846) (lf 1679505) (lf 1679505)) (lf 16040468655) (lf 8855446076609906933904) (lf 1794235)) (node (lf 30238650343447) (lf 3825655833) (lf 68725987057755) (lf 3178821)) (node (lf 12819112095) (lf 516143) (lf 15101304993) (lf 12483354682)) (node (lf 8486322024707295297670) (lf 8486466157489704943750) (lf 68726792478765) (lf 138548666662936))) (node (node (node (lf 1433735) (lf 16644833376) (lf 1433735) (lf 1433735)) (lf 132503030849705) (lf 50583239688212) (lf 141303889133792)) (node (lf 18143619768341) (lf 833265998702641304) (lf 121510733455565) (lf 3219847)) (node (lf 725166411895472272) (lf 34088887451680) (lf 7248560164) (lf 16107233392)) (node (lf 6789194545579406164104) (lf 12175328513094859710530) (lf 1957999) (lf 109963242962996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034107016) (lf 5436448843) (lf 62129856897103)) (node (node (lf 927837191354318982) (lf 138553901154406) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959857203) (lf 51682885648454) (lf 3227907)) (node (lf 252219172996694036) (lf 33539064422427) (lf 123709890928797) (lf 1187973)) (node (lf 3422871587) (lf 4765294659) (lf 60480052543558) (lf 10200743953))) (node (node (node (lf 1122437) (lf 109963645616186) (lf 1122437) (lf 1122437)) (lf 3288703013) (lf 5436465227) (lf 62129722499121)) (node (lf 3422740499) (lf 270245118056103956) (lf 14430052505) (lf 3293455)) (node (lf 981871590655615122) (lf 68723570860077) (lf 53332690001951) (lf 14362386518)) (node (lf 88253503491431971867082756) (lf 5704851525) (lf 136904835915977) (lf 14630469649))) (node (node (node (lf 79791760605864921497911300) (lf 131954818023496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719403) (lf 53331750395977) (lf 679987)) (node (lf 83417800140907063963435012) (lf 105015777091751) (lf 51133398278171) (lf 3211559)) (node (lf 12684894365) (lf 851282596235411612) (lf 53332689952801) (lf 1105937)) (node (lf 88859811084653856798556166) (lf 56630687948871) (lf 486447590205374506) (lf 100065759117336))) (node (node (node (lf 918828892453732484) (lf 16644751446) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040583343) (lf 6107619411) (lf 8389492796)) (node (lf 47832447049751) (lf 3825541145) (lf 68725718605901) (lf 3195211)) (node (lf 14966841503) (lf 4228341807) (lf 811075) (lf 14362001415)) (node (lf 252224121671548936) (lf 43985364631560) (lf 68727060930605) (lf 116559507521576)))) (node (node (node (node (lf 1204359) (lf 138550545711156) (lf 1204359) (lf 1204359)) (lf 58826892337187) (lf 6241755205) (lf 7449960551)) (node (node (lf 401425) (lf 16644964464) (lf 401425) (lf 401425)) (lf 3691405347) (lf 14967038151) (lf 3178761)) (node (lf 10268893333) (lf 279256166205571098) (lf 139103053717661) (lf 11275378728)) (node (lf 11208532131) (lf 6644392003) (lf 495452590436827174) (lf 12080021521))) (node (node (node (lf 1105927) (lf 123157785346106) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 14027448519) (lf 62129789599792)) (node (lf 3025491222364862709779) (lf 101716973625493) (lf 15101239449) (lf 3326229)) (node (lf 1946378261) (lf 8389107765) (lf 6376087639) (lf 15033475168)) (node (lf 774711505958748292) (lf 117111747322053) (lf 136905372803241) (lf 15435874321))) (node (node (node (lf 237585) (lf 119860995244116) (lf 237585) (lf 237585)) (lf 3154468903) (lf 101553901283135817486237712) (lf 16712016057)) (node (lf 117110136283283) (lf 101167352037526) (lf 423388948615282714) (lf 3195179)) (node (lf 1302559) (lf 1564735) (lf 53332622835744) (lf 11274616839)) (node (lf 100617059377319) (lf 127008023060679) (lf 7584194667) (lf 117657945423896))) (node (node (node (lf 385055) (lf 128657491050586) (lf 385055) (lf 385055)) (lf 7583703087) (lf 6107586579) (lf 1153060608667254972)) (node (lf 118209782161559) (lf 136901614297269) (lf 53332555767837) (lf 3342673)) (node (lf 53328528793625) (lf 105015911309471) (lf 6913024035) (lf 15033171975)) (node (lf 92919941079177) (lf 15638012101) (lf 132507057873101) (lf 126455112319016)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 10994520702001000833058) (lf 13758980293) (lf 7449927759)) (node (lf 1450129) (lf 1482805) (lf 15101255893) (lf 3195149)) (node (lf 1269787) (lf 1548349) (lf 9298167940976408625308) (lf 12214902838)) (node (lf 1351717) (lf 13624729795) (lf 130857454854310) (lf 12482723857))) (node (node (node (lf 581639) (lf 16644522042) (lf 581639) (lf 581639)) (lf 11611234469) (lf 16040714443) (lf 9445818464107210014928)) (node (lf 1220629) (lf 101167217803412) (lf 16711950537) (lf 3195163)) (node (lf 6241394717) (lf 68723570810909) (lf 123710025195735) (lf 15704563818)) (node (lf 56627600613411) (lf 43435608825923) (lf 1117020816129196200) (lf 16107044881))) (node (node (node (lf 9887797121271134814212) (lf 131955623329876) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4058562945784431853606) (lf 132506252353741) (lf 2072763)) (node (lf 7822122132367603810436) (lf 3825655861) (lf 1810525) (lf 3309873)) (node (lf 6375858207) (lf 4228309039) (lf 17248821471) (lf 12214255623)) (node (lf 127005875364007) (lf 127008023109831) (lf 7315742797) (lf 128653061865496))) (node (node (node (lf 1433745) (lf 126458870415456) (lf 1433745) (lf 1433745)) (lf 7583703081) (lf 50583239802948) (lf 141303956250849)) (node (lf 7895918115861830975622) (lf 136901614280873) (lf 68725718556701) (lf 3285391)) (node (lf 6509830173) (lf 4094107681) (lf 6644342821) (lf 15704342535)) (node (lf 128104984289447) (lf 58829979639883) (lf 1135039063399416012) (lf 138549740404776)))) (node (node (node (node (lf 73733) (lf 128655075131446) (lf 73733) (lf 73733)) (lf 1417261) (lf 14832738501) (lf 132507192058031)) (node (lf 1812111379) (lf 29140480991253) (lf 15101255881) (lf 3326221)) (node (lf 10404224882845128286226) (lf 8389107771) (lf 6510338139) (lf 13422862408)) (node (lf 29140078370853) (lf 5167947843) (lf 130857387475110) (lf 14227767313))) (node (node (node (lf 1630343) (lf 119860189937736) (lf 1630343) (lf 1630343)) (lf 15906250925) (lf 1712209) (lf 9445818464106941382832)) (node (lf 29139004497941) (lf 279253966913945622) (lf 1008923978503880856) (lf 3195173)) (node (lf 3394471143134332141588) (lf 139100906021037) (lf 122610245099679) (lf 2031749)) (node (lf 56628003266595) (lf 56630151028807) (lf 59930565173291) (lf 16912449553))) (node (node (node (lf 1417349) (lf 123159664394326) (lf 1417349) (lf 1417349)) (lf 11745452199) (lf 5839167571) (lf 138554170359994)) (node (lf 47830836387863) (lf 31339772715033) (lf 53332555816989) (lf 3162439)) (node (lf 10671579287) (lf 516127) (lf 15101206689) (lf 13422362631)) (node (lf 1384489) (lf 1646665) (lf 8389533805) (lf 98967321215016))) (node (node (node (lf 1695879) (lf 138553498501216) (lf 1695879) (lf 1695879)) (lf 132503030833321) (lf 14832803989) (lf 3162371)) (node (lf 13745439023113) (lf 1116994424494424216) (lf 139103053766869) (lf 1105925)) (node (lf 2617548835) (lf 34088887386144) (lf 6577225764) (lf 2031623)) (node (lf 8560118009301034123428) (lf 120410282221763) (lf 62129856929895) (lf 116560312827956))))) (node (node (node (node (node (lf 1204357) (lf 128654940913716) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 5167996997) (lf 62129856897071)) (node (node (lf 1187857) (lf 131957099724906) (lf 1187857) (lf 1187857)) (lf 3557187619) (lf 51682885648406) (lf 3260675)) (node (lf 252215324504653832) (lf 32439015923739) (lf 139103322218701) (lf 10200743941)) (node (lf 3422904355) (lf 5033730115) (lf 60480052543526) (lf 10201735192))) (node (node (node (lf 1220741) (lf 116560715481146) (lf 1220741) (lf 1220741)) (lf 4094042157) (lf 5436465223) (lf 62129789829200)) (node (lf 5570224147) (lf 270246767524872212) (lf 16711868569) (lf 3178773)) (node (lf 981886983952629915) (lf 68723570860061) (lf 6510338127) (lf 14630469637)) (node (lf 99517145063587) (lf 5704884293) (lf 136904835915945) (lf 14630920282))) (node (node (node (lf 6198790635083801870468) (lf 16644636744) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 62128917192781) (lf 6577340466)) (node (lf 83418980732527781374738436) (lf 105015642742935) (lf 51133398212635) (lf 3227943)) (node (lf 12684861589) (lf 1135011022429913260) (lf 53332622934096) (lf 1187975)) (node (lf 88859811120685952352403462) (lf 98530627489893313900199942) (lf 495454789460115498) (lf 102264782405656))) (node (node (node (lf 253969) (lf 138552827412566) (lf 253969) (lf 253969)) (lf 1450033) (lf 5839151171) (lf 8389361724)) (node (lf 84022336846697872777953286) (lf 11511025036863824265240) (lf 68725718605853) (lf 3244363)) (node (lf 8191210140627843104918) (lf 4228341791) (lf 811043) (lf 14362402902)) (node (lf 252227970163589128) (lf 43985364615176) (lf 8389501005) (lf 117659019165736)))) (node (node (node (node (lf 1335431) (lf 102266795671606) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 7315497029) (lf 61030076833871)) (node (node (lf 663569) (lf 138554572243056) (lf 663569) (lf 663569)) (lf 3691405331) (lf 14967038103) (lf 3211529)) (node (lf 10805780631) (lf 270248416591036442) (lf 8265136760400524181660) (lf 12080021509)) (node (lf 11476967587) (lf 3615931174303144902723) (lf 131407277777095) (lf 12080783412))) (node (node (node (lf 73735) (lf 126456320278586) (lf 73735) (lf 73735)) (lf 7315365933) (lf 14966989007) (lf 62129655382064)) (node (lf 10134659219) (lf 103915996881045) (lf 16711852233) (lf 3162391)) (node (lf 6241361947) (lf 8389107757) (lf 52232909938719) (lf 15435874309)) (node (lf 810742502000967812) (lf 918844288368394372) (lf 132506789159081) (lf 15436226662))) (node (node (node (lf 368657) (lf 123159530176596) (lf 368657) (lf 368657)) (lf 4228243499) (lf 101553901350691461298487312) (lf 140754200363192)) (node (lf 117110136316053) (lf 855785096552431766) (lf 423388948615217178) (lf 3244331)) (node (lf 2214846491) (lf 4228341815) (lf 53332488618016) (lf 11275395112)) (node (lf 127005875314855) (lf 118211393151171) (lf 68727060930667) (lf 119856968712216))) (node (node (node (lf 647215) (lf 131956025983066) (lf 647215) (lf 647215)) (lf 3288703017) (lf 102157552558725185994768402) (lf 141304224751857)) (node (lf 100615985488019) (lf 101717107875993) (lf 68725987057741) (lf 3162451)) (node (lf 6509830175) (lf 105015844192430) (lf 7181459491) (lf 15033491552)) (node (lf 128104447402149) (lf 8560226109437932765320) (lf 132507057873069) (lf 128654135607336)))) (node (node (node (node (lf 1597603) (lf 119858981978166) (lf 1597603) (lf 1597603)) (lf 10994736874783114616866) (lf 14027432133) (lf 7449927727)) (node (lf 1712273) (lf 31339638579237) (lf 14430150857) (lf 3244301)) (node (lf 50031738724379) (lf 4094124085) (lf 1826911) (lf 12482723845)) (node (lf 24741763391523) (lf 111063963566275) (lf 1071984270166769830) (lf 12483436602))) (node (node (node (lf 1122439) (lf 138550948364346) (lf 1122439) (lf 1122439)) (lf 12684992683) (lf 14966972615) (lf 9445818464107210014896)) (node (lf 29138736029715) (lf 103366241058964) (lf 15101141145) (lf 3244315)) (node (lf 4093878293) (lf 103916399665325) (lf 123710025195727) (lf 16107044869)) (node (lf 30239724216359) (lf 47833655337027) (lf 1925227) (lf 16107315312))) (node (node (node (lf 1286289) (lf 16644735060) (lf 1286289) (lf 1286289)) (lf 11879702695) (lf 132506252353737) (lf 1925339)) (node (lf 1237015) (lf 31339772813337) (lf 53332555817045) (lf 3178809)) (node (lf 3468267126628559306774) (lf 4228309023) (lf 15101305041) (lf 12214919222)) (node (lf 6715398561535624495238) (lf 7896134315035445444742) (lf 7315742765) (lf 131951596797976))) (node (node (node (lf 1695889) (lf 128657893703776) (lf 1695889) (lf 1695889)) (lf 91882494582086001678942224) (lf 50583239802900) (lf 141304157634784)) (node (lf 7896026202252887867526) (lf 136901614280857) (lf 105180088500219139439820828) (lf 3252619)) (node (lf 6509830169) (lf 3825606689) (lf 7315431461) (lf 15704580202)) (node (lf 101716705222821) (lf 58829979607107) (lf 1135039063399415980) (lf 100067638165556)))) (node (node (node (node (lf 172037) (lf 131953610063926) (lf 172037) (lf 172037)) (lf 3288703019) (lf 15906480325) (lf 1080995317913600174)) (node (lf 3422724115) (lf 270246767524986916) (lf 16711950551) (lf 3162383)) (node (lf 10404368998033204142098) (lf 33539064504365) (lf 53332690034719) (lf 14227767301)) (node (lf 3020234789) (lf 5704818755) (lf 136905372803303) (lf 14228267092))) (node (node (node (lf 1122313) (lf 123158724870216) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 53331750412361) (lf 9445818463007429755056)) (node (lf 46731190542357) (lf 252231819058266134) (lf 1117010369560772760) (lf 3227941)) (node (lf 10537361557) (lf 139100906021021) (lf 1008928926440472734) (lf 16912449541)) (node (lf 56628540137507) (lf 56630687899719) (lf 59930564976683) (lf 16912621692))) (node (node (node (lf 1417373) (lf 126458199326806) (lf 1417373) (lf 1417373)) (lf 16040452267) (lf 6107603027) (lf 2072701)) (node (lf 47832447000599) (lf 3825639465) (lf 51133398294605) (lf 3211591)) (node (lf 12819095707) (lf 34638576148527) (lf 9445746397716005126304) (lf 13422878792)) (node (lf 26940786663461) (lf 44535120453701) (lf 7584194637) (lf 100066832859176))) (node (node (node (lf 1433759) (lf 128658296356966) (lf 1433759) (lf 1433759)) (lf 797232803100295312) (lf 14295802005) (lf 3187075)) (node (lf 31337759301653) (lf 1531963) (lf 121510733455517) (lf 1089543)) (node (lf 2885984291) (lf 34088618950688) (lf 59380205125668) (lf 2031751)) (node (lf 8560081976655523119240) (lf 129206509461699) (lf 7584211051) (lf 117659824472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a82449c6a100e1 0x1403886810df6 0x225e0df81c1112b 0x199244cc3a5107d) (w 0x22762ee889b865a 0x227e34f86f90dd1 0x1a4a450c1950af5 0x1402a867d0df2)) (q (w 0x229633e80049147 0x1a52453c5fd0b0d 0x1a84341c0550d06 0x1a8644c884e8d2b) (w 0xaf244cc1bb0575 0x2d423b48a981be 0x39407188969157 0x22b61cc857c912f))) (q (q (w 0x212457c5fd10e9 0x174c2e048b184ca 0x169c2cc48b38ac6 0x17342e148b58396) (w 0x10e445848b78ac6 0x1b8c37c86da9163 0x22e612282148db7 0xa841bd80fb0579)) (q (w 0x117c32348bb8506 0x22fe2b0857a917b 0xa7a460c3a50af9 0x1b42461c2850646) (w 0x1662368c6b90dea 0xb32462c3cd0b4a 0x117c23c48c785da 0x14ac1e284849193)))) (q (q (q (w 0xefc1f148cb88ca 0xf342cc48cd8e36 0x12142158584919f 0x7c151442b878a) (w 0x1bdc36348d18042 0x234e2b0857c8d8f 0x199a1dec3bd0b09 0x842be48d589b6)) (q (w 0xba416648d78046 0x236e17882cc91b3 0x1cfa46bc56111ad 0x135c27587270ca6) (w 0x237e0e782cc91bb 0x13ac23d48e185e2 0x239618e866691c7 0x11e2473c2ed0595))) (q (q (w 0x8c00f88e988ba 0x23b62b0858a91d7 0x23be47584ab0e3d 0x1aca35ac6fb0d69) (w 0x18342c646b38df2 0x23ce2f9806491e3 0x21247ac1b1118d 0x14742a448f784c2)) (q (w 0x23ee0e788d891f3 0x7a21e6c3cd0b25 0x73c2ca48fd84ea 0x1584301858691ff) (w 0x240e475871e9203 0x1612466c4af1199 0x241e30189058ac2 0x42a479c5f111e5))))) (q (q (q (q (w 0x242600f801d02ee 0x11ea485c5dd0cc5 0x1c7c011801f11ba 0x1c8c24f872b0932) (w 0x243646b872e91bb 0x237448488ef0e55 0x2426170870e91df 0x7447588cd0e3d)) (q (w 0x1c2c0e7872f0046 0x1532466c8c705ca 0x2334484490f8892 0x2426191830a919b) (w 0x1c4c06b88cd11dd 0x238a466c8dd01be 0x199246ec023003e 0x23be18e88e38bba))) (q (q (w 0x15a4488c3bf0b09 0x2336466873a9227 0x240a486c59f1219 0x240e46687070966) (w 0xefc48ac5230909 0x8400f82a6922f 0x1c1c25387229233 0x1cec481873b119a)) (q (w 0x246e169864e9207 0x165248ec1b10599 0x174c399491f8362 0x248e1d9859c9243) (w 0x164a492c1b10b39 0x96c31a49278c36 0x147443849298c7e 0x104085492b8ca6)))) (q (q (q (w 0x18f2497c2e3125b 0x12d442e49318c3a 0x127c41d49338946 0x249a499c933107e) (w 0x7442ca492787aa 0x73c10141d18c3a 0xd2402f8346926b 0xd2637c86e2868f)) (q (w 0x46c1fb83f31145 0x84c26684cb022e 0xe942bc46e3841e 0x24e606082a0926f) (w 0x1eda49dc32d0ccd 0x174c331493d8c7e 0x25061df8484927f 0x11da452c67f1149))) (q (q (w 0x251622e89438182 0xb424a3c69300a9 0x173449b4949839e 0x76c00b83da9297) (w 0x6c41d98588929b 0x18f40ff83ef0bf6 0x25c04a80910b5e 0x17ec0d88588929f)) (q (w 0x1e8c31e81ff077e 0x25404884990b5a 0x5dc0844589812e 0x254e18b837a92a3) (w 0x1eea4aac60d0b0d 0x1e6c1d2879f0b12 0x158c2bc8399129e 0x23a22c4c1950f66)))))) (q (q (q (q (q (w 0x188431d48e98182 0x1dc03a85890b96 0x16262c18097012a 0x24410286490f75) (w 0x192c3dd494f812a 0x16260ca8589129e 0x25324a7c2830579 0x7fc10283ef05e2)) (q (w 0x1d43a384a30b62 0x25c04a809100ee 0x255e2248626929b 0xe943cf84ab0f56) (w 0xe642c1894d0f36 0x17f40ca85790f76 0x158c2c487b70b9a 0x37c15f45898f66))) (q (q (w 0x25662fc8638929b 0x12224adc0df0911 0x19943df495d8766 0x1a5634a807092bf) (w 0x1a024b0c3590575 0x17342bc46818df6 0x17ec2c949638ac6 0x1e6c1d2879e92cb)) (q (w 0x25824b3c4a30932 0xbd43c9878f0506 0x8140d881cf05a6 0x1ebc3dd85a703fe) (w 0x65404a80910b12 0x25a606f81088b13 0x25ae16982ed0f26 0xc5433286530f7d)))) (q (q (q (w 0x1540b9896b0562 0x1e9c33e867f0d26 0x21c2348465000a 0x1e8c0ca87430e02) (w 0x12cc3c384ab0f56 0x1cc19d837282e7 0x3d4473895f00ea 0xad415880cd062a)) (q (w 0x12cc039874705da 0x199418a82b092bf 0x25ae0bb896a92db 0x1e5c4b7c28b0c8d) (w 0x25b415887bf0676 0x5cc4af879312d6 0x67c0ca87b30ac6 0x15dc0d0878f0332))) (q (q (w 0xe6c1d189670f46 0x1e1c02084ab0f56 0x1e2c1d2879f0966 0x167c31041738b12) (w 0x19bc31f85778c76 0x25c04a807700ea 0x25ae1ac82bc92bf 0x21c05c80bf1145)) (q (w 0x191a4b6c7430e02 0xad41768793051e 0x19f4002809901aa 0x13b402a86930cfe) (w 0xe7c22e896d08ee 0x1e7c3d58787074e 0x1e6c25784b50976 0x1c144b387a302e6))))) (q (q (q (q (w 0x1d0c380808700ae 0x67c0ca87b30ac6 0x1e2c0d0878f0332 0x174c33241738b12) (w 0x172c2e6893c8b13 0xad233ec097012a 0x257c3db467f816a 0x174c2e687bf0d27)) (q (w 0x193a49ec5790b96 0x24f24afc59f0cde 0x5ce3d9856302e6 0x158c2ea83a70af1) (w 0x259e0dd858a927b 0x25b626a83990901 0x198a4b8c6730cd9 0x194c2a0497389d6))) (q (q (w 0x25de1a782bc92eb 0x19543df497981be 0x25f623388a492f7 0x25fe1cd83b707c5) (w 0x1eea4c0c3a30af1 0x1354240417382e6 0x24417882049307 0x11243174985812a)) (q (w 0x262617682b0930f 0x42a4c5c1df0c51 0x26360bb804105ca 0x263e3d985890f7d) (w 0x15ea4c8c60d0b09 0x5cc3d989938ac6 0x172c2e68692932b 0xc543d9898f132a)))) (q (q (q (w 0x2bc24946938f76 0x143c06a84bf0aa2 0x11f42d0859f0b1e 0x18ec33686210ca6) (w 0x16c02b87050cfa 0x25c04a807700ea 0x1efc2e687b701f2 0x1a4c2e587b30ba6)) (q (w 0x12fc33787ba897f 0x174c2e687bf0f6e 0x5dc48744bf8f66 0x12fc0b989928aa3) (w 0x135c23b44bf8f66 0x1a4e0e985988b1f 0x193a4c7c45d08ed 0x12cc3dd499385ea))) (q (q (w 0x12ec460879a932b 0x1e1c4ca879f0f76 0x5cc3d98563097e 0x19f433787be897f) (w 0x19f42bd49958ba6 0x1ecc2b1864b0c9a 0x19242bb467d82e6 0x1dc03a85cb132a)) (q (w 0x15de3d98097012a 0x26562b185cd0af5 0x26543db85770af5 0x5ce3d981730ac6) (w 0x24d22bbc3b307dd 0x265e04a809105e2 0x11244ccc5190a8d 0x267622e84749337))))))) (q (q (q (q (q (q (w 0x1e4a4cfc5d30af5 0x11d24d0c0d711ce 0x9d431449a3874a 0x269e06f8486934b) (w 0xa8a4d4c1770a91 0x68447e49ab8342 0xc5433349ad8082 0xf6c1d883ee935f)) (q (w 0x1dc3a3805b0e0a 0x25021d8c0970122 0xc5c185470588ba 0x15840df85868e8f) (w 0x26ce1d285809363 0x1eca4dac1a1053d 0xa0c32349b78ca2 0x26ee1d2847a9373))) (q (q (w 0x161a4dec4490a8d 0x30415149bf8376 0x19bc2cf863c9383 0x15f24e1c097012a) (w 0x68445f49c58342 0x2726141829e938f 0x272e2fe85690b09 0x198a4e6c3230ccd)) (q (w 0x17ec31d49cf8b9e 0x14644de87b693a3 0x186433e864e93a7 0x19f633789c30b3e) (w 0x274c33e89410f5d 0x1e6c3d184650a32 0x13543dd84af0932 0x16c28785110f56)))) (q (q (q (w 0x1c2287c7a700ae 0xefc48245118d46 0x144c32881728d47 0x15c02d87bb0956) (w 0x17fc31340578a1e 0x18e430c87b282e7 0x25c04a85cb0ba6 0x18ec2f587b28a1f)) (q (w 0x25c04a85fb0c1a 0x11240bb854e8a27 0x274e2ee89368bd7 0x196c3cb49d58ac2) (w 0x196c472879693af 0x276e32d837293b3 0x15c26a89d90f7d 0x198a4ecc0570ca6))) (q (q (w 0xefc48349dd89aa 0x278607d898e93bf 0xa7a4f1c5e10af5 0xac24049e5850a) (w 0x12bc41e49e7804e 0x100a4f5c87113d3 0x1be434f49ed8726 0x15842b1887e8d3f)) (q (w 0xa14141880e93df 0x27ce22f89a293e3 0x27d641388251056 0x23da4fbc45f08e9) (w 0xf7c2a348f78076 0x27ee2d6899293f3 0xa2c4fec34f0575 0x28062b0893693ff))))) (q (q (q (q (w 0x20c220dc41b08b1 0x51c06a4a03863a 0xdca502c2b50562 0x18c1a24a0782ca) (w 0x109c2424a0980c2 0x192505c5210a9a 0x192283c5070a12 0x18e2286c50d0a16)) (q (w 0x28361eb842d0872 0x5dc3f58041107d 0xde2507c107020a 0xdba508c27506a6) (w 0xb421b7c37100fe 0xd8c185437183a6 0x73c1644a138516 0x1b7637c86dc942b))) (q (q (w 0x17d62fa80630bed 0x21322fbc5610b0d 0xffc1cb4a1788ca 0x28662ee862887ff) (w 0x286e13381b10405 0x1c250ec5cf10a5 0x37c3e5489f913e 0x288626a8548943f)) (q (w 0x214a511c4db0cc5 0x16c43274a258b9a 0x28a632289a6944f 0x92612482470575) (w 0x2132340c6810009 0x173c3324a2b89b6 0x28be2328484945b 0x1bcc34d4a318a5a)))) (q (q (q (w 0xcd4333469b80aa 0x1a7c0384a3389e2 0x17b42f780648d3f 0x17be296884c8bdb) (w 0x18fa51ac2d71151 0xdea218c6370862 0x15ea51bc17705c2 0x28e6321828d034a)) (q (w 0x6c4322895d0b35 0x27b22cdc2c1057a 0xa40d6495d882a 0x6be01481ae835b) (w 0x7621d7c02b075d 0xec0ed41d98076 0xa0604a828083b7 0x3da0ebc03b03ad))) (q (q (w 0xe407a40f78072 0x22c601e88b081eb 0x12210fc21f1171 0xdc0234049806e) (w 0x5ee049817a808f 0x35213fc09504fd 0x9c06940d5804e 0x116604b845881a7)) (q (w 0xf62025c0370095 0xf41eb43d9807a 0xf6e01e83da87af 0x265a22dc09708b5) (w 0x25c20d48b98b4e 0x31600f80c48837 0x1132022c01d0089 0x23c227444d811e)))))) (q (q (q (q (q (w 0x32e00f80ca889f 0x112a021c01d0085 0x8c1d4444b811e 0xf2601a83c88753) (w 0x71a1e3c035078d 0xcc0e141c78066 0x71601981c48387 0x692073c03101cd)) (q (w 0x7c06441a58042 0x31e00f80c68193 0x3a213bc08d04ed 0x15a447840e98062) (w 0x265e2fe891291e3 0x225a4f6c03d1419 0xb5c45d48978062 0x28362b188bc9177))) (q (q (w 0x12342c6850009 0x1a2400246878d0e 0x1634580048d13 0x152345c69900a9) (w 0x1a7402a46978d2e 0x1c6352807080ab 0x1aba237c6ef08dd 0x1be436546998df2)) (q (w 0x11be37c846e8d3b 0x1b32352c6fb0d79 0x1bec37246af8df6 0x1a4637b86908d7b) (w 0x1afa354c6f70d51 0x1bdc34246bf8dee 0x1a1e37a86868d0b 0x1a22345c6f50d15)))) (q (q (q (w 0x1bcc03846898de6 0x1ab636c86ac80e3 0x12361c6d90d85 0x1b6402a40058db2) (w 0xe601c801880ab 0x6203ec07d0031 0xb400c46cb8dfa 0xde01b8018805b)) (q (w 0x6201dc03b0031 0x1e400c403d807a 0x1ee03d801880f3 0x62366c7450031) (w 0x1d6c00c46d98ed6 0x1bbe3a780188dcb 0x62379c7730031 0x1d4c00c46f58e96))) (q (q (w 0x1be63af80188def 0x6237dc7770031 0x1dbc00c46fd8efe 0x1d2e3c180188e8b) (w 0x623a7c7570031 0x1d9c00c47538ec6 0x663bd80188eaf 0x212006c00d0109)) (q (w 0x44042400f801e 0x11601780448023 0x112021c02f0085 0x22402140458112) (w 0x12601280488087 0x12a023c025008d 0x6c365404b804a 0xb637f802c810b))))) (q (q (q (q (w 0x1b3201bc025006d 0x1ca436c46cb8e06 0x1b6638c86e48d9b 0x1bca372c70d0ddd) (w 0x1c2437a46ef8e62 0x1bd638886f68de7 0x1bea37bc71d0df1 0x1cf437e46f98e6a)) (q (w 0x1bf639687448df7 0x1d3a394c7410e95 0x1c843a947358e2a 0x1d1639287568e83) (w 0x28e200cc7390031 0x67c45f474b8506 0xd3c16c88988e9f 0xb7c4da47538516))) (q (q (w 0x6b23adc2850eaf 0x1d7e15a82b3047e 0x6844614763819a 0xf401d859c8ecf) (w 0x1d8e00987628ed7 0x205a3b7c0f10595 0x1f123b9c7cf01be 0x1f023bbc2e505b2)) (q (w 0x1dde3bb87df05b6 0x21da025c0910095 0x58c07a477b915e 0xa401382b48eff) (w 0x22be03f853e8f07 0x28e62ee85d3110d 0x15e251dc5630af1 0x28fe4f78a3d8ba6)))) (q (q (q (w 0x2552520c5fd0b81 0x10bc22d49558ad2 0x29162e9881c9487 0x1a52523c0df0915) (w 0xde2524c4470886 0x21c2525c34f063a 0xaea526c87b09b6 0x24ac43d4a4f8516)) (q (w 0x1474291885a9257 0x21a4296885c94a3 0xc5c3ad4a5394a2 0x1fcc41a880b14ab) (w 0xfec34286e694af 0x296e2b0885094b3 0x297627483a708e9 0x2ec18f88a5128e))) (q (q (w 0x27942b285670186 0x297e14286470546 0x1fa2530c65110d9 0x143704a6394aa) (w 0xd421480058792 0xe9405d80048dc3 0x158401a8475131e 0x21da002c5670aca)) (q (w 0x299e2b18a658ca2 0x1f8c52f85a51235 0x15841d285750fda 0x1d3426b864708ea) (w 0x29543f587890e16 0x15d61428a6308be 0x15d62ba8a550fc9 0x246e2b085670dc1)))))))) (q (q (q (q (q (q (q (w 0x1a5c1fd85d70e9d 0xa4434286e10dce 0x1214214891b0c8e 0xe9c1cf81170236) (w 0x11d426684cb074a 0x20043ff84d708be 0x200c38787510f1a 0x294c2ba87fd0fba)) (q (w 0x297e179864e8aeb 0x1ada531c5d70461 0x191c08e82870d0a 0x1214243891b02a2) (w 0xf741cf80c30176 0x11d44c784cd0996 0x20a426b845f13ea 0x1c5c3ac87f91056))) (q (q (w 0x294c2ba882d104e 0x10a4002411d94ae 0x23ac22e84d70996 0x27d614286468aeb) (w 0x44006800f0d99 0x295440147a78f4e 0x19444f74a578fd6 0x23c045854c94d3)) (q (w 0x29b632887d494d7 0x29be2b186510fdd 0x201a538c11b1145 0x29d62b18a738ca2) (w 0x191c537ca5514dd 0x298a53bc465050a 0x67c18c826f041e 0xedc25787fa94c7)))) (q (q (q (w 0x1a5c5318a7294f3 0x1a143c684dd09b2 0x29ee387875114f2 0x45c34b8a6307f5) (w 0x151c2668429080a 0x1a143738a7b0996 0x1214148829314f2 0x1d443c68a750c8e)) (q (w 0x119453b87dd0e1e 0x29de52a87f494eb 0x295c53a8a79901a 0x31c34386aa94af) (w 0x1fa452a880094eb 0x1ffa52bca5714f7 0x295c53ec7e714aa 0x19444444a5794a6))) (q (q (w 0x2a06232864694ff 0xd9434a4a83850a 0x2a0c4384a8586ce 0x29e4432880b14de) (w 0x47617f811d14ae 0xf5a135c26b0c59 0x15a43234a578872 0x9d416f837894df)) (q (w 0x163e060858e950f 0x210a1a4c349128d 0x18b2544c8870892 0x6ec4aa4a8b84ea) (w 0x79c0be81c6951b 0x67414f41c783d2 0xb2a0f3c31f033b 0x9d41bc431f81da))))) (q (q (q (q (w 0x11162228546951f 0xc5c1504a9189b2 0x6e40da88949527 0x2a5e2358646952b) (w 0x1a524a8c04112a1 0x5ca54cc7ad0ee2 0x2a6e2e681738892 0x47452a84990fe5)) (q (w 0x2a7e5308872953b 0x202a236c46d0d09 0x2a7608e8a9d0932 0xc5c51b84a70f81) (w 0x2a8e3f983531543 0x117c552c4d71345 0x2aa64de87d6954f 0x2292555c4e90889))) (q (q (w 0x79a556c46108c6 0x13a434141e7850a 0x29545514aaf89da 0x180c43c411d823a) (w 0x29543f54aa390ea 0x164a08ec11d1563 0x109452c4ab38c32 0x132c2a383a70236)) (q (w 0x15942b38563099a 0x135c22f864708ea 0x14743a8870f14b3 0x17841388230956b) (w 0x1ba44a3844d033e 0x45c1818425114a 0xe7c1d383a5060e 0x11d426684cb0a8e)))) (q (q (q (w 0xa4c14884d708be 0x1e343a8870f156a 0x1ff440188010a3a 0x47654e811d0fba) (w 0x8c608e865314ed 0x189a181c1a10b01 0xf9a53bc5df088e 0x3401d4a9d8082)) (q (w 0x194c4484ab58022 0xc8406182a0956f 0x11743234321850a 0x2aee06f87c09573) (w 0x2af618b816f06f5 0x218255fc45d090d 0x1b4410b4ac18ac6 0xf7c2a646d1823e))) (q (q (w 0x1e1c25387a287bf 0x92c12981e09587 0x2b162b188888497 0x2ad2563c3a508f1) (w 0x2ad21eac1d307aa 0xf540e984930a76 0x2b2618b8a3687ab 0x1a0210cc1910431)) (q (w 0x250c565c46108c6 0xd4c5644acd955e 0x21e42ff8876959f 0x2b4e306887695a3) (w 0x230256ac523157d 0x16841e64ad78ac2 0x2b6e1d283e295b3 0x202256ec0bf0215)))))) (q (q (q (q (q (w 0x201256fc8070bfe 0x201a570c8090c06 0x194c4064ae38ac6 0x47608e823115cb) (w 0x21da118c5310909 0x14c42434ae78cae 0xa8405d811e95d3 0x2732190c2850642)) (q (w 0xb7c3b34aeb89d6 0x47457587eb15db 0x11a4051848695df 0x74466810695e3) (w 0x16f410b4af3803e 0x126425987cc8b7b 0x2bde21f889295eb 0x220a57cc43f0a99))) (q (q (w 0x11a42434afb8c1a 0x13bc2224afd8136 0x2bfe00786fa888b 0x47c2c4806d042d) (w 0x1a6c34586d30d72 0x8840bf809d09de 0xa844e6830b0612 0xa141918a3313ca)) (q (w 0x1b92580c70b0f12 0xb843e04b03801e 0x1f9458087f30966 0x130408e835315da) (w 0x1a2c3784b0195de 0x4bc18544f789ee 0x10440f386f189ee 0xa1419189cd0cca)))) (q (q (q (w 0xd4c16f87a90e56 0x130408e8b010fd6 0x148444941e795de 0xeec1f2415582aa) (w 0x28c08f43e5887e 0x136c4e640a382a2 0x1d9e3b3811c95df 0x2bbe3f58aef0fd1)) (q (w 0x1d9e0f3811d0ece 0x1d9a515c4eb1455 0x79c08e8aef05be 0x1d9e32b880683cf) (w 0x200c577c4eb11c9 0x4400786f49603 0xdea582c78f001a 0x2c2618e8b0782ee))) (q (q (w 0xc94585c5e90cc9 0x2c3e0f3880a961b 0x25da588c3531611 0xb4c58849778516) (w 0x2c562f4874e9627 0x2c5e29184990ffd 0xd961b383651125 0x20141df86171209)) (q (w 0x182c13543678b3e 0xd9c404844904d7 0x40c57880c886cf 0x224c06e816d02ae) (w 0x1a5c354836506ce 0x1041f28b0d0d06 0x126425787ff0ff6 0x12cc3e18b130c9e))))) (q (q (q (q (w 0x1ff43c687510e1e 0x199411183088207 0x2c5c0814157864a 0x2c3c47284ef09e2) (w 0x2c043fe88030fba 0x2392081c1e7023a 0x22c2a7411d89b6 0x194c42c41e7811e)) (q (w 0x159420888a286cb 0x7542ce43678ace 0x153420485489603 0x2c3602083e28813) (w 0x1332491c1b11245 0x4d42a64b0f822e 0x2c3a589c449137a 0x29543f94b0f89ba))) (q (q (w 0x2c66051830a962f 0x191a58dc16d0d29 0xc5c5434b1d8ac2 0x16941e64a8786a6) (w 0x2c7e22e8484879b 0x2c5c56784b30f81 0xb541904b2194aa 0x1a1435886b701ce)) (q (w 0xe2c0a881890d02 0x12145788abf0c8e 0x54618b828508ba 0x13040a884a70fcd) (w 0xc24185874d0e16 0x2b3c3e08285062e 0x29643f4415186a6 0x1d34385828502a2)))) (q (q (q (w 0x148c55087e682a3 0xd4c59087e502a2 0x238a0a8cb1714aa 0x23c52443218646) (w 0x1c2e23384848d6f 0x16f21dec6150779 0x54455845bd8312 0x3a604d80e882a3)) (q (w 0x1522524c0b50901 0x1c2a52cc1750272 0x1a4434b470b876e 0x2a861a98b068d23) (w 0xeba558c1511015 0x161a1c9c393082a 0x293a0dac56d036a 0x5dc1bf44158376))) (q (q (w 0x12ec3fd456d85ca 0xd4c13a856d0f86 0x17fc5394b219006 0x200c59084490c5a) (w 0x19bc40487dd04ea 0x544081880d1562 0x17744c588be8207 0x278455f498b9202)) (q (w 0xc942f2866493c3 0x15342788b1a864b 0x2ac622489bd088a 0x2c6e27883270ccd) (w 0x200418e85890ecd 0x2c423b3c8e509b6 0x19042424b2185ca 0x200a591c3bf0b0a))))))) (q (q (q (q (q (q (w 0x40e0a881030ece 0x21ba3b3c65710e5 0x177c1814b258ca6 0x1543764b27874e) (w 0x2cae1d289629653 0x2cb6047808d0c59 0x2b6a4cac1a11329 0x11743f24b2f8082)) (q (w 0x2cce17089389663 0x12e425587c10fca 0x2c5c52a8285062e 0x45c09e4b178206) (w 0x2cde1dd8484966b 0x8860bf8221042d 0x292259cc45f0999 0xf9c3cc4b3b8732))) (q (q (w 0x165259ec08f0112 0x195c4384b3f8c32 0x3c00880389683 0x229e2b488a69687) (w 0x179c2f4839b1145 0x190c143857b0afa 0xa9c14f80bd016e 0xa825a2c32d05c2)) (q (w 0x8025a3c0b70512 0x12225a4c1cf05e2 0xafa5a5c467076e 0x6925a6c2bd04a2) (w 0x4ec34d86c11136 0x2cb4115817d081a 0x24044c586630cca 0x177445f857911ae)))) (q (q (q (w 0xb224c5c6030ac2 0xa1c3234b4f85da 0xccc5854b518ace 0x3c00686fc9617) (w 0x101c1d44b538f56 0x2bc1b680f48753 0x2d5617688c70592 0x2d5e2bd8643053d)) (q (w 0xaf45a683570d3d 0xcc40b8838096b3 0xb7c0d08b5696b7 0x60c10a4b57865a) (w 0x30423c4215849a 0x2d7622f858e849b 0x2d7e1a0834300c9 0x2d861e183c51129))) (q (q (w 0x17e25b1c3bf12b5 0xaca5b2c06100be 0x2da617b8b67819e 0x19a62f4832f0cd1) (w 0x44a5b5c6530d99 0x15d424240eb81d6 0x15d6291845d0c8e 0x228a5b6c5dd0031)) (q (w 0x268a5b7c3a7073e 0x14b44d34b7188ba 0x2dd622e89a696e7 0x1b92474c3a511d1) (w 0x9d40f04b5796ae 0x81412b828096ef 0x17401280290402 0x15942b388a496f3))))) (q (q (q (q (w 0x166430e81d696f7 0x1aec0d24b7d8b26 0x15c423a46bb955a 0x186456c4aad8c8e) (w 0x2ab6556866295b3 0x2cda5bfc4fd0901 0x4dc4c74b818a62 0x4c44c74b838276)) (q (w 0x4c65c1837b026a 0x4ce1bf813306f1 0x279a09ac3511579 0x394243435189aa) (w 0xfe61c383f893cf 0x1d0255ec4f30cc5 0x2c00480070956 0x1bcc474871c9707))) (q (q (w 0x127c25c84b50e4a 0x2e160058009000e 0xae015802716fd 0xaf25bfc6550e51) (w 0xda61b480db81b6 0x26aa5c3c6110d3d 0x195436c4b898182 0xcb418b87291717)) (q (w 0xa840058009000e 0xa0c16a8b830182 0x3040824b8d8e2a 0x119428c89a6971f) (w 0x1c1a78b8a9723 0x2e4e38a800b0012 0x1cb45c5cac91715 0x2c0048b93171a)))) (q (q (q (w 0xb541bd4b93800e 0x2e3439681770e2a 0x2c5c98729065a 0x291a5cac0070012) (w 0x1a040aa88930776 0xa7c15f8b4b02fa 0x1c0c37f801b168e 0x1c9438e80df0506)) (q (w 0x1cb416a8499095e 0x2e4c394832d171a 0xd5400380090016 0x55638a8b9506ae) (w 0x1d025a3c32d1271 0x2e4c3948b4702aa 0xb540058009000e 0x1c37d87150506))) (q (q (w 0x15f20aac00b0012 0x6c4ce858106ce 0x254a1b3c7030dfe 0xaf24a9c2d5069e) (w 0xa0c16a835701ca 0x2400386fa9697 0xcb41bc4b8d8016 0x2e5632886f89727)) (q (w 0xa7c15d81df1725 0xcb41ac828305aa 0x1c2425c8b8c972f 0x1a440214b9982aa) (w 0x2e6e25386fa8d23 0x1c225cec4eb1275 0x2400381551736 0xca40ce4b9b8016)))))) (q (q (q (q (q (w 0x9d4224862c833b 0x2e860db8694973f 0x684098819d06cd 0x1b9415e80e3074a) (w 0x12ec17c87210e3a 0x2c00480070966 0x554384828305aa 0x2e6c392871506b2)) (q (w 0x2c00480070df6 0x254c32d86d8833b 0xaf406b811302d2 0xd6416a8027004a) (w 0x12cc39085750d9a 0x554384819d0e7a 0x2e6c3928b990e5a 0x2c00487150506))) (q (q (w 0x138423b4155800e 0x1384333419d88be 0x1c44169878286cf 0x2dd4390457582aa) (w 0x1cb424f84ab0e4a 0xc542ba837b02ee 0xad417b86f3056e 0x55438880270052)) (q (w 0xd6400580070012 0x25fc3424b998e2a 0x6cc0db828f0a22 0x1c7402082c1057a) (w 0x14c4299872d096a 0x1bfc00d80df0a46 0xbd437285750e06 0xa415a82f70de6)))) (q (q (q (w 0x240aa8711004e 0x1c541ac800b000e 0x2c1c39645319732 0x15d42988745093e) (w 0xbdc37982b7062a 0x1c440138029056a 0x2c003800902aa 0x113a013c71506b2)) (q (w 0x118c3234155884e 0x9c37d444f851e 0x9e0058009000e 0x946128824706f1) (w 0x3040bb8b830e59 0x2e3a083c1070212 0x12bc396872102ee 0x41c02086f7096a))) (q (q (w 0x41e0058009000e 0x3d2298c26103b1 0xa022bac1d900fe 0x28540fd871584b2) (w 0x169c5a44b07839e 0x9c01280291693 0x15e42e68b94804b 0x1c744ea83a50e52)) (q (w 0x15842d685b10032 0x1c00480250dde 0x2e7439440298016 0x1bd433a866f0e5a) (w 0x2400387830c9e 0xa45bc82d30016 0x1b92014c73d05a6 0x1e0c37a802905be))))) (q (q (q (q (w 0x24003800b05a6 0x2756275899c8053 0x1bd425982e10de5 0x2c00480070f06) (w 0xa43a086fb05a6 0xa60058009000e 0x2de62328519090d 0x148c0bb83510a91)) (q (w 0x12ac24c87250e5a 0x1c00484b30de6 0x12bc37b43518016 0xd461a88b8c971f) (w 0x1bd41a88b9d0e41 0x24003800b0f06 0x2e6606b8104972b 0x2b525b5c4d716d5))) (q (q (w 0x2dac5b84b9b81ae 0x129c25d87250e3a 0x2e5439483510e42 0x2dae00380090016) (w 0x5dc06080291731 0x2c0048b8a9747 0x2e8c165834d000e 0x2e543948b6b0de6)) (q (w 0x1bd401383510e42 0x24003800b0f06 0x2d5e0128b5696d7 0x2c3c18b850de9) (w 0x2dac3968009000e 0xf8a1a8c3510e42 0xd4437d43b98772 0xd460058009000e)))) (q (q (q (w 0x121a3c1c1770209 0x6c41004b6b8a5a 0x247606b891c970b 0x6c14482871149) (w 0x15942be4b8b8dfe 0x99c31c4b958736 0x6c41f081e1087a 0x186455985950766)) (q (w 0x172c2b187310df2 0x1c181857d11a6 0xc0e0d0800b0012 0x6844d586431181) (w 0x2dae2328b6a9357 0x251a5d1c98b0031 0x103c5c5c39f1716 0x2dfa5d2c7030036))) (q (q (w 0x1c8406082a7065a 0x2e3417984990de6 0xd4401480270342 0x2c00480070dca) (w 0x2e9e17686fa8e43 0x9c3908ba98e22 0x1c005800906a2 0x240038ba68e43)) (q (w 0x1c4401383510016 0xee2388c71914aa 0x1c8438843b98082 0x2c00480070dca) (w 0x8bc1958ba48e23 0x271c46982a70546 0xefc59747198342 0x1c6606087188e43))))))))) (q (q (q (q (q (q (q (q (w 0x1bcc37280290dea 0x271e00580070012 0x2cbe137819f03c1 0xd440138ba7138d) (w 0x2e9617986fa938f 0x240038351004e 0x1c00489c70016 0x12ac37d49c78016)) (q (w 0x2400389c70e82 0x6c5a249c78016 0xbb437a87030dfe 0x9c1a882f30de6) (w 0x2e9e00580070012 0x2eae23285190909 0x2e9c394802b0d9a 0x684257871d077e))) (q (q (w 0x1d045c682ed0dea 0x1c3728351004e 0x1c44392800b0012 0x1bca388c9c70e5a) (w 0xbb417986f50e32 0x1b941a88029004e 0x1c440058009000e 0x2c00480070df6)) (q (w 0x1c6629689408e23 0xefc5d549c788ca 0xca40d182a6971b 0x2e9e17886fa8653) (w 0x2c00480070e22 0xd42388c351004e 0x240038027174e 0x2e2a386c70d0016)))) (q (q (q (w 0x19141958479074e 0x1c0c00d82a3054e 0x304014870d0342 0x1c3606080290652) (w 0x9fc31c83e913d9 0x167c559859503aa 0x17400582fd0932 0x23fa02ec619004e)) (q (w 0x186402e82fd8b46 0x17742e987390df2 0x2c00480070b96 0x2d5c39e405d804e) (w 0x1740058009000e 0xd443888731052a 0xe8c123869480bb 0xf940f281e9017a))) (q (q (w 0x374020892f0606 0x167c25781070e3a 0x1c9438186ff0036 0x9437281a10932) (w 0x5dc0058009000e 0x644d68b8e8037 0x2e0c372872d0036 0x2c0048741004a)) (q (w 0x1cc401486fb000e 0x2c004870d0e22 0x3f40f4401b800e 0x1c94396826f16f2) (w 0x9424c8b830dca 0x1ca401586cd0e7a 0x1cc4014805d0652 0x1c343a080f90e22))))) (q (q (q (q (w 0x68c003800b0012 0xcbc332401b8036 0x6c5d440258bd2 0x240038351004e) (w 0x2e94384401b8016 0x2400383510036 0x26aa003c0270016 0x37c08240098182)) (q (w 0x66c14382a28017 0x9e0cc88a28037 0x92c2c34029833e 0x8a4341402b8372) (w 0x17654a889303c2 0x3f606e8533090d 0x9e45f874f004d 0xa4013802b00b9))) (q (q (w 0x148c2a3402b8ac2 0xadc17a81ac80bb 0x1dac37741058566 0x41e00385fb0c06) (w 0xeba0f4c1410245 0x1a3c0224247883e 0x6c194810b159a 0x1c0400dc0c102ee)) (q (w 0x192022c743010e 0x1c4794065800e 0xa1e0038a048497 0x141a151c0070bd9) (w 0x1c2864303800e 0xf6003803c8653 0x1f201dc0070075 0x1c01c407d800e)))) (q (q (q (w 0x1e600380788073 0xf5203dc00700f5 0x1c55a4351800e 0xfa60038b4287ab) (w 0x1a52003c00716bd 0x1054414441f84e6 0x37c3e9450790be 0x141c15d82bd0376)) (q (w 0x14ce0b080f48a1b 0x17b60ba84ed0a91 0x1bee22384e900b9 0x1bfe14182d50575) (w 0x3c008800d0de5 0x17ec49247038f0e 0x113c14686848e13 0x8c01085808e1b))) (q (q (w 0x20dc4fe88228e23 0x3400887348e3b 0x2602392c793001e 0x11ac236472d8bce) (w 0xbd417b804688db 0x178c19389468e63 0x192193c6630cce 0xb2a39cc3370672)) (q (w 0x170239ec2cd0a62 0xbc4327474f8b9a 0xc74407476b8b5a 0x23ce0d885989147) (w 0x24961d284e108e9 0x25624c0c6210c71 0x25402c805b1386 0x13843314959812e)))))) (q (q (q (q (q (w 0x27f62ee8578935b 0x1132375c6eb0899 0x135c3d34a059652 0x5b60b68548956b) (w 0x2b3615a80af050d 0x15a1bbc377130d 0x127c4ba405789f2 0x157c03980770f76)) (q (w 0x15e04b809300ae 0x1eea594c3591151 0xde202bc0570ce2 0xc743324b43865e) (w 0x1e8c24f87ba96af 0x10417288fc96bf 0x2de65b88b5e91fb 0x1eea5c1c3b30909))) (q (q (w 0x2de65bc879b096a 0x275a5c5c0c1054d 0xa0c5944b8f863a 0x2e3c4714ba585b6) (w 0x1e9c3dd86750f6e 0x1cc03b8b7909c2 0x15e02b87bf00ea 0x1dc039865b0a81)) (q (w 0x269c4d0848691c7 0x1d403988e306e6 0x238e28b84830f0e 0x1e4c45c89ab0f15) (w 0x2c1417080c1174a 0x1dc039807511c6 0x1e6c28b89410f5e 0x12d42af878708ba)))) (q (q (q (w 0x15c04b809313b2 0x107a02bc7bb16be 0x21c380841f84da 0x12e402b48e38e86) (w 0xe8423a40578f76 0x13d433343a189e6 0x1eea5afc3311343 0x15e02b879f0956)) (q (w 0x15325bcc4b30f0d 0x2de42918ba782ee 0x1e6c22484990f46 0x2de602b87ab095e) (w 0x238c34f860b0c59 0x5bc02183bb0d1a 0x153437d83e707c2 0x148c3a180870262))) (q (q (w 0x1a3602b87ab0892 0x10c2f08aaf0d1d 0x11d42a683e706ee 0x1e6c22483a50d1a) (w 0x21c38080f90976 0x148c0ee879306b2 0x15c3d587a308ba 0x1e1a021cb790f3e)) (q (w 0x148c22e8043134e 0x1e4c02b87ab0f46 0x1d2a021cb790f3e 0x238c34b83690d7e) (w 0x111c22182270c4a 0x17b42a6837b06fe 0x7741ac80870e02 0xb6c02b87ab02ee))))) (q (q (q (q (w 0x1a36251879a8c4b 0x35c15e828b13ad 0xe941f083b30926 0x15c3d5868d0892) (w 0x14743d3879305b6 0x1cc03b86250a2e 0xd6402b87ab00ea 0x10c5bc879f0f26)) (q (w 0x189425387868c4b 0x1e1a021c7bb0086 0x80c0ca82f91382 0xa0c37f81b103fe) (w 0x189604a809105aa 0x1efc3c384eb1351 0x1e3c4fd866f094e 0x1eac24c879f0c4a))) (q (q (w 0x1a3e2d6879300ae 0xbd455984bf0225 0x1e3c3c383b301ae 0x18944d38485090e) (w 0x16b4049809108ba 0xb6c51488a88127 0x80a37dc4b30f0e 0x22a40d8878705f2)) (q (w 0x24416a82830dfe 0x2bbc3cb474b812a 0x126432d87bf0f3e 0x15c3d589fb0cde) (w 0x189424c879e91c7 0x1e8c3d388e3160a 0x1cc03b85230a3a 0xd6402b87ab00ea)))) (q (q (q (w 0x12643d148e38b5a 0x1896312874b0f3e 0x1e8c37d80930f3d 0x80c0d381db0d1e) (w 0x18943c782f5040a 0x254048807511c6 0x1edc2d6879306b2 0xf62021c7bb0086)) (q (w 0x195c3d34091872a 0x15844df40939446 0x17ec30c87af0c4b 0x1d403b80928d1f) (w 0x172c02b87ab00e6 0x1bee134869e8127 0x16402d80930bf1 0x17fc4d2405b8f7e))) (q (q (w 0x1e9c5c786648127 0x15c3d580771446 0x17e63df807500e6 0x18e431d86490ced) (w 0x174c3db87b30d1e 0x1efc02d85f90bba 0x1e2c02b8097012a 0x144a02dc7930086)) (q (w 0x144e30187b70cde 0x17e63db85ff136d 0x1eec28987af1386 0x1eca33bc05b0bf6) (w 0x1edc32889a50b9a 0x16c021878b0cfa 0x17844a3405b8cee 0x1ebc02d87ba8cfb))))))) (q (q (q (q (q (q (w 0x10c3c586770c4a 0x15c08140438f26 0x74c25f875e80b7 0xdcc02d82ed0592) (w 0x1cc32886550f2e 0x10c0ee87bb00ea 0x12fe0c681ac80b7 0x1ecc3d384db127d)) (q (w 0x1cc03b86590cb6 0x19de02b87ab00ea 0x15ec18a81950561 0x1a3e2e985630b12) (w 0x17743db859f0a1d 0x6b40c68b548a1f 0xacc3cb84b30932 0xc743cf82ed0562))) (q (q (w 0x1994275878f062a 0x1efc28786631136 0x1640ee87bb00b6 0x16602180570f56) (w 0x1643c588b90f75 0x2d3c3c740598086 0x1cc3cb8373159e 0x16e02b87ab00ea)) (q (w 0x16c32a86770f7d 0x120c56185870362 0x1643d785610086 0xac022405b8f76) (w 0xb8407e80d909d2 0x12ec5828787128a 0x2b5406b85ed118e 0x1cc380807708ba)))) (q (q (q (w 0x10c3a1808700ea 0x1e6c02b87ab0a46 0xac257879e8057 0x6c43cd87a30f5e) (w 0x16142c383c50786 0x16c3d185231646 0x1643d785610f76 0x2be2015c0570f56)) (q (w 0x8bc1c040458a4e 0x12ec3cd40598452 0x148c259879f0e0a 0x16e3dd80570f56) (w 0x1e7a043c523163d 0x164c1d980870966 0x17e402b87ab0b3e 0x17ec3dd805b0f5e))) (q (q (w 0x16942c942298056 0x21c4d183b30f36 0x117411487bf09d6 0x16c3d784b30f3e) (w 0x1eec2fd80570f56 0x2e0c2c9405b8056 0x15c3d585230b4a 0x3d439e422988ba)) (q (w 0x16ac1d88015002e 0x1cc3d786030f6e 0xac3dd85fb0452 0x1e7c02d84830086) (w 0x1efc27585488453 0x1eac45c87af0a26 0x13ac4bd43b180ae 0x2c1408189450f2e))))) (q (q (q (q (w 0x1e7c1d8822905da 0x1eec03a807300ee 0x5dc29180430056 0x15c3d5805b0f0e) (w 0xb2a114c7bb095e 0x196407a83730c96 0x25642c983d7002a 0x1cc03b859f0c7a)) (q (w 0x1ce04b809500ea 0xefc0858b3b07c5 0x15443db80730f5e 0x17ec3c582e50082) (w 0x120c021802b13b2 0x16c3c381770a46 0x8a43cd80570f56 0x172c2bd40738f76))) (q (q (w 0x16b44c28639032a 0x1ebc30185610f6e 0x25c04a80759172 0x1eec01585fb0086) (w 0x164c1d9808680ef 0x1edc39087af0b3e 0x1e2c03985510f3e 0x1e1c114879b00ee)) (q (w 0x15c3d5852300b6 0x16e01587bb0bf6 0xecc3db859f0b25 0xe9454e83e30892) (w 0x1eac1e6879b0082 0x1e8c01585fb00ae 0x15e3dd805b1586 0x172c31d86490c71)))) (q (q (q (w 0x17ec04b8095126e 0x1ebc30187b70ac2 0x1a343dd802b00ae 0x16c3d187bb0f3e) (w 0x16c3d1878b0932 0x17ec3dd80750f76 0x25c04a80430056 0x10e1418a348057)) (q (w 0x15ea02bc0d711bd 0xafa02dc56702fa 0x72416440738506 0x1de0c781ac80eb) (w 0x199204ac3590dfd 0xd6445d40978646 0x4c39e417d865a 0xb320c7c287159a))) (q (q (w 0x1662114c0ed05d6 0x136c2a342bf831a 0xb544e443b18a3a 0x42448e81e48a1f) (w 0x216456a88668a27 0xf5600783d48bf3 0x220a33bc02b11ed 0xb42346c7f3039e)) (q (w 0x44377470182c6 0x1bbe015800f001a 0x862048c4330121 0x88c2de421984ba) (w 0xe1e1c383a88447 0x246a1d4c5691321 0xe24370438d871a 0x16f62b1874e8713)))))) (q (q (q (q (q (w 0x2a52370c72f1531 0xa5458b47438066 0x1d3e01a8b608e97 0x1c32014c0210051) (w 0x16dc51f470d8c86 0x1e2e16d8b288f0f 0x123c7c2e31711 0xac1ea400588ba)) (q (w 0x22c23c9c26307ab 0x2b243ed479782c2 0x4400687288f37 0x12123cfc02b001e) (w 0xb843c147a38e9e 0x73416447838182 0x1ebe13381fc8f57 0x28ac42784e110d1))) (q (q (w 0xac00683e88f67 0xb6c1a78b0887d3 0x5dc16d81088f6f 0x1efe2ee88328f77) (w 0x1f82458c05f0a29 0xa2c3fb48b98342 0x158c51e48e38ff2 0x246e1df83a891ef)) (q (w 0x9fa4acc1cb0401 0x59416542338466 0x262c404497b82c6 0x264608187f8930b) (w 0x26de4fe86411345 0xa2c16149bf874a 0x17a450242c386c6 0x1741d38137078a)))) (q (q (q (w 0x263c24286630cce 0x148c382845d133a 0x10f431a49c189d6 0x16bc31f49c38b96) (w 0xcbc13983789393 0x275e3068806865f 0x3d20a1c14302f5 0x16a446749d9802a)) (q (w 0x10cc1ca84008b53 0x3400886d88803 0x1d7a467c02b001e 0x4c46382ed015e) (w 0x1404282806493fb 0x12a41d745018056 0x15844e245058902 0x16643cb8594938b))) (q (q (w 0x2c0a3cbc02b059a 0x11a502c02b0022 0xac2d283ef0976 0x28f6275893e946b) (w 0x1ce20a5c14b0695 0x174c50047398056 0xac0088afe947f 0x267e2b1899e952b)) (q (w 0xac27f84fb00c9 0x186c1e5859689f7 0xac03243cb8b42 0x126015804880cb) (w 0x92a023c02b008d 0xac151424b8056 0xc0e01583028547 0x42194c02b0651))))) (q (q (q (q (w 0xac00640118056 0x3e015800e801b 0x1a1a8c02b06a1 0xac39840078056) (w 0xa340d989608057 0xfcc34a41b385b2 0xcfc19e806489ff 0x191c18085c2867f)) (q (w 0x165452b85988603 0x295e0d382b08e63 0x86a54cc2750ad9 0x135c4cc421b846e) (w 0x2b0e3098b869333 0x6b2216c42d07ad 0x2be614380d500be 0xa0257fc2e90f55))) (q (q (w 0x2c0e10182010472 0x5561f1815507cd 0x44006800f0e89 0x5ee0a2817a8e8b) (w 0x1a5a58bc2e91429 0x8f413f46bf8d7e 0xa211ec63d0c6a 0x3c4249463d8172)) (q (w 0x2b760b88adc9653 0x167259dc2590c75 0x18740074b5587a6 0xdea5b0c59d0c36) (w 0x12441684b79865a 0x2e0e2e789a48923 0x1a42538c11714e1 0x2562348c17502ee)))) (q (q (q (w 0x117c42d4959834e 0x224a5c3c99d08ea 0xf821afc35f06c2 0x148c43d4361877e) (w 0x255444243e190ca 0xefc4224b899116 0x265c4424b8f9102 0x1f4a5d4c8671116)) (q (w 0x217a5d6c7ed1532 0x21f25d7c8750a46 0xea25d8c8670a46 0x22044438863171e) (w 0x2ed617a82b09767 0x2ea64248ba9111d 0x22225dbc2f514ad 0x27bc2be4afb95f6))) (q (q (w 0x2eee04083729773 0x11744134bbd8106 0x15a44284bbf9052 0x11744314bc190a6) (w 0x2b243eb4bc390aa 0x2f16419880910f2 0x20bc4028ac90fa5 0x5c1d74bc790ea)) (q (w 0x24261428908875f 0x48a5e4c103106d 0x262c4194bcb827e 0x134a5e7c82f179b) (w 0x223a5e8c16502be 0x2f4e51c888b0b9a 0xf5a5eac963111d 0x18c1a5448d891a)))))))) (q (q (q (q (q (q (q (w 0x28e4332434b80c2 0x2f2e0588bca97af 0x2f66445860d1109 0x283a5edc39107ad) (w 0x1fd43ed8a0f85ca 0x29e653c883697bb 0x2f7e08185631061 0x1fe24ebc9d71009)) (q (w 0x6542c04be19172 0x1d1e142874697c7 0x2efc41489a70f8d 0x21444cb885497cb) (w 0x2f9e429884b1072 0x2c32579caf30e0d 0x141c3f34b0d877e 0x173c04b4507902a))) (q (q (w 0x221454687f497d3 0x1f525f5c88b1046 0x1fbc43f8861161a 0x1ce415b4b0d9086) (w 0x2fb65e986628e73 0x1e259dc2651675 0x57e0b0815f0166 0x1f1a5f7c2eb0569)) (q (w 0xad25f8c82901be 0x9640fd4bf385d2 0x216422e886697eb 0x2fe60b083e897ef) (w 0x2fee430852310ed 0x2ff6440860d110d 0x2ff430185ff10fd 0x1e6e3cd880c97fb)))) (q (q (q (w 0x280e333893f1405 0x20c25ffc1a11019 0xd4c41b4c0186a6 0x30161a9882e9807) (w 0x2124442891110cd 0x30261b18812980f 0xc3a471c9f111c5 0xd644074c0b8646)) (q (w 0x303e4c5881e981b 0x20bc44083211009 0x1bbc0078ba29823 0x21d25d1c00d0f3e) (w 0x2bc01c4c1389d6 0x2f965f2880e982b 0x7060e080e30e9d 0x6923a7c28b1041))) (q (q (w 0x13ac42546bf8d7e 0x29ac3d44c1790ba 0x212c4a088389833 0xd3c2834c1b90a2) (w 0x259a283c829102a 0x93c10b4c1d877e 0x1f5210bc30f0616 0xba4158424f934e)) (q (w 0x5760ae84d2861f 0x57260fc5231029 0x13ac413415d82c6 0x201a610c837105a) (w 0x2022611c8310e96 0xada612c8330e96 0xd4c4124c27816a 0x1fbc59087d49853))))) (q (q (q (q (w 0x30ae418888b10ee 0x30b618e832d0ff1 0x199c18e893b0ff1 0xac417b80d4985f) (w 0x304c4424c31856e 0x223c27588789827 0x305e60b88669867 0x286261acc1310a1)) (q (w 0x1dee3f5877b04ea 0x20cc41489971061 0x20124cbc825105e 0x2e0a50cc7ed14aa) (w 0x2045e54c378c06 0x30ee5c788629873 0x30f625f834b0561 0x18925d9c98b1765))) (q (q (w 0x223c3fa88230c06 0x1e45d14c3f910a 0xaca5d1c07b00fa 0x20c4574c4188fe) (w 0x310e0d88954915f 0x204a0aec15d01e9 0x21443f28853151a 0x21845468814988b)) (q (w 0x214a623c85f0fce 0x30cc42a4c4989d6 0x312e1ac881e9867 0x1fd2626c5ff111d) (w 0x17fc3144bff97fe 0x31461ac881c989f 0x10be217843b0c75 0x1f92629c32d1369)))) (q (q (q (w 0x1f2a62ac7fd0342 0x21924a6c813129a 0xaca62bc85708ba 0x174c5ab4c5985d2) (w 0x31762b1888a98b7 0x2124442891b10cd 0x243ea491b9116 0x210c3f7880710a6)) (q (w 0x3126624887698bf 0x222c424817310f9 0x2064275881298c3 0x2f4c630888e98c7) (w 0x31961458ab898c3 0x20dc433882310b2 0x7a402f810498cf 0x20b2091c1231796))) (q (q (w 0x31a643e8bcb91ca 0x1f8c42087531021 0x15443ed4c6b904a 0x31be49d880698db) (w 0x31c63f281bb1025 0x31ce42784491071 0x222263ac32d1015 0x22c263bc8830752)) (q (w 0x3454a48b180c6 0x31e627d8480952b 0x31ee42483bf10cd 0x31f641c84eb107d) (w 0x5c434a4c7f9092 0xc8c14283089903 0x31e60688c789907 0x251a642c56b0b09)))))) (q (q (q (q (q (w 0x189a643c4f509e6 0x322644388771512 0x20c2645c0cd0901 0x28b2646c82f0c1a) (w 0x6844cf43018602 0x10a41a483f8945b 0x22cc206822b0276 0x24fc4cf87870b12)) (q (w 0x8ae32988848277 0xd261d385e70af1 0x268203bc23500ed 0x9bc5a14235866a) (w 0xd4019858a84df 0x6e430b85f6866b 0x26862138584881b 0xdfa502c00d1409))) (q (q (w 0x2a525a1c08b011a 0x31da647c36d06d6 0x18343dc873b0276 0x2a8263bc8831112) (w 0x13ac37e4c9185ca 0x239441246fd8e82 0x3256472882e9927 0xea264bcb0b128d)) (q (w 0x1e64421860d0276 0x31dc448413b8e36 0x200a63bc4c10cae 0x2cf264cc82d050a) (w 0x326e3ce8b3d874a 0x2d4a63bc65318ed 0x11744094b538022 0x218c4c58866993b)))) (q (q (q (w 0x21544c58858993f 0x1f1c47287da9943 0x32964c588789947 0x20a2653c45d13e9) (w 0x219c60b8ca991ca 0x32b62a48bca9957 0x324e4248c7f1925 0x2a63cc05f18f1)) (q (w 0x1f5440e800b82ee 0x316c6244caf90ee 0x20e2658ca031842 0x32ce428884b0d46) (w 0x1f6a657ccaf10c1 0x21f441188670016 0x32d6624888a8017 0x1d7c15a81a909f5))) (q (q (w 0x28f443341a98902 0x233a51ec84b10ba 0x204a65bcb050646 0x32e64138c71149e) (w 0x304e4288c131929 0x207a64ac7bf0cc5 0x2db25e1cbc312de 0x1efa5b6c00d001e)) (q (w 0x1efe3318667063a 0x2022520c5691481 0x6ac1874cbb862e 0x9140a786d0997b) (w 0x1920a7c37906f6 0x1aea122c23f0282 0x5dc3ea41bf837e 0x22a43ea46d190ee))))) (q (q (q (q (w 0x10d42014cbf90c2 0x2ae655c88649983 0x210a661c60d10a5 0x18344304cc58c1a) (w 0x210c5468810998f 0x30244134cc98fc6 0x210c62d88249997 0x1fd43a98822999b)) (q (w 0x316c4294ccf906e 0x1e1a668c859104e 0x2d5c4144787874a 0x1e1c25c8b0c99a7) (w 0x33366668cd1074a 0x21241df8bd91209 0x16ac24f8ccd10ce 0x2212482cc770b5a))) (q (q (w 0x21fc42888410f0e 0x31dc2d589050f0f 0x1c12482cc770956 0xb7420a4ccd8a46) (w 0x129c0c7436386c6 0x23043518a3d032a 0x2f645f58bc905da 0x3344658888b1092)) (q (w 0x24144f785ad0b56 0xe9451d441598ee 0x16ac20a8786947b 0x2444414441598ee) (w 0x4ec2e9860d16ae 0x16ac20a89ef0932 0x1a7a3c3c4c118ee 0x251c245840d01ba)))) (q (q (q (w 0x2c341d18b151636 0x1ec43ba87330faa 0x218429183bf0fde 0x20c443b83bd0966) (w 0x130424c813b0f0e 0x16b4482841513de 0x301a1d1cc770b56 0x16ac1d18bd90932)) (q (w 0xe8e20a8c7713de 0x20bc43f8c5b1109 0x2cc43f343a38746 0x2094666882c882b) (w 0xea3c3c829104e 0x6544604905831a 0x6844604b0d8562 0x1c843a987c49663))) (q (q (w 0x316e52a87fc980f 0x1d6c3ff4ccd8fca 0x2864417475b8fce 0xe8e32b83a299ab) (w 0xbb44c5868f110d 0x19fe0ca867e99af 0x1f925e1c98b1785 0xe8c66b4cd9934a)) (q (w 0x195c4f78bc318ee 0x222a5e1c3a3179a 0x1fd432b8bd30126 0x180c35188490b62) (w 0x219c1d1888f18ee 0x8ec15b4bc39786 0x28044224cdb8472 0x2d5a66ec98b1942))))))) (q (q (q (q (q (q (w 0x2f3432b8cdf97a6 0x30543af4ce18746 0x31dc25185b299c7 0x3182672c3a31786) (w 0x33942d88657093e 0xe8c63b8bc319c2 0x231c0d888a69787 0x1fc4546881e99c3)) (q (w 0x12645d44ce5910e 0x2d3a66bc65719ae 0x12bc66b4ce783b2 0x335e63b8bc30746) (w 0x195c61f898b19c9 0x327a66bc3a319ae 0x2ea45fe813b1222 0x195c24c89ef0982))) (q (q (w 0x335c2d88bc30746 0x277c4334bc398ee 0x2b2266bc88f1092 0x1f6c4068ce59806) (w 0x223a674c83710fa 0x33746304ceb8c06 0x262c53c4cdd97a6 0xe8c5e18ced984a)) (q (w 0xe8c32b8cdc9787 0x337663b8bc30b62 0xe8c32b8bb319ad 0x2f0e63b8bc30b62) (w 0x31dc5e1849f19b9 0x337424c8bc299bb 0x287466c4bc398ee 0x173c4d287ec943b)))) (q (q (q (w 0x221432b887f17fa 0x33665e183a31102 0x21fc66c82f50d1d 0x31dc5e188850cae) (w 0x21fc5f4888098ef 0xe8c63b88050cae 0xe8e5e18885105e 0x2692049c5cd0125)) (q (w 0x191423a4bc38b9a 0x20943e383a50f1e 0x40c4c888270fc2 0x31de6258bc497d3) (w 0x1cf21d1c6530745 0xe8c3274cd981e2 0x1f9459087ca99bb 0x270441b4cef90b2))) (q (q (w 0x20bc472888499e3 0x21dc546881899e7 0x33c44144a8d8fd6 0x216267ac7170f2a) (w 0x15846334cf791ca 0x33e66798cf715de 0x31a267dcb750fb5 0x27044164cfd99f2)) (q (w 0x1e544148827106e 0x25143e34cff8e2e 0x40c4c88829104e 0x264652f82ed05e2) (w 0x33cc4c88cfd19fd 0xbb41788be89323 0x2fa66048cb894bf 0x208c3fa83630fb5))))) (q (q (q (q (w 0x30bc3cd4cfd91ca 0x33f417a879b86a6 0x20c252fcc6914be 0x20dc4128a3f0cae) (w 0x129c52f8a3f904e 0x188c32789910946 0x13541d18cf309aa 0x2ec438288489323)) (q (w 0x33dc5778a5f90ce 0x219c4a287da99fb 0x33dc4134cff985e 0x340632b8cb099ef) (w 0x33f2455c8ab0565 0x12ec3c384bb09aa 0xdcc04083da9a07 0x239c0f6826107de))) (q (q (w 0x107420c81ad118e 0x14540098015015e 0xacc158814901aa 0x20320f6c8b10296) (w 0xfbe67f83db91ca 0x135467b8cf903da 0x192c6818cf5097a 0x264426a8cf70746)) (q (w 0x33d467b41ed8c46 0x107632b8cd08833 0xf6446382611775 0x5459480f10ede) (w 0xf66159814901aa 0x239228ac6451155 0x195c5f548ab89aa 0x258411681be9653)))) (q (q (q (w 0x2ca40ee85791182 0xe9414582db08ea 0x1e0442487db1046 0x13542b088ab0e7e) (w 0x129c1ec841d052a 0x52c0f6864b0946 0x13543cd89911162 0x128c51f81ed094e)) (q (w 0x1354679414b83da 0x6fc0a58c68837f 0x4fc06a414b89aa 0x17ec4e140b18162) (w 0xe9435183610af2 0x33f43c341bf8ac2 0xd8632b8a0283db 0xefc3228b190915))) (q (q (w 0xf6660b8c7f1836 0xdf4226806f04ed 0x1f2c0ee81770a9a 0xf641ee84bb19de) (w 0x1acc60b852306a6 0x1bb434d86d5128e 0x1be38f879d00aa 0xf661b084eb0839)) (q (w 0x53418682090a21 0x1a5c1b980a30632 0x1a1c34282610d72 0xf1441188e7118e) (w 0xa4c2f680d70786 0x17e4242828b0522 0x158422e864714ba 0x21644338bb11806)))))) (q (q (q (q (q (w 0x20dc39f87810f7a 0x912051c4c107b2 0x2c415982b50696 0x9864608848848b) (w 0x2b340ca8cd11962 0x91426980910926 0x128c253865713de 0x2212048c14b0146)) (q (w 0x24604880a39826 0x13bc5ab85e900dd 0x209c67b831d09e2 0x12ec1f7841880df) (w 0x130403784eb03da 0x329a037c0910c46 0x2164433880d0ac2 0x28c048806f106e))) (q (q (w 0x52e2758c2e80df 0xc3604881ed883a 0x203456484a70fb5 0x24418688371806) (w 0x340443e406f80de 0x2fa4413406f80de 0x189432b8c8c8123 0x244577880f0fc2)) (q (w 0x7b416982ed05ea 0xbd4594409180de 0xbe43ed41ed85da 0x20345e4830d9592) (w 0x24441b8c0303da 0x195c546409180de 0x1f420f6c2ed05ea 0x32640818b3305f2)))) (q (q (q (w 0x20b418e81ed1006 0x28c048887d109e 0x329c433406f80de 0x21f465288748123) (w 0x1bc33c8cdc83db 0xbd45778be88697 0x31da1ecc2d305da 0x33b417882f91316)) (q (w 0xf660f68bcd07b2 0xfbe17682f5187d 0xfbc676830d1019 0x7b41ec88371806) (w 0x1be037834b0146 0x22a2186c1570de1 0x204c425828b05b6 0x193a1a5c7cb1812))) (q (q (w 0xf6603783a30cea 0x2d1447681951709 0x1f240df87cc87df 0xc7414289390833) (w 0x20541b187e68927 0x1bc617180088d0f 0xd2c17682f11999 0x1e1e413849f0972)) (q (w 0x1f7a3cdc45d1639 0xa2c17a8811180e 0x12d425c879b11c6 0x2ccc17a87fe8f37) (w 0x205418e828b0d0e 0x12d425c84190f36 0xf643c386750746 0xbe466a441980de))))) (q (q (q (q (w 0xa2c45487d305ee 0x106440d885f069e 0x209220cc3d905a6 0x1f1c5b18687896a) (w 0x1f823cdc829105e 0xbe43fc88e318a6 0x2efc407879b05ee 0x1bc1ec82d30832)) (q (w 0x1fec39087dc8833 0x19d41d184930f86 0xbb4179878705a6 0x1064178806f096a) (w 0xc74178875b07b2 0x124e1ec841905da 0x1f4c37884b51081 0x1e1c24988050fda))) (q (q (w 0xbcc17882ed00de 0x1a1a249c3d90832 0x1fe43f087c70de2 0xbb417882f30926) (w 0x1bc1ec87870832 0x21421ecc06f093e 0x12d403744199942 0xa2c16d89788927)) (q (w 0x1c8647788808d0f 0x2eca3adc2ed0c9d 0x1c8424983d90cae 0xf661ec8bcf07b2) (w 0xf661ec849f00dd 0x19d425a81bf1091 0x335a249c867110a 0x1bc1d18493096a)))) (q (q (q (w 0x127c1ec8859110a 0x2c243e5406f80de 0x204c3e582db109e 0x2b3c3e543d99812) (w 0xc7459988028927 0xbe432747219932 0xb5416d87c28f0f 0x22ae53787d48f37)) (q (w 0x25f2458cc351399 0x1c843e8493988d2 0x1f2a0a5c14b105a 0x52c413884f1622) (w 0x25f650f884a8e43 0x1f12359c6b3023d 0x26463fb88191592 0x11624e1c3a51049))) (q (q (w 0x255a4e6c63f0862 0xd4c5e24a1f8b9a 0x1d1e1a98746947f 0x1fec546cacf0f91) (w 0x2b243e44b09907e 0x2c66614883f0ff6 0x85a037c65300dd 0x9dc1be4b29813a)) (q (w 0x181c128858684ef 0x181c0de8586970b 0x2ece0b785488c0f 0x15160b785450f45) (w 0xe06045808d0701 0x251c44986071149 0x101c1fc46078d06 0x101e21b848c87f3)))))))))) (q (q (q (q (w 0xd4221bc2851815 0x445b6435183aa 0x1a4600e8690891b 0x8c235dc0210d75) (w 0x1c440134231878a 0x15160458544804f 0x1a4200dc2e10035 0x4c66c46918116)) (q (w 0x1e8e2ff8b828e23 0xc02193c325064d 0x68c45f43018b9e 0x30c23b4b6d8bc2) (w 0x29745b68683155e 0x30c27684769777 0x215c6538864978b 0x220c2b0806f106a))) (q (q (w 0x197c6584bc980de 0x197c60b88e4979f 0x2f3e32b8bce97d3 0x1e1e33785ad0f0d) (w 0x1f021b2cbcf06c9 0xc5c1428b3314aa 0x2f3c329809097d7 0x194c41b436586ca)) (q (w 0xd965e78365180f 0x29d25e7c5fd10a5 0xb5428782a10336 0x3026007874094eb) (w 0x1bda605c2e10f89 0x1bde0068011001e 0x3022609c5fd143d 0x20ba604c00d0022)))) (q (q (q (w 0x305e428885f194e 0x158441788b11109 0xc321b2c3650ca6 0x23941a98b570822) (w 0x1e7438f8859062e 0x115c494430d850a 0x1a12458c6750b56 0xc24152869702fe)) (q (w 0x118c230847302ae 0xc5c27984f50c8e 0x1d9443388e506a6 0xc3465387a10e46) (w 0xd9414285430982 0x172c44d44638ca6 0x20dc5e688371162 0x2f3638288249253))) (q (q (w 0x233c41386531252 0x14e428b84631052 0x305c5e483650a6e 0x1a6c369822288c7) (w 0x13cc27a81571906 0x90c60288e516ae 0x1cbc3d686ef110a 0x150c260830d0ac2)) (q (w 0x194c32185370a72 0x90c2b0882e8487 0x90e5e4836508c6 0x1174441856113e9) (w 0x90c41a885710ca 0x61b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,245139936282472748580551958532),(3,139101912670389),(4,3136275286093304504345),(5,623989487541756280034017345556),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,1967604203123510833862484647002116),(18,1024045),(19,2190755275814498921681595431780358),(20,188186834760201105790816354310),(21,136901614280841),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,391847256133115929),(34,53331616145440),(35,11275534473),(36,13423018121),(37,13423149193),(42,15089778950057228369924),(43,1040432681274646551),(44,59927142178848),(45,7248076835),(46,53332488675408),(50,13691617436),(55,9187514498682141180090),(56,14942214005766452543494),(57,252231819259592726),(58,855785096552456355),(59,11476992165),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,106663500726277),(67,53332153114694),(72,76170222400685421263020085),(73,7584178217),(74,3691421734),(75,68726724976693),(81,9298194964223440142438),(88,116558635663509),(98,10182836931263069331474),(99,10182981046451145187346),(100,10182981059645553156114),(101,10182981059645553180693),(105,810733705035423890),(106,954848893111279762),(109,2287648496959042609177),(115,10256632915856673923090),(116,10256777031044749778965),(117,55617339931267281554931848),(122,963857191877664914),(123,963870386017198226),(126,47834258989081),(129,123157383282747),(130,9187325324954648723604),(131,873787397950546031),(142,68725987041339),(145,75262495275046689679040658),(152,391859900986621981),(153,34088618950685),(154,436881603206488095),(157,70730646850518364977840200),(161,88521290481813),(165,8264979113518818107477),(167,144294678647088453969743795054987790475282),(168,123156577083445),(170,101553901350688712183808008),(171,562984042241605677),(174,66499000716590270525923474),(175,873803341943267476),(182,436900847075713049),(185,508966138702209097),(189,103914654646424),(190,68723168157721),(199,569516497928940579173858312344),(206,68725584338964),(210,10773132750418941878306),(212,66196547819683041766604948),(214,94569275629730),(215,98967590576290),(217,3691323427),(218,60480052076579),(223,77380144830871539423027273),(224,17115575191170419306506276129692844036),(225,10846928735012546469922),(226,10847144907794660253730),(227,727939572774482331711354249224),(232,1085495069048692899),(235,819750800968704162),(236,1035923583082487970),(237,1035927981531652258),(243,6510313489),(244,851282594758877330),(246,1135039062929571936),(266,1342104577746755623),(267,737844302162181460226912567322),(268,102266125508775),(269,1053946229137195179),(271,1342104578082299938),(272,1342130966160039973),(273,1342132618984276011),(276,968374537346662553),(277,126458535051366),(280,56630687973455),(281,97318457401512),(282,68725181423645),(286,77380144857964063808143528),(289,75264118759690552886116405),(290,76170148892979588765016216),(291,130305551278274),(292,252231819058356271),(293,139104396091548),(294,382851052867067929),(295,70727768735087457810923575),(296,32989107314727),(304,9298059801251386400804),(309,62127776063529),(311,562984042040238121),(315,752701396096126923164906487840),(319,97318457409704),(320,131953275027628),(323,7822248249101095469202),(337,132507057873052),(351,1044962120431870115),(353,32439284318230),(382,1085498367583641769),(384,37783101322572609528414267),(385,139103322218668),(390,8486488679886760656949),(391,846777347407683748),(399,968378385838825625),(400,68727060521013),(402,68727060521005),(403,117270416697594796721700868),(404,139103053717676),(407,563012079989489709),(410,6913015815),(415,139101912670395),(419,138551150198964),(420,68726054101069),(421,7896161326734449999931),(424,69823546725023656029962390),(431,118477608298068373619736582),(432,120409006514268),(433,463903200903503897),(435,68725584339004),(436,252231819058208793),(439,12819316918),(440,1040435979809480854),(443,4169450602749328039969),(448,4026990609),(451,1459212463790161989),(452,30830375736082308503060484),(454,3652793136153727483908),(457,13624737989),(464,562996688169050185),(465,128108541468858),(468,7181492294),(471,112163609419939),(472,68725987041360),(476,3800358079344857653273),(478,56631426146377),(483,12027664488512367419458),(484,12027736546106405347394),(485,1085494517682479270),(486,1121527164602867913),(490,113261375971486),(491,963883583378350274),(492,67707668137645190087868475),(493,1135006068318363700),(495,3579091728801565548576),(496,136354475982943),(498,436896997912944648),(500,113261375897751),(503,21193825639909836581321434401578368950032274604036),(508,1486237360290619461),(511,1058459725174702275),(512,119860459299015),(515,122608969900226),(516,53332622811168),(518,6912598057),(522,963886879764799528),(524,1135039062929473620),(525,1067476271016558792),(526,1135027516849209428),(527,2292105426830165765949484571869188),(533,463924643528065103),(534,963885232645791938),(535,9445818463006825767088),(536,9445818463007429746864),(539,562982392571445274),(546,563003286044123209),(549,12396644407632502292552),(550,12396716465226540220488),(551,53881774465043),(556,1008921229322191048),(557,1080987069898670280),(566,14647124667723489001476),(567,117571356758811707972272146),(582,8855364992571938938989),(584,8228216240208503824550),(585,7822104087728161775669),(607,94569275646117),(635,1947341606001797778061369811271684),(637,121510733455532),(639,145655974592827369775372087065332959723524),(640,123709890928812),(642,8302025742198999892116),(643,69521130672074322757730360),(646,4665484103397357041798155862425641),(647,32989040255012),(648,14610172612439680614406),(649,455617244879487314081169481736),(650,6936804533558204604467),(664,1035932928931324066),(665,963875333819523218),(674,17115778054888698879205630732732088324),(680,508960090515644441),(694,436883251936960537),(698,569517101801482508089267773586),(699,8560226109437798056007),(708,8389484604),(711,3579078224600491270169),(717,589329584920166268654129176598),(724,1040449724912836774),(734,62129789821002),(757,508960090381426713),(758,53332622876701),(759,981901273375367252),(762,138554573168874),(763,7382818854),(764,9298122900026426138646),(771,10323003935430875534498645089957017381335975641092),(786,60480052191273),(798,14124589081765086717061592231679492102),(820,8389361709),(827,113262516822174),(830,117269973957713831009583108),(831,101167216762901),(832,14499438098204019703812),(833,14499483139698522718212),(834,14647012050793696116740),(835,47832715681817),(836,14942159955973048942596),(837,14794631044877875544068),(838,1116993324109840424),(839,101167217483883),(840,3579010648063273607177),(841,1044962120432017571),(842,1582216129875072045039775274549252),(843,14610163604140780027908),(844,3186967),(845,14942204997467551956996),(846,3186987),(847,14351918195407746891782),(848,1008922878186094661),(849,60480052453449),(850,3219749),(852,3252501),(854,3350805),(855,3219755),(857,14351972229807048187922),(858,3219739),(859,2292152470062705267505270049783812),(861,210474893807931214330339803142),(862,3219787),(863,1541591888941272553707278082113540),(865,3350821),(867,3252519),(869,106663500726289),(870,981891382267494490),(872,1053965468308422689),(876,873800593164091450),(877,2711877),(878,3187015),(880,569483248557709473859642834972),(881,17780331217934466373546237974989029380),(882,873790697559441448),(885,14462751801482010001480),(887,1035941175671111782),(888,382846104058011673),(889,873787398353469464),(890,873797294629208116),(891,927851486079336520),(892,1053948976305422442),(893,117570913870297109673148422),(894,67707668191693884584075357),(895,34088551882790),(896,1004407182790541471),(897,927837191354384408),(898,463922444504834121),(900,127006881472551),(901,51682885574723),(902,119989023840512291612180484),(904,8486470648993630453907),(906,131954214576300),(908,463920795237367881),(910,76169189644240363620548646),(912,67707668155674983572414520),(914,927841590474686518),(916,1135013769598091388),(918,68726054035529),(920,8560329699376322068646),(922,873798394140835894),(924,918837140468826260),(926,8486331036854419472534),(928,954869784503271508),(929,2089281327771039405301756061679620),(930,963883581633183830),(931,3959857178),(933,11274772533),(935,136351656140851),(937,56628808704041),(939,32988906012713),(941,1153058409375260853),(943,828761848514101396),(945,959367887847751827),(947,138554236698714),(949,1153058409979240617),(951,968378385838825619),(953,8043600154838470156311),(955,100066833662009),(957,70730646958628397011312736),(959,1004420374849577106),(961,436895896656093206),(963,1139547611097014425),(965,47832447205401),(967,382835108740407321),(969,131405465313438),(971,8560329686730864517286),(973,98966247514167),(975,1135020367473262716),(977,68727060914217),(979,981897980142665818),(981,855785096552505513),(983,8560118005452542083121),(985,1008926177526521949),(987,563003283695132697),(989,436879402102603784),(991,131953878605916),(1097,14462598659850004201478),(1098,1582191371073917402547305542893572),(1099,2089303614319446410256819423412228),(1100,3800308533151081578537),(1101,8389492789),(1102,8389533749),(1103,12433456811741953523718),(1104,11073847394),(1105,837769594638147638),(1106,14351864145614343290884),(1107,62129588461606),(1108,3210012722792375926809),(1109,8633760830269782638616),(1110,13221249060),(1111,123160269340847),(1112,9187564045975026213039),(1113,68726859587658),(1114,1121523314097201315),(1115,62129789820970),(1116,837761893560393765),(1117,279256165937225753),(1118,53882177364018),(1119,7248601124),(1120,53881774612516),(1121,562982392772861988),(1122,1121523315238314150),(1123,1121496924677259414),(1124,50033483874324),(1125,56630956449871),(1126,1677910021),(1128,30789882757125),(1129,6912770084),(1130,68725987041340),(1131,843781),(1132,824258248953872534),(1133,1121496923871953046),(1134,68725986992133),(1135,1040432681274646678),(1136,1121523313090568342),(1137,102266796671027),(1138,8389361723),(1139,1121500773102297238),(1140,391859901724794905),(1141,5839167493),(1142,6912786470),(1143,8389533755),(1144,58830784872486),(1145,127558852591655),(1146,1121496924677128231),(1147,8389484612),(1148,53332488708128),(1149,1040432131384615062),(1150,508946892819038233),(1151,1071984270166646953),(1152,7584145446),(1153,188421),(1154,106663836426386),(1155,7584145478),(1156,562984042241630234),(1157,8389533788),(1158,136905372803077),(1159,508960090515644448),(1160,495452590436966473),(1161,495454789795766345),(1162,53332153090118),(1163,463924093772251209),(1164,32989107363845),(1165,9298212981920618840188),(1166,101167350997015),(1167,130857454854183),(1168,128651249950725),(1169,130857386434599),(1170,562999986905301065),(1171,1085495069049020623),(1173,139104865747039),(1174,2693476858882863341588),(1175,2693463348083981230100),(1176,77380144830941916288123055),(1177,136895640813640),(1178,70126220762173494508462216),(1179,59380205264969),(1180,14351958748145626693636),(1181,8389361717),(1182,7181344845),(1183,8389484636),(1184,463922444504809545),(1185,414377900465627161),(1186,414379000178581529),(1187,14315015698961427202052),(1188,1040435979809530006),(1189,508965588342317129),(1190,524941588389995759943209599014),(1191,279253966913970198),(1192,3578997143861528305686),(1193,32439284441120),(1194,7181492262),(1195,508967238280945737),(1196,70126220762172394527023240),(1197,391858252256043033),(1198,128656686538949),(1199,1139547611097522360),(1200,30790016974886),(1201,7584178244),(1202,127558852591727),(1203,463924642386993193),(1204,3209985700643312181256),(1205,30790016974870),(1206,117107921231941),(1207,53881573171255),(1208,9335137998564702781628),(1209,68726725288021),(1210,1139533315634217118),(1211,32439351566358),(1212,3209999211993493815321),(1213,122607896027295),(1214,7896161310237211942935),(1215,47833655304200),(1216,4888645092909316044309325229195438),(1217,117111142907997),(1218,1080962875004870708),(1219,508966138030923824),(1220,1121499673590669476),(1221,8389533799),(1222,436889298781020180),(1223,50583374045204),(1224,67706561323993564031967286),(1225,1153058409375244457),(1226,62129588052009),(1227,72544183289049822015209530),(1228,436899197473169488),(1229,4169401060405856100425),(1230,50583374045252),(1231,8389484580),(1232,495452590436917327),(1233,50583239802953),(1234,62129789829161),(1235,423386199232012313),(1236,53332622934041),(1237,3136275286093304504340),(1238,68726725238869),(1239,12684599388),(1240,60480052191267),(1241,59379332751396),(1242,270246767524986921),(1243,4612194975768520499268),(1244,53881573138485),(1245,50583239729172),(1246,508960090515800137),(1247,563012082002993225),(1248,309518863544760454524155592708),(1249,900822185760301114),(1250,56629412667433),(1251,56630956449865),(1252,77380144848943669944123561),(1253,62129588461638),(1254,633898146602654643219580125360),(1255,68727060914268),(1256,9445818463005818880111),(1257,563012082405646409),(1258,563003285574426692),(1259,1053968768722395188),(1260,963877533245440151),(1261,120409342460062),(1262,14832083052),(1263,62129319895113),(1264,3468402264857574121497),(1265,62128984006692),(1266,270248416993779748),(1267,423386199232012319),(1268,1121516168277606472),(1269,119861062352968),(1270,596758434119163686108693807280),(1271,15705358435),(1272,102266795630643),(1273,50583642480713),(1274,53881573171253),(1275,50583642480708),(1276,3579091739247060246597),(1277,1153058409979224233),(1278,9187302806956243468435),(1279,32439351566374),(1280,59380540809289),(1281,128655343722588),(1282,927837192025522216),(1283,122608365813934),(1284,112712626946228),(1285,436896998114320416),(1286,58829979689010),(1287,67707225352675996668706836),(1288,508939747201581097),(1289,32989308706842),(1290,1040435979876753577),(1291,981901272838471763),(1292,1035926881616838715),(1293,8560118005450527875111),(1294,70729982623616524029378644),(1295,508967238213836873),(1296,121502545199136),(1297,68726725288027),(1298,1053958868621434964),(1299,1153058407294894249),(1300,423386197420040217),(1301,981901275388715101),(1302,68726657818665),(1303,51683154124870),(1304,6107619398),(1305,68725986730013),(1306,75264155603631956639121576),(1307,436883252742365209),(1308,131957099831405),(1309,7248633924),(1310,59380809244745),(1311,72543814155991269300371515),(1312,508966138702258250),(1313,1080987070838218952),(1314,1053942376752324662),(1315,423386198426705945),(1316,120960574849045),(1317,562982392772878384),(1318,1117015867520950365),(1319,279255616248537126),(1320,119861129519199),(1321,123159933796447),(1322,3959857193),(1323,846777897163497635),(1324,53332622417941),(1325,126458065084500),(1326,53332018872397),(1327,76170591740946939628019797),(1328,139102851514458),(1329,58827831877673),(1330,139103254167648),(1331,139103254110304),(1332,16980426851),(1333,6510329873),(1334,139098422329368),(1335,58830784970802),(1336,15121510078609214046209153087049875460),(1337,139100301377588),(1338,114345842633481314923178852187587846651908),(1339,62129789739085),(1340,1135009372759720060),(1341,981883686088294459),(1342,963869287578779707),(1343,16980574314),(1344,53882177380402),(1345,441402797100326965),(1346,1582216135013560243774555336785924),(1347,62126366826537),(1348,8855491107651666583633),(1349,62129789599785),(1350,7379382229958327230517),(1351,508940846780317737),(1352,436900847008981065),(1353,265743167897616404),(1354,136353267695774),(1355,53882177216562),(1356,508960088367898649),(1357,62129588412489),(1358,360328106927792153),(1359,119855089795162),(1360,436882153163653145),(1361,1080990369439408224),(1362,436899197338927177),(1363,53332421550153),(1364,72541157423977005262118936),(1365,436900846606327881),(1366,563000536661114930),(1367,118780540864369113610452996),(1368,1393950398656808399067026775367510177429372932),(1369,1085496718383702214),(1370,65894058011268861448134741),(1371,16644792444),(1372,1117010361909420082),(1373,6198790603742216781847),(1374,68726725189709),(1375,51682885672982),(1376,128657222557782),(1377,14352066847730554765318),(1378,16644915299),(1379,46734747705364),(1380,436883252675256345),(1381,14499523693536048365572),(1382,7822248249101095469207),(1383,53330273804313),(1384,1080992568462663776),(1385,1053965465556934752),(1386,53332153114646),(1387,56630553681956),(1388,1085496718316462281),(1389,46734143701000),(1390,382836756598431752),(1391,1080992565509873716),(1392,1080990366486618164),(1393,128654940856372),(1394,120408603852852),(1395,123160000020576),(1396,47834259382294),(1397,563003285439995957),(1398,68723436593193),(1399,68725986992187),(1400,51682885197843),(1401,10201006085),(1402,136903492550680),(1403,970574310239565118282926260230),(1404,524942193923181557990164701330),(1405,136355147202671),(1406,51682885148691),(1407,855784546662473897),(1408,1071983718196240559),(1409,72544109294885952004866184),(1410,927840490963058740),(1411,594281041112291349212685435016),(1412,8265042163913600860219),(1413,8389042221),(1414,6936804533558607257673),(1415,3579091738697908314141),(1416,563003283695140889),(1417,508960090515644445),(1418,68726389317673),(1419,1040435979809628329),(1420,67707225433817214542741563),(1421,68725986779165),(1422,6912884786),(1423,51682885673030),(1424,563003283695018009),(1425,495452590168531017),(1426,139104327958618),(1427,508953492304863273),(1428,6044420523312590522178867751460883),(1429,62129588314185),(1430,7584202769),(1431,30789345812518),(1432,441399497625870377),(1433,382838957232504857),(1434,27808651428806301539606548),(1435,423386199232208969),(1436,423388948615307290),(1437,9445818463005819003055),(1438,109956867629073),(1439,1085496718383702182),(1440,16644923482),(1441,4161208337),(1442,309507074673070050851986391044),(1443,4612068855185597153305),(1444,9187518980837935972488),(1445,47832447229983),(1446,252231819058339862),(1447,1121500773102297254),(1448,5503361059),(1449,1008919577906888800),(1450,1071983719337189542),(1451,8389492795),(1452,963140926683791400864667795462),(1453,562980742968352793),(1454,436899197338689561),(1455,8389304349),(1456,8892371083904719020190),(1457,3800421137436625002521),(1458,138554371817629),(1459,959370087072440473),(1460,1121513417821560985),(1461,6107619350),(1462,62129319616557),(1463,1724175665335251888982071854546948),(1464,50583374045257),(1465,409875400349900825),(1466,423386199433338905),(1467,508937546970218532),(1468,562984042040303648),(1469,1751954682080706564),(1470,72846340961471986796920994),(1471,873801142919905404),(1472,47834259382345),(1473,563012083211132969),(1474,4169428085300074577967),(1475,981902372685652036),(1476,1135035764393869350),(1477,3136216739298148646937),(1478,463924094040727625),(1479,8855473093253559672903),(1480,436899197472923673),(1481,562984042040303664),(1482,4899495972),(1483,68723168157737),(1484,680074332206211092),(1485,83019638169685),(1486,68725986992181),(1487,508967237542551593),(1488,106180727260934236618593082678155732369412),(1489,9298240003517040574610),(1490,47832447229977),(1491,53332622835737),(1492,76171182126845789596090492),(1493,53332421566534),(1494,69519433418459216568131646),(1495,1035951073959657567),(1496,1135030265761988703),(1497,53332622934047),(1498,1121499673456353444),(1499,1121499673456353443),(1500,128658296045604),(1501,7971266779817403878831449719308292),(1502,13893099706),(1503,963886880972759098),(1504,1053968770869780564),(1505,62129789820969),(1506,436895898602479645),(1507,69521499606954696363524158),(1509,1008908579501768796),(1510,60453153633449323193344058),(1511,8634031051746929598548),(1512,990912328102305951),(1513,138554573144173),(1514,1135039055815073860),(1515,131957099831356),(1516,1135035764393869423),(1517,963883583378350277),(1518,623989487025184395575366434836),(1519,8634085135079263502435),(1520,837768498012176421),(1521,11073847364),(1522,64685353606639510147022906),(1523,72544183289049822820630612),(1524,8265105231898758266939),(1525,756688305986691125),(1526,1135039063197196380),(1527,824258248618221716),(1528,7896044216645155479575),(1529,824258248953856148),(1530,57732997076640522871013512),(1531,1135024768069632083),(1532,113262516879511),(1533,1053965472469172319),(1534,131957100691567),(1535,1135006073419169829),(1536,128655343566911),(1537,138550948364351),(1538,126456320278591),(1539,120409006506042),(1540,954876382378442836),(1541,819738698890788917),(1542,102266795712570),(1543,1080963974516498486),(1544,8855473085561541992550),(1545,508965588677959753),(1546,106663500767381),(1548,15033155601),(1549,69521130789177803707940946),(1550,3800470679781305147433),(1551,963870382325751862),(1552,9298167936026860560442),(1553,1053944579467051114),(1554,1080966177231274096),(1555,103366241058837),(1557,76170960720856716464554090),(1558,102266662002749),(1559,102266662002780),(1560,75263454537274165730443410),(1561,9298240000219713241181),(1563,563012083009773609),(1564,113811936993429),(1565,8855473100956046852167),(1566,623983744111104465563098087591),(1568,959375035143225525),(1569,11208056935),(1570,8634112170970813104212),(1571,8634112172070324731990),(1572,8634085149369223168093),(1573,131953610063935),(1574,1135039055815106667),(1575,62129655603248),(1576,128655075131455),(1578,954862088324022309),(1579,136353804877907),(1580,846777347407683732),(1581,954862082686672937),(1582,138554169589859),(1583,579420018833505913784975048760),(1584,9298240005718077407356),(1585,8265096208206829166646),(1586,441400597942853687),(1587,76170222797050573493338210),(1588,1135030263882711132),(1589,8486403096098664415304),(1590,76167935004428528421421129),(1591,1053941277240672348),(1592,7822239234750920949799),(1593,8265096218101628436561),(1594,136351522463805),(1596,986405429537317021),(1597,9298122893429356421191),(1598,8265096218102433816648),(1600,12961514535936590303655315639092953092),(1601,562984042241630250),(1602,60480052314179),(1603,117270416607518954876960772),(1604,72544183262020521629155434),(1605,990909029164687507),(1607,1117005970104869047),(1608,436882153163530265),(1609,9298167936027800846408),(1610,1080966173539663930),(1611,117270416530940167951876100),(1612,1008908583192756275),(1613,116561654915089),(1614,954863182399823926),(1615,1135039061854838870),(1617,1135009370880049176),(1620,963872583228031062),(1621,9298167937128117780566),(1622,8264979083278355759136),(1623,579423646127482590136440913940),(1624,9298212978621949624445),(1625,8486466160788306247764),(1626,9298212978621948969053),(1627,62266542709692423493099581),(1628,524942798422984821012014022712),(1629,1080962874132111419),(1630,846777347407716521),(1631,579420621525194965370460889138),(1632,1076488967493869762),(1633,1053958868487168084),(1634,1053952271417401416),(1635,1053959967998795862),(1636,8633977046488377516104),(1637,954865387798429759),(1639,9297996782747138359399),(1641,963872583228162134),(1642,1035930180957569126),(1645,99517682000020),(1647,1135039063197196347),(1648,75262384594575647331672167),(1649,7158165462447820128407),(1650,76169189383016742027436057),(1651,616563659809334224336228516002),(1652,9298167921732807229564),(1653,1135039055815106663),(1656,41874454672740831426009245066593435652),(1659,1135023666812911700),(1661,76167935004418082389794871),(1664,9298167939876896850045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473764,get4 s2473764 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473764 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6a1b2c6530839 0xf6e401880d09d6 0x25bc20ecc6311c9 0x208a231cbe908ba) (w 0x1cbe231886719f6 0x1cbc25d846314bd 0x2afc5f444638a2e 0x21f2397c8e701ae)) (q (w 0x239c06b872f0bf2 0x281c28b83db08c6 0xf6e0378653115e 0x118e32389af0a29) (w 0x239a28ac2f5144d 0xf6c1b245f99736 0x194c67843db861a 0x20b43ca87170c46))) (q (q (w 0x161a397c829104e 0x12141e283c3112e 0x1cbc419860315aa 0x2efc0378517101e) (w 0x209c41687950e2e 0x281c2fc472f9052 0x20a4413882d115e 0xc341ed87f90e5e)) (q (w 0x25bc40d43db80de 0x281c56a80d711ce 0x20bc402845d115e 0xf6c43a885110be) (w 0xc362b0806f061a 0xc3618686530145 0x76a1edc65710fd 0x76e102820104ae)))) (q (q (q (w 0x1cec102c98b1381 0x2adc432887b0f72 0xc3618688571106 0x202445887050ff5) (w 0x2b945ab898b0b96 0x14dc58288050a2e 0x1ffc03787fd0a72 0x172c45888108bf3)) (q (w 0x1c944118b570e0a 0x4ea397c45d12de 0x63c0ca891b1182 0x12e43b585ab0cae) (w 0x19d439782ed0eb6 0x14dc29c85170982 0x2f5a09dc36500de 0x212229bc31d0cae))) (q (q (w 0x4ec3828537096a 0x15841b2806f0a2e 0x174c32b88608277 0x194c09d886716ae) (w 0x174c1ed413b8bf2 0x4ee09d822b16ae 0x20bc41484b51799 0x8ae03788270a2e)) (q (w 0x8aa1b2c2d912c1 0x303c411413b8276 0xf6e2a285488457 0x1bfc15e81c10909) (w 0x18a20e0c2d51696 0x5bc2a6453784da 0x224c07086848a8b 0x2b5420681b50d2e))))) (q (q (q (q (w 0x2db45938bbb178a 0x117424283c3078a 0xf0c64240e18a46 0x112420f862c836b) (w 0xd54136837e8bf3 0x1cbe275898e84db 0xc323d6c5611619 0xec16648b18cb6)) (q (w 0x173440f48cf8072 0xb544a7491b903a 0xdae1b587aa9253 0x221c42185510fa9) (w 0xf5458147ab90ee 0x231c33b88e6929f 0x20fc59588769383 0x2c644124a2790f2))) (q (q (w 0x1f2c16d881294bf 0x2b9618b8b32956f 0x20b442787d11006 0x21d46028bac9633) (w 0x198c2e98c6e975b 0xb6c1ac837a9777 0x21f43ed882302ee 0x2f262e98806978b)) (q (w 0x21025e6c2830f1d 0x96c13f4be99992 0x1ff2602c63f0c6a 0x52c39087cb05c2) (w 0x22c432984a719d2 0x123c4e0414b8cb6 0x196c037853d0a76 0x221229dc14b1162)))) (q (q (q (w 0x26c435d472195ae 0x2f14390896f0632 0x20dc3c08bd91046 0x32c46498859110a) (w 0x129c251865713de 0xa54458865b03ba 0x52e29d814b0ca6 0x1faa35dc1771959)) (q (w 0x1c8641688190ea6 0x1c8427586bb1945 0x2adc65c46bb999e 0x28c35d87219996) (w 0x194c29d814b094e 0x196c03785171162 0x9ec0e682028147 0x1bcc5e686f48297))) (q (q (w 0x14ee3a086e50e6a 0x1ccc3ba87b10d29 0x1bce66188508d77 0x1bd640289851019) (w 0x1f5a458c22b1035 0x217a4c2c7d31316 0x327440a49b1993e 0x236c33b82ca956f)) (q (w 0x90c09d467785e2 0x6ba09dc0a30cb6 0xff421042438482 0x1fd4049888a978b) (w 0x15a42e14c0f911e 0x26164c287da982f 0x4ec29a865b00dd 0xbc41b5406f8146)))))) (q (q (q (q (q (w 0xdae1f486768277 0x302a29accc51081 0xec2cc46778f36 0x10e42cc4c0b87ae) (w 0x10cc2c944398b2a 0x22d46054433886a 0x164a45ac5a707ae 0x80a605c5990f26)) (q (w 0x17fc42943eb87d6 0x164c131861e9853 0x32d43314c358b32 0xf42cc4c3f9116) (w 0x12144334c538076 0x17fc2de4c6f9762 0x31de132861e8b7b 0x1bfe40c86ff1005))) (q (q (w 0x31fe42285ff1085 0xa762bf829d0c8d 0x21524a6c94d1095 0x1bc44224c299852) (w 0x2154642c7d70fe2 0x97412f8594991b 0x96c12b859484bf 0x7460e8800e9927)) (q (w 0xfaa64ec3d10b25 0x15443e543eb85ea 0x31b443e4c9f9072 0x2be43af4c6d9092) (w 0x10cc1ca8c0a95f3 0x21845b888429817 0x2e943e34ca18bfe 0x2852651c7f9101e)))) (q (q (q (w 0x73c1788ca58f2e 0x21e43db8832994f 0x1f423dbc7d7103e 0x32b640c882d0d0e) (w 0x158460e4cb990ba 0x2c0e0e78b029987 0x164a3dbc7b7111d 0xe542c94cc587ae)) (q (w 0x332e0ba837a9993 0x333644485d31121 0x20c2667c9ff1031 0x5bc20f4cd18b12) (w 0x3366322830a99af 0x20a266ec9390c8d 0x1a8c42e4ced8d46 0x33b6676882499df))) (q (q (w 0xe1e1c386db07f1 0x222c4478a411109 0x213c4c7885c8db7 0x289e513884e99e3) (w 0x213c41f870510b9 0x31cc42a4cf390ea 0x200c4ca87ea99eb 0x333c416499590ee)) (q (w 0x261c66b854c999f 0x2c7a66bc4490776 0x1f7a491c2bb1246 0x216267cc7c1134e) (w 0x208a1ecc82707b2 0x158c323441d883a 0x33f618c868299f7 0x2092292c52513cd))))) (q (q (q (q (w 0xe9442349e79656 0x1a4634883e699ff 0x18a2681c1770f91 0x3122e8c2730ba2) (w 0x1c3415e88a901c6 0xe7c34586970d56 0x4c422e8a5d0cd2 0x1ff456487ca8263)) (q (w 0x321c1934669909e 0xd2c4134327864a 0x287650e88588e1b 0xaea643c5a71325) (w 0x178c55e491f923e 0x3400786f88bc7 0xb6c3ec46f98022 0x287650e8854957b))) (q (q (w 0x1bb267fccff10ad 0x1b0e22581a50d86 0x121201fc03f07cd 0x1c423385210782) (w 0x71436286c90d02 0x28540e78796838b 0x69c0e482008783 0x117c22e885a8a43)) (q (w 0xdec1348c808d8b 0x10cc2014c8186f2 0x19fe33f84788807 0x329a682c6551065) (w 0x169c3274d078b4e 0x342e19682a09a13 0x251a686c56f0c8d 0xa9c14488a50656)))) (q (q (q (w 0x2162144c64716a2 0x1ecc439887d09ae 0x8940ef86be854f 0x16e45f862900b6) (w 0x1a5a0efc385078d 0x6dc1348b2f0266 0x38c342851106aa 0x63439842258a4a)) (q (w 0x177c33e4385802e 0x19f632a8372878f 0x207a597c3591251 0x24a662588091252) (w 0x2cbe4018b2f1031 0x1f14625cacf101d 0x2cbc4b58d0f8fee 0x343c40c496b91c6))) (q (q (w 0x206428e88169a1f 0x18e464981d69a23 0x196c65c4d138b2a 0x57e23f815e9a2b) (w 0x209a19cc3390625 0x24c268bc829010e 0x2efc4ad49319926 0x27fc68cc7c71052)) (q (w 0x1f344d4885c9a37 0x285e3628a169a3b 0x205a68fc61b0479 0x37c1604d2186b2) (w 0x1f6c411835910ce 0x2d9461883150cca 0x20c25b2c5cb0026 0x2042691c825147a))))))) (q (q (q (q (q (q (w 0x348c4ff881d147a 0x1f2c50b89a69a47 0x145c69188131096 0x92c28481790abe) (w 0x18c45b286550ca6 0x1d6c24f84b90b96 0x193c16984ab096a 0x19b2284c59f0cea)) (q (w 0x52615580d50292 0x1c28bc4551809 0x5260a482b70682 0xadc39c83370a2d) (w 0x21b451e883c866f 0x253239cc84d0c63 0xb024a6c6450d8a 0x21225b2c81312fa))) (q (q (w 0x349623c8d23874a 0x25345b28d27833a 0x1dcc42d494d8e72 0x291427082c11a53) (w 0x1b1423c84771a46 0x21cc2e9886c9a57 0x25346958b649a5b 0x2c406a8339069a)) (q (w 0x12d432e8337016a 0x52424f875b05a6 0x12e44c9864f0026 0x2c62cf86750956) (w 0x3565278bf10581 0x59a19bca451045 0xce629c84d30ab6 0x20da29cc0d5066d)))) (q (q (q (w 0x2d5c407455b99a2 0x14e406a8823129b 0x14e61a98c0c81ab 0x524058865b01aa) (w 0x1e4c0d881910a12 0x4c2c985990c36 0x264c3ad849f0972 0x19d432782d30956)) (q (w 0x28f2058c59f1566 0x204c40e8811066e 0x646509855a81ab 0x142650b86c51095) (w 0x212c4be8b6b1099 0x34b439c46c59026 0x1d6c0588b7c8f27 0x2c62cf86751326))) (q (q (w 0xf5c21680831a3d 0x127c25a8b7d085b 0x167c33a875b1326 0x127c21680b1057e) (w 0x167c33a84b51326 0x209c18e81908163 0x35215fc8591026 0x3194433442d8322)) (q (w 0x208a50bcd19063a 0x10b450b88a39146 0xc7468c42bf857e 0xafc62e842d1146) (w 0xafe1b78167022a 0x32fa216c56318a1 0x10b6321842d0ac6 0x10b621685631039))))) (q (q (q (q (w 0x13844d1893f1085 0x216c3b98488942f 0x122628486c5142e 0x1f6c411895b10cd) (w 0x196c2848489142f 0x1574008866d057e 0x187430c85530aae 0x336c12086370c7e)) (q (w 0x12d415482ad035a 0x5407b864f0956 0xf441d984b9093e 0x1d6c4c9801716fa) (w 0xab6058859f0cea 0x1fa469680290afd 0x13d427087690f4a 0xe9422783a1170e))) (q (q (w 0x210c270893e857f 0x285c36282bf107a 0xecc1c180d50a12 0x12ac058801716fa) (w 0x127c3ad8993096a 0x10b433a859f0972 0x1d6c32782d30972 0xafe2cf849f0cea)) (q (w 0xecc2ca81b11a35 0xc5461843a196fa 0xce408a81210322 0xb4c1d0861d0022) (w 0xe5400a80f70c9e 0x127c1b782ad07a2 0x2df415f865b0972 0x1d6c4c980b1002e)))) (q (q (q (w 0x3542cf86750956 0x19d425584b50eb6 0x346c4a640f78b3e 0x195c32c8509142e) (w 0x75c64986370b96 0x3dc30c85950362 0x193c16984ab0972 0x2c400b8b7d0766)) (q (w 0x127c33a875b1326 0x14b458f40f78b3e 0x20ec56089368243 0x2df41d981208323) (w 0x1c342e587390322 0x195432986510292 0x5400b82ad01ee 0x193c25a84ab0162))) (q (q (w 0x12e424f875b1326 0x12f4058c59f0cea 0x31744b7883681ef 0xecc55980d51962) (w 0x144206ac523090a 0x26c0db868501ca 0x6cc4bb8b810aca 0x1cac3238479199e)) (q (w 0xa2c16c87a90eda 0x213c3508819105a 0x32ac06a87eb107e 0x167c07b82f712be) (w 0x117465540d58162 0x6cc0a7830a81ef 0xc242e985e909e2 0xb642348b5711ca)))))) (q (q (q (q (q (w 0x191407b884b063a 0x14242608bbf156e 0x117442740f797ee 0x194c07b812190ba) (w 0x3de29c84150a12 0x148c5f289a70839 0x12ec65c41499956 0x53e05880f701aa)) (q (w 0x5243e38aef0fb5 0x35425d83d9029e 0x1f520a4c0b101ee 0x2a042b189230c32) (w 0x1f2c3e687cf0516 0x294c29c87c50f8e 0x64626b8548829f 0xab60bb89a7102e))) (q (q (w 0x25bc5608619123d 0x204a15fc8150516 0x294c15f89a7055a 0x20a44d3880e857f) (w 0x53c5298539057e 0xce64d38818857f 0x53c15f836f90ba 0x194c4af8a5305a6)) (q (w 0x3dc06a84bb0292 0xdba06ac0b10b3e 0x35432d850914a6 0xa9c52989a90162) (w 0x35432d86550162 0x52649f885281ef 0x2d43c98d2710b2 0xecc0b48ab30226)))) (q (q (q (w 0x121c242854901ae 0x167c17b84bb0096 0x53e05882a70a12 0x1ddc4ce813108ed) (w 0x1e1438387cb0fb6 0xa541ac814f0e92 0x4c605882a70a12 0x3dc098814f0f89)) (q (w 0x196c0588a530caa 0x268c41d413181aa 0x4c442587cd0976 0x195405882a70a12) (w 0x4c607b80d50cb6 0x213c25d86a11339 0x3dc098885d0fa2 0x35432d8655054e))) (q (q (w 0x196443b40d58162 0x198c41685d301ef 0x24fc07b413191ca 0x213c350847481ef) (w 0x21f41538130829f 0x109c44f436f8162 0x1041f183e702aa 0x6dc462883f0d42)) (q (w 0x1db466783690362 0xa2c3e882db0f52 0x4c42798819105a 0x213c43e836f0cb6) (w 0x35425386230fd6 0x31744b7436f8162 0x10fc54e43a19566 0x231444988491a46))))) (q (q (q (q (w 0xda456581b1036e 0x6cc145864713fe 0x216441b8c5d05b6 0x1e043ed87f51046) (w 0x195c65887bd0e7e 0x2c406a84a70cb6 0x5dc47c43d986de 0x10563ed887307c7)) (q (w 0x251c3b486fb0fd1 0x16428e85270a52 0x153c0f3837f0816 0x23745af86630a92) (w 0x213202cc35902ee 0x5dc02c841d91f2 0x164688854880b3 0x1ddc05882a702ee))) (q (q (w 0x19643ea4059894e 0x288c47285d30f8e 0xa9c25380590f9e 0xf6415384150162) (w 0x35425380b106de 0x2b2c0db8af680b3 0x293c0d98369153a 0x20f414583a508ea)) (q (w 0x205c3d2882b0fd2 0x14e41f187690e4e 0xf660bb841d06df 0x1f2c3e789f30f91) (w 0x117c0a743d987b2 0x2c41ec884f10d2 0xb4c32a8653094e 0x35402c84a312be)))) (q (q (q (w 0x154376815487b3 0xa2c50640558bae 0x1944434882d10ee 0x206402c86530caa) (w 0x18c20aac0b1109e 0xfd45d0441d89ae 0x5342e082bb14c6 0x302414584d90ac6)) (q (w 0x1f94413884d10a6 0x1c7c3ce87611026 0x24c411e85fb083a 0x172c125841b0252) (w 0x2a84413441b8a72 0x2a84415441d8f96 0xc5420e84d70f9e 0x128c493841b0cda))) (q (q (w 0x19bc32a865105a6 0x164253865312be 0x2c42cf815501aa 0x1dcc4a8405989aa) (w 0x27ac42d87cf0fd2 0x12041d7810481ab 0x17cc12585f101a2 0x1202082c66f0cda)) (q (w 0x19ac0038c05082e 0x12bc08283410556 0x4162cf895f0cde 0x105c4e68c9304fd) (w 0x260c02c4155980a 0x18c66d89cc875f 0xe445be415582aa 0xebc0aa8247002e)))))))) (q (q (q (q (q (q (q (w 0x2c42cf864f0556 0x2a0aac059095e 0x2e3ed882305b6 0x205c3e782db01a9) (w 0x19942e98c2a81ab 0x12cc06a865b0cae 0x21a2123c4db0932 0x217468a80df16d6)) (q (w 0x91c1d7c8190fa2 0xad405a800b062a 0x12cc24c81550c96 0x2c426a8059020a) (w 0x91e00b87308017 0xabc11f875f097e 0x167c0aa864b0016 0x2e02c84af0932))) (q (q (w 0x8e412089ed16f9 0x55639884bf031a 0x148c245831d17e1 0x174c2c48cd31146) (w 0x12641d7865b1856 0xebc26d80d50966 0x22a220bc4b30932 0xb6c48a83590c8a)) (q (w 0x105c3ed882310ce 0x11646898619075e 0xecc1e880630482 0x55400b8b7d035a) (w 0x167c05884d5020a 0x16424c84af0966 0xb6c020896882ab 0x208c433884902ee)))) (q (q (q (w 0x105e3ed87f510fa 0x2b220dca290f15 0x32c14780e315e2 0x251c35486851272) (w 0x6cc137870b0d2e 0x106c3e087490f92 0xd642918af314d6 0x5dc613810a815b)) (q (w 0x1f9c57a883b0082 0x12cc2388295015a 0x13bc27884af0932 0x2c8432d880e8197) (w 0x32c3ef87c5102e 0x32e26d84b30eee 0x32c24c84b3075d 0x12bc0058155082e))) (q (q (w 0x16408284b30932 0x219a005c0b109aa 0x21f441188731722 0x195c3ea40598fb6) (w 0x1a1c58888668197 0x148c20d410585b6 0x414137c82902ab 0x1f3c2e980ca820b)) (q (w 0x1f6c3e384db16ae 0xebc17a895f020a 0x106a065c0b10016 0x196c42d41059762) (w 0x1f3a216c86709b6 0x5543ed84db0cb6 0x257c1d780cb085a 0x32e058800b05ea))))) (q (q (q (q (w 0x203c5ab8657066d 0x208c26d88170cb6 0x257c05883af0196 0x208a065c00b05ea) (w 0x196c68043af98c6 0x32c25980b1054e 0x10b600582f512be 0x2fdc63783b30741)) (q (w 0x196c61083af085a 0x2c406584b3054e 0x2c17a895f0b3e 0x1c7450d837e8197) (w 0x1f6c43e82db02ee 0x14e425384a30092 0xa9c32d8c210516 0x167c0658499075e))) (q (q (w 0x2c400582f512be 0x1264153865b1a02 0x2c17a895f0196 0x543bf40cb8162) (w 0x2d3c47381d319c6 0xe8617688af140e 0x2be3af80af15f1 0x7440e98161169d)) (q (w 0x746176859f015e 0x5420180631879 0x74416681d315f2 0xf0426986570866) (w 0x257c153865b048a 0x2c426a80cb05da 0xd4416641d18b3e 0x7441d0848f0a7a)))) (q (q (q (w 0xa9c32d859f0782 0x2c406582ed12be 0x21645fb8d2483a3 0x1d7c05a86571962) (w 0x196c17682cd03a6 0xd4625384bb054e 0xbb415a83850ebd 0xd421d0c4bb094e)) (q (w 0x74465383a1021a 0xbb44af859f0162 0x167c653410d8196 0xea1a8c0cb03a3) (w 0xb3430d81d3193a 0x126425980f51382 0x4341a887630b3e 0x216a1d0c0cb05da))) (q (q (w 0xebe42e886709b6 0x10b63e78a0f0fd1 0x10fe3f58a0f0fa1 0x10b421f84db17b9) (w 0x74c06b875f016a 0x10b61768b4f11ce 0x1dc10c82370561 0x186415183950b92)) (q (w 0x1d7c068865d1566 0x1e5c1b681d30076 0x12cc4af80b1085a 0x1d8c1d0859f095e) (w 0x32c176810d06a2 0x5745e888e680ef 0x21f44c6884882bb 0x22cc10cc7db0fea)))))) (q (q (q (q (q (w 0xe5401d42379856 0xee2ca859303a6 0x17ec11b895d1491 0x195c0ae83f10076) (w 0xe8404080770cb6 0x12bc24c83510ec6 0xbb44af810d0966 0x2c42cf84d50196)) (q (w 0x2d432d82368077 0x12bc1c983f10352 0x257c05886190bf6 0x10cc66240778966) (w 0x12bc2cf80771992 0x11f40d440778932 0x126403f81d702ba 0x48c26940cb8ec6))) (q (q (w 0x1d8c0d4847d0cb6 0xe441e880cb0a7e 0x126400b85930b2a 0x7a423e84d28197) (w 0xac404082b50cb6 0x164c482840707ae 0x126425780cb0b2a 0x26bc15840818ec6)) (q (w 0x1cc40e98385082e 0x12bc24c876318a6 0x86449f8c2a8197 0x12bc3af80b50cb6) (w 0x48e0828822821b 0x186406580170219 0xec05880770102 0x1de259859f12be)))) (q (q (q (w 0x4ac0bb80ad0f89 0x13342a48547080a 0x11943bb80590996 0x11c406a8d1d14a6) (w 0x4c443e405994a6 0x23dc368405980b2 0x12141d989f91566 0x1f243e784650a92)) (q (w 0x294c2a481770fb6 0x12cc257849900ee 0x167c058803b12be 0x126403b8a531a3a) (w 0x206058803b0966 0x1d7c605847f072d 0x239c349836d119e 0x2dac24280d70766))) (q (q (w 0x239441684650ec6 0x20443e885d10d2 0xa5403b8a5300b2 0x167c4af803b0162) (w 0x74424c84af0966 0x24fc32c86d080b3 0x152447281770f8e 0x1de058803b0966)) (q (w 0x1dc040c1230fb5 0x257c01d80b11a3a 0x1de02c84990966 0x148c472865b1051) (w 0x2c403b8a531762 0x1de24c895f0076 0x174c43b86190b35 0xd6406f82db0cc6))))) (q (q (q (q (w 0x20643e8887d10ba 0x12cc24c805900ee 0x167c4af803b0162 0x1f4409089a680b3) (w 0x15c423140778906 0x198c3e589d508ba 0x1f6a03bc0770836 0x1de2418077020a)) (q (w 0x2b63ed89a910f9 0x32e3af80b50e5d 0x4160e987970591 0x4ec1b683cb07d1) (w 0x32c58b81cf11be 0x1f2c47287c7020a 0x120c25e854902ee 0xec4af8059015a))) (q (q (w 0x1f12065c59f0162 0x16403b80cb1352 0x1de058803b12be 0x32e058803b01ed) (w 0x1dc07bc8e5105a 0x257c01d80b1015a 0x19644c7814880ef 0x199c18a82b3016a)) (q (w 0x1212056c03b00b2 0xecc4728483177e 0x1640568a031566 0x2672056c59f0076) (w 0x12ec05688591a46 0x257c02c803b00ee 0x129c4d487da80ef 0xaca056c87d10ce)))) (q (q (q (w 0x26a43e44105935e 0x412090c3a5021b 0x128c090847b016a 0x257c03b80ad094e) (w 0x3472082c0b10076 0x2e1c1d2883b0976 0x2b40828ca90cb6 0x2c401d895f00ee)) (q (w 0xec05880ad01ee 0x1f2a056c07712be 0x212c07bc4a71352 0x2c403b80ad109e) (w 0x34b203bc0590076 0x147443940ad8a3a 0x2b60568663020b 0x196405680cb10f9))) (q (q (w 0x257c01d80b10cb6 0xec65480ad80ee 0x2c44af80771762 0xec0568c690a46) (w 0x32e4af80b100ee 0xd82090c03b11c9 0xc42091c03b015a 0x11d43228acb0426)) (q (w 0x130405c80bf023e 0x20dc60187810e7e 0x33f2095c6b50fb6 0x2d423d41498636) (w 0xc220aec3150566 0x4ac32288930422 0x1e043de89bb08ea 0x222c0ae88371806))))))) (q (q (q (q (q (q (w 0x149c09188491a46 0x129c2518cf70a52 0x2b4058807718d2 0x195c01d895f00b2) (w 0x48441540598196 0x31a402c81050a3a 0x2c44af8077015a 0x239441540598076)) (q (w 0x1f1a03bc9a90a3a 0x2c45e5807711ca 0x1de02c82f70076 0x1de03b803b06c1) (w 0x147449f86d10a91 0x2b46968662815b 0xbdc05886590cbe 0xec02c80770cb6))) (q (q (w 0x2b601d80b10262 0x191a065c09f1559 0x32c062829b16f6 0x103c4a3868b0d56) (w 0x198c23a822f026e 0x1702065c45f06ce 0x1afa090c3f50c1e 0xa0c14682c1036e)) (q (w 0x48e4a38b5906aa 0xe9443982a7136d 0x1964415412b909a 0xec17683d88263) (w 0x204433413780b2 0x10520aec4ab0103 0x1620d4c87d054e 0x1c2c44a41b785ea)))) (q (q (q (w 0x146438241d187ca 0x3417988ce83af 0x1be20f4c011001e 0xd345bc42198ca2) (w 0x19f4168422f85a2 0x2c14170822f0e52 0x441f483d5118e 0x2d4c0bb800d001e)) (q (w 0xb42117c1e90e06 0x8de1f483d506e6 0x8dc32a8b450f3d 0x1dac37b8a050342) (w 0x1c0c1178675096a 0x1b2c042802d03d2 0x2c140078011001a 0x7a61f483d5118e))) (q (q (w 0x2492117c59f1565 0x135c23a423788be 0xf542cc806e8537 0x3c008800d007a) (w 0xf41ea85988547 0xf60078011001a 0x135c3a2849f16a5 0x1bbc22f8475037e)) (q (w 0x343a083a5007a 0xa8c3d38011001e 0x1dc65b8666837f 0x27dc366806f0cb6) (w 0x19bc33a879f0dfa 0x343a083a5037e 0x1b6203bc00f0022 0x8dc39486550ea6))))) (q (q (q (q (w 0x7a439285ad140a 0x167c03787a70dde 0x44006874100ee 0x6fe2598077801e) (w 0x1c940aa84ab16a5 0x2dca151c07703d2 0xa8c38142c188ca 0x1dc24c8745037e)) (q (w 0x6fe06f8ad480ef 0xa8e03b84a30ded 0x1d0425d81bf0e05 0x1dc37b84b516a6) (w 0x1d140078011001a 0x1bdc25781e90e4a 0x24ba03bc2a300ee 0x1bdc1788a0502ee))) (q (q (w 0x30424f8b530946 0xfa41ea88c7160a 0x4400684990e82 0x233c2538703001e) (w 0x7a60078011001a 0xa8e0378ab50bd5 0x12643a080770032 0x1bdc0078011001a)) (q (w 0x2d4c25387030946 0x135c2a74351893e 0x5dc01e806f0f4e 0x1c0c24c87410c9a) (w 0x128c37b8449094e 0x3400880770032 0xd5624f8b53001e 0x1dc00c803d0545)))) (q (q (q (w 0x4400684990e82 0x1c0c25186f7001e 0xf624f8b53094e 0xd442d38af90a75) (w 0x129c0f48355007a 0x3c00680110932 0x640838b9e807b 0x3c006801100ee)) (q (w 0x7a445a86e483d3 0x3400883dd007a 0x277c37741e9801e 0x4403b801903d2) (w 0xf43a2800f001a 0xa2405e870283d3 0xb4c17989470342 0x236c16688a5140a))) (q (q (w 0x2d445b68647014a 0x1cd44638b0514ee 0x121c2b08587112e 0xb41f483d50462) (w 0x1dc00c86cb010a 0x148c007800d0022 0xb601e8745036a 0x3422e84af0e81)) (q (w 0xf43a2800f0022 0xb60f486f7005a 0x1bba042c5a518a5 0x7a437b8085005a) (w 0x180c006800f0022 0x1dc00c80850dde 0x1bdc007800d0022 0x1c643d3402d83d2)))))) (q (q (q (q (q (w 0x12d437b86ef00de 0x2d4c255874108ba 0x3c008800d005a 0x1d12042c03d0e8a) (w 0xf61ac803d0086 0x2d4c01e84b90e05 0xdac392803d805a 0xd345c98b7e8087)) (q (w 0x9d454386d905a2 0xf439a82df0032 0xfa41ea8043140a 0x3c006801100ee) (w 0x253c2d38ba2807b 0x3c006803705ea 0xf458280770022 0x123408389a4806f))) (q (q (w 0x3400880770032 0x197c01b8a05001e 0x28140498218806f 0x1ca43388085190e) (w 0x2d4c01e8b05006e 0x4403b8019005a 0x250a006c00f001a 0x3454a400f88be)) (q (w 0x462e68842801b 0x266200ccb2b1039 0x1544420402d8892 0xde3e9888110ea) (w 0x214440d81bf10e9 0xaca01ec7d310be 0xe943e4404385da 0x2165e7885480ef)))) (q (q (q (w 0xc5c14f8beb18a9 0xbc440e40bd852a 0x14b424241078fde 0x6d41df8810836b) (w 0x12d42558815156e 0x117c38c41e9893e 0xa2625588128433 0x206c32981e9102d)) (q (w 0xa7e2d3874a83d3 0xc401980730ea9 0x8f6498823c80e7 0x9241af80db1125) (w 0xa2c31386290882 0x926068806481b7 0xa8e414828b1029 0x14640bb84db0a91))) (q (q (w 0x218c3eb8879111e 0xa7c15f435190de 0x1584687803d0f36 0xa543238b1917ca) (w 0xa7e2848a5313e2 0x203a15fc0c11525 0x27c440987c515ca 0x2dd43288ac086ab)) (q (w 0x191a1afc56314da 0xd541af850913e2 0xd86296887286bf 0xdae30e861b0019) (w 0xe160e785a3167d 0x1e403e807b0019 0x1ee2ff888c80f3 0x1f640b84d71031))))) (q (q (q (q (w 0xe4e2ca84390c3d 0xe864328b6b10e1 0x213a1e5c51d107d 0x17fc3ea43d58a3a) (w 0xfa62b58a9687cb 0x100632b84010b91 0x1cf403f816119cd 0x33d41d8440585da)) (q (w 0x1ffa203c84f109a 0x1f3a207c7fb0e0a 0x218a20ac8011286 0x211220bc83b137a) (w 0x26f4420441b93e6 0x26a43e1442d9102 0x10fe095886e8873 0x2114424898b1081))) (q (q (w 0x19544b788248883 0x6c406b88c6889f 0x204422cc90116d6 0x16b44228841107a) (w 0x1a8c435447d8b4e 0x1944243852d17fa 0x14242d688c701ae 0x122624185a700de)) (q (w 0x2ff46598ac708f9 0x7bc15a80b50ca2 0x14242d682f5059a 0x120c25582b900de) (w 0x122423e448d8b4e 0xae42468acd03de 0x12ac03784b905ea 0x113c408447d8b4e)))) (q (q (q (w 0x265a227c4830a12 0x27bc241850912de 0x12362418be68913 0x122440b82191035) (w 0x1bc32a844f091a 0x11f432889ef0956 0x70a227c5a70b5a 0x1afc1418297170a)) (q (w 0x178402d41c3830a 0xa640e1405b96da 0x2dbc363857d0d7e 0x137c271805b0d2e) (w 0x87a0e1c1850ac2 0x173462788b70dc6 0x1a1436786e707f6 0x132c59680a90852))) (q (q (w 0x191c19a81851672 0x117c4808603120e 0x15841cf83a70046 0x9941f58596843f) (w 0x5840d583730e2a 0x23ec58b81cf159a 0xa5e02c84bb0b62 0x1a0a14cc32d1715)) (q (w 0x15fa1cec681073a 0x1a0c5b788930246 0x94321828d051e 0x2ba407e8b5f0bc6) (w 0x48e16d85dd1152 0xfae30289a10c4d 0xb421fdc4b50cf1 0x32223ec15b02b2))))))))) (q (q (q (q (q (q (q (q (w 0x326084810b0136 0x12262d182e90781 0x12360e785a31949 0x123e29180d70915) (w 0x1f944098c7106c9 0x19b422a80068a77 0x14f63398303180a 0x14fe3f4851919f1)) (q (w 0x33822a7c5230ffd 0xd4c2b6455781ae 0x15ae28189708abb 0x14ce5a78533118d) (w 0x1f2a2b6c5750e79 0x174c3f7407780ee 0x1ffc5b987f68aeb 0x25ba2bfc7c31002))) (q (q (w 0x165641388131782 0x165e42f852d10d5 0xe2302c9ef0c8d 0x1bc43e3403981de) (w 0x15fa307c285104e 0x203a14fc509053e 0x2ccc429461d9322 0x18c657185630faa)) (q (w 0x20aa059c0b300f1 0x23a43ee464d86a6 0x19763e087e50fce 0x19f63f082850fb9) (w 0x19f430789370ff9 0x135c4a2467d8ac6 0x20a4416882b0f8e 0x1a4e08187f9104e)))) (q (q (q (w 0xa7a127c24f1039 0x1a4c25a84a30ed6 0x12d425186550ca6 0xab4623429f8cde) (w 0xa2c45542ad8a12 0x32e415687c70f8a 0x27ec09b8c45007a 0x1424529829f05da)) (q (w 0x195432984a3096a 0xf6337864f0ca2 0x20ba14fc96f0f8d 0x20a43f088251986) (w 0x27ec0f489ef12de 0x194432a82ed0162 0xf433784bd0c9e 0x2092156c6530a12))) (q (q (w 0x1fe441387e10012 0x19f42ea80548013 0x1562b185430c8e 0x2fc27181710279) (w 0x200402a81170636 0x1bc41d2878d0e1e 0x194462f84bd0c46 0x142415680090082)) (q (w 0x193c169803d0ca6 0x2462d86550cde 0xb4c156803d0caa 0xab432e866f0c9e) (w 0x1fec5f5883880ab 0xf4156800900aa 0x1954337864f05a6 0x1f242b18b3080ab))))) (q (q (q (q (w 0x1543e187cb0f82 0x193c169865118be 0x156156803d0cde 0x1f343e7852d06bd) (w 0x4f632a86530f96 0x5c640b89791055 0x5c429689a706a9 0xafc41441718a12)) (q (w 0x15fc09e81711096 0x195402a876b11c6 0x1424337864f05a6 0x26e202ac2ad0ca6) (w 0x191a09ec8310ac6 0x238c09e83170c62 0x1fe4571896e82e3 0x117c3fe417182e2))) (q (q (w 0xc5c20e42ad9002 0x20aa15fc84f104e 0xafc22f88691592 0x14e430e8171055a) (w 0xa6e22f829a82e3 0x1f2c3e787d100ee 0x193c169876b02e2 0xafe5528a5e82e3)) (q (w 0x20fc3e886f11005 0x209a15fc2bf0fd6 0xd563fe87e514aa 0x20043e7860f0f1d) (w 0xd5415f883d0fd2 0xd7e22f8354857f 0x1fa43e7878f1099 0xafc32282ad06be)))) (q (q (q (w 0x194432a865302e2 0x19bc02a849f007a 0x205c1b1886a82e3 0xafe3f487cf1056) (w 0xd7e22f828b0c09 0xd8e1af829b1059 0xdbe40c84d706dd 0xd7e1af89c306c5)) (q (w 0xafc1af836f0f89 0x4dc622835f826e 0x127c0b882ed13f6 0x1954329803d00aa) (w 0x19bc32782d30ca2 0x1fe409e880e807b 0xbcc3c385090206 0xf425c82f7094e))) (q (q (w 0x193c32886550ca6 0xf7c242403d8cde 0x1f1c41281770afa 0x1fe445c8829105a) (w 0x20aa02ac10317be 0x154081882908ca 0x194432a865314a6 0x12cc25584af0932)) (q (w 0x3544344055807a 0x1c2c548822481ab 0x1f2415e81b31702 0x269c38387490f0a) (w 0x1f1a09ec4650516 0x152209ec13d1722 0x5dc48b881b0016 0x14e409e87c51022)))))) (q (q (q (q (q (w 0x4f6232853f08ca 0x119409e83390fa1 0x311c0058d1c827b 0x15417680d5027a) (w 0x193c16986510caa 0x12ac52984b3095e 0x194c337803d0932 0x1f3456487fe8017)) (q (w 0x15629c882910ba 0x1dcc06ac5631501 0x14e4471896b197e 0x35440b413d80aa) (w 0x238c02a813d103a 0x12cc005876b13f6 0xb4c01e84990956 0x194c32a86510c9e))) (q (q (w 0x29543f1400b8cde 0x20a201ec7fb104a 0x119440b40d594fa 0x3074435413d902a) (w 0x119441e87e9102e 0x1d4c41441718c82 0x126440a87e710be 0x195432981710367)) (q (w 0x2c2d5859f0b5a 0x89606e874282e3 0x1fa44008a551055 0x16b406a846505ef) (w 0xce632a86530016 0xd8e42f895510c1 0x1f3c4158c9110d1 0xc541b184650fd2)))) (q (q (q (w 0x6c42b6818d1312 0x1d8c32884ab0a66 0x167c2d6833905da 0x12cc32a86530016) (w 0x1f3a0b8c49902e2 0x1f9219cc7cb08be 0x20e21b7c7e908be 0x21421efc83d08be)) (q (w 0x213220ec86b08be 0x2f441343d587aa 0xce417186450caa 0x5c41b78509094e) (w 0x230400585ad0ca6 0x16b41b786410342 0x5c400585ab07be 0x190446040bd8ca6))) (q (q (w 0xb940bb85128a7f 0x65429f884f0a27 0xab4176818f093e 0x129c19c8041017a) (w 0xf7c2d6836f0a12 0x167c32981710b56 0x191429d40bd8016 0x194c0b8841d0b5a)) (q (w 0xab605e800b0b3e 0x117c40b81bb06c9 0xdbc20e80bd055a 0x167c2d6864502e2) (w 0x335205ec6530016 0x16b406a852d1282 0x1954005859f017a 0x20041d289c482e3))))) (q (q (q (q (w 0x16b40b887e910d6 0x5c6329800b0b3e 0x1bc452a86550f8d 0x2b741dc863c855b) (w 0xb9402083a508f2 0x1e343288807127a 0x1f0c05e8ad70ea2 0xab60b884a7055a)) (q (w 0xab43ee824d0f81 0x16b40b884a7074a 0x1f4a156c00b017a 0xab440287ed0de2) (w 0x129c005859f0b5a 0x1c6442e417182e2 0x12e4156caa710ea 0x2f4005859f094e))) (q (q (w 0x12fc4fe85328673 0x19444f78b0d0682 0x167c2d682ed031e 0x20a21b2c4710016) (w 0xa7c4b7882f16c6 0x19542cf80bd03d2 0xd941568a690016 0x5c405e800b0b3e)) (q (w 0x19441af42ad8672 0x2c2d585ad0eee 0x195432984710672 0xab6156849f02e2) (w 0x63c0ca86511771 0x16b419c82ad05da 0x5c41d2800b0b3e 0x65446942ad88e2)))) (q (q (q (w 0x11c415f82ed031e 0x167c43585ad074a 0xce632986550016 0x12e442d891710d1) (w 0xab44358339094e 0x194c005859f02e2 0xa441ed4171817a 0x191c2a3840d0526)) (q (w 0x1c6c41284a71076 0x20fc42085610fc6 0x20fc1e584d70caa 0x20f42cf85ad017a) (w 0x2c2d5865302e2 0x103428842ad8972 0xa4c148868501fa 0x6d432383c50786))) (q (q (w 0x195441289330ac2 0x1c6c3ae80bd0a86 0x20f42cf88410f32 0x1f8c15687c90ca6) (w 0x2c2d685ab02e2 0xce626b89a8836b 0x1f240da883f0796 0x16ac0b8883d055a)) (q (w 0xb3a0b8c6530016 0x16b439041b5821e 0xab632a81710016 0x25bc3f042cf8932) (w 0xd964f7896686bf 0xd941df89ff1051 0x6ec4f7829f05ba 0x16b416789ef06be))))))) (q (q (q (q (q (q (w 0x2c2cf8651017a 0x16ac2d68c6b0caa 0x6ee005859f0caa 0x7a468889410365) (w 0x16b415681bb1022 0x194c00585ab0b3e 0x21420d9c655017a 0x2c2cf81710932)) (q (w 0x165c4d341bb8366 0x206c3e981bb10be 0x194c005859f0366 0x21440d9c4b3017a) (w 0x6ee0b8800b0b3e 0x204c3a98655104d 0x5c400585ad0fca 0x210a0d9c1b30376))) (q (q (w 0x1d8c32885331886 0x20e4259803d05da 0x16ac2cf85ad1082 0xf60d981710016) (w 0x1fb43e98c9110e9 0x6ec4a083628377 0x15b40c68989062a 0x19442998a530362)) (q (w 0x16b417687630956 0x2f4329800b0b3e 0x3520ddc1b30966 0x2f401e81bb0e32) (w 0x16b450c800b0b5a 0xf40dd800b0b3e 0x2c2d681bb14f6 0x212a06ac03d0ca6)))) (q (q (q (w 0x35442688510e32 0x2f4329800b0b3e 0x20a206ac03d02e2 0x354415882f0e32) (w 0x194c005859f007a 0xd5201ec655017a 0x5c400585ad0932 0x144a05ec655007a)) (q (w 0x1f2c42781950082 0x127c14388390fca 0x2f417687110932 0x167c2d6803d094e) (w 0x6cc0b8800b0b56 0x1f342a8885c8017 0xfd427f403d90c6 0x3560e585a8817b))) (q (q (w 0x21ac43a858f1009 0x1bc43fa41718fa6 0x1f6c42c8849101a 0x6ee3d9893a8367) (w 0x34220e5c49f10b5 0xabc1a241e985f2 0x302a143c147047e 0x10d430f8cc100fe)) (q (w 0xa7c6648402853f 0x1f540df881c853f 0x279c41942ad90c2 0x189a157c831104e) (w 0xb3e42a8cf51852 0xb3a1a2c0930fc5 0x2a6c431435f944a 0xd8e41d885d10c2))))) (q (q (q (q (w 0x1221b2ca3f1065 0x19e44c9436f896a 0x6dc1edc5a70773 0x30d2201c65300de) (w 0x914269843307ae 0x155425a8559093e 0x196c32980150806 0x1bc2d38993036e)) (q (w 0xff414f440385ea 0xa7c12284d2853f 0x1564024895900f2 0x196c3298555096a) (w 0x1bc2d38993036e 0x169c4c9867905ea 0x100c329806f036e 0x20dc048880c848b))) (q (q (w 0x33a2048cc5d10b2 0x3174633429f9962 0x196c25a829e8807 0xa7220ec653048a) (w 0x158c2e983a508ba 0x1f543e487cd1a16 0xa764718677168e 0x212c3e5878b1025)) (q (w 0x238c201829d09ff 0x1ffc63287f6853b 0x13fc14e87f915c6 0x8e40d7429d91c6) (w 0x2d2449a82470807 0x12414e82f1039e 0x169c32d8653083a 0x24d214ec24500de)))) (q (q (q (w 0xa7a201cb490806 0x91414e8653093e 0xc0443b42458cb6 0x1174568882d10f2) (w 0x215214ec36312e6 0x30fa14ec29d06be 0x31845e9829d0ac6 0x12e432d8653094e)) (q (w 0x32c4048429d848a 0xa7425c81b7094e 0x914037865b0ca6 0x2062048c2450976) (w 0x5544014245983e 0xaec14187c30ffe 0xa7624c84ab06b2 0xcdc14fc89b0fed))) (q (q (w 0xa76329829d1046 0x804123827d035d 0xb843fb42bb8406 0xa74180c79b0f8a) (w 0x24425981b1039e 0x169c1788402853b 0x342415d867886bf 0x9e41c944038b4e)) (q (w 0x9e4649828084f3 0x120426a8bec84f3 0x166400a839101a6 0x6bc02f80810e62) (w 0x91c024827903fe 0x6bc03189cc80bf 0x1fe2069c1f70486 0x7de32d8b571136)))))) (q (q (q (q (q (w 0x30bc65786610b11 0xe44240865b016a 0x13ec18087310b32 0x7fc13e808103ee) (w 0x17c069805f0092 0x91c1af84030c96 0x12642d38653053a 0x12cc25780490956)) (q (w 0x6dc1dc405f8122 0x194c2d384ab00be 0x11241c3405f8122 0x258c1f586db0c4e) (w 0x223c4428bd91116 0x34e32984710982 0x7b45e989ef0122 0x19920fbc65300be))) (q (q (w 0x7dc329831517a6 0x2420fbc0910956 0x30e426942438956 0x2f14521845b0cb6) (w 0x31e403c806507fa 0x13ec6208c8b0902 0x1242fa81db0356 0x194c12186788357)) (q (w 0x12cc25781aa83b7 0x7dc5db81db0eb6 0x194c02f80910486 0x2e3c1dd8ab08357) (w 0x1cc5a68a4714d6 0x261416b80df11a2 0xccc25988b10506 0x2ea4291844117ae)))) (q (q (q (w 0x1ce32989b103da 0x7b45e989ef01a5 0x196c60840d38ca6 0x12bc2208bfd0d46) (w 0x12644d881ab01a6 0x194c048805f0486 0x1264257807281a7 0xbc417a86f50122)) (q (w 0x12ac329805f01a6 0x255c44040738122 0x27bc5fe84411222 0x12644d840d397a6) (w 0x194c25581ed01a6 0x17c04880730b62 0x210c488886080e7 0x37435d40d390fe))) (q (q (w 0x28cc585872d0916 0x276a0d5c3bf0a46 0x14cc4638b4f01de 0x20740a5858b0362) (w 0x12cc02487d502aa 0x16b44f7809105ea 0x14d41df860d00e6 0x12cc3ea40ef80be)) (q (w 0x185c07789d70356 0x27bc048860d0c2a 0x17c29a865317b2 0x52e569887481df) (w 0x126425780ef198d 0x2d220d5c58300de 0x195c03941db832a 0x7de32d883283db))))) (q (q (q (q (w 0x91e43c829b1649 0x218c25c89d510f1 0x215425d8845074a 0x91a13cc4a70966) (w 0xe9413c888f0972 0x12cc25d8855108a 0x9e60678bee848f 0x9f63b7807500f1)) (q (w 0xa063e8851d0f9d 0x220214ec2750ab9 0x5dc3ed4333975a 0x5c4428435f90fa) (w 0x1f441408aa882e3 0x91c3eb42818f92 0x4c622f8130870f 0xe4641e89df10b5))) (q (q (w 0x219a1c9c86f10d6 0xee6439887d0a32 0x1f6a1f5c4d71765 0xff63e587cf06ce) (w 0x223c3fa88fd1091 0x21440428a1c8807 0x4e00980f4810b 0x1e200ac0150249)) (q (w 0x3c403c40998132 0x1e6066807881e3 0x482066c1b7026d 0xb8414c40f58ad2) (w 0x49664c8b188243 0x122a09bc1b707b1 0x23ac00242998a46 0xa5e2578296800b)))) (q (q (q (w 0x3202029c05300b5 0xcd4303405b85ca 0x21f4224888e87b3 0x5ce2e78172883b) (w 0x5b2065c0cb0339 0x67c4d9416d8a52 0x12cc037419d8bc2 0x86425d8824833f)) (q (w 0x1bc413882b1052 0x20a222dc4a7105e 0x209410c84d3893e 0x20bc4158827096a) (w 0x87c23a44fb80de 0x87e28e84d708be 0x20b427fc4d707c5 0x20ac22d87c709f6))) (q (q (w 0x33b222dc82700de 0x180c22d8499095e 0x1f1a27dc82f1066 0x194c415426f84de) (w 0x14662e989dc8a27 0xfba299c49908b5 0x1f843fc85ad05e2 0x3740d88743118e)) (q (w 0x1c2c47680a701ae 0xefc1de84850916 0x1f1c41280490a46 0x12ac25984af105a) (w 0x158438b87950eb2 0x2c41b882f08b6 0xfbe299882909f6 0x122c47680a70449)))))))) (q (q (q (q (q (q (w 0x5543e340a7890a 0x116c40788290966 0x20b2112c3ef0a66 0x89622d82250956) (w 0xfbe245891d11e1 0x116e3fc8be10241 0x89422d81db0241 0x1f1c0248ca30ff2)) (q (w 0x1fe417080088243 0x194c5b9882a8013 0x193c00482f1101e 0x11c409088370ce2) (w 0x12e43e384b508ba 0x20c2004c82d09a6 0x20dc090c9630ca2 0x167c41987f9113a))) (q (q (w 0x242d28825074a 0x144c41b4009844a 0x195c4b1883083b7 0x2c4090883288b7) (w 0x116c4154121844a 0xe94090883709c2 0x20b441280b11066 0x20b425a82250012)) (q (w 0x182c34f83c68013 0x112420f85f90c5e 0x116e29485448243 0x150c26b85131841) (w 0x1f1a004c4710012 0x149c22484b3174e 0x1d6409044d3905a 0x134c22d87170f2a)))) (q (q (q (w 0x20b400488270892 0x134e257882488b7 0x116e004882708b6 0x13ee27884dd03b5) (w 0x20b4259849904dd 0x13bc26c81da84df 0x76e41684fb08b6 0x195c41b8c2d0ab5)) (q (w 0x2c41b84db1056 0x76c419803b105a 0x12ac41341db844a 0x4a004c1db0012) (w 0xb2446381db82c2 0x276222dc2ed03a6 0xbb416488c702c2 0x20a429189bc89df))) (q (q (w 0x242558499105a 0x12bc41280591066 0x14ce11282ed09f7 0x89229ac5391531) (w 0x17ac41244fb89f6 0x55424c88288a77 0x14cc40787c7105a 0x14fe0b5837e8a67)) (q (w 0x243df435786ae 0x89429980b1106e 0x194404988308a8b 0x20cc27d82f50fc2) (w 0x151411285330162 0x24ec41b44fb8966 0x20cc47e84d28a67 0x134e25987c70016))))) (q (q (q (q (w 0x14ce3fc80090a65 0x2f843f084d309f6 0xf0440744d389f6 0x169c684867104de) (w 0x203c17884d3044a 0x20a4255882d02aa 0x134c25987c70932 0x30ba137c4fb0a66)) (q (w 0x20dc0048225015a 0x2dc441244d38016 0x209c00488290976 0x14ea27dc4a704de) (w 0x134c41987c70012 0x128c27d849f105a 0x194c5b5882a8a67 0x13ec299882917e2))) (q (q (w 0x1d6429c81228a67 0x20dc41987170f2a 0xae45df84d30a66 0x13ec3e3882917e2) (w 0x2092091c26f104e 0x209c00484a3137e 0x48c269883304de 0x11d2091c533106e)) (q (w 0x209c1d284fb8012 0x190423a453384de 0x28d41d98d168a77 0x14ec1cc805d087a) (w 0x14cc41284a31052 0x24320822503ba 0x1f8229dc26f104e 0x203c112853b1a0e)))) (q (q (q (w 0x190427d41238246 0x9bc4138825074a 0x48e091882d096a 0x14cc09889d3180d) (w 0x134c4198123055e 0x48e1378827104a 0x128c52980091351 0x130409184bb0f8e)) (q (w 0x48c25a8513105a 0x242698c948247 0x1602004c123106e 0x48e4a383c70346) (w 0x4c642989ad10d9 0x1f6a112c5d30fa9 0x892137c7f505ca 0x9be137857505ca))) (q (q (w 0x12e443081d710ed 0x11c40378d2d094e 0x214a0ebc5d310fe 0x12ec42181d70966) (w 0xb7c6668bc900b2 0x9bc1698bd30ba6 0xee438241d78aea 0x216425384b910ce)) (q (w 0x2124259806f055f 0x203402c84bb110a 0x75c3fa82df199a 0x75e13782d317a6) (w 0x214a137c5d31085 0x142449244fb8ba6 0x2182289c06f1a5a 0x174c43b45338ba6)))))) (q (q (q (q (q (w 0x1aea2a2c5230a77 0x34322aac5d30bd2 0x40c0044559851a 0x32e27080ca8ab7) (w 0x8922aec2ed00b1 0x13ac27d84b3159e 0x174c43f456d91ca 0x18dc21886208aff)) (q (w 0x160632d8d2c8863 0x33322cbc65f1999 0x16a651c865f0aba 0x12d429d84db1275) (w 0x197c32d8d2d199a 0x134c2b6853a8b63 0x16c46668a39096a 0x9bc32f85a91792))) (q (q (w 0x16a625784fa89a7 0x13ec2ba86f10449 0xbc468445b18972 0x134c33a84ab0b62) (w 0x28e42cb855d1792 0x2eec26d858089a7 0x197c29d856d0012 0x28e42cb855d1792)) (q (w 0x2e5c5e444d389a6 0x28e40568ccc8adb 0x12cc11245818cbe 0xcb41b388bb09f6) (w 0x33341ac85811792 0x34b432f84d3066e 0x196c00445978cbe 0xcdc2c0856c8b63)))) (q (q (q (w 0x165c02f857509a6 0x15fc269c65f199a 0x15fe22b89c88adb 0x15b41df89ef0b15) (w 0x144c27d458189a6 0x120c25984d30cbe 0x6843d88b448a27 0x144c11289210ba6)) (q (w 0xce2ba85810066 0x28e4289c6750ed5 0x28bc69645818066 0x14ec069854501de) (w 0x27bc32f85d30b02 0xefc24183dd09a6 0x15b2019c0330ada 0x6e42c540d38e0a))) (q (q (w 0x34c295852f0aaa 0x13ec0378d2d15ba 0x15d40eb84ab0082 0x19d425c876b044a) (w 0x27bc2f38a390cbe 0x34e2b683bf09a6 0x15d4053804112fd 0x1ec448883bd0356)) (q (w 0x1bc259822507de 0xefc26989ef1242 0xcc5e482ed0ada 0xce069853b0a46) (w 0x14ec0198bab1a59 0x15b41df865f01a6 0x29e5c6856c8067 0xefc25c895b0449))))) (q (w 0x197c01983370ada 0x29e053853b08ca 0x90c29d81ab0d45 0x29c69689670aea) (w 0x197c1df8033066e 0xce2b684d313de 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,29924308628231536691961909),(3,139101912670389),(4,16711630906),(5,16980582641),(6,13825851550),(7,414381199201837081),(8,1053952271551668296),(9,963859941059395735),(10,981891931754954907),(12,8633895943756363407414),(13,1967604203123510833862484647002116),(18,1024045),(19,2190755275814498921681595431780358),(20,188186834760201105790816354310),(21,136901614280841),(22,4169401059855831834697),(25,9187532459746953715785),(27,72544035688067934771265630),(28,873798943896756375),(29,1121528813870030941),(30,72543814282076661811429449),(31,75321915809860),(33,1121499673590669460),(34,53331616145440),(35,11275534473),(36,13423018121),(37,13423149193),(41,279807698138767307039261720580),(42,67707741942652379801518166),(43,1040432681274646551),(44,1121528813870055605),(45,106180727402950718832180059500200715141124),(46,53332488675408),(47,1121524965579645097),(50,13691617436),(55,136904634491092),(56,14942214005766452543494),(57,1121528264315855017),(58,855785096552456355),(59,954873082366435352),(60,959373385405841557),(61,136355548881003),(62,8265123229802445840438),(64,9298167937126104236156),(66,76171182126845789461610580),(67,53332153114694),(72,1121524964774281385),(73,7584178217),(74,3691421734),(75,68726724976693),(76,13020446739),(81,1121522766086627540),(86,1121528813870030973),(87,64079857656638373778096279),(88,1121528813870391477),(89,873787398487720084),(94,17780270328602092265278209970992627716),(98,10182836931263069331474),(99,10182981046451145187346),(100,683368291194011359987143745544),(101,37782289553197740387778564),(102,1121528813870284981),(106,1040449724912836771),(109,533581528908804446162518715500812413566982),(112,153825908822534603919713929170171885305860),(115,10256632915856673923090),(116,10256777031044749778965),(117,55617339931267281554931848),(120,968380584794800279),(122,486447590541058127),(123,75263565325778814858133588),(126,47834258989081),(129,123157383282747),(130,1135026961187086431),(131,9187532492732100952104),(134,7379382229959803895880),(142,68725987041339),(144,18777313027335109329249156593069637636),(145,960675625444070579713356201988),(146,8265096210409543893088),(149,76170591758967934468964425),(152,8634058127771458961514),(153,34088618950685),(154,436881603206488095),(155,75264524642102268499763292),(157,1121499123834806441),(158,981902378725433398),(161,88521290481813),(164,14499483149046451929092),(165,1053968771675185248),(167,8265096218100487651410),(168,123156577083445),(170,53332152868889),(171,562984042241605677),(174,76171514078157775823896700),(175,7859200291192307990687),(182,53332488216601),(184,569520125960908623911995621458),(185,563012083009724489),(189,103914654646424),(190,68723168157721),(199,569516497928940579173858312344),(200,436900847009046560),(206,508953492036362281),(207,136904634491033),(210,10773132750418941878306),(212,9298167939327140757628),(214,94569275629730),(215,98967590576290),(217,76170148956027783652507772),(218,7010591510957521117337),(219,1121528813870031017),(221,1008926177526521909),(223,436896998315450393),(224,140211955365149796132934671836471697211396),(225,10323081994847210336873694343757227993800720302084),(226,1137470049139714648391864940006532841111339012),(227,727939572774482331711354249224),(229,1121520016903848022),(232,1081714102755532679189531845453117458980323332),(236,1035923583082487970),(237,963875334557728919),(239,12027664488512367419461),(243,6510313489),(244,1153058409308037273),(246,136905305579689),(251,131956093091898),(258,37782732329133344192331780),(266,1342104577746755623),(267,737844302162181460226912567322),(268,463920795237392457),(269,1053946229137195179),(271,508963389252001877),(272,1342130966160039973),(273,1342132618984276011),(274,1053925884077907992),(276,968374537346662553),(277,1135039059707355190),(279,1121528814138876102),(280,56630687973455),(281,97318457401512),(282,68725181423645),(283,68725584339017),(286,77380144857964065351925928),(290,1008923976489754678),(291,136905305038960),(292,959378882964062357),(293,139104396091548),(294,382851052867067929),(295,70728875746904060782633042),(296,32989107314727),(303,127558852403371),(304,9298059801251386400804),(309,62127776063529),(310,508937547909816352),(311,1053952272356974664),(315,752701396096126923164906487840),(316,959367338091905177),(318,7932973754488771240105),(319,97318457409704),(320,72543814300117452492341272),(323,103916332425365),(324,1121520014487879734),(331,616563962446631010063885967529),(332,53332152991766),(333,53332421550148),(334,508960088166572057),(335,819754096617422902),(337,963872587053187123),(339,1135030266031145053),(342,70730056473658056587878485),(343,623997043475837932594612985929),(349,40047699464041620919487003900131983496),(351,69521278246026912434683994),(352,50033617985561),(353,32439284318230),(359,72544183262027124738719828),(379,981886985429123162),(382,1085498367583641769),(384,100067638968377),(385,139103322218668),(390,8486511200633811009722),(391,846777347407683748),(399,968378385838825625),(400,68727060521013),(402,68727060521005),(403,117270416697590948431003652),(404,139103053717676),(407,563012079989489709),(409,72544035688060239264022630),(410,6913015815),(411,1135035761172521014),(412,436900847009046553),(415,139101912670395),(418,900812292035010632),(419,138551150198964),(420,68726054101069),(421,7896161326734449999931),(424,76171182081803196252225648),(426,954865387664900180),(427,252231818923991065),(431,1135030261601239073),(432,1135026961187070039),(433,8855491120853054718038),(434,8855446063963777990768),(435,68725584339004),(436,252231819058208793),(437,132507192058014),(439,136904298397833),(440,1040435979809480854),(443,4169450602749328039969),(448,4026990609),(450,1085496718316200105),(451,136905304703000),(452,30830375736082308503060484),(454,3652793136153727483908),(456,8043744296416368713818),(457,8855473103156010352730),(462,7971157823259966379557825250639876),(464,136354073329686),(465,128108541468858),(468,7181492294),(471,9298167939327274491990),(472,68725987041360),(476,9298167939327274745951),(478,56631426146377),(480,1044962119492493481),(483,14315182367881767813124),(484,12027736546106405347394),(485,1008916274069856328),(486,1121527164602867913),(490,1008926177526276180),(491,963883583378350274),(492,1260132316336776798644854136957643723307614212),(493,76171514195261264558989481),(495,981901280421765192),(496,136354475982943),(497,53332488708121),(498,1053925883272618008),(500,56630956286002),(501,436900847009046559),(508,1486237360290619461),(509,1157563659411390665),(510,9298140914426814365720),(511,1058459725174702275),(512,8781713157804114108586),(513,76171181973689311363891225),(514,75264118597542821405933727),(515,72543814300124052783603796),(516,53332622811168),(518,6912598057),(519,64684910857716708751876148),(522,65893098681461552395755602),(523,72543445284114556267495510),(524,1135039062929473620),(525,8855337936884884791381),(526,9298240000213807407177),(527,2292105426830165765949484571869188),(533,463924643528065103),(534,72544035579927663953559644),(535,9445818463006825767088),(536,633898146602663654818626011310),(537,127558852665547),(539,562982392571445274),(540,6641512467011421831220),(543,76171182081803196117499977),(544,1135039062929375304),(546,563003286044123209),(549,12396644407632502292552),(550,12396716465226540220488),(551,626472924107869587993202597975),(556,75262384594555305695338583),(557,75264155630643657657573528),(561,55617265986631460559954002),(566,14647124667723489001476),(567,117571356758811707972272146),(574,100616455331999),(580,1085494516071702697),(582,1085494516138827945),(583,83019638169670),(584,8228216240208503824550),(585,7822104087728161775669),(607,94569275646117),(617,128658363621485),(631,75263528355776758612803736),(635,1947341606001797778061369811271684),(639,53332421550105),(640,123709890928812),(642,8302025742198999892116),(643,69521130672074322757730360),(644,119861130461267),(646,4665484103397357041798155862425641),(647,32989040255012),(648,14610172612439680614406),(649,1121528813467394217),(650,1153058407294869673),(651,633898146602654643769402818728),(652,14832083051),(656,70124486763725866201800840),(658,436896998114123807),(664,1035932928931324066),(665,1053959968938369110),(666,6863008512681051496473),(667,62129789829167),(668,12483739711),(669,1053965466496508000),(670,626470506366942362118397460648),(671,279253966444027929),(679,963869282814124084),(680,508960090515644441),(683,75262384594555305963872279),(684,58829375463459),(685,1121519465001287848),(686,1121528813870047413),(693,9335137998564702724284),(699,8560226109437798056007),(703,77380144848953015792959657),(708,8389484604),(711,3579078224600491270169),(714,70730646904595100912484434),(717,589329584920166268654129176598),(724,9187532501529469493332),(728,16711901242),(734,7584178250),(744,62129789820973),(753,68727060734029),(757,508960090381426713),(758,53332622876701),(759,981901273375367252),(763,7382818854),(786,60480052191273),(806,119859250413631),(820,67707668128637988081483835),(831,6789217017392416718885),(832,14499438098204019703812),(833,14499483139698522718212),(834,14647012050793696116740),(835,47832715681817),(836,14942159955973048942596),(837,14794631044877875544068),(838,1116993324109840424),(839,101167217483883),(840,240184548941989965276922576929),(842,1582216129875072045039775274549252),(843,14610163604140780027908),(844,3186967),(845,14942204997467551956996),(846,3186987),(847,14351918195407746891782),(848,1008922878186094661),(849,60480052453449),(850,3219749),(852,3252501),(854,3350805),(855,3219755),(857,14351972229807048187922),(859,2292152470062705267505270049783812),(861,579387977797812130688010534940),(862,3219787),(865,15952379017738504635807383276040265762),(872,1053965468308422689),(878,3187015),(880,569483248557709473859642834972),(885,14462751801482010001480),(888,382846104058011673),(889,1053968770869878868),(895,8264961099116550012966),(896,1004407182790541471),(898,463922444504834121),(900,127006881472551),(901,51682885574723),(918,68726054035529),(926,8486331036854419472534),(929,2089281327771039405301756061679620),(931,3959857178),(933,11274772533),(935,136351656140851),(937,56628808704041),(939,32988906012713),(941,1153058409375260853),(943,828761848514101396),(947,138554236698714),(955,100066833662009),(957,70730646958628397011312736),(961,436895896656093206),(965,47832447205401),(973,98966247514167),(977,68727060914217),(981,72544183262020524447711326),(982,6936804533558942801993),(983,8560118005452542083121),(985,1008926177526521949),(987,76171182081785601918697584),(989,436879402102603784),(991,131953878605916),(1097,14462598659850004201478),(1098,1582191371073917402547305542893572),(1099,2089303614319446410256819423412228),(1100,3800308533151081578537),(1101,8389492789),(1102,8389533749),(1104,11073847394),(1106,14351864145614343290884),(1107,62129588461606),(1110,13221249060),(1112,1135039062929227830),(1115,62129789820970),(1117,279256165937225753),(1118,53882177364018),(1119,7248601124),(1121,562982392772861988),(1123,1121496924677259414),(1124,50033483874324),(1125,56630956449871),(1126,1677910021),(1130,68725987041340),(1131,843781),(1132,824258248953872534),(1136,1121523313090568342),(1137,102266796671027),(1138,8389361723),(1139,1121500773102297238),(1140,391859901724794905),(1142,6912786470),(1143,8389533755),(1145,127558852591655),(1146,1121496924677128231),(1149,1040432131384615062),(1151,1071984270166646953),(1152,7584145446),(1153,188421),(1155,7584145478),(1156,562984042241630234),(1157,8389533788),(1158,136905372803077),(1159,508960090515644448),(1161,495454789795766345),(1163,463924093772251209),(1164,32989107363845),(1165,1080992565644075062),(1172,1080963978207559702),(1173,139104865747039),(1174,2693476858882863341588),(1175,2693463348083981230100),(1177,136895640813640),(1178,70126220762173494508462216),(1179,59380205264969),(1181,8389361717),(1182,7181344845),(1183,8389484636),(1184,463922444504809545),(1185,414377900465627161),(1186,414379000178581529),(1187,14315015698961427202052),(1188,1040435979809530006),(1189,508965588342317129),(1193,32439284441120),(1194,7181492262),(1195,508967238280945737),(1200,30790016974886),(1201,7584178244),(1202,127558852591727),(1206,117107921231941),(1207,53881573171255),(1210,1139533315634217118),(1211,32439351566358),(1213,122607896027295),(1214,7896161310237211942935),(1215,47833655304200),(1216,4888645092909316044309325229195438),(1219,508966138030923824),(1220,1121499673590669476),(1221,8389533799),(1223,50583374045204),(1225,1153058409375244457),(1226,8634085131779922862176),(1228,436899197473169488),(1229,4169401060405856100425),(1230,50583374045252),(1231,8389484580),(1233,50583239802953),(1234,62129789829161),(1235,423386199232012313),(1236,53332622934041),(1237,3136275286093304504340),(1238,68726725238869),(1240,1135039062929490006),(1241,59379332751396),(1242,270246767524986921),(1244,53881573138485),(1245,50583239729172),(1246,508960090515800137),(1247,563012082002993225),(1248,9187406390848056967318),(1251,56630956449865),(1253,62129588461638),(1255,68727060914268),(1256,9445818463005818880111),(1258,563003285574426692),(1260,963877533245440151),(1263,62129319895113),(1264,3468402264857574121497),(1265,62128984006692),(1266,270248416993779748),(1268,1121516168277606472),(1269,119861062352968),(1271,15705358435),(1274,53881573171253),(1275,50583642480708),(1277,1153058409979224233),(1279,32439351566374),(1280,59380540809289),(1284,112712626946228),(1285,436896998114320416),(1288,508939747201581097),(1289,32989308706842),(1290,1040435979876753577),(1295,508967238213836873),(1296,121502545199136),(1297,68726725288027),(1299,8855491120852920500320),(1301,981901275388715101),(1302,68726657818665),(1303,51683154124870),(1304,6107619398),(1307,436883252742365209),(1308,131957099831405),(1309,7248633924),(1310,59380809244745),(1312,508966138702258250),(1317,562982392772878384),(1318,1117015867520950365),(1320,119861129519199),(1321,123159933796447),(1322,3959857193),(1323,846777897163497635),(1324,53332622417941),(1325,126458065084500),(1326,53332018872397),(1328,139102851514458),(1330,139103254167648),(1331,139103254110304),(1335,58830784970802),(1336,15121510078609214046209153087049875460),(1337,139100301377588),(1338,114345842633481314923178852187587846651908),(1340,1135009372759720060),(1343,16980574314),(1344,53882177380402),(1345,441402797100326965),(1346,1582216135013560243774555336785924),(1347,62126366826537),(1348,8855491107651666583633),(1349,62129789599785),(1350,7379382229958327230517),(1351,508940846780317737),(1356,508960088367898649),(1358,360328106927792153),(1359,119855089795162),(1360,436882153163653145),(1361,1080990369439408224),(1363,53332421550153),(1365,436900846606327881),(1367,118780540864369113610452996),(1368,1393950398656808399067026775367510177429372932),(1369,1085496718383702214),(1371,963886880704323638),(1372,1117010361909420082),(1373,6198790603742216781847),(1374,136349642858551),(1375,51682885672982),(1376,128657222557782),(1377,14352066847730554765318),(1378,16644915299),(1379,46734747705364),(1380,436883252675256345),(1383,53330273804313),(1384,1080992568462663776),(1386,53332153114646),(1388,1085496718316462281),(1389,46734143701000),(1391,1080992565509873716),(1392,1080990366486618164),(1395,123160000020576),(1397,563003285439995957),(1398,68723436593193),(1400,51682885197843),(1401,10201006085),(1405,136355147202671),(1406,51682885148691),(1407,855784546662473897),(1408,1071983718196240559),(1409,594281345077744705445953872008),(1411,594281041112291349212685435016),(1412,8265042163913600860219),(1413,8389042221),(1414,6936804533558607257673),(1415,3579091738697908314141),(1416,563003283695140889),(1417,508960090515644445),(1418,68726389317673),(1419,1040435979809628329),(1421,68725986779165),(1422,6912884786),(1423,51682885673030),(1424,563003283695018009),(1425,495452590168531017),(1427,508953492304863273),(1428,6044420523312590522178867751460883),(1429,62129588314185),(1430,7584202769),(1431,1008906384169500694),(1433,382838957232504857),(1434,27808651428806301539606548),(1435,423386199232208969),(1436,423388948615307290),(1437,9445818463005819003055),(1438,109956867629073),(1439,1085496718383702182),(1440,16644923482),(1441,4161208337),(1444,9187518980837935972488),(1445,47832447229983),(1447,1121500773102297254),(1448,5503361059),(1450,1071983719337189542),(1451,8389492795),(1453,562980742968352793),(1454,436899197338689561),(1456,8892371083904719020190),(1457,3800421137436625002521),(1459,959370087072440473),(1460,1121513417821560985),(1461,6107619350),(1463,1724175665335251888982071854546948),(1464,50583374045257),(1467,508937546970218532),(1469,1751954682080706564),(1472,47834259382345),(1473,563012083211132969),(1475,981902372685652036),(1476,1135035764393869350),(1478,463924094040727625),(1479,8855473093253559672903),(1481,562984042040303664),(1482,4899495972),(1483,68723168157737),(1484,680074332206211092),(1485,83019638169685),(1486,68725986992181),(1487,508967237542551593),(1490,47832447229977),(1495,1035951073959657567),(1496,1135030265761988703),(1498,1121499673456353444),(1502,13893099706),(1505,62129789820969),(1507,69521499606954696363524158),(1508,1053941277240696884),(1510,382836208453361689),(1513,138554573144173),(1514,1135039055815073860),(1516,1135035764393869423),(1517,963883583378350277),(1521,11073847364),(1524,8634112164373743337544),(1529,824258248953856148),(1530,57732997076640522871013512),(1531,1135024768069632083),(1532,113262516879511),(1533,1053965472469172319),(1534,131957100691567),(1535,1135006073419169829),(1536,128655343566911),(1538,77380144848956864553386152),(1543,1135039063197548668),(1545,508965588677959753),(1546,106663500767381),(1547,495455339820146730),(1548,15033155601),(1549,69521130789177803707940946),(1553,1053944579467051114),(1554,1080966177231274096),(1556,1080992567657357396),(1557,76170960720856716464554090),(1558,102266662002749),(1561,9298240000219713241181),(1562,8855491125252242129094),(1563,563012083009773609),(1565,8855473100956046852167),(1567,9298212978621948985450),(1569,11208056935),(1571,8634112172070324731990),(1572,8634085149369223168093),(1573,6863008503882072891417),(1574,1135039055815106667),(1575,62129655603248),(1576,128655075131455),(1579,136353804877907),(1580,846777347407683732),(1582,138554169589859),(1583,579420018833505913784975048760),(1584,9298240005718077407356),(1585,8265096208206829166646),(1590,76170591677870156565848158),(1591,9298167937122211348550),(1593,8265096218101628436561),(1594,136351522463805),(1595,1080995317913600191),(1597,9298122893429356421191),(1598,8265096218102433816648),(1599,1080992566852051016),(1601,562984042241630250),(1602,72542928631195542101860405),(1603,1153058409308135593),(1604,72544183262020521629155434),(1606,72543371497177297984553013),(1607,1117005970104869047),(1609,127558852419759),(1611,117270416530940167951876100),(1613,116561654915089),(1615,64080447821814102357688404),(1616,70730056554701409739309141),(1622,8264979114618329497687),(1626,9298212978621948969053),(1629,1080962874132111419),(1630,846777347407716521),(1637,436883252742389789),(1638,138555110015085),(1643,1260139121818286263732371595986806112616759300),(1644,373832857959227418),(1646,117571651911201791965970436),(1647,1135039063197196347),(1650,76169189383016742027436057),(1653,1135039055815106663),(1655,8265105175822188937289),(1656,8265105231896812158996),(1657,69521499733073081337118814),(1661,7181320242),(1663,136353670561861),(1665,900803494867959841),(1666,139104327958586),(1667,136904701305001),(1668,1153058409308160169),(1669,562980743304069140),(1672,1008926175513010230),(1678,8265105198911329108054),(1680,119858981978175),(1681,1135017065582338117),(1684,8043744286523381202967),(1686,1135035763588440154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473764 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14cc269849900dd 0x40c2d840a78066 0x14ec3d983e281a7 0x1264253849f044a) (w 0x29c69680330a66 0xbac5b340338cbe 0x197c0198ccc814f 0x162c12985848067)) (q (w 0x2f243ad833681df 0x12d429d81bb037e 0xcc1378a390b56 0x3334269847100de) (w 0x14ea0d5c5330cbe 0x14b40d586751352 0x34b42708a390a66 0x3334269847100de))) (q (q (w 0x197c66684a30cbe 0x33342d4803304de 0x6ae019826f0cbe 0x89401984bb04dd) (w 0xce32f8ccd0356 0x1a3c3fb41ab9136 0x75e019881d1136 0x75c01982f5053d)) (q (w 0x9c2348940844b 0x2054122839b09e2 0x12642bc872d0cc6 0x20642b187550f22) (w 0x9c2578810804f 0x1f7c25580ad1036 0xcc0eb822505f6 0xaea013c81d0966)))) (q (q (q (w 0x75e2ae82f1039e 0x2dea112c5a711fd 0x90e2bc84790172 0x309400488ef14f1) (w 0x9be1d28b8684a7 0x204215dc6511045 0x138447242fb92de 0xfbe560894a866f)) (q (w 0x21b2132c26517f1 0x8cc31c44d38cb2 0x23cc161423384be 0x31c0008b2884bf) (w 0x24a407d89528003 0x1d2c68582f1103e 0xa1414a838705a6 0xd6c5c942c38012))) (q (q (w 0xd52134c2df04d2 0x13ac32f82a70cb6 0x195c3478c4886ab 0x28c683835505da) (w 0xd5624f84990f66 0x195c62485cf059d 0x28c08180cd10aa 0xb3e3d9865b0012)) (q (w 0x195c3d9805f0145 0xec06984f18f66 0x127c24c87b30146 0x126432b87b28077) (w 0xc9434140a3893e 0x1db43f582dd01b6 0x13cc3e887a90e56 0x318c16784eb09ea))))) (q (q (q (q (w 0x1ecc32d800918fa 0x26943f540d389e2 0x17fc069835509e2 0x30cc0518c490b9e) (w 0x129c24f865f0076 0x198c01dc4990946 0x28e24f88790bba 0x432069c9f7080d)) (q (w 0x11241d840db8796 0x127c01d80a301b6 0x2152086c4a3094e 0x36c069810d074a) (w 0x129c24f803b0146 0x10fa051c4990946 0x20f424f865f0932 0x2f4a051c0a30946))) (q (q (w 0x28c32f86630cae 0xbb434740a38076 0x36e2d28bfc81a7 0x2da41f282e50a7d) (w 0x139418a86bb06ba 0x1994012813109ce 0x182430588070cc6 0x1fbc436889d04ea)) (q (w 0x4365e988871116 0x4c65fe85a70bfe 0x1aac449816b0191 0x139c272868b0d06) (w 0x1de43318025135a 0x18441c387b50e6e 0xb94020889b0c26 0xe1c42287f110de)))) (q (q (q (w 0x169c0868bd30262 0x4346268bfd01b6 0xc9a064cbfd0b4e 0x36e1d2845d0486) (w 0x222c32d8b570011 0x3132086c0c917a6 0x3240fb810d19be 0x106a064c10d0bfe)) (q (w 0x2a244cc410d89ae 0x7de1238c848263 0x17fc5fe85a71845 0x32414a81f70caa) (w 0x30a45fe85a50b4e 0x2b44098836283ef 0x194c43684b9094e 0x2ff42d285ff0192))) (q (q (w 0x14743d54243848e 0x137c34b42cf90da 0x2e43428475017e 0x67423c85650ace) (w 0x210c3ea83a50c8e 0x1ccc3d8886d0fde 0x90c67d88870eea 0x16942d380c90ca6)) (q (w 0x2a3a16ecc2917fa 0x2c3418a8c0105ca 0x24145881d05da 0x3243788adf0caa) (w 0x169c3f788870c86 0xc965fe85a51086 0xbb4193c67f0af9 0xe942ff881f06ab)))))) (q (q (q (q (q (w 0x190c5fe85a518fe 0x2b7c32a80090516 0x30a416e80c903ee 0x7dc19287d483ef) (w 0x7de61482dd0486 0x90e43785ff10d9 0x119416ec49910c5 0x194c121845f1852)) (q (w 0x2182192c5ff0192 0x119461483250932 0x324329824308be 0xd7606b8b6a864b) (w 0x16942a184b3059d 0xc940fb80c90ca6 0x12ac43b42cf97fa 0xc940fb82cf0763))) (q (q (w 0xc9424c81f6859f 0x79447a8ade8797 0xc940e8819916a2 0x36406b851d0e6e) (w 0x1041728b6b01ba 0x169c3f885a518fe 0x324329824317fa 0x17fc3bc87b5070e)) (q (w 0xf2c43182cf0c26 0x66616785ff15a2 0x207c0aa84990079 0x90c568851d0332) (w 0xc940fb80c90ca6 0xe1c2d28c7f048e 0x12ac5fe82cf0bfe 0x31fa01ec32503ee)))) (q (q (q (w 0x127c2518ad1154e 0x2b7a064c6530486 0x135c156894505da 0xbb4127419990c2) (w 0x74643082d318be 0x321c0838ba515bd 0x21dc25a81d103ba 0x324430852d0332)) (q (w 0x17fc5fe803d0c9e 0x194c1218c2908be 0x14740c840c987ca 0x3243388ad10da2) (w 0x194c1218c290bfe 0xf344de8c7e8193 0x2b4426b851d0bf6 0x90c5fe80c90972))) (q (q (w 0x4c20c8cc290ca6 0x2b440c888610976 0x17fc61480c90972 0x12cc064c6530486) (w 0x12bc2ff87aa8263 0x2b4409882430a3a 0x32632980c90956 0x193c4308155020d)) (q (w 0x2b7c5ce8c290932 0x2ff401e81dd190e 0x150c33c85ff1116 0x227444541318192) (w 0x2a620c8c5ff0192 0x64456f875b18a2 0xf433c81310fde 0x4c62a185ff0192))))) (q (q (q (q (w 0x261a0c8ccb5137d 0xf920ccc2710bca 0x17fc1d881318262 0xcbc2f186ba83a3) (w 0xb9413a835716b6 0xf940e88c2918a2 0x182c30480c91116 0x71a0fbc5ff103a)) (q (w 0x3f413a80710d92 0x31fc430804108ba 0x7dc15c84b5093e 0x1824305858305ca) (w 0x30a41f287b10eea 0x17fc098887703a2 0x1384121407197fa 0x12d424f80731942))) (q (q (w 0x74461480710fde 0x324445813110ee 0x64463f40718bfe 0x32444584bb0972) (w 0x32623880710bfe 0x1c406484b31851 0x196c161864e80e3 0x126425583510cf2)) (q (w 0x197c0388247007a 0x5543ad881e8193 0x12ac4318ad10cf2 0x1c41c3803d0932) (w 0x3260648adf0cbe 0x21e425a893718fd 0x158c61483b3010e 0x218c32f8bd3110e)))) (q (q (q (w 0x17ec2c980710192 0x28e051803d17fa 0x19c432782f11919 0x2b42064c247096a) (w 0xe1c01e80c90b1e 0x194c1218c2908be 0x2b7c03880a3111e 0x19c427f8ad08193)) (q (w 0xe1c61480c90eb6 0x28c44786530486 0x62a01ec03d00e2 0x15bc1068291032e) (w 0x1a044a387f10362 0x1a7c44988fb118e 0x3f406b80d90e16 0x137426c846516d6))) (q (q (w 0x12bc4d4886318fe 0x1de432a80090932 0x184c1c387b50e6e 0x2b4428e88870c22) (w 0x90c5fe803d0956 0x1c4051888f0ca6 0x2b7c5678d048193 0xf42558ad10192)) (q (w 0x1c4051888f070e 0x3264d48386807b 0x126461484d70a3a 0x127c56886530486) (w 0x4c603880a3111e 0xe1c01e89a7103d 0x194c121852d08ca 0x4c443180a3111e))))))) (q (q (q (q (q (q (w 0x17ac3ea403d80e2 0x25b2038c84310ee 0x42c54e85eb016a 0xb9402081770892) (w 0x20ec2a887cc8147 0x62e25d87da8263 0x89449a825b1605 0x37406c88948323)) (q (w 0x71e1c484ca832f 0x4220e8c6590011 0x10a084c17705ca 0x18c20041f7816a) (w 0xfec3ad420d84fe 0x90e2f7884a844b 0x93e42a89cf10a5 0x2dac43986870b61))) (q (q (w 0x1f6c411886701be 0x196c477800884b7 0x34a42cd427184b6 0x26b2156cd21102e) (w 0x195c01e42c38bba 0x89413887b6859f 0x196c2d284bb0946 0x30fa112c4b500de)) (q (w 0x1efc32c8bd3127e 0x12d415384bb0352 0x147c1f54225844a 0x110c28d854684e3) (w 0x8a4298831e864b 0x132c1c68b1e863f 0xd462628646865f 0x22c191835306f9)))) (q (q (q (w 0x22741c34357811a 0x218a1c4c2a105c2 0x15cc2ee877919ba 0x31c17088c302fe) (w 0x251c04e84710932 0xe2400f86970d52 0x55c1ab83231906 0xd4c484812f050a)) (q (w 0x27644d893b0822 0x227442a8b33070d 0x2761428323013a 0x197c43484b907f9) (w 0x2ccc1b386570646 0xc8c142847115d6 0x126425783d685c3 0x104c31a8675054e))) (q (q (w 0x195c1ca84010866 0x167c30c8ab30b92 0x37434a43898cbe 0xef446b87690f9e) (w 0x271c2b080ef0916 0x12bc5e38b09077e 0xbfc52983af0966 0x55c1ab865f052a)) (q (w 0xe24484812f0822 0xd4c64182070066 0xa1449d889b0b96 0x195c24c84ab013a) (w 0x2132077c89b0066 0x2144037856106a2 0xcc170838901de 0x320c4848207013a))))) (q (q (q (q (w 0x226c1a9893b0b96 0x1b408f409d850a 0x1df439d889481df 0x8861108c8285c3) (w 0x320c48480ef0445 0x2ec323811f02a6 0x199c04b828508e6 0x2232077c2350646)) (q (w 0x3ba111c321013a 0x1b4c000821709c2 0x1a2c34d86b90d56 0xd5c1428b0b16a2) (w 0x4e404b8411003e 0xc8c15283230cce 0xa1404b80330b6e 0x1df45bd8c968003))) (q (q (w 0xd5c3238001016e 0x25c208801f013a 0xc8c15286670272 0x2c2c3454001850a) (w 0x25c20883570d56 0x2d0205bc3230cce 0xf142c640ef898a 0x18544a3864108de)) (q (w 0x293424a83a0846b 0xc0c182350982 0xc2c21b8217150a 0x1a6c44186d301de) (w 0x20843f98b0b070a 0x3fc171877d10ae 0x28405b80c705ae 0xcc2db800108e6)))) (q (q (q (w 0x7c4f2809d06ae 0x4e404b84110446 0xa1419182a50cce 0x44c25b804a8003) (w 0x1b40a982208007 0x162410b80ab023e 0x1b4c34586b9050a 0x10441ab80210d36)) (q (w 0x25c11683230cce 0x128462b401f8002 0x131400f4021895a 0x5fc09785730c8e) (w 0xa141a98c831212 0x25c19186670002 0x7e06683da8003 0x19940ca83151769))) (q (q (w 0x19c4327404b8af6 0xcc42f3869a80db 0x1a6a04bc6670cc6 0x25e04b84e709ca) (w 0x2864398a3110cd 0x2ae3cc84ab1935 0x2de3da85dd0c5d 0x1ee4046808f0b3e)) (q (w 0x31e59f86510f7a 0x684046808903c5 0x2dc3c680c70362 0x19443de808d011e) (w 0x23c05680b68113 0x194404487bd011a 0xec3d040898f72 0x1ea460c81e70a46)))))) (q (q (q (q (q (w 0x31e1ac8790816f 0x23404785cd0c55 0x19c35d8623007a 0x1ac0288069009a) (w 0x2b43de40ef809e 0x22407787b50016 0xb7c1c0411f8f72 0x47c3c68139865a)) (q (w 0x1ed404480ee823f 0x1ee408f87bd0016 0x196c09f80148113 0x101460a825d0626) (w 0x2d3c473818d03b2 0x1e5406389890086 0x2d0c18a831d069a 0x1e3404481dd0702))) (q (q (w 0x63411440158272 0x262410c87a1063e 0x22437081dd062a 0x13c035804d00a2) (w 0x1e14169806700d2 0xd9c16c879105ca 0x12cc3ce806f0f4a 0xb943c284bb0f32)) (q (w 0x22409c878d002a 0x31e3018b2c802b 0x543de800b0f6a 0x13402880890dc2) (w 0x19c034804f00d6 0x226328803c802b 0xdfa00ac0150f71 0xb4c178879106b2)))) (q (q (q (w 0x1e243dc808d0116 0x6443c8408d802a 0x1e143d0804902aa 0x169c2598499095e) (w 0x1ea400a87890f72 0x23c291854c81df 0x2cf43cc411f8116 0x1e7408f87a10946)) (q (w 0x23403687a901de 0x1e243dc85a70016 0x127c3d44015802a 0x1e8408f87a8811b) (w 0x1ee425a80aa81df 0x1ee400a87bd016e 0x1e94553808c802b 0x12643cc879d00de))) (q (q (w 0x2363dc80150946 0x14400a80c70dc1 0x1a4027806b009a 0x1ee400587b500ce) (w 0x1e7438287988157 0x1ee429684ab096a 0x54370808d0f42 0x13c035804d00a2)) (q (w 0x152a026c06700d2 0x1343d4852309b6 0x2343d0808b011e 0x3ba026c0ab0f7a) (w 0x1e9403784ab011a 0x563dc8015009a 0x5400e802f0d29 0x1362578440803b))))) (q (q (q (q (w 0x219c1dc8b1f10b1 0x1465fb8c6e809f 0xab2033c36110cd 0x216c40b87cf05b6) (w 0x2c438406989c2 0x153c401406b90de 0x23620a884c8117 0x23e42584d710b9)) (q (w 0x1d82055c5610669 0x128c3ae849915b6 0x2b6a05bc02f006a 0x31e3b0802f006a) (w 0x1d9401880350915 0x12ac3b64035816e 0x2dc3b280350a46 0x1d2205bc0c7006b))) (q (q (w 0xc43c180c78976 0xd43b080b70eba 0x7c32a829681df 0xbb43a481090e9a) (w 0x1db407787510976 0x2dc3ae802f0062 0x12d401a80ab0ee2 0x1d7200fc0b70eba)) (q (w 0x1eea01ac0b7096a 0x1db4063802f0062 0x1d7400f8755006a 0x208a00fc77d016e) (w 0x1d3c41a402f8ca6 0x2d3c25c81da8063 0x9242824035918e 0x76c16440ab8a02)))) (q (q (q (w 0x317413040b7859a 0x3be4cf80c790b2 0x1f0a08fc1550f91 0x5444b413982aa) (w 0x54e00a8742827f 0x1a0a0c8c015128d 0x5434b41db802a 0x79e00a869a83c7)) (q (w 0x88600a801f0d3d 0x88e00f80150a21 0x8a600f80151125 0x1a12116c01f1149) (w 0x7c3444235803e 0x97600f86b68493 0x2aba130c01509ed 0x5455842a5802a))) (q (q (w 0x5401442ad803e 0x7c2364029803e 0x81600a820485af 0xb8e00f80151585) (w 0x29c218fc01f16f5 0x107a190c01f002a 0x382191c01f002a 0x6a070c01f002a)) (q (w 0xf6200dc01f002a 0x7c53a4331802a 0x70600a81c0866b 0xd4600a801f19ad) (w 0x16e00f801500b5 0x71600f80150389 0xd5e00f801516dd 0xd8600a801f0739)))))))) (q (q (q (q (q (q (q (w 0x70a1b3c015078d 0x5220e1c01f002a 0x540294149802a 0x7c00a812080a7) (w 0x5400f80bc8243 0x5400f80da817b 0x48e00a812281b7 0x65e00f8015032d)) (q (w 0x7e00f80150195 0x25a065c01505c1 0x271c3f14015802a 0x25e3f387e90fda) (w 0x2daa170c2210321 0x8b40c8438192fa 0xe361958cca8713 0x105a08fc11f1075))) (q (q (w 0x2d7426b87cd0976 0x217442d884b0ffe 0x250441e439594a6 0x143fd439d90d6) (w 0xe7426b899b064a 0x12ec60d8cf3090a 0x14241ca8647048e 0x554434400594a6)) (q (w 0xe763598190864b 0x78a1d0c17502de 0x134426782d709ba 0x176c2ec8190875f) (w 0xb340d885f68763 0xf1e2c488908773 0x198a03dc07b1111 0xf403d43cb8066)))) (q (q (q (w 0x16142148a4080f7 0x6b21e6c5690c06 0x65a00bc241002e 0xc8a0cbc2110426) (w 0x524114416f82de 0x206406f8b2e8483 0x1ffa1ebc7d110ba 0xc8209cc7f70272)) (q (w 0x69c5f943d98426 0x12642578c3a87cb 0x10144ec43eb8016 0x100c3ed43fb80f2) (w 0x1f4c59087ec87fb 0xb2a200c88510ea 0x50e0a1815b02b2 0x2f6108820f0179))) (q (q (w 0x6160c2818704a9 0x9a41d88b370441 0x9a6485886e84ab 0x21a21d8c4a310b5) (w 0x251442d849f0036 0x100e1ee81dd0e4e 0x20f2202cb2b14c1 0x100e06084031376)) (q (w 0x4ac24f8b7110b5 0x17da095c65f08e2 0x8b41108617037a 0x2e405f84610322) (w 0x5b4022847b08ea 0x15841a48177074a 0x21ac4348a010bd2 0x21bc4fd81b70cea))))) (q (q (q (q (w 0x100c40087270256 0xbd42b08462808b 0x20f425184710a12 0x1162018801008a) (w 0x11443581b704d1 0x278a022c4031002 0x37415a8331032a 0xe7c05a80b9017e)) (q (w 0x263c55f8a5d0856 0x1584393845d133a 0x128c202883c8257 0x200417a812b10b6) (w 0x114439806b0806 0x120c529412b90d6 0x2982095c12b0a86 0x128c41e816d9826))) (q (q (w 0x1ac435812b10b6 0x205a095c04510e6 0x128c14b885b02aa 0xbd409585eb107a) (w 0x114439865500d6 0x72a095c4031002 0x19c40368515089e 0x114439812b10d2)) (q (w 0x116201880105ea 0x2e1a036c4b90f9d 0x12ec41e83a5094e 0x20f2022c0450f9e) (w 0x26a43e7412b937e 0x12ac259886914a6 0x213424c8045109a 0x12cc3e74045808a)))) (q (q (q (w 0x216c2558324837b 0x21a20e5c499102e 0x6c447642698956 0x27ac16483bf064b) (w 0x205c51b82f1069a 0x2c4398ba5065a 0x9a624c885b04d2 0x9a443789df13d1)) (q (w 0x72a134c49910b6 0x9a6134886b1a0e 0xcc625784990725 0x148403c832509dd) (w 0x216c1df83310b5a 0xbd44f581cb0932 0x200407c84af0092 0x1202192c86b04d2))) (q (q (w 0xc945f98195115a 0x11426a886b0ac2 0xc960e582691002 0x2c5c49a82591605) (w 0x72c19281b70b4e 0x200417a84af0092 0x72e0de80f904d2 0x264c134c8e91001)) (q (w 0x12e43e786750b5a 0xa9c439898b10de 0xc960e5884d008a 0xa9c19284b51079) (w 0x216a192c1cb008a 0x11443983250076 0x75c5d28816864b 0xec25a885b0092)))))) (q (q (q (q (q (w 0x6dc25c88010f9e 0x72c02282a710e6 0x75e192886b0b4e 0x6542fd8b4900d1) (w 0x2e0419189b30c52 0x142441e804901fa 0x1f3c01d84b510b6 0x13d427987270972)) (q (w 0xc9443585a7109a 0x17740e58045054e 0x1a643981d710de 0x5b6034816d00d5) (w 0x1ac0e584051099 0x5b443541d780d2 0xc9c029835682db 0x240432382910526))) (q (q (w 0x195425180090a12 0x1c9c00d880105ea 0x114276856103ba 0x213441e84bb0f9e) (w 0x1ac30188690396 0x21ac434816d00d2 0x12d424f83908037 0x1a4035886b0036)) (q (w 0x20f4134885a8037 0x12d424f89930f9e 0x72c42686710972 0x11600d85a700d2) (w 0x1a629385290241 0x213440b81bf0761 0x1f3c02288690396 0x341c0eb883d0976)))) (q (q (q (w 0x2b5442d401b8036 0x19e4066808c808b 0x2a62090c509054e 0x195400d87e90c9a) (w 0x11c4327812100d6 0x12ec3e785a50a86 0x6c54c87e88243 0xb440d88b7682db)) (q (w 0x35c035816d069a 0x23402281a1054e 0x48416982ed1002 0x6c3f484bb0f9e) (w 0x1162a184710a12 0xee2046c60301c1 0x23440082ed1736 0x180c00d87e90e4e))) (q (q (w 0x21ca046c86b00d6 0x114435808d040a 0x21ca022c85b0e4e 0x2982046c3a513aa) (w 0x23403580e192c6 0x216c022883d074a 0x6c14e87e8808b 0x1954004806b0f9e)) (q (w 0x134a022c045094e 0x200400482ed0d1e 0x21cc153893b11ca 0x1162a18471008a) (w 0xa9c43782250255 0x23643984710a86 0x199c436831d03a1 0x4dc43586250c1a))))) (q (q (q (q (w 0x1fa449d8801011a 0xa9c02288170036 0x11643984710a86 0x6c3f4809310d9) (w 0x116022865100d6 0x1fa4046c09314c1 0xab43e741218036 0x9ac30481990966)) (q (w 0x1c9c24c8a5312ae 0x11442685430fd2 0x6c09088730bba 0x2134257883d0892) (w 0x189440b4121808a 0x6c3f4860d01a6 0x2b443584d301a7 0x484035887310de))) (q (q (w 0x1964696889a8257 0x1ac439812b1002 0x2c843f4412b8242 0x21cc09580090036) (w 0x21340de812100d6 0x28b43f44045808a 0x195443688730036 0x21bc01e89a48243)) (q (w 0x1fa4069886b0162 0x21cc02288690036 0x200443686551a5a 0x12e443440d38242) (w 0x19640694121808a 0x12ac25c818e81a7 0x1f3a095c2ed0162 0x21bc54782e50242)))) (q (q (q (w 0x21a400d87e90256 0x486069864d008a 0x1d7c25f849f0069 0xbb40908287047e) (w 0x114434801b068e 0xde2090c0d3062a 0x12e413a87cf05ca 0x21a400d87e900d6)) (q (w 0x484069864d008a 0x22644354121862a 0xd1c547886f0162 0x193418a804510d2) (w 0xb6406980090516 0x6c3f48121102e 0x484046806a8243 0x21ca090c01b0fd2))) (q (q (w 0x2439380db01c2 0x213441e83a501a6 0x11424f886881b7 0x36e06d885a81c3) (w 0x4de439831d151d 0x6c3f4808d0449 0x38406d408d8c46 0x34c00d82f7011a)) (q (w 0x1b6022886900da 0x24c4368651026d 0x6c3f4864d05ca 0x12cc3e780d30012) (w 0x17742e68a9e811b 0x36c046806c81b7 0xafc17687ac80db 0x12d441e812101a6))))))) (q (q (q (q (q (q (w 0x2c443584b90036 0x1b4437804510d2 0x234255884c811b 0x2002022c04510d2) (w 0x1ac439804515da 0x2400d87e900da 0x8e4101401b81a6 0xf3c1ff40458402)) (q (w 0x1b6224884080d7 0x23641f8cef10e9 0x34e4d289570fc5 0xc7432b858917f5) (w 0x2d5a06dc65b0012 0x2432b80e18066 0x30c1c441218cb6 0x36c52940bb8176))) (q (q (w 0x426020810881b7 0x2209bc18d03b1 0x26f20b6c65b19ca 0x63643e82a7020a) (w 0x6a0c7c65918b9 0x12bc636419996d6 0x6865d8888f0966 0x2414c83b304bd)) (q (w 0x6620dec8230b4e 0x12ac0d041bf8cb6 0x126404041a18932 0xae4040c4ab0966) (w 0x2d451084808397 0x21242be8399125e 0x7745ff880d1762 0x72c411835f0aba)))) (q (q (q (w 0x1f6c0d084ab10fa 0x295441b818f0966 0x208c0d0855d101a 0x63e24c84af0396) (w 0x1fd2040cd070101 0x792040c081031e 0x37452c81530052 0x424085897f01b2)) (q (w 0x148c17280410812 0x11943b3402982ee 0x21242918b891282 0x1060408885095e) (w 0x8040d7848f118d 0xbc424180b7008a 0x1140d88040808b 0x1cfc01487f50b5a))) (q (q (w 0x12cc02481a10fb6 0x15841de848318f6 0x20444284af1092 0xa424c88668053) (w 0xa4255887c8053 0xa4259815c8053 0x232400d40298932 0x1063ed80c11a46)) (q (w 0x334022c657181d 0x2c4c00e40818052 0x67452e83e70a4a 0x21f420e8bb104d6) (w 0x11d200ec867111e 0xa442c805f054e 0x2acc1d980508183 0x169c0148bf70182))))) (q (q (q (q (w 0x1a9c09180c480a3 0xc7c23c8a5d1626 0x240de896f01c6 0x10744cc88730cb6) (w 0x212439f8051111e 0x3e441188591a46 0xa45fb886710fa 0x14625c84a71762)) (q (w 0x2ec402887051109 0x216425c84a710ce 0x219a028c8490052 0x3063ed88230582) (w 0x21cc048c6570121 0x144014849f0182 0x42601480908183 0x6a2085c18d111d))) (q (q (w 0xa402880c10212 0x30601481a880a3 0x1bc32b80cd18c1 0x1f6c5e6880d0182) (w 0x216441180510fea 0x20440640c18052 0x219c5b18885179a 0x30424f8bf71092)) (q (w 0x1f6c41180510fea 0x37c0cc802910b2 0x1f6c060849f10ce 0x2acc06340819046) (w 0x42c066859f17fe 0x13c38283b3110a 0x219c424805110b2 0x12e42538bb10052)))) (q (q (q (w 0x144081404f8102 0x196c00480810972 0x2e0400e40c1809e 0x13c03780c1019a) (w 0x12e4253886717ee 0x208c02887f50102 0xa442c8d231092 0x1bc2ae8044803b)) (q (w 0x74683801d0052 0x31a022c02900de 0x1140488bff0cae 0x348c19340458052) (w 0x2164022801b08be 0x741788c5d0052 0x21640228040809f 0x106027880d0052))) (q (q (w 0x219c02080ed0771 0x21644428bd90432 0x11400d88490052 0x74683801d05e2) (w 0x222c5ff80ee8083 0x2f52027c0290082 0xa442c8d230aba 0x13e027888b003a)) (q (w 0x221410c84a710cd 0x11400d8849009e 0x6ca027c02910b2 0x3174020804f06aa) (w 0x6c22f801d1a46 0x1060148859008a 0x348c4428561064d 0x2164022801b08be)))))) (q (q (q (q (q (w 0x13e00e82ed0052 0x348c15a80b508f1 0x6c176885908be 0x14600e8029008a) (w 0x341c028819507f9 0x13e00e804f0aba 0x1f6c027824d1019 0x11400d845f1a46)) (q (w 0xaba027c02910b2 0x13c02288490052 0x14600e8d07110a 0x159c05d82df1355) (w 0x2c9c2be8b95033a 0x2164691873f111e 0x20642487f50052 0x2c7c44283b3045d))) (q (q (w 0x212443380670e0a 0x104022802910b2 0x1445ff8081094e 0x2212020c80d009e) (w 0x212401480cd055e 0x206020804f008a 0xc9c23c8afd063d 0x267426f84e30322)) (q (w 0x127c4338067033a 0x1fd4040888f0216 0x13c179804100a2 0x74022801b08be) (w 0x216439f88491a46 0x10625d801d8052 0x11e407f80fb06fd 0xd6c323818506ae)))) (q (q (q (w 0xc8c114831f0c16 0x1160c880fd01b2 0x1cfc02280410fb5 0xa45fb888f10b2) (w 0x106433801b16d6 0x138c23b812d0999 0xe9c26f899c809f 0x33ac029890080a3)) (q (w 0x15e2029c88f0e7e 0xf24040c39f0aca 0x1b7c02085e100a6 0x284447801d07ba) (w 0x1445fb8067009e 0xa442c88670036 0xa404088588083 0x152425d835e8103))) (q (q (w 0x18ac225854309ae 0xf2436e86e912ca 0x14c44285a50102 0x1040ed85e104e6) (w 0x223c00e83dd0e7e 0x19c02780a10766 0x219c00d805117ee 0x96a020c02910b2)) (q (w 0x14600e8d070976 0x22140288a8b0fe9 0x10430483c5084e 0x106433888f0142) (w 0x152425d89e10fb5 0x14600e802910b2 0x196c048822504a5 0xa4020801d00a7))))) (q (q (q (q (w 0x72020c01d0946 0xa9c02840678946 0x219c037887d020a 0x7425a802900ce) (w 0x6c153800e80a3 0x334406885902da 0x21f4020802900a2 0x7425a801d0316)) (q (w 0xfcc1078388801f 0x1954007401d87ee 0x127c54088628053 0x194c443801b0ac6) (w 0xa1400786510016 0x20ea020c0290012 0x14624f886107de 0x146028849f1095))) (q (q (w 0x34243ea878b020d 0x2a043a58a550ac6 0xa1425c867100a2 0x214a028c6530036) (w 0x191c22f84c90b7a 0x27bc033c2850e8e 0x1944329801b00a2 0x12d402084ab0012)) (q (w 0xc9a020c029001e 0x207c17683a50ac6 0x221c431852d134e 0xe1c329801b08be) (w 0x12ac42a849f0016 0x2c40488450ca2 0x14602084b5001e 0x2063ea8b2b0f95)))) (q (q (q (w 0x191c040878b1581 0x14241a580190516 0x194c00484b9093e 0x2d456340198ca2) (w 0x113c2d9845b0ebe 0x127c176800b0972 0x2182040c6710eb6 0x127c32880811656)) (q (w 0x24c22787e48103 0x1d6c04088531096 0x1944329849f0a12 0x29ca00cc0190ce2) (w 0x643fe83a512c6 0x210c64383448033 0x2daa040c6710ca2 0x15a417d89330aae))) (q (q (w 0x6c1ef80811082 0x1fec32886531086 0x12ac00485430032 0x12d4014804100a2) (w 0x268c41f4019801e 0x146270804188be 0x1444b18ae70035 0x11c435080cd10f2)) (q (w 0x6c3d9804080a3 0x106238805100de 0x22028c4710375 0x14432d8081813a) (w 0x200a020c0411006 0x196c0668009013a 0x144401409188e2 0x1460488471019a))))))))) (q (q (q (q (q (q (q (q (w 0x2463f58b971005 0x37c40c81f719e1 0x199c5b58803062a 0x1ecc00d885d0376) (w 0x10425d87d108e2 0x128c028847100de 0x14c02040518082 0x106028865f08e2)) (q (w 0x6c02882c310f1 0x196401940418082 0x14e32c855a80a3 0x13ac04ec6590795) (w 0x13ac47280090082 0x15dc58f40418082 0x2862a38d1d087a 0x196c00d84e10139))) (q (q (w 0x12d402040bb8102 0x31e11b801a8183 0x6c06382c31089 0x1fea063c1210182) (w 0x138422f80c11346 0x2ee05d81210036 0x2206cc26f17d1 0x36606c865911ca)) (q (w 0x19d44fd80c10eb6 0x2c4037801b09c2 0x3be23880bb0082 0x191c408828d06ad) (w 0xe942f480b9017e 0x11dc23a80770ae2 0x117c0608471121a 0x1bc25c801b09c2)))) (q (q (q (w 0x10405d80b108e2 0x2c4037801b135a 0x2e602080bb08e2 0xbb44e08013015d) (w 0x27ec23880ef0172 0x10405d86750972 0x10424f807f0106 0x18e03185168173)) (q (w 0x19d44fd80c101b1 0x11c4037801b09c2 0x10405d80b1093e 0x231c01a80ae817f) (w 0x2fc09582ed026e 0x27ec0588471093e 0x10405d86750972 0x26c15e40358172))) (q (q (w 0xd601a80c68083 0x2060d586590101 0x26e1f984df0995 0x204a057c0810031) (w 0xa7a05cc0350966 0x1f1405187df190e 0x204c32f86790172 0x17743118543006a)) (q (w 0x197c31188b11022 0x2e632b80268147 0xbe4098035005d 0xbc03e8d110a8d) (w 0x206425d88110892 0x208c005881f0032 0xbe2598813006a 0x206401783e30f89))))) (q (q (q (q (w 0x205c01a801900fa 0x26a205dc81300de 0x2ec24c8543048a 0x2ea05fc02f0f8a) (w 0x2e440f40c18932 0x208c26d801b13be 0x206c40880bf0176 0x207a05cc0c1102a)) (q (w 0x204405c800b121e 0x3042a1824502ee 0x2ec257802f0f8a 0x2e425588188173) (w 0xd414440b98176 0x194c03e40bb8032 0x1f1425188110bd6 0xd44118819005e))) (q (q (w 0x1f605d84991026 0x208c01a84991025 0x1f603e881f0016 0x2fe01a84af1025) (w 0x288c4ab82cf0035 0x20642ee80bf1022 0x206205fc6230176 0x91401787c50aa2)) (q (w 0x112060c0bb00fa 0xc8c1be83190292 0x2b5420485ed1416 0x1954407853901fa) (w 0x9143898813156e 0x208c0bb807d102a 0x206401787c5017e 0x30440884af0176)))) (q (q (q (w 0x312c32c805e808b 0x5dc2a484db0036 0x2c0db88230fee 0x1f41228045103e) (w 0x1f1405c80bb1032 0x12ac0294045805e 0xd44098027015a 0x14e022800b1046)) (q (w 0x206440f84af0145 0x269203ec0351026 0x1143ef803d1236 0x208c0298651103e) (w 0x14e05d805300fa 0xbc3e286550a69 0xaea03ec0450fbe 0x207a051c813006a))) (q (q (w 0xd4411800b134a 0x246c02287df1026 0x208c00580a3007a 0x203a051c813006a) (w 0x28c013865911ca 0x14c40d865f0456 0x8c407e82e08173 0x205c09e84e509ce)) (q (w 0x1f7c2068b150e26 0x2e424c8815008a 0x206c01787c50146 0x8ac013865700a6) (w 0x28c029881b0cbe 0x6403e8818804f 0x9c411800b103e 0xbe30c8638804f)))))) (q (q (q (q (q (w 0xd9c18881830459 0x177c2f081750742 0x6e00d8870808b 0x642020c09f0081) (w 0x76c37540538812 0x14da051c22700fb 0xfcc1c440b98c02 0x2441a40bb87ee)) (q (w 0x3065c782dc817f 0x282063c0350051 0x28626b899d0732 0xbc433c8d090831) (w 0xdba06cc00f006a 0x10642d38b030972 0xd409d82f101b2 0x142460d40d9801e))) (q (q (w 0x5dc3e584a70976 0x196c15383d50a92 0xd406c8513109e 0xbc406c848d001e) (w 0x135c68e40d98caa 0xa9c49f40a18142 0x3be007803510a6 0x2c442886f31225)) (q (w 0x2c625a883910a6 0x2c407dc93b0ff9 0x3f601a884b049e 0x1c7c06e82551135) (w 0x139c06c80350fca 0x2dac32d801b001e 0x12d425c88390f96 0x6c32a800f006a)))) (q (q (q (w 0x3f442588530cb6 0x142401a824301de 0x3f632d8655001e 0x1ff405887a310a9) (w 0x212c42987e501fa 0x1954077800f006a 0x213a058c65b01b2 0xa9c1ea803501ee)) (q (w 0x2c424f800f006a 0x2c632c86550cb6 0x1a3c64440d98956 0x15742578659007a) (w 0x14406c80b105da 0x3de26d83ca81df 0x288c332832d1005 0x6c06c805101de))) (q (q (w 0x3be3bd887880a3 0xea404b8c370181 0x1c444340978932 0x3bc26d84b3012e) (w 0x12bc04640718036 0x6c511814b011b 0x2c432c84990066 0x14601480d900a2)) (q (w 0x14204bc8a1061d 0x8c409f40518cb6 0x2bcc1ca8961090e 0x9c002830102e2) (w 0x6c1f48a530a12 0x9440e240b18b06 0x26e404a80b10302 0x1ff4141850f05aa))))) (q (q (q (q (w 0x38c072890309ae 0x23c0138509090e 0x1eba047c1dd0036 0x6c40ca83790b4e) (w 0x143c16a800505f2 0x200c1eb86ff0506 0x160138359011e 0x127c25c83811095)) (q (w 0xa2047c019006a 0x215432c885302e6 0x6a04ac839109e 0x144013865b011e) (w 0x215406680fa8163 0x196c05882a7139e 0xa432f865910a6 0x287c3e440b1818e))) (q (q (w 0x30601e83870faa 0x2c206cc13110c5 0x5f43e640ef8956 0x112468140fb8ffe) (w 0x6fa07ec5470a92 0x288c42e87d101be 0xcc2598051004e 0x195400784ab0932)) (q (w 0x1964058805f0036 0x3c32c80f680bf 0x2e0c3f540ff8caa 0x6a082c87710f2) (w 0x41407f81078cb6 0x17c32c80ad007a 0x2c42558655001e 0x3dc4ca88788163)))) (q (q (q (w 0x2c402f8655001e 0x3fe083865901de 0x14401384db0121 0x3c07780b100be) (w 0x3c33180ff0016 0x17e08380ff0016 0x17c32c80330051 0x2c07b800e8053)) (q (w 0x128c04a405f8cb2 0x196c00d884f00be 0x17e24c849f018e 0x1f4a048c11f107d) (w 0x9c43a81550966 0xa402f885f00a2 0x1a8c02640958956 0x196401e86551362))) (q (q (w 0x13604a802900be 0x14401384af0121 0x246259805f0956 0xea443b81550fa9) (w 0x9c2598091077e 0x12ac32c809500a2 0x9c02580fa8123 0xcc01489ef00a2)) (q (w 0x12cc005800f0cb2 0x311c048805f009a 0xa432c80510122 0x23c153402980be) (w 0x6c0288027127e 0x3c01488530cb6 0xa606386550cb2 0x1fc2025c6570035))))))) (q (q (q (q (q (q (w 0x141a026c38705ca 0xa2c28689771576 0x1460148009004e 0x12d442589c71071) (w 0x1bc428801b093e 0x215202fc019006a 0x1ff402f80ad11de 0xa400484ab015e)) (q (w 0x156a00cc019006a 0x28ac472405f8052 0x2424c884f00de 0x3c01a80190052) (w 0x12cc427408f8016 0x3c00c87d1006a 0x2560498a648123 0x12cc0058651144d))) (q (q (w 0x24400c87d10976 0x2be329801a8123 0x32b4178805716d5 0x24407c86530036) (w 0x15e00c885d0052 0x32b4401855d07b5 0x2402b800f0002 0x217404880f90052)) (q (w 0xa465640578032 0x6442e809101f2 0x12bc22c81248163 0x24407c89c7107e) (w 0x2c443c887510ba 0x2c602b80290032 0x2c400d808d0619 0x15c01480191546)))) (q (q (q (w 0x4bc66c8940811b 0x28c42f385e904c2 0xefc1a9866511ca 0x21d439584af107e) (w 0x2418e885d00ae 0xd442780db0052 0x64046800b001e 0x236000880280af)) (q (w 0x53c48082930385 0x158400d845f0c8e 0x1cac43a806f1546 0x2c43c80290012) (w 0x2c64278035001e 0x9c014896f0011 0x126425180b11a0e 0x2c600c805703ba))) (q (q (w 0x213c01a8a67001d 0x31e00c80570932 0x31c058845f015d 0x12644278035001e) (w 0x2f0a02bc01900ae 0x21e443b80b1807a 0x3c18e8a10818f 0xa400480c70ca2)) (q (w 0x1fac43c809105ca 0x40a063c01900ae 0xa400480c700b2 0x2b9a063c0570032) (w 0x11941df801b0752 0x12bc41f808f10ba 0xd442780c710ea 0x3be00c800b001e))))) (q (q (q (q (w 0x102c0a4816b0451 0xde41bf81b9084e 0x16142c389a50c5a 0x21e413a83531546) (w 0x1cac014800901de 0x24402b87eb05ca 0x6406388750c82 0x1d7c1fd873c818f)) (q (w 0x258c532800e81df 0x126442786a1006a 0x6402c88790946 0x126401a884e80b3) (w 0x9d443c800b001e 0x164401831706f2 0x24402b87eb05ca 0x64014800906a6))) (q (q (w 0x109c0b5822080b3 0x18b41bf813306ce 0x2a8c13a8907134a 0x21d4206808f10f2) (w 0x1fac172872b00b2 0x641a9809100ae 0x305202cc0290012 0x6c446384ef016e)) (q (w 0x10c4c4819503c2 0x32b41bc8803062a 0x24417280f914aa 0x9d402c885d06a6) (w 0x643f580290012 0x250441f404380ae 0x2b44278401095e 0x3c081803501b6)))) (q (q (q (w 0x217402188790016 0xa400480c700b2 0x15c04880f90032 0x2c056800e8087) (w 0x2c007808d00b3 0x23601480090032 0x40c1768753004d 0xa4004808d10ea)) (q (w 0x10c00c80570fd6 0x2441728a4a811b 0x1fac046887904ea 0xa4004801900ae) (w 0x15c04a87ea8123 0x3c00c808d10f2 0x10c17680270122 0xa454380088087))) (q (q (w 0x200c3f5808d10f2 0x10e02b80430032 0x10c0db84af0181 0x1f0431180b080af) (w 0x24623289a6811b 0x2443ea808d070d 0x148c013801b00b2 0x24402b408d8086)) (q (w 0x10c2918027011a 0x173406940578036 0x1fc44968844811b 0x1eac0bb808d009a) (w 0xf402185230032 0x1f045cf87c8809b 0xf405a804d070e 0x157422d84af0ebe)))))) (q (q (q (q (q (w 0x10c02b8d0705da 0x3a026c4b30906 0x10c0048651023a 0x136026801b0052) (w 0x194c5e98b57001d 0x13432b80290012 0x89425e404d80b2 0x13406684830032)) (q (w 0x23bc00740578ca6 0x194c12380290012 0x15e02680cd00ae 0xecc63b86490b25) (w 0x35c4738a31177a 0xa402b801b16d6 0x31ca046c00b0ca2 0x2462a6854909ae))) (q (q (w 0x8d419082090445 0xa2c50983090312 0x111c26c805c812b 0x30d42118375012a) (w 0x16640d889ff0ca2 0x38c07280910c92 0x2dac1c583b31206 0x9c29c896f1462)) (q (w 0x148c0148009011a 0x15c284801b0086 0x120c25d800b048e 0x1f8a02ec04d0032) (w 0xb60168011134a 0x2363f28b9f1071 0x10c328803d005a 0x12ec02680570036)))) (q (q (q (w 0x1740f4800b048e 0x327c26b80fc805b 0x15c00d80430a46 0x28202ec04d005a) (w 0x169429184830032 0x15c00d802d0086 0x38c197896e812b 0xa5c5b580271206)) (q (w 0x135c04a802b008e 0x6c28480430a46 0xb4014800900ae 0x13402e83dd0906) (w 0xa5c14e87e48057 0x1f2c4d3802705da 0xa4004805d0056 0x15c28480430a46))) (q (q (w 0xae241804d005a 0xac42a84d70191 0x15c00d80430a46 0x2392015c04d0016) (w 0x11e007802d854e 0x2402680570056 0x212a015c0190052 0x3c01a802b095e)) (q (w 0xec472404d8946 0x3c01480090077 0x12cc02c80d880af 0x13402b884b01b6) (w 0x10c00c800f006a 0x194c528404d8056 0x64328836280af 0x166015804d0016))))) (q (q (q (q (w 0x9b455084430481 0x5dc1b4854d0812 0xa8c02b805d85b6 0x12ec14b87cd004e) (w 0x2439182f500b2 0x13400588630052 0x2202bc02b0086 0x2c4318029053a)) (q (w 0x2245cf40598086 0x1643e684bb1076 0x218c02b87e70086 0xae015804d0016) (w 0x15e2e180bd0b81 0x1f2a02cc4990055 0x24407e817709ae 0x16402180190a3a))) (q (q (w 0x194c00d802b0946 0x16601584a7009a 0x10c329810d0035 0x2c01584a310aa) (w 0xac24c8059009a 0xebc26c84ce8057 0x1660468854809b 0x16426b89a90501)) (q (w 0x10c00d851d0032 0xb6037802c80b3 0x306c26b821f0859 0x226021851d048e) (w 0x1424044800b008d 0xa400484a70966 0x67c00d84bb0032 0x5d40b740898056)))) (q (q (q (w 0x23c29c8050811b 0xac16982f505da 0x1ddc028408f8052 0x12a028c0290a72) (w 0x3c18e804311aa 0x4c204ac0290012 0x252050c6031646 0x11c00440958ca2)) (q (w 0x151a023c0190052 0x432056c85518e6 0x147400c80ad01fa 0x2b6021806f0036) (w 0x1f2c42a81770121 0x64056851d09ae 0x246037801b0086 0x12bc25185090b29))) (q (q (w 0x130404a802b0052 0x2dac2ab8854815b 0x214c023884b0016 0x130404a84af0946) (w 0x4c0774047815a 0x231c5a781610932 0xac4f785870362 0x4e04a803d05da)) (q (w 0x194c056c0e1001d 0x2c604a80290012 0x128c529821f0191 0x6c02184d70032) (w 0x11c01a800f0016 0x6a023c0b10036 0x1bc4288baf0672 0x10c00c84af0946)))))))) (q (q (q (q (q (w 0x11e01580470fa6 0x2c01e865300b2 0x2c00940b1812a 0x6401483330162) (w 0x142009c00b0056 0x2c01e80590932 0x25432980470056 0xa419940138026)) (q (w 0x1d6a02cc02b0032 0x21402880710746 0x3c01a8095008e 0x4c33c802b0052) (w 0x21424c80590032 0x3c01a80950056 0x1a3c61540518026 0x14400c808f0052))) (q (q (w 0x4e04a8013001e 0x1b042bd85d10349 0x2a0414882930492 0xefc1e1871b1086) (w 0x148c232848507d6 0x77414a80290012 0x194c007405193de 0x10c00c80db14a2)) (q (w 0x3644e3803680b3 0x11040088050806f 0xdc42088451076 0xf4039801b0122) (w 0x16402380430032 0x4604a802b0026 0x24008800b0159 0x3a008c0950052)))) (q (q (q (w 0xa4004800b0076 0x126404840138022 0x11c0088013006f 0x22008c0890056) (w 0x3c00c8029005a 0x4402f40138016 0x11141ce402b8032 0x37458d81570616)) (q (w 0x2e3432284690532 0x1ffc1a98917077e 0x1c3c40287c30ff6 0x12bc24c80db0102) (w 0x3c61680090086 0xb600c80110052 0xa400480010271 0xb201dc0110086))) (q (q (w 0x4e00580130966 0x2c00784990075 0x4e0098d070966 0x4400980010ff9) (w 0x3c01a80290012 0x4400c81030016 0x132005c0290012 0x2b3c3e9400f8642)) (q (w 0x4e01480090086 0x201401584b31a0e 0xd60158d070022 0x10c28e80a11519) (w 0xb405780290012 0xd40158d07095e 0xd4c51b402d8966 0xb41c38cbb0077))))) (q (q (q (q (w 0x4402180290012 0x2b84591402d8016 0xb43ff808b0ff6 0xac2578d07006a) (w 0xb600580110032 0x6c25d84d70871 0x2384402806f081e 0x240818ad501ae)) (q (w 0xb43fe80430052 0x64008808b0ffe 0xf6683802a806b 0xa40048d0702a1) (w 0x4a023c019006a 0x142401a8285163a 0xa4004804700de 0x87c1234013805a))) (q (q (w 0x6c021800b0026 0x146016804700de 0x2ebc2a384bb00d9 0x4c123801900a2) (w 0x6c02184d70016 0x4e016804700de 0x14240098a5b0c8d 0xd4142804700de)) (q (w 0x4e0148009005a 0x4c01e800b006d 0x4c2518013094e 0xa6c0f6801a8027) (w 0x2c3348ac900ee 0x128c24c8539094e 0x6402180110026 0x1a2016c0290012)))) (q (q (w 0x17ac02e84ed09d2 0xb438787fb0f86 0x129c00583650cd2 0x238c25184990a72) (w 0x10c0088013004e 0xac01480090032 0xd60e081c4805b 0x21c555804506a1)) (q (w 0x153425987fd09ae 0x11244de870b1626 0x25dc25d80e30ff6 0x238c021813912c2) (w 0x1c3c0148009069e 0x64045800b1012 0x9c008802d0ffe 0x378026)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8389091381),(1,68008866511834724789567636),(2,2776769485512112659219778868034790374937174076),(3,139101912670389),(4,16711630906),(5,2040049),(6,13825851550),(7,16118796220722907686905792556446269444),(8,2039989),(9,2039991),(10,1824026574669053956),(11,130305215496357),(12,2040033),(13,1785946),(14,2170443155347414701820859834843140),(15,562999986904825860),(16,136354542592083),(18,1024045),(19,16711598134),(20,2039995),(21,2039976),(22,2040023),(23,72846488553457669969150128),(24,136351925583923),(25,15704498285),(26,594678616954595906677776840714565311990235848853170569220),(27,16710565940),(28,873798943896756375),(29,436882153163628569),(31,75321915809860),(32,279253966913708051),(33,2039904),(36,13423018121),(37,1925210),(38,240188780735765429095137230852),(39,423388398456815645),(41,117269383594331885975863300),(42,67707741942652379801518166),(43,2231332483792551035163357045030916),(45,1582216134711365682366193227472900),(49,77380144848956865694507176),(50,13691617436),(51,70729982375903699640213557),(53,1058464123825193155),(55,136904634491092),(58,855785096552456355),(60,959373385405841557),(61,16108044399),(62,277323052425806766473933455364),(69,1008923976355536948),(70,34155733423786129503821828),(73,7584178217),(75,6936800029963744804962),(76,13020446739),(77,3948026620172300861517),(78,12550381660),(81,2271830445472209030963810124660740),(83,959370087005331609),(85,8301994212053134778540),(87,2072666),(89,873787398487720084),(91,7896035226495579611288),(92,62129655603247),(93,264946674236677399775751061508),(95,1523770),(98,10182836931263069331474),(101,74956278805445373977673746),(106,1040449724912836771),(112,15704498235),(115,10256632915856673923090),(116,10256777031044749778965),(117,55617339931267281554931848),(120,968380584794800279),(122,486447590541058127),(131,1531994),(142,68725987041339),(154,436881603206488095),(161,828762947555885205),(170,53332152868889),(175,7859200291192307990687),(189,103914654646424),(200,1747438439814627332),(203,2170433252734053109969206095568900),(210,10773132750418941878306),(214,94569275629730),(218,7010591510957521117337),(227,16949563720568893953039920751840477188),(237,1769956437951479812),(239,12027664488512367419461),(241,1783467236833591300),(243,1823999633479925764),(262,589330793994064302261084176552),(266,1342104577746755623),(267,737844302162181460226912567322),(269,1053946229137195179),(276,215509513912350),(278,1751936541212688388),(281,596759038729728527849284264104),(286,77380144857964065351925928),(293,139104396091548),(296,32989107314727),(302,279803768318201326599764410372),(306,131405465510039),(312,53332421550111),(315,752701396096126923164906487840),(316,959367338091905177),(318,7932973754488771240105),(319,97318457409704),(323,103916332425365),(338,14499577742232557813764),(352,50033617985561),(363,1787979085415464964),(368,23576857594774246886965252),(369,213862461562910),(382,1085498367583641769),(385,139103322218668),(400,225328059175747842285173432324),(404,139103053717676),(410,13958232743344887075583355979930157060),(411,68725584339003),(415,139101912670395),(427,25692219515670119061798916),(430,10134184023),(432,118779507625996565514174468),(436,252231819058208793),(437,132507192058014),(440,1040435979809480854),(443,4169450602749328039969),(450,1085496718316200105),(451,136905304703000),(454,436883252473929757),(476,828762946817343591),(480,1044962119492493481),(483,138555108974652),(486,508966138702258255),(492,2170443155649904483204641665015812),(496,136354475982943),(498,824258248953847956),(508,1486237360290619461),(516,53332622811168),(535,9445818463006825767088),(536,633898146602663654818626011310),(550,12396716465226540220488),(574,100616455331999),(580,1085494516071702697),(584,8228216240208503824550),(585,7822104087728161775669),(607,94569275646117),(652,14832083051),(658,436896998114123807),(670,626470506366942362118397460648),(684,58829375463459),(693,9335137998564702724284),(703,77380144848953015792959657),(734,7584178250),(744,62129789820973),(758,53332622876701),(835,47832715681817),(838,1116993324109840424),(839,101167217483883),(840,240184548941989965276922576929),(844,3186967),(846,3186987),(849,60480052453449),(850,3219749),(854,3350805),(855,3219755),(862,3219787),(865,15952379017738504635807383276040265762),(888,382846104058011673),(896,1004407182790541471),(900,127006881472551),(901,51682885574723),(939,32988906012713),(965,47832447205401),(973,98966247514167),(1107,62129588461606),(1115,62129789820970),(1117,279256165937225753),(1118,53882177364018),(1119,7248601124),(1125,56630956449871),(1126,1677910021),(1132,824258248953872534),(1137,102266796671027),(1138,8389361723),(1149,1040432131384615062),(1164,32989107363845),(1173,139104865747039),(1174,2693476858882863341588),(1182,7181344845),(1184,463922444504809545),(1185,414377900465627161),(1188,1040435979809530006),(1193,32439284441120),(1194,7181492262),(1200,30790016974886),(1201,7584178244),(1210,1139533315634217118),(1211,32439351566358),(1213,122607896027295),(1216,4888645092909316044309325229195438),(1233,50583239802953),(1234,62129789829161),(1236,53332622934041),(1238,68726725238869),(1242,270246767524986921),(1251,56630956449865),(1253,62129588461638),(1256,9445818463005818880111),(1266,270248416993779748),(1274,53881573171253),(1275,50583642480708),(1280,59380540809289),(1284,112712626946228),(1285,436896998114320416),(1289,32989308706842),(1290,1040435979876753577),(1295,508967238213836873),(1297,68726725288027),(1303,51683154124870),(1304,6107619398),(1309,7248633924),(1310,59380809244745),(1312,508966138702258250),(1322,3959857193),(1323,846777897163497635),(1326,53332018872397),(1335,58830784970802),(1343,16980574314),(1344,53882177380402),(1345,441402797100326965),(1360,436882153163653145),(1363,53332421550153),(1365,436900846606327881),(1369,1085496718383702214),(1372,1117010361909420082),(1374,136349642858551),(1378,16644915299),(1383,53330273804313),(1386,53332153114646),(1388,1085496718316462281),(1400,51682885197843),(1405,136355147202671),(1407,855784546662473897),(1408,1071983718196240559),(1411,594281041112291349212685435016),(1415,3579091738697908314141),(1416,563003283695140889),(1423,51682885673030),(1424,563003283695018009),(1433,382838957232504857),(1434,27808651428806301539606548),(1436,423388948615307290),(1437,9445818463005819003055),(1445,47832447229983),(1448,5503361059),(1450,1071983719337189542),(1451,8389492795),(1456,8892371083904719020190),(1459,959370087072440473),(1461,6107619350),(1484,680074332206211092),(1502,13893099706),(1505,62129789820969),(1517,963883583378350277),(1521,11073847364),(1529,824258248953856148),(1530,57732997076640522871013512),(1534,131957100691567),(1538,77380144848956864553386152),(1547,495455339820146730),(1569,11208056935),(1575,62129655603248),(1580,846777347407683732),(1594,136351522463805),(1607,1117005970104869047),(1609,127558852419759),(1630,846777347407716521),(1638,138555110015085),(1661,7181320242),(1663,136353670561861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473764 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xe9455585e10d21 0x12cc2a687fd06ee 0x1e6c25d87fb0892 0x202401581dd0086) (w 0xb400c808b0016 0xdc00980270022 0x124c22e8034806f 0x25dc07180e5069e)) (q (w 0xd616a831704a2 0x169c2a3806f0009 0x6417c81fd0966 0x6c40ca802b005a) (w 0xe1c1c6825d0a46 0x238c4b082510076 0x27940d18b4b0022 0xc5c1bc82671232))) (q (q (w 0x241a780430016 0x9c01b82d50052 0x15944fa40058026 0xd4238833508ce) (w 0x148c01d838d000a 0x2464021802b03ba 0x238c150804112c2 0x27940cd834f0022)) (q (w 0xb540148009062e 0x1601b8013004e 0x44c41d8361007d 0x9740b484bb0d62) (w 0xe344a9825101d2 0x15445d82f9026a 0x2464021802b0032 0xd3c1508041016a)))) (q (q (q (w 0xc5c4f2819b0346 0x2584004897701ae 0xb54008802911c6 0x218c0098027006e) (w 0x16016800b000a 0x222408d81170175 0x26002873b106a 0x2e0028abd1041)) (q (w 0x462328af10999 0x13ac4728659017d 0x21ec448800510ae 0x142da4013800a) (w 0x9e00288828033 0x202a014c0050fb1 0x1442b402b800a 0xd60028864805b))) (q (q (w 0x224201bc005108d 0x14446403b800a 0xfe0028820807b 0x19ea020c0051111) (w 0x1439d4043800a 0x11e002887a808b 0x29fa028c0050fe5 0x144954055800a)) (q (w 0x176002868c80b3 0x2ae202fc00518e9 0x146474069800a 0x1be0028ccc80db) (w 0x2b12038c00519fd 0x140104073800a 0x1de00280ca8043 0xf1a018c0050061))))) (q (q (q (q (w 0x141f04081800a 0x160028afa810b 0x2ff401e88b70081 0x3b417782cc810f) (w 0x8e01183568113 0x65a045c45f0135 0x117c027408f919a 0x24627c801a809f)) (q (w 0x49a00dc4fd0035 0x13042a040958982 0xfc16c80508137 0x1042e6803c8143) (w 0x2ce41488320815b 0xfdc26540b18c8e 0xa4400440b18162 0xed41c74009817e))) (q (q (w 0xc8416b82290736 0x16fc10882130232 0x76c2b183090616 0x2f62ea85d703c6) (w 0x133c08c811705c1 0x30630886130b72 0x132c109846b001d 0x1324188400f8b8e)) (q (w 0x2432340c78c8a 0xd4c06382ff099a 0x2ea004c0470a3a 0x131c18882930522) (w 0x16fc0638b0f0012 0x1042eb8563008a 0x261a980470a3a 0x2a840bb82e504ed)))) (q (q (q (w 0x2f401b84b10052 0x79c18383050daa 0x84410984dd009a 0x11400485c7001e) (w 0x175c2ea85cd0ac6 0xd4c023851d0082 0x134432283108013 0x13740ed82290232)) (q (w 0x184c2dd85b90182 0x114004851d0c22 0x11c02085d70baa 0x195405f400986a6) (w 0x1bc0168009001f 0x1364d480468013 0x1a8a05ec33b014d 0x2ba060c027000a))) (q (q (w 0xc22004c06f0012 0x191c235830b07b2 0x2bc26b80b0818f 0x1914023804500b2) (w 0x2ba064c0410ac6 0x3242b180cb917a 0x17542eb806f0012 0x129401b40098082)) (q (w 0x2400740c99346 0x1474266400980de 0xe4168400f8c8a 0xd416080288073) (w 0x2bc01f8495095a 0x32a066c00900de 0x334065c02d00e6 0xea066c06f0062)))))) (q (q (q (q (q (w 0x33606680330caa 0x34e228843b0c69 0x108206cc50300dd 0x2206dc3ed086a) (w 0xf4c1cb40d981b2 0x1274038847481c7 0xb4048845f09aa 0x364004806f01cb)) (q (w 0x195405880be81d3 0x2442ea85d70a5a 0x104022806f00e6 0xd422e84d50012) (w 0x36606c802d01d2 0xda074c107017d 0x22c05840ed8e16 0x268c016408b88be))) (q (q (w 0x9fa058c45f006e 0x18ec31a823b0b46 0x3be04184510c36 0x157c0bd81110369) (w 0x25d42488b0081ef 0x1fc59d81d501ee 0x334602827f0c66 0x19cc06c866d01de)) (q (w 0x252207dc5cb0012 0x3f62af815902b6 0x3f40b281631291 0x33407d827b001a) (w 0x19cc06c866d01de 0x1c0207dc5cb0012 0x164423e855f02ca 0x3ec31d863f06d6)))) (q (q (q (w 0x3640048673019a 0x154c0b340fb8b96 0x3f616881d5001a 0xb1400186f10051) (w 0xac2c1805d039e 0xac4da80508007 0x2ccc01440ff85a6 0xb3407f810385de)) (q (w 0x115c01b80fd0006 0x40a001c02b050a 0x99417e40fd850a 0x3f601580fd142a) (w 0xc07e875700a1 0x51c05f802b050a 0xcfc0038141028a 0xc5407d845500ca))) (q (q (w 0x19cc33680ef019a 0xe2e580d90012 0x7f40ff82ef0091 0x14402e857f0b46) (w 0x8ec05f802b14aa 0xc19e823f0682 0x19cc33680cd0b06 0xe06c85cb0012)) (q (w 0xac14280730c8d 0xc256802c81f7 0x3ec05f40fd8012 0x195424a803508ca) (w 0x24001802d015e 0x3fe1e0853c81f7 0x168c25f80b70359 0x3fe1a082a901fe))))) (q (q (q (q (w 0x50c2af897b0135 0x57c01c4103856a 0x9fc31d85910326 0xe62d1807f0436) (w 0x416006836b1601 0x414174803900c5 0xaac24083ab17b6 0x12a422a80ff0206)) (q (w 0x3f407d80070682 0xb432a80af092a 0x19cc33680ef0006 0x33406c80090b96) (w 0x250401b400380de 0xd4232852d0952 0x1bc0578003004e 0xe600484950012))) (q (q (w 0x3dc057849d0135 0x1fc33682570137 0x3be33984571676 0x3bc31d82630135) (w 0x19cc33684571676 0x2954015407f80fe 0x18c19f8007017e 0x26e33980510032)) (q (w 0x2fc1428b330059 0x22403440ef8056 0x2fc14280ef0052 0x1a6015802d0ad2) (w 0x19cc33683150caa 0xb22044c1cd0b96 0x1c17484551676 0x26c04481cd0ce6)))) (q (q (q (w 0x9c020803900fe 0x172c06c86730cda 0xc066800900de 0xa401086468073) (w 0xcfc05f80ef050a 0xc542b4863b08aa 0xac01c86210082 0x364339866d004e)) (q (w 0x172c004800300de 0x7c40f980ea8043 0x1a40bc81470052 0xc5419f806501de) (w 0x195450440698476 0x9c04d802100d2 0x36433980410cda 0x1bc01c800d0b96))) (q (q (w 0x8600180cd0012 0x18d411d85af04fd 0xd2034c4570c76 0x125405f80af1506) (w 0x15a401580210caa 0xe431080690082 0x1bc33980d90cda 0xc01385cb0012)) (q (w 0x23640b082c88043 0x18d413f81f903ea 0x1c1a084550c76 0xe400686210042) (w 0x19cc33680cd0006 0x172c06c806f0012 0x157c08781428043 0x7ac069803997e6))))))) (q (q (q (q (q (q (w 0x1a6174845103ea 0x10c421781ef0071 0xba416482cb00d2 0x18ea01cc4510106) (w 0x18c13f801901b6 0x1c1a08bbd0072 0x20c339866d0caa 0xa14063401988a2)) (q (w 0x195405780bf06a6 0x17540138569008a 0x19b418a80410bae 0x8400c802b0ce6) (w 0x33406c800300de 0x22a001c5cb0012 0xc05640198a5a 0x8632880728007))) (q (q (w 0xb201cca5700f1 0xd2034c037147a 0x135407280450032 0x874281802d0122) (w 0x1cc32a80bf0606 0x28f401b40198b6e 0x280401b406f8b42 0x22c1078c1680ff)) (q (w 0x170400e85c28107 0x762db8003008a 0x2ca044c33b16cd 0x12041d582b5034e) (w 0x1c509850b022a 0xfc05f82b3062a 0x2c04480a1019e 0x2ba044c0d705a6)))) (q (q (q (w 0xd4044808b96d6 0x2ca044c00b0936 0x9f4078815f012a 0xeac172805107ca) (w 0xca424d84810052 0x8fc19d80070686 0x24616982b50566 0x7ec0b0825906e5)) (q (w 0x1d60e48075059a 0x26e1638bf506e5 0x344aa806b0081 0xb2457f81b100ba) (w 0x3602880f30136 0x9c0d8895500a9 0x1e400688fb059a 0xb4c143847f00ea))) (q (q (w 0x33c01482e500a2 0x9a006c0890122 0x15647d82cd1886 0x1760d8895500b9) (w 0x9945aa88bf004d 0x15402e82c9177a 0xe40ca80410006 0xb4c00682b10ca2)) (q (w 0x33c01482e500a2 0x32f2006c0890122 0x195400640398682 0x22404880cf0092) (w 0x22c006c035015e 0x1ae0e480b680ab 0xacc24083ad000d 0x125c045803480eb))))) (q (q (q (q (w 0x271c057405580aa 0xb9402888fb004e 0xdc044805501ae 0x23c2e2400d801a) (w 0xe0c02080031196 0x1ac03c8651015e 0x35c47d80270052 0x10f421083f1006a)) (q (w 0x12a402380850a9a 0xca4080800d092e 0x23ec01385610072 0xb94028805501ae) (w 0x2fc16980890052 0x1ae335847f0676 0xee2045c00d0051 0x9c125803d0bfa))) (q (q (w 0x18603086510082 0x7bc0f584531301 0xb340218bbd039a 0x18432a866d0596) (w 0xac4328808b0952 0x15406b88fb00d6 0xb9402880390652 0x10e16980890052)) (q (w 0xca402180750019 0xa417280510072 0xaca006c2d30112 0x34003806501a2) (w 0xa417280510072 0x2ba006c08905a6 0x2cc073814d012a 0x1b5c1d586990132)))) (q (q (q (w 0x7740d382e70902 0x15406b82b9052a 0xd0c00380bd01f2 0x29c13c823f0652) (w 0xe600680cf0112 0xe4021c4bf0599 0x3413c80a7047e 0x224169805501ae)) (q (w 0xe61cc8a3a801b 0xc6c02b82e300a5 0x2fc1b4837b0632 0x195405780590062) (w 0x3424d802902ee 0xd640398003008a 0x14e0238041007e 0x15c1d987090181))) (q (q (w 0x121401b8961161e 0xc405f84650a4a 0xa432a80af0962 0x14c01a808502aa) (w 0xc01f8045001a 0x14e023804100e6 0xd432a80310f15 0x14c2568029092a)) (q (w 0x2f8a029c651007e 0xc24082b70732 0x1745cc82cc80ab 0x2d402081dd05d2) (w 0x15c496805080af 0x5dc0068055016a 0x14c01b80470052 0xcec55080be80ab)))))) (q (q (q (q (q (w 0x3402a8057862a 0xdfa02ac0470052 0x282c2a68aa10146 0xd42328b0f0812) (w 0x2bc02c8353092e 0x1140068655017e 0x188c023802902ee 0x14202ac05507ba)) (q (w 0x1cc4d28059812e 0xf4001805300f6 0x11c014805700aa 0x23ec0214055801a) (w 0x3040578b6b01ae 0xd4258803700a6 0xbac053849b047e 0x10e029805504f2))) (q (q (w 0x2ac15b8c59002d 0x17cc12585f101a2 0x99c4e840178ad6 0xedc04783790b86) (w 0xd45b58a310776 0x12a424a803700e6 0xc54003866b08aa 0x2bc05f8353002e)) (q (w 0x14c00686730caa 0xa402180030082 0x1040498058801b 0x5e039803d0006) (w 0x15ec0608195160d 0x104049805105d2 0x125401a803d0006 0x1cc1a080370092)))) (q (q (q (w 0x14c021800d002e 0x10c25680430952 0x14742a48046801b 0x29c023802902ee) (w 0x140c00d83290682 0x1944029800d09aa 0x5e1608034801b 0xd405780211501)) (q (w 0x2fc006802b050a 0x8624a801b8caa 0xac567849b0051 0x3401080bf008e) (w 0x1a2006c6550036 0x1944020800d0006 0x10940bf86c28037 0x15ec45b86270ba2))) (q (q (w 0xa542de8093127a 0x10400183dd0a86 0x1cc03d802d007a 0x2ba00dc00d0036) (w 0x2fc00d802b00ce 0x3432a803d00e6 0xc4065401b8ca2 0x86328800d0caa)) (q (w 0x115c2d085fb0479 0xa441498037003a 0x4a422f8647147a 0x10400186730496) (w 0x1224039800d005a 0x1c03780628063 0xc33980310cda 0x2bc05f80410032))))) (q (q (q (q (w 0x1224006802d0caa 0x1e00d80210056 0xb422f828519f5 0x1040578007001a) (w 0x72003c655017e 0x191c27182910526 0x15a400180450106 0x1fa00cc45f0082)) (q (w 0x642968035093a 0x1c0138005015e 0x340168655017e 0x8a003c6510006) (w 0x2b542f68647014a 0x11c01a808508ba 0x14a42f64019805a 0x35404c80770046))) (q (q (w 0x5fc212801901c6 0x2e43138399073e 0xdc51d857b0ba2 0x170c0168047143e) (w 0x2f0c02885c107e2 0xc006803d00e6 0x6e003804100f6 0x258c0c182730031)) (q (w 0xf44aa8087189e 0x10401385690006 0x30c1958b348033 0xa940d2821507f2) (w 0x1a9435786bd03b6 0x5fc0ef808d0dbe 0x29045e186290ba2 0x15ec4e588a7182e)))) (q (q (q (w 0x642418a3b127a 0x11c0228a1f079a 0xc006802d007a 0x9c2b4800700f6) (w 0x6632880410036 0x113406286ad0dd9 0x1342a3809f07ea 0x297455384770996)) (q (w 0x188c14a804f0c8e 0x135c22f851d0032 0x1c023800d005a 0x2d4455381c68037) (w 0x32401a8b1f0022 0x6c01589430052 0x117c28e80450b06 0x1c023802d09ae))) (q (q (w 0x82c03b4011801a 0x151c1cf807d030e 0x11d407a8c1704e2 0x3c02780a914ba) (w 0x9c0028a6f1402 0x117c28e8041008a 0x24311801109ae 0x2bc02080730032)) (q (w 0x1c023800d005a 0x196400140078ca2 0x3627089f68013 0x3e22b85a10465) (w 0x464aa82150b85 0x20200cc0070075 0x1c009401b800e 0x2fc32c8040800f)))))))) (q (q (q (q (q (w 0xac00c80010036 0x85a000c01900be 0x139c0c883210d3a 0xa4c116401389ca) (w 0x3c649820c8037 0x168430c802f1566 0x6c009400f88ae 0x4e27384e50322)) (q (w 0xca00dc4890001 0x2007c5cb001e 0x23ec000401d8556 0x8e34780008043) (w 0x62000c0790001 0xbe025802b81c2 0x6405f8047023a 0xbe01780be8063))) (q (q (w 0x4a019c4950061 0xa442f484a901da 0x14b45408b5711ca 0x15840178033006a) (w 0xac2db831d004e 0x11400c8031017e 0xb419b80be8027 0x4e009802f0032)) (q (w 0x4a017cb570031 0x9405d4033820e 0x130c3238559051e 0x1b4c008403b89ce) (w 0xc0028025002a 0x9c2b086590082 0x114019801305fe 0x41c01840058032)))) (q (q (q (w 0x136c04e80308023 0x12b400c80470022 0x4e00d80048023 0xa4009800b1621) (w 0x6402380bf0022 0x2c59080508017 0x2fc0088029008e 0x1a1c01a400b8032)) (q (w 0xa4009803f092a 0x4e00580bf0022 0x16a00ac4950015 0x23941dd802509ca) (w 0x12c5b58a3101ba 0xdc00a80350056 0x2c00880290952 0xd4c18e801300a2))) (q (q (w 0x2e00c8045017e 0x2c0048a23020d 0x2a004c019008e 0x12540044013820e) (w 0x5601c84808013 0x7401140018002 0xecc517401b8032 0x7629683f1072e)) (q (w 0x1cc00185c50081 0x9401c801c804b 0xc0208313040e 0x16741628022804b) (w 0x14036861b07a2 0x11fc00e40238032 0x6c012811509a2 0x401184650a5a))))) (q (q (q (q (w 0xd432c80410006 0x5400580130012 0x2c32c80030082 0x2c32c80410a32) (w 0xecc5b040018032 0x140e9836d1462 0x541ae8370802b 0x1400480350002)) (q (w 0x5a000c0130016 0x4c000803f0012 0x3a2000c0110052 0x260258003005e) (w 0x64000802d001a 0xe14003800f00e2 0x6400080050006 0x2e4d6802c800f))) (q (q (w 0x1c00480190002 0xc56c80b0800f 0x4016800909c2 0x13843318019000a) (w 0x64000802d0012 0x2dac06f801e8007 0x40168003006a 0x114003803f0012)) (q (w 0xe01e80018032 0x1e00185dd0031 0x3632c80bf005e 0x288c023400f8082) (w 0x4600c8007092a 0xc03d8bc300a1 0x60068001001e 0x35c0088b6b0069)))) (q (q (w 0x1400480010042 0x1c00c80090016 0x198c01d85bc8003 0x24000803f00e6) (w 0xc00c8045001e 0xd000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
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
  have good : Claims4 f s2473764 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4054,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1001,(R Z1900 u69 69),Z2810⟩,⟨⟨(R u71 Z312 71),Z4154,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1213 u96 96),(R (R Z2168 u105 105) u122 122),Z3319⟩,⟨Z533,Z1433,Z2366,Z3900⟩,⟨(R u1 Z802 1),(R (R (R u32 Z1613 32) u64 64) u160 160),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3975⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4074 u60 60),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1063 6),Z1952,(R Z2858 u127 127)⟩,⟨(R u1 Z377 1),(R (R Z1292 u58 58) u154 154),(R u108 Z2256 108),Z3384⟩,⟨Z610,Z1487,Z2387,Z3918⟩,⟨(R u50 Z860 50),Z1704,Z2679,Z3995⟩⟩,⟨⟨⟨Z161,Z4107,Z161,Z161⟩,(R u70 Z1102 70),Z2017,(R u57 Z2926 57)⟩,⟨Z437,(R (R Z1347 u59 59) u155 155),Z2276,Z3495⟩,⟨(R u70 Z667 70),Z1525,(R Z2434 u127 127),Z3936⟩,⟨Z916,Z1757,(R (R Z2721 u61 61) u181 181),Z4015⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4127,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1153 71),(R u57 Z2072 57),Z3178⟩,⟨Z487,(R u32 Z1387 32),Z2335,Z3651⟩,⟨(R u71 Z729 71),Z1546,(R u57 (R u50 Z2490 50) 57),Z3957⟩,⟨(R (R Z973 u52 52) u148 148),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u50 Z2766 50),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4059,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1006,(R u6 Z1920 6),(R u63 Z2814 63)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4159 u60 60),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1226 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3325⟩,⟨(R (R Z552 u44 44) u140 140),(R (R Z1450 u61 61) u157 157),Z2371,Z3904⟩,⟨(R u1 Z811 1),(R u1 Z1653 1),(R (R Z2617 u52 52) u179 179),Z3981⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4080,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1073 6),(R u7 Z1971 7),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z385 1),Z1306,(R u108 Z2260 108),Z3415⟩,⟨Z633,(R u32 Z1492 32),(R u63 Z2392 63),Z3922⟩,⟨Z876,Z1715,Z2683,Z3999⟩⟩,⟨⟨⟨Z189,Z4111,Z189,Z189⟩,(R u7 Z1118 7),Z2028,(R u108 Z3095 108)⟩,⟨Z446,(R (R Z1370 u89 89) u123 123),Z2294,Z3505⟩,⟨(R u70 Z677 70),(R Z1530 u96 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3943⟩,⟨Z926,Z1769,(R Z2749 u113 113),Z4020⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4132,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1168 32),(R u57 Z2080 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z496,Z1403,Z2340,Z3689⟩,⟨Z739,(R u63 Z1553 63),(R u57 Z2499 57),Z3961⟩,⟨(R (R Z977 u52 52) u148 148),(R u108 Z1830 108),(R u50 Z2771 50),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4065,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1019,(R u6 Z1925 6),(R u63 Z2820 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4165 u60 60),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1234 57),Z2214,Z3353⟩,⟨(R u108 Z572 108),(R (R Z1454 u61 61) u157 157),Z2379,Z3908⟩,⟨(R u65 Z830 65),(R u65 Z1670 65),Z2627,Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4085,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1079 u150 150),(R u71 Z1994 71),Z2888⟩,⟨(R u65 Z399 65),(R (R Z1317 u89 89) u122 122),(R u108 Z2264 108),Z3424⟩,⟨(R u6 Z644 6),(R u32 Z1497 32),(R u63 Z2399 63),Z3928⟩,⟨Z898,(R Z1744 u114 114),Z2693,Z4005⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4117,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1127 7),Z2045,(R u125 (R u121 Z3136 121) 125)⟩,⟨Z466,(R (R Z1374 u89 89) u123 123),(R (R Z2302 u61 61) u173 173),Z3522⟩,⟨(R u7 Z697 7),(R u32 Z1537 32),(R u108 Z2462 108),Z3947⟩,⟨Z937,Z1784,Z2757,Z4024⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4137 u60 60),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1176,Z2117,Z3302⟩,⟨Z516,Z1410,Z2345,Z3746⟩,⟨(R u32 Z751 32),(R (R Z1583 u96 96) u127 127),(R u50 Z2547 50),Z3967⟩,⟨Z982,Z1852,Z2793,Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4069,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1051 u69 69),(R u70 Z1946 70),Z2833⟩,⟨Z368,Z1274,(R u108 Z2252 108),Z3376⟩,⟨Z596,(R u32 Z1483 32),Z2383,Z3912⟩,⟨(R u50 Z849 50),Z1693,(R (R Z2644 u113 113) u123 123),Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4102,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1095 70),(R u71 Z2003 71),Z2908⟩,⟨Z425,Z1322,(R u108 Z2268 108),Z3446⟩,⟨(R u6 Z651 6),Z1513,Z2412,Z3932⟩,⟨Z905,Z1749,Z2703,(R Z4009 u60 60)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4121,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1144 71),Z2059,(R u125 (R u121 Z3149 121) 125)⟩,⟨Z478,(R u32 Z1380 32),Z2331,Z3613⟩,⟨(R u71 Z717 71),(R u63 (R u32 Z1541 32) 63),(R u108 Z2473 108),Z3951⟩,⟨Z947,Z1795,Z2761,(R Z4029 u60 60)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4143,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1190,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3314 u96 96) u127 127)⟩,⟨Z527,Z1421,Z2358,Z3866⟩,⟨Z769,(R (R (R u32 Z1609 32) u64 64) u160 160),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3971⟩,⟨Z995,(R Z1874 u5 5),(R Z2804 u114 114),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4055,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1002,(R Z1901 u69 69),(R u63 Z2811 63)⟩,⟨⟨(R u71 Z313 71),(R Z4155 u60 60),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1220 57),Z2170,Z3320⟩,⟨(R (R Z549 u44 44) u140 140),Z1434,Z2367,Z3901⟩,⟨(R u1 Z804 1),Z1640,Z2594,Z3976⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4075,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1067 6),Z1958,Z2859⟩,⟨(R u1 Z379 1),(R (R Z1293 u58 58) u154 154),(R u108 Z2257 108),Z3385⟩,⟨(R Z627 u69 69),Z1488,(R u63 Z2388 63),Z3919⟩,⟨(R u50 Z863 50),(R u50 Z1705 50),Z2680,Z3996⟩⟩,⟨⟨⟨Z162,Z4108,Z162,Z162⟩,Z1110,Z2019,(R u57 Z2927 57)⟩,⟨Z440,(R (R Z1348 u59 59) u155 155),Z2281,Z3496⟩,⟨(R u70 Z670 70),Z1526,Z2435,Z3940⟩,⟨Z919,Z1760,(R (R Z2722 u61 61) u181 181),Z4016⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4128,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),(R u57 Z2074 57),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z490,Z1389,Z2336,Z3661⟩,⟨(R u71 Z730 71),(R u63 Z1547 63),(R u57 (R u50 Z2493 50) 57),Z3958⟩,⟨(R (R Z974 u52 52) u148 148),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2767,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4060 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1008,(R u6 Z1921 6),(R u63 Z2815 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4160,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1229 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327⟩,⟨(R (R Z553 u44 44) u140 140),(R (R Z1451 u61 61) u157 157),Z2372,Z3905⟩,⟨(R Z814 u145 145),(R u1 Z1656 1),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3982⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4081,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1074 6),(R u7 Z1978 7),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u1 Z386 1),Z1307,(R u108 Z2261 108),Z3417⟩,⟨(R u6 Z635 6),(R u32 Z1493 32),Z2393,Z3923⟩,⟨Z882,Z1724,Z2690,Z4000⟩⟩,⟨⟨⟨Z190,Z4113,Z190,Z190⟩,(R u7 Z1120 7),Z2033,(R u108 Z3097 108)⟩,⟨Z447,(R (R Z1371 u89 89) u123 123),(R (R Z2297 u61 61) u173 173),Z3517⟩,⟨(R u70 Z679 70),(R Z1531 u96 96),(R (R Z2459 u64 64) u176 176),Z3944⟩,⟨Z928,Z1778,Z2753,Z4021⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4134,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1170,(R u57 Z2081 57),(R u125 Z3193 125)⟩,⟨Z506,Z1404,Z2341,Z3690⟩,⟨(R u32 Z745 32),Z1571,(R u57 Z2502 57),Z3962⟩,⟨Z978,(R u108 Z1834 108),Z2781,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4066,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,(R u70 Z1935 70),(R u63 Z2821 63)⟩,⟨(R u71 (R u70 Z343 70) 71),(R u57 Z1235 57),(R (R Z2222 u105 105) u123 123),Z3372⟩,⟨Z574,(R Z1475 u89 89),Z2380,Z3909⟩,⟨(R (R Z840 u89 89) u113 113),(R u65 Z1673 65),(R (R Z2641 u113 113) u123 123),Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1086 70),(R u71 Z1997 71),Z2892⟩,⟨(R (R Z417 u89 89) u105 105),(R (R Z1318 u89 89) u122 122),(R u108 Z2265 108),Z3441⟩,⟨(R u6 Z647 6),Z1499,(R u63 Z2401 63),Z3929⟩,⟨Z900,Z1746,(R Z2696 u114 114),Z4006⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4118,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1129 7),Z2049,(R u125 (R u121 Z3137 121) 125)⟩,⟨Z468,Z1375,(R Z2324 u105 105),Z3524⟩,⟨(R u7 Z700 7),(R u63 (R u32 Z1538 32) 63),(R u108 Z2466 108),Z3948⟩,⟨Z939,Z1786,(R u50 Z2758 50),Z4026⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4138,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 Z1178 32),Z2124,Z3304⟩,⟨Z519,Z1411,Z2346,Z3756⟩,⟨Z752,(R (R Z1584 u96 96) u127 127),(R u50 Z2548 50),Z3968⟩,⟨Z983,Z1860,Z2794,(R Z4045 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4071,Z35,Z35⟩,(R Z1054 u69 69),(R u70 Z1947 70),Z2838⟩,⟨(R u1 Z370 1),Z1275,(R u108 Z2253 108),Z3378⟩,⟨Z599,(R u32 Z1484 32),Z2384,Z3915⟩,⟨(R u50 Z854 50),(R u50 Z1696 50),(R Z2645 u123 123),Z3992⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4103,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1097 70),(R u71 Z2004 71),Z2909⟩,⟨Z431,(R (R Z1344 u59 59) u155 155),(R u108 Z2269 108),Z3488⟩,⟨(R u6 Z653 6),Z1514,Z2419,(R Z3933 u60 60)⟩,⟨Z907,Z1751,Z2704,(R Z4010 u60 60)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4123,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1146 71),Z2062,(R u125 (R u121 Z3150 121) 125)⟩,⟨Z480,(R u32 Z1381 32),Z2332,Z3632⟩,⟨(R u71 Z720 71),(R u63 (R u32 Z1543 32) 63),(R u108 Z2474 108),Z3952⟩,⟨Z950,Z1798,Z2762,Z4030⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4144 u60 60),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1196,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3315 u96 96) u127 127)⟩,⟨Z528,(R Z1422 u96 96),Z2360,Z3868⟩,⟨(R Z786 u96 96),(R (R (R u32 Z1610 32) u64 64) u160 160),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3972⟩,⟨Z998,(R Z1875 u5 5),Z2806,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4057,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1003,(R u6 Z1909 6),Z2812⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4156,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1223 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3321⟩,⟨(R (R Z550 u44 44) u140 140),Z1436,Z2368,Z3902⟩,⟨(R u1 Z806 1),(R u1 Z1644 1),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3979⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4078,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1069 6),(R u7 Z1962 7),Z2875⟩,⟨(R u1 Z382 1),(R (R Z1294 u58 58) u154 154),(R u108 Z2258 108),Z3388⟩,⟨(R Z628 u69 69),Z1490,Z2389,Z3920⟩,⟨Z866,(R u50 Z1707 50),Z2681,Z3997⟩⟩,⟨⟨⟨Z164,Z4109,Z164,Z164⟩,(R u7 Z1113 7),Z2022,(R u57 Z2928 57)⟩,⟨Z442,Z1353,Z2283,Z3500⟩,⟨(R u70 Z673 70),(R Z1528 u96 96),Z2444,Z3941⟩,⟨Z921,Z1763,(R (R Z2725 u61 61) u181 181),Z4017⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4129 u60 60),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1156 71),(R u57 Z2076 57),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z493,(R u32 Z1392 32),Z2337,Z3663⟩,⟨(R u71 Z732 71),(R u63 Z1549 63),(R u57 (R u50 Z2496 50) 57),Z3959⟩,⟨(R (R Z975 u52 52) u148 148),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2768,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4061,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1011,(R u6 Z1923 6),(R u63 Z2817 63)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4162 u60 60),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1231 57),(R u108 Z2201 108),Z3351⟩,⟨(R u108 Z557 108),(R (R Z1452 u61 61) u157 157),Z2374,Z3906⟩,⟨(R u65 Z821 65),(R u1 Z1659 1),(R (R Z2620 u59 59) u179 179),Z3983⟩⟩,⟨⟨⟨Z88,Z4082,Z88,Z88⟩,(R u6 Z1076 6),(R u71 Z1991 71),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R Z391 u137 137),Z1309,(R u108 Z2262 108),Z3420⟩,⟨(R u6 Z638 6),(R u32 Z1494 32),(R u63 Z2394 63),Z3924⟩,⟨(R Z894 u114 114),Z1730,Z2691,Z4003⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4114,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1122 7),Z2034,(R u108 Z3098 108)⟩,⟨Z457,(R (R Z1372 u89 89) u123 123),(R (R Z2299 u61 61) u173 173),Z3519⟩,⟨Z686,Z1534,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3945⟩,⟨Z929,Z1780,(R u50 Z2754 50),Z4022⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4135,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u32 Z1172 32),(R u57 Z2083 57),(R Z3210 u122 122)⟩,⟨Z510,Z1405,Z2342,Z3696⟩,⟨Z746,Z1572,(R u57 Z2503 57),Z3963⟩,⟨Z980,(R u108 Z1839 108),Z2782,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4067,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1025 u5 5),(R u70 Z1938 70),(R u63 Z2823 63)⟩,⟨(R u71 (R u70 Z344 70) 71),Z1269,(R u108 Z2250 108),Z3373⟩,⟨Z580,Z1481,Z2381,Z3910⟩,⟨Z845,(R u65 Z1679 65),(R (R Z2642 u113 113) u123 123),Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4087 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1089 70),(R u71 Z2000 71),Z2906⟩,⟨Z421,(R (R Z1319 u89 89) u122 122),(R u108 Z2266 108),Z3443⟩,⟨(R u6 Z648 6),Z1500,Z2409,Z3930⟩,⟨Z902,Z1747,(R Z2697 u114 114),Z4007⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4119,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1132 u151 151),Z2051,(R u125 (R u121 Z3138 121) 125)⟩,⟨Z469,(R u32 Z1376 32),Z2329,Z3550⟩,⟨(R u7 Z706 7),(R u32 Z1539 32),(R u108 Z2467 108),Z3949⟩,⟨Z942,Z1789,(R u50 Z2759 50),Z4027⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4141,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1181 32),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3307⟩,⟨Z522,Z1416,Z2348,Z3823⟩,⟨(R u32 Z755 32),(R u32 Z1599 32),(R u50 Z2551 50),Z3969⟩,⟨Z984,Z1866,(R Z2800 u114 114),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4072,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1057,(R u70 Z1949 70),Z2839⟩,⟨(R u1 Z373 1),Z1277,(R u108 Z2254 108),Z3380⟩,⟨(R Z601 u5 5),(R u32 Z1485 32),(R u63 Z2385 63),Z3916⟩,⟨Z856,(R u50 Z1699 50),(R (R Z2646 u113 113) u123 123),Z3993⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4104,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1099 70),Z2011,Z2910⟩,⟨Z433,(R (R Z1345 u59 59) u155 155),(R u108 Z2271 108),Z3489⟩,⟨(R Z656 u142 142),Z1516,Z2421,(R Z3934 u60 60)⟩,⟨Z911,Z1752,Z2707,Z4011⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4124,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1148 71),(R u57 Z2067 57),(R (R u125 Z3155 125) u127 127)⟩,⟨Z481,Z1383,Z2333,Z3642⟩,⟨(R u71 Z723 71),(R u63 (R u32 Z1544 32) 63),(R u108 Z2479 108),Z3955⟩,⟨Z951,Z1799,(R u50 Z2764 50),Z4032⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4145,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1202,(R u108 Z2156 108),Z3317⟩,⟨Z529,(R Z1427 u96 96),Z2361,Z3896⟩,⟨(R u1 Z795 1),(R (R (R u32 Z1611 32) u64 64) u160 160),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R Z3973 u60 60)⟩,⟨Z999,Z1883,Z2807,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4058,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1004,(R u6 Z1912 6),Z2813⟩,⟨⟨Z315,Z4158,Z315,Z315⟩,(R u57 Z1225 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3323⟩,⟨(R (R Z551 u44 44) u140 140),Z1445,Z2369,Z3903⟩,⟨(R u1 Z809 1),(R u1 Z1647 1),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3980⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4079,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1071 6),(R u7 Z1965 7),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z383 1),(R (R Z1295 u58 58) u154 154),(R u108 Z2259 108),Z3412⟩,⟨(R Z630 u69 69),Z1491,(R u63 Z2390 63),Z3921⟩,⟨Z873,(R u50 Z1710 50),Z2682,Z3998⟩⟩,⟨⟨⟨Z188,(R Z4110 u60 60),Z188,Z188⟩,(R u7 Z1116 7),Z2025,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z443,Z1365,Z2285,Z3501⟩,⟨(R u70 Z676 70),(R Z1529 u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3942⟩,⟨Z924,Z1768,(R (R Z2726 u61 61) u181 181),Z4018⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4130,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1163,(R u57 Z2078 57),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z495,(R Z1399 u60 60),Z2339,Z3665⟩,⟨Z735,(R u63 Z1550 63),(R u57 (R u50 Z2497 50) 57),Z3960⟩,⟨(R (R Z976 u52 52) u148 148),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u50 Z2770 50),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4063,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1013,(R u6 Z1924 6),Z2818⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4163,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1232 57),(R u108 Z2203 108),Z3352⟩,⟨(R u108 Z560 108),(R (R Z1453 u61 61) u157 157),Z2377,Z3907⟩,⟨(R u65 Z824 65),(R Z1661 u161 161),Z2626,Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4084,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1077 6),(R u71 Z1993 71),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u65 Z396 65),Z1312,(R u108 Z2263 108),Z3422⟩,⟨(R u6 Z642 6),(R u32 Z1496 32),Z2395,Z3927⟩,⟨(R Z896 u114 114),(R Z1742 u114 114),Z2692,Z4004⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4115,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1124 7),Z2035,(R (R Z3100 u122 122) u123 123)⟩,⟨Z463,(R Z1373 u123 123),(R (R Z2300 u61 61) u173 173),Z3521⟩,⟨(R u7 Z688 7),(R u32 Z1535 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3946⟩,⟨Z933,Z1783,Z2755,Z4023⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4136,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u32 Z1174 32),Z2086,Z3301⟩,⟨Z512,Z1409,Z2343,Z3697⟩,⟨(R u32 Z749 32),(R (R Z1582 u96 96) u127 127),(R u57 Z2506 57),Z3964⟩,⟨Z981,Z1848,Z2783,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4068,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1027 u5 5),(R u70 Z1944 70),(R u63 Z2824 63)⟩,⟨(R u71 (R u70 Z345 70) 71),Z1271,(R u108 Z2251 108),Z3375⟩,⟨Z590,(R u32 Z1482 32),Z2382,Z3911⟩,⟨Z846,(R (R Z1687 u105 105) u113 113),(R Z2643 u113 113),Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4088,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1091 70),(R u71 Z2002 71),Z2907⟩,⟨Z424,(R (R Z1320 u89 89) u122 122),(R u108 Z2267 108),Z3445⟩,⟨(R u6 Z650 6),Z1512,Z2410,Z3931⟩,⟨Z903,Z1748,Z2700,Z4008⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4120 u60 60),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1142 71),Z2054,(R u125 (R u121 Z3148 121) 125)⟩,⟨Z474,Z1378,Z2330,Z3581⟩,⟨(R Z709 u143 143),(R u32 Z1540 32),(R u108 Z2472 108),Z3950⟩,⟨Z945,Z1794,(R u50 Z2760 50),Z4028⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4142,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1186,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3313 u96 96) u127 127)⟩,⟨Z524,Z1417,Z2351,Z3854⟩,⟨(R u32 Z758 32),(R u32 Z1604 32),(R u50 Z2560 50),Z3970⟩,⟨Z988,Z1869,(R Z2801 u114 114),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4073,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1060 6),(R u70 Z1950 70),(R Z2856 u127 127)⟩,⟨(R u1 Z376 1),(R (R Z1291 u58 58) u154 154),(R u108 Z2255 108),Z3382⟩,⟨(R Z602 u5 5),Z1486,Z2386,Z3917⟩,⟨(R u50 Z858 50),(R u50 Z1701 50),Z2678,Z3994⟩⟩,⟨⟨⟨Z141,Z4105,Z141,Z141⟩,(R u70 Z1100 70),Z2016,Z2911⟩,⟨Z434,(R (R Z1346 u59 59) u155 155),(R u108 Z2273 108),Z3491⟩,⟨(R u70 Z664 70),Z1517,(R Z2433 u127 127),Z3935⟩,⟨Z913,Z1754,Z2710,Z4012⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4126,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1152 71),(R u57 Z2070 57),Z3158⟩,⟨Z484,(R u32 Z1386 32),Z2334,Z3644⟩,⟨(R u71 Z726 71),Z1545,Z2485,Z3956⟩,⟨Z952,Z1800,(R u50 Z2765 50),Z4033⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4153,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1210 u96 96),(R u108 Z2158 108),Z3318⟩,⟨Z530,Z1428,Z2362,Z3897⟩,⟨(R u1 Z798 1),(R (R (R u32 Z1612 32) u64 64) u160 160),(R (R (R u50 Z2566 50) u58 58) u178 178),(R Z3974 u60 60)⟩,⟨Z1000,Z1890,(R u63 Z2808 63),Z4053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
