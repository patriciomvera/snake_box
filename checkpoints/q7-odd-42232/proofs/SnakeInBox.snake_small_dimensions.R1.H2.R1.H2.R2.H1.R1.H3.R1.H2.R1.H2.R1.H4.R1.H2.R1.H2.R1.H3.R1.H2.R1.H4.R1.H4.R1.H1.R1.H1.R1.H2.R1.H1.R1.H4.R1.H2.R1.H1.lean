import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2438192 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (lf 11879686309) (lf 1597507) (lf 130857723322538)) (node (node (lf 87421443301523) (lf 3441021) (lf 87421443301523) (lf 87421443301523)) (lf 31339638579237) (lf 129207314768067) (lf 9372026984762097385646)) (node (node (lf 10805829787) (lf 139650191573046) (lf 10805829787) (lf 10805829787)) (lf 106115288604825) (lf 5704933397) (lf 17249067247)) (node (node (lf 100616656707747) (lf 136355146301546) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808193998979228) (lf 140202699612319) (lf 3277077))) (node (node (node (lf 630813) (lf 3342687) (lf 630813) (lf 630813)) (lf 7449468967) (lf 5704851525) (lf 8389501005)) (node (node (lf 101715094446217) (lf 109961363914776) (lf 101715094446217) (lf 101715094446217)) (lf 11437260579666835947542) (lf 1679557) (lf 132507057856721)) (node (node (lf 106113677910173) (lf 126456722931776) (lf 106113677910173) (lf 106113677910173)) (lf 11584834534455804051482) (lf 1794139) (lf 141304224751857)) (node (lf 10920724719606218145800) (lf 96111964126363120197550110) (lf 811043) (lf 3227943))) (node (node (node (lf 1812111379) (lf 3457387) (lf 1812111379) (lf 1812111379)) (lf 35737416605737) (lf 127007083520195) (lf 62129856929895)) (node (node (lf 102815008776339) (lf 123156577386536) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558569) (lf 16040730831) (lf 203416228479026)) (node (node (lf 11208532131) (lf 126458065109076) (lf 11208532131) (lf 11208532131)) (lf 68723570860077) (lf 14698586317) (lf 3162371)) (node (lf 58827831894059) (lf 140200551866527) (lf 1612345298024710182) (lf 3195187))) (node (node (node (lf 10182981046451145187346) (lf 3473779) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 132504104607913) (lf 128106595131529) (lf 110620845065368920025317422)) (node (node (lf 1286299) (lf 131953475846196) (lf 1286299) (lf 1286299)) (lf 106115288719541) (lf 132505178595529) (lf 25502392428)) (node (node (lf 99517413531813) (lf 131956025983066) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665309) (lf 1135026967093543068) (lf 3227913)) (node (lf 1053937981860438178) (lf 106115691389105) (lf 1117024664621465800) (lf 3309885)))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 5033746499) (lf 1941613)) (node (node (lf 86871620378770) (lf 3359103) (lf 86871620378770) (lf 86871620378770)) (lf 11363464596172608782372) (lf 5436448843) (lf 1657386792662171696)) (node (node (lf 10671579287) (lf 123157785346106) (lf 10671579287) (lf 10671579287)) (lf 7084382990303170461848) (lf 14295802005) (lf 17114718431)) (node (node (lf 100617059360931) (lf 138554572243056) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956091) (lf 6510338129) (lf 3162395))) (node (node (node (lf 1679517) (lf 3375461) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 117111478853827) (lf 132507057873101)) (node (node (lf 828746454143238280) (lf 128653061865496) (lf 828746454143238280) (lf 828746454143238280)) (lf 105015777091735) (lf 5436465227) (lf 141303419314353)) (node (node (lf 106113677893785) (lf 138551351017536) (lf 106113677893785) (lf 106113677893785)) (lf 105015911211163) (lf 1558297154224275482) (lf 141304224686273)) (node (lf 101716168335497) (lf 106115691405487) (lf 7181459523) (lf 3424553))) (node (node (node (lf 5570224147) (lf 3342701) (lf 5570224147) (lf 5570224147)) (lf 11215908654132681343016) (lf 126457663250626) (lf 69826572574823)) (node (node (lf 837756402579759250) (lf 136350717116456) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136297) (lf 14966972615) (lf 2089191)) (node (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (lf 68723839311925) (lf 16980336797) (lf 3227907)) (node (lf 10994736881380318609451) (lf 9371810785588751548590) (lf 16040911047) (lf 3473717))) (node (node (node (lf 99516339658901) (lf 3375481) (lf 99516339658901) (lf 99516339658901)) (lf 1080969475564880040) (lf 1044949476249747592) (lf 132507192090799)) (node (node (lf 12684861589) (lf 102266795671606) (lf 12684861589) (lf 12684861589)) (lf 106115288719529) (lf 132506252353741) (lf 208915598770236)) (node (node (lf 98967590600869) (lf 126458870415456) (lf 98967590600869) (lf 98967590600869)) (lf 106115557138605) (lf 53332690034719) (lf 3260685)) (node (lf 3288703019) (lf 106115557171377) (lf 1925227) (lf 3375425)))) (node (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (lf 3288719403) (lf 13624713411) (lf 7315742797)) (node (node (lf 1253401) (lf 3473791) (lf 1253401) (lf 1253401)) (lf 11363464596172608667668) (lf 7315497029) (lf 141303419363565)) (node (node (lf 14966579351) (lf 136351925076026) (lf 14966579351) (lf 14966579351)) (lf 9150449853405433495704) (lf 6510256153) (lf 1153061708313116862)) (node (node (lf 1035927981531652258) (lf 139654889193596) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 69823350956063) (lf 15101321377) (lf 3490077))) (node (node (node (lf 647215) (lf 3539301) (lf 647215) (lf 647215)) (lf 16040452267) (lf 116561655931074) (lf 139104396091597)) (node (node (lf 50031738724379) (lf 139648178307096) (lf 50031738724379) (lf 50031738724379)) (lf 12819292311) (lf 6375989323) (lf 9445818464107210014896)) (node (node (lf 864779649745649816) (lf 123158724870216) (lf 864779649745649816) (lf 864779649745649816)) (lf 103366643761306) (lf 14967070923) (lf 141303956119745)) (node (lf 101716705222793) (lf 106115691372703) (lf 195720318304292) (lf 3195179))) (node (node (node (lf 84672462880915) (lf 3375473) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783085) (lf 5436416069) (lf 69826572574767)) (node (node (lf 1946378261) (lf 102266661453876) (lf 1946378261) (lf 1946378261)) (lf 66524816023605) (lf 1712209) (lf 2039929)) (node (node (lf 29140078370853) (lf 1884262) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810909) (lf 16980385997) (lf 3350935)) (node (lf 102815948431523) (lf 9371806279240076607646) (lf 132506789404873) (lf 3424567))) (node (node (node (lf 810733705035423890) (lf 3473785) (lf 810733705035423890) (lf 810733705035423890)) (lf 3557187603) (lf 58829979623499) (lf 140203907735759)) (node (node (lf 2214846491) (lf 1490998) (lf 2214846491) (lf 2214846491)) (lf 136901614297257) (lf 1080987069898670284) (lf 140754468831420)) (node (node (lf 56628003282983) (lf 138553498501216) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472861) (lf 69825364451359) (lf 3211535)) (node (lf 4094042157) (lf 106115288670369) (lf 13355938164705535475754) (lf 3547567)))) (node (node (node (node (lf 11275534473) (lf 3359067) (lf 11275534473) (lf 11275534473)) (lf 3154468903) (lf 4899512387) (lf 7584194637)) (node (node (lf 84122774184073) (lf 98966247473176) (lf 84122774184073) (lf 84122774184073)) (lf 103366241058964) (lf 15906480331) (lf 132507192074449)) (node (node (lf 53330676293663) (lf 116561118134336) (lf 53330676293663) (lf 53330676293663)) (lf 34638576115755) (lf 8120967241) (lf 141304359002305)) (node (lf 31339370061861) (lf 69823216705583) (lf 1153045214564843680) (lf 3424547))) (node (node (node (lf 1695919) (lf 3457383) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 56629748359235) (lf 1080994218401956012)) (node (node (lf 10404368998033204142098) (lf 105564391079976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558581) (lf 7449862223) (lf 9445818463007429755056)) (node (node (lf 2885984291) (lf 139651399532616) (lf 2885984291) (lf 2885984291)) (lf 68723839311931) (lf 15101288661) (lf 9482770506747171569856)) (node (lf 8560118005452542083208) (lf 105015911309487) (lf 1892455) (lf 3211569))) (node (node (node (lf 46732801122323) (lf 3482023) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607919) (lf 128106595147973) (lf 69826438324303)) (node (node (lf 10478020867438799962132) (lf 1474612) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 35737953443865) (lf 12396644407632502292552) (lf 16712016057)) (node (node (lf 10773132750418941878306) (lf 2064508) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115557187757) (lf 1135030266031145164) (lf 3514795)) (node (lf 129204361715875) (lf 11806208975238779568160) (lf 136905372803273) (lf 3391803))) (node (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 129206375243971) (lf 140203773485231)) (node (node (lf 6375596059) (lf 128655075131446) (lf 6375596059) (lf 6375596059)) (lf 136902151184565) (lf 6107586627) (lf 210015244632126)) (node (node (lf 10846928735012546469922) (lf 136354877866086) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 9298023808194401697964) (lf 123710025195679) (lf 3326223)) (node (lf 11879686315) (lf 9445602264933595545760) (lf 131407546245291) (lf 3293509))))) (node (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (lf 12685025453) (lf 4765294659) (lf 1071986469458493610)) (node (node (lf 100615582834835) (lf 3473789) (lf 100615582834835) (lf 100615582834835)) (lf 33538661834789) (lf 981897982156300482) (lf 9372022478413690945710)) (node (node (lf 10805829783) (lf 105565599039546) (lf 10805829783) (lf 10805829783)) (lf 136902151184553) (lf 46734814781461) (lf 17249067231)) (node (node (lf 127004935774371) (lf 138554169589866) (lf 127004935774371) (lf 127004935774371)) (lf 1564735) (lf 1144037465621381278) (lf 3211543))) (node (node (node (lf 630829) (lf 3375457) (lf 630829) (lf 630829)) (lf 7449600047) (lf 5704884293) (lf 8389500973)) (node (node (lf 101715631349897) (lf 1245208) (lf 101715631349897) (lf 101715631349897)) (lf 11437233557518980268054) (lf 15906480325) (lf 141303419347121)) (node (node (lf 106113677910169) (lf 128655746220096) (lf 106113677910169) (lf 106113677910169)) (lf 11584825526706189451290) (lf 52232909905995) (lf 141304224751841)) (node (lf 10920724719606218129416) (lf 96114251527134608856825886) (lf 7181492323) (lf 3309863))) (node (node (node (lf 3422724115) (lf 3178861) (lf 3422724115) (lf 3422724115)) (lf 62125695672361) (lf 127007486189767) (lf 69826572574827)) (node (node (lf 120407194820755) (lf 126455112319016) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558553) (lf 13893198023) (lf 2089209)) (node (node (lf 11476967587) (lf 128657088397396) (lf 11476967587) (lf 11476967587)) (lf 68723570860061) (lf 16980336853) (lf 3187075)) (node (lf 58827831861283) (lf 140200551833775) (lf 1612349146650951718) (lf 3375413))) (node (node (node (lf 99516071190675) (lf 3506547) (lf 99516071190675) (lf 99516071190675)) (lf 864788446912544936) (lf 1044949476249747652) (lf 132507192090855)) (node (node (lf 10805813397) (lf 136351522422836) (lf 10805813397) (lf 10805813397)) (lf 101717107974313) (lf 132506252353743) (lf 208915598770236)) (node (node (lf 94569275629730) (lf 136354072559706) (lf 94569275629730) (lf 94569275629730)) (lf 139100906021045) (lf 1135030265628426396) (lf 3178765)) (node (lf 1053944579064430763) (lf 141300197744825) (lf 1117024664621465768) (lf 3277119)))) (node (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 5570617411) (lf 7584194667)) (node (node (lf 100065759912082) (lf 3383707) (lf 100065759912082) (lf 100065759912082)) (lf 11363464596172608782356) (lf 5167996997) (lf 13577312605488510795824)) (node (node (lf 12819095707) (lf 126456320278586) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433594024) (lf 14295793812) (lf 17114718399)) (node (node (lf 1035923583082487970) (lf 139654083887216) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 35738356211743) (lf 1585320401457250336) (lf 3195163))) (node (node (node (lf 1679533) (lf 3391845) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 117111747289283) (lf 132507057873069)) (node (node (lf 828750302635278472) (lf 131951596797976) (lf 828750302635278472) (lf 828750302635278472)) (lf 12416639143) (lf 5436465223) (lf 132506789224625)) (node (node (lf 123705863938201) (lf 139650862661696) (lf 123705863938201) (lf 123705863938201)) (lf 104466222637226) (lf 1558297154224209946) (lf 141304224555201)) (node (lf 97318121808009) (lf 106115691405471) (lf 7315677221) (lf 3457321))) (node (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (lf 11216124826914795126824) (lf 1646665) (lf 62129856897103)) (node (node (lf 981871590655615122) (lf 138549740404776) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136281) (lf 16040714439) (lf 2089143)) (node (node (lf 29139809902627) (lf 139652204838996) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311917) (lf 15101239501) (lf 3260675)) (node (lf 96218878664867) (lf 9371810785588751548574) (lf 15503777959) (lf 3522869))) (node (node (node (lf 117108525703317) (lf 3408249) (lf 117108525703317) (lf 117108525703317)) (lf 3691421747) (lf 1044949476249731208) (lf 140203907735783)) (node (node (lf 1286293) (lf 105565330604086) (lf 1286293) (lf 1286293)) (lf 106115288719513) (lf 132506252353737) (lf 17249050861)) (node (node (lf 1368103) (lf 128657893703776) (lf 1368103) (lf 1368103)) (lf 106115557138589) (lf 69825498701903) (lf 3293453)) (node (lf 3020251173) (lf 141300197728441) (lf 61030211084363) (lf 3408193)))) (node (node (node (node (lf 40134926082057) (lf 3391829) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 13624729795) (lf 7315742765)) (node (node (lf 18143619768341) (lf 3506559) (lf 18143619768341) (lf 18143619768341)) (lf 103366442524836) (lf 14027432139) (lf 132507192107217)) (node (node (lf 14966841503) (lf 138550948364346) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 8120868937) (lf 141304359002361)) (node (lf 1384489) (lf 34638576148527) (lf 123710025113761) (lf 3211553))) (node (node (node (lf 148439304618014) (lf 3359079) (lf 148439304618014) (lf 148439304618014)) (lf 12819226791) (lf 116561924366530) (lf 139104396091565)) (node (node (lf 50031738740763) (lf 98967321215016) (lf 50031738740763) (lf 50031738740763)) (lf 12282290327) (lf 7449731147) (lf 8892402629997261095088)) (node (node (lf 1008894837821505688) (lf 126457259802696) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 104466155389082) (lf 14967070875) (lf 141303419248833)) (node (lf 6789194545579406164104) (lf 140200686117047) (lf 195719646969892) (lf 3260715))) (node (node (node (lf 1220629) (lf 3408241) (lf 1220629) (lf 1220629)) (lf 132503030849709) (lf 44535120437257) (lf 69826438324327)) (node (node (lf 4093878299) (lf 105565196386356) (lf 4093878299) (lf 4093878299)) (lf 31339638497305) (lf 62128917192783) (lf 25233924152)) (node (node (lf 3020234789) (lf 1917034) (lf 3020234789) (lf 3020234789)) (lf 95507501207548606221221916) (lf 16980385949) (lf 3416479)) (node (lf 129204227498147) (lf 1581121) (lf 132506789404841) (lf 3473719))) (node (node (node (lf 954848893111279762) (lf 3506553) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959873587) (lf 12175256455500821782594) (lf 140203907735727)) (node (node (lf 4228128799) (lf 119858981978166) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 6107603027) (lf 2089087)) (node (node (lf 56628540153895) (lf 139653010145376) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971885) (lf 12913153249393756454942) (lf 3244303)) (node (lf 7315267629) (lf 141300197630113) (lf 13355938164705535279146) (lf 3178821)))) (node (node (node (node (lf 13423018121) (lf 3391835) (lf 13423018121) (lf 13423018121)) (lf 4228243499) (lf 5167947843) (lf 7584194605)) (node (node (lf 101715631349911) (lf 100065759117336) (lf 101715631349911) (lf 101715631349911)) (lf 846777897163456660) (lf 14027432133) (lf 132507192074417)) (node (node (lf 53330676293661) (lf 1572928) (lf 53330676293661) (lf 53330676293661)) (lf 34638576115739) (lf 6510157849) (lf 141304358904033)) (node (lf 10920724719606218145828) (lf 69823216705567) (lf 843875) (lf 3309861))) (node (node (node (lf 13825851550) (lf 3359083) (lf 13825851550) (lf 13825851550)) (lf 1450033) (lf 56630151028807) (lf 1135037413930401964)) (node (node (lf 102815008792731) (lf 109962437656616) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 14027448523) (lf 811091)) (node (node (lf 2886000675) (lf 1736788) (lf 2886000675) (lf 2886000675)) (lf 33539064504365) (lf 15101288653) (lf 9482770506746634698944)) (node (lf 8560118009301034123400) (lf 105015911309471) (lf 56631493189671) (lf 3244337))) (node (node (node (lf 29139004497941) (lf 3359091) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 128107132035271) (lf 69826438324271)) (node (node (lf 10805813403) (lf 123157382692916) (lf 10805813403) (lf 10805813403)) (lf 66524816023593) (lf 12396716465226540220488) (lf 141303956185273)) (node (node (lf 95119098552483) (lf 2080894) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187741) (lf 1008926177527169180) (lf 3547567)) (node (lf 129205167055019) (lf 11806208975238779502624) (lf 136905372803241) (lf 3440955))) (node (node (node (lf 30238247673875) (lf 3375485) (lf 30238247673875) (lf 30238247673875)) (lf 3959840787) (lf 129207314784459) (lf 9372026984762366017742)) (node (node (lf 4228112407) (lf 131953610063926) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 6107586579) (lf 210015244501054)) (node (node (lf 10847144907794660253730) (lf 138553901154406) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 9298023808194401697948) (lf 140202833862863) (lf 3178773)) (node (lf 11611234469) (lf 9445602264933595480224) (lf 130307900137643) (lf 3342661))))) (node (node (node (node (node (lf 548899) (lf 3162443) (lf 548899) (lf 548899)) (lf 15906250925) (lf 5033730115) (lf 129758144315562)) (node (node (lf 100615985504407) (lf 3506557) (lf 100615985504407) (lf 100615985504407)) (lf 29140480991253) (lf 1053955576194228418) (lf 1974385)) (node (node (lf 12819112095) (lf 116560715481146) (lf 12819112095) (lf 12819112095)) (lf 136902151184537) (lf 5704818709) (lf 17249067199)) (node (node (lf 100617059377319) (lf 139653681234026) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244535) (lf 1144036915530023070) (lf 3227927))) (node (node (node (lf 147339658756124) (lf 3490145) (lf 147339658756124) (lf 147339658756124)) (lf 11879702699) (lf 11953868503918762827842) (lf 110016824881924623630434348)) (node (node (lf 720660063086346376) (lf 119856968712216) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437260579666835849238) (lf 1941709) (lf 132507057660081)) (node (node (lf 123705863954585) (lf 131954281152576) (lf 123705863954585) (lf 123705863954585)) (lf 11584834533905444192282) (lf 52232909905947) (lf 141304224751809)) (node (lf 97318121824421) (lf 96114251522628260181950494) (lf 6913024067) (lf 3375401))) (node (node (node (lf 5570207763) (lf 3195245) (lf 5570207763) (lf 5570207763)) (lf 62126769446957) (lf 126457260597442) (lf 62129856929871)) (node (node (lf 120409073901723) (lf 128654135607336) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023607) (lf 14966972619) (lf 2040039)) (node (node (lf 11476983971) (lf 131955623329876) (lf 11476983971) (lf 11476983971)) (lf 35738221977645) (lf 14698586269) (lf 3195139)) (node (lf 10994520702001000833058) (lf 140200551833759) (lf 16040927463) (lf 3391797))) (node (node (node (lf 117108257235091) (lf 3539315) (lf 117108257235091) (lf 117108257235091)) (lf 1080961229026328744) (lf 936859236700815496) (lf 140203907735787)) (node (node (lf 12684894365) (lf 138550545711156) (lf 12684894365) (lf 12684894365)) (lf 101717107974297) (lf 123709085556937) (lf 25502392380)) (node (node (lf 98967322140834) (lf 138553095848026) (lf 98967322140834) (lf 98967322140834)) (lf 139100906021037) (lf 1826911) (lf 3195149)) (node (lf 1053944579064422562) (lf 106115691323553) (lf 1080992019110232232) (lf 3309887)))) (node (node (node (node (lf 1597603) (lf 3342667) (lf 1597603) (lf 1597603)) (lf 8707709976289488486564) (lf 6644392003) (lf 68727060930667)) (node (node (lf 100066162573463) (lf 3408255) (lf 100066162573463) (lf 100066162573463)) (lf 11363446580124630417428) (lf 7315497035) (lf 1657386792527724592)) (node (node (lf 14966579355) (lf 128655343566906) (lf 14966579355) (lf 14966579355)) (lf 9150449853405433594008) (lf 6510256201) (lf 17114587327)) (node (node (lf 1035927981128999074) (lf 138555109113976) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 69823350956087) (lf 15101321425) (lf 3244315))) (node (node (node (lf 13691617436) (lf 3424613) (lf 13691617436) (lf 13691617436)) (lf 11745452199) (lf 117111747322053) (lf 139104127639757)) (node (node (lf 828750302635262088) (lf 136349643374616) (lf 828750302635262088) (lf 828750302635262088)) (lf 105015642742935) (lf 6376005711) (lf 141303419117745)) (node (node (lf 123708011454621) (lf 116561655005256) (lf 123708011454621) (lf 123708011454621)) (lf 104466222637210) (lf 1558295504352788506) (lf 141303956250849)) (node (lf 128104984289445) (lf 140200686117051) (lf 6644342821) (lf 3522857))) (node (node (node (lf 10403094675) (lf 3309935) (lf 10403094675) (lf 10403094675)) (lf 11216124835161333678124) (lf 40136939708425) (lf 62129856897071)) (node (node (lf 981886983952629915) (lf 139649252048936) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953542185) (lf 16040845519) (lf 1892535)) (node (node (lf 2751766563) (lf 1785946) (lf 2751766563) (lf 2751766563)) (lf 68723839311901) (lf 16980386005) (lf 3293443)) (node (lf 102816082665643) (lf 9371810785588751483038) (lf 1071984270166769830) (lf 3359031))) (node (node (node (lf 117110136316053) (lf 3424633) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 1663051) (lf 132507192058063)) (node (node (lf 1548445) (lf 109963377180726) (lf 1548445) (lf 1548445)) (lf 136902151184567) (lf 1008921229322191048) (lf 17249050813)) (node (node (lf 30239321546787) (lf 131956428636256) (lf 30239321546787) (lf 30239321546787)) (lf 139101174472885) (lf 69825498701855) (lf 3326221)) (node (lf 4094009387) (lf 106115557105825) (lf 61030076801067) (lf 3440961)))) (node (node (node (node (lf 145140366901257) (lf 3424597) (lf 145140366901257) (lf 145140366901257)) (lf 4228259887) (lf 111063963566275) (lf 68726792478797)) (node (node (lf 1677910037) (lf 3539327) (lf 1677910037) (lf 1677910037)) (lf 103366442524820) (lf 13758980293) (lf 132507192107185)) (node (node (lf 8191210140627843104918) (lf 139650460008506) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399019) (lf 5704851481) (lf 141304359002353)) (node (lf 26940786663461) (lf 34638576148511) (lf 141302345490593) (lf 3277089))) (node (node (node (lf 1433759) (lf 3408231) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 116561924391109) (lf 1135039063399416012)) (node (node (lf 50031738707987) (lf 100066832859176) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552431766) (lf 6375989319) (lf 9445818464107209818288)) (node (node (lf 1008911880453079196) (lf 128656283091016) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1548349) (lf 14698504347) (lf 9482770506747171700960)) (node (lf 8560118009301034123428) (lf 140200686117039) (lf 1603340847549022244) (lf 3309867))) (node (node (node (lf 29138736029715) (lf 3441009) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783081) (lf 4899512329) (lf 61030076833871)) (node (node (lf 2214830101) (lf 109963242962996) (lf 2214830101) (lf 2214830101)) (lf 66524279119913) (lf 62128917192781) (lf 17249018089)) (node (node (lf 3557105701) (lf 1966192) (lf 3557105701) (lf 3557105701)) (lf 95509714830349899919622172) (lf 16980287693) (lf 3449251)) (node (lf 129205167038635) (lf 35738356260913) (lf 136904835915977) (lf 3522871))) (node (node (node (lf 954862087519248530) (lf 3539321) (lf 954862087519248530) (lf 954862087519248530)) (lf 3691405347) (lf 12175328513094859710530) (lf 131407411994831)) (node (node (lf 6375612447) (lf 123157516910646) (lf 6375612447) (lf 6375612447)) (lf 106115288703145) (lf 5704933443) (lf 69826438225983)) (node (node (lf 56628540137507) (lf 128658296356966) (lf 56628540137507) (lf 56628540137507)) (lf 139100905971869) (lf 123710025195727) (lf 3260687)) (node (lf 4094009381) (lf 7121298999747529801888) (lf 13355929156955920744490) (lf 3195205)))) (node (node (node (node (lf 13423149193) (lf 3440987) (lf 13423149193) (lf 13423149193)) (lf 7449468971) (lf 5704818755) (lf 68727060930637)) (node (node (lf 101715094462601) (lf 102264782405656) (lf 101715094462601) (lf 101715094462601)) (lf 1499191) (lf 1712333) (lf 141303419363537)) (node (node (lf 53330676293657) (lf 119859653066816) (lf 53330676293657) (lf 53330676293657)) (lf 34638576050203) (lf 8120967193) (lf 141304358904001)) (node (lf 10920688686960707141640) (lf 69823216672815) (lf 876643) (lf 3326245))) (node (node (node (lf 1204243) (lf 3391851) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 1468216364308684866) (lf 1135039063399170220)) (node (node (lf 120407194837147) (lf 116559507521576) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813337) (lf 14027448519) (lf 811059)) (node (node (lf 6644129827) (lf 119860995244116) (lf 6644129827) (lf 6644129827)) (lf 33539064504349) (lf 16980386011) (lf 9482770504547611443392)) (node (lf 8560118009301034107016) (lf 140200551866551) (lf 1612349146651181126) (lf 3309873))) (node (node (node (lf 46732801155093) (lf 3391859) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833321) (lf 128107132035269) (lf 69826438291535)) (node (node (lf 10537361557) (lf 126455917625396) (lf 10537361557) (lf 10537361557)) (lf 66524816023577) (lf 114912858317001) (lf 140754200363192)) (node (node (lf 99517145063587) (lf 126458467762266) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472891) (lf 1135030266031145116) (lf 3383707)) (node (lf 129205167022243) (lf 11806208975238511067168) (lf 132506789159081) (lf 3178813))) (node (node (node (lf 30238650343447) (lf 3391869) (lf 30238650343447) (lf 30238650343447)) (lf 92484965266054652776169490) (lf 120410416439491) (lf 9372026984762366017710)) (node (node (lf 6375596055) (lf 136351656640566) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 1744981) (lf 1720444884026638398)) (node (node (lf 10847144912193109418018) (lf 139653412798566) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 9298023808194401632412) (lf 140202833862815) (lf 3195157)) (node (lf 12684992683) (lf 9445602264933327044768) (lf 131407411765419) (lf 3162439))))) (node (node (node (node (node (lf 141841429446674) (lf 3195211) (lf 141841429446674) (lf 141841429446674)) (lf 12684992677) (lf 5570601027) (lf 130857655943338)) (node (node (lf 100615985488019) (lf 3539325) (lf 100615985488019) (lf 100615985488019)) (lf 33538661720085) (lf 1679437) (lf 1657386792662171728)) (node (node (lf 14966595743) (lf 1523770) (lf 14966595743) (lf 14966595743)) (lf 136901614182553) (lf 1531270608053633044) (lf 141304358756543)) (node (node (lf 127005338443943) (lf 136355548954736) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244511) (lf 1843297) (lf 3277079))) (node (node (node (lf 1417373) (lf 3514795) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 112713432342723) (lf 139104396091627)) (node (node (lf 828750302635278484) (lf 126454038577176) (lf 828750302635278484) (lf 828750302635278484)) (lf 11437260579116744491030) (lf 1695823) (lf 141303419314385)) (node (node (lf 123708011454623) (lf 136352327729216) (lf 123708011454623) (lf 123708011454623)) (lf 105016045559963) (lf 1558297154224275530) (lf 141304224686305)) (node (lf 101716168335525) (lf 106115691405495) (lf 6913024035) (lf 3408169))) (node (node (node (lf 1812127763) (lf 3309933) (lf 1812127763) (lf 1812127763)) (lf 62126769446953) (lf 126457663258823) (lf 62129856929839)) (node (node (lf 120409073868947) (lf 131952670539816) (lf 120409073868947) (lf 120409073868947)) (lf 31339772715033) (lf 16040714443) (lf 2039991)) (node (node (lf 93469629776035) (lf 136353669906516) (lf 93469629776035) (lf 93469629776035)) (lf 35738221977629) (lf 16980336845) (lf 3219847)) (node (lf 10994736874783114616866) (lf 7084410014100092207262) (lf 15638257831) (lf 3424565))) (node (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (lf 1080969475564880044) (lf 1044945627757707400) (lf 132507192090831)) (node (node (lf 1319069) (lf 139650057355316) (lf 1319069) (lf 1319069)) (lf 136901614297269) (lf 132505178579145) (lf 208915598770236)) (node (node (lf 98967590576290) (lf 139652607492186) (lf 98967590576290) (lf 98967590576290)) (lf 139100906021021) (lf 69825498701915) (lf 3244301)) (node (lf 1417261) (lf 141300197744801) (lf 1117020816129196200) (lf 3350935)))) (node (node (node (node (lf 13020446866) (lf 3211601) (lf 13020446866) (lf 13020446866)) (lf 1433647) (lf 13356277955) (lf 8389501035)) (node (node (lf 100066162565266) (lf 3441023) (lf 100066162565266) (lf 100066162565266)) (lf 11363464594523139899412) (lf 5436448837) (lf 132507192107241)) (node (node (lf 12819095703) (lf 131953878499386) (lf 12819095703) (lf 12819095703)) (lf 9150418326558640242840) (lf 8120967253) (lf 140203773386943)) (node (node (lf 1035927981531660455) (lf 139654620758136) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 69823350956079) (lf 17248821471) (lf 3277083))) (node (node (node (lf 385055) (lf 3457381) (lf 385055) (lf 385055)) (lf 12819226795) (lf 112163609419970) (lf 139104127639725)) (node (node (lf 1269787) (lf 138548666662936) (lf 1269787) (lf 1269787)) (lf 12819292327) (lf 7449747535) (lf 9445818464107210014928)) (node (node (lf 123708011454617) (lf 1638472) (lf 123708011454617) (lf 123708011454617)) (lf 855787295844155546) (lf 12765570287405265141786) (lf 141303956250817)) (node (lf 128105521160357) (lf 106115691372719) (lf 195720318304324) (lf 3162411))) (node (node (node (lf 10403111059) (lf 3342703) (lf 10403111059) (lf 10403111059)) (lf 97318524526761) (lf 5436416071) (lf 69826572574799)) (node (node (lf 1286173) (lf 100067638165556) (lf 1286173) (lf 1286173)) (lf 35737953542169) (lf 8781650092566125297862) (lf 139654621610166)) (node (node (lf 3557072931) (lf 1835104) (lf 3557072931) (lf 3557072931)) (lf 68723570810925) (lf 15101239453) (lf 3326211)) (node (lf 129204361732267) (lf 9371810785588483047582) (lf 136905372803303) (lf 3408183))) (node (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 58829040083011) (lf 132507192058031)) (node (node (lf 1302559) (lf 116560447045686) (lf 1302559) (lf 1302559)) (lf 101717107875993) (lf 1080978823360118984) (lf 16980484285)) (node (node (lf 56627600613411) (lf 136354475212896) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472877) (lf 69825364451407) (lf 3162383)) (node (lf 3288703013) (lf 141300197728417) (lf 13355938164705535475786) (lf 3522881)))) (node (node (node (node (lf 110512261243017) (lf 3490133) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 1613893) (lf 8389533805)) (node (node (lf 88520954929301) (lf 92369177608216) (lf 88520954929301) (lf 88520954929301)) (lf 101167217803412) (lf 1679563) (lf 141303419363561)) (node (node (lf 1318945) (lf 109964048269376) (lf 1318945) (lf 1318945)) (lf 34638710399003) (lf 8120868889) (lf 141304359002337)) (node (lf 31338833174565) (lf 69823216705591) (lf 15101206689) (lf 3359011))) (node (node (node (lf 1695903) (lf 3424615) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 1630279) (lf 1135039063399415980)) (node (node (lf 10404224882845128286226) (lf 102265856147496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 7449731143) (lf 9445818464106941382832)) (node (node (lf 2617548835) (lf 138551887888456) (lf 2617548835) (lf 2617548835)) (lf 35738222026805) (lf 122060489179290) (lf 9482770506747171700928)) (node (lf 8560081976655523119240) (lf 140200686117023) (lf 195720318058532) (lf 3178801))) (node (node (node (lf 29139004465171) (lf 3457393) (lf 29139004465171) (lf 29139004465171)) (lf 132503030849705) (lf 114912455614661) (lf 61030076833839)) (node (node (lf 4093878293) (lf 116560312827956) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 62128917192777) (lf 17249018041)) (node (node (lf 3557138469) (lf 2031736) (lf 3557138469) (lf 3557138469)) (lf 106115557187765) (lf 16980287645) (lf 3482023)) (node (lf 102816082649251) (lf 11806208975238779568176) (lf 128108608430249) (lf 3359035))) (node (node (node (lf 954862087519273109) (lf 3187075) (lf 954862087519273109) (lf 954862087519273109)) (lf 3691405331) (lf 129206509478091) (lf 140203773485263)) (node (node (lf 4228112411) (lf 126456051843126) (lf 4228112411) (lf 4228112411)) (lf 106115288703129) (lf 5704933395) (lf 210015244632158)) (node (node (lf 56628540203047) (lf 131956831289446) (lf 56628540203047) (lf 56628540203047)) (lf 7084401006900703232156) (lf 140202833862875) (lf 3293455)) (node (lf 7315365933) (lf 9445602264933595545776) (lf 13355938164155175485482) (lf 3227973)))) (node (node (node (node (lf 368669) (lf 3318163) (lf 368669) (lf 368669)) (lf 4228243495) (lf 5167980613) (lf 68727060930605)) (node (node (lf 101715631349909) (lf 105563317338136) (lf 101715631349909) (lf 101715631349909)) (lf 11437260579666835947558) (lf 15906513101) (lf 141303419347177)) (node (node (lf 10625612834976808796184) (lf 123158187999296) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 11584834534455804051498) (lf 8120770585) (lf 141304358772929)) (node (lf 10920724715757726105608) (lf 69823216672799) (lf 811075) (lf 3211559))) (node (node (node (lf 1543675923) (lf 3441003) (lf 1543675923) (lf 1543675923)) (lf 62126769446959) (lf 113812943986883) (lf 1957999)) (node (node (lf 120409073885339) (lf 1376296) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136309) (lf 14966989007) (lf 679987)) (node (node (lf 87650737709102135901454371) (lf 123159530176596) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860085) (lf 15101288605) (lf 9482761497348356702400)) (node (lf 1400875) (lf 140200551866543) (lf 1612349146651181094) (lf 3162419))) (node (node (node (lf 46732801187861) (lf 3424627) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607917) (lf 114912455598217) (lf 69826438291503)) (node (node (lf 12684861595) (lf 128654940913716) (lf 12684861595) (lf 12684861595)) (lf 66524279021593) (lf 123709085573321) (lf 2072701)) (node (node (lf 99517413499043) (lf 128657491050586) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665325) (lf 1135030266031079580) (lf 3211529)) (node (lf 837765199746654370) (lf 11806208974138999439392) (lf 136904835670185) (lf 3277117))) (node (node (node (lf 1252017190694215698) (lf 3416479) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1482805) (lf 129207314800843) (lf 8855513644349823500462)) (node (node (lf 6375858207) (lf 138550679928886) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 5704933445) (lf 1720444884026638398)) (node (node (lf 96218610196643) (lf 131957099724906) (lf 96218610196643) (lf 96218610196643)) (lf 9298010295745849426076) (lf 140202699612367) (lf 3227925)) (node (lf 15906218155) (lf 9445602263833815416992) (lf 130857723322570) (lf 3211591))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24ec4c9c50f129d 0x234a4cbc957132b 0x233a4ccc2bf058a 0x266e4cc88eb05a2) (w 0x26764a78519125d 0x142a4cfc2d111d5 0xbbc05549a180da 0x269620885fe9347)) (q (w 0x1b4c42d888b10d1 0x1d5444049a78d82 0xca4d5c6e11353 0x21e43b849ad8ee2) (w 0x26be00380330e8a 0x10524d8c17502ee 0x1b8a4d9c43f08fa 0x26de30b89b58692))) (q (q (w 0xcb24dcc3970df1 0x18b401649bb86ae 0x222c3e649bd8c5e 0x1d8a4e0c869137f) (w 0x270e012874110ee 0x120430249c5800e 0x1d063a08006938f 0x16fa4e4c74300b2)) (q (w 0x1d1c3b249cb8c82 0x27363b88765804a 0x181c10584990059 0x151c01649cf8c02) (w 0x1c0ab89c293a3 0x274e3a280069387 0xa7a4eac7010de1 0x1d5c41749d782e6)))) (q (q (q (w 0x21c44edc5af13b3 0x277e1d5832c93bb 0x1f4c4f0c8591071 0x279614f85bf13c7) (w 0x20ac4f3c87f10d5 0x12640ff802c93d3 0x27ae2ce85f68933 0x17ba4f6c88b1075)) (q (w 0x17c24f7c59d0c1e 0x181a4f8c59d0c16 0x21dc3f949f383ba 0x8440e249f5900a) (w 0x1d142cf800693ef 0x13cc36049f98e8e 0x27f61b4802c93f7 0x16ca4ffc59b0b61))) (q (q (w 0x12840164a018842 0x281644588329407 0x5cc14685c10f86 0xa22503c26b0576) (w 0x1eca504c26d067e 0x282e3c787b39096 0x20024f3c9e70f89 0x21bc447480190ce)) (q (w 0x1f5e3ae87d6941b 0x16ca3d0c8670f41 0x1d4c4158a0f8b36 0x21bc42a4a1190d6) (w 0x28144344a1390da 0x285e4458888942b 0x286e37c8a1990d2 0x204a50ec9d90f91))))) (q (q (q (q (w 0x1d6440b481390fe 0x21fc3e2828c8eb3 0xdbc016481790d6 0x1f2e3ad87ca943f) (w 0x1662510c26107fd 0xeb44dd4a2389d6 0x289e43f887c944b 0x19ac3584a2990d6)) (q (w 0x1f0c445885a9457 0x1d5c3d54a2d8d82 0x28be19c86e48f57 0x28c643889e10b7d) (w 0x22243ae88510d11 0x28d61b1832c9467 0x1bea51bc26107f9 0x28e63e1875d1112))) (q (q (w 0xcb251dc61713fd 0x21e43c54a3d86ba 0xcc05c87710f17 0x1bec25c86f88ee3) (w 0x1d5443686d2947f 0x290e43486d29483 0x1be4522c8890eba 0x1e2643b8788948f)) (q (w 0x21b2524ca450df5 0x222c3f44a4b8eaa 0x192437c4a4d8f9a 0x294650686f8949f) (w 0x286e36986491435 0x20aa529c6330059 0x291437b4a5590fe 0x296643f87c494af)))) (q (q (q (w 0xd5240bc8170da5 0x12bc37b47dd8fba 0x297652c87ea94b7 0xea52fc4370b79) (w 0x285c4114a618466 0x19242df48238dee 0x166c2e04a638b36 0x299e2cd85bc94cb)) (q (w 0x26a43e34a698c92 0x294e3188a5294d7 0x20a2536ca6b0dc9 0x21bc3d44a6f942e) (w 0x29c632e86f68f53 0x29923d6c75b0f59 0x290e521875d1066 0x1b82539c26b0519))) (q (q (w 0x1d443bc4a758c2e 0xd5c14947518066 0x288617a8a208ef3 0x296a53bc5090531) (w 0x185c3714a5b895a 0x1dd442587e294f3 0x29ee01983a10fc7 0x20bc37c87571121)) (q (w 0x20be50288288eaf 0x1bea53ec207052d 0x222c4144a7f871a 0x2a0e44086e09503) (w 0x1b84542ca1710f5 0x1d7444486fe950f 0x1b4a544c8290c92 0x2a363a98a8b90d6)))))) (q (q (q (q (q (w 0x1f12547c38d0df1 0x8ac35747c5951a 0x1b40534a8d8d72 0x2a4e43886d29523) (w 0x2a56180812f0155 0x2a5e33884e10d6d 0x216c2f785230d81 0x2742291c75d1076)) (q (w 0x1bc41b7883b8a92 0x2744319883a93a3 0x2a6e25084329533 0x129401685530c75) (w 0xdc61b88a1e953b 0x287e378855714a5 0x1ca450f855506e1 0xdec0138378953f))) (q (q (w 0x104424a843286f3 0x201643b880486f7 0x19843bb881f1099 0x26ac416484d8066) (w 0x1084551c5af1543 0x2a9e1a486e4954b 0x21f4554c60f0dc1 0x2ab64358aab8ea6)) (q (w 0x2abe1c1833507f5 0x9c43a0c7430e81 0x21b64d5886c8e87 0xa223b1c7630049) (w 0x26ae168826d066e 0xa2a558c33707b1 0x183c4da4ab380b6 0x2ade13582a0956b)))) (q (q (q (w 0x274a4e6c9cd0065 0x1d123a3c747083a 0x182c2d7474590f2 0x1f4255cc59d13a7) (w 0xe3455dc29f14a2 0x2afe30786e2957b 0x167430884230b5d 0x2b0e0b985c09583)) (q (w 0x16ba562c3850541 0x194c2df4ac7883e 0x2b2e26b86869593 0x2afc4d4c9a91059) (w 0x2b3632985bc957f 0x1d74567c8290b61 0x1d6c3f74ad19112 0x1bc23f7c3d90eb7))) (q (q (w 0x121429b4ad38e2a 0x2b5e2ce85b095ab 0x21ac3a9882b0b61 0x2b6632186f69057) (w 0x119256dc2470d11 0x5541484add886e 0x2b8619a86e495bf 0x216e3ae885b0d81)) (q (w 0x2b8e2cd81750b7d 0x2b9614685050b65 0x5541448a1d1401 0x2ba6437883695cf) (w 0x21bc3e84aeb911e 0x16fa576c88f0fa3 0x1741464aef82e6 0x2bce30485ae95e3))))) (q (q (q (q (w 0x20dc3aa888f0ded 0x2bd632486f68eab 0x27fa3e6ca810f99 0x105c2854a8182aa) (w 0x2be6033829895ef 0x16f257bc05315ed 0xa2257dc6410b46 0x21f453a4afd82aa)) (q (w 0x29044404aff8ea6 0x1b4a581c6e51603 0x2a1437b4b0590da 0x2c2654286e4960f) (w 0x2224428c88b10a1 0x21ea585c6871113 0x185c4364b0d940a 0x21f43704b0f8da6))) (q (q (w 0x21ec3704b118ea6 0x2a9a3aec8330eba 0x17fa3a9c75310fa 0x1b4a384c5310e12) (w 0xcfc3724b1385a2 0x2b8657083fa962b 0x16ba536ca6d0511 0x2c045534b178c2e)) (q (w 0x2c6e2a189969633 0x2c7628584170b5d 0x2c7e00580c715a9 0x2092590c60d0dc1) (w 0x20e45334825904e 0x1dcc019483990b2 0x2c8e3058ad68ee7 0x1812592c3890df1)))) (q (q (q (w 0x216442b4b278906 0x1bdc506885e90af 0x18fc3004a0d8d82 0x2abe55786f89653) (w 0x2b52595c6170d0d 0x1f5256ac00b009e 0x1f4415047d58fe2 0x29a2596c8810fe3)) (q (w 0x2cb23aec6170eba 0x2cb61358aa70572 0x21bc4164b2f871a 0x2c465888852905b) (w 0x2c5a40ac86f1029 0x18243704b178b36 0x2cce0a489fe9663 0x265a59ac26d0511))) (q (q (w 0x10442424b378a7a 0x287650e82889673 0x1dba4edc9db10c1 0x16744ba476f90ee) (w 0x1b0c4ab4b3b8b36 0x55450e8a80967b 0x10844ed89fa943b 0x9b413588e893b7)) (q (w 0x95c33986b693f7 0x27960b989e4967f 0xa7a42ec85d0d81 0x2d0e1398b41870a) (w 0xce44914b458582 0x18343434b47921a 0xdda5a4c4d70c82 0xb25a5c0290056))))))) (q (q (q (q (q (q (w 0xb25a6c5510aa6 0xa225a7c5570aaa 0xe241eb4b5193ce 0x25b44b98909048e) (w 0x294441b4b539182 0xf2c01a83c894a3 0xa401386388793 0x2d561c488ea8797)) (q (w 0xc825abc9b90df2 0x16fa5acc273072e 0x1ff241bc86f106e 0xac31b47fd90ee) (w 0x37c4e746358c6a 0x214a31bc3330656 0x1a245adc6e3144e 0x2d7e2cd85be96bb))) (q (q (w 0x2d8639984eb0d6d 0x2d72419c8511065 0x134423248518c2e 0x2d960df89f096c7) (w 0x2d9e09380c50229 0x2da608080db0265 0xcaa5b1c43716c5 0x194c37b4b6b83ba)) (q (w 0xcc3f183a296db 0xcaa1d1c64b0c9a 0x5c05547e383f6 0x2dc60a2832a96df) (w 0x265a5b9c14302cd 0x177c36e4b758bbe 0x2de6097899696ef 0x1fd25bdc35d0de1)))) (q (q (q (w 0xcd419547f590f2 0x2dfe0ed832a96fb 0x2e0610a8213053d 0x1fe23fbc8670fed) (w 0x1d1400347f9903e 0x2d6e5ad86868e8b 0x12945c1c0e70059 0x2e161fb83f9040a)) (q (w 0x1ada5c3c35d0de2 0x24fa24fc6b1093e 0x1b8a5c4c92d0a32 0x21f453c4b8b8c1a) (w 0x207c3b5487d90fe 0xd44145476b804a 0x15b437d405b80b6 0xa7a5c7c39f171b))) (q (q (w 0x1b925c8c2230442 0x7fc0f04b9386a2 0x1dbe3b78032972b 0xb25cbc1d50655) (w 0xcb25ccc6290c56 0x36c1fc4b9b821a 0x20f643f883c973b 0x2b23e3c86f0f8d)) (q (w 0x21644204b9f802e 0x216623f84ce9083 0x17fa5d0c01708d1 0x1ae233ac47f0cea) (w 0x1ada5d1c6b10982 0x17fa5d2c4cd097e 0x222437c4ba788fe 0x1cbc2ed86dc9113))))) (q (q (q (q (w 0x2eae23f86049753 0xe025d6c3a70d9d 0x2ebe07685630056 0x2ec608e82cf07b1) (w 0x782133c1f904cd 0x2ce25d9c15d02c2 0x7a44fb4b39892a 0x1de617c877883d3)) (q (w 0x2dca4fbc72516f5 0xc1c5b74b7383f6 0x2ed61838b7696f7 0xe8a54cc7291531) (w 0x1d2400343a38c92 0x1d2e3a580068e93 0x1a3a6c74d000d 0x1da401240078e9e))) (q (q (w 0x1d9e3b380248e9f 0xca012c76d0049 0x1ddc01947698eea 0x3663c880d88067) (w 0x4fa3b6c797027d 0x1efc13e413f8f32 0x9f63e0827c8eeb 0x1b023bbc8610d81)) (q (w 0x218c360479190be 0x1b0643286c08f2f 0x206206cc82701b1 0x222c3b647999116) (w 0x1efe43f87d88edb 0x21723e0c87f1035 0x21bc09f47d990fe 0x1e464378790827f)))) (q (q (q (w 0x1dd23d7c8770f5d 0x21e43be477590ee 0x1ec643c87b08efb 0x2112403c879100d) (w 0x21e413e481990f2 0x1d86433876084fb 0x1e123bfc8670efd 0x219c3a4478590ce)) (q (w 0x1d2e425874a8e93 0x1da23a7c84b0e9d 0x207c40547699096 0x1d3640f874c9017) (w 0x1e72019c81f0065 0x1f9c003479d8fce 0x963f38024800f 0x28f2133c22504cd))) (q (q (w 0x54c4ff47e7874e 0x47416c83de9037 0x17fc0ff8606903f 0x10562408414904f) (w 0x211613682cd15f9 0xa5c14a820702c5 0xb242ec0671097 0x217e2988545104e)) (q (w 0x18f2430c1551411 0x1b8a431c5ff104e 0x185c430886594d6 0x2442e4867867e) (w 0x21be28e88a290bb 0x217a43bc1f90c01 0x3ac285485f8a82 0x21be437894e90f3)))))) (q (q (q (q (q (w 0x2324488886711c5 0xb64160889a90ff 0x22d416188969117 0x444047488b9116) (w 0x28f643789569413 0x2225dbc42908c9 0x1a7c2ff40898222 0xd42c14bb98d2e)) (q (w 0x2ef626686811777 0x25fa5dfc3970df5 0x16ba5e0c6170c1e 0x29fc4744bc38b3a) (w 0x183c2d74bc59206 0x26125e4cb3b178f 0x19042f74bcb9786 0x23ec56c88f8979b))) (q (q (w 0x183c4c24bcf977e 0x2efc5aa4bcb9796 0xe5c4754b558df6 0x2d545e24bd18712) (w 0x2b262d18ac8978b 0x2325e9c11d0b15 0x209c0ef4bd58222 0x131601c84c50c0e)) (q (w 0x18025ebcb990bfd 0x263a5ecc1dd1732 0x2f6e47e8911177e 0x68a5eec1070265) (w 0x22ea5efc2df0026 0x23e25f0c8c10a32 0xb2444b4be38c1e 0xb7c44d4be58596)))) (q (q (q (w 0xa525f2cbe5116a 0x27325f3c06f06d6 0x18da5f4c4d509a6 0xce41eb4beb83ba) (w 0x13242344bed870a 0x73c3014bef897e 0x2fce139829e97e3 0x256c4a785671299)) (q (w 0x211619b884497eb 0x2fde45982bf1169 0x2fdc16482d5119d 0x234a5fcc6d317ef) (w 0x22ca5fdc8b905aa 0x2fee5fd82db05a2 0x21125fec5a1135d 0x2ff251cc3891472))) (q (q (w 0x166c4a84bfd8b3e 0x2022600c7d917ff 0x1c40148098e92 0x30163ec888c9807) (w 0x23c42cd8c07977e 0x256c36286c712a2 0x2534279826d17ea 0x302e3c287729813)) (q (w 0x241c46c8c091275 0x2542604c9970d86 0x9b43ec4c0d8d8a 0x26f41b886f0981f) (w 0x304e2ab85551823 0x23da60ac77f0ecd 0x1b1c4794c178d8a 0x306e36388f09833))))) (q (q (q (q (w 0x2540304c1d977e 0x5b419e87410ef6 0xa7c1508b35051a 0x1b1c47883970576) (w 0x1f443c884fb09f2 0x167460e888f0f8e 0x9b448d8c1312a6 0x253446c8a3902aa)) (q (w 0x2fd44ad8959117e 0xb54369409589fa 0xe6c1cc89cc983b 0x26b43088764983f) (w 0xe642ce86590b62 0x254c19e833b0736 0x304c14486fb0dee 0x246c52a8a59142e))) (q (q (w 0x28e4136886b10d2 0x236416a8c1d02aa 0x2fd44ab895b117e 0xc4c604809512b2) (w 0x302644686f6812b 0x28362d186531419 0x1e32610c3970541 0x1dfe05c80610efe)) (q (w 0xf5a611c3050db9 0x2fca612c247059a 0xe5c15d817315da 0x1d6c44a4c27977e) (w 0x30ae0b98ac89853 0xcec616c1510511 0x30c612383d6985f 0x30ce4648c25130d)))) (q (q (q (w 0x30d60b8816f135d 0x16a461bc4f90fb1 0x16cc57b828c9873 0x21ac61dca5514b2) (w 0x55461d4c3d8da6 0x310612681a2987f 0x2122621cbfb0da5 0x26f2424c625004a)) (q (w 0x1d92622c6f10aae 0x311e2d989ad0922 0x29261c482db1491 0x1d02624c4fb0e91) (w 0x11d2625c4f509ee 0x47c2c584890952 0x1d140038793101a 0x103451c859d0b42))) (q (q (w 0x149c05880b50166 0x1f0441285110a52 0x223c44688930f22 0x1aec28185b28167) (w 0x30ba244c28d081b 0x30be16a880d84da 0x26e2626c50f131d 0x26f43784c4f8c86)) (q (w 0x151c2a48c1098a3 0x1dfe020877e9823 0x24ea3b8c21d0ee1 0x150c4a54c538a86) (w 0x1b14613897a98ab 0x23fa62bc6c711fe 0x314c4ac4c598d8e 0x5542db4c53812a)))))))) (q (q (q (q (q (q (q (w 0x5543e28b3498b7 0x317608f858a8f8b 0x166c540865f188d 0x18442f84c4782aa) (w 0x1a1a630c59d18bf 0x2e2631c61909aa 0x1ec40e383230082 0x3441904c658f16)) (q (w 0x41c1fd4c678516 0x31ae02f828a98d3 0xf62636c26d067a 0x1802637c3370232) (w 0x29741454c7183a6 0x1e4252ec05d1762 0x16c2639c4f50b52 0x26f4491859d02aa))) (q (q (w 0x16da63ac6090a92 0x55445f45058a0a 0x9b4282828c98ef 0xcd43788609105a) (w 0x141644787c7166a 0x226a63cc6c716ad 0xfdc288830505da 0x31ee377883b040a)) (q (w 0x274263ec59d12a5 0x26e41c18c7918f6 0x141663b85050df2 0x31de49186431249) (w 0x282e05c8a0b038d 0x285c63cc6c71789 0x1bc419a8b350f86 0xcdc63a4c7b8626)))) (q (q (q (w 0x31d641687c7166a 0x31de52989bd18ed 0x223c37d83890a92 0x22fc0aa8c7b18ea) (w 0x13b425d853698f7 0x31fe35886b50bb2 0x32061eb824712a9 0x249432186011245)) (q (w 0x2bc63f863f1902 0x7f43eb87eb0642 0xddc3e18a590406 0xcd45a58549166a) (w 0xc4c31f826d0de2 0xcdc5298c8098ff 0x31d43f6854918ee 0x31ec2b286f518fe))) (q (q (w 0x31d645f850502aa 0x26f44aa864312a5 0x27442a48a9918ef 0x23aa282c50518ea) (w 0x1b1c47c4c758d8e 0x15242d8859d137a 0x8141fb4c7b8c12 0x1be41c186ef1076)) (q (w 0x55463d8829142e 0x31ee15d82b713a2 0x31ec54c8c7713a1 0xaec1668c750a92) (w 0x71a282c8bf0a0a 0x1e3c3a487b318e6 0x302c03f47b38f1a 0x66a639c2a11722))))) (q (q (q (q (w 0x265a63ac2170442 0x2b3a282c50509fa 0x16745164acf90b6 0xe144804c77851a) (w 0xcdc52e4c7b9256 0x254282895a94bb 0x1e9c0cd409598a6 0x13d427b87448a0b)) (q (w 0x25604a895898a7 0x15ce3a888210ae5 0x27e204ac095129d 0x9e43a348218b42) (w 0x9e6410885b0b66 0x218204ac09511b1 0x2c5444087478f8e 0x27e63638bd090c3))) (q (q (w 0x23d263fc59b15cd 0x16405c4c818d8e 0x9b4636828b1907 0x321e02f828e990b) (w 0x17b40e34c8982aa 0x323615d8c1a9917 0x2c52647c2d50f89 0x324e4468c91944e)) (q (w 0x2e464ac059051d 0x17b40e3801f02a2 0x1f5c190831f027a 0x220443d87c70f22) (w 0xaec640415184da 0x324e64986fa9903 0xc8a620c0151881 0x11402087910bda)))) (q (q (q (w 0x26b43c08c6500c2 0x1b1c4774c978ed2 0x326e23d84ec9933 0x11bc30a85a90bdd) (w 0x26b43a4876518ca 0xcfc2b586f50ee6 0x11be1cc839b04da 0x25e230ac6c7182d)) (q (w 0x97c35c4c178d9a 0x1e040008060993b 0xa3a3c0c769192e 0xb544ab4c9782aa) (w 0x328660a8060993f 0xc7c37c80550ee1 0x1f5c50b828b0642 0x2c54440887b0f8e))) (q (q (w 0x15ac2b6826d067e 0x2e4c535805a8ee3 0x1f1c3eb8c6680b7 0xcfc5c9888110f6) (w 0x306c4ab4c6784da 0x22fc43082bb05aa 0xcfc3e24095812a 0x329654286fa9947)) (q (w 0x2b2653c5671925 0x4741ec4ca981ce 0x124c2764cab8672 0x12cc5fe8790995b) (w 0x14a429380b50636 0x2d6440887b0f32 0xd045fec6230dc5 0x25604a88d8995f)))))) (q (q (q (q (q (w 0x3082655c3891955 0x188c40d4c2184e6 0xe6c1cc89ac9963 0x192436689409967) (w 0x9b452e4cb5928a 0x9b419e8ab294bb 0x32de0a5828c9567 0x305a65cc7b1038d)) (q (w 0x249c39489870c92 0x23d43668968982f 0x247c394896d0c92 0x2efc37d86f70712) (w 0x2554394891a9977 0x32fe2a18bf4997b 0x2fca65ec3891979 0x27060b986d31382))) (q (q (w 0x32fe4cb8cbf12b1 0x311e2b5856d188d 0x2ec419087bf0fd5 0x1c2660c26d066e) (w 0x3172661c0dd009a 0x11b42ff4be997d2 0x33c05889bd0a56 0x1e544a9894d17d2)) (q (w 0xe241cc839b0ed2 0x193c56c863f0df6 0x1f044128c2f0dee 0x1b4c435887314b2) (w 0x150c28e8cbd05aa 0x32fc37d8997012a 0x2fa60aa819e8f2b 0x1e564ac8795117d)))) (q (q (q (w 0x1e544c68c1717b5 0x32fc37d86f70712 0x14a23cac0950626 0x32ec04a4bdb8162) (w 0x2fd42a18970982f 0x265c3ca8971182e 0x223c5258c1c8f2b 0x2ec23cac8bf0f2a)) (q (w 0x305e1c48bb1866e 0x1e56651879512ad 0x22fa617ca291629 0xb5445f47958f2a) (w 0x1e564ab879518bb 0x328e2078459085d 0x256262cc39718b1 0x15405c4cbb8a86))) (q (q (w 0x1f1c3c78ab30516 0x330432887ed0ed2 0x24744b08337182e 0x1be451f85670ada) (w 0x1c944fc826d0df6 0x246a559c2d30e42 0x2acc44a875b182e 0x2ace04a87950e4a)) (q (w 0x31e260bc3890df5 0x1c94189891d0ace 0x1bea63cc0950f2a 0x31e663c838917ea) (w 0x1ebc3a08c39038d 0x1040a580610ef6 0xc7c406811b047a 0xf5c1458b350642))))) (q (q (q (q (w 0xe2419b82cd07b2 0x1efc1368961124a 0x32f62cd87908ef7 0x309265fc7251235) (w 0x32fc612c389066e 0x22543e3875b0ef6 0x2acc63c888f111a 0x1e5404a87250e42)) (q (w 0x159c62b477b89fa 0x1e5465d877b12ca 0x2ace4fc86fa8ef7 0x104068814b1415) (w 0xa2c59a8321063e 0x1fac3e387bf101a 0xf5c32886430fda 0xcdc16682470df2))) (q (q (w 0x2acc2b6891b0712 0x31e6290826d12aa 0x1040a587b31909 0xc8418f880d047a) (w 0x31bc1eb828b166a 0x24941c48337059a 0x8f63e3826d128a 0x1d6c11e8c251235)) (q (w 0x223c44688950f7e 0x28e211ec52118f2 0x1ece4b089250ace 0x13cc05985671565) (w 0x9b448c891d0ace 0x190c63289ac8167 0x52c07c85670ca2 0x1bec37c8a3f01a2)))) (q (q (q (w 0xa2c59a880d0642 0x1fa43e387bf142e 0x91c1eb87ed0fd6 0x2cc1c48337059a) (w 0x1c94390823d0f66 0x2543bd895904da 0x2972059c8bf0f2a 0x1b1c47d423d859e)) (q (w 0x1ece19f8a788ef7 0x223252ec3970ef5 0x2a044a84a7995fe 0x220441686170d8a) (w 0x2543978955162a 0x324a559c7950166 0xb4c4304c2593f2 0x16c2b3877098cb))) (q (q (w 0x246a02dc26d05a6 0x1dfc1904771859a 0x21ec3e387d70516 0x1dc46338b151102) (w 0x159c2b689f900b6 0x9b427e8ab3184a 0x16e059833f0f2a 0x1bdc1cb8cb511dd)) (q (w 0x47c257858a8ee3 0x1e4441087931966 0x55414780590a02 0xcfc3e383890736) (w 0x1dc464486f704da 0x9b419f88810f8e 0x2214412887b142e 0xa2a08fcc65162a))))))) (q (q (q (q (q (q (w 0x14043c844af94d6 0x220c420846f027a 0x16405c83231102 0x15ac659878b0ace) (w 0x1f5c19f839b00be 0x11be1368b1510f6 0x187c12185890d15 0x215c37a8c9708de)) (q (w 0x2c5444087c71106 0xe5c3bd826d067e 0xe5c397811f1932 0x52c643411f93f2) (w 0x54427b8c530172 0x1da44d687b50f1e 0xc8444087c70066 0x21ec3eb831f043a))) (q (q (w 0x21ec50b86f904da 0x15b42b5893b162a 0x47c653833f1926 0x2cc3ca809500b6) (w 0x2ce43e888c80b7 0x32e202dc05b117d 0x3e410e89ad0c86 0x2e651f86f90296)) (q (w 0x2cd4190831f0df6 0x1f1c3df8a17101a 0x2d4c3f687eb0fd2 0x25b41c48337059a) (w 0xc4c3928721123e 0x208208fc8c104da 0x1bea0a8c155192a 0x1f1c14540b38166)))) (q (q (q (w 0x25b4640886688df 0x1e5408f89711182 0x2112280c05b012a 0x1a2e58a88810f8e) (w 0x25c4280872f123e 0x1e5402d88c1023e 0xfc03f405b812a 0x25619b87c4807f)) (q (w 0x1a1a08fc5a90e91 0x256a280c4d50922 0xcfc64745a980b6 0x16a62d488d88ed3) (w 0x1dc62088495085d 0x169e2d3816f0b7d 0x6823bfc17317e5 0x1b8a0d0c2170442))) (q (q (w 0x1b92110c3410c3e 0xb6465543418686 0x187e5138a2e85b3 0x1e4e1c486fb111a) (w 0x1e5649383371865 0x249243ec72b12b1 0x2564c382d5012a 0x2462442c8451239)) (q (w 0xcdc618491d908a 0xc8405c831e94d7 0x1efc50b880d166a 0x1fb43f587e90f8e) (w 0x1fa61c4891a8173 0x1fb63698845124d 0x246a3cac6d30f29 0x21d43ad8ab394d6))))) (q (q (q (q (w 0x25604a87e90fda 0x1fb616a82cd124d 0x296443a87eb0f29 0x1fa43f680950f96) (w 0x1e562d4887d012b 0xe245358c290df5 0x1fa63f48ab290fb 0x316a559c36f1699)) (q (w 0x1d8a5a9c4230c32 0x2034636828d1392 0x168c3ec49c984da 0x67c109824c984b) (w 0x1ee400a8c298346 0x190c37c4c318ebe 0x314459189429867 0x1f1419a854d0aa6))) (q (q (w 0x1b4c4358a5502aa 0x2acc6284c6785aa 0x167c2d089c898f3 0x2d4c146840d0fb2) (w 0x29542d48c6702aa 0x1b4c4358a5904da 0x2b3a4e4c95905aa 0x31e44c0859d0c16)) (q (w 0x258c2a6894709e6 0x26342a981550a7a 0x9b42d489551392 0xfe204ac0950f2a) (w 0x2ae23cac12f05d6 0x194437c49c98842 0x27643bb4acf8732 0x1d9402c8b531042)))) (q (q (q (w 0x9b44068c6d051a 0x2e45354c6782aa 0x2ae45378ad88173 0x31e62a98c7894d7) (w 0x25d204ac095117d 0x320637b8ad90c92 0x182c4ba8c2711f1 0x2cec447882d0b62)) (q (w 0x1b1c0aa8c791902 0x2c8a613c7310d8a 0x309c62b4b2382aa 0x309e04a85a912aa) (w 0x21f251cca391249 0x154c628487d859a 0x2cd4491833518af 0xaec41687c71646))) (q (q (w 0x1b1c5e288eb111e 0x21f4391831302aa 0x21f44944a399472 0x16a46138a391312) (w 0x14f4479487d812a 0x2c8c291882891e7 0x23e4321859d0c16 0x254a291c8f318f2)) (q (w 0x190c479c73118f2 0x1cc436385231372 0x2c8c479452384da 0x2554291888f105a) (w 0x4f465c452392b2 0x90442d89ad0bda 0x1be41eb8525043a 0x285c3f5831f0642)))))) (q (q (q (q (q (w 0x21143e18a590fae 0x14f44b0856f0ae2 0xb3419b838904da 0x1fc4475421d924a) (w 0x1fc56786c7111e 0x26b4659805d00b2 0x554633828d0f06 0x2474279884504da)) (q (w 0x22142b785710a9a 0x29643f587e88bdb 0x87429e8c8d0bda 0xcdc16680b8843b) (w 0x8744c489290712 0x9b42d4887d0a46 0x261a04ac8bf012a 0x30bc36940b98ed2))) (q (q (w 0x21ec3cc8526843b 0xc4c10e887e8a47 0x2e604a80b9193e 0x1d1c10ec2bb0ef5) (w 0x17b652e86fb111e 0x109434684530339 0x5f43c080230486 0x1fd441087a100ae)) (q (w 0xa3c3d489ad0ee6 0x168462d87c704da 0x20b40aa85b10b3e 0x1f5c4418857016a) (w 0x5542d886bb10f6 0xcfc30b8881105a 0xb4c1cc83970736 0x1bdc327864910ce)))) (q (q (q (w 0x16c205ac87b142e 0x26b40aa861702a2 0x1f1c41683990736 0x193c136833f1102) (w 0x2d443d8a170dee 0x17b405985ed0f66 0x87443040b3867e 0x1d9402b8820816b)) (q (w 0x1a1c52d848f1966 0x285c2d88c5b051e 0x90c41687c710ae 0x2d74440888310f6) (w 0x9b40aa86170dc6 0x2d405986f5067e 0x3e402089ae80af 0xc7c190813d0b3e))) (q (q (w 0x1f1c3eb85b1051e 0x1b8c440887b105a 0x2b3c51f81550c2e 0xcfc1368c91111a) (w 0x2e405980b500ae 0x7ac0e34057812a 0x279c14540958272 0x25604a831e8167)) (q (w 0x259205ac057117d 0x66a05cc54d0a72 0x24ea09ec17d049a 0x12cc29541518172) (w 0x223c37b881d062e 0x1984238852a833b 0x1d140a5876d186a 0x14a435d84fb09f2))))) (q (q (q (q (w 0x32cc60f8751109e 0x9b44348151033a 0xcf41cc839b0d0a 0x207418a83170676) (w 0xb54369888f0dee 0x1ad20a5c2d51482 0x1ccc3ca415184be 0x67647f8929115e)) (q (w 0x2d42d4814b0f89 0x12442d9414b85aa 0x32cc60f88210b62 0x67402a80b90ade) (w 0x295452c828d0a9a 0xcec0aa86d310d6 0xe0c1368335067a 0x1f1416a8389072e))) (q (q (w 0x318460f405585aa 0x31e449e89430ade 0xe2448c86f51532 0x1b4c435883d0e4e) (w 0xb5419e833b062a 0x52c02a87c51292 0x15605a85a905aa 0x26344a38a9f124d)) (q (w 0x1561c480b500aa 0x4f205cc4f30a51 0x1e7c3dc85a10b36 0x16420682790fb2) (w 0x295452c87ab051a 0x1b4c435887110d2 0xcec16a826d02aa 0xe241cc83970d0a)))) (q (q (q (w 0xdfa09ec2d50f8a 0xbac1fe820301da 0x55463b414b825e 0x31e44b1898109e6) (w 0x22b402e82d31532 0x2acc47e87270f2a 0x15409e898d124e 0xe0c05a826d0b52)) (q (w 0x1bda02ac389072e 0xc74296413d8ade 0x31b43b2847118be 0x20fc6598c8d101a) (w 0x1e442b787c3103a 0x168c3298a0d10b6 0x31e460c88f909e6 0x9b436388f71532))) (q (q (w 0x27e439686c5072e 0x326454f89f8833b 0x15462c819d072e 0x255a02ac0b50b52) (w 0x4bc456419d8a3e 0x7ae15b82d507f2 0x87647e87951159 0x872121cc6500a9)) (q (w 0xe0c12181eb0f8a 0x1ccc02a833f072e 0x249a0f5c0b50b52 0xe240f587ed0f8a) (w 0x22b20f5c055067e 0x15bc538421d991e 0x90c0a5821c84f3 0xe5c1c18c8f11fa))))))))) (q (q (q (q (q (q (q (q (w 0x7ac1bc8733067e 0x16a418980550dbe 0x168c4e54055816a 0x7ae00b84668297) (w 0xa8a10ecbe713f9 0x26b2121c2a1043e 0x1a22147c4b501fe 0x87c10a8a631066)) (q (w 0x2c4218bc6490c2e 0x113c343431d8c2e 0xc763248617063a 0x2a8c25a84030879) (w 0x166c30b87511006 0xc7437c831701fe 0x192453c86f7096a 0x9bc3ec43178eba))) (q (q (w 0xd3c5fe431d8b42 0xde60a789c28677 0x28f21bfc48b0849 0xa221ccc2e705ca) (w 0x113e2d8840d8d7a 0x1dba229c82d0f8e 0x90e15082430716 0x2b6c1c5ca5510a5)) (q (w 0x167432185af08e3 0xb340aa8452891f 0x8bc5ca452b8692 0x7122f6c32d0662) (w 0x1b4a10cc2190276 0xe8a330c6871426 0x16fc151829f01f6 0x20a41a48a05137e)))) (q (q (q (w 0x166c5408a1d02e6 0x7f419943a384d6 0x7fc1984747865a 0x1d763ec87ce8ea3) (w 0x1db6440882d0b5d 0x11a23bdc40f0891 0xdd4501478189d6 0x1e56378878386e6)) (q (w 0x1e7e1b983750059 0x18ea3d0c5d908d5 0xa523e2c029004e 0x1fa617f87d780da) (w 0x1ba23f6c15715ad 0x4d23f8c6230696 0x216c43d4803820e 0x108c20e89c4901b))) (q (q (w 0x2a408181349067 0x2194145484f815a 0x167c2d0874090c3 0x20ae41586d290cb) (w 0xe3414f487d82aa 0xe745c886f890ff 0x6141d782b4910b 0x24761cd8b8c91e7)) (q (w 0x1b4a1c3c38718dd 0x24f60b982c91462 0xd4e3a787df06a5 0x1f7a4b0c40508e5) (w 0xcb24b1c3550e9e 0x1bec2948383015e 0x1f415049658ace 0x10405b407d873e))))) (q (q (q (q (w 0x270e31086e0816f 0xe7c15080fd0df5 0x196632c876e873f 0x272e39785d90db9) (w 0x279e37d8a3f0ae5 0x2ac24fcc103011d 0x31aa501c2b9070a 0x7841984a0d868e)) (q (w 0x6541a483d69427 0x76c1df83329463 0x290611b83ce9473 0x16f252ec0790149) (w 0x7bc1eb4a79896a 0x30b2558c3450512 0xd8c14c4ad7868a 0x9dc27b87d89623))) (q (q (w 0x2e3613887d896bb 0x1bea3f5ca270fd5 0x2732079c0f301ea 0x10dc52140f58722) (w 0x10642cf85b297fb 0x306632986f88833 0x1b92613c5710df5 0x9b450e4c2d869a)) (q (w 0x55c1484c2f866e 0x9bc1464c59868a 0x5344e24c65829e 0x31e24e2c153029b) (w 0x31d42df4c678e56 0x7cc3b24c6b82e2 0x31b661a89ad0336 0x5364ff881b0299)))) (q (q (q (w 0x27140a68c6b18d9 0x10741bc414d8b36 0x3ac14a43798846 0xa6417e816298db) (w 0x31de0758c6f852a 0xafc1358b510da5 0x31e607080ca96a3 0xfea642c0e70265)) (q (w 0x18cc3784c8781c6 0x18e410482929913 0xa6231cc6f1094a 0x96c0d94c8d83f6) (w 0x32560fd81de9927 0xe8a24ac4950905 0x1dfc48343a38576 0xae414f477f92a2))) (q (q (w 0x27a455c4c9784d6 0x16ac2064c998da6 0x2d7413a8748881b 0x1ca413086b88b57) (w 0x2b1e3108ac6993f 0x294c653c3650de1 0x3122659c553169a 0x3b40164c4989f2)) (q (w 0xbfc00c4cb5894a 0x7f40164cb985fa 0x32ee196833301da 0x1b9430e83430ec5) (w 0x82c0164cbf8dc2 0xd7c1b0802c9983 0x3302662c29306c3 0x330614b829301d2)))))) (q (q (q (q (q (w 0x1ca663c1dd0c09 0x10c607584310016 0x23a448a8c2b1219 0x332e30585ee9993) (w 0x1ac2666c3630655 0xb8414a4ccf84c2 0x11a43bd846a99a3 0x16cc35e828c99a7)) (q (w 0x2ac025808e99ab 0x9bc65b4cd7815a 0x336615d8a1c996f 0x1084343838b0b5d) (w 0x289c5904cdb89ae 0x337e3f583d899bb 0x33863078aa11791 0x1bda671c6171545))) (q (q (w 0x16c22f5c5270bd6 0x31c1984ce58c1e 0x7ce0f983d699cf 0x1a1a674c6431649) (w 0x1b8a256c4ad0972 0x197c37c4ceb8672 0x1be2677c38f19db 0x2202678c651073a)) (q (w 0x2972295c9b50a56 0x9ac1454a5d80a6 0x33d60c881b299e7 0x291e1c682c5148d) (w 0x20da67bc56714fd 0x222456d483782e6 0x29442df48898c86 0x29461c6859b02e6)))) (q (q (q (w 0x1b4a67cc61b0ec5 0xe4437d4cfb85b6 0x1e843bd846899fb 0x340658486f899ff) (w 0x1c2681c6c707a1 0x1fe43de4d058016 0x1be410f8b5e8ff3 0x4dc2d84d078cbe)) (q (w 0x9ac15141378b42 0x342e3618a3c9a13 0x2e7a1d1c6170745 0x2a4a686c2fb00da) (w 0x7743004d0f93b2 0x5241b182929a23 0x34560a181629a27 0x308a552c59b1549))) (q (q (w 0x7c40cd4d178e5e 0xe3464b4d1983ea 0x346e19f86e2992f 0x347603682fb052d) (w 0x14268fc39717e5 0x12f42354d2180ca 0x50c64a44bd88ce 0x348e361895a992b)) (q (w 0x23ca1bfc40506fd 0x168c56648f385d2 0x131626684c4959b 0x30ba56bc2cd15ad) (w 0x16746654c2f859a 0x21f616a887c9997 0x2d202dc6f300b5 0x1bcc02b40b584fe))))) (q (q (q (q (w 0x1560c9805480af 0x15722d5c6bd0b55 0x19f22acc5590052 0xb22aec67b0072) (w 0x184c3f6467b81ba 0x1fb62f48bc88cfb 0x2d202dc27f00b5 0x182c24740b58de6)) (q (w 0x15e0c98056891f 0xea02ac27f00a9 0x5c0dd4bc9846a 0x349e00b81bc9a4b) (w 0x119c234849b0865 0x12842b14d298892 0x34ae1bd853701c2 0x124e25d849309e1))) (q (q (w 0x322696c59b0b5d 0x185c4874d2f809e 0x34ce01385629a63 0x34d629b80e10191) (w 0x22da69bc10f078d 0x20343704d3982aa 0x34ee15c8ac4901b 0x233a69ec4970909)) (q (w 0x118a69fc8d104e6 0x103c54d4d418bb2 0xc0c00c87a108d2 0x176427589cb060a) (w 0x2f1e2ce8bc69a87 0x149c11184b31099 0x285c3cc86fb0dee 0x35163298a508447)))) (q (q (q (w 0x351e6758a85182d 0x2aa26a4c4c914c1 0x223437f4b07960e 0x60c0dc4d4b8fb2) (w 0x353e1f086dc9a9b 0x164c0968b990d69 0x354e0fc82629aa3 0xc5c4704d558d62)) (q (w 0x1b845428a7e9aaf 0x356e2d488d09ab3 0x32b26aec081001d 0x6c400c4cad8976) (w 0x226267fccff0363 0x97c1ff4d5f8a2e 0x358e00b84649ac3 0x2da6b2c5dd0d71))) (q (q (w 0x2de296852701f2 0x166207cc61f10d5 0x9141eb461f825e 0x1ccc66742458696) (w 0x333e00b8cd68697 0x237a6b3c5dd1a49 0x2fc1984d698ca6 0x34be0848d2e9ad7)) (q (w 0x35b626184130905 0x30425d4c3031751 0x1e7c6284d6f8e4a 0x77a6b8c5470a92) (w 0x1c2c2ff4d73845e 0x152c2a7802c9aeb 0x35c3b787dc9aef 0x12dc07d81f107aa))))))) (q (q (q (q (q (q (w 0x31ac0cd8289051a 0x2d7c2e0829f0546 0x28144df87ad0f96 0x5542d988291062) (w 0xf5615d81730b36 0x34ba3d6c1131735 0x26f430047dd81c2 0x1a417b82949737)) (q (w 0x82c104829a9af3 0x35f6076837c9af7 0xa5c10e8d7f840e 0x3e4369421d8fae) (w 0x166424e84ee9b03 0x360e1628d8089df 0x36164c5838d1249 0x361e2bf85810075))) (q (q (w 0x1bc46c4c2090531 0x16746724d8b8f3e 0x3636036821c99cb 0xb444d34d8f85ca) (w 0x15040164d9184da 0xa226cac5451b27 0x365e0ab89ff03ee 0x5c097830119ad)) (q (w 0x264c28b892f1146 0x13dc4d84d998a26 0x42c63c49b189ea 0xd4a63cc3310656) (w 0x19a401d4d9b83ee 0xa5c5fb4d9d8cce 0x7dc0f94d9f856e 0x1be451f884c83e7)))) (q (q (q (w 0x368e16d891a9b43 0x1c9c6594da5917e 0x369e1b28b4e9967 0x36ae38a8da9943e) (w 0x36b61b383650059 0x36be1ad83590059 0x36c6198810b0195 0xea6d9c5a3134d)) (q (w 0x2c4c46c41d983b2 0x25446d989529b6b 0x36de3b78cbe9b67 0x88437d8a3f0ae2) (w 0x285c567886b144e 0x8846db4db990d2 0x193c09e439b8736 0x285c5678db90736))) (q (q (w 0xe6e4358869144e 0x28b6422859b1459 0xa4a567c6310f3d 0x182c4a94db782ba) (w 0x255432489509b73 0x36f62a78b989b77 0x2b226dfc7251825 0x18e23aac6530eaa)) (q (w 0x7f40f1463986da 0x37062aa879e83c7 0x287c5678dc38de2 0xb7416588ea943f) (w 0x227c162889a959f 0xb8c6604acf959e 0x37161b28b969983 0x27f26e3c881154d))))) (q (q (q (q (w 0x1a7c10649fd86d6 0x18d410646a98d52 0x372e03482949b93 0x2e0a32cc65b0cb1) (w 0xc0c1fb83f904b6 0xb4070832c8cb7 0xcaa5c1c4a5040a 0x39c0168dcd83fe)) (q (w 0x12943928b8307f6 0x208e411858a9707 0x137c267837b08c9 0x374610082649b9f) (w 0x374e335871d0e21 0x1adc357820504c5 0x375e11486b49bab 0xcb26ecc3371229))) (q (q (w 0x21415a4ddb874e 0x377e12a81b29bbb 0x1c6285887900e1 0x37861e183c50075) (w 0x11c26f1c33f1715 0xa6a238cb230c16 0x2d3c3cf8de582c2 0x379e4d0806d0942)) (q (w 0x3532580cb01136d 0x27f46e54d4d82ba 0xdcc6444de9805a 0xfec175813286e7) (w 0x1f9c1d380c507ee 0x20ec1b785490a7a 0x9842e981ba9913 0x5c432b85be9bd7)))) (q (q (q (w 0xe4c1ca89ac8caf 0xe5650a86d28727 0x1ccc30f4a1596be 0x554166819e9bdb) (w 0x424027808e9bdf 0x35ae1b08d6a8213 0x37c630086291732 0x37ce016847b17ad)) (q (w 0x32621b3c3670059 0x233c47088df1332 0x14444514df591c6 0x254a6fbc94f1276) (w 0x260a6fcc9551572 0x37ee4c4899114d6 0xa4c14c82fb00e5 0x37fe2ba89969bfb))) (q (q (w 0x51a700ca6f0b5d 0x16da2e3c15f0b8e 0x832701c88f105a 0x167443e4e0584b6) (w 0x231c4c388e11c0f 0xe8c4804e0992fe 0xe8e466897d11ce 0x23fc472826b07a9)) (q (w 0x2d221eac97b1196 0x26144be8bcb0716 0xa4a1c5c9731272 0x38046404b4985fa) (w 0x2cec5e089550716 0x320617e8db68717 0x1b3a1c5c38b12b1 0x28f2157c147055e)))))) (q (q (q (q (q (w 0x27a45e54db7814a 0x306453787ec93d3 0x29be4c08979131a 0x1f5a700c60f10f9) (w 0xf8435a4e0b85ee 0x2f1c4c643e187c6 0x2a451e4e0d9302 0x237c0aa88c49c1f)) (q (w 0x2cec708c5b30fda 0xa4a70ac82d1c27 0x38664fe8e1785c2 0x63a70dc5a30b7d) (w 0x260a70ec1470d96 0x29547094e1f9572 0x388e5e085ae9c43 0x388c70fce1f1311))) (q (q (w 0x38964ce89569c47 0x322713c5a91225 0xc5c4874e2981ba 0x389c2d489151216) (w 0x22dc700890c9c57 0xea02dc05b1226 0x1b4c4c74e018786 0x276450b88710df6)) (q (w 0x29bc4c74e2d9052 0x285c37d895a94df 0x38be2b285b31052 0x2142718c7330d69) (w 0x262c12386410672 0x25f448a89851256 0x238a428c8cd1322 0x8bc3004e3380ae)))) (q (q (q (w 0x36ec37c4e35846e 0x16a45fc89109c6f 0x233467d892a9c73 0x22fc67d891a9c77) (w 0x38fe4ec88711c7b 0x39065378b3b0b66 0x5cc4148a050295 0x26144c589011796)) (q (w 0x390e466899112fa 0x25dc4ba848f1241 0x2bac615448f9186 0x26444f48e3a9c8b) (w 0x391e56786d293d3 0x2f044c1860b1311 0x223c4168e229c93 0x2cec72186fb1c47))) (q (q (w 0xf0401d4e4b8aca 0x75c0a34e4d877e 0x39460978cd69c9f 0x394e4b9851d1161) (w 0x390a72ac2bf1931 0x2912428c851075e 0xac1be4e57858a 0x126c21a4e598052)) (q (w 0x21144654e5b88ba 0x397648988e51252 0x250a5e5cbcb1321 0x261a72fc9350a26) (w 0x144444e4e61862e 0x39965e086e29cc7 0x274e4c189d31311 0x2764483888319d5))))) (q (q (q (q (w 0x1b1c1e44e678b5e 0x38a60268e289cd3 0x39ae4c28ab91315 0x1bec447882d1bf1) (w 0x1ca435a4e6d92b6 0x39c62d489049cdf 0x39ce482850f1211 0x3832736c3831cd9)) (q (w 0x1bec4478a4b0da6 0x24ba706ce2d1796 0x31344b94e2d8a26 0x267a73bc94b1ceb) (w 0xae4493499f9332 0x52a4cfc99f11fa 0x14344a7414b82e6 0x39ee0b2820c9cf3))) (q (q (w 0x13b273ec0ad1479 0xa5273fc45d0936 0x32644874e8185f6 0x25ea741c90d1222) (w 0x3892742c9830ca6 0xafc4734e878ba2 0x35a446e4e899202 0x261c6f188e29ad3)) (q (w 0x378e4888981131a 0xadc17085a91d05 0x256c7118e369d07 0x34e44684e239676) (w 0x38de2148e249a73 0x1b1436a81510715 0x12fc214842b005a 0x105c2c1800f099a)))) (q (q (q (w 0x3064490442b8aca 0xaa40564e8b9246 0x2d446c4e8d814a 0x27f414c4e8f920e) (w 0x23c43bf88be9d23 0x232c02b88e49d27 0x232202bc9131322 0x38ce488898f1c66)) (q (w 0x33264858cc9116d 0x23fc4bd8c2b1195 0x27f457c4e959306 0x263c74486d29d2f) (w 0x3a6611b85fe9d13 0x263c4c68e6112f1 0x17642ea86809cc3 0x3a7616286d29d37))) (q (q (w 0xa621d1c3a31315 0x17143404e9f86c2 0x38408580c89d43 0x289c37089d29d47) (w 0x2946fb4ea594aa 0x158c04780eb01ce 0x44c2bf85771bc2 0x3a9e0058ea30a6e)) (q (w 0x3924551cb3b1545 0x3aae30789529d53 0x2c756cea30a6d 0x3ac61bd8a9b1d5f) (w 0x39243708ca512b5 0xe0c2c1858f0d6a 0x8dc01c81130aca 0x65c7174ca58452)))))))) (q (q (q (q (q (q (q (w 0x25ec46587551c1a 0x37ec2ce85d10bba 0xe0c65289831322 0x2a244bd4ca58aca) (w 0x2cec754898913a6 0x17642ef85d510a2 0x21462b28383194a 0x17544e9cea912b1)) (q (w 0x214401d8dff0bb2 0x105c7538eb10226 0x118454d8e5b06f6 0x160a428c4a1086a) (w 0x2a2629e81130072 0x39b4717c25f1cdd 0x2a2401d83cd099a 0x1c3408985651076))) (q (q (w 0x160c01c8d029513 0x214454485369a07 0x396c54d800b1d46 0x261a428c41706f6) (w 0x342a544c98d19c6 0x14dc064804f014a 0xd41da8b39026a 0x14242a285390072)) (q (w 0x28f2736c85108c2 0xecc737c1351d1a 0x2ce429b43b3878a 0xec753c0370216) (w 0xece1d983c69d53 0x3ace38e867102a1 0x2562752ce491d49 0x16bc4ec88830dc2)))) (q (q (q (w 0x1b2459d4eb59c92 0x1b0c1d98eb31d6a 0x118422e8e6d1d52 0x14e42508417085e) (w 0x36542a185090a8a 0x3ab21d9c8511d4e 0x1c341d9800b0822 0x39b601c83d08767)) (q (w 0x1ce435a86cd1c45 0x8a411b8383075e 0xf9c66b8a3c9d53 0xf8675a815107c2) (w 0x27f4759ce0b1479 0x175c48385a91d6f 0x3aa41e483e11676 0x38aa1f0c237006a))) (q (q (w 0x1b6429b80c910ba 0xf842ec85df0baa 0x150c20b842f08c2 0x12842a283b31b2a) (w 0xe473f8b39006a 0x5421f0c8510a72 0x2a8c4ac4ea98e5e 0x2ce475783e09d73)) (q (w 0x14e471243e18072 0x36da75ec8511d77 0x3b060878ebf820a 0x27f46684ec3879a) (w 0x3a9c1e84ec58942 0x3b0c46c8ec51d8f 0x177459d8a6f00b6 0xf8428483830ba2))))) (q (q (q (q (w 0x105c2a1853912b6 0x214475e84610766 0x3b1675383cc9d87 0x27f47638e830529) (w 0x241c2eb85a91d8a 0x105c75e8ec31c46 0x150c28485390706 0xf8425088510766)) (q (w 0x2434670891287c3 0x3abc2174ce18b52 0xa52741c4a10ee2 0x39a417c8eaf93fa) (w 0x3a0c2ef85d519c2 0x14e4250841707c2 0xecc42885430a12 0x338611b8dd687c3))) (q (q (w 0x2f2a6ebc3cd0e72 0x21ec4168a170df6 0x39246fd86e11102 0x5441f38e8c9bf7) (w 0x38941e683d108c2 0xe425f84cd147a 0xe0c20b8dfb0b06 0x150c6ca85090a72)) (q (w 0x44c2b283b310a2 0xf840898d0307c2 0xece42885390766 0x232a1f0ce3507a1) (w 0x23fc4bd898d1382 0x34dc75f44bf9226 0x216401d4851878e 0x340e33b803a9383)))) (q (q (q (w 0xf141e18dfb9382 0x39a6028800e878b 0x35d471a85351a6e 0xce44694d3798e2) (w 0x8dc4284ebd867e 0x1b0c6ca85391a6e 0xed46fd43c5878a 0x128465183c5076e)) (q (w 0x10a4284845d08c2 0xf161d98e831d62 0x2146087810b1cd1 0x21446eb83af0075) (w 0x244269bc85918e2 0x16a4484889d0a3a 0x3a340e982af02be 0xabe6eb810510a2))) (q (q (w 0xabc6ebc3b10075 0x1b3c69b86690cce 0x14e42ec85d10bba 0x39ba157cd950a86) (w 0xea4e0c9c1075e 0x383a5d5c1d31756 0x178c29b82e91a5e 0xf3401d867508fe)) (q (w 0x31c24e0c9c1046e 0xdc01a88511d42 0x214436389c090a3 0x25e42cd8a8890a3) (w 0x14e476083e09383 0x3a6c6388e689a6f 0xdc01a810f0216 0xabc4288d3707c2)))))) (q (q (q (q (q (w 0x14246ca8429078a 0x117475885390a8a 0x12846518e8308c2 0x131401d42af8766) (w 0xf1a1e2ca9b001a 0x1c3c2bf81511bc2 0x28f21f0c1130e0e 0xf4400780510106)) (q (w 0x44c5d585d907c2 0x1c1e387885e87c3 0xab474b81b31c55 0x14464a81f90552) (w 0x3c33a84cd0c06 0x1c1c2c183d1079a 0x10bc230845d07c2 0x142429c85330942))) (q (q (w 0xf146ca8bab0a86 0xabc2988e990226 0x133401d42a98766 0x3a6415489a5078b) (w 0xecc15781130a62 0xabe17282968553 0x228a1d9c71f0c3d 0xdc73643cd8a2e)) (q (w 0x3ac076829887a3 0xa4c172807287c3 0x14fc016461f8532 0x1c1e2d489148ceb) (w 0x1c3e00584811d59 0x21464888b1511c5 0x14c42ff84cd0d01 0x3786747895a9a6f)))) (q (q (q (w 0x246c46c8aa712b1 0x2fec369886b144e 0x181423f86809c1f 0x39b671a81d50c02) (w 0x39f2710ce2110d5 0x178a741c5dd0616 0x27743694e8d8d92 0x180274cce491d2f)) (q (w 0x175c4e981d51a06 0xef41df8e831d1a 0x2162681c3c1075a 0x340a42cc57f0cee) (w 0x4240524d039d3e 0x3a0c14a83310622 0x6bc73e4e838bba 0x81c0fd8e831d1a))) (q (q (w 0x105c21784611a06 0x36542a185090942 0x15141e08135077a 0x2a6c29c82a9075a) (w 0x1b3c1dd8e6e835f 0x14242a285390552 0x174423081af1536 0x2fe2681c4a1085e)) (q (w 0x39ea737ca6f1c42 0xf5473781d51756 0xd6412f8eb30626 0x340c1d483ab074e) (w 0xe0c20b842f0ba2 0x6bc6ca82a90942 0x340e54d85430a72 0x39be01c8e7f19c1))))) (q (q (q (q (w 0xcc473dc0c7001d 0x3a7c0fd815f1cfb 0x31f475a4e8386c2 0x7542e286009d37) (w 0x340c20b85e31d36 0xaa454d8d950a86 0x3a6e0898ea69a07 0x3a864358a551bf1)) (q (w 0x17742174ea797f2 0x175c7368e229d5b 0xaa41c18417085e 0x12846818ead1b2a) (w 0x6be54d81af0a86 0xec2bf8671099d 0xea681c3bf0782 0x32960898dff194a))) (q (q (w 0x38d44d286670075 0x10d420b8113194a 0x103c72d8d030942 0x37fe15481af0822) (w 0x390470781490c3d 0x2eb41c18a6f0d9e 0x133c01d4bad864e 0x1aa41068ce10d36)) (q (w 0xca44e38bac8d53 0x37fc69585370a7e 0x340c2ee800b082e 0x6bc208840f1cb6) (w 0x128421a85d10552 0x340e28788c0975b 0x18125d6cb371759 0x14e471b4dff83aa)))) (q (q (q (w 0x2eb65d681af1c1f 0x23d2711c51912e5 0xea720c8ed0a32 0x329665283bf0afe) (w 0x1a244c48aa912fd 0x276452a888310a6 0x1c2c2674eb18b5e 0x1be2759c3bf0076)) (q (w 0x249a4f4c9e91c06 0x260446489871112 0x18fc0a489e9131e 0xec1348dcf041a) (w 0x39241c183b9074e 0x392471f85b684d3 0x26042ce8a8893d3 0x8340a489e89513))) (q (q (w 0x27a654483cf0452 0xea401d85c5099d 0xca42eb826913d2 0x9a67598537064e) (w 0x26244c8888d149d 0x27a65518ea512f6 0xb475982691676 0x39246528d2b0a7e)) (q (w 0x103c2088383082e 0x10d42308e5b175a 0xaa40d78e9b0942 0x44c1e24269966e) (w 0x38d44d283290a6e 0x9a21e2c4110c0a 0xaa40d783c51c1e 0x9a61dc8a12835f))))))) (q (q (q (q (q (q (w 0xc9c10686ab0d51 0x10ba193c5370652 0x2a8c1ea43298bb2 0x39241c189e88d53) (w 0x1b6414a49e99676 0x2cec3b64a1386c2 0x27a41de86a8949f 0x177c2ea8e491426)) (q (w 0x10cc21785090a86 0xca41548313082e 0xea1dec4a1035e 0x39b41df83c110b2) (w 0x10bc6ca845d0baa 0xca41548ca30866 0xef61de84a1035e 0x3b429b82691c95))) (q (q (w 0xe0c41d802d017e 0xd9436a86f084d3 0x3a9441a8e948d53 0x390c7248b3b1546) (w 0x284e2ba84ce93d3 0x9a436386a913d1 0x177c2ea800d0d86 0x128420b84350bb2)) (q (w 0xef41e28411035e 0x1b5473742698552 0x2c21583268d53 0xf3c2a18545001a) (w 0x103c36185390d52 0x1b1c1e28e9b0822 0x365415481af077a 0xbe414a432784d2)))) (q (q (q (w 0xf3c1ac832702ca 0x342ed86c30d52 0x142429c83c51d36 0xef413486c71b2a) (w 0x3ae2193c2a9035e 0x150c1938e490d8a 0xf140d7841704d2 0x25fa0d7c2a9077a)) (q (w 0x25d2134c9770ca6 0x9a613486490c86 0xaa63728aa9168d 0x25aa193c4a1085d) (w 0xef64c089430a1e 0x1b4a1e2c577132d 0x16cc4c081491b3e 0x22044168a4b0fda))) (q (q (w 0x1aa659d842b8552 0x24a41648385097d 0x244c4c688cb11fe 0x265c28486a8897f) (w 0x1aa636484bf082e 0xfea4f4c5391535 0x2a8e4fe8e0b16d2 0x4041fe80a5061d)) (q (w 0x14dc0848aa30076 0x19c434d8b390a12 0x34ac388842d0ce6 0xc3e38e85dd08c2) (w 0x19cc551c2590d69 0x1aa438e830f1b0e 0x27a436585dd035e 0x2a6a187c32708ba))))) (q (q (q (q (w 0xc3e18786a98a86 0x29ba5d6c15511c9 0x329648888fd072e 0x367e48683891245) (w 0x2444493838914dd 0x373e3298b2494df 0x380e48983891251 0x16c46c8d8f1479)) (q (w 0xc3c20b895b14de 0x2cec695842d0bba 0x10aa71fc3270ba2 0x12fc59d84170a12) (w 0xc9c2e885dd1c7e 0x2442215c9e91a56 0x38fe46c85a900b6 0x2f8e47c8be31785))) (q (q (w 0x263a5e3cbc71219 0x194c4dc4e239c46 0x244c4bd898311fe 0xb8428482949c97) (w 0x10b44ad8e3f13fa 0x2aa2737c3271a56 0x26144c88bcb1352 0x21744fc80a89797)) (q (w 0x28f417b89f9815a 0x39bc2848bcb1c7e 0xc9c23084171a56 0x17442ee89e91676) (w 0x10ae187842b064e 0x1bec5f18397178d 0x21a452a8a171c96 0x267c4674bc790d6)))) (q (q (q (w 0x1fb44bd49999332 0x1b4a737cd9f0ca6 0x3ace6528bc717ca 0x394e7598e53131d) (w 0x1bdc6b482e11cdd 0x21ac4348a55142e 0x383615b8e0d0da6 0xad40a08509052d)) (q (w 0x38fc42e800f0112 0x16c706408992b6 0xb842d4405b9676 0x16e02d891114de) (w 0x16c0448d8f1c7d 0x105c54d842d12b6 0x87202dcb3b0aca 0x1b4c044c06d056e))) (q (q (w 0x2f2c6528bc71c72 0x16c7298a9b085a 0x105c71285d10bba 0x10ac2b2830f035e) (w 0x2aa02dc6a913d2 0x27ec69f421d85ee 0x10ae638800e861f 0x3c02880811479)) (q (w 0x180429a81cf0076 0x27a428487111772 0x199454d8d9518e2 0x10bc22e8859035e) (w 0x217c02d84a11946 0x216602d86651536 0x2fec4fdca110da5 0x16a44888d391216)))))) (q (q (q (q (q (w 0x2f1e5fd8a569423 0x2f4061842b0059 0x10ae43b86b4817b 0x10aa652c7391b3a) (w 0x74c30247398e72 0x14dc08880509a7f 0x363e69f800f0186 0x51c14b82ab031d)) (q (w 0x20418842ab82be 0x3c028884b010e 0x14d42fe8a110556 0x329401a87391b1e) (w 0x10bc756845d0ba2 0x2a6c2848d9513d2 0x216402d84170942 0x21e0ec860080b7))) (q (q (w 0x234448582d513f5 0x16a448888b71a72 0x10bc75685d11d6e 0x16c2508a9b13d2) (w 0x23a202dc41710b2 0x16a0ecc903071a 0x1ce6746805b8d52 0xa6242ccea10da5)) (q (w 0x131c59c49fb83fa 0x171c0af89fa9423 0x217415b88588b8f 0x178c2e38a89001e) (w 0x243c2ce8ce28b8f 0x171c2d48057121a 0x2a6c2848d9513d2 0x171e02d84170e72)))) (q (q (q (w 0x128421785d713a5 0x21664cf8df48e73 0x248449483171249 0x32960b0829290bb) (w 0x16c20b87390b8d 0x1ce64d48d1a8b8f 0x34c42db82d51a1d 0x38cc45b8d3911a2)) (q (w 0x323202bc0570b52 0x15c2e2860103fa 0x14246ca86c90bc6 0x16c20b85e31536) (w 0x175c19340578b8e 0x25dc3d988dc8b8b 0x73c30047b39216 0x2c544704c8d8cf2))) (q (q (w 0xbec51e4d0f921e 0x242a6c7c161052e 0x343c58a86171a5a 0x2e7a6faca55144e) (w 0x1b4c15b899f0246 0x28f446c8df510d6 0x37ec6c789591382 0x14246ca86cb191a)) (q (w 0x34ac22e8459082e 0x171c02b85c50bc2 0xc0409a445980b6 0x22ba6fdc0a50152) (w 0x23c2706c9710a3a 0x81c01d81b3030a 0x96c29b83f708fe 0x2e7c42e8d2f0206))))) (q (q (q (q (w 0xadc15f82d10152 0x23646fa886b0da6 0x256439a895b147a 0x14246ca8d8f1cc2) (w 0x11840d784170a8a 0x171422c85e11a56 0x40e02d85c700ae 0x6ca22cc5c70e12)) (q (w 0x2efc47b470982b6 0x2efc48747359216 0x1cd639a864911f6 0x11645de8ba70b05) (w 0x171c02b85c50206 0xd469b4ba780b6 0x17140818459174e 0x15e2e3805b00ae))) (q (q (w 0x16e2ff82310c09 0x212a02bc9e900ad 0x12c00741038622 0x2ce05986d288b3) (w 0x321a02bc6a900ad 0xe1474940e981d2 0x171648388f11236 0x1c4206fc0df1739)) (q (w 0x323401645c78cca 0x2c5658a8906973b 0xc8c190821b038d 0xc8e1e6893a838f) (w 0xb8c14943cd92ae 0x239c168892a974f 0x363e128820c990f 0x246c6facb25120d)))) (q (q (q (w 0x38e656c890e9c67 0x248271fc38d1205 0x2452729c90b0712 0x2d446f4c7b98f6) (w 0x2d44704e6f921a 0x38e448640b5921e 0xfa414c48e1979e 0x194c7294bcf852e)) (q (w 0x24ba6cfc6fb1b3e 0xff20cec8a3033a 0xb6445446ab8d56 0x260c4b58923118a) (w 0x2bac7254e39921a 0xadc0554aeb9d2a 0xb2416d88ea9c97 0x292c3698e8d917e))) (q (q (w 0x28bc4924e939102 0x1b845a3860d121e 0x2a9c4814b478dca 0x3a563728ebd11a2) (w 0x22fa5a2c1731689 0x3e607c86d305b6 0xa6414982ff00e5 0x24bc73c893a9d43)) (q (w 0x248442288dc9cf3 0x1b0c02b4eb39186 0x22cc57788ce9d6f 0x3afe36c82969d73) (w 0x285c5f189b91991 0x220443d882d15d2 0x2f0e4168bc297c7 0x20b43ad87ed1c71)))))))))) (q (q (q (q (q (w 0x3326575888f112a 0x1b6475f82070529 0x3b063248a509c73 0x2624465892911fe) (w 0x38e46ca4ec392f6 0x15c54d85091d8b 0x177c75b89e91c56 0x2542193c32700ae)) (q (w 0x3ade4a98e2b8ca6 0xca2664ccc91c66 0xe45dd4ec78942 0x15c76383269777) (w 0x240c3218470864f 0x39bc05a88b711a2 0x1b1419340b58b52 0x1a0202bc6a900ae))) (q (q (w 0x37ca193c5ff00b6 0xb6c52b4df38cca 0x393e727803a9cdf 0x246c4a98d4511e1) (w 0x27326a2c951117e 0x194c7374ec79a0e 0x2634465897b1252 0x1fb655f87ec9cdf)) (q (w 0x1f8e1b087e31d3d 0x2a6c25085091b2a 0xcca55fc057035e 0xe3447b4ec983ba) (w 0x361447d4ecb9242 0x47e08f87729b0b 0x232c4728e071305 0x2eb65d688ca9c0f)))) (q (q (q (w 0x28ca766c1d1028d 0x2d42519cad90c86 0x237c46288f902aa 0xe344914ecf9302) (w 0x1fb44c64ed191f2 0x1c745514ed39302 0x216474c4aa38ce6 0x3a6613486f690b3)) (q (w 0x2cec7088bad0b65 0x3b4c621886b14aa 0x26143f689909c23 0x9540bf82389dab) (w 0x248c53f88f89daf 0x3b6e0e6832a9db3 0xcaa76ec1f90655 0x144c4984edf844a))) (q (q (w 0x61411c49318a1e 0x363e0e68d8e9dc3 0x55445e4ee386b2 0x367c37b4ee591ae) (w 0xfec12c803a9b3f 0x24aa773c7330aea 0x24544c88ed50672 0x24c64988b889dab)) (q (w 0x3b625c4c2c911dd 0xcaa76cc6f70ca6 0x14544514ee99b5e 0xfe2776c92f1dd7) (w 0x1fb44864eef96d2 0x38544478d9e8fdb 0xb26cfced512b2 0xfda6c7cdaf1b1e))))) (q (q (q (w 0xbe4778c32b044a 0x2cec2d74ef386ae 0x3a64447882d1c92 0x1b1472184171deb) (w 0x363a721c6c7082e 0x340b285e5084e 0x3bde2ef8e788bcb 0x3be62ba85790075)) (q (w 0xcca77dc2f90525 0x14cc65d4efd83a2 0x6bc02b84a11dff 0x16c77c8e369e03) (w 0x3be44cb8f010a62 0x3c02781c53100b6 0x6bc3a34f019c1e 0xb247204f058a66))) (q (q (w 0x3c140164be197c2 0x3b9a720c4a10a7e 0x289c15486e5066a 0x25645e586f7111a) (w 0x39042bb85790aca 0x105c12986b50c7e 0x163c77c8f03035e 0x14fc01685910b1a)) (w 0x58d8942 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,224854557343762),(18,224855228514332),(25,222656339492894),(31,1252017190694215701),(42,76775939702581303783628841),(43,8707912661913830965434),(45,129758144315567),(56,959374484850278546),(62,93696436745360302324047897),(67,8781713157804248031390),(68,76170185867533628988399673),(74,6369414459848860486064506487029797),(89,4464382312605236477972),(90,5152326321276806723808777123201151),(91,856739739813442738857416294421),(92,1558297154224300058),(94,589330793994154389098380648603),(108,15827576648814569930772),(111,9445602264933326889115),(116,9445602264932790018197),(121,210015244001311),(122,314460346836166942910618894364),(124,756673464995684411),(129,614076294640320205283031974036),(132,12215083159),(143,32342418481323986898894866),(155,195720317820963),(158,1720444884026613839),(159,127243058301481241373081635),(165,13208377722364716572713),(166,3992318001811002084079546990054010034137038866),(168,77380144857966262831554733),(206,16644636824),(208,10920972421984172711944),(215,1062977619862528191),(216,101716705083529),(227,6369414459848786694579663816376346),(236,7084387493899240202298),(241,1053946229137195179),(244,1342104578082299938),(245,8560194582591139291289),(249,11806407135271785529389),(268,1342104577746755623),(270,7121258451955640090760),(272,1711436585461309485),(273,8376949636931952490052127621267486),(286,29319587364915352709799961),(289,963211045193030827897044484118),(290,96718677764131257546375213),(307,131954281685163),(308,1080992568865448047),(316,1720444883556851791),(318,118779101842672837326028818),(327,1765463285496799278),(340,1711496514147663997),(341,569507128384858642279975641236),(343,824258248618221716),(364,792320013149539043741066928153),(391,102266796671027),(395,69827377897575),(398,229253677752355),(401,14228324473),(403,76775645045663053291045066),(404,9187564044324349452482),(413,208915598319661),(416,208915598368797),(421,72846562344937564031951017),(425,22971952030670855738851356),(432,112162871140533),(435,1139522868595876012),(440,139101912703165),(441,1153060609002479789),(444,3136257270044453732370),(445,14228742341),(447,1459212463790161989),(451,96717644530287048760139807),(453,5152356033651507408396470557851716),(457,1765453939111059511),(458,24093073464),(460,123157718950069),(461,13909417057456738754619),(463,115463853326510728799469599),(465,5152326320066331323638861588832314),(473,9408852909567780593817),(478,1117021365482455146),(482,1148554259388391636),(484,1144019871287689398),(485,131957302050973),(486,16644735128),(488,1144028117624897718),(490,623991299749885082857206480954),(496,12148048029),(518,11363685296194319745077),(522,1058466322244468931),(524,195717969240100),(533,77380144857966264643616941),(536,954873085387014293),(551,107605761626473150496022564),(553,15532644931812305838116),(556,106663500767381),(567,15532428756830967447572),(568,4169459615445604016169),(580,881506398395621404264207106084),(583,594281949503797045160649211972),(585,131956429430987),(586,981897982089142466),(588,130305752391836),(591,9445818464106941358256),(598,1657386792527847503),(599,14056689230934203318292),(606,1044948926493917320),(607,623996741687014832859635843196),(610,1058468521871622306),(631,77380107905923623541080224),(640,13577312605487772573765),(642,15347943297296510533668),(657,1715923141182242890),(661,563009331411722281),(684,138553499271380),(686,1144046262788374758),(697,3542202753600092225566),(710,5111781311226195039897679176622277),(723,1612349146650714147),(724,1144037462735388731),(725,15386372533259505950771),(738,93700237387201062685179960),(739,9445881516151193452734),(754,2676410689096478962145628034299633500889088156),(757,945890766783391141358333550674),(758,8744810636617775857818),(778,16710942774),(783,64080005239605309669081234),(794,138554573168874),(795,1071985916682657962),(796,77380587588830130597200053),(811,13208350698567593484329),(812,1751970081485447198),(813,77380439852725414145786025),(816,4464621033075992297528),(826,123709756637356),(829,112161730027669),(830,195720250826797),(837,562985691509071913),(852,139102919368898),(853,633898146491870578942523408544),(864,237501088940082),(899,9371954898027645567102),(900,55617081735402543207702664),(903,8670969634170376544442),(922,945858734049547451274579796062),(924,1607853793696243765),(928,213859441066002),(929,1751936542488027170),(930,216058464321554),(931,104466155413658),(932,218257487577106),(933,220456510832658),(934,222655534088210),(935,220457182003228),(936,1067456478330593434),(937,229256563531829),(938,572015983461122086),(939,196271349284926),(940,3514709),(941,3547457),(942,170980635459634),(944,3252489),(945,213310356422684),(946,216059135492124),(947,217708402933788),(948,563016477834649641),(949,222656205258780),(950,209464213651524),(951,213860246470686),(952,13624737989),(953,217708537167902),(954,117570176023058208151322642),(955,233103042428978),(956,1121502422638174372),(957,126457663250629),(958,3219733),(959,93700237360111286743392297),(960,8892375602350102462600),(961,139101442908341),(962,3252503),(964,3186971),(965,3219739),(968,231453774987314),(969,572025878461554747),(970,1153060608667066549),(971,235302065684530),(972,3383643),(974,3350821),(975,139101912670389),(976,9187564030580252770440),(980,3449129),(981,3481897),(982,122608164495519),(983,3186987),(984,3219755),(985,114856808336475333139079270),(991,3416379),(992,3416411),(994,138554371817629),(995,3449141),(997,3547445),(998,2924855),(1000,3449143),(1002,3547447),(1003,959370087072440473),(1004,229254751731762),(1006,12483518615),(1009,7527127368819182772372),(1011,1139516821147672730),(1012,1121513417821560985),(1013,3121473),(1014,70730646787467967845597242),(1015,15975173135897138233376),(1016,208915598417965),(1018,3219781),(1019,3252549),(1020,2662705),(1022,3187015),(1024,3252551),(1025,1008928924963709084),(1026,3187019),(1027,3219787),(1028,181973603860498),(1029,3318091),(1030,563009333626552370),(1033,3416405),(1034,3449173),(1035,4464364296557258113044),(1036,3219821),(1037,1603340847884378153),(1039,96717644530287597978984473),(1040,26374594578),(1041,4685968444013859700768),(1042,3514721),(1043,130857655943341),(1045,544994935116857380),(1046,3449189),(1047,2941285),(1049,3136257265096450080786),(1051,15532653962653879164969),(1052,233653603721286),(1053,16980336812),(1054,3416427),(1056,3481963),(1058,1387144423317872681),(1060,37480832969676653955743772),(1061,828761848514101396),(1062,33854018603831621241389086),(1063,67706930276891641863372936),(1064,14020642490993509113976),(1067,3481969),(1068,41875712499088503712534527476266451012),(1069,227055728476210),(1070,9298240003516906070080),(1071,1071985918897512661),(1072,37782916629923850497703956),(1073,9298240007917838893258),(1074,26106159122),(1075,4612194957624632320041),(1078,25301065836),(1079,15033630841),(1083,1071986469458288813),(1084,14295793821),(1086,544994935116832809),(1087,93696436785893249061896230),(1090,115463853326510728799469615),(1092,38387564223372722646269993),(1093,819747501359243321),(1136,115461271264297046370148446),(1145,869295345141883030),(1166,1720444883153936415),(1176,123159531028601),(1182,4464607518428148195369),(1200,12175256455500821782597),(1201,37479504601416623416770588),(1202,945890769034245210117151350866),(1225,15033376853),(1226,15034122361),(1227,16644833492),(1228,9150449851756031451193),(1229,864791196093849657),(1230,15034024057),(1231,9150449851756030926901),(1232,117111143178393),(1233,6752269527285920612488),(1234,1071986469458452675),(1235,544989436484976690),(1236,3121509),(1237,11363739320698083385380),(1238,215509513912350),(1239,2877989338365145890834),(1240,31132976175410885589000222),(1241,986402131338100931),(1242,1711436585125814325),(1243,1711436585461358645),(1244,1720444884026351671),(1245,869299194237984922),(1246,139104127639708),(1247,3383607),(1248,9298276037814033252420),(1249,25502392397),(1250,2804202359321729925138),(1251,1062978719374139562),(1252,1603343596932210761),(1253,1121528811856863416),(1254,2878034374362090684444),(1255,1071985916615409820),(1256,1153060608667246785),(1257,1135039063198056516),(1258,1148557009241342140),(1259,93695551328666912121307177),(1260,3481957),(1261,3984938122718229372978),(1262,207265190395972),(1263,869298094726176922),(1264,3481959),(1265,2941239),(1266,272377942098479829593042075689),(1267,115457101678586854822494238),(1268,123709756580034),(1269,1630363545428901930),(1270,3383659),(1271,1630371791967707210),(1272,1630365194897940522),(1273,1071985917487964323),(1274,2711877),(1275,1139547610761666747),(1276,527418074038704356781139853448),(1277,815246651786821780),(1278,112163139592373),(1279,195720318345252),(1280,1603335349118509092),(1281,11806208973589176557600),(1282,3383655),(1283,255045269358160792482652389396),(1284,122607761547410),(1285,17614096474918247351157474233877225490),(1286,93090424349583742737989661),(1287,195719982514212),(1288,131407344656581),(1289,71939388288306286689861830),(1290,544996034964029478),(1291,3383679),(1292,3137913),(1293,4686017992406457630776),(1294,32644797429120939409686569),(1295,1153060609002741941),(1296,77380144655277889508679840),(1297,9445818456959444656288),(1298,1148524020402397338),(1299,3416445),(1300,3121529),(1301,77380661380311127192035504),(1302,31132865413871204544430121),(1303,208915598417979),(1304,6490680577825688097965428208623653),(1305,4685981960860928294960),(1306,1139515171880214682),(1307,77380144655278989221634208),(1308,1148547110146531482),(1309,1603350194404778020),(1310,16644833432),(1311,210015244378174),(1312,9372022455321329320094),(1313,544992184458739750),(1314,25703686200),(1315,572023680512041015),(1316,4686017981958547005481),(1317,3449209),(1318,2629943),(1319,1716000116324532292),(1320,4685968447310448222249),(1321,139104396091548),(1322,3416421),(1323,572023680512278584),(1324,3416373),(1325,210015244394575),(1326,720660062145798165),(1327,1612398075388420194),(1328,113262516822174),(1329,1612358493171146790),(1330,196819494158374),(1331,196819964190790),(1332,1612358493171146822),(1333,572019282264440900),(1334,4611956265194912890916),(1335,42208100647480189318005848325865013316),(1336,1720444883556876367),(1337,11363446581224343371796),(1338,25502392433),(1339,959375035143200932),(1340,13208364209366475989071),(1341,23576414949485369715179550),(1342,851281496790900884),(1343,1720444882952658999),(1344,1603340847884443689),(1345,28186746988),(1346,3137917),(1347,25703719020),(1348,9298276037814301687876),(1349,27918278712),(1350,9445818463007429755055),(1351,1720444884026400823),(1352,7859141737248246145174),(1353,28455149624),(1354,8301904120816382165128),(1355,77380661380308926490812592),(1356,139104395944129),(1357,14228693186),(1358,130307833209004),(1359,139104395894977),(1360,23958888556),(1361,9408924974858399916207),(1362,563009333962121289),(1363,208915598417973),(1364,25502392427),(1365,27985420395),(1366,25301065835),(1367,945863568387721800245870182461),(1368,792374714829109685930913316909),(1369,139103321989309),(1370,1711436585058705461),(1371,11437260579666835972118),(1372,195720653922372),(1373,38387453335714659312222246),(1374,38387453349225458194333734),(1375,8707912661913830965429),(1376,195720251088973),(1377,13208332681418425950249),(1378,93694149362606511313272854),(1379,1603350193397932105),(1380,1612358492768493606),(1381,13577312605488510935113),(1382,1612358492768493638),(1383,864791194214801465),(1384,210563725279268),(1385,1148557009375559868),(1386,70730351788226115544473747),(1387,11363487112521276825641),(1388,1720444884228071518),(1389,13577312605488510672937),(1390,936859236566106183),(1391,11363464596172608708628),(1392,114857398465654704387129469),(1393,1612349146650828835),(1394,881506398875245757379910189092),(1395,242661940067096226279310377001),(1396,3449191),(1397,623992510446619157859797033084),(1398,3137847),(1399,13208364209366475661353),(1400,93090424309049696622772249),(1401,195728975347780),(1402,1720444884228038750),(1403,14294753301),(1404,959370086870974611),(1405,1612350796187099206),(1406,11363464596172608782377),(1407,27985420401),(1408,4612231016109069238325),(1409,68727597400120),(1410,68727597793336),(1411,572025879535640670),(1412,25703718972),(1413,1724940787072729168),(1414,3121511),(1415,68727597834296),(1416,1139513522209980564),(1417,206716306726965),(1418,208919692550197),(1419,1603350194404778052),(1420,563016478237327413),(1421,139104865747163),(1422,1603398575265251426),(1423,70730351788226115544768659),(1424,208915598811243),(1425,1603343596931948585),(1426,1720444884026400827),(1427,71335294308875746953150634),(1428,129758144053359),(1429,1657393389933281360),(1430,4611978786491718869014),(1431,4686035980413466746902),(1432,25503309949),(1433,195724143591527),(1434,11363464597822077575204),(1435,139104865706196),(1436,128656686538949),(1437,15705358435),(1438,2089080),(1439,77380661380308926557708457),(1440,93694149362606511313272870),(1441,11437274092115052650534),(1442,11437445232199628939305),(1443,14020606488585575022717),(1444,1121499673456353444),(1445,923343489412317364),(1446,16980385964),(1447,16980287660),(1448,544968543952085028),(1449,13134590733973505613865),(1450,14094177263506634293307),(1451,14094177263506634424379),(1452,11585127268431583174682),(1453,4612194985665668710460),(1454,1878054926387961875),(1455,196819964190758),(1456,72846562326919315621159088),(1457,905331286368460871),(1458,1630397080936497259),(1459,557140121141952939102823506070),(1460,123156108107928),(1461,1058450378654703779),(1462,1720444883825385566),(1463,7416419872882147139734),(1464,855787295844130979),(1465,12080996517),(1466,1049461872708362409),(1467,1153058407294894249),(1468,1117009268773757081),(1469,9187383865151929393302),(1470,104466155388989),(1471,1058450378654703791),(1472,11437233557518980358191),(1473,76473745636633229967982779),(1474,9445800424966601539768),(1475,9445872482560639459512),(1476,7822239208911122407465),(1477,1711436585461702716),(1478,1878054926186618899),(1479,1720444883153903647),(1480,11437481256048577101871),(1481,208915598319645),(1482,1067481766225600674),(1483,1058450378654703789),(1484,132507057873052),(1485,1139541563380416668),(1486,9408902456310238666908),(1487,7416419872882147139732),(1488,8560226109437932544153),(1489,9445818463007429746864),(1490,9445818460807802511536),(1491,846777347407683748),(1492,136905372475561),(1493,71335294313361752313847966),(1494,1135006073419169829),(1495,9298167936027264000180),(1496,96717644530288698228908057),(1497,8633891473697612832933),(1498,1153058407294771353),(1499,7859249834636969795720),(1500,1157557611157856458),(1501,139653010940079),(1502,9372026984762097533151),(1503,1720444882952609847),(1504,131957099831405),(1505,231454446280772),(1506,14094177265709348806750),(1507,58035080926043300332159070),(1508,131405465313438),(1509,1144052859521712196),(1510,109411956125732189210689610),(1511,869294245764432020),(1512,864791192536604731),(1513,12986944728737795022873),(1514,122607761555607),(1515,1085498367852232860),(1516,8892402629444485013660),(1517,12765570287405265018909),(1518,1008928922883293336),(1519,89464975092337560468619289),(1520,8265042165014186631225),(1521,518632534923029745291475735327940730011716),(1522,819747501359702073),(1523,959372835851509917),(1524,10920724722354997215240),(1525,1071985916682657955),(1526,96718677547955176495046704),(1527,1044957722989633672),(1528,8781713157803979694253),(1529,11437260581316170539046),(1530,139653010899039),(1531,819754099503210553),(1532,1693453527530406009),(1533,864790095776915513),(1534,896282853212880934),(1535,1884259),(1536,229263610101810),(1537,179774580604946),(1538,210563054059570),(1539,38387010757986372278476850),(1540,228706942304350),(1541,153387106943006),(1542,2039910),(1543,1878054926186668085),(1544,1153060608600137921),(1545,1153060608600088769),(1546,152287461081116),(1547,1720444882952659003),(1548,1720444883825385534),(1549,2039862),(1550,206716306628649),(1551,38386272807148185243189276),(1552,11437553315291949621270),(1553,1153058409375342745),(1554,1878059875398467634),(1555,1720444882751307807),(1556,6166585413865649138679527527186440),(1557,13208440772759499759657),(1558,208915598417949),(1559,3984960626420970070057),(1560,65138175664023890492845746448629006360),(1561,1720444884228071486),(1562,31132717844412317951049746),(1563,1878054926790713394),(1564,1878059874593038386),(1565,126038375449184045097173028),(1566,64379764447928394629660708),(1567,126038375449184045097173033),(1568,3390116208365884777714713142341984926472372248),(1569,1693459025088544889),(1570,1153060608600088764),(1571,59153221953302242246668974616507392028),(1572,218259165700130),(1573,213860716535842),(1574,1144050653250461781),(1575,14093884491596361588791),(1576,1153060608599883932),(1577,216059739791394),(1578,1144053408270893140),(1579,1153060608600187068),(1580,11363487114170745593876),(1581,1603340845535633449),(1582,92367097372725),(1583,13355938164155175510058),(1584,1630363545428926506),(1585,1657386792662081613),(1586,1387139475112747028),(1587,139103993340097),(1588,77379480572492335946268831),(1589,886454532439454422123831173156),(1590,103366442524829),(1591,9187325324954648723604),(1592,1071986469458256035),(1593,51509836377268881955445993092006739986),(1594,10920972421984172711972),(1595,9187325324954648723613),(1596,981888085410529426),(1597,9371810782839703584831),(1598,1917027),(1599,255041340459950029028301619241),(1600,1121499673456353443),(1601,698225386124081004004965048341),(1602,123156108132504),(1603,9371810779537410564153),(1604,77380587494231998031388848),(1605,90069069184355891866329122),(1606,1148547663123570861),(1607,544968544220520489),(1608,229256563482677),(1609,58337459977440638203625608),(1610,102266259726501),(1611,11437553318590417379366),(1612,544997684500004920),(1613,71032657030107717078442184),(1614,77380144848956864553558189),(1615,76473450484245892672528553),(1616,25390246315180194898550802),(1617,128106796474565),(1618,846777897163530409),(1619,1153060608666984621),(1620,828748653367820424),(1621,792320013149539043741067051033),(1622,123159329726664),(1623,208915598368813),(1624,1603350193733214249),(1625,139104395993275),(1626,15906349228),(1627,11363446580124026429460),(1628,136901614280841),(1629,112162938249370),(1630,231454110531634),(1631,14316384837784073363500),(1632,8744675525879773077668),(1633,98966449619093),(1634,918837140670292132),(1635,1062978718233223331),(1636,343043510440691543973150438563879859511364),(1637,1630365194897940554),(1638,1139515171880214698),(1639,60755311657202292796670105),(1640,869298094457921684),(1641,8560325192478562525320),(1642,107605761446326966176481300),(1643,6789221562228831101064),(1644,32644797429120389653872681),(1645,34156213174252132622835785),(1646,229256563925099),(1647,14056711752231344865312),(1648,9445818463005819003055),(1649,68727060840516),(1650,195721459228708),(1651,986391685037899923),(1652,14093884491596361637947),(1653,1711436585125814331),(1654,1720444883556614191),(1655,1720444883556638767),(1656,1720444884227645487),(1657,11363464596172743024660),(1658,4665409825786960047547858786992264),(1659,14093884482799194873911),(1660,1747458785142210588),(1661,206716306726953),(1662,1720444882952658975),(1663,41377110003993685734520841469271875736),(1664,572025879535271996),(1665,1008898683628593192),(1666,878300893853974677),(1667,1720571878760570927),(1668,11437233557519181594646),(1669,17114595480),(1670,7859218298442515480729),(1671,14020606462196490150000),(1672,1071986469458370723),(1673,1139513522411446309),(1674,94569476980901),(1675,1121528813937238169),(1676,10920747242002669969446),(1677,1711436585125765173),(1678,959366237774971033),(1679,11437553315291949621286),(1680,959351393294139539),(1681,2039934),(1682,70125113957525223174881433),(1683,70125113957525223174865049),(1684,70126183994798782717378696),(1685,9298167941526634266821),(1686,195720318345284),(1687,102265051635863),(1688,1080966173539803194),(1689,1135030265628426413),(1690,8191340768108593004690),(1691,628946084214071732561382170798),(1692,837768498012176421),(1693,93694149362605961423241238),(1694,128656686538946),(1695,1062978718233108643),(1696,9187564030580252786884),(1697,9187564039926839845057),(1698,8634112159975696826495),(1699,4686036004055584088123),(1700,1004412131129745566),(1701,38387453497865138430525490),(1702,70126220762172394527023240),(1703,9445854489602808078513),(1704,5192893617573520432040601749684385),(1705,864788446912536744),(1706,5192893617573557357036902855041192),(1707,8855247873140889280564),(1708,4686036004055584088119),(1709,9371954898027645567028),(1710,873787398823288983),(1711,810731503931269172),(1712,77380144655277889710039200),(1713,7674750867053080813721),(1714,77380144848943669944123561),(1715,72845197051658138817970329),(1716,8634112153374935605300),(1717,8080592741425252483229),(1718,119860459299015),(1719,1139547610694770881),(1720,1153060608600137909),(1721,860289794953273506),(1722,1148547663123792063),(1723,15101239468),(1724,869298094323507353),(1725,1067454278904684692),(1726,1135012671898730668),(1727,1135012671898730661),(1728,563016478237351992),(1729,563016478237351991),(1730,9372026958920352137279),(1731,140202699612334),(1732,1067456477927940244),(1733,9445872488607349317780),(1734,76170185867533629189955737),(1735,71334150498142738969821340),(1736,4464553463685533098037),(1737,120410818838684),(1738,14698586284),(1739,107605761603952953134563373),(1740,7121262960503405092949),(1741,32946032777861764011687964),(1742,132507192090782),(1743,42208100612816657890216011504041050180),(1744,945824577541351404649922805790),(1745,105561236906025),(1746,105564391546937),(1747,139102516650171),(1748,1153060609002741947),(1749,1148557009375371451),(1750,139101912670395),(1751,112163139592379),(1752,65893504672012992762839186),(1753,8634112120936322236466),(1754,206720266608705),(1755,9150593954847466356872),(1756,15704399981),(1757,131956831412335),(1758,1085497818096607445),(1759,1139547610694721729),(1760,139102516650165),(1761,1153060608667197621),(1762,1139539911093215405),(1763,230905830973493),(1764,623994323982931536294291259556),(1765,846777897163399321),(1766,1067457577909444781),(1767,14093884488297558319163),(1768,1080961229026295973),(1769,9408924972110560370878),(1770,633898146676441610717519790248),(1771,927847638929694894),(1772,9371783728248738258997),(1773,869298094726373530),(1774,7010591510957521100953),(1775,58337459986447837458366600),(1776,1144046259231162536),(1777,940910601334190783687191593080),(1778,6936804533563641110676),(1779,9335011869184880877721),(1780,7527140877968797434009),(1781,72846303896839356083912840),(1782,8892344075503913148569),(1783,10920765254751643549704),(1784,72846562340426815028764842),(1785,9408924974309382127772),(1786,1720477320760639553),(1787,15034122392),(1788,195729177788484),(1789,554648220545602854194234163336),(1790,64080005230591513344573586),(1791,1062978718233223341),(1792,1148531167496429726),(1793,9298023806541174374463),(1794,71333744647247422305935524),(1795,76170960522688434302558316),(1796,74962256307203669542961260),(1797,959372836119945369),(1798,1135030261601239161),(1799,1117013118406926531),(1800,5111781309110353309970866180227132),(1801,107603032057855374236033092),(1802,127248076626593098325008452),(1803,869298094457921700),(1804,918840439138066596),(1805,1612349146919657510),(1806,77077507286426321207722147),(1807,13135216819544397938756),(1808,113949892610832177403240516),(1809,1144050659827368009),(1810,16644833480),(1811,76776087713450685401202812),(1812,102265185853589),(1813,126452360929387),(1814,13422764117),(1815,76473450493255290950525101),(1816,72846562344933714600403120),(1817,1720480623255085166),(1818,129758144225455),(1819,1117015867185995971),(1820,1121524412468011156),(1821,13873095563299326509177),(1822,206721072300153),(1823,7084387463658375430199),(1825,628949711471168442560769491038),(1826,14130777976444977340457),(1827,1693459025222631545),(1828,138554573144173),(1829,720660063086247993),(1830,140201558532283),(1831,7600900822769125843102),(1832,68009198625297740562899080),(1833,8486367067297953923135),(1834,4464621031424040296501),(1835,210564597424183),(1836,1135019818925662394),(1837,128107333427397),(1838,93096586134132991183880316),(1839,1053958874460004458),(1840,9372081032906099441784),(1841,837753100084879418),(1842,1711499815500619836),(1843,6862751804753579638849),(1844,873787398487720084),(1845,13135225826743652696132),(1846,5152326321881675633140641840980141),(1847,5111781307900025429691104012099678),(1848,76775054641739362137866324),(1849,1008922877246775354),(1850,1144050659827368021),(1851,1144050659828072574),(1852,15034122440),(1853,986394983572717723),(1854,8080547705979137245346),(1855,1049461872507076805),(1856,846776247090618516),(1857,66196215769284165007417492),(1858,9298212981914779746415),(1859,1117025214377287904),(1860,13873095594086592053374),(1861,115461049885357058189426750),(1862,864791195288543289),(1863,1080966177231274111),(1864,918840439003709588),(1865,1715977023359615097),(1866,1711473424000778365),(1867,544994935116955704),(1868,14094393464882962882654),(1869,1053962722549948575),(1870,206716306726967),(1871,918837140468826260),(1872,75263454537274165730443410),(1873,105015843971218),(1874,15385719596536963022916),(1875,72544183072858346055737412),(1876,75264524673640661775818925),(1877,15704498285),(1878,8892380094404589273257),(1879,918840439205175444),(1880,623994323982580218134927015984),(1881,93095774477390448622878779),(1882,1135039063196975172),(1883,128658296529007),(1884,886420080894709274208111444020),(1885,136354140430536),(1886,864790092890742843),(1887,1121524412467937428),(1888,4685981958109330333737),(1889,623994323835375601401323315324),(1890,9187528007831352942740),(1891,7748766872050261587590893558546460),(1892,1058450378587398298),(1893,8486367065098930667583),(1894,842268249215500451),(1895,74962034712087604405026876),(1896,8633941017688607113279),(1897,76171477274750962639601724),(1898,628949710917721061262726512708),(1899,71938207566063035659657379),(1900,115461049714214774791528542),(1901,855787295844196525),(1902,855787295844212909),(1903,855787295844212911),(1904,71938096854073946102120617),(1905,8707732500335073534116),(1906,954862088324022309),(1908,918840439607877802),(1909,10201243721),(1910,13423018069),(1911,633893007081312119729664778392),(1912,77378373754336014912389295),(1913,77380439803184168775884975),(1914,76171182126845783756750916),(1915,1121524415354011817),(1916,123710025195694),(1917,1121502422705283236),(1918,855786745148760218),(1919,1004423127118627003),(1920,74962108728771123162554565),(1921,74962108737783820243919045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438192,get4 s2438192 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438192 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f2c4a98a6b12a9 0x159420b85770b1a 0x163678089971e06 0x163429e8f01132d) (w 0x163e2d489068b1b 0x271c0ea81fb1d7e 0x365428485db0652 0x12842ec84350a72)) (q (w 0xcd43f645918b1a 0x16a412f820d1c4e 0x79471c8d9f02ca 0x105c5dd85911976) (w 0x173c2998565035e 0x1424194800d0bb6 0x10d429c85431b2a 0x1b0c2c684a10bb2))) (q (q (w 0x1d1c02b41658b1a 0x175477a8bca83cb 0x14e477c843500b6 0x14c42b284a1082e) (w 0x15a2c8c1650b1a 0x14c44d2860303aa 0x14cc0d781e48fdb 0x2ef43f6838a83cb)) (q (w 0x10a40b28565082e 0x7962c88d9503ca 0xe2e1fd86db07e9 0x7962c686c503c9) (w 0x177c2ea8d371c85 0x16445dd81e5086a 0x5942c685650942 0x164639289d083cb)))) (q (q (q (w 0x1e5205ac0b50e0d 0x16443f6c0b50daa 0x177c2ea8d370e8e 0x14f42a18bbb086a) (w 0x12840d781e51076 0x5960b2858d0a66 0x5920f2caa91245 0xcba0b2c58d0d86)) (q (w 0x278c5a2432f9b5e 0x24ac48089150296 0x52e4be88cd130a 0x18122c6c4a10869) (w 0x176421a45d583fa 0x2eee29a874693a3 0x3a5decd950c0a 0xcb419580c703a2))) (q (q (w 0x12840d780571b5e 0x34de29c8e371b2a 0x2ef66ca81d51779 0x74419583351c21) (w 0x2ef43a380c7001e 0x105c02b8abf1d5a 0x150c6ca84a1035e 0x2afe29c8e371a6e)) (q (w 0x15c5decbbd13a5 0x105c55f85e10852 0x133a55fc543035e 0x1a9e33887110d4e) (w 0x1c1c74a8a851c65 0x4041c582991c4e 0x1a6c0fe81fb0076 0x16c6ff863f0cce))))) (q (q (q (q (w 0x14240d789a5138e 0xca429c85431b2a 0x59429b84a10bb6 0xe2e55f85d90ee2) (w 0xfec1fb830516d1 0x1c1e397825f1b5e 0x1c1c4d2cd4512b5 0x1b1c66447078d8e)) (q (w 0x1a0c0528ea91daa 0xdc01a81011cfe 0xe2c3838d2f0192 0x15140d784170a6e) (w 0x14e42a18d950a12 0x17642ed801d0ee2 0x59425083290016 0x105c5de4329957e))) (q (q (w 0xe2e1948543035e 0x32401b832713a5 0x15c00584110a6e 0x150c2a284170716) (w 0x2afc36181650652 0xe2e2718a128653 0x1c1e46f8aa71245 0x2a1645e817311dd)) (q (w 0x246a55fc3611d41 0x3e64ac890701f2 0x254c47881731c35 0x31ea5b4c8bf12a2) (w 0x1b542774bbd97a2 0x2f467108c4289df 0x3b4c493834911c5 0x1b3a5e8c95917a2)))) (q (q (q (w 0xd8419581fb0c3e 0x2c0d7841717a2 0x34ac29f802d1bfe 0x17741bd843302ca) (w 0x2f4619484a1086a 0x396c5e88ded0799 0x274c19481651a56 0xb41bd84171bfe)) (q (w 0xca40b28d2b0a7e 0x3e453749d38942 0x3e65e585dd0e66 0x178c39b8a950799) (w 0x2ee419340f981f2 0xdc080859901f2 0x105c4e98d2f0192 0x2c21a84611cb6))) (q (q (w 0x34ac29f837b0a6e 0x1284194843302ca 0xec339871081f3 0x2a22353c6a70e36) (w 0x37f242cc6cb10b2 0xb442c836102c2 0xecc1e648599676 0x1a9c2f1885913a7)) (q (w 0x396c20b80c51bfe 0xb41bd85370016 0x34ac65180f90a7e 0x1284194843302ca) (w 0x392c1e646a7835e 0x28bc4408a4b0da6 0x25644e089071236 0x4042cc871b0e3e)))))) (q (q (q (q (q (w 0x3e43538d2f0192 0x105c69585370a7e 0x118472d837b02ca 0x1284219800b086a) (w 0x8ec75840f98652 0x20d42df816b0472 0x2f2c7528269091e 0x123e2ae8e491676)) (q (w 0x123c3988ef30bc9 0x1574267803b039a 0x14fc062802d1bfe 0x6bc20b8d2b0a6e) (w 0x396c1bd8ca302ca 0x3e42ef89d10866 0x123e19484a1086a 0x2bac1348be30551))) (q (q (w 0x1b6c3988bcb056a 0x404193818b0b32 0x34bc0648037006a 0x105c69585370a7e) (w 0x396c1bd8165035e 0x2744219800d0016 0x128421a80f90bbe 0x3e4361848f0652)) (q (w 0x123e1948b3701f3 0x42436d80ab1bed 0x31436386f1026a 0x152441d846106ca) (w 0x14f42c8837b0a6e 0x128421a848f01f2 0x1fb2267c1650652 0x133c0648037064e)))) (q (q (q (w 0x14dc29e85490016 0x10cc2ef89d106f6 0x59419484a1086a 0x1b0c07c848f0b22) (w 0x2f0c44040f9891e 0x37fc4a98e490dc2 0x34ac4ac853f005a 0x105c1bd84350ba2)) (q (w 0xc9e25080f902ca 0xc9c07c85391d0d 0x38942eb8ea68653 0xca43668dff1512) (w 0x365428487e3082e 0x3e42508539035e 0xc9c6ca8bbb064e 0x8741e641af835e))) (q (q (w 0x175c2cc87371bc2 0x10d469584610ba2 0x3240808e0f1cb6 0x14dc0708d2f0016) (w 0x6bc02b84a10822 0x2cda02bc0f902ca 0x14da02bc0570a86 0x15a0b2c03b018a)) (q (w 0x3e436280f90d92 0x6be6e3898280af 0x6bc60c8dc712f5 0x6be74586f91ad2) (w 0x6ba10ec1510059 0x310c4348a4b142e 0xc9e0158d32835f 0x3652194c47d0075))))) (q (q (q (q (w 0x1edc126448f840e 0x1d1c6ca44cf8ede 0x11fc33385fe8bcb 0x19d629d86748d4f) (w 0x37a239bce3516fd 0x2dc476647b785ee 0x26cc00747ed86b2 0x3b424b856290b3)) (q (w 0xcb429b8d950cea 0x26224d9c0c70e8e 0x1be24e0c98315f6 0x19c435a49d1950e) (w 0x19cc12c823894df 0x2a261ac8dcc950f 0x3b2a575c2690df1 0x1bec37b8d850c92))) (q (q (w 0x1be40df8b2896e3 0x1f6e3ed888f063e 0x2dfe46b82bf11dd 0x265c5dcc9a11479) (w 0x2f0e041800e9777 0x243e48789b911f5 0x2f2e4828b251231 0x2f4616d82dd112d)) (q (w 0x2e9e6608e59174d 0x289c3838aad1885 0x27aa556cc4310d6 0x201c201821908e6) (w 0xa3c2d986110f62 0x19f443e84b50c23 0x2b345d68313071e 0x39bc74288e51592)))) (q (q (q (w 0x260c70189291196 0x20f44f08aad12f6 0x310c435887114aa 0x6be59d8521035e) (w 0xcaa556c15519c9 0x13ac6f64be3874e 0x330628785729947 0x12d407f805514f5)) (q (w 0x21f446c4a7b9832 0x332659d860f117e 0x9340d1851d0029 0x1dac3b387bd0ec2) (w 0x100c3fa84249a67 0x295c2de86f9051e 0x21a450b887113c2 0x33244a944038da6))) (q (q (w 0x285c53d8acc8feb 0x21a40b8817313c2 0x1b4c52b8a1510e2 0x232c74288e505aa) (w 0xf4c3fa897b1306 0x55430841af835e 0x87c25a805510fa 0x31940bc40558cfa)) (q (w 0x2b043b187a300be 0x22f43b78033071a 0x12d433e80551172 0x86202ac21f01fe) (w 0x11cc2f785f70c26 0x1f640bcc27d0006 0x2b043d8880718a6 0xa3c61585a70712))))))) (q (q (q (q (q (q (w 0x15445988d311ae 0x29545fd8b3b0a42 0x12d4435883d14b2 0x87c3298bc7159a) (w 0x2b244348a171832 0x150c621887113c2 0x1560d78a99035e 0x86602f83470521)) (q (w 0x2e3202ac05512a1 0x3fc1478c3518a6 0x21ac52b86f9096a 0x16f42df8869142e) (w 0x1b4c43889e10b4e 0x27843d58c6b05aa 0x29542d9841d10e2 0x55416a86d310d6))) (q (q (w 0x3cc1a383d884fb 0x210c423876f0ed6 0x532308c1f30c4a 0x189400f8d9704e2) (w 0x53616a876f1086 0x19740a683910c21 0x21a450b8a5904fa 0x1eac63588750eb6)) (q (w 0x21f4248887113c2 0x21ac52a85b3083a 0x5360aa82d50da6 0x17c65b87430519) (w 0x189442188470ed6 0x79c41d427d85aa 0x12444a1841d04fa 0x295452c85b30a86)))) (q (q (q (w 0x55416a86d310d6 0x15446f88c510fa 0x2cec34281af0dbe 0x6be0978a2280ab) (w 0x5e640387b102f1 0xc6461a840913d5 0x102c21e427b84f6 0x714630427d896a)) (q (w 0x1f62011c1790046 0x20041d0827d04f6 0x5c401987730fca 0x3fc25a883d02e6) (w 0x9f401187d882f3 0x5e43d88801164a 0x5c4329828f0ee6 0x12d441e816f02e6))) (q (q (w 0x285c5668c1901fe 0x21ac438886913c2 0x14843698a1514ae 0x2562011c65304fe) (w 0x2b240cb817999ca 0x102418c85f684f7 0xe8413e843d0eee 0xcc3b987e51002)) (q (w 0x1ffa13ec4b501fe 0x102421e8473100e 0x9f410d89eb18be 0x2aa44ac427d896a) (w 0x27b413e428f944e 0x306413d882913b2 0xa3c41a888d159a 0x194c59d844b0a42))))) (q (q (q (q (w 0x5e213dc2c905b6 0x1d544478197105a 0x5e613d86530dee 0xb6c0bc8a991235) (w 0x22fc59d844b0046 0x2582011c0550bce 0x8c4a840558962 0xa9407e8cc08047)) (q (w 0x18842d740fd82e6 0x10f42e041798846 0x206a0cbc00502de 0x30b407a427b83e6) (w 0x9f60fd8d1481eb 0xa9620b8af301f1 0x19d2011c02312a5 0x54433a43198c56))) (q (q (w 0x18fc6e389190e66 0x270c2d986090806 0x235c77282d510fa 0x292c275859b0896) (w 0x341c4358a55144e 0x21a450b887113c2 0x16f425a85728813 0x278468386f501fe)) (q (w 0x166c4348a1710e2 0x312c5c687488817 0x1d9c20e87ff032e 0x2e4c2d987650ec6) (w 0x21c44f08a2702aa 0x21ac52a81791962 0x28fc22588d90b36 0x285c29085870816)))) (q (q (q (w 0x10264ac840910d2 0x30b22fbca271385 0x3a308c86b144e 0x754638867d938e) (w 0x16c430489070cea 0xc21e85c1032a 0x312c3ec8775007a 0x1d8c19c87ff032e)) (q (w 0x30b41ee83d90eca 0x32c42cd8a270896 0x754016400394aa 0x19d43158150807b) (w 0x246a0a8c4eb0e66 0x26fc29080fd0006 0x278443a875b10d2 0x368c0a8886b10e2))) (q (q (w 0x18fc2b980f302a2 0x148420586f9147e 0x21c44f08d070b0e 0x21ac2fb8869142e) (w 0x295413d40039276 0x3f643a875b10d6 0x7540b1867b0531 0xd841958b6b065a)) (q (w 0x2d7a0cac3831c06 0x25620cbc1710cbe 0x8c204827f0006 0x49c01d40038bce) (w 0x1664333866904f7 0x38f4275873302a2 0x8c2f380030813 0x30b43b240038aca)))))) (q (q (q (q (q (w 0x15ac2b689ad0817 0x22fc00189948ae7 0x85410f819a8007 0x254210acc750df2) (w 0x371441d40038006 0x87e1c183891212 0x87a3a1ca99123d 0x2a6448c421f8a1e)) (q (w 0x1fd668188bc8eeb 0x3d2001cb370005 0x239207aca270bee 0x3d40a6c195029a) (w 0x285c2f48a710df6 0x65c2cd886b10d2 0x1a141e9887113c2 0x3f207ac6d30a76))) (q (q (w 0x1a1407a8cb1029a 0x21ac52a853b0bd2 0x3d61e9859b0da6 0x1d1c0ea80c70cf9) (w 0x33c5cc802d18e2 0xe0c1c889ad0eca 0x295c53886fb0c7e 0x252448285f71962)) (q (w 0x21ac52a853b01ea 0x305c43889e1032e 0x3d63698869142e 0xcb419580bf0079) (w 0x246a0a6c361007b 0x295c0a8c63f02a2 0x8c2f3800301ea 0x8765cc821c81eb)))) (q (q (q (w 0x21a450b81510ded 0x27f41fc41518812 0xec09783af0813 0x1ccc1e688f111b2) (w 0x97c33a47ff9236 0x15e42ba87fe9087 0xb6c16482d502a2 0x179c29d80f5056e)) (q (w 0x3d64cb80030046 0x1bea0a8c341183d 0x32c41a08a71183e 0x295451385f7142e) (w 0x22fa3ffc86b10d2 0x37141b340f581ea 0x87c37d4367807a 0x1d0e2878742843f))) (q (q (w 0x33ec4348a17043d 0xe0c1b3421f8e86 0x21a44828a170df6 0xcc21b3ccfb1492) (w 0xd9c3ba47438a6a 0x16f210fc547043e 0x124442443678956 0xa2456b8a0f068e)) (q (w 0x33ec4358a5514b2 0x1dd62cd887d05b6 0x14f43fa853d043d 0x2544001802301ea) (w 0x7543a186028007 0x75430040f59b2a 0x1be431f8d95043f 0x236a3a1c0230006))))) (q (q (q (q (w 0x100c2b98a0f02aa 0xd844ac8cb10bee 0x1d0c1c186f5007a 0xc29c84fd0896) (w 0x295451385e70046 0x27840cb859b10d6 0xf2201c2db10e2 0x15cc48447438706)) (q (w 0x383451385f7145e 0x21c44f0819710d6 0x371c46847f59342 0x3f43fa85a91c4e) (w 0x38ca07ec2db1496 0x14e420180fd0dea 0x227a07ec0570006 0x234c4d084038a3a))) (q (q (w 0x15b44d687651726 0x247c65885f70ad6 0xc29c80fd1252 0x21ac52a8a2700ae) (w 0x3f643889e1032e 0x1be207acdaf01e9 0x36bc07a863f0e86 0x1fd628e889c8e87)) (q (w 0x15b44d687650682 0x28fc51385f7129e 0x26846ca81e712b2 0x21c44f0819710d6) (w 0x32c45c98c46908f 0x16a471388d11212 0x295451386f9108e 0x5441d0484790d6)))) (q (q (q (w 0x12d407f80330fca 0x2bbc4ac8cb10bee 0x1d0c42386f50b7a 0x27840cb80fd07a6) (w 0x21ac4388a55144e 0x166c01180030a72 0xe0c1fb40fd80ae 0x18fc34b869b0df2)) (q (w 0x356a07acdaf01ea 0xb5448d80f51776 0x3f467d86d3056e 0x15c01180030a72) (w 0xb545dd88d881eb 0x3d44478a4b0da6 0x22fc02b80030a72 0x3f63158d9481eb))) (q (q (w 0x2544011800301ea 0x2df207ac0030a82 0xe866ca86e503aa 0x1a5e52487f51211) (w 0x32c434b81511205 0xe0c0ca814d0bee 0x289c50b8a710df6 0x546435886914aa)) (q (w 0x54467d8403123d 0x32c420541519342 0x6565138a550bee 0x90462c881f00c1) (w 0xf43128335003e 0x283c3ba849104e2 0x244c4728bad10fa 0x1df440c819512e2)))))))) (q (q (q (q (q (q (q (w 0x166c2f48391135a 0x1bec1c18a5914aa 0x1ef43b08c40803f 0x270c19d8d32832b) (w 0x234c49481551726 0x285c3ad801f123e 0x197432f8a270f56 0x21ac438886910ea)) (q (w 0x16a46218bfb178e 0x7e27e844b02a2 0x310c4598a4b1b8d 0x22e428e88971342) (w 0x7e00f88cb1182 0x2eea0a8c7ff0fe9 0x36bc01e424180ae 0x100a205c9090807))) (q (q (w 0x540d146258a82 0x1dac0ca87668d2f 0x32c40a88b930122 0x29543d58a270bee) (w 0x21c44f0819710d6 0x34e44688e2705aa 0x1bec1c1840b0c4a 0xf4c2258869142e)) (q (w 0x16a43428541003e 0x1b4c16a88d882a3 0x15c29c824102a2 0x179c011800301ea) (w 0x268428e889682a3 0x1bec1c18624832b 0x2fe41d3803c8483 0x36bc120888f1496)))) (q (q (q (w 0x23040ca85a9116e 0x15c29c801f02a2 0x8c001854101ea 0x229a00fc6850bce) (w 0x25a402b89a10a3a 0x1bec1c183a082a3 0x21ac4348a27142e 0x237448582d50da6)) (q (w 0x230c4bd81510b52 0x8c0018539003e 0x8c00180fd01ea 0x1fc2001c0030a86) (w 0x5e200fccb11352 0x162a011c6211542 0x3d64d684db0232 0x5461dd83b90075))) (q (q (w 0x5e665886231541 0x2ee2001c00312ad 0x3142f241958a72 0x9021d0c03b0483) (w 0x194c58342418226 0x3d640780f48817 0x162e0ea81610419 0x162a312ce2d1275)) (q (w 0xb22c5c35f04ba 0x11ec302469b9ad6 0x11ec663469b8d36 0x1d0e2ee86248deb) (w 0x120441347758006 0xc0409783fe8efb 0x56c0e9820c8fe3 0x1ffe2ee8e248feb))))) (q (q (q (q (w 0xe3ba85390006 0x21a3bac7331441 0x2066353803b0cd2 0x162a40fc35f1949) (w 0xc4ab458b8c56 0x1ccc4fe83f68007 0x254a423c26105ea 0x9b446c440b8816)) (q (w 0xb441eb489d920e 0x5840d94909866e 0x12243ec491f85ea 0xfea244ca5514b2) (w 0x2fc24b8cdaf0752 0x35424cacb990cd2 0x273a4d4c2590cd2 0x9b442d49eb83fa))) (q (q (w 0x29ee117832c9493 0xaec61584891069 0x2a86135859b02aa 0x1a6a560c11318d1) (w 0x1bd234dc1630286 0x35ec07c46f58c52 0xe001895a959b 0x2b5e28e89a11161)) (q (w 0x2562022c04500c1 0x2522030c955062e 0xa52579c945062e 0x182071c0e301ca) (w 0x2542001c9510006 0xafc55b40e580c2 0x2cde0bf8dde960f 0x1b44d08acd1b29)))) (q (q (q (w 0xe001895a959b 0x2e7a5bec8271b29 0x2e3617d80690256 0xc58d853d0005) (w 0x1e6e405879a8007 0x25164b6850f1289 0x2e6c30284c70d01 0x2ee63178267049e)) (q (w 0x214c2de8b630d0d 0x27fc4148a55140a 0x23a22dec59b0c92 0x2a3e5ab8903151e) (w 0x2f1e46c8b131235 0x2fc610382030365 0x30225fdc5491379 0x223c37e4c09981e))) (q (q (w 0x8b40a28190981f 0x20b459981b2845b 0x28cc447816b0476 0x2cce3058e990eaa) (w 0x20ec375825b07ed 0x151c6d686f0986b 0x311e0ea8ce69883 0x124c27884c10bfd)) (q (w 0x314e6af88d69897 0x22a645485171285 0x166c4ff83790b5d 0x317e40587bc98b3) (w 0xde2601cc030879 0x84c344437980b2 0x278442b864d16be 0x1ad427586248427)))))) (q (q (q (q (q (w 0x1994300867503f2 0x318600183190e36 0x241a634c6cb11dd 0x31844cb4c6b945e) (w 0xedc2c0871098c3 0x2a1e1da8a8698eb 0x3f402b819518c1 0x199410f40fd98c2)) (q (w 0x13ac21541958006 0x10ae19386650e36 0x2b4a630c0030bce 0x9c3328b9b03fa) (w 0xf2630c00318c2 0x1a9c2ff8e4d092e 0xc33a8baf0cca 0x318441d80fd18c2))) (q (q (w 0x32de74a84be975f 0x21ac5138cc18d96 0x3f45d780031886 0xf25d7cc611076) (w 0x17fc6f9847b06b6 0xc33283ad032a 0x35cc1e2871088f7 0x199463a88190c02)) (q (w 0x11ec54c842b0e3a 0x1d0c00185e7175e 0x35d43538c9a878b 0x37ca215c6650e22) (w 0x13b223dc0290056 0x3652215c42b0afe 0x33020cac3c5032a 0x289c0ca80030e2a)))) (q (q (q (w 0x3f42ee8c4310d6 0x2066001871b1c4a 0x2ebe001871b1c49 0x1ad421585dd196d) (w 0x365443581f9144e 0x18044cc86d30a72 0xf1407e85430d96 0xc40c847b0cca)) (q (w 0xed401d40fd832a 0x217c63a8711032b 0x151410e842b09c2 0x1c7423d86650a72) (w 0x3f607e83c50006 0x2e642a28675132d 0x1b8a07ec0fd0c56 0x1b2c25f421d9d7a))) (q (q (w 0xefc5f5800e878b 0x15c38d8bba8857 0x2684621447b8d3e 0x1a7e4378e250bba) (w 0x128c0368d7b0c75 0x206643782b701f2 0x3f44358a270551 0x1a7c40c8c4298c3)) (q (w 0x38942ee8c610da6 0x14e44cb895901fa 0x292c71e469f8c4a 0x17741e282a91102) (w 0xf1607e80030d3e 0xe433883c70e21 0x2c6c1e2469f806e 0x248a1e2c3c50a7a))))) (q (q (q (q (w 0x20664c188df0ea6 0x318649183491d9d 0x21aa64dc98311be 0x326c147cc43051e) (w 0x2ebc2ee8c9b8d96 0x11ec00180fd0e2a 0x14cc2f2447b8006 0x150c07e8c9a8bcb)) (q (w 0x189475d85dd0006 0x18cc1b28ad2975f 0x206264dc0031076 0x310c4358c9b051e) (w 0xf1407e8baf0bba 0x36541048e9e851f 0x2eec03680f90946 0x14e41e2828f10de))) (q (q (w 0x20661b9883a878b 0x1d0a07ec0fd12a5 0x3a4c55443c5878a 0xa3c40c83c512b2) (w 0x3f400186cb08f6 0x289c55480fc851f 0x2fe207ec54312b2 0x21bc15b8acd0d96)) (q (w 0xc07e886b0da6 0x265c07ec5390ffe 0x189427589d2878b 0xa3c1e2857701fa) (w 0x1a9a07ec9570006 0xcfc66c428f9732 0x11fc5be43c584e6 0x20ec3198ca688f7)))) (q (q (q (w 0x1d0e24b85368d4f 0x3a3ffc1010075 0x2b0a5bec3c11366 0x1c425d7cb4513c6) (w 0x343a64dc673076a 0x19dc2ff4ca794ea 0x218a660c47f0006 0x19dc23f8cc1094a)) (q (w 0x21ba660c0fd0006 0x5141064cc7999e 0x5240d983ef10b2 0x27fc00b8cc700ca) (w 0x1b4c43782b70a16 0x96c01b882d1496 0x9243fc837e828b 0x17c43448ccb0382))) (q (q (w 0x262448989830c82 0x20fc42a88810dc2 0x365475a81e7028a 0x392431a844b0326) (w 0x254439f83d309fa 0x51629c8b3b0d96 0x706232801710dd 0x17842f181450005)) (q (w 0x3f4660863500ae 0x2b723fcc997028b 0xf3457d8add802e 0x2ba44aa895312a2) (w 0xf32664c2a91102 0x33244ac4ccf9ac6 0x330431a80570bc6 0x1fe426f871f028a))))))) (q (q (q (q (q (q (w 0x51600180fd0bc2 0x1b2c1f183e7198d 0x7021f1c73f076e 0x3e20e0c54109e2) (w 0x20b469643e79662 0x3e430483e71102 0x120422481c1082e 0x11220e0cd95104e)) (q (w 0x82c0fe8465138e 0x48c05683f50a12 0x13c44378301002e 0xec6ca854104b6) (w 0xfd20e0c1c10cf2 0x7044a843e784b6 0x17840a2873f07c6 0x256400180fd0bc6))) (q (q (w 0xafc47841458a72 0x2eec1f1c8d90383 0x6b414947f98da6 0x1b2c43687f89663) (w 0x18d402b8e490006 0x14e44ac80fd028a 0xbd47574145932e 0x317e62f82489983)) (q (w 0x34c430b83391249 0x21ac51386e10dca 0x41408780aa998f 0x33247008cd69993) (w 0x273c0fe837c99b3 0xa4c0b08674939f 0xadc4cc8b8d139e 0x1b2c66386d31c8e)))) (q (q (q (w 0x1c7c07e85e10bc6 0x23c25c6c003028a 0x2e32681c91b1d3a 0x2d1a380c0030e02) (w 0x340a5a3c86b144e 0x3f43808b470d96 0x256400181450e3e 0x1c0623f8862828b)) (q (w 0x15c4408a4b0ff1 0x2d1e31a8e490dc2 0x15045a386770e01 0x2e361db803a8e03) (w 0x2b344cc4d03876a 0x26663698e47056e 0x5143888d03198e 0xc07e86cb0e02))) (q (q (w 0x343e07e8cc6959b 0x329c17a8b3107ed 0x289c68786e5066a 0x1c2c0a285e310d6) (w 0x2cc600180fd159a 0x48c1fc820b0c79 0x21bc15b80f90946 0x2cc436987f91332)) (q (w 0x1c040a286790076 0x2b3438580fd0d96 0x1b2c07e8b470006 0x3e64ac89970006) (w 0xe426f89d3078d 0x178407c8539006e 0x514365871101fa 0x31d40ca43c78006))))) (q (q (q (q (w 0x2fc41494195998e 0x29840168bc702c2 0x3364664812b025e 0xf3415b853b002e) (w 0x1c441e381950da6 0x51407c85390bc6 0x65600180fd0bc2 0x132c31a8057199d)) (q (w 0xf1e29c86770982 0x1b82380c2371719 0x96c57047f99c92 0x19e401d81270cea) (w 0x289c66387010ff2 0x5846e4470190d6 0x19e4118822b17e2 0x4ac5e3803b005a))) (q (q (w 0xadc5e48cd7025e 0x2c345af47f98da6 0xcd40b586e510df 0x56c0e98dfd028e) (w 0x12c20a800f00ea 0x2ac013845d08b6 0x19fc33a8599015a 0x1b2c3fc8035024a)) (q (w 0xf3415b853b002e 0xf1c38086d312a2 0x14e42f181950c7e 0x3f42f0814501f2) (w 0x209a025c9590006 0x168c5e640f988fe 0x65658a88d8828b 0x13e027874315a9)))) (q (q (q (w 0xf1e01b80350cfd 0x226a22ecb1b0095 0x178647a88ef0a22 0xf6410880f11415) (w 0x14f422e40f187ae 0x32429b404b8096 0x117601b800b08fa 0x11f64a8864112a9)) (q (w 0x23e233fc9551996 0x4d2380c923058a 0x2d1446340db81b6 0x12123fcc92511f6) (w 0x13543464925898e 0x12c4ab468d884a 0xde602f83788097 0x31d23eec7dd0a6d))) (q (q (w 0x4142cc4999878e 0x282e2ec8e7893a7 0x2b364a186531295 0x2b5649a86531271) (w 0x254a570cd6911cd 0x1f72586c95b0ca6 0x10847094b158986 0x2cc6505804a9637)) (q (w 0x2ac66b810f07f1 0x3bac49d4b47825e 0x2d1c5e4c92f171b 0x7417c89fd0d8e) (w 0x14fc03a4bcd8e5a 0x4bc05580ad0106 0xbb42ec85db003a 0xb4e1698ae697e3)))))) (q (q (q (q (q (w 0x228c46c826d067e 0x176c5f888bf1276 0x43c3554bf18b36 0x4bc055859919ae) (w 0x17642ed801d060a 0x2fc45c686ab8e5a 0x14ec2ed8bcd125e 0x2e36483804b0bb2)) (q (w 0x2d745008c2d1389 0x188452a8a01944e 0x2d1473384390f9e 0x246c4788421175e) (w 0x24bc2cd88bf1276 0x2cc42ec86c7171a 0x2cc6483804b0bb6 0x2364166826d15cd))) (q (q (w 0x3b125c6c8bf1236 0x146c4514baf80da 0x16a45d7894f179b 0x2cc429c86c30bb6) (w 0x176449789070096 0xbfc4fc4b318096 0x29345a249f980da 0x246c47888a305b2)) (q (w 0x256216cc94f117e 0x348c03089511662 0xc5c4ad4a4d8096 0x1b1c0254b3192aa) (w 0x8041018298975f 0x236046805097e3 0x231c47d8e45121d 0x19044c248fb92fe)))) (q (q (q (w 0x1844ad490f84d2 0x26445d685bc92ff 0x73c1338cf48b7b 0xaec43341cf96e6) (w 0x2936526895090cf 0x23c240cc7211031 0x246c45f895b1d82 0x35bc4aa86c7194f)) (q (w 0x33660258a4d1032 0x2b6a444c60b1111 0x9a447d4adb8c16 0x18e267ac98b11f7) (w 0x343e40c872505f2 0x33645d78cf5194e 0x25440258a4d1032 0x2934025853d1dee))) (q (q (w 0x329e2d4890a975f 0x182459d826919b5 0x1a142c887251822 0x3bdc5d7858e9823) (w 0x4145304baf8096 0x2eba66cc3ff07a2 0x12c3618a4d0a7a 0x2c49285368097)) (q (w 0x22fc2388952924b 0x228a238c8d91236 0x24ec4a7891b047a 0x150c025423d920e) (w 0xdac636404b949a 0x2ebe17c86dc949b 0x16a47314c6d8096 0xc144a78cf59ce2))))) (q (q (q (q (w 0x31b60258c6d0dba 0x1ae2573c33f15cd 0x2e642b18d15893a 0x3b407383fe9a67) (w 0x9841818d331a6f 0x1b72636c04b18da 0x129468a4d338096 0x345469b85629a2b)) (q (w 0x25ac55088f49a6f 0x24fc4b988db1182 0xc0c1828ca719ea 0x1b1c6368d3305f2) (w 0x256416c895a9183 0xb9c178858e85b3 0x16a417f82d885e3 0xb641838df685b3))) (q (q (w 0x1b74178890712a2 0x98a16cc04b1182 0x181434186b30356 0xd40808c950156) (w 0x1f7429b8e29006e 0x158c2528497093a 0x12c14a829301d6 0x59a0d5c3271afa)) (q (w 0x1ab422481bd001a 0x5c3d0846709c2 0x34ac0d585a91cf2 0xb6439783270096) (w 0xbfc18385a88357 0x6ae6fb89070356 0xb6602680dd00e5 0x371a018c0310495)))) (q (q (q (w 0xb3c02e82f188de 0x11be3c88dc6864f 0x1b0c4a881ab12fd 0xae415e889e8357) (w 0xb4e16988be8ac7 0x23060d5872d1a65 0x1ae435b862b0d05 0xdc01a8cff127f)) (q (w 0x166407386750262 0x27a2636c72d09d6 0x28c3d08469081e 0x27a639684eb1446) (w 0x24ba653c6c318d9 0x12c4518ca70a2a 0x27a45c6892e994f 0xce465382ff060e))) (q (q (w 0x24ec025859b1236 0x25f25c6c1ab1182 0x2e344a84ca78d86 0x2b9c45f4b8d920e) (w 0x241c2cd892f11b2 0xbe4181830f12a2 0x24ec5c682ed1a86 0x6ae0d588c1056e)) (q (w 0x25440d580611a45 0xbb63988c228357 0x31b2460caf31295 0x27a639686dd13d2) (w 0x18120d5c1ab12b1 0x2262573c05b192a 0x1b72579c5630586 0xbfc36e4b8d860e))))))))) (q (q (q (q (q (q (q (q (w 0x28bc3f58caa9847 0x8f611e88d898db 0x1f1c145805d1145 0x23644ad86f9111e) (w 0x1a0c11a81b5056e 0x2e8c19a82070c7e 0x294c12e86f10d62 0x16a449d85491076)) (q (w 0x241c5de88190e42 0xc3c3618a990096 0x13b2655c1ab1032 0x16a267ac6b91746) (w 0x80c67a4cff976a 0x152441d8a530de2 0x33fc4834d2b8a8e 0x1b0c0258cab1a56))) (q (q (w 0x1b1c0d588190e42 0x1782655c1ab0a7a 0x256c3ed87d10542 0x51c007805100f2) (w 0x1b7415b84670352 0x181429a85a9138e 0x2a6403b8907177a 0x112410383350a92)) (q (w 0x14f469582031746 0x271c3548819061e 0x189c378883b03fa 0x14d473440778e42) (w 0x2740508605028e 0x2ed40c786dd08ce 0x19a410386a900ee 0x80c5d184490d62)))) (q (q (q (w 0x7f44e3853d1a56 0x189c39086f11076 0x6ac0258cab0d8e 0x182c66d40778d86) (w 0x30d466c81b4813b 0x8242a383710606 0x6a641d8591040a 0x17864c588fb12ed)) (q (w 0x37823edcb8d0169 0x37dc61187db0352 0x6ac03b86c30096 0x6a60d5853d0d8e) (w 0x6ac0d487231bed 0xe1c25889b08fb7 0x19fc5af8b330572 0x236448d894f11e2))) (q (q (w 0x2ba449d895112a6 0x22344aa883d111e 0x9a45ab88950eb6 0xe1c00b8e78870f) (w 0xc3c5ab888f0f22 0x9a405a83071676 0x1b0c3ed895b120e 0x6a4391872500ee)) (q (w 0xe2411e40b58356 0x2d636380b4847b 0x35121c3c4c308d1 0xbfc4ad829302c2) (w 0x1bb405a87db0d8e 0x6a439286c31076 0xdec30240b58356 0x1fd462581cf08d6))))) (q (q (q (q (w 0x20ec37686eb1772 0x2ed46b785470a92 0x6a618386c7002e 0x163a0e7c23d1235) (w 0x1dc0258df70352 0x1de36181ab016a 0x18c0fd815f0cf9 0x1bb437582950526)) (q (w 0x35c46fb82ff1076 0x39e405a81ab00ee 0xf6a03bc1ab0a7a 0xc0469340b58496) (w 0x8f61058cb48357 0x10c2125c4110929 0x122c4b043db8a12 0x1256368819c8863))) (q (q (w 0x1522c7c27f133d 0x1c7464d40558916 0x1f6e1e98af28cfb 0x35023fac3131779) (w 0x18cc71748fb89d6 0x243e2dc890e92c3 0x10aa48fc25b123d 0x9c4ca442b8cf2)) (q (w 0x267e1358d3a932b 0x1f8a32bc5a30cad 0xea477947e38056 0x16562ca89a895e7) (w 0x2e0a4d4c02b1b15 0xea477846ef8dde 0x1aae35582ec9667 0x2d32527cbc1149d)))) (q (q (q (w 0x243a1b9c72706e6 0xbec6f3490f8d0a 0xdae1b58d7896af 0x37ea377c6ef13ed) (w 0x88465f4b83802e 0xc9e1a483269773 0x2ef630d815713fd 0x2e825e0c07712ad)) (q (w 0x176c3584ba189d6 0x276320809c986b 0x73e13f81cf12b5 0x160c088810716f5) (w 0x39e400b85df17de 0x1b0c2d481cf020f 0x73e4838bc104fe 0x39e42c1c3051395))) (q (q (w 0x12ac6014c9b9bee 0x298c5348687026e 0x25642c886091822 0x2ba45138857032a) (w 0x224427b84f5105a 0x1bdc604888f111a 0x24ec4a789550c92 0x326c361890712b6)) (q (w 0x2f042b2827f039e 0x6565da8932826f 0x4de5ff813712a1 0x2a320e7c2571869) (w 0x12ae39685d909d6 0x256250ec2b71439 0x29a64ad891b0f26 0x272c3048a1d117d)))))) (q (q (q (q (q (w 0xb4a50ec4ab1752 0x228c50e892f1752 0xb4e19f826d0076 0x1d412c83af01d1) (w 0x2b405580830076 0x160c2ed801d19ae 0x1cc4176812f060a 0x287600c8cd281d3)) (q (w 0x29a449d80e905a5 0x15dc2b28b3104fe 0x4dc4ac85790aea 0x1b1c18442d39782) (w 0x14f41694a8d8dba 0x2e3209bc907026e 0x14f44bd42d38bb6 0x4de09b89509663))) (q (q (w 0x4da5bbc30316ed 0x2f064ab813797fe 0x2362534c56514d1 0x1dc3618a691032) (w 0x22fc0838df694d3 0x2dc444787d1168a 0x15944ad891b11e2 0x2f0453486c300ee)) (q (w 0x41e4a889070d8e 0x37da534cd6f1a1d 0x1cbc5d74c038b06 0x29a44bf4a0b9416) (w 0x23643618a0b12ff 0x265c0838bc112a2 0x6e41138190820f 0x124c1c34a0b837a)))) (q (q (q (w 0x2ebe1398c06870f 0x1b1c45f8b4511e1 0x254c3e88669039e 0x1824307888f0e5a) (w 0xec6a38c1700c2 0x15944ad891b12b2 0x1dc2bb85750af2 0x15943c941cf8a7a)) (q (w 0x2cc403b857712fa 0x73e48381cf1242 0x16541ff853b13f9 0x256401d840b04b2) (w 0x1cc42bc856512b6 0x15d4534857705f2 0x352a205c95100ee 0x25fc4a847938b36))) (q (q (w 0x1de03b85770816 0x31ca205c26b08dd 0xa8437c8a3f0092 0xe3415c840b171e) (w 0x285c2888c1b04d6 0x166c440887b0fa2 0x25444a7891b154e 0x2564361895b1276)) (q (w 0x1c84353440b91b2 0x102e36881070816 0x181a237c0e512b5 0x19e40ed842b0902) (w 0x59624081648857 0x3b2401a858116fa 0x31c51c46a7818a 0xf04353442b8856))))) (q (q (q (q (w 0x25fe361846e8d4f 0x2ed46fb4a398816 0x11f449784711663 0x25444aa8953013a) (w 0x253c49d8b3b0e26 0x1c4c6208bfb0816 0x27651c86d1020e 0x20ea0d4c5df0351)) (q (w 0xc1c0dc81bb0402 0x24bc2ef8df7002e 0x25545748a6302d6 0x2bc2238c95112b6) (w 0x1d7c3a0801504e2 0x107410c87650ec6 0x2d4c2d38a0f0346 0x22fc1668155048e))) (q (q (w 0x1f1c5748bbd08e2 0x256c324882d0f52 0x256a0d1c95512a2 0x8664aa895115ea) (w 0x16240d48db90d0d 0x19244a782191bee 0x24bc4aa895112b6 0x68e0d1888f10aa)) (q (w 0x68c45f8a511835 0x256c324893b1472 0x102c4aa8951013a 0x246c49d894f0a1a) (w 0x9ac43f409d91b2 0x22f416688ef150a 0x6a605f83328347 0x20ea10cc74703c1)))) (q (q (q (w 0x39b46e2440b82c2 0x102e20581630412 0x102c238c6d70525 0x1a6a205c3631ae2) (w 0x2fc4de8ea11cda 0xd8c6668c810662 0x25022c4c1dd0012 0x81c673469b9182)) (q (w 0xea3d4c27d02c6 0x230621588558d4e 0x28e633481db1be1 0x2a16031808100a1) (w 0x31419886f506c1 0x28e46f886670076 0x9a437e41dd83ba 0x2bae50b8aea8deb))) (q (q (w 0x1622578c2770e91 0x102e40c840b1032 0x1d6c08d834d0169 0xcc44387650f7a) (w 0x29fc32f8573135a 0xe3437c8a3f171e 0x724017807e816b 0xa9c43f813f0586)) (q (w 0x1afc27a874902ea 0xbe3c287d1071a 0x141c3c8841d0b55 0x1ebc0298149005e) (w 0x1d9c3b18c6f0526 0x2d743728c2d066a 0x223c4468815144e 0x166c3108623016a))))))) (q (q (q (q (q (q (w 0xb0c03f402f862e 0x13dc4d882a710fe 0x16d205ac38d0d7e 0x5c20e8a0b0292) (w 0x9dc13a8df70e92 0x1dcc3c280b50f22 0x1f4450b86f90cbe 0x21ec2b6856b105a)) (q (w 0x1b846ac892f1102 0x162c2ed802f154a 0x253c189819305fa 0x25442cd893b0bd2) (w 0x1fba017c8f1071a 0x1d94443811b069a 0x2e3c53f89ad0ae6 0x143407a40b5871a))) (q (q (w 0x209461685730eca 0x2d44468893144e 0xb04011865d0cbe 0xbc45f801f14a2) (w 0xc5c0ee86c711e2 0x102c4ac80610b36 0x24ec04e86d1020e 0x256c48d894f12a2)) (q (w 0xe0c0df8ccc805f 0x20a44f68aeb13e2 0xb9c14981490b62 0x2d630583630b46) (w 0x2d2460c814915a1 0x2d44788d45071a 0x20641b189550c16 0x246c3688107013a)))) (q (q (q (w 0x254c2d18b0d12b6 0x306a04ec951005e 0x21ec50b86f9071a 0x2c3404e89591552) (w 0x25444ad802f12a6 0x34da017c6c31236 0x1cbc13085db0606 0x2ecc13e409d9532)) (q (w 0x3d613e832a816b 0x321209fc4af0dc9 0x196c5da83ff0756 0x23c455088bf0606) (w 0x20ec49782051912 0x30444a988d90a8e 0x35bc2c88a6906ba 0x41c4aa80610e4a))) (q (q (w 0x254449d802f0da2 0x133a0e4c95b129e 0x2d7c0cb8b8f0cba 0x1e9c41a888d0336) (w 0x5e415d81730912 0x9ac04e88bf02aa 0x24ec1e986c711e2 0x256434289510b36)) (q (w 0x256c01781c91532 0x18ac4e34179929e 0x1ea4007827d02c6 0x2763bc81dd013a) (w 0x2a9416c8583125d 0x254c05a860f0662 0xbe45798295013a 0x5e446c877906ae))))) (q (q (q (q (w 0x7243978a9912b2 0x24ec01786d1020e 0x10d2017c6c312a2 0x82c1c0409d8946) (w 0x1bd45b68ed0816b 0x2ada083c6f51d96 0x2a8449141798572 0x72649088d31172)) (q (w 0x9de15c82c11165 0x25d44bb8adb1185 0x2ba442b8a671242 0x9a4083888f1122) (w 0xa9e69e8536820f 0x1cd45aa81d90df9 0xa846108e3e8703 0x22dc52888e88817))) (q (q (w 0x126c27844f59206 0x3a122b5c46908ce 0x15b637c8c190e0e 0x1bea193c26b064d) (w 0x1c1a2b9ced91d96 0x2b222c4c6e10c1e 0x10841ea4591905e 0x31fa2d5c949126e)) (q (w 0x294447645b584d6 0x1bd64998ad51176 0x1ae4357822b04c5 0x1c1e53d83308dfb) (w 0x6140dd4735817e 0x1ea60c881ba8f0b 0x23923f7cacd1281 0x206646e88e71aae)))) (q (q (q (w 0x59601a803702c9 0x3144d98ec9001d 0xae409f482f82ca 0x8f4198497584d6) (w 0x3ce07983d89363 0x27b645383171155 0x29a6017853d08dd 0x29ee3988305168d)) (q (w 0x25c254cc3051ca1 0x1dc46c425184a2 0x1ada03bc137039e 0xc9c45141378452) (w 0x256449d891b11b2 0x2e343638cb311e2 0xbc534872d0bb6 0x7fc05a8330839f))) (q (q (w 0x25c617e86dc864f 0x29a439685db039e 0x31401d41cf805e 0x127c2718cbb154b) (w 0x20bc3414ab79baa 0x8f46e64ac9806e 0x2b2401d8ba30cea 0x80c1954ab7956e)) (q (w 0x2adc566c26303f2 0x18fc6808d22956f 0x2e6419a82030d62 0x19d403a8b1f188e) (w 0x43c052853b0a7e 0xe0c1e78037024a 0x1cb436385ab156e 0x29a40178cb30626)))))) (q (q (q (q (q (w 0x22ba092c1cf003a 0x14564a489370a2a 0xbc39681251519 0x3a82092c1cf14d2) (w 0x53431d87c50412 0x53624f86b106c2 0x1f1433a80730fc5 0x2b2401d8ba30cce)) (q (w 0x32cc4d98acd029a 0x1cb40928c23039e 0x19d20a6c02f14d2 0xd841988d5503fe) (w 0x311a55bcdd509d2 0x3c29d867506c2 0x2adc341816503ba 0x5341e78037018a))) (q (q (w 0xbc39681250d8e 0x245a092c1cf14d2 0x14ec65d414d8dea 0x1bd60178165818a) (w 0x3401d84450715 0xcac1c5cb950932 0x1ad418c87c5016a 0xea05ac02f0e5a)) (q (w 0x2d601780b509c6 0x23341a482770b69 0x24e4495890111ce 0x2d213bc97d1296) (w 0x32cc0e786f5159a 0x2da205ac02f14d2 0x111658d8829140a 0x199c24cc14d1276)))) (q (q (q (w 0x1b1c2d582770076 0xc4c05a863f1592 0x29a465981cf1df2 0x223c2b640b5805e) (w 0x108470a89511102 0x19d410f814d1276 0x9dc05a83830d42 0x3be409286c70b56)) (q (w 0x73c534802f1966 0xf3c08285990626 0x29a477c872d0d8e 0xf3a10fc0b5005e) (w 0x87c34c86c713a6 0x3be4092872d016a 0x59205ac02f14d2 0x2afa10fc72d13a6))) (q (q (w 0x14ec29f86750412 0xf3c4d98acd0d6a 0x87e659872d043e 0x9f40ea8b1f1d41) (w 0x314198853f0cea 0x13a4271803b06c2 0x2d43638ef9043e 0x87e0178a69039e)) (q (w 0xd840078c470ce9 0x1a0c0ee853b082a 0x1a3c02b8037088e 0xd8407a8abe83bb) (w 0xf3c4d9853b0a7e 0x2d4363821f03ba 0xbc6598ef9024a 0x19d205ac1cf14d2))))) (q (q (q (q (w 0x3d639686b704a6 0x4965f58415001d 0x165c03a80a51519 0x1cb44d9808f0a7e) (w 0x3d436380351966 0x5a47274075805e 0xe420a862b001e 0x2b8437c40f5806a)) (q (w 0x7244478881136a 0x24ec0b4c4211c2a 0x18244788319029a 0xe0c11486b10393) (w 0x1b1c2d5827700ea 0xbc65983130e5a 0x2d40e7801d14d2 0x1ad411e832a80eb))) (q (q (w 0x1cb433a81cd04a6 0x87e4168b1a83bb 0x234c4918aa111d5 0x16222b6c9211172) (w 0x53449d821f1102 0x49436385ab04ee 0xc4c4d981dd1cb6 0x73c534802f1966)) (q (w 0x1d405a8039088e 0xe0c0e48ce0824b 0x237a0e4c3b904ee 0x5a42b6860f1b8e) (w 0x18040a6893b043e 0x9dc0e486a111e2 0xe0c1dc822f0b56 0xc4c3968075024a)))) (q (q (q (w 0x73c534802f1966 0x6a45cc4075816a 0x223a092c1db0c02 0x53449d8573043e) (w 0x49436385ab04ee 0x29a40178cb30626 0x1d42b280b5039e 0x6a60ed863682d3)) (q (w 0x3d629d843501e9 0x3d40a68b1b1275 0x1824371833519ce 0x3d613b8039088e) (w 0x250448c81a311ad 0x180410f814c8347 0x1f4451380f50346 0x1bec447888d105a))) (q (q (w 0x8cc11785ab04ee 0x15940b483830772 0xbc659831300ea 0x1d605a81cf14d2) (w 0x1b1c2d5849904ed 0xc4c03a863f0cd2 0x73c534802f1966 0x28e44d24075816a)) (q (w 0x73c03a86c7016a 0x210c35b407594d2 0x14ec20140b589c6 0x1aac2bc8a9881eb) (w 0x138c7548674829b 0x24d455088ba82d3 0x3ba20d1c93311da 0x5a43e2838b0a76)))))))) (q (q (q (q (q (q (w 0x26cc0458b670076 0x1b1c07a814d1df2 0x32cc03a8ba9003a 0x2352045ca69005e) (w 0x68e10f814d8346 0x68c41f860f0be1 0x24ec4ad81a39676 0x36bc4a9832b037e)) (q (w 0x2b2401d86670a76 0x2ea436385ab1df2 0x1d4189808b0c7e 0x22e534802f1966) (w 0x254c4a885911635 0x6fc11c41c9829a 0x7240d1816b039f 0x4944ad89531c56))) (q (q (w 0x1b1c49d851504b2 0xe401a80e91966 0x1d4045802f1752 0x11140a6412594d2) (w 0x18fc334895b029b 0x1454363893b024a 0xe401a80e91752 0xbc65980750116)) (q (w 0x3adc0a6408b94d2 0xc640b440e992b6 0xec49d80e90cce 0xe9c1d48ba90b56) (w 0x32cc189808b0756 0x22e03a8a69005e 0x26ec1fc812f05b1 0x176c00e40e986ae)))) (q (q (q (w 0x9f2092c2ed14f6 0x49416c83311752 0xbe414a80e9074e 0x1d4045877906ae) (w 0x1dc0178a690e5a 0xe8a03ac02f0da2 0xca4509408b81ca 0x17c2072c4df087e)) (q (w 0x14ec1b040e98b46 0x27a429d8efe824b 0xbc03a8a690bb2 0x290409b83ce829b) (w 0x13ac0a689e90af2 0x29a42ec872d0d8e 0x16f209bc02f00ea 0x25ec4c483d5082e))) (q (q (w 0x4da045c0190116 0x22ba07ac02f01ea 0x39401d414d93da 0xb43f68ee3001e) (w 0xcac06280bf16e6 0x26cc29d8daf1976 0x1bbc07a86350aba 0x39609b802f00ea)) (q (w 0x36bc12887350059 0x287207ac4e50b26 0x5a63988b7705da 0x2ccc0d1c53b1b5d) (w 0xec07a81690db2 0x1d407285750af2 0x39601781370e62 0x22c3048e6d1c91))))) (q (q (q (q (w 0x137c2cc8675025e 0xeac1d4803b0aea 0x1b1c5bb831301ca 0x4dc398853d00ea) (w 0xb64198408b805e 0xffc14a827d025e 0xd5c17c8af31ba2 0x1d45bb808b0ef2)) (q (w 0x350c01781370e62 0x1dc0178075026e 0x118a03ac02f0da2 0x1cb416940778986) (w 0x177c1838d248117 0x3d6361807481cb 0x254a09bc743163d 0x4da0e4c8bf1646))) (q (q (w 0x18ac3004137818e 0x108449741dd83aa 0x8be36280f4843f 0x23fa10cc2190665) (w 0x1bda119c929071a 0xd410c42779612 0xe2e24e84f08633 0xe8e29b80e108b9)) (q (w 0x242a1eac4811a69 0xbf440f44039d66 0x8f41048a768843 0x1116032850a886b) (w 0x26d222ec64116b5 0x39c09a4499895e 0x11ee33b847a895f 0x25d226fc82d1475)))) (q (q (q (w 0x182469645158692 0x15b63bd856a8abb 0x1262257c4af19ad 0xcc224cc26b0692) (w 0x162674f835f03f6 0x34ba2c8c11b07b1 0x1f7424282a70052 0x12161a480b28053)) (q (w 0x164e4c0860f1319 0x31822d5c6c31c49 0xefc2f245b59552 0x23945d68b508b7b) (w 0x2aa446f45e591fe 0x19c2c445b58b6a 0x23f443388e28b13 0x1a664c688c91222))) (q (q (w 0x240c45b852b11a1 0xaa472e421d843a 0x832295ca59144e 0x69e12d83f5034e) (w 0x232a106c0c3054d 0xcaa350c8e510fa 0x75e01d81d71c9a 0x339a377c01b036d)) (q (w 0x12ec35981f90406 0x31c09b89250a6e 0x9740b081bc8deb 0x1c4433883a08e6b) (w 0x1c7433e83a1875a 0x75e19a81d68e87 0x9122d5c5390b55 0x304a110c2210fd6)))))) (q (q (q (q (q (w 0x7746ca42458e32 0x27ea3f6c6650ef3 0x3c3018067192a 0x31c401c847f0746) (w 0xed433c87108747 0x20fe0158d948c07 0xfae1f583ef19ad 0x178a10eca270439)) (q (w 0x210e2318465002e 0x381a433c7b312f5 0x39245fb8e09161e 0x278437089c0916f) (w 0x240e4358871144e 0x254448181c10da5 0x119423584370bae 0x392446c88b7002e))) (q (q (w 0x1a820e0ca3d0d96 0x28f400b8e0919c6 0x15c3648b3b19a6 0x16ac36181c1082e) (w 0x18d42bf854109e2 0x2eea0e0c5431c92 0x245e0e089038d86 0x295451386e11c3d)) (q (w 0xadc369886b124b 0x1424007815f052e 0x16ac48b84170852 0x150c0e08e491b2a) (w 0x24967248924922f 0x363420b82b71516 0x1443658bd51342 0x15042de891700ce)))) (q (q (q (w 0xec0e085430a66 0x10c20e0c5810afe 0x255a48bc37f13ea 0x26320e0c6c30382) (w 0x270249ac54319c6 0x3924350897b15ba 0x5246c749759676 0x25d415f8394934b)) (q (w 0x16c21cac8e511fe 0x292c369899b134a 0xe545418975905a 0x13c459d8e490c6a) (w 0x15142a085430072 0x269636486cb0b56 0x23fc26882bf0cc1 0x19044728e49072a))) (q (q (w 0x1b2c4c4897b1306 0xa9c1e08328872b 0x70455285371976 0x130442143298a82) (w 0xd6439f46618996 0x792421c7110656 0x1b4c4358a27136a 0x74442183ad1336)) (q (w 0xca4330885911b2 0x150c1ca8e491b2a 0x1b2c36185ab0382 0x142c03286c9134a) (w 0x23fa0e8c6c3147a 0x260c4c488e51caa 0x3c0eb86e883cb 0xd44ba81371102))))) (q (q (w 0x27745fc41d78072 0x4241c38536872b 0xdc1ca80171706 0x15140f281d70652) (w 0x10a420b8e490a82 0x1b2459d85090b56 0x150c0e8863500ae 0x1b0c3658a3d0382)) (q (w 0x210448b89ee83a3 0x16745908ce31106 0x214c34384d303af 0x1b244bc86411556) (w 0x25bc3058543131a 0x14840e88981130e 0x16ac22586c309fa 0x3a3)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1144050660432199899),(3,224854557343762),(15,563006582632587305),(17,68726054101069),(18,224855228514332),(20,70730351788226114873671831),(23,1121522766086627540),(24,11216124843407670870056),(25,222656339492894),(30,8670956115124821655739),(31,1252017190694215701),(34,10182981076687983411221),(37,1049465171914481850),(39,8634076146023695310995),(42,1486240109874995269),(43,129758010237125),(45,129758144315567),(48,138554572267623),(56,959374484850278546),(58,1144051209986597076),(59,8560226112736803233988),(62,93696436745360302324047897),(67,8781713157804248031390),(68,76170185867533628988399673),(69,1121528813467279513),(70,6715326496243998425235),(74,6369414459848860486064506487029797),(78,130306356609221),(89,4464382312605236477972),(90,633898146676441620065180836033),(91,856739739813442738857416294421),(92,1558297154224300058),(94,589330793994154389098380648603),(108,15827576648814569930772),(109,1008911880453079195),(111,9445602264933326889115),(113,101167217778845),(114,9187383869000824176793),(116,13355938164705535516714),(120,29231214808626033813761762493379106538569716686866),(121,945882908765365463143800045599),(122,136904634491092),(124,1071985918628978861),(126,1117025214377279707),(129,614076294640320205283031974036),(131,4868357730335105457028974793965638),(132,12215083159),(143,32342418481323986898894866),(146,1013430325366710453),(155,8634076146023695605907),(158,1720444884026613839),(159,4611956265194912890900),(162,13355951675504417628234),(165,5152311464786228860986334154571889),(166,9298240003514221715480),(168,113262516986039),(178,1013430325433819295),(180,616564265748172723577484288193),(188,11437274093764252966934),(202,77380439969805807834153032),(203,1612358492499599401),(206,16644636824),(208,10920972421984172711944),(209,1013430325635162299),(211,4787126568747871563520468321624224),(212,1071985916682657967),(213,70125113998057619821199513),(215,77380144799411770624581785),(216,101716705083529),(224,77077876491553463546372309),(227,6369414459848786694579663816376346),(228,1603410121479561269),(231,8781505959783715618859),(232,631421964218805971172455833780),(235,309519166034514812858857537608),(236,7084387493899240202298),(238,1085498367852109997),(241,1053946229137195179),(242,623994323982904516892261556292),(244,1342104578082299938),(245,8560194582591139291289),(249,11806407135271785529389),(262,70730351788226114873450643),(265,1914091971288031279),(266,115463336817676664395079716),(268,8633932013241286017178),(270,126037601082317893943664748),(271,13422469189),(272,37783101119885884667658285),(273,8376949636931952490052127621267486),(278,126456052408487),(279,16711901396),(281,9298023804342151118911),(286,1941693),(288,1004423127722582175),(289,963211045193030827897044484118),(290,1148557008972718273),(293,119860593516741),(296,77378779596215884843425952),(307,131954281685163),(308,1080992568865448047),(315,572025879535534140),(316,1720444883556851791),(317,1013423178809458849),(318,11476992165),(327,1085496717511090332),(338,13135131245652913725538),(339,8634076146023695663258),(340,1711496514147663997),(341,569507128384858642279975641236),(343,824258248618221716),(361,1153058409979125913),(364,116558635663509),(374,1121523865665151129),(376,37781330209933511476264980),(391,102266796671027),(395,69827377897575),(396,8633932013240480686234),(398,229253677752355),(401,14228324473),(403,623993415739035821730203664538),(407,7527140881267734954138),(413,208915598319661),(416,208915598368797),(421,72846562344937564031951017),(425,22971952030670855738851356),(432,112162871140533),(435,13208364209366475874383),(437,106115020071065),(440,139101912703165),(441,139104395993269),(444,382843905034723349),(445,14228742341),(447,1459212463790161989),(448,945858734049574475075058393182),(453,131956429430990),(457,1765453939111059511),(460,123157718950069),(461,13909417057456738754619),(463,115463853326510728799469599),(464,5192928280800835145026259035578542),(465,39549320105166630940858937533779058861),(473,9408852909567780593817),(478,1117021365482455146),(482,37782916823580283876319273),(483,1080995317913796767),(484,1144019871287689398),(485,131957302050973),(486,16644735128),(488,1144028117624897718),(490,71032583243123724316295314),(493,109964384469141),(496,12148048029),(497,100067638714425),(499,58337681405931763935813792),(501,77680605204732772097400968),(513,93095774477393747963609190),(516,77378779596217534714912928),(517,767580859659038056000489144342),(518,11363685296194319745077),(522,1058466322244468931),(524,195717969240100),(528,1121499123700572329),(533,1148547112294113455),(536,1486237360290619461),(538,1067470222897094829),(546,117111142949011),(551,107605761626473150496022564),(553,15532644931812305838116),(556,106663500767381),(558,37783101313565410609201212),(567,139654890127590),(568,1157562006049824932),(573,1148547112294326479),(574,131956831281259),(578,37783396267787765082898452),(580,126034132639500296744484900),(583,120410818977957),(585,131956429430987),(586,13423018105),(588,37782916652441848768798740),(591,9445818464106941358256),(597,9187564045975026213039),(598,1657386792527847503),(599,67706930276905935850119304),(606,1044948926493917320),(607,623996741687014832859635843196),(610,1058468521871622306),(615,33852800929542432855785502),(623,1896084170183860260),(631,616566683710492424974672396448),(634,475425196851569623211933753402),(640,13577312605487772573765),(642,15347943297296510533668),(650,562985691240636436),(657,1715923141182242890),(661,126039814907786119481819304),(684,138553499271380),(686,195728975388740),(689,864774695164502069),(693,72544109475047531433476232),(694,594281345041031373929825476744),(697,115461049885357061880930398),(705,1121528811856863385),(708,64382827008333724781854867),(709,8892389092256921264297),(710,14228717765),(711,1116998272918429749),(712,96717644530288698296041501),(713,1135043461243666541),(714,72846451614928575923609761),(723,1612349146650714147),(724,1144037462735388731),(725,140202431127752),(730,940909391891646133624330584189),(734,9408843900719593906351),(738,93700237387201062685179960),(739,9445881516151193452734),(746,1062978718233239725),(752,628946084140262214076399419504),(754,76169042061304768509190204),(757,945890766783391141358333550674),(758,8744810636617775857818),(763,27985420365),(769,9445881512851785916591),(776,207266330976285),(778,16710942774),(783,64080005239605309669081234),(786,14228717689),(795,1071985916682657962),(796,77380587588830130597200053),(811,1612347497383321641),(812,1751970081485447198),(813,77380439852725414145786025),(826,15101288620),(829,112161730027669),(830,1148550411030372527),(831,1630435021939368010),(837,562985691509071913),(838,61151059586624806749464713052633448496),(843,732940295017623062850151153688),(844,623996740063656315077446795377),(845,9372081028507381694548),(847,633902378027445689815859151030),(848,76168968220261088685293666),(851,77078319217912082282799263),(852,139102919368898),(853,75264524615086169031884953),(864,237501088940082),(887,70125077028004430244774040),(890,40047780601113116739883625595343839379),(894,633898146602654634422681567400),(896,8633941017688204460089),(899,103366643802266),(900,55617081735402543207702664),(903,8670969634170376544442),(922,72846340749793457857699976),(923,1062978717293699247),(924,1607853793696243765),(928,213859441066002),(929,77077913330995665986658491),(930,216058464321554),(931,104466155413658),(932,218257487577106),(933,220456510832658),(934,222655534088210),(935,220457182003228),(936,1067456478330593434),(937,229256563531829),(938,572015983461122086),(939,196271349284926),(940,3514709),(941,3547457),(942,170980635459634),(944,3252489),(945,213310356422684),(946,216059135492124),(947,217708402933788),(948,563016477834649641),(949,222656205258780),(950,209464213651524),(951,213860246470686),(952,13624737989),(953,217708537167902),(954,72846082535912671397879968),(955,233103042428978),(956,8892402629446632906939),(957,126457663250629),(958,1071985918628880557),(959,93700237360111286743392297),(960,8892375602350102462600),(961,139101442908341),(962,70124486763723117825433736),(964,3186971),(965,3219739),(968,231453774987314),(969,38387453520383136567377970),(970,1153060608667066549),(971,235302065684530),(972,3383643),(973,2711845),(974,3350821),(975,139101912670389),(976,9187564030580252770440),(980,4706088536082561923127191480320136),(981,3481897),(982,122608164495519),(983,3186987),(984,3219755),(985,114856808336475333139079270),(987,918840439003775129),(991,3416379),(992,3416411),(994,138554371817629),(995,3449141),(997,3547445),(998,2924855),(1000,3449143),(1002,3547447),(1003,959370087072440473),(1004,229254751731762),(1005,810731500172943415),(1006,999919527357005975),(1009,855786745685713044),(1011,1139516821147672730),(1012,1121513417821560985),(1013,3121473),(1014,9408924974309382463675),(1015,9371999958215322099796),(1016,77379554359467530467483801),(1018,1144019870682701883),(1019,3252549),(1020,767595366990482119991082410043),(1022,3187015),(1023,113261375922331),(1024,3252551),(1025,1008928924963709084),(1026,3187019),(1027,3219787),(1028,181973603860498),(1029,3318091),(1030,563009333626552370),(1033,3416405),(1034,3449173),(1035,4464364296557258113044),(1036,9372081028507381432372),(1037,1603340847884378153),(1039,842274297536159913),(1040,26374594578),(1041,4685968444013859700768),(1042,3514721),(1043,130857655943341),(1045,544994935116857380),(1046,3449189),(1047,76170997605355808047456415),(1049,3136257265096450080786),(1051,15532653962653879164969),(1052,233653603721286),(1053,16980336812),(1054,3416427),(1055,14698586317),(1056,3481963),(1058,1387144423317872681),(1059,72846082585455016682102953),(1060,37480832969676653955743772),(1061,828761848514101396),(1062,33854018603831621241389086),(1063,67706930276891641863372936),(1064,14020642490993509113976),(1066,77078319217912082282799278),(1067,3481969),(1069,227055728476210),(1070,9298240003516906070080),(1071,1071985918897512661),(1072,37782916629923850497703956),(1073,9298240007917838893258),(1074,26106159122),(1075,114857251103393288100937830),(1078,25301065836),(1079,209464347910182),(1083,1071986469458288813),(1084,14295793821),(1086,544994935116832809),(1087,93696436785893249061896230),(1090,115463853326510728799469615),(1092,4685981960308353646633),(1093,819747501359243321),(1102,12483723315),(1108,1053958871238778986),(1115,623996742056138863319018963065),(1120,9408974513905283481787),(1136,115461271264297046370148446),(1145,869295345141883030),(1149,9187564039926101622980),(1153,140202766532789),(1156,96718529974004236287385648),(1159,1144042955796766823),(1163,3320792278522405650501),(1166,1720444883153936415),(1167,7121258459103539544200),(1170,1878139599186640964),(1176,123159531028601),(1178,74961481449343992527077444),(1182,4464607518428148195369),(1183,42540448193913860576739585414705561773),(1186,1080987070099300464),(1200,9335137999663073337517),(1201,37479504601416623416770588),(1202,945890769034245210117151350866),(1208,1153058409375244457),(1215,138555177173222),(1225,15033376853),(1226,1085496716369977517),(1227,16644833492),(1228,633902377990606257510164209823),(1229,864791196093849657),(1230,15034024057),(1231,11437274092114985525270),(1232,117111143178393),(1233,6752269527285920612488),(1235,544989436484976690),(1236,1153060604975882388),(1237,11363739320698083385380),(1238,215509513912350),(1239,2877989338365145890834),(1240,130304678641818),(1242,1711436585125814325),(1243,1711436585461358645),(1244,1720444884026351671),(1246,139104127639708),(1247,3383607),(1249,25502392397),(1250,2804202359321729925138),(1251,1062978719374139562),(1252,1603343596932210761),(1253,1121528811856863416),(1254,2878034374362090684444),(1255,76171108344352201986490524),(1256,572025879535648830),(1258,1148557009241342140),(1259,93695551328666912121307177),(1260,3481957),(1261,3984938122718229372978),(1263,869298094726176922),(1264,3481959),(1265,2941239),(1266,272377942098479829593042075689),(1267,115457101678586854822494238),(1269,1071985916615434396),(1270,8855473066866287550488),(1271,1630371791967707210),(1272,1630365194897940522),(1273,1071985917487964323),(1275,1139547610761666747),(1276,75263491403740715653734536),(1278,112163139592373),(1279,195720318345252),(1280,567650141205481648209889702846793349783593),(1281,11806208973589176557600),(1282,3383655),(1283,255045269358160792482652389396),(1284,122607761547410),(1285,574473698252265855907775398024),(1286,93090424349583742737989661),(1287,195719982514212),(1288,131407344656581),(1290,544996034964029478),(1291,3383679),(1292,3137913),(1293,4686017992406457630776),(1295,1153060609002741941),(1296,77380144655277889508679840),(1297,9445818456959444656288),(1298,1148524020402397338),(1299,3416445),(1300,3121529),(1301,77380661380311127192035504),(1302,31132865413871204544430121),(1303,208915598417979),(1304,6490680577825688097965428208623653),(1305,4685981960860928294960),(1306,1139515171880214682),(1307,77380144655278989221634208),(1310,16644833432),(1311,210015244378174),(1312,9372022455321329320094),(1313,544992184458739750),(1314,25703686200),(1315,572023680512041015),(1316,1860040527677186101),(1317,3449209),(1318,106115221594269),(1319,14057499976735543763012),(1320,4685968447310448222249),(1321,139104396091548),(1322,3416421),(1323,572023680512278584),(1324,3416373),(1325,210015244394575),(1326,720660062145798165),(1327,1612398075388420194),(1328,113262516822174),(1329,1612358493171146790),(1330,196819494158374),(1331,196819964190790),(1333,572019282264440900),(1334,4611956265194912890916),(1335,77380661380311125581226160),(1336,1720444883556876367),(1337,11363446581224343371796),(1338,25502392433),(1340,13208364209366475989071),(1342,851281496790900884),(1343,1720444882952658999),(1344,1603340847884443689),(1346,815238954064486547),(1347,9408924951216685138086),(1348,1067459227311104173),(1349,27918278712),(1351,14094177265709348806766),(1352,7859141737248246145174),(1353,28455149624),(1354,8301904120816382165128),(1355,77380661380308926490812592),(1356,75263934175138629668774024),(1357,14228693186),(1358,130307833209004),(1359,139104395894977),(1361,9408924974858399916207),(1363,208915598417973),(1364,25502392427),(1365,27985420395),(1366,1603350194001715241),(1367,945863568387721800245870182461),(1368,792374714829109685930913316909),(1369,139103321989309),(1370,1711436585058705461),(1372,195720653922372),(1373,38387453335714659312222246),(1374,38387453349225458194333734),(1376,9445737374571684036767),(1377,13208332681418425950249),(1378,93694149362606511313272854),(1379,1603350193397932105),(1381,13577312605488510935113),(1382,7084405511049885106344),(1383,864791194214801465),(1385,1148557009375559868),(1387,76774648741309394086469729),(1388,1720444884228071518),(1391,11363464596172608708628),(1392,9371999958213174616116),(1393,1612349146650828835),(1394,881506398875245757379910189092),(1395,1062978718233215141),(1396,3449191),(1398,3137847),(1399,13208364209366475661353),(1400,1787965339641208866),(1403,14294753301),(1404,959370086870974611),(1405,1612350796187099206),(1406,11363464596172608782377),(1407,27985420401),(1408,4612231016109069238325),(1409,68727597400120),(1410,68727597793336),(1411,11437526295343385714710),(1413,1724940787072729168),(1414,139653681111143),(1415,68727597834296),(1416,1139513522209980564),(1417,206716306726965),(1418,8191340770858244718743),(1419,1603350194404778052),(1420,563016478237327413),(1422,1603398575265251426),(1424,208915598811243),(1425,1603343596931948585),(1426,1720444884026400827),(1427,71335294308875746953150634),(1428,129758144053359),(1429,1657393389933281360),(1430,4611978786491718869014),(1431,4686035980413466746902),(1432,9445854485206036717737),(1434,11363464597822077575204),(1435,58337459986447837324140680),(1436,128656686538949),(1437,15705358435),(1438,2089080),(1439,77380661380308926557708457),(1440,93694149362606511313272870),(1441,11437274092115052650534),(1442,11437445232199628939305),(1445,923343489412317364),(1446,16980385964),(1447,16980287660),(1448,544968543952085028),(1451,1139527815861182617),(1452,11585127268431583174682),(1454,1878054926387961875),(1455,196819964190758),(1456,72846562326919315621159088),(1457,905331286368460871),(1458,1630397080936497259),(1460,13208922725544896036974),(1461,1058450378654703779),(1462,1720444883825385566),(1463,7416419872882147139734),(1464,945862965659049147835735859294),(1465,12080996517),(1466,1049461872708362409),(1467,1153058407294967977),(1468,1117009268773757081),(1469,9187383865151929393302),(1471,7822239241349198676025),(1472,11437233557518980358191),(1473,554657892357997149697965473940),(1474,9445800424966601539768),(1475,9445872482560639459512),(1476,7822239208911122407465),(1477,1711436585461702716),(1480,11437481256048577101871),(1481,208915598319645),(1483,1058450378654703789),(1484,132507057873052),(1485,1139541563380416668),(1486,9408902456310238666908),(1487,7416419872882147139732),(1488,72846340934452039373889689),(1489,9445818463007429746864),(1490,9445818460807802511536),(1491,623993415739031319780380713124),(1492,136905372475561),(1493,71335294313361752313847966),(1494,1135006073419169829),(1495,4685914399168258334775),(1496,96717644530288698228908057),(1498,1153058407294771353),(1499,7859249834636969795720),(1500,1747605571018563643),(1502,1603343596663513133),(1503,1720444882952609847),(1505,873798943896707223),(1506,14094177265709348806750),(1507,206721072398457),(1508,14228717720),(1509,115460238057477730594570324),(1510,10201342025),(1511,869294245764432020),(1512,756688308402659385),(1513,12986944728737795022873),(1515,1085498367852232860),(1516,8892402629444485013660),(1517,12765570287405265018909),(1518,1008928922883293336),(1519,89464975092337560468619289),(1520,8265042165014186631225),(1521,869298094726373546),(1522,819747501359702073),(1523,959372835851509917),(1524,10920724722354997215240),(1526,96718677547955176495046704),(1527,1044957722989633672),(1528,99517682000020),(1529,11437260581316170539046),(1530,139653010899039),(1532,1693453527530406009),(1534,896282853212880934),(1535,1884259),(1536,229263610101810),(1537,9187564039377084031169),(1538,210563054059570),(1541,153387106943006),(1542,2039910),(1543,1891581669866717246),(1546,152287461081116),(1549,2039862),(1550,206716306628649),(1551,38386272807148185243189276),(1552,11437553315291949621270),(1553,1153058409375244441),(1554,1878059875398467634),(1555,1720444882751307807),(1556,6166585413865649138679527527186440),(1557,13208440772759499759657),(1558,208915598417949),(1559,3984960626420970070057),(1560,65138175664023890492845746448629006360),(1561,1720444884228071486),(1563,1878054926790713394),(1564,1878059874593038386),(1565,126038375449184045097173028),(1566,64379764447928394629660708),(1567,126038375449184045097173033),(1568,1153060608667246779),(1569,1693459025088544889),(1570,1153060608600088764),(1572,218259165700130),(1573,8855500134100294574284),(1574,1144050653250461781),(1575,14093884491596361588791),(1576,1153060608599883932),(1577,954862087250583604),(1578,1144053408270893140),(1579,1153060608600187068),(1580,107598382906339412232339474),(1581,1603340845535633449),(1582,92367097372725),(1583,12212032834112997130280),(1585,1657386792662081613),(1586,1387139475112747028),(1587,139103993340097),(1588,140201960308790),(1589,208919692550209),(1590,38388006895667805627547673),(1591,9187325324954648723604),(1592,1071986469458256035),(1593,51509836377268881955445993092006739986),(1594,9445881514500852031647),(1595,9187325324954648723613),(1596,981888085410529426),(1597,9371810782839703584831),(1598,1917027),(1600,1121499673456353443),(1601,698225386124081004004965048341),(1603,9371810779537410564153),(1605,90069069184355891866329122),(1606,1148547663123570861),(1607,544968544220520489),(1608,229256563482677),(1609,58337459977440638203625608),(1610,102266259726501),(1611,11437553318590417379366),(1612,544997684500004920),(1614,77380144848956864553558189),(1615,76473450484245892672528553),(1616,25390246315180194898550802),(1617,8892344075503443386521),(1618,846777897163530409),(1619,136904633729126),(1620,828748653367820424),(1622,123159329726664),(1623,208915598368813),(1624,1603350193733214249),(1625,139104395993275),(1627,7707939646129321775932815124627624),(1628,136901614280841),(1629,112162938249370),(1630,231454110531634),(1632,918840439003750548),(1633,98966449619093),(1634,918837140670292132),(1635,1697989013800435837),(1636,860288694569083016),(1637,1630365194897940554),(1638,1139515171880214698),(1639,74961223172453498382483625),(1640,869298094457921684),(1641,8560325192478562525320),(1642,107605761446326966176481300),(1643,6789221562228831101064),(1646,229256563925099),(1647,14056711752231344865312),(1648,9445818463005819003055),(1649,68727060840516),(1650,195721459228708),(1652,14093884491596361637947),(1653,1711436585125814331),(1654,1720444883556614191),(1655,1720444883556638767),(1656,1720444884227645487),(1657,11363464596172743024660),(1658,633898146602654643219580125360),(1659,14093884482799194873911),(1660,1747458785142210588),(1661,206716306726953),(1662,1720444882952658975),(1664,572025879535271996),(1665,140201558548671),(1666,878300893853974677),(1667,1720571878760570927),(1668,11437233557519181594646),(1669,17114595480),(1670,7859218298442515480729),(1672,1071986469458370723),(1673,1139513522411446309),(1674,1153054011328929968),(1675,1121528813937238169),(1676,10920747242002669969446),(1677,1711436585125765173),(1678,959366237774971033),(1679,11437553315291949621286),(1680,959351393294139539),(1681,2039934),(1684,70126183994798782717378696),(1686,195720318345284),(1688,1080966173539803194),(1690,8191340768108593004690),(1695,1062978718233108643),(1698,8634112159975696826495),(1700,1004412131129745566),(1701,38387453497865138430525490),(1702,70126220762172394527023240),(1703,9445854489602808078513),(1705,864788446912536744),(1710,873787398823288983),(1712,77380144655277889710039200),(1714,77380144848943669944123561),(1715,72845197051658138817970329),(1716,8634112153374935605300),(1718,119860459299015),(1723,15101239468),(1727,1135012671898730661),(1728,563016478237351992),(1729,563016478237351991),(1731,140202699612334),(1732,1067456477927940244),(1734,76170185867533629189955737),(1736,4464553463685533098037),(1737,120410818838684),(1738,14698586284),(1739,107605761603952953134563373),(1740,7121262960503405092949),(1741,32946032777861764011687964),(1742,132507192090782),(1744,945824577541351404649922805790),(1746,105564391546937),(1747,139102516650171),(1748,1153060609002741947),(1749,1148557009375371451),(1750,139101912670395),(1751,112163139592379),(1752,65893504672012992762839186),(1753,8634112120936322236466),(1754,206720266608705),(1755,9150593954847466356872),(1756,15704399981),(1757,131956831412335),(1758,1085497818096607445),(1759,1139547610694721729),(1760,139102516650165),(1761,1153060608667197621),(1762,1139539911093215405),(1763,230905830973493),(1765,846777897163399321),(1767,14093884488297558319163),(1768,1080961229026295973),(1769,9408924972110560370878),(1770,633898146676441610717519790248),(1771,927847638929694894),(1772,9371783728248738258997),(1773,869298094726373530),(1774,7010591510957521100953),(1777,940910601334190783687191593080),(1778,6936804533563641110676),(1781,72846303896839356083912840),(1782,8892344075503913148569),(1783,10920765254751643549704),(1786,1720477320760639553),(1787,15034122392),(1788,195729177788484),(1790,64080005230591513344573586),(1791,1062978718233223341),(1794,71333744647247422305935524),(1797,959372836119945369),(1803,869298094457921700),(1804,918840439138066596),(1806,77077507286426321207722147),(1809,1144050659827368009),(1812,102265185853589),(1816,72846562344933714600403120),(1820,1121524412468011156),(1821,13873095563299326509177),(1822,206721072300153),(1828,138554573144173),(1830,140201558532283),(1833,8486367067297953923135),(1835,210564597424183),(1839,1053958874460004458),(1840,9372081032906099441784),(1842,1711499815500619836),(1845,13135225826743652696132),(1849,1008922877246775354),(1850,1144050659827368021),(1851,1144050659828072574),(1852,15034122440),(1853,986394983572717723),(1854,8080547705979137245346),(1856,846776247090618516),(1857,66196215769284165007417492),(1860,13873095594086592053374),(1862,864791195288543289),(1863,1080966177231274111),(1864,918840439003709588),(1866,1711473424000778365),(1867,544994935116955704),(1869,1053962722549948575),(1870,206716306726967),(1871,918837140468826260),(1872,75263454537274165730443410),(1873,105015843971218),(1877,15704498285),(1884,886420080894709274208111444020),(1889,623994323835375601401323315324),(1891,7748766872050261587590893558546460),(1893,8486367065098930667583),(1895,74962034712087604405026876),(1899,71938207566063035659657379),(1901,855787295844196525),(1902,855787295844212909),(1903,855787295844212911),(1904,71938096854073946102120617),(1910,13423018069),(1911,633893007081312119729664778392),(1917,1121502422705283236),(1918,855786745148760218)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438192 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x742194c3bf1db5 0x142474143879206 0xe1c214842d1b2a 0x2dba0e8c1d10b56) (w 0x1cfc03883878602 0x4043658711116e 0x16ac69a8ea3078e 0x14dc36186c90a86)) (q (w 0xe560e881c10fba 0x14dc1ca804d0a15 0x104c15343958382 0x14d423183c78986) (w 0x1b2402583950926 0x7060e881c10b56 0x51422e84a903ad 0x210436489790c82))) (q (q (w 0x24446f1833f1106 0x26044c388e3131a 0x14842a18e490382 0x16ac22586c309fa) (w 0xcfc48341c183a2 0x1b245278e6511b2 0x70420b86cb03ca 0x378a0ebc1d10a86)) (q (w 0x167430585430eda 0x105c0eb8981130e 0x7060e886c30382 0x22451e41d79206) (w 0x105c492886b0da6 0x7440e0842d0a86 0x22636185ab03ae 0x105c3648b3b1269)))) (q (q (q (w 0x1b0c044898703ae 0x19e442f40898a72 0x238a0e0c0891b0e 0x118a0e8c58f1336) (w 0xf5422441d78892 0x16ac285846300ca 0xd421580710096 0x75a0f2c0890072)) (q (w 0x13c402581e50016 0x15042d580390856 0x21520f2c0890d92 0xf56044839588f6) (w 0x2542209c699130d 0x104c5fc88711072 0x62c41382b50c7e 0x112400684810e1e))) (q (q (w 0x26400b80a1086e 0x12c2788cd308c6 0xdc23f8d348133 0x142c1ea80990317) (w 0x15046ca85ab0d86 0x79404486c90a86 0x28f2038c0710382 0x1b0c0388099888a)) (q (w 0x796533897a80e3 0x3622038c90300e1 0x10ac6c343d5847a 0x276415b8a9288bb) (w 0xec0bf8d2d0366 0x34b20bfc00f12a2 0x24444c689790e72 0x8140bf849391c6))))) (q (q (q (q (w 0x11842f186090412 0x11742c0857f00ae 0x105c21486c90a86 0x151401686c30112) (w 0x5fe2d58071085a 0x29545138d2d10cd 0x32345fc860910d6 0x5c01d86cb0826)) (q (w 0xb40bf84c38ada 0x16042bf842d0a8a 0x16ac364854308ba 0x1b0c0448071082e) (w 0x10ac01d417f9a16 0x117402584c288bb 0x5fc36484170112 0x151401686c30a86))) (q (q (w 0x342c2d58071085a 0x130e2ae8c7088bb 0x5545d68a75118d 0x15762cd8eb90b66) (w 0x278443384c30c7e 0x21ac4388a55144e 0xb400b841317f2 0x10b420b85450ada)) (q (w 0x185c24944138096 0x104a249c987131a 0x1a9c0bf86c90d86 0x117400786cb0a86) (w 0x2242d580710852 0x22423d86c3147a 0x104e00b8cd282ff 0xafc47f8d1b11d1)))) (q (q (q (w 0x276443888830da6 0xa9602b82a50c12 0x29544aa8b1712b1 0x334c00b8bf910d6) (w 0x23644a8859b054a 0xe52152c4170926 0x1b24152842b8856 0x1b0c365803909e2)) (q (w 0x1c4044842d0a86 0x32346ca42a58b56 0x1b0c1528a3c88bb 0x130e0408d20854b) (w 0x3e4431803b0a6a 0xb42d5842d0112 0x28f42d5842d0a8a 0x150c361807102fe))) (q (q (w 0x1574433417f854a 0x21c452a8a2713c2 0x28f2152cbf910d6 0x19dc2b682a5002e) (w 0x124c025817f0c7e 0x16ac2a180890856 0x1c40e086c9082e 0x2be20bfc6cb0d86)) (q (w 0x18f2152c20b0412 0x19e40078087086a 0x10b42a1847b006a 0x21e04485ab0852) (w 0x28f221ac47b0075 0x74c0af8e1d1a3a 0x224043800f1b2a 0x1c4364817f0852)))))) (q (q (q (q (q (w 0x18f2043c6c30b56 0x150c22e82a5854a 0x10b40bf80870112 0x365222ec5ab00e2) (w 0xe8e01d86770746 0xe8c0618a851479 0x150c21582a508ba 0x10b40bf81c1010e)) (q (w 0x2242d586c300e2 0x95c77040718a72 0x3b3c55585e4810f 0x310a044cc4310d6) (w 0x25420bfc52b10d6 0x164c43041c19486 0x8e212bc8e3131a 0x5ac0db8b730e1a))) (q (q (w 0x5c23384370382 0x29a152c99b02fe 0x28f21d1cb830616 0x94c33986cb054a) (w 0x150c2de89570d92 0x1b2436180fd1b2a 0x142a152c5ab00e2 0xfdc1fd8bdd013e)) (q (w 0x1c741da86b1047a 0x94c36480fd054a 0x19cc36185451b2a 0xc2a152cd8700e2) (w 0x282405380a5002e 0xf0c0c482388857 0xf0e1df8efc8313 0x10ae401842b1479)))) (q (q (q (w 0x11765fc886d0d41 0x23f446483c512f1 0x11744718911131a 0x3f459d86b10c12) (w 0x1b2438e83b51dae 0x72c0c483c30856 0x3654299850904a6 0x150c339800f0a8a)) (q (w 0xa9421486c300e2 0x240c152cd870b56 0x282422f8db68787 0x62402b86b31006) (w 0x57c0e583d51d22 0x14242a28d9504a6 0x1c43618673001e 0xf0c2168429054a))) (q (q (w 0x26202bcd870b56 0x21aa04cc0570d86 0x30bc4644189843a 0x238c488892712f2) (w 0x1a840c486d28397 0x1acc59d86090396 0x117c15b830b0d9a 0x2940538b8308c2)) (q (w 0x29e216802d04a6 0x6da0c4c5d101f9 0xa960c3821d802e 0x173410484570d65) (w 0xa961298187054a 0x24444c6868b124d 0xa940bf88c911c6 0x23f41c28b2c854b))))) (q (q (q (q (w 0x238c488898d124e 0x182466b82b71d2e 0x1c0c35b86b108be 0x2cec36580a700f2) (w 0x19cc3618189054a 0x26428485ab082e 0xec2de8d9504a6 0x1c42a1857f0b02)) (q (w 0x1b0c51e85451006 0x14404d8bdc814f 0x1ac411e83fb07ee 0x94c053871d076a) (w 0x15146ca85330a12 0x19cc36185ab0312 0x15fc2c080570076 0x1ac2028c09900e2))) (q (q (w 0x365412983d50e06 0x160401d86730312 0x1b0c03885ab0afe 0x14602b805100ce) (w 0x70202bc5930395 0x22400b8467086e 0x163c24c40899336 0x26342c9892711fa)) (q (w 0x14c044809991c6 0xca419a8a3d0a16 0x1b2c0e6823902d6 0x6242a186c9077e) (w 0x19f433986c30b56 0x1c46ca825300a2 0x15e0bf80568113 0x150c02b81eb1479)))) (q (q (q (w 0x3241e386c90cfa 0x1440448d350a8a 0x16ac0388189006a 0x4d41d1409b8d86) (w 0x38a4064ca3d014f 0x26c005804f054e 0x19f42a280890d96 0x1442d58039006a)) (q (w 0x1da027c6c300e2 0xf0465d407789c2 0x28a42da4089818a 0x14c04c89590da6) (w 0x236400b80a70b1e 0xec270846b011e 0x13c36585450a86 0x1c42d586c30312))) (q (q (w 0x31c03b85368133 0x22404c409b826e 0x1c40c485410136 0x28f402886c30b56) (w 0x1c741d040998d86 0x13c02880710132 0x1dc2228d348133 0x1de2d580710076)) (q (w 0x22043e3828d11b1 0xadc0a489590552 0x64402981bb036e 0x624224800d0a16) (w 0x974187804f0b56 0x1b0c2a1809900ae 0x14da04dc0711b2a 0x5c04d40c7878e))))))) (q (q (q (q (q (q (w 0xdc364805703d6 0x1c40c4854300ee 0x26402780510d86 0x2ec203bc6cb0b56) (w 0x249c45688510fd6 0x25bc4718911131a 0x1de03b8d0a8137 0xea09bc20d0075)) (q (w 0x31d46ca825f152e 0x5fe038871d0b56 0x1174767860f12b1 0xadc180833504ae) (w 0x142c1fe83fb00a6 0x28f459d830f0246 0x365412f803b076e 0x1b2c0bf866b0ce2))) (q (q (w 0x13c04c80770e3a 0x16ac03881890a86 0xc9c37a404f8d86 0x1c42a18109011e) (w 0x142404480c90d96 0x62436585451b2a 0x10b4361807100a2 0x29203bc5ab009e)) (q (w 0xa9c01480a70202 0x29c58a84688113 0x5c044803709c2 0x150c36486cb00ae) (w 0x14436180710312 0x1dc28485ab0852 0x15e685804f0a8a 0x1c203bc0170149)))) (q (q (q (w 0x97c31d40898e86 0x2ce42708a970d5e 0x28f204cc71d1422 0x78c1038e1d0602) (w 0x3c1fe8dd307f6 0xec3ff81371d36 0x14dc6ca825f152e 0x19f438e80890132)) (q (w 0x13c214842d00ae 0x16ac03881890a86 0x342a027c0510d86 0x1aca02bc04f1342) (w 0x2941ea825308be 0x36542a281350076 0xa621480290a12 0x57c15581e30531))) (q (q (w 0x30c080800f1a1a 0xa9c01480350d92 0x3a0c36180710312 0x16ac02b84290a12) (w 0x1440278d950a82 0xf545f886b28053 0x1c40c4802909c2 0x16ac02b85090d86)) (q (w 0x1712014c04f1b2a 0x12fc15488810fa2 0x1ffc5488d0d056e 0x19cc33885370fba) (w 0x150c014866b1422 0x142474186c300e2 0x15042d580570852 0x28f4028804f1b2a))))) (q (q (q (q (w 0xfea014c6cb0d86 0x2a5c09b87ff1d46 0x26429b8d9504be 0x10a4216808913fa) (w 0xa433e871d00ae 0x1b0c0c48051009e 0xa603885430b56 0x13e1fd809f07ed)) (q (w 0x14635182250c01 0x1ac202bcb991739 0x151402b408984be 0x15e03880290a82) (w 0x10d204cc7ed00e1 0x32da04fc02900ae 0x289c261830d036a 0x32540fc86d310d6))) (q (q (w 0x1b2c30081911336 0x23f41c2809a814f 0x249c48886cb0986 0x3c05e86c9014e) (w 0x15042a18099013e 0x15c36185ab0312 0x15145cc8c710efa 0x365403880290cca)) (q (w 0x15c2a183948133 0x325457c409b8052 0x26c00789cf0c02 0x1df402b85430132) (w 0x19942a28b9918e2 0x15e6ca80710052 0x2e6402b871d0111 0x1b0c0c485451b2a)))) (q (q (q (w 0x1c401486650b56 0x8ec0e740298a72 0x1c619b8c8e80af 0x265a044c2470d2d) (w 0x2d7a04cc6c30052 0x5040c8409b82ee 0x29e38e85c6813f 0x77a04dc64d0135)) (q (w 0x3e4303818b0012 0x31415340bd88fe 0x3261f08ea08187 0x2c1209bcd8311e1) (w 0x2ca0a0c60d058a 0x504478417786f2 0x25544a9891b12b2 0x26438b871f0e36))) (q (q (w 0x246c09b89588283 0x5044ab4137920e 0x14f404c41418d96 0x2f1a0c4c95902ff) (w 0x2e2c4408a4b024a 0xcac4a983350132 0x15dc1df87110462 0x19cc0c489550132)) (q (w 0x2642bb83bf0e22 0x8c419581a30282 0x2642bb83bf0e22 0x1b4a092c9570282) (w 0xa449d418b87c6 0x20d46cc8b688347 0x18fc01a81a319ba 0x49409b83b50e22)))))) (q (q (q (q (q (w 0x15dc36481890dbe 0x5064a981410132 0x25520d1c6df026d 0x4940a081a30cfa) (w 0x255c04c85770312 0xf040b241258d96 0x1b2c47841418132 0x5963068b05058a)) (q (w 0x1c6c0c4891b12aa 0x1b820e0c0990e3e 0x7044a941cb8c3a 0x73636581368383) (w 0x73e45c82df113d 0xb140efc6cd11e1 0x2d920f5c6d303c7 0x36bc441832b1082))) (q (q (w 0x1c4431f853b1642 0x15dc0b2891b075a 0x81433a41658132 0x138c33886af0d6e) (w 0xec4aa809901fa 0x7040b286c90282 0x3f64a981250312 0x3f436f83d30399)) (q (w 0x6bc49741418312 0x246c4cc85130646 0x504364893b0076 0xa409280990aee) (w 0x1b2c0d141258382 0x2d20a0c0fd0312 0x366445f40b58ce2 0x24ec01b847d127a)))) (q (q (q (w 0x1b244a885a30052 0x50436588f1024a 0x1b240258141016a 0x2642bb81c1024a) (w 0x2d64ab895301fa 0x3c207ec7b50389 0xc7c190813b008e 0x8845a08ac50c22)) (q (w 0x1efc4838339070a 0x1d6c43489bf10d6 0x3c616286d310ea 0x246c0788273120d) (w 0x3c62f4895911e2 0x1c7c38b88c10a42 0x1c6c05a89550132 0x39ea092c6cb0132))) (q (q (w 0x27cc33a85370efa 0x11fc33b80990aee 0xe433b80bc8277 0x49409d80990aee) (w 0x5fc4604125816a 0xea0b2c9070283 0x1b2c078860318ea 0x15dc290814102fe)) (q (w 0x2c3c0c441a38132 0xadc2048b7e8383 0x14ec01d81270382 0x50436580f10c06) (w 0x1c2c04c85770a42 0x494014817f0346 0x289c3d941c1816a 0x116416c8114839b))))) (q (q (q (q (w 0x2f3c17b8e1d138e 0x96c10081f9040a 0xa44fe83fb07f2 0x19d409386030d92) (w 0x21aa014c0990aee 0x237415f86d3039a 0x71a08ac68511ee 0x2e4c3c487af1906)) (q (w 0x2ee4571833f0166 0x278447883e311b2 0x21ac4388a270f7e 0x3bc31f85e90a42) (w 0xa408a818b061e 0x70401d867503ce 0x180c0b281a30e16 0x14840c480f10a76))) (q (q (w 0x15dc36486cb0282 0x2d4092817f0132 0x18ac43b86b08053 0x12c4aa86650cea) (w 0x2642bb86c90282 0xa605a81250052 0xe433b813b0179 0x2d404c85770052)) (q (w 0x12e16188ac8053 0xa636180291679 0x23fc4948e5715b1 0x2664c8898d1306) (w 0x2d62b280290a86 0x2d605a85431311 0x14cc41d823d0ea1 0x239c1bc8cf2817b)))) (q (q (q (w 0x285c56c894b1202 0x20ac435886914b2 0x3c62ce899b0da6 0x1f643e385030515) (w 0x9ac2c7888f111a 0x263c47e88e315b2 0x3c62ce80f1128e 0x237c5a8826b02ed)) (q (w 0x250c4c088f90e02 0x2f462040f181e2 0x239a05ec0290e7a 0x285c470892b1bb2) (w 0x1b4c64c886901e2 0x3c208ac60b1336 0x238c4888a6b066e 0x182c08a898f124e))) (q (q (w 0xa44ad40f1877a 0x5643cd8472822b 0x122c20281c30952 0x1a1c0f781991ce6) (w 0x215c2d885ef0be2 0x224452b882d107a 0x29ac519888f111a 0x148408a88e10c86)) (q (w 0x496305859d0aca 0x244453584ff175d 0x4944a3898f11fa 0x3c413f83bd0b3a) (w 0x2f605e80290aca 0xadc4cd8d130b61 0x190c4478a57105a 0x1674305811515b2)))))))) (q (q (q (q (q (q (q (w 0x3c64ab89530aca 0x13640ac879d1021 0x122c09c84510952 0x17c4343819903de) (w 0x215c2c785b10bde 0x224452b882d107a 0x29ac519888f111a 0x182c08a88e10c86)) (q (w 0x255c4a985650b3a 0x2d405e858701e2 0x25542b280290132 0x10c41088c5e8133) (w 0x1a1c0cc81ef0952 0x215c2d88ccb13e2 0x2244519882d107a 0x182c52b888f111a))) (q (q (w 0x190c56c8a6b0b3a 0x159429083bd016b 0x150c4a2811507a6 0x262205ec53d0132) (w 0x2f44c88983016a 0xf4c2b280290a42 0x245c53540998132 0x182c34384d309ae)) (q (w 0x20f4665889110ae 0x25bc3218ad9111a 0x261c2b2852109fa 0x2d64c08029131e) (w 0x107421881391011 0x1a1c53585b109a6 0x223c416860b0b3a 0x27c4665889110ae)))) (q (q (q (w 0x190c56c888d107a 0x25bc05a894716ba 0x22342ce88fd0a42 0x263c4c3856515b2) (w 0x263429e89810052 0x28c443f40998132 0x1f1c3e8875b0512 0xe345538dc7110e)) (q (w 0x82401640b58692 0x2f614a8cc500de 0x1bc4078c5510f3d 0x1bc209cc723024b) (w 0xcaa09dc36d0e4a 0x50613182250452 0x56626084cd0b31 0x15ac224800b011d))) (q (q (w 0x64401c8235093e 0x137423441658566 0x5940c385cb0076 0x48c1f780a9002e) (w 0xa546608017025e 0xc0414b81a502ba 0x2e7a0b2c301173e 0xa540b281bb07da)) (q (w 0x6e20b2c301002e 0x23c0bbc15d0302 0x27f46f2802c82ff 0x11a423381290936) (w 0x6261808017173e 0x9540dd8a6107e9 0x6420c5c039006a 0x62c0dd83f5055a))))) (q (q (q (q (w 0x61c12a81ba8317 0x27f41f3802c830f 0x11a4233849b0333 0x3c5cf844100d2) (w 0x3534040810f0246 0x2062eb8301002e 0x62403186cd011d 0x61c040803b0886)) (q (w 0x20618080170bae 0x27f4016825b0315 0x1e120c4c459084e 0xec047818b84aa) (w 0x11640c48467087e 0x18c034809702fe 0x5940408301002e 0x5fe4bf899682cb))) (q (q (w 0x282c0b0849d0059 0x21400b803719a6 0x48c5cf80690102 0x34a20c4c30102ca) (w 0x48c6868189001a 0x20400b8165006e 0x5741b68dfc82cb 0x139454d84648313)) (q (w 0x696279894c8347 0x177c00681a3132d 0x265a0d1c10f0332 0x1164213846509ca) (w 0x43c0cc85df0346 0x2d341d9846e8347 0xac0d1845b132e 0x4445cf80690332)))) (q (q (q (w 0xc0400b810f0246 0x5942ef85dd0102 0xe01480028333 0x5c0cc8b7919ad) (w 0x6660b285df0602 0x1b428584a11981 0x2e7a0ccc1990347 0x5942ef830116f2)) (q (w 0x10fc23241c18346 0x6b415883f48387 0x11ba0d6c36d0c3e 0x6b42ee80810d96) (w 0x68c0e08069012e 0xc040b281990106 0x20e48f802c8103 0xc040348129173d))) (q (q (w 0x596252855a812f 0x666213849d08c9 0x58412d8b750355 0x3c54a8199005a) (w 0x18c03680970312 0x5c18080810152 0x13c39289968333 0xec12a836d152a)) (q (w 0x6240078123087e 0x2a4031806d012e 0x2041c380170602 0x29840728996809f) (w 0xec12a8a95009e 0x3c1c38123087e 0x18c03680970312 0x20400b83010152)))))) (q (q (q (q (q (w 0x2cdc01d404f8332 0x2a544cb40e582ba 0x5c18080a900da 0x32043d441898102) (w 0x1b1c5da83eb07e6 0xc0400b81890bbe 0xe404083870246 0x58412d81aa8313)) (q (w 0x110c23484dd005a 0x62404b80170bae 0xb4273817e8313 0x23cc6698a0b02c2) (w 0x39400784410076 0x1b402781890246 0x2a40318a95012e 0x2041c380170602))) (q (q (w 0x2a40368a9516ea 0x13e04080170602 0x15ac24d87350059 0x3965ba8cd308ce) (w 0xc042eb81870075 0x2041c38123002e 0x62402780e50312 0x2a454a809700da)) (q (w 0x13e0408301002e 0x37ac0d5818302cd 0x5c02782610602 0x81c66481a68103) (w 0x48c040820903f6 0x9846f581ab0076 0x20600b8301030e 0x1f5c04bc23d1b85)))) (q (q (q (w 0x59e1a482f081cb 0x5fe37883651699 0x61e21c843b135d 0x6260aa861708a5) (w 0x33e20ccc62f1699 0x329401641a78c32 0x12340698d9a835b 0x26820e0c6e10dca)) (q (w 0x7620e3c361085a 0x24ea0e6cc7b0fea 0xcac0e641d9834a 0x42c52041ef8706) (w 0x762106c3310656 0x157a108c95b0052 0x4440554221804e 0x10442ea802c8223))) (q (q (w 0x8e611e80ed0942 0x11a2123c73116ed 0x39c09842538996 0x334c01b8bef0b32) (w 0x2a6401b84ee8263 0x1b1c176812f0d56 0x2dcc13381b284ab 0xa96076856084af)) (q (w 0x1ab46b3809f0379 0x12bc01b803519a6 0x27e00b8bb5060e 0x6f601381d51735) (w 0x28b2154c5d90f01 0x1af441b42ab84da 0x17745b042ad911e 0x177423442b184c2))))) (q (q (q (q (w 0x6640bf42b389d6 0x49638b812482ff 0x29c432e84b50b85 0xb240b98d1e8333) (w 0x35c0fb896285db 0xa4a178c28d0512 0x36c4666430b84fa 0xf3c196430d86c6)) (q (w 0x1a02191c0cb0e0e 0x1c8423c85ff0d8a 0x26f4007802d006e 0x1b1c191803503c2) (w 0x50c0fd87250e26 0x8bc031830d0526 0xbfc14a80690fae 0x1294378432386c6))) (q (q (w 0xc340fd802d0646 0xa54117806900c6 0xd8c17f87d70526 0x3ac0a18c6e8647) (w 0x7fc5a7802d0192 0xd8c37884a518f2 0xca60138c76864f 0xb42f6804d1351)) (q (w 0x1294004832918a2 0x8ba1b2c3630de2 0xd9419383798a86 0xca40398c6e864f) (w 0x1ce064814303f6 0x1cc5a781fb08e1 0xc8c1b1837918f2 0x1f8c6374073864e)))) (q (q (q (w 0x241b18a35009a 0x222445f40c980e6 0xc8c6fb414392a6 0xf3a191c3270e46) (w 0x3042b683658072 0xac2858589085e 0x31bc1738cb90db6 0x3241918067052a)) (q (w 0x240058c0d0b72 0x1c94389872100e6 0x1ce1b183270e46 0x15b401b80cd0119) (w 0x26a40af86db001e 0x32e45a785570852 0xa5414c85430a16 0x2a3a046c7e900e6))) (q (q (w 0x1784487814b1616 0x13443788c510c12 0x32e42338bb70db6 0x16e403982f905fa) (w 0x1b5423340c18852 0x329410480190de2 0x10fc5a780c10526 0x23403787e90852)) (q (w 0x1a1c3fc406f8b72 0x224427a87d110ae 0x16e41c08269111e 0x3260a5898a8183) (w 0x3240838b630181 0x3062dc86090c5e 0x2fd406086d70de1 0xa4c17c85430a12))))))) (q (q (q (q (q (q (w 0x3c640801902be 0x19c3f4807300de 0x1be2dc808d169e 0x13c465c86d919a5) (w 0x2362dc8b4f0056 0x6437886d519a5 0x2341498ca50412 0x2d3c01587e909e2)) (q (w 0x1be361806f0b72 0x308c0368e391aed 0xbe439886dc811b 0x3261808a368183) (w 0x319414480d71941 0xbb2066c14f0002 0x157a083cc2b13c6 0x52e28584a101da))) (q (q (w 0xaca173c4f31019 0x1f042f542b3802e 0xc8e4348a1710d6 0xc9e483827311e1) (w 0xe06337866d0075 0xe566d783ab07f5 0x241c4aa839b1299 0x6b21d0c95912b6)) (q (w 0xe8e17a8be713fa 0xeac19543bd894a 0xf0e23b803a877f 0xf1e220842908c5) (w 0x1b821f0c5a5186d 0x10b428543e78a46 0xfae705806d13fa 0x57c1be43ed932e)))) (q (q (q (w 0xdf615782951096 0x24044668b451229 0xfbe5e2897d1256 0xcb454480e10059) (w 0x10262a280f487e7 0x14442868195114d 0x2ed473c419592d2 0x8bc2ac87250823)) (q (w 0x9ac2b38792884f 0x226444d88b10c92 0x9840ca84271156 0xc0c2ad80e707fe) (w 0x196c1c183ad074e 0x1b144fb84a506ba 0x8bc2ac80730e4a 0x24ec288893b09e6))) (q (q (w 0x9ac5fa8792884f 0x25b446d88f50c92 0x654279842712e6 0x156c07383ff04c2) (w 0xe0c1d683a70606 0x27dc252835d0cb6 0x1cc49d87250d8a 0x8bc4a6822f0ab2)) (q (w 0xf2e1e586f0832b 0x334a208c4111bed 0x36c196438b8716 0xdc01c83cf19ae) (w 0xc1c2ef80170716 0xcac08583ce81b7 0x36c73c43078662 0x1bb43898721032a))))) (q (q (q (q (w 0x1b1c11785590822 0x141a06dcdf70d8a 0x131c3024195850a 0x1be4744422f8c02) (w 0x220443d8a4b142e 0x109e15b81b48717 0x1b4c0a4816b1196 0x292c4ff85bf19f6)) (q (w 0x1be4447882d15d2 0x166c4948991131a 0x2742215c97b0d8e 0x10be31f86090706) (w 0x38ec0a4816b084d 0x292c4ff85bf0da6 0x33ac440882d15d2 0x10bc49586c7131e))) (q (q (w 0x1a3c34a83b10856 0x166c1c186090c7e 0xeec2178914884f 0x10bc213897c8863) (w 0x1a541d8842b0862 0xe0c304863f0d1e 0x10ae19883c8884f 0x10c6139875d17e5)) (q (w 0x26c221ac3ff0855 0x17e4333803b0216 0xe2c68d443b8cd2 0x239c1e288cd0606) (w 0xf24480897d0706 0x2794466438b922a 0x2454139838b1442 0x10d415b843b0792)))) (q (q (q (w 0x10bc4be89010b36 0x17e431f86090706 0x41408586950d22 0x199c01d823d084e) (w 0x199433186270cd2 0x1f4c176898c8717 0x2bbc4f083ff05f2 0xf244898a211196)) (q (w 0x166c47f89910662 0x2a043e689d685db 0x118c49b43c584d6 0x79428f8417086e) (w 0x1f4c52a89e11a5a 0x25220f2c97b0f9e 0x34b462c841710f2 0x2c1c03d8757019e))) (q (q (w 0x232c18088af03ca 0x23fc47282b7078a 0x2632067c38312f6 0xf1446580cf0606) (w 0x4141c183ff056e 0x10ac47288ff12f6 0xe2c4c8897b05da 0x42c082823d084e)) (q (w 0x1a5434986650076 0x199c331868f0d22 0x182431f86690bf2 0x1d92067cb990c4e) (w 0xf12085c7450836 0x240446681e58576 0xdc1b242ed92fa 0x192c1b386868607)))))) (q (q (q (q (q (w 0xd9e1778ddc86cb 0x29321c5c57d0075 0x8a413243c585f2 0x372a1e4c3f907fe) (w 0x15ec1c5442785fe 0x1a417282948717 0x10be0348ca88857 0x4e662b823d0271)) (q (w 0x1c941b683c518a1 0xdd61ba83ca878b 0x92a0b2c1650de1 0xf2e6ff81bd098e) (w 0x10d65a6836f1ac1 0xfd476e8edf04c9 0x129411e83f284cb 0x9641da83fc87e7))) (q (q (w 0x8245cc863a876b 0x1ccc1ff443b894a 0x15c402a4445825e 0x7143da880b0066) (w 0x37418640558962 0xd8c5888331009a 0x8d411386b081bb 0x1b142a1802e844f)) (q (w 0x233c57e88b4805f 0x1f1c14588d8846b 0x348c02986ff111e 0x2fd436e850b056e) (w 0x1b0c0e6802f0ab6 0x1ac431f86c7061e 0x34593402f8e42 0x64611381910d06)))) (q (q (q (w 0x100a113c08b0ddd 0xc3618787c7197a 0x166c36087d50b89 0xadc0c8822712a2) (w 0x14f427581d90dba 0x1ac45d1802f0a9a 0x81c101830f0d72 0x1e7c1b88dad03fa)) (q (w 0x1bc40768335005a 0x1b1c36286c30e42 0x1bf406d8376805f 0xfa436e40db81da) (w 0x1bf206dc72101b6 0x127406d813b12e2 0xac68a85510aaa 0xbe39086f1005e))) (q (q (w 0x163403a84eb0ab5 0x1e420540758942 0x1f1c3e880a5046a 0xd44478309026a) (w 0x117c34186ff036e 0x33d430282b71a46 0x2fd412581910dba 0x1d42a1854d0a12)) (q (w 0x1ae43588ba30c7e 0x81c101830f039a 0xb41b88dad03fa 0x1b1c01787950942) (w 0xcd407686c30d8a 0x100a017c7210de2 0x1f0c37f89530ca6 0x734186885b111e))))) (q (q (q (q (w 0x23c0878cbb061e 0x1d659d8309014a 0x300c03a82d31bed 0x3436e83291a46) (w 0x27454d845f0016 0x3ac07380e1047a 0x1b0c5fa86c50d8e 0xa5203ac1d9153a)) (q (w 0x160c1f7408f85fa 0x1b0444787d51bee 0x27659d830f0f22 0x248c4b58cf712bd) (w 0x33dc4ae40db91f2 0x194c490861512d2 0x1b1c36286ff01b6 0x185206dc6c317ea))) (q (q (w 0x4ee36288dd04d6 0x64646f8ae10be1 0x6441358a811169 0x20b43c8883d0276) (w 0x1b0c06d888f111a 0x4ee3628b3b0d8e 0xeac09d82ed11cd 0x1c1c1c181bf0076)) (q (w 0x1b1404e832d0662 0x7643618bf50d8e 0x6422484668277 0x4ec1948427001a) (w 0x182439084e11662 0x1b1452980e1047a 0x2d3c41d8627153a 0x36a0c8c02f0c66)))) (q (q (q (w 0x80e0e680db980a 0xc141818cbb061e 0x2cec3638d231792 0x81e36281d90d86) (w 0x32ec187820312b5 0x1b0c10383ff0606 0x7643628b3b0d8e 0x1d40c88e788407)) (q (w 0x2a7452986310e42 0x18cc5a7883b0c4e 0x1c842084075805e 0xc3c06d895a8323) (w 0x8c438383fb03de 0x1b0c1018683046e 0x7643628b3b0d8e 0x34219846281b7))) (q (q (w 0xe4265833103c2 0x64406d813b013a 0x38411e86310c12 0x1b1c3628a5301ce) (w 0x189c54e86c317ea 0x18cc5a7883b03b2 0x1c8403a86b7005e 0x6421987a081b7)) (q (w 0x109c0478e79001a 0x18c403a80db0652 0x2d3c3138a9d047a 0xbc52980eb0c66) (w 0x245413688e680eb 0x36e1db83fa811f 0x4ee65d8d4f0281 0x76409d809d1cf1))))))))) (q (q (q (q (q (q (q (q (w 0x334c73c409d97ea 0x32e417c82630072 0x1b14363809d052a 0x38411e86310e42) (w 0x1d43528a5301d6 0x18cc54e883b169e 0x2a740c8802f0c4e 0xbc3198b4f0c4e)) (q (w 0x1c846d4402f8d86 0x173c2a180f480eb 0xaac4a8409d805e 0x241c46c891b117e) (w 0x2334155897c81c3 0x3ae47389151256 0x5546f7844d141d 0x29542cd81731586))) (q (q (w 0x1f4c4f087ab0f9e 0x4ec50f88d88277 0x22fc4a88907168a 0x1c8448d892f11e2) (w 0xbc2ec85cf0bb6 0x1b1c54f807580ea 0x25443aa89528277 0x27409d81d88283)) (q (w 0x2742ed80e0813b 0x39e204ec02f0b9e 0x27465980e189fa 0x38204ec02f0bb2) (w 0x27401785d906e6 0xbc2ec80e0813b 0x4ee1c2843081c3 0x1c8409783050869)))) (q (q (q (w 0x176477680e1013a 0x27649d802f805e 0xbe0178a9f1275 0x1b1c01780750139) (w 0x1f6c2b188d2805f 0x27605d833280eb 0x2ee45289db1141 0x2202070c14d1161)) (q (w 0xb344db83490312 0x9ac16680b4829b 0x6263248abc816b 0x226c46782cf11d5) (w 0xde44ac407580ea 0xde4014846e8323 0x123c14b41e18d8a 0x7be17e806d1d02))) (q (q (w 0x213a101c0291619 0x13ec5ed420780da 0x1d0401281e90ad2 0x1fcc3fd87af0ede) (w 0x7a66d38c44804b 0x3d2113c6c31315 0x71c3eb42318a72 0x8d61e28638838f)) (q (w 0xe7c0cb8199099d 0x1f3c41a888d0336 0x30fa0cbc1730f4e 0x666135859b0576) (w 0x952125c01d13f1 0xc140978a990222 0x8a61148dd08223 0xfe212ac3a7170d))))) (q (q (q (q (w 0x246a114c3ff0452 0xb1c4754263871a 0xaae445889f1172 0x268a119c2331321) (w 0x2406542cd802e 0x2e00580ca8013 0x3a026c04d001d 0x194007406380c6)) (q (w 0x3e033800e80cb 0xd92028c22b00a1 0x1bcc5b840678b36 0x8ae01782348197) (w 0x47a04fc583013d 0x17cc2fa86470c8a 0x8d632080e8823f 0x16c42d7814f0215))) (q (q (w 0x1afc24442cf9042 0x16414642d38d76 0xe3c37c42ed84e2 0x113a194c6510613) (w 0xd1630d834502ae 0x2a721b2c5f71d8d 0x315a1bbc6270c66 0x19942a98b4d13d6)) (q (w 0x53c169831c876f 0x1af42dd82a285a7 0xfa639686dc878b 0x2ea42c1801d0221) (w 0x25e04b8c4487df 0x32609787330191 0xe7a201c57119f9 0xa205c2bf04d6)))) (q (q (q (w 0x197453c40038bae 0x55c2db441194e2 0x36a0d3c763034e 0x138435740db824e) (w 0xe2c38844278ba2 0x4b412f802c8863 0x1ccc4fe83f907ee 0xebe1d78dd687ef)) (q (w 0x29ba224ceab12b1 0x1384234444d8e3a 0x11460aa8214889f 0x3592226c4e30899) (w 0x1166399826109d6 0x65a22dc0650151 0x117613581550332 0x1b1c68b85db0495))) (q (q (w 0x117e0cc87ce8497 0x1b92230c9c5033d 0xe44079447199be 0x18c5e180a881e7) (w 0x13ac5d0846b081e 0x2c0a031c01702ee 0xbec1034177869a 0x6c60d88130840f)) (q (w 0x176427586b90dba 0x11de3f9837e88e7 0x118209dc1730275 0x13e427d80130162) (w 0x24bc4518ac70642 0x29543df87ab129a 0x1dfc09d87cf0fa6 0x166c2dc827302e6)))))) (q (q (q (q (q (w 0x230a058c339070a 0x295a09dc317029a 0x1732230c64f0ade 0x196409e447b8d3a) (w 0xa4a09ec4030ede 0x16ca114c36d0452 0x198c300447d883a 0x89e13482268913)) (q (w 0x329a247c6c3121d 0x1b14113848f04d2 0x12ac56686b8844f 0x4c2247c4eb0e5a) (w 0x1cb42ec80190d8a 0x132c6ea413189d6 0x1812249c77b0072 0x24fc341869503f2))) (q (q (w 0x12666ea81590906 0x126401c80350b09 0x28c29c8d770b32 0x10a421684930552) (w 0x4c436e84eb0d86 0x124e39685d90d8a 0x124c28580a10f41 0x176439686dd09d6)) (q (w 0xc3460740a18262 0x18a465d430d839a 0x18fc341830d091e 0xd4089810d1baa) (w 0x3d469181d90b0a 0xbcc61186c30d8a 0x166426485650142 0x1b7409887a10146)))) (q (q (q (w 0x23ec39684eb0bb2 0x3ac31f830c8147 0x161401a87ad1baa 0x2b32075c56503b2) (w 0x131401c8ba50606 0x10cc3e280eb001a 0x4ac2cc80270dfa 0x1b1407a82a50ac2)) (q (w 0x308c275802f0d86 0x1cb436e813105e6 0xe605180a10bb2 0xe401584a30df9) (w 0x176439684eb0146 0x2863628cd28073 0xcaa051c54d08dd 0x131c24140eb82a2))) (q (q (w 0xe52086c6010c0a 0x664282412b824e 0x4c60b982bb02aa 0x1f5a0a8c4df1101) (w 0x3d46ca806d14fa 0x54453a42a585fe 0xbe4392822a82a3 0x8ac362846e8457)) (q (w 0xaee006810c8457 0xd52179c0650a15 0x1d9c3f087610112 0x191c0e240898ed6) (w 0x1014665830d8bea 0x1dac3b387b50e92 0x12cc01943958b3a 0x6fc3f2811f0be2))))) (q (q (q (q (w 0x2bc07b8333074a 0xf7c06c8383047e 0x182c189811b07b2 0x3f42fa40d98b3a) (w 0x106c24586470e9a 0xa0c06c83950a02 0xc4c1358271050a 0x53c0ab859d0c16)) (q (w 0x1404245830c81b3 0x283428c842481fb 0x1ed43fd80fd072a 0x53c0ab874d000e) (w 0x20f452c860b1056 0x101c438885710d6 0x1674369886910b6 0x259a07ec2d11932))) (q (q (w 0x3f427d84f718aa 0x21a42ce831310b6 0x1d6c06c82d10da6 0x21cc43a883d10ae) (w 0x3264415886b10e2 0x167430582d10da6 0x7fc08a80dc81b3 0x1bc4252802d0412)) (q (w 0x364473836306ea 0x263c2f4892b1316 0x39da06cc9730e7a 0x1cf406c898503d2) (w 0x326457b80b281b3 0x245449583371316 0x321c0478c4d1296 0x3644b988e7131e)))) (q (q (q (w 0x7f408640dd930a 0x142c11c8b4f047a 0x296419b828b00a6 0x263c49586d310d6) (w 0x3746228b4b0a86 0x321c0478c4d1296 0x1cf44c7897311ce 0x2b5a047c0d9122a)) (q (w 0x263c4b98e6b082e 0x2d5c45840d99296 0x27644388e3b0a3a 0x39d44a5809701b2) (w 0x23c39e898f12e6 0x239c6438b00811f 0x36649589a1012f 0x363204bc0971255))) (q (q (w 0x25c58782b7038e 0x22c44a580d9085a 0x263c4b9851d0a1e 0x23c71189391322) (w 0x3144ef408f9316 0x7bc00d8734812f 0x341428540d98bb6 0x2dc28340dd8852)) (q (w 0x3f63b2848d0922 0x45601580270ac1 0x11141fe823d19c1 0x46e12c8733025e) (w 0xe2a08fc3010339 0x18843b541ef876a 0x8e637286e1069a 0x8fe2408dff0ce9))))))) (q (q (q (q (q (q (w 0x38c2141c2f70889 0xa1609385971b3a 0x5bc53284b70879 0x7f45a6430d8b4e) (w 0xe962a589fc872b 0x3bea1efceab1609 0xbe44e5440786da 0x96c0c087088837)) (q (w 0x122e12d87088867 0x35da1d1c54b0745 0x124e68e848f82c2 0xd761ae83f30de1) (w 0xfce13083011acd 0x19c401d823d01b5 0x2cfc158845904c2 0x1b8a06dc5dd09d6))) (q (q (w 0x21a45138a17155e 0x35741c3449990d6 0x3ac18343878246 0x3f224dc035006e) (w 0x1e2c27987c11026 0x1014554847481fb 0x35c06985070a5a 0x26b440380fd0042)) (q (w 0x7dc27987c11026 0x21ac51386e10dca 0x3f62b785710da6 0x1014403860f08e9) (w 0x9d613a8af0893f 0x6c636e81b10d6d 0x8a2251cac10b31 0x13c17b872b086a)))) (q (q (q (w 0x13c45f44a9825e 0xf4408985848957 0x37b408d83f90716 0xf22257c12f0e66) (w 0x6ba258c3ff040a 0x6be38f812f03de 0x7be25582c911e1 0xfd208dc4eb0235)) (q (w 0x8961d4832b044a 0x34c437143f5920e 0x2efc1fa833506ae 0x21ac4348a27142e) (w 0x23c40f7895b0da6 0xec08d812f0aca 0xfd617b85750af2 0xfd404c8c6712b1))) (q (q (w 0x15d42bc803b0236 0x279a04cc2f70da2 0x241c1398397073e 0x21a44df8a170a42) (w 0x27f4112820f0da6 0x14ec2c3895b05ee 0x83e47881ef025e 0x256c442839713cd)) (q (w 0x26fc50b852104e6 0x8963698869120e 0xfd64fe80ef012e 0x2eac11f8e7b0a6d) (w 0x1b843048eab08fe 0x289c4ac86750076 0x14f41fa86d310d6 0x7bc47885870a76))))) (q (q (q (q (w 0xe7a04cc099041e 0x8944ad820f864e 0x21a450b89bf0132 0x161c47881ef0da6) (w 0x255453a89588133 0x896369886b144e 0x382c04c81150f6d 0x109c367423f93fa)) (q (w 0xfe41d5803b099a 0x166425286d106ae 0x12a411f84e5025e 0x256208dc2f70236) (w 0x12bc19a83f59606 0x2640f782f70236 0x46e254823f09ca 0xf2436983570741))) (q (q (w 0x7bc02782f70236 0x8fc0158099025e 0x3f405c411b8952 0x25546cd8cf101a6) (w 0x1b8449d8b03129a 0x289c1e9895b12b2 0x21a450b886b0f82 0x1b4c1d083130da6)) (q (w 0x23c40f7827f0a96 0x12a411f84870132 0x59204cc11b0e66 0xfb205cc72906d6) (w 0xf2204cc0990da2 0x256207ec029022a 0x21ac19a8a270dca 0x1c7c0d786d301fa)))) (q (q (q (w 0xfac02782f7025e 0x2641f586d1132e 0x4a425840fd83de 0x1c6405c81650de2) (w 0xfac07e836d0952 0x13c17b80990052 0xc940f68c8a8133 0x11c3da87d916b2)) (q (w 0x12e463980330092 0xe5c6108885073e 0x1efc13989b9177e 0x12638e83b4808f) (w 0x23c205cc0e70b31 0x22fc48d8959016a 0x160c01c40b591b2 0x7746bb40fd8116))) (q (q (w 0x33c04e8d9c822b 0x27630286071732 0x25fa037cdc100dd 0x2ea413140cf8d8a) (w 0x20d44468b690df2 0x254c4ac8b0d1556 0x1b0c4ad86c712a2 0x7841bc86c51836)) (q (w 0x1b143bc80f48237 0x1ad436a86b28253 0x209c3008cad03f2 0x1b1407a8d950c56) (w 0x3d20b2c11b03c2 0x3620d7c6c51b2a 0x57c0a3818f05fa 0x1b1407a86c7001e)))))) (q (q (q (q (q (w 0x2ea474a895881b3 0x289c28580d90b52 0x256c48389b9111a 0x1b1407a8c1b0d86) (w 0x6bc334863f06f2 0x17f43b8848103c2 0x256206cc11b02ca 0xe0c19a818f9a02)) (q (w 0x36406283330662 0xde4361895b0bfa 0x46c0b28d9d0c7e 0x1b5c0da40d983c2) (w 0x3a0f6c5db0d72 0x27e414c83db082a 0x7e40f6801d0b52 0x241c573822d03fa))) (q (q (w 0x3646ff86051a7e 0x6bc015862b09da 0x46c0b28667088e 0x3d436186c703c2) (w 0x12ec23140d98d8a 0x14dc15380c70a12 0x365401380dd1986 0x285c2b98565163a)) (q (w 0x1b84440887b105a 0x2cec361895b0d8e 0x64475581e10bb2 0x31e36280f501b2) (w 0xec27082530d6d 0x36bc04b813304a2 0x2ea400c85a9120e 0x1b0c063825f0e5e)))) (q (q (q (w 0x3d46ca80270056 0x3640f085d90d8a 0x27c2c180b4818f 0x1b0c4ad86c7018e) (w 0x3640f085d906f2 0x80c4a840c78d8a 0x1b9c43d8a17151e 0xbf42108ca5066a)) (q (w 0x1b0c4ad86c71a8a 0x3d40c88eab1b2a 0x31c20d86c5018e 0x231a063c0d903c2) (w 0x11ba06ec8c3062e 0x1b1406c82f91396 0x11ba08dc6c306f2 0x1b1436181339752))) (q (q (w 0x794465416586f2 0x18fc30489d112f6 0xa3c07c8dff1032 0x306c4ad84091b2a) (w 0xea401d847f0706 0x241c6d78097007a 0xde436181650b52 0x1b1407a883f0236)) (q (w 0xe0c0c7403d818e 0x8342988335105e 0x77404e863f1b3a 0x75401e895b0d8e) (w 0x1b0c2a185a9120e 0x1b1407a8d95018e 0x206409d8954812f 0x150c04b8ec310ba))))) (q (q (q (q (w 0x3d4361895b0d8e 0x11c204bc03d0d8a 0x256c1c688a3023a 0x253c1a48c1b0d86) (w 0x27c4ac80751236 0xf404b88d90bbe 0x11bc36286c701b2 0x3d42a186c50d86)) (q (w 0x14240eb40758d8a 0x7f414b869d138e 0x10846528161139e 0x10246ca828f1732) (w 0x177c17e86dd0e76 0x1d42a1803d0d86 0x1b1407a80d9018e 0x18fc0948906812f))) (q (q (w 0x228c45f8c6d14a2 0xaac4ac894f12a2 0x150c23786c7012e 0x306c07a82a5018e) (w 0x1d448d86c312b6 0x1b1411886c5007a 0x1b0c36280a2807b 0xe7403d818680eb)) (q (w 0xb1c55d807d078a 0x170c35e892f1146 0x1f4457485bf15c6 0x1ee0b986f7111e) (w 0x1f64ac851511b1 0xf4c5d4845d117d 0xaf4361868512b6 0x24c23840979836)))) (q (q (q (w 0xe3403e8b2f0692 0x228c15e80971236 0x306c4ad895911b2 0x282049c02f0d86) (w 0x13ac1548b610996 0x24c03a40978bb2 0x1b144a88d7703ce 0x22c1f780b4813b)) (q (w 0xbc4ad86c7013a 0x241a04ec6c300ea 0x351431f81150162 0x256c4ac891b14a2) (w 0xbc01e8c1b0d86 0x1cb404e808d0556 0x1b1403a80390d8e 0xbf41f4409f917e))) (q (q (w 0x27445f80a18bb6 0x2ca44a940a380ea 0x281467285bf0876 0x67c3d387a514aa) (w 0x228c2cd8013058e 0x2342a7802f12b2 0x306c05181730e5a 0xe94149827d0292)) (q (w 0x274050809f05f2 0x3042ec892f00ea 0x1d404e80a1013e 0x1be203ac6c512a2) (w 0x5cc1608189055a 0x246c1c68649117e 0x22fa046c95512a2 0x100c4e6409d94a2)))))))) (q (q (q (q (q (w 0x27845138891185a 0x2204616409f906a 0x26b413a87650f22 0x20b450040a18ee6) (w 0x284201888f111a 0x8c04f8a650872 0x24ec497859b003e 0x27432f865d129a)) (q (w 0xf445f817303b2 0x246c60d86c312b6 0x2344a8802f12b2 0x306c361895b0d8a) (w 0x5fc193401f80ea 0x27242cd89530f22 0x223c416846f0e46 0x246c497838d0df2))) (q (q (w 0x255460686491276 0x1b1c362801f0116 0x76460d86c312b6 0x2f2200fc03d00ea) (w 0x7e00f802380ea 0x223c4aa8c4f12a5 0x241c59d82730f22 0x306c36280730272)) (q (w 0x256c01e807503b2 0x22e391802f0d86 0x1e44046c26b11b1 0x1be444781d91676) (w 0xc3c65e409d8c92 0x1be4447809d02fe 0x306c36386c50c92 0x303401e807503b2)))) (q (q (q (w 0x22c39186c312b6 0x11ca045c02f12aa 0xd2440c872d01fa 0x256c4e88d010c12) (w 0x13ac07e81b0813b 0x19244aa872d0bb2 0x256c362809d0c7e 0x22c606801f0d86)) (q (w 0xe204ec08b12b2 0x18439685d912e2 0x303400f808b013a 0x98c48d86c312b6) (w 0x7e60d86c312b6 0x14a42938bbf0381 0xe640e8881111e 0x8c00f86c70221))) (q (q (w 0x4cc45f4023803a 0x22e00f86c30d8a 0x5a426483f10b31 0x13ac4e582a9012e) (w 0x6423787310bb2 0x64c00f86c30d8a 0x160c23740978116 0x1b0c00f86c5012e)) (q (w 0x25c0c98022812f 0x1fc425840238116 0x22e3988305025e 0x2ec10f805d0a0d) (w 0x1e5c3ac893b0116 0x81420388d904d6 0xdbc37886090412 0x1d40ec8c1b169a))))) (q (q (q (q (w 0x2cec0178731007a 0x1b1400f802318ce 0x8ac0468c1a80bb 0x8c017801f0d86) (w 0x1ddc4f08b688117 0x2cec02e82470116 0x8c0178c67044e 0x1b1403a81d9003e)) (q (w 0x2ffa00fc03d0d8e 0x256c6a580238d8a 0x1b0c01e801f17ea 0xe5c1ae890680bb) (w 0x306c361895b0706 0x36ec02e40758e4a 0xbc361895b0d8a 0x2b2c23b405d80ea))) (q (q (w 0x29ac305867f0e82 0x254c1f084fb15c6 0x25544a7894d12a2 0x2244574883d10ae) (w 0x89c37f888f111a 0x1740d281d91b7e 0x306c4ad86c500ea 0x1b0c01e801f17ea)) (q (w 0xd1c2c8405d805e 0x2f4c08c807e80eb 0x1d43b184d51046 0x2ac43a0874b0f0e) (w 0x5e415c864902ea 0xf8427d838d192e 0x25344a8891b12aa 0x1f1c44688d9129e)))) (q (q (w 0x224c412888f0fa2 0x1d606588950eb6 0x306c03a8bff0f21 0x256c36280cb111e) (w 0x1b0c01e801f17ea 0x1d6363802f00ba 0xbc00f86c700dd 0x1fa437680e480df)) (q (w 0x2f34497407f85fe 0x25444a7807f00de 0x1be00f86c500ea 0x1bc0ec80230f21) (w 0x1b1402e80cb111e 0x7c5fa895b0d8e 0x8e01786c3007a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1117020815391006889),(3,224854557343762),(4,981874339568910491),(5,981891931754954907),(7,959373385405841557),(15,2040033),(17,16980582450),(18,3858471302541530364795837063407987886681055266),(20,2089179),(24,11216124843407670870056),(25,222656339492894),(28,8518926508086080325363339385823284),(30,2040027),(31,1252017190694215701),(34,10182981076687983411221),(35,8458710684609197356187678014717976),(36,9408924951217289158816),(37,9150269673678358126647),(38,106663500800149),(39,905329640121639065),(40,1157557611157397679),(42,2576101250941131395784070798860322),(43,8781505959233354866731),(45,129758144315567),(48,138554572267623),(49,4888635186667774761822311968743577),(50,959373384130699413),(51,13578415989046484197455),(56,544971292999589929),(57,139104932552885),(59,7416352313939464470676),(61,495221959581265913180682903593),(62,1135006066506391572),(64,596757225156414555084433989785),(65,61662338058802992224895112),(67,72846562137745039782396073),(68,27039163090644271860111624485225753635324315271192),(70,12080046131),(71,9372063014108469395582),(73,75264524561019881007145004),(74,6369414459848860486064506487029797),(76,7416460412427028340857),(77,1612350795918270511),(83,9408924974309583626430),(89,4464382312605236477972),(91,856739739813442738857416294421),(92,1153045214564843677),(94,71636714043979869497786549),(97,70730351788226114873680031),(100,8892344059559786389657),(102,6247190154822971281194417232568344),(103,16913473776),(109,77380661380305077797396649),(110,8855473075662380572712),(111,9445602264933326889115),(112,9372081028507381202968),(113,101167217778845),(116,13355938164705535516714),(117,927844889882189994),(120,139103321956533),(121,115464222261397151128420383),(129,614076294640320205283031974036),(131,38387859366772102945759273),(132,12215083159),(133,14499451614501533876242),(134,8707921668563799654570),(143,1117002671704187049),(146,1148557009039925429),(149,77379554409009875885883551),(152,7858776876402015076393),(155,1135012671697371257),(158,117582129842010983993188398),(159,4611956265194912890900),(160,1053968765165486118),(161,8633832901060040597566),(162,13355951675504417628234),(165,9298167939327208169620),(166,563012080190791721),(168,68727060881444),(172,1153052911347556512),(179,4611978783193049743380),(187,563016478237327389),(188,11437274093764252966934),(191,1153060608600187067),(197,70124818809623892515430536),(202,102761830983068566870712357),(203,566250962322759599344496967418058132234276),(204,15385543880822936215593),(206,16644636824),(208,10920972421984172711944),(209,959372835650085017),(211,117278939093348055045808156),(212,1071985916682657967),(213,70125113998057619821199513),(214,7527118359970660556956),(222,1139541563380555949),(225,7674777890300112691336),(227,7859218301742057169049),(228,1603410121479561269),(229,208915598811213),(230,1144019870952112191),(231,7084306412612870471737),(232,1116998272919437369),(236,14631469139),(238,1085498367852109997),(239,1892406),(241,127001713713209),(244,1153060608600088763),(245,206723689160769),(249,11806407135271785529389),(259,554661519984109810914585419912),(263,945879888628059184158852177951),(264,14228111443),(265,1914091971288031279),(266,115463336817676664395079716),(268,8633932013241286017178),(270,70125113921492577663877273),(272,1135030266031079597),(273,8376949636931952490052127621267486),(274,138554572218424),(276,633901773527511777319536885920),(279,129758144356522),(281,9372081002115880681535),(282,13355951675504417628202),(284,1824166764683468844),(286,1941693),(288,1004423127722582175),(289,963211045193030827897044484118),(290,1148557008972718273),(293,75264524561030878875525273),(298,9445872482560438108343),(299,594269254085536595229594140808),(306,594269556538388465365521072288),(307,131954281685163),(308,1080992568865448047),(315,572025879535534140),(316,1720444883556851791),(317,1013423178809458849),(318,11476992165),(321,72846082535912671397937305),(322,72846488553453819128053921),(343,824258248618221716),(344,8892402623947866644649),(345,8892344063958369771673),(349,8707921668563799457955),(358,7416415369282519769238),(359,118790096345335697382801426),(361,1878047777616207907),(364,116558635663509),(371,4612172461069321281586),(374,11363577186163292930067),(376,51177793126404014430159200165374083108),(377,959374485789884569),(385,1144028117692047542),(387,76773873942032803559751850),(388,1720444884026400815),(389,846777897163514024),(390,108210888596555718231138339),(391,102266796671027),(395,69827377897575),(396,8633932013240480686234),(398,229253677752355),(401,113945944462624711506616402),(404,1720444884227727407),(407,7527140881267734954138),(413,208915598319661),(416,208915598368797),(418,107605761648993897411944493),(421,72846562344937564031951017),(425,22971952030670855738851356),(432,112162871140533),(434,69293758047160790948467864244087668764),(435,7010586999661312336025),(440,139101912703165),(441,139104395993269),(442,9445872508402115453085),(443,139104396091617),(445,14228742341),(446,41874576550438063071378630355285385364),(447,1459212463790161989),(448,132507192058014),(451,60755680641623363023003801),(453,140202833862830),(457,1765453939111059511),(458,139103321956523),(460,123157718950069),(461,13909417057456738754619),(463,115463853326510728799469599),(465,1013427027100213417),(471,113262651236535),(473,9408852909567780593817),(475,9445881522748665979105),(478,1067470222628659369),(479,869298094726267039),(481,1058458625998438558),(483,8560329698827103183043),(485,76473266012293858630000813),(486,16644735128),(488,1144028117624897718),(490,130304276013204),(495,128651250049080),(497,100067638714425),(499,4612172458870298001482),(501,959377234502000793),(505,8892235973167320187033),(506,138546585763896),(507,72846082585455016682127541),(513,1720444882751332383),(517,115463853326546462927396895),(518,11363685296194319745077),(520,14094924830806597451855),(521,70126183976784384207691929),(524,195717969240100),(533,846777347407585433),(535,828761847775830152),(536,9445881514501254660270),(537,58337460022478833701904520),(538,77380587593328782422245536),(546,72846082535912671599263897),(548,16913350765),(550,77077913394049358902075568),(551,8892375592454497812616),(552,115463336817676664797782057),(553,15532644931812305838116),(556,8892393616748611903657),(557,64382458059931005006037128),(559,11474834137196511273001),(560,4686017992405652463672),(567,139654890127590),(573,77682376285845573649088678),(574,1603335349118459940),(578,37783396267787765082898452),(580,1085497268340842666),(581,58337459977440638203617416),(583,1013427026294808741),(585,1013427026294808729),(586,13423018105),(588,7647102304213958635494433285324908),(589,9371810783939551117471),(591,118781573954090989240541253),(593,633893309866182856396590284959),(598,1657386792527847503),(606,1044948926493917320),(615,33852800929542432855785502),(694,594281345041031373929825476744),(705,1121528811856863385),(709,8892389092256921264297),(714,72846451614928575923609761),(724,1144037462735388731),(763,27985420365),(786,14228717689),(795,1071985916682657962),(811,1612347497383321641),(812,1751970081485447198),(829,112161730027669),(838,61151059586624806749464713052633448496),(845,9372081028507381694548),(847,633902378027445689815859151030),(852,139102919368898),(899,103366643802266),(922,72846340749793457857699976),(923,1062978717293699247),(928,213859441066002),(930,216058464321554),(931,104466155413658),(932,218257487577106),(935,220457182003228),(937,229256563531829),(941,3547457),(944,3252489),(945,213310356422684),(946,216059135492124),(947,217708402933788),(948,563016477834649641),(949,222656205258780),(951,213860246470686),(953,217708537167902),(954,72846082535912671397879968),(961,139101442908341),(968,231453774987314),(972,3383643),(975,139101912670389),(981,3481897),(984,3219755),(991,3416379),(992,3416411),(997,3547445),(1000,3449143),(1003,959370087072440473),(1004,229254751731762),(1011,1139516821147672730),(1012,1121513417821560985),(1015,9371999958215322099796),(1016,77379554359467530467483801),(1019,3252549),(1022,3187015),(1024,3252551),(1026,3187019),(1033,3416405),(1034,3449173),(1035,4464364296557258113044),(1037,1603340847884378153),(1039,842274297536159913),(1040,26374594578),(1042,3514721),(1045,544994935116857380),(1046,3449189),(1049,3136257265096450080786),(1054,3416427),(1058,1387144423317872681),(1059,72846082585455016682102953),(1060,37480832969676653955743772),(1061,828761848514101396),(1062,33854018603831621241389086),(1063,67706930276891641863372936),(1067,3481969),(1069,227055728476210),(1074,26106159122),(1079,209464347910182),(1084,14295793821),(1086,544994935116832809),(1087,93696436785893249061896230),(1090,115463853326510728799469615),(1102,12483723315),(1108,1053958871238778986),(1156,96718529974004236287385648),(1166,1720444883153936415),(1176,123159531028601),(1200,9335137999663073337517),(1202,945890769034245210117151350866),(1225,15033376853),(1226,1085496716369977517),(1227,16644833492),(1230,15034024057),(1231,11437274092114985525270),(1232,117111143178393),(1235,544989436484976690),(1237,11363739320698083385380),(1238,215509513912350),(1239,2877989338365145890834),(1242,1711436585125814325),(1246,139104127639708),(1247,3383607),(1249,25502392397),(1253,1121528811856863416),(1258,1148557009241342140),(1259,93695551328666912121307177),(1260,3481957),(1264,3481959),(1267,115457101678586854822494238),(1270,8855473066866287550488),(1271,1630371791967707210),(1272,1630365194897940522),(1278,112163139592373),(1279,195720318345252),(1281,11806208973589176557600),(1283,255045269358160792482652389396),(1287,195719982514212),(1290,544996034964029478),(1291,3383679),(1292,3137913),(1293,4686017992406457630776),(1296,77380144655277889508679840),(1297,9445818456959444656288),(1298,1148524020402397338),(1299,3416445),(1301,77380661380311127192035504),(1303,208915598417979),(1306,1139515171880214682),(1310,16644833432),(1311,210015244378174),(1313,544992184458739750),(1314,25703686200),(1315,572023680512041015),(1316,1860040527677186101),(1317,3449209),(1320,4685968447310448222249),(1321,139104396091548),(1322,3416421),(1323,572023680512278584),(1324,3416373),(1325,210015244394575),(1326,720660062145798165),(1327,1612398075388420194),(1328,113262516822174),(1329,1612358493171146790),(1331,196819964190790),(1334,4611956265194912890916),(1337,11363446581224343371796),(1338,25502392433),(1343,1720444882952658999),(1344,1603340847884443689),(1347,9408924951216685138086),(1349,27918278712),(1351,14094177265709348806766),(1352,7859141737248246145174),(1357,14228693186),(1359,139104395894977),(1361,9408924974858399916207),(1363,208915598417973),(1365,27985420395),(1366,1603350194001715241),(1369,139103321989309),(1370,1711436585058705461),(1372,195720653922372),(1383,864791194214801465),(1385,1148557009375559868),(1388,1720444884228071518),(1391,11363464596172608708628),(1394,881506398875245757379910189092),(1395,1062978718233215141),(1396,3449191),(1398,3137847),(1399,13208364209366475661353),(1405,1612350796187099206),(1407,27985420401),(1409,68727597400120),(1410,68727597793336),(1415,68727597834296),(1416,1139513522209980564),(1417,206716306726965),(1420,563016478237327413),(1425,1603343596931948585),(1426,1720444884026400827),(1429,1657393389933281360),(1431,4686035980413466746902),(1434,11363464597822077575204),(1437,15705358435),(1441,11437274092115052650534),(1446,16980385964),(1447,16980287660),(1448,544968543952085028),(1451,1139527815861182617),(1460,13208922725544896036974),(1461,1058450378654703779),(1462,1720444883825385566),(1469,9187383865151929393302),(1472,11437233557518980358191),(1473,554657892357997149697965473940),(1474,9445800424966601539768),(1476,7822239208911122407465),(1480,11437481256048577101871),(1481,208915598319645),(1483,1058450378654703789),(1484,132507057873052),(1487,7416419872882147139732),(1491,623993415739031319780380713124),(1492,136905372475561),(1494,1135006073419169829),(1499,7859249834636969795720),(1502,1603343596663513133),(1503,1720444882952609847),(1505,873798943896707223),(1506,14094177265709348806750),(1507,206721072398457),(1509,115460238057477730594570324),(1512,756688308402659385),(1513,12986944728737795022873),(1515,1085498367852232860),(1516,8892402629444485013660),(1519,89464975092337560468619289),(1520,8265042165014186631225),(1521,869298094726373546),(1522,819747501359702073),(1524,10920724722354997215240),(1526,96718677547955176495046704),(1528,99517682000020),(1530,139653010899039),(1532,1693453527530406009),(1534,896282853212880934),(1535,1884259),(1536,229263610101810),(1541,153387106943006),(1546,152287461081116),(1549,2039862),(1550,206716306628649),(1551,38386272807148185243189276),(1552,11437553315291949621270),(1554,1878059875398467634),(1555,1720444882751307807),(1556,6166585413865649138679527527186440),(1560,65138175664023890492845746448629006360),(1561,1720444884228071486),(1564,1878059874593038386),(1565,126038375449184045097173028),(1566,64379764447928394629660708),(1572,218259165700130),(1573,8855500134100294574284),(1576,1153060608599883932),(1577,954862087250583604),(1579,1153060608600187068),(1581,1603340845535633449),(1582,92367097372725),(1585,1657386792662081613),(1586,1387139475112747028),(1587,139103993340097),(1588,140201960308790),(1589,208919692550209),(1593,51509836377268881955445993092006739986),(1598,1917027),(1608,229256563482677),(1609,58337459977440638203625608),(1611,11437553318590417379366),(1612,544997684500004920),(1614,77380144848956864553558189),(1615,76473450484245892672528553),(1617,8892344075503443386521),(1623,208915598368813),(1624,1603350193733214249),(1625,139104395993275),(1634,918837140670292132),(1635,1697989013800435837),(1636,860288694569083016),(1638,1139515171880214698),(1639,74961223172453498382483625),(1640,869298094457921684),(1642,107605761446326966176481300),(1648,9445818463005819003055),(1649,68727060840516),(1652,14093884491596361637947),(1654,1720444883556614191),(1655,1720444883556638767),(1656,1720444884227645487),(1659,14093884482799194873911),(1661,206716306726953),(1664,572025879535271996),(1665,140201558548671),(1667,1720571878760570927),(1668,11437233557519181594646),(1672,1071986469458370723),(1674,1153054011328929968),(1676,10920747242002669969446),(1678,959366237774971033),(1679,11437553315291949621286),(1686,195720318345284),(1700,1004412131129745566),(1701,38387453497865138430525490),(1705,864788446912536744),(1716,8634112153374935605300),(1718,119860459299015),(1723,15101239468),(1727,1135012671898730661),(1728,563016478237351992),(1734,76170185867533629189955737),(1736,4464553463685533098037),(1737,120410818838684),(1738,14698586284),(1739,107605761603952953134563373),(1742,132507192090782),(1744,945824577541351404649922805790),(1746,105564391546937),(1749,1148557009375371451),(1751,112163139592379),(1753,8634112120936322236466),(1754,206720266608705),(1756,15704399981),(1757,131956831412335),(1758,1085497818096607445),(1762,1139539911093215405),(1763,230905830973493),(1767,14093884488297558319163),(1773,869298094726373530),(1786,1720477320760639553),(1788,195729177788484),(1794,71333744647247422305935524),(1797,959372836119945369),(1803,869298094457921700),(1804,918840439138066596),(1816,72846562344933714600403120),(1822,206721072300153),(1830,140201558532283),(1833,8486367067297953923135),(1839,1053958874460004458),(1840,9372081032906099441784),(1852,15034122440),(1853,986394983572717723),(1854,8080547705979137245346),(1856,846776247090618516),(1862,864791195288543289),(1863,1080966177231274111),(1870,206716306726967),(1871,918837140468826260),(1877,15704498285),(1893,8486367065098930667583),(1911,633893007081312119729664778392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438192 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9cc48380730119 0x65a011cc1b0046 0x22fc0aa8a6d069e 0x192460d826b07a6) (w 0x7c5fa888d0dee 0x256c01e802312b2 0x2ea436289510d86 0x223437b864912aa)) (q (w 0x7c362895117ea 0xbe361895b007a 0xcec49d809308dd 0xaf40178a270a22) (w 0x1b144a88c1b04fe 0x2564361801f129e 0x1802017c8a30046 0x1b9430483350616))) (q (q (w 0x1ec0a0863f0dc2 0x2ea44e588bf02e6 0x1b144a88bf51836 0x1b0c4ad801f007a) (w 0x236417c802312b2 0x33a02eca27005e 0x3bbc196406f8046 0x1bec483838306ae)) (q (w 0x1cbc02e888d177e 0xbc46c82f900de 0x7c01e8bf51836 0xb2017c6c312b6) (w 0x37c0918bd70786 0x7540d4832d07f2 0x125c5eb405d8c6e 0x1746d7835b00e7)))) (q (q (q (w 0x18fc32489550e5e 0x1bdc483838312a6 0x22345df86fb16da 0x1b144a88bf51836) (w 0x1b0c4ad801f007a 0x22fa02ec02f060a 0x254460d8ba90332 0x92c46c805d0d8a)) (q (w 0xbc00f85831cf2 0x1b0c01186c508de 0x39e45bd827c805f 0xa4c1e7810f020a) (w 0x2bc19687070662 0x1b942948907066a 0x253436381d9145e 0x2a9c46c82ff0f82))) (q (q (w 0x306c53f888d144e 0x246c00f8bf512b6 0x2564361803d005e 0x1b40a5405d8046) (w 0x2a9c46c805d0fd2 0x306c53f888d144e 0x246c00f8bf512b6 0x2564361803d005e)) (q (w 0x2944018405d8046 0x1acc407863f09b6 0x188430487bd0eca 0xd342ec86e10472) (w 0x1344497823b03e2 0x146c34283dd07b2 0x1bc161811d17a6 0x20943ad805d1146))))) (q (q (q (q (w 0x22344498895144e 0x246c4ac838d14fe 0x256c362894f12a2 0xbc01e8bf51836) (w 0x7e00f86c30046 0x8e01b82410185 0x25642448d01011d 0x14e41c180290d9e)) (q (w 0xeec01e8543066a 0x126c11e86010c7e 0x75401487470756 0x8c017c0c51b2a) (w 0xc675586e08047 0x15046ca81d5065d 0xc6202ec3ab018a 0x3402e83ab018a))) (q (q (w 0xf7c4ac405d8046 0x1740e8806f92ae 0x1741dd821880bb 0x8c00680c5006a) (w 0x8e2a1803d005e 0x7c14982b700dd 0x150c1af833103f6 0x31401780231b2a)) (q (w 0x33dc576887e8047 0xd60a1891a805f 0x3522015c02b0441 0x20043b9403d8226) (w 0x1be1b88e0480bb 0x1dca03ac0f118a1 0x193c4d6407b8ec2 0x13a4095803a80ff)))) (q (q (q (w 0x10c2045ce3109c6 0x1774031408d8352 0x23e1778b9e80c7 0x22744ac82d102cd) (w 0x81c2a1805311b2 0x21409180a91236 0x5c4cb85450046 0x26743688a3d05de)) (q (w 0xec0c581348047 0x151400b82ef0046 0x26740018997147a 0x93c6c940238da2) (w 0x11aa049c1850376 0x6ea04bc42d09ba 0x116a04ec1b90402 0x10a404e81811786))) (q (q (w 0xbbc04b802d097a 0x2141664097802e 0x24c04b80230076 0xbbc4cb85450006) (w 0x1b4451e899d002e 0xb445fe84668047 0x19448d88d90852 0x5ac0c0812300da)) (q (w 0xd9c05580a912a2 0x265c66480850d9a 0x28f44ce801705de 0x127423540938da2) (w 0x61404e802d085a 0x5c17780970076 0x1ac073808e812f 0x1b4451e899d132e)))))) (q (q (q (q (q (w 0x26740498096811f 0x23c3688997147a 0x213c2198bc28127 0x254a04bc2ef0152) (w 0x246c15d82d11932 0x6cc24581f9040a 0x19446c818102b6 0x10a4016809700da)) (q (w 0xbbc4cb8417085a 0x8c3688a3d002e 0x24c2ee8955011e 0x95c0a34097933a) (w 0x27e177818102b6 0x10fc6b6805b0075 0x254c02dcc4b08ca 0x2864aa86090c16))) (q (q (w 0x318c344802506fd 0x96320814501d2 0x254c02dc62f00b5 0x34b41098067004a) (w 0x27c5e184010142 0x31944ac8555169e 0x215c4f08bbd14ea 0x289c52c87c1107a)) (q (w 0xb34435887114aa 0x246c09a82d11626 0x25544a680170896 0x27e0368053129e) (w 0x1a1c21b84d1176d 0x190441a885315f6 0xdfc00387fa8147 0x27fc0a284fb029e)))) (q (q (q (w 0x295441e8c251a5a 0x227402d89530146 0x100400580a10fce 0x1e4aa894d0896) (w 0x2d3c003843305e5 0x1e00b82ef0aaa 0x1d0412487f30d19 0x312427c84fb0f76)) (q (w 0xa043c888570426 0x22044418157029e 0x29d40a88b0f19c6 0xf4c00389590c2e) (w 0x264c03688d9013e 0x1b444cb844b147a 0x23c011894d0326 0x25542eb8bff12a2))) (q (q (w 0x2674049894f0bba 0x1b444cb850b012e 0x17421e4007812e 0x2854521864b0c9a) (w 0x246c46c840105a2 0x604091806d00ca 0xd9c05580a902d6 0x1c0778cc9010a)) (q (w 0x17742eb895512a2 0x265c17780170126 0x267422586d1147a 0x22430c887c800f) (w 0xa3414886bd068e 0x5340aa8845068a 0x265c029806d11b2 0x28f4048899d0896))))) (q (q (q (q (w 0x296452a82db0da2 0x33ec43887ab10d6 0xeec6e28b4e8047 0x21144ac8953120e) (w 0x296452a814d1646 0xdf202dccfb10d6 0x1f5c28580e30f06 0x23641cc81c71522)) (q (w 0x265c4ce802300b6 0x2144aa8007117e 0x16e48d86d1147a 0x1b4c43887ab17d1) (w 0x4446c816b05aa 0xec40558a91056a 0x21402d82eb0246 0x22fc3688997147a))) (q (q (w 0x2c0264011800e 0x376c5b589590a86 0x227419a8b0f074e 0x21e4029828d0522) (w 0xbc202dc27f0a16 0x186430b86c90b52 0x16cc2db89510d7a 0xf4c02d8417141e)) (q (w 0x254c52c815504fe 0x1b4c4358a551646 0x1c4cb88bf05aa 0x46368801112aa) (w 0x267400883eb11b1 0x463688997147a 0x3b40af842d0059 0x1f5c157884b0a16)))) (q (q (q (w 0x2d3a02dc39900da 0x241c30486a90796 0x5344228c5b12b2 0x295420b84291bf2) (w 0x2364369886b14b2 0x26744cb8a3d00b6 0x4448d82db0da2 0x1764aa8007117e)) (q (w 0x265c02e80230a15 0x22fc008891b0da2 0x30c2008c955000e 0x9bc1388b930216) (w 0x2ffc6588a0f1876 0x1eac55386cd12a2 0x21ac4388a55144e 0x55416a89590da6))) (q (q (w 0x25345fa83228047 0x21f461d86bf0a86 0x55416a895318fa 0x253202ec95b10d6) (w 0x150c376806592ca 0x1b345ff8c3b0d7e 0x253c4ad805d03d2 0x21ac3e0815505aa)) (q (w 0x241c6d58869142e 0x38f44358a59108a 0x22fc0118a9f1236 0x16c46c80110d0a) (w 0x2444ce844b000e 0x1e3688997147a 0x6fc008c60b0469 0x241c0de832b12a6))))))) (q (q (q (q (q (q (w 0x1c1438c891b066e 0x255436786f113aa 0x254a011c951066a 0x460df81d50022) (w 0x92011c5d70045 0x34b403389531872 0x2d3c01186090c5e 0x253404d8a7512b2)) (q (w 0x22fc2eb800312a2 0x3194146815702aa 0x1f0441e885713c2 0x21c452a8a2714b2) (w 0x255436980b310d6 0x9ac15f844b0da2 0x142c029894f11e2 0x3ec25b807a8047))) (q (q (w 0x275c6848aef002a 0x1f3c41a8b81033e 0x6640988a070f4e 0x25445ff817302aa) (w 0x8c2ee85d1117e 0x9ac15f80910896 0x8e285805311e2 0x22fc012c155102d)) (q (w 0x256c3198ad280b7 0x5ac1a48c9712b2 0x5240d581b71236 0xcd452c89bf051a) (w 0x1b4c059886b10d2 0x97400b82bf04d6 0x127401684f100bb 0x21e4011846b097a)))) (q (q (q (w 0x142c029805b002e 0x8e478826b057e 0x246c483801100dd 0x1f62008c347067a) (w 0x2d3c00887671892 0x524304861912b2 0x365c6968a7518ca 0x289c52c883d1876)) (q (w 0x1b4c059886b14aa 0x25544a88bff129a 0x1b442ee85d70006 0x10b420b82bf04d6) (w 0x1f7c1c983548007 0x1d943a782a10486 0x2e0c0088079034e 0x25642ab8509169e))) (q (q (w 0x52430486190c2e 0x30ec4df8d971a5a 0x21a452a8a59107a 0x129c36980b310d6) (w 0x105c4aa856d006e 0x16e40018017085a 0x4613582bf0b36 0x2e7c24283011235)) (q (w 0x1ac2ab80e712b2 0x4402e802d006f 0x9ac15f8003085a 0x60c0fd8e7c8023) (w 0xcfc1f981ab120e 0x1f409f891b066a 0x9ac13f89590056 0x138464f402b84ba))))) (q (q (q (q (w 0x110c227405d8102 0x1acc2e4846880cf 0x1bc40b5847a80d7 0xcd4569895b005e) (w 0x1c54515402f84d6 0x1f0c50b8cf712b6 0x1ac22b802f0516 0x1aa44a6805d1236)) (q (w 0x5c214802b0c66 0x444a8894f0006 0xafc01b802d04ba 0xae21688f104d6) (w 0x256448386a90795 0x81448d8485066e 0x5c0dc821d0602 0x1b2443f895a805f))) (q (q (w 0x1e45c183871236 0x5ac0c1805d9a12 0x33540a48509005e 0xb452a8a59137e) (w 0x2cc4a9886b10d2 0x255464c86d3006e 0xc00889510056 0x105c478826b057e)) (q (w 0x172001c429085a 0x60c3698869137e 0x10a413582bf02d6 0xae3a389068023) (w 0x4d408281011406 0xbe48d8027022e 0x5e44cf83830055 0xbc03b80790212)))) (q (q (q (w 0x21a443a89bf0eb6 0x246c47882bf0da6 0x4404e83010057 0x175c00b88f1004e) (w 0x2cbc364895a8023 0x1dc18080791236 0x2d3c0738959173e 0x10b44788011005a)) (q (w 0x3ec605803e8023 0xa7c6848b91096e 0x278413585c1142a 0x1b4c43489bf10e2) (w 0x2d3c1fa4027857e 0x9c0b5821d04ba 0x16cc0a48003050e 0x2ffc369886b14aa))) (q (q (w 0xafc048801112a2 0xbe2ee841711e2 0x324a01bc0530005 0x25645a7802b0602) (w 0x9c30b814902d6 0x25445ff8d2d0b66 0x5c04880030022 0x1b4c4358a55082e)) (q (w 0xafc01b802f12aa 0x9a001c02311e2 0x464a88bff02e6 0x256c6ca86bb00c9) (w 0x198c3648c3d03ba 0x2c3c483895312aa 0x2d4419a8769155a 0x21ac3e08a5502aa)))))) (q (q (q (q (q (w 0x443698869142e 0xafc00188bf00b6 0x244478894f04d6 0xcdc122891a8023) (w 0x26f41e589070b52 0x30f45a7855718fa 0x444ac85430046 0xc45f815516a2)) (q (w 0x23c413f826b057e 0x16cc0868c7c8007 0x7ec71e886b14aa 0xa6474083d50292) (w 0x105c3cf8543169e 0xc1a008c06d0a16 0xd8439b8e9f04fa 0x31f430489070d92))) (q (q (w 0x16cc2db8a2f17fe 0x1b4c4358a55144e 0x23c448d82c50326 0xbec21782068047) (w 0x3a7c6354027802e 0x8c4358149144e 0x256401388bf1c7a 0x105c21684290022)) (q (w 0x264036850b1236 0x2674003800311b2 0x1b4451e8993132e 0x1e16a80248007) (w 0x26b2008c54d0005 0x117c4eb40238f62 0x10942d9402584d6 0xbe43285b28057)))) (q (q (q (w 0xde20182790edd 0x2d3201fc2610fe1 0x176275805b92c2 0x13a427183af07ed) (w 0x113401d406585c2 0x35dc2cc825f024e 0xee2758aa30716 0x25e2035c51f1265)) (q (w 0x1ccc132406f803e 0xb941ab83a707f2 0x29840414077825e 0x27f45108105025a) (w 0x138c2748733108e 0x1f65e881ce80f7 0x1112041c6630d65 0x10441b2408584c2))) (q (q (w 0x27f470540898b36 0x4b45cc408f8a96 0x18843b2408b8116 0x25e13588848127) (w 0x2fb418f816b00ad 0x15e13983391686 0xb9451a82d91621 0x1efc1c280568137)) (q (w 0x1d6c43489bf10d6 0x5845a6405790ea 0xa5417a8162813b 0x33b204fc3570532) (w 0x9c43a440a1873a 0x2a60368e808147 0x9cc023800118e5 0x10ac0d64001947e))))) (q (q (q (q (w 0x131c07540478f3e 0x1cdc3028601060e 0x2be1b080bc8157 0x352a011c0230389) (w 0xa44a640b19676 0x2d5c1b08d7e8167 0x268425080a91a3a 0x76c1dc80868153)) (q (w 0x23638d808c810f 0x17c4462887d11bd 0x2cec369886b107a 0x2ee00f8956816b) (w 0x1ac4275811f0bcd 0x7c12c871b1546 0xc0406d819c817b 0x120c543800d031a))) (q (q (w 0xa405e86290bf6 0x1242bd86c90d96 0x199421880a70b2a 0x17fa006c01f0e36) (w 0x9641fd800d047a 0x199405384310b2a 0x4b42cc400d8e36 0x1c34130844d1732)) (q (w 0x3468184e30e36 0x1adc1f28598814f 0x199438d870d0bce 0x343648d0309c6) (w 0xf32053c01f014e 0x3438680a71946 0x36f401d400d803e 0x3638d80a7001a)))) (q (q (q (w 0x199401480730ac1 0x16e41358c008053 0x2e4014403b90d6 0x77465984e31aee) (w 0x1b2c38d857b0d3e 0x672014c665001a 0x12c4934073803e 0x12e00f8acf11fa)) (q (w 0x104a053c1370175 0xedc05340b98bba 0x1c6c00680291c9a 0x1c6c1db40298d96) (w 0x3a7402b8906814f 0x23c438d8431058a 0x19943658029011a 0x246c05389590176))) (q (q (w 0x7c4ab8003001a 0xa600180ba801b 0x263448980711195 0x7c4cb4057803e) (w 0x23600f86ce80e3 0x251a053c01f11c5 0x7c4c640bd803e 0x30e00f89868183)) (q (w 0x2602063c01f11f9 0x7c18840cb803e 0x36600f83cc819f 0x333a06fc01f1cc1) (w 0x7c08140e3803e 0x32e72f80ca803f 0x256a072c3e30175 0x8f45c240e7801a)))))))) (q (q (q (q (q (q (q (w 0x36e38e80da81d3 0x11a033c5d100cd 0x38f405d404785ca 0x2062eb808081d7) (w 0x18a076c72b0869 0xefc24d406385ca 0x3d6248849e81e3 0xc3204bc2bf012d)) (q (w 0x12044a640f9800a 0x40629c894c81fb 0x2532081c53b1299 0x14fc4a641058a7a) (w 0x42e2a3894c8213 0x2532062c0c51299 0x15244a640bf817e 0x43e73d894c821b))) (q (q (w 0x2a088c5210905 0x1484004400b8a42 0x44e29085608013 0x2262066c26f0199) (w 0x42c1b841158a3e 0x42c01641178de2 0x86c011410b821a 0x136005804c8047)) (q (w 0xb2086c1270701 0x17fa016c1030212 0x96c5a641098c7e 0x1fa08cc72b0fe2) (w 0x2acc08c407f8ca2 0x3f607e85fe8233 0x43a08dc54b1b5d 0x3f605f80fd17b2)))) (q (q (q (w 0x6cc0da85dd0035 0x18ac14283fe821f 0x40c01689fd04be 0x22741908906823b) (w 0x1afc18d8528823f 0x4a636589848247 0x6e40d985dd04cd 0x255467489068257)) (q (w 0x14b2096c91b12a6 0x4405d41318d7e 0x8e01189f08267 0x235209ac2d11235) (w 0x149408f4115822a 0x31f419b83891492 0x367208fc91b120e 0x28a062c0fd018a))) (q (q (w 0x3fc01140a384de 0x2b646198643095a 0x53c41e8857142e 0x21ac438886902ae) (w 0x8e09a86d31056 0x3f647882c5041d 0x279a07fc1330c49 0x3fc05d41378b0e)) (q (w 0x2ae0ea80aa8273 0x36209dc363169a 0x4cc0b0829305f6 0xd44aa414186c6) (w 0xa4c04d88f0806b 0xe0c1c68ccd04fa 0xd8c0998141006a 0xd65a6895b1236))))) (q (q (q (q (w 0x255463e802311b1 0xc4c05d895b12a6 0x8c6dc89548047 0x285c0964023806a) (w 0x77a01ac6d310d2 0x254c321891b148e 0x37d204dc0bb12aa 0x297c071412d84d2)) (q (w 0x105c45f895109a2 0x2ba442b8ab90d0e 0x4b44478891105a 0x2cec305803505b6) (w 0x254c099826912aa 0x4e404d80bb1236 0x4ea011c95b0046 0xd6011817f0dd6))) (q (q (w 0x23c204dc1331275 0x64c366817b192e 0x208423e8744825b 0x4b445f815505da) (w 0x295452c831d137e 0x4d4369886b10d2 0x1fc01987a311b2 0x192408284f30806)) (q (w 0x19244a886510c9e 0x26c6da8869142e 0x2d32019c955006a 0xd637c83831b8a) (w 0x3ac15b809d0525 0x223c52583630da6 0xd60198023006a 0x28c20e81950b65)))) (q (q (q (w 0x13cc4098a550fb2 0x1642d68506813b 0x1dcc04e882105da 0x4142798461135a) (w 0xca41c88a591026 0x285c46c81350df2 0x25546da886b10d2 0x246c01a809b0066)) (q (w 0x1b3407e40338176 0x145c00081de806b 0x21ac43489bf006a 0x286448383890da6) (w 0x4cc49d81e30da6 0x648d8dbb0066 0x2c944478a4b03d5 0x4ac3024035920e))) (q (q (w 0x18b4071837b15ce 0x11c21b816b09ca 0x23c45338a63002e 0x2ba446c88bf1146) (w 0xb4416d82dd058a 0x2c9450d888f056e 0x255448389510712 0x448d8133006a)) (q (w 0x2ec01980230272 0x47c46c400192b6 0xce1b980008047 0xacc23584411535) (w 0x174427580d9002e 0x11e6598000806b 0x1efc50b80231789 0xd2011c86b10d2)))))) (q (q (q (q (q (w 0xd607f80010266 0xd4082802301d5 0xea011c033008e 0x24ec478895109e6) (w 0x1b4c01ac10511b2 0x4cc019802301ca 0x7745a6402392b6 0xcdc474403b8cc6)) (q (w 0x85c44283d7119e 0xc3c07280fd109a 0x1d6c5478a3f1236 0x21a443a8a17137e) (w 0xec0e686d301ce 0x3942f486850b72 0x8e000802306e6 0x41b981330069))) (q (q (w 0xdcc07280230da6 0xe5462b40238002 0x189c33186010e4e 0x1b3401180ba806b) (w 0xee03186248047 0x254c4838dcf12a1 0x4d45228bca80c7 0x1e4204dc8d70fde)) (q (w 0x13cc031888f113a 0x4cc019809b1676 0x246c02381050046 0x85c484402392b6) (w 0x242c46e8da10df2 0x2544d540339ca6 0x8a031c26d066e 0x18a01ac001006a)))) (q (q (q (w 0x1ec446c89070712 0xcc6778279135a 0x1efc50b875b0806 0x21ac434887514b2) (w 0x4141b985e90d0a 0x40118035008e 0x60008373178e 0x8e41487c315c9)) (q (w 0x2ec4ad80011235 0xce09980708003 0x54c2d840018002 0x13201ac59d0c26) (w 0x333419883c10012 0xd8c5a681ff07aa 0x1d2004c1250166 0x1b2c00040478aa6))) (q (q (w 0x9cc63e89a6809b 0xb141ba8009120e 0x246c108871706e6 0x1bcc099807111e2) (w 0x1c5c02340098002 0x4099800900e2 0x1b240004009809a 0x2600480ba808f)) (q (w 0x36ca026c71702fd 0x4cc10888f104d6 0x446c81350de6 0x3642031c0470012) (w 0x246c108890717fe 0x4cc0238063009a 0x400488d90de6 0xcc05d80010d96))))) (q (q (q (q (w 0x26279893a8003 0x362019cc670001 0x1534023c0010232 0x9ac63e87d8809b) (w 0x21ac082800911b2 0x23c406c809917f2 0x18e000854d0c4a 0x36417b812f0451)) (q (w 0x256000872b00eb 0x18a011c85b0045 0x1360008c67009a 0xbac11482551d1d) (w 0x439580d9025e 0x256c026854d008e 0x11c001404d8006 0x20a40e440478022))) (q (q (w 0x844478826b10b6 0x11c46c86f30022 0xc36480331676 0x1343658955009a) (w 0xc2a680748023 0x13438c8011008e 0x18cc08540118002 0x4405d4033822e)) (q (w 0x136365895a8023 0xce00087290065 0x8a023c0470175 0x8e27981550b3a) (w 0x233c031c2eb01d9 0x8a03ac001025e 0x18c477409b913a 0x409780750136)))) (q (q (q (w 0x317403a409b8052 0xa406c80470136 0x1d403188f880eb 0xa400080d9025e) (w 0x22d203ac0291966 0x364097807500c6 0x18e01480470002 0x314c03ac0231275)) (q (w 0x32cc14e830f01ca 0x327204ec0291152 0x13ac2e88b4d06ee 0xa32071c0010e56) (w 0x1f3c3e18c2114ba 0x112073c7d910b6 0xa3420f833d182a 0x296401a85b3166a))) (q (q (w 0x1160aa859d14aa 0xd42d984551851 0x14c53987c913b2 0x1e462480a50f76) (w 0x1f3c68f8c2102da 0x24b407380450f4e 0x41c4a080e3003a 0x23640aa8023120a)) (q (w 0x1a1402383d30b3a 0x274097809101ca 0xa7418780290002 0x159431f80b08047) (w 0x32c651805d01c6 0x250c48684f3072e 0x27414e830f0046 0x32cc014800100c6))))))) (q (q (q (q (q (q (w 0x33841fd40238052 0x294c12f81590d06 0x2acc2a98b4d00b6 0x145c44b812f01c6) (w 0x22f428988bb09d6 0x1cac02386f30046 0x22c2011c0010052 0x26a01ac89b0d96)) (q (w 0xa428b80351966 0x116634894a806b 0x11401a812911f1 0xd602388d918ba) (w 0x9ac0238c5d00e9 0x8c46c803512a6 0x2ec0198047117e 0x463380288047))) (q (q (w 0xa42a680110046 0x4601483730003 0xa400080470129 0x6014854d0022) (w 0x279a008c6cd01c9 0x102c04b838d05ce 0x285c36688f104d6 0x26d4440887b0fa2)) (q (w 0x5c03380811236 0x31f4307887d117e 0x18944a9895912b6 0x36446c80010b0e) (w 0xce6e3891a8047 0xd604b84511169 0xbb43b18833005d 0xb4c19d8b931386)))) (q (q (q (w 0x21ac52a8a2714b2 0x246a017c155183a 0xbc45f82b11632 0x8c331862512b2) (w 0x24ec00088d90022 0x1262011c0bb0d92 0x2e6431f8d9d0242 0x116413082b10c12)) (q (w 0x44ac40458e66 0xac40ac80b8808f 0x246c45f8733025e 0x1b4c525802f1b8e) (w 0xf4064402f89d6 0x317465182b307e6 0xbc023403d826a 0x236406c803d0046))) (q (q (w 0x2e6406240238c4a 0x8c49d402f817e 0xd4402f813e8047 0x1c401180ba807b) (w 0x14e58789548047 0x16e00080230449 0x4011846f0022 0x16e02d80e50d96)) (q (w 0x3040118aff0185 0x2caa02ec00100b6 0x17e4d6807f14b6 0x18e19d81cb0ec9) (w 0x19e1a7815708a5 0x9ac1cf8cf100bd 0x2e4c3668063018e 0x18e000895b0182))))) (q (q (q (q (w 0x108c27b80590a0d 0xf402f8765059e 0x31c135839f19e2 0x20b440a80670d9a) (w 0x2f405380631102 0x30401180c30c2e 0x214c3e7805b12b6 0x1b24000805d111a)) (q (w 0x9ac17340118022 0x1b2c00080c1018e 0x1bc2cd8617014e 0x406080bd0166) (w 0x16c00880df0186 0x1aba008c0010046 0x35da011c4eb0ba2 0x1ccc2e884eb193a))) (q (q (w 0x16845ef802a807b 0x66c0be8005019a 0x160aa8215049a 0x26b4624856f0445) (w 0x140cd840b02da 0x1eac52c8a5502aa 0x21a44df8a1710e2 0x1fdc3d187650c1e)) (q (w 0x1dac3de824d0ece 0x21ac5138b930c42 0x22fc015c6230da6 0x285c4df8047006a) (w 0x1b3443888690f56 0x4427e83d30da6 0x4f201ac8d90b72 0x21243b186590612)))) (q (q (q (w 0x15bc4d740598806 0xf642948405071e 0x35435f826f0262 0xa242d9804301a2) (w 0x1641a3840d15be 0x21ac3e08a5914aa 0x285c20188750eb6 0x1d22021c6d310d2)) (q (w 0x2dc296878d0082 0x335435d85a10b3e 0x84248848d0b66 0x7cc36682328043) (w 0x8402180011252 0x295452c87c10eb6 0x15c43588750626 0x232c5d689290da6))) (q (q (w 0x86000803511b2 0x22e400280970055 0x21c43d58a5914aa 0x1e8c43489bf142e) (w 0x1d9c3fb876b0f7a 0x1b4c4358a271726 0x292c6e386230c42 0xd401085b90da6)) (q (w 0x1646c801109fa 0x160028b05008d 0x3340038c49016d 0x55420c80130146) (w 0x1d9c3e08a590ed2 0xcec5c9874f0f1e 0x21ac52a8a271386 0x2a9c49540078da6)))))) (q (q (q (q (q (w 0x16002895a8027 0x182475586630695 0x289c4aa86e10ba6 0x11c002800310d6) (w 0x11c46c8a4b0066 0xc00881010da6 0x1acc0288d52800b 0x18042e884eb0046)) (q (w 0x2c3c02340218cc6 0x128a002c6c9000a 0x81435b8381024e 0x13ac01e8d770416) (w 0xc5402a40238ba2 0x206c37189ef0df2 0x289c41e8a171a5a 0x21a40b8816f14aa))) (q (q (w 0x285452b80b510d6 0x237c4598d690da6 0x3aac00288e711ba 0x21ac55588c48067) (w 0x3aac59d86d310fa 0xce02380050066 0x285c01b81770ec5 0x2c1201ac6d310d2)) (q (w 0x55410a81010056 0xf4c34284fd1186 0x3dc624852e8057 0x1fdc37d80f906fe) (w 0x1d8c3b385710ffa 0x112c0808b930112 0x289c19d87c109fa 0x29540aa8a0f0bee)))) (q (q (q (w 0x11d40038c28806f 0x1d8c3b288050f72 0x4040aa833b1726 0x55401b892f0832) (w 0x1a1451385e909fa 0x166c4f0841107a6 0x285c52a802b0bee 0x21ac43887ab10d2)) (q (w 0x246a003c8bf0da6 0x440038a27154e 0x1e00286d310d6 0x11ba015cb0f12ed) (w 0x11c01988d9000e 0x1e4ad8001000a 0xfa019c3df008d 0x1aa01bc7330236))) (q (q (w 0xdc45386d3008a 0x1c0088c911216 0x144be88dd0066 0xf6369886b008e) (w 0x17dc1b28c1f184d 0x289c657859b0822 0x1041a18b028083 0x285c43889e110d6)) (q (w 0x16c2020c6d310d2 0x10e31186e303ea 0x11446880370229 0xff201bc0410da6) (w 0x23c417480870116 0xe0c1308733120e 0x15c42058d9d0df6 0xdc5c9836501de))))) (q (q (q (q (w 0x278420889bf0082 0x10c4348a1710e2 0x1b4c4358a55144e 0x11c00881010b36) (w 0x256c01e8033000e 0x23743a98920800f 0x1c0238a8b000a 0x10c01a891a8067)) (q (w 0x21ac2fb8a55144e 0x21c44f0859b1a0e 0x4043698869142e 0xd400988e6806b) (w 0xcc369886b144e 0x1e0238011000e 0x262c015800100c1 0x140238007161e))) (q (q (w 0x295454088be800f 0x66c07d84ce8027 0x19541448d190546 0x1f2c135802502e6) (w 0x1b2c41888f116d2 0x254c0aa8a810cae 0xf4c0068685117e 0x4c41a87cf0f4e)) (q (w 0x4e0068eab12a2 0x340c1c584e30765 0x4bc18080c90092 0x11c00980db00e6) (w 0x1c008800511b2 0x246c55a8952800b 0x3446c8a8b144e 0x14c0038005008e)))) (q (q (q (w 0x24a002c003008e 0x446540078c46 0x4e00088ae8023 0x3632012c0011251) (w 0x406f402b8002 0xd60008ba68067 0x11ba01bc0010d35 0x4070403d8002)) (q (w 0x1260008448808b 0x2ea000c0010225 0x24740444051800a 0x38c202aca270682) (w 0xebc2718159047a 0x394064803f025e 0x228c399826100a2 0x14416b8c5d026a))) (q (q (w 0xa605d88d90052 0x255201fc1010005 0x75401640578052 0x13418b805680b3) (w 0x11c4a8800501ca 0x1600280e50d9a 0xca026c359172d 0x14407280290d96)) (q (w 0x14407286cd000a 0x12014c27f000b 0x10401f4033891e 0xb84399811c80a3) (w 0x1c40208b051d56 0xc5c0288955000a 0x2344a8895b120e 0x3cc09b4051808e))))))))) (q (q (q (q (q (q (w 0x246c4a783390712 0x1d6c483804100aa 0x2954513804310ea 0x21c44f08d0710d6) (w 0x1b4c4348a170b36 0x3604490404180a2 0x10602880411216 0x14448a8d811255)) (q (w 0xf7a020c0470082 0x262020c041001a 0x11a021c0050d96 0x35dc54d40418082) (w 0x5c235840f0e6a 0xbec27585dd0566 0x1044aa4017800a 0x124c00e4041961e))) (q (q (w 0x1b417b812f015a 0x331c369401d800a 0x106020804680a3 0xef422c40558d9a) (w 0xac4086877480af 0x8c06c405b800a 0xc02a80990e66 0x35da02ec0050082)) (q (w 0x60c0ae814703a6 0xf54041405f800a 0x17c0078d7717e2 0x1427585d1078e) (w 0x246c6c0890680bf 0x26202ec05d00c3 0x36202ac00500aa 0x241a01fc055007e)))) (q (q (q (w 0x1b4c4ad89550736 0x104364803f00ba 0x1ca01fc05d00a2 0x1401f8003011e) (w 0xfe030803f0c4a 0x11a011c7330045 0x68c002403f807e 0x233416f88b08083)) (q (w 0x156047862480a3 0x14001805d809e 0x18e04c805480c3 0x125202bc0570009) (w 0x8dc13d406780c2 0x27f4423877507a2 0x15c06c406b800a 0x15e001806100ce))) (q (q (w 0xb44fe825f0505 0x362016c0050206 0xb6001802d0202 0xa6a031c06317c9) (w 0xebc034822f04fa 0x23c4fe83f70002 0x42413b4001800a 0x36742ff4067866a)) (q (w 0x125c03383f90762 0x4bc30480490002 0x2cea000c733056e 0xfe4074879100ce) (w 0x1e6437d83830246 0x220443d846d142e 0x437083e7120e 0x159401f82b70012))))) (q (q (q (q (w 0x23c09787331446 0xc02b895b000a 0xc0478625005a 0x70c0074001800a) (w 0x33441d7815f0a12 0x152c1b483f71c32 0x36400280651aee 0x400c8003056e)) (q (w 0x4039803f00ae 0xfc001805700c6 0x12000c047000a 0xb7449040098152) (w 0x18fc4374019914e 0x43c35986e502d6 0xa4c01a825d066a 0xcc2ee84eb1aee))) (q (q (w 0xfc15b849300e6 0xc2498019000a 0x66002803f0002 0x1400c803b0005) (w 0xea00cc01901b2 0x9416e80130926 0xc000803f0032 0x401f8da5000a)) (q (w 0x9624980048033 0xb647882c51235 0x60008019007e 0x4600882df0025) (w 0x27f2009c6cd0001 0x9842e980851a2a 0x27f200cc0050e66 0x1402d8459094a)))) (q (q (q (w 0x1ae4252806a8067 0xcc00d807b0d6e 0x98400187330032 0x401f82b70ba6) (w 0xa000c0050026 0x2f9404c801980aa 0x14009803f0002 0x4009802c8003)) (q (w 0x124c3124001807e 0x6e02e80048027 0xce00283a30005 0x1140198517006d) (w 0x1b3400180010036 0xd616588a28037 0x23c401f8003004a 0x13c312401b8036))) (q (q (w 0x6c06c80050036 0x2684250802a8037 0x96002803f056e 0x444f682df01b9) (w 0x2f9402880010d9a 0x4600d803f004a 0x636680010079 0x4400080990c49)) (q (w 0x4600880d9000a 0x23b200dcb891179 0xb2012c8bb0592 0x601f80110002) (w 0x35dc00140118d96 0x23c401a803e8057 0x189401ac0110082 0x36201bc005009e)))))) (q (q (q (q (q (w 0xfa01ac037006a 0x4365809917c2 0x26400e8005006a 0x7600280010d96) (w 0x10c00d85130049 0x401f801d0d96 0x1b2c5f2401b806a 0xfc01a801b0002)) (q (w 0x4008802c8003 0x1dc0014001807e 0x1400080610132 0x4400c80048023) (w 0x4401380708023 0x440044019800a 0x5c004c0191262 0x5c0098004802f))) (q (q (w 0x16419840098012 0x1b940188335005e 0x4369886b144e 0xc00480111b4a) (w 0x18240108eaa8027 0x100c0444017960a 0x21a40fb89e1142e 0x2c0c1a6886b10e2)) (q (w 0x246c4a886d3160a 0x1b344ad80111b4a 0x44200cc0130012 0xcc418189950016) (w 0x754195830701e2 0x153c2a5803106be 0x1b4c4358a271aee 0xc0028e8d0002)))) (q (q (q (w 0x2400880190026 0x14b407a89ac8017 0x35c06985710a0e 0x13cc05082790072) (w 0x246449088eb06a6 0xa40fb80010626 0x540d086f88037 0x1d7c76588c31b42)) (q (w 0x100c1a680070112 0x204c04886210036 0x3a3458181f70f82 0x285c75585e90022) (w 0x292c58287ab13c2 0x1b4c435887110d2 0x1a1400b80111d1a 0x256c0088e8d0896))) (q (q (w 0x2400980190016 0x11c00586250006 0x2474683de800f 0x1c00686cb0022) (w 0xb8c0024007808e 0x2e1ab80048013 0x12009ccc50009 0x162c0024015903e)) (q (w 0x660578004802f 0x12007c00f0009 0x385c002401b944a 0x7e00f8004803b) (w 0x2552002c09f0009 0xf2010c617000e 0x2c12003c6cb000e 0x440038025805a))))) (q (q (q (q (w 0x92003c6cd0042 0x11c00380210022 0x400b802a800f 0x4630b89551d56) (w 0xaa00bc04b1609 0x940008009002a 0x362004c0330022 0x72008c009000e)) (q (w 0x2340058be304fa 0x35da00ac0110002 0x2c0c30483350156 0x1c03e8003160a) (w 0x7600080150022 0x36200cc6290031 0x2c1200ec007003a 0x1f4582402197ca))) (q (q (w 0x3aac0088007002a 0x1b2c0104015803a 0x347558011000e 0x152c001400d802a) (w 0x2dac02680050cf6 0x4005801b075a 0x9603e8052803b 0x3400a8007003a)) (q (w 0x2dac002401d8022 0x6c1d682d9009a 0x9400080070016 0x540088007003a) (w 0x1c0104005801a 0x1400a86cb1d56 0x8c03940058022 0x36400280070006)))) (q (q (w 0x17c039400b800e 0xe00280070006 0x58c00784790025 0x42ff8d11003e) (w 0x33c00c8007019e 0x2c00380030d9a 0x4002866303ba 0x5a000c00701b2)) (q (w 0x2c00280070d9a 0x2c3a000c0011d56 0x44aa800717ca 0x36400280090d9a) (w 0x5d8047000e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h43 h44 h50 h52 h58 h59 h61 h64 h107 h110 h114 h123
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have good : Claims4 f s2438192 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1095 70),Z1640,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z501,Z3876,Z501,Z501⟩,Z1271,Z1895,Z2857⟩,⟨⟨(R u71 Z714 71),Z4076,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1418,(R u44 Z2121 44),(R u123 Z3242 123)⟩,⟨⟨Z926,Z4159,Z926,Z926⟩,Z1533,Z2424,Z3417⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3757,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1129 7),(R u50 Z1707 50),(R u50 Z2770 50)⟩,⟨⟨Z567,Z4020,Z567,Z567⟩,(R Z1345 u59 59),(R u110 (R u70 Z1949 70) 110),Z2897⟩,⟨⟨Z768,Z4096,Z768,Z768⟩,(R Z1451 u61 61),Z2276,Z3301⟩,⟨(R Z976 u52 52),Z1555,(R u57 (R u50 Z2497 50) 57),Z3501⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3806,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1174,Z1775,Z2807⟩,⟨⟨Z618,Z4040,Z618,Z618⟩,Z1380,(R u71 Z1994 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z821 65),Z4117,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1490,(R u110 Z2360 110),Z3317⟩,⟨Z1019,Z1576,(R (R Z2618 u52 52) u59 59),Z3555⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3839,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1207,Z1841,Z2829⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4059,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1402,Z2043,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z882,Z4136,Z882,Z882⟩,Z1513,(R u110 Z2380 110),Z3353⟩,⟨(R Z1053 u69 69),Z1618,(R Z2694 u114 114),Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1102 70),(R u1 Z1653 1),Z2753⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3880,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R Z1291 u58 58),(R u6 Z1909 6),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4082,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1422,(R u110 Z2161 110),(R u123 Z3254 123)⟩,⟨⟨Z935,Z4163,Z935,Z935⟩,Z1538,(R u44 Z2440 44),Z3441⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3775,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),Z1721,Z2782⟩,⟨⟨(R Z577 u108 108),Z4027,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1354,(R u7 Z1962 7),Z2903⟩,⟨⟨Z777,Z4100,Z777,Z777⟩,Z1468,(R (R Z2299 u46 46) u61 61),Z3305⟩,⟨Z985,Z1562,(R u57 Z2505 57),Z3510⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3817,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1184 u8 8),(R (R Z1798 u67 67) u107 107),Z2811⟩,⟨⟨(R Z627 u69 69),Z4045,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1384,(R u71 Z2002 71),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z845,Z4121,Z845,Z845⟩,Z1494,(R u110 Z2365 110),Z3321⟩,⟨(R Z1028 u5 5),Z1582,(R u123 Z2637 123),Z3568⟩⟩,⟨⟨⟨Z459,Z3858,Z459,Z459⟩,(R Z1214 u72 72),(R Z1850 u108 108),Z2836⟩,⟨⟨(R u70 Z676 70),Z4063,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1406,Z2051,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4141,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1518,Z2386,Z3376⟩,⟨(R u6 Z1060 6),Z1624,Z2700,Z3614⟩⟩⟩,⟨⟨⟨⟨Z141,Z3696,Z141,Z141⟩,(R u7 Z1113 7),(R u65 Z1673 65),(R u50 Z2759 50)⟩,⟨⟨Z527,Z3884,Z527,Z527⟩,(R Z1295 u58 58),(R u6 Z1924 6),Z2887⟩,⟨⟨(R u71 Z730 71),Z4087,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1426,(R u44 Z2236 44),(R Z3261 u125 125)⟩,⟨⟨(R Z950 u67 67),Z4167,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1544,(R u110 Z2465 110),Z3456⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3783,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1152 71),(R (R Z1743 u66 66) u114 114),Z2793⟩,⟨⟨Z590,Z4031,Z590,Z590⟩,(R u123 Z1367 123),(R u7 Z1973 7),Z2907⟩,⟨⟨(R Z786 u72 72),Z4105,(R Z786 u72 72),(R Z786 u72 72)⟩,(R (R Z1479 u89 89) u125 125),(R u110 Z2304 110),Z3309⟩,⟨Z994,Z1566,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3519⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3826,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1191,(R u44 Z1810 44),Z2815⟩,⟨⟨(R u6 Z638 6),Z4049,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1388,Z2011,Z3052⟩,⟨⟨Z856,(R (R Z4126 u43 43) u107 107),Z856,Z856⟩,Z1500,(R u110 Z2369 110),Z3328⟩,⟨Z1035,Z1586,Z2679,Z3575⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3862,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1226 57),Z1860,Z2840⟩,⟨⟨(R u7 Z688 7),(R (R Z4067 u43 43) u107 107),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1410,(R Z2061 u72 72),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z905,Z4145,Z905,Z905⟩,Z1523,Z2398,Z3384⟩,⟨(R u6 Z1071 6),Z1630,(R Z2722 u61 61),Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3733,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1122 7),(R u50 Z1696 50),(R u50 Z2765 50)⟩,⟨⟨Z555,Z4016,Z555,Z555⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1941 70),Z2891⟩,⟨⟨Z749,Z4091,Z749,Z749⟩,Z1439,(R u44 Z2240 44),Z3294⟩,⟨Z962,Z1549,(R Z2486 u108 108),Z3481⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3789,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1158,Z1749,(R Z2802 u114 114)⟩,⟨⟨(R Z602 u5 5),Z4035,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1376,(R u7 Z1978 7),Z2911⟩,⟨⟨(R u1 Z798 1),Z4112,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1485,(R u110 Z2356 110),Z3313⟩,⟨Z1001,Z1571,Z2594,Z3546⟩⟩,⟨⟨⟨Z431,Z3830,Z431,Z431⟩,Z1198,Z1828,Z2820⟩,⟨⟨(R Z656 u46 46),(R (R Z4053 u43 43) u107 107),(R Z656 u46 46),(R Z656 u46 46)⟩,Z1392,(R Z2033 u8 8),(R u123 Z3087 123)⟩,⟨⟨(R Z866 u2 2),(R (R Z4130 u43 43) u107 107),(R Z866 u2 2),(R Z866 u2 2)⟩,Z1509,(R u110 Z2376 110),Z3337⟩,⟨Z1043,(R Z1610 u64 64),Z2690,Z3591⟩⟩,⟨⟨⟨Z474,Z3868,Z474,Z474⟩,(R u57 Z1234 57),Z1884,Z2847⟩,⟨⟨(R u7 Z701 7),Z4072,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1414,(R u57 Z2081 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z919 u3 3),Z4155,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1529,Z2412,Z3390⟩,⟨(R u70 Z1086 70),Z1636,Z2730,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1097 70),(R u1 Z1644 1),(R Z2750 u125 125)⟩,⟨⟨Z503,Z3877,Z503,Z503⟩,Z1274,(R Z1900 u69 69),Z2858⟩,⟨⟨(R u71 Z717 71),Z4077,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1419,Z2126,(R u123 Z3243 123)⟩,⟨⟨Z928,Z4160,Z928,Z928⟩,Z1534,(R Z2433 u107 107),Z3424⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3758,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1130 7),(R u50 Z1710 50),(R u50 Z2771 50)⟩,⟨⟨Z570,(R (R Z4022 u43 43) u107 107),Z570,Z570⟩,(R Z1346 u59 59),(R u70 Z1950 70),Z2900⟩,⟨⟨Z771,Z4097,Z771,Z771⟩,(R Z1453 u61 61),Z2287,Z3302⟩,⟨(R Z977 u52 52),Z1558,(R u57 Z2499 57),Z3505⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3810,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1176,Z1778,Z2808⟩,⟨⟨Z619,Z4042,Z619,Z619⟩,Z1381,(R u71 Z1997 71),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u65 Z824 65),Z4118,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1491,(R u110 Z2361 110),Z3318⟩,⟨Z1022,Z1578,(R (R Z2619 u52 52) u59 59),Z3563⟩⟩,⟨⟨⟨Z450,Z3840,Z450,Z450⟩,(R Z1210 u72 72),(R Z1846 u108 108),Z2833⟩,⟨⟨(R u70 Z670 70),Z4060,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1403,Z2045,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4137,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1514,(R u110 Z2381 110),Z3372⟩,⟨(R Z1054 u69 69),Z1620,(R Z2695 u114 114),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1103 70),(R u1 Z1655 1),(R u50 Z2754 50)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3881,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R Z1292 u58 58),(R u6 Z1912 6),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z726 71),Z4084,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1423,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u123 Z3255 123)⟩,⟨⟨(R Z947 u67 67),Z4164,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1540,(R (R Z2459 u46 46) u64 64),Z3443⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3776,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),Z1724,Z2783⟩,⟨⟨(R Z578 u108 108),Z4028,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u123 Z1357 123),(R u7 Z1965 7),Z2904⟩,⟨⟨Z778,Z4101,Z778,Z778⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2300 u46 46) u61 61),Z3306⟩,⟨Z989,Z1563,(R u50 Z2548 50),Z3512⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3823,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1186 u8 8),Z1799,Z2812⟩,⟨⟨(R Z628 u69 69),Z4046,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1385,(R u71 Z2003 71),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z847,Z4122,Z847,Z847⟩,Z1496,(R u110 Z2366 110),Z3323⟩,⟨Z1031,Z1583,(R u123 Z2640 123),Z3570⟩⟩,⟨⟨⟨Z460,Z3859,Z460,Z460⟩,(R u57 Z1220 57),(R Z1851 u108 108),Z2837⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4064,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1407,Z2054,(R u110 Z3198 110)⟩,⟨⟨Z898,Z4142,Z898,Z898⟩,Z1519,Z2390,Z3378⟩,⟨(R u6 Z1063 6),Z1626,Z2703,Z3615⟩⟩⟩,⟨⟨⟨⟨Z161,Z3708,Z161,Z161⟩,(R u7 Z1116 7),(R u65 Z1679 65),(R u50 Z2760 50)⟩,⟨⟨Z528,Z3885,Z528,Z528⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1935 70),Z2888⟩,⟨⟨(R u71 Z732 71),Z4088,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,(R u44 Z2237 44),Z3291⟩,⟨Z951,Z1545,Z2470,Z3470⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3784,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1153 71),(R (R Z1744 u66 66) u114 114),Z2794⟩,⟨⟨Z596,Z4032,Z596,Z596⟩,(R u123 Z1368 123),(R u7 Z1974 7),Z2908⟩,⟨⟨(R Z787 u72 72),Z4107,(R Z787 u72 72),(R Z787 u72 72)⟩,(R (R Z1480 u89 89) u125 125),(R u110 Z2306 110),Z3310⟩,⟨Z998,Z1567,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3522⟩⟩,⟨⟨⟨Z421,Z3827,Z421,Z421⟩,Z1193,Z1812,Z2817⟩,⟨⟨(R u6 Z641 6),Z4050,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1389,Z2019,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u50 Z858 50),(R (R Z4127 u43 43) u107 107),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1502,(R u110 Z2371 110),Z3331⟩,⟨Z1037,Z1587,Z2680,Z3577⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3863,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1229 57),(R Z1874 u5 5),Z2841⟩,⟨⟨(R u7 Z694 7),Z4068,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,(R u57 Z2070 57),Z3211⟩,⟨⟨Z907,Z4146,Z907,Z907⟩,Z1525,(R Z2404 u43 43),Z3385⟩,⟨(R u6 Z1073 6),Z1633,(R Z2724 u61 61),Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3735,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1124 7),(R u50 Z1699 50),(R u50 Z2766 50)⟩,⟨⟨Z559,Z4017,Z559,Z559⟩,(R Z1321 u122 122),(R u70 Z1944 70),Z2892⟩,⟨⟨Z755,(R (R Z4092 u43 43) u107 107),Z755,Z755⟩,Z1440,(R u44 Z2241 44),Z3298⟩,⟨(R Z973 u52 52),Z1550,(R u57 (R u50 Z2490 50) 57),Z3495⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3801,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1163,Z1752,(R Z2804 u114 114)⟩,⟨⟨Z609,Z4036,Z609,Z609⟩,Z1377,(R u71 Z1988 71),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z804 1),(R (R Z4113 u43 43) u107 107),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1486,(R u110 Z2357 110),Z3314⟩,⟨Z1002,Z1572,Z2610,Z3547⟩⟩,⟨⟨⟨Z433,Z3833,Z433,Z433⟩,Z1200,Z1831,Z2821⟩,⟨⟨(R u70 Z661 70),Z4055,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1393,(R Z2034 u8 8),Z3096⟩,⟨⟨Z872,(R (R Z4131 u43 43) u107 107),Z872,Z872⟩,Z1510,(R u110 Z2377 110),Z3339⟩,⟨Z1045,(R Z1611 u64 64),Z2691,Z3593⟩⟩,⟨⟨⟨Z477,Z3873,Z477,Z477⟩,(R u57 Z1235 57),Z1886,Z2853⟩,⟨⟨(R u7 Z703 7),Z4073,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,(R u57 Z2083 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z921 u3 3),Z4156,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1530,Z2416,Z3412⟩,⟨(R u70 Z1089 70),Z1637,Z2736,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1099 70),(R u1 Z1647 1),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z506,Z3878,Z506,Z506⟩,Z1277,(R Z1901 u69 69),Z2859⟩,⟨⟨(R u71 Z720 71),Z4079,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1420,(R u44 Z2132 44),(R u123 Z3244 123)⟩,⟨⟨Z929,Z4161,Z929,Z929⟩,Z1535,(R Z2434 u107 107),Z3425⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3762,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1139 71),(R Z1715 u2 2),Z2777⟩,⟨⟨(R Z575 u108 108),Z4023,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1347 u59 59),(R u110 (R u70 Z1951 70) 110),Z2901⟩,⟨⟨Z772,Z4098,Z772,Z772⟩,(R Z1454 u61 61),Z2289,Z3303⟩,⟨Z978,Z1560,(R u57 Z2502 57),Z3508⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3811,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1178,(R (R Z1796 u67 67) u107 107),Z2809⟩,⟨⟨Z622,Z4043,Z622,Z622⟩,Z1382,(R u71 Z1999 71),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u65 Z830 65),Z4119,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1492,(R u110 Z2362 110),Z3319⟩,⟨(R Z1025 u5 5),Z1579,(R u123 Z2625 123),Z3564⟩⟩,⟨⟨⟨Z451,Z3841,Z451,Z451⟩,(R Z1212 u72 72),(R Z1847 u108 108),Z2834⟩,⟨⟨(R u70 Z673 70),Z4061,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1404,Z2048,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4138,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1516,Z2382,Z3373⟩,⟨(R Z1056 u69 69),Z1621,(R Z2696 u114 114),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3670,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1105,(R u1 Z1659 1),Z2755⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3882,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R Z1293 u58 58),(R u6 Z1915 6),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4085,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1424,(R u44 Z2234 44),(R u123 Z3256 123)⟩,⟨⟨(R Z948 u67 67),Z4165,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1541,(R u110 Z2463 110),Z3445⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3778,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1148 71),Z1730,Z2787⟩,⟨⟨(R Z579 u108 108),Z4029,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1365,(R u7 Z1967 7),Z2905⟩,⟨⟨Z781,Z4102,Z781,Z781⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2301 u46 46) u61 61),Z3307⟩,⟨Z990,Z1564,(R u50 Z2551 50),Z3515⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3824,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1187 u8 8),Z1803,Z2813⟩,⟨⟨(R Z630 u69 69),Z4047,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1386,(R u71 Z2004 71),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u50 Z849 50),(R (R Z4123 u43 43) u107 107),(R u50 Z849 50),(R u50 Z849 50)⟩,Z1497,(R u110 Z2367 110),Z3325⟩,⟨Z1032,Z1584,(R Z2643 u113 113),Z3572⟩⟩,⟨⟨⟨Z463,Z3860,Z463,Z463⟩,(R u57 Z1223 57),Z1852,Z2838⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4065,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1408,(R Z2059 u72 72),(R u110 Z3200 110)⟩,⟨⟨Z900,Z4143,Z900,Z900⟩,Z1520,Z2392,Z3380⟩,⟨(R u6 Z1065 6),Z1627,Z2713,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3710,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1118 7),(R (R Z1687 u105 105) u113 113),Z2761⟩,⟨⟨(R u44 Z531 44),Z3886,(R u44 Z531 44),(R u44 Z531 44)⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1938 70),Z2889⟩,⟨⟨Z735,Z4089,Z735,Z735⟩,Z1430,(R u44 Z2238 44),Z3292⟩,⟨Z952,Z1546,Z2471,Z3472⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3786,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),(R (R Z1745 u66 66) u114 114),(R Z2800 u114 114)⟩,⟨⟨Z599,Z4033,Z599,Z599⟩,(R Z1369 u89 89),(R u7 Z1976 7),Z2909⟩,⟨⟨(R Z789 u72 72),Z4108,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1481,(R u110 Z2311 110),Z3311⟩,⟨Z999,Z1569,(R (R u50 Z2566 50) u58 58),Z3524⟩⟩,⟨⟨⟨Z424,Z3828,Z424,Z424⟩,Z1194,(R u44 Z1814 44),Z2818⟩,⟨⟨(R u6 Z644 6),Z4051,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1390,Z2025,(R u123 Z3083 123)⟩,⟨⟨(R u50 Z860 50),(R (R Z4128 u43 43) u107 107),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1505,(R u110 Z2372 110),Z3333⟩,⟨Z1039,Z1589,Z2681,Z3579⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3864,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1231 57),(R Z1875 u5 5),Z2844⟩,⟨⟨(R u7 Z695 7),Z4069,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1412,(R u57 Z2072 57),Z3231⟩,⟨⟨Z913,Z4153,Z913,Z913⟩,Z1526,Z2410,Z3386⟩,⟨(R u6 Z1074 6),Z1634,(R Z2725 u61 61),Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3737,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1126 7),(R u50 Z1701 50),Z2767⟩,⟨⟨Z561,Z4018,Z561,Z561⟩,Z1322,(R u110 (R u70 Z1946 70) 110),Z2893⟩,⟨⟨Z758,Z4093,Z758,Z758⟩,Z1442,(R u44 Z2242 44),Z3299⟩,⟨(R Z974 u52 52),Z1552,(R u57 (R u50 Z2493 50) 57),Z3496⟩⟩,⟨⟨⟨Z368,Z3803,Z368,Z368⟩,Z1168,(R (R Z1768 u3 3) u43 43),(R Z2805 u114 114)⟩,⟨⟨Z610,Z4037,Z610,Z610⟩,Z1378,(R u71 Z1991 71),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z811 1),Z4114,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1487,(R u110 Z2358 110),Z3315⟩,⟨Z1003,Z1573,(R (R Z2615 u52 52) u59 59),Z3550⟩⟩,⟨⟨⟨Z437,Z3835,Z437,Z437⟩,Z1202,Z1837,Z2823⟩,⟨⟨(R u70 Z664 70),Z4057,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1394,Z2038,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z873,Z4134,Z873,Z873⟩,Z1511,(R u110 Z2378 110),Z3341⟩,⟨Z1048,(R Z1612 u64 64),Z2692,Z3598⟩⟩,⟨⟨⟨Z480,Z3874,Z480,Z480⟩,Z1237,Z1889,Z2854⟩,⟨⟨(R u7 Z704 7),Z4074,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,Z2117,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z924 u3 3),Z4157,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1531,Z2418,Z3413⟩,⟨(R u70 Z1091 70),Z1638,Z2742,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3663,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1100 70),(R u1 Z1649 1),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z512,Z3879,Z512,Z512⟩,Z1286,Z1905,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z721 71),(R (R Z4080 u43 43) u107 107),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1421,(R (R Z2142 u46 46) u58 58),Z3247⟩,⟨⟨Z931,Z4162,Z931,Z931⟩,Z1537,Z2435,Z3427⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3763,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),Z1720,Z2781⟩,⟨⟨(R Z576 u108 108),Z4026,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1348 u59 59),Z1958,Z2902⟩,⟨⟨Z775,Z4099,Z775,Z775⟩,Z1457,(R (R Z2297 u46 46) u61 61),Z3304⟩,⟨Z979,Z1561,(R u57 Z2503 57),Z3509⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3816,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1181,(R (R Z1797 u67 67) u107 107),Z2810⟩,⟨⟨Z625,Z4044,Z625,Z625⟩,Z1383,(R u71 Z2000 71),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4120,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1493,(R u110 Z2363 110),Z3320⟩,⟨(R Z1027 u5 5),Z1581,(R u123 Z2629 123),Z3566⟩⟩,⟨⟨⟨Z457,Z3854,Z457,Z457⟩,(R Z1213 u72 72),(R Z1849 u108 108),Z2835⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4062,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1405,Z2049,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4139,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1517,Z2385,Z3375⟩,⟨Z1057,Z1623,(R Z2697 u114 114),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3690,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1110,(R u65 Z1670 65),(R u50 Z2758 50)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3883,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R Z1294 u58 58),(R u6 Z1918 6),Z2886⟩,⟨⟨(R u71 Z729 71),Z4086,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1425,(R u44 Z2235 44),Z3257⟩,⟨⟨(R Z949 u67 67),Z4166,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1543,(R u110 Z2464 110),Z3446⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3780,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),(R (R Z1742 u66 66) u114 114),Z2788⟩,⟨⟨Z580,Z4030,Z580,Z580⟩,(R u123 Z1366 123),(R u7 Z1968 7),Z2906⟩,⟨⟨Z784,(R (R Z4103 u43 43) u107 107),Z784,Z784⟩,(R Z1478 u125 125),(R Z2302 u61 61),Z3308⟩,⟨Z992,Z1565,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3517⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3825,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1190,(R u44 Z1804 44),Z2814⟩,⟨⟨Z633,Z4048,Z633,Z633⟩,Z1387,Z2005,(R u123 (R Z3050 u107 107) 123)⟩,⟨⟨(R u50 Z854 50),(R (R Z4124 u43 43) u107 107),(R u50 Z854 50),(R u50 Z854 50)⟩,Z1499,(R u110 Z2368 110),Z3327⟩,⟨Z1034,Z1585,Z2678,Z3574⟩⟩,⟨⟨⟨Z466,Z3861,Z466,Z466⟩,(R u57 Z1225 57),Z1858,Z2839⟩,⟨⟨Z686,Z4066,Z686,Z686⟩,Z1409,(R Z2060 u72 72),(R u110 Z3204 110)⟩,⟨⟨Z902,Z4144,Z902,Z902⟩,Z1522,Z2396,Z3382⟩,⟨(R u6 Z1069 6),Z1629,(R Z2721 u61 61),Z3619⟩⟩⟩,⟨⟨⟨⟨Z187,Z3713,Z187,Z187⟩,(R u7 Z1120 7),Z1693,(R u50 Z2764 50)⟩,⟨⟨Z554,Z4015,Z554,Z554⟩,(R (R Z1319 u89 89) u122 122),(R u110 (R u70 Z1940 70) 110),Z2890⟩,⟨⟨Z739,Z4090,Z739,Z739⟩,Z1431,(R u44 Z2239 44),Z3293⟩,⟨Z953,Z1547,(R u110 Z2476 110),Z3477⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3787,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),Z1746,(R Z2801 u114 114)⟩,⟨⟨(R Z601 u5 5),Z4034,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,(R u7 Z1977 7),Z2910⟩,⟨⟨(R u1 Z795 1),Z4111,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1482,(R (R Z2328 u105 105) u125 125),Z3312⟩,⟨Z1000,Z1570,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3545⟩⟩,⟨⟨⟨Z427,Z3829,Z427,Z427⟩,Z1196,Z1826,Z2819⟩,⟨⟨(R u6 Z650 6),Z4052,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,Z2028,(R u123 Z3085 123)⟩,⟨⟨(R u50 Z863 50),(R (R Z4129 u43 43) u107 107),(R u50 Z863 50),(R u50 Z863 50)⟩,Z1508,(R u110 Z2374 110),Z3335⟩,⟨Z1041,(R Z1609 u64 64),Z2683,Z3589⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3866,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u57 Z1232 57),Z1881,Z2846⟩,⟨⟨(R u7 Z700 7),Z4071,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1413,(R u57 Z2074 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z916,Z4154,Z916,Z916⟩,Z1528,Z2411,Z3388⟩,⟨(R u6 Z1077 6),Z1635,(R Z2726 u61 61),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3756,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1127 7),(R u50 Z1705 50),Z2768⟩,⟨⟨Z565,Z4019,Z565,Z565⟩,(R Z1344 u59 59),(R u70 Z1947 70),Z2896⟩,⟨⟨(R Z760 u8 8),Z4094,(R Z760 u8 8),(R Z760 u8 8)⟩,(R Z1450 u61 61),(R u44 Z2243 44),Z3300⟩,⟨(R Z975 u52 52),Z1553,(R u57 (R u50 Z2496 50) 57),Z3500⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3805,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1172,Z1773,Z2806⟩,⟨⟨Z616,(R (R Z4038 u43 43) u107 107),Z616,Z616⟩,Z1379,(R u71 Z1993 71),(R u57 Z2928 57)⟩,⟨⟨Z814,Z4115,Z814,Z814⟩,Z1488,(R u110 Z2359 110),Z3316⟩,⟨Z1004,Z1575,(R (R Z2616 u52 52) u59 59),Z3553⟩⟩,⟨⟨⟨Z440,Z3837,Z440,Z440⟩,Z1204,Z1838,Z2824⟩,⟨⟨(R u70 Z667 70),Z4058,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1395,Z2042,Z3158⟩,⟨⟨Z876,Z4135,Z876,Z876⟩,Z1512,(R u110 Z2379 110),Z3352⟩,⟨(R Z1051 u69 69),(R Z1613 u64 64),Z2693,Z3602⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z3875,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1269,Z1892,Z2855⟩,⟨⟨(R u7 Z706 7),Z4075,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,(R u44 Z2119 44),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z925,Z4158,Z925,Z925⟩,Z1532,Z2422,Z3415⟩,⟨(R u70 Z1093 70),Z1639,(R (R Z2747 u113 113) u125 125),Z3644⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
