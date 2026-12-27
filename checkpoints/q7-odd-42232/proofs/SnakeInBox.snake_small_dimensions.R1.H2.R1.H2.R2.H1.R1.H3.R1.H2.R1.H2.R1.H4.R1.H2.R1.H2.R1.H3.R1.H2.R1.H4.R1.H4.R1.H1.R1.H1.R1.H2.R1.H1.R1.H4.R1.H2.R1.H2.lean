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
private def s2474032 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195173) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 105564391079976) (lf 1384489) (lf 1384489)) (lf 69823350956087) (lf 8523604047)) (node (node (lf 1302663) (lf 3211601) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 138551887888456) (lf 3154468903) (lf 3154468903)) (lf 6644359235) (lf 68727060930667)) (node (node (lf 101715094462601) (lf 3539325) (lf 101715094462601) (lf 101715094462601)) (lf 103366442524820) (lf 129207314800843) (lf 62129856946225)) (node (node (lf 14966579351) (lf 14630838362) (lf 14966579351) (lf 14966579351)) (lf 9150449853405433495704) (lf 5704933397) (lf 17114718431))) (node (node (node (lf 172037) (lf 3178801) (lf 172037) (lf 172037)) (node (lf 8560118009301034123400) (lf 119858847760436) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691372719) (lf 7181459523)) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 139652607492186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 117111478853827) (lf 132507057873069)) (node (node (lf 10404368998033204142098) (lf 11275378728) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819292311) (lf 1712333) (lf 141303419314353)) (node (node (lf 1335331) (lf 10201735192) (lf 1335331) (lf 1335331)) (lf 103366643761306) (lf 991317) (lf 1157564759124345024))) (node (node (node (lf 1122313) (lf 3506487) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 131953610063926) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588483047582) (lf 15638257831)) (node (node (lf 83417800140907063963435012) (lf 3178861) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030849705) (lf 136355548954736) (lf 132503030849705) (lf 132503030849705)) (lf 1035941177349128326) (lf 62129856897103)) (node (node (lf 4093878299) (lf 15435874309) (lf 4093878299) (lf 4093878299)) (lf 66524816023605) (lf 14027448523) (lf 2089191)) (node (node (lf 29140078370853) (lf 786449) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311901) (lf 50033349713947) (lf 3383707))) (node (node (node (lf 1286289) (lf 3457347) (lf 1286289) (lf 1286289)) (node (lf 11879686315) (lf 116561118134336) (lf 11879686315) (lf 11879686315)) (lf 106115557105825) (lf 1925227)) (node (node (lf 3691192343) (lf 3539315) (lf 3691192343) (lf 3691192343)) (lf 3959840803) (lf 1044949476249731208) (lf 140203907735783)) (node (node (lf 2214846487) (lf 10201653272) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 101553901283135817486237712) (lf 208915598770236)) (node (node (lf 56628003282983) (lf 100065759117336) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472885) (lf 138553096569036) (lf 3326223)))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 1204357) (lf 1204357)) (node (lf 10920724715757726105608) (lf 11275075624) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 34638576148511) (lf 139652943691934)) (node (node (lf 1695903) (lf 3424599) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 126458065109076) (lf 7449468967) (lf 7449468967)) (lf 13624713411) (lf 7315742765)) (node (node (lf 828750302635278484) (lf 3441023) (lf 828750302635278484) (lf 828750302635278484)) (lf 1499191) (lf 1679437) (lf 13577312605488510795824)) (node (node (lf 53328528793625) (lf 15436144742) (lf 53328528793625) (lf 53328528793625)) (lf 34638576115739) (lf 14295802005) (lf 1153061708313116862))) (node (node (node (lf 1220741) (lf 3309873) (lf 1220741) (lf 1220741)) (node (lf 58827026554915) (lf 131953475846196) (lf 58827026554915) (lf 58827026554915)) (lf 140200686117023) (lf 1603340847549022244)) (node (node (lf 3422773267) (lf 3457381) (lf 3422773267) (lf 3422773267)) (node (lf 35737416605737) (lf 16643981408) (lf 35737416605737) (lf 35737416605737)) (lf 954873085387358340) (lf 139104396091565)) (node (node (lf 120409073885339) (lf 12214902838) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558581) (lf 1941709) (lf 9445818464107210014896)) (node (node (lf 2886000675) (lf 12080783412) (lf 2886000675) (lf 2886000675)) (lf 35738222026797) (lf 794649) (lf 3187075))) (node (node (node (lf 110512261243017) (lf 3440955) (lf 110512261243017) (lf 110512261243017)) (node (lf 837765199746654370) (lf 105565599039546) (lf 837765199746654370) (lf 837765199746654370)) (lf 35738356228129) (lf 132506789404873)) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 139654620758136) (lf 132504104607917) (lf 132504104607917)) (lf 5436416071) (lf 69826438324327)) (node (node (lf 10805813403) (lf 16107044869) (lf 10805813403) (lf 10805813403)) (lf 35737953443865) (lf 13893198023) (lf 2039929)) (node (node (lf 88253503491431971867082756) (lf 15704342545) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 95509714816837451367415836) (lf 1558295504352788506) (lf 3260681))) (node (node (node (lf 1679533) (lf 3227973) (lf 1679533) (lf 1679533)) (node (lf 11879686309) (lf 128655746220096) (lf 11879686309) (lf 11879686309)) (lf 7121298999747529801888) (lf 13355938164705535475786)) (node (node (lf 87421443301523) (lf 3424633) (lf 87421443301523) (lf 87421443301523)) (lf 33538930286643) (lf 58829040083011) (lf 140203907735727)) (node (node (lf 6375596059) (lf 12080701492) (lf 6375596059) (lf 6375596059)) (lf 136902151184565) (lf 941365585509941392) (lf 16980484285)) (node (node (lf 88858040197222780681601030) (lf 116558433779736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100905971869) (lf 138552693850268) (lf 3277077)))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 1335431) (lf 1335431)) (node (lf 101716168335525) (lf 136350717116456) (lf 101716168335525) (lf 101716168335525)) (lf 69823216672815) (lf 1585320401457250336)) (node (node (lf 270353) (lf 3391835) (lf 270353) (lf 270353)) (node (lf 12819243183) (lf 138552693194836) (lf 12819243183) (lf 12819243183)) (lf 4899512387) (lf 7584194637)) (node (node (lf 1269787) (lf 1105925) (lf 1269787) (lf 1269787)) (lf 11437260579666835947542) (lf 5436448837) (lf 141303419363565)) (node (node (lf 53330676293661) (lf 16107233392) (lf 53330676293661) (lf 53330676293661)) (lf 11584834533905444192282) (lf 778311) (lf 141304358969537))) (node (node (node (lf 73735) (lf 3424565) (lf 73735) (lf 73735)) (node (lf 10994736874783114616866) (lf 102266795671606) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551866543) (lf 61029808365607)) (node (node (lf 10403111059) (lf 3424615) (lf 10403111059) (lf 10403111059)) (node (lf 91880723694654925561987088) (lf 131956831289446) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6912811079) (lf 1135037413930401964)) (node (node (lf 120409073868947) (lf 13422362629) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558569) (lf 6376005711) (lf 9445818463007429755056)) (node (node (lf 11208532131) (lf 12885426193) (lf 11208532131) (lf 11208532131)) (lf 33539064504349) (lf 6510256201) (lf 3260675))) (node (node (node (lf 237585) (lf 3277119) (lf 237585) (lf 237585)) (node (lf 1417261) (lf 12483035194) (lf 1417261) (lf 1417261)) (lf 11806208975238511067168) (lf 136905372803273)) (node (node (lf 117110136316053) (lf 3441009) (lf 117110136316053) (lf 117110136316053)) (lf 8855301943827497320592) (lf 128107132035269) (lf 69826438324271)) (node (node (lf 10805813397) (lf 16912449541) (lf 10805813397) (lf 10805813397)) (lf 106115288719541) (lf 16040714439) (lf 16712016057)) (node (node (lf 99517413531813) (lf 16643981329) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472891) (lf 122060489179290) (lf 3260685))) (node (node (node (lf 647185) (lf 3342663) (lf 647185) (lf 647185)) (node (lf 15906218149) (lf 139650862661696) (lf 15906218149) (lf 15906218149)) (lf 9445602264933327044768) (lf 131407411765419)) (node (node (lf 711652314142883974) (lf 3187075) (lf 711652314142883974) (lf 711652314142883974)) (lf 33538930286629) (lf 12175256455500821782594) (lf 140203773485263)) (node (node (lf 10805829787) (lf 12483354682) (lf 10805829787) (lf 10805829787)) (lf 106115288604825) (lf 5704933443) (lf 210015244632158)) (node (node (lf 127004935774371) (lf 128653061865496) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401632412) (lf 69825498701915) (lf 3195163)))) (node (node (node (node (lf 1597603) (lf 3195179) (lf 1597603) (lf 1597603)) (node (lf 6789194545579406164104) (lf 102266661453876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405495) (lf 811043)) (node (node (lf 1319057) (lf 3375457) (lf 1319057) (lf 1319057)) (node (lf 16040452267) (lf 128657491050586) (lf 16040452267) (lf 16040452267)) (lf 5704851525) (lf 8389500973)) (node (node (lf 50031738724379) (lf 1187973) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091735) (lf 13758980293) (lf 132507192074417)) (node (node (lf 106113677910169) (lf 16912539772) (lf 106113677910169) (lf 106113677910169)) (lf 105015911211163) (lf 5570617367) (lf 141304224686273))) (node (node (node (lf 1122439) (lf 3359031) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 119858981978166) (lf 129204361732267) (lf 129204361732267)) (lf 7084410014100092207262) (lf 1612349146651181094)) (node (node (lf 46732801122323) (lf 3359083) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318524526761) (lf 131957099724906) (lf 97318524526761) (lf 97318524526761)) (lf 113812943986883) (lf 69826572574827)) (node (node (lf 981886983818403986) (lf 14630469637) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279136297) (lf 7449731147) (lf 203416228479026)) (node (node (lf 1351717) (lf 14227767313) (lf 1351717) (lf 1351717)) (lf 35738221977645) (lf 6510157849) (lf 3416479))) (node (node (node (lf 368669) (lf 3408193) (lf 368669) (lf 368669)) (node (lf 4094042157) (lf 136351925076026) (lf 4094042157) (lf 4094042157)) (lf 141300197744825) (lf 1117024664621465800)) (node (node (lf 7822230220957885309060) (lf 3391859) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3557187603) (lf 936859236700815496) (lf 132507192090855)) (node (node (lf 1286293) (lf 139271) (lf 1286293) (lf 1286293)) (lf 106115288719529) (lf 62128917192783) (lf 25502392428)) (node (node (lf 1368103) (lf 17046683665) (lf 1368103) (lf 1368103)) (lf 139100906021037) (lf 16980336845) (lf 3211535))) (node (node (node (lf 9961593105864873607174) (lf 3293515) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288719403) (lf 126457259802696) (lf 3288719403) (lf 3288719403)) (lf 5033730115) (lf 129758144315562)) (node (node (lf 84626873552489231146975240) (lf 3416479) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363446580124630417428) (lf 129206375243971) (lf 8855513644349823500462)) (node (node (lf 10671579287) (lf 13422878792) (lf 10671579287) (lf 10671579287)) (lf 7084382990303170461848) (lf 679955) (lf 1720444884026638398)) (node (node (lf 100617059360931) (lf 139648178307096) (lf 100617059360931) (lf 100617059360931)) (lf 35738356244511) (lf 69825498701855) (lf 3178785))))) (node (node (node (node (node (lf 286739) (lf 3309861) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 109962437656616) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956079) (lf 8523603999)) (node (node (lf 1433735) (lf 3342673) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 139651399532616) (lf 4228243499) (lf 4228243499)) (lf 6644392003) (lf 62129722712109)) (node (node (lf 101715631349909) (lf 3359103) (lf 101715631349909) (lf 101715631349909)) (lf 101167217803412) (lf 129207314768067) (lf 1657386792662171728)) (node (node (lf 14966841503) (lf 786439) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 46734814781461) (lf 17114718399))) (node (node (node (lf 303109) (lf 3211569) (lf 303109) (lf 303109)) (node (lf 8560118009301034107016) (lf 12080382004) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691372703) (lf 195720318304324)) (node (node (lf 1812111379) (lf 3375461) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 15435874400) (lf 1450033) (lf 1450033)) (lf 117111747289283) (lf 139104127639757)) (node (node (lf 102815008792731) (lf 12080021509) (lf 102815008792731) (lf 102815008792731)) (lf 12282290327) (lf 15906513101) (lf 132506789224625)) (node (node (lf 2617548835) (lf 11274616849) (lf 2617548835) (lf 2617548835)) (lf 104466155389082) (lf 696345) (lf 1157564758855909568))) (node (node (node (lf 40134926082057) (lf 3522871) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204361715875) (lf 136351656640566) (lf 129204361715875) (lf 129204361715875)) (lf 9371806279240076607646) (lf 15503777959)) (node (node (lf 83418980732527781374738436) (lf 3195245) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607919) (lf 138554572243056) (lf 132504104607919) (lf 132504104607919)) (lf 1646665) (lf 62129856897071)) (node (node (lf 2214830101) (lf 15436128358) (lf 2214830101) (lf 2214830101)) (lf 31339638497305) (lf 14027448519) (lf 2089143)) (node (node (lf 3020234789) (lf 1187936) (lf 3020234789) (lf 3020234789)) (lf 68723570810925) (lf 1558297154224275530) (lf 3178761))) (node (node (node (lf 1679505) (lf 3490115) (lf 1679505) (lf 1679505)) (node (lf 11611234469) (lf 119859653066816) (lf 11611234469) (lf 11611234469)) (lf 141300197728433) (lf 61030211084363)) (node (node (lf 3691175955) (lf 3252619) (lf 3691175955) (lf 3691175955)) (lf 3959840787) (lf 1663051) (lf 132507192058063)) (node (node (lf 4228128799) (lf 11274616839) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 114912858317001) (lf 208915598770236)) (node (node (lf 56628540153895) (lf 102264782405656) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472877) (lf 119860996178076) (lf 3178773)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 10920724719606218145800) (lf 126455112319016) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 69823216705591) (lf 6510338129)) (node (node (lf 1695919) (lf 3473751) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 128657088397396) (lf 7449600047) (lf 7449600047)) (lf 13624729795) (lf 68726792478797)) (node (node (lf 828746454143238280) (lf 3473791) (lf 828746454143238280) (lf 828746454143238280)) (lf 34638441930775) (lf 5436448843) (lf 1657386792661942320)) (node (node (lf 53330676293663) (lf 15704342535) (lf 53330676293663) (lf 53330676293663)) (lf 11584834534455804051498) (lf 14295793812) (lf 141304359002361))) (node (node (node (lf 1351813) (lf 3195187) (lf 1351813) (lf 1351813)) (node (lf 58827831894059) (lf 136351522422836) (lf 58827831894059) (lf 58827831894059)) (lf 105015911309487) (lf 195720318058532)) (node (node (lf 5570256915) (lf 3539301) (lf 5570256915) (lf 5570256915)) (node (lf 62125695672361) (lf 16912449632) (lf 62125695672361) (lf 62125695672361)) (lf 954875284410613892) (lf 1135039063399416012)) (node (node (lf 102815008776339) (lf 12483338298) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813353) (lf 1695823) (lf 8892402629997261095088)) (node (node (lf 6644097059) (lf 12214255633) (lf 6644097059) (lf 6644097059)) (lf 35738222026781) (lf 991305) (lf 3195139))) (node (node (node (lf 6198790635083801870468) (lf 3522875) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053937981860438178) (lf 109963645616186) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11806208975238779568176) (lf 132506789404841)) (node (node (lf 117110136283283) (lf 3309935) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607913) (lf 139654889193596) (lf 132504104607913) (lf 132504104607913)) (lf 5436416069) (lf 61030076833871)) (node (node (lf 10537361557) (lf 16107217008) (lf 10537361557) (lf 10537361557)) (lf 66524816023593) (lf 14966972619) (lf 25233924152)) (node (node (lf 95119098552483) (lf 15704662122) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187765) (lf 14967070923) (lf 3178765))) (node (node (node (lf 918828892453732484) (lf 3293509) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12685025453) (lf 131954281152576) (lf 12685025453) (lf 12685025453)) (lf 9445602264933595545776) (lf 13355938164705535475754)) (node (node (lf 100615582834835) (lf 3449251) (lf 100615582834835) (lf 100615582834835)) (lf 31339638579237) (lf 58829979623499) (lf 140203773485287)) (node (node (lf 4228112407) (lf 12214255623) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 1080978823360118928) (lf 140754468831420)) (node (node (lf 88859811084653856798556166) (lf 119856968712216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7084401006900703232156) (lf 1826911) (lf 3277079)))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 1597575) (lf 1597575)) (node (lf 101716168335497) (lf 138549740404776) (lf 101716168335497) (lf 101716168335497)) (lf 69823216672799) (lf 843875)) (node (node (lf 401425) (lf 3440987) (lf 401425) (lf 401425)) (node (lf 16040468655) (lf 139652204838996) (lf 16040468655) (lf 16040468655)) (lf 5167947843) (lf 7584194605)) (node (node (lf 17044376608787) (lf 1089543) (lf 17044376608787) (lf 17044376608787)) (lf 11437233557518980268054) (lf 7315497029) (lf 132507192107217)) (node (node (lf 53330676293657) (lf 16643981319) (lf 53330676293657) (lf 53330676293657)) (lf 105016045559979) (lf 778263) (lf 141304358904001))) (node (node (node (lf 188423) (lf 3473717) (lf 188423) (lf 188423)) (node (lf 10994736881380318609451) (lf 105565330604086) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 140200551866527) (lf 56631493189671)) (node (node (lf 84672462880915) (lf 3457383) (lf 84672462880915) (lf 84672462880915)) (node (lf 91882494582086001678942224) (lf 136354877866086) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6912794691) (lf 1135039063399170220)) (node (node (lf 837756402579759250) (lf 13422862408) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953558553) (lf 7449747535) (lf 811091)) (node (node (lf 11476967587) (lf 12886089792) (lf 11476967587) (lf 11476967587)) (lf 68723570860085) (lf 8120967253) (lf 3293443))) (node (node (node (lf 368657) (lf 3309887) (lf 368657) (lf 368657)) (node (lf 3288703019) (lf 126456320278586) (lf 3288703019) (lf 3288703019)) (lf 11806208974138999439392) (lf 136905372803241)) (node (node (lf 117110136348821) (lf 3457393) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 114912455598217) (lf 69826438291535)) (node (node (lf 12684894365) (lf 16912523388) (lf 12684894365) (lf 12684894365)) (lf 101717107974313) (lf 16040845519) (lf 141303956185273)) (node (node (lf 774711505958748292) (lf 16644186232) (lf 774711505958748292) (lf 774711505958748292)) (lf 103916399665325) (lf 14698586317) (lf 3293453))) (node (node (node (lf 385055) (lf 3162443) (lf 385055) (lf 385055)) (node (lf 15906349229) (lf 116561655005256) (lf 15906349229) (lf 15906349229)) (lf 9445602263833815416992) (lf 130857723322570)) (node (node (lf 819742003801809030) (lf 3219847) (lf 819742003801809030) (lf 819742003801809030)) (lf 31339638464533) (lf 12175328513094859710530) (lf 140203773485231)) (node (node (lf 10805829783) (lf 12885426183) (lf 10805829783) (lf 10805829783)) (lf 136902151184553) (lf 5704933395) (lf 210015244632126)) (node (node (lf 100617059377319) (lf 131951596797976) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808193998979228) (lf 53332690034719) (lf 3244315)))) (node (node (node (node (lf 873787397950718084) (lf 3244331) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034123428) (lf 105565196386356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405487) (lf 7181492323)) (node (node (lf 1450129) (lf 3408225) (lf 1450129) (lf 1450129)) (node (lf 12819226791) (lf 131956025983066) (lf 12819226791) (lf 12819226791)) (lf 5704884293) (lf 110016824881924623630434348)) (node (node (lf 50031738740763) (lf 10200743941) (lf 50031738740763) (lf 50031738740763)) (lf 12416639143) (lf 1679563) (lf 141303419363537)) (node (node (lf 106113677893785) (lf 17046683655) (lf 106113677893785) (lf 106113677893785)) (lf 104466222637226) (lf 1540282755110715414) (lf 141303956250817))) (node (node (node (lf 1237127) (lf 3408183) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 12214599734) (lf 102815948431523) (lf 102815948431523)) (lf 9371810785588751548590) (lf 1612345298024710182)) (node (node (lf 29139004497941) (lf 3391851) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783085) (lf 136355146301546) (lf 106114751783085) (lf 106114751783085)) (lf 127007083520195) (lf 62129856929871)) (node (node (lf 1286173) (lf 14630821978) (lf 1286173) (lf 1286173)) (lf 66524279136281) (lf 6375989319) (lf 2089209)) (node (node (lf 29139809902627) (lf 14228267092) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977629) (lf 8120967193) (lf 3449251))) (node (node (node (lf 630813) (lf 3440961) (lf 630813) (lf 630813)) (node (lf 7315267629) (lf 138550948364346) (lf 7315267629) (lf 7315267629)) (lf 141300197744801) (lf 1117024664621465768)) (node (node (lf 1237015) (lf 3424627) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 8560226109437932765320) (lf 140203907735787)) (node (node (lf 1548445) (lf 1105937) (lf 1548445) (lf 1548445)) (lf 106115288719513) (lf 62128917192781) (lf 208915598770236)) (node (node (lf 30239321546787) (lf 17046839422) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021021) (lf 16980336797) (lf 3244303))) (node (node (node (lf 1302673) (lf 3342667) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 128656283091016) (lf 3288719399) (lf 3288719399)) (lf 5570601027) (lf 130857655943338)) (node (node (lf 88520954929301) (lf 3441021) (lf 88520954929301) (lf 88520954929301)) (lf 11363464594523139899412) (lf 129207314784459) (lf 9372026984762097385646)) (node (node (lf 12819095707) (lf 14227767303) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433594024) (lf 6107586627) (lf 17249067247)) (node (node (lf 8486285992611741450374) (lf 98967321215016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823350956091) (lf 8523604059) (lf 3211553))))) (node (node (node (node (node (lf 548883) (lf 3326245) (lf 548883) (lf 548883)) (node (lf 31338833174565) (lf 116559507521576) (lf 31338833174565) (lf 31338833174565)) (lf 69823350956063) (lf 140202699612367)) (node (node (lf 1695879) (lf 3424597) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 119860995244116) (lf 7449468971) (lf 7449468971)) (lf 97322144410151951708749891) (lf 8389501035)) (node (node (lf 101715094446217) (lf 3383707) (lf 101715094446217) (lf 101715094446217)) (lf 103366241058964) (lf 981897982156300482) (lf 1657386792662171696)) (node (node (lf 1318945) (lf 1106016) (lf 1318945) (lf 1318945)) (lf 34638710399027) (lf 5704818709) (lf 17114587327))) (node (node (node (lf 565253) (lf 3244337) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (lf 140200686117047) (lf 195720318304292)) (node (node (lf 5570207763) (lf 3391845) (lf 5570207763) (lf 5570207763)) (node (lf 35737416622121) (lf 15704342624) (lf 35737416622121) (lf 35737416622121)) (lf 117111747322053) (lf 139104127639725)) (node (node (lf 120407194837147) (lf 12080685108) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552431766) (lf 1679557) (lf 141303419117745)) (node (node (lf 2885984291) (lf 11275477032) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 794697) (lf 1157563659344281792))) (node (node (node (lf 79791760533807327459983364) (lf 3359035) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167055019) (lf 138550679928886) (lf 129205167055019) (lf 129205167055019)) (lf 1581121) (lf 1071984270166769830)) (node (node (lf 99516071190675) (lf 3309933) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766697) (lf 139654083887216) (lf 106114751766697) (lf 106114751766697)) (lf 4899528773) (lf 69826572574799)) (node (node (lf 4093878293) (lf 15704342533) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 14966989007) (lf 1892535)) (node (node (lf 3557105701) (lf 15435874321) (lf 3557105701) (lf 3557105701)) (lf 68723570810909) (lf 1558297154224275482) (lf 3211529))) (node (node (node (lf 1417373) (lf 3178821) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 12885688384) (lf 12684992683) (lf 12684992683)) (lf 141300197728417) (lf 59930564976683)) (node (node (lf 3691241495) (lf 3375481) (lf 3691241495) (lf 3691241495)) (lf 92484965266054652776169490) (lf 43435877294147) (lf 132507192058031)) (node (node (lf 6375612447) (lf 11275395112) (lf 6375612447) (lf 6375612447)) (lf 106115288703145) (lf 132505178595529) (lf 17249050861)) (node (node (lf 56628540137507) (lf 105563317338136) (lf 56628540137507) (lf 56628540137507)) (lf 139101174472861) (lf 138553096568988) (lf 3195157)))) (node (node (node (node (lf 1597573) (lf 3375401) (lf 1597573) (lf 1597573)) (node (lf 10920724719606218129416) (lf 128654135607336) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 69823216705583) (lf 6510338081)) (node (node (lf 927837191354318982) (lf 3490135) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 131955623329876) (lf 11879702699) (lf 11879702699)) (lf 111063963566275) (lf 68726792478765)) (node (node (lf 828750302635278472) (lf 3506559) (lf 828750302635278472) (lf 828750302635278472)) (lf 31339772698647) (lf 5167996997) (lf 1657386792527724592)) (node (node (lf 35736342732825) (lf 15704580202) (lf 35736342732825) (lf 35736342732825)) (lf 11584834534455804051482) (lf 680007) (lf 141304359002353))) (node (node (node (lf 1613957) (lf 3375413) (lf 1613957) (lf 1613957)) (node (lf 58827831861283) (lf 138550545711156) (lf 58827831861283) (lf 58827831861283)) (lf 105015911309471) (lf 1892455)) (node (node (lf 10134659219) (lf 3359079) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 17046683744) (lf 62126769446957) (lf 62126769446957)) (lf 954875284611965060) (lf 1135039063399415980)) (node (node (lf 120407194820755) (lf 12885426181) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813337) (lf 5436465227) (lf 9445818464107209818288)) (node (node (lf 6644129827) (lf 12215001142) (lf 6644129827) (lf 6644129827)) (lf 68723839311931) (lf 598041) (lf 3219847))) (node (node (node (lf 7379382255801213173892) (lf 3178813) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053944579064430763) (lf 116560715481146) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 11806208975238779568160) (lf 136904835915977)) (node (node (lf 99516339658901) (lf 3375473) (lf 99516339658901) (lf 99516339658901)) (lf 7084346957107568115856) (lf 114912455614661) (lf 61030076833839)) (node (node (lf 12684861595) (lf 16643981317) (lf 12684861595) (lf 12684861595)) (lf 66524816023577) (lf 16040714443) (lf 17249018089)) (node (node (lf 99517145063587) (lf 16107044881) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187757) (lf 14967070875) (lf 3195149))) (node (node (node (lf 253969) (lf 3342661) (lf 253969) (lf 253969)) (node (lf 15906250925) (lf 136352327729216) (lf 15906250925) (lf 15906250925)) (lf 9445602264933595545760) (lf 13355938164155175485482)) (node (node (lf 100615985504407) (lf 3473785) (lf 100615985504407) (lf 100615985504407)) (lf 33538661834789) (lf 58829979639883) (lf 131407411994831)) (node (node (lf 6375596055) (lf 12214919222) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 696403) (lf 2089087)) (node (node (lf 96218610196643) (lf 10201333784) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401697964) (lf 6510338139) (lf 3490073)))) (node (node (node (node (lf 1335443) (lf 3522857) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 139649252048936) (lf 128104984289445) (lf 128104984289445)) (lf 96111964126363120197550110) (lf 876643)) (node (node (lf 663569) (lf 3490139) (lf 663569) (lf 663569)) (node (lf 11745452199) (lf 14630518874) (lf 11745452199) (lf 11745452199)) (lf 5704818755) (lf 68727060930605)) (node (node (lf 32437673631771) (lf 1187845) (lf 32437673631771) (lf 32437673631771)) (lf 11437260579666835849238) (lf 12249124497688531386436) (lf 132507192107185)) (node (node (lf 87045020344130017658339344) (lf 16644104312) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105016045559963) (lf 581655) (lf 141304224751857))) (node (node (node (lf 319495) (lf 3506485) (lf 319495) (lf 319495)) (node (lf 96218878664867) (lf 109963377180726) (lf 96218878664867) (lf 96218878664867)) (lf 140200551833775) (lf 61029808136231)) (node (node (lf 1220629) (lf 3506535) (lf 1220629) (lf 1220629)) (node (lf 91882494649641645491191824) (lf 138553901154406) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6912860231) (lf 1957999)) (node (node (lf 981871590655615122) (lf 14227767301) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524816023607) (lf 5302214727) (lf 811059)) (node (node (lf 11476983971) (lf 13422362641) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 6510256153) (lf 3326211))) (node (node (node (lf 630801) (lf 3350935) (lf 630801) (lf 630801)) (node (lf 3020251173) (lf 128655343566906) (lf 3020251173) (lf 3020251173)) (lf 141300197744829) (lf 132506789159081)) (node (node (lf 6641530511650192507012) (lf 3482023) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959857203) (lf 128106595131529) (lf 69826438291503)) (node (node (lf 1319069) (lf 17046683653) (lf 1319069) (lf 1319069)) (lf 101717107974297) (lf 8781650092566125297862) (lf 140754200363192)) (node (node (lf 810740302977712260) (lf 16912449553) (lf 810740302977712260) (lf 810740302977712260)) (lf 103916399665309) (lf 16980336853) (lf 3326221))) (node (node (node (lf 647199) (lf 3195211) (lf 647199) (lf 647199)) (node (lf 8707709976289488486564) (lf 119860189937736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1597507) (lf 130857723322538)) (node (node (lf 819742003734659206) (lf 3375485) (lf 819742003734659206) (lf 819742003734659206)) (lf 11363464596172608782372) (lf 120410416455883) (lf 9372026984762366017742)) (node (node (lf 12819112095) (lf 12886007872) (lf 12819112095) (lf 12819112095)) (lf 136902151184537) (lf 745555) (lf 210015244501054)) (node (node (lf 127005338443943) (lf 136349643374616) (lf 127005338443943) (lf 127005338443943)) (lf 1564735) (lf 8523620447) (lf 3277083)))) (node (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (node (lf 8560081976655523119240) (lf 109963242962996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691405471) (lf 6913024067)) (node (node (lf 1712273) (lf 3440993) (lf 1712273) (lf 1712273)) (node (lf 16040452263) (lf 136354072559706) (lf 16040452263) (lf 16040452263)) (lf 97926090784102505085681668) (lf 139104396091627)) (node (node (lf 50031738707987) (lf 10201636888) (lf 50031738707987) (lf 50031738707987)) (lf 105015642742935) (lf 15906480331) (lf 141303419347177)) (node (node (lf 725166411895472272) (lf 17046757502) (lf 725166411895472272) (lf 725166411895472272)) (lf 104466222637210) (lf 794709) (lf 1157564759124410608))) (node (node (node (lf 1368199) (lf 3424567) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 126456051843126) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588751548574) (lf 1612349146650951718)) (node (node (lf 46732801155093) (lf 3441003) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849709) (lf 138554169589866) (lf 132503030849709) (lf 132503030849709)) (lf 127007486189767) (lf 62129856929839)) (node (node (lf 2214830107) (lf 786437) (lf 2214830107) (lf 2214830107)) (lf 35737953542185) (lf 7449731143) (lf 2040039)) (node (node (lf 2751766563) (lf 14630469649) (lf 2751766563) (lf 2751766563)) (lf 68723839311925) (lf 8120770585) (lf 3482023))) (node (node (node (lf 630829) (lf 3522881) (lf 630829) (lf 630829)) (node (lf 4094009381) (lf 139650460008506) (lf 4094009381) (lf 4094009381)) (lf 106115557171377) (lf 1080992019110232232)) (node (node (lf 30238247673875) (lf 3473779) (lf 30238247673875) (lf 30238247673875)) (lf 3691405347) (lf 1044945627757707400) (lf 132507192090831)) (node (node (lf 1302559) (lf 1187975) (lf 1302559) (lf 1302559)) (lf 136902151184567) (lf 62128917192777) (lf 25502392380)) (node (node (lf 56627600613411) (lf 92369177608216) (lf 56627600613411) (lf 56627600613411)) (lf 106115557138605) (lf 16980287693) (lf 3260687))) (node (node (node (lf 1433745) (lf 3391821) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 131954818023496) (lf 4228259887) (lf 4228259887)) (lf 6644342851) (lf 1941613)) (node (node (lf 84122774184073) (lf 3473789) (lf 84122774184073) (lf 84122774184073)) (lf 11363464596172608667668) (lf 120410416439491) (lf 9372022478413690945710)) (node (node (lf 14966579355) (lf 14228185172) (lf 14966579355) (lf 14966579355)) (lf 9150449853405433594008) (lf 6107586579) (lf 17249067231)) (node (node (lf 8486322024707362447494) (lf 100066832859176) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738356211759) (lf 69825364451407) (lf 3277089))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211559) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920724719606218145828) (lf 119858042454056) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 34638576148527) (lf 140202699612319)) (node (node (lf 1433759) (lf 3408215) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 14227865684) (lf 4228243495) (lf 4228243495)) (lf 13356277955) (lf 7315742797)) (node (node (lf 720660063086346376) (lf 3408255) (lf 720660063086346376) (lf 720660063086346376)) (lf 846777897163456660) (lf 1053955576194228418) (lf 13577312605488510795824)) (node (node (lf 53328528793629) (lf 15435874311) (lf 53328528793629) (lf 53328528793629)) (lf 34638576115755) (lf 1531270608053633044) (lf 140203773386943))) (node (node (node (lf 1122437) (lf 3260721) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 128654940913716) (lf 58827831877675) (lf 58827831877675)) (lf 140200686117039) (lf 195719646969892)) (node (node (lf 5570224147) (lf 3424613) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446959) (lf 16107044960) (lf 62126769446959) (lf 62126769446959)) (lf 918844288368394372) (lf 139104396091597)) (node (node (lf 102814874558611) (lf 12214255621) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 15906480325) (lf 9445818464107210014928)) (node (node (lf 3422855203) (lf 12080021521) (lf 3422855203) (lf 3422855203)) (lf 35738222026805) (lf 991329) (lf 3162371))) (node (node (node (lf 79791760605864921497911300) (lf 3391803) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167022243) (lf 139650191573046) (lf 129205167022243) (lf 129205167022243)) (lf 35738356260913) (lf 136905372803303)) (node (node (lf 117108257235091) (lf 3342701) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030833321) (lf 138555109113976) (lf 132503030833321) (lf 132503030833321)) (lf 40136939708425) (lf 69826572574767)) (node (node (lf 10478020867438799962132) (lf 15704563818) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 66524279119897) (lf 16040730831) (lf 139654621610166)) (node (node (lf 3557138469) (lf 15436226662) (lf 3557138469) (lf 3557138469)) (lf 95509714830349899919622172) (lf 1558297154224209946) (lf 3227913))) (node (node (node (lf 1679517) (lf 3195205) (lf 1679517) (lf 1679517)) (node (lf 15906218155) (lf 126456722931776) (lf 15906218155) (lf 15906218155)) (lf 141300197630113) (lf 61030076801067)) (node (node (lf 84022336846697872777953286) (lf 3408249) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1482805) (lf 50032947060803) (lf 140203907735759)) (node (node (lf 4228112411) (lf 12080021511) (lf 4228112411) (lf 4228112411)) (lf 106115288703129) (lf 132505178579145) (lf 17249050813)) (node (node (lf 56628540203047) (lf 109961363914776) (lf 56628540203047) (lf 56628540203047)) (lf 139100905971885) (lf 138553096503452) (lf 3227925)))) (node (node (node (node (lf 1204359) (lf 3408169) (lf 1204359) (lf 1204359)) (node (lf 97318121824421) (lf 131952670539816) (lf 97318121824421) (lf 97318121824421)) (lf 69823216705567) (lf 6510223393)) (node (node (lf 139273) (lf 3359067) (lf 139273) (lf 139273)) (node (lf 11879702695) (lf 136353669906516) (lf 11879702695) (lf 11879702695)) (lf 1613893) (lf 8389533805)) (node (node (lf 828750302635262088) (lf 3539327) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437260579666835947558) (lf 7315497035) (lf 132507192107241)) (node (node (lf 53328528777241) (lf 16107044871) (lf 53328528777241) (lf 53328528777241)) (lf 11584825526706189451290) (lf 679959) (lf 141304359002305))) (node (node (node (lf 1105927) (lf 3391797) (lf 1105927) (lf 1105927)) (node (lf 10994520702001000833058) (lf 139650057355316) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551866551) (lf 61029808365639)) (node (node (lf 10403094675) (lf 3408231) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 128658296356966) (lf 62126769446953) (lf 62126769446953)) (lf 1630279) (lf 1080994218401956012)) (node (node (lf 120409073901723) (lf 12885991488) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136309) (lf 5436465223) (lf 9445818464106941382832)) (node (node (lf 87650737709102135901454371) (lf 12483436602) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 33539064504365) (lf 991257) (lf 3227907))) (node (node (node (lf 7379454313395251101828) (lf 3309885) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944579064422562) (lf 119859250413626) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 11806208975238779502624) (lf 128108608430249)) (node (node (lf 117108525703317) (lf 3408241) (lf 117108525703317) (lf 117108525703317)) (lf 8855234388183685070992) (lf 128106595147973) (lf 69826438324303)) (node (node (lf 1286299) (lf 16644087928) (lf 1286299) (lf 1286299)) (lf 66524279021593) (lf 14966972615) (lf 17249018041)) (node (node (lf 99517413499043) (lf 16107315312) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187741) (lf 14698504347) (lf 3244301))) (node (node (node (lf 385041) (lf 3227975) (lf 385041) (lf 385041)) (node (lf 12684992677) (lf 138551351017536) (lf 12684992677) (lf 12684992677)) (lf 9445602264933595480224) (lf 131407546245291)) (node (node (lf 100615985488019) (lf 3539321) (lf 100615985488019) (lf 100615985488019)) (lf 33538661834773) (lf 58829979607107) (lf 131407411994799)) (node (node (lf 6375858207) (lf 12482723847) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 6107603027) (lf 69826438225983)) (node (node (lf 100616656707747) (lf 126454038577176) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808194401697948) (lf 53332690034767) (lf 3162395)))) (node (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 128105521160357) (lf 100067638165556) (lf 128105521160357) (lf 128105521160357)) (lf 96114251527134608856825886) (lf 811075)) (node (node (lf 1187977) (lf 3318163) (lf 1187977) (lf 1187977)) (node (lf 12819226795) (lf 126458467762266) (lf 12819226795) (lf 12819226795)) (lf 5167980613) (lf 8389501005)) (node (node (lf 50029859676187) (lf 1089553) (lf 50029859676187) (lf 50029859676187)) (lf 11437260579116744491030) (lf 14027432139) (lf 141303419363561)) (node (node (lf 87046200935750735069642768) (lf 16912449543) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399583387) (lf 6376022087) (lf 141304224751809))) (node (node (node (lf 581639) (lf 3522869) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 116560447045686) (lf 102816082665643) (lf 102816082665643)) (lf 140200551833759) (lf 1612349146651181126)) (node (node (lf 29138736029715) (lf 3539303) (lf 29138736029715) (lf 29138736029715)) (node (lf 91882494649641645356941328) (lf 139653412798566) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 98531217785703672605851654) (lf 62129856929895)) (node (node (lf 981886983952629915) (lf 14228168788) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339772715033) (lf 6375989323) (lf 679987)) (node (node (lf 93469629776035) (lf 13422960712) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860061) (lf 8120967241) (lf 3350935))) (node (node (node (lf 237573) (lf 3375425) (lf 237573) (lf 237573)) (node (lf 3288703013) (lf 131953878499386) (lf 3288703013) (lf 3288703013)) (lf 106115691389105) (lf 136904835670185)) (node (node (lf 7822122132367603810436) (lf 3359091) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187619) (lf 1044949476249747652) (lf 110620845065368920025317422)) (node (node (lf 12684861589) (lf 17046741118) (lf 12684861589) (lf 12684861589)) (lf 136901614297269) (lf 1712209) (lf 2072701)) (node (node (lf 810742502000967812) (lf 16912621692) (lf 810742502000967812) (lf 810742502000967812)) (lf 139100906021045) (lf 14698586269) (lf 3162383))) (node (node (node (lf 647215) (lf 3244363) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 13422559304) (lf 1433647) (lf 1433647)) (lf 4765294659) (lf 1071986469458493610)) (node (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (lf 11363464596172608782356) (lf 129206509478091) (lf 9372026984762366017710)) (node (node (lf 14966595743) (lf 13422362631) (lf 14966595743) (lf 14966595743)) (lf 136901614182553) (lf 680003) (lf 1720444884026638398)) (node (node (lf 127005875314855) (lf 138548666662936) (lf 127005875314855) (lf 127005875314855)) (lf 35738356244535) (lf 69825498701903) (lf 3490077)))) (node (node (node (node (lf 73733) (lf 3309867) (lf 73733) (lf 73733)) (node (lf 8560118005452542083208) (lf 116560312827956) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117051) (lf 6913024035)) (node (node (lf 1204243) (lf 3490145) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 138553095848026) (lf 16040583343) (lf 16040583343)) (lf 112713432342723) (lf 132507057873101)) (node (node (lf 10404224882845128286226) (lf 11274616837) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12819292327) (lf 14027432133) (lf 132507057660081)) (node (node (lf 864779649745649808) (lf 10200743953) (lf 864779649745649808) (lf 864779649745649808)) (lf 855787295844155546) (lf 696393) (lf 1157564759124410560))) (node (node (node (lf 1630343) (lf 3473719) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 128655075131446) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751483038) (lf 16040927463)) (node (node (lf 46732801187861) (lf 3457387) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783081) (lf 139653681234026) (lf 106114751783081) (lf 106114751783081)) (lf 1035941177416278150) (lf 69826572574823)) (node (node (lf 1946378261) (lf 1089632) (lf 1946378261) (lf 1946378261)) (lf 35737953542169) (lf 7449862223) (lf 2039991)) (node (node (lf 3557072931) (lf 14630920282) (lf 3557072931) (lf 3557072931)) (lf 68723839311917) (lf 1794139) (lf 3547567))) (node (node (node (lf 9887797121271134814212) (lf 3547567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315365933) (lf 109964048269376) (lf 7315365933) (lf 7315365933)) (lf 141300197728441) (lf 1117020816129196200)) (node (node (lf 30238650343447) (lf 3506547) (lf 30238650343447) (lf 30238650343447)) (lf 3691405331) (lf 1044949476249747592) (lf 132507192090799)) (node (node (lf 2214846491) (lf 10200743943) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 101553310987325458780586000) (lf 208915598770236)) (node (node (lf 30239724216359) (lf 98966247473176) (lf 30239724216359) (lf 30239724216359)) (lf 106115557138589) (lf 16980287645) (lf 3293455))) (node (node (node (lf 1695889) (lf 3178833) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 136352864600136) (lf 7449485359) (lf 7449485359)) (lf 5033746499) (lf 7584194667)) (node (node (lf 101715631349911) (lf 3506557) (lf 101715631349911) (lf 101715631349911)) (lf 103366442524836) (lf 129206509461699) (lf 1974385)) (node (node (lf 12819095703) (lf 14630469639) (lf 12819095703) (lf 12819095703)) (lf 9150418326558640242840) (lf 1744981) (lf 141304358756543)) (node (node (lf 8486322024707295297670) (lf 102265856147496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356211743) (lf 69825364451359) (lf 3391779))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2b36547859d1551 0x2b342d085a7150d 0xcbc19a8a1a959f 0x28cc1a08a1695a3) (w 0x16ac53b4ad395a2 0xd2c4fe45ab8b4e 0x28ca56bca3315ab 0x3442c54ad98682)) (q (w 0x2b761af810c95b7 0x239256fc4890ce5 0x1ce43a588d7120a 0x23ea571c33515c3) (w 0x2b9e3ac8ae58f76 0x1f62574c7d900f1 0x1c03c87ab11e6 0x2bb60f281e715d7))) (q (q (w 0x2bbe25c84fd0919 0x1a3c578c3bd0eb5 0x2bd6205877295e7 0x1aa57bc3cb0739) (w 0x20e2351c6a50d46 0x2bee4728af9920a 0x23c43d34afd861e 0x1e9c47887ca95ff)) (q (w 0x2c0e0038b0180be 0x1a582c5030cf1 0x1adc31c47a78f4e 0x2c263d687cc960f) (w 0x2c363ec8b0b80be 0x19ec139851d00d5 0x17640354b0f8cea 0x1c0e38b009623)))) (q (q (q (w 0x1ee441782f69603 0x1dee3bd876a9627 0xc4258ac1e3061d 0x1ef44544b1781c2) (w 0x2c6e47686231633 0x22ca58ec41d0739 0x2c8641f8b1f91aa 0x2bb2591c30f0c72)) (q (w 0x239a592c0e501c6 0x2ca64528b2791f2 0x22b4595c9051019 0x1adc5514b2d840e) (w 0x1474133806a965f 0x2cc630a866c8a3b 0x23d445cc9051171 0x185434286689667))) (q (q (w 0x2cde0dc8304966b 0x2ce630a867f0cd5 0x2cee43988f110c9 0x1a59ec279045d) (w 0x1eb63d687ab0c2e 0x189259fc3dd00d5 0x14940354b418c26 0x162c180815b1687)) (q (w 0x2d1e48288ac968b 0x2d2616a83b305e9 0x1fd440ec8c91039 0x2d361f0876a9697) (w 0x20ba5a7c3e108e5 0x238c4374b27964e 0x2d46475890890df 0x2d4e011802105f1))))) (q (q (q (q (w 0x2022422c7c11089 0x184c313480991c6 0x239c3dc88a516ab 0x23a447588d096af) (w 0x2d6e5a388e496b3 0x20ca5aec9051205 0x2d863138b5f9632 0x239c47c882f05f1)) (q (w 0x2d961f1806a96c7 0x11ca41bc7bf106d 0x17c43ba4b678596 0x2dae3dc88ae96d3) (w 0x2bda5b6c8a50c72 0x2be44164b6f883e 0x1ef44548b5496e3 0x2dce01280231066))) (q (q (w 0x239c5bac8f911ed 0x20b448288d696ef 0x1ef44094b798e72 0x2dee1d6875c9027) (w 0x240c3e088cd0e09 0x2dfe1eb839c96fb 0x2e063e089030ee9 0x20b25c1c6c50ee1)) (q (w 0x1a3c5a04b819702 0x2e1e1e8839c970b 0x1f643f8c8f30fe1 0x1dca5c4c0790242) (w 0x1d2a5c5c7750a7e 0x1d2a5c6c7bb11d2 0x240c3e08b8f91ca 0x1fbe47887ee9723)))) (q (q (q (w 0x23a25c9cb910ee9 0x241442b4b958f76 0x2d443b94b979072 0x1fb645087ec9733) (w 0x22925cdc6a900d5 0x2e443b84b9d91f2 0x2e7e47c882e9723 0xf1a5b1cb630e95)) (q (w 0x14cc3b843c7909a 0x2e862c38934909b 0x2325d1cb9f10b1 0x2d7444c4ba58536) (w 0x2e7440748998ee2 0x16bc39f894c974f 0x1dd25d4c0e1124e 0x10bc1ce4bab8bea))) (q (q (w 0x184c35f8638975b 0x2ec6309863a975f 0x1afc5d9c6130c6d 0x2ede5728830976b) (w 0x2d525cdc6a71735 0x189a5dcc0250046 0x2edc3ae4bbb9146 0x2efe1de82fd177b)) (q (w 0x20425e0cb5d1145 0x1b4c3b8481191d6 0x20563df88149787 0x2e3c3e088ad1761) (w 0x2f163478758971f 0x17125e3cbb91281 0x1f825e4c5750bda 0x11a23dbc0790f6e)))))) (q (q (q (q (q (w 0xbfa3f0c3650596 0xd945b34bcb8796 0x2f362c4830496cf 0x1d6a426c5311099) (w 0x2f461d68bcf8d1e 0x186c5e9c4b10c6d 0x1f74464885097ab 0x2f5e03c841510a3)) (q (w 0x22a43b987bd1215 0x22a65a388a28f7b 0xc045ecc26f0605 0x245400e80d1168a) (w 0xdbc2ce8935122b 0x2d1649e8ba91236 0x1dd25edc8eb1111 0x24144514bdd8802))) (q (q (w 0x2f862fa8bdc97bf 0x20c43dd88fb15e5 0x2f9647d875897c7 0x25041698b7305f1) (w 0x8439f873d124e 0x25345a289230046 0x2dce3268bc6968b 0x12c45dc88a90c75)) (q (w 0x24f25e3c9310c26 0x248c48a89350b3a 0x2d141938ba91236 0x2fa65ae88f497cf) (w 0x165431e4beb8eb2 0x24243dd88b11282 0x24f44a48bab0d7e 0xc2c194892d0f36)))) (q (q (q (w 0x249c4a08955061a 0x2f9c39f873d0e76 0x1d525f3cb45129a 0x240c3bc4bed864e) (w 0x252445186bf0f82 0x164c498865116e6 0x246c48a89350b3e 0x255439e89411752)) (q (w 0x195c5e349158e76 0x2454491832b123e 0x249c4a0830d0616 0xc9c5f6873f0e7a) (w 0xc364a68b4517ce 0x1ee448ac8e70e95 0x2d1620087729263 0x2eaa5b9c6851289))) (q (q (w 0x24c44174ba98816 0x24c62c484e0905f 0x4225e3c1551735 0x23b43a54be781a2) (w 0x1b9c2b2872e97db 0x2c462ed8b1097df 0x2c425f8c76b07c6 0x12aa5f9cbf10d52)) (q (w 0xf945b24bf58a4a 0x7de0fb822087cb 0x185455986d91575 0x177c5cd4b658c26) (w 0x17741f24bf78ed6 0xfb25fcc79917ee 0x12aa1f6c3ef00ca 0x21ca1f7c4890a32))))) (q (q (q (q (w 0x13ac581487391e2 0x170c08c811d09de 0x89e113822d0b8a 0x1b5c3ef88971195) (w 0x2b9c45346d780f2 0x1d725fdc6231197 0x1a143ac4bfd877a 0x30063dc88f717ff)) (q (w 0x1ea43d34c0391ce 0x1ea61fa839a8f4f 0x23a2602c2d90f4d 0x1f2c02f4ae795ce) (w 0xb541d382f48f97 0xe9c2264c078682 0x62c1ff84509813 0x303616983109817))) (q (q (w 0x1eaa586cb0d00f1 0x19fc31147ab91e6 0x20f2608c615181f 0x1d6a609c30f1732) (w 0x126c3114c158d0a 0x18ea60bc6150d0e 0xfdc1884c1983c6 0x1e9a60ec0e11837)) (q (w 0x125c3114c1f8aee 0x308e36486389843 0x1c32612c4b10c75 0x15743814c278aba) (w 0x2b9657288a69853 0x80c38247618ec2 0x30b65728c149857 0x1ae4617c5f50ee1)))) (q (q (q (w 0x30ce36486369863 0x1f0461ac8a30c49 0x1efc42e4c379206 0x21763c6876a8f7f) (w 0x17425b4c3fb16d1 0x18543124c398a0e 0x1ee445286249877 0x30dc3b848a591ce)) (q (w 0x30f630a867f0d72 0x1c1261fc6b90ee1 0x16744e14c41855e 0x31160e282f89887) (w 0x2d52623c4af09b1 0x78c4d24c49838a 0x1f0446b87389897 0xe32627c2d3189b))) (q (q (w 0x79431c4c51874e 0x1a7437e4c538c26 0x315e39f89ac98ab 0x242462cc8eb1161) (w 0x20f6475883c98b7 0x2f741878c5d9212 0x2dac46c4c5f8802 0x78c39c863916d7)) (q (w 0x318e0f1863898c3 0x319632b89a50c26 0x1dc2633c67d0c45 0x31a645887bb1212) (w 0x26ba635c6bf0ee1 0x191c39749af873a 0x31b604e809b0f2a 0x26c39787650e55))))))) (q (q (q (q (q (q (w 0x2f7c41c4c6f813a 0x2f7e0e28b409073 0x2682638c48f0b15 0x3441c04c738326) (w 0x32c1824c7586f6 0x31c605a8c7098ef 0xbd263cc1110b89 0x186c31b4c7b85a6)) (q (w 0x71417a4c7d8d6e 0x1ee447b8bc498ff 0x320e5ba889a9903 0x1d745c6cb8d11f5) (w 0x321e573874a990b 0x1d64644cbe90ee1 0x32365f4875c9917 0x11cc1fa83a50eea))) (q (q (w 0x323e04d809908e2 0x240c648c9051199 0xbd264ac7031927 0x71464bc901106e) (w 0xe944d28c998eba 0xfd44d9846f06e6 0x26c04c877517ba 0x323264dc2d3064e)) (q (w 0x184c60c4c9d877a 0x191c4d289c7193f 0x1d6434789cf0ca6 0x1f043dd88f51162) (w 0x26a23ddc9031212 0x2f7464d89b306d2 0x1a3c57347bb8f76 0x1ec3044c9b8e96)))) (q (q (q (w 0x2cac46b407b80fe 0x1fe246bc7390412 0x1d6257fc00715fe 0x270a3dcc7b911ee) (w 0x1cec4e94b2b8b4e 0x328e47a87589943 0x274a3e0c8ad0f82 0x1e043394ca58b4e)) (q (w 0xecc3ae47818b96 0x1ec5958ca0994f 0x2cae5de82f480f7 0x19aa5c6cb8d17f9) (w 0x17545674b339666 0x162c2478622977b 0x32a626c89b69943 0x32ae00b81311871))) (q (q (w 0x227a656c6810eb1 0x3174188489f9142 0x32be20582db0eea 0x22ce46a88b31765) (w 0xc3a3edc7db00f1 0x2d3a592c311164a 0x2d3e04d809906d2 0x2eca658c67f1875)) (q (w 0xfec3b94cb38962 0x32de2828678996b 0x234a625cc4b0c71 0xfec4d74cb991aa) (w 0x18c2f349af87ea 0x31a45da4cbb80c2 0x12bc39e89c70d7e 0x26941a489a0997b))))) (q (q (q (q (w 0x137c2c48657021e 0x27404c809709b2 0x16944db4cbf864e 0x273c65e8cbf1983) (w 0x17c43cb89b30f2a 0x270c4df878b13b6 0x2f8462b4cbd9976 0x1d4c0878c72997f)) (q (w 0x195c4d282af08a2 0x25c26c84df0b12 0x24c2639c09d0132 0x268408681070ea6) (w 0x12bc2cd80db0b52 0x26bc2d289b718e6 0x224442b85c50222 0x23ac47c89051112))) (q (q (w 0x32fc48489071206 0x27404c80970aea 0x26cc3ca89cf0ece 0x1e2c4ed85f10f2e) (w 0x32f465d89c3137e 0x2ed462d87749113 0x269432b84de9263 0x1c142ae82af136e)) (q (w 0x242c46a88d30e06 0x1afc4988775095e 0x27404b873d138e 0x24c42008c569263) (w 0x26fc2f8876b0cfa 0x26841bb89a49263 0x11342258193055e 0x31944db49af864e)))) (q (q (q (w 0x1cf44e385a50d7e 0x22c442b89af0eaa 0x242448188eb120a 0x1cfc4d6840117ba) (w 0x26fc2f88931074a 0x1dc45a888da9263 0x184c35f89af8e72 0x271c1698b518aea)) (q (w 0x26a439f873d135a 0x17c449889b3169e 0x1b244e54931937e 0x1cb4636869d138e) (w 0x272e04e809b0d6a 0x1cc25a7c6531895 0x1f403f8c6f18aa 0x315a03ec09d0136))) (q (q (w 0x23ac458807d169e 0x271c30987711212 0x24c44e789cb0e7a 0x26fc2f8876d1112) (w 0x276a03eccbb1386 0x1f603e88898e76 0x137c27084a10981 0x27404b895d00fe)) (q (w 0x270c03e8ca480ff 0x1f603080630bc6 0x19d2498c37108d1 0x1a3c38149cb8d6a) (w 0x5c0588c38969f 0x210e42f88429897 0x315647d883d0621 0x1f0634787c11769)))))) (q (q (q (q (q (w 0xb4c5fe832918a9 0x229a632c40118af 0x1ee44674c6d91d6 0x2212639c70318df) (w 0x1afc444488591d6 0x18403185e89977 0x18e5e289d680c3 0x25c25784b11951)) (q (w 0x23dc0314ca9813a 0x184c31b88af11f2 0x2fea031c73d138e 0x1a3c0318ca9091e) (w 0x1cf44e389d70c26 0x32a6157870c80c7 0x1cf44e38cbb00c5 0x32ee3a6872c80c7))) (q (q (w 0x23d44828903197d 0x26c65d867d0eb2 0x1ad439d89db013a 0x240c03f8cc09207) (w 0x26b425887ba9207 0x323c328835d136e 0x276c3cd85f50e5e 0x1ad4481873b1366)) (q (w 0xd764e3809d0136 0x22223ddc67d0eb1 0x22c44758909185e 0x1fe328807e9113) (w 0x12c41ae88890c6d 0x271c309807f136e 0x1844e1873d13ae 0x26ea030c063139e)))) (q (q (q (w 0x1f403085d51886 0x18e0dc8b4080c3 0x1faa03ec2d505e9 0x1e407387dd1192) (w 0x270c0308ca480ff 0x18dc454862281cf 0x1fae244850686bb 0x1f5a444cb5f05e9)) (q (w 0x2dac31b47d791e2 0x2aba454c4b10e72 0x232481c6130c2a 0x22245ef49b3932a) (w 0xb4c5184889838a 0xb42c549b785aa 0xf45d249c78052 0x275e0f18b22939f))) (q (q (w 0xc3a46cc8d90e71 0x2c8e19882db07ee 0x2dae52a83ad14d1 0x157435b86810e05) (w 0x19c03483ea974b 0x177c2ee806a9887 0x329659382f4991f 0x294415783fb0895)) (q (w 0x32ee5048aa7155a 0x1dd25cccb991161 0x10ea65ec4130c06 0x1aba21dc43d010e) (w 0x28ca21ec06700ca 0x2bd43b98cbf87f6 0x23ac45886389983 0x18ac30b849c9987))))) (q (q (q (q (w 0x1a43564cc58c4a 0x53458746ab8d56 0x233a356c3a30736 0x1c14663c75b16ea) (w 0x332e30986389993 0x22b2666c5751509 0x324638188ad9922 0x1362664c68f1991)) (q (w 0x1cfc5674ccf8aae 0x334e2d789e899a3 0x33560b881490339 0x1c0c28884770939) (w 0x22c44698623176a 0x242c47588d5114e 0x335e35f86131212 0xe6a667c4af199d))) (q (q (w 0x1b243b84cd9848e 0x88a66ec5f119b7 0x214420b4cdf8372 0x105e36086c300f2) (w 0xac23c8c791159d 0x1c1441281e704ba 0x238c5a08baf0eb6 0x229c45888f711a6)) (q (w 0x23ac47c88d510d2 0x2424483890b19ae 0x2a44543868f185e 0x11144dc89350f2e) (w 0x130c1008acf0d7e 0x2b3a12eccd1146e 0x97612e8a8d0f36 0x2b3a428c2630735)))) (q (q (q (w 0x2a4c12e8a890e7a 0x2fa43ad425d8f22 0x229e024810c8f23 0x2b3a458c1b303ad) (w 0x195c3aa48d38cae 0x33461e8876a91ef 0x97612e88f7159d 0xe6a433c8f310cd)) (q (w 0x9141cd4cd7874a 0x21a6471886899c3 0xac402f8b091045 0x21ae44b886a9047) (w 0x2a3a3d5c7ab000d 0x9741b9837119a6 0x2c26663870284bb 0x974663c5a514e5))) (q (q (w 0x148c397425d950e 0x1a043ad45238e52 0x17c44b87d299a7 0x338e2fc87748fa7) (w 0xa241874ce58826 0xf143ae4ce78516 0x33ae133824a99d3 0x1e2676c4f70ce5)) (q (w 0x8fc1cd47d78fae 0x1a7c350806a99df 0x2f1e5e3876a99e3 0x17a0bec17d0739) (w 0x1f343ac868d0d16 0x1b3c03c87d911e6 0x524236468d99d2 0x1f6647c88ba8f9b)))))))) (q (q (q (q (q (q (q (w 0x43a418c8eb1061 0x235445f48bb8092 0x33ce1968b16917f 0x19ca67ac5010aa9) (w 0x1cc267bc5010dda 0x19ca67cc7290a8e 0x1a743b54cfb8a02 0x33fe649877299fb)) (q (w 0x34063cd86530ea9 0x2eaa681c5010cf1 0x23a647488eb1212 0x34160c9833f0899) (w 0x1892683c26105a1 0x342639a82dd0392 0x1faa1f7c02d07dd 0x26466a47eb8a32))) (q (q (w 0x75601581d499ab 0x75a0e9c02b03a5 0xb425641d78056 0x129e01684a6895b) (w 0x7ea255c02d0955 0xf40ff41fb807a 0x67e04c819e83ff 0x362168c09b05a1)) (q (w 0xec07a40d98052 0x7f601e81fc81eb 0x3c2079c03b01e5 0x2640ce40f18076) (w 0x2cf61298b3c833b 0x12a026c0390099 0x26c166404b8072 0xb3e04d82ce859b)))) (q (q (q (w 0x35206bc02901ad 0x2742b540298052 0x27604e856881ab 0x12a2027c039009d) (w 0xfc25f44a9805a 0x130601f84c0897f 0x341a016c02d17e9 0xda45e5409b8136)) (q (w 0x15ae3cb8cd08ad3 0x302458c2631161 0x7c02340c18042 0x158604a8560808f) (w 0x157a00fc01f0089 0x9424e4045812a 0x12de01b84b6893b 0x7aa0f4c03503d1))) (q (q (w 0x8c0e441eb806a 0xac604982b08393 0x65a061c0210185 0x2440ca41978122) (w 0xade04982b6832b 0xad2159c0930565 0xddc45342b58126 0x2fd61bb88f68abf)) (q (w 0x2fca668c6b717a9 0x2645e34bf38f32 0x2bb601a8aec8133 0x105a1aec61306b9) (w 0x1ebc00344178d7e 0x1ec63d880068f5f 0x1a3d9c7b3000d 0x1f4402f40078f6a))))) (q (q (q (q (w 0x1f3e3e7805e8f6b 0x1e202fc7d500bd 0x1f7c03c47d18fba 0x51e3fb814680f3) (w 0xb920d7c7ff035d 0x218c24242e59056 0x121643084848fab 0x1ce228ac87d0a29)) (q (w 0x236c39c47dd91ba 0x1fde46f87388fbf 0x121239cc8e10e71 0x2284446448591aa) (w 0x20ae45088948fff 0x1f520a3c8a1028d 0x217c42547d59142 0x217e482888e9097))) (q (q (w 0x2242423c8f9108d 0x23e40d7486191f2 0x145647c8514835f 0x1f7a431c8f911b1) (w 0x23c440b47df91d6 0x1f9647987e4902f 0x2062400c8f31001 0x23cc43a481991e6)) (q (w 0x21f647988c290eb 0x1f1a172c8f305c9 0x238c3f347c791c6 0x1ebe47187ae8fcf) (w 0x209a3e4c8c90f91 0x23243d848279192 0x1ed646487b48f63 0x21e23e8c8c90fa1)))) (q (q (q (w 0x225c3d94879912e 0x1e644b80788f67 0x1a402c8551009 0x215402f400790aa) (w 0xee01d801a80bf 0x6a042c0850035 0xbc00d48559222 0xe601c801a805f)) (q (w 0x6a01ec03d0035 0x20400d403f807e 0x20e041801a8103 0x6a446c95b0035) (w 0x260400d488f92ba 0x22564b8801a9123 0x6a44bc9650035 0x258400d48a19312))) (q (q (w 0x23264b4801a9187 0x6a46ac9790035 0x267400d48d9931a 0x23764ca801a91b7) (w 0x6a46fc9850035 0x25b400d48e19332 0x23ae4ba801a91c7 0x6a478c97d0035)) (q (w 0x3c046401b9322 0x46008808c801f 0x11a009c0130119 0xc400f40478062) (w 0xc60478046803f 0x13200fc08f003d 0x9c0254047804e 0x136013804e8097)))))) (q (q (q (q (q (w 0x22c2027c28d0135 0x7442a402b8056 0xbe489802e803b 0x2232013c0270071) (w 0x24644474039922e 0x26e20c8b86811b 0x225242ac93b1121 0x248444b488d9256)) (q (w 0x22464a188a0911f 0x232244ac91d1185 0x24cc46a4897924a 0x22c64a388d89143) (w 0x2372461c95711b5 0x24fc46f48c9929e 0x23664a988e091ab 0x23aa46dc92911c5))) (q (q (w 0x24dc47848dd925e 0x6e4a5801a91bf 0x2d02470c2d31a11 0x2e5c22548e38386) (w 0xfdc19881e3061e 0xd2422948eb85b6 0x99c33d48f18326 0x140c24648f38ce6)) (q (w 0xb5419e8c7e91f3 0xc0413781d2920b 0x244e06589118606 0x172c2eb88f300d5) (w 0x24660e28b48922f 0x247633988f30d65 0x1d6a2ccc5990625 0x1a3c48c8925976e)))) (q (q (q (w 0x169c515492b8766 0x16a44fa492f9446 0x244a4a1caa91267 0x169c46a4913802a) (w 0x252e1308674928f 0x1ee03d85d3122d 0x27b248bc1590b15 0x285a4a9c5a70b5e)) (q (w 0x274c035495b9232 0xcc44f0495d929e 0xccc4ee49618692 0x1324b0c96113fa) (w 0x2cbc552404d812e 0x25960c080f4812f 0x13624a1c9531285 0x16e453f49698942))) (q (q (w 0x279a4b6caa913ea 0x27b24b8ca770b76 0x25b44b885b70b7a 0x3c60c080f08b6f) (w 0x25b638b871d0ce5 0x25c604280810c11 0x1bec4bac0870c11 0x327c52349798aa6)) (q (w 0x1dd24beca15156e 0x1a1455c49818816 0x185431149858d1e 0x28c24c6c8b11313) (w 0x188a4c8ca4917ba 0x266648189958d0a 0x19a24cec989157d 0x2b1455b8b2f8d6e))))) (q (q (q (q (w 0x1a1455f4b49957e 0x32fa5e3c99d170f 0x28ca64fc7751302 0x264265fc3fb0816) (w 0x186c6114991993e 0x341e0c080f29847 0x152c33d88f30491 0x33c4339454b8116)) (q (w 0x91c67886749a13 0x29644c08ac89a17 0x5dc0ce4d0d9486 0x34463428a3e9a1f) (w 0x344e19d833913b9 0x344c4fe834f13c1 0x34c1ef83009a27 0x156c2ac8b0c9a2b))) (q (q (w 0x346612386ac9a2f 0x153e2a2854f09bd 0xc3a68dc2390ced 0x17b45504d1d85b6) (w 0x17ec54a4d1f955a 0x241268fcd1f0bea 0xcbc4fe4905874e 0xd1450b4d2193f6)) (q (w 0x1d2c690cd210672 0x28041a28a1a9a47 0xd2c1a089fa9a4b 0x18645754d259a4a) (w 0x34a63f88ae89a4f 0x2e061fd8b811209 0x218a693c6171a4d 0x1ebc43b4d2b8c26)))) (q (q (q (w 0x34b63098a8890ef 0x241a697c59d1529 0x34ce4c08d3190c6 0x2a8c51d8d358c26) (w 0x1674556873d0e7e 0x34bc2b78d1f05aa 0x1fe206807e9a6f 0x28da69cc61f096d)) (q (w 0x1cf439f8a891a6a 0x34dc5498a850aea 0x288a69bc2d51a3e 0x34f650f8d3b8b3a) (w 0x34a408f4d379a6e 0x35062ce8a4c9a7f 0x34de69b8d4394a2 0x217c45c82270cd5))) (q (q (w 0x2a442ce8aaa9a8b 0x2b3c39d8d369a8f 0x352616a88629a6f 0x23aa6a5c00710d9) (w 0x4442a48eb855e 0x21564df8013001e 0x353635183e50ed5 0x26b46a7c5df0bba)) (q (w 0x353c48149299252 0x32fc4948a3e9aa3 0x353c53849298816 0x354e4ab89db157e) (w 0x282a6aac7e70f9d 0x2c0a6abc6130e7a 0x1cf45514d59823a 0x218c48387710d92))))))) (q (q (q (q (q (q (w 0x29946a78aa50c2a 0x24fc4e18a091702 0x28f26adc2d5155a 0x24a43648d5d8e7a) (w 0x24a63ba89810ee2 0x18439e89c71aa1 0x18439e8a6680c3 0x24a448487df0c26)) (q (w 0x354616a8b810e7e 0x2adc0f18b071589 0x1cf45238b1f0ca2 0x354c39f87dd0eaa) (w 0x27e4222806106ea 0x184c39e8ab680c3 0x29c4482882d189a 0xb546a88a8300c2))) (q (q (w 0x241c39f892880c3 0x18450a8d5710c6 0xb546ad85a50b52 0xb6c69840618aea) (w 0x28bc50b89291aa3 0x1cf451286130e7e 0x2ad2030c57500c2 0x1cfc39e8a451a6a)) (q (w 0x1845168acb05aa 0x1cfc51c40618aea 0x1fa269ac9811253 0xec46a9c0c30f62) (w 0x1f417c81db01c2 0x102c195830f0622 0x15dc2bc873f1472 0x2424418883d0fbe)))) (q (q (q (w 0x353c54c86151a6a 0x2e040e282d514c6 0x281c4df8a21153e 0x2a8449c897f1276) (w 0x18668f857f00c2 0x239c552861510c5 0xd14532874b1a9e 0x2a545548b810aea)) (q (w 0x2ab449f89c31412 0x2aea69ac2d51a3e 0x356e4a789d31a9e 0x29b26afc6150b4e) (w 0x357e5c08d5f0b4e 0x28043a583fb11d1 0x28445068d4f1a4a 0x18546af89a51242))) (q (q (w 0x24862d38ac891d3 0x23a669a8d1f11d2 0x2b024d2c3450e95 0x253c6ad8c3f17f2) (w 0x23944d28a6d13a6 0x241c3ba83fb189a 0x357e16a857510c6 0x357e6af85a71421)) (q (w 0x357c56489a51429 0xb542ba8c4d11ca 0x103c2068b0c9abf 0x1a1c34483b11ac3) (w 0xbd43ba87710d9e 0x2e7c5ae8a990c4a 0x239c4728d4f173a 0x2e041a289a514c6))))) (q (q (q (q (w 0x281c4df8a9d038a 0x24e44bf89bd1276 0x34d44748d5f1542 0x23a64978d1f05aa) (w 0x23a455585a7158d 0x1861c18d3700c2 0x26ba474c9070ee1 0xc4249cc61b0d92)) (q (w 0x1f9c3f9493b8816 0x28c0af81210186 0xe34682844d027a 0xdd43aa49af85ee) (w 0xabc19e844a937f 0x78c62e8d1c9a6b 0x34de4c0840b0656 0x34146afc7bf121d))) (q (q (w 0x16746634d639756 0x35962cf8a76998f 0x331e6638d67950e 0xe2a6b4c73f142d) (w 0x89e4248893044e 0x15f42bd811b15d5 0x35b60f18c229ad7 0xebc6b7c1c105e9)) (q (w 0x7840ee8aea875f 0x35ce2bd88629ae3 0x31c417c4d758c42 0x31c65ce8b9f0c4e) (w 0x24a454e4d77838a 0x35ee15a820c9af3 0x2c364e289871619 0x231a6becd250e95)))) (q (q (q (w 0x31c2463c69b00be 0x17126bfc1c50c26 0x36064308c710e66 0x189c57485131615) (w 0xfec1a58b929b07 0x36162be87ae9727 0x13ca6c3cd7510c6 0x654308850b0a5a)) (q (w 0x1eac00387fb10f6 0x120c5c086150c32 0x170c08c811d0236 0x362e2da8d898b8a) (w 0x362a5b8cb711209 0x24343ef8861113e 0x189a6c5c909120e 0x160e17c87330b06))) (q (q (w 0x13ca1d7c2d5075d 0x1a8c3b54d8d8c2e 0x17642ed8d4c9b1f 0x2a3461e8a8b1a9b) (w 0x7145c08a6117e6 0x2a2a61ec9371376 0x17d461e4d919876 0x30c3f387da9b27)) (q (w 0x1134051813d054a 0xbdc1c6844b1a0a 0x17546c98a049b2b 0x365e2ea8a929b27) (w 0x34dc55a4d939b26 0x34de39f8a450e7a 0x1cfc5224d999426 0xfec1d389ae9b37)))))) (q (q (q (q (q (w 0x211c484883105aa 0x26be48787bf120e 0x364c56585f51b31 0x7143154d9380c2) (w 0x714417807c9b33 0xfec1d38d949b3b 0x7146c84d9585aa 0xf8c3b5867d0d4a)) (q (w 0x211c3df8d9514c2 0x23bc5888b9d173e 0x17e42fb874b11ce 0x26e449b89bb187a) (w 0x24de502834512f6 0x360a4ddc1950c21 0x7143098bdf0daa 0x360e343866a987b))) (q (q (w 0x156c3814d918c2a 0x24dc5474d958d22 0x2ad249bcd970baa 0x239c16a8d7f0e8a) (w 0x23945ae8981148a 0x35fe56383450e96 0x8c41c780a30241 0x284a6cbc7f11032)) (q (w 0x35fe2fa8a911afe 0xf6009800f0079 0x2b2a6cfc17708dd 0x1846c989371afe) (w 0x48413c8d28926f 0xe2c17b844b0146 0xb541fd83a7071a 0x241c42389091062)))) (q (q (q (w 0xbda694c90f0f7e 0x35fe16a83b1017e 0xca46c9c73f13f9 0x368e2b687de9b43) (w 0x1394348855b0a29 0x209c3da84950566 0x4843f987f50f5e 0xbdc03b80a3034a)) (q (w 0x112c1c6838b00fa 0xb541fd83a71a52 0x243c3df8907108e 0x1de48488311afe) (w 0x13961d3818b0899 0x1f427281c700ed 0x258c48f89a30b7e 0x242441883a707f6))) (q (q (w 0x1dd46d0890f0f7e 0x19d203bca0107f6 0x2e8c17b4515847a 0x1f7a5d1c0bd1a0a) (w 0x8c2694c5710c42 0x299a5a5c1211696 0x1cfc4c84da58d7e 0x36a624c862a9b4f)) (q (w 0x28ca306c60d0899 0x34a41184dab8e7e 0x1fcc3fa87af103a 0x9fc1448206903b) (w 0x36b62bf8ace9a53 0x8326d7c6151575 0x30d26d8c08f0126 0xfdc5234db3989a))))) (q (q (q (q (w 0xe9c5d14db594e2 0x24de2ce89369747 0x1fa6dbc80f040d 0x17d4635407f881e) (w 0x15c42b987aa9b73 0x228c2b68c4c8ae3 0x19f455286150c4a 0xb540e28bf11a9a)) (q (w 0x65a2b9c9c3127e 0x4f43eb87f90b46 0x11340b482850a7e 0xe341c587730eea) (w 0x2e7c4228b5d10b2 0xe9c1fd82d5105a 0x1b245524197867a 0x29940cb89048ff3))) (q (q (w 0x28244e089830ae6 0x17545434197955a 0x18449b8aab032e 0x15ce30c87ac832f) (w 0x28923d6c40b1ad1 0x35a249bca290d7e 0x287a6b4ca1b0662 0x65c5168d3b0baa)) (q (w 0x20c448c406180c2 0x34ee65388fb032f 0x1f726ddc73f197d 0x1cfc51d4dbd963e) (w 0x102c6d6859d1b7f 0xbdc05c81209b5b 0xbea6bfc2d51afe 0x2eaa6e0c1c5017e)))) (q (q (q (w 0x370e65388f516ba 0x2aa46e2c3451b39 0x329a6e3ca090766 0x372e4838dc996ea) (w 0x70409080b905f5 0x6b4333823100b2 0x1f7c422838d0716 0xb5447d88f51062)) (q (w 0x1e43fa881f194e 0xecc3b98b8b0fa2 0x15b46e589831382 0x21220e0ca090b7e) (w 0xecc142838b032e 0x372c3b9419785aa 0xcac6df4dcd832e 0x28240e08dcd1b9f))) (q (q (w 0x372c3ba41c19b8e 0x370c0e086031b8f 0x2ab20e0c0611b5a 0x7060e08dad8b3a) (w 0x264a6bdc01f1af5 0x3dc4a14dcd8b4e 0x1f7c333838e9ba3 0x365c06180a50146)) (q (w 0x199e3e88ae90fd2 0x25aa6e9c73f146d 0x13ec04e4dd58e7e 0x1a2c31086689baf) (w 0x1ebc5858d9709d2 0x17dc3b787db15d2 0x103420782d50766 0x188639f8d5c89d3))))))))) (q (q (q (q (q (q (q (q (w 0x2aca345c73f1355 0x37665e18d5d8e8a 0x30a6edc6c91565 0x1f4433387e90006) (w 0x37760e282fa8ccf 0x16fc16a8dd90cce 0x27444c9840d081e 0xd0c2fa87711062)) (q (w 0x1741a2840b1486 0x2c2c6ec8ae89bbf 0x174c2eb806b04a2 0x264c4e9894f129a) (w 0x103c6ef85f513a2 0x102c5218a8f081a 0x1a3c6624ddf868a 0x50c30885611bc3))) (q (q (w 0x21b444181c505f6 0x16c2d28dd90f6e 0x21145ae889f1bbe 0x23d447f8c6d1062) (w 0x290c2fa8ca711f6 0xecc4a6899313a2 0x1034205840f05aa 0x1840e08d3b068a)) (q (w 0x1dc435f8a408383 0x23d451a8b5d0ca2 0x28f465385f50b4a 0x70439f87550e7a) (w 0x102c0308d3b064e 0x376639f8a108383 0x102c0e089fd0b4e 0x35566aa80c28383)))) (q (q (q (w 0x223a6efc0111191 0x7046e14de38022 0xecc6ce41c180c2 0x379e39f8aa89bcb) (w 0x37962058a3b1bca 0x28ec6f283451bcd 0x5a45c44de58816 0x2e2c09f80a3032e)) (q (w 0xbdc1c687730eea 0x23d4418884516ba 0xb541d98ca711f6 0x28ea0cbc9c11306) (w 0xcac1a28b899bce 0x7045048de5032e 0x2a0a0cbc5bf00c2 0x34ec03041c18b4a))) (q (q (w 0x379e0cb8a151bcb 0xd14523873f1591 0x28546f38de98656 0x25640034197832e) (w 0x2566279887b00be 0x43a6f3c5f11b8d 0x169c5044deb82aa 0x379c20589fd1bb2)) (q (w 0x37946ecca09140e 0x166a6f2c19700c2 0x1fc3d5886f1a72 0x120c08e8ae90fb6) (w 0x1f7c2e185c50a72 0x2d743b885750b4a 0x23ec47a8bdb10be 0x25344c989d1194e))))) (q (q (q (q (w 0x103420782d5153a 0xd0c03081970bea 0x1fe6f2832b068a 0x1cf43ef86131479) (w 0x329c47d873f0aea 0xb54030807f1252 0x2e246f2832b032e 0x1fe6f283450656)) (q (w 0x1fc5c48de71af1 0x65c030832b068a 0x65c0308dd91bca 0x37a469d8a1480ff) (w 0x18403f8a15032f 0x4c008889680c3 0x113203fc9a9001e 0x272494c3ad0326))) (q (q (w 0x349c3ef49a98a2e 0x170c08e83890a72 0x23ec47a885f0b8a 0x78c57e874a9713) (w 0x349e34c875a95fb 0x18449743b5876a 0x1cfc5d48a169a73 0xfec4944d799446)) (q (w 0x24ee16d893a9253 0x34e26ecc69911c5 0x35e60308a2f1af2 0x78c18b858f1a55) (w 0x1cf416d840b144a 0x2ba26f2c73f142e 0x37926f4c40f081a 0x35e44848907107a)))) (q (q (q (w 0x18451789fb1a72 0x34e6112867480c3 0x2a3435f87451511 0x2e8e16a8ba29af3) (w 0x8c26f2c1bb05f1 0x1afc6ae4ded9032 0x357653687991582 0x1afc51d87451545)) (q (w 0xfec5328799154e 0x37be4c087750ee2 0x34726f8c5d51a3d 0x2bee0f1874b15f6) (w 0x30f62fb85f91879 0x37ce0a580af0051 0x19ca4ddcd171375 0x7141044df589c6))) (q (q (w 0x6543e887fc9bef 0x28425b859a8fa3 0x34323fec0c3000a 0xfec2d38ac71aba) (w 0xe0c2fa87750ee2 0x4642e24d0d80c2 0x37be6f780609abb 0x37bc68f85d51555)) (q (w 0x34365678d0d1556 0x2b1a6f7c40b162d 0x2e542ea8a13134a 0x34126fccd0d1212) (w 0x37f61fd8dfb874e 0x243444f88611b11 0xb544318993129a 0x120c57f4d89920e)))))) (q (q (q (q (q (w 0x38c07285c31376 0x102c187831103be 0x241c4308909107a 0x26ee2ba890d113e) (w 0x284454e85751b11 0x34346fc85a71ba2 0x2aa257fcacf0bea 0x2e5457f8a09134a)) (q (w 0x28224d2cd0d1212 0x26941d985a71b8a 0x343669d8a1095ff 0x33c423482650ce9) (w 0x1b3c3088abb030a 0xfd44e9894f109a 0xb243b886b50eea 0x50c2b08610929f))) (q (q (w 0x1f5c333887f00b6 0x16940e282fb129e 0x174c2eb895d04a2 0x23fc4188845113e) (w 0x103465388fb11ea 0xb543ba8771081e 0x264c3ce86ff0766 0x17d42bf832713a2)) (q (w 0x1e7c6868aa90686 0x28444d280610eae 0x26946e585bf15fe 0x1dc42ba8b888ccf) (w 0x103c20688f516ba 0x2a744a7cde7194e 0x253455485f50cce 0x2bfc4d289d11326)))) (q (q (q (w 0x129a333caff159a 0x2a024aec487099e 0x17546cd49a58b4a 0x2ad24e9c6670816) (w 0xcac18781e30e7a 0x242441e873f148a 0xb544e985d51756 0x150c06a49d38cce)) (q (w 0x2e261fd877495ff 0xe0c53185f11b4d 0x343603086670f2e 0x34341fd8d1f0ee9) (w 0x1e9c6ba82309a1b 0x35d606187e3102e 0x64415280a30376 0x1f41c6838b075e))) (q (q (w 0xcf4226844b05ee 0x252453583fb074e 0x211c16a8a9b131e 0x366e30987de9b13) (w 0x15d43ef8d5d1375 0x24b448388611212 0x76c2f889731362 0x28cc195830f075e)) (q (w 0xb54531873f197e 0x243c3df8d89107a 0x1e5448389091062 0x34d20edc57f0f2e) (w 0x76c4ddc3fb074e 0x243c41887bf1b12 0x16a46868909120e 0x199c03087970f2a))))) (q (q (q (q (w 0x17c469b41db8afe 0x199c4e981db153e 0x274e6dd877483b7 0x20746bf4d0d8bea) (w 0xebc15280a30376 0xbdc03e838d0716 0xe9c19e84e50896 0x263c4a48a6b07f6)) (q (w 0x139641882d5151a 0x2982240c481096d 0x13944dd84b78b3a 0x241c48788470f7e) (w 0x13962df8d0d1212 0x2a6c53585f11701 0x362c2f889d2903b 0x24b44b985f10ade))) (q (q (w 0x26ee16a8a6114c6 0x25fc4de8d9715d1 0x5a42f886c70d72 0x1dcc5c5813f0376) (w 0x1f41d7838d0eea 0x20c44238b5d05ee 0x112c42d885910ae 0xfec1d3833d055e)) (q (w 0x1e54272881d1376 0x34da272c2d50f2e 0x1840ed84e50bea 0x36844d741db8cce) (w 0x218a272c57f0b7e 0x9546ba481d8aea 0x1f417b82810352 0x4641c5832918be)))) (q (q (q (w 0xfec423838d023a 0x281c6c982d5074e 0x20c43df8dfd09ca 0x1dd44848907121e) (w 0x28041fd8963123e 0x1843338a130f2e 0x13962fa857f03b6 0x281c2b78d570fbd)) (q (w 0xb543ba890900ee 0x1de3cb8a0107f6 0x1da48fc33f1745 0x284c2728a050bea) (w 0x1de333806103b6 0x26040edc73f1481 0x1e6c1a1892b09cb 0x372c333807700c2))) (q (q (w 0x169453e496380ee 0x16c30c8d96935f 0x331431282fb00ba 0x23d46368831108a) (w 0x7143478ca711f6 0x25044e28de910ce 0xecc16a84c30e7a 0x26ee206840f0afe)) (q (w 0x27161d988fb179d 0xbec31287330ff9 0x21c42d281c50d1e 0xb546f487b70fca) (w 0x1034207857f0766 0x21c62d289b48ffb 0x16c2d281c51bc1 0x37a43fe886700ae))))))) (q (q (q (q (q (q (w 0x16fc4dd857f10e2 0x27145ed883118da 0x30fc3b886c50d7e 0x15e3cd84e50eea) (w 0x8c202dc3b3179d 0x4f417d838f0376 0x4f602c82d50286 0x15e4c08dd500ad)) (q (w 0x15a0a1c0951a2d 0x18403b89631b96 0x102c0ed40578cce 0x241a272ca9b1bce) (w 0x24ac27247fd9902 0x2a6a272c79b0686 0x263c4a489cd129e 0x199c03b80570f36))) (q (q (w 0x169453a487180c2 0x244308494f9376 0x36342e14963812a 0x18442ad85750fbe) (w 0x26ec09e87d09377 0x258c6f4881910ea 0x211442f889f129e 0x23ec47a88ff1062)) (q (w 0x11141d982d5194e 0x1dc02b806109ca 0x10342078c3f0cce 0x1dc435f86c50eea) (w 0x2f6c2cd413d90e2 0x25fc653857511f6 0x15c09e80370066 0x1dc43887fd00ee)))) (q (q (q (w 0x8401182fa80af 0x15e2fa8056827b 0x34ea206cdbb1b8d 0x17d420644e58686) (w 0x15e03b866700ae 0x1dc42058d79146d 0x6542998610881b 0x1f7c2b987fb1bd2)) (q (w 0x71417d80b90b02 0x20c409e83fb081e 0x37043b882d50766 0xecc47d8831081a) (w 0x258c47a8b5d05aa 0x65665388ff113e 0x71417d85851b31 0x6544bd898f0d1e))) (q (q (w 0xecc47d883118da 0x6562728ca705aa 0x1f7a206cbb705ed 0x22fc27481ad0b02) (w 0x23ec418813d11fa 0x17c405c8121071e 0x2fc2fb8de90fe2 0x23d442283b3081e)) (q (w 0x1c22090c2d5194e 0x48434a82ab0c16 0x23f465c876f1bba 0xecc65388fb1062) (w 0x375420581db05aa 0x1e6c0ca8dd30d16 0x15c6e18dbb0816 0x15e03b866700c2))))) (q (q (q (q (w 0x20ea090c40b1b25 0x4845d5413d96ea 0x15c65388f516ba 0x37b202bc66700ee) (w 0x5a41428ae90d72 0x1dd45c587730376 0xebc03e838d0716 0x215c418884716ba)) (q (w 0xcf465d885b10b2 0x299455383fb074e 0xb541c187970f2a 0x1de50489c11306) (w 0x28245538dcf1255 0x18433380771556 0x20c4482412180ae 0x29940cacca711f6))) (q (q (w 0x1dc55581210f36 0x18433380571412 0x17546c08aa080af 0x16ec5564077838a) (w 0x354a090c0571592 0x31c408e86170c32 0xec42ea8aa100ee 0x4840e28d9d05f2)) (q (w 0x15fc4cd895505aa 0x1d2c4738b9f1596 0x15c5648a15068a 0x1de02b8acb1be2) (w 0x4862ad85130e05 0x2b2403b85b31525 0x30a03bc057155a 0x1f1c3e741ad8326)))) (q (q (q (w 0x1c3400f86910d26 0x114c0c8860f0b4a 0x204c42c820d11e2 0x24144198b9f1972) (w 0xe9c4ec8955038a 0x1e5456282af067a 0x1dc50a879714e2 0x15c55680611596)) (q (w 0x6ee44f861080ef 0x2c2c0c582a515d1 0xa9639f8a46850b 0xa92155cc830c21) (w 0x65c03b43af8656 0x24bc03bc057142a 0x122428c84a6832f 0x187c0ee86388763))) (q (q (w 0xd240c9845089cb 0x2c2c348870c89d3 0x1b1c3628ae90286 0x50e4d389671246) (w 0x82c0ef81e10c41 0x345c58587c5003e 0x248c0a1870b0ab6 0x242440889a712ce)) (q (w 0xeac274890b1972 0x11440c5844b0752 0x243c3df89fb055e 0x2c2a0a1c3fb0eea) (w 0x1b1c3628ae90d22 0x50c2ae8c270e16 0x11441d583a90316 0x269c4b389230896)))))) (q (q (q (q (q (w 0x242c65c89fb055e 0xfec3ba890f0f7e 0x27ec50d8a231ad2 0x1e5c3ca8a290bea) (w 0x288c0308a2d032e 0x28920a1c077145e 0x2d021d4c6bf0e7a 0x28945d7868f1856)) (q (w 0x32e462c8c6d0e7a 0x1dd448483a91216 0x50c0cb8a290f5a 0xea603b8a2f13f6) (w 0xea21d5c3b70eb9 0x1dc5178a230bea 0x14ce1a489288753 0x1dd44838b7516f5))) (q (q (w 0x1e6c50d858187f6 0x50c0cb83a90bea 0x18403b8a2f1446 0xd1419e8a6c80c3) (w 0x50e2ea8a9a80ef 0xad20cbc61b10c5 0xea6106820904f6 0x1f0c00f460b803e)) (q (w 0x1ae43b9460f8fae 0x1a560e28db08ccf 0x1c2a384c6c70ee5 0x1f723d6c0950126) (w 0x168450247c39632 0x30445e08c3e8fa3 0x30fc35f8aae8fe3 0x71465847fb8ee2)))) (q (q (q (w 0x24a62cf8a8090e3 0x24024a7c56d1409 0x217c2e1484b9096 0x161417d496391ea) (w 0x69412a82308b0b 0x25ee59382f692cf 0x17124ddc2c90e59 0x4c01d49c58ade)) (q (w 0x186c58349d38022 0x2c9e02484dc960f 0xc4a59fcd15167d 0x2ba25d1c311050e) (w 0x2f2a5dbc53b02de 0x22b43824bcf86ce 0x1a3c143827d175e 0x1a3c63748ad8d7e))) (q (q (w 0x309c2648702984f 0x112613c6bf0d1e 0x2fec29d85110bea 0x1eb438187d710fe) (w 0x22b40b786130d1e 0x14ec61380370ee6 0x31bc35f87fd0ee2 0x349a022c7c10d1e)) (q (w 0x6fc58047c18786 0x186416b87de915b 0x4400788d49603 0x1f0c31149c39386) (w 0x30ae286849c984f 0x32061ab83551285 0x1894641c73505e9 0x1f5a658cc6d1062))))) (q (q (q (q (w 0x32ee1888ba307fe 0x331630a87c310e1 0x3104686cb9d119d 0xcf40e28cb09a2f) (w 0xa5c6754d27877a 0x8ba69ac39d0742 0x2db269bc2810352 0x291c4388b6d83c6)) (q (w 0xddc1b18a2f142a 0xd8e35b861506de 0x2d663818b590e95 0xfdc57980e118a9) (w 0xdcc1bb8a7113f2 0xc9c1d98889142a 0x291c16d873d156e 0xeb44754c558e7e))) (q (q (w 0xda41b68a71142a 0x1cfc5238c55145e 0x105a475c73d156e 0x18e4189830f02d6) (w 0x228c1de8b4715f2 0x184c5ef888903c6 0x162c549441785a6 0xbda05ec0b5017a)) (q (w 0x188c24780bd17c6 0x29c44fc83bd0ec2 0x105c50a837306ee 0xc9c4ec899b11d6) (w 0xb4c39e8ab70c26 0xe8a3b0c73f148e 0x323c475c39d04ca 0x2a0a5f1c58b1be6)))) (q (q (q (w 0x12bc258804109ba 0xdcc0e28a1498ab 0xbe417b83bd14e2 0x1cfc52382d3064e) (w 0xe8c13283f29a77 0xfdc52e4d57873a 0x28541b98d5714e2 0x245c0f183f51be6)) (q (w 0x2a4c18983110b16 0x34ec41685a315f2 0x1cf455b83271596 0x291c07082d305ce) (w 0x34ee4fc80bd0e7e 0xe9c1888b131075 0xe82589c2d307ee 0x162c6478df304ce))) (q (q (w 0x35a62d18a929aaf 0xbdc1d2876b1aae 0xb9c4ed8957173e 0x35a26bac9f9017a) (w 0x20ec18883f517c6 0x2f45898a5d1aea 0x276c4ab89f901c2 0x2f7a05ec2d305ce)) (q (w 0x2adc50a86130f86 0x19f42b68a4705a6 0xddc05e8a709627 0x291c3a7832706e6) (w 0xd8c55f40bd8e7e 0x2fdc6ab8d8f158a 0x255c5898a93122e 0x2adc3a7873f13b6)))))))) (q (q (q (q (q (q (q (w 0xd8e05e82e70e7a 0x19f41b183a51111 0xb4c39e8ab7064e 0x2f450a873f148e) (w 0x2ab42ce8a9286c7 0x1dac1ec8c8f1627 0x1d3c4ed895706c6 0x82462a897c86c7)) (q (w 0xbd44198813163e 0x78c169876b074a 0x28540e28ab7148e 0xc4c07089f897c7) (w 0x228c5388af906ea 0x19f44448bdf074e 0x78c1b18a5d17c6 0x1d3c19380bd142a))) (q (q (w 0xb4c39e8ab70ea2 0x1ca205ec73f148e 0x18e456282a30d6a 0x222433e868f040e) (w 0x20cc4098b1f0c26 0x78c0e283bd05ea 0xddc1ba8a1514e2 0xc9c05e8acb1a76)) (q (w 0x1cf455b87510e9e 0x2f639f8a4705a6 0x339c07280e10c1d 0xc4c10484b1096a) (w 0x2be440a897d0c72 0x2d5445188ab168e 0x266c50a81e3038a 0x184c52382d313b2)))) (q (q (q (w 0xacc2294363956e 0x1f1c5858825031a 0x2ab20c6c3bd0f8a 0x3e619380f90326) (w 0xb4c1938b6105e9 0xef455b8613091e 0x20ea5b0cacb14e2 0x14dc65d8be390c6)) (q (w 0x15dc259859b0faa 0x1a5c3e787cb0f5e 0x1f7a3eac7ff0c26 0x31b43114c558aea) (w 0x1f543b18cbb91f6 0x184c4ec899b12aa 0x222c2cd47d581c2 0x18dc29c853f090a))) (q (q (w 0x1ebc57485770966 0x1a5c1ff87cf1616 0x22d43b18ba30622 0x2dc3ea88ff1082) (w 0x27644cd89550176 0x3841de861305a6 0x3e2242c1c7037e 0xef417b88350fda)) (q (w 0xddc4fc80e105a6 0x123c1b1837314e2 0x291c193873d017a 0x121c26040f98e7e) (w 0x1d8634787608fab 0x804261803101f1 0x1cf405e848f06c6 0x2a0a018c3270e7e))))) (q (q (q (q (w 0x1a5c0c680310b5a 0x71c10089d912aa 0x2be45d18b9f10b2 0x2d8424282f7105a) (w 0x38416983bd156e 0x29c4523837713f2 0x2f4247836306e6 0x1d84193873f0e7a)) (q (w 0x20cc58c86231596 0xef45b0848505ee 0xdcc1bb8a7113f2 0x2adc193861306c6) (w 0x1cfc52382d30e7a 0xc656580bd091e 0x1cf4193837306c5 0x3e639f80bd091e))) (q (q (w 0x6361fb8be30621 0x2672242c3d9191d 0x19f464786a50f86 0x63452e84850ed6) (w 0x255c2ea8aa10aea 0x35a4309848f13b6 0x3e453880e105a6 0x1cfc523874f064e)) (q (w 0xc405e873d156e 0xddc24783628063 0xc9c05e803113f2 0x2d0a018c73d0e7e) (w 0x2f63b583e707d2 0x3e61f383e900d5 0xd8e25984b515d5 0xc02242c65109c1)))) (q (q (q (w 0x1f0e1b7876181a2 0x1d8a3f6c1c71875 0x67a41ac699077e 0x313447a484182ee) (w 0x126c24a8b029117 0x2bfc2704957817e 0x5cc0cf499d89ba 0x2f724edc10f0216)) (q (w 0x23ec3ad4aff8bf6 0x249649282f69687 0x2d8630b86190f4d 0x1d2a4e3c9c711bd) (w 0x13c2452c1c5114a 0x10041874ba39b0e 0x339e4a388c89877 0xc9269dc2450ce9))) (q (q (w 0x1dda6abc1f30842 0x103c6714d698d6a 0x1adc30d8c60881f 0x35d61e5839a99c7) (w 0xc4a6bccc4d11c9 0x11e42784d7f9086 0x361e2dd88949b03 0x3626431883b162d)) (q (w 0x17141fa81110739 0x1d626c5c5f10eea 0x5b43ba4d8d8d2e 0x1d520b6c4130622) (w 0x24fa6c9c79b0ca2 0xe946c5493f8b3a 0x24fc4e34d978eba 0x260058009001a)))))) (q (q (q (q (q (w 0x3d2005c82d1889 0xfdc604400d82e6 0x92c1d0493f8652 0x30261de844a938f) (w 0x3022622cd2b1075 0x1efc17a830f0406 0x24244878831107a 0xef420082d30652)) (q (w 0x91421883a29813 0x367614f84409a57 0x18da6d0c80903d5 0x169c4644da78a76) (w 0x35be1dc8d6e9b77 0x112a6e0cb5d17c1 0x21626e1c28704f6 0x5943ba4dc796ea))) (q (q (w 0x154c339416582c6 0x373e2fd87749b97 0x1dca6e8c1d9043d 0x11400d4dd58d92) (w 0x37861e0875c9bbb 0x37a61d382d51111 0xee61dc81c705f9 0x34ea6f6c5fb1725)) (q (w 0xb5c17c4df18dde 0x34a431c4df9837e 0x12544564d2983c2 0x1ea43b948ad8936) (w 0x1ea6004808319d6 0xfa4675c1590601 0x74c0ac83049bff 0x1a9467583e906da)))) (q (q (q (w 0x2404686a307d2 0xc141b681d287d3 0x380e0ac8e018602 0x177c46f85b311a9) (w 0x232404686a30b67 0x2e8a1f4c00907d2 0x1edc3ed838710f6 0xa0c23c816f111a)) (q (w 0x1ea44268511034a 0x2ce43348c3f0ee6 0x1f645ae898d0c4a 0x2d6447388e5173a) (w 0x1ae417f83270e96 0x1ac00d82710c2a 0xe400e85b31736 0x22c433e808d005e))) (q (q (w 0x243b4852907d2 0xb4c652874a87d3 0x26423945b3865e 0x266004879907c2) (w 0xb2c16481d305fd 0x235204cc3e10132 0x53c09a47a98b76 0x2e8e0aa819c931b)) (q (w 0x23241b387a91129 0x26604c87a986d2 0x11aa652c6a90ed5 0x11ca702c3e10f52) (w 0x1ea61f081550f52 0x1c143d786bb0fb5 0x6f40ef80df014e 0x11ec68e83110406))))) (q (q (q (q (w 0x32e457c86250c46 0x23b44728b9d10c6 0xb6c30a874b11ce 0xfa4461841f111a) (w 0x225446d876b0cfa 0xd9c1a888c9111e 0x74193836906ca 0x26400d802f0072)) (q (w 0x363c4588e0507ea 0x241f0808d0f52 0x1abc13882fe803b 0x264053c76b0a52) (w 0x7404687a91b1e 0x228200ec00907c2 0xb429084db0b62 0x1ac10a88d511be))) (q (q (w 0x9a40ac82cf191e 0x9c04682ff0602 0xf84004803f0106 0x1daa046c01d0132) (w 0x2341b282cf04da 0x2641f08083003a 0x98c182401d8012 0x2661318248811b)) (q (w 0x7600e879719cd 0x1dc206fc5190a09 0xcac20b41df8bf6 0xfa600486a28407) (w 0x1aa20bc009161d 0x2428e406b8012 0x14660048b1089b7 0xf9228ec00917e5)))) (q (q (q (w 0x245fc43e58012 0x1aee0048b9a8d47 0x33c23d4c00917ed 0x243564b0f8012) (w 0x2c460048c8e8d5b 0x21201fc009007d 0x2401d40858012 0x20600480808077)) (q (w 0x342203dc00900f5 0x244b84b9b8012 0x20e004808292e3 0x342a5f9c0091a31) (w 0x2401e4bf78012 0x2fc60048bf0807b 0x353a5fcc0091a99 0x246c74c8f8012))) (q (q (w 0x274e00489d299e3 0x2cfa07cc00901f1 0x2405e4b3f8012 0x78c07089ee8013) (w 0xc3a05ec30f0622 0x2252684c2d30652 0x26840088013001e 0x1d2c5948c10912b)) (q (w 0x246c4cf87d29343 0x94011862a9a17 0x24043df860c9a33 0xb2c398460d8eba) (w 0x4c46d4d4d8f32 0x26b64d68011001e 0x189a6a7c6971841 0x320e63688311906))))))) (q (q (q (q (q (q (w 0x36126c7c3d90ed5 0x56c0354d858af6 0x20ac4864e058a52 0xdb41b7804a9c0f) (w 0x56c132806a9c13 0x1c22705c39d0746 0x9cc035470984fa 0xf4c1ea806a9c1b)) (q (w 0x3832708c2ff1c1f 0x55e18182ff02ae 0x35a706c2470cf1 0x12a60ac84a9002e) (w 0x28c452e8d6d14a9 0x166639b85989c27 0xe6a70ac67f0cd1 0xb2c3944e1787ae))) (q (q (w 0x386e1d68a309c33 0x138270ec3510601 0xbe270fc4df0faa 0x3d2710c6270e6a) (w 0x388e087810d015a 0x389620886c70eed 0x373a6f2c2d71bc9 0x2222713c5751a62)) (q (w 0x371c2264e298656 0x38b662c86369c57 0x38be34288cb1331 0x1582718c68f17f5) (w 0x1a143124e339102 0x38de09883a09c6b 0x112a594cb290c4d 0x100458b425b84b6)))) (q (q (q (w 0x14c429f8702962f 0x14fe1d6875a8a63 0x38e636384110ee5 0x349e5788d2711f5) (w 0x38ee1de82d305ed 0x2f7271ec1ff0431 0x6c40eb4e3f8be2 0x38fa720c2230442)) (q (w 0x78c6614e4397d6 0x1ae467f8c409987 0x78c5cc863899ff 0x1d2a5ccc4010c26) (w 0x6e417f4e458696 0x185460a8625074a 0x10143ba4e478d0a 0x32343b94e498bf2))) (q (q (w 0x393639f84429c97 0xa2727cc5b0eed 0xb4c6794e51802e 0x21ae435882899e7) (w 0x1b543b982871995 0x18640d186249ca7 0x395643085c28347 0xaca72bc2d30625)) (q (w 0x9f6226845304fa 0x80a72cc73b1285 0x34445d42038d1e 0x2c645f64e5b86d6) (w 0x397e06883049cbb 0x74a730c2470ce9 0x2d7c03e4e638366 0x26fe3cd89be80fb))))) (q (q (q (q (w 0xb4c732cd7f116d 0x39a61d9875a9ccf 0x39ae068836b0605 0x2492736c5f71785) (w 0x18bc6174e6f8766 0x31ee1948c7a8c5f 0x102c68e4e71877a 0x39d62ce8a909ce7)) (q (w 0x273a01ec0110079 0x31c05949cf81ce 0x3c00988dc9cef 0x224273cc0e70022) (w 0x39c008800f0026 0x13742a184e09cf7 0x2660d980988a87 0x30aa018c73b0061))) (q (q (w 0xd646ab4c2b88f2 0x2ede01b8bb69aaf 0x152a619c61b1865 0xcf46b7454b8aa6) (w 0x37a619e8de89adf 0x2c3270ac6151c29 0xd1445249419282 0x2c3601a8d70914b)) (q (w 0xd8a02bc76d00ad 0x8c4564363806e 0x35c63b68060915b 0x179273ec20100c1) (w 0x1bda2f0c5e100ce 0x1aa2f2c6f50116 0x1fb237ac0e70296 0x19844cc46f78d12)))) (q (q (q (w 0x26661998b168fdb 0x35c202bc2e700ad 0xb9c73e4b178402 0xf6073803c9ae3) (w 0x88a73ec0490441 0x247c4fb4e7f8092 0x137c28f84aa9d03 0x3a162608e8389ba)) (q (w 0x44009800f11b1 0x36f463e4e8781ce 0x3a260c2855e9b7b 0x17440a785250bd1) (w 0x145c06a4e8b87de 0xa8c10d4e8d8a82 0x29e2747c1b903b2 0x184c7184e918b62))) (q (q (w 0x2a8c2da89ee9d27 0x3a5e30986229d2b 0x274a74ace951511 0x4ca4e9c0e7001e) (w 0x1a3c52b4e998162 0x3a7603285e89d37 0x3a7e2e8814f0265 0x27f2750c17f0871)) (q (w 0x27f2751c329067a 0x7144ff495b92b6 0x3a9e44587589d4b 0xca460d4ea98ada) (w 0x3aae28d85069837 0x3ab650c82db142d 0x2652757c2db1d4d 0x14e436b49958c2a)))))) (q (q (q (q (q (w 0x1dd43b885c30516 0x2e6229ccb5d10be 0x2fa45c446d78d92 0x1b241ae4eb18a7e) (w 0x3ad66448bfe9d67 0x3ade43189070ef1 0x14fa75cc1f1043d 0x1d5275dccb517d2)) (q (w 0x2a408f4ebd88ae 0x3b0613082cc9d7f 0x2f72761c0451451 0x2862762c75917d2) (w 0x3a40404ec780c2 0x3b2e4838af49d93 0x22ea4d4c5411351 0x89413a4ecd86ee))) (q (q (w 0x200e3d988029d9f 0x35e63a586151af1 0x28b2768c33b142d 0x1247114ed3808a) (w 0x3b5e32a8e7c9dab 0xe8276cc6c9144d 0x5e474c4edb8252 0x6427f824a9d33)) (q (w 0x152424585049dbb 0x34061b98d009dbf 0x36e658f890b1b71 0x28bc6808a291446) (w 0x1afc30986370e76 0x28bc6808a290962 0x1e5c7694ee18e76 0x3b8450e86570eaa)))) (q (q (q (w 0x28a4517873d144a 0x3b4e1b98d010e76 0x3b86073879717f1 0x17642ed80f919e1) (w 0xa5c1244ee381ce 0x3b963c186728493 0x4400780131119 0x10043bb4ee781ce)) (q (w 0x1afc7278bae9dd3 0x3bb662d8cca9dd7 0x1f5c1e34eef8eee 0x5ac12c8447028a) (w 0x81c17a82f90a7a 0x18ec18783131a52 0x2be440a88371996 0x189c45188ab168e))) (q (q (w 0xcac0f18613038a 0x5f60c1817c82d7 0x378a1e3c14f1d31 0x19d2223c0e70026) (w 0xc02694c0e707d2 0xc1a6f1c0cd06ce 0xfc2778c27304e2 0x2cfc779c26f02b6)) (q (w 0x2cfe07387610606 0x2a8a707c0e71c1d 0xc4a77aca3b03c6 0x2d1c57c8c190e6a) (w 0x2b142008a6a9def 0x181430389b29df3 0x4c6ef49b381ce 0x9c41824ddf81ce))))) (q (q (q (q (w 0x39c07c876b1df7 0x3bfe13781d69dfb 0x2cfa71ac6151c69 0x3c0e1aa8f0181a2) (w 0x3c1616a834115c1 0x39c2eb85d300d5 0x3c2634e86769e0f 0x2632785c25f05e9)) (q (w 0x26361d0839b02f6 0x105a1f4c0e707d1 0x39c035441781ce 0x11e073804680d7) (w 0x136a025c0e70095 0x39c28c44db81ce 0x1476073851c8a33 0x1a8a1f2c0e707c9))) (q (q (w 0x39c35d46a381ce 0x1ea607387a88d77 0x1ab2587c0e7161d 0x39c58846ad81ce) (w 0x4e07380129623 0x42007c0e7001d 0x39c5cd401181ce 0x2fce0738bf29737)) (q (w 0x2fc25fbc0e717ed 0x39c5fc4bf181ce 0x323e0738c8e97f3 0x3e2678c0e719e1) (w 0x39c00440f981ce 0x38460738e108013 0x382a0abc0e702ad 0x39c7044e0b81ce)))) (q (q (q (w 0x39e0738e049c13 0x381636e86df001d 0x3c3619383031a41 0x5ec1ec823b0735) (w 0x96a787c13500d6 0x31d4182425b84be 0xf64588425f85fe 0x1e34788c7a918eb)) (q (w 0xf6c1ec806a9e27 0xf3c1e6806a9e2b 0xe840bd81349e2f 0x90e12180109e33) (w 0x2de6482861316f1 0xbfa78dc6a701f1 0xabc2744f1d839a 0x3c7e3cb8c8e89d3))) (q (q (w 0x31a63648c691845 0x932053c3e1014d 0x32743b9424d84ca 0x3c8e2ee80f89e43) (w 0x1ea478d8f258ed6 0xd3419d8a329e37 0x279419a89e08677 0xf64677433b8676)) (q (w 0x3c9e47d8bfc99df 0x18c620086311e41 0x3c861ef83dd00d5 0x1c86390871d04e9) (w 0x1aa794c0cd0601 0x11ac23682c502aa 0x53c1ce4f2b86e6 0x3cb6294826d00d6)))))))))) (q (q (q (q (q (w 0x1ac797c2670735 0x1e5c796846f02aa 0x22643084f2d8a52 0x3cc60e983069133) (w 0x88410f826905a1 0x3cce007803e85a3 0x3cd637087930f11 0x3cde00780131185)) (q (w 0x1cb279cc4e30b85 0x10641ce4f3b8522 0x3cfe28186729e7b 0xa27a0c2bf0431) (w 0x4a014c58b122e 0x334a7a1c435086e 0x1fbc08f4f458766 0x212c1c64f478f96))) (q (q (w 0x3d2e1d98e691e93 0x345e438867f1a2d 0x35627a6c78d1e35 0x7441834d598232) (w 0x149458880f91e9f 0x3c827a8cadb01a2 0x73475c4f538a4a 0x32961f38ca49d73)) (q (w 0x11ac237835b0339 0x176c04d8419025e 0x88204dc51907c6 0x36f21adc2cb0c96) (w 0x4479b4dbd8c36 0x78436686389e6f 0x101c2048ae89eab 0x10265ad874a880f)))) (q (q (q (w 0xcf41044b5b9996 0x18546134209838a 0x2c407a4f578cfe 0x5e41d14f5982f2) (w 0x383c76d4f5b82fe 0x19d434f8b0f1db7 0x1ac27d8b9a9ebb 0x3d8629486729ebf)) (q (w 0x26827b1caed061d 0x285c5148a2715a2 0xb4c57e4f659456 0x13a43df88aa95fb) (w 0x3d9e2d189ec89d3 0x16a45434f698b3a 0x2aa27b4cf6913d2 0x2a327b5caa51342))) (q (q (w 0x3db65498a8b0fe2 0x2b0c56587f11579 0x3dc62ce8aa69edf 0xbfc182836b01ad) (w 0x3dd65e086229ee7 0x2b1455c86150eea 0x73c32081b69eef 0x24864908aac8c83)) (q (w 0x28a47bcc6151149 0x3dee55c8a0f1582 0x3dda7bec5f51551 0x3dde5628aa70bea) (w 0x30c27bfcf711519 0x19fc3118f819782 0x2b0c5658abd1556 0x2ac42588a7c9f07))))) (w 0x2ac46348ab89f0b 0xf87958a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,1153060608667066549),(5,15200369347456217194516),(6,100066363891858),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,9334926305739763105938),(15,145140366901257),(19,106663500726409),(20,959374484850278546),(21,12080996517),(22,14228693186),(23,106663500726279),(24,136901613830197),(28,106663500726289),(29,106663500767378),(30,113261375971486),(31,109414427410578),(34,69827377897575),(35,13423018121),(37,11275534473),(38,13423149193),(39,131954281685163),(43,92367500042293),(45,1711436585461309493),(47,15089778950057228369924),(48,139650057699387),(49,195724143591527),(53,13691617436),(59,1116998264529788969),(60,14942214005766452543494),(61,1071985918897512661),(62,13171245517045613633572),(63,927840490963058740),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,846776247359201428),(75,1053968764226101344),(76,102266259726501),(77,77380587494231998031388848),(78,114912791199944),(83,77380587588830130597200053),(94,767592343199653063989620260905),(96,10182836931263069331474),(97,10182981046451145187346),(106,131955422773452),(107,954848893111279762),(108,954862087519273109),(111,981897982089142466),(115,15906349228),(120,122605748281490),(121,100066162573463),(122,100066162565266),(124,139101912670389),(144,13577312605487772573765),(158,3121463),(161,1139542661415174234),(163,15827576648814569930772),(171,1067465274222354596),(178,210015244001311),(181,20605123191232748948639371889385537542),(182,115463853326510728799469599),(190,122608164495519),(198,242661033077579106528583368726),(202,562985691509071913),(203,1878059875398467634),(206,88521290514584),(207,105563922088092),(209,195720317820963),(214,683372221236001323004608028690),(215,126034132481866612198375459),(221,1932097572764778528),(224,139651399532641),(228,10773132750418941878306),(233,94569275629730),(234,98967322140834),(235,98967590576290),(237,136905304703030),(239,210015244632155),(244,10846928735012546469922),(245,10847144907794660253730),(251,70126220762173494508462216),(253,1035923583082487970),(254,1035927981531660455),(255,1035927981531652258),(257,2535581006037317224051904484605958),(260,10920765254751643549704),(275,4683302148164747874172463977097869418901323780),(289,1058459173606678686),(292,860289794953273506),(294,1053946229137195179),(301,11806407135271785529389),(302,116561185939540),(303,614082641869839596455638401188),(318,6491123774564741343056225133461536),(322,1081692322856198993077444607029363975877869572),(338,139654687866934),(341,1715924790650994720),(344,11215908654132681343016),(345,11216124826914795126824),(346,11216124835161333678124),(347,11216124835161333661736),(358,864788446912544936),(359,1080961229026328744),(360,594281343638898662748470952072),(370,118779101842672837326028818),(390,8053252101),(413,864791194214801465),(429,72846303896839356083912840),(430,495455339551440964),(433,255037108223340089959562477572),(468,6166585413865649138679527527186440),(469,208915598368797),(471,9372067455024725663785),(472,13624737989),(474,208915598368813),(476,11363487114170745593876),(483,12483518615),(498,139101912703165),(500,139104127639708),(502,1135012671898730676),(503,14228742341),(515,118477608298068373619736582),(516,24093073464),(518,14056689230934203318292),(519,1720444883153936415),(523,1071985916615409820),(541,1144019871287689398),(542,131957302050973),(547,7600842277073078861864),(576,12027736557651680100423),(578,9187564030580252770440),(590,11953868503918762827842),(595,112163609419970),(596,954873085387014293),(597,116561924366530),(598,116561924391109),(603,116561118240832),(607,126457663258823),(608,126457663250626),(621,130305752391836),(626,1612349146650714147),(628,107900798801651214345117721),(650,1071986469458256035),(652,16980336812),(654,139104395944129),(657,9445818464106941358256),(664,1657386792527847503),(665,792320013149539043741066928153),(668,562167573919715776909369585446283225726982),(671,1711436585125814331),(673,1044948926493917320),(677,1058468521871622306),(679,1044957722989633672),(687,9187383865151929393302),(688,12396716465226540220488),(692,1121502422638174372),(693,1139547610761666747),(696,14499523693536048365572),(697,1769969080590188548),(704,572025878461554747),(705,881506398395621404264207106084),(706,93090424367600340270727204),(716,11437355163505415086118),(725,1638521),(729,544968543952085028),(731,16644636824),(752,16913219796),(754,1144046262788374758),(773,413832544966538669154628069132443368849432),(774,37782510959185164251922488),(775,193140408490507962174721302534),(784,16710942774),(791,14093884486098266890311),(792,314474552710824718271183757351),(800,8597223169379987177635),(819,1720444884228071486),(837,16710549521),(838,517250301749835605489713145393023891324932),(842,1333096279584350225),(849,139104395894977),(853,138554573168874),(854,1071985916682657962),(861,139104396091548),(875,4685954936511566110761),(890,112161730027669),(891,195720250826797),(900,1720444884227596335),(912,77682376290325531360313508),(924,237501088940082),(944,959370087072440473),(957,1148557009241342140),(960,1148547663123964123),(968,210564866211900),(979,14351864145614343290884),(980,1153060609002741948),(981,14499438098204019703812),(982,202317723713553),(983,14647012050793696116740),(984,14794586003383372529668),(985,14942159955973048942596),(986,14794631044877875544068),(987,15089787958356128956422),(988,27985420396),(989,25503309949),(990,196271349284926),(991,3547457),(992,208915598319661),(993,1121513417821560985),(995,3252489),(996,3285257),(997,14315015698961427202052),(998,77378373754336014710841499),(999,14610163604140780027908),(1000,116559507824680),(1001,14942204997467551956996),(1002,126457663250629),(1003,14351918195407746891782),(1004,3416427),(1005,14610172612439680614406),(1006,233103042428978),(1007,231453774987314),(1008,72844901930781155104465056),(1010,3219733),(1011,3252501),(1013,128656686538949),(1014,1603407919570575428),(1015,3186971),(1016,572019282264440900),(1019,235302065684530),(1020,1053912139242987616),(1021,14094366441079263076446),(1022,25703719025),(1023,3514711),(1024,3219749),(1025,10810089283462109380612),(1026,3350821),(1028,3252519),(1032,3449129),(1033,3481897),(1034,3547433),(1035,3186987),(1036,3219755),(1038,229254751805490),(1041,1541621601013594069809542570573828),(1043,3285297),(1045,3514715),(1047,20737630264),(1048,3449141),(1050,208915598417965),(1051,3547445),(1052,2924855),(1054,3449143),(1056,122608432717980),(1057,3547447),(1058,3383611),(1059,3416379),(1061,3121467),(1062,210015244394575),(1064,855787295844180133),(1066,981897980142665818),(1070,1148557009375559868),(1071,3383643),(1072,3416411),(1073,229254751731762),(1075,3219781),(1076,3252549),(1077,2662705),(1079,3252551),(1080,1603343596931948585),(1081,3187019),(1082,3219787),(1083,12212041833064035303428),(1084,3318091),(1086,3219821),(1090,3449173),(1092,32644797429120939409686569),(1093,209463542431794),(1094,873800593164091450),(1095,873790697559441448),(1096,1035934577795940454),(1098,927837191354384408),(1099,873797294629208116),(1100,4685968444013859700768),(1103,3514721),(1104,900826588974825544),(1106,544994935116832809),(1107,7416419872882147139734),(1108,4058747620859293802546),(1110,210470662604424519479910858758),(1112,1053948976305422442),(1113,233653603721286),(1116,3383659),(1117,7416419872882147139732),(1119,3481963),(1121,1144020968852832382),(1123,2515296122368746694291070814126084),(1124,1116999371088609400),(1125,23958888556),(1129,128107333361833),(1130,106663500726368),(1131,242661032745497172557686931464),(1132,1135013769598091388),(1133,873798394140835894),(1134,873803891698974784),(1135,954869784503271508),(1136,881501563540767069599198150660),(1137,1603340847884378153),(1140,228706942304350),(1141,104466155413658),(1144,96717644530287597978984473),(1145,130857655943341),(1147,1153058407294894249),(1148,1058466322244468931),(1153,15705358435),(1154,1387144423317872681),(1160,828761848514101396),(1161,959367887847751827),(1162,27918278712),(1163,14295793821),(1164,11363757331797856657449),(1166,9298240007917838893258),(1167,29319587364915352709799961),(1168,17047683198),(1170,37782916629923850497703956),(1172,138551887888469),(1173,4612194957624632320041),(1175,16644472884),(1176,58337681405927365620793497),(1177,136349643374689),(1179,8855473082259450224692),(1180,4685954936513512489010),(1181,11437553315291949621270),(1183,11806208973589176557600),(1184,569483248557709473859642834972),(1185,2031768),(1187,106663500726393),(1189,1071986469458288813),(1191,116559507513384),(1193,1245305),(1195,14124447072712326717601454937149063172),(1196,17613853160288775911932482322849480708),(1197,762626076966171254961583095862),(1198,128106796474565),(1200,819747501359243321),(1201,1715923141182242890),(1202,122607761547410),(1203,1342130966160039973),(1204,7859249834636969795720),(1206,1157557611157856458),(1208,1144036913919049874),(1210,139652943691951),(1212,1144046262788341983),(1213,13909115278344526905364),(1214,108208232837426736717086790),(1216,1720444882952609847),(1218,131957099831405),(1220,195720318378052),(1222,981888085410529426),(1224,14094177265709348806750),(1226,195721459228740),(1228,11437553318590417354777),(1230,8855482102657811251336),(1232,544997684500004920),(1234,138551887888481),(1236,14027415752),(1238,927841590474686518),(1239,131954818023521),(1241,9408956492909703970936),(1243,102266795630643),(1245,77380144857966262831554733),(1247,1121528813937238169),(1249,927848187544453216),(1250,1558297154224300058),(1251,70729097265496320885670042),(1253,129758144053359),(1255,113262516822174),(1257,113261375897751),(1259,272377942098479829593042075689),(1261,7084378472408079827080),(1382,16644735096),(1383,2031828),(1384,864790092622274615),(1385,864791196093849657),(1386,6715371514092491055158),(1387,7084369471803746623542),(1388,7084369445960928378933),(1389,117111143178393),(1390,6752269527285920612488),(1391,1071986469458452675),(1392,544989436484976690),(1393,4464553463685533065266),(1394,3121509),(1395,25301065836),(1396,14462598659850004201478),(1397,1582191371073917402547305542893572),(1398,2089281327771555914135819929124868),(1399,986402131338100931),(1400,1711436585125814325),(1401,1711436585461358645),(1402,1720444884026351671),(1403,869299194237984922),(1404,3383607),(1405,36573806351877332951031849),(1406,36573806351875683616464937),(1407,1720444882751332407),(1408,231452701007907),(1409,1541626551262151142884897198227460),(1410,1062978719374139562),(1411,1612350796187099174),(1412,4612194985665668710460),(1413,14499483139698522718212),(1414,2089281327771039405301756061679620),(1415,132507057873052),(1416,16980287660),(1417,17047388286),(1418,93695551328666912121307177),(1419,98964569808937),(1420,3481957),(1421,207265190395972),(1422,869298094726176922),(1423,3481959),(1424,2941239),(1425,11437274092114985426982),(1426,421967250374600801396880600083942023938052),(1427,8560194582591139291289),(1428,207264519061540),(1429,4611956265194912890916),(1430,13245014472893621649444),(1431,109411956125732189210689610),(1432,1630363545428901930),(1433,14056914439506498437162),(1434,1630371791967707210),(1435,103366240927781),(1436,1630365194897940522),(1437,2711877),(1438,1342104578082299938),(1439,623986162626835490324117397652),(1440,195720318345252),(1441,230905831325756),(1442,1720444884026400823),(1443,3383655),(1444,7342861222606044955649991049494602),(1445,17614096474918247351157474233877225490),(1446,1153060608667033781),(1447,1657393389933281360),(1448,4685981958111276785714),(1449,1387139475112869893),(1450,195719982514212),(1451,207264854605860),(1452,4464621033075992297528),(1453,544996034964029478),(1454,3383679),(1455,2924853),(1456,1751954682080706564),(1457,4464364296557258113044),(1458,1117025214779031651),(1459,77380144655277889508679840),(1460,14093884482799194873915),(1461,8633941019887496151101),(1462,13171470721219056558121),(1463,1148524020402397338),(1464,1400655222199984169),(1465,128651249950725),(1466,3416445),(1467,3121529),(1468,31132865413871204544430121),(1469,208915598417979),(1470,1724940787072729136),(1471,1139515171880214682),(1472,4685896368825286697001),(1473,1720444884227965007),(1474,1603350194404778020),(1475,1144042956669296749),(1476,1720444882952659003),(1477,210015244378174),(1478,563016478237327413),(1479,544992184458739750),(1480,572023680512278584),(1481,4686017981958547005481),(1482,3449209),(1483,2629943),(1484,4685968447310448222249),(1485,1085498367852232860),(1486,3416421),(1487,3416373),(1488,12544740778328037949445),(1489,10805821592),(1490,111225787599529900138831945),(1491,2924841),(1492,1720444883153936439),(1493,210015244525630),(1494,1148521271623344282),(1495,1612358493171146790),(1496,196819494158374),(1497,196819964190790),(1498,1612358493171146822),(1499,14462675234789779685392),(1500,23891599365),(1501,226505972547620),(1502,16980574427),(1503,4611978783193049628692),(1504,3137893),(1505,1720444883556876367),(1506,25502392433),(1507,13135225823437870047300),(1508,190222021910554),(1509,869297544769216676),(1510,959375035143200932),(1511,869297544567750809),(1512,1711436585461358651),(1513,1612349146651181129),(1514,1612349146919657545),(1515,1582186424452580546205703156662278),(1516,851281496790900884),(1517,3449175),(1518,1720444882952658999),(1519,1603340847884443689),(1520,1720444883153985591),(1521,170980635459634),(1522,28186746988),(1523,7859141737248246145174),(1524,3137917),(1525,25703719020),(1526,28455149624),(1527,77380661380308926490812592),(1528,1153060608667246785),(1529,1071985916682657955),(1530,1153058407294771353),(1531,8892402629444485013660),(1532,1153060608600137921),(1533,68726725296196),(1534,208915598417973),(1535,25502392427),(1536,27985420395),(1537,25301065835),(1538,117570471166459236979884036),(1539,11363739320698083385380),(1540,115759333264081156944863273),(1541,96717644530285399425548319),(1542,11437260579666835972118),(1543,1603343596932317252),(1544,195720653922372),(1545,38387453335714659312222246),(1546,208915598762044),(1547,195720251088973),(1548,13208332681418425950249),(1549,93694149362605961423241238),(1550,93694149362606511313272857),(1551,14351940706808008589316),(1552,1603340847549096009),(1553,1612358492768493606),(1554,1612345298024734758),(1555,486442641329258546),(1556,13577312605488510935113),(1557,1459212463790161989),(1558,196271215042620),(1559,210015244632161),(1560,1720444884228071521),(1561,1612358492768493638),(1562,226506643882020),(1563,210563725279268),(1564,70730351788226115544826010),(1565,93696436785893249061896230),(1566,32519827679035183315572839797216433984322496675844),(1567,1720444884228071518),(1568,13577312605488510672937),(1569,923343489412317364),(1570,170980971003954),(1571,936859236566106183),(1572,1603338096756564009),(1573,70730351788226115544473747),(1574,227055728476210),(1575,1860040527677153333),(1576,94903075195733588503314458),(1577,1612349146650828835),(1578,231453775061042),(1579,4611978786491718869014),(1580,3449191),(1581,3137895),(1582,3137847),(1583,38386863053415099488682022),(1584,33249260510079333622497321),(1585,13208364209366475661353),(1586,4686035980413466746902),(1587,195728975347780),(1588,572015983461122086),(1589,1720444884228038750),(1590,3449189),(1591,24764194924),(1592,126038375449184045097173028),(1593,563012083211141200),(1594,139102516650171),(1595,959370086870974611),(1596,1558330689530323026),(1597,11363487116369903132708),(1598,1612350796187099206),(1599,11363464596172608782377),(1600,12416639157),(1601,15532464787827211018276),(1602,68727597400120),(1603,68727597793336),(1604,209465488818270),(1605,572025879535648862),(1606,25703718972),(1607,1153060608600088769),(1608,1616854396015837264),(1609,3137905),(1610,1724940787072729168),(1611,14056689230934203318308),(1612,4611956265194912890921),(1613,68727597834296),(1614,210564865859637),(1615,14094177263506634293307),(1616,1603398575265251426),(1617,27649876076),(1618,1153060609002479789),(1619,208915598368821),(1620,13577312604387119996969),(1621,70730351788226115544768659),(1622,208915598811243),(1623,4685896365526550503446),(1624,15532644931812305838116),(1625,196819964190793),(1626,1720444884026400827),(1627,71335294308875746953150634),(1628,3481969),(1629,209464213651524),(1630,210015244181535),(1631,864791192536604731),(1632,14094177263506634424379),(1633,15532653962653879164969),(1634,4169446090902021226537),(1635,1736904),(1636,563012083210747952),(1637,196819964190758),(1638,119860995194963),(1639,905331286368460871),(1640,1612350796187099209),(1641,1711436585461702716),(1642,10805797016),(1643,104466155388989),(1644,1058450378654703779),(1645,1720444883825385566),(1646,14093884488297558581339),(1647,8560118009301033877541),(1648,1058450378654703791),(1649,34156102471260893316792361),(1650,1720444883153903647),(1651,136352462291090),(1652,208915598319645),(1653,103366442524829),(1654,1071986469458534605),(1655,1139539911093215405),(1656,1153060608599883932),(1657,1396149973036736537),(1658,71939757236704607144108230),(1659,1062978720179642575),(1660,9445818463007429746864),(1661,1071986469458632911),(1662,1153060609002922172),(1663,38387564223372722646269993),(1664,136905372475561),(1665,1062978719374237866),(1666,96717644530288698296016921),(1667,122607761555607),(1668,11437274093764252966950),(1669,14942547288632491999256),(1670,3023205),(1671,122606352302232),(1672,1053942376752324662),(1673,819747501359702073),(1674,959372835851509917),(1675,4169459615445604016169),(1676,23891640325),(1677,8781713157803979694253),(1678,11437260581316170539046),(1679,17047437407),(1680,819754099503210553),(1681,1693453527530406009),(1682,864790095776915513),(1683,563009331411722281),(1684,1139541563380416668),(1685,1148547110146531482),(1686,126458065084500),(1687,14630469717),(1688,210563054059570),(1689,38387010757986372278476850),(1690,8744810636617775857818),(1691,1342104577746755623),(1692,130857723322411),(1693,1071986469458370735),(1694,14228553780),(1695,1582171564033141253508066162376710),(1696,116560715587642),(1697,14228602938),(1698,4605253625684767295239665535438140985753780228),(1699,16913170556),(1700,1878054926186668085),(1701,11990680904179520684036),(1702,76473450484245892672528553),(1703,1603350193397932105),(1704,1724932538856071223),(1705,1703885825068828578298268649308164),(1706,1703910586891928834940339568640004),(1707,869295345141883030),(1708,15121510078609214046209153087049875460),(1709,77380587624847382743548010),(1710,12765570287405265018909),(1711,3137857),(1712,21103076649220553042591711637287256068),(1713,38386973733882840616443929),(1714,13422559317),(1715,14228717664),(1716,1720506457818644542),(1717,15121652085187000624538223610226065412),(1718,13208440772759499759657),(1719,11363487112521276825641),(1720,139641936584745),(1721,1878054926790713394),(1722,869299194237984938),(1723,126038375449184045097173033),(1724,544994384287301682),(1725,3390116208365884777714713142341984926472372248),(1726,1693459025088544889),(1727,15975132599651529965590),(1728,12175256455500821782597),(1729,13355938164155175510058),(1730,14647124667723489001476),(1731,7158066367311622643809),(1732,29621708125840470060711961),(1733,945890769034245210117151350866),(1734,25502392397),(1735,1153060608666984621),(1736,1630363545428926506),(1737,1121528811856863416),(1738,1657386792662081613),(1739,7748821407603778041931642973151314),(1740,1603340845535633449),(1741,231454110531634),(1742,9372022455321329320094),(1743,77379480572492335946268831),(1744,14647174186978827886626),(1745,231453775011890),(1746,8486367034861421453376),(1747,13208364209366475989071),(1748,1603340846676647972),(1749,136902083084342),(1750,17046683733),(1751,136355146301539),(1752,1333096278779002897),(1753,486442641329111076),(1754,9371810780636921716795),(1755,15347943297296510533668),(1756,1616862092798517345),(1757,1116999371088609377),(1758,4169446102448839639090),(1759,16710893622),(1760,1860056471602470967),(1761,11806208974138999431207),(1762,544968544220520489),(1763,3121473),(1764,229256563482677),(1765,1062978719642673354),(1766,16643792903),(1767,210015244476478),(1768,8560118005452407636007),(1769,136903425425462),(1770,1720444883825385534),(1771,8670956117874674589896),(1772,1603350193733214249),(1773,9150620958301275152491),(1774,72542707243241762295095399),(1775,9150512897751291936888),(1776,208915598417949),(1777,869298094323507353),(1778,11363446580124026429460),(1779,38388006895682099480059957),(1780,3984960626420970070057),(1781,828748653367820424),(1782,4686017980309279563817),(1783,93696436758871651297673241),(1784,1062978720179380399),(1785,98966449619093),(1786,130857723322443),(1787,10920724722354997215240),(1788,1387139475112747028),(1789,96717644530288698228908057),(1790,96718751479049958145302553),(1791,139100570427549),(1792,9187325324954648723604),(1793,9187325324954648723613),(1794,1085498917607686291),(1795,3137883),(1796,136901614280841),(1797,112162938249370),(1798,1062978718233223331),(1799,112162871140533),(1800,918837140670292132),(1801,886441843551791801869598670889),(1802,1630365194897940554),(1803,1139515171880214698),(1804,77380144857966264442167465),(1805,6863008519275973943350),(1806,869298094457921684),(1807,8560325192478562525320),(1808,107605761446326966176481300),(1809,6789221562228831101064),(1810,14093884491595489140783),(1811,572011034853228594),(1812,32644797429120389653872681),(1813,14056711752231344865312),(1814,1896075923175522374),(1815,1053968765031374916),(1816,68727060840516),(1817,14462751801482010001480),(1818,195721459228708),(1819,986391685037899923),(1820,1720444884227645487),(1821,93091900089109639636361236),(1822,4665409825786960047547858786992264),(1823,14093884482799194873911),(1824,70124486750212318741995656),(1825,38388006945224995862224951),(1826,206716306726953),(1827,14021128878653820608619),(1828,1720444883153985567),(1829,572025879535271996),(1830,9372067490767511601310),(1831,1616862092597116990),(1832,878300893853974677),(1833,1720571878760570927),(1834,1878052727767580746),(1835,11437233557519181594646),(1836,2089112),(1837,7859218298442515480729),(1838,23958855736),(1839,959370086870974617),(1840,1071986469458370723),(1841,94569476980901),(1842,13245014476742516326422),(1843,13245014476742717653014),(1844,1711436585125765173),(1845,959366237774971033),(1846,1720444883556900943),(1847,37782916625420250870333460),(1848,11363757335096324431908),(1849,11437553315291949621286),(1850,138552693194849),(1851,959351393294139539),(1852,927847088032825408),(1853,1035941175671111782),(1854,70125113957525223174881433),(1855,70125113957525223174865049),(1856,5111543591372443161683787342372917),(1857,8560244123836442230920),(1858,70126183994798782717378696),(1859,1135020367473262716),(1860,9187383865151459606561),(1861,1135029166586626245),(1862,16107839691),(1863,8560118005444689322021),(1864,1035937872303890517),(1865,68727060881476),(1866,126458065518694),(1867,195720318345284),(1868,102265051635863),(1869,1080966173539803194),(1870,138552693850285),(1871,8191340768108593004690),(1872,7084410014100092207255),(1873,819747495520706613),(1874,837761893560393765),(1875,563009333626552370),(1876,563009333626576946),(1877,128656686538946),(1878,837769598329061427),(1879,4612172461068717088823),(1880,4686036004055584088123),(1881,4685959442312766996548),(1882,572025879535640670),(1883,38387453497865138430525490),(1884,70126220762172394527023240),(1885,4686036005156035239995),(1886,9445854489602808078513),(1887,10404224894390134603803),(1888,864788446912536744),(1889,8855247873140889280564),(1890,4686036004055584088119),(1891,1144016572014460980),(1892,873787398823288983),(1893,1873567271356948535),(1894,9187383865151929393300),(1895,8707709976289488437291),(1896,6715425557287482589209),(1897,1121502422168313908),(1898,60755311657202292796670105),(1899,72845197051658138817970329),(1900,8633886944255435137076),(1901,8080592741425252483229),(1902,7637866384454172639403),(1903,119860459299015),(1904,1139547610694770881),(1905,1153060608600137909),(1906,1148547663123792063),(1907,927843789497942074),(1908,14093884489946221781047),(1909,4685981958111276548134),(1910,210563859537958),(1911,4685968447312394436646),(1912,1067454278904684692),(1913,1135012671898730661),(1914,1035927976296128551),(1915,1022569604872375585905716805654),(1916,9372026958915654115383),(1917,1067456477927940244),(1918,9445872488607349317780),(1919,103915929772194),(1920,76170185867533629189955737),(1921,76170185867533629122846873),(1922,4464553463685533098037),(1923,14698586284),(1924,9335137999664885350570),(1925,93091309752765234681323556),(1926,6715371537737561612345),(1927,626463553862685261213461602450),(1928,1153060609002741947),(1929,1148557009375371451),(1930,139101912670395),(1931,112163139592379),(1932,65893504672012992762839186),(1933,1153060609002741941),(1934,846777897163497635),(1935,1139547610694721729),(1936,112163139592373),(1937,139102516650165),(1938,1153060608667197621),(1939,230905830973493),(1940,846777897163399321),(1941,77380439852725414145786025),(1942,76473745636633229967982779),(1943,1067457577909444781),(1944,56826302738952798155849876),(1945,7600954881358488158366),(1946,9408924972110560370878),(1947,1144027566728003710),(1948,1558357077809389650),(1949,77380144857966262831538351),(1950,869298094726373530),(1951,1071986469458632899),(1952,58337459986447837458366600),(1953,1148531167764930743),(1954,14020088508102268641333),(1955,1541606744221375002852857072451588),(1956,14056698240332883968026),(1957,37782916638932699019886618),(1958,1148557009375371445),(1959,6936804533563641110676),(1960,9335011869184880877721),(1961,108314848895157),(1962,13208350698567593484329),(1963,508965587268436018),(1964,12215083159),(1965,102815747006615),(1966,72846562340426815028764842),(1967,8892402629446632571036),(1968,130857655967946),(1969,3456755715068729765043245875887660757487321092),(1970,614090803668666511792611557428),(1971,10201333845),(1972,1736856),(1973,9150638965001592275000),(1974,76775645036643200524779588),(1975,76776087785534663959494724),(1976,16107044949),(1977,64080005230591513344573586),(1978,210563725279300),(1979,76775645036588225882783806),(1980,544994935720812585),(1981,74962256307203669542961260),(1982,136347965653087),(1983,16107864176),(1984,1607854893543809121),(1985,76776087785534663959527492),(1986,1080990367828803655),(1987,76775645036653097337471014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474032,get4 s2474032 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474032 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aac55a8db919a1 0x2a9a7c4cacb157a 0x291a7c5cac50bea 0x285455b8a2f0406) (w 0x2a8a101c9d91336 0x80c0228f8d8bea 0x2b2c2fa8aaa9f1f 0x3e3e7c58f8f1f23)) (q (w 0x5aa7c9c1e31ddd 0x2914516816b85a6 0x265c4ea8ab51426 0x2ae47c28eb29f2b) (w 0x3ace4c28ac51562 0x2adc5e38d0d1749 0x2e965568a83157e 0x1fea686c36d05fd))) (q (q (w 0x26147598ba51eea 0x3e245614ba59206 0xdb478e4eb39502 0x2e965d28eb29e3b) (w 0x1d1a7bac1e318d1 0x1cb218fc1b7063e 0x250a7c2c2cd0f3e 0x376c55d4f89820e)) (q (w 0x3e5e594874a9bb7 0x2b1c6ea8bc10fd9 0x22925e0cabb1566 0xd9c3b04f998d0a) (w 0x116422b872c9f37 0x2aec4ca8ac688af 0x3e7e08589429f3b 0x2a0c7d0c5a51559)))) (q (q (q (w 0x289c0e28a0c9f47 0x240c7d2c6270fda 0x228a7d4cc6d1f4f 0x78c07083371dee) (w 0x291c4fc84b10fda 0x285455f8acb156e 0x15b45264ef79506 0x3eb61a882fe9f57)) (q (w 0x3bd45044faf9e42 0x3ec62b68a8c9deb 0x28a4553891f13e5 0x18e248fca5714d6) (w 0x1d0c0fe4fb38c36 0x304455e4fb5836e 0x3e9e5ce8fa69f6f 0x2b0a7dcc9850c45))) (q (q (w 0x3ee67dc8fb79f6e 0x309655b8c251505 0x16ac53f85a51551 0x3ef60308a5a9f77) (w 0x295a7dfc14b0265 0x29745298fc1808a 0x3f167de8fc380c2 0x296c4ff8f9914a9)) (q (w 0x10d40084fc780ae 0x1d2c5644fc9886e 0x2c645ae88ed0eea 0x2f045644fcb9146) (w 0x1adc1d68cc89783 0x2afc5388ac5055e 0x28545658ab714ba 0xa7c14b86749f9b))))) (q (q (q (q (w 0x3e2c35f8f8c9f9f 0x29627e8c7750ee6 0x29c27e9c0611a46 0x2e627eaca151c8a) (w 0x2a345448a050d72 0x3f5e5458a3714c2 0x78c4518b47160d 0x2afc5628a47178e)) (q (w 0x3f6650a8acb156e 0x1d2a7edcc5b1ad9 0x19fc5614fdd8676 0x3ee27efc985157a) (w 0x1dd47dcc90918da 0x3f862f589031fb2 0x3f8e21884330021 0x27e27f2cd5f0a65))) (q (q (w 0x26827f3caad0b76 0x16845454fe9865e 0x3fb62d08a909fd7 0x3fbe268851f0959) (w 0x28b453789051425 0x2f1c5654ff194b6 0x3fce0228ac0978f 0x2b0a7fac5b513c5)) (q (w 0x338a7fbcabd181e 0x3fee16d8ff98ada 0x3efa7fec73f0875 0x16845644fbf815e) (w 0x2aec6078ac09fff 0x1dd44848c6d0b42 0x3ffe4818c0f9ffe 0x3e0a800c7990e59)))) (q (q (q (w 0x29327c1cabd0c2a 0xd44488500380c2 0x29547ab8a56a00b 0x303c03087330e6a) (w 0x193c7ff4c0f87ea 0x303e1fa8f6d181e 0x24245ca874b1f39 0x3d5e7e58bc70eea)) (q (w 0x29b256ccad115b1 0x2b6656c8a430652 0x6a7b6c1e3160d 0x75413a4f9d801e) (w 0x3ffe08789429f97 0x401e268851f0139 0x295a804c36b0601 0x268652a8a591342))) (q (q (w 0x2af4805c6c91569 0x3f967f28b88a01b 0x28ba807c6491f75 0x1de2808ca47065e) (w 0x27dc3648cf318ba 0x2af45228a2d156a 0x3b6676c8a24a027 0x2b1c5608f451455)) (q (w 0x26827a2ca591576 0x2686193835100c2 0x294452b85f50fe1 0x3ee47e8501594aa) (w 0x28627dcc9031242 0x12847dd4ea59d4a 0x1d344dd8ba4a02f 0x1284251806b0e7a)))))) (q (q (q (q (q (w 0x18244b885530a8a 0x299a80cc5eb091e 0x43a80dca691baa 0x314280ec1070632) (w 0x16bc4f14c5185aa 0x407e2cf8a828b5f 0x296451582d50719 0x408e7908304a043)) (q (w 0x409652986bf14ad 0x284280fd01f1525 0x2c5e52c8ac9162e 0x384e5298e1313fd) (w 0x287c4fd8ffb1449 0x28a450c8a17144e 0x27fc6718a569ff7 0x29547d58a3114a6))) (q (q (w 0x3eae7fd89b700ae 0x2adc52382d51ff1 0x2a4c5628a15145e 0x284a7fcca5d157e) (w 0x2af45228ab51ada 0x409e7908c769ff7 0x40a656490110e95 0x2aca815c29f0ce5)) (q (w 0x3fce5648ac71fe6 0x1bea816c00f128d 0x1d2a817c6510c9a 0x383c1825031866a) (w 0x40d631f86faa067 0x40de0a7817b0265 0x2e745ba87591fed 0x5540838f689fef)))) (q (q (q (w 0x3d0c2f480f502b2 0x40dc2e881830c0a 0x240c5fd4f43802e 0x3faa81ccfdf17f7) (w 0x3044552503b8d0a 0x40f681b85d09823 0xfbc016903f802e 0x22c0c18608a083)) (q (w 0x193481c8f82a087 0x123c7a18acf0ca2 0x12b426a802d07de 0xb248004f438a4a) (w 0x35c190810c9f07 0x1dac1a8830108b6 0x154c1f28f83181e 0x410c009843f0886))) (q (q (w 0x17ac2ed8519002e 0x3932190c7850306 0xc84607c6090116 0x3d0c2e881830f0a) (w 0x12b400b84d5206e 0x123c1f78fef005a 0x38c456043218a4a 0x41c72c4e4d958e)) (q (w 0x67c2e881330162 0x22c04384270fd6 0xc8426a85890bae 0x67c80e89429e87) (w 0x3fbe21b84251f07 0x2240bd87eb0ba1 0x1fac007903ca003 0x3fbc21c5039a002))))) (q (q (q (q (w 0x1e4c37389baa087 0x3fde7ef8ff6a08b 0x1d64823c5a71555 0x39343118b1911fa) (w 0x1d0448150499fbe 0x410c82290492097 0x13447a190390e76 0x149424784a709aa)) (q (w 0x3c1c2ea85890bae 0x40f27a1c3212002 0x3d0e7a180170912 0x4c816c0112059) (w 0x3d0a821c9b32073 0x22c2214f438f0a 0x1cb43a28fb8a08b 0xa7c1fa84210f3e))) (q (q (w 0x388c4a1504d8522 0x41244dd845708b6 0x41467cd8942a09f 0x405403090539e42) (w 0x413c48186490c9e 0x21c490904d0876 0x17d4809504d853e 0x42c7e18aab1596)) (q (w 0x17440998e991226 0x195c326873f0ea2 0x129c26a904d0ca2 0x17542c483f5091e) (w 0x14942eb8f431e0e 0x22c80387eb010e 0x1e6c4dd4fc38642 0x41365fd8eb2a027)))) (q (q (q (w 0x40fc7e1504f9fbe 0x3e227e1c08b0fd6 0x415e0bf905582ea 0x3c8470e5059887e) (w 0x40042214e1d8a4a 0x41644978e1d20b7 0x19544818bc11f8e 0x3f0c2c483f50c92)) (q (w 0x3d0c24785d51242 0x38761908fbb09aa 0xc0282cd001087d 0x4164790905b1342) (w 0x3ee480a864f00c2 0x123c4908fbb1c3a 0x3d0c2ea858907ea 0x26867e185250642))) (q (q (w 0x18452a8e2f14b5 0xec481f84a69c3b 0x3c841804e2f8a4a 0x38747fe83691f87) (w 0x268471786570c9a 0x17542c48525091e 0x3cea4d0cf430642 0x10fc3cf8e1d853e)) (q (w 0x2d743ba8bc69e77 0x1d6447d88f518da 0x40727fecfdf1ede 0x110c26a89bb08b6) (w 0x154c4a18fbb087e 0x3ff4304808b0a8a 0x3c1c2c483f5091e 0x17ac7a183210baa))))))) (q (q (q (q (q (q (w 0x60c60789a10306 0x110a190cf431342 0x40746c349a19f9e 0x67c00789c31bbe) (w 0x303e21b84351f92 0x2ad45638afb1425 0x415257dca5b148a 0x3f3c6c3c4391d42)) (q (w 0x26ea7a1c73b181e 0x33d47a190158f26 0x12ac2eb85891e0e 0x14944ae86db15be) (w 0xc8471784d109aa 0x39ec749801a9e87 0x1454749ce87001e 0x3f24749503f99ea))) (q (q (w 0x3fbc326903f0de2 0x20221bc437086a 0x10e47508fc98166 0x14547728fcf0b9e) (w 0xecc1d68a1a9d43 0x3a8414f8d869fdf 0x212c1c54d879e0e 0x1cec6c3484b994e)) (q (w 0x3c1c2ea85d7086e 0x361e0078ce6886f 0x361a750ccf50a2a 0x415675086f10022) (w 0x40fc37880111d25 0x10a421390550c9a 0x25742478f43086e 0x162426884d50a4a)))) (q (q (q (w 0x41042508f070baa 0x3f2221bc3211c5e 0x182749c17f02f6 0x115c77384550602) (w 0x3a4c79d84211376 0x296222accf50a2a 0x18452889e30b76 0x407411e831f039e)) (q (w 0xc7e79d81751d26 0x3b9c008900500c1 0x1b7c36e831f0846 0x192432a874708aa) (w 0xc7e78385d50ca2 0x115675084211f05 0x115e11e8d030021 0x17441ac8e991f3d))) (q (q (w 0x3c67b85010cb6 0xa7c21f845719ce 0x40d428a445588aa 0x340e04480871d26) (w 0x1156681873f08a9 0x340e55986131c99 0x3f22749d0571341 0x5fc0bd902f0a2a)) (q (w 0x3a4c4d08089010e 0x128421b831f08aa 0x41042eb85891e0e 0x257471784d509a2) (w 0x4a18fc3210a4a 0x10de01680190a96 0x18144dd8c0f0871 0x11560c1877f0f0e))))) (q (q (q (q (w 0x25c405980eb1285 0x115c32884550886 0x1e1c03d44558306 0x409c10c8fc48a97) (w 0x2641308319063a 0x33dc2a986770166 0x1824221843f12e2 0x135426884550a96)) (q (w 0x175c2e68525094e 0x3c1c22b85d50b12 0x172c8158183086e 0x4a18cc321063e) (w 0xc6456f84378aa6 0xc7c0c185cb2056 0xd5418143198642 0xc8616d8ce2863f))) (q (q (w 0xc1221fc0892089 0x35a221c15902b6 0x115618282ff06aa 0x2ab454985b513f1) (w 0x1dfe0308a5c8a97 0x1e1e00b85032079 0x268652c8ca71455 0x1bea425cfef1095)) (q (w 0x303e2e586730aa6 0x1bea717c3990ba1 0x140437d4e93810a 0x8fc33a86791d43) (w 0x3e9c4734f3b9f9e 0x19541bd8ffe9e87 0x3e9e3a0865a9f3f 0x41227e4cb1b0e95)))) (q (q (q (w 0x36ec4e150059206 0x19d43788d869b77 0x193c802823f08ae 0x10bc2188f9f1f4e) (w 0x33d280ec433083e 0x407267ac6050de2 0x3d64083501da066 0x3e7c18083a10702)) (q (w 0x85c7ff4f9f8caa 0x9bc1318f9f1f4e 0x123c25384d5203a 0x3c1c2ea85890a4a) (w 0x175c219819f085e 0x85e0168319083e 0xc643a3842d1f05 0x85c01685890bae))) (q (q (w 0x1494253864909aa 0x2f047a18d229f07 0x8fc22b8fca9e87 0x41441c18f951e86) (w 0x107420c83cd0592 0x129c3248f830836 0xc6429283f5091e 0xb42ea82171e0e)) (q (w 0x22c8038e1c9e87 0x3e7e3a2865a9f07 0x4bc09880830881 0x40cc13181cf0742) (w 0x17d47b54fcb9c1e 0x3ff47bb8ad91ed7 0x3d964908fdf1eca 0x3d9411f863f0ce9)))))) (q (q (q (q (q (w 0x3f2c1fa848f0cb6 0x85c2ea8f431f3e 0xc6401685891e0e 0x60c8004f658a4a) (w 0x3f2e6908f6a9f3f 0x41247bb90511b5e 0x3dde7ef8ffd1242 0x3ddc67b84571b0d)) (q (w 0x17541fa848f0cb6 0xf3420e841b1e86 0x3d9420c802d1e0e 0x129a67bc2170632) (w 0x3cec7dc4d878caa 0xfd424784a70c9e 0x33dc6c38f070632 0xb410b85d50a4a))) (q (q (w 0x1c642aa8012842f 0x1c8639082751c3a 0x85a67bc23f0cf1 0x393210bcacf202e) (w 0x10da70ecabb0c2a 0x2b7c1cc85d10306 0x10de24486791f9e 0x1c824e3c42b138d)) (q (w 0xe641ca82750e46 0x194425343958ba2 0x1c865fd8f948733 0x241c7e88bfb1595) (w 0x240c7ef83f51fee 0x383c3a883008e47 0x3d0e4818cba9c9b 0x3934391842f0e41)))) (q (q (q (w 0x175432b864d1fbe 0x123c25584a70b12 0x85c1cc83190706 0x13a444a47218a4a) (w 0x41c34786130c46 0x3a1c73c84470036 0x39ec00789c313a6 0x10cc67a819f08ae)) (q (w 0x3cec1fa8431083e 0x135426886570c9a 0x175c2c485d51e0e 0x123c4ae84ab094e) (w 0x149410b83990632 0x271c7f0401b8e42 0x1ac094815b0ba2 0x1daa22bc3f50a32))) (q (q (w 0x3fea274c3d90e9a 0x240c5fd8ff7115e 0x1cfc2748fd91fbe 0x193400c873b08ae) (w 0x123c25686510cae 0x10dc24482170a4a 0x3e0a22bc3190036 0x40641ca44e98e9a)) (q (w 0x17542eb8019002e 0x121c39d84e90882 0x1cfc21b8f9f0912 0x3c1c18c82170036) (w 0xda4180439588ae 0xf341ca81d5090f 0x194c39d84e90882 0x162421b8f9f0032))))) (q (q (q (q (w 0x6c22b873f1e0e 0x41321cac319042e 0xe547ef873b0e7a 0x123c22b85d50942) (w 0xc6400d8437042e 0x2ac43648ab88037 0x1afc35c8aae842f 0x2ffc5b54217842e)) (q (w 0x149425343198eba 0x6e4786874a872b 0x2e543f686271576 0x10de18c88fb18da) (w 0xfdc57d44579206 0x284c5228a6f0672 0x115a274ca5b158e 0x13a42478acf0b12))) (q (q (w 0x335423744578e82 0x4ca390cf211f36 0x41c1bf4723801e 0x1c84391817108e2) (w 0x175c2c485d11eb2 0x1ba437387190fd6 0x13547458789094a 0x410a1bfc7930caa)) (q (w 0x1cb2390c6050c0e 0xdfc39086e90586 0x195400d84570f26 0xdfe1ca84d10e86) (w 0xdfc22bc5d50059 0x1c860e28a2c86ff 0x2964521840b1781 0x29541fd8a68938f)))) (q (q (q (w 0x29b41fd8bc095f7 0xfec5374b6b94b2 0x3c0c4a14bc194b6 0x24845b58fc7125e) (w 0x129432a837f091e 0xe5432489031d16 0x123c2c4843697f7 0x19545fd84e91206)) (q (w 0x10de74583950c92 0x24bc0308fc714b1 0x28fc688898897f7 0x26564ca8a549c9b) (w 0x2af452286c915e9 0xc02786ca5b156a 0x2fec79083510b12 0xe5474584a51242))) (q (q (w 0x2f1c5728bfe9ecb 0x42a5e3cabf1596 0x360878913001a 0x2f1c5fd894306ce) (w 0x123c7458f650b12 0x1954481839509aa 0xdfc21b83950c92 0x39342058994886f)) (q (w 0x296c2058a44932b 0x3c344ca87749c9b 0x239c4728b9d16ba 0x2b4456c8a169ecb) (w 0x1b243f68ab495a3 0x344c3a54f7795f6 0x2b22689c9c71eca 0x3dda689cd131fce)))))))) (q (q (q (q (q (q (q (w 0x2d743b88ed906a2 0x1d2c47388e5173a 0xc0a7bbc3271eae 0x3c419281b10b12) (w 0x24845fd891312e2 0x240c7e38f7681e3 0x2dac1a8806092e3 0x2fea4b8c97114b2)) (q (w 0x24844b880f11e06 0x17ac247802d094a 0xc9c59f40f19206 0x3f4c3a5897181a2) (w 0x12945e389c71eca 0x19540788d13005a 0x6c2478fbb0c92 0x3c621b85eb06fe))) (q (q (w 0x39344738b9d1329 0x18ea1bfcf570e96 0x115c07844378b32 0x2a9457d8baa81e3) (w 0x271e2fa8c68932b 0x2024dbc9b71d59 0x3fbc6e24b3f8a2a 0x111c7738ddf00fe)) (q (w 0x3a44a14b6b801e 0xc145b580810166 0x173c11c826304ca 0x16243c4896d0cea) (w 0xb478385151b0e 0x134467a801b0db6 0x3c4292895d094e 0x361c3a184e900f6)))) (q (q (q (w 0x14943a086db005a 0x129c268901501e2 0x1b6c292802d1e0e 0x2e4c73c496d81e2) (w 0x3cdc2238ee71bbe 0x1d2a5b5c6df1c0a 0x294c6928bfb96ae 0x33d60308a591d4a)) (q (w 0x344e5388c2f14c9 0x1aa6e2cd251721 0x496092812d167e 0x183259fc94b0e59) (w 0x2dac1d6834b07f6 0x223c44688c911aa 0x4446188d911ba 0x2cfc36f8e050dba))) (q (q (w 0x1e7c59f460d8f3e 0x230e11e8678911b 0x4b42e881810165 0x7f246ec8c30102) (w 0x73c0db83030636 0x3bc07483808637 0xc6c04080b31222 0x23742e7867119ea)) (q (w 0x19243068087111a 0x3c1c2538d8709a2 0x123c292802d0b12 0x19d2077c96d01e2) (w 0xecc1c740f18486 0x294c1a28bfa8487 0x29644ff8ea51432 0x361c324905300c2))))) (q (q (q (q (w 0x3bc292802d094e 0x28c2077c48f12da 0x34a2306ca490802 0x3ba446c3eb04ca) (w 0x23767d380ef88ae 0xdfe1bf8f6b1f15 0x1faa4b6c2650609 0x73c4b64b3f8a9a)) (q (w 0x1d141bf46418c82 0x2f1c6738913064e 0xdfe32d86411c3a 0x295452b86151c61) (w 0x3c1c1bf80611f7a 0x123c46e802d0b12 0x193c802437f81de 0x2a22320c525094e))) (q (q (w 0x288a46eca8d008a 0x11453549139cd2 0xbfa5b5ca6714de 0x19041bf4bfb83a2) (w 0x39a21bfc0ef091e 0xd1472e464195ca 0x3a9450c8e9b0c56 0x3ef40308b1713fe)) (q (w 0x19d4132808c99eb 0x1d0432d8cf50c7e 0x196c01685891e0e 0x2361bf80ef091e) (w 0x289231fc64f0729 0x16e5298ab100b6 0x33d637982390ce9 0x381652b8ca71451)))) (q (q (q (w 0x744181836b1285 0x1a3c74b8a529d5b 0x2e745ba8e05194e 0x2b640cc88ba9e07) (w 0x3c0c473874b064e 0x411c6818943125e 0x1d0c67a90551d5a 0x123c2c48f071a06)) (q (w 0x196474584d1099e 0x3bc1bf808d0c7e 0x42c1b8819e899f 0x16ec4fb4f57820e) (w 0x169c51d4f659556 0x274c10c81f31ed7 0x1744235850104de 0x2dac74c8173058a))) (q (q (w 0xcbc1a0810b1176 0x3c0c473874b064e 0x1e744908943125e 0x3c1c7568ff3208e) (w 0x6c24785d70b12 0x133c32c8e8b09aa 0x3bc1bf808d0c7e 0x1e760f681b6899f)) (q (w 0x1e061bf8781099d 0x20a756c011128d 0x3cda3cec2390f3a 0x3a1c73d80111bba) (w 0x72c10c4ddd801e 0x294c4c08a3c9e07 0x29044c08a569eef 0x26027c1cf770d7e)))))) (q (q (q (q (q (w 0x33ec3044fa7920e 0x18fc267878112f2 0x33ee077837f011a 0x1e0467d8087181d) (w 0x3bc046863f099e 0xd1c4f0408d86fe 0xa6433c40ef865e 0x237454843478ce6)) (q (w 0x2b6056803a86ff 0x232267c97b0e95 0xb6c431408d88ae 0x1e0616d8a428c7f) (w 0x1fac59f86050f11 0x11bc1b88cd491bb 0x12c460c497b88d6 0x5360a687cc99f7))) (q (q (w 0x1aa3e6cb531245 0xa0c1184b5399ea 0x29da118c38f071a 0xbfa141caa317a6) (w 0x3694535435386a6 0x36962808dca871f 0x29426e5c2bb04e9 0x344e6898cb5185e)) (q (w 0x2a4a7dccf830ee1 0x3df45644fc78ada 0x3f862008a489fa7 0x3f9e52983fb14cd) (w 0x29727fecb1f1849 0x2c401d4db59b6a 0x295402b8a269fff 0x295c02b8a28a003)))) (q (q (q (w 0x3c841b282fea02b 0x2bec3648fe6a033 0x14cc4f84afb8eea 0x2af45528a69141a) (w 0x3ff43ee453394aa 0x3f1c16d81e30c36 0x2afc55b8a15148e 0x316c7864ffd94ba)) (q (w 0xe3c3b84f0d9ff6 0x2ff45244ffb9712 0x40763ae8fef1432 0x1f42591c1e31645) (w 0x35a3e8c74b0696 0x40ae18282ff06de 0x40be53383f71479 0x40d652585ad13c5))) (q (q (w 0x282c53389051449 0x40fe2d489f6a07b 0x1cec04650419556 0x27ec6318a16a08b) (w 0x414e62e8316a09b 0x14ca82ac7510605 0x243c63687bf0fda 0xc02299cf0d1212)) (q (w 0x3c363a8905504de 0x291482bc6bf1731 0x2ad45618a1314de 0x416e7868f06a0b3) (w 0x3f14046802d0b12 0x41160468657208a 0x20c04280811bb9 0x41168228394a0bb))))) (q (q (q (q (w 0x26544c886c91f19 0xe62299c5331a26 0x22c4ba49958a4a 0x2344ca904492eb) (w 0x292435c8d16932b 0x400480a89ff1432 0x1cf44ca501580c2 0x1bea046c457011a)) (q (w 0x3d7a4cac673068e 0xd2c5c850458db6 0x41862d08a88a0bf 0x2aec5348e451419) (w 0x29bc364905ea0c7 0x417e5638a13156a 0x23523f6cc2d0fd9 0x29a246ac8df0b3a))) (q (q (w 0xf2c7cd4c2d8d0a 0x383c4289032a0cb 0x14942c48f0720cf 0x41a6046801b005a) (w 0x19aa835c2470745 0x100451e506d8fb2 0x3be4520506f94ce 0x28b47bc8abc9df3)) (q (w 0x1c845094f799426 0x1a045998cd28e43 0x291c1698ce29667 0x3222669cac5142a) (w 0x8ec0db4c89842e 0x30fc35c8b7c99c7 0x28fc0e285b296fb 0x41c655d8a27141a)))) (q (q (q (w 0x41ce51f840114d1 0x41d655d87ed158d 0x1dc283bcaf91cad 0x1c843135079842e) (w 0x239c5ce89031f4a 0x2b2a7d2d0751afa 0xa8283dcabf0fda 0x7145ab507d83da)) (q (w 0x225c448888f1afa 0x36e45e94b579192 0x29ec5528ab9042e 0x2df283fcaaf157e) (w 0xafc83e50818cfe 0x29a45ee8a3ea0fb 0x15142a9872ca107 0x154e11b839a8a8b))) (q (q (w 0x2b5c19a83391401 0x402e3f6900a95af 0x1b2455a83bd14cd 0x100453650859db2) (w 0x8dc6e550879486 0x42262d88aa89b97 0x422e50f81c51409 0x29c257dcafb0ee1)) (q (w 0x2974565907b075a 0x1dc43649082a0f7 0x167c2d189e6a11b 0x1b247278bd4a11f) (w 0x2af45408ab51782 0x420c842900a97ab 0x3e547d489090ee2 0x402e3f68a549c9f))))))) (q (q (q (q (q (q (w 0x2f547d4890915f5 0x372c0354afba0f6 0x423c5454bd59e2e 0x3f7c48186229b97) (w 0x123c83c890918da 0x1cfc247873d1fb2 0x420e32b8cc69fb3 0x382a842c23b0745)) (q (w 0x6c04685250b9a 0x40d2847cacf202e 0x2c8c52f503580c2 0x292c5018a79146a) (w 0x41c82a9034a123 0x98c304818102ee 0xe645828da5047e 0x3c1c2c48653009a))) (q (q (w 0x423c2928651095a 0x3ef41d2900aa06b 0x75403082c904ea 0x382c1278f0d15f6) (w 0x6c2478975206a 0x194c32385cd0bd6 0x3c1c2c483990032 0x149432884ad0baa)) (q (w 0x756847873b211e 0x232127c8eb0119 0x172c56f8677047e 0x173400d824e95f7) (w 0x25e457d8ba4849f 0x12840ea85eb091e 0x11a2127cf07049e 0x93a4bcc46f0ea6)))) (q (q (q (w 0x3f62127d08f0e7a 0x12b432b864d181e 0x17ac2928975049e 0x2fc2127c1d5211e) (w 0x40543bf4afb8f2e 0x2e943a68008974b 0x303c4758afb17e3 0x25d425686570c9a)) (q (w 0x6c12785190baa 0x75484785cd0a4a 0x93e5ff8a6883ab 0x2a2c5308d17143d) (w 0x1cec0ea464d940a 0x3c5c1cf41d5a11e 0x3db45908b229e1b 0x2afc5388a4714ba))) (q (q (w 0x19e27eccab7142a 0x1944256500b84ca 0x40d62e788eaa02b 0x339a82acf070cf2) (w 0xe741cd81310476 0x149400d808d1e2e 0x4152673d0171e0e 0x3e9282acf07047e)) (q (w 0x2d5c11d839b074a 0x361c82a88eb0262 0x6c247808d20d2 0x339c2ea8f070a4a) (w 0x41548024b57a02e 0x2d5c32c84a1011a 0x2d5e2ea801b091e 0x1dfc80e8be91a25))))) (q (q (q (q (w 0x5c44bc83051f7a 0x1c6413282630026 0xd1c67b86b50dba 0x162400d8adf160a) (w 0x194c1cc85d51e0e 0xec40ea85d10a4a 0x33524bccb570ca2 0x3c5c237846b06ea)) (q (w 0x2a9256fc79b0592 0x393c47d85f517fe 0x419c77b8f951f52 0x3d6456f819f020e) (w 0x1341c1873f025e 0x41ec39f853295bf 0x401c37e81072026 0x4cc044808702e2))) (q (q (w 0x17444bc8adf1d32 0x16242eb801b091e 0x1341d885d51e0e 0xe6400b86510ca6) (w 0xe665ab81d50a4a 0xe6c0fc826b0541 0x41e411d8ddd1f1e 0x4bc483905d0aaa)) (q (w 0x128432b81310b9e 0x23ac5e38ff709a2 0x41542f28903209e 0x6c247838320ce) (w 0xe642ea8f070b12 0x2d5c0ea852512ba 0x2244ca904e89a3 0x122425085d10266)))) (q (q (q (w 0x123c268808d002e 0x7541cc85d50bae 0x13460e883028733 0xe665ab873b0731) (w 0x14ce5138bfd14d1 0x179650281e3146d 0x2576543855d14e5 0x28aa4bcccbf1b69)) (q (w 0x3a2a56fca6d077a 0x339e1cc8b5783aa 0x2acc5088c491455 0x361e1cc8ace9893) (w 0x3d643a9810d1ed1 0x4bc39f876b033e 0x176c28c84d507b2 0x339c57d83ef0ba2))) (q (q (w 0xe6429284ad1b0e 0x26545f84e4f83aa 0x5c72781330112 0x40541f785d10bb6) (w 0x149425684ab0cae 0x361c57d81d50732 0xe666c3873b19ce 0xe625f8cc0917c1)) (q (w 0x1ee47b74c09a01e 0x3dec6918fcb11ce 0x3f7c70e8fbb0c9e 0x30243a28cf7178e) (w 0x3c1c2c49067091e 0x2d5c1cc85250036 0x6c5ab8f07206a 0x23480b8e8a8037)))))) (q (q (q (q (q (w 0x6e5de81d50036 0x236009812f0ba1 0x1cf41cc87410035 0xce457e401b8732) (w 0x236c44888c9111e 0x9bc1f941d5912e 0x22467938abc911f 0x22446ea8f271569)) (q (w 0x224680d87731db2 0x206a44bc9bb00d5 0x2d7444848db8f5e 0x22466be88e5172a) (w 0x3a7222ac44308a9 0x13f400949bb80d2 0x2d5e1378f0695fb 0x2f1e3eb88210569))) (q (q (w 0x19ca604c8eb1e0d 0x3382673c5010dba 0x1b7c69d4ce19f9e 0x361e0078dde9a77) (w 0x17a2577caef0109 0x1744783815b0a36 0x377e09888eb073a 0x393e55e8c7d1585)) (q (w 0x1bea74ecbeb0ee5 0x6dc2808675053a 0x265277bce0d048e 0x140c24686730aa2) (w 0xb4c5908c3a9edf 0x2b227c7c1e31ada 0xf347974fa5a10e 0x3be435f906e9e5f)))) (q (q (q (w 0x3cf27d4c7750ee2 0x14240354fcb9e2e 0xecc16a838a9f9f 0x1dcc11289ca9fef) (w 0x272e42489090716 0x401650f832f146d 0x30ca803c14f0ba1 0x14c429d88d118b2)) (q (w 0x403e30e86368a63 0x2b3c809cadb1285 0x3ae075803aa02b 0x290280bc8bf1215) (w 0x277280dca5715ea 0x35f21a6c34b069a 0x239c5ba85331806 0x13c459845339afa))) (q (q (w 0x206443a84771a6e 0x300e5db86270d0e 0x100c37b88a50a76 0x308c61987210706) (w 0x284c82f900d145a 0x2ad455e8bc114de 0x1f6458f853313aa 0x35f447388ed173a)) (q (w 0x14ce48185bf1122 0xe6a448c1c51c69 0x3e6451250358832 0x35c45eb4f999416) (w 0x413e6ea853b02de 0x241c61985910ee1 0x3e643648c01115e 0x16ec00f4f999206))))) (q (q (q (q (w 0x20a43e382b5041a 0x127215ac7d30f9e 0x1dcc5db847710ce 0x23b458f8b910c6e) (w 0x11de3a588e516ba 0x2a9282ac86d0939 0x3e667cc905f8b4e 0x2c7c5ae904f1865)) (q (w 0x23b447281e103c6 0xd143a58b9116b6 0x2af4509900d145a 0x3e644cb89d5156a) (w 0x300a299c533088a 0x1a546b888a5038a 0x300e37b82870a76 0x202c05f8df903d1))) (q (q (w 0x1e42008c170f96 0x268c5008a050fae 0x14ec01a86f71806 0x34da405c28702de) (w 0x13c4334866d0d12 0x218c172c2e5000a 0x305c40c88750ae2 0x2edc6b684e507f6)) (q (w 0x269c4fd8a1b143e 0x240c2df8bb91016 0x1f645cf8b9d1a4a 0x14ec01a881311ce) (w 0xa1c3648dc51866 0x308c4728b5d1baa 0x17546be88ed163e 0xa1e299851d0a66)))) (q (q (q (w 0x14cc14385d520c1 0x379460282f8850f 0x230446287d3017e 0x14622b8c3450d36) (w 0x2a2c24a857104a2 0x2e7c31385d50a26 0xd143a588e7173a 0x289c50688a5038a)) (q (w 0xa1c4e4898b128a 0x240c37f85330eae 0x3c842938398850f 0x21d440c82e48a67) (w 0xe1460a8bc085cb 0x11fc59845718706 0xe1e1718387161a 0x26ac4ea83511c8d))) (q (q (w 0x1741178d9088ff 0x218c2b882e585ca 0x2dd45db88190b2e 0x27522b8c53b0fb2) (w 0x15c62df85711802 0x10542cb838710c5 0x78401a807910a6 0x5bc29d87d903c6)) (q (w 0x15c4222847f070f 0x78c0f08b9105ce 0x2dd43648b5b03ba 0x30cc4738b9d1772) (w 0x2d746ea88ed163e 0x218a23fc74b11ca 0x206465a859705ca 0x7843648bb7070e))))))))) (q (q (q (q (q (q (q (q (w 0x14ec3ec81dd03c6 0x16ec68541dd9baa 0xbfc42783551382 0x32d40dc83a50792) (w 0x26ac4d88db108a6 0x14404880550126 0x1d5c28e81dd00a6 0x1efc5dc8c3308fe)) (q (w 0x2e744098b1f16ba 0x23b447288ef03c6 0x1d2c5ad8b9111ce 0x77636482e70b7e) (w 0xb965ce8b751c8d 0x3e421c3c5911865 0xe1a1e4cb7517fe 0x3fb21c3c3c9115e))) (q (q (w 0x189c4fb848f15b6 0x24241028c6d1c6a 0xd3c364877118d2 0x29921c3c903070e) (w 0x2b6c53043c98bea 0x31b4313848f0b42 0x1dc46348909040a 0xe1c28e89e50792)) (q (w 0x240c0ee834b069e 0x17d450441dd8d92 0x28042ea87d0840b 0x2e5475a8a130a3a) (w 0x77410287711212 0x36020eec2870d92 0x98c22a43878a6e 0x2dfc09885190baa)))) (q (q (q (w 0x41bc7f383d71c2e 0x2b6a22ac51d07ea 0x27bc8308f9b0a66 0x39143a58a67069e) (w 0x2e54722447f91ce 0x14743ba8a671212 0x11fc6008ab508aa 0xa1c0ee8a0b1f1a)) (q (w 0x126c34b862283bb 0x96e12d88e288ab 0xe6223fc2631cc5 0x2a922b8c48f18ce) (w 0x15c456d89f10b76 0x1d822c8c8e7173a 0xd3c4f88adb0a66 0x2834831874b064e))) (q (q (w 0xa1c0ee8feb0b22 0xd1434a41dd9206 0xd431d4287934e 0x2dd46c64533806e) (w 0x1a5611f806a8b23 0x1efc4738b9d04b5 0x1bd4182425b91de 0x33641ce823f03a6)) (q (w 0xfd45e08e0f0736 0x78436a8cca8deb 0x1f466f08b0a83c3 0x202e2fb85f915d2) (w 0xe741cd81290d29 0x225a40cce0f0d2b 0x21fc2b0484f961e 0x23061d58d60912f))))) (q (q (q (q (w 0xeac5e18d610ee9 0x2dd42c88b5d1bb2 0x231647388e5173a 0x18da471c5cf0741) (w 0x144c463452f8a5e 0xbd46b78b550776 0x39144738b9d173e 0x231e30988a50696)) (q (w 0x19da223c00f088d 0x238e783823f11c6 0x3c1c4a2c23f0ce9 0x77456787730d6a) (w 0x2d540e28a22961b 0x37642c884771016 0x1dbc34a8e0f1f22 0x15fc2618b0d07ea))) (q (q (w 0x2dd432f81dd159e 0x14cc4738b9d1772 0x23b458f81e10c26 0xfd434a44778696) (w 0xa1c2288e0f161b 0x77423b80910126 0x23bc3df88ed1026 0x202c52844778696)) (q (w 0x3d945ba859116f6 0x14cc4738b9d1772 0x23b458f81e10c26 0x24404984509017) (w 0x202e56d880a9663 0x1847de8f271431 0x2e5412d8b311016 0x96e1a588ef0f7e)))) (q (q (q (w 0x11dc12d876f1a25 0x279212dc01b159e 0x286c56d84778b76 0x17e45748b0b19d2) (w 0x26c46ec85910bee 0x2b3c12d8a6f14ca 0x2e745dc8b750036 0x784309853311ce)) (q (w 0x238a12dc8ed163e 0x2c343b9480b9e2e 0x238e78b880b0d6a 0xedc585860315d1) (w 0x16ec4f1460394a2 0x2ba458583ab161b 0x16443ae86030bf2 0x267a301cb8b16ea))) (q (q (w 0x3e4430189c10b76 0x2ee456d8f0704a2 0x184c29988e7173a 0x180e4768b1f03c2) (w 0x29446ec8ce91879 0x1847de82871432 0x204c5ba87730c06 0x14cc4738b9d1772)) (q (w 0x180e30988ed163e 0x1052171c2e306c5 0x5bc03c88531182 0x17d44e0416f8a76) (w 0x3e446ec859102de 0x180c3b7863718c6 0x78412d844511c6 0x2dd458f8bb90a66)))))) (q (q (q (q (q (w 0x2b3c47388ed173a 0x5be00d861303ba 0x1c643b983f508d5 0x3c5c40586b50e2e) (w 0x96c80a8ec684b7 0x1d2c19383450792 0x774567816f1c8a 0x4054497416f8036)) (q (w 0x24245ca874b068a 0x5be102801b02de 0x5bc102c6a11e0d 0x174c7c681dd159e) (w 0x8fc66b416f959e 0x16ba12dcf070eba 0x230452443c99726 0x16446ec83c91362))) (q (q (w 0x1dd41fa86f51032 0x2d745dc85331786 0x23945ce8b75163e 0xf2630988e711da) (w 0xf24722847714c9 0x37643e843c995b6 0x10565ba8b9d0b22 0xaa41dc88f10185)) (q (w 0x1a5434d83a500b2 0x2d54463851305b2 0x296c5168721114a 0x1f9443e84151556) (w 0x184c330840515d2 0x1dd41fa8b9f173a 0x20a43e38d7a80b3 0x36343e082b48553)))) (q (q (q (w 0x286c53781c519d2 0xa1c299805914ca 0x2c7c5ae87bf1772 0x1b545ce8b751026) (w 0x23b447288ef0da6 0x35f46928dc511ce 0x15fc26183c900c2 0x2e5479340598c26)) (q (w 0x277456d8d7d13f6 0x284c5048a010b76 0x2314586405980b2 0xee600d9014856b) (w 0x29441e4cf170d29 0xf262e983c8882b 0x3dc3e982a90f9d 0x16446ec82b519d2))) (q (q (w 0x2e745dc881316ea 0x784309853311ce 0x3ef41a288ed163e 0x10541e48ea51432) (w 0x2d74143877507ea 0x130c47688e51026 0x1bfc2e98059088a 0xd14497428780c2)) (q (w 0x6c1dc82870e96 0x197c0ee8acf02de 0x2b6c2dd89dc850f 0x1dd41fa83c88553) (w 0x348c20c8694856b 0x3c5c15a8909172a 0x2824154806113fe 0x5bc00d8059050e))))) (q (q (q (q (w 0x197c0ee8acf0ba6 0x16ec4f740598dfe 0xa1e551801b15b6 0x2d743ba83f504b5) (w 0x1d2c47388e516ea 0x1845128a53068a 0x1645058ab5050e 0x8140b781dd159e)) (q (w 0x2b3c2ea81dd159e 0x1a5c465845480b3 0x15840c5861082df 0x10ac6c341dd95d2) (w 0x1a64465425b885a 0x16456642879bb2 0x1b4c25a86368553 0x6c80982a88793))) (q (q (w 0x31ec4188f268553 0x184220aca6d1486 0x596574856102ca 0x140436e8e2f0ced) (w 0x1156216842b1b0e 0x11de5f98f3f1191 0x361c299c12f1811 0x11dc36e86df0b23)) (q (w 0x3e1222ac4551bbe 0x15942a2867704c2 0x16be3cf85010dba 0x16bc30481830a65) (w 0x105452c845512ea 0x2b1c5368adf1702 0x28ac0e28acf1fa6 0x197c02c82a91422)))) (q (q (q (w 0x1a5420c8a42882b 0x127423d87df05a6 0x33a46c6805f10da 0x31b45ba8c491bb2) (w 0x3c5c15a8909120e 0x184c4e8894d0986 0x174c2bf8ac71566 0x28445158acf1fa6)) (q (w 0x105432f80590552 0xaa602c82a9162e 0x3ad215acc01115d 0x2acc55d84158d92) (w 0x2b1c15484559efa 0x22040ee42a980b2 0xaa65de82a883bb 0x2c2c62c81e115d1))) (q (q (w 0x1d640b7828711f6 0x2a3c55485f70bf2 0x27444c9894d1e0e 0x14ce09d867d0c26) (w 0x5920b1c1630c21 0x227c44081e11786 0x23fc5858c5916ba 0x5bc14388fb11ea)) (q (w 0x130c5478aa90eb2 0x184c4e88993129a 0x2b1c299813b0cfa 0x3c1c32f8ab31422) (w 0xaa437f86a1161e 0x164563845500b2 0x164354851880b3 0x3b6c03540598552))))))) (q (q (q (q (q (q (w 0x59427d867882cb 0x5be0ac806a82cb 0x23ca143c4fb1c19 0x8f413a42a98a06) (w 0x19547dd44558396 0x3c202cc0590a67 0x16be67380110dbe 0x1f022ddc3d317f5)) (q (w 0x23022fcc6f715ca 0x6fc11843b5876a 0x180e1b589f48463 0x29da20ac41514f5) (w 0xb54511469b8bea 0xd0422546f594a2 0x160c431476f874e 0x11ba2c1cb9d173e))) (q (q (w 0x270a3e8cf170836 0x13d42aa480b8026 0xb0c1648d8700d6 0xb5462642c38e32) (w 0x214e14b839c8e33 0xcac6b68583115d 0x21f61698613038a 0x31ea0c1c1831b3d)) (q (w 0x1cb2440c62716be 0x6cc0b248c1851a 0x1a7c14348c583a6 0x231e7788398850f) (w 0x30a02cc0591241 0x11454848c9814a 0x54c18048cb951a 0x169c553415382a2)))) (q (q (q (w 0x2a8a471d047008a 0x3fcc47188ef8b4e 0x91c0db405980b2 0x23c61978c0c91c7) (w 0x3d024bac02b0431 0x3d4c7cd49c383da 0x1145534acd95b6 0x2c365668a8c95cb)) (q (w 0x34456d88c71e0d 0x2d6e4798f06918f 0x136202cc0591241 0x2ef402c4b5f81aa) (w 0x19e42a686fa80b3 0x1a9402782b91a52 0x29245a28a308573 0x9ac10c4b459982))) (q (q (w 0x176c1f44b9184de 0x23a66a488e89727 0xa5614a81b503fd 0xa8c63680630431) (w 0x31a45be890903b2 0x11aa031c67f20f2 0x2ede28c8765058a 0x2ee62ec8f150ed5)) (q (w 0x3a3406a85470ce5 0x30162b688e89807 0x184c5a088ad0c45 0x360443c8828915b) (w 0x13c643b84f0982f 0x1b0c665827b0e09 0x294213dcb1f1972 0x1e2243bca6516f6))))) (q (q (q (q (w 0x3c1a5bdc4290c0e 0x8141dc4c3380ca 0x3c0ea43b9959e 0x16436d894483ab) (w 0x30f680e84e8928b 0xf3c34a4c498e86 0x2514339904509f6 0x319e02c86db083e)) (q (w 0x1e247728ce71bad 0x1a48224cd78db6 0x181404e4d0b80ce 0x25147834cd799ae) (w 0x1e346244945959e 0x239c5ba894500b2 0x3eec1dc86551afa 0x335c32a8c3c9893))) (q (q (w 0x239c1308b750e5a 0x19d4568874b1e0e 0x2b3c1dc85d50e86 0x1646248d0b0db6) (w 0x1e1c0ea4945928a 0x1d0c3c483f5084e 0x19542b2807b16f6 0x16bc2eb884f19ae)) (q (w 0x1e4c68586db16f6 0x251456783b900b2 0x2b3a0eac94518ce 0x7560ea8b0f0bae) (w 0x20a1dccfef0eb5 0x11c22d7c43117e6 0x4c61c484f86e2 0x10e43c449458e46)))) (q (q (q (w 0x10e6044808b0dce 0x30e65448cb314e5 0x41c221cc7430871 0x3022624ca69077a) (w 0xf6442e4c098b9a 0xd8a1ecc5190d52 0x329428c4c6781ca 0x2ffc0ea905e99af)) (q (w 0x7562ea904716ea 0xc9c46387431a45 0x754473874b12a6 0x756567853300b2) (w 0x20ec59185331421 0xe2c33e8d389a17 0xeb45ba88470a7e 0x290c1fb82db1a16))) (q (q (w 0x16455d86db0e86 0x29b45638a591566 0x40545154d0b83aa 0x14cc50889051a27) (w 0x23ec41887ed091e 0x296453683ad182a 0x342e68581d5158e 0x29fc0f186551421)) (q (w 0x1d0c5e986391486 0x290a692c7890d6a 0x300455d4d399646 0x1e2469286db115e) (w 0x35b65878ce69a4b 0x35be16d83b31c51 0x9c47da90270109 0x13d439686b109b6)))))) (q (q (q (q (q (w 0x26cc2aa82c315fa 0x1643c98d6d0dce 0xb0e6c3865f0aca 0xb0c25782b50c75) (w 0x28440f18d6f1456 0x290c52c8ab30c26 0x35b455d8685084a 0x10a42138d870bae)) (q (w 0x7545638d0b00b2 0x184c69242c38a66 0x164374807a89b7 0x27d419b859889eb) (w 0x123c47d8adb0fbe 0x2b1c3099075182a 0x14ce55981e31576 0x28ac29983a520a1))) (q (q (w 0x28440f18d6f0c76 0x20ec4578fbb0caa 0x13d455d86851802 0x1d0c52182db0c26) (w 0x1e4c16184db1366 0x1646858ab3158e 0x2ef456781d514b2 0x2840b08aec8587)) (q (w 0x315c684844d05ee 0x25345158adf15b2 0x2865368a4313a2 0x38d419381b91c21) (w 0x20f43df8b250142 0x24042bb8c6d1062 0x174c5ff8ea711f6 0x184c4e88993129a)))) (q (q (q (w 0x2d6a050c6851486 0x28455941618a02 0x361c29583f5158e 0x2aec02c84310866) (w 0x31b42b8901489eb 0x2acc3098bff11f6 0x13d41698a2b0a67 0x290c56381611576)) (q (w 0x16421884331b0e 0x14048038d6c89eb 0x18ec2ca83148aab 0x1954508833103c6) (w 0x23ec53f883d18b2 0x2acc3098bff0b3e 0x2a3c2aa8abb1486 0x10cc6c386e709ea))) (q (q (w 0x1d0c56383f50862 0x75453680590586 0x20f462c843689eb 0x15dc2bc8aed15b2) (w 0x3a9c1ff8a2b11f6 0x2534050853317fe 0x290c559861313a2 0x23ea050c68514da)) (q (w 0x2ffc25a86cb1c5a 0xb0c55986130142 0x2860ea8abb158e 0x290c05082d31a25) (w 0x6c23b8acf03aa 0x377c26d871d0e2e 0x1d0c5638ab309ea 0x2860ea80590586))))) (q (q (q (q (w 0x2843c9841f09b5 0x2b1c1618ab300b2 0x302456740a183aa 0x2844d982c30862) (w 0x363a050c1d500b2 0x2820eac5190d52 0x28602c82c307b2 0x29342f28d1d146d)) (q (w 0xf6628d85d08587 0x10de0b881490e45 0x11de2198ddf0101 0x136e37484270f11) (w 0x381227acd391565 0x1bc43394533978a 0x24722ccc50100b2 0x14042cc865f8a52))) (q (q (w 0x166605080590de2 0x9d238bced512a5 0x8642328aef036a 0x12438b80c70372) (w 0x254c193858b1682 0x2246368b950e96 0x21ac61541b5858a 0x1c1470a822b0562)) (q (w 0x296c55e86b70cd6 0x234447d87591586 0x412412881b5117a 0x1aac26182011e0e) (w 0x1e94222857f1fbe 0x6d6481874311de 0x1c7626c804912a5 0x196432d81b500b1)))) (q (q (q (w 0x2842cc86ab0036 0x12462341b5959e 0x116422d87168b33 0x11663d284290e86) (w 0x116e2e980d50e39 0x3a5a38bc7bb0731 0x19f438b88fb18da 0x130422d848f0732)) (q (w 0x116e78388f30a06 0x99426c8b050981 0x43c234858904e6 0x254c1b880490332) (w 0x3c1c2e982c501aa 0x43e22d86f32072 0x23ba22dc2c508d1 0x6d43d28459021e))) (q (q (w 0x164050865b0cb2 0xcbc7b5410fa08e 0x1d2c80a892f036b 0x85610a82fe88b3) (w 0x1643a18ae708b1 0x43c355801b1fbe 0x352c61547178142 0x19a423d857918a6)) (q (w 0x1f644318b1f1f6e 0xb6c47388ed173a 0x3f7c3a18a4508b2 0x2b0c35b899712a2) (w 0x1c5c55a8a5b157a 0x15fc32c84c300b2 0x43c355801b1206 0x13ec7b0410f8142)))))))) (q (q (q (q (q (q (w 0x3ec431f8a408e2f 0x1c765e28ab08c7f 0x3f0a087c10f159d 0xeb453547bb86ca) (w 0x1d643ae8e9b0d1e 0x432435c8e716ea 0xfc24a8c17502fe 0x24721f8c41704ca)) (q (w 0x2e5422c4aed8a02 0x3f7c3ac801b11f6 0x1bc45764b258d56 0x40e2576c5d3164a) (w 0x2b425adc4270852 0x1d2c7ee8327118e 0x1e245ad886b15a3 0x2843a18aed021e))) (q (q (w 0x2844354b5b80b2 0xd9410a846a90d7 0x21ac3ae83a50a66 0x43c32d88e716ea) (w 0x1640508b5b0f06 0x11b413986b2842b 0xc9c1cc85270332 0x1d2c22c8ad112a6)) (q (w 0x43c3799039042a 0x1e0c050874315da 0x284592805916b6 0x43e56780590e86) (w 0x411a10ac3a7099d 0x1404479410f821e 0x116630d8b2e8733 0x2c605883d91895)))) (q (q (q (w 0x133e04480870df1 0x3b3a1a9c1d106a5 0x1dbc0dc838b0546 0x14ce16a8c07074e) (w 0x1be673c83f71359 0x2892087cbbd021d 0x1e3c5fc476f8c26 0x28dc2da89e08f07)) (q (w 0x184c533486b9476 0x9e40af8b4a92a7 0x17420afc44b089a 0x22400b84fd0266) (w 0x5260a4819e89fb 0x8ac568cc170561 0x2c8c507422b8a5a 0x2ac4576ca6b1482))) (q (q (w 0x2cbe2a68506964b 0x3fdc0c880ab02bd 0x2b641fb844d18a2 0x1efc47a884514da) (w 0x290c51583b31202 0x12742ad870c82bf 0x1c412886d0562 0x11142b685790f5e)) (q (w 0x9ec3ef847b02be 0x1642df8aa90e86 0x196c1008993129a 0x198430986590986) (w 0x71c16a88fd1972 0x31b45c28a2b037e 0x2b04347875911f6 0x57e5638ab30142))))) (q (q (q (q (w 0x196615386c31991 0x259c23d80ab11b5 0xe341c587df034a 0x253452182db07ee) (w 0x1964055c7431326 0x184c02c8a6d075a 0x31b45c28a590cc2 0x11ee5638ab31582)) (q (w 0xd9438b8f2105fd 0x2e140dc815f08f6 0x23ec47a8c6d108a 0x196c55987591a06) (w 0x2b04563868f14b2 0x3d220afc10f0142 0xb6c1d6853f07ee 0x57e5de815e88f7))) (q (q (w 0x3d2a46dc8490719 0x7241fc811505b2 0x201402f87b7000e 0x11e42968d8110f6) (w 0x2e1438184590a22 0x31b465c88bf045a 0x41d45998659055a 0xeb466488fb11fa)) (q (w 0x264c4a68ac70a7e 0x2acc35b861313a2 0x4565de8abb0cfe 0x196c100815f14da) (w 0x16fc0508ac114b2 0x1d0c52143f9821e 0x2ce412b822a900b 0x31b445f8b8508b2)))) (q (q (q (w 0x32b428888fb11fa 0x1c143818ac71c3a 0x2b0455d86b70cfe 0x8042df8c01119e) (w 0x2b1c2228abb14b2 0xfe45de8ab30457 0x43c050865b02be 0x2e14055862282bf)) (q (w 0x23d432c8c6d108a 0x1a3c29f83ad11f6 0x28452c8ac1158e 0x19845368ab30c26) (w 0x4545de810f00b2 0x296432d820114da 0x16fc08780a11582 0x18dc2bc83628157))) (q (q (w 0x27444a68ea704f6 0x316447e8ab30c26 0x6fc347875911f6 0x31b45c2815d05aa) (w 0x1a3c3ac8ab311f6 0x406208ac0a11582 0x31b45c281b90ba6 0x2b04347875911f6)) (q (w 0xb8a1fccab30142 0x368c13d863705c2 0x45451583f9151e 0x1d6447d88fd18b2) (w 0x184c32d89d1129a 0x57405586b51566 0x16437886f31b0e 0x2b1c3478a5902be)))))) (q (q (q (q (q (w 0x1e0c08780a11582 0x2b4208ac0ab00b2 0x2d04382845904ae 0x22f425a827b0936) (w 0x1f7461388a3119a 0x15b462687df1b7a 0x17545218a8f05b6 0x80402c85bf0e86)) (q (w 0x1ad455986130cb6 0x2964055844502be 0x2b0408a8abb0cfe 0x454115810f0142) (w 0x2acc050865b0156 0xf1c2e840ab821e 0x4561958a2a821f 0x2aa0afc651198d))) (q (q (w 0x1b24549422b8e76 0x1b2454142e39516 0x3b6451743c794f6 0x14462a4810e87f3) (w 0x22ba20ac69b0829 0x306234dcbd305ca 0x2aa3c1cba918b6 0x34482d48bd82be)) (q (w 0x27b43c189e095a3 0x1e0e30985ad0962 0x1e0c599c5ad13b9 0x194c030873f15a2) (w 0x1e0e05588bd0e76 0x29425a5cc71115d 0xc523c1c7830b4a 0xcdc5d48b5b98ba)))) (q (q (q (w 0x279c20581e301c2 0x18439f8ad1146a 0x1e0c5018a771496 0x194445e873b0ca6) (w 0xdbc00647838156 0x17d47f2400d81a2 0x1e0c328901e95a3 0x35fa5dec0ab0e76)) (q (w 0x27e445b833701c2 0x344be82db03c6 0x1dfc50a873f148e 0x2a0c52e8bbd0962) (w 0x1944329804d0f06 0x2f23bfc0ab0e76 0x27bc4848337107a 0x347bb840b05b6))) (q (q (w 0x3e34030873f147a 0x294c5058ab7117a 0x194c026873b0efe 0x3dc205ec0ab0ca2) (w 0x2f43bfc8cb008a 0x1e0c39d8b128f07 0x167452847838156 0x1e0e3c18d46916f)) (q (w 0x2aa45ecfc114b9 0x9ac1824bbd8e7e 0x16945434bf984d2 0x3ce07980b2980f) (w 0x283c5208fdb2035 0x447ce4c179572 0x73c7b7905c988f 0x14042604c4b84e2))))) (q (q (q (q (w 0x300c7b7867909b2 0x312c17f815704ca 0x174c78380cb0ea2 0x197456d858b0096) (w 0x55a625c0bd0156 0x129435982710ea2 0x19740558c4b0036 0x1adc55f465d817a)) (q (w 0x11460b4c4b842e 0x31467e6821720b2 0x11ac23981750339 0x3c843a682ff04d2) (w 0x174c7838c5106d2 0x1aac00d8c3315b6 0x2ac05e8bbd0cba 0x2145af465d8f06))) (q (q (w 0x1cec32e4b5f807e 0x13f425f465d8156 0x13447834c5191f2 0x3a841f844d18196) (w 0x3c840ab879d1186 0x73478e85d31e0e 0x30cc62884d120ba 0x2ac32b836d017a)) (q (w 0x1acc2c48ef082af 0x55c1ca801b0946 0x2ac1b68657017a 0x2a0c625869a82af) (w 0x1a6c20a4395958a 0x41fc7598395042e 0x1e0c05e81571206 0x2ac32e836d0cae)))) (q (q (q (w 0x14a435941578456 0x10564948a90872b 0xac11c804f1c79 0x2b0c35f8aca8473) (w 0x134614d81fe8947 0x24aa32ecfab1ff1 0x1694553469b8656 0x1147d1478394fa)) (q (w 0x2aaa3c1c0bd0f06 0x2b2c2588bb51b72 0x2f43c18ac31502 0x1e762d28a1c8f07) (w 0x1e0e055873b0f05 0x3f12494c5a51555 0x55c3c186570e76 0x2a8a0abc0ab017a))) (q (q (w 0x24ae54487838b3a 0x1c7447a8b5d1fa1 0x28f420580bd156a 0x55c5298ab7177a) (w 0x1e5466b40bd8456 0x32fc2fa8f9282af 0x29c45198a01071e 0xe3e2ce8a368457)) (w 0x20fc58f8baf1625 0x1c761c781e31646 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15089733908562725355524),(4,1153060608667066549),(5,15200369347456217194516),(6,75263491403740715653734536),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,129758010237125),(14,9334926305739763105938),(15,145140366901257),(19,106663500726409),(20,959374484850278546),(21,12080996517),(22,14228693186),(23,106663500726279),(24,136901613830197),(28,106663500726289),(29,106663500767378),(30,113261375971486),(31,109414427410578),(34,69827377897575),(35,13423018121),(37,11275534473),(38,13423149193),(39,131954281685163),(43,92367500042293),(44,1144050660432199899),(45,114856808336475333139079270),(47,15089778950057228369924),(48,139650057699387),(49,326709956828387455570597242065455250464862),(53,13691617436),(59,1116998264529788969),(60,14942214005766452543494),(61,1071985918897512661),(62,13171245517045613633572),(63,927840490963058740),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,67103463590368790980288686),(75,1053968764226101344),(76,102266259726501),(77,77380587494231998031388848),(78,114912791199944),(80,1117025214377279707),(83,77380587588830130597200053),(85,9150634525731852083386),(86,106663500767381),(88,8634076146023695310995),(94,9298208478321528496314),(96,10182836931263069331474),(97,10182981046451145187346),(106,131955422773452),(107,954848893111279762),(108,954862087519273109),(111,981897982089142466),(115,15906349228),(117,873798943896707223),(119,819738703185780789),(120,8781713157804248031390),(121,6715326496243998425235),(122,100066162565266),(124,139101912670389),(135,999919527357005975),(138,9150395774467387613225),(144,13577312605487772573765),(146,589330793994154389098380648603),(158,3121463),(161,1139542661415174234),(163,15827576648814569930772),(164,105563922088091),(166,9445602264933326889115),(169,101167217778845),(171,1139547611097424053),(175,136905372803284),(176,1071985918629028047),(177,12986944728737795006495),(178,71335294313368899676373162),(181,2515273827054778924394453972156422),(182,115463853326510728799469599),(183,13691617429),(190,122608164495519),(193,9445737374571684036767),(198,242661033077579106528583368726),(202,562985691509071913),(203,1878059875398467634),(206,88521290514584),(207,105563922088092),(209,195720317820963),(214,683372221236001323004608028690),(215,126034132481866612198375459),(218,100063678767157),(221,1932097572764778528),(224,139651399532641),(228,10773132750418941878306),(233,94569275629730),(234,1153060609002791099),(235,98967590576290),(237,136905304703030),(238,4371425195095786384574237888934135576293146630),(239,210015244632155),(240,1612358492499599401),(244,10846928735012546469922),(245,10847144907794660253730),(251,70126220762173494508462216),(253,1035923583082487970),(254,1035927981531660455),(255,1035927981531652258),(257,5152301546758361939615233331830842),(258,1085497818096558293),(260,10920765254751643549704),(266,36572404385815282674188308),(267,1080992568865448047),(275,4683302148164747874172463977097869418901323780),(277,42207857213986408591585554357226569787),(280,52178243255081260602010120081843200026),(284,2676409327467780016217121454974130179030663304),(289,94905288791508336031121434),(292,860289794953273506),(294,1053946229137195179),(295,1711496514147164224),(301,9150512907099087233144),(302,116561185939540),(303,614082641869839596455638401188),(317,1914091971288031279),(318,6491123774564741343056225133461536),(321,13208904694648879726688),(322,1081692322856198993077444607029363975877869572),(323,8892389109850718036131),(330,126456052408487),(338,139654687866934),(340,1071985918628880557),(341,1715924790650994720),(344,11215908654132681343016),(345,11216124826914795126824),(346,24093106283),(347,11216124835161333661736),(348,42208120910083054572565086587309072540),(353,6288071919930440816244659912687672),(358,864788446912544936),(359,1080961229026328744),(360,594281343638898662748470952072),(369,9371999948312939389012),(370,1878102211830980715),(390,8053252101),(396,1711496514147663997),(397,569507128384858642279975641236),(399,824258248618221716),(400,34156102471260893585268777),(413,864791194214801465),(419,129758144315567),(422,756688308402659385),(425,846777347407716521),(429,72846303896839356083912840),(430,495455339551440964),(433,255037108223340089959562477572),(447,9298240003518248247380),(451,12175278980096028401733),(455,116560447152182),(458,138554573168812),(460,1071985918628978861),(468,6166585413865649138679527527186440),(469,208915598368797),(471,9372067455024725663785),(472,13624737989),(474,63140905975311754404091089074960515076),(476,14020390286112150356027),(483,9371999941715869622344),(484,1612358492500017231),(492,122060489203866),(498,139101912703165),(500,139104127639708),(502,1135012671898730676),(503,14228742341),(504,76171108344352201986490524),(508,9371999958213174616116),(515,118477608298068373619736582),(516,24093073464),(518,14056689230934203318292),(519,1720444883153936415),(522,138552693817468),(523,1071985916615409820),(539,927843789497966747),(540,77380661380303428932599994),(541,1144019871287689398),(542,131957302050973),(543,1144028117624897718),(545,12148048029),(547,927837192025522216),(554,71335294173751263377039523),(555,139102919368898),(556,13355951675504417628234),(557,58337681405931763935813792),(571,631425590553520425547173478559),(573,4612172442925231693850),(575,11476992165),(576,12027736557651680100423),(578,9187564030580252770440),(579,1121502422705283220),(590,11953868503918762827842),(593,9372081028500267327591),(595,112163609419970),(596,954873085387014293),(597,116561924366530),(598,116561924391109),(603,116561118240832),(607,126457663258823),(608,126457663250626),(615,1080995317913796767),(616,1035932929870848162),(621,9445881516150320799919),(626,1612349146650714147),(628,623996741687014832859635843196),(632,1825610005947136739023415943413764),(634,767597786244073872459924201513),(638,8191340770857976283292),(648,8191340770858244718743),(650,1071986469458256035),(652,16980336812),(654,139104395944129),(657,9445818464106941358256),(663,13208364209366475874383),(664,38387564223372725196677199),(665,435613608105202313630284802313653013930037),(668,562167573919715776909369585446283225726982),(671,1711436585125814331),(673,1044948926493917320),(674,9445818463006825767088),(677,139652205052030),(679,1044957722989633672),(681,855787295844196525),(682,1085496717712515279),(687,9187383865151929393302),(688,12396716465226540220488),(692,1121502422638174372),(693,1139547610761666747),(696,13135131245652913725538),(697,1769969080590188548),(704,572025878461554747),(705,126034132639500296744484900),(706,93090424367600340270727204),(712,614084456033413338686943510648),(716,7674750865951757115463),(725,1638521),(727,77077802709064273244840082),(729,544968543952085028),(731,16644636824),(733,842274297536159913),(752,16913219796),(754,7822239234750920949799),(764,68726657818669),(769,9150418326008145838104),(773,413832544966538669154628069132443368849432),(774,7084387493899240202298),(775,193140408490507962174721302534),(784,16710942774),(791,14093884486098266890311),(792,314474552710824718271183757351),(799,126039372086843656125562939),(800,1607853793696243765),(806,579420018538358008603005010004),(812,4612194981814492168239),(814,5152326321277028174809654319546536),(815,9298240007917973364938),(819,1720444884228071486),(837,16710549521),(838,517250301749835605489713145393023891324932),(842,8670956115124821655739),(845,4612194957624565211177),(849,139104395894977),(853,138554573168874),(854,1071985916682657962),(861,139104396091548),(875,4685954936511566110761),(890,102266661765171),(891,195720250826797),(892,62266764079628507261952059),(900,1720444884227596335),(907,130857656082637),(908,1860040527677186101),(910,5152256980914475509469537158783017),(912,1135006073419169829),(913,7600896323567142273179),(924,237501088940082),(944,959370087072440473),(951,126455917600820),(957,1148557009241342140),(959,9298239993616939327591),(960,1116992771199557683),(961,15435874389),(963,8670969634170376544442),(968,210564866211900),(974,109963243167796),(979,14351864145614343290884),(980,1153060609002741948),(981,14499438098204019703812),(982,202317723713553),(983,14647012050793696116740),(984,14794586003383372529668),(985,14942159955973048942596),(986,14794631044877875544068),(987,15089787958356128956422),(988,27985420396),(989,918840439003750548),(990,196271349284926),(991,3547457),(992,208915598319661),(993,1121513417821560985),(995,3252489),(996,3285257),(997,14315015698961427202052),(998,1387207645035118597),(999,14610163604140780027908),(1000,77378779596215884910551200),(1001,14942204997467551956996),(1002,126457663250629),(1003,14351918195407746891782),(1004,3416427),(1005,14610172612439680614406),(1006,233103042428978),(1007,231453774987314),(1008,72844901930781155104465056),(1010,3219733),(1011,3252501),(1013,128656686538949),(1014,1035896640953155644),(1015,3186971),(1016,572019282264440900),(1019,235302065684530),(1020,1053912139242987616),(1021,14094366441079263076446),(1022,25703719025),(1023,3514711),(1024,3219749),(1025,10810089283462109380612),(1026,140204376522806),(1028,3252519),(1029,113261375897696),(1032,3449129),(1033,3481897),(1034,3547433),(1035,3186987),(1036,8670956115124821647541),(1038,229254751805490),(1041,1541621601013594069809542570573828),(1043,3285297),(1045,3514715),(1047,20737630264),(1048,3449141),(1050,208915598417965),(1051,3547445),(1052,2924855),(1054,3449143),(1056,122608432717980),(1057,3547447),(1058,3383611),(1059,3416379),(1061,475423381359433957917560553514),(1062,210015244394575),(1063,77378373754329416634466457),(1064,855787295844180133),(1065,846779546028302490),(1066,981897980142665818),(1070,1148557009375559868),(1071,3383643),(1072,3416411),(1073,229254751731762),(1075,3219781),(1076,3252549),(1077,116560447602742),(1079,3252551),(1080,1603343596931948585),(1081,3187019),(1082,3219787),(1083,1711473424000327776),(1084,3318091),(1086,38387342839913744695730217),(1088,29621191630519404098658340),(1090,3449173),(1092,32644797429120939409686569),(1093,209463542431794),(1094,626469599635503999223128817820),(1095,9298023808193998921884),(1096,1603350194001715241),(1098,927837191354384408),(1099,14315177848892333588552),(1100,4685968444013859700768),(1103,3514721),(1104,900826588974825544),(1106,544994935116832809),(1107,7416419872882147139734),(1108,4058747620859293802546),(1110,7220805245081456353340006162628614),(1112,1053948976305422442),(1113,233653603721286),(1115,12482945082),(1116,3383659),(1117,7416419872882147139732),(1118,9372026955617991974970),(1119,3481963),(1120,77380144857966262831407275),(1121,1062978718233108643),(1122,584378731015118026148848926885),(1123,70428415481231484552388761),(1124,10182981076687983411221),(1125,9298239993616939147348),(1129,128107333361833),(1130,116561252991122),(1131,242661032745497172557686931464),(1132,1135013769598091388),(1133,15495544278082228994074),(1134,77380661348776582005170366),(1135,954869784503271508),(1136,881501563540767069599198150660),(1137,1058448727910678691),(1140,38387453497865138430500917),(1141,104466155413658),(1143,15436030054),(1144,11437526295343385714710),(1145,130857655943341),(1147,1153058407294894249),(1148,1058466322244468931),(1153,15705358435),(1154,1387144423317872681),(1160,828761848514101396),(1161,14020336212678911197243),(1162,27918278712),(1163,14295793821),(1164,11363757331797856657449),(1166,9298240007917838893258),(1167,594269254159323561075246014526),(1168,17047683198),(1170,37782916629923850497703956),(1172,16912449609),(1173,15436775526),(1175,16644472884),(1176,58337681405927365620793497),(1177,136349643374689),(1179,8855473082259450224692),(1180,4685954936513512489010),(1181,11437553315291949621270),(1183,11806208973589176557600),(1184,569483248557709473859642834972),(1185,2031768),(1186,4746633558828223189341617905713308),(1187,106663500726393),(1189,1071986469458288813),(1191,116559507513384),(1192,860288694569083016),(1193,126456722907200),(1195,14124447072712326717601454937149063172),(1196,17613853160288775911932482322849480708),(1197,762626076966171254961583095862),(1198,954873079749312593),(1200,819747501359243321),(1201,1715923141182242890),(1202,122607761547410),(1203,1342130966160039973),(1204,7859249834636969795720),(1206,815246651786821780),(1208,76170185867533628988399673),(1210,55617229322867031479206024),(1212,9371810782839703068731),(1213,77378373754336014174068891),(1214,108208232837426736717086790),(1216,1720444882952609847),(1218,131957099831405),(1220,195720318378052),(1222,981888085410529426),(1224,14094177265709348806750),(1226,76775645045663053291045066),(1228,11437553318590417354777),(1230,8855482102657811251336),(1232,14020642490993509113976),(1234,138551887888481),(1236,14027415752),(1238,927841590474686518),(1239,131954818023521),(1241,9408956492909703970936),(1243,102266796671027),(1245,16913170605),(1247,1121528813937238169),(1249,58337459986447837324140680),(1250,1558297154224300058),(1251,572015983461146662),(1253,1039940968293618399921624801330),(1255,113262516822174),(1257,113261375897751),(1259,272377942098479829593042075689),(1261,7084378472408079827080),(1382,117110941851801),(1383,2031828),(1384,38388006895667805627424793),(1385,864791196093849657),(1386,6715371514092491055158),(1387,864791195288543289),(1388,9150449851756030926901),(1389,117111143178393),(1390,6752269527285920612488),(1391,9150449850652828827709),(1392,544989436484976690),(1393,4464553463685533065266),(1394,1080933737946734688),(1395,25301065836),(1396,14462598659850004201478),(1397,1582191371073917402547305542893572),(1398,767595366990482119991082410043),(1399,8080606259921722556562),(1400,1711436585125814325),(1401,1711436585461358645),(1402,1720444884026351671),(1403,869299194237984922),(1404,3383607),(1405,1139547610761879745),(1406,986399931912011934),(1407,1720444882751332407),(1408,231452701007907),(1409,1541626551262151142884897198227460),(1410,1062978719374139562),(1411,1612350796187099174),(1412,4612194985665668710460),(1413,14499483139698522718212),(1414,8855306449624738168916),(1415,132507057873052),(1416,16980287660),(1417,17047388286),(1418,93695551328666912121307177),(1419,9372062984418702459000),(1420,3481957),(1421,207265190395972),(1422,869298094726176922),(1423,3481959),(1424,2941239),(1425,11437445232199628939305),(1426,767595368392479713289621602363),(1427,8560194582591139291289),(1428,207264519061540),(1429,4611956265194912890916),(1430,13245014472893621649444),(1431,1076488967493869762),(1432,1441187619047669777),(1433,92369177878568),(1434,1630371791967707210),(1435,103366240927781),(1436,1630365194897940522),(1437,2711877),(1438,1342104578082299938),(1439,131407344656581),(1440,195720318345252),(1441,230905831325756),(1442,14094177265709348806766),(1443,3383655),(1444,7342861222606044955649991049494602),(1445,108508951064771922063933476),(1446,1153060608667033781),(1447,1657393389933281360),(1448,4685981958111276785714),(1449,9408902456310238666908),(1450,195719982514212),(1451,120410818977957),(1452,4464621033075992297528),(1453,14130485214428430385174),(1454,3383679),(1455,594272881490256807861194735752),(1456,1751954682080706564),(1457,4464364296557258113044),(1458,1117025214779031651),(1459,77380144655277889508679840),(1460,14093884482799194873915),(1461,9298240003516906070080),(1462,13171470721219056558121),(1463,1148524020402397338),(1464,1400655222199984169),(1465,128651249950725),(1466,3416445),(1467,3121529),(1468,31132865413871204544430121),(1469,9445881514500852031647),(1470,4685981960860928294960),(1471,1139515171880214682),(1472,4685896368825286697001),(1473,1720444884227965007),(1474,1603350194404778020),(1475,1144042956669296749),(1476,1720444882952659003),(1477,210015244378174),(1478,563016478237327413),(1479,544992184458739750),(1480,6973698017312745242760),(1481,139104127639771),(1482,3449209),(1483,2629943),(1484,4685968447310448222249),(1485,1085498367852232860),(1486,3416421),(1487,3416373),(1488,12544740778328037949445),(1489,10805821592),(1490,76775645036632211583303848),(1491,2924841),(1492,1720444883153936439),(1493,210015244525630),(1494,1148521271623344282),(1495,1612358493171146790),(1496,196819494158374),(1497,196819964190790),(1498,1612358493171146822),(1499,626469296813757789356646924457),(1500,1153060608667246779),(1501,226505972547620),(1502,8597218688323435315383),(1503,4611978783193049628692),(1504,9298023806541174374463),(1505,1720444883556876367),(1506,25502392433),(1507,2271823013599736708748040867020806),(1508,190222021910554),(1509,869297544769216676),(1510,959375035143200932),(1511,869297544567750809),(1512,1711436585461358651),(1513,1612349146651181129),(1514,71334150498142738969821340),(1515,1582186424452580546205703156662278),(1516,851281496790900884),(1517,3449175),(1518,1720444882952658999),(1519,1603340847884443689),(1520,1720444883153985591),(1521,170980635459634),(1522,28186746988),(1523,7859141737248246145174),(1524,3137917),(1525,25703719020),(1526,28455149624),(1527,77380661380308926490812592),(1528,38388006895667805359087657),(1529,1071985916682657955),(1530,1153058407294771353),(1531,8892402629444485013660),(1532,99517682000020),(1533,846777897163530409),(1534,208915598417973),(1535,25502392427),(1536,27985420395),(1537,1080993668713291980),(1538,38387453497865138631827509),(1539,14227767369),(1540,1004423127722606779),(1541,96717644530285399425548319),(1542,11437260579666835972118),(1543,628946084214071732561382170798),(1544,1603410117788434500),(1545,38387453335714659312222246),(1546,208915598762044),(1547,4868357717036552443313643903107175),(1548,13208332681418425950249),(1549,93694149362605961423241238),(1550,93694149362606511313272857),(1551,14351940706808008589316),(1552,1603340847549096009),(1553,1612358492768493606),(1554,108208232837436629502935078),(1555,486442641329258546),(1556,13577312605488510935113),(1557,1459212463790161989),(1558,1053947874310463552),(1559,210015244632161),(1560,1720444884228071521),(1562,226506643882020),(1563,210563725279268),(1564,13208904701251989389396),(1565,93696436785893249061896230),(1566,7707939646129321775932815124627624),(1567,1720444884228071518),(1568,13577312605488510672937),(1569,923343489412317364),(1570,170980971003954),(1571,8855365003568129228912),(1572,5030616995679154590192902064652341),(1573,76775645036653097404719207),(1574,227055728476210),(1575,1860040527677153333),(1577,1612349146650828835),(1578,231453775061042),(1579,4611978786491718869014),(1580,3449191),(1581,3137895),(1582,3137847),(1583,38386863053415099488682022),(1584,33249260510079333622497321),(1585,13208364209366475661353),(1586,4686035980413466746902),(1587,2089263993286127850956567911464964),(1588,572015983461122086),(1589,1720444884228038750),(1590,3449189),(1591,24764194924),(1593,563012083211141200),(1594,139102516650171),(1595,959370086870974611),(1596,1558330689530323026),(1597,11363487116369903132708),(1598,1612350796187099206),(1599,11363464596172608782377),(1600,12416639157),(1601,15532464787827211018276),(1602,68727597400120),(1603,68727597793336),(1604,14057499976735543779422),(1605,572025879535648862),(1606,25703718972),(1607,1153060608600088769),(1608,1616854396015837264),(1609,3137905),(1610,1724940787072729168),(1611,14056689230934203318308),(1612,4611956265194912890921),(1613,68727597834296),(1614,210564865859637),(1615,14094177263506634293307),(1616,1603398575265251426),(1617,27649876076),(1618,1153060609002479789),(1619,208915598368821),(1620,13577312604387119996969),(1621,70730351788226115544768659),(1622,208915598811243),(1623,4685896365526550503446),(1624,15532644931812305838116),(1625,196819964190793),(1626,1720444884026400827),(1627,71335294308875746953150634),(1628,3481969),(1629,209464213651524),(1630,210015244181535),(1632,14094177263506634424379),(1633,15532653962653879164969),(1634,4169446090902021226537),(1635,1736904),(1637,196819964190758),(1638,119860995194963),(1639,905331286368460871),(1640,1612350796187099209),(1641,5152326305558704736201331098402869),(1642,10805797016),(1644,1058450378654703779),(1645,1720444883825385566),(1646,14093884488297558581339),(1647,8560118009301033877541),(1648,1062978717293699247),(1649,842268249215500451),(1650,1720444883153903647),(1651,1085497268340744399),(1652,208915598319645),(1653,103366442524829),(1654,1071986469458534605),(1655,1139539911093215405),(1656,1153060608599883932),(1657,1396149973036736537),(1658,1148547663123570861),(1659,1062978718233223341),(1660,9445818463007429746864),(1661,13208332681418627276841),(1662,1153060609002922172),(1663,38387564223372722646269993),(1664,136905372475561),(1666,96717644530288698296016921),(1667,122607761555607),(1670,1121499673456353444),(1671,122606352302232),(1672,1053942376752324662),(1674,959372835851509917),(1675,4169459615445604016169),(1676,23891640325),(1677,8781713157803979694253),(1678,11437260581316170539046),(1679,17047437407),(1680,819754099503210553),(1681,1693453527530406009),(1683,563009331411722281),(1684,1139541563380416668),(1685,1148547110146531482),(1686,126458065084500),(1687,14630469717),(1688,210563054059570),(1689,38387010757986372278476850),(1690,8744810636617775857818),(1691,1342104577746755623),(1693,1085497268340482223),(1694,14228553780),(1695,1582171564033141253508066162376710),(1696,116560715587642),(1697,14228602938),(1698,4605253625684767295239665535438140985753780228),(1699,16913170556),(1700,1878054926186668085),(1702,76473450484245892672528553),(1703,1603350193397932105),(1704,1724932538856071223),(1705,1703885825068828578298268649308164),(1706,1703910586891928834940339568640004),(1707,869295345141883030),(1708,15121510078609214046209153087049875460),(1709,77380587624847382743548010),(1710,12765570287405265018909),(1711,3137857),(1712,21103076649220553042591711637287256068),(1713,38386973733882840616443929),(1714,13422559317),(1715,14228717664),(1716,1720506457818644542),(1717,15121652085187000624538223610226065412),(1718,1085496717511090332),(1719,37782916823580283876319273),(1721,1878054926790713394),(1722,869299194237984938),(1723,126038375449184045097173033),(1724,544994384287301682),(1726,1693459025088544889),(1728,12175256455500821782597),(1729,13355938164155175510058),(1730,14647124667723489001476),(1731,1117005968963780728),(1732,29621708125840470060711961),(1733,945890769034245210117151350866),(1734,25502392397),(1737,1121528811856863416),(1738,1657386792662081613),(1739,7748821407603778041931642973151314),(1740,1603340845535633449),(1741,231454110531634),(1742,9372022455321329320094),(1744,14647174186978827886626),(1745,231453775011890),(1746,1062978719642771663),(1747,13208364209366475989071),(1748,1603340846676647972),(1749,136902083084342),(1750,17046683733),(1751,136355146301539),(1753,486442641329111076),(1754,9371810782839703584831),(1755,15347943297296510533668),(1756,1616862092798517345),(1757,74961001748459373261471890),(1758,4169446102448839639090),(1759,16710893622),(1760,1860056471602470967),(1761,11806208974138999431207),(1763,3121473),(1764,229256563482677),(1765,1053958874460258410),(1766,16643792903),(1767,210015244476478),(1768,8560118005452407636007),(1769,136903425425462),(1772,1603350193733214249),(1773,9150639029325103300719),(1774,628949711139081997844359790750),(1775,9298158932676165722259),(1777,869298094323507353),(1779,38388006895682099480059957),(1780,3984960626420970070057),(1781,828748653367820424),(1782,4686017980309279563817),(1783,93696436758871651297673241),(1784,1062978720179380399),(1785,98966449619093),(1786,130857723322443),(1787,10920724722354997215240),(1788,1387139475112747028),(1789,96717644530288698228908057),(1790,96718751479049958145302553),(1791,139100570427549),(1792,9187325324954648723604),(1793,9187325324954648723613),(1795,3137883),(1796,136901614280841),(1797,112162938249370),(1798,1062978718233223331),(1799,112162871140533),(1801,886441843551989962457528729658),(1802,1630365194897940554),(1803,1139515171880214698),(1804,77380144857966264442167465),(1805,6863008519275973943350),(1807,8560325192478562525320),(1808,107605761446326966176481300),(1809,6789221562228831101064),(1810,14093884491595489140783),(1811,572011034853228594),(1813,14056711752231344865312),(1816,68727060840516),(1817,14462751801482010001480),(1818,195721459228708),(1819,986391685037899923),(1820,1720444884227645487),(1821,93091900089109639636361236),(1823,14093884482799194873911),(1824,70124486750212318741995656),(1825,38388006945224995862224951),(1826,206716306726953),(1827,14021128878653820608619),(1828,1720444883153985567),(1829,572025879535271996),(1830,9297996782744386895935),(1831,108208159095515022501929030),(1832,878300893853974677),(1833,1720571878760570927),(1834,1878052727767580746),(1835,11437233557519181594646),(1836,2089112),(1837,7859218298442515480729),(1838,23958855736),(1839,959370086870974617),(1840,1071986469458370723),(1842,13245014476742516326422),(1843,13245014476742717653014),(1844,1711436585125765173),(1845,959366237774971033),(1846,1720444883556900943),(1847,37782916625420250870333460),(1848,11363757335096324431908),(1849,11437553315291949621286),(1850,138552693194849),(1851,959351393294139539),(1852,927847088032825408),(1853,1035941175671111782),(1854,70125113957525223174881433),(1855,70125113957525223174865049),(1856,5111543591372443161683787342372917),(1857,8560244123836442230920),(1858,70126183994798782717378696),(1859,1135020367473262716),(1860,9187383865151459606561),(1861,1135029166586626245),(1862,16107839691),(1863,8560118005444689322021),(1864,1035937872303890517),(1865,628946084324729659211004526738),(1866,126458065518694),(1867,195720318345284),(1868,102265051635863),(1870,572025879535648830),(1871,8191340768108593004690),(1873,819747495520706613),(1874,837768498012176421),(1875,563009333626552370),(1876,563009333626576946),(1877,128656686538946),(1878,7600932352364161155193),(1879,4612172461068717088823),(1880,4686036004055584088123),(1881,76776087785534671073902716),(1882,572025879535640670),(1883,38387453497865138430525490),(1884,70126220762172394527023240),(1885,4686036005156035239995),(1886,9445854489602808078513),(1887,10404224894390134603803),(1888,864788446912536744),(1889,8855247873140889280564),(1890,4686036004055584088119),(1891,1144016572014460980),(1892,873787398823288983),(1893,1873567271356948535),(1894,9187383865151929393300),(1896,6715425557287482589209),(1897,1121502422168313908),(1899,72845197051658138817970329),(1902,7637866384454172639403),(1903,119860459299015),(1904,1139547610694770881),(1905,1153060608600137909),(1907,927843789497942074),(1908,14093884489946221781047),(1909,4685981958111276548134),(1910,210563859537958),(1911,4685968447312394436646),(1912,1067454278904684692),(1913,1135012671898730661),(1914,1035927981128417319),(1915,5152326321881675633140641572356259),(1916,9372026958920352137279),(1917,1067456477927940244),(1918,9445872488607349317780),(1919,103915929772194),(1920,76170185867533629189955737),(1921,55617081735402543207702664),(1922,4464553463685533098037),(1923,14698586284),(1924,9335137999664885350570),(1925,93091309752765234681323556),(1926,7527140881267734954138),(1927,626463553862685261213461602450),(1928,1153060609002741947),(1929,1148557009375371451),(1930,139101912670395),(1931,112163139592379),(1932,65893504672012992762839186),(1933,1153060609002741941),(1934,1121499673456353443),(1935,1139547610694721729),(1936,112163139592373),(1937,139102516650165),(1938,1153060608667197621),(1939,230905830973493),(1940,846777897163399321),(1941,77380439852725414145786025),(1942,76473745636633229967982779),(1943,1067459227311104173),(1944,56826302738952798155849876),(1945,7600954881358488158366),(1946,9408924972110560370878),(1947,1144027566728003710),(1948,1558357077809389650),(1949,5152326321881675633140641840980141),(1950,869298094726373530),(1953,1716000116324532292),(1954,940910601334190783687191593080),(1955,1541606744221375002852857072451588),(1958,1148557009375371445),(1959,6936804533563641110676),(1960,9335011869184880877721),(1962,13208350698567593484329),(1963,51082945752491039426510984),(1964,12215083159),(1965,102815747006615),(1966,72846562340426815028764842),(1967,8892402629446632571036),(1969,3456755715068729765043245875887660757487321092),(1971,10201333845),(1972,1736856),(1974,13208377722364716572713),(1975,628946084214071732561113546947),(1977,64080005230591513344573586),(1978,4685954936513512267817),(1979,115460902113240587350884446),(1980,76170960522688434302558316),(1981,74962256307203669542961260),(1983,16107864176),(1984,1607854893543809121),(1985,945858734049547451274579796062),(1987,76775645036653097337471014),(1988,1116980678585647240),(1989,139654083772511),(1990,126452360855647),(1991,314469112544483325104764657705),(1992,139654889177183),(1993,38387453520383135225143337),(1994,623991299749885082857206480954),(1995,544989435545452580),(1997,959372836119945369),(1999,1053962722549948575),(2000,17046683721),(2001,17047289982),(2002,9372062987717371166783),(2003,1873567270283206711),(2004,945862965659049147835735859294),(2006,869298094457921700),(2007,918840439138066596),(2008,131955623329875),(2009,1612349146919657510),(2010,77077507286426321207722147),(2011,13135216819544397938756),(2012,115461271246282647860666462),(2013,2031816),(2015,102265185853589),(2019,139652204838995),(2020,544994935116955704),(2021,918840439406518426),(2023,11544002637),(2024,14094456518576280952894),(2025,139654620708959),(2026,13873095563299326509177),(2027,4868357730335843371835618782863444),(2028,5152311464786228860986334154571889),(2031,138554573144173),(2032,7084387463658375430199),(2033,1148531167496462499),(2036,4464621031424040296501),(2040,93096586134132991183880316),(2041,9372081032906099441784),(2042,837753100084879418),(2045,115461271246285942704291899),(2046,5152311464786966793801877282947198),(2047,106663500800151),(2048,8633913994994082898026),(2049,9371900854832117121108),(2050,7822239241349198676025),(2052,846776247090618516),(2053,1062978718233239725),(2054,9298212981914779746415),(2055,1612349146650951747),(2056,9371765743541136859193),(2058,16644604085),(2059,3137899),(2062,1711473424000778365),(2063,139652205445246),(2064,777501304935034428973220593690),(2065,918840439003709588),(2066,8855473085557985108026),(2068,13873095594086592053374),(2069,75263454537274165730443410),(2070,927848187544453241),(2071,8486367065097252626491),(2072,206716306726967),(2073,918837140468826260),(2074,869298094726373546),(2075,105015843971218),(2076,113261375897721),(2077,1053958869426839661),(2078,93095774477390448622878779),(2079,138548666663009),(2080,16912679036),(2081,77078171589916297077833886),(2083,16912449657),(2085,17114677347),(2086,886420080894709274208111444020),(2089,14130485213878339026966),(2090,15052921508301967499330),(2091,4685981958109330333737),(2092,623994323835375601401323315324),(2094,76776087785532469634416786),(2098,959372836052836505),(2099,7527127368819182772372),(2101,1058450378587398298),(2102,15385080012813586153514),(2103,8486367065098930667583),(2104,74962034712087604405026876),(2105,8633941017688607113279),(2107,15237262836703349227542),(2108,14094393464882962882654),(2110,71938207566063035659657379),(2112,572019282264440880),(2113,136904835760297),(2114,855786745148760218),(2116,136347495604297),(2117,954862088324022309),(2118,115461049714214774791528542),(2120,767592344971126034494074978376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474032 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3542619c33118bd 0x27f435f8cb50c26 0x8ac38e8a15129e 0x28ec82b8a648457) (w 0x8ac38ecaad1412 0x28c482b8a488457 0x8ae1158a5d13fe 0x55c7708f7f0e7e)) (q (w 0x33fa4a7c0ab017a 0x31b45a04c518cfe 0x17d4157908098bf 0x27fc5288a551492) (w 0x16745324c7194ba 0x2a2c2ce8aa4997f 0x335e33f8c409993 0x2b1460bc217182d))) (q (q (w 0x1e5c1b480a699ff 0x33fc1158d0382ae 0x2f40ab894f177a 0x36e4659494f8156) (w 0x420c4a7892a99ff 0x2bec535494f8156 0x20b45ef89050cfa 0x184c16a8c4d1146)) (q (w 0x295c5148a0f1f62 0x2f40558cc70ca2 0x3e044384d09929e 0x40044ff8a511a17) (w 0x3312689cec700c2 0x28547e38abf05aa 0x344e6898a5d145e 0x34968018061116d)))) (q (q (q (w 0x30e269cc06114a5 0x2ac261cca871b72 0x3b841154d099a12 0x19446848d391a26) (w 0x253c05e80ab198e 0x8ae0559083177a 0x11cc21f8175139d 0x2ac39d822a929f)) (q (w 0x5c59785d08157 0x247e48f8a8c8457 0x28a45358b7115d9 0x2cbe5078a571562) (w 0x2ae05e85d50155 0x1d5205ec3df19d5 0x33ae0558bbd86d2 0x342680180611fe9))) (q (q (w 0xdd46848f67150d 0x33ae0558ceb0eaa 0x17a4689c5210e61 0x55423945e9961e) (w 0xb2c1b985e902b6 0x1d522f4c0ab19d6 0x14a46894ceb8156 0x2a9443e8a3a9a27)) (q (w 0x2a1c5568a231412 0xdd469c8d0910fb 0x17a4675836906e6 0x2b4453045e98e7e) (w 0x2a445498a0513d2 0x16045334ad18b3a 0x294c55a8ab71f1a 0x2a9436b8a3a99d7))))) (q (q (q (q (w 0x1b5e5568a0914ca 0x2a4c53085f50b01 0xd846924d099522 0xdbc568436186ae) (w 0xddc7b44ad180c2 0x21dc09e8b229a73 0x2aac5048a651476 0x350c6758d3915a2)) (q (w 0x2ac2f4875506c2 0x29bc5e08e80827b 0x342452643619596 0x17a609e879b0b3a) (w 0x23ec6d182db1b7d 0x2a1c52888770c26 0x1e6c67585e91556 0x52c06b413d827a))) (q (q (w 0x9bc03545e9815e 0x2e246a4890695a3 0x1f7c7934bc18ada 0x1dfe3bf8b1299d7) (w 0x2a2269cce75027a 0x2ab269ccd390b3a 0x2b965558aa315ca 0x2b926a4cda31211)) (q (w 0x4f639d813d1a72 0x34e6194832d13c9 0x278a6a5c73b156d 0xccc60e4d518b46) (w 0x357c5d54c1d85b6 0x287c4f483fb1bfa 0x357e5438a611526 0x35c61a380990cf1)))) (q (q (q (w 0x277a6bdc0c50601 0x1d526bfcd390666 0xdbc3aa4d8f86ee 0xc5e31983169b23) (w 0x33ca319c579183d 0x29325cbcdfb172e 0x35243b94c1f9aa2 0x16a44ef4d518a96)) (q (w 0x1ca435a8d509b3f 0x176c28c86bb058e 0x354628e8d5f1206 0x25e40ab879500c2) (w 0x1cec28e80ab183e 0x368e09e8157136e 0x36c63988cf90139 0x18243ec87d1545))) (q (q (w 0x9ac6d84db997ea 0x176c28c86bb0ed6 0x36e46a04dc58bb2 0x368c6e28bf510fa) (w 0x55c3ca873b0156 0x21aa6a0c73f027a 0x152c4e5883d0622 0x6dc01380b301b6)) (q (w 0x1d5419384dd0426 0x19e42e78061160a 0x147406c8c1f12f2 0x130413783a50bb6) (w 0x26dc6e2826b19f2 0x994582845702ae 0x1e5434e876b0a32 0x173c059802681b3)))))) (q (q (q (q (q (w 0x4040828679036e 0x2fd40fe875509ba 0x1b7c137845701b2 0x9ac67c84c10e52) (w 0x14641328b051b8a 0x36634e87950ed6 0x4f40558d410e7e 0x253c10d41018e76)) (q (w 0x17641f28373176e 0x146457d826d04e2 0x115e7eb8a928427 0x2ac2435cc7114ad) (w 0x30e24a7cac5182e 0x272e5448a9305c6 0x197260bcd8f1749 0x3da46c88c170426))) (q (q (w 0x4f4080873b0156 0x17d403142138e7e 0x15b45448a871516 0x330448189070c7e) (w 0x1246634063842e 0x330448487df00c6 0x2e941bb8903136e 0x18e5898d43042e)) (q (w 0x298450f8ea30585 0x1cec0318f688587 0x4f410987970202 0x29ac1fd891e80c7) (w 0x247e6a48cb48cbb 0x137a031c73f00c5 0x1246e84ba58a92 0x272c7eb8baf03a2)))) (q (q (q (w 0x167436b49cb9512 0x31644e582ff03a2 0x3dfc10b8cc11212 0x1f7a60bc36f1626) (w 0x305c51e856d05b6 0x33044848c591396 0x2c4c7bf82171206 0x2fec43549cb86de)) (q (w 0x3da439f836f1396 0x2ac28c876700c6 0x84c3cb81010e76 0x36c7444063827a) (w 0x301c60d893f14e6 0x298450f8a370586 0x19e2109c83d136e 0x300c11c84e107de))) (q (q (w 0x1d9c3b282b908aa 0x3b842ec85db0a32 0xddc39f804917ea 0x29942fa8c048473) (w 0x349215cc2d5123e 0x4040558f690472 0x8e639d813d00c6 0x2c1433a80831d25)) (q (w 0xbfc0628263039e 0x14643b387650602 0x8e47718f6906de 0x18c080873b027a) (w 0x222c80e4063998e 0x4f6159844e8203 0x3eca11cc5f519b5 0x1dda161c6cd03ce))))) (q (q (q (q (w 0x2ba21f7c4030daa 0xdc473f444f8d82 0xb544458ca690d7 0x39e13980e6923f) (w 0x12a206fc48901bd 0x14346c044a98b12 0x272e0458edc927f 0xe1a56cc2e715b1)) (q (w 0x1e4c26d43878a1a 0x30162228d7e89b7 0x90a4bcc38312f1 0x18b4625424385aa) (w 0x16be37985ae982f 0x3d5260dc2d51cdd 0x1a48334c1f8c36 0x10e63c684389873))) (q (q (w 0x3bf22aac6050aa9 0x1da47964c4b80d2 0x31c60098ddc8ed3 0x2f1a65ac33d1f1d) (w 0x39c5db4bc78126 0x238668c88e0976f 0x212a09ccf0f0271 0x9c5af484b85aa)) (q (w 0x33064c28f4296bf 0xc4407280e31ec5 0x305e37f8c169a4b 0x3d426a0c56f0b91) (w 0x1a9467b4d4986d6 0xf7e1ef8de29aff 0x4e23b4c7690ad5 0xb9c4254139802a)))) (q (q (q (w 0x36063b68fd09097 0x1a326c8c0491ead 0x71c5a0468d8da2 0x18c56746938d26) (w 0x29842c08a929b47 0x15b448f4db98bd6 0x247e6a1873b1b72 0x29cc06c82e31965)) (q (w 0x1843298bf50e7e 0x2e226dcc79505ce 0x3da45498db918b6 0x2a4453085eb0e76) (w 0xd845554db9923e 0x194c06c8d5086c3 0x1843ca873f12f2 0x36616a82e706c2))) (q (q (w 0xd865378bc11595 0xd843ca8bf51b89 0x1cec030865301b2 0x36e448f85eb05ce) (w 0x354a06ccd431b46 0xca463d82f7037e 0x1efc39f821286c3 0x3fec6af8909121e)) (q (w 0x298439d8a9307f6 0x2782109c5eb05ce 0x1674504491f867e 0x4c00888a09783) (w 0x1afc15c48a1801e 0xae61738dad0cba 0x18240c081770abd 0x5de02486570a9e))))))) (q (q (q (q (q (q (w 0x18415c8181998e 0x36410982e70e76 0x364a06ccd431b46 0x3da4663821386ea) (w 0x195c1b98e8e8573 0x400c3128baf16fa 0x3b8457d8a8b0cfa 0x242462c8c6d05ce)) (q (w 0x2a4c54686bf0ee2 0x2a4c6038a731196 0x153e39d82b90bd6 0x3da4173818100c1) (w 0x22f452d41818e76 0x153c0c088b68abf 0x29e206ccda301b2 0x241c5c4418197ea))) (q (q (w 0x36606c892a8a9f 0x36432ec6131255 0x297c5c48a8281b3 0x232e0188754916f) (w 0x218c483859f116d 0x194c6c748b78ada 0x18c63188c3a9aa3 0x2b3a47bc37311ed)) (q (w 0x342454340d981b2 0x3da40bb85e49a13 0x17ac7758c0714e6 0x298454983fb151a) (w 0x1cec68481570e7e 0x301e03180d9143e 0x5dc45b4d098b3a 0x342451d8f6905b6)))) (q (q (q (w 0x18c603873b0bd6 0x3bd416d8c32916f 0x2ab45328a3b1412 0x18c2f588b71a12) (w 0x24ac6a1873f0e76 0x340a031c92b0c26 0x84c7b448b79dc2 0x57c3cd8bbc980f)) (q (w 0x2ef445b877e977b 0x34f445b8d470e76 0x2b3c03180d91256 0x87c14781fe80c7) (w 0x3a345d240d98446 0x24ae16d8d328eff 0x24aa5d2c0451489 0x184c75b4bbd8c26))) (q (q (w 0x2a4c64e8be09867 0x2a1c5308a91146e 0x34265f48c149a07 0x2fca675c2d319d5) (w 0x1dd43b883f50d6a 0x29946758dbe9a67 0x1e0c2b686130b3a 0x357e41883609aa7)) (q (w 0x354c39d873f1a05 0x752681cd3d1a8e 0x7560318d030f2a 0x2b94589859d06fd) (w 0x16bc281867a86ff 0x2322d7c6f3048a 0x181c23b8d038a06 0x11de097906b010e))))) (q (q (q (q (w 0x16be2d781311a55 0xdfa695c43308ed 0x363e0ea8d538e76 0x19346d1cbf51ed1) (w 0x2a2c66886b714e6 0x368c4ae4db998b2 0x36e432688d10e06 0x2a245468a8b0d6e)) (q (w 0xa9c382464d8f16 0x25762ce864c854f 0x12d4259850b09e1 0x233c63e84590e0e) (w 0xb5c16c8b471172 0x21c466288a3173a 0x35946d18a09055e 0x2a9c04b8aa50ada))) (q (q (w 0x2574551893d1306 0x193465f864d0f16 0x2e4c33e81d50b7e 0x363c031878b1772) (w 0x324466844f19a7a 0x374a285c6b70aba 0xca4692464d9dd2 0x12cc6e982d30802)) (q (w 0x20f462c8bb50792 0x26e449a864d1212 0x1afc2fa861314c2 0x2a245438a93151a) (w 0x1674326c1d509e2 0x1f7c1698dbe8e0f 0x36fa45cc6130ada 0x22e44848d810802)))) (q (q (q (w 0x7542788707155a 0x75632687830c9a 0x34f40ea8cbf0c99 0x13c616987de83ab) (w 0xb4c194863119d5 0x12cc23e86368c63 0x1936259900e88fb 0x1462383c8eb0495)) (q (w 0x3cec67748b983a2 0x24d645c81d304e2 0x24d44aec74f05fd 0x3a2a49ac3d71dc6) (w 0x140c7b78347181e 0x5bc1804347872a 0x377c2e8839309f6 0x13ec707416f8262))) (q (q (w 0x3694304899502fa 0x41741ca816502de 0x18c1b681d1068e 0x9bc79d839a82cb) (w 0x5940e9847f04e2 0x36944ca416580c6 0x417409883950ba2 0x383c1e984fb068e)) (q (w 0x32438b806a82df 0xd1c04480810df6 0xe7411f82450882 0xc141b785e90742) (w 0x24d40b2816f05fe 0x32603181d50e7e 0xfa48158f3b1189 0x385c78e83a10252)))))) (q (q (q (q (q (w 0x596123801507ae 0x7340e783951189 0x18c0ea80c902ca 0x5be0738d0c82cb) (w 0x7f414d829d0d59 0x3bdc0db816f0e7e 0x754064824702ca 0x195c16840c980c6)) (q (w 0x3f8c23b416586da 0x3220b7c5af0022 0x19c40c40c98e76 0xa6e00984411ada) (w 0x23e425f81771ed1 0x2340be8e0f0a4a 0x324031829b0112 0x3d720bbc50303aa))) (q (q (w 0x23520bec6df048a 0x3240be873f02ee 0x2ca0bbc06303aa 0x339a14dc0c501d2) (w 0x1104007839d01ce 0xa6c7b443478262 0x1cfc0bb8131068e 0x18c0ea80c902fa)) (q (w 0x28ec5cc8a0882ef 0x16745898aa314ca 0x28dc5cc8a04868f 0xd1c5448a611526) (w 0x74c2218f5f0d6a 0x32439f81571376 0x383a0bbc17703aa 0x4409783a1050e)))) (q (q (q (w 0x91c0be8f5d0dba 0x5f439d817682fb 0x32603181d50192 0x18c1eb88b91a19) (w 0x5f610b877682ef 0x1674551871d154d 0x3240bb873f08ae 0x3144504417783aa)) (q (w 0xdfa143caa7154a 0xb7c3d7417782ee 0x5de39d8176868f 0x100436486851d39) (w 0x2ab45528a3b1556 0x32439f859d14ca 0xe4e0ea817702ae 0x2ad47c686851d89))) (q (q (w 0x299c55b8aaf147a 0x5dc0ab80c90726 0x3ad21c9c73f03aa 0xb8c5458a910bea) (w 0xe4c5448a871526 0x5dc0ab80c90e76 0x17d483c40c983aa 0x324770837e82af)) (q (w 0x17944e341778e76 0x2a2412e8a8b1526 0x9b404d81770b3a 0x18c3cb8afb0a32) (w 0x2fd40ce41d58192 0x2edc53b8473083a 0x2a1c43e859f06e6 0x1464136809b03aa))))) (q (q (q (q (w 0x1e5c57d83d10bb6 0xdfc0bb80c900c6 0x22dc1bf40638e76 0x18e39d80c900c6) (w 0x18e03182b90191 0x12b204dc40d0eb9 0x9cc1f940c98a4e 0x7566468fa882ef)) (q (w 0x299c5008f7514d1 0x5f466d90728573 0x29020bec17d20de 0x3032171ca3f0cfe) (w 0xcc44fd43938652 0x335c50543958652 0x2ecc5338aaf1562 0x24244858c591972))) (q (q (w 0x17420bec21702fa 0xf416843f39d56 0x327c306877688af 0x24ec7f044779f06) (w 0x2e6451844ad8622 0x295a2f4ca4913fe 0x147c06a4609964a 0x1dd238bc4df09ba)) (q (w 0x289a38ed08d20de 0xa4c166487d8d0a 0xe82149c7310e4e 0x2c8c522485390a6) (w 0x22de52d8a6f1426 0x2b2c45b8c5d1321 0x22e60f98220916f 0x7fc11042c18582)))) (q (q (q (w 0x6c477f839a918b 0x12443582210056 0x24d6644875891ab 0x28945178ec31459) (w 0x128c7268f92932b 0x2ad45658a13148a 0x21c0448d029377 0x377c8358080938f)) (q (w 0x26a4e3c9c7025e 0xe82530c2d30652 0x1144f94a8781ce 0x334c5174afb93de) (w 0xaec3e84b25957e 0x295c0228a5a8577 0x2e4e0188a2e8fa3 0x5de13381770741))) (q (q (w 0x75a5dbc36d0ea9 0x9143564bb984e2 0x1e463c88774981b 0x19aa607c2d31a61) (w 0x2bec4fb4c898c36 0x327e2a484d69923 0x39f21e3c3c714f1 0x247a65fc65706ee)) (q (w 0xf64655491f980a 0x32ae11d83a087b3 0x19d21ecc13107b1 0x27e2669c23f0d42) (w 0x335e5178a4719e6 0xe8a673c73d00c5 0x32343b847078e0e 0x33ae41e8392991b)))))))) (q (q (q (q (q (q (q (w 0x13f2681c52101a9 0x3a7a27ec5d1029e 0x399460c4d0d8a06 0x12c40f1833701c2) (w 0x359681e8a529a7b 0x297c5008d3d1465 0x16ea6c7ca6713ca 0x9c45e645bb86da)) (q (w 0x16a45324bcd81ce 0x2e5c5164da593ca 0x29bc5558a4513ee 0x16a44f14b9794b6) (w 0x23ec09f8d5e9b73 0xeb4734892508f6 0x31c2c54d5f8652 0x37162d489e49b7f))) (q (q (w 0x279a37cc6f91dcd 0x6fc3194dd18b52 0x2c2635b8b089ba7 0x2d2a6eac40d15e1) (w 0x184c1698c19038a 0x375e0aa819e9697 0x37760078013004d 0x2e120b0c6f102c1)) (q (w 0x16a45534ddf98da 0xca42064de193e6 0x10361de8af105a6 0x378e30286070025) (w 0x1c5a6f2c67d1d2d 0x375c71147d58faa 0xb4c1de8dd49baf 0xf4c13183a09bab)))) (q (q (q (w 0x64422643d3a066 0xfcc0338e989c0b 0x28c2033c10f0a0e 0x1a14563450792b6) (w 0x664498495b9576 0x384639d8fba9263 0x3022624cbff1891 0x1c842d94c098862)) (q (w 0x289a2d9ca45145a 0x2942624cc4917fe 0x1a6c51549139226 0x2b1c5088a591486) (w 0x27fc6938a188d37 0x3fc21dcc3b91492 0x38765cf8b750632 0xb14234821104e9))) (q (q (w 0x9d609683f28423 0x38a651688a51425 0x441208fe30735 0x29ec67d8a0c8483) (w 0x3441834cfb955e 0x9841358e369c5b 0x8ac2e885410e56 0x88a115c13107b2)) (q (w 0x2842717c2c703a2 0x290c27a8c1d0c06 0x1e2437385908c07 0x1cec3c984db083e) (w 0x38de1d282408b23 0x38f633b82610e55 0x323a1c6c7370719 0x334c7834e4d8f1e))))) (q (q (q (q (w 0x25b2732c6db1cc7 0x21433b80cb0132 0x1454045850109fa 0x25b66598a4a89fb) (w 0x388a737c0691e0d 0x40b222fc45f08ca 0x2dd41dc4e759bc6 0x1364024865a8773)) (q (w 0x12ec2464e7d89ae 0x16e02d8ab4891b 0x374e30a8dd30e31 0x34847bd8c9b1ef1) (w 0x1d647274e7f9fbe 0x239c4768b75163e 0x3a040da874a9d03 0x1384257864f11de))) (q (q (w 0x24bc73f804909b2 0x6d64a187431fbe 0x1247bd8e311c51 0x1d044818e1f1286) (w 0x1cec0da848f0036 0x18142e980d51c22 0x6d62ea8fdf0d56 0x4052740cde31d59)) (q (w 0x3a2e0da8e898e76 0x2e745ba87591f6d 0xc9c3a588e71d1f 0x162404181cf0606) (w 0x3844745848f0942 0x17540da8fdf1e0e 0x3a3e7ef8e8e9d17 0x3c042478327122a)))) (q (q (q (w 0x2cc3a18d0715b6 0x174c6048e8b0196 0x39d40da85d50b9a 0x24fa0dac6070c0a) (w 0x219248acc2b1676 0x48423e849d1ba6 0x2acc3f686250d6e 0x19fc30a8993129a)) (q (w 0x4863a083b31582 0x11f639d8c091365 0x32e423e812114b1 0x23f447a8c6d18b2) (w 0x17545638bff11f6 0x2aa470884c30afe 0x1cec0da8a2b1576 0x17547188ac68243))) (q (q (w 0x4823f6c48f08fb 0x2b0430a87ed1d12 0x48639d81b51576 0x2b0c51483b314ad) (w 0x378c0088b5e836b 0x393a49fc6070c0a 0x3f7c7148ab50b32 0x6e45ea45999206)) (q (w 0x1664197840897ab 0x1892204ca2d148a 0x2e543a58ad317aa 0x10245f2859998da) (w 0x3544818fdf0d56 0x175c2e985d50116 0x2f563a087431c22 0x29142ab832f16b1)))))) (q (q (q (q (q (w 0x1adc5168fdf0812 0x1d0c5618ab5157a 0x4bc0468eac8813 0x10cc57e408d8b9e) (w 0x2342e88e0b07e6 0x39f257ec5d30242 0x1e925acc5510a8e 0x2f963c4839b079a)) (q (w 0x239c5ba8af1049d 0x2f9420f8ad30e96 0x2d64577892f0476 0x10247ef8f0715fa) (w 0x1cec70881210baa 0x31c3a08bd50e86 0x8ee39d89430b16 0x2b0c5168fe91489))) (q (q (w 0x38dc3b1424f957a 0x16641ec88fb0106 0x2bf2204c08b010e 0x348a2ccc12107b2) (w 0x1dfc2e84aef9636 0x2bbc0248d911eb2 0x93c20485990112 0x123c7ef85d30bae)) (q (w 0x240c2c48e110942 0x8ec355801b0e82 0x40e211dc1210baa 0x8ec4a14409825e) (w 0x23aa11dc73b0e86 0x2cd22ccc433025e 0x38c447e88bf122a 0x15643bfc615195a)))) (q (q (q (w 0x1adc60088cf0e06 0x175456387411566 0x2aec5608aa90cfe 0x1cec2bf85bf0476) (w 0x2d7a11dce110986 0x10c42a948eb8026 0x2bbe744823a8aa7 0x40cc09881cf128d)) (q (w 0x1294783858907a6 0x8ec7088aef0942 0x2b043f68aee8477 0x8ee39d904b0476) (w 0xa43f6c371114d 0x1d0c3c48e7f0f4a 0x3a7c81b84cf02e2 0x1cec3a085d51c22))) (q (q (w 0x8ec090810f0ba2 0x1e94057858a8f4b 0xfca3d2c1210ba2 0x135c245c5490916) (w 0x2ac3d28e8d0b9e 0x8ec0908e110e82 0x2c24296877e8243 0x1d0455986b708b2)) (q (w 0x3d141d988fd117e 0x2b045158ac714b2 0x17547ef81211576 0x130c39d857f0b7e) (w 0x244a090c23b1c22 0x93c3a08cc10b4e 0x4847ef848f0e86 0x3d12127c23b0baa))))) (q (q (q (q (w 0x185433f85d51976 0x123c1278abb1582 0x48611d873b0242 0x2af456184591569) (w 0x14b67448120849f 0x239c3a589711285 0x12942ea848f1d1e 0x3844296823b0242)) (q (w 0x240c23e41218e76 0x2b04296848f0e82 0x277a090c73b0242 0x1ea077c0ef1da2) (w 0x31c49f807b8de6 0x174c0908e110b16 0x2b645698a2a8477 0x8ee11d8e5888fb))) (q (q (w 0x1302296c4c109ad 0x162c26b80c71a1a 0x86a2a4c0ab1c22 0x1524014477f86fa) (w 0x48404580870b5e 0x152400b852c8a93 0x22c2d780d50156 0x4843a085d31c22)) (q (w 0x5bc69588ea8a93 0x1e960908e1102c2 0x23ba34dc69b1581 0x1a6c69188ed1166) (w 0x7ec47983250d6a 0x130400c85030f0e 0x3f40248105095e 0x2ac06a8e1f09ae)))) (q (q (q (w 0x2242808e9e81fb 0x1cec2c587a501fa 0x17542e98f071c22 0x8ec2a481210e82) (w 0x34ac00740298052 0x36fc4a140fd82c2 0xa639d8029020b 0xa211dcbb31569)) (q (w 0x39c77d40299d12 0x5bc4a389b28a93 0x2fb23c3c6050b5e 0x3a5c10c8b19064e) (w 0x251c477801103da 0x2acc3208e968f4b 0x19065158a59158e 0x19f4138826d0f4a))) (q (q (w 0x181400d84d50cb6 0x1d042ea87870c0e 0x1cec090848f0942 0xa425285d700d6) (w 0x3a5c02d465b9c22 0x19f44738b9d16ea 0x1d0c34d8cf51a46 0x1f5401380490022)) (q (w 0x175c035865b0f4b 0x1e1c3038605094a 0x384425087410baa 0x1cec0908029091e) (w 0x181403d80108cb7 0x196c72c47878c0e 0x16bc0b78dba8cb7 0x5bc05587a482df))))))) (q (q (q (q (q (q (w 0x1d04250848f0242 0x1ac39d85d50cb6 0x384401484a50bae 0x379428a416f9cb2) (w 0x1c845e28a0e8f4b 0x184c8268627038a 0x16c3d286b50e43 0x23b45ce8b75163e)) (q (w 0x12434d8d2311ce 0x123c2eb87d500d6 0x19023d2c0ab094a 0x19065608ac70d1e) (w 0x196c3a0873b0f49 0x2043a185d51a56 0x384401484a102de 0x58439d89430242))) (q (q (w 0x1ec007416f8242 0x484302816f0c0e 0xc4c2838a4480f7 0x239c4728b9f15f2) (w 0x1a6c690874b136e 0x29147348a308a0f 0x23b447e874b065e 0x6c2b8867d1632)) (q (w 0x141c2d38ef48ae3 0x184c2b88e1f0092 0x123c320892f11de 0x15c62d780fc8a0f) (w 0x173c05980db0a0d 0x1d040b78571018e 0x24743a1808b01aa 0x1bcc25285d50e76)))) (q (q (q (w 0x141e70880290242 0x250a2d7ccf51e0d 0x39da283c73b0a0e 0x3c2e7865b81d2) (w 0x12940908399123a 0x12942eb806b1c22 0xa40b789431c22 0x141e28385d50e76)) (q (w 0x2dd458f872100b5 0x348c47388ed173a 0x16c024894280b7 0x141c35a86f10faa) (w 0x5bc2b886410156 0x123c70885d50242 0x1cec014807b0e82 0x1e1c041405b8e86))) (q (q (w 0x48470880290942 0x1ec75689b280f7 0x384401484a10e76 0x346a03dc6070c0a) (w 0x2ae78385cb0a92 0x5be139827118ed 0x32c00786f30155 0x484302860700f6)) (q (w 0x2f34359407b80b6 0x21c379808301e2 0x128425285d502c2 0x361a055c1211c22) (w 0x48425081611d5a 0x16c055873b1c22 0x39ac4a140f18052 0x3c1c11e81cf1f6a))))) (q (q (q (q (w 0x48405580f10102 0xa43a0805b0942 0x1aca055c73b1c22 0x17542d780f182de) (w 0x129402d80ab0242 0x3c1a0b0ce110052 0x5be00786f109fa 0x5bc096829b1285)) (q (w 0x17542b880f102c2 0x129402d807b0156 0x484708873b0052 0x41c460085b28053) (w 0x35f202dcd7d11ce 0x23ba03dce1d11ce 0x256c49240ab971e 0xa82078ca2b158e))) (q (q (w 0x76410e802b0f0a 0x12426e84af0156 0x422090cad300f6 0xb020b0cd9106f6) (w 0x250a0b7c35f0092 0xaf437487430242 0x30746af41218e82 0x5bc4a1429b85aa)) (q (w 0x284441e829b1486 0x15dc2bc8de911f6 0x2acc5ff82d50202 0x2964563895b14da) (w 0x25344c98abb1456 0x17542bf8c090242 0x240c39d80a11e0e 0x40670880290e82)))) (q (q (q (w 0x11bc68781030b15 0x109c39480e708d6 0x1d0405081010f26 0x1cec2eb8f07057a) (w 0x26ca080c0290dd2 0x181439d81011d02 0x1241bd41018c0e 0x4864b28109020e)) (q (w 0x7e621a81f90541 0x250a14dc4312109 0x38a2090c8410242 0x2aca160cd2315ce) (w 0x2b1c5218a111ade 0x19f41608a2b14b2 0x41f405089030e52 0x4843a08793084e))) (q (q (w 0xaf411a81f90536 0x175c78385cd0b12 0xa42ea86e90106 0x384408084a10e76) (w 0x181c302873b2086 0x3e22090ce890203 0x1cac420896509a6 0x152481181f90036)) (q (w 0x3c1c15e81cf046a 0x1ba404185890bae 0x128408080290e76 0x410c7088121094a) (w 0x6e30386050e76 0x40600d873b0209 0x2842082c3b911cd 0x29645368ab31bd2)))))) (q (q (q (q (q (w 0x4143a541219456 0x240c33e81211c52 0xc9c1bd87450e56 0x4246c884d509a6) (w 0x129403582bd020e 0x28632480a0820b 0x7d4084c0490439 0x9c4266872a83f3)) (q (w 0xaf40fa81f90c8a 0x2b1c0ca8a6c83f3 0x1ec5088a2b14b2 0xfdc62b419583f2) (w 0x29645638a6d1486 0x388c1938fc91456 0x1cbc39484d30cfa 0x1d0c08280db0efa))) (q (q (w 0x1cec05081951206 0x1624708848f0dd2 0x302478382bd0202 0x6c3028607001e) (w 0x175c42080290baa 0x343a082c73b1286 0x11bc23580b301fe 0x1e4c213872901ce)) (q (w 0x17342c482bd020a 0x384405085d71e0e 0x6c00786e90e76 0x40401486050c0e) (w 0x15243be872881ff 0x1ba40508f07057a 0x38443028607001e 0x3fc065873b0052)))) (q (q (q (w 0x256c090401b8036 0x137425780aa81ff 0x16e569805b0092 0x29b45218ad91ba9) (w 0x2ae5158ac712b6 0x250c2c580b500b6 0xa840ec8553074a 0x1d042188743046e)) (q (w 0x1cec70880a10baa 0xaf400d84db0dd2 0x3fa02dc0291e0e 0x2c9c4a1407b80f6) (w 0x1d0426d85d500f6 0x3a7c2eb81330916 0x284043801b00b6 0x3fe39d8e110052))) (q (q (w 0x250c080c19f02c1 0x2c41f98fbf020b 0x16c3a180ff002e 0x22c04384db0bae) (w 0x1cec014801b1c22 0x2c62b28c9e80b7 0x3fe09784331c15 0x4c6c3808d07e5)) (q (w 0x1d2c5bb8c48811b 0x2b6405a80ab208e 0x3d449780490202 0x1754046856509c2) (w 0x28402d87430bae 0x6c0148e110e76 0x4c405885d0811b 0x3fc046412187b2))))) (q (q (q (q (w 0xa405085d30242 0x23600d873b1c22 0x48601481211c21 0x23639d808d1285) (w 0x4c6ee803f09b9 0x3c1c1e685990482 0x107c09087890dce 0xa4050808d0f26)) (q (w 0x16c00d873b1c22 0x2c46df8e9e811b 0x2c67088029128a 0x23ec41882f9125d) (w 0xc9c0dc90470632 0x2d4110821d0156 0x130400c858b03fe 0x26dc02d8e110142))) (q (q (w 0x1754046807b058e 0x2ae0148f070e76 0x2aa090c48b0ba1 0x1d0403d8b270092) (w 0x2842ea80b10112 0x16c00d873b0052 0x38442e985d7011a 0x371c6fd40ab8e86)) (q (w 0x2b1c53689f51342 0x2c65548a2b14b2 0x2512055c0ab1cb1 0x2fbc4a2413384ea) (w 0x175c78385d30592 0xa43c98e1116f6 0x41c4342904682c3 0xdc41d280f10582)))) (q (q (q (w 0x11c423780b5064e 0x240c4db81990b16 0xb244a284291286 0x1b9c2eb8f070ba6) (w 0x1e4c3a181610dc2 0x175402d808d0156 0x1cec70880290142 0x5dc115405b8036)) (q (w 0xa42ea8f5901ea 0x162407f81050e86 0x2843a185d71e0e 0x129439d80290036) (w 0x41a046ce1100b6 0xfcc033810102e2 0x40428884de8157 0x12405580890aca))) (q (q (w 0x17543a0874300f6 0x6c39d80290142 0x2342c48e110942 0x1ee72c805b0bae) (w 0x237437384090ba1 0x136c2c8841f0f12 0x1ac2046c0290f26 0x15945f787270592)) (q (w 0x2ae3c98b3f0fd6 0x250a078c83b1cad 0x9341378fb506e2 0x2042388f3508de) (w 0x1c8c21b81331f3e 0x175c78382c917de 0x1e4c04680ab0ba2 0x1284252807b09b6))))))))) (q (q (q (q (q (q (q (q (w 0xa405085d500b6 0x16e00d873b1c22 0x1ee02d8adb1cb1 0xe04013803b020d) (w 0x7440e78131033e 0x40cc1e985990602 0xee39d8e0f0e86 0x152415e84d30e55)) (q (w 0x175c0cf8945020e 0x19c2c485d31e0e 0x93418240678942 0x20472d81cf0636) (w 0x21c3a0812d02e2 0xa405083f300ce 0x12842c4803b0e76 0x3c1c2e98e1100f6))) (q (q (w 0x19e00d805b0bae 0x15942a48bf90e55 0x1cec01480a100ce 0x3c1c708807b0b12) (w 0x180c536406780b6 0x20f45ca874b14b2 0xc9c274831911f6 0x43c21b8be71cb6)) (q (w 0x2cfc37486e70ba2 0xa42ea80670dc2 0x12842c4803b0e76 0x3c1c2e98e1100f6) (w 0x250c00d805b0bae 0x11ba033c7430e76 0x2fbc0998437206e 0x17442eb8f070592)))) (q (q (q (w 0x12940468f210156 0x136c3c9807b0942 0x28400d805b00ce 0xa42ea8e110e76) (w 0x11bc081846a8037 0x19e5878b5280b7 0x19a03dc2c90e51 0xa400d85d30bae)) (q (w 0x23681c8d8680cf 0x212a055ce650051 0x1fc7738e87044a 0x1d0c2aa86750df2) (w 0x3fe01486db0baa 0x4062b285011c79 0x2ac2eb8b0f01fd 0x3fe00d802900ce))) (q (q (w 0x196c1be821b1879 0x9843a588e716ea 0x19d40ff8ad30132 0xfdc05841038e86) (w 0x29643a1865b1486 0x4943a0810314da 0x175405580ff0102 0x1cec70880a10ba6)) (q (w 0x2c3c28a82a900ce 0xa400d86db0bae 0x162426e40ab9e0e 0x3f401d8ddd007e) (w 0x19c2e985d51a56 0x2c3c08085150552 0x1cec0508f070bae 0x3844014801b0db6))))) (q (q (q (q (w 0x19c046403b8156 0x3c1c2eb8b0f0202 0x6c36d873b0142 0x31da058ce110052) (w 0x2041f886750132 0x1754055803b0162 0x2c3c28a82a900ce 0xa400d86db0bae)) (q (w 0x1e4c03d403b9e0e 0x175c7838b0f0076 0x1b6c708873b0142 0x282200dc0290036) (w 0xa65528a2310e2 0x2b3a01dc33515a9 0xfdc532401b8036 0x6a033ca511476))) (q (q (w 0x126453f401b8e76 0x2660f38cca80f7 0x28615686830e09 0x21ac055c1b103fd) (w 0x26636180988163 0x213a07ec4432055 0x2e5481840ff8332 0x28041a789e48203)) (q (w 0x3c00888b08207 0x4c62341058026 0x49616f87a6821f 0x4b6136827308dd) (w 0x4ce350894b0e51 0x2a3a0b0c33313e9 0x200c470407b80f6 0x65635c8e1482ef)))) (q (q (q (w 0x7e652c8c1b1455 0x8ae4cc883d1e4d 0x8d64c88be92039 0x27e441e885b1a09) (w 0x27e211bca2f19ae 0xdb45c942418b52 0xf843cb876a849b 0x9d62b78aa084e7)) (q (w 0xcc40f18b2d18c5 0xa34148839a8537 0xda468a4291859a 0x130400b80f48543) (w 0x22c14e85230e2e 0x137a154c32303fe 0x7d4321803d0ac6 0x119408580490552))) (q (q (w 0xc043dd80490332 0xdc4181820f039a 0x22ea154c3711176 0xc04154822108c2) (w 0x87a154c3710092 0xab607a81cd03de 0xaf67908f4f00d5 0x137c26e819b0a3e)) (q (w 0xb061b880491176 0xafc11089cf08d1 0x7fa18cc08b010e 0xc641108469063a) (w 0x7d415f82208633 0x3c8422d806a83eb 0x33426f84dd0a3e 0x66404088bb0976)))))) (q (q (q (q (q (w 0x12475c80e902fe 0x3d2074c64f06e2 0x12f416080c50e8a 0x193c0fa80e913a6) (w 0xc62074c3710092 0x127c790806b058a 0xafc45c42c1815a 0x137425c89d301ea)) (q (w 0x3ec15680ad0582 0xdc402480c5019a 0x2b3a056c2a901d2 0x148403540fb9aa6) (w 0x22470f80d903a2 0x33407480ed0092 0xdc405681991176 0xaa400c8e848553))) (q (q (w 0x2b404481991cb6 0x3dca056c0e90092 0x2b2074c1cd07c2 0x6c02c40ad91a6) (w 0x162c29287ba80b3 0x2aea056c0ad01a2 0xaa65608ab3160e 0x334156c19b1175)) (q (w 0x14a42f142c186e2 0x127c29084d88633 0xb14469886a8637 0x7418d806b03a2) (w 0x31406882c101d2 0x1241b880ad0216 0x16c3cb8ace8637 0x12e400982bf07c2)))) (q (q (q (w 0xb04074801d0332 0xdc408580c501a2 0x16e05687ed0092 0x16c4e78cbf159d) (w 0x66425c8013057e 0xb04074801d0fda 0xdc408580c501a2 0x16e18d80ad0092)) (q (w 0x3a60e689c30021 0xdc408580d1159d 0x231215fc0ad0092 0x2fd422f84671e3a) (w 0x12415f86570e7e 0x2b43f6819906e2 0xb1443542bf8116 0x137c2b1806b03a2))) (q (q (w 0xb04024864f097a 0x159c07d42bf857e 0x387c06c81d100d6 0xfc25d80131aae) (w 0x16c15f819901d2 0x42c06282c101a2 0x2b43f6804906e2 0xdc408580d111a6)) (q (w 0x1aa02dc0ad0092 0x137438b851f1c5e 0x3a0a074c8d31c3e 0x34432781f50026) (w 0x66402483710216 0x16c15f80ad0fda 0x34415f805b01d2 0xdc4024810b0582))))) (q (q (q (q (w 0x2c4110405b815a 0x75a056c3710092 0xdc41ad886b03e2 0x2c6024805b0596) (w 0x98c13789510421 0xf40cc80b104e2 0x7d4165835b10d6 0x75a01ec04906e2)) (q (w 0x2c6110821f058a 0x137c4a884bb1e65 0x3a6024837103ea 0x3c9207dc7670f85) (w 0x8463b081d781ce 0x2a9c5518c6b1559 0x7143478cb0857f 0xc6e261901e8583))) (q (q (w 0x51a18ecc551541 0x1e9c3eb8113030e 0x1b0415888231042 0x157465c87030e1a) (w 0x1d8c55688fd11fe 0x12444ec899b12aa 0x353c0df82f305e2 0x2e143498e970132)) (q (w 0xcac39e8ab70c26 0x2b2c3478c5918da 0x208c637870c8227 0x162c05a82f7078a) (w 0x353c2478aad0aba 0x2f7c3498e970132 0x44c39e8ab70c26 0x20c463689d912aa)))) (q (q (q (w 0x1a3c169831b18b2 0x12c44be41139596 0x2b1439e8d01156e 0xc2462c8a710226) (w 0x86c1638f068227 0x194c612831d03b2 0x184c0dc81c5142a 0xca41de8ab705ea)) (q (w 0x20c401881130e7a 0xb4c56584c318b2 0xc241738b952052 0x44e5fd806a8063) (w 0x27845198dfd1461 0x294a0a3ca3b142e 0x2b2a0c3ca57176a 0x29c45178a471c76))) (q (q (w 0x1004675890885e7 0x129456d432397ba 0x128c3b843339c1e 0x15b466643359596) (w 0x28e42008a6286b7 0xdf65c38aca86f7 0x18321c0cd111489 0xe6c1dccdb512f2)) (q (w 0x5ec6ce43cd87ea 0x29121ecc3a10736 0x27aa204ca331c36 0x307452844358b52) (w 0x10de5328a3b13da 0x2a7a221c3f50739 0x27c222fcacb0be2 0xe9464644618b52))))))) (q (q (q (q (q (q (w 0x119e03285e688cb 0x1aa238ccb11685 0x1afc67f448b8a36 0x291c00d8a388933) (w 0x13ca24fc5f50bda 0x28c6a089c50a6e 0x6c4ec4005800a 0x402c03540a3937a)) (q (w 0x39c0ad85250912 0x13b436586688913 0x12ee2a884de8947 0xc0c292815b15a1) (w 0xdbc0688dbf0f86 0x383c0e688b6899b 0x129446c87c30606 0x2ad41b780d10942))) (q (q (w 0x3442c584cd0e7a 0x28b402b8f94899b 0x42c0b98dd680af 0x123c02b80491176) (w 0x15a26ac73d0b16 0x2a04266848f0e7a 0x162c56585f50b4a 0x2a0426684d506ee)) (q (w 0x351c8238ac70b4a 0x15e56585f5207e 0x29bc5658dc11489 0x29bc1948a130016) (w 0x2e5228a2d05a6 0x1c9476b80ab0445 0x375c04480871c3e 0x2fd41bb87a10157)))) (q (q (q (w 0x1cf400580490cae 0x2a042668057016a 0x351c82385a5158e 0x2e81f8acb0bea) (w 0x1245fa83770155 0x2e0058aaa80af 0x34a2055c79919f9 0x2d52266c065047e)) (q (w 0x167440544d5966e 0x44009800f11be 0x13a682b8f3689b7 0x3c013865708ad) (w 0x1c5a22bc0130022 0x4c007803f004e 0x13a44d644fd8022 0x115c223873f0e76))) (q (q (w 0x1cf473d86ff088a 0x15d46624457811a 0x215408289ad05a6 0x1754647873f00fe) (w 0x1cec6388797003a 0x115c32b8e79088e 0x44007873d09fa 0x1bfc04684db0026)) (q (w 0x9c3a88716803b 0x44009800f007e 0x7637f801d011a 0x41645085a51015) (w 0x16a4405401d803a 0x42c0a8819e88af 0x3c01389d3021a 0x115c44a80130022))))) (q (q (q (q (w 0x5ac39e8e7a82a3 0x440078039005e 0x2e045f8808d0026 0x228432884dd091e) (w 0x111c40585a50bea 0x5441b7837700fe 0x43c01f80271cf2 0x26b422b8895003a)) (q (w 0x3c0088013011a 0x2341098104801f 0x115c44a801d021e 0x3c39d8f368023) (w 0x23439f808d0022 0x46169822a801f 0x4e328873d00ad 0x330a00ec2d516f1))) (q (q (w 0x1dcc60989090e6a 0x14ec31e402783c6 0x39ca017cbc30da6 0x362a01cc33903c6) (w 0x369201fcb5d10be 0x3c6470b407f8f2e 0xdbc3b084b6811b 0x1e5c1eb8a6500fe)) (q (w 0x2361eb808c80ff 0x2140418081001d 0x214c220839c8103 0x1cf437d4083826a) (w 0x2243ca84f90ce6 0x92c1f4808100d6 0x1e2c39f8083010e 0xbfc0d982630f2e)))) (q (q (q (w 0x1d8467380c5011a 0xf5c1b78301019a 0x20c294876a8107 0x314046826300d6) (w 0xbfc1808ce7019a 0x20e1eb836f0ec2 0x3f40ac81b31c01 0x26341338b1100d6)) (q (w 0x2161eb876b0a52 0x312a046c0651c05 0x33c40358d35015e 0x1dac2948015011a) (w 0x1754673410587ae 0x2160828085021f 0x98c04680d71c01 0x257206bc0fd0366))) (q (q (w 0x263406b8b1104c6 0x21404183d7021e 0x3f62ba85c481af 0x241c4308c51140e) (w 0x16a44f941059862 0x19dc1438461020a 0x4ac220808b0a0a 0x98c1e983d90222)) (q (w 0xdb41ab806904e2 0x32c63b83011c02 0x347c7b48017002a 0x2bc61c8e00820b) (w 0x35c00a83d716fe 0x5461208aac815f 0x1fc05783f5020a 0x1e543cb808307ae)))))) (q (q (q (q (q (w 0x2143c5810f01ae 0x216045844080ff 0x1f54044813701e5 0x312c0e787530102) (w 0x382458885df0942 0xc0418285d50b16 0x2d12057c7c300fe 0x253c60b8fd9192a)) (q (w 0x155c3b58cf10cfa 0x382426e89690ea6 0x18b403f836906da 0x1d3426e40d78942) (w 0x2fec138804b0ed6 0x12e458880d705fe 0x2bc06987c30942 0x1c0c57640d78c5a))) (q (q (w 0x242c2f4883d1972 0x18b423b82171212 0x4167ec8ac481e7 0x4140be8ccf01e5) (w 0x3ce316867d0d4a 0x347c079874f0ed5 0xbfc1b485d50b12 0x20478e804b039e)) (q (w 0x32c3e1807f01ae 0x2be31680af1622 0x35470487511c3d 0x35e3168b1100d2) (w 0x12c3b5874d1c3d 0x35c17f8bfb04e2 0x2c4403487c301aa 0x2be39d80af0c5a)))) (q (q (q (w 0x35e5318905140d 0x29f44f98bf5141d 0x4162ba88a881e7 0x1dd209bc55d18e5) (w 0x298a0b5c7710516 0x35520beca710036 0xc6fc82f5028a 0x56c2f34003837e)) (q (w 0x3a9a0d9c58b0a4a 0x984167422b8ade 0x426084877e84cf 0x299c51e8c1d13dd) (w 0x1b8c007428794a6 0xe94221428b8dca 0x110e28d867286af 0x1a7c39585170ce5))) (q (q (w 0x3c8408944478db2 0x14a4089c3651a2a 0x11de35c8ac088af 0xa5c25cc41d001d) (w 0x1bbc00742498492 0x10741cd42978dda 0x10a4213800e89b7 0x13a630e8d72884f)) (q (w 0x162a27ec9630eb1 0x3447908507894a 0xe82288cacf1f36 0x54c0ce451f848e) (w 0x28545918a5c82a7 0x264455b8a71148e 0xcd619a8ab48a47 0x1aa29dcf170739))))) (q (q (q (q (w 0x154e1ce8f2f029e 0x322a2aac5d700c5 0x6044f745718be2 0x60655185b50b62) (w 0x1e5c2c8cbf5198d 0x30ca2cccce70bc2 0x27e435f82d30be2 0x16644f989df13c2)) (q (w 0x55423982cb0302 0x107c20c83730bc6 0x14a41e88f2b07ea 0x1fc3cb873d0ad6) (w 0x9742b78ce70bc2 0x30ca2ccc25d0b6a 0x28ec35f82d31a3e 0x16645568aa71446))) (q (q (w 0x11cc16581810ade 0x10641b985e302aa 0xf4479583f5083e 0x1e5c39e856b0a52) (w 0x339c2f0807f04ba 0x606673825d1a5e 0x9762198431001d 0x77a218c5911ed1)) (q (w 0x340c70f45918d7e 0x388c0a4839c8b33 0x1664044808b0882 0x5261bb86570092) (w 0xe841cd817b0881 0x6040a48cc68b5f 0x10c43b3878b0f2a 0x1cf439f8ce70bc2)))) (q (q (q (w 0x11453c41499ed2 0x2ba0c0ca7d1502 0x1cf439f8ab70ece 0x1d543ca8dad1526) (w 0x16622d9c65706da 0x5440248dd70112 0x1e543cb824d0e7a 0x16cc517873f1196)) (q (w 0x17367d185b38cae 0x2f72301c5250b15 0x153433c4605981e 0x1dcc81446078cea) (w 0x23ec47a8b9516ba 0x18f6193821a8c1b 0x1d2c0dc81d91426 0x2e545a086391c8a))) (q (q (w 0x1dcc4848c6d18b2 0x184c5378acb158e 0x3a72320cab50e7e 0x191635a867d07ea) (w 0x3f540dc81d90c79 0x2e545a086390e96 0x14fc47d8c6d18b2 0x1914538873f1592)) (q (w 0x1c3c38a84230c82 0x184c1fa867d0d6a 0x10b43228a5c8a7f 0x191429f8ab68c73) (w 0x1c5421186410c72 0xfd433e86b50e1e 0x18e61d0843a8a7f 0x18f616d8be31a39)))))))) (q (q (q (q (q (q (w 0xc6a320c4730c71 0x5ec54340318062 0x1b7c33786dd001e 0xdcc3068e688637) (w 0xfd45178d6f142a 0x297421d8a47156e 0x2d9c4eb8a148c1b 0x10ec52e82db0c1a)) (q (w 0x184c32083270636 0xfd43228ab7148e 0x1c4433786b50cfa 0x14fc0ba817b0e2a) (w 0x1b7c36e800f01ce 0xc6e36d86d90d3a 0xda441f8039158d 0x284c6318b1f08e6))) (q (q (w 0xe8421d8a5b16ce 0xe63098a451596 0xb4c5ef88391629 0x12bc26b8a808877) (w 0x3a5c11d85bd091e 0x20ec41f8b9d163e 0x245c548423b956a 0x4ec74b88ad091e)) (q (w 0x3743de899713aa 0xdc44fb823b11e2 0x28b4193843b1426 0x3761fa8ab5148a) (w 0x284c06e8373158d 0xfd423983270876 0x28b45228ab502ea 0x2b2c55a80390c72)))) (q (q (q (w 0x5d4073853f0636 0x1c4c36d800f02f6 0x1b6438787110e2a 0x1ad436f866f0dba) (w 0xe6587869d0cfa 0x2c2a06ec6550211 0x10ea084c7ab0926 0x291c50a823b8656)) (q (w 0x224042431b956e 0x1b042978702810b 0x1b7436f800e86e7 0x2f61b480bc8877) (w 0x170a249c36f1e51 0x3346f5452f9c0e 0x16f662d8c628a7f 0x2f61f080bd19e1))) (q (q (w 0xc643b5460d8f2e 0x13342a680de8633 0x39c2a9463999ee 0x1a1450645538a52) (w 0x1e42ff83868c83 0x14dc117881f10f2 0x8046188028870f 0x23345ae8c6d0cc2)) (q (w 0x14de33f8c4111a2 0xa3e14e828f0e51 0x27f2322c5d500c5 0x27ea32dca1718fe) (w 0x359432d8b1505ee 0x266450d466f936e 0x4c0a382f713be 0x20c441e87bf0cde))))) (q (q (q (q (w 0x2d43bc8909121e 0x1d542c583271726 0x36c408785e31a3e 0x26dc39d83b90e7a) (w 0x1e5439486b50e7e 0x1bf400c8cb68cdf 0x3592147c28f03fe 0x1a0e4db88311b36)) (q (w 0x19ba34dc5fb152d 0x3e41f28f1504d6 0x1dac0ad83a500d6 0x5241f5466f8f2a) (w 0x1d521f5c15b0526 0xfae3ca83eb08ba 0xfac1398bb70525 0x1a468985dd0a42))) (q (q (w 0x9ce3ca876b0cde 0xa4e29280630bc5 0x41c32d80db0959 0xde40cf8831107a) (w 0x1de410e80871212 0xc9c5c984d30dfa 0xa3c3aa8db10cf2 0x17542c48d1f01be)) (q (w 0x1ca467c86b50526 0x9ac4db83b90e62 0xf9478a826504de 0x9cc004852500d6) (w 0x56c39d873d0e7e 0x263ca876b074a 0x1de466486c91ac9 0x1a0c6268909105a)))) (q (q (q (w 0x5fc70589b70772 0x240c1bc810701ea 0x3d46a88f6881eb 0x1d540468b93180e) (w 0xb426980170032 0x5540a780e70192 0x347c39e873f02b2 0xc02016c35b0e76)) (q (w 0x84c29140c986da 0x1ce448488431ed2 0x3d648189b70fbe 0x29a45528e3f1531) (w 0x38fc54b4107947e 0x1b2453386211546 0x1cfc39e8779020e 0x1882083c73b1a3e))) (q (q (w 0x87639e8a2505a6 0x9ce51383f90cd5 0x9cc1698bdf13f9 0x31b43ef87d9043a) (w 0x1cec0838909120e 0x9ce39e89030e7e 0x1074139831b145d 0x214c1fa8225001e)) (q (w 0x1cf407a839d0742 0xd6c39d8d1f0e7e 0x12c26084dc84e7 0x9cc04684930032) (w 0x19f43ca85651b46 0x1cf435d814f01ce 0x1aa458885190d3a 0x405c644428f8012)))))) (q (q (q (q (q (w 0x89474a86c90ef2 0x11bc1fa843f0742 0x1cfc39e83791b96 0x41a149c73b1726) (w 0xc6e1dc81079a62 0xdd40428e0b136e 0x240c39f8b930526 0x1cf41ad873b1a3e)) (q (w 0x26dc18d8ffc8527 0xa4c23980851c16 0x1cf4481873f0e76 0xa3c663429386b6) (w 0x1aec3538795005a 0x1aa458885190d3a 0x1e54218402d8012 0x26dc0838ffc851f))) (q (q (w 0xa64429846f079a 0x1cec14986fd053e 0xd6c39e89030e7e 0x6425584d6820f) (w 0x22c2a883a10496 0xa3c083827301ea 0x53c07386a70cfa 0x1cfc39e86bb02aa)) (q (w 0xd6c34e873b1a3e 0x243548b110a32 0x41e3ca802d0e5e 0x6402584ab0909) (w 0x23424980c9198e 0x39c353802d020e 0x1aec0ac86a91622 0x9d4549402d8012)))) (q (q (q (w 0x382c75e8290811b 0x32407a8cc68193 0x331a064cd1f06b6 0xda4166808b1c3e) (w 0x1cfc06483011c12 0x39c35387950e7a 0x1c7c35d8159029e 0x1aa428c8b11005a)) (q (w 0x2c4414780090d3a 0x2639d80090d52 0x1f3a016c0b30101 0x1e5478840b39b0a) (w 0x2432386448193 0x297c00e8a7881eb 0x41e50e8a4b1406 0x29c450a801d156d))) (q (q (w 0x22125ca2f14ba 0x26dc3ee415f82be 0x293a139cb1f0c26 0x9cc2ba8a2101ae) (w 0x282206bc8af173e 0x12c43098c190b4a 0x3d40af80c901ae 0x7206bc0090ca6)) (q (w 0x27f45188a390aea 0x194c06b8a33142e 0x57c064800901ea 0x1a7479c867881af) (w 0x31341c58903044a 0xe9c416884510be 0x299c6b2902f0aea 0x35c5128a53152e))))) (q (q (w 0x2432380f50ca6 0x35e0af80c9136e 0x29e484885751889 0x3244db80d714ea) (w 0x1944323865302be 0x2d5206bc0f50012 0x30640e28209098e 0x20ec5ce861303c6)) (q (w 0x82641f8b1f1026 0x35c139c6a302bd 0xa3e2ba8aa084eb 0x2a5a148c5751471) (w 0x281c4f58a391a7a 0x1cdc399857514ea 0x2432886470ca6 0x29381ea)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,419241834482153723785581903619685368332292),(2,856754247476720975063967506451),(3,15089733908562725355524),(4,139104932995304),(5,1144052856703598716),(6,75263491403740715653734536),(7,13825851550),(8,4686035980413466746905),(9,75264524506983284562272409),(13,2089179),(14,3800398610091699773481),(15,145140366901257),(19,38387453520365542636445737),(20,13135135721761327161440),(21,12080996517),(22,873787398487720084),(23,14094924830806597296166),(24,1042422289166080170351598690357),(28,1085498917742534847),(29,819747499278868537),(30,596757225156414555084433989785),(31,124828527693225132896772178),(34,69827377897575),(35,13423018121),(37,11275534473),(38,13423149193),(39,131954281685163),(43,5050916748534385434106855907729561),(44,136355080093915),(45,905329640121639065),(47,15089778950057228369924),(48,139650057699387),(49,136904634491092),(51,864793395251118143),(53,13691617436),(59,1116998264529788969),(60,14942214005766452543494),(61,1117009269243183173),(62,13171245517045613633572),(63,139104932552885),(64,13020446866),(65,1139547607473234073),(66,1144028117692047542),(70,1144034166347645011),(75,1053968764226101344),(76,1612350795918270511),(77,4611956265194912890900),(78,114912791199944),(80,13577312605488443564077),(81,8456454161),(83,77380587588830130597200053),(85,1139543212648046780),(86,4706088541220902511881684694409369),(87,5132066196406845131815596500361319),(88,574462515688425413388788842632),(89,1845904794950037420999055448784900),(94,9445872513349984985269),(96,10182836931263069331474),(97,10182981046451145187346),(100,1139547611097374907),(106,131955422773452),(107,76473745654647078184714334),(108,574473698252265855907775398024),(110,41210956427756803060080150397653926052),(111,119860593516741),(115,1941693),(116,38552297629426327288967101697735540889),(117,873798943896707223),(119,819754098429468729),(120,15347943301145606537238),(121,77380440014810462590140440),(122,139104932995291),(124,139101912670389),(125,9482766001495927595161),(126,190221820583962),(127,77378373754329416634458265),(128,231455318351927),(129,7084306412612870471737),(130,4058747620859897782322),(131,569512871446643150714812645448),(132,7971157823259966379557825250639876),(135,16980582619),(137,959378883769442473),(138,9150395774467387613225),(144,1053964373293850778),(146,117570471175466436234625028),(150,9445800424966601416864),(153,9445818464107142906029),(155,4612194985665668849737),(156,9335034398176925941915),(158,53175285961234361156121588086444720160),(161,1139542661415174234),(163,792339660444993427654208118838),(164,136903426269353),(166,9445602264933326889115),(168,17046896766),(169,828761848044306584),(171,14094393464882962882657),(175,139104932995284),(176,9150269673678358126647),(177,12986944728737795006495),(178,5050914263283729718701439055085704),(181,210015244501039),(182,115463853326510728799469599),(183,72846340826355751168843929),(187,484580036412134690996888975916595624853508),(190,105561572720704),(192,9298240003517442941000),(193,9445737374571684036767),(195,108207716328594869120974906),(198,242661033077579106528583368726),(202,1630372891680661578),(203,1878059875398467634),(206,88521290514584),(207,105563922088092),(209,195720317820963),(214,683372221236001323004608028690),(215,126034132481866612198375459),(217,1135026967160529044),(218,9298239979326844829757),(221,1932097572764778528),(224,139651399532641),(228,10773132750418941878306),(233,94569275629730),(234,5152326320066700267504994978873404),(235,1153060607123497141),(237,136905304703030),(238,4371425195095786384574237888934135576293146630),(239,210015244632155),(240,1612358492499599401),(244,10846928735012546469922),(245,10847144907794660253730),(250,70126220802706440843501704),(251,70126220762173494508462216),(252,614074481177551579073395228692),(253,1035923583082487970),(254,1035927981531660455),(255,1035927981531652258),(257,5152301546758361939615233331830842),(258,1085497818096558293),(260,93997782833115113118408745),(264,9445872493555353034905),(265,1121528811856863385),(266,36572404385815282674188308),(267,1080992568865448047),(270,136901278089267),(275,4683302148164747874172463977097869418901323780),(277,4612172461069321281586),(280,52178243255081260602010120081843200026),(282,58035302350051717090877534),(283,5152182703909094426466269398548540),(284,1720444883825385569),(285,3984960624771434192937),(288,139648178307169),(289,11585118260682169860122),(292,7600927858111322349730),(293,628943060275988513628781264978),(294,1144051206966288510),(295,896344759624742164810521477194),(301,9150512907099087233144),(302,140201558532283),(303,614082641869839596455638401188),(307,1080961229026320552),(313,139104932995265),(314,9335174030107614806110),(317,1914091971288031279),(318,6491123774564741343056225133461536),(321,13208904694648879726688),(322,1081692322856198993077444607029363975877869572),(323,93700237387201062685048934),(325,132507192058014),(327,139652607492179),(328,119858981920822),(329,9335174030107614576723),(330,126456052408487),(331,131407411994782),(333,272377942098493339841698537508),(336,1121513418157105309),(338,139654687866934),(339,13577312605488510672943),(340,108208011521562439939194918),(341,1715924790650994720),(342,60755643707602818621972628),(344,11215908654132681343016),(345,11216124826914795126824),(346,24093106283),(347,11216124835161333661736),(348,579425458704492208697498927159),(349,77378779596215884843425952),(350,61662338072320388378099860),(351,14094456518576280698974),(352,127244054709397895025958953),(353,1612347497383387183),(358,864788446912544936),(359,1080961229026328744),(360,594281343638898662748470952072),(369,1080992565644075062),(370,1878102211830980715),(377,6247611107634082468955441309614100),(390,8053252101),(395,767553957849565963395292086294),(396,9445872496306011209884),(398,15533302544224018513970),(399,824258248618221716),(400,34156102471260893585268777),(401,4685896368825018261526),(409,7859218302841770123417),(410,115461787854225593565413470),(413,864791194214801465),(419,119988322814695694584037380),(422,756688308402659385),(425,846777347407716521),(427,102814672478269),(429,14631469139),(430,495455339551440964),(432,28134843239763565523267149969287666836177953013764),(433,255037108223340089959562477572),(441,111234383782268798545707087),(445,8043645207329901330495),(446,1144052859521712237),(447,1144052859925217492),(448,1135035761172521014),(451,172879228499638258845803380607088704225286),(454,11584929111147557642266),(455,116560447152182),(457,11437274093764252966934),(458,810740296265965623),(460,1071985918628978861),(468,6166585413865649138679527527186440),(469,208915598368797),(471,9372067455024725663785),(472,13624737989),(474,63140905975311754404091089074960515076),(476,1144019870952112191),(483,9371999958214516793416),(484,1612358492500017231),(489,7527113854721228750996),(492,76775607953990680858509482),(495,106115020071065),(498,139101912703165),(500,139104127639708),(502,1135012671898730676),(503,14093884486097931083823),(504,76171108344352201986490524),(505,8634076146023695663258),(508,9371999958213174616116),(515,118477608298068373619736582),(516,9298023806544864845878),(518,4612172442924963242004),(519,1720444883153936415),(522,138552693817468),(523,1071985916615409820),(531,140201558548671),(538,119856968769626),(539,11437846119095173578848),(540,77078356138423476800716986),(541,132507192090782),(542,131957302050973),(545,130857723322573),(547,8892389116999288594608),(551,970579147049783329211019296774),(554,71335294173751263377039523),(555,1067470222628659369),(556,13355951675504417628234),(557,58337681405931763935813792),(559,9372081016405639307359),(560,128653061865569),(562,851250156950896734),(563,138553096503469),(568,4612172440176251281444),(571,9150665994297548857451),(573,4612172442925231693850),(574,1116998272919437369),(575,11476992165),(576,12027736557651680100423),(579,1121502422705283220),(580,129205838307517),(581,13624508572),(582,1040442578087477443),(588,572019281996030025),(590,11953868503918762827842),(591,100062068465718),(593,109411771653785653128945743),(595,112163609419970),(596,109964384469141),(603,116561118240832),(604,927847638929727662),(605,8818588616709818097800),(607,126457663258823),(608,126457663250626),(614,1139541563380555949),(615,1080995317913796767),(616,1035932929870848162),(618,13134928556726881673284),(621,869298094726267039),(626,1612349146650714147),(628,1878057675569782834),(632,1896069324696117301),(634,767597786244073872459924201513),(638,4612172458870298001482),(643,117111747322004),(645,4169450608248899772489),(648,1117003221459968153),(650,1071986469458256035),(654,139104395944129),(655,1058449279075770522),(662,70126183976784384207913154),(663,1724930340436983882),(664,38387564223372725196677199),(665,435613608105202313630284802313653013930037),(667,54406347864620273301463081),(668,562167573919715776909369585446283225726982),(669,918840439607877786),(671,828761847775830152),(673,1044948926493917320),(674,9445818463006825767088),(676,130304276013204),(677,139652205052030),(679,1873567270283255867),(681,130305081458875),(682,136904634491037),(687,9372081028504428011578),(688,12396716465226540220488),(692,1121502422638174372),(693,1139547610761666747),(696,4686036005156035502171),(697,1769969080590188548),(704,572025878461554747),(705,126034132639500296744484900),(706,93090424367600340270727204),(712,1720444884228038747),(716,8855482116951797997704),(725,1638521),(727,76773873942032803559751850),(729,9372085537052864880766),(731,16644636824),(733,1121499123700572329),(734,14130701413051953242153),(742,1144053410284511358),(752,16913219796),(754,7822239234750920949799),(756,475425196851569623211933753402),(764,68726657818669),(769,14295867540),(770,38387010757986372681130037),(771,129758144356522),(772,767595368392479715489584840816),(773,413832544966538669154628069132443368849432),(774,1139547610694557877),(775,193140408490507962174721302534),(784,16710942774),(791,14093884486098266890311),(792,767561212363858469187100270645),(793,1751945887061426180),(796,76473266012293858630000813),(798,29621708125842119395303462),(799,126039372086843656125562939),(800,1053934680170930216),(806,196819964190787),(812,4612194981814492168239),(814,15436775523),(815,9298240007917973364938),(819,1720444884228071486),(837,16710549521),(838,63140905975321729185755990396451733508),(841,1603343596663513133),(842,8670956115124821655739),(845,1035947769586303071),(849,139104395894977),(853,138554573168874),(854,1071985916682657962),(861,139104396091548),(875,76775423486546643952394336),(890,102266661765171),(891,195720250826797),(899,8633932013241286017178),(900,1720444884227596335),(908,1860040527677186101),(910,115461049885357061880930398),(924,237501088940082),(944,959370087072440473),(948,1139547607875961019),(951,126455917600820),(957,1148557009241342140),(960,1116992771199557683),(961,15435874389),(968,4686036004055584063548),(974,109963243167796),(979,14351864145614343290884),(980,1153060609002741948),(981,14499438098204019703812),(982,202317723713553),(983,14647012050793696116740),(984,14794586003383372529668),(985,14942159955973048942596),(986,14794631044877875544068),(987,15089787958356128956422),(988,27985420396),(991,3547457),(992,208915598319661),(993,1121513417821560985),(995,3252489),(996,3285257),(997,14315015698961427202052),(998,1387207645035118597),(999,14610163604140780027908),(1000,9298239979323287986234),(1001,14942204997467551956996),(1002,72544109502069129197691016),(1003,14351918195407746891782),(1004,3416427),(1005,14610172612439680614406),(1006,233103042428978),(1007,231453774987314),(1008,72844901930781155104465056),(1010,3219733),(1011,3252501),(1014,7416460405278793474198),(1015,3186971),(1016,572019282264440900),(1019,235302065684530),(1020,1053912139242987616),(1021,14094366441079263076446),(1022,25703719025),(1023,3514711),(1024,3219749),(1026,140204376522806),(1028,3252519),(1032,3449129),(1033,3481897),(1034,3547433),(1035,3186987),(1036,8670956115124821647541),(1038,229254751805490),(1041,1541621601013594069809542570573828),(1043,3285297),(1045,3514715),(1047,20737630264),(1048,3449141),(1050,208915598417965),(1051,3547445),(1054,3449143),(1058,3383611),(1059,3416379),(1062,210015244394575),(1064,855787295844180133),(1065,103366643802266),(1070,1148557009375559868),(1071,3383643),(1072,3416411),(1073,229254751731762),(1075,3219781),(1076,3252549),(1077,70125113998057619821199513),(1079,3252551),(1080,1603343596931948585),(1081,3187019),(1082,3219787),(1083,1711473424000327776),(1086,1053941277240696884),(1088,29621191630519404098658340),(1090,3449173),(1092,32644797429120939409686569),(1093,209463542431794),(1094,626469599635503999223128817820),(1095,9298023808193998921884),(1096,1603350194001715241),(1099,14315177848892333588552),(1100,4685968444013859700768),(1103,3514721),(1106,544994935116832809),(1108,4058747620859293802546),(1117,7416419872882147139732),(1118,9372026955617991974970),(1119,3481963),(1120,77380144857966262831407275),(1121,1062978718233108643),(1123,70428415481231484552388761),(1124,10182981076687983411221),(1125,1153058409374793781),(1130,38551689119995180340465144009166495897),(1131,242661032745497172557686931464),(1133,15495544278082228994074),(1137,1058448727910678691),(1140,38387453497865138430500917),(1145,130857655943341),(1147,1153058407294967977),(1148,1058466322244468931),(1153,15705358435),(1160,828761848514101396),(1162,3320792278522405650501),(1163,14295793821),(1164,11363757331797856657449),(1166,9298240007917838893258),(1167,6715425574330449731637),(1168,17047683198),(1170,37782916629923850497703956),(1172,16912449609),(1173,4685914399168258334775),(1175,16644472884),(1176,58337681405927365620785305),(1177,136349643374689),(1178,72544183289001988225597534),(1179,8855473082259450224692),(1180,4685954936513512489010),(1181,11437553315291949621270),(1184,569483248557709473859642834972),(1185,2031768),(1193,126456722907200),(1195,14124447072712326717601454937149063172),(1196,17613853160288775911932482322849480708),(1197,1135043461243666541),(1200,819747501359243321),(1203,1342130966160039973),(1206,13208769578963477258298),(1210,55617229322867031479206024),(1213,77378373754336014174068891),(1214,108208232837426736717086790),(1216,1720444882952609847),(1218,131957099831405),(1220,195720318378052),(1224,14094177265709348806750),(1226,9372081028507381432372),(1230,8855482102657811251336),(1234,138551887888481),(1236,14027415752),(1239,131954818023521),(1243,102266796671027),(1245,5152356033651359636262405385715806),(1247,1121528813937238169),(1251,76170997605355808047456415),(1253,932356736383549611),(1261,7084378472408079827080),(1328,4611978785392207241236),(1382,117110941851801),(1383,2031828),(1387,864791195288543289),(1388,1116998272918429749),(1389,117111143178393),(1390,6752269527285920612488),(1391,9150449850652828827709),(1392,544989436484976690),(1393,4464553463685533065266),(1394,1144052859925217376),(1396,14462598659850004201478),(1397,1582191371073917402547305542893572),(1400,1711436585125814325),(1401,1711436585461358645),(1402,1720444884026351671),(1403,869299194237984922),(1404,3383607),(1405,8855473066866287550488),(1407,1720444882751332407),(1408,231452701007907),(1409,1541626551262151142884897198227460),(1410,1062978719374139562),(1413,14499483139698522718212),(1414,8855306449624738168916),(1415,132507057873052),(1416,16980287660),(1417,17047388286),(1418,93695551328666912121307177),(1419,9372062984418702459000),(1420,3481957),(1422,869298094726176922),(1423,3481959),(1424,2941239),(1426,5152326321275257143253490763358290),(1427,8560194582591139291289),(1428,207264519061540),(1429,4611956265194912890916),(1431,594280739175997867031923064944),(1432,1441187619047669777),(1433,92369177878568),(1434,1630371791967707210),(1436,1630365194897940522),(1437,2711877),(1438,1342104578082299938),(1440,195720318345252),(1442,14094177265709348806766),(1443,3383655),(1444,7342861222606044955649991049494602),(1445,64379100239040951653670953),(1446,1153060608667033781),(1447,1657393389933281360),(1448,4685981958111276785714),(1450,195719982514212),(1451,120410818977957),(1453,14130485214428430385174),(1454,3383679),(1456,1751954682080706564),(1457,4464364296557258113044),(1458,1117025214779031651),(1460,14093884482799194873915),(1461,9298240003516906070080),(1462,13171470721219056558121),(1463,1148524020402397338),(1464,1400655222199984169),(1465,128651249950725),(1466,3416445),(1470,4685981960860928294960),(1473,1720444884227965007),(1474,1603350194404778020),(1476,1720444882952659003),(1477,210015244378174),(1478,563016478237327413),(1479,544992184458739750),(1480,6973698017312745242760),(1483,623979815102181710267927199806),(1484,4685968447310448222249),(1485,1085498367852232860),(1486,3416421),(1487,3416373),(1488,12544740778328037949445),(1489,10805821592),(1490,9297978738108367953974),(1491,2924841),(1492,1720444883153936439),(1493,210015244525630),(1494,1148521271623344282),(1495,1612358493171146790),(1496,196819494158374),(1497,196819964190790),(1498,1612358493171146822),(1500,130304208838818),(1501,226505972547620),(1502,4685936917166395187255),(1503,4611978783193049628692),(1504,11274985512),(1505,1720444883556876367),(1506,25502392433),(1507,277322145214811609954594832390),(1508,190222021910554),(1509,869297544769216676),(1511,869297544567750809),(1512,1711436585461358651),(1513,1612349146651181129),(1515,1582186424452580546205703156662278),(1516,851281496790900884),(1517,3449175),(1518,1720444882952658999),(1519,1603340847884443689),(1520,1720444883153985591),(1521,170980635459634),(1525,25703719020),(1529,1071985916682657955),(1530,1153058407294771353),(1531,8892402629444485013660),(1533,846777897163530409),(1534,208915598417973),(1535,25502392427),(1536,27985420395),(1537,1080993668713291980),(1538,810731500172943415),(1539,1121528812595126465),(1541,96717644530285399425548319),(1542,1071985916682657967),(1544,1603410117788434500),(1545,38387453335714659312222246),(1546,208915598762044),(1547,1144042955796766823),(1548,13208332681418425950249),(1550,1396151622572630041),(1551,1612347497383321641),(1552,1603340847549096009),(1553,1612358492768493606),(1554,108208232837436629502935078),(1555,486442641329258546),(1556,13577312605488510935113),(1557,1459212463790161989),(1558,1053947874310463552),(1559,210015244632161),(1560,1720444884228071521),(1562,226506643882020),(1563,210563725279268),(1565,93696436785893249061896230),(1567,1720444884228071518),(1569,923343489412317364),(1574,227055728476210),(1575,1860040527677153333),(1577,1612349146650828835),(1580,3449191),(1581,3137895),(1582,3137847),(1583,231454446247972),(1584,33249260510079333622497321),(1585,13208364209366475661353),(1586,4686035980413466746902),(1587,2089263993286127850956567911464964),(1588,572015983461122086),(1589,1720444884228038750),(1590,3449189),(1594,139102516650171),(1596,1558330689530323026),(1597,11363487116369903132708),(1598,1612350796187099206),(1600,12416639157),(1601,15532464787827211018276),(1602,68727597400120),(1603,68727597793336),(1604,13355938164705535516714),(1605,572025879535648862),(1606,572025879535534140),(1607,1153060608600088769),(1608,9298240003514221715480),(1609,3137905),(1611,14056689230934203318308),(1612,4611956265194912890921),(1613,68727597834296),(1614,210564865859637),(1616,1603398575265251426),(1617,27649876076),(1618,1153060609002479789),(1619,208915598368821),(1620,13577312604387119996969),(1621,846779545894019226),(1623,4685896365526550503446),(1624,15532644931812305838116),(1625,196819964190793),(1626,38387342839902749579452457),(1628,3481969),(1630,210015244181535),(1635,1736904),(1640,1612350796187099209),(1641,1085498367852109997),(1642,10805797016),(1644,1058450378654703779),(1645,1720444883825385566),(1646,14093884488297558581339),(1647,8560118009301033877541),(1648,1062978717293699247),(1649,842268249215500451),(1650,1720444883153903647),(1651,16711901396),(1652,208915598319645),(1654,1071986469458534605),(1655,1139539911093215405),(1656,1153060608599883932),(1657,1396149973036736537),(1659,1062978718233223341),(1660,9445818463007429746864),(1661,886435798775182818832452173879),(1664,136905372475561),(1668,210564866203708),(1669,4685981960310501056553),(1674,959372835851509917),(1675,4169459615445604016169),(1676,23891640325),(1679,17047437407),(1680,819754099503210553),(1682,51509674117993261889267651377434329092),(1683,563009331411722281),(1684,1139541563380416668),(1686,126458065084500),(1688,210563054059570),(1689,14094370921041806483550),(1691,1342104577746755623),(1692,864774695164502069),(1693,1085497268340482223),(1694,31133455745708161044389913),(1695,1582171564033141253508066162376710),(1696,1558295504554115098),(1697,14228602938),(1698,4605253625684767295239665535438140985753780228),(1699,16913170556),(1700,1139527815861182617),(1701,136904633729126),(1702,76473450484245892672528553),(1708,15121510078609214046209153087049875460),(1709,77380587624847382743548010),(1710,12765570287405265018909),(1712,21103076649220553042591711637287256068),(1713,38386973733882840616443929),(1715,14228717664),(1716,1720506457818644542),(1717,15121652085187000624538223610226065412),(1718,1085496717511090332),(1720,1062978718233215141),(1722,869299194237984938),(1723,126038375449184045097173033),(1724,544994384287301682),(1725,846777897163366547),(1727,1139539911898521773),(1728,1720507014486941758),(1729,13355938164155175510058),(1730,14647124667723489001476),(1732,29621708125840470060711961),(1733,945890769034245210117151350866),(1734,25502392397),(1735,4665449442890753062651164967305266),(1737,1121528811856863416),(1738,1657386792662081613),(1739,7748821407603778041931642973151314),(1740,1603340845535633449),(1743,98966247841844),(1744,14647174186978827886626),(1746,12886147136),(1747,13208364209366475989071),(1748,1603340846676647972),(1749,136902083084342),(1751,136355146301539),(1753,486442641329111076),(1755,15347943297296510533668),(1756,102264782725178),(1758,4169446102448839639090),(1761,11806208974138999431207),(1762,105563317608512),(1764,229256563482677),(1766,16643792903),(1767,210015244476478),(1768,109961364119624),(1771,7084378486702066573448),(1772,1603350193733214249),(1773,9150639029325103300719),(1775,1896084170183860260),(1776,16107372656),(1779,38388006895682099480059957),(1782,4686017980309279563817),(1783,93696436758871651297673241),(1784,1062978720179380399),(1785,98966449619093),(1786,130857723322443),(1787,10920724722354997215240),(1791,139100570427549),(1792,9187325324954648723604),(1794,96717644530288698296041501),(1797,112162938249370),(1798,1062978718233223331),(1799,112162871140533),(1801,886441843551989962457528729658),(1802,1630365194897940554),(1803,1139515171880214698),(1804,77380144857966264442167465),(1808,107605761446326966176481300),(1809,6789221562228831101064),(1810,14093884491595489140783),(1811,572011034853228594),(1813,14056711752231344865312),(1814,7859159753297432445081),(1815,72846340749793457857699976),(1816,68727060840516),(1817,14462751801482010001480),(1818,195721459228708),(1820,1720444884227645487),(1823,14093884482799194873911),(1824,70124486750212318741995656),(1825,38388006945224995862224951),(1827,14021128878653820608619),(1828,1720444883153985567),(1829,572025879535271996),(1830,1148557008972718273),(1832,878300893853974677),(1833,1720571878760570927),(1834,1878052727767580746),(1835,11437233557519181594646),(1836,2089112),(1838,23958855736),(1839,959370086870974617),(1840,1071986469458370723),(1841,8892402629446632906939),(1843,13245014476742717653014),(1844,1711436585125765173),(1845,959366237774971033),(1846,1720444883556900943),(1847,14698586317),(1848,11363757335096324431908),(1849,11437553315291949621286),(1864,1035937872303890517),(1866,126458065518694),(1867,195720318345284),(1870,572025879535648830),(1874,837768498012176421),(1875,563009333626552370),(1876,563009333626576946),(1879,4612172461068717088823),(1880,4686036004055584088123),(1881,76776087785534671073902716),(1882,572025879535640670),(1883,38387453497865138430525490),(1885,4686036005156035239995),(1887,10404224894390134603803),(1888,864788446912536744),(1890,4686036004055584088119),(1892,873787398823288983),(1893,1873567271356948535),(1894,9187383865151929393300),(1897,1121502422168313908),(1899,72845197051658138817970329),(1903,119860459299015),(1910,210563859537958),(1911,4685968447312394436646),(1912,1067454278904684692),(1913,1135012671898730661),(1914,1035927981128417319),(1916,9372026958920352137279),(1920,76170185867533629189955737),(1921,55617081735402543207702664),(1922,4464553463685533098037),(1923,14698586284),(1924,9335137999664885350570),(1925,93091309752765234681323556),(1926,7527140881267734954138),(1929,1148557009375371451),(1930,139101912670395),(1931,112163139592379),(1933,1153060609002741941),(1934,1121499673456353443),(1935,1139547610694721729),(1936,112163139592373),(1937,139102516650165),(1938,1153060608667197621),(1939,230905830973493),(1944,56826302738952798155849876),(1950,869298094726373530),(1955,1541606744221375002852857072451588),(1958,1148557009375371445),(1959,6936804533563641110676),(1965,102815747006615),(1972,1736856),(1974,13208377722364716572713),(1975,628946084214071732561113546947),(1979,115460902113240587350884446),(1983,16107864176),(1987,76775645036653097337471014),(1989,139654083772511),(1990,126452360855647),(1992,139654889177183),(1995,544989435545452580),(1997,959372836119945369),(2000,17046683721),(2001,17047289982),(2002,9372062987717371166783),(2003,1873567270283206711),(2004,945862965659049147835735859294),(2006,869298094457921700),(2007,918840439138066596),(2012,115461271246282647860666462),(2013,2031816),(2021,918840439406518426),(2023,11544002637),(2025,139654620708959),(2031,138554573144173),(2041,9372081032906099441784),(2045,115461271246285942704291899),(2047,106663500800151),(2050,7822239241349198676025),(2052,846776247090618516),(2054,9298212981914779746415),(2056,9371765743541136859193),(2059,3137899),(2062,1711473424000778365),(2064,777501304935034428973220593690),(2065,918840439003709588),(2066,8855473085557985108026),(2073,918837140468826260),(2074,869298094726373546),(2077,1053958869426839661),(2080,16912679036),(2083,16912449657),(2086,886420080894709274208111444020),(2089,14130485213878339026966),(2090,15052921508301967499330),(2092,623994323835375601401323315324),(2098,959372836052836505),(2102,15385080012813586153514),(2103,8486367065098930667583),(2107,15237262836703349227542),(2116,136347495604297),(2117,954862088324022309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474032 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165c14cc32b1695 0x281c5108a39152e 0xa4c006857501ae 0x194c02686470d46) (w 0x1cfc07a80090ca2 0x30ea149c0f506b6 0xb4c0f183310412 0x2a5c5508a631442)) (q (w 0x331a104ca071472 0x169454a429f8afe 0x24328829e8637 0xde61fb863c853f) (w 0x78c1e6c04311ad 0x743518d8e87d7 0x71419583eb13c6 0x184c4db82930ca6))) (q (q (w 0x7600486470ca2 0x26dc00e8d3d13bd 0x2f8c189401d8c26 0x28744f380e10656) (w 0x26dc14981e3003a 0x7600486510c26 0x194c00e8b331405 0x278200ec0090ca2)) (q (w 0x194400e8a350b5a 0xd0c1e6401d8012 0x27a450f908b0bca 0x184c00e8a73140a) (w 0xa4c00486510ca6 0x352a00ec9b7053e 0x191c00e82750d36 0x235a00ec0f50012)))) (q (q (q (w 0x184c1a1804305a6 0x27a450f908b0bca 0x29cc5028a89146e 0x191c329801d0192) (w 0xa7c14980090ca2 0x184c16d8d3c803b 0x281451b89e9149a 0x24328865314e6)) (q (w 0x3c6c00e807f053e 0x2a22021c01d0f2a 0x1e5400e829f1e36 0x7602180090c8e) (w 0x1cec12585fb0411 0x191c064829301ea 0x13400e800d01ae 0x57c00486530ca2))) (q (q (w 0x324006810704e6 0x191c00e827302be 0x243288653009a 0x286a004c73f0526) (w 0xe8a00ecc051a72 0x32444fc40438246 0x35e2058de68193 0x2bcc1de82c111f5)) (q (w 0x100401340f5867a 0x286c4fd8a2f126e 0x38419140278c5a 0x2a0c2858ab6820f) (w 0x11ac0ba8ba282bf 0x247c64b420988e6 0x2bc2125caf1077a 0x9ce5388a2f06fa))))) (q (q (q (q (w 0x8da13ac49f1475 0x28bc5658aad077a 0xcfc519423794e2 0x7600e89e1142e) (w 0x93c381855d1229 0x31643ec8cb906e6 0x1fc448489071216 0x2ad48068abd0ff6)) (q (w 0x15fc2df8f911586 0x93e087801b1596 0xa4e74b83731229 0x57e55f815f1589) (w 0x24d214fc5a90191 0x3f7c759815f0bea 0x57e00d810f15ca 0x2b947ef8903049d))) (q (q (w 0x2d22127c01b021e 0x55c5628ab70526 0x316465c88bf16ba 0x23ec47e88f518da) (w 0x16fc0af84c30eb2 0x2b947ef89030afe 0x1cf4087824f0036 0xad4141415799ce)) (q (w 0x40245ab830282bf 0xf1a127c36d01a2 0x6c39e82838b4a 0x15c2d489ee8527) (w 0xa0c22286530e7e 0x1cf400d86c902ae 0x1b240ab8d0114ce 0x1cf43648aa30e7a)))) (q (q (q (w 0xad63fc8aac8507 0x71c159433f9546 0x1efc125882908a6 0x64c16983bd00f2) (w 0x291c53883ff1202 0x266c11b827313f2 0x1b3436586850146 0x80460b85bf0506)) (q (w 0x6c1fc810f0016 0x18b40ab8d01003a 0xa4a005c4610e7e 0x340439f800b0026) (w 0x6c120400b82ae 0x28e3168063049e 0x93c05186c908c1 0x2e31680630016))) (q (q (w 0x3572051c0d113b5 0x17c59e85f30afa 0x21b440b87d70f4e 0x3e2c083423790ca) (w 0xb4c64c4107958a 0x107c236424b877a 0xb4c0e28db284e7 0xa4e00186328507)) (q (w 0x50a1a1c5930ee9 0x1e2c5628ef91c4e 0xb4c39e8ab10c26 0x177c67841439482) (w 0x2b121e6cc75078f 0x2ae465a83eb8e76 0x2fd40798b2f079a 0x2ac407b8a410286)))))) (q (q (q (q (q (w 0xb9c53584c30e7a 0x18fa0a1cf7f0e7e 0x1cfc304883b0422 0x20c52b836f17ea) (w 0x20e39e8ab10c26 0x2a9c2ce80fb1519 0x2b0c0a18a290106 0x3ee46380628107)) (q (w 0x92a0a1c95705f9 0x319c5d8424b8662 0xb7c41e8c59062a 0x373c713890905ba) (w 0x1e843aa42fd8c26 0x1d821ffc0830eae 0xbf454d43338666 0x28a41b783ff01f6))) (q (q (w 0x25245cc86d50496 0x78c5358331139a 0x283c39e8ab11482 0x1cfc77c8083158a) (w 0x14f40c8828481f7 0x318c5d8844d0896 0x31b462c87bf1bb2 0xcc43ae88fb1202)) (q (w 0x3ea142c61303c6 0x6c3d040fb8e76 0x3ec5fa80830eae 0x9f6412827c87ff) (w 0x1efc7668d85030a 0x2d40e381bf0fbe 0x298459588fb1202 0xef4169832917fa)))) (q (q (q (w 0x804535898f1292 0x20c1ff8a9b01f6 0x61639e8ab10c26 0x338478e81ff02c9) (w 0x22f433e8985074a 0x17ec16d8ec503aa 0x1cec5628ef91c4e 0x2ac430981851452)) (q (w 0x1240418a6b0e7a 0xffc54d830901f6 0x15bc546408383b6 0xc0c52b80d11256) (w 0x136c09a40fb979e 0x2c320b2c3cb0742 0x5920c2c92b0ade 0x16fc07d847f1af6))) (q (q (w 0x61445e83cb07be 0x184c7c3860d1586 0x28a402d8a0f03c6 0x1cfc520873d1562) (w 0xdd439d8ac50bf6 0x183405340fb8106 0x78c1958df6814f 0x23542318d8a82cb)) (q (w 0xfd44838893117a 0x389c43187df1256 0xb4c17386570aea 0x3ec39d8ac50be2) (w 0x2a9c1ba873f1482 0x184c04187971586 0x2f1a0c2c73d1562 0x81c0b681e1005e))))) (q (q (q (q (w 0x203c41d88af120e 0xc05941d583c6 0x2e7c43185831b1a 0xf0c1e281d516ea) (w 0x283c19581c51656 0x263c4a48613030a 0x2b141698445139a 0x2ac439f8a410e76)) (q (w 0x2b0c07d80f70e7a 0x752059c0830f2e 0x218c14188371e16 0x184c0e285750e72) (w 0x2b1405980f30656 0x290407d82d30e76 0x2ac407b898f0e7e 0x20c22284c30e7a))) (q (q (w 0xbc0b6860e8167 0x78c195816503c2 0x241c457883b101e 0x30340ff80b0805f) (w 0x3ee41fa86b51a66 0x2a9c7c58d81185e 0x283c024865702ae 0x27344c782e7005e)) (q (w 0x2b142618ab101ee 0x1cf40598a9b0036 0x241c184808306ea 0x3441ee8300805f) (w 0xba07dc3751e0e 0x18c07d8a2905a6 0x20c0598a9b0e7a 0x184c1958d76805f)))) (q (q (q (w 0x3f3c3e7418585a6 0x6fc43587af058a 0x83c46a43dd8372 0x2c406c84d1036a) (w 0x1ebc06181a105f6 0x3dc4c789490fce 0x1f3a058c0491452 0x1f041ee80b11b1a)) (q (w 0x2b0c67485770af2 0x283c07986570f2e 0x2dd45cf8863030a 0x252418482d3005e) (w 0x130c07b89cd131e 0x28a455886130afe 0x18c2eb837501f6 0x20c0598a9b0e7a))) (q (q (w 0xbe55389af03b6 0x32041c0d1063d 0x3bc458840b1809a 0x2ce06883671e4a) (w 0x11ac0aa826d00d5 0x28ca06cc52908da 0x25844f28a01066e 0x3ee01789f281e7)) (q (w 0x6863b88ffb2049 0x37820dac45f0669 0x12456e41db805e 0x5600a8134841f) (w 0x20200bc0170269 0x4c4040409f813e 0x31606280808263 0x202063c0c70101))))))) (q (q (q (q (q (q (w 0x49c040412b8256 0x2060658080824f 0x128a065c6eb0ce5 0xb6c6f741358c36) (w 0xcd600d8f6e85f7 0x3ea21b9c61306e5 0x2405343dd8eda 0x15e1098056814f)) (q (w 0x189431181bf0211 0xd6423541098ae6 0x17c40d04359884a 0xffe12780628343) (w 0x6c0878d010abd 0x1cfc2fa82348863 0x43c52d8a5d14a2 0x294c00d83ff0862))) (q (q (w 0x1f5404582d087ff 0x25b4024865709ba 0x12bc0ec837714a6 0x295c35f8187175e) (w 0x240d0890918b2 0x29741ff8a4f14a2 0x1f44529418794a6 0x68439d8a5c8343)) (q (w 0x68439d81868343 0x26dc63089fe830f 0x29c39f8bf51462 0x22f435f8a5b0f2e) (w 0x184c1ba821314ae 0x61c6dc40a794ba 0x295c35f873f0bd2 0x61e52e8a5114a6)))) (q (q (q (w 0x384c61488f71495 0x295462c8cb90cfe 0x1cfc64789091216 0x17c40c387710f2e) (w 0x295c35f8d4314a2 0x294c45e8a5b14ba 0x293c2ea8d42830f 0x294c45e8a5b030e)) (q (w 0x26441988b5a830f 0x78c52e8a490772 0x36e20d0ca531462 0x7521dcc65100ae) (w 0x26dc75281850f82 0x364c19383691432 0x23ec4848be11322 0x296c37f8a5312de))) (q (q (w 0x27fc2fa8a310012 0x1cfc2d28a4b0772 0xffe6a18a5d030e 0x16544f180a70341) (w 0x31645d885a90b1a 0xee44ff81e307fe 0x29742fa85a51496 0x1cfc518818714a6)) (q (w 0x75c1e340a794a2 0x29e39d80a6830f 0x29a0d0c6011705 0x26a439540a78e7a) (w 0x189a0ebc64b0596 0x193c02c43b9837e 0x2f0c3698da680b3 0x29605281ac878f))))) (q (q (q (q (w 0x6b67ff8179002d 0x6b60d681790029 0xcdc1ffc68513e1 0xcdc4fb44318c82) (w 0x256a218c4311426 0x27dc1a7c34f0e7e 0x10fe21883811426 0x10fc1ff834f0c81)) (q (w 0xe021a7c4310702 0x10fe4ad84318e7e 0x29a41a5c34b0662 0x29ba22ec6410d0a) (w 0xd2e22e8a130696 0x10862108423001d 0x108e39f904712b5 0x256c10980b10829))) (q (q (w 0x3f7c21183810672 0xce6509834b069e 0x10561958345087d 0xce65098339145a) (w 0x2a2a211c68514f5 0x105443e443f8d0a 0x331a20ac3390c82 0x3f7c109873f0162)) (q (w 0x117620a834b069e 0x34479085070b55 0x2a9222fd03b0ec2 0xc9c22f44638d0a) (w 0x11744ad834b069e 0x1caa19cc4150672 0x31745d4428b8516 0xd3e3428aae8697)))) (q (q (q (w 0x118a20ac56509bd 0x169c231445d8b52 0xace159845088bf 0x1d5c22f873d12b5) (w 0x42a1a7c34f08a3 0x1cec4ad446d818e 0x1d541ba83fe88df 0x10fc4c2879b0b6a)) (q (w 0x12163ab845f12b6 0x121432885b10845 0x117c4ad898508c6 0x2c2242c43f0eae) (w 0x2c639f89bf0ca6 0x130c05885ad07fd 0x1d5c22f895b090a 0x364c2114493930a))) (q (q (w 0x256c4c283690926 0x20ea249c75708be 0x128e72b849f830a 0x190419c80e103c6) (w 0x1cfc1ff8d010702 0x12144c2834f0426 0x21f43ab845f12b6 0x61445744ab8926)) (q (w 0x114448184b11832 0x108c249887d069e 0xe0468086410956 0x256c24289850e7e) (w 0x118a1c0c75708be 0x38ac3ae44518b4a 0x124e1aa8760890b 0xa2631d82890c6d)))))) (q (q (q (q (q (w 0x1cb2051c36b0145 0x11ba229c4530546 0x118a237c75708be 0x118a21fc43f0b3a) (w 0xc0432083a5050a 0x1a5c068836f0026 0x1144211898516e6 0xffc34289c91316)) (q (w 0x256c21f834f08ba 0xdf4200830908be 0xe04616875708de 0x92c0098640850b) (w 0x2614184828510fa 0x11442118381185a 0x117c4ad845d07fe 0x117c4ad84310eae))) (q (q (w 0x241c11c42858eae 0x1cec52387b9069f 0xa1451d873d147a 0x3394346437d947e) (w 0x77a1c0c8fb1212 0x78c1bc43ff9926 0x10c6361844e8847 0x289450b8395004d)) (q (w 0x3d450540279436 0x78417e40f5808a 0x1db401342fd83c6 0xfd42e98818804f) (w 0x10fe38e89910eea 0x2dd43ae83a509a9 0x29bc2fa843f120e 0x123c2c485d514ca)))) (q (q (q (w 0x299c00d8a7100c6 0x3712227cc6d0612 0x18c2278a6515b6 0x29c421f8062889f) (w 0x113c484443f8036 0x10fe6d58309087e 0x113e2c88c5b175d 0x5f62f685f502f9)) (q (w 0x1c3412b827f1045 0x41c520427f8e06 0x6c53580fb0e7e 0x7de32781f6820f) (w 0x13ca228c6d90ce9 0x85c1f5445d9676 0x117e39d8c1687d7 0xfac22f82171a95))) (q (q (w 0x1fc05343eb8e7a 0x2b1450a8b250642 0x80439f8a47157e 0xc8655b810f051e) (w 0xc8450a85b30381 0x2b2a190caad0e7a 0xc8655f832117fe 0x9540d282df02ed)) (q (w 0x2e14550831d09de 0x3f7c0ab8b351912 0x2a0c50a85b31596 0x291c30d8cd11eda) (w 0xfac39e873f156e 0x25544cd8abf158a 0x22fc47d8c5918da 0x3a0bbc32111fa))))) (q (q (q (q (w 0x9561cd842d0856 0x323218ec3ff0e15 0x153428243218bf6 0x521ffc6750cf2) (w 0x313c523417b82f6 0x117e6538a2e8857 0xcac0e281851b6d 0x1a3c651446f83c6)) (q (w 0x419475780a68957 0x1a3c5658b130b1a 0x184c5658213158a 0x12ac5a3863b054a) (w 0x5dc3068acb158a 0x2adc30981510426 0x78c15244ab9f46 0x12ae55b8a150956))) (q (q (w 0x1d82256cddf11f5 0x18c78380d117b2 0xccc58944b186de 0xcc43098423014e) (w 0x12c4147836f14e2 0x291c55b8fa302a2 0x1cf42558a150e7e 0x20c40a18c828667)) (q (w 0x23ec34c82d905ae 0xef45fe8d271656 0x2f120a1c1c5067a 0x84c2a5433d895a) (w 0x50c538833d158a 0x7144ec89551336 0x318a0a1ca93156e 0x203410388af0e02)))) (q (q (q (w 0xb4c0f185830506 0x184c0e28a470856 0x24562873f156e 0x2347d181431596) (w 0x28bc39e8a9300c6 0x28bc1d78a150666 0x232a046ca150666 0x80a0a1c6510f36)) (q (w 0x2c6447e8e690e7e 0x28540e2868f170a 0x50c562873d156e 0x80e7d18333145e) (w 0x5dc1018f1f1595 0x2341998a2f0286 0x11bc15241439f46 0xccc5178ac5055e))) (q (q (w 0x23439e8ab7142a 0x1372046c14314e2 0x5944be8041095e 0x20cc2478813163e) (w 0x7145238e711102 0xef455b8613142a 0x243288acb0e7e 0x1cf40a18a71011a)) (q (w 0x1067d18333145e 0x27cc5358c1d1481 0x50e39e837e811b 0x297200cc01907fd) (w 0x31c2c5417788be 0x162c24484a68407 0x140c2468334840f 0xcce0978b1c854b)))))))) (q (q (q (q (q (q (q (w 0x38ba126c24d0081 0xcd6329824f008e 0x8840ec8e671849 0x27e4023832d01c2) (w 0x2d45cf82f2808f 0xf645e98207115e 0x2afc669823f0d6a 0x23ec1948bff02ee)) (q (w 0x11c4df803114e2 0x2a0c1268335145e 0x245658653148e 0x10478382c70ba6) (w 0x6c55b86130e7e 0x194c02b82408063 0x11e00d8041155a 0x5de2508e510b15))) (q (q (w 0x1cf4018873f008d 0x6c0a8403199ce 0x2b40458598808f 0x704103c6570092) (w 0x29c455680410483 0x23ec5788a71058a 0x2b2c3478f070e7e 0x1cf41278a2f0baa)) (q (w 0x2b140208ce7008e 0x902126c01b0062 0x2d42068a71058a 0x31b474b848f0b16) (w 0x1cf45178ab7049a 0x2ab43478047049e 0x339c2ea8f071596 0x1cfc5238031158a)))) (q (q (q (w 0x3862018c01b0082 0x1144ec40478c96 0x93639d89d88483 0x2baa179c32d195d) (w 0x28ea1bfc993129a 0xb1c22a43af865e 0x31c1f68b0f00d6 0x3404004824f0bae)) (q (w 0x1cfc02b81c087db 0x1043298aad0e7a 0x93c0d9415182a2 0x7061bb80d10ec2) (w 0x13cc08b85f30b8d 0xac441088730fae 0x291a127c25704fe 0x69c39f8865024a))) (q (q (w 0x3a9c71884791856 0x3e8468f833d09fa 0x1a3c0188aa1051e 0x15fc4aa899b1596) (w 0x2b1455b86131626 0x1cf402085cd02a2 0xf0434b87d28063 0x2f2a020c75d0eb2)) (q (w 0x1c24158412586ca 0x69e2d289c082a3 0x2aa12bc59d1371 0xa3428b82cd07ca) (w 0x19cc39487270266 0x2ae36c869d0cea 0x274413fc5a71381 0x1a2a206c73d051f))))) (q (q (q (q (w 0x24c047820b03c6 0x14402a840d1282 0x1b4037805300e2 0x932047c85b1022) (w 0x2cc439f89ab0802 0xcc4345408f811e 0xda46c9408f811e 0x69e0d389b48417)) (q (w 0x108e04789b10416 0x168c07084a31371 0x78c0d38213133e 0x250439f89ab0656) (w 0x1c40288055081a 0x269c036806f00a6 0x23e04789b10846 0x10344a0873b0481))) (q (q (w 0x14c038805100aa 0x23c4e6806d00de 0x24c04a831c811f 0x318c34540938d7e) (w 0x1eb44688c590c26 0x275400489cd0d7e 0x1542068941011e 0x1bc029807100a2)) (q (w 0x23e147824d00da 0x25616281ef1e05 0xe74093c12700d5 0xf442a9876a834f) (w 0xb2c1b88ed68483 0x10340228940851f 0x14c038805100aa 0x270218ec06d00de)))) (q (q (q (w 0x24c4a044238b52 0x1c40288055081a 0x146036806f00a6 0x14e13f873b13a1) (w 0x2734029805113b1 0x14613f89d10012 0x2744028810f1379 0x1004242405184fe)) (q (w 0x27541de80910652 0xc744ea405380a2 0x14c4d3405580a2 0x26c439f81c11356) (w 0x14402a89cd1a02 0x9fc4e8808f1346 0x95c13f89d1049a 0x14621189c1133e))) (q (q (w 0x19d2029c5a91555 0x1fb2015c02b1772 0x2a7202ac1991d92 0x2aa036ca9b0012) (w 0x2aec324869d1c32 0x2d9430986151566 0x3862037c7990012 0x20b42c240718caa)) (q (w 0xb54547856d189a 0xe940048a59038a 0x1bc3cc8c8f07a2 0x23c6268bba811f) (w 0x15bc16a806f038a 0x1b43cc8c8f151e 0xf4452c86ff0a3a 0x19546a6406d8012)))))) (q (q (q (q (q (w 0x242b3806d1422 0x2a3a036c3e50d3a 0x243cc8c8f2112 0xf92037c00914fe) (w 0x1daa047c6730a36 0x2d34515806f00da 0x1b634e80090f32 0x21c04482550b5d)) (q (w 0x48c27c806a80df 0x246123823f0256 0x48c1f4877b0ce5 0x10cc1ce839b0122) (w 0x2ae16e83468127 0x166a0e0c5a71305 0x43c4bf85750bf6 0x1cec4cd8045132e))) (q (q (w 0x1ffc0e089930066 0xdc01a8bb1116a 0x17ec39d8030849b 0x1ffc01985750b36) (w 0xdc01a8bb1116a 0x260a12ac1c11326 0x263c32889770b4a 0x9360e08993049a)) (q (w 0x25cc5ee840120a5 0xd64cd80350066 0x43c4c78045132d 0x1cfc4b580350426) (w 0x16942d4897712be 0xcc01b859b0e6e 0x6c4cd89830bea 0x26fc5f089728067)))) (q (q (q (w 0x257a01ac73f12d6 0x31ac4c780350b52 0x17d40198bdb1212 0x6c4cd824d1306) (w 0xcc0e089928067 0xcc12a897e8067 0x105c12383f08067 0xde36e8bf2806b)) (q (w 0x3734019873d130d 0x1d2428840339306 0x9361e582728383 0x3cc212ac28d04cd) (w 0xb2400b8015018a 0x9340a6846b0332 0xd9c1e58b6f083e 0x290a0a6c7930036))) (q (q (w 0x2b2452c8ab3177a 0x95e7bb8ab6849b 0x28ea133c78114b1 0x9ce39f8a370b3a) (w 0x188439d8ba50061 0x69a13fc7570e7e 0xe940538cd3006e 0x2eac3ae83f5076a)) (q (w 0x20ac34b890711fe 0x13dc2e184fd10c2 0x9d449384e309fe 0x1b74295873b0062) (w 0xa4413f8a4106fa 0x14439f8a3b1472 0x59c69f40378066 0x5ac2e283890152))))) (q (q (q (q (w 0x23d45ae885f1756 0x4ec33e87591d4e 0xa4401b8b9b0ce6 0xc451d82751472) (w 0x14ac31086130e76 0x9fc520837d0dba 0xde02880330e7e 0xdf401b85d71ad9)) (q (w 0x1cfc139827f1482 0x2904102837c806f 0x69e39f827304fe 0x51a102c5d704e5) (w 0x1846e48d0110b2 0xc404080c7142e 0x340411a4147814e 0x29c0a3830500c2))) (q (q (w 0x14541318265047e 0x13ec281820500d6 0xc413a86750ce6 0x9fc520837d0e76) (w 0x51e0d3873f04e6 0x37246c98369142d 0xe941d080a70812 0x2dd43ab85cf0eba)) (q (w 0x31646598a35120e 0x1cec0188c2f1212 0x19c435a86211476 0x9fc520837d028e) (w 0xda403042058e7e 0x29c3cd88f71b26 0x3c1c3ae823f0812 0x32cc51a82050cf2)))) (q (q (q (w 0x24244838c5916ea 0x69c0a386b5185e 0xc451d87570c42 0x9fc520837d0e76) (w 0x11920a3c73f04e6 0xda45cd82ff0d6a 0xc4030847f0542 0x2c3c33c41a78e76)) (q (w 0x340403081a70542 0xc413a85811466 0x9fc520837d0e76 0x10ea0d3c73f04e6) (w 0x19ec58780390086 0x56c6c540398cf2 0xc447a8b5d10be 0x51c51c82910e76))) (q (q (w 0x3802021c73f1476 0x28cc1de8a1701a6 0x1d741d2839d0492 0x91c11f81230086) (w 0x29c01c8245001e 0x9fc520837d034e 0x10e01b873f04e6 0x1a6405481411e8d)) (q (w 0x2dd443087590b8a 0x323448489070fbe 0x1ac35a8509185e 0x3c0ae80431736) (w 0x29c01c823f048a 0xc413a8927034e 0x9fc520837d0e76 0xa4401b86210c26))))))) (q (q (q (q (q (q (w 0x1cfc51d81471472 0x245c245404380a2 0xe1435a80a719a6 0x23fc5d58c2f0eba) (w 0x218441587df120e 0x138c06f85c31126 0x51c51c82910086 0x9d41be8613006e)) (q (w 0x9cc13f8a411476 0x1cfc310873b0062 0x17ec2978590806f 0x43c021ca390522) (w 0x188439d803109c6 0xdc52280091482 0x177451b41238e7e 0x35fc51d806b0b3a))) (q (q (w 0x1cfc01b8a450246 0x322459e8b7c8247 0x50652086bf0cfa 0x113c29b827b03d1) (w 0x164448586bf05c6 0x15ac5198a3f1482 0x1eac40d88070282 0x13bc16c82d70f5e)) (q (w 0x1f640918a3f1272 0x10c2fd8591120e 0xc40878a390522 0x290449386210e76) (w 0x1fc50b83830012 0xcc39f8037148a 0xb646ca8b028087 0x2c0465c86930c9a)))) (q (q (q (w 0x242c6368c590fbe 0x184c35f85911212 0x290449380510066 0x4ec51d82910247) (w 0x43c51c807f142e 0xdc52280090086 0x1cec01886210e7e 0x2be79180ae8087)) (q (w 0xdc52280090c42 0x48c50b838f0e7e 0x18842d28d5d146a 0x3ee448388610522) (w 0x17ec39e8043014e 0x2439d80311472 0x28ec39f8037148a 0xdc522810f0e7e))) (q (q (w 0x16940c040378e7e 0x1cf439d8ae50062 0x391c67d4043821e 0x31b462c8b7506d2) (w 0x3ac448489070572 0x240c01b8ba900c2 0x1cf414280310bea 0x7141fc41238e76)) (q (w 0x6e411c85691416 0x31b462c862519f6 0x23d415c8b5d0062 0x1d647628c8b11f6) (w 0x240c01b8123014e 0x1cf414280310bea 0x2fac38e41238e76 0x10c39f81231a02))))) (q (q (q (q (w 0x1cec01885f50e7a 0x31646594123850a 0x43c09189a48277 0x50660089068247) (w 0x2aac19f815f1549 0x1cf439d89030246 0x398c0314123821e 0x1d3439541478e7a)) (q (w 0x19d44d482610e5a 0x18c78386a111e6 0x57e09180430e7a 0x18a09dc13b1211) (w 0xcd20c0c73d1e0e 0x73c0db81fd06da 0x1cf4031873f0102 0xfb480e8b96834f))) (q (q (w 0x162c0d380611a02 0x102c57a890716ea 0x1cec018873f014e 0x43c39e8063006e) (w 0x60403486df0d6a 0x19c41d885030086 0x1dc20d3c12302be 0x2ad47c88a810276)) (q (w 0xe841fa83a51c96 0x19c40d3812f0746 0x43c39d80310e7a 0x48c0af843b0d6a) (w 0x1d3c10d41a78086 0x2020dbc6530e62 0x3418284a911f2 0x9840db804d00c2)))) (q (q (q (w 0x29c6b8829504ca 0x69c67b86791186 0x60403486a1013a 0x48c0af86dd097e) (w 0x18c39d873f0086 0x12c4820400d8e7a 0x284c02b90408087 0x241c0218a2d030a)) (q (w 0x2ad47c8900d0ee2 0xdc39d80310e7e 0x1944087873d00c6 0x135a021c00d02ae) (w 0xfcc09085890a82 0x1940bb8df30ba2 0x5f4532404d9e0e 0x2e00582b48243))) (q (q (w 0x1c742f5804d1941 0x23ec47a8c6d16ba 0x1cec018873f0eb2 0xa140ab86511206) (w 0x1cf4031800d0086 0x159425d872e809b 0xccc0ce82bb001e 0x12c03080a71e2e)) (q (w 0x134164879b1a02 0x3c1c03280690e76 0x55c328873d00c6 0x17d436b404b801a) (w 0x23d45ae871d1f1a 0x15c10982850eb2 0x1cec018873f0096 0x3402181570ca2)))))) (q (q (q (q (q (w 0x2f8436b404b8e7a 0x2fac38e8f8d0242 0x2c7c6404d850a 0x23d45ae871d168a) (w 0x16ec5fd83a50ebe 0xc439f804d06da 0xa1478380370e76 0x1cf402580630086)) (q (w 0x340ab804b0416 0x1ad423f86ac8017 0x3ee461783f50ad2 0x17d439f873d1b02) (w 0x4c2021c73b0062 0xe8413881cf054a 0x121c23f8f070b12 0xda46c983cb0ad2))) (q (q (w 0x283a025c73d00c6 0xbec19b8a0b008a 0x1cf40218909107a 0x26ec01b873b0062) (w 0x2c39f804b014e 0x2b942fa84b10192 0x1cf400683691b26 0x44c39d8031021e)) (q (w 0x10e39e80631cde 0x20f41cc89091ad1 0xfd420d8cf3001e 0x29c78b83330d2a) (w 0x81c06480e105e6 0x2b942fa8f07058a 0xc439f8d011da6 0x39bc00580370e76)))) (q (q (q (w 0x43c39e8063001a 0x8ec509404b8086 0x1ad433e8e9d156a 0x35b41cc8cf7132a) (w 0xdc01885551e0e 0x106c007850107ea 0x29c78b83330d2a 0x43c39d804b00c2)) (q (w 0x1cf40318e6f0086 0x392c82040438016 0x338c1fa802d018e 0x3d6c1d2888f138e) (w 0xf642e585cf03fa 0x34ec58286b50876 0x1cfc5878cd30072 0x8fc2aa80430062))) (q (q (w 0x1cec2ea8061014e 0x1cf40318f070016 0x265407a8106805b 0x1754016905916d6) (w 0x18c39d80310e7e 0x367a016c0430e7a 0x195c511899500ae 0x33a414987ca8073)) (q (w 0x2dd434b86990c62 0x246c4f78831107a 0x16a448489070f22 0x10041698be10bea) (w 0x1cf40288033077a 0xdc39d80310afe 0x12c00889ec8097 0x369401b873b0062))))) (q (q (q (q (w 0x195c02b9041003a 0x34021802d0072 0x1cf439f873b00c6 0x1e845fa829e8023) (w 0x3439d801115ca 0x175401680430e7a 0x14b2008c73d00c6 0xc0c38d8b050b12)) (q (w 0x2fec0e883f104ca 0x3c1c6b68b0f0b76 0xdb43aa87a10aaa 0x1754021873b0cae) (w 0x18c006800b0022 0xa7c572400d8e7a 0x51c5ba8876803b 0x2e6418a86b51076))) (q (q (w 0x16a45518a091dea 0x3407990410802 0x2c2ea801d0e7e 0x18c02180110962) (w 0x38439e873b0062 0x48421f402d806e 0x1ad40a380a68073 0x27742fa8b990b02)) (q (w 0x410401689ed13de 0x2c2ea801d001a 0xc401b80630962 0x10c00880390e76) (w 0xcc346400b8e7a 0x1443e5400d80a2 0x760288b0a8023 0x17a016c0510f9d)))) (q (q (q (w 0x1443e9403980a2 0x12e02887b48087 0x136019805100f1 0x15e01980510f6d) (w 0x17e02880330fad 0x18e01980510fb5 0x1e6019805115d1 0x1eba063c0330f4d)) (q (w 0x1446b540c98066 0xcc11340f38066 0xcc3d540f580a2 0x43e01987b0820f) (w 0x1eca003c033000d 0xcc6b041218066 0xcc2b9412380a2 0x55e0288362828f))) (q (q (w 0x35120afc0331b09 0x14e20bbc03300a2 0x2d820bec03300a2 0x1446ac41818066) (w 0xcc20341a78066 0x1440ee41b780a2 0xcc1da41dd8066 0xcc1b041fd80a2)) (q (w 0x81e0198632840b 0xa105c0511a49 0x1441c3400380a2 0x1445eb421b8066) (w 0xcc0ea42278066 0x144019810883ab 0xcc02882368213 0xcc0288380846b))))))))) (q (q (q (q (q (q (q (q (w 0xcc0288430846f 0x91e02882fc8477 0x93a124c05106fd 0x102127c03300a2) (w 0xcc055404180a2 0x184c2ba84f08067 0x14655a8a9f145a 0x42055c05f0021)) (q (w 0x20f43184261818e 0x37247d342739e4e 0xcac58a878284eb 0x9fe5e08909107a) (w 0x2a8c74a8bf51d21 0x15fc3b7827f0c26 0xdc39e8903017a 0x3c7c69640bd8f2e))) (q (q (w 0x1de405e873d1206 0x2c68f80311d6e 0x904053427f8e76 0x1cec01883f50816) (w 0x2f4148c797006e 0x243098ab0817b 0x2a2405e82568527 0x1cfc39e82930d7e)) (q (w 0x3c7c39d8d1f0062 0x24148827f07d6 0xc4053892b0016 0x1cec0058d1f006e) (w 0x1afc1ba8e94817b 0xb3c0aa81db08e6 0x1da4266841b0632 0x3c7c05e814907a2)))) (q (q (q (w 0x1cf413f86b507d6 0x24005873b0062 0x288205ec2910f2e 0xf2448a41498aea) (w 0x126433f89891c2a 0x15d454a8a971532 0x76c1f5856d0e66 0x241c6368c590fb2)) (q (w 0x3c7c1f587791212 0x1cf414880bd06b6 0x1cec0058d1f0062 0xeec70240bd8012) (w 0xdec2c7839283b7 0x20f40a4857514c6 0x1fd20a4c3dd1212 0x170c08f8483021e))) (q (q (w 0xe9c3098a970b8a 0x1f8c0ed80c305ee 0x6ac07280e312a6 0x15fc430830f0622) (w 0xca44a9410f99e6 0x1cf43b7410f821e 0x95e18b859a8357 0x187c30e80c701c6)) (q (w 0x60213fcbdb107a 0x9fc533839301c6 0x347c01b873d021e 0x20f4418873b0016) (w 0xc8c496410f8fbe 0x1d240d5810f061a 0x2c68f80370062 0x2a8a087c7df0e76))))) (q (q (q (q (w 0x1efc483810f0c26 0xdc0a487df121e 0xc439e83dd1212 0x1cfc39d800b1a3e) (w 0x43c309906e821f 0x242401b81490fbe 0x347c018873d07ba 0x43e39f873b0016)) (q (w 0x2ba0a4c009017a 0x842057c0090e7e 0x6ae1b787c30ece 0x2bc35f813b1ba1) (w 0x6ac046873b0062 0x20f403f80a70e7e 0xa1c21b89090012 0x20f40a4807f0356))) (q (q (w 0xc439e83dd1212 0x2f439d800b1a3e 0x1972046c73f0012 0x2341ad87df0e7a) (w 0x1cf405e83dd1212 0x2c68f80310e7e 0xb42046c0090e76 0x375c043844f03b2)) (q (w 0x16a44ef804906ee 0x1cfc01386571442 0x2451485a5143a 0x87451180310e7a) (w 0x1fc169873b0016 0xdc04682db014e 0x9c769904c804f 0x24dc3b8890918b2)))) (q (q (q (w 0xb6c053807f043a 0x24046873505a6 0xdc018873f0e7a 0x2639d800b1a3e) (w 0x1cec004873d1329 0x1e741098d9e804f 0x331a03fca23004e 0x16942d489e70162)) (q (w 0x359c05889ec811b 0x2360468a770b5a 0x232057c47f0ce9 0x3c02046c3691b26) (w 0x2c683280d10c06 0xda4018873d15f6 0x2b9205ec0090e76 0x1cf40a180bd0b52))) (q (q (w 0x2f639d8009011a 0x16a44fb80b10285 0x2341b480bd1556 0x1fe03f80090e76) (w 0x10d2046c59d1509 0x2a5c0228a9b0426 0x2a5439d80310e7a 0x2c6004800b153e)) (q (w 0x2c058831b14e9 0x2439d81428163 0x19ca05eccc7180e 0x24d435a84e30cbe) (w 0xbc3478c8b09fa 0x27bc2d28a790426 0x15d400580091a3e 0xc439e8aa30162)))))) (q (q (q (q (q (w 0x1cf455185a90e76 0x3bd443180f0805f 0x16a45728d010c26 0x1cec004873f0e7a) (w 0xbc058857505a6 0x1fc01b832d01c2 0x50e11e806a81e3 0x340441d8ef50625)) (q (w 0x1cf43098ae510c6 0x2c42ba80090e7e 0x1cec017803705a6 0x18d4617414980fe) (w 0x221c48383130b36 0xfd413f41ab9076 0x4446c5839d1212 0x170c28783a50022))) (q (q (w 0x1d743e087cd0b8a 0x21844318ce90eb2 0x29c0d58b75173e 0x15d4173814901ae) (w 0xdc16980310162 0x1cec0058d1f005e 0x2f6c12b414980fe 0xe7448483f5107a)) (q (w 0x17141d281111b16 0xc45ba88610eba 0x1cec0058d1f006e 0x18bc2cd41ab8aea) (w 0xc40d58887120e 0x15d439d800b1a3e 0x20ac47d8d968357 0x218c3fb87df120e)))) (q (q (q (w 0xc406b80a70356 0x15d401b82d30e76 0x28246808ae481af 0x1cf40a4832b01ae) (w 0xbc01b80b10012 0xb206bc07f0e76 0x3241e283c30a1e 0x187c3ac875d0b86)) (q (w 0x1f7c5ba886109d2 0x28220a4c909120e 0x1cf415f8d010532 0x1cec0058d1f006e) (w 0x5940c2880e8423 0x277210eca0302cb 0xdc10e821302ca 0x3ec68085a5003e))) (q (q (w 0x2f0c03187c70422 0x16540a4816b0b22 0x35c18680e501c6 0x15d407880bd0e92) (w 0xdc16980310162 0x1cec0058d1f005e 0x24029402f80fe 0x6d4028890880a7)) (q (w 0x2a0402989f70426 0x2c01b873d1252 0x2aac03f82e70e76 0x2e6a017c009005e) (w 0x3440d940538a36 0xf044ac407f8f86 0x1d742e184b50966 0x218416e82df0b36))))) (q (q (q (q (w 0x241c7138bdb16ea 0x1a1434b86991212 0x10045ee8ec50c26 0x16a449e8aa314ca) (w 0x2a52058c0e10aea 0x1cf405840bd8b52 0xbc05e8d1f0062 0x2c639d80370016)) (q (w 0x10ec3f7815d023d 0xb7c1e086730022 0x1d74230867d0d2e 0x2ffc7218e270b02) (w 0x2bec2718613106a 0x2dd443085c50b86 0x15d42008be1120e 0x27944f789ed1236))) (q (q (w 0xdc018873d13d6 0x24820800b1a3e 0x4104058873b005e 0x6ac54440b18012) (w 0xb7c07188630b3a 0xd6c48380370e7a 0x945d040bd8016 0x1fd43f3804b0182)) (q (w 0x57405e811f0fe6 0x143c1ce88530882 0x1cfc2e285c30222 0x221405880f71a3e) (w 0x29c1ad88611212 0x241c5ba875d074a 0x23439d802f0016 0x1d745fe83bf0782)))) (q (q (q (w 0x2c68f85811d8a 0xc45f0890716ea 0x1fa012c0370e76 0x1fe05880090016) (w 0x1fc0058bfd1441 0x27ec1ca8246811b 0x28942d28a1d0026 0x2345fe80271246)) (q (w 0x31645ba802500fe 0x10045f08909120e 0xdc018873f0e7a 0x96058873b005e) (w 0x6140ea82591655 0x28040e2832b08de 0x43c52f86ff0026 0x1fc50d82d30b4a))) (q (q (w 0x1cec01b80310e7e 0x9439e8a670162 0xbc01284b7005e 0x2c00485e08027) (w 0x1fc1398a22804b 0x2a8c5328575004a 0xc439e8013152a 0xbc00580370e76)) (q (w 0x242403f80508027 0xbc01b8a6f17c2 0x2aac005873b0062 0x351c00480130e7a) (w 0x902004c0090026 0x290a005c78f083e 0x4e6908a11022a 0x3f4c2f6801b1539))))))) (q (q (q (q (q (q (w 0x99c62640259552 0xbe60a8ac6804f 0x1d6201bc4771575 0xcbc51f4051850a) (w 0x1c1a03fcabb144e 0x734092408d885a 0x236046800e8163 0x116201bc3eb006d)) (q (w 0x31643ec86370a6a 0x14c43b88909120e 0xf9205ec61b0d7e 0x35e3b580c18bba) (w 0x822078c87500f1 0x3d3a07dcb110592 0x1a4233410f86d6 0x2c443b3810e822b))) (q (q (w 0x3c4279412581a2 0x52619b8b1481e3 0x576031880903d1 0x5963c78c8f159d) (w 0x60e26781830f11 0xdc45088b6d17bd 0x1d0c5218183033a 0x10f4357826d025a)) (q (w 0x2acc35b861b0cfa 0x3642948abb1582 0xd9c499412d8f1e 0x364554812d1456) (w 0xbc410540d98f1e 0x2d04259883b01ea 0x28ac6de81970fbe 0xfd421e83190166)))) (q (q (q (w 0x14ac21282671486 0x5dc4518943084e 0x1adc00d8a9d0aea 0x186c20f8a591582) (w 0x3640128abb1566 0x1e3c3b5867d02ca 0x1dca059c741129a 0x1f1c03140d99dda)) (q (w 0x4b6362807881eb 0x596252856309c1 0x5de10f82690441 0x5dc0f780eb08d9) (w 0x59403585430942 0x83a0b2c04906be 0x1484270418381da 0x7cc0bb806b094a))) (q (q (w 0x1241af8165001e 0x276c04a80ea830b 0x30aa04ac35f0216 0x32246ca8705046a) (w 0x21b2075c6b708b2 0x33bc588419d800e 0x73c252806a8357 0xc7c488858b02b6)) (q (w 0x6ce64080d10ec2 0x5e60b881790219 0x10520dac1c516c5 0x14fc05141d5897a) (w 0x7ce024836b0147 0x11fc5aa84511545 0x118c5ce83050372 0x239c55383a50cfa))))) (q (q (q (q (w 0x1d2c64d8c85190e 0xffc55242098402 0x98c0dc8f970c2a 0x175458883050a92) (w 0x1284104904701f2 0x2b3c068848f094a 0x16ac0e0820115ae 0x162c2d387491286)) (q (w 0x1d244a18acf01a2 0x250c2d582010366 0x28a0d9c749159e 0x28e024836b00b6) (w 0x2b3c2d581b31412 0x6ce2d387491286 0x55606781551175 0x2b3c5888b8d208d))) (q (q (w 0x169c53283410383 0x8263a481b3125e 0x1bd2107c341177d 0x6b441782f90742) (w 0x9bc10790470baa 0x169c56781b904c6 0x1d240d9892f0682 0x19541638222841f)) (q (w 0x294478a8bac8423 0x184c7828aad1476 0x7645518baf1cae 0xd0411182190c9e) (w 0x9ac02783a08427 0x2be443182130dea 0x23943098575163e 0x6b408a88e711da)))) (q (q (q (w 0x1643a58aa3152a 0x844553899d0c9e 0x29941a080db041e 0x2d40d9892f0b4e) (w 0x276c2c4820900d2 0x16ac0248acf02aa 0x2ab2027c7491286 0x1bd45c880970126)) (q (w 0x218c0ec8bb3176a 0x184c2ba8b8f163e 0x45425788e711da 0x13643a58aa3152a) (w 0x267406a864f00b2 0x2240348749154e 0x1bd410a8a508127 0x844131826f073e))) (q (q (w 0x67c0ba81790126 0x1624104804f021a 0x29941a089db016a 0x1240d9892f0b4e) (w 0x1d24567894302aa 0x2c14231404f8b56 0x2ec44578b9d1682 0x2c9c2a184af0982)) (q (w 0x41da049caa30092 0x228c51d83af01b6 0x162431380950216 0x454049848f0942) (w 0x2a8c30986a3208e 0x2b3c0aa81b3125e 0x98c0dc828f03b2 0x1954024821104e2)))))) (q (q (q (q (q (w 0x13c2d587491286 0x75401e40938b4e 0x16ac02486550126 0x24e02787491286) (w 0x151c5ce86771821 0xc4c26f883b0a82 0x42c00780db097a 0x1624169832f00aa)) (q (w 0x9c40ec848f0942 0x267451d82630396 0x7dc0fa886b02ee 0xb1403480490c9e) (w 0x5940564055954e 0x25602485990116 0x184c169832f15c1 0x1e3c1ac40979546))) (q (q (w 0x86420c885081ab 0x113c47481d914a2 0x3544908d1f0d7e 0x16ac02481b3125e) (w 0x2a9c16287491286 0x169c54a85750c26 0x25c51d40d587c6 0x2a5408a857501aa)) (q (w 0x154551809500b2 0x24bc2d382c50126 0x2b3c4a181550366 0x13e02785ab0e92) (w 0x3a9c47d82eb18bd 0x184c64d868f0eb2 0x19543278aa71546 0x1294290857509c2)))) (q (q (q (w 0x2c440358a95208e 0x2b3c0aa804f1e0e 0x1240d9892f0b4e 0x13e3a489430b56) (w 0xdc453283270381 0x24bc2d38943009e 0xd0a02ac7490366 0x23d42008c6516ba)) (q (w 0x45400d8bfd1242 0x1d240d9892f208e 0x2c9a02cc5a714ca 0x1b645cd80df1dbe) (w 0x24e327804903aa 0x19c5cf82650a65 0x18e447383ff14a2 0x24c4ce874b0942))) (q (q (w 0x2a8c552864f07d2 0x299402486130c2a 0x216c571806500d2 0x299419381011092) (w 0x16ac0d9892f05a6 0x1642ea8a950aea 0xdc41af8a3b00aa 0x1d245678943009e)) (q (w 0x1d0c51d404f8b4e 0xa5436f867480ab 0x13c504405983fe 0xdc4156404f8b4e) (w 0x19e1a281b480cb 0x2c442ea823d0031 0x173c0bd40198bba 0x147c66c8e0d029e))))) (q (q (q (q (w 0xbd448c83a514a2 0x24e1a281c5105e 0x1a5c1d48ba70c49 0x209c3e4804b003e) (w 0x30c3f187e90302 0xbd40a283c3077a 0x2560e2834505f2 0x24f407b84c3105e)) (q (w 0x24c04f86ff068a 0x250c2d085ab208e 0x1d240d9892f0b4e 0x21745564093809e) (w 0xffc52882651bda 0x29941018a950c72 0x2c442ea86a30032 0x250c56780930bba))) (q (q (w 0x6602787490b4e 0x175454a85751af1 0x15e404a4093868a 0x228c4558c4d106e) (w 0x24c82386151122 0x16845678019154a 0x250c07b85ab0986 0x6cc49785a7127a)) (q (w 0x6637f804f0e92 0x175478a81391955 0x182a049c5dd1622 0x7440988290f8a) (w 0xef434b88ed0086 0x321c3a583c50786 0x16ac2619047190a 0xd1449e894301ee)))) (q (q (q (w 0x24bc2d381c50dfe 0x25602787490366 0x80c3a5848f1651 0x71404a85df0126) (w 0x2b3c00c87350dea 0x13c1a285a71286 0x663a481b3125e 0x254049c5df0d75)) (q (w 0x663a48acf0032 0x31c28988650939 0xb645ce88a50c4e 0x19c473873505ae) (w 0x19e0e283450e96 0xb64313800720a9 0x19a04ac73505ae 0x11d4250858b016a))) (q (q (w 0x130c2d08acf0032 0x13c2d3893d0b56 0x663a481b3125e 0x6cc49782d300a9) (w 0x170a02ac7490b4e 0x239c43080551a3e 0x175423c8a950e96 0x1a3c3489047012a)) (q (w 0x1cd439b86250c4e 0x24f42d584c30b42 0x24bc1a28e5d038a 0x13c0d98749159e) (w 0x1562d38019154e 0x1ad4033c4cd1621 0x175454a892103be 0x2562d38749159e)))))))) (q (q (q (q (q (w 0xa404a86eb00cd 0x6455382011cba 0x184c55188e516ba 0x2b3c2ea8a95103a) (w 0xd143a588e700aa 0x1d240d9892f009e 0x393453240678b4e 0x19c52883a700c2)) (q (w 0x1d2c4738b9f05ea 0xd1472e8029038a 0x6cc3a48acf125e 0x64553804f0402) (w 0x411a014c0550b4e 0x24bc1a280291936 0x2a9c02787490366 0x2c4200cc5a70032))) (q (q (w 0x33c032404f84c6 0x19678f8fba80ab 0x3fa033c3671c59 0x2fc13040958852) (w 0x6c40fd40978172 0xb4c24f8b14816b 0x2fe1a5893a8173 0x33e426805f112d)) (q (w 0x89a06ac12b0739 0x5ac73685c502ce 0x17c45ae885f0eea 0x19d4760872c81b7) (w 0x3fe16c811e81bf 0x3a080c7991699 0x2aca085c16502de 0xff4187410d8012)))) (q (q (q (w 0xd34081411583ce 0x2a3c2b781968207 0x4ae36d8d28823f 0x27432a80b91421) (w 0x13d204ec7290e5a 0x15d41bc40b996e2 0x2e450880dd03b2 0x6c54e8a2b14da)) (q (w 0x29fa05cc47d1486 0x27435a80b9020a 0x28ac16a801b153a 0x3c6c23e87411566) (w 0x2765368a4307ee 0x27205cc5450871 0x2aec30d80b90e86 0x9bc3a08ab30256))) (q (q (w 0x24c588826b04ca 0x31d452c8c430bbe 0x13bc07540939e36 0x57204ec459026a) (w 0x2e63098bb10512 0x37616584470225 0x41600480191539 0xc3a095c1a303d5)) (q (w 0x18a09cc1a305ba 0x38c0ab41459b42 0x1894178875a829f 0x5be0cc818282cb) (w 0x612085c6550215 0x2d20b7c05502de 0x5cc04383250e8a 0xd44210846902a6))))) (q (q (q (w 0x2d634b801c810f 0x49a0a9c41b0971 0x24400784f71396 0x2463398245047e) (w 0xc14180836503a5 0xb6406441278796 0x3c541ed805282e7 0x14e36d869d10ba)) (q (w 0x5d61cd823f1621 0x38ca0bcc0d12011 0x1af4153417b803a 0x13bc27582608303) (w 0xc60188ac88307 0x1132053c0a714b1 0x236a0c2c18b080a 0x67e16a811b0fbe))) (q (q (w 0xe7a0d6cced00d5 0xf343b38b11047e 0x6ce16982048363 0x6d64848237185d) (w 0x706309888b17a1 0x153a0e5c01b0209 0x69c2e341d39b92 0x63616d818c834f)) (w 0x39ac6a48e0f1de5 0x75656d852502f2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,51176981748309780735544665969199874052),(2,856754247476720975063967506451),(3,1842008533760098308),(4,249),(5,140204712665275),(6,940872817863847750213086461956),(7,13825851550),(8,1747438439814627332),(9,1116992775226982457),(10,981874339568910491),(11,981891931754954907),(12,121),(13,2089179),(14,1769956437951479812),(15,145140366901257),(18,16643981407),(19,124830741298040616528920658),(20,2072697),(21,1071985916011389090),(22,1783467236833591300),(23,14020660539472852377660),(24,17046683768),(25,1787965339641208836),(26,76171108344352201986302108),(27,1080992561953177711),(28,1842014031989407748),(29,819747499278868537),(30,596757225156414555084433989785),(31,124828527693225132896772178),(32,14943574136286976770052),(33,1823999633479925764),(34,69827377897575),(35,77380144857966264375058601),(37,1805985234970443780),(38,222656339492894),(39,139102516502693),(40,25503285373),(41,1148557009375551675),(42,7859218305039585222809),(43,224855362748446),(44,72846488553456567168852130),(45,905329640121639065),(47,213860246470686),(48,139650057699387),(49,217708537167902),(50,1139539912636825793),(51,7859182273494592553113),(53,13691617436),(54,1139543212648046712),(55,9371810783939551117471),(56,77380144857966262361792681),(59,1116998264529788969),(60,215509513912350),(61,1117009269243183173),(62,13171245517045613633572),(63,9150639002940380889145),(64,959373385405841557),(65,959367338091905177),(66,1144028117692047542),(67,4178654280033674109586094586896536),(70,70729761348287922366070938),(71,9335124487766491537597),(72,71939794188721955049586843),(73,5192928284428571933641171191439480),(74,77380661164105355500970137),(75,210472778704296257388619669508),(76,1612350795918270511),(77,4611956265194912890900),(78,18482006821439823091943128905371548684303678125333748434354180),(79,13020446739),(80,13577312605488443564077),(81,959377233696596121),(82,683372221236082405390422343701),(83,12483231802),(85,23576857594774246886965252),(86,4706088541220902511881684694409369),(87,1071986469458215077),(88,869297544567791779),(89,77078356169958568857403512),(90,14499703851815465615364),(92,886396200846194710691126198302),(94,4685981960860928368719),(95,4685909876325432614934),(96,139102516682941),(97,10182981046451145187346),(98,873797844385079445),(99,1751936541212688388),(100,1787965338231652356),(101,1148547663124029642),(103,945824577541238800366258470942),(106,7158192487895150117023),(107,1153060608667197633),(108,572017632728301606),(109,8376949634211537304979690423271478),(110,596758131887785350791488250025),(111,5192893617573557370556499038159016),(115,1941693),(116,38552297629426327288967101697735540889),(117,1240306482227077372061270933445048130124329326200811916878740459896836),(119,819754098429468729),(120,32039412254177979615526942),(121,225330175238654026754770034692),(122,145690525548574),(124,139101912670389),(125,633901773564495342407775617176),(126,190221820583962),(127,85231410343862726935412763),(128,1139543212715155637),(129,864783497633407033),(130,1785946),(131,1769950939722170372),(132,973128469260990032959909281796),(133,596751481651863140787316555929),(134,15436021862),(135,6936791018366443921556),(137,959378883769442473),(138,93695551342177711003418671),(143,1032516953986783234313620774962),(144,1823994135250616324),(145,314460346836157933512206548996),(146,9482765981702570713241),(147,7121285485099551572116),(149,107605245117662175701565479),(150,14462819373070820950046),(152,986394983572717723),(153,9445818464107142906029),(154,13355929156956256428111),(155,4612194985665668849737),(156,107605835413450544845873187),(157,210563859537993),(158,53175285961234361156121588086444720160),(160,25703719019),(161,1058458074095050908),(162,30830486299436118354182174),(163,216060678782980),(164,93695551328666362029875225),(166,77077913200373682459181209),(167,255037108555435528681691471876),(168,945878073062303178507988336680),(169,113262651236539),(170,7859218300091782897817),(171,31132459499919444575141892),(174,23576045938032805247467550),(175,1787979085415464964),(176,9150269673678358126647),(177,12986944728737795006495),(178,114861087508179586424184885),(181,210015244501039),(182,115463853326510728799469599),(183,70125556755953532657803417),(185,14647012061241271402500),(186,9335110964320205766843),(187,8560118007651766681736),(188,959370086871015577),(189,277323052425806766473933455364),(190,8376949636931952490052127621267486),(192,13577312604388931936303),(193,264946674236677399775751061508),(194,96718751479049958212435999),(195,1153060608600088757),(198,29621708139352918277414934),(202,1630372891680661578),(203,1878059875398467634),(206,1463706165060976644),(207,242663753787876050948525039647),(208,210015244656719),(209,195720317820963),(211,57491017589528414231036787307671994372),(213,1139539912636743867),(214,8781713157804315213980),(215,126034132481866612198375459),(216,9335110964320205758618),(217,419241834279351912785577028520047546613764),(218,1039908021006660152309083185156),(219,1765453939111059511),(221,1932097572764778528),(224,37783101291033666026692658),(228,10773132750418941878306),(229,2089050),(233,4686035996357056487477),(234,959372285894271129),(235,596759038729724008855957414057),(237,96717644530288698027581469),(238,65139311478969251879665820135684841518),(240,1612358492499599401),(244,10846928735012546469922),(249,7859218304490634813593),(250,70126220802706440843501704),(252,614074481177551579073395228692),(254,940872817863699114383624331268),(258,3434429106416450869539447017735310893088129028),(259,213860581916676),(261,6287802016356599351717242599784452),(267,1080992568865448047),(269,2576101250941131395784070798860322),(277,4612172461069321281586),(280,52178243255081260602010120081843200026),(282,31608596910420216748407497223438236767691204739076),(284,1720444883825385569),(285,1765473183786131486),(288,1153060605781328059),(289,11585118260682169860122),(291,7261417106010473940115023638896644),(292,614054530138126393590352691218),(293,562985691240636457),(294,628948501844129330158283505746),(295,151403794983923315560061133181573522224863380457776682228179574788),(298,131953275003048),(301,9150512907099087233144),(302,140201558532283),(303,614082641869839596455638401188),(307,1116994974384062515),(314,4686035996356653801525),(317,1914091971288031279),(318,8032626518523525427445013003173920),(321,3984938117768413618217),(322,15704498285),(325,72846488539946319787458718),(327,8892235973167320187033),(330,126456052408487),(331,131407411994782),(333,272377942098493339841698537508),(340,108208011521562439939194918),(341,1715924790650994720),(344,11215908654132681343016),(345,53175285961234361156103573687935238176),(347,11216124835161333661736),(350,61662338072320388378099860),(352,127244054709397895025958953),(353,1612347497383387183),(358,864788446912544936),(370,1878102211830980715),(400,572025879535509564),(412,1135035760232996921),(413,864791194214801465),(414,68727060881444),(423,1873567271155982433),(425,846777347407716521),(427,102814672478269),(430,495455339551440964),(441,13578415989046484197455),(454,11584929111147557642266),(469,208915598368797),(476,1603335347977494563),(483,14094924830806597451855),(484,1612358492500017231),(486,1153060608600088763),(489,7527113854721228750996),(492,76775607953990680858509482),(495,106115020071065),(498,139101912703165),(500,139104127639708),(503,14093884486097931083823),(519,1720444883153936415),(523,1071985916615409820),(541,132507192090782),(545,130857723322573),(553,53174312725014208473401163096372215840),(554,71335294173751263377039523),(555,1067470222628659369),(557,58337681405931763935813792),(558,11990861072357764194370),(568,4612172440176251281444),(573,4612172442925231693850),(574,1116998272919437369),(575,11476992165),(576,12027736557651680100423),(582,1040442578087477443),(585,959370087005331609),(588,572019281996030025),(590,11953868503918762827842),(621,869298094726267039),(626,1612349146650714147),(628,1878057675569782834),(634,767597786244073872459924201513),(638,4612172458870298001482),(669,918840439607877786),(688,12396716465226540220488),(696,4686036005156035502171),(704,572025878461554747),(712,1720444884228038747),(731,16644636824),(734,14130701413051953242153),(764,68726657818669),(770,38387010757986372681130037),(771,129758144356522),(798,29621708125842119395303462),(806,196819964190787),(812,4612194981814492168239),(819,1720444884228071486),(849,139104395894977),(853,138554573168874),(891,195720250826797),(900,1720444884227596335),(908,1860040527677186101),(924,237501088940082),(944,959370087072440473),(968,4686036004055584063548),(980,1153060609002741948),(988,27985420396),(991,3547457),(992,208915598319661),(1004,3416427),(1006,233103042428978),(1007,231453774987314),(1008,72844901930781155104465056),(1010,3219733),(1011,3252501),(1014,7416460405278793474198),(1016,572019282264440900),(1019,235302065684530),(1022,25703719025),(1024,3219749),(1026,140204376522806),(1028,3252519),(1034,3547433),(1035,3186987),(1045,3514715),(1048,3449141),(1050,208915598417965),(1051,3547445),(1054,3449143),(1058,3383611),(1059,3416379),(1062,210015244394575),(1070,1148557009375559868),(1071,3383643),(1072,3416411),(1073,229254751731762),(1075,3219781),(1076,3252549),(1077,70125113998057619821199513),(1079,3252551),(1080,1603343596931948585),(1082,3219787),(1090,3449173),(1092,32644797429120939409686569),(1094,626469599635503999223128817820),(1100,4685968444013859700768),(1103,3514721),(1108,4058747620859293802546),(1117,7416419872882147139732),(1119,3481963),(1120,77380144857966262831407275),(1124,10182981076687983411221),(1137,1058448727910678691),(1153,15705358435),(1160,828761848514101396),(1162,3320792278522405650501),(1166,9298240007917838893258),(1168,17047683198),(1170,37782916629923850497703956),(1173,4685914399168258334775),(1175,16644472884),(1176,58337681405927365620785305),(1180,4685954936513512489010),(1185,2031768),(1197,1135043461243666541),(1203,1342130966160039973),(1210,55617229322867031479206024),(1213,77378373754336014174068891),(1216,1720444882952609847),(1220,195720318378052),(1230,8855482102657811251336),(1236,14027415752),(1382,117110941851801),(1383,2031828),(1387,864791195288543289),(1388,1116998272918429749),(1389,117111143178393),(1391,9150449850652828827709),(1400,1711436585125814325),(1401,1711436585461358645),(1402,1720444884026351671),(1403,869299194237984922),(1407,1720444882751332407),(1408,231452701007907),(1415,132507057873052),(1416,16980287660),(1419,9372062984418702459000),(1420,3481957),(1424,2941239),(1429,4611956265194912890916),(1436,1630365194897940522),(1438,1342104578082299938),(1440,195720318345252),(1447,1657393389933281360),(1448,4685981958111276785714),(1450,195719982514212),(1454,3383679),(1458,1117025214779031651),(1460,14093884482799194873915),(1463,1148524020402397338),(1466,3416445),(1470,4685981960860928294960),(1474,1603350194404778020),(1476,1720444882952659003),(1477,210015244378174),(1486,3416421),(1487,3416373),(1492,1720444883153936439),(1493,210015244525630),(1497,196819964190790),(1505,1720444883556876367),(1506,25502392433),(1508,190222021910554),(1512,1711436585461358651),(1518,1720444882952658999),(1519,1603340847884443689),(1520,1720444883153985591),(1529,1071985916682657955),(1531,8892402629444485013660),(1537,1080993668713291980),(1541,96717644530285399425548319),(1545,38387453335714659312222246),(1551,1612347497383321641),(1552,1603340847549096009),(1553,1612358492768493606),(1555,486442641329258546),(1557,1459212463790161989),(1559,210015244632161),(1560,1720444884228071521),(1562,226506643882020),(1563,210563725279268),(1567,1720444884228071518),(1574,227055728476210),(1575,1860040527677153333),(1577,1612349146650828835),(1580,3449191),(1581,3137895),(1588,572015983461122086),(1590,3449189),(1596,1558330689530323026),(1597,11363487116369903132708),(1598,1612350796187099206),(1604,13355938164705535516714),(1605,572025879535648862),(1606,572025879535534140),(1607,1153060608600088769),(1614,210564865859637),(1618,1153060609002479789),(1620,13577312604387119996969),(1624,15532644931812305838116),(1625,196819964190793),(1628,3481969),(1630,210015244181535),(1635,1736904),(1641,1085498367852109997),(1642,10805797016),(1645,1720444883825385566),(1646,14093884488297558581339),(1647,8560118009301033877541),(1650,1720444883153903647),(1652,208915598319645),(1659,1062978718233223341),(1660,9445818463007429746864),(1668,210564866203708),(1669,4685981960310501056553),(1674,959372835851509917),(1675,4169459615445604016169),(1676,23891640325),(1683,563009331411722281),(1684,1139541563380416668),(1688,210563054059570),(1689,14094370921041806483550),(1691,1342104577746755623),(1696,1558295504554115098),(1700,1139527815861182617),(1709,77380587624847382743548010),(1710,12765570287405265018909),(1713,38386973733882840616443929),(1722,869299194237984938),(1729,13355938164155175510058),(1732,29621708125840470060711961),(1734,25502392397),(1738,1657386792662081613),(1740,1603340845535633449),(1748,1603340846676647972),(1751,136355146301539),(1753,486442641329111076),(1758,4169446102448839639090),(1761,11806208974138999431207),(1764,229256563482677),(1767,210015244476478),(1772,1603350193733214249),(1773,9150639029325103300719),(1784,1062978720179380399),(1786,130857723322443),(1791,139100570427549),(1797,112162938249370),(1799,112162871140533),(1802,1630365194897940554),(1803,1139515171880214698),(1804,77380144857966264442167465),(1808,107605761446326966176481300),(1809,6789221562228831101064),(1810,14093884491595489140783),(1811,572011034853228594),(1816,68727060840516),(1818,195721459228708),(1820,1720444884227645487),(1823,14093884482799194873911),(1824,70124486750212318741995656),(1828,1720444883153985567),(1830,1148557008972718273),(1833,1720571878760570927),(1834,1878052727767580746),(1836,2089112),(1839,959370086870974617),(1840,1071986469458370723),(1846,1720444883556900943),(1848,11363757335096324431908),(1849,11437553315291949621286),(1867,195720318345284),(1870,572025879535648830),(1875,563009333626552370),(1876,563009333626576946),(1880,4686036004055584088123),(1882,572025879535640670),(1883,38387453497865138430525490),(1885,4686036005156035239995),(1887,10404224894390134603803),(1890,4686036004055584088119),(1893,1873567271356948535),(1911,4685968447312394436646),(1924,9335137999664885350570),(1926,7527140881267734954138),(1929,1148557009375371451),(1930,139101912670395),(1931,112163139592379),(1936,112163139592373),(1950,869298094726373530),(1958,1148557009375371445),(1972,1736856),(1997,959372836119945369),(2002,9372062987717371166783),(2006,869298094457921700),(2007,918840439138066596),(2013,2031816),(2021,918840439406518426),(2041,9372081032906099441784),(2050,7822239241349198676025),(2056,9371765743541136859193),(2059,3137899),(2064,777501304935034428973220593690),(2065,918840439003709588),(2073,918837140468826260),(2074,869298094726373546),(2083,16912449657),(2098,959372836052836505),(2102,15385080012813586153514)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2474032 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240ecc17904bd 0x47408c818283bf 0x244a68a591576 0x7de374800e83d7) (w 0xf3c165897b0739 0x19d20fdc793083e 0xb640c140918122 0x15d401285c28307)) (q (w 0x7fe004801b020a 0x29b2101c0090b6d 0x2419d8a4302c2 0x2440a58b0e82c3) (w 0x107c5f98b6f024e 0x171a0a5c6db19a6 0x110c07c420989c6 0x1a743c686db0ed6))) (q (q (w 0x1b6c0ad888c841f 0x2174047820f00a6 0x7fa029c6db0d3a 0x1fdc415808f9bea) (w 0x15d436d874304ce 0x2acc309801b020a 0x56e00480190e82 0x138c3fb882b0b85)) (q (w 0x52c515867305a6 0x9436d87431486 0x184c00d81050aea 0x6453687411566) (w 0x3a9a0adc15b0012 0x2842107c00904ce 0x52c0fd8a2b0506 0x56c33e8b0f041e)))) (q (q (q (w 0x290c55985750c26 0x29b456387430e82 0x14c00d81050032 0x764567414b8012) (w 0x242228b410372 0x2455485a913ea 0x7663a08ab282b7 0xb4c5158e0f02b6)) (q (w 0x23ec636869f1486 0x19f40a58ea70eb2 0x1d0c0048053158e 0x64c0af827c82b7) (w 0x39c410281bf038e 0x2b7c515847d0496 0x15bc39b894d088a 0x24521857b0afa))) (q (q (w 0x6c2ba81048327 0x56c30981d883f7 0x56e00c800903f6 0x184c0ecc5751d4d) (w 0x245638ab304ce 0x19f40ad87430032 0x1d0400d810500a6 0x57c0c8827c82b7)) (q (w 0x1f7c0df81c70326 0x290c23e82d318f6 0x28ac5598613129a 0x2b7c3ae88fb1062) (w 0x77a0c9c009088a 0x23a0efc493015e 0xe943ae88f510be 0x64563894303be))))) (q (q (q (q (w 0x3eea047c009088a 0x77e00489430146 0x52c0ad86db011e 0x1d0c0c9408f80a6) (w 0x2b7c3ae89010f7e 0x1bfc00c8aa9158e 0x14c0a58741088a 0x804047801b020a)) (q (w 0x92c402401b8012 0x645638a111456 0x14c0a5808f0036 0x5a475f401b8012) (w 0x2b3a029c5c30b92 0x17a00dc0090036 0x2b3a047ce4902d6 0x243a3414b8012))) (q (q (w 0x64e00489f482b7 0x2a3a0fdc0091455 0x2453f42058012 0x8460048ac6841f) (w 0x2b02109c0090f3d 0x2452142158012 0x8760048aba8433 0x29b210fc0090f45)) (q (w 0x244a642218012 0x8de0048aa8844f 0x2d9211ec0091421 0x246ad42458012) (w 0x95e00489428497 0x1da12cc009125d 0x247dd40778012 0x996004892084c3)))) (q (q (q (w 0x97a134c009162d 0x24810425f8012 0x9b60048ff284d7 0x2b7a139c00915b1) (w 0x247d2427d8012 0xa0e00484f484ff 0x256a12dc00904b5 0x2403d42878012)) (q (w 0x7e600481f880f7 0x36ba144c0090551 0x2412642918012 0x9260048248849b) (w 0x9a133c00904cd 0x2401740278012 0x2ce00480b2805f 0x4a012c0090049))) (q (q (w 0x2423e40138012 0x1fe004807e8527 0x24a08fc009023d 0x246ed40938012) (w 0x336c80b8b388013 0x85c10a810d043a 0xa668088030842f 0x84214fd0050409)) (q (w 0x77c0a542a1a08e 0xa961b282bc83bf 0xf2034c06907a5 0x136c037403d8c9e) (w 0x86010809680df 0x37204bc0e5029d 0x36340fe40dd8caa 0x3a632780e881cb)))))) (q (q (q (q (q (w 0xa084cd190211 0x94c11a40018002 0x8e011824e8007 0x4de34086b7026d) (w 0x4120a7c4fb0209 0x140408241fd8a06 0x93e2ec8104846b 0x412153c5d50209)) (q (w 0x4a4082412f825e 0xaa62e781048253 0x412156c5db0209 0x174c08242b58bae) (w 0x41609881048573 0x5200bc5bf002d 0x16fc2f140158b7e 0xaee2df85e68263))) (q (q (w 0x24206bc78f01ad 0x1cdc02940919cc2 0x616b800080a7 0xa0a8c151056d) (w 0x8c386400384f2 0x864198823c8047 0x694001403b8076 0x365438284ef1856)) (q (w 0x18943348b39026a 0x2e7443087d911a2 0x31f41ae88af18b2 0x87433f82148007) (w 0x29c17081ea84f3 0xaf62bf814a856f 0x1a8c049c0930f51 0xa1c3c682bd040a)))) (q (q (q (w 0x241c5b442bf84f2 0x357408c838c858f 0x2aa167c861108e 0x198c2e3811b0232) (w 0x69a08cc6cf0da2 0x19b42e1822d0af6 0x1cdc2e083908237 0x171415b8eb6834f)) (q (w 0x21842f88118845b 0x218430a811a8233 0x1a1c34481190fb2 0x8dc2f88227043a) (w 0x8b208dc2bf0062 0x46408d8665034e 0x1854113884710c2 0x17c410e86890d0e))) (q (q (w 0x8841fd8383046e 0x88416382bf0062 0x46611b82bf0062 0x46e0fd874504e5) (w 0x241c43085750b85 0x8dc01885f10eea 0x8b63a2827e834f 0xafc0188009034e)) (q (w 0xaca0d3c21d0cc6 0x8840fd811b038a 0x9ce1eb8e5e8237 0x64c31381b90236) (w 0x77430885b90996 0x243c636889f0f7e 0x62c3bb8909121a 0x744148079080a))))) (q (q (q (q (w 0x17c411082270086 0x3f608b80fc8237 0x45e11b80310be2 0x7ec1dd81c50279) (w 0x80c31381b904e6 0x220c2b084c30996 0x45c02680571052 0x218444f87bf0c22)) (q (w 0x241c486890f18da 0xc42f887771212 0x8b411082370322 0x1a1c33f86150236) (w 0xafc018821d0d12 0xa1c08c80a7046e 0x45e2648bb280af 0x158443f80fd00bd))) (q (q (w 0x89c44c811702f6 0x241c430890918b2 0x2aa07ec5f119b6 0x3f408bc1910316) (w 0x19fc02b810d044e 0x88410e86890d0e 0x81411b82bf0062 0x3c541d04057834e)) (q (w 0x19b408882250bba 0x241c43087d90b8e 0x87427685f10ee2 0x87430a8057014e) (w 0x46411b82bf0062 0x15e0d38287040a 0x57c2e380ff0fbd 0x1ce039866d0452)))) (q (q (q (w 0x95a07ec1830fbd 0x57c01640ff81ee 0xa4c302800103b6 0x17c4110822703f6) (w 0x13c70b411b8432 0x21408d83d71cbe 0x13e0c982050062 0x1ca042c3d70925)) (q (w 0xb43fa815f01fa 0x185400081db0096 0x55408540739062 0x1d140868cb3041e) (w 0x1cc1938077047a 0x64c027808503f6 0x1854113808901fe 0x316441880a7040a))) (q (q (w 0x243c3df87d91212 0x100c3bb890710c2 0x8dc01885f10442 0x15d463c808c809f) (w 0x1dc192823d03de 0x3b40fd8073064e 0x874113825b010a 0x3c0538221040a)) (q (w 0x1ba039c19304ee 0xf5c72f8b1104c6 0x18540c980730236 0x242441880a7043a) (w 0x81448787bf0fb2 0x100c3bb890710c2 0x3c01885f10442 0x15c02780ff04ee))))))) (q (q (q (q (q (q (w 0x1a1c11b8119034e 0x87415f82790d12 0x4ec11c404f850e 0x15e10e810d0012) (w 0xa1c102804f054d 0x9e414382050d46 0x93c1f2404f857a 0x54062406f8ed6)) (q (w 0x93c0354015802e 0xb4c3a18218802f 0x89478a839a80e7 0x5e156801680ef) (w 0x1de28480771b05 0x8da042c2251ae9 0xcb40c9408d8b4a 0x3b6208805e818b))) (q (q (w 0xe8207ec12f0739 0x5fc71140ff8222 0x46600c82188217 0x22c2b2828b0159) (w 0xf2045c6550596 0xb2c14e80ad0dc6 0x34a208dc28f0caa 0x8d4339413b8d6a)) (q (w 0x386467c81f6827b 0x9620aac7930596 0x5920bfc119065e 0x13820b2cb9d16ea) (w 0x1c3435985570a4e 0xac11182a3058a 0x1ad405383f517e6 0x241c3b88ba91756)))) (q (q (q (w 0x19f41938165119e 0x84402481fb042a 0x12042cd402b8d56 0x3894031830b10de) (w 0x241c0d08ce51756 0xac3dc8733110e 0x84402284c30cfa 0x1274314402b842a)) (q (w 0x15dc01c82f110da 0x1f043ad8d8d19d2 0x3aa45ce8b7510c6 0x193c012802a8073) (w 0x52a015c23704da 0xa6401583e900aa 0xa4c00981190032 0x1c240df821a8307))) (q (q (w 0x189437b866b032a 0x22fc3828c3f15ea 0x309c46789071146 0xb4c4318c4d0fba) (w 0x15b415382048317 0xdc148818b0aea 0xa4c015818300fe 0x7ec33e81190026)) (q (w 0xae14c8019042a 0x31343a086130219 0x2f1447a81cb0aea 0x7ec16982150422) (w 0x60e00c802b0232 0x60c0c5ce4d0295 0x2ca0c1c2930056 0x64355829301ce))))) (q (q (q (q (w 0x432015c02b0306 0xac13040e78e82 0x32f428480f08057 0x185c2718b5d123a) (w 0x23d435a86c70d8a 0x1d646458ea709fa 0x15d43308211042a 0x3140fd40f18bf6)) (q (w 0x88a062c11901de 0x12432a8e4104e2 0x4c14982cb04c2 0xae062802b064e) (w 0x22a038c11b00e1 0x4f201ec03d0112 0x169410740898dda 0x3be1558ce88117))) (q (q (w 0x38e4672812d0ee1 0x4b6363812c827b 0x54c0078f1701a9 0x19cc11a81fd029e) (w 0x8da06acdf11cc2 0x3c320a7c17f0116 0x8fc67b81530552 0x69e2ee814a8307)) (q (w 0x30fa0f7c29512e9 0xb4c03f82911a62 0x7de08c817f03f6 0x4c40cd81591175) (w 0x3c074893082b3 0x193c0fa80891806 0x181c0c140e98092 0x1154074824d03de)))) (q (q (q (w 0xc9c012856d03ee 0x53c024817f042a 0x1db41f280c50056 0x69c156806b058a) (w 0xc9c0ac82930026 0x69c00980c5029e 0x72a074c29f0526 0x3a414c415982b2)) (q (w 0x3140a7832702b2 0x3a60d382930026 0x12422d810b0fd9 0x6c2085cb1107ca) (w 0xfd444980a718f2 0x389c3ef81f71256 0x4640fd82d30aea 0xa6415385f1042a))) (q (q (w 0xac11b80e901ae 0x43206bc17f0526 0x184c1488d29052e 0xc9c085819901ae) (w 0x3a402a81a702fe 0xa4c00980c5029e 0x7bc327886a81af 0x2c4416280d704c6)) (q (w 0x124149832701d2 0x35e0628013029e 0x2d7406a8981014d 0x3c464588f50d6a) (w 0xa4c136868f0eb2 0x4640fd82d30056 0x35c10882150eda 0x5fc01240e982fe)))))) (q (q (q (q (q (w 0xe448340e981d2 0xa4411b8c2f0073 0x89c074804f006e 0x130c08c81fb05a6) (w 0x5fc06b8211029e 0x138c065810c81d3 0x7640ff82910c26 0x23d442f81cb0422)) (q (w 0xb4c015868f178a 0x84410a811903f6 0x5fc074803101ae 0x35e6e48eca8197) (w 0x57c074c1e5035d 0x339448489070fbe 0x7440f80790466 0x362021c043005a))) (q (q (w 0x36620886d503ce 0x982085c1fd0ce5 0x1e4c04a81550caa 0x17ec13a40958596) (w 0x7ec06580950532 0x4c062802b0232 0x10a0a7c17f0526 0x6d46748d8d1cda)) (q (w 0x8dc13b81b904a2 0x195405682231c82 0x89c19382610092 0x32c04a82990596) (w 0xa4c00980c50056 0x1f7c48488fb029e 0x7ec08c82d30aea 0x982021c62d02fe)))) (q (q (q (w 0x32c021810d007a 0xa4c00980c50056 0x16410e404382fe 0x2b408681ed0c36) (w 0x98401e8655051e 0x5fc01580c50086 0x4c14980cb0596 0x1e6403882608087)) (q (w 0xac06280430422 0x4c14980cb02fe 0x2560eb86728087 0xa443098245021a) (w 0x5fc01580130526 0x19d410e414f8196 0xa3c08682951272 0x53c399803d0236))) (q (q (w 0xac06280130526 0x32c08c81fb05a6 0x9402181cb0532 0xe411c411b82fe) (w 0x84402c807f009e 0x1c408681ed0f32 0xf432a828f015a 0x8dc08d85a504c2)) (q (w 0xb2c02181cb0532 0x89c0fd82d30196 0x464062802b02fe 0x412009c2930026) (w 0xae094810b17ee 0x37c40a980fd001d 0x2bda007c3cb0112 0x167c10240398122))))) (q (q (q (q (w 0x10e250848c807b 0xc202cc7191869 0x1712038c23719ba 0xa03fc7370712) (w 0x874027810d0d6e 0x2264818227046e 0x882056c5f300f1 0x43a01dc03b15ae)) (q (w 0x352401d40c587ce 0xf9c1a9403b82c2 0x2c42065c03b1622 0x64c041849304de) (w 0xec065823d0692 0x74408140838442 0xc0417f80d300d6 0xec19380f90926))) (q (q (w 0x1a201dc5dd0106 0x171413380d10222 0x16a42ba8e270326 0x38fc2f8890710c2) (w 0xa4411b82a71622 0x20e10c82210802 0x60400f855901e9 0x233c1068c0b1952)) (q (w 0x22ac5ce88150f7e 0x162c0dc848f0c56 0xabc04584c31cbe 0x3dc06880c5047a) (w 0x8dc58883e704ae 0x87410c82210076 0xc47a68215009e 0x16a40c9401f8106)))) (q (q (q (w 0x3c22041c2370077 0x1a41ec81110412 0x98c12f408b847e 0x29c14186d91a52) (w 0x241c41e88610116 0x38fc2f8823d1212 0x2c442ef8767024a 0xc404180d1054e)) (q (w 0x8641108f4d046e 0x87a045c01f030e 0x22c00f81871cb2 0x184c09d829a818b) (w 0x1d040dc8263021a 0x49411e82af1cbe 0x31458885df0ece 0x61c10c8221043e))) (q (q (w 0x7e0458215003e 0x2c441f3849304ad 0x10ea00fc019003e 0x22015c02b025e) (w 0x943b88775045a 0xbb4175844a8117 0x219459e8c2b0c52 0x13bc06480c71036)) (q (w 0x1d14004866b0cd2 0x89c1c184c30afe 0x241c3ec8c6d009e 0x864580890f0f7e) (w 0xb6401282210c0a 0x87415385750fbe 0x7c0fd808b1212 0x13bc2768248818b)))))))) (q (q (q (q (q (q (q (w 0x31420184050b86 0x15d458087df05b2 0x24244838861054e 0x98410e82910116) (w 0x9400f81fb0442 0xfd40d5408b8032 0x8fc07f40c58eea 0xf3458887670b8a)) (q (w 0x31448388610197 0x9404582a70aea 0xfd40ba408b8032 0x22c13240c58eea) (w 0x10e0fe80428117 0x6cc07ac7450431 0x4743098617021a 0x9ac1538e27059e))) (q (q (w 0x24244838831108e 0x15fc0128b891ac6 0xfec16a8237044e 0x88404580a7074e) (w 0x99400f801903f6 0x3de3488c208117 0x1f644c480770939 0x6040f44077973a)) (q (w 0x1dc45788cf0512 0x41c2178865100e 0xb5c16c8219018e 0x13c309822705a6) (w 0x85408686b71a2e 0x68c0754077843a 0x9ec44982890142 0x22bc4678b19117e)))) (q (q (q (w 0x65c3ee87df184e 0x1adc25a84b300ee 0x89c027821d0112 0x72c2ba8215046e) (w 0x22a03bc10d0c26 0x181c12e40898e82 0x2c4411f876502ea 0x22403b83cd0ece)) (q (w 0x98426180190442 0x3c4c00f82590afe 0x2c8408a40778116 0x64405240998132) (w 0x24e3c68092814b 0x2ecc06187e50475 0x25c07181db05ee 0x215c41681e5115e))) (q (q (w 0x18f4431818d033e 0x89c2ba8d89004e 0x2641fb8613074e 0x43410c80a705aa) (w 0x15fc0098093042a 0x88403b82370396 0x22400f808b04b2 0x7e04587430032)) (q (w 0x170a013c2d702e5 0x52a03bc5fd0a6a 0x2f7407a401f803e 0x22e65280168113) (w 0x2b2049c4e31ca9 0xb4c08f40978bde 0x188a04cc10d0432 0x15e408340ad828e))))) (q (q (q (q (w 0xfd40428b388187 0x1272042c6670d72 0x1f640ca40f98aba 0x1bc354801681fb) (w 0x1be351801e802f 0x300c0bb864309bd 0x177402a83e900d6 0x52c12b83710092)) (q (w 0x3fe130864f003e 0x123c1628cdf0c51 0x177402a899d00d6 0x31b412b83710092) (w 0x85400f8c311212 0xa440a5864f046e 0x98407f804f043a 0x30405940498032))) (q (q (w 0x7c0a580490062 0x19401e40498032 0x15600c801f041e 0x7ec1698b51054d) (w 0x52c012825700b6 0x8640868215003e 0x15600c804900aa 0x7c02a818b0061)) (q (w 0xcc49c40558032 0x19344108825040e 0x7941298c590562 0x3645be82171212) (w 0x8dc0128c3118d2 0x89c100801f088a 0x87435b804f0432 0x854024810d00aa)))) (q (q (q (w 0xf8405940338032 0x2ca032c019003e 0x1bdc01082f7074a 0x2c6441b849b18a6) (w 0x1ce461388af0966 0x81404c8dbd0fba 0x43435b8613003e 0x4c0e58575042a)) (q (w 0x86403281fb05a6 0x219c61540218032 0x29c1058e15036e 0x12d4259883b117e) (w 0x1f74613857f0016 0x846de88a910c6 0x1940fd801305a6 0xcc01881cb0aea))) (q (q (w 0x154027821d0d6e 0x89c10a801f0432 0x64024810d0c26 0xb5406580a68043) (w 0xf841a98b108067 0x7c012803303f6 0x241c43088630aea 0x8430985750b22)) (q (w 0x52c0248215021a 0xce0a582a70032 0x2f4483891501f9 0x9424c8c310fe2) (w 0x15fc00c8215046e 0x1f6465c80ea80ab 0xa0412984b310c2 0x2df4483890b0352)))))) (q (q (q (q (q (w 0x85c00187f1017a 0x8dc038849918d2 0x1afc3b68613044e 0x8740278215021a) (w 0x12408680550bf6 0x874027814b0afe 0xc2001c0190066 0x6401080030e86)) (q (w 0x5a001c14b00de 0x6aa00bc01f0f32 0x9a40a5801f0832 0x872010c0190006) (w 0x8f410a80211a16 0x7ec01882370006 0x3e6c12b40218032 0x8400f83e10296))) (q (q (w 0x13c02c40218e86 0xc11e81c500da 0x5e00b80208067 0x15d40108033003d) (w 0x10641204017802e 0x7c3cc8017014e 0x1b40fd82910042 0x5e00c801f0042)) (q (w 0xf843cc8f9b01f5 0x14a40984033803e 0x1e6404581011bfe 0x5c1a88033003e) (w 0x7a00bc01f0042 0x30dc618400b8016 0x874148806f042a 0xc40a58237009e)))) (q (q (q (w 0x7ec001823d038a 0x24c67b40218032 0xf440628b11120e 0x15d43b282a7003e) (w 0x323c1348025054e 0x52c001801f0042 0x1f2010c0190062 0x29c0e28871074a)) (q (w 0x2c12582150166 0x52c010878f0d46 0x4c00c823d03f6 0xe00b8003003e) (w 0xc1f08f9b0075 0xa411b814b003e 0x2e3a280128007 0x5e0948b0f0055))) (q (q (w 0x2d3a00fc6d901a9 0x8603c812d109a 0xa61e181c71961 0xae14880731899) (w 0xce176820710c5 0x7e33e801f0509 0x39cc5c581390289 0xa3416640498816)) (q (w 0x15633a81330e52 0x19244d488c101bd 0x1b6433a867300aa 0x11a02ac67d050a) (w 0xa82023c6e10f26 0xae429d40598006 0x6fc0194065802e 0xae400b8fca8067))))) (q (q (q (q (w 0xb5405d809a80db 0x1a6405a406f8766 0x71c636810880e3 0x7e423888fb016e) (w 0x89c03780710eb6 0x8440fd80a70766 0x4fc118406f8006 0x23d404d8b2b108a)) (q (w 0xb5434c807119d2 0x4fc464407d8766 0x259c3ef88450486 0x7e423888fb11ea) (w 0x207c037807d0eb6 0x18c02680790fce 0x241c1e38e53081e 0xb546e483b3115e))) (q (q (w 0x7ec1088227014e 0x3882026c0030c26 0x14c17782ed1856 0x14e4308b9f173a) (w 0x218c24e83b902bd 0x184c5ce805309d2 0x58c03c405390d2 0x394c037c77502f6)) (q (w 0x226c4578907078e 0xb42f8861300a6 0x572025c04b0fea 0x308c729840f037e) (w 0x22bc4838471078e 0x37241d980d71112 0x41b2029c61305aa 0x336c63489071a6e)))) (q (q (q (w 0x22e001821080fb 0x9b2049c0030425 0xc19c40998006 0xbe001802e8137) (w 0xaea01ac0030069 0xc07840b38006 0x5f40b385c48007 0x5ac03740b590be)) (q (w 0x1be44e89091cda 0x1d40c4817b0c21 0x1dcc2fb80ec80eb 0x36672800d0ee2) (w 0x13434286c900a5 0x1360fd808b014e 0x1b42d2804b0eb9 0x1a641c186ff0afe))) (q (q (w 0x12e67480710d2e 0x14e7368cbd00bd 0x1f7c10381bf01d1 0x8cc0298909120e) (w 0x12c10c82d301b2 0x89c6748011102e 0x1a1402783830c26 0x12e04586970d32)) (q (w 0x1942ba8c4f01b5 0x23d45ae877507ea 0x184c222804f0096 0xb4c06d404b8706) (w 0xfd403285751d4e 0x1d6447a8b5d0eea 0x8e2029c383088a 0x12c029821d0282))))))) (q (q (q (q (q (q (w 0x15fc0868613009a 0x3d2025c1fb0116 0x7ec045804d84ea 0xd5c3ae40b78062) (w 0x20ac48388ff0eea 0x19cc27185c310c2 0x7c36c85750122 0x7e045867d009e)) (q (w 0xfd403285750169 0x1d6447a8b5d0eea 0x3d2032c6ff0cc2 0x89c6748011001a) (w 0x7c032821d0bf2 0x36340fd814b0c5a 0xcc71a400d8116 0x34484890718da))) (q (q (w 0xbc6c68ce90022 0x8742fc8291044e 0x52c316801f00ca 0x30a006c1fb0116) (w 0x32f462680790aee 0x1b3c3a2821905a6 0x38d40b58771037e 0x23ec47a8c6d16ba)) (q (w 0x19410e8291001a 0x18b405b80a7003e 0x22c113814b0096 0x94018823703f6) (w 0x134053400d8032 0x9401881fb0116 0x22c5e28214803f 0x3242bb8ea6805f)))) (q (q (q (w 0x3840718001028e 0x4ac38683130ab6 0xb4c022868f02a2 0x18c404805f1042) (w 0x13f2000c1a1197a 0x125c13080431856 0x1ccc0a3801d013e 0xb046cc8625078a)) (q (w 0x4f44338001038a 0x5ac69987450432 0x20f40148cb916ba 0x23f447a8c6d1062) (w 0x89c2bf802f11f6 0x942228031046e 0x604582150d1e 0x410e87fd1861))) (q (q (w 0x3410a8099003e 0x8dc0fd808b0296 0x72000c0190062 0x363e08d8d19d2) (w 0x24042ab87bf08a5 0x1ad4008800d01de 0x1dc4047811700f2 0x19f47248e6d07de)) (q (w 0x3a9a008c6970d32 0x12cc0ab80270af2 0x23ec0df8c590172 0x18c6938af108e2) (w 0x39245ee816b0022 0x3bba008c6131cda 0x1e420186d51b86 0x1efc1e4800d030a))))) (q (q (q (q (w 0x241c4878c5916ea 0x4630980111212 0xc411b822d1755 0x940088c9d021a) (w 0xc411b81fb044e 0x64045827d0442 0x382a008c0010126 0x22200ec2b9002e)) (q (w 0x2bcc47a8b5d004a 0xc404581fb042a 0x400880990442 0x1cc0ec40018032) (w 0x13c04581fb0396 0x400d82910036 0x124401140118032 0x67200fc55d01ee))) (q (q (w 0x30ac23c87df0152 0x7c0ff85751792 0x217c113857f0cc2 0x9ec309844511ea) (w 0x1a3c1b98bdf1d2e 0x6fc62c88fd1972 0x2f1447d8c6d170a 0x7e04582370396)) (q (w 0x7c10e81370139 0x9ec5c28e97037e 0x32e463682270afe 0x23d442f88fd117e) (w 0x72c5e288fb0052 0x39c045868f046e 0x7ec0008011042a 0x30aa00fc0190296)))) (q (q (q (w 0x1694286847908ba 0x1a3c74b837303fe 0x32e447d8c5918da 0x2f1447a885f11fa) (w 0x39c33082370116 0x156c07c4023842a 0x219404b80a50c22 0x15ec06381070fc6)) (q (w 0x26240c089250afa 0x8c10e80730056 0x88413e8cb1037e 0x89c0a5857f003e) (w 0x31b447a868f03f6 0x227c47e8cb911f6 0x4410a8bc511fe 0x8dc00081cb0116))) (q (q (w 0x5a42e140018032 0x7e0b680488023 0x1aa011ccd30359 0x5ba014c2b50572) (w 0xba43ef402b8caa 0x33a4006875d00de 0x36c34b869911ea 0x1bfc03680530aea)) (q (w 0xbe22286130612 0x26c10e8165069d 0xac03080a7005e 0x89c04580010026) (w 0x52c11b803103f6 0x33a015c4c30c26 0x9c2e1861109ce 0x23fc3ef885f113e)))))) (q (q (q (q (q (w 0x342ba88fb11ea 0x18c1fa8449003a 0xfbc3ba8bc300f2 0x184c00086ff1c92) (w 0x342411c400d993a 0x74c053800d043a 0x130c015822104fa 0xc40fd82270116)) (q (w 0x9840a58025046e 0x1d0c12b8019021a 0x400580010026 0x2c3a180988017) (w 0x1d1400c80010026 0x262000c0010026 0x314c117400b8032 0x1adc3408c890586))) (q (q (w 0x4e1738000801b 0x34415a82b90549 0x1c403c401d8002 0xae1ef8000804f) (w 0x436c84570129 0x34c0a18080805f 0x19d4085847f2046 0x44a019c0010572)) (q (w 0x2022c0010572 0x115c02340499f36 0x75400040478002 0x13656680008097) (w 0x11a406681990029 0x35d423f8255060e 0xf2c0e58b6f083e 0x1a200ac00106ce)))) (q (q (q (w 0x1ac81981cf020a 0x162c15a82b90942 0x2029c00101a2 0x734000405f86aa) (w 0x1961e5800080c3 0x722036c3d50001 0x34400040138026 0x1c6069800080df)) (q (w 0x2039c3510001 0x244400040798fc2 0x22e68a80008113 0x2047c7610001) (w 0x3c84000409195b6 0x25e7d78000812b 0x204dd0650001 0x1a4000409d85ca))) (q (q (w 0x16e02d800080d3 0x204fc4570001 0x124c00040818102 0x2a60a68000814b) (w 0x205acaf70001 0x28c00040b79f5a 0x2e60f980008147 0x2033c0670001)) (q (w 0x21c00040b18162 0x2ee0938000810f 0x205ec0dd0001 0x77c00040c182f2) (w 0xe601c80008187 0x2007c00f0001 0x1a40144001810a 0x17fc20987748053))))) (q (q (q (q (w 0x21666a807880d3 0x19481a847f016d 0xba063c15b018b 0x1c4011402f817a) (w 0xe473081530176 0x27c007402399a6 0x1840f888e2801f 0x2ec0388b0e8073)) (q (w 0x3132030ccd30046 0x89a04fc1bd02be 0xae404a40bd8032 0x2741a740c98092) (w 0x181c043409d80b2 0x25c035847f0592 0x87458782b9012a 0x22c11b80c9013a))) (q (q (w 0x434022801900e6 0x1ae0a580190062 0x36341d5840f0155 0x2e745ba89091bb2) (w 0x304c41d883d0da6 0x78c20583370292 0x1ce02c80bd01b2 0x8f4039804d0325)) (q (w 0x8dc018810d0186 0x1ac1338219014e 0x1674102404d8032 0x6411b804d00d7) (w 0x3cf404280c4809b 0x21604d80650832 0x1ac0268045018d 0x3ad2026c019046e)))) (q (q (q (w 0x164018821d0012 0x63c0dd406b8032 0x33c072812311fe 0x1a5c34c840f0eea) (w 0x9a043c059017a 0x2dd444f83ab00ea 0x1a5c0438907121a 0x9e02c80bd0d32)) (q (w 0x2d0403f809f00c5 0x31b442f840f0eea 0x1ee447d88f5120e 0x1b4c2f886130eb2) (w 0x18e02c80bd0daa 0x1b5403185b9004d 0x6405385f10da6 0x2d54262802680c7))) (q (q (w 0x18dc0dc815f00ee 0x2dc01681e109ca 0xedc6368c5910c2 0x1a5c4848907074a) (w 0x15c43b88c8d0d32 0x29c2f8861300c6 0x9e00c8059017a 0x2d7442f807f1755)) (q (w 0x1d7447d88f50fbe 0x64c05283a50aea 0x17c40868613004e 0x8f40538031046e) (w 0x2ca013c01900b2 0x64c048802b0a4a 0x9c10c826700e6 0x43437f80c3047a))))))))) (q (q (q (q (q (q (w 0x29c018804d046e 0x1e2013c14b0032 0x10ec20e80b502e2 0xae03280b100c2) (w 0x1c44838d330175 0x19f458786a10f72 0x1dc2016c0590be2 0xb401140618b7a)) (q (w 0xac11e80610d6a 0x17c430980850432 0x9c0a58019046e 0x43411b85f100d6) (w 0x8e00c804d0062 0x1602013c5a30325 0x29c018802b804a 0x8c11080590032))) (q (q (w 0x5c02b402d8032 0x14c11b8029041e 0xb412b801900de 0x5e0a580190062) (w 0x9fc5f08c5b048d 0xc4193805f0432 0x13600c80bd0442 0x23c044806d0069)) (q (w 0x6411e806f009a 0x1ad41d28320806b 0x95c0268035011e 0x164018823d046e) (w 0x1f201ac0c30032 0x2dd441a8041103e 0x13c0048cdb120e 0x4343098035043a)))) (q (q (q (w 0xb41c180230442 0x2f401880170bf6 0x260a5801900b2 0x7ac0ff40178e86) (w 0x224c0e181bd1792 0x13c13387df1b66 0x640e582370aea 0x8c05482568047)) (q (w 0x186c061823d002e 0x24086801b043a 0x307c11e402d8032 0x83c08380b903ba) (w 0x13bc16e82df0326 0x7642d485a509d6 0x5c10c802503fe 0x3164110861b0dfe))) (q (q (w 0x227c47a885f11f6 0x23f445f813511fe 0x87411b802d0eb2 0x6c02781cb021a) (w 0x16405e80190012 0x5e3a280098296 0x13c14881d90039 0x26c00b8267005e)) (q (w 0x7600c80590012 0x19f402786d90065 0x122016c0190012 0xb40128791074a) (w 0x26c05380310816 0x16400e80170432 0x2bc033402d8032 0x14433e83a50db2))))) (q (q (q (q (w 0x241c5ba87b90eba 0x7401685f11302 0x29c11b80090062 0x16400b82190136) (w 0x8c11e401d8032 0x7400d80470522 0x64004809b002e 0x86200dc04b002f)) (q (w 0x15401287451d8a 0x6c01882210012 0x6402c80170126 0x52c12b80090e82) (w 0x2400c82148013 0x2e004800a802f 0x16c041401b8e86 0x99a00ec2610032))) (q (q (w 0x16a40ec8193002a 0x2434781cb046e 0x184c00b80590032 0x43400d801d0016) (w 0x64046400b8032 0x5c03d8e30802b 0x3ca00ec01900b2 0x2d041b9838b034a)) (q (w 0x31b462c8cb9108a 0x23ec47e88f50cb2 0xeb41fb847b0382 0x434053826717a2) (w 0x6c10c800b0442 0x2f404c81cb0d1e 0x2400c8059002e 0x984051803a8047)))) (q (q (q (w 0x672016c019046e 0x38c4615847905be 0xcf427e81bd03b2 0x6c10c8015004a) (w 0x15d408686130d1e 0x5c05e80990396 0x8f4004801900b2 0x5600c857f005a)) (q (w 0x462b780111a81 0x13cc35b80a10019 0x21ec1b982490022 0x22fc13d885f103e) (w 0x4840038c591972 0x126c47d88fd11ea 0x1d6416f82dd092a 0x54102822b1c62))) (q (q (w 0x184c0e580230706 0x88408680990d1e 0x5c00d82190016 0x2405e801900b2) (w 0x162005c62d000f 0x3da2006c0170d1e 0x3ac2008c05b008a 0x88400680a7004a)) (q (w 0x4602c80190022 0x10c04081050051 0x343ac4015800e 0x540a5401b80b2) (w 0xc400880070072 0x1d1400340118032 0x7c0258160802b 0x1b1c636883d16ba)))))) (q (q (q (q (w 0x2f4475d88fb11ea 0x3410080450442 0x641338219014e 0x331c02c80170016) (w 0x640088031002a 0x1b41cb84168017 0x20c03780c10052 0x3a7200fc0190016)) (q (w 0x3c13f801f0d6a 0x2c018800d0e8a 0xf400c800700b2 0x2e00c8011041e) (w 0x3e00c805b004d 0x8640078aff0441 0x1d6447a8b5d002a 0x2c006802d040a))) (q (q (w 0x3e02c80190062 0x2b4009805d0009 0x161c30c880110ea 0x1ec6d4801d0042) (w 0x38e4034800f041e 0x221465c8b5d10be 0x23ec47e88f518da 0xb4102856f0eb2)) (q (w 0x198400580150432 0x164018800d0402 0x1d0400c8017017a 0x2fc11b4005800e) (w 0x1411e80e1066e 0x1c00c87450432 0x3240158220800b 0x29c01880050326)))) (q (q (q (w 0xa002c01900b2 0x1a3c00a821904ce 0x6402c80050062 0xe0a580170012) (w 0x6400180530105 0x19411640058296 0xc42ba8dcf007e 0x23d448380070032)) (q (w 0xc3478bc50f72 0x1411b801700b2 0x1c3a082610032 0xc00c821c8007) (w 0xdc2058e9c800b 0x2400a82190062 0xc02c800d0032 0x22fc5ae80008017))) (q (w 0xc400d88fd11ea 0x1400b800b014e 0x9fc74e40018032 0x5401880370002) (w 0xc0048059001a 0x1d0400340018032 0x2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h43 h44 h50 h52 h58 h59 h61 h64 h107 h110 h112 h114 h123
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2474032 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z951,Z4035,Z951,Z951⟩,Z1541,(R u43 Z2399 43)⟩,⟨⟨(R u71 Z308 71),Z3690,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1122 7),Z4111,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1656 1),Z2755⟩,⟨⟨Z561,Z3879,Z561,Z561⟩,(R (R Z1318 u89 89) u122 122),Z1892,Z2863⟩,⟨⟨(R u71 Z730 71),Z3962,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1426,(R u44 Z2121 44),(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3545,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1002,Z4054,Z1002,Z1002⟩,Z1565,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z370 1),Z3763,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1158,Z4139,Z1158,Z1158⟩,Z1721,Z2783⟩,⟨⟨(R Z602 u5 5),Z3906,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u123 Z1367 123),(R u110 (R u70 Z1946 70) 110),Z2903⟩,⟨⟨Z792,Z3980,Z792,Z792⟩,(R (R Z1479 u89 89) u125 125),(R u44 (R u43 Z2226 43) 44),(R Z3314 u112 112)⟩⟩,⟨⟨⟨Z141,Z3578,Z141,Z141⟩,⟨Z1041,Z4073,Z1041,Z1041⟩,Z1585,(R u123 Z2629 123)⟩,⟨⟨Z442,Z3810,Z442,Z442⟩,⟨Z1196,Z4162,Z1196,Z1196⟩,(R Z1798 u107 107),Z2812⟩,⟨⟨(R u6 Z641 6),Z3927,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1388,(R u71 Z1988 71),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z856,(R Z3999 u112 112),Z856,Z856⟩,Z1497,Z2294,Z3341⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3627,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1086 70),Z4091,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1627,Z2700⟩,⟨⟨(R u43 Z484 43),Z3841,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u57 Z1234 57),(R Z1851 u108 108),Z2837⟩,⟨⟨(R u7 Z691 7),Z3944,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,Z2034,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z905,Z4017,Z905,Z905⟩,Z1520,(R (R u110 Z2376 110) u112 112),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z975 u52 52),(R Z4040 u112 112),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1546,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨(R u71 Z312 71),Z3719,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1129 7),Z4117,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1673 65),(R u50 Z2760 50)⟩,⟨⟨(R Z576 u108 108),Z3883,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1322,Z1905,(R Z2883 u64 64)⟩,⟨⟨Z746,Z3968,Z746,Z746⟩,Z1440,(R u110 Z2161 110),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3550,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1017,Z4059,Z1017,Z1017⟩,Z1570,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u1 Z385 1),Z3780,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1174,(R Z4144 u112 112),Z1174,Z1174⟩,(R Z1743 u114 114),Z2794⟩,⟨⟨Z616,Z3910,Z616,Z616⟩,Z1376,(R u110 (R u70 Z1951 70) 110),Z2907⟩,⟨⟨(R u1 Z804 1),Z3984,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1483,(R u44 (R u43 Z2230 43) 44),Z3318⟩⟩,⟨⟨⟨Z187,Z3593,Z187,Z187⟩,⟨(R Z1051 u69 69),Z4077,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1593,Z2679⟩,⟨⟨Z453,Z3823,Z453,Z453⟩,⟨Z1204,Z4166,Z1204,Z1204⟩,(R u44 Z1804 44),Z2817⟩,⟨⟨(R u70 Z661 70),Z3931,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1392,(R u71 Z1997 71),Z3052⟩,⟨⟨Z866,Z4005,Z866,Z866⟩,Z1506,(R (R Z2301 u46 46) u61 61),Z3355⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3635,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1095 70),Z4097,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1634,(R Z2721 u61 61)⟩,⟨⟨Z501,Z3860,Z501,Z501⟩,Z1270,Z1858,Z2841⟩,⟨⟨(R u7 Z701 7),Z3948,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1414,(R Z2059 u112 112),(R u110 Z3204 110)⟩,⟨⟨Z919,Z4021,Z919,Z919⟩,Z1526,(R (R u110 Z2381 110) u112 112),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z979,Z4045,Z979,Z979⟩,Z1552,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3735,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1144 71),Z4121,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u50 Z1696 50),(R u50 Z2765 50)⟩,⟨⟨Z580,Z3896,Z580,Z580⟩,(R Z1345 u59 59),(R u6 Z1918 6),Z2887⟩,⟨⟨Z755,Z3972,Z755,Z755⟩,(R Z1454 u61 61),(R u44 (R u43 Z2175 43) 44),Z3297⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3566,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1027 u5 5),Z4063,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1575,Z2607⟩,⟨⟨(R u65 Z405 65),Z3787,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1184,Z4154,Z1184,Z1184⟩,(R u43 Z1754 43),(R Z2804 u114 114)⟩,⟨⟨Z625,Z3915,Z625,Z625⟩,Z1380,(R u7 Z1967 7),Z2911⟩,⟨⟨(R u65 Z821 65),Z3989,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1487,(R u44 Z2234 44),Z3323⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3610,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1057,(R Z4082 u112 112),Z1057,Z1057⟩,(R Z1612 u64 64),Z2690⟩,⟨⟨Z463,Z3828,Z463,Z463⟩,Z1213,Z1837,Z2821⟩,⟨⟨(R u70 Z670 70),Z3935,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1402,(R u71 Z2003 71),(R u123 Z3087 123)⟩,⟨⟨Z882,Z4009,Z882,Z882⟩,Z1511,(R (R Z2328 u105 105) u125 125),Z3376⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3651,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1102 70),Z4101,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1638,Z2742⟩,⟨⟨(R Z522 u107 107),Z3866,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1280,(R Z1874 u5 5),Z2846⟩,⟨⟨(R u71 Z714 71),Z3952,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1418,(R u57 Z2072 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z928,Z4027,Z928,Z928⟩,Z1531,Z2385,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3519,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z998,Z4049,Z998,Z998⟩,Z1561,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3758,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1152 71),Z4135,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u50 Z1707 50),(R u50 Z2771 50)⟩,⟨⟨Z590,Z3902,Z590,Z590⟩,Z1354,(R u70 Z1938 70),Z2892⟩,⟨⟨Z771,Z3976,Z771,Z771⟩,Z1468,(R u43 Z2185 43),Z3305⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3572,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1034,Z4068,Z1034,Z1034⟩,Z1581,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z431,Z3801,Z431,Z431⟩,⟨Z1190,Z4158,Z1190,Z1190⟩,Z1773,Z2808⟩,⟨⟨(R Z631 u69 69),Z3921,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1384,(R u7 Z1974 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z845,Z3993,Z845,Z845⟩,Z1492,(R u44 Z2241 44),Z3331⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3615,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1071 6),Z4087,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1620,(R Z2694 u114 114)⟩,⟨⟨Z473,Z3835,Z473,Z473⟩,(R u57 Z1226 57),(R Z1847 u108 108),Z2833⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3939,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1406,Z2019,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z898,Z4013,Z898,Z898⟩,Z1516,(R u110 Z2363 110),Z3384⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3668,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1113 7),Z4107,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1647 1),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z548,Z3875,Z548,Z548⟩,(R Z1293 u58 58),Z1884,Z2855⟩,⟨⟨(R u71 Z723 71),Z3956,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1422,(R u57 (R u43 Z2080 43) 57),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z935,Z4031,Z935,Z935⟩,Z1537,Z2392,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,Z4036,Z952,Z952⟩,Z1543,(R u43 Z2401 43)⟩,⟨⟨(R u71 Z309 71),Z3696,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1124 7),Z4112,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1659 1),Z2757⟩,⟨⟨Z565,Z3880,Z565,Z565⟩,(R (R Z1319 u89 89) u122 122),Z1895,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z732 71),(R Z3963 u112 112),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,Z2126,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3546,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1003,(R Z4055 u112 112),Z1003,Z1003⟩,Z1566,(R (R (R u50 Z2562 50) u52 52) u58 58)⟩,⟨⟨(R u1 Z373 1),Z3775,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1163,(R Z4141 u112 112),Z1163,Z1163⟩,Z1724,Z2787⟩,⟨⟨Z609,Z3907,Z609,Z609⟩,(R u123 Z1368 123),(R u70 Z1947 70),Z2904⟩,⟨⟨(R u1 Z795 1),Z3981,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1480 u89 89) u125 125),(R u44 (R u43 Z2227 43) 44),(R Z3315 u112 112)⟩⟩,⟨⟨⟨Z161,Z3579,Z161,Z161⟩,⟨Z1043,Z4074,Z1043,Z1043⟩,Z1586,(R u123 Z2640 123)⟩,⟨⟨Z443,Z3811,Z443,Z443⟩,⟨Z1198,Z4163,Z1198,Z1198⟩,Z1799,Z2813⟩,⟨⟨(R u6 Z644 6),Z3928,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1389,(R u71 Z1991 71),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u50 Z858 50),(R Z4000 u112 112),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1499,(R (R Z2297 u46 46) u61 61),Z3351⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3629,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1089 70),Z4093,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1628,Z2703⟩,⟨⟨(R u43 Z490 43),Z3854,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u57 Z1235 57),Z1852,Z2838⟩,⟨⟨(R u7 Z694 7),Z3945,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,Z2038,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z907,Z4018,Z907,Z907⟩,Z1522,(R (R u110 Z2377 110) u112 112),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z976 u52 52),Z4042,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1547,(R u44 Z2440 44)⟩,⟨⟨(R u71 Z313 71),Z3721,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1130 7),Z4118,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1679 65),Z2761⟩,⟨⟨(R Z577 u108 108),Z3884,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1328,(R u6 Z1909 6),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z749,Z3969,Z749,Z749⟩,(R Z1450 u61 61),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3291⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3555,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,Z4060,Z1019,Z1019⟩,Z1571,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨(R u1 Z386 1),Z3783,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1176,(R Z4145 u112 112),Z1176,Z1176⟩,(R Z1744 u114 114),(R Z2800 u114 114)⟩,⟨⟨Z618,Z3912,Z618,Z618⟩,Z1377,Z1958,Z2908⟩,⟨⟨(R u1 Z808 1),Z3985,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1484,(R u44 (R u43 Z2231 43) 44),Z3319⟩⟩,⟨⟨⟨Z188,Z3596,Z188,Z188⟩,⟨(R Z1053 u69 69),Z4078,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1609 u64 64),Z2680⟩,⟨⟨Z457,Z3824,Z457,Z457⟩,⟨Z1207,Z4167,Z1207,Z1207⟩,(R u44 Z1810 44),Z2818⟩,⟨⟨(R u70 Z664 70),Z3932,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1393,(R u71 Z1999 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z872,Z4006,Z872,Z872⟩,Z1508,(R u110 Z2304 110),Z3372⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3639,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1097 70),Z4098,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1635,(R Z2722 u61 61)⟩,⟨⟨Z503,Z3861,Z503,Z503⟩,Z1271,Z1860,Z2843⟩,⟨⟨(R u7 Z703 7),Z3949,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,(R Z2061 u112 112),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z921,Z4023,Z921,Z921⟩,Z1528,Z2382,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,Z4046,Z985,Z985⟩,Z1553,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3737,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1146 71),Z4122,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u50 Z1699 50),(R u50 Z2766 50)⟩,⟨⟨Z581,Z3897,Z581,Z581⟩,(R Z1346 u59 59),(R u6 Z1924 6),Z2888⟩,⟨⟨Z758,Z3973,Z758,Z758⟩,Z1456,(R u44 (R u43 Z2177 43) 44),Z3299⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3568,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1028 u5 5),Z4064,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1576,Z2610⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3789,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1186,Z4155,Z1186,Z1186⟩,(R u43 Z1760 43),(R Z2805 u114 114)⟩,⟨⟨(R Z627 u69 69),Z3916,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1381,(R u7 Z1968 7),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z824 65),Z3990,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1488,(R u44 Z2235 44),Z3325⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3611,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1060 6),Z4084,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1613 u64 64),Z2691⟩,⟨⟨Z466,Z3829,Z466,Z466⟩,(R u57 Z1220 57),Z1838,Z2823⟩,⟨⟨(R u70 Z673 70),Z3936,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1403,(R u71 Z2004 71),Z3096⟩,⟨⟨(R Z894 u114 114),Z4010,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1512,(R u110 Z2360 110),Z3378⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3661,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1103 70),Z4102,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1639,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z525 u107 107),Z3868,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1283,(R Z1875 u5 5),Z2847⟩,⟨⟨(R u71 Z717 71),Z3953,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1419,(R u57 Z2074 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z929,Z4028,Z929,Z929⟩,Z1533,Z2386,Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3521,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z999,Z4050,Z999,Z999⟩,Z1562,(R u57 Z2499 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3759,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1153 71),Z4136,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u50 Z1710 50),Z2777⟩,⟨⟨Z596,Z3903,Z596,Z596⟩,(R u123 Z1357 123),(R u110 (R u70 Z1940 70) 110),Z2893⟩,⟨⟨Z777,Z3977,Z777,Z777⟩,(R (R Z1476 u89 89) u125 125),(R (R u43 Z2196 43) u59 59),Z3308⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3574,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1035,(R Z4069 u112 112),Z1035,Z1035⟩,Z1582,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z433,Z3803,Z433,Z433⟩,⟨Z1191,Z4159,Z1191,Z1191⟩,Z1775,Z2809⟩,⟨⟨Z633,Z3922,Z633,Z633⟩,Z1385,(R u7 Z1976 7),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z847,Z3994,Z847,Z847⟩,Z1493,(R u44 Z2242 44),Z3333⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3616,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1073 6),Z4088,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1623,(R Z2695 u114 114)⟩,⟨⟨Z474,Z3837,Z474,Z474⟩,(R u57 Z1229 57),Z1848,Z2834⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3941,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1407,Z2025,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z900,Z4014,Z900,Z900⟩,Z1517,(R u110 Z2365 110),Z3385⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3670,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1116 7),Z4108,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1649 1),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z554,Z3876,Z554,Z554⟩,(R Z1294 u58 58),Z1886,Z2857⟩,⟨⟨(R u71 Z726 71),Z3957,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1423,(R u57 Z2081 57),(R u123 Z3242 123)⟩,⟨⟨Z947,Z4032,Z947,Z947⟩,Z1538,(R u43 Z2394 43),Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3496,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z953,Z4037,Z953,Z953⟩,Z1544,Z2422⟩,⟨⟨(R u71 Z310 71),Z3710,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1126 7),Z4114,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1661,(R u50 Z2758 50)⟩,⟨⟨Z567,Z3881,Z567,Z567⟩,(R (R Z1320 u89 89) u122 122),(R Z1900 u69 69),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z739,(R Z3964 u112 112),Z739,Z739⟩,Z1429,(R u44 Z2132 44),(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3547,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1004,Z4057,Z1004,Z1004⟩,Z1567,(R (R (R u50 Z2563 50) u52 52) u58 58)⟩,⟨⟨(R u1 Z377 1),Z3776,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1168,(R Z4142 u112 112),Z1168,Z1168⟩,Z1730,Z2788⟩,⟨⟨Z610,Z3908,Z610,Z610⟩,(R Z1369 u89 89),(R u110 (R u70 Z1949 70) 110),Z2905⟩,⟨⟨(R u1 Z798 1),Z3982,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,(R u44 (R u43 Z2228 43) 44),(R Z3316 u112 112)⟩⟩,⟨⟨⟨Z163,Z3589,Z163,Z163⟩,⟨Z1045,Z4075,Z1045,Z1045⟩,Z1587,(R Z2643 u113 113)⟩,⟨⟨Z450,Z3816,Z450,Z450⟩,⟨Z1200,Z4164,Z1200,Z1200⟩,(R u44 Z1801 44),Z2814⟩,⟨⟨(R u6 Z650 6),Z3929,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,(R u71 Z1993 71),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u50 Z860 50),Z4003,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1500,(R (R Z2299 u46 46) u61 61),Z3352⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3632,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),(R Z4094 u112 112),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1629,Z2710⟩,⟨⟨(R u43 Z493 43),Z3858,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1237,Z1853,Z2839⟩,⟨⟨(R u7 Z695 7),Z3946,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1412,Z2043,(R u110 Z3198 110)⟩,⟨⟨Z913,Z4019,Z913,Z913⟩,Z1523,(R (R u110 Z2378 110) u112 112),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3508,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z977 u52 52),Z4043,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1549,(R u44 Z2442 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3722,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1139 71),Z4119,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1687 u105 105) u113 113),Z2762⟩,⟨⟨(R Z578 u108 108),Z3885,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1330,(R u6 Z1912 6),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z751,Z3970,Z751,Z751⟩,(R Z1451 u61 61),(R u44 (R u43 Z2172 43) 44),Z3292⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3563,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1022,Z4061,Z1022,Z1022⟩,Z1572,Z2594⟩,⟨⟨(R u65 Z396 65),Z3784,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1178,(R Z4146 u112 112),Z1178,Z1178⟩,(R Z1745 u114 114),(R Z2801 u114 114)⟩,⟨⟨Z619,Z3913,Z619,Z619⟩,Z1378,(R u7 Z1962 7),Z2909⟩,⟨⟨(R u1 Z811 1),Z3986,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1485,(R u44 (R u43 Z2232 43) 44),Z3320⟩⟩,⟨⟨⟨Z189,Z3598,Z189,Z189⟩,⟨(R Z1054 u69 69),Z4079,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1610 u64 64),Z2681⟩,⟨⟨Z459,Z3826,Z459,Z459⟩,Z1210,Z1826,Z2819⟩,⟨⟨(R u70 Z667 70),Z3933,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1394,(R u71 Z2000 71),(R u123 Z3083 123)⟩,⟨⟨Z873,Z4007,Z873,Z873⟩,Z1509,(R u110 Z2306 110),Z3373⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3641,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1099 70),Z4099,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1636,(R Z2726 u61 61)⟩,⟨⟨Z506,Z3862,Z506,Z506⟩,Z1274,Z1866,Z2844⟩,⟨⟨(R u7 Z704 7),Z3950,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,(R u57 (R u43 Z2067 43) 57),Z3211⟩,⟨⟨Z925,(R Z4024 u112 112),Z925,Z925⟩,Z1529,(R u43 Z2383 43),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3515,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,Z4047,Z990,Z990⟩,Z1555,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3739,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1148 71),(R Z4132 u112 112),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u50 Z1701 50),Z2768⟩,⟨⟨Z583,Z3900,Z583,Z583⟩,(R Z1347 u59 59),(R Z1926 u46 46),Z2889⟩,⟨⟨Z760,Z3974,Z760,Z760⟩,Z1457,(R u44 (R u43 Z2179 43) 44),Z3301⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3569,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1031,Z4065,Z1031,Z1031⟩,Z1578,Z2613⟩,⟨⟨Z421,Z3791,Z421,Z421⟩,⟨Z1187,Z4156,Z1187,Z1187⟩,(R u43 Z1763 43),Z2806⟩,⟨⟨(R Z628 u69 69),Z3917,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1382,(R u7 Z1971 7),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z830 65),Z3991,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,(R u44 Z2236 44),Z3327⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3613,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1063 6),Z4085,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1617,Z2692⟩,⟨⟨Z468,Z3830,Z468,Z468⟩,(R u57 Z1223 57),Z1841,Z2824⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3937,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1404,Z2005,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R Z895 u114 114),Z4011,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1513,(R u110 Z2361 110),Z3380⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3663,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1105,Z4104,Z1105,Z1105⟩,Z1640,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z526 u107 107),Z3873,(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1291 u58 58),Z1880,Z2853⟩,⟨⟨(R u71 Z720 71),Z3954,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1420,(R u57 (R u43 Z2076 43) 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z931,Z4029,Z931,Z931⟩,Z1534,(R u43 Z2388 43),Z3446⟩⟩⟩,⟨⟨⟨⟨Z35,Z3522,Z35,Z35⟩,⟨Z1000,Z4051,Z1000,Z1000⟩,Z1563,(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3760,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1155 71),Z4137,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1715,Z2781⟩,⟨⟨Z599,Z3904,Z599,Z599⟩,Z1365,(R u70 Z1941 70),Z2896⟩,⟨⟨(R Z787 u112 112),Z3978,(R Z787 u112 112),(R Z787 u112 112)⟩,(R (R Z1477 u89 89) u125 125),(R u44 (R u43 Z2224 43) 44),(R Z3311 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3575,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1037,Z4071,Z1037,Z1037⟩,Z1583,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z437,Z3805,Z437,Z437⟩,⟨Z1193,Z4160,Z1193,Z1193⟩,Z1778,Z2810⟩,⟨⟨(R u6 Z635 6),(R Z3923 u112 112),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1386,(R u7 Z1977 7),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u50 Z849 50),Z3997,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1494,(R u44 Z2243 44),Z3335⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3619,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1074 6),Z4089,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1624,(R Z2696 u114 114)⟩,⟨⟨Z477,Z3839,Z477,Z477⟩,(R u57 Z1231 57),(R Z1849 u108 108),Z2835⟩,⟨⟨Z686,Z3942,Z686,Z686⟩,Z1408,Z2028,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z902,Z4015,Z902,Z902⟩,Z1518,(R u110 Z2372 110),Z3386⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3672,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1118 7),Z4109,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1650 1),Z2753⟩,⟨⟨Z555,Z3877,Z555,Z555⟩,(R Z1295 u58 58),Z1889,Z2858⟩,⟨⟨(R u71 Z727 71),Z3958,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1424,(R u57 Z2083 57),(R u123 Z3243 123)⟩,⟨⟨Z949,Z4033,Z949,Z949⟩,Z1539,Z2396,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3500,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z973 u52 52),Z4039,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1545,Z2424⟩,⟨⟨(R u71 Z311 71),Z3718,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1127 7),(R Z4115 u112 112),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1670 65),(R u50 Z2759 50)⟩,⟨⟨(R Z575 u108 108),Z3882,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1321 u122 122),(R Z1901 u69 69),(R Z2882 u52 52)⟩,⟨⟨Z743,Z3967,Z743,Z743⟩,Z1439,(R (R Z2142 u46 46) u58 58),Z3257⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3548,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1013,Z4058,Z1013,Z1013⟩,Z1569,(R (R (R u50 Z2565 50) u52 52) u58 58)⟩,⟨⟨(R u1 Z383 1),Z3778,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1172,(R Z4143 u112 112),Z1172,Z1172⟩,(R Z1742 u114 114),Z2793⟩,⟨⟨Z612,Z3909,Z612,Z612⟩,Z1375,(R u70 Z1950 70),Z2906⟩,⟨⟨(R u1 Z800 1),Z3983,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1482,(R u44 (R u43 Z2229 43) 44),Z3317⟩⟩,⟨⟨⟨Z164,Z3591,Z164,Z164⟩,⟨Z1048,Z4076,Z1048,Z1048⟩,Z1589,Z2678⟩,⟨⟨Z451,Z3817,Z451,Z451⟩,⟨Z1202,Z4165,Z1202,Z1202⟩,Z1803,Z2815⟩,⟨⟨(R Z656 u46 46),Z3930,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1391,(R u71 Z1994 71),(R u123 (R Z3050 u107 107) 123)⟩,⟨⟨(R u50 Z863 50),Z4004,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1505,(R (R Z2300 u46 46) u61 61),Z3353⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3633,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1093 70),Z4096,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1633,Z2713⟩,⟨⟨Z495,Z3859,Z495,Z495⟩,Z1269,Z1857,Z2840⟩,⟨⟨(R u7 Z700 7),Z3947,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1413,Z2049,(R u110 Z3200 110)⟩,⟨⟨Z916,Z4020,Z916,Z916⟩,Z1525,(R (R u110 Z2379 110) u112 112),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3509,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z978,Z4044,Z978,Z978⟩,Z1550,(R u44 Z2453 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3733,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1142 71),Z4120,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1693,(R u50 Z2764 50)⟩,⟨⟨(R Z579 u108 108),Z3886,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1344 u59 59),(R u6 Z1915 6),Z2886⟩,⟨⟨Z752,Z3971,Z752,Z752⟩,(R Z1453 u61 61),(R u44 (R u43 Z2174 43) 44),Z3294⟩⟩,⟨⟨⟨Z88,Z3564,Z88,Z88⟩,⟨(R Z1025 u5 5),Z4062,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1573,Z2606⟩,⟨⟨(R u65 Z399 65),Z3786,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1181,Z4153,Z1181,Z1181⟩,Z1746,(R Z2802 u114 114)⟩,⟨⟨Z622,Z3914,Z622,Z622⟩,Z1379,(R u7 Z1965 7),Z2910⟩,⟨⟨Z814,Z3988,Z814,Z814⟩,Z1486,(R u44 (R u43 Z2233 43) 44),Z3321⟩⟩,⟨⟨⟨Z190,Z3603,Z190,Z190⟩,⟨(R Z1056 u69 69),Z4081,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1611 u64 64),Z2683⟩,⟨⟨Z460,Z3827,Z460,Z460⟩,Z1212,Z1828,Z2820⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3934,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1395,(R u71 Z2002 71),(R u123 Z3085 123)⟩,⟨⟨Z876,Z4008,Z876,Z876⟩,Z1510,(R u110 Z2311 110),Z3375⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3645,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1100 70),Z4100,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1637,Z2730⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,Z1275,Z1869,Z2845⟩,⟨⟨(R u7 Z706 7),Z3951,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,(R u57 Z2070 57),Z3231⟩,⟨⟨Z926,Z4026,Z926,Z926⟩,Z1530,Z2384,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,Z4048,Z992,Z992⟩,Z1558,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3756,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1150 71),Z4134,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u50 Z1705 50),(R u50 Z2770 50)⟩,⟨⟨Z584,Z3901,Z584,Z584⟩,(R Z1348 u59 59),(R u70 Z1935 70),Z2890⟩,⟨⟨Z761,Z3975,Z761,Z761⟩,Z1462,(R u43 Z2181 43),Z3303⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3570,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z4066,Z1032,Z1032⟩,Z1579,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z424,Z3792,Z424,Z424⟩,⟨Z1189,Z4157,Z1189,Z1189⟩,Z1769,Z2807⟩,⟨⟨(R Z630 u69 69),Z3918,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1383,(R u7 Z1973 7),(R u57 Z2928 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3992,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1491,(R u44 Z2240 44),Z3328⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3614,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1069 6),Z4086,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1618,Z2693⟩,⟨⟨Z469,Z3833,Z469,Z469⟩,(R u57 Z1225 57),(R Z1846 u108 108),Z2829⟩,⟨⟨(R u70 Z676 70),Z3938,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1405,Z2011,Z3158⟩,⟨⟨(R Z896 u114 114),Z4012,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1514,(R u110 Z2362 110),Z3382⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3665,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1110,(R Z4105 u112 112),Z1110,Z1110⟩,(R u1 Z1644 1),(R Z2750 u125 125)⟩,⟨⟨Z527,Z3874,Z527,Z527⟩,(R Z1292 u58 58),Z1881,Z2854⟩,⟨⟨(R u71 Z721 71),Z3955,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1421,(R u57 (R u43 Z2078 43) 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z933,Z4030,Z933,Z933⟩,Z1535,Z2390,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3524,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1001,Z4052,Z1001,Z1001⟩,Z1564,(R u57 Z2503 57)⟩,⟨⟨Z368,Z3762,Z368,Z368⟩,⟨(R u71 Z1156 71),Z4138,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1720,Z2782⟩,⟨⟨(R Z601 u5 5),Z3905,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u123 Z1366 123),(R u70 Z1944 70),Z2901⟩,⟨⟨(R Z789 u112 112),Z3979,(R Z789 u112 112),(R Z789 u112 112)⟩,(R Z1478 u125 125),(R u44 (R u43 Z2225 43) 44),(R Z3313 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3577,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1039,Z4072,Z1039,Z1039⟩,Z1584,(R u123 Z2625 123)⟩,⟨⟨Z440,Z3806,Z440,Z440⟩,⟨Z1194,Z4161,Z1194,Z1194⟩,(R Z1797 u107 107),Z2811⟩,⟨⟨(R u6 Z638 6),(R Z3924 u112 112),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1387,(R u7 Z1978 7),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u50 Z854 50),Z3998,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1496,Z2276,Z3339⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3620,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1077 6),Z4090,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1626,(R Z2697 u114 114)⟩,⟨⟨Z480,Z3840,Z480,Z480⟩,(R u57 Z1232 57),(R Z1850 u108 108),Z2836⟩,⟨⟨(R u7 Z688 7),Z3943,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,Z2033,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z903,Z4016,Z903,Z903⟩,Z1519,(R u110 Z2374 110),Z3388⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3689,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1120 7),Z4110,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1653 1),(R u50 Z2754 50)⟩,⟨⟨Z559,Z3878,Z559,Z559⟩,(R (R Z1317 u89 89) u122 122),Z1890,Z2859⟩,⟨⟨(R u71 Z729 71),Z3961,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1425,Z2117,Z3247⟩,⟨⟨Z950,Z4034,Z950,Z950⟩,Z1540,Z2398,Z3479⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
