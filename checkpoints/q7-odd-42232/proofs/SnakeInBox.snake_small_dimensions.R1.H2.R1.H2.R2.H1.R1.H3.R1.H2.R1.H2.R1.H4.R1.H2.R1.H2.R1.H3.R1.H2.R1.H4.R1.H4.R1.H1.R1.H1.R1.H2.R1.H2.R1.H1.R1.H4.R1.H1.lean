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
private def s2125925 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123159932829786) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 14430134467) (lf 3424567)) (node (lf 1187977) (lf 66524816023593) (lf 69825498701855) (lf 1106053)) (node (lf 10404368998033204142098) (lf 140200551833775) (lf 136905372803273) (lf 11275477032)) (node (lf 1351717) (lf 114912455614601) (lf 16712007864) (lf 119858847760436))) (node (node (node (lf 1220741) (lf 136355146301546) (lf 1220741) (lf 1220741)) (lf 12148170915) (lf 122609976631447) (lf 3457353)) (node (lf 1220629) (lf 136901614280873) (lf 140202699612319) (lf 14630821978)) (node (lf 1319069) (lf 869299194036617376) (lf 16108044492) (lf 14630920282)) (node (lf 100616656707747) (lf 129207314800843) (lf 3162371) (lf 131953610063926))) (node (node (lf 237585) (lf 1396149973103861782) (lf 5839069209) (lf 3424613)) (node (lf 7822230220957683957892) (lf 855786745484361882) (lf 15101198496) (lf 11275395112)) (node (lf 12819095703) (lf 5704851525) (lf 140203907735759) (lf 102264782405656)) (node (lf 10920724719606218145800) (lf 6376005711) (lf 3326221) (lf 117660629778496))) (node (node (lf 647185) (lf 31339772813353) (lf 12765570287955624935450) (lf 3252619)) (node (lf 7896026205551422750854) (lf 69823350956063) (lf 128108608643271) (lf 14630838362)) (node (lf 8264866511433774596240) (lf 118211393167559) (lf 202317723713616) (lf 109962437656616)) (node (lf 128654538793122) (lf 62128917192777) (lf 3375401) (lf 139651399532616)))) (node (node (node (node (lf 1204359) (lf 136354072559706) (lf 1204359) (lf 1204359)) (lf 62126769446959) (lf 1744981) (lf 3350935)) (node (lf 1204243) (lf 101717107974313) (lf 123710025195727) (lf 11275378728)) (node (lf 120407194820755) (lf 9371810785588751548574) (lf 1117024664621465800) (lf 12215001142)) (node (lf 88253503491431971867082756) (lf 128107132035209) (lf 1040443) (lf 131953475846196))) (node (node (node (lf 188423) (lf 139654620758136) (lf 188423) (lf 188423)) (lf 12282388627) (lf 122060220809366) (lf 3342673)) (node (lf 46732801155093) (lf 136902151184537) (lf 9371954918371161129118) (lf 15436128358)) (node (lf 2214846487) (lf 13356277955) (lf 69826572574823) (lf 15436226662)) (node (lf 127005875314855) (lf 1053962173398221003) (lf 3227907) (lf 109963645616186))) (node (node (lf 368669) (lf 101717107957927) (lf 6510256153) (lf 3359079)) (node (lf 47832446984211) (lf 1532061) (lf 15772442819) (lf 12214919222)) (node (lf 35736342749209) (lf 117111747322053) (lf 131407411994799) (lf 117657945423896)) (node (lf 128105521160357) (lf 14027448519) (lf 3293455) (lf 128655746220096))) (node (node (lf 1695889) (lf 35737953558553) (lf 122060489244826) (lf 3449251)) (node (lf 101715094462613) (lf 106115691405471) (lf 131407143297191) (lf 15436144742)) (node (lf 2617548835) (lf 127007486173379) (lf 16175194345) (lf 123156577386536)) (node (lf 1433647) (lf 132506252353743) (lf 3244331) (lf 126458065109076)))) (node (node (node (node (lf 1597587) (lf 131956428636256) (lf 1597587) (lf 1597587)) (lf 91880723694654925561987088) (lf 14295908500) (lf 3473729)) (node (lf 10403094675) (lf 106115288719513) (lf 140202833862871) (lf 12482723845)) (node (lf 981871590655615122) (lf 35738356162593) (lf 1925227) (lf 12886089792)) (node (lf 98967322140804) (lf 1044945627757707400) (lf 2089087) (lf 105565330604086))) (node (node (lf 1237127) (lf 1482805) (lf 6510272597) (lf 3490135)) (node (lf 117108525670547) (lf 9150449853405433594008) (lf 53332689952801) (lf 16643981317)) (node (lf 86441664369572614550798358) (lf 14161600707) (lf 69826572574767) (lf 16107315312)) (node (lf 127005875364007) (lf 12249052440094493458500) (lf 3514795) (lf 123157785346106))) (node (node (lf 1286289) (lf 105015642742935) (lf 8120967241) (lf 3506535)) (node (lf 118207768879251) (lf 1482909) (lf 2916388) (lf 12886007872)) (node (lf 53330676293657) (lf 1630279) (lf 140203773452463) (lf 128653061865496)) (node (lf 8560118005452542083208) (lf 14966972619) (lf 3277083) (lf 116561655005256))) (node (node (lf 1433759) (lf 66524279136281) (lf 53332555817045) (lf 3187075)) (node (lf 101715631349909) (lf 140200686117047) (lf 1071984270166769830) (lf 16107233392)) (node (lf 12013838499) (lf 8486430125394151096454) (lf 1859763) (lf 136350717116456)) (node (lf 11879702695) (lf 8265082710607389065360) (lf 3375413) (lf 139652204838996)))) (node (node (node (node (lf 172037) (lf 131956831289446) (lf 172037) (lf 172037)) (lf 1080969475564880016) (lf 1761367) (lf 3162439)) (node (lf 12013723795) (lf 136901614297241) (lf 122610245099727) (lf 14227767301)) (node (lf 10805813403) (lf 11806208975238511067168) (lf 1071985919098699946) (lf 14228267092)) (node (lf 56628540203047) (lf 120410282221763) (lf 17114710206) (lf 119858981978166))) (node (node (lf 110512261243017) (lf 12416622771) (lf 6510272585) (lf 3490145)) (node (lf 117110136316053) (lf 12819325083) (lf 123709957996704) (lf 1187975)) (node (lf 14966595743) (lf 1613893) (lf 140203907735787) (lf 17046839422)) (node (lf 1384489) (lf 14027432133) (lf 3195149) (lf 136351925076026))) (node (node (lf 1679517) (lf 855785096552431766) (lf 1794139) (lf 3408241)) (node (lf 118209782145171) (lf 69823350956091) (lf 196819964190758) (lf 14228185172)) (node (lf 123705863938201) (lf 98530627489893313900199942) (lf 9372026984762365821102) (lf 98967321215016)) (node (lf 102816082649251) (lf 16040845519) (lf 3195173) (lf 126457259802696))) (node (node (lf 139273) (lf 31339638497305) (lf 53332690034767) (lf 3383707)) (node (lf 828750302635278472) (lf 105015911309471) (lf 132506789404841) (lf 17046757502)) (node (lf 15235080355) (lf 4899512329) (lf 25233924152) (lf 105565196386356)) (node (lf 12819226795) (lf 14698586323) (lf 3506485) (lf 128657222615126))))) (node (node (node (node (node (lf 1204357) (lf 126458467762266) (lf 1204357) (lf 1204357)) (lf 8781505959783715651750) (lf 14430134419) (lf 3473719)) (node (lf 1319057) (lf 66524816023577) (lf 69825364451415) (lf 1089553)) (node (lf 120407194837147) (lf 140200551833759) (lf 136905372803241) (lf 12080021521)) (node (lf 3557072931) (lf 128106595147913) (lf 16712007864) (lf 123157382692916))) (node (node (node (lf 1351813) (lf 139653681234026) (lf 1351813) (lf 1351813)) (lf 12148170899) (lf 118211661586583) (lf 3440973)) (node (lf 29138736029715) (lf 136901614280857) (lf 140202699579599) (lf 15033171973)) (node (lf 1286293) (lf 1597507) (lf 1957999) (lf 15033171985)) (node (lf 127004935774371) (lf 129207314768067) (lf 3187075) (lf 136351656640566))) (node (node (lf 368657) (lf 1396146674501730326) (lf 8120885273) (lf 3457381)) (node (lf 1237015) (lf 12953542837) (lf 15772475619) (lf 12080021511)) (node (lf 14966579351) (lf 5704884293) (lf 140203907735727) (lf 105563317338136)) (node (lf 10920724719606218129416) (lf 7449731143) (lf 3162383) (lf 119859653066816))) (node (node (lf 9961593105864873607174) (lf 31339772813337) (lf 122610245066907) (lf 3375481)) (node (lf 1253401) (lf 69823216705591) (lf 131407277777095) (lf 15033171975)) (node (lf 8265006124671624773776) (lf 127007486189767) (lf 202317723713584) (lf 116559507521576)) (node (lf 3288703019) (lf 101553310987325458780586000) (lf 3408169) (lf 117661971955796)))) (node (node (node (node (lf 1335431) (lf 139652607492186) (lf 1335431) (lf 1335431)) (lf 35737416605737) (lf 5704818709) (lf 3375425)) (node (lf 1543675923) (lf 101717107974297) (lf 140202833862875) (lf 12080021509)) (node (lf 120409073901723) (lf 9371810785588751483038) (lf 1117024664621465768) (lf 12482723857)) (node (lf 99517145063587) (lf 1044949476249747652) (lf 876635) (lf 136351522422836))) (node (node (lf 319495) (lf 12550824099) (lf 118211594469526) (lf 3490133)) (node (lf 46732801187861) (lf 136901614182553) (lf 9371954918370892693662) (lf 15704342533)) (node (lf 4228128799) (lf 13624713411) (lf 62129856897103) (lf 15704342545)) (node (lf 100617059360931) (lf 1679437) (lf 3416479) (lf 116560715481146))) (node (node (lf 630813) (lf 105015777091735) (lf 8120868937) (lf 3408231)) (node (lf 47832447049751) (lf 12953493661) (lf 15772442787) (lf 12482723847)) (node (lf 53330676293663) (lf 918844288368394372) (lf 140203773485263) (lf 119856968712216)) (node (lf 6789194545579406164104) (lf 14966989007) (lf 3227925) (lf 131954281152576))) (node (node (lf 1302663) (lf 66524816023607) (lf 122060489179290) (lf 3473785)) (node (lf 101715631349911) (lf 140200686117051) (lf 1071984270166999238) (lf 15704342535)) (node (lf 2885984291) (lf 127008023044291) (lf 16175145169) (lf 126455112319016)) (node (lf 3288719399) (lf 123709085556937) (lf 3309867) (lf 128657088397396)))) (node (node (node (node (lf 1597603) (lf 136354475212896) (lf 1597603) (lf 1597603)) (lf 106114751783081) (lf 117112082825364) (lf 3522881)) (node (lf 12013707411) (lf 136902151184567) (lf 123710025162911) (lf 12483338298)) (node (lf 1286173) (lf 11806208975238511067168) (lf 16040943843) (lf 13422362641)) (node (lf 1368103) (lf 1044949476249747592) (lf 1720444884026638398) (lf 109963377180726))) (node (node (lf 1368199) (lf 169328549208100) (lf 5839167561) (lf 3359067)) (node (lf 117110136283283) (lf 9150449853405433495704) (lf 6510321697) (lf 16644087928)) (node (lf 10805829787) (lf 15235342531) (lf 69826438324327) (lf 16643981329)) (node (lf 6715398561535624495238) (lf 14027432139) (lf 3547567) (lf 126456320278586))) (node (node (lf 1679505) (lf 855785096552530086) (lf 6510157849) (lf 3539303)) (node (lf 100615985504407) (lf 105565599989916) (lf 23891312676) (lf 13422362631)) (node (lf 87046200935750735069642768) (lf 56630687899719) (lf 9372026984762366017742) (lf 131951596797976)) (node (lf 8560118009301034123400) (lf 16040714443) (lf 3490077) (lf 117661166649416))) (node (node (lf 1695903) (lf 35737953542185) (lf 53332555816989) (lf 3219847)) (node (lf 6789122479188201341064) (lf 140200686117039) (lf 1071983720075411622) (lf 16643981319)) (node (lf 15235063971) (lf 8486466157489704943750) (lf 1728691) (lf 139649252048936)) (node (lf 12819243183) (lf 8855378520966094717072) (lf 3391797) (lf 119861129461846)))) (node (node (node (node (lf 303109) (lf 136354877866086) (lf 303109) (lf 303109)) (lf 1080969475564830864) (lf 52232641372183) (lf 3211591)) (node (lf 14161207443) (lf 106115288703129) (lf 140202699612375) (lf 14228168788)) (node (lf 10537361557) (lf 1441187618644951072) (lf 1974507) (lf 14362001425)) (node (lf 88858040197222780681601030) (lf 129207314784459) (lf 17114579134) (lf 123157516910646))) (node (node (lf 6198790635083801870468) (lf 828761849185206420) (lf 8120967255) (lf 3514795)) (node (lf 117110136348821) (lf 12550824091) (lf 15101313184) (lf 10200743943)) (node (lf 10671579287) (lf 5167947843) (lf 140203907735783) (lf 92369177608216)) (node (lf 10920724719606218145828) (lf 1712333) (lf 3244301) (lf 139650460008506))) (node (node (lf 112160656195716) (lf 855784546461073558) (lf 6376104027) (lf 3441009)) (node (lf 118209782210711) (lf 35738356211759) (lf 196819494158374) (lf 14362001415)) (node (lf 123708011454621) (lf 113812943986883) (lf 9372026984762097385646) (lf 100066832859176)) (node (lf 129204361715875) (lf 1712209) (lf 3162407) (lf 128656283091016))) (node (node (lf 270353) (lf 66524279119913) (lf 53332690034719) (lf 3441023)) (node (lf 828750302635262088) (lf 140200551866551) (lf 136904835915977) (lf 10200743953)) (node (lf 12013887651) (lf 12101424440460528091144) (lf 2040040) (lf 109963242962996)) (node (lf 16040452267) (lf 14295916739) (lf 3522869) (lf 131955757547606))))) (node (node (node (node (node (lf 1335429) (lf 128657491050586) (lf 1335429) (lf 1335429)) (lf 1450033) (lf 14698569923) (lf 3522871)) (node (lf 1450129) (lf 66524279021593) (lf 69825364418591) (lf 1187973)) (node (lf 120409073885339) (lf 7084410014100092207262) (lf 132506789159081) (lf 12080783412)) (node (lf 3557105701) (lf 128107132035269) (lf 1040491) (lf 126455917625396))) (node (node (node (lf 1613957) (lf 136355548954736) (lf 1613957) (lf 1613957)) (lf 12550856883) (lf 122609976533143) (lf 3178833)) (node (lf 29139004465171) (lf 106115288604825) (lf 140202699579551) (lf 15033475168)) (node (lf 1302559) (lf 4765294659) (lf 62129856929895) (lf 15033573472)) (node (lf 100617059377319) (lf 981897982156300482) (lf 3195139) (lf 139650191573046))) (node (node (lf 630801) (lf 11437260579666835849238) (lf 6510256201) (lf 3506533)) (node (lf 47832447000599) (lf 1581243) (lf 15504007363) (lf 12080701492)) (node (lf 14966841503) (lf 97926090784102505085681668) (lf 140203773485287) (lf 109961363914776)) (node (lf 92919941079177) (lf 7449862223) (lf 3211535) (lf 123158187999296))) (node (node (lf 1302673) (lf 66524279136309) (lf 120410684874907) (lf 3408249)) (node (lf 13745439023113) (lf 69823216672815) (lf 131407277777063) (lf 15033491552)) (node (lf 8265006124671624741008) (lf 127008023060679) (lf 1657386792661942320) (lf 117659019165736)) (node (lf 3020251173) (lf 114912858317001) (lf 3457321) (lf 119860995244116)))) (node (node (node (node (lf 1597575) (lf 126458870415456) (lf 1597575) (lf 1597575)) (lf 62126769446957) (lf 1531274456545656852) (lf 3408193)) (node (lf 1812111379) (lf 136901614297269) (lf 123710025195679) (lf 12080685108)) (node (lf 120409073868947) (lf 9371810785588483047582) (lf 1080992019110232232) (lf 12483436602)) (node (lf 92370051022980) (lf 936859236700815496) (lf 876603) (lf 139650057355316))) (node (node (lf 581639) (lf 12550824083) (lf 122060220711062) (lf 3359063)) (node (lf 83418980732527781374738436) (lf 7084382990303170461848) (lf 9371950412022486253726) (lf 15704563818)) (node (lf 2080595991) (lf 15235326147) (lf 62129856897071) (lf 15704662122)) (node (lf 127005338427555) (lf 5436448837) (lf 3449251) (lf 117660227125306))) (node (node (lf 630829) (lf 105015642841239) (lf 5704851481) (lf 3424615)) (node (lf 84023517438318590189256710) (lf 1581237) (lf 1053968771877191842) (lf 12483354682)) (node (lf 35736342732825) (lf 954875284410613892) (lf 140203773485231) (lf 123155503644696)) (node (lf 8560118009301034123428) (lf 16040730831) (lf 3227927) (lf 136352327729216))) (node (node (lf 1433735) (lf 31339772715033) (lf 120410617757850) (lf 3506553)) (node (lf 101715094462601) (lf 106115691372719) (lf 1071984270166999206) (lf 15704580202)) (node (lf 11208532131) (lf 127008023109831) (lf 1085498367650955440) (lf 128654135607336)) (node (lf 7449468967) (lf 132506252353741) (lf 3211569) (lf 131955623329876)))) (node (node (node (node (lf 873787397950718084) (lf 139653010145376) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030849705) (lf 117112082825364) (lf 3547567)) (node (lf 14161191059) (lf 101717107875993) (lf 140202833862863) (lf 12885991488)) (node (lf 2214830101) (lf 1441187619047669808) (lf 16040943819) (lf 13422960712)) (node (lf 56628540153895) (lf 1044949476249731208) (lf 140203773386943) (lf 116560447045686))) (node (node (lf 1630343) (lf 169328549208084) (lf 8120885333) (lf 3318163)) (node (lf 99516339658901) (lf 1531963) (lf 12986944728738600452128) (lf 17046683653)) (node (lf 10805829783) (lf 14161633475) (lf 69826438291535) (lf 16644186232)) (node (lf 8486285992611741450374) (lf 13758980293) (lf 3383707) (lf 128655343566906))) (node (node (lf 1286277) (lf 855785096552530070) (lf 8120967193) (lf 3285391)) (node (lf 118208171548823) (lf 1564735) (lf 1892455) (lf 13422878792)) (node (lf 123705863954585) (lf 56630687883331) (lf 9372026984762366017710) (lf 136349643374616)) (node (lf 8560118009301034107016) (lf 14966972615) (lf 3490079) (lf 119860189937736))) (node (node (lf 1695919) (lf 35737953542169) (lf 1826911) (lf 3416479)) (node (lf 720660063086346376) (lf 140200686117023) (lf 136905372803303) (lf 16644104312)) (node (lf 11476983971) (lf 1646665) (lf 15168323762) (lf 100067638165556)) (node (lf 16040468655) (lf 8855446076609906966672) (lf 3424565) (lf 123159664394326)))) (node (node (node (node (lf 565253) (lf 139653412798566) (lf 565253) (lf 565253)) (lf 12282405043) (lf 1540282755446259734) (lf 3227975)) (node (lf 12013756563) (lf 136902151184565) (lf 122610245099679) (lf 14362386518)) (node (lf 1286299) (lf 12953575609) (lf 1925325) (lf 14362484822)) (node (lf 88859811084653856798556166) (lf 120410416439491) (lf 140203706269886) (lf 126456051843126))) (node (node (lf 7379382255801213173892) (lf 1499191) (lf 6510272537) (lf 3375461)) (node (lf 6641530511650192507012) (lf 12550758555) (lf 123709957996704) (lf 10201653272)) (node (lf 12819095707) (lf 5704818755) (lf 132507192058063) (lf 98966247473176)) (node (lf 10920688686960707141640) (lf 1679557) (lf 3260685) (lf 109964048269376))) (node (node (lf 253969) (lf 1515577) (lf 6241869851) (lf 3457393)) (node (lf 6715326495144419672198) (lf 35738356211743) (lf 1612349146650951718) (lf 14362402902)) (node (lf 123708011454617) (lf 118210990497987) (lf 1974385) (lf 102265856147496)) (node (lf 129205167055019) (lf 62128917192783) (lf 3309863) (lf 131954818023496))) (node (node (lf 401425) (lf 66524279119897) (lf 69825498701911) (lf 3539327)) (node (lf 1269787) (lf 140200551866543) (lf 136904835915945) (lf 10201735192)) (node (lf 15235113123) (lf 128106595147973) (lf 16712007864) (lf 116560312827956)) (node (lf 12819226791) (lf 14295916691) (lf 3359031) (lf 136353804124246))))) (node (node (node (node (node (lf 1597573) (lf 131956025983066) (lf 1597573) (lf 1597573)) (lf 35737416622121) (lf 14698569875) (lf 3391803)) (node (lf 1712273) (lf 106115288719541) (lf 123710025195735) (lf 10201636888)) (node (lf 102815008776339) (lf 9371810785588751548590) (lf 136904835670185) (lf 12214255633)) (node (lf 3557138469) (lf 128106595131529) (lf 1040475) (lf 128654940913716))) (node (node (node (lf 73735) (lf 139654083887216) (lf 73735) (lf 73735)) (lf 12282388643) (lf 122060220809414) (lf 3244369)) (node (lf 46732801122323) (lf 136902151184553) (lf 8265145767599913156766) (lf 15435874309)) (node (lf 2214846491) (lf 5033746499) (lf 69826572574827) (lf 15435874321)) (node (lf 127005338443943) (lf 1053955576194228418) (lf 3219847) (lf 105565599039546))) (node (node (lf 237573) (lf 105015777091763) (lf 8120967253) (lf 3539301)) (node (lf 30238650327059) (lf 1532085) (lf 15504007331) (lf 12214255623)) (node (lf 1318945) (lf 117111478853827) (lf 131407411994831) (lf 116558433779736)) (node (lf 101716168335497) (lf 14027448523) (lf 3244303) (lf 126456722931776))) (node (node (lf 1433745) (lf 35737953558569) (lf 122060489244874) (lf 3424633)) (node (lf 2214797335) (lf 106115691405495) (lf 128108608413863) (lf 15435874311)) (node (lf 1335331) (lf 118211393151171) (lf 202317723467824) (lf 119858042454056)) (node (lf 3288703013) (lf 123709085573321) (lf 3522857) (lf 123159530176596)))) (node (node (node (node (lf 1335443) (lf 128657893703776) (lf 1335443) (lf 1335443)) (lf 62126769446953) (lf 14295908548) (lf 3440961)) (node (lf 10134659219) (lf 106115288719529) (lf 123710025162959) (lf 12214902838)) (node (lf 837756402579759250) (lf 1581121) (lf 1117024664621220008) (lf 12885426193)) (node (lf 98967120789636) (lf 8560226109437932765320) (lf 745531) (lf 102266795671606))) (node (node (lf 1122439) (lf 6863008549520194945170) (lf 999917328870719638) (lf 3473751)) (node (lf 117108257235091) (lf 9150449853405433594024) (lf 1843297) (lf 16107217008)) (node (lf 6375596055) (lf 13624729795) (lf 69826572574799) (lf 16107044881)) (node (lf 127005875298467) (lf 6241755205) (lf 3482023) (lf 119859250413626))) (node (node (lf 9887797121271134814212) (lf 100617327796375) (lf 8120868889) (lf 3457383)) (node (lf 100615582834835) (lf 1581213) (lf 2916420) (lf 12885426183)) (node (lf 53330676293661) (lf 954875284611965060) (lf 140203773452495) (lf 126454038577176)) (node (lf 8560081976655523119240) (lf 13893198023) (lf 3244315) (lf 139650862661696))) (node (node (lf 1695879) (lf 66524279136297) (lf 999919527894007962) (lf 3539321)) (node (lf 88520954912905) (lf 106115691372703) (lf 1044962122311188646) (lf 16107044871)) (node (lf 11476967587) (lf 7896134315035445444742) (lf 1859795) (lf 131952670539816)) (node (lf 7449600047) (lf 132506252353737) (lf 3326257) (lf 136353669906516)))) (node (node (node (node (lf 1089541) (lf 128658296356966) (lf 1089541) (lf 1089541)) (lf 132504104607913) (lf 14295793812) (lf 3342661)) (node (lf 10403111059) (lf 136901614297257) (lf 140202833862815) (lf 13422862408)) (node (lf 10478164982626875818004) (lf 1441187619047669792) (lf 131407411962059) (lf 14227767313)) (node (lf 56628540137507) (lf 50032947060803) (lf 17114710238) (lf 117659958689846))) (node (node (lf 40134926082057) (lf 1387139475112755220) (lf 5839167513) (lf 3408225)) (node (lf 117108525703317) (lf 1414164371814563866) (lf 15101313232) (lf 17046741118)) (node (lf 12819112095) (lf 8338874188302428700867) (lf 132507192090855) (lf 17046683665)) (node (lf 8486322024707295297670) (lf 1679563) (lf 3178765) (lf 131953878499386))) (node (node (lf 1679493) (lf 828762948696850582) (lf 8120770585) (lf 3375473)) (node (lf 118209782161559) (lf 35738356244535) (lf 196819964190790) (lf 14227767303)) (node (lf 123708011454623) (lf 56630687948871) (lf 8855513644349823500462) (lf 139648178307096)) (node (lf 10994736874783114616866) (lf 16040714439) (lf 3211553) (lf 123158724870216))) (node (node (lf 927837191354318982) (lf 66524816023605) (lf 53332690034775) (lf 3359103)) (node (lf 828746454143238280) (lf 105015911309487) (lf 132506789404873) (lf 17046683655)) (node (lf 12013854883) (lf 44535120453701) (lf 2039929) (lf 102266661453876)) (node (lf 11745452199) (lf 14430150867) (lf 3473717) (lf 126458199326806)))) (node (node (node (node (lf 1122437) (lf 131957099724906) (lf 1122437) (lf 1122437)) (lf 12550840499) (lf 122609976631495) (lf 3342663)) (node (lf 14161240211) (lf 101716973658265) (lf 140202699612367) (lf 14630469637)) (node (lf 10805813397) (lf 12953526433) (lf 1974477) (lf 14630469649)) (node (lf 96218610196643) (lf 129206509461699) (lf 140203706269886) (lf 128655075131446))) (node (node (lf 7379454313395251101828) (lf 1396149973103861798) (lf 8120885321) (lf 3391845)) (node (lf 7822122132367603810436) (lf 105015911276699) (lf 123709957996704) (lf 11274616839)) (node (lf 14966579355) (lf 5167980613) (lf 132507192058031) (lf 100065759117336)) (node (lf 10920724715757726105608) (lf 5436465223) (lf 3293453) (lf 116561118134336))) (node (node (lf 385041) (lf 35737953558581) (lf 6376087579) (lf 3482023)) (node (lf 7895918115861830975622) (lf 69823350956087) (lf 131407277777123) (lf 14630469639)) (node (lf 7084274890716363292816) (lf 127007083520195) (lf 62129856716849) (lf 105564391079976)) (node (lf 129205167022243) (lf 62128917192781) (lf 3326247) (lf 136352864600136))) (node (node (lf 663569) (lf 35737953443865) (lf 69825498701903) (lf 1089543)) (node (lf 50029725442067) (lf 140200551866527) (lf 128108608430249) (lf 11274616849)) (node (lf 8338730055520019054755) (lf 128107132035271) (lf 2039992) (lf 117659824472116)) (node (lf 16040452263) (lf 14698602707) (lf 3408183) (lf 139652339056726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fbc3fe84311025 0x111c21a87f49057 0x1f8c21d87e6905b 0x1de2415c82b105a) (w 0x1dd2416c26504d6 0x20be416879104ee 0x20c621d843f0fad 0x20c43fa84510fa5)) (q (w 0x20ce140875a9063 0x9dc3c848358f22 0x20e60d484ee906f 0x13ba41dc0d70855) (w 0x163c3d8483d8346 0x21062e28062907f 0x18c2d286730b89 0x65c0cc88438002))) (q (q (w 0x211e1b28426908b 0x16a41cc5711071 0x192426b48498a3a 0x213633c85fc9097) (w 0x20aa427c23f0cc6 0x15dc428c3ff07f2 0x6140cf876890a7 0xb1c24f878300ee)) (q (w 0x42c372885308ce 0x21244078585102a 0x214e3528725020a 0x8d405084151055) (w 0x126c3e2878304ee 0x15bc23382c5058e 0x18fc268885302fe 0x161440a85770be6)))) (q (q (q (w 0x1c940828849101e 0x19c42db41058d4a 0x4429c04f0b42 0x1f9c05380ab10ab) (w 0x61c0508323082a 0x8cc11a80150306 0x19942d585f3020a 0x1f143c182770af2)) (q (w 0x1b8c35182c5058e 0x43415e86e50e46 0x16c1db83bd0756 0x41608e87250d4a) (w 0x168c05385a10001 0xf8c20a86250fce 0xddc0508339077e 0x8d42678561064a))) (q (q (w 0x17cc31f865b09ae 0x16d42d585ad0c92 0x15e433186650cce 0x16c3c183ab04ee) (w 0x149416282c70f8a 0x131c265880d101e 0x1a9439186e30d46 0x16e20b3c1670e4a)) (q (w 0x168602783778b4e 0x6040bf45a38b8a 0x166c40a45a78326 0x17161db805a8b73) (w 0xb2442446a38a32 0x216639286a510af 0x214e000818710a5 0x15ea42dc5b51095))))) (q (q (q (q (w 0xd24415485d8a0e 0x2186261857490bf 0x218e2d585f30469 0x2196250849f00ed) (w 0x1f5a433c4271055 0x65411f486986a6 0x21b6062824090d7 0x1f5a321c5af0c85)) (q (w 0x434234486f8866 0x193e32f864e90e3 0x8fc26c88738c06 0xd0442e87d690eb) (w 0x211243bc63d099e 0x199243cc0cb0192 0x21f631f887b8cea 0x15d243fc5410b2d))) (q (q (w 0xbf403b4881898e 0x16142dc488385fe 0x11aa2dcc859101e 0x16e444183d30572) (w 0x162c40087250dca 0x21644078585102a 0x4140b3818e8b73 0x1a9416385431022)) (q (w 0xb0423185750592 0x1b94392886503f6 0x16e42c588010b2a 0x21644078585102a) (w 0x94c14c80de820b 0x19e42f0416784b6 0x1364442c1bb0c92 0x97c1078195030a)))) (q (q (q (w 0x105443b87e6910f 0x21de2f882350142 0x16d4425885d10d1 0x97c443876910ee) (w 0x41440981670f36 0x148c160810d08c6 0x126c3fa81ff0942 0xb1c3c182c50f8a)) (q (w 0xb24352805b077a 0x150c408859503f6 0x16e44328551101a 0x1b94392858b1002) (w 0x21644078585102a 0x15cc15d846c820b 0xb2402d83b7020a 0x162c40087250d4a))) (q (q (w 0x1662082c859101e 0x1b94432816785fa 0x1c942c58801020a 0x21644078585102a) (w 0x212e0ec82c08b73 0x20542dc81050b2d 0x41642c880f0b0a 0x1da2dcc4c70029)) (q (w 0x13f427748598402 0x77c28c48658346 0x15441eb807690d3 0x21661eb885890ef) (w 0x134a444c3f70851 0x19e4324488b8682 0x13bc2b7842a911b 0x95a447c36509f6)))))) (q (q (q (q (q (w 0x17ca448c21d051a 0x14ec2b6487b90f6 0x22561fb842a9127 0x13ba30ec6610c39) (w 0xd9444a489786ca 0x226e149857e9133 0x1a2c00d8019046d 0x227632f866a8d17)) (q (w 0x196a44fc49b085d 0x1594450c6670cd2 0x229644686629147 0x198c33bc6790ced) (w 0x22a632185f6914f 0x18aa455c2a10b01 0x17cc11b45b18b62 0x150c03b462b8cea))) (q (q (w 0x16cc2fd48ad894a 0x227644e85e48bf7 0x22be1fb84910851 0x6fa458c84d0be1) (w 0x22ce2fe85b50bc2 0x17cc2d585e3037d 0x22de29d8598916b 0x95245cc5af0bc9)) (q (w 0x136245dc21d051a 0x95245ec66b0c9e 0x85c19048bf844a 0x230e1d1846c9183) (w 0x183a462c5071155 0x15e2463c6670cd2 0x232e2da88c98cc6 0x182a333c5ad0ccd)))) (q (q (q (w 0x103a466c5fd0cf2 0xd9421648cf8692 0x234e280857a91a3 0x10a246ac6750c7d) (w 0x19d42f948d7890e 0x236e14e857e91b3 0x15fa46ec8d90c19 0xd4426b48df851a)) (q (w 0x238e27a857a91c3 0x166a472c1fd00ed 0x165a456c599115a 0x23a625188e78a9e) (w 0x136245fc2e7117d 0x14a426b48eb8a52 0x23be28f805a91db 0x23c600e801b09a5))) (q (q (w 0x179a23fc47f0b25 0x192426d45e78b66 0xdc22dac8c90b6a 0x9742bf48c98652) (w 0x235e1ff88d691e7 0x23ba47ac35309ad 0x223431e48f785a2 0x23e610781c2911b)) (q (w 0x18f2316c6790c59 0x14e42cb48fb8cf2 0x23fe151857c91fb 0x1602480c2a30afd) (w 0x19942bc490384ba 0x6bc12b49058b56 0x24260c984f2920f 0x10b22f9c9050be5))))) (q (q (q (q (w 0x1882482c48f06c2 0x15cc12a46218cbe 0x24360d082569217 0x17942d7866b0af1) (w 0x179627b84ec8b5f 0x3e2487c36309d5 0x16a488c2a502ba 0x245628f8913859e)) (q (w 0xc401a842f0db9 0x246629f856c922f 0x165c2cd82f510b1 0x24760d481d29237) (w 0xd3248fc3f908d1 0x1342490c32b076a 0x2a411a49239152 0x1c241788320924b))) (q (q (w 0x24a61a084ce924f 0x13a495c1851115 0x13fc27545b78b6e 0x21c0428892925b) (w 0x24be2c2872c9127 0x1c42498c2770465 0x20c13b8265124e 0xb7418c4927810a)) (q (w 0x32c12049338296 0x216c32b40cb85ba 0x168c031485b8ac2 0x169633985a48b47) (w 0x5249ac343099d 0x136a49bc2210446 0xb5c1204939832a 0x136249ec0c51277)))) (q (q (q (w 0xf842b3493f8a66 0x16b432084d09283 0x16ce2d986128b5b 0x19942d5863f09a1) (w 0x184e0d784ee8b57 0x43a31fc1af09e5 0xa5c48e4943880e 0x135a4a2c0850102)) (q (w 0x83c2b149478a46 0xb1c46f83049293 0x15fc18e806700ca 0x1a1404a80c09297) (w 0xa34384494d80a2 0x25462188724929f 0x7024a9c185046d 0x3e437e41c1841e))) (q (q (w 0x20c040825d0506 0x1a1426285b892ab 0x4426645b98d72 0x65c26c44cd801e) (w 0x256606b80f892af 0x256e06b829101f1 0x134a4aec0830102 0x258611b895f8816)) (q (w 0x61411988a91115 0x1936334864c92c7 0x19a430049658cf6 0x259e0ca84d88c03) (w 0x8da4b4c5070e02 0x13ec1c9496b8152 0x25b6043808106ca 0x15b24b7c5890e19))))))) (q (q (q (q (q (q (w 0x25c6043808509ea 0x134247dc8fb0bf9 0x13342ba4973830a 0x25de05c86fc92eb) (w 0x16624bcc0d71129 0x25f616a897b8a46 0x17f4324823f09b2 0xb544bd856292ff)) (q (w 0x260e22987149303 0x21a24a3c351128d 0x149426b48698996 0x261e0c28232930b) (w 0x20406b829901f1 0x2e407d49898106 0x263633c86569317 0x1ae4074808f01b9))) (q (q (w 0x10ec392498f80ca 0x264e13b85789323 0x20c17882930641 0xa8c4c54293810a) (w 0x9024c5c0830102 0x111c38c49958186 0x266619c84ce932f 0x3724cdc3f7108d)) (q (w 0x19435c80b90166 0x267e4ca8428933b 0x18a31cc63b0c71 0x21e411f45c78b8e) (w 0xfdc21348798482 0x197632f865c9343 0x1c1232fc5290e61 0xc124c5c6fd1316)))) (q (q (q (w 0x146c39649a3858e 0xd1c1b949a58a66 0x1ae40348393072a 0x18ba4d3c0870102) (w 0x14ec2cb462f8c9e 0x26ae22887149353 0x1cb24d6c09d021d 0x14a429387290986)) (q (w 0x1bf406b8708935f 0x181630a86049363 0x9022fec8cb0bf9 0x190230ac317119a) (w 0x8942ba46418cd2 0x1a1435c89369197 0x26ce1078566926f 0x96a4dac501134d))) (q (q (w 0x106441549b785f6 0x1df434d88f69373 0x1a7447b877e9377 0xfdc0918410937b) (w 0x840128414937f 0xfdc4df88ef1383 0x23ba4ddc9bb137a 0x133a4dec0210246)) (q (w 0x270e26b89bf911a 0x270a4e2c32b074d 0x22a411949c786a6 0x272e2c588209393) (w 0xe9a2e1c6710b85 0xcd6234846b066a 0x25ca4e6c141085d 0x1fe24e7c1851392))))) (q (q (q (q (w 0x12942cd49d18b1a 0x273a4eac30313a7 0x140c384870104be 0x2142cc856d05f6) (w 0x15a42bd49d7810e 0x1c4438289d713b3 0x1c224ebc2c5058e 0xb4c14989cf04c2)) (q (w 0x140c380894b0e0a 0x275c4ec85990ada 0x252e0288085010e 0xb3c03b868111dd) (w 0xfdc20849d785e6 0x1d9c2c5876c93b7 0x9cc130879093bb 0x277e28d89dd139e))) (q (q (w 0x9cc4b188950db1 0xd436886d50d82 0x277c18080770062 0x275c24d85010a06) (w 0x16642cb84a3094a 0x147c1f849d79296 0x275c2bd43f18ada 0x277e281857a93af)) (q (w 0x15b24ebc9d913ad 0x1f924f0c2150a86 0x27963d589e38b1e 0x59a4f3c4a310fd) (w 0xcc47241678a86 0x1dc09e846891cb 0x166c2cb89170a86 0x252c20c849b07fe)))) (q (q (q (w 0x504214491793ce 0x10b24f5c4a513d3 0x234c4f5840106e2 0x1dc25288e30282) (w 0x1f524f5c9e71296 0x26ec2c584cf0682 0x10644bf86790c7a 0x252c469891713ae)) (q (w 0x27724bfc8f3032a 0x163c40249bb8a36 0x146c4dd897f13bb 0x25fc3ae49bb922e) (w 0x220c28d89bb0f6a 0x1e62441c94b13ce 0x146c441879f0b16 0x220e48b89eb0602))) (q (q (w 0x220c35488f70f09 0x140c4a589d711c6 0x7cc2cb849107e2 0x234c4a589eb0a86) (w 0x279c4a588ad13ce 0x220e16b823e87e3 0x27642cc48ad84ce 0x245e16689a291ef)) (q (w 0x1b4362889111ee 0xfc4018803300d6 0x34c12a43f193ae 0x48c05f489185de) (w 0x51418548f78476 0x25fe02c82d29297 0xc1a309c4c70c25 0x1712183c30900e2)))))) (q (q (q (q (q (w 0x247c184c467023a 0x16429045c587f2 0x26ee0d7825a9347 0x18624ebc1a904a5) (w 0x27c4ba46198ce2 0xb0408e86a2813f 0xe7e1cf83368d47 0x19224bac5070b05)) (q (w 0xe44884649931a 0x27661ff8574931b 0x1faa4f3c49b0b3d 0x27b63f289eb8b16) (w 0x12e24f7c35d084d 0x5bc0c749f187d6 0x13c1bb85ec82df 0x169400043778422))) (q (q (w 0x17b624384268b4b 0x16fa4f9c4510fcd 0x8fa2dfc04f0c6a 0x166a0f6c1ef03da) (w 0x170c03141ef8922 0x27d62c287ea8b87 0x3ea2fac6690be9 0x98c43646698072)) (q (w 0x27e61ff842693ef 0x15fa4fdc4c309e5 0xdb427949fd854e 0x54413a831693ff) (w 0x248601289209403 0x6324e2c3b51389 0x8c0c7418d8046 0xd3e012834e831f)))) (q (q (q (w 0xd321a5c0250695 0xcc0da434d804a 0x6de01981b6836b 0x6420b1c08302c5) (w 0x21410c41918046 0x38601880e08433 0x37a0d9c0330365 0xc406e40df8062)) (q (w 0x216601a885881bb 0xf20b0c08302c1 0xbc01d403d805e 0x59604181648077) (w 0x86a0afc08302bd 0x84060421b810a 0x2fe01080be8183 0xfca05ec0210179))) (q (q (w 0x21c1fa43f3810e 0xfe017803e87eb 0xdba1b8c03506e1 0xd41b9436f806a) (w 0x251627e894486e7 0x2192464c0351191 0x1fc1f14865898e 0x7600e834487c7)) (q (w 0x66a1a2c02d06b1 0xac0ce419b8056 0x62600d8188833b 0x2b2108c07d0421) (w 0x1ec0a940198032 0x33601480cc815b 0x249a0a9c03510ed 0xa44448435984ba))))) (q (q (q (q (w 0x224611389ba90ef 0x23d2493c2ab12e9 0xd448d49bb8a4a 0x27604e809e9237) (w 0x204fc02b1089 0x16f402740018b52 0x16ee2dd804e8b53 0x18a027c5c1009d)) (q (w 0x174c08b40638b92 0x4c62ea8130822f 0x18c21d8c6230761 0x18ec08b45bd8c76) (w 0x4c631d8130822f 0x181a2e0c6790c65 0x19c42ed45c98cea 0x175633985d88ba7))) (q (q (w 0x17322e5c6610b95 0x198400045cd8cc2 0x16a632a85a88003 0x177a031c63500c5) (w 0x18242f745d98c12 0x13e304804e8bb7 0x52018c0310029 0xbc00a406f80de)) (q (w 0xce0198014805f 0x5201ac0350029 0x1b400a406b80d6 0x177e35c801480db) (w 0x522f7c6e10029 0x1b0400a46078d9a 0x188e37480148c13 0x52318c6bd0029)))) (q (q (q (w 0x1b5400a46338d8a 0x18ee37680148c6b 0x5232ac6f90029 0x1b9400a46618dea) (w 0x19ce36480148ce3 0x5233ac6d10029 0x1b7400a46798db2 0x5637880148d73)) (q (w 0x1da004c00900ed 0x3403b400b8016 0x1de3408076801b 0xea01ec01f0079) (w 0x7c01f403b803e 0x5be011816e807f 0x177a017c01f005d 0x1a1403b45df8d0a))) (q (q (w 0x17be35085ee80ef 0x1822303c6930c0d 0x1aa431146098d12 0x18c634386308c47) (w 0x18d2319c68d0c65 0x1ab431d46358d2e 0x195635b86548c77 0x19c2330c6b30cc1)) (q (w 0x1a3c33946718d4a 0x19d634a86748ce7 0x1ae233cc69b0cf1 0x1abc00a46818d3a) (w 0x1a864668314802b 0xb5c1338195047e 0x54413f831a8d73 0xb5c13383148d7b)))))))) (q (q (q (q (q (q (q (w 0x1b1613989868d83 0x8ea364c4fb0b01 0xcc27946cd831a 0x10f43aa46d1806a) (w 0x1a0236ac8130ffa 0x1d2236cc6710876 0x95236ec43b08aa 0xe9428c46e181b2)) (q (w 0x1d32372c01302f6 0x1b7636e87f50886 0x1ba63a580c50f31 0x1bb60018005045d) (w 0x1bc613f82670e7d 0x1bc43ad82690e75 0xfe040803e8de3 0x38237ac4c509d5))) (q (q (w 0x1b7436a46f98286 0x21161a4838c8dab 0x204c3aa84530fbd 0x1f5c22a87449407) (w 0x114422b874c940b 0x37a501ca03140a 0x13242ba4a058286 0x8842ba4a0787f6)) (q (w 0x8411d4a098996 0x4fc0874a0b8046 0xb641718790941b 0x28461ea8372941f) (w 0x284e01a80310855 0x5fa50ac1ad09e5 0x58250bc1fb03fe 0x4fc08841618272)))) (q (q (q (w 0x9c4137873a9433 0x1d6c142873e9437 0xf742d14a1b9436 0x77c3514a1d87be) (w 0x284c199842a8d47 0xf2c1ea8392943f 0x128c252800c9443 0x16242c387ae9447)) (q (w 0x1d7c13d8778944b 0xa0413b8758944f 0xef419b4a27944e 0xb3c4244a29876e) (w 0x28b62c7880a9457 0xaa42bf4a2f8b12 0x1ae610786b89463 0x34004800b0bdd))) (q (q (w 0x13ec2bd47218e42 0x28d614c857e9467 0x1acc39a8a2b1041 0x28e61718240946f) (w 0x28ee10782730629 0x28f621884390fa1 0x21be51e886f0fcd 0x1af249fc195127d)) (q (w 0x35c12a4a3d841e 0x29061078314947f 0xfdc521c0d70851 0x1d5c14c87a4948b) (w 0x168a35ec6bd0d82 0x8da360c7270dce 0x22c43624a479152 0x83c27a88269163))))) (q (q (q (q (w 0xfe42084a49903a 0x28360488a0c9497 0x48c02d83b708da 0xfe44e085c51496) (w 0x29361e889c48b8b 0x1052184c30908d1 0xedc1de846d141a 0x8ca506c2cf1226)) (q (w 0xf7c2b045f38be6 0x34004803287bf 0x1ce42e287f0949f 0x294651782b50b12) (w 0x8d2529c0ab0469 0x2a45008a5591ba 0x2966518868694af 0x1c7252dc5290f8d))) (q (q (w 0x262638486fd1312 0x70e03c807d0385 0x29760d7836d149d 0x6bc2178499149d) (w 0x1e9252ec3ff14ba 0x29863e78a5f85ae 0x8fc35e81951491 0x17c446c884d0c1a)) (q (w 0x15ec2bf87a50d8a 0x1f3c51a8a5f146a 0x9cc35b87391456 0x111c4148a2b0f9e) (w 0x208c3b987390d6e 0x1d5a35ec5890b1a 0x162435e8a498892 0x162440a46bd94a2)))) (q (q (q (w 0x168a35ec6bd14a3 0x28341844a5f8686 0x16243c64a0d87f2 0x290a35ec6bd14c7) (w 0x35c07b4a6587fe 0x29a6005866094cf 0x1ffa535c00b0c11 0x2c3194a6d8876)) (q (w 0x29be3828009001a 0x29c60ca884f0af1 0x111c4158a650ea9 0x35c4858a4294e7) (w 0x46c04880bc9217 0x29de0d5825294eb 0x9c0158185037d 0x29ee0d884f294f3))) (q (q (w 0x15d253ec13f08d9 0x90253fc2270996 0x62540c0c30bfa 0x29f423340198b96) (w 0xca41be834a8b97 0x186e30d834494fb 0x2872541c27514ad 0x22c0664a1d80fe)) (q (w 0x2a161fb840e819b 0xd2a543ca750829 0xc621dac32b076a 0x29da544c27f02a2) (w 0x13d42c04a77844e 0x9ec13987cc9517 0xf8c0278628951b 0x2a4624384ba951f)))))) (q (q (q (q (q (w 0x13024adc15d12b5 0x1a6a549c083010e 0x2a560108025082e 0x159254bc1850385) (w 0x293a54cc07f00fa 0xb4a54dc493091e 0xe141f94a9d8242 0x12ec1e583b90af6)) (q (w 0x249254fc4170982 0x57425d492584ea 0x2a8e2438a649543 0x5ae0b581e503ad) (w 0x13020ebc87b0469 0x10543f541e587da 0x21ee19c840e87db 0x2a9622b84410ff9))) (q (q (w 0x2a9e21583d51191 0x2aa60108025082d 0x3ea555c53709d9 0x340184aad82ba) (w 0xe41c84aaf8016 0x1314263863a9563 0x2ad609d80dc9567 0x2ade251854f0b3d)) (q (w 0x214a55cc28d04a5 0x2433848538306 0x1ec255dc7250016 0x41441f4abd820a) (w 0x4840918a9e907f 0x2afe09c815e953f 0xeec25b84c1063e 0x196254fca9f00b6)))) (q (q (q (w 0x2b0e4a48ac191aa 0x133a562c527099e 0x2b262b78ac790f6 0x1584565c8a10af1) (w 0x218e43185fe959b 0xdca567c3ef0981 0xfbc1c94ad18652 0xb241de805a95a7)) (q (w 0x208a56bc5c515ab 0xb4402d4ad98b16 0xd541ab884295b7 0xcc41e4837295bb) (w 0x18be31784da8663 0x58a56fc18709a1 0x4dc2cd4ae18272 0x2b962c686ac95c7))) (q (q (w 0x8ba573c5731381 0x1a6a574c2cd058a 0x2ba2575cae70892 0x15fa574c0050006) (w 0x11b2576c6ed0472 0x16243494aef87a2 0x2bc2579c22515e3 0x83c3044af5843e)) (q (w 0xd0c19e885495ef 0x2be627d836e90ab 0x2bee24f858f0bdd 0x1a3257ec5450b31) (w 0x182257fc673043a 0x161c2f74b01830a 0x2c162c786929607 0xc52583c5870d6d))))) (q (q (q (q (w 0x61410785ad0c1e 0x2c0658082369613 0x299a585c44d0c61 0x6ea586c021003e) (w 0x1a3c1078b0f832a 0x1a1c52c82990d2a 0x179c2fd82370152 0x296612e8ae70d36)) (q (w 0x25ca588c20f0375 0x540c28a590c8e 0x14042bf86090c46 0x14003850709f6) (w 0x258c3044a598006 0x1a6c0018005000e 0x2c4e52c869715ce 0x2c2c58ac2ab0afd))) (q (q (w 0xc00280071626 0x296434b8ae70d36 0x58a52cc57b11e6 0x7c07d80f701aa) (w 0x1a5a585c0550042 0x2bc435b4b13889a 0x87410f8aec95e3 0x2b9252cca590d1a)) (q (w 0x110c3304ae58a72 0x1c002800314b2 0x2bb407b868695db 0x8400f80030df2) (w 0x165a58bc69d043a 0x87c3498b1715ca 0x15044f4807695cb 0x15cc2cd85970a86)))) (q (q (q (w 0x2c2c3434b1795ca 0x150c2cc82f315d6 0x124425286a500ee 0x2b965728b170946) (w 0x2b965728af50d6d 0x1852575c21703a9 0x3ec07b81470186 0x185616f8021003e)) (q (w 0x19ca58bcb0d0d01 0x1a1c30a8af395e6 0x29643308277089e 0x185600380050006) (w 0xe340aa88590b2d 0xfbc07d81ef0922 0x18d434386810d4a 0x112c2278435088e))) (q (q (w 0x1a140128021003e 0x140018a590cc2 0x2b8c0b14b19800e 0x2c6435b4ae395c2) (w 0x2b9431986950c2a 0x18560028003000e 0x15e258cc49510fd 0x2c6e0c285ab8b56)) (q (w 0x85c0e5824f01ed 0x9f434486730d0e 0x7c011827b04ca 0xc52c86610042) (w 0x19842bc8007000a 0x1c002800314b2 0x7c0118aea842f 0x2bae4c38608849f))))))) (q (q (q (q (q (q (w 0x85c33288d9049e 0x1c57286330c2a 0x2baa58ec0050006 0x185410b866511b2) (w 0xc0038ae50c66 0x24a434b4aeb800a 0x2c745758b1f8a0a 0x185410b866511aa)) (q (w 0xc0038ae50c66 0x2c7c1274aeb800a 0x2354575827b0d12 0x2b9431982170cca) (w 0xc52c86610c2a 0x1bb210bc007000a 0x17ba127c2eb05e2 0x19e230ac4a10b16))) (q (q (w 0x1c00282171382 0x18ea10bc5730006 0x1400185850a36 0x2bb434e4ae5800e) (w 0xa6c03b86310946 0x16640a2824f05e6 0x1c00280030b2e 0xbd430a859a849f)) (q (w 0x150429c80770d5a 0x2b9435b824f0a86 0x85c00380050006 0x140018614849f) (w 0x32456e429b800e 0x255c0cc82410d3a 0x91c0a0868f085e 0xd4414d859b05aa)))) (q (q (q (w 0x193c42684d909ae 0x4942bc866b0cc6 0x14e431180770d5a 0x5c29d85430a82) (w 0x19842b986830cfe 0x1c002800314b2 0xa6e291821704ba 0x11d420d842f0d01)) (q (w 0xb7c12085930186 0x1c00280030ae6 0x106e1a8884d0cee 0xc29b84d70c45) (w 0x14e62918007000a 0x106c29c85850d59 0x162430382250d1e 0x97433586630c9e))) (q (q (w 0xa6c35b8523042e 0x1a5400380050006 0x29643308579049e 0x97400380050006) (w 0x15e4330429b842e 0x140018a590837 0x85c12e8539800e 0x2b7616f823e8c2b)) (q (w 0x9740c982490d1e 0x39c07a86868493 0x51c0618021003e 0x73c102831481cf) (w 0xb7c11f81950d12 0x16cc12e801f0046 0x92427686230cde 0x1a5430a8663109a))))) (q (q (q (q (w 0xa6c2b88217049e 0x2bcc0038003000a 0x92600380050006 0x1a2422782950d0d) (w 0x18cc57386c50d36 0xc52c8661043a 0x1a5a572c007000a 0x2b9c282869b0896)) (q (w 0xc52c8661055e 0x93c10b8007000a 0x23641248ae515ea 0x93c34a86150cca) (w 0x59c5824249842e 0x2c6424580770bde 0x51400380050006 0x92435b85990b2e))) (q (q (w 0x296433086d90536 0x93e00380050006 0x1dc0b382390dd9 0x165c0a2824f0946) (w 0x92435b8599048e 0x19e210bc2170536 0x8422382398826 0x29643308573004a)) (q (w 0x91e00380050006 0x198413b826b15fd 0x1c002800314b2 0x93e12386a48493) (w 0x14e214dc4290d01 0x29c58042af8cde 0x87c07d8633054a 0xb8c33a860702ba)))) (q (q (q (w 0x1a040f786b705be 0xb5422784350d0e 0x198c46c884d0482 0x1a6c010801f0cca) (w 0x198412386a515ce 0x1c002800314b2 0x2c1c2f742478a72 0x93c21488d70922)) (q (w 0x1c00280030ae6 0x1406486810186 0x91e1238003000e 0x9ac30acae90ce9) (w 0x198411e82470ddb 0x1c002800314b2 0x2b960ae86d8848f 0x8400f80fb161a))) (q (q (w 0x874319827d0d0e 0x92433a8a590cc2 0x14123867304ba 0x962124c003000e) (w 0xaba575c1a505da 0x1a6c05382350bf6 0x15cc01280210826 0x91c339821d0c66)) (q (w 0x92400380050006 0x842278238848f 0x29643308573004a 0x8e600380050006) (w 0x92610481ed0ac5 0x124434d84350d39 0xc52c866115ce 0xabe1278007000a)))))) (q (q (q (q (q (w 0xc52c86ed0cc1 0x104e11e8007000a 0x4a40b4833d1085 0xc5c26884cf0a5e) (w 0x924120823f0b26 0x1a6c574869505be 0x1a0c33f80171382 0x235411e82470ae6)) (q (w 0x2134335865d0cca 0xabc35b866f0b66 0x104c29c86630cee 0xc23a8217002a) (w 0x185210bc007000a 0x14001823d05be 0x166c35b4247800e 0x85c16a8247055f))) (q (q (w 0x2b9c21a869a848f 0x140018a590cc2 0x30c2b9829b000e 0x198c42682470482) (w 0x1400184130a72 0xc5a10bc217000e 0x14bc23f40e781ce 0x1a044ad82d2848f)) (q (w 0x7c11c84350d0e 0xc52c866100aa 0x89410e8007000a 0x85c3398ae70d36) (w 0x93c0018007000a 0x8e612e81ca842f 0x1ab4175858d0d25 0xf642cd80770a96)))) (q (q (q (w 0x282c346424f80ee 0x21d410b825d04c2 0x22f42bc429b832a 0x163416286068827) (w 0x1ab400380050006 0x1982127c24f0a9a 0xaa4079447f888e 0x18c2079c021003e)) (q (w 0x1a9434e80f3087a 0x125c25281430272 0x1c00280030b36 0x125c2cd40f385ea) (w 0x1856127853985ea 0x3cc33084190db1 0x185400380050006 0x274c34040f3849e))) (q (q (w 0xc12782f501e6 0x135a079c007000a 0x3cc2cb424f86ae 0x1a4c57d807686af) (w 0x166417582f305ea 0x3cc0028003000e 0x2ab2079caf106ae 0x27021abc021003e)) (q (w 0xfe420a461587ee 0x2c0c01280210c67 0xc58140258cf2 0xd5a349c007000a) (w 0x14042c14357854a 0xc21880248b07 0x3ca012c007000a 0x141c58940f3858a))))) (q (q (q (q (w 0x2a542bf857b055a 0x1bb607180f30462 0x286403b81fb0581 0x21d61e680769087) (w 0x1a6a356c58b0d59 0x1bb43308aa9089e 0x1bb60018005000e 0x3824e0c4fd0b01)) (q (w 0xc07b80fb026a 0xc5a4e9c021003e 0x32a52cc25f05ae 0x10d433040cb84be) (w 0x1a6c00380050006 0x5042cd4aa99552 0x3d407086f9155b 0x17fc46c89868df3))) (q (q (w 0x238c5848014930f 0x261c11f81950d52 0x274c155860904be 0xc37686870832) (w 0x1a3c16f8007000a 0x261e55480f30d2a 0x1dc1f98155097d 0x1aa4471854f1466)) (q (w 0x166c29182010536 0xb0202bc0570b2e 0x181c573c1dd05fa 0x17bc2c5858f0c76) (w 0x125c2458a1900ee 0x1c0028003092a 0x15a574c21700aa 0x2ba6574859b05aa)))) (q (q (q (w 0x125424b848b1085 0xb5c2cd85990c0e 0x1c002800305aa 0x1a54347821700aa) (w 0x2ba435b484381e6 0x274c1558609130e 0x1c00280030832 0x1a3c37686871552)) (q (w 0xaac02b8608930f 0x1c00280030afe 0x7c54080f680af 0x3cc34a825f0042) (w 0x274e34786ed0d0e 0x3d4216815510b1 0x1a163428021003e 0x3ac06a8875097d))) (q (q (w 0x15c33089d30d0a 0x165c2cd88430402 0x261c340868f0922 0x1a1c0018007000a) (w 0x80418640578dda 0x15c34986b681d7 0x144c3868111ae 0x2c0a342c003000e)) (q (w 0x261c340869387fe 0x1adc0018007000a 0x13842ba484380ae 0x1a5c22586b30af6) (w 0x182243ac21706ca 0xc2bf82ab1272 0x188c20d8007000a 0x210c213835110ea))))))))) (q (q (q (q (q (q (q (q (w 0x180c302864f0cde 0x97c34280c30482 0x1c00289870d02 0x1bb43438a950006) (w 0x1a3c02b86b705be 0x10a2342c0f30d2a 0x121c58146938d26 0x1a0402b86b70d0a)) (q (w 0xc0038005130e 0x541558af680af 0x1400183f11616 0x19e2342c695000e) (w 0x198422388438c2a 0x180430783150d0a 0x1a5400380050006 0x30c07a46858d4a))) (q (q (w 0x8400f86850482 0x1a3c079869504be 0x1a1602b86ed0d0e 0x58c34282d50b35) (w 0x1a16079805700aa 0x163c3038ae70d59 0x1dc02a8a19042e 0x1a1424d85ef0946)) (q (w 0x1de0018007000a 0x1c002800308fd 0x18d223fc0570d4a 0x222c357868591a6) (w 0x17fc14d88d50a52 0x188c3048241030a 0x3d426182ab0186 0xffc23f85751616)))) (q (q (q (w 0x161c2c285ef0c76 0x7c00380050006 0x1a1c12f82170042 0x15c02a81630dda) (w 0x1a3c03b86b705be 0xc42180f30d2a 0x1a4a03bc007000a 0x7c01080f515c2)) (q (w 0xc003800500aa 0x1a1c02b807701aa 0x2b8415780f30dda 0x4dc02a80f300ae) (w 0x35400f802101ea 0x1de03b86ed0d0e 0x7c0018ae30df1 0x1a1c07980550042))) (q (q (w 0x15603b80570dda 0xc5214dc1a709e1 0xabe11981e783ce 0x1a9402a80250d6d) (w 0x9603b869d00ae 0x83c35488e30d5d 0xa843048315032a 0x1400180230476)) (q (w 0x1a3c10b8021000e 0x9434680f30d2a 0x3cc073869480ab 0x1a6a02bc68f0482) (w 0x223c30a8697089a 0x65406286a90d02 0xa8415186090c62 0x1400180230476))))) (q (q (q (q (w 0x1a3410b8021000e 0x64c12080c3004a 0x199c20d868f047e 0x1400180570c1e) (w 0xd4c3424057800e 0x238c31186150d3a 0x1de0038003000a 0xf0c42089350b41)) (q (w 0x19fc00b84db09b2 0x1dc33c40178d06 0x238c31184db002e 0x5240a686af00aa) (w 0xc54103820f0416 0xa8c3048631062e 0x15e4359823b0542 0x2354327860f0cde))) (q (q (w 0x17fc30186010c0a 0x14001802300ae 0x1a5410b8021000e 0x5e012868d01e6) (w 0x1a3410b825d1415 0x181a00bc017004a 0xc00b82d7058e 0x1a543478007000a)) (q (w 0x5e012868d01e6 0x1b6422183570d0d 0x1c00280030d3a 0x960fe81b48047) (w 0x282a02ac1f30431 0x28d400b4057842e 0x3160ff859880ef 0x18aa073c0db04b5)))) (q (q (q (w 0x25f418a40f3830a 0x25ca0a4c20f1292 0xa6431880a9148e 0x5c00380050006) (w 0x1a1a0a6c185152a 0xc2268433162e 0x6d600b8007000a 0x18d20a6c14d0afd)) (q (w 0x1a2414b81b512ea 0x1c0028003029a 0x3ca0a6ca95002e 0x15e433288d512be) (w 0x2c3414a8609030a 0x1a1c00b84350d02 0x5343308a95089e 0x53600380050006))) (q (q (w 0x1a243438a670045 0x9dc13d827d0cea 0x7c00380050006 0x7e12e80170042) (w 0xc13a889b0ce9 0x1acc00b8007000a 0x1dc3434021803e 0x53400f86b30042)) (q (w 0x7c02b868c803f 0x19e430a86808043 0x1984318844f0886 0x1a34010828d0516) (w 0x1c0028003003e 0xcf44294003802e 0xb842c940058686 0xc5154007890a)))))) (q (q (q (q (q (w 0x130c2a284f2802f 0x8613285f2803f 0xe9a011c11d021d 0xef41a54057876e) (w 0x536001885680ef 0x16a0dac0031091 0xc48a405b8006 0x82e0018912840f)) (q (w 0x23da10bc00311dd 0xc50f42e18006 0xf0e00186d086af 0x284a01ac0030069) (w 0xc019441b8006 0x1be001806e8067 0x1aa018c0030061 0xc036406b8006))) (q (q (w 0x11fe00186a280db 0x2972242c0031419 0xc52745ef8006 0xc2600183088be7) (w 0x2aba30ac003153d 0xc54d462b8006 0x19fe0018ada8cc3 0x2b5a341c00315a9)) (q (w 0x8342d140038006 0x8ec04a82e0841b 0x1a162928786812b 0xcc61ca83310721) (w 0x94c12b814101bd 0x97c11f46878ae6 0x3400486308d13 0x2812318c6fd0016)))) (q (q (q (w 0x2bbc48f468d8136 0x21f4267468f87f2 0x3433946938af2 0x1a56384800b0012) (w 0x1a5e2a882f30b31 0x129434dc2f50b35 0xb4616881b48d3b 0x158a351c2c9042d)) (q (w 0x1a9610785791142 0x1aa615082a30075 0x19ce115822d0ce5 0x9612b802504a9) (w 0x1ab60c289230d89 0x1abe1c98ad10729 0x1c82359c0b90821 0x2a4c4c846b78b0e))) (q (q (w 0x3e404780e08da3 0xfe456346ed81f6 0x1a42c387210df3 0x164a421c06700ca) (w 0x382172c2e50a62 0x103c38c45318136 0x1de19680769093 0x1bf403b8a571091)) (q (w 0x2c2438082ab0a0e 0x19c032806914de 0x2a4c392825d0ade 0x166418e871105aa) (w 0x14c2bd85210a26 0x245a18ec57f0aba 0x144c2cc831d051a 0x19c03280530a42))))) (q (q (q (q (w 0x25a218ec55d0afe 0x143438489490c92 0xa8414687110e02 0xa76394855d053a) (w 0x1c62289c32d0695 0x1c54289840f088a 0x14c18e87310a02 0x2a4c392857b0ade)) (q (w 0x212628d892e863b 0x133a429c31d0e72 0xf841a085611582 0x25cc44688ec90af) (w 0x141c1c6870106a2 0x10241a688570e2a 0x2a4c39280870102 0xa7453787290992))) (q (q (w 0x26bc02985210986 0x214c398831d0e72 0x19c032857b0afe 0x254c380487580d2) (w 0x28432385070bf6 0x103c2088ac90696 0xa7453788750e32 0x26bc29084c30992)) (q (w 0x1a402988530e62 0x15ec2b7806700ca 0xc7439c857f04ba 0x436086846c853b) (w 0x1c9218ec32d0699 0xdca429c73508a2 0x15bc2074373950a 0x21f6368873490eb)))) (q (q (q (w 0x8e4349488d853a 0x1cd404280810a16 0x25dc3824239853a 0x19ac2bc827b050a) (w 0x14143808ac90c86 0x177c0b981790472 0xdf444a808f0b72 0xcb419c829d0e6a)) (q (w 0x104402988750a26 0x8e6446871d0ade 0x21426b85230ad9 0xd4419c89bf010e) (w 0x2041c983650e52 0x14c43a8513010e 0x1cc429289c28adb 0xd441b287290ada))) (q (q (w 0x223438e82390726 0x144c19c80870102 0x8e6396805310ea 0x9f40ebc1d70af1) (w 0x2bc05986fd14de 0x28411c84cb0bbe 0x1a443a832d0822 0x1cd42b7806700ca)) (q (w 0xccc1b840b3853a 0x144e22387248473 0xa7439a80b3132d 0x8ec04782e08167) (w 0x2cc5498724853b 0x15b61a086928167 0x255414189b10e39 0x121c35b45b984d6))))))) (q (q (q (q (q (q (w 0x161c4ec87208c87 0x21b235bc70d044a 0x260418a4705909a 0x22361d1846690eb) (w 0x1582450c2df10d9 0x23e21e0c3c1078a 0x21c21e2c03704fe 0x5d41604871880e)) (q (w 0x82410648d7861a 0x23be14c8580841b 0x3ec07c808f0181 0x23de041808100a2) (w 0x276c05e80930ae9 0x1bf421e871d07ee 0x231428385810556 0x2a4c39280b300a2))) (q (q (w 0x13f40db81ca91f3 0x26742c0818f0397 0x4c194842b131e 0x2a141fb89db0696) (w 0x214040806700a6 0x14c21c871c80a7 0x2a4c39288f90e2a 0x2a4c224872480a7)) (q (w 0x244e02988f98e32 0x1c54394852910ad 0x23dc45588c509fa 0x1c6448986fd0556) (w 0x14e549872500a6 0x1cd4289ca930a25 0x22ac42187189157 0x9ac2bc866511aa)))) (q (q (q (w 0x14e38480530e6a 0x14e02988490e61 0xdc2421c4030ae9 0x10142ef48ab865e) (w 0x269439848f7880e 0xb1c38649138a52 0x2c6c53749158b12 0x19c0328069122a)) (q (w 0x1c24029870104ce 0x254e52087309247 0x29ba491c9230e69 0x19c03280691612) (w 0x14c380826705be 0x24544b887310e12 0x244c39485231246 0x99c16f83149227))) (q (q (w 0x14c380820f0e12 0x1c544b6871c922b 0x15942c983e108fa 0x1844305865d0cee) (w 0x2a4c392820f122a 0x14c380870905be 0x14dc497460b9226 0x182c398453792e2)) (q (w 0x181456e460b8a6e 0x65426c89158ca6 0x2524398492384ce 0x15e4335865d1092) (w 0x248c394860b0e6a 0x14c38082671226 0x8944ec40538e12 0x11f438687210e3a))))) (q (q (q (q (w 0x182e2c985890b0e 0x2cc033806500d2 0x1c32424ca930e4a 0x2a4c112821d0d7a) (w 0x24be54986bc9227 0x26241fd86c910dd 0x83c0d78a890bbe 0xa34398809b04a6)) (q (w 0x16cc11e85371176 0x24bc42489130cfa 0xc2c54987250372 0x19c2c8830f056a) (w 0x15e204dc05300ca 0x9cc4a945df8502 0x1c341638a6f0a6e 0x19403485750136))) (q (q (w 0x19f42d980b300ce 0x177c39a85911226 0x6e4424867b0cce 0x10ec2dc409b80a6) (w 0x14de54987250af2 0x14dc33186770c15 0x1c044a287350b73 0x19c03280690136)) (q (w 0x14c54987250166 0x19403485b88137 0x2a4c39280b300ce 0x162435b45b980a6) (w 0x2cc033806500d2 0x1ade10e8ab88c17 0x14a424c0b31195 0x2a4c4a848bb8c16)))) (q (q (q (w 0x614544898a9227 0xce438084d3041e 0x1cc44d3838d0a0e 0x2044898719136a) (w 0x2a4c38e8725010e 0x23d426b83510e2a 0x19f4320864d0b66 0x1c7423e85930cf6)) (q (w 0x1ca42dc87351176 0x26e54987250136 0x6bc2dcc19102fd 0x21a428d855b128a) (w 0x77c16082c708ca 0x1614390872d11ee 0x19c03280690b0e 0x119611285910166))) (q (q (w 0x15d22adc60b0e39 0xb5411280b308ca 0x26c16c870d00a6 0x1cd4368855a8137) (w 0x1c7204dc0530136 0x197a232c87d1176 0xa643648729136a 0x10c438a86fd0e32)) (q (w 0x156c20c8439087a 0x26c2328a930e4a 0xb144b7405380a6 0x372029c0530e22) (w 0x2f204dc89b1462 0x22cc12144658022 0x2a4c22a87248ab7 0x179629d85e48c17)))))) (q (q (q (q (q (w 0x25b432fc43d0e39 0x2a4c392860b0e6a 0x182e54987251306 0x165a0b4c16909a1) (w 0xd1c20746c9894e 0x1c52396c3fb0da3 0x1c041f082a112ea 0x184432e89490ac2)) (q (w 0xb5c2cc83170a46 0x1c3446f8709122e 0x23cc0338065058e 0x1c940a880530e72) (w 0xa842bf46119526 0xce41b9838c90d3 0x21c0408069099e 0x110438e40878e5a))) (q (q (w 0x133c19c840f07ee 0x23e430580870e2a 0x182e175859886e7 0x29bc4e789fd0e01) (w 0x19c0328069059a 0x276c32f487d91e6 0x8d405080a90e32 0x191c2fd8a930e4a)) (q (w 0x1940348a6f06e6 0x115439a88f300ce 0x15f232fca930e4a 0x1c342b482d7129e) (w 0x197c30882c70e62 0x54418b82d50b32 0x1cd4479887d0e22 0x16cc549872508aa)))) (q (q (q (w 0x14c39c83730c8e 0x29bc1ac823486e7 0x191c49b80a10bf6 0x21c39685750822) (w 0x1c6438e871507ee 0x1354223843b08a2 0x2cc033806500d2 0x14c39c8a930e4a)) (q (w 0x224c27b89aa810f 0x21c39480530e72 0x214a043ca930e4a 0x16cc43a46119526) (w 0x83c335866f0cba 0x14c39c82810a6e 0x19a405c87188a6f 0x2a4c3928083088e))) (q (q (w 0x2e4334465f853e 0x197c380470d853e 0x1bf416687110a6e 0x21e043873106e6) (w 0x1bf4041808101f5 0x75c537453786e6 0x284034806700ca 0x1ca60d082528cbf)) (q (w 0x29bc1ac865f0a6d 0x1a40338065010e 0x8d229bc0530e72 0x19453783590142) (w 0x14c39c806900ce 0xff41fb80e08cbf 0x144c38c80f50822 0x15e433288d90cbe))))) (q (q (q (q (w 0x20c0408537052a 0x29bc1ac83730dfa 0x1a40338065010e 0xb4a1acc0530e72) (w 0x1c741fb884912ba 0x144010843b0e12 0x2a4c39283730dfa 0x29bc1ac8701030a)) (q (w 0x1a40338065010e 0x1c943088715132e 0x227a043c7351526 0x28742b3435987fe) (w 0x14de470838c8a27 0xa4c10e822505a5 0x21c029873900a2 0xaac0e581d48527))) (q (q (w 0x1bf4042808100ce 0x1c02042c08706e6 0x8ac0c78085139e 0x144187825f05a6) (w 0x19453782930e12 0x1c42028c06900ce 0xdcc37e80511462 0x240437e4051810e)) (q (w 0x144042c08706e6 0xdcc58a86fc80a3 0x15fc04341cb810e 0x183c32d81488527) (w 0x97415485ad0e22 0x72c38081850526 0x14c39c83730dfa 0x1cc40428a6f010e)))) (q (q (q (w 0x19e034806700ca 0x15ec1fc85690d91 0x2a4c0328069129a 0xfc402880b30aea) (w 0x21c029873900ce 0x28d429880f480d3 0x20c040806500d2 0x2cc2ba83730dfa)) (q (w 0x1ce403383f100a2 0x1bf4480808700a6 0x6ca028c08706e6 0xb7c344405382ee) (w 0x2e414f823a80cb 0xa74007802480cf 0x25aa034c21d05c2 0x2f201bc037116a))) (q (q (w 0xa2c12b4081801e 0x94a041c21d01ae 0x15d2042c22505f6 0x97c119408787ee) (w 0x2f600585f28167 0xf0a0a4c05111c9 0x144004800d0016 0x19d20e5c90f0367)) (q (w 0x1440058009001a 0x2400686228527 0x2aca14ec0510016 0x25c55a43738986) (w 0x14c61e788aa87e3 0x28522f9c28f15d5 0x15bc1ab4611898e 0x197e35386c086af)))))))) (q (q (q (q (q (q (q (w 0x2c6a33ac5710dc9 0x112453946a784f6 0x1600d80048d83 0x155200dc2731611) (w 0x1b822a9c55300ea 0x9a445045558452 0x1b0620486c08d93 0x2f2370c4490e9d)) (q (w 0x36c21440bd80a2 0x1bf60ff80bc8dcb 0x2162380c03903a5 0xee41a647098282) (w 0x21b2388c3910726 0x8042ab471590c6 0x1c762a685988e33 0x128c392c54b0b2d))) (q (q (w 0x1cc6180871c8e5b 0x59408f803901ed 0x694129416582c6 0x1ce606a84288e6b) (w 0xece1e383b307e9 0x1a163c486850f09 0x2ca370c6e11019 0x243154849830a)) (q (w 0x1c242cb462b80a2 0x43a429c0510b36 0x5041824863812e 0x97c139875a90fb) (w 0x227e0c2875c9127 0x271a450c25f1275 0xe8c1b748ab8682 0x22d61f984b69167)))) (q (q (q (w 0x1e1a45dc3db0ac1 0xbcc53748e18b0a 0xe41c648e585ea 0x23e60ae84be91ef) (w 0x9262db82490b85 0x6260ca81970311 0x15820cbc58d0f0d 0x163c3bb45b787ba)) (q (w 0x244e2c58786921f 0x1c0248bc16501f1 0xd84213492f8a0a 0x25162c3878c926f) (w 0x1e324a6c11f02bd 0x4ec431494f8b0a 0x25462a8859e90c7 0x225a4a9c0d904b5))) (q (q (w 0x40c234489789fe 0x40e028839b00b6 0x25561e7832f0749 0xb4200bc051002d) (w 0x9ac43c42d180a2 0x34303495d85ae 0x181e028800b0012 0x10b24afc4490e81)) (q (w 0x161c414496986a2 0xb7c2c9496d9012 0x164c4b284d892df 0x6144e484d292cb) (w 0x23c06e497184c2 0x25de1ff846692eb 0x1c24276497d87a6 0x1c26028825709de))))) (q (q (q (q (w 0x2606028800d14d5 0xae402d839b08d5 0x6d24c1c0510592 0x13ec1c541b580a2) (w 0x10b420180dc930f 0x165c17f8859084e 0x2626028849103de 0x4dc216837f097d)) (q (w 0x165c100830510fa 0x9024c5c49103de 0x1f2a4c7c98510e6 0x96a4c8c82705be) (w 0x29a24cbc5990dfa 0x28fa4cec051001a 0x47408849a5852a 0x7ec4d5c2c1134f))) (q (q (w 0x167c21383d70c56 0x22bc24880d901b6 0xc24d7c3f7044a 0xfec1fe823b0316) (w 0xa544ac49b18ae6 0x2c01a84f092b3 0x14405e8009001a 0x26fe1b184f0936b)) (q (w 0x5324e4c4f70a7a 0x14402d414d80a2 0x2166028885880b7 0xea01ec0510079) (w 0x1440a9403b80a2 0x81e028820682a7 0x246a105c0510415 0x14410b491b80a2)))) (q (q (q (w 0x26f602889bc842f 0x324e9c0511445 0x144004400d80a2 0x2e028800a8013) (w 0x121223fc05108fd 0x1442f7448580a2 0x171602885c48bdf 0x1852184c0510611)) (q (w 0x144330461580a2 0x19fe028867e8cc3 0xa341c0510d05 0x144351400380a2) (w 0x14602886a88d47 0x1f02354c94f0f0d 0x1f024a7c26b0586 0x68416187650502))) (q (q (w 0x26c414087648587 0x1a1c17380b90f82 0x15cc161825704a6 0xfdc1fe83fb0d02) (w 0xb9c12942c384ba 0x9dc3b287c10342 0x15cc161877f04f6 0xfdc1fe83fb0d02)) (q (w 0x253c3bf42c384ba 0xfdc161879704ca 0x1fe24a7c5790587 0x1fcc0ef89b18b16) (w 0xff41fd868107f2 0x169c11f4a0587ee 0x15cc161856f0b56 0x1a0417d879705aa)))))) (q (q (q (q (q (w 0x21341fb83fd07f6 0xb0e502894f0cc6 0xb041648a190b35 0x15cc1fc83fd0586) (w 0x161c3ff42c3940a 0xfdc1fc87f30586 0x169e164805a8587 0x1eb24a7c5510b31)) (q (w 0xfe43f982c30b1e 0xbcc00542c387ee 0x165c2cc8145092a 0x76e0ed800a940b) (w 0x2a2228fc51f0cfd 0xc044a84a0b841e 0x1a1c0d08032941b 0x16342c587ae9427))) (q (q (w 0x130455f84b6942b 0xa0c13887909433 0x1d0c135873e84e3 0xa5c2c0427184e2) (w 0x23741194a1f8a0e 0x2dc02d4a23862a 0xb2e165805a9457 0x28fc43b89050291)) (q (w 0x291e10e808301ae 0x22fa527c1a904ad 0x5c40e748bf8522 0x1234081417182ee) (w 0x274c200842e8207 0x295e32e856693a7 0x29762a785510c55 0x13c2533c30104a5)))) (q (q (q (w 0x6341704a6989fe 0x131c262803094d7 0x874144873494e7 0x86610c81d28e6b) (w 0x34004800b0d01 0x2a06090815e8d03 0x131c005854f13fd 0xa244eb4a89835e)) (q (w 0x100c0354a93843a 0x224427489d3085e 0x129406d830300e2 0x15242a3862a89d3) (w 0xbb4315825693a7 0xbbc0a4821d050e 0x514100800a850f 0x3432a4a9587b2))) (q (q (w 0xdac2794a9b8012 0x39e18180e6953f 0x2aa6227844b0e89 0x29745398a9f0061) (w 0x2abe073825b12a6 0xd2559c0db14b9 0x153c4df4ab586d6 0x2ae624a8596937f)) (q (w 0x20e627f835f1071 0x166255fc1a504b1 0xa4412c4ad18a86 0x21642164ad581ae) (w 0x240d8895295af 0x10943084adb8452 0x2abe0d8825b155e 0x15c41138ab509e5))))) (q (q (q (q (w 0x128c56d81b1155e 0x2b0c4b94aaf894a 0x2b6e490838e9587 0x2902534c36514d1) (w 0x3543154a418502 0x109c214836d15c7 0x2ba616186b295cf 0x11b2575c5710475)) (q (w 0x1a3e1fc868f138a 0x84e10982ed0641 0x2a6a576c3b90981 0x124c2478a9b8016) (w 0x2236202888c95df 0x2bc60c28273037d 0x1fd43f184490e91 0x10c421b874c95e7))) (q (q (w 0x1d1c21e87e695eb 0x1fc2579caf315ea 0x29b44144af593ea 0x10c43f84a6d902a) (w 0x15d257bc7ff102a 0x161440b4afb8456 0x25960ca896495ff 0x11aa580c5851041)) (q (w 0xdf42134b03893e 0x20445418752960b 0x1e2a583c7cb0f12 0x47c0604b0b9506) (w 0x15d208fc0f701f2 0x204a0bbc4f302ee 0x20c43ef87fd0872 0x2c4e08d810e961b)))) (q (q (q (w 0x2c5e18183010015 0x2c6e0a2813d08d5 0x1a4a58ec585103d 0x2c7e3e787a504d6) (w 0x1d52590c2710af1 0xbfc0054b23886e 0x7640bf4b2585fa 0x1f6c22587ea964f)) (q (w 0x1f8422288149653 0x101c0364b2b8fe2 0x2445894b2d880a 0x1eec2c688228123) (w 0x16242c287b49627 0x101c0374b139626 0x112c3e94b2f880a 0x20b441b4b31886a))) (q (q (w 0x1e8c12f87cc906f 0x11143fa4837906e 0x2cd600480149667 0x18ac06c83670069) (w 0x106a59bc4291342 0x2ce624c800d0012 0x1e3259dc9c71039 0x1dda59ec7a504ca)) (q (w 0x87411d489f913e 0x2714195806e967f 0x2d0603a83048657 0x1d1a5a1c5850f91) (w 0x2d163f187d10882 0x1fc43f084330ffd 0x1ee42c48828968f 0x2d2e2ac81b29693))))))) (q (q (q (q (q (q (w 0x4325a6c4350cf1 0x241e8810d880e 0x21c41958466969f 0x2d460eb878c8657) (w 0x15e259cc3ff1671 0xa2c59f4b5384d6 0x113c21a874896ab 0x2d66100859696af)) (q (w 0x1eac5adc5890fe1 0x205452487f096bb 0x2d7e35e87ba9493 0x15d4504822300d5) (w 0x29c61378a7096c3 0x106a5b1c49b13f1 0x2d962ba822d0456 0x14ce40c8533103d))) (q (q (w 0x14cc2948527102d 0x43e004810e8a67 0x12da5b3c89f09a5 0x11443d84b69870a) (w 0x20dc3ba4b6b8f52 0x11243f7482d905a 0x106a5b6c8130eaa 0x10ac2aa862b14ee)) (q (w 0x1ee253bc499093a 0x10fc3a24b6f8b12 0x4fc04847498e92 0xb8e1718794827f) (w 0x2dc6233813f08d9 0x15d406c84cb0061 0x6542094b738856 0x2dde491869496eb)))) (q (q (q (w 0x2de63d382df0f1d 0x1eca5bdcb711495 0x16243db4b7d8b12 0x2e065be852916ff) (w 0x2e0e132827d0e7d 0x1e7a5c2c58d1041 0xb5c3df4b878b0a 0x2e2e24d882a9713)) (q (w 0x1fba5c6c08f0061 0xf0a591c7fd1646 0x1ee21e1c1b30c22 0x2e243ca4b85970a) (w 0x15cc50b8b2c9713 0x15cc0d5825a965b 0x1f8c2218746971f 0x1efa591cb2316ae))) (q (q (w 0x28f63a38763147a 0xca5abc58d101d 0x15cc12d80bd171e 0xe842448466971f) (w 0x26b608e89ac9723 0x1f3a52dca5b0f95 0x12f25c9c78d04ee 0x2e56246846b0266)) (q (w 0x1e9a5cbc13b08d5 0x50c5cb4b9985be 0x1ecc16c87c6972f 0x298653087ba9737) (w 0x11a25cec0970061 0x110c3e9486390c6 0x96a3a4c749154a 0x119a074c25301d2))))) (q (q (q (q (w 0x18aa552c3ff090e 0x6544564b9f81a6 0x2e861b8842c915b 0x21bc3e98b330fc5) (w 0x1eac21887ac90df 0x11043a04b338f62 0x5cc3664ba38f5a 0x8741468b3f0aea)) (q (w 0x2cfe1fc8b7a82e7 0x2714048c0730121 0x2dc61fc8b710d1e 0x1dcc3e786b90f49) (w 0x2dee3dd881d104e 0x248a5d2c1b104a5 0x2e5c06f4ba78a52 0x67c593800a972f))) (q (q (w 0x77c1604b278016 0x15cc2b78b269753 0x26464c887a0964f 0x1b4037806b1695) (w 0x19525d5c22b1697 0xf642794bad8b0a 0x8b42ba4baf87aa 0x2ece08582c09763)) (q (w 0x2ed63cf82df0f91 0x3a242fc85f00b5 0x8ac5d44bb782f2 0x9ac137875e9753) (w 0x112c3eb4835906a 0x6143b14bb9888e 0x7ec2794bbb8efa 0x149c42b41f783ee)))) (q (q (q (w 0x2ee44f987d0977b 0x2ee621b874493e7 0x2efe3fc87eb0866 0x2e5a5e0c50710dd) (w 0x22b43de4b978532 0x1ea43b087d90f26 0x1f6621c87e08ec3 0x1d8c3df8ac30ef9)) (q (w 0xd4018842c9787 0x1f6c228880e978b 0x1d8c0ca8794978f 0x1f9c1f087d09793) (w 0x2f365078a609797 0xda5e7c1350975 0x3201bc261032a 0x8943394bd1873a))) (q (q (w 0x1a0421f86348ce7 0x2f4e005800d0012 0x2a4cec0091339 0x8ac16082030216) (w 0x65448a893e97ab 0xbe417b800a922b 0xafc1ce846e927f 0x2f5e24f887e873b)) (q (w 0x1aca5a7cb4f10e1 0x2ec20a4bd987f2 0x33c018441587f2 0x1cc2468334819f) (w 0x1efc21a87c097b7 0x2f7e2c487aa97bb 0x2f863d4844b0f55 0x1f425f1c447101d)))))) (q (q (q (q (q (w 0x2aa6554874708ae 0x2f96099811902bd 0x16143c386a70ed9 0x2fa61fc840e97cf) (w 0x2fae016802b09b5 0x1ec255ec5891579 0xefc26b4bed8d7a 0x2606004898097df)) (q (w 0x2fc603d807d0631 0x93a5f9c4550df5 0x8ac23f424f8a6a 0x48425e447f8996) (w 0x1ca611387288a6b 0x2fd628d86a31625 0x2aea5fbc4cd1761 0x1a3c3194abb801a))) (q (q (w 0x146c10b89bd023a 0x119c4a1846a937b 0x134c45480b29287 0x15ac29a821697f3) (w 0x15ae1688b128a6b 0x20a25fdc4551029 0x112c3f04bfd888e 0x300622a875697ff)) (q (w 0xdfe25b837f13f1 0x9020efc1df02fd 0x101c5094c0384ca 0xffc2f64a13880a) (w 0x301621a87f08bdb 0x1d4a603c2c71625 0xe32604c7ed089e 0x5643344c0b87ea)))) (q (q (q (w 0x301a05ac29f016a 0xb445804c0d85a2 0x14a44cc8536981f 0x1974327856107b6) (w 0x14a4332866b11aa 0x1df421a877e8a6f 0x30444c98bdc9823 0x304e05b8a4a9823)) (q (w 0x2dfa60ac2df1805 0x30665fa8c17829a 0x1e9c3bb8c150f1d 0x15e4331884d0b12) (w 0x306e01c8536982b 0x15e460889591059 0x142c01c8c0d1836 0x292c5be8bf50a12))) (q (q (w 0x6d40a681210246 0x5345b7482d9832 0x1f12416c82d1823 0x264a60cc7bf088e) (w 0xe44708b430a6e 0x1424606882d163a 0x20b457f8bf50a16 0x18aa416c82d1602)) (q (w 0x122424686ed0426 0x57448884bb1522 0x1fb2109c2a50072 0x5c4164a91888e) (w 0x30762c2880e9837 0x2a1460fc3490a41 0x84c60e844713ea 0x20ac60f8be8983b))))) (q (q (q (q (w 0x20b460d8c1d0426 0x20b65fa850b0a12 0x20b64168c1b1601 0x1f9a60dc44f0fd9) (w 0x1d3260ec455089e 0x307e60e8747088e 0x15e2547c3bf151d 0xe1c3bc85370506)) (q (w 0x113c3be8be9002e 0x306a1c3c7890e7a 0x199446a899917d2 0x14de3a9827d0af2) (w 0x23b40c383ad151d 0x13442678a990ac2 0x235432e864f11e2 0x2a3e29486650cd6))) (q (q (w 0x264c13e80170e85 0x12bc29b8a8f0af2 0x6d4089838706ea 0x2fd42848c0d105a) (w 0x1d4c22a88108a6f 0x306e29b8bf5105a 0x187c00e84310689 0xf7402783250c2e)) (q (w 0x15841ef88ed030e 0x23c426884cf1532 0x2a3c46a865d0c9e 0x7629486650cd6) (w 0x29dc215824d16e5 0x2a141a3837d160a 0x9745c183ff183e 0x306c00e85790dba)))) (q (q (q (w 0x6d408983870a6e 0x14241ba8c0d105a 0x29d4347401d97ea 0x2fa41628b70809f) (w 0xb7443c437d9496 0x66c1a2821104d6 0x174c30c85c30bb6 0xf8c19286250c52)) (q (w 0x23ac0c181eb077e 0x158c2b08beb11da 0x11c02584d1099e 0x193c42680490082) (w 0x198c54788d50cba 0xdfa023c6650cd6 0xdf45914049890e 0x264c13e87430092))) (q (q (w 0x12bc58e80470af2 0x7429988e10372 0x3034416850b06ea 0x2fa2023cbf50a12) (w 0x307c1fc8411009e 0x3034416801d008e 0x2df457d8622803b 0x2fa456480b1068e)) (q (w 0x113c3f483f91496 0x9f42bc866511aa 0x20b40da87850e9e 0x745fa8509181a) (w 0x133a00ec01d15fe 0x3042023c4d1000a 0x7600e8b01003a 0x75a025c2c50909)))))))))) (q (q (w 0x2fa43f88047014e 0x264c33288d51332 0x44c168878d1726 0x20a437b8737036a) (w 0xd12027c01d0f9e 0x18642e1819b0196 0xefc1f186250ba6 0x158c4c28209064a)) (q (w 0xeb432e864f109a 0x2b3433586630306 0x264c2d586930826 0x1494603878d1726) (w 0x6e43e7804f1046 0x1cdc28483750a16 0x2fd441388290dee 0x13e257801d103a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696116740),(1,14698586309),(2,210470662604424519479910858758),(3,14093884489945752018975),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,1925313),(12,14647093112288856678418),(13,508942496181952553),(14,9372063010260581572735),(15,1148547113099509926),(16,66524144902180),(17,102265185853586),(18,69520023853916902279889046),(23,106663500726409),(24,106663500767378),(25,106663836401810),(26,109414427410578),(27,255041340459927509380091904025),(29,11275534473),(30,13423018121),(31,13423149193),(35,107597534130900701794140166),(36,1049462422934053065),(37,14698586305),(39,76775940180054684647252160),(40,136901614280841),(41,819753550150434983),(42,131954281799857),(43,128656686538946),(45,1671324),(49,14942214005766452543494),(50,11437553318590417379366),(51,7859128224800700661913),(52,569516497928940579173858312344),(53,106663500832914),(54,106664373272722),(55,113812473921682),(59,15235350725),(64,810737553594581141),(65,968374537346662553),(66,1148520721666203814),(67,124259244089522),(72,113811936993429),(74,64080853794336300875415704),(77,1121502420691771538),(78,128658296758419),(79,2089281327771555914135819929124868),(86,10625756950164884652056),(89,1387144423049437220),(90,8301940156211544694937),(94,113261375971486),(95,954848893111279762),(96,954862087519248530),(98,140200484659367),(101,11437373174605322559519),(102,10256777031044749778965),(103,873798943896707223),(110,819742003801809042),(111,963857191877664914),(112,963870386419851410),(115,9408807852129016660127),(116,7010587004609114611861),(117,9372022455321329320094),(121,1878031834496180244),(129,8670983144970265387167),(130,15033917536),(134,120410080764051),(135,7600896323567142273179),(139,15827720764002645786644),(143,64079857652126527008161928),(152,129660762420795607546544150),(159,122608030015637),(164,113262516822174),(166,1925307),(169,1148549312122773662),(175,864779649745649816),(176,1008928922883293336),(177,1008911880453079196),(178,554657893206664477826278998166),(179,140203907309743),(180,23891075107),(181,1342130966160039973),(183,12080996517),(184,8560095491302897246344),(185,9187424405246566531220),(187,8781690634858577576099),(196,88255385108873683681992741),(198,11275640994),(199,12080947362),(200,12080971941),(203,128654940528692),(205,10846928735012546469922),(206,10847144907794660253730),(217,8781690634858308944030),(218,1925276),(219,1035927981531652258),(224,89464679908407982143356936),(225,1333096278779002897),(229,71939646596776409353797790),(235,66524212011028),(237,1058459173606678686),(239,71032730672951778725888163),(242,132506252320928),(243,11806208975238511042597),(246,1396176911138742319),(247,140202833797310),(251,1040455772025512107),(259,1974465),(261,1671361),(262,18776927656597554358921924727409786884),(265,8302021232001564352665),(267,1974428),(268,594281343638898662748470952072),(269,131954281685160),(284,1035952722691031239),(291,14093884491595690663998),(292,275398610353660974924749673378920619291766609829478404),(295,1612358492499927119),(312,864791194214801465),(323,927847638929694901),(329,927847088032825408),(333,8781695141206178521257),(334,1035941175671111782),(343,96725429056287803458363437),(353,117112149319766),(357,13691789493),(360,1925301),(368,64079857656643871470452882),(369,7822239212209657339963),(370,14093884491595489140783),(387,1144019871287689398),(388,14899962066),(398,124808798503109),(405,70730351788228314098262178),(408,70126184003808730751205512),(410,8634076146023695745178),(418,12027664488512367419458),(421,112163609419970),(422,116561924366530),(423,116561924391109),(427,1022435323785953426),(428,1148538315932745878),(439,963883583378350274),(440,1035941177416278210),(441,127008827916394),(443,1541621601013594069809542570573828),(462,549711573879897606298606723251),(463,71032730776550515221758147),(472,15495679397067374542916),(473,131956429430987),(474,13624737989),(480,202317723590735),(481,589329282504779927391449628818),(482,89464679944441726964629529),(495,1657386792662081613),(497,12396644407632502292552),(502,8634022090179890462804),(504,100065961246871),(505,1080978823360118984),(506,1080987069898670284),(521,544996034964029478),(522,986405429537317021),(525,968389381626019986),(562,878300893853974677),(575,1071985916682657955),(614,128658297348243),(628,77077839584549566758051999),(649,61146779958566219220830809352254308356),(655,1974453),(664,126457461932231),(665,1080992568865448047),(666,132506789355742),(668,140202833617055),(681,1144046262788374758),(682,968378385838825619),(685,16926990801121394355781640),(693,17047175349),(694,66526158331960),(705,136905372541112),(720,14499483139698522718212),(721,1582216129875072045039775274549252),(722,14499438098204019703812),(723,1671355),(724,14794631044877875544068),(725,8120631332),(726,3448868),(727,19932323896),(728,3514709),(729,3547457),(730,544992184458739750),(731,1657386792662081615),(732,68310950437827287245439139),(733,14610163604140780027908),(734,3514711),(735,14942204997467551956996),(736,3383643),(737,14351918195407746891782),(738,14698586298),(739,14610172612439680614406),(740,3416379),(741,120410617757855),(742,3252503),(746,3219749),(748,3350823),(751,206716306726953),(754,9408924972110828871846),(755,3547433),(758,123709756727494),(759,571994494771393794046346641558),(761,869295345141883030),(762,3449141),(765,3547445),(766,20871847992),(768,3449143),(770,3547447),(771,927843789497942074),(772,873790697559441448),(773,140203706032315),(776,1071983718196175011),(777,1044962120432017571),(778,9187559536327279452312),(781,14462634706242028232770),(782,3252551),(784,3481929),(789,113261375897751),(790,3383639),(791,188573156950054),(792,927837191354384408),(793,120410819035284),(794,900826588974825544),(796,3514721),(797,1053948976305422442),(799,8781690634857772146851),(800,3449189),(801,68010305569566946797797503),(804,3023207),(806,3449191),(807,3481959),(810,1144020968852832382),(814,3481969),(815,569483248557709473859642834972),(816,8302039254095380144290),(819,3449209),(820,7416419872882147139732),(824,1008912980031717472),(825,106665178718262),(826,71939757218683061540380835),(827,3383679),(828,954869784503271508),(831,1671349),(832,963883581633183830),(833,1614011),(834,8855491124149307170868),(835,64685316704144714168991890),(836,11437274093764252966950),(837,169336870731781),(838,1004420378809008279),(841,8120729656),(842,927841590474686518),(843,140203236270255),(845,140202632290463),(846,140202162528415),(848,1400655222401335344),(849,1974459),(850,4464621033073106419753),(851,8120606761),(852,139653681676340),(854,4362510377),(855,70126184003807081819349128),(857,117112082702489),(859,1121500773102297254),(860,4169428067158065602601),(862,1144037462735388731),(864,74961665957371556792115285),(866,169329153187881),(868,11437553330685716389913),(870,6789217068525479542932),(872,117112082866371),(874,136354475983000),(876,8265105222005637136505),(880,1035951069798907989),(882,999917328870596767),(884,8043600154838470156311),(886,64684320570944889677881480),(888,819747501359243321),(890,1071984270166769859),(892,23892549845),(894,131405465313438),(896,70125113957525223174881433),(898,15237402452140289875993),(900,574474002033287802400930152614),(902,7859218298442515480729),(904,8560244123836442230920),(906,26296424225115143793745940),(908,8855513644349823500479),(910,140203504681135),(912,981897980142665818),(914,140203504943311),(916,855785096552456355),(918,140203504885967),(920,140203504623791),(922,855784546662473897),(924,999917328870400153),(932,1117010368755073145),(944,767592344971126034494074978376),(1004,1144024264971395159),(1045,136354475983060),(1047,864791196093849657),(1048,123159665246329),(1049,6715371514092491055158),(1050,864791195288543289),(1051,9150449851756030926901),(1052,8523301092793580413097),(1053,968389381894627481),(1054,8560329705973257412771),(1055,15033172059),(1056,14462598659850004201478),(1057,124259243802771),(1058,7859249836836194402440),(1059,1040453574143393993),(1060,1387144423049437225),(1061,7010605019008228155546),(1062,3383607),(1063,1697891148137685030),(1064,136354476024019),(1065,140202632339607),(1066,1724175665335251888982071854546948),(1067,508967237542649929),(1068,131404995747998),(1069,508967237945262150),(1070,16711753897),(1071,9150593984537703260316),(1072,129208120131762),(1073,8191340772506639499415),(1074,1121523314097201315),(1075,9150593988936488075462),(1076,16711590057),(1077,11437445230550160171049),(1078,11437373172956122243097),(1079,123159665344712),(1080,122060489056403),(1081,2941239),(1082,111232982469233089934983216),(1083,869295345343127705),(1085,14295908421),(1086,7084410014100092207255),(1087,140203907596495),(1088,127007687327907),(1089,11437274092115052650534),(1090,13245014472893621649444),(1091,34156213151715989725290537),(1092,122060220833942),(1093,195718774595620),(1094,129207516225731),(1095,9187518998432269516950),(1096,1040435979809480854),(1097,819747495520706613),(1098,118211795796118),(1099,8523413693780588830886),(1100,1040449725718405270),(1101,16711688375),(1102,3088681),(1103,837768498012176421),(1104,11437274092114985525270),(1105,1697919189308276784),(1106,3088743),(1107,3137913),(1108,2924853),(1109,495452589698752585),(1110,11437445232199628939305),(1111,1148541614467752086),(1112,170978420629545),(1113,71032472540147332377280711),(1114,8855450587356359917768),(1115,140203907670206),(1116,3481897),(1117,202324166189166),(1118,207265324654630),(1119,869297544701878422),(1120,8892199942722040438944),(1121,1058466323049767066),(1122,136902688022697),(1123,3088705),(1124,1035941177416278213),(1125,124258908332215),(1126,2629943),(1127,117112082899145),(1128,1040453574143320214),(1129,16712081609),(1130,3416421),(1131,42206883551859567470766568871793246362),(1132,3416373),(1133,16711688373),(1134,2629941),(1135,16711606453),(1137,16712081639),(1138,9408767325230800994356),(1139,140203236507855),(1140,140203236450511),(1141,1612358493171146790),(1142,1612358493171146822),(1143,136904768413849),(1144,2916357),(1145,2039865),(1146,1612349146651091017),(1147,7674750867053080813721),(1148,1013431975909269657),(1149,2924855),(1150,140203907703006),(1151,136904768397465),(1152,16711590041),(1153,16712007737),(1154,1013428127551529110),(1155,8523224525002509672598),(1156,1071983720075411495),(1157,8191322747112879743129),(1158,6789226075724801400982),(1159,102266661724212),(1160,8301904120816382165128),(1161,128654940790836),(1162,38387342839902749646577705),(1163,4543757461148995402351227949990024),(1164,8892375605649106927791),(1165,140202632339649),(1166,70126220762173494508462216),(1167,122060489269402),(1168,14228742341),(1169,4685968447310448222249),(1170,1387155418836803609),(1171,136902687924377),(1172,23891451977),(1173,1603328201487458345),(1174,8781690634857973596329),(1175,72845197051658138817970329),(1176,1387175210046103588),(1177,96717644530285399425548319),(1178,23891451981),(1179,999917328870793417),(1180,1612345296145539113),(1181,11437274092115052650518),(1182,93694961046369001632358425),(1183,927846539149631651),(1184,1657386791789469744),(1185,8191340768108593004700),(1186,139650057068596),(1187,196828622020711),(1188,1657386792661819433),(1189,9371950397727291424942),(1190,864779649745617045),(1191,140203236245679),(1192,1148544913472209071),(1193,7932955736241568268435),(1194,119860459299015),(1195,1612349146650828835),(1196,7932924203346387214472),(1197,8302003213204337139848),(1198,3456780219553411529659257967419328784758784004),(1199,837753100084879418),(1200,13135468935899433574436),(1201,382846104259436585),(1202,38387453520383135225143337),(1203,1612349146650828841),(1204,122060220317767),(1205,11363577186163292930073),(1206,139654621511800),(1207,14093884489946221781047),(1208,37387086766121),(1209,23891189801),(1210,819742003801809045),(1211,122060489285834),(1212,968391031162069145),(1213,17114316911),(1214,1076482371430834383),(1215,112712828272820),(1216,927837192025522216),(1217,1058467972921155771),(1219,9187518994583979081924),(1220,9408852905718080520344),(1221,631419848266539709950967890102),(1222,8301940162808614428822),(1223,279806791444515198704328040470),(1224,9372026958920352137279),(1225,206716306726965),(1226,1396198901773959223),(1227,77076621914775524683792534),(1228,2916549),(1229,1040453574143418569),(1230,1117005968963780728),(1231,93699942342891860847427639),(1232,122060220833990),(1233,16108044445),(1234,7932955736241568293017),(1235,119857371898002),(1236,140203907670238),(1237,65893467774016297914056850),(1238,102266595164315),(1239,631417430156646070257620312247),(1240,128657222492246),(1241,1657386790648553513),(1242,8781695141206715383966),(1243,9408681751339450286230),(1244,136354475966551),(1245,13208377722364716834889),(1246,16175030485),(1247,9408884439712907468966),(1248,136904701313193),(1249,60480052314180),(1250,128656686538949),(1251,495452589698654276),(1252,1085494517682479270),(1253,136355146301531),(1254,8191322758108935610527),(1255,3758530601),(1256,128657222451259),(1257,1076489519061254295),(1258,140202162446495),(1259,8523251547150365376681),(1260,124259512541362),(1261,14430150804),(1262,128657491050555),(1263,16712081577),(1264,9408924972659376513193),(1265,119860995194939),(1266,119860996030548),(1267,1148548761561784510),(1268,999917328870662303),(1269,128657088274516),(1270,128657491918932),(1271,999917328870744259),(1272,1013431975708008608),(1273,123159531028601),(1274,128657088569428),(1275,11437373172956055117849),(1276,122060489285830),(1277,1071985919434211494),(1278,16711688361),(1279,8781690634858913194150),(1280,11806353092076257058841),(1281,136354475868312),(1282,1148548761964257443),(1283,129206912049330),(1284,129206710608035),(1285,96718234970215894479085593),(1286,1148544913472151727),(1287,864791192536604731),(1288,1035950524204638402),(1289,66196584780725183730491544),(1290,14631256171),(1291,8818561578617231671459),(1292,1013424278253830296),(1293,819747501359702073),(1294,2292152470062705267505270049783812),(1295,136902688039081),(1296,1044957722989633672),(1297,2398355983549021421604),(1298,14631256191),(1299,864790095776915513),(1300,1017928978265587907),(1301,117111679819925),(1302,139652607492155),(1303,17047437371),(1304,16711688345),(1305,16711999689),(1306,16711606425),(1307,136352394838122),(1308,11437553315291949621270),(1309,11806425149670294986793),(1310,792345705295389363894032801876),(1311,7932955736791659724953),(1312,11806461204855794417705),(1313,999917328870596761),(1314,999917329071923353),(1315,557138004857685823549420773529),(1316,1144037464882741374),(1317,14698586260),(1318,128657827389637),(1319,8523224525002509721750),(1320,139653009899579),(1321,1387155418232823837),(1322,176475374788628),(1323,233653804859440),(1324,11806208973589176557600),(1325,8855473088856519991360),(1326,1148549312122437783),(1327,14124629654013445671652665942165471236),(1328,9371810782839703584831),(1329,139650056806452),(1330,999919528229396633),(1331,9408668240540568248486),(1332,8781690628810659405990),(1333,524942193923226597285644402834),(1334,1144050659828088958),(1335,927840490963058740),(1336,544992183921860649),(1337,127008827957394),(1338,98966449619093),(1340,1333096279584350215),(1341,8781690634857772146863),(1342,128106796474565),(1343,129206710624419),(1344,105563922088088),(1345,3579051192006268592153),(1346,14430150852),(1347,7859258839086237180056),(1348,77077544364569200577241246),(1349,136905372786872),(1350,1116998264529788969),(1352,1080980466922553441),(1353,1040435979809628329),(1354,131406606360739),(1355,1333096279584350225),(1356,202317723713553),(1357,1144027566728003710),(1358,105565599989921),(1359,8781690634858913095846),(1360,123709957873817),(1361,1013430327111508121),(1362,123709756727498),(1363,69521462844087434034585750),(1364,116561655562361),(1365,8892389116999288766630),(1366,140202632011927),(1367,631421359645211193615417008303),(1368,8560194582591139291289),(1369,9408915964910835785879),(1370,1040449724778561682),(1371,1148544913002586302),(1372,140203706294479),(1373,1008919577906888800),(1374,15033426016),(1375,7010591510958125162646),(1376,3023205),(1377,508967235394904105),(1378,4685981960308554997801),(1379,23892500690),(1381,24764162104),(1382,544997684701429816),(1383,132506252288160),(1384,140203907334319),(1385,8892375602350102462600),(1386,7932969250889076621465),(1387,8818543584560760995990),(1388,139653681234011),(1389,70125519893996081396629640),(1390,11437553318590484504614),(1391,23891189805),(1392,1008928924963709084),(1393,968387181260513431),(1394,529896976837566951284274249849),(1395,8523395679382683369625),(1396,959366236700876886),(1397,1022418282630906004),(1398,123708817055904),(1399,9371959421970586910846),(1400,10920765254751643549704),(1401,123159665344664),(1402,139653681938516),(1403,1144037465017450622),(1404,75264229494198190269325506),(1406,140203505017022),(1409,1148538315395907738),(1411,594278925787241406993158283326),(1412,4169256928722756739113),(1413,614072665575086748250581483545),(1414,136354475983048),(1415,89464310932993562019962916),(1416,89464679908407982143356964),(1417,17047568570),(1418,16711491737),(1419,1148531167496429731),(1420,140203907621071),(1421,120410080796831),(1422,131957099847792),(1423,9371810780636922191940),(1424,1693459025222631545),(1425,136353804877976),(1426,1148531167496462499),(1427,63778437885496107359035550),(1428,1053958874460004458),(1429,1144037464883134590),(1430,8818561601159636050084),(1431,120410684907682),(1432,117661166936149),(1433,1008923978503766074),(1434,72543150109230114912059504),(1435,549710365064771960312360616094),(1436,8228234263402032414878),(1437,76775275615316891014864964),(1438,9371765743541136859193),(1439,120410819084474),(1440,7637816842660053696670),(1441,128655746392128),(1442,963886881912848468),(1443,1144031967324995710),(1444,139654621249656),(1445,628946084140266739667064602770),(1446,7822293274650800496727),(1447,986391134409572499),(1448,9371756706654732091412),(1449,206716306726967),(1450,824258248618221716),(1451,128657893621819),(1452,140202632274095),(1453,139652204494907),(1454,139652205330516),(1455,9371954898027645567102),(1456,8670987643621016510623),(1457,140202431144134),(1458,1017931727380168891),(1459,13134919548979213008954),(1460,1049462423135264965),(1461,1008916280177008698),(1462,1117015867118518392),(1463,136351925133432),(1464,8634062631925674623125),(1466,4464607518425329623081),(1467,4178627041120646882134491092492329),(1468,7084387493899240202298),(1469,628946083992517124700882927742),(1470,126456320483430),(1471,131953878622320),(1472,1080990366889402479),(1474,136355146842232),(1475,128655075303478),(1476,7822284278442500808763),(1477,9408956493459728589012),(1478,106663500767381),(1479,522472963416333114554352582802),(1480,1058469622188753103),(1481,9371810779537410564153),(1482,1013430326641901727),(1483,616560336148859570236603687058),(1484,7084387463658375430199),(1485,8486367067297953923135),(1486,106663500800151),(1487,927842140230459543),(1488,69521425950597087592202390),(1489,963872585039814714),(1490,8523251547150365376687),(1491,4685981958109330333737),(1492,1058450378587398298),(1493,5152326321277065131352594903883922),(1494,1144020968852832363),(1495,1040455773703495846),(1496,124258908332179),(1497,8080529691030267969695),(1498,8633941017688607113279),(1499,68613550850134814577860757),(1500,900803494196977736),(1501,954862088324022309),(1502,4685981960310501318729),(1503,8634040113377983004778),(1504,9187528010580199375017),(1505,64080152800039950214873172),(1506,999917327796682898),(1507,1053965471529771114),(1508,7822239234750920949799),(1509,8265096218101628436561),(1510,9371810782839703068731),(1511,123709957595287),(1512,986399931912011934),(1513,7896134315033767428217),(1514,4827755765672994872631162500858019),(1515,140203907571919),(1516,120410818912409),(1517,8634089656822443270298),(1518,963886881375723584),(1519,116560715833428),(1520,954873084648562746),(1521,1053965466228047957),(1522,105563922063512),(1523,1053941280126525561),(1524,14698586308),(1525,24025817095),(1526,9371954898027645567072),(1527,1612349146651041871),(1528,1441187619047669777),(1529,83571004678161),(1530,2081009),(1531,1053968770736283795),(1532,306280512480518180),(1533,1144037459111125017),(1534,1144050653250461781),(1535,1144024264971591765),(1536,1143997876692525153),(1537,11437526295343385714710),(1538,1144030862041358423),(1540,1080980469003001968),(1541,594278926303858354391889772680),(1543,136351589589112),(1545,120410818715801),(1546,475425196851623666408200011798),(1547,131957166956656),(1548,1008922877649428544),(1550,123159530381337),(1551,123159530635385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2125925,get4 s2125925 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2125925 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5c02484430ffd 0x1424285804f0426 0x12600e8bf51052 0x158a002c0a70009) (w 0x197429684d903d6 0x304c600404f8c9e 0x20a40da84470fe2 0x7ae00e8049102a)) (q (w 0xfe420783bd0a41 0x20540f58bfd0fe2 0x765fa801d0092 0x19e2024c0d10061) (w 0xbfc592800d0012 0x84624d859683d7 0x10a2109c49b13d1 0x2d8c1ff849b10a6))) (q (q (w 0xc042cc437d9056 0xe1e2b4859686ff 0xdf600e89bd06f9 0x741be848b070d) (w 0x121645687a286fb 0x14de5e4823f0f29 0x43a2b1c1370609 0x24e2087c1330232)) (q (w 0x4ce456811990e6 0x250a242c4851035 0x23dc591456980b2 0x176e57184288ba7) (w 0x84c214897d0c55 0x84e2cd820107fe 0x1e3a30bc36116c5 0x12e230cc75d161e)))) (q (q (q (w 0x40c23344b982b2 0x1cc03885568207 0xebe1d784ce8c47 0x1cfa314c5970039) (w 0xc4214468f8892 0x18a428a84668dbb 0x1454235462990a2 0x152c2a6810f0e7f)) (q (w 0x7431484bb0b2e 0x29bc4988292821f 0x1e9c10786188c53 0x18663d987b70eba) (w 0x2d02416c3010b3d 0x14943fd485180e6 0x1c642cd48798fee 0x11aa470c46707a6))) (q (q (w 0x23842cb48f787a6 0x8c47b871891c3 0x188c47084070b36 0x22b43b748e18b2e) (w 0x206447bc7cb0f42 0x25f62c6876c9273 0xdf400e810f11c1 0x13440028234821f)) (q (w 0x2ac002437d899e 0x26162c687b8800b 0x267253bc26d0485 0x14c42334a8f90fe) (w 0x1eaa564c3ff084e 0x4cc3e442e385c6 0x4ce3da876d0f3e 0x15d401284c91719))))) (q (q (q (q (w 0xa34504821d02e6 0x2bee0b6803295c7 0x1f043bf827312c5 0x23344564aff8eca) (w 0x2c165be881c9603 0x259a587c4310f61 0x250a324c9490c92 0x40e02c839b0206)) (q (w 0x2d063f883410fc1 0x2cd25b9c5071591 0x14944114b358016 0x214438c4b7d8a66) (w 0x1f725c1c59b0b2e 0x2dfc41347dd8866 0x2e3622287a896ff 0x47a5e4c87313ed))) (q (q (w 0x1a225fac62b0012 0x11f44b246a18d42 0x1e443af8a5b141e 0x1e9223ec7cf0f82) (w 0x23ac57b49658b12 0x65445686030c9e 0x16243b9460392ca 0x1f1223ec47d0c06)) (q (w 0x20543b4879b174e 0x1e9a23ec47d0c07 0x1eec3ae878f174e 0x2b04268447d88fa) (w 0x16443148eb9292 0x2c6c4a143a7874e 0x28d4509830890c7 0xeec5ca856892cb)))) (q (q (q (w 0x21ba2b4c67f076e 0x2dfa507c50d0a6a 0x284e0878a0f0a02 0x1eb24b2cac912c9) (w 0x2d7435e8a5b961e 0x2c3e35e87b295ef 0x89c4ec84cb074d 0x109c19783cf006a)) (q (w 0xffc21480d908ce 0x12ec44d8a9c96bb 0x15ac0878b5d15ee 0x2bde00b8b12953b) (w 0x2a74283829712c9 0x5c23e4965821e 0x14045098b0f1626 0x25942b5810f141e))) (q (q (w 0x2b2423ec10f1782 0x15e00b8056941f 0x1e9c5878ba716fd 0x284e35e875d0f1e) (w 0xcbc1e7805716be 0x283c2808467084e 0xffc08789650ad6 0x2644583405788fa)) (q (w 0x2dcc02b49658fda 0x250a02bc10f08fa 0x82c1db83bb172a 0x48425d447d859e) (w 0x15ac02b847d05a6 0x250e06c802480af 0xcd423583c70979 0x218a1e3c11d0242)))))) (q (q (q (q (q (w 0x1a2431c59b1346 0xf4c4314069851a 0x147c16888638e32 0x264602b859b0b2e) (w 0x218a1c3c38700ad 0x15c2cd8597002e 0x2c1c3f64863870e 0x1f045618764941f)) (q (w 0x2b0c3d34a9d8efe 0x2bca583c75d0eee 0x43c2cb8a350426 0x22c447b410f80ae) (w 0x1edc40c87890f96 0x1cfc2cb42138ede 0x804182813d0e7f 0x43c5c1859b0b2e))) (q (q (w 0x43e02b838710c6 0x1cfa1c3c58d102d 0x11f416988e1023a 0x15c4c8810f0a6a) (w 0x46c0da8b7080af 0xfe4208891f081e 0xaac2c0405780ae 0x1a1c57d82e0821f)) (q (w 0x46e10e8407080a 0x4763e084370e85 0x24f2170cb011415 0x98c38a453584d2) (w 0x258c3b642638152 0x15c2bd46878fb6 0x181c2c6863a8e2b 0x280446689f68e7f)))) (q (q (q (w 0x1f8c3df877d0e8e 0x1d4a3b7c7950fce 0x2a0c3e747538892 0xb4a3c4c7570f1a) (w 0x15a423e897f078e 0x1df44498536878f 0xb64507447d8f7e 0xedc29045378f96)) (q (w 0x1d1c29a87948ad3 0x1eda40cc7e30f7e 0x10c43fb45378a6e 0x1faa431c7e9101a) (w 0x66426c48b18b1a 0x233638a882a89b3 0x86247bc52b1081 0x68639481a10602))) (q (q (w 0x86603d807d0635 0x26b2210c4210d19 0x124457742bb8576 0x1d262bb87488d1b) (w 0x20da48fc56f1659 0x122c2cb48378462 0x258e15a8bcc927b 0x24da4c8c41915d1)) (q (w 0x131c31f493787ee 0x26b626a8b7c8c7f 0x1b024fbc3f70d65 0x6c42f746c1895e) (w 0x26be17d89ae8bdf 0x291a4bbc49b12ed 0x131c0bb4a0f8516 0x291e2a88aae82ef))))) (q (q (q (q (w 0x2eaa557c3f7166d 0x9cc48a4ae98ae2 0x250e1148942922b 0x922350c25f0d41) (w 0xedc4aa424991e2 0x13cc0d981f90a32 0x16640a289558292 0x165c24584c3092a)) (q (w 0x12944aa4aef8a8a 0x130c57e88e90b2e 0x254a108c5450422 0x15744d649538452) (w 0x26b61808a4692ab 0x2ba2523c49d1671 0x3c4a14ae9845a 0x46e1ff811a9287))) (q (q (w 0x12ea352c2810d49 0x152c4ce8b2302aa 0x2dbc414893d0a9a 0x233438a89851042) (w 0x2bee1dd83f4919b 0x43a3b7cb890edd 0x1ab43b14b018a06 0x2c3e3df8af31602)) (q (w 0x25f628d86ad12f9 0xc0428d858d0265 0xa4c3de8ad106a6 0x4ce24f84a112fa) (w 0x2c040998aff0fa5 0x2c3c1188af311a6 0x146c5894133919a 0x4ce599813312fb)))) (q (q (q (w 0x1d8c51e88dd0d89 0xa5c2bf48dd8f7e 0x8c43b788dd147b 0x6c3b1476f8fce) (w 0x1efc51a89271712 0x216e292885a95ff 0x21ba587c00b0cf1 0x1dbe3f6876f15fe)) (q (w 0x2bfe31887310ea1 0x8c410989270fb9 0x1f76493886e8427 0x1da2596c6ad0eb5) (w 0x1f7459686b90862 0x2c31a42138426 0x84a596c009001a 0x10c43e24213946a))) (q (q (w 0x149442b42138426 0x1ae43ee8764966f 0x1ae451a87968d73 0x2bcc10987fb0f82) (w 0x4ce59981330ede 0x84e004800d161d 0x160a35cc5890ffd 0x153445845838552)) (q (w 0x1eac10982f30b32 0x1f7621b86308edf 0x247c236809d0045 0xa9c1058191076e) (w 0xbcc2cc81f50642 0x1f74340409d802e 0x8c41678161013a 0x1c7204ec4a1093e))))))) (q (q (q (q (q (q (w 0x28c404e416185e6 0x2bdc24f84a10ede 0x27643188cd0266 0x1f3c356885d0ee5) (w 0xfcc26041338b12 0xb4c090897d0266 0x15fa099c23112fe 0x4ca356c4c1063e)) (q (w 0x274245848915ee 0x1c52f4133919a 0x19dc2678adf049e 0x196c32b86410c9a) (w 0x1edc1ed85290ac2 0x1a443658acf0982 0x1ea2003c7bb0e16 0x44c09080070866))) (q (q (w 0x1eac11887a705a6 0xeec356400783d2 0x1eb430380070416 0x122c244848d0266) (w 0x122c58288cd013a 0x20ac003c8cd013a 0x4ce14a8abe813b 0x233404e848b1691)) (q (w 0x183c505409d800e 0x206415086010ec6 0x1efc47f857d0e8e 0xd4c42d424f9712) (w 0x181e3f187d11796 0x93c32485070ec5 0x1ada127c7bf0f2a 0x181c1278301018a)))) (q (q (q (w 0x1fb416887eb0a4a 0x127c25082130a3e 0x1df45ad87e70e2a 0x146c0cb40c5813a) (w 0xb445ab424f8a3e 0x1d92303c4310f06 0x2cdc3e98649118a 0x1e5c16887f90a4a)) (q (w 0x1dfc3fa87c10ff6 0x1cc40cb46078c0e 0x127c250860714de 0x133409180be8caf) (w 0x240408d857502e6 0x28f4168821d051a 0x93c38a86070cae 0x294421880c4817f))) (q (q (w 0x1ae404e80c5017e 0x2ccc04e80c5017e 0x1e141688386817f 0x2fe04e80bf0f66) (w 0x29bc2cc854d032d 0x1ddc24f84a111ca 0xb343bb8a630e2a 0x276415809d017e)) (q (w 0x7540e881f1036d 0x1c542458a62817f 0x1c54245856a818b 0x1dda062c0c50237) (w 0x272062c0c50236 0x7aa08dc5770d46 0x43c579417385fa 0xe8c28c410f8a0e))))) (q (q (q (q (w 0xbf417f8292832f 0x1f440878bc2836f 0x1f8c3f589bb0a4a 0x43c5e541d18c9a) (w 0x7445e1865b0ac2 0x1fa43f687eb0a4a 0x2a720f5c43103a3 0x2cdc43c87d3021e)) (q (w 0x7ac3fb87fb0ff2 0x53408d810503a2 0x1fe2087c577013a 0xbfc2cd411b8b0a) (w 0x19cc4db41d18942 0x2f4006862b0d2a 0x93e299859283d7 0xe1e40686031021))) (q (q (w 0x2722b5c4310209 0x43e0878577058e 0x43c2bb82c50139 0x43e0a48256813b) (w 0x28fc24c893f0049 0x89453280d70532 0xd3e1de834e804b 0x2ed2301c0d71219)) (q (w 0x1e6a127c24f0b0a 0x2cdc41146078d1e 0x207440a88270fc2 0x19ce12f82408caf) (w 0x1e443d08ac30eb5 0x99c3ac468f8eea 0x248c3b646ad84be 0x14cc3478585102e)))) (q (q (q (w 0x94163868f9686 0x1dcc4aa86488d6f 0x20743e788270f4a 0x27458a80250d6e) (w 0x11143ed4025829a 0x291a35bc585101e 0x1ae624c849d0016 0x141c57a86b70cad)) (q (w 0x195e0a682970b02 0x2f5235bc50d0af5 0x1adc1b0893f0436 0xccc20d817902fa) (w 0x5f61ff88cb13f2 0x203c3ed84530ea1 0xcb4388421b8b0a 0x5e412d432d8722))) (q (q (w 0xef418e417986ae 0x232c10d8afb071a 0x27424c803b07fe 0x1e340c080688437) (w 0x1dcc4aa8ac311d6 0x86c40e87cf104e 0x1ae417b8179084a 0x894465865702fa)) (q (w 0x5342a9809d07fe 0xfc42344069804a 0x20420bcc3ff0852 0x5f637088ed0ea6) (w 0x5f43f488ed0fd9 0x2924127867b0c9a 0x127406e842b06a2 0x94034817908ea)))))) (q (q (q (q (q (w 0x2fdc0a6809d07fe 0x960a6809d07fe 0x80429882390a31 0x35c099842b03f2) (w 0x5e62c48b8c80d3 0x2e6c3a78a830f09 0x2f7c0bc8abc82fb 0x1ae40348a4902f3)) (q (w 0x9438a849907fe 0x65c0364069813a 0x8a418581f90402 0x95c12c8571044e) (w 0x1ea42298740832f 0x23bc35e821b8f62 0xffc0348ae30a1a 0xca034c025013a))) (q (q (w 0x65c4a1835d0356 0xffc06b82990856 0x2b8c35e895e832f 0x1ae450f819707fe) (w 0x1a40128715093a 0x23743be4239813a 0x1ae40cb85370472 0xffc38a8ae3093a)) (q (w 0x9404e8069143e 0x287c0128ae317da 0x2d7c04e83ff00d2 0xffc0348a1f15c6) (w 0x94589809d004a 0x65e286858080d3 0x1f820bcc1791655 0x940bc4239888a)))) (q (q (q (w 0x5f60be87c682f3 0x2e042c48b790b25 0x1d1c500877c863b 0x1e0a1abc2e30f7e) (w 0x1f9c3e2874d124a 0x1fc43c4881487e3 0x28e45cc453194c2 0x30c30385378482)) (q (w 0x5f447683510856 0x16cc1f8890306ae 0x19f42fa86010c9a 0x2594298831d0cf6) (w 0x5e428388c5124e 0x1c5423a809d07fe 0x11f20bcc069004a 0x2d9a0bec7e905c6))) (q (q (w 0x19040be83410d7a 0xc7433d86010ec2 0x1c5423a850d11fe 0x5f60bc8069004a) (w 0x5f45af82a3032d 0x1e3a0bec179004a 0xb8e3d3875d1246 0x51c215838301f1)) (q (w 0x83c51c83190186 0x1dac3ce87b304ce 0xb8a1abc7c71736 0xd5c171c5290b12) (w 0x16cc33d860107fe 0x1eda1abc31d0cfa 0x16041ab83839272 0x19ec3008a130546))))) (q (q (q (q (w 0x9438a8475063a 0x5f404e817900d2 0x5e4034802516f6 0x1dac505874e82fb) (w 0xd5e40687c71736 0xe4c1c883b907e9 0xe0c171835687eb 0x19ec33e86010b66)) (q (w 0x9438a8475063a 0xb8e0bc806902fa 0x1e943b982e10ead 0x298440e87cf104e) (w 0x5f41c382e30f76 0x96012806902f2 0x1a622284530e8d 0x1a43e884490e89))) (q (q (w 0x5e6351802480d3 0x2c4a012c51b0049 0x1da2012c02502f2 0x1ec43e2879b115a) (w 0x8540d281d282f3 0xa640878a3e82fb 0xb14012410f81ae 0x1bac39585a285c3)) (q (w 0x5c01242e38d56 0x27e2012c2e11626 0x165c2cd81d110b2 0x9424d87150936) (w 0xbac2cd4025813a 0x169c1dd84b6813b 0x1d5a18ec02505c3 0x16145df426384c6)))) (q (q (q (w 0x1a1c3c34357968e 0xd5a1c1c5850fd6 0x1ada1abc14d146a 0x2ee43e94387962a) (w 0x11f65a286411252 0xe1c23e867b049d 0x11d40a68b4706ae 0x574376424f863a)) (q (w 0xb14127431d8552 0x1e00380c4849f 0x3160128577049e 0x1ffc3d282630f19) (w 0x1a5448a863a849f 0x2604149800d053a 0x1a8c062426394de 0x3160128577000e))) (q (q (w 0xb242d383eb1431 0x940628a3506af 0x941ab80c488fb 0x1dcc35689ce86af) (w 0x1a3c3e787a50f1a 0x11f4062814d124e 0x31446982c706ae 0x942bb8007058a)) (q (w 0x3161708714800f 0x1e0128007090e 0xd5e28382ab0e01 0x1c012848b0189) (w 0x13b41eb84ee800f 0x13bc37e84ea818b 0x14c6197810b08fb 0x19c433c8bbd0c69)))))))) (q (q (q (q (q (q (q (w 0x13141b98655002a 0x14c45744553898e 0x14c62ba846708d2 0x2bca08ec11d0f7d) (w 0x13b42ac81f506ae 0x14c42028b4b0346 0x21bc27e8871029a 0xecc1c741f5800e)) (q (w 0x119c1958035005e 0x131c261835790e2 0x21bc0fa856f098a 0x2eca0fac00709fa) (w 0x160627983c302ea 0x156448f82c70321 0xdbc5a585810b47 0x7d41848573080a))) (q (q (w 0xc26003814d10e2 0x6b40ba8bb31369 0x2d2c2d185f589da 0x13ec2988573080a) (w 0x1c438814d0612 0x2d0c3e741f583ea 0xd41d989868613 0x21c4233832b0aa6)) (q (w 0x130c26384c50ade 0x7d60fa832b800e 0x13bc27581ff0ab1 0x223423f806e83ff) (w 0x2e5a298c8710a8e 0x18fc448825307a6 0x11343ab4553835e 0x181e3f887e10b47)))) (q (q (q (w 0x3d408e86f10706 0xfc16481630182 0x1bc2a980e110ca 0x21c4003853115d2) (w 0x16e20b1c1f500e6 0xb1c0b142bd857a 0x154e0c28bf882c7 0x1e343d287730682)) (q (w 0xe0c3f887cf0fc2 0x68c0d7857d04ba 0x139c15e457d818a 0x11ac163857d09fa) (w 0x2ba40378163079e 0x1c0fa853110e2 0x10145e8846682c7 0x58c15ec07500e6))) (q (q (w 0x83c350416383ea 0x207c5da876d09cf 0xd32298c7870f92 0xaf44c3857d877a) (w 0x13ec0e583cd06c6 0x1c03a807302c6 0x21c4037416383ea 0x58c15ec4c5098e)) (q (w 0x109a0b1c00703ea 0x7d62ba822b156a 0x7d426284c70db9 0x1c0b183ff10e2) (w 0x3400586dc82c7 0x58e162816283eb 0x16e6019803509dd 0x2ec20b1c6a302c5))))) (q (q (q (q (w 0xafc2344407880e 0x5345a542bf8aea 0x101c15f8405880a 0x1614298879e857f) (w 0x1e9427387728a63 0x14c441387cf0f1a 0xb540c981a3058e 0x58c15f8983127e)) (q (w 0x8042ac44e7800e 0x52417484e68a63 0x1c4c1853109da 0xe0c12744e782c6) (w 0x30407a811d0de2 0x4dc57a82c9058e 0xdbc1e182e90282 0x139c27e84fb007e))) (q (q (w 0x24fc4ec89830a62 0x101c15f80130456 0xcac0b182d5000e 0x52442c84ec8183) (w 0xe74037411d88fa 0x30459784070aea 0x13ec437424f82c6 0xc340d780c5057f)) (q (w 0x2764060807500e6 0x58c12780070456 0xaf400340c5858a 0xb8435180c1018a) (w 0x118c0d788d68183 0x1d40398573165e 0x15d44658052818b 0xf6427584fd018a)))) (q (q (q (w 0x1c03a8baf07aa 0x78416040538182 0x13ec1b78610818b 0x764160811d0402) (w 0xe6423641638016 0x15d45a585a70576 0x7860a68007080e 0x1ac0ff835f10dd)) (q (w 0x12742468007080e 0xafc060805303c2 0x1274085806b1186 0x101c06081e1091a) (w 0x1c2038405000e 0x17d457c858083c3 0x1c40a28ba90ab2 0x22044ec846302c6))) (q (q (w 0x101c0f080130456 0x14e060800700a6 0x3061ea83d909d5 0x14e16286a300a5) (w 0x3120b1c7d91029 0x316038806b045a 0x131c2628bad06e5 0x169c1db810c83c3)) (q (w 0x14e003805303c2 0x436029848b05c1 0x7862a7836909d5 0x78408e89510019) (w 0xd5c31a41e18b72 0x19e4278852310ae 0x5433880350066 0x7842b784c50986)))))) (q (q (q (q (q (w 0xce0868053000e 0x13ac1b681cb10dd 0x1c26380530a9e 0xce08680330016) (w 0x220e5c2fd12a1 0x1c02981cb11ce 0x14c473800683c3 0x54291885683ff)) (q (w 0x6cc109824f965a 0x72c0ff800d1576 0x4340f0800700a6 0x6cc26f85968367) (w 0x6ce00384fb00a6 0x8ac2ba83ff10dd 0xcc27d81b3098e 0x14c00381cb03c2))) (q (q (w 0xd7c37a4033821a 0xcb20d9c55100da 0x342dc8035005e 0xcc24f80070366) (w 0x93c4da41b380a6 0x7860068abb0426 0x7840ffc2fd129d 0x127c08680070366)) (q (w 0x17d20d9c0530066 0x8ac0058b250aa2 0x7fc00441e1898e 0x1c0f081b3049f) (w 0x6ce0298033093e 0xf844948ac11365 0xa4c5968981002a 0x7fc0068abb0426)))) (q (q (q (w 0x13ec27e849f021a 0x14c01980070366 0xdbc2a88610821b 0x4320f0c0130016) (w 0x6cc27d81e1049e 0x1c019849b093e 0x26d2019c2c500a6 0x59c5eb810d8a76)) (q (w 0x14c003803309ea 0x432019c05303a2 0x127c473405389ea 0xe0018be8821b) (w 0x1de1da80770a31 0x17120cbc2ad032d 0x8bc50341b3829a 0xba0f0c0110026))) (q (q (w 0x1fe20ffc009001a 0x1cea117c751087a 0x53c18b424f84e6 0xaf61d384668577) (w 0xb4a15fca2703ad 0xbf42cd42e99346 0x426084846e8657 0x1e2a196c00b0e7d)) (q (w 0x7321abc837105e 0x2a5c37f41cd8562 0x89c12d43698e06 0x73a1b7c3010356) (w 0xbfc2cf43738072 0xe660d489be8707 0xa6a1cec1410b3d 0x22c43d5429b89fe))))) (q (q (q (q (w 0xf860018b8a874f 0x20aa202c58d0f4d 0xcc1d344078006 0x296a1d3c00307c2) (w 0x2b044a044638b1a 0xcc24d846288df 0x118e1d3800307c2 0x118c40784310ff1)) (q (w 0x289a1d3c3a70936 0x22ca231c25d157e 0x47400f851909f6 0x127c24d81fd03f2) (w 0x1c261854d0942 0xf840038afd0006 0xe3a1d3c003074e 0x10c4340438f89fe))) (q (q (w 0x127c00182130936 0x127c2508abb0942 0x78c15b43a7874e 0xc4dc41e3862a) (w 0x12361d98ada87c3 0x166a24dc5430b2d 0x9ac419449d85e6 0x12861d3832a893f)) (q (w 0x12841f089d10f59 0x10a41ae82bc89bf 0xffc00189f316c6 0xe9c03a84a109be) (w 0x198c426899e89bf 0x13b65f187ea89cf 0x13cc415836513e5 0xc4a884c303fa)))) (q (q (q (w 0x16061d384df0a9a 0x2d4a2dcc88d00d9 0x1efc3ca826b09ce 0x1e72273c3ff0006) (w 0xffc4cf45f5933e 0x1b1c1be87748c23 0x213446a8bf10c22 0x236433785b30cc6)) (q (w 0x144a1bec5790cca 0x11c1a18377018e 0x90453884cf15be 0x1b3c38787910ef2) (w 0x197446a81e906fa 0x1a2c331884d0cd6 0x20bc2bc866511b2 0x5c401c89f283d3))) (q (q (w 0x17d40f4817907e2 0x199433188d9109a 0x15d4504882f0af2 0xc26581b50226) (w 0xffc02b882d02c2 0x15344f381f305aa 0x3443a64171874e 0x16e422784470852)) (q (w 0xb5427383ff02e2 0x20b42c0840713ce 0x128426f81610a9a 0x111c4084171874e) (w 0x279c16a84e702e2 0x15340b0882d080e 0x5c61d3849b09be 0x1d415e836f00d9))))))) (q (q (q (q (q (q (w 0x7a6224875482f3 0xaf60b884a11709 0x7c1b284450fbd 0x15344f381fd0fde) (w 0xaf4564836f8006 0xe9c40983e10ffa 0x464242437782e2 0x7a208cc81b0f46)) (q (w 0xe5408c87710072 0xd4423383b31242 0x15c1ff80030fde 0x1f343dc82bd06de) (w 0x204c1f087fd0942 0xddc1d3849b02e2 0x1ff41d383ff084e 0x109a08cc3e102e2))) (q (q (w 0x254c2338179065e 0x20b4180854d0dfa 0xffc03880750232 0x12841d383e10ffa) (w 0x4661d3849d02e2 0x1c0b8c5510b2d 0x4661d380030232 0x2c59688570029)) (q (w 0x5e61098abb001a 0xce44c083db071d 0x5434986a5159a 0x2c0f581ff04d6) (w 0x26741498153001a 0xcb20f4c54f0a46 0x1b6a15ec009001a 0xb6c11f432d886a)))) (q (q (q (w 0xe0c4ce41998332 0x74454742db8aae 0xdde285839286df 0x15921bec89f0c31) (w 0x14b426c43838962 0x7d600481f4871f 0x1b721d9c00313e5 0x2d8450485170212)) (q (w 0xffc39c410987fe 0xffc0fa8003183e 0x7d61d38119080e 0x7d420386170765) (w 0x2674085846883eb 0x1f7a085c3ff06da 0x206c16d8b3706c2 0x208400187ef0216))) (q (q (w 0xffc2138825029a 0x101c08c83a706de 0x39a085c1f51026 0x42c4c240e789d2) (w 0x279a16dc1f51042 0xdbe4ce83ff13d2 0xd743aa81091615 0xdbc22287df0e72)) (q (w 0x267400187ef07fe 0x1ee448d87cd05ae 0x2ab41ac41098f46 0x1fba084c99d0212) (w 0x42440980030d82 0x204c2038119074e 0x42616d810b03ea 0xb6c08483a112ed))))) (q (q (q (q (w 0x15a458d4109880e 0x165c271857a8217 0xc08483a7000e 0x13bc2b7846683eb) (w 0x7fc0bc84fb091a 0x46400480bd0016 0x165c29188e71352 0xc0848007074e)) (q (w 0x26a4085411983ea 0xe9c2cb85450b36 0x4640018109000e 0x42e2a1837e8213) (w 0x46626b88a516a5 0x5e6084848b0655 0x24f424d855111c1 0x5e60bc81090916))) (q (q (w 0x166a0facb5903dd 0x424245893d0402 0x9ac2b6863485b7 0x2c940f5800d03d2) (w 0x5cc04e81b7169e 0x24f40bc800303a2 0x122c4d4810d0b36 0xedc5ed41b78212)) (q (w 0x122c2cd813d1636 0xedc19a413d8212 0x6dc004802308d6 0x4240bc848b021a) (w 0xf3425b4023827a 0x24f40018213036f 0x746084848b027a 0x24f41e982b91605)))) (q (q (q (w 0x7a6084848b0b36 0x7440f484350d01 0xaf20e8c13d02f2 0x8c0e888e11632) (w 0x4f40bc81090916 0x2a941e9862a8047 0x4f442c802306b2 0x424245893d0b36)) (q (w 0x2c31d402382f2 0x166a0e8c00d0012 0x4f44ce41eb85f6 0x238209ec02302f2) (w 0x434084848b03d2 0x4f2086c13d0aba 0x8c086882517ae 0x4360068b348047))) (q (q (w 0x42449e85151635 0x81414a81d4827b 0x290418a81811302 0x23642d98aff0c52) (w 0x9dc332866f089e 0x29bc18281ff1326 0x15c09e82130016 0x15142cd82d5029a)) (q (w 0xc49e82d105b6 0xc3c28881090916 0x15c00b829280af 0xb6c2cd813d021a) (w 0x8c084848b11fa 0x8c084848b0e4a 0x5e6134875480af 0x166c2a6813d1339)))))) (q (q (q (q (q (w 0x42424580230b2e 0x152c49e405780ae 0x8e084802300ae 0x1c0198aef078d) (w 0x424011848b0006 0x15e341840e8047 0x4265a988a712dd 0x1e5209ec4350f7d)) (q (w 0x9020eac79b088e 0x19d20f4c12b0252 0x264018862b0a9a 0x109c21584a3094a) (w 0x65444289668063 0xf6425f409984ce 0xeec26041ff879a 0x9a600880e08427))) (q (q (w 0x12aa00ec0230039 0xcda15cc4a70046 0x209a15ec5710ae6 0x11343a642db8b0e) (w 0x2002195c0690fae 0xc941a24335907e 0x6fc0728236864b 0x21342f385fb0486)) (q (w 0x225a072c63d0c8e 0x35c08f42378352 0x1f3c4248772823f 0x28d45188b150f4a) (w 0xdbe4ba841086b3 0x1cc0a188c91341 0x22221b7c3f706de 0x2a141b783a7954e)))) (q (q (q (w 0x15fc58a84fd052e 0xdbe1fb885d0af6 0x1eea1d3c3f7074d 0xf1e51283b3945a) (w 0xf862c285871009 0xfc63db88ed0f65 0x25d2203ca5514b1 0xe9e1d388c900e6)) (q (w 0x1f0a235c491096d 0x1fca242c79905be 0x258c5bc448b8dd2 0x2af440a448d94c2) (w 0x12762c487ae8937 0x12863ab85870e95 0x129e366808f14d5 0x1cda255c9c90c55))) (q (q (w 0x1042258c71f0046 0x50c23e44d98586 0x25a408c44df884a 0x9042c980c308ea) (w 0x190c34644e385be 0x161c34644e7978a 0x144e1fb841a89d3 0x18c407c842b15c9)) (q (w 0xd4017862b050a 0x974005800d0012 0x110c48886308a2b 0xbc31586810db2) (w 0x10ac006800b0012 0xd431585150c12 0x1456005800d0012 0x3dc34080b91699))))) (q (q (q (q (w 0xa0c53786310856 0x97428a829304ee 0x2401a802f0c56 0x75a28ac00b001a) (w 0x15a620885178142 0x2421a86790a2a 0x2674340800b001a 0x19e431886b314de)) (q (w 0x3434084350886 0x106c4ce800b0012 0x14560058009001a 0x16c2b6c3eb1089) (w 0x19e4017803517a6 0x3436c8681086a 0x16064ce800b0012 0x16e605b815901e9))) (q (q (w 0x110c33c86310b02 0x18ac34086d9086a 0x24006899d005e 0x13a455d45818016) (w 0xffc33c8721088e 0x14542c08bc507ee 0x340058009133a 0x13a228ac8f309d3)) (q (w 0x2c27345818afe 0x1a22273c00d0012 0x148c426859905aa 0x6140dd80990bc2) (w 0x29bc04cc195041e 0xa744c082930d2a 0x249c154810f0546 0x11245968631111e)))) (q (q (q (w 0x139c55d84a9088a 0x2f1431580bd0b02 0x13a420d83ff0ae6 0x145400680090016) (w 0xa8c4b88a6e817b 0xd0408786950afe 0x140c22689810c62 0x434469857b165a)) (q (w 0x13a420d8573017a 0x2f600680090016 0x2cb220dc50115a5 0xbc01a84330e22) (w 0x2433c80bd0d02 0x2582273c00b001a 0x178c280c8d511b2 0xa740c281950376))) (q (q (w 0x260410784e709f6 0xaac149869514de 0x97415482990546 0x106c00a84370c62) (w 0x10c455d8433165a 0x13a433c80bd0d02 0x24006802f006a 0x24045fa40158016)) (q (w 0x1a0421b8631002a 0x240178679017a 0x56274800b001a 0x2da420b80f10c29) (w 0x2ddc14940bd8976 0x10f43188a31146a 0x12b429480bd1576 0xd444a86811536))))))))) (q (q (q (q (q (q (q (q (w 0x2c004857b0c56 0x160442e8981001a 0xc519829d0aba 0x29ba05ec01509d2) (w 0xa8c1498695110e 0x18c42918a31146a 0x2aec15c843d0b2e 0x18ac01a88950d02)) (q (w 0x242c0885d1302 0x28cc14e800d0016 0x2f605e84e9002a 0x19fc10585b905a5) (w 0x2f42b686150b4e 0x2401a802f0c56 0x13a400a800b001a 0x74205ec5810aba))) (q (q (w 0xc39081b50b16 0x110455d86310b72 0x18ac28986810872 0x340058009005e) (w 0x2f605e8b2d002a 0x10f4596841b1575 0x1a0401a802f0882 0x3427480150a26)) (q (w 0x2f408680090016 0x74628d8262806b 0x2a2c07b80b91602 0x2c004802f0c56) (w 0x4342748015001a 0x98e01a8631017a 0x2f408688e303a1 0xa8c15580090016)))) (q (q (q (w 0x13a413180350c62 0x2cb421c8aba83a3 0x1a040178583063a 0x3427480150a26) (w 0x2f408680090016 0x2bc2017c0350c62 0x23542f384d306f2 0x136c0c2864b0ca6)) (q (w 0x2604537819506a6 0x2c54480829d165a 0x74454d805311a6 0x1a0434a802f0526) (w 0x3427480150a26 0x2f408680090016 0x18c451a80350c62 0x263a004c4e9006a))) (q (q (w 0x14141c9400b86a6 0xbf44d5400d87de 0x7d200ac02303b2 0x8ac00a402f8922) (w 0x1a7400440158012 0xfd201ac1610e5a 0xd9427d899b1442 0x1b4035800880a7)) (q (w 0x14a4403406b80de 0x166a036c5930b0e 0x1be428859907b2 0x2f63e186c50ecd) (w 0x15fa086c3030011 0x38c11881d1855a 0x1f520ecc01710ba 0xab427e80070b1e))))) (q (q (q (q (w 0x38c204844d0afe 0x8c422687a90af6 0x7660ec8017029a 0x1c920fac5630975) (w 0x2302131c009092a 0x90c3634293854a 0x2214ec0290056 0x592151c4a50946)) (q (w 0x290c06b89590272 0xe6400441658072 0x1f0a152c3010606 0x16242c787cf0046) (w 0x8ce0c182328553 0x28fa006c0390019 0xdcc0e6428b8516 0x1ffc01187f2839b))) (q (q (w 0x2aaa18ec5890b1e 0x14f400443538986 0x22a449543738a7e 0xde60c2826112d6) (w 0x1f820b7c16f039d 0x103a0e7c81508a2 0x30143ff43938ae6 0xfd60a289cc8733)) (q (w 0x102655a84f30292 0x1eaa20dc5490011 0x11343ef44e78b1e 0x13a655487550fde) (w 0x252289cb2306ca 0x198450140958ae6 0x13ac27984ff034e 0x109c0a184c313a6)))) (q (q (q (w 0x69e59185130856 0x129a060c0c108f9 0x364111800f0566 0xf6452e84a888fb) (w 0x71c33f8a690426 0x304388815f15d6 0x11f40d384ff1346 0x3c213814309d2)) (q (w 0x144c215808f0022 0xe2a23ec2cd1646 0x13fc29083bd0776 0x144c23e818d034e) (w 0x2baa0c6c00f09d2 0x13c401d81c7038a 0x13dc1b980c10e22 0x50c008808f031a))) (q (q (w 0x2c8c289842b084e 0x307c5b6408f89d2 0x12842278af4831b 0x69c6078828834f) (w 0x29cc06e8a7b0a92 0x123c248808f0012 0x10ac2138143090e 0x23e0c68b230a26)) (q (w 0x7161ff849112d9 0xea0e3c3ff12d9 0xe2e38884ef0346 0x6bc272839d01b9) (w 0xe7400f89ca873b 0x71446881c70716 0x1ac1ff856f1012 0x7ba0e2c4030802)))))) (q (q (q (q (q (w 0xe742798a5d0282 0xe2c0c6849111a2 0x15bc200840300d6 0x13a42898b23011e) (w 0x19742b08b7e838f 0xf6c50d85790cd6 0x27c45d4834d071a 0x4d40a0813b0ab2)) (q (w 0x2c8c039807101b6 0xec035818d09d2 0x15f41c641358a46 0x14c412e8ba48283) (w 0xf6c1e68acd0012 0x274c291803b0282 0x15cc279813501ba 0x13dc60481c709fe))) (q (q (w 0x1004201806b0716 0x13a40c681c50ade 0x23c2108b230a26 0x25416682b28077) (w 0x13fc01d81af02da 0x1004201806b0716 0x144c274808f0ade 0x15240d3403b9646)) (q (w 0x241424980090786 0x15bc0e3803b085a 0x714201840107fe 0x144c274818d011e) (w 0x2ec208403b9646 0x1d5422087de811f 0x109a04ac7490ffa 0x109c247842b09be)))) (q (q (q (w 0x1aa05dc4c506d6 0x161440240b18162 0x217458a832a826b 0x201c2c5881e8283) (w 0x69e01989ec82db 0x16640e2c54d0545 0x1fc439681730b36 0x21bc01987e50b0e)) (q (w 0x220b9c85d034e 0x69e2cd894f094a 0x69a0e3c4fd0af5 0xbf400441a791d2) (w 0x23a40d382b385fe 0x5060a081728717 0x5ce3e185870f9d 0x201a1cec2ab1381))) (q (q (w 0x8b442142db85b6 0x1ffc42e816288fb 0x1cc03a830a82c7 0x128605b84108617) (w 0x1aa253c1450011 0xe92254c4030802 0xffc26fc519076e 0x27fa272c56f0802)) (q (w 0xcec2d044e98a8e 0x2fbc2b044eb8b4a 0xd7441d44f18a56 0x3ce13980f28a27) (w 0x22116c22d00d5 0x92c56b4497892e 0x1244181857f0b2e 0xf6415c451583de))))) (q (q (q (q (w 0xae62cd85990c46 0xbc1c5851503e9 0x125a0fac1ef0922 0x88c0354497892a) (w 0x275400442218442 0x1302111c72d0e62 0x161c3b9451582ba 0x21dc2f745318ece)) (q (w 0x14f610e808301ae 0x23a40d382f50011 0x16445a41a78d2e 0x151e5768a7c8a7f) (w 0x18e38586cb00c5 0x156650a89dd0f69 0x158e2cc81450b2d 0x15f61f08ad91015))) (q (q (w 0x2b442c0c4970b35 0x16e601185588b07 0xb663e182d90f5d 0x2c642c1810b0219) (w 0x160e2dc8b128217 0x1e043a583790fc9 0x161c3cc87d50ece 0x13d44de800686f3)) (q (w 0x146c2ac45b98af6 0x1d2a2dcc5b90d46 0x18542bf45ef8882 0x257c3d545f58b72) (w 0x68e0d188968c13 0x203c308c4490ea1 0x185e1ff83348c2b 0x1244502809b15ad)))) (q (q (q (w 0x100c254853903de 0x14e61ff85588137 0xbcc004872d013a 0x1d9a30cc59b05ea) (w 0x1f543c08799006e 0xde3a588030fca 0xdc2c586110fd5 0xbcc2cc8a170302)) (q (w 0x15fc00482a702c2 0x185c30c84a50946 0xffc25485730ade 0x69c04d889b07ee) (w 0x8441c58538806f 0xdb406e842c8137 0x2c5c1b6863e82c3 0x152c2a68008834f))) (q (q (w 0x128c2108b8e8a73 0x100c200859b094a 0x12a40ed84e48c23 0x285c0e482ac89cb) (w 0x242cc857b0afe 0x12a42b9856f094a 0x18662cd8611006e 0x3742cf83d70859)) (q (w 0x184430c80730946 0xcac4f246118806 0x65a195c3f707fe 0x5042dc80370136) (w 0x15fa0a0c3f70656 0xba20cbc42d0496 0x16e40a082fb0446 0x2e820a0c0370c22))))))) (q (q (q (q (q (q (w 0x12444c4887d10a2 0x2c5c1eb81968497 0x124401785970496 0xdc04d86110282) (w 0x12da01bc4010952 0x143204dc3710792 0x5062bd84b707d2 0x92e25d853f02bd)) (q (w 0x10b406d81410b72 0x10042bf82970136 0x1de413f87588283 0x9e413a875e84ff) (w 0x93c39e427f84fe 0x12ea127c27f0e86 0xcae125827f826e 0x92a185c4f50616))) (q (q (w 0x108c06d863f036e 0x6de27a84a91122 0xc2c49f836d032d 0x12a40a0857b036e) (w 0x1cc0b04141806e 0x181c1ff837880e7 0x181a0b0c03707ee 0xfdc1ff84fd06f2)) (q (w 0x65e2bd8141006e 0x26c2168bcf01b9 0x65c0a084030802 0x2a544d38ba88137) (w 0xffc20184a909ca 0x2a54448816081bb 0x1004254856f0786 0x124c210841f0806)))) (q (q (q (w 0x16e4286809b091e 0x2c9c0ed82e88283 0x67c2bf81c902fe 0x15cc2b781410a06) (w 0x123c24980090952 0x12ea04dc57b0136 0x12ea0a0c1570926 0x5fc0fb841f063e)) (q (w 0x15cc2b78009035a 0x1ca0a0c1410952 0x14340c88141091e 0xa9c44d857b0806) (w 0x1ce2dc809b0afe 0x1a201bc0370935 0xde039803707ee 0xa6408f40699462))) (q (q (w 0x165a039c3f70806 0x7d44a2409b8922 0x47e1ff87810f0a 0x154a0a0c2df1611) (w 0x9741fb81411682 0x143208fc11f0afe 0x5062bd85b903ea 0x5041ff811f02e5)) (q (w 0x47e0a083ff0a62 0x1e7c0a6848d1445 0x83c1a08185158a 0x1e4c3ba875b0f4a) (w 0xfdc08f87950f22 0x15fc12e803f00e6 0x50416d8141006e 0xffc03486170b72))))) (q (q (q (q (w 0x1ada034c037162a 0x2c5403484d50b72 0x221c3c04037806e 0x162c3b38525058e) (w 0xb2404b811080d3 0x155c4cb81fb0582 0x7ac2cc83d90c46 0x1f52039c22505f6)) (q (w 0x1fcc455809790ba 0x162c40184cd08fa 0xb54005411f8ab2 0x122c3f982b90faa) (w 0xdbc2fa800b90ba 0x97c08f87e5162a 0x200c2be807302da 0x1564163858b0f02))) (q (q (w 0x5064438766823f 0x200c3c087c3023e 0xb14163816d0b16 0xff45fb411f8ab2) (w 0x213416a886a82af 0x6ec29185e10b32 0x1db20b0c185110e 0x16e40b6857d0132)) (q (w 0x1564163878704be 0xbf424b856a8133 0x15642be85970b32 0x5fe493838682e7) (w 0x148c455885d0fb5 0x133423e87f902e6 0x205c3cf87eb0132 0x55c2dc80730b16)))) (q (q (q (w 0x47a04cc5590afa 0x201440187990a4a 0x15642be807302da 0x2643e4411f8b72) (w 0x1564162811f0b16 0x1405083ec8133 0x235446c84d1046a 0xd4426b89c30c96)) (q (w 0xef41608573057a 0x268c2d38111076e 0x2400a81fb00d6 0x16641ec85230c46) (w 0x1cac37580990b36 0xb143e4825f102e 0x16e42be80730f3e 0x562ac82c70f0e))) (q (q (w 0x57c00481ff1571 0x1fca04cc2ff05fa 0x1d2c04c81ef086e 0x16e4162817f1346) (w 0x41459b8096823f 0x5b43f28069023e 0x16e403987991006 0x15f4162858b0f86)) (q (w 0xdbc00540698ab2 0x1e6440185b9162a 0x5b440185250282 0x1e6416287c304be) (w 0x1e042be85b900e6 0x1a42ac82c70b16 0x17d458a81408017 0x1f0c29280690016)))))) (q (q (q (q (q (w 0x162c40187810f32 0x1cc0b682c5058e 0x2e2be85b90ab2 0x17d458a89cf0ed9) (w 0x1a62ac82c70f0e 0x83c0ca825f02c1 0x2c541b7822e823f 0x1a4082811f0eda)) (q (w 0x1f2412f85b902da 0xb1c3c3857d058a 0x2c5430a40698ab2 0x1cc3cf80690fd6) (w 0x15f440b85b90ab2 0x26400a40698016 0x1db4034817f1346 0xb1c3c3816d023e))) (q (q (w 0x1cc3cf82c50f92 0x15f440b85b90ab2 0x11bc4b9400b8016 0x28cc3ea8015841e) (w 0x1d9c3e182c70f02 0xbfc0044069858a 0x166c47381710133 0x1a60e380688283)) (q (w 0x125c08285b902da 0x15f4005814105fa 0x2c243b641578ab2 0x1f2412f822f162a) (w 0x55c2c587870f3e 0xbec17e8497020a 0x5b416282c705aa 0x2c0a0838b0b72)))) (q (q (q (w 0x1f6a0abc5590afa 0x1fe40828a330872 0x253c24b858b0716 0x15f4005814102ae) (w 0x125c08280690ab2 0x5b40a08157129e 0x15642be85b90016 0xce00180328017)) (q (w 0x2e00580231626 0x1a626284c700d5 0x2242082c43d0f59 0x10220a0cab5084a) (w 0x43c42c82270452 0x20ec1b68a43028a 0x5062aa814082af 0x5140ab8571021d))) (q (q (w 0x290c41d836d0282 0x241c254410f8532 0xa6406b810f0ae6 0x1384068842a821f) (w 0x344539406980d2 0x50605c8b5481a3 0x8b20abc0170015 0x2f9425d415f8456)) (q (w 0x58624383ff08d2 0x166c2cc854d092d 0xbfc17e826282db 0xc0c131417182da) (w 0x77410141738e62 0x129425184e48323 0x3820cbc42d0856 0x3c06f40e1801e))))) (q (q (q (q (w 0x3e007811081bf 0x1aa008c0110221 0x8a403540898112 0x6b61fe806a8223) (w 0x1aa049c09300d5 0x36403540af815e 0x1ae083806a81b3 0x6b2083c2270221)) (q (w 0x20e4083411187f6 0x6de10e828a835b 0x2ea0e4c023135d 0x1ac06240bb8802) (w 0x316113860280d7 0x20ba0edc40113dd 0x97c20341eb88c6 0x7de11882be83eb))) (q (q (w 0xc2072c26d01c9 0x8c03940318046 0xf2424789a080e7 0x20bc60a41ff87e6) (w 0x133c0c184ea8453 0x1cc42c0422d89a2 0xd441f8417382e6 0x59614a8164845f)) (q (w 0x8c624980d511a1 0x1982125ca250f75 0x12a40418a43034a 0x9b62c387ba84c7) (w 0xa2e13580170f4d 0x21541a180c70491 0xce40b484150f56 0x133c29b8add03ce)))) (q (q (q (w 0x235432e884d0b66 0x199433586630cde 0x6d408985790b56 0x1e9c246896f0a5e) (w 0x1b2c28f80170f6e 0xa2c11e86910e16 0xa6651285911626 0x2b740b486a70339)) (q (w 0x199433188d5109a 0xc5a0b4c5290af2 0x5a42ee80630252 0x19bc2d9852f05be) (w 0x1edc17282290af2 0x1644589828b047a 0x164c18782990eee 0x1644589851b05be))) (q (q (w 0x4a605b81b480c7 0x19940b4c8d50df1 0x304c3a082830af2 0x289400b87a7036a) (w 0x6762c485911626 0x8ba114c52909c5 0xe541c8864f07de 0x1d742bc80390cd6)) (q (w 0x1e3c2468a71069a 0x2a8c08187b3003a 0x1d043d683ff108e 0x1eac2278be1086a) (w 0x2c4c44685770b12 0x40e1878a250b22 0x8be4ed81230369 0x324056822d0bad)))))))) (q (q (q (q (q (q (q (w 0x32c4368c03062e 0x61c46a884d0b66 0x16ac33286630cde 0x1c2c36584af0af2) (w 0x1eaa056c25f0d22 0x5fc3a085f503b2 0x1d7405687b915de 0x1edc16887770036)) (q (w 0x2b63d681730f1e 0x165c2cc849105aa 0x146c3d381b50226 0x3242ca84ba8193) (w 0xe743a0423d860e 0x1d743d5800703b2 0x1234512801b1496 0x1ddc11e816d0f76))) (q (q (w 0x1edc16881230242 0x6e3d381b50a36 0x67403184750205 0x40e2bc86630cee) (w 0xeb456685230191 0x1eb427880cb0492 0x1eec57e81ef0f66 0xb443bb81870206)) (q (w 0x6d4089870b0d96 0x19ac327865d0b56 0x23542678663109a 0x1edc3d385790cca) (w 0x1ee43c7828b0a36 0xd0c12440c98036 0x79c3d5812f0782 0x12340ce80630a6e)))) (q (q (q (w 0x1e3c38586cb0f76 0x19dc335865d0b56 0x19bc2d98663109a 0x15e433288d5099e) (w 0x732031c7b70f4e 0x10d43d487ad1316 0x199446a81811252 0x1542d582d1113e)) (q (w 0x32416a823f0326 0x21340da811300c6 0xa2c28d85790cc6 0x32e3c7801b0f72) (w 0x32c3d5822f0159 0xa2c03180c905aa 0x146c3c7801b0f72 0x6e3d381b50226))) (q (q (w 0x113c3d68aa30e81 0x28940ce87ab086a 0x18e00d81730f76 0x5843d584370f59) (w 0x1ee451a85c50e82 0x5cc3dd8a2500c6 0x6e2c180170036 0xc82031c50513c1)) (q (w 0x1d72056c15d0522 0x28d43c78927023e 0x12bc3d980250496 0xe1c3a040258f6e) (w 0x1ec2064c7a9089a 0x16e406440cb8036 0x24044af40c98f56 0x40e3d5801b0f62))))) (q (q (q (q (w 0x16e43d380250c11 0x963bb801b0f62 0x40c012803514b5 0x963d580c90036) (w 0xd63d88a310c11 0x2c1c324828d0f1d 0x1e9c3da85250eba 0x40c46282e88207)) (q (w 0x6c01280350afe 0x3243d985b90f6e 0x1714012c0070496 0x39201ac26d0f5e) (w 0x226c4b9878f032a 0x1d0446d8777113e 0x3263d9875d1462 0x40c07182d10559))) (q (q (w 0x412071c7b70afe 0x15fc08180e30446 0x3243db87b3006a 0x178c46c80b2806b) (w 0x1e3c3bb889f06fa 0x15fc51a890104ba 0x3243d380350e82 0x2e8a01ac0cb0b72)) (q (w 0xd442e87a9162a 0x9601a802506de 0x7fa01ac3650bd9 0x23c50c80c98772) (w 0x23e46d83f7150a 0x10f43d680530435 0x1d043d880250aba 0x14c2dc87b680a7)))) (q (q (q (w 0x240400d857f00a2 0x16e400a87b680a3 0xe743ae80510eee 0x1ec43d387a9004a) (w 0x945198a310036 0x114c51987a8802b 0x543a080250f62 0x1eaa00ac0150bea)) (q (w 0x13ec3d88015171a 0x56012857b0036 0x94a012c15d0525 0x4ec00840518e12) (w 0x4ec0074011973a 0x14ec30540118022 0xbb4177800880a7 0x15bc41e84a88197))) (q (q (w 0x35406880c081c7 0x306071842b084e 0x22068c0e30855 0x13ca072c48f0926) (w 0x18fc06c8251098a 0x41624b85968207 0xd1c558411f82ce 0x2bc07b412186ba)) (q (w 0x4ee0c2855a825f 0x24da0b0c4930dc9 0x24dc2ed4195891e 0x12448b41cd8546) (w 0x1c401c892f033e 0x2642cd419f842a 0x76626280d88133 0x2a0f3c5890029)))))) (q (q (q (q (q (w 0x2bbc005416d82da 0x163c0b8801a8437 0x125c43f41718016 0x88e17982f50012) (w 0x2ae42b1837f0011 0x165c17e8496845f 0x23ec023423d8b32 0x1d6c37f86bf0482)) (q (w 0x5c43c0423f8eb2 0x22411f8023139e 0x278c061826901c2 0xe141c4841701ea) (w 0x44c0ac81230982 0x8f400a8023036a 0x124416a825d0af6 0x2417982ad0b2e))) (q (q (w 0x8bc2cc85631572 0x386005857f10ba 0x15ec10d85b90a19 0x2144195415981c2) (w 0x163c2f7423f8b3a 0x1f52124c31d0046 0x54011824902e2 0x140c0bf823f0922)) (q (w 0x8bc10d823d02b2 0x5b20acc0e10af6 0x564153850d0446 0x3842bf857b0436) (w 0x8c168855881c3 0x2a070c23d01c2 0x2a0acc4970a9a 0x80413f80090a96)))) (q (q (q (w 0x3840ac80e10b36 0x56629688f681c3 0x2d920b6c4910975 0x32454241718986) (w 0x3264ed80f10982 0x3c619b848f0751 0x222c32385fb06b1 0x1e343b981850fe2)) (q (w 0x5fe58a80e10fc2 0xdac2138a2901e1 0xcc1a7814d16ca 0x1a4064817f03ce) (w 0xdc2bd857f070e 0x3141314033895e 0xce4808032806f 0x24c2ba4069811e))) (q (q (w 0xe9c02c84e10102 0xcc542832914fa 0x1a62bd806907ee 0x5844a685471509) (w 0xcc4ed80691136 0x7fa034c57b07ee 0x276c4a684c115da 0x124c44d8033150a)) (q (w 0x23e1fb8069084e 0x124c047897513b5 0xcc03484270856 0x115c3bd403387ee) (w 0x1cf422a8783006a 0x1e043bf81d10f16 0x1e34364877880d3 0x23e3ba873d0046))))) (q (q (q (q (w 0x23c302866f0bbd 0x1de43ac878100d2 0x2514034c1d10f16 0x23c1088912811f) (w 0x110c3bf406980d2 0x26624b8098811f 0x32611e854f0aa2 0x1e2c39e8069011d)) (q (w 0x2dd43ba406983a2 0x5fe0a6868481e3 0x5fa0f3c44f0f15 0x276c047417f8d46) (w 0x1df40bf82d30246 0x1de435680f103ce 0x1a43c2873d0eea 0x1a63ac81d10f16))) (q (q (w 0x29142f9848f0011 0x2472047c0d702c2 0x255440e40f189fe 0x201c293880482ff) (w 0x1d403884ac83a3 0xe001800680e3 0x384517814d0035 0xc1d941e78016)) (q (w 0x7fe519800b029a 0x1dc29185491675 0x1de19c87e103ba 0x51c07a812305a5) (w 0x123445083130186 0xf143ab8a350f4a 0x236445c884d0c1a 0x9cc36285f70be2)))) (q (q (q (w 0x1f3c3c6820f030a 0x53400b82d1002a 0x7fc3f08773007e 0x16e4413403f8016) (w 0x4a4208403f807e 0x3ca0ffc3fb0253 0x2e7c12a40f38816 0xfe42be4211974a)) (q (w 0x18cc00287f08437 0x23642be82350142 0x1a4c2d586650672 0x1cdc37b82770af2) (w 0xb1c3c640058a22 0x1641487cf000a 0x16002814d1045 0x28451789990c65))) (q (q (w 0x199446a88d9046a 0x2e4c5fe87f10af2 0x1eec41488150f1a 0xb442c14223800a) (w 0x161118005047f 0x16642cb82f3092d 0x92608884108447 0xfc3f8885d0471)) (q (w 0xdbc01f4239902a 0x58c01f42398472 0x1dc3ff41638472 0x2cfc2e58aa50012) (w 0xfe400583b51722 0x58c0f3816317d2 0xfc15585a280ef 0x15fc03b87f10fc2))))))) (q (w 0x1c5a01fc03f10ba 0x1de225843f0586 0x58e38b80b90df5 0x1c5a0f3c443086a) (w 0x12a41fd871b086a 0x231c10c42398026 0x24b8af2 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696116740),(1,16711991515),(2,1144050659827908734),(3,136904634491092),(4,13825851550),(5,2040042),(6,8892344063958369771673),(7,981874339568910491),(8,119857237680279),(10,16711630906),(11,1925313),(12,14647093112288856678418),(13,15101018170),(14,136355080093915),(15,1148547113099509926),(16,66524144902180),(17,2089179),(18,8892344059559786389657),(23,140202833797295),(24,631420452360492119442897518771),(25,9187559536327413899464),(26,1040455223679312073),(27,68010010282037535082619033),(29,1117019715409453208),(30,13423018121),(31,17047691390),(35,107597534130900701794140166),(36,968380583385440407),(37,14698586305),(39,233653805047855),(40,70126220951325229083672742),(41,1148550411634352315),(42,131954281799857),(43,14295908539),(45,1671324),(49,9408924959464767217833),(50,11437553318590417379366),(51,7859128224800700661913),(52,7084369478403971285044),(53,8633950029289935356063),(54,115461271192207011437330494),(55,1148531717319377078),(56,1144036915530088623),(57,9408920470160737263799),(59,116006597500945),(64,810737553594581141),(65,968374537346662553),(66,1148520721666203814),(67,124259244089522),(68,13020446739),(71,557138005300484247459917537433),(72,113811936993429),(73,106664641708181),(74,136353804779672),(75,1121516165324816456),(76,1148541613863559342),(77,140203706294487),(78,140202632290491),(79,2089281327771555914135819929124868),(86,8301904132363267735705),(87,959373384130699413),(88,959373384130732181),(89,1387144423049437220),(90,8301940156211544694937),(93,1044962122244219075),(94,11364176239688241856565),(95,574473698252265855907775398024),(96,8560329699925943459993),(98,7932928714643200041113),(100,140203236532411),(101,113262651236535),(102,10256777031044749778965),(103,873798943896707223),(104,8560329699925943459990),(108,968380584794800279),(110,71032620118606270661353630),(111,963859941059395735),(112,17114800353),(113,8560329699926816112809),(114,123710025162926),(115,77077839584549566758142111),(116,7010587004609114611861),(117,9372022455321329320094),(120,69822882502625414641688712),(121,15384967401379606208553),(129,71939609631215274062962839),(130,140203706294446),(131,13020618931),(132,4686017990756586233911),(133,140203907621047),(134,1148531167496429742),(135,1121523315238166681),(136,14295916706),(139,15827720764002645786644),(140,4464607518426269229111),(141,128657222787158),(142,8560329705973794463902),(143,1148550412104376507),(144,70125630596977421876273305),(148,129206912172185),(151,64382458059931005006037128),(152,129660762420795607546544150),(153,7010587002960048496790),(154,128657491222618),(157,16926990855166239285886984),(158,954868682239696960),(159,122608030015637),(160,959367338091905177),(164,113262516822174),(166,1925307),(169,1148549312122773662),(171,2040001),(172,118478899786350502980222982),(175,13020651699),(176,1013428127752708255),(177,815233451807670289),(178,554662125111192489521459830937),(179,140203907309743),(180,27986190549),(181,1342130966160039973),(182,140202833797280),(183,70124339158242581575680136),(184,8671010164369006280891),(185,140203504967863),(187,1071983719001669795),(188,9150269673678358126647),(190,72846340749794557503545480),(191,9371999958209550753903),(196,88255385108873683681992741),(198,136354475966616),(199,12080947362),(200,71939757092571824734462118),(202,1013428127954231497),(203,9408911463510231793814),(204,11437445232199427612719),(205,10846928735012546469922),(206,117110471647353),(207,40047537165146781218752798092462203033),(208,5172608730274814856774245351186568),(209,8523413693780588830883),(211,77077802691061419875950755),(214,1040442027123564713),(217,15772377301),(218,1925276),(219,968378385771700377),(224,89464679908407982143356936),(225,1333096278779002897),(226,1148549312391405783),(227,16711999657),(228,9408852905719825391799),(229,1148544913472184495),(230,77076954059766487835852953),(231,1144037464077222009),(232,8855491117548680634458),(234,1008922876978339894),(235,66524212011028),(236,8523418197379008184471),(237,122060220735683),(239,71032730672951778725888163),(240,8670929088578986623156),(241,792376528217839109524144103450),(242,132506252320928),(243,815233454291214353),(244,1396146674501689375),(245,58035449914994360276951097),(246,1396176911138742319),(247,140202833797310),(250,2398342472200383365140),(251,864783495552475156),(255,129206912049305),(259,1974465),(261,1671361),(262,18776927656597554358921924727409786884),(264,69823066997088299727077529),(265,15101173920),(267,1974428),(268,175926222979089),(269,139653681946835),(272,13020602547),(273,140203706294465),(276,63476924878059469701095522684021178423),(278,7971868403562968216850007182065668),(279,140203706294455),(280,8523409190180961378457),(281,169328549208099),(283,8523413693780588945577),(284,116011563950097),(286,140203706294459),(287,1523893),(291,14093884491595690663998),(292,14295515284),(293,66524816015377),(295,864790095777169465),(308,963877534856102039),(312,864791194214801465),(323,927847638929694901),(333,8781690621113876734121),(334,170436516577287),(337,140202699579566),(338,77077581330124838779936937),(340,12885426235),(343,96725429056287803458363437),(345,140201558532283),(349,11806353092076257083421),(353,117112149319766),(357,13691789493),(360,1925301),(364,8043645209528924586047),(368,15101313211),(369,579387977797812130688010534940),(372,1080992566315794612),(387,1144019871287689398),(388,139653681774656),(402,12027664488512367419461),(406,117655865040903),(408,70126184003808730751205512),(410,15034171488),(418,12027664488512367419458),(421,112163609419970),(425,1085496718383702182),(427,1116998272919437369),(436,1333164457022914577),(439,136903627808937),(440,1035941177416278210),(441,132507192058014),(443,614090803521164627243542315144),(449,111225344864155834132070433),(455,1612350795918270511),(457,14295793843),(460,1144031967324389497),(462,136904701190297),(463,71032730776550515221758147),(471,23891517517),(472,15495679397067374542916),(474,13624737989),(483,17047437498),(495,1657386792662081613),(496,15705260159),(497,12396644407632502292552),(506,968389381894693023),(514,105565599391808),(521,544996034964029478),(525,1076489519061647518),(562,878300893853974677),(565,140202833797328),(575,1071985916682657955),(578,8043645207329901330495),(582,1144019870952112191),(587,140202833862830),(590,119859250716762),(591,819747499278868537),(592,117112082505881),(595,122609372487854),(596,14430134434),(597,72846303932862655343345815),(600,8456454161),(604,1013431975908974745),(620,117107921461334),(623,71939757254718455763452074),(627,116560715538516),(628,8671010170416655884454),(630,1053965472335077482),(632,1657521483037859919),(640,1878047777616207908),(649,7933045818130861318297),(650,123709018349721),(651,81921736900661),(665,1080992568865448047),(666,11437373174605591011353),(668,140203773485214),(670,69823546725029154662031513),(692,959382177471463477),(694,8301994212603360493704),(702,17047568602),(705,1917114),(720,14499483139698522718212),(722,14499438098204019703812),(723,1671355),(724,14794631044877875544068),(725,8120631332),(726,3448868),(727,19932323896),(728,3514709),(729,3547457),(730,544992184458739750),(731,1657386792662081615),(732,2040049),(733,14610163604140780027908),(734,3514711),(735,14942204997467551956996),(736,3383643),(737,14351918195407746891782),(739,14610172612439680614406),(740,3416379),(742,3252503),(745,614082944839254345500363096233),(746,3219749),(748,3350823),(751,206716306726953),(754,9408924972110828871846),(755,3547433),(761,869295345141883030),(766,20871847992),(768,3449143),(770,3547447),(777,1044962120432017571),(781,14462634706242028232770),(782,3252551),(784,3481929),(789,113261375897751),(790,3383639),(791,188573156950054),(796,3514721),(799,1071983718196240547),(800,3449189),(807,3481959),(814,3481969),(815,569483248557709473859642834972),(816,8302039254095380144290),(819,3449209),(820,7416419872882147139732),(825,11437274093764252966934),(827,3383679),(831,1671349),(833,1614011),(836,11437274093764252966950),(838,1013432526134689918),(841,8120729656),(845,140202632290463),(849,1974459),(850,544997684701306921),(851,8120606761),(852,139653681676340),(855,70126184003807081819349128),(857,117112082702489),(866,169329153187881),(868,11437553330685716389913),(872,117112082866371),(874,136354475983000),(898,15237402452140289875993),(900,574474002033287802400930152614),(902,7859218298442515480729),(908,8855513644349823500479),(912,981897980142665818),(916,855785096552456355),(922,855784546662473897),(1045,136354475983060),(1048,123159665246329),(1050,864791195288543289),(1051,1116998272918429749),(1053,968389381894627481),(1055,15033172059),(1056,14462598659850004201478),(1059,1040453574143393993),(1061,7010605019008228155546),(1062,3383607),(1063,1697891148137685030),(1065,140202632339607),(1070,16711753897),(1071,9150593984537703260316),(1072,129208120131762),(1075,9150593988936488075462),(1076,16711590057),(1081,2941239),(1082,111232982469233089934983216),(1085,14295908421),(1086,7084410014100092207255),(1089,11437274092115052650534),(1097,819747495520706613),(1098,118211795796118),(1099,8523413693780588830886),(1100,1040449725718405270),(1102,3088681),(1105,1697919189308276784),(1108,2924853),(1111,1148541614467752086),(1115,140203907670206),(1116,3481897),(1117,202324166189166),(1118,207265324654630),(1119,869297544701878422),(1123,3088705),(1124,1035941177416278213),(1125,124258908332215),(1127,117112082899145),(1128,1040453574143320214),(1130,3416421),(1132,3416373),(1135,16711606453),(1137,16712081639),(1142,1612358493171146822),(1144,2916357),(1146,1612349146651091017),(1148,1013431975909269657),(1152,16711590041),(1154,1013428127551529110),(1156,1071983720075411495),(1157,8191322747112879743129),(1159,102266661724212),(1161,128654940790836),(1164,8892375605649106927791),(1174,8781690634857973596329),(1176,1387175210046103588),(1177,96717644530285399425548319),(1178,23891451981),(1179,999917329072120009),(1181,11437274092115052650518),(1183,927846539149631651),(1187,196828622020711),(1188,1657386792661819433),(1189,9371950397727291424942),(1192,1148544913472209071),(1194,1144042955796766823),(1195,1612349146650828835),(1197,8302003213204337139848),(1198,3456780219553411529659257967419328784758784004),(1207,14093884489946221781047),(1212,968391031162069145),(1213,17114316911),(1215,112712828272820),(1222,8301940162808614428822),(1224,968391030020972665),(1225,206716306726965),(1226,1396198901773959223),(1233,16108044445),(1234,7932955736241568293017),(1238,9408879931715770310831),(1240,128657222492246),(1246,16175030485),(1249,60480052314180),(1250,128656686538949),(1251,495452589698654276),(1259,8523251547150365376681),(1261,14430150804),(1263,16712081577),(1264,9408924972659376513193),(1269,128657088274516),(1272,1013431975708008608),(1273,123159531028601),(1274,128657088569428),(1275,118211795656857),(1277,1071985919434211494),(1278,16711688361),(1280,11806353092076257058841),(1286,1148544913472151727),(1287,68010010358604226440372377),(1288,1035950524204638402),(1290,14631256171),(1292,1013424278253830296),(1294,2292152470062705267505270049783812),(1298,14631256191),(1299,864790095776915513),(1301,117111679819925),(1304,16711688345),(1305,16711999689),(1306,16711606425),(1307,136352394838122),(1309,11806425149670294986793),(1311,7932955736791659724953),(1312,11806461204855794417705),(1313,999917328870596761),(1314,999917329071923353),(1318,128657827389637),(1319,8523224525002509721750),(1321,1387155418232823837),(1323,233653804859440),(1326,1148549312122437783),(1331,9408668240540568248486),(1332,8781690628810659405990),(1334,1144050659828088958),(1336,544992183921860649),(1338,98966449619093),(1339,11437229046221966090262),(1340,1333096279584350215),(1343,129206710624419),(1344,105563922088088),(1346,14430150852),(1347,7859258839086237180056),(1348,77077544364569200577241246),(1350,1116998264529788969),(1352,1080980466922553441),(1353,1040435979809628329),(1355,1333096279584350225),(1356,202317723713553),(1359,8781690634858913095846),(1360,123709957873817),(1367,67103316047930951925514398),(1369,9408915964910835785879),(1371,1148544913002586302),(1374,15033426016),(1379,23892500690),(1381,24764162104),(1382,544997684701429816),(1386,7932969250889076621465),(1388,139653681234011),(1391,23891189805),(1392,1008928924963709084),(1395,8523395679382683369625),(1399,140203505017057),(1400,10920765254751643549704),(1402,139653681938516),(1414,136354475983048),(1416,89464679908407982143356964),(1418,16711491737),(1422,131957099847792),(1423,9371810780636922191940),(1424,1693459025222631545),(1428,1053958874460004458),(1432,117661166936149),(1438,9371765743541136859193),(1440,1144030867007455301),(1444,139654621249656),(1448,9371756706654732091412),(1449,206716306726967),(1461,1008916280177008698),(1475,128655075303478),(1481,9371810779537410564153),(1486,106663500800151),(1499,68613550850134814577860757),(1501,954862088324022309),(1507,1053965471529771114),(1508,13245154092179591176217),(1516,120410818912409),(1518,963886881375723584),(1519,116560715833428),(1523,1053941280126525561),(1525,24025817095),(1528,1441187619047669777),(1529,83571004678161),(1533,1144037459111125017),(1535,1144024264971591765),(1537,11437526295343385714710),(1541,594278926303858354391889772680),(1547,131957166956656),(1548,1008922877649428544),(1550,123159530381337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2125925 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236400b86c50e1d 0x6e438183690bc6 0x27dc38d425185a2 0x9b6166870284c7) (w 0x944140827b0e1e 0x28d4449870284ff 0x5c168870f049e 0x6e4128827f0e66)) (q (w 0x9ec2d78a96849f 0x295c33542518e66 0x22740e1427f8af2 0xa2e13d81c38af2) (w 0x10ec38b82630df5 0x1c8c131c44708aa 0xb34125870e851b 0x112c22b81628523))) (q (q (w 0x1c6c507871282c7 0x98c39181e702c6 0x1c1c38786fb0476 0x9741378281050a) (w 0x2c39941638522 0x2a0b1c24f02c6 0x1c0c128823b849e 0x1cda0b1c16304a3)) (q (w 0xb3438742638b0a 0x58c0c081c30502 0x1c0a0e1c23b0e66 0x58c0c081c30516) (w 0x160a0b1c23b0e66 0x9440b1824f043e 0x70e2c3873682c7 0x1c2a10fc5870e3d)))) (q (q (q (w 0x162c171423b8b12 0x9465658a98849f 0xd1c1c9428b8a52 0xd2402d4291820e) (w 0xe5427f8a108527 0x16c4f883eb0ada 0xa4c20742998526 0xe40ae80fb016e)) (q (w 0xa6411c81630dfe 0xe40ae80fb016e 0x10fc37d87170e26 0x106407dc443086a) (w 0x8e612e81630dfe 0x1c5c16582c3119d 0x8e413e844f0e06 0x1bec01c895a8527))) (q (q (w 0x1c6c0b186ff0526 0x99413642938472 0x1c0a136c2930e0e 0x23c38382650d66) (w 0x115c22586fb0e2e 0x1c6c136871300ee 0x1de0b186ff0472 0x1c5c033818b0491)) (q (w 0xdc38d843503ce 0x1bec3838703043a 0x1c3c141826b04ee 0x9740b186ff00ee) (w 0x19c0c58110806f 0x1de11d873680cf 0x4ba0c5c0370519 0x12a441d803906ba))))) (q (q (q (q (w 0x1c4c38b80d7018a 0x10ec22884470e36 0x9f413286fb0e0e 0x58c37f818b0e06) (w 0xde01b872304ba 0x1042097c0670d65 0xf54065418b8142 0x35c4d28895148a)) (q (w 0x111c38d871717e6 0x79e0b186ff0876 0x1de17382f100ed 0x19842278aaf0e2d) (w 0x1ca437d80db034a 0x1bfc4d2825504a6 0x3ec38d423982c6 0x79c39180770472))) (q (q (w 0x1de0b186ff051e 0x10fc38b82910e25 0x17cc33040fb886a 0xa3c06b890b15aa) (w 0x1c5c368871283cf 0x8e637d844f08ae 0x1bfc07d81e70e35 0x41c11c822702c6)) (q (w 0x23c38b40fb8ae6 0x1c4c21f844b0e36 0x1bfc07d824d131a 0x15cc083823902c6) (w 0x1c6c2898712811f 0x23c391843b08a2 0x1dc08385730472 0x23e2c682e280ef)))) (q (q (q (w 0x92a07dc18b0469 0x1de03b870f006e 0x15e20c5c0370af1 0x2fc20f3c5291146) (w 0xa2a113cb53118e 0xdc1134239806e 0x1c3c113c0770e0e 0x92e22587168493)) (q (w 0x2a64294858f0961 0xdc2bc866b0cba 0x93410b872e849b 0xb143854217859e) (w 0x1fc13f4217842e 0x1cbc126c03700fa 0x59c2a0809884db 0x146c0474099823e))) (q (q (w 0x10402180990e16 0x18402f805d008a 0xb7c113408f84da 0x1c1c0478737023f) (w 0x1c1a047c70f00ee 0x5ba08fc077023e 0x8542a18203053e 0xe409081cd033e)) (q (w 0x10ec37d871b0586 0xb54223871708aa 0x1ec33785b30632 0x9b4282803700fa) (w 0x47c39b81630dfe 0x85c387808f0e46 0x2784082408f8316 0x98c1f784ff0a76)))))) (q (q (q (q (q (w 0x1c9c27f835305c6 0x1740b186ff011e 0x184022805f0082 0xdc12841058086) (w 0x416082826c823f 0xfd439b806b0475 0x47c39783730a76 0x130c26384c50a46)) (q (w 0x225c53483650ade 0x414391843b0e36 0x58c37f808f0e4e 0x1ac228871280d7) (w 0x1ac21f8712811f 0x486243821e820b 0xb5c39b80990e15 0x1bfc012870f05be))) (q (q (w 0x1cda012c2d502c6 0x1c1c16a82df03de 0x79c39b416780ee 0x59c387815d02da) (w 0x1f403f80250e5e 0x1c8c03b8707006e 0x197c082871b011e 0x10c0308041008a)) (q (w 0x115c37d805d00be 0x82a012c06b0e26 0x1cdc11c872f03ca 0x1c8c0ae816d02ba) (w 0x197c082871b011e 0x10c0308041008a 0x115c37d805d00be 0x94124806b0e26)))) (q (q (q (w 0x10a40908736804b 0x183c3008995115e 0xdc03e807b0632 0x2b9a03ec0770e0e) (w 0x1cdc38584910396 0xb0c03e82df05ae 0x92c38d80770e0e 0x23c391806b0e26)) (q (w 0x1bea03bc025020a 0x1c4c387807708ae 0x115c389407780d6 0x92c389407d80d6) (w 0x21ec1bd412180d6 0x1ac389807900fe 0x3041a881210586 0x1f437d81630dfe))) (q (q (w 0x188401281050e36 0x1caa035c18b0cd6 0x47c39b8527002e 0x1ac27c872f02da) (w 0x1dc03e86fb02ba 0x1c8c082871b004a 0x960b186ff011e 0x1ae126851b0e5d)) (q (w 0xbac32f897b0825 0x940c9803700a6 0x17402f80610082 0x9639b8043008a) (w 0x9438780370431 0x1ac2c1866f0b66 0xdc2bc824d0e5e 0x10403582e30b0a))))) (q (q (q (q (w 0x11402e805f00c2 0x71c39940258086 0xde0b186ff004a 0x1bfc01289fd0e65) (w 0x15fc399405382c6 0x534127406b804a 0x2a438f81f50e16 0x1c1c1b78717000e)) (q (w 0xaac14b87030df6 0x14c387806b0542 0x1ccc0b186ff00f6 0x1040228037004a) (w 0x17402f804300c2 0x1c7c07081c28083 0x943998037000e 0x1c2188722800f))) (q (q (w 0x1e02087170e36 0x1bfa01bc43d0e45 0x943998163162a 0x1cdc07080368087) (w 0x1ccc02186fb0b0e 0xde020871b004a 0xdc38f81b30015 0x1e0128733000e)) (q (w 0x22da012c2a315cd 0xde27b891903e6 0x88410e826901ed 0x4bc01c829f02aa) (w 0x1b3a020c0b90e1a 0x1afc1f788f90bbe 0x107423a80410a16 0x194432785bd0cd6)))) (q (q (q (w 0x1b5c37186bb09b6 0x10d421d84430da6 0xac014802d087e 0x10626a85770832) (w 0x11d44c98aa10d9d 0x193c2de866b083a 0x1b8c35d84db0ca2 0x104361843b0886)) (q (w 0x1060158029005a 0x9e43678a310d75 0x9c35f8af114f2 0x10e436940438056) (w 0x1b7c241841c808b 0x1b8c07086f70006 0x179c0218507008a 0x136c32886530b7a))) (q (q (w 0x13540158029005a 0x2a022c0410de6 0x1b0c02086f305a2 0x10e43714041808a) (w 0xa4016841c808b 0x1762dc86ee80a7 0x1b0a001c4d50005 0x10d436b405f84ee)) (q (w 0x18600186f3137a 0xcb432581690dad 0x184377852909ba 0x1bdc20c802b005a) (w 0xe00186f30046 0x103c20b80ef0661 0x11d426783390976 0x194446a85bd083a))))))) (q (q (q (q (q (q (w 0x1b8c35d8beb0c96 0x10fc21d84430da6 0xa4016832d0dae 0x106020841909aa) (w 0x11dc01f80e10dc5 0x18bc20e40618906 0xb402086f300c2 0xc36f802b0052)) (q (w 0x1062c486ca8007 0x186015802d0b69 0x1b8a035c4470dc5 0xd9c22a8427091e) (w 0x36c00484a901b2 0x1b6c12a87350e52 0x1de144821d0006 0xa1c2da82830d9d))) (q (q (w 0x1b8c36986d7032a 0xb422a8457089e 0x1dc00186db0056 0x1b0c13e806080ef) (w 0x16d203bc6bb00ee 0x1aec03b86bf050a 0x17a03bc02b005a 0x32c0a486cf0106)) (q (w 0x2b540f880ac80bf 0x2402f81b703d6 0x1e600186db01ae 0x3e425f83810859) (w 0x241403c81550926 0x97400186db01ae 0x28fc0a2805e80f7 0x25e41ae8361020e)))) (q (q (q (w 0x1b8c22386d7148a 0x1b6c030825d00f6 0x16d202fc0770006 0x29140b0848f00f2) (w 0x112c37186d70586 0xb402f86d308a2 0xc36d80770056 0xb614a80c48007)) (q (w 0x1b3a02fc48f1485 0x99413586c3059a 0xe00186c700c2 0x1bca030c58b0dd5) (w 0x163c36540038006 0x1e6014824280ef 0x1814015802914ed 0x1ee00189010d76))) (q (q (w 0x1afc03d88df0d8d 0xc3618beb0ca6 0x1ee00186c310d2 0xa7203ec57f0005) (w 0xc03e825d052e 0x10c5f586530c0a 0x2fac32985e700f6 0x98409d40038006)) (q (w 0x1b1c361839d0d7e 0x9c014810f1202 0x10e00186e70056 0x1b8a03dc44d0dad) (w 0x1b4c471803308a6 0x1aec00186e71466 0x10c35d807b0086 0xc3738a330da6))))) (q (q (q (q (w 0x1b6c21986d68087 0x384022407b8086 0x1b7a022c0430db6 0x14c36d407d8b0e) (w 0x1b1a029c62d0086 0x2f643618065146a 0x213402984830dbe 0x1b3c02286f70056)) (q (w 0x110435d807b1462 0x1b1a022c0430db6 0x99c0c086c30282 0x17840e081bd04e6) (w 0x1b3c35f820f008a 0x110435d8a31073a 0xac013807b00ba 0x10c36d80030dce))) (q (q (w 0xc51986e68087 0x1bca021c0430da6 0x11636b8043086a 0x14e27f83650181) (w 0xd9427f80e3108d 0x17422586d280bb 0x1bcc00186e70922 0x11436d86d70086)) (q (w 0x10c22386f280cb 0x194371807b8dae 0x10c22586f280cb 0x36c544407f8dae) (w 0x211c4688a0d0952 0x1fc369806b0922 0x10c37980030dce 0x1ae02286db0dae)))) (q (q (q (w 0x213412282d503dd 0x9bc01580290cc6 0x1b8c2bc80430de6 0x9bc02286db00f6) (w 0x19435f806b0d8e 0x1e2014c0430de6 0x1160158663109a 0x12a4217849900f9)) (q (w 0x1bbc1b9863f0206 0x1b3c00481c106da 0x9c17382f705f2 0x19600186e70056) (w 0x1b9c03281b70075 0xa437b80430006 0x114363866b1172 0xee01486f70082))) (q (q (w 0x22e401d8a790d85 0x10c37985790cd6 0x1b3c29e807c8077 0xa0436386bb0d86) (w 0xec137828504f6 0x10c37980030dce 0x1bcc19680290dee 0xcb2014c6d70086)) (q (w 0x1b9c22586d300a6 0x1b5c02186f30006 0x762014c0290d7e 0x113c35d403b8c26) (w 0x10c37986d70052 0xd9401d88968053 0x13fc0d480291132 0x1baa01dc0030dce)))))) (q (q (q (q (q (w 0x6a427784c30b0a 0x11600186e709fe 0x293c14a84430d75 0x1b9c0d680430de6) (w 0x19601d86db0006 0x1b6c02184430de5 0x33c263870880d7 0x1ac35d82950422)) (q (w 0x1141b1835f00ca 0x6a427f81ad0076 0x1b6a01dc0030dce 0x10c37980d7087e) (w 0x11422b86ba808b 0x10c379803b0da6 0x19622b86d2808b 0xee02186f30076))) (q (q (w 0xa5452782250081 0x1b9c022803b0d76 0x6040a0403b8006 0x22e453c81bf0d86) (w 0xac01385790cd6 0x9e01480430de6 0x1afc14084430d76 0xae02186f30076)) (q (w 0xec35f8281004d 0x1aea020c0430de6 0x1bcc020804588aa 0x9c35f40418086) (w 0x1b9c01a807c80f3 0x1e435d80650006 0xac36d80410dc6 0x1bcc01d86bf0502)))) (q (q (q (w 0x72403b402b8086 0x1bdc01186df0052 0x26b401240358056 0xc3738029148a) (w 0x1bcc01a86e3008a 0x9601586f70086 0x1a0c169403580d6 0xee359840f0942)) (q (w 0x13fc15281ad04a5 0x9c35f81a9052a 0x10c379843f0da6 0xac37b80030dce) (w 0xd435d80250db6 0x9e10e812e804b 0xa0413b86bf0d86 0x1bcc01a86bb004a))) (q (q (w 0x682012c0290086 0x1e427f8039052a 0x110c36986bb0bca 0xac37b830f087e) (w 0x10c37982c30ade 0xa40128111035e 0x1aea001c0030dce 0xa0c35f86c300ce)) (q (w 0x15cc001828104ee 0xa402186f3004a 0x9ac2fe829c8007 0x10c37980030d8e) (w 0x5c03086de8007 0xa400186cf0096 0x962c787ba8007 0x106a014c2d107c1))))) (q (q (q (q (w 0xf4426f402b89d2 0x1c04f40358a32 0x10e00385a08083 0x16fa022c0070b75) (w 0x1c2d4404b800e 0x1c00185c280c3 0xc00385c680cb 0xc003884080cf)) (q (w 0x6001800080d7 0x287203bc0030b49 0xc4ae40798006 0xc023407b800e) (w 0x1c1064047800e 0xc116407d8006 0x1c0ac407f800e 0x104c40e40038006))) (q (q (w 0x9943cf40079052 0x1eba041c8210f0e 0x2a12047c781058e 0xc04086409f8692) (w 0x2b602480f48153 0x96a060c4a3126d 0x162401f40c5820e 0x25e22680968197)) (q (w 0x25e04b8b150e95 0x1d2c42e84530fa9 0x12145e440cf962a 0xa9c14b88f50f32) (w 0xfc2bf87f30a52 0x33c40080e10066 0x201c2bd84fd1006 0x2c543ea874b13be)))) (q (q (q (w 0x1f94434878110ba 0x5340054033812e 0x33e01f8a25012f 0x16b4307865b10e9) (w 0x19fc3c0818504e6 0x1f0c10780cf0a3a 0x201c019876702ae 0x1f92005c00b0b72)) (q (w 0xa543344033888e 0xd241f28394819f 0x136206dc03900b6 0x15dc36a882b016e) (w 0x3842bb885e81c3 0xb0c20740e19062 0x38607085771056 0x38421d8abd14d9))) (q (q (w 0x8c19a40e38aee 0x386070843b01c6 0x15b411e81531421 0x145405c80ef05a6) (w 0x12dc09c812300b6 0x2a0416680808173 0x103c1fd81110172 0xeec25b8139077a)) (q (w 0x2e6091805b0426 0x186a071c367073d 0x135c4ab84f100ee 0x522077c64b0cb2) (w 0x3cc26940f5828a 0x3de4d682a281e7 0x34e0aa80d301f1 0x59407cc02d0951)))))))) (q (q (q (q (q (q (q (w 0x1140458018820b 0x21341578c031402 0x8d433785b30cc6 0x66135866511b2) (w 0x11618a812b0635 0x213416e81e9062d 0x43633785b30cc6 0x16a087c21d10c1)) (q (w 0x103c20883490162 0x12a421740b18222 0x48611581de823f 0x160a095c4350fc9) (w 0x5cc2c1412f8a36 0x2c4c988088273 0x201c15a812e8277 0x1d2c0678798825f))) (q (q (w 0x1f5404580a31276 0x133c19d833f0002 0x1a7c2f585e90096 0x2c40480a104ee) (w 0x18419d84ce8097 0x4042e785d10002 0x5ac15b8127011a 0x45434f81830096)) (q (w 0x1d9c104858d028e 0xabc18b83151476 0x21342e488d5025e 0x8d433785b30cc6) (w 0x199446c893104ee 0x600588090276 0x12e00584511011 0x236411a80a1019d)))) (q (q (q (w 0x51c005880904ee 0x5cc40081510e96 0x202c16b87990b06 0xad4187800105b2) (w 0x1f5405e813b0cca 0x160c0b988010096 0xb6440582d70f32 0x199446c82b5061e)) (q (w 0x1d2a025c0010276 0x20240708455020a 0x11443ea88010016 0x12c18d820f0ece) (w 0x4bc2c181731002 0x202413b866f0b66 0xb5c3cc813b0016 0xc3c00082d91016))) (q (q (w 0x154424b4001856a 0x5cc11e80730b36 0xb0416480108097 0x18622a874a8023) (w 0x1d9c3cc80270e95 0x2024140826b0506 0x15e440440278016 0x88c2be40738016)) (q (w 0xf64004408b802e 0x12f2046c201028a 0x148c335865d1176 0x28e10388070116) (w 0x28c0ad81b507c1 0x9f4550874a8147 0xb343c080a300e6 0x160a051c00b1012))))) (q (q (q (q (w 0x22c34d8539013a 0x285204ec0a31016 0x125c2a68805058a 0xf1a045c09d0116) (w 0x129a045c08b058a 0x2d4c3e1409d8402 0x28e00588090116 0xf1a05ec67b0cce)) (q (w 0xf82067c5910d46 0x4062c883c7029a 0xefc1aa884d00f5 0x2d4c08c8acd0cc6) (w 0x1e0439a879904d6 0x1a943b3869f0002 0x105a03dc00b1012 0xf6c1a885d30172))) (q (q (w 0x1a4c56681190672 0x23c02582770f32 0x1f543b3807b0f5e 0x1f0c3f9843f0d4a) (w 0x201c00588090116 0x125c2a185511006 0x148c080880b0922 0x1d9a03dc3d9013a)) (q (w 0x200c4fd81a91482 0x16cc2c2806d100a 0x15e4331866f0cee 0x157400588091016) (w 0x1e04013812a813b 0x1f0c005880904ee 0x1ec23a809d0116 0x201a013c08b0f86)))) (q (q (q (w 0x1fcc1ea80270d46 0x394390894b061a 0x51416a808b092e 0x27617b849c804f) (w 0x202c04e86a3060d 0x1fca05cc0270116 0x202405c8491087e 0x29c440141158016)) (q (w 0xfbc03180370ece 0xc043cc81150faa 0xb5400588090172 0x8fc3c04037804e) (w 0x22c3e187af0002 0x137a031c02705fa 0x74440184c3153e 0x2f4036c96f00da))) (q (q (w 0x202c256809d0f32 0x7f40fc803700c6 0xb540a2802700ea 0x1ec23a808b0f86) (w 0x1b40ee81d0804f 0x28c331867712de 0x123c072807b08ea 0x202c04587c305be)) (q (w 0x19bc03940378922 0x64c04786890c0a 0x202c13582df006e 0x1f0c00588090922) (w 0x264a01bc2b50116 0x200c0478529117a 0x2c40481930362 0x4d2031c2b50f86)))))) (q (q (q (q (q (w 0x18c12d801103ba 0x9c01b8799044a 0x22c248880b01ca 0x1244405849d100e) (w 0x1244014880a8023 0x435187ae8053 0x22c3e180290f02 0x7fc05740118022)) (q (w 0x121420887050e96 0x443f988cb0f32 0x1ec261802708fe 0x4ac04585890f5e) (w 0x1cc3318585100a 0x2c40480110fe6 0x1d9c54987808053 0x9ac14082770f32))) (q (q (w 0x9c014800b1012 0x4aa014c08b0f86 0x1ebc402847f0222 0x1fcc03d85890b0a) (w 0x9c00588090022 0x2c21a8808806f 0xa601b802880c7 0x3b414a83cb06ed)) (q (w 0x94c0a180df0c56 0xd4402403784b6 0x1e6401b81750b0a 0x4441fd8a110212) (w 0x15bc2b980630fca 0x22c3e1802700f6 0x10fc3ea859100e2 0x1fcc23a88070a52)))) (q (q (q (w 0x202401488030022 0x11fc05840298016 0xd1c2c28805144a 0x4ac013807b081e) (w 0x443f9843f0faa 0x46014800b1012 0x9e013807b0b31 0x202c06780111016)) (q (w 0x1b440584011804e 0x7fc1a540278222 0xa602c80b7082e 0xd616882c70b05) (w 0x1f0c00082e10f5d 0xd43c080110116 0x4607c8a428003 0x12201bc0410485))) (q (q (w 0x5c402404183b6 0x2002024c2c5142a 0x2c40480010876 0x1244c987c280c7) (w 0x16da024c00b1012 0x2644030406d8a56 0x440080630fe6 0x2004019800b1012)) (q (w 0xce00588090002 0x111c0708a850fc9 0x199446a84cf0672 0x200401987810092) (w 0x600588090002 0x1ee2005c03f1051 0x97c18d4033802a 0x132c090403f80fa))))) (q (q (q (q (w 0x25c2c780148093 0x5406580230002 0x8c0004015812e 0x2c28b89da80c3) (w 0xbdc5db40638f1a 0x144ed868d015e 0x35c46588bf0666 0xfdc1128a4512f2)) (q (w 0x2cf40314071802a 0xfdc00580710d66 0x15e400540638eae 0x1ce1cc800a80e3) (w 0x1ee135884f16a5 0x9c43d181790f99 0x2a4062408b802a 0x27ca047c36106ba))) (q (q (w 0x25e00a818d020a 0x142204ec0150a1d 0x5440d40a3802a 0x2e600a87548163) (w 0x1fba05ec0150f15 0x5441540c5802a 0x33e00a87fc8197 0x209206fc0150fbd)) (q (w 0x543d140ed802a 0x45600a82b081f3 0x1f32090c0151041 0x543584127802a) (w 0x4be00a88128257 0x28da09ac0150ee1 0x54546413b802a 0x50e00a8b0c8283)))) (q (q (q (w 0x2d220a2c01514d9 0x5441b4147802a 0x7600a801c8293 0x2520a8c0150319) (w 0x544334095802a 0x1600a800482a7 0xd5a003c015000d 0x540414157802a)) (q (w 0x20e06b8132802b 0x4820acc5890065 0xa5412b415b8b0a 0xcbc28c415d81ae) (w 0x7e41008571020e 0x3940d2813302ba 0xb42548a431076 0x1544eb413381ae))) (q (q (w 0x38202ac1ad01e2 0x23421740f1820a 0x15c4083836b153e 0x2360d48a4f04b2) (w 0x55c08284510ef5 0xa0c39e8783144e 0x5f425541638ef2 0x6b427f8a4f00aa)) (q (w 0x58e0b180e082cb 0x1d0c51380f102ad 0x3c60b1827704fa 0x1ef20b3c4670001) (w 0x9dc3e280f108a2 0x3d40ae40f182c6 0xe402a40f5934a 0xb4254808c80ab))))))) (q (q (q (q (q (q (w 0xe40b2408d81ae 0x10fc3e0415d8352 0x9f43a1808d02c7 0x55c513877904ba) (w 0xe4069815c811b 0x57404687bc82bb 0x3c4513815704ba 0x2363bc827d0e86)) (q (w 0xb601684a91075 0x16143e780850809 0x289c3e481a504ba 0x162c000408582ae) (w 0xe4c5ee40238046 0x74c00e810082bb 0x299c5c9825303e6 0x69401c808d04ba))) (q (q (w 0x289c3bc827d0e86 0xd1c09e401d82ae 0x7408387c102ba 0x1d0c07880850266) (w 0x55c513877904fa 0x2165c9800a803b 0x2a080cb6b0065 0x2f1c090413d967a)) (q (w 0x5965ee812682bb 0xaa0b4c4c70345 0x1324071402b8986 0x12e04c804a81c7) (w 0x2a04bc0970195 0x15cc0184099963e 0x5ae4f980c48063 0x203fc8f100fd)))) (q (q (q (w 0xffc000416d87f2 0x5d61cd800082df 0x20bcc3a30001 0x121c000417d8742) (w 0x63624480008317 0x20cac4690001 0x11641d2400188da 0x3e22c800e833f)) (q (w 0x592025c2fb0095 0x1d0c5138351005a 0xb60ab877904fa 0x68615486830f4d) (w 0x15b40d08a2b082d 0x289c01c8351005a 0x3c43bc827d0e86 0x5940b68166805b))) (q (q (w 0x1f3a0d0c4190b0e 0x6960d081a3845e 0xf5c1ad83cf1422 0x6be20c83e7071a) (w 0x1840be89551385 0x5f42c381a282fb 0x148c4e1417d87a6 0x1f2c0be8497034a)) (q (w 0x161c0c641a38f8e 0x5f40d187cf0342 0x6bc19c87c70f96 0x34e01c80d30012) (w 0x1f040bec0e50021 0x974016801d01a6 0x289c0ab808d01e2 0x763bc827d0e86))))) (q (q (q (q (w 0xb63a1817d02c5 0x34e00e843f0f79 0x20c09980a90611 0xb403a80d30f82) (w 0x1d0c513815701e2 0x743de877904fa 0xb620c8164803b 0x284401684b901b5)) (q (w 0x341f786af06b6 0x10fc3de85050072 0x9f43a1801d0832 0x3c4513808d0ef2) (w 0x1f242c5818a801b 0x343e081330022 0x55c513827d0e86 0x4d2006c77901e2))) (q (q (w 0x4624f80f904ce 0x243c0a6891300c1 0x27c2d3401d80c2 0x90c52e8908805b) (w 0x2203ac0c301aa 0x2adc2cf895101ce 0x40c08f408381ee 0x153c07b836d034e)) (q (w 0x8c090408d8152 0x2a62c2800a8047 0x34e26384c5015d 0x65206ac15b0015) (w 0x24652689c50122 0x36e0b3813f0001 0x2a609080230151 0x10625480410851)))) (q (q (q (w 0x482041c08d0105 0x162c00a40e78b16 0x560308157002e 0x55c09e8017170d) (w 0x5c0ab4103802a 0x40c132801d0d52 0x55c2c2813a8207 0xca081c13d0206)) (q (w 0x54081411f8b1e 0x40e2c2815c802b 0x19bc2d982bb0031 0x11ec035401984ee) (w 0x4ee0eb800a8243 0x105c1a485a70049 0x4ee0b6813b0142 0x1dca09ec58b02d9))) (q (q (w 0x109a09fc7cf0502 0x5b20abc42910a6 0xeec50c41638b0e 0x5f62c3800a82cb) (w 0x920c6c58715b1 0x24420740258b0e 0x1ffa048c16d01b6 0x10420d0c7bb0a6a)) (q (w 0x1e92048c16d0122 0x6863e787570342 0x276c0c58a750329 0x2a1c00041a382da) (w 0x5b42d383b70d06 0x6860ce81a08003 0x63401a81a30129 0x2fc0fb8068831b)))))) (q (q (q (q (q (w 0x63c4bf81710146 0x48c23280810696 0x28401e8035022a 0x2544ed83f7081e) (w 0x161c0d1403d831a 0xf4005809500d3 0x1a8c2c1403d806a 0xf601e80958a36)) (q (w 0x213401a80010341 0x48c04080268147 0x198c2c380a28103 0x4ec20840a39642) (w 0x54051878d0102 0x1a4a01ec03d006a 0xd45428339002a 0x5b407d403d807a))) (q (q (w 0x1b242ff88d90b0e 0x33a040c0bd0172 0x3e4005808100d2 0xd400a803d024e) (w 0x161c0b68ac6807b 0x26409e887a80d3 0x199446a80691046 0x1a601a80150af2)) (q (w 0xf4014c0290369 0xa40ad406980d2 0xa6034803d0016 0xa4034c8cf0b4d) (w 0x161c048408182c6 0x5b409440818102 0xf601e80810b0e 0xf43c6813b0ad1)))) (q (q (q (w 0xa60148035002a 0x5340ac403d81aa 0xa601e80290016 0x276c05b809f00b5) (w 0x14844d18164807b 0x3c159884a80b7 0x12dc0aa8495092e 0xba44d183bb0426)) (q (w 0x15cc03080350a42 0xa402d803b0222 0x5342c7801a801f 0xa4030800f0077) (w 0x9dc006400f812a 0x16e0428b508053 0x34c4654081833a 0x161c04286928123))) (q (q (w 0xce41da805701b6 0x15e01a8411081e 0x5b4012814d0435 0x161c000402580ae) (w 0x14a44e340018016 0x103c04883390162 0x2c06f80010822 0x3c0ac80cf01da)) (q (w 0x58c01a80250016 0x202000c0250016 0x104401a80690142 0x403481470002) (w 0x15614a8054804b 0x58c3c680850275 0x60128001006a 0x5f401a858700b5))))) (q (q (q (q (w 0x44ed81a30142 0x34c08e4025806a 0x3d401e88c9013a 0x2bc0d580e91486) (w 0x58402f800913b6 0x103c41d8329020e 0x3c000802507ee 0x5cc1744001812a)) (q (w 0x3c000810b0096 0x3e0a18001806a 0x960a680010205 0x940058bfb00c5) (w 0x36a012c00f0002 0x3c4ed8a85076a 0x2a007c587004a 0x3e000800f039e))) (q (q (w 0x400783f70285 0x9600080e0801f 0x58c007c069001d 0x400783f7028a) (w 0x3c0ac819d001f 0x199446c80fa807b 0xd4042878d00e2 0x15c2c7816c80af)) (q (w 0x3e007803d0f76 0x3c012814d0045 0x5342c5815c807b 0xb4000800f00c2) (w 0x21cc0cc402d807a 0xb42c1403d871e 0xdac559842e80af 0x3dc04681070b3e)))) (q (q (q (w 0xf3c0cf405b8106 0x5dc0da851900b2 0x130c2a2806102f6 0x24c4ed405990c2) (w 0x941fb808700b2 0xb400781e10986 0x16a02cc057006a 0x402c80e107ee)) (q (w 0x251c28c4059801e 0x132c2ba817b0062 0x18404f819f07ee 0x1ecc08080270182) (w 0x19ac32780610b1e 0x9402b81e10af2 0x16400080f1001e 0x9a012c02d006a))) (q (q (w 0x1ea407083f714fe 0x942c1883f08a2 0x40078061005a 0x47c00780610b1e) (w 0x60078061005a 0x16140428b410d25 0x459482c70002 0x5bc0b3400f81aa)) (q (w 0x3c2c140258316 0x940ba85a6801f 0x5345ef40278b0e 0x6e2c4801a805b) (w 0x3c0008b310059 0xf8c03e8566805b 0x15e013801a8063 0x1fc2016c00f005a))))))))) (q (q (q (q (q (q (q (w 0xb6000802d17fe 0x31406f8433019d 0xca02cc001005a 0x2c0078589004e) (w 0xc2007c059005a 0x10d44fa402d8c4a 0x41cc80010236 0x1874313403181aa)) (q (w 0xb02019c32507c6 0x2e7406c81fb01d6 0x2ec068829b02be 0x5a427f849301ca) (w 0x56a02cc36500ba 0x17602c805b97ce 0xd140cd85d90c3d 0x23b42788229067a))) (q (q (w 0x13c33b884d099e 0x60c46a865d0c9e 0x104c332866b0cc6 0x1e1c01489930b56) (w 0x27d42c287c9102e 0x16c0dc85330832 0x1741ba8b1d02b6 0x40078031058e)) (q (w 0x135c27880328053 0x193c0bf881d0ac2 0x19ac1a180590cba 0x1a9c2bc86930ee6) (w 0x209c163878d010a 0x1064014800b0fe2 0xdd425780010062 0x2c42014c583001e)))) (q (q (q (w 0xa2018c7631776 0x15409a4033829a 0x1ac49a8042809f 0x50402780b880ab) (w 0x13e09382750292 0x4604580b50021 0x13fc0d481ad00a1 0xcc00d40518986)) (q (w 0x154026802c8067 0xcc039402d80ca 0x614079404d8002 0x134013802880b7) (w 0x17e019882680bb 0x8c4031c44f0ead 0x2c440c984f30056 0x1643c68773030a))) (q (q (w 0x17c1b284c3058e 0x1342bc866b1172 0x43f8800f0052 0xb443c6402b80ba) (w 0x16600087f114a6 0x14ac02c810d0059 0x236446a8375095e 0x1fc435a865d0cca)) (q (w 0xac40e87a5071e 0x15e4335864f00be 0x17400780290002 0x193c32e84f080b3) (w 0x10aa032c5790cd6 0x30c482842d01ba 0xb409282dd0482 0xb1c3c68a5300ca))))) (q (q (q (q (w 0xe3c02c84d706a2 0x17c1ba84af0f4a 0x197433288d911aa 0x198c426866b0c9e) (w 0x1fc435a800f0af2 0x2074014804d0002 0x18a02cc05d0056 0x83c02240658266)) (q (w 0x294c01680650ee6 0x14ac29682c70f1a 0x236446a8375095e 0x16cc335865d0cca) (w 0x1fc435a85790cde 0x24fc2544045903a 0x35c41d890504b6 0x64c1a88063044a))) (q (q (w 0x164022800709ae 0x1743f8802b103a 0x15e4335864f00be 0x3c014804d0002) (w 0x27ea00dc01b000f 0x294c0c4402b86ca 0x434035802d0baa 0x65407e81e309a2)) (q (w 0x14ac2c7816f0316 0x148c0f6802b103a 0x235402f8375095e 0x197433285c911b2) (w 0x1ad433785b30cd6 0x220c0c9848d0fe2 0x1c00d87bb0f4a 0x42bc8663109a)))) (q (q (q (w 0xb60078029009a 0x2344015854901c9 0x10b42c7818a808b 0x11440e84d706a2) (w 0x220c0618193005a 0x19ac32787a51276 0x1342bc8663109a 0x6c3dd800f0052)) (q (w 0x29fc06c402d800e 0x62c012842902f2 0x1eec2c7802582de 0xa4026802d000e) (w 0x9c3d340078036 0x1f3c014804d0b12 0x440da4007800e 0x1c014800f002a))) (q (q (w 0x4fc09987568023 0xa4141801100ae 0x6d2008c007009a 0x340458835016a) (w 0x342c38024801b 0x13400380110f9e 0x2a003c00f0052 0x2b2003c0070066)) (q (w 0x1a8c003400b8072 0x1e003851b0b06 0x2af4223800115e9 0x12006c007000a) (w 0x36006800702b6 0x3e0038abd0009 0x4600780011521 0x64c3d582c70061)))))) (q (q (q (q (q (w 0xd940158589125a 0x130c00380050002 0x19ac45c89f3001a 0x384291826b16a6) (w 0xc200dc001000e 0x64c2548281021e 0x8dc015863f0ec6 0x22e44f984c306ca)) (q (w 0x1d8a012c5230cd6 0x27cc2ef8027846e 0x38400d8795004a 0x4400684c3000e) (w 0x1f41c1401b8002 0x1df41ef82bb007e 0x19bc168865d0b66 0x2d4c12384810cd6))) (q (q (w 0x1a6416f826b0212 0x2524013816a804b 0x3c42bc866b0cba 0x943ca80e1058e) (w 0x14000801b17be 0x3c00684c3000e 0x4600784470022 0x9743b180510f29)) (q (w 0x111c2bc85df16a6 0x4433d866713e6 0x3c00680070002 0x6e168800c8023) (w 0x400884470f7d 0x305c006400f801e 0x1eca008c007000a 0x442948589029a)))) (q (q (q (w 0x1c002800d001e 0x9e5488abc8023 0x542014c47502a5 0x164c16a825b01ae) (w 0x64c1a882250052 0x104c476816f0f2a 0x1fa40708bdf004a 0x198c33b866b0c9e)) (q (w 0x111c07885870af2 0x6c55e8011004e 0x1c002800d001e 0x1c0008c190002) (w 0x51c0a6800c800b 0x146c0064005800a 0x16c3b44005800a 0x1e46a87e70f06))) (q (q (w 0x482006c58b09d9 0x3242c1400f88f2 0x26c2008c00515de 0x11aa00dc9eb086a) (w 0x7bc04d82b3079a 0x1403080010036 0x184000801a804b 0xfbc1b8401b800a)) (q (w 0x4dc2168013097e 0x1c64182887d0952 0x26c017806f02ae 0x9400d849103de) (w 0x18401d8011000a 0x12c09c4011800a 0x2ca008c0050022 0x440114013830e))))) (q (q (q (q (w 0x14030803b000a 0x4400680608023 0x62006c0050002 0x1d40cb40198622) (w 0x6e2a284c306ca 0x22011c06d007d 0x65c1b082b30322 0x1ec10280c30326)) (q (w 0xb7449981310a72 0x12cc2398023024a 0x1841d7845d08b6 0x16cc335865d0cda) (w 0x2d4c33288d50cde 0x12d400c85648013 0x1974021800f0006 0x1e433686390cd6))) (q (q (w 0xd740718c0a801f 0x64c02480890952 0xe430e834509b6 0x19c19c833b00fe) (w 0x133c00181811776 0xeac1ef85ab09e2 0x1a641ba8419001e 0x19ac327865d0fce)) (q (w 0x19943f688d515be 0x2d4c331884d0332 0x4641a881968007 0x12d4339855f0186) (w 0x52c16e89330a72 0x2134030812508f6 0x16cc33686390cc6 0x2a007cb530cde)))) (q (q (q (w 0x64c024804115c2 0x173419180cd0486 0x1064035806700ee 0xf7425a400b8142) (w 0x2eec052800b08f2 0x8cc01082350302 0x3c0018113029e 0x307403084e70012)) (q (w 0x19b431c87e70d32 0x66433288d90fda 0x32c4f9801b0fd2 0x2134078801d02a2) (w 0x306428d8b530cc6 0xc223883e8007 0x184000800d03aa 0xe01a8011000a))) (q (q (w 0x1c2238bbb1261 0x25c2bc866511b2 0x407880031832 0x440028035003a) (w 0x1e28d80e68007 0x2656f88a90025 0x2a2005c1850a01 0x178c0dd8193003e)) (q (w 0x4d40c2820f0016 0x49c027805306ca 0x2e076844501be 0x235411a80a7008d) (w 0x5400e88d914a6 0x16c09a400d818a 0x7446a800d020a 0x37c0658151024e))))))) (q (q (q (q (w 0x3609780c5088a 0xe5c05380cd006d 0x16c41a183b1081a 0x191432080430b9a) (w 0x15403c806b00ce 0x1704230400f88e2 0x3bc02383270c7a 0x157c09680c709ae)) (q (w 0xb7449984b50482 0x17fc238847b0296 0x4e32586370c1a 0x660cb81c50859) (w 0xc441a882410186 0x12d426b85650152 0x1e400784790a56 0x184238812b0026))) (q (q (w 0x196432586370bfe 0x3ba004c009007a 0x3fc19e84b50abe 0x16c408b840d08be) (w 0x2ac529831b0bf2 0x3e400a8009029e 0x184238812b003a 0x2631b860d0162)) (q (w 0x2a40c9808f0031 0x5040c2820f0376 0x2408280d7026a 0x3b4005800d0bc6) (w 0x32c0a88127003a 0x111406f84310892 0xc003812f018a 0xd403080010022)))) (w 0x160c1628001800a 0x1002e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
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
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u118 := (R (R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126) u128 128)
  have u94 := (R (R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u86 := (R u118 (R u94 (R u70 Z1103 70) 94) 118)
  have u30 := (R u94 Z1481 94)
  have u54 := (R u118 Z2753 118)
  have good : Claims4 f s2125925 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4132,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1156 71),(R u121 Z2104 121),Z3575⟩,⟨(R u71 (R u70 Z342 70) 71),Z1393,Z2392,Z3898⟩,⟨(R Z602 u5 5),Z1578,Z2690,Z3982⟩,⟨Z845,Z1832,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4054⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4159,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 Z1251 121),Z2209,Z3656⟩,⟨Z421,Z1416,Z2424,Z3922⟩,⟨(R u94 (R u70 Z673 70) 94),(R Z1638 u128 128),(R u118 (R (R Z2802 u86 86) u114 114) 118),Z3998⟩,⟨Z926,Z1892,Z3317,Z4073⟩⟩,⟨⟨(R u6 Z255 6),(R (R Z1345 u25 25) u59 59),(R u44 Z2232 44),Z3778⟩,⟨Z472,(R Z1480 u125 125),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3946⟩,⟨(R u71 Z729 71),(R u50 Z1707 50),Z2840,Z4018⟩,⟨(R Z976 u52 52),(R u7 Z1967 7),Z3380,Z4092⟩⟩,⟨⟨(R u7 Z287 7),Z1377,(R Z2298 u41 41),Z3854⟩,⟨Z526,Z1544,Z2623,Z3962⟩,⟨Z787,Z1777,(R (R (R Z2880 u52 52) u54 54) u64 64),Z4036⟩,⟨(R (R Z1053 u69 69) u86 86),Z2028,Z3508,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4137,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1172,Z2117,Z3613⟩,⟨Z368,Z1403,Z2410,Z3906⟩,⟨Z619,Z1583,(R Z2694 u114 114),Z3986⟩,⟨Z866,Z1844,(R u61 (R u57 Z3118 57) 61),Z4059⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4166,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 Z1258 121),(R (R Z2219 u108 108) u123 123),Z3696⟩,⟨Z437,Z1420,Z2432,Z3928⟩,⟨(R u7 Z691 7),(R u65 Z1670 65),Z2811,Z4004⟩,⟨Z933,(R Z1902 u69 69),Z3321,Z4078⟩⟩,⟨⟨(R u6 Z261 6),Z1350,(R u44 Z2236 44),Z3784⟩,⟨Z490,(R u126 (R u94 Z1517 94) 126),(R u121 Z2531 121),Z3950⟩,⟨Z745,Z1730,Z2845,Z4022⟩,⟨Z992,(R u71 Z1991 71),Z3388,Z4097⟩⟩,⟨⟨(R u71 Z303 71),Z1381,(R (R Z2325 u110 110) u125 125),Z3861⟩,⟨Z556,Z1563,Z2639,Z3968⟩,⟨(R u1 Z795 1),Z1784,(R u118 Z2886 118),Z4040⟩,⟨Z1110,Z2045,Z3521,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4143,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1184,(R (R (R Z2166 u108 108) u110 110) u122 122),Z3617⟩,⟨(R u65 Z399 65),Z1407,Z2414,Z3911⟩,⟨(R Z628 u69 69),Z1595,Z2700,Z3990⟩,⟨(R (R Z897 u86 86) u114 114),(R Z1849 u108 108),Z3211,Z4064⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1269,(R u44 Z2224 44),Z3722⟩,⟨Z454,Z1424,Z2444,Z3933⟩,⟨Z709,(R u65 Z1681 65),Z2815,Z4008⟩,⟨Z942,(R Z1926 u54 54),Z3337,Z4082⟩⟩,⟨⟨(R u70 Z271 70),Z1365,(R u44 Z2240 44),Z3791⟩,⟨Z504,(R u126 (R u94 Z1526 94) 126),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u54 54) u58 58),Z3954⟩,⟨Z758,Z1746,Z2850,Z4027⟩,⟨Z1001,(R u71 Z1999 71),Z3446,Z4102⟩⟩,⟨⟨(R u71 Z311 71),Z1385,Z2330,Z3866⟩,⟨Z565,Z1567,(R Z2645 u123 123),Z3972⟩,⟨(R u65 Z826 65),Z1795,(R u121 Z2943 121),Z4045⟩,⟨(R u71 Z1142 71),Z2059,Z3563,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4154,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1213 u86 86),Z2170,Z3642⟩,⟨(R u65 Z408 65),Z1411,Z2419,Z3917⟩,⟨(R u70 Z661 70),(R Z1612 u64 64),(R Z2752 u125 125),Z3994⟩,⟨Z916,Z1883,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4068⟩⟩,⟨⟨Z187,(R u94 Z1296 94),(R u44 Z2228 44),Z3762⟩,⟨Z463,(R u94 Z1457 94),(R (R Z2483 u108 108) u110 110),Z3942⟩,⟨(R u71 Z721 71),Z1693,Z2834,Z4014⟩,⟨Z951,(R u70 Z1944 70),Z3373,Z4087⟩⟩,⟨⟨(R u70 Z278 70),(R Z1373 u123 123),Z2276,Z3827⟩,⟨Z516,Z1538,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3958⟩,⟨Z778,Z1768,Z2856,Z4032⟩,⟨Z1041,(R u71 Z2004 71),Z3489,Z4107⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1389,Z2384,Z3881⟩,⟨(R Z578 u108 108),Z1572,Z2680,Z3978⟩,⟨(R u65 Z834 65),(R u44 Z1814 44),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4050⟩,⟨(R u71 Z1150 71),(R u121 Z2096 121),Z3569,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4134,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1158,(R u121 Z2106 121),Z3577⟩,⟨(R u71 (R u70 Z343 70) 71),Z1394,Z2394,Z3901⟩,⟨Z610,Z1579,Z2691,Z3983⟩,⟨(R u50 Z854 50),Z1835,(R (R (R Z3103 u108 108) u123 123) u128 128),Z4055⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4161,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 Z1252 121),Z2211,Z3674⟩,⟨Z424,Z1417,Z2425,Z3923⟩,⟨(R u94 (R u70 Z676 70) 94),Z1640,Z2806,Z3999⟩,⟨Z928,Z1895,Z3318,Z4074⟩⟩,⟨⟨(R u6 Z256 6),(R (R Z1346 u25 25) u59 59),(R u44 Z2233 44),Z3780⟩,⟨Z474,(R u94 Z1508 94),(R u121 Z2525 121),Z3947⟩,⟨(R u71 Z730 71),(R u50 Z1710 50),Z2841,Z4019⟩,⟨(R Z977 u52 52),(R u7 Z1977 7),Z3382,Z4093⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1378,Z2315,Z3858⟩,⟨Z527,Z1547,Z2626,Z3963⟩,⟨Z789,Z1778,(R (R (R Z2881 u52 52) u54 54) u64 64),Z4037⟩,⟨(R u6 Z1060 6),Z2033,Z3509,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4139,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1174,(R u44 Z2132 44),Z3614⟩,⟨(R u1 Z370 1),Z1404,Z2411,Z3907⟩,⟨Z622,Z1584,(R Z2695 u114 114),Z3987⟩,⟨Z873,(R Z1846 u108 108),(R u61 (R u57 Z3122 57) 61),Z4060⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1260 121),(R (R Z2220 u108 108) u123 123),Z3713⟩,⟨Z440,Z1421,Z2433,Z3929⟩,⟨(R u7 Z694 7),(R u65 Z1673 65),Z2812,Z4005⟩,⟨Z935,Z1905,Z3331,Z4079⟩⟩,⟨⟨(R u6 Z262 6),Z1354,(R u44 Z2237 44),Z3786⟩,⟨Z493,(R u94 Z1519 94),(R u121 Z2532 121),Z3951⟩,⟨Z749,(R Z1742 u114 114),Z2846,Z4023⟩,⟨Z998,(R u71 Z1993 71),Z3415,Z4098⟩⟩,⟨⟨(R u71 Z308 71),Z1382,(R (R Z2326 u110 110) u125 125),Z3862⟩,⟨Z559,Z1564,(R Z2641 u123 123),Z3969⟩,⟨(R u1 Z798 1),Z1786,(R u118 Z2897 118),Z4042⟩,⟨(R u7 Z1116 7),Z2048,Z3524,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4144,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1194,(R (R Z2167 u108 108) u122 122),Z3619⟩,⟨(R u65 Z402 65),Z1408,Z2415,Z3912⟩,⟨Z633,(R Z1608 u30 30),(R u118 Z2727 118),Z3991⟩,⟨Z898,(R Z1850 u108 108),(R (R Z3236 u59 59) u64 64),Z4065⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1291 u25 25) u30 30) u58 58),(R u44 Z2225 44),Z3733⟩,⟨Z457,Z1426,(R u44 Z2448 44),Z3934⟩,⟨(R u71 Z714 71),(R u65 Z1682 65),Z2817,Z4009⟩,⟨Z945,(R u70 Z1935 70),Z3339,Z4084⟩⟩,⟨⟨(R u70 Z273 70),(R Z1370 u123 123),(R u44 Z2241 44),Z3792⟩,⟨Z506,(R u94 (R Z1528 u86 86) 94),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3955⟩,⟨Z761,Z1754,Z2853,Z4028⟩,⟨Z1002,(R u71 Z2000 71),Z3456,Z4103⟩⟩,⟨⟨(R u71 Z312 71),Z1386,Z2333,Z3868⟩,⟨Z574,Z1569,(R Z2646 u123 123),Z3973⟩,⟨(R u65 Z828 65),Z1798,(R u121 Z2944 121),Z4047⟩,⟨(R u71 Z1144 71),Z2060,Z3564,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4155,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1215 u86 86),Z2188,Z3644⟩,⟨(R u65 Z409 65),Z1413,Z2420,Z3918⟩,⟨(R u70 Z664 70),(R (R Z1613 u30 30) u64 64),(R u126 (R u118 Z2781 118) 126),Z3995⟩,⟨Z919,Z1886,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4069⟩⟩,⟨⟨Z188,(R Z1319 u122 122),(R u44 Z2229 44),Z3763⟩,⟨Z466,(R u94 Z1460 94),(R (R (R Z2484 u108 108) u110 110) u128 128),Z3943⟩,⟨(R u71 Z723 71),(R u50 Z1699 50),Z2837,Z4015⟩,⟨(R Z973 u52 52),(R u118 (R u70 Z1947 70) 118),Z3375,Z4089⟩⟩,⟨⟨(R (R u70 (R Z280 u69 69) 70) u86 86),(R Z1374 u123 123),(R u61 Z2279 61),Z3828⟩,⟨Z519,Z1539,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3959⟩,⟨Z781,Z1773,Z2857,Z4033⟩,⟨Z1043,Z2011,Z3498,Z4108⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1390,Z2386,Z3883⟩,⟨(R Z579 u108 108),Z1573,Z2681,Z3979⟩,⟨(R u65 Z835 65),(R Z1822 u52 52),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),Z4051⟩,⟨(R u71 Z1152 71),(R u121 Z2098 121),Z3570,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4135,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1163,(R u121 Z2107 121),Z3579⟩,⟨(R u71 (R u70 Z344 70) 71),Z1395,Z2401,Z3902⟩,⟨Z616,Z1581,Z2692,Z3984⟩,⟨(R u50 Z860 50),Z1837,(R u61 (R u57 Z3116 57) 61),Z4057⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4162,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u121 Z1255 121),Z2214,Z3689⟩,⟨Z427,Z1418,Z2427,Z3924⟩,⟨Z686,(R u1 Z1644 1),Z2807,Z4000⟩,⟨Z929,(R Z1900 u69 69),Z3319,Z4076⟩⟩,⟨⟨(R u6 Z257 6),(R Z1347 u59 59),(R u44 Z2234 44),Z3782⟩,⟨Z484,(R u126 (R u94 Z1511 94) 126),(R u121 Z2528 121),Z3948⟩,⟨(R u71 Z732 71),Z1715,Z2843,Z4020⟩,⟨Z980,(R u7 Z1978 7),Z3384,Z4094⟩⟩,⟨⟨(R u71 Z301 71),Z1379,Z2320,Z3859⟩,⟨Z529,Z1552,Z2627,Z3964⟩,⟨Z790,Z1780,(R (R Z2884 u52 52) u64 64),Z4038⟩,⟨(R u6 Z1063 6),Z2038,Z3512,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4141,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1178,(R (R Z2142 u41 41) u58 58),Z3615⟩,⟨(R u1 Z373 1),Z1405,Z2412,Z3908⟩,⟨Z625,Z1585,(R Z2696 u114 114),Z3988⟩,⟨(R (R Z894 u86 86) u114 114),(R Z1847 u108 108),(R u61 (R u57 Z3123 57) 61),Z4062⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1261 121),(R (R Z2221 u108 108) u123 123),Z3716⟩,⟨Z443,Z1422,Z2434,Z3930⟩,⟨(R u7 Z697 7),(R u65 Z1676 65),Z2813,Z4006⟩,⟨Z937,(R u6 Z1918 6),Z3333,Z4080⟩⟩,⟨⟨(R u6 Z263 6),Z1360,(R u44 Z2238 44),Z3787⟩,⟨Z496,(R u126 (R u94 Z1520 94) 126),(R Z2537 u114 114),Z3952⟩,⟨Z751,(R Z1744 u114 114),Z2847,Z4024⟩,⟨Z999,(R u71 Z1994 71),Z3425,Z4099⟩⟩,⟨⟨(R u71 Z309 71),Z1383,(R (R Z2327 u110 110) u125 125),Z3863⟩,⟨Z561,Z1565,(R Z2642 u123 123),Z3970⟩,⟨(R u65 Z821 65),Z1789,(R Z2910 u128 128),Z4043⟩,⟨(R u7 Z1129 7),Z2051,Z3546,Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4146,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1196,(R (R Z2168 u110 110) u122 122),Z3620⟩,⟨(R u65 Z403 65),Z1409,Z2416,Z3914⟩,⟨(R u6 Z644 6),(R (R Z1609 u30 30) u64 64),(R u118 Z2729 118),Z3992⟩,⟨Z907,(R Z1851 u108 108),Z3257,Z4066⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1292 u25 25) u30 30) u58 58),(R u44 Z2226 44),Z3756⟩,⟨Z459,Z1428,(R Z2459 u64 64),Z3937⟩,⟨(R u71 Z717 71),(R u65 Z1684 65),Z2823,Z4010⟩,⟨Z947,(R u70 Z1938 70),Z3341,Z4085⟩⟩,⟨⟨(R u70 Z274 70),(R Z1371 u123 123),(R u44 Z2242 44),Z3823⟩,⟨Z507,Z1534,Z2594,Z3956⟩,⟨Z772,Z1760,Z2854,Z4029⟩,⟨Z1003,(R u71 Z2002 71),Z3465,Z4104⟩⟩,⟨⟨(R u71 Z313 71),Z1387,Z2382,Z3875⟩,⟨(R Z575 u108 108),Z1570,Z2678,Z3974⟩,⟨(R u65 Z830 65),Z1799,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4048⟩,⟨(R u71 Z1146 71),Z2061,Z3566,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4157,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u121 Z1246 121),(R (R Z2196 u41 41) u59 59),Z3645⟩,⟨(R u65 Z411 65),Z1414,Z2421,Z3920⟩,⟨(R u94 (R u70 Z667 70) 94),(R u94 Z1614 94),(R u126 (R u118 Z2787 118) 126),Z3996⟩,⟨Z921,Z1889,(R (R Z3261 u125 125) u128 128),Z4071⟩⟩,⟨⟨Z189,Z1322,(R u44 Z2230 44),Z3775⟩,⟨Z468,(R u94 Z1462 94),(R (R Z2485 u110 110) u128 128),Z3944⟩,⟨(R u71 Z726 71),(R u50 Z1701 50),Z2838,Z4016⟩,⟨(R Z974 u52 52),(R u118 (R u70 Z1950 70) 118),Z3376,Z4090⟩⟩,⟨⟨(R u7 Z285 7),Z1375,(R u61 Z2286 61),Z3829⟩,⟨Z521,Z1540,(R (R Z2619 u52 52) u59 59),Z3960⟩,⟨Z784,Z1774,Z2859,Z4034⟩,⟨Z1045,Z2019,Z3505,Z4109⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1391,Z2388,Z3886⟩,⟨Z580,Z1575,Z2682,Z3980⟩,⟨(R u65 Z837 65),Z1828,(R (R (R Z3100 u122 122) u123 123) u128 128),Z4052⟩,⟨(R u71 Z1153 71),(R u121 Z2100 121),Z3572,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4136,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1168,(R u121 Z2109 121),Z3591⟩,⟨(R u71 (R u70 Z345 70) 71),Z1402,Z2409,Z3904⟩,⟨Z618,Z1582,Z2693,Z3985⟩,⟨(R u50 Z863 50),Z1841,(R u61 (R u57 Z3117 57) 61),Z4058⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4164,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 Z1257 121),(R (R Z2217 u108 108) u123 123),Z3691⟩,⟨Z431,Z1419,Z2430,Z3927⟩,⟨(R u7 Z688 7),(R u1 Z1653 1),Z2808,Z4003⟩,⟨Z931,(R Z1901 u69 69),Z3320,Z4077⟩⟩,⟨⟨(R u6 Z258 6),Z1349,(R u44 Z2235 44),Z3783⟩,⟨Z486,(R u126 (R u94 Z1514 94) 126),(R u121 Z2529 121),Z3949⟩,⟨Z739,Z1721,Z2844,Z4021⟩,⟨Z985,(R u71 Z1988 71),Z3385,Z4096⟩⟩,⟨⟨(R u71 Z302 71),Z1380,(R (R Z2323 u110 110) u125 125),Z3860⟩,⟨(R u44 Z534 44),Z1561,Z2630,Z3967⟩,⟨Z792,Z1783,(R (R (R Z2885 u52 52) u54 54) u64 64),Z4039⟩,⟨(R u6 Z1069 6),Z2042,Z3515,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1181,(R (R (R Z2164 u108 108) u110 110) u122 122),Z3616⟩,⟨(R u65 Z396 65),Z1406,Z2413,Z3910⟩,⟨(R Z627 u69 69),Z1587,(R Z2699 u114 114),Z3989⟩,⟨(R (R Z896 u86 86) u114 114),Z1848,(R u61 (R u57 Z3124 57) 61),Z4063⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1263,(R Z2222 u123 123),Z3721⟩,⟨Z451,Z1423,Z2435,Z3932⟩,⟨(R u7 Z704 7),(R u65 Z1679 65),Z2814,Z4007⟩,⟨Z939,(R u6 Z1923 6),Z3335,Z4081⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1362,(R u44 Z2239 44),Z3789⟩,⟨Z503,(R u126 (R u94 Z1523 94) 126),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u54 54) u58 58),Z3953⟩,⟨Z755,(R Z1745 u114 114),Z2849,Z4026⟩,⟨Z1000,(R u71 Z1997 71),Z3445,Z4101⟩⟩,⟨⟨(R u71 Z310 71),Z1384,(R Z2328 u125 125),Z3864⟩,⟨Z564,Z1566,(R Z2644 u123 123),Z3971⟩,⟨(R u65 Z824 65),Z1794,(R u121 Z2942 121),Z4044⟩,⟨(R u7 Z1130 7),Z2054,Z3551,Z4120⟩⟩⟩,⟨⟨⟨⟨Z35,Z4153,Z35,Z35⟩,Z1207,(R (R (R Z2169 u108 108) u110 110) u122 122),Z3641⟩,⟨(R u65 Z405 65),Z1410,Z2418,Z3916⟩,⟨(R Z656 u30 30),(R (R Z1610 u30 30) u64 64),Z2738,Z3993⟩,⟨Z913,Z1857,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4067⟩⟩,⟨⟨Z161,(R (R Z1293 u25 25) u58 58),(R u44 Z2227 44),Z3759⟩,⟨Z460,(R (R Z1449 u25 25) u30 30),(R (R (R Z2482 u108 108) u110 110) u128 128),Z3938⟩,⟨(R u71 Z720 71),Z1687,Z2833,Z4013⟩,⟨Z950,(R u118 (R u70 Z1941 70) 118),Z3372,Z4086⟩⟩,⟨⟨(R u70 Z276 70),(R Z1372 u123 123),(R u44 Z2243 44),Z3826⟩,⟨Z510,Z1535,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3957⟩,⟨Z775,Z1763,Z2855,Z4031⟩,⟨(R Z1027 u5 5),(R u71 Z2003 71),Z3470,Z4105⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1388,Z2383,Z3880⟩,⟨(R Z577 u108 108),Z1571,Z2679,Z3977⟩,⟨(R u65 Z832 65),Z1800,Z3052,Z4049⟩,⟨(R u71 Z1148 71),(R u121 Z2093 121),Z3568,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4158,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u121 Z1249 121),Z2207,Z3651⟩,⟨(R u65 Z412 65),Z1415,Z2422,Z3921⟩,⟨(R u70 Z670 70),(R u94 Z1625 94),(R u126 (R u118 Z2793 118) 126),Z3997⟩,⟨Z925,Z1890,(R (R Z3263 u123 123) u125 125),Z4072⟩⟩,⟨⟨Z190,(R (R Z1344 u25 25) u59 59),(R u44 Z2231 44),Z3776⟩,⟨Z469,Z1466,(R (R Z2486 u108 108) u128 128),Z3945⟩,⟨(R u71 Z727 71),(R u50 Z1705 50),Z2839,Z4017⟩,⟨(R Z975 u52 52),(R u7 Z1965 7),Z3378,Z4091⟩⟩,⟨⟨(R u7 Z286 7),Z1376,(R u61 Z2292 61),Z3830⟩,⟨Z522,Z1541,Z2621,Z3961⟩,⟨Z786,Z1775,Z2869,Z4035⟩,⟨Z1048,Z2025,Z3506,Z4110⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1392,Z2390,Z3897⟩,⟨Z587,Z1576,Z2683,Z3981⟩,⟨Z840,Z1831,(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),Z4053⟩,⟨(R u71 Z1155 71),(R u121 Z2102 121),Z3574,Z4131⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
