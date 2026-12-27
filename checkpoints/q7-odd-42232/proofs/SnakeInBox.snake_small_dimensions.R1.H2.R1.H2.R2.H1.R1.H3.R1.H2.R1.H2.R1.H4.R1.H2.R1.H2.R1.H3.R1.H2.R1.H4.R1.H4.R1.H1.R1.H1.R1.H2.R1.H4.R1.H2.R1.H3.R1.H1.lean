import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s2473926 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277089) (lf 286725) (lf 286725)) (node (lf 828755251310133384) (lf 126456320278586) (lf 828755251310133384) (lf 828755251310133384)) (lf 13624713411) (lf 9298167940976811278492)) (node (node (lf 1695879) (lf 3424599) (lf 1695879) (lf 1695879)) (lf 8781505959783715651750) (lf 129206509478091) (lf 130857387475110)) (node (node (lf 50031738707987) (lf 1089560) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023605) (lf 132505178595529) (lf 7584211023)) (node (node (lf 87046200935750735069642768) (lf 12080783412) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557138589) (lf 53332287234073) (lf 25636487230))) (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (node (lf 102816082649251) (lf 123158724870216) (lf 102816082649251) (lf 102816082649251)) (lf 7822338331541218279556) (lf 123710025212113)) (node (node (lf 1812111379) (lf 3375461) (lf 1812111379) (lf 1812111379)) (lf 8855301943827497320592) (lf 6241755211) (lf 61030211084363)) (node (node (lf 981886983818403986) (lf 15033475168) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064487979) (lf 6107586627) (lf 1080995317913796782)) (node (node (lf 6644097059) (lf 15704662122) (lf 6644097059) (lf 6644097059)) (lf 4362592287) (lf 1558296054712647706) (lf 1157563659344150720))) (node (node (node (lf 1237127) (lf 3277117) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 131956025983066) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 927851487757353094) (lf 843875)) (node (node (lf 46732801187861) (lf 3506547) (lf 46732801187861) (lf 46732801187861)) (lf 11363446580124630417428) (lf 14832738501) (lf 1071986469458493610)) (node (node (lf 12684894365) (lf 1105944) (lf 12684894365) (lf 12684894365)) (lf 855787295844155546) (lf 121510330671253) (lf 1085498367919390896)) (node (node (lf 95119098552483) (lf 15704342552) (lf 95119098552483) (lf 95119098552483)) (lf 35738222010401) (lf 68725718605909) (lf 3547567))) (node (node (node (lf 1679517) (lf 3244363) (lf 1679517) (lf 1679517)) (node (lf 3154468903) (lf 138554572243056) (lf 3154468903) (lf 3154468903)) (lf 972891882211819716) (lf 565285)) (node (node (lf 188435) (lf 3506557) (lf 188435) (lf 188435)) (lf 1396146674166186006) (lf 14966972619) (lf 8389500973)) (node (node (lf 14966595743) (lf 15033491552) (lf 14966595743) (lf 14966595743)) (lf 68723839311917) (lf 5973385289) (lf 140754200232120)) (node (node (lf 127005338427555) (lf 102266661453876) (lf 127005338427555) (lf 127005338427555)) (lf 106115288670369) (lf 123709890977949) (lf 3227925)))) (node (node (node (node (lf 286739) (lf 3162407) (lf 286739) (lf 286739)) (node (lf 32438747504683) (lf 138550948364346) (lf 32438747504683) (lf 32438747504683)) (lf 46734143692867) (lf 123710025195679)) (node (node (lf 927837191354318982) (lf 3359067) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446953) (lf 120410416439491) (lf 843817)) (node (node (lf 87421711769747) (lf 12080685108) (lf 87421711769747) (lf 87421711769747)) (lf 35737953443865) (lf 132506252353741) (lf 7449960495)) (node (node (lf 123708011454623) (lf 12886089792) (lf 123708011454623) (lf 123708011454623)) (lf 139100905971885) (lf 136903762026697) (lf 25636487230))) (node (node (node (lf 172037) (lf 3473717) (lf 172037) (lf 172037)) (node (lf 837765199746654370) (lf 136352864600136) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 141302345490641)) (node (node (lf 3422740499) (lf 3424615) (lf 3422740499) (lf 3422740499)) (lf 3557187603) (lf 7315529805) (lf 61030076801099)) (node (node (lf 4093878299) (lf 15704563818) (lf 4093878299) (lf 4093878299)) (lf 34638576050203) (lf 51132995624981) (lf 7584211025)) (node (node (lf 11476967587) (lf 16644186232) (lf 11476967587) (lf 11476967587)) (lf 516143) (lf 121510733373595) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 3440961) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218155) (lf 128657893703776) (lf 15906218155) (lf 15906218155)) (lf 1646665) (lf 7181492323)) (node (node (lf 117108525670547) (lf 3408249) (lf 117108525670547) (lf 117108525670547)) (lf 101716973625493) (lf 1695823) (lf 7584194667)) (node (node (lf 14832607389) (lf 12080701492) (lf 14832607389) (lf 14832607389)) (lf 35738222026805) (lf 118761551593620) (lf 811091)) (node (node (lf 774711505958748292) (lf 98967321215016) (lf 774711505958748292) (lf 774711505958748292)) (lf 11806208975238511067168) (lf 53332555767885) (lf 3195149))) (node (node (node (lf 385041) (lf 3490127) (lf 385041) (lf 385041)) (lf 7449468967) (lf 972891882211803272) (lf 6913024071)) (node (node (lf 18143619768341) (lf 3408255) (lf 18143619768341) (lf 18143619768341)) (lf 4362543157) (lf 16040845519) (lf 139104127639757)) (node (node (lf 14966579351) (lf 15704580202) (lf 14966579351) (lf 14966579351)) (lf 95507501207548606221221916) (lf 8120967257) (lf 208915598770236)) (node (node (lf 1384489) (lf 119858847760436) (lf 1384489) (lf 1384489)) (lf 9445602264933595480224) (lf 139103053766861) (lf 3408153)))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (node (lf 58827831861283) (lf 123158187999296) (lf 58827831861283) (lf 58827831861283)) (lf 5167980613) (lf 122610177917086)) (node (node (lf 401425) (lf 3277149) (lf 401425) (lf 401425)) (lf 106114751783081) (lf 981897982156300482) (lf 991345)) (node (node (lf 120409073885339) (lf 12885991488) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184565) (lf 8855446076609906933904) (lf 132507192090855)) (node (node (lf 1008911880453079184) (lf 14228267092) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 9298010295745849426076) (lf 136354006204616) (lf 141304224686305))) (node (node (node (lf 1220741) (lf 3408183) (lf 1220741) (lf 1220741)) (node (lf 3288703019) (lf 126458065109076) (lf 3288703019) (lf 3288703019)) (lf 6912811079) (lf 141302345474257)) (node (node (lf 84672462880915) (lf 3285391) (lf 84672462880915) (lf 84672462880915)) (lf 3959840803) (lf 100344827939109294114947140) (lf 13355929156955920744490)) (node (node (lf 4093878293) (lf 16644087928) (lf 4093878293) (lf 4093878293)) (lf 11584834534455803985946) (lf 12544200349672429731908) (lf 132507192107185)) (node (node (lf 29139809902627) (lf 12080021528) (lf 29139809902627) (lf 29139809902627)) (lf 105565935583406) (lf 120960977551514) (lf 3260675))) (node (node (node (lf 237585) (lf 3424579) (lf 237585) (lf 237585)) (node (lf 12684992677) (lf 128658296356966) (lf 12684992677) (lf 12684992677)) (lf 5973352521) (lf 7181459491)) (node (node (lf 954848892909928580) (lf 3539321) (lf 954848892909928580) (lf 954848892909928580)) (lf 103366442524820) (lf 5302214727) (lf 7315742765)) (node (node (lf 2214846487) (lf 12886007872) (lf 2214846487) (lf 2214846487)) (lf 33539064504365) (lf 5570617367) (lf 2040039)) (node (node (lf 3154452519) (lf 116559507521576) (lf 3154452519) (lf 3154452519)) (lf 106115691389089) (lf 68725987057693) (lf 3326221))) (node (node (node (lf 647199) (lf 3342673) (lf 647199) (lf 647199)) (lf 12819243183) (lf 58829174300739) (lf 61029808365639)) (node (node (lf 84628054252200188107210772) (lf 3539327) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 4362543145) (lf 62128917192783) (lf 1135039063399416012)) (node (node (lf 35736342749209) (lf 16644104312) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187741) (lf 8120901657) (lf 141304224522429)) (node (node (lf 101716705222823) (lf 131953475846196) (lf 101716705222823) (lf 101716705222823)) (lf 4765294659) (lf 123709890928797) (lf 3162395)))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (node (lf 129204361732267) (lf 136352327729216) (lf 129204361732267) (lf 129204361732267)) (lf 112713432342723) (lf 1585320401323098144)) (node (node (lf 1450129) (lf 3408225) (lf 1450129) (lf 1450129)) (lf 132503030833321) (lf 1053962173398212802) (lf 991273)) (node (node (lf 120409073868947) (lf 14228168788) (lf 120409073868947) (lf 120409073868947)) (lf 136352328261812) (lf 5704933395) (lf 132507192058031)) (node (node (lf 2885984291) (lf 15033573472) (lf 2885984291) (lf 2885984291)) (lf 4362592315) (lf 51133398278171) (lf 141303956250817))) (node (node (node (lf 188423) (lf 3359035) (lf 188423) (lf 188423)) (node (lf 3288703013) (lf 138552693194836) (lf 3288703013) (lf 3288703013)) (lf 113812943986883) (lf 9445746397716005191840)) (node (node (lf 46732801122323) (lf 3359091) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834773) (lf 15906480331) (lf 130307900137643)) (node (node (lf 10537361557) (lf 1187847) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 12544200349672429617172) (lf 141303419347121)) (node (node (lf 3020234789) (lf 14227767320) (lf 3020234789) (lf 3020234789)) (lf 1581121) (lf 53332555817037) (lf 3416479))) (node (node (node (lf 1286289) (lf 3162439) (lf 1286289) (lf 1286289)) (node (lf 1433647) (lf 131957099724906) (lf 1433647) (lf 1433647)) (lf 119310502125705) (lf 7315677221)) (node (node (lf 1677910035) (lf 3391869) (lf 1677910035) (lf 1677910035)) (lf 4228325399) (lf 14027448523) (lf 7584194637)) (node (node (lf 4228112407) (lf 14228185172) (lf 4228112407) (lf 4228112407)) (lf 68723570860061) (lf 188022394503190) (lf 17249018073)) (node (node (lf 88859811084653856798556166) (lf 128654135607336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557171377) (lf 105181121531399715726917660) (lf 3260687))) (node (node (node (lf 1433745) (lf 3490133) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 12175328513094859710530) (lf 13208364209366475784230)) (node (node (lf 1269787) (lf 1187845) (lf 1269787) (lf 1269787)) (lf 8120639529) (lf 101553901283135817486237712) (lf 1135039063399170220)) (node (node (lf 53328528777241) (lf 1187864) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021045) (lf 66526426865737) (lf 140754468700348)) (node (node (lf 101716705222793) (lf 109963645616186) (lf 101716705222793) (lf 101716705222793)) (lf 6644359235) (lf 139103053717661) (lf 3326235))))) (node (node (node (node (node (lf 155655) (lf 3457315) (lf 155655) (lf 155655)) (node (lf 828759099802173576) (lf 128655343566906) (lf 828759099802173576) (lf 828759099802173576)) (lf 13624729795) (lf 9298154428528259072156)) (node (node (lf 1433759) (lf 3473751) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 120410282221763) (lf 925799)) (node (node (lf 10404224882845128286226) (lf 11274616837) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638497305) (lf 132506252353743) (lf 7584210991)) (node (node (lf 87046201075363972919820304) (lf 12482723857) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139101174472885) (lf 66526963769369) (lf 3129406))) (node (node (node (lf 873787397950718084) (lf 3375413) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204361715875) (lf 126457259802696) (lf 129204361715875) (lf 129204361715875)) (lf 918844288368394372) (lf 141302345490653)) (node (node (lf 3422724115) (lf 3391845) (lf 3422724115) (lf 3422724115)) (lf 434227) (lf 7315497035) (lf 61030211084331)) (node (node (lf 1286173) (lf 15435874309) (lf 1286173) (lf 1286173)) (lf 33539064487963) (lf 6107586579) (lf 1080995317645164718)) (node (node (lf 6644129827) (lf 16107044881) (lf 6644129827) (lf 6644129827)) (lf 516155) (lf 1558296054712582170) (lf 1157563658807279808))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 11879686315) (lf 136354072559706) (lf 11879686315) (lf 11879686315)) (lf 1035937878814244998) (lf 876643)) (node (node (lf 83417800140907063963435012) (lf 3539315) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464594523139899412) (lf 15906480325) (lf 129758144315562)) (node (node (lf 14832378013) (lf 11274616839) (lf 14832378013) (lf 14832378013)) (lf 103366643761306) (lf 120960776315076) (lf 9445818464107209818288)) (node (node (lf 99517145063587) (lf 16107044888) (lf 99517145063587) (lf 99517145063587)) (lf 11806208975238779568176) (lf 51133398294557) (lf 3383707))) (node (node (node (lf 1679533) (lf 3260747) (lf 1679533) (lf 1679533)) (node (lf 4228243499) (lf 138555109113976) (lf 4228243499) (lf 4228243499)) (lf 936859236700815496) (lf 7315431461)) (node (node (lf 253975) (lf 3539325) (lf 253975) (lf 253975)) (lf 1396149973103722518) (lf 16040714443) (lf 139104396091627)) (node (node (lf 12819095707) (lf 15435874311) (lf 12819095707) (lf 12819095707)) (lf 68723839311901) (lf 8120901717) (lf 2072701)) (node (node (lf 783718705347707014) (lf 105565196386356) (lf 783718705347707014) (lf 783718705347707014)) (lf 7121298999747529801888) (lf 121510733455565) (lf 3277077)))) (node (node (node (node (lf 548883) (lf 3211559) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 109964048269376) (lf 58827831877675) (lf 58827831877675)) (lf 4899512387) (lf 123160269373646)) (node (node (lf 1187857) (lf 3391835) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 129206509461699) (lf 7584145481)) (node (node (lf 102815008792731) (lf 12482723845) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023593) (lf 132506252353737) (lf 7449927759)) (node (node (lf 123708011454621) (lf 13422362641) (lf 123708011454621) (lf 123708011454621)) (lf 139100905971869) (lf 136904298930377) (lf 141304224751857))) (node (node (node (lf 303109) (lf 3506485) (lf 303109) (lf 303109)) (node (lf 1053937981860438178) (lf 138551887888456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 43435608825923) (lf 123710025113761)) (node (node (lf 5570256915) (lf 3457383) (lf 5570256915) (lf 5570256915)) (lf 483379) (lf 6241755205) (lf 61030076604459)) (node (node (lf 6241361947) (lf 16107044869) (lf 6241361947) (lf 6241361947)) (lf 32439015923739) (lf 46734814781461) (lf 7584210993)) (node (node (lf 11476983971) (lf 16912449553) (lf 11476983971) (lf 11476983971)) (lf 516127) (lf 122060556427466) (lf 3195139))) (node (node (node (lf 79791760605864921497911300) (lf 3522881) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879686309) (lf 131956428636256) (lf 11879686309) (lf 11879686309)) (lf 44535120453701) (lf 6913024067)) (node (node (lf 117110136283283) (lf 3424633) (lf 117110136283283) (lf 117110136283283)) (lf 103915996881045) (lf 5436465227) (lf 68727060930667)) (node (node (lf 8117414157133615939732) (lf 12482723847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026797) (lf 120960574849172) (lf 811059)) (node (node (lf 810742502000967812) (lf 102265856147496) (lf 810742502000967812) (lf 810742502000967812)) (lf 11806208974138999439392) (lf 68725987057749) (lf 3244301))) (node (node (node (lf 647185) (lf 3178833) (lf 647185) (lf 647185)) (lf 7449600047) (lf 1663051) (lf 7449927751)) (node (node (lf 31338296188949) (lf 3441023) (lf 31338296188949) (lf 31338296188949)) (lf 3825639465) (lf 8781650092566125297862) (lf 139104127639725)) (node (node (lf 14966841503) (lf 16107044871) (lf 14966841503) (lf 14966841503)) (lf 95509714830349899919622172) (lf 6510288921) (lf 208915598639164)) (node (node (lf 3288670245) (lf 123157382692916) (lf 3288670245) (lf 3288670245)) (lf 9445602264933327044768) (lf 139103053766813) (lf 3424537)))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 1335429) (lf 1335429)) (node (lf 10994520702001000833058) (lf 126456722931776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5704851525) (lf 1843297)) (node (node (lf 663569) (lf 3342685) (lf 663569) (lf 663569)) (lf 132503030849705) (lf 1053955576194228418) (lf 925769)) (node (node (lf 102815008776339) (lf 13422362629) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280873) (lf 696403) (lf 132507192090831)) (node (node (lf 1008911880453062800) (lf 14630469649) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 9298023808193998979228) (lf 136354476007624) (lf 141304224686273))) (node (node (node (lf 1351813) (lf 3424567) (lf 1351813) (lf 1351813)) (node (lf 3020251173) (lf 128657088397396) (lf 3020251173) (lf 3020251173)) (lf 6912794691) (lf 123709622460577)) (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (lf 3959840787) (lf 14027432139) (lf 13355938164155175485482)) (node (node (lf 6241361941) (lf 16912449541) (lf 6241361941) (lf 6241361941)) (lf 11584825526706189451290) (lf 12544200349672429731860) (lf 141303419363537)) (node (node (lf 2751766563) (lf 12482723864) (lf 2751766563) (lf 2751766563)) (lf 105565935583390) (lf 122060489179290) (lf 3293443))) (node (node (node (lf 368657) (lf 3178821) (lf 368657) (lf 368657)) (node (lf 15906218149) (lf 131956831289446) (lf 15906218149) (lf 15906218149)) (lf 114912455614661) (lf 893027)) (node (node (lf 954862087519248516) (lf 3187075) (lf 954862087519248516) (lf 954862087519248516)) (lf 101167217803412) (lf 7449731147) (lf 68726792478797)) (node (node (lf 4228128799) (lf 13422362631) (lf 4228128799) (lf 4228128799)) (lf 33539064504349) (lf 188022394601542) (lf 2031846)) (node (node (lf 6912548903) (lf 119858042454056) (lf 6912548903) (lf 6912548903)) (lf 141300197744825) (lf 68725718556749) (lf 3162383))) (node (node (node (lf 647215) (lf 3375445) (lf 647215) (lf 647215)) (lf 16040468655) (lf 58829979639883) (lf 61029808365607)) (node (node (lf 84628054252196339615170568) (lf 57349) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 4362543129) (lf 53331750395977) (lf 1135039063399415980)) (node (node (lf 53328528793625) (lf 16912449543) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472891) (lf 53332287332425) (lf 139104127525053)) (node (node (lf 101716168335497) (lf 136351522422836) (lf 101716168335497) (lf 101716168335497)) (lf 5033730115) (lf 139103322218701) (lf 3195163)))) (node (node (node (node (lf 1597575) (lf 3522861) (lf 1597575) (lf 1597575)) (node (lf 102815948431523) (lf 138551351017536) (lf 102815948431523) (lf 102815948431523)) (lf 117111478853827) (lf 1585320401323032608)) (node (node (lf 1712273) (lf 3440993) (lf 1712273) (lf 1712273)) (lf 132504104607917) (lf 1679437) (lf 598057)) (node (node (lf 837756402579759250) (lf 14630469637) (lf 837756402579759250) (lf 837756402579759250)) (lf 136352328261800) (lf 745555) (lf 131407411994831)) (node (node (lf 6644080675) (lf 15435874321) (lf 6644080675) (lf 6644080675)) (lf 4362592287) (lf 51133398212635) (lf 141303956119745))) (node (node (node (lf 319495) (lf 3391803) (lf 319495) (lf 319495)) (node (lf 4094009381) (lf 123159932829786) (lf 4094009381) (lf 4094009381)) (lf 127007083520195) (lf 9445746397716005126304)) (node (node (lf 29139004497941) (lf 3391859) (lf 29139004497941) (lf 29139004497941)) (lf 33538930286613) (lf 14027432133) (lf 131407411765419)) (node (node (lf 12684861595) (lf 1105937) (lf 12684861595) (lf 12684861595)) (lf 103916399583387) (lf 121510599237829) (lf 132507057660081)) (node (node (lf 3557105701) (lf 14630469656) (lf 3557105701) (lf 3557105701)) (lf 35738356260921) (lf 68725987057755) (lf 3449251))) (node (node (node (lf 1417361) (lf 3227975) (lf 1417361) (lf 1417361)) (node (lf 3288719403) (lf 136355146301546) (lf 3288719403) (lf 3288719403)) (lf 119311039013061) (lf 6644342821)) (node (node (lf 2080579607) (lf 3416479) (lf 2080579607) (lf 2080579607)) (lf 4228276247) (lf 14966989007) (lf 68727060930637)) (node (node (lf 10551816850933027127318) (lf 14630469639) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 35738221977645) (lf 188021991850006) (lf 17249018041)) (node (node (lf 96218610196643) (lf 131952670539816) (lf 96218610196643) (lf 96218610196643)) (lf 106115557171361) (lf 123709890978005) (lf 3293455))) (node (node (node (lf 1695889) (lf 3539285) (lf 1695889) (lf 1695889)) (lf 12819226791) (lf 12175328519692063703115) (lf 16040911047)) (node (node (lf 50029859676187) (lf 1089553) (lf 50029859676187) (lf 50029859676187)) (lf 8120639513) (lf 114912858317001) (lf 1957999)) (node (node (lf 53330676293661) (lf 11274616849) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021037) (lf 48933972287513) (lf 139104060407996)) (node (node (lf 6789194545579406164104) (lf 116560715481146) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644392003) (lf 9298167940976811344076) (lf 3522847))))) (node (node (node (node (node (lf 286727) (lf 3522851) (lf 286727) (lf 286727)) (node (lf 828759099802157192) (lf 131953878499386) (lf 828759099802157192) (lf 828759099802157192)) (lf 111063963566275) (lf 9298167940976408625308)) (node (node (lf 1695903) (lf 3490135) (lf 1695903) (lf 1695903)) (lf 35737416622121) (lf 129206375243971) (lf 991335)) (node (node (lf 10404368998033204142098) (lf 11275378728) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119913) (lf 123709085556937) (lf 7449960551)) (node (node (lf 106113677910173) (lf 12483436602) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472877) (lf 123709622493385) (lf 25636487230))) (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 129205167055019) (lf 128656283091016) (lf 129205167055019) (lf 129205167055019)) (lf 954875284410613892) (lf 123710025179345)) (node (node (lf 5570207763) (lf 3424613) (lf 5570207763) (lf 5570207763)) (lf 3959857203) (lf 5436448837) (lf 59930565173291)) (node (node (lf 2214830107) (lf 15436128358) (lf 2214830107) (lf 2214830107)) (lf 33539064422427) (lf 1744981) (lf 1076488969238724782)) (node (node (lf 87650737709102135901454371) (lf 16107315312) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341807) (lf 1558295504352788506) (lf 1157561459784024256))) (node (node (node (lf 1630343) (lf 3375425) (lf 1630343) (lf 1630343)) (node (lf 11611234469) (lf 138553095848026) (lf 11611234469) (lf 11611234469)) (lf 1035941177416278150) (lf 811075)) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363464596172608667668) (lf 15906611405) (lf 130857655943338)) (node (node (lf 12684861589) (lf 11275395112) (lf 12684861589) (lf 12684861589)) (lf 104466155389082) (lf 990910679573102740) (lf 1153054011731607728)) (node (node (lf 99517413499043) (lf 16643981336) (lf 99517413499043) (lf 99517413499043)) (lf 11806208975238779568160) (lf 68725718605901) (lf 3211529))) (node (node (node (lf 918828892453732484) (lf 3342667) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468971) (lf 972888033719779464) (lf 1603340847549022244)) (node (node (lf 10134634630) (lf 3359103) (lf 10134634630) (lf 10134634630)) (lf 1396149972701069334) (lf 14966972615) (lf 132507057873101)) (node (node (lf 14966579355) (lf 15436144742) (lf 14966579355) (lf 14966579355)) (lf 68723570810925) (lf 5973385241) (lf 68726792364093)) (node (node (lf 1035923583082487942) (lf 109963242962996) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9445602264933595545776) (lf 139103053766869) (lf 3293461)))) (node (node (node (node (lf 548899) (lf 3227943) (lf 548899) (lf 548899)) (node (lf 58827026554915) (lf 116561118134336) (lf 58827026554915) (lf 58827026554915)) (lf 5704818755) (lf 123160269373598)) (node (node (lf 139273) (lf 3440987) (lf 139273) (lf 139273)) (lf 106114751783085) (lf 129207314800843) (lf 7584145449)) (node (node (lf 120407194837147) (lf 12483338298) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023577) (lf 8265082710607389065360) (lf 7449927727)) (node (node (lf 864779649745649808) (lf 13422960712) (lf 864779649745649808) (lf 864779649745649808)) (lf 7084401006900703232156) (lf 123159866671304) (lf 141304224751841))) (node (node (node (lf 565253) (lf 3522869) (lf 565253) (lf 565253)) (node (lf 1053944579064430763) (lf 119860995244116) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4899528771) (lf 141302345490593)) (node (node (lf 10134659219) (lf 3391851) (lf 10134659219) (lf 10134659219)) (lf 417827) (lf 7315497029) (lf 13355938164705535475786)) (node (node (lf 4093911069) (lf 16107217008) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051498) (lf 51133264076821) (lf 141303419363565)) (node (node (lf 93469629776035) (lf 16912621692) (lf 93469629776035) (lf 93469629776035)) (lf 106115691405487) (lf 999920078253801626) (lf 3219847))) (node (node (node (lf 756683911430455428) (lf 3547567) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12685025453) (lf 136354475212896) (lf 12685025453) (lf 12685025453)) (lf 4899528773) (lf 6913024035)) (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163456660) (lf 5436465223) (lf 8389501035)) (node (node (lf 1302559) (lf 12483354682) (lf 1302559) (lf 1302559)) (lf 35738222026781) (lf 990910679573102740) (lf 679987)) (node (node (lf 1368103) (lf 105564391079976) (lf 1368103) (lf 1368103)) (lf 106115691421857) (lf 53332555767837) (lf 3260685))) (node (node (node (lf 647175) (lf 3211601) (lf 647175) (lf 647175)) (lf 11879702699) (lf 43435877294147) (lf 7449927719)) (node (node (lf 48930482233365) (lf 3473791) (lf 48930482233365) (lf 48930482233365)) (lf 3825639449) (lf 1712209) (lf 139104396091597)) (node (node (lf 8191210140627843104918) (lf 16107233392) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187765) (lf 8120901705) (lf 1711436585126035516)) (node (node (lf 101716168335525) (lf 126455917625396) (lf 101716168335525) (lf 101716168335525)) (lf 9445602263833815416992) (lf 123709890928845) (lf 3490073)))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1597573) (lf 1597573)) (node (lf 10994736874783114616866) (lf 128655746220096) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5704884293) (lf 53332555800609)) (node (node (lf 1187977) (lf 3318163) (lf 1187977) (lf 1187977)) (lf 132504104607919) (lf 1053962173398221003) (lf 925737)) (node (node (lf 120407194820755) (lf 13422862408) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184553) (lf 6107603027) (lf 132507192090799)) (node (node (lf 1335331) (lf 14630920282) (lf 1335331) (lf 1335331)) (lf 1564735) (lf 1794139) (lf 141304224555201))) (node (node (node (lf 1613957) (lf 3506487) (lf 1613957) (lf 1613957)) (node (lf 4094009387) (lf 131955623329876) (lf 4094009387) (lf 4094009387)) (lf 6912860231) (lf 9445746397716005191888)) (node (node (lf 29138736029715) (lf 3342703) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 13758980293) (lf 131407546245323)) (node (node (lf 6241624093) (lf 16912523388) (lf 6241624093) (lf 6241624093)) (lf 11584834533905444192282) (lf 12544182333624451366932) (lf 141303419363505)) (node (node (lf 3557072931) (lf 12885426200) (lf 3557072931) (lf 3557072931)) (lf 105565935485086) (lf 1810525) (lf 3326211))) (node (node (node (lf 630801) (lf 3227973) (lf 630801) (lf 630801)) (node (lf 15906349229) (lf 136354877866086) (lf 15906349229) (lf 15906349229)) (lf 119310502125765) (lf 811045)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 7449731143) (lf 68726792478765)) (node (node (lf 2080595991) (lf 13422878792) (lf 2080595991) (lf 2080595991)) (lf 68723570860085) (lf 188022394601494) (lf 2039929)) (node (node (lf 6912532515) (lf 123156577386536) (lf 6912532515) (lf 6912532515)) (lf 141300197744817) (lf 68725718556701) (lf 3211535))) (node (node (node (lf 9961593105864873607174) (lf 3391829) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 58829979607107) (lf 56631493189671)) (node (node (lf 84628054252200188107210760) (lf 1105925) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8120705081) (lf 62128917192781) (lf 1080994218401956012)) (node (node (lf 53330676293663) (lf 16912539772) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665325) (lf 66526963769429) (lf 140754468831452)) (node (node (lf 101716705222821) (lf 138550545711156) (lf 101716705222821) (lf 101716705222821)) (lf 5570601027) (lf 139103322218653) (lf 3244315)))) (node (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 116561655005256) (lf 129204227498147) (lf 129204227498147)) (lf 117111747289283) (lf 1585320401054597152)) (node (node (lf 1204243) (lf 3490145) (lf 1204243) (lf 1204243)) (lf 132504104607913) (lf 5436448843) (lf 7583899689)) (node (node (lf 981871590655615122) (lf 14630821978) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 680003) (lf 131407411994799)) (node (node (lf 2886000675) (lf 15436226662) (lf 2886000675) (lf 2886000675)) (lf 532543) (lf 50033349713947) (lf 141303419248833))) (node (node (node (lf 581639) (lf 3440955) (lf 581639) (lf 581639)) (node (lf 7315234853) (lf 126458467762266) (lf 7315234853) (lf 7315234853)) (lf 127007486189767) (lf 9445746397715736690848)) (node (node (lf 46731190542357) (lf 3424627) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608782372) (lf 14832771277) (lf 130857723322570)) (node (node (lf 14832345243) (lf 1187975) (lf 14832345243) (lf 14832345243)) (lf 104466222637226) (lf 121510599237781) (lf 1153054011731837136)) (node (node (lf 3557138469) (lf 15033171992) (lf 3557138469) (lf 3557138469)) (lf 35738356260897) (lf 53332555816989) (lf 3482023))) (node (node (node (lf 1679505) (lf 3342663) (lf 1679505) (lf 1679505)) (node (lf 3288719399) (lf 138554169589866) (lf 3288719399) (lf 3288719399)) (lf 114912455598217) (lf 892997)) (node (node (lf 2080579607) (lf 3441021) (lf 2080579607) (lf 2080579607)) (lf 1396149973103820838) (lf 16040730831) (lf 68727060930605)) (node (node (lf 10805829787) (lf 14630838362) (lf 10805829787) (lf 10805829787)) (lf 35738221977629) (lf 1777753) (lf 16711884985)) (node (node (lf 127004935774371) (lf 136350717116456) (lf 127004935774371) (lf 127004935774371)) (lf 141300197728441) (lf 123709890977997) (lf 3326223))) (node (node (node (lf 1302663) (lf 3359063) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 113813212455107) (lf 16040911015)) (node (node (lf 50031738724379) (lf 1187973) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542185) (lf 132505178595533) (lf 7584211051)) (node (node (lf 53330676293657) (lf 11275477032) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021021) (lf 66526426865689) (lf 1153060608667254972)) (node (node (lf 828759099802173604) (lf 119859250413626) (lf 828759099802173604) (lf 828759099802173604)) (lf 97322144410151951708749891) (lf 8265136760400524181660) (lf 3178785))))) (node (node (node (node (node (lf 548871) (lf 3227941) (lf 548871) (lf 548871)) (node (lf 1400875) (lf 136351925076026) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 123710025195727)) (node (node (lf 1695919) (lf 3539287) (lf 1695919) (lf 1695919)) (lf 62126769446959) (lf 129207314784459) (lf 843849)) (node (node (lf 10404369013426366930962) (lf 12080021509) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 66524279119897) (lf 132505178579145) (lf 7449960527)) (node (node (lf 123705863954589) (lf 12885426193) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472861) (lf 136904298930389) (lf 25636487230))) (node (node (node (lf 73733) (lf 3424565) (lf 73733) (lf 73733)) (node (lf 129205167022243) (lf 131954818023496) (lf 129205167022243) (lf 129205167022243)) (lf 954875284611965060) (lf 141302345490649)) (node (node (lf 1812127763) (lf 3457381) (lf 1812127763) (lf 1812127763)) (lf 3557187619) (lf 6241787981) (lf 59930564976683)) (node (node (lf 1946378261) (lf 15704342533) (lf 1946378261) (lf 1946378261)) (lf 34638576115739) (lf 51132995625029) (lf 1974385)) (node (node (lf 11208532131) (lf 16643981329) (lf 11208532131) (lf 11208532131)) (lf 4228341791) (lf 122610379350219) (lf 3162371))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 12684992683) (lf 126458870415456) (lf 12684992683) (lf 12684992683)) (lf 1035941177349128326) (lf 811043)) (node (node (lf 99516339626131) (lf 3375481) (lf 99516339626131) (lf 99516339626131)) (lf 103916265447573) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 14832345237) (lf 12080021511) (lf 14832345237) (lf 14832345237)) (lf 1548349) (lf 120960776315028) (lf 1153054011597390000)) (node (node (lf 99517413531813) (lf 16912449560) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779502624) (lf 68725718605853) (lf 3178765))) (node (node (node (lf 253969) (lf 3391821) (lf 253969) (lf 253969)) (lf 4228243495) (lf 972891882211819656) (lf 1892455)) (node (node (lf 10604437638) (lf 3383707) (lf 10604437638) (lf 10604437638)) (lf 1515577) (lf 16040714439) (lf 132507057873069)) (node (node (lf 12819095703) (lf 15704342535) (lf 12819095703) (lf 12819095703)) (lf 68723570810909) (lf 6510288969) (lf 208915598770268)) (node (node (lf 1035923583015338118) (lf 116560312827956) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9445602264933595545760) (lf 121510733455517) (lf 3375385)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309863) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 58827831894059) (lf 119859653066816) (lf 58827831894059) (lf 58827831894059)) (lf 46734412161093) (lf 123160269275294)) (node (node (lf 270353) (lf 3490139) (lf 270353) (lf 270353)) (lf 132503030849709) (lf 129207314768067) (lf 6912811049)) (node (node (lf 102814874558611) (lf 12885426181) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703145) (lf 8855446076609906966672) (lf 110620845065368920025317422)) (node (node (lf 1008894837821505680) (lf 14227767313) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 9298023808194401632412) (lf 136354476007636) (lf 141304224751809))) (node (node (node (lf 1122437) (lf 3359031) (lf 1122437) (lf 1122437)) (node (lf 1417261) (lf 123159530176596) (lf 1417261) (lf 1417261)) (lf 5302198343) (lf 123709890961617)) (node (node (lf 10403094675) (lf 3457387) (lf 10403094675) (lf 10403094675)) (lf 417811) (lf 7315628109) (lf 13355938164705535475754)) (node (node (lf 6241394717) (lf 16643981317) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051482) (lf 51132995510293) (lf 132507192107217)) (node (node (lf 1351717) (lf 11274616856) (lf 1351717) (lf 1351717)) (lf 106115691405471) (lf 122060556427418) (lf 3227907))) (node (node (node (lf 900799099506311300) (lf 3391811) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15906250925) (lf 138553498501216) (lf 15906250925) (lf 15906250925)) (lf 40136939708425) (lf 7181459523)) (node (node (lf 810733704834072708) (lf 3506553) (lf 810733704834072708) (lf 810733704834072708)) (lf 103366442524836) (lf 7449747535) (lf 7315742797)) (node (node (lf 2214846491) (lf 12885426183) (lf 2214846491) (lf 2214846491)) (lf 68723839311931) (lf 5973368855) (lf 203416228479026)) (node (node (lf 2751782947) (lf 109962437656616) (lf 2751782947) (lf 2751782947)) (lf 106115691389105) (lf 68725987057741) (lf 3293453))) (node (node (node (lf 385055) (lf 3260753) (lf 385055) (lf 385055)) (lf 11879702695) (lf 58829979623499) (lf 6912794663)) (node (node (lf 84628054144109948558278664) (lf 3506559) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 8120639541) (lf 53331750412361) (lf 139104396091565)) (node (node (lf 1318945) (lf 16643981319) (lf 1318945) (lf 1318945)) (lf 106115557187757) (lf 5973286937) (lf 141304224653533)) (node (node (lf 92919941079177) (lf 128654940913716) (lf 92919941079177) (lf 92919941079177)) (lf 1597507) (lf 139103322218709) (lf 3522841)))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 131954281152576) (lf 102816082665643) (lf 102816082665643)) (lf 97926090784102505085681668) (lf 1585320401323098192)) (node (node (lf 1319057) (lf 3375457) (lf 1319057) (lf 1319057)) (lf 106114751766697) (lf 1053962173263995074) (lf 991305)) (node (node (lf 120409073901723) (lf 14227767301) (lf 120409073901723) (lf 120409073901723)) (lf 105565532881064) (lf 5704933443) (lf 132507192058063)) (node (node (lf 2617548835) (lf 15033171985) (lf 2617548835) (lf 2617548835)) (lf 4362592315) (lf 51133398278219) (lf 141303956250849))) (node (node (node (lf 73735) (lf 3522871) (lf 73735) (lf 73735)) (node (lf 7315234859) (lf 136353669906516) (lf 7315234859) (lf 7315234859)) (lf 98531217785703672605851654) (lf 8302034753247350751392)) (node (node (lf 46730922074131) (lf 3482023) (lf 46730922074131) (lf 46730922074131)) (lf 33538661834789) (lf 14832738507) (lf 131407546245291)) (node (node (lf 10805813403) (lf 139271) (lf 10805813403) (lf 10805813403)) (lf 105016045559979) (lf 12544200348022960848916) (lf 141303419347153)) (node (node (lf 29140078370853) (lf 13422362648) (lf 29140078370853) (lf 29140078370853)) (lf 105015844126878) (lf 53332555817045) (lf 3350935))) (node (node (node (lf 9887797121271134814212) (lf 3342661) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8707709976289488486564) (lf 138553901154406) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 110514274869385) (lf 7315677253)) (node (node (lf 1677910035) (lf 3375485) (lf 1677910035) (lf 1677910035)) (lf 846777897163456660) (lf 12322920481182758551622) (lf 8389533805)) (node (node (lf 4228112411) (lf 14227767303) (lf 4228112411) (lf 4228112411)) (lf 68723570860077) (lf 1540279456575832086) (lf 206716306915384)) (node (node (lf 6912598055) (lf 126455112319016) (lf 6912598055) (lf 6912598055)) (lf 141300197744801) (lf 105180088500219139439820828) (lf 3244303))) (node (node (node (lf 1302673) (lf 3424597) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 12175256455500821782594) (lf 61029808136231)) (node (node (lf 84628054252200188107194376) (lf 139269) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3825541145) (lf 62128917192777) (lf 1135037413930401964)) (node (node (lf 35736342732825) (lf 196625) (lf 35736342732825) (lf 35736342732825)) (lf 103916399665309) (lf 53332287332377) (lf 140754468831420)) (node (node (lf 97318121808009) (lf 105565599039546) (lf 97318121808009) (lf 97318121808009)) (lf 5033746499) (lf 139103053717709) (lf 3277083)))) (node (node (node (node (lf 1597587) (lf 3260721) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 119860189937736) (lf 129205167038635) (lf 129205167038635)) (lf 117111747322053) (lf 12986944727638820388896)) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (lf 7084346957107568115856) (lf 5167996997) (lf 1925227)) (node (node (lf 981886983952629915) (lf 15033171973) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638710399003) (lf 679955) (lf 1080995317913796814)) (node (node (lf 3422871587) (lf 15704342545) (lf 3422871587) (lf 3422871587)) (lf 4362592303) (lf 1558296054712647754) (lf 1157563659344281824))) (node (node (node (lf 1122439) (lf 3522875) (lf 1122439) (lf 1122439)) (node (lf 7315365933) (lf 128657491050586) (lf 7315365933) (lf 7315365933)) (lf 127007486173379) (lf 9445746396616225063072)) (node (node (lf 46732801155093) (lf 3473779) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608782356) (lf 15906513101) (lf 130857723322538)) (node (node (lf 10805813397) (lf 196615) (lf 10805813397) (lf 10805813397)) (lf 104466222637210) (lf 119311307415701) (lf 1153054011731837104)) (node (node (lf 88253503491431971867082756) (lf 15435874328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356228129) (lf 51133398294605) (lf 3514795))) (node (node (node (lf 1417373) (lf 3195211) (lf 1417373) (lf 1417373)) (node (lf 4228259887) (lf 136355548954736) (lf 4228259887) (lf 4228259887)) (lf 119311039013001) (lf 892965)) (node (node (lf 204823) (lf 3473789) (lf 204823) (lf 204823)) (lf 1396149973103820822) (lf 13893198023) (lf 8389501005)) (node (node (lf 12819112095) (lf 15033171975) (lf 12819112095) (lf 12819112095)) (lf 68723839311925) (lf 6510288981) (lf 141303956054201)) (node (node (lf 127005338443943) (lf 138549740404776) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728417) (lf 139103322218715) (lf 3178773))) (node (node (node (lf 1433735) (lf 3408215) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 120410416455883) (lf 15503777959)) (node (node (lf 50031738740763) (lf 196613) (lf 50031738740763) (lf 50031738740763)) (lf 35737953542169) (lf 123709085573321) (lf 7584211047)) (node (node (lf 87045020344130017658339344) (lf 12080021521) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557138605) (lf 66526963769417) (lf 3129454)) (node (node (lf 792726454291169416) (lf 123157785346106) (lf 792726454291169416) (lf 792726454291169416)) (lf 13356277955) (lf 9298167940976811344028) (lf 3211553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x299651b855f1499 0x29942b18569145d 0x1a143488a5294cb 0x29543418a5e94cf) (w 0x278a533ca6714d3 0x2882535c2ef05ea 0x1d5a536c5690ada 0x1a445254a6f94ca)) (q (w 0x29ce17a8a1694e3 0x237253ac4010d79 0x29e63b38a778f76 0x1f5253dc7d500e9) (w 0x3c03a87ab11aa 0x29fe0ea81d714fb 0x1da2540c4890809 0x2a1636b8a8386be))) (q (q (w 0xcfa543c3a30f01 0x1ba40324a8986da 0x239c4174a8b8dd6 0x1f1a547c8c7151b) (w 0x2a4602b87a711a6 0x123c3614a93801e 0x2a5e3d3800e952b 0x2a6602b87ad0f91)) (q (w 0x9ec0d64a9b8faa 0x95425c8064953b 0x2a2a54fc6bf0d8a 0x17a40324aa186fa) (w 0x3c0de8a909547 0x2a963e188729523 0x2a9e5258683148d 0xafa554c7ab001d)))) (q (q (q (w 0x1af2555c7b9104a 0x2a9443e4aad898a 0x2ac606f82de955f 0x16ba3dec7bd114d) (w 0x5ac2d748a78232 0x2cc2994ab3867e 0x22ae45b88aa956b 0x2ade4de80bf13d5)) (q (w 0x2ae607180e114fd 0x1dd255dc8db1191 0x12e42d84abd8972 0x190c36686ac957f) (w 0x2b0e38886c49583 0x2b1632186c90d5d 0xb7a563c2270d89 0x20cc15f83c501d2))) (q (q (w 0x1f0c3dd8823108a 0x2b2615188e511d6 0x1eb43d58645001d 0x2af625b8abc9597) (w 0xaf2566c4c100c9 0x205a567c2a506aa 0x2b463fb88179162 0x2092569c3830eed)) (q (w 0x145429a4abb9576 0x216e462885a95ab 0x23344754ad78fae 0xb0256dc88115b3) (w 0x20e256ec02b0052 0x2b7e19688398f86 0x1daa406c8c51019 0x239c4724ae18b76))))) (q (q (q (q (w 0x21d2572c8c715c7 0x227c4154ae791b6 0xb04575c87915d3 0x2bbe3df887895db) (w 0x192578cae50ead 0x23243ab4af3870a 0x21d457bc7b915eb 0x2bee14e820295f3)) (q (w 0x1f044164afd862a 0x2bde57b8824905b 0xa741f64aff8582 0x2c0e46387569603) (w 0x2b56016802915a9 0x2c163dc88d90ed5 0x2324583c8db11b1 0x2c2e2fb87749613))) (q (q (w 0x150a586c5cb0a71 0xd3c3b54b0f883a 0x2c4e28985349623 0xcfa58ac02d0052) (w 0x23943c14b1786f2 0x1c043bf4b198f86 0x154c26a877e9637 0x2c7e5728782963b)) (q (w 0x2c644114b218eae 0x1fce46a87f29647 0x1fc2592c16b0769 0x1eec46547f191a6) (w 0x20bc4738844964f 0x2cae20f85429653 0x1c1433c4b2d8bda 0x2b6656c8780965f)))) (q (q (q (w 0x1923f6c89f0fd9 0x236c4514b318dde 0x209646d88249147 0x1874267c4cf0efd) (w 0x2cd641288469667 0x226a552caa511c9 0x9ec04447bb8f76 0x2ce65718896966f)) (q (w 0x209a59dca7710ed 0x1bb45984a7794ee 0x2cfe3768746967b 0x22825a0ca770ed5) (w 0x1c2c3bf4b4395c6 0x2d1e1c18778968b 0x2d263bf86fb0e89 0x1dea5a5c7c311ca))) (q (q (w 0x1b5c3b34b4d86f2 0x2d463a68534969f 0x2d4e43a88db1131 0x1f725aac355065d) (w 0xf8a3dbc0750f6e 0xb3a3eec30f053a 0xa45864b5786da 0xc3c5804b0d805a)) (q (w 0xa41518afe9603 0x1b5c3b44aff8056 0x2d6e473887c96b3 0x23fa5aecaaf0aa5) (w 0x23344404b5f81be 0x2d8e56d855296c3 0x1e0a5b2c4310f06 0x2d0c3324b67873a)))))) (q (q (q (q (q (w 0x1f0c4728b669687 0x2dae57188d696d3 0xe743c04b6d8ece 0x2dc657388c896df) (w 0x1e0a5b9c6cd124d 0xbd43ab4b758746 0x1d1c139873c96ef 0x2dee13e820296f3)) (q (w 0x1d5a5bec5631629 0x13145984b7f8602 0xe0c1684b318286 0x138c26c87449703) (w 0x2a8e2f58aa29707 0x2e163438689139d 0x2e1e511869b13ad 0x1a6c4ed4b89970a))) (q (q (w 0xe145514b8b944e 0x1de25c6c7750eee 0x2a8c0328b8f870e 0x2e465c686ef0dda) (w 0x1d125c9c69b1229 0x1a544e74b958e32 0x10925c5cb8b0d26 0x13042104b978982)) (q (w 0x1942fa86f68843 0xe1c5794b99898a 0x29543888a5a95e7 0x2cf25cdc6410c86) (w 0x2e763bc87770bf2 0x2e7457986ed1615 0x12d42124b0b8f26 0xe643c24b9f8802)))) (q (q (q (w 0x11d42378a928f0b 0x16842cf80fd0202 0x22ca5d0c20b0422 0x1d438787db112a) (w 0x2e9605f82be9747 0x26925d3c35f0ed5 0x1b343b34ba98d22 0x2eb621885529757)) (q (w 0x2ebe1ca834707d1 0x118a54bc7a9152d 0x26925d8c429080e 0x1a5c4c64bb38d26) (w 0x2ede05f8532976b 0x29e44654bb98a26 0x2eee183875694f3 0xaf23e3c7c700ad))) (q (q (w 0x2ef618082a50692 0x2efe4c0830f1311 0xb7a589c0bf1625 0x1a0c4d24bc18546) (w 0x2f1606f82e09787 0x5ec54dca9b00e9 0x1eb42068aa8978f 0x1eae46a87aa8f5b)) (q (w 0x5de0bb80bb01e1 0x113e2ab844f01e5 0xb841ce82a3177d 0x25e2554c2e705c6) (w 0x1f0c4178aa901be 0xb9c2ae8757118e 0x2540ff81cd040a 0x20ca5dfc1af0132))))) (q (q (q (q (w 0xe7456cc2dd15b2 0x26c04c87450df6 0x162458989909793 0x21d42ae8693131a) (w 0x5dc20887c69797 0x1e9c3f3898d0f52 0x264400787c30b12 0xfd4289851f105e)) (q (w 0x2f2c06f874f05c2 0x6f41518bc9134a 0x26244c08979036a 0xb9c3af83150626) (w 0x26a40ff8205039a 0x26404a808b177e 0x190c2ae893911f2 0x5de45d81af1342))) (q (q (w 0x1da21fac2ab0e9d 0xde44d684118d9a 0xb541a383f5130a 0x190c2ae85350166) (w 0x16244c885131342 0x1f9a3d3c69b131a 0x1e9a3d4c82f11ce 0x22ec43a81af0cc2)) (q (w 0x25f40dd898111b2 0x2a3c16f47a782ee 0x21d634c89a8905f 0x5de0bb897d0f4e) (w 0x1e9e06f839705bd 0x1d5a5dfc51d152d 0x1a644be820505ce 0x2f260d78099012a)))) (q (q (q (w 0xe8c1f483731309 0x23245e44bcb872a 0x2f262ae81770f72 0x2f3604c80950409) (w 0x1e403b83b707d5 0x26925e7c099012e 0x2d5c34a8bcf0f32 0x2f344be81bb1302)) (q (w 0x2f465e489a9035e 0xc444be81bb1301 0x2f244d48bd1062a 0x2f243ae89a897a3) (w 0x26342c5899897a7 0x3cc078804902fa 0x6bc1694bd58aba 0xc2406f8bd497af))) (q (q (w 0x26244be8bd70166 0x25f40dd898112f2 0x1db25e6c1af179a 0x2f4c5e64bd59676) (w 0x1fa45e489a917a2 0x14ca0bbc1770f72 0x2f2628985cb17aa 0x1a0c5e6c7511339)) (q (w 0x1f063e0884a97a3 0x25f2425c8f1078a 0x26404a8699040a 0x2f565d489a897a7) (w 0x118a5ebc78d0f22 0x1de25ecc5530852 0x2ed44d44bdb8bbe 0x2f7e37d877e97bb))))))) (q (q (q (q (q (q (w 0x14ca5f0c1730c39 0x2f444d24be38a26 0x2f9e1a3877a97cb 0x1dfa5f4c3950f05) (w 0x2d6c4114beb8dfa 0x2fbe289853097db 0x1d025f8c3470579 0x104c2984bf38df6)) (q (w 0x2fb65f682be97eb 0x37c3e1887d0aa9 0x15525fcc87317ef 0x119c5da4bfb81be) (w 0x2fc168898097fb 0x2be45f14bff8166 0x300e5ad88c69803 0x1862602c1bb0581))) (q (q (w 0x301e43e87c3112e 0x302606f817d0aaa 0x26740e9839d05c5 0x22143df88350ea2) (w 0x262406f85650aaa 0xc4c188897912fa 0x2f8a3dfc2e70a26 0x2fe62b280bf17f2)) (q (w 0x1efe3df89810a26 0x25e25aecb5d17c5 0x1efe4c885b50f7e 0x2ffc605c3470ed5) (w 0x1f0c43988d717c6 0x2fec2ef887d135a 0x1ec03b860f0c22 0x25e42b285130b6a)))) (q (q (q (w 0x232a3dfc9910f7e 0x5f43ab86190f76 0x2fdc46347bb861a 0x2fde2b185130f87) (w 0x158c5ffc2fb0ead 0x26a45fbc97917ee 0x14c23dfc9910f7e 0x14c25d8c5531762)) (q (w 0x104c606c553155e 0x22ea607c5130862 0x20d2608c87f11b6 0x2612609c885113e) (w 0xc343ab4c15867e 0x1af44d04c178afa 0x2be42994c198df6 0x23bc577853095f3))) (q (q (w 0x22a646688a89837 0x23ac419c8cd1065 0x2d9c60fc2dd183b 0x13dc30b4c21873a) (w 0x309605f82c09847 0x119a56bcad700e9 0x1d12613c09b012a 0x30a604d80990f16)) (q (w 0x2643a2876f0e81 0x1dfc37d8c2b8136 0x1eee2c187ba985b 0xb52617c3bd0c31) (w 0x3e42d04c318196 0x30d615182bc9867 0x226261bc1bb0579 0x18643b58c39960e))))) (q (q (q (q (w 0x30f65b5877e9877 0x1b1c37d8c3f8ece 0x1daa620c7470e8a 0x1a644be4c4396d6) (w 0x311e39186bc988b 0x310253cc6d714f1 0x1dfa620c09b0132 0x176c3084c498dfe)) (q (w 0x1efc03d80770c1e 0x1ee446c87668f7f 0x312e1aa876a8f73 0xcfa626c51b17f5) (w 0x1b1c3a04c4f868e 0x314e365876698a3 0x186262ac89f1139 0x1ca44d24b399672))) (q (q (w 0x26041c183e90f26 0x1dfc04c80971776 0x262430b8783072a 0x11e2394c61902fa) (w 0x12741fb84f917d6 0x222c43e859f0aa6 0x232446388db11ce 0x234c42f886b0e52)) (q (w 0x1d43ea87d311aa 0x186430b8173099e 0x9ac28d89390116 0x2f62394c7830efe) (w 0x21ae04d80951102 0x233444d88eb0e51 0x164c28d844910d6 0x26643aa89790aba)))) (q (q (q (w 0x2672394c53b0b6a 0x22045fd486b8d0e 0x315e44d8bd9919a 0x146c4d284f70c2e) (w 0xe541a0898498b3 0x1e2407c82070652 0x22b447785a10d5e 0x221446d889f1116)) (q (w 0x1dcc3218bfb10fe 0x1c443a389a10d8e 0x2642da8c290df6 0x1e2c28d855d0136) (w 0x227c4778c2c8653 0x26742188553110a 0x146c62c83290aba 0x1ca44d48589131a))) (q (q (w 0x26642ae85b512f2 0x16402e85fd0c02 0x2fec4bc4329932a 0x231c473887d0e53) (w 0x1d5c4ca851b0aba 0xbec4bc4c2d8aba 0x1d2616cc2d18b3 0x2ae416e47d78fae)) (q (w 0x304c16f4ab985be 0xbcc5fd839d18b7 0x2d8c3bf4c5d81be 0x318637f843118bf) (w 0x236c103883b0659 0x2f7c6148bb298c7 0x14c443988e711ca 0x2644301898d0826)))))) (q (q (q (q (q (w 0x30b44d485870b16 0x16402e85b50a36 0xca6194855d132a 0x21e643c8ae9057d) (w 0x14c2574c4910d85 0x1e3431e4b7196e2 0x30b621485529853 0x30561ca83991829)) (q (w 0x3062632c6fb0f01 0x167c3bf8beb08d6 0x235c473888911ca 0x269437c86d70ece) (w 0x26b402d805d0f2e 0x1c444d048e58a36 0x26436386cd0e82 0x15c44bc4c198136))) (q (q (w 0x2334440855318cf 0x146c60c876711ba 0x26944ce84670852 0x1a5c3488685131a) (w 0x26544d680950b6a 0x23944d4809b0652 0x180431e89950b6a 0xca404b805900ba)) (q (w 0x3052300c7bf0136 0x23bc2d0878301f2 0x227446d889f1116 0x308a472c51b1132) (w 0x15ac4bc4c158ace 0x263461384290aa6 0x23ac4668881182a 0x16d428d88e516ce)))) (q (q (q (w 0x1e2c4d287710652 0x26644ca878f1312 0x2f2a472c6010bde 0x30aa5e5c099012e) (w 0x1e403d86e30e4a 0x308e04d80990e8e 0x26943a888e50c02 0x2b943bf48e597a2)) (q (w 0x11a420d8446984f 0x25449e807b08ce 0x10a45fe4c698136 0x23ac46688810aa6) (w 0x25461586fb0efe 0x265428d83290136 0x18042f789990ad2 0x26a45d488e51352))) (q (q (w 0x30a45ea460191ca 0x17f4301863d0f22 0x16402e83290c02 0xca63df809b012e) (w 0x20da300c39507d1 0xbbc4174603909a 0x20cc16f482f8546 0x1d1a472c8dd106f)) (q (w 0x1a244be4bfd8d8e 0x2e9c17488e49853 0x1faa635c39d0546 0x1a1c4c647eb919a) (w 0x227c477877e98db 0x23344524c6f910a 0x31c64668876914b 0x104c3b38b3b0a61))))) (q (q (q (q (w 0x31d64d28c738dae 0x21f6473887d0aad 0x31b631e858b18d9 0x1d444ce87971785) (w 0x1743028c6d1787 0x1efc04d809700b2 0x2632636c751133a 0x1d444ce85890d16)) (q (w 0x31a44c64c7798da 0x31ee4ce868b18f3 0x31de636875118ee 0x1d444ce868718f1) (w 0x23bc5b34c7998da 0x5f430c889d113e 0x26b462087991312 0x16d463c855d12f2))) (q (q (w 0xca463685db1332 0x308a44ecc77134a 0x227644e878b0ea2 0x2f92611c0e917c5) (w 0xa9415e489d913a 0x21dc4408bb097cb 0x1bec3bf88eb119a 0x1a5c4d2898d1856)) (q (w 0x29944c885130d22 0x2542da85df0bca 0x22744d483290136 0xc401a854a90ef) (w 0x1d3c60885529763 0xc40a28b3c9857 0x124e20084929883 0x2fea3e9c8d30fa5)))) (q (q (q (w 0x16c21fac3f51822 0x190c5284c118276 0x1a1c50e4c6d8c82 0x15cc28a8bf498ef) (w 0x27ec4fc89ff13fa 0xc401a85488ae7 0x28743438a3097eb 0x2cde0218b3698f3)) (q (w 0xb7245dc8bb0e9d 0x31f617882ab072e 0x34263fc4bf0a19 0x320616982cf028a) (w 0x154a641c55f17dd 0x192642c61d099a 0x192643c5f30bea 0xf0a644c5f90bee))) (q (q (w 0x292c4ff82890732 0x15bc2ab4c8b93aa 0xeac3c14c8d81be 0x1dac0968618991f) (w 0x324646e889b0ba2 0xec61d980830761 0x1921d9c5b50c31 0x16ac12a813b157a)) (q (w 0x17943bc8c938b5e 0x18402f86f4992b 0xaac1d1832e992f 0x216646988589933) (w 0x1bc637880630de5 0xbbc4f3836d07c5 0x4ec54f46f385ce 0x28c264dc345067a)))))))) (q (q (q (q (q (q (q (w 0x23ac3bf4c9d8d0a 0x1b1c2838740993f 0xdbc51c876900ca 0xf8c3c9834706e2) (w 0x32864c8891907d6 0x328e3ce850b0e89 0x28d2652c51b1459 0x1a0c51a4ca78dae)) (q (w 0x32ae2b889b89953 0x4dc0c74cad946e 0x327451b4caf82ba 0x32ce1b683e69963) (w 0xf8e19f8caf07c5 0x1dfa65ac2270679 0x32bc19f4cb78e0a 0x141c5fe87689973))) (q (q (w 0xdc41b78a3900ca 0x1da25fec34706e6 0x2fea65dc8db11b2 0x7340fe4cbd95b6) (w 0x330606f89b8997f 0xcf2661c5bb0ecd 0x6a40e54cc58356 0x15642148680998f)) (q (w 0x22042aa4cc98df6 0xdcc3bb4881919a 0x33363a68bfa9997 0xcf2667c3470679) (w 0x97416e4cd1844a 0x231442a425d84be 0x32e665c83e890ab 0x2ff23d5c7ab001d)))) (q (q (q (w 0x314a5fec9911232 0x21fa629cbeb16d6 0x304c2ac4cd3960e 0xa8c06f82ed05c2) (w 0x335e0b083ea99ab 0x336639f84bf0e89 0x28b266dc6330e8d 0x1b2c3b44cdd8b76)) (q (w 0x236c46c8b5899bf 0x338e28d855299c3 0x1f3e02b88950f9d 0xb82672c5ab1459) (w 0x4cc15f4ce78e9a 0x2ec1b382be99d3 0x9ac13482dc8177 0xd942e7805684d3))) (q (q (w 0x33ae3b4876706ce 0x1744676c3670ed5 0x33c6124822a99df 0xcf23e9c7d300e9) (w 0x1b9c0324cf3843e 0x2cc43bc4cf58dca 0x59419f4b318eee 0x33e63488a3699ef)) (q (w 0x1bfc5188cfb8ea2 0x32ee65d88c899fb 0xcfa67fc685146d 0x89403280890216) (w 0xcf42838501043e 0x44419f4d018e82 0x23643b385bb145a 0x160c3ab88c911b6))))) (q (q (q (q (w 0x33d41f182e71372 0x264448c8d010d8e 0x28bc14e86fb12b2 0x28e43cc8a370f3a) (w 0x340667e8a350f26 0x23543e486cd19d5 0x23ac64780750faa 0x232c46d88cd11b2)) (q (w 0x279c2c187571192 0x255c173830f1372 0x1c1c1f1898f122e 0x26446808a330e12) (w 0x28e43cc8a37053a 0x28d43ce8a2f0f26 0x15a1f1ca1d19fa 0x1f2467586d50da6))) (q (q (w 0x1c1c03a87d511aa 0x1a5c1f147c999de 0x33f451a8799146e 0x23344658a6e87c7) (w 0x28dc37d8ca111ba 0x29be34b8a1c8fab 0xf741ef86f30faa 0x1e643ce8a3707c6)) (q (w 0xf7667e8a35053a 0xf741f2831519f1 0x32e46518a3487bf 0x1bec1ee899107be) (w 0xf9418a8a3714de 0x1d4451843df87ba 0x1bce67e8a3487c7 0x24641b7806519b2)))) (q (q (q (w 0x1bec1ef83711322 0x4dc1f343dd87ba 0xf7414e86f287bf 0x28d434183e287bb) (w 0x22b2379c79907c7 0x1bcc65847d591b6 0x22b63488a348de7 0x23344134ca1946e)) (q (w 0x16c2658c2bd104f 0x1a0c5184cb98d72 0x33e614e8ceb946a 0x33f651a8cfb19d5) (w 0x2994680caf10efd 0x1a5c51b4d03946e 0x28743438a310ea2 0xc5467c83e49a0b))) (q (q (w 0x33e63798a3119fe 0x1b945198c3d0821 0x28d414e85070e8e 0xdbc51c80650d06) (w 0x33e41a3837306e2 0x264448c8a310de6 0x33e63a886f387ba 0x33fe46e8b270ead)) (q (w 0x3402683c3a90f01 0x3282656ca37195a 0xbec6814ca199f2 0x1e7451b83dd1372) (w 0x22b2650ccf91942 0x1d4451b83e5053a 0x32b267cc6f31942 0x1d4467c82e707ba)))))) (q (q (q (q (q (w 0x32ec3ab4cad8de6 0x28d461e8bfc9977 0xf743a88a370d22 0xf766568ca10de6) (w 0x28d2457c8b7115d 0x1bcc1ee829d19f6 0xbb455843dd9a0a 0x1cfc26e87468de7)) (q (w 0x13a426d874497fb 0x32b637187769943 0x339267cc68b1439 0x23643b385b50b76) (w 0x23663c188e911b6 0x2cc61b98b3107d9 0x80c10281a703cd 0x2364517858b009e))) (q (q (w 0x1b1c6508b311472 0x1e645c18bfd0ec2 0xc543a883e3053a 0xebc04483951232) (w 0xf744ac8991075a 0x236617d89b887c7 0x23ac46688cb0eae 0x28dc1ca8cab0f06)) (q (w 0x2cc21eec3dd07c6 0x160c59043e38f26 0x5f417f83c49197 0x339612182a09663) (w 0x8aa67dc57117f5 0x2e7a681c1c3038e 0x12d42494b9f806a 0x32be04b8cae8927)))) (q (q (q (w 0x72a0e4c0330391 0xd421341cb8066 0x108e01a8422884f 0x79a212c0350849) (w 0x26415041e78086 0x34e01880d28543 0x7920f1c04303c5 0x10407241e58086)) (q (w 0x10602080e681cb 0x13a073c097031d 0x25c0c9404f807e 0x13601f804c831f) (w 0x6320c8c0970321 0x26414f418d812e 0x34601880d08327 0x143a067c031019d))) (q (q (w 0x26c286429f8136 0x111602284448a1b 0x1102221c0450885 0x1142234441808a) (w 0x143e04d8510888f 0x1082288c035172d 0x26c63f4421806a 0x31fe04c8ce4972f)) (q (w 0x332a672c31116ad 0x9146634d058f1e 0x30e01480c2998f 0x13e2025c0270095) (w 0xb420b44f98126 0x10de01e8436882f 0x6fa0ecc03b03b1 0xa406241bf8056))))) (q (q (q (q (w 0x6060478180818b 0x5fa0c1c08f0305 0x244145417f811e 0x2dfe2b48b7e8517) (w 0x2cba57fc2ef15fd 0x16246344b2f8c92 0x2e463c98b9098d3 0x2b2253fc03b14fd)) (q (w 0x1ebc0074ac985da 0x1ec63d8800e8f5f 0x3a3d9c7b3001d 0x1f3402b400f8f6a) (w 0x1f2e3e580568f6b 0x1d202bc7d100ad 0x1f6c03a47cd8fb2 0x56e3fd815a80eb))) (q (q (w 0x6923e8c8050349 0x206c12041a59006 0x1f6642883fc8483 0x12c21fec84f07f9) (w 0x21a426b44b190ce 0x1f6e45f874e89af 0x1d3a3fdc8b90e9d 0x23043a74803917a)) (q (w 0x1d3e461874e900b 0x22120d2c8b70349 0x227c447481b913e 0x135e44f84d6909f) (w 0x20fa3f7c84d0fdd 0x21340ad483f909a 0x1f4642687d082b7 0x2222120c84d0481)))) (q (q (q (w 0x239c3fd484d91ce 0x20ee46d883a8ff7 0xff2428c8db1115 0x236c25843fd91b6) (w 0x219e46d88ba8963 0x200a3ecc8cd0fb1 0x234c4044803919a 0x204646988109013)) (q (w 0x217a409c8d51025 0x23143f0485f91aa 0x201e46288068fc3 0x207a3d7c8c50f5d) (w 0x22c4431481f9162 0x21a6458886e90c7 0x1ed23d8c8b10f61 0x22c43e647b59162))) (q (q (w 0x1f9644a87e48f9b 0x1d23d9c8950f65 0x210c3fc4075912a 0x3e421800e8ff3) (w 0x8a02bc84300ad 0x23d401140818102 0xfe01f80229087 0x8a021c0430045)) (q (w 0x1f40114045808a 0x1fe03f802280fb 0x8a437c93b0045 0x25740114885927a) (w 0x222e4a680229113 0x8a447c9450045 0x2504011489592ca 0x22c64a48022913f))))))) (q (q (q (q (q (q (w 0x8a45bc9550045 0x25c401148b992d2 0x22f64b080229177 0x8a45fc9750045) (w 0x256401148c192a2 0x8e4b680229187 0x22200bc0170111 0x6c04440198032)) (q (w 0x23401b804a8037 0x13e017804e8097 0x31fa026c02f0099 0xcc663408984da) (w 0x210e0128842918b 0x21ba01fc02f007d 0x23f4442486f91f6 0x222648e8888910b))) (q (q (w 0x223a445c90d1115 0x249444a488f920a 0x227e480889e912b 0x22da458c9091161) (w 0x24a445c48b7922a 0x22ee49888ba9173 0x22fa45ec9211179 0x244446048bf926a)) (q (w 0x230e48c88c29183 0x303a011c92d0045 0x157c5e448cd8ac2 0x1af412486c491a7) (w 0x236e247840491ab 0x239e15282fd186d 0x121c2d384230a85 0x9440e448f5891e)))) (q (q (q (w 0x19247dc2d305a2 0x24a62d385e711aa 0x1be249ac1bb159d 0xb8249dc6bd11aa) (w 0x29dc3b4493d8aa2 0x25061aa86d7126a 0x25164f5856913e5 0x2526526856b1389)) (q (w 0x2536200841d1275 0x1afa4a8c5691179 0x16ec4f449558486 0x2d3c3b4835513d6) (w 0x1efc2f1892892b3 0x15240a385429253 0x15a42b889bc92bb 0x259606f89ba92c3))) (q (q (w 0x26ba4acc6d712b1 0x2522178c2f105e6 0x1604514494992c2 0x25a65368a4d138a) (w 0x25b6040807d0c1d 0x182e30680850c15 0x1836019803105a5 0x1c8c4b8c0830c1d)) (q (w 0x1b3452c497589d2 0x2d9c4fb4a6d8dae 0x1ec03b860e9793 0x30de0b2811a981f) (w 0x186a5e4cb751791 0x136c2874c7f82fa 0x34265ba89b2998f 0x1012685c1690081))))) (q (q (q (q (w 0x8a2686c4e509c2 0x21c27086c511aa 0x344667a86bc9a1f 0x344e1138cf50d7d) (w 0x6b268acb75140d 0x26ba68bc27904fa 0x156268cc2fb05f2 0xe041684d1b81be)) (q (w 0x13c454d4d1d819a 0x15a44ea4d1f89ea 0x326a690c7570d32 0x1a5450b4d23844e) (w 0xf0a693c9cd1a4b 0x119a694c397069e 0x290a695c4db09ca 0xb72696ca4d0b76))) (q (q (w 0xd244734d2f8556 0xbe417789c891cf 0x23ac5938d211a63 0xc144f14d3396ea) (w 0xc044e44d35939a 0x2a6a180cd350616 0xc2e30c8b330b92 0x29ea599c51b0aa9)) (q (w 0x1a644e54d358fe6 0xe6459188e69a6f 0x3fc3fe817e9a73 0x28409380bf152e) (w 0x191432385a10c32 0x34f61a88a929a77 0x34da602c0bf1809 0x34ec5f14d339a66)))) (q (q (q (w 0x31c4401885118aa 0x345447588e911de 0x16dc28a82a51a72 0x25bc5218a0713e6) (w 0x28dc4978a4d13ba 0x274a68aca651a66 0x19044334d338d32 0x34fe34c89c89a77)) (q (w 0x14c26a0c6411461 0x35162e48d43882a 0x2e41a88a970f8e 0x2f9432286470182) (w 0x2b9c41288670582 0x23a45ba4d47854a 0x256c48d8d471a93 0x144c0dd855f1326))) (q (q (w 0x352e51d89d305d6 0x353621b800f10b9 0x2002268c03d09a2 0x132c0bf847910c6) (w 0x2d6c44b86170c32 0x2e407f84d10aa6 0x104c20a80c1017e 0x190432286470c86)) (q (w 0x2f8c47385a10b3e 0x21444338ad50a62 0x14541528ae7104a 0x1ed440048638b6e) (w 0xd446a8c17f1a9f 0x2f9407e849d017e 0x16842cf8be311ce 0x1d3c4468aef105a)))))) (q (q (q (q (q (w 0x14541528803100a 0x35326a9c0930376 0x14c45f184130172 0x191c3228641007a) (w 0x40424e8d3c9a9b 0x16842cf8be501fa 0x21cc43d884d105a 0x354c32286471a9a)) (q (w 0x133401e81bb0a2a 0x2d7c0a882eb0126 0x154c2aa86170c32 0x16dc431887f1132) (w 0x1d4452348638a2a 0x34f615288670c82 0x101426184c10ee9 0x34f46a44d53957a))) (q (q (w 0x23a2431c51510c6 0x35565ba8d3d90ce 0x1d445238d578c82 0x145443182a50abe) (w 0x35663a889d690c7 0x35244338d5b8c82 0x352c28a88631abb 0xe1c5454863854a)) (q (w 0x13426a5c7750ef2 0x355c5184d5f8d36 0x218c516851b0ea2 0x191c2684863854a) (w 0x1a242684d618c82 0x358e6b088670562 0x29ec43386470f55 0x1dfc1d2832709a6)))) (q (q (q (w 0x154c40d88ef0f06 0x103407f81011ac6 0x14c42d0859f0826 0x157c6a48ae710a2) (w 0x25fc4f485b70a2a 0x27244f58907128e 0x10da193c86313ce 0x15cc2988449081a)) (q (w 0x27f428a89ff0b6e 0x494081486393f6 0x13e26b1c151014e 0x218c22484150dfe) (w 0x223463885730a62 0x21c43fb8d630b42 0x9ac3db87cd10ba 0x1e0c3bf84cd02a2))) (q (q (w 0x154c2aa86170c32 0x252c43f889911d2 0x27f428a85b71306 0x218e4fd89ff0abe) (w 0xa9c6b1c7af0fe9 0x35840aa88670206 0x40a6b2c5530aaa 0x134c1358d679a6a)) (q (w 0x1e0c3bf861902a6 0x206c5ad88ef112e 0x103406080b91aca 0x2f8c2d0859f0892) (w 0x2b9c42885730a62 0x16dc28a855f10c6 0x252c4c189e113fa 0xc9c4ff89fb1216))))) (q (q (q (q (w 0x1a6452643279a2a 0x1a64521457393aa 0xa94433486393a6 0x274434c8a369a2b) (w 0x35ae34c89d69ad3 0x35b64e4869913e5 0x6c00b80191111 0x35942cf4d6f932a)) (q (w 0x1dda6b2c8510b42 0x17dc6b8ca8b15e6 0x35526b9cd4b0bf2 0x28446b98a490c86) (w 0x27544f58d39054a 0x35d652789211332 0x35de049808f0c39 0x1dfc26a8ad7086d))) (q (q (w 0x31b256bc03d074a 0x1b8c6934d799ae6 0x5fc1818be49a4f 0x1d4452b431f863e) (w 0x27c18180c49af7 0x1f1c1a882c317ca 0x35f615285bd0b72 0x168430c80fd063d)) (q (w 0x1f4c3f188011afa 0xe943bf84d50f9a 0xc7e0ac8d77007a 0xd446bec7e10f95) (w 0x3845f282c1018a 0x16f42dc82eb17f6 0x2d7c0dd82a50a36 0x36061758be49aff)))) (q (q (q (w 0x1d445d8899d1af1 0xd1c6c04d838c82 0x1e0c47588270ef2 0x16d43208d7b0376) (w 0x35dc6bf85549b03 0x201444b88231036 0x146c2928d810ff6 0x4046af4d7f854a)) (q (w 0x15542d0859f16be 0x23a45b088510aa6 0x1914320851b11d6 0x23a43c14d5f8c8e) (w 0x23ac6af88029b03 0x146c1d18d7f0f06 0x2fac4ed4d5f854a 0xa946af8d5c9aff))) (q (q (w 0x1a544f84d5f8a36 0x2a4a6c2c7750dc6 0x8bc24e8d878202 0x167c30b85a102f6) (w 0x36142da83b31912 0x23a4477885118aa 0x35cc4f183990f06 0x1914323864313de)) (q (w 0x260448389090a36 0x200a1d9c97f128e 0x1e0c6c2c8eb0556 0x27d41d98d898746) (w 0x35d428d8d5f1392 0x2fd46bc43b38a36 0x357e6c1889d0ea2 0x357c6bac7511425))))))))) (q (q (q (q (q (q (q (q (w 0x2dd447588030c82 0xa946ae82a51a72 0x36226aec55d0a36 0x35743a889ed0c82) (w 0x355c52b4d5d8a36 0x35744fa82a50ea2 0x1f8a1d9c51b0766 0xd4c6abc0c50f62)) (q (w 0x2f9416081cf01be 0xe8c17582dd05be 0x20cc401851d0a3e 0x190c5ba88eb104e) (w 0xa945078d73147e 0x27a45228d390376 0x256c48e89d3132a 0xece29283b31236))) (q (q (w 0x29246aec64310cd 0x28446908d731192 0x293469c851b060a 0x24844cc89d51476) (w 0xc7c2aa4d5f854a 0x35e65ad8c550aa6 0x231c467882510a2 0x249c1828d211192)) (q (w 0x2b5a6c1c78314b6 0x22642a98d770d36 0x1914320874910fe 0x233a56bc783074e) (w 0xc1469088c71af2 0x963c180251262 0x26a41f4830517e1 0x946b980970132)))) (q (q (q (w 0x360c56b882510a2 0x190c3a482a50a4a 0x1e0c1ca8d390376 0x26a46b98a5a804b) (w 0x2b940124ad79262 0x2b5c18285691a42 0xc7c3c140258c86 0x2b8c62a85530aaa)) (q (w 0x233c412885116b6 0x348418fc8c9118e 0x286448783050ad2 0x14940dd8d39004a) (w 0xe6458f40258e92 0xc044e68d2115cb 0x24144ee89d91ae6 0x96321802512fa))) (q (q (w 0x28fc6b98d39141d 0x9448e89d3132a 0x3482012cd5f0c86 0x146c6aa491d860a) (w 0xe9454d4995854a 0x26544314bf1874e 0xc7a012cd6d004a 0x15a448e81bb1a72)) (q (w 0x298c49989df0a36 0x945228a4f13ea 0xc7419385250766 0xc7e474877e804b) (w 0xc9e324870510ce 0x1fd21d9c3a305bd 0x53c08280c50fc2 0x2cc41e281250142))))) (q (q (q (q (w 0xf0a092c2bf065e 0x34ba431c28905fa 0xe8c17581d3183a 0x1f04478491d96ea) (w 0x28724cac7831662 0x2882690c55f0ace 0x34866908a2f0ac2 0x20f44468ba10659)) (q (w 0xd440db82bc9aab 0x357e1828756836f 0x16e4279c4f30c2d 0x360e1a482be9af3) (w 0x193c6c5c52110cd 0x266c4b18a9a9b1b 0x148e29187ae9b1f 0x2a5a5dbc577176d))) (q (q (w 0x11e26c8c5170a32 0x5fc30d849d0996 0x1eac00787ff10ca 0xfec69c86430c8e) (w 0x167c07e810101fe 0x2eda6c9cbb70b42 0xc0c576c0bf15da 0x365e3418a409b2b)) (q (w 0x31546c94d99947a 0x23bc638880310a2 0x6da6c9c8eb11d2 0x172454c41b7854a) (w 0x6ec6a34d9b8b9a 0x291c37f8a4a9a8f 0x367e41f88f09b3b 0x30426d0c6fd150d)))) (q (q (q (w 0x130c21180650802 0x2ec42a3854b0b12 0x30da608c2550bca 0x2af42d88c37815e) (w 0x3254608814500ca 0x1de43ba82551762 0x367c1974c118bca 0x3e46cfc783192b)) (q (w 0x303c1c685af1796 0x9541a3831d00b2 0x303e2f287790eea 0x30426d1c4e10925) (w 0x303e152831d181e 0x35c26d2ca8b0eed 0x35c66a585e90bd6 0x28345c886951469))) (q (q (w 0x369e48c89911a72 0x324e3bc8c930ee9 0x303e6078da713a1 0x277c3a8891d14ad) (w 0xe641a481249b4f 0x20ec4758827054a 0x49647887c111d2 0x303e0128c0f1b4d)) (q (w 0x1d5c059855d0a8d 0x369e4138b27057e 0x35cc5c88d7f13b1 0x25f43c18399139a) (w 0x152a6bfc5e51762 0x2af426185b1186e 0x369c180838715e6 0x27746498d7f11d6)))))) (q (q (q (q (q (w 0x2ec4152831d12fa 0x17943bc83470eea 0x209c0dd8be4986f 0x17943bc834711d6) (w 0x138469384929aff 0x4ec0a285b10a96 0x2ec44c4838d1926 0x17943bc877504aa)) (q (w 0x2e445f58a5e9a4f 0x17945d889a915ae 0x1e0c1cc8d270d32 0x30dc6bf8c37063a) (w 0x2e4434a8a5e95af 0xc1417e89a91432 0x17945d88c3715ae 0x30de34c89d095af))) (q (q (w 0x298a56bcad71ad1 0xcba693c9df0d32 0x10a6b4c2bf024e 0xfa26bfc01b002e) (w 0x2b5c6934da782c2 0x34d256bc025181e 0xf0c050810504b6 0xd24197832d057e)) (q (w 0x23ac41382a50732 0x23c43e088e91076 0xd4c06082be981f 0x35c44ec4d35854a) (w 0x36ae28988029b53 0x11b436c84f50961 0x1ed4206828b0b92 0x1fd43fb87af103e)))) (q (q (q (w 0x1cc0508199020a 0xcbc1968be5057e 0xe641a48c0f0786 0x1f04474883b054a) (w 0x23ac4138d3511e2 0x276c3418d5888db 0x11b4258c9cd1722 0x240c4be897b0b2a)) (q (w 0x154a36cc943120a 0x275c28988030cd2 0xb9c3b087510aba 0x23ac5b082a50db2) (w 0x2fc4d746698efe 0x19a41a881bd0586 0x1dfc4758827054a 0xd240ba83c48cd3))) (q (q (w 0x24144be84b10db3 0xe9c3bf88f10f82 0x144c2aa46698cd2 0x19a417484b0903f) (w 0x36a2258c90512fa 0x25f45c889db0dfa 0x6f42364669920a 0x25ec2ca8be50db2)) (q (w 0xd241cc89431206 0x23c43e088eb104e 0xe643c182e908db 0x12c43348c0f939a) (w 0x356610e86be8963 0x36a628b864f1005 0x17ac4888b3d1a49 0x35dc6a886189b5b))))) (q (q (q (q (w 0x36c63a88a529b5f 0x2e44492c7511249 0x36c634a86891b62 0x8526d9c5eb171d) (w 0x284a568c10515a2 0xe343bc4db58dfe 0x36de02c805b113a 0x2f944118ae31791)) (q (w 0x36e618e8777068e 0xd1c1a48dad0ef1 0x2f226d6c82717ca 0x36b44758dbb863a) (w 0x12c40dd8db90962 0x16ba6d6c31d1b6e 0x36c42584db781f2 0x23ac4138be49b63))) (q (q (w 0x2f2c3bc8783068e 0x6ec6d68db1113a 0x12c625882eb0962 0x27341cc846d0f05) (w 0x205c6d4821488db 0x205e3fa87f70f5e 0xd241e181eb17c9 0x209c47887c10732)) (q (w 0x15d43ab41eb91d6 0x2c9c0f58a19113b 0x133c30b41eb91d6 0x1ffc3e98d9b1797) (w 0x30140bf4da98ffa 0x34d40db830b1b52 0x2324467882518aa 0x253c48785750eae)))) (q (q (q (w 0xe941cc8a19130e 0x7ac1528783074e 0x34020f5c4b108da 0x105429c430b8aea) (w 0x1f4c53d87c71b36 0xc2e334830a88db 0x14ac33286c71719 0xc2c4ee452b8e92)) (q (w 0x351c29582c08617 0x23ac47488a5104e 0x26a4498892f054a 0x6ec3c189a712de) (w 0x296a295c52514ca 0xe8c29545398c86 0x12c40f5830b0d32 0x276a185c2eb03d7))) (q (q (w 0x1a5c4e7452b8d22 0xc2c69889dc8cd3 0x2f8a0f5c4b103d6 0x7ac012430b90f2) (w 0x351c47441eb95ae 0x144c1d184b18f06 0x24cc4d589730abe 0x12c62af84b0980b)) (q (w 0x277c1758c0513bd 0x366e0d58228980b 0x7ae56b81eb1809 0x24845c886951495) (w 0x1c145244ad79332 0x36a669c8a10980b 0x7ac52789d515ae 0x191c5654025804a))))))) (q (q (q (q (q (q (w 0x1a243a889ec83d7 0x27c437f89ec9597 0x36b632189ee95af 0x272469f8acb13e5) (w 0x209c49a4025804a 0x312c6dcc8dd1b63 0x2d8e5b18b449b7b 0x14ca6dfc4d50aa5)) (q (w 0x4126e0c5190172 0xa9469a82bf0172 0x371658c88d69b87 0x37262e58dc79896) (w 0x6dc11b8adf1045 0x370c3f887c695bf 0x6dc625832f0ba6 0x209c583883b1a6a))) (q (q (w 0x8526e5c8eb11d2 0x68c11b87cf1032 0xcb42e985d50d4a 0x2c1c41d8c4b0ed2) (w 0x1e0c47588e91006 0xa941aa8dcd8a26 0x20f26e7c997123e 0xd54132832d1b62)) (q (w 0x372c3c04265854a 0x247c152835504ca 0x16546e782eb132e 0x1bc6e6426593aa) (w 0x372448f899704ca 0xa9401283550746 0x2843fb810484cb 0xa940db82bf0f6a)))) (q (q (q (w 0x373634c896e9b97 0x373e28f80a70aa9 0x2f940db81b11525 0x20ac3f680f29ba3) (w 0x375634c89a69ba7 0xa401380df01e5 0x1a9635282149baf 0x133c2e78d510c39)) (q (w 0x1c1452a44cf9796 0x376614d87469aa3 0x133e54c84cf14f5 0x312279c5cf09e5) (w 0xa9456f4d7d9afa 0x33bc53b80ba95bf 0x5542e78dca9bb7 0x20ec16f8c4b065e))) (q (q (w 0x23a44138833160e 0xa941aa878311d6 0x37764c789170b2a 0x235c41388391ad1) (w 0x377441cccef11ba 0xbac6b4c2a506aa 0x3d402484f89bbb 0x55416f4ddf8c3a)) (q (w 0x20ec56e832f1b96 0x23ac47488271066 0x312c2e78dd50f06 0x37862ca82a506aa) (w 0x37826f1c5831775 0xd5441c4de19b8a 0x1b2c6ef4839854a 0x5540a780c5042a))))) (q (q (q (q (w 0x1f8440c806f00e2 0x1f2c3e78dcb10da 0x151c2ae8d771532 0xcb40d880b30142) (w 0x2b745f282bf065e 0x1fac413883b18aa 0x1e0c47588e911de 0x1da42da85cf15be)) (q (w 0x20e415283551896 0x16546dccdb91bbf 0x6445d4ddd9bba 0x37761758ddc9bcb) (w 0x414208806f0429 0x1f3c3da88190fee 0x8cc0cc80a10b9e 0xafc625832f065a))) (q (q (w 0x209c583883b17ca 0x20e43c188eb11d2 0x240c4bd82a506aa 0x37a600c888e9bcf) (w 0x379c6f5c2ed135d 0x165401283a31bba 0x1ed44484ddd84ca 0x209c41e45d78bae)) (q (w 0x4ac099832f057e 0x1da42578adf0bae 0x371415283551896 0xe8c1758997123e) (w 0x16540128ddd13aa 0x29c082426584ca 0x24dc00740a782aa 0x3e23c886500ae)))) (q (q (q (w 0x24d2448c5bb1b8d 0x2b7e01283a31646 0x274c6eec3a31121 0x9456f8de793aa) (w 0x172c66e4adf84ca 0x379c1758ade99bb 0x22c2132c265004a 0x260400b801b0032)) (q (w 0x379e0be83c495bf 0x12cc2864ded869e 0x37c637087689bdf 0x2f2c1ab84a91535) (w 0xe9c3b587670c2e 0x35b26f9c783074a 0xe646f64df584ca 0xece15583b29bdb))) (q (q (w 0x185c0bf84a91a9d 0x153c69d4d4f8c32 0x74c17280e31a9e 0x1d4415583a313da) (w 0x2ac26a7c97f120e 0x353c1d182ab05ee 0x1d9c588835706b2 0xcb26a7cb070ed6)) (q (w 0x37de1ab8769046e 0x193c38384710d59 0x2a5c53d8765042a 0x73c0e8832f066a) (w 0x34bc06d80d7014e 0x20444d882f705be 0x37dc54c87c70fe2 0x173c2e882ab0746)))))) (q (q (q (q (q (w 0x20ec3ea8c551a9e 0x23a44778833160e 0x16546fa8b7511d6 0x251c48389eb1392) (w 0x35e132802512fe 0x23bc4198c551a9d 0x35b45ba88eb11d2 0x27ac06b89e90b76)) (q (w 0x9601282651392 0x275206bc35319d1 0xa9406b41d18d32 0x4e405780ce81af) (w 0x1874253861884cb 0x5fc3e6880088e3 0x20060b285b082ff 0x2734674c7930a55))) (q (q (w 0x37d634c89de9a9f 0x16926fcc4790b49 0x16826fdc5a10942 0x2dfc6a74dfd81fa) (w 0x2dfe4758b270d32 0x353e52f869513b9 0x353a6ffc3a31561 0x492700ca190f26)) (q (w 0x27747008e0385fa 0x2dd45bf85250b2a 0x20825bfcd27004a 0x96c14580c50fca) (w 0xafc11c80fd0202 0x2ef4197832d0786 0x273418083990692 0x209c15289db0f26)))) (q (q (q (w 0x1f04474883b11d6 0x1a644e9869111e2 0x2dfc6f18525004a 0x37d45ba88eb164e) (w 0x2dfe1a48b308fcb 0x16f46fe4bbd8732 0x1e4c69c8a189bfb 0x298c4ee80251a9e)) (q (w 0x33a418047e58fca 0x1a644e885750eae 0x357a180c8eb164e 0xc044ef8a390aea) (w 0x351a180c8eb164e 0x25bc49788e90a26 0x299451b89dd134e 0x945ba87e50602))) (q (q (w 0x33a418189c499d3 0x943f2830113ba 0x3782180c57316ea 0x15ce1d188390746) (w 0x2c1c567865f0ed1 0x2dd447588e9104e 0x1f96177830106aa 0x27742b98d2d1b79)) (q (w 0x1f840624573949a 0x277417585729073 0x16aa180c3010fca 0x380c3c145739002) (w 0x1e3c69285950a4a 0xe8c01283010f16 0xb740e98d7a8fcb 0x1e0c475883305d6))))) (q (q (q (q (w 0xc0415283a30fca 0x200634e8a0a8fcb 0x23c43e08bbd1a49 0xc043c5878f16ea) (w 0xe643c14ce9804a 0xc043c78dba9a4b 0x363410a4d47804a 0x3143ef8811152e)) (q (w 0xa1405081b11a9f 0xcbc19681b702f6 0xf141e182bf17ca 0x285c1cc834905fa) (w 0xa94520896b1256 0x19044014d5f9076 0x1e3c48e8d749af7 0xe641a488629aeb))) (q (q (w 0x1f046af8d7510c7 0x23ac47488f1104e 0x1e3c3c58ce91a8e 0x33a62928301004a) (w 0x29843a8868d14ad 0x33a40128d478f32 0x353a6afc3010fca 0x6c407e8101050a)) (q (w 0xcb41978bbd0786 0x1f045f282bf036e 0x23a447888271076 0xd2417e878311d6) (w 0x29146af8a1b0732 0x1f9467489731266 0x370a3f2c2a50a4a 0xa1405081b1102e)))) (q (q (q (w 0x2f94197832d036e 0xbf436c83c3057e 0x24ac50b83990692 0x209c1528a3512d6) (w 0x1b661fc8436850b 0x261c48785130961 0x1a0c50944b1929e 0xe8c17584b0902f)) (q (w 0x1f041428863141a 0x23ac47488f11076 0x285a142c5951b76 0x364c6dd44b19a72) (w 0x243c4a785150b6e 0x218e1528a0d141e 0xf0c674cb191089 0xe641a482fd0512))) (q (q (w 0x1e2c14284b110c6 0x144c2a942858f1e 0x351c69c8a1a8963 0xc0401287e5050a) (w 0x4961748124850b 0x353a3f2c5250b2a 0xafc130819d0466 0xcb41748c2117ca)) (q (w 0x20ec197810101fa 0x274c15283490732 0x209c3e08bbd0fca 0x1e0c47588e911e2) (w 0x27341cc89431206 0x9418089df0f1e 0x200a3f2c525050a 0x303c4e985151ab6)))))))) (q (q (q (q (q (q (q (w 0xe64152878311d6 0x1f944e8878f139a 0xc04012828513be 0x25ac28e8dd0850b) (w 0x1a9410a88670d96 0x372c3e383331022 0xe942a3855d1aee 0x2d42da85cf074e)) (q (w 0x377c3b481b10166 0x2b7415f81b71896 0x2c1c41d8c55159e 0x23ac47488ef104e) (w 0xa941818ddb16ea 0x1e64292828506aa 0x6c62ca8301004a 0x270a0dbc0931a3d))) (q (q (w 0x23a458387690dae 0xa141aa81b116ea 0x6c618080250f32 0x1f964748b0712b1) (w 0x6c43cc8ddd1481 0x218e0128301050a 0x6c443187e516e9 0x14742a941b1850a)) (q (w 0xe8c4488db88fcb 0x26d2431c5250606 0xe8c44887831c06 0xa140d8852510c6) (w 0x1da42e58ca68363 0x29dc15f48639896 0x29de1818ba492b3 0x1e0c4748b0710c5)))) (q (q (q (w 0xbf46b4486386aa 0x37244488a0d145a 0x6c41d188630f32 0x6c61428301004a) (w 0x218e1aa8ce111d1 0x1e0a607cb071061 0x1494092486390c6 0x276c3c18799139a)) (q (w 0x941d1889110c6 0x4960d882850602 0x235c448cae316e9 0x172c68fcc4b194f) (w 0xa140d8812513a2 0xbf46748c8a824b 0x1e2c50883990692 0x6c64ea831d0f1e))) (q (q (w 0xafa142c35516b1 0xbac4a042fd904e 0x1a960d186a49283 0x293c4ea89411495) (w 0x49401283010362 0x6c43cc8da88363 0x94180812513aa 0x4962f28546804b)) (q (w 0x14c20d8c42d0fc9 0x5f406243018a2a 0x25062da8546885b 0x35b2645c3991bcd) (w 0x12d42114d39804a 0x150c6a7c4011a8f 0x2f9e2da8be69ab7 0x207a6afc68313d9))))) (q (q (q (q (w 0x308e5b08c711846 0xd5c36ec6dd0ed1 0x17441ac876a9ad3 0x2b2e56589c89adb) (w 0x14d2012c0251a72 0x1a6452f4d39817e 0x146c6ae4d758d2a 0x363602b88709abb)) (q (w 0x155a6c9c64910cd 0x18f26d4c03d0072 0x321a6dcc0970136 0x36ee6a58da5070a) (w 0x18fa6dec5ef0a8d 0x1efe04b809b0f7e 0xd448c85ef0a99 0x1efc6dc4dc38062))) (q (q (w 0x36e638187808f7f 0x17d46dd43a5874a 0x14ac4ee4dbb9a96 0x2474529452b9aea) (w 0x247629586950ea2 0x35d620184df0881 0x151a6e4c1eb0ff5 0x372453d4dcb8bb6)) (q (w 0x374612a838c9b93 0x146c4e88c1113a5 0x1d444eb83270a26 0x24144be8dbb13b2) (w 0x376e152831d0f1a 0x1ff440481d91841 0x2fc40181810c82 0xa1c6de89d10a26)))) (q (q (q (w 0x2cc0938199029e 0xafc5f283c50786 0x1f0447588270c26 0x20ec197832d11e2) (w 0xe64152878311d2 0x276c6ed89cd0692 0x6066ed89cd05d2 0x2744143c2ff1749)) (q (w 0x209c0c08587135e 0xe641a4878311d6 0x6061528ddb139a 0x277a3fecaef1009) (w 0x94295891d0302 0x202641f88e28303 0x247646b884d0b3d 0x1e0c47582eb1b61))) (q (q (w 0x1fbc4434ba58746 0x374c47f4c2181ea 0xa40138b5f15ba 0x36c65b08556804f) (w 0x6026edc12b0bad 0x10bc62f4ba5974a 0x8cc10a4c5f8e02 0x158c40f4ddf8332)) (q (w 0x2eec55d82be9bc3 0x218a55dc57d017e 0x6045d289db0746 0x2b605680ce8303) (w 0x18fa431c5150b41 0x208c1604ba58a12 0xd42a64de78ff6 0xaa415f4e018062)))))) (q (q (q (q (q (w 0x99c1704e03816a 0xa9c4334e0585be 0xd946f84e078c8e 0x2a460da8a909be3) (w 0x382632382a71005 0x266400c80171179 0x383624f84169c17 0x16c2707c1610319)) (q (w 0x176c13285af11ea 0x1d2c15e48f59b96 0xa8c4728a829c23 0x9dc67848e5873a) (w 0x84a678c33f0686 0xd12709c261033a 0xe4a70ac33f048e 0x385e19f8345048e))) (q (q (w 0xb7c555caab1061 0x386e2b28bb89c33 0x20c270ec13d0685 0x15ac68d4e1f90ce) (w 0x388e285863e9c43 0x119a712c3ff088d 0x21e429a4e278a16 0x38a62898565017e)) (q (w 0x34e628985651a71 0x1454715c5b7176d 0xdf426180649c5b 0x17943bc877506f6) (w 0x130c3ba4e2f9822 0xdec1be8c8900ca 0xb7c1de80f09c63 0x21cc43d8a8d0fde)))) (q (q (q (w 0xe241c58acc877b 0x19243dc7770eea 0x29f2566c3890716 0x1bda719c433086a) (w 0x222271ac06100be 0x207c28d88c31822 0xb7c41a881b17f6 0x54009801101be)) (q (w 0x13842d848fd91fa 0x2fec5578bb69c6f 0x235a71cc55f0a26 0x10345494e3b8ff6) (w 0x2d4c30c4e3d882a 0x38fe2af817d1772 0x2fea720c56518b9 0x144c2b280bf17da))) (q (q (w 0x390e341889497db 0x223a6e9cdd30581 0x390c0114e458d2a 0x19143238a969c87) (w 0x392614e82049c8f 0x2484725c50b08d1 0xbc0198e489c9b 0x394634b89149c9f)) (q (w 0x2b9c43386570a61 0x394e34c888e8caf 0x1d9a297c52f0581 0xb7232bcb070cae) (w 0x17942a54e55873a 0x39665d888c29caf 0x4c00885b50b96 0x89435f4e5b802a))))) (q (q (q (q (w 0xea413487809cbb 0x39861aa8cba9cbf 0x77c731c2910501 0x12942538bee9ccb) (w 0x222428a8532894f 0x4c00885b50bbe 0xc1c55d4e67802a 0x39ae1d387829cd3)) (q (w 0x8a736c36d0679 0xc441694e6f8d06 0xcc1c182d49ce3 0x1fec4634e738062) (w 0xc40198e709ceb 0x1ed442083689ce3 0x39de348802286d3 0x23f273cc0e30aa9))) (q (q (w 0x316c5fd48fd8ad6 0x227273ec0df1cf7 0xfcc23b4e7f9612 0xb9c465889e9d03) (w 0xcc73882d31176 0xc400a80130022 0x371a465c90d0746 0x248446588b11cb6)) (q (w 0xe8c00a80130022 0xbb448048cb921a 0x20c441289349b8f 0x371c15580df05be) (w 0x540098011111e 0x4c0088315113e 0x1e6c1d18761002a 0x37c05f8e189d07)))) (q (q (q (w 0x3a0c2c38919113e 0xaac00a80130022 0x38666e383550746 0x1d5c741c891118d) (w 0x14b470088c29d0b 0x5400980110b6a 0x208a296cd1f0aba 0x3a1429682bf1122)) (q (w 0xd546e38e191176 0xaac00a80130022 0x22461878e528a5b 0x4c008803305a6) (w 0x1d9a68fc031002a 0x347c4844e018ba6 0x39c44984d1f8a5a 0x232c29689091a3e))) (q (q (w 0x161c6e1452d921a 0x5400980111186 0x249268fc5131197 0x20c45584dc38c82) (w 0x227c6e18e1990ce 0x5473988b11b8e 0xaac68f80130022 0x23f268fc90d0746)) (q (w 0x23f648683a30556 0x23f26e1c6411855 0x347c490890105da 0x22fc3c78e731162) (w 0x4400980150a5a 0x22c47418de291fb 0x5400980111ce6 0x15f47418bba9a3f))))))) (q (q (q (q (q (q (w 0x4c00888bb1162 0x5445f8e73002a 0x2ec2458c0110026 0x347c4908dc78bde) (w 0x22ec45f88b11186 0x22c600a80130022 0x2e4a68fc5630ead 0x2e4e01a802f1c96)) (q (w 0x14b447e88b11201 0x196c433452d921a 0xdac3da88409163 0x243607c833e91fb) (w 0x392e3c185a1072a 0x395e01a80311cad 0xb02738c6550581 0x2bbc41685350cc2))) (q (q (w 0x3932739c8050e9e 0xbc3ab8de30aba 0x2a345e24e4d806a 0x73444f8e4d118e) (w 0x44019829d03fe 0xa8c01780150026 0x7346644e4d85de 0x300c2ab4e8785c2)) (q (w 0x393473b4e898eae 0x393600a80130022 0x36e1d580db05bd 0x394236ec3650db9) (w 0x1c1c3e94e4d9c9a 0x447268e529d17 0xb32726c0150026 0x3934484836d1122)))) (q (q (q (w 0x5400980110066 0x393a166c52d0062 0x24b43448905062a 0x25643b4452d8d06) (w 0x24c429689249123 0x1e643b042cd859a 0x3cc3d482e08a5b 0x1dac1a38e4a8f53)) (q (w 0x2c1c42888eb124b 0x2fe2726c87f16c2 0x1e343bc4e4f8a2a 0x441a3835f117e) (w 0xb7a746c0150026 0xafc4118a8d073a 0xc42a68919017e 0x37c15182e9006a))) (q (q (w 0x1536166891106be 0x2fc2b288791771 0x21e42a488c290f3 0xd4018854d0b6a) (w 0x22fc1af82a305d2 0x24440088013002a 0x1fb4227454d859a 0xafc411882b16b6)) (q (w 0x245405f85131c52 0x15742c3858b1232 0x4445f835f0a9a 0x244417480150026) (w 0x113e06f82a3059a 0xba474683bd1ccd 0x37c15182cd1222 0x113c4658565017e))))) (q (q (q (q (w 0xba422788cb17da 0xef615182cd1222 0x3c43f38b5b103d 0x113e0be82e9017e) (w 0x37c2b582cd1222 0x222428d8c5c8a9b 0x15ac2a688c31cae 0xa8c00a80130022)) (q (w 0xb3448883bd1242 0xef44ca89209057 0x5441588bf06be 0xb3448880110026) (w 0x20ae72d8920877b 0xb34488839d0779 0x2ec42a68918877b 0xb3448887bb0b6a))) (q (q (w 0x4c00a83bd1176 0x2c245bb454d8022 0x371c45f87bb974e 0x153449083bd1176) (w 0x244400880150026 0xef445d8571059a 0x222600a80130022 0x3002465c35f1575)) (q (w 0x222448c857d017e 0x244417483bd1176 0x440098015059a 0x4455d8e589113) (w 0x245615180150026 0xd1c3bc87911ced 0x248444485b5122a 0xba41de88bb0a9a)))) (q (q (q (w 0x5400982cd1222 0x10343d749158022 0x15142c28e509233 0x230c2da80350062) (w 0x22ec48a88bf1196 0x244417482a3077a 0x4400a8013059a 0xd62a689211112)) (q (w 0x154a1dec6fd0f01 0x38c16f442f885e 0xe6e15182e90736 0x24022a6cd3b1061) (w 0x9fc1da4035806a 0x232e40681d89113 0xf0a48acbf51185 0x8e61ad82bd0472))) (q (q (w 0x2d9a5d8cb69118d 0x30064198bf591d6 0x371e28a85c10a65 0x227a728c5c10ed5) (w 0x54009801101be 0x305c48a4e5785be 0x244400a80130022 0x248248ac901059a)) (q (w 0xa240be892d1726 0x223c44f83c50786 0xb4c16a8313068e 0x212446889151262) (w 0xcc72b88330c06 0xc400a80130022 0xd448482cd1222 0x2424173860c925b)))))) (q (q (q (q (q (w 0x15945fd460d806a 0x24b6306892c9caf 0x3966166839d1221 0x1034298492d925a) (w 0x399e1a382d49cb7 0x3a3644f80df05c5 0xcc747c37905a9 0x2c7c48a4e918062)) (q (w 0x3a4e1668911073a 0x24c41898b93111d 0x4400980151d26 0x2424018803305a6) (w 0xc4c4824b93806a 0x24541e189310512 0x23744718b270f82 0xe7430680351212))) (q (q (w 0x8c5ac82cd1222 0xb4c16a83471726 0x3a4445f80310066 0x242449682ab1116) (w 0x440098015006a 0xf140be8900920b 0xd1c3b588e30f82 0x241449082d51056)) (q (w 0x24440188033073a 0x3a4445f860d059a 0x242449682ab1116 0x440098015006a) (w 0xcc3ae82d29057 0x20ac01a89090062 0x24160e682e29203 0x399a04fc09f1525)))) (q (q (q (w 0xd448480310066 0xbc01981fe8063 0xabc28c8866805f 0x240472988ba8067) (w 0xd600a80130022 0xd401781cd1d19 0x1f0401883c30506 0x1d5c46388d1151a)) (q (w 0x157430682cd1222 0x240445d8e591056 0x4600a80130022 0x4e0cf81970579) (w 0x1e0a00acb07108d 0x13a435e402f82a6 0x155a01ac5ab0063 0xe8454d41538a26))) (q (q (w 0xb3637d86be833f 0x1cf2078c17d01e1 0x1c143c045198a06 0x20ae45882c08c1b) (w 0x3972423c43119c5 0x162c29648b18e3a 0x6d415382c09203 0x6e40d98a929213)) (q (w 0x6e63ca8dba8367 0x2a42488c7110d01 0x6e248ac415081a 0x51c16841b98022) (w 0xc443c787791243 0x24b61c586911176 0x3912498c51318b9 0x722548c0230626))))) (q (q (w 0xa8454882cf0406 0x1bac03f803f125a 0x2a2c1c586e30046 0x10e0088043110a) (w 0xb4416a83130391 0x39da442c1470543 0x10e02188bb0dc6 0x39a496c13d0239)) (w 0xa918286 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(7,17613853160288775911932482322849480708),(8,133),(9,11363464596172608692259),(10,3121473),(11,927837191354343568),(12,927837191689978000),(13,927848737300267152),(17,1080970574069645424),(18,123157383282747),(19,396347557091360773),(23,25635856415),(24,1062978719642673354),(25,229254751756307),(26,8707921669664318021834),(31,106663500726409),(32,1294487),(33,76473302905768810835624082),(34,896322989347455108),(37,145140367032329),(38,11275468937),(39,13422952585),(43,15089778950057228369924),(58,14942214005766452543494),(62,873787398823231620),(63,873794545850138756),(64,932351786366419076),(68,131954281685163),(79,12629004707939542162535598595466379268),(83,1270064574820999191),(86,98966516719765),(93,93091900048575593386844185),(97,10182836931263069331474),(98,10182981046451145187346),(103,98966516703378),(104,116558702747794),(105,116560313417877),(107,11363613216609780801565),(109,1396146674166128665),(114,1237138),(115,123156108132508),(120,693275741697858330437659836436),(146,1139531116745236628),(169,1540279456777158678),(173,15975159608603635302422),(187,128657424261157),(191,1582186419313723367543556622385158),(192,1080962877890191413),(193,10625756967207516225564),(198,105563922088092),(199,123158188531868),(200,123158188531870),(201,864788446912544936),(207,12961514582984054673821333534338498564),(210,128451984121095870547787811),(216,188022394527811),(217,1541626550355567458638367574507524),(219,2292152470062705267505270049783812),(220,1139539913442074768),(223,10773132750418941878306),(228,94569275629730),(229,98967590576290),(232,123156577591392),(236,10847144907794660253730),(241,95668787273890),(242,126455515512999),(243,126455515504802),(245,1769969080590188548),(284,792374714829109685930913316909),(288,130870204740245898366631972),(302,1396146674166276143),(306,12080865429),(308,1396176911138701359),(322,1711436585461309493),(323,93090424349585941761245209),(325,11216124826914795126824),(335,1080987069898670284),(336,9187325324954648723604),(358,129758144053359),(376,11274821689),(382,15532428756830967447572),(384,12544200351321898524740),(389,227807566732758231721431154708),(399,3407982),(403,58830784970802),(404,14832844945),(436,1541621604640814286542195166150660),(461,170428664815647),(466,210014304690223),(472,12886466746),(473,170428262187030),(478,210014305083454),(494,954869236425367636),(495,77378373754336014710841499),(497,626470504780319687255820206212),(506,441401147497340953),(510,126034132625999394608021571),(520,208915598762044),(523,11953868503918762827842),(528,995412079304810690),(529,112163609419970),(530,116561924366530),(531,116561924391109),(534,683372221236001323004608028690),(535,1540279456575905865),(539,12027736546106405347394),(544,113263121064130),(545,126457260597442),(546,126457663258823),(547,126457663250626),(551,29319698135453436379078678),(566,31057991499217333532818073915550196949525066727428),(568,1585320401054572576),(585,128656686538949),(595,1531272257522507853),(600,188022394626118),(615,2341916595533227747800914502388030386405109006376332476420),(616,252562438029986288850331385860),(619,15827801855187573358662),(633,12987070831177165807689),(636,12396716465226540220488),(646,1008921229322191048),(647,1080987069898670280),(648,121510263562434),(652,9445818464107209957583),(657,119989245278008415965200388),(661,16644964520),(662,1121528812863496376),(663,762599174861357561160967536676),(668,136355146301539),(678,170980971003954),(697,120960977551519),(747,1947341606001797778061369811271684),(768,9445602263833278414911),(769,3547447),(773,15034212570),(774,210013902397502),(811,126035128795223068785655858),(820,109962438058024),(850,10994750414719189090347),(876,12027736557651680100423),(878,1711436585461260333),(888,138554573168874),(889,1396149972902494233),(916,188026219855954),(935,237501088940082),(962,210014103412795),(979,11437274092115052609561),(980,217894373720547091092858896392),(981,14499438098204019703812),(982,118780098034396914232901636),(983,14647012050793696116740),(984,14794586003383372529668),(985,14942159955973048942596),(986,14794631044877875544068),(987,15089787958356128956422),(988,229256563884124),(989,4612231004565740724277),(990,3481957),(991,140752589619345),(992,3547457),(993,207263848087577),(995,14315015698961427202052),(996,517249969158873018266992701427225173475332),(997,14610163604140780027908),(998,14794640053176776130566),(999,14942204997467551956996),(1000,130869835760325128897200163),(1001,14351918195407746891782),(1002,3416427),(1003,14610172612439680614406),(1004,127243058445614023782727747),(1005,233103042428978),(1006,72844901930781155104465056),(1008,3252501),(1010,188022394503235),(1013,3449113),(1014,3514649),(1015,3547417),(1016,3186971),(1017,3219739),(1020,3350811),(1021,227055728476210),(1022,187473309876274),(1024,900825486174191657),(1025,231453774987314),(1026,235302065684530),(1027,3252517),(1028,3121467),(1030,3252519),(1032,3186987),(1033,3219755),(1035,126456723021888),(1037,3514711),(1039,188022394626070),(1042,3416373),(1043,3449141),(1045,1032535083077694282964859764756),(1046,3547445),(1047,1697923584133341206),(1049,3449143),(1051,1896049531741945878),(1052,14647093112288856678418),(1053,3416379),(1055,3547451),(1057,106663500726277),(1059,1540287703517167689),(1061,14130498728526183071776),(1062,3383643),(1063,3514715),(1064,3416411),(1066,3252549),(1068,3187015),(1069,3252551),(1071,3219787),(1073,1558296054712672282),(1075,229254751731762),(1076,3285329),(1077,15436226633),(1079,106663500726289),(1082,16644186153),(1083,16980353169),(1084,27808430067875769167003673),(1085,77380587570795390316970116),(1086,1860035030119137302),(1088,231453103898646),(1090,75263786578667493039292573),(1092,131404525985950),(1093,873800593164091450),(1095,873790697559441448),(1096,37782916629923850497703956),(1098,1035934577795940454),(1102,1693419986855043128),(1103,106663500726296),(1105,3416421),(1106,3449189),(1107,999920078253678739),(1108,3449191),(1109,3481959),(1110,131955623403604),(1111,3481963),(1112,1062978720179380399),(1115,900826588974825544),(1116,1053948976305422442),(1117,1116999371088609400),(1118,1008912980031717472),(1119,1135013769598091388),(1120,873803891698974784),(1121,954869784503271508),(1122,12080996517),(1125,14647174186978827886626),(1126,56631023542345),(1129,4612172460519162609684),(1130,130857655943341),(1132,116556353404985),(1133,1058466322244468931),(1138,4612172442925030350870),(1139,1387144423317872681),(1146,71032693923599713257980084),(1149,828761848514101396),(1150,2515206977083842388215272709423108),(1152,9187564039926101582008),(1154,1396207697866981398),(1156,1387139475112747028),(1158,104466222637083),(1160,1085496718316322982),(1162,1724175668055445663579429754945540),(1164,119989023854011543407607812),(1166,1715922041670615114),(1168,995398884091404445),(1170,945901050732883060657507491922),(1172,71939757241209307021353092),(1174,995415375020777618),(1176,396363500815269913),(1178,11363757331797856657449),(1181,9298240007917838893258),(1182,11437355163505415045158),(1184,118761551200349),(1186,1117015864970518580),(1188,16644833369),(1190,76171182144862936817508547),(1192,8265015132419829735513),(1194,1071986469458288813),(1196,14056689230934203318292),(1198,118761551593629),(1200,15033376857),(1202,14630469655),(1204,136354475868249),(1206,8265145754402283470980),(1208,123160269275311),(1210,1080995317645312223),(1226,3578961118364319522841),(1330,136354475966553),(1331,16644964582),(1332,136355549855864),(1333,105565196853305),(1334,131957099831405),(1335,116561655308372),(1336,131956428709984),(1337,1080969471806275641),(1338,1071986469458452675),(1339,93090424327064095132295193),(1340,207266331369564),(1341,14462598659850004201478),(1342,1582191371073917402547305542893572),(1343,255039224581416696507137130500),(1344,986402131136774339),(1345,1711436585125814325),(1346,1711436585461358645),(1347,25636487227),(1348,869299194237984922),(1349,9335119983611806351492),(1350,3383607),(1351,3088695),(1352,123160134688926),(1354,1062978719374139562),(1355,14351864145614343290884),(1356,14499483139698522718212),(1357,1582216129875072045039775274549252),(1358,860283747505045667),(1359,71939757088058877915824260),(1360,76473302905766062459060356),(1361,9335047917222749143172),(1362,3137877),(1363,131956832206944),(1364,11437814584549449187350),(1365,11474145060614866092052),(1366,1071985918763180234),(1367,2810197),(1368,1396149973103820825),(1369,8117553784117240520858),(1370,12544457057050414456914),(1371,1008905279020638229),(1372,51509674117993261889267648626373476356),(1373,36573142260081830683623449),(1374,140754468577483),(1375,1067474072664383642),(1376,1630371791967707210),(1377,1085496718316355754),(1378,1630365194897940522),(1379,1071985917487964323),(1380,14130498728526183047193),(1381,136901278629940),(1382,9334971339537013407876),(1383,11363757331797856657444),(1384,17614096474918247351157474233877225490),(1385,1153060608667033781),(1386,1531273906991308805),(1387,1080990366486618164),(1388,495430047629721638),(1389,3137879),(1390,1387139475112869893),(1391,927840490963058740),(1392,1711436584387829820),(1393,3383679),(1394,25300574267),(1395,3416405),(1396,71335294308875746953150634),(1397,2793781),(1398,1967621538214139726163142689194009),(1399,3514709),(1400,210564597612600),(1401,9334971341736573534340),(1402,228706539470904),(1403,169882667384888),(1404,36573400640615597048528916),(1405,8892199939422498898056),(1406,9187564022331767832712),(1407,66526359494661),(1408,77380144655277889508679840),(1409,226507516215352),(1410,229256563753020),(1411,3416445),(1412,3121529),(1413,9335137985918170955908),(1414,12544348973408136634373),(1415,990910679573176515),(1416,1711436584052072507),(1417,12544182333623511719961),(1418,186922882998277),(1419,1139515171880214682),(1420,3383358),(1421,25636511823),(1422,1720563080050131023),(1423,3088446),(1424,66526359568440),(1425,2531390),(1426,122608432963758),(1427,3449209),(1428,2629943),(1429,990910679573176521),(1430,1013428677710029001),(1431,1612347497383510054),(1432,96717644530288698296016921),(1433,188022595977238),(1434,2629941),(1435,927846537807249552),(1436,1724931989771583520),(1437,3121493),(1438,9335137999109827461252),(1439,9445872508950126633136),(1440,169882935853116),(1441,1724938037488025636),(1442,25636429903),(1443,1153060607593291957),(1444,1720515811318825136),(1445,1860127399767310512),(1446,1139540462862295221),(1447,208915598811228),(1448,12544182333623511703572),(1449,2892117),(1450,94905288805022433649508378),(1451,869297544769216676),(1453,3383639),(1454,3394597273064513781780),(1455,188421),(1456,3449175),(1457,463919145634357318),(1458,463919145634308158),(1459,3129409),(1460,3383361),(1461,3137917),(1462,210564866211932),(1463,25636487233),(1464,13909259411126936551492),(1465,128651249950725),(1466,3129403),(1467,206716306915393),(1468,1153054011597389999),(1469,8818372426333370523784),(1470,186925097590789),(1471,96717644530288698228908057),(1472,1139516820946329748),(1473,1153054009651191984),(1474,13423149159),(1475,126457260343398),(1476,15436677288),(1477,16107765928),(1478,77380587570807485750182020),(1479,1153060607593291933),(1480,9335137989216705839236),(1482,9445818460257039810735),(1483,1067476271016558792),(1484,71637488901824698408632452),(1485,1117025214779031651),(1486,77380587593322185016606852),(1487,14228742341),(1488,57491281263333675548262985215131041796),(1489,2271904730338006148787891343589382),(1490,77380144799410672119685280),(1491,1711436584052072501),(1492,16107315321),(1493,208915598762076),(1494,1540287703315791945),(1495,9445602257235134111805),(1496,3088449),(1497,16107315273),(1498,13422960761),(1499,102762273749971679968665625),(1500,12544200349672429494297),(1501,1693419986250801177),(1502,11806353092076055732249),(1503,14351940706808008589316),(1504,1396149973103845398),(1505,141303956119697),(1506,1396146674166186009),(1507,132042519879907102740454599140095184388100),(1508,25637159098),(1509,14094897792715420532815),(1510,16711295078),(1511,1153027619962683537),(1512,16711295089),(1513,101166076797049),(1514,16644964497),(1515,141304224555153),(1516,231453103898649),(1517,1153060607929049276),(1518,16644636817),(1519,3129583),(1520,12986944725439259861017),(1521,1531274456747122708),(1522,11363464597822077575204),(1523,139104059367485),(1524,3129535),(1525,25636511851),(1526,3136216739298148761625),(1527,1531274456747122756),(1528,1582216135013560243774555336785924),(1529,1085497266528452719),(1530,3440705),(1531,9731776597),(1532,414377900465627161),(1533,188022394601497),(1534,1153054011597381808),(1535,206716306915353),(1536,2547777),(1537,3088727),(1538,1053965465556934752),(1539,1544788004676763680),(1540,3579082729849386180633),(1541,208919893876828),(1542,3394597273064513781828),(1543,3121463),(1544,77380587629354282248519824),(1545,2810167),(1546,1585329197751697481),(1547,1693419986049572889),(1548,1085494513521107053),(1549,14130620340011451170884),(1550,3137847),(1551,1724912745901867046),(1552,103668635911130597608833032),(1553,15532572889613376692249),(1554,93090424309049696622772249),(1555,3088494),(1556,11275477095),(1557,441401147497431090),(1558,188029843734610),(1559,106389051208817215619457085),(1560,959370086870974611),(1561,1558330689396105298),(1562,1387141674337476644),(1563,116559507824724),(1564,3121505),(1565,4612122918174683791392),(1566,3121262),(1567,68726859595868),(1568,9335137999112042094736),(1569,210564866080828),(1570,11275477113),(1571,72544257098552911486075054),(1572,25636511847),(1573,1711436584052023349),(1574,188022595977241),(1575,104466155257917),(1576,1085498366040080493),(1577,68727060914268),(1578,3514721),(1579,194069708554265),(1580,9731776569),(1581,1544768760807047190),(1582,396361851547828249),(1583,508955141908062281),(1584,508963388647948361),(1585,15385354707098933878834),(1586,25637543998),(1587,9731776601),(1588,1121522765348282513),(1589,563000535318700054),(1590,15705358435),(1591,2809966),(1592,3449173),(1593,37783101241497370002866249),(1594,594255047030043960236485263433),(1595,116561655160916),(1596,126458065911892),(1597,1035946675846389873),(1598,1396151622572515366),(1599,12986944727638283395097),(1600,7822248249101095420036),(1601,1531277205794627652),(1602,106398090135931332577583136),(1603,9335065932720770252932),(1604,9335047913924214259844),(1605,96717644530287598717304857),(1606,1540276157436968985),(1607,3129375),(1608,1891580569482625053),(1609,77380587507757642467639428),(1610,14130485216627722174490),(1611,131957302050973),(1612,172627352576026),(1613,71939757092571824331554948),(1614,126458065264724),(1615,3440750),(1616,1153054010724966576),(1617,8892402623947866644656),(1618,119860995194963),(1619,3121211),(1620,131955623256148),(1621,116556353445972),(1622,1153060609002922172),(1623,15033704603),(1624,15532428756830967447588),(1625,77378373754335464955224224),(1626,1058450378654703779),(1627,25636462695),(1628,8744815157811736830106),(1629,4612231013361833705528),(1630,210562382970905),(1631,828759099802157095),(1632,14227767319),(1633,1711436585126076507),(1634,855787295844130979),(1635,1080987070838218952),(1636,12618613369198170800150),(1637,1153060608667033787),(1638,188022394347545),(1639,104466155388989),(1640,1058450378654703791),(1641,3121495),(1642,396355253672656921),(1643,77379480572492335677833375),(1644,1153054011731583152),(1645,77380144848953016866701473),(1646,981901275388715101),(1647,1711436585461702716),(1648,229256563925052),(1649,188022595977286),(1650,1121502422638174372),(1651,1396161517975814166),(1652,2629694),(1653,131956832108628),(1654,1711436584051974173),(1655,1711436584387518493),(1656,8744810636617775857818),(1657,1058450378654703789),(1658,8892398125842777112708),(1659,1004407183126257823),(1660,954873079749468244),(1661,188024609194009),(1662,16107864148),(1663,209465085984824),(1664,66527836176440),(1665,8633891473697612832933),(1666,1139547610761666747),(1667,25636487215),(1668,25637109784),(1669,1826967),(1670,122609439637699),(1671,8781708647607618191522),(1672,72846562340417467099250820),(1673,596759038692632340331748262020),(1674,1878054926186668085),(1675,131403384914083),(1676,11275280441),(1677,188022394503193),(1678,959372835851509917),(1679,206716306890808),(1680,123159531028569),(1681,71939757092571823861792900),(1682,25636118587),(1683,138555109474428),(1684,11806479192865622130736),(1685,1004421478052601992),(1686,9150593986731625611357),(1687,1396149973305196582),(1688,98967321780281),(1689,119858042708058),(1690,11363577187812761837597),(1691,102265856663610),(1692,1531270607113986073),(1693,229255087276082),(1694,210563054059570),(1695,98967321780276),(1696,126458065084500),(1697,12544200349672429731917),(1698,12544222867670566584397),(1699,111613853606082),(1700,3407931),(1701,77380587566304435878625412),(1702,56494198007217252846641093848861155332),(1703,13624737989),(1704,1117019159479050347),(1705,1153060606586699971),(1706,4683302147832440875226235008871917653831237636),(1707,1703885825068828578298268649308164),(1708,1071986469458256035),(1709,990910679573160136),(1710,229255355785266),(1711,126455917715508),(1712,29923681371371338769514500),(1713,10441154401987918348292),(1714,312067686200153201235175305903789421373156189592928260),(1715,1582171564033141253508066162376710),(1716,1711436585461309485),(1717,126455112474726),(1718,1711436584387567645),(1719,981897980142665818),(1720,77380587566303886122811524),(1721,77380587566300587587928196),(1722,13624737991),(1723,193520556769297),(1724,12986944727089064550473),(1725,231454110531634),(1726,1703910586891928834940339568640004),(1727,62266099929281262238433412),(1728,3407934),(1729,93089686452799196591702036),(1730,210563054059579),(1731,123875410563966681466545386598760192196612),(1732,6577340475),(1733,1878054926790713394),(1734,12433447803443052937220),(1735,4665206772184756009858194104090628),(1736,14351949740946371952644),(1737,1878059875398467634),(1738,1967621538214139712650693935661081),(1739,131956025909338),(1740,131956832157786),(1741,837765199746654375),(1742,1080990369439408224),(1743,279256166205636634),(1744,210014305083451),(1745,128657827389637),(1746,77380587566286841209553028),(1747,77379480572492335946268831),(1748,188022394601479),(1749,231453775011890),(1750,128654940856372),(1751,479133691380329832616210265950332205072388),(1752,1896063827138101270),(1753,1153060607526183069),(1754,1035933474995691584),(1755,122060556427291),(1756,210014304714799),(1758,1139534415280119956),(1759,1540292101362303055),(1760,12544200349672429494291),(1761,463919145634283570),(1762,3121214),(1763,12544348970109601751060),(1764,68623058633117540774133881577303752708),(1765,1013430327178862740),(1766,16643334151),(1767,188022394150931),(1768,8744621485983115149468),(1769,1784990710425858906342686292344840),(1770,16643334161),(1771,1261056277933662213),(1772,9445818463005819019437),(1773,1947341606001797778061369744162820),(1774,563003285842649141),(1775,1342130966160039973),(1776,188024609218582),(1777,1693419986854780953),(1778,614080526323379183558149144696),(1779,29621708098817222693388308),(1780,510089935508051612032952303656),(1781,92362802372648),(1782,96718677692073663307120665),(1783,1008921229322182856),(1784,208915598319661),(1785,4259959620605636202422717548157231940650450948),(1786,138549740404857),(1787,114859537981652103437107245),(1788,7018530795329298214214326133735450),(1789,1558295504352813082),(1790,12765583798204147130397),(1791,1396148323836379161),(1792,1711436585125978189),(1793,11363464596172608577555),(1794,1396146674166259734),(1795,229253677752355),(1796,231452701007907),(1797,8265069193209423577184),(1798,11953868503369007013954),(1799,122608432717980),(1800,11363640238757300838436),(1801,1342104577746755623),(1802,104466155413658),(1803,76169411041232688092774554),(1804,3615931167705135464473),(1805,1531274456545533977),(1806,995398884292640925),(1807,170980635459634),(1808,188022998482969),(1809,77380144799410672119652512),(1810,126457663250629),(1811,8892344072204908544136),(1812,25692182694251661986512921),(1813,102762273745468080341295129),(1814,12544222869319833788441),(1815,633901773859670280180612595844),(1816,633901772531405614486912106628),(1817,2089263990565602016948735816286212),(1818,138554371817629),(1819,1004423677881213082),(1820,436899747094503449),(1821,209463542431794),(1822,1724175665335251888982071854546948),(1823,3579082728198977789977),(1824,382851052665716761),(1825,1080990367426560146),(1827,1751954682080706564),(1828,8892199939422498881672),(1829,115465181766875633651769426),(1830,12655308676420722188370),(1831,414381199201837081),(1832,1711436583985127484),(1834,1396151622371262502),(1835,188022193274905),(1837,12544200349672429731907),(1839,1720545485716340783),(1840,37783396461460141648576565),(1841,71938207566063035659657382),(1842,71939609532131683140452521),(1844,4464494904794943995929),(1845,25636069407),(1846,869299194237984938),(1847,1080970574069645415),(1848,11363640236558076231700),(1849,242662847204281874212022796308),(1850,207264519176242),(1851,1080970574069645433),(1852,188022394601503),(1853,26599393576803896788197398),(1854,3246996286230944432153),(1855,1715937984991895608),(1856,12175256455500821782597),(1857,3088443),(1858,66526359543864),(1859,846844687145115951786761797654),(1860,4464508427689594912790),(1861,117572131616617501670113286),(1863,1139513522209980564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2473926,get4 s2473926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2473926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a4e1c181430ef1 0x8a25acc4c50de9 0x1e443ba4b93848a 0x12d42484dbb8bde) (w 0x39162618422896b 0x394e44a8687116d 0x2a2a550c0111541 0x4454f4a8b8022)) (q (w 0x1960088064953f 0x2e42551c0111545 0x445794b918022 0x2c2e0088b0a95e7) (w 0x2e6259ec0111679 0x445ce4b998022 0x32060088c80973b 0x326a67ac01119e9))) (q (q (w 0x446434c9b8022 0x32260088c88990f 0x1121f1c01107c5 0x4404040458022) (w 0x1f6008807c8103 0x3442494c0111251 0x444b64d118022 0x1fe008807e92db)) (q (w 0x344a691c0111a45 0x446a54d138022 0x35fe0088d7e9a97 0x35c25c6c0111719) (w 0x446494d718022 0x35ce0088d729927 0x2b326d2c0111b49 0x447184acd8022)))) (q (q (q (w 0x38be0088e2e9c63 0x1f92008c01110f5 0x51406743f187e2 0x5ec2e686188fcb) (w 0x13d42e4861690f7 0xa8c17482dc89eb 0x370e1518dc29cb3 0x6400d8017113d)) (q (w 0x2d4c5f1489f92f2 0x2d4e2af80c110f6 0x47271bce370b5d 0x1eba72ec0cb019a) (w 0x18fa733c033055a 0x1d1a746c50b0f3a 0x2a6a748c793053a 0x185c30c84ef025a))) (q (q (w 0x161431a44ef89e6 0xe2c3bc44f38a16 0xdf459e4e939516 0x359a74ac7790eea) (w 0x16942cf81570256 0x2cf41bd87769acf 0x3a5e74a85f5190e 0x7ac08182b110cd)) (q (w 0x1f5c53d87f70f5e 0x284093826b0f9a 0x218c3c184d302ae 0x148a3e6c8510b3e) (w 0x52403245238a42 0x213c4774e99898a 0x1342314e9b90c6 0x19644334e9d8b1a))))) (q (q (q (q (w 0x3a86189804c9d3f 0xd140a4824700c9 0xd643e34ea3867e 0x3a963b3876b0db6) (w 0x1ad41298a9d1935 0x154c26a8436953b 0x9540324ea78efe 0xdd41bb80649d53)) (q (w 0x3aa2756c2cf1d57 0x3aa616982cf028a 0x342757c2270d85 0x10860a38421003e) (w 0x24f253aca751a8d 0x1b24356493d8e9a 0x3ac61bc833c9a8f 0x11a2759c29d0e7d))) (q (q (w 0x25e275ac4671c4a 0x1d5c4638b5b1a36 0x254233842918b2 0x36e275bcbb50136) (w 0x319c75b4db98752 0x3ae666281e29d6f 0x146c69ecd3d0f05 0x3af643f8bfa9d77)) (q (w 0x2ce275fc1190b61 0x541e24ec182fa 0x3ae0758618802b 0x13e2761c86d09f1) (w 0x4641a14d8d9b1a 0x3b1e3c98b469d8b 0x2d42764c1730c31 0x2aee1838abb017e)))) (q (q (q (w 0x1dd45a8c5df0651 0x19945a588a09d97 0x268437a81770c86 0x26c04c805b00ba) (w 0x2eca02dc4130d8e 0x2634765805b0dc6 0x1efc2c389910b16 0x1f1402580f680b7)) (q (w 0x24540dd87ab025e 0x14d41628909081a 0x25e406c80bf1772 0x157449c808b11f2) (w 0x23244128ae70a26 0xd1c34b88cf0fda 0x15745ad85550ef2 0x26a42898b510f7e))) (q (q (w 0x1efc2ae875700b6 0x2c0a025c05b1352 0x16145da405d8aba 0x1efc02e804b1322) (w 0x1d5a025c05b1352 0xde44c4898515ca 0x157402589810706 0x1de402d89a90f7e)) (q (w 0x16c4d48c5916a2 0x16e24785aa8097 0x12a02ec39d1561 0xd3c3b4404b97ae) (w 0x1dfc20687cc81ef 0x231c5738ae30a62 0x305c1868af91192 0x4be49c808b11f2)))))) (q (q (q (q (q (w 0x162c3cb8c751319 0x15944c4812f1352 0x12c4d6851312f2 0x1ec03b86110c6e) (w 0x25c2ca83290136 0x1e6c3ce8bd4825f 0x29e44d6412f825e 0x31cc4d641778096)) (q (w 0x144c4bc85650096 0x101c2148c0c8653 0x26a42c5846908ce 0x159404d809517fe) (w 0xca44c6851312f2 0xe840ad417782ee 0x1e02194c0dd005e 0x29ec3e2c39f0e1a))) (q (q (w 0x228649c808b168a 0x228449ccc191339 0x2a643fb81070652 0x2c44256823f0f6a) (w 0x2b8c298876b0ece 0x2dc05e8ae7160e 0x2be446488c711a2 0x26a44c4830d182e)) (q (w 0x5dc4d287970f3a 0x12c4d6808b11f2 0x4bc28989790aca 0x2d6c5718b1c8117) (w 0x37606e8554820f 0xd7c1518aab00b9 0x3af2097c2f3017e 0x1d6c168417799c2)))) (q (q (q (w 0x261419f811901a2 0x26040bb8347069e 0x26244d283b5025e 0x2fdc4d4879b0f2e) (w 0x1ec04585c11ade 0x149403c807700b2 0x25e42b2804b135a 0x31845e6404b8a26)) (q (w 0x25e42b28513131a 0x16602587bf0b16 0x1644d487c317fd 0x1664bc85650a26) (w 0x25e4045c5651979 0x1644d28b490a26 0x12e025809b0132 0x16623586c70d79))) (q (q (w 0x2dda0bbc2f505c5 0xca64758b270ac6 0x103e2e9840f0a61 0xd8c3e1c5d50ed5) (w 0x5660ac85549143 0x16145ee48d18f06 0x12c4c887bf0b0e 0x23e600e811a8f7f)) (q (w 0xd7c4d0c2a3057d 0x26943a88c7a94f3 0x26a42c387bf0f2e 0x2b9602589910d2e) (w 0x2b944c685851d6d 0x26a2025c04b1322 0x12e3df804b1786 0x5f458c88970c39))))) (q (q (q (q (w 0x2b965b08bf48f7f 0x2c0e3488bd11351 0x2644289855f0e51 0x2674343898d18d2) (w 0x2d8402589990ea2 0xa8c55889788e53 0x23aa58ec83305d2 0x1b8c3ba47298e52)) (q (w 0xe7439487809693 0x2d2e2b487568e53 0xbd45b788eb164e 0x12c4cc87291352) (w 0x12c5a589988e53 0x80a5a5c2f51762 0x26404a8205034e 0x2c7446e8a8296a3))) (q (q (w 0x2db45b34b1d873a 0x79a5d9c5bb16ef 0xc4c1018b510ea2 0x1b1c4d68b1d1302) (w 0x26a43a287410f16 0x269439486fb1696 0x26404a80791606 0x1d4443a47298136)) (q (w 0x1ca44be8689133a 0x21d62dd8baa8e53 0x1d9a4c0c55f103d 0x144c2e5855319a6) (w 0x2c7661c87669607 0x1d125a5c5cb0ecd 0x1bec37f89a50f32 0x1ca44c4809b0132)))) (q (q (q (w 0x2ed6621878096a3 0xfac1f68395068e 0x30a25dcc099012e 0x1e645dc8bc3862a) (w 0x266434185cb134a 0x2d4439489890096 0xfb41b98bce96a3 0x1e3c04c80971786)) (q (w 0x1ca44c48b51135a 0x1d446344b51979a 0x33a5a8cb511322 0xa8c3794bb9803e) (w 0x2d44435898c8de7 0x3b1c5d4486b8ea2 0x26a4394898910ee 0x2dd44c2487790d6))) (q (q (w 0x2fa43ee8c4496a3 0x262404b8b5106da 0x26a434889a50e52 0x24e43b3409790d6) (w 0x25c4748b070d0a 0x26642e58691134a 0x26b443589a90096 0x14fc231409790ee)) (q (w 0xd1c1688eb70cfe 0xc3c1018c190ed2 0x1a5c4be899d131a 0x26404a86990d0a) (w 0x26a439489890136 0x21dc4d68b0710d6 0x26a45d480971322 0x31643ab409790d6))))))) (q (q (q (q (q (q (w 0x26a463380971192 0x378c4bc409790d6 0x21ac4d4804b1332 0x1e403b809715be) (w 0x37c554404b80f6 0x6bc5e981ff039a 0x231c5468099012a 0x26a434c897d0096)) (q (w 0xcf204dc97910d6 0x7344c281ff118a 0xb7c17083950746 0x26c15e834701be) (w 0x25f44bc82fb0546 0x231c4128a8d0d32 0x25c56f804b1192 0x1dc03d886b1352))) (q (q (w 0x12e04c809500f2 0x1de4118a8d1a5d 0x11a203cc2a305c1 0x97c145407b884a) (w 0x388204ac3c50796 0x89c35f4097886a 0x26e0d481c88133 0x396212fc93d17f5)) (q (w 0xd543b44729873a 0x2fc17682be90d7 0x24e61aa889090ef 0x1d9a338c6710efd) (w 0x33a4bcc5cb1cfe 0x2b6c3c140cf803a 0x185a4c2c55912fb 0x5d45e349898b76)))) (q (q (q (w 0x26461748c34931b 0x172c641499986be 0x26961d18d2e933b 0x28e24d4c3730ef1) (w 0x646bf49ad9302 0x2cde0258b369553 0x6400b801b1181 0x6c44a48c18096)) (q (w 0x22560258019002e 0x366a5a8c1a91725 0x8dc3524b9384ea 0x1a961f98e0c846f) (w 0x35825d4c4e91a1d 0xfdc2684bc387f6 0x2f1e3218d4689a3 0x5fa5e6c9231b1d))) (q (q (w 0xbb45f6417f811e 0x239617488e4979f 0x308a0c0c2b50301 0xf47194bd18aca) (w 0x2456015891497a7 0x2aea0d9c02b0365 0x1d2c7334abb8afa 0x2f5e28d8d6497ab)) (q (w 0x17ee2fd80610bfd 0x17fe38f80870e41 0x1c7e025813900c9 0x172390c2a3179d) (w 0x144c6a6405d85e6 0x2f7634a89d6979f 0x2aa25f6c68913a5 0x2fde13e8aa98096))))) (q (q (q (q (w 0x3036511869314a5 0x22fa60cc68913bd 0x12c00c801b002e 0x308e3418a60917f) (w 0x2ac2614c6871455 0x206c2aa4aab9556 0x15941768e7a986b 0x30e6151851301be)) (q (w 0x295a622c58b08c1 0x180c55c4c599846 0x30ac3a784350866 0xe4a55cc5130abe) (w 0xbfc0784c61828a 0x130430240f1817e 0x2e7c2d985ab027a 0x31a63498a2298cf))) (q (q (w 0x1a1c5134c738d06 0x31ee6398c7594a6 0x337451785c11475 0x337634189da9907) (w 0x2f745294ce18d12 0x27c26a3cce11a1f 0x1a2c4f24d4d9abe 0x289a6afc9f113da)) (q (w 0x37b26b0c6870d06 0x1b5c5024d6585e6 0x35fe02f86049adf 0x28026c7c1bb1395) (w 0x1d9a6cdca050d06 0x38362898ded9c76 0x283432085cb0dae 0x38ce5098a11142e)))) (q (q (q (w 0x2782733c55f0c2d 0x1a1c4f24e7b8556 0x119c1ff85109cff 0x18d418a804d08d2) (w 0x12c285858b0a5a 0x9ac2698ba29d6f 0x21343c1877f0b3e 0x2dac6924ec795c6)) (q (w 0x2722766c0f71d97 0xa5439f4ecf8d12 0x19454e807e9da3 0x123c24381110232) (w 0x3b3c4f64ed38096 0x3b562728b369d9f 0x1e2276bcc3d1755 0x3b6e4338ed991d2))) (q (q (w 0x7741004edd8746 0x1e145b580f69dbf 0x127624e84f89dc3 0x18ac0c58cf50e85) (w 0x90c0c94ee38096 0x3b9e34189f09dcb 0xb92774cb6b16cd 0x316a775c3a30556)) (q (w 0x2a1a62dc3a30556 0x13646f74eed91d2 0x37be73f89ec89b3 0x3bbe02581f90099) (w 0x2c7430b4ef19d6a 0x1d1439f84ed0d8e 0x10d43708d8c963b 0x1dac30b84150262)))))) (q (q (q (q (q (w 0x2fbc5f185530ece 0x31c45b08b0718aa 0x144c47588e911de 0x36362e588cd0abe) (w 0x18ea779c1670161 0x1a144f64ef582d6 0x27cc34889f09def 0x3bee3ce8eb29df3)) (q (w 0xd0a77ec70513dd 0x58c2d74eff8222 0x3c0e2e087669e03 0x16ba780c16b1e01) (w 0x121c03285e1021a 0x122c1154f058096 0xc542964f078042 0x1d444f68ee71e13))) (q (q (w 0x129c11f8a989e17 0x32443b5876714f6 0x323c5a2870d0c2e 0x23ac44d877f0b96) (w 0x12c3c78d70894f 0x12c74987749ae3 0x17ac5668da49d27 0x8a2786c04b0bd2)) (q (w 0x6c4454f0f84ee 0x222e0258019002e 0x1b0c35e82790451 0x3c4e2f185b09e23) (w 0x1f2a78ac5671759 0x17c40324f1797aa 0x108a78cc04b0bda 0x3c6e2a3854b0b0a)))) (q (q (q (w 0x37a267bc16b19ed 0x1afa6f4c04b0036 0x3aaa78ec04b1516 0x15c45784eab8096) (w 0x74c5234f1f8f06 0x3c8e1ce8a169e43 0x3796025801b1bc9 0x1ddc792c25305a9)) (q (w 0x72a793c04b159a 0x178c0324f2984a2 0x1a02795c04b0bce 0x347a796c717087a) (w 0x24b273ac5131cea 0x24b61a1833d02c6 0x2a82797c23f06d1 0x12c5454aa18096))) (q (q (w 0x2a7e0258a9e9517 0x13a032c04b00c9 0x12c026404f8096 0x2a8e0258aa2809b) (w 0x2bca5c8c04b1721 0x12c5854af38096 0x2cf60258b3c9617 0x2e725ccc04b1731)) (q (w 0x12c6204b9d8096 0x33d60258cf49883 0x321a64dc04b1935 0x12c6444c878096) (w 0xf8e02583e29913 0x5a00dc04b0035 0x12c00c40178096 0x34460258d108033))))) (q (q (q (q (w 0x344a691c04b1a45 0x12c6a54d138096 0x2e360258b8c9a97 0x324a608c04b1821) (w 0x12c6b94c938096 0x36960258da49ae7 0x38c2566c04b1599 0x12c7174e318096)) (q (w 0x4602580109c5f 0x3a520dcc04b0371 0x12c74b4e958096 0x3a760258e9c9d2f) (w 0x3aa2756c04b1d59 0x12c7514ea98096 0x3a860258ea09d47 0x2a7274cc04b1d31))) (q (q (w 0x16dc521404b8096 0x1a146b54a9d949a 0xdec10d833c9ad7 0x3cc608e806502c6) (w 0xb3a74bc7911d2d 0xdec6444f338636 0x3cde2378a9a9e6b 0x3ce61be837b00c9)) (q (w 0x3cee1b8836f00c9 0x47279ec5bb1c95 0x6279fc34302c6 0xc8435742238446) (w 0x23ac47487d51006 0x1dd43768acc8643 0x70c1674f418ef2 0x3d163c78d729e87)))) (q (q (q (w 0x1ddc5a3825316b1 0x27a5acc383059e 0xafc0098133095e 0xb7c5d38a830472) (w 0x20cc58387c105ba 0x23ac47488f1104e 0xd7c17482a30f02 0x1dd42fb8acc813f)) (q (w 0x383c31a4f478eee 0xbd44da4e0f8c7e 0xdec6794f4985f6 0x3d2e475878299e7) (w 0xe74339864b013d 0x4442438064813f 0x1927a6c5af0b56 0x2eea7a7c38106fe))) (q (q (w 0xefc30c4f518afa 0x2b8c62a8d1f0f06 0x237446b88e1164e 0x2ce43c143bf8b96) (w 0x1e0a1ddc3bb0782 0x2b8c62a8f53985e 0xeec68f88c7119e 0x15a42e583bf0ed6)) (q (w 0xefe3848e8a8777 0xf9c14b814300c9 0xcfa745c31507ca 0x13141278065027a) (w 0x3d5e124833c9eab 0x3d541f4814300ca 0x30aa7aac4c50f1e 0x6f447e4f598a26)))))))) (q (q (q (q (q (q (q (w 0x172c2e685c901e2 0x38e406f8c250e42 0x23f6149874081e3 0x18247824f5b8e2a) (w 0x3d765838cc29e0b 0x36da7afc14701a1 0x36de588832f0b6a 0x3c427b0c1410319)) (q (w 0x201c3e54f63891e 0x1d0e1388742900f 0x188e31386230a85 0x19a27b2c7f10205) (w 0x3f46c346698d32 0x3b7e0e18ede9b0f 0x106423184b30809 0x344467a8a749ecf))) (q (q (w 0x157457b82be94eb 0x2bde2a585430166 0x38de71b84930b61 0x97e43f883104bd) (w 0x3da61c486ef0eed 0x28f25d2c79d1749 0xed27b5ca570b82 0x3aac77f4f6d84f6)) (q (w 0x1afc3728cf51dff 0x1942438d109edf 0x3dce73788949ee3 0xd0a7baca7f05b9) (w 0x29827bbc111028a 0x15944de4f798d22 0x15ac5174f7b8abe 0x298a7becf7b1372)))) (q (q (q (w 0x289a7bfca610d22 0x295a7c0ca530862 0x306452b4f838d16 0x3e1618982ce9833) (w 0x3e0e5158f8314c1 0x296a7c3c3131e85 0x144c4fd4d519aa2 0x3c8679089d49f13)) (q (w 0x3e2e51986491461 0x26fa7c6c5131469 0x280450989ed16fe 0xa945aa4b7f948e) (w 0x3e3e09c811a96ab 0x366a7c8c6831409 0x58c2d64f93804a 0x9dc35f4f9582d6))) (q (q (w 0x1a244e84f9784fe 0x39027cdca311f33 0x1b245304f9d8546 0x6b27cfca6d14ba) (w 0x3e8e13d8fa18442 0x3e960308063071d 0x1d3a7d3ca6d0ed1 0x2bc7c74fa9907e)) (q (w 0x3eae01289fa9f1f 0x29ae53582e91431 0x2812011c0170045 0x1c1452b4fad8d22) (w 0xffc2204faf94ba 0x3ec63218a028883 0x278277ecefd13d9 0xd241974d8f9b1e))))) (q (q (q (q (w 0x1a2c50b4fb3854a 0x23fa7daca0b1426 0x31c0584fb79bae 0x3eee7a782d49f73) (w 0x3ef62b685631439 0x27c44e4868d13d9 0x5c2708ebe9f7f 0x3f0e75582d49f83)) (q (w 0x2140b184930b65 0x3f1e2b48a4e9f8b 0x1d0a7e4c087076d 0x3d3c168474384fe) (w 0xd541a789e29f97 0xf441e9863c9f9b 0x3f3e06f89b287a7 0xb527e4c0851f91))) (q (q (w 0x28e27e8c1470292 0x17840324fd38a26 0x1af427487229fab 0x12343914fd78b4e) (w 0x3e5c10f86bf0d86 0x27d437989c69fb3 0xed40b58fc49fb7 0x3f7610f86c29f8b)) (q (w 0xb427efc60709d5 0x1c1452c4fe18622 0x1bf45284fe394a6 0x14427f1cfe30dfe) (w 0xe6450a4fe58bca 0xe6450d4fe79406 0x13042d54fe99412 0x28227f5cd4f0846)))) (q (q (q (w 0x15b44db4fed8746 0x3fc60b28f8e9fdf 0x16c273dc2a31cf5 0x1b0a7f9c5ab1fe2) (w 0x88c35f4ff5843a 0x3fe61aa83329fef 0x27da7fdc1891d19 0x91c16a4ffd873a)) (q (w 0x40063418a169fff 0x71c16750039426 0x401e3428a56a00b 0x6b208ac11500f9) (w 0x2c4c4e350098382 0x2252805ca3913ea 0xbbc15f500d8d0a 0x225400c8e6ea01f))) (q (q (w 0x2dd45005011802e 0x40565ba8a04a027 0x1b0a80bd0130dfe 0x291a80cc6bd04f2) (w 0xc6c47d501b8b96 0x407e1cb8a0ca03b 0x40860eb80e117a5 0x265a0dfc807037d)) (q (w 0xaac61548079aee 0xf7e09d83dea047 0x27da812cadd120d 0x98c10a502786be) (w 0x32aa10ac333065e 0x15944e24cab8ac6 0x26f2655ccab146e 0x40a651789eb1626)))))) (q (q (q (q (q (w 0x2702815c68d135d 0x2fec4df502d97f6 0x123430385aaa05f 0x40ce4ba85aaa063) (w 0x40d64608d251115 0xc26dacdb5142d 0xa3412b4031891a 0xd62468034a06f)) (q (w 0x1dfa81ccbeb1409 0xe64509503ba02e 0x27ea81fca01207b 0x410650489ff0b96) (w 0x410e5ba90391405 0x41164fc83991415 0x1dfa7f7c5711fdd 0x2782823cd251b6a))) (q (q (w 0x27da824cfcd204e 0x1dac7e689e1174e 0x31f60e98c7ca097 0x1e12826c6ff0f09) (w 0x2c42827cb1116d6 0x2b9c5f74ecb9d96 0x414e06882d4a0a3 0x292a80dd01b14ad)) (q (w 0x28c282aca610b96 0x239c4f65057a036 0x311a82cc9d71426 0x3e3a623d019006a) (w 0x38dc249905b810a 0x307c543505d9fe6 0x74c37f82f70746 0x27c44f689c91362)))) (q (q (q (w 0x307e73d8d9b0302 0x28024b8c08712e1 0x1c8a82fc9cb0d12 0x62830c6bd2032) (w 0x18242d64fa19f42 0x172c5195063822e 0x419e3668a14a0cb 0x284a834c2270689)) (q (w 0x3f8c61e506b873a 0x41be10d81aca0db 0x7867d081e10031 0x1dfa7d0c39d1429) (w 0x76c14050719fc6 0x16c419d86c28503 0xa0614882808677 0x15cc01a90190035))) (q (q (w 0x41ce5b38a14806b 0x41d617a82f91399 0x41de514868714a9 0x288283cc5131759) (w 0xe7450c45798af2 0x40de10b9036a0f7 0x1e0c8398beb1e45 0x41fe1b79036a0fb)) (q (w 0x1e2840ceab0679 0x2f144dc508381be 0x28742bf8a2e978b 0x42163668a028aff) (w 0x41ca843c64314b9 0x26da844c77f0e0a 0x192845c5610aca 0xf9281bcf3b206e))))) (q (q (q (q (w 0x3c8a846c33d04da 0xc44846508f8d06 0x1c844e1509186da 0x41945245093946a) (w 0x425618882cea0cb 0xd025c6c78f1719 0x130421343419e76 0xa6c79d8256a12f)) (q (w 0x3f0c1229080a133 0x426e0e989d0a103 0x27ca84eceab20a5 0x294284fca1906be) (w 0x45c2d950a19756 0xc4447d50a38036 0x429e1288392a14b 0x8aa854c1071799))) (q (q (w 0x42ae19f834304ee 0x15e62bf85750af1 0x6a2bfc0631afd 0x164c2a14d7f8912) (w 0x42be1b2876aa15b 0x42c624687130d79 0x33427eac5dd1fa9 0x15b445b4cd19f2e)) (q (w 0x42ce00c801b002e 0x41ba6f2c0171bc9 0x337a662c36f198a 0x12dc3024cdf960e) (w 0x16cc7958fd50292 0x4644538e15067e 0x4442418064a16b 0x152a85bc5af0b56)))) (q (q (q (w 0x2db43c050b99e56 0x1afc13e872296db 0x3abc11381ad091a 0x1af42739060a177) (w 0xcfa85ec48f080a 0xdec55150bf9d56 0x28742e58a20a183 0x43160e982e2a187)) (q (w 0x1e027abc36f1ead 0x1bfc83550c79fc6 0x43263c1877f1e46 0xcb2865c6b90685) (w 0xb32866c355054a 0x23ac1968781040e 0x33485c42cd907a 0x433e36382cca173))) (q (q (w 0x43462ea85d30f8d 0x16ba476c8af11d9 0x2a1c50250d38c12 0x435e065854aa1ab) (w 0xc86474832119bd 0x5760ae81370319 0x1df266fc7910ef9 0x22840cf50d986e6)) (q (w 0x26e122809a833f 0x1923e1c3670f85 0xd843b450db843e 0x44486d50dd8dc2) (w 0x2fc286dc33f067a 0x2fc43c150df9ada 0x2b343bd50e1968a 0x439628384c6a1c7))))))) (q (q (q (q (q (q (w 0x436a6f4c0171bd1 0x3cac7a650e79d56 0x13e40ba861aa1d3 0x13e45f050eb94f6) (w 0x15c54c887114f6 0x67e1cf819e97c3 0x3abc65a84871e75 0x21b643690eaa1db)) (q (w 0xa6410f81c704ad 0x3bfc032425786ea 0x3bfc24386c29dff 0x42d47798016a1d7) (w 0x43be0a380649de7 0x2c02878c4871d5d 0x284a879c79d0312 0x27aa87aca011622))) (q (q (w 0x2c0287bc9ff1896 0x1c547fb50f98f3a 0x3d8e0108f629fef 0x3fde8588ff70031) (w 0x1da287dcdf10f8d 0x401287ec6e106ae 0x1b9c12b50ff86ea 0x173c36f876684af)) (q (w 0x1e747a783e4a203 0x437a881c29d061e 0x3cec86d50dfa1fa 0x278469289e2a20b) (w 0x24c047861ea20f 0x27fc15289ea8c3f 0xc3c0e381faa213 0x442e00e80d083f7)))) (q (q (q (w 0x443679d83ad07d1 0x152a705c01b1c15 0x2cf4620813b1c6e 0x17945ce8b490eea) (w 0x444610b833ca21f 0x3b8e14a87151dc5 0xcfa889c2a50ff5 0x5ac6d3511584ee)) (q (w 0x7240d490ea9b4f 0x43c637290f0a22f 0x31288cc18b21f1 0x141431a511b814a) (w 0x504168511d8bba 0x4134504511f827e 0x6b2826ca611436 0x224c2ec5121844e))) (q (q (w 0x71c03245d980ae 0x3c367868e929127 0x3bfa891c79517b5 0xb3265cc1111972) (w 0x44961cc8349054a 0x79a893cd15063d 0xf920d5c2750356 0x44a6551876f052e)) (q (w 0x38da895c21f1d89 0x151c2a1912d84ca 0x44c62899126a25f 0x152a899caa10ef1) (w 0x130c25c91359fe6 0x1de43ba8379159a 0x2e448a51378bca 0x284458889fea273))))) (q (q (q (q (w 0x42e602f90b8a277 0x1da201ac48f0069 0x62c31d513d9f9a 0x4506155832ea27f) (w 0x28744f285132225 0x29fe28f8a7ea287 0x25ea832d06514b9 0x10cc78b51458376)) (q (w 0x451e15588669e2f 0x2f128a4ccf52161 0x45025e2ca312136 0x426e5098a01069e) (w 0x450651c8e1b13e9 0x451a556c4871559 0x415c5a751479f1a 0xc3c7e54b4f94a6))) (q (q (w 0xc3c0e182d69f97 0x1b5c1a78a1685af 0x35be3b3876b1ade 0xe3e54f8247071d) (w 0x235254fc48d1275 0x3c142d5514b891a 0x10140404f059faa 0x27b28a6c4e709c6)) (q (w 0x1904509514f8c82 0x96c0a78ad0a2a3 0x1920a7c3c3078a 0x276a12dc2510276) (w 0x2b465298a1718fa 0x44e2706c5cb1c19 0x158c51a51398182 0x287434789d0a2a7)))) (q (q (q (w 0x28ac34789dea2ab 0x45663828a32a2af 0x27ea8adc7051449 0x1b34770515d8746) (w 0x28344fd8a3322b2 0x23743b44ee19472 0x45862188d1aa2bf 0x20128b1cd8d16e9)) (q (w 0x2cec87a51659036 0x458c525516797de 0x32a4341892b1346 0x285c4188c7ca2d3) (w 0x45ae34189db228e 0x45b6125824d05a9 0xf9a020c0410161 0x64011511fa23e))) (q (q (w 0x45be2c385428047 0x131437c51718bb6 0x45068a089c6a2e7 0x79a8bac6ff14c1) (w 0x1a0c7c6517784f6 0x45ee34389f8a2f3 0x3d028bec3950de5 0x45fe3c58f691546)) (q (w 0x272a8c0c68913a9 0xc445ac51838d12 0x461e8bf878f230b 0x27528c4c7fd0a61) (w 0x94500518b8d2a 0x463e09d85aea31b 0x118a1c0c3811241 0x45247b18507088e)))))) (q (q (q (q (q (w 0x1341c08cf50c0a 0x15fc1888c671712 0x19041758ab88aff 0x25cc4d589df13ea) (w 0x24867f68e7b1266 0x27846c78d951365 0x3eac0128f891396 0xbac43c4d959cf6)) (q (w 0x27ac4ea89bd06aa 0x36545278a2f13fe 0x2bb44d948799cf6 0x947c489e11b1e) (w 0x21e2576ce7b1f56 0x1d1a2bfc57f0b6a 0x33d43028d8f897a 0x5240a183ec9b2b))) (q (q (w 0xa7418a8d951ec7 0x74852457f8afe 0x1c940428f8f0236 0x16cc39e874704e6) (w 0x181426284b7097a 0x16d443c857f0702 0x12de2628d8e8237 0x15fe25b8f630c09)) (q (w 0x460208dc11b053a 0xc4418a918d15da 0x46e2da811b05ce 0x3b2c48789871b19) (w 0x38ea302c3a30f06 0x36345b34d8f8556 0x28247c7c9f71ec7 0x19042898d8ea323)))) (q (q (q (w 0x28bc4ff8d8fa276 0x3b2c509513b949e 0x46428c9ca0114ae 0x28328cac90b1306) (w 0x46228cbca391d96 0x261c8b151998826 0xaac4985163921e 0x181630289c71436)) (q (w 0x28ba498d193232e 0x464c4988a4f1b1e 0x28247c789fe9263 0x363e485898313f6) (w 0x464c6c78f7d1261 0x46e2da87270236 0x27ea498c687136d 0x3df43028d8fa32e))) (q (q (w 0x1e642da8d8f232a 0x154a302c7270236 0x38246e0919597a6 0x1c341d08c7116c2) (w 0x412c3bf878311ba 0x3e244fb855f1b1a 0x363c48589831412 0x46763438a0aa337)) (q (w 0x2ad63a68ab505a1 0x44ea8c9c5b52325 0x1e642da91930c0a 0x4e4068411b8236) (w 0x9cc3924139815e 0x141c23f873d0e8e 0xb447a784870972 0x16bc2d5858d0272))))) (q (q (q (q (w 0x16363cc83110ec2 0xa741f583951b3d 0xa942e583551f56 0x9440fe4605a082) (w 0x4ec0b18391166e 0x32bc5c183ed07d6 0xe463cc8879053a 0x18162e5860513cd)) (q (w 0x190443cc2ed1571 0x28e44fa89c71fda 0x181449989731356 0x39ec07c8391195e) (w 0x46c2c685af0b56 0x23a45ef43918f32 0x144c14e8657163a 0x415c4f6918d054a))) (q (q (w 0xe445008a571462 0x1e643b0855d0b1a 0x60c07743918236 0x2a6406c80470ffe) (w 0x6f448a829d040a 0x29dc16189d5035e 0x26f481480bf01ba 0x208c87b85d50ba6)) (q (w 0x1fa443f88dd10e6 0x144c68a88030ff6 0x27ac88483550c82 0x265c51789ff148e) (w 0xe44527891f12be 0x1e641dc87610aba 0x2bb2023c11b0b1a 0x3667d589210b96)))) (q (q (q (w 0x3c8449a83a300ed 0x293c4ff89eb13aa 0xb9c18a918d01b2 0x11e08d858d008e) (w 0xaac5b3834f1929 0x1de2e58a0d203e 0xd3c58888091931 0x260c7c740d9a2c6)) (q (w 0x16bc07c80d91216 0x11c08d87271b1e 0x16bc07c807681b3 0x11c08d80d92082) (w 0x144c6c28d2481b3 0x28e450d864101df 0x36602380d91412 0xb441698fa504b5))) (q (q (w 0x371487a41838272 0x96e52b9057207e 0x23a206cc04701b2 0x163669283919a2a) (w 0x1a1c51046058a26 0x219c418805c8fd3 0x3ea464c47ff8556 0x144c2d780f90556)) (q (w 0x11c508834f145e 0x27fc5278a470c82 0x3d2a023c11b01b2 0x1a244e640d985fa) (w 0x11c8b48f908237 0x2f3a404c0471846 0x144c70685531796 0x404a48ac9230abe))))))))) (q (q (q (q (q (q (q (q (w 0x295c5a788d715c6 0x28ca023c809008e 0x1a4c4db48099582 0x29de8bd8a009243) (w 0x2bb66fb8ddb065d 0xafc41186872285 0x3f343208931017e 0xba417689b4963b)) (q (w 0x1ffa58ecb1d169f 0x2c744f189b10a26 0x1e5c3b0858b1cf6 0x3b2c4da47ff8c82) (w 0x1d141418d28963b 0x413c47186fb0f82 0x144c8cc4b119622 0xaac5888b839416))) (q (q (w 0x2c441798b829623 0x16d43178b1d0556 0x19043ff81830b5e 0x1e5c3b0858b0aba) (w 0x191c05b814e8fff 0x104484d8df7065a 0x219c42485d50a6a 0x459c5738b071076)) (q (w 0x2ac420988311066 0xe5c17982ab0a26 0x284c4df8a23069e 0x162c63c855d0ffe) (w 0x165402387970ec2 0x1d1431983ea816f 0x69c0f3827d04f6 0x53e14e8203040a)))) (q (q (q (w 0x1d842c5804f170a 0x53c5c380470f2e 0x1e5c3b0858b009e 0x94c66d43eb808e) (w 0x69c79481cb07da 0x18ce14e8203040a 0x162c53b83eb016d 0x2de02387970ec2)) (q (w 0x20c21f5c58b18f1 0x16d44dc8ab1160a 0xaac63c850b0c6a 0xd3c1738797203e) (w 0xfae4fd83eb141a 0xfac75b83151709 0x38621f5c7971462 0x2c1628987ff8c82))) (q (q (w 0x2c1473d83131709 0x24c41738b058746 0x11c05b83eb0b16 0x1d1437387249623) (w 0x20c7788b1d8e8e 0x50c7ea818d010a 0x1e5c285863d0c6a 0x2e0c58289309707)) (q (w 0x2dc58883eb05ce 0x433c3b44931808e 0x20cc583886718da 0x26fa582c34f1062) (w 0xaac2898b051562 0xb9c4988a13072e 0x24c602380b707d6 0xc4c5738b1313c1))))) (q (q (q (q (w 0x1a3c64689cb10fe 0x2c162b284130862 0x2c144fc858b1705 0x24c47c48a011366) (w 0xfae02380b707d6 0xfac75b83151711 0x2de0238797016e 0x4bc4f843eb99d6)) (q (w 0x44f436b8a171386 0x144c73d880311ba 0x100c26f84469263 0x16cc3188b9f08c2) (w 0x1d8449881830b5e 0x11c2c583eb016e 0x24c4189916a8307 0x60c32083eb016e))) (q (q (w 0xbcc3d341838c82 0x237441983eb8556 0x26fc36b834f0ed2 0x2dc0c18a531426) (w 0x60c05b8d608307 0x366c05b8183181a 0x75c7754183816e 0x200c19680a7046e)) (q (w 0x75e41982ab1932 0x1d841888315183d 0x1e6c05b84038b16 0x2dc6b080470306) (w 0x100e3cd840289bf 0xaac1aa82ed1c51 0x60c2018c0c8f4f 0x2de26f8047016e)))) (q (q (q (w 0x1e5c2c58b830ec1 0x308c52b8c290307 0x100e05b8a57008e 0x30a43cd8eb71845) (w 0x2dc52b80470806 0x2de59483ea808f 0x52e0a5815f0321 0xe640c8cce91779)) (q (w 0x28bc50689e71372 0x40645a886c28807 0x2d3c17989b089bf 0x200c04f8e589263) (w 0x24fc4bb8f4b1066 0x30743794b0591fe 0x279c8ae89b916ea 0x2c4e1938a029623))) (q (q (w 0x2ca63828d931db1 0x2aae05f82ed1555 0x386a2ecc4ab0bb1 0x415c4df8c4b1676) (w 0x19d633a82e4970f 0x28c25cfc51f177d 0x1a344e74bbfa2aa 0x1a2c4ed49cf944e)) (q (w 0x284a4e7c9cf0d1e 0x39044d94bcfa33a 0x30364fd8f8913ee 0x1e0460fcdab11d5) (w 0x2cf414c873f0df6 0x31e663685eb1546 0x100a646c78b1925 0x32340128b9118f2)))))) (q (q (q (q (q (w 0x30341d1917f0f16 0x11c8bf8e7b1722 0x1d1c5fe850c98f3 0x32568c08a46991b) (w 0x2cf43bb824d1919 0x336e2f485eb1546 0x2f6c3ba918f1679 0x11c3c58c790bbe)) (q (w 0x1d8422f820498f3 0x35441b82cc88bf 0x7cc0d6803f0162 0x117c173875d08ca) (w 0x16a40128747152a 0x34c60683a30d86 0x9441a385eb1722 0x336c1268bfd088e))) (q (q (w 0x3f948bf8e7b0bbe 0x1ddc5518247152a 0x31e43c58b490dc6 0x12e437a40d3808e) (w 0x28047c48b1281ab 0x28341f589b883e7 0x3e345fd89c2859b 0x37c4c0445f9efa)) (q (w 0x23a241bc9eb1362 0x296486a8649228e 0x34c7f18683140a 0x23a463688669627) (w 0x2a1c2898c0d8556 0x3f8c5898a011462 0xe645b24b1381a6 0x28147c68a17144e)))) (q (q (q (w 0x10cc3d58ec298f3 0xac4159861d190a 0x200c62a8d450aa6 0x23ac4778c7116c2) (w 0x270c320817d1a4a 0x294c51a8f8d142e 0x292c502892b12d6 0x2d848174c859efa)) (q (w 0x28c4475851319b7 0x3df41d186830f06 0x1bfc65e8b6e9a53 0x28047c489f71366) (w 0x34c7be8c851a52 0x11c58984491ae2 0x348463c8a52990b 0x35c4642868318f3))) (q (q (w 0x31a406980471626 0x35c40698c8518f2 0x324a069c0471626 0x26da589c78d0bbe) (w 0x288450589e5177a 0x11c58980d2977b 0x34e0508214808f 0x4652589c1750c31)) (q (w 0x2441e54c6982ea 0x38ec6254c79811e 0x3a62642c2a50b96 0x100425a4c9384aa) (w 0x10862a084208803 0x3c1a24fc49f1d01 0xad453544b5810e 0x34862f2854294d7))))) (q (q (q (q (w 0x2a4a498c3b91261 0x142c62243d787ae 0x211e2b388469527 0x3fe2622cfc1114d) (w 0x199c7f14d29854a 0x7ee14b81fa9b1f 0x24e26cfc56120f1 0x16dc7334939854a)) (q (w 0x376e2a0905c9b8b 0x4262714c0632101 0xeb48484e3b80c6 0x18b63168ee29ccf) (w 0x2d4a27ac55f09e9 0x89c0254b538b9a 0x3a060318f268097 0x3b4a74cc7991d6d))) (q (q (w 0x1dcc7aa4eb78d72 0x39062898e408ee7 0x4232769c01b2021 0x324c8944ee3875a) (w 0x2d8e21a8b629de3 0x2d92783cf310241 0xec04f4f278ace 0x3bce08c8ef2813f)) (q (w 0x18ca65cccb900c9 0x15a475346338f3a 0x129e58684a69d4f 0x31a2277cd7709dd) (w 0xbb40784c69811e 0x2f866bb8be081e3 0x37ca3e6c0290f99 0x3847ba4df39aee)))) (q (q (q (w 0x3d02794c2df01c6 0x3cc63c88f69190e 0x34126c7c7271b1d 0xa8c55547738ee6) (w 0x3c1e00e8f069557 0xc82752cd691d49 0x1c243e443218d96 0x129e2af84a68d97)) (q (w 0x1f32078c55f01e1 0xe8c0eb47c98a2a 0x1f3637f912683af 0x3d5606085cd0a65) (w 0x28da59fc507167d 0x28640238a070c0a 0x11c52a8641008e 0x34e433082c29ed3))) (q (q (w 0x208c43989c5017e 0xd5451b85130ff6 0x299a330c2a514c6 0x281c3308f759722) (w 0x1d1a330cf69008e 0x19043304f6987c2 0x30aa330c04714aa 0x183a7c7c51d0866)) (q (w 0x1fc42708105029a 0x37dc07c87c70b62 0x2c1c41d851f16aa 0x174447588e91006) (w 0x3b341cc85b5095e 0x28bc48b8ecb1a4a 0xa942ca8a0d131e 0x23ac6928a109f4b))))))) (q (q (q (q (q (q (w 0x3e942898803190a 0x41048cd4fa5854a 0xad43938fa513fe 0x3ea66548fa58ec6) (w 0x1fec52588d71509 0x38cc28982a5190a 0x3e447d28fa9054a 0xad42014e339f4a)) (q (w 0xa9460f8bc88807 0x18163028a1a983f 0x7ca201cc1f0805 0x38fc2da8b491cf6) (w 0x27fc4fd878b056a 0x100c50489f71366 0x355a0f9c6611c66 0xba44c882bf036a))) (q (q (w 0x264600c88c28807 0x5c00d8019116d 0xe461c89046916f 0x3e440f98ca90a26) (w 0x6c4c841f383e6 0x144c6424991802e 0x271c7f68878983f 0x307c49989ab12e6)) (q (w 0xd543904879854a 0x2c4443c89bd149e 0x26ca43cc2b51722 0x27ec4ff90411c72) (w 0x32a443ccb9110f2 0x355e8ba91309623 0x355c60f87cd1495 0x363c8934c1f8a26)))) (q (q (q (w 0x35c4433887f08be 0x21e41528513183e 0x7cc43c8f911622 0x28042c68a1283e7) (w 0x294a43cca310a26 0x35c45c88a5117d6 0x406c6f98a569623 0x23745778f551622)) (q (w 0x200c402889911d2 0x144c15288791a2a 0x28c44918a010abe 0x7ce0f98963148e) (w 0x21e63a28b970e7d 0x335a588cd7118d9 0xa74650860f02d6 0x1bca5cbc799062a))) (q (q (w 0x2e1c52b4c1f9826 0x2e1e3208a311402 0x373c05381a31ac5 0x154c197832d07f2) (w 0x23a45b0883b1302 0x40fc6928b5311d6 0x2e1c5888a130692 0x28c44918a010abe)) (q (w 0x1d2c3208963148e 0x68e2ca81f30e92 0x23a4583883b15d9 0xe647668d25095e) (w 0x245c51c83491d96 0x7ce1528a0d131e 0x282a576c2930e7d 0x142c5bc4b879a4a))))) (q (q (q (q (w 0x2e1c1c88b798f2e 0x367c89e90350d8e 0x219c40d88d711d2 0xad430288050ff6) (w 0x16540f98513054a 0x3c247cc43918c26 0x18cc78446058b16 0x13c5c28633862a)) (q (w 0x14b2302cca90c0a 0x162c2858e8d1ed2 0x254c8704b858f36 0x1b1c5c2898b1226) (w 0x21ac6f885b50ba6 0x235c4748c4b0f86 0x144c34387fb10ce 0x13475a4b85854a))) (q (q (w 0x162c2858f09170f 0xe445c2860499af 0x268c8704b85856a 0x174c36b896b1256) (w 0x312c3e1886b1be2 0x1fec43388d711d2 0x18145c282a522f2 0xad430486070722)) (q (w 0x45d47f68788970b 0x23a46cf8a2b19ae 0x144c40288671036 0xad41c88605170a) (w 0x19840d186070c12 0x147c2014391854a 0x200c1748ab10a3a 0x1e2447588271066)))) (q (q (q (w 0x245c4ab91590732 0x388a302c2a5141a 0x456c3c24b858b16 0x206c4748d9f1416) (w 0x2e14289880510ce 0xd1c15286e30c0a 0x9541c681410246 0x177c3bc82b50eea)) (q (w 0x20cc16641238f1a 0xe6437f878911d6 0x1e22166ca0d146a 0x18161d190930dfe) (w 0x18123c2c3170ec1 0x144c152886711d2 0x1de41a38123059a 0x1d82091c78d0bbe))) (q (q (w 0xb362c5863f07b6 0x2e4457984bf1ac2 0x1e343ba87790246 0x48e0d183910bbe) (w 0x23741c8ce7b1005 0xad45bc86c71506 0xf6e7c889f71412 0x1eac23d840907f9)) (q (w 0xe843db8a7b10ca 0x23ac2078783196e 0x2d8415382a915ce 0x367c7ac8b6310fe) (w 0xf6c4fc84310ac2 0x260c485894b1412 0x3e421edc9f704b2 0x5048bd878d170a)))))) (q (q (q (q (q (w 0x1dd43bc8255071a 0x16541ed85df0f1a 0x3e421edc9fb056a 0x39ec7ac43fd99ae) (w 0xff44fc84310ac2 0x222c1ed89fb056a 0x181c30481231f12 0x284a091c6610346)) (q (w 0x1c045f843db9a4a 0x1f0c36e8783095e 0x294c43591270ed6 0x23a44cd892312c6) (w 0xa943fd88d71a2a 0x34e21feca0106aa 0x335c4df8a230826 0xa944028aef07fa))) (q (q (w 0xff651885131402 0x1a4c25f82cd1445 0x2e448918a5315e6 0xff452b85df171a) (w 0x345447483db0f36 0x48c5188a010a26 0x48e33081a30c0e 0x367a04fc09f1ca9)) (q (w 0x206411b42cd95b6 0x20ec6fb90cd0f9e 0x174c2ea88e9160e 0x40fc7658ecd0f06) (w 0x22545098a5704b2 0x7cc32089231336 0x181c30486130b2a 0x2d2463641f38e96)))) (q (q (q (w 0x209c14389be87b7 0x28c4509904711d6 0x2f6c1a383db0c82 0x1d2c0f985df0f1a) (w 0xf6e18a876083e7 0xd545188721137d 0x7cc588864114ae 0x7cc3208a0083e7)) (q (w 0x48e33081a30246 0x24bc53583971571 0x2864152896f134e 0x28dc5268a0714aa) (w 0x321453141a38246 0x28dc0d18f750a26 0x19040918a4d140e 0x28620d1c12314aa))) (q (q (w 0x144c52a86410b1a 0x7ce0918a07146e 0xa5465186fb150d 0x21fc6cf8a2911d2) (w 0x297a1fec5131a2a 0x379428983fd0f9a 0x190452a86090c0e 0x295450381a303e6)) (q (w 0x68e3308123146e 0x3baa0f9d17f1951 0x29c1968b9f033a 0x28bc03b82ab03ae) (w 0x20cc1cc8957122e 0x20643f88a0d069e 0x35b425787cf0f8e 0x165486e8769232e))))) (q (q (q (q (w 0x23ac48b8a2f131e 0x3494474883b160e 0x7cc5068a39069e 0x362203bc1a313ce) (w 0xe4447541d78a26 0x219c6058ab48723 0x21fc1fecae7160e 0x2fec60983ea8813)) (q (w 0x1de0eb8076881f 0x11ee4758b611301 0x242c393917f2321 0x3e444fd89ff1306) (w 0x1de0d1807713c2 0x28c450080ef1425 0x3be320807780ee 0x326212dd17f04b5))) (q (q (w 0x1f1c3fa834b014e 0x3843238e470f5e 0x154c27a887b07f2 0x2d8441d8c551302) (w 0x349447588e911de 0x27b42af825b14a6 0x248c4cd8a011426 0x3bc4b18a471462)) (q (w 0x68c2ca80770e92 0x3be5cb802480ef 0x27c437f83910efd 0x27844f3851301de) (w 0x35c48c340ef808e 0x11c5cb8f9884b7 0x18640748d0887f3 0x2b8c62a8be3103e)))) (q (q (q (w 0x235c4708c7116c2 0x13d62e5876b11ba 0x144c27a83f51379 0x1e643b0855d09eb) (w 0x157c1fa89c68b1b 0x144c2c68605949e 0x5ac0b083e7068e 0x1e6412d8311008e)) (q (w 0x447c032416187f2 0x3a7427a84c3068e 0x328439e829b0aba 0x1e641888b970ec2) (w 0x183c27484db09ca 0x5840238971076e 0xfe4289860507f2 0x2e5c8c1416184b6))) (q (q (w 0x45a40b0c04702c2 0x2d845fd89c687f3 0x144c2af877f11d6 0xfe451c8a4f22ea) (w 0x5847c8825b02c2 0x361480940ef81de 0x28c428981619402 0x68c32080ef81de)) (q (w 0x23a480943f980ee 0x406c52b855f0cae 0x2c441fc8a471462 0x1dc07787490e96) (w 0x9bc0f340778346 0x2f4a077c2050402 0x8c410483c702ea 0x1fd41a580a70662)))))))) (q (q (q (q (q (q (q (w 0xac454b87af0f8e 0x24bc6a288670566 0x28dc289896f134e 0x31c42ca84331076) (w 0x315443d88f10f82 0x154c526898111de 0x349447488eb16c2 0x28dc2898a650732)) (q (w 0x29543208a1914aa 0x437a0d1c077140e 0x8265738b071a8a 0x82443f866b0aa5) (w 0x1a0c6c6877f0f06 0x29344b789a7125e 0x298a104c51316c6 0x299452a82091eea))) (q (q (w 0x1dc50381a3146e 0x27945b08d9e80ef 0x27c48838b7911d6 0x278c76686830d8e) (w 0x3bf45a48ad68347 0x8241c887888413 0x68c4fa85df0f1a 0x18243038adf13da)) (q (w 0x11c1cc89e70a26 0x45520d1d14f13c6 0x1c543638aed16f2 0x3b846548ecd0f2e) (w 0x181c4c88a0d1472 0x75c0f980470c12 0x5820f9c1a30c82 0xd403f809d1c8e)))) (q (q (q (w 0x1f1c5298a511fee 0x1b1c36b86cd0dc2 0x3b342da85d30baa 0x266c49189631d96) (w 0x144c3048607112a 0x3622104ca31008e 0x177c3c68e9318da 0x284c289820914ae)) (q (w 0x68e0d181f31462 0x1d840f9cea11d69 0x8263cb858b0a16 0x181c5008f9122f6) (w 0x68e0d189e1008e 0x8c64f68cd71cfd 0x27942c583db1f7d 0x181c11889f10d26))) (q (q (w 0x8c602381a30f36 0x75a159c20918ed 0x33647a743918c82 0xa5438a862d07da) (w 0x181c1c882b287f3 0x31b40b042b3808e 0x28c444a851307f2 0x181c188879b0566)) (q (w 0x3b6a0b0c0470c12 0xe4465442b38c82 0x2d8472b89be8723 0x28c4289901311d6) (w 0x2e9a0b0c1610722 0x283451c8b6716d6 0x210c4378f628723 0x6c00c88c11c16))))) (q (q (q (q (w 0x22fc00b88951322 0xba41518ab887f3 0x24cc4b989ab073a 0x293c52b8a391436) (w 0x35dc3d6886c89eb 0x35144ce8b151b52 0x23846388b6118aa 0x172c2898ba711ba)) (q (w 0xa8c6f6458d8abe 0x18b615188028c0b 0x1862330d1390579 0x2c346e087c518d2) (w 0x2d847048ae318aa 0x237446b88e118e2 0x157c2e58513174e 0x157c3358dc28dbb))) (q (q (w 0x1c866c6877f0a26 0x1b7636e890f130e 0x1eae151839d1a79 0x1dfc1ca86fb1a45) (w 0x1eac50847ad8f06 0x163236ec6410dba 0x37043c18413073e 0x38245718107133a)) (q (w 0x2e9c46e88d718e2 0x291c50990570abe 0x295c32084f48b1b 0xb7c810855289eb) (w 0x20cc5b0839b1cb2 0x3d8c4fa439b85d2 0x27b44f389eb13c6 0x100a3e6c97f120e)))) (q (q (q (w 0x23ac28e851f104e 0xe743d58ac90ba2 0x245c1c882a316ce 0x28341af8a2f12ae) (w 0x1b721c8ca310c82 0xe44289858d0a26 0x1c9c3e684f50e4e 0x3ce459e87768723)) (q (w 0x1e2c74a85e90bd6 0xe463aa80770722 0x1a0c528440399d6 0x123c85144f594b2) (w 0x1dd486087768b1b 0xe741748f288dbb 0x10d421987cd8546 0x144c4198b610aa6))) (q (q (w 0x210e2af89a31256 0x2cc4238835b17c1 0x1e1c38589c302fa 0x24ac52584491e46) (w 0xe4452987c512d6 0x212444d88eb1ac2 0x2d4c2af8a531086 0x11c61c884031496)) (q (w 0x11c2227c55f089d 0x37c22744718d06 0x100c2388a47137e 0x17340bc86188807) (w 0xe44201900282f3 0x1eaa1c8c3911a9a 0x27e15182e9013e 0x100e4e380df1359)))))) (q (q (q (q (q (w 0x23a2227ce150455 0x444855447187fa 0x32e2385ceab00ca 0x1f165518b4d0dd2) (w 0x3f646794843838e 0x210e42181c904a6 0x210c424c75b059d 0x319a421c3791e1a)) (q (w 0x311c85e90191fae 0x3434307486f891e 0x130c02d85731117 0x123c43786f922e6) (w 0x121c87782d090df 0x3d3485a85b3066e 0x45cc55f43378232 0x121c75549ad8df2))) (q (q (w 0xc4307906119ee 0x4644d690eb066e 0xc4c0e3886f1c86 0xcf255ac75500ee) (w 0x26c12982511fb2 0x1d5403b8ab50392 0x16cc0189060956b 0x21bc7218119135a)) (q (w 0xc67558375090e 0x1c8c0638aad00c9 0x21bc042807d1e02 0xcfc10f8225076a) (w 0xc416a81390686 0x1dc1c88843156a 0x3f6488b40318eaa 0xd0c0888a8b20a6)))) (q (q (q (w 0x741bc8eb11f0e 0x25d47a64843844e 0x3bfc8b984b9158e 0x89c0e181c5222e) (w 0x1dc1c880311086 0x234c62c486f8eaa 0xd1c16980b3154e 0x33ac3638f850626)) (q (w 0x9ec13e8c9a91a7 0x42ec0d688d303ca 0xc4113884310de 0xc63aa80770722) (w 0x33cc03f807d0769 0x1f161bc87c52256 0x26c0e482511d89 0x2c468585b29087))) (q (q (w 0x46475582c7090e 0x20403e83f890df 0x18487343f980fe 0x234e00d83b52292) (w 0x2ad63b58b6f1435 0x21fc5b08b0711d6 0x236c2148f7d0aa6 0x3aac55684c10df6)) (q (w 0x428c2da8cf7068e 0x1dc46980850ae6 0xe44018917f0eaa 0x8947b74aad891e) (w 0xd1c6214ab98e2a 0x283451c8cf716ce 0x15cc28990a30b6a 0x123c4698aad010a))))) (q (q (q (q (w 0x2ae48bf872707f2 0x1d5403b83910062 0x2c46858ef291a7 0x33dc19b4aad8232) (w 0x21455682cb1d8a 0xcfc64990b0866f 0x4641da8017188a 0x2b8c46e8ab4957f)) (q (w 0x2ad65f1887318e2 0x28e4564cc4316cd 0x1bec2da8ab5141a 0x1b942438f710676) (w 0x3ab40598145068e 0xcdc7be8aad1f0a 0x95c4698abf010a 0xc455c917f0626))) (q (q (w 0xcde3aa80770722 0x3e6a19dc51316b9 0x3afc37d85b5156a 0x18c24383471ee2) (w 0x2cc7be8ead059e 0x2afc0428aad018e 0x36547804ab59572 0x21bc895833f0326)) (q (w 0x2ab40638ab50eb6 0x46455f8843010a 0x1dc55c833711a6 0xe44018917f0eaa) (w 0xd0c8788eaa866f 0x3dbc3898019022e 0xcdc421c2271572 0x1d5403b83910062)))) (q (q (q (w 0x16ac445896c8063 0x2d3426184b9022e 0x71c551870b2156 0x1d5403b83791f0a) (w 0x17c04d909c866f 0x21be855834300c6 0x2f8c4398ae3218d 0x157c3ad88fb0166)) (q (w 0x2d343bb85b5192a 0x7247588253072a 0x21bc08890530136 0xde401883371f36) (w 0xcde3aa80770722 0x33c412288490eed 0xcdc08c8ec52156 0x1dc1c883790062))) (q (q (w 0x31cc7c043378eaa 0x292a437c5130aa6 0x1a0c82a488ba316 0x100a469cceb2036) (w 0x23ac4748b6107fa 0x432418985130abe 0x33ac5538c6d11a6 0x235c57190c88807)) (q (w 0x100c60c85cb0ece 0x100e7cf8aa719d6 0xcde0188391066e 0x2d844378e9d08c1) (w 0x431c04388eb088e 0x12fc1ca8f95076a 0x3bfc06a8eb10986 0x325c82981c50352))))))) (q (q (q (q (q (q (w 0x157c010801d169a 0x3e1c64a80311f36 0xe443aa807706f2 0x714829486f866e) (w 0x21bc00e85eb1546 0x1d5403b839106f2 0xc41c88403066e 0x100e6b08a22866f)) (q (w 0x1dfa437c2af0f5d 0x3c5a469cb030cd6 0x2d8462a855310f6 0x1b3c47588e911de) (w 0x29745b383270da2 0x286c49989ab12e6 0x41ca47dc55f0a26 0x23ec36685cb08e2))) (q (q (w 0x11c62af851318da 0x10cc23b8bd510c1 0x1f546a285530d5a 0x23ac4748c7116c2) (w 0x2d9c7d78b63064e 0x286c499897314ba 0x234a23bc55f0a26 0x11dc2e583fd11d2)) (q (w 0x144c636855f08e2 0x1ebc1f783f888e3 0x1f2c2358ebf1f0e 0x1ab42da85d3068e) (w 0x1d9c3b488a121ba 0xabc1568b070faa 0x1b343c08b2911d2 0x2924527839d0e0a)))) (q (q (q (w 0x247c4af89971422 0x1d5403b859508e2 0x144c189872718da 0xe4419b917f0062) (w 0x415c3668b7687f3 0x284c5288a5708e3 0xcdc8bf803107f2 0x1a9433243f98722)) (q (w 0x3e1442a81af08ef 0x437440483470f96 0x2c1c3ea86870ed2 0x23a42e785d1114a) (w 0x1dfc3668ed711d6 0x28348ac8a331472 0x28c448b898f145e 0x45fc0188c6d07f2))) (q (q (w 0x41ca1fcc391066e 0x1b34493899f1b1a 0x235c57190889013 0x46042e588090ece) (w 0x11c452848099832 0xc460c88091426 0xe4419b917f0e4e 0xc61fc8f9b07f2)) (q (w 0x14c415782ad1231 0x270219bcc711006 0x2a945f143919c72 0x3c21fcc5cb0f06) (w 0x21fc44388250fde 0x3c615185131cae 0x27c44d1892b0e41 0x31c448a44718d06))))) (q (q (q (q (w 0x21fc44c88e911ba 0xa8c36b86571696 0x157c23889ed14a6 0x33ac62c85cb0a26) (w 0x11c60188d71154e 0x5bc390cb39218d 0xdcc1f283ed072a 0x157c3c789a90b6a)) (q (w 0x2f44815845e8fdf 0x431c39088eb16c2 0x23aa390c3150abe 0xe54863872119b6) (w 0x26a42da87ef0ee6 0x11c42af85130f1e 0x26a45c68aa3049e 0xc43aa80770f1e))) (q (q (w 0xebc073472199d6 0x325418a8ef107da 0x36cc551824f0e42 0x1e3c5c683731352) (w 0x1c86018875500ee 0x172c3f7d06d0ecd 0x3e7c5538ceb18b2 0x271a238c4710e42)) (q (w 0x308a390c9ab01e2 0x2026018847104b6 0x201c5af8c911e5d 0x1dac3b3855f103e) (w 0x1d9c36f88dd0b96 0x31c45ad889911ba 0x172c5f1887315ce 0xad41dc831d1012)))) (q (q (q (w 0x1dc1b682d10166 0x2a9c2af83110eaa 0x2026018847119d6 0x1b5c5f18b3b1695) (w 0x157c5298a5720ae 0x96c4048ceb154e 0x1dc1b682d10166 0x11c401883110eaa)) (q (w 0x27d4499872084b7 0x1c8631688ea88e3 0x2c1c25348098efe 0x20dc43f8b6115ce) (w 0x129a40fc97f128e 0x25dc49f887311ae 0xa8c71c87fb1006 0x172c3208513103e))) (q (q (w 0x1d5403b831d08e2 0x129e12d80311722 0x89c0e086e71c75 0x229c02d88bd1e9a) (w 0xa7418a8b970afe 0x129c8c08b910f32 0x96c018875500ee 0x20de1ee8f98894f)) (q (w 0xc43aa8077094e 0xb641348ba2894f 0x2f2c3bf8c8f0f06 0x21fc44c88e91302) (w 0x157c15186571062 0x27b452b90570a26 0x258c4cd8a31148e 0x45c07383ec84d3)))))) (q (q (q (w 0x3d342d7805f06de 0xa7418a8b970afe 0x9a21b7cb910f32 0x2e44393869f094e) (w 0xe42134c03104b6 0x144c40f88090e0a 0xe4663684710b96 0x364c43f8bfb1379)) (q (w 0x325478482a30aba 0x144c1c889eb1492 0x1d5403b831d106e 0x9a4018825b1722) (w 0x1b341518e0c8723 0x291c4f68a5114ae 0x9a463683911462 0x9a6018825b1722))) (w 0x4e41a1836f0135 0xc441b682d119ca 0x6df 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(7,17613853160288775911932482322849480708),(8,1153060608667066549),(9,11363464596172608692259),(10,14056711752231344865312),(11,113261375897747),(12,113261375938718),(13,113262785314974),(17,8855365003568129228912),(18,123157383282747),(19,396347557091360773),(23,25635856415),(24,9187514499781652807872),(25,229254751756307),(26,1062978719441445059),(31,106663500726409),(32,86871754571923),(33,76473302905768810835624082),(34,109414427410578),(35,9187514498682141180090),(37,71637525696214962529476771),(38,1376393),(39,1638537),(43,15089778950057228369924),(44,130857655181387),(45,1058467972988494019),(46,170428664791065),(50,13691617436),(58,14942214005766452543494),(59,8486511200633676578936),(60,1396146674367512598),(61,65289816615538114453586056),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,131954281685163),(69,210562181644313),(74,6491123774564741343056225133461536),(75,1540287703919747097),(76,1071986469458370723),(77,11476992165),(79,767560607089197337690463404036),(83,1270064574820999191),(86,98966516719765),(91,176475978817561),(93,93091900048575593386844185),(97,10182836931263069331474),(98,10182981046451145187346),(103,98966986522773),(104,116558702747794),(105,52178243255081260601996605983754985491),(106,1080994218401947820),(107,11363613216609780801565),(108,2287666511907509387284),(109,1396146674166128665),(110,1540279456575512601),(114,1237138),(115,123156108132508),(117,106389051208817215082274837),(119,8486331029157569642632),(120,29319587333385205233876996),(123,1711436585125814331),(131,227055057387599),(138,986394981894971547),(141,105564391399488),(145,75264118759689451629117493),(146,1139531116745236628),(151,562996687028002841),(156,14228349077),(165,554663635604339182957342441620),(167,5192893615155299821884578911821960),(169,1540279456777158678),(172,1540279456575774751),(173,15975159608603635302422),(174,12886220955),(176,5050889511737495192585731386548283),(187,11437526296993122795542),(188,12986944725439595388953),(191,193137990638882247014594314246),(192,131952670105653),(193,616566985831266864190581186752),(198,105563922088092),(199,123158188531868),(200,3578961118364252413977),(201,864788446912544936),(207,517249968631458561703352963798508599558148),(209,616563661100768456126120804404),(210,128451984121095870547787811),(213,15436439719),(216,188022394527811),(217,188186834760201105790816354310),(219,2292152470062705267505270049783812),(220,139103993340097),(223,1541591888941272553707278082113540),(228,94569275629730),(229,98967590576290),(232,123156577591392),(235,6577365051),(236,10847144907794660253730),(240,8523323606392395554974),(241,95668787273890),(242,126455515512999),(243,126455515504802),(245,1769969080590188548),(249,616563660768677519905516888245),(253,7121258459103539544200),(260,75264524637605817308750005),(266,6369414459848786694579663816376346),(273,1058459173606678686),(280,616563661100768456125718102068),(283,1342132618984276011),(284,792374714829109685930913316909),(288,130870204740245898366631972),(299,8892389092256921264297),(301,9187559539076796997844),(302,1396146674166276143),(303,15348087425129976741913),(306,12080865429),(308,9187514499781652807860),(320,71938207566063035659657379),(322,1711436585461309493),(323,93090424349585941761245209),(325,11216124826914795126824),(335,1080987069898670284),(336,9187325324954648723604),(345,495452589363019826),(358,210563389628489),(363,7121289988698977624212),(376,11274821689),(382,15532428756830967447572),(384,12544200351321898524740),(389,227807566732758231721431154708),(399,3407982),(400,948299853193923863182257569851),(403,58830784970802),(404,210564597588033),(411,8539877397150623018251541989605380),(413,414379549934534676),(416,7527140881267734954138),(436,1541621604640814286542195166150660),(439,5050916749440858518964732421431477),(448,995401632870473885),(455,76171108344352201986490524),(461,573052621490361190199308478824574743609348),(466,210014304690223),(472,12886466746),(473,170428262187030),(477,563016480385048641),(478,210014305083454),(479,14352066847730554765318),(489,68010268680583499793031353),(491,9334921801040624099485),(493,1153058408301600937),(494,954869236425367636),(495,9445602264933326889115),(497,9335137974922652352688),(501,170428664864793),(504,188022394495043),(506,441401147497340953),(508,4612122915975459225620),(510,8458220421365709051710911130804306),(512,119860593516741),(513,131956832010312),(516,6957322110695485440338814535639122),(519,396361851547901977),(520,208915598762044),(523,11953868503918762827842),(528,121509458256021),(529,112163609419970),(530,116561924366530),(531,116561924391109),(534,683372221236001323004608028690),(535,1540279456575905865),(539,12027736546106405347394),(544,113263121064133),(545,126457260597442),(546,126457663258823),(547,126457663250626),(551,70729171052472615656767642),(559,1540363028990165104),(566,31057991499217333532818073915550196949525066727428),(571,881511234947517659560595226660),(573,210562986975254),(585,128656686538949),(590,12396716465226540212296),(591,1486237360290619461),(600,188022394626118),(602,932356736383549611),(603,1153054010590732464),(615,2341916595533227747800914502388030386405109006376332476420),(616,30830375736082308503060484),(619,15827801855187573358662),(620,123159329726664),(623,1062978718233215141),(631,3925101312243605790617171077072353393553489924),(633,77380144799411771899814089),(634,131957100691562),(636,12396716465226540220488),(646,1008921229322191048),(647,1080987069898670280),(648,121510263562434),(652,9445818464107209957583),(657,14647124667723489001476),(661,16644964520),(662,1121528812863496376),(663,762599174861357561160967536676),(668,136355146301539),(678,170980971003954),(697,120960977551519),(700,1008922878186299481),(710,71032583243129772234465454),(747,1947341606001797778061369811271684),(748,2515256503451195956328201246081028),(765,1135030266232520916),(767,131957436268774),(768,9445602263833278414911),(769,3547447),(770,4612172461069388365877),(773,15034212570),(774,210013902397502),(783,1585320401323098129),(785,1157548814259364036),(790,231453774987317),(793,75264524615070225240760456),(811,126035128795223068785655858),(816,51177002013389432873733359235772841990),(820,13423149177),(824,210013633929287),(826,93695551495308345140985878),(850,1459212463790161989),(869,63140865375838991487669998701407944708),(876,12027736557651680100423),(878,1153060608667246779),(888,138554573168874),(889,170428463489049),(901,70730241040197231972810914),(911,112161730027669),(912,210563054059573),(916,170428664815654),(929,9445818463005819003055),(935,237501088940082),(953,9335174019113236807867),(962,9445854480806647857320),(979,4612068861783069597721),(980,217894373720547091092858896392),(981,53881573220405),(982,210022493020323),(983,14647012050793696116740),(984,14794586003383372529668),(985,14942159955973048942596),(986,14794631044877875544068),(987,15089787958356128956422),(988,229256563884124),(989,4612231004565740724277),(990,3481957),(991,3579064711051689312281),(992,3547457),(993,1711436583582212125),(994,626468692350852486741131436194),(995,14315015698961427202052),(996,69293757435607832186108712034486059014),(997,14610163604140780027908),(998,767553957074780195950487011332),(999,14942204997467551956996),(1000,130869835760325128897200163),(1001,14351918195407746891782),(1002,3416427),(1003,14610172612439680614406),(1004,127243058445614023782727747),(1005,233103042428978),(1006,72844901930781155104465056),(1008,3252501),(1010,103915929641106),(1012,123158724927584),(1013,3449113),(1014,3514649),(1015,8855491124145616158812),(1016,3186971),(1017,3219739),(1020,3350811),(1021,227055728476210),(1022,187473309876274),(1023,3800398608442230980633),(1024,900825486174191657),(1025,231453774987314),(1026,235302065684530),(1027,193529079595025),(1028,60479716868149),(1030,3252519),(1032,3186987),(1033,3219755),(1035,126456723021888),(1037,3514711),(1042,3416373),(1043,3449141),(1045,1032535083077694282964859764756),(1046,3547445),(1047,1697923584133341206),(1049,3449143),(1052,14647093112288856678418),(1053,3416379),(1055,3547451),(1057,8892389109849510027427),(1059,1540287703919845449),(1060,1157562006049824932),(1061,14130498728526183071776),(1062,3383643),(1063,3514715),(1064,3416411),(1066,3252549),(1068,3187015),(1069,3252551),(1071,3219787),(1073,1558296054712672282),(1075,229254751731762),(1076,3285329),(1077,1711436585125765173),(1078,4371425195095786379622477731792614476696649734),(1079,14647012060140618694660),(1082,1711436585058967643),(1083,11363577188362316300313),(1084,77380144857959665627627696),(1085,12986944725439595683869),(1086,1860035030119137302),(1088,231453103898646),(1090,75263786578667493039292573),(1092,131404525985950),(1093,131956429095008),(1095,873790697559441448),(1096,37782916629923850497703956),(1097,918833841128644764),(1098,1035941175671111782),(1102,1693419986855043128),(1103,113261375897624),(1104,1711436583582310429),(1105,3416421),(1106,3449189),(1107,999920078253678739),(1108,3449191),(1109,3481959),(1110,131955623403604),(1111,3481963),(1112,1062978720179380399),(1115,927851486079336520),(1116,1053948976305422442),(1117,1116999371088609400),(1119,1135020367473262716),(1120,927847088032825408),(1121,954869784503271508),(1122,12080996517),(1125,14647174186978827886626),(1126,56631023542345),(1128,1720563080050130975),(1130,130857655943341),(1132,116556353404985),(1133,1058466322244468931),(1138,563009331411722262),(1139,1387144423317872681),(1142,3137899),(1146,71032693923599713257980084),(1148,837759151493054619),(1150,8892402629995650212009),(1152,9187564039926101582008),(1154,1396207697866981398),(1156,1387139475112747028),(1158,104466222637083),(1160,1085496718316322982),(1166,1715922041670615114),(1168,13422698520),(1170,945901050732883060657507491922),(1172,8781708647608557986005),(1174,8154442768665032343698),(1176,12080128057),(1178,11363757331797856657449),(1180,4612172439626495467540),(1181,9298240007917838893258),(1182,1396161518982594598),(1184,118761551200349),(1186,1117015864970518580),(1188,16644833369),(1190,76171182144862936817508547),(1192,8265015132419829735513),(1194,1071986469458288813),(1196,14056689230934203318292),(1198,118761551593629),(1200,15033376857),(1202,14630469655),(1204,136354475868249),(1208,15034212527),(1210,1080995317645312223),(1212,4612231013362437890104),(1214,2809918),(1216,188022998605846),(1218,48383209750550),(1220,12987070831177367224400),(1222,16118471665027722502496899308154044420),(1224,954876382378442836),(1226,3578961118364319522841),(1228,1387177409069359140),(1230,1531292599292960836),(1232,1387141674337476628),(1234,170428262187046),(1236,1153060607593291963),(1238,9298240007367009075354),(1255,131954818482279),(1330,136354475966553),(1331,16644964582),(1332,136355549855864),(1333,136352327213109),(1334,131957099831405),(1335,116561655308372),(1336,131956428709984),(1337,1080969471806275641),(1338,8892402629445357707420),(1339,126457260490810),(1340,11363757335096391540756),(1341,14462598659850004201478),(1342,1582191371073917402547305542893572),(1343,255040736181534674701181386756),(1344,986402131136774339),(1345,1711436585125814325),(1346,1711436585461358645),(1347,25636487227),(1348,869299194237984922),(1349,139104127639708),(1350,3383607),(1351,3088695),(1352,123160134688926),(1353,9187564039926101622980),(1354,1062978719374139562),(1355,14351864145614343290884),(1356,14499483139698522718212),(1357,1582216129875072045039775274549252),(1358,9150593986731289845845),(1359,76171182144862937220243660),(1360,1139541013624758459),(1361,139103053766828),(1363,131956832206944),(1364,113261375971486),(1365,382840057213919257),(1367,2810197),(1368,1396149973103820825),(1369,8117553784117240520858),(1371,1008905279020638229),(1373,102763159162152673310318617),(1374,140754468577483),(1376,1630371791967707210),(1377,1085496718316355754),(1378,1630365194897940522),(1379,1071985917487964323),(1380,68725651284028),(1381,136901278629940),(1382,139101912670389),(1383,11363757331797856657444),(1384,93700606493222620311191611),(1385,1153060608667033781),(1386,1531273906991308805),(1387,1080990366486618164),(1388,495430047629721638),(1389,3137879),(1390,1387139475112869893),(1391,927840490963058740),(1392,1711436584387829820),(1393,3383679),(1394,2809921),(1395,3416405),(1396,71335294308875746953150634),(1397,2793781),(1398,9445818464107209547945),(1399,3514709),(1400,210564597612600),(1401,139101912703165),(1402,228706539470904),(1403,544757999817130445397331189810),(1404,36573400640615597048528916),(1405,8892199939422498898056),(1406,9187564022331767832712),(1407,66526359494661),(1408,77380144655277889508679840),(1410,309516142686758941578592927768),(1411,3416445),(1412,3121529),(1413,139104395894977),(1414,12544348973408136634373),(1415,990910679573176515),(1417,12986944727638820266015),(1419,1139515171880214682),(1420,3383358),(1421,25636511823),(1422,633898146381185618046524702893),(1423,3088446),(1424,66526359568440),(1425,2531390),(1426,122608432963758),(1427,3449209),(1429,990910679573176521),(1430,1013428677710029001),(1431,1612347497383510054),(1432,96717644530288698296016921),(1433,188022595977238),(1434,2629941),(1435,113262516822174),(1437,3121493),(1438,139104396091548),(1439,9445872508949925273776),(1440,169882935853116),(1441,1724938037488025636),(1442,25636429903),(1443,1153060607593291957),(1444,1153060609002922204),(1445,1711436585126076501),(1446,1139540462862295221),(1447,12885368885),(1448,102266259726501),(1449,436895897461628957),(1450,11585118262331840045082),(1451,869297544769216676),(1452,77380587588830130597200053),(1453,3383639),(1455,188421),(1456,3449175),(1457,56630755082319),(1458,463919145634308158),(1459,3129409),(1460,3383361),(1461,3137917),(1462,563010433809350718),(1463,25636487233),(1464,13909259411126936551492),(1465,128651249950725),(1466,3129403),(1467,68726725247041),(1468,9187564045975026213039),(1469,8818372426333370523784),(1470,186925097590789),(1471,792351146642277355529981182014),(1472,1139516820946329748),(1473,41377109999040414936672191189641330873),(1474,77380440019376194557911200),(1475,8486475165788941131944),(1476,15436677288),(1477,16107765928),(1479,1153060607593291933),(1481,102266125508775),(1482,9445818460257039810735),(1484,1067481769648562348),(1485,1117025214779031651),(1486,1153060609002741948),(1487,1751945887061426180),(1488,57491281263333675548262985215131041796),(1490,72846082657525256110481568),(1491,1711436584052072501),(1492,1058468521871622306),(1493,208915598762076),(1494,1540287703315791945),(1495,9445602257235134111805),(1496,3088449),(1497,563009333559517249),(1498,563010432735363132),(1499,102762273749971679968665625),(1500,107214464581781),(1501,1693419986250801177),(1502,96722330611340846526169147),(1503,1035944475950907476),(1504,1396149973103845398),(1505,3652793136153727483908),(1506,93700237477263153050353714),(1507,1630365194897940554),(1508,25637159098),(1509,14094897792715420532815),(1510,569483248557709473859642834972),(1511,126457260539968),(1513,255037108223340089959562477572),(1515,38094199975604638822628474969489062136851554418692),(1516,231453103898649),(1517,1153060607929049276),(1518,126455112409190),(1519,3129583),(1520,32154284995055163370870887951536506863419136196612),(1521,1531274456747122708),(1522,11363464597822077575204),(1523,139104059367485),(1524,3129535),(1525,25636511851),(1526,119858042560602),(1527,1531274456747122756),(1529,1085497266528452719),(1530,3440705),(1531,131405465313438),(1532,414377900465627161),(1533,188022394601497),(1534,1153054011597381808),(1535,206716306915353),(1536,2547777),(1537,3088727),(1538,1053965465556934752),(1539,1544788004676763680),(1540,3579082729849386180633),(1542,1725007315579060283),(1543,3121463),(1544,9445872513348911407290),(1545,2810167),(1546,1585329197751697481),(1547,1693419986049572889),(1548,138553901514876),(1549,14130620340011451170884),(1550,3137847),(1551,188570405347353),(1552,103668635911130597608833032),(1554,93090424309049696622772249),(1555,3088494),(1556,138551887888487),(1557,441401147497431090),(1558,188029843734610),(1559,106389051208817215619457085),(1560,959370086870974611),(1561,1558330689396105298),(1562,235851150409750),(1563,116559507824724),(1564,46733405364249),(1565,4612122918174683791392),(1566,3121262),(1567,68726859595868),(1568,1139543212782231701),(1569,210564866080828),(1571,72544257098552912425738442),(1572,25636511847),(1573,1711436584052023349),(1574,188022595977241),(1575,104466155257917),(1576,1085498366040080493),(1577,68727060914268),(1578,3514721),(1579,194069708554265),(1580,138554573111420),(1581,188570204045334),(1582,396361851547828249),(1583,508955141908062281),(1584,9298023808193998979221),(1585,15385354707098933878834),(1586,25637543998),(1589,563000535318700054),(1590,15705358435),(1591,2809966),(1592,3449173),(1594,131956832010352),(1596,1441187618913452049),(1597,16108011720),(1598,1396172513696243753),(1599,12986944727638283395097),(1600,954864288220348562),(1601,1008926177526521949),(1603,139103322218668),(1604,139103053717676),(1605,96717644530287598717304857),(1606,77380144848952466238668976),(1607,3129375),(1608,1891580569482625053),(1609,15906611389),(1610,126458870956128),(1611,131957302050973),(1612,172627352576026),(1613,1071985916682657962),(1614,126458065264724),(1615,3440750),(1616,1153054010724966576),(1617,8892402623947866644656),(1618,119860995194963),(1619,3121211),(1620,131955623256148),(1621,16644735065),(1622,1153060609002922172),(1623,15033704603),(1624,15532428756830967447588),(1625,77378373754335464955224224),(1626,1058450378654703779),(1627,25636462695),(1629,4612231013361833705528),(1630,210562382970905),(1631,828759099802157095),(1632,14227767319),(1633,1711436585126076507),(1634,7121298999197035692195),(1635,1080987070838218952),(1636,12618613369198170800150),(1637,1153060608667033787),(1638,188022394347545),(1639,104466155388989),(1640,1062978717293699247),(1641,3121495),(1642,396355253672656921),(1643,75264524637605817308750017),(1644,1153054011731583152),(1646,131952670466088),(1647,9335137998564702781628),(1648,16107503719),(1649,188022595977286),(1650,1121502422638174372),(1651,1396161517975814166),(1652,2629694),(1653,131956832108628),(1654,1711436584051974173),(1655,1711436584387518493),(1656,8744810636617775857818),(1658,132507057873052),(1659,122608164495519),(1660,954873079749468244),(1661,188024609194009),(1662,16107864148),(1663,209465085984824),(1664,66527836176440),(1665,8633891473697612832933),(1666,1139547610761666747),(1667,25636487215),(1669,1826967),(1671,131956831748198),(1672,1085498367852232860),(1673,8892402629444485013660),(1674,1878054926186668085),(1675,131403384914083),(1676,11275280441),(1677,188022394503193),(1678,959372835851509917),(1679,206716306890808),(1680,1139531116745236676),(1681,1071985916682657955),(1682,25636118587),(1683,138555109474428),(1684,11585118260682169860122),(1685,1004421478052601992),(1686,9150593986731625611357),(1687,1396149973305196582),(1688,98967321780281),(1689,119858042708058),(1690,11363577187812761837597),(1691,102265856663610),(1692,1531270607113986073),(1693,229255087276082),(1695,98967321780276),(1696,126458065084500),(1697,12544200349672429731917),(1699,16108011688),(1700,3407931),(1701,1153060608600146113),(1702,131956831846452),(1703,13624737989),(1704,1117021365884354671),(1705,1153060606586699971),(1706,4683302147832440875226235008871917653831237636),(1708,1071986469458256035),(1709,990910679573160136),(1710,229255355785266),(1711,1080990367829360692),(1714,11806479210458210852889),(1715,470965917450381615364382445435432260993030),(1716,1711436585461309485),(1717,15436415097),(1719,14020606465495427686492),(1720,1139547610694770881),(1721,1153060608600088769),(1722,13624737991),(1723,193520556769297),(1724,12986944727089064550473),(1725,231454110531634),(1726,1703910586891928834940339568640004),(1727,986399931912011934),(1728,3407934),(1729,93089686452799196591702036),(1731,15121510078609214046209153087049875460),(1732,6577340475),(1733,1878054926790713394),(1734,948299853156998844339015778308),(1736,14351949740946371952644),(1739,131956025909338),(1740,131956832157786),(1741,131956831895610),(1742,1080990369439408224),(1743,188023401259081),(1744,210014305083451),(1745,128657827389637),(1746,1153060608599883932),(1747,9445737374571684036767),(1748,188022394601479),(1749,231453775011890),(1750,128654940856372),(1751,479133691380329832616210265950332205072388),(1752,1896063827138101270),(1754,1080990367291924544),(1755,63144699026110621330755484294800957490),(1756,25636511791),(1757,1139543212715417813),(1758,1139534415280119956),(1759,1540292101362303055),(1760,12544200349672429494291),(1761,463919145634283573),(1762,1585320401255964752),(1763,12544348970109601751060),(1764,68623058633117540774133881577303752708),(1765,1013430327178862740),(1766,16643334151),(1767,188022394150931),(1768,8744621485983115149468),(1769,1784990710425858906342686292344840),(1770,16643334161),(1771,1261056277933662213),(1772,9445818463005819019437),(1773,8634062631925674623125),(1774,563003285842649141),(1775,1342130966160039973),(1776,188024609218582),(1777,1693419986854780953),(1778,1117005968963780728),(1779,29621708098817222693388308),(1780,927837192025522216),(1781,92362802372648),(1782,4612172461069388365874),(1783,126457260441652),(1784,208915598319661),(1785,520014602124711450491054388202787102048260),(1786,138549740404857),(1787,114859537981652103437107245),(1788,7018530795329298214214326133735450),(1789,1558295504352813082),(1790,12765583798204147130397),(1791,1396148323836379161),(1792,1711436585125978189),(1793,11363464596172608577555),(1794,1396146674166259734),(1795,229253677752355),(1796,231452701007907),(1797,1008919577906888800),(1799,77379554481080115716948124),(1800,11363640238757300838436),(1801,1342104577746755623),(1802,104466155413658),(1803,76169411041232688092774554),(1804,3615931167705135464473),(1805,1531274456545533977),(1806,995398884292640925),(1807,170980635459634),(1808,188022998482969),(1810,126457663250629),(1811,8892344072204908544136),(1812,855786745685713044),(1813,102762273745468080341295129),(1814,12544222869319833788441),(1815,9445872513348911407301),(1816,9445872493556225515707),(1818,138554371817629),(1819,1053963273782206618),(1820,436899747094503449),(1822,1724175665335251888982071854546948),(1824,46733606666265),(1825,1080990367426560146),(1826,130305551278274),(1827,1751954682080706564),(1828,8892199939422498881672),(1829,115465181766875633651769426),(1830,12655308676420722188370),(1831,414381199201837081),(1832,1711436583985127484),(1833,1035937878478438546),(1835,188022193274905),(1836,1396151622773940262),(1837,12544200349672429731907),(1838,8043739782374401204373),(1839,1720545485716340783),(1840,37783396461460141648576565),(1841,71938207566063035659657382),(1842,71939609532131683140452521),(1843,9445854468161928601775),(1844,4464494904794943995929),(1845,25636069407),(1846,869299194237984938),(1847,1080970574069645415),(1848,11363640236558076231700),(1849,242662847204281874212022796308),(1850,544989436686303282),(1851,1080970574069645433),(1852,188022394601503),(1853,12483723315),(1854,3246996286230944432153),(1856,1153060604975882388),(1857,3088443),(1858,66526359543864),(1859,846844687145115951786761797654),(1860,4464508427689594912790),(1861,633900563900765432433706762409),(1862,72846082657525255842046112),(1863,1139513522209980564),(1864,9335137998563561709737),(1865,1153060608600146101),(1866,1153060609002799291),(1867,139104395993275),(1868,75264524615086170307109057),(1869,1724929240925380634),(1870,67707852740224707229941928),(1871,1878060973500547109),(1872,136901614280841),(1873,995407680587128986),(1874,960756323050513458860092686340),(1875,7748727318113728172134490251526210),(1876,1067465274222354596),(1877,112162871140533),(1878,918837140670292132),(1879,1062978718233223331),(1880,1139515171880214698),(1881,9445818464107209695401),(1882,8486475165788941131912),(1883,71637525768281353465749659),(1884,7010609527555590783143),(1885,53882177175602),(1886,228704324829209),(1887,990912328102273171),(1888,14130642860208812466201),(1889,14462751801482010001480),(1891,68623667174746010257258095112324513798),(1892,12986944727638819987481),(1893,68725651284027),(1894,68726725025851),(1895,126455918166068),(1896,9445818464107209695407),(1897,1080990368231964830),(1898,1004412131129745566),(1899,68726859587676),(1900,27918188606),(1901,495449840583950386),(1902,495449840583925810),(1903,8523224523902394065032),(1905,9445602263834016809135),(1906,864788446912536744),(1907,131953475772468),(1908,3121217),(1909,170428262039574),(1910,27918188603),(1911,12416589961),(1914,77379554481075716529324191),(1915,126455917781044),(1916,136355549446196),(1917,8892402629996791210153),(1918,1053968768722395188),(1921,1711436585126027349),(1922,8670983146620136554655),(1923,9335034398176925941915),(1924,1121528812863496361),(1925,9187451432341821792308),(1927,860289794953273506),(1928,8707921659766498492578),(1929,986405430141468826),(1930,1540287703919771721),(1932,123709890928812),(1933,8302025742198999892116),(1934,1139541563380416668),(1935,66524614688793),(1936,1035951070872600615),(1937,131954281152575),(1938,1067456477927940244),(1939,463924093436633150),(1941,121510733455532),(1942,1085494517682479270),(1943,2210970833029067331860461986643972),(1944,139104395993269),(1945,9150449855054633828516),(1946,1139532216055341243),(1947,145655974592827369775372087065332959723524),(1948,139101912670395),(1949,112163139592379),(1950,945890769034245209017639723090),(1951,65893504672012992762839186),(1952,1153060609002799285),(1953,846777897163497635),(1954,1139547610694721729),(1955,1153060608667197621),(1956,12885893177),(1957,3440702),(1958,8670969634721742938284),(1959,112163139592373),(1960,1693419986049474585),(1961,115465402717924725004705853),(1963,1067459227311104173),(1965,8892393622246639657129),(1966,1878069771338784859),(1967,121510263169170),(1968,105565801160862),(1970,14351828114618972332050),(1971,923348437818695816),(1973,9298194960917522522197),(1974,105565935427742),(1976,8892402629446632571036),(1977,594280739692542725493554921618),(1979,986391134141128853),(1980,138554572243065),(1981,15033114709),(1982,15034122329),(1983,138555110064252),(1984,1080990367828803655),(1985,1135039062929375356),(1986,1121499673456353444),(1987,1121499673456353443),(1988,116560715472954),(1989,1053968770869780564),(1990,131955623329875),(1991,463924643595051058),(1992,131953878425658),(1993,8855473106452666024104),(1995,129758144225455),(1998,382851052665741337),(1999,138554573144173),(2000,128655746220095),(2001,860290344910356643),(2003,1711499815500619836),(2006,131953878573114),(2008,128655343509562),(2009,11584848046354197815322),(2010,1080990367829459008),(2011,153937533927429),(2012,815237854552834195),(2013,918840439003709588),(2014,116561655308377),(2017,918837140468826260),(2018,8634062623129246097582),(2019,1135030259722166361),(2020,13893099706),(2021,918840439003750548),(2022,864790092890742843),(2023,12482723863),(2024,121508182917277),(2025,138552693194835),(2026,123709890977964),(2028,594282554151345458040014332077),(2029,1396254435030564926),(2030,1062978718233223341),(2031,71939388288306286689861830),(2032,1121502422705283220),(2033,131957100691567),(2035,1053947878404079679),(2036,1135012671696896063),(2037,999919527222878402),(2038,138550948364351),(2039,13422764121),(2040,122608030015637),(2041,990912328102264981),(2042,1062978718233108643),(2045,72846082657525255842046111),(2046,105565599031354),(2047,815246651786821780),(2048,131954281078848),(2049,131956831944768),(2050,846777897163530409),(2051,138553901154425),(2052,779216205366214819),(2053,102767992781118714835304516),(2054,1035941175671111801),(2055,11363739317948901638164),(2057,210022157467750),(2058,210022828556400),(2059,1720507014487425135),(2060,129758144315567),(2062,9150449851205470666900),(2065,441401147497431099),(2066,1387207645035118597),(2067,7084387462558729584693),(2069,92366560878616),(2070,1540359722535419986),(2071,1540357523243728978),(2072,1058469622255935695),(2073,72544367756496058011312330),(2075,71334150498142738969821340),(2076,1720507011533987898),(2077,210022828916922),(2078,1035933474257100859),(2081,210022828949690),(2082,900825491073204287),(2084,864793395117137981),(2085,14020390289414376366172),(2086,115461714013179711966904423),(2088,1878051628054650948),(2089,7822266263499604983954),(2092,93095774477390448622878779),(2093,113811936993429),(2095,126456320819258),(2096,8855500134100697202890),(2097,8302025745497400500383),(2098,9298212978621948969053),(2099,1053947874310463552),(2100,1058450378587398298),(2101,126456722931775),(2102,209473073135846),(2103,842268249215500451),(2104,210022828949734),(2105,210022425952362),(2106,105564391546937),(2107,136354878521464),(2109,136352327729215),(2110,210022828949696),(2111,8707732500335073534116),(2113,1396146674367512601),(2114,1053944575775580218),(2115,138554169589859),(2116,210022425952359),(2117,13422501973),(2119,131954281078847),(2122,1121502422705283236),(2123,121510263587013),(2127,9150449850652828827709),(2128,14020579464784290562140),(2130,9187347842952517140628),(2131,9298023808193998921884),(2132,68626060489171489230713972227800547356),(2134,9150593987837043474628),(2135,1711436584051974189),(2137,7600959373961925173337),(2138,9298158932676165722259),(2139,8191345281054673428652),(2140,986405429537317021),(2141,594282554151345458039745708195),(2142,72544257098552912358441155),(2143,918838790139060378),(2145,8265096218102433816648),(2146,11437445230550160056342),(2147,1720507014756220990),(2148,210022828916928),(2149,8744815148463807750298),(2150,11585118262331840045098),(2152,117270416607518954876960772),(2153,1013430877135560858),(2155,990909029164687507),(2156,9445872506202152771771),(2157,8670956115124821655739),(2158,208915598417965),(2161,1139540462862434485),(2162,72846488485888830205403332),(2163,8670956115124821647541),(2164,8670969634171584471212),(2166,71335294313372198815359139),(2169,72846082535912671397879967),(2172,72846082535912671397879968),(2173,960756323050346804231322861572),(2174,208915598368813),(2175,842274297536159913),(2176,208915598680141),(2177,72846082585455016682102953),(2178,8670956115125022998715),(2181,116559172567189),(2182,77378779596215884910551200),(2183,1153060609002791125),(2184,855787295844196525),(2185,1860040527677186101),(2186,846779546028302490),(2188,72846082535912671397879965),(2189,10182981076687983411221),(2190,77379554490088964776108233),(2192,1058448727910678691),(2194,15496328000625061617717),(2197,8670956106328527184019),(2198,8634067138823836827797),(2199,8634067138825112166580),(2201,9445872506752915439803),(2202,8117553797862142804154),(2203,1153060607526346933),(2207,77379554490089513994952861),(2208,12544920993788905619548),(2210,92362533806097),(2212,1085496717511090332),(2213,1071985918628978861),(2214,1076474123549687954),(2215,126455917600820),(2216,126456722907200),(2217,1080980466922553433),(2219,1135017068535447655),(2220,1053958868487168084),(2221,1053952271417401416),(2222,116560715481151),(2223,230905831325756),(2224,1540287703315718169),(2226,188572821504050),(2230,99517682000020),(2231,1121520017039073476),(2232,1121520016971964612),(2234,1135039055815106663),(2235,126456656355490),(2237,109963645870138),(2238,170437120532505),(2240,123156577443936),(2241,102265856516154),(2242,77380587629365828529954997),(2244,29622077177831479294066738),(2254,109964048523328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2473926 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0a1c8cd030135 0xdbc1c884718272 0x96c3cc8e6719ca 0x1d5403b836d05a2) (w 0xc613480310622 0x2eda03bc09b08e1 0x25643b5425b8ffa 0xdbe261842684d3)) (q (w 0x2f021c8c2550725 0x1a74511439385d2 0x11c64e78a5313ae 0x129e506839313cd) (w 0x15fe5ba8ffd0f0d 0x2b44502469da02e 0x119425d829e8ffb 0x41ac3c1481f88ce))) (q (q (w 0x3ba430d089106f 0xa4c10141cb8396 0x234e36689ee917b 0x64a47dc68f13c9) (w 0x24563a3873d04e6 0x44448cd1150685 0x286c63e89de92b3 0x1dcc4d4496d9412)) (q (w 0x267c54d47738f1e 0x28c24e7c92712ce 0x17c37c4a5da2b2 0x418c0c64a9b80c2) (w 0x3ce425f8abd0c76 0x2f6c36e89a906fa 0x163236ec78d0bbe 0x1f22c6c083010a)))) (q (q (q (w 0x163408b90b520d2 0x2a9608b85ae8b1b 0x2dba556c11721a5 0x235c5718fb51fc6) (w 0x87c6498342956b 0x2ad43b34ab99fb2 0x3a8c7c18ab91f3e 0x16bc2da85dd1faa)) (q (w 0x2afe01886dd022e 0x24ec46d914d0889 0x123c02d85dd084e 0x423c83544279c86) (w 0x3f546498fdc95a3 0x42ea581c48f00b6 0x640258cd104a2 0x16ac8188f4d084e))) (q (q (w 0x16a4361404b914e 0x2c4686d8ea31926 0x3f6455c8eb71275 0x87c5888889076a) (w 0x12e02585dd1faa 0x16ac23586ad09e9 0x23a43b387d50b6a 0x3f8c56890c7156a)) (q (w 0x3e0c0258f9f18da 0x12e01886dd157e 0x26fc27ac6831385 0x357c1518876956b) (w 0xdb455a915f104e 0x43b465a86c7068e 0x16c7218ceb1f06 0x30e46f74877914e))))) (q (q (q (q (w 0xf4409c8ab505a2 0x2b1c19c84dd0c76 0xeb4769848d0b5a 0x390c43b8395075e) (w 0x12c3cd88a700b6 0xce601886dd19d6 0x3f548958cb5084d 0x1b1c37d8b6c87a3)) (q (w 0x3b4c1ca8fd9153e 0x3cec1e883af075a 0x3e0c2da85dd1faa 0x12c01886dd0672) (w 0xf4602782048673 0x3b4c1d682210501 0xa06031847f0396 0x35fc10281c11c85))) (q (q (w 0x3cec0328ee3052e 0xa0602785ff0502 0xc54140836d05a1 0x4e423880310f36) (w 0x16bc2d581170222 0xa0619c804b114e 0x431c1ca8e8b08e1 0x3cec3b388d715c6)) (q (w 0x3e0c14085b50bba 0x12c3cd83391f3e 0x2ad2025c0310dba 0x23ac2898b611cae) (w 0x20aa140cceb2192 0x34e415180bf05da 0x21fc57388251abe 0x399c2898ab51cae)))) (q (q (q (w 0xa043cd8ed319d6 0xc402586070c12 0xa06146910c8097 0x8c4146c1611b35) (w 0x1d5402581230346 0x4bc56f404b8062 0x230445f8991113e 0x85c85b807e852f)) (q (w 0x16ba110c8a70442 0x1d1219cc63b02ba 0x61c70b442784e2 0x11c685a80e502da) (w 0x271a23fc1171d2e 0x1b7651c89f51556 0x2b62415c2a31bdd 0xb9c0e68def0546))) (q (q (w 0x1bec128876103fe 0x2c7439f83430c5e 0x16bc7828299043e 0x45c0428797009e) (w 0xc4025847f072a 0x11fc3738f0488ff 0xd0a23fc0310096 0xa6439f82490722)) (q (w 0x1e5c55685e11faa 0x11fc39281171d2e 0x11fe0258031010a 0x92443bc3910679) (w 0x17847ea829917fa 0xed414b85030672 0x12c3cb8e9708fe 0xa6458e43398062)))))) (q (q (q (q (q (w 0x45c2d78fd50c5e 0x42dc729447f810a 0x32040e381c31faa 0x1d8423f83b5216a) (w 0x1e5c74b83390626 0x429a19cc0310096 0xd1419e81ff0222 0x20c043827917ee)) (q (w 0x18be75185ae88ff 0x44403283912221 0x2bb466c862f117f 0x13c74b829308fe) (w 0x12c19c80310f2e 0x3f547a686f6957f 0x2bb466c81ff04a6 0x3a5c55f88891eda))) (q (q (w 0x20c0188797009e 0x2afe02583390526 0x42d403f8fd5216d 0x8147b681db038e) (w 0xa4c55f83130406 0x13c74b83390106 0x2d920edc0310096 0x22541ce908b0a26)) (q (w 0xce646088b71322 0x385c1a282251c69 0x11fc5768cd9117e 0x11fe74b87970526) (w 0x39044df8b051361 0x1b744158bcf0a26 0x279c66088e49057 0xd1c4158a0d1472)))) (q (q (q (w 0x94c03281110686 0x2bb466c81ff0d8e 0xe544448f6d04ee 0xce4149804f08fe) (w 0x1e5c0ed86070c12 0x11fe02580311d2e 0x80c312827d0e89 0xa4c23f83130ec2)) (q (w 0x76c30386090672 0x12c0188797009e 0xce6344889483b7 0x3e8223fcc2914ad) (w 0x4441c8482b8d9a 0x76e0ed8b888723 0x1da245fc2251935 0x3c224c8c78316d6))) (q (q (w 0x53e3cb8315029e 0x2e24319c04f0c65 0x2afe025803103b6 0x4e41a1814f0135) (w 0xdb418882d1009e 0x12c0ed8abf19ca 0x58453b404b8062 0x12c09181a30462)) (q (w 0x1632025c0310eaa 0x144c72b414f8c12 0x383a0edc9b502c3 0x1de41be8f390a0a) (w 0x16362c5878d0bbe 0x16c58185dd21b5 0x3aba02dc0310c0e 0x390c65a90690722))))) (q (q (q (q (w 0x181c24690b500b6 0x12c2c6814f1da6 0x45c238405b8062 0x3f7a1c8c58d0c12) (w 0x11c627f84391afe 0x1b7650d839d0db9 0x3f8c36e8ad11769 0xd1c7b086370b6a)) (q (w 0x86c7ea863694ef 0x29dc19f833d02ba 0x13fc85a84711c86 0x17fc1c88ed30c0e) (w 0x12c2c6858b00b6 0x111c230405b8062 0x2b445558d4c8723 0x333c53bcceb156a))) (q (q (w 0x23aa02dc05b044a 0x159486388819102 0x16c55a8ad101be 0x402a02dcceb0a26) (w 0x20c457391410bb2 0x1bcc2b2835d06b6 0x286c4fa89c70dba 0xd6e51c89331356)) (q (w 0x29dc801835f1a99 0x184c2ca858d06b6 0x16c1ca804b0062 0x1d843c68c5880b7) (w 0x26421adc58b0626 0x4e4168834715a2 0x40c483085b10d8e 0xd6c87385dd090e)))) (q (q (q (w 0x131a2c6c0310626 0x106428285d98906 0x71c08c8e430e16 0x16d47c2833f1f0e) (w 0x2c1c7d38767068e 0x3e7c56890c711d2 0xc4c3b0878d0de2 0x12c1ad858d0b16)) (q (w 0x3d321adc05b0062 0x3f641da8fd50c12 0x2ae478244199f2e 0xed43048117154a) (w 0x71c24386f88b1b 0x9ec13b81fd0d8a 0x10642c6827f04e2 0x431c289808a84f7))) (q (q (w 0xd6c1ca827b156a 0xc4c3b0878d19d6 0x16c018804b0b16 0x22e32486ae80b7) (w 0x1d1202dc05b1a8d 0x1e140fc82970e2a 0x53c0c186071d6a 0x1e5c3b08e970a16)) (q (w 0xc4025858b00b6 0x222421383b4829f 0x53c0c1860904f7 0x12c02d87970a16) (w 0x38d443b414f8062 0xa5c3a2874704f2 0x182475a878503f2 0x3a5c28581830c0e))))))) (q (q (q (q (q (q (w 0x162c02d87970ec2 0x53e0a780310096 0x9ec304815f0c79 0x8243038b828307) (w 0x142c3b08183029e 0x12c2c5805b0f2e 0x40c475a405b8062 0x13488285dd0a0a)) (q (w 0x16c3cd858b07b6 0x3b4a0a7c0310096 0x331483f8e4308e2 0x45c08888c500ca) (w 0x447479d862f067a 0x53c37885ff216a 0x1e6c025858b0ee6 0x1920a7c05b0062))) (q (q (w 0x18ac79d828112b2 0xf6c5c341838a0a 0x60c0fcc79b0b16 0x53c30386091da6) (w 0xc402d879b0096 0x13fc1e98760829f 0xebc1d68ed30c0e 0x1e6c025858b029e)) (q (w 0xb420a7c03100b6 0x33941b6831100ee 0x12c2c583db029e 0x1de018805b0f36) (w 0x1dc66b86071d31 0x16e018804b00b6 0x8c430382090519 0x16c09180470346)))) (q (q (q (w 0x11e01887550096 0x2252025d15b1445 0x1094230405b8d0e 0x48e3c789a880ef) (w 0x53e35688ed0f01 0x60e37e86c90c86 0x1afa0d1c21b0685 0x26da104c21f0dce)) (q (w 0x11a118c4131c36 0x113c1a242798ea2 0xa361ce8a1a84f7 0x1dfa14bc09b0685) (w 0x2af475f435b9886 0x1066419839287a7 0x2832213c71d0d89 0x395c4d941db83b6))) (q (q (w 0x152a227c9fb1f12 0x44dc3bc8e2f0fca 0x38bc69044718bca 0x163682c8a008a0b) (w 0x1b122ffc31321fd 0x6444fa462b9a9e 0x282450d8a4f138e 0x2de05b8d648323)) (q (w 0x2c1c5b0825f1a35 0x3fcc2a3425f91ba 0x1b763418bdc8c5f 0x207a3b9c0b31281) (w 0x9141a147859c4a 0xf123f2cfc306ea 0x77c340481f82f6 0x296c3668a6290ef))))) (q (q (q (q (w 0x256606587e49283 0x1d0253bcf490ead 0x38c43bc4aa58486 0x2ae664b8dd09557) (w 0x2afe34286971445 0x2fca56fc04f03fd 0x71c1024aed89da 0x71c0ff4b038532)) (q (w 0x12ec1368740960b 0x2c466a784230d82 0x1dea58ac64b1f1d 0x2c762f286eb06f6) (w 0x3ffa594cb9f10cd 0x8248744b3996a2 0x2d9621d840496bb 0x129625584a50c2d))) (q (q (w 0x26c20b9c173036d 0x420a0dbc2ef05f6 0x2dbe4e389f5060e 0x276a5c1cc931e49) (w 0x1e25c6c6910d32 0x9b435f4b919062 0x2ae43ba47398e72 0x1a5c5134ab98ef2)) (q (w 0x2e8e34b89f8972f 0x5fa5dbc3f51389 0x1864266815101d2 0x12c46f08da90c2e) (w 0x2d6c62a8c9117c6 0x231c4678b2715ce 0x3a62e585131192 0x2a625e0c6431855)))) (q (q (q (w 0x16d4299434b8696 0x2f461a78db6979f 0x28a25eac6931451 0x1a445ea4bdb8826) (w 0x2f545cb8a5e97ab 0x1a5434889dc97bb 0x2a5c070855497e3 0xf401c815297e7)) (q (w 0x302e1518e7482a7 0x1f1a611c2450455 0xbbc6054bf397e6 0x79a614c6431817) (w 0x43447524c39834e 0x6641994c439ad2 0x19842984333820a 0x2e5a330cae7104a))) (q (q (w 0x40f45bf4b9797aa 0x31167e8905297ab 0x3802633c5631159 0x6445c46db8db6) (w 0x8a45cc01b002e 0x255439f40238036 0xbcc4e249558dce 0x2f6e5ed8a3698d3)) (q (w 0x2d9a0ebc64303ad 0xca651a8a170652 0x1a02639c2130d61 0x1bf45e34c77839a) (w 0x31f64198f4a978f 0x1dea640c39d00ba 0x1925cecb9d0e5a 0xb4475680cd04a6)))))) (q (q (q (q (q (w 0x1dd42f98acc990b 0x1dda64bc78d0eee 0xcf265cc3830f1e 0x9c60c9826d04e2) (w 0x137626e84e90c79 0x331664185b71489 0x13ee21e84fb08c5 0xa460ef82910405)) (q (w 0x33162898cc50a65 0x192667cc031bc1 0x2a745f141fb83f6 0x5a43074a9d946e) (w 0x336e6498f4699af 0x219a06cc35f01b1 0xdec64346518ca2 0x28e2679c7770eea))) (q (q (w 0x320c5228a4f0b6e 0x292c6248a469907 0x1de43758c869a07 0x34367848b889a13) (w 0x34f606f856b1665 0x1926a2c2ff1b05 0xe741c94d57a00a 0x40026afc9eb1422)) (q (w 0x209c73d8bd51a8a 0x1a7447887c111d6 0x366c5ea8ee7156a 0x1a7634e88f10f82) (w 0x2d9c1ce841911d5 0x128c0948f2e8833 0x167c5eac7670ed6 0x261c2dd851b0b42)))) (q (q (q (w 0x23744468b75121e 0x181c27f86349a8b 0x3854630833e89ff 0x24e4813889098c3) (w 0x4260848fb89123 0x24e650d85c11419 0x283a652c5131949 0x1b3451f4d61873a)) (q (w 0xe8c7fe4d63948a 0x35a61ca833d1acb 0xd0c19e81631111 0x35b63218fa09113) (w 0x35fe3c18adb0961 0x2fea6c1c513145d 0x4f414b497d92fa 0xde43bb8b3d1fa2))) (q (q (w 0x264214bc78b1d2a 0x333402e4d85873a 0x23ac41983b2999b 0x20cc5b08ccc9b1f) (w 0x286c6c9cb6711d6 0x26f41f589fe9b2b 0x37cc5ea4da99422 0x2374475859f0b42)) (q (w 0x36544e34db3911a 0xd2e1a6834a9b2b 0x372a1a6c56b1b25 0x130c5794d938b0e) (w 0x28e05186569b6f 0x30c15c8e4710cd 0x1f1c3da87e30146 0x14c411f8131095a))))) (q (q (q (q (w 0x2b9c28a8e510ece 0xc3c87f40a3960e 0x1e6c2c583da8187 0x374627384668573) (w 0x18d431e81430319 0x63675a80851a56 0x1e2231ac565081d 0x3ac2994e0191d6)) (q (w 0x160c28a85b70eae 0x1f263e4877e81d7 0x347a659c3951965 0x15ac6ca4ccf999e) (w 0x30e41024d95938e 0x36566ca8a4e9873 0x193e28e864f10cd 0x167a656c7931959))) (q (q (w 0x1d8202cccc300b2 0x38363cd82650622 0x254270bc6fb0d01 0x11401f90b31c4e) (w 0x254600c801b002e 0xbe44478afb1ced 0x6400b803f1552 0x39da17cc2e70036)) (q (w 0x6400d855d12a2 0x1d4445d488f802e 0x6400d8017111e 0x227a45dc05b111f) (w 0x119c2858e0b0ad6 0x6c00b8045007e 0x22ec45b855d0032 0x6400d80171cde)))) (q (q (q (w 0x362447c88f112a 0x22ee1ce82e90546 0x389a4a8c5ef1691 0x304c03c4e238b16) (w 0x37a43a883389827 0x6400b803f15fa 0x16a19ccaa90036 0x306c5b3405b8ea2)) (q (w 0xa8c6404c1b8a2a 0xe743df889e9903 0x223c2c4846709da 0x388c70583391182) (w 0x11401f805b116e 0x1efe00c801b002e 0x2b9606f8ae51301 0x388c70583391182))) (q (q (w 0x11401f805b116e 0x6c00b87bf1186 0x3dca01fc89f0032 0x6400d803f0ea2) (w 0x31bc599403f802e 0xce65508d0880b7 0x18623dfc29d1945 0x1dea0bfcbcb02fe)) (q (w 0x1a0444a489f9516 0x11455486ff112b 0x1bec00c801b002e 0x8c488900c916f) (w 0x640228aa9116e 0xfc6f2801b002e 0x22e438288948047 0x11455486fb0046)))))))) (q (q (q (q (q (q (q (w 0x309c00c801b002e 0xfc6f2888f0eae 0x8e01f8de505f2 0x1d5a17cc24303fd) (w 0xbd401f8de5111e 0xfc6f280231182 0x2aa46328680911f 0x6400d8017008a)) (q (w 0x5e44788c715c6 0xe7400b803f0ea5 0x2bd200bc0231182 0xce4679401990ce) (w 0x1162c28e268037 0x1d9a19cc4a50a61 0x1da2447c5d30da6 0x330a44ac6d506ca))) (q (q (w 0x18d450e48b78dae 0x27da31ac9f9136e 0x180c4da80df0766 0x285a45cc1db110e) (w 0xb9c45c8801052e 0xa5e1888313139a 0x2006571884d1c95 0x20c0b1822b1d61)) (q (w 0x3343748cf1023a 0x40141688c850196 0x22e61bc83131f0e 0x205a460cf3f1d61) (w 0x1e2c3c78a170ea2 0x23061bc88c0902f 0x20403f807d007d 0x51c0d482a0807f)))) (q (q (q (w 0x9246448065188a 0x1ddc3bc84c5125a 0x17c44248c386f2 0x33c40578e80910b) (w 0x744428da500ca 0xde43bb8779098a 0x2aa62f282789543 0xde43bc8aa11186)) (q (w 0x221406882a09187 0x34662281a9048a 0x34464482451091 0x230c1bc8aa9125a) (w 0x18c3ad8c8481a3 0x3445a688c306f2 0x151c261871e9093 0x1d64690492d8a86))) (q (q (w 0xb446428e5d0986 0x3ac41a181630eb6 0x230c0688b4d06f2 0x8ac13a82029543) (w 0x13c0d4809b0dd2 0x1d7c2c482cf190a 0x1e2c3c7808906f2 0x33454540899186)) (q (w 0x2a2c066854684eb 0x348445c8b8a8dd3 0x1e2c37486f50986 0x11a2374c8c3169a) (w 0x12fc69088b9009a 0x89c15048b98986 0x22e403286f5019a 0xde455080890dd2))))) (q (q (q (q (w 0x3445a688c30f16 0x2b9452340899092 0x13d2068c9bf1462 0x1bfc02d44f595ca) (w 0x1ba65168a351982 0x1bd64de8cbd1a05 0x3df437a84f50dd1 0x1d4427ac0d1194a)) (q (w 0x1e34044881704f2 0x10da044c8c30f16 0x1fd44e1885b182a 0x133408183f702fa) (w 0x2c4c2d0859f0c32 0x330443d85b71b8a 0x214462a85530aaa 0x23ac47488ef16c2))) (q (q (w 0x146c60446e98f06 0x270451f86f58ad6 0x22e628d85a09093 0x23a4428869513a6) (w 0x1bd44e14a3f97d6 0x222c4248a3f1482 0xed404384910d82 0x222407c81130b6a)) (q (w 0x94c12287e50a8e 0xa84189875f00c6 0x740658c3105a2 0x2b9451646c1803e) (w 0x1ba665286e91376 0x3df4374897d1379 0x27418e86c1194a 0x2bc71482a08d83)))) (q (q (q (w 0x22400e8379162e 0x435c3e28da28dd3 0x9e455488a71d7e 0x7c00e88c30f1e) (w 0xe5436046f58112 0x1e3c1bc88170dd2 0x1e3437a80890f16 0x1e3427a46c19186)) (q (w 0x1b0433386f50f16 0xed227ac8c3102e 0x44c3c287c5810e 0x18c2a489590846) (w 0xb441508ea10ebe 0x199c37484f50196 0x22400e801f0d82 0x230c3c6878f0f16))) (q (q (w 0x47c020408986f2 0xfc3c28041810a 0x32242fc841b038a 0x4942a385491d42) (w 0x47e04482d105aa 0xa8620d8ea108c9 0xa84802804d08c9 0x106c21c85431912)) (q (w 0x10e626185428543 0x13d664480650ef6 0xa8401f8f8719c1 0xfe333811f0196) (w 0x13d4031829f03e5 0x7ce333811f019a 0xa7c0f99005170d 0x47c06684f500c6)))))) (q (q (q (q (q (w 0x369201fc03f0cce 0x28f208fc7790bea 0x15c43ab41f38d06 0xa863cd8760853f) (w 0x15a430c44f58622 0x1dfc13587828d83 0x1d7e2f787788dd3 0x1e1601c803b00f1)) (q (w 0x35f240bcf2b2269 0x2448482bd0262 0x2b6c599488b836a 0x1a5c50548a78f06) (w 0x25660d381e29187 0x13be64786e909dd 0x31324bec0cd00c9 0xfac4df4a3f8ae2))) (q (q (w 0x342550ca011426 0x200c0ed86410ea2 0xa8c5e488eb16c2 0x142c2c84af5994a) (w 0x5a31cc63b0c72 0x80a38cc7190e2e 0xfa258bc04f1872 0x1cf25c3cf3b075e)) (q (w 0x3da618c6e50a12 0x12cc35e4c0f981e 0x30e638886e50e82 0x324c622c4c30a95) (w 0x313618782d11f96 0x2dd2632cca70ecd 0x290c503851b197a 0x1fc00b4c6f938a)))) (q (q (q (w 0x3d3c6ab407f8102 0x164a040c30f1a3a 0x31ba65ec75121e6 0x21946fc4c6f972e) (w 0x21fc38187b710a2 0x146c599805b18be 0x28a44e28a4301be 0x2e5c4d3896f14be)) (q (w 0x2d441d7833f01f2 0x126c33d85730d8a 0x1a7c0a6855d07de 0x10fc00b8cbd0de2) (w 0xb3c202804f0522 0x12e45b284c50a86 0x1d4404084c3061e 0x1f603e807e8d8b))) (q (q (w 0xb3c06581c30d8a 0x31ba03fc30f05a2 0x13c3a88e491fe6 0x31342a182cb0aba) (w 0x12e4187807d16ca 0xdb404084c3098a 0xa740fe42cb80fe 0x80422c86808d8b)) (q (w 0x150c2ae8ff318de 0x1b1437886b70ea2 0x7740e182d3035a 0xc3c03f836d0596) (w 0x130c26290d70972 0x1a44520407f8102 0xb2e37e8a5e8403 0x1e540c48ef507cd))))) (q (q (q (q (w 0x11643a890ac88b3 0x13c21f8291002e 0x70c03e8b65080a 0x435c03f8383059e) (w 0x130c25c84bf098a 0x117a03fc30f0102 0x11665b0843f8d22 0x29044e180eb1495)) (q (w 0x117a075c691115a 0x3ac348887316b6 0x10fa075c4591136 0x3ae07588c716b6) (w 0x1a4421fc2fb1385 0x34f222fc75708b3 0x271454e8a43155e 0x3ae65580eb149a))) (q (q (w 0x123c00b81090085 0x25c42708d0b00ca 0x16c42d784b901aa 0x4e412981c301d6) (w 0xc3c16882cf0166 0x1e4c3a8838300fe 0x2d1a021c76f0f2a 0xb44021807f1ebe)) (q (w 0x2d62075c383061e 0x2e040638a8b167a 0x10e187804301d6 0x9dc075c3af002d) (w 0x1c7400b41099e1e 0xebc19e42778e36 0x28dc2bd8a288973 0x362225fcfbd138a)))) (q (q (q (w 0x17c42a3457b8a2a 0x15bc51446b7819a 0x270a37ecfef138a 0x106c230476f8ae2) (w 0xbe480448ad8876 0x192c6c541c18382 0x2a763ce913e85f3 0x330a557cb7513fd)) (q (w 0xd0a5a8c5bb123a 0x2cec6e34b97844e 0xd7c8014b3b9e06 0x317e1b9833c989b) (w 0x393c2da81231ed5 0x31be0238a31147a 0x99465ecf3b067d 0x33862a18547083e))) (q (q (w 0x192064c0c900f9 0x33ce19f8f57027a 0x26fa684c5e7008d 0x1e0c4758c711c5a) (w 0x355e5238a3d13da 0x1bfc6bec2a30565 0x355c4e189b11b17 0x17f40a183ed053a)) (q (w 0xdcc7458395062a 0x1e3c3a88d05098a 0x145413c85fb0112 0x14545ec4dc587ba) (w 0x3a2c1ca8f4b0aee 0x1e3c68284c506e6 0xf746e282790bf6 0x292c6c589ea97b3))))))) (q (q (q (q (q (q (w 0xa746ab851517b2 0xc542fe814307da 0x13141b98e8b072a 0xf743c787511a0a) (w 0x2f6613c85fb0112 0x28ec6abce391375 0x16d41ee8bd913d2 0x2f6613c85fb0112)) (q (w 0x26e47be8ca51811 0x26f2604ca2f0b6a 0x1eba5fcc9eb17f2 0x31744dc4d8b9c0e) (w 0x279c50682a31efa 0x17ec0448bd9194a 0x38e44da4c5d84f2 0x104c5eb4dc593c6))) (q (q (w 0x23a420680e116c2 0x306c5a9841911d6 0x9c4dd893f16ce 0x16d418e82a31c72) (w 0x17ec04489311efa 0x2b944d8402784f2 0x9e42fd8089004e 0x9e42fd80891b8a)) (q (w 0x2fe462e8bd90b6a 0x2242da8ca518ba 0xed2013c2790bf6 0x58e1a1833d02c6) (w 0x17ee35f84e30d85 0x2b964748b071505 0x2d4e1558e1f1a5d 0x229a042c0850f89)))) (q (q (q (w 0x270c3e2c0df0aca 0x190432381d897af 0x247648e876697b3 0x306e3898715002d) (w 0x317620084e30d7d 0x5a62728169002d 0x1f2697c3110701 0x11ec5f540c7818e)) (q (w 0xbdc62d8bfa88f7 0x324c64b4c5b81be 0x36926e2ce93023e 0x1e3c1c18d4b1a5e) (w 0xe0c3ca877c9a5f 0x18640b986169bcb 0x337e2f78cde82e7 0x33ce2628c9319e5))) (q (q (w 0x1cfa6f4c6cd13b1 0x2782137c27d04de 0x103e4d889e3081e 0x27044df86492311) (w 0x3e2c1fa46499372 0x443c0184df993f6 0x278a018c7510f16 0x20cc15f89b100ba)) (q (w 0x2cc3c488eb104e 0x16243b0854905ce 0x359464680310bfa 0x1e2c39f86fb1cf6) (w 0x1c940108ae88063 0x1632137c26f03ce 0x380473d88271af6 0x142c652826f15be))))) (q (q (q (q (w 0x1bec01885ef0bbe 0x35943a3873f17fa 0x3ce41238251049a 0xd1c0328acd15e6) (w 0x1e2c3ba87770292 0x9c1c640318ea2 0x3a722c6c149122a 0x45742ae84b10852)) (q (w 0x219c40d88e90f12 0x2ba673d8641100a 0xc2c1d186611db1 0x258c4eb8a0105d6) (w 0x2ba44f68a311336 0x1d842ae8e7b0ea2 0x163468283d9053a 0x1bec65283470b6a))) (q (q (w 0x1f2185c78b0e7a 0x137c0e187250082 0x2832020c27305a6 0x1040598be31812) (w 0x16d42a984291aa6 0x17cc55e87770292 0x1dd42fb85e9194a 0x31c418980891972)) (q (w 0x1bec3c488eb16c2 0x2243c58cb91aca 0xc4c3b0855d0ea2 0x1cf41858cb9122a) (w 0x17cc2f485f7097a 0x1ddc0188063096e 0x17f2018c78b0eea 0x130484b80470a16)))) (q (q (q (w 0x11740ff83168083 0x17bc1378761191a 0x2ff4020910f0a76 0x94412687470e7e) (w 0x13040328af3048e 0x5243a880310022 0x463c587750eee 0x39ec32491891bf1)) (q (w 0xfa40848f7d0686 0x3df457a840e8063 0x22140188317004e 0x116c28080210ec2) (w 0x16d4203836f0a22 0x31b40a1813d1926 0xc66528b990ea2 0x40b2020c31305a1))) (q (q (w 0x113c81783a30c1a 0x2014475881b0213 0x3df40208e7b1006 0xe8c3064149804e) (w 0x206c7be810884df 0x39ec401880511d6 0x1c1441b410998da 0xc2e3a8878920e6)) (q (w 0xc5e3a882a313d9 0xa8c4f78efd0d5d 0x23ac47488030faa 0xebc3a88c6d0616) (w 0x24641ca8207002e 0x1d44084833f0686 0x111c23243d9994a 0xb44010804d0eba)))))) (q (q (q (q (q (w 0x14040a483d9110a 0x51c09e8c930d8e 0x2e643a88c6d167a 0x32245518ca50dc6) (w 0x18d2207c0110dde 0xb4414b80d10d0e 0x23b404540d18112 0x26fa045c7050f12)) (q (w 0x1d445c4429798de 0x1196475830a88bb 0x8b440183e91ad2 0x11740138e7b1f92) (w 0x103c286808701a2 0x324c376878b0062 0x31b459e81470286 0x32943718b990ea2))) (q (q (w 0x443778c891546 0x329463681488063 0x843ae80768293 0xd0c042822b07da) (w 0x42404384e7067e 0x1b1c0a4845d07b2 0x50c09e8c930dda 0x2e643a88b3d028e)) (q (w 0x32245518ca50dc6 0xc43a280110dde 0x1d7403d40778f16 0x1040688021009a) (w 0xc403b888505a2 0x324c3768751194a 0x322455186e31732 0x4459e81470dde)))) (q (q (q (w 0x1de3438a1e8063 0x10a463b407b947a 0x27040788a328287 0x249c4cf89ef1492) (w 0xe5410383170116 0x39ec18e833f0686 0x13ac2148c2a8117 0x5c010855d092e)) (q (w 0xf3c1d7822b0ec2 0x3a8c13889190686 0x424636860b194a 0x342045cca50116) (w 0x1d740c980871d6a 0x22c1688ea10622 0x1bb4363878b0ea2 0x2cf40a3813d1926))) (q (q (w 0x3294018873b0e62 0x1bbc5cc8aa31912 0x1192045c0110dc6 0x31b473d80d19006) (w 0x359465287510082 0x324c045829d004e 0x322455186e31732 0x4459e81470dde)) (q (w 0x2c403e40278062 0x391401081ca8063 0x16242a5875d009e 0xc2a045c7510a8e) (w 0x23ac59e83871aca 0x31b40238ca51006 0x1de4620808b0ea2 0x3a547a08e7b0dde))))) (q (q (q (q (w 0x44371878b004e 0x11c65280d08117 0x39ec3a88c6d1aca 0x151c2c48b888163) (w 0x3a5437187510162 0x1de462083871e82 0x4459e878b004e 0x21fc69e40118116)) (q (w 0x22e1528804804f 0x27b2058c4731e6d 0x26fc51e8a471c56 0x24c45a789e281a3) (w 0x27443468a308213 0x40ac4df4149946a 0x8b68268a568397 0x11c2138cc570c39))) (q (q (w 0x9e43bc8f3907a6 0x1794897430b9552 0xc2e18586f50eb2 0x30446ed87590249) (w 0x1d6460843878616 0x9e41c38d210616 0xf940af8a908617 0x15ac12f438787da)) (q (w 0xf4e1ce89e2879f 0x26f21ecc7190d01 0xc2c62c440f85da 0x1da2232c75108bb) (w 0xc2c2328f9f20da 0x2642232c3470ea2 0x3164238cad1189a 0x1e6c7cf84979a9a)))) (q (q (q (w 0x1f225bc30b0ea2 0x40147c3870b083a 0x376c71b80af096e 0x364c8b885db0ec2) (w 0x12de23282790b0e 0x32c2f18b0f00f9 0x3e1c3ac82d10102 0x14ee29f82d08a23)) (q (w 0x143c85b905b0b59 0x19424185d9198e 0x435c2a590b900fa 0x3bc0e38f2b0a76) (w 0x1e8a077c04f0de2 0xc2c13c84b70a22 0x1624077450f88ca 0x11947c3850f0ec2))) (q (q (w 0xc2c3a88279096e 0x44bc2da87ee81df 0x11747cf8c7b0b12 0x9e43a8830b01de) (w 0x37c472900281df 0x2ad418a8f9f1b2a 0x1d4407783131a9a 0x176c89644658616)) (q (w 0x119425bcd9322e2 0x3be13c80ef0626 0x162458b808710f1 0xc547848799053a) (w 0x9e418984b688cb 0x9e42c387970ec2 0x301452344b781de 0x38dc20f871e8a1f))))))))) (q (q (q (q (q (q (q (q (w 0x144679585430a8e 0x32c229dcaeb1c35 0xaf22a9cf4b06be 0x1c4387458d9682) (w 0x222c5cf407180de 0x1de42fc8da48b5b 0x17ce63e8e588bb3 0x2d6230ec0b31175)) (q (w 0x391435e46359a5e 0x16ec61f4649929a 0x19266a786488cc3 0x1b02166c2cd0f05) (w 0x1ba2096c12d026a 0x15a446380e915c6 0xe0c021877681d3 0x32c12288c08d1b))) (q (q (w 0x51e0a38c890bca 0x158c2898b711a3d 0x24645cb8fc48deb 0x144c2b181068e17) (w 0x22444198fda8e77 0xa8c6b2810911d6 0x3fb47ed478ba076 0x28d45eb8a4090f3)) (q (w 0x25b460e822c910b 0x3dac518422d94ae 0x26d417b89cc9123 0x37c4db42f185e2) (w 0x23068178555175a 0x28c2472c5c11c9d 0x159461a40d181a2 0x3f6c4e3883501be)))) (q (q (q (w 0x2e5a41acca51472 0x2c4a09bc141026e 0x24e450741418b6e 0x274c2e089d091db) (w 0x26ec72889c6922b 0x7408e49279372 0x39600f80e4803b 0x48208ec01f0239)) (q (w 0x27403e401f803e 0x2be057807c813b 0x1f208cc11900f9 0x43c03e41138226) (w 0x1f6065807c821f 0x3442065cd710615 0x15dc0bc41218e22 0x9ce139873882f3))) (q (q (w 0x2c4239cc2ab1bfd 0x15ac13849318e2a 0x25362af8d7e84e3 0x33124b6c6831b19) (w 0x4431a499b8a4a 0x203e40781d88c6b 0x2a4615480b90581 0x2a8e57380a31b8d)) (q (w 0x1e0255ec02f0c31 0x1e0a568c703073e 0xefc3c04ae98742 0x228444787c7033e) (w 0x1bd42568766833f 0x347c4648b070ba6 0x175405e8af88deb 0xfa413f8022817b))))) (q (q (q (q (w 0x62c27480239b4e 0x1bbc59e8b99153a 0x142c3df87470dc6 0x21344314aeb853a) (w 0x4c4094853310e6 0x1dac3b386df1e5e 0x145415a890b1306 0x2a4a57ac3b90b82)) (q (w 0x21a43fb4a93985a 0x185c08184cb09f2 0x49c54989ff0282 0x27e42d0859f0142) (w 0x14c42038413082a 0x2d844268c551b8e 0x237446b88e118e2 0x27ec2e085150e4e))) (q (q (w 0xf0415d8f2e8283 0x2b8c64742bb8262 0x101e0a28a8a8783 0x2f2220ac6871401) (w 0x132e4ff89f71d82 0x218c0bc8ec90205 0x21440198c550fea 0x23ac47488ef066e)) (q (w 0x21a62bb85b70a2a 0x2bd46d98e7b04b5 0x282444d88dd1922 0x40ec3eb8011066e) (w 0x21a46478b450dd2 0x190448589831296 0x132c1dc8a010a2a 0x96e4ff85b70aee)))) (q (q (q (w 0x2fc3fd88730a65 0x45ea265c9e11cf6 0x40ea434c3111202 0x17044758a090022) (w 0x190473d84cb1006 0x2f22265ca010a2a 0x1b7c3e5833711d6 0x5043b388a121ba)) (q (w 0x21a450489f70b82 0x252c2658f910022 0x1454320890b1306 0x27f44fd89b304b6) (w 0x27ec2b28a01008e 0x36dc3ba41419366 0x17bc2c385430ef2 0xd344d9425b8f1a))) (q (q (w 0x460c2c48f0913ee 0x28040a0841513f2 0x32044f043379b36 0x1d844fb89b30626) (w 0x161c3cb905f1e12 0x366c0a0833713fe 0x176466d8e928283 0x16ec6038846866f)) (q (w 0x5063a88140882b 0x1362265c65b0a5d 0xa7475987410f3a 0x196e3c889508a5f) (w 0x2632260c4c10845 0x211e30b86190952 0x18842a184530881 0x114e280873c8883)))))) (q (q (q (q (q (w 0x2892310c6cd1381 0x1b3451948698d9a 0x252e3668a489217 0x254636686e1139d) (w 0x1d024c1c29d0e81 0x12f4286498d8e32 0x1b160e186c4939f 0x5a328c2ad0ca1)) (q (w 0x1c6428c87191da2 0x170455145198f3a 0x1ce460e8b7493fb 0x2bd63668a509527) (w 0x2c4639f8bfd0e49 0x1192589c69710d1 0x31425a0c279096e 0x1d025acca6d053a))) (q (q (w 0x1a646f44b7187aa 0x1c6459b8680975b 0x2f8e2b48d0097af 0x1b7c64786e912a1) (w 0x301608b8a8897fb 0x8843a084bd00c9 0x5c3078295042e 0x14044c18eb88443)) (q (w 0x21c34b88691e5a 0x2a2419e81110442 0x29b428c871906da 0x1b8426742218d8e) (w 0x35dc4a884d51a36 0x315464886e90f0a 0x2b8c5468b5b0782 0x1d5c46388cf164e)))) (q (q (q (w 0x1b7c2b48be315fe 0x234c3c2c2ef1296 0x14641dc82211307 0x114a110c6c714da) (w 0x1a5c434850116e2 0x1c6411083ad002e 0x1882110c6c714da 0x15a47428b7185f6)) (q (w 0x140400b4c079296 0x307660390849813 0x1b1c53685190442 0x29b428c8c068443) (w 0x2dc43ab4c078d8e 0x262444d8b2716e3 0x358c14a874109da 0x252c2b487630442))) (q (q (w 0x29b438c86c70a32 0x2d641ea8eb88443 0x14042298f2d0e82 0x1a5c469886906da) (w 0x421411080170f0a 0x1b1c38c8519180e 0x2ff2110c3b914da 0x2b8c62a8c911796)) (q (w 0x16ec46388cf164e 0xcfa1eac56916e2 0x260a3c2c3af022e 0x30741dc83af180a) (w 0x8843b183d51ac6 0x142c58943d58c26 0xf544a5879d0e7a 0x309a4c1ca6d0d8e))))) (q (q (q (q (w 0x3d3c4694b138df6 0x1d5c17382ef07da 0x142c28488690ada 0x2c4c5d6829d0e8e) (w 0x884363879d0312 0x252a110ca6d1306 0x1e0a110c22107aa 0x18821eac2211056)) (q (w 0xf544758b27053e 0x886110906705ea 0x1d8c11087511281 0x33b21eacaf50443) (w 0x142c3a343ed8b8e 0x260e3ce829d1057 0x3d9257ac68507a9 0x54405487c70646))) (q (q (w 0x1b0430f88670b42 0x15a428d8555025a 0x31543b5823f10a2 0x231c4678b0716b6) (w 0x37a2096c5bb1192 0x1c920a8cf090d12 0x162c74c873d1a56 0x1a6c434850b16f2)) (q (w 0x29b43cc86c7009a 0x1d8c57a89410442 0xae4319423f9bd2 0x2bd44a08a6d047e) (w 0x1454404423f8ec6 0x31c47168aa28647 0x17044c4889b1132 0x187c2bb86208c3f)))) (q (q (q (w 0x1cf44b3899f09da 0x1b1c19186fb0e0a 0x29b43cc8c6d16e6 0x8840238d631216) (w 0xf543b18af51282 0x8fe469823f1296 0x29b448088cd10d1 0x11c6b185c107aa)) (q (w 0x8fc188890b0442 0xc8e3b18af51282 0x18847bd83fd1d79 0x358c28a85c118da) (w 0xc444858221008e 0x1d8c57a8941047e 0x45841ea423f8646 0x32444a843238c42))) (q (q (w 0x323c5a286e91296 0x2d8447587610b0e 0xc443cc86df0646 0x1d8c57a8941047e) (w 0x18842b783d514da 0xff62c4852c8647 0x29b4188832310d2 0x8fc3b18af51282)) (q (w 0xf542c481508647 0x2bd44a0823f14da 0x88468641518ec6 0x1d8c57a894114da) (w 0x73457e423f82a2 0x29b43478cd51bd2 0x18842ae832311a6 0x250411f8431009e))))))) (q (q (q (q (q (q (w 0x544434876315ea 0x1a1c1ea415187aa 0x5600a876a847f 0x1d84191ceef0319) (w 0xf56285858b0e8e 0xf542bbc34d1295 0x54483382210d8e 0x2504536823f10d2)) (q (w 0x15da110c76315ea 0x250453682210f2e 0x544833876315ea 0x161c3b042218c42) (w 0x1aa46f6423f8f2e 0x15de2dd851b16a2 0x23744758c8f0d95 0xbac17b89b08c3f))) (q (q (w 0x1aa667c8a308c43 0x5a360c2ab1561 0x1b044d747258312 0x1f043fe83c30512) (w 0xd3c46e88e31066 0xd3e28d8e188513 0x29c42c186911385 0x160e2dd90ae8787)) (q (w 0x1b0617387391369 0x178c2d880350231 0x439c3fec4870dca 0x2f243c187ad072a) (w 0x210c3fe480990c2 0x10c450547fda1ce 0x16244da8d1b10d3 0x242e2a188d38aba)))) (q (q (q (w 0x43124a5c41f2339 0x27341788d6901be 0x1947c3821b136a 0x1c2c19f49519d56) (w 0x252c75589510222 0x179c46985468e17 0x15bc68d48d3819a 0x9340fe494b8862)) (q (w 0x3bac16782f1039a 0x7144fb86c10e72 0x1942a3807d0e16 0x282c20f85890836) (w 0x20cc4da80df1296 0x284c0238b6111a6 0xd1c020811a8d83 0x20244748b070ed6))) (q (q (w 0x15042f28a1b2006 0x284c02386c10b6a 0xbc40e9893c8083 0x32fc775411b939a) (w 0x17fc16789f7049a 0x2fec08d8313038e 0x26d406f856b1a36 0x45c4508890b1e56)) (q (w 0x284c4198b610082 0x20248644041808e 0x104475411b808e 0x2406940418236) (w 0x32044e140d3818a 0xefc3bf411b942e 0x45c55942f195d2 0x16c427080168d83))))) (q (q (q (q (w 0x1b0636089190b5e 0x1afa385c0c70061 0x1e3400d48098e22 0x234e8ba8a568037) (w 0x4292485c56f114d 0x307c69e49518166 0x290452589f1133f 0x267c52549f79386)) (q (w 0x2cca4cfc9c31482 0x2b6c06e4a6d9842 0x1d447f14aa395d2 0x130626085489567) (w 0x2b6e258905110fd 0x1d7c64b84c31599 0x2bd62f7878d22de 0x96c8b78aab1571))) (q (q (w 0x63212dc5ef0f1a 0x1e5c2c5804d0ea2 0x1d4475a418d8a16 0xa2407b4aab8b16) (w 0x8b60a0822d2006 0x20c0578eb70239 0x58c1a18fa311aa 0x35a4116833d1112)) (q (w 0x94c124825505aa 0x1b1c37886f900be 0x8b62828046823b 0x1242144cd170e45) (w 0x138e35f86c309c6 0x13fa282c5ed1c1d 0x4e472e80170bb6 0x26c7f083430972)))) (q (q (q (w 0x162c6728e6706da 0x141628485048de3 0xc260be830901e9 0x22264ed8c5b1385) (w 0x1b0a4edcbf9145d 0xfac50b4ab998ba 0x2dac7814b139386 0x28d44728a4096a3)) (q (w 0x162c27a48e59386 0x320c3f78c5896b3 0x1e3c31a47ef9f3e 0x11c3f74b6b8622) (w 0x25423f7cb6b0ea2 0x23ac4cd903b0f5a 0x2fec43f8b6115ce 0x32942af8ab5154e))) (q (q (w 0x1d440238ceb154e 0x22223f7cb6b0fde 0x1d9a444c9c30aca 0x2c1c34186d71ed6) (w 0xaca4a8cb7511d2 0x22244a88a5711a6 0x33ac0a082ab0746 0x11c31a8ca50de2)) (q (w 0xc443f7879b0ea2 0x18d606f88a68567 0x192378c7511a8d 0x138a128c251028a) (w 0x176c55644e38042 0x222689987748fdf 0x17664448f350bb1 0x22262b9860f0b55)))))) (q (q (q (q (q (w 0xeb480c84872209 0x266e3a685a092a3 0x2ab62478b652179 0x2c0a5b5c8b1002d) (w 0x2f0c2584b71809e 0x1e546b94b738b3e 0x23dc3228d8a96f3 0x23de1528867126e)) (q (w 0x205408282371a51 0x14441d88f70fea 0x2c1c435806900ce 0xb0a47bc2a510ce) (w 0x219c47b80b90cb2 0x1704583886b104a 0x403a47bc2a506aa 0xd5415288f70a52))) (q (q (w 0x9e44d348f7904a 0x14942e0899311ee 0x2b3a47bcb071896 0x2c1c43582ef0cbe) (w 0x16644334937904a 0x2f0e1768976975b 0x268c5fccb070509 0xa742c483d097fb)) (q (w 0x45141e8cf09062a 0x2ff45e18acf035e 0x263c49b89a7104a 0x33a41e348f791ee) (w 0x24404783550732 0x270a048c8f7130e 0xf1e15f82ff150a 0x196436b896b1651)))) (q (q (q (w 0x31417f8acf0332 0x1f843e380a10a4a 0x43341e380290f96 0x37dc0488355104a) (w 0xe645aa812b054a 0x2a0c5d384af1076 0xa1c4e1412b960e 0xd540958a85146a)) (q (w 0x4ae58382a5104a 0x249a1e3c69f0441 0x23de58383550ec6 0xa1c47b8809008d) (w 0x20941aa82a50a4a 0x2dfc3438bbc850f 0x2cc17482be91ef 0x1c4c200854b124f))) (q (q (w 0x20941aa86bf0d86 0x81c09582210b6a 0x1b1c41d8399219a 0xa945838ba71506) (w 0xc742c488f6926f 0x23dc493854691ef 0x306c47886090f82 0xa9415a86bf1a4a)) (q (w 0x20941cc83b906aa 0x4334103812b0ea2 0x2f445d385b50d8e 0x2a0c1108937054a) (w 0x23de1cc883b160e 0x11c3208bad1459 0xa1c3a888f71462 0x2d54103812b0442))))) (q (q (q (q (w 0xe645d386c7219a 0x20ec58382a51506 0x190465288668257 0x394451e4287854a) (w 0x2c1c1aa82871462 0x41213cc2790ea2 0x23de6ef828780de 0xbb48668acf1c06)) (q (w 0x20643fb8c990746 0x2b842e887cf0f6a 0x104452589c31256 0x1dac25782851be2) (w 0x2094583835510d6 0x2dd2493c0911076 0x2ca617689379b1e 0x362486680ab11ed))) (q (q (w 0x20643fb82150746 0x6d432c87cf0f6a 0x24441d82a50056 0x1a7c2578cef15c2) (w 0x21ac1aa876b1be2 0x8a431548f7960e 0x3c4c2b984e911f2 0x3fac03080631112)) (q (w 0x16242118d4f1262 0xb0c059854b0a8e 0xa9418e803511ee 0x1b1c4938279104a) (w 0x8841aa876b0b6a 0x34a114cb0710d6 0xa945f282c305da 0x149441d882506aa)))) (q (q (q (w 0x6ec1e889d291ef 0x20643f188f7035e 0x246c50787cf0f6a 0x4ac0488df10452) (w 0x33bc570892704f2 0x1a7c1aa876b095e 0x8a6583886b0442 0x6bc0dd83d113a9)) (q (w 0xf442078be487a3 0xd5449382291422 0x8a613c812b104a 0xf4615a86211bd5) (w 0x361c2e286df0ed9 0xbe486682330332 0x275c4e98c990746 0x24441d8b071286))) (q (q (w 0xa941e88acf15ba 0x372c49a882506aa 0x3c241e882bf0166 0x161c4128355054a) (w 0x103e11482790ea2 0x146c0598dcb141d 0x161c15a8109057e 0xd54152864110ce)) (q (w 0x4ac2078a13104a 0x103e11482790ea2 0x4ac5838285142d 0xb9c3b0412b881e) (w 0x4ac3cd82790b0e 0x81c55c412b8452 0x1db486686c70442 0x151c2a485b50746)))))))) (q (q (q (q (q (q (w 0x2cc6e5883b160e 0xd54152812b057e 0x8a413c8587104a 0x148c0cc8d288257) (w 0x24bc53e42298b32 0x1894220428592de 0x2c1c1e3886a881f 0x11066ef90cc878f)) (q (w 0x20ec15282291d3d 0x2c1c1aa876b10d6 0x2d5414382368453 0x219c0828157219a) (w 0x20ec15285290172 0x1f0c1aa876b10d6 0x34c10a85c1160e 0x1f3c3fb87e31032))) (q (q (w 0xa946f88e070f6a 0x12bc01480911076 0xd543b5813310d6 0x20941aa82c3160e) (w 0x2c1c43582210d3e 0x391c87d4237854a 0x8dc18380b512de 0x2f94095809110ce)) (q (w 0x4cc43584af0052 0xd541618b070ed6 0x1ed211bc825054a 0x12bc04887e31be2) (w 0x2c1c1aa876b10d6 0xa1c17680c4850f 0x2f9411b8529014a 0x2c1c3b581330052)))) (q (q (q (w 0x209415283550586 0x1cf438982208267 0x1e74583886b0d8e 0x8a43e542378a06) (w 0x12bc01580910b8e 0x21ac11e83550ed6 0x852114c133160e 0x8a42cc8005078e)) (q (w 0x209415f85290bae 0x1f3c40c86131076 0x12bc32c8867047a 0x2c1c1aa876b10d6) (w 0xa9404881330056 0xd543b582ef01ae 0x412143c825160e 0x1fdc3d788670a42))) (q (q (w 0xac3da87cb0cb2 0x7fc5fb814d0dbe 0x1b1c7598983009e 0xa744b7879d035e) (w 0xfbc78d43c793ba 0x14a64b7802b0f5e 0x295465181df15bd 0x23ac3c4826f0df6)) (q (w 0x36c00b8ddf1066 0x2054082814d00de 0x126c2e285290fea 0x2cc4ee829d035e) (w 0x8cc1e3876d0b6a 0x32641d190cd0332 0xafc05f8a371076 0x20944e280bb1c06))))) (q (q (q (q (w 0x4ac0998237050e 0x2c1c1aa82a50122 0x16643228866835f 0x6bc3e585d70f5e) (w 0x66411983c70eda 0x2c1c64c83a3219a 0x4cc01580911076 0x2ec4b782370c26)) (q (w 0xa9415f80bf1c06 0x4ac4e2882506aa 0xa1c4e282ed050e 0x6be09981bb0256) (w 0x20ec64c80a71651 0x8f404887b50fee 0x21ac1aa876b095e 0x33bc099802b160e))) (q (q (w 0x27146968a4d0b2a 0x4ac0d783550ed6 0x2b8c7354233960e 0x6d410a88c7020a) (w 0x175c3fb88191bc6 0xc1c05d87b50f9e 0x24441d8825054a 0x12bc099823d0056)) (q (w 0x2c1c43583550ed6 0x219c06980a50177 0x1f3c32c87e31032 0xbbc15f80d70f6a) (w 0x20ec41282a50a4a 0x4cc11e802b0122 0x8cc1aa876b095e 0x21ac110869f0b2a)))) (q (q (q (w 0x380c05d40a5960e 0x20941aa89b9060e 0x172c55d89bc81a7 0x1a7c052866301a6) (w 0x21ac0998ae70442 0x2c1c1aa81af0ed6 0x2ea052c5950466 0xc1c05dce030822)) (q (w 0x320c29288251376 0x2c1c1aa87630ed6 0x2b844af822881a7 0x6bc11980a501a6) (w 0x2ea052cb0706aa 0x270c11483071cd2 0xa940528a5f12d6 0x4ac4128b0706aa))) (q (q (w 0x55c22040a597f2 0x854055810500de 0x1fdc41d82a50822 0xac3e788190f6a) (w 0xd543b584af0122 0x4cc583886b047a 0x2d540cc85990157 0x1dac099883b219a)) (q (w 0xcca05dcb0706aa 0x253c11480ab0012 0x219c05d83a70732 0xa943da86590fee) (w 0x8f401580911076 0xd543b584af0266 0x24658380a510d6 0x20940488a6b01ad)))))) (q (q (q (q (q (w 0xd5409580a50ed6 0x16147464091960e 0x2ae4c18c93014b 0x45ba05dc5d91821) (w 0x34e78c8065083e 0x1b0206bc80b17b1 0x3c6459541058222 0x1614596413380ca)) (q (w 0x8561878b56835f 0x26b4114c21f0685 0x8de1238c868467 0x12cc0c98af31959) (w 0x1cfc39e895504da 0x1c4437186bf0d7a 0x9be3a88dd4847b 0x425207ac0df01e9))) (q (q (w 0x106c2a142878706 0x9bc3448bcc860f 0x14c035805100aa 0x2f32137c06700d2) (w 0xbec4bb43338d06 0x25da1d3c75706ab 0xd54046808f01ea 0x3d60878064811b)) (q (w 0x2343f688cf074d 0x2342b88976811b 0x26a46798776811b 0x1bec700435586e6) (w 0x2bac3768af2874f 0x140c00b43c79306 0x18fc2ae8d008883 0x1e02257c6fb0e5e)))) (q (q (q (w 0x2c1c5718769175e 0x1102259c8c9118e 0x1e741f487450312 0x2343a889a68883) (w 0x14402a83330a53 0x19c034805300d6 0x196634189a28c4b 0x1ac02880550665)) (q (w 0x268c033806900a6 0x2344d385290022 0x31e459a8a788667 0xccc4d5835f05d2) (w 0x202c3b980149017 0xd7c04782e9073a 0x564bf83331356 0x261a20ac5670829))) (q (q (w 0x229c4bf839d09ea 0x2344d380df1c9e 0x522b2c9770aca 0x3c2411f89870626) (w 0x263c31289a3002b 0x269c137897b0aca 0x544bd4565811a 0x196404689a704de)) (q (w 0x15942e0898f002b 0x14402a8529179a 0x19c034805300d6 0x23322b2c3331356) (w 0x263c4c586258b82 0x269c2b285870b16 0x1542948bcd011a 0x1a4029806b00a2))))) (q (q (q (q (w 0xcce19989ab00ce 0x146c1998271132d 0x23e4bb808f0126 0x268c232834d130d) (w 0x2b8c3bf86fb0dfe 0x265c2b58807112e 0x1545e6826f12f6 0x1a4029806b00a2)) (q (w 0x264c023897700ce 0x2344d38529011e 0x24c2c380148127 0x2f340478993008e) (w 0x1ac04689a70a52 0x14402a806700d2 0x174c6a1401580a6 0x20cc095887880a3))) (q (q (w 0x50454388eb11d2 0x29040088a4280a7 0x1b8c759823c80ab 0x2772033c7110f26) (w 0x19c52a86891d22 0x2bcc37180110a0e 0x1ae008907680d3 0x19c03580690eed)) (q (w 0x58a033c6e30f26 0x121403240698106 0x89c10f81130216 0x1ba416d8dc880d7) (w 0x384571873b0f06 0x23600a8b5b1bc2 0x25aa047c2ad10dd 0x15ac49f40938d06)))) (q (q (w 0xe401e85590217 0x502138c95f04df 0x335477589470ffa 0xe5401d8039007a) (w 0x25ac49f87830ad6 0x23ac59789671892 0x221c5b088ab0c06 0xf44af82711106)) (w 0x9c633380470076 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(7,17613853160288775911932482322849480708),(8,16980582641),(9,11363464596172608692259),(10,17),(11,13825851550),(12,4464553466985208807474),(13,1139547610694820027),(14,981874339568910491),(15,981891933634003099),(17,633897541660012379354728628384),(18,123157383282747),(19,228704928882713),(23,25635856415),(24,873787398487720084),(25,229254751756307),(26,1062978719441445059),(31,42041886280968200419352229408992043111),(32,9187514497031061545024),(33,9335119981415266427049),(34,8892344070555641102472),(35,136904634491092),(37,1053968770064572488),(38,1376393),(39,1638537),(40,12544348968460132958285),(41,9298280511723491147829),(42,1139530560546144346),(43,15089778950057228369924),(44,7708172375834577044038550976946258),(45,60479247155222),(46,170428664791065),(50,13691617436),(51,1139543212648046712),(52,864794495098896543),(53,8670884048183659585691),(56,13503521126143666995231),(58,14942214005766452543494),(59,119860190044250),(60,1396146674367512598),(61,126458468565082),(62,959373385405841557),(63,8744797139563191902377),(64,959378883769442473),(66,13893107903),(68,139104932552885),(69,1927594522087743541),(70,124826055370127350316449796),(71,1787965339372404740),(72,229256563482677),(73,16106971143),(74,6491123774564741343056225133461536),(75,1540287703919747097),(76,1071986469458370723),(77,11476992165),(78,13020446739),(79,767560607089197337690463404036),(81,567611759077766511590030671506994486099972),(82,72846082657523606574604448),(83,1270064574820999191),(85,596755108872124920433382596768),(86,98966516719765),(87,106663500800149),(88,17780270328602092265278209970992627716),(91,563003284097818649),(93,9445872513349985198293),(94,309521583074398219282258567193),(97,869297544567824553),(98,10182981046451145187346),(99,873797844385112213),(100,959373384130732181),(101,139104932815041),(103,98966986522773),(104,841868748213809674409908944978),(105,9187491975734993715356),(106,1080994218401947820),(107,1765465482842144807),(108,37781330218940710731005972),(109,1396146674166128665),(110,1540279456575512601),(114,1597591),(115,123156108132508),(116,13909408048057386967104),(117,927847638929727662),(119,1121528264315855017),(120,29319587333385205233876996),(122,7527145383217088184475),(123,1711436585125814331),(130,990912327162749085),(131,227055057387599),(132,12886376505),(133,6510288903),(135,873801142919995547),(137,873801142920011931),(138,986394981894971547),(140,986394983572717723),(141,131954281152565),(142,41875732781499015460621297790223712312),(143,1153060608600187068),(144,1085496718316355740),(145,1139547609687924923),(146,1139531116745236628),(149,1878137942200246325),(150,7646777942160528969853535636783108),(151,562996687028002841),(153,8302007727800288903324),(155,1058448727709327517),(156,14228349077),(160,16711630906),(161,130857386434599),(163,76472712510875412037148821),(164,1080990368634568788),(165,554663635604339182957342441620),(167,4058770143806306730046),(168,128655813484653),(169,188022394626055),(172,1540279456575774751),(173,15975159608603635302422),(174,12886220955),(176,22951927833),(177,864794495098929322),(180,122608902586519),(185,479136349937743357612642084782522482343940),(187,11437526296993122795542),(188,1585320400852852761),(191,520009944654630047590614130705213054713862),(192,131952670105653),(193,62129588224062),(198,9187564039926101573800),(199,123158188531868),(200,76170591641860055002742846),(201,864788446912544936),(207,4259959582888426708938070892608517469443768324),(209,846779545894019226),(210,128451984121095870547787811),(213,15436439719),(215,123709353992393),(216,188022394527811),(217,188186834760201105790816354310),(219,12080586809),(220,139103993340097),(223,1541591888941272553707278082113540),(224,779215655409049736),(228,94569275629730),(229,126455112409112),(232,123156577591392),(235,7181344827),(236,10847144907794660253730),(237,188030717001792),(240,8523323606392395554974),(241,95668787273890),(242,126455515512999),(243,126455515504802),(245,1769969080590188548),(249,126458467852378),(252,75264118786708851712925889),(253,61662338058802992224895112),(256,131956026056794),(260,1085498367852109997),(266,869297544567791780),(272,15704498285),(273,1058459173606678686),(276,1058449279075852442),(278,9445872513349649653976),(280,12544686740631208894517),(281,623994324093823693559541751962),(283,1139534415615467691),(284,792374714829109685930913316909),(286,9445872508951938785448),(287,1121528813467639992),(288,130870204740245898366631972),(296,112162870960277),(299,8892389092256921264297),(301,76473745650166571187478708),(302,1396146674166276143),(303,1715919840298188825),(306,12080865429),(308,37782326334113491792052244),(311,22952026119),(312,1121519467215249415),(313,1157557611157397679),(314,9335119983615631859861),(315,131407411994782),(316,15385706070337602936885),(317,8633932013241286017178),(320,77378779596215884843425952),(322,5030334710891531416292169246457872),(323,1139547607875887268),(324,8855513642149189288099),(325,11216124826914795126824),(326,138551351017535),(328,8523265057948710543496),(331,75264118728153808944021557),(335,206716306653209),(336,1121520016770474168),(345,75264487663039681584865448),(348,1121520015763841193),(349,2210970832122262282171002390708228),(357,1117024657037189227),(358,56630553681982),(363,7121289988698977624212),(376,14353287323231920979974),(380,1878057675569782834),(382,15532428756830967447572),(384,12544200351321898524740),(387,990910679573143747),(388,693275741697858322191322628104),(389,139104932937947),(395,136901278089267),(399,3407982),(400,948299853193923863182257569851),(401,5192866378962946187078919827955889),(403,58830784970802),(404,1080980471687356528),(411,1153060608600088757),(412,871612549930657686858421125197),(413,414379549934534676),(416,7527140881267734954138),(421,118779765975004035110010884),(422,6510092313),(423,3615971700101781798937),(426,1153060605781328059),(429,68726859464764),(436,1541621604640814286542195166150660),(439,130306356609221),(448,995401632870473885),(451,77379517592082922199253168),(455,76171108344352201986490524),(456,69521204558143005753114818),(457,1396151622773940246),(461,573052621490361190199308478824574743609348),(466,210014304690223),(467,28187680830),(472,12886466746),(473,170428262187030),(477,563016480385048641),(478,210014305083454),(479,14352066847730554765318),(480,3383327),(481,131956428709977),(483,77380587593328782959190185),(487,1715924788100513817),(488,11274756149),(489,105565196378164),(490,633900564638779330913478713536),(491,9334921801040624099485),(492,1085494517078212766),(493,1153058408301600937),(494,954869236425367636),(495,9445602264933326889115),(497,9335137974922652352688),(501,170428664864793),(502,1711436583984865309),(504,188022394495043),(506,441401147497340953),(508,4612122915975459225620),(510,9187564033329031815352),(512,119860593516741),(513,131956832010312),(515,1139541013624758421),(516,6957322110695485440338814535639122),(519,8302039252998217646279),(520,208915598762044),(522,4612149942521428516896),(523,11953868503918762827842),(524,4362510358),(528,121509458256021),(529,112163609419970),(530,116561924366530),(531,1058472919582498986),(534,683372221236001323004608028690),(535,1540279456575905865),(539,12027736546106405347394),(540,1067474072463122637),(543,131949516423225),(544,596759038323724495300876173486),(545,126457260597442),(546,126457663258823),(547,126457663250626),(551,188030716952634),(553,9445818464107209810121),(556,16107118649),(558,9187559541276222906492),(559,206724293140568),(562,616566986126437288467179774121),(566,31057991499217333532818073915550196949525066727428),(568,8855473088856385749045),(571,881511234947517659560595226660),(573,508965588275208214),(575,138553901777020),(585,128656686538949),(587,9298240003516906504300),(590,12396716465226540212296),(591,1486237360290619461),(594,1585320401054572613),(595,93699573304411104028901398),(599,5192893617875825673918902399082552),(600,188022394626118),(601,933484167994867997496744722540),(602,932356736383549611),(603,1121524965176991913),(604,869298094726267039),(607,136353670561881),(608,8154433775210545561748),(613,762600988545306953025147281458),(615,2341916595533227747800914502388030386405109006376332476420),(616,30830375736082308503060484),(619,15827801855187573358662),(620,123159329726664),(622,9445809449759787311264),(623,1062978718233215141),(625,8707921668563799457955),(631,520009945222549897103065141322885757976580),(633,77380144799411771899814089),(634,1121520016770474165),(636,12396716465226540220488),(637,8523328119890110873736),(639,77379554481081765521383625),(642,633898146196754209956685152412),(646,1008921229322191048),(647,1053968771675185248),(648,8634062633576015929516),(652,8892393620048757399710),(657,14647124667723489001476),(661,16644964520),(662,1121528812863496376),(663,72846562344921619435626665),(668,136355146301539),(669,1391662868097048601),(678,170980971003954),(681,37781330218940710731005988),(697,120960977551519),(699,37783027526589115368431666),(700,1008922878186299481),(701,53882177364027),(703,210019607330926),(705,14020088499305101828141),(710,37782326334113491792052260),(726,35536192986716818482284271403942761141947445854212),(747,1947341606001797778061369811271684),(748,1153060608600088763),(761,35738289086502),(765,129758144356522),(767,1121499123700572329),(768,9445602263833278414911),(769,3547447),(770,4612172461069388365877),(773,15034212570),(774,210013902397502),(782,81922005409845),(783,8518921552095162457542605750190084),(784,12080062505),(785,1157548814259364036),(786,563006584377745481),(789,1071985917353828522),(790,231453774987317),(791,8117553799512148492474),(793,75264524615074074403963049),(794,50033685151769),(796,633900262407274883261901996192),(804,76171182144862936817533125),(807,229255355588658),(808,229255355711523),(811,126035128795223068785655858),(813,1139543212648308949),(816,563010433809391707),(820,13423149177),(824,210013633929287),(826,93695551495308345140985878),(838,9445872503451561664681),(846,72544035688063539007094804),(850,1459212463790161989),(852,1035944475950456916),(859,1013428677709832349),(864,990912327162749082),(866,72844901903755708244213923),(869,63140865375838991487669998701407944708),(876,12027736557651680100423),(877,1711436585461522509),(878,15436415089),(884,3129391),(888,16712073384),(889,170428463489049),(890,563016479579676728),(894,16644636761),(901,7158151941202839290006),(908,132507192058014),(911,112161730027669),(912,210563054059573),(914,1013423178809458849),(916,170428664815654),(924,170428262187033),(925,227057272004687),(929,9445818463005819003055),(935,237501088940082),(943,1153060607929000124),(951,131949516423257),(962,986394433884217503),(965,5111761500859396944700634902732820),(979,4612068861783069597721),(980,217894373720547091092858896392),(981,53881573220405),(982,210022493020323),(983,14647012050793696116740),(984,14794586003383372529668),(985,14942159955973048942596),(986,14794631044877875544068),(987,15089787958356128956422),(988,229256563884124),(989,4612231004565740724277),(990,3481957),(991,8892402623947866644649),(992,3547457),(993,1711436583582212125),(994,50033483825177),(995,14315015698961427202052),(996,8458710618721412138716166493437958),(997,14610163604140780027908),(998,767553957074780195950487011332),(999,14942204997467551956996),(1000,130869835760325128897200163),(1001,14351918195407746891782),(1002,3416427),(1003,14610172612439680614406),(1004,127243058445614023782727747),(1005,233103042428978),(1006,72844901930781155104465056),(1008,3252501),(1010,7527113854721228750996),(1012,123158724927584),(1013,3449113),(1014,3514649),(1015,1013430326977323167),(1016,3186971),(1017,3219739),(1020,3350811),(1021,227055728476210),(1023,3800398608442230980633),(1024,15237857384424547246162),(1025,231453774987314),(1026,235302065684530),(1028,1085497268340842666),(1030,3252519),(1031,14905428604010761609250),(1032,3186987),(1033,3219755),(1035,8080633282069242790060),(1037,3514711),(1039,96717644530288698296041501),(1042,3416373),(1043,3449141),(1045,9445818463006959935664),(1046,3547445),(1047,1697923584133341206),(1049,3449143),(1050,9298140914428693938238),(1051,210022157516902),(1052,14647093112288856678418),(1053,3416379),(1055,3547451),(1057,8892389109849510027427),(1059,3925079534172122850557020725945948635593228292),(1060,8634058069495463510081),(1061,14130498728526183071776),(1062,3383643),(1063,3514715),(1064,3416411),(1066,3252549),(1068,3187015),(1069,3252551),(1071,3219787),(1072,210022426263744),(1073,1558296054712672282),(1075,229254751731762),(1076,900825485503160384),(1077,1711436585125765173),(1078,4371425195095786379622477731792614476696649734),(1082,1711436585058967643),(1083,1071983718196175017),(1085,12986944725439595683869),(1086,1860035030119137302),(1088,210562382970902),(1090,1080983771564343358),(1092,1008927277508575434),(1093,419241834482153723785581903619685368332292),(1095,1711436585058869325),(1096,9298194960924904570973),(1097,918833841128644764),(1098,1711436585058607149),(1102,1693419986855043128),(1103,1139539913106489500),(1104,1711436583582310429),(1105,3416421),(1106,3449189),(1107,50033685151766),(1108,3449191),(1109,3481959),(1110,8523368656685273522371),(1111,3481963),(1112,1062978720179380399),(1115,1711436585461620827),(1116,190221686366234),(1117,68723839246356),(1118,8892159402078050238600),(1119,1071985916682657967),(1120,1540357529820397650),(1121,109964048670784),(1122,12080996517),(1125,14647174186978827886626),(1128,1720563080050130975),(1129,1135039062928752751),(1130,130857655943341),(1132,116556353404985),(1133,1058466322244468931),(1138,8855419056655973613621),(1139,1387144423317872681),(1142,9298140914429498990656),(1146,71032693923599713257980084),(1149,900818888433238057),(1150,8892402629995650212009),(1152,9187564039926101582008),(1154,1396207697866981398),(1156,1387139475112747028),(1157,409867702426083350),(1158,104466222637083),(1160,1085496718316322982),(1162,8043735271625733152808),(1164,103366643802266),(1166,4612172457770786373706),(1168,13422698520),(1170,945901050732883060657507491922),(1172,8781708647608557986005),(1174,8744747601617900372123),(1179,3959881750),(1180,9298113881829974696000),(1181,9298240007917838893258),(1182,1396161518982594598),(1184,1135043461243666541),(1186,1117015864970518580),(1188,16644833369),(1189,188023401160729),(1190,53332018774078),(1192,8707921669112817213615),(1194,1153054011731828909),(1196,95668787273893),(1198,118761551593629),(1200,15033376857),(1202,14630469655),(1204,136354475868249),(1206,115759259378043264503513092),(1208,15034212527),(1210,1080995317645312223),(1212,4612231013362437890104),(1214,959378882964062357),(1216,188022998605846),(1217,8892393616748611903657),(1218,48383209750550),(1220,12987070831177367224400),(1222,8892393620047616409758),(1224,68726725001276),(1226,3578961118364319522841),(1228,1387177409069359140),(1229,1558296054712393754),(1230,1531292599292960836),(1231,8855446081551399895093),(1232,1387141674337476628),(1234,170428262187046),(1236,1153060607593291963),(1255,1008927826593300680),(1261,8265096207105371373650),(1275,8855446081555963707454),(1278,8458074317238877317863678712791044),(1311,188024609267737),(1326,1053968770869878868),(1330,136354475966553),(1331,16644964582),(1332,136355549855864),(1334,27506309275408959602343944),(1335,116561655308372),(1336,131956428709984),(1337,1080969471806275641),(1338,8892402629445357707420),(1339,206721071915096),(1340,11363757335096391540756),(1341,14462598659850004201478),(1343,255040736181534674701181386756),(1344,986402131136774339),(1345,1711436585125814325),(1346,1711436585461358645),(1347,25636487227),(1348,869299194237984922),(1349,139104127639708),(1350,3383607),(1351,3088695),(1352,11363577186163292930067),(1353,3959881753),(1354,1062978719374139562),(1355,14351864145614343290884),(1356,14499483139698522718212),(1357,138554573168797),(1358,72846082666534654589804701),(1359,76171182144862937220243660),(1360,1396242341208473702),(1361,396361851547672601),(1362,8892402629995650195627),(1363,131956832206944),(1364,139104932831451),(1365,9187491972986550427784),(1366,72544257098546863836528835),(1367,210021754814560),(1368,1396149973103820825),(1369,136905305702511),(1370,16108011544),(1371,1008905279020638229),(1374,14094897792715420532767),(1375,15436677241),(1376,1630371791967707210),(1377,1085496718316355754),(1378,1630365194897940522),(1379,1071985917487964323),(1380,68725651284028),(1381,136901278629940),(1382,139101912670389),(1384,210014304739375),(1385,1153060608667033781),(1386,1531273906991308805),(1387,1080990366486618164),(1388,495430047629721638),(1389,414379549934534724),(1393,3383679),(1394,1724947384007925813),(1395,3416405),(1396,25636118559),(1398,1085497264380436561),(1399,3514709),(1400,210564597612600),(1401,139101912703165),(1402,1139547610023633077),(1403,544757999817130445397331189810),(1404,36573400640615597048528916),(1405,8892199939422498898056),(1406,9187564022331767832712),(1407,66526359494661),(1408,77380144655277889508679840),(1409,8892159405376853581960),(1410,6678514083336373452936),(1411,3416445),(1412,3121529),(1413,139104395894977),(1414,12544348973408136634373),(1415,990910679573176515),(1416,77380144848957965541441710),(1417,1396247838766006331),(1418,56630754959410),(1419,8486403094998750183593),(1420,3383358),(1421,25636511823),(1422,9335110967620284145837),(1423,3088446),(1424,66526359568440),(1425,2531390),(1426,122608432963758),(1427,3449209),(1428,32439149994006),(1429,990910679573176521),(1431,1612347497383510054),(1432,96717644530288698296016921),(1433,188022595977238),(1435,113262516822174),(1436,6863004042621630111892),(1437,4612172457220829257748),(1438,139104396091548),(1439,9445872508949925273776),(1440,616566986126455306164626792617),(1441,1724938037488025636),(1442,25636429903),(1443,1153060607593291957),(1444,1153060609002922204),(1445,1711436585126076501),(1446,1139540462862295221),(1447,12885368885),(1448,1724947384008138837),(1449,3615931167705336840230),(1451,869297544769216676),(1452,1121520015763841205),(1453,3383639),(1454,72846562340428466443952315),(1455,188421),(1456,3449175),(1457,56630755082319),(1458,1040442578087477443),(1459,3129409),(1460,3383361),(1461,8707921675710759395486),(1462,563010433809350718),(1463,11438116331770388357158),(1464,8892231464620695855273),(1465,471007622323584997821930382419593246425092),(1466,3129403),(1467,68726725247041),(1468,1139539913442238657),(1469,8818372426333370523784),(1470,186925097590789),(1472,1139516820946329748),(1473,1067474619869798548),(1474,77380440019376194557911200),(1475,77378779596215884910428319),(1476,15436677288),(1477,16107765928),(1478,16107503737),(1479,1153060607593291933),(1480,1873528234868785174),(1481,102266125508775),(1482,9445818460257039810735),(1483,1058449279075770522),(1484,1067481769648562348),(1485,1117025214779031651),(1486,9335138000213634621628),(1487,1751945887061426180),(1488,57491281263333675548262985215131041796),(1489,109963646017594),(1490,72846082657525256110481568),(1491,1711436584052072501),(1492,1058468521871622306),(1493,208915598762076),(1496,3088449),(1497,563009333559517249),(1498,563010432735363132),(1499,9150125546397198073915),(1500,107214464581781),(1501,1693419986250801177),(1503,1035944475950907476),(1504,481933544143765554),(1506,93700237477263153050353714),(1507,199019188805706),(1508,25637159098),(1509,14094897792715420532815),(1511,12544781314024360525844),(1513,255037108223340089959562477572),(1514,63140865328787597370806052450516205572),(1515,8892371088304913244318),(1516,1324112719359836199),(1517,1117009269243183173),(1518,16644964552),(1519,3129583),(1520,32154284995055163370870887951536506863419136196612),(1521,66527836250168),(1523,139104059367485),(1524,3129535),(1525,25636511851),(1526,119858042560602),(1527,1531274456747122756),(1528,16644374641),(1529,465520901119143226426806247667430659768324),(1530,3440705),(1533,188022394601497),(1535,206716306915353),(1536,2547777),(1537,3088727),(1540,1085482422651699358),(1541,66527030845493),(1542,1725007315579060283),(1543,1400688210837250107),(1545,1544765462070738966),(1546,1585329197751697481),(1547,1693419986049572889),(1548,138553901514876),(1549,132507192090782),(1553,1053937981793280162),(1554,93090424309049696622772249),(1556,66527634825269),(1557,441401147497431090),(1559,106389051208817215619457085),(1560,9445818464107142848717),(1561,1558330689396105298),(1563,116559507824724),(1564,1085496718316380336),(1565,4612122918174683791392),(1566,3121262),(1567,68726859595868),(1569,960756323050513455011801989124),(1570,1067474072261730452),(1571,72544257098552912425738442),(1572,25636511847),(1575,104466155257917),(1577,68727060914268),(1578,3514721),(1581,396361851145101337),(1583,1139516821349032106),(1584,76169411041232688092758165),(1585,15385354707098933878834),(1586,68726725247035),(1587,131955623403609),(1588,136347495440441),(1589,563000535318700054),(1590,15705358435),(1592,3449173),(1593,60153611234756722313895573175625154594),(1594,131956832010352),(1595,130857387474983),(1598,2547774),(1599,12986944727638283395097),(1600,4362510361),(1601,1135030266031145053),(1602,71636714043979869497786549),(1603,139103322218668),(1604,139103053717676),(1605,96717644530287598717304857),(1607,3129375),(1608,1891580569482625053),(1609,15906611389),(1610,126458870956128),(1613,1071985916682657962),(1614,126458065264724),(1615,3440750),(1616,1153054010724966576),(1617,8892402623947866644656),(1618,14631469139),(1619,3121211),(1620,131955623256148),(1621,16644735065),(1622,1139543212648046780),(1623,15033704603),(1625,77378373740823016604172351),(1626,1058450378654703779),(1627,25636462695),(1629,4612231013361833705528),(1630,918840439607877786),(1632,14227767319),(1633,1711436585126076507),(1636,12618613369198170800150),(1637,1153060608667033787),(1638,1540401502769127449),(1639,66526158192662),(1640,1062978717293699247),(1641,3121495),(1643,123160269275287),(1644,1153054011731583152),(1646,131952670466088),(1647,9335137998564702724284),(1648,544758907139044815972043546804),(1649,188022595977286),(1650,1121502422638174372),(1651,1396161517975814166),(1653,131956832108628),(1655,1711436584387518493),(1656,8744810636617775857818),(1657,1067474620675244219),(1658,132507057873052),(1659,122608164495519),(1661,188024609194009),(1662,16107864148),(1663,209465085984824),(1664,66527836176440),(1665,1720507014487736416),(1667,25636487215),(1668,1121522765885300893),(1669,1826967),(1671,131956831748198),(1672,1085498367852232860),(1673,8892402629444485013660),(1674,1878054926186668085),(1676,11275280441),(1677,188022394503193),(1678,959372835851509917),(1679,206716306890808),(1680,1139531116745236676),(1681,1071985916682657955),(1682,25636118587),(1683,138555109474428),(1688,98967321780281),(1689,119858042708058),(1690,11363577187812761837597),(1691,102265856663610),(1692,1531270607113986073),(1693,229255087276082),(1694,188022998655001),(1695,98967321780276),(1696,126458065084500),(1698,1039985092499605355591759298612),(1700,3407931),(1701,1153060608600146113),(1702,131956831846452),(1703,13624737989),(1704,1117021365884354671),(1706,4683302147832440875226235008871917653831237636),(1707,8043217315884794814517),(1708,1071986469458256035),(1709,990910679573160136),(1710,229255355785266),(1711,11437990237581649641494),(1712,119859653066815),(1714,12886425663),(1715,470965917450381615364382445435432260993030),(1716,105565734125631),(1717,15436415097),(1718,128655746162751),(1719,14020606465495427686492),(1722,13624737991),(1724,12986944727089064550473),(1726,495452589363019829),(1728,3407934),(1729,123159530176595),(1730,68726725025852),(1731,15121510078609214046209153087049875460),(1732,6577340475),(1736,14351949740946371952644),(1737,1121520016971964564),(1738,138553499058300),(1739,131956025909338),(1740,131956832157786),(1741,131956831895610),(1742,1080990369439408224),(1743,188023401259081),(1744,210014305083451),(1745,128657827389637),(1747,9445737374571684036767),(1748,1396239042673590368),(1749,231453775011890),(1750,128654940856372),(1751,479133691380329832616210265950332205072388),(1752,1896063827138101270),(1754,1080990367291924544),(1756,25636511791),(1757,1139543212715417813),(1758,1139534415280119956),(1759,1540292101362303055),(1760,12544200349672429494291),(1761,463919145634283573),(1762,9445872513349985247413),(1763,12544348970109601751060),(1766,16643334151),(1767,188022394150931),(1768,8818516559115780169864),(1769,1784990710425858906342686292344840),(1771,1261056277933662213),(1772,9445818463005819019437),(1773,8634062631925674623125),(1774,563003285842649141),(1778,9335115474518916210869),(1779,29621708098817222693388308),(1782,4612172461069388365874),(1783,126457260441652),(1784,208915598319661),(1785,520014602124711450491054388202787102048260),(1786,138549740404857),(1789,1558295504352813082),(1790,12765583798204147130397),(1794,1396146674166259734),(1795,229253677752355),(1796,231452701007907),(1798,9187491977383724146837),(1799,77379554481080115716948124),(1800,11363640238757300838436),(1801,1342104577746755623),(1802,104466155413658),(1803,127006881923183),(1804,3615931167705135464473),(1806,995398884292640925),(1807,170980635459634),(1808,188022998482969),(1809,9187564039926101622920),(1810,126457663250629),(1812,855786745685713044),(1818,138554371817629),(1819,1053963273782206618),(1820,436899747094503449),(1822,1724175665335251888982071854546948),(1826,130305551278274),(1827,1751954682080706564),(1829,115465181766875633651769426),(1830,12655308676420722188370),(1831,414381199201837081),(1832,1711436583985127484),(1837,12544200349672429731907),(1839,1720545485716340783),(1840,37783396461460141648576565),(1841,71938207566063035659657382),(1842,71939609532131683140452521),(1844,4464494904794943995929),(1846,869299194237984938),(1848,11363640236558076231700),(1849,242662847204281874212022796308),(1850,544989436686303282),(1852,188022394601503),(1853,12483723315),(1854,3246996286230944432153),(1857,3088443),(1858,66526359543864),(1859,846844687145115951786761797654),(1860,4464508427689594912790),(1863,1139513522209980564),(1864,9335137998563561709737),(1867,139104395993275),(1869,1724929240925380634),(1875,7748727318113728172134490251526210),(1876,1067465274222354596),(1877,112162871140533),(1878,918837140670292132),(1881,9445818464107209695401),(1883,71637525768281353465749659),(1885,53882177175602),(1889,14462751801482010001480),(1891,68623667174746010257258095112324513798),(1893,68725651284027),(1894,68726725025851),(1895,126455918166068),(1898,1004412131129745566),(1899,68726859587676),(1901,495449840583950386),(1902,495449840583925810),(1903,8523224523902394065032),(1905,9445602263834016809135),(1906,864788446912536744),(1907,131953475772468),(1908,3121217),(1909,170428262039574),(1910,27918188603),(1915,126455917781044),(1916,136355549446196),(1917,8892402629996791210153),(1921,1711436585126027349),(1923,9335034398176925941915),(1924,1121528812863496361),(1925,9187451432341821792308),(1928,8707921659766498492578),(1929,986405430141468826),(1930,1540287703919771721),(1932,123709890928812),(1933,8302025742198999892116),(1934,1139541563380416668),(1935,66524614688793),(1936,1035951070872600615),(1937,131954281152575),(1939,463924093436633150),(1941,121510733455532),(1942,1085494517682479270),(1943,2210970833029067331860461986643972),(1944,139104395993269),(1945,9150449855054633828516),(1948,139101912670395),(1949,112163139592379),(1950,945890769034245209017639723090),(1952,1153060609002799285),(1953,846777897163497635),(1954,1139547610694721729),(1956,12885893177),(1957,3440702),(1958,8670969634721742938284),(1959,112163139592373),(1960,1693419986049474585),(1961,115465402717924725004705853),(1963,1067459227311104173),(1965,8892393622246639657129),(1966,1878069771338784859),(1971,923348437818695816),(1976,8892402629446632571036),(1979,986391134141128853),(1980,138554572243065),(1982,15034122329),(1983,138555110064252),(1984,1080990367828803655),(1986,1121499673456353444),(1987,1121499673456353443),(1990,131955623329875),(1993,8855473106452666024104),(1995,129758144225455),(1998,382851052665741337),(1999,138554573144173),(2001,860290344910356643),(2003,1711499815500619836),(2006,131953878573114),(2008,128655343509562),(2009,11584848046354197815322),(2011,153937533927429),(2013,918840439003709588),(2014,116561655308377),(2017,918837140468826260),(2019,1135030259722166361),(2020,13893099706),(2021,918840439003750548),(2022,864790092890742843),(2023,12482723863),(2024,121508182917277),(2025,138552693194835),(2029,1396254435030564926),(2030,1062978718233223341),(2032,1121502422705283220),(2035,1053947878404079679),(2036,1135012671696896063),(2038,138550948364351),(2040,122608030015637),(2042,1062978718233108643),(2045,72846082657525255842046111),(2049,131956831944768),(2050,846777897163530409),(2051,138553901154425),(2052,779216205366214819),(2057,210022157467750),(2058,210022828556400),(2062,9150449851205470666900),(2065,441401147497431099),(2066,1387207645035118597),(2072,1058469622255935695),(2073,72544367756496058011312330),(2075,71334150498142738969821340),(2076,1720507011533987898),(2077,210022828916922),(2081,210022828949690),(2082,900825491073204287),(2084,864793395117137981),(2085,14020390289414376366172),(2093,113811936993429),(2098,9298212978621948969053),(2101,126456722931775),(2103,842268249215500451),(2104,210022828949734),(2105,210022425952362),(2106,105564391546937),(2109,136352327729215),(2110,210022828949696),(2115,138554169589859),(2116,210022425952359),(2117,13422501973),(2127,9150449850652828827709),(2128,14020579464784290562140),(2132,68626060489171489230713972227800547356),(2134,9150593987837043474628),(2140,986405429537317021),(2143,918838790139060378),(2145,8265096218102433816648),(2148,210022828916928),(2149,8744815148463807750298),(2156,9445872506202152771771),(2157,8670956115124821655739),(2158,208915598417965),(2161,1139540462862434485),(2162,72846488485888830205403332),(2163,8670956115124821647541),(2172,72846082535912671397879968),(2174,208915598368813),(2176,208915598680141),(2177,72846082585455016682102953),(2178,8670956115125022998715),(2181,116559172567189),(2185,1860040527677186101),(2188,72846082535912671397879965),(2189,10182981076687983411221),(2192,1058448727910678691),(2194,15496328000625061617717),(2212,1085496717511090332),(2213,1071985918628978861),(2215,126455917600820),(2216,126456722907200),(2217,1080980466922553433),(2219,1135017068535447655),(2222,116560715481151),(2226,188572821504050),(2230,99517682000020),(2231,1121520017039073476),(2232,1121520016971964612),(2235,126456656355490),(2238,170437120532505),(2240,123156577443936),(2242,77380587629365828529954997),(2244,29622077177831479294066738),(2254,109964048523328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2473926 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fc09f81f91c1d 0x364c2c3850b170a 0xb6e3cb80470bb6 0x3cc3a6887d0fcd) (w 0xb6c4a9856f0f52 0xdc01c803d127e 0xb9c6c980b30076 0x8b201bc047047e)) (q (w 0x3ce02385870f1a 0x199c13880370125 0x24e342896e806f 0xc8c3a24037806e) (w 0x142c1ed822d8ec2 0x1a244a989430b16 0x1bfc4b587970d0e 0x23ac3bf86670df6))) (q (q (w 0x146c01c855b16c2 0x9c601e803712b6 0x1b8436f8129001d 0x167c2d08cc30ed6) (w 0x25ac00889730b76 0x23cc138895f1892 0x1b400380050006 0x23ac43f8851160e)) (q (w 0x220c4558b2f16c2 0x256c28d80390ab6 0x24c01e803b006e 0xc3a889628007) (w 0x1e44c8616800b 0x144b7869712a5 0xf60028dcc806f 0x158c0a9406d9286)))) (q (q (q (w 0x25aa049c00512de 0x2d6c04941538d22 0x15f45ff8957118e 0x255c002896f127e) (w 0xe7460081768127 0x144b7803b0072 0x25bc08587568073 0x369c31e403b800a)) (q (w 0x1c640c480ab0217 0xa743ce850b0f7e 0xe44a7800312c6 0x54c01b80930b0a) (w 0x250c01d895f0007 0xde002896f007a 0x1b4002800312dd 0x231c5ad826e8007))) (q (q (w 0xe001895f006e 0x25bc00182fb127d 0x15d457c4003800a 0x1e0a002c5150b6e) (w 0x32440bf4037a2ba 0x3b8a01cc0030dd2 0xaac503403b86da 0x1b628d8c5a807b)) (q (w 0x24e78c897d1e35 0x11a055c6971455 0x10343e441538bb6 0xcec2588adb10fe) (w 0xc2e0877f0cd6 0x3e8c19e4177802a 0x84722417f82c6 0x151c2c48d4e84df))))) (q (q (q (q (w 0x162458b42718a96 0x3c2418a829d0e2a 0x2c74032432388ca 0xcee20f84c68667) (w 0x4161be8aa90209 0x2caa01fc589007d 0x16241c48acd1912 0x1bac496403f807e)) (q (w 0x34846a78c470b62 0xc2c2f280bb0eb2 0x2ee3a880470022 0x3054529894b1385) (w 0x23ac4778b6118aa 0x43245f4910487b7 0x178c1ed8b750282 0xf6e3a880470b6a))) (q (q (w 0x5c54f848d2065 0x1d4488283ad075e 0x152c54080ae8963 0x25d427284c3158e) (w 0x3c4c7a68c471112 0x11c2588063090e 0x1a4c7c044b18ea2 0x12c46cd83a3130a)) (q (w 0x2ad41a680df2006 0x2a9c201856707b6 0x2e2a1edc0bb0ea2 0x1b021edc3db01de) (w 0x13c5bd44ff84ca 0x2d0418a829d162e 0x346c4348a128a53 0x1a1c4df4565869a)))) (q (q (q (w 0x282c1a689b68cb3 0x159c2b286588cd7 0x21844758b610cd6 0x1d441ed8b890a52) (w 0x15963f48a468a53 0x9c2294c7510a52 0x4442d886c1028a 0x2d7410489291ee2)) (q (w 0x2a9232cc751008e 0x1b9c46a86bf09b2 0x6447e689908ee7 0x9439e83230d8e) (w 0x353c4ae90b90eb2 0x5041d180bb09b2 0x3dc43a880470cb2 0x1ea629483db0ee6))) (q (q (w 0x1af440b826f1751 0x3cac3d488890b56 0x1d4402386590ee6 0x37ba137c52907b6) (w 0x19485c8f7700a6 0x121c6a786bb04e2 0x1d440238f2b0ae6 0x9bc60d86fb0176)) (q (w 0x92029c3db0a52 0xa64125824d059e 0x9c63ac875d0e8e 0x6b40f2831316e1) (w 0x1d44023807d038a 0xc8c825819083cb 0x15242da81e5004a 0x23a458382710a86)))))) (q (q (q (q (q (w 0x11c0a083a3150e 0x1c5437d80bb0ea2 0x14c031850d0dce 0x353c24783db0e26) (w 0x646294826f0d76 0x16bc2da8bb508fd 0xd0c1ca816b068e 0x1aec0c88117068a)) (q (w 0x306c37d80bb0ea2 0x2ee1ed852904de 0x6463a3875b03f9 0xb5421088db00f9) (w 0x91c1218191004a 0x3fd40a084df0356 0x2ec4448fdd0d86 0x14c03186e70a1a))) (q (q (w 0x14a41378713088a 0x14e3a8804707b6 0x7142a1841b00f9 0x30fc16882cf0b6a) (w 0xd3480183111e9e 0x16242888063156a 0x1d4418580471f3e 0x64627f85468177)) (q (w 0x11c461f8f3b0b6a 0x18c05d8d4d1f26 0x3bc55985890a22 0x11c0298aa71f3e) (w 0x1d4422e87510616 0x3be188852c8177 0x1a244ef8f091b29 0x1d44023858914ae)))) (q (q (q (w 0x6ae02980bb0616 0x16d41a381912091 0x21820f2c7670ed2 0x794137c8d715c6) (w 0x14c0d582210b12 0x1d120f2c751008e 0xa0400b85011ba2 0x50479d878501ce)) (q (w 0x1e64784804d004a 0x17c03181e50536 0x1d4402385890a22 0x1d9a073c0530176) (w 0x5fa0f2c22104de 0x2bc755821b038a 0x151c71b841b1bb6 0x162428880630a86))) (q (q (w 0x7920bfc751008e 0x39c0d5817f0b6a 0x39c07780530ea2 0x11c02985890176) (w 0x26c64d40bb8ea2 0x1dfc1ca8ce50df6 0x39e3a887832076 0x94c0e28aad0231)) (q (w 0x26c79585410686 0xdb467284b11fc2 0x1624188852d0196 0x275a077c751008e) (w 0x20cc39c82f719ba 0x5043a880e711d6 0x14b455a80bb01de 0x11c02985890622))))) (q (q (q (q (w 0x178c59540e78ea2 0x3bc04080e681df 0x1d4402380530b12 0x20cc0958fda81cf) (w 0x40ec1d188eb11d2 0x39c78584b10282 0x14c05d83230b12 0x4ae0658751008e)) (q (w 0x5c41983a72295 0x436c1ca83ad0de6 0x2ca40a08f3b0f0a 0x4ac7958ab501be) (w 0x3bc05d83231e16 0x1d4402380530b12 0x2db460c412b81ce 0x452c7ee86fb0d8e))) (q (q (w 0x12341ca85b51e56 0x1e1486d83ad002e 0x4ac01281411e76 0x162407780e70196) (w 0x2ec3a8804700a6 0x940a08f3b0322 0x162407780e70256 0x32e3a8804700a6)) (q (w 0x1d4402381050665 0x41636e811a81cf 0x27ac4f1834d1361 0x33bc2d687c68237) (w 0x2c1c36f86e1013e 0x23fc4df88271066 0xd3447588e91322 0xd7c1ce82a316ce)))) (q (q (q (w 0x14943a880150006 0x4ac64089bc8257 0xb8404b8a7e8257 0x23ac4198b611006) (w 0x1bec60d877f029a 0x2ca458a81410cb2 0x26d432080df0ad6 0x4ac508890f1426)) (q (w 0xa8c05d8d950212 0x1d4402380cb0236 0xd3455a4097802a 0x1d4404b8aa72006) (w 0x2cc34e40978196 0x25c008812501ce 0x14c2c480ef0176 0x25e0658751008e))) (q (q (w 0x179487182750249 0x19e42a88d8881cf 0x10417989bf0c82 0x23ac41988a905ca) (w 0x7341558a8715b2 0x40240a08d650df6 0x33d410e88431ab2 0x106c066807d00ca)) (q (w 0x39c3d185430a8e 0x1d8406580bb01de 0x14c2c480970626 0xe4208dc751008e) (w 0xb4c3998a950a82 0x40140e3838f048e 0x3cac8a48cf50bfe 0x1d843d1811b1a12))))))) (q (q (q (q (q (q (w 0x25c07380cb0626 0x14c2c480bb01de 0x3252029c751008e 0x2ee3a88053069a) (w 0x26fc073c689135d 0x25c02080530176 0x3442020c7510196 0x353c35b85731836)) (q (w 0x161c0268e2311ea 0x45c40a990311c4a 0x23d2029c751008e 0x14c11f82db0626) (w 0x14e3a880470b0e 0x31841288289015d 0x33444a886bf090e 0x3cc01a8c471f2e))) (q (q (w 0x5c11280531b26 0x54c81880470fde 0x9fc49d40978ea2 0x95411990db1d6e) (w 0x3ddc04b84c300ca 0x5043f78017044a 0x364c0798d4d0302 0x54c818804722e2)) (q (w 0x2ee02080530ea2 0xb3c17383110239 0x130c032825504a6 0xa246ac40cb8ea2) (w 0x1f42438065038a 0x1adc0658035188e 0x45c46c980f30176 0x54c81880470b0e)))) (q (q (q (w 0x2ee02080530ea2 0x3e1c7568289071d 0x13d403e84870386 0x364c0798035188e) (w 0x1adc02981532062 0xc4c3a880470b0e 0x130c4498ea8806b 0x45c435b8313006a)) (q (w 0xd63a880470b0e 0xae413286c10f15 0x364c05981530c92 0x1b1c05d80351a9a) (w 0x45c426186f904aa 0x14c3a880f3008e 0x436c31740ef8082 0x3bc39186b504fe))) (q (q (w 0x3cc26186f904aa 0x40c4023858722e2 0x104029875102a6 0x44941a482fc81df) (w 0x50415c900305d2 0x3bc62380971a9e 0x2ec01a8d4d0546 0x2cc8b8815300a6)) (q (w 0x1d4402380411b26 0x1a1c0bf8a26806b 0x4146878d4d0d06 0x1d440208153096e) (w 0x6345c44053806a 0x383425b8053012f 0xd471b85871b26 0x11c020917102a6))))) (q (q (q (q (w 0x94c75440358ea2 0xc00a8ba08083 0x5400186ca808f 0x2ee00a87c680a7) (w 0x1f2a077c0151531 0x5402b40f3802a 0x41600a87ce80af 0x1d208dc0150f69)) (q (w 0x1eda03ac003002a 0x1f4a08ec003002a 0x1f5a092c0150006 0x29ea095c003002a) (w 0x2a5a0a9c003002a 0xc3d7417f8006 0x540018d548303 0x6ae00187b08323))) (q (q (w 0x37ca0f2c0030f65 0x5426742338006 0x542eb42518006 0x54001846c84df) (w 0x7ae00181ea84e3 0x2f4a13ac0031b21 0x540d94281802a 0xc29141b38006)) (q (w 0xc00a8d668513 0xc00a8ec685a7 0xb9600a8f2e85b7 0xefa17ec01512d9) (w 0x391a185c003002a 0x546c343338006 0xc5f043458006 0xc00a886c871f)))) (q (q (q (w 0xda600a83688723 0x1f3204fc015013d 0x541cd43a7802a 0xefe0018b9e8737) (w 0x310a078c01501e1 0x545f943db802a 0x540df44218006 0x111600a8bd4837f)) (q (w 0x117600180151c79 0x28e00a80030145 0x13ba0b9c00302e5 0x54445446d8006) (w 0xd2e00a834a88e3 0x67e0018015033d 0x2c215dc0150575 0x187a058c0150006))) (q (q (w 0xbc223fc003002a 0x211a178c003002a 0x27f2258c003002a 0xa1225bc003002a) (w 0xc0464015802a 0xe001808e811b 0x16a047c5870541 0x28f44df80df0ade)) (q (w 0xc5437842859446 0x101c12d408f811e 0x2bd42f787750ef2 0x96e2c38dbd0f1a) (w 0xa8678c843900c9 0x150c24b8f850195 0x94c3638751011e 0x96c54d82a104aa)))))) (q (q (q (q (q (w 0x2ddc60c40cb8b0e 0x16d424b90031f0a 0xa8412982550196 0x1d442c386c71536) (w 0x3aea065c08f04b6 0xa8652b8a450c82 0xe746a682a3174e 0x87c6688162862b)) (q (w 0x30645bb8221080f 0xfac0a085ff06ea 0x16d478c8315156a 0x23ac419900322de) (w 0xd486488e9160e 0x32c047825b0ea2 0x2142008fdc892f 0x35bc5bb8e290442))) (q (q (w 0x17fc60c4085806a 0x2ad41f58141010a 0x400c2da8f190a82 0x23a458388eb1066) (w 0x23c12d87512192 0x41ba042c4970196 0x34c20d807d038a 0x5042b781cd0806)) (q (w 0xfac1798ccd05c6 0x2142a38ab501be 0x400c1ce85870d6e 0x43244758b611066) (w 0x21624b808f0ea2 0x151c05980d90541 0xc5415182e90b6a 0x23a458380851a9a)))) (q (q (q (w 0x96c80190c9073a 0x161c01a8751011e 0x190428d862c810b 0x23e52b8a4513ea) (w 0x23ac04788bb1361 0x37c1ce80110f06 0xa8c70f8392811f 0x29144fa86410a36)) (q (w 0x42417140cb94ae 0x2d8428d855b0cde 0x23ac4f489ed1066 0xee404787830832) (w 0x3c245f6408f873a 0x1d4451e8a0f01a7 0x3660428587006a 0xd1c1ca833f0281))) (q (q (w 0x180c15f82df0766 0x1d3a12dc2a3105a 0xa86151825b0c82 0x26bc0dd86411bcd) (w 0xf4415182a101be 0x10a47118a228543 0x221c599855b0ade 0xa844df80df04b6)) (q (w 0x13428d875107a2 0x23c06c8f091d9e 0x1d4401a80850166 0xa862c3854704ca) (w 0x190406f825b0e9d 0x278c08489b50546 0x146c13282a11426 0x151c059808f01b2))))) (q (q (q (q (w 0x1d4401a80850b0e 0xe7463580ca811f 0x32c75d89648197 0x2792065c39d0546) (w 0x229c363856f1056 0x2b2c06f829916ee 0x32c4f489f51362 0x32e0088797073a)) (q (w 0x35944468c331c29 0xa8c70c8803072a 0x3644f189b50a36 0x21401a87510196) (w 0x4240478f190b6a 0x139c55540cb8c82 0x3662858e231946 0x3c2414d804d1712))) (q (q (w 0x2142c387510196 0x29d2065c08f1e32 0x2e1c2a48c6d1836 0x5040b780b310ce) (w 0x316c5368dd310fe 0x288c2b780491666 0x1344eb80d90376 0xbb45098f090536)) (q (w 0x26fc640851b01be 0x32c51e831713da 0xd43cb85870ea2 0x17c42f68f19010a) (w 0x25c042408f811e 0xc4c11f40978ea2 0x161c27a80968197 0x216042808f0196)))) (q (q (q (w 0x26da047c1250175 0xe744534097859a 0x422c01a807701be 0x287204bc39d012e) (w 0x26e45168cc11216 0x2148ce839d012e 0x422c31a4097806a 0x28f4518906b137e)) (q (w 0xd40428751012e 0x1d443e28a3c812f 0x28c483589bf006a 0x3b6a065c0850ea2) (w 0x5045598c6d0556 0x32943a880891b8a 0x1e340088035010a 0x96e34180ca847f))) (q (q (w 0x96c4e18f9d13e1 0x2146528011047e 0x5fc05d425b806a 0x35343cb83d48543) (w 0x2db45da86c706be 0x1e5c285822c859b 0xb3437d86ff110a 0x21401a87510b82)) (q (w 0x20d406580970b16 0x8b612d8085006a 0x1e5c0c683130ec1 0x1a0c442418d8b16) (w 0x21401a822d031a 0x400a116c0cb012e 0x96e04b8751031a 0x96c4f18e4f1369)))))))) (q (q (q (q (q (q (q (w 0xd4042825b91da 0x35f44f142cd845a 0xb34008823f1b6a 0x2146528751045a) (w 0x76a116c0cb006a 0x35b4151886710fe 0x3294044801b13c6 0xe746b2825b073a)) (q (w 0x6e0428035045a 0x27e7a58833013d 0x27c4f4818d1b2d 0x25c0428ca5148a) (w 0x3584507891b0196 0x30342bf422d806a 0x1d440448dc50282 0x1bfc3c68085194a))) (q (q (w 0x1d5411680550196 0x20cc64f425b806a 0x27a415189bb00ba 0x8b402a86ff04b6) (w 0xd43aa801b141e 0x330420c401b8196 0x28341ce823f13ce 0x32a202ac0850036)) (q (w 0x28e404f89e7031a 0x245c506839d00aa 0x329404b80cb0036 0x2efa00dc035010a) (w 0x408a02ac751010a 0x5043208f090aba 0x10c402a83dd19d6 0x32943a88a31143a)))) (q (q (q (w 0x21400d8b59006a 0x440c13e8cd880ab 0x8140d3917703ce 0xc443cd829d15fa) (w 0x25c3438402812f 0x6c5ac8751009e 0x21cc5ad88c0812f 0x22442b0841317de)) (q (w 0x32943a880971446 0x21400d8b59006a 0x2dd4222405580aa 0x237447585a10b3e) (w 0x1545c44097911a 0x15600d8b590ea2 0x28c44488e4f137d 0x2143a889ed147a))) (q (q (w 0x370a04fc055006a 0x21465284310ac2 0x26da065c09f006a 0x28ac0c6c5c11c9e) (w 0x18944f240cb8196 0x27c02a80cb13ea 0x245472789ae8197 0x32c15c89c913be)) (q (w 0x15400d8085006a 0x18cc34188e48197 0x29144e982b913d2 0x6c01a80850196) (w 0x3522065c09f00aa 0x27441ee814104f2 0x2140658a3913ce 0x2f12065c0550036))))) (q (q (q (q (w 0x279c15182eb0a9a 0xd40428ca50ea2 0x32c0f4809f00aa 0x13941f0863c834f) (w 0x240471180d903f2 0x3662c5879b0a16 0x2ad406f8c1302c1 0x13431080d91a9a)) (q (w 0x7a402a801b0ea2 0x69c04f80cb03a6 0x1a3c0c68a1e81b3 0x69c06c915711f6) (w 0x15404f80cb03d2 0x39ec76e4055806a 0x32940918b470282 0x2acc3cd8035010a))) (q (q (w 0x1540dc8c6d0022 0x14da04fc7510036 0x1aa44908231017e 0x37bc151880515de) (w 0x1ddc1298c75050e 0x27c2da8c87070a 0x1e6c01a8085194a 0x1540dc8c6d0022)) (q (w 0x58204fc7510036 0x32e63688051036 0xacc1518ee7062d 0x21400d809f0572) (w 0x270a06cc0550022 0x3640a480cb0396 0x440dc809f0572 0x214652801b00aa)))) (q (q (q (w 0x34200dc0350ea2 0x14944758c710c82 0x2b4c1c08a8a80ab 0x31b46a580550622) (w 0x1e3c01a801b0ea2 0x31b47a28d4080ab 0x3b6c3c480550ea2 0xe8c1aa8140810b)) (q (w 0x294a04fc78f072a 0x404a065c0110c82 0x32c37f8a3100aa 0x2145598f450ea2) (w 0x5046c48011013e 0x267c37f829680ab 0x3d1402a808915ae 0xd43a880851566))) (q (q (w 0x15604f80110036 0x1e3c7a280112309 0x32e28d89e8810b 0x2144fb851b03e5) (w 0x1d4404f8055194a 0x15600880350036 0x135a042c35d103d 0x5fc05d86170942)) (q (w 0x153c11c808509e2 0xe9c37f81d50aa2 0x2904394839305d2 0x246c51e8a0f1ac2) (w 0x146c28f851d1476 0x23ac41988270196 0x23c43e088ef18aa 0x6ac3fb409fa192)))))) (q (q (q (q (q (w 0x37ec2cf810307f6 0xd243208a3d0b72 0x21405d80c5057e 0x3848a887df0472) (w 0xb7416f81a101c6 0x32e379852510a2 0x32e06582e922a1 0x156a06cc751229d)) (q (w 0x5fc07081238cea 0x2d84419864d0c96 0xe4c07083328293 0x1d4406581491426) (w 0x200c4198827006a 0x2d7c20c890e8197 0x32e40180d90196 0x23a40658641148d))) (q (q (w 0x27c40188f10f82 0x6c3a890c911d6 0x190483540cb806a 0x23ac04f88030196) (w 0xd400d87512192 0xfa04fc01100aa 0x19aa01fc0110036 0x504589803f0d16)) (q (w 0x23ac00888330112 0x27c0448aa11b52 0x1d4486488eb1066 0xfe00880550036) (w 0x16dc0708c1516e5 0x28f4518855f1302 0x2d843208923148e 0x3154474885111d6)))) (q (q (q (w 0x32943a890c911de 0xd40448d65110a 0x129a04fc0110036 0x357c2af8a0d073a) (w 0x19341cd40cb8aaa 0x76c06889b1073a 0x32c5af80df1efa 0xfc6528803013e)) (q (w 0x23ac638883316c2 0x6c3a880552192 0x3b9a01fc011006a 0x22415183170022) (w 0x4601f82ab0282 0x127201fc7511a99 0x4742cf898910e2 0x214444d870d0756))) (q (q (w 0x2d8402d88a716c6 0x37c69e856b10fe 0x16ec28d84491362 0xdc468840558e4e) (w 0x392c23589ef0df6 0x5042cf8cb70efe 0x2d841d1885111d6 0x279478a8f2710fe)) (q (w 0x27b42dd803f00aa 0x6c3a889f513d6 0x344201fc51b0022 0x6a4122822b08d6) (w 0x3e41ef833d0b4a 0x2a2401d8b5706da 0xe541d188510282 0x146c78a8f2710fe))))) (q (q (q (q (w 0x16201dc7990622 0x1562dd8b0710a2 0x21fc02ccd3d136d 0xec515804b00aa) (w 0x146c00887510df6 0x2d8478a80588077 0x146c01d877f11d6 0x2c1c02a90a08077)) (q (w 0x1d440088a570b76 0x5bc659404b8df6 0x23a430c87832026 0x159c142804b1132) (w 0xec52b8a230b76 0x146c01a80110ea2 0x26f201dc7990622 0x2884523804b9296))) (q (q (w 0x2bc2428d1080b3 0xcfc1f3813f0e3e 0x8243d683951fc2 0x23ac557878306da) (w 0x1bec287805916c2 0x1e64188801b0ea2 0x23ac5b0804a80b3 0x291c51080590efe)) (q (w 0xee00d87510076 0x2972025c1810255 0x9a02cc1511676 0x6c51789b900aa) (w 0xc4429685890a36 0x26c35f40278076 0x9c59d86c71d66 0x3f8416780b300b2)))) (q (q (q (w 0x16242ae87990ea2 0x1bec01d83110a5a 0x1dac6538140804f 0x320c013834706da) (w 0xec188852d0b12 0x9e00d80350022 0x2144475836d1c95 0x229c43f8b611fda)) (q (w 0x293c4e380df1a7a 0x1624641855d0a36 0x4401d83110a5a 0x330202ac01b006a) (w 0x23a45af80df096e 0x154013877f00b6 0xec296855d0b12 0x1d4455a40278622))) (q (q (w 0xec69e8aa68077 0x1dfc4758b610ea2 0x271a02ac01b004e 0x3cf202cca4f1a7a) (w 0x23ac81d8d0306da 0x1d4443f8b6110a2 0x34f401d40898036 0x15446980891b3a)) (q (w 0x1d4428d803f004e 0x3662013c0110036 0x102201dc0350ea2 0x28f44dd81610c82) (w 0x27a41888a450ea2 0x157c0088c83194a 0xd40138a3b145a 0xff403d403f8036))))))) (q (q (q (q (q (q (w 0x27a4188803b007e 0x9e01a8751004e 0x162434180d31481 0x1dc01a8751147a) (w 0xee01a8751147a 0xec6418d571459 0xd4008801b1476 0x34f401c403b804e)) (q (w 0xeac43f889911d2 0x146c75d88671006 0xa5c02ac641007f 0x3df44ed8ddd0282) (w 0xa8c15a83b90ea2 0x320c013803b0a36 0x1de00d80350022 0x31201cc89b0071))) (q (q (w 0x66c70882c106ce 0x4ac41387e10302 0x1e0c374803905b2 0x36ba03dc0e10546) (w 0x315467785831af2 0x1ec47488ef160e 0x6c42178b331cf2 0x16ec2b3803f0a36)) (q (w 0x160c236407b8546 0x2c1c44d88eb0ed6 0x159c03d887f16c2 0x1d444df407b8b76) (w 0x15ac7268bfa8113 0x16ec6ee81410112 0x146c00d8751148e 0x152044c0270076)))) (q (q (q (w 0xb8202ac2a30ad6 0x221c43386030ce6 0x146c2aa805b10fe 0x3c844338b90813f) (w 0x292455383230c82 0x6c3a8832700aa 0xec28d82a30772 0xbb406f808900ee)) (q (w 0xe543ff40af804e 0x15bc2da8a2119c2 0x2bc0a0855d0ad6 0x37c1768b29013e) (w 0x146c15182b50036 0x22403b80270076 0x2a9c7849180813f 0xec00d87510b76))) (q (q (w 0x3c8417040af8112 0x2a9c4338f091062 0xec28d87510c82 0x9c00d80890546) (w 0x156c33b877e8197 0x20c443f88e905c2 0x23ac1ca814881a3 0x2ec07c8e4b067e)) (q (w 0x16842cf84a3068e 0x330c3b58583204a 0x2094428886719de 0x37740a080d1160e) (w 0x146c05782b50196 0x9c04482a30076 0x20cc5b081228197 0x392c19f88eb072a))))) (q (q (q (q (w 0x1dac2d0834701f2 0x34628d8b0710a2 0x21fc47486710ab5 0x2492068c51b01a2) (w 0x200c474884f11ba 0x5040688867100a 0x34628d82a31bba 0x29244ea8323154d)) (q (w 0x1d4406582eb01a2 0x146c19380af00ee 0x6c04482a30076 0x128c07940cb804e) (w 0x167c0c0836706ca 0xbe432687670ed6 0x23a44018b0710a2 0x119407340d191d6))) (q (q (w 0x1dfc62486fb1386 0x32c5af80e101a2 0x1dc3a8855d015e 0xa8c01d851b013e) (w 0x34e013801b0112 0x604326803f1379 0x38406886e90256 0x2bc0658b5f01c6)) (q (w 0x6c58a809f0772 0x34c5b180270546 0xfe044803b0a36 0x26dc4de88ff00f5) (w 0x27c01f85250b12 0x9c1dc801b00ee 0x34ec43f403f8076 0x295c28d82a31a7a)))) (q (q (q (w 0x6c0088a4f0ea2 0xfc01d8027138e 0x2d8404b40278022 0xd342b58b33121e) (w 0x3a01dc51b01be 0x167c21a843306c6 0xab4157855b0ed6 0x3aec5b08b0710a2)) (q (w 0x1b7c37088eb11d2 0x2d9c5bb86410d9a 0x247c5238a11073a 0x3e06f851b0076) (w 0xee51d834d141d 0x504419890520dd 0x1946c488eb038a 0xe745b382f300fa))) (q (q (w 0x33420d841f0c82 0x151c2a18a471422 0x162400785b50b76 0x146c06f82b50ea2) (w 0xd400d80270076 0x28841ce890a801f 0x351201fc0df1422 0x15ac5998b6111d6)) (q (w 0xec007803f069a 0x6c013803501be 0x534081400f856a 0x2ec60d87f1007f) (w 0x1b7c15783630d7a 0x3b2c3b588490d8e 0x43745d58bb31d76 0x167c55a846b0c82)))))) (q (q (q (q (q (w 0x23a458388510b42 0x146c1ce8b670b76 0x26d44df89bd11fe 0x365401a87511376) (w 0x1de00d80270022 0x16ec509805513c5 0x3204508407b869a 0xec007807b13d6)) (q (w 0x365401a875100ee 0x3e00d80270022 0x28444878055012d 0x229c5b0839d20d6) (w 0xee06f803b17f6 0x2d9c1fc80a311d1 0x26e44de88ff073a 0x3df401d89bb136a))) (q (q (w 0x36540078ca51906 0x4401380350ea2 0x2034095400f8036 0xa242de80f28023) (w 0x2ea00dc5a50b46 0x298a013c6d50da6 0xb2c52d40358822 0x15611087668077)) (q (w 0x19a203bc13504dd 0x3aac48c407b960a 0x27e2b889be8113 0xea051c1c30429) (w 0x21ac4fc403b9566 0x217c0a940af93ca 0x1bb420f90e48197 0x1f42a340d18bee)))) (q (q (q (w 0x3662b588c081a7 0x3b52065c0cb08f1 0x216c09540e782d6 0x23042b389b68247) (w 0x1bbc66f40d981b2 0x5463428a3c8293 0x119a0b7c70102a5 0x3aea0c6c43d0a02)) (q (w 0x874271419b8732 0x6862fb8c890bca 0x179479c8f070345 0x2cf20d1c5f71912) (w 0x1a443b741a78bf2 0xe0c021877a8357 0x72e0f2880e8363 0x2e605c80c10541))) (q (q (w 0xc220e9c81302a5 0xc2c05d40498092 0x44e089833e83ab 0x12da0f2c13f031d) (w 0x282a0f3c61902fa 0x49c08141f396ce 0xa4400b41f98142 0x315458681e6840b)) (q (w 0x23ac47488ef18e2 0xe742f941e78b96 0x8c61548102845b 0x31544638ae31579) (w 0x16fc2cf4239919e 0xa8c702423f88de 0x1d5c30a83c4848b 0x23ac4788b270f82))))) (q (q (q (q (w 0x94e17a839d16ce 0x57c0c58b3703f5 0x1e748818f4f1602 0x290a0fdc5030a12) (w 0x271a12dc00f0d2e 0xb9213cca6317fe 0x1d9c3b582330952 0x23744758c910c2e)) (q (w 0x57c38c42339136 0xa741f28b011d66 0xa7461c808084fb 0x2c9c11c8038850b) (w 0x107c06480648073 0x1d02143c5430a8e 0x1bd404742918e22 0xa5e3ab88c7020e))) (q (q (w 0x290a159c0e3199d 0x290a15cc00f0d22 0xb2e51e800f0d0a 0x80600782011485) (w 0x26ea166c13106d1 0xb660078a4305f6 0xb761d2812507b5 0x3ba16fcb0f01a5)) (q (w 0xc3c1f242eb8dbe 0x339c67d42f3853a 0x3c52189bb12ca 0x3ae1d680ea85f3) (w 0x5c24084b501e9 0x1ae112821f00d6 0x1a6450f87bf13a5 0x29040078a430d2e)))) (q (q (q (w 0xa8c72f40f58572 0x287c4c18d328573 0x96e0078a4304b6 0x290c0c4871902a1) (w 0x8a0a8c0f5001e 0x18fc26e863d1926 0x2c9c3ab855d02a2 0x3c521876711ba)) (q (w 0x1cbc39886c70f3a 0x8e16c80f504b6 0x9fc0b584e9002d 0x17d40c583e90c76) (w 0x1e743768b3d15e6 0x12ba0b5c72f0e62 0x1e740078a4302a2 0x291401185b505b2))) (q (q (w 0x80407a825b02d6 0x3d628f88668047 0x54639f86290e81 0x34a100c2930d8e) (w 0x2ec4507425b860e 0xa7c4dd40238046 0x3c52182d90046 0xa1e18382868047)) (q (w 0x68a183c9611641 0xe0c65641a38bf2 0xc461858a868613 0x2f8c66481cd05f1) (w 0x231c5ad8a8d1476 0x8c4b082d90eae 0xb2c4b2800f1486 0xb4418781c88047))))))))) (q (q (q (q (q (q (q (q (w 0x1d02165c36d05aa 0x14c3bf42d989b2 0x23244638b0715c6 0xc4e154818085f3) (w 0xc5619e821f1911 0x1d5a18bc4a5082d 0x3d2191cb2712c2 0x3b0a07ac2810552)) (q (w 0x3224143435581de 0x11d423782a086bb 0x5060a08a068703 0xe16014802b0589) (w 0xe6e0ba83a10789 0x1da44f5835f1421 0x160402443a59986 0xe9e7558c848093))) (q (q (w 0x15521d9c4eb002d 0xf5628d83d1a2ca 0x26d21edc4c50871 0x74c10943df9a7a) (w 0x6a60d48c2283a7 0xf86475847f0efd 0x6e00d85b90b45 0xe1c3be43e7868a)) (q (w 0xfe62b78bfa870f 0x296c08080fd0701 0xfee007892f140e 0x22d21fec00f1efd) (w 0x3c6934401823a 0x1afc03586bc8807 0x104615483808813 0xe9220cc00f0a55)))) (q (q (q (w 0x2edc503442f8442 0x31a450c4431801e 0x1082219c00f1e92 0x26fa210c6450c8e) (w 0x146c6f644358d0a 0x1f426080d28873 0x201442785a081a7 0x2ccc28d80a91b9e)) (q (w 0xd8c0bd8c3a8153 0x27d42dd89ea888b 0x5de0f3817688cb 0x235c44b8c2f0ed5) (w 0x2ba43c1817705b6 0x172c34f872703ce 0x13341aa41778a26 0x267425286170896))) (q (q (w 0x23ac4778c7118aa 0x439c1ca8783129a 0x24bc1dc909f06c2 0x2b220f3c00f0b96) (w 0x1ba4092444b8b96 0x29545b182fd15d2 0x126c24380bb0242 0x112c1b081e700c2)) (q (w 0x3b2c0a081770046 0x1c9c5328513088a 0x298c51b85cb125e 0x299a0bbc00f149a) (w 0x3c52a41e7801e 0x1116007875285fb 0x27ca236c00f1389 0x3c51b446f801e))))) (q (q (q (q (w 0x11fe007859088f3 0x28a2240c00f0b25 0x3c5314497801e 0x128e00787a0893b) (w 0x297a252c00f0f3d 0x3c18c44a7801e 0x12a60078a5a8633 0x1e92257c00f0b1d)) (q (w 0x3c50c44b5801e 0x1336007892e8983 0x2772267c00f1499 0x3c18d44d7801e) (w 0x13760078b9a8637 0x25a226fc00f1291 0x3c4a244e3801e 0x13ae0078ef889d3))) (q (q (w 0x32aa277c00f1e65 0x3c53444f1801e 0x13fe00790ac89eb 0x41ea286c00f213d) (w 0x3c4a0450f801e 0x148e0078bf08a23 0x12fa294c00f17b5 0x3c37e44bf801e)) (q (w 0x14b60078bdc8a57 0x14e22a6c00f0c71 0x3c00a4539801e 0xf6007803c802b) (w 0xd22a7c00f2039 0x3c13c4035801e 0x3e0078d5084f3 0x15465ba809111d1)))) (q (q (q (w 0x31c7dd8fcb0391 0x16cc01140c780ca 0x157e5be84cc8aab 0x12722b0cd3109ad) (w 0x27c17e45679f8e 0x15ce53984a6813f 0x1aa2bfcaff0999 0x1e541e3406b844e)) (q (w 0x114e38b8452878f 0x1f92174c2e914f1 0xac0df458380c6 0xb6016845c8057) (w 0x1a20dfc0290575 0xa405c40698972 0x8fe28a823e8173 0x1272099c5850265))) (q (q (w 0x15f405e42bb96de 0x11760308504817b 0x9f2207c4db081d 0xbbc15c427d861e) (w 0x600084708573 0x8a177c4870045 0x12340114471891e 0x12362ed8022890f)) (q (w 0x8a247c5dd0045 0x178401144b98bbe 0x1416303802289b7 0x8a2c3c6090045) (w 0x120c01145898bd2 0x162e2f280228907 0x8a08bc1170045 0x43401141118222)))))) (q (q (q (q (q (w 0x163e2d48022821b 0x8a2c8c5eb0045 0x178c01145938bce 0x122624480228b53) (w 0x8a2d3c5a70045 0x45401141198232 0x16b62d78022822b 0x8a2d5c5ab0045)) (q (w 0x165430540238b62 0x12662ca84988b5f 0x1252248c5950921 0x165400e44958b2a) (w 0x7e2ca801e803b 0x18422d8c5950bf9 0x26420445958b2a 0x132e3a584ca8813))) (q (q (w 0x1082000c2a70001 0x15c44da44218e92 0x13a43ab45b38982 0x12a436484a68b73) (w 0x50415883fa8b7f 0x84429083448563 0x21441968fb3008e 0x34921fdc2a51076)) (q (w 0xe641fd85d791d2 0x13042eb814087f7 0x1a8c2cc8eda8bb7 0x176c41d832d1f66) (w 0x133423782a507f6 0xe6436886cf0c86 0x1f621fdc4c10282 0xa240a9840b0856)))) (q (q (q (w 0x83c10880ff068a 0x190c196832f0d4e 0x1b3c36880f301de 0xd1607f8152865f) (w 0x168c07f80fd011d 0x23e38387090d42 0x167c108852107cd 0x167419a40fd8d66)) (q (w 0xac476d440b8e9a 0x1d3419a42b18b42 0x3bc0a980ff0b4a 0x1a8c350808f0b7a) (w 0x214441d87070e12 0x125c24c80d0811f 0xfec19784c9159a 0x3fc195832502a6))) (q (q (w 0x6c3bd80ef07de 0x8442da85bd07ce 0x1b1c35980fd041e 0xc7428885bf0c86) (w 0x23ac3ea88511076 0x1b3c368808f0f0e 0xe6426784cd0952 0xd1c19840d18982)) (q (w 0xac42da859b0ef6 0x23c06886a70816 0x1334363883b10a2 0x12a436886cf0c86) (w 0xe6418e84cf0a22 0xd2c1a2408f8982 0x175a068c32d066a 0x167a047c4c1011e))))) (q (q (q (q (w 0x54c144839b17ce 0x404280ef01e6 0xac65a7846e81fb 0x1dec02485b50721) (w 0xf241a381550516 0x5f4598882102a6 0x21407e810501de 0x1304266846f0562)) (q (w 0x21628d859e8093 0x1f040248b4d0b6a 0x1fac413885118aa 0x23ac47488ef11e2) (w 0x143c26786c70f06 0x50436886cf0d92 0x1c1c2888479011e 0x12625486a10e12))) (q (q (w 0xe6a07ec8511b01 0xd1c15881530f82 0x1dec5a680ef11e2 0x168c2da85bd0f06) (w 0x1a84024850f01fa 0x133436387070e12 0x130425486d10d9e 0x11e40478141099e)) (q (w 0xac442540498a22 0x54c1d081750f0e 0x1dec5a680ef068e 0x130426685b50b7a) (w 0xe44228861a81fb 0x1e1c4778c550962 0x3bc0a983a102ea 0x1b1c07e84c1099a)))) (q (q (q (w 0x3ee07d88b882eb 0x474438845109f1 0x3154258861b01f6 0x1e1c47488ef10a2) (w 0x1304267817b099a 0x1b1c07e81750a1e 0x12a436886cf0d92 0x14440478141099e)) (q (w 0x21207dc04908f2 0x11cc3bf88e910a2 0xbfc06240858952 0xa9c0cc82bd0586) (w 0x1f8c40c82130012 0x46c082834708de 0x16d42de877b169a 0x209c3ea86b3010a))) (q (q (w 0x11cc3bf88eb11d2 0x190c26686c701f6 0x130425486d10d9e 0x11e40478141099e) (w 0x200a004c0490a22 0x834144801b0462 0x200a00dc06f0d66 0x6c2cb8e090822)) (q (w 0x11bc3fb85bd0c86 0x16f45a6811b01e6 0x50425484cd0b6a 0x23a43ea885111d6) (w 0x97200dc39f0f0e 0xf141e481291336 0x18642c083550866 0x6c236817d18fe))))))) (q (q (q (q (q (q (w 0x20cc4288c550f82 0x23ac47488ef11e2 0x24039839f0f0e 0x1334363808f0092) (w 0x1b4436786c9099e 0x130428884790952 0x11bc4ca84ce8013 0x12634382fc8037)) (q (w 0x1be13d89710b59 0x6e260850f0035 0x2c8c23781091341 0x6c23640738a1e) (w 0x162c3bd8347169a 0x124c82d85ac8037 0x3fc401140859b46 0x10cc645408f8b56))) (q (q (w 0x1f041a384c108da 0xe64267878311e2 0x162c3bd84c10282 0x11e436380090036) (w 0xf476e40098a22 0x3ee34d84d6818b 0x144423c8b0b0011 0x1a6c24b40098b7e)) (q (w 0x1dd42c48af281fb 0x5f63c981758eee 0x75e25481d70011 0x1dfa106c79321b1) (w 0x2ba443d823183aa 0x226c475817d0982 0x1b1c7be85131006 0x1b3c32184cf099a)))) (q (q (q (w 0x12a42df85110da2 0x2c20bec0090a4a 0x49c3c487d104ce 0x1a8435384d102aa) (w 0x167c43180a90a66 0x21fc43986630826 0x1d3c8c4888d11d6 0xf5440188670ff6)) (q (w 0x190c2668f7d1856 0x16dc28a85250da2 0x12a4333817d099e 0x145419340a98012) (w 0x40dc14d8b108163 0x16442c488c500ca 0x1e4c569820d18be 0x143c25482fd0162))) (q (q (w 0x23ac3068141072a 0x16fc32186c71006 0x14440eb80090952 0x2428980a905fa) (w 0x20c0d480688153 0x31c432e85368107 0x2c63a6878311d6 0x5561a189190351)) (q (w 0x23bc62a8f7d0c31 0xc079878302f6 0x18c2d8811907de 0x149426784cd0392) (w 0x1920bdc13d0b6a 0x740e2817d8b12 0x71c0bd401d827a 0x3a6c5b3417b8982))))) (q (q (q (q (w 0x13040bd80650b12 0x7409e80f90b6a 0x11bc1bc808302aa 0x16d4058401d8282) (w 0x3a3c05986c7169a 0x5042378b4d003a 0x240eb80a90a1e 0x12a436786d10a22)) (q (w 0x2605482a30d8e 0x50400487931995 0x1b1c28885bf03ae 0x7609c81548013) (w 0x5f2041c1190045 0x98c0e940a98b22 0x5ee1a481408163 0x1b1c2888dbb0b7d))) (q (q (w 0x1a8c3c4417d8012 0x3cc42df41a9865a 0x6a20e4c0090a22 0x345440188e9107a) (w 0xe5c01e84a90a72 0x13040e4846f0692 0x5f423c85150282 0x6a425c87748353)) (q (w 0x144400486c70f22 0x1a8c54341a98b7e 0x2ea0e4c80311d6 0xcb409480ff0622) (w 0x1b3c26681c9066a 0x23ac3a7883f0da2 0x5d41d185151006 0x11e425486c70a72)))) (q (q (q (w 0x1e7401e814102fa 0x4a60d480090b7e 0x14420bec2ed08d9 0xa3c0b141298252) (w 0x3a5c00441a98486 0x16fc0948221093a 0x4a608b833e8013 0x72628185050c75)) (q (w 0x74e08b85870b59 0x1920ebc1890e31 0x502106c48f09b6 0x142c39e42439d2e) (w 0x98e08c85ac84bb 0x1272133c0eb067d 0x9ee25484a718a6 0xa2615a83050ac1))) (q (q (w 0x23447538dbf0245 0x146c2b4877f0dd2 0xa2e08880228247 0x231c57185bb0071) (w 0xa3e28285aa8073 0x121c35e42b1890e 0x43608685ac8587 0x156a176c0eb07c9)) (q (w 0x199217fc85b0db2 0xf6c5794305882e 0x16ec7ae80068623 0x129c26784e309ee) (w 0x32a003c49d092e 0x2b8c49d8c8f0936 0x1c0c380864508d6 0x37b448e88d70df6)))))) (q (q (q (q (q (w 0x12742538767187e 0x52192c51b0d3e 0x109a070c0e301c2 0x11ba071c0170446) (w 0x9420bec1b702fa 0x185a0dbc3a90756 0x54a111c77f15da 0x2b8c39d8327991e)) (q (w 0x82417780648657 0x1c6c161432f8d7a 0x323c0b7877e8587 0x1c0c0b743319b72) (w 0x5c79d811282df 0x121c23882ef01d6 0x44e45880990d7a 0x17241b5811b1081))) (q (q (w 0x121c07543358b9a 0x3ac2c78340868b 0x38a1a0c21f1fba 0x3c4401185ab02ca) (w 0xd02071c2c305de 0x24477641658bf6 0x1df44e787428683 0x1e4c1e68fc9076e)) (q (w 0xdae23886bc8697 0xbf21c8c52f0d79 0x129c01d86ff0226 0x344c08c43978df6) (w 0x5a1cdc11106d6 0xb0c45880eb0252 0x12f427f43a186da 0x3acc3ce87410a0e)))) (q (q (q (w 0x11b21d4c41d053a 0xeae03f84d705ee 0x1f21dbc2ef0d85 0x137435f43c59e86) (w 0x2b1c03084908793 0x18ea030c0211a26 0x4dc1b884e11c3a 0x140c6898ac7044e)) (q (w 0xf3624385aa826f 0x2faa1edc41b16c9 0x5021f2c4a70e42 0xeac3bd40c5818a) (w 0x230a1d5c17d0706 0x1a5425343e785ea 0xfee241807c87df 0x12d2205c4810a8d))) (q (q (w 0x104e3bc8411967a 0x1304267834d08d9 0x56a213cf31083b 0xfe4268828102e2) (w 0x3e406f84cd0ab6 0xb8c1bc834304c2 0x1d3401e82af055a 0xe74236805d01be)) (q (w 0x2d843ea8ac5040e 0x23ac47488f11066 0x129c01d83bd0306 0x1304219839d084e) (w 0x51c2a7415b8952 0x1dc4644825709de 0x5c637181a1066e 0x9860ad865b0839))))) (q (q (q (q (w 0x9840ad84b5066d 0x189c6a785aa84c3 0x37c4538dbd0a96 0xa0624b85ef0ade) (w 0x37c45382ef011d 0x227c1bc8acd0ade 0x17bc24b8281019a 0x56c19b82610a1e)) (q (w 0x70c18d428188da 0x227c06682d505a2 0xe241c5813287f3 0x161412d83f90713) (w 0x56c13085ef0502 0x98625a877882b7 0x14b2140c2df00c9 0x1a5c510438b9e62))) (q (q (w 0x2cf4066840a87f3 0x109e3bd8779096a 0x109a215cb131409 0x122414744278716) (w 0x349481c8fe6851f 0x2fac50b44518f06 0x4112228c451142a 0x2bc4247c7830d2e)) (q (w 0x19f416c84048923 0x1f427781ff0cfe 0x17bc0d181a9028e 0x2c820a3c1a71912) (w 0xb6627181a99aca 0x2d6c2b2851b01b1 0x3662718757118e 0x13c2a4814705b1)))) (q (q (q (w 0x162c06c852d0902 0x10cc0ad84270bde 0xb540e3854e81b3 0x15042118021028f) (w 0x109c2fb8c8901b2 0xb540e2814681b3 0x122c10c8016828f 0x86660d8d111e3a)) (q (w 0x3941d8801f02d9 0x12d410c818f02e2 0x16bc64485f9066e 0x68403e85ef0b16) (w 0x79a00fcc890dd6 0x1a40b1808703c2 0x33409981c50436 0x3a5c06c858504b6))) (q (q (w 0x2142a140698bde 0x1a442154085811e 0x1144475883301cb 0x4cc0a4815b00d2) (w 0x2d32034c0d9019a 0x140424a41498826 0x2f220b8c8ad07b6 0x231c57180cd0292)) (q (w 0x1f40b884448293 0x14f42fb80d90346 0x231c571858b20fa 0x2b8c5e480690292) (w 0x137c0ad8a77118e 0x24342d0406980d2 0x1de4208877a8293 0x17bc2c2854682e3)))))))) (q (q (q (q (q (q (w 0x8c6d185ac831f 0x68e0c782608343 0xc6c0f686810889 0x152c22a82d505a2) (w 0x1a40d18b9d0a8e 0x51c64441a381b2 0x1ac2034c0690346 0x63c25a41a38d4a)) (q (w 0x1dec371833701b2 0x366034889f019a 0x26ca00fc069003e 0x7c0a340699a7a) (w 0xe2a00fc0d91912 0x151a06cc01f0712 0x3641834085810a 0xde46b2815b0866))) (q (q (w 0x190c1a7401f803e 0x281452c89c30556 0x1d5c60183de81b3 0x2c7a0a3c4df1422) (w 0x5f4590415b9aca 0x63e2958d65003e 0x13042368c8108dd 0x7c2968e97031e)) (q (w 0x6ae0d58a76831f 0x231c0f6cae320f9 0x17c1ae42198356 0xd7202fc89f172e) (w 0x17c0a2837b019e 0x3942a3805f84ca 0x8640c785850bde 0x7c0d588c7151a)))) (q (q (q (w 0x17c0bd82be81cb 0xef42548dbd0166 0x20c4419882511d6 0x11b42c285ef00ba) (w 0x143c253846f0546 0x7c0be80e50982 0x4fc2a3405f831e 0x1e442858e0f0c7e)) (q (w 0x17bc0c7858500be 0x3961e9878280bf 0x1b0a09fcd5b0b55 0x353c011417b9a9e) (w 0x4ee0a2813b0a96 0x27c44e1876f1775 0xa940cd41458d22 0x130423781410a72))) (q (q (w 0x4440d084fe831f 0x86e0ee86808337 0x231c571869703e5 0x138c08481f38eae) (w 0x6a130c05f003e 0x17c296819b167a 0x146c3d5401b84c2 0x11bc29c801b0337)) (q (w 0x6e00f82610982 0xafe1cd81171835 0xeca16cc2ef0046 0x18ac09082250886) (w 0x150c0b68d4f0976 0x7941328bb9015a 0x121435e40ad8902 0x1bec056840a82db))))) (q (q (q (q (w 0x2b8c3c1877f072a 0x138c0848757118e 0x1ca056c2d90b5e 0x4840244073803e) (w 0x1cc059854b1a9e 0x3ce41be80ad092e 0x6c371877b068e 0x6e296805f003e)) (q (w 0x522024cb671421 0x1d5c46488510a36 0x4245788783072a 0x16d402f801f09c6) (w 0x6c2c58c8906f6 0x11bc29c819a80e7 0x162c00f80730982 0xe5418a40738036))) (q (q (w 0x7c0848af10f06 0x66a056cc8906f6 0x2b4260846f0792 0x162c02f84e3003e) (w 0x1cc644821f034e 0x21200dc52d0036 0x162c00d805f0902 0x91c0bd84fe80e7)) (q (w 0x1b8c3bd813b071a 0x6c296805f003e 0x1242039c0730b16 0x138c00f818f0212) (w 0x216039801b00be 0x3aec4748c630791 0xa941a483991a4a 0x984260846f0282)))) (q (q (q (w 0x14b400f80850dc6 0x1e0a00dc0730036 0xb6479c40738a1e 0x176425a86e30ef6) (w 0x44419f40858b16 0x1ba056c58b02e2 0x107c2a58265019e 0x7c0568f3906fa)) (q (w 0x2b8c5f480850b16 0x4244b08757118e 0x1be02f801b003e 0x3d2042c47505a5) (w 0x2b8c02440ad8c82 0x48c0058084819f 0x2e84490730a36 0x12d439380ad0e1d))) (q (q (w 0x22cc005869f0bb2 0x564703810700ea 0x3942bf851b19c6 0x214418e801b0892) (w 0x1dfc1358b5b1192 0x1d5c4638ae30f06 0x17c00f810912c2 0x25843ab88c7019e)) (q (w 0x1bc00f805f0212 0xf6a005c05f083a 0x2c0ad401b88e2 0x17c08489610eae) (w 0x2654236406f803e 0xd241cc805f099e 0x11bc260800b0282 0x30aa005c01f00de)))))) (q (q (q (q (w 0xa9c189401f8546 0x1be4b08d0080bf 0x216885813919e1 0x1c3a056c0dd08d9) (w 0x45c2d640cf8802 0x1c7438d80dd802e 0x3d62c3801681cb 0x232072c71b01ca)) (q (w 0x2145c1408d8a26 0x155a042c379190e 0x347a091c03309a2 0x2c194413b963e) (w 0x333423641498d22 0x20cc00584c109e2 0x56e03988eb16c2 0x13c405641498292))) (q (q (w 0x7aa056c4790a26 0x3cc40a441719522 0x285461489e282f7 0x3a5c0a4418f941a) (w 0x2c27881a8834f 0x5ee0d3817b02fa 0x7963c884b91691 0x1e445a48237023d)) (q (w 0x47e37187110d7e 0x16942e180ff03a9 0x34410586ab008e 0x31411f87070e12) (w 0x144c01e8141099a 0x83c46587f481a3 0x3ecc1968013014e 0xe4c3948d3511ce)))) (q (q (q (w 0x3cc4237817d0692 0x208c41f884f01a2 0x1fec3a788051062 0xf40a0851310ce) (w 0x13040a48667034e 0x12a4287800b08f2 0x312009c17b0a72 0x4c00781a70a26)) (q (w 0x5ec00584790a72 0x125c37d825c8027 0x206c4758d9f0f12 0x79428a808b1006) (w 0xbf43208e970282 0x2c23c8791023e 0x3cc423782a30dc6 0x5240bd850f0026))) (q (q (w 0x22e1bc87768027 0x241a053c50f0f01 0x3df43ab40d18afe 0xbd45b388eb164e) (w 0x23208fc00b0026 0x5264638ae3191e 0x29dc0058a0d121e 0x28440058a0d0aea)) (w 0x5c11f0026 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,762596454446163486473525157912),(1,218257487716356),(2,4464548965035050205204),(3,76171182081793294338981979),(4,15704457325),(5,16980115577),(7,128658296471663),(8,162183199965214),(10,36270652577777240387076114),(11,13825851550),(12,4464553466985208807474),(13,8671010163268890681434),(14,8634031092983716421781),(15,441401147497431093),(17,120959836307546),(18,123157383282747),(19,14315236411082597957636),(21,22971509232241996432949276),(22,3136257265096450080786),(23,25635856415),(24,873787398487720084),(25,229254751756307),(26,1711506404919828540),(27,210020949508180),(28,113945870621596424644067352),(29,131957099790447),(30,12483231795),(31,10404679761800655495186),(32,1067465274222354605),(33,9335119981415266427049),(34,8892344070555641102472),(35,856686849345768623773202079748),(36,210021754863712),(37,23576488659887275137712132),(38,1376393),(39,1638537),(40,12544348968460132958285),(41,940872212884411088938564042756),(42,208922913775708),(43,1842014031989407748),(44,1540369626059210843),(45,60479247155222),(46,170428664791065),(47,1787965339506991108),(48,72846562340419668203036763),(50,13691617436),(51,1139543212648046712),(52,1540333333652398138),(53,1058457525413044379),(54,409875948562096153),(55,123153423384632),(56,13503521126143666995231),(57,25637159032),(58,222656339492894),(59,237712598388891330330898038788),(60,1396146674367512598),(61,60452969494814794907189369),(62,959373385405841557),(63,8744797139563191902377),(64,959378883769442473),(65,8117477226222110130266),(66,5132036484032956365210011211047068),(68,918837140468916378),(69,1153060608666984629),(70,1860053172261994500),(71,990902981179383898),(72,229256563482677),(73,8301994212053134778540),(74,6491123774564741343056225133461536),(75,1039907415326193170289894260740),(76,1071986469458370723),(77,11476992165),(78,13020446739),(79,15435874393),(81,869297544567791779),(82,72846082657523606574604448),(83,210019606790254),(84,139103053381722),(85,138551887888505),(86,188030716411935),(87,114855332398787750544638024),(88,23576378033471526839533598),(91,563003284097818649),(92,25692477869176789232009237),(93,1747438439814627332),(94,37783396357874051482624025),(97,869297544567824553),(98,837735508771356754),(99,7527145386516227129506),(100,959373384130732181),(101,32039412254177979615526942),(103,33854018603831621241389086),(104,12080316421),(105,7969952816527339593890),(106,1080994218401947820),(107,1765465482842144807),(108,72544183090835356002009144),(109,1396146674166128665),(110,8191345273907310870618),(112,4427569894748198289431),(113,584378731457988515900660482138),(114,591806371693723323794596413530),(115,122608902725799),(116,13909408048057386967104),(117,113262651236539),(119,1769956437951479812),(120,3579051188157373685764),(121,1783467236833591300),(122,1013432525530710106),(123,1711436585125814331),(125,11275272265),(126,13422755881),(130,1823999633479925764),(131,227055057387599),(132,12886376505),(133,5192853996842175023676933530714271),(134,999920074226901082),(135,873801142919995547),(136,102814874558554),(137,71939794188746145781997658),(138,873787398823305306),(139,102815008776282),(140,873801142919979098),(141,1805985234970443780),(142,224855362748446),(144,1085496718316355740),(145,4650170897121227609130190013032813779438714884),(146,213860246470686),(148,855787295844065370),(149,217708537167902),(150,7646777942160528969853535636783108),(151,562996687028002841),(153,1013427027637010588),(155,5192893617573520432031805656752291),(156,14228349077),(157,66526158241848),(159,8191345279406614052954),(160,12483231802),(161,130857386434599),(162,206724293623929),(163,8265006102676895170616),(164,207266062704644),(165,554663635604339182957342441620),(167,4058770143806306730046),(168,8892402629996791455920),(169,215509513912350),(170,1053945679448416410),(172,1540279456575774751),(173,16980115576),(174,12886220955),(176,22951927833),(177,864794495098929322),(178,4787230565080937023368633322389594),(180,122608902586519),(181,9335138000214775570625),(182,1071986469458518211),(183,215511863255070),(184,973113961819257385869864370180),(185,58488323967009687208574473240054013956),(186,1153060608667033690),(187,76171219024834237972807745),(188,1585320400852852761),(190,1474617),(191,1751936541212688388),(192,1787965338231652356),(193,62129588224062),(198,8892371093803075444872),(199,8634031095182269554752),(200,69786640224344147372636720670341218308),(201,864788446912544936),(205,53882177200181),(207,63478344423896472289235456177719197700),(208,1053963272305459290),(209,7343034494312306794112748962226218),(210,128451984121095870547787811),(212,864793391157411896),(213,206724293722233),(215,123709353992393),(216,9335092953770188251305),(217,2804202359321729925138),(219,4259921471263128747161162213942807916586401796),(220,139103993340097),(223,32946032764349315794870293),(224,779215655409049736),(228,77380144799410671515336794),(229,252559716987521837669936152580),(232,123156577591392),(233,1013430874988077146),(234,33551639439835496391606276),(235,8892407130847639511201),(236,10847144907794660253730),(237,188030717001792),(240,8523323606392395554974),(241,95668787273890),(243,1966310),(245,216060678782980),(246,227065259180224),(249,900825486711259192),(252,1270046982769172501),(253,72846082607973014214877320),(256,72846562295393016972910701),(258,69823067010599097669501064),(260,1085498367852109997),(262,123709890592858),(266,869297544567791780),(268,131957100380281),(269,1071983718196125859),(272,15704498285),(273,945892584378550207193901924440),(276,1058449279075852442),(278,4362510374),(280,115456363718726622977949700),(281,1039907415510665117925152030724),(284,1697910392007360543),(286,9445872508951938785448),(287,1558304301049880653),(288,130870204740245898366631972),(289,1139543211976359994),(290,1396146674367586326),(296,34897276692587550696744240855992293155269458984964),(297,544988887467434044),(299,8892389092256921264297),(301,8117540287063193460898),(302,9445818464107209957577),(303,1715919840298188825),(305,8191345267310241005658),(307,927847638728401050),(308,37782326334113491792052244),(311,237712598388891330329757057028),(312,462800137686987720918924717836829974495236),(313,1157557611157397679),(314,1751946989861617668),(315,131407411994782),(316,206725098471512),(317,1135039063197155420),(318,633898146602650122576448626857),(320,66498890031610685111419036),(322,72846451641944676129743017),(323,8117540287063193387170),(324,92367097372725),(325,990902981246558298),(326,138551351017535),(327,1013430876330549338),(328,8892393622248183431344),(331,170161289818967998297336030377689489833988),(335,206716306653209),(336,22972025741072761161400324),(344,1058469622255837274),(345,66526158192671),(348,1720545490078441519),(349,1396254435030564902),(351,8892393622245230207066),(353,1062978720179544154),(357,7121285485099551572116),(358,188186231035255650212670251012),(363,7121289988698977624212),(364,72846488553451071154380890),(365,1022572326283842478055627571230),(366,7748821340807896200923446633545732),(367,8117540287063461896354),(370,269893900516243570783747801092),(372,1387177409069359124),(373,14499703851815465615364),(374,77378853383192730242842800),(375,129206375243866),(376,213880648065089),(377,77380144655278989490167977),(380,113945870666635717103566852),(382,15436021862),(383,983027758113750681549412040726),(384,12544200351321898524740),(386,7221340036690064667120945852858404),(387,123153422991416),(388,1139543212648046773),(389,213862461562910),(392,9335119973170271494333),(394,76473229055752567178887355),(395,871607714227361211743317041218),(396,12886417588),(397,12886417576),(399,3407982),(400,948299853193923863182257569851),(401,231462231023672),(402,623994324019518742278217359410),(403,215529915269166),(405,1860202158503927854),(407,72846562344939210748952666),(408,26309804145),(409,213861655527428),(410,2515258979331090037139363674292228),(412,871612549930657686858421125197),(413,71334740884036637108551881),(416,68726859194421),(418,8670884051483536875610),(421,42041724011787850301319907782843179166),(422,6510092313),(426,277323052425806766473933455364),(429,68726859464764),(436,188186231035255650212670308356),(437,1071986469458436186),(439,130306356609221),(448,264946674236677399775751061508),(450,1387141674337476613),(451,633901773380077441266581176496),(455,3925083617560444747420762689396546247975968772),(456,72846562344939211621671081),(459,72544256909378081864409178),(464,71335294367415394142429274),(466,114856217869524886367338587),(467,8744716069821694279861),(468,596759038729642945161840828585),(469,76473081477296378075873337),(475,1062978718434410586),(477,563016480385048641),(479,213860581916676),(480,3383327),(481,131956428709977),(482,64382458077957500022628501),(483,9335137992515777994921),(486,1058467972988395610),(487,1715924788100513817),(488,441401147497267222),(489,105565196378164),(490,441402797167362070),(491,9334921801040624099485),(492,1085494517078212766),(493,1040448625468580035),(494,954869236425367636),(496,15495828030699826749444),(497,9335137974922652352688),(498,8854977646166318661685),(499,109964048670777),(501,170428664864793),(502,1711436583984865309),(503,16107110441),(504,188022394495043),(506,441401147497340953),(508,123158725075040),(509,64382863973879465500647514),(510,16913399932),(513,16912810108),(515,8707921654269074694317),(516,1071986469458370715),(519,1013432526000758983),(522,4612149942521428516896),(523,11953868503918762827842),(524,1966248),(528,103366810428735940532076548),(530,116561924366530),(534,683372221236001323004608028690),(535,114856586948528149395120219),(536,837735507965968466),(537,1572921),(538,15436029976),(539,12027736546106405347394),(540,4612172461069388439602),(543,131949516423225),(544,596759038323724495300876173486),(546,230),(547,126457663250626),(549,563003285440045116),(551,188030716952634),(553,9445818463007362638025),(556,16107118649),(558,77380144799408472895103168),(559,206724293140568),(562,9298167918428433375284),(566,983064),(567,12080578612),(568,129206240960602),(571,881511234947517659560595226660),(572,14228062292),(573,508965588275208214),(575,14564360392),(576,15034163400),(577,112713566543962),(579,129206509461594),(580,113813078171738),(582,123709890928730),(583,1720485021704732793),(587,13422755912),(588,1053955576127045723),(590,16912449656),(591,1486237360290619461),(593,141304157438144),(594,141304157569248),(595,16107110512),(596,15704457322),(599,15034163412),(601,933484167994867997496744722540),(603,126035128790719469157810180),(604,139103322218586),(607,14228717657),(608,12885884992),(613,93090940984534540164202549),(614,983045),(615,15033368672),(616,30830375736082308503060484),(619,11275272232),(620,123159329726664),(623,1835097),(625,15034024025),(628,123157382635572),(629,16107601972),(631,864794494696226980),(632,1736793),(633,77380144799411771899814089),(634,16108011640),(637,8523328119890110873736),(639,1008927277105873092),(642,123710025097306),(646,864790092891226173),(647,12885884991),(652,8892393620048757399710),(657,1376369),(660,116561655300165),(661,1638489),(662,1966280),(668,15704457315),(669,1391662868097048601),(678,77380144799411771899805856),(680,8389091381),(681,37781330218940710731005988),(682,122059347935322),(687,22817710085),(691,138553498501209),(697,131954281152569),(699,37783027526589115368431666),(700,1008922878186299481),(701,53882177364027),(705,842272647731691668),(707,123710024704090),(708,139103053652058),(709,139103053717594),(710,37782326334113491792052260),(712,139103053258842),(713,121510330343514),(714,122609372217435),(723,122610379219034),(724,121510330736730),(725,122060556288090),(726,122060555894874),(729,12885631040),(732,13872960448710280937524),(768,9445602263833278414911),(770,4612172461069388365877),(782,81922005409845),(785,1157548814259364036),(789,1071985917353828522),(794,50033685151769),(807,229255355588658),(808,229255355711523),(811,126035128795223068785655858),(816,563010433809391707),(820,13423149177),(838,9445872503451561664681),(859,1013428677709832349),(866,72844901903755708244213923),(877,1711436585461522509),(884,3129391),(890,563016479579676728),(901,7158151941202839290006),(908,132507192058014),(914,1013423178809458849),(924,170428262187033),(925,227057272004687),(943,1153060607929000124),(951,131949516423257),(979,4612068861783069597721),(981,53881573220405),(982,210022493020323),(988,229256563884124),(989,4612231004565740724277),(990,3481957),(991,8892402623947866644649),(992,3547457),(993,1711436583582212125),(1002,3416427),(1005,233103042428978),(1006,72844901930781155104465056),(1014,3514649),(1017,3219739),(1020,3350811),(1021,227055728476210),(1024,15237857384424547246162),(1025,231453774987314),(1026,235302065684530),(1028,1085497268340842666),(1030,3252519),(1031,14905428604010761609250),(1032,3186987),(1037,3514711),(1042,3416373),(1043,3449141),(1047,1697923584133341206),(1049,3449143),(1051,210022157516902),(1052,14647093112288856678418),(1062,3383643),(1063,3514715),(1064,3416411),(1066,3252549),(1068,3187015),(1073,1558296054712672282),(1075,229254751731762),(1082,1711436585058967643),(1083,1071983718196175017),(1088,210562382970902),(1095,1711436585058869325),(1098,1711436585058607149),(1102,1693419986855043128),(1103,1139539913106489500),(1104,1711436583582310429),(1105,3416421),(1106,3449189),(1107,50033685151766),(1110,8523368656685273522371),(1111,3481963),(1112,1062978720179380399),(1115,1711436585461620827),(1117,68723839246356),(1118,8892159402078050238600),(1119,1071985916682657967),(1120,1540357529820397650),(1121,109964048670784),(1128,1720563080050130975),(1130,130857655943341),(1132,116556353404985),(1150,8892402629995650212009),(1156,1387139475112747028),(1160,1085496718316322982),(1164,103366643802266),(1179,3959881750),(1180,9298113881829974696000),(1182,1396161518982594598),(1194,1153054011731828909),(1196,95668787273893),(1200,15033376857),(1208,15034212527),(1212,4612231013362437890104),(1216,188022998605846),(1217,8892393616748611903657),(1220,12987070831177367224400),(1222,8892393620047616409758),(1224,68726725001276),(1228,1387177409069359140),(1234,170428262187046),(1236,1153060607593291963),(1311,188024609267737),(1335,116561655308372),(1336,131956428709984),(1339,206721071915096),(1345,1711436585125814325),(1346,1711436585461358645),(1347,25636487227),(1348,869299194237984922),(1349,139104127639708),(1350,3383607),(1351,3088695),(1352,11363577186163292930067),(1353,3959881753),(1358,72846082666534654589804701),(1361,396361851547672601),(1367,210021754814560),(1368,1396149973103820825),(1371,1008905279020638229),(1375,15436677241),(1376,1630371791967707210),(1377,1085496718316355754),(1378,1630365194897940522),(1379,1071985917487964323),(1384,210014304739375),(1386,1531273906991308805),(1393,3383679),(1394,1724947384007925813),(1395,3416405),(1396,25636118559),(1399,3514709),(1400,210564597612600),(1401,139101912703165),(1403,544757999817130445397331189810),(1405,8892199939422498898056),(1408,77380144655277889508679840),(1409,8892159405376853581960),(1411,3416445),(1412,3121529),(1413,139104395894977),(1420,3383358),(1421,25636511823),(1426,122608432963758),(1427,3449209),(1436,6863004042621630111892),(1438,139104396091548),(1439,9445872508949925273776),(1441,1724938037488025636),(1442,25636429903),(1445,1711436585126076501),(1448,1724947384008138837),(1449,3615931167705336840230),(1451,869297544769216676),(1453,3383639),(1456,3449175),(1457,56630755082319),(1458,1040442578087477443),(1459,3129409),(1460,3383361),(1461,8707921675710759395486),(1462,563010433809350718),(1466,3129403),(1467,68726725247041),(1468,1139539913442238657),(1472,1139516820946329748),(1473,1067474619869798548),(1478,16107503737),(1479,1153060607593291933),(1481,102266125508775),(1482,9445818460257039810735),(1483,1058449279075770522),(1484,1067481769648562348),(1489,109963646017594),(1490,72846082657525256110481568),(1491,1711436584052072501),(1500,107214464581781),(1504,481933544143765554),(1507,199019188805706),(1508,25637159098),(1509,14094897792715420532815),(1511,12544781314024360525844),(1515,8892371088304913244318),(1516,1324112719359836199),(1519,3129583),(1521,66527836250168),(1524,3129535),(1525,25636511851),(1530,3440705),(1533,188022394601497),(1540,1085482422651699358),(1541,66527030845493),(1543,1400688210837250107),(1547,1693419986049572889),(1549,132507192090782),(1554,93090424309049696622772249),(1556,66527634825269),(1557,441401147497431090),(1560,9445818464107142848717),(1563,116559507824724),(1564,1085496718316380336),(1566,3121262),(1570,1067474072261730452),(1575,104466155257917),(1578,3514721),(1583,1139516821349032106),(1586,68726725247035),(1587,131955623403609),(1590,15705358435),(1592,3449173),(1593,60153611234756722313895573175625154594),(1595,130857387474983),(1598,2547774),(1600,4362510361),(1604,139103053717676),(1607,3129375),(1608,1891580569482625053),(1609,15906611389),(1613,1071985916682657962),(1614,126458065264724),(1616,1153054010724966576),(1617,8892402623947866644656),(1622,1139543212648046780),(1623,15033704603),(1626,1058450378654703779),(1627,25636462695),(1629,4612231013361833705528),(1630,918840439607877786),(1633,1711436585126076507),(1639,66526158192662),(1641,3121495),(1643,123160269275287),(1644,1153054011731583152),(1655,1711436584387518493),(1657,1067474620675244219),(1658,132507057873052),(1659,122608164495519),(1661,188024609194009),(1662,16107864148),(1663,209465085984824),(1667,25636487215),(1669,1826967),(1676,11275280441),(1677,188022394503193),(1678,959372835851509917),(1679,206716306890808),(1681,1071985916682657955),(1691,102265856663610),(1692,1531270607113986073),(1693,229255087276082),(1694,188022998655001),(1695,98967321780276),(1703,13624737989),(1710,229255355785266),(1714,12886425663),(1716,105565734125631),(1717,15436415097),(1722,13624737991),(1729,123159530176595),(1730,68726725025852),(1744,210014305083451),(1749,231453775011890),(1750,128654940856372),(1752,1896063827138101270),(1756,25636511791),(1760,12544200349672429494291),(1763,12544348970109601751060),(1771,1261056277933662213),(1772,9445818463005819019437),(1778,9335115474518916210869),(1784,208915598319661),(1786,138549740404857),(1790,12765583798204147130397),(1795,229253677752355),(1796,231452701007907),(1799,77379554481080115716948124),(1801,1342104577746755623),(1802,104466155413658),(1803,127006881923183),(1804,3615931167705135464473),(1808,188022998482969),(1818,138554371817629),(1820,436899747094503449),(1826,130305551278274),(1832,1711436583985127484),(1837,12544200349672429731907),(1839,1720545485716340783),(1840,37783396461460141648576565),(1841,71938207566063035659657382),(1842,71939609532131683140452521),(1844,4464494904794943995929),(1846,869299194237984938),(1848,11363640236558076231700),(1849,242662847204281874212022796308),(1850,544989436686303282),(1852,188022394601503),(1853,12483723315),(1854,3246996286230944432153),(1857,3088443),(1858,66526359543864),(1859,846844687145115951786761797654),(1860,4464508427689594912790),(1864,9335137998563561709737),(1867,139104395993275),(1875,7748727318113728172134490251526210),(1876,1067465274222354596),(1877,112162871140533),(1878,918837140670292132),(1881,9445818464107209695401),(1885,53882177175602),(1894,68726725025851),(1899,68726859587676),(1901,495449840583950386),(1903,8523224523902394065032),(1906,864788446912536744),(1908,3121217),(1909,170428262039574),(1915,126455917781044),(1917,8892402629996791210153),(1921,1711436585126027349),(1932,123709890928812),(1933,8302025742198999892116),(1935,66524614688793),(1937,131954281152575),(1942,1085494517682479270),(1944,139104395993269),(1949,112163139592379),(1952,1153060609002799285),(1957,3440702),(1959,112163139592373),(1960,1693419986049474585),(1961,115465402717924725004705853),(1963,1067459227311104173),(1965,8892393622246639657129),(1971,923348437818695816),(1980,138554572243065),(1982,15034122329),(1990,131955623329875),(1999,138554573144173),(2003,1711499815500619836),(2006,131953878573114),(2008,128655343509562),(2011,153937533927429),(2014,116561655308377),(2017,918837140468826260),(2020,13893099706),(2023,12482723863),(2024,121508182917277),(2025,138552693194835),(2029,1396254435030564926),(2036,1135012671696896063),(2038,138550948364351),(2045,72846082657525255842046111),(2051,138553901154425),(2058,210022828556400),(2066,1387207645035118597),(2077,210022828916922),(2081,210022828949690),(2084,864793395117137981),(2098,9298212978621948969053),(2103,842268249215500451),(2104,210022828949734),(2106,105564391546937),(2115,138554169589859),(2132,68626060489171489230713972227800547356),(2143,918838790139060378),(2145,8265096218102433816648),(2149,8744815148463807750298),(2158,208915598417965),(2172,72846082535912671397879968),(2174,208915598368813),(2176,208915598680141),(2177,72846082585455016682102953),(2185,1860040527677186101),(2188,72846082535912671397879965),(2189,10182981076687983411221),(2192,1058448727910678691),(2217,1080980466922553433),(2226,188572821504050),(2230,99517682000020),(2238,170437120532505),(2244,29622077177831479294066738)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2473926 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214429981f910c5 0x47e0b0846c8027 0x2832005c00b02b5 0x2b9c009415b96ce) (w 0x172419c40138a2a 0x1d3472d800282f7 0x2d141f980ca8007 0x5ec298859f0dd2)) (q (w 0x214457182db18aa 0x231c467823915ce 0x16dc065c5151192 0x7963488572834f) (w 0x2cf47e8813d02a9 0x4f67a083790116 0x169205cc0b91ce1 0x23c62241038206))) (q (q (w 0x1d7c12a80d515e6 0x17bc4d48b7902ea 0x362047c00b0f2a 0x106206aca050746) (w 0x36600587950d1a 0x55621481cd1c2d 0x146c5e08b531db6 0x296450286430746)) (q (w 0x3643488e7b02fa 0x1e542f789a916f2 0x35206cc08f0016 0x3640f340d5887e) (w 0x1e54042808a81b3 0x2162fa800b0372 0x2c6f280431719 0x21434880d48117)))) (q (q (q (w 0x6e406c808b0972 0x2fc4e140858016 0x2962045c6431ce6 0x27c4151808b0372) (w 0x3640058a351f1a 0x216348808502fa 0x279a045c1b90015 0x2140f340d58a26)) (q (w 0x294c1518d3a810b 0xc443ba40d993e2 0x157400587950ebe 0x21434891530bde) (w 0x1a67428068810b 0xcfc03583db021d 0x348c18a889f18be 0x79c035c00b06e6))) (q (q (w 0x1dfc3c186fb072a 0x1d5c4638ae30a5a 0x10a470b410f82fa 0x41c40aa877e8373) (w 0x270c06f80791a36 0x2d6c5468ae30d22 0x43c2758757118e 0x6c40f3410f82fa)) (q (w 0x2c08780c31912 0x2b8c0348aae821f 0x5f43ab88c716b6 0x202034c10f010a) (w 0x2c81d81b10bee 0x2c0d884448417 0x82c22c8af0841f 0x3a1a034c10f00d2))))) (q (q (q (q (w 0x2d6c5468e851f9e 0x4052105c757118e 0x1d5c4638ae30d22 0x162c087820f02fa) (w 0x1a604283c300d2 0x121c35c80eb18bd 0xdcc3bd889f0516 0x87c0b2410f8016)) (q (w 0x16442c48a8b00ca 0x113a0b2c10f0016 0x2d6c107cae316ea 0x2d5c00e8b80843f) (w 0x5ba11bc00b0706 0x91e009877f0fe6 0x29c42db82390196 0x1d5c4638ae31192))) (q (q (w 0x372065cf7d02fa 0x32c0b240dd879a 0x214005831d07ba 0x231a065c69f00d2) (w 0x5f410fc757043e 0x1a40428f7d0196 0x8ec19a81728197 0x397c7348c2502f2)) (q (w 0x2fac4e089ef0546 0x5f400583b90ec6 0x1c1c138417381a2 0x30940bc877f0476) (w 0x397c05f8e6901b6 0x29644f889c30546 0x29c4068817d02e6 0x2b9c005831d07ba)))) (q (q (q (w 0x2a3457188c9104a 0x1d5c4678c55118e 0x1a40428f7d02fa 0x2b8c06590430196) (w 0x3df40be8757118e 0x6c2065c08500d2 0x23ac0f38c71179e 0x59428a800b0f06)) (q (w 0x2cc09c8a89072a 0x3df41ee82371702 0x32c187808500d2 0xbec74240b38016) (w 0x3df434889c3140a 0x1a6059808500d2 0x43a042ca3f1379 0x16dc40040b38b16))) (q (q (w 0x323c12340cb8a2a 0x1a420c410f8b6e 0x199c15c80ce80d3 0x2b8c54683c1020e) (w 0x146c46488c701b2 0x5f44b0806f0eae 0x1614234406f93e2 0x2d40de82c081b3)) (q (w 0x1a3205ac1eb01de 0x3aca09cc00b0f2a 0x2c3c987110dc6 0x5e607583e882e7) (w 0x1bbc59e80a9171d 0x21dc60440a982ea 0x2c2c00541758e8a 0x13c428983d083d7)))))) (q (q (q (q (q (w 0x11b406f82a308f2 0x146c4d480c4846f 0xec11b808f0bde 0x11bc3ca808b0a72) (w 0x22e03481390016 0x2dd40a0810f02c9 0x129c43f8b6111d6 0x3df40348479099e)) (q (w 0x22c0348479023e 0xe8c0358140811f 0x16c45386fb072a 0xeac49b814080b7) (w 0x37c02d858b0166 0x23c00584df08da 0x16e29680690116 0x129c23d80df08d9))) (q (q (w 0x1ae0348479099e 0xeac0ce807908dd 0x147c2c584d10362 0x37c5fd8d3d1a36) (w 0x133400584df08da 0x2f1c35784cf0cce 0x23a44198b610faa 0x129c01d8beb11d6)) (q (w 0x12a429c806b0892 0x22c296805b0012 0x8dc237405b80d2 0x16e02d81e680d7) (w 0x16a045c3a31cf9 0x4f4035408f83d6 0x1e4c382806b818a 0x16c00580670952)))) (q (q (q (w 0x1aa059c4790a26 0x16c00580670f26 0x3c2035c4790a26 0x10c236846f07ea) (w 0x3df403586fb1d66 0x2c2668793099e 0xbf423c851300b6 0x34e423640438166)) (q (w 0x11bc151880515de 0x10c1e381390a52 0x11e428980b305fa 0x16c0338539011e) (w 0xf1c55f40438016 0x2c3c980a880d7 0x2a63428042811f 0x1e4c59f8af3070d))) (q (q (w 0x592059c00b053a 0x3a1468f8a01034e 0x158c34f8727148e 0x5cc0058b0b1462) (w 0x5f4054806b00b6 0x2c02d830902e6 0x2cc1a5406b8086 0xf5c1f1815f167a)) (q (w 0xe0c1878b0105e6 0x2a6005829d0f26 0x10c4b08ab71ce5 0x2a44f582a302fa) (w 0x2ce524864300b6 0x280a078c08f00b5 0x190c00c410f9d0a 0x39ec035851b021e))))) (q (q (q (q (w 0x5f4021896101e2 0xcaa00cc05b0152 0x231c37480130fe6 0x347c11c8af11192) (w 0x1ac05940138b6e 0x2c2c1ee80f10a36 0x4c005801900b6 0x6418e8b0b07ba)) (q (w 0x2584054817d01e2 0x66021805b0016 0x2302021c8311349 0x3f3a054cc6d22ca) (w 0x14ac1ea88670086 0x10e73d817d0a36 0x3ec4321808b1381 0xfa2045ce7b02fa))) (q (q (w 0x3a441ca850915e6 0x1bec0b581891db6 0x10a40e6868107b2 0x2a40458c2b0086) (w 0x14ac14e87931cf6 0x16c0058019078e 0x3cc4078851b00d6 0x6474b805b0032)) (q (w 0x10e20c801980b6 0x27844fd82890025 0x4e4b08019004a 0x12a02dc01903a1) (w 0x8e432880a108ea 0x145400288630b3e 0x1ba446488510b6e 0x231c571877f0e0e)))) (q (q (q (w 0x34400c8c370eae 0x69c519400582fa 0x1d5c0348727000a 0x4c1b98cad02fa) (w 0x16c4b080690016 0x2c5858069011e 0x1fe442e400580d2 0x7c73c843703f2)) (q (w 0x14cc2cf85a108e6 0x1034577881b109e 0x145434d9189100a 0x135c34482a30b6e) (w 0xc7423c846f0032 0x12a429c84cf011e 0x37040164013800a 0x2bbc0e7835306a2))) (q (q (w 0x20144018b530322 0xa8c2db85152312 0x4c0a0808f0746 0x5f425485390832) (w 0x133c00c84d7099a 0x4e002847908de 0x4c00fc0670831 0x3df400280190016)) (q (w 0x140f58418800b 0x1e4c09e40058032 0x15ea009c00b0612 0x27644e889cb0c86) (w 0xc2404780190d32 0x2c00280690026 0x6cc0e781a48097 0x11d408080ff002a))))))) (q (q (q (q (q (q (w 0x37f4023859f0b42 0x1c24383888d047e 0x50406288030fb6 0x4c2db8515007a) (w 0x135c2668005011e 0x12c23c84cf0032 0x14e425480190832 0x64005801f0096)) (q (w 0x2c2c03440058096 0x2c2c00240138016 0x1600c84190016 0x562be80bf1ce5) (w 0x190c1518515135e 0x1a644ec89c913a2 0x7e047801902fa 0x444c4118c2508d9))) (q (q (w 0x1412181bb054a 0x11e28a801909ae 0x135c023830308d9 0x23c23c846f0032) (w 0x35aa00fc01f0a72 0x2c0338019047a 0x2c0028795003e 0x14ec612400b8086)) (q (w 0x4e009800a803f 0x4c26b81eb07dd 0x1479880190016 0xaa401640058086) (w 0x2e00a80bd054e 0x832009c0051be9 0x6608b81d31c2a 0x2a8c021c73b033d)))) (q (q (q (w 0x279c4d880d521ba 0x2c1c4fa89e313de 0x3edc4638ae31192 0x4243ab88cf0fda) (w 0x1ac2023c00509e2 0x1a5c11a804b89a2 0xabc15687d506d2 0x39d474488c90556)) (q (w 0x2f41dc8cbb0eae 0x11c11080df0dea 0x27bc4f389b101aa 0x13c44fa89071b5a) (w 0x52023c00502fa 0x421c4e38fd30546 0x132c0054015800a 0x2fc48482750a6a))) (q (q (w 0x1d5c464882515ce 0x2c61489c08017 0x2c1c02a85d30176 0x1d5c1b283671192) (w 0x8840be8cbb01a2 0x2e0be84f1002a 0x27ec64083dd031d 0x1b3434c89d11cc2)) (q (w 0x2c51989b91472 0x140be84f1008e 0x26c406f8cce8017 0x28aa00ac17d13ce) (w 0x1a6434b89df0f7e 0x20bc53b4047800a 0x271c06f8047051a 0x3d2023c00509e2))))) (q (q (q (q (w 0x8340c58a9d0392 0x30c44aa829500ca 0x1e74388850b1946 0x1bd42108c0a80b7) (w 0x2c1c5ad87c31be2 0x3443ab88c9118e 0x1c440be84f1008e 0x2e00a86670016)) (q (w 0x2444fd83dd186d 0x1d5c50680479192 0x2c4dc8a391902 0x140be84f1002a) (w 0x5629c82368017 0x7c24b85c100b5 0xa8c24e81bb0d36 0xdc40bc401f800a))) (q (q (w 0x19c3d3814080cf 0x33d429485030316 0xa7475987bf0e8a 0x54388801f09ae) (w 0x11b409784c10f3a 0x2c24e846f08f2 0x2aa005c00502fa 0x1a5c4db4015800a)) (q (w 0x16ac2388262803f 0x242428b82a080d3 0x20940198867111e 0x100a035c2a3160e) (w 0x234414b408b800a 0x1d5c4638b5b15c6 0x2865fa8a0c811f 0x12ca054c35f1b09)))) (q (q (q (w 0x33d437d8c1b030a 0x260c14e87bf0d8e 0x2c77b40b38f3a 0x3160029006817b) (w 0x2cc636806b14a1 0x284c464836506ce 0xa8c45d8f511cd2 0x1a144df8923017e)) (q (w 0x2c0be80c51ad6 0x1ae0058abf017a 0x2f60888cf5057d 0x1ae005806b1939) (w 0xd9c2ea80c104d1 0x1ac151846e817f 0x3bc37481528183 0x21fc43988d100a2))) (q (q (w 0x2d8c47588670ff6 0x19042668dab0a26 0x1424e80bf05fa 0x1ac005847908de) (w 0x149c3b640bf8182 0x1ef43fd88dd0cca 0xaf44148823104e 0x2fc3708365037a)) (q (w 0x11e4237849d0182 0x2c03582fd0c82 0x2e278817d000a 0xeec00280e913e9) (w 0x144fa89eb113a 0x2e2035c00b0546 0x1d5a028c64500a2 0x232441290250292)))))) (q (q (q (q (q (w 0x44a035c06b0eae 0x191c02840b98e22 0x3df403540518e92 0x11c3ab406b8016) (w 0x2840028a3913ce 0x3df40358757164e 0x232023c17d0016 0x145718c8f1266)) (q (w 0x1463a5805080d7 0x127426785cb1c71 0x11e4237846d000a 0x1272005c0470016) (w 0x11e00284cf0896 0x3de2046c00b09d5 0x14460540a1800a 0x2c1c57380a11be2))) (q (q (w 0x2c3ab88c9104a 0x2fe00283fc80a3 0x319a028c0510119 0x33f40be80510016) (w 0x1b6c07740518016 0x1954548408d9be2 0x144c15188670666 0x1f0c6f886db0176)) (q (w 0x12742668b07104a 0x23419840c1800a 0x1424e84cd0f86 0x54c32a8170811b) (w 0xa8c6478db91006 0x209c26685131636 0x304474808d11ba 0x14423c846f094e)))) (q (q (q (w 0x5a005c17d0016 0x1c640c68ca3052a 0x1462c28ffb009a 0x1c440898b7513c1) (w 0x2b8c4fa86c70442 0x1d5a046c00513e2 0x194c27480c1825a 0x1b7c3888efb13d6)) (q (w 0x241c4fa86c70442 0x19a062c0051a7e 0x1efa033c5030316 0x119406ac0a503ae) (w 0xa7a074c0050b6a 0x3c63b388dd164e 0x1a5c4f289b101d2 0x34fc4fa800b018a))) (q (q (w 0x3c7c4d840c5800a 0x27c406280e987a6 0x260c46385b8818b 0x1a5c4f286c7011a) (w 0x8d41b4408d93e2 0x199207fca870d5e 0x2ec11d82350346 0x36b407f830b10a6)) (q (w 0x241c005852513de 0x1ba426a80ce81ff 0x3fc34f8d1b17c6 0x1f545718b5b191e) (w 0x32ec46488c71146 0x13a42e785d10eae 0x2c2da80d513d6 0x26c41dc89f50cce))))) (q (q (q (q (w 0x3c400289f113ca 0x27d434b89b1011a 0x34fc06280e9000a 0x142c06c408d8d22) (w 0x142c6ec8f18818b 0x275206cc79d00a2 0x240c06c89610182 0x1a6433486530dbe)) (q (w 0x1436384030832 0x66c4e640c18016 0x23406086990ca6 0x328c5718bde8183) (w 0x3c643b3829b11ae 0x2372074c0510b6a 0x3c64ea8cc30646 0x235c5718b671399))) (q (q (w 0x3a407fc9cd1506 0x106434c866901e2 0x23400580c10116 0x16600280588183) (w 0x28ac02c8bdf0f7d 0x231c5718b5b0d2e 0x1660028a610182 0x1d5c074c571138d)) (q (w 0x1e0a02cc00500b2 0x231c0028ae3051a 0x1d5c00280e881e3 0x3bea02cc05901e2) (w 0x3a636382210e22 0x41c46886e9019d 0x2d6c571851b0efe 0x406333876f01e3)))) (q (q (q (w 0x62c77d8cf51449 0x1dfc1f486fb0616 0x323c0a984c901d6 0x2bc07780bb0572) (w 0x17141a380d51226 0x3a43b387690b6a 0xfb4005829d0f3a 0x23246ae8100820f)) (q (w 0x1a5c08382a3118e 0x37c44638a8d15c6 0x88a080c8c9160e 0x2c1c66185bb0d8e) (w 0x31544638ae31192 0x2d6c4b08085119e 0x41e080829d118e 0x41c525887500dd))) (q (q (w 0x232458380c10202 0x40a037c059011a 0x1c3c28d809d09a6 0x1ba45e487ad00e2) (w 0x46c45987f70efe 0x199c11086df020a 0x2a0c2d980f080e3 0x142c2c288ad00e2)) (q (w 0x37c41f68ae30cce 0x2765fa8a0a80e3 0x1c401482e9121d 0x5640ea40298d9a) (w 0x1c428d877f0f06 0x1d9c48785b30b8a 0x2d6c57180291506 0x1a5c04e8df107da)))))))) (q (q (q (q (q (q (q (w 0x21444128b070016 0x3c8c7a540298122 0x25844c4804880e3 0x27626c86bc8093) (w 0x1c4439e84ed0091 0x128c1d2842f0d8e 0x315403780710052 0x233c5938b0715c6)) (q (w 0x16404688c9118e 0x3542954029800a 0x1be3b385b50093 0x324c3c081890c01) (w 0x260c06a86fb0e32 0x14ac3ce829d0f7e 0x1be03788d715c6 0x33647328f3b0881))) (q (q (w 0x2b0435886fb040e 0x1c6321879d053a 0x51400580e900dd 0x16406089610eae) (w 0x20e2037c0290eae 0xb1407982a901da 0xfb41e58385057a 0x2da446b88451046)) (q (w 0x1b7c32f82910506 0x149436382210dc2 0x1d5c2d9835f0016 0x164046802900de) (w 0x23428585b30152 0x1bc014875700b2 0x3b632987aa8183 0x282c28d835f1b0a)))) (q (q (q (w 0x1a5c02c808d0182 0x3b44c840c180de 0x285c1af851b1e46 0x1bc02c808d0182) (w 0xa6014875712c2 0x2c24680510cd1 0x44c45880e480b3 0xa402c841880df)) (q (w 0x1c440898d3680b3 0xc5a060c6c70442 0x1dc079885507e2 0x219a072c1350956) (w 0x6d432a82b7077e 0x1d243228ea681db 0x2ec42c80ed0cca 0x240c4ea80e52202))) (q (q (w 0x2d6c57188a30d32 0x37c44678c55118e 0x2c1c3b48767026a 0x1a5c4b087571192) (w 0x149404580c10203 0xa404686670016 0x9620c8059004a 0x166363806f0441)) (q (w 0x30636380b90441 0x123453080d50155 0x1462055c0050016 0x4a4512818b19ea) (w 0x2ac41ca807107d2 0xd1c03b84a1136e 0x37c43b38769015e 0x231c58387d5151a))))) (q (q (q (q (w 0x1e7414e86131192 0x1d5a038c2a31226 0x1a5c03880af8a56 0x3a424680d50a4a) (w 0x2c2038c0ab0016 0x19943588707036a 0x1be2058c6431582 0x2c452c806f1eae)) (q (w 0x12ac4e18ab1072a 0x323c03b849b0942 0x1643b387690546 0x2b8c5468df1140a) (w 0x228c58387d50122 0x14940a288c9118e 0x2ac005848d0c26 0x16600280711256))) (q (q (w 0x271c15d81431a35 0x2d6c3bf86fb000a 0x1d5c4638ae3151a 0xa4012805912c2) (w 0x82c3bf406f811a 0x231c57180c11cf6 0xc2038c9610eae 0x32413188bf02d2)) (q (w 0x32d400d86810222 0x73438880b919ea 0xe5405882e11492 0x2c4de8ab101be) (w 0x12ac1fc82a313fe 0x149403b8c8f0942 0x1f5445180d10016 0x37c44638a8d15c6)))) (q (q (q (w 0x1da41a387670b6a 0x2324583809100e2 0x2ae02c89610eae 0x4943bf84d51c41) (w 0x2ec64782b904a2 0x1da41b380ab2202 0x2d6c62a8df100e2 0x233c5838ae3151a)) (q (w 0x1d5c06888c9118e 0x1c602c83b912c2 0x6dc09284d51a35 0x1e0c37480bb0782) (w 0x31546488df12202 0x2c9c5838ae316b6 0x2f8c46488c7119e 0x24ac1dc89610eae))) (q (q (w 0x16403780711496 0x960128029011a 0x22c404c80f504c5 0x16638882c306d6) (w 0x9743a082731dc9 0x1be38886bf0a16 0x1c636382210cd2 0x22c038869901fd)) (q (w 0x9b40c94071811a 0x1c4435f89550e7e 0x40436382210157 0x149403884a30116) (w 0x2c014808d0cce 0x1c620c8005004a 0x2a34002828d1fb5 0x271c2b88757118e)))))) (q (q (q (q (q (w 0x16b2058c025000a 0x2e6246863702ba 0x5c3638f5b0441 0x2e42c385051322) (w 0x3462c2850b1aca 0x1da446b8ae3091d 0x353c57b40d58442 0x54207fc48d0b56)) (q (w 0x80400b41018526 0x3fc2c385051322 0x3543888d651cf6 0x2c046904901a2) (w 0x80c22b862281a3 0xa4c43b8b950632 0x2e4282801703be 0x74c38c85850a16))) (q (q (w 0x282a06ac00b091a 0x8840f980a90ada 0x5c5eb88be8153 0x33d414584871aea) (w 0x1c6406a80a900b2 0x23424680d103a6 0x3b405d40598016 0x39488086430cca)) (q (w 0xd9c4878a11142a 0x88402a8cbb1506 0x31544638b5b1146 0x23245838df1119e) (w 0xc2054c9610eae 0x164c2d680c919ae 0x114c19784090132 0x432a04cc01b0e22)))) (q (q (q (w 0x164c1458111068e 0x2643638cf51976 0x231c5718bc90152 0x149422489610eae) (w 0x27604e873c8153 0x128c054896103e5 0x23400580b100b2 0x1403880250052)) (q (w 0x3e9c0f688d680b3 0x2340128a1706be 0x3c6a038c00514c2 0x1c400d81af0c3a) (w 0x9450b8a61011a 0x140058029091a 0x1c61618b6a8053 0x1eea014c0290a59))) (q (q (w 0x285c1af896104a6 0xa40028a4b14c2 0x1a44012808d00b2 0x1c640c4810a804b) (w 0x3c6412a824f0e8a 0x1614285805101b2 0x1460128d6a8053 0x2ec1c0881118e5)) (q (w 0x1efc7fd8c1a80b3 0x94803408d8b0a 0x171402c40a9800a 0x37c402a83ed0552) (w 0x1f540488e0710ce 0x328a02cc221160e 0x23a43bf8abf0df6 0x166636851b00b2))))) (q (q (q (q (w 0x328c25086fb1581 0x1543b48abf00ee 0x184c58387d51be2 0x27c3ab40778442) (w 0x1ba402c409f804a 0x2324463807715c6 0x248c4f68a51013e 0x2a4012800b0a4a)) (q (w 0x1663428051053a 0x139c71a8bb9088d 0x1efc4c184610a8a 0x1400585850a16) (w 0x2afc059809e80ef 0x2a4012805900a2 0x197c4cc40518d0a 0x284c5838a83104a))) (q (q (w 0x20da02cc02513da 0x144054805911d2 0x940f38685004a 0x2b8c46890a880a3) (w 0x1d94332405996b6 0x1a5c1c784171796 0xefc0da8001057a 0x1643a4874d0a3a)) (q (w 0x1ba407980bb10aa 0x315464891011be2 0x228c583882515c6 0x232446388cf164e) (w 0x248c52389610eae 0x94005852513da 0x6054872700a2 0x1462d486e505b1)))) (q (q (q (w 0x940f386850001 0x14405e8cbc8003 0x941a28022804b 0x17c4334059817a) (w 0x171407984750b2e 0xfb402a88950d5a 0x17e1108b070faa 0xc9c04fc6e105d5)) (q (w 0x1450440a995c6 0x2ce00286f68163 0x271a064c0051471 0x1450d40d1800a) (w 0x396002849c81ab 0x1292079c0050945 0x1471a40ff800a 0x41e0028fe88207))) (q (q (w 0x3e7a084c0051fd9 0x14832410b800a 0x44e0029086821f 0x24e2094c0050acd) (w 0x14146412d800a 0xd60028034825f 0x5da09cc00504f1 0x14003413d800a)) (q (w 0x50e0028324800f 0x1682002c00504f5 0x51642682db02ae 0x54c44b802f0c35) (w 0x2d1437483550152 0x27c2dd86df0dc2 0xd0433689a4813f 0x492054c0911062))))))) (q (q (q (q (q (q (w 0x398a0a4c30b1a0e 0x77c38e83ad044a 0x9420a809e82a7 0x2d143748125005e) (w 0x1b7c37080bb0e4e 0x330c2da8058805f 0x146c302409f8ece 0x1e0c1ca80250b76)) (q (w 0x49604f88d715c6 0x11bc0abc55101c9 0x1dac1ca8c4e82b3 0x213c47488e10f06) (w 0x1af4235859f10a2 0x1c442dd851b0812 0x39436380090182 0x16ec28d814482bb))) (q (q (w 0x2b8c3c18395004a 0x1c9c34f809f11ae 0x51605480e4813f 0xd9c2e882a30b19) (w 0xbe3c18395005e 0x146c88d917d0049 0x1f8c15188670582 0x20cc5838cef0236)) (q (w 0xbc47588e9104e 0x49437086df0cbe 0x133c07284cd0a4a 0x960a281410c82) (w 0x15c076885708ed 0xd46f88ac10176 0x17444528b070faa 0x3b5c47588e90b9e)))) (q (q (q (w 0x24254800f196e 0xbf43208687004a 0x133c07284cd0a4a 0x13346478052801f) (w 0x11bc0ae809f0952 0x133c33381590282 0x963bf800b01ca 0x1ac488d8e13079d)) (q (w 0xaf424f836506ce 0x6040da89090cca 0x147c3ef88651032 0x4ac08e80750a3a) (w 0x323c40185770292 0x229441388af0546 0x1c1c01288dd11be 0x133429286e90efe))) (q (q (w 0x57404f85390952 0x3c33381590282 0x2c07284cf08de 0x113468d40258002) (w 0xb0488d84170ad6 0x199415188670c9e 0x2ec42b87e301da 0x440467780570236)) (q (w 0x2d8458380351be2 0x23ac47488a5104e 0x27c2548539004a 0x199c0ac814102ba) (w 0x13340058525001e 0x4267846f01ca 0x440467780ee801f 0x33cc04140259be2))))) (q (q (q (q (w 0x326c1cb801b0d72 0x16ec0a1402f8df6 0x14e07284a70dae 0x1dfc3d68395005d) (w 0x2b1c041402f8f06 0x33dc3078277090e 0x1d9c1a385b501ba 0xbc4748b070ed2)) (q (w 0x133c0a980530036 0x13d407284a70dae 0x215c0768304805f 0xd46f880570176) (w 0x23a428e88a5160e 0xf941f085cf0ba2 0x12a429c800517d6 0x55c0a082a3005e))) (q (q (w 0x106429686d70d26 0x2c292800f094e 0x133c23780e5099a 0x1c4404e40058002) (w 0x10b2017c099001f 0xaf416280950552 0x46c32f881d0fc6 0x44046778769004a)) (q (w 0x209c58387c11be2 0x1cc47588e911e2 0x133429282fd0d12 0x143426084cf08de) (w 0x1ca012c72701ca 0xba029c001000a 0x50425486c70b76 0x24401a8769174e)))) (q (q (q (w 0x9402988e9160e 0x1304267846f0016 0x3cc00080e50a1a 0x3ba45424025800a) (w 0x11bc0728025094e 0x1600080050982 0x33d2012c48d00b1 0xa74759874500ce)) (q (w 0x22fa017c7110f3a 0xac413b801701d6 0x3d5a029c48d03a6 0x141420f806501d6) (w 0x13cc4c180770316 0x19e005848d014a 0xe8c4188ab108d9 0x1ce15180e50122))) (q (q (w 0x9240758e65002d 0x33643a280b30a06 0x5040e987190a32 0x1234237829d00e6) (w 0x1ce00080050016 0x244418873908d9 0x1de00080e508de 0x10e2041cc8108d9)) (q (w 0x394012808d0b6a 0xc7a012c9830d8e 0x12a4033805f80be 0x1e743df86fb004a) (w 0x1a2426b8641099a 0x140058687092e 0xbf405481410546 0x9600080e508de)))))) (q (q (q (q (q (w 0x19b432f8ae50f01 0x1304287822d0aa6 0x11bc07282a3004a 0x3f2012c00105fa) (w 0x19e3ce84d70052 0x37c2da804907a9 0x14e4039846d0872 0xa8c03b8141005e)) (q (w 0x2c3ce806701d2 0x14000846f01ca 0xbc04184c0805f 0x96012800108de) (w 0xbe04888310e71 0x1262c985a900c9 0x1ce08885930341 0x2f42aa848704cd))) (q (q (w 0x33c17c823280ef 0x1ba411c8bcb1bae 0x2b8c59380390efe 0x233c62a87ed118e) (w 0x17143b340398b76 0x11e2013c0270176 0x77c45e4047808e 0x2365a8877e8107)) (q (w 0x24607082ff0255 0x9204ac4d10b3d 0x2660f3802582fa 0x2760e982b1002d) (w 0x28ba000c17d0001 0x29666187670b82 0x5ba054c19703b1 0x28fc4e140cf81de)))) (q (q (q (w 0x2b140ce81ca81c3 0x193c12280790a3e 0x23a441988030faa 0x37c3bf82a311d6) (w 0x14c254803b0a72 0xbc0a086950cce 0x1404c846f08da 0x39401284a70016)) (q (w 0x238a002c001099a 0xd940de82070482 0xe540778c9b1be2 0x2e36b87830662) (w 0x382406d86450121 0x23ac4198b611006 0x1c0c380872b0016 0x199c26680e50df6))) (q (q (w 0x2e28d82a30d26 0x91403c80b501ad 0x23ac41388331006 0x171c2e2800b0efe) (w 0x1a540a180df0a36 0xbc0a082a30dae 0x129c04c846f08da 0x426680e5004a)) (q (w 0x14e402f400b800a 0x1400584a90076 0x423784cd01ca 0x2662002c17d004a) (w 0x4ac406822d0152 0x2b8c5748b1b15a2 0x2a1446e88d7104e 0x39404c86670d2a))))) (q (q (q (q (w 0x129c00284c108de 0xad4000c001004a 0x2e2dd8232800b 0x71c0e18f190501) (w 0xb346e340258002 0x96a017c0051ca2 0x1ce2029c0010b0a 0x26fa02fc29f151e)) (q (w 0x1a1450083a31e3e 0x2e002800a80f3 0x24626383fb0a95 0x26ca04cc55f122d) (w 0x2c1c05240a98ae2 0x31dc49e40a59192 0x2fec68d86fb0852 0x2d6c5ba89b30efe))) (q (q (w 0x1d5c4638ae3151a 0x1d5a05ac07912c2 0x1fc4c140a5814a 0xda014c0010052) (w 0x97436387670b82 0x1e74014871100b6 0x1efc0eb90f8806f 0x161c2a640d78002)) (q (w 0x13ea06dc79d0312 0xa6c03280170986 0x14646518103052a 0x8c451940ed8e32) (w 0x53406d85c10b8a 0x13469b835701da 0x16d409a834701ae 0x3edc11080551976)))) (q (q (q (w 0x2b8c01b88cf0fda 0x1d5c4648b07118e 0x2d43ce802909e2 0x61c2ca403780f2) (w 0x142c2798e0f0c7e 0x87404940ef8b0a 0x7740e181af035a 0x2e0c14841038002)) (q (w 0x14c03e8f1922da 0x142c2c288ad0206 0x9240a841038002 0x77438c81ad0532) (w 0x14c2c380250266 0x161424680b90d6e 0x5a08dc0010a16 0x16ca08ec71911fa))) (q (q (w 0x2c1c3ab80a901ee 0xdc47588e9164e 0x24c22b81c08153 0x77410d81af0a86) (w 0x142c2c288ad00a6 0x2a43c140f78002 0xdc6b281030442 0x1ba054c079016a)) (q (w 0x42c286b719ea 0x93412584ee824b 0x161c126898c8257 0x2e420f84ef1d52) (w 0x150c09981c50636 0x161424686b700a6 0x264205cc0010a16 0x22b40494143868e))))))))) (q (q (q (q (q (q (q (q (w 0x4ac000850b0b0a 0x19ec3a040938002 0x314022841f0126 0xdc054850b009a) (w 0x2ca022c079016a 0xc6c062841f0082 0x2a40928045009a 0x401b80b500f2)) (q (w 0xbbc0868064806f 0x1c4416186bd023a 0x10610682910532 0xde01b84f1043d) (w 0x11603185a901c5 0x31a031c0371f59 0x17c4e14093838e 0xde01b80630d22))) (q (q (w 0x4388807f0721 0x18e388839080bf 0x2e4c5618471018d 0x1b9c0278afb1dbe) (w 0xc3c14e8c3900c6 0x19a4000803700f2 0x2ce45c940a9806e 0x86c488807d03be)) (q (w 0x1af435f836b1aea 0x2442059c0010e22 0x391431583ff1726 0x1b9c06685930a96) (w 0x438880b319ea 0xa4431885ac8167 0x5c14c8955022a 0x86c48881df1726)))) (q (q (q (w 0x1af435f836b1aea 0x6a205ac7110586 0x1e401b80b31f7a 0x14b401b86690152) (w 0x17c33440a9806e 0x19a2059c03700f2 0x31e03c803700c6 0x19a400091190149)) (q (w 0x33d47a780b31f7a 0xdc06386c70dca 0xdc29680010152 0x2c6446380ae8153) (w 0x2a4057c0371aca 0x2ce07888c68153 0x2a3401b89a51745 0x1e742718757118e))) (q (q (w 0x1fc57d827d039a 0xdc0278079061e 0x8843b483470002 0xdc2958cff0152) (w 0x31c01b8668818f 0x38e7e48204818f 0x43e4179804f0312 0x45634b90c2821b)) (q (w 0x36c179804f01c5 0x1542da81150f3a 0x32ec4648347160e 0x88401b8fbd0eae) (w 0x1e418780c70152 0x12fc65d40e38002 0x15e4052412b868e 0xdc095810c814b))))) (q (q (q (q (w 0x43ce8079061e 0x88401b80e3014a 0xdc33480c70152 0xde01b852d015e) (w 0x3a12047c513011d 0x260c06c40a58252 0xdc0588079014a 0xa63ce80288153)) (q (w 0x1e4054807f0025 0xdc00a8001006e 0x1ae03588c68027 0x4ea054c7090f01) (w 0xdc00980c90212 0x2be08d80b88027 0x4c0588079014a 0x3a0c68f40c7806e))) (q (q (w 0xdc05880c70192 0x44c0818124818f 0x1e405282ab1d76 0xdc00981070162) (w 0x4ec0644079818e 0xdc009810700f2 0xdc0508037002a 0xde17d84348027)) (q (w 0x1c9203cc2fb1379 0x440c87c8fc904fe 0x4a050c0011e9e 0x141407a4037806e) (w 0x27541dd89d0814b 0x77436240b1939a 0xbec06840c78002 0x1c5c27e874081b3)))) (q (q (q (w 0x19842d4809081c7 0x141c20f87410df6 0xa1411080810002 0x4063829d00fe) (w 0x3d638580008123 0x41e23387371011 0x1afc212873708d1 0x61458081070876)) (q (w 0x6345c9801700ca 0x3d3c57d80831606 0x41e000829d1872 0x47a78093059d) (w 0x24e14e8c39018e 0x10ec34081ef059d 0x30e47a781070126 0x83a049c001053a))) (q (q (w 0x41e46e88d716c2 0x36446c85cb00aa 0x24a084c01300f2 0x24425781090e22) (w 0x4c17380d900f2 0x12ec27f4093806e 0x30f43b44109897a 0x1fc1d48080821b)) (q (w 0x20400041138002 0x4942d482de824b 0x88408986fb0cc2 0x17e000805f01a6) (w 0x1543b386c700c5 0x17c46c85cb020e 0x24c00a80790902 0xdc00982e7018e)))))) (q (q (q (q (q (w 0xd1c37d810c802b 0x24e07480d70f7e 0x13140c4847f1749 0x1d1c38c80a100fe) (w 0x24c02781fb0e8a 0xa7400a879d01b2 0x5600080370026 0x5600a8d190025)) (q (w 0x5600a84330025 0x403f80450101 0xb5c01083c4806f 0x1da42da834700a6) (w 0x4a010c0010ece 0x2352009c01508b2 0x3c0a00ac71b090e 0x18c40086c711ae))) (q (q (w 0x428a801306da 0x16d437d835a808b 0x4c37282d90e7a 0x4c1a38eab0a0e) (w 0x1b941db40818002 0x24e1138b971d56 0x11c435c80f5065d 0xed42aa81670d76)) (q (w 0xd0c48c833f164a 0x24c00980bd0102 0x2060008013017a 0x3c46486c70f71) (w 0xf9c08a8abf0eae 0x152007c57901e6 0x454049c7571612 0x3e2bc800f07ce)))) (q (q (q (w 0x8c04e82ef0111 0x95c05e820d0113 0x1cec0a440d38002 0x1a5c5718a25191e) (w 0x9e178802681b3 0x882044c0bd0111 0x2037c6c700de 0xacc02140898112)) (q (w 0x1a644e689d921ba 0x222021cae320ea 0xc3c0004089841a 0x4360e18000820f) (w 0x2089c1c70001 0xb240004115838a 0x4ae1bf80008253 0x209dc36d0001))) (q (q (w 0xdd4000414586ee 0x53616880008293 0x20a8c2d50001 0x2a240004153858e) (w 0x336066800082af 0x20accb010001 0x2d5c000415d8fba 0x59668e800082bf)) (q (w 0x20b3cead0001 0x1417241699d56 0x5be167800082d7 0x20b8c4ef0001) (w 0x95c00041739f86 0x5e6002836882ef 0x20becb030001 0x1401541818b06))))) (q (q (q (q (w 0x6161d380008057 0x20c3d0bf0001 0x1fc00040c38186 0x1f603e800080ff) (w 0x20c5c2150001 0x1ec000418f9cda 0x28e051800080f7 0x8ca04bc005012d)) (q (w 0x9f40004005800a 0x64e16580008323 0x20cbc25b0001 0xb7c000419b83f6) (w 0x67e1e28000833b 0x42a000c3a10001 0x52a038c6c700e2 0x19419f80cd0b26))) (q (q (w 0x14405e8169024a 0x34e00980d302ee 0x64a085ccaf02b9 0x8940c7414b8186) (w 0x2fa40ab415d875a 0x5c20bbc013017a 0x2f40b483430136 0x1b940c2405180a2)) (q (w 0x1e74085833e830b 0x1fc071819101d6 0x4c09d8125053a 0x78421d811881c7) (w 0x42e08b8f2d07b2 0x2564231853f02a1 0x3cb40c68501087a 0x4c06980508343)))) (q (q (q (w 0x2ac18d818480a3 0x63403040ab8026 0x82478c858500a6 0xa3c00b40d38e22) (w 0x4ca0c2c11903be 0x6360a8906f019a 0x68e57182f101e1 0x8c59282ef030d)) (q (w 0x101c032402381ba 0x8c2d4859302d2 0x1c400088b1022e 0x1fc00040238d8e) (w 0x5b433d840480e3 0x6740cf853f090a 0x49403f814b0bda 0x37609d81070146))) (q (q (w 0xf6c2d5840f0211 0x14fc24184c7080a 0x52c2d4819d033e 0x4ec08380a3024a) (w 0x360c67d89bc8213 0x1d9c2da85cb013a 0x4c0ae80010d8e 0x4340ee912082db)) (q (w 0x18609b8060830f 0x3b400cc3af0031 0x164c2d38120826f 0x16409d844500ee) (w 0x67202cc01300a2 0x48605181250bda 0x67605e82290111 0x33cc106801501d5))))))) (q (q (q (q (q (q (w 0x60ae8001013a 0x5604481490339 0x5aa044c39f0151 0x3340b9409d895a) (w 0xc0432e8f028153 0x2b9c00980150b82 0x5763ab88c9160e 0x16b2071c0e30889)) (q (w 0x5ae48c833f164a 0x42c33f81f102e9 0x4c08b871902de 0x120c1ed416f888a) (w 0x44c08680650232 0x111400980cd02de 0x116c0fa87448227 0x151c0a681510a96))) (q (q (w 0x5ac08b87190226 0x3cc4b08cbb068e 0x10cc22280130236 0xa64115411381c6) (w 0x139465081630436 0x120409f89710c1e 0x5ac08b871901e6 0x111400980e300a2)) (q (w 0x1ec0ee8184827f 0x9bc24d80650532 0x45c088813f0c26 0xd843f6816b1f6e) (w 0x32ec4678347026a 0x13c461852b14ee 0x88429285b50226 0x4c22280510866)))) (q (q (q (w 0x46c295407b81c6 0x10cc03d809312c2 0x146071844500a2 0x1ee183839d028d) (w 0x38c22284330206 0x1ee219807a8207 0x1cb419d80a900c9 0x1c5c24c906f01de)) (q (w 0x3dc456810d03ba 0x1ec2c2850b00a6 0x38c22280130206 0x2cc53b407b8b6a) (w 0x1114333869f0153 0x2ce29580e30e4e 0x1fb47db81a30175 0x32ec46388cf06c2))) (q (q (w 0x2cc110843314ee 0x171403d88c30a56 0x1c9c22286670b8e 0x7f203dc05101c6) (w 0x3dc0a981dd0e6a 0x17b40128545050e 0x5240a2841f08ba 0x38c222801302d2)) (q (w 0x4340ee818c81df 0x3bc2228013032e 0x1f40ee906e81ef 0x17c478c802502a2) (w 0x142c45680ef01ee 0x40c049855d12c2 0x38c22280130866 0x24a012c07b00a2))))) (q (q (q (q (w 0x2cc00f830d0a56 0x14403d80251186 0x5b4222402581c6 0x2d6c4648b0700a3) (w 0x1944091407b918e 0x360c32186b101be 0x2d6c11a807b021e 0x232446381790faa)) (q (w 0x1e448f87571976 0x172c2e985d5137a 0xee42788667063a 0x111400980c107ba) (w 0x7600e814c8167 0x3be009813b02be 0x1d9c46b8ae302ee 0x41c01280c10166))) (q (q (w 0x4ec22280d70892 0x2d6c04240b38026 0x199c3ab8039118e 0x6fc3b34039888a) (w 0x18640bd8dc71ca2 0x32c43988d7112e 0x4c18e803900f2 0x2cc2e085150e4e)) (q (w 0x4ec1dc84f101ae 0x4c222802507ba 0x39c20280f480f3 0x33d41b786b91a16) (w 0x18c03b81570686 0x2bec063813b017a 0x41c0098445009e 0x1112031c10701de)))) (q (q (q (w 0x7a022c5c1008a 0x1704022809305f6 0x4c1ee807900c6 0x202022c02509e2) (w 0x4c00a800f01e6 0x203a007c045004a 0xcc0254063855a 0x190c11a86511d12)) (q (w 0x28540bc80df0a26 0x199c009831d136a 0x88465d8135088a 0x1fb47db88c90faa) (w 0x24c2e98a77119e 0x2ba4185404b8866 0x56c5b4804a80ef 0x112453b88c715c6))) (q (q (w 0x3c022802509e2 0x305c06c88c68097 0x1fb47db80bb003e 0x233c2e985d506c2) (w 0xc3460b80931976 0x12c4618a6f003e 0x94278800f0442 0x13c4054400f808a)) (q (w 0x1a7c39384450cce 0x7e0078045004a 0x2b8c48b80271465 0x4b42e38361160e) (w 0x32ec46488c70b82 0x13c42198a770126 0x114007801f0442 0x16d4034400f804a)))))) (q (q (q (q (q (w 0xc45838d0b0ece 0x6ac08c807d1192 0x14b401180710036 0x4c2228187001e) (w 0x1f42428b64803f 0x61c092814b083e 0x382011c013088a 0x6ac4638b5b0d22)) (q (w 0x3c296801f0046 0xc04098809c803f 0x170456a8e510ece 0xc741dc80511b8e) (w 0x76a011c4f10026 0x231c5ad8ae316ce 0x2b9c5838b5b0046 0x33f422f88c9118e))) (q (q (w 0x7e007801f09e2 0x3d9c23e81f705d9 0x1f407f843b07b6 0x4940b2814b0266) (w 0x30c05181070316 0x14b422280130276 0x8e00f800f0432 0x8c00f810701dd)) (q (w 0xd84044808e804b 0x3edc3488a59142e 0x231c4678ae30fda 0x32ec0498757026a) (w 0x13c467e802503ca 0x3c00f82210046 0xee407980aa801f 0x346406989610072)))) (q (q (q (w 0x148c026801300b2 0x3c20c8669088a 0x1d5c01c807a803f 0x148c1dc8d1902ba) (w 0x7c61b84f10832 0x1a640584023801e 0x30dc011907502ba 0x3c20c801f09e2)) (q (w 0x45c10b8016803f 0x1940758157031e 0x2d9421d8f670912 0x1114066853f00fa) (w 0x106c08c40238026 0x8c0c9854b0302 0x3aa011c013032e 0x1340ab89190342))) (q (q (w 0x4c09d8669088a 0x26c0c740258832 0x111400980eb03c2 0x9c04381a0804f) (w 0x16d40118025022e 0x34644b080930072 0x4c1dc813b0052 0x19a420c804d088a)) (q (w 0x8e00f800f0a46 0x2b8c04d8d690f05 0x1d5c1a388c702e2 0x111405c89611976) (w 0x7c11086690832 0x96007802320ea 0x258404985bb03a1 0x3c0119075003e))))) (q (q (q (q (w 0x4540994025804a 0x59c0a680cd00fa 0x314456841f02d2 0xc6c01285850a16) (w 0x13422280130046 0x8e00786690832 0x24c2e0813703a1 0x1340098d1912f2)) (q (w 0x7c11086690832 0x8c61b844509e2 0x2640214013801e 0x23244638ae7160e) (w 0x30dc00990750eae 0x3c00f802309e2 0x13c40358138801f 0x3c04580e30192))) (q (q (w 0xc340978f1e8027 0x3c00980d101aa 0x394007c00f017e 0x7e00784cc8027) (w 0x2e69e8b610015 0x194415790dd0701 0x171c2cb8803160e 0x17a011c8eb11d2)) (q (w 0x41c06380910902 0x3c0098445099e 0x9405b84c0804b 0x3c267814108da) (w 0xbdc54940258026 0x9426b814108da 0x14240504025801e 0x1fc3ce8efb0e8e)))) (q (q (q (w 0xfaa013c445053a 0xa6260839918fa 0x940a0846d004e 0x19c2224027801e) (w 0xa40078027004a 0x96007846d0282 0x42a013c07f0211 0x19fc19f833d0136)) (q (w 0x141c27d846301d6 0x1114026813b083e 0x334039854a8053 0x5e4117802900ca) (w 0x1d9c01a85b50ba2 0x12a41dc831d2202 0x199c26780c1013e 0x7c2228025004e))) (q (q (w 0x1dfa014c00f0026 0x2b8c0e685590372 0x237446b825f16c2 0xbdc06f84df0052) (w 0x1114012802709ae 0x135c07e800f08da 0x3c0128445004e 0x11b41dc84df0016)) (q (w 0x3c009801f099e 0x2c1a684c08017 0x2e007846d099e 0x19c222807f0321) (w 0x94222879d0276 0x4a014c00f0016 0xffc2a540318286 0x20c0ff83d90252)))))))) (q (q (q (q (q (w 0xa3c00b829303be 0x5aa00bc445091a 0x3c28780310232 0x35d427285aa8063) (w 0xc4086821b03c2 0x1c6400a8009002e 0x1114057848d03a6 0x125c02780fb001e)) (q (w 0x2c0128445015e 0x252005c00f0052 0x156c2da82af055a 0x2d84428819700ba) (w 0x1574295856f1066 0x2d9c45388eb11d2 0x1114333851b01be 0x143c00584c108da))) (q (q (w 0x5e007801f0052 0x1bec3888ac10951 0x73421484d10d02 0x174171855b055e) (w 0x15bc4198b610faa 0x2d9c45388eb11d2 0x5c0ca851b01be 0x130400584330a1e)) (q (w 0x11b422286670052 0x2e00f8013001e 0xf45ba865711d1 0x4c28985cb0282) (w 0x2d840024017801e 0xee42368f7d02c2 0x2c23c84cf0b96 0x160078013003e)))) (q (q (q (w 0x4ac38c8b9901b5 0x2c06b87bf1306 0x96002844500b6 0x50401e83a31c31) (w 0x13417b80ed0032 0x16c29c802509ae 0x11e42898005088a 0x66007846d0016)) (q (w 0x1d1410680db0e31 0x41c14e819b02fa 0x3ec3ce800b088a 0x1400c8497009e) (w 0x3df47a94019801e 0x11e426785cb008e 0x238462a8013001e 0x172c02a88d715c6))) (q (q (w 0x64260813d08f2 0x4c00784cf0016 0xa67668140804b 0x3c2608077014d) (w 0xe65bb8012806b 0x1c4405a81010149 0x3b32021c015088a 0x540a080430d8e)) (q (w 0x2ea021c00f0026 0x7c86e88a1111e 0xa6402040458026 0xb0c08e82910b0e) (w 0x64363800900de 0x4c012850b088a 0x303c39c4041801e 0x2d0c01a40478026))))) (q (q (q (w 0x4374022802b005a 0x3c00984c108f2 0x155c0aa80a68057 0x20cc5b08ae305c6) (w 0x3c28788dd11ae 0x53c1fb8db0805b 0xd4185817f11d6 0xabc156802d008a)) (q (w 0x5425485391c32 0x9402080470282 0x13c423c85131546 0x143c260800b088a) (w 0x11b406f80190866 0x3ea00ac00f003e 0xd600784970086 0x11140f4802d0055))) (q (w 0x3c00584790a26 0x175415782ad01f6 0x14e401c8e190ba6 0x125c01a84a90012) (w 0x143c21980df002a 0x9423684f10a26 0x2c23c80190982 0xac013001e))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,8671010169865423511642),(1,119998431797101618019065860),(2,16175071425),(3,8855446071656332492891),(4,15704457325),(5,1974485),(7,121),(8,162183199965214),(9,124),(10,1974362),(11,102261091663957),(13,8671010163268890681434),(14,8634031092983716577445),(15,5),(16,7707872786788029537116189382123628),(17,7768472395550792772855097677324292),(19,8523355134889865584730),(20,837738258221596737),(23,517285692445173855532040877622920059650052),(24,66498078280299147579719770),(25,229254751756307),(27,71032915257494353812463706),(29,131957099790447),(30,12483231795),(31,10404679761800655495186),(36,121510330466394),(38,1376393),(39,1638537),(41,1013430876733251746),(43,1842014031989407748),(46,170428664791065),(48,5192893617573520432024108672507995),(49,14905428606759943340071),(54,409875948562096153),(58,222656339492894),(62,117111008805013),(70,563010433809342549),(75,126941823159935689732653060),(83,210019606790254),(86,188030716411935),(93,1747438439814627332),(103,34156249923595400655372292),(107,72846304040963891619397801),(110,71032915311548544927097001),(116,72846304040959491961757805),(117,113262651236539),(118,596757829619409930791941292168),(120,15237515066323317252184),(125,11275272265),(130,1823999633479925764),(131,12953526441),(140,873801142919979098),(143,22952214613),(144,8302007727799752155305),(157,12953559227),(160,12483231802),(171,106115624296602),(172,9445818439364976648352),(176,22951927833),(177,864794495098929322),(192,102815948292244),(193,62129588224062),(195,1058472918575816867),(197,106115422822564),(205,8892344068356080738440),(241,95668787273890),(302,9445818464107209957577),(366,7748821340807896200923446633545732),(384,12544200351321898524740),(400,948299853193923863182257569851),(479,213860581916676),(490,441402797167362070),(506,441401147497340953),(523,11953868503918762827842),(524,1966248),(536,837735507965968466),(537,1572921),(546,230),(566,983064),(572,14228062292),(587,13422755912),(595,16107110512),(596,15704457322),(603,126035128790719469157810180),(608,12885884992),(615,15033368672),(619,11275272232),(632,1736793),(647,12885884991),(660,116561655300165),(661,1638489),(662,1966280),(668,15704457315),(794,50033685151769),(808,229255355711523),(816,563010433809391707),(877,1711436585461522509),(908,132507192058014),(991,8892402623947866644649),(1002,3416427),(1025,231453774987314),(1049,3449143),(1064,3416411),(1088,210562382970902),(1104,1711436583582310429),(1106,3449189),(1107,50033685151766),(1115,1711436585461620827),(1216,188022998605846),(1347,25636487227),(1378,1630365194897940522),(1395,3416405),(1411,3416445),(1445,1711436585126076501),(1456,3449175),(1459,3129409),(1462,563010433809350718),(1467,68726725247041),(1516,1324112719359836199),(1586,68726725247035),(1592,3449173),(1607,3129375),(1617,8892402623947866644656),(1641,3121495),(1694,188022998655001),(1744,210014305083451),(1763,12544348970109601751060),(1894,68726725025851),(1909,170428262039574),(1921,1711436585126027349),(1942,1085494517682479270),(1982,15034122329),(2003,1711499815500619836),(2158,208915598417965),(2174,208915598368813)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2473926 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (q (w 0x3c418e88d7005d 0x25c6388f7d002e 0x11143338727099e 0x11e400a85c10a2a) (w 0x1b7c37086cd0016 0x5e0078013003e 0x97424b80e901f5 0x1b1c1dc80170f3a)) (q (w 0x4c22280090e22 0x1c643a24009801e 0x56402781890336 0x3ec3ce8445053a) (w 0x31c446e876d068e 0x6600584f0802f 0x3e479680eb02ad 0x214403085a103c6))) (q (q (w 0x584036887f0282 0x328c26b829508da 0x170428a87110f7e 0x143ce800b08f2) (w 0x3c22280150032 0x1fd401f40258026 0xc2d080ed024e 0x2144019804d1b8e)) (q (w 0x21fc1ea80d715ce 0x58406f83f50276 0x9429c846d0862 0x11e42e08515088a) (w 0x5400c80050016 0xe007801f0026 0x125c29480170601 0x11e400a85c10006)))) (q (q (q (w 0x6400280090016 0x12da001c013001e 0x2d9c45388e901be 0x5400584790a1e) (w 0x7c00c80030982 0x129a001c00f0026 0x34f2002c003001e 0x1400988b719a6)) (q (w 0x2e33384448013 0x5600286d70025 0x23744758c8f05b9 0x5e0028013003e) (w 0x3bac056801117b1 0x5c4198b611006 0x11b406f87030e02 0x1400784790a26))) (q (q (w 0x444408a868023 0xf423c84f10a26 0x37c0f48141006e 0x46007844508da) (w 0x11e45a58cd31301 0x440008027099e 0x4c00a846d01be 0xa2000c445001e)) (q (w 0x3c00084c1002a 0x60402440118026 0x6c03e81190062 0x323c0674017888a) (w 0x23ac45090dd0db6 0x4c00f800511ba 0x17403182e28033 0x11b4219807501be))))) (q (q (q (q (w 0x644198b61015a 0x13040f487030e02 0x440c3801708f2 0x2c00a80010a1e) (w 0x2e2228005001e 0x23ac00ccb61023d 0x5c23c800b0f02 0x42878011030e)) (q (w 0x14b4222800f002a 0x2c1c01040018006 0x243c184cf11d2 0x4c2368107002a) (w 0x4a005c001001e 0x14ac31a40119d9a 0x44260800b08da 0x50400080150746))) (q (q (w 0x1704632400b801e 0x540a0800b08f2 0x2e00780130002 0x3742da8b770981) (w 0x11b400484cf00a6 0x3c0098187002a 0x143c31a4009888a 0x1c06e846d0a56)) (q (w 0x400580150012 0x1e0018445001e 0x54781801911b9 0x1c23c8013001e) (w 0xc20c800f0002 0x400784a88003 0x2ec10883be800f 0x3e9c87e8ac506b2)))) (q (q (q (w 0x60c58387d50942 0xe8c474832116da 0xc29c803b1b42 0x54002800f000e) (w 0x260008013003e 0x240a080270831 0x2e2228003001e 0x41c09d801d0315)) (q (w 0x240a0800b0002 0x2e0018419001e 0x19943498527082d 0x84c00686510332) (w 0x58c40c885704b2 0xd8c103810500ae 0x43747d38ac5068e 0x12844528b070faa))) (q (q (w 0x2db40c188eb11d2 0x2c260850f014e 0xec29c80090282 0x7c0038015000a) (w 0x3c00080030026 0x161409084188017 0xec0058661099e 0x4c00a80090282)) (q (w 0x14b4000800f0006 0x8c0c140098006 0x130428780a716da 0x2c01d85390012) (w 0x14009801f000e 0xc000800f002a 0x140468478800b 0x54009800b0076)))))) (w 0x18001001e 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  intro h27 h43 h47 h50 h52 h58 h59 h61 h63 h64 h76 h114 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u107 := (R u43 Z2170 43)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473926 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3472,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1001 u116 116),Z4084,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u65 Z1673 65),Z2379⟩,⟨⟨(R u71 Z310 71),Z3719,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1158,Z1881,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z599,(R Z3904 u76 76),Z599,Z599⟩,Z1388,Z2043,(R u63 Z2814 63)⟩,⟨⟨Z761,Z3984,Z761,Z761⟩,Z1519,Z2241,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,Z4105,Z1041,Z1041⟩,Z1741,Z2463⟩,⟨⟨(R u1 Z373 1),Z3775,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1213,(R u6 Z1914 6),Z2703⟩,⟨⟨(R Z631 u69 69),Z3924,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1433,(R u57 Z2081 57),(R Z2854 u127 127)⟩,⟨⟨(R u1 Z808 1),Z4006,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u63 Z1544 63),(R (R Z2299 u47 47) u61 61),(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3602,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z4136,Z1079,Z1079⟩,(R Z1794 u107 107),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z440,Z3840,Z440,Z440⟩,(R Z1293 u58 58),(R u70 Z1949 70),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z673 70),(R Z3944 u76 76),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1478 u125 125),Z2161,(R Z2908 u116 116)⟩,⟨⟨Z872,(R Z4027 u76 76),Z872,Z872⟩,Z1599,Z2335,Z3339⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3665,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1122 7),Z4163,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1846 u116 116),(R u52 (R u50 Z2557 50) 52)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3878,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R (R u27 Z1346 27) u59 59),(R u71 Z1999 71),(R u50 Z2771 50)⟩,⟨⟨(R u71 Z721 71),Z3964,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1496,(R u43 Z2225 43),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z937,Z4049,Z937,Z937⟩,Z1630,Z2359,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1006,Z4088,Z1006,Z1006⟩,Z1695,Z2412⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3733,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1181,Z1889,(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨Z607,Z3908,Z607,Z607⟩,Z1392,Z2051,(R u63 Z2821 63)⟩,⟨⟨Z775,Z3990,Z775,Z775⟩,Z1525,Z2263,(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3568,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1051 u69 69),Z4110,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,Z2469⟩,⟨⟨(R u1 Z382 1),Z3787,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1226 57),(R u6 Z1921 6),Z2712⟩,⟨⟨(R u6 Z641 6),Z3930,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1442,Z2124,(R u52 Z2865 52)⟩,⟨⟨(R u65 Z824 65),Z4010,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 (R u27 Z1552 27) 63),Z2311,Z3318⟩⟩,⟨⟨⟨Z161,Z3616,Z161,Z161⟩,⟨(R u70 Z1093 70),Z4142,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1799,(R u57 Z2499 57)⟩,⟨⟨Z454,Z3859,Z454,Z454⟩,Z1309,Z1958,(R u50 Z2754 50)⟩,⟨⟨(R u70 Z679 70),Z3948,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1482,(R (R Z2167 u105 105) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R Z894 u114 114),Z4032,(R Z894 u114 114),(R Z894 u114 114)⟩,(R Z1612 u64 64),Z2340,Z3373⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3686,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1129 7),(R Z1851 u116 116),(R u52 Z2597 52)⟩,⟨⟨Z528,Z3882,Z528,Z528⟩,(R u27 Z1376 27),(R u71 Z2004 71),Z2787⟩,⟨⟨(R u71 Z730 71),Z3970,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1502,(R u43 Z2229 43),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z951,Z4054,Z951,Z951⟩,Z1637,Z2363,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1022,Z4094,Z1022,Z1022⟩,(R u50 Z1705 50),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3746,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1194,(R Z1900 u69 69),(R u52 (R u50 Z2658 50) 52)⟩,⟨⟨Z616,Z3914,Z616,Z616⟩,Z1414,Z2062,Z2833⟩,⟨⟨(R Z790 u76 76),Z3994,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1532,(R (R Z2273 u76 76) u107 107),Z3304⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3574,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u6 Z1060 6),Z4117,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u43 Z1754 43),Z2475⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3823,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1234 57),Z1926,(R Z2725 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3934,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1452 u61 61),(R Z2138 u58 58),Z2889⟩,⟨⟨Z847,(R Z4016 u76 76),Z847,Z847⟩,(R (R Z1582 u91 91) u127 127),(R (R Z2327 u105 105) u125 125),Z3323⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3625,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1100 70),Z4153,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u52 Z1816 52),(R u57 Z2506 57)⟩,⟨⟨(R Z469 u76 76),Z3864,(R Z469 u76 76),(R Z469 u76 76)⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1971 7),(R u50 Z2760 50)⟩,⟨⟨(R u7 Z691 7),Z3954,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1486,(R u43 Z2185 43),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u27 Z903 27),Z4037,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1619,Z2345,Z3380⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3696,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1144 71),Z1864,Z2606⟩,⟨⟨Z550,Z3886,Z550,Z550⟩,(R u27 Z1380 27),Z2019,(R Z2800 u114 114)⟩,⟨⟨Z745,Z3974,Z745,Z745⟩,Z1510,(R u43 Z2233 43),Z3200⟩,⟨⟨Z982,Z4059,Z982,Z982⟩,(R u1 Z1644 1),Z2368,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1034,Z4099,Z1034,Z1034⟩,Z1720,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3759,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1202,(R Z1904 u69 69),(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨Z625,Z3918,Z625,Z625⟩,(R (R Z1424 u76 76) u91 91),(R u57 Z2074 57),Z2839⟩,⟨⟨(R u1 Z798 1),Z4000,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u63 Z1538 63),Z2283,Z3308⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3589,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1069 6),Z4121,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1773,Z2484⟩,⟨⟨Z431,Z3833,Z431,Z431⟩,Z1275,(R u70 Z1941 70),Z2736⟩,⟨⟨(R u70 Z664 70),Z3940,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,(R Z2143 u58 58),Z2900⟩,⟨⟨(R u50 Z858 50),(R Z4021 u76 76),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1587,Z2331,Z3331⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3642,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1110,Z4158,Z1110,Z1110⟩,Z1834,(R u50 Z2548 50)⟩,⟨⟨(R u43 Z478 43),Z3874,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u27 Z1328 27),(R u71 Z1988 71),(R u50 Z2765 50)⟩,⟨⟨(R u7 Z703 7),Z3958,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1491,(R (R (R u43 Z2195 43) u47 47) u59 59),(R u123 Z3084 123)⟩,⟨⟨Z921,Z4043,Z921,Z921⟩,Z1624,Z2353,Z3386⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3713,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1152 71),(R Z1875 u5 5),(R Z2620 u59 59)⟩,⟨⟨Z580,Z3900,Z580,Z580⟩,(R u27 Z1384 27),Z2034,(R Z2805 u114 114)⟩,⟨⟨Z752,(R Z3980 u76 76),Z752,Z752⟩,Z1514,Z2237,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z994,Z4078,Z994,Z994⟩,(R u1 Z1656 1),Z2374,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3483,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1002 u116 116),Z4085,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u65 Z1679 65),Z2380⟩,⟨⟨(R u71 Z311 71),Z3721,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1163,Z1883,(R u52 (R u50 Z2648 50) 52)⟩,⟨⟨(R Z601 u5 5),Z3905,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1389,Z2045,(R u63 Z2815 63)⟩,⟨⟨Z763,Z3987,Z763,Z763⟩,Z1520,Z2242,(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3563,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1043,Z4107,Z1043,Z1043⟩,(R Z1742 u114 114),Z2464⟩,⟨⟨(R u1 Z376 1),Z3776,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 (R u27 Z1220 27) 57),(R u6 Z1915 6),Z2704⟩,⟨⟨Z633,Z3927,Z633,Z633⟩,Z1434,(R u57 Z2083 57),(R Z2857 u127 127)⟩,⟨⟨(R u1 Z811 1),Z4007,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u63 (R u27 Z1547 27) 63),(R (R Z2300 u47 47) u61 61),(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3613,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1086 70),Z4137,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1796 u107 107),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z442,Z3841,Z442,Z442⟩,(R Z1294 u58 58),(R u70 Z1950 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z674 70),Z3945,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2164 u105 105) u122 122),Z2909⟩,⟨⟨Z873,(R Z4028 u76 76),Z873,Z873⟩,(R Z1609 u64 64),Z2336,Z3341⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3666,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1124 7),Z4165,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1848 u116 116),(R u50 Z2560 50)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3879,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R (R u27 Z1347 27) u59 59),(R u71 Z2000 71),Z2781⟩,⟨⟨(R u71 Z726 71),Z3967,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1497,(R u43 Z2226 43),Z3158⟩,⟨⟨(R Z945 u91 91),Z4050,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1634,Z2360,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1013,Z4090,Z1013,Z1013⟩,(R u50 Z1696 50),(R (R Z2429 u107 107) u127 127)⟩,⟨⟨Z315,Z3735,Z315,Z315⟩,Z1186,Z1890,(R u52 Z2653 52)⟩,⟨⟨Z609,Z3911,Z609,Z609⟩,Z1393,Z2054,(R u63 Z2823 63)⟩,⟨⟨Z781,Z3991,Z781,Z781⟩,Z1526,Z2266,Z3301⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3569,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1053 u69 69),Z4111,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1747,Z2470⟩,⟨⟨(R u1 Z386 1),Z3789,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 (R u27 Z1229 27) 57),(R u6 Z1923 6),Z2716⟩,⟨⟨(R u6 Z642 6),Z3931,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1445,Z2126,(R u52 Z2866 52)⟩,⟨⟨(R u65 Z830 65),Z4011,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 (R u27 Z1553 27) 63),(R (R Z2323 u105 105) u125 125),Z3319⟩⟩,⟨⟨⟨Z164,Z3619,Z164,Z164⟩,⟨(R u70 Z1095 70),Z4143,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1800,(R u57 Z2502 57)⟩,⟨⟨Z457,Z3860,Z457,Z457⟩,Z1312,(R u7 Z1962 7),Z2755⟩,⟨⟨Z682,Z3951,Z682,Z682⟩,Z1483,(R (R Z2168 u105 105) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R Z896 u114 114),Z4034,(R Z896 u114 114),(R Z896 u114 114)⟩,(R Z1613 u64 64),Z2341,Z3375⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3689,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1130 7),Z1852,(R u52 Z2600 52)⟩,⟨⟨Z539,Z3883,Z539,Z539⟩,(R u27 Z1377 27),Z2005,Z2788⟩,⟨⟨(R u71 Z732 71),Z3971,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1505,(R u43 Z2230 43),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u52 Z964 52),Z4055,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1638,Z2365,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1025 u5 5),Z4096,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u50 Z1707 50),Z2435⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3749,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1196,(R Z1901 u69 69),(R u52 (R u50 Z2659 50) 52)⟩,⟨⟨Z618,Z3915,Z618,Z618⟩,Z1416,(R u57 (R u43 Z2067 43) 57),Z2835⟩,⟨⟨(R Z791 u76 76),Z3997,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1533,(R (R Z2274 u76 76) u107 107),Z3305⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3575,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z1063 6),Z4118,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u43 Z1760 43),Z2479⟩,⟨⟨Z421,Z3824,Z421,Z421⟩,(R u57 Z1235 57),(R u70 Z1935 70),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3935,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1453 u61 61),(R Z2140 u58 58),Z2893⟩,⟨⟨(R u50 Z849 50),(R Z4018 u76 76),(R u50 Z849 50),(R u50 Z849 50)⟩,(R (R Z1583 u91 91) u127 127),(R (R Z2328 u105 105) u125 125),Z3325⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3632,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1102 70),Z4154,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1826,(R u52 (R u50 Z2542 50) 52)⟩,⟨⟨(R Z473 u76 76),Z3866,(R Z473 u76 76),(R Z473 u76 76)⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1974 7),Z2761⟩,⟨⟨(R u7 Z694 7),Z3955,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1487,(R (R (R u43 Z2191 43) u47 47) u59 59),(R (R u123 (R (R Z3050 u91 91) u107 107) 123) u127 127)⟩,⟨⟨(R u27 Z907 27),Z4039,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1620,Z2346,Z3382⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3707,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1146 71),Z1866,Z2607⟩,⟨⟨Z551,Z3895,Z551,Z551⟩,(R u27 Z1381 27),Z2022,(R Z2801 u114 114)⟩,⟨⟨Z746,Z3975,Z746,Z746⟩,Z1511,Z2234,Z3204⟩,⟨⟨Z985,Z4060,Z985,Z985⟩,(R u1 Z1647 1),Z2369,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3534,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1035,Z4100,Z1035,Z1035⟩,Z1721,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3760,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1204,Z1905,(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨(R Z627 u69 69),Z3921,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1426 u76 76) u91 91),(R u57 (R u43 Z2076 43) 57),Z2844⟩,⟨⟨(R u1 Z802 1),Z4003,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u27 Z1540 27),Z2285,Z3309⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3591,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1074 6),Z4132,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1775,Z2485⟩,⟨⟨Z433,Z3835,Z433,Z433⟩,Z1281,(R u70 Z1944 70),Z2742⟩,⟨⟨(R u70 Z667 70),Z3941,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1462,Z2154,Z2901⟩,⟨⟨(R u50 Z860 50),(R Z4023 u76 76),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1588,Z2332,Z3333⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3645,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1113 7),Z4159,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1836,(R u50 Z2551 50)⟩,⟨⟨(R u27 Z480 27),Z3875,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u27 Z1334 27),(R u71 Z1993 71),Z2767⟩,⟨⟨(R Z709 u47 47),Z3961,(R Z709 u47 47),(R Z709 u47 47)⟩,Z1492,(R (R (R u43 Z2196 43) u47 47) u59 59),(R u123 Z3085 123)⟩,⟨⟨Z925,Z4044,Z925,Z925⟩,Z1625,Z2356,Z3388⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3715,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1153 71),(R Z1876 u5 5),(R u123 Z2637 123)⟩,⟨⟨Z584,Z3901,Z584,Z584⟩,(R u27 Z1385 27),Z2038,Z2806⟩,⟨⟨Z755,Z3981,Z755,Z755⟩,Z1516,Z2238,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z998,Z4079,Z998,Z998⟩,(R u1 Z1659 1),Z2376,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3486,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1003 u116 116),Z4086,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R (R Z1687 u105 105) u113 113),Z2381⟩,⟨⟨(R u71 Z312 71),Z3722,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1168,Z1884,(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨(R Z602 u5 5),Z3906,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1390,Z2048,(R u63 Z2817 63)⟩,⟨⟨Z768,Z3988,Z768,Z768⟩,Z1522,Z2260,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨Z1045,Z4108,Z1045,Z1045⟩,(R Z1744 u114 114),Z2466⟩,⟨⟨(R u1 Z377 1),Z3778,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1223 57),(R u6 Z1918 6),Z2707⟩,⟨⟨(R u6 Z635 6),Z3928,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1436,Z2117,(R Z2858 u127 127)⟩,⟨⟨Z814,Z4008,Z814,Z814⟩,(R u63 Z1549 63),(R (R Z2302 u47 47) u61 61),(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3614,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1089 70),Z4138,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1797 u107 107),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z443,Z3854,Z443,Z443⟩,(R Z1295 u58 58),(R u70 Z1951 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z676 70),Z3946,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1480 u89 89) u125 125),(R Z2165 u105 105),(R Z2910 u116 116)⟩,⟨⟨Z876,(R Z4029 u76 76),Z876,Z876⟩,(R Z1610 u64 64),Z2337,Z3352⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3670,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1126 7),(R Z1849 u116 116),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R (R (R Z524 u76 76) u91 91) u107 107),Z3880,(R (R (R Z524 u76 76) u91 91) u107 107),(R (R (R Z524 u76 76) u91 91) u107 107)⟩,(R (R u27 Z1348 27) u59 59),(R u71 Z2002 71),Z2782⟩,⟨⟨(R u71 Z727 71),Z3968,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1499,(R u43 Z2227 43),Z3178⟩,⟨⟨(R Z949 u91 91),Z4051,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1635,Z2361,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1017,Z4091,Z1017,Z1017⟩,(R u50 Z1701 50),(R (R Z2431 u107 107) u127 127)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3737,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1191,Z1892,(R u52 Z2654 52)⟩,⟨⟨Z610,Z3912,Z610,Z610⟩,Z1394,Z2059,(R u63 Z2824 63)⟩,⟨⟨(R Z786 u76 76),Z3992,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1528,(R (R Z2271 u76 76) u107 107),Z3302⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3570,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1054 u69 69),Z4114,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u43 Z1748 43),Z2471⟩,⟨⟨(R u65 Z396 65),Z3803,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 (R u27 Z1231 27) 57),(R u6 Z1924 6),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3932,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1450 u61 61),Z2130,Z2887⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4012,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1562,(R Z2324 u105 105),Z3320⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3620,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u70 Z1097 70),Z4144,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u52 Z1802 52),(R u57 Z2503 57)⟩,⟨⟨Z466,Z3861,Z466,Z466⟩,(R Z1316 u89 89),(R u7 Z1965 7),(R u50 Z2758 50)⟩,⟨⟨Z686,Z3952,Z686,Z686⟩,Z1484,(R Z2169 u122 122),(R u57 Z2928 57)⟩,⟨⟨Z898,Z4035,Z898,Z898⟩,Z1616,Z2342,Z3376⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3690,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1139 71),Z1853,(R u52 Z2601 52)⟩,⟨⟨Z540,Z3884,Z540,Z540⟩,(R u27 Z1378 27),Z2011,Z2793⟩,⟨⟨Z735,Z3972,Z735,Z735⟩,Z1508,(R u43 Z2231 43),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z979,Z4057,Z979,Z979⟩,Z1639,Z2366,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1027 u5 5),Z4097,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u50 Z1710 50),Z2448⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3756,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1198,(R Z1902 u69 69),(R u52 (R u50 Z2660 50) 52)⟩,⟨⟨Z619,Z3916,Z619,Z619⟩,Z1419,(R u57 Z2070 57),Z2836⟩,⟨⟨Z792,Z3998,Z792,Z792⟩,Z1534,Z2276,Z3306⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3578,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1065 6),Z4119,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u43 Z1763 43),Z2482⟩,⟨⟨Z424,Z3825,Z424,Z424⟩,Z1269,(R u70 Z1938 70),Z2729⟩,⟨⟨(R u6 Z653 6),Z3936,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1454 u61 61),(R Z2141 u58 58),Z2894⟩,⟨⟨(R u50 Z854 50),(R Z4019 u76 76),(R u50 Z854 50),(R u50 Z854 50)⟩,(R (R Z1585 u91 91) u127 127),Z2329,Z3327⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3635,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1103 70),Z4155,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1827,(R u52 (R u50 Z2545 50) 52)⟩,⟨⟨Z474,Z3868,Z474,Z474⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1977 7),Z2762⟩,⟨⟨(R u7 Z697 7),Z3956,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1488,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3052⟩,⟨⟨(R u27 Z913 27),Z4040,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1622,Z2348,Z3384⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3708,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1148 71),Z1869,Z2610⟩,⟨⟨Z552,Z3896,Z552,Z552⟩,(R u27 Z1382 27),Z2025,(R Z2802 u114 114)⟩,⟨⟨Z749,Z3976,Z749,Z749⟩,Z1512,Z2235,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z988,Z4061,Z988,Z988⟩,(R u1 Z1649 1),Z2371,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1037,Z4102,Z1037,Z1037⟩,Z1724,(R (R Z2460 u47 47) u64 64)⟩,⟨⟨Z368,Z3762,Z368,Z368⟩,Z1207,(R u6 Z1909 6),(R u52 Z2666 52)⟩,⟨⟨(R Z628 u69 69),Z3922,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,(R u57 (R u43 Z2078 43) 57),Z2845⟩,⟨⟨(R u1 Z804 1),Z4004,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 (R u27 Z1541 27) 63),Z2294,Z3310⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3593,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1076 6),Z4134,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1778,Z2486⟩,⟨⟨Z434,Z3837,Z434,Z434⟩,(R Z1291 u58 58),(R u70 Z1946 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z668 70),Z3942,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1476 u89 89) u125 125),Z2156,(R Z2906 u116 116)⟩,⟨⟨(R u50 Z863 50),(R Z4024 u76 76),(R u50 Z863 50),(R u50 Z863 50)⟩,Z1590,Z2333,Z3335⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3651,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1116 7),Z4160,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1838,(R u52 (R u50 Z2553 50) 52)⟩,⟨⟨(R u43 Z481 43),Z3876,(R u43 Z481 43),(R u43 Z481 43)⟩,(R (R u27 Z1344 27) u59 59),(R u71 Z1994 71),Z2768⟩,⟨⟨(R u71 Z714 71),Z3962,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1493,Z2223,(R u123 Z3088 123)⟩,⟨⟨Z928,Z4045,Z928,Z928⟩,Z1626,Z2357,Z3390⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3716,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1155 71),Z1879,(R u123 Z2638 123)⟩,⟨⟨Z590,Z3902,Z590,Z590⟩,Z1386,Z2040,(R u63 Z2808 63)⟩,⟨⟨Z758,Z3982,Z758,Z758⟩,Z1517,Z2239,(R Z3210 u122 122)⟩,⟨⟨(R Z999 u116 116),Z4081,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1661,Z2377,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1004,Z4087,Z1004,Z1004⟩,Z1693,Z2410⟩,⟨⟨(R u71 Z313 71),Z3724,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1172,Z1886,(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨(R Z605 u5 5),Z3907,(R Z605 u5 5),(R Z605 u5 5)⟩,Z1391,Z2049,(R u63 Z2820 63)⟩,⟨⟨Z769,Z3989,Z769,Z769⟩,Z1523,Z2261,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3566,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1048,Z4109,Z1048,Z1048⟩,(R Z1745 u114 114),Z2467⟩,⟨⟨(R u1 Z379 1),Z3780,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1225 57),(R u6 Z1920 6),Z2710⟩,⟨⟨(R u6 Z638 6),Z3929,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1440,Z2122,Z2859⟩,⟨⟨(R u65 Z821 65),Z4009,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 Z1550 63),Z2304,Z3317⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨(R u70 Z1091 70),Z4141,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1798 u107 107),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z453,Z3858,Z453,Z453⟩,Z1307,Z1952,Z2753⟩,⟨⟨(R u70 Z677 70),Z3947,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1481,(R (R Z2166 u105 105) u122 122),(R Z2911 u116 116)⟩,⟨⟨Z882,(R Z4030 u76 76),Z882,Z882⟩,(R Z1611 u64 64),Z2339,Z3372⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3672,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1127 7),(R Z1850 u116 116),Z2594⟩,⟨⟨(R (R (R Z525 u76 76) u91 91) u107 107),Z3881,(R (R (R Z525 u76 76) u91 91) u107 107),(R (R (R Z525 u76 76) u91 91) u107 107)⟩,Z1375,(R u71 Z2003 71),Z2783⟩,⟨⟨(R u71 Z729 71),Z3969,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1500,(R u43 Z2228 43),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z950 u91 91),Z4052,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1636,Z2362,Z3432⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3505,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1019,Z4093,Z1019,Z1019⟩,Z1704,(R (R Z2433 u107 107) u127 127)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3739,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1193,Z1895,(R u52 Z2657 52)⟩,⟨⟨Z612,Z3913,Z612,Z612⟩,Z1412,Z2061,Z2829⟩,⟨⟨(R Z787 u76 76),Z3993,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1531,(R (R Z2272 u76 76) u107 107),Z3303⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3572,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1057,Z4115,Z1057,Z1057⟩,(R u43 Z1751 43),Z2472⟩,⟨⟨(R u65 Z399 65),Z3806,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 (R u27 Z1232 27) 57),(R u6 Z1925 6),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3933,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1451 u61 61),Z2135,Z2888⟩,⟨⟨Z845,(R Z4015 u76 76),Z845,Z845⟩,Z1563,(R (R Z2325 u105 105) u125 125),Z3321⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3623,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u70 Z1099 70),Z4145,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1803,(R u57 Z2505 57)⟩,⟨⟨(R Z468 u76 76),Z3863,(R Z468 u76 76),(R Z468 u76 76)⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1968 7),(R u50 Z2759 50)⟩,⟨⟨(R u7 Z688 7),Z3953,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1485,(R u43 Z2174 43),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u27 Z900 27),Z4036,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1618,Z2343,Z3378⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3692,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1142 71),Z1860,(R u52 Z2604 52)⟩,⟨⟨Z549,Z3885,Z549,Z549⟩,(R u27 Z1379 27),Z2016,Z2794⟩,⟨⟨Z739,Z3973,Z739,Z739⟩,Z1509,(R u43 Z2232 43),Z3198⟩,⟨⟨Z980,Z4058,Z980,Z980⟩,Z1640,Z2367,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z4098,Z1032,Z1032⟩,Z1715,(R (R Z2456 u47 47) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3758,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1200,(R Z1903 u69 69),(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨Z622,Z3917,Z622,Z622⟩,(R (R Z1422 u76 76) u91 91),(R u57 Z2072 57),Z2838⟩,⟨⟨(R u1 Z795 1),Z3999,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1535 27),Z2281,Z3307⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3579,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1067 6),Z4120,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1769,Z2483⟩,⟨⟨Z425,Z3830,Z425,Z425⟩,Z1274,(R u70 Z1940 70),Z2730⟩,⟨⟨(R u70 Z661 70),Z3939,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1456,(R Z2142 u58 58),Z2899⟩,⟨⟨Z856,(R Z4020 u76 76),Z856,Z856⟩,(R (R Z1586 u91 91) u127 127),Z2330,Z3328⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3641,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1105,Z4156,Z1105,Z1105⟩,Z1829,(R u50 Z2547 50)⟩,⟨⟨(R u27 Z477 27),Z3873,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1321 u122 122),(R Z1979 u47 47),(R u50 Z2764 50)⟩,⟨⟨(R u7 Z700 7),Z3957,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1490,(R (R u43 Z2194 43) u59 59),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u27 Z916 27),Z4042,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1623,Z2351,Z3385⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3710,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1150 71),(R Z1874 u5 5),Z2613⟩,⟨⟨Z553,Z3899,Z553,Z553⟩,(R u27 Z1383 27),Z2028,(R Z2804 u114 114)⟩,⟨⟨Z751,(R Z3979 u76 76),Z751,Z751⟩,Z1513,Z2236,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z989,Z4077,Z989,Z989⟩,(R u1 Z1653 1),Z2372,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3548,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1039,Z4104,Z1039,Z1039⟩,Z1730,(R Z2461 u64 64)⟩,⟨⟨(R u1 Z370 1),Z3763,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1210,(R u6 Z1912 6),Z2700⟩,⟨⟨(R Z630 u69 69),Z3923,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1431,(R u57 (R u43 Z2080 43) 57),(R Z2853 u127 127)⟩,⟨⟨(R u1 Z806 1),Z4005,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u63 Z1543 63),(R (R Z2297 u47 47) u61 61),(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3596,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1077 6),Z4135,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1784,Z2487⟩,⟨⟨Z437,Z3839,Z437,Z437⟩,(R Z1292 u58 58),(R u70 Z1947 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z670 70),(R Z3943 u76 76),(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1477 u89 89) u125 125),Z2158,(R Z2907 u116 116)⟩,⟨⟨Z866,(R Z4026 u76 76),Z866,Z866⟩,Z1593,Z2334,Z3337⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3663,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1118 7),Z4162,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1843,(R u52 (R u50 Z2554 50) 52)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3877,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R (R u27 Z1345 27) u59 59),(R u71 Z1997 71),(R u50 Z2770 50)⟩,⟨⟨(R u71 Z720 71),Z3963,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1494,(R u43 Z2224 43),Z3097⟩,⟨⟨Z931,Z4046,Z931,Z931⟩,Z1629,Z2358,Z3412⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3718,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1156 71),Z1880,(R u123 Z2640 123)⟩,⟨⟨Z596,(R Z3903 u76 76),Z596,Z596⟩,Z1387,Z2042,(R u63 Z2811 63)⟩,⟨⟨Z760,Z3983,Z760,Z760⟩,Z1518,Z2240,(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z1000 u116 116),Z4082,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u65 Z1670 65),Z2378,Z3470⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
