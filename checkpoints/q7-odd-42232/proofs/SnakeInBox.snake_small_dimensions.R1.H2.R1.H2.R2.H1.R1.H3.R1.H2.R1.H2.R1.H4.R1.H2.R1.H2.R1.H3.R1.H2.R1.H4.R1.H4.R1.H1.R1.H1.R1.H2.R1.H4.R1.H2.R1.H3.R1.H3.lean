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
private def s2472829 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1835153) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 120410416455883) (lf 1153054011731607728)) (node (node (lf 1319057) (lf 136352327729216) (lf 1319057) (lf 1319057)) (lf 434227) (lf 12544182333624451366932) (lf 3260685)) (node (lf 7969822186296669536392) (lf 11584834534455804051498) (lf 139103322218653) (lf 3490133)) (node (lf 2886000675) (lf 11806208975238779568160) (lf 131407546245323) (lf 13422362629))) (node (node (node (lf 303109) (lf 116558433779736) (lf 303109) (lf 303109)) (lf 15906218155) (lf 7315628109) (lf 208915598770268)) (node (node (lf 46732801122323) (lf 138552693194836) (lf 46732801122323) (lf 46732801122323)) (lf 101716973625493) (lf 5973385289) (lf 3490073)) (node (lf 1286173) (lf 68723570860085) (lf 843875) (lf 3391851)) (node (lf 88253503491431971867082756) (lf 9445602264933595480224) (lf 8389501005) (lf 16912523388))) (node (node (node (lf 110512261243017) (lf 128654135607336) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 16040714443) (lf 141304224751809)) (node (node (lf 7822122132367603810436) (lf 131957099724906) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3825639465) (lf 123709622395033) (lf 3178801)) (node (lf 12684894365) (lf 103916399665309) (lf 7449927719) (lf 3424633)) (node (lf 783718705347707014) (lf 117111478853827) (lf 7584211047) (lf 14227767303))) (node (node (node (lf 148437156888582) (lf 109963645616186) (lf 148437156888582) (lf 148437156888582)) (lf 62126769446957) (lf 696403) (lf 3219847)) (node (lf 84628054252196339615170568) (lf 66524279021593) (lf 68725718556701) (lf 3522875)) (node (lf 106113677910173) (lf 4362592315) (lf 991345) (lf 3539327)) (node (lf 6789194545579406164104) (lf 1035941177349128326) (lf 1080995317645164718) (lf 10201735192)))) (node (node (node (node (lf 1335429) (lf 15704662122) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 129207314784459) (lf 679987)) (node (node (lf 1543675923) (lf 15034024008) (lf 1543675923) (lf 1543675923)) (lf 483379) (lf 120960776315076) (lf 3211535)) (node (lf 155033018785810) (lf 105016045559963) (lf 9298167940976408625308) (lf 3424599)) (node (lf 11208532131) (lf 141300197744825) (lf 130857723322570) (lf 1785861))) (node (node (node (lf 1351813) (lf 128653061865496) (lf 1351813) (lf 1351813)) (lf 12684992677) (lf 15906480331) (lf 1711436585126035516)) (node (node (lf 46732801187861) (lf 16107913328) (lf 46732801187861) (lf 46732801187861)) (lf 103366442524820) (lf 5973286937) (lf 3244315)) (node (lf 6241361947) (lf 35738221977629) (lf 7181492323) (lf 3309935)) (node (lf 99517413531813) (lf 5033746499) (lf 132507057873069) (lf 10200743943))) (node (node (node (lf 368657) (lf 102266661453876) (lf 368657) (lf 368657)) (lf 16040468655) (lf 114912858317001) (lf 141303956250849)) (node (node (lf 1677910035) (lf 138554572243056) (lf 1677910035) (lf 1677910035)) (lf 4362543129) (lf 1117015867454554264) (lf 3424565)) (node (lf 14832607389) (lf 106115557138605) (lf 16040911015) (lf 3187075)) (node (lf 1384489) (lf 954875284410613892) (lf 7449927727) (lf 1835015))) (node (node (node (lf 1302663) (lf 126456320278586) (lf 1302663) (lf 1302663)) (lf 106114751783081) (lf 679955) (lf 3350935)) (node (lf 119307280507029) (lf 101716973658265) (lf 123709890977997) (lf 3408193)) (node (lf 123708011454623) (lf 4362592303) (lf 991273) (lf 1187845)) (node (lf 828759099802173576) (lf 119310502125765) (lf 141303419363565) (lf 12080783412)))) (node (node (node (node (lf 1597575) (lf 16644186232) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 129207314768067) (lf 2039929)) (node (node (lf 82814444134824463330082835) (lf 136352864600136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840787) (lf 120960574849172) (lf 3326223)) (node (lf 102814874558611) (lf 103366643761306) (lf 123709622460577) (lf 3318163)) (node (lf 1351717) (lf 106115557105825) (lf 1941613) (lf 15435874309))) (node (node (node (lf 319495) (lf 98967321215016) (lf 319495) (lf 319495)) (lf 1433647) (lf 14832738501) (lf 140754468831420)) (node (node (lf 117108257235091) (lf 15705309290) (lf 117108257235091) (lf 117108257235091)) (lf 3825524759) (lf 66526426767385) (lf 3277089)) (node (lf 4093878293) (lf 68723570810925) (lf 811045) (lf 3391859)) (node (lf 810742502000967812) (lf 13624729795) (lf 139104396091565) (lf 12080021511))) (node (node (node (lf 1286289) (lf 14631206964) (lf 1286289) (lf 1286289)) (lf 12819226791) (lf 132506252353743) (lf 1157563659344281824)) (node (lf 87421443301523) (lf 8120639513) (lf 14765744330) (lf 3359031)) (node (lf 12819112095) (lf 139101174472861) (lf 925799) (lf 3416479)) (node (lf 3288670245) (lf 6912794691) (lf 132507192090799) (lf 15704342535))) (node (node (node (lf 1695903) (lf 138550948364346) (lf 1695903) (lf 1695903)) (lf 132503030833321) (lf 51132995625029) (lf 3514795)) (node (lf 119307817394325) (lf 136902151184553) (lf 139103053766869) (lf 3342661)) (node (lf 123708011454617) (lf 106115691405487) (lf 7583899689) (lf 10201636888)) (node (lf 58827831861283) (lf 972891882211819716) (lf 132507191877809) (lf 12886089792)))) (node (node (node (node (lf 873787397950718084) (lf 98966247473176) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365933) (lf 5167996997) (lf 16711884985)) (node (node (lf 84672462880915) (lf 126458065109076) (lf 84672462880915) (lf 84672462880915)) (lf 11363446580124630417428) (lf 679959) (lf 3277077)) (node (lf 120409073901723) (lf 35738222026797) (lf 1153045214430691488) (lf 3424613)) (node (lf 29140078370853) (lf 141300197630113) (lf 68726792478797) (lf 16107217008))) (node (node (node (lf 1368199) (lf 116559507521576) (lf 1368199) (lf 1368199)) (lf 4228243499) (lf 14027448523) (lf 909375)) (node (node (lf 117108525703317) (lf 128658296356966) (lf 117108525703317) (lf 117108525703317)) (lf 1396149973103722518) (lf 136903762026697) (lf 3195179)) (node (lf 10537361557) (lf 106115557187757) (lf 565285) (lf 3539315)) (node (lf 96218610196643) (lf 5704851525) (lf 1135037413930401964) (lf 12885426183))) (node (node (node (lf 1679533) (lf 131953475846196) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 132506252353737) (lf 1157561459784024256)) (node (lf 1253401) (lf 31339638497305) (lf 120960977551514) (lf 3522871)) (node (lf 855771900802187414) (lf 9298023808194401632412) (lf 8121098343) (lf 3383707)) (node (lf 101716168335497) (lf 127007486189767) (lf 131407411994799) (lf 16644104312))) (node (node (node (lf 139273) (lf 15033958464) (lf 139273) (lf 139273)) (lf 8855234388183685070992) (lf 48933972254741) (lf 3227913)) (node (lf 101715631349897) (lf 1116998273120764072) (lf 123709890928845) (lf 3162443)) (node (lf 8265006124671624741008) (lf 105565935485086) (lf 13355938164705535475786) (lf 12080685108)) (node (lf 129204361732267) (lf 972891882211803272) (lf 141303419117745) (lf 14228267092))))) (node (node (node (node (node (lf 548899) (lf 15435874321) (lf 548899) (lf 548899)) (lf 129205167055019) (lf 129206509478091) (lf 1153054011597390000)) (node (node (lf 1450129) (lf 138551351017536) (lf 1450129) (lf 1450129)) (lf 3959857203) (lf 12544200348022960848916) (lf 3293453)) (node (lf 7969822190145161576584) (lf 11584834534455804051482) (lf 139103053717709) (lf 3539285)) (node (lf 3422871587) (lf 11806208975238511067168) (lf 131407546245291) (lf 13422862408))) (node (node (node (lf 565253) (lf 14630977560) (lf 565253) (lf 565253)) (lf 11879686309) (lf 14027432139) (lf 208915598770236)) (node (node (lf 29139004497941) (lf 1835226) (lf 29139004497941) (lf 29139004497941)) (lf 103915996881045) (lf 8120901717) (lf 3522841)) (node (lf 2214830107) (lf 68723570860077) (lf 876643) (lf 3441003)) (node (lf 95119098552483) (lf 9445602264933327044768) (lf 8389500973) (lf 139271))) (node (node (node (lf 6198790635083801870468) (lf 131952670539816) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702699) (lf 16040714439) (lf 141304224686305)) (node (node (lf 7822230220957683957892) (lf 136355146301546) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3825639449) (lf 136904298930329) (lf 3211569)) (node (lf 14832378013) (lf 139100906021045) (lf 61029808365607) (lf 3449251)) (node (lf 1035920284480454790) (lf 117111747289283) (lf 7584210991) (lf 14228185172))) (node (node (node (lf 1302673) (lf 116560715481146) (lf 1302673) (lf 1302673)) (lf 62126769446953) (lf 5704933443) (lf 3227907)) (node (lf 84628054252200188107210760) (lf 106115288703145) (lf 1567303803253391388) (lf 3277117)) (node (lf 123705863954589) (lf 4362592315) (lf 925769) (lf 57349)) (node (lf 828759099802173604) (lf 1646665) (lf 1076488969238724782) (lf 11274616849)))) (node (node (node (node (lf 1597573) (lf 16107044881) (lf 1597573) (lf 1597573)) (lf 3020251173) (lf 120410416439491) (lf 203416228479026)) (node (node (lf 1812111379) (lf 126457259802696) (lf 1812111379) (lf 1812111379)) (lf 417827) (lf 990910679573102740) (lf 3244303)) (node (lf 155035032059931) (lf 103916399583387) (lf 123709890961617) (lf 3490135)) (node (lf 11476967587) (lf 106115691323553) (lf 130857723322538) (lf 1785989))) (node (node (node (lf 1613957) (lf 131951596797976) (lf 1613957) (lf 1613957)) (lf 15906218149) (lf 14027432133) (lf 141304224653533)) (node (node (lf 83417800140907063963435012) (lf 16644784248) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101167217803412) (lf 8120901657) (lf 3277083)) (node (lf 2214830101) (lf 68723839311925) (lf 6913024067) (lf 3342703)) (node (lf 6641602578041397330052) (lf 6644359235) (lf 139104127639757) (lf 10201653272))) (node (node (node (lf 630801) (lf 105565196386356) (lf 630801) (lf 630801)) (lf 11745452199) (lf 132505178595533) (lf 141303956250817)) (node (node (lf 1677910035) (lf 138555109113976) (lf 1677910035) (lf 1677910035)) (lf 8120705081) (lf 1117012018828214424) (lf 3473717)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 131407143297191) (lf 3219847)) (node (lf 26940786663461) (lf 954875284611965060) (lf 13503521126143666995246) (lf 1835143))) (node (node (node (lf 1433735) (lf 128655343566906) (lf 1433735) (lf 1433735)) (lf 132503030849705) (lf 1744981) (lf 3416479)) (node (lf 119307817394327) (lf 136901614280873) (lf 139103322218715) (lf 3440961)) (node (lf 106113677893785) (lf 516155) (lf 598057) (lf 1089553)) (node (lf 828759099802157192) (lf 119310502125705) (lf 132507192107217) (lf 12482723857)))) (node (node (node (node (lf 1335443) (lf 16912449553) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 981897982156300482) (lf 206716306915384)) (node (node (lf 10134659219) (lf 138551887888456) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 990910679573102740) (lf 3358995)) (node (lf 120409073885339) (lf 104466155389082) (lf 141302345375905) (lf 3514795)) (node (lf 29139809902627) (lf 141300197728433) (lf 7584194667) (lf 15436128358))) (node (node (node (lf 581639) (lf 102265856147496) (lf 581639) (lf 581639)) (lf 3288719403) (lf 15906480325) (lf 140754468700348)) (node (node (lf 99516339626131) (lf 16107962480) (lf 99516339626131) (lf 99516339626131)) (lf 1396149973103820838) (lf 123709622493385) (lf 3227941)) (node (lf 6241361941) (lf 68723570810909) (lf 7315677221) (lf 3424627)) (node (lf 1368103) (lf 111063963566275) (lf 1135039063399416012) (lf 12080701492))) (node (node (node (lf 1679505) (lf 15033860148) (lf 1679505) (lf 1679505)) (lf 16040452263) (lf 123709085556937) (lf 1157563659344281792)) (node (lf 83573018345606) (lf 35737953542185) (lf 120960977551514) (lf 3408183)) (node (lf 10671579287) (lf 139100905971885) (lf 991335) (lf 3441021)) (node (lf 97318121824421) (lf 12027736542807803314182) (lf 132507192058063) (lf 16107044871))) (node (node (node (lf 1695919) (lf 109964048269376) (lf 1695919) (lf 1695919)) (lf 132504104607917) (lf 51132995624981) (lf 3547567)) (node (lf 101715094446217) (lf 136902151184537) (lf 121510733455517) (lf 3162439)) (node (lf 7084274890716363292816) (lf 106115691405471) (lf 1925227) (lf 11274616837)) (node (lf 10994520702001000833058) (lf 936859236700815496) (lf 141303419347153) (lf 13422362641)))) (node (node (node (node (lf 1089541) (lf 102264782405656) (lf 1089541) (lf 1089541)) (lf 11879686315) (lf 6241755211) (lf 141303956054201)) (node (node (lf 1220629) (lf 128657088397396) (lf 1220629) (lf 1220629)) (lf 11363464594523139899412) (lf 581655) (lf 3375385)) (node (lf 120409073868947) (lf 68723839311931) (lf 1153045214430625952) (lf 3457381)) (node (lf 3020234789) (lf 7121298999747529801888) (lf 8389533805) (lf 16643981317))) (node (node (node (lf 1630343) (lf 14631108648) (lf 1630343) (lf 1630343)) (lf 7449468971) (lf 14027448519) (lf 25636487230)) (node (node (lf 117110136316053) (lf 131956831289446) (lf 117110136316053) (lf 117110136316053)) (lf 1396149972701069334) (lf 119311307448473) (lf 3244331)) (node (lf 12684861595) (lf 106115557187741) (lf 7315431461) (lf 3252619)) (node (lf 127004935774371) (lf 5704884293) (lf 1135039063399170220) (lf 12886007872))) (node (node (node (lf 918828892453732484) (lf 136351522422836) (lf 918828892453732484) (lf 918828892453732484)) (lf 35737416622121) (lf 8265082710607389065360) (lf 3162371)) (node (lf 48930482233365) (lf 66524279119897) (lf 14698496154) (lf 3359035)) (node (lf 1318945) (lf 9298010295745849426076) (lf 7584145481) (lf 3408255)) (node (lf 101716705222821) (lf 127007486173379) (lf 1080995317913796814) (lf 16912449543))) (node (node (node (lf 270353) (lf 126456722931776) (lf 270353) (lf 270353)) (lf 8855301943827497320592) (lf 51132995510293) (lf 3178765)) (node (lf 6789122479188201341064) (lf 1116998273120665752) (lf 139103322218709) (lf 3375445)) (node (lf 8265006124671490523280) (lf 105015844126878) (lf 13355938164705535475754) (lf 12482723845)) (node (lf 102815948431523) (lf 1663051) (lf 1153054011731837136) (lf 1785873))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436226662) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167022243) (lf 120410282221763) (lf 811091)) (node (node (lf 1712273) (lf 116561655005256) (lf 1712273) (lf 1712273)) (lf 3557187619) (lf 119311307415701) (lf 3326221)) (node (lf 7969822190145161560200) (lf 11584825526706189451290) (lf 139103053717661) (lf 3359063)) (node (lf 6644097059) (lf 11806208974138999439392) (lf 130307900137643) (lf 14227767301))) (node (node (node (lf 1122437) (lf 15033630744) (lf 1122437) (lf 1122437)) (lf 12685025453) (lf 13758980293) (lf 208915598639164)) (node (node (lf 46731190542357) (lf 15436824678) (lf 46731190542357) (lf 46731190542357)) (lf 846777897163456660) (lf 5973385241) (lf 3162395)) (node (lf 1946378261) (lf 68723570860061) (lf 811075) (lf 3457387)) (node (lf 99517145063587) (lf 9445602263833815416992) (lf 139104396091627) (lf 1187847))) (node (node (node (lf 7379382255801213173892) (lf 136350717116456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702695) (lf 1071971074416656582) (lf 141304224686273)) (node (node (lf 7822230220957885309060) (lf 138554169589866) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8120639541) (lf 136903761928345) (lf 3375413)) (node (lf 12684861589) (lf 139100906021037) (lf 13208364209366475784230) (lf 3506553)) (node (lf 1035923583082487942) (lf 117111747322053) (lf 7449960551) (lf 1785863))) (node (node (node (lf 1433745) (lf 14631256122) (lf 1433745) (lf 1433745)) (lf 91882494582086001678942224) (lf 5704933395) (lf 3293443)) (node (lf 84122774184073) (lf 106115288703129) (lf 1567320846287601692) (lf 3350935)) (node (lf 106113677910169) (lf 4362592303) (lf 925737) (lf 1089543)) (node (lf 792726454291169416) (lf 40136939708425) (lf 1974385) (lf 11275477032)))) (node (node (node (node (lf 1204359) (lf 16107315312) (lf 1204359) (lf 1204359)) (lf 4094009387) (lf 129206509461699) (lf 2040039)) (node (node (lf 5570207763) (lf 128656283091016) (lf 5570207763) (lf 5570207763)) (lf 417811) (lf 120960776315028) (lf 3260687)) (node (lf 102815008792731) (lf 104466222637226) (lf 141302345474265) (lf 3277149)) (node (lf 11476983971) (lf 106115557171361) (lf 129758144315562) (lf 1835013))) (node (node (node (lf 73735) (lf 136349643374616) (lf 73735) (lf 73735)) (lf 15906349229) (lf 14832771277) (lf 139104127525053)) (node (node (lf 83418980732527781374738436) (lf 16913219708) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103366241058964) (lf 66526426865737) (lf 3178785)) (node (lf 4093911069) (lf 68723839311917) (lf 7181459523) (lf 3482023)) (node (lf 774711505958748292) (lf 13356277955) (lf 139104127639725) (lf 11274616839))) (node (node (node (lf 368669) (lf 109963242962996) (lf 368669) (lf 368669)) (lf 12819226795) (lf 123709085573321) (lf 141303956119745)) (node (lf 204823) (lf 3825541145) (lf 1117015867454455960) (lf 3506485)) (node (lf 10805829787) (lf 139101174472885) (lf 15503777959) (lf 3375485)) (node (lf 2751782949) (lf 1630279) (lf 132507192090855) (lf 15435874311))) (node (node (node (lf 1695879) (lf 131953878499386) (lf 1695879) (lf 1695879)) (lf 132504104607919) (lf 51133264076883) (lf 3449251)) (node (lf 101715094462601) (lf 136901614280857) (lf 123709890977949) (lf 3522881)) (node (lf 123705863938201) (lf 4228341807) (lf 8121098313) (lf 1187973)) (node (lf 1400875) (lf 119311039013061) (lf 141303419363537) (lf 12483436602)))) (node (node (node (node (lf 1597587) (lf 16912621692) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 1053955576194228418) (lf 17249018073)) (node (node (lf 10403094675) (lf 14631469140) (lf 10403094675) (lf 10403094675)) (lf 11363464596172608782372) (lf 729171) (lf 3178773)) (node (lf 102815008776339) (lf 1548349) (lf 1153045214430691536) (lf 3375461)) (node (lf 2751766563) (lf 141300197728417) (lf 68727060930667) (lf 15704342533))) (node (node (node (lf 1122439) (lf 105564391079976) (lf 1122439) (lf 1122439)) (lf 3288719399) (lf 15906611405) (lf 139104060407996)) (node (node (lf 117110136283283) (lf 16644833400) (lf 117110136283283) (lf 117110136283283)) (lf 1396149973103820822) (lf 136904298930389) (lf 3227943)) (node (lf 6241624093) (lf 95507501207548606221221916) (lf 6644342821) (lf 3473779)) (node (lf 6912548903) (lf 1613893) (lf 1135039063399415980) (lf 12482723847))) (node (node (node (lf 1417373) (lf 126455917625396) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 132505178579145) (lf 1157563659344150720)) (node (lf 86871620378758) (lf 35737953542169) (lf 14765744282) (lf 3424567)) (node (lf 12819095707) (lf 139100905971869) (lf 843849) (lf 3539325)) (node (lf 101716168335525) (lf 113812943986883) (lf 132507192058031) (lf 16107233392))) (node (node (node (lf 927837191354318982) (lf 116561118134336) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607913) (lf 51133264076869) (lf 3383707)) (node (lf 119307280490633) (lf 136901614182553) (lf 139103053766861) (lf 3342663)) (node (lf 8264866511433774596240) (lf 105565935583406) (lf 59930565173291) (lf 11275378728)) (node (lf 10994736874783114616866) (lf 972888033719779464) (lf 141303419347121) (lf 13422960712)))) (node (node (node (node (lf 73733) (lf 105563317338136) (lf 73733) (lf 73733)) (lf 11611234469) (lf 6241755205) (lf 140754200232120)) (node (node (lf 29138736029715) (lf 131955623329876) (lf 29138736029715) (lf 29138736029715)) (lf 11363464596172608667668) (lf 1540279456575832086) (lf 3408153)) (node (lf 837756402579759250) (lf 33539064504365) (lf 1153045214162190496) (lf 3539301)) (node (lf 3557105701) (lf 9445602264933595545776) (lf 68727060930637) (lf 16644087928))) (node (node (node (lf 1122313) (lf 15033761832) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 16040730831) (lf 141304224751857)) (node (node (lf 117110136348821) (lf 136354877866086) (lf 117110136348821) (lf 117110136348821)) (lf 1515577) (lf 136903762026649) (lf 3260715)) (node (lf 14832345243) (lf 139101174472891) (lf 1603340847549022244) (lf 3375481)) (node (lf 127005338443943) (lf 97926090784102505085681668) (lf 1957999) (lf 13422362631))) (node (node (node (lf 385041) (lf 138550545711156) (lf 385041) (lf 385041)) (lf 62126769446959) (lf 8855378520966094717072) (lf 3187075)) (node (lf 84628054144109948558278664) (lf 66524816023593) (lf 1810525) (lf 3391803)) (node (lf 1297054836503805968) (lf 9298023808193998979228) (lf 7584145449) (lf 3441023)) (node (lf 97318121808009) (lf 927851487757353094) (lf 1080995317913796782) (lf 16912539772))) (node (node (node (lf 401425) (lf 128655746220096) (lf 401425) (lf 401425)) (lf 8855301943827497287824) (lf 12544200349672429731908) (lf 3195149)) (node (lf 7969714099905612644488) (lf 1531963) (lf 123709890928797) (lf 3391829)) (node (lf 2617548835) (lf 1581121) (lf 13355938164705535279146) (lf 12483338298)) (node (lf 129204227498147) (lf 181424519471170) (lf 1153054011731837104) (lf 1786001))))) (node (node (node (node (node (lf 1204357) (lf 15704342545) (lf 1204357) (lf 1204357)) (lf 837765199746654370) (lf 129206375243971) (lf 811059)) (node (node (lf 1204243) (lf 14631370824) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 121510330671253) (lf 3162383)) (node (lf 1269787) (lf 105016045559979) (lf 9298154428528259072156) (lf 3408215)) (node (lf 6644129827) (lf 106115691389089) (lf 131407411765419) (lf 14228168788))) (node (node (node (lf 1220741) (lf 126454038577176) (lf 1220741) (lf 1220741)) (lf 15906250925) (lf 14832738507) (lf 1711436585126035516)) (node (node (lf 46732801155093) (lf 15705260138) (lf 46732801155093) (lf 46732801155093)) (lf 103366442524836) (lf 8120901705) (lf 3195163)) (node (lf 4093878299) (lf 35738221977645) (lf 811043) (lf 3285391)) (node (lf 99517413499043) (lf 1597507) (lf 132507057873101) (lf 1187975))) (node (node (node (lf 237585) (lf 138549740404776) (lf 237585) (lf 237585)) (lf 12819243183) (lf 1712209) (lf 141304224555201)) (node (node (lf 1237015) (lf 136355548954736) (lf 1237015) (lf 1237015)) (lf 4362543145) (lf 1008925627771322520) (lf 3391797)) (node (lf 14832345237) (lf 139100906021021) (lf 16040911047) (lf 3539321)) (node (lf 1035923583015338118) (lf 918844288368394372) (lf 7449960495) (lf 1785991))) (node (node (node (lf 1695889) (lf 15033909306) (lf 1695889) (lf 1695889)) (lf 106114751783085) (lf 680003) (lf 3326211)) (node (lf 101715094462613) (lf 136902151184565) (lf 123709890978005) (lf 3375425)) (node (lf 123705863954585) (lf 532543) (lf 991305) (lf 139269)) (node (lf 828755251310133384) (lf 99135164195684672269221896) (lf 7584210993) (lf 12080021521)))) (node (node (node (node (lf 1335431) (lf 16643981329) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 129207314800843) (lf 2031846)) (node (node (lf 5570256915) (lf 131954818023496) (lf 5570256915) (lf 5570256915)) (lf 3959840803) (lf 118761551593620) (lf 3293455)) (node (lf 120407194837147) (lf 104466222637210) (lf 141302345474257) (lf 3342685)) (node (lf 93469629776035) (lf 141300197728441) (lf 130857655943338) (lf 1835141))) (node (node (node (lf 188423) (lf 138548666662936) (lf 188423) (lf 188423)) (lf 8707709976289488486564) (lf 15906513101) (lf 140754468831452)) (node (node (lf 99516071190675) (lf 15436873830) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163456660) (lf 66526426865689) (lf 3211553)) (node (lf 6241394717) (lf 68723839311901) (lf 7181459491) (lf 3359091)) (node (lf 810740302977712260) (lf 13624713411) (lf 139104396091597) (lf 11275395112))) (node (node (node (lf 9887797121271134814212) (lf 116560312827956) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452267) (lf 132505178595529) (lf 141303419248833)) (node (lf 188435) (lf 8120639529) (lf 121510733373595) (lf 3522869)) (node (lf 10805829783) (lf 139101174472877) (lf 130857387475110) (lf 3391869)) (node (lf 3288670247) (lf 6912811079) (lf 132507192090831) (lf 15436144742))) (node (node (node (lf 1433759) (lf 136351925076026) (lf 1433759) (lf 1433759)) (lf 106114751766697) (lf 48933972369429) (lf 3482023)) (node (lf 101715631349909) (lf 106115288604825) (lf 121510733455565) (lf 3547567)) (node (lf 123708011454621) (lf 516143) (lf 8121098281) (lf 10200743941)) (node (lf 58827831894059) (lf 119311039013001) (lf 141303419363505) (lf 12885426193)))) (node (node (node (node (lf 1597603) (lf 92369177608216) (lf 1597603) (lf 1597603)) (lf 7315234853) (lf 1679437) (lf 17249018041)) (node (node (lf 10403111059) (lf 15034122324) (lf 10403111059) (lf 10403111059)) (lf 11363464596172608782356) (lf 729111) (lf 3227925)) (node (lf 120407194820755) (lf 35738222026805) (lf 1013430876934635680) (lf 3391845)) (node (lf 3557072931) (lf 106115288670369) (lf 8389501035) (lf 16107044869))) (node (node (node (lf 1237127) (lf 109962437656616) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 8707854109071898132676) (lf 1153060608667254972)) (node (node (lf 99516339658901) (lf 16913268860) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674166186006) (lf 123709622493337) (lf 3309863)) (node (lf 10805813403) (lf 106115557187765) (lf 892965) (lf 3506547)) (node (lf 88859811084653856798556166) (lf 5704818755) (lf 1080994218401956012) (lf 12483354682))) (node (node (node (lf 1679517) (lf 128654940913716) (lf 1679517) (lf 1679517)) (lf 8781505959783715651750) (lf 132506252353741) (lf 1157563658807279808)) (node (lf 86871553228934) (lf 66524816023605) (lf 120960977551514) (lf 3506487)) (node (lf 12819095703) (lf 7084401006900703232156) (lf 843817) (lf 3359103)) (node (lf 101716705222823) (lf 127007083520195) (lf 131407411994831) (lf 16643981319))) (node (node (node (lf 1187857) (lf 14631305280) (lf 1187857) (lf 1187857)) (lf 7084346957107568115856) (lf 51133264076821) (lf 3178761)) (node (lf 119309428007061) (lf 864792845361676440) (lf 139103053766813) (lf 3408201)) (node (lf 8265006124671624773776) (lf 105565935583390) (lf 61030076801067) (lf 12080021509)) (node (lf 102816082665643) (lf 972891882211819656) (lf 132507057660081) (lf 14227767313)))) (node (node (node (node (lf 172037) (lf 109961363914776) (lf 172037) (lf 172037)) (lf 12684992683) (lf 7315497029) (lf 2072701)) (node (node (lf 46730922074131) (lf 136353669906516) (lf 46730922074131) (lf 46730922074131)) (lf 103916265447573) (lf 1777753) (lf 3424537)) (node (lf 981871590655615122) (lf 33539064504349) (lf 9445746396616225063072) (lf 3408231)) (node (lf 3557138469) (lf 9445602264933595545760) (lf 68727060930605) (lf 16912449541))) (node (node (node (lf 79791760605864921497911300) (lf 126455112319016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468967) (lf 13893198023) (lf 141304224751841)) (node (node (lf 6641530511650192507012) (lf 138553901154406) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362543157) (lf 136904298930377) (lf 3309867)) (node (lf 10805813397) (lf 103916399665325) (lf 1892455) (lf 3408249)) (node (lf 127005338427555) (lf 112713432342723) (lf 7584211051) (lf 13422878792))) (node (node (node (lf 385031) (lf 105565599039546) (lf 385031) (lf 385031)) (lf 35737416605737) (lf 8855446076609906966672) (lf 3195139)) (node (lf 84628054252200188107210772) (lf 66524816023577) (lf 68725718556749) (lf 3440955)) (node (lf 1297071879269613584) (lf 1564735) (lf 6912811049) (lf 3473791)) (node (lf 101716705222793) (lf 1035941177416278150) (lf 1080995317913600174) (lf 10200743953))) (node (node (node (lf 1187977) (lf 131954281152576) (lf 1187977) (lf 1187977)) (lf 8855301943827363070096) (lf 12544200349672429731860) (lf 3244301)) (node (lf 7969822190145161576596) (lf 33539064487979) (lf 139103322218701) (lf 3424597)) (node (lf 2885984291) (lf 11806208975238779568176) (lf 13355929156955920744490) (lf 12885991488)) (node (lf 129205167038635) (lf 113813212455107) (lf 1085498367919390896) (lf 1835025))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x233645a84a3112d 0x233e2a985611175 0x234645e8551118d 0xb2c42548cf919e) (w 0x129c44448d3858a 0x235e466861291ab 0x21fa46cc5611165 0xebc2c448db8596)) (q (w 0x237e336875291bb 0x1a2403048e18c42 0x197c3a5868891c7 0x188a472c00500c2) (w 0x23a62cd88e78656 0xc3a475c36b0c75 0x16ac02d48ed866e 0x1d6436848ef8b5a))) (q (q (w 0x19ea479c73d11e3 0x23d6027865b0e92 0x10442c648f7800a 0x196e32d800491f3) (w 0x19f602786610cf9 0x9440c748fb8d12 0x8b4214805a91fb 0x23ba47fc58b0b1e)) (q (w 0x13d402d4901868e 0x140cf88f49207 0x22cc2a888ae91eb 0x19ac3638296920b) (w 0x242606682b4920f 0x1352337c66f0e35 0x26c23f471b8236 0x24363a8873e9217)))) (q (q (q (w 0x1362487c4290c5d 0x165c2bc49118852 0x17342c749138a46 0x245e2e98074922b) (w 0x246629185930af5 0x1248dc2050b1d 0x1986330865f0a4a 0xa52487c427121d)) (q (w 0x1af248ec2830642 0x1b1a35ec6ab0e4e 0x1d0c3ae490d921a 0x19d633a86da923f) (w 0x1cec35a46db8602 0x1d5e3ac87568d6b 0x1d4437e49218e7a 0x249638986cc9247))) (q (q (w 0x16a338c6710e01 0x1cfc3094927869e 0x1bf637e89298cd6 0xbc4495c27503d1) (w 0x1b3e33986ce925b 0xa64494c9290d8d 0x24c613a83a4925f 0x1892499c8f10d89)) (q (w 0x1d3a49ac66b0e9e 0x24e639f89378ea2 0x120249dc31b0c49 0x8c00f893d88c2) (w 0x250613a83a2927f 0x1a24353c74b0d4d 0x1a92344c0610212 0x250e36086a58e92))))) (q (q (q (q (w 0x1b9a336c66d0e81 0x12224a2c6d10eb2 0x252627c8947878a 0x1a8248fc91f0c75) (w 0x16c402d494b8e26 0x1c5e3a88716929b 0x1ba4363c7510d8d 0x25461288074929f)) (q (w 0x1b224a9c8df0dfd 0x16bc4a648df91be 0x255e3ab871492ab 0x18d24acc34d0c65) (w 0x1824240495b8686 0x257e190830292bb 0x19a603086690d21 0x1a4617182750735))) (q (q (w 0x24c24b0c337054d 0x121c156493185c6 0x7c140892e92c7 0x166c311492f8042) (w 0x259e176861c92cb 0x1c224b4c7590e09 0x255c29e47098e86 0x25ae3ab874c92af)) (q (w 0xd9c31d496d8c42 0x25c6491873e92df 0x184a4b9c5970f29 0x128c49f49758596) (w 0x25e613a839c92ef 0x25360a184351299 0xaa248bc5d5122d 0x130428e497b869a)))) (q (q (q (w 0xbbc0b8810292fb 0x240e27b890292ff 0x26060a781570741 0x260e2aa8557106d) (w 0x2616445856b107d 0x15ac42149879306 0xd3c4814989911e 0x18ca4c5c62f0c62)) (q (w 0x240c02d898d86a2 0x262e4c585b10b5e 0x20da4c7c56b0f05 0x26264c485630aca) (w 0x16e24c8c4310791 0x264e21a805b0a02 0x230a493c351124d 0x148429188bd0b9a))) (q (q (w 0x18c42828954932b 0x10941e449978c66 0x1d2437c4999875e 0x1a3c38887288df3) (w 0xa5a394c0610b96 0xcac312499b814e 0x267e2b0880c933b 0xaf418a83a50fe1)) (q (w 0x268e2cb86209343 0x26961af83150741 0x1fd232dc65d0cb5 0x29c23f465d8ace) (w 0x23843a049a788c2 0x26a616d861291c3 0xa5233dc67b009d 0x26ae16b8283062e)))))) (q (q (q (q (q (w 0x24f24d6c3170701 0xa0415a493d814e 0x26c62a8880c935f 0x1824d9c0cd056d) (w 0x1d2c32f48fb91f6 0x12741f280e08cbf 0xacc48f86d487cb 0x26d62cb8622923f)) (q (w 0x1b4636887590d35 0xad24dbc8f30569 0x196a4dcc0cd06c2 0xa2415a49bb88ce) (w 0x15443068804937b 0x19ce33986ec937f 0x24a414e46ed8702 0x190c4cf8810853b))) (q (q (w 0x13ac319499f8c7e 0x270e32e88109383 0x20324e2c46108fd 0x130432e49bf937e) (w 0x271e230847c8cbb 0x27124e4c5bd0bfd 0x25a439e49cb8dfa 0x273e1fc87f4939b)) (q (w 0x184a4e8c3150c49 0xb7c30949d385a2 0x1bf423f49d5895e 0x1b563a186d48dfb) (w 0x276615989d78eba 0x17fa4edc5591009 0x21404186010c56 0xbe405d82fa93bb)))) (q (q (q (w 0x277e140829485f3 0x273a4f0c19d0529 0x273e042807f0ace 0x16224f1c96b0c49) (w 0x166c40649e58bc2 0x23862cd88e093cf 0x19ae335874f0c41 0x1824f4c3210c49)) (q (w 0xd8c31d468b8d16 0x1c04492829693d7 0x2496209858c8e03 0x18ea4b8c97108f9) (w 0x173440449ed8b7a 0x20c2c885970bfe 0x178c4ee4809810a 0x180c03280670b4a))) (q (q (w 0xf824eec0850106 0x19c1fb83f90782 0x1fe042807f0f4e 0x26da36cc6ef0db1) (w 0xad24dbc281058a 0x27c63a989ef8daa 0x27c24f9c5910c05 0xd9c140899d057e)) (q (w 0x1a7e3a1869e93eb 0x1c624fbc5550fe9 0x1d0c37f47198e86 0x18844a9847c93f3) (w 0x12724fdc59b0772 0x27da382c7590e0a 0x26c24fbc51d097e 0x26c630688050c92))))) (q (q (q (q (w 0x144029850913ee 0x183440280850102 0x156c03f87f480a7 0x139c400407f900a) (w 0x2772029c7fd00a6 0x26fc029863d0c1a 0x26fe141829480a7 0x27763fe84eb1001)) (q (w 0xb444e784c10fc1 0x1d0423e8613076a 0x18843a987430dfe 0x159c40687f51012) (w 0x1fe423084a30ac2 0x1ff426e880109ce 0x277440a80531022 0x12424e7c8050dff))) (q (q (w 0x25524eec0270056 0x10524fbc027028a 0x1d2434349fd875e 0x148429188b893ff) (w 0x280e11283569403 0x2816013802b091d 0x281e44285551131 0x261a4a8c03912a1)) (q (w 0x1cc43054a0985d6 0xa241b082b28e63 0x116a506c2c71417 0xc6c43e4a0f885e) (w 0x5140604a1190d6 0xd5a509c2ab054e 0x16a50ac05700b2 0x16a50bc4ff0a02)))) (q (q (q (w 0xdfa50cc5050a06 0x22cc433826306c6 0x12a424e4a1b907a 0x1bc1ba4a1d819a) (w 0x243c02d437586ee 0x1354268822d0276 0x287e278863306ef 0x288602b80550b6d)) (q (w 0x288e144836b0605 0x16d2379c7490de5 0x162a2d9c5b300b2 0x4ec47f45b58b22) (w 0x2262512c313061a 0x169c2c44a278aa6 0x193c22c86009453 0xcdc19d80c29457))) (q (q (w 0x2084020897e8187 0x227c24f88cd0956 0x5c42608102945b 0x4dc0ba4a2f8082) (w 0x289c44f4a31829a 0x28d6102830c9467 0x188a51bca31061d 0x228402d845513e6)) (q (w 0xc5419e833b0672 0x28ee22985169473 0x188a061c0930185 0x208251ec7510e9e) (w 0x13140814a3f819a 0x6341864a418082 0x291602080fa9487 0x153a523c18b0361))))))) (q (q (q (q (q (q (w 0x30c1cf4a49879a 0x30e2608171020a 0x18c2525c4c50c39 0x30c5174a4d867a) (w 0xc5418640c38082 0x293e101830c945f 0x1251bca370741 0x1e1c51c465f8cbe)) (q (w 0x28c0af4a398ff2 0x19dc01f80e101c6 0x1a1c39387490d62 0x1802343c0610d1a) (w 0x180a3a4c5fd085e 0x16543114a518a22 0x1d443a7896494a7 0x13c38886828e9f))) (q (q (w 0x295609982968d07 0x28e0518333052d 0x906120823f0565 0x18252bc2210411) (w 0x16a402d49ff93fe 0x25343194a598b4e 0x115c28d494d8c62 0x29762b0889e94b7)) (q (w 0x170444c8a5f8c1a 0x28f651e873e94c3 0x225a531c553113d 0x298444e8a658c9e) (w 0x29a62b3888494cf 0x299c1ce82f114b9 0x28dc515889c94d7 0xe7417787f914d6)))) (q (q (q (w 0x227c53485bd14ce 0x29ae533839d05e2 0x2272536c60d1131 0x16c3a48a6194c2) (w 0xcec3fc87870672 0x299e53385bd14d6 0x2986533827514c1 0x299e44e855114d9)) (q (w 0x1d443904a6b8c96 0x28ce5358a328e43 0x227c536c5611139 0x29ae5328a6b14df) (w 0xa54364c7430d91 0x22742a8889894e3 0x29b253ac27514e7 0xbbc44f8a371456))) (q (q (w 0x29ac3fc839d05e2 0x227452f8a72946f 0x28dc53cc27514ef 0x29ac3a48a76946f) (w 0x1fe43c3833b00b6 0x28de53c8a370672 0x22643068567113d 0x28dc535c8850aaa)) (q (w 0xbc453a839c946f 0x29d6519889914c6 0x10a421a84d11129 0x227413a84550c06) (w 0xcec19c805b0aa2 0x1e1c44c8a3314ea 0x1040824a338ff2 0x29e63068a3294eb))))) (q (q (q (q (w 0x1d4c53dc66d0c25 0x29fe1b7863a94fb 0x1c4c3ae86a10d0e 0x184c3a087450e86) (w 0x1e143e08a2d019a 0xf8c1be81c90fee 0x1f0c06a8687913e 0x29e453740d59042)) (q (w 0x29b2516ca650d43 0x227c1ce8a6f84ea 0x29e65198a2d0c1a 0x1fe448b89810d0d) (w 0x28dc53086a10f86 0x213c1778821057a 0x28b43068a7905c6 0x183444f8a6f1466))) (q (q (w 0x28f430946879466 0x30c0b480d48d43 0xb143c38a2d14c2 0x1a1c19b884f113e) (w 0x28cc30683a3112e 0x146444b40c3945a 0x30c309838d093e 0x180c3a184350e82)) (q (w 0x227451c84550ea6 0x183444f82c50ac2 0xcec02d8a2d1466 0x213c19c87f90f0e) (w 0x1c92061c687066e 0x297c44e40d58e5a 0x29ac51980c304ea 0xe3616189088187)))) (q (q (q (w 0xfda343c40f0889 0x10f430147258082 0x5ac1d2472d8bfa 0x14540b884ca8e83) (w 0x6240e349818a36 0x12fc02281e903d6 0x192c30e88970986 0xbc43068a6704ea)) (q (w 0x1f0c3fc83710f0e 0x227452e8a2d8186 0x28de20784d09467 0x40a516ca2d14c5) (w 0x29945194a398082 0x18042288896947b 0x28b444c8917147a 0x1fe41b8837300ea))) (q (q (w 0x28cc13a80c30f86 0x245e10d827a8187 0x28b60d281a90411 0x27f24ccc02b1331) (w 0x20451849fd884a 0x6ae01481aa9463 0x6b20d7c029035d 0xa40d841ad8052)) (q (w 0xf2e01583ca8363 0xf221e3c02b078d 0xe40e343c98056 0x70e01c81c2838f) (w 0x9ea0bbc08102ed 0x9c062427b8106 0x35e01b80d6818b 0x7120e0c0390381)))))) (q (q (q (q (q (w 0xdc06941c58072 0x5d6040817481a7 0x5ea022c0350089 0xd4021417b8102) (w 0x5e604081788087 0x9fa0b9c08102e5 0x20c13e427f8106 0x9de041827684fb)) (q (w 0x30213cc08304f1 0x9c05f40c1804e 0x1176042845c817f 0x116a22fc08508bd) (w 0xec1ef445b810a 0xf7601d83dc87bf 0x26421f0c03b07c1 0x21450749918056))) (q (q (w 0x245e0418916941f 0x2932519c2e712c1 0x8745234a3d8c82 0x2ae00f80aa948f) (w 0xef201fc01d007d 0xcc1e943bd8046 0x6de01881b687a7 0x2b20d0c0210341)) (q (w 0x1ec0ae40ad803e 0x57e03d815e82bb 0x24ba132c07d04c9 0xbd4520492f858a) (w 0x292e17a8a4a9483 0x25324c5c6451315 0x235c45a494d8102 0x293621a805a91af)))) (q (q (q (w 0x12331c6630009 0x199c00246658cca 0x199e340804e800b 0x13a33fc67f009d) (w 0x1a34030404f8d0a 0x18634780608d03 0x182a048c6930121 0x1cbc30546858e6a)) (q (w 0x1a3e399860a8d1b 0x182a349c7370c15 0x1c4c385460b8e72 0x1a8e37786a28e17) (w 0x242370c6ef0dc1 0x1d6434640918eb2 0x1b763a886dc8d1b 0x1a3a377c7510e61))) (q (q (w 0x1d2c35c468f8e86 0x19e639d86788d73 0x1aca34bc73b0d2d 0x1cec33146b38e76) (w 0x199e39386668cc7 0x1992340c7270d01 0x1c4403046658e22 0x16372800480c3)) (q (w 0x62027c6e5009d 0x1b400c4037806e 0xd601a801880db 0x6201cc0390031) (w 0x1a400c403b8076 0x1ae035801880d3 0x62372c7a70031 0x1edc00c47118f8e))))) (q (q (q (q (w 0x1c9e3d780188e27 0x62397c7cf0031 0x1ecc00c47318f56 0x1cd63df80188e67) (w 0x6239bc7d90031 0x1f7400c47398f96 0x1d0e3dd80188e77 0x623a5c7c30031)) (q (w 0x3403a40198faa 0x3e0078074801b 0xfa008c01100e9 0x11201fc079005a) (w 0x940214045804a 0x1d612189168087 0xd23a8c029148d 0x1db43724035804a))) (q (q (w 0x1c463c587108dcb 0x1c9a389c77d0e25 0x1e4c39747278eea 0x1cc63b887308e5f) (w 0x1cd2399c7790e65 0x1e7439b47358f06 0x1ce63c787388e6f 0x1d0a39dc7a10e75)) (q (w 0x1e1c3a547438efe 0x663cc80188e97 0x163a0d5c21d0355 0xeca3acc5890442) (w 0xb1c1bf476d8822 0xb4c4f0478b86c2 0x8a40d647a18506 0x24723d3c2ab0552)))) (q (q (q (w 0x62c0d547ab833a 0x16243ac85ba8357 0x1eac46f86228f5f 0x1eba3d9c3210b36) (w 0x162a3dbc3af0786 0x12ac41247bb8436 0x1f0e06688228f7f 0x20923dfc7bf1169)) (q (w 0x12c645a88890962 0x1f1e01480270555 0x1f2e2cd85971181 0x162a3e7ca590b11) (w 0x63a3eac20514b2 0x205a3ecc24f04a6 0xaa23eec2d1059e 0x17fa48bc0bd0696))) (q (q (w 0x81451249e187da 0x297618d837e948f 0xa241594a5f86c2 0x1e8618b87a094c3) (w 0x298e16782c51061 0x1bba532c5691075 0x15a44184a678a42 0x29be1dd847c94d7)) (q (w 0xcc1e980050de9 0x1bd6377875a800b 0x23ba53cc60d107d 0x2a06317863306a2) (w 0x2a0e41e85691169 0x1bba542c5691155 0x15a441f4a878506 0x20c42b4885a9513)))))))) (q (q (q (q (q (q (q (w 0x3400787109517 0x18c2546c7fd0022 0x140c547c8ef124e 0x1872548ca810a0a) (w 0xdac15a4a9385e6 0xc740cc8294952b 0x2a5e131837e863b 0x2a6640187cd11f5)) (q (w 0x2a6e23184650cb5 0x1e8254ec5511151 0xa0c18e4a9f9266 0x2a862df88ea863b) (w 0x287a551c3b91099 0x287e278862f13ba 0x2a3a552c8ef0c61 0x2a3e54084f509ee))) (q (q (w 0xdde31983770c5d 0x20e2553c23b0d11 0x15a44654aa98ad2 0x3401c4aab908e) (w 0x2a414b4aad8022 0x1a3a557c283063e 0x7f42c54ab188c2 0x2ad64a782969567)) (q (w 0x2ade231852d0d1d 0x7d23c9c60d0f25 0x21ea35ec1090d7a 0x41c26a4ab98b82) (w 0x2ade55b81f49577 0x210a55ec5231185 0x159c41b4abf8ac2 0x6360c682069583)))) (q (q (q (w 0x2b0e23184650cbd 0x1e3c4c585651165 0x10742404ac59002 0x29c2528469138a) (w 0x19ec353815d0212 0x97c4ff88e30d5a 0xe041bf823b0246 0x1ba418183010c76)) (q (w 0x1b1c33a87570ce2 0xd8c14186c50d9a 0x22c2563c2d3062e 0x2b1c3d04ac98b8a) (w 0x1f2456288791597 0x2b1641e87ff0f1a 0x225c566c4f106ed 0x22dc3c78801158a))) (q (q (w 0x149c3304ac59146 0x155c30688548cc3 0x21642e08854959f 0x2b4e291885695a3) (w 0x20c45358acf10b5 0x1b243d54ac5958a 0x42256bc75315ab 0x2abc14b8ad98142)) (q (w 0x2a414d4adb8506 0x83c36d86c495bb 0x1a9433d46db863a 0x27a418184df15b6) (w 0x24dc36e8aaf063a 0x1a963ae875b0d92 0x66408480a10535 0x61c2bb81f5009a))))) (q (q (q (q (w 0x1a3c33a83030602 0xa0c3a9874d0d92 0x13842d1867a8333 0x6644f4862309be) (w 0x1844ff86ab0d7e 0x1ffc190863b0d02 0x7d20ccc7c90f1a 0x61c10786830d7e)) (q (w 0xc0426f84e10aea 0x24dc36e89e90c46 0x6643ae875b0d1e 0x1e34141832108c2) (w 0x1b7a0ccc83d0ffe 0xc8411d830115aa 0x1a9431d45778506 0x1e3414183210aee))) (q (q (w 0x20f40cc82c10ffe 0x4220cccac506d6 0x15a43eb46a58d56 0x2b562b4880e955f) (w 0x7c00e80cd01c1 0x15d62ba81f495b7 0x1b6a56fc2730c05 0x3c39b46db8506)) (q (w 0x2b8e007872695c3 0x1c32572c2c3102d 0x1b7a271c4e30cce 0x4cc18182970d92) (w 0x108436d84e30252 0xa0c19089e90c46 0x2b9e35381088e1b 0x49404585770d11)))) (q (q (q (w 0x1d5c14b83030c76 0x1d4c3a686c90cea 0x1f2414183210e1a 0xb042bbc7ff0f1a) (w 0x664562883d06d6 0x1a260a181048333 0x34008800f0e65 0x108c22d4ac58fd2)) (q (w 0x2bae2d1862295d3 0xc0254ac2891529 0x2bb61918623041e 0x7d20ccc19910a5) (w 0x108433e4aef8d72 0x295618f8a5495e3 0xc0c18080a1154d 0x20f2553c283052e))) (q (q (w 0xa0c52a4af38ad2 0x2bd636e86e894ab 0x2fe09c8095017d 0x211a57bc6810d61) (w 0xdac4844af98ad2 0x2bf621f841495f7 0xf4a57fc43b08bd 0x2b0c37743ab8756)) (q (w 0x2b0e2b288c887a7 0xa5a580c5571175 0xb644cd48df91be 0xc843a7875a85b3) (w 0x2c1649b86d29607 0x8ec47185bf15dd 0x26fc180863b0326 0x1b2436e8757063a)))))) (q (q (q (q (q (w 0x2bbe37586e90dce 0xd8c18b82d31436 0x190431e88791166 0x1ffc3e4828305fa) (w 0xc844b24a1b907a 0x2c263648296960f 0x15d23d9c2c10f65 0x1ecc4594187830e)) (q (w 0x2a0c50d88b7107a 0x11ac2bb45758332 0x2b2a2bbc2d306c6 0x1ece3c687ff0f92) (w 0x225a565caf702b9 0x192c43c85770f66 0x20f450d88b70aea 0x12320ccc1991506))) (q (q (w 0x19e433f457589e2 0x1ece26e848c8aef 0x2a2a50dc0bf0921 0x10941e34a838332) (w 0x20c257bc3af1517 0x154442a4b0b8aca 0x2c3e5858858961b 0x2c46191859f0c45)) (q (w 0x20c2589c3250c49 0x2a0e0cc8a83159e 0x2a5a567c569118d 0x15945674a97862e) (w 0x227456688a8959f 0x2b363cc880d08c2 0xc7e141831f15b9 0x1272294c5290ddd)))) (q (q (q (w 0x147256ec033005e 0x285a58ac081010a 0xd3e5408aa5069e 0x123258bc5230d19) (w 0x13ec2494b1989f6 0x2c6e013802b0f0e 0xdb61b685c30c75 0xd3a54bcaef152d)) (q (w 0x21121a7ca810a02 0xf7255fcacf157e 0x18ea1eec3b1087e 0x22ec2e28acd0dea) (w 0xa0c1b585230c1a 0x1e64406834f1182 0x123237ac5650c9a 0x1bd45614acd89ce))) (q (q (w 0x50411683568deb 0x13ac28c862f0c66 0x18fc17e88a91587 0x227456382d8959f) (w 0x2b3c26184b51056 0x1e5c405887f062e 0x2b1e2b282830fa6 0x135c28d843908b9)) (q (w 0x8b41ab813b0282 0x13ac3178633142a 0xc5c1698a9688bb 0x204c464888306c6) (w 0x2a0c37a8ac70fb6 0x266a26bcabf0506 0x5c428c46f585aa 0x20ec40b84eb1337))))) (q (q (q (q (w 0x2a5e31f80cd142b 0x2a5c15a82c31429 0xdac31d875d0daa 0xa0c1a788410b7e) (w 0x285631f87750fca 0xbf450a8ac31075 0x19c43494a158c7e 0xee42918481152f)) (q (w 0x13ac22e8a811082 0x20dc05384611076 0x12d425f88171072 0x18fc50a849f0986) (w 0x211c3f287751086 0x2a0c17e8abf09ae 0x1e5c386445d8506 0x135e1608ad71016))) (q (q (w 0xc0431d823b11c5 0x1eac36286750eae 0x137c27086db0cfa 0xc8414189e90c46) (w 0x198c35f8ab68db7 0x28411d868b00c2 0xc74180863b0326 0x19d43ab891d052e)) (q (w 0x1b6c3a9874d0d92 0x135c16083210506 0xdac40587970fa6 0x29c07041938aca) (w 0x135e384849c863b 0xc0c2ce812909c5 0x1b744f486231622 0x1b6e1908283126e)))) (q (q (q (w 0x7d20c9c19308b9 0x29e2386c17f0416 0x1b6c3ad863b0b82 0x1dcc3f18561108a) (w 0x26a448682968db7 0x2b623b9c4af014e 0x1afc386829b063e 0xc0c34080610d56)) (q (w 0x1d3436486750602 0x18ec2df8b070ea6 0xa0c36d8b0306da 0xdac3d687e30642) (w 0x64e22e81931086 0x124a18fc4570a3d 0x41222ec0270056 0x4401b46db82e2))) (q (q (w 0x1041fa470d801e 0x27414382968fcb 0xad411e82b6921b 0x29e601988fa942b) (w 0x2a0629382850ddd 0x23d255bc33115d5 0xa1434748f5832e 0x3439c4ac38a4e)) (q (w 0x1352563c801001e 0x2b5e2738acf817e 0x27c44734aeb959a 0x295a4f8c3670502) (w 0x295e1878311049a 0x2bbe187821f0625 0xc3c189821f06b9 0x241e48386d29607))))))) (q (q (q (q (q (q (w 0x12944d34b1d856a 0x2c8637786d2963f 0xf82591c4590a3d 0x11641fb4b25875a) (w 0x29c3808480964f 0x16a594c461094a 0x16e2595c35306aa 0xaa2596c05700aa)) (q (w 0x8ac5264b2f8176 0xa9c3188633016e 0x1a343a64a4d8552 0xeec1db88f69663) (w 0xfd457f83f89667 0x2cd62d2858895ff 0x414080814f02ed 0x2ce62a8872e966f))) (q (q (w 0x1c9a59dc2630f15 0x2ce400c4b3d8aae 0x1494293865a9673 0x2d0613a81ea967f) (w 0x1e3c5a1c45907f1 0x940148b40968b 0x2d262b38782968f 0xa625a5c5690e4d)) (q (w 0x15a439b4b4d88f6 0x2d461b382b2969f 0x162a5a9c9dd0e95 0x90431d4b558406) (w 0xc84350436f86de 0x6f4134825696af 0x2d6e0f2877496b3 0x4c609a81311389)))) (q (q (q (w 0x4b61c1812d06fd 0x2400384eb0e21 0xb6c3b94b5d8016 0x2d8619b830c96bf) (w 0xaaa5b1c5510031 0xd341564b6585ce 0x1cf25b3c0270052 0xa45b24b698d1a)) (q (w 0x1b8c19a4b65804e 0x158400c43358cce 0x1b6a5b5c7370dc7 0xb143b8879d0986) (w 0x9c01282bd0586 0x9c01286da96db 0x1b4c36387aa8db7 0x2db414480cd056a))) (q (q (w 0x2c00480070e4e 0x1c17882f30e62 0xdac30e800b0012 0x29c58e4b6f8c9a) (w 0x130c3c38731019a 0x240038b6f096a 0xc841b582890016 0x2a9c2714b1d96da)) (q (w 0x2bb431d8a550842 0x1b1c36e875713d2 0x184c39f873d126e 0x1dac3b2801b0d42) (w 0x2a9e190836b0512 0x137423b845d0e95 0x127c0058009000e 0x1b5424b82b496df))))) (q (q (q (q (w 0xa245b789e90ea6 0x4a433d4b6f86d6 0x27a431189ff0842 0x18ec120830315da) (w 0x1d5c47886750ea6 0x2dbc14b86c50d92 0x2db458e8737154e 0x2400d80070642)) (q (w 0xa243b587650016 0xb8c5a54aa786d6 0x1c01482ab163b 0x2dbe013800b0012) (w 0x2d225b8c4df0c41 0x2dd636d8b738982 0x2dbe5538b6f0ef1 0x1de45b78b650f39))) (q (q (w 0x2a9e3be878f154e 0x1c3a584b51635 0x118458dc00b0012 0x1b6e17986da96cb) (w 0x24225b7c5210f25 0x2dbc5bbc6ef0da6 0x1ccc5b686db0e62 0x24003800b16ce)) (q (w 0xad418a89068db7 0x1c4406680a71382 0x2d9436d84c30e62 0xdac1448b6d1636) (w 0x2d9c39986410efa 0x1e3c00480070016 0x240058aa70e76 0x19841e946db800e)))) (q (q (q (w 0x5f412080c911c6 0xa6431d82b50566 0x1cf4363875711e2 0x1d9400d89a90e7e) (w 0xb441b582890ed6 0x1cdc39980a7095e 0x2d9c0058009000e 0x1c004800b0e76)) (q (w 0xf4e27d89dc8193 0x1cec064874b0f1e 0x3260058009000e 0x263a399c4a30c25) (w 0x263e01580251686 0x1c004800b169d 0x1dd41778b7493bb 0x3243b8878f13ba))) (q (q (w 0x1df455386db0e6e 0x3260058009000e 0xa6236dc64512f1 0x14e414c477d8a62) (w 0x182c33886cf0902 0x127c5a245398d26 0x19c601580250c26 0x19c439e88f11365)) (q (w 0x79417781b30e62 0x1c0148275168e 0xa04012800b0012 0x273424e4671858a) (w 0x19c437149798c26 0x2d240058009000e 0x2c00480071696 0xcdc58e82a48ce3)))))) (q (q (q (q (q (w 0x1c01486710ef2 0x324013800b0012 0x1dd41788b468193 0xa962a887990aae) (w 0x1e4a338c8df0c45 0x326064879d054a 0xada152c64b0c39 0x18ca368c0e10da2)) (q (w 0xc54195873b0c7e 0x1e4e0058009000e 0x1b1447883670569 0x124c3c380a7052e) (w 0xa0415f802b004e 0x3243bf832b019a 0x129438089a68927 0x123c3a54701814e))) (q (q (w 0x9c24984dd0e02 0xcac14082bf0056 0x1c004800b0e76 0xf92249c0c90efe) (w 0x1b1436689691296 0x11841f2cb29052e 0x12fc3c38783014e 0xcac249849f096a)) (q (w 0x2c00480070e76 0xa04064877f057e 0x29c1f24493819a 0x1e4a1f2c461094a) (w 0x124c064877f16ba 0x37c0ad85188f07 0x1b3439a894b097e 0x1c0414b83e509ba)))) (q (q (q (w 0x2c6c05384a50f06 0x1c06684930c7e 0x1dfc15f800b0012 0xf963c782810192) (w 0x124e4ce893912e9 0xf9439b83d30e76 0x1c00580090f1e 0x1cdc25580c90efe)) (q (w 0x2c004800707ca 0x1b36195877287a7 0x1e1c25780a71395 0xafc1f2873707a6) (w 0x2400580c90efe 0x1dcc5a943d3800e 0xa040058009000e 0x18cc32186e28f07))) (q (q (w 0xf4c26e8783062a 0xafc1f287370f1e 0x2c00480c90efe 0xedc3314783800e) (w 0x122c2598b488f27 0x1d2c26e802b004e 0x1cdc3c1873b0d9a 0x1dfc15f828107ca)) (q (w 0x1c00580090192 0x35a1e9c78f07a6 0x1c0808105029e 0x1c420a7c027004a) (w 0x1c25b845d09ce 0xf4c3b8800b0012 0xac0128b4287cb 0x15842b387990e6a))))) (q (q (q (q (w 0x1cdc0058009000e 0xae0058009000e 0x26b2366c5bf0c75 0x2d6a3c1c2bf06c2) (w 0x6cc0128029039e 0x2dcc01541cf84b2 0x2c00480070e6e 0xdfa015c3d30ee2)) (q (w 0x299c36949a78656 0x183439781b50566 0x1e1c2308281057e 0x53c17a872707ca) (w 0xf4c3b8802b0986 0xd9c0058009000e 0x269a015c0c90efe 0x19cc14a82b30396))) (q (q (w 0x1d840a7c6c90daa 0xd9c14082bf0eba 0x9541bc41cb8656 0xf96502874a87a7) (w 0xdfa4d6cb3d0e5d 0x8441bf41cf839e 0x1e3a108c327052a 0xc540e7402b8056)) (q (w 0x1dfc0138029055a 0xacc01587790192 0xbb40668730839f 0x2400380290556) (w 0xac3bc80270016 0x27541f249b3856a 0x1dfc0058009000e 0xba45a543e58192)))) (q (q (q (w 0xa415583e50ee2 0x9c0058009000e 0x1cdc1f2c02b0ef2 0x73c375866d1366) (w 0x73e0058009000e 0x98c3cc898f0f1d 0xbac18a872706fe 0xf943ce82ab055a)) (q (w 0x1b5436c86eb0e8e 0x240038029039e 0x3243bf80270016 0x1f1a0e7c02b0ef2) (w 0x1dc60158779057a 0xd9c3bf41cf839e 0x73e0e787998192 0xae23e3c3150559))) (q (q (w 0x272e39889b3819a 0xa44e6c3430559 0x85447d49dd804e 0x188c31d837f046e) (w 0x1d1c49b87570ce6 0x6c1f2873f0e7a 0xd9c3b8876b0eca 0x137c27080c90efe)) (q (w 0x1cec26e845d0f0e 0x73c144871313ba 0x24005802b0ef2 0x263c393401b800e) (w 0x2c00d879d05d6 0xc5415580070012 0x1de40138029055a 0x18344d6401b8056))))))))) (q (q (q (q (q (q (q (q (w 0x19b41f2879d05d6 0x1cec00d86250ea6 0x73c144871313ba 0xaac00380090016) (w 0x9c01482ad062a 0x1dd200dc02b0ef2 0xdfc3ce826305d6 0x1d54336867307ca)) (q (w 0x1dc401587790ea6 0x2594064877f06ce 0xab418a801b0032 0x1cec01380290556) (w 0x73c144871313ba 0x24005802b0ef2 0x146a00dc78f000e 0x186415541cf82b6))) (q (q (w 0xac3bc80270052 0x22447b43e58036 0x9c01487c68113 0x792013c02b0ef2) (w 0x1bba22ec0250052 0x1cda389c28d08ca 0x2400383e51696 0xba44e547658016)) (q (w 0x1d9422e81eb0366 0x19cc013837f04b2 0x184c39e874711e2 0x3243bf80250052) (w 0x127c3b8802b0ef2 0xf9439b87990036 0x1e0058009000e 0xa52004c23506fd)))) (q (q (q (w 0x22005c18302fa 0x24dc3744009847a 0x1272012c6230037 0x16f42c5402788c2) (w 0xae22885fa8053 0x146a064c5c50c75 0x17645aa41838bd6 0xf9625f82a4846b)) (q (w 0x11760cb82850531 0x6560cd819511ed 0x37a1a7c647069d 0x11641f940df839e) (w 0x1d962e6854e839f 0xe401d85530e5e 0xedc47a476b800e 0x1c1a747718776))) (q (q (w 0x1dd60a382a8869f 0xaa415682eb0359 0xe923bfc1470ef3 0x1c322834d129a) (w 0x9cc0d682a68f0f 0x1e1e1a6878704ea 0x1cda3c7c13d023d 0x1e1e3c382e7163a)) (q (w 0xb8c39b856f0e4d 0x50c319472785ce 0x1c9c1d24799869a 0x1e1c00c834d0f32) (w 0x1e1c39380188f33 0x16dc11582a68e4f 0x2a943c38631086a 0xd3439386e50f32))))) (q (q (q (q (w 0x1c9e1a68633000e 0x51c50c8a4d0181 0x1b9415382a90446 0x10d42db46e5800e) (w 0xd3437289588f33 0x89c31846e58e4e 0x1c9c37282e304f2 0x1c3c3834d00d6)) (q (w 0x1cdc3c386e28dcb 0x81a372c6e50c82 0x190c3174727843a 0x29ec375478789f6) (w 0x1f1e21284128f3b 0xf1a47ac4bb01f9 0x155439a48f78866 0x1c480494d8e5e))) (q (q (w 0x23be00388ee9203 0x16a47fc00711fd 0x1c481405b800e 0x2596003898a9207) (w 0x2552493c007124d 0x1c4c94955800e 0x263e00389969317 0x29624c9c0071425)) (q (w 0x1c5124997800e 0x272e0038a16935b 0xea4eec0071431 0x1c01c403b800e) (w 0x1b6003806c8073 0x1a201bc007006d 0x1c3e74069800e 0x1ae003806a8f9f)))) (q (q (q (w 0x1f52502c007148d 0x1c55647d5800e 0x285e0038a8e9427 0x2a421bbc00706ed) (w 0x1c5524a19800e 0x1c36003870c944b 0x23ea003c0071655 0xafc1594a4784c2)) (q (w 0x343984a4d8502 0x1cc63f0800f0022 0x296605a80bd023d 0x299e22c864f0a3d) (w 0x29ee31d823711c5 0x2a3e22c84b30a29 0x2a4647783550c65 0x18cc317834712a9))) (q (q (w 0x25541a28630954b 0x2a9e55285011396 0x2ab621a814900b5 0xc4c0a4821f00b5) (w 0xc9433d4b1b861e 0x2c7631086250b3a 0x160411588fd1359 0x2cae116805a91fb)) (q (w 0xd0619f834100b5 0x5145954b3d854e 0x1632595c2ab054e 0x2bd41804b43840a) (w 0x1e2e1b082890f16 0x2a2a57ac0150181 0x164c2bc48dd91ba 0x2d161a1830c9517)))))) (q (q (q (q (q (w 0xfe25a3c2750bf9 0x7925a4c3f7164a 0x2ec2464b4b8376 0x41404980d6969f) (w 0x145c4004b538206 0x273c5aac0850102 0x46c26c49cf8aa6 0x2d7600d838096b7)) (q (w 0xdfa5b2c11b0621 0x29c4ae4b67842a 0x1ff23b9c2db0ee6 0x214040851b09d6) (w 0x257620884d08ffb 0x1ff25b6c3671211 0xcb41bf47fd933e 0x2dbe18d8622933f))) (q (q (w 0x23863fe88e11029 0x12943fe89fb1029 0x2d524fdc4610fc2 0x274c4088053097e) (w 0x27ec3fa87e1094a 0x172431d48e191c2 0x1e9403b88e306d2 0x27ec404880493f7)) (q (w 0x188420f82190cfa 0x24dc3ab847d0c4a 0x1cfc39e80a51246 0x1fc416f89d50dfa) (w 0x2034324864f1022 0x205403b876911c2 0x11843f084a50ffa 0xcb42cf86a0900b)))) (q (q (q (w 0x20261b3837e8b3f 0x1ff440a864f13cd 0x1dc1b38a7a91c3 0x202410a867d0f4a) (w 0x1cf43ab80770ed2 0x202630987470ce6 0x1a8440488e10fe1 0x29fa404c7fd102a)) (q (w 0x15bc01f48e18b86 0x19e4358815f01c6 0x2034470868b0d02 0x1e9403b87f10c9e) (w 0x1da447d456f819a 0x18ea03bc0770f4a 0x1dc1b282b9047e 0xf8c404856f065a))) (q (q (w 0x252c06685170996 0x1cf43a2875711e2 0x11ac04280810c26 0x138426e87e1094a) (w 0x1ff440a880509be 0x15be3f082d10c22 0xcac140890716d9 0x1da340c2c9014e)) (q (w 0xae41bf800904c2 0xb2406686d30dd2 0xaa2004c74f06ce 0xc3c08d80c10c2e) (w 0x2418a831b0fda 0x20341bc86810fd2 0x204432686490fe2 0x138426f8a8d0ade))))) (q (q (q (q (w 0x18c0288067100a 0x1ff440a846b00ca 0x14c28d40098fc2 0x14600480850102) (w 0x20428d86ff13b5 0x1444088009010a 0x24dc4f9862080a3 0x137404280830e7e)) (q (w 0x28ac1af89ec80c7 0x184c3f882bd0746 0x1294041808113aa 0x2044028880d0fc2) (w 0x11ac0048b150996 0x20343fe881500c6 0x146004805300a2 0x275430989a10c49))) (q (q (w 0x1d743ad866d126e 0x1374029881100a2 0x1f8425280830102 0x146c3fe88150012) (w 0x2600480850102 0xae2028c25d148d 0x130c28b40638596 0x24042808100a6)) (q (w 0x14c4e7881080a7 0x196270862480a7 0x19744084067865e 0x2600480530986) (w 0x2c5425a84b31385 0xa5a029c0090ff2 0x1fa03bc32b0502 0x14c324880d0c1a)))) (q (q (q (w 0x1fe42b38811096a 0x4bc1c0407f8012 0x1fd425989ce8103 0x2600487f900fe) (w 0x14c00489b11021 0x14e2d2862e8013 0x6c2004c0091001 0x1fe0f581e90312)) (q (w 0xf22041c21304c9 0x278c31d4085875a 0x986140838c8427 0xe3636288f114c1) (w 0x29d215bc281056d 0x15be17484bb0176 0xab232ec3611379 0x8142c546b18176))) (q (q (w 0x1d3e0c581ac8dff 0x29323b4c64b1525 0xc8431147a586ce 0x2ec17482aa8fc3) (w 0x1fb618d8b3a8fd3 0x1fc605382c3052d 0xcac3fac2bf13bd 0x1ff61b58a608ff3)) (q (w 0x1c0a19ec33d0c65 0x3c50946a38d46 0x200600489508e07 0x3c00680110e85) (w 0x4439747438012 0x1cbe004800f001a 0x10ee1fa843b07f1 0x632393c18b0e4d))))))) (q (q (q (q (q (q (w 0x83c0c3418d8496 0x161d48004830f 0x2a62107c5231515 0xafc4f848058f22) (w 0x64e14981929013 0x6523b8c0210ee1 0x12bc3b941958042 0x176c03985dc8ee7)) (q (w 0x2409c805a8bb7 0x20361648b6c8bbb 0x20fa0ccc2930331 0x155c41d48118aca) (w 0x1c0e0048702902b 0x1040f4495184a6 0x26c602081ea9343 0x26f644585631175))) (q (q (w 0xfd41fb842b0791 0x211a4e7c3e11387 0x3439d49db8aae 0x1cee004800f0022) (w 0x224a4efc5511191 0x241c48449e38aaa 0x11fc26e80de920f 0x1b4c36b89231296)) (q (w 0x29c25282c31212 0x37e1408461019a 0xd724f3c9df117d 0x10c428449f1828a) (w 0x266426d84d1027a 0x10e4211845e8863 0x27ee216850893e7 0x284e2a885631115)))) (q (q (q (w 0x210a523c555111d 0x22ea545c5570aa2 0x2a2e5458a8d9022 0x1c36004800d0e19) (w 0x213254ccb0d10b1 0x2c3642c88550ab6 0x2c562aa8551111d 0x21b259dc0970239)) (q (w 0x1542844b558b36 0x2dce0ce883296db 0x2dd6436855110d1 0x21225bccb310c41) (w 0x15544264b7b8512 0xfdc1d6899096fb 0xbcc178804307f2 0x116425f82a50a2a))) (q (q (w 0x9b42fe4b7f8012 0x16c47e806a9703 0x104420481130236 0x6ec0f34b838012) (w 0x27ac4b58b6e970b 0x86e10d8276970f 0xaea5c4c0d100d1 0x2ba215dc36b0512)) (q (w 0x2df442a4ae98872 0x2e2e17a8a7496fb 0x77e00481df0085 0x55c04c4b8d9692) (w 0x2e462b3884c971f 0x13225c9c55310a9 0x158442c44c98082 0x2e5e2cd8b6e972b))))) (q (q (q (q (w 0x2d1a5cccb9510b5 0x44c1884b9b8c9e 0x2e7e0aa84d4973b 0x145a5d0c13f02e5) (w 0x2cea2f9c5190be6 0x43c26a4b3b82a6 0x24204805b09da 0x5c20682089747)) (q (w 0x2e9617882a4881b 0x285e0048641142d 0x2a460048a910c5d 0x16342c4824f040d) (w 0x13e427e805a840f 0x12cc1e34ba78012 0x6c21e3c48d0922 0x4f459d4ba980b2))) (q (q (w 0x240088ae29677 0x60e2f4818295c7 0x2eae00488ef0b15 0xd0200dc01b16dd) (w 0x6d445743418012 0x2ebe1b3887e975b 0x2b86004801115c1 0x18c45d8c22b0559)) (q (w 0x6c25d9c009000e 0x13bc02d4bb58452 0x153a5dbc00909e6 0x1cca5dcc5d307b2) (w 0x1e3a5b4c46116d2 0x1e3e188830d02aa 0x23ba480c0091201 0x2447f48ef8012)))) (q (q (q (w 0x16e004805a91ff 0x10a022c0090089 0x2448140438012 0x259600489649207) (w 0x2552493c009124d 0x244c549558012 0x263e004898e9317 0x265a4fbc00913ed)) (q (w 0x244d649978012 0x272e00489ca935b 0x424eec00913b9 0x2400640118012) (w 0x3e004800e801b 0x28123e7c0090f9d 0x243ea4a058012 0x287e0048a1e8fab))) (q (q (w 0x28621bbc00906ed 0x245124a198012 0x1e0048006944b 0x2a921a7c009069d) (w 0x245534aa58012 0x2cf60048b3c954f 0x2c6a595c0091655 0x245564b1b8012)) (q (w 0x2600488fc955b 0x2d9a47ec5531511 0x1ca431d42198432 0x2a263218aa68e53) (w 0xbe615382f90559 0x16a553c34513b9 0x16a5b3c347068a 0x47a5ddc33b0672)))))) (q (q (q (q (q (w 0x15ea5dec31102aa 0x1d6c390868f05fe 0x16bc00342ff8eba 0xa9a5dfc6330c5e) (w 0x8ac3cc4bc1834a 0xd34153863112b2 0x4cc21080888f33 0x239c10882970016)) (q (w 0x19cc15982b5133a 0x1d8436486d5126e 0xa0431d875d0eb6 0x1a005c32b057e) (w 0x226318862f0a06 0x2f0e16882cb1039 0x2f161bf894f0529 0x85453d812f15e1))) (q (q (w 0x269c1c088e7133a 0xcac37587530eba 0x150c295800a842b 0x102402d400b86ce) (w 0x14ae26a84d10226 0x150e1a5834900b5 0x27fa578c4af1351 0x50c02d4bc78b8e)) (q (w 0xbc41ce839f04de 0x16c09e830e9793 0xc325e5c435044e 0x50c02d8bcd8442) (w 0x10d43208bcb0742 0xbbc0b880fe9797 0x2f3e13585fe81ff 0x2e9c2464bd18ba2)))) (q (q (q (w 0x88c13c4bd3896e 0x79c111827a84f3 0x51c060427b83d2 0xc0c26e8aba97ab) (w 0x5040b94bd79276 0x81e208820697b3 0x9da359c6b30cfd 0x2f6e30085fb044e)) (q (w 0x7825eec32b0701 0x15a45604bdf84d2 0x2f864cc83f29583 0x412157c1a9055d) (w 0x25f2082c0410982 0x6945c2497d88b2 0xfcc21183b2970b 0x265c46e4be3877e))) (q (q (w 0x24a414b47cf8f9e 0x1244244809b093e 0xd4c2d8863091bb 0xc7e327831e9253) (w 0x2f9602b805906b5 0x25e0a9809701ad 0x2e725f3c25106f1 0x162c2d389970682)) (q (w 0x2fa65b1872e973b 0x2fae08981450621 0x20925f6c5611191 0x3025f7c897094a) (w 0x2fc615382ad05d2 0x2fce46485611195 0x22fa5fac55b117d 0xbac15349db93b6))))) (q (q (q (q (w 0x224c5fa88c897ef 0x2fe61758bc097eb 0x218a5fdc2e5165d 0x249c31a4bfd88c2) (w 0x2eb65d6883c97ff 0x257a600c4611139 0x235445a495f8506 0x301609c811c9807)) (q (w 0x301e12a824d0b15 0x2264604c5571071 0x23142c988c89817 0x8040c74c0d8f96) (w 0xd62608c251181f 0x188a609c05700b2 0x1b843054c158f96 0x301604a8c048dc3))) (q (q (w 0x305e46982bf1101 0xaa200cc00d0031 0x15844364c1985d2 0x30762df8a109837) (w 0xc0a5b9cb731091 0x21fa60fc283062e 0x3086439887b0ab6 0xab256dcadb0edd)) (q (w 0x128c4424c238a86 0x72c42c4c25894e 0xab20e5c84310fe 0xa245b44c278682) (w 0x30ae039837a9853 0x212a616c5430551 0x1472617c3210636 0x206a1c4c3870712)))) (q (q (q (w 0x1c46154c31819a 0x51c0a482ac9857 0x30d623088a09867 0x178261bc4ed00b5) (w 0x7fc2c5858d081e 0x9844174c39980e 0x7fc2c64c3b90ba 0x934123822e987b)) (q (w 0x22ec2e288c0987f 0x17042df88b89883 0x268c5084c419882 0x139c4c849a38c4a) (w 0x311627889909887 0x2dea623c4a7103d 0xc841824b7b8502 0x312e0b48a669893))) (q (q (w 0xab2626c36710bd 0x11044fe4c4f843e 0x21ec2a8887e98a3 0x31560d482a698a7) (w 0x1a262bc553117d 0xbbc0bb4117822e 0x20ba47ac8f50202 0x3166450885d127a)) (q (w 0x2d8a62dc2c5052d 0x3176006872f001e 0x317e2c4824f0b19 0x21d2630c2fb0f4d) (w 0x24c01b4c6386c2 0x68635981a08127 0x7d2359c32b10bd 0x7d618283030472)))))))) (q (q (q (q (q (q (q (w 0x319625184ab1041 0x319444f84a51059 0x214c49e882498cb 0x8941ad4c67912e) (w 0x2ae655c887e98d3 0x1232635c267045d 0x54c2694c6d8172 0x21a41b1887a82a7)) (q (w 0x2e865d0851898df 0x311a638c4b7169d 0x1acc4244c478956 0x6d450646b3985e) (w 0x31ce2e089ea941b 0x25ae49d896b13d5 0xab415382ed0181 0x317c51b89e498eb))) (q (q (w 0x31de0388c0493cb 0x31e626884d513fa 0xb341b589d911d5 0x20c440c81b50b82) (w 0x2dd40c9885910aa 0x2a0c43341b596f6 0x20cc2ab886893b3 0x303e607800e98f7)) (q (w 0xa9a63ec11909a5 0x21f263fc2ad01ee 0x8141894c818b2e 0x22ec1958a529907) (w 0xd9c43d4c8590f6 0x26063278980990f 0x3a644c1fb031d 0x21f20dfcc0f037e)))) (q (q (q (w 0x44c02d4c0f86ce 0x322e26884d5084a 0x1632646c1b904ad 0x3232647c4d90616) (w 0xb3c41a4c8d84d2 0xd9c44042cf8596 0xce40fb8c6a9923 0x324e230889e98d7)) (q (w 0x2312435c59710d5 0x90c1ce48c58a46 0x15445d74c95861a 0xcdc1738c94992f) (w 0x222c25688989933 0x222c5068872895b 0x8ba64dc861106e 0x216a64ec2731776))) (q (q (w 0x136a64fc8810656 0x1e9a650c0110232 0x8a41ae47a785ce 0xc4412682089947) (w 0x1645b64ca5861e 0x329e205801096db 0x122424880bb0999 0x103c2e785889953)) (q (w 0x30de2748c369957 0x1cd2527cc07149d 0x3c008800d094e 0x2b860068ae0995b) (w 0x32be28a83950a2d 0x32c619c8a431911 0x1422529c93714a5 0x2edc61b8149084e))))) (q (q (q (q (w 0x1c6c577830f09b6 0x101402d4cb38236 0x32d626a84d10226 0x178265bc96d0c75) (w 0x63c207858b04a6 0x22c265ccb43040a 0x1d5c45780c98192 0x32f61a289029977)) (q (w 0x18ea19cc3391799 0x16141884bcd9882 0x33062738c70997f 0x330e19082830601) (w 0xc0431d81ed0051 0x213a014c6df0eba 0xb144264cc5858a 0x33262c88028998f))) (q (q (w 0x332e27084df0cf5 0x12423afc0d50ebd 0xb7c40b4ccd816a 0xbfc52942dd85ba) (w 0x139c54742ff8eb6 0x53409b817294a7 0x193c0b8897c829b 0x13840988624999f)) (q (w 0x334603388fa8263 0x1923a7c21d0e9d 0x97c4cf40658666 0xcbc040862484bf) (w 0x1d1c339873f126e 0x267e0ff805a8103 0x334e2d1832d0c45 0xc3c1868113133d)))) (q (q (q (w 0x335e003863499ab 0x336603d807d0705 0x14aa66dc34119a9 0xda46684cdd976e) (w 0x337e3a9821519a3 0x2d0c51a84091775 0x338e003863299c3 0x9c40ff81a9045d)) (q (w 0x2e3c0064ce5867e 0x51c02d4b8f9966 0x33a62048b4299cf 0x33ae32781691261) (w 0x33b6434893b10f5 0x33be17781710749 0x33c643389e910a5 0x81a679c64f1261))) (q (q (w 0x2adc33d4207802e 0x168c191862299eb 0x33e619f8c5499ef 0xe72672c5a919c9) (w 0x9d4171864f0a86 0x33f65dd8cd499f7 0x33fe433828310a5 0x782680c107183d)) (q (w 0x3020f0c2e30352 0xdc41d04d038026 0x445634d059776 0x255409d84d4958f) (w 0x13c44c78d078c5e 0x342e0fb830c9a13 0xc3a686c2830d19 0x169c6744d0f849a)))))) (q (q (q (q (q (w 0x344625d8b4e99d3 0x18dc1d2816b12a9 0x27dc3174d138c8a 0x345e22985149a2b) (w 0x31cc4384d1989d2 0x63a639c8c91106 0x1c3c2724d1b840a 0x6e45ef44e5809e)) (q (w 0x2f7e0d4805a8e1f 0xba405b816d14e9 0xa0c0144d1d8982 0x122268fc363062e) (w 0x7fc5b24d218976 0x3496567848c9a47 0x13dc480c9010c65 0x2843b84d2791de))) (q (q (w 0x21e449d88669a53 0x34b605b8c189a57 0x250e084894304c9 0x2b8e006856915c5) (w 0xe8a697cc2f0c45 0x5bc28d4d3185de 0x34d65b788789a67 0x34de43388b10b2e)) (q (w 0x343269cc2890605 0x2216442884d08c2 0x1bba686c19d0fc5 0x265c6554d3b8512) (w 0x21a418d8d389a7b 0x2c7c42e4d3990f6 0x9bc1cd4b1f9142 0x34ee6008d3a9a7f)))) (q (q (q (w 0x21fa616c2e31859 0x18945aa859b0636 0x55c0814d418c42 0x87c1ac410382a2) (w 0x103c3d7435991fe 0x351620787589a87 0x2e8e61b8ba309a1 0x110c22083b300d9)) (q (w 0xdfc11986bc9a8f 0x352609d805a8d7b 0x158443f4d4b8452 0x21fc50688429a9b) (w 0x34a26a8c8bb1a9f 0x2cec26d4d298152 0xb0442d4b3b89a2 0x3556251889c9aa7))) (q (q (w 0xe26abc7530c45 0x254c6764d598312 0x15444594953938e 0x21fc3698a0c99db) (w 0x34ee2a888431a76 0x356e11182250559 0x122200cc00f0031 0x357e2738d5d896a)) (q (w 0x20ba6b0c4350b75 0x9440e34b1f963e 0x35962aa88609ac7 0x18f44948903177d) (w 0x35a62ab883c9acf 0x21a254bca9708f9 0x2a7c6a74d6b9506 0x21b445d885910fe))))) (q (q (q (q (w 0xd2c3ba4a9f9086 0x11541f083f28eeb 0x265c2848d3d040e 0x261c26280430eea) (w 0x2db4173861d0862 0xb04380420793b2 0x214c41e88250642 0x131445b889710ce)) (q (w 0x180a218cb7b0c3a 0x265c2848701885a 0x5240a183a493b3 0x9d417889d916db) (w 0x4c3d34207840e 0x178c0388c05023a 0x136c2fd86030492 0x142421a8427085a))) (q (q (w 0x261a08ec2070eea 0x47626e811d0862 0x1422103c4350e01 0x9d4213c20716da) (w 0x35a46b5411d823a 0x47608e82e705e2 0x148423082891661 0x22dc44b88671a56)) (q (w 0xee454b4431915e 0x137408e84308e03 0x1dd62aa881e823b 0x1e9e304890b0551) (w 0x47432584dd0861 0x30140aa839e823b 0x302078c2a901e2 0x178a09cc0950272)))) (q (q (q (w 0x10042fd86030492 0x102421484550863 0x131c09c82a90a86 0x10a42118430898f) (w 0x131c07885430812 0xb9c30e84d509a2 0x57c06e40f18c96 0x19f4065803d0d5e)) (q (w 0x67c3b8827503d6 0xb6414d883d0322 0x13144128c67014e 0x138426f85551112) (w 0x1d4c37d86c519e2 0x2a1c347868d0d3a 0x33fc190852108c2 0x225c43388af10a6))) (q (q (w 0x22dc3c687c90ffe 0x192c1be861d093e 0xe3206ec11d01e2 0x20f45d687ab06d6) (w 0xbc445b886710a6 0x47407880dd057a 0xaac6098d4a81bb 0x1e4a078c1390552)) (q (w 0x1a2c23e828f0522 0x1d4c2e489f90d1e 0x1184290893b12d6 0xb662aa88888523) (w 0xa2437786d31019 0xa243708a22871b 0x225c23084d5020e 0x148406e88790636))))))) (q (q (q (q (q (q (w 0x47443388b7115e 0x41e584821481bb 0x33b208ec68f0429 0x34ea06ec8af01ba) (w 0x359443444318a42 0x1b142aa8884898f 0x14843ba80a7052e 0xb0c40e46e1985e)) (q (w 0x1b863708771857e 0x212c40c84610719 0x130c25f8b7b0dc2 0x1b8629086490c3a) (w 0x1dbc3d487df0521 0x96452f4291903a 0x1d542de86730c02 0x1c023b7c93b12d6))) (q (q (w 0x1dbc380c87308c2 0xb24380476f8512 0x142c14882890ede 0x1b8407884d509ba) (w 0x130c25f849f0a42 0x1af2148c6490c3a 0x2bb41808527013e 0x138424089b51a72)) (q (w 0x24dc36e86ef0dd6 0x1b4c36a89531246 0xa2423089090772 0x222c18d83610592) (w 0x127c148887b104e 0x187425f84c3140e 0xe8a148c0dd0c92 0x94c12886010a22)))) (q (q (q (w 0x7a40f58189038e 0x1144c1851184ea 0x192430e84c3097e 0x114288898501ba) (w 0x192430e84c3097e 0x8ac52846bd81ba 0x6245da81b1074a 0x1b8613a81e903d6)) (q (w 0x12fc26386bd0521 0xa4606e86490c3a 0x1b4a263c4bf140d 0x1af64108909126a) (w 0x1af2380c2f51811 0x281c22c851509ba 0x192463182890e02 0x131c43a831b057a))) (q (q (w 0x260a263c89910c6 0x22642638b7f05e2 0x14845bb44c78c92 0xbac4c146bd88c2) (w 0x1af61b586bd16f6 0x12fc2618775057a 0x1c0606e8291098e 0x180c30085a90bc5)) (q (w 0x1c40378b8d0edf 0x14540a18c3702e6 0x221632484590a3a 0xaf444286bd0ee9) (w 0xfdc1d68c428d7b 0x145407c877587f2 0x242e324845912fa 0x242c49ac5551935))))) (q (q (q (q (w 0xbd45bd86ef0da6 0x131c23086bd05da 0x37414887010a42 0x2ca450488548d7b) (w 0x130c44588270772 0x188a380c2bd097e 0x24dc3778a011992 0x254e18d86d30daa)) (q (w 0x209c17a890b130d 0x118438089531212 0x21ec18d83610512 0xa4426382bd0d7a) (w 0x24f4424436181ba 0x20cc38382eb1246 0xee41e7855f143a 0x12fc44246bd894a))) (q (q (w 0x21a440d86bd10c2 0x20cc2b588608d7b 0x1af426182f51216 0xa44263836117fa) (w 0xbc44c3436181ba 0x1924148836116fe 0xd86539829181ba 0x21fc415868110b1)) (q (w 0x1a3c3a98d2f0b36 0xf82263c46116f6 0x26641f883b1087e 0x3c426a84db0a1e) (w 0xd84148861d098e 0x34ea078c0dd097e 0xd8414884c705d6 0x3c629080f10a42)))) (q (q (q (w 0xd8614482c91371 0xc6c31187530daa 0x22ec43d88270b36 0x2a7a078c29101e2) (w 0x187417a82ed0aa2 0x3c406e84bf0522 0x290428983f8898f 0x266404b84bf0082)) (q (w 0x1dd235ec4d109aa 0x1dd635e87018a1e 0xa4426384310082 0x10c607880dd097e) (w 0xbd402087750c39 0x19cc25f87ed107e 0x21ec2cd8b6f0eaa 0x37407884311176))) (q (q (w 0xa4458a40f18522 0xa4407889bd01e2 0x6d2078c29116ea 0x187417382f105e6) (w 0x193414881b5897e 0xa4458a80dd01e2 0x6d632681b48863 0xa2419082c31651)) (q (w 0x19342618a92898f 0x3c40da89bc8eeb 0x3c621880dd0522 0x22120dac5571085) (w 0x192425f861d1216 0x277c45f89e30523 0x10c607888bf01ba 0x278c3268b7f13bd)))))) (q (q (q (q (q (w 0x3c445f80dd0862 0x52c0a8817881bb 0x1dc4164881881e3 0x5e617a861c8297) (w 0x5e2218c4c312cd 0x13145c541798986 0x14a43ad863a8fdb 0xb0c48348338b8a)) (q (w 0x10742724885814e 0x241e23489ba89cb 0x242e447855d106d 0x242c2af855b1085) (w 0x18ec558875c8ab7 0x255413885fd0b7a 0x242e50084f71206 0x225a49ec63d06ed))) (q (q (w 0x18f449e8a831216 0x2dec433836b1ace 0x116a485c0dd1ace 0x22ba22dc6030e5a) (w 0x89422d493d9ad2 0x13dc48189550c62 0x341c4e0445b89ea 0x37431e890b09d6)) (q (w 0x18741f781ea9217 0x31c4f7802887df 0x7640c780350132 0xfbc15e861907ea) (w 0x133c541860311f2 0x314433836b0b1a 0xf84114831509ee 0x13ac22d82250e5a)))) (q (q (q (w 0x23e46228d6716f6 0x16943188903043e 0xd2014c63d00a6 0x16340c784cf0132) (w 0x18741fa80ed01e6 0xa452584c5038a 0x17f42e88229188a 0x116c112872d07c2)) (q (w 0x240c10f88f909d6 0x169431e863100a6 0xfda014c0dd1216 0x10a42db40c5887e) (w 0x21d41b0882081db 0x1d6c50086ee83b3 0xa448243ef8512 0x18fc27583768053))) (q (q (w 0x7d2014c0dd0052 0x1f41c240dd8116 0xbbc4d8437780f6 0x116e1168aac887f) (w 0x10321d7c3af0f8d 0xa4c60b440d80e6 0x242e27884888f8f 0x31220a5c37d0295)) (q (w 0x9bc0f049538506 0x259e2438c7883c3 0x32624b5c0591939 0x814004497d86e2) (w 0x260e02c8bb28013 0x2e0a4c2c64b16fd 0x18b45e549b18b0a 0x26e60088c5c8c5b))))) (q (q (q (q (w 0x1c024ddc3711929 0x2fbc633450d8a1a 0x26f603e8a7a8e03 0x23d2005c0310015) (w 0x46c5c748f58976 0x1b8632786e093bf 0x190c49489cb177d 0x18b63168a3c9253)) (q (w 0x23d2442c2811109 0x2c4458e48f58082 0xbfe2ca82fe93c7 0x1c922cac0291169) (w 0x1a12392c4c108b2 0x3c3a549ef81aa 0x4400787348e97 0x443a54735801a))) (q (q (w 0x1314152474b801a 0x283c2fe42f385e6 0x9ac2fe4a078c02 0xbc43708ba49413) (w 0x283e25f8b228dc3 0x2d4217bc2f70c39 0xbc430e400b8016 0x1bbc4e887a6943b)) (q (w 0x211a3d3c923126e 0x9140e349d18aba 0x1a3a51ec1eb03ce 0xafc08e4a518502) (w 0x21e408ec28106ce 0x14843c687c90ffe 0x22dc44b88af08c2 0x25543184a7b90a6)))) (q (q (q (w 0x2a9427a84f716ce 0x18442ca8a7b0c7a 0x23042a888b894f7 0x2a4e2088ca0950f) (w 0x18c253dca7b1209 0x47254fc62f197a 0x2e14082bf0016 0xe0a556c1130625)) (q (w 0x32921b2c36504ba 0x2c761a0805b0226 0xaa2591c617054d 0x136c183840919ce) (w 0xc1e08d852b1966 0x2ca62dd8d611221 0x1d3c0d6822916c9 0xd0420484da96a3))) (q (q (w 0x15c66d4b6d8236 0x2dfe00883791a7a 0x32825c1c625116d 0x18442ca8b7f00e2) (w 0x2dfe2088a7b120a 0x2e2e2e882031739 0x24145c58b7f0e71 0x2dfe308859514f6)) (q (w 0x2e3605780d10131 0x277c151830716c9 0x116c655430780e2 0xde4006871b061e) (w 0x1d4c5c14b658236 0x225c4e2c9c513f2 0x169c2048c8f09ba 0x2fdc59e809b062a)))))))))) (q (q (q (q (q (w 0x2e341838bef13be 0x2dfc08d8b6500e2 0x2e2c6b382eb19ca 0x18442ca8a7b120a) (w 0x13744e28c0a860f 0xa9c204831516b6 0x277c04d8bef167a 0x2d94038811b171a)) (q (w 0x27645cf49c59716 0x2db4691830f04ee 0x277c05989c50c2e 0x46c5b28b5100e2) (w 0x16545c5830716fe 0x29ec4828d670c22 0xc446748340860f 0x2e742e7800f0232))) (q (q (w 0xc1c4e2c2051716 0x18442ca8a7b120a 0x276658a888a860f 0x22ea4efc28d0cc5) (w 0x6d64088551036a 0x2fe433183a70e71 0xc5433f83fb16b6 0x334c2bc84dd09be)) (q (w 0x1c84310862300ce 0x1d6c146828b126e 0x17142cb863b1066 0x21e445888b706ce) (w 0x16543c687c90ffe 0xc1c2308a010c22 0x22bc53d89051ace 0x1e4a183c93d112e)))) (q (q (q (w 0x1a3c23e828d0516 0x1d5c4b7447d93f2 0x20ce528875c8f27 0x8140d185a912d5) (w 0x1c6c4ae87390a56 0x192c13a82f1084e 0x18442ca8d6912ca 0x3022213c905060e)) (q (w 0x109c457496b8186 0x12741988a78884f 0x3343f880a3142a 0x1c0441284190586) (w 0x1b3c37d82f31226 0x2224369870701aa 0x14a4342860b0d1a 0x2e941408555093e))) (q (q (w 0x22c445b893d0b8a 0x1184429878d0ffe 0x18442ca896b1402 0x109c183890512ca) (w 0x28b43a740d5915e 0x155417988888833 0x109c20c83110272 0x2414325897d1466)) (q (w 0x18442ca83370552 0x22bc06a830705ce 0xc1e46f862481ab 0xd7220ccd27153d) (w 0x9240f44427845a 0x165615f89ae8a53 0x171615f82c71061 0x22ec41f85711115))))) (q (q (q (q (w 0x1c0c13d455b8ab6 0xad454a8c4c8ae3 0x1c1e6a8886c8e03 0xfdc1fa842b08bd) (w 0x20c60d88a3c88bf 0x22c246fc26b03d1 0x165c42b49658b2e 0x17ec124827692d7)) (q (w 0x343c18842778c06 0x220c5068846935f 0x18b419e4a0d90e2 0x71c0f4462d8c82) (w 0x1f4440388fa945b 0x130c0b947958f2a 0x243c28d851518fa 0xcf41a38b67085e))) (q (q (w 0x18fc27589c1153e 0x1bc0388a92868f 0x32cc64180688fa3 0x13523e8c7d10232) (w 0x31044b748078232 0x1d343ab8c2111f7 0x7fc22d831092df 0x25bc31049c19872)) (q (w 0x2c6c5fa89c1181a 0x135426e84e9186e 0x29e606a83470232 0x1ebc3b68d4707bd) (w 0x10444ae84e90796 0x325c64343cb9672 0x30dc22d8c3c87bf 0x32e23b6c41112ba)))) (q (q (w 0x3c0048a4f0452 0x134451b852b0796 0x133c2c640098e36 0x29ee66a8b1b08b6) (w 0x30e44e089b10f5d 0x7fc53d83d306f2 0x2600484e9186e 0x13441fd8579150d)) (w 0x1d6c310872109ba 0x31041ef8bcd12de 0x2fd40048c0d1402 0x2606a834714f2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,30830375736082308503060484),(3,139101912670389),(4,616566683599784933436690006203),(5,6287856493274704590360276205879300),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,8855365003568129228912),(13,1445724207110955067),(18,176480005750844),(19,1540279456777158678),(20,1121522765751025850),(21,9445818464107209957583),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,145140367032329),(33,11275534473),(34,13423018121),(39,15089778950057228369924),(40,279797420867366041439740936196),(41,1153060609002922204),(45,13691617436),(48,222654191763462),(49,11437526296993122795542),(50,1711436583582212125),(51,1711436583582310429),(52,106663500832914),(53,106664373272722),(54,113812473921682),(58,131954281685163),(59,11363757335096391540756),(63,6789212563826609037448),(64,13909408017268712341533),(65,11216124833512066236456),(66,116561924382917),(68,1153060608667197621),(72,124824616366432827151122451),(73,106663500767381),(75,1269911),(81,93091900048575593386844185),(85,10182836931263069331474),(86,10182981046451145187346),(95,98966449619093),(96,954848893111279762),(97,954869236425367636),(98,7969930302378097582216),(100,1720503715549208638),(105,10201784466),(106,1121522766086627540),(107,10604437650),(110,52178243255081260601996605983754985491),(111,77379554426964892377849881),(118,1080994218401947820),(120,4543804502870746586786549281783956),(127,68010047216050380687458452),(129,7969853728537095381128),(130,68009493773195773224362132),(131,170151984695592949331189513733565575118852),(139,986394981894971547),(142,309514631529484418341838831620),(150,11806208975238511067165),(152,14021056788617948209181),(156,116558635663509),(165,98966247579705),(166,105563922063512),(167,71953004475806366127747357286844481577),(169,990912328102043799),(174,158331889221656),(175,158333969637404),(185,864779649745649816),(186,1008894837821505688),(187,1008911880453079196),(188,1153058408905384089),(189,1008911880453062808),(193,8892407134146174615712),(195,1342132618984276011),(198,102266125508775),(201,131952670105653),(202,188186834760201105790816354310),(204,123156577083445),(208,1541591888941272553707278082113540),(213,98967523492005),(214,94569275629730),(215,98967322140834),(216,98967590576290),(218,131956831748209),(219,10847144907794660253730),(223,8523323606392395554974),(224,95668787273890),(225,126455112851618),(226,126455515512999),(227,126455515504802),(229,115763502530046219839840368),(231,8892344063958369992840),(236,11437936194384242049083),(239,101716705083529),(240,7121258459103539544200),(250,6369414459848786694579663816376346),(259,1153054010590732464),(263,1630365194897940554),(264,792374714829109685930913316909),(265,563010432735363132),(266,8518921538190855140360151659233284),(268,11806407135271785529389),(269,864788446912536744),(282,1062978720179380399),(288,1396176911138701359),(303,96718677547956825762406441),(304,170428463489049),(306,11216124826914795126824),(315,77380144848943669340111016),(316,1080961229026295973),(317,72542633555360055240736904),(318,1080969475564880040),(319,1080969475564863656),(328,75264524637605818181165248),(334,36573252940546272940818452),(338,1121528812863496376),(343,6936804533563641110676),(347,1396146674367512598),(349,170428262039574),(359,105564391546937),(364,15034024039),(366,756688308402659385),(377,1121528811856863385),(379,77380439906768059247165592),(380,74961259993876903796998308),(383,948299853193923863182257569851),(387,37782326334113491792052244),(398,693273021504043199033845661704),(399,72846082657525256110481568),(410,1541621604640814286542195166150660),(412,1067459227311104173),(414,1153060607593291963),(416,112162871140533),(419,1139547610023682235),(423,139103993340097),(428,76171108344352201986490524),(432,170428664864793),(434,11806425149669892284448),(438,210014304690223),(439,1720545485716340783),(442,12886466746),(443,1441187618913452049),(452,8302007725050973118649),(454,441397847821606937),(469,1468229560260165703),(471,119860593516741),(478,11953868503918762827842),(483,8302025742198999892116),(484,116561924366530),(485,41875550227431066398149478168621498514),(489,131404525985950),(494,13624737991),(495,131956831944767),(496,126457663250626),(498,9187564039926101582008),(503,1725007315579060283),(518,932356736383549611),(524,1153060608600137915),(531,9298226471827102138524),(536,1153058408905482393),(541,972891332455989384),(543,7416460409127688241305),(557,15906611389),(558,1387139475112747028),(559,72543814291113555061686408),(574,8539877397150623018251541989605380),(585,4612231004565740724277),(598,8486457146986680074329),(600,1117015866313211993),(611,4612068861783069597721),(612,74961665934849711573115017),(619,1896063827138101270),(625,28110624701342274331738116),(626,37480131813223779816046596),(646,9482639885313601249416),(648,5192893615155299821884578911821960),(660,8818372425783212032136),(661,1058466873409495212),(668,242662847204281874212022796308),(673,112163139592373),(685,131956832010408),(695,7859218298442515480729),(696,594273485621071167658835296392),(698,1139531116745236628),(699,9777116656828877504516),(714,1396151622773940246),(719,37783396483978140188082221),(729,138554573168874),(730,130857655681133),(738,98967321321529),(749,131957436268774),(750,112161730027669),(761,8892398120349514530976),(773,237501088940082),(790,1139547607875961019),(813,14351864145614343290884),(814,1396151622572638230),(815,14499438098204019703812),(816,1769969080590188548),(817,14647012050793696116740),(818,14942159955973048942596),(819,14794631044877875544068),(820,224853215019014),(821,229256563884124),(822,3449209),(823,3481957),(824,37782916629923850497703956),(825,3547457),(826,3383611),(828,3252489),(829,14315015698961427202052),(830,14499483139698522718212),(831,14610163604140780027908),(832,562996687028002841),(833,14942204997467551956996),(834,233103042428978),(835,8781708645408662216902),(836,66801121355896757796634760),(837,217706389438470),(838,227055728476210),(839,231453774987314),(840,72844901930781155104465056),(841,235302065684530),(843,3252501),(847,3449113),(848,4612231013361833705528),(849,2793753),(850,219904204824594),(851,3219739),(856,959370086870974617),(857,864793395117137981),(858,3252519),(860,3219755),(862,5213195830288238325451546741252249),(867,3416373),(868,3449141),(870,210014305083454),(871,3547445),(872,217894373720547091092858896392),(874,3449143),(876,3547447),(877,76473450290568017609162921),(878,3416379),(880,75264524615070225240760456),(881,1080970574069645433),(882,9334926305739763105938),(886,15975173135897138233376),(887,229254751731762),(889,3187015),(890,93090424349585941761245209),(892,3187019),(894,36573400640615597048528916),(895,1071986469458370723),(896,11437846119086717026326),(897,113261375971486),(898,1860035030119137302),(899,93700606493222621519609968),(900,3449175),(901,3514711),(902,113261375897751),(903,58337459986447837324140680),(904,119859787874450),(905,229254751756307),(907,3416421),(908,3449189),(909,120960977428627),(912,3416427),(914,8892344063958369771673),(915,102266259726501),(916,945820043848148884516187013126),(918,1153054011597381808),(919,1035941175671111782),(920,927837191354384408),(921,206716306890808),(922,927851486079336520),(923,1116999371088609400),(924,123158322757778),(925,1135020367473262716),(928,77378373745326615895974041),(929,927847088032825408),(932,1153054011731583152),(933,954876382378442836),(935,11476992165),(936,12080996517),(939,3383679),(940,130857655943341),(943,3137899),(946,1085496718316322982),(948,1121528812863496345),(949,8892389096103936671865),(950,8670983144969258639547),(951,633898146381185618046524702893),(952,105563317280821),(953,102763159162152673310318617),(954,136904298733721),(956,9187325324954648723604),(958,11363640236558076231700),(959,75263786578667493039292573),(961,1441187618846318624),(963,1139543212715417813),(965,2398346977998698528809),(967,8154442768665032343698),(969,27716862017),(970,8633553649841100652572),(972,77380587588830130597200053),(974,176479737151544),(976,1387144423317872681),(978,170428664815654),(979,8458220421365709051710911130804306),(981,11363757331797856657449),(983,9298240007917838893258),(985,118761551200349),(987,76171182144862936817508547),(989,1071986469458288813),(991,136354475475033),(993,14630977559),(995,136352327213109),(997,131957099831405),(999,8892402629445357707420),(1000,9298217479471321538719),(1002,8892402629444485013660),(1004,131403384914083),(1006,92369178271801),(1008,1711436585125765173),(1010,7969898772232433639577),(1012,959366237774971033),(1014,9187383865151929393300),(1016,11363577188362316300313),(1018,1387144423384981540),(1020,1387177409069359140),(1022,170428262187046),(1024,113262516822174),(1026,8485961682852914757660),(1027,120960977428639),(1028,563009331411722262),(1030,170428664791065),(1032,126455112409190),(1034,14631108711),(1048,69520023840402804930003080),(1049,210563054059573),(1077,1053944575775580218),(1090,382840057213919257),(1122,138554169589859),(1126,136354475966553),(1127,16644964582),(1128,136355549855864),(1129,105565196853305),(1130,123158725075033),(1131,1693489814367273016),(1132,16107962489),(1133,1080969471806275641),(1134,544757999817130445397331189810),(1135,8892159402078050238600),(1136,25636511791),(1137,215507366182918),(1138,19948973277228446670438404),(1139,1711436585125814325),(1140,1711436585461358645),(1141,25636487227),(1142,869299194237984922),(1143,139104127639708),(1144,3383607),(1145,3088695),(1146,4543787174429467893747834472808596),(1147,130305551278274),(1148,1062978719374139562),(1149,1720507014756220993),(1150,15436415097),(1151,1071985916615409820),(1152,9445872506752915439803),(1153,139103053766828),(1154,16108011744),(1155,1751945887061426180),(1156,1396149973103820825),(1157,1139531116745236676),(1158,11363464596172608577555),(1159,140754468577483),(1160,1067474072664383642),(1161,1630371791967707210),(1162,1085496718316355754),(1163,959372835851509917),(1164,1630365194897940522),(1165,1071985917487964323),(1166,11363757331797856657444),(1167,495430047629721638),(1168,3137913),(1169,3416405),(1170,71335294308875746953150634),(1171,139101912703165),(1172,139104395993269),(1173,8892199939422498898056),(1174,9187564022331767832712),(1175,66526359494661),(1176,77380144655277889508679840),(1177,2548021),(1178,93700237423233158507462759),(1179,3416445),(1180,3121529),(1181,1711436584052072507),(1182,15436873896),(1183,186922882998277),(1184,77380144655278989221634208),(1185,277313379838514095941788852242),(1186,2629943),(1187,990910679573176521),(1188,1013428677710029001),(1189,3514649),(1190,1035937878478438546),(1191,2629941),(1192,131405465313438),(1193,11585118260682169860122),(1194,139104396091548),(1195,1724938037488025636),(1196,1153060607593291957),(1197,1139540462862295221),(1198,129207382008003),(1199,11585118262331840045082),(1200,869297544769216676),(1201,8154420255614765015204),(1202,128657893859437),(1203,8634062631925674623125),(1204,3383639),(1205,1053941277240696884),(1206,210564866211932),(1208,13909259411126936551492),(1209,128651249950725),(1210,206716306915393),(1211,186925097590789),(1212,4464508427689594912790),(1213,1139516820946329748),(1214,9445854468161928601775),(1215,68010047216050380687458440),(1216,614091105568206139407254225089),(1217,1153060604975882388),(1218,9187564039926839845057),(1219,15436677288),(1220,16107765928),(1221,1067481769648562348),(1222,1153060607593291933),(1223,1153060609002741948),(1224,121510263562434),(1225,7822248249101095469202),(1226,1117025214779031651),(1227,132507057873052),(1228,14228742341),(1229,9445746396616224940185),(1230,1711436584052072501),(1231,1058458075168858268),(1232,7416419876731041923225),(1233,14020579443897663463516),(1234,9445602257235134111805),(1235,96718677547956825762471984),(1236,1693419986250801177),(1237,11363739320698083385380),(1238,1071985916682657962),(1239,103366643802266),(1240,71637525768281353465749659),(1241,1396149973103722521),(1242,208915598762044),(1243,1697923584133341206),(1244,1080990368231964830),(1245,9445602263834016809135),(1246,1765621064811290630),(1247,11363464597822077575204),(1248,4868360206216254105591634369814682),(1249,7969948313477736579208),(1250,8892389109849510027427),(1251,1531274456747122756),(1252,1085497266528452719),(1253,139103322218668),(1254,1139513522209980564),(1255,69521204576157404262580360),(1256,1134999473396523111),(1257,206716306915353),(1258,1693419986049572889),(1259,3137847),(1260,131956832010312),(1261,138553901514876),(1262,139103053717676),(1263,14647012060140618694660),(1264,72846562344929316084162736),(1265,960756323050513458860092686340),(1266,72544257098552912425738442),(1267,138554573111420),(1268,1711436584052023349),(1269,210014103412795),(1270,25637543998),(1271,199567937781810),(1272,9298023808193998979221),(1273,131956429430987),(1274,563000535318700054),(1275,1139543212782231701),(1276,3449173),(1277,9298167940976408666268),(1278,128656686538949),(1279,213858098741254),(1280,15705358435),(1281,7084401006900703273116),(1282,1071985916682657955),(1283,77380144857959665627627696),(1284,9445818464107209547945),(1285,1396151622572638246),(1286,93701049043940304965566567),(1287,77380440019376194557911200),(1288,8633941019887496151101),(1289,15436677233),(1290,1396146674166259734),(1291,1139547610694770881),(1292,1153060608600088769),(1293,8117526766917053014168),(1294,1153058408301600937),(1295,140754468692181),(1296,131957302050973),(1297,172627352576026),(1298,1153060608599883932),(1299,126458065264724),(1300,1085498367852257482),(1301,8892402623947866644656),(1302,69520023822389505932148872),(1303,104466155388989),(1304,123156108107928),(1305,1121502422638174372),(1306,1058450378654703779),(1307,129207382008015),(1308,65289410679062857581273238),(1309,8302025743848334500000),(1310,8486331029157569642632),(1311,116558433779735),(1312,9187383865151929393302),(1313,855787295844130979),(1314,60755311598650549368701076),(1315,131954818023527),(1316,130857387212871),(1317,1153058407294771353),(1318,1396151622773940262),(1319,1062978717293699247),(1320,231453774987317),(1321,9445818456959243428041),(1322,11363613216609780801565),(1323,8744810636617775857818),(1324,8043739782374401204373),(1325,9445818456959310471328),(1326,96718677547956825963823152),(1327,11806479192865622130736),(1328,1396149973305196582),(1329,98967321780281),(1330,14631108729),(1331,72846082657525255842046112),(1332,116561655308372),(1333,98967321780276),(1334,131955623403604),(1335,12544200349672429731917),(1336,15532428756830967447588),(1337,131956832108628),(1338,65289410679062857581273236),(1339,16107864148),(1341,71032546349640524968190122),(1342,209465085984824),(1343,25636487215),(1344,229253677752355),(1345,123157383282747),(1346,16644784169),(1348,139104395993275),(1349,16108011688),(1350,131956831748198),(1351,9445818456959310536905),(1352,1153060608600146101),(1354,170428262187030),(1355,29622077177831479294066738),(1356,131956831846452),(1357,14351949740946371952644),(1358,16107913319),(1360,210014305083451),(1361,900818887225417780),(1362,1153060609002799291),(1363,1139532216055341243),(1364,116559507824724),(1365,138555109474428),(1366,986392784549527709),(1367,16643334151),(1368,231453775011890),(1369,1071986469458256035),(1370,11843079942089057124372),(1371,208915598319661),(1372,1080990367291924544),(1373,14765744155),(1374,136355146301539),(1375,16644964520),(1376,13423149177),(1377,231452701007907),(1378,927840490963058740),(1379,123159128162462),(1380,128657893744743),(1381,1697249088963755507718),(1382,1013430327178862740),(1383,990912326625591445),(1384,1080990366486618164),(1385,128654940856372),(1386,16643334161),(1387,8302021238597761564821),(1388,10404346492679451009045),(1389,1261091464453488645),(1390,188022394601479),(1391,9445818463005819019437),(1392,1117005968963780728),(1393,927837192025522297),(1394,756688304107593768),(1395,216055914127378),(1396,123159329726664),(1397,8302021240249243828376),(1398,114859537981652103437107245),(1399,104466155413658),(1400,1693419986049474585),(1401,15033761913),(1402,954870333856481429),(1403,13624737989),(1404,138549740404857),(1405,1396148323836379161),(1406,1053954476615459010),(1407,72543814291112455550042248),(1408,131956831289385),(1409,76169411041232688092774554),(1410,3121463),(1411,1711436585461309493),(1412,15532428756830967447572),(1413,98967321714740),(1414,1080990367829360692),(1415,131953476304948),(1416,1711436585461309485),(1417,1711436584052023325),(1419,227056332455986),(1420,1139534415280119956),(1421,995407680587128986),(1422,70730241040197231972810914),(1423,102767992781118716714647644),(1424,170980635459634),(1425,1157562006049824932),(1426,126457663250629),(1427,8892344072204908544136),(1428,9298240007367009075354),(1429,1067465274222354596),(1430,138554371817629),(1431,959370087072440473),(1432,209463542431794),(1433,1724175665335251888982071854546948),(1434,1139543212849717450),(1435,554662426678488025538321612936),(1436,1080990367426560146),(1437,120410080755863),(1438,918837140670292132),(1439,1751954682080706564),(1440,8892199939422498881672),(1441,1062978718233223331),(1442,1139515171880214698),(1443,9445818464107209695401),(1444,8486475165788941131912),(1445,8523188488507969790088),(1446,762599174861357561160967536676),(1447,990910679572979865),(1449,7969822190145497145480),(1450,1080966173539803194),(1451,37783396461460141648576565),(1452,71939609532131683140452521),(1454,14056711752231344865312),(1455,4464494904794943995929),(1456,869299194237984938),(1457,1080970574069645415),(1459,139101912670395),(1460,544989436686303282),(1461,1117024662003662994),(1463,1711436585125814331),(1464,1711436585125978189),(1465,837768498012176421),(1466,131956831895610),(1467,3615931167705135464473),(1468,4612172461069388365874),(1469,12483723315),(1470,126457260441652),(1472,9445818464107209695407),(1474,8523224523902394065032),(1475,563010433809129531),(1476,873787398823288983),(1480,109963243364404),(1481,126455917781044),(1482,131953475919924),(1483,1711436585461358651),(1484,136355549446196),(1485,8892402629996791210153),(1487,120960977461407),(1488,633893310309008299154864275605),(1489,1058469622188441759),(1490,1121528812863496361),(1491,123709890928812),(1492,112712022794402),(1493,1139541563380416668),(1495,131954281152575),(1496,1067456477927940244),(1498,103915929772194),(1499,121510733455532),(1500,1085494517682479270),(1501,112163139592379),(1502,65893504672012992762839186),(1503,1153060609002799285),(1504,846777897163497635),(1505,105563317805113),(1506,160950945671164982053787009060),(1507,1751961285123244038),(1508,633900563900765432433706762409),(1510,1720507014756220990),(1511,8892402629995650212009),(1512,8892393622246639657129),(1513,1013427025690697876),(1514,995412076083191954),(1515,7708093141925606582600031508324402),(1516,864795043109781656),(1517,77380144857950868594868392),(1518,96718677547956825762471968),(1519,918833841128644764),(1520,7822356347589263671432),(1521,923348437818695816),(1522,1135019818724311220),(1523,105565935427742),(1524,594280739692542725493554921618),(1525,986391134141128853),(1526,138554572243065),(1528,64080005230591513344573586),(1529,138555110064252),(1530,1135039062929375356),(1531,1121499673456353444),(1532,1121499673456353443),(1533,959372836119945369),(1535,1139540462862434497),(1536,131955623329875),(1537,136354475868249),(1539,129758144225455),(1542,138554573144173),(1543,128655746220095),(1544,860290344910356643),(1546,1711499815500619836),(1548,846776247090618516),(1549,131953878573114),(1550,70729244834918368939991101),(1551,11584848046354197815322),(1552,1080990367829459008),(1553,918840439003709588),(1554,116561655308377),(1555,918837140468826260),(1556,544989436686327864),(1557,13893099706),(1558,918840439003750548),(1560,102264782405655),(1561,121508182917277),(1562,138552693194835),(1563,123709890977964),(1564,594282554151345458040014332077),(1565,11438116331772267429950),(1566,1062978718233223341),(1567,8707723493685574607012),(1568,131957100691567),(1569,1013431426891686082),(1571,109961364316249),(1573,72846082657525255842046111),(1574,105565599031354),(1575,815246651786821780),(1576,131407344656581),(1577,131956831944768),(1578,846777897163530409),(1579,138553901154425),(1580,841875396862924527326393466948),(1581,11363739317948901638164),(1583,129758144315567),(1584,74960485181075215703277716),(1586,136353670168665),(1588,9298010295745849467036),(1589,8707732500335073534116),(1590,990910679572783257),(1591,1035933479894564927),(1592,1013430876733087897),(1593,115461714013179711966904423),(1594,75263454537274165730443410),(1595,113811936993429),(1597,126456320819258),(1599,977384485380456601),(1600,1053947874310463552),(1601,1058450378587398298),(1602,940906973892432920435323879477),(1603,126456722931775),(1604,842268249215500451),(1605,990912327766728876),(1606,71938207566063035659657379),(1608,136352327729215),(1609,136353669906515),(1615,9150449850652828827709),(1617,9298023808193998921884),(1619,986399931912011934),(1620,74961665948361060144152757),(1622,7600959373961925173337),(1623,8302025743848535761085),(1624,7121298999197035692195),(1625,1135027515372822675),(1626,990912327632511148),(1627,563010433809350718),(1629,1860115304401338430),(1631,8744815148463807750298),(1632,1013430326977274009),(1633,11585118262331840045098),(1634,954862085169905721),(1635,900818889641361465),(1637,117270416607518954876960772),(1638,990909029164687507),(1639,1085491218744877209),(1640,63140865311456739089181634005993308164),(1641,208915598417965),(1642,8670956115124821655739),(1643,1139540462862434485),(1644,1441187619047669777),(1645,8670956115124821647541),(1646,1058466323251028140),(1647,571695147338803760772457669096938640818180),(1648,71335294313372198815359139),(1649,1153060607593382069),(1650,8892389092256921264297),(1653,72846082535912671397879967),(1655,77379554359467530467483801),(1657,72846082535912671397879968),(1658,960756323050346804231322861572),(1659,208915598368813),(1660,842274297536159913),(1661,72846082585455016682102953),(1662,8670956115125022998715),(1664,11585253371970129977397),(1665,954852741670437013),(1666,77378779596215884910551200),(1668,1153060609002791125),(1669,855787295844196525),(1670,92362533806097),(1672,990909029500231833),(1673,626470505776470891033460605081),(1674,9445872508950931808405),(1675,9445746396616225038537),(1676,9445746396066469224649),(1677,1058448727910678691),(1678,8301940156211544694937),(1679,15496328000625061617717),(1680,990909029500354713),(1681,8670956106328527184019),(1682,8117553799512148312216),(1684,25692219556204164505796614),(1686,846776247090651289),(1687,14020390286112150356027),(1688,77378373754329416634466457),(1689,9445746396615688069277),(1690,14020534407897295978555),(1691,14020579461490252660861),(1694,1085496717511090332),(1695,58337681405931763935813792),(1696,14020606465495427686492),(1697,76171182144862937220243660),(1698,1071985918628978861),(1700,112162871017627),(1702,131954281226304),(1705,1116991671687913513),(1706,1080980466922553433),(1707,230905831325756),(1708,106663836426386),(1709,99517682000020),(1710,1121520017039073476),(1711,1121520016971964612),(1712,1135039063399309484),(1713,126456656355490)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472829,get4 s2472829 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472829 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25be41385511055 0x2c343f8c2810fe1 0x130c4b78d570d92 0x164418a8337195e) (w 0x33f46708a35085e 0x2ce406a8a7317ea 0x2df253cc71b12ba 0x4e44b782a901be)) (q (w 0x10f428d8171070e 0x103c269891b0612 0xd7c1b983711372 0x1c6c4ae8b3914f2) (w 0xd1c53980090c9a 0x28d41e540df81aa 0x32da1c3cc371a46 0x30e46a185910b7a))) (q (q (w 0xdcc1b889b906be 0x13a461b8bbb070e 0xd1c06f8bf509ba 0x7aa06fc00901aa) (w 0x130c28c4387808a 0x32321e5c64d02e2 0x20c44dc83710402 0x2ce2100c0590802)) (q (w 0x9bc65381eb0346 0x8045dd805b1376 0xaa2100c0450bb6 0x19341788201066e) (w 0xf2c09c855b01aa 0x135426881190226 0x35406f80090e36 0xd7c5e4855a8403)))) (q (q (q (w 0x18843a68757179a 0x80426e84e91776 0x193406f8c0d17ea 0x2606a83470012) (w 0x341206fc63f0831 0x24014420184ce 0x1cc43408ac48013 0x99e3a1873b0e96)) (q (w 0xf2e28d814d09a9 0x34c0ac81631605 0x5e454480d39966 0x20ba0b1c1190c92) (w 0x1006450885d110a 0x6cc5be8281123d 0x8a430e81e5057a 0x17f4188850b0b7a))) (q (q (w 0x2e8c13881ff0ede 0x19240bc804509aa 0x58c1af811900e2 0x2e8a0b1c0d50012) (w 0x35400481630b52 0x884213831082c7 0x13b461b82710bfa 0x4645448649100e)) (q (w 0x35403881630bc6 0x109c18641638012 0x30dc138872d0442 0x99c22883cb09da) (w 0x5e4544816306f2 0x58e06a80090c92 0x30dc28582710edd 0x99e038811909aa))))) (q (q (q (q (w 0x69461b8cb51299 0xde465989930352 0x58c175861d04ce 0x2432481791512) (w 0x44c651416381aa 0x2544189830d03ca 0x93e0378073049e 0x342a133cb1b09a9)) (q (w 0x99c089805b084e 0x9ac1278a090e92 0x19240bc80451512 0x93e004816301aa) (w 0x8ac61b852b0b71 0x2f9c504874903ca 0x114544824f07a6 0x1bc06a864902f2))) (q (q (w 0x93e004816304d6 0x32cc0358c371969 0x7ac5f381b90352 0x9ac12782eb03d2) (w 0x114544816300de 0x354004864902f2 0x6e62cb8c0e82c7 0x261a127c113084d)) (q (w 0x80c4d6416382c6 0xbc42888ba48627 0x5e402243cb8c92 0x261c213c6490dc2) (w 0x10f600480d502c6 0x146a185c30b09b1 0x1804139838b186e 0xf2c3a7438b88a2)))) (q (q (q (w 0x1dd402281390622 0x28cc19b82e70552 0x3540048163087a 0x2ab465140098052) (w 0x321445c41638356 0x345c5b341ab90aa 0x12fc31f84eb0c66 0x5e428686bc8797)) (q (w 0x25b221ec0d50082 0x7fc117863b0b22 0x1db426e8c370b7a 0x6bc1ea895d0d0e) (w 0x63a0d7c44d1672 0x6bc51a820502c6 0x9f43e889b91966 0x1a3c1408b0a835f))) (q (q (w 0x28045e6875d0396 0xf7c23081af0397 0x29cc21e81c513b6 0x6be00480d5068e) (w 0x25743b684e919a9 0x93c5a1427d81aa 0x9f459c8a351906 0x1f444dc840f1966)) (q (w 0x93e06a80090796 0x34e1e5811901a5 0x11341ea8ca70889 0x220c1b3840084fb) (w 0xd1c1ef8212868f 0x2f6428b84dd1882 0x30dc28b4401862a 0xc3c186814d03f6)))))) (q (q (q (q (q (w 0x32cc13e8b390802 0x176c06989b9089a 0x6bc1e584bf049e 0xfc2069c0d50012) (w 0x70c00b81af87c2 0x114c219830b04ae 0x2d9c2ed80ed04fe 0x18bc20c8a4b068a)) (q (w 0x12fc31f84eb0c66 0x34c03980d50012 0x2d242898b528387 0x12fc020817905ea) (w 0x58c3ec8a04849f 0x58e659895d00d6 0x80c0b184e914f5 0x11840e58203061a))) (q (q (w 0x29cc12789db07be 0x1cc00480d50386 0x2a620b1c0d300de 0x29cc4b783df110a) (w 0x34c1018a2f0387 0x20cc47d41cb82c6 0x197a12bc88310ba 0x6ac3f388e307a2)) (q (w 0x98424e8add0516 0x1a3c49b8713127e 0x1d6c4fc86d50e12 0x3342528bcd0eba) (w 0x280412b896f07be 0x34c11884610396 0x240b183cb14e6 0xcac58740d381aa)))) (q (q (q (w 0x1d6c49b862318a6 0x31044ed81638c76 0x1cc12741ab981a 0x10417a810306f2) (w 0x139462c41cb897e 0xc9c3698923163e 0xd1c13084a50652 0x204c441885d105e)) (q (w 0x2322127c8a10f3e 0x2a6212bc8bf13a2 0x93c0e18c530656 0xd7c00480d50796) (w 0x336469441c381a6 0xa540178497138e 0x27e436486730ce2 0xa044fa85c50656))) (q (q (w 0x2b4455c87530eaa 0x7fc2da81630c42 0x178440384dd186e 0x93e1af837900e2) (w 0x20fa130c591180d 0x1a3c3fa8521033a 0xa0419587530d92 0x58c5688ab911ce)) (q (w 0x95c230824f04c2 0x72c1af80df14e6 0x35400480d30386 0x2d9c184891081bf) (w 0x18fc27586330c5e 0x70c0e580df0356 0x2406a80d306be 0x187431f89e681a7))))) (q (q (q (q (w 0x14aa06fc4bf05d6 0x35466d805909d2 0x114c202843682c7 0x46c59c8b1d077e) (w 0x2fdc1878bf90352 0x3054310831509ba 0xf7c5e6875b126e 0x187431f85b3181a)) (q (w 0x37c0b184bf05d6 0x37e06980d50012 0x58e61c8c370a55 0x46440389c11745) (w 0x10242dd41ab86f2 0x9340f1858f0352 0x6ac12a824704a2 0x4e4154416382c6))) (q (q (w 0x305426e831509aa 0x12943ad89370f4e 0x28044b78bcd08c2 0xd7c0e5816313ce) (w 0x187431f8a7301be 0x35400484bf05d6 0x241488a8b01a6 0x28dc5a440d381aa)) (q (w 0x10c67e84e908a6 0x193425f8a1d0eea 0x37e06a800901a6 0x31ac59c827d1371) (w 0x44c3a8805b1962 0x2eec133830d0232 0x16cc2ed8cb31a32 0x2425f862d01be)))) (q (q (q (w 0x37e06980d50c9a 0x26e422683890c39 0x12fc06f837306e2 0x354069864d0012) (w 0x5c409c831081bf 0x9e41d282a90e9e 0x28cc19b82e712fa 0x2425f8a1d01be)) (q (w 0x261406a80d30c9a 0xa406a800901a6 0xa632481788013 0x1cba069c2f51341) (w 0x190419e40df8aaa 0x15e43af863a82c7 0x16fc2c985230357 0x7fc2d4858a8387))) (q (q (w 0x91e30680088397 0x1652126c3671105 0x25145ee424f8daa 0xbac67c4257856a) (w 0x99e57b858e84c3 0x9e622d822b12c5 0x9f62b889510a51 0x123213fc5511021)) (q (w 0xa460bb813f0286 0x2d4a184c09b0f65 0x87418842918522 0x153a185cc27067e) (w 0x15a441a4327837a 0x230c2cb88ca8653 0xd1e2b38ae0867b 0x9bc1cd81d5045d))))))) (q (q (q (q (q (q (w 0xe262b38cc6845f 0xe8a1e5cbc30c25 0x222a1cfc39f18d2 0x7921e8c5530ace) (w 0x6a40f543df808a 0x1554448440184e2 0x10f625b899a8833 0x18d226cc1a903c9)) (q (w 0x139627885ad068a 0x1352285c9070ddd 0x1c9c627450d9436 0x144e0e58cdc8a23) (w 0x14a61c7839516a5 0xfca2adc4bb0915 0xf5c1d945718086 0x1436690850c8b5b))) (q (q (w 0x20622dac2ef1471 0x216a2e2c2c505a2 0x2ec2316c7c711a6 0x15a4421465f88b6) (w 0x1045a446878ac2 0x6f402081e48d7b 0x1c9e2a988ae8dc3 0x2e4a398c4bb0fc9)) (q (w 0x3bc1ce473b858a 0x90c2c540ef8742 0x9641c242438bea 0x17d62b3888e870b) (w 0x21ea3a5c56710c1 0xdfa3a8c5530596 0x3364028867d0632 0xc664f98be080a3)))) (q (q (q (w 0x27cc18c84c907e1 0xc6c5eb44c99332 0x1db62b188908ebf 0x1db21dcc3b91121) (w 0x17d4463476d8ac2 0x1584422479f8eda 0xbc01347a78aca 0xa045b440278066)) (q (w 0x1f9610e82088f67 0x198c4ff80cf1429 0x1eca408c67f0cf6 0x20ce29187b3858a) (w 0x10fc442c189038d 0x2c4466589e29117 0x4240bf830491a7 0x17d63b685f4860b))) (q (q (w 0x31d23b6c70b0939 0x59469848fb9866 0x246e2518a6c9223 0x2dc249fc15d0705) (w 0xb8440e459d8b3a 0x1fc442442e1906a 0x48c56549459036 0x6600880188247)) (q (w 0x1eee2d487bb0bf9 0x227a164c2c91059 0x128c43a43b98772 0x22744198858929b) (w 0x83a4a8c5611182 0x190c547420f8b7e 0x25b636a821492c7 0x25f616a8367101a))))) (q (q (q (q (w 0x267410a814f0ea9 0x18d20a7c32b06ce 0x16a2f4c98f0bd2 0xaa459e80bd0456) (w 0x18bc27f8006930b 0x2f8a4c9c63f0c62 0x594522499b87ae 0xe440f449ad81a2)) (q (w 0x10401b8d59148a 0x292c46749b985de 0xbbc15482750726 0x27063f6860e9377) (w 0x117c1f0801501ad 0x71c03982530e92 0x1c0c22483f693a3 0x3ac4e881bd0a9a))) (q (q (w 0x112422240eb8082 0x153438187490992 0x23d452581bd0a92 0xaa41ca80eb0696) (w 0x6940e9817102ca 0x183c1778c2d0556 0xbbc15483951496 0xfcc21989e081d7)) (q (w 0x1c0c1d184490ca2 0x2f8c4dc89ad06f6 0x27040de85490a9a 0x3ac3f68a750982) (w 0x30b44bd804103a6 0xaac0d282a9066e 0x2cec45140eb85de 0xda0e9c3d90632)))) (q (q (q (w 0x74c38680d11336 0xaac0d28337185a 0x3ec2b7826904ea 0x7a41c88a750982) (w 0xbbc154804101d6 0xbbc07581e91376 0xabc02d40378082 0xfd40b5842b0a86)) (q (w 0xbbc0208a7507ee 0x7a4400839a81d7 0x28b4039806f04d2 0x3a6074803683a7) (w 0xd2e1ec844907e5 0xdee0de826903d1 0x10ac2a18d3f00b5 0xf5c05b83f707ea))) (q (q (w 0x55c0b2806914ea 0x1045c280e901a2 0x2bc06b40d185de 0x1c341ec80eb01af) (w 0xbbc020837b01a2 0x9bc0e940d181d2 0x24c1df854300b6 0x35e06b803681d7)) (q (w 0x114c21681531145 0xfd40d483b100b6 0x2d2404980eb147a 0x2dc068804100e2) (w 0xbbc06b816514ea 0x5c4e740eb81d2 0x1c40b2856f01d6 0x344074804101ae)))))) (q (q (q (q (q (w 0x6941a68bf081a3 0x3a60f0805a81af 0x2dc075c16b14e9 0xefc1fa415385de) (w 0x6a4137843e83a7 0x74c1c8c05b03c3 0x2ec0a980d70dca 0xbbc0688101015e)) (q (w 0x190446741d38082 0x9a41eb834d01de 0x1b940b283d50022 0x2bc05d815301ae) (w 0x16d402082ef0202 0x34c46740ef81a2 0x9a41eb80ef1002 0x16d40b283d50022))) (q (q (w 0x2ec0a980d70dca 0x1041778101015e 0x94436d40d381a2 0x4413480d31342) (w 0x16d40b281d307aa 0x54c06b86e5069a 0x34408080af0176 0x3a069c04105de)) (q (w 0xe206bc1a50e1e 0x10fc1fb818907aa 0x10413a844f03d2 0x40405788cf05de) (w 0x3be068804105de 0x14a41cc8bf91459 0xbbc02080ef1496 0x1cc06885b502ca)))) (q (q (q (w 0xfdc224839081df 0x3bc0a9804107b2 0x13444fd8b4881df 0xec1eb83b11146) (w 0x34c077816501ae 0x2bc4bf81530176 0x16d402082ef0202 0x100402d40d381a2)) (q (w 0x2d241fa845f0856 0xdec00889c281af 0x10417781010176 0x3bc06885b502ca) (w 0x3bc06980d701a6 0xbbc020897f02a6 0xefc01c40d381a2 0x9d422a89a107e6))) (q (q (w 0x100402d82ef0082 0x7a201cc2ef0082 0x35e17780411116 0xbbc05b816b1489) (w 0x1c9c45a40ef81a2 0x40606984c1098a 0x12ec26083190b59 0x2dac06980410202)) (q (w 0x1045c280d3098a 0x2daa0a9c10105de 0xf5c5b5416b877e 0x34c262816b02a6) (w 0x4041778041170a 0x34e07781e100b6 0xde06980af006d 0xd2c2e984330bfd))))) (q (q (q (q (w 0xf5c6ac40d388aa 0x59407d80af0072 0x24ac21f80d30e06 0x78402d803704ea) (w 0x3bc080837b170a 0xde177804101a2 0x24ac21f81bb0361 0x10401b827505de)) (q (w 0x14245cf88a28073 0x40c322864f0976 0x874114822f074a 0x2ea401c80550456) (w 0x10fc0dd870302ca 0xdec01b82751256 0x2e5201cc04105de 0x116c04440d1858a))) (q (q (w 0x3be195810681a7 0x16a07dc52f0ddd 0x165442c410198aa 0x18ea083cbaf10fe) (w 0x1e0a0a9c8eb189a 0xc3a0b2c317156a 0x5920b5caef13e2 0x73415c41658502)) (q (w 0x73638c86d50a7a 0x22520e9c31b0c4d 0xd9c43b41e188c2 0x9a651f82b8845f) (w 0xc664568597114d 0xe465308c310571 0xc341cac36b1899 0x5541e9439986be)))) (q (q (q (w 0x219a1d1c311061a 0xf4e43c882506c2 0x33e2215c4b51599 0x12fc50e443f85c6) (w 0x110c1fb44458c9a 0x14740a181728893 0x5ce5a480710a2a 0x28ea00dc01b14bd)) (q (w 0x22140f5445f89f2 0x2d242fc89a10993 0xbd4148807100de 0xa4625e80411496) (w 0x1bba00cc76b0031 0x2eaa233c4670a5a 0x62284c05503fe 0x44007800d0ac2))) (q (q (w 0x2fc173861c8033 0x153a294c7750c9a 0x2c9c39c452f8b7a 0x3401d8035195a) (w 0x127c371800f0022 0x1526006800f0022 0x342a4860d0e6d 0x37c2a4c00f0022)) (q (w 0xfdc22c8ac68adf 0x44006803b006a 0x15bc39a849f001e 0x3c008800d16c6) (w 0xa622a4c5490e5e 0xa04077447988f2 0x14a2b7c367057e 0x12fc593405389f6)))))))) (q (q (q (q (q (q (q (w 0x37e30680de8db7 0xa42371c28112f9 0x1b6c56346e58c1a 0xec01a80df0e6a) (w 0x37e0078011001a 0x4406f860d17d1 0xd1c06fc00d001e 0xb8c0d843478e6a)) (q (w 0x11640f481e50ede 0xd459c82750c9e 0x37c00c8ae08363 0x180c21983c88033) (w 0x193c22c81cf14a6 0x1c4400c85df04ea 0xd438181b10a9e 0x3c008800d0076))) (q (q (w 0x9d45154019868e 0x6c64778634806b 0x184a00cc019158d 0xb2c06f8ae10a92) (w 0x37c57080190e86 0x1c0c4f6854e839f 0x3c008800d0076 0x360e7873d0eae)) (q (w 0x3600680df0c1d 0x32007c2d70429 0x3600c874306ce 0x2b8a008c4b3164d) (w 0x3606f8ae1001a 0x6626f85990c41 0x1bc0aa82091689 0x2f42d58a57023e)))) (q (q (q (w 0x31541548985016a 0xee1a182eb17f2 0x73e1a18bbd1689 0x1b4035806901bd) (w 0x26bc1bc830e81bf 0x18342f04347823e 0x1c431e84070b12 0x82447780df00b6)) (q (w 0x874320834700de 0x2bc0e782a70316 0xaa405b8b2f048e 0x18ca06fc34305da) (w 0x16c06f8631086a 0x2dc05781cf043a 0x2cbc15382a9048e 0x1de206fc34305da))) (q (q (w 0x16c47d81470316 0x10d43c7822113ba 0x51e1a186310c66 0x260a0e7c0550efd) (w 0x289402d8a57012a 0x18cc21a8013039e 0x91a009c3430c62 0x4c0a382ed89e2)) (q (w 0x1de2009c3430c66 0x62c10e81cf0182 0x87459140c191f6 0xbb43c780c113ba) (w 0x30600980df0686 0xd0c02c86171309 0x51e060895b0026 0x296421986151215))))) (q (q (q (q (w 0x55430b82a9130a 0x256c1a18b450622 0x7a21a3c0130182 0x1d3c2d582090496) (w 0xa9c4c280450316 0x37c1a1861b0972 0x4c31e864100ea 0x152605e88ee8497)) (q (w 0x166647780bd0919 0x10cc485803b1311 0x256c31e85990b6e 0x10c1fc45998026) (w 0x10cc217890b0076 0x8143bc403b81be 0xec02d85b7017a 0xd0c1a3824b0b32))) (q (q (w 0x3044ad80130c7a 0x91c451403b828e 0xee009863f0076 0xee01d82ed0e35) (w 0x4e009863f1146 0x20ea060c4330911 0x289206fc8770f42 0x210a0a3c6330a02)) (q (w 0x92e447882b1496 0x18721a3c4ab0c25 0x2502280c2e70c9a 0x13ec319459985de) (w 0xbc01882b68b57 0x185e25b8b188bbf 0x159c439461b8176 0x7060c481c08c83)))) (q (q (q (w 0x132a381c0bd00b5 0x1c3628d851908b2 0x17562ea85d30019 0x12f402284c903d1) (w 0x5c426085b48993 0x2eec1b983a08b6b 0x169c22b85fa8e1f 0x1c6e5828b6e8e23)) (q (w 0x169c2ff84230b11 0x1c69644238b9a 0x10cc248405780ae 0xb8c1548c2d08b6) (w 0x1b4035800c8e5f 0x245c2a1810080d7 0x33ac266406d85c6 0x17d445541018c1a))) (q (q (w 0x25a43e1849c8beb 0x1cde26885f48e6b 0xdec1ed800d0202 0x10d424483b3008a) (w 0xb8c59784290b5a 0x406306806d0866 0x404034c06900d5 0xaa415380b5034a)) (q (w 0x2d0439b406b85c6 0x2ec15180450c1a 0xb8c03485ad0e5e 0x1b421984350852) (w 0x9d40f1406b80d6 0x79c1f5854e8203 0x183424484d10bea 0x63c08085b30b06)))))) (q (q (q (q (q (w 0xb8c03581bb034a 0x10cc21a8ccd0852 0x1584454406b80da 0xfae2df88c683c7) (w 0x160e32381690a35 0x342c1860d1951 0xecc02283db06f6 0x2cbc0d280690b5a)) (q (w 0x3334035834d054e 0x10cc214842f086a 0x20aa035c2e300da 0x184c1d9c56105a2) (w 0x4e426a88a287b7 0xd3403582e30552 0x2562214c62b0c8e 0xaa4214806b17aa))) (q (q (w 0x1e622c1c34d05c6 0x25ec05988ef12aa 0x10a617184290b06 0x10a401b860d0f3d) (w 0x24c40a18d128b07 0xb8c13a864512aa 0x10a62148583069a 0x322c1c3730019)) (q (w 0xc322dfc5d70bb2 0x8ac0d645f586e6 0x2f427e848c8e5f 0x20b4254889089fb) (w 0x12ac4154737988e 0xf5c1e083f08e73 0x9ec037827c8e87 0x9f63278d3284f7)))) (q (q (q (w 0x16a3b5c2050621 0x4f61878339027a 0x198a3b7c4f30011 0x5541bc47799502) (w 0x16323bfc311061a 0x239a3c1c58b0882 0x29823c7c75b126e 0x6da3ccc2891642)) (q (w 0x323d0c5210a4e 0x162a3f6c5cf0ba2 0x1a4a220c3af0882 0x2cc03446938eda) (w 0x2de05b86888167 0x264a0bcc63f02f1 0x1a26548814708b6 0xd343b6c6470c6d))) (q (q (w 0x5c4260851e910b 0x10d422d813c9117 0x229e2cb8840827b 0x23d60b8864f0749) (w 0x91612982450bf9 0x183431e8d0901a9 0x5c49240d59146 0x91612281c70bc6)) (q (w 0x24d21efc02907bd 0x2294290860b0db2 0x11640f0824507be 0x1cb406a84fb09d6) (w 0x8945bd86030bfa 0x249c5b3821f0452 0x18c40a4805b000e 0x356306863d0c5e))))) (q (q (q (q (w 0x52627a84ff1145 0x35631e862f01aa 0x240c2d2898b1145 0x221a122c0d50b62) (w 0x251443144f58aaa 0x14f44df8aa28bc7 0x20a437a889a91f7 0x240e569852310fa)) (q (w 0x6cc1ef85f70a35 0x76447d81910f32 0x182c34286d90cde 0x2dec2c885e31206) (w 0x26403443df872a 0x23dc00b88308133 0x124430c84bd008a 0x17de306848d0972))) (q (q (w 0x21440a587f11039 0x76445181e107be 0xd440a083150bc6 0x182c36c86cf12aa) (w 0x1834500800903c2 0x16c431989f70bee 0x9145528bbf16f6 0x76606a85a50c7a)) (q (w 0x240ec81791145 0x18cc4fb85f70c1a 0x18f41228bbf0b62 0x283c451417981aa) (w 0x18342fb800902f2 0x5044fb8bbf0b62 0x255431e82450c66 0x283c4c3417981aa)))) (q (q (q (w 0x76630680091146 0x76424684b9130d 0x18cc0a089f70c1a 0x3544aa863d048a) (w 0xd8c43240d582f2 0x345458c414190ee 0x249a0bcc98f09f6 0x1dc442541d989fe)) (q (w 0x31cc45f414b8296 0xa04169814e848b 0x71612881c4829f 0x2d4a128ca1f048d) (w 0x4640b1811302ee 0x39407382510c7e 0xec27884d5017e 0x290450940e58aea))) (q (q (w 0x5dc30680e5036a 0x13540898119017e 0x58c01d80d50aea 0x1854128863f09e2) (w 0x18fc459403b84a2 0xec06a825101cb 0x259c30a85748077 0xd5a01dc03b143e)) (q (w 0x39e0a282290546 0xec4858615143d 0xd9c425403b848e 0x5de2ea854e82c7) (w 0x24120dac2c31049 0x10461042518c1a 0x89433881eb057e 0x328c1ae828105ea))))))) (q (q (q (q (q (q (w 0x14a40a28a99017e 0x303418a809b09aa 0xec21584e70c1a 0xa8e1238251096a) (w 0xa8c1758cf91915 0x357c21584e712ce 0x18344f3824704a2 0x10406242a38076)) (q (w 0x134457b89fd0872 0x10ac25a80bf018b 0x91c6af84e709aa 0x2c741e1806885a7) (w 0x2541698c5517f2 0x357c273896709aa 0xa8e15182470856 0x2412169c1a303d5))) (q (q (w 0x314a151c60d0546 0x303445b80cd1012 0x2a6417a896f05e2 0xec30682a305d6) (w 0xf0e56b842a86bb 0xa8c17a82eb06ba 0x1cc50342a3848e 0x192c13a84b90992)) (q (w 0xf0a1aec2f1174a 0x187412382f505d6 0xa8c12384b50c92 0xf0e05d8b368547) (w 0x123426a83c50bb9 0x29c21efcbb70912 0x67421cc2150656 0x15d405c81b089ff)))) (q (q (q (w 0x178e25e803b09e2 0x141631985051449 0x36407285570495 0x23241f1860d1176) (w 0x210c3068b0081cb 0xb1c14084fe8497 0x17de4b68a4c89ff 0x2b3442c809b0add)) (q (w 0x1e5c00486571982 0x1314306880b0fa6 0x292c072861f10fe 0x22ca072c8a90496) (w 0x22ec2ab8843088a 0x1622072c0e50c1a 0x291a125c7b711ee 0x39630688bb01ca))) (q (q (w 0x1232125caf70495 0x287a262c0b909e6 0x26c2b788c90c7e 0x202c3e98797159a) (w 0xd3421486308c2b 0x11844b88732869b 0x34d443346198946 0x28344eb82448c7b)) (q (w 0x3944154245917e 0x5600a811e8ce3 0x1a2043c08700d1 0x46c0344095812a) (w 0x2be05780688237 0x1a2058c0b100d1 0x4440344115822a 0x1a605a80688223))))) (q (q (q (q (w 0x258a05aca170075 0x924121411f89f6 0x9261448afa8487 0x1b920b2c2bf02c9) (w 0xa0412b46e58052 0xa46179829084af 0x6da2fbc2bf0bed 0x28414c47718d6e)) (q (w 0xda431d4299850e 0x2f1c31d47f18b86 0x19c00c867b19a2 0x186420f86209063) (w 0x1ccc39f893709be 0x138405286fc883f 0x4161778104814b 0x16c44aa898b04f9))) (q (q (w 0x116430186198b4a 0x8dc4ff46fd84ea 0x2ffc32c862e9177 0x10457b48fb89e2) (w 0x39c1ab822503d6 0x13c4485857509a2 0x12f426282f50bc6 0x178e004886481cf)) (q (w 0x206c17586e31091 0x2e94014861d10be 0x219c25a864918f6 0x178c3bd87eb0f6a) (w 0x178e5ba80d510e2 0x34e28280d31521 0x3823b4c4bd0ed1 0x32c04f84810d46)))) (q (q (q (w 0x32e30685e2813f 0x16622f1c5351699 0x3a2ccc1710c9e 0x193c574400f86ce) (w 0x1a8e13a8b470bfe 0x20a2029c64300a5 0x165c446477b8b2e 0x240e2cb889a8f6b)) (q (w 0x1e52492c4c114cd 0x17fa3cac5970b46 0xa2c07d49358baa 0x17545c0800c81f7) (w 0xae32785d50056 0x1ed24a0c5971171 0x15a445349458ace 0x1754400854e92b3))) (q (q (w 0x25b6227800c92c7 0x16443e5802b12c9 0xdcc08c830e92df 0x17ec22c894492e3) (w 0x1f2c2c889650c9e 0x17c422b870e928b 0xc622f8c1690c9e 0x146c3018273186e)) (q (w 0x1d5c475886b0be2 0x16f42c8861f0e7a 0x17c60b487cb0c9e 0xb141d2854312d5) (w 0x1ed42538613057a 0x9d4301845908ae 0x193c0b485f112b2 0x1f2c4a2896f0b22)))))) (q (q (q (q (q (w 0x16843ca43a592ca 0xe0c066815c8be3 0x17c411f823700c6 0x1cf43a388f10ce6) (w 0x6e431d82cb12ea 0x32044b9867d0d5e 0xc622f8c5a1074a 0x12ac481877b1982)) (q (w 0x8fc2fb896b0946 0x187c4b2897300be 0xe940dc863b1902 0x86202fc5a10f2a) (w 0x25d42f887470ce6 0x6e464082cb00be 0x1743ca405f874a 0x99202fc5a100be))) (q (q (w 0x12ac0ae83830ad2 0x19b44ba87cb0bca 0x19f436186af0eba 0x19cc66c85a10432) (w 0x6e4165805f0ec2 0x17c64b983a51902 0xba4392854b1341 0x96c4b585ff114e)) (q (w 0x5741c18bdd04b2 0x19f435785910ef6 0xb2c66c85a10432 0x11644b983a51902) (w 0x17c41a389650f96 0x19b433985670f6a 0xb2c02f875d0ec2 0x17e1d281b91902)))) (q (q (q (w 0xb2c02f8081068d 0x17c61d28c810372 0x84c3b0812f0dd9 0x25aa361c32f0c76) (w 0x125c18c85951982 0x96409686eb0daa 0x240c36185bd0bfe 0x11642f8877b0946)) (q (w 0x2044ba85670f6a 0x1f2c2c881b900be 0xe94640861f0596 0x183419e405f92ca) (w 0x10f202fc61f00be 0x17c4a041b9974e 0x9d422c8602874b 0x154c1d245958c9e))) (q (q (w 0x1b0e2ab88a68be3 0xe944b284b5174a 0x187c3e585f1067a 0xc6600483188ddb) (w 0x17c419e805f0dda 0x17c18c46ed8c3e 0xc6630f85f1067a 0x1892387c5550749)) (q (w 0xba41e1479596ba 0x18740ef81728787 0x259422c84bf0c06 0x364376805f0b22) (w 0xcf43e5870f0f6a 0x259202fc61f0be2 0xcf43e5805f0c92 0x1b0a02fc61f0be2))))) (q (q (q (q (w 0x1c3c3da87cb0dca 0xc641d2805f0ef6 0x1bb430f85f1067a 0x192425a861c80bf) (w 0xb04166881883bf 0xe9614489088633 0x205a2f8c1690019 0x1c1c1bf8263074a)) (q (w 0x1d4c3aa86d50ce6 0x292424e42638636 0x2b400080dc874b 0x22cc25a861481bb) (w 0x26230ac87f048e 0x17342c540998166 0x1e4464384fe8d87 0x1b9643d87cd1006))) (q (q (w 0x1a376c60d1881 0x35742d589930866 0x5ca383c4fb0c7e 0x12fc0b9c0430c1a) (w 0x2f6a387c4590c92 0x1d5659280730886 0x1b6c3bdc0f90a39 0x12fc30e84590eaa)) (q (w 0x1d56324860d0e1e 0x1d5424780f307f1 0x12fc324861d08b2 0x1dec1fc40f38e1e) (w 0x116425f861d0e1e 0x5b428e47558c92 0x35430680090a0e 0x12fc324870f08b2)))) (q (q (q (w 0x21436d450781e6 0x18742838a0f01f2 0x3cc38784bf0c92 0x10cc13b40858eaa) (w 0x11643aa808500b2 0x18345a440858c92 0x9fc07240f3897e 0x5cc306808501f3)) (q (w 0x104c3ac4173897e 0x114c2d98d611886 0x1c1c4c84277889a 0x2bd4156427784ee) (w 0x5c1e081cf0e5e 0x9e46b0441388b6 0x9dc2ed81470792 0x183422d84530826))) (q (q (w 0x314c13181d2828f 0x1d641d180cb048a 0x2bd41cc84fb0b66 0x1cbc02d82ad0442) (w 0x116c26e8591039e 0xfd41f083b1002e 0x21430682f7028e 0x114c25f861d057a)) (q (w 0x51e0218173089a 0x914629826316dd 0x26c400a41cf8196 0x30443ac806f012a) (w 0xc341d1877f0622 0x8b41568399039e 0x16ec02a822b0442 0x338c00ac5910b66))))))))) (q (q (q (q (q (q (q (q (w 0x2140a3860d05ee 0x114c25f861d057a 0x287c004414782e6 0x74e306827e839f) (w 0x396042814701ca 0x51e04281d31151 0x290a0e9c7d90bc1 0x2acc4b38c89038a)) (q (w 0xa84034805b03a6 0xbda0e2c4fd053e 0x10ac1e081c501f2 0x2140a380091abe) (w 0x5cc22684530c3a 0x39625f860d01ca 0x21fa07cc4410b19 0x14020a3c82b06c2))) (q (q (w 0x2a744524173897e 0x916117863a838b 0x98e114814500b5 0x201a13bc0b1091d) (w 0x2404317427989ce 0xa7c5538504853f 0x149c147868c853f 0x317c2048cfc851f)) (q (w 0x8d400642f786e2 0xf863238a188733 0x1e8c3b385250ef1 0x254a209c2830dde) (w 0x1aa435d8109030e 0x17402386dd0826 0xa0c37789370fc2 0x284299829a830f)))) (q (q (q (w 0x1f8436386ef030e 0x61e1418321126e 0xa0c0c3847318b5 0x203a0c3c6c70642) (w 0x11ac3fd8187048e 0x24720c3c93713d2 0x154c40244138a6e 0x1f8416284128883)) (q (w 0x1fca209c6c7126e 0xb0c3ef444d8ace 0x1412283c7750a0b 0x141c0cc8ba5097a) (w 0x141649b8b068333 0x12e41c345079016 0x2e941788275097a 0x24740c88d0d070f))) (q (q (w 0x203c36385070332 0x6660c387f70826 0x12f63ff842b0ff5 0x1ec25e809b02c9) (w 0x61c3fb8413101e 0x19c20b2c1990fde 0x61e14b82d511d2 0x14cc2cd87d30a15)) (q (w 0x2b416a891d02fe 0x1a5c33d808b08d6 0x330c0c3801f0cfe 0x2bb40b283210d8e) (w 0xd8c4af81290506 0x239c4ce84210dba 0x1bd43384187926e 0xc840c388e9113a))))) (q (q (q (q (w 0x61e49b82830d8e 0x37c45180291045 0x1b0c00440df8d8e 0xa0c23586f501be) (w 0x37e1be86c70642 0x124404d82bf052d 0x162c2c685cf075e 0x17c26e86c70642)) (q (w 0xd8c66181ed030e 0x267447385910dba 0x1d7a0ccc283126e 0x1b7449b81990506) (w 0x2444a419986c6 0x17c06f860d0332 0x164466181ed030e 0x1b7449b88e706c6))) (q (q (w 0x14840f086ee81bf 0x91c30688a50506 0x24dc58388b2830f 0x6741c3883c8333) (w 0x1da40da42d58322 0x66443c82d5137e 0x61c06f86c70642 0xa4c18c8ae48333)) (q (w 0x2b343d5883a836b 0x1dd40da82970136 0x1b1c1908283174a 0x6d60cc8187096a) (w 0xa5c04d8acd10ed 0x12d414980290296 0x20d416087aa8297 0x1b1c19082830296)))) (q (q (q (w 0x6640c380df036a 0x24dc583887e8297 0x187206fc14b01be 0x19340c384b5057a) (w 0x3e206fc19901be 0x330c2c8805f03da 0x123c26e836b0c52 0x2b3436e8937091a)) (q (w 0xa0c06f82970136 0x61c25a86c70642 0x1e6c47240df8332 0x19456c40f98fae) (w 0x1afc06e81f5126e 0x199c34186ab0d32 0x1b741418ab71502 0x1f84210801f02ca))) (q (q (w 0x24dc19086250266 0x15cc36383210536 0xa0c49b87e100be 0x1f5c59f8cf48297) (w 0x1bbc0a582db013a 0x7c4df80df02ca 0x189409987e10842 0xa0c190829b126e)) (q (w 0x2adc333409d8d8e 0x1f8421081650d32 0x52e49b83210c4a 0x2340a582c30159) (w 0x7c4df809d08e6 0xa6c49b86250266 0x23636382830642 0x1cb4300845b0305)))))) (q (q (q (q (q (w 0x2760b888f508a2 0x168401086670d49 0x198c1d383c6815b 0x422099c7d70042) (w 0x26c20b81330d52 0x82c056862909ba 0x288c1b58cc302fe 0xa5c053889f0dba)) (q (w 0x1b1c41680a3121a 0x59406f808d0826 0x138c49b83210506 0x330c10580ad0c52) (w 0x1b7449b8a2306d6 0x28c046802102ca 0xa0c14b80a7121a 0x37c41686c70642))) (q (q (w 0x104c41682c30826 0x37c45a80ad81be 0xb6c05184e28267 0x840b286c70506) (w 0x1894210808d042e 0x52e49b87e10642 0x1a0c34c86bf01ba 0xb1414b8a550cce)) (q (w 0x1b74363828308d6 0x23410b802102ca 0x4cc19086250842 0x24dc3f0805f0ae6) (w 0x52e0a5882081bb 0x14ec0a587731049 0x1f84046892301ba 0x4cc49b8321015a)))) (q (q (q (w 0x7d40478108815b 0x1aac36e8283136a 0x8434186bf0cce 0xc84312842102ca) (w 0x23449b87e1042e 0x23c0008304811f 0x199c35585330dde 0x840b286dd0506)) (q (w 0x1894210808d042e 0x649b87e10642 0x193c0b8835f073d 0x295445a8303057a) (w 0xa4c17e81210252 0x1b1c190861f0506 0x37c28288c70dba 0x14cc04786ee81bb))) (q (q (w 0x24dc3f0808d0506 0x3741b58cc302fe 0x1b7449b83210c4a 0x23620980ad011a) (w 0x2952047c4b71925 0x189436380010f8e 0x24dc19080df011a 0x2362598a668003)) (q (w 0x10405882d300b5 0x1352056c2f5098a 0x2e9c4a340dd8226 0x12cc4a440df80b6) (w 0x4ce17189608243 0x2ca40a5c1ff0621 0x61e3068ad482cb 0xdda0ccc0cd01c5))))) (q (q (q (q (w 0xf042444025804a 0x61c2ab8804836b 0x17402480470096 0x7d62a88804830f) (w 0x2ec3f481a917a5 0x85e2b0880a8417 0x61c3f180370899 0xb0416887de8583)) (q (w 0xb0416287e68583 0xb0416587ee8583 0x1f7a169c6130583 0x1e403d85990332) (w 0x85c16081870fc6 0xb563ff83670fde 0xb0403c807b0331 0x446088805a80f3))) (q (q (w 0xb544a5874505a5 0x25c2da87de8333 0xc3c0c387e30956 0xd9c3f781211776) (w 0x1fda16ac7ff0332 0xbd60cc82db8946 0xbd416a84a70fe5 0x1e7466c41998332)) (q (w 0xe43f742d58582 0x19cc03c83830fbe 0x184c3a287471296 0x1f8c160807d00f6) (w 0x125c12b4079830e 0x82c40987ef0fce 0x1f7c3fb8a890b32 0x1e425584a30ffe)))) (q (q (q (w 0x61c3f1807b1772 0x1e60cc844d0582 0x85a0ccc66d05a5 0xd4405407980f2) (w 0x18ec3ff85590b7a 0x1102169c1870fc6 0x17402480470096 0x2f1203cc07905eb)) (q (w 0x1fbc19580250a6e 0x2a2414080391026 0x82c40587e71772 0x1fcc3ff87df0ac2) (w 0x1f417a84a70956 0xd7c16081870fc6 0xe2a012c2db00f2 0x202c3ff85d50c9e))) (q (q (w 0x184430787fb0ada 0x1fbc1b88373001a 0xb4a16dc35f05aa 0x1fbc16086131242) (w 0x1245dc880505aa 0x3402e804b008e 0xb543f7837106e6 0x9416d87f306be)) (q (w 0x1d7431d42d380f2 0xf642a781990b7a 0xb4c40585591006 0xdcc00682db0fe6) (w 0x9416a87ef06e2 0x85a012c07906be 0x23ac2de87ff006a 0x61c3f181990eba))))))) (q (q (q (q (q (q (w 0x202c5dc803880f3 0x1e425585610fbe 0x61c3f180250fd6 0x1b5424b8a9480f3) (w 0x1fbc66c82d50dd6 0x1fac1b582c100f2 0x2442012c44d004a 0x2d4c0ab81b904de)) (q (w 0x10417781710b6a 0x12c012844080f3 0x9602e8049008e 0x1f403d83670705) (w 0x13e418f407d8582 0x6e6228800c8333 0x1d5c31189a50c75 0x85e39f873d126e))) (q (q (w 0xe8430081690371 0x1bac03e41b98c9e 0xb043f58a0b0daa 0x1bf43f780250366) (w 0x61c3f185670fe6 0x2a242b0880b0c86 0x184a169c5611016 0x1b5433682b9092e)) (q (w 0xb0403e83670dd6 0x1f7a03ec0250366 0x5a43928217068e 0x16f42ea854b0b22) (w 0x9d432780350b2a 0xb4c409807d0fde 0x9416081870fc6 0x154c40185670fe6)))) (q (q (q (w 0x963ff85611016 0x1f6012860d101d 0x202a12bc2bf04ad 0x12c0fa42c18aa2) (w 0x202c02e8049008e 0x94407807d01aa 0xddc4a7807683eb 0x7d4409832b057e)) (q (w 0xb4c184879485a7 0xcac03d82bf06ce 0xbac3f381f51026 0x1f8c5d281df0fde) (w 0xb04012880f030e 0x1fec00487ff096a 0x94407807d100a 0x124023804b00ba))) (q (q (w 0x742bb803e804b 0x137c537401d804a 0x1262a5827a808f 0x2ed2025c2470489) (w 0x1760f481eb0376 0x354455407b8726 0x1bc3bf407d9152 0x434203805a80df)) (q (w 0x43610281ff022a 0x1f4a0c3c28b13bd 0x116428a41f58aa2 0x192400484e7096a) (w 0x1824382869a848b 0x1ef425486d101c2 0xbc01987a9048a 0x10ac04d8031005a))))) (q (q (q (q (w 0xb600481df057a 0x1ee42ef893300ed 0xb463887750f62 0x3540ef87db057a) (w 0x24215809b09ce 0xce31f81ce805b 0x14fc3e4802d03e9 0xb42a987d6805b)) (q (w 0x18343e6402d8f8a 0x11dc01340e1805a 0x108414b870b09c6 0x95c36b812f0432) (w 0x239c14082bf0656 0xbc3b187a5133a 0x1b14373874d0062 0x1ef2097c02506ce))) (q (q (w 0x3843eb81cf8ace 0x9160708aae83eb 0x128c01342478f5a 0x1f5a013c0e10fae) (w 0x1ec212bc0e10596 0x95c3dc8037058a 0x1f0407087d70e66 0x1f5c0e782450f5a)) (q (w 0x15843e941cf81c2 0x1cf44b4802684af 0x73e0e780278f82 0x1ea4257802713a5) (w 0x1f0407087d7039e 0x3842b087d6804f 0x1f6c3218d08839f 0x9c3e4812f0f8a)))) (q (q (q (w 0x1f5c16585df11e2 0x4be0e787d301c2 0x9c097820b0f61 0x1d1c1a3412f8f92) (w 0x1f5c16587a90db2 0xd9c03141cf81c2 0x4bc018802f039e 0x9143d680e10fae)) (q (w 0x17540b4851c805f 0x193c22c80350063 0xbc3dc802d0f9a 0x95c0fa80270966) (w 0x1f2412380e10fae 0xb60b88924804f 0x15844218ccf1079 0x21ba017c569006e))) (q (q (w 0x1c0c1e340e18512 0x13042b8412f974e 0x7d62b38892839f 0x22fa122c6490861) (w 0x155442a883f0dca 0x20dc0a78872848f 0x9c42688930f02 0x146426e8247004a)) (q (w 0x220a7c0d50c92 0x9140a7424789ce 0x53e261877502ce 0x192401482f301c9) (w 0x1dfc608830c81cb 0x18340a787ec848b 0x174425c84c8829f 0xd745d282f104ea)))))) (q (q (q (q (q (w 0x9ee272805a84af 0x3206ec2ed01b9 0x33f41b88373146e 0xb0402c852a8583) (w 0x183416c88ae8583 0x1834289800885a7 0xb6617382a485ab 0x349201dc03b116d)) (q (w 0x32216dc62109ba 0x1d5c457887906ce 0x17c25c82db0e9a 0x183400482d30076) (w 0x113c22486008193 0x25c40ba8201001a 0x10c54180cb1776 0x324139864b174a))) (q (q (w 0x12e41ef805500b2 0xb4c128860d0012 0x324148893c8193 0x183400482d304a2) (w 0x7ec0d382448193 0xf044b380950682 0x164244848d09aa 0x183400484b907be)) (q (w 0x54c56488ae82eb 0xc54313874d0eae 0x24f4175826118aa 0x12e41ef817509ba) (w 0x324004803b00be 0x32416c82d30c1a 0x2416984b904a2 0xa94482403b8c1a)))) (q (q (q (w 0x2416984b905ce 0x13bc4a340c98c1a 0xec12b89048403 0x276a122c60d0012) (w 0x30f42de8591196e 0xd7c26e8bb71a8a 0x33541b8800d081e 0x2a0c0658bbb12e2)) (q (w 0x80406480b5048a 0x183400482d30972 0x2a0c06582c10076 0x2d601d80c9048a) (w 0x1fb408c8b9f02d5 0x35454180cb05aa 0x12e424680b50076 0x326306800905a6))) (q (q (w 0x183400480dd04f5 0x1834064890481bb 0xd7c10988b68193 0x1fb41d183150fa2) (w 0x137405a81cb0b7a 0x13c454180cb03fe 0x240648bb70076 0x9fc30a40c98c1a)) (q (w 0x18340648a990427 0x1b8c41240c9816a 0x21e401380250f1a 0x3244298291116e) (w 0x183400482d3016a 0x2b3a122c60d120a 0x13c42ba80dd01ce 0x80401d80c9048a))))) (q (q (q (q (w 0x183400482d30972 0x15242ba40c9816a 0xc0a06ec4f119ae 0x23ac3ad86dd1576) (w 0xe5418a85bd0512 0x27145fc8ab30196 0x2f4034805b132e 0x195c244848d0782)) (q (w 0x2d401d820101ba 0x12e406482eb0c3a 0x39e306800905a6 0x17b447c8487035d) (w 0x6a41ac821f0556 0x34f44cb826118aa 0x195c073876f176e 0x37405a82eb0c3a))) (q (q (w 0x12e401d82010192 0x24f4306800905a6 0x2bdc268403b8c1a 0x28dc59280430db6) (w 0x18340048d5f048e 0x3940a787ce816b 0x12d46af80b5098a 0x2baa05ac60d0012)) (q (w 0x2d401481df05d6 0x2d63068009096a 0x5ac13181d30129 0x293c17b858b0812) (w 0xcc4ae89e5180e 0x3410180b50856 0x91c51b800904f2 0x9543d740958c1a)))) (q (q (q (w 0x8b40b28cd51362 0x2fac04a843300b6 0x32c13c800d0406 0x10ac0198a990326) (w 0x91c51b80091abe 0x32601d80b50c1a 0xa9c15e82e70029 0x10cc02d822d0456)) (q (w 0x74c55940158c1a 0x1a4204805b034e 0x330400a895d13ca 0x10ac01980c909fa) (w 0x28dc00484b51abe 0xec05a860d048e 0x2cf40e98358802b 0x1a420481a517f2))) (q (q (w 0xcc4ae89e50a02 0x2d41238a370856 0x183400484b509fa 0x2f7c59540c985d6) (w 0x13f417580c90866 0x183400484b51abe 0x1edc0568ad68193 0x32421584b50496)) (q (w 0x10cc2dd8227002a 0x183401980091abe 0x1342019c03b016a 0x183412380330b02) (w 0xc5c58440338076 0x111462982bf1a3e 0x279404a8af70196 0x32454c82810066)))))))) (q (q (q (q (q (q (w 0x357c12380b5002a 0x2401d842b0136 0x5d444740158c1a 0x2a3454c85510aaa) (w 0xec12382a30426 0x261a019c0150c1a 0xa8c0198095810a 0x135425a842b0a52)) (q (w 0x2401d8247002a 0x8ac59540098c1a 0xce012867a802b 0x19fa01dc0250cf9) (w 0x9402740ad804a 0x2d60128682809f 0x186013802500c1 0x32601380250cd1))) (q (q (w 0x376012802713fd 0x39e01380250d15 0x53e013802511c5 0x19920b2c0270cb5) (w 0x94271416b804e 0x64e013866082eb 0x6520d7c0271535 0x26f20cac027004a)) (q (w 0x945e341d3804e 0x9c59f4201804e 0x9401382148427 0x940138728842b) (w 0x9c0128cd0848b 0x9c0128cde848f 0x94601283348497 0x2e01380250015)))) (q (q (q (w 0x47601280270239 0x241a12bc02708f9 0x944694261804e 0x146013805084f3) (w 0x9ee01380251021 0x48a0d0c0250341 0x1b8a091c027004a 0x3ba13fc025004e)) (q (w 0x15ba077c027004a 0x2cca148c027004a 0x20c2151c027004a 0x10e2152c027004a) (w 0x17da155c025004e 0x13fa160c027004a 0x22ea169c025004e 0x3a16ac025004e))) (q (q (w 0x3e2007c027004a 0x9c0c34025804a 0x7fc527877e804f 0x2430681c481f3) (w 0x1e241488850830f 0x205216cc0d5115a 0x18344528877174a 0xb6e0c384b50012)) (q (w 0x12d4246809b05b2 0x261a16cc009030e 0x22b2014c02901ca 0x35442887c313ea) (w 0x13740c3800905b6 0x110c07940d585b2 0x39622c86db1456 0x61c306802901a9))))) (q (q (q (q (w 0x183404a81868053 0x35617581de812b 0x35425a85010129 0xca014c1870052) (w 0x2427a409581ba 0x356004860d114a 0x3ce004860d1149 0x18720c3c1650065)) (q (w 0x12fc324808505d6 0x85436a800a810b 0x21454e400b857e 0x784456800b10a2) (w 0x1e2407980d50052 0x2e004822f10ee 0x1a2406583ef02a5 0xa40f0860d0026))) (q (q (w 0x1f407985c10c7e 0x4e00486110016 0x203436a875d0095 0x157441d8a4b1046) (w 0x170400988510502 0x21dc005863f00fa 0x35401480090c22 0x94c3a4400b81e6)) (q (w 0x6246b181c719f6 0x193413a892d03d6 0x15544ec401385ce 0x130c02280130053) (w 0x4e00581730c1a 0x18340098ba50051 0x1834452800b02e6 0x5cc30689870012)))) (q (q (q (w 0x109c54e40138016 0x2c004883b088a 0x1472009c0f30026 0x11641f280e5072e) (w 0x10c0e284bf0c9a 0x72400580090c1a 0x2e00587750026 0x4c005855f110d)) (q (w 0x24451800901e6 0x298c6a988448013 0x4e35a80e68017 0x1882014c3eb1185) (w 0xb1442b404b80be 0x4d40ba407d9186 0x35626c8ac0810b 0x209a072c341135d))) (q (q (w 0x69409940f38956 0xa6376802882e7 0x62642687e110c1 0x7163158c6d11dd) (w 0xaba0e3c0690919 0x2d9c31a41df85d2 0x94e37c803283c3 0x3f2157c9270ed9)) (q (w 0x229207ec1671712 0x2454242bf8aa6 0x88c0f442d99076 0x113c1fb41e783ce) (w 0x2dc1e142db87b2 0xb9e02082e9016f 0xba401b80b71a21 0x127c2b4883d0082)))))) (q (q (q (q (q (w 0x18443df88cd11aa 0x2e40a18a74816f 0x16c21683f88287 0x7aa175c8d5093e) (w 0x16457f42ed84e2 0x9dc1eb872685e3 0xbc417687310346 0x10459b848705d6)) (q (w 0x184446687bf0286 0xe20a1c49f11aa 0x10424f872705b6 0x50c30887bf11aa) (w 0x125c4fa414391b2 0x137405b8853116e 0x13c4451427790f2 0x1efc0a182ef04ee))) (q (q (w 0x2d220a1c611119a 0x23ec69e86c30bda 0x23bc0fe8ab30c5e 0x2c4062805500b2) (w 0x228c48585750782 0x23340a187bf0082 0x15624f88d50c22 0x31602080c50875)) (q (w 0x10544fe83b10e61 0x21e2062c0c509a2 0x6ec0f2826f0522 0x1e3404d80b10346) (w 0x1c9c020849f091a 0x2dc42984d10822 0x1640628055116e 0x184446687bf0286)))) (q (q (q (w 0x123202ac49f11aa 0x15445140b78286 0x2dc41e4055907a 0xf1402d80b9093e) (w 0x1efc466805511aa 0x115446c40b78c22 0x122c05c805b07f2 0x50c3df8041016e)) (q (w 0x235430888cd107a 0x3aa02ac055093e 0x15a402a40b785de 0x3162b0873880ab) (w 0x2da075c0411695 0x166c45940b78172 0x5ae0b587708287 0x28605080a9030d))) (q (q (w 0xc3a13bc6b9029d 0x4fc0bd4115822a 0x424353814e827f 0x5ee1bd800c8213) (w 0xb02175cb311339 0x9d467742c186ce 0xbc6177874085db 0x24fa179c2811429)) (q (w 0xec31d82d50d5e 0x1cfc49b82470066 0x1d1c339873d0eae 0x5bc40080e8848f) (w 0x33ec2a1893102a2 0x3a622884570c9e 0xbd600485671155 0x24dc37785330c45))))) (q (q (q (w 0x225426f803a85ef 0xb7417043038f12 0x2d1c0a885d485bb 0x54613a839d1262) (w 0x6ec00680b101f9 0xb8602081e50dc2 0x1432182c5cd0bfd 0x252184c8a3176e)) (q (w 0x15844554095883e 0x22c57343198012 0xe0460f812b03a6 0x1b741be814106fe) (w 0x1d1c339873d0eae 0xc5c39f86c7052e 0x22ac16b88650506 0x1b0413243218012))) (q (q (w 0x240f188aa866b 0xd762b3888686b3 0x4ac119808b1285 0xe04108837f03a2) (w 0x26ac14b8301183e 0x1d8436486dd0ce6 0xa0c16b875d0eb6 0x8ec091412b862e)) (q (w 0xa5c1808c1f01b6 0xc5c14186c70dba 0x12ac026815c81b7 0x8dc35686c104ca) (w 0x36c374837f05aa 0x4ac4f5831705ae 0x22ac17e837d0282 0xdb8012))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229256563482677),(2,30830375736082308503060484),(3,139101912670389),(4,249),(5,136351522816057),(6,13825851550),(7,15495828038394260660228),(8,8892344070555641102472),(9,2416686),(10,1067465274222354605),(12,1711436585058869325),(13,4612172442925231702064),(14,2804229382568962916361),(18,9150125528802193063954),(19,218257487716356),(20,131957099790447),(21,8892393620048757399710),(22,8892344074403931758745),(23,905329640121507961),(24,633898146713330604612771250369),(25,1747438439814627332),(26,8892402623947866644649),(27,905329640121639065),(28,72846303955395498699202713),(29,1769956437951479812),(31,145140367032329),(33,11275534473),(34,13423018121),(35,12544348968460132958285),(36,4868370110038246351143836576981128),(37,208922913775708),(39,1842014031989407748),(40,65304815943804581658359790236694970372),(41,1139543212648308949),(42,15033376857),(43,1139510222869733529),(45,13691617436),(46,69822439780765996345008264),(47,15704498285),(48,3317806),(49,11437526296993122795542),(50,1711436583582212125),(51,1711436583582310429),(52,959373385405841557),(53,8744797139563191902377),(54,959378883769442473),(55,864794495098896543),(58,131954281685163),(59,11363757335096391540756),(60,633893310161420840716457025689),(61,636371002780062700081599815816),(62,1117021362528796729),(63,6789212563826609037448),(64,13909408017268712341533),(65,11216124833512066236456),(66,3431472741864211578884),(67,13020446739),(68,1153060608667197621),(70,72846082657523606574604448),(71,9150598489783376216147),(72,124824616366432827151122451),(73,106663500767381),(74,309521582963587130658792898564),(75,1269911),(76,7158151941202839290006),(78,633898146196713666563513122969),(79,217903139613466042903239483400),(80,210472778704296257388619669508),(81,93091900048575593386844185),(82,309521583074398219282258567193),(85,10182836931263069331474),(86,1783467236833591300),(87,873797844385079445),(88,959373384130699413),(89,873797844385112213),(90,1823999633479925764),(91,65289853477495015019356313),(95,98966449619093),(96,1067474072463122637),(97,954869236425367636),(98,131951596871769),(100,3350574),(101,16711630906),(104,131953475919929),(105,1153060608600088757),(106,60452969494814794907189369),(107,69520651088250305569431705),(109,539775710335188221008139321377),(110,3186734),(111,8302007727800288903324),(112,136351925076019),(114,918837140468916378),(115,3244078),(116,72846082607973014214877320),(117,69822882466588920235974809),(118,1080994218401947820),(119,309504657153562302308400922628),(120,4543804502870746586786549281783956),(121,1035911485299933273),(124,8707921654269074694317),(125,229255355711523),(126,557138306830746684840423358600),(127,68010047216050380687458452),(128,8892199939422498898084),(129,7969853728537095381128),(130,68009493813728169870696596),(131,11438062295175687700502),(132,25290646708242),(134,8670884048183659585691),(136,7527145383217088184475),(138,7158192487895150117023),(139,986394981894971547),(141,986394983572717723),(142,4612127416275209461764),(143,1139543211977121993),(144,123709353992393),(149,115759111844605477744238645),(150,11806208975238511067165),(151,8301994212053134778540),(152,14021056788617948209181),(153,869297544567791780),(156,116558635663509),(158,1067474620675244219),(159,1008911880453030037),(160,119859653853247),(161,131956428742765),(163,11438062295173808652347),(164,16980353229),(165,1058449279075852442),(166,105563922063512),(167,3211310),(168,5192893616968909804146267352637609),(169,210019607330926),(174,158331889221656),(175,158333969637404),(177,105565196378164),(178,1751936541212688388),(181,252559716987521837669936152580),(185,869297544567791779),(186,3431472741863070597124),(187,1085494517078212766),(188,9445872508951267573973),(189,69823067010599097669501064),(193,8892407134146174615712),(195,22972025741072761161400324),(196,114855332398787750544638024),(198,102266125508775),(201,216060678782980),(202,2804202359321729925138),(204,72846082639509208333557920),(208,188182603630526434778720468996),(213,4058770143806306730046),(214,94569275629730),(215,1751946989861617668),(216,1139539913106489500),(218,990910679573143747),(219,10847144907794660253730),(220,596759038323724495300876173486),(223,8523323606392395554974),(224,95668787273893),(225,62129588224062),(226,77682819030223540308320409),(227,8117540287062723698850),(229,1085498367852109997),(230,1042378157691287903763131867158),(231,68010084177110117723439272),(233,215529915138097),(236,1139534415615500477),(239,6936791018366443921556),(240,1139540462862434491),(241,16107913337),(243,828757450534731912),(250,138551887888505),(256,26106257515),(259,1153054010590732464),(261,1013427026294808729),(263,199019188805706),(265,213861655527428),(266,126941823038322555130126340),(267,933484167994867997496744722540),(268,11806407135271785529389),(269,864788446912536744),(279,14631305279),(282,1062978720179380399),(288,1396176911138701359),(289,1157557611157397679),(290,14093816933753324814382),(291,62642404813037395636811181161802039300),(292,170428262187033),(293,8518921544236000787801409797324804),(294,138551351017535),(295,1896051181412065302),(296,188186231035255650212670308356),(297,1490733261054509060),(299,1042465502581863161407658934276),(303,96718677547956825762406441),(304,213860581916676),(305,112162870960277),(306,11216124826914795126824),(307,1071985917353828522),(308,93699573124214340899504166),(315,2449454),(316,117279824591127130738745348),(317,6287735163967331493407242324246532),(318,8892344074404401520797),(319,562985691106189316),(327,227054654545955),(328,562985691106148356),(332,11363577186163292930067),(334,36573252940546272940818452),(335,1153060608600088763),(337,25692219515670119061798916),(338,945901042579061870115651158020),(341,309504657153562302308401053700),(343,9335115474518916300993),(347,1396146674367512598),(349,170428262039574),(351,15436824697),(352,562985691106295812),(356,1116976278525190201),(359,105564391546937),(361,4611978786491584552964),(362,26106257457),(364,1786024),(365,8892371093803075444872),(366,864783497633407033),(368,314458295953856490111676115476367329755289),(371,4543806986005191790540155769921689),(373,37782547839171858839019570),(374,77380144799395826833367193),(376,77378373745322217379700889),(377,1396146674367586326),(378,1785929),(379,15385147552511191040037),(380,74961259993876903796998308),(383,948299853193923863182257569851),(385,118785005512385300500152348),(386,8892393622248183431344),(387,37782326334113491792052244),(388,8265100722256582443180),(389,7527113854721228750996),(393,1071985916682657967),(396,1785969),(398,693273021504043199033845661704),(399,72846082657525256110481568),(400,1697976918768885813),(403,1071983718196175017),(404,105564391546944),(410,14315177831297999798312),(412,1067459227311104173),(414,1135043461243666541),(416,112162871140533),(419,206716306653209),(421,8523328119890110873736),(422,9445872503451561664681),(423,139103993340097),(428,1966298),(430,14631370873),(432,170428664864793),(434,11806425149669892284448),(438,210014304690223),(439,1720545485716340783),(442,12886466746),(450,11806713380046312505376),(452,109963243364409),(454,441397847821606937),(456,11437819078797657833510),(458,12886425663),(460,8707921675710759395486),(466,103371939267652659477889046),(469,1468229560260165703),(473,131951596871737),(476,1117009269243183173),(478,11953868503918762827842),(483,8302025742198999892116),(484,116561924366530),(485,1693459023209111640),(488,15436677241),(489,1396239042673590424),(493,1693485411488178264),(494,13624737991),(496,1139539913442238657),(512,8892159405376853581960),(518,932356736383549611),(524,136352864600167),(527,563016479579676728),(529,1085496718316380336),(532,9335119981415266427049),(542,9445746396616023613593),(543,869297544567824553),(557,15906611389),(558,1387139475112747028),(559,8302007727800557576352),(563,229255355588658),(572,762597965935537946531792830500),(585,4612231004565740724277),(598,8486457146986680074329),(600,1117015866313211993),(611,4612068861783069597721),(619,1896063827138101270),(638,1013428677709832349),(644,1139541563380555949),(648,6863004042621630111892),(663,127006881923183),(668,242662847204281874212022796308),(673,112163139592373),(685,8117526769666905809044),(705,927847638929727662),(714,8892393616748611903657),(716,8892344059559786389657),(718,1711436585461522509),(719,37783396483978140188082221),(725,1153060607929000124),(726,1040442578087477443),(729,138554573168874),(730,8301940162808614428822),(735,131407411994782),(738,98966248038457),(746,132507192058014),(750,112161730027669),(753,762600988545306953025147281458),(756,9335138000213634621628),(760,1013423178809458849),(761,8892398120349514530976),(762,869298094726267039),(773,237501088940082),(779,1139534415078301844),(780,9335137999114458497217),(781,1139534415078531225),(790,136352328220729),(798,14020534407901389758572),(800,109964048670784),(814,1396151622572638230),(815,1067474619869798548),(821,229256563884124),(822,3449209),(823,3481957),(825,3547457),(826,3383611),(828,3252489),(832,562996687028002841),(834,233103042428978),(835,16107503737),(838,227055728476210),(839,231453774987314),(840,72844901930781155104465056),(841,3615958200298955489302),(843,3252501),(847,3449113),(848,4612231013361833705528),(849,72846562344921619435626665),(851,3219739),(856,959370086870974617),(857,864793395117137981),(858,3252519),(862,69521204558143005752893593),(867,3416373),(868,3449141),(870,210014305083454),(871,3547445),(874,3449143),(878,3416379),(887,229254751731762),(889,3187015),(895,1071986469458370723),(896,11437846119086717026326),(900,3449175),(902,633900262407274882161853071512),(904,9445818464107142848717),(905,229254751756307),(907,3416421),(908,3449189),(909,1400688210837250107),(912,3416427),(914,8892344063958369771673),(915,15436873849),(921,206716306890808),(922,15237992473171646365766),(923,136352864862297),(924,1080947481573720153),(925,126455917781049),(929,8523368656685273522371),(932,1153054011731583152),(933,109963646017594),(935,11476992165),(936,126456723087417),(939,3383679),(940,130857655943341),(946,1085496718316322982),(949,1058449279075770522),(952,14905428604010761609250),(958,11363640236558076231700),(959,864794495098929322),(961,129758144356522),(963,1139543212715417813),(965,2398346977998698528809),(967,1724947384007925813),(969,27716862017),(972,3615931167705336840230),(975,16644964552),(976,1324112719359836199),(979,16644374641),(985,66527030845493),(989,1153054011731828909),(991,136354475475033),(993,14630977559),(995,136352327213109),(1002,8892402629444485013660),(1006,92369178271801),(1010,1053937981793280162),(1014,132507192090782),(1016,210014304739375),(1018,1387144423384981540),(1020,1387177409069359140),(1022,170428262187046),(1028,563009331411722262),(1030,170428664791065),(1049,66527634825269),(1090,9335115474518916210869),(1093,77379554481075717200683161),(1122,138554169589859),(1126,136354475966553),(1127,16644964582),(1128,136355549855864),(1131,1693489814367273016),(1132,16107962489),(1133,1080969471806275641),(1134,544757999817130445397331189810),(1135,8892159402078050238600),(1136,25636511791),(1139,1711436585125814325),(1140,1711436585461358645),(1141,25636487227),(1142,869299194237984922),(1143,139104127639708),(1144,3383607),(1145,3088695),(1146,72846082535912671599263897),(1147,130305551278274),(1150,15436415097),(1151,1071985916615409820),(1156,1396149973103820825),(1159,140754468577483),(1161,1630371791967707210),(1162,1085496718316355754),(1163,959372835851509917),(1164,1630365194897940522),(1165,131955623403609),(1167,495430047629721638),(1169,3416405),(1171,139101912703165),(1172,139104395993269),(1173,8892199939422498898056),(1175,66526359494661),(1178,8892393620047616409758),(1179,3416445),(1180,3121529),(1181,1711436584052072507),(1183,792368670200011612784704061464),(1187,990910679573176521),(1189,3514649),(1190,954868682239713344),(1192,1080992567657922681),(1194,139104396091548),(1195,1724938037488025636),(1197,1139540462862295221),(1200,869297544769216676),(1201,8892371088304913244318),(1204,3383639),(1206,1085482422651699358),(1211,186925097590789),(1212,4464508427689594912790),(1216,614091105568206139407254225089),(1221,1067481769648562348),(1222,1153060607593291933),(1224,121510263562434),(1226,1117025214779031651),(1227,132507057873052),(1228,14228742341),(1231,1058458075168858268),(1233,14020579443897663463516),(1235,96718677547956825762471984),(1236,1693419986250801177),(1239,103366643802266),(1241,1396149973103722521),(1243,1697923584133341206),(1251,1531274456747122756),(1252,1085497266528452719),(1253,139103322218668),(1254,1139513522209980564),(1258,1693419986049572889),(1262,139103053717676),(1264,72846562344929316084162736),(1269,210014103412795),(1271,199567937781810),(1276,3449173),(1278,128656686538949),(1280,15705358435),(1281,7084401006900703273116),(1288,8633941019887496151101),(1296,131957302050973),(1297,172627352576026),(1299,126458065264724),(1300,1085498367852257482),(1301,8892402623947866644656),(1304,123156108107928),(1306,1058450378654703779),(1316,130857387212871),(1320,231453774987317),(1323,8744810636617775857818),(1325,9445818456959310471328),(1326,96718677547956825963823152),(1330,14631108729),(1332,116561655308372),(1333,98967321780276),(1338,65289410679062857581273236),(1339,16107864148),(1342,209465085984824),(1343,25636487215),(1345,123157383282747),(1348,139104395993275),(1351,9445818456959310536905),(1355,29622077177831479294066738),(1360,210014305083451),(1362,1153060609002799291),(1364,116559507824724),(1365,138555109474428),(1368,231453775011890),(1371,208915598319661),(1374,136355146301539),(1375,16644964520),(1376,13423149177),(1377,231452701007907),(1385,128654940856372),(1389,1261091464453488645),(1391,9445818463005819019437),(1399,104466155413658),(1400,1693419986049474585),(1401,15033761913),(1403,13624737989),(1404,138549740404857),(1406,1053954476615459010),(1417,1711436584052023325),(1419,227056332455986),(1420,1139534415280119956),(1430,138554371817629),(1432,209463542431794),(1434,1139543212849717450),(1443,9445818464107209695401),(1444,8486475165788941131912),(1447,990910679572979865),(1449,7969822190145497145480),(1450,1080966173539803194),(1451,37783396461460141648576565),(1452,71939609532131683140452521),(1455,4464494904794943995929),(1456,869299194237984938),(1459,139101912670395),(1460,544989436686303282),(1463,1711436585125814331),(1465,837768498012176421),(1467,3615931167705135464473),(1468,4612172461069388365874),(1469,12483723315),(1474,8523224523902394065032),(1475,563010433809129531),(1480,109963243364404),(1481,126455917781044),(1483,1711436585461358651),(1484,136355549446196),(1485,8892402629996791210153),(1488,633893310309008299154864275605),(1491,123709890928812),(1495,131954281152575),(1500,1085494517682479270),(1501,112163139592379),(1504,846777897163497635),(1505,105563317805113),(1511,8892402629995650212009),(1512,8892393622246639657129),(1513,1013427025690697876),(1518,96718677547956825762471968),(1521,923348437818695816),(1522,1135019818724311220),(1523,105565935427742),(1526,138554572243065),(1529,138555110064252),(1533,959372836119945369),(1536,131955623329875),(1537,136354475868249),(1542,138554573144173),(1546,1711499815500619836),(1548,846776247090618516),(1549,131953878573114),(1550,70729244834918368939991101),(1551,11584848046354197815322),(1553,918840439003709588),(1554,116561655308377),(1555,918837140468826260),(1556,544989436686327864),(1557,13893099706),(1558,918840439003750548),(1562,138552693194835),(1565,11438116331772267429950),(1567,8707723493685574607012),(1573,72846082657525255842046111),(1576,131407344656581),(1579,138553901154425),(1584,74960485181075215703277716),(1586,136353670168665),(1591,1035933479894564927),(1592,1013430876733087897),(1595,113811936993429),(1599,977384485380456601),(1603,126456722931775),(1608,136352327729215),(1615,9150449850652828827709),(1620,74961665948361060144152757),(1627,563010433809350718),(1629,1860115304401338430),(1631,8744815148463807750298),(1634,954862085169905721),(1639,1085491218744877209),(1641,208915598417965),(1643,1139540462862434485),(1649,1153060607593382069),(1650,8892389092256921264297),(1655,77379554359467530467483801),(1657,72846082535912671397879968),(1659,208915598368813),(1661,72846082585455016682102953),(1664,11585253371970129977397),(1665,954852741670437013),(1672,990909029500231833),(1677,1058448727910678691),(1678,8301940156211544694937),(1686,846776247090651289),(1687,14020390286112150356027),(1691,14020579461490252660861),(1695,58337681405931763935813792),(1696,14020606465495427686492),(1700,112162871017627),(1702,131954281226304),(1706,1080980466922553433),(1709,99517682000020),(1712,1135039063399309484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472829 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ec04581250211 0x1b7414b8301183e 0xa0c37586e90d92 0x15a406d408b862e) (w 0xb5c04583810c26 0x50409589eb062e 0x2445582fd06fa 0x22e18c82fd0642)) (q (w 0x22aa06dc27511e9 0x4264288009058a 0x48e25d82e71a21 0xdc4114125806e) (w 0x22ac16582d110ee 0x22ac2b388870012 0x22ac53281090012 0x37413c41098012))) (q (q (w 0x150c5fd412b86da 0x5060b884b70332 0xea108c16f132d 0xb8c1ce42338b42) (w 0xdc42c1427984ea 0xb5e2f281e2858b 0x14b420d825307f9 0x442129c57b0afa)) (q (w 0x4340068403081a 0x20ea086c20303fe 0x159c2b48887006a 0xc6445480091156) (w 0x193c52d82ae8223 0x221c2ca8a64855f 0xb9e00488ab05ea 0x22ac0b485d5057d)))) (q (q (q (w 0x147417ac1110012 0x1d4c3368613093e 0x193c00488ab0c42 0x44417385eb0b22) (w 0x17ac30c43178212 0x137417a81828633 0xb9c18c88ad062e 0x2192088c3590222)) (q (w 0x2dba045c08b1512 0x6d40e3418380be 0x1e240338094836b 0x42608480091156) (w 0x82c428824f001d 0x184c1a384971046 0x22ac43b82cb0f12 0x1cd20e3c0090222))) (q (q (w 0x18c30481b31492 0x208c3e184ab101a 0x18ec42885bd0416 0x19b43ab88f1001e) (w 0x1e2411781c70e7a 0x44443b80091156 0x225408f88ad05b2 0xafc00488ab03c6)) (q (w 0x22ac1ae80091156 0x11cc17b411f8012 0x1cfc36380770fea 0xb2c08f86130926) (w 0xcac14080091156 0x47c251811110ee 0x21da03bc0091156 0x1dc45681110116))))) (q (q (q (q (w 0x128c45540779152 0x74a045c11f0012 0xdfc31282190606 0x8fc4d941c78c46) (w 0x107c084824703c7 0x19c31d81c7065a 0x1cfc49b846b0f12 0x19cc39e88f10eae)) (q (w 0x47c04586130e8e 0xd9c00488ab0596 0x22b2045c11110ee 0x1dc428808b1252) (w 0x2445582d71152 0xb8c0d640779146 0x22e19b82ad0552 0x42631a831511b9))) (q (q (w 0x302065c0cb10dd 0x9dc0f940c1886a 0x47e0c587e48223 0x1caa0c5c00917e5) (w 0x2455540c98192 0x162c0868588838f 0x86622983f2821b 0x1062117c009157d)) (q (w 0xb2444042478012 0x9ea127c0091786 0x209a13bc5250a4e 0xbbc022427b8aa6) (w 0x2446742bf83ca 0xb5e00488bc8593 0x20b216cc0090c1d 0x2442d42e78012)))) (q (q (q (w 0xbde004889e85eb 0x132a181c00911ad 0x2446643178012 0xc8600484cc8633) (w 0x232a1acc0091121 0x2432a435d8012 0xdde004865086db 0x230a1bdc009118d)) (q (w 0x2432c43878012 0xe4e00488808717 0x22d21cbc0090f35 0x24422439f8012) (w 0xe9e00486528747 0x265217dc00905f5 0x243df43af8012 0xf7e00484b08787))) (q (q (w 0x300a1f2c0091731 0x2417c43eb8012 0xfbe0048c6485f3 0x1f1a1fec00911a1) (w 0x244c044038012 0x10360048ca8880f 0x3242209c009193d 0x2419e44158012)) (q (w 0x106600487a6867b 0x1cda1dcc0090771 0x243cf44218012 0x10ae004870c884f) (w 0x23a216c0091579 0x24012408f8012 0x38600480e0804b 0x2a218c00918c1)))))) (q (q (q (q (q (w 0x24316400b8012 0x26004807c8873 0x2cc6118c2d0359 0x136c03b407d80b6) (w 0x10ee26980768167 0xbda220c977072d 0x25341c94445998a 0x3ce07982d68893)) (q (w 0xe5a226c8db06f5 0x12cc22f4455925e 0x2de25d80b688bf 0x682185c0590615) (w 0x8c15140218042 0x6860e783f08047 0x282037c5f500dd 0x12cc06f401f803e))) (q (q (w 0x37e32181788143 0x27a052c4af0149 0x193c04e409f88ca 0x1ee1c7807a813b) (w 0x54203cc4bb00f1 0x181c13b415185c6 0x73e204807682f3 0x1da13bc41100ed)) (q (w 0x139c03b42a3881e 0xfc62748076871f 0x1da204c4eb00ed 0x101403b440f89da) (w 0x10462788076880b 0x1da08cc11900ed 0x43c03b41138226 0x11962678076821f)))) (q (q (q (w 0x1da239c4f700ed 0x13bc03b447d89e6 0x102e2058076890f 0x1da08dc11b00ed) (w 0x135403b4117822e 0x1de26880768917 0x432092c20b0249 0x129404f410d8dfe)) (q (w 0x124e30385e2813f 0x145a06fc4b701bd 0x1752252c16d081e 0x68c2ff80b101fa) (w 0x1d0c13882e10456 0x1c941ec804108b2 0x16c0b685168347 0xfe41e281a3174e))) (q (q (w 0x116440e81a38082 0x127c22480550956 0xb1c1d142e18726 0x164c1bd42c78596) (w 0x12ec4a344a9870e 0x278409d8a028963 0x2bdc628848b19ae 0x31dc2454425884a)) (q (w 0x15ac1d144b593fa 0x12f62b583588973 0x18c43178149124d 0xc444d7811e897f) (w 0x5260a4805a823f 0x47a261c3fb00ed 0x11cc0a444c58272 0x44611c81108293))))) (q (q (q (q (w 0x40613a82bf0201 0x164432184090c5d 0x8e6254833d073e 0xb9a15fc3b115f9) (w 0x10244ad42c38586 0xec608c830e867b 0x122a254c4510a35 0x5a42ea44c98232)) (q (w 0xfdc2218b488997 0xfc4207805a87ef 0x133622c85fa8887 0x1da267c11b0915) (w 0xb1418744d18812 0x1356089843a89a7 0x136632389cb0a3d 0x1cc227893501ad))) (q (q (w 0x76415740d784ea 0x1da157c35112aa 0xa8c03b44db839e 0x1396151858889c7) (w 0xdac1cd8bbb0195 0xd44178439b86be 0x9bc1168cee85e3 0x43e087848a86a3)) (q (w 0x13621cec2c50739 0x191c1a885b7085e 0x114c69f85ba885f 0x136628c851700f6) (w 0x136422d8d3f1ac1 0x5c42608b530206 0x3441cf44d98082 0x5c421785b289cf)))) (q (q (q (w 0xd3c26c83fc885f 0xaf427384c1085e 0xff600580d10872 0x92060c0c1124d) (w 0xff42134025819e 0x171416182f487fb 0x1fc11581ea8587 0x191417844d98082)) (q (w 0x122a178c27512aa 0x9d447a845b0276 0xaf421c800b07fa 0x12a416244e78586) (w 0x116c273835b0953 0x5c42cc88f506a2 0xbc415e82750c9e 0x10e400582c307fa))) (q (q (w 0x9d426c8389073e 0x2c21c82bd07fa 0x1ec69f42f18586 0x55c22f805b00f2) (w 0x73c02d407996a6 0xd462c481cb00f7 0x33bc31b826f1395 0x1c406b426f8c8e)) (q (w 0x10e41c480718072 0x2c39d82f10586 0x1ec2c440d181a2 0x35e2eb84e480f7) (w 0x4521adc5c3029d 0x73c162800d1776 0x1bfc2c482a304ee 0x114c4934115846a))))))) (q (q (q (q (q (q (w 0x191c13781d91116 0x10e4178839f03b3 0xb0c06884270016 0xa6c093810a84df) (w 0x1e8429a80910576 0x11845bc84830326 0x1b244fc874d0502 0x1a9c31087530daa)) (q (w 0xbdc1c7848a8123 0x53c07386b50122 0x31c04b88e10136 0x13042da875714ea) (w 0x18841cf874d02e2 0x72421c82bd0b36 0xbd41cb82c30016 0x9bc1ae837b084e))) (q (q (w 0x25c245409181a2 0x109c21c839f0b6a 0x137406882c30016 0x1e42da40918122) (w 0x12ec05b804102e2 0x25e13b858880f3 0x193c1f884a917c9 0x1a4c1588544816f)) (q (w 0x8e42bc410b879e 0x42c16b85cd0012 0xd64140868f0e46 0x438f82f10b2a) (w 0xbd405b8bbb0196 0x5c42cc82af06ba 0xaf400582c301b6 0x16f406884390122)))) (q (q (q (w 0x127c04783fb075e 0x340aa85190876 0x2eec615864f04aa 0x5c42cc82af016e) (w 0xaf400582c301b6 0x2e6c06884390122 0x10e4048800b05e2 0x8e41d788fe8013)) (q (w 0x2a5c4fc87530c52 0x128423083b9138e 0x103c1c7821f088a 0xd7400484dd0886) (w 0x36c1ac8315055e 0x10e415e81710b2a 0xa0417882c30016 0x26068809105ea))) (q (q (w 0xe7a005c6a30b11 0x46a004c0d10012 0x23e08980970faa 0x8d416283b10019) (w 0x1632048c33701ae 0x2f0403440d1839e 0x122c4878d488217 0x18bc319822d00ee)) (q (w 0x5561e085ac824f 0x277424681450c69 0x662137c5b700b6 0x338a0ccc171096e) (w 0xe2c20680890866 0x226208861b1a22 0xa6e16382cf0725 0xe7a157c6410725))))) (q (q (q (q (w 0x186c09282af0596 0x21e2157c24f0536 0x1902158c39f0596 0xf142ad42c38596) (w 0xbc6190848c8597 0x18cc1c4c9550715 0x15c0d68c7e875f 0x2d3c24888f7002e)) (q (w 0x24a41cf40178176 0xe7c27d84c280af 0xd9c02b837b0386 0xe7a02bc3870726) (w 0x34a029c05700a6 0x14e02980570716 0x12440d6caf700ed 0x1a1fdc4fb079f))) (q (q (w 0xfec05e81b109b6 0xfee02b805309f6 0xab415481a505f5 0x2821fec1b1017a) (w 0xff41a9c35306aa 0x13ec1fd84b3036a 0x14c30d805700a6 0x15e1c5863280a7)) (q (w 0xb2a1aac929084d 0x159c44442cb8176 0xbc42d8801687f7 0x18cc1c58955017a) (w 0xd9c36640178c6a 0x51e0a3886c85e3 0x1da00bc355002d 0x104400b43fd8816)))) (q (q (q (w 0xab40d48430802f 0xb22206c2ad034e 0x1bc3bf8073037e 0x2f405081a703f6) (w 0x2a2400b84b3036a 0x12d4244406f89f6 0x12cc03781fb80ee 0x256a037c01709f6)) (q (w 0x23c405e83d3075e 0xf2c03784110e7a 0x1be03783c300a6 0xe2631983890c69) (w 0xebe27d84b30919 0x153c16c405780ae 0xab415482fb03aa 0x17a4246849107d2))) (q (q (w 0x15e00b806f00ae 0x1bc02b840d13b9 0x15c688801680af 0xebc1c540578822) (w 0x18d42d280d3002e 0x104402b81b1017a 0x5c1a98354802f 0x1be0fd848c80af)) (q (w 0x184c39e88f107a5 0x14c15780570786 0x21b2029c0170686 0x136c037405786c6) (w 0x109403b40d38a06 0x22406984910b5e 0x140c02980bb0686 0x136a029c017000e)))))) (q (q (q (q (q (w 0x5c00380530a06 0x109c3218126802f 0x2fc245405389f6 0x2fe27d8b190113) (w 0x2fa062c0c50795 0x14e02984b3002e 0x14a05fcaf70b19 0x1da069c42701be)) (q (w 0x8843bf807313fa 0x12245b3826f0c6a 0x14c25b84fb0962 0x12dc27d806f01a6) (w 0x7140f040df80a6 0x8ba0e2c29f0962 0x2c450182c901d6 0x16c1e081b10452))) (q (q (w 0x185c25884890172 0x71425b84fb002e 0x14c25b84fb01be 0x25543c340df81a6) (w 0x190c22c851f02da 0x14c25b80d301be 0x2bdc21d405389f6 0x34e0a2813b0922)) (q (w 0x216441587391351 0x44c24540df8ac2 0x4ee0dd854e81d7 0x4ec2a98c871975) (w 0x10dc1ee84050162 0x2b0403f85f90bde 0xfac21c86130e7a 0x22424480f701ea)))) (q (q (q (w 0x25545528017035a 0xe245b38345084e 0xe7c1e7805301d6 0x4643f6407f80a6) (w 0x73c21d8089811e 0x169431a8b67011f 0x1fe208842700fe 0x214c43382830211)) (q (w 0x121405c89550822 0x14c21c841100de 0xc8421383cf002e 0x14c03f841100de) (w 0xa72037c053073e 0x2dcc06588490872 0x3d407b81eb1506 0x1244244809b0642))) (q (q (w 0x280c10f8229017e 0x18d418a80d306ae 0x14c1f580170b4a 0x1bc208807f084e) (w 0x2d9c1e2830880df 0x122c0898389068a 0x14c0378411002e 0x122c1b18d0080df)) (q (w 0x1fe429887910ce 0x1fa058c27702a9 0x1cfc03786dd0822 0x14c21c80550c26) (w 0x14c1cf4017802e 0x4e452b4017802e 0x9c07340539a06 0x1fe06485ca80df))))) (q (q (q (q (w 0x44c3b540b98482 0x9dc5b3805b099e 0x2fe20484d1039e 0x3203dc8ef00f5) (w 0x17642eb80c98992 0x34c28480be81a7 0xefc10c40bf8812 0x8ac05785dd07ae)) (q (w 0x1041538b85023e 0x16b2075c2e91832 0x16c076811b0866 0x2734206811f034a) (w 0xd0c00b80eb00a6 0xcf4213822f1442 0x105436640538592 0x118452840eb86f6))) (q (q (w 0x3d43ae80ea81eb 0xe1c17b842d05ea 0x14e029801712a2 0x21b400b8c291139) (w 0x14c4608523089a 0x38434740eb8ac2 0x32c23089eb0eba 0xe4c17b8029085a)) (q (w 0x14e029801701d6 0xb22075c44d0e65 0x335a05fc053017e 0x166477807b00b2) (w 0x1cf414488f106dd 0x21b402b8613048a 0x29dc2b084a3089a 0x14c29f8573002e)))) (q (q (q (w 0x29dc2b080ea80af 0x5c02b875d0cda 0x15e6a682c9017e 0x1c04012c5250049) (w 0x32c478828f0d1a 0x64c1c640eb81c2 0xfc0ae83bb013e 0x179c1c1812d00a2)) (q (w 0xf8c07586e70aca 0xbdc2308397084e 0x32c1ad8363002e 0x37435680e70cf2) (w 0x1461bd85c30726 0x27e1278d1d058d 0x14420182f500b2 0x16f41c984270812))) (q (q (w 0x149c012405180a6 0x1b54070868f0e02 0x15c05f8050804b 0xd94096815c80a3) (w 0x15940b5405984ba 0x33c0c986af00b2 0x20340c285210a4a 0x38448f868f0e02)) (q (w 0x1d7436a8363072e 0x32c4f587610ce6 0x5c17b84610726 0x15c1bd80bf00a2) (w 0x7ac0d4818c80b3 0x12203ac07503d2 0x16344cc83f50f06 0x23bc16b80750b16)))))))) (q (q (q (q (q (q (q (w 0x27c26080410a42 0x2412782c70d1e 0xaf41c9801701c2 0x1444f5875d00b2) (w 0xe4c17b80cb08c2 0x109c00b80bf00ae 0x20c1c0404980a6 0xa640c940518706)) (q (w 0x21f4419884a80a7 0x1024093405790ea 0x226a024c0490c86 0x2e40a940598a46) (w 0x2439e875711e2 0xdbc122408396f6 0x2e620a863a813f 0x236205fc049073d))) (q (q (w 0x11543bb40cf8092 0x33e06780be81d7 0x23c40db80cd00c5 0x14439e828b02ba) (w 0x15a4158830316d2 0x14fc291889710f2 0x4b2028c6c10d5a 0x1342b482650562)) (q (w 0x21e406785e500a2 0x1363608049002e 0x19b4028c2b10c25 0x12402a804d0dd6) (w 0x80431c80610d6e 0x154028404d8b8e 0x1443c9873c80a3 0x1c9c026804910f2)))) (q (q (q (w 0x1241cf80491162 0x24c09f8158809b 0xdd4156800d015e 0xd440fe821d03f2) (w 0x335c239846500f6 0x25c2c581cf000e 0x1242e680d7166a 0x1e067804d0b4a)) (q (w 0x1463ab88f1013d 0x1e02480070e4d 0x1bfc1a88473099d 0x33c2d285cd012e) (w 0x179429f8083009a 0x184c067804d0ae6 0x12439380070872 0x2fc02480170632))) (q (q (w 0x5e2b0844c800f 0x15ea024c01f0ef9 0x3b403b404d93de 0xf8425f85ab045a) (w 0x1ee003864709f6 0x20e1e681b30a5d 0x1c44284290d0d 0x5c408240938812)) (q (w 0x14e404d80a71056 0x2fe2b485231086 0xa0405f834f1181 0x1c44e8c0110b2) (w 0x109c049800900f6 0xd3c00340938ac2 0x33e230884e817f 0xb22076c4c3041d))))) (q (q (q (q (w 0x30431740938126 0x127c00386470b56 0x24c2b08d5509f6 0x7641a7842e8127) (w 0x138c06440c1800e 0x24e04988d88193 0xfe207ac037045d 0x191c1a640f78966)) (q (w 0x6440804105800e 0x1e6433781b30a7a 0xb141d041098d0a 0x25540a4898c823f) (w 0x25b2093c4bf0b62 0x442096c601064e 0xdac22e8297041a 0x182c5bb804d0d9e))) (q (q (w 0xa0417b80a708c2 0xa403d804d85ce 0x2fc11c8387085a 0x24c082800905ea) (w 0x109c26080c080f7 0x24c1cf407b80f6 0x49a03dc2c900f6 0x1ec003c0070c8a)) (q (w 0x29c29c407b845e 0x1c03d4093895e 0xa141438022800f 0x2be203dc093014a) (w 0x2bbc22140bf800e 0x41608c84c90183 0x213c093ccd30549 0x24dc42e884b10ae)))) (q (q (q (w 0x2b6c39e87570e7e 0x10e430987451296 0x8a09fc00707de 0x142bf414589c2) (w 0x9442b3820d000b 0xa24146828b0e42 0x184c5b489790e7e 0x107c052837d0d42)) (q (w 0x33c09f805f019a 0x2b4c42b884f1032 0x241f7885d0eee 0xa0404940a5800e) (w 0x1c462882f186a 0x1204249807a8127 0x248c053845d035e 0x1ee309873f0d8e))) (q (q (w 0xcc03d88331051 0x1cfc49b804b09be 0x3ac30983310666 0x24c02f80090d42) (w 0x15a03dc00907de 0x2d5c431827f0186 0x22842cb85691072 0x1ec3c2889b1042)) (q (w 0x1c00483ef014a 0x454108842a80f7 0x17340e584430c9e 0x1d940d980628127) (w 0x2124049884b02c6 0xf3439e88f10492 0x33c06689790c26 0x1ec00483ef1032)))))) (q (q (q (q (q (w 0xd444940938a7e 0x1c2b48567108e 0x9344db83ca814b 0xfbc41780cd014a) (w 0x110c13e40a5800e 0x116438887bb00b6 0x1eca067c64f0b9a 0x19455b841f02f2)) (q (w 0x1cfc39e893711e2 0x29409fc0eb0c26 0x1ec2e6800907de 0x2aa203dc0930a7e) (w 0x1cfc00088630186 0x9fc3098875014b 0x1ec3c288211142 0x1c00483ef0126))) (q (q (w 0x13431c8b7680f7 0xb9c11c8387085a 0x13614082f708c2 0x24e2b580cf06b1) (w 0x32a08fc33b023d 0x11440b7811f098e 0xd430089970772 0x24c1d18275168e)) (q (w 0xe4c327804d0b9a 0xbd417b82e70d02 0x1c004807b06ba 0x1ee00381f4809b) (w 0x133a049c567103d 0x61a0a4c07704ee 0x1bbc00c845d08c6 0xa0449b86c70e26)))) (q (q (q (w 0xb4093884a82b3 0x159c025884d09ba 0x1cfc39e89370eae 0x1c42e88570eee) (w 0x5b6004861282bb 0x576251804d02ba 0x1eca0bcc007038d 0x616003815d118a)) (q (w 0x12c26e802d0651 0x1a8439f832b126e 0x15a0c3c05f0c26 0xf6401c86a10656) (w 0x17c02681870e4a 0x15c17780da830f 0x17c35083150656 0x57402681871582))) (q (q (w 0x15e2518009030a 0x18ec1228b7b0481 0x12940b1899706a2 0x17942608459019e) (w 0x2e442e685730a7e 0x1cf447887570012 0x128c02b804d02da 0x266451483c882bb)) (q (w 0x10439283f907ae 0x130422c817902db 0x7d402b85cd009a 0x2409f4057800e) (w 0x15e251805702ba 0x30c09fc00f10e9 0x2aa400388a10f0a 0x1cfc336800110c6))))) (q (q (q (q (w 0x228442780090c26 0x472061c00700ae 0xb6c01c8449092a 0x1642b488390082) (w 0x309424f88a10f0a 0x5b45544039800e 0x309422c80390b9a 0x127c02b884f009a)) (q (w 0x333c1c940398186 0x11841ae8397023a 0x4240654057800e 0xbb405b839b1776) (w 0x5c413a82ef0b32 0xa0408e83930c9e 0x15c1dc84bd0746 0xbd41ae8397009a))) (q (q (w 0x10b411c82f708c2 0x15e00480070072 0x333c20a82d30725 0x166003835d072e) (w 0x116426085cd02d9 0x2dc02c83a2816f 0x15c01c82f5009a 0x6cc1e6876480b3)) (q (w 0x1b4c37b82b307ce 0x111c065803d0002 0xe6c30082c500ba 0x16641768711013a) (w 0x193c0b8827505de 0xbd414085cd06ba 0x11c00f403d800e 0x27e45618525033e)))) (q (q (q (w 0x3bc10a811d0556 0xe8c01e84150726 0xee40048281097a 0x13402b805906b2) (w 0x118417a835d072e 0x7e003803905ee 0xe8c0ce84790a79 0x1374314831505da)) (q (w 0x1d34362864f005a 0x47434683930e2a 0xd741cb8239085a 0xb4a01ec0070502) (w 0xe8c6678449082a 0x12841ac835d072e 0x17340b6800705ee 0xd6422c8009007a))) (q (q (w 0x118400f849f0942 0xe417b82f5009a 0x1fb40b08216803f 0xd42c889970b7a) (w 0xe6327859504ea 0x315a01ec01f1725 0x56445c404d800e 0xcc419980391402)) (q (w 0x2bc45af887b0e7e 0x1e4405382810522 0x13447e8553104e 0x15e01e801f0012) (w 0x166003801f18ad 0xe1202ecccf0871 0x17fc195815b0ce6 0x10cc43d85170e8e))))))) (q (q (q (q (q (q (w 0xf2401a89910c26 0xfe41fb83d50946 0x154c02087250d7a 0x116400f805911fa) (w 0xf402b805d0982 0x22201ec01f07a2 0x289a02bc113132e 0xc1a01ec01f007a)) (q (w 0x16619984e10152 0x17601e828105e9 0x1514173849b0639 0x172431d823d199e) (w 0x74125814f0726 0x1c7c37d80470076 0x1d74377868d0d3a 0x14841cb8ab108c2))) (q (q (w 0xd7402c83e305ae 0x155c17b82f5000e 0xbbc26c401d85ae 0x7c00e405984ea) (w 0x18a200ec05d007a 0x1a343a9853d08e2 0x1b2c36286c90cde 0x168c198819f052a)) (q (w 0xbd41ae805d003a 0xf416b852105ee 0x11fa00ec007003e 0x1c644fc853d028a) (w 0x91c004801c8113 0x7601e801f05ae 0xfbc04ec0590b29 0xb5c2ab83a3003a)))) (q (q (q (w 0xbaa053c03d003e 0x1a32054c47708de 0xa5c18386c508da 0xd741c984130152) (w 0x174053800705ea 0xf416b852105ee 0xb5c123801f003a 0x76004803d003e)) (q (w 0x7e00e828110a5 0xf629280470091 0x74024c007116d 0x29e2e6811480bb) (w 0xf630285270079 0x7c02e8ab716d2 0x1cfc49189370d8e 0xc6400e88530c26))) (q (q (w 0x294309401f803a 0x4fc00388a1109e 0x213c3c286130cda 0xc64003801f1142) (w 0xf200fc009003a 0x164038403d8c0e 0x7400f839e80b3 0x2fb200fc3e5003b)) (q (w 0xf43d9405d800e 0x24dc491805d156e 0x74309873f0d8e 0x1c6003818a807b) (w 0x246a00fc03d003d 0x29dc004801f003a 0x167401d401f803a 0x14c414c403d956e))))) (q (q (q (q (w 0x118414086ef0426 0x19455b859d0066 0xd741cb89370d8e 0x23840a740a5800e) (w 0xd741cb8065007a 0x14c4029403d800e 0xa04470868f029e 0x1d4c364839708c2)) (q (w 0xdec052875b007a 0x7400f82f705ea 0x9b4006401d8012 0x10c2ea82db1456) (w 0x7e259802d1896 0x47a016c36b013d 0xd201ec45102de 0xd1a029c08d0996))) (q (q (w 0x19631087530cda 0x21342c8859510a5 0x214a046c8590ace 0x213400e84dd00a6) (w 0x2064046806510b2 0x21742b3884d00b2 0x16a032c00710b2 0x9c4006808d821e)) (q (w 0xe3c22c830517a2 0x17342c481cf01ae 0x742c8805f10a6 0xafa04fc00710ba) (w 0x122c09d81130faa 0x16f420b84cf00ee 0x34bc31d81751092 0x20449b875719a6)))) (q (q (q (w 0x1ddc42e873f0e7a 0x68a052c0071096 0x19aa054c4b308b2 0x20641a3873f014a) (w 0x116425987430152 0x1c42e846b071e 0x159c426809f10a6 0x7442c806502c6)) (q (w 0x3da032c56114d6 0x2b7c5d3409f88b2 0x296327801f08b2 0x164402f85cd1735) (w 0x1e61778078816f 0x6e2007c00f10e5 0x7b43a48b591776 0x9d4489857f0b7a))) (q (q (w 0x72061c5230c9e 0x109c06f807980f2 0xe3c00f8ac081bf 0x34c08a40ef803a) (w 0x2bcc077822e81a7 0x1644069805e81df 0x1644053805e81ef 0x232402981f4814f)) (q (w 0x426003801d071e 0x22340b789970055 0xd7c06183a10762 0xbb420d881f1212) (w 0x188c0c48315010a 0x1c844788ab70c42 0x9d439f873d126e 0x30e14087810c9e)))))) (q (q (q (q (q (w 0x30c309843d0841 0x14c327846b0ace 0x42400e80b7071e 0x30e13b858e816f) (w 0x14f42bf81970221 0xce42dd410f8a46 0xd7c08788c101a6 0x109c03c882b1212)) (q (w 0x21420b841b083a 0x3dc31086230502 0x44788ab710da 0x1cf438b89370e42) (w 0xe3c23580df0e7e 0x2dc3cb8109003a 0x3bc02480b7800e 0x29c43340d380ca))) (q (q (w 0x28d405884ce814f 0x24241af810f1162 0x219c00e8059104a 0x106c20e83fb0502) (w 0x3ac00e846b010a 0x1cf447887210e2e 0xc5431084dd156e 0x24dc00080a70c46)) (q (w 0x2dc02a86130e7e 0x19405b80d31166 0x1bfc26740a781de 0x86a05bc5cd012e) (w 0x116426685ff0486 0x2b04069c5cd0b16 0x202206fc59100be 0xcac35080ef892e)))) (q (q (q (w 0x5e406f8569106a 0x8bc0538af300ca 0x1c1268c3a81bf 0x12ac309873d11e2) (w 0x7d400380a9105e 0x1c05380df003a 0x53424540f78092 0x1164084c38f0a2e)) (q (w 0x2372054c0a90966 0x2dec1c7807715ee 0x7403286b30152 0x2a6054801c821f) (w 0x3ac3368567001d 0x129c439400f8c26 0x3e02f800f01de 0xf7400689630625))) (q (q (w 0x2dc4cb84d50546 0x13242ea80a9001e 0x74032838f021e 0x17c4738878801f) (w 0x154309873f126e 0x43423e848a8153 0x32fa05bc5cd06a2 0x11f426a8113062a)) (q (w 0x2dc2c889970d42 0x1cfc00088670152 0x3dc00780550c26 0x37c0538065003a) (w 0x1b5424b8106801f 0x303460a86a10ea6 0x194053887f0656 0xa42054c0071192))))) (q (q (q (q (w 0x2c409083c70136 0x1e5c46480650152 0x741c780a710fe 0x35c1cc4065800e) (w 0x109a054c4c9014f 0x158400788b300ca 0x89c0188600801f 0x116400f80a5174e)) (q (w 0x3c47e401f8966 0x1c0078c568063 0x106c2de891280cb 0x188c1e880851456) (w 0x24dc3908ab70096 0x274079408580be 0x276007861307a2 0x22e404e80850e7d))) (q (q (w 0x74235879110aa 0xc413a8065001e 0xe404e40858aa6 0x3c042803107a2) (w 0x1fe2018c55300ca 0x24dc47386c70a6e 0xe6007885510f6 0x145c643815b17b9)) (q (w 0xe3c22c849f10f6 0x1ba439f861307a2 0x3c00e88550072 0xb242a9803100ca) (w 0x3c4574031801e 0x169c047400f8062 0x154c0074031890e 0xe62d18232801f)))) (q (q (q (w 0x16ea032c00710e1 0x1c2dc4085800e 0x2760038892811f 0x20ba05bc0071141) (w 0x1c44140df800e 0x3be003835c81d7 0xdda07bc00706d9 0x1c1d34107800e)) (q (w 0x43e0038b2c821b 0x2312088c0071819 0x1c61a4115800e 0x1e003824c823b) (w 0x47e1008a7f01b9 0x265a09fc00f073d 0x9d45a38601007a 0xc4a01ec5cd0c9e))) (q (q (w 0x138c2df800d058a 0x2a3a0a2c38f0992 0x3fa0a6c01d071e 0x12dc0cc8cef04c6) (w 0x6cc06382e70202 0x1b4c15982b51212 0x9d4077800106d6 0x2d6400640c78502)) (q (w 0x23c2288221058a 0x175401587490c02 0x14c06380cb0992 0x741c782f504ea) (w 0x31a029c00f027e 0xb9c09f801d00b2 0xbd400086d30492 0xcd202cc00f01de))))))))) (q (q (q (q (q (q (q (q (w 0xb5411b819d033e 0x1d6c4d3863b0556 0xa0c00083630dd2 0x2f4c13f82e6818f) (w 0xa4404d85cd0396 0x53204dc39701de 0x4fc2aa83590c9e 0x18ea07fc00f05ae)) (q (w 0xaac2a085370f1e 0x3fc1c984150582 0xbd407783970502 0x12f207fc00f05ae) (w 0x40632783a3003e 0x16609f864f00b1 0x164065803d00a5 0x3c00e864f0202))) (q (q (w 0x1264404403d827e 0x85411c842d0d1e 0x32c20a82810136 0x3bc1c985e5018e) (w 0xbd400e803d072e 0xf607f800f027e 0x600086d30491 0x14e23e848700b5)) (q (w 0x15c05982a309a5 0x26e0de88de80b3 0xf2063ca7d0c49 0x3fe164803d8012) (w 0x6da007c009001d 0x4c404a414d82fa 0x56601d835a8263 0x11a448c818102d5)))) (q (q (q (w 0x1c8423382f3056e 0x1d743ad86d50d1e 0x1254071415d8502 0x1b2434780a302be) (w 0x1ab4391803f0d3e 0x57408f80ed0cee 0xe1c014842d019a 0x14fc1be838f028a)) (q (w 0x32c14085630aca 0x109c03c82e70002 0x7409f80ff05ea 0x3bc01e837b0832) (w 0x6004800f072e 0x1ad4160814d0ff1 0x1b243ab87f101ce 0x159447487530e9a))) (q (q (w 0xe5c07780ff0a7e 0xdec000839305ea 0xa4c000c00f007a 0x12bc01788268013) (w 0x3e0008899095a 0x7618c8131112d 0x6d201ec4e11625 0x92201fc0010966)) (q (w 0x209c03cc34711e6 0xe3c638855310d2 0x142051c0010e4e 0x2da42b0873d0a46) (w 0x2264144836b0c26 0x28c2a98869001e 0x1461b18080801f 0x1442d185a102e9))))) (q (q (q (q (w 0x3cc1a380c70d42 0x1e442358125104e 0xdfa040c0010636 0xe43ab867303a6) (w 0x1a8439e874700a2 0x20444c84a30e66 0x31bc18d88fd07a2 0x154c3c8886910f6)) (q (w 0x122a007c04d001e 0x11043c240398272 0x206255881a80a3 0xbc43380791049) (w 0x297443c40a38002 0x34dc2e685fd04b2 0x19cc1ca80f7001e 0x18f42c888670e8e))) (q (q (w 0x154309873f126e 0x1652051c0a3018f 0x7e000801f00d6 0x401a84cb19e5) (w 0x193c0b4842a81c7 0x34219834a81db 0x43c136827300b6 0xae2ea802b1456)) (q (w 0xc54071804301da 0x17c02586a109ba 0x184c39f8937019e 0xbc327801f07de) (w 0x3ce000800f0146 0x1d5c42f812710c5 0x171c0f7825281ff 0x2dbc1918875012a)))) (q (q (q (w 0x1cf4390893701fe 0x184c39f892300a2 0x4ba07fc6a1026a 0x694090818f03fa) (w 0xc12090c0010376 0x1a45d38d5b0cbe 0x12cc3a18121007e 0x422098c00108b2)) (q (w 0x422c84b30416 0x17545e7800c8273 0x2045b782e0827f 0x1d6c33689370c26) (w 0x206079800f0eba 0x51605180f30271 0x12cc27e899701a5 0x88c17c414d8002))) (q (q (w 0x31c4084415d844a 0x422c84b3071e 0x2ec6ad8bd28213 0x12cc28b415f8002) (w 0x58426e8cb682c3 0x17fc2de85d502ce 0x4ba0afc45902be 0x422c84b30e86)) (q (w 0x17fa097c00102ba 0x441e2812f0a8e 0xe540af8043013e 0x5140a6805f08b2) (w 0x4600780a301e6 0x45d382cb00b5 0x8ac11686b0825f 0x23a097c001025e)))))) (q (q (q (q (q (w 0xbec04f83c5002a 0x44087812f0086 0x28c0078145029a 0x232008c00101e6) (w 0x35c2c4813f039e 0x110c18282710b9a 0x3c00ac30504e2 0x3f2046c0a308b2)) (q (w 0xb6c1eb813f015e 0xba40208725170a 0x27e00084590982 0x3cc00883ef01fd) (w 0x1cfc50889371346 0x3f61f786130d42 0x3c046805f013e 0x23600880f30146))) (q (q (w 0x23c41c8823f0489 0x20430981530e7a 0x15cc4cb8d1d07de 0x28c2f2800f0a7e) (w 0x164400880f3072a 0x23a040c001011a 0x10420083f90866 0x422c84c105d2)) (q (w 0x164404080fd011f 0x4407980a3011a 0x23625188628103 0x17542ff82590036) (w 0x3c224851702ce 0x24dc07f862081fb 0x184c350873f1422 0x272465b410f80be)))) (q (q (q (w 0x23426e801b04b2 0x17c087844901fa 0x4422c84c1072a 0x28c079808101a6) (w 0x34c087401b801e 0x6c1f780810146 0x6e079800f0022 0x197207ec4a5132d)) (q (w 0x2dbc3a986d5092e 0x16440878449011a 0x4400d84c101fa 0x28e051845901e6) (w 0x20417d80390551 0x188426e86a1062a 0xfbc309873f126e 0x6c2c880110146))) (q (q (w 0x3d4008c00101e6 0x121c26d401b8002 0x2060088c1a8073 0x1e62b080791055) (w 0x6e00d80110102 0x2362248b6f0119 0x137446c8121007d 0x31439f89371a82)) (q (w 0x2c4008801b024a 0x441178001001e 0x28e092822e807f 0x14642c581670b7d) (w 0x130402082e900ea 0x13740a180790002 0x3c39f89371a82 0x2d542c8801b021a))))) (q (q (q (q (w 0x246c30940758022 0x2045b78d4c80f3 0x6c03c873f126e 0x8ba040c03f0022) (w 0x4403c808100ea 0x30740a3403f807e 0x1d5c4788c1502a6 0x31439f873d126e)) (q (w 0x4400d803f0146 0x3fc50840758002 0x24dc6a08c15011a 0x17c03a80790e7e) (w 0x46008801b007e 0x2a00dc2890059 0x34b4000400b8b9a 0x245413b807c805b))) (q (q (w 0x1144958b85031a 0x2c4cb85a9005a 0xb8c13a84230a86 0x2b040008011001e) (w 0x14440c6400b8022 0x4ec3b28069037a 0x16242c5809707ba 0x1d92016c0010b9a)) (q (w 0x23dc13383ad031a 0x16a405e847d0922 0x42e6802d132e 0xc14287848a805b) (w 0x3413887bb022e 0x4ec3b281bd031a 0x16242c5809707ba 0x17ca01fc5cd01ae)))) (q (q (q (w 0x122c6968137062e 0x265c350840f062a 0x3094063803f0b22 0x2c0078011005a) (w 0x109c0088ac10002 0x1ff43a5400b8022 0x184c39e88f10022 0x5440d9864f07be)) (q (w 0x3c171806b1256 0x2fec0008011008a 0x2c02f8623062a 0x50421040758002) (w 0x1d203ec00100aa 0x1d6008807d14fa 0x1d603a80111581 0x9e40228c2b02f5))) (q (q (w 0xfec32780db01da 0xc5449b804b09ba 0x309430986a10e7e 0x1d4005805f0022) (w 0x2b04000800f05c6 0xe3c63840758022 0x402a842100fb 0x1d2c18d86408103)) (q (w 0x1541058420811b 0x44560808d0d42 0x403a800b00be 0x24dc0468622812f) (w 0x3094309408d80be 0x1d404b808d0e7e 0x44213800b0022 0x1242ca80a48017))))))) (q (q (q (q (q (q (w 0x7a008c00b001e 0x1ac05f40758c9e 0x4005800f0022 0x18ea008c00b00f6) (w 0x454614408d8b8e 0x3c05b8049019e 0x1ec005801100ca 0x42402440118016)) (q (w 0x6a008c00b0022 0x1d5c4788289162e 0x2dc08e87330e7a 0x194007853f0022) (w 0x532007c00b0bca 0x3c03d40118262 0x2e005805d0016 0x9ea007c02f07a1))) (q (q (w 0xb44412401b85a2 0x30ac12a85f080bb 0x42a18cfb19e6 0x6c007800080cb) (w 0x1d44005400f8016 0x112c2ff400f801e 0xbc560401b8ba6 0x26400040978fba)) (q (w 0x2c017805c8133 0x202ec3fb0002 0x81c20340a380da 0x50406d854308ae) (w 0x43278275006e 0x2fe07685d4814b 0xd400f8543086a 0x432780e30b2a)))) (q (q (q (w 0x5a418b831e803f 0x1754032806b086a 0x11407486010c06 0x17432780a5003e) (w 0x3c00582bd04ea 0x25c005401f8002 0x2a00fc001003e 0x23a02ec01f0562)) (q (w 0x468e809f132e 0xb3c12782c3011f 0x2c00f800f00ba 0x401c806c801f) (w 0xe601b8426803f 0x2c1d98001001e 0x3c117405d801e 0xa8c3ac405d80ba))) (q (q (w 0x3c00b406d8bae 0xfea005c00b00ba 0xcdc17280db006e 0x2007c0010016) (w 0x3e0078ac1005e 0x3c11780010072 0x15c0e780b2801f 0x400583410016)) (q (w 0xd042d380d0805f 0xd4201cc2050ed6 0x161c13b85850132 0xc3c1bc80b302ae) (w 0x15c0178311135e 0x2c02b80390016 0xac4350402f8002 0x2e14104877f062a))))) (q (q (q (q (w 0xbc02f87270136 0x3c091800b0632 0x417480410802 0x184c49c804a8073) (w 0xe601c83fa80bb 0xfe4221899900ed 0x10426084590802 0x401c820b05d2)) (q (w 0x3240e780e4812f 0x15c22180998876 0x223204fc00119ca 0x2ce2b38757023e) (w 0x12c53484df0066 0xcb4491893700a2 0x1a8439f873d065e 0x19041618c250c26))) (q (q (w 0x27c02f820b001e 0xe404b80010016 0x1ec047804c8073 0xc2a01cc0390092) (w 0x16c61381a70236 0x123c23e84870782 0x405d84bb1a22 0x1ee01c8af2809b)) (q (w 0x2aa204bc0570131 0x34c02f40998946 0x13404c40bb8b22 0x204cc0390016) (w 0x49c4204097812e 0x31e3ab8569106a 0x2c26e80971552 0x248c028873d126e)))) (q (q (q (w 0x3c16786130e7e 0x12c2c880d281a3 0x13447e80d10c42 0x184c39f89370016) (w 0xe404c800f059e 0x1f4000404d80f6 0xe40268ac080f7 0x25a01cc03902f2)) (q (w 0xd9c43a404d8886 0x25e172800080fb 0x204cc2e90001 0x69400040d185c6) (w 0x36e0d4800081af 0x2072c2a10001 0xcdc00040f38692 0x3fe19f800081eb))) (q (q (w 0x2055c0090155 0xab4000410f8552 0x45e4768000822b 0x205ec0bd0001) (w 0x2584000411f8d22 0x48e48b80008243 0x2092c3410001 0x2e140004127854e)) (q (w 0x4c617c8000825f 0x94209bcce50001 0x3474000413f8012 0x50e20080008283) (w 0x820a2c30b0001 0xdc00040098012 0xde21f80008043 0x2035c06b0001)))))) (q (q (q (q (q (w 0x1a400040af815e 0x4ce099800080d3 0x20a3cb610001 0x354000414d83be) (w 0x54e0b9800081ab 0x20a8c1510001 0x6d4000408b8116 0x3a6074800082af)) (q (w 0x2085c10b0001 0xe416440018122 0x164405381108123 0x57601c88d8814f) (w 0x2a408c81030181 0x29e2c88111014e 0xe0c31d82370129 0x1d5c43f8baf065a))) (q (q (w 0x1443a386730e7a 0x29dc27086231246 0x188426e851902b6 0x1e439f8937014e) (w 0x574260807b002e 0x109c020800f021a 0xe4048800b0132 0x1c401c822f0ac2)) (q (w 0x11f4078400f8072 0x28c02d830f017a 0x4dc0188057024a 0xe6005800f013e) (w 0x22a03cca31023d 0x80c0a34091806e 0x3d402c409f86e2 0x1d3c09840598016)))) (q (q (q (w 0xc402b81250622 0x193c03c830e8063 0x1ac00d8151058a 0x3d400780a304ea) (w 0xf5c08d401b8016 0x4645dc8177037e 0xfcc242811480f3 0xb6c22783d90382)) (q (w 0xe401840a79772 0xff400640318016 0x16a01cc11b037a 0x121c23e812501f2) (w 0x164400082350192 0x30603580008153 0x121c085840500ed 0x3440a980a30122))) (q (q (w 0x137406440f181ea 0x27c00085910c42 0x6ec68d40f98016 0xdcc082410b81ae) (w 0x1232088c02b020b 0x2c1c784c91742 0x52c026411f801e 0x1b4162405780ae)) (q (w 0x4064813d0886 0x3fc02b4001813e 0xda4046404d809a 0xc34089899e80af) (w 0x72036c125061e 0x22cc43c87f10b3e 0x1d5c39f89371246 0x1d144a58adb0e7a))))) (q (q (q (q (w 0xbc4458401d801e 0xe92046c8791166 0x2a04fc5bd0366 0x6c16c40c9809a) (w 0x15340eb812c8037 0x4642ea812700f2 0x55203cc2d90016 0x35c02d811b080a)) (q (w 0x2c05e807901b6 0x76c300407985b2 0x43c08a849107da 0x4642ea8079091a) (w 0x15435083150916 0xb64005813901ee 0x1e600d800f049e 0x9c406a81bb0071))) (q (q (w 0x44c0ba841700b6 0x252c2458adb0232 0x1a843a28135065a 0x11432080810796) (w 0x17c23584dd00f2 0x2c16c8031049e 0x108201cc01b001e 0xe402e80550272)) (q (w 0x6c0078031049e 0xe600780928063 0x43a03cc0f905b1 0x3c0908081898a) (w 0x164049c00b01ea 0x356068803100b3 0xba02cc0d100b1 0xa2c3b8402f81aa)))) (q (q (q (w 0x2034134806101af 0x21d444d807d00ae 0x93c16c853f1042 0x1c4c002407d801e) (w 0x148c10680fb12f2 0x21f409f80cd08c2 0x14fc00582fd103a 0x17c350813505b2)) (q (w 0x252c56d873f0e42 0x17426f83cb0e8a 0x20a2002c00f049e 0x78c06e40f78402) (w 0x1d5c1b3863b01ee 0xcb4019800f11e2 0x2b6c03e84df000a 0x4d43ab88f11296))) (q (q (w 0x174350873d0e8a 0x7241f1824f0796 0x354007803107de 0x1cf2002c02f00be) (w 0xcc01c89d50166 0x1384196894b15b6 0x174350874509be 0x29a401c82df13aa)) (q (w 0xbc02f80050c82 0x354007803107de 0xbe26e8148800b 0x31439f89370c42) (w 0x1400780a90182 0xc600582d90216 0x36c2c88c3f0efd 0x1884092806d03fe)))))))) (q (q (q (q (q (q (w 0x52426e83f10886 0x2c0858005003a 0x24dc00782d907de 0x24dc03c80170e7e) (w 0xc41f783db0e7e 0xe7200ec005001e 0x5545f183ff03ba 0x284034810707ae)) (q (w 0x4cc05181230122 0x3d401b815301a2 0xc621382d90016 0x1d5c04684b3023d) (w 0x109c00780c50e7a 0x740028031021a 0x7406880928063 0x15c04a40378062))) (q (q (w 0x1584460887f065a 0x1d143ab894b15b6 0x17430981350e7a 0x29dc01b80170d42) (w 0x7402f803107de 0x2bca002c005001e 0x5e002822f0192 0x51c08c81f70019)) (q (w 0x102c02d82c5022e 0x1a42d683d717c6 0x2c16c80bd090a 0x5141e0811a803b) (w 0x55c00e808b0922 0x29c162401d8016 0x3c0218117135e 0x2c07a8ac105b2)))) (q (q (q (w 0x1d3c0a34031845e 0xb6400582c5037e 0xdc03980a6806f 0x137400e80310232) (w 0x1d43ee805500ba 0x10c16c800b01ea 0x14560822f001e 0x424579401d802e)) (q (w 0x1400e8ac1045e 0x2c0888af2803b 0x5c560822f0086 0x2e002800f05b2) (w 0x248c49b8051018d 0xb74309873f0e7a 0x741f78aa90016 0x16002800f002e))) (q (q (w 0x140bc801b00b1 0x5e00280488017 0x25a431d809f00c5 0x33439e875711e2) (w 0x2dc1f7811d13aa 0x3ac00780df0272 0x5e42b3809d000e 0x5c002800b05b2)) (q (w 0x3bc002c00500e2 0x2e0028396800f 0x2c01e8cf70065 0x138401d400f800e) (w 0x5e003800b09be 0x1ec00dc005073d 0x180c22b8064803b 0x9d4035864f1736))))) (q (q (q (q (w 0x44016403185b2 0xd8436989370306 0xb9c16c80310726 0x1c00d80cb003a) (w 0x40416c4011800a 0x4600280110036 0x288c2d0812902e9 0x1b745b78cd31276)) (q (w 0xc6c1b086d3126e 0x11ac06580110726 0x1c005801d05ce 0x1ac0a84011800a) (w 0x193c07a810105b2 0x1400d801105b2 0x3941d68490805b 0x6f404d81e502ee))) (q (q (w 0xe3c1fe800d04d6 0xf7403b403185b2 0x175401884cf0276 0xb64084838f0992) (w 0x4241ac80450972 0xb400d8011003a 0x333c25e4011800a 0x6c04b80a50746)) (q (w 0x262c076401d800a 0xd42ca80f30baa 0x33c00e801101c6 0x2dda016c01b05b2) (w 0x41406580e106d6 0xe8c02182cd0056 0xb64067842d005a 0x4417b84610036)))) (q (q (q (w 0xae002801d05ce 0x50c3008443017d 0xb64068827501d2 0x11425c864f0022) (w 0x6c00e802b06b2 0x3f4069401d800a 0xb6404784c108b2 0x38459881828057)) (q (w 0x14003842d0196 0x171c00b814e805b 0x1d5c33980b904be 0x10541c987150e3a) (w 0x2e2018c005000e 0x24fa01ac0050402 0x1abc01a87610ce6 0x66c0e880170066))) (q (q (w 0x137c27080310a7a 0x2c20a839305ee 0x73200bc005000e 0x5c0258753092e) (w 0x1c2168387082a 0x171c0374031800a 0xedc23a8cb716f2 0x105417b84610062)) (q (w 0x1c005842d070e 0x6fc0434031800a 0x334a01bc191032a 0x39c01980271662) (w 0x2c0038393006a 0x334c0444027800a 0x1d6c49b871301f6 0x8c401b80270eba)))))) (q (q (q (q (w 0x6841ec83d7001a 0x11ec26483b5076e 0x137426f84e1002e 0x4417b84610726) (w 0xa6c1d1845905b2 0x39a006c005000e 0x32dc3a985c704ae 0xe1c17b84610096)) (q (w 0x14003800b085a 0xb4018800d002f 0xa6c0158387085a 0x23c1d180bb082a) (w 0x6c00e839305b2 0x4417b846101b2 0xb62006c007000a 0xc02013c04d007e))) (q (q (w 0x1d3403f86750476 0x9c2c88b6f170e 0x13406580e10636 0xb6429f85e50ae6) (w 0x1202013c005000e 0x1d6c4fc87130156 0xcc34b80350eba 0x2c17b8461015a)) (q (w 0x1a54055402b800a 0x1d5c240828d006a 0x1d4c3a689f90d1e 0x137c270802b19a6) (w 0xe1c11c842d002e 0x105417b84610726 0x1b7a015c005000e 0x1e2c180825b004a)))) (q (q (q (w 0xe4c065831b01c2 0x1fa012c007000a 0x162c2c88b870476 0xe8c14d802503da) (w 0x173402680270196 0x128420a802b0ae6 0x118400683590772 0xb6429f85e501b2)) (q (w 0x741c9801105ee 0x3600280070036 0x334c03380190065 0x2ea00cc0070016) (w 0x742c88239002a 0x1c00d845905b2 0x1c6c1244015800a 0x255c01a4025800e))) (q (q (w 0x334c00c80090046 0x14003839305ee 0x127404180b88013 0x1b5438487570572) (w 0x1420a87530e9a 0x6ac1d484d68047 0xd410081650eba 0xa3414580230032)) (q (w 0x1341c3842d16ee 0x6c00a80250196 0xb641f782f708c2 0x93c20a83930022) (w 0x3417380cd003a 0xac0050016 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1058472921126150331),(2,121),(3,124),(4,517264426156204836026949296545977258442770),(5,5),(6,1974425),(7,1747605568333905979),(8,1974485),(9,2416686),(10,1974473),(11,8634031048996875337790),(13,224),(14,1974465),(15,129206912032937),(16,110513871986841),(17,115158707578794995173752854),(19,72846451614915929928376382),(20,131957099790447),(23,129205166948445),(25,1747438439814627332),(35,12544348968460132958285),(39,1842014031989407748),(41,14832804012),(48,3317806),(51,1711436583582310429),(52,117111008805013),(54,129206308028603),(64,70729982713722606202429592),(66,131957301805228),(76,12416524441),(87,106663500783765),(88,1058472920320909507),(90,1823999633479925764),(92,210019606790254),(97,130857655885994),(101,12483231802),(104,12953526441),(107,14905428606759943340071),(112,12483231795),(120,117110941900969),(122,12953559227),(125,229255355711523),(129,7969853728537095381128),(133,1058472918575816867),(141,106665178579099),(149,115466435861705186976686084),(151,1040432680335073416),(153,106115422822564),(160,1013420428419637401),(162,102815948292244),(164,129207381745826),(166,846771849044107412),(172,4169464102001391665156),(225,62129588224062),(231,15772262603),(243,828757450534731912),(279,1966248),(284,15704457325),(295,12886147129),(304,213860581916676),(349,170428262039574),(364,230),(371,10201530392),(379,14228062292),(383,948299853193923863182257569851),(428,13422755912),(445,16107110512),(451,15704457322),(457,12885884992),(463,1835128),(469,1468229560260165703),(478,11953868503918762827842),(503,14228324441),(504,15101305037),(522,12885884991),(531,1966280),(534,15704457315),(545,15101305004),(604,11275272265),(615,120959299707042),(718,1711436585461522509),(826,3383611),(839,231453774987314),(874,3449143),(889,3187015),(900,3449175),(908,3449189),(912,3416427),(959,864794495098929322),(976,1324112719359836199),(1030,170428664791065),(1141,25636487227),(1151,1071985916615409820),(1164,1630365194897940522),(1179,3416445),(1276,3449173),(1360,210014305083451),(1467,3615931167705135464473),(1475,563010433809129531),(1483,1711436585461358651),(1523,105565935427742),(1546,1711499815500619836),(1627,563010433809350718),(1641,208915598417965),(1659,208915598368813)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472829 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x141ac80270971 0x72401180088033 0x4417b846105b2 0xa3414584b9000a) (w 0x5c5bb84df09c2 0x641c38239085a 0x93c066801506b2 0xb9c1f78461082a)) (q (w 0x741c9801b001a 0x1c002801105ee 0x24002837a8013 0x4629f82d8801b) (w 0x56006859b000d 0x2c3a9875d0255 0x1e8200bc00d000e 0x1b5434782bb0026))) (q (q (w 0xb9c06685c3002e 0x3400282f708c2 0x1bcc023800e8027 0x1a3c49b849d0756) (w 0x1d743ad89f90e12 0xfbc230801311d6 0x32c00f80e105ee 0xb9c06683e30392)) (q (w 0x1400880070042 0x3c000839e801f 0x212000c2d9000a 0x4bc0e780af029a) (w 0x163c06188ff0b16 0x7b402080990282 0x19d4406830105ce 0x1d342de839f0daa)))) (q (q (q (w 0x2e5c18d8b870ea6 0xe4c00a80cb01c2 0x1416c80090002 0x14a007c00d000e) (w 0x1a408d84cf028a 0x562009c2d90162 0x1d4c0338cd30b3a 0x5e003800b001a)) (q (w 0x1b40f3810317cd 0x13040a483f10886 0x42c02080990036 0x35c15c401985b2) (w 0x93c03080cd101a 0x5c36a801905ce 0xbdc1c981c90b86 0x1054007810b0026))) (q (q (w 0x3400280110002 0xbc65b401185b2 0x1054007810b0022 0xb6400280150002) (w 0x8bc0048427000e 0x141c340018012 0x7c4130400f8002 0x33dc48c83250066)) (q (w 0x24dc390841b182a 0x1d6c17f8cb70386 0x10b40148aa106d6 0x34002800f0012) (w 0x4003800b002a 0x32c078822e8023 0x4e00480050022 0x3d401080810265))))) (q (q (w 0x4c213800101a2 0x1400480110196 0xef2009c009045e 0x5fc29e856308e2) (w 0x8c40f9800301f6 0x13c3bf86bf0de2 0xc5419781ed016a 0x1c846698c151232)) (q (w 0x1d6c20d8719126e 0x2e465b81c30eba 0x32c0098393082a 0x34014842d0022) (w 0x1c005800f002a 0x280010012 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  intro h27 h43 h47 h50 h52 h58 h59 h61 h63 h64 h114 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u111 := (R u47 Z2382 47)
  have u48 := (R u63 (R u47 (R u43 Z2388 43) 47) 63)
  have u45 := (R u63 (R u47 (R u43 Z2394 43) 47) 63)
  have u39 := (R u63 (R u47 (R u43 Z2399 43) 47) 63)
  have u15 := (R u63 (R u47 (R u43 Z2401 43) 47) 63)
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
  have good : Claims4 f s2472829 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4000 u48 48),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1041,Z1880,(R Z2910 u116 116)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4099,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 (R u27 Z1220 27) 57),(R Z2141 u58 58),Z3376⟩,⟨Z577,(R Z1450 u61 61),Z2371,Z3713⟩,⟨(R u1 Z804 1),(R Z1610 u64 64),Z2729,Z3915⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4021,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1093 70),(R u6 Z1925 6),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z431,Z4121,Z431,Z431⟩,Z1309,(R u43 Z2225 43),Z3437⟩,⟨Z633,Z1488,(R u57 (R u50 Z2490 50) 57),Z3803⟩,⟨Z866,Z1637,(R u50 Z2770 50),Z3936⟩⟩,⟨⟨⟨Z187,Z4043,Z187,Z187⟩,(R u7 Z1130 7),(R u71 Z2000 71),Z3303⟩,⟨⟨Z469,Z4158,Z469,Z469⟩,(R u27 Z1377 27),Z2267,Z3545⟩,⟨(R u70 Z673 70),Z1513,(R u52 Z2601 52),Z3860⟩,⟨(R Z945 u91 91),Z1721,(R u63 Z2811 63),Z3957⟩⟩,⟨⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39),Z4078,(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39)⟩,Z1178,(R u57 (R u43 Z2067 43) 57),Z3320⟩,⟨Z551,Z1395,Z2348,Z3596⟩,⟨Z768,(R u27 Z1535 27),(R u52 (R u50 Z2658 50) 52),Z3886⟩,⟨Z998,(R Z1798 u107 107),(R Z2857 u127 127),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1053 u69 69),Z1886,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z370 1),(R Z4105 u48 48),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 (R u27 Z1229 27) 57),(R (R Z2164 u105 105) u122 122),Z3384⟩,⟨(R (R (R Z602 u5 5) u15 15) u45 45),Z1457,Z2381,Z3719⟩,⟨(R u65 Z821 65),Z1620,(R (R Z2747 u113 113) u125 125),(R Z3921 u45 45)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4027,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1100 70),(R u70 Z1941 70),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z440,(R Z4136 u45 45),Z440,Z440⟩,(R (R Z1318 u89 89) u122 122),(R u43 Z2232 43),Z3445⟩,⟨(R u6 Z642 6),Z1493,(R u57 Z2499 57),Z3824⟩,⟨Z882,(R u1 Z1653 1),Z2783,Z3943⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4049,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1146 71),Z2038,Z3307⟩,⟨⟨(R u27 Z477 27),Z4163,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u27 Z1381 27),(R Z2272 u107 107),Z3566⟩,⟨(R u70 Z679 70),Z1518,(R u123 Z2638 123),Z3866⟩,⟨Z951,(R Z1744 u114 114),(R u63 Z2824 63),(R Z3963 u48 48)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4084,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1194,(R u57 (R u43 Z2080 43) 57),Z3328⟩,⟨Z557,Z1415,Z2357,Z3615⟩,⟨Z775,(R u63 Z1543 63),(R u52 (R u50 Z2662 50) 52),Z3900⟩,⟨(R Z1002 u116 116),Z1827,Z2887,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4010,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1069 6),Z1895,Z3052⟩,⟨⟨Z391,Z4110,Z391,Z391⟩,(R u57 Z1235 57),(R (R Z2168 u105 105) u122 122),Z3390⟩,⟨Z612,(R (R Z1479 u89 89) u125 125),Z2479,Z3756⟩,⟨Z845,Z1627,Z2753,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4032,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1110,(R u70 Z1949 70),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z451,(R Z4142 u48 48),Z451,Z451⟩,(R u27 Z1330 27),Z2243,Z3472⟩,⟨(R u6 Z650 6),Z1499,(R u52 (R u50 Z2545 50) 52),Z3835⟩,⟨(R Z896 u114 114),(R u65 Z1679 65),Z2794,Z3947⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4054 u45 45),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1153 71),Z2045,(R Z3311 u127 127)⟩,⟨Z501,(R u27 Z1385 27),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3572⟩,⟨(R u71 Z720 71),Z1523,(R u52 (R u50 Z2648 50) 52),Z3875⟩,⟨(R u52 Z964 52),(R u43 Z1760 43),Z2836,Z3969⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4088,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1202,Z2122,Z3337⟩,⟨Z566,Z1419,Z2361,Z3641⟩,⟨Z784,Z1562,(R u52 Z2666 52),Z3904⟩,⟨Z1022,(R Z1846 u116 116),Z2895,Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4016,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1077 6),(R u6 Z1912 6),(R u123 Z3088 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4117,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1293 u58 58),(R u47 (R u43 Z2183 43) 47),Z3417⟩,⟨Z622,Z1483,(R Z2484 u111 111),Z3778⟩,⟨Z856,Z1633,Z2761,Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4037,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1124 7),(R u71 Z1988 71),(R u63 (R u47 Z3231 47) 63)⟩,⟨⟨Z460,Z4153,Z460,Z460⟩,(R (R u27 Z1347 27) u59 59),Z2263,Z3519⟩,⟨(R u70 Z664 70),Z1509,(R u52 (R u50 Z2557 50) 52),Z3841⟩,⟨Z925,(R u50 Z1707 50),(R Z2804 u114 114),Z3953⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4059,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,Z2054,(R Z3315 u127 127)⟩,⟨Z527,Z1389,(R (R Z2327 u105 105) u125 125),Z3579⟩,⟨(R Z735 u111 111),Z1531,(R u52 Z2652 52),Z3881⟩,⟨Z985,Z1778,Z2845,Z3974⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4094 u48 48),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1212,Z2132,Z3353⟩,⟨Z570,(R Z1423 u91 91),Z2366,Z3661⟩,⟨Z790,(R (R Z1585 u91 91) u127 127),(R Z2721 u61 61),Z3908⟩,⟨Z1034,(R Z1851 u116 116),Z2905,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4003,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1045,Z1881,(R Z2911 u116 116)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4100,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1223 57),(R Z2142 u58 58),Z3378⟩,⟨Z578,(R Z1451 u61 61),Z2372,Z3715⟩,⟨(R u1 Z806 1),(R Z1612 u64 64),Z2730,Z3916⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4023 u45 45),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1095 70),(R u70 Z1935 70),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z433,(R (R Z4132 u45 45) u48 48),Z433,Z433⟩,Z1312,(R u43 Z2226 43),Z3439⟩,⟨(R u6 Z635 6),Z1490,(R u57 (R u50 Z2493 50) 57),Z3805⟩,⟨Z872,Z1638,(R u50 Z2771 50),Z3939⟩⟩,⟨⟨⟨Z188,Z4044,Z188,Z188⟩,(R u71 Z1139 71),(R u71 Z2003 71),Z3304⟩,⟨⟨Z472,Z4159,Z472,Z472⟩,(R u27 Z1378 27),Z2268,Z3546⟩,⟨(R u70 Z674 70),Z1514,Z2607,Z3861⟩,⟨(R Z948 u91 91),Z1724,(R u63 Z2815 63),Z3958⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4079,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1181,(R u57 Z2072 57),Z3321⟩,⟨Z552,Z1412,(R (R Z2351 u45 45) u48 48),Z3602⟩,⟨Z769,(R u63 Z1538 63),(R u52 (R u50 Z2659 50) 52),Z3895⟩,⟨(R Z999 u116 116),Z1799,(R Z2858 u127 127),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1063 6),Z1889,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z373 1),Z4107,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 (R u27 Z1231 27) 57),(R Z2165 u105 105),Z3385⟩,⟨(R (R (R Z604 u5 5) u15 15) u45 45),Z1462,Z2472,Z3722⟩,⟨(R u65 Z824 65),Z1621,(R (R Z2748 u113 113) u125 125),(R Z3922 u45 45)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4028,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1102 70),(R u70 Z1944 70),Z3198⟩,⟨⟨Z442,(R Z4137 u45 45),Z442,Z442⟩,(R (R Z1319 u89 89) u122 122),(R u43 Z2233 43),Z3446⟩,⟨(R u6 Z644 6),Z1494,(R u57 Z2502 57),Z3825⟩,⟨Z892,(R u1 Z1656 1),Z2787,Z3944⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4050,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1148 71),Z2040,Z3308⟩,⟨⟨(R u43 Z478 43),Z4165,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u27 Z1382 27),(R Z2273 u107 107),Z3568⟩,⟨Z682,Z1519,Z2639,Z3868⟩,⟨Z952,(R Z1745 u114 114),(R Z2829 u39 39),(R Z3964 u48 48)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4085,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1196,Z2117,Z3331⟩,⟨Z560,Z1416,Z2358,Z3616⟩,⟨Z777,(R u63 (R u27 Z1547 27) 63),(R u52 (R u50 Z2663 50) 52),Z3901⟩,⟨(R Z1003 u116 116),Z1834,Z2888,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1071 6),(R Z1900 u69 69),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z396 65),Z4111,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1269,(R Z2169 u122 122),Z3401⟩,⟨Z616,(R (R Z1480 u89 89) u125 125),Z2481,Z3763⟩,⟨Z847,Z1628,(R u50 Z2754 50),Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4034,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1113 7),(R u70 Z1950 70),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z453,(R Z4143 u48 48),Z453,Z453⟩,(R (R u27 Z1344 27) u59 59),Z2260,Z3491⟩,⟨(R u6 Z651 6),Z1500,(R u50 Z2548 50),Z3837⟩,⟨Z898,(R (R Z1687 u105 105) u113 113),(R Z2800 u114 114),Z3948⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4055 u48 48),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1155 71),Z2048,(R Z3312 u127 127)⟩,⟨(R (R Z524 u91 91) u107 107),Z1386,(R (R Z2324 u105 105) u111 111),Z3574⟩,⟨(R u71 Z723 71),Z1525,(R u52 (R u50 Z2649 50) 52),Z3876⟩,⟨Z978,(R Z1769 u39 39),Z2838,Z3971⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4090,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1204,Z2124,Z3339⟩,⟨Z567,Z1420,Z2362,Z3642⟩,⟨Z786,Z1563,Z2700,Z3905⟩,⟨(R Z1025 u5 5),(R Z1848 u116 116),Z2899,Z3991⟩⟩⟩,⟨⟨⟨⟨Z35,Z4018,Z35,Z35⟩,(R u70 Z1086 70),(R u6 Z1914 6),Z3097⟩,⟨⟨Z421,Z4118,Z421,Z421⟩,(R Z1294 u58 58),(R u47 (R u43 Z2188 43) 47),Z3432⟩,⟨Z625,Z1485,(R Z2485 u111 111),Z3780⟩,⟨(R u50 Z858 50),Z1634,(R u50 Z2764 50),Z3933⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4039 u45 45),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1126 7),(R u71 Z1991 71),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z463,Z4154,Z463,Z463⟩,(R (R u27 Z1348 27) u59 59),Z2264,Z3521⟩,⟨(R u70 Z667 70),Z1510,(R u50 Z2560 50),Z3854⟩,⟨Z928,(R u50 Z1710 50),(R Z2805 u114 114),Z3954⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4060,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1168,Z2059,Z3317⟩,⟨Z540,Z1391,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3589⟩,⟨Z739,Z1532,(R u52 Z2653 52),Z3882⟩,⟨Z988,Z1784,(R Z2853 u127 127),Z3975⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4096,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1213,Z2135,Z3372⟩,⟨Z574,(R Z1426 u91 91),Z2367,Z3707⟩,⟨Z791,(R (R Z1586 u91 91) u127 127),(R Z2722 u61 61),Z3911⟩,⟨Z1035,Z1852,(R Z2906 u116 116),(R Z3997 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4004,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1048,Z1883,(R u57 Z2926 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4102,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1225 57),Z2158,Z3380⟩,⟨Z579,(R Z1453 u61 61),Z2374,Z3716⟩,⟨(R u1 Z808 1),(R Z1613 u64 64),Z2736,Z3917⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4024 u48 48),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1097 70),(R u70 Z1938 70),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z434,(R Z4134 u45 45),Z434,Z434⟩,(R Z1316 u89 89),(R u43 Z2227 43),Z3441⟩,⟨(R u6 Z638 6),Z1491,(R u57 (R u50 Z2496 50) 57),Z3806⟩,⟨Z873,Z1639,Z2781,Z3940⟩⟩,⟨⟨⟨Z189,Z4045,Z189,Z189⟩,(R u71 Z1142 71),(R Z2005 u111 111),Z3305⟩,⟨⟨Z473,Z4160,Z473,Z473⟩,(R u27 Z1379 27),Z2269,Z3563⟩,⟨(R u70 Z676 70),Z1516,(R Z2620 u59 59),Z3863⟩,⟨(R Z949 u91 91),Z1730,(R u63 Z2817 63),(R Z3961 u45 45)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4081 u45 45),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1186,(R u57 Z2074 57),Z3325⟩,⟨Z555,Z1413,(R (R Z2353 u45 45) u48 48),Z3613⟩,⟨Z771,(R u27 Z1539 27),(R u52 (R u50 Z2660 50) 52),Z3897⟩,⟨(R Z1000 u116 116),Z1803,Z2859,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1065 6),Z1890,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u1 Z377 1),Z4108,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 (R u27 Z1232 27) 57),(R (R Z2166 u105 105) u122 122),Z3386⟩,⟨Z609,(R (R Z1476 u89 89) u125 125),Z2473,Z3746⟩,⟨(R u65 Z830 65),Z1625,(R (R Z2751 u113 113) u125 125),(R Z3923 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4029,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1103 70),(R u70 Z1946 70),Z3204⟩,⟨⟨Z443,(R Z4138 u45 45),Z443,Z443⟩,(R (R Z1320 u89 89) u122 122),Z2237,Z3469⟩,⟨(R u6 Z647 6),Z1496,(R u57 Z2505 57),Z3830⟩,⟨(R Z894 u114 114),(R u65 Z1670 65),Z2788,Z3945⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4051,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1150 71),Z2042,Z3309⟩,⟨(R u43 (R u27 Z484 27) 43),(R u27 Z1383 27),(R Z2274 u107 107),Z3569⟩,⟨(R u71 Z714 71),Z1520,(R u123 Z2640 123),Z3873⟩,⟨(R u52 Z955 52),Z1746,Z2833,Z3967⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4086,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1198,Z2118,Z3333⟩,⟨Z561,Z1417,Z2359,Z3619⟩,⟨Z778,(R u63 Z1549 63),(R u52 Z2664 52),Z3902⟩,⟨Z1004,Z1836,Z2893,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1073 6),(R Z1901 u69 69),(R u123 Z3084 123)⟩,⟨⟨(R u65 Z399 65),(R Z4114 u45 45),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1291 u58 58),(R u47 (R u43 Z2171 43) 47),Z3412⟩,⟨Z618,Z1481,(R Z2482 u111 111),Z3775⟩,⟨(R u50 Z849 50),Z1629,Z2755,Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4035,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1116 7),(R u70 Z1951 70),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z457,(R Z4144 u48 48),Z457,Z457⟩,(R (R u27 Z1345 27) u59 59),Z2261,Z3501⟩,⟨(R u6 Z653 6),Z1502,(R u50 Z2551 50),Z3839⟩,⟨(R u27 Z907 27),Z1693,(R Z2801 u114 114),Z3951⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4057,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),Z2049,(R Z3313 u127 127)⟩,⟨(R (R Z525 u91 91) u107 107),Z1387,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3575⟩,⟨(R u71 Z726 71),Z1526,(R u52 (R u50 Z2650 50) 52),Z3879⟩,⟨Z979,Z1773,Z2839,Z3972⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4091,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1207,Z2128,Z3341⟩,⟨Z568,Z1421,Z2363,Z3651⟩,⟨Z787,(R (R Z1582 u91 91) u127 127),Z2707,Z3906⟩,⟨(R Z1027 u5 5),(R Z1849 u116 116),Z2900,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4019,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1089 70),(R u6 Z1923 6),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z424,Z4119,Z424,Z424⟩,(R Z1295 u58 58),(R (R u43 Z2194 43) u59 59),Z3433⟩,⟨(R Z627 u69 69),Z1486,(R Z2486 u111 111),Z3783⟩,⟨(R u50 Z860 50),Z1635,Z2767,Z3934⟩⟩,⟨⟨⟨Z141,(R Z4040 u48 48),Z141,Z141⟩,(R u7 Z1127 7),(R u71 Z1994 71),Z3301⟩,⟨⟨Z466,Z4155,Z466,Z466⟩,Z1375,Z2265,Z3522⟩,⟨(R u70 Z668 70),Z1511,(R (R u50 Z2566 50) u58 58),Z3858⟩,⟨Z931,Z1715,Z2806,Z3955⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4061,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1172,Z2060,Z3318⟩,⟨Z549,Z1393,Z2329,Z3591⟩,⟨(R (R Z761 u15 15) u48 48),Z1533,(R u52 Z2654 52),Z3883⟩,⟨Z989,(R Z1794 u107 107),(R Z2854 u127 127),Z3976⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4097,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1214,(R Z2138 u58 58),Z3373⟩,⟨Z575,Z1428,Z2368,Z3708⟩,⟨(R u1 Z795 1),Z1587,(R Z2724 u61 61),Z3912⟩,⟨Z1037,(R (R (R Z1874 u5 5) u39 39) u45 45),(R Z2907 u116 116),(R Z3998 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4005,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1051 u69 69),Z1884,(R u57 Z2927 57)⟩,⟨⟨Z368,(R Z4104 u45 45),Z368,Z368⟩,(R u57 Z1226 57),Z2161,Z3382⟩,⟨Z580,Z1456,Z2380,Z3718⟩,⟨(R u1 Z811 1),Z1619,Z2742,Z3918⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4026,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1099 70),(R u70 Z1940 70),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z437,(R Z4135 u45 45),Z437,Z437⟩,(R (R Z1317 u89 89) u122 122),(R u43 Z2231 43),Z3443⟩,⟨(R u6 Z641 6),Z1492,(R u57 (R u50 Z2497 50) 57),Z3823⟩,⟨Z876,Z1640,Z2782,Z3942⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4046,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1144 71),Z2011,Z3306⟩,⟨⟨Z474,Z4162,Z474,Z474⟩,(R u27 Z1380 27),(R Z2271 u107 107),Z3564⟩,⟨(R u70 Z677 70),Z1517,(R u123 Z2637 123),Z3864⟩,⟨(R Z950 u91 91),(R Z1742 u114 114),(R u63 Z2821 63),(R Z3962 u45 45)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4082 u48 48),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1191,(R u57 (R u43 Z2078 43) 57),Z3327⟩,⟨Z556,Z1414,Z2356,Z3614⟩,⟨Z772,(R u63 (R u27 Z1541 27) 63),(R u52 (R u50 Z2661 50) 52),Z3899⟩,⟨(R Z1001 u116 116),Z1821,(R u52 Z2866 52),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1067 6),Z1892,(R (R u123 (R (R Z3050 u91 91) u107 107) 123) u127 127)⟩,⟨⟨(R u1 Z386 1),Z4109,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1234 57),(R (R Z2167 u105 105) u122 122),Z3388⟩,⟨Z610,(R (R Z1477 u89 89) u125 125),Z2475,Z3749⟩,⟨(R (R Z840 u89 89) u113 113),Z1626,(R (R Z2752 u113 113) u125 125),(R Z3924 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4030,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1105,(R u70 Z1947 70),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z450,(R Z4141 u48 48),Z450,Z450⟩,(R Z1321 u122 122),Z2239,Z3470⟩,⟨(R u6 Z648 6),Z1497,(R u57 Z2506 57),Z3833⟩,⟨(R Z895 u114 114),(R u65 Z1673 65),Z2793,Z3946⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4052,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1152 71),Z2043,Z3310⟩,⟨(R u43 (R u27 Z490 27) 43),(R u27 Z1384 27),Z2311,Z3570⟩,⟨(R u71 Z717 71),Z1522,(R (R Z2643 u113 113) u116 116),Z3874⟩,⟨(R u52 Z958 52),(R u43 Z1754 43),Z2835,Z3968⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4087,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1200,Z2121,Z3335⟩,⟨Z565,Z1418,Z2360,Z3620⟩,⟨Z781,(R u63 (R u27 Z1552 27) 63),(R u52 Z2665 52),Z3903⟩,⟨Z1019,Z1843,Z2894,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4015,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1076 6),Z1905,(R u123 Z3085 123)⟩,⟨⟨(R u65 Z405 65),(R Z4115 u48 48),(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1292 u58 58),(R u47 (R u43 Z2177 43) 47),Z3415⟩,⟨Z619,Z1482,(R Z2483 u111 111),Z3776⟩,⟨(R u50 Z854 50),Z1630,(R u50 Z2758 50),Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4036,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1120 7),Z1952,(R Z3210 u122 122)⟩,⟨⟨Z459,(R Z4145 u48 48),Z459,Z459⟩,(R (R u27 Z1346 27) u59 59),Z2262,Z3505⟩,⟨(R u70 Z661 70),Z1508,(R u52 (R u50 Z2554 50) 52),Z3840⟩,⟨Z921,(R u50 Z1701 50),(R Z2802 u114 114),Z3952⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4058,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,Z2051,(R Z3314 u127 127)⟩,⟨(R (R Z526 u91 91) u107 107),Z1388,(R (R Z2326 u111 111) u125 125),Z3578⟩,⟨(R u71 Z729 71),Z1528,(R u52 (R u50 Z2651 50) 52),Z3880⟩,⟨Z982,Z1775,Z2844,Z3973⟩⟩,⟨⟨⟨Z315,(R Z4093 u45 45),Z315,Z315⟩,Z1210,Z2130,Z3351⟩,⟨Z569,(R Z1422 u91 91),Z2365,Z3653⟩,⟨Z789,(R (R Z1583 u91 91) u127 127),Z2713,Z3907⟩,⟨Z1032,(R Z1850 u116 116),Z2901,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4020,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1091 70),(R u6 Z1924 6),Z3158⟩,⟨⟨Z425,Z4120,Z425,Z425⟩,Z1307,Z2223,Z3434⟩,⟨(R Z628 u69 69),Z1487,Z2487,Z3786⟩,⟨(R u50 Z863 50),Z1636,Z2768,Z3935⟩⟩,⟨⟨⟨Z164,Z4042,Z164,Z164⟩,(R u7 Z1129 7),(R u71 Z1997 71),Z3302⟩,⟨⟨Z468,Z4156,Z468,Z468⟩,(R u27 Z1376 27),Z2266,Z3524⟩,⟨(R u70 Z670 70),Z1512,Z2594,Z3859⟩,⟨Z937,Z1720,(R u63 Z2808 63),Z3956⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4077,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1174,Z2061,Z3319⟩,⟨Z550,Z1394,Z2346,Z3593⟩,⟨(R (R Z763 u15 15) u48 48),Z1534,(R u52 Z2657 52),Z3884⟩,⟨Z994,(R Z1797 u107 107),(R Z2856 u127 127),Z3979⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4098,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1215,(R Z2140 u58 58),Z3375⟩,⟨Z576,Z1433,Z2369,Z3710⟩,⟨(R u1 Z798 1),(R Z1609 u64 64),(R Z2725 u61 61),Z3914⟩,⟨Z1039,Z1879,(R Z2908 u116 116),(R Z3999 u48 48)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
