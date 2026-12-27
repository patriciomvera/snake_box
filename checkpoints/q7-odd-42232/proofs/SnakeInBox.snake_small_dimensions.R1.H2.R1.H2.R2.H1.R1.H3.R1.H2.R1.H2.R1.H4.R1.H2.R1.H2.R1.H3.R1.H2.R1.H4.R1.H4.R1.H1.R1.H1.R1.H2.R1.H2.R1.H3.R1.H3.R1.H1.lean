import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (lf 810742502000967812) (lf 105015911309471) (lf 1008928926440472734)) (node (node (lf 1695889) (lf 12483354682) (lf 1695889) (lf 1695889)) (lf 7315267629) (lf 98531217785703672605851654) (lf 7315742765)) (node (node (lf 100615985488019) (lf 123155503644696) (lf 100615985488019) (lf 100615985488019)) (lf 103366442524820) (lf 6376005711) (lf 141303419347121)) (node (node (lf 4228128799) (lf 119859653066816) (lf 4228128799) (lf 4228128799)) (lf 4094124075) (lf 123709622493337) (lf 3227907))) (node (node (node (lf 303109) (lf 1105925) (lf 303109) (lf 303109)) (lf 100617059377319) (lf 141300197744825) (lf 141302345375905)) (node (node (lf 1712273) (lf 16107233392) (lf 1712273) (lf 1712273)) (lf 3288719399) (lf 43985364631560) (lf 1080994218401956012)) (node (node (lf 84122774184073) (lf 126455112319016) (lf 84122774184073) (lf 84122774184073)) (lf 855785096552431766) (lf 16040845519) (lf 17249018089)) (node (node (lf 8191210140627843104918) (lf 138551887888456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311925) (lf 122610245001371) (lf 3293455))) (node (node (node (lf 79791760533807327459983364) (lf 12885991488) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318121824421) (lf 13624713411) (lf 16040911015)) (node (node (lf 46732801187861) (lf 12885426193) (lf 46732801187861) (lf 46732801187861)) (lf 16040583343) (lf 12175256455500821782594) (lf 69826438324271)) (node (node (lf 7969822190145161560200) (lf 131953475846196) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119913) (lf 132505178579145) (lf 745531)) (node (node (lf 106113677893785) (lf 136353804124246) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138605) (lf 16980287693) (lf 3178789))) (node (node (node (lf 1286277) (lf 16643981317) (lf 1286277) (lf 1286277)) (lf 32438747488291) (lf 117111747322053) (lf 1925227)) (node (node (lf 47830433718291) (lf 16107044881) (lf 47830433718291) (lf 47830433718291)) (lf 132503030833321) (lf 7315497035) (lf 1076488969238724782)) (node (node (lf 2214830101) (lf 12214845494) (lf 2214830101) (lf 2214830101)) (lf 106115288703129) (lf 52232641372183) (lf 141304224751809)) (node (node (lf 1351717) (lf 128658296356966) (lf 1351717) (lf 1351717)) (lf 35738356211743) (lf 69825498701855) (lf 3309887)))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (lf 56627600613411) (lf 864796144030826654) (lf 6510329936)) (node (node (lf 1433759) (lf 13422878792) (lf 1433759) (lf 1433759)) (lf 11879686315) (lf 118211393167559) (lf 8389501005)) (node (node (lf 7896026205551489900678) (lf 136349643374616) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1499191) (lf 6375989319) (lf 8892402629997261095088)) (node (node (lf 6375858207) (lf 131954281152576) (lf 6375858207) (lf 6375858207)) (lf 104466222637210) (lf 136904298930377) (lf 3227913))) (node (node (node (lf 1351813) (lf 1089553) (lf 1351813) (lf 1351813)) (lf 8486285992611741450374) (lf 106115557105825) (lf 884772)) (node (node (lf 10134659219) (lf 1032199) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 128107132035271) (lf 1957999)) (node (node (lf 101715094462601) (lf 138549740404776) (lf 101715094462601) (lf 101715094462601)) (lf 31339772813337) (lf 53331750412361) (lf 141303956185273)) (node (node (lf 53328528793625) (lf 123159530176596) (lf 53328528793625) (lf 53328528793625)) (lf 95507501207548606221221916) (lf 16980386011) (lf 3227925))) (node (node (node (lf 7379382255801213173892) (lf 14228168788) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128104984289447) (lf 46734143692867) (lf 136905372803303)) (node (node (lf 117108257235091) (lf 14227767313) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446959) (lf 129206509478091) (lf 110621361578709332567638062)) (node (node (lf 10404369013426501156891) (lf 102266795671606) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524816023577) (lf 8855446076609906966672) (lf 8389492796)) (node (node (lf 8264866511433774596240) (lf 126458467762266) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472861) (lf 1135030266031145116) (lf 3162407))) (node (node (node (lf 1679517) (lf 1032197) (lf 1679517) (lf 1679517)) (lf 102815948431523) (lf 954875284611965060) (lf 131407546245291)) (node (node (lf 30238650327059) (lf 16912449553) (lf 30238650327059) (lf 30238650327059)) (lf 8855234388183685070992) (lf 14027432139) (lf 62129856716849)) (node (node (lf 10805813403) (lf 117660227125306) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 51682885550102) (lf 141303956250849)) (node (node (lf 3557072931) (lf 15436071014) (lf 3557072931) (lf 3557072931)) (lf 69823216705591) (lf 69825364418639) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (lf 56628003266595) (lf 35738356162593) (lf 6510215200)) (node (node (lf 1187857) (lf 14362402902) (lf 1187857) (lf 1187857)) (lf 11879686309) (lf 127007486173379) (lf 132507057873101)) (node (node (lf 13745439023113) (lf 100066832859176) (lf 13745439023113) (lf 13745439023113)) (lf 34088619008038) (lf 14027448519) (lf 2040039)) (node (node (lf 12819112095) (lf 116561655005256) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 9150593986187843240136) (lf 3244301))) (node (node (node (lf 319495) (lf 11275378728) (lf 319495) (lf 319495)) (lf 26940786663461) (lf 9445602264933595480224) (lf 61029808136231)) (node (node (lf 1220629) (lf 11274616849) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 128107668906181) (lf 62129856897103)) (node (node (lf 101715094446217) (lf 105565196386356) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023607) (lf 62128917192777) (lf 1024107)) (node (node (lf 53330676293661) (lf 136353669906516) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187757) (lf 14698586269) (lf 3227927))) (node (node (node (lf 630801) (lf 14630821978) (lf 630801) (lf 630801)) (lf 128105521225897) (lf 5704818755) (lf 128108608430249)) (node (node (lf 117108525703317) (lf 14630469649) (lf 117108525703317) (lf 117108525703317)) (lf 91880723694654925561987088) (lf 129206509461699) (lf 132507192090799)) (node (node (lf 120409073885339) (lf 117659958689846) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974297) (lf 696340) (lf 140754468831420)) (node (node (lf 1335331) (lf 138553095848026) (lf 1335331) (lf 1335331)) (lf 9298023808194401632412) (lf 53332690034775) (lf 3309867))) (node (node (node (lf 385041) (lf 1187975) (lf 385041) (lf 385041)) (lf 129204361715875) (lf 47834058006599) (lf 130857723322538)) (node (node (lf 84022336846697872777953286) (lf 92369177608216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339638464533) (lf 14027432133) (lf 62129789599792)) (node (node (lf 10805813397) (lf 128655343566906) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 999917878962077846) (lf 1157563659344281824)) (node (node (lf 3557138469) (lf 15704506474) (lf 3557138469) (lf 3557138469)) (lf 96114251527134608856825886) (lf 123710025195735) (lf 3162443)))) (node (node (node (node (lf 873787397950718084) (lf 3195259) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811084653856798556166) (lf 292768064398032928) (lf 15101272273)) (node (node (lf 663569) (lf 15436144742) (lf 663569) (lf 663569)) (lf 15906218149) (lf 8486466157489704943750) (lf 139104396091597)) (node (node (lf 252215324504653832) (lf 116559507521576) (lf 252215324504653832) (lf 252215324504653832)) (lf 105015777091735) (lf 14966972619) (lf 1892535)) (node (node (lf 14966579355) (lf 126457259802696) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 51683154018330) (lf 3162383))) (node (node (node (lf 1368199) (lf 12214902838) (lf 1368199) (lf 1368199)) (lf 252227970163589156) (lf 4765294659) (lf 60480052314150)) (node (node (lf 46732801122323) (lf 12214255633) (lf 46732801122323) (lf 46732801122323)) (lf 12819226795) (lf 8560226109437932765320) (lf 69826438324327)) (node (node (lf 7969714099905612644488) (lf 119858847760436) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542185) (lf 123709085573321) (lf 1040475)) (node (node (lf 123705863954589) (lf 123159664394326) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665309) (lf 16980386005) (lf 3178785))) (node (node (node (lf 630829) (lf 15704342533) (lf 630829) (lf 630829)) (lf 8560118005452542083208) (lf 5704884293) (lf 136904835670185)) (node (node (lf 7822122132367603810436) (lf 15435874321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751783081) (lf 1053955576194228418) (lf 131407411994799)) (node (node (lf 837756402579759250) (lf 128655075131446) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 14564368533) (lf 69826438225983)) (node (node (lf 11208532131) (lf 131956428636256) (lf 11208532131) (lf 11208532131)) (lf 35738356244527) (lf 53332690001999) (lf 3277117))) (node (node (node (lf 647215) (lf 12080021511) (lf 647215) (lf 647215)) (lf 1053937981860438178) (lf 56630151012419) (lf 1941613)) (node (node (lf 118207768879251) (lf 105563317338136) (lf 118207768879251) (lf 118207768879251)) (lf 30789882642452) (lf 15906480325) (lf 141303419363561)) (node (node (lf 1286293) (lf 12483280954) (lf 1286293) (lf 1286293)) (lf 9150449853405433495704) (lf 123709622509769) (lf 3162371)) (node (node (lf 99517413499043) (lf 138555109113976) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405471) (lf 123710025162911) (lf 3211601))))) (node (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (lf 1368103) (lf 864796144299327662) (lf 1004422578034032798)) (node (node (lf 1302663) (lf 12885426183) (lf 1302663) (lf 1302663)) (lf 4094009381) (lf 113812943986883) (lf 8389533805)) (node (node (lf 6715326495144419672198) (lf 126454038577176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101167217803412) (lf 7449747535) (lf 141303419117745)) (node (node (lf 6375612447) (lf 123158187999296) (lf 6375612447) (lf 6375612447)) (lf 105016045559979) (lf 136903762026697) (lf 3350935))) (node (node (node (lf 565253) (lf 1089543) (lf 565253) (lf 565253)) (lf 127005338443943) (lf 106115691323553) (lf 9445746397715736690848)) (node (node (lf 1204243) (lf 16644104312) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 43985364615176) (lf 9298240007368015970476)) (node (node (lf 119307280507029) (lf 128654135607336) (lf 119307280507029) (lf 119307280507029)) (lf 1515577) (lf 8781650092566125297862) (lf 17249018041)) (node (node (lf 1318945) (lf 13422805064) (lf 1318945) (lf 1318945)) (lf 68723839311917) (lf 122060489179290) (lf 3326223))) (node (node (node (lf 79791760605864921497911300) (lf 13422362629) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 101716168335525) (lf 13624729795) (lf 131407143297191)) (node (node (lf 83417800140907063963435012) (lf 12886089792) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8781505959783715651750) (lf 12175328513094859710530) (lf 69826438291535)) (node (node (lf 1269787) (lf 136351522422836) (lf 1269787) (lf 1269787)) (lf 66524279119897) (lf 132506252353741) (lf 13946306041454304903226)) (node (node (lf 123705863938201) (lf 138552827412566) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138589) (lf 16980287645) (lf 3195173))) (node (node (node (lf 1417349) (lf 16644087928) (lf 1417349) (lf 1417349)) (lf 10994520702001000833058) (lf 918844288368394372) (lf 61030211084363)) (node (node (lf 30238650343447) (lf 16107315312) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607917) (lf 5436448837) (lf 1974385)) (node (node (lf 4093911069) (lf 105565599039546) (lf 4093911069) (lf 4093911069)) (lf 136902151184565) (lf 6308945990) (lf 141304224686305)) (node (node (lf 29139809902627) (lf 131956831289446) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956087) (lf 52232909938767) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (lf 56628003282983) (lf 860289795624386718) (lf 6510329888)) (node (node (lf 1695903) (lf 14227767303) (lf 1695903) (lf 1695903)) (lf 11611234469) (lf 127007486189767) (lf 8389500973)) (node (node (lf 7896026205551422750854) (lf 138548666662936) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638441930791) (lf 7449731143) (lf 9445818464107209818288)) (node (node (lf 3468267126628559306774) (lf 136352327729216) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 855787295844155546) (lf 123709622395033) (lf 3260681))) (node (node (node (lf 1613957) (lf 1187973) (lf 1613957) (lf 1613957)) (lf 8486322024707362447494) (lf 7121298999747529801888) (lf 557092)) (node (node (lf 10403094675) (lf 1106046) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 114912455614601) (lf 62129856929895)) (node (node (lf 88520954912905) (lf 11275321384) (lf 88520954912905) (lf 88520954912905)) (lf 66524279136309) (lf 62128917192783) (lf 136904835801273)) (node (node (lf 53330676293663) (lf 126458065109076) (lf 53330676293663) (lf 53330676293663)) (lf 95509714830349899919622172) (lf 15101288605) (lf 3277077))) (node (node (node (lf 7379454313395251101828) (lf 14362001413) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104984289445) (lf 4899512387) (lf 132506789404873)) (node (node (lf 99516339626131) (lf 14228267092) (lf 99516339626131) (lf 99516339626131)) (lf 35737416605737) (lf 129206375243971) (lf 110621361574202983892762670)) (node (node (lf 102815008792731) (lf 105565330604086) (lf 102815008792731) (lf 102815008792731)) (lf 66524279021593) (lf 8855446076609772716176) (lf 17249050861)) (node (node (lf 8265006124671624773776) (lf 128657491050586) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100905971885) (lf 1135026967093543068) (lf 3211559))) (node (node (node (lf 1679533) (lf 1089662) (lf 1679533) (lf 1679533)) (lf 129204227498147) (lf 1630279) (lf 130307900137643)) (node (node (lf 47830836371475) (lf 16912621692) (lf 47830836371475) (lf 47830836371475)) (lf 8855301943827497320592) (lf 13758980293) (lf 62129722499121)) (node (node (lf 10537361557) (lf 119859250413626) (lf 10537361557) (lf 10537361557)) (lf 106115288604825) (lf 14564384919) (lf 141303956250817)) (node (node (lf 29140078370853) (lf 131957099724906) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672815) (lf 69825364418591) (lf 3211591)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 56628540137507) (lf 35738221944865) (lf 123710025179345)) (node (node (lf 139273) (lf 14630838362) (lf 139273) (lf 139273)) (lf 12685025453) (lf 127008023044291) (lf 132507057873069)) (node (node (lf 18143619768329) (lf 102265856147496) (lf 18143619768329) (lf 18143619768329)) (lf 34088619008022) (lf 14966989007) (lf 2040023)) (node (node (lf 14966595743) (lf 117661166649416) (lf 14966595743) (lf 14966595743)) (lf 35738222026805) (lf 9150593986187843240088) (lf 3260685))) (node (node (node (lf 581639) (lf 12080021509) (lf 581639) (lf 581639)) (lf 22542605918217) (lf 9445602264933327044768) (lf 7382818886)) (node (node (lf 29138736029715) (lf 11275477032) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 128106595131529) (lf 62129856897071)) (node (node (lf 119309428007061) (lf 109963242962996) (lf 119309428007061) (lf 119309428007061)) (lf 31339772715033) (lf 101553310987325458780586000) (lf 1024091)) (node (node (lf 53330676293657) (lf 138552693194836) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187741) (lf 16980336845) (lf 3277079))) (node (node (node (lf 368645) (lf 15033475168) (lf 368645) (lf 368645)) (lf 6789194545579406164104) (lf 46734412161093) (lf 136905372803273)) (node (node (lf 117110136316053) (lf 14630920282) (lf 117110136316053) (lf 117110136316053)) (lf 91882494582086001678942224) (lf 129207314800843) (lf 132507192058063)) (node (node (lf 102815008776339) (lf 119858981978166) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719529) (lf 5704810516) (lf 8523735135)) (node (node (lf 2617548835) (lf 14630764634) (lf 2617548835) (lf 2617548835)) (lf 9298023808193998979228) (lf 53332690034767) (lf 3178801))) (node (node (node (lf 647185) (lf 10201653272) (lf 647185) (lf 647185)) (lf 129205167055019) (lf 56630151028807) (lf 1071986469458493610)) (node (node (lf 84023517438318590189256710) (lf 98966247473176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538661720085) (lf 1712333) (lf 62129655382064)) (node (node (lf 12684894365) (lf 131953878499386) (lf 12684894365) (lf 12684894365)) (lf 7084382990303170461848) (lf 123709622509781) (lf 1157563659344150720)) (node (node (lf 88253503491431971867082756) (lf 136355548954736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 96114251522628260181950494) (lf 123710025195727) (lf 3195211)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 96218610196643) (lf 292766964886405152) (lf 17248821465)) (node (node (lf 1187977) (lf 15704342535) (lf 1187977) (lf 1187977)) (lf 15906349229) (lf 1646665) (lf 139104396091565)) (node (node (lf 252219172996694024) (lf 117659019165736) (lf 252219172996694024) (lf 252219172996694024)) (lf 105015642742935) (lf 16040714443) (lf 1761463)) (node (node (lf 12819095703) (lf 128656283091016) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 14967070923) (lf 3211535))) (node (node (node (lf 1630343) (lf 12482723845) (lf 1630343) (lf 1630343)) (lf 252224121671548936) (lf 5033730115) (lf 16040927463)) (node (node (lf 29139004497941) (lf 12215001142) (lf 29139004497941) (lf 29139004497941)) (lf 16040452267) (lf 8560262138234951729288) (lf 61030076833871)) (node (node (lf 7969822190145161576596) (lf 123157382692916) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953542169) (lf 132505178595529) (lf 1040443)) (node (node (lf 106113677910169) (lf 126458199326806) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021045) (lf 15101239453) (lf 3211553))) (node (node (node (lf 9887797121271134814212) (lf 15704563818) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560118009301034123400) (lf 97926090784102505085681668) (lf 1117024664621465800)) (node (node (lf 7822230220957683957892) (lf 15436226662) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030849705) (lf 1053962173398221003) (lf 1080995317913796814)) (node (node (lf 981871590655615122) (lf 131953610063926) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297257) (lf 14295802005) (lf 69826371108926)) (node (node (lf 11476967587) (lf 136354475212896) (lf 11476967587) (lf 11476967587)) (lf 35738356244511) (lf 69825498701911) (lf 3309885))) (node (node (node (lf 9961593105864873607174) (lf 12080701492) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1417261) (lf 56630687883331) (lf 7584194667)) (node (node (lf 100615985504407) (lf 116558433779736) (lf 100615985504407) (lf 100615985504407)) (lf 270246767524872212) (lf 1941709) (lf 132507192074417)) (node (node (lf 1548445) (lf 109964048269376) (lf 1548445) (lf 1548445)) (lf 9150449853405299277976) (lf 123709622509721) (lf 3187075)) (node (node (lf 99517413531813) (lf 16644030584) (lf 99517413531813) (lf 99517413531813)) (lf 106115691372719) (lf 122610245099727) (lf 3342673))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 25841275035683) (lf 864796144299327646) (lf 1843297)) (node (node (lf 1433735) (lf 12886007872) (lf 1433735) (lf 1433735)) (lf 7315234853) (lf 118210990497987) (lf 7584194637)) (node (node (lf 7895918115861830975622) (lf 128653061865496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366241058964) (lf 5302214727) (lf 9445818464107210014928)) (node (node (lf 4228112407) (lf 126456722931776) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 119311307448473) (lf 3178761))) (node (node (node (lf 1122437) (lf 1106053) (lf 1122437) (lf 1122437)) (lf 127005875314855) (lf 141300197744817) (lf 7315431461)) (node (node (lf 1543675923) (lf 16912449543) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 128106595147973) (lf 1135037413930401964)) (node (node (lf 88520954929289) (lf 131952670539816) (lf 88520954929289) (lf 88520954929289)) (lf 35737953558581) (lf 1712209) (lf 16712016057)) (node (node (lf 53328528793629) (lf 117661971955796) (lf 53328528793629) (lf 53328528793629)) (lf 68723839311901) (lf 15101288661) (lf 3178773))) (node (node (node (lf 110512261243017) (lf 13422862408) (lf 110512261243017) (lf 110512261243017)) (lf 128104447402149) (lf 111063963566275) (lf 15503777959)) (node (node (lf 83418980732527781374738436) (lf 13422362641) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1450033) (lf 12175328519692063703115) (lf 69826438291503)) (node (node (lf 17044376608787) (lf 138550545711156) (lf 17044376608787) (lf 17044376608787)) (lf 35737953443865) (lf 132506252353737) (lf 2072701)) (node (node (lf 123708011454617) (lf 14362329174) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472885) (lf 1135030266031145164) (lf 3227941))) (node (node (node (lf 1679493) (lf 16912449541) (lf 1679493) (lf 1679493)) (lf 102816082665643) (lf 954873085387358340) (lf 495455339819909162)) (node (node (lf 47830836387863) (lf 16643981329) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607913) (lf 7315529805) (lf 62129856946257)) (node (node (lf 4093878293) (lf 109963645616186) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 6308945942) (lf 141304224686273)) (node (node (lf 2751766563) (lf 136354877866086) (lf 2751766563) (lf 2751766563)) (lf 69823350956079) (lf 69825364451415) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 1581121) (lf 53332622835744)) (node (node (lf 1695919) (lf 14228185172) (lf 1695919) (lf 1695919)) (lf 12684992683) (lf 127008023060679) (lf 110016824881924623630434348)) (node (node (lf 1253401) (lf 10201579544) (lf 1253401) (lf 1253401)) (lf 34638441930775) (lf 7449862223) (lf 9445818464106941382832)) (node (node (lf 10805829787) (lf 138551351017536) (lf 10805829787) (lf 10805829787)) (lf 103366643761306) (lf 136904298930329) (lf 3178765))) (node (node (node (lf 73735) (lf 10201636888) (lf 73735) (lf 73735)) (lf 8486322024707295297670) (lf 9445602264933595545776) (lf 7248314404)) (node (node (lf 10403111059) (lf 10200743953) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 128107668906183) (lf 69826572574827)) (node (node (lf 101715631349909) (lf 100067638165556) (lf 101715631349909) (lf 101715631349909)) (lf 35737953558569) (lf 53331750395977) (lf 1153058409375531192)) (node (node (lf 35736342732825) (lf 128657088397396) (lf 35736342732825) (lf 35736342732825)) (lf 95509714816837451367415836) (lf 14698586317) (lf 3162391))) (node (node (node (lf 237585) (lf 14362386518) (lf 237585) (lf 237585)) (lf 128105521160357) (lf 46734412128323) (lf 132506789404841)) (node (node (lf 117110136283283) (lf 14362001425) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446957) (lf 129207314784459) (lf 132507192090855)) (node (node (lf 102814874558611) (lf 109963377180726) (lf 102814874558611) (lf 102814874558611)) (lf 106115288719541) (lf 1744981) (lf 17249050813)) (node (node (lf 8265006124671624741008) (lf 131956025983066) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100905971869) (lf 1135030265628426396) (lf 3227943))) (node (node (node (lf 918828892453732484) (lf 1187847) (lf 918828892453732484) (lf 918828892453732484)) (lf 129205167038635) (lf 47833655337027) (lf 131407411765419)) (node (node (lf 47832446984211) (lf 1032209) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 1679563) (lf 62129789829200)) (node (node (lf 12684861595) (lf 123157785346106) (lf 12684861595) (lf 12684861595)) (lf 136902151184553) (lf 14967038151) (lf 141303956119745)) (node (node (lf 3020234789) (lf 136355146301546) (lf 3020234789) (lf 3020234789)) (lf 69823216672799) (lf 105784551419033653416149022) (lf 3227975)))) (node (node (node (node (lf 1597587) (lf 3162491) (lf 1597587) (lf 1597587)) (lf 56628540203047) (lf 292768064666533936) (lf 123710025179297)) (node (node (lf 270353) (lf 15033491552) (lf 270353) (lf 270353)) (lf 15906250925) (lf 8486430125394151096454) (lf 139104127639757)) (node (node (lf 18143619751945) (lf 105564391079976) (lf 18143619751945) (lf 18143619751945)) (lf 30790016876566) (lf 16040730831) (lf 2039991)) (node (node (lf 10671579287) (lf 119860189937736) (lf 10671579287) (lf 10671579287)) (lf 35738222026781) (lf 9150562459341049888920) (lf 3293453))) (node (node (node (lf 1122439) (lf 12080685108) (lf 1122439) (lf 1122439)) (lf 26940786663433) (lf 9445602263833815416992) (lf 7382818854)) (node (node (lf 46730922074131) (lf 12080021521) (lf 46730922074131) (lf 46730922074131)) (lf 16040468655) (lf 8560262142083443769540) (lf 69826572574799)) (node (node (lf 101715631349897) (lf 116560312827956) (lf 101715631349897) (lf 101715631349897)) (lf 66524279136297) (lf 101553901283135817486237712) (lf 1024059)) (node (node (lf 87045020344130017658339344) (lf 14228111444) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472891) (lf 16980336797) (lf 3162395))) (node (node (node (lf 368669) (lf 15435874309) (lf 368669) (lf 368669)) (lf 8560118009301034123428) (lf 5167980613) (lf 136905372803241)) (node (node (lf 117110136348821) (lf 15033171985) (lf 117110136348821) (lf 117110136348821)) (lf 97318524526761) (lf 129207314768067) (lf 132507192058031)) (node (node (lf 120409073901723) (lf 123157516910646) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719513) (lf 5704810516) (lf 8523735103)) (node (node (lf 2886000675) (lf 126458870415456) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 69825498701915) (lf 3211569))) (node (node (node (lf 385055) (lf 11274616839) (lf 385055) (lf 385055)) (lf 129205167022243) (lf 56630687899719) (lf 129758144315562)) (node (node (lf 87421443301523) (lf 100065759117336) (lf 87421443301523) (lf 87421443301523)) (lf 32989107363876) (lf 15906513101) (lf 132507192107241)) (node (node (lf 1319069) (lf 136351925076026) (lf 1319069) (lf 1319069)) (lf 9150449853405433594024) (lf 119311441764553) (lf 1157563658807279808)) (node (node (lf 95119098552483) (lf 138554572243056) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405495) (lf 123710025195679) (lf 3342667)))) (node (node (node (node (lf 73733) (lf 3309947) (lf 73733) (lf 73733)) (lf 100616656707747) (lf 106115691421881) (lf 17248821457)) (node (node (lf 1319057) (lf 15704580202) (lf 1319057) (lf 1319057)) (lf 8707709976289488486564) (lf 43985364631620) (lf 1135039063399416012)) (node (node (lf 252219172996677640) (lf 119858042454056) (lf 252219172996677640) (lf 252219172996677640)) (lf 12819292311) (lf 14966972615) (lf 136354878636214)) (node (node (lf 14966579351) (lf 131954818023496) (lf 14966579351) (lf 14966579351)) (lf 35738221977645) (lf 14967070875) (lf 3244303))) (node (node (node (lf 40134926082057) (lf 12483338298) (lf 40134926082057) (lf 40134926082057)) (lf 252227970163589128) (lf 40686628405315) (lf 15638257863)) (node (node (lf 46731190542357) (lf 12482723857) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 8560262142083443769480) (lf 61030076833839)) (node (node (lf 7969822186296669536392) (lf 126455917625396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023605) (lf 132506252353743) (lf 876635)) (node (node (lf 123705863954585) (lf 128657222615126) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021037) (lf 16980385997) (lf 3244321))) (node (node (node (lf 1286289) (lf 16107044869) (lf 1286289) (lf 1286289)) (lf 8560118009301034107016) (lf 112713432342723) (lf 1117024664621465768)) (node (node (lf 1237015) (lf 15704342545) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 1679437) (lf 1080995317913796782)) (node (node (lf 981886983952629915) (lf 136351656640566) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614297241) (lf 118761551593620) (lf 141304224751857)) (node (node (lf 11476983971) (lf 138553498501216) (lf 11476983971) (lf 11476983971)) (lf 69823350956091) (lf 53332690001951) (lf 3211583))) (node (node (node (lf 1302673) (lf 12214919222) (lf 1302673) (lf 1302673)) (lf 3288703013) (lf 56630687948871) (lf 8389501035)) (node (node (lf 118208171548823) (lf 117657945423896) (lf 118208171548823) (lf 118208171548823)) (lf 846777897163456660) (lf 1695823) (lf 141303419363537)) (node (node (lf 1302559) (lf 116561118134336) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 119311441666201) (lf 3195139)) (node (node (lf 774711505958748292) (lf 16912466044) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115691372703) (lf 122610245099679) (lf 3162463))))) (node (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (lf 30239321546787) (lf 864796144299262110) (lf 53332689952801)) (node (node (lf 1695879) (lf 13422362631) (lf 1695879) (lf 1695879)) (lf 7315365933) (lf 127007083520195) (lf 7584194605)) (node (node (lf 7896026202252887867526) (lf 131951596797976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 846777897163456660) (lf 6375989323) (lf 9445818464107210014896)) (node (node (lf 6375596055) (lf 128655746220096) (lf 6375596055) (lf 6375596055)) (lf 104466222637226) (lf 136903762026649) (lf 3211529))) (node (node (node (lf 1220741) (lf 1187845) (lf 1220741) (lf 1220741)) (lf 127005875298467) (lf 141300197744801) (lf 884804)) (node (node (lf 14295127719955) (lf 16912539772) (lf 14295127719955) (lf 14295127719955)) (lf 3154468903) (lf 119311039013063) (lf 1135039063399170220)) (node (node (lf 119307817394327) (lf 136350717116456) (lf 119307817394327) (lf 119307817394327)) (lf 31339772813353) (lf 53331750412365) (lf 16711884985)) (node (node (lf 35736342749209) (lf 119860995244116) (lf 35736342749209) (lf 35736342749209)) (lf 68723570810909) (lf 15101288653) (lf 3195157))) (node (node (node (lf 6198790635083801870468) (lf 14227767301) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101716705222823) (lf 1613893) (lf 1071984270166769830)) (node (node (lf 99516071190675) (lf 13422960712) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622121) (lf 113813212455107) (lf 110620845065368920025317422)) (node (node (lf 10404224882845128286226) (lf 12080627764) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023593) (lf 8265082710607389065360) (lf 8389500989)) (node (node (lf 7084274890716363292816) (lf 123159932829786) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472877) (lf 1008926177527169180) (lf 3309861))) (node (node (node (lf 1417373) (lf 16912523388) (lf 1417373) (lf 1417373)) (lf 129204361732267) (lf 954875284410613892) (lf 131407546245323)) (node (node (lf 47832447000599) (lf 16644186232) (lf 47832447000599) (lf 47832447000599)) (lf 7084346957107568115856) (lf 7315497029) (lf 62129856946225)) (node (node (lf 270233571774644244) (lf 116560715481146) (lf 270233571774644244) (lf 270233571774644244)) (lf 136901614280873) (lf 5839044630) (lf 141304224555201)) (node (node (lf 29140078338083) (lf 138553901154406) (lf 29140078338083) (lf 29140078338083)) (lf 69823350956063) (lf 52232909938719) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 30239724199971) (lf 35738356260897) (lf 53332622835744)) (node (node (lf 927837191354318982) (lf 14362001415) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218155) (lf 118211393151171) (lf 139104396091627)) (node (node (lf 18143619768341) (lf 98967321215016) (lf 18143619768341) (lf 18143619768341)) (lf 34638307581975) (lf 14027448523) (lf 9445818463007429755056)) (node (node (lf 10805829783) (lf 12885934144) (lf 10805829783) (lf 10805829783)) (lf 104466155389082) (lf 136903761928345) (lf 3195149))) (node (node (node (lf 188423) (lf 11274616837) (lf 188423) (lf 188423)) (lf 1384489) (lf 9445602264933595545760) (lf 1892455)) (node (node (lf 84672462880915) (lf 10201735192) (lf 84672462880915) (lf 84672462880915)) (lf 11879702699) (lf 128107132035269) (lf 69826572574823)) (node (node (lf 119307817394325) (lf 102266661453876) (lf 119307817394325) (lf 119307817394325)) (lf 35737953558553) (lf 62128917192781) (lf 1040509)) (node (node (lf 53328528777241) (lf 131955623329876) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187765) (lf 16980336853) (lf 3211543))) (node (node (node (lf 368657) (lf 14630469637) (lf 368657) (lf 368657)) (lf 101716705222793) (lf 5167947843) (lf 136904835915977)) (node (node (lf 99516339658901) (lf 14362484822) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446953) (lf 120410416439491) (lf 132507192090831)) (node (node (lf 120407060603027) (lf 116560447045686) (lf 120407060603027) (lf 120407060603027)) (lf 101717107974313) (lf 696388) (lf 16980484285)) (node (node (lf 8265006124671490523280) (lf 136354072559706) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 7084401006900703232156) (lf 1826911) (lf 3309863))) (node (node (node (lf 253969) (lf 1105937) (lf 253969) (lf 253969)) (lf 102816082649251) (lf 56629748359235) (lf 130857723322570)) (node (node (lf 47832447049751) (lf 1187966) (lf 47832447049751) (lf 47832447049751)) (lf 33538930286629) (lf 15906480331) (lf 62129789829168)) (node (node (lf 1286299) (lf 126456320278586) (lf 1286299) (lf 1286299)) (lf 136902151184537) (lf 122609976533143) (lf 141303419248833)) (node (node (lf 3557105701) (lf 138554169589866) (lf 3557105701) (lf 3557105701)) (lf 96111964126363120197550110) (lf 105785658223678075989245982) (lf 3342663)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 88858040197222780681601030) (lf 292768064666533920) (lf 123710025113761)) (node (node (lf 401425) (lf 15435874311) (lf 401425) (lf 401425)) (lf 12684992677) (lf 8486466157489772093574) (lf 139104127639725)) (node (node (lf 252219172996694036) (lf 109962437656616) (lf 252219172996694036) (lf 252219172996694036)) (lf 279253966913847318) (lf 13893198023) (lf 1892567)) (node (node (lf 12819095707) (lf 123158724870216) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 1794139) (lf 3326221))) (node (node (node (lf 1237127) (lf 12214255621) (lf 1237127) (lf 1237127)) (lf 26940786647049) (lf 1597507) (lf 6912786470)) (node (node (lf 46731190509587) (lf 12080783412) (lf 46731190509587) (lf 46731190509587)) (lf 11745452199) (lf 7969930299079227113608) (lf 69826572574767)) (node (node (lf 6789122479188201341064) (lf 117659824472116) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 114912858317001) (lf 1040491)) (node (node (lf 87046200935750735069642768) (lf 119861129461846) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399665325) (lf 15101239501) (lf 3277083))) (node (node (node (lf 630813) (lf 15436128358) (lf 630813) (lf 630813)) (lf 8560081976655523119240) (lf 5704851525) (lf 132506789159081)) (node (node (lf 6641530511650192507012) (lf 15033573472) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751783085) (lf 981897982156300482) (lf 131407411994831)) (node (node (lf 120409073868947) (lf 126456051843126) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184567) (lf 14564368581) (lf 8523604031)) (node (node (lf 23092294615075) (lf 128657893703776) (lf 23092294615075) (lf 23092294615075)) (lf 35738356244535) (lf 53332690034719) (lf 3309873))) (node (node (node (lf 647199) (lf 11275395112) (lf 647199) (lf 647199)) (lf 837765199746654370) (lf 47834057990211) (lf 130857655943338)) (node (node (lf 100615582834835) (lf 102264782405656) (lf 100615582834835) (lf 100615582834835)) (lf 32989107363860) (lf 1679557) (lf 132507192107185)) (node (node (lf 12684861589) (lf 138550948364346) (lf 12684861589) (lf 12684861589)) (lf 9150449853405433594008) (lf 119311441764505) (lf 1157561459784024256)) (node (node (lf 99517145063587) (lf 16107159664) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405487) (lf 123710025162959) (lf 3178833)))) (node (node (node (node (lf 172037) (lf 3342715) (lf 172037) (lf 172037)) (lf 127004935774371) (lf 141300197744829) (lf 123709622460577)) (node (node (lf 1450129) (lf 16107044871) (lf 1450129) (lf 1450129)) (lf 1433647) (lf 40136872591368) (lf 1135039063399415980)) (node (node (lf 88520954929301) (lf 123156577386536) (lf 88520954929301) (lf 88520954929301)) (lf 12282290327) (lf 16040714439) (lf 2039929)) (node (node (lf 14966841503) (lf 136352864600136) (lf 14966841503) (lf 14966841503)) (lf 35738221977629) (lf 14698504347) (lf 3260687))) (node (node (node (lf 79790579942186610048679940) (lf 12885426181) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 252227970163572744) (lf 13356277955) (lf 128108608413863)) (node (node (lf 46732801155093) (lf 12483436602) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 8560262142083443753096) (lf 69826438324303)) (node (node (lf 7969822190145161576584) (lf 128654940913716) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638497305) (lf 123709085556937) (lf 876603)) (node (node (lf 123708011454623) (lf 131955757547606) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021021) (lf 16980385949) (lf 3277089))) (node (node (node (lf 1679505) (lf 16107217008) (lf 1679505) (lf 1679505)) (lf 25841543503907) (lf 117111478853827) (lf 1117020816129196200)) (node (node (lf 30238247673875) (lf 15704662122) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766697) (lf 5167996997) (lf 1080995317645164718)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 106115288703145) (lf 1761367) (lf 141304224751841)) (node (node (lf 93469629776035) (lf 15033417824) (lf 93469629776035) (lf 93469629776035)) (lf 35738356211759) (lf 69825498701903) (lf 3277119))) (node (node (node (lf 1433745) (lf 12482723847) (lf 1433745) (lf 1433745)) (lf 4094042157) (lf 98530627489893313900199942) (lf 7315742797)) (node (node (lf 118209782161559) (lf 119856968712216) (lf 118209782161559) (lf 118209782161559)) (lf 103366442524836) (lf 5436465223) (lf 141303419347177)) (node (node (lf 2214846487) (lf 117660629778496) (lf 2214846487) (lf 2214846487)) (lf 4228358203) (lf 136904298930389) (lf 3219847)) (node (lf 810740302977712260) (lf 105015911309487) (lf 1008928926708908190) (lf 3277151))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27fe19583311261 0x27fc4a5833d1259 0x280e19182ff1403 0x1572502c33d1295) (w 0xd6409f4a0781a6 0x282e220866e9413 0x1e6a506c79b00f5 0x1403d877d1036)) (q (w 0x28461098215141f 0x120c509c4cf0889 0x285e1d78388942b 0x286634b869500d9) (w 0x1fda50dc28f070d 0x11ac2224a1d902e 0x1e62510c563143f 0x7843144a1d943a))) (q (q (w 0x1de440b878c9447 0x289e0028a2580b6 0x12514c4d50ce9 0x1aac31a4a2b8ef2) (w 0x1dfe3bf878e945b 0x1e6e3cd8a2f80b6 0x271c1de84cd00d9 0x214c397873913ba)) (q (w 0x7840ef4a3191ae 0x1ce44ef4a338406 0x54450c4a35938e 0x1cbc39c89dd138e) (w 0x23c28d89df0cea 0x235c44a88530582 0x135451a4a37832e 0x28ee0b7815a9473)))) (q (q (q (w 0xa6451ec2bd03bd 0x544269806d011e 0x13bc51c80191476 0x65c51b86710cee) (w 0x214c44a88d7070e 0x277450c86709473 0x271c1c38733146e 0x214c51c8157029a)) (q (w 0x13bc0364a3791ae 0x13be33886770536 0x28c44ee8a190ce9 0x28dc0b689df0e5e) (w 0xe3251bc8d710a6 0x28e633a8a19077e 0x1cbc4ee83bf1461 0x1cbc4ee8a39071a))) (q (q (w 0x277c51b88d710a6 0x140f88a249463 0x16cc2da806c944b 0x277c39789dd146f) (w 0x9b451a88d710a6 0x13ec3374a319462 0x28fe10683109473 0xc4a520c4570a9d)) (q (w 0xfe41c44a4381ce 0x291e0bd8388948b 0x1542524c72f13bd 0xe142d14a4b8162) (w 0x3bc0768a10949b 0x275c39b89de949f 0x18d2518ca3114a3 0x7841824a53841a))))) (q (q (q (q (w 0x295e13a867694ab 0xbe252cc4570c55 0xf1421a4a5b864e 0x297e40987ec94bb) (w 0x14343194a618f3a 0xbe2531c47d0ac6 0x20cc532c021003e 0x1f3640987cc94cf)) (q (w 0x29a601180210c55 0x1b2535c4730c65 0x13542d14a6d878e 0x29c6172843494df) (w 0x29ce011801f0aa5 0x29d62fd84d30b45 0x10ca53bc3bb0711 0x131c2224a7985ca))) (q (q (w 0x29ee3418628898f 0x105a53ec3b50711 0x205c3da4a7f8722 0x2a0634d806c8f6b) (w 0x23a541c46b0c65 0x1abc31a4a85857a 0x2a2623a8636950f 0x2a02545c6af0c65)) (q (w 0x1a643874a818d32 0x2a3e2ef875a951b 0x2a4629885cf0c1d 0x168a549c3f5085d) (w 0x1ba43074a9582ae 0x1e0c3d146e98832 0x1e8e401878380f6 0x1ff254bc3af05fd)))) (q (q (q (w 0xd7c53847fd902e 0x2a662ad830494e3 0x1f7a54dc4750c65 0xfbc3efc79f101e) (w 0xa5c1814a9d80f6 0x2a861018310953f 0x962551c5d10c15 0xcac5324aa58436)) (q (w 0x2a9e172842c94cb 0xc02554c1751501 0x162c3114aab878a 0xdac0e2813e955b) (w 0x146c287870c955f 0x1d441e38a369563 0x2acc34d8a369567 0x2ade27b8466956b))) (q (q (w 0x13ec03685bf0d49 0x29b61e48a6c9573 0x2aee3a885c31501 0x1d9455d85c114d9) (w 0x11042758466957b 0x1fc640b87f0957f 0xbda560c4570c4d 0x11d42b14ac3817e)) (q (w 0x1dee3bd8a2a958b 0x23ba515c0bf0aa1 0x7bc52c4ac78e6e 0x1e363c6805a9593) (w 0x22ea565c67b1581 0xe4c17a4acd949e 0x80c31a4acf867a 0x22ea569c6a915a3)))))) (q (q (q (q (q (w 0xe4c20b4ad58e36 0x2b6605f855295af 0x2b6e0d583e10831 0x2b761f080ef0625) (w 0xc5256fc5310dd9 0x9f420d4ae181ce 0x39c2b34ae38506 0x2b9e2ed88ee95cb)) (q (w 0x6c43cdc79b00f5 0x17741f0818a95d3 0x5160d880ed028a 0x18420c5c81b0ef9) (w 0x2bae298877d8366 0x2bb60d680bb022d 0xc0a577c67b0c4d 0x11643134af18162))) (q (q (w 0xc4a33fc67f15e7 0x2c42a94af587ae 0x2be6106863695ef 0x2bd257dc6250a9d) (w 0x8cc08c4afd81ce 0x2c0622a862695ff 0x18d2581c34d0869 0xed445f4b058d72)) (q (w 0xf541f48b078862 0x2c2e29886f29613 0x237a586c4d90b45 0x1aa43194ac7958e) (w 0x2c462e88608961f 0x1bba589c39105e9 0x39c2b24b15859e 0x2c662e78564962f)))) (q (q (q (w 0xbe258dc1b30c15 0x11ac25b4b1d83de 0x2c860f7862a963f 0x23aa591c7151175) (w 0x180c2d48b258e5e 0x23ba593c8ef0c02 0x8344594b298e5e 0x2cb623585629657)) (q (w 0x2c9a597c2130c69 0x172a593c08100fa 0x17c02e85cd0be2 0x297446145cb964e) (w 0x27c04e83230662 0x3fc1aa813e9663 0x2cd634786e09667 0x234a59bc1ef05e9))) (q (q (w 0x23bc59385f10e72 0x2cee29886089673 0x1ea59ec0bf05f1 0x10e423f8a6194c2) (w 0x18d431982a907da 0x1c5c46d86af0eb6 0x2442a786090a56 0x2cfe59d855f10da)) (q (w 0x239a5a0c6790c4d 0x173c59f4b438e26 0x22fa59fc8ef1196 0x2cfc56a4b458e76) (w 0x2cfe5938b3911ae 0x27c386874b0e11 0xe2445f4b478142 0x2d263ad873b07aa))))) (q (q (q (q (w 0x2d1c354870f0e9a 0x2d2e34780a1013e 0x2d2c34786f90cdd 0x1d6c1f18ad49697) (w 0x284347870b0d52 0x1cec5834ad5813e 0x27c04e875b07aa 0x1aa456a8b079186)) (q (w 0x28404f8b4b0e16 0x2cfc4718ac70d1e 0x2ce42e3859b0b3a 0x173c02f805d11de) (w 0x18a22e5c5cb164e 0x111c2ae4ad583de 0x2ce61bc8302964f 0x2c9a59fc0cd0609))) (q (q (w 0x11ac5874b278162 0x2d2e33c8750961f 0x19725a6c6ab0c65 0x16e42ff4b4f891a) (w 0x172c040807d0b5e 0xc522e5c8ef164a 0x3742b24b51841a 0x2d56341874896a7)) (q (w 0x189a5abca230609 0x3741894b598d06 0x2d7633d862896b7 0x2c325afc4b7118d) (w 0x18aa586c01502ae 0x17442b24b6183c2 0x234c39c88ee96c7 0x2d9e06e813696cb)))) (q (q (q (w 0x22da3cec79d00f5 0xe443a84b319662 0x27c04e8b0896d3 0x2d1c59a870e9613) (w 0x28404f807f0102 0x1c2c34788de966b 0x28404f86a90d72 0x40c0568388968f)) (q (w 0x5025b5c07d10e2 0xcdc4578b6d9496 0x2dbe04e809b0646 0x2dac1b58b2b0629) (w 0x22fc46183b50856 0xc4c1ea83e907c6 0x22ec38b88db16de 0x16bc465809f013a))) (q (q (w 0x2cae06e88ef16ca 0x12725b5ca8b11b5 0x2dc62988b6f88ae 0x2daa595c71b1655) (w 0x2cac2b8846b0e2e 0xe22595c5cb11de 0x23aa5b5c66f0b3e 0x2cae5958b299652)) (q (w 0x2b025b9c36b0855 0x15e44638b758d06 0x17402f88eb0b9a 0x2daa02ec8cb1656) (w 0x230c58483b50e96 0xf541f483e3117e 0xc8c09b405f96ca 0x29405a8313115e))))))) (q (q (q (q (q (q (w 0x154421c80b11422 0x177c31986350a9e 0x237c02f875b0bc2 0x1b7c47786af0e6e) (w 0x22ec38b856b11b6 0x1742d488d70e36 0x1fc41380811196 0x21b404e809b0122)) (q (w 0x17659586e316ca 0x2d9402e85af1651 0xc4c1958b3080bb 0x22dc3b28a5c80bf) (w 0xc8c198832b1186 0x2842475c09f013a 0x15442a78439014a 0x17842ef86330c6a))) (q (q (w 0x17e5a3805f0eb6 0x24441387651612 0x16bc46588db10da 0x23bc5b285a911ae) (w 0x244413805e94bb 0x16bc46588db10da 0xf8c5b285a911ae 0x17e4778a5d1186)) (q (w 0x55c13a84370031 0x2941c483871422 0x177c2a88311117e 0x209c3ad873b0bc2) (w 0x21b4048882b10e2 0x167c1c48b44886f 0x2d9421b86a90cde 0x1a3c02f874d0626)))) (q (q (q (w 0x10241f1873711be 0x22ec4758a5d1186 0x232c38b871b11b6 0x1f42d485af11ae) (w 0x1744718b6500fe 0x2d0c59488cf11de 0x11d45af405d919e 0x17e050809b08d6)) (q (w 0x231a03ec2030c6d 0x2cd42ed8653158a 0x235c38888db11de 0x2ca43ae805d0b52) (w 0x43c2a8443796ca 0x1d6c1f18b22917f 0x235c2ed88e30d5e 0x2d9447784370b52))) (q (q (w 0x17438888db1652 0x235c02e85db160e 0x1abc5b28b290b52 0x236c21b88e311de) (w 0x167c33748cf8e22 0x235c02e85db1692 0x1abc5b28b290b52 0x1c4446d843711c6)) (q (w 0x1b7c467874d0e96 0x2b1c03f808111de 0x1fe3888b29086e 0x2dba040c6870c51) (w 0x233e298843788ea 0x153c223805f0ac5 0x17e46588ef0bb6 0xdac45d8a5d0cb9))))) (q (q (q (q (w 0x1544058813706aa 0x159422380dd0972 0x26c47785db0a9e 0x18bc46580a1013a) (w 0x235c02f85910b26 0x1742af85a911ce 0x237e5b285af00fe 0x8240f4825f03ad)) (q (w 0x1403d805b0186 0x1de43cc878f0f4e 0x1fdc3fc88171036 0x1b8c32b85351166) (w 0x126c4368091104e 0xd64566863484bf 0x97c471865d0d5e 0x2940d581b1026e))) (q (q (w 0x1594304860b01ba 0x26c04888270bb6 0x434317886d013a 0x23bc058847b08fa) (w 0x111c22c84b90aa2 0x26c46f88c30a9e 0x16442c988cb0142 0x157c2d488d700be)) (q (w 0x11ac5b285af00fe 0x203c3d9425f80ba 0x177403d80f10f3e 0x158c1558a4f014a) (w 0x18cc53186370ace 0x97c2a784510aa2 0x209c02f8593021a 0x16a446b886d0122)))) (q (q (q (w 0x16bc465855f00fe 0xbd202fc05d16ca 0x1de60f5825f873a 0x1ef402d80c3036a) (w 0x206c409878f0f4e 0xc8c3f587ed1166 0x12e409b84810ca2 0x29427f817f02c2)) (q (w 0x1824305846b01ba 0x24441385630aca 0x21b4050809d0136 0x2c4463810d11b6) (w 0x115c228855115ce 0x235c2a7844708b2 0x2d942d788cb0b52 0x18f425f409180ba))) (q (q (w 0x115c2c988c7096e 0x26c2a78091088e 0x16bc465855f0142 0x2d942d488db00ba) (w 0x176592805f00fe 0x157202fc8170f31 0x269a03fc0270056 0x2a12048c9670e82)) (q (w 0x13d42a3463d8072 0xbfc0bb80d88f1f 0x13fc2b147998606 0x209e2ec860f0fdb) (w 0x21b62de85bf00d9 0x22ce2e185c100d9 0x100e20280890805 0x101603480670d41)))))) (q (q (q (q (q (w 0x26cc461c72f1369 0x236e1188628918f 0x1f4c3f4c8170fd1 0x1f4a471c47f11bf) (w 0x239e168807b00be 0x1a7634e806b0d3d 0x1a7e03d805f0f09 0xe3c1c3816d09dd)) (q (w 0x23ae39789b282db 0x111252ec5db0ac9 0x1ce44d34a8589a2 0x7841628252958f) (w 0x149425b4acd8dde 0x722583c44715cf 0x2b9a584c18d02d2 0x9b451b4ae788d6))) (q (q (w 0x1cdc39c89ad134e 0xed41c388cb1092 0x2c8e4da88c31366 0xe1a592c1e105e9) (w 0x28dc5634b2984ea 0x14d450e807a9657 0x1ec3ef83f0943b 0xc521f8c6b10d66)) (q (w 0xa2c1c34b318406 0x2d0e07388fa966b 0x2d16022858f027d 0x182a5a3c1dd070d) (w 0x11409b4b498346 0x2d960ed820096bf 0x2dae32c858f0e59 0xbda5bbc3b50ea1)))) (q (q (q (w 0x238a5bcc3910162 0x7c421c82d10a56 0x18a431386ef0dda 0x2dee139838691c7) (w 0x2df615182a10621 0x2a1c10a88e31515 0x1f9e40987e691c7 0x2dfe02d845b0f22)) (q (w 0xb4402d877f0fa9 0x62e0c580048eff 0x1c323efc7df00f5 0x1c3a27ac70709ea) (w 0x20043ca4b818c3e 0x176c59d479580b6 0x2ec1d382f69707 0x2e1e2ed8b16970b))) (q (q (w 0x2e2615682ab0621 0x19ba5c5c6310621 0x14943074b8d899a 0x2e461478278971f) (w 0xe1a02fc05f00f5 0x28643a84b9384da 0x1a44349806c972b 0x2aa65548750972f)) (q (w 0xe225ccc7371359 0x5bc1c44b9b8332 0x2e7e0228140973b 0x239a5d0c3291485) (w 0xa0410a88e78bc2 0x1bc43768a870eb6 0x19ba5d1c6af0a62 0x28625d2c4d30dae))))) (q (q (q (q (w 0xb144d6843502ea 0x232c42486ef0e6e 0x1c1c28a870e974f 0x2eae0e084349753) (w 0x28425d6c68f0ea1 0x2862508c18701be 0x1b5c269866f0b6a 0x1cdc39c89ad134e)) (q (w 0x1d6a5d7c8cb1092 0x1abc38989a50bb6 0x26d41ea87111356 0x269a5d8c9af1646) (w 0x1cbc39c89b30b52 0x2ec64da8bb11352 0x2ece1da8aa90869 0x2ec4172876b11d6))) (q (q (w 0x26d4465884906da 0x232c4248b2a9763 0x2ed629b84b69657 0x108454b81fb1655) (w 0x19d25dbcb23136a 0x269c1368bb989a6 0x19e439c8b2b135a 0x2edc49a88e30e6e)) (q (w 0x1c74357855f1746 0x8bc464888b1356 0x23c27e83d5081a 0x223446583f707f2) (w 0x26bc1fa894f136a 0x2c8c5d886050ee2 0x23c3028771175e 0x223446583f707f2)))) (q (q (q (w 0x238e5d88b23136a 0x238c4d48767118d 0x26ac3578ba691c7 0x1d445d78679135e) (w 0x23c46189b3076a 0x223446583f707f2 0x2cae4718b23136a 0x1d6c18984391421)) (q (w 0x1abc3138a8b150e 0x2324423888b1356 0x2692445c9af09fa 0x19e444587171486) (w 0x23ec46189b30ea2 0x2cac191836b083a 0xfe404783d511c6 0x26d444688cb07ee))) (q (q (w 0x107659183f5129e 0x2eca445c045027d 0x230c4d988e38eca 0x107417288cb1092) (w 0x26cc55a8ac69423 0x107450884211186 0x2c8c4da88cb1092 0x6cc19d8416883b)) (q (w 0x232e14482ea9187 0x28460fb81fb04f1 0x2c2255fc02b157d 0xa40ff4b09813a) (w 0x7f601481fc83ff 0x11a2100c0290401 0xac23144698056 0x119e015846688c7)))))))) (q (q (q (q (q (q (q (w 0x8b2114c0390451 0x2740e5422d8072 0xbae04f82ea8397 0x8aa085c0370215) (w 0xdc083422b8072 0x42601b8108820f 0x40a082c0370209 0x2740e44103806e)) (q (w 0x12601a80488393 0x11a0e7c09d039d 0x2740e64047806a 0x71e04e81c6839b) (w 0xba2173c09f05cd 0x9c06d42e9813e 0x36601380d881b7 0x152206bc02701ad))) (q (q (w 0x2842a345498142 0x152e050854a8a8f 0x1192025c0350095 0xec24a44658056) (w 0x125e01d8496892b 0x2ada24cc03b0931 0x2843c74ab78056 0x27e04f88ca8143)) (q (w 0x2dda3c7c363152d 0xa2c5b248cb8ec2 0x30e00f80c29647 0x14d2021c01d0085) (w 0x7401f45358132 0x7600e8040807f 0x116a020c0990a65 0xcc240445b8046)))) (q (q (q (w 0x11fe019847e8903 0x86210bc031042d 0xbc07842198062 0x7ce01081f281e3) (w 0x312168c09705a1 0x2540db40c5803e 0x6d604a81b4836f 0x3ca169c09705a5)) (q (w 0xdc45a240f3805e 0x2cae1b88b6a8a67 0x2bb25a2c6ab1535 0x1d9455a4aed8676) (w 0x27604e8aa8956b 0xfc2527c02f149d 0x1e0400243f18d5e 0x1e063c9805a800b))) (q (q (w 0x16a3c8c79100b5 0x1e7c03d405b8f2e 0x1ee3d0807a8f27 0x1d0a3cbc81d0e85) (w 0x20543a1479f903e 0x1d0e40c87428f43 0x1f223d6c8170f59 0x205c3d047c9902e)) (q (w 0x1e9e40d87a68f43 0x1fca3e1c81b0f85 0x206c40347f39036 0x1d0e40d8742900f) (w 0x1ea23c4c8130f11 0x204c3d847a99026 0x1f1640987c48f63 0x1e2a002c8130009))))) (q (q (q (q (w 0x203c3c0478b901e 0x1e4e40787928f03 0x16a03dc80100f5 0xdc00c405b8fc6) (w 0x21e0438018806f 0x623f1c8210031 0xe400c4035806a 0xee01d80188073)) (q (w 0x62041c0830031 0x21bc00c4085810a 0x203e43880189003 0x62409c8930031) (w 0x21dc00c48159102 0x206644c8018902f 0x6240dc8730031 0x222400c481d90f6))) (q (q (w 0x208644e8018903f 0x62437c8ab0031 0x225400c48719146 0x21de453801890e7) (w 0x6243dc87d0031 0x223400c487d910a 0x221644880189103 0x23a00cc8a10031)) (q (w 0x3c047400d801a 0x46008808e801f 0x10a047c825011d 0xb401f4043805a) (w 0x76016801c807f 0xfa016c0930085 0x24c00e403f8126 0x10e0128048803b)))) (q (q (q (w 0x12a023c025008d 0xabc04f4049804a 0x27e0148b228097 0xd23f1c01b0fc5) (w 0x20a44004035804a 0x203e415880e9003 0x29f2047c82b011d 0x2144409482587ea)) (q (w 0x205641e88149027 0x206240bc831102d 0x20b440d481990ae 0x207641a881c9037) (w 0x208240fc845103d 0x21ac437482190b6 0x214643188709057 0x21da42dc85310e5))) (q (q (w 0x20e443d486790ce 0x21c6420887c90df 0x2212439c8491101 0x217c00c4877909a) (w 0x21ee0f686288033 0x21f61eb832d147d 0x22060d983450835 0x2216337828f0ced)) (q (w 0x2cda444c4d50889 0xa5c0fe488d8672 0x334448c3030602 0x16c4442806c9127) (w 0x221435348958b36 0x4c44948998cde 0x2276069813a9127 0x2252450c2890ce1)))))) (q (q (q (q (q (w 0x254a2e5c5cb0b5a 0x12244ac8ff01ce 0x1cbc4bc40498136 0x19ba451c7350137) (w 0x180237fc6f90dfe 0xc0a453c0870106 0x2582455c029004e 0x29f649589e915f2)) (q (w 0x2aa6341867d13d5 0x27c2591c67d0c4d 0x2dae3138b658cfa 0x2dde1ee83e91295) (w 0x11125d1c19d0211 0x25c25d3c51d0a32 0x9da5d7c7350e62 0x23428c8677110a))) (q (q (w 0x2ec65cb866e8a33 0x2ece13a8b970ce1 0x2ede19b833511e1 0x2edc488834b11e9) (w 0x3541e18300976f 0x14bc295879a9777 0x2efe13a816c977b 0x2f061eb83970829)) (q (w 0x144e289851d0979 0x274a5e1c2670ce5 0x2f164ef89c50ba2 0x2f1e2ea85db136d) (w 0x2f1c4e385e51371 0x1ce44b54bc5978a 0xe4c4464bc78e76 0x243c19589109793)))) (q (q (q (w 0xcd41a0892c9797 0xd044984bcb9796 0xcf44874bcd922a 0x153a5e6cbcd068e) (w 0x1e043df4bcf88b2 0x1e725e9c1b517a3 0x1d044e947b18f62 0x21ea5ebc73b17ab)) (q (w 0x3c4094bd98d02 0x234e4698011001a 0x170450c8a6d0ea1 0x2543074bdb8b86) (w 0x2f6c4c74bdd8132 0x2f7e43588ef13e2 0x28fa5f0c2cf1615 0xdbc3964be3864e))) (q (q (w 0x2f9e16786f097cb 0x1f92582c20d1609 0x7ac17a4be98fd2 0xb3c20a41eb8732) (w 0x2fae29686088733 0x283a3f2c05f0fc9 0x18425f6c20b0412 0x2c9c17c4bef836a)) (q (w 0x2fc60f78b278c56 0x2fce46c88970f35 0x202e346805b1015 0x7aa5fac6791615) (w 0x7bc31641eb8682 0x1a1429786ec97ef 0x2fee01e84a297f3 0x2ff6008800d0071))))) (q (q (q (q (w 0xe6c5ffc0c105ed 0x30060d584168737 0x2132601c26b0ce1 0x1abc4c24c058e26) (w 0x2e243d880f2980f 0x11342a747b18626 0x302605c8550889b 0x1e743c6844d000a)) (q (w 0xaac11c4c0b80be 0x25c11f4c0d854a 0xf5c4b04c0f8126 0xe4c4614c11931e) (w 0x30565e4898e9827 0x305e2da8a191565 0x82460cc01d0475 0x1e343c8877b0f12))) (q (q (w 0x271260dc0c10172 0xe4c59b4c1d8e26 0x21ac4778c17131e 0x21ac60b898f0672) (w 0x1cfc4f8892b11de 0x1e3260fcbd70e76 0x17c3ce8005089a 0x308e39d89fc9843)) (q (w 0x11340c54c1f983e 0x309605e80b50f1a 0x309e02f8a0d0aa2 0x11443c680b70315) (w 0x28342a8854f08b2 0x1ab44a04c2980be 0x1abc49e4c2b927e 0x11643cd4c2d9282)))) (q (q (q (w 0x30c639d8946985f 0x142c2b14c1f983e 0x30d60da88269867 0x307e60f837d1145) (w 0x6d261bc0ff0279 0x14a43074c398f7e 0x30f605285649877 0x2142532ca65106d)) (q (w 0x3c40b4c3f801e 0x6242ec8a0c9883 0x14a423884a09887 0x44007881c8943) (w 0x128a294c8b7001a 0x6cc20b48b788a6 0x151a1cbc397188b 0x13943cd4c4789d2))) (q (q (w 0x312e345887a9893 0xe6a5f7cbbd17dd 0x1d944ad4c4d8682 0xa041684c4f9296) (w 0x314629886ed0de2 0x35e0b580ab01ad 0x314e0da87930f7d 0x304a62ac03d093d)) (q (w 0x14bc5e84c1387ba 0x182c304817f036a 0x315e060855097a3 0x129621f84a508c5) (w 0x2a1a62cc6870ddd 0x2a2c4f34c5b8406 0x4fc0b881ca98bb 0x1c544ab4c5f827a))))))) (q (q (q (q (q (q (w 0x2645de4c618e22 0x318e38d88cc977b 0x3ca632c0b10279 0x16bc5eb4c67814a) (w 0x31ae39d89fd18d3 0x1842636c1b10c15 0x2fbc637c6090306 0x75c11f82050dd6)) (q (w 0x1e2400287bf003a 0x11444fb87910f02 0x18a4315876509ce 0x263c05f80b914b2) (w 0x2cdc5e482f90702 0x26d40f58c4d03de 0x307c4fd834118d6 0x23b4454886913be))) (q (q (w 0x7ae39d89fd1256 0x3052102c7890f21 0x27f40f5892b0ec2 0xdf4451873b183e) (w 0x1104275846283d7 0x2f2610486348f7f 0xd161a281b30831 0xc820f5c1eb1861)) (q (w 0x1a145fb4bef884e 0x16c3fd4bf788b2 0x159a60fc041182b 0x21b2017c033005e) (w 0x2cca626cb95078e 0x2122599c1c50af6 0x7bc6074c6b8b72 0x26404b86f098e3)))) (q (q (q (w 0x31362df8c4c98e7 0x17b263ac7f70081 0xcec56145ed8f46 0x2b0e05c80048f47) (w 0x31de2dc85a513a1 0x231263cc2e30e15 0x31ee04c80930946 0xda63ec1c50281)) (q (w 0xbda63fc00f0022 0xaa418a4c818166 0x6245064c838626 0x2a5a643c509190b) (w 0x28bc6434c8986c2 0x7a45124c8b8066 0x3c006885a944b 0x28c44b648d791ae))) (q (q (w 0x320c1f0805e991b 0xae45c84c8f8626 0x98a5c8c389071a 0x26d20eac2a703aa) (w 0x98e05880bf0aba 0xa9e1c4828d071d 0x263c1b681ef1255 0xc8c17c82f70742)) (q (w 0xe3c14683d29923 0x32444fe4c938712 0x3246393890d04c6 0x35c64ac28f0719) (w 0x26d264bc55d1166 0x1d4464b8c999456 0x23bc43582f70722 0x25e4486826305da))))) (q (q (q (q (w 0x98e48680e715ea 0x325e33c8ad51255 0xdb41b88263131d 0x271439187270646) (w 0x98e38a89610e26 0x2c4c3a84c97992e 0x1c8c1918c971627 0x98e131892b03de)) (q (w 0x325e0f783a105e9 0xdc41b7892b131e 0xc8c13189fd1922 0x3246590892a84c7) (w 0x263c1d0832305e9 0x1ccc2624c9b93fa 0x11ec2b4843d0a0e 0x16c3c887f5000a))) (q (q (w 0x21a43a4867d0d12 0x2cc07388ed1152 0x7c40f483a10176 0x141e21f84988177) (w 0x12f22b4c47515c9 0x2ec17b4c9d8a8a 0x263c48683a11936 0xc8c648836d06e2)) (q (w 0x1c444f48713138a 0x98c223871512c2 0xef445940bb93fa 0x327e39e89f09937) (w 0x326c3a888b30d2e 0x16bc4e98bd712f2 0x26d264dc8ef10d6 0x1c8c2238c9b15b2)))) (q (q (q (w 0x324205dc0bb04c6 0x2ec4868371088e 0xf3403640bb84c6 0x11f450742638796) (w 0x194c25f4c9b88f6 0x1a403386a49943 0x329606983009947 0x7c43144ca786d2)) (q (w 0x1a2c1d187489953 0x32ae39d883c8747 0x21aa41ec7351079 0x11445134cad8e5e) (w 0x32c60608caf88b2 0x32ce60481f103d2 0x1abc5294cb58a9e 0x32e639c8812996f))) (q (q (w 0x1a3c3374cbb8b5e 0x9c0128c36997b 0x12560458494986f 0xbaa65fc20d0471) (w 0xa412c825d0562 0x219a660c063004a 0x32ac4354cc38e5e 0x331e2b2884c998b)) (q (w 0x4da664c2e504b9 0xe2a665c0dd0346 0x33220ccc19f0332 0x1842664c0250052) (w 0x18942aa4ccd835e 0xf8c1884ccf85f2 0x334e399881299a3 0x97a66ac2730ce1)))))) (q (q (q (q (q (w 0x1ccc433425f83e2 0x8841fd832099af 0xb245c486ee99b3 0x33760b2855099b7) (w 0x105c66fc1610aa1 0x138c2a74ce199ba 0x3396515881c99c7 0x339e20c81630829)) (q (w 0x33a635a85e90eb5 0x331a547c6b5151d 0xc12663c0dd01fe 0x33ae0138029078a) (w 0x462676c3b5070d 0x1f641d44cef805a 0x83457043a98f02 0x33ce077856499e3))) (q (q (w 0x31f267ac47d0c65 0x42a63ec027004a 0x1c4c0a0813d0376 0x9c012800706de) (w 0x1c44562881899ef 0x176c0058009000e 0x15ec1fc810a99f3 0x71463e842f026e)) (q (w 0x9c01280070ece 0x50267dccc5076a 0x15ae01380250ad6 0x14c440f8489096d) (w 0x68c09386110a4a 0x42c04780190ad6 0x94c0ca82af05ca 0xf541018389070e)))) (q (q (q (w 0xa406e8313062a 0x940058009000e 0xed441c832b0056 0xdac67d8853198a) (w 0x2a9e3b28aa68ad7 0x94c32683f70459 0xa41728cc9154e 0x33141da80250012)) (q (w 0x152c548852299fb 0x194436b863f108a 0x9e4047822d09a6 0xe241c3815b056e) (w 0x974101831107aa 0x94032802904a6 0xed441c806300c2 0x33f400c8853198a))) (q (q (w 0x152e0058009000e 0x14c440f848b0971 0x19bc33c86f30a4a 0x1c124822d0dae) (w 0xac012800b0012 0x2fd43374249858a 0x18fe32886d7108a 0x11ec548ca4f0ac9)) (q (w 0x18cc2be884d0bb6 0x206432d86af150e 0x134c12482590c7e 0x9e4047815b09fa) (w 0x108c16c8389070e 0x68c0dd854b058a 0xa42b58137027a 0x18401380250036))))) (q (q (q (q (w 0xcac38f882900c6 0x214c66283b51072 0x33f400c886b19f6 0x2c004800706d6) (w 0x9263c087d8811f 0x32ec43944238756 0x2c2a5c8671456 0x23c40d80070012)) (q (w 0x2c004800710ce 0xdac63e408f90d6 0x21ac397808e8ad7 0x1e54273862a811f) (w 0x6c14383ab0fb6 0xbd40b2840d1052 0x7bc1958ad505f2 0x17a31fc37d0e5e))) (q (q (w 0x18fc40b46bf8d7e 0x2c0048007011e 0x23e662883910d6 0x23c41a8ceb1985) (w 0x21ac0058009000e 0x1dac329872c811f 0x163c67c88448c7f 0x214c6028b87105a)) (q (w 0x2fd638988768fb3 0x2c0048007170e 0x1f6467b881b10a6 0x23c431886b1072) (w 0x23e00380090016 0x23c3ecc5a91971 0x1c4358cad10ce 0x334a047c00b0012)))) (q (q (q (w 0x28ac4398c058b4a 0x1c004800b10ce 0x334c5158c6a99a7 0xc9405f811699a7) (w 0x39c04788410366 0x174458b4cf79072 0x21cc2d7881319f3 0x2c004800719ee)) (q (w 0x2fd466988531072 0x2fd60058009000e 0x6cc41c8325082d 0x219c1d08cd310a6) (w 0x1c004800b17ea 0x21aa5fac08f1082 0x21045fa8cd387c6 0x31225fac839011e))) (q (q (w 0x2c6c3a486110a02 0x6cc41488230036 0x230c57183df07c2 0xc941d08b8505ea) (w 0x20e404788410366 0x23c66988409187 0x17544354b859072 0x21cc2d788131636)) (q (w 0x205c11a811d017e 0x106410182c504a6 0x230c4338b850622 0xc9401280290366) (w 0x23c08683771082 0x1c5fa883905da 0x335a461c00b0012 0x2c00480070b72))))))))) (q (q (q (q (q (q (q (q (w 0x3126461885317eb 0x1c62485a51025 0x230c429800b0012 0x230c51588489187) (w 0x31260c7810a9187 0x94003813d0282 0x30144334cd7804e 0x1c2a68c0598d6)) (q (w 0x2052635c00b0012 0x66c1eb8cf78712 0x37408581950626 0xc940058009000e) (w 0x20e42af808f1082 0x33f6669841699f7 0xe8467d81390346 0x24003886707a6))) (q (q (w 0x18401380250016 0x230c41682ed00c6 0x23c4208839064a 0x34062d4815a99ff) (w 0x34041c64d038712 0x18400384090572 0x1840038d03011e 0x6f6461882d037a)) (q (w 0xc940de839119f9 0x68c41c808f1082 0xc941eb8ad6837b 0x2b5c0de881495af) (w 0x2c00480070346 0x6f604788411072 0x74c3e68c9b0431 0xbdc17a879d0172)))) (q (q (q (w 0x159c0be83910a12 0x33ec64183150aca 0x6f409c80dd0216 0x9400d800719fe) (w 0xc944148823004e 0x230c416808f1082 0x31ac42488390abe 0x157c66b8375045e)) (q (w 0xbb404788c3105a 0x28bc67188b6837b 0x33ee224854e916f 0x78c0f3803f116d) (w 0x208c00d8cfb0316 0xbdc17a80b91052 0x154c179862a83c7 0x78c1ce8a2f08a6))) (q (q (w 0x2ffa0f1c8290036 0x79c17a48b7873e 0x11243c8818b073a 0x1404076849d08a6) (w 0x17c23885630ace 0x6c0f187850f12 0x22dc42288291046 0x230c41681bd0b16)) (q (w 0x20e41928c6b1092 0x2dba0f3c08f1082 0x283423885630a02 0x2114414882303ce) (w 0x230c41681bd0b16 0x2b720f3cc6b1092 0x1e240f14449864a 0x10640db87bb0f7a))))) (q (q (q (q (w 0x11240f383df16fa 0x6f42c58845116e 0x20b40478841064a 0x212441c86051186) (w 0x1c4442b41bd98d6 0x205c1928311041a 0x157c2c68cd706e2 0x2400388c3105a)) (q (w 0x210441c83e30016 0x6f643581bd011e 0x620f1c2c10811 0xe443a8868f1516) (w 0x15c40d1846b082e 0xc4c41080dd0272 0x9438b88190e6e 0x21dc2bd8325004e))) (q (q (w 0x1c0058009037a 0x21ac1f188c3105a 0x79e04788411072 0x1c5c2358a8b1031) (w 0x2c00480070ae2 0x1d8c00c831301ba 0x21dc2bd832503ce 0x1c0058009037a)) (q (w 0x21ac1f188c3105a 0x79e04788411072 0x21ac0f385f11971 0x2c00481bd10ee) (w 0x240058cc3000e 0x21220dec86b000e 0x15f42bb88451482 0x9406e813903cf)))) (q (q (q (w 0xc4c461882d004e 0x15dc03f4453864a 0x1ef6139838e8af7 0x114a56ec39d05ed) (w 0xf8c0de80610396 0x23c420883910d6 0x2dbe2bb855c88a7 0x1cec40a8a7f0711)) (q (w 0x24003886b07c6 0x210441c83250016 0x4e40c681910346 0x3f40478025004e) (w 0x114e461882d08a6 0x105c56b839119ed 0xc940058009000e 0x29fe04788411072))) (q (q (w 0x230c41681e708a5 0x1e2c01f84a083cf 0x3143d287ab00be 0x208c17b841516fa) (w 0x3b422488c31052 0xc940de88530626 0x213441c808f1082 0x83c00240c583ce)) (q (w 0x1e44238846d141a 0x17445f58563145e 0xe7443385af1026 0x6c00380c50742) (w 0x20a4411800b0012 0x3b4188854d0892 0xc940de88530626 0x213441c808f1082)))))) (q (q (q (q (q (w 0x6c420b40c583ce 0x29fa236c39f08a7 0x72c0c8818d831a 0xdd409b878b8346) (w 0x37423680c5045e 0x18401380250626 0xc94461882d05da 0x6f4429808f1082)) (q (w 0x2e405340c59072 0x1eae13e8414814f 0x4e253fc39d05ea 0x9418980dd0f16) (w 0x21041928061004e 0x6f4461882d011e 0x14c4378478b9072 0x316062859095af))) (q (q (w 0x1d6c18886310ac5 0xdd412b86511032 0x2400380290b1e 0xc9417680250016) (w 0x20e41f188c3105a 0x21ac2ed808f1082 0x79c42681bd10a6 0x79c0de80c497ff)) (q (w 0x210441c886b07c6 0x1c9c062c845011e 0xacc15e8cb997fe 0x42c2048139026e) (w 0x9c01280070396 0x79c461882d00c2 0x4da66bc08f037a 0x9c0cd81391972)))) (q (q (q (w 0x644461882d004a 0x191c42b4cb999ae 0x158c354863108d6 0xb9c128875b0622) (w 0x176c19280631972 0x20e443583e310a6 0x21040de81e7109a 0x66c09b8089011e)) (q (w 0x230c4168025004e 0xc945508cd70322 0x210441c886b07c6 0xc945504cb9811e) (w 0x23c420883907c6 0x9443234cd790d6 0x11ac3188bff10ae 0xc443548563018a))) (q (q (w 0x335c39383750eb6 0x20e41f1832505da 0x21ac2ed808f1082 0x79c42681bd10a6) (w 0x68c0c681ca818b 0x9418980dd026e 0x20b41928061004e 0x21ac1f181bd1186)) (q (w 0x32e404788411072 0xf8c3c540c5818a 0x20e4047884110d6 0x154442440c5818a) (w 0x4e440d810f00fe 0xc141c884170346 0x2c00480070052 0x23c4208027004a))))) (q (q (q (q (w 0xc4c06e80c5106a 0x2f3c517418d9072 0x18dc31a850b141a 0x6f641488230036) (w 0x31441a83231155 0x20e4669818d03cf 0xc5a0c6c08f1082 0xdd640d825181ce)) (q (w 0xc0a318c3bb0609 0x20d401380290e4e 0xc12393c18d018a 0xa4182478b8722) (w 0x230e0628835004e 0x94c06e8203062d 0x20c44168365026e 0xb1416781a30366))) (q (q (w 0x230c1c88415082e 0x20d401380250052 0x2e1441c81e7018a 0x128a461c08f1082) (w 0x211422b8ac10dd6 0x21dc2b985791092 0xd9440d80e70226 0x105420b82cf1062)) (q (w 0xc0c18283910626 0x31441a80270052 0x2e1441c818d03ce 0x24003808f1082) (w 0x15ce46188530016 0x1bae30885010a69 0x20d401380290f15 0x1284426478b818a)))) (q (q (q (w 0xde4086857b036e 0x1f54169822f046a 0x1e34517805f0f76 0x23c41488230036) (w 0x20d418185730e4e 0x12860138029018a 0x6b442985811059 0x63404788410362)) (q (w 0x12840d588528af7 0xb4c11783790b02 0x63404788410542 0x20d418185730e4e) (w 0x1f540138029018a 0x20a400d857b145e 0x79c5c283108943 0x1284439457b9072))) (q (q (w 0x2e1420b84151482 0x15ec047884103ce 0x2c00480070f16 0x206c08983128943) (w 0x8d4418830306ca 0x128422a84e50946 0x20d401380290af6 0x10541408417018a)) (q (w 0x2c00480070f16 0x23c4208b851072 0x9f4314411383ce 0x23c4208b85082a) (w 0x230e3c5811303ce 0x44c4618b010941 0xa432b82568227 0x161459c44a1804a))))))) (q (q (q (q (q (q (w 0x20d404780270052 0x1c9e393818d018a 0x80c25088db102d 0xb142b9885f0af6) (w 0x21045c2878b082a 0x44c40f81e7011e 0x15ee00580070012 0x2e140478ce11081)) (q (w 0x15f443b48c383ce 0xc4c06f80ed105a 0x24003818d03ce 0x236e5c288390016) (w 0x15e440d81b310a5 0x2c00480070afa 0x2ce60c6808f1082 0x159c28482071841))) (q (q (w 0x39c0d38b17062e 0x210441488230036 0x2e1441c81e7011e 0x8ec103800497ff) (w 0x30c2a9862508a2 0x6c3c487a9003a 0x230c5ff80c51046 0x205c16387271092)) (q (w 0x207c46d8b39109a 0x15ec20a82810226 0x21045c2878b082e 0x1c41c81e7011e) (w 0x1822610c00b0012 0x1e743c885d909ca 0x162c42981ab1842 0x21244618bff105a)))) (q (q (q (w 0x6c40b8727058e 0x15ec14088291046 0x2ce442688db082a 0x1e2c20b8113103e) (w 0x2c0048007031a 0x23c42081e7170a 0x80c1b28374831b 0x63432b84a104ba)) (q (w 0x44c40f8b39109a 0x1e2c20a8417058a 0x23c42080250052 0x20e40f380c5106a) (w 0x1c2b9885f170a 0x1052047c00b0012 0x159a062c2a90542 0x11d40e2811396ce))) (q (q (w 0x9442685950b22 0xbaa0c6c845004e 0x148433741e78566 0x31f42c5818c86eb) (w 0x63604780251666 0xbf443383af1079 0xd0c250c83519d6 0x1c014818d1036)) (q (w 0xc8c013800b0012 0x20d20c6c71f0a9a 0x210419e85738606 0x9c014818d0af7) (w 0x1c64047418d8646 0x16561fa8cc48b23 0x6360c6859110ad 0x21c2393c3af1145))))) (q (q (q (q (w 0xa41a483430942 0x9c0058009000e 0xed466244a18646 0x240038cad10ce) (w 0x2a1c435478b8016 0x23c19088358406 0x20f62ed886a9073 0x20e407f8cc7109a)) (q (w 0x1c6440c8aa70032 0x2c0038009011e 0x236e65688669187 0x2c00480071186) (w 0x20741a088310b2a 0x1c014878b05fa 0x23c013800b0012 0x214c250882d0646))) (q (q (w 0x9c014857b031a 0x1b3c337418d8646 0xfd465544a189a6 0x1cec1fa88148af7) (w 0x63438a88628b2b 0x1c54047418d811e 0x15ae2c0856a8f17 0x11d4431c07d04b1)) (q (w 0x15dc422865b109a 0x18bc01280290b0a 0x213441e860a9187 0x940a08c370346) (w 0x15ac429808f004e 0xd044188343105a 0x214419188ab103a 0x240c688730f16)))) (q (q (q (w 0x94a2b5c0070016 0xb9403ec47500fa 0x15dc4618845109a 0x94014856b0b0a) (w 0xd0c41683411062 0x214419188ab103a 0x1c0c688730f16 0x164440c800b0012)) (q (w 0x6360058009000e 0x20740c6833d1081 0xc8c3c588511156 0x6360058009000e) (w 0x49c0e581910641 0x80c089808f00c2 0x211442684750c6e 0x942c085850aee))) (q (q (w 0x30140e54113804e 0x44c0a0813d031e 0x15340308027004a 0x44e00480070016) (w 0x215a093cb37102d 0x23c089856b8e32 0x160638d808e8227 0x204c42bc5d11635)) (q (w 0x213465688670b5e 0x206c42088530b02 0x2c00380090226 0x1c00488db0b72) (w 0x332c41641138016 0x176c5158a5d0c16 0x94a416c027004a 0x9401481e7106a)))))) (q (q (q (q (q (w 0x1b8c2c8881900c6 0x79e00580070012 0x12da18fc31f011d 0x1bc442985250b16) (w 0x1abc52e8499020a 0x21ac426808d0112 0x94c38d82c505d6 0x79c41c80dd063e)) (q (w 0xa42c888190cb6 0x23c031802b004a 0x2c00480070f16 0x1c6432e41058dc6) (w 0x1e2c04786e3020a 0x1de405f8c1a820b 0x20a4411801b05f2 0x11640f3c45103de))) (q (q (w 0x207c32588190c56 0x2400381ef1592 0x11bc24f431f8016 0x1e1c24fc77b007e) (w 0x208c00d8a2f0f1a 0x1e1401f45919052 0x139422684a30ef6 0x2e405f80c10b22)) (q (w 0x296414281e90aa6 0x211440c84570c4e 0xc7c41886570c9a 0x208c00d810510be) (w 0x1c08988491082 0x15cc0c6800b0012 0x45a01fc029004e 0x17942b241058366)))) (q (q (q (w 0x80c12c8126863f 0xfc01280290c6a 0x6340058009000e 0x11362d48852824f) (w 0x1c14287882d09ae 0xfc089884900ca 0x1c00588ab103a 0x1c0c12e40658012)) (q (w 0x207c19084b90452 0x158c56280dd08d6 0x1d8c42985db14ba 0x19bc1c1827300ca) (w 0x1ae4410868f0ce2 0x20741e981270d52 0x22ac435884d1032 0xa41c8871b0e32))) (q (q (w 0x18c030802b004a 0x2c0048007011e 0x20b440e4065807e 0x21ac014802705fa) (w 0x1c047871b109a 0x44c424800b0012 0x151421b8844824f 0x80c12c44378a4a)) (q (w 0x11d443188308ae7 0xfc01280291592 0x1c6440c871b109a 0x2c0048007011e) (w 0x206a2c8c1131092 0x207c25f858b1456 0x49c42984370b22 0x1c6c38c884d1032))))) (q (q (q (q (w 0x2124047802b004a 0xbf440e803f0226 0x1c0058029004e 0x19603281138012) (w 0x19445583cf0225 0x12e2030c06300c2 0x11ac40f80638a4a 0x1abc545847517ce)) (q (w 0x1c64435884d1032 0x2c00480070e36 0x205c047802b004a 0xfc03080191982) (w 0x2c00480071082 0x186225862a807f 0x330a032c6571991 0x297442941138eca))) (q (q (w 0x1f442241278ece 0x94014806505ca 0x2b5433c8b1280cb 0x176c226407d83de) (w 0x37418f85651026 0x20c403280191072 0x634656886700fa 0x1c6c426886b007e)) (q (w 0x1c6440c88ab103a 0x2c0038009011e 0x219c06e812680cb 0x21ac01f872f1072) (w 0x1c6440c871b109a 0x2c0038009011e 0x44c42f407d80ca 0x21ac01f806500fa)))) (q (q (q (w 0x15ec00580070012 0xfe047803f10d6 0x24003872f0a95 0x38464d40658016) (w 0x19440d407d81ca 0x23c1a6881d06aa 0x2c0048007007e 0x160443b406590d6)) (q (w 0x2b2427381e68227 0x115c62a41278c56 0xb1c0de41e788ea 0x2fb411d823d03da) (w 0x47407280e1035a 0x20a4411801b0232 0x131217ec55308a2 0x1fcc31384e10cc6))) (q (q (w 0x2fb45068451087a 0x18cc07280e10416 0x208c00d85670c6e 0x1c40b8a631052) (w 0x1604426800b0012 0x208c00d807c863f 0x2d42a8407d9052 0x208c00d8c9b086f)) (q (w 0x10f610582091052 0x62408d82350831 0x1f42b2843d034e 0x21040c6820b0412) (w 0x24003881700ca 0xc7c2c0884d0016 0x10f62f5886a846b 0xb1c11b8c2f0c55)))))))) (q (q (q (q (q (q (q (w 0x20a4411801b0596 0xab40f28c9a889b 0x2d422684190472 0x6c08b811b017a) (w 0x21040c688291046 0x24003881700ca 0x13162c0884d0016 0xb2e16581ed0471)) (q (w 0x6f4270c6c510d5 0x159421e84c5035a 0x213431a831f14c6 0x206c11a82cb0b02) (w 0x2400388170b2e 0x63403288410016 0x8ec0888550837b 0x6f4270807d03ca))) (q (q (w 0x206c18f82350c6a 0x240038817031a 0x160442685970016 0x2b540f7812680fb) (w 0x1f4093c351103a 0x63404785a51092 0x205c0328841007e 0x1f60058009000e)) (q (w 0xfc0c68127011d 0x1c40b80651082 0x1592093c00b0012 0x44422681bd8bce) (w 0x44605e823b0472 0x2fb20dec0e50379 0x20a4411801b086e 0x24003881714c6)))) (q (q (q (w 0x160442681bd0016 0x8d40888550846b 0x194420818d14c6 0x49c40d8581109a) (w 0x1c40b862b08a2 0xbf2088c00b0012 0x8cc506805f184a 0x20a4411801b0416)) (q (w 0x1062119c1e503da 0xb1c156823d022a 0x208c00d80b51936 0x18dc31a85511052) (w 0x79453181bd0466 0x634093881b0222 0x1c40b80651082 0x1604426800b0012))) (q (q (w 0x4445fa88728223 0x24003807d1026 0x2c6c40d407d8016 0x2b1440f807f0b0a) (w 0x1c42988410ba2 0xfca088c00b0012 0x220420b82c70fbe 0x14041c885db0bba)) (q (w 0x18441828b1b0e6a 0xa440d837b0366 0xc244148823004e 0x210401f818d011e) (w 0x2c0048007102e 0xd4464b881c804f 0x204c2d78867004e 0xfc0c6808f0222))))) (q (q (q (q (w 0x213440b80651082 0x21cc03e88530b02 0x1e2c003800b0012 0x1f441e8852804f) (w 0x183a014c581109a 0x207c014856315ce 0x206c2c981b303ce 0x9c2a6878b024e)) (q (w 0xac012807d10a6 0x1c40b80651082 0x1604426800b0012 0x9e5c784b6804b) (w 0x2400385af11b5 0x215c42940298016 0x206c032884118d6 0xfc047802506b2))) (q (q (w 0x2c00480291026 0x15d403f402b800e 0x24003802b10ee 0x17442b1402b8016) (w 0x213403fc47500fb 0x204c01588450b02 0x1c63588530052 0x33ba014c00b0012)) (q (w 0x28bc3bd878701c2 0x20a4411801b0f1a 0x62c1518a0c8057 0x6b4640841b01ca) (w 0xac1cf8ce115da 0x115c22882f903d2 0x6c531855308b2 0x2b7411788291046)))) (q (q (q (w 0x206c0148849017e 0x941a7881d06b2 0x1c005808f007e 0x63403288410012) (w 0x1c00580090226 0x3352003c08f0ad6 0x195439640098db2 0x6e07381168017)) (q (w 0xbe2012c3530641 0x794513402983d2 0xfe314802b83da 0x45a032c7671899) (w 0x23e07285650306 0x3961058c0d0c69 0x283411c8281145d 0x14242b2411197da))) (q (q (w 0x39408841138ace 0x191a01fc02b007e 0x114451241118d9a 0xe843a4412788b2) (w 0x6b62ed8608831b 0x79e2f583e70eb5 0x2052119c7371041 0x1c03242358e76)) (q (w 0x8ee0bc830080cb 0xc04182836703f9 0x207a165c179058f 0x9342a784b908ae) (w 0x1524180830503fa 0x21b40bc887308ce 0xec01a80870b86 0xf3434a86970d1e)))))) (q (q (q (q (q (w 0x8cc003880f1432 0xbf62808c84849b 0x72218fc32b05e9 0x934415437b82ea) (w 0x1a82126c3c50ea2 0x32ec06c443789f6 0xa2c182443d82f2 0x5bc0ad8387146e)) (q (w 0x29dc041880f087a 0x108439d8815000e 0x93441583c506c2 0x16bc2a88872849b) (w 0xc0405887391026 0x936126882b078a 0x12da21ec28b04ed 0x5e42e3855b0ab2))) (q (q (w 0x13161a48c44889b 0x2862270ccb30aa1 0x1c277454b800e 0x1b6003806c89df) (w 0x2ad22b5c007146d 0x1c536457b800e 0x16460038abc8b03 0x2ae22c9c0071501)) (q (w 0x1c55d4663800e 0x1e1e00387988d43 0x5b23c5c007172d 0x1c436416d800e) (w 0x1f7e00388b28f33 0x2723f9c00711c5 0x1c01d409d800e 0xe600380388077)))) (q (q (q (w 0xda043c007010d 0x1c0414037800e 0x172e00385ca8107 0x229a407c0071761) (w 0x1c0424817800e 0x20760038bbe810b 0x2ff2411c0071765 0x1c5594829800e)) (q (w 0x20c60038c16905b 0x2e5241ac00717b5 0x1c63f4839800e 0x1e0038262907b) (w 0x1e6a131c4390ac5 0x12c42324841859a 0x212629781ac908b 0x206a426c3250621))) (q (q (w 0x22bc0078011001a 0x33406a815a90a7 0x153c45b812690af 0xcf41d08c0905ea) (w 0x8c010862c90bf 0x1d94172870e8c5b 0x34008886e90c7 0x2c02435c8bb001e)) (q (w 0xef43a8486d8d12 0x16fc3cc8593114f 0x13ec0bd806c9157 0x22ce3978960915f) (w 0x22ee1b38369008d 0xe3c0bd828d00d9 0x28f40b648c38712 0x204246dc6670532))))) (q (q (q (q (w 0xee403648e38f06 0x289617f8a19876e 0x362513c2750ce9 0x5e42328a37802a) (w 0x7943c28c1888cb 0x11d45c48c9b00be 0x39c18881850c6a 0xe1a51ec31501da)) (q (w 0xb943834a6d8776 0x2ace1a683009503 0xfd4559816b142d 0x12f428384be9567) (w 0x2ae62ed8b1a956b 0x42a55dc73911a5 0x2af60a0813f0152 0x2b761f586b70eb5))) (q (q (w 0x14d2573c7f90a69 0x2c060b08aed982a 0x18a2589c3a705e9 0x55c1c6467d8cfa) (w 0x2ce614084149667 0x290a5b3c1a90c15 0x288c17f4b8587c6 0x140428686ec9447)) (q (w 0x2e562868c32971f 0x30f25c2c32f1709 0x2e5e06181b70306 0x94a420c2c91081) (w 0x7641004bb1845a 0x28fa5d9c25d04b6 0x2f6e1968bbf87c6 0x30ea5f6c6870f19)))) (q (q (q (w 0x104411c4bf58bbe 0x2ffe13f82d297fb 0x106a602c4e50c21 0x12f2606c281050e) (w 0x329260acca10a0e 0x139c2114c1786c2 0x14ac35a86ec9833 0x1b2e47186ca9837)) (q (w 0x18a2471c1d30c51 0x2f42a84ae395c6 0x106c15182d29843 0x1a0c56a4c25882e) (w 0x16140698b9e985f 0x4c06d4c3386ca 0x30ee3ca8796986f 0xc1a622c2750ce1))) (q (q (w 0x115c0f085550162 0x2a0e54184b6989b 0x7f2124c2490759 0x17447743ad83b6) (w 0x34c1b2830280bb 0x2fc19482f691df 0x2ba60d58ae898ab 0xf8c635c20d1099)) (q (w 0xe8419282f498fb 0x27f452e89c298ff 0x20a600788289903 0x21c231ec05d0c79) (w 0x174007800d0022 0x321639a896690e3 0x3c00680111031 0x76c21e4c9b80ba))))))) (q (q (q (q (q (q (w 0x32ae1a98cd8887b 0xbf2643c033190d 0x148428c42fd8132 0x1de619c87788a33) (w 0x314a5f9c85517e5 0x840934c53812a 0xae010802a824f 0x32d25e8cbdd17a1)) (q (w 0x1a42e44cad803e 0x23436e45c58b8a 0x5ac03645c98db6 0x1a0465446db80ba) (w 0x20a602e88288dbb 0x11412d4cb3857e 0x32e6022825c996b 0x12ec25e84f108cd))) (q (q (w 0x219a660c4991977 0x1740078011001a 0x331e0bb83d2998b 0x5c4664c0450279) (w 0x4120e6c1cb039a 0x1732082c0bf0676 0x2afc2d1816f09ee 0x143c27485489997)) (q (w 0x335e27985cc99a7 0x336666985a302de 0x20f602e800d1079 0xe5e19783d7072d) (w 0x1732675c0ad02b1 0x13b426c4cef80ce 0x33de21f8ab689b3 0xdb40238ca1097a)))) (q (q (q (w 0x15142c4863f06de 0x251267dc05d0ca6 0x1cbc4a34cfd8e5e 0x340639d892e99ff) (w 0x55c03688db0109 0x17426a84cd02a2 0x147628e863c91b7 0x962681ccff1289)) (q (w 0xa241734d05843e 0x143c6234d078e0e 0x17412780469a13 0x66c057424f982a) (w 0x342e39b893e982b 0x188a686c2e30869 0x336c02f4d0f838a 0x84c0f94cdb8f1a))) (q (q (w 0xcdc4964d11841a 0x32d632b8cb49a27 0x251a68ac1510719 0x1cdc4a34d178e72) (w 0x33ae0ca8cea9a33 0x17426685ab00d9 0x5c26882789a37 0x145c22184d69a3b)) (q (w 0xdb43b5800a9a3f 0x33f63b08cfc8017 0x2504690c4751515 0x1cb2691c9470016) (w 0x348c499865919fa 0x1c4449e8713126e 0x20c267ec36d128e 0x20e2691c05d0ec2))))) (q (q (q (q (w 0x1742d985b5000e 0x2d5e33c8b569a4b 0x2f5a693c2b904ed 0x4440a4d299a4a) (w 0x34ae02e800f001a 0x25e262cc2cd18b1 0xeec6928d2d978e 0x2d5a694cd290ea2)) (q (w 0x34a42a581790e9e 0x1cbc4fb4b5780ba 0x1ce44e84d2993ea 0x1ccc4e94d2f8e5e) (w 0x34ce69789fd1a63 0x34d6433872f1055 0x1b269bc3e30eb5 0x16ee02e85b70b76))) (q (q (w 0x4c233806b0401 0x67c5cd4d39802a 0x1740088c409737 0x15ae02e856a9883) (w 0x34ee02e854b0ce1 0x2bb63048c6d15d9 0x6d406187a70f75 0x182c61e8161021e)) (q (w 0xd8418047a78aa2 0x17450c4c3d819e 0x27dc1f189889433 0x1743ef86a29a7b) (w 0x1740088c3e8d47 0x34fe14c8304987f 0x350602e80070ea2 0x1b26a1c2970401)))) (q (q (q (w 0x351602e85b10b5a 0xbd26a3c68f0ce5 0x35260f88629050e 0x18ac0b284e70f21) (w 0x28ea6a5c2f505f2 0x28ee1c68387032e 0x13ba2a5c05d0a95 0x17403644ef80ba)) (q (w 0x10e02e804280db 0x15ea023c05d008d 0x1742c0457b80ba 0x164602e85908b03) (w 0x198a2c9c05d0b25 0x174350466380ba 0x1e2e02e878a8d43 0x1e620b6c05d02d9))) (q (q (w 0x1743ef479980ba 0x1fce02e87f28fbf 0x32008c05d0021 0x174007400d80ba) (w 0x203e02e880e801f 0x208a40ec05d1039 0x174416482380ba 0x20c602e8830905b)) (q (w 0x20e241ac05d1069 0x174003483980ba 0x19602e8064800f 0x2892455c05d1155) (w 0x1744614a2580ba 0x22ee02e88ba9187 0x3202ec05d115d 0x24fa457c6cf0da2)))))) (q (q (q (q (w 0xa0c3d54d199a32 0x2ce61438b388f57 0x353623a85e51329 0x26da455c7631155) (w 0x28cc1884d4f8e66 0x35461de87de9467 0x1b26a9c7391389 0x1b26aac3bf077a)) (q (w 0x56a6abc3b30762 0x3a6acc38d032e 0x1a64003427184e2 0x356e0fb82fe8d33) (w 0x10da6aec7611069 0xf1417f87510532 0x1d442e08006886f 0x261a34cc6a10d32))) (q (q (w 0x2e4a6afc9050692 0xd6c0234b93877a 0xf04036435b86ba 0x33c1804d618786) (w 0x1afe36086be9ac7 0x10bc16f817500d9 0x1b26b2c36d085a 0x359e27d8295173a)) (q (w 0x10c40ba8a1b00d9 0x359e27d87611ace 0x15c26b4c1fd060d 0xa441744d6b8912) (w 0xd2c01e81189adb 0x96414882ea807b 0x1e14016411984b6 0x34007887685d7)))) (q (q (w 0x3401d4d6f8022 0x1f163e287909ae3 0x1c34382829505cd 0x35d605a802a9ae7) (w 0x14840cf82c1001d 0x34008882a9aef 0x35ee159870a9af3 0x94a6bec3f50711)) (w 0x1f5c6124d7f85b2 0x360e1aa83209b03 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696116740),(3,139101912670389),(4,1062978720179380399),(5,1121528812863496361),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,3209985700643312181268),(14,145140366901257),(18,7121298996997744017558),(19,534850852799513347361698725920),(20,30789882634260),(21,188186834760201105790816354310),(22,145140367032329),(23,712711),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(30,4464440851152175808532),(31,1148594558451811162241908863297452767048679428),(32,12396644407632502292552),(33,13423018121),(35,11275534473),(36,13423149193),(37,131954281685163),(45,15089778950057228369924),(46,15906349228),(47,14351918195407746891782),(48,4899495972),(49,8560194582591139020881),(50,139103993340097),(54,13691617436),(61,14942214005766452543494),(62,53332421566534),(63,463924094040727625),(64,7583670308),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,391843955987390484),(72,119860996030548),(77,12483272762),(78,1153060609002537121),(79,12080996517),(80,1067476271016558792),(83,382835107129638931),(93,136901613830197),(97,10182836931263069331474),(98,292766964886396967),(107,98966449619093),(108,954848893111279762),(109,954862087519248530),(114,463901551099191332),(120,10256632915856673923090),(121,10256777031044749778962),(129,819742003801809042),(130,3579051192005664382998),(131,963870386017198226),(132,963870386419859607),(133,963870386419851410),(136,8892389116999288537254),(137,5839118358),(140,594281343638898662748470952072),(147,210470662604424519479910858758),(162,29319661151887797378064403),(182,1071985916682657962),(197,14499438098204019703812),(198,68726725025845),(204,1004406083547381919),(214,69825498636368),(218,10625612834976808796184),(219,10625756950164884652056),(222,50033617788953),(227,864779649745649816),(228,1008894837821505688),(229,1008911880453079196),(230,4543794602070552273357612181078166),(231,1008911880453062808),(234,1342104577746755623),(241,1076465876877099166),(243,572017631654584351),(245,123157383282747),(249,10773132750418941878306),(254,94569275629730),(255,98967322140834),(256,98967590576290),(258,9777116656828877504516),(267,10846928735012546469922),(268,10847144907794660253730),(276,1035923583082487970),(277,1035927981531660455),(278,1035927981531652258),(281,1053948976305422463),(282,873800593164091519),(285,103366442524829),(292,2515206976177037316018260806860804),(294,9334926305739763105938),(295,2776770847971051732626157993881245964991602840),(296,3210012722792375828505),(303,35737886433325),(305,51682885541955),(312,1058459173606678686),(339,104466155413658),(355,9187325324954648723604),(357,9187325324954648723613),(360,11215908654132681343016),(361,11216124826914795126824),(371,864788446912544936),(372,1080961229026328744),(373,213310087954441),(382,14462675240287337824262),(399,544968543952085028),(418,3578961118363514118169),(429,136901614297225),(442,1062978719642673354),(445,123156108132504),(459,4612122903329330618393),(460,4169256928723025199145),(461,382838407678042141),(465,8389140525),(468,1541621604640814286542195166150660),(470,94569476980901),(504,2292187139033561434403867447132166),(513,105565935583414),(514,131957302050973),(526,954869236425367636),(529,2515206977083842388215272709423108),(539,77380587588830130597200053),(542,102266259726501),(548,391848905400557599),(550,554663031731783739946193559688),(553,3578961118364319547421),(557,11953868503918762827842),(561,112163609419970),(562,954873085387014293),(563,116561924366530),(564,116561924391109),(566,3578961118364051087389),(575,12027664488512367419458),(576,12027736546106405347394),(586,1035937878814245023),(587,1035945575865450695),(588,1035945575865442498),(591,529523229542110100347889260093698155266052),(592,1085497268340744399),(594,128106796474565),(610,4464548950739855573017),(611,932357836096700611),(620,128656686538946),(624,25692219556204164170170372),(631,1071985916615409820),(634,9445818464106941358256),(643,1035945575865442501),(649,8560293671679284551816),(652,1058468521871622306),(654,1004412131129745566),(660,927840490963058740),(665,9187383865151929393302),(666,12396716465226540220488),(675,1008921229322191048),(676,1080987069898670284),(677,139104127639708),(692,463918595274367001),(693,16980336812),(697,8560118005452407636007),(701,139104395944129),(704,139101912703165),(712,139104395894977),(713,139104396091548),(714,58640023554810111874711679),(733,15101239468),(738,138553499271380),(740,131957436268774),(741,1071985918897512661),(758,1947346557762028715567063146561542),(790,884741),(792,1139513522209980564),(798,113262516822174),(799,9187564034978299257016),(817,130307833209004),(830,8389484580),(831,7181344845),(844,1153060609002741941),(846,138554573168874),(847,9777125665127778091014),(848,1153060609002741948),(849,8855504637149427892396),(863,117572721930475793989894150),(869,2555858464789129534723152861593606),(877,112161730027669),(878,7181082669),(884,279808000149081972489715122208),(885,101553901355202757373001760),(895,1157557611157856458),(915,106115557138557),(929,14499708363665591451706),(956,35737685041193),(957,14351864145614343290884),(958,53331683188761),(959,1541621601013594069809542570573828),(960,14794631044877875544068),(961,15089787958356128956422),(963,7822248249101095469202),(964,3252489),(965,132507057873052),(966,14315015698961427202052),(967,1121502422638174372),(968,14610163604140780027908),(969,14794640053176776130566),(970,14942204997467551956996),(971,14905536733287201587258),(972,16980385964),(973,1582216129875072045039775274549252),(974,14610172612439680614406),(975,15053110685876878000186),(976,14352134411075915038778),(977,382841706481360921),(979,240188780588241027097686163479),(980,3252501),(981,292768064398008357),(982,3186967),(984,151099661696032836200064473421676856606726),(986,3186971),(990,1058450378587496602),(991,13624737989),(993,3219749),(994,10810134324956612395012),(996,3186983),(998,3252519),(1004,9335065917876692205695),(1007,16980287660),(1009,106663500726277),(1010,11990734953972924284934),(1011,3252549),(1012,3187015),(1014,51682885640271),(1016,3187019),(1017,9335137974922652352688),(1022,3187039),(1024,106663500726289),(1027,3219821),(1029,2515296122368746694291070814126084),(1031,1085498367852232860),(1033,981891382267494490),(1034,873800593164091450),(1035,8265145765399547363474),(1036,1035934577795940454),(1037,873787398353469464),(1038,1071985916682657955),(1039,900826588974825544),(1040,1053948976305422442),(1041,8892402629444485013660),(1042,1139516821147672730),(1043,53332153065504),(1044,113261375971486),(1045,106663500726398),(1046,1153060608667246785),(1048,1153060608600137921),(1050,1153060608600088769),(1052,1153060608599883932),(1054,113261375897751),(1056,18776927656597554358921924727409786884),(1058,1049458024417632450),(1060,572019281593294925),(1062,292768064330965030),(1064,1116999371088609400),(1065,927837191354384408),(1067,8043739782374401204373),(1069,1008912980031717472),(1071,309521582963627666901850701828),(1073,76473450484245892672528553),(1075,1135013769598091388),(1077,927841590474686518),(1078,8389238857),(1079,873798394140835894),(1080,927847088032825408),(1081,954869784503271508),(1083,963876983758012502),(1085,7248125993),(1086,463906499706937385),(1088,3578961117264002490393),(1090,130857655943341),(1092,1058466322244468931),(1093,65289410679062857581273238),(1094,35738154868777),(1096,828761848514101396),(1097,959367887847751827),(1098,8043600154838470156311),(1100,9298240007917838893258),(1102,65289853400927223680278678),(1104,1071986469458288813),(1105,1523837),(1107,1153060608666984621),(1109,139104395993275),(1111,1085498917607686291),(1113,12214837302),(1115,382841706212925469),(1117,136901614280841),(1119,46731458977815),(1121,112162938249370),(1123,16913170516),(1125,1139547610761666747),(1127,4169428084752130941001),(1129,981897980142665818),(1131,8265069193209423577184),(1133,586854611093760847591421329563),(1135,2679089),(1137,7248076835),(1139,172879561212307681882011570776882416844806),(1141,138552693219412),(1143,959366237774971033),(1279,864790092622274615),(1280,864791196093849657),(1281,7084396501100978446393),(1282,7084369445960928378933),(1283,972894630655205529),(1284,65288746528717261354745992),(1285,1071986469458452675),(1286,14462598659850004201478),(1287,1582191371073917402547305542893572),(1288,8633891473697612832933),(1289,986402131136774339),(1290,986402131338100931),(1291,869299194237984922),(1292,112162871140533),(1293,1067457577909444781),(1294,2271830445472209030955562512285702),(1295,111063829340231),(1296,909834889955360855),(1297,103366442524780),(1298,918837140670292132),(1299,1062978718233223331),(1300,1062978719374139562),(1301,5704687641),(1302,62129588461606),(1303,14499483139698522718212),(1304,15033917536),(1305,6272627105889127948325),(1306,15034171488),(1307,954870333856481429),(1308,130857655967946),(1309,981888085410529426),(1310,140210792108084561404427785351983341289476),(1311,463904850238169129),(1312,696393),(1313,391847256200241177),(1314,869298094726176922),(1315,104466155282586),(1316,15033409632),(1317,1220693),(1318,8191340768108928786603),(1319,2089303614319446410256819423412228),(1320,15705309280),(1321,60480052191273),(1322,103366240927781),(1323,1071985917487964323),(1324,5704851492),(1325,247727119315271700),(1326,69825498636310),(1327,3252551),(1328,12064521930267762491398),(1329,6912925775),(1330,100063678734341),(1331,12080054277),(1332,5),(1333,60480052387913),(1334,1139515171880214698),(1335,1058467972921188506),(1336,77380144655277889508679840),(1337,696325),(1338,1058466323385409690),(1339,1139515171880214682),(1340,77380144655278989221634208),(1341,8389533732),(1342,1035927981128663110),(1343,292768064398073901),(1344,77380144857966264442167465),(1345,65289669010055924976304231),(1346,1058459725174702275),(1347,69826572509222),(1348,56630687899686),(1349,69826572509254),(1350,77380587593332631719747760),(1351,572019281593229374),(1352,2089320948200522271119745751318532),(1353,77378373745328265700499616),(1354,999919527357014163),(1355,869297544769216676),(1356,959375035143200932),(1357,60480052453449),(1358,1582186424452580546205703156662278),(1359,851281496790900884),(1360,91813382127671),(1361,53332421566496),(1362,70124486727690471777525896),(1363,76473450290568017609162921),(1364,131957099831405),(1365,1139516820946329748),(1366,77379554490082916455153817),(1367,68010047216050380687458440),(1368,9445818460806728736944),(1369,7121289991998452179101),(1370,574473699433001613256558190728),(1371,14228693186),(1372,572010484829003801),(1373,981897980142665855),(1374,534854781291855223646099546248),(1375,14228742341),(1376,7248453705),(1377,982950083301467676342885597188),(1378,56631157776457),(1379,119860995547220),(1380,46734143561769),(1381,62129588314185),(1382,455613017697830243396192403493),(1383,544971292999589924),(1384,11208081511),(1385,16040386663),(1386,7248191529),(1387,508967237542551600),(1388,46733808017433),(1389,3578961115065449054239),(1390,572019281391706159),(1391,508967238280945737),(1392,391843957598109721),(1393,486424497642381344),(1394,47833453879321),(1395,14462751801482010001480),(1396,16118471665027722502496899308154044420),(1397,508960089106292761),(1398,18611159567476680676047792791345037316),(1399,7584178244),(1400,101167217803285),(1401,7248453709),(1402,292766415130648598),(1403,9999917124),(1404,56629546901545),(1405,7315562533),(1406,3210026235240592629785),(1407,16926474283279580739584020),(1408,18610835009308336381578962550992797700),(1409,77378373745326066475860128),(1410,572015983460802601),(1411,7969898772228406386757),(1412,123156108107928),(1413,508966138030923824),(1414,70730351788226115544768659),(1415,16040648807),(1416,53332421566544),(1417,562980743303954461),(1418,508967238280683561),(1419,51682885427225),(1420,14965989398),(1421,53332622712857),(1422,30789882683412),(1423,7969930299079092404295),(1424,4563836969),(1425,8389484612),(1426,90713736282165),(1427,972894621258915876),(1428,1058450378654703779),(1429,1153058407294771353),(1430,13355434071),(1431,60480052191267),(1432,91812979466262),(1433,986391685037899923),(1434,855787295844180133),(1435,32989107363881),(1436,490928097672495149),(1437,62128917299273),(1438,382836758209134617),(1439,959370086870974611),(1440,1941572),(1441,7822104082230603603991),(1442,508965588677877833),(1443,855787295844130979),(1444,10805321822),(1445,140754468438125),(1446,62129588461638),(1447,74962256302719313584382120),(1448,463901551636062230),(1449,10134208599),(1450,8389533756),(1451,140754468823221),(1452,8389533764),(1453,83017289105463),(1454,7584178212),(1455,60755311598650549368701076),(1456,1351748),(1457,53332421566486),(1458,128651317190765),(1459,53332622434329),(1460,140754468831293),(1461,128651317190724),(1462,7969822190145161461845),(1463,968391031027605652),(1464,508960089911664710),(1465,58337681405927365620793497),(1466,68727060734025),(1467,864791192536604731),(1468,103913848504373),(1469,1058450378654703791),(1470,30790016966703),(1471,1703910595355922394420617379184644),(1472,633898146602654643770208157857),(1473,572019281593294921),(1474,572004985794387993),(1475,572010484828921881),(1476,61026653888559),(1477,4095641094161963614263),(1478,1071986469458632909),(1479,62129655504975),(1480,8744810636617775857818),(1481,1139539911093215405),(1482,7449796687),(1483,5842017337770796250433802786242581),(1484,128657088569428),(1485,122608164495519),(1486,104466222637213),(1487,65289410679062857581273236),(1488,391847256133115929),(1489,1004420376862851223),(1490,1062978720179642575),(1491,122609439637699),(1492,9445818463007429746864),(1493,77378373745326615895974041),(1494,1153060609002922172),(1495,15704998013),(1496,4665409825786960047547858786992264),(1497,70124486750212318741995656),(1498,65289632134584929007206536),(1499,819747501359702073),(1500,1062978719374237866),(1501,959372835851509917),(1502,2292152470062705267505270049783812),(1503,4685936901221731721257),(1504,4611978784842518552624),(1505,8781713157803979694253),(1506,123159933796447),(1507,14631256191),(1508,60480052076579),(1509,819754099503210553),(1510,864790095776915513),(1511,696397),(1512,2292152473992378264038368631513092),(1513,1541621599501957116888347532460036),(1514,14630764603),(1515,1785915),(1516,7181017129),(1517,572013781887410217),(1518,6510329873),(1519,9445872493551460106304),(1520,4169450602749328105513),(1521,463904850171043881),(1522,9445854489604351598745),(1523,508967236401635369),(1524,2679109),(1525,53332622811209),(1526,117269973957713831009583108),(1527,77680605182215324253298838),(1528,972894621258915881),(1529,569483248557709473859642834972),(1530,572010484292198432),(1531,508953492304863273),(1532,62129789739085),(1533,360328106927792153),(1534,19647369110715133164027937),(1535,11216124833512066236456),(1536,3578961118364319547423),(1537,1071986469458256035),(1538,59929893904416),(1539,8486367034861421453376),(1540,5704687635),(1541,115708965801159593283899495581450191814660),(1542,490928097269751840),(1543,30789077336081),(1544,864791192469495867),(1545,4685909879624168808473),(1546,860274950338150547),(1547,959372836119945369),(1548,20605244888168064547345541649697734660),(1549,572019282331574351),(1550,16711139414),(1551,1947311891813782304171306845863940),(1552,5704491033),(1553,16912449595),(1554,752701396206807393104721936416),(1555,14124629597067599032680482858759929860),(1556,1724197948860790897544003651158020),(1557,8855491096657959706676),(1558,8855473082259450224692),(1559,68727060471849),(1560,12080078900),(1561,7859218298442515480729),(1562,713082782289593981481792012312),(1563,954862087989067925),(1564,14757683507487748358168),(1565,20937856214873769768975810266994442244),(1566,869298094323507353),(1567,9150512897751291936888),(1568,7600842277073078861864),(1569,970574310756137012088499470342),(1570,1071986469458370723),(1571,1008921229322182856),(1572,963870386621178002),(1573,8388976681),(1574,6936804533557734744101),(1575,9482765964655509110838),(1576,752701700098635905929279029288),(1577,193137990638882247014594314246),(1578,382838957366747161),(1579,5704687645),(1580,62129789476909),(1581,91817744670823),(1582,9298194910891220017222),(1583,554662426678488026637833257096),(1584,16710942774),(1585,12281626641),(1586,7969822186296669437973),(1587,10256777031044749778965),(1588,16980287547),(1589,3800322047248498597929),(1590,53332622712861),(1591,6510215199),(1592,30789882683409),(1593,7584202769),(1594,14315105791298295660616),(1595,123709353328730),(1596,77380144857966262831554733),(1597,13422329873),(1598,4685936901221664596009),(1599,562985691240636452),(1600,1135024762163830806),(1601,30790016950294),(1602,116560715817044),(1603,14462675234789779685392),(1604,869297544567750809),(1605,1927017100693637863179502787624964),(1606,15033172026),(1607,963140927015837300539846164486),(1608,92367433007157),(1609,76169411041232688092774554),(1610,1067456478330593434),(1611,562985691307745321),(1612,116556688695321),(1613,1035941175671111782),(1614,72846340934460285912662152),(1615,15704506459),(1616,75264524574546076341141640),(1617,138554371817629),(1618,959370087072440473),(1619,1121513417821560985),(1620,7248191533),(1621,869295345141883030),(1622,3136185203653248942086),(1623,1724175665335251888982071854546948),(1624,14124447072712326717601454937149063172),(1625,131405465313438),(1626,72845197051658138817970329),(1627,572019281995685929),(1628,70125113957525223174865049),(1629,70125667485961969869537416),(1630,1139543212849717450),(1631,3800281511003091705892),(1632,4706088545755149233812123208401032),(1633,1135013769598091391),(1634,1135020367473262716),(1635,9298023808193998979221),(1636,65289410679062857111486612),(1637,9298167941526634266821),(1638,53331682893849),(1639,490939092386095124),(1640,571992890562502694),(1641,131956429430987),(1642,1071986469458370735),(1643,1135030265628467356),(1644,76171182081805395611517137),(1645,10323059660070949977251214507322943974006377725956),(1646,5704753181),(1647,5704523805),(1648,382841706615603229),(1649,5704917069),(1650,7158147437602473156633),(1651,292768064398032925),(1652,572019280922140734),(1653,102265051635863),(1654,1139516821349032106),(1655,1135030265628426413),(1656,3800421123141765767193),(1657,51682885427231),(1658,60480052453455),(1659,14228709573),(1660,436899197472923673),(1661,9187564039926839845057),(1662,9187451432341821792308),(1663,12080619572),(1664,102266662019124),(1665,16912908340),(1666,70126220762165797121712264),(1667,5192893617573557357036902855041192),(1668,123159329726664),(1669,128654941085748),(1670,77380144655277889710039200),(1671,77379554490087314971697305),(1672,88255385108873683681992741),(1673,6715425557287482589209),(1674,986391685037899933),(1675,12080341044),(1676,15704948788),(1677,1058469622188695724),(1678,7637866384454172639403),(1679,119860459299015),(1680,572019281995948105),(1681,1139547610694770881),(1682,1153060608600137909),(1683,860289794953273506),(1684,16913399920),(1685,927843789497942074),(1686,14631256122),(1687,16913219711),(1688,14630764669),(1689,2064602),(1690,138551485546642),(1691,572017632124346423),(1692,954871434978828435),(1693,1139541563380416668),(1694,1080969471201894455),(1695,1067456477927940244),(1696,9445872488607349317780),(1697,103915929772194),(1698,14698586284),(1699,9335137999664885350570),(1700,3758530605),(1701,980481456408879727592509407236),(1702,65893836438640557743071303),(1703,119861129748566),(1704,139102516650171),(1705,14362042454),(1706,139101912670395),(1707,112163139592379),(1708,65893504672012992762839186),(1709,846777897163497635),(1710,1139547610694721729),(1711,8633941001195530043449),(1712,112163139592373),(1713,846777897163399321),(1714,77380439852725414145786025),(1715,76473745636633229967982779),(1716,56826302738952798155849876),(1717,8191327264457946112150),(1718,1080961229026295973),(1719,963883581633183830),(1720,7600954881358488158366),(1721,633898146676441610717519790248),(1722,14124589081765086717061592231679492102),(1723,131406606360739),(1724,927837191622869118),(1725,77380144857966262831538351),(1726,869298094726373530),(1727,58337459986447837458366600),(1728,1000289404063883448084546781216),(1729,7121298996997542584470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e26c2c1551935 0x34c5b74d87957e 0xfce3f083f29b13 0xc1a3f0c7d305a1) (w 0x15145564d8b83f6 0x363627b8d60955b 0x358a682c1f71a09 0x11126b1c06d1ac2)) (q (w 0x363e22e84b909d2 0x2e2423f818514c1 0x142c51e83150622 0x1d4251ec20d0c6a) (w 0x722530c3cb0d36 0x554216843106aa 0x16d42d4882507ea 0x96a6c8c56b078e))) (q (q (w 0x35e26c9c2e50c9a 0x1af431a4d79801e 0x46a6cbc20b1b2b 0x36660d4860b030e) (w 0x42a687c76f1a1d 0x1022056c195015a 0x6541c74d9b857a 0x286468a41958336)) (q (w 0x19c4348878b1a2b 0x1b4266880e9b3b 0x36863978cc49b3f 0x133451c4da39af2) (w 0x36963978d789473 0x2daa1dfc3bf00d9 0x2e644da4b6b8e5e 0x36a639b89ee9b4f)))) (q (q (q (w 0xd9406c4dab93fa 0x36aa6d6c2ff060a 0xb7c14e4b6b96d6 0x36c62a789b49b5f) (w 0x36ce397873113e1 0x36d638a822b03bd 0x36de4d18ac513d1 0x36e64f184751339)) (q (w 0x270c4f78b4513cd 0x36f639b89e09b77 0x27626dbcdb71389 0x36fe4fb89bf0bb6) (w 0x37064958c2f128d 0x370e4ea85db1375 0x27726e2c72f1b81 0x371e4fe89c30bb6))) (q (q (w 0x2c864948b211289 0x27d26e4c36705fd 0x356a6ddc9a11b76 0x2b544a34d5b86ce) (w 0x27f44958b651b97 0x373e39789e69b9b 0x27b2648cc91128d 0x1cbc4944dd18e6e)) (q (w 0x36a63978da89ba7 0x24fc6eac1ef1245 0xbfa591c62b1646 0x37666b08dd7869a) (w 0x36a6edc6ab14a5 0x377609e813f02e2 0x26a6efc1eb12ed 0x27ba6efcddf03d6))))) (q (q (q (q (w 0x2ebe5d789770e7e 0x19c26f0c76f0e15 0x25da6f1c2c10572 0x379e4518de58e76) (w 0x294a6f4cdb31b55 0x26bc4d589190d5a 0x27aa6f5c9ad129e 0x2bbc4fb4ded8e6e)) (q (w 0x19ec4fa4def93e2 0x11a2554caa913de 0x27c26f8c4af09e2 0x25c26f9c9790e7e) (w 0x37cc6fac73b0e6e 0x27fe4ff8a049be7 0x27fc4ae83251315 0x281645b880a93ff))) (q (q (w 0xc020ffc1ff0539 0xcac4a34df786ca 0x1c2c32d4df992c2 0x1cdc4c34dfb8ee6) (w 0x4e418c81409bfb 0x25a458b88f68273 0x380639d89689bff 0x27ea615cc2b128d)) (q (w 0x38164ba8e038e76 0x381e4f8873113f9 0x19ba59fcd61167d 0x1cd44fe4e098582) (w 0x27e2705cde712f2 0x383e4fd8e0d8e5e 0x35e2708c2f7128d 0x34ae6958e138e76)))) (q (q (q (w 0x1cbc6e0cdc113ed 0x385e50c83049c2b 0x38660b7819702b1 0x168a70dc54f1365) (w 0x33ac2d14e199c32 0x1dac63c4ceb8ae2 0x35ee1608d7a9c3b 0x33aa70fcd610601)) (q (w 0x11a43df85b10aae 0x378c2054ceb89ee 0x12c438d85710336 0x37cc27b84a519d6) (w 0x382438d840a99d7 0x37cc675819f0b36 0x2adc00a8e1899d7 0x2ee40074e19957e))) (q (q (w 0x16bc7054bb984d6 0x14640084e199c32 0x377a28ccab7002e 0xc6418d8b3f04a6) (w 0x19cc057843d0512 0x102c20388170a42 0x13dc23184b30c02 0x156c2d2859d19d6)) (q (w 0x14646a28bb90b5e 0x38642cd8e09033e 0x148400843199be6 0x382418c8a0b080f) (w 0x37cc70c819f0b36 0x14661a883028633 0xc1240bc54f12cd 0x36259fc17902f6)))))) (q (q (q (q (q (w 0x33ae18282ff06a2 0x24326efc5ab00d9 0x38864a38e199456 0x7ac4bc4e23936a) (w 0x389e19a8a3e9c4b 0x1b7a2abc5571089 0x21162cd866f0a42 0x1b7a714c19b1079)) (q (w 0x9b4338867509a6 0x2e844854e2b9bc6 0x66c0cf85709c5b 0x214a717c71b0812) (w 0x21c46bc88d71572 0x9b433a84d31ade 0x10040e5813916d6 0x1dcc6bd8e2f0e3a))) (q (q (w 0x16942ab8319088e 0x35142d7855b0b62 0x12bc25984a5156e 0x4e627b84630c96) (w 0x2c8c1368bb903fd 0x2d8470b41ff9642 0xfe41d882e303fe 0x13dc223813907ee)) (q (w 0x16bc6a2855b0632 0x12542044139956e 0x19c20ffc71b1c5e 0x19746f4826d0c76) (w 0x2adc6a285af0272 0x195c23141398632 0x35147158de8892b 0xc6423186510b5e)))) (q (q (q (w 0x2adc27b8139092a 0x282c36780108273 0x4e40cf8de91bc6 0x155e2918010895f) (w 0x168c1c28a291bd1 0xc6409c8441095e 0x2ae62a78da6895f 0x9b433a4b61888e)) (q (w 0x12bc2b58b6116d7 0x12be09c84410632 0x12bc5b0c5af1bd1 0xc642578d4516d6) (w 0x26b2257c1390882 0x38be2a789af15de 0x101a257c4af088e 0x282c1c285a3033e))) (q (q (w 0xe1622086751bc6 0x4e41c28b61095d 0x194c23141398632 0x13dc5b08466880f) (w 0x35143278e2a895f 0x101c18c846708c6 0x101e25784f70272 0x1d42231c56b1bd1)) (q (w 0x148a257c3bd0e42 0x12bc6f4464f8be6 0x101c1c2813908c6 0xd8c18041398632) (w 0xe162e785a28633 0x101e4f186b913d5 0x101c35786ad13c1 0x118e2d28ab6880f))))) (q (q (q (q (w 0x2512505c5af156d 0xf744c64e3183de 0x312409e4e3392ee 0x25d2449c1411126) (w 0x2b144d04c498e76 0x21aa71ac9c313ce 0x9ac33a4e3794a6 0x9c613886709c73)) (q (w 0x38ee4b183e31291 0x242c2b280e712bd 0x38fe0fd82fe9c7b 0x1b7a720c63513cd) (w 0x1cec4b74e438112 0x391e39d89729c8b 0x23d2724ce450d5e 0x19d2725c32b0686))) (q (q (w 0x2562726c66f0576 0x37d46f74e4f8e6e 0x2a605480369ca3 0x24326ffcdff1291) (w 0x2714729c961162e 0x1f163e281f29cab 0x395e31586270d0e 0x264272ccbdd11a9)) (q (w 0x396e4d589a5158a 0x1bb272ec47515f1 0x241272fc6f10502 0x94a730c9bd162e) (w 0xbfa731c04306ee 0x301c4c44e65869e 0x251c19e898e980f 0x25b42ed89689ccf)))) (q (q (q (w 0xdd626983749cd3 0x39ae01b80390049 0x25e2736c2d70539 0x2c41824c119822) (w 0x35841af82fe9cdf 0x39ce2a789ac9ce3 0x36273ac73b12d9 0x39de18282ff06d2)) (q (w 0x24ac4c7887d12c1 0x257a73cc97913d2 0x279c4fa8929196e 0x39f65058e0a9cf7) (w 0x39fe3378e4d0dbd 0x4ce182813305fd 0x385a740c3af182d 0x351459aca19166a))) (q (q (w 0x4e455b84f70ab6 0x9d41c74e839cfa 0x26141f189569d0b 0x34f669e895a9d0f) (w 0x3a264948ad51289 0xb0a718ce311251 0x15a44864245848a 0x39ce3988e728587)) (q (w 0xe3a134c26903bd 0xf8c4c34e8b82aa 0x2c8c5904e8d92b2 0x248435c89229647) (w 0x3a4656289c49d1f 0x91414e4e938b9e 0xf8c4c5424584ca 0x9947364e9592ba))))))) (q (q (q (q (q (q (w 0x7bc48c4e6d8762 0xabc2164e97926a 0x1cbc73d4e99870e 0xebc1b18e989d37) (w 0x17cc2fa80109d3b 0x3a8606c88909d3f 0x4e42ce88c31cf9 0x16744614ea389ee)) (q (w 0x35141368e0a9d4b 0x3a9e75185af1452 0x15ac6d8872f1c35 0x1bfc3a84ea984da) (w 0x36c439d88168dff 0x3a9c7548eab888e 0x3a8e75184471452 0x167427b81391185))) (q (q (w 0x3aa658d890a9d4f 0x3a8c2d78ea7175d 0x111c7398e1a975f 0x37ca5d7cbaf1d46) (w 0x3a8c2ce8139054e 0x28325d7cbaf0ad6 0x1d844164e738356 0x3a8e6ab838a905b)) (q (w 0x24ac4f88ddb12c1 0xa3433a4ea793d2 0x3abe32984689d5b 0x19d4758c59f054d) (w 0x3ace6a2826d1a8a 0x39f474184951646 0x16bc27b8139088e 0x2c8e5b58e0a892b)))) (q (q (q (w 0x351424a8de90882 0x176c4de44958b5e 0xec01b85709d07 0x155e13285569d6b) (w 0x37a275bcb6b1bd1 0x117c73e8eb39d66 0x16bc09c84950cb6 0x16bc5918d44892b)) (q (w 0x37a424a86530f7e 0x4e475944958b5e 0x39fc6f447bf8b5e 0x11042d181590116) (w 0x16c43df8e7d002a 0x12565d784950b5e 0x1efe48c820d129d 0x205a591ca191ced))) (q (q (w 0x304240bce1b0e6a 0x2afc75b4b7796ee 0x2ebc66585ab00da 0x205c27b84951cfb) (w 0x36b240bc495088e 0x39fc6f94eb383f6 0xe1a75cc1590116 0x3a0a2abc6f90aae)) (q (w 0x155c3a84e838e6e 0xef46f884a50272 0x205c2d181550ad6 0x2afc27b8467175e) (w 0xb541224557892a 0x19742e485230022 0xef45b581550aae 0x15ac6f884a50272))))) (q (q (q (q (w 0x119c5d788170b46 0x91624a8abf09ee 0x37cc514828d0dfd 0x119c40b82450ad6) (w 0x129624a8abf09ee 0x22c2528e7f1c5d 0x54223824502b2 0x2ebc40b85a30b6a)) (q (w 0x125455f84f708ce 0x205c257856a82b3 0x16d400a8eb902b2 0x119c7578abf0b46) (w 0x5645d7849509ee 0x13dc73e4159902e 0x91475b8d44848b 0x4e41228d451d62))) (q (q (w 0x192c71741399c16 0x111c55f846916d6 0x16bc2b5815909ee 0x4e42d78eab0272) (w 0x440aa85a28273 0x125614b83d2848b 0x26344af8347147d 0x12964f3892913f2)) (q (w 0xe241c682b904f1 0x148e59f8cea895f 0x422abc06b19dd 0xa5c6a244cf899e) (w 0x205e1538d448dff 0x242a5d7c5ad1c2d 0xfd46c14cef8696 0x377e2d38dde9b07)))) (q (q (q (w 0x33525bdcde316f5 0x3461f4e2f8da2 0x358e1b08d62987f 0x2d1e1d88b4704d1) (w 0x173250aca15010d 0x377c0bd8e7d89da 0xa9c1c485a31a8a 0x12142224eab82ae)) (q (w 0x19c415f86de9d5f 0x289c13a81df09a6 0x19bc28f8e7e9d63 0x3a75bc4d5088a) (w 0x27ea75cc40107fe 0xec450d4e959d2a 0x26343578d369d77 0x34a439789e712be))) (q (q (w 0x244c19a89489d7b 0xd041a588f29d7f 0x24d4195894e9d83 0x24cc195894c9d87) (w 0x3b1e07b80369d8b 0x15c2503c585140d 0x259a764c5f10af2 0x31e46ef4ecb8e76)) (q (w 0xbea63cc76f0a8a 0xbe217dc0c1073e 0x1de4561cd4b1586 0x18ac2288ad51792) (w 0x1a326a5c1ef0682 0xd0402f88051a92 0xf9c59c8a04900b 0x3946a586c3100a)))))) (q (q (q (q (q (w 0xd043158ad509ce 0x352456140e583de 0x18ac2288ad51792 0xbe2402c1ef0682) (w 0x1a3440487950182 0x9ec2b54a058682 0x16bc27389ad140a 0x248c56a81ef0c56)) (q (w 0x1cdc46e8859127e 0x2b0e3718de90e8a 0x352e3b781c51559 0x189a766c1b10c21) (w 0x18da767c4590d12 0x826001820908fe 0x15c2768c5e11851 0x18dc18b846b01ba))) (q (q (w 0x220400e4ed3841a 0xa041438789047e 0x3b443ce887b03da 0x177c3ac83e51792) (w 0x21ea440c3470bc2 0x82c6148ed59672 0x22043a986351792 0x17841a385af135a)) (q (w 0x15ec4eb89870bbe 0x197c24d8de90b52 0x278442c889b11ba 0xeb25e4c7371246) (w 0x55c67583ad8516 0x3a345368a7702a2 0x283276bc3bb07aa 0x300651782491802)))) (q (q (q (w 0x300255cc4591571 0x1b0c3628ab91daa 0x31b44b88ed70eb6 0x275c4c383470e76) (w 0x37a43a285a90af6 0x226c46e82ed135a 0x2ae649189e110b2 0x5662238b4102b1)) (q (w 0x1cdc5e48b611571 0x1a4c6ef4ab99586 0x8225a0cc791587 0x162c6874bc994be) (w 0x3b5e1a08c7098f3 0xc431b4ed9916a 0x2d044c640338066 0x26cc40280e50d52))) (q (q (w 0x1b8c76c872f128a 0x3b6e0198a690cc2 0x3b761c3826d1bbd 0xf7420d88bd0722) (w 0x3b7e04b809507aa 0xe1c770c26d00d9 0x2ace6b083f51566 0x25c04a8edf0831)) (q (w 0x3b7c6ec88c09dbf 0x8f40f0820d1172 0x3b7e04b8093181e 0xd2c4608c791159) (w 0x31e62a28edf068e 0x386e4d984591c35 0x386c2f58ce10f35 0x18ca771c9b31386))))) (q (q (q (q (w 0x17a47714ee58ea6 0x3b4c4af4ee39386 0x3b5477185790e36 0x3b4e0198a690b9e) (w 0x9b40fe86db0609 0x28641c38b290712 0x18d2719c3d51c66 0x2c0a771c20b0d8a)) (q (w 0x294c662895f037e 0x1aa437d86cf0da2 0x6fe3b78d611682 0x263471983471da5) (w 0x31e43978ee3037e 0x173c55c8edb0b4e 0x2f243ce46fb8cbe 0x176c2ef85e11da2))) (q (q (w 0x2c0e771803314d2 0x8345e4c71b12bd 0x21ec0f682810472 0x371c4d989dd1606) (w 0xa0624d872f11d2 0x252c2ed871b12fd 0x14d43084c799306 0x3b4e5e48dc6998b)) (q (w 0x197c14083350e5e 0xa066e78dd30df6 0x25b437dcb930ad5 0x323276dc3d507ba) (w 0x126c5818c8d8e76 0x220476d4b038b52 0x21ec0198a691672 0x3b6e2bd89829103)))) (q (q (q (w 0x1e7452f847f1dc9 0x3b6c2ed85df0bc2 0x7b431584511102 0xcc2d4849b1606) (w 0x184446a48819dc6 0x2204581c099012a 0x138c31348818b52 0x30160d98c050c22)) (q (w 0xf541ee86fb12cd 0x3b9638d894e9db7 0x176c4d28edb147e 0x15ec4be4edb9352) (w 0x16a44408edb1dcf 0xcd42bd8c789103 0x22062d48881068e 0x2dec1c681551881))) (q (q (w 0x9b41de8b330942 0x244a63cc68f0ad6 0x220463c8edb8e76 0x2dec6c2838c9103) (w 0x15ac13683bd0942 0xa044408e450d1e 0x2512140cab90cbe 0x2832440ce3301ca)) (q (w 0x924517841702fe 0x270c70d856519c2 0x28fc361895f0e36 0x3944a28e330eb6) (w 0x169c33086e30e5e 0x1034771803314d2 0x220476a4c798e76 0x19843718c791896)))))))) (q (q (q (q (q (q (q (w 0x10340198a690b4e 0x3b7c76c488191d6 0x5447704c798b4e 0x386e1c48d85870e) (w 0x2d044a286a91009 0x169c397898d037e 0x2204475803314d2 0x2ae432f828118f2)) (q (w 0x220639788e8900b 0x2d066b08d85142d 0x169c4c681bf1289 0x20141a383410e5e) (w 0x30020dfcab90cbe 0x1cec3ad8ed50d86 0x182427f8a1c900b 0x20141f387550c66))) (q (q (w 0x32340728c6d179e 0x198424d86e30e5e 0x3b8c0198a69068e 0x2ae432f8e5911d6) (w 0x257a072c1bf0502 0x2d0455983d5147e 0x2b546a48a04900b 0x21944a28e311683)) (q (w 0x257c51e8af898f3 0x2c42288307069a 0x289c0fe85510a9e 0x20140358691099a) (w 0x126c3718c79075e 0x31e645288650cc2 0x1ac59481fd152d 0x251455983f5075e)))) (q (q (q (w 0xc8c19a834112be 0x1cbc4c68bcf18f2 0x39455c865f1bce 0xa040df8e5911d6) (w 0x2e4c1df40e59ba6 0x167c1c641bf9c36 0x31e627f8608877f 0x182c304827b1601)) (q (w 0x18ca580c56b0aa2 0x38ce3618d8589fe 0x2f3c72c8b010c12 0x3b6664686e314d2) (w 0x1be413683bf1a8d 0xefe0038b570ad6 0x18ac1cf84e71015 0x2b541a382f50ef2))) (q (q (w 0x24d474b8ee70ef3 0x23244238967077e 0x126c371873b1db2 0x16a42d987450cc2) (w 0x18a460481269a8f 0x1a3476fc6271db3 0xcf46a487951012 0x1d1433086e318da)) (q (w 0x20be4588875105e 0x245243ac00d1881 0xefc487882f0af6 0x247c39d8bcf1226) (w 0x16cc2d48d471232 0x138c7198b00905f 0x392580c54f0c12 0xa0455c865f105e))))) (q (q (q (q (w 0x7bc1a08b4081cb 0x2f3c4b783bf127a 0x373c3a285b30e76 0x236442a89211356) (w 0x2ae433086e301ca 0x28641ea8e1a81cb 0x25c20c42818832 0x294c76943bf812a)) (q (w 0x169439787531252 0x386a417cdcf01ca 0x281c7544b419432 0x38c43bc4c41931a) (w 0x24a44c68c41128a 0x1cbc646886511d2 0x7411f47798cc2 0x281c67788049883))) (q (q (w 0x139c0b28422900b 0x18ac6a482f905ea 0x2514718834115aa 0x21944748929100a) (w 0x10346f3873b0e5e 0x197c2d686e30ef2 0x3942d28139105e 0x35123bccdcf1572)) (q (w 0x3943bc88058d26 0x39607285af1572 0x21423bcc4d51d5d 0x6ac306482f9666) (w 0x214650685350c1b 0x3255cc6c319e9 0x29d41c785fd04e6 0x19ca677c1571d56)))) (q (q (q (w 0x30fc26986cf149a 0x3832526c40107fe 0x28a44174cf581ca 0x15ac37c826d1806) (w 0x31aa37cc0070ea2 0x262c4f2895d1d2a 0x29340df482f924e 0x16cc37c8943105e)) (q (w 0x30fa4c5c0e519ea 0x6fc0cf83ff0942 0x1be44a1898b105e 0x31240728cf50b66) (w 0x1be667a857b01ca 0x28bc27f87f910a1 0x3642417cc6d0c12 0x3742171c56b05c6))) (q (q (w 0x374237cc0e50df2 0x39437c8cf50d1e 0x9b40fd829c81cb 0x207a37cc3b705c2) (w 0x2ccc0f081f514b2 0x29044d9498b853a 0x77a4f2c72f1342 0x29360fa8c0315a6)) (q (w 0x2796072865713c9 0x19d2569cd1500d9 0x5442d14c49899a 0x28640bc830698d7) (w 0x38bc1224cf580da 0x2b4a68ac4d50942 0x30540064c499892 0x8b47314c159d56)))))) (q (q (q (q (q (w 0x22bc60a84010192 0x1dcc2a3870b1af6 0x168c1d8829709a6 0x330c0ab8eab1666) (w 0xb84136806b1a2a 0x29342e78d450df2 0x16946e78d4504da 0x1be6072865713ca)) (q (w 0x1334457c17900d9 0x330e2668a26949b 0x1cbc4d08ac11365 0x1be433c86931a8a) (w 0x221237cc0e50cae 0x71421a4d4789aa 0x9ac14e4dd186d6 0x2c3c4074e0d83ea))) (q (q (w 0x379a718c4d5088a 0x1b4413846f98df2 0x37a2138c4a1001e 0xedc71f46f98df2) (w 0x398e6ab8e1a9c67 0x16944f24e9587ea 0x3ba62d88e309dcf 0x1c2c6fd841f1665)) (q (w 0x9b4601852510ce 0x3514304869305c2 0x1d6c35489dd0cae 0x279c0ac8ee907aa) (w 0x1cbc37c80e513ca 0x554138441f9dce 0x219c40e8e850dea 0x3ba471a841f19de)))) (q (q (q (w 0x195c39789e702b2 0x379c4f286f901ca 0x1be61ea8320883f 0x21ca20fc41f1bd1) (w 0x9b4706898b1666 0x34542b583bd05c2 0x29044b3498b8d1e 0x37ee39d89e592ca)) (q (w 0x3b9e4c985db132d 0x279432b85af1315 0x39432b85af0e76 0x2dac6fd498b883e) (w 0x1a3c2b585af0b36 0x107c072898b0cae 0x2796228854e9317 0x1cdc4cd4dfb88fe))) (q (q (w 0x1cdc52089ac9dd7 0x195c4c585af1dd6 0x94a072c41f01ca 0x10c220fc35f03f6) (w 0x2f0a4c5cd5707ee 0x235a5e1c78b0da2 0x56425b48d78022 0x10c430a81c5008e)) (q (w 0x3bb613283868c2b 0x20aa777c2b90711 0x9b468a8c031666 0x35e40aa838c9de3) (w 0x3bc413686cf0da2 0x16ac6ef878b1de3 0x20ac1398b329de7 0x39f277ac2711af2))))) (q (q (q (q (w 0x20ac05785a302f2 0xe241c6819b04ea 0x9b41c64e7d82aa 0x55473e8d451def) (w 0x20ac2698a949cfb 0x345473e82711dea 0x29544a34e7d9de6 0x5e44da885f0c52)) (q (w 0x19e4349878b1a8a 0x22a443488ed1cfa 0x381c39a897913fa 0x3944fe898f13f6) (w 0x7bc32b892a94ab 0x399c52082f51346 0x2a544154e07928e 0x381c50c84ed144e))) (q (q (w 0x27c40bd878b1a2a 0x26d44fe83910e62 0x38e44154a9593f6 0x20a73ec59f02ae) (w 0x35e460a820304d2 0x1c2c35486d10c6a 0x39f42d184d30a8e 0x2c40f7892b0cae)) (q (w 0x16943b982f705ea 0x35143498d1500d6 0x399c4fe873113e2 0xa5c14983b7128e) (w 0xe444fd8a951a8a 0x27a44fe8a551146 0x39f477b4a5581ca 0x1a3c68a856b152b)))) (q (q (q (w 0x23b466e82489cfb 0x14244174ef990d2 0x2142417c6bb0c66 0x300402f87f90312) (w 0x2cd2600c78d145e 0x59c20b80b107aa 0x365c4178c010362 0x126c32b892b068e)) (q (w 0x22a443488ed0dc6 0x59e176827b06fa 0x55c0b38eb30cbd 0x19fc1768ef90286) (w 0xdf44da827b13f6 0x385a0a1c0e513d2 0x50c1c6828b1496 0x50e07289b50e8a))) (q (q (w 0x1fe442885dd0411 0x28bc01f87e90ef6 0x114441782fb0f1a 0x24ac64881ef1b2e) (w 0x302452089a30cae 0x50c4a38e6702cf 0x26d413d89df0cfe 0x16cc2b585b50b52)) (q (w 0x21a447686e30b5e 0x263c4f489fb1152 0x59a0a1c0e513e2 0x22a443488ed0dc6) (w 0x27c433f89470dba 0x39473e814282cf 0x28c291420994aa 0x18a422881e10056))))))) (q (q (q (q (q (q (w 0x1e54404868d0a9e 0x148e1ed8a1c85f7 0x184420b850107b2 0xbec63681b1072a) (w 0x784058851885f7 0x30143158555121a 0x21f44b082fb08b2 0x126c32b892b068e)) (q (w 0x22a443488ed0dc6 0x268a17dc9df136a 0x27a417d88519482 0x9ec4bc8745131e) (w 0x381a17dc9fb136a 0x25e44c789470726 0x6ac6624c01936a 0x1e34517805f0ff2))) (q (q (w 0x18442918416998b 0x20bc66281b1072a 0x195c49583471b2e 0x21a447686e30936) (w 0xbec33f88511152 0x15ac4da827b1802 0x263c4f489fb0b5e 0xbee072897913be)) (q (w 0x82652a85a90412 0x295410483bd0ad5 0x16cc0038c008a47 0x148c417c9fb0b5e) (w 0x8260728a550412 0x148e4fe8ef31b65 0x21a44768cdd0751 0x76c6244a5586fa)))) (q (q (q (w 0x28f453e4c0183fa 0x3004183834d12c2 0x19e422885510162 0x23b452a87490a9e) (w 0xbb420688a910d2 0x1cc44f88ecf075e 0x29564f4892b1896 0x13ec0ab8d151055)) (q (w 0xfd45598d7d1652 0x126c52a4ab3875e 0x295610480e50cbe 0x2954662c65710a1) (w 0x313452c4a5581ca 0x24ac32b89a3189b 0x258452a8323066a 0x155c39889f11566))) (q (q (w 0xebc4fe89fb0a46 0x148e07289b50412 0x27c4774878b1529 0x16c46a281590e62) (w 0xebc2918a5593d2 0x148e07289fd0412 0x2b540f7874705e9 0x29044d186571256)) (q (w 0x33144954a95928e 0x27f44fd8a950682 0x148e0728523128e 0x36cc1d886931de1) (w 0x82429189b51a8a 0x330a291c0e513fa 0x148c4514ab38d22 0x822291c0e513fa))))) (q (q (q (q (w 0x2f0a104c5230af6 0xe3456985a102a2 0x251a291c5a704e6 0x22a443488ed10be) (w 0x286429145a193f6 0x26d46d985a70b42 0x16942f985f51af2 0x3612291c98f13fa)) (q (w 0x28bc3fc85350a06 0x26d47678c6d0c12 0x16862e7886911da 0x24345038c97128d) (w 0x148c4ef85a11636 0x263c1a381591896 0x173c4f489fb0dc6 0x39449589fd0412))) (q (q (w 0x29f2291c65f0936 0x3a6430a834d08d6 0x17d46bc83f7075e 0x1b446f045a18be6) (w 0x185616e867916ca 0x185449585a11b95 0x1dbc2a28d7905ba 0x27f410485f30bea)) (q (w 0x168629180e50cbe 0x17ec0bf87a71389 0xcd41068d79062e 0xe244b083d507ee) (w 0xbb420685cf1afa 0x20aa30ac3af1736 0x55c3c58e3104e2 0xebc5cd861502a2)))) (q (q (q (w 0x251c1a08a9484e3 0x1cc430589f104e2 0x27a44fd89b502b2 0x9c610485cf01ca) (w 0x3bd230ac3af14a9 0x2dfa3d3c5fb0bfa 0x1e9c4e282631626 0x355c09c862b1dd2)) (q (w 0x16b433c86890d16 0x37340f7834115aa 0x9c42a68615128e 0x23b429185a113be) (w 0x173c4f489fb10d2 0x39449589fd0412 0x27f4451865f0936 0x17c4749427181ca))) (q (q (w 0x195c4d189e90a47 0x168613880e50412 0x17c64da84571b61 0x19ca30acb1b1219) (w 0x9cc402870b188e 0x17f46bc82db0da2 0x3a4439889f10bf6 0x27f44f485f10ee6)) (q (w 0x9c432b89a30b42 0x228c07282090b9e 0x20aa2d0c0e513fa 0x3ba43688cef103a) (w 0x17f46bc83f71b66 0x173c74889fd0bf6 0x27a44d18a41136a 0x195c0ac85a11146)))))) (q (q (q (q (q (w 0x82407289fd04e2 0x50c34d8b6a84e3 0x8241dd856b0b36 0xd1c0b3414384e2) (w 0x3b520b3c9fb1256 0x198437d8a0507aa 0x7bc56a84e702ce 0x1b8c0a189471922)) (q (w 0x27a43a2886911da 0x277c4958347136a 0x263c4fd82710b52 0x20bc17d416781ca) (w 0x16a40b3827101ca 0x15ec13885af04e2 0x50c6f9416784e2 0x1e54404868d0cc2))) (q (q (w 0x21a4476898f18da 0x173c5f58a59050a 0x277c56086e30e8a 0x26d410482710a46) (w 0x27a40b386571346 0x2fc24f414381ca 0x251c0f485530172 0x1e343c887890286)) (q (w 0x2b046368beb050a 0x115c29189df14b2 0x22a443488ed136a 0x8bc10485cf13d2) (w 0x263c0b386571346 0x15ec13885af01ca 0x2ccc6d640e584e2 0x377c50c81fb04da)))) (q (q (q (w 0x270a0a1c5ab0b4e 0x7ec6ef41678e5e 0x50e0a18de88413 0x154450c81fb1cdd) (w 0x197447585a71bbe 0x1cec47b427181ca 0x5c40b98300850b 0x9c61388de682e7)) (q (w 0x257c06e87570625 0xcf438d8ec91d7a 0x2a2c4c6894508d6 0xbee7078d290e5e) (w 0x1e343bd821100bd 0x25140f38c090182 0x1abc6398a87131a 0xcc55c8d290e5e))) (q (q (w 0x8c22c84510aa2 0x9ec17d81670a9e 0x39432d88eb1bbe 0x9c62d28dcf04e2) (w 0x1e3217dc3e31791 0x1bbc0c58687016e 0x1fa43c182c90422 0x114423f87eb0fde)) (q (w 0x2de2f085510a9e 0x157c17d875b151e 0x23a445288650936 0x62e4fa86af17f2) (w 0x3af43ad834f0df1 0x62c6408dc701ba 0x1abc5458a870406 0x1cbc4fa898d13ba))))) (q (q (q (q (w 0x2da0c5cdcf11d6 0x2de3578bf90bbe 0x157c05b871b1d79 0xf9402f40b78936) (w 0x59c3ad8ab903ce 0x35243c680b71b8e 0x23a44528865116e 0x26344a2833d0c6a)) (q (w 0x2a2c4ee86af17f2 0x373c475872f13ea 0x196c70782710316 0x15c205bc0e50cba) (w 0x40c75e8dc70aea 0xd3c1c68b33032e 0x38cc1db826d1682 0x2c6a081cd4500d6))) (q (q (w 0x242c6d481030b9e 0x2a2c6f28a0708d6 0x27d44ee898d02b2 0x2d6c2b841038e5e) (w 0x3b4c3ab85750317 0x1e3217dc5cf1b8e 0x59c55c805f18da 0x1d6c1f383e50e36)) (q (w 0x11ac6a482fb1d7a 0x251419e8bf91516 0x26344ee86af0206 0x27d443288a511d2) (w 0x9c405b8dcf0e5e 0x394707865b0cba 0x40e13a81de816f 0x94a138c32b0625)))) (q (q (q (w 0x82454b449f813e 0x148e1af873b12ee 0x7142c5804516d9 0x28ac48545a186d6) (w 0x197429189450b42 0x23ac39780b70cb6 0x86c6bf452381ca 0x148e2d285228437)) (q (w 0x374187802512bd 0x27d22d0c3d50406 0x363460b465f8e5e 0x336458f468b9b12) (w 0x173c32f81591516 0x1143458dcf0afa 0x395c228847e8df3 0x309c3ce805514be))) (q (q (w 0x35123d3cb2f042a 0x1e9c4bb89b31c66 0x2a1c38d895f0e76 0x177c2f08bf91516) (w 0x229447489dd1216 0x8bc357872f10ca 0xd7c176855f0936 0x197e37c865f1b9e)) (q (w 0xebc6778b2910cd 0x36a46f383d50ef2 0x1abc39781590eb6 0x197e32f8d291b9e) (w 0x3b4423582fb1365 0x8541098d491516 0x1abc2ef832b0c6a 0x279c4ee894512be))))))))) (q (q (q (q (q (q (q (q (w 0x1cbc43288a511d2 0x19e451346f98e36 0x14946698d350dda 0xf5425b877919de) (w 0x1d6c2358da91bce 0x1142be81591516 0x1be439789e70d5e 0x2dc291865f1a52)) (q (w 0x39432e865b1c1e 0xbec51588ea8df3 0x25141a18a8b08d6 0xbee6e7872f1216) (w 0x9d41c88b2503bd 0xf5467788671652 0x1d6c1018de70ef2 0x1abc543834302b2))) (q (q (w 0x279c485894513de 0x34a417d87370e5e 0x196c32e86f90cbe 0x39429180b71c1e) (w 0x15942d0875a85f7 0x371c4e186af150e 0xbec694872f13ce 0x148c05b80e50cba)) (q (w 0x16940a18978816f 0x2dc4fe865d0e6a 0x2a5c451414381ca 0x251c0c6898e85f7) (w 0x16862d289b48a47 0x168232fc90d1456 0x162c02281411496 0x148c32f836b038a)))) (q (q (q (w 0x197432d8143128e 0x2dc4fb89fd0d06 0x292c183414381ca 0x281c4da8b550722) (w 0xd9453d81e102b2 0x3944fb865b0cba 0x3662291c0b713fa 0x1ff43c485ef005a)) (q (w 0x2c6c3c68791171e 0xd243418c211d9e 0xb41d282048b43 0x2c408e8b55180a) (w 0x16844da85750aba 0x23b424d85970abe 0x1a0c1a48ae310d2 0xd3c4b042058366))) (q (q (w 0xe442ee830719b6 0x298c5aa8b1b0162 0x23b46108ecf0aa2 0x29ec0f088a910d2) (w 0x6cc341834915c6 0xe44164841a8b43 0x25843c28e6500be 0x47400d808f005a)) (q (w 0x23e45488ed045e 0x298c04780b1175d 0x8144e285a1136a 0x7840ac873512f2) (w 0x24340d9834914f6 0x126c32e822f0a46 0x27f44f48e0f0cb6 0x50c4ef80e513ee))))) (q (q (q (q (w 0x6344a3408f816e 0x1a0c4c7808f0287 0x2dc07289f713fa 0x29ec0f082fa811f) (w 0x8164fb89fd06be 0x29ec2a882f30e91 0xf540b642fb8d06 0x25846fc86a90622)) (q (w 0x77c101821d0c6a 0x22146a2452384ea 0x111423586330d52 0xfdc6bc45a189aa) (w 0x55c6778a7507f2 0x351232fc7791056 0x355a37ccb3304da 0x168441586f90b5a))) (q (q (w 0x25e40ac8de90a46 0x26d4314873503c2 0x23c102894705f6 0x27a44fb89fd0d06) (w 0x39432e8e0f016e 0x2de0fd806c811f 0x15ac2a880b11a81 0x349439b89ad0b66)) (q (w 0x16bc04780e50eee 0x2e7a102c08f0b52 0x162c1b280cf0386 0x16862d4808e8387) (w 0xd7c1e28e3f0ad5 0x1e16072865d0df3 0x3b42102c08f040a 0xa5c41c47a7951e)))) (q (q (q (w 0x16a43bb856b0b6a 0x1b7a3fcc0e5011e 0xb5469d86750a36 0x1e9a16ac6970096) (w 0xf8c5978d37042a 0x258c4b389490c6a 0x1cec43f896f12da 0x16d441c47a798e6)) (q (w 0x39404785a90eee 0x391c62d8e448ffb 0x261419e893c903b 0x11440e8252905f) (w 0x299c72487a6903b 0x391c40e832306b2 0x1fe43fe83bd0526 0x16bc2b585a904f6))) (q (q (w 0x23c072865b0cba 0x56454147a7840a 0x1bb429287f98d5e 0x197402287fd8d5e) (w 0x2076072865b0b16 0x2ef242fc5db1a6d 0x79c636875b07ca 0x275c4de85db035a)) (q (w 0x153a4f7c73710ff 0x25f44c38b5d09c2 0x138644188c1107e 0x15f4018802113dd) (w 0x13843fe86350c52 0x16bc2b5827b1a16 0x19e420380450063 0x23c2d087770ea2)))))) (q (q (q (q (q (w 0x196c10287a71bda 0x1e9c6de80e50cba 0x14fc6aa897089c3 0x207433d87f90e76) (w 0x1e9c6f68045011e 0x196c2c584e10cba 0x1ff63d38dbd01ca 0xc46aa867b12e1)) (q (w 0x101c6f6873b0b66 0x8143d3808f008a 0x1ff4270865d0cb6 0xc63d38dbd01ca) (w 0x184422c85e11439 0x2c40d185550c16 0x62270c13d027e 0x29744df877901f2))) (q (q (w 0x300c09c84e101ba 0x16bc2b589af0d2e 0x11444f88e10936 0x1aa42d489d906d6) (w 0x2c02270c6c50d86 0x16142be89af1b7e 0x2174470849b09c2 0x19ca270c5a913b2)) (q (w 0x27c66985490a2a 0x80c2358253096e 0x15ac16f86350c66 0x15223d3c1390b66) (w 0x11ac4df84b714ea 0x3740ac863314ba 0x7040a0813f02d6 0x1143d386950a96)))) (q (q (q (w 0x13842d489d906d6 0x293c6c1895a8f4f 0x3744b986350406 0x18cc23d847d0e76) (w 0x15f46df89bf0aca 0x23842d484e10f4e 0x16cc2c044e190ba 0x8142708dec8f4f)) (q (w 0x197432d808f0062 0x27c33944e181ca 0x334c2a482530a2a 0xb7c54387f90406) (w 0x8142d9856b0d2e 0xc42d4836b008a 0x39432e865b011e 0x2ccc73a47fd89c2))) (q (q (w 0x5845e8481d90b6 0x176c52e85510c16 0x21dc5998e0090b7 0x207642d881c90ef) (w 0x207444fc41d1d95 0x94c04f8a2910ee 0x9ec34b82df1c1a 0xdac206810d0ad6)) (q (w 0x1abc5668628903b 0x80c534881c90ef 0x16142be87a7150e 0x16a402282050ffa) (w 0x197432d808f0062 0x275a3d3c4e101ca 0xa8447347fd8e6e 0x1524378860909fa))))) (q (q (q (q (w 0xcc54387f90a4a 0x16cc2b5827b18e6 0x1ff4357840d045e 0x1fe62d480450afa) (w 0x293c1ea802512b1 0x2ae423d875b01ba 0x275c4de85db14ba 0x2a2c10188770cf6)) (q (w 0x1fe45348c73150e 0xc42d4836b008a 0x39432e865b011e 0x963d384e10d5e) (w 0x206407c8a4b0279 0x26ac2c082df1c1a 0xdac2d785b30ad6 0x138602281390ef2))) (q (q (w 0x13843bcc5b50a95 0x26ac13d885a89c3 0x1e9e42a85af0ad6 0x4fc23581a3004d) (w 0x5642b280dd0ac6 0x1142708dc31376 0x9e2d489d506d6 0x9c2be87a71375)) (q (w 0x27544f1840d021a 0xc40128dbd0b52 0x39432e865b011e 0xadc0ee822c804b) (w 0x16cc6aa8750804f 0x5661368b328063 0x10740ac8ce51035 0x19ba0eec2df1c1a)))) (q (q (q (w 0xade66985490a2a 0x26a44be8c1312cd 0xc41428d011456 0xa162d485af0eee) (w 0x7761368a2903b9 0x24bc270ca2b11ed 0x160444f81dd0e76 0x16bc2d9856b050a)) (q (w 0x81404780e50cba 0x1cdc48241dd804a 0xa145158b98850b 0x23c2d782859a16) (w 0x7760ee8025040a 0x16bc2b586970509 0x23c102802503ba 0x18a40938626804b))) (q (q (w 0x816093854e83bb 0x30244bc839b159e 0x251c45488ed0062 0x16bc4da42859a4a) (w 0x49a142c2850f4f 0x1de414247f98172 0xa164c78d251cce 0x1e5410b814508fd)) (q (w 0x1f243f4877b00be 0x74c0f987c10f8e 0x114416482cd0a56 0x1bbc3768b4d145a) (w 0x26d45ae8def0cfe 0x21a447682ed0b5e 0x27c4355867b1152 0x11244e2414593ee))))))) (q (q (q (q (q (q (w 0x12dc1ac857d12c2 0x28ac486804504a6 0x22a443488ed1852 0xb14164846b0f4e) (w 0x149429586ef169a 0x7840f481f10406 0x18a431a86ed088e 0x1aac0a2894715de)) (q (w 0x1ddc14289f10cf6 0x126c32e822f131e 0x27dc4fd808f0cb6 0x16844ef89e901ca) (w 0x1e140474145804a 0x28a44154285828a 0x1f0613681590f0b 0x20ac07b8bef16bd))) (q (q (w 0x94c4b0809f1452 0x1dec0eb82030426 0x18ac17a84510702 0x1144da88a910d2) (w 0x2c457d894706d6 0x7743428ccf0f1a 0x22a443488ed0736 0xe064a389b51812)) (q (w 0x1acc3728c6f1419 0x1f265e885648f8f 0x283440cc2110c69 0x1e342ee87c70ef6) (w 0x1f245e781dd145e 0x30438d89c514c6 0x37e42a7855108a2 0x22a443488ed0702)))) (q (q (q (w 0x251c604810d081a 0x25e441889df136a 0x9ec16f8e0d0f82 0x27a42d9856b0b02) (w 0x39432d865d13ee 0x168401289fb011e 0x24321c0c285028a 0xe0471145a19932)) (q (w 0x23c2d78025050a 0x18d415086ee850b 0x1de414243818d66 0x30240f94285811e) (w 0x1f4c3ea877b0f86 0x114413e82d103a6 0xe046f786ef145a 0x19ec454886916ba))) (q (q (w 0x1e9c4fb89f10d56 0x8bc0a2840d050a 0x944f4808f0cba 0x292c182402581ca) (w 0x39607c8036811f 0x25220a2c5651385 0xdac21942858e6a 0x1f562ce88168fa7)) (q (w 0x128240bca610ad5 0x1a6c453481b8f16 0xb7c215481d8ad6 0x216e1af8e1e9057) (w 0x333a43bc2830751 0x66c09f489f817e 0xa341e848a78322 0x134c44c43d189de))))) (q (q (q (q (w 0x25c63dd81b691cf 0x147c28d8445010d 0x28160fd8e6493df 0x28764968a2b11e9) (w 0x29564c3833112b1 0x24120b4c1690395 0x2262533c9d70366 0x3043fc4a839472)) (q (w 0xc5254ac5510ff3 0x250a566c0e70666 0x176c5624afb864e 0x2c4e0ec80389603) (w 0x4fc55e819b085d 0x24da58fc1c50b1a 0x223648d897f111a 0x34c1b485871125))) (q (q (w 0x2c9672289e89127 0x2bc25a6c72f13d1 0x1c4c0124af183c2 0x26d422b89a296b7) (w 0x42608480ae96cb 0x27c25bfc7150049 0x25e25d7c4070d56 0x2fc52d4bc38e6a)) (q (w 0x13ec3534a5b83de 0x2f460458e429793 0x27c133804b1761 0x27d435789fc8097) (w 0x2fae15e822c9763 0x26844e18bb11535 0x304e72389f697df 0x39e240bc75d102d)))) (q (q (q (w 0x32dc4a44c278e76 0x30a661389791226 0x205c6918c130e2a 0x304a625c0251c16) (w 0x316e0128e0b102e 0x31be4de8a5d13ad 0x10da625cc4b1be5 0x10de40b876106c6)) (q (w 0x1abc4bd8a9b12fd 0x25a454d89649903 0x277a648c6af0e76 0x27144d189b5119e) (w 0x312c5924c919922 0x2d6c6488b249897 0x16a462d8c4b0cb2 0x25b25adce0b004a))) (q (q (w 0x7ac4b489651602 0x382c2d48b5b1c4a 0x2c043298c129603 0x7ac4b74c4b804a) (w 0x2c065808b2498b7 0x30a2625cc4b13c5 0x312c62d8df31a46 0x382c0128b010ca6)) (q (w 0x304a580cb7f16b6 0x19545928b5b9922 0x1c4c0128b010cb2 0x2c0670585a9004a) (w 0x15ac00382990ea1 0x16bc5804b7f8b66 0x371c71a4b019c16 0x292652489dc9827)))))) (q (q (q (q (q (w 0x8ea5a6cb4d13cd 0x13cc387423b8786 0x5ec0ba84349853 0x30a627d8c289897) (w 0x30a66148c4b0b99 0x362625ca4b0601 0x15ca62dc0ab02d6 0x187c219457383c2)) (q (w 0x8b415f82bd0e1a 0xb9412d825d03b2 0x10d414c8b808c3f 0x9740ec8d430402) (w 0x1b825c0c2e504b6 0x3246387870d0d26 0x71c0458089049e 0x151431181751bbe))) (q (q (w 0x10fc231424f8ed2 0x4d4650843f897a 0x2ab63b48545155a 0x12fa57ec32f15f9) (w 0x2f9221fc61d087e 0x93a5f2c76d0b1a 0x1da42c4872d155a 0x393421e8674849f)) (q (w 0x1e8e1c987a2955b 0x1cb264bc6790dd9 0xda43964c9986e2 0x163464c4cc38b1a) (w 0x2d0e5a189a49933 0x25e447b8b871291 0x151a662c96d12d2 0xa4c672c70f1752)))) (q (q (q (w 0x16d42b585930ea2 0x1cec2d04cef8b66 0x16a43898cc51862 0x2bc01a4c31902e) (w 0x4c433a81df0b3e 0x8ac39684bb0252 0x282c6188b2b0b1e 0x126438386d1052e)) (q (w 0x33bc38982931752 0x15ac1468a290b52 0x1c54347875d0ea2 0x4a67058b011be6) (w 0x26d2505c67b15bd 0x233c4d14c319bd6 0x27144f489df119f 0x251c3d1898e998b))) (q (q (w 0x33144fb47a3921a 0x1e8c4bc4cc5936a 0x11ac03147a3936a 0x12fc55f867480c7) (w 0xb5470682b70096 0x16d42b5874d0e96 0x1145958d230b66 0x12e1b8858f0e2a)) (q (w 0x1e8c0258b5b13d1 0x382c6f98d231c4a 0x258216ac1291602 0x1c544c7897915fa) (w 0x382c6f989c51a46 0x7e43c247a3921a 0xc0417f80c70516 0xda42b5874d0e96))))) (q (q (q (q (w 0x37cc16a8d250f46 0x1abc42f42d59c16 0x25b44b489631292 0x391c38a873b12de) (w 0x37cc16a8d230252 0x382c2d487131c16 0xb5610a86348253 0x1e3402f87858d7a)) (q (w 0x1e8e5e78d4914c6 0x217e1f286c50eb5 0x2afe35980c50c69 0x182a40cc6b31031) (w 0x380a5adc5dd0356 0x25c20d4cef8252 0x181c20c4d7d812a 0xdac65c4d7f8de2))) (q (q (w 0x283440c877a9973 0x17240cca2f0f1a 0x156c232405d8536 0x34760468d1c88cb) (w 0x27fa6c6c34d1555 0xdf45bb49ff85da 0x1a8e27d86a296ef 0x107a5d7c62f175d)) (q (w 0x1ac59a441f85be 0x36661fb8e9c966b 0x236a6a0c06b1a81 0x1d3c6b348db8cd6) (w 0x359e1fb8e988e9f 0x305221fc61b087d 0x1dbc5c0461b82ae 0x30563888db49703)))) (q (q (q (w 0x336a576cbdd15d9 0x29843cc4cdb8c5a 0x1b8c5d74a618ec6 0xf0e1e18c3c975f) (w 0x2bb23a7c74f1195 0x33bc4ba4aed803e 0x1a1c6544c3d8252 0x33bc62b8a2e99df)) (q (w 0x15045464db5979e 0x12f467b84be951b 0x36f632a870699ef 0x21ca446c3931119) (w 0x3c40f4dcb801e 0x282a40fc00d0022 0x1c544a84dcd8d56 0x6740c985329b9f))) (q (q (w 0x11432c85130c02 0x1d0c50641938b1e 0x340088dca8e87 0x308e39a8c229b97) (w 0x18fa6f0c73b1389 0x1c1a6f2c36f0b1e 0x36f2050c70d0142 0x1a0c4fb4dbd85b6)) (q (w 0x380605d872c9bd7 0x2e061b68b810015 0xdca701c0471569 0x1cb21b9c72d0e2a) (w 0x37ca703c36d0cb2 0x348c21b4e1f9a76 0x38c60b389c4886f 0x97412c82b10459)))))))) (q (q (q (q (q (q (w 0x38d6397895e8563 0x31ae2698c6b1035 0x2bb2721c7f905e9 0x2b1430484e50fda) (w 0x8541ef884c9c93 0x1a243c685d900be 0x2d6c3a483a31c92 0x21a44e2855118ae)) (q (w 0x277c1d088ed1152 0x1c544b04689936a 0x27a44c786891c93 0x14d2344c72f0dc6) (w 0x1b0c02f87f719c6 0x18245ad885f0eb6 0x229437183e3158a 0x1c544af4b5b91d2))) (q (q (w 0x26cc4c68dc716b6 0x270c4fe89dd13ce 0x2072344cd030d12 0x1c7c61e86890eba) (w 0x20762ab8bc88d13 0x27dc5aac3a116a9 0x1e325adc72f131e 0x217c0f3805f18b2)) (q (w 0x31662b1847d1092 0x2ef272bc4d50489 0x75431a4e6f98ae 0x1f443fa84c10cca) (w 0x158c3ca805b08f6 0x14ac73785dd18da 0x1bbc37682cd0592 0x13066368c5883ab)))) (q (q (q (w 0x2ec44fa89fd1b8e 0x263443288a511d2 0x29245ad89c313ce 0x253a332cd030d12) (w 0x176c4be8d370e2a 0x26a44da89af0d5e 0x1f4634489a51356 0x12a3fac7151a79)) (q (w 0x2c6c483404b8cb2 0x36fc4ec86650096 0x36e42b148a58d12 0x27dc39b89eb114a) (w 0x6b2452c6891b7e 0x2b5459c880b09ca 0x27dc3a287370fea 0x36fc63688e110ba))) (q (q (w 0x2294492833913b2 0x7523fac6650d12 0xbc43489f10cf6 0x7565d78c7317f2) (w 0x1cdc636885918b1 0x2ebc63981d50bb6 0x39c72441d5805e 0x316242ec90d020a)) (q (w 0x1abc6368e5914d2 0x754025885d0bb6 0x1c7c61e837d0b2e 0x1fd401786890cca) (w 0x210c62c485d8fa2 0x1abc6368ac51cb2 0xbc42e88cf0bb6 0x30ea42ec7d10fea))))) (q (q (q (q (w 0x31b456a8bf90d0e 0x28bc739860e914b 0x2b545fb8cef0dca 0x31b445286b30d62) (w 0x1f042b548a5805e 0x10641c883d51652 0x1bc433c86070836 0xce6167833915aa)) (q (w 0x177419c86b30e85 0x75433088a50bb2 0x165c43488ed1256 0x756017874506fa) (w 0x1abc6368e5918b1 0x217453981d50bb6 0x199438f8c3d005e 0x30f451887f50fa2))) (q (q (w 0x39c63041d58e3e 0x27840258903020a 0x27544f489990e6e 0x1d6c20886f0820b) (w 0xb343438b0a8673 0xce435b86b517e6 0x14c4424860f0356 0x27a42ed8c6d020a)) (q (w 0x1a1c5de410593aa 0x1d6c3788b1507ca 0xb3616785db03ce 0x1a1c372860d17e5) (w 0xb3435b86b50c52 0x31b444b88551092 0x24840f789e90bb6 0x1fd40ea89d5020a)))) (q (q (q (w 0x4163e886890cca 0x373a0eac7371379 0x26ec4e286af1a6e 0xcec20c42cd937e) (w 0x2ef402583e511fa 0x181c33d868710fe 0x212c42086f10dde 0x1abc5fc888f119a)) (q (w 0x177c2f089bf1376 0x33da19dc9b9138a 0x104632c80450b1e 0x10443a1ca2b11f9) (w 0xcec0d886110a4a 0xb364dc8993059a 0xb3448d8a531b9d 0x271435787d10cca))) (q (q (w 0x1a2408289bf1376 0xce619c860e859b 0x17842ef8ecd1081 0x2b7c34286f10672) (w 0x26fc35782cd0a62 0x223c4dd89b9138a 0x1a24082884b119a 0xb3638a894a820b)) (q (w 0xb3219dc1af0c15 0x261c02588f9162e 0x176c64086650e6e 0x1a244c48983131e) (w 0x12e082897f130a 0x2832166c18514b9 0x11f451782cd1dc6 0x1a1c62b85db0ac6)))))) (q (q (q (q (q (w 0x2454424875b15aa 0x262460385db0096 0x260c41f88831182 0x4144c2897f131e) (w 0x1302025c7d10d12 0x25044a38c2d0bb6 0x24f449b893b1262 0x12c45a88791066)) (q (w 0x11ec319404b8d12 0x46e175811a820b 0xb364fe8dc71a6d 0xbae1ef82c90831) (w 0x12e2260c2630901 0x54425746658a82 0x15aa344ca1900da 0x38ac5c947d183f6))) (q (q (w 0x1fd63e881fd0532 0x1fd4425c72305fd 0x332a3fac3bb1a4a 0x135475b8e4d108a) (w 0x22bc18048459792 0x3aac2d18383099a 0x133450c485d82ae 0xdd43008e7f1736)) (q (w 0x34d45e48c4910ba 0x30f41b381fb108a 0x38ac1c3485d8e3e 0x7f41d68299052e) (w 0x217638f8c3d10ba 0x2f242d183751cfd 0x13344228d3502ae 0x1b243cca19076e)))) (q (q (q (w 0x1b7c065887f9472 0x1024422808b0106 0xe341c4826d04e6 0xbfc182836918b6) (w 0x1c543fa885d10f2 0x32e38f8c3d0096 0x152c73b8e2b1801 0x29b46ad838d02a2)) (q (w 0x211613a80130776 0x300242ece7b13f9 0x21140fb81f91792 0x1c7c61e804b0196) (w 0x220e02e8dc890f3 0x8ac15e82bf02d9 0x3ac40ef88830e2a 0x12c065827510f2))) (q (q (w 0x2d02065c71f187a 0x44204881b00d2 0x2634166895e90f3 0x13dc5968888859b) (w 0x9142e78b9b1432 0x1c7c61e88790116 0x91626a804b0196 0x21e636882731b39)) (q (w 0x1c5440b82451a69 0x30f402580cb10f2 0x3d405742458e3e 0x2e8c30d4883818e) (w 0x128230dc157015e 0x1024006838900ba 0x154446348a582ae 0x220c30d88af8162))))) (q (q (q (q (w 0x9140ab88a50116 0x32c43c8715102e 0x91638f8c3d0096 0x2862166c72f0599) (w 0x3c0aa838d1566 0x9d443c8d9d0d9e 0x12c06582450c37 0x3722065c71f187a)) (q (w 0x1c7c61e83bb0fa2 0x19c1d68b22848b 0x1f46257838d00d6 0x2242441c4070eb5) (w 0xa643a887231496 0x1f440a88e7703fa 0x32c12287151862 0x1c7c61e804b0776))) (q (q (w 0xa2c4258750848b 0x55c59984af1722 0x12c1dd80cb048a 0x220a122c71f187a) (w 0x9146f447d18bb6 0xf543e842458196 0x15ac0fc8e768fa3 0x12c1dd80130b6a)) (q (w 0x37a4122871f187a 0x32c6f442458196 0x32e0258245102e 0x205c3fa88171089) (w 0x12c38f8c3d02ce 0x27140ea80cb138a 0x3364208404b8196 0x294c49480cb8326)))) (q (q (q (w 0x1c5471a8b171216 0x371c5d88ac51342 0x38620c9c9e713fa 0x251c6e08cc50196) (w 0x348c46381930e5e 0x1f443a740cb8096 0x30542598a148327 0x163c595872d1bba)) (q (w 0xfdc085837b1af2 0xa64216843507f2 0x36441da828f1666 0x1d84416856b052a) (w 0x9141b78e18848b 0x32c0c98947198a 0x369c025871f187a 0x37a40658a510196))) (w 0xcb8196 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696116740),(3,139101912670389),(4,1062978720179380399),(5,1121528812863496361),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,3209985700643312181268),(14,145140366901257),(18,136355080093915),(19,126456052408487),(20,30789882634260),(21,188186834760201105790816354310),(22,145140367032329),(23,712711),(24,1153060608667246779),(25,843783),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(30,4464440851152175808532),(31,1148594558451811162241908863297452767048679428),(32,12396644407632502292552),(33,13423018121),(35,11275534473),(36,13423149193),(37,75264118782211299936469184),(45,15089778950057228369924),(46,1941693),(47,14351918195407746891782),(48,4899495972),(49,8560194581487600410695),(50,139103993340097),(54,13691617436),(61,14942214005766452543494),(62,53332421566534),(63,463924094040727625),(64,7583670308),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,103366241058901),(72,119860996030548),(77,12483272762),(78,1153060609002537121),(79,12080996517),(80,633898146676441619514552549552),(83,382835107129638931),(84,106663500767381),(86,117659959255191),(91,918833841128644764),(93,136901613830197),(97,10182836931263069331474),(98,292766964886396967),(101,5050914272049622673686996941439063),(107,98966449619093),(108,954848893111279762),(109,954862087519248530),(114,968380583385440407),(120,10256632915856673923090),(121,10256777031044749778962),(129,1058448727910678691),(130,60480052453443),(131,963870386017198226),(132,64684246675878904845205651),(133,963870386419851410),(136,8892389116999288537254),(137,5839118358),(140,594281343638898662748470952072),(141,117268461085989215634923542),(147,210470662604424519479910858758),(148,1121522765751025850),(153,977384485380456601),(156,129758010237125),(161,810717210548731969),(162,1135024762163806230),(172,8670956106328527184019),(179,138552827437142),(180,1008911880453079195),(182,1071985916682657962),(185,101167217778845),(197,67103352950434537419505719),(198,68726725025845),(202,102815747006615),(204,1004406083547381919),(214,69825498636368),(218,10625612834976808796184),(219,10625756950164884652056),(222,50033617788953),(223,9335110967619680190651),(225,8301940156211544694937),(227,864779649745649816),(228,1008894837821505688),(229,1008911880453079196),(230,4543794602070552273357612181078166),(231,1008911880453062808),(234,128657222787158),(238,32644133314793692962357254),(241,1076465876877099166),(243,572017631654584351),(245,123157383282747),(249,10773132750418941878306),(254,94569275629730),(255,569517707998534894715126931630),(256,98967590576290),(258,25691629188331263758565382),(260,1013430324829692069),(267,10846928735012546469922),(268,10847144907794660253730),(269,58337459986447837324140680),(276,1035923583082487970),(277,1035927981531660455),(278,1035927981531652258),(281,1053948976305422463),(282,873800593164091519),(285,106115221594269),(292,2515206976177037316018260806860804),(294,9334926305739763105938),(295,41377110003993686361782207466985562304),(296,3210012722792375828505),(303,35737886433325),(305,51682885541955),(308,842268249215500451),(312,544969643463712790),(320,4766908536257466244004935591395360),(322,102266796220470),(339,104466155413658),(344,574473698252265855907775398024),(347,8855500134100294574284),(353,5608377708591440273463),(355,9187325324954648723604),(357,9187325324954648723613),(358,76170591740942545474019438),(360,11215908654132681343016),(361,11216124826914795126824),(362,60480052191279),(369,77380587593325483887386807),(371,864788446912544936),(372,1080961229026328744),(373,4169256925424154697760),(381,68727060734005),(382,14462675240287337824262),(396,1121502422705283220),(399,544968543952085028),(412,38387564232374426289176641),(413,53332622417945),(418,3578961118363514118169),(429,136901614297225),(441,633900564306647844700418277528),(442,1062978719642771663),(445,123156108132504),(448,62129655570479),(450,120410080493663),(459,4612122903329330618393),(460,4169256928723025199145),(461,382838407678042141),(465,8389140525),(468,1541621604640814286542195166150660),(470,11476992165),(479,35738289111057),(481,106115020071065),(488,76171108344352201986490524),(504,2292187139033561434403867447132166),(505,122106156644342787438133278),(513,105565935583414),(514,131957302050973),(515,1080992568865448047),(526,954869236425367636),(527,7121258459103539544200),(529,2515206977083842388215272709423108),(539,1139547609620816053),(542,102266259726501),(543,9482671412710016098440),(548,391848905400557599),(550,554663031731783739946193559688),(553,3578961118364319547421),(557,11953868503918762827842),(561,123709756580034),(562,109964384469141),(563,116561924366530),(564,116561924391109),(566,3578961118364051087389),(575,12027664488512367419458),(576,12027736546106405347394),(586,9298023808193998921884),(587,1035945575865450695),(588,1035945575865442498),(591,55617229322867031479206024),(592,1085497268340744399),(594,623996741687014830659672703038),(599,8633923006041897058458),(608,807167736690847854188946841669),(610,4464548950739855573017),(611,932357836096700611),(615,986399931912011934),(620,128656686538946),(624,837753099279351861),(631,1071985916615409820),(634,9445818464106941358256),(643,1035945575865442501),(649,8560293671679284551816),(652,824258248618221716),(654,1004412131129745566),(657,4766829300840732902685600558030951),(660,927840490963058740),(665,9187383865151929393302),(666,12396716465226540220488),(675,1008921229322191048),(676,1080987069898670284),(677,139104127639708),(683,138553499222189),(692,463918595274367001),(693,16980336812),(697,8560118005450527793189),(701,139104395944129),(704,139101912703165),(712,139104395894977),(713,139104396091548),(714,58640023554810111874711679),(720,116558434123829),(733,15101239468),(738,138553499271380),(740,131957436268774),(741,1071985918897512661),(758,1947346557762028715567063146561542),(760,14228111433),(774,436900846270685215),(778,684616419103195201),(781,8892389109849510027427),(783,348489191426502555652509748026813879492744),(790,884741),(792,1139513522209980564),(798,113262516822174),(799,9187564034978299257016),(807,71939388288306286689861830),(815,41875448775764432525294326000467067006),(817,130307833209004),(818,72846340844380046826700936),(830,8389484580),(831,7181344845),(836,70730241040197231972810914),(837,968391030826508441),(844,1153060609002741941),(846,138554573168874),(847,9777125665127778091014),(848,1153060609002741948),(849,1080994218402029740),(863,117572721930475793989894150),(869,2555858464789129534723152861593606),(877,112161730027669),(878,7181082669),(884,279808000149081972489715122208),(885,101553901355202757373001760),(892,1139531115201470633),(893,1139539913039397051),(895,120410818977957),(915,106115557138557),(929,963853888913055797),(935,1139547607875961019),(956,139104127639771),(957,14351864145614343290884),(958,53331683188761),(959,1541621601013594069809542570573828),(960,14794631044877875544068),(961,15089787958356128956422),(962,58830784749615),(963,7822248249101095469202),(964,3252489),(965,132507057873052),(966,14315015698961427202052),(967,1121502422638174372),(968,14610163604140780027908),(969,14794640053176776130566),(970,14942204997467551956996),(971,14905536733287201587258),(972,16980385964),(973,1582216129875072045039775274549252),(974,14610172612439680614406),(975,15053110685876878000186),(976,14352134411075915038778),(977,1193230078913638362362287433212173662105419780),(979,139102918787156),(980,3252501),(981,292768064398008357),(982,3186967),(984,151099661696032836200064473421676856606726),(986,3186971),(990,1058450378587496602),(991,7822239234750920949799),(992,584378731015122533047078240382),(993,3219749),(994,1541591888941272553707278082113540),(995,7950984372632046650567571154272262),(996,2292152473993226904346548179763204),(998,3252519),(1001,77378373754329416634466457),(1002,1004423127722606779),(1004,9335065917876692205695),(1007,16980287660),(1008,14314961658515886014504),(1009,106663500726277),(1010,11990734953972924284934),(1011,3252549),(1012,3187015),(1014,51682885640271),(1016,3187019),(1017,9335137974922652352688),(1020,25692219556204164505796614),(1022,128657893875808),(1024,106663500726289),(1026,1085497818096558293),(1027,3219821),(1029,2515296122368746694291070814126084),(1031,1085498367852232860),(1033,981891382267494490),(1034,873800593164091450),(1036,1260132313013666219597906757123945458846187524),(1037,1085496717511090332),(1038,1135039063399334100),(1039,927851486079336520),(1040,1053948976305422442),(1041,8892402629444485013660),(1042,1139516821147672730),(1043,53332153065504),(1044,113261375971486),(1045,58337681405931763935813792),(1047,8486367063999016386617),(1048,1153060608600137921),(1050,1153060608600088769),(1052,1153060608599883932),(1054,113261375897751),(1056,18776927656597554358921924727409786884),(1060,572019281593294925),(1062,292768064330965030),(1064,13422805077),(1065,927837191354384408),(1067,8043739782374401204373),(1069,918840439003750548),(1070,9298240003516235317372),(1071,572013783833649199),(1073,76473450484245892672528553),(1075,1135013769598091388),(1077,927841590474686518),(1078,8389238857),(1079,873798394140835894),(1080,927847088032825408),(1081,954869784503271508),(1082,927837192025522216),(1083,1541621604640814286538346875453444),(1084,8892389109849510027439),(1085,7248125993),(1086,463906499706937385),(1087,1071985918628692124),(1088,16912474129),(1089,8855491124145750261822),(1090,130857655943341),(1092,1058466322244468931),(1093,65289410679062857581273238),(1094,529896371895068778413410443317),(1097,616558824954601489610138919048),(1098,8043600154838470156311),(1100,9298240007917838893258),(1102,65289853400927223680278678),(1103,490939092386095129),(1104,1071986469458288813),(1105,1523837),(1107,7969853728537095381128),(1109,139104395993275),(1111,16913170581),(1113,12214837302),(1115,382841706212925469),(1117,136901614280841),(1119,46731458977815),(1121,112162938249370),(1123,16913170516),(1125,1139547610761666747),(1129,981897980142665818),(1131,1008919577906888800),(1133,71637525768281353465749659),(1135,2679089),(1137,7248076835),(1139,76171182144862937220243660),(1141,138552693219412),(1143,959366237774971033),(1208,14462679717496471388184),(1221,77378779596215884910551200),(1266,696387),(1271,1076474123549687954),(1279,1116998272918429749),(1280,864791196093849657),(1281,7084396501100978446393),(1282,846777347407716521),(1283,959377234703327385),(1284,65288746528717261354745992),(1285,508967238213836873),(1286,14462598659850004201478),(1287,1582191371073917402547305542893572),(1288,8633891473697612832933),(1289,986402131136774339),(1291,869299194237984922),(1292,112162871140533),(1293,1067457577909444781),(1294,819754098429173814),(1295,111063829340231),(1296,909834889955360855),(1297,103366442524780),(1298,918837140670292132),(1299,1062978718233223331),(1300,1062978719374139562),(1301,5704687641),(1302,62129588461606),(1303,14499483139698522718212),(1304,15033917536),(1305,6272627105889127948325),(1306,15034171488),(1307,954870333856481429),(1308,130857656082637),(1309,981888085410529426),(1310,17115270955029689704737737296297639940),(1311,463904850238169129),(1312,696393),(1313,391847256200241177),(1314,869298094726176922),(1315,104466155282586),(1316,16913268832),(1317,1220693),(1318,1058466322579816597),(1319,2089303614319446410256819423412228),(1321,60480052191273),(1322,8633941017688204460089),(1323,1071985917487964323),(1324,5704851492),(1325,382836208453361689),(1326,69825498636310),(1327,3252551),(1328,139104395993269),(1329,6912925775),(1330,100063678734341),(1331,8634085116382598930465),(1332,5),(1333,60480052387913),(1334,1139515171880214698),(1335,1058467972921188506),(1336,77380144655277889508679840),(1337,696325),(1338,1058466323385409690),(1339,1139515171880214682),(1340,77380144655278989221634208),(1341,8389533732),(1342,1035927981128663110),(1343,292768064398073901),(1344,77380144857966264442167465),(1345,9298240007917839016138),(1346,1058459725174702275),(1347,69826572509222),(1348,56630687899686),(1349,69826572509254),(1350,77380587593332631518388400),(1351,572019281593229374),(1352,2089320948200522271119745751318532),(1353,77378373745328265700499616),(1354,3136257270044453634054),(1355,869297544769216676),(1356,959375035143200932),(1357,60480052453449),(1358,1582186424452580546205703156662278),(1359,851281496790900884),(1360,91813382127671),(1361,53332421566496),(1362,70124486727690471777525896),(1363,76473450290568017609162921),(1364,138554573144173),(1365,1139516820946329748),(1366,1062978718233215141),(1367,68010047216050380687458440),(1368,9445818460806728736944),(1370,574473699433001613256558190728),(1371,14228693186),(1372,69825901289551),(1373,981897980142665855),(1374,534854781291855223646099546248),(1375,4169428067158132719663),(1376,7248453705),(1377,1085497818096607451),(1378,56631157776457),(1379,119860995547220),(1380,46734143561769),(1381,62129588314185),(1382,391843406902771737),(1383,544971292999589924),(1384,11208081511),(1385,8080592741425252499626),(1386,7248191529),(1387,508967237542551600),(1388,46733808017433),(1389,3578961115065449054239),(1390,572019281391706159),(1391,508967238280945737),(1392,391843957598109721),(1393,486424497642381344),(1394,47833453879321),(1395,14462751801482010001480),(1396,16118471665027722502496899308154044420),(1397,508960089106292761),(1398,2271870064389243246587865330974741),(1399,7584178244),(1400,101167216762901),(1401,7248453709),(1402,292766415130648598),(1403,9999917124),(1404,56629546901545),(1405,9150395774467387613225),(1406,391848905669009433),(1407,16926474283279580739584020),(1408,128108541468858),(1409,1835025),(1410,572015983460802601),(1411,7969898772228406386757),(1412,123156108107928),(1413,508966138030923824),(1414,70730351788226115544768659),(1415,16040648807),(1416,53332421566544),(1417,106663836426386),(1418,508967238280683561),(1419,51682885427225),(1420,14965989398),(1421,53332622712857),(1422,30789882683412),(1423,42540346742246319529917885509111324808),(1424,1135006073419169860),(1425,616558220159672806966648078482),(1426,15436562534),(1427,972894621258915876),(1428,1058450378654703779),(1429,1153058407294771353),(1430,13355434071),(1431,60480052191267),(1432,91812979466262),(1434,855786745685713044),(1435,32989107363881),(1436,490928097672495149),(1437,62128917299273),(1438,382836758209134617),(1439,12148048029),(1440,8670956115124821647541),(1441,7896161310237211942935),(1442,508965588677877833),(1443,7121298999197035692195),(1444,10805321822),(1445,140754468438125),(1446,16913317990),(1447,74962256302719313584382120),(1448,463901551636062230),(1449,10134208599),(1450,68727060570165),(1451,140754468823221),(1452,8389533764),(1454,7584178212),(1455,60755311598650549368701076),(1456,15705268437),(1457,53332421566486),(1458,116561655349317),(1459,53332622434329),(1460,140754468831293),(1461,1062978718233223341),(1462,7969822190145161461845),(1463,968391031027605652),(1464,508960089911664710),(1465,58337681405927365620793497),(1466,68727060734025),(1467,105565330595899),(1468,103913848504373),(1469,1062978717293699247),(1470,30790016966703),(1471,1153060607526084773),(1472,616566985905053824539883282568),(1473,572019281593294921),(1474,572004985794387993),(1475,572010484828921881),(1476,61026653888559),(1477,4095641094161963614263),(1478,1071986469458632909),(1479,62129655504975),(1480,8744810636617775857818),(1481,1139539911093215405),(1482,7449796687),(1483,5842017337770796250433802786242581),(1484,128657088569428),(1486,104466222637213),(1487,65289410679062857581273236),(1488,391847256133115929),(1490,1062978720179642575),(1491,122609439637699),(1492,9445818463007429746864),(1493,77378373745326615895974041),(1494,1153060609002922172),(1495,128650444660839),(1496,1135039055815106663),(1497,70124486750212318741995656),(1498,65289632134584929007206536),(1499,819747501359702073),(1500,71335294313361752313847966),(1501,959372835851509917),(1502,2292152470062705267505270049783812),(1503,4685936901221731721257),(1504,4611978784842518552624),(1505,12483281021),(1506,123159933796447),(1507,14631256191),(1508,138554573168812),(1509,819754099503210553),(1510,864790095776915513),(1511,696397),(1512,131957436235935),(1513,1541621599501957116888347532460036),(1514,14630764603),(1515,1785915),(1516,7181017129),(1517,572013781887410217),(1518,6510329873),(1519,9445872493551460106304),(1520,4169450602749328105513),(1521,463904850171043881),(1522,1121523865665151129),(1523,508967236401635369),(1524,2679109),(1525,1035932929870848162),(1526,117269973957713831009583108),(1527,9298239994721349894247),(1528,972894621258915881),(1529,569483248557709473859642834972),(1530,572010484292198432),(1532,62129789739085),(1533,360328106927792153),(1534,19647369110715133164027937),(1535,11216124833512066236456),(1537,1071986469458256035),(1538,53331481862169),(1539,8855473088856519991360),(1540,5704687635),(1541,115708965801159593283899495581450191814660),(1542,490928097269751840),(1543,30789077336081),(1544,864793395251363903),(1545,9298194964223574474876),(1547,959372836119945369),(1548,20605244888168064547345541649697734660),(1549,572019282331574351),(1550,16711139414),(1551,1947311891813782304171306845863940),(1552,5704491033),(1553,2064443),(1554,752701396206807393104721936416),(1555,8486367067301645451323),(1556,5192920853160968390143532212879536),(1557,1080992565509873716),(1558,8855473082259450224692),(1559,68727060471849),(1561,7859218298442515480729),(1562,713082782289593981481792012312),(1563,954862087989067925),(1564,14757683507487748358168),(1566,1035948325047058552),(1567,1117005968963780728),(1568,79791760677940109869613080),(1569,970574310756137012088499470342),(1570,1071986469458370723),(1571,1008921229322182856),(1573,103366442524757),(1574,846777897162809417),(1575,9482765964655509110838),(1576,752701700098635905929279029288),(1577,193137990638882247014594314246),(1578,382838957366747161),(1579,5704687645),(1580,1416251146015517104093553518267679072111869956),(1581,116558635663509),(1582,9298194910891220017222),(1583,554662426678488026637833257096),(1585,12281626641),(1586,7969822186296669437973),(1587,10256777031044749778965),(1588,16980287547),(1589,8892389111500925165755),(1590,53332622712861),(1591,8634085150468869013526),(1592,30789882683409),(1593,7584202769),(1594,14315105791298295660616),(1595,123709353328730),(1596,53332622827591),(1597,13422329873),(1598,4685936901221664596009),(1599,562985691240636452),(1601,30790016950294),(1602,116560715817044),(1603,14462675234789779685392),(1604,869297544567750809),(1605,1927017100693637863179502787624964),(1606,15033426016),(1607,963140927015837300539846164486),(1608,5192893615759947158607380237107373),(1609,76169411041232688092774554),(1610,1067456478330593434),(1611,130299712094288),(1612,9445854489604955381913),(1613,1035941175671111782),(1614,72846340934460285912662152),(1615,15704506459),(1616,75264524574546076341141640),(1617,138554371817629),(1618,959370087072440473),(1619,1121513417821560985),(1620,7248191533),(1621,869295345141883030),(1622,3136185203653248942086),(1623,1724175665335251888982071854546948),(1624,14124447072712326717601454937149063172),(1625,131405465313438),(1626,72845197051658138817970329),(1627,572019281995685929),(1628,70125113998057619821199513),(1629,70125667485961969869537416),(1630,1139543212849717450),(1631,3800281511003091705892),(1632,4706088545755149233812123208401032),(1633,9445854489604955480217),(1635,9298023808193998979221),(1636,65289410679062857111486612),(1637,9298167941526634266821),(1638,53331682893849),(1639,490939092386095124),(1640,571992890562502694),(1641,131956429430987),(1642,1071986469458370735),(1643,1135030265628467356),(1644,76171182081805395611517137),(1645,1260139118661004635894923645913445309326950406),(1646,5704753181),(1647,5704523805),(1648,382841706615603229),(1649,5704917069),(1650,633898146602654643219580125360),(1651,292768064398032925),(1652,572019280922140734),(1653,64080005239605309669081234),(1654,1139516821349032106),(1655,7583735853),(1656,3800421123141765767193),(1657,51682885427231),(1658,7527113856371033211044),(1660,436899197472923673),(1661,9187564039926839845057),(1662,9187451432341821792308),(1663,12080619572),(1664,102266662019124),(1665,16912908340),(1666,70126220762172394527023240),(1667,5192893617573557357036902855041192),(1668,123159329726664),(1669,128654941085748),(1670,77380144655277889710039200),(1671,72846082666532455566549145),(1672,88255385108873683681992741),(1673,6715425557287482589209),(1674,72846488553452171605598395),(1675,12080341044),(1676,15704948788),(1677,1058469622188695724),(1678,932356736383549611),(1679,119860459299015),(1680,572019281995948105),(1681,1139547610694770881),(1682,1153060608600137909),(1683,860289794953273506),(1684,16913399920),(1685,113262181335198),(1686,14631256122),(1687,16913219711),(1688,14630764669),(1689,2064602),(1690,138551485546642),(1691,572017632124346423),(1692,954871434978828435),(1693,1139541563380416668),(1694,1080969475899916351),(1695,1067456477927940244),(1696,1153060604975882388),(1697,103915929772194),(1698,14698586284),(1699,1071985918628880557),(1700,3758530605),(1701,8892344075503443386521),(1702,65893836438640557743071303),(1703,119861129748566),(1704,139102516650171),(1705,14362042454),(1706,139101912670395),(1707,112163139592379),(1708,65893504672012992762839186),(1709,1121499673456353443),(1710,1139547610694721729),(1711,8633941001195530043449),(1712,112163139592373),(1713,918840439003775129),(1714,77380439852725414145786025),(1715,9445602263834016809135),(1716,56826302738952798155849876),(1717,8191327264457946112150),(1718,1080961229026295973),(1719,963883581633183830),(1720,7600954881358488158366),(1721,633898146676441610717519790248),(1722,14124589081765086717061592231679492102),(1723,131406606360739),(1724,113261375897726),(1725,9445818463005819003055),(1726,35738154893329),(1727,279807697917631572432048816176),(1728,1000289404063883448084546781216),(1729,7121285486198660472982),(1730,60480052404303),(1731,70125519893996081396629640),(1732,968391031027835033),(1733,6936804533563641110676),(1734,1139516820879220884),(1735,8560212598639050645640),(1737,72846303896839356083912840),(1738,58830784684070),(1739,58830784684073),(1740,9445854468161928601775),(1741,864796144030769310),(1742,72846562340426815028764842),(1743,8892402629446632571036),(1744,1135020367473262719),(1745,138552290951326),(1746,113261375897725),(1747,15705210964),(1748,16913350783),(1749,16913350780),(1750,64080005230591513344573586),(1751,71333744647247422305935524),(1752,14228111428),(1753,1917053),(1754,14499649795426401517572),(1755,1035945575462191198),(1757,76171182126845789596090492),(1758,77380440019383342457020585),(1759,1080987070233444447),(1760,1080962877890740349),(1761,8486511197879192567903),(1762,98967321813105),(1763,1135030265761988703),(1765,954876382378442836),(1766,508965588677959753),(1768,77379554359467530467483801),(1769,138549740429352),(1770,1053934678895403045),(1771,869298094457921700),(1772,918840439138066596),(1773,508965588677615657),(1774,534854176828936405283429826696),(1775,15101288620),(1776,14362001467),(1777,129758144225455),(1778,1121528811856863385),(1779,16912957567),(1780,2064618),(1781,131949852074093),(1782,131957099847792),(1783,131957099839556),(1784,128107333427397),(1785,1917114),(1786,15704998015),(1787,846776247090618516),(1788,819754096684638265),(1789,12027664492361060778055),(1790,128655746392128),(1791,7896044233144138448954),(1792,9445854489604351049781),(1793,4706088545755149215797724698706072),(1794,16644522104),(1795,9445854480807251943593),(1796,1062978718233256111),(1797,2064570),(1798,71335294173751263377039523),(1799,16913465464),(1800,810717206186229780),(1801,113261375897659),(1802,131953476305021),(1803,918837140468826260),(1804,83571340124213),(1805,8670956115124821655739),(1806,75264524673640661775818925),(1807,1139541560092082332),(1808,98966248079445),(1809,116560313385086),(1810,1008908583193346174),(1811,544992183921860649),(1812,113262516879511),(1813,594282554151345458040014332077),(1814,76167935004414232421130293),(1815,1085497268340482223),(1816,16913186902),(1817,842274297536159913),(1818,138550679953462),(1819,62266395108709436738035753),(1820,1062978718233108643),(1821,7084387493899240202298),(1822,9297978751853001424983),(1823,846777897163530409),(1824,1135033558256959526),(1825,210470662862764518648861294598),(1826,126456320483430),(1827,131953878622320),(1828,16711139382),(1829,819738703185780789),(1830,129758144315567),(1831,128655075303478),(1832,131957100331076),(1833,819738703521628247),(1834,963870386016993374),(1835,71032583243129772234465454),(1836,15033155601),(1837,8486466160788306116692),(1838,463918595274367017),(1839,62129789599789),(1840,8634040080386325463095),(1841,8670956115125022998715),(1842,846777347407683748),(1843,864790092958343225),(1844,8265105217605241397306),(1845,58640023550306512717234322),(1846,8707732500335073534116),(1848,918840439003750564),(1850,123157785600096),(1851,75263454537274165730443410),(1852,8486367067301645451390),(1855,8855500134100697202890),(1856,959372836052836505),(1857,1053959969072488543),(1858,1058450378587398298),(1859,8486367065098930667583),(1860,1135006073419169900),(1861,986392784549527711),(1862,8633941017688607113279),(1863,8634112146777865838632),(1866,8670956115125022974135),(1867,954862088324022309),(1869,9298240003516235317375),(1871,1013432526403297454),(1872,524942193923181557990433161362),(1873,7527140881267734954138),(1874,1004423127118627003),(1875,8634112154477198819441),(1876,9297843628469205581889),(1877,9298158932676165722259),(1878,1062978718233239725),(1879,968384984049549507),(1881,64080005230593712703373458),(1882,8191327264457073377426),(1883,72544257098552912358441155),(1884,927846539149631651),(1885,1067459227311104173),(1886,76171182108810498217599070),(1887,6863008542919232012345),(1888,810731503931039785),(1889,7822239241349198676025),(1890,7379517383580169338937),(1891,873798943896707223),(1892,8302021239698682855574),(1893,116560715833428),(1895,8389304397),(1899,66524010586129),(1900,32644133386865031566721030),(1901,102265856712744),(1902,8670983144968923087035),(1903,3984879555028526956550),(1904,1058458075168858268),(1906,118211727753270),(1907,8265105225301822791752),(1909,128656283263048),(1910,855787295844196525),(1911,846779546028302490),(1915,1058449279075852442)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2176902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7c61e83af1895 0x32c21b88c706c6 0x379460940cb8096 0x30a20c9cdc71c7a) (w 0x1dac172865506da 0x1cbc4d142458af6 0x37943978e52852b 0x2432208cac5052a)) (q (w 0x251c4288a2b1bca 0x15ec0c984110bb6 0x28c406587150096 0x15ec463871f187a) (w 0x15ec5a680cb0096 0xeb20c9c04b0196 0x379462d838d048a 0xd8c1d783010f1e))) (q (q (w 0x10de62689a08823 0x7f4349872f0f81 0x186c2088437048a 0xd8c1d7878f0af6) (w 0x104650883ac848b 0x379421b8c4d0529 0x914208838d18b6 0x1dac6cc878f0af6)) (q (w 0x30f41d783010196 0x64c02583630e3e 0x12c065857b118e 0x64e1d683868197) (w 0x12c0b38d2303a9 0xc2025c0cb138a 0xa6c1e941678ef2 0x4661ff8118848b)))) (q (q (q (w 0x3a32025c7130095 0x104644182958e6e 0x27dc4d18dcd13e1 0xc4a21bc9e913be) (w 0xcb448744b3864a 0x294c4914779864a 0x13642d147d193c2 0x1fd639d896289b3)) (q (w 0x205e4be84b31269 0x27644cb8acb13ad 0x12ec2788548905b 0x1cbc4854845897a) (w 0x268422b8b209097 0xad417348919366 0x257a15ac70f0e0a 0x25144c6892918fa))) (q (q (w 0x3bbc1c648a593ce 0x96a481c151119f 0x248616d89078442 0x216444d88dd0f35) (w 0x395a508c731124b 0x20a50ac0890116 0x28540aa8eab1d0a 0x2ace5f789e694a3)) (q (w 0xe32565ce3512c1 0x38ac1368b2180ba 0x377c4618de91667 0x12c2d481550b4e) (w 0x271454d89a2969b 0x2d6e354872f13d2 0x226444489ef092d 0x34d426a85a708d2))))) (q (q (q (q (w 0x377c02e8b6a88d3 0x167c33a49ef89aa 0x2e6e70d88c300ba 0x38ac59988db1131) (w 0x9b45cd81e30812 0x1c546f485a71bbe 0x226602585a9169a 0x377c0ac8b2908d1)) (q (w 0x368c5ad88e688d3 0x355c23483f907ee 0x12c2d48ab30b4e 0x12c2d48de91132) (w 0x22663af816688d3 0xdbe3b6836f163d 0x4a2473c2d71315 0x2e14429446988d2))) (q (q (w 0x21c46b78d7910d6 0x21ac2b488529317 0x15a66b7881f1936 0x324a559c2b30e19) (w 0x3aac08381a10372 0x195464c87151156 0x2512083c1550ed2 0x1cbc0dcc9c31c5a)) (q (w 0x2ec4a34b1f9c6a 0x18643968b1f0177 0x22ac6ef82e11922 0x1da432a8c990e2a) (w 0x11a408383d50116 0x9141c341078096 0x377c1708ba9051e 0x41c204898b0b56)))) (q (q (q (w 0x195464c87151156 0x41e02584690ed2 0x377c30c82e11921 0x8243c3498b8116) (w 0x1cb44c584091d56 0x1c54455810706ce 0x11a43b486551932 0x54424a41078096)) (q (w 0x32cc1c7838704ae 0xaee044808d0576 0x54403682451dd9 0xaec6de84f51186) (w 0x22ac15dc2db0caa 0x1da432a8c990086 0x1e1e23481070096 0x36f412b82991bbd))) (q (q (w 0x1c543c381e31b36 0x1da432a8c990086 0x41c16d80890096 0x82412e478788d2) (w 0x41c16d878706ce 0x1da432a8c990086 0x802083c04b08d2 0x1da415d42098532)) (q (w 0x2c7c72a42bb9156 0x368c02182bb07aa 0x41c2e785f30bea 0x1da438a86551932) (w 0xaee234804b1156 0x96c30982bf0e19 0xb6c15d83670e5a 0x41c2f985f51b46)))))) (q (q (q (q (q (w 0x1da432a8c990086 0x41e234804b1156 0x21ac3c58b051041 0x440078c9b1af2) (w 0x230c0aa815110ea 0x35cc27a87070a7a 0x22c52886e08577 0x21d471b8c9a8c27)) (q (w 0x377c02e8a1a8f0f 0xa2414983869317 0x1cbc05d4a1b85ce 0x16343968891160b) (w 0x11a402588ab0ed2 0x2b242944b1f820e 0x2d3643a881f1b96 0x184c3c3898b1751))) (q (q (w 0x3aac50d82bb0d52 0x19b4149838c8577 0x18646b98c910dc2 0x22c0aa85a31bbe) (w 0xdcc38a82bb0812 0x12c4558769163e 0x39da15dc10708d2 0x2d043528ca30532)) (q (w 0x13d627a87071432 0x328c6ef80d91669 0x184c2b48ba90d9e 0x22ac7558a1b09ea) (w 0xaec6618715020e 0x36602584690ed2 0xe34683828f1bbd 0x13d66b985431432)))) (q (q (q (w 0x169c6ef8a1902b1 0x1b8450a861b0106 0x1024045815509ea 0x1da415d871501b2) (w 0x36608384690096 0xaee2f985f51b45 0x24ac1d08779166d 0x1cbc4c78961128e)) (q (w 0x22ac08387151122 0x20a27ac04b08d2 0x345420482e702b2 0x2b0c50c8b410e16) (w 0x377a2b4c61b0b4e 0x3a82309c155054e 0x1cac5868b2303f2 0x169c2d58ddf0b1a))) (q (q (w 0x22c30981910c46 0xa64591458d8ed2 0x169c2d58ddf0c27 0x10247558a1b0e16) (w 0x22ac3b485690b1a 0x9b45868e768ad3 0xe342d58ddf075a 0x8ca2c6ca1902aa)) (q (w 0x440078d791682 0x14f42c68409001a 0xaec06c85690a86 0x41c27a87151156) (w 0x377a119c04b08d2 0x222450c808302b2 0x125c370861b0b4e 0x4e637a81390116))))) (q (q (q (q (w 0x16ac50c81931645 0x4e42048eab0b4e 0x36427a87150466 0x11a402588ab0576) (w 0x54412240d9820e 0x55c1d68e76820f 0x4e61c4838702a2 0x36445588791bd1)) (q (w 0x366025846909ea 0x1da41b6861f0015 0x2e0464c80428327 0x398a119c7690caa) (w 0x38746ef42bb8b4e 0xaec6f444f58a7a 0x11a402588ab01b2 0x1b3c56184f48a7b))) (q (q (w 0xfdc1198b4d1bd2 0x12c455853d07f2 0x316a119c0d908d2 0xebc50b842f038a) (w 0xdbc32a804889eb 0x19540c9436f97ca 0x10c62d838d075a 0xc0427a83f506de)) (q (w 0x8cc3c783af06c6 0x12c234876901b2 0x17d452840d98252 0x8ce70a885c8327) (w 0xdbe02589ef1db9 0x2ca47428107144d 0x134c755836f1a6a 0x16a40c98da30be6)))) (q (q (q (w 0x133c32741078096 0x6e20c9c5390906 0x37a20dcc98d07c6 0x41e02585a9020e) (w 0x2af21b7c5a90095 0x32641b88ab50c42 0x11a62c48659008a 0x364025836f0466)) (q (w 0x41c044808d0e2a 0x2b2c39781b8820f 0x12c08385a90e2a 0x24341d08c5486df) (w 0xdbc4c789fd128e 0x12c2d488c71596 0x3a22083c715020e 0x11a21b7caa90e5e))) (q (q (w 0xdc44538409011a 0x257a234c589008a 0x24320dcc9fd0372 0x27144b089471742) (w 0x13d645289fc899f 0x16a40dc872f099d 0x1c5408383d50096 0x11a444c82328373)) (q (w 0x36408387150372 0xdbc6e042338096 0x11a411985a909ea 0x12c08387150372) (w 0x169c5a0410781b2 0xd9c396875f1bd2 0x36402585890cb2 0x38ac6ef41b9820e))))))) (q (q (q (q (q (q (w 0x5545998dde8467 0x1334353436f8812 0xae412a867703f6 0xdbc16082b3057a) (w 0x1d7c0dc8de90466 0x196438a83670e5a 0x41c02580d90b12 0x4e42d38a188373)) (q (w 0x4e60dc81070096 0x1a9c03381590c25 0x226411985a71432 0x16a46f441598096) (w 0x12c083813902b2 0x93c2d38ea4820f 0x12c06c81070ca6 0x78c55984088273))) (q (q (w 0x151409c824f0bea 0x41c32987690e2a 0x3a22083c04b01b2 0xaec08341399c2a) (w 0x64c6d141598096 0x1b45a38e6d1a6a 0xe1c0aa8151013e 0x3aac2d38d571186)) (q (w 0x1d3c0ac869d0b92 0x566083804b01b2 0x1b20c9c2af070d 0x185c6ab88e71206) (w 0x2f9470141b98a7e 0x8ce3b685891c0e 0x1c946b385a71aad 0x17d46d181b90466)))) (q (q (q (w 0x3643a781590be6 0x56602581070eda 0x4e433c8e2b1551 0x162470381591bbe) (w 0x41c3b685a901b2 0x316c1c641398096 0x10d418083ad038a 0xebc1b18d991ada)) (q (w 0x162470381390f1e 0x12c083876d01b2 0x12c06c810719f6 0x41e38980d98252) (w 0x4a63b486551931 0x26b209ccdfd131d 0x2b2449541598d5a 0x6e64da89a3128e))) (q (q (w 0x41a119c4911425 0xe64495424f8e22 0x1b5c52b42bb931e 0x1a4c338436f89a6) (w 0x5644d7439984da 0x11a609a804682b3 0x257a248c56312a1 0x152229ec98d07c6)) (q (w 0xd9c719456989e6 0x17414c8a988b1b 0x72e0ba81ca8c27 0x2af230bc5071089) (w 0xa2c1c641cb8396 0x2dca30dce17076e 0x8cc008461f8376 0x188633d86ec8467))))) (q (q (q (q (w 0xb7c21582430539 0x97414c87088487 0x1aa454d464f85c2 0x1a9e0d588408d4b) (w 0x1bd617081fb04b9 0xa843c6847300bd 0x2b5c31a8bf90c66 0x3442150c5311cbe)) (q (w 0x1aac51686ef04fa 0x1e1e24384448e57 0x2ef242ec4e30c11 0xdac44548798352) (w 0x392c68988f29117 0x27fc50089429123 0xdde1bb82549133 0x22c2452c05d1a7d))) (q (q (w 0x2482461c8b518e2 0x92473c359008a 0x11412b49038c96 0xdee1bd84309243) (w 0x4b6218812d0859 0x25ca216c82d1351 0x1822218c9eb0e7e 0x1a9c307482d99c6)) (q (w 0x11c629884711616 0x3102353c88d126d 0x334c6c3488d859e 0x1e8e62b87a29317) (w 0x33ca0f9c7c303e5 0x337443b49eb8bba 0x2c431842fb85f6 0x115c52c855303c2)))) (q (q (q (w 0x27be3d5862890ef 0x44a4ffc5d90ac5 0x280602f877b01da 0x1bc2509c0f10225) (w 0x338c4204a17977a 0x31cc53986ef0dda 0x2a6652586309437 0x19ec5ae8db50e55)) (q (w 0x27ac10a8a0d0f86 0x31cc5318a2d14e6 0xf7c18846ab8d56 0x11f44ff472b842a) (w 0x27fe14582788f87 0x1450080ed1905 0x2502500c7910f1a 0x24da516c95b0656))) (q (q (w 0x8b254dc9510656 0x2ace65c8aa983b2 0x153a561c6070de1 0x1acc16a4ac9888e) (w 0x2b5e721854e85ab 0x136240bc817129d 0x2cfc73b44d982aa 0x1f4e0dd87d2961b)) (q (w 0x2f3c3e189eb0f35 0x1e6e1958d4918ae 0x44006800f1041 0x2c7e273854e9043) (w 0x1c1a591cce30dda 0x27da450c6931142 0x17464a4b339bda 0x1ddc018859d0ad6)))))) (q (q (q (q (q (w 0x2cde6fa89f08063 0x36ac2d480311be5 0x2d1e62b81268063 0x2d1c4a38c891be5) (w 0x159472981e101da 0x26d44e28def16ba 0x2d1e454896113e2 0x2d3660d8ca91249)) (q (w 0x28bc49287bb1869 0x216462b8b4d0d0e 0x292c55548499092 0x212449f8361169b) (w 0x2b7458b80ef1cc2 0x275c4ac89bd18de 0x39645a38737135a 0x2ccc38b840d0b9e))) (q (q (w 0x18d2424c0310b5e 0x18cc23e847b1522 0xb4446f847e88fb 0x37bc377845104fa) (w 0x2d74310852b0702 0x19ec24d86330d56 0x10dc4da8baf14a6 0x22a44b089f113be)) (q (w 0x1dfc50b443793d2 0x18865fc8cef18ae 0x96c555812b1611 0x24fc1af8a770856) (w 0xf541f682d90c42 0x18d444188210406 0x26f42fe85fb05aa 0xed4529847d1246)))) (q (q (q (w 0x275c4ac8b3713c2 0x26b442c889b11ba 0x173c21b84070e6e 0x2ccc2d78025081a) (w 0x36ac01885a91092 0x6040bf83128063 0x10de4f589c48303 0x25b223ec1210ae1)) (q (w 0x16bc2dc896b0baa 0x157c1eb84ce8c43 0x32a1ebc96112f2 0x32e302855f0b5e) (w 0x27c2424c16716c1 0x2fc35589471a4a 0x1ddc00d8849136a 0x258419788a90196))) (q (q (w 0x263c0d9860513d2 0xd9c05d40cb93ee 0x1d442de80068d57 0x2f1456248498ebe) (w 0x226e3028883938a 0x145628a85210c45 0x1f4304844700c5 0x2cc17c40638a9e)) (q (w 0x1c9c4fe40b38686 0x379c1b58aab0602 0xdac1808aab075e 0x7dc10e82588e4f) (w 0x10c210ec0370216 0x1b2218cb3716ba 0x13c446fcd611b16 0x2e7c25e84bb0382))))) (q (q (q (q (w 0x10aa50bc36b008a 0x22416c825b0c7a 0xc6c1164a91811a 0xc6e548825b0856) (w 0x2aaa091c1230e4d 0x14dc25c4b3386d6 0x96a5a3c48b166f 0x1b2111c22305b2)) (q (w 0x13c45adcd611056 0x121c06784bd0976 0x66c0dd8083173e 0x114682812301ea) (w 0x42a07ac65106d6 0x285c06387190e2e 0x88c07a883d0916 0x48c1b580450ca2))) (q (q (w 0x1b416f831a81eb 0xc6e054845d1ac2 0x3c10e84891975 0x87600b81f7154a) (w 0x20f408582d9120d 0xc6c25d8483090a 0x33c08f821d0152 0xdac02280d3018e)) (q (w 0x42e39380f50246 0xac40fd84f300d9 0x3ec022808b156a 0x2e7c06780fd01ea) (w 0x48c1b5810b0376 0x87400b8cc0843b 0x22c07e81bb1866 0x3d409180450216)))) (q (q (q (w 0x7dc1e28dac8217 0xac600b8ab6843b 0x269418dcb63134d 0x285e27984b6920f) (w 0xac60cd8b5b0562 0x2a450bc45d142d 0xac60cd8b5b0562 0x10744d48b010635)) (q (w 0x38c218dc551134a 0xc6c3cc8aa58ace 0x2d6c03582b108d6 0x6ec5cf80b1019e) (w 0x3741b580450336 0xac608580f50246 0x38c418dcbc50ac9 0x153c58386109603))) (q (q (w 0x270a583c56708d6 0x241c5248b071a9e 0x47c55589079492 0xac455e81a3038a) (w 0x48c06e836b008a 0x3d40858659004a 0x157427b885a8563 0x48c1588b0781a6)) (q (w 0x2c1e0918b068563 0x36340d181c5120d 0x3741b58045173e 0x42c32c80250246) (w 0x2d861588b0701ea 0x196401280dd1601 0x10aa580c0f50216 0xf14675824b063a)))))))) (q (q (q (q (q (q (q (w 0x12dc2358aa4863b 0x33c08f831d01ba 0xac407b8b0716c2 0x1141b581230216) (w 0x20f41fd8b5a954b 0x231a5b9c5390a7e 0x2a94463c4470aa6 0x47c18e8b0116e6)) (q (w 0x2c1c5b080b1019e 0xdac15880fb01ee 0x9469940f78216 0x3ee085865901ea) (w 0x1114274850f09b5 0x7045cf42b19be2 0x136e1b580cf063b 0x1b401b845d1769))) (q (q (w 0xebc1c6826d04ea 0x2a9641e840b0912 0xdc22e84cb1d5d 0x94c20f81f700da) (w 0x11455282d9057a 0x136c0ad80ff06d6 0x42c32c80250246 0x3dc07e80f901ea)) (q (w 0x2c0627d85c6954b 0x117455282b1096d 0x7ec125806d0856 0x121455582ff023e) (w 0x3ec1e2821d006e 0x3dc34580f909b6 0x3d40858659004a 0x3d61b580450246)))) (q (q (q (w 0xf1450b8eb300d9 0x34c26d821d049a 0xdac07a813d018e 0x1d8438e40f7808a) (w 0x121424383c5025a 0x120c0088cab05b2 0x136c10e824d0376 0xdac09e80c701a6)) (q (w 0x3e607a888b008a 0xfdc07dc8391be5 0x441e280f9084e 0x93444581bb0906) (w 0x31c06984db043a 0x3d4022836b027a 0x86c00740f781ee 0x182c52440f983ee))) (q (q (w 0x68c0228aaf0b9e 0x42e07b80f51116 0x26944d3856100f9 0x241c524860b0aa2) (w 0x34c0588aaf0247 0x68c022836b027a 0x4b607b80f51116 0x86e0fd82df1971)) (q (w 0x122c25e853700da 0xac626d80450ca2 0x7ec2418d8f00d9 0x96c65c81d90072) (w 0x12c01280c709b6 0x2abc1b5813d01a6 0x122e15880f5008a 0x1b429b88c7097d))))) (q (q (q (q (w 0x12c012848b05be 0x2c426d8aaf025a 0xdac07a813d01a6 0x35ac15880f7008a) (w 0x3ad2096c10b01ea 0x2ad2158c571090a 0x48c025802519ae 0x136c557803b090e)) (q (w 0x3dc0d180d30162 0x6ec09680f90562 0x4f4063810b1116 0xee07a804506d6) (w 0x211427886f500d9 0x32ea245cab50976 0x34c32882230022 0x6ec022836b027a))) (q (q (w 0xec09680f51116 0x12c012848a89e3 0xac401d84f10246 0x3dc085812d01f2) (w 0x34c06381a30376 0x2abc26d888b0162 0x3d41b58045027a 0x12e422e80388077)) (q (w 0x1141728541196a 0x11437a806d06d6 0x2acc12d403986d6 0x187a07bc36b008a) (w 0x7045af40f987fa 0x42e07a836b019e 0x3e612080f90459 0x48e2a8841d1909)))) (q (q (q (w 0x161409185511365 0x120c59b41238076 0x1c9a096c45d0022 0x171a091c1230162) (w 0x15ec2c9886309e6 0xec2c2858b0cae 0x3e409641c18216 0x31c0978b131522)) (q (w 0x96c09183c50076 0x1b40fb836b008a 0x2aac0858cb903f6 0xc8207cc12306d6) (w 0x4cc120871d07fa 0x31c10e824d025a 0xb7c16c806d1666 0x3d41b5804501f2))) (q (q (w 0xec2be85850b1e 0x3e609183c50216 0x10ac1fe84c70021 0x1072096cceb0496) (w 0x10ac058840b0aa2 0xf141b581330496 0x132c3374133825e 0x10ac1fc84310a96)) (q (w 0x22c36f81e10496 0xdac096813305fe 0x874126812f078a 0x34ec218412d818e) (w 0xae41fb825303c2 0xb6421582bd0582 0xf141b5812f025a 0x2faa096c36b1556)))))) (q (q (q (q (q (w 0x107c10e8b5b1cca 0x1b4063812f03f6 0x12c4256812d11be 0x48c1e281c101f2) (w 0xec2c2836b008a 0x194410d40f98216 0x117425c412381f2 0x2ccc063824d090e)) (q (w 0x1143288d0509e6 0x48c03680f906d6 0x262c3c3412d8216 0x3e432885850b16) (w 0x219a01dc03b008a 0xec097c0831b4a 0x19446828223168e 0x1b407c836b008a))) (q (q (w 0xee096810b0246 0x4ce22e8087025d 0x2d1c01d8487025d 0x194468282230266) (w 0x1b407c836b008a 0xee096810b0246 0xee01d80c70e4d 0x2d1c36984f90e11)) (q (w 0x121c589412d8a82 0x6ec09b80c70072 0x364c65c812d1052 0x48c036803b05ca) (w 0x3e432882231a0a 0xdac02280f50216 0x32e410f82008073 0xe4172836b1b26)))) (q (q (q (w 0x19c46f4403b808a 0x193a07ac4b90dfa 0x34e407a8643094e 0x1d942c2813701b6) (w 0x90c21a88a70336 0x19c14c828b052e 0x32e441481bb0076 0x88c01c82e51b26)) (q (w 0x387a01dc04506d6 0x36c69c84b90c86 0x10f43b8820100ce 0x163c2c58585026e) (w 0x20a4453819b07f2 0x1094213825b1972 0x1141b582230072 0xb7c10040f58076))) (q (q (w 0x26d207cc25b04b2 0x111c728410b8aa6 0x19044c584b90cee 0xfe413b803b0c8a) (w 0xdac11180f91052 0x10d2091c039008a 0x48c16f8cb9052e 0xe407c88290376)) (q (w 0x3d4022836b0446 0x229c2438d7081eb 0x162c07a40f9897a 0xdac11180f90b0a) (w 0x67430040f5808a 0x48e578855281f3 0x1e62096c73913ed 0x35aa097c751077a))))) (q (q (q (q (w 0x8c43e241338bee 0x18a437788e304fa 0x80621c847e8383 0x86e2378473141d) (w 0x2fb210ec6970f31 0x2c3c6a3421f8d0a 0x38fc03642439112 0xac65ea897884ef)) (q (w 0x1ce44e543bd978e 0x2a2c4b7441f8e6e 0xe22212c73b12e6 0xc42218c2a7198e) (w 0xf8c4c0443d96ee 0x115c4d0446f92a6 0x30445bb8e3a88e7 0xe1c0cb81e2890f))) (q (q (w 0x1cec4b5448b871a 0x26d2256c9d3094f 0x1ce447f44b1958e 0x136e3fa898e898f) (w 0x242c4af8b8713f9 0x14de1278d3289e3 0x2582321ca67130d 0x176c4b046458e72)) (q (w 0x1104756806c8dfb 0x1c9e02e817b09ee 0x34c431c5511369 0x5d40e348a78162) (w 0x2ad404585130c46 0x231e39c89a2838f 0x15c246fc7391329 0x270a246c579091a)))) (q (q (q (w 0x2aa412e44f189e2 0x2ad43818cb5120f 0xdc40e5808b0112 0x1c0e2c380451656) (w 0x173c319846b0ae1 0xf8c189875b01ba 0x283e3b28bac9317 0x1ce4433856b1025)) (q (w 0x34008800f0e5e 0x19c1368d3a942f 0x219c40a8a1714cf 0x3c006872f0e76) (w 0x6fc4094a178022 0x1024397873910ce 0x3c6bc873b102a 0x35e20dfc011001a))) (q (q (w 0x194c64e4a918e72 0x41c54888d2954b 0x162455248d38e22 0x2aa62d78aba954b) (w 0x3c0068da510ce 0x234e6bc88d30022 0x214a559c5af020d 0xdac0f08529167a)) (q (w 0x96c12b832306be 0x3c00680351052 0x19340884abb8022 0x2bc639b88208223) (w 0x2c1e2a286570979 0x1ce443385a91025 0x44007800d0e5e 0xa2c1294b0f9af2))))))) (q (q (q (q (q (q (w 0x1aa450b4b1385be 0x285e6bc87371042 0x1c5c533857b0dbd 0x1d6c2ed8d6f0ad6) (w 0x35e439b8821142e 0x2a444098b0f11ae 0xf54006800f0022 0x15aa205c3090816)) (q (w 0x1cec40a83871626 0x35e401a88290816 0x214c1b58a911026 0x440068da510ce) (w 0x1654735440b801e 0x35e4008800f001a 0x94c21481368b2b 0xbd417b81e10162))) (q (q (w 0x214c205836b0722 0x4401a883d1052 0x1654435800d001e 0x2aec43940358a52) (w 0x219c2b582df0b5e 0x3c00680250e5e 0x4de4698d790022 0x4dc38b8b871add)) (q (w 0x165443580351026 0x2c3c46b8d791522 0xd6008800d001e 0xd4195859510dd) (w 0x44007800d0a52 0x368a01ac8d3187e 0x34008800f049a 0x1bec4104035806a)))) (q (q (q (w 0x1cec39b8815026f 0x1c6c204872f10ce 0x176c2ea8d6f1026 0x102e008800f001a) (w 0x1cdc1ea81371025 0x34695875b0e72 0x102c09bc011001e 0x15aa01acda1006a)) (q (w 0x3684214c6a914ce 0x1ce440980351a56 0x2084006800f0022 0x299c6ef40358e6e) (w 0x3c006873b102a 0x1a545c645958022 0x6fe39c8813037e 0x4401a87d911ad))) (q (q (w 0x35e46d0800f001a 0x87610e812e806b 0x3a5234acaf11af1 0x219c70988150b66) (w 0x1ce440986951b4a 0x3400780111af2 0x294c3aa8a3e8d2b 0x14a41a0869510d6)) (q (w 0x346d28867049a 0x234c61f8011001e 0x1a566bc803510ea 0x21c41a38bbf1af1) (w 0x30fc01a88750d2a 0x10a43ad469591a6 0x208458788d70bb6 0x204c39788670e6e))))) (q (q (q (q (w 0x35e439d88150e72 0x10a60078011001a 0x21bc214871b1add 0x44006800f0d2a) (w 0x10a43aa8d788853 0x35e409b8da08d2b 0x35e421487570d2a 0xf8c38c886e8853)) (q (w 0x290455488728d2b 0x1f66006800f0022 0x10343548719037d 0x342148c9b15e2) (w 0x235a0dfc00f0022 0x165609b840b0b2a 0x2f9c5918b39183d 0x16543668019162a))) (q (q (w 0x12346b78ce10bd2 0x173c205881311ae 0x21cc0df81370e72 0x1f8c3ec881f1552) (w 0x21d41a3840d1002 0x1a544698c3f006a 0x4441e84291936 0x66578800d001e)) (q (w 0xbe40b282871831 0x4de17a86290c56 0xbd40b282870845 0xdf409b41bf85f2) (w 0xd043a288010fc6 0x21d40f788d3187e 0x21c41268529006a 0x34008800f0032)))) (q (q (q (w 0x44007800d046a 0x266a006cd791b42 0x1ce44c0400f8cf6 0x211201ac24f0033) (w 0x16bc01a42358a26 0x29b201ac761131e 0xd400c424d9ab2 0x26d201ac761131e)) (q (w 0xeec143cca51896 0xeec126440b86d2 0x21404188d2849b 0x10241c44423810e) (w 0x11ba214c15b119e 0x19bc354875b0e72 0x22413c854b0996 0x102c3898bc50852))) (q (q (w 0x1b43af87610e2a 0x9340ed84230516 0xbfc652824f019e 0xeec1b48301018e) (w 0x9e427d875084f3 0x31c126828b00da 0xbfc180824f019e 0x9e61dd8369194a)) (q (w 0x2c340bc81db058d 0x28ec14787df00da 0xb1e1dd875109f6 0x3502165c0670595) (w 0x20e40368b910156 0x1d4427d80130596 0x16bc12740138776 0x4e00982c70817)))))) (q (q (q (q (q (w 0x1d6c39c86af1399 0x10a65c384c6858f 0x10a4246c73912a5 0x14a66a989b68853) (w 0x27a42cac7391391 0x10a439c89c68bd3 0x18544ef44298e2a 0x2f1413c80350852)) (q (w 0x4e009875f0816 0x14a201ac739136d 0x4e389840b0026 0x42213cc08d0811) (w 0x108c30b808b02ba 0x117c6a081f90e52 0x157445d87df0b86 0x4c18083050b5e))) (q (q (w 0x1ca407d4109994e 0x117c00988bb0976 0x1d4439084ba81f7 0xbfc71f8299008e) (w 0x117c24187df01f6 0x18bc08480d5194e 0x104475389f681f7 0x1d42208c62f0d2e)) (q (w 0x16bc5e284110e46 0x356c0fc82ff06c6 0x1f7c06680fb0846 0x2ad207dc62f0212) (w 0x1ac2a488bb0e4a 0x2ad2084c62f0fbe 0xa6402387510e42 0x152408482ff1c7e)))) (q (q (q (w 0x18bc3ef806b194e 0x2f1c05d40fb81f6 0x10462df88388213 0x108e4b287411329) (w 0x1cb2214c6e70835 0x14a61b184838eda 0x2c1a2a4c36b14f1 0xdda30ac58b008a)) (q (w 0x1b4c00643779242 0x232c69946178daa 0x1a564d18ac10cf2 0x1c54021890704b5) (w 0x347a021c6550b0e 0x16ec4da46979a36 0x15144d186931582 0x1934383870d0cf2))) (q (q (w 0x346c69946d58d9a 0x1db638b89c48e53 0x1ca636687290cdd 0x19e43488cf50285) (w 0x27f45e089790e52 0xb144b0898f0662 0x91c120879913f6 0x1c6436a82e505c2)) (q (w 0x1a442a187048483 0x150e6ef8d32848f 0x44434b866f0d1e 0x1b3432682470482) (w 0x1ca2120c6d505c2 0x91e3b1870105c2 0x1b3438486930a85 0x9043b182470c9a))))) (q (q (q (q (w 0x19ba120c2410c3a 0x1a44384824789d2 0xd7c04f45438d9a 0x19c42558d9304ae) (w 0x150c08885110a8e 0xb94366864d0e12 0x95e73189788223 0xec486833715c1)) (q (w 0x19bc4e2850f188e 0x1c644b089fb0e2e 0xb94366864d0e12 0x44612081110406) (w 0x3514255cb651b61 0x95a288c73313a6 0x95e267873507aa 0x251c04f8cb90b41))) (q (q (w 0xe4442d8151071a 0x15443a480b11146 0x1ccc4e98d45136a 0x1934172854313fa) (w 0x19e43c586930a22 0x9044fe87730222 0x274c5e280628223 0x277c3ef856b136a)) (q (w 0x18e0338045138a 0x2434073856b0635 0x27144b0806700c6 0x299c57e897880c7) (w 0x1a3c33784ed00da 0x144667c89d28637 0x13a45e28b2d0971 0x19bc0368d9f09d6)))) (q (q (q (w 0x2482275c9c50d1e 0x299c14584871542 0x243402284eb05c2 0x19c432680630636) (w 0x263c198868f0d9a 0x25844fd81110eca 0x90438b89c50e32 0xb84276806c8637)) (q (w 0x19bc18d8d090e12 0x1a3c366864d0482 0x170c2f844eb8222 0x44418d89a309d6) (w 0x1b438b80628223 0x1c6433784e91a12 0x1c1c17087050482 0x18e366864d0222))) (q (q (w 0x24341b280cf16bd 0x10641d081b3128e 0xf540cd8191082a 0x3424006814b148e) (w 0x9044ef866f0a1e 0xcc416d82c50e0a 0x25844fd8a81131e 0x1b403189fd0e32)) (q (w 0x1934088870705c2 0x27f45e182470d9a 0x1934366870500c6 0x36740a140638222) (w 0x27f433c866b1a62 0x168a0c8c6cd0d1e 0x251c5a08409033e 0x19dc13987490742))))))))) (q (q (q (q (q (q (q (q (w 0x1ccc4e981510322 0x19e438c86cd131e 0x1a3c4fe878b0d22 0x173c304419180c6) (w 0x27f439989d30b46 0x1c5c1ea84ce848f 0x342401d8d9d0716 0x5441238ab10cd6)) (q (w 0x277c38c873313a6 0x355c34789fd0f16 0xb9438685250d22 0x9040c8864d0d9a) (w 0x27f445180630222 0x32031c0630d1e 0x9da042c087010a 0x21e1af8bbb1ac2))) (q (q (w 0x27ca041c0830109 0x92c21a40858d5a 0x6461fc800c8223 0xe1a120cd270572) (w 0xa640fe424787f2 0xae6425890c8497 0x72216dc2750719 0x41c699417382e6)) (q (w 0x3aec0b7806c8393 0x16c4083431b8712 0x93c39c8694899f 0x93c2e287611656) (w 0x1ce448644eb883a 0xb1c71144eb89d6 0x5d421a82e50bd2 0x35941ea836d0b8e)))) (q (q (q (w 0x1c4446584fb076a 0x93c2e280130ec2 0x2f12275c4eb021a 0x93c275850f8e26) (w 0x274c28782c689d7 0x10d417285e909d6 0x1c442e383d502ea 0x232c3b084fb1aca)) (q (w 0x93c2e2836d076a 0x150e39b89ca89d7 0x27da287c24f0a1d 0x17c64ef898f15d6) (w 0x1ce449c8a2b11fd 0x26e458b89008c3b 0x101620287508c9b 0x154433c8b6915ad))) (q (q (w 0x1ce42d0466b9dbe 0x107c44d469191fe 0x1a5e46389948d2b 0x2b144ea46ad9482) (w 0x263a36ac9970e22 0x93c25847018e72 0x26dc56289c88e1b 0x1c446db8739132a)) (q (w 0x93c28787131656 0x93c58b86908e53 0x23cc5c389468d23 0x93c2e280130d22) (w 0x1a443a189368d23 0x287412785c50026 0x143c38987150e52 0x1c3412785c50026))))) (q (q (q (q (w 0x193459586d48d23 0x1c4c34889551372 0x1542287c50f0e2a 0x23b4454832515ae) (w 0x130c2958b108c9b 0x137c21d878d0fe2 0x1edc5e787808877 0x10ec2cc8437028e)) (q (w 0x23b44fb864d073a 0x30245398bc50e72 0x1d7451a854f18ae 0xdf4127850f0b8a) (w 0x10ee6a984eb0e02 0xf8c16387111391 0x2f1421d898113a6 0x13ac28785c50eba))) (q (q (w 0x19144a9443b849e 0x93c258824f0876 0x15a455a443b8e2a 0x2af40b483888963) (w 0x12c4045808d0812 0xdc432c80450b1e 0xe1c0cb840882d3 0x1a542f44371871a)) (q (w 0x28d40b486610d2e 0x143c3a6875d09d6 0x1c5421d824f0b8a 0x4b609689cc82d3) (w 0x24e20b4c71102d1 0x171400981691a2e 0x18745634169849e 0x171400981691c46)))) (q (q (q (w 0x34ca0b4c713049e 0x1a1c0e0443b8026 0x162470041c199de 0x126442244c38ebe) (w 0x14cc00a81cd0116 0x163c02286591bba 0x3884595875d16a6 0x271432c89470986)) (q (w 0x153420687110e26 0x137e0838bd6839b 0x4c4bc87110a9a 0x27a43a680fa89d7) (w 0x26d438887150b06 0x1c4c3af875d09d6 0x1cb42c184de81f7 0x4c4bc80fb0e22))) (q (q (w 0x168207dc65906ce 0x7344c787611656 0x3ec4a384c3178a 0x93c2a687130cb2) (w 0x27120e6c6ab0a9a 0x2ea26fc9df0a22 0x32c1eb44eb81f6 0x130c4ef890d09be)) (q (w 0x1c544b08713138a 0x38043b0898f0eba 0x196438880fb128e 0x32e0e689b50b06) (w 0x1140e5808b0961 0x1d8427587110196 0x1c542c18e010eba 0x130c0e689b50e26)))))) (q (q (q (q (q (w 0x32e32c80fb128e 0x1ef207dc16318a5 0x146c33a41cb87fe 0x100470541cd8ce2) (w 0x340cb8b2087af 0x228c36886690d9e 0x137e1fc8de68987 0x27f426f838d0805)) (q (w 0x65c02e83d70986 0x1b4433486cf001a 0x195c1bb43d78d1e 0x25845f1892a8987) (w 0x22c13c44df93d2 0x1ac46c286ec84f3 0x1b3c368800c89d7 0x15fc3b48e008a1f))) (q (q (w 0x8ee1b1823a8a23 0x10bc21a82b305d1 0x15a629086008a67 0xc022bfcc5b0601) (w 0x32622c7c0cf06a2 0x176c4a345c58ebe 0x17442445e9926e 0x8ec41c461d8822)) (q (w 0x101211dc761078a 0x2c043a843cd879a 0x182c43c8608880b 0xf1e1e38d0c8c9b) (w 0x24aa334c7391255 0xf1c3cc46918e5e 0xfd476d892a878f 0x244c1da8dd28d2b)))) (q (q (q (w 0x1a54217892b0e76 0xba234bc8f1038a 0xa241c341938326 0x24a20c9c42b0326) (w 0x1a5c3b382e98d22 0x2f341918bcb0686 0x2d240c94697921e 0x244c1da891d0ba2)) (q (w 0x1a54399892903d6 0x64e48f891d1236 0x64a355c7411225 0x1cdc49141938e36) (w 0x1a4449486fb1256 0x1a540c981eb1226 0x1a5c5e68bcb0646 0xb8e3b282e28327))) (q (q (w 0xc6e27d805d0635 0x244c0c982e31ba5 0x24ac5e58bcd03d6 0x19a448e41938d2e) (w 0x1dbc21a41938326 0x5ac12642e3838a 0xeec318838d0156 0x1c442d7804a8157)) (q (w 0x5ae084872c8097 0x339402585c70b06 0x17944e4404b8eba 0x18640b546699376) (w 0xa4c387804b0b52 0x5ec03680071aaa 0xf3a025c75d0ea2 0x5ae0bd82b502d2))))) (q (q (q (q (w 0x26d472a8de510a1 0x1c540b588cb178e 0x5ae3ae8713178a 0xac400985b3178d) (w 0x1704279816b0026 0x12c03585bd0b66 0xda025c75d0ea2 0x107c0dc40378202)) (q (w 0x5ae5f1891c8203 0x6e620f8c9f13a5 0x12c347869b0ad6 0x2be05780828097) (w 0xad64c083dd12d5 0xf3e04580890dc1 0x18663ae8d510d41 0x1a4602586491565))) (q (q (w 0x25fa34ac7411391 0x22dc33546978d4e 0x23144bd894d064e 0x29044438933122e) (w 0x1d7402586530caa 0x12c32486531cb6 0x1a86355891c8cd7 0x19ac30c847515f2)) (q (w 0x1a9e02586550d22 0x1aae4a4874112a5 0x19ac30c86910d4e 0x1a9c34a896e8d4f) (w 0x186402586490d22 0x1a5c4b446958cd6 0x186402586550d2a 0x19ac30c84230cd6)))) (q (q (q (w 0x1c4c348804b0ca6 0x232c34781008cd7 0x1a4402586530caa 0x4045e38db68203) (w 0x192432986910cd6 0x40633585910096 0x246c4dd887d12d1 0x260234ac97f12a2)) (q (w 0x254c4e489d317b6 0x1a443564697923a 0x1602353c04b0ca6 0x37844b446ad8b7a) (w 0x1a4421187131cba 0x1954350804b0ca6 0x1a44355804b0d22 0x40433489e88847))) (q (q (w 0x12c32484230e26 0x1c4c5a141018d22 0x24d43df833f062a 0x24644d5894f11f6) (w 0x192432a81010c32 0x242080c6a70096 0x40400986a70d22 0x246080875d0d32)) (q (w 0x12444986690cd5 0x24434886530caa 0x1a9c02586491356 0x12c324871313d2) (w 0x12c32489ab0b22 0x39744d241018d4e 0x16444c88919129e 0x12c32986550e26))))))) (q (q (q (q (q (q (w 0x269219fc1010d4e 0x24644a78e5d0e26 0x12c32986551322 0x1a5a080c1010d4e) (w 0x1a4434a82b10bca 0x224c33586490c32 0x194c02480910e26 0xcfc080804b0caa)) (q (w 0x52c1c7404b8e2a 0x4060258d328123 0x37a215ec2bd0455 0x27a219fc1b90816) (w 0x268a211c9a3168a 0x263c4ef892b17c2 0x255437e89508bcb 0x24c41f189468c33))) (q (q (w 0x13c627889dc8c93 0x1cbc4f8842313ed 0x37dc37f83028847 0x282181c36701a6) (w 0xb942c18043011a 0x19541b6800b0ed6 0x1d403b86c68143 0x1ce42d789cc80eb)) (q (w 0x170c41c407793ee 0x35b421a43679aa2 0x19a61d78a971b32 0x34a2335c32717e1) (w 0x41c096407780ee 0x2b1203bc71100ee 0x278c302855f1b7e 0x58c3054691933a)))) (q (q (q (w 0x1a561598d6c82c7 0x120234bc0cf1b19 0x6d427f87b90fd2 0x153c305860904c6) (w 0x2e243ad41b58ac6 0x1a8c2e343eb87d6 0xa642a584fb0cc6 0xf143a8817916fe)) (q (w 0x334145824c8d33 0x9360bc87df0b5e 0x295a099c5790265 0x20a350ce851aee) (w 0x1a54217414f829e 0x1924496442f886a 0x14f629e89fc8c93 0x282234ac5e719e5))) (q (q (w 0x540ad46a3808a 0x5600a80da82b7 0x20a051c0a30105 0x31c04140db82ae) (w 0x3260648082818f 0x20a0a9c1530105 0x334041414d829a 0x336691833e8107)) (q (w 0x10f20abc6cd101d 0x3794381443d8612 0x70602c81c08d4f 0xbe2355c0331031) (w 0x5942aa46d58172 0x1bfe2f08b668dfb 0x2832380c0b1015d 0x198a381ca2f1906))))) (q (q (q (q (w 0x195c387868f0d36 0x25e2331c2e50a8a 0xa9402f470d8e72 0x16bc6f347298a1a) (w 0x1abc4c54743978e 0x25e42d48bc68ebb 0xd5421947639c16 0x41c696476b838a)) (q (w 0x25dc386896b0b5e 0x183204dc7110136 0x1c5c4b4460d8bc2 0xd5e1ab84828ee7) (w 0x15442a78c091961 0x7143b785488907 0x1ede3618a6a8a93 0x2ba23dcc6510049))) (q (q (w 0x1ef6304860b09ca 0xfee1fd83fd0019 0x1b823dfc4610ab9 0x323ecc7071752) (w 0x17323f1c5fd0bf6 0x1fc6043885b02f2 0x17de2fb85f90019 0x18ca2fcc3511949)) (q (w 0x26a400c6370556 0x2fc4d348138e76 0xb04714481591fe 0x207e613809a9033) (w 0x23cc5218717126d 0x24b43248e27127a 0x192412889369043 0x23cc49887790e26)))) (q (q (q (w 0x243c496893d041a 0x1de441042518e22 0x250c487892d1262 0x149c304425184a2) (w 0x176c4c745278ba6 0x9f4152877e8ef3 0x227213ec6ed0de6 0x10bc17f482186c2)) (q (w 0x1db44f4483d878a 0x22a41cf8ed89097 0x3502428c67b11da 0x16a42b587771496) (w 0x214e371840d0e3e 0x21464298851128d 0x268a429c6cd0ce1 0x1d7c10e45f18be2))) (q (q (w 0x10962128a7c843b 0x18aa42dcbb113cd 0x2b344b041238246 0x31c0574867938a) (w 0x27dc56f89de90d7 0x1c4438981c690df 0x194c2c481c7808e 0x35ca438c5450ed2)) (q (w 0x141e283808d0a3e 0x1b8437b82890ce9 0x35cc28a84d71922 0x23404486028a2b) (w 0x16942dd86230a2a 0x11842838aa5026a 0x1624396854508be 0x194c389871110e2)))))) (q (q (q (q (q (w 0x4c465041358ed2 0x1cb42a281350aba 0x21c42c486530ed2 0x4c402585368263) (w 0x1c443898ab48263 0x118628981358b12 0x141e2de85a71a65 0x1cb2230c58908c1)) (q (w 0x144e2c484f5160a 0x4bc084c5a90211 0x1c442c4872d0a26 0x1cb423088bb06b6) (w 0x221419f435b8b12 0x12f409a85170a3e 0x188c0ba806d08d2 0x1624396850706b6))) (q (q (w 0x16fc41c833e826b 0x13d209ac13500ba 0xd7466181351b8a 0x4c403b85890e5a) (w 0x4d62c481c70e22 0x2f2423184d71109 0x5d629c853f0d3a 0x5d60ba85b9156d)) (q (w 0xb2c1258a370609 0x71e02e801708be 0x104423386131791 0x14fc0e381750b92) (w 0x207a0bac71100ba 0x16e434e88850916 0x1b4182828f146e 0x5c02e82cb0496)))) (q (q (q (w 0x5d425d84990886 0x1c441b987150e26 0x14e429f85890262 0x32098c047026a) (w 0x4d61c3840107fe 0x204c0bac21d067d 0x71c39784f4838f 0xd7466187110176)) (q (w 0x2ee09885890e5a 0x4c669985a5020d 0x212408441c78e22 0x1cb405d81c7025e) (w 0x1d7c1b340bb8b12 0xcfc5eb8d330ec6 0x19d428d84d68213 0x144467d41c78ce2))) (q (q (w 0x24ac61789f70ca6 0x2f5a125c62f1cf2 0x26c12589fd1566 0xbb46e0424b8c5e) (w 0x296c4da42cb93fa 0x5d416586530a22 0x24344b0892b0496 0x14a45f28357128e)) (q (w 0x1c444f485890176 0x87455982b08177 0x2ec32982cb067e 0x2f5c04d41758e22) (w 0xb2e27782da8497 0x1c9451285b70391 0x1c5473c8a7b03c2 0xcfc30e89fd0e22))))) (q (q (q (q (w 0x194c4fb8175128e 0x169442b41c98176 0xe3412381c518b6 0xebc33483ad0632) (w 0x72470583630f1e 0xcfc0ba89470c3a 0x4c205dc0bb0ca6 0x2ee38880bb0ebe)) (q (w 0x29f2098cb7b0dbd 0x1c4c4e284750e2a 0x5d64d1871113d2 0x2dac6a240bb8176) (w 0x25841998cf08393 0x27a4495890d0e2a 0x3a0429b4333938a 0xcfc11d89fd1146))) (q (q (w 0x2d4211dc7130666 0x27a448680e7065a 0x263c495871512c2 0x329211dc9c50476) (w 0x41c6a280d3153e 0x4c125432d86d2 0x8ee11d832d1a66 0x8ea125c43b0135)) (q (w 0x14da11dc7110e26 0xc9c72443338e8a 0x1d3c1ea84de864f 0x1c4411d89470e2a) (w 0x7bc65f896086af 0x1c5449582cf128e 0xc9c7128357131e 0xccc4fe804b13ee)))) (q (q (q (w 0x27a4495823b128e 0x392205dc7110176 0x24ac11d89470cd6 0x2ee0ba80bb0b06) (w 0x24ac0f78c7f12c1 0x8ee39789d082eb 0xc9e14b817700d9 0xeaa199c017038d)) (q (w 0x1e443ed8789111a 0x7bc1a080810f2a 0xd5e42887a68103 0xbdc2d787f91369) (w 0x2bbc31481b906ae 0x198447688a9067a 0xd9415d435b8cf6 0xf545778c5b06ae))) (q (q (w 0x29b41c683230b5e 0x22941478a250156 0x1d4427d806d0532 0xd6c4a383bb079a) (w 0x27ec330898f13ee 0x33c20242bb8eee 0xd241dd8301121a 0xd5e4c783231cce)) (q (w 0xd6e1c88b4b0c51 0x2d5c4a38ad70ff2 0x26d42a783570aa2 0x23b4454816706ce) (w 0x27ec15d89f10eee 0xaee32889e882cf 0x2b3c47688a90409 0x263c4bc89fb0736)))))))) (q (q (q (q (q (q (w 0x263c1c982f70172 0x31a44da420592f2 0x27ec4a38e67040a 0x37ca102c16712f2) (w 0x8140b387771a4a 0x12045f4845a840b 0x25e41028bd686af 0x17c4486416782ce)) (q (w 0x78424d894711de 0x2d645b28a7b16aa 0x27f44c786830bca 0x8160b389f70936) (w 0xd760b38deb13f9 0x61c03588410501 0x2e3c08b84e31a8a 0x6cc58d80b10c22))) (q (q (w 0xbfc48683050646 0x23b443488a9140e 0x23c4da4281888e 0x251c1c883a50502) (w 0x6343a48db303c2 0x25e44e986270c52 0x263c4ef87350e66 0x8144d1835d13fa)) (q (w 0x30e20b3c9f702ce 0x398a102c7810306 0xa061fb8e4d099a 0x148c1aec71713d1) (w 0x78431384470cbe 0x1cd44bc873313a6 0x37a431489fd0d06 0x27f44fb868313f6)))) (q (q (q (w 0x243415d8cb886d3 0x2ef408e82df0702 0x98c2ee86071a8a 0x1e243f3802d08b6) (w 0x21a4454879104fa 0x126c2a6840d11da 0x1f8215dc1e1045e 0x1bcc2ee8729054a)) (q (w 0xaec2718bf910ba 0x189c3a482f305de 0x1ccc4e9840d1152 0x1a0c31481f1045e) (w 0xe9c3a442bb91da 0xda415d89c485df 0xbbc31481ef1256 0x27f44fb8683128e))) (q (q (w 0xaf215dc16713be 0x2d0438b81df1ce2 0x228c6d9826d0cbe 0x111c2d68d451bb2) (w 0x1a0c53d862703c2 0x39c57f42bd93fa 0x2c4495896110ce 0xc14191835f069a)) (q (w 0x271445183af152e 0x281c486836983c2 0x1a0c53d8627088e 0x1ccc4e982bb057a) (w 0xaee4fe89f702ce 0xda45c785dd01f5 0x29ec59d87490c22 0x14c420688a9138a))))) (q (q (q (q (w 0x21bc4ef8b0b054a 0x1a0c0b382bb1346 0xaa07dc9fd13ee 0xf408e80df035e) (w 0x2c44958961046e 0xc14191835f069a 0x23b445483af152e 0x36244868bc303c2)) (q (w 0x189c43684470896 0x27dc4fe868314f6 0x268c4ef8b0b01f6 0x1a0c0b389fb0576) (w 0x9f207dc9fd13ee 0xbbc53d8ad510da 0x268c29880fb128e 0x277c47688690576))) (q (q (w 0x59c4fe8683081a 0x2f3c17d40fb93ee 0x26d43a486290e6a 0x21a44fe868301f6) (w 0x59c20689f711da 0x24ac6ba890c81f7 0x2c4183835f06c2 0x15440f088ed1152)) (q (w 0x251c31483c5136a 0x59c31389b508a2 0x9ec3ef423781f6 0xac06f803c8577) (w 0x1f9c22d853104fa 0x34c15d890d0f22 0x21a445483070162 0x25842a6840d11da)))) (q (q (q (w 0xf60f083c51bae 0xc5422d82311615 0xac3c880df0fce 0xd84495890d03da) (w 0x22a401e832306be 0x25842a688ed10d2 0xf60f083c51bae 0x29f438b8ae51389)) (q (w 0x305c17f890d06be 0x375c4b0803d0872 0x277c4a383c5046e 0x78431380fb02ce) (w 0xf64fb89fb0c52 0x2ef413183811095 0x22a408e81a90c0e 0x15d42ae41a990d2))) (q (q (w 0x16bc4e9807d138a 0x6a61a181a883db 0x1944101863713d1 0xdac0228cb904a6) (w 0x8dc16f87de846f 0x7b405881a9121a 0x111c2a6845b0872 0x21a447687910fce)) (q (w 0x26d20d4c5311346 0x1e2401681a9152a 0x24ac13e87910a62 0x22a401e81ef03e2) (w 0x10344ef88ed10d2 0x18a40f080fb02ce 0xf64fd89f70c4e 0x37644b080df0629)))))) (q (q (q (q (w 0xd2c1188947000a 0x1f5c1688ad503ca 0xa94629879d00f6 0x18443798b8f0306) (w 0x113c2718bf910ba 0x22a401e805909ba 0x10344ef88ed10d2 0x18a40f0862702ce)) (q (w 0xc1a01ec9f713f6 0xf1406fc361114e 0x1f5c1688ad5128e 0x6945c7890d00f6) (w 0x22a43088609035e 0x18a40f0840d11da 0x1bb437982a500aa 0x16bc4e9418393ee))) (q (q (w 0x6941c087e48353 0x98c305835708b6 0x22a44e28bc500fa 0x165c02b89df11da) (w 0x114235844c834b 0xe0434f41e5846e 0x175c08e89e9005a 0x6bc19d83430e2e)) (q (w 0x2c416f81e5121a 0x15d42ae87df0b82 0x26d40d48597034a 0x111c4ef88ed1152) (w 0x7bc54a892b1346 0x7844fd88ed1152 0x12dc5a784be805b 0x69617f835f008e)))) (q (q (q (w 0x37c4868c211369 0x7960b380fb078a 0x2f120d2c5750349 0x182c0f281a50b5e) (w 0xf1406f890d035e 0x14ac4d1802d128e 0xf40c185250a62 0x18a431381e1088e)) (q (w 0x27dc07d816713be 0xf62c28820805b 0x363404380470899 0x68c292803d1ca6) (w 0x182c304846b01ba 0x27145e2807d16c6 0xf64e985c113be 0xb54023c71b12c1))) (q (q (w 0xcec326871713d2 0x27dc34388691152 0x11a06fc68b121a 0x29f20c1c0dd16a2) (w 0x60c2b8846b0e36 0x27a4043892b0696 0x243406f85cf0e2e 0x170401e85750d16)) (q (w 0x59c4fd89df0b5e 0xd7201ec0fb005a 0x114405e80b50d56 0x175c5e2854f0aa2) (w 0x23b443485970ba6 0x6fc9b513be 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14647012050793696116740),(3,139101912670389),(4,1062978720179380399),(5,1121528812863496361),(6,13825851550),(7,1053952271551668296),(8,113262785314974),(9,139104932552885),(10,954870335467126933),(12,119859653369920),(13,3209985700643312181268),(14,145140366901257),(18,136355080093915),(19,126456052408487),(20,30789882634260),(21,188186834760201105790816354310),(22,1117024664016633964),(23,712711),(24,74962256307227312466083964),(25,843783),(26,119861129764950),(27,873798943896756375),(28,905329640121639065),(29,596757225156414555084433989785),(30,74962256262185817426272382),(31,1148594558451811162241908863297452767048679428),(32,12396644407632502292552),(33,41377109999037996752905982617736036521),(35,14429438006),(36,13423149193),(37,16980582641),(45,15089778950057228369924),(46,1941693),(47,14351918195407746891782),(48,4899495972),(49,9150670557278253686910),(50,139103993340097),(54,13691617436),(58,13503521126143666995231),(59,16712073328),(61,14942214005766452543494),(62,53332421566534),(63,463924094040727625),(64,11327987038219267693487300229837608219092011057156),(65,959373385405841557),(66,9150665994297548857451),(67,959378883769442473),(71,103366241058901),(72,855786744947400861),(77,16711630906),(78,1153060609002537121),(79,12080996517),(80,616566986126437288467179774121),(81,13020446739),(83,382835107129638931),(84,106663500767381),(85,9335034388832285180068),(86,117659959255191),(87,873787398487720084),(89,544964694386090003),(91,918833841128644764),(93,16711483518),(97,10182836931263069331474),(98,292766964886396967),(99,873797844385079445),(100,959373384130699413),(101,1139547608412659838),(102,139104932815041),(107,98966449619093),(108,1121522765751042260),(109,986394983572717723),(111,4543784675879963886114216358543385),(114,968380583385440407),(120,10256632915856673923090),(121,10256777031044749778962),(122,38552297629426327288967101697735540889),(123,4706088541220902511881684694409369),(124,1008928926440472727),(125,1135043461647171710),(128,16712081626),(129,1058448727910678691),(130,60480052453443),(131,136904634491092),(132,136904298938581),(133,116556688818196),(136,633895727164397243246023319712),(137,5839118358),(140,39881545868002231568036238190529790088),(141,117268461085989215634923542),(145,101167217156164),(147,210470662604424519479910858758),(148,1121528813467279513),(150,16107913328),(151,1153060608667295931),(152,594283460882626181205771911355),(153,1013428127551529110),(154,927844889882189994),(155,307028474695962685510693027844),(156,15705047104),(161,810717210548731969),(162,1135024762163806230),(166,873801142919995547),(167,986394981894955163),(169,873801142920011931),(171,1085496718316355740),(172,8855491114250145751124),(173,981891931754954907),(177,53332622680093),(179,1117024664017174654),(180,1121519466746175657),(181,65892655738926300234440757),(182,1071985916682657962),(185,8264970106869923430552),(186,6715371516845296721973),(192,30790016835615),(197,67103352950434537419505719),(198,68726725025845),(200,927847638929727662),(201,810740300024061992),(202,102815747006615),(204,1004406083547381919),(212,139102516133978),(214,69825498636368),(218,16949624572748256250053559657714384920),(219,10625756950164884652056),(220,1917146),(222,50033617788953),(223,20605244905499224986651398805112619012),(224,34156212890492915874398212),(225,8301940156211544694937),(227,8707921668563799654570),(228,8707921669114159513787),(229,1058448729051619482),(230,129758144356522),(231,1008911880453062808),(234,128657222787158),(238,32644133314793692962357254),(241,1076465876877099166),(243,572017631654584351),(245,123157383282747),(249,14499375053308271304738),(254,94569275629730),(255,569517707998534894715126931630),(256,12027664488512367419461),(258,1927017098577316644023509251653636),(260,130304208838818),(267,10846928735012546469922),(268,10847144907794660253730),(269,17115291237433247915540746219387142148),(270,1139547610694820027),(271,14315182367881767813124),(273,70126220802706440843501704),(276,1035923583082487970),(277,1035927981531660455),(278,1035927981531652258),(281,8523382158137434161310),(282,594281344819665946943241633928),(285,138553095872602),(288,7600927858111322349730),(289,8670956110727110565991),(290,9298226471827102138524),(291,869298094726267039),(292,2515206976177037316018260806860804),(293,136903828873274),(294,9335011870834148286613),(295,16711901396),(296,7084369478403971285044),(299,39050514753785102634578247138818375805),(303,35737886433325),(305,51682885541955),(308,842268249215500451),(312,544969643463712790),(315,7527118359970660556956),(316,113812339941558),(320,8707921669112817213615),(322,102266796220470),(323,846777897163366526),(330,1053947878135816255),(336,18777576760563305625786658455459774468),(339,104466155413658),(344,14631256190),(346,8043645209528924586047),(347,8855500134100294574284),(348,16912678936),(353,5608377708591440273463),(355,8855419009925252890686),(357,71939757079051679130943642),(358,76170591740942545474019438),(360,11215908654132681343016),(361,11216124826914795126824),(362,62129319632943),(365,1058449279075770522),(369,72846082535912671599263897),(371,864788446912544936),(372,16912810024),(373,4169256925424154697760),(382,14462675240287337824262),(385,9187464954135887290521),(396,1121502422705283220),(397,130305081458875),(398,534850852614991881575043637396),(399,544968543952085028),(403,112162870960277),(406,1121522765750771865),(409,8707921668563799457955),(412,38387564232374426289176641),(413,53332622417945),(415,2040042),(418,3578961118363514118169),(429,140754467397668),(435,1153060608600088763),(439,8671010166567828152483),(440,7084396503850965909674),(442,1062978719642771663),(443,41210773886070370195046334872392351908),(445,633893007081312119729127932056),(450,120410080493663),(459,4612122903329330618393),(460,1085498367852109997),(461,382838407678042141),(465,8389140525),(468,1541621604640814286542195166150660),(470,11476992165),(478,1786042),(479,35738289111057),(481,106115020071065),(483,77380587593328782422245536),(486,9445872508402115453085),(487,131407344877727),(488,76171108344352201986490524),(491,1085498917742534847),(501,572008833481105455),(504,2292187139033561434403867447132166),(505,122106156644342787438133278),(509,113262651236535),(513,105565935583414),(514,77380587516763741741351068),(515,1080992568865448047),(517,16980582619),(526,954869236425367636),(527,15705260159),(529,8855491124150649462871),(530,8855473085561676562502),(532,34156250072225735244185632),(534,8855491120852920500320),(535,633897842784581568847011946656),(536,76169411041232688092758165),(539,963839595999846431),(542,864723567806701606),(543,9482671412710016098440),(548,391848905400557599),(550,554663031731783739946193559688),(553,3578961118364319547421),(562,109964384469141),(566,3578961118364051087389),(567,8043645207329901330495),(568,10323059685935401072495588114324082314340445765636),(569,1135017065582338117),(574,67103352950434543527174281),(575,12027664488512367419458),(576,12027736546106405347394),(577,25691629219859759550742532),(579,105565600006207),(581,8818408461728264667306),(582,119858982281270),(584,963870382124220470),(586,9298023808193998921884),(587,1035945575865450695),(591,55617229322867031479206024),(592,1085497268340744399),(594,623996741687014830659672703038),(595,119859250716762),(597,14228717694),(598,14631256154),(599,8633923006041897058458),(600,4868352778576129060276274009284744),(601,292768064330965014),(608,807167736690847854188946841669),(609,41210956427756803060080150397653926052),(610,4464548950739855573017),(611,119856969015320),(615,136904634491037),(620,70730351788226114873680031),(621,12886425664),(624,837753099279351861),(629,62129655570511),(631,1071985916615409820),(632,9298167937126104236156),(634,76170813002786740494467196),(647,132507192090782),(652,824258248618221716),(654,1004412131129745566),(659,53332421501005),(665,633897842784581568847280406688),(666,12396716465226540220488),(667,16913473748),(670,1135012671428460607),(673,128657491222618),(675,1008921229322191048),(676,8892344059559786389657),(677,139104127639708),(683,138553499222189),(692,1076483471210889374),(693,16980336812),(697,8560118005450527793189),(701,139104395944129),(703,7822266265150013268120),(704,139101912703165),(710,1121499123700572329),(711,846777347407585433),(712,139104395894977),(713,139104396091548),(714,126458467967078),(720,116558434123829),(733,15101239468),(738,9335174025162698072217),(741,1071985918897512661),(756,963869282814124084),(758,1947346557762028715567063146561542),(763,123710025162926),(764,959370087005331609),(774,572010484359241759),(778,8892344063958369771673),(779,132507192058014),(780,1008923976489754678),(781,7527113854721228750996),(783,58337681405927365620785305),(784,9335011870280768020538),(790,884741),(792,1139513522209980564),(798,113262516822174),(799,9187564034978299257016),(801,8634085138375918829601),(802,12214558774),(804,864791196093374516),(806,2292152473991714181251715154624516),(807,596759038582046463027678879880),(817,77380587593328782959190185),(818,72846340844380046826700936),(821,972894621191807017),(830,8389484580),(831,7181344845),(836,70730241040197231972810914),(837,968391030826508441),(840,8855473093253559754839),(842,50033617985567),(843,9334921796642577555609),(844,77380587588807589803368597),(848,8670974128423617978522),(849,65289410674559257953902742),(850,131398552445001),(851,338961285152716278373193213731963214831769),(853,153824745240926052197010102187981623394308),(854,139103321989309),(863,117572721930475793989894150),(869,2555858464789129534723152861593606),(874,382836758209134611),(877,112161730027669),(878,7181082669),(884,279808000149081972489715122208),(885,101553901355202757373001760),(890,72846340749793457857699976),(892,1139531115201470633),(893,1139539913039397051),(894,46733808082973),(895,69825498177561),(896,873787398487719957),(897,106180727281243881809471345775298083864580),(902,12482994234),(915,129205838307517),(916,117572131562575955409108998),(917,463906499505610799),(929,14295711871),(942,534855081420070523183892463671),(945,15101018170),(949,77379554359468630448930969),(950,15503179862),(953,127006075961402),(956,864744461145137216),(957,14351864145614343290884),(958,53331683188761),(959,1541621601013594069809542570573828),(961,15089787958356128956422),(962,58830784749615),(963,1040442578087477443),(964,3252489),(965,132507057873052),(966,14315015698961427202052),(967,1121502422638174372),(968,14610163604140780027908),(969,14794640053176776130566),(970,14942204997467551956996),(971,14905536733287201587258),(972,16980385964),(973,164713781367789105920887681178640851189764),(974,14610172612439680614406),(975,15053110685876878000186),(976,14352134411075915038778),(977,145657968617387495405552665187032112349188),(980,3252501),(981,292768064398008357),(982,3186967),(984,151099661696032836200064473421676856606726),(986,3186971),(987,69825901224009),(988,1117020815391006889),(990,18112699069057336817763390385066917892),(991,972894631259349140),(992,584378731015122533047078240382),(993,56631359103055),(994,1541591888941272553707278082113540),(995,7950984372632046650567571154272262),(996,2292152473993226904346548179763204),(998,3252519),(1000,8634112146776724946999),(1001,77378373754329416634458265),(1002,1004423127722606779),(1004,633898146602663654818626011310),(1007,16980287660),(1008,14314961658515886014504),(1009,122610245099694),(1012,3187015),(1014,51682885640271),(1016,9298167931629284532393),(1017,9335137974922652352688),(1018,105565599555648),(1020,25692219556204164505796614),(1022,128657893875808),(1024,6912786479),(1026,1085497818096558293),(1027,3219821),(1029,2515296122368746694291070814126084),(1031,1085498367852232860),(1033,16711630975),(1034,8043735262827290992661),(1035,64080152809053744592830486),(1036,131405465510039),(1037,1085496717511090332),(1038,1135039063399334100),(1041,8892402629444485013660),(1042,1139516821147672730),(1043,53332153065504),(1044,113261375971486),(1045,58337681405931763935813792),(1046,53332622876749),(1047,8486367063999016386617),(1048,1153060608600137921),(1050,1153060608600088769),(1052,1153060608599883932),(1054,633901773527511777319536885920),(1056,18776927656597554358921924727409786884),(1058,594281344819634416248291901576),(1062,292768064330965030),(1065,1085497268340842666),(1069,1135039062928752751),(1070,53332622811205),(1071,572013783833649199),(1073,14228111380),(1077,7158151941202637955222),(1083,1139513522209333321),(1085,7248125993),(1086,463906499706937385),(1087,1071985918628692124),(1088,16912474129),(1089,8265123247396846624841),(1090,130857655943341),(1092,1058466322244468931),(1093,65289410719595254227607702),(1096,819754098429468729),(1097,616558824954601489610138919048),(1098,8043600154838470156311),(1100,1116998272919437369),(1103,490939092386095129),(1104,9445818464107142906029),(1105,1523837),(1106,130304276013204),(1107,99516071190654),(1109,139104395993275),(1111,16913170581),(1113,12214837302),(1115,382841706212925469),(1119,46731458977815),(1121,98967321247761),(1127,103366643802266),(1133,71637525768281353465749659),(1135,119860190240840),(1137,7248076835),(1139,72846340826355751168843929),(1141,138552693219412),(1143,959366237774971033),(1153,1117025214377189577),(1170,579387977797812130688010534940),(1208,14462679717496471388184),(1266,696387),(1269,53332152868895),(1271,486424498045124653),(1279,1053937981793280162),(1280,970185872942892988299760815662323831563927556),(1281,7084396501100978446393),(1282,846777347407716521),(1285,508967238213836873),(1286,14462598659850004201478),(1287,1139543212648046780),(1288,579393720195455300176590389276),(1289,84023554552499612493742098),(1290,8670969634170376511647),(1292,112162871140533),(1293,2292184664665414968970542619787270),(1295,111063829340231),(1296,909834889955360855),(1297,103366442524780),(1299,1062978718233223331),(1300,1062978719374139562),(1301,5704687641),(1302,8855256909476933795897),(1303,14499483139698522718212),(1304,15033917536),(1305,6272627105889127948325),(1308,130857656082637),(1310,17115270955029689704737737296297639940),(1311,463904850238169129),(1312,696393),(1313,391847256200241177),(1314,869298094726176922),(1316,16913268832),(1317,1220693),(1318,1058466322579816597),(1319,2089303614319446410256819423412228),(1320,76170997605355808047456415),(1321,60480052191273),(1322,8633941017688204460089),(1323,1071985917487964323),(1324,5704851492),(1325,382836208453361689),(1326,69825498636310),(1327,3252551),(1328,139104395993269),(1329,6912925775),(1330,100063678734341),(1331,1139541563380555949),(1332,5),(1333,60480052387913),(1334,1139515171880214698),(1335,1058467972921188506),(1336,77380144655277889508679840),(1337,696325),(1338,1058466323385409690),(1339,1139515171880214682),(1341,8389533732),(1342,1035927981128663110),(1343,292768064398073901),(1344,77380144857966264442167465),(1345,9298240007917839016138),(1346,1058459725174702275),(1347,69826572509222),(1348,56630687899686),(1349,69826572509254),(1350,77380587593332631518388400),(1351,572019281593229374),(1353,77378373745328265700499616),(1354,3136257270044453634054),(1355,869297544769216676),(1356,1139513522209980501),(1357,7896026217644036898873),(1358,1582186424452580546205703156662278),(1361,53332421566496),(1363,76473450290568017609162921),(1365,1139516820946329748),(1366,1062978718233215141),(1367,68010047216050380687458440),(1371,14228693186),(1372,69825901289551),(1374,534854781291855223646099546248),(1375,4169428067158132719663),(1376,7248453705),(1377,4169459609950059102241),(1378,56631157776457),(1379,119860995547220),(1380,1613909),(1381,16912924726),(1384,11208081511),(1385,8080592741425252499626),(1386,7248191529),(1387,25691887528330432709001222),(1388,46733808017433),(1389,3578961115065449054239),(1390,572019281391706159),(1393,486424497642381344),(1395,14462751801482010001480),(1398,2271870064389243246587865330974741),(1401,7248453709),(1402,292766415130648598),(1403,9999917124),(1405,9150395774467387613225),(1409,1835025),(1412,123156108107928),(1419,51682885427225),(1420,14965989398),(1421,53332622712857),(1422,30789882683412),(1423,7315562573),(1426,15436562534),(1427,972894621258915876),(1428,1058450378654703779),(1429,1153058407294771353),(1430,13355434071),(1431,60480052191267),(1432,91812979466262),(1434,855786745685713044),(1436,490928097672495149),(1437,62128917299273),(1439,12148048029),(1440,8670956115124821647541),(1444,10805321822),(1446,1139516820946329685),(1449,10134208599),(1451,140754468823221),(1454,7584178212),(1455,60755311598650549368701076),(1457,53332421566486),(1458,116561655349317),(1461,1062978718233223341),(1462,7969822190145161461845),(1463,968391031027605652),(1464,508960089911664710),(1466,68727060734025),(1468,103913848504373),(1469,1062978717293699247),(1470,30790016966703),(1473,572019281593294921),(1475,572010484828921881),(1476,61026653888559),(1477,4095641094161963614263),(1479,62129655504975),(1481,1139539911093215405),(1482,7449796687),(1483,5842017337770796250433802786242581),(1484,128657088569428),(1486,104466222637213),(1487,65289410679062857581273236),(1488,391847256133115929),(1490,1062978720179642575),(1491,122609439637699),(1493,77378373745326615895974041),(1497,70124486750212318741995656),(1499,819747501359702073),(1500,71335294313361752313847966),(1502,2292152470062705267505270049783812),(1505,12483281021),(1506,123159933796447),(1507,14631256191),(1508,138554573168812),(1509,819754099503210553),(1510,864790095776915513),(1511,696397),(1512,131957436235935),(1513,1541621599501957116888347532460036),(1515,1785915),(1516,7181017129),(1518,6510329873),(1519,9445872493551460106304),(1521,463904850171043881),(1525,1035932929870848162),(1529,569483248557709473859642834972),(1530,572010484292198432),(1532,62129789739085),(1533,360328106927792153),(1534,19647369110715133164027937),(1535,11216124833512066236456),(1537,1071986469458256035),(1538,53331481862169),(1539,8855473088856519991360),(1540,5704687635),(1541,115708965801159593283899495581450191814660),(1542,490928097269751840),(1543,30789077336081),(1547,959372836119945369),(1550,16711139414),(1552,5704491033),(1553,2064443),(1554,752701396206807393104721936416),(1557,1080992565509873716),(1558,8855473082259450224692),(1563,954862087989067925),(1569,970574310756137012088499470342),(1570,1071986469458370723),(1573,103366442524757),(1574,846777897162809417),(1575,9482765964655509110838),(1576,752701700098635905929279029288),(1579,5704687645),(1580,1416251146015517104093553518267679072111869956),(1581,116558635663509),(1582,9298194910891220017222),(1583,554662426678488026637833257096),(1585,12281626641),(1586,7969822186296669437973),(1587,10256777031044749778965),(1589,8892389111500925165755),(1590,53332622712861),(1591,8634085150468869013526),(1592,30789882683409),(1593,7584202769),(1594,14315105791298295660616),(1595,123709353328730),(1596,53332622827591),(1597,13422329873),(1601,30790016950294),(1603,14462675234789779685392),(1604,869297544567750809),(1605,1927017100693637863179502787624964),(1606,15033426016),(1607,963140927015837300539846164486),(1609,76169411041232688092774554),(1611,130299712094288),(1615,15704506459),(1620,7248191533),(1622,3136185203653248942086),(1623,1724175665335251888982071854546948),(1626,72845197051658138817970329),(1627,572019281995685929),(1630,1139543212849717450),(1636,65289410679062857111486612),(1637,9298167941526634266821),(1638,53331682893849),(1639,490939092386095124),(1640,571992890562502694),(1642,1071986469458370735),(1644,76171182081805395611517137),(1645,1260139118661004635894923645913445309326950406),(1647,5704523805),(1648,382841706615603229),(1649,5704917069),(1651,292768064398032925),(1652,572019280922140734),(1654,1139516821349032106),(1655,7583735853),(1657,51682885427231),(1660,436899197472923673),(1662,9187451432341821792308),(1663,12080619572),(1664,102266662019124),(1665,16912908340),(1666,70126220762172394527023240),(1668,123159329726664),(1669,128654941085748),(1671,72846082666532455566549145),(1675,12080341044),(1676,15704948788),(1678,932356736383549611),(1679,119860459299015),(1680,572019281995948105),(1684,16913399920),(1686,14631256122),(1687,16913219711),(1689,2064602),(1691,572017632124346423),(1694,1080969475899916351),(1697,103915929772194),(1698,14698586284),(1699,1071985918628880557),(1700,3758530605),(1701,8892344075503443386521),(1702,65893836438640557743071303),(1706,139101912670395),(1707,112163139592379),(1710,1139547610694721729),(1711,8633941001195530043449),(1712,112163139592373),(1713,918840439003775129),(1715,9445602263834016809135),(1716,56826302738952798155849876),(1724,113261375897726),(1725,9445818463005819003055),(1726,35738154893329),(1727,279807697917631572432048816176),(1728,1000289404063883448084546781216),(1729,7121285486198660472982),(1733,6936804533563641110676),(1734,1139516820879220884),(1735,8560212598639050645640),(1738,58830784684070),(1739,58830784684073),(1747,15705210964),(1748,16913350783),(1751,71333744647247422305935524),(1753,1917053),(1754,14499649795426401517572),(1757,76171182126845789596090492),(1759,1080987070233444447),(1761,8486511197879192567903),(1763,1135030265761988703),(1768,77379554359467530467483801),(1770,1053934678895403045),(1771,869298094457921700),(1773,508965588677615657),(1775,15101288620),(1777,129758144225455),(1780,2064618),(1782,131957099847792),(1783,131957099839556),(1785,1917114),(1786,15704998015),(1787,846776247090618516),(1788,819754096684638265),(1789,12027664492361060778055),(1790,128655746392128),(1791,7896044233144138448954),(1794,16644522104),(1796,1062978718233256111),(1797,2064570),(1798,71335294173751263377039523),(1799,16913465464),(1800,810717206186229780),(1803,918837140468826260),(1804,83571340124213),(1805,8670956115124821655739),(1810,1008908583193346174),(1811,544992183921860649),(1815,1085497268340482223),(1816,16913186902),(1818,138550679953462),(1820,1062978718233108643),(1824,1135033558256959526),(1826,126456320483430),(1827,131953878622320),(1830,129758144315567),(1831,128655075303478),(1833,819738703521628247),(1841,8670956115125022998715),(1842,846777347407683748),(1843,864790092958343225),(1844,8265105217605241397306),(1850,123157785600096),(1855,8855500134100697202890),(1856,959372836052836505),(1857,1053959969072488543),(1858,1058450378587398298),(1859,8486367065098930667583),(1861,986392784549527711),(1862,8633941017688607113279),(1863,8634112146777865838632),(1866,8670956115125022974135),(1867,954862088324022309),(1869,9298240003516235317375),(1871,1013432526403297454),(1873,7527140881267734954138),(1876,9297843628469205581889),(1883,72544257098552912358441155),(1884,927846539149631651),(1885,1067459227311104173),(1886,76171182108810498217599070),(1887,6863008542919232012345),(1888,810731503931039785),(1889,7822239241349198676025),(1890,7379517383580169338937),(1891,873798943896707223),(1892,8302021239698682855574),(1893,116560715833428),(1895,8389304397),(1899,66524010586129),(1903,3984879555028526956550),(1904,1058458075168858268),(1906,118211727753270),(1907,8265105225301822791752),(1909,128656283263048),(1915,1058449279075852442)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2176902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176407380bd0e05 0x17ba0c1c3370aa2 0xb5428487831006 0x271438b89e914fa) (w 0x23b443488a90306 0x1a1434389fb13be 0x27a20c1c961136a 0x62438b8317041a)) (q (w 0x24ac0c18437030e 0xcdc06f89d30df2 0x1a1434389fb13be 0xd8414340df92c2) (w 0x37e1e280df121a 0xcd40c08cdf17a5 0x21a448680391256 0x60e4da840d11da))) (q (q (w 0xcdc32688bf1905 0x37c30581830676 0x277c43488a912c2 0x26d4342868713f6) (w 0x37c5258d8c81bf 0xb40b3803d136a 0x4da01ec0fb13ee 0x189407f8df917ae)) (q (w 0x2d8c2a7890d138a 0x23b443489d31456 0x37e4da80dd128e 0xc7c138837f037d) (w 0x23b443489611bf2 0x1e1c75b40ff928e 0x3b1c2d0418389aa 0x315c65741a58306)))) (q (q (q (w 0x22a460481a503a2 0x111c4da88ed10d2 0x1a1433c862501fe 0x251c4d1867b13e2) (w 0x27dc34380df01ba 0x37e4da854f081a 0xb7c14e826d0561 0x7bc49587df0e9a)) (q (w 0x27142ba8b2703c2 0x37e42d789d316c6 0x27c433c89fb13be 0x3ec5ef803d128e) (w 0x10344fb802d0cf6 0x1c6c4e240ff82ce 0x16bc4e98b63034b 0x37406f80ff01ba))) (q (q (w 0x27ec3a2816713be 0x268c01e80fb005a 0xcec07086aa81bf 0x83c13081d681c3) (w 0x2b5c24186250756 0x1f6c413805f0a9e 0x87c3ca8ccf17a6 0x22a44e2843718ae)) (q (w 0x10344ef88ed10d2 0x4344da86850d0e 0x3fe4a389611bf2 0xdac0228c65199d) (w 0x7b64a381eb03cb 0x6fc0f781e51255 0x37e407f857d03da 0x1a1420688ed10d2))))) (q (q (q (q (w 0x27a207fc9b5128e 0x2f142ee8ba50d56 0x30242a7860b08a2 0x209c62b88ed10d2) (w 0x1e7a0f2c9df138a 0x17640eb805f04c2 0x120c31285d10bba 0xc84101854f0f92)) (q (w 0x1d1420688a907f6 0x87c1aa810d0cf6 0x1a144da8c5700b6 0x21a44fb868711da) (w 0x1f2410281e483af 0x271462b88ed10d2 0x1c6c4e281d713be 0x10344ef849b01be))) (q (q (w 0x27c434286870cf2 0x3ec4fb802d0cf6 0x59c0868947136a 0x7965b2854e83af) (w 0x227a0ebc9b503ae 0x251c0eb890d0686 0x75e4da802d13f6 0xf46c68b6515ed)) (q (w 0x26d407d816703ae 0x26d401e81e483af 0x126c06f80fe807b 0x333c05f890d0956) (w 0x59c01e89471bf2 0x27ec4fb80fb0e8a 0xf60eb89b5005a 0x182206fc6790059)))) (q (q (q (w 0x291207fc52b0ba6 0x2bdc18241d782aa 0x1aec52941e5800e 0x81606d838c83db) (w 0x2f0c4f886a50731 0x268c38989c50e62 0x27a46a2804b13fa 0x7d459882688463)) (q (w 0x35c2ae845f01b6 0x163418983d51926 0x39c197839712f2 0x1c4c4e286a7121a) (w 0x277c4fe865512c2 0x2ec2c1800b131e 0x1c546a285a50096 0x93c38885b10462))) (q (q (w 0x25e42c6814281af 0x263c34180bb072e 0x24344ef89fd12c2 0x1ca43f0414393ee) (w 0x1bb437985dd0d66 0x1fc412b41f58c12 0xcfc38a81430e26 0x16946a285ad0176)) (q (w 0x35c12785af13fa 0x3dc04684b08287 0x7d2118c659008a 0x157c11889a30a62) (w 0x27dc05d822f1152 0x30744c789e913be 0x23b40c6898f05be 0x16946a2827b0e2a)))))) (q (q (q (q (q (w 0x161c2d789fd0d06 0x50c3888303128e 0x35c4fb80bb049e 0x3ec2d7803c81af) (w 0x1f140e880da807b 0x1fe41c88165071a 0x15443a484470486 0x36cc2a7826d1d9e)) (q (w 0x22a44768a7b1146 0x1a0c4da827b10d2 0x377c2d485a513fa 0xf44f4822f13ee) (w 0x1746bd403d81ae 0x1dbc0e282e30866 0x1d9c41a414385ba 0x74634186f2831b))) (q (q (w 0x1daa0fac72f11d9 0x14da11bc2e50ede 0x35c699424f8196 0x268c06b888284af) (w 0x27a405d82570196 0x1694065c7110e26 0x268a06bc0cb0212 0x171469941098586)) (q (w 0x258406580bb0212 0x41c38989c50e2a 0x42638889e901ae 0x2dd44fe821d0561) (w 0x42432a89f7067e 0x32c05d8711020e 0x32e06b89b51346 0x2ea084c5a51a65)))) (q (q (q (w 0x2ee06580d7049e 0x134c6ab81d70019 0x32e14081c9099a 0x3ea06bc7450211) (w 0x2ec06580d7100a 0x1d146998db31146 0xea40f484828197 0x153c3a484590506)) (q (w 0x19e43c5815f0c52 0x35e43488a911da 0x32b43148747063d 0x2d0425082408213) (w 0x23b4084894715a6 0x308c07d80d71152 0x54416d8067081a 0x1a474a89610766))) (q (q (w 0x15446d988a31a66 0x1d144da80bb13f6 0x2ee43e040678196 0x355c036828103ae) (w 0x22240574109899a 0x29440ce81c988d6 0x143c31983f902aa 0x27a42e68a390d52)) (q (w 0x34cc0848a2702ae 0x154405880bb01f6 0x35c033854f088e 0x228c20680bb01f6) (w 0x26d43a28c231b66 0x2dac6ef40678196 0xfe452840cb89aa 0xec43e040d78bea))))) (q (q (q (q (w 0x8762d58d3282af 0x36c1c6828f1791 0x93e529892a8483 0x35e436b803d13d2) (w 0x3a5435483f712c2 0x377c0358d471d76 0x8743c580d70482 0x34cc6d988a300ce)) (q (w 0x93a120c05d0e8a 0x295c4f4803d0d52 0x25846bc84d306de 0x17459483f507ee) (w 0x34cc06b82410f16 0x228c6d98067043a 0x55c6ef403d8e8a 0x87401e8109144e))) (q (q (w 0x228c6d98d3300ce 0xfe4745403d8e8a 0x35e1b082e280cf 0x377a084c6eb0c15) (w 0x6c45641579806 0x6e04a80b101a6 0x19c4276828d00d9 0xc1402e8b3f0cde)) (q (w 0x78422b88c90036 0x2644618c0f0946 0x87619a822f0126 0xe441e284291181) (w 0x15544644241812a 0x90418280b10036 0x1a0c31281e111d2 0x31cc37988c3181e)))) (q (q (q (w 0x874462864b11c2 0x239445c88cd066a 0x1c4438c863b0e2e 0x6e11780970132) (w 0x239210ec72f0175 0x1604507424f9dae 0xabc27482e704af 0x19bc38387051142)) (q (w 0x986366868f0ce2 0x10641f187191171 0x23041a38097012a 0x2394130876511da) (w 0x98600d822f0096 0x1ddc1bc8157018d 0xbfc2218d1f060a 0x19bc32384ed0e32))) (q (q (w 0x1aa43a881e10406 0x230c607823d0cf2 0x35f41c886f318e6 0x24c04c840d068e) (w 0x238400d822f012e 0x2c0a00dc71f04c2 0x55e00d88c10ece 0x22d434b83c51071)) (q (w 0xcd41a088ad1172 0x9043a8427d8696 0x1bcc63988c30cf2 0x6c460815704fa) (w 0x238411780970132 0x1c44472401b84c2 0x303a00dc01b02af 0x13e45d242418682))))))) (q (q (q (q (q (q (w 0x36c0aa8233001a 0xe1c1398b291c36 0x25c04c81d084c3 0x9f60fa88e883a3) (w 0x1bc508401b8036 0x1cc0288071009a 0x35f44604281809e 0xa1e1c883c50507)) (q (w 0x6c14088e9060a 0x2aac39888e88503 0xe446be428f86c2 0x2302157c347060a) (w 0x6c49282af051e 0x144038804d00de 0xa02147c04f00e6 0xa0614788ad0696))) (q (q (w 0xd1c17f83c51181 0xf8c476428f8646 0xd4446088b9077e 0x22b414382ff06c2) (w 0x2c40498095023a 0x23a2140c28f0502 0x13400d82811422 0x144037807100e6)) (q (w 0xcfc4724281809e 0xcfa140c01b0502 0x22d4127828f8036 0x1cdc476424f8502) (w 0x6c33e89248503 0x1cc026824f03c2 0x13c028806f00e2 0xabe2a888c88037)))) (q (q (q (w 0x22b46c680b101a6 0xd1c1a588b91182 0x93c0f08c0f066a 0x6c474828f11ca) (w 0x6c12088b48037 0xa3c472824f03c2 0x90639c88ec8037 0x2342127c3a11af9)) (q (w 0x1cec45e428f8e72 0xaee3578c728563 0x7d4474804b11c2 0x134028801b17e6) (w 0x1bc038804f00e6 0xf146eb42bd91da 0x2c408e88ac8587 0x25417f830506a2))) (q (q (w 0x83445c8c0f03c2 0x2fcc04b8093047a 0x1cc02680510036 0xa1c0378071009e) (w 0x23b44408c71116a 0xcd438d88b8847b 0xa1e15e88e5047a 0x14400d82bb17e5)) (q (w 0x1c40278073009a 0x23b200dc8ed00de 0xebc54942dd8562 0x6c470876f05ba) (w 0x22e41a088b50646 0xd2c45681c5066a 0x239411e83471182 0x176c307401b857a))))) (q (q (q (q (w 0x25404c801b11aa 0x6e14388cd11da 0x8f647781fb0b75 0x117425b846b0acd) (w 0x1b406e8ec70a7e 0x162c02281c3027a 0x31ea0e1c1fb03ee 0x7de46488c508ae)) (q (w 0x23340fb81c30a31 0x70e00d88b10e36 0x8f40e180b1055d 0xb720e1c01b1162) (w 0x6c458854907ea 0x70c45a833d1182 0x1c6446c41f78646 0x31cc476823d8d5e))) (q (q (w 0x7de0fb828791c2 0xb0c157c1fb0f31 0x6c45888ed1102 0xd2445a88c1057b) (w 0x7de0fb88ad0686 0x23a433d806511b9 0x25c04c81d10de6 0xf1413e41d191c2)) (q (w 0x23040e882e501ae 0xcdc19888b5115a 0x22c40fb88b90656 0x318a06bcb030036) (w 0x7465ee88ed0bb6 0xa0a0fbc23d18e5 0xc0406b8391057a 0x24c04a811d0162)))) (q (q (q (w 0x6c458834f01ae 0x74446a423d915a 0xa0a11ec23d0507 0x22c41a7823d0386) (w 0x164446441c38036 0x8dc456811d017e 0x6c4588093012a 0x6c0fb88e08037)) (q (w 0x22040e188b501ae 0x6c1fa82b08037 0x6e47681d111aa 0x93c47488ab0505) (w 0x35c6be8393117a 0x6c46081c3116a 0xc6c097401b850e 0xf8c46088810ece))) (q (q (w 0x23b4581801b1172 0x2560a6806c8127 0x1d4208ec0d7077d 0xa3a0a6c3b50636) (w 0x236414088dd04c2 0x1d9447088ed0576 0x23a41da8389029a 0xefc46041c383ea)) (q (w 0x24e04980d70386 0x32d206bc56b11a1 0x35c47441c386d6 0x143c1cc81f50e72) (w 0xaec470873711ba 0x134027871717e6 0x1cc038806f00a2 0x19e45d288dc809b)))))) (q (q (q (q (q (w 0x25c04c86f30e6e 0x23842bd827c809f 0x1c7439c88d1009e 0x3400d871f009a) (w 0x230447683f707f2 0xac404983d5023a 0xb940e1401b91da 0x13e5c5875a809b)) (q (w 0x55a028c3b5141d 0x904468406f8036 0x6c472806f020e 0x220412088d10b5e) (w 0x1864248401b91da 0x273402589ce80df 0x1ce32b8a8080e3 0x1b8c2bd874100e1))) (q (q (w 0x1d4402583b512ea 0xdc2049c68f0eca 0x25e044808b026a 0x54c0a584cb00d9) (w 0x24ea04cc27504da 0x53c05740d78bd2 0x13bc13a83d0820f 0xcc38b8896823b)) (q (w 0x24a2017c02f111e 0x3a0455589130e6a 0xce01c836101a6 0xe401985511231) (w 0x2aac17440338162 0xce01c83610066 0xd843b383c71079 0x17da0a5c1c50072)))) (q (q (q (w 0x50e2a28d0f0286 0xe41d787351d7d 0xcc19a83c512be 0x257c0588aaa829f) (w 0x253c1b087330aa2 0x54e60b8033066a 0x28a42b581f9018d 0xeb45ae89590a96)) (q (w 0x2aac17f80cf03c2 0x25844ad8e3506c2 0x15ec19a8aca82af 0x53c0a9895302ae) (w 0xce01983350072 0x305c0588551129d 0x2b2c1e283611556 0xeb4056838c829f))) (q (q (w 0xd8445783070276 0x16942d38d610b52 0x382c0e2858b0072 0x2b60a58d330b52) (w 0x161406987bf1ac5 0x54e3a0897881a7 0x229c0abc551158d 0xd846998aab0162)) (q (w 0x70a069c0d30387 0x34e06983c1182e 0x10120e1cb57083d 0x27f20e8c7650786) (w 0x229c55541f5807a 0x1cdc0fac36103ea 0x7dc5a689ac83ef 0x28a410241f786c2))))) (q (q (q (q (w 0x816644826d03f2 0x182c0b087c912e5 0x25a44b385db0aa2 0x81439d8c8d1076) (w 0x20c43a5856b04f6 0x10341e2857b03ee 0x2b406981f5021a 0x6d60b081b483ef)) (q (w 0x182c2b189eb147a 0x24a44e1886504c6 0x32342a785511b8e 0x103400d802f0e5e) (w 0x7d40fb88eb0936 0x53c0198039021a 0xf0460b40ad815a 0x2b606980ad1a8a))) (q (q (w 0x122425a87170cb9 0x39fc0dc40d38afa 0x13dc27680d30e2e 0x2aac06785c709e6) (w 0x2b434583610e3e 0xf1451140d38072 0x74406983610cf2 0x34e1e280ad0d16)) (q (w 0x166c16b8e090855 0xc43f1854b0ad6 0x15ec1e2874506c2 0xf54242818a8063) (w 0xa440fc842b018e 0xd842be82ff0ad6 0x1c7c0678031078a 0x2aac056814f0066)))) (q (q (q (w 0x15b411a403186c2 0xe1c21240338afa 0x11ac34c8427075a 0x94019857105fe) (w 0x2aac095811f0e2e 0xf14069857b0062 0x15f401c83610e3e 0xebc6b34031815a)) (q (w 0x1dc41b08e0b0067 0x2b43f180310e3e 0x53e0188e0a81a7 0x15c401281250979) (w 0x32092c57d0e2e 0x494244814f0066 0x1c7c3b880d319b2 0x2b4018868b06c2))) (q (q (w 0x9bc06d40338376 0x341fb88cf070e 0x34e1d784850912 0x35a406d812b1b1d) (w 0x994139826f0d12 0xd841fb88cf070e 0x492095c3af0072 0x4ac3f1800d0a76)) (q (w 0x240c70581bb01a6 0xc401980ad0e3e 0x34c27b84b48067 0x150470583af03ae) (w 0x2b42be871f1206 0x14cc1d78e0a824b 0xd8403581250ee2 0xcc018871f0072)))))))) (q (q (q (q (q (q (q (w 0x382c0eb80d28067 0x155c6b140d3815a 0x2b401880330d16 0xcc0188d328067) (w 0x6ec07e813a8063 0x4962be81428067 0x4ae018814b1a65 0xbfc090843f085d)) (q (w 0x35840698ec90602 0x1c7c09580250b4e 0x4940a581c50072 0x1c5c1b080ad0062) (w 0x169406c4031815a 0x1b442c180428073 0x284005836d05ca 0xf5c048850e8017))) (q (q (w 0x10e33a86770f16 0x1c4424685af01b1 0x8744af80bb0e26 0x1cbc42d40918e2a) (w 0x3af473183d50eb6 0x1c542d6873b0136 0x176c389871101b2 0x2e1c15c40a18176)) (q (w 0x1c4c0508e30815b 0x36ea050c40b1492 0x1c4471880a10846 0x1c22050c40b0e26) (w 0x3424144870b0e42 0x351434988850ce2 0x284389871101b2 0x351406c40d3867e)))) (q (q (q (w 0x2ea090c7130e22 0x19c16641259026 0x1c4c38a866d024a 0x143c354840b0176) (w 0x19e050833f01a6 0x1954387872304a9 0x11944448082824b 0x1240f58893060a)) (q (w 0x9c1468289024a 0x19d471c809b155a 0x1a4c2a3806716d6 0x1b3c24b812100d6) (w 0x1c54050833f01a6 0x126389871101b2 0x19e4c1877912fd 0xa640fc818301b5))) (q (q (w 0xeb46a2855b071a 0x18fc1d7878f0632 0x1c4406c858306c6 0x12419f8e0b0e26) (w 0x3642d68087019a 0x2e82041c7130e22 0x26c6ab8e1b07aa 0xb7c11882b90e76)) (q (w 0x2c67e8e311a8a 0xcfc04880bb0e2a 0x36402485830b5a 0x20c06687130e22) (w 0x279c5f189288017 0x24405d8d030e5e 0x26c6ab8e1b07aa 0x20c066800b03d6))))) (q (q (q (q (w 0x1c4c38880d90b5a 0x1cbc278400b867e 0x9a405780c90107 0x167c1158195092a) (w 0x38bc514850f0916 0x1c543c583990086 0x9b4267800b0176 0xcfc2d781eb0136)) (q (w 0x1c4c38880d91a8a 0x2ec38a85af1d36 0x10e389871101b2 0x196405d86a70105) (w 0x1c4c06c80490086 0x2b2050c7110e2a 0x29243ba8e311656 0x12404880bb0142))) (q (q (w 0x102c021800b0e26 0x1c5419680828017 0x36400585af0176 0x203a005c7130e22) (w 0x1c4401c40438a1e 0x293a005c00b0e26 0x6c1f840398036 0x6c3c64049805e)) (q (w 0x28600d8a2e8107 0x16a056c01b0f21 0x6c3ca405b8036 0xbc00d807a819b) (w 0xbc00d879280f7 0xbc00d878281a7 0x6c017805e81b3 0xbc00d879c80bf)))) (q (q (q (w 0xbc00d8a0c8243 0x4ae017877a824b 0x310a002c02f0009 0x1ec20a1c02f0036) (w 0x2ef20a5c02f0036 0x6c605414f805e 0x6c6454183805e 0x74600d8c868317)) (q (w 0x75e00d802f191d 0xfa0fac02f05f9 0x2a5201fc01b005e 0x49a0fbc01b005e) (w 0xaa093c02f0036 0x922015c02f0036 0xbc66d42058036 0x6c35f421d8036))) (q (q (w 0x6c51e422b805e 0xbc2f64231805e 0xbc0ee42358036 0x6c3e341dd8036) (w 0xbc3fc4237805e 0x6c420423d8036 0x6c3d14241805e 0x6c62c4249805e)) (q (w 0x6c405424f805e 0x98e00d877e84c3 0x36d2132c01b0d55 0xbc50d426f8036) (w 0xbc00d879a84fb 0x6c01784708503 0x6c0178ad68507 0xbc00d8a00850f)))))) (q (q (q (q (q (w 0xa3600d87c48513 0xa3e00d802f0541 0x32ba0dfc01b037d 0x1b2a150c02f0036) (w 0x4da158c01b005e 0x6c10d41378036 0xbc326421b805e 0xbc00d8ede8573)) (q (w 0x87e00d821e8577 0x2a720e0c01b0381 0x120a15ec02f0036 0x1ef2166c01b005e) (w 0x202017c02f0036 0x6c5e940818036 0x6e00d80e085af 0x402070c00b1a65))) (q (q (w 0x353469b41018016 0xb7601a86af0c66 0x25ec10684750c71 0x1abc16e897f122a) (w 0x20a16ec0770b2a 0x40416e42e780be 0x24405d87130e22 0x1c442ca41018016)) (q (w 0x2ea16ec00b0176 0xb7409480771a42 0x2ec00588df0202 0x1c4c00580bb006a) (w 0x2c01a80ba80ef 0x1cec12540358e26 0x2c05d87391272 0x24405d83e31742)))) (q (q (q (w 0x6405d800b098e 0x1dc00580bb006a 0xd609580828033 0x8ea03bc7390175) (w 0x70a080c0bb0016 0x2ec00581010ebe 0x2cac5d088fe8253 0x4a449c8cb7123a)) (q (w 0x11bc080875f00e2 0x1c5438f8077136e 0x2c04880bb0e26 0xcfa00cc2dd0032) (w 0x6600c80e100ca 0xf541f4814d0135 0x1c63b080910176 0x1de3578d371301))) (q (q (w 0x1dc038816902d5 0x272400c8bc50122 0x4c49c87130e22 0x2ec39c89cd178e) (w 0x1da009c04b0016 0x27244e680131aba 0x2ec388833f0e72 0x2c00c8bc50122)) (q (w 0x2c699804b0e26 0x249c57d895c8027 0x31c18040199796 0x12e14b81f906a2) (w 0x1f52038c08513d9 0x1de04584d9033e 0x13c4429872f02cd 0x5d44c740858e3a))))) (q (q (q (q (w 0x130c12884a50e5e 0x1c5c0ff822d17a2 0x2bc2ac80c9010a 0x16940cd83d50112) (w 0x16bc1db8293052e 0x17433884010016 0x9b415383f9012e 0x2e03b81551a8a)) (q (w 0x3902042c63513d1 0x80c32080850e5e 0x19c4354800b03be 0x9b404b829700ba) (w 0x351415383f900ee 0x2562005c1550b5e 0x1de4f6893f0656 0x9b45b5829b0331))) (q (q (w 0x2c50a84d51a8a 0x2162005c5af1bd2 0x24643488550d72 0x812038c33f00e1) (w 0x40620c80e184fe 0x46a094c05f18e9 0xd946c5411b83ae 0x5a60cc85fe8257)) (q (w 0x36ba0b5c19f0a39 0x1f3410b41758b02 0x4c4e741998242 0x110c2478e7e83af) (w 0x7fe38b89c883bf 0x4920ebc71f03ad 0x1c6c4a9422d8d6a 0x9461ac8b9e8497)))) (q (q (q (w 0x96612c829104b5 0xc72149c3ad06e1 0xd0458e429786d6 0x16bc135833285bb) (w 0xa5a174c5c10fbe 0x6340f540d181a2 0x324242844c852f 0x4f422f80e485df)) (q (w 0xba415b82ef16de 0x114068854b0b82 0x16bc0c6829706d6 0xa5e07280ae81a3) (w 0x1c5c32d802704a9 0x110438d8675155a 0x2dbc019815d052e 0x2a12019c2df06d6))) (q (q (w 0x1c5c0ef415d891e 0x3f430f819f0ae2 0x347c08f857081fb 0x17fc6f18e4d1056) (w 0x3240ae80fd001a 0x1d3416f80330ab6 0x170c3ef85c105d2 0x16bc0c688351aba)) (q (w 0x16bc696403386d6 0x12da068c57701a2 0x2dbc15b816908fa 0x15dc22f848502ba) (w 0x109c210813a81fb 0x3f406480e5070e 0x17042d782e904da 0x63406883b50fbe))))))) (q (q (q (q (q (q (w 0x34641a85770e96 0x71c26887170261 0x3f61368b6b14ce 0x25944b686211675) (w 0xcc7128e4703d6 0x17042d7874d01fa 0x15dc3a580d10fbe 0x26da019c835031a)) (q (w 0x34669087390b5e 0x3f615481850579 0x2a1c082875b0072 0x210c2b2873b14c6) (w 0x1abc0688ee71326 0x1592068c18d081a 0x370c59d411f82fe 0x63406889d51332))) (q (q (w 0x2762068c5910066 0x6a2098c9bf0d22 0x268c4f489c500fe 0xcc09880d113be) (w 0x99203fc18d0b22 0x2cc01680610d0a 0x27dc434817503c2 0x18613d89fb13d2)) (q (w 0x115414780a1046d 0x1844958bfb005a 0x9ec13685d7035e 0x170459d80ff0c22) (w 0x277c29888690fbe 0x268c2c889f7031a 0xef406f8d5d13d2 0x251c48685af13a6)))) (q (q (q (w 0x1fc0c68d5d0b22 0x23fc2988ccc80c3 0x2ce2d789c7132a 0x2cc35786ff051d) (w 0x26544e488ff109e 0x1842d7812d0e72 0x32342c8818d00fe 0x2aaa030c061031a)) (q (w 0x2e4c0558421049a 0x20d42d787df04da 0x2ce2d783bc80ff 0x18603080d180fe) (w 0x37e4c4833112b5 0xd605c80c10069 0x1fea096c1d90451 0x1fea098c04100b6))) (q (q (w 0x134c006413b81b2 0x5a60b881ce82bb 0xc4a072c01501c9 0x57433940a5814a) (w 0x5c659c89ee82bb 0x1f5a0bfc36b1755 0x175c0d982d100f6 0x1bcc3048611054a)) (q (w 0x149c5fc86850a5e 0x2844b8418d80b2 0x6be3a28d328353 0x73e1f08181082d) (w 0x1a3c33883830ea1 0x8de03d83f283bf 0xc4c0c4c1890ac9 0x1fb437640ef81de))))) (q (q (q (q (w 0x66212acb95171e 0x1abc31a8ab903a6 0x1c6c38c89b71392 0x238c18841998612) (w 0xa3e1f0812483a7 0x22419087190259 0xfec2158173031e 0x6bc4e8412d869a)) (q (w 0x63e1fb819082e7 0x342648d1d0129 0x256139826d0132 0xb040cf85210019) (w 0x16fc2a585428133 0x129a0c8c72f13a2 0x8ec3b38191025e 0x294c48e412f93a6))) (q (q (w 0x8ee38c89c88323 0x24e41dd82af05fd 0xd1c19e89d1123a 0x75c4e78323035e) (w 0x31da14bc12f1302 0x26da15ec9a7035e 0x18cc189875d0ac2 0xcc423786af1a6e)) (q (w 0x75c4e7898112a6 0x43c0b081a885a3 0x105c17b81cf09ba 0x43e25983911aaa) (w 0x25ac0d788ab13a1 0x9820d4c9cd17ae 0x7dc1438629073a 0x22dc5e7854f0aa2)))) (q (q (q (w 0x18a40f7819885d3 0x189417c41998352 0x1542177c54f0182 0xa5c15a4287850e) (w 0x2cd214bc12f13a6 0xf543cc85510162 0x4bc4e982b5057a 0xf940cc846e856b)) (q (w 0x4bc4e9898107ce 0x284a0ccc2b51272 0x1ebc0928a2b1812 0x33bc34282ef0142) (w 0x26dc14b884f0332 0xf941f182bd0352 0x4bc4c089d307ce 0x6220ccc2b51272))) (q (q (w 0x6640b94185830a 0x90467489d28313 0x2843dd81b70832 0x11246708605109e) (w 0xcf40c48a7f1742 0x4bc4c081a9136e 0x66615e81d7139e 0x3b4670868503b9)) (q (w 0xcf40cc81890966 0x4bc4c081a9136e 0x66615e81d7139e 0x9020dbcbcf0579) (w 0x37420c85650bd6 0x944022813d0346 0x162c48e8ce906b2 0x2d744ca80810f42)))))) (q (q (q (q (q (w 0x115c058881505ea 0x153c2a88a2b03ee 0x15344278cef0106 0x26dc6708bd7035e) (w 0xcf415e81890352 0x4bc4c081d7139e 0x2060db819912a6 0x4aa0ccc4470aa5)) (q (w 0x1e642a883cb0162 0xd2448e88ff0257 0x27440408939068e 0xaf40978981035e) (w 0x25aa128c1d7139e 0x385c4a9889515ea 0x260409581fb1cca 0x1e641e585bd025e))) (q (q (w 0x6bc4e880811272 0xaf44db85510162 0x454015823e8257 0xb3c20c8b97016a) (w 0x1eec3d4812b123a 0x9ec22880a1015a 0x33843cc854f0aa2 0x27440c48605109e)) (q (w 0x26040d48081035e 0x94415e89b7025e 0x45638b8081836e 0x38e0d380e3022d) (w 0x272c08bc26d0f31 0x492095c1a90cf6 0x18a427581d303e6 0x29dc1ea81710256)))) (q (q (q (w 0xb5447f8c5b01c6 0x2c44a98a0306ca 0x18c40558e6505fe 0xaf42a683bb055e) (w 0x273c09789810352 0x5cc11782ed03ae 0x4ae25681151392 0x28fa0b9c71b0101)) (q (w 0x4544e489d308de 0x24741a3817312a6 0x273c09789810256 0x1edc11a412b83ae) (w 0xb1c2bc8187132a 0x4544e482d10e56 0x181418483e30626 0xcf4040855f0dc6))) (q (q (w 0x26040d4812b1272 0x274c0eb89cf025e 0x283a040c0810496 0x1cdc4e94115878a) (w 0x4be1af8aaa8257 0x274c5e3807f02ad 0x4bc058812b1396 0x27344e486af0322)) (q (w 0x274c09589cb022a 0x6d4305412f92a6 0x15444f58b171676 0x2044e389b7178a) (w 0x4bc3178717134e 0x272c08a89cd12a6 0x12b2097c40d0256 0x4ac4e5812f00fe))))) (q (q (q (q (w 0x3745688320825f 0x1abc163856507aa 0x26dc5e2823b02af 0x272c08a89cd0102) (w 0x4bc1a689d30256 0x4ae699812f0e36 0x4be2f780d30ffd 0x254a0b9c2d50501)) (q (w 0x15c438d80dd04e2 0x75c4e785cf0eae 0x6265c987de830f 0x15d40c382c707aa) (w 0x274c2c8812b1272 0x27443178061095a 0xb1a0c8c1b9035e 0x2ae42b2803901fa))) (q (q (w 0x6444db8bc508f6 0x213c31a863308d6 0x1abc1be840d0102 0x12b42c889cd13a6) (w 0x49201cc1af13a2 0x12431a826f0552 0x24e4206884f030a 0x1f0c256837d0256)) (q (w 0x269c4db8081138e 0x2f1416340498072 0x2044e6804913a6 0x12402881b88093) (w 0x1260d789d1095a 0x1d941da8b9d0809 0x69e13781248323 0x17842ef8635042a)))) (q (q (q (w 0x1abc04089c7109e 0x213c0d341a993a6 0x14ac64b8e7e834f 0x2ca404a81a709fa) (w 0x1d6c56e89cb07da 0x273435781a90e6e 0xe241c3895313a6 0x4ac49c871b0322)) (q (w 0x269c25683b50c5e 0x12404089c70072 0xb1a024c1af13a2 0x2561ea83b5141e) (w 0x178462b8d490305 0x272c1098215012a 0x13f419587370622 0xfd40c789d312a6))) (q (q (w 0xe44d3804907aa 0x213c0d789d1095a 0x4ac49c8081138e 0x7fc01cc1d7139e) (w 0x2560408bc50093 0x1cec4b585910321 0x183a0c1c9d30102 0xbda0c8c14f05ae)) (q (w 0x32a20b0c16302c2 0x17c0b0814f043e 0x27ac0d6860b0a56 0x213c4e6832b07d6) (w 0x1244db8081138e 0x75c4e7809513a6 0x107a024c12b1272 0x60c1fc861703be))))))))) (q (q (q (q (q (q (q (q (w 0x1cec4b580490eca 0xe44e489d312a6 0x2560f781368093 0xe44e487190091) (w 0x77201cc9d31a5e 0x104c11f404998da 0x765208109003a 0x4ae0d58185082d)) (q (w 0x4ba0b0c2a10a9d 0x163c13b412f8a02 0xaac18b4163800e 0x60e3d6805f18ce) (w 0x294061816508a5 0x982052c1830f4a 0x3524636862b09ce 0x30e19e81e911c6))) (q (q (w 0x18242b184ff005d 0x60e0508ae6805f 0x152c0cb815b038d 0x6e459a861b04da) (w 0x1f7c2e085c3077a 0x2aa0adc1af13a2 0xef40dc824d04da 0x56c0d789d10fbe)) (q (w 0x2ac2a889a68157 0x38420b415b8162 0x18443ab84e3068a 0x23fc0d980bd1636) (w 0x213c1a78351123a 0x153c2a88bd705da 0x56c1dd83010646 0xef401c89d31302)))) (q (q (q (w 0x2ac4d381af13a2 0xa4a070c081138e 0x247471389c90012 0x1a3c1de81d7139e) (w 0x254c0d789d10372 0x65e01c89d308de 0x10642ef827f0305 0x29045e78611082e)) (q (w 0x23fc0d980bd1636 0x38423781971bee 0xc0437183230aa2 0x70c1dd86310eee) (w 0x260442789d3077a 0x269c0d789d10072 0x75c04089c70156 0x2fd403d40ab82b6))) (q (q (w 0x6c440483e707ca 0x386130868d08da 0x26dc2358577030d 0x6b4304849d11fe) (w 0x7c4070852d0efa 0x1b8c19e862b0c4e 0x2f5c4b583670eee 0x274c39b8a41134e)) (q (w 0x271c4c080ab1272 0x6bc4e8884f139e 0xe404081d70372 0x2474170829c82b7) (w 0x18a456a81e1030f 0x1a3c3ef826d0e9a 0x29044d383670eee 0x2f5c4b581af13a2))))) (q (q (q (q (w 0x75c04080ab1272 0x3820cbc1b90072 0x11543ef819704f6 0xd9c3bb86e302b6) (w 0xcf44278a41134e 0x2044e38bd712d6 0xe44c081d7139e 0x6bc4e880ab1272)) (q (w 0x3864e987370372 0x56e236875718d9 0x17c4e48ab9136d 0x11bc1f287190e36) (w 0x2044e381ab13a6 0x254a0cbc0391302 0xb4c12e8b7d06b2 0x1140cb8415058a))) (q (q (w 0x30940f081b311fe 0xcf404089c705ea 0x75c4e780391302 0x195c37180ab1272) (w 0x7fc5e24197923a 0xcf404083eb0e56 0x75c4e780391302 0x69e4e980ab1272)) (q (w 0x1c6c4e48bc510bd 0x26040d389530e32 0x69e4e980810072 0x2e5436181ff136d) (w 0x2044e385df0eb6 0x183402f41a993a6 0x1b8c0d381a90306 0x274c0ad884f0106)))) (q (q (q (w 0x273c0558939067a 0x271c01c898103ae 0x209c4db41a98102 0x11bc207805f0e36) (w 0x65c0d381a907ce 0x20c0668ad50fae 0x56c39b884f04c2 0x24e419e81af13a6)) (q (w 0x26040eb89cf0156 0x265404089c70072 0x97a0cbc6e301c2 0x7bc0c341a7867a) (w 0x6bc4e8868f03c2 0x24e45eb896b04da 0x23fa0c3c1b90156 0x15d42c28bc51636))) (q (q (w 0xe44c08081138e 0x269c3ef8187164e 0x65c26e8bcf1aaa 0x26545eb896b067a) (w 0x6bc4e881a701c2 0xe44c080ab1272 0x4d2070c1d7139e 0x19d433883710a36)) (q (w 0xd6c17a413596f6 0x24e40d789d1067a 0x2043bb89810156 0x61e0eb89cf0072) (w 0x269a0cbc1e90599 0x1ddc0c3819706ce 0x25ac42781a701c2 0x6bc4e881b917ae)))))) (q (q (q (q (q (w 0x75c4e780ab1272 0xe604080391302 0x25d2040c0bb13f5 0xe74173409b8136) (w 0x904192841b05d6 0x2ee13982288157 0x3bda070c17b07a5 0x61e2d68d451aae)) (q (w 0x6a627d84ed0ce5 0x27fa088c111085d 0x3c4ce41af83b6 0x6d63f18c6a801f) (w 0x2bc0dbcac9174d 0x206c0bc84d30b46 0x26cc69989fd1b52 0x6e406e8a5c8373))) (q (q (w 0x17cc4ee89c30b96 0x2340da84d30b46 0x27f46d48d331c16 0x2364fe8da90d9e) (w 0x6d62e781c90ac5 0xdd20dcca4b1365 0x29bc04685f3103a 0xe2439381b48387)) (q (w 0x2bc53781c3031e 0x1f8a0dac9c31c16 0x29bc0da838f04e6 0x2bc70581c3031e) (w 0x61e70581870372 0x168c2e787e30289 0xe3c731827309da 0x270a0a2ce0b01ba)))) (q (q (q (w 0x134c53a85a31632 0x3747058145031e 0x31720c3c187028b 0x2daa0dac46b0926) (w 0x13dc313806d0cf2 0x6d40e3c889088e 0x27d426a8e0b13fa 0x382c0a881550086)) (q (w 0x78c1c541b589aa 0x72c726867700ba 0x29bc2fe87e304e6 0x5c70581b5030e) (w 0xb041c541b589aa 0x3a7c065826d0536 0x18020e4c5691bbe 0x351c2e58ddf0386))) (q (q (w 0x29bc00b8e0b0392 0xe243938a20802f 0x29bc2e78017033e 0x6d44e184d51c16) (w 0x222422f8cca802f 0x2cec2b189a108d6 0x27d44e189dd1b8e 0x90c3c389e68387)) (q (w 0x26cc2a7844708e6 0x13540e18ddf0b4a 0x10c00b859d036a 0x135400b815102aa) (w 0x23400640179c16 0x5ec0b788cf05b6 0x335400640439c16 0x208c3c580db011a))))) (q (q (q (q (w 0x10e70580170086 0x73c319821b1341 0x216c01281e906ee 0x125427a82f513ce) (w 0xacc1988009128a 0xe4402e8a190c7a 0x233c0d4838f12be 0x3414f82730396)) (q (w 0x10c70589f910ca 0x61c4c680170146 0x3240dc40098026 0x10c5a980ae8087) (w 0x17cc4ee8b1b1216 0x29d42d189c30b9e 0x61c4c6800909a6 0x9d41654009802e))) (q (q (w 0x3aa2004ce0b0012 0x263453a8ec71b8e 0x41c0a2800d04f2 0x233c70d82db13ba) (w 0x1a40bd85ab02f2 0x2670580170012 0x2406d859f14ad 0x279a004c0171c16)) (q (w 0x80c31e836f150e 0x1b470d829904d2 0x143c27d805d13ea 0x27f413a8a570cea) (w 0x167c705815502a2 0x54428f81c68087 0x382c02180db0b3e 0x189c223824280d3)))) (q (q (q (w 0x13ec02e8e1a811b 0x1a400882c11c9a 0x10c06d859f02aa 0x203c54140439c16) (w 0x382c0a8859f0086 0xe3414d86748087 0x22bc057406984da 0xe3c13987e301f2)) (q (w 0x1a846ef8d450132 0x168c70580690a42 0x251c51982f480d3 0x4c44c872f1166) (w 0x2634668895e8193 0x4c101889913fa 0x32670582690192 0x2c4708872f0371))) (q (q (w 0x38424a80c9015e 0x2c200889902f6 0x20641c88a19001a 0xe346f183d5031e) (w 0x134c3368667071e 0x4c7058069099a 0x1a65bc89448017 0x32605780dd0965)) (q (w 0x32407cc17b0239 0x2c29e895f00d2 0x3ae2034c98d128a 0x32652b8e8509a6) (w 0x2c06480370011 0x10040ae40379c16 0x5dc21882450706 0x72c0648037015e))))))) (q (q (q (q (q (q (w 0x1a60058e0b00d2 0x355c2668a57030d 0x1c02083c00b1c16 0x168c0048551033a) (w 0x13342d6811d1366 0x382c0348a190772 0x21aa034c1070016 0x25144af80c9006e)) (q (w 0xd2419e83311216 0x27e4083898d00d2 0xde009800b1c16 0x382c034ca391431) (w 0xf473340c98016 0xdc39780810192 0x72c13888b28193 0x134c06e8195001a))) (q (q (w 0x2c433983d5015e 0x174708826d054e 0x324040839101c2 0x251c705800b007a) (w 0xf407c80370e5e 0x1a400580370e5e 0x2bb201bc00b1c16 0x3427e84d3070a)) (q (w 0xe8c05880af0336 0x153c22b84590aa2 0x3ec4da898f0dc6 0x35141c488cf0e5e) (w 0x9b416d8ddf1462 0x4c7058037071a 0x168c52680ae80d3 0x1a2064c19f0336)))) (q (q (q (w 0x324004872f007a 0xe241c682db04da 0x26705800b006e 0x9cc4da81b70021) (w 0x2640cf86770b96 0x1cbc26a8a6f1c16 0x2712005c009002e 0x1c9c3f18445165a)) (q (w 0x382c1c7838904e6 0x1cbc26a8a6f0b9e 0x260058009002e 0x2e004872f0085) (w 0x1b431984f9143d 0x4633c84d5011a 0x8ca00bcd4710fd 0x189c4f484470db2))) (q (q (w 0x3ec06586830022 0x5c354850f1a52 0x5540a8800b13fa 0x2e0098e0b0012) (w 0x40c10182270109 0x2ca414c803d03c6 0x10c02e8bc90e5e 0x143c354800b01b6)) (q (w 0x46705800902aa 0x19d200bc0131c1d 0x36c13a859f0022 0x4670580090016) (w 0x134c0c78eb90811 0x19dc0b68c4511b6 0x2c06d82750022 0x26705800902aa))))) (q (q (q (q (w 0x2042005c3310621 0xde364801181b2 0x266f480091a65 0x250a01ec0131211) (w 0x4c4d840438026 0x1a600989c080bb 0x27ca046c013133d 0x4c4ae40998026)) (q (w 0x32e00989ec8193 0x2182070c0130eed 0x4c4ed40f98026 0x40e009892681f7) (w 0x92083c0131c09 0x4c03140258026 0xb6009802c80c7 0x1ee208ec01302cd))) (q (q (w 0x4c00c41458026 0x57600988988033 0x26a009c01300ed 0x1cdc06540778e76) (w 0x3420086fa8137 0xe40b3c68f0942 0x195c4738d010e72 0x251c685815d179a)) (q (w 0x59c4c3416d8012 0xe439d89630e6e 0xcf40448e670e72 0x168c01c408982ba) (w 0x399c616863482cf 0x24c41a488f302da 0x574112882f0406 0x2a244994177979a)))) (q (q (q (w 0x80c112882f02ee 0x5720bbcbcd02ba 0x35c562893d0e32 0x1c6c0ae417b8abe) (w 0x61c0bd8936830f 0x24bc08c832082f7 0x55c39d80dd028a 0x20bc0b689410aca)) (q (w 0x24cc0228e670e32 0x24dc06b817702f6 0x24c41a488f3030e 0x4665e6815d0646) (w 0x374033856512fd 0x5b62b58038828b 0x399c3978739131a 0xc8c5e6804504b2))) (q (q (w 0x46419e834311f2 0x464044800882ef 0x18bc60386348113 0xcf4044817b931e) (w 0x88441482030232 0x2260bb8bcd02ba 0x11ac0cacac90971 0x16144be80670ac6)) (q (w 0x114191808b18be 0xd0c47c871b12fe 0x2f340ae853b067a 0xcf40bd80890232) (w 0x5140bb82030232 0x57408c833d0e36 0x26240ab898e8113 0x19c04480250cae)))))) (q (q (q (q (q (w 0x574191871b12fe 0x18bc08c833d179a 0xcf40c38066804b 0x2b144bd40898232) (w 0x22408c833d004a 0x940c3897e804b 0x2612012c119067a 0x46419e80250e32)) (q (w 0x2d5c004402582ba 0x40e0c981028113 0x20208ccd5f0195 0x37e404041459cce) (w 0x176761805c82af 0x32a0bbcec50119 0x2a6c034417b94aa 0x37e06f809880d3))) (q (q (w 0x198a07cca6501f1 0xd440b141878ece 0x86010828c82c7 0xea011c0230541) (w 0x1d9c1e3403b8ca2 0x25e12380968327 0x5d200fc01f0069 0xcbc071403580d6)) (q (w 0x3d632880f481c7 0x93a029c0530381 0x29a412441758d5e 0x67e2668038833b) (w 0xe20dac4d50071 0x134c01c41b78bf6 0x7062d480388373 0xe20e1c5fd0071)))) (q (q (q (w 0x16bc01c41c78b66 0x5560aa80388393 0xe20a8c1510071 0x16d401c41cb8b3e) (w 0x75e2cd803883a7 0x171a01cc0db0071 0x15402940db8b2e 0x1562ed817480a7)) (q (w 0x5d637784e50de1 0x76e44885490031 0x36520efc6bb14d5 0x1a1c43d41e3818a) (w 0x7ee05a802283e7 0x7fe0d881ab05cd 0x26c040421b882e 0x1d440e385808443))) (q (q (w 0x70c0db800c844b 0xc141a783ac836f 0x29b453b8c5b0602 0x233c0d741c38776) (w 0x71c03641af871a 0x8a662d81ae844f 0x6a01ec3290079 0x6b40ab401b8ba2)) (q (w 0x13042a741ad8a4a 0x8ce2b1812114be 0x27ac4ab86510329 0x1abc5ca86b70466) (w 0x1142b1846b035a 0x28b402e8b8302ee 0x2db20cac8910032 0x8d630582338346))))) (q (q (q (q (w 0x8ce44883230465 0x1fbc228847f0c65 0xaec02d862b0dca 0x14bc2a880c105e2) (w 0x8d411986110a02 0x20dc496832319de 0x15f400c80450936 0x132119c89100d2)) (q (w 0x76c6a5861502d6 0x5ae448801902ba 0x12a471a87670c45 0x18f416c815704b6) (w 0x2af4244856f001a 0x5740e28aaf0336 0x64022858b0646 0x156c00a8ab683b7))) (q (q (w 0x162c02284b702f2 0x38d43b38110802b 0x18f412d8253064e 0x14e400682d902ae) (w 0x640ae83230a7e 0x2abc0cd81db002a 0x1140ae81c50282 0x562c583230032)) (q (w 0x44621987671c69 0x44416f87991c69 0x5741918157038a 0x22440b580150032) (w 0x6ec30b40158192 0x2a9c21a807317d6 0x764371840d189e 0x114172865704ba)))) (q (q (q (w 0xe1c1424111809a 0x14ec01d8beb12be 0x195c12e81d90c9e 0x444026804505ca) (w 0x3dc369803a8223 0x13432b82e5057e 0x27c10481108077 0x9740ec8bb31a86)) (q (w 0x195c026804505ca 0x324448803b0646 0x74a026c15d0032 0x2d7a04fcacb0c8a) (w 0x12e406e844715ee 0xc8c02e81ad14ba 0x55c0348651008a 0x5400c871712aa))) (q (q (w 0x211207bc0c91122 0x3dc2c28abd0116 0x13400a80450646 0x224400c87170ca2) (w 0x11ac037408b8192 0x1be00a87170116 0xcc045c7370025 0x1340ab889102ba)) (q (w 0x30dc07240f78192 0x15f4445814101ee 0x64022815d0646 0x2b2c04f80c91122) (w 0x2ae407e875a813f 0x18642b2873b150e 0x255c357809f00d2 0x55c0ae840d00de)))))))) (q (q (q (q (q (q (w 0x3240268a2d002a 0x68c305895480d3 0x1a600a861900d2 0x28b42af823300b9) (w 0x1a438b8957009a 0x56064801512aa 0x2b2c00a80331c9d 0x2244034815d02ae)) (q (w 0x258200ac04d0192 0xed4026c9490e76 0x22034c00902ba 0x6417284350eca) (w 0x1be191806902ba 0x72404fca4100b9 0x175400a81770012 0x255403781a30c16))) (q (q (w 0x57400c82e505c6 0x324448832300d2 0x1d5c59d406f92c2 0x1864019809e81cb) (w 0x57439b80131676 0x28b44aa81571122 0x32400a817700de 0xb7c3cc40158012)) (q (w 0x24037c7671ba2 0x57400a80690032 0x19ba00ac0c91122 0xf240bf40698372) (w 0x152c68b81d28193 0xcac68c80150656 0x152a07bc009002a 0x1cdc39c80cb03a6)))) (q (q (q (w 0x5e0ab80f7002e 0x54448803d0085 0x164c3b280c8807b 0xcac67f404385ca) (w 0x1fcc68040c9802a 0xc8c00482e5128e 0x6400a832b02ba 0x654186875a8197)) (q (w 0x70449d80d714ba 0x251c06589370e72 0x5419580c9128a 0x1944072817681ef) (w 0x251c1858635127a 0x39600a832b0032 0x194407eca4102ed 0x31446fd41118032))) (q (q (w 0x48403d8a5f0fae 0x178431a8633042a 0x10340728a8f0eb6 0x644a3822f02ba) (w 0x541958111127a 0x70449d8111185a 0x5419589470e72 0x17407b855f145a)) (q (w 0xcac06489450196 0x1ce40e040e5802a 0x96c568893c8223 0xb7c07e80450e2e) (w 0xcac00c803d0646 0x74c036815d002a 0x39407b8739038e 0x3244a2894700ba))))) (q (q (q (q (w 0x3da02ec0150656 0x251c02e8c2d0e2e 0x17600a832b0196 0x72201dc03b00e5) (w 0x3244a280cb8e72 0x17400a832b128e 0x1760cf806c802b 0x19ba064c66f0732)) (q (w 0x1b5c034405d80ba 0x39635b822c80d3 0x22a07bc3b500ed 0x23404f815d00c2) (w 0x27e0ab8009002a 0x4e00980711415 0x2dac0c781cb1d45 0x1a403b807184da))) (q (q (w 0x74c0e3806d002e 0x4c0ae80150e72 0x26404f8009011a 0x1ba009c157002a) (w 0x55c00980fb01ee 0xf400c815d0012 0x1ab40374013802a 0x71c39c815680df)) (q (w 0x9e013849e811b 0xadc00680f50c3d 0x114328822300d2 0x1c60e680708133) (w 0x383404c8107004e 0x11400a83230116 0xf400b801300de 0x74c03682df0b02)))) (q (q (q (w 0x1ce40ae8019011a 0x22c0ab401382ae 0x4e0098008802f 0x2200cc1b50cdd) (w 0x4c00a80170126 0x208c01c401382ba 0xa3a00ac1510032 0xf2c502401787be)) (q (w 0x263c1a3892a804f 0xf639c80808073 0x2712037c7390239 0x327a045c5d10baa) (w 0x1ce40a9408d8e72 0x24340458b1a8133 0x121a04fc9df131e 0x25b207ac3d514da))) (q (q (w 0x5a07bc9df07ba 0x22ac6f940fb8142 0x540aa850e81fb 0x3de07b8982802b) (w 0x143a090c2a90109 0x27c41368a67012e 0x35540e487df0e7a 0x16e4065811d0b82)) (q (w 0x50639d8e68812f 0x184204bc0970165 0x217410e40b383fe 0x3a0abc2550c4e) (w 0x47a007c62914b2 0x44363411f8bce 0x5760778b890023 0x1720b5c5bd02c5)))))) (q (q (q (w 0x27bc050405d8a96 0x17ac6794177843e 0x5fe39d876282f3 0x87c02082410de5) (w 0x4c609886f08083 0x63e13e82410d0e 0x17c120821f0ddd 0x66e5c482b0832b)) (q (w 0x198431781c10d2a 0x44404b84aa835b 0x17c1ef80f08373 0x44404041d98f5a) (w 0xeec08b813483b7 0x1063fb8040822f 0x702094c2550251 0x7dc313408d811a))) (q (w 0x5660ac8c2b0c52 0x79c1648ce30251 0x5645cc86ef0dda 0x75409c8ded0936) (w 0x253 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1787965338231652356),(3,139101912670389),(4,252),(5,544971293200932902),(6,13825851550),(7,1080992566851837988),(8,33854018603831621241389086),(9,12215287865),(10,8892393622245230207066),(11,1765453939245310007),(12,1071986469458436186),(13,10323003934071906285444267598243005982631398662148),(14,3746884550143772743988573093513599043294756888),(15,25692477869176789232009237),(16,22971509232241996432949276),(17,3136257265096450080786),(18,1008911881727844409),(19,1139511323186798761),(20,30789882634260),(21,2804202359321729925138),(22,131956428750956),(23,269900248483718289447687913476),(24,7416460412427028340857),(25,626470204098517402523754987673),(26,76473265823117933456728228),(27,38085295888491167932071966),(28,864783495888576569),(29,633898146602515014587224760473),(30,983131),(31,17115392661866712007551027287504863236),(32,64469849945561696875097440625694572548),(33,9335137999112310694041),(35,14429438006),(36,32644576221330385949597714),(37,7158160958848528326809),(38,12483739702),(39,38387195225421062261375031),(40,1139543212648046779),(41,62129789313063),(42,314470925933356879279703687172),(45,1842014031989407748),(46,9335124487212507562074),(47,213860246470686),(48,9335110973667598205121),(49,1085496718316085374),(50,139103993340097),(51,1008923977160843328),(52,1062978720179544154),(54,13691617436),(55,131956429291611),(56,584378730461742728833928609882),(57,77380144857966262361792681),(58,13503521126143666995231),(59,12483289208),(61,222656339492894),(62,53332421566534),(63,9335110964320407085237),(64,1032312),(65,1747438439814627332),(66,126452293812262),(67,959378883769442473),(68,17181794485),(69,117654254510171),(70,16980459745),(71,103366241058901),(72,128658296397829),(73,1139543212648046712),(74,37479061852534507508670468),(75,16980287680),(76,1523803),(77,15704514680),(78,1153060609002537121),(79,8265105220905454256219),(80,1769956437951479812),(81,13020446739),(82,1237823402367598052066932141075186686647009301),(83,382835107129638931),(84,106663500767381),(85,18776927656597554580386438603316887556),(86,1783467236833591300),(87,873787398487720084),(89,240184549015790450721509703684),(91,918833841128644764),(93,71032878246900520245846178),(97,168800160838114072947646469772044868542468),(98,292766964886396967),(99,873797844385079445),(100,72846562344939210748952666),(101,16980287615),(102,1823999633479925764),(104,1139539912636768437),(105,220457316237342),(107,1008923976355536948),(108,224855362748446),(109,1008922878455021659),(111,1080969475899916345),(112,141303352131776),(113,292764214429425684),(114,1765480880501809182),(119,47832514355231),(120,10256632915856673923090),(121,10256777031044749778962),(122,9334917292493194477631),(123,1008911882130292799),(124,12214247429),(125,193141618117452487436871630852),(126,139104396067041),(127,62128917274703),(128,168792682977255581819115179829702326190084),(129,98967321255976),(130,60480052453443),(131,1523832),(132,12396716474022498992160),(133,116556688818196),(135,344397162128438443680169834688348508487684),(136,16980385919),(137,5839118358),(138,1139543212648046773),(139,76473266012297706585153717),(140,1053947876122378297),(141,1582206232097598239621422518575126),(142,131956429291646),(143,50033617805343),(144,1035897190910255151),(145,101167217156164),(146,215509513912350),(147,3136257270044453732370),(148,39881586487297147977031656192560955488),(149,3579060199205389139999),(150,37222562536257678115416183782436544664),(151,38084668604606074717585438),(152,18777576743226402789017791741894557700),(153,1013428127551529110),(154,8707921654269074694314),(155,37479061852534507508629508),(156,15705047104),(157,185272944148510),(160,1008923976758452319),(161,14462684255184784711726),(162,105565196894265),(165,2251560415268433633447654149259282),(166,1153060605781328059),(167,279803768318201326599764410372),(168,102814874558554),(169,12483280987),(170,102815008776282),(171,153825576393833772427862112148622873444380),(173,4685909879623967481885),(174,277332120402588646159409414199),(176,3136144669607804944388),(177,9334971336238478729369),(179,122059347935322),(180,1008911880453030037),(181,9335065911830653509785),(182,16979951706),(184,35738289111085),(185,2454451367624149532526646026215428),(186,62129789575216),(187,7971947649860550533685133910966276),(188,69824827285535),(189,1053947878135644217),(191,15101018239),(192,30790016835615),(193,277323052425806766473933455364),(194,5838987295),(195,9335137992515777994921),(196,1139539912636743867),(197,235231579674516340720154148868),(198,4169401059855160377369),(199,153825908680528023412794337131289131581444),(200,153823748644447766564143091336317650534404),(201,9335137992515241050272),(202,2292184655598139221910256521281540),(203,382835108337721348),(204,13221142548),(205,311994441502579288907306164254),(206,264950301457042761113466740766),(207,129206375243866),(210,12281954390),(211,66524815990829),(212,130857655967914),(214,42041602304951127499410989747326615607),(215,1053945679448416410),(218,129206240960602),(219,122609976328282),(220,139103322046656),(222,50033617788953),(223,2515288684753323362628344580702212),(224,16980385882),(225,76472380365899293970047128),(227,16980222042),(228,16980287578),(229,13624369242),(230,129758144356522),(231,292766964886462495),(232,1765463285496799278),(233,16979828826),(234,128657222787158),(235,14966939738),(236,963140927015868811993476685842),(237,16980385912),(238,486435492557193234),(239,58830784946249),(241,3948067138273618100271),(242,9334971335137825562692),(243,572017631654584351),(245,123157383282747),(246,481941790279524393),(249,7583670313),(250,1765463286167887918),(251,46733875126309),(253,25692219515670119061856277),(254,94569275629730),(255,240183944479044117070688296964),(256,12027664488512367419461),(258,307032101584111000490510352388),(267,10846928735012546469922),(268,10847144907794660253730),(269,16118471665027723092864779907294920708),(270,18777536133840749202593023269078810652),(271,1747458785141817348),(272,1917048),(273,70126220802706440843501704),(274,1153060608667033690),(275,139099764916314),(276,70729982713722604927254677),(277,1751970081485447198),(280,255037411377276326786543984644),(283,38084041293694983679098910),(286,382843905034723349),(288,279798025736176287515788148740),(298,62129655439439),(299,1139543212648136897),(304,307042983687591149205452980228),(305,188186230592479744849797677060),(306,18777434721792730981080334739743850500),(311,1769976781668261892),(312,544969643463712790),(321,153825576393833772428268017088235651170308),(323,46733271171125),(324,14456896080715849821265948052142915588),(330,1053947878135816255),(343,1139534412930949285),(348,279803768797816672516078510084),(349,59379332587548),(353,1139516820879220900),(358,382835108337696772),(361,11216124826914795126824),(362,62129319632943),(363,188186230407953749620159610884),(365,1058449279075770522),(366,66524010586132),(372,307042983576816103124512448516),(412,38387564232374426289176641),(413,53332622417945),(445,633893007081312119729127932056),(461,382838407678042141),(470,11476992165),(486,9445872508402115453085),(487,131407344877727),(501,572008833481105455),(513,105565935583414),(515,1080992568865448047),(526,954869236425367636),(534,8855491120852920500320),(539,963839595999846431),(542,864723567806701606),(566,3578961118364051087389),(576,12027736546106405347394),(579,105565600006207),(581,8818408461728264667306),(597,14228717694),(599,8633923006041897058458),(610,4464548950739855573017),(621,12886425664),(624,837753099279351861),(629,62129655570511),(647,132507192090782),(666,12396716465226540220488),(677,139104127639708),(697,8560118005450527793189),(703,7822266265150013268120),(704,139101912703165),(712,139104395894977),(713,139104396091548),(720,116558434123829),(756,963869282814124084),(764,959370087005331609),(790,884741),(792,1139513522209980564),(801,8634085138375918829601),(804,864791196093374516),(818,72846340844380046826700936),(821,972894621191807017),(831,7181344845),(842,50033617985567),(849,65289410674559257953902742),(874,382836758209134611),(877,112161730027669),(878,7181082669),(884,279808000149081972489715122208),(890,72846340749793457857699976),(894,46733808082973),(902,12482994234),(917,463906499505610799),(929,14295711871),(950,15503179862),(953,127006075961402),(962,58830784749615),(964,3252489),(971,14905536733287201587258),(972,16980385964),(976,14352134411075915038778),(981,292768064398008357),(982,3186967),(986,3186971),(993,56631359103055),(996,2292152473993226904346548179763204),(1000,8634112146776724946999),(1001,77378373754329416634458265),(1004,633898146602663654818626011310),(1007,16980287660),(1012,3187015),(1018,105565599555648),(1022,128657893875808),(1024,6912786479),(1027,3219821),(1035,64080152809053744592830486),(1042,1139516821147672730),(1043,53332153065504),(1045,58337681405931763935813792),(1046,53332622876749),(1052,1153060608599883932),(1062,292768064330965030),(1071,572013783833649199),(1073,14228111380),(1083,1139513522209333321),(1086,463906499706937385),(1103,490939092386095129),(1106,130304276013204),(1109,139104395993275),(1115,382841706212925469),(1137,7248076835),(1170,579387977797812130688010534940),(1266,696387),(1269,53332152868895),(1271,486424498045124653),(1282,846777347407716521),(1301,5704687641),(1304,15033917536),(1311,463904850238169129),(1312,696393),(1313,391847256200241177),(1317,1220693),(1321,60480052191273),(1324,5704851492),(1325,382836208453361689),(1328,139104395993269),(1329,6912925775),(1331,1139541563380555949),(1332,5),(1336,77380144655277889508679840),(1337,696325),(1342,1035927981128663110),(1343,292768064398073901),(1347,69826572509222),(1349,69826572509254),(1350,77380587593332631518388400),(1351,572019281593229374),(1355,869297544769216676),(1356,1139513522209980501),(1361,53332421566496),(1363,76473450290568017609162921),(1365,1139516820946329748),(1372,69825901289551),(1375,4169428067158132719663),(1376,7248453705),(1377,4169459609950059102241),(1378,56631157776457),(1386,7248191529),(1388,46733808017433),(1389,3578961115065449054239),(1390,572019281391706159),(1393,486424497642381344),(1401,7248453709),(1412,123156108107928),(1419,51682885427225),(1421,53332622712857),(1423,7315562573),(1426,15436562534),(1428,1058450378654703779),(1431,60480052191267),(1437,62128917299273),(1439,12148048029),(1444,10805321822),(1446,1139516820946329685),(1454,7584178212),(1455,60755311598650549368701076),(1457,53332421566486),(1458,116561655349317),(1464,508960089911664710),(1470,30790016966703),(1475,572010484828921881),(1476,61026653888559),(1481,1139539911093215405),(1482,7449796687),(1484,128657088569428),(1487,65289410679062857581273236),(1497,70124486750212318741995656),(1499,819747501359702073),(1511,696397),(1516,7181017129),(1532,62129789739085),(1534,19647369110715133164027937),(1535,11216124833512066236456),(1538,53331481862169),(1540,5704687635),(1542,490928097269751840),(1547,959372836119945369),(1552,5704491033),(1558,8855473082259450224692),(1570,1071986469458370723),(1573,103366442524757),(1574,846777897162809417),(1579,5704687645),(1587,10256777031044749778965),(1590,53332622712861),(1591,8634085150468869013526),(1596,53332622827591),(1601,30790016950294),(1604,869297544567750809),(1606,15033426016),(1615,15704506459),(1627,572019281995685929),(1630,1139543212849717450),(1636,65289410679062857111486612),(1639,490939092386095124),(1648,382841706615603229),(1651,292768064398032925),(1654,1139516821349032106),(1655,7583735853),(1660,436899197472923673),(1666,70126220762172394527023240),(1668,123159329726664),(1669,128654941085748),(1676,15704948788),(1691,572017632124346423),(1694,1080969475899916351),(1700,3758530605),(1706,139101912670395),(1727,279807697917631572432048816176),(1728,1000289404063883448084546781216),(1729,7121285486198660472982),(1734,1139516820879220884),(1739,58830784684073),(1747,15705210964),(1759,1080987070233444447),(1770,1053934678895403045),(1773,508965588677615657),(1782,131957099847792),(1783,131957099839556),(1785,1917114),(1786,15704998015),(1787,846776247090618516),(1789,12027664492361060778055),(1790,128655746392128),(1791,7896044233144138448954),(1804,83571340124213),(1810,1008908583193346174),(1811,544992183921860649),(1826,126456320483430),(1827,131953878622320),(1831,128655075303478),(1833,819738703521628247),(1842,846777347407683748),(1844,8265105217605241397306),(1850,123157785600096),(1856,959372836052836505),(1857,1053959969072488543),(1859,8486367065098930667583),(1862,8633941017688607113279),(1863,8634112146777865838632),(1867,954862088324022309),(1888,810731503931039785),(1893,116560715833428),(1904,1058458075168858268),(1906,118211727753270),(1909,128656283263048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2176902 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x18a20acc18519c1 0x26d44a38def03ee 0x65c09b41298252 0x339c0ba8204832f) (w 0x7de1f282c9157e 0x17c050821f15e5 0x5d40984209824a 0xf545c987988263)) (q (w 0x3bc02f804119c2 0x6b44f486b3179e 0x1062077c8690c0a 0x399208fc185023e) (w 0x7720bac3bb055e 0x47c2b286e701d6 0x82404187a10bce 0x21a46778c57179e))) (q (q (w 0x1acc4e289b5172a 0x8dc6708040835b 0x24ac167811f00be 0x251c0e08175179e) (w 0x1c644f486b3035a 0x1d145ca80ef12c2 0x21a4330849b0c0a 0x3be1be89c5136a)) (q (w 0x154408b80c1128d 0x25c4da815f0a96 0x1ed40a385988183 0x158c10f80ed0a0a) (w 0x63c2f182550226 0x70434a8bcf0182 0x21a40dc849b0c0a 0x25c4fb89b5131e)))) (q (q (q (w 0x27dc07789c506fa 0x6e40468111131e 0x338410440c1812e 0xe7c0984113846e) (w 0x332208fc2c9018a 0x2c406e858b06b2 0x6f40148565121a 0x1f2c3d082170bce)) (q (w 0x2f3c62b80a10106 0x5d44a3811f0226 0x126c3028745045e 0x298c4b0837d10d2) (w 0xa64e289b500a6 0x82c09881590225 0x14c014892b059e 0x1c644f4808514c6))) (q (q (w 0x181407780c112c2 0x23433081b90936 0x27144da898f10d2 0xdf4088809713ee) (w 0x24340b589608053 0x51401c83490662 0x4444c780810052 0x3063a081c08053)) (q (w 0x25e2077c393050d 0x16402040c18182 0x302020c05f0412 0x105a014c1110052) (w 0x27da089c41917fe 0x1c5c014411f8222 0x152c08b8946828f 0x25c4da815f116e))))) (q (q (q (q (w 0x1b9c0118626822f 0x106413f821301d2 0x6040e7800b0626 0x1ac408b804107c2) (w 0x26d4434849b0c0a 0x51c4f4896105aa 0x6e40468097023e 0xabc54c41178222)) (q (w 0x333a0acc097136a 0x13ac23c8685003e 0x1e620b5c633165e 0x19e413981e1053a) (w 0x8c0ee800d0c56 0x43c06e80e90266 0xb140be83e10626 0x22dc0b581310082))) (q (q (w 0x14c4958159128e 0x45c0428a53165e 0x126c302896105aa 0x26d443481b9023e) (w 0x27a40468029012e 0xa438d8111028e 0x104060817f0083 0x306088898e8083)) (q (w 0x4444b040418082 0xa438d80410662 0x22ac014c1db0182 0x37ca060c17f0083) (w 0x2b6448640e98082 0x45e36e8082821f 0x61411b82ad0241 0x4860d38260823f)))) (q (q (q (w 0x69c15d8b1f04c1 0x1044bc81318736 0x21a433086e30e8a 0x51404b89b5131e) (w 0x3040148a61128e 0x304040402981d2 0x25c5cc40298052 0xa0a020c029023a)) (q (w 0x2f3c62b8b710bb6 0x3062168eeb1bda 0x9544ac89eb0439 0x2f3c62b8cef0e6e) (w 0x75406081291bda 0x342c009813901f2 0x23a060c719023a 0x30403682991aaa))) (q (q (w 0x10401480970cf2 0x74c0e38d550ea2 0x1d42020c02901c2 0xa4037408f8776) (w 0x1066f987170082 0x27842ed8c6d00a9 0x29a43fe8737137a 0xa408e80411bda)) (q (w 0x1be04b8da680ab 0x1b42a880b11149 0x38404783cd09f6 0x2a3c6fd40c18052) (w 0x1d5c0a7833881d3 0x1fac07483e707ca 0x24fc45b8a4104de 0x18d402986330182)))))) (q (q (q (q (q (w 0x3234037873713c2 0x29a46f680550abe 0xa408e8041080e 0x10438d817a8083) (w 0xa408e80550e6e 0x472020c1391be6 0x57202ac029191a 0x37c2b1806f8a16)) (q (w 0x36fc4df871912b6 0x10431786610052 0x1c6469e40c18e2e 0x1c5c08e8dbf0eb6) (w 0x55a060c0290182 0x57c0bb821f00b2 0x27ac02e80e500be 0x211c1f187390662))) (q (q (w 0x259c53386b70d6a 0x16635485db0e76 0x253a06fc1ff0c1d 0x1c5c4d280590e32) (w 0xa408e804100aa 0x2b0a02cc0970182 0x2fe423680ab0482 0x2a3c2f08089126a)) (q (w 0x211c1f183311a6e 0x33bc0ad80a08157 0x14ac0128935024a 0xce404483e517f2) (w 0x26942ed81e70eb6 0x16438b80e5908e 0xa4070811d012e 0x16606080550082)))) (q (q (q (w 0x74c0e380071071 0x3e607c883281d3 0x18a43d581ff0dd1 0x1d5435b86b5179e) (w 0x2ca094c62d0ea6 0x1a1c34286e514d2 0x9435b86b50252 0xa4070811d0112)) (q (w 0x15402c80c10082 0x177c29583388253 0x1d5c1208d7e8267 0x17842f4814582b6) (w 0x6520a3cbf914e6 0x1d6c63683e707ca 0x4cc5fc8a73028e 0x47439c80e9004a))) (q (q (w 0x4ce020802901c2 0x4a402a80590182 0xf94295819480b3 0x1d6c19c8c6d07ce) (w 0x16638b80588183 0x10401480e10111 0x299c0e9805c8113 0x1cec4b187390253)) (q (w 0xa4020811d0d52 0x7c40c8414780b2 0x2c5c4f58c57026e 0x20fc033897f15ba) (w 0x355409a406797f2 0x59c0e386670cda 0x1b5c00681b702aa 0x24c403381290db2))))) (q (q (q (q (w 0x1cec0748963004a 0x1d144a581470e72 0x262402080e1023a 0xa404b805912fa) (w 0x37a02ac71900aa 0x31b45e78d490306 0x1666df89bf158a 0x1ce439d812912e5)) (q (w 0xa408e86a90082 0x1cec094896e80cf 0x1aa403386af0e72 0xa408e804100aa) (w 0x217c55c805880cf 0x1664d78dbf137e 0x9843f582010c4d 0x29040ad8d490142))) (q (q (w 0x37e31985df179e 0x1f3c094cad5042d 0xf8c6a480cd04c2 0x217c3ad80c3179e) (w 0x1642af80df18da 0x26bc4f189410c6a 0x3b9202ccc8d14d2 0x37ea055c0e50156)) (q (w 0x36405987ef0a62 0x18d4545805303ee 0x2fe439d8a69127a 0x17840a285e10bbe) (w 0x3045fc8a690bbe 0x29a45fc81330abe 0x38403380590156 0x1540448025191a)))) (q (q (q (w 0xa408e80410cc2 0x65a02ac745012e 0x24c402cccef0e76 0x262439c80e9004a) (w 0x1d1402a883f12fa 0xa4070811d012e 0x38441c40558082 0x74c6aa80410052)) (q (w 0x1ce402a8107038e 0x3232020c029023a 0x1a044f740558052 0x105c22b86fc80cf) (w 0x20c05981ff0a6a 0x2263fb867f00ce 0x45a055ce8300a9 0x1c5c05540b38cfe))) (q (q (w 0x255c19880888183 0x177c35c86c10456 0x2b02044c7590bc2 0x3014061c1090d1a) (w 0x1ec40489050c86 0x177c2f080d90ff6 0x2942a840e182e2 0x278436280e1021a)) (q (w 0x176c044817b12b2 0x1c6c3ac85e10bbe 0x44a044c2ed0122 0x1ec048c1ff0fae) (w 0x294c3958bcf014b 0x5ec4ac89e102e2 0x1b8c14a873710b2 0x1b8c044871b0082))))))) (q (q (q (q (q (q (w 0x2ac5cc87450082 0x178406080970052 0x2782044c0550bbe 0x1cdc42c893f01be) (w 0x2e642ed87450ea6 0x1540608089004a 0x25c01480410dc6 0x1bc3ad40898272)) (q (w 0x5ec74689590ac6 0xc02037c737137a 0xeec25781c70db6 0x104371806e8157) (w 0x22438c87170c5e 0x389c066809080df 0x1d6c0b883eb0d86 0x3a344ac89e1179e))) (q (q (w 0x1cdc636885902f6 0x2465cc8df31462 0x5c449282050255 0x58a060c7c310b2) (w 0x46474780df838e 0x1d143aa80c1068e 0xc82060c2ed13c2 0xf5410181c306a2)) (q (w 0x1cec060875b0c6a 0x26f45e780dd18da 0x1cdc4f0885f18de 0x2443fe8b991be6) (w 0x104371808900de 0x122060c0970052 0x69c130892501d6 0x1f0c5e780c1127e)))) (q (q (q (w 0x31b43a289bd18de 0x1cdc4f0885f10b2 0x1043718b990ffa 0xa4044806f012e) (w 0x10437180910e36 0xa404b808900de 0x1312024c7391bfa 0x46a037c1b30202)) (q (w 0x2aa044c1b301ce 0x1141b286f51a0a 0x192c1178089121a 0x81c0b040899346) (w 0xc4c188806701da 0x2f6407d80678662 0x4241ef813a8123 0x24ac04881b119c2))) (q (q (w 0x10437188770112 0x277c5e789f110d2 0xcc404b89b50052 0x226024898f12c2) (w 0x5c426820f0599 0x69c04180a100be 0x176404480d718ae 0x37cc43489c5086e)) (q (w 0x26d401489df179e 0x1244c78961012e 0x1e2400e40178e2e 0x2b405f82f50ff6) (w 0x315c16e81ef00b6 0x1c6400b401d979e 0x16e3408ae2802f 0x24610280cd1b01))))) (q (q (q (q (w 0x2f430880e3025d 0x74453e40ab8366 0x244050822f1c4e 0x21a44b087850156) (w 0x27a40d9805b0cfe 0x157c4da87450e36 0x2da055c37d05da 0x37dc17f80cf038e)) (q (w 0x131205bc3bb06ca 0x2844e281e30286 0x3084055805b040a 0x19fc43487450366) (w 0x2ae17689b513d2 0x3640ff87fb0211 0x8c205ec5dd0f86 0x1c6c4b08a7d13ca))) (q (q (w 0x2f646cb80bd138a 0x2ac48680b71256 0x27a433f88690dc6 0x2ae4da88770e7e) (w 0xe41a480b71219 0x263c02080970156 0x12055c02913be 0x4142b08211014e)) (q (w 0x52435e88010c6a 0x19fc05685dd017a 0x315c05987b50dba 0x1aec2848632800b) (w 0x1e141698adb00be 0x144e2871b12c2 0x33400e87d71482 0x346462b86dd0166)))) (q (q (q (w 0x37cc39f80ab004a 0x1b8c00b89e90cfe 0x27c44c788690082 0x1244da802913be) (w 0x7b44b04005812e 0x16c38d80910306 0x31b443487450c1e 0xdf44da867f05da)) (q (w 0x195c0228664802f 0x158c2238b6508d6 0x58c38d89c50246 0xd24198890d12c2) (w 0x263c02083230072 0x2ff202dc097136a 0x209c0158067061e 0x2dc044892b08ee))) (q (q (w 0x258472980ed086e 0x27142b285630e32 0x263c63688690e2e 0x1402d8bcf1be6) (w 0x26d401489df13e2 0x1ba015c0970092 0x31b44348b17023e 0x19e4f487c3179e)) (q (w 0x20c102812b00bd 0x2dc4958bd91b2e 0x1d143e18067121a 0x2f3c1768c6d10d2) (w 0x1aec0ff406793d2 0x25845ec8d9714a6 0x243405b871b1256 0x19c4e280170366)))))) (q (q (q (q (q (w 0x2f3c43b802b13d2 0x1b8c02d8df30e7e 0x27c44c788690082 0x1244da802913be) (w 0x213200bc005012e 0x4940ec82f3018a 0x8c23b810b0c56 0x28404189b50512)) (q (w 0x27140768869034e 0x120403c802e8047 0xc0f48a590c52 0x258421b8b170046) (w 0x158c2b2862f0e32 0x27140d380830fd2 0x26d45e78c6d10d2 0x25c4c789df000a))) (q (q (w 0x5c4a38029004a 0x1b52001c7170092 0x18d432b83590ae6 0x24ac4b080f1008a) (w 0x740ce890d0d7a 0x183c0d581b303fe 0x2b143e189a30306 0x1b7437189c50aca)) (q (w 0x31b405987ad0cfe 0x12ea011c9b510d2 0x15f4022801f0332 0x268c23584790cae) (w 0x1aec0ef8633165e 0x1e141698adb024a 0x2434023892b0dc6 0x1f5c011801d1456)))) (q (q (q (w 0x19fc36e80cd0142 0x944a3800313d2 0x1b8c0028c6d002e 0x27c44c788690082) (w 0x1244da802913be 0xa8c02f4003812e 0x42420d84170fee 0xa002c1b102ca)) (q (w 0xe02489f10e7a 0x1544036827b03f5 0x5e0e981c70a9e 0x3ca001c0030441) (w 0x13c00840018002 0x1d6c2b18b951712 0x682008c5db02f2 0x3406380a902d2))) (q (q (w 0xa2c1338403060a 0x72c02e80c904d6 0x67c00381d303ae 0x1a465e80190ce2) (w 0xc34780290d9a 0x71c77040078082 0x541dd838d03a6 0x1784052401d8d1e)) (q (w 0x7fc048401f8bbe 0x7c3ad8c6d0d86 0x2c10a8bcf02e2 0x20ec4b783311c4e) (w 0x1d14646873b1292 0x1b8c0038ecb05da 0x7424380970052 0x743fa80410006))))) (q (q (q (q (w 0x322005c0030082 0x10434786cd03a6 0x443b940238006 0x1b8c646873b1292) (w 0xc01184870cc2 0xa400580250082 0xb6c0da80a28057 0x1ecc6aa80f302ce)) (q (w 0x7c06984dd180a 0x173c2ef85db0bc2 0x6462280a2803f 0x158c35486c30296) (w 0x13c3ad81ab0366 0x5c4395801f0c16 0x253c4d58817147e 0x2c01280f90dc6))) (q (q (w 0x1a3c00a802b012e 0xa451880030082 0xbe6338550803f 0x410c40478bc2) (w 0x11c3ad83eb00ea 0x1f2c4068ad51456 0x29fc05082610f5e 0x44188831318ae)) (q (w 0x3e44ab893d179e 0x44c0d9802e8003 0x34c03d87b30fae 0x2ba017c5df0bc2) (w 0x1aa400c8c451496 0x1cac06e802f0eb6 0x1b8c0088a3f0626 0x10434780150cc2)))) (q (q (q (w 0x98415d40118006 0xbe5e7817118ae 0x7c0008011125a 0x3e433086e30e8a) (w 0x104015800b004a 0x60148a310006 0x98447187cb0251 0x352441686350142)) (q (w 0xf8c324894f18ae 0x1d543ab8e8707ca 0x1b8c3a28a310002 0x3e400186610082) (w 0x25c014800b004a 0x35240cb40018056 0x44be89310023 0x9407c874506fa))) (q (q (w 0x604b80290016 0xc440b882130599 0x1cec4a4892f12de 0x3b2c26d802501f2) (w 0x2c0158001090e 0x3892000c029012e 0xa403180070046 0x332003c0030082)) (q (w 0x315c6a48797179e 0x1d141be801d128e 0x2e19888690cc2 0x7601082610c51) (w 0x7e0d88395082d 0x3bc00ecbcf0039 0x10f443e8213003e 0x2c243897902e2)))))))) (q (q (q (q (q (q (q (w 0x2584198800713d2 0x21a44c789b513be 0xa404b87450002 0xc33080410dc6) (w 0x9b40e9806c8003 0x71c003cd55071a 0x3b2a005c68f002a 0x104001800b012e)) (q (w 0x2c38c8e448043 0x8e02080030002 0x86a015c71b1cd1 0x1d6c63686c3040a) (w 0x5c45e7802b10be 0x20a023c2ed1076 0x12602f8a69179e 0x74c0e3806d04f6))) (q (q (w 0x1d1439d8046809f 0x37c47b40478016 0xd2439d800b1226 0x40148047068e) (w 0x8402a80410006 0x20ec01740238046 0x9439d8745125e 0x1b8c01480210046)) (q (w 0x104001800b0cc2 0x31b463c804e8043 0xac3aa86330047 0x1c644b783e707ca) (w 0xf744b383dd0016 0x25c01080f70016 0xc000800b0052 0x17740d240218082)))) (q (q (q (w 0xbe28680490057 0x24341a8804b05fd 0xbc15284190366 0x74c0e3874d00da) (w 0x6607486a90032 0x13c10582110039 0x21431985090056 0x198437187450032)) (q (w 0x7c17688690d1e 0x27a40b8800b12f2 0x24341a88c4a8033 0x26d400c874d1636) (w 0x37c486401981d2 0x8400080390692 0x7e2868036803b 0x1fdc02b81b10185))) (q (q (w 0x74402f804f100e 0x9ec00f86330a12 0x1d140e981c700da 0xf6c4f486610dc6) (w 0x7e005897907b2 0x13c30485030c65 0xf6400f8c6d0046 0x27a400e801907b6)) (q (w 0x400589790e32 0x25c4da80030082 0x6014802113be 0x40128131128d) (w 0x8443489b512f2 0x1b8c01480970e8a 0x104001800b0cc2 0xc020800b09b6))))) (q (q (q (q (w 0x1a3c00a80068003 0x1dc0e380030082 0x1ce4000c0010102 0xeb41b2890c800f) (w 0x5c460680f50366 0x140f0862904c2 0x116405886310602 0xcc42a785511482)) (q (w 0x277c4b085d30bae 0x1c434898f136a 0x1b8c01480970e8a 0xc1dd80010cc2) (w 0x6a406d40058082 0xeb41c6848b02de 0x243405886311bee 0x26d44ef8b1b0aa2))) (q (q (w 0xeec0028007131e 0x40018029012e 0x401e80010e1a 0x26d41748946800b) (w 0x1b8c39c8869131e 0x12005c0130cc2 0x25c3a2800b0e82 0x1600080410006)) (q (w 0xc041a8871b013d 0x154405880050776 0xa40038001136a 0x40038153012e) (w 0x8f40908628800b 0x21a433086e3179e 0x153c2a88c57131e 0x1d1400389b5128e)))) (q (q (q (w 0x140208003012e 0x6ba000c001007a 0x23c2c98b3f02de 0xfd40a640038776) (w 0x1e0328000800b 0x2e00080650119 0x256200acac11335 0x3b0408140198fa2)) (q (w 0x42e08086803b 0x1b41368070803f 0x40e981c70a96 0x50439d8dfe8043) (w 0x5639b80148047 0xf1454b82291555 0x1ce401040258002 0x24bc27089668053))) (q (q (w 0xa4065802b8e76 0x10343a28058805f 0x107407c8d190002 0x32c009802f0002) (w 0xbc6fa802f1bda 0x32c0148024805f 0x96000802f06be 0x2c943578b2f002d)) (q (w 0x252447b833b0e2e 0x39d439c8ecb0e76 0x8c012800b0196 0x94723800b004a) (w 0x14c6108208802f 0x25bc35782d50c6a 0x1cec534894911ee 0x39d42ef85e11d96)))))) (q (q (q (q (q (w 0x9400b80cb0e2e 0x9400580230016 0x247a00bc0251c8e 0x26a4480893b14b6) (w 0x3a5c09b402592aa 0x42068745126a 0x28ac487402f94d2 0x30b4529893c806f)) (q (w 0x23c201bc03714b6 0xdc01cc8f3012a 0x10343a2802f0e2e 0x2edc534800106fa) (w 0xb7201bc0170196 0x24b447a8911017e 0x296c49b4041929e 0xdc01c8b171236))) (q (q (w 0x10343a28041005e 0x2edc534837d0002 0x15fa017c0cb002e 0x9b45c9838d0842) (w 0x3a40e981c700da 0xbc01cc001076a 0x23f2017c0cb0e72 0x35c4d2891b14b6)) (q (w 0x32c01285db006e 0x104017800b002e 0xe2012c0170196 0x9606580250e72) (w 0x26f200cc4070031 0x241400c8717170e 0x5c005873713ae 0x660128e4f004a)))) (q (q (q (w 0x244c38b8cb71649 0x2c00c80230e76 0x391c00c804d002e 0x4468c40178032) (w 0x72420e840d0e8a 0xdf40008a690e72 0x107200cc0290026 0x322474081e1001e)) (q (w 0x5c00080190062 0x375409b400f8052 0x10343a287371a32 0x4c00cca690002) (w 0x29644d6402386fa 0x3a040f08b5d1336 0x3c01180311912 0x3e01480170002))) (q (q (w 0x3e00780291bd9 0x444b340238e86 0x10343a2873b125e 0x4c53480230002) (w 0x31344b24011801e 0x3c3a1873b12ce 0x441b08031078a 0x305a007c001002e)) (q (w 0x622008c001078a 0x1f7a00bc00107ea 0xfd41da83531056 0xdf400c40238002) (w 0x209400b8b090046 0x96005800f0002 0x2c2401280230039 0x3c0058001104a))))) (q (q (q (q (w 0xa401540238e86 0x54411340238046 0x5444158226804b 0xed41fa88251612) (w 0x1ce46f9800106a6 0xa60058023001e 0xa400e81eb0031 0x9200cc00b0046)) (q (w 0x41fa88251726 0x3c3a1801d8e72 0x61415483ee8047 0x1c6c73489690eb6) (w 0x1abc543826f0fba 0x20ec184871912de 0x4206892f12ce 0x8c005800f003a))) (q (q (w 0x80c6c140238e76 0x27846378a8701ba 0x2c000871b0e6e 0x37cc0118019001e) (w 0x66011800f0e32 0x2814011c73902d9 0x33b2012c001078a 0x259a014c00107ea)) (q (w 0xa439c81c90aa2 0x36340588025075a 0x3c00080190586 0x36c0da40198e76) (w 0x31c0fe806b0cea 0x744b94025875a 0x37b400c800f0e76 0x7ac04a400f8032)))) (q (q (q (w 0x1f7c13680348033 0x1d141be81bf03c2 0x54c33c8001081a 0x21a4117818d005a) (w 0x3c00589df13ee 0x438b80608057 0xbc2ba866a805f 0x27144da802b1256)) (q (w 0x25844ef8cf91456 0x24344a3800b0026 0xb2015c1c9001e 0xac4da802f913e) (w 0x3c48689470026 0x2cec4d1402b8016 0x2d2409f40358116 0x37401a8585008a))) (q (q (w 0xcc4e2808b16c6 0x3c00589df13ee 0x4da01ac00106d6 0x2e42a781270e82) (w 0xd44da8c570aa2 0x21a4000840d0e8a 0xd600789470026 0x42068745026d)) (q (w 0x4c0f781eb10d2 0x3c4a380351256 0xde0e480358016 0x9c430581f50c21) (w 0x2e7c09e81a301ba 0x1a140508ccf0162 0x27a40168d4905aa 0x277c434857d0e2e))))))) (q (q (q (q (q (q (w 0x25e41cd836b13ee 0x9ec1314041808a 0x8bc1628b7d1766 0x9540cd86ee808f) (w 0x2d7c06e8c828093 0x209c05881bb00be 0x1a416b8ccf001a 0x12433c8687043e)) (q (w 0x27a43288223008e 0x271421b8173179e 0x29044d180450082 0xdac01089790736) (w 0x277c4348001081a 0x27dc4a389610026 0x26d401a810d0cc2 0x2c007802b006e))) (q (q (w 0x3400c892a801b 0x21a4000840d0e8a 0x3c4a3800b0026 0x27c433d802c801b) (w 0x27dc005800d0033 0x11ec00d400d801e 0x1c644f48d4914c6 0x27140de807d16c6)) (q (w 0x21a4117871b031a 0x7244a3890d0686 0x344fb80171c4a 0x64007800b13be) (w 0x5e005800f13ee 0x5c4da8343005d 0x2c0078947121a 0x1a8c0d18aa2802f)))) (q (q (q (w 0x438c80610b0a 0x6e005800f13be 0x360c59487190175 0x38941da83f50052) (w 0x277c5b180dd0036 0x5c01989c5001a 0x724007800b0002 0x3c4fb800b0032)) (q (w 0x11442ee82648033 0x315c604854f0f92 0x27a43e18cef179e 0x103438d8719138a) (w 0x5c086894710d2 0x644da8001001a 0x3c4fb800b13be 0x5e67c876c801b))) (q (q (w 0x3200cc961121a 0x2d344da401b803e 0x41af800f0036 0x5c4ef401b801a) (w 0x5e00789610016 0x3400b80111219 0x1fc0a94011801e 0x444f48ddb13e2)) (q (w 0x24ac4fb800d0002 0x72400789610036 0x1a1c2eb82b88023 0x27a401682d5007e) (w 0x243461080b50032 0x153c07f803108a2 0x29042a88bcf1346 0x344ef88690002))))) (q (q (q (q (w 0x6c495833513ee 0x3c00889b512c2 0x4425540178016 0x7cc0c54019801e) (w 0x2f3c61085671906 0x271458b80e71486 0xcd44fb88690e2e 0x26d44b0801b1256)) (q (w 0x64018890d0022 0x660078001001a 0x8e40f0862503c9 0x83452986e7038e) (w 0x5c00c89e9005a 0x24ac19a8011136a 0x3400589610036 0x4b2008c00f13ee))) (q (q (w 0x9c1458291039a 0x2d744f8854b0fbe 0x36341e285f901aa 0x218c00082c303c2) (w 0x27dc0088d8d0162 0x4006800b001e 0x1ce40108076801b 0x41a007c00d0102)) (q (w 0x460068081003a 0x34040800f0135 0x89434d816c802f 0x26d45b2810e8033) (w 0x61c088801b928e 0x64a00ec0170002 0x7e00081c506d6 0x5c00f85910039)))) (q (q (q (w 0x1ce4112401d8002 0x400b87650d1e 0x89433c8014803f 0x2e6400080170eca) (w 0x5600d801f0e72 0x195c3b28a8d04ad 0xdea00dc00105ca 0x1cc3ec83cf0582)) (q (w 0x195c3b28a8d0b02 0x8a00fc00105ca 0x5400d801f0d36 0x8600b8717003a) (w 0x844a382bb1369 0x7c33c859302be 0x1c5c00b80150036 0x1d941124015803a))) (q (q (w 0x5439c80010086 0xea00dc4ab002e 0x54021801b0e36 0x164400b80010eca) (w 0x29c200ac0170002 0x43b283c5013a 0x2a9a00ac017002a 0x41a983b507ea)) (q (w 0x1cc6848cbc8037 0x417287650e16 0x6200ec0070d1e 0x5c00cc0010eca) (w 0x3862010c739003f 0x251c28783fd0fa6 0x164408a801d136a 0x37cc00082e50eca)))))) (q (q (q (w 0x6e01080170036 0x1684562803b1345 0x251c4ef89e90116 0x164408a80630d1e) (w 0x327c0008765002a 0x6c00b8021003e 0x560108015138a 0x5c00a800701f9)) (q (w 0x204008809a800f 0x5600c8011801a 0x4400a80510131 0x1d940028df30002) (w 0x18a2002c0010022 0x26422c837d037e 0x24ac4da81ef0a9e 0x1d1439c8869128e))) (q (q (w 0x140098007081a 0x164400680190002 0x884002c00d0002 0x44049800e8023) (w 0xa002c0050002 0x37cc00081150eca 0x4002800d022a 0xf2006c2210007)) (q (w 0x94555400f8006 0x74c1b08c8903f2 0x3a401c874b02da 0x140038001001e) (w 0xc0408077001a 0x4068800c8007 0x2400580050006 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h44 h50 h52 h58 h59 h61 h64 h110 h114 h123 h127 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z896 u114 114),Z1572,(R Z2433 u127 127)⟩,⟨⟨(R u71 Z303 71),Z3952,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1073 6),Z1769,(R u50 Z2760 50)⟩,⟨⟨Z512,Z4024,Z512,Z512⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1967 7),Z2900⟩,⟨⟨(R u7 Z694 7),Z4093,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u61 Z1437 61),Z2262,Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3896,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z929,Z1620,Z2481⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3972,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1116 7),(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2802 u114 114)⟩,⟨⟨Z555,Z4042,Z555,Z555⟩,(R Z1369 u89 89),(R u71 Z2004 71),(R u123 Z3083 123)⟩,⟨⟨Z735,Z4111,Z735,Z735⟩,Z1494,Z2317,Z3388⟩⟩,⟨⟨⟨Z163,Z3914,Z163,Z163⟩,Z978,(R u65 Z1673 65),(R u123 Z2638 123)⟩,⟨⟨Z440,Z3989,Z440,Z440⟩,(R u71 Z1156 71),(R Z1874 u5 5),Z2821⟩,⟨⟨Z579,Z4059,Z579,Z579⟩,Z1390,Z2049,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z777,Z4129,Z777,Z777⟩,Z1518,(R u110 Z2372 110),Z3488⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3933,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1015,Z1730,Z2700⟩,⟨⟨Z478,Z4007,Z478,Z478⟩,Z1202,(R u6 Z1915 6),(R Z2858 u127 127)⟩,⟨⟨(R u6 Z644 6),(R Z4076 u127 127),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1413,Z2188,Z3303⟩,⟨⟨Z845,Z4153,Z845,Z845⟩,Z1540,Z2392,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,Z902,(R Z1585 u127 127),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 Z311 71),Z3956,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1086 70),Z1777,(R u50 Z2770 50)⟩,⟨⟨Z525,Z4029,Z525,Z525⟩,Z1322,(R u7 Z1976 7),Z2908⟩,⟨⟨(R u7 Z706 7),Z4098,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1477 u89 89) u125 125),Z2266,Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3901,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z947,Z1627,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z396 65),(R Z3977 u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1127 7),Z1831,Z2806⟩,⟨⟨Z561,Z4046,Z561,Z561⟩,Z1378,Z2016,Z3096⟩,⟨⟨Z746,Z4115,Z746,Z746⟩,Z1502,(R u110 Z2358 110),Z3415⟩⟩,⟨⟨⟨Z189,Z3918,Z189,Z189⟩,Z984,Z1695,Z2678⟩,⟨⟨Z451,Z3993,Z451,Z451⟩,Z1172,Z1881,Z2830⟩,⟨⟨(R Z604 u5 5),Z4063,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1394,Z2061,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨Z787,Z4134,Z787,Z787⟩,Z1523,(R u110 Z2378 110),Z3498⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3937 u127 127),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1035,(R Z1745 u114 114),Z2730⟩,⟨⟨Z486,Z4011,Z486,Z486⟩,Z1212,(R u70 Z1935 70),Z2869⟩,⟨⟨(R u70 Z661 70),Z4080,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,(R (R (R Z2196 u41 41) u59 59) u171 171),Z3307⟩,⟨⟨(R u50 Z854 50),(R Z4157 u127 127),(R u50 Z854 50),(R u50 Z854 50)⟩,Z1547,Z2399,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,Z911,Z1595,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z315,Z3960,Z315,Z315⟩,(R u70 Z1095 70),Z1784,Z2782⟩,⟨⟨Z529,Z4033,Z529,Z529⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u71 Z1991 71),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u71 Z720 71),Z4102,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,Z2270,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,Z1637,Z2613⟩,⟨⟨Z421,Z3981,Z421,Z421⟩,(R u71 Z1142 71),Z1839,Z2812⟩,⟨⟨Z567,Z4050,Z567,Z567⟩,Z1382,Z2028,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z755,Z4120,Z755,Z755⟩,Z1509,(R u110 Z2362 110),Z3425⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3922,(R u6 Z257 6),(R u6 Z257 6)⟩,Z995,(R u50 Z1701 50),Z2683⟩,⟨⟨Z460,Z3997,Z460,Z460⟩,Z1184,Z1890,Z2836⟩,⟨⟨Z616,Z4067,Z616,Z616⟩,Z1404,(R (R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58) u170 170),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z792,Z4138,Z792,Z792⟩,Z1531,Z2383,Z3524⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3942,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1043,Z1751,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z495,Z4015,Z495,Z495⟩,Z1283,(R u70 Z1944 70),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z670 70),Z4085,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,(R Z2218 u105 105),(R Z3311 u127 127)⟩,⟨⟨(R u50 Z863 50),(R Z4161 u127 127),(R u50 Z863 50),(R u50 Z863 50)⟩,Z1558,Z2409,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3867,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z921,(R (R Z1612 u64 64) u160 160),(R u110 Z2472 110)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3968,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1102 70),Z1798,Z2793⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4037,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1354,(R u71 Z1999 71),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u71 Z727 71),Z4107,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,(R (R (R Z2298 u41 41) u46 46) u173 173),Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3910,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z973 u52 52) u148 148),(R u1 Z1644 1),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z431,Z3985,Z431,Z431⟩,(R u71 Z1150 71),Z1848,Z2817⟩,⟨⟨Z575,Z4054,Z575,Z575⟩,Z1386,Z2042,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z769,Z4124,Z769,Z769⟩,Z1513,(R u110 Z2367 110),Z3469⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3929,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1001,(R u50 Z1710 50),Z2693⟩,⟨⟨Z469,Z4003,Z469,Z469⟩,Z1194,(R Z1901 u69 69),Z2845⟩,⟨⟨(R Z627 u69 69),Z4072,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1409,(R u110 Z2156 110),Z3231⟩,⟨⟨(R u65 Z821 65),Z4143,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1536,Z2387,Z3602⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3947,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1053 u69 69),Z1758,Z2753⟩,⟨⟨Z504,Z4019,Z504,Z504⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u70 Z1950 70),Z2890⟩,⟨⟨(R u110 (R u70 Z677 70) 110),(R Z4089 u127 127),(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1426,Z2254,Z3317⟩,⟨⟨Z876,Z4165,Z876,Z876⟩,Z1563,Z2415,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,Z898,(R Z1582 u127 127),(R Z2434 u127 127)⟩,⟨⟨(R u71 Z308 71),Z3953,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1074 6),Z1773,(R u50 Z2764 50)⟩,⟨⟨Z521,Z4026,Z521,Z521⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1968 7),Z2905⟩,⟨⟨(R u7 Z695 7),Z4094,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1456,Z2263,Z3328⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3897,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z931,Z1621,Z2486⟩,⟨⟨Z368,Z3974,Z368,Z368⟩,(R u7 Z1118 7),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2803⟩,⟨⟨Z557,Z4043,Z557,Z557⟩,Z1375,Z2005,(R u123 Z3085 123)⟩,⟨⟨Z739,(R Z4112 u127 127),Z739,Z739⟩,Z1496,(R (R Z2328 u105 105) u125 125),Z3390⟩⟩,⟨⟨⟨Z164,Z3915,Z164,Z164⟩,Z979,(R u65 Z1679 65),Z2639⟩,⟨⟨Z442,Z3990,Z442,Z442⟩,Z1158,(R Z1875 u5 5),Z2823⟩,⟨⟨Z580,Z4060,Z580,Z580⟩,Z1391,Z2051,(R u61 Z3129 61)⟩,⟨⟨Z778,Z4130,Z778,Z778⟩,Z1519,(R u110 Z2374 110),Z3489⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3934,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1025 u5 5),(R Z1742 u114 114),Z2703⟩,⟨⟨Z480,Z4008,Z480,Z480⟩,Z1204,(R u6 Z1918 6),Z2859⟩,⟨⟨(R u6 Z647 6),Z4077,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1414,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3304⟩,⟨⟨Z847,Z4154,Z847,Z847⟩,Z1541,Z2393,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,Z905,(R Z1586 u127 127),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 Z312 71),Z3957,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1089 70),Z1778,(R u50 Z2771 50)⟩,⟨⟨Z526,Z4030,Z526,Z526⟩,Z1327,(R u7 Z1977 7),Z2909⟩,⟨⟨(R Z709 u143 143),Z4099,(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1478 u125 125),Z2267,Z3355⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3902,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z949,Z1634,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z399 65),(R Z3978 u127 127),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1129 7),Z1832,Z2807⟩,⟨⟨Z564,(R Z4047 u127 127),Z564,Z564⟩,Z1379,Z2019,Z3098⟩,⟨⟨Z749,Z4117,Z749,Z749⟩,Z1505,(R u110 Z2359 110),Z3417⟩⟩,⟨⟨⟨Z190,Z3919,Z190,Z190⟩,Z990,(R u50 Z1696 50),Z2679⟩,⟨⟨Z453,Z3994,Z453,Z453⟩,Z1174,Z1884,Z2832⟩,⟨⟨Z609,Z4064,Z609,Z609⟩,Z1395,Z2063,(R u110 Z3198 110)⟩,⟨⟨Z789,Z4135,Z789,Z789⟩,Z1525,(R u110 Z2380 110),Z3500⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3938 u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1037,Z1746,Z2736⟩,⟨⟨Z487,Z4012,Z487,Z487⟩,Z1213,(R u70 Z1938 70),Z2875⟩,⟨⟨(R u70 Z664 70),Z4081,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1418,(R u123 Z2206 123),Z3308⟩,⟨⟨Z856,Z4158,Z856,Z856⟩,Z1552,Z2401,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,Z913,Z1601,Z2466⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3962,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1097 70),Z1786,Z2783⟩,⟨⟨Z532,Z4034,Z532,Z532⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u71 Z1993 71),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u71 Z721 71),Z4103,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1482,Z2272,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z954,Z1638,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z424,Z3982,Z424,Z424⟩,(R u71 Z1144 71),Z1841,Z2813⟩,⟨⟨Z569,Z4051,Z569,Z569⟩,Z1383,Z2033,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z758,Z4121,Z758,Z758⟩,Z1510,(R u110 Z2363 110),Z3427⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3924,(R u6 Z259 6),(R u6 Z259 6)⟩,Z998,Z1704,Z2690⟩,⟨⟨Z463,Z3998,Z463,Z463⟩,Z1186,Z1892,Z2838⟩,⟨⟨Z618,Z4068,Z618,Z618⟩,Z1406,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u61 Z3225 61)⟩,⟨⟨(R u1 Z795 1),(R Z4139 u127 127),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1533,Z2384,Z3545⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3944,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1045,Z1752,(R Z2750 u125 125)⟩,⟨⟨Z496,Z4016,Z496,Z496⟩,Z1286,(R u110 (R u70 Z1946 70) 110),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z673 70),Z4086,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1422,Z2250,(R Z3313 u127 127)⟩,⟨⟨Z866,Z4162,Z866,Z866⟩,Z1560,Z2410,Z3663⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,Z925,(R (R Z1613 u64 64) u160 160),(R u110 Z2473 110)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3969,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1103 70),Z1799,Z2794⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4038,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1365,(R u71 Z2000 71),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u71 Z729 71),Z4108,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,(R u110 Z2304 110),Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3911,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z975 u52 52) u148 148),(R u1 Z1647 1),(R u123 Z2625 123)⟩,⟨⟨Z433,Z3986,Z433,Z433⟩,(R u71 Z1152 71),Z1849,Z2818⟩,⟨⟨Z576,Z4055,Z576,Z576⟩,Z1387,Z2043,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z771,Z4126,Z771,Z771⟩,Z1514,(R u110 Z2368 110),Z3470⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3930,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1002,Z1715,(R Z2694 u114 114)⟩,⟨⟨Z472,Z4004,Z472,Z472⟩,Z1196,(R Z1902 u69 69),(R Z2853 u127 127)⟩,⟨⟨(R Z628 u69 69),Z4073,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1410,(R u110 Z2161 110),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R u65 Z824 65),Z4144,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1537,Z2388,Z3603⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3948,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1057,Z1760,(R u50 Z2754 50)⟩,⟨⟨Z506,Z4021,Z506,Z506⟩,(R (R Z1295 u58 58) u154 154),(R u110 (R u70 Z1951 70) 110),Z2892⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4090,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1427,Z2256,Z3318⟩,⟨⟨Z882,(R Z4166 u127 127),Z882,Z882⟩,Z1565,Z2419,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3810,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z899,(R Z1583 u127 127),Z2435⟩,⟨⟨(R u71 Z309 71),Z3954,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1076 6),Z1774,(R u50 Z2765 50)⟩,⟨⟨Z522,Z4027,Z522,Z522⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1971 7),Z2906⟩,⟨⟨(R u7 Z703 7),Z4096,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,Z2264,Z3351⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3898,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z933,Z1622,(R u50 Z2560 50)⟩,⟨⟨(R u1 Z370 1),Z3975,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1120 7),Z1828,(R Z2804 u114 114)⟩,⟨⟨Z558,Z4044,Z558,Z558⟩,Z1376,Z2011,(R u123 Z3087 123)⟩,⟨⟨Z743,Z4113,Z743,Z743⟩,Z1497,(R u110 Z2356 110),Z3412⟩⟩,⟨⟨⟨Z187,Z3916,Z187,Z187⟩,Z981,(R (R Z1687 u105 105) u113 113),(R u123 Z2640 123)⟩,⟨⟨Z443,Z3991,Z443,Z443⟩,Z1163,(R Z1876 u5 5),Z2824⟩,⟨⟨Z581,Z4061,Z581,Z581⟩,Z1392,Z2054,Z3158⟩,⟨⟨Z784,(R Z4131 u127 127),Z784,Z784⟩,Z1520,(R u110 Z2376 110),Z3491⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3935,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1032,(R Z1743 u114 114),(R (R Z2723 u49 49) u181 181)⟩,⟨⟨Z481,Z4009,Z481,Z481⟩,Z1207,(R u6 Z1921 6),Z2862⟩,⟨⟨(R u6 Z650 6),Z4078,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3305⟩,⟨⟨(R u50 Z849 50),Z4155,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1543,Z2394,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,Z907,Z1587,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 Z313 71),Z3958,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1091 70),Z1780,Z2777⟩,⟨⟨Z527,(R Z4031 u127 127),Z527,Z527⟩,Z1328,(R u7 Z1978 7),Z2910⟩,⟨⟨(R u71 Z714 71),Z4100,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1479 u89 89) u125 125),Z2268,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3904,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z950,Z1635,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z405 65),Z3979,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1130 7),Z1833,Z2808⟩,⟨⟨Z565,Z4048,Z565,Z565⟩,Z1380,Z2022,(R Z3104 u122 122)⟩,⟨⟨Z751,Z4118,Z751,Z751⟩,Z1506,(R u110 Z2360 110),Z3422⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3920,(R u6 Z255 6),(R u6 Z255 6)⟩,Z992,Z1698,Z2680⟩,⟨⟨Z457,Z3995,Z457,Z457⟩,Z1178,Z1886,Z2833⟩,⟨⟨Z612,Z4065,Z612,Z612⟩,Z1402,Z2117,(R u110 Z3200 110)⟩,⟨⟨Z790,Z4136,Z790,Z790⟩,Z1526,(R u110 Z2381 110),Z3501⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3940,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1039,Z1748,Z2742⟩,⟨⟨Z490,(R Z4013 u127 127),Z490,Z490⟩,Z1269,(R u110 (R u70 Z1940 70) 110),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z667 70),Z4082,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1419,(R u123 Z2213 123),Z3309⟩,⟨⟨(R u50 Z858 50),Z4159,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1553,Z2404,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3865,(R u65 Z32 65),(R u65 Z32 65)⟩,Z916,(R (R Z1609 u64 64) u160 160),Z2468⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3964,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1099 70),Z1795,Z2787⟩,⟨⟨Z538,Z4035,Z538,Z538⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u71 Z1994 71),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u71 Z723 71),Z4104,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1484,Z2273,Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z957,Z1639,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z425,Z3983,Z425,Z425⟩,(R u71 Z1146 71),Z1846,Z2814⟩,⟨⟨Z570,Z4052,Z570,Z570⟩,Z1384,Z2034,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z760,(R Z4122 u127 127),Z760,Z760⟩,Z1511,(R u110 Z2365 110),Z3441⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3927,(R u6 Z261 6),(R u6 Z261 6)⟩,Z999,(R u50 Z1705 50),Z2691⟩,⟨⟨Z466,Z3999,Z466,Z466⟩,Z1190,Z1895,Z2839⟩,⟨⟨Z622,Z4069,Z622,Z622⟩,Z1407,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u61 Z3226 61)⟩,⟨⟨(R u1 Z804 1),Z4141,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,Z2385,Z3546⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3945,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1048,Z1754,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z501,Z4017,Z501,Z501⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u70 Z1947 70),Z2886⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4087,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1423,Z2251,(R Z3314 u127 127)⟩,⟨⟨Z872,Z4163,Z872,Z872⟩,Z1561,Z2412,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3871,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z926,Z1614,(R u110 Z2475 110)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3970,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1105,(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2800 u114 114)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4039,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u123 Z1367 123),(R u71 Z2002 71),(R (R u123 Z3050 123) u127 127)⟩,⟨⟨(R u71 Z730 71),Z4109,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1492,(R u110 Z2306 110),Z3385⟩⟩,⟨⟨⟨Z161,Z3912,Z161,Z161⟩,(R (R Z976 u52 52) u148 148),(R (R (R Z1661 u41 41) u49 49) u161 161),(R u123 Z2628 123)⟩,⟨⟨Z434,Z3987,Z434,Z434⟩,(R u71 Z1153 71),Z1850,Z2819⟩,⟨⟨Z577,Z4057,Z577,Z577⟩,Z1388,Z2045,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z772,Z4127,Z772,Z772⟩,Z1516,(R u110 Z2369 110),Z3471⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3931,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1003,Z1720,(R Z2695 u114 114)⟩,⟨⟨Z474,Z4005,Z474,Z474⟩,Z1198,Z1905,(R Z2854 u127 127)⟩,⟨⟨(R Z630 u69 69),Z4074,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1411,(R (R Z2167 u105 105) u122 122),Z3301⟩,⟨⟨(R u65 Z830 65),Z4145,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1538,Z2389,Z3608⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3950,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1069 6),Z1763,(R u50 Z2758 50)⟩,⟨⟨Z507,Z4022,Z507,Z507⟩,(R Z1316 u89 89),Z1958,Z2893⟩,⟨⟨Z686,Z4091,Z686,Z686⟩,Z1428,Z2258,Z3319⟩,⟨⟨(R Z894 u114 114),(R Z4167 u127 127),(R Z894 u114 114),(R Z894 u114 114)⟩,Z1566,Z2421,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,Z900,(R Z1584 u127 127),Z2444⟩,⟨⟨(R u71 Z310 71),Z3955,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1077 6),Z1775,(R u50 Z2766 50)⟩,⟨⟨Z524,Z4028,Z524,Z524⟩,(R Z1321 u122 122),(R u7 Z1973 7),Z2907⟩,⟨⟨(R u7 Z704 7),Z4097,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1476 u89 89) u125 125),Z2265,Z3352⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3900,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z939,Z1623,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3976,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R u7 Z1122 7),Z1830,(R Z2805 u114 114)⟩,⟨⟨Z560,Z4045,Z560,Z560⟩,Z1377,Z2013,(R u123 Z3088 123)⟩,⟨⟨Z745,Z4114,Z745,Z745⟩,Z1500,(R u110 Z2357 110),Z3413⟩⟩,⟨⟨⟨Z188,Z3917,Z188,Z188⟩,Z982,Z1693,(R Z2643 u113 113)⟩,⟨⟨Z450,Z3992,Z450,Z450⟩,Z1168,Z1879,Z2829⟩,⟨⟨(R Z601 u5 5),(R Z4062 u127 127),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1393,Z2059,(R u61 Z3167 61)⟩,⟨⟨Z786,Z4132,Z786,Z786⟩,Z1522,(R u110 Z2377 110),Z3495⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3936,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1034,(R Z1744 u114 114),Z2729⟩,⟨⟨Z484,Z4010,Z484,Z484⟩,Z1210,(R u6 Z1924 6),Z2863⟩,⟨⟨(R (R Z656 u46 46) u142 142),Z4079,(R (R Z656 u46 46) u142 142),(R (R Z656 u46 46) u142 142)⟩,Z1416,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3306⟩,⟨⟨Z850,Z4156,Z850,Z850⟩,Z1544,Z2395,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,Z909,Z1590,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3959,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1093 70),Z1783,Z2781⟩,⟨⟨Z528,Z4032,Z528,Z528⟩,Z1339,(R u71 Z1988 71),Z2911⟩,⟨⟨(R u71 Z717 71),(R Z4101 u127 127),(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1480 u89 89) u125 125),Z2269,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3905,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z951,Z1636,Z2594⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3980,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1139 71),Z1837,Z2811⟩,⟨⟨Z566,Z4049,Z566,Z566⟩,Z1381,Z2025,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z752,Z4119,Z752,Z752⟩,Z1508,(R u110 Z2361 110),Z3424⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3921,(R u6 Z256 6),(R u6 Z256 6)⟩,Z994,(R u50 Z1699 50),Z2681⟩,⟨⟨Z459,Z3996,Z459,Z459⟩,Z1181,Z1889,Z2835⟩,⟨⟨Z613,Z4066,Z613,Z613⟩,Z1403,(R (R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58) u170 170),(R u110 Z3204 110)⟩,⟨⟨Z791,Z4137,Z791,Z791⟩,Z1528,Z2382,Z3505⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3941,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1041,Z1749,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z493,(R Z4014 u127 127),Z493,Z493⟩,Z1280,(R u70 Z1941 70),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4084,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1420,Z2214,Z3310⟩,⟨⟨(R u50 Z860 50),Z4160,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1555,Z2408,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,Z919,(R (R Z1610 u64 64) u160 160),Z2470⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3967,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1100 70),Z1797,Z2788⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4036,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1997 71),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u71 Z726 71),Z4105,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1485,Z2276,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3909,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z963,Z1640,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z428,Z3984,Z428,Z428⟩,(R u71 Z1148 71),Z1847,Z2815⟩,⟨⟨Z574,Z4053,Z574,Z574⟩,Z1385,Z2038,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z761,Z4123,Z761,Z761⟩,Z1512,(R u110 Z2366 110),Z3446⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3928,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1000,(R u50 Z1707 50),Z2692⟩,⟨⟨Z468,Z4000,Z468,Z468⟩,Z1191,(R Z1900 u69 69),Z2844⟩,⟨⟨Z625,Z4071,Z625,Z625⟩,Z1408,(R u110 Z2154 110),(R u61 Z3227 61)⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4142,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1535,Z2386,Z3550⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3946,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1051 u69 69),Z1757,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z503,Z4018,Z503,Z503⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u110 (R u70 Z1949 70) 110),Z2889⟩,⟨⟨(R u70 Z676 70),Z4088,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1424,Z2253,(R Z3315 u127 127)⟩,⟨⟨Z873,(R Z4164 u127 127),Z873,Z873⟩,Z1562,Z2413,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3872,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z928,Z1617,Z2479⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3971,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1110,(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2801 u114 114)⟩,⟨⟨Z554,Z4040,Z554,Z554⟩,(R u123 Z1368 123),(R u71 Z2003 71),Z3052⟩,⟨⟨(R u71 Z732 71),Z4110,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1493,(R u110 Z2311 110),Z3386⟩⟩,⟨⟨⟨Z162,Z3913,Z162,Z162⟩,(R (R Z977 u52 52) u148 148),(R u65 Z1670 65),Z2630⟩,⟨⟨Z437,Z3988,Z437,Z437⟩,(R u71 Z1155 71),Z1851,Z2820⟩,⟨⟨Z578,Z4058,Z578,Z578⟩,Z1389,Z2048,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z775,Z4128,Z775,Z775⟩,Z1517,(R u110 Z2371 110),Z3472⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3932,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1005,Z1721,(R Z2697 u114 114)⟩,⟨⟨Z477,Z4006,Z477,Z477⟩,Z1200,(R u6 Z1912 6),(R Z2857 u127 127)⟩,⟨⟨Z633,Z4075,Z633,Z633⟩,Z1412,Z2170,Z3302⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4146 u127 127),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1539,Z2390,Z3610⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3951,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1071 6),Z1768,(R u50 Z2759 50)⟩,⟨⟨Z510,Z4023,Z510,Z510⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1965 7),Z2896⟩,⟨⟨(R u7 Z691 7),Z4092,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u61 Z1432 61),Z2261,Z3320⟩,⟨(R Z895 u114 114),Z1571,(R Z2432 u127 127),Z3754⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
