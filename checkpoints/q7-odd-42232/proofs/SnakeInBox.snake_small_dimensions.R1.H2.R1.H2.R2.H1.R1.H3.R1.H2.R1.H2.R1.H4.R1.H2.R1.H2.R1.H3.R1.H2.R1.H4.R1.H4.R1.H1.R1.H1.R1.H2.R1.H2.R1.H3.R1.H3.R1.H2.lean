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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 102265856147496) (lf 286739) (lf 286739)) (lf 26940786663433) (lf 47833655337027) (lf 62129789599792)) (node (node (lf 927837191354318982) (lf 131954818023496) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 1941709) (lf 3260685)) (node (lf 101715631349909) (lf 66524816023577) (lf 122060489179290) (lf 3318163)) (node (lf 14966841503) (lf 35738356211743) (lf 7449976939) (lf 14228185172))) (node (node (node (lf 303109) (lf 116560312827956) (lf 303109) (lf 303109)) (lf 8560081976655523119240) (lf 40136872591368) (lf 1024091)) (node (node (lf 10403094675) (lf 983126) (lf 10403094675) (lf 10403094675)) (lf 91880723694654925561987088) (lf 14966972615) (lf 3277079)) (node (lf 50029725442067) (lf 104466222637226) (lf 16980287645) (lf 1089543)) (node (lf 123708011454621) (lf 292768064666533936) (lf 8389501035) (lf 16912539772))) (node (node (node (lf 79790579942186610048679940) (lf 835638) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129205167055019) (lf 8560262138234951729288) (lf 17248936127)) (node (node (lf 99516071190675) (lf 16912449638) (lf 99516071190675) (lf 99516071190675)) (lf 33538930286629) (lf 123709085556937) (lf 3227943)) (node (lf 981886983818403986) (lf 68723839311917) (lf 15101321375) (lf 14228168788)) (node (lf 29140078338083) (lf 9445602264933595545760) (lf 139104396091597) (lf 1187926))) (node (node (node (lf 1417373) (lf 109964048269376) (lf 1417373) (lf 1417373)) (lf 12684992683) (lf 1053955576194228418) (lf 1157563658807279808)) (node (lf 84023517438318590189256710) (lf 35737953558581) (lf 6308945990) (lf 3195205)) (node (lf 2214846491) (lf 106115557138605) (lf 7315431461) (lf 16912523388)) (node (lf 56627600613411) (lf 5167947843) (lf 13503516619794991923246) (lf 98966247473176)))) (node (node (node (node (lf 1335429) (lf 11274993704) (lf 1335429) (lf 1335429)) (lf 252227970163572744) (lf 47834057990211) (lf 141303419347177)) (node (node (lf 401425) (lf 119860995244116) (lf 401425) (lf 401425)) (lf 11745452199) (lf 7449747535) (lf 3211535)) (node (lf 101715631349897) (lf 101716973658265) (lf 15101288605) (lf 3211631)) (node (lf 53328528793625) (lf 106115691405487) (lf 131407546245323) (lf 14630838362))) (node (node (node (lf 1351813) (lf 12080431156) (lf 1351813) (lf 1351813)) (lf 1400875) (lf 110514274869385) (lf 745531)) (node (node (lf 29138736029715) (lf 128657491050586) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849709) (lf 1712209) (lf 3277083)) (node (lf 102815008792731) (lf 104466155389082) (lf 1135030265628426396) (lf 1187973)) (node (lf 8265006124671490523280) (lf 292766964886405152) (lf 7584194637) (lf 12080783412))) (node (node (node (lf 6198790635083801870468) (lf 16912449590) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053944579064430763) (lf 12175256455500821782594) (lf 1827007)) (node (node (lf 117110136316053) (lf 16107110512) (lf 117110136316053) (lf 117110136316053)) (lf 30789882642452) (lf 8855446076609772716176) (lf 3244331)) (node (lf 4093878293) (lf 95507501207548606221221916) (lf 1843297) (lf 14630821978)) (node (lf 3020234789) (lf 1597507) (lf 1080994218401956012) (lf 15033573472))) (node (node (node (lf 385055) (lf 123158187999296) (lf 385055) (lf 385055)) (lf 15906250925) (lf 5436448837) (lf 3219847)) (node (lf 86871553228934) (lf 35737953558569) (lf 123709622493385) (lf 3162439)) (node (lf 2080595991) (lf 139101174472861) (lf 7248314404) (lf 10201653272)) (node (lf 30239724199971) (lf 5704851525) (lf 16175194319) (lf 109961363914776)))) (node (node (node (node (lf 1597575) (lf 128654135607336) (lf 1597575) (lf 1597575)) (lf 128104447402121) (lf 98530627489893313900199942) (lf 132506789224625)) (node (node (lf 1450129) (lf 131955623329876) (lf 1450129) (lf 1450129)) (lf 16040452263) (lf 7449731143) (lf 3326223)) (node (lf 7969714099905612644488) (lf 105565532782744) (lf 16980336845) (lf 3252619)) (node (lf 53330676293661) (lf 12819325103) (lf 130857723322570) (lf 1106022))) (node (node (node (lf 188423) (lf 138550545711156) (lf 188423) (lf 188423)) (lf 96218878664867) (lf 114912455598217) (lf 8389492796)) (node (node (lf 46732801122323) (lf 15033221216) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766697) (lf 62127843418185) (lf 3277089)) (node (lf 120409073885339) (lf 35738222026781) (lf 53332690034719) (lf 12080685108)) (node (lf 23092294615075) (lf 106115691323553) (lf 8389501005) (lf 12483436602))) (node (node (node (lf 630829) (lf 12482953274) (lf 630829) (lf 630829)) (lf 3288703013) (lf 120410282221763) (lf 17249050817)) (node (lf 1237015) (lf 103366241058964) (lf 5704810516) (lf 3260721)) (node (lf 1286299) (lf 106115557187757) (lf 53332622835744) (lf 1089638)) (node (lf 95119098552483) (lf 13356277955) (lf 62129856929895) (lf 15704662122))) (node (node (node (lf 1433745) (lf 12885884992) (lf 1433745) (lf 1433745)) (lf 8707709976289488486564) (lf 13758980293) (lf 3350935)) (node (lf 18143619751945) (lf 66524279136281) (lf 123159866671304) (lf 3342663)) (node (lf 10805829787) (lf 9298023808194401632412) (lf 60480052314150) (lf 442375)) (node (lf 88858040197222780681601030) (lf 117111478853827) (lf 1080995317913600174) (lf 123155503644696)))) (node (node (node (node (lf 873787397950718084) (lf 12080037940) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521225897) (lf 113263053914246) (lf 9445818464107209818288)) (node (node (lf 1812111379) (lf 15033172054) (lf 1812111379) (lf 1812111379)) (lf 35737416622121) (lf 14966989007) (lf 3277077)) (node (lf 7969822190145161560200) (lf 279256166205571098) (lf 15101239453) (lf 3219847)) (node (lf 106113677910169) (lf 35738356260913) (lf 130857655943338) (lf 16107233392))) (node (node (node (lf 1237127) (lf 14227767350) (lf 1237127) (lf 1237127)) (lf 129204227498147) (lf 119311039013001) (lf 140754468831420)) (node (node (lf 46732801187861) (lf 138553498501216) (lf 46732801187861) (lf 46732801187861)) (lf 8855234388183685070992) (lf 101553901283135817486237712) (lf 3309861)) (node (lf 120409073868947) (lf 68723570860085) (lf 52232909938719) (lf 12483338298)) (node (lf 93469629776035) (lf 141300197728433) (lf 132507057873101) (lf 13422960712))) (node (node (node (lf 1679505) (lf 128655343566906) (lf 1679505) (lf 1679505)) (lf 7315234853) (lf 129206509461699) (lf 141304224686305)) (node (lf 47830836371475) (lf 34088619008022) (lf 119311307415701) (lf 3211583)) (node (lf 12684861589) (lf 103916399665309) (lf 15101321377) (lf 16107217008)) (node (lf 774711505958748292) (lf 1613893) (lf 62129856897071) (lf 1187960))) (node (node (node (lf 1695879) (lf 119860189937736) (lf 1695879) (lf 1695879)) (lf 4228259887) (lf 1712333) (lf 3260681)) (node (lf 88520954929301) (lf 66524279119913) (lf 51683154018330) (lf 3178833)) (node (lf 12819095707) (lf 35738356244535) (lf 16108036296) (lf 12885426183)) (node (lf 95668720124038) (lf 954873085387358340) (lf 62129856716849) (lf 10201530392))))) (node (node (node (node (node (lf 548883) (lf 105564391079976) (lf 548883) (lf 548883)) (lf 252227970163589156) (lf 47834058006599) (lf 62129655382064)) (node (node (lf 1187857) (lf 13422755912) (lf 1187857) (lf 1187857)) (lf 11879702699) (lf 1695823) (lf 3293453)) (node (lf 119307817394325) (lf 66524279021593) (lf 15101288661) (lf 3342687)) (node (lf 8191210140627843104918) (lf 34638576148527) (lf 7449960523) (lf 704519))) (node (node (node (lf 565253) (lf 12080300084) (lf 565253) (lf 565253)) (lf 8560118005452542083208) (lf 43985364631560) (lf 1024059)) (node (node (lf 10403111059) (lf 16912449622) (lf 10403111059) (lf 10403111059)) (lf 91882494582086001678942224) (lf 16040714439) (lf 3162395)) (node (lf 10404224882845128286226) (lf 104466222637210) (lf 1008926177527169180) (lf 1106053)) (node (lf 123708011454617) (lf 292768064666533920) (lf 7315742797) (lf 10201735192))) (node (node (node (lf 79791760533807327459983364) (lf 15704342582) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167022243) (lf 8560262142083443769480) (lf 17248805055)) (node (node (lf 117108257235091) (lf 131957099724906) (lf 117108257235091) (lf 117108257235091)) (lf 33538661720085) (lf 132506252353737) (lf 3309863)) (node (lf 1286173) (lf 68723839311901) (lf 14967070927) (lf 704517)) (node (lf 3020202019) (lf 9445602264933595480224) (lf 139104396091565) (lf 14630469649))) (node (node (node (lf 1679517) (lf 116561118134336) (lf 1679517) (lf 1679517)) (lf 15906218155) (lf 1053962173263995074) (lf 3162371)) (node (lf 87421443301523) (lf 31339772813353) (lf 6308945942) (lf 3227973)) (node (lf 2214846487) (lf 106115557138589) (lf 884804) (lf 1187847)) (node (lf 30239724216359) (lf 5704818755) (lf 16175194347) (lf 10200989720)))) (node (node (node (node (lf 1597573) (lf 119858042454056) (lf 1597573) (lf 1597573)) (lf 128104447402149) (lf 56630151012419) (lf 132507057856689)) (node (node (lf 663569) (lf 123159530176596) (lf 663569) (lf 663569)) (lf 12819226795) (lf 5302214727) (lf 3244303)) (node (lf 119309428072601) (lf 106115288604825) (lf 14698586317) (lf 3285391)) (node (lf 53330676293663) (lf 12953575611) (lf 131407546245291) (lf 15033171975))) (node (node (node (lf 1613957) (lf 128654940913716) (lf 1613957) (lf 1613957)) (lf 10994520702001000833058) (lf 128107132035271) (lf 1702428835981246522)) (node (node (lf 46730922074131) (lf 131956025983066) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783081) (lf 53331750412361) (lf 3178785)) (node (lf 120407194837147) (lf 1548349) (lf 1826911) (lf 10201636888)) (node (lf 1335331) (lf 106115691421881) (lf 7584194605) (lf 442385))) (node (node (node (lf 7379382255801213173892) (lf 105565599039546) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1417261) (lf 12175328513094859710530) (lf 140753462083774)) (node (node (lf 6641530511650192507012) (lf 138554572243056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103366442524836) (lf 1744981) (lf 3309867)) (node (lf 10805813403) (lf 95509714830349899919622172) (lf 53332689952801) (lf 15033171973)) (node (lf 3557105701) (lf 4765294659) (lf 1135037413930401964) (lf 835601))) (node (node (node (lf 647215) (lf 12885737536) (lf 647215) (lf 647215)) (lf 12684992677) (lf 7315529805) (lf 3227907)) (node (lf 1253401) (lf 35737953558553) (lf 123709622493337) (lf 3211591)) (node (lf 4228112407) (lf 139100905971885) (lf 61029808136231) (lf 11275395112)) (node (lf 56628003266595) (lf 5704884293) (lf 16175194287) (lf 116558433779736)))) (node (node (node (node (lf 1335443) (lf 131952670539816) (lf 1335443) (lf 1335443)) (lf 128104984289445) (lf 98531217785703672605851654) (lf 9445818464107210014928)) (node (node (lf 1712273) (lf 14228062292) (lf 1712273) (lf 1712273)) (lf 16040583343) (lf 7449862223) (lf 3178773)) (node (lf 7969822190145161576596) (lf 1531963) (lf 16980336797) (lf 3162491)) (node (lf 53330676293657) (lf 12819325087) (lf 130857723322538) (lf 15704342535))) (node (node (node (lf 319495) (lf 12482723894) (lf 319495) (lf 319495)) (lf 102816082665643) (lf 128107668906181) (lf 17249050861)) (node (node (lf 29139004497941) (lf 128657893703776) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833321) (lf 62128917192781) (lf 3178789)) (node (lf 102815008776339) (lf 68723839311931) (lf 53332690001999) (lf 442373)) (node (lf 11208532131) (lf 141300197744817) (lf 8389500973) (lf 12885426193))) (node (node (node (lf 9887797121271134814212) (lf 119859250413626) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094042157) (lf 129206375243971) (lf 17248952545)) (node (lf 30238650343447) (lf 846777897163456660) (lf 5704810516) (lf 3309873)) (node (lf 10805813397) (lf 106115557187741) (lf 53332622835744) (lf 15704342533)) (node (lf 99517145063587) (lf 13624713411) (lf 62129856929871) (lf 16107044881))) (node (node (node (lf 1695889) (lf 138551351017536) (lf 1695889) (lf 1695889)) (lf 1433647) (lf 1679563) (lf 3178761)) (node (lf 252219172996694036) (lf 35737953542185) (lf 123159866671256) (lf 3162443)) (node (lf 10805829783) (lf 9298010295745849426076) (lf 6912786470) (lf 1105974)) (node (lf 88859811084653856798556166) (lf 117111747289283) (lf 1974385) (lf 10201382936)))) (node (node (node (node (lf 1089541) (lf 102266661453876) (lf 1089541) (lf 1089541)) (lf 128105521160329) (lf 1646665) (lf 9445818464106941382832)) (node (node (lf 1812127763) (lf 835670) (lf 1812127763) (lf 1812127763)) (lf 62126769446959) (lf 13893198023) (lf 3326229)) (node (lf 1269787) (lf 105016045559963) (lf 16980385997) (lf 3277179)) (node (lf 123705863954585) (lf 35738356260897) (lf 1941613) (lf 983047))) (node (node (node (lf 1368199) (lf 704566) (lf 1368199) (lf 1368199)) (lf 129205167038635) (lf 8560262142083443769540) (lf 2105583)) (node (node (lf 83417800140907063963435012) (lf 15704342630) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8855301943827497320592) (lf 114912858317001) (lf 3326245)) (node (lf 837756402579759250) (lf 35738221977645) (lf 12913153249393756454942) (lf 12885991488)) (node (lf 1351717) (lf 141300197630113) (lf 132507057873069) (lf 14227767313))) (node (node (node (lf 1286277) (lf 131953878499386) (lf 1286277) (lf 1286277)) (lf 7315365933) (lf 129207314800843) (lf 141304224686273)) (node (lf 47832446984211) (lf 30790016876566) (lf 14295802005) (lf 3277119)) (node (lf 1286293) (lf 139100906021045) (lf 123710025113761) (lf 983045)) (node (lf 810742502000967812) (lf 46734143692867) (lf 61030076833871) (lf 16912449553))) (node (node (node (lf 1433759) (lf 123158724870216) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 15906513101) (lf 3178765)) (node (lf 119307280507029) (lf 66524279119897) (lf 14967070923) (lf 3211601)) (node (lf 14966579355) (lf 35738356244527) (lf 16108036264) (lf 12886007872)) (node (lf 1384489) (lf 954875284410613892) (lf 62129722499121) (lf 138548666662936))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109962437656616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 252224121671548936) (lf 56630151028807) (lf 141303419363561)) (node (node (lf 139273) (lf 138551887888456) (lf 139273) (lf 139273)) (lf 11879702695) (lf 5436465223) (lf 3326221)) (node (lf 119307280490633) (lf 106115288703145) (lf 15101288653) (lf 3342701)) (node (lf 1318945) (lf 34638576148511) (lf 7449960491) (lf 1106006))) (node (node (node (lf 1122437) (lf 119858847760436) (lf 1122437) (lf 1122437)) (lf 8560118009301034123400) (lf 43985364615176) (lf 876635)) (node (node (lf 84672462880915) (lf 123159932829786) (lf 84672462880915) (lf 84672462880915)) (lf 97318524526761) (lf 16040845519) (lf 3195163)) (node (lf 10404368998033204142098) (lf 855787295844155546) (lf 1135030266031079580) (lf 1187845)) (node (lf 8264866511433774596240) (lf 292768064666468384) (lf 7315742765) (lf 11275477032))) (node (node (node (lf 79791760605864921497911300) (lf 16107044918) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 837765199746654370) (lf 8560262142083443753096) (lf 1958111)) (node (node (lf 117110136283283) (lf 15704457322) (lf 117110136283283) (lf 117110136283283)) (lf 32989107363876) (lf 8265082710607389065360) (lf 3162411)) (node (lf 2214830107) (lf 68723570810925) (lf 14967070879) (lf 1089622)) (node (lf 3557072931) (lf 9445602264933327044768) (lf 1135039063399416012) (lf 14630920282))) (node (node (node (lf 1679533) (lf 12885606464) (lf 1679533) (lf 1679533)) (lf 11879686309) (lf 1679437) (lf 3187075)) (node (lf 83573018345606) (lf 31339772813337) (lf 5839044630) (lf 3293509)) (node (lf 4228128799) (lf 139101174472885) (lf 884772) (lf 1105937)) (node (lf 56628003282983) (lf 46734412161093) (lf 132507192090831) (lf 102264782405656)))) (node (node (node (node (lf 1204359) (lf 123156577386536) (lf 1204359) (lf 1204359)) (lf 101716168335497) (lf 56630687883331) (lf 141303419314385)) (node (node (lf 1187977) (lf 14227914836) (lf 1187977) (lf 1187977)) (lf 16040452267) (lf 6375989323) (lf 3260687)) (node (lf 119309428007049) (lf 105565532881064) (lf 16980336853) (lf 3309935)) (node (lf 35736342732825) (lf 12953575599) (lf 130307900137643) (lf 15033491552))) (node (node (node (lf 1105927) (lf 131953475846196) (lf 1105927) (lf 1105927)) (lf 10994736874783114616866) (lf 119310502125705) (lf 2072701)) (node (node (lf 29139004465171) (lf 14630715482) (lf 29139004465171) (lf 29139004465171)) (lf 132503030849705) (lf 62128917192783) (lf 3211553)) (node (lf 102814874558611) (lf 35738222026805) (lf 53332690034775) (lf 11275378728)) (node (lf 2617548835) (lf 106115691421873) (lf 68727060930637) (lf 1187894))) (node (node (node (lf 7379454313395251101828) (lf 109963645616186) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288703019) (lf 12175328519692063703115) (lf 17249050865)) (node (node (lf 7822122132367603810436) (lf 16912449656) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103366442524820) (lf 696388) (lf 3178801)) (node (lf 10537361557) (lf 95509714816837451367415836) (lf 6510329936) (lf 15033475168)) (node (lf 3557138469) (lf 5033730115) (lf 1135039063399170220) (lf 1187942))) (node (node (node (lf 9961593105864873607174) (lf 128655746220096) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218149) (lf 7315497029) (lf 3252619)) (node (lf 18143619768341) (lf 66524816023607) (lf 119311307448473) (lf 3227975)) (node (lf 6375596055) (lf 139100905971869) (lf 7382818886) (lf 12080021511)) (node (lf 56628540137507) (lf 97926090784102505085681668) (lf 16040943823) (lf 10201251864)))) (node (node (node (node (lf 1597587) (lf 11275272232) (lf 1597587) (lf 1597587)) (lf 128105521160357) (lf 113812943986883) (lf 9445818464107210014896)) (node (node (lf 1204243) (lf 138552693194836) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 14027448523) (lf 3195157)) (node (lf 7969822186296669536392) (lf 4228358203) (lf 15101239501) (lf 3187075)) (node (lf 87045020344130017658339344) (lf 864796144299262110) (lf 1071986469458493610) (lf 15704580202))) (node (node (node (lf 581639) (lf 12885426230) (lf 581639) (lf 581639)) (lf 129204361732267) (lf 128106595131529) (lf 17249050813)) (node (node (lf 46731190542357) (lf 131956428636256) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607917) (lf 62128917192777) (lf 3195173)) (node (lf 120407194820755) (lf 33539064504365) (lf 53332690001951) (lf 1089590)) (node (lf 11476967587) (lf 141300197728441) (lf 110016824881924623630434348) (lf 12886089792))) (node (node (node (lf 1286289) (lf 123157785346106) (lf 1286289) (lf 1286289)) (lf 7315267629) (lf 129207314784459) (lf 17248952513)) (node (lf 47830836387863) (lf 34638307581975) (lf 14564368581) (lf 3326257)) (node (lf 12684894365) (lf 139101174472891) (lf 6510215200) (lf 15704563818)) (node (lf 99517413499043) (lf 13624729795) (lf 62129856929839) (lf 16107315312))) (node (node (node (lf 1302663) (lf 116561655005256) (lf 1302663) (lf 1302663)) (lf 3288719403) (lf 15906480331) (lf 3211529)) (node (lf 252215324504653832) (lf 35737953542169) (lf 123159866572952) (lf 3195211)) (node (lf 12819112095) (lf 9298023808193998979228) (lf 60480052314150) (lf 12482723847)) (node (lf 96218610196643) (lf 117111747322053) (lf 62129856946257) (lf 128653061865496)))) (node (node (node (node (lf 73733) (lf 105565196386356) (lf 73733) (lf 73733)) (lf 6789194545579406164104) (lf 44535120453701) (lf 9445818463007429755056)) (node (node (lf 14295127719955) (lf 15704342614) (lf 14295127719955) (lf 14295127719955)) (lf 62126769446957) (lf 14966972619) (lf 3211543)) (node (lf 32437673631771) (lf 103916399583387) (lf 16980385949) (lf 3309947)) (node (lf 123708011454623) (lf 35738356162593) (lf 7584194667) (lf 1106040))) (node (node (node (lf 1630343) (lf 14630469686) (lf 1630343) (lf 1630343)) (lf 102816082649251) (lf 7969930299079227113608) (lf 2105567)) (node (node (lf 83418980732527781374738436) (lf 16107044966) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8855301943827497287824) (lf 132505178595529) (lf 3162407)) (node (lf 981871590655615122) (lf 35738221977629) (lf 15101321435) (lf 13422862408)) (node (lf 29139809902627) (lf 7121298999747529801888) (lf 139104127639757) (lf 14228267092))) (node (node (node (lf 1417349) (lf 12483231802) (lf 1417349) (lf 1417349)) (lf 11879686315) (lf 129207314768067) (lf 141304224555201)) (node (lf 47832447049751) (lf 279253966913847318) (lf 118761551593620) (lf 3350935)) (node (lf 1548445) (lf 139100906021037) (lf 17248821465) (lf 1089656)) (node (lf 1368103) (lf 4899512387) (lf 61030076833839) (lf 16912621692))) (node (node (node (lf 1695903) (lf 13422608456) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 1679557) (lf 3195149)) (node (lf 119307817394327) (lf 35737953443865) (lf 14967070875) (lf 3260753)) (node (lf 12819095703) (lf 35738356244511) (lf 15638003880) (lf 13422878792)) (node (lf 26940786663461) (lf 954875284611965060) (lf 62129789829200) (lf 98967321215016))))) (node (node (node (node (node (lf 1204357) (lf 116559507521576) (lf 1204357) (lf 1204357)) (lf 252227970163589128) (lf 56630687899719) (lf 132507192074417)) (node (node (lf 270353) (lf 14227783764) (lf 270353) (lf 270353)) (lf 12819243183) (lf 6376005711) (lf 3162383)) (node (lf 119309428007061) (lf 106115288703129) (lf 16980386011) (lf 3162479)) (node (lf 35736342749209) (lf 11732417495893935505438) (lf 495455339819909162) (lf 14630469639))) (node (node (node (lf 1220741) (lf 123157382692916) (lf 1220741) (lf 1220741)) (lf 8560118009301034107016) (lf 128106595147973) (lf 876603)) (node (node (lf 1220629) (lf 14630568026) (lf 1220629) (lf 1220629)) (lf 106114751783085) (lf 8781650092566125297862) (lf 3244315)) (node (lf 10404369013426501156891) (lf 103366643761306) (lf 1135026967093543068) (lf 1089553)) (node (lf 8265006124671624773776) (lf 292768064398032928) (lf 8389533805) (lf 12080021521))) (node (node (node (lf 110512261243017) (lf 983094) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 1663051) (lf 1958079)) (node (node (lf 99516339658901) (lf 138554169589866) (lf 99516339658901) (lf 99516339658901)) (lf 32989107363860) (lf 8855446076609906966672) (lf 3195179)) (node (lf 2214830101) (lf 68723570810909) (lf 1008928926708908190) (lf 14630469637)) (node (lf 29140078370853) (lf 9445602263833815416992) (lf 1135039063399415980) (lf 15033171985))) (node (node (node (lf 918828892453732484) (lf 119859653066816) (lf 918828892453732484) (lf 918828892453732484)) (lf 12685025453) (lf 5167996997) (lf 3195139)) (node (lf 86871620378758) (lf 66524279136309) (lf 51682885550102) (lf 3342661)) (node (lf 6375612447) (lf 139101174472877) (lf 557092) (lf 1187975)) (node (lf 56628540153895) (lf 5167980613) (lf 132507192090799) (lf 105563317338136)))) (node (node (node (node (lf 1335431) (lf 11275124776) (lf 1335431) (lf 1335431)) (lf 128105521160359) (lf 56630687948871) (lf 141303419314353)) (node (node (lf 1319057) (lf 128657088397396) (lf 1319057) (lf 1319057)) (lf 12819226791) (lf 6375989319) (lf 3293455)) (node (lf 6789122479188201341064) (lf 105565532881048) (lf 14698586269) (lf 3342703)) (node (lf 53328528777241) (lf 12953575583) (lf 131407411765419) (lf 835591))) (node (node (node (lf 73735) (lf 12080578612) (lf 73735) (lf 73735)) (lf 10994736881380318609451) (lf 128107132035269) (lf 8389500989)) (node (node (lf 46731190509587) (lf 138553095848026) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607919) (lf 53331750395977) (lf 3244321)) (node (lf 120407060603027) (lf 35738222026797) (lf 53332690034767) (lf 12080021509)) (node (lf 2885984291) (lf 141300197744825) (lf 68727060930605) (lf 12482723857))) (node (node (node (lf 368669) (lf 116560715481146) (lf 368669) (lf 368669)) (lf 3020251173) (lf 129206509478091) (lf 17249050849)) (node (lf 7822230220957683957892) (lf 101167217803412) (lf 696340) (lf 3211569)) (node (lf 12684861595) (lf 106115557187765) (lf 6510329888) (lf 835589)) (node (lf 88253503491431971867082756) (lf 40686628405315) (lf 1957999) (lf 15704342545))) (node (node (node (lf 1302673) (lf 131954281152576) (lf 1302673) (lf 1302673)) (lf 15906349229) (lf 14027432139) (lf 3260675)) (node (lf 18143619768329) (lf 66524279136297) (lf 123709622395033) (lf 3293511)) (node (lf 6375858207) (lf 7084401006900703232156) (lf 7382818854) (lf 12080701492)) (node (lf 56628540203047) (lf 112713432342723) (lf 16040943791) (lf 119856968712216)))) (node (node (node (node (lf 1597603) (lf 138549740404776) (lf 1597603) (lf 1597603)) (lf 101716705222793) (lf 109964519030918) (lf 8892402629997261095088)) (node (node (lf 1543675923) (lf 14630469718) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 14027448519) (lf 3227925)) (node (lf 7969822190145161576584) (lf 4228341803) (lf 16980386005) (lf 3195259)) (node (lf 87046200935750735069642768) (lf 1581121) (lf 129758144315562) (lf 16107044871))) (node (node (node (lf 1122439) (lf 13422362678) (lf 1122439) (lf 1122439)) (lf 102815948431523) (lf 128107668971721) (lf 16980484285)) (node (node (lf 46732801155093) (lf 15033368672) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607913) (lf 101553310987325458780586000) (lf 3227941)) (node (lf 120409073901723) (lf 33539064504349) (lf 52232909938767) (lf 12482723845)) (node (lf 11476983971) (lf 106115557105825) (lf 139104396091627) (lf 13422362641))) (node (node (node (lf 1417361) (lf 12483084346) (lf 1417361) (lf 1417361)) (lf 4094009381) (lf 120410416439491) (lf 17248821441)) (node (lf 47832447000599) (lf 34088619008038) (lf 14564368533) (lf 3277117)) (node (lf 1319069) (lf 103916399665325) (lf 15101321433) (lf 16107044869)) (node (lf 99517413531813) (lf 111063963566275) (lf 62129856897103) (lf 983057))) (node (node (node (lf 1433735) (lf 13422477384) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 14027432133) (lf 3227913)) (node (lf 252219172996694024) (lf 66524816023605) (lf 1794139) (lf 3342667)) (node (lf 10671579287) (lf 1564735) (lf 132506789159081) (lf 12483354682)) (node (lf 95668787273862) (lf 918844288368394372) (lf 62129856946225) (lf 131951596797976)))) (node (node (node (node (lf 172037) (lf 109963242962996) (lf 172037) (lf 172037)) (lf 8560118009301034123428) (lf 43985364631620) (lf 1024107)) (node (node (lf 10134659219) (lf 16107044950) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 16040714443) (lf 3227927)) (node (lf 32437539397651) (lf 105015911211163) (lf 16980287693) (lf 1105925)) (node (lf 106113677893785) (lf 35738221944865) (lf 68727060930667) (lf 16912449543))) (node (node (node (lf 1122313) (lf 15033172022) (lf 1122313) (lf 1122313)) (lf 129204361715875) (lf 8560226109437932765320) (lf 2105535)) (node (node (lf 86321931657363) (lf 983142) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 132506252353743) (lf 3211559)) (node (lf 981886983952629915) (lf 68723839311925) (lf 15101321423) (lf 14227767301)) (node (lf 2751766563) (lf 9445602264933595545776) (lf 139104127639725) (lf 704529))) (node (node (node (lf 1679493) (lf 138550948364346) (lf 1679493) (lf 1679493)) (lf 11611234469) (lf 981897982156300482) (lf 141303419248833)) (node (lf 84022336846697872777953286) (lf 1515577) (lf 52232641372183) (lf 3178821)) (node (lf 1302559) (lf 139100906021021) (lf 9445746397715736690848) (lf 16912449541)) (node (lf 30239321546787) (lf 46734412128323) (lf 13503521126143666798638) (lf 92369177608216))) (node (node (node (lf 1695919) (lf 128656283091016) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 15906480325) (lf 3244301)) (node (lf 101715094462601) (lf 66524816023593) (lf 14698504347) (lf 3342673)) (node (lf 14966579351) (lf 35738356211759) (lf 1925227) (lf 14227767303)) (node (lf 22542605918217) (lf 1630279) (lf 62129789829168) (lf 11274731560))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233e17382ed1039 0x233c41a82f71031 0x234e16f82cb11a3 0x20d446ac2ff0ffd) (w 0x236617b883491af 0x164246dc0c909b9 0x18a442a48dd87a6 0x2386344806c91bf)) (q (w 0x1b433387190d11 0x7b40f788e3800a 0x105422b83d691cb 0xffc2b688b091cf) (w 0x23a62fe84a9094e 0x19a475c34f0645 0xc82476c5bf0b7a 0x6ec2b248ef84c6))) (q (q (w 0x23ce38a867a91e3 0x1447ac0530cc6 0x23e622e859691ef 0x15ba47dc6630009) (w 0x23b445c48fd8ba2 0x2406334867c91ff 0x2416344890380a6 0x17bc483c5ed0101)) (q (w 0x2042f785929213 0x6e2485c7c90f1a 0x15bc16281dd0376 0x173c45888b705ee) (w 0x242c09980190b26 0x19c4138453089e 0xd541ae835b10d2 0x1e343a6832b029e)))) (q (q (q (w 0x188445c85970f92 0xa4c483490b914a 0x241e0bc87c90f1a 0x1e3422c83910101) (w 0x54409e490d8f92 0x9b414781b8921f 0x4c422d80670102 0x11d44868019121e)) (q (w 0x5e448385930b32 0x1d343c687c90642 0x22e44768592921b 0x22941908621120e) (w 0x1d344868139025a 0x188447f49078f92 0x1f243a688a51216 0x19a47fc907029e))) (q (q (w 0x164c2cc826f08ea 0x23fc09b890908eb 0x1e343a68907029e 0xd7403348ff8f92) (w 0x229431088b906be 0x1f243a6845d08a6 0x242e1af88ec920f 0x243647f83930651)) (q (w 0x204487c3910651 0x22e431088a508b6 0x164c47f874d1216 0x1f2448689090b32) (w 0x23fe47f83270f1a 0x23d600281cd11e9 0x19a405886670009 0x1b428f86891116))))) (q (q (q (q (w 0x103c20681ef02be 0x164444c883f1212 0x1d2c2b7856d035a 0x1f243c687c70f16) (w 0x1d2c2e785908e97 0xbdc19582c5058e 0x21a441388b1116e 0xd541ad890b00ce)) (q (w 0x8ec3e4874d06be 0x150c040474b91fe 0x2294280878b8a8a 0xc743a588b90c42) (w 0x23fc12087c90f1a 0x144428980668e97 0x243632483229217 0xe4c19149118e96))) (q (q (w 0x1e343e4874b1212 0xf5a48ac5911227 0x29443d8019082a 0x133406883d907d2) (w 0x21a445b82ed05b2 0xe4c1c58081107e 0x56c325888b06ee 0x245447686330a42)) (q (w 0x22e412082430e9a 0x244428088a50c42 0x244c3c687c911fe 0x54447685909223) (w 0x18e2489c7c90e9a 0x23b448989158c76 0x1d2c3e4874d02a2 0x12042c8474b9222)))) (q (q (q (w 0x4c448480671227 0x22e431088a5026e 0x1f243c6874d0e96 0x1d2e48888ff0476) (w 0x1332484c1e705ad 0x35c16c491187d2 0x18e431f8322922f 0xe4c0ae83229233)) (q (w 0x6404080670272 0x229422e845b08aa 0x1f243c6874d0c42 0x23fc12082430476) (w 0x54448c491b8e96 0x1f243a6847300ce 0x23fc3a5858d0476 0x1b248ec91b1172))) (q (q (w 0x38c3f8491f86fe 0xb1c05380b7014a 0x113c04088b705ee 0x644348067104e) (w 0xc741aa835f06b6 0x1d3448e832b120e 0x90c11d87c90f1a 0x22e447f874b0482)) (q (w 0x148403349079236 0x8ec3e4874d08e6 0x246c45c874b11fe 0x1d2c483888a8e97) (w 0x23fe05384ce8e97 0x13fc19382631231 0x1d34289806706ba 0x189445285110f92)))))) (q (q (q (q (q (w 0x1d2c459861f1172 0x246618f8500920f 0x246e06e80db11c9 0x170c45a85d111d1) (w 0x18fc45886390b36 0xe44040878b0c8e 0x19c1ae878d0726 0x14443e4874d0a26)) (q (w 0x187c45c8625114a 0x1e2e483874b1166 0x13341ff83d907ad 0x22c42e8856d11d3) (w 0x18e432688b51116 0x98c11b81390032 0x241c3c583210646 0x19c1ae850d0f1a))) (q (q (w 0x14443e4874d0a26 0x187c45c8625114a 0xc923a5c74b1166 0x79c2b7478b8466) (w 0x11741218018920f 0x24860dd82d0923b 0x159a491c2430b31 0x11f4033492587d2)) (q (w 0x24a617182c8924f 0x18e2495c3390589 0xd941e3492d86ca 0x14dc20784e0925f) (w 0x1bb638886ec9263 0x124c2b649338d16 0x24de20784e1126b 0x24e6010801f0591)))) (q (q (q (w 0x1c44360493b8e5e 0x8c01085668d83 0x24fe202856c927b 0xf1a4a0c36700cd) (w 0xe2c4754943856e 0x8c00f84d0928b 0x17a425f8618928f 0x252e1ad83229293)) (q (w 0x15924a6c2b70789 0x1c64352494f8b4e 0x1a8e38a86a28d4b 0x15b24a8c5c300cd) (w 0xa3c040495387fe 0x25562038572851f 0x154a4a8c5c112a1 0x17e42a949578a56))) (q (q (w 0x19c43484959874e 0x1a46381867180da 0x250a381c34f0595 0xc144a64943860a) (w 0x256e26d82d0929b 0x1b6a4aec4070ad9 0x7e24afc68d0e16 0x14b42a749618512)) (q (w 0x25964a3873e92c7 0xb324b3c2e71271 0x68c08b496986ca 0x12f430d496b8616) (w 0xd9c485496d8bd2 0x170c485496f8c72 0x172c30e497192de 0x25ce02b80590126))))) (q (q (q (q (w 0x172a4bac47d07f5 0x25de24080670a3a 0x25024bcc47308bd 0x14844a8494186d2) (w 0x147c4a0497b8c72 0xfea4bec65b12f6 0x1bca4bfc3d308e2 0xfa42b146f38e2a)) (q (w 0x260e05b82c69303 0x13824c2c61f0fa1 0x199447d4987880e 0x262605b84ce91f7) (w 0x1f724c5c38b0785 0x72c492498d8c3e 0x264633d8052931f 0x26024c9c6270f61))) (q (q (w 0xcb416249958b3a 0xffc2b8499785ee 0x88421f85cf03ba 0x24404685770c36) (w 0x101c3e045718126 0x1f024cdc56d1333 0x1c9404182d91236 0xb424cec7ad0ec6)) (q (w 0xddc4ce499f89ae 0x1f0448d84e6933b 0x1c94041864b0a56 0x15ac2ed85cf0ec6) (w 0x26762ed87ad133a 0x15ca4d0c32d0745 0xf744cd899d1332 0x6ec1ec85710f72)))) (q (q (q (w 0x24bc3d445718fa2 0x1eb417682e70f6a 0x15c2e786190b96 0x24c048808f00b2) (w 0x8740ee856f05be 0x158c3ec857105be 0x15c60dd8091011a 0x1ef24ccc0b709a1)) (q (w 0x2cc163499b899a 0x143431287c4933b 0xb9c3d6499b9336 0x15844cd87dc9347) (w 0x15c63e885710b42 0x1f442b8864d1319 0x263606e82d88ae3 0xa84208899b8702))) (q (q (w 0x1b3c375806d03e2 0x1d8c04186890d7e 0x2bc26749a584ee 0x1b84002805307da) (w 0x269433486670cfa 0x1074242821d05be 0x17fc0ee83cb08d2 0x20c2b7856d0bfa)) (q (w 0x1d8c3928091011a 0x12d42fe49a583f6 0x6b412889a4934f 0x6ec2b1856f0bfe) (w 0x15c43ea859d0ba2 0x35c16d45718fa2 0x95c12883a8934b 0x26ae06b84e49353))))))) (q (q (q (q (q (q (w 0x23ce02988f30d79 0x1b24d6c2f105b5 0x26be0c88905920a 0x1afc4d8c7190ccd) (w 0x64c2aa49b3800a 0x158a4dbc4b5136b 0x15c43e649b98b3a 0x264e1ad89928ae3)) (q (w 0x2d447b49bb8fba 0x1d8c39280830156 0x264e4c982d0937b 0x26f61f189bd099d) (w 0x168c4dfc3eb0ac5 0x27061bc82d88b47 0x1ee24e1c1e70ae5 0x41c4c949c59222))) (q (q (w 0x1ea430f89ba9327 0x15c43d289bb8396 0x26f426649c78fa2 0x1f744c987a30b46) (w 0x1ea43de81bb0c3e 0x1e940e481bf0396 0xb3a4c9c7d10ae2 0x1ef44c989bd91fe)) (q (w 0x1e940e587a90376 0x35c4e049938ae2 0x6ec4e382ca9393 0x15c43d281cb0f52) (w 0x7fc16d87ac938f 0x10820ffc2df01ea 0x158a210c3dd0802 0x35c3d649cb87ce)))) (q (q (q (w 0x1e944e380a703fe 0x6ec16887c10ae2 0x15c43d281cb0f52 0x271e06482d083ff) (w 0x1ea40dd81ff0f46 0x15c43d289930396 0x1f442b887a51376 0x15c62e7856e83ff)) (q (w 0x18e24c9c4b50c05 0x118428049bb8c9a 0x273e2e7856c939b 0x17fa4e8c52d0a99) (w 0x16dc30c49d3853e 0x275604980910bc6 0x1f024ebc0d709c5 0x1ee24ecc0d109c6))) (q (q (w 0x14ac4ec49db87d2 0x27760c9854e93b3 0x81a4efc3ff0879 0x72c2b349e1853e) (w 0x23447f811093c7 0x275c3d649e5811e 0x27944f4c7a313cf 0x1ef43e089d90a56)) (q (w 0xf6421e89da93b3 0x155c27084cd07fe 0x1f042958093011a 0xa7411645578f7a) (w 0x1f543e681ef0c4e 0x15dc16b83a10632 0x1ed41868379065a 0x1f643d687a905ce))))) (q (q (q (q (w 0xe5c0ca854e93cb 0x1a9c364812513ca 0x19ac332866d0d56 0x2e4002843f0cc6) (w 0x3741ff83cb07b2 0x138426684cf012e 0x24c046808309c6 0x1eb43d487630e4a)) (q (w 0x1aae0f6856e8cdb 0x1ed2474c8e909c1 0x19a41aa8689123e 0x143d886670646) (w 0xb5c00c81ab0cda 0x29c08788e5014a 0x25c06e83cb081e 0x138426684cf01a2))) (q (q (w 0x1ea417388e909c6 0x23404187670e52 0x14ac3b18725011e 0x199e07587d90f5a) (w 0x2ec334c1470a9d 0x1433186650d26 0x133426780970796 0x1d8c39284e309c2)) (q (w 0x62331c2bf01d6 0x29c33180a50356 0x23a427184cf01a2 0x13c427987cd0cce) (w 0x13dc27d84fd0c92 0x155c3e4854713b2 0x1cc03787670e52 0x155e3de87c10a56)))) (q (q (q (w 0x155c294853d0a4d 0x1ed22abc05900aa 0x23c16f82ed125e 0x72c16246638122) (w 0x199e25a854c8ccb 0x158a336c93300d9 0x18943e848e98b36 0x72c2b2491f93aa)) (q (w 0x24ce1ec84dc925f 0x276618680c90621 0xb424f2c311059d 0x29c49949eb818a) (w 0x273e1ff89ce9267 0x15b24f6c59b0c71 0x136c21e49ef8ba2 0x143428b854693e3))) (q (q (w 0x27ce2ab807300de 0x18624fac5e31309 0x187c2cd87d10bc6 0x24c048863113ef) (w 0x27ee0f382da93f3 0x23c1e1832b13f1 0x1ec24fec7dd0122 0x27f41c589ff8c46)) (q (w 0x2444b949fd8fba 0x1f1427e890c92e7 0xcac19986210f62 0x27f43da87dd13f2) (w 0x1642486c63d13e6 0x1f124fcc4fb0c8a 0x28063ee89fd8c42 0x13b44f8c9f10221)))))) (q (q (q (q (q (w 0x275c06883ff0f46 0x23c04684e309c2 0x1f042ab852b0126 0x1f2433387b90f5a) (w 0x243648687d50a56 0x1f742ab850313f9 0x18c22abc90d13e6 0x23c4168490d8b4e)) (q (w 0x23924fec5a713e7 0x138c16d816f081a 0x29406882d909ca 0x13fc48e8937012a) (w 0x166c3e885910b26 0x1f043e686310c3e 0x20c3b3872913ea 0x247617687630e4a))) (q (q (w 0x64c07980d70f81 0x247405380c90f46 0xcac3ec866105da 0x1f241a787b50fba) (w 0x16431a85290a4a 0x158a48ec7ad00aa 0x24343ea49f58b4e 0x1f74195891d0ca6)) (q (w 0xcac486491d8c6a 0x1f5431a87dd1407 0x15448e83750caa 0x173248ec63500ae) (w 0x117c502c5910c66 0x4f40098015048e 0x1bc02c805700aa 0x2812503c07300e2)))) (q (q (q (w 0x281c27f805900ae 0x2474191863b0642 0x28262ce8564940b 0x1ee41ec843d03fe) (w 0x14343de895d099a 0x5c20c861f0fba 0x28143e882470ba2 0xc8c3e087cd140e)) (q (w 0x15c3ea863b0642 0x23403980710ece 0x270a3e8c91d0126 0x8841eb87a507fe) (w 0x15942b181bb07b2 0x7e42c8859b0c12 0x90c27f81390032 0xc8419187ad0f9a))) (q (q (w 0x1f7429289850bc6 0x1ca43e8864d0ca6 0x1c43b3805900aa 0x149648e8091011a) (w 0x1ee23e8c3d90ac5 0x4e44e6491d887a 0x18fc2924985802a 0x281e0dd8566940b)) (q (w 0x279a505c52d09c5 0x28363e089e78a5a 0x1f22507c2d90f59 0x1f32506c7a3141a) (w 0x1ee429684e1080e 0x148c50684ed0f82 0x1f1402a80590f92 0x284631087dc941b))))) (q (q (q (q (w 0x13344f484ef13b5 0x283450085170f7a 0x27a620384e493b7 0x1f1450685171421) (w 0x1a2e345806c9423 0x198e4d186630f51 0x268e16c891b05ad 0x1ee41ed891b0ae5)) (q (w 0x137c06b87a309de 0xb643b180830e4a 0x2ac47282da9427 0x10343dc84ef0f46) (w 0x20c39284e5080e 0xb542ba4a158ec6 0x192c2e78a1509be 0x1f343318a1306ee))) (q (q (w 0x14e429b84cf099a 0x1ef429387ad0f8a 0x15402c89db1422 0x1f64506855d0aae) (w 0x193c2af45378f82 0x101c25a841e8abb 0x247c3268a0093b7 0x27c248fca010f8a)) (q (w 0x138427183ff01a2 0x199c4f387b90f46 0x247c3ea87c10a5a 0x23450085170f92) (w 0x14dc3e28093011e 0x148c2ae8526923f 0x15402c8537123e 0x1662ab8093011e)))) (q (q (q (w 0xc8a293c5250f61 0xfa420f45378146 0x247e2d389808abb 0x27324f3c5a70bf9) (w 0x24724f8c0150146 0x24c04683ff080e 0x280614f8602923b 0x1592506c1dd0ae5)) (q (w 0x101c2ae4a118b56 0x246c3d64a13896a 0x247449b857309ca 0x1c9426683d907c6) (w 0x28563de87630106 0x198e32886630f59 0xcac1b282c50f51 0x7fc2b2859b1376))) (q (q (w 0x283a50bc65113aa 0xf14087837701a2 0xf6421f857b0616 0x133c50b84cd014e) (w 0x23c04686510cc6 0x1ef43ec80930122 0x141c50a84f109e6 0x198e02c850d0f82)) (q (w 0xddc1bc85270c95 0x23942b782d70b9e 0x153c16f818b0f5a 0x34426f8097021e) (w 0x23c04680830e4a 0x103420785570ec6 0x16428387c90f82 0xa743014527814e)))))))) (q (q (q (q (q (q (q (w 0x152c0c880530b56 0x1eb2507c0830e4a 0x28664d48a1785da 0xea43d482df059d) (w 0x286402981490172 0x17d42fc85650376 0x1c6433e8a0f0aaa 0x1c942ec806d0d12)) (q (w 0x1a2605387630106 0x1c9405788e50f59 0x1ea2507c7630106 0xe9417b832b059a) (w 0x1a1c036827d074e 0x17ec029867b0e2a 0x8740dd85650b56 0x24404680830e4a))) (q (q (w 0x23921d2c1dd0ec6 0xc243d687a90162 0x28663b180830e4a 0xa6c300854b0749) (w 0x19ec38a868700da 0x6ec2b285ab00a6 0x7745078a19043a 0x138c29a86890ade)) (q (w 0x1c943ea857b0a4e 0x103c3b180910106 0x10fc26780a7081a 0xfac046809307b2) (w 0xffc33187b5099a 0x1f6450a84f309e2 0x141c3e4850d0f7a 0x1eb21d2c7c100b2)))) (q (q (q (w 0x18642e7856f03ce 0x7fc3d285650b36 0xe9432689d50aee 0x23426683d9087e) (w 0x13c43de80930122 0x1642868507142a 0x1a820ffc7c107fe 0x1b406f868d0e16)) (q (w 0x246c04b853501bf 0x15cc27284e104fe 0xf8c267856d126e 0x13cc07581ff099a) (w 0x1d8c0418725142a 0x14343de85070f92 0xb120ffc7c100b2 0x71e0e383a58676))) (q (q (w 0x1c1a0ffc1ff0f99 0xf4c23045278e2a 0x19ee38a86868cc7 0x215a343c6251159) (w 0x189c42746898c4e 0x27563ce80808e0f 0x1372507c6271139 0xa3a50ac0270056)) (q (w 0x189c40d428f8076 0x21e250dc82b1433 0x287e2b18a1d87d2 0x22a220ec41d0a99) (w 0x189441e4a218c52 0x28961bc82d69447 0x17f223dc47b0989 0x167e25a85d10b3e))))) (q (q (q (q (w 0x14cc2a9848509c1 0x146c28e8066944f 0x148428f80669453 0x28b620384e69457) (w 0x28be03180610b91 0x1ba2518c1fd0ac9 0x19ec36646e98e2a 0x28d61508a3380da)) (q (w 0x17fc2b284ad04a2 0x171a51bc5a70bfa 0x11d22e2c5c500ca 0x171e1948321029e) (w 0x28e61ec84a90879 0x225251dc5630bfa 0x69251ec88f0c3e 0x222251fc1710296))) (q (q (w 0x77410e4a418c42 0x15bc0dd82971487 0x223a522c5650bfe 0xadc4484a478c4a) (w 0xc8c51f83bc9493 0x293612183209497 0x257e036895f070d 0xb6a527c5d70bb2)) (q (w 0x293c51b4a5183ba 0x87402380e702be 0xb6c16c81dd03de 0x6ec381882105ce) (w 0x225444585a70aca 0x1eec3bf86510cae 0xe5c18981fb0f02 0x15dc44880d11072)))) (q (q (q (w 0x2252529c893111a 0x5dc1914a558b4e 0x14de1dc853701d2 0x1faa529c78114a6) (w 0x89c0ee8047135a 0x169c2b281bb043e 0x19444498891112a 0x294c06888390caa)) (q (w 0x294e12f8320935b 0x14de3c085371359 0x1fac06b82f101ed 0xc824d6c03f008e) (w 0x5bc2734a57836e 0x258252cca4f0ad6 0x87444785c70486 0x159452281bb0ba2))) (q (q (w 0x224444a888d0b4e 0x1d0432a86510c76 0x153a4b0c7810f7a 0x11c4b04a5b830a) (w 0x2976195863092c3 0x224444a8a031495 0x1ef432a86510cae 0x194452a496192c2)) (q (w 0x33c38181bb0aca 0x22443a080a1029a 0x25841dc8323056e 0x2956023810e9497) (w 0x22342d38a590bfd 0x1eec3bf8651112a 0x6d40ed4a5f872e 0xb6452f82da94c3)))))) (q (q (q (q (q (w 0xb9c52a87eb01ae 0xc4c52582cd1042 0x20e444388930a6e 0xadc44883bb052e) (w 0x15ba29bc9610772 0xb6c16b80dd149e 0x15dc0ee888d1122 0xb140dd8227043a)) (q (w 0x6ec521496185ce 0x290e16282db135a 0x2082525ca291129 0xefc195834f12c2) (w 0xe5c18987bb0efe 0x224c0238839110e 0xd5431c49618a6e 0x166c2d3889514bf))) (q (q (w 0x15ac52782d694c7 0x14ac27184e101ba 0x1eec3bf85cf0c96 0x208417385ff14cb) (w 0xc4c109888d0e06 0xa5c4498839072e 0x258415b889114c6 0x88a533c8870a6e)) (q (w 0x159412181bb03f2 0x173c2e8888f0b8e 0x1e043de8741148a 0x298c5338a45911a) (w 0x258415b82ab1122 0x20824b0c537008e 0xcac1a781851486 0x290e41c83bf078a)))) (q (q (q (w 0x2232370c7190dc1 0xc4c2ff8a6594ca 0x22445318297072e 0x224c1788a43056e) (w 0x20e44b087eb01ae 0xc8229bc537110e 0x173c2ff49618656 0x169c1ff8a3a9487)) (q (w 0x296444a84f30ada 0x1eec3bf86510cae 0x9dc16b4a3b872e 0x1b3c1508a6784f2) (w 0x19f6029867d0e32 0x2242371c7110dc5 0x24043674a698caa 0x2232480c2a100a6))) (q (q (w 0x1dfc32a889114b2 0x26b252cc3970f76 0x223451b8a3b02ca 0x195c44888951116) (w 0x1eec3bf86550ca2 0x35c449839703f6 0xb6452c827d0fd6 0xc4c44380d705b6)) (q (w 0xb7c41c830b0fd6 0x15ac27349ad8a6e 0x221c44680d705b6 0x28de2e7864b0a56) (w 0x12372c7010dc9 0x2a433a89b19362 0x28ee07b80f3008a 0x103451d816512bd))))) (q (q (q (q (w 0x2234355856d081e 0x35c16d82d904fa 0x1cfc3bf8a37110e 0x106c16f83130f76) (w 0x20e44d681fb072e 0xc2c3f583051042 0x257444645378a6e 0x14dc2bc49ad8b9e)) (q (w 0x1c043414a378be6 0x169c4c9468380a6 0x90c0fc8225052e 0x223c01f85c70482) (w 0x2234203859f0846 0x222c25a8887135a 0x1d043288657112a 0x14dc43a87810f7a))) (q (q (w 0x100c4af459f946e 0x28de2a984e70312 0x28dc29a853312bd 0x35c16c82db04fa) (w 0x195c44584b5110e 0xe5c18987bb0efe 0xc2c3f5883905be 0x167e29b88750b3e)) (q (w 0x2ce0598347058d 0x257e140827f05ad 0x192a2cfc59f14d1 0x18042a985cf0a56) (w 0x15e45224a37896a 0x222c0d1804b14c6 0xaac0c28891146e 0xefc1e08297056e)))) (q (q (q (w 0x1e043de8741069e 0x28ee2cf853710ea 0xf14325818512ad 0x264c2fe82970b9e) (w 0x11542c84957896a 0x2224522c5e30b72 0x19c30f8621111e 0xadc1df835306a2)) (q (w 0x1ef43a089571122 0x255e29b88750b3e 0xadc0c28a371121 0x28de1df83c1052e) (w 0xd5444a85a712ad 0x14dc43a859f146e 0x14ac254855294b3 0x221c4d6864b0c32))) (q (q (w 0x224415b83c5030a 0x22544ab859b14b2 0x14dc43a8a3706aa 0x294410e49578b3e) (w 0x1fac02581bb01ae 0xf1419581a3058a 0x1e043de8741077e 0x28de1898a64935b)) (q (w 0x28dc2ff85a71495 0x221c1cb87bd0e82 0x26b414b82b11492 0xb9c4ab888b110e) (w 0x224c29b8a3b1042 0x22322cfc59f1072 0x1fac44389ab080e 0x14dc43a859f0616))))))) (q (q (q (q (q (q (w 0x19ec03645379072 0x19ee11d83208b3f 0x19a4abc8ed0c71 0xc8a4d6c5b90b76) (w 0x52c1e04a3782f6 0x292602381189477 0x129a525c2e5122d 0x11c2214a5188b6)) (q (w 0x298e2db863894b3 0x45a532c45b0b2d 0xe2c29b4a69808e 0x14a403283748a6f) (w 0xbd41d14a6b82ba 0x97415d4a6d8326 0x74c0eb824694df 0x25fe015897e94e3))) (q (q (w 0x28fa331c4710cc5 0xa40ec4a3f811e 0x76e01481da83b3 0xfda1fec02b07f9) (w 0xac1fd43f78056 0x7e601d81f887f7 0xaea0d3c08f034d 0xe407442bb8122)) (q (w 0x7de01d81f681d3 0x39a072c03901c9 0x23c0d240e78072 0x12e01b804a834b) (w 0x1220d4c08f0351 0x24415e4049806e 0xae604882b8857b 0x332067c027019d)))) (q (q (q (w 0x9c06540cd804e 0x131e04984c68197 0x1322262c0930989 0xdc02644c98126) (w 0xfe601583f8809b 0x106220bc03d082d 0xac4ba4419807a 0x11ee049847a92eb)) (q (w 0x2982537c09114dd 0x7c05d4a6184be 0x11600e80448177 0x10225cc08b0971) (w 0x740214041803a 0x12de04584b68087 0x104a1f6c02307d9 0xd42084413806a))) (q (q (w 0x7c601981f08823 0x73a0f9c03303e5 0x22415041cf8042 0x2f600f80bc8543) (w 0x6520cbc087032d 0x2241514195810e 0x38601880e08547 0x25c2539c5d112b9)) (q (w 0xcc47249718cb6 0x246e018891a91cb 0x12335c66b0009 0x1a0402940058cde) (w 0x19fe33f80528cdf 0x1b2029c68500a5 0x1a3c03646818d1a 0x1a1638e862a80db))))) (q (q (q (q (w 0x18aa346c7130c55 0x1c6c315468f8e2e 0x1af638a86bc8c57 0x1a32362c7150d89) (w 0x1c6434a468d8e2a 0x1ad638c86b48d2b 0x1bd2363c7190d8d 0x1c6434746f58e32)) (q (w 0x19de38886768d1f 0x1a7a34bc7110d2d 0x1c4435b469f8e22 0x19ae388866a8d6f) (w 0x1b4233cc70b0cf1 0x1c2c37e46d18e16 0x1638580048dfb 0x1a02337c70b0cdd))) (q (q (w 0x1c0437746818e16 0x1b6380806c8ddf 0x1aea34dc6dd0d35 0x1b7436a46bb8dba) (w 0x14e36e80528dab 0x6201cc0390031 0x1c7c00c407980f2 0xb601680188dbb)) (q (w 0x6201bc0370031 0xf400c403b8076 0x1d603a8018807b 0x6203bc0770031) (w 0x1d9c00c47018eca 0x1c463c480188e17 0x62389c7770031 0x1e4400c47158ed6)))) (q (q (q (w 0x1c663b480188e2f 0x6238dc76f0031 0x1e5400c471d8efa 0x1d963ce80188e3f) (w 0x623b3c78d0031 0x1dcc00c47698f42 0x1dbe3bd80188ed7 0x623b9c7810031)) (q (w 0x1e6400c47778f0a 0x3600680808033 0x202007c00f0101 0x1c8c04040118022) (w 0x11601780448103 0x10a020c02f0081 0x214022402f805e 0x10604280408087))) (q (q (w 0x12a017c085005d 0x940244045804a 0x12e012804c8093 0x2982026c28314dd) (w 0x6c36e47238052 0xb6390802c8dbb 0x1c0201bc025006d 0x1ca438547018e4e)) (q (w 0x20639480808e17 0x1c4a388c7490e21 0x1cb438a47138e72 0x1c5e3a887168e2b) (w 0x1c6a38cc72b0e31 0x1cf438e471b8e62 0x1c7e3aa871e8e3b 0x1d9a394c75d0ec9)))))) (q (q (q (q (q (w 0x1d843b447498e9a 0x1d9639a876a8ec3 0x1dca3b3c73b0edd 0x1d143bb47698e82) (w 0x663ac80188ed7 0x24223b7c1c90ac9 0x16623b9c37905d2 0xf5a3bbc59104c6)) (q (w 0xbcc332477b88ba 0xb3413581d88efb 0x1ddc0334781859e 0x24aa3c2c4fb0a1e) (w 0x1ddc2e647898396 0x9742c9478d8b22 0x1e5631188528f23 0x142c3c247998c42))) (q (q (w 0x56c26e45578aae 0x1fbc06b883c8f0b 0x1e863c488188f3b 0xbf617e82e90fc5) (w 0xbf43ff82eb0fbd 0x12e046804a85fb 0x1642495c17f01d1 0xb3a530c6050c12)) (q (w 0x230a537c029004e 0x158a53ac5a70b42 0x187c4544a778b42 0x128420c4a798c42) (w 0x188c30f88588943 0x16643bb824494f7 0x164253ec07f093a 0x5ec09e4a7f935a)))) (q (q (q (w 0x2a062d0884282f7 0x2a0e17882ef0fbd 0x2a0c3ff83030fc5 0x2a1606b84e69507) (w 0x2272543c61f0e3d 0x12b44824a898c3e 0x90c2e34a8b8966 0x2a3e11a8594951b)) (q (w 0x1ffa3bec32d0ef9 0x2062548c7fd05ce 0x2a4654882ef05f2 0x2a4e40182f91039) (w 0x2a4c17f82f70ff9 0x2a4e1f584cc8ffb 0x65454ac66f0d61 0x1a7e34f868a952f))) (q (q (w 0x48a54cc5a50edd 0x48e0b1809b028a 0x44006800f0e21 0x250431c41458f8a) (w 0x1f16290851f11da 0x2a6e04580870aa5 0x2f254ec29f1325 0xbcc1d04a9f8d26)) (q (w 0x12ac48242f3853e 0x230c25a887e9543 0x2a9614f86009547 0x1532553c4af0a99) (w 0xcb41634aa98952 0x159c49982c89557 0x2412556c1cb1267 0x1c123c7c7cb0f1e))))) (q (q (q (q (w 0x1a2a557c5b500a6 0x17f2558c0bd0d2e 0xea559c5a90966 0xb1a01dc011001a) (w 0x2ade19b8ab58172 0xcb455cc18b0745 0x2af611c85929577 0xb644af869f01c1)) (q (w 0xf7e1ef84cc8d3f 0x19ac55fc0b1099d 0x167c345899107be 0x26441f584d29583) (w 0x9fc10144d38b3e 0xcb45364ac384f6 0x144c476896e958b 0x2b260178204958f))) (q (q (w 0x912565c1cb132d 0xf7c4c841b7836e 0x2b362cf868b0cd6 0x26c2567c6f511c1) (w 0xfac1f18991015e 0x167c47084cf099a 0x2b4e24884e095a3 0x153a332c2f90cc9)) (q (w 0x26c2714ad582ca 0x2b6622a84c495af 0x138a56dc4ab0aa5 0x259c3994add812e) (w 0x259e00787288e67 0x238256fc00f0e29 0x108a570c16f0a66 0x492255c4ab0806)))) (q (q (q (w 0x46204dc1690136 0x3c38d416982ae 0x2b8e3d4800d0022 0xe8a572c3e50849) (w 0x2ba61998ae78326 0x1dba575c46b1209 0x1042114aed8b66 0x2bc6559899095df)) (q (w 0x32a19bc3371339 0x1ac24cec14d0142 0x2a52358c1950d02 0x15340b181950966) (w 0x12cc2a641958a9e 0x2bce05c84ce952b 0xfda57ac2610b25 0xbca57bc3d1084e))) (q (q (w 0x18cc2c842f3865a 0x2a2e0458a8a95f3 0x138257dc1910a9d 0x11b42fe4afd8802) (w 0x59c2aa4aff8966 0x19dc33f4b018a9a 0xf4c23883f69607 0x9ec13f820688e3)) (q (w 0x9fe02986fe84f7 0x2c1601a803109c9 0x2c1e4ab83671451 0x1802584c5170e81) (w 0x2c1a585c08b0112 0x72c5044b078a3a 0x2c3e17a8982961b 0x93e0d7824f0459))))))))) (q (q (q (q (q (q (q (q (w 0x2c4628b8503115d 0xe2589c2b50c31 0x110258ac00f0022 0x2a41634b17808e) (w 0x2c6e20084e49633 0x2c7616c827d05b5 0x2c7e247816f11c1 0x2c7a590c3070e05)) (q (w 0x23d2591c0351206 0x343a448f5838a 0x21523a4c7c9001e 0x237a592c6230e96) (w 0xe042cf48df8e96 0xea2593c2d9163a 0xca2594c343031a 0xdd2595c32304c2))) (q (q (w 0x2cb6191832904c2 0xb12597c151064d 0x14cc5424b31867e 0x2cce1e88418950b) (w 0x249a59ac4071355 0x249e31c836b06da 0x2cde1b5836d00cd 0x2ce6206840f11c5)) (q (w 0x159259dc0c90599 0xd043184b3d839a 0x5e41ca4b3f8b66 0x2d0e2d380189683) (w 0x2d161f583e311ed 0x7340e28b478172 0x2d2e2668b49957e 0x1c525a6c61f0ea9)))) (q (q (q (w 0x5cc0d34b4f83ce 0x80a5a8c119022a 0x6140874b5383ce 0x15040404b5581a2) (w 0x2d660d183c496af 0x1d845adc6210e21 0x2d7600380090016 0xe925afc2410b25)) (q (w 0x18843b043a5839a 0x2d8e25a855496c3 0x17fa5b2c52d0ccd 0x19aa5b3c29b12be) (w 0xe742aa4b698386 0x5242674b6b8c02 0xe8c0a384ce96db 0x11a42664b6f96da))) (q (q (w 0x2dce185872c96e3 0x2aea4c1c2fb1305 0x187c3b04abb86fa 0x2c00480070ca2) (w 0x1d8452f871296eb 0x24003861f0c4e 0x1742e48b750016 0x17b43aa85e900be)) (q (w 0x29bc3984a5f8102 0xb425bac2df05ce 0x2dde013802906ca 0x1c4c1c583550641) (w 0x1c30f86270ec2 0x17bc3aa800b0012 0x1cf23aaca5f051a 0xe1a52fc56d080e))))) (q (q (q (q (w 0xb6434086db0c46 0x2de63938721163a 0x34458e8b3909c9 0x2afc395811116f7) (w 0x9c012801b1312 0x2df617387270e42 0x3440f38b73021d 0x1cf420384e50aea)) (q (w 0x2dce013802509de 0x139408d809d1671 0x35c05b8183163a 0x2df45b9871901ca) (w 0x2c004801b000e 0x6740af87270e42 0x2dce39a82e70d56 0x13a438c8b350e79))) (q (q (w 0x2dcc3b48a1509d6 0xe3c2e785410e2e 0x2c00480070e52 0x3d2274c7350eaa) (w 0x167c05486730086 0x14cc20d81e71672 0x13d458e82db09ca 0x6c07580d713ae)) (q (w 0x1d3417387270e42 0x2400580070e52 0x1cac2768a5e89eb 0x1d4427ac6ab09ea) (w 0x297e0af85cf142a 0x15d416b83831671 0x1ce4185871503ce 0x1c0bb8137021e)))) (q (q (q (w 0x9400580090036 0x57c3938721004e 0x60a2bac6ab0332 0x1c5c355857516f6) (w 0x2afc2a2872b0332 0x297c3a085231312 0x1c8402d801b00be 0xe3c0af85cf0e4e)) (q (w 0x2c003872905ce 0x1cd43aa84e90012 0x2c00480070ed6 0xb3c1da82d089d3) (w 0xd221dac0270052 0x26921a4c66f0dae 0xc1c38a871903ce 0x2dd41678717060a))) (q (q (w 0x2400380290aeb 0x1d1239cc0270016 0x1ca427487310aea 0x2c00480070052) (w 0x192a274c735004e 0xb3c16883b50756 0x138a1d5c0270052 0x17c29443b581ba)) (q (w 0x14d456a457580b6 0x293c207856c8eab 0x1c8416c875516f2 0xc2c5a74a5f8e4e) (w 0x614527810f05ae 0x1cf425a855509ea 0x37406b872b09da 0x15d450a8a5f01a2)))))) (q (q (q (q (q (w 0x2dd431187170e8a 0x1d343b087290032 0x9432b86510caa 0xe5c3938721004e) (w 0x1c00583ab0e36 0xec408743ab8012 0x1cb4395830b043a 0xb5c16c81e701ae)) (q (w 0x3a45ba871703f2 0xe341c787290e8a 0xa41d5864b06ee 0x940058009000e) (w 0xeae2748735004e 0x37406d8b3909c1 0xb5c16c81ef03da 0x6c00387170e8a))) (q (q (w 0x1c9c390800b0012 0x13b429144e98a56 0x261c38e843d09eb 0x1c24c85430a7e) (w 0x94005800900be 0x15d6295805b0056 0x4444c384f50e39 0x17c0cc85410a8a)) (q (w 0x14ac02d8027004a 0x13d600480070016 0xc5c52fc1c50361 0x2ce434086db070e) (w 0x37406d82d5081e 0x1c8400d84e309c2 0x9cc18bc3970e4e 0x24ac2ba84f50102)))) (q (q (q (w 0x13a438b84a10e8a 0x1c6c39a83ab0a56 0x24003800b16ee 0x13d44eb871889eb) (w 0xeac3a2852b0e6a 0x13d600480070016 0x1d722bac6ed0825 0x13d639a84f516ea)) (q (w 0x1c6c295831709d1 0x1d1438b8b750e72 0x9cc00480070016 0x2d742a285430102) (w 0x13d439a83ab0e52 0xc5e00380090016 0x138a1d5c3cd0891 0x19bc36b43cd9236))) (q (q (w 0x2d6a1a5c34b0893 0xcec59144e98a06 0x1b5e29689d689eb 0x2baa36dc53315b5) (w 0x27743188555090e 0x64c39387210036 0x29b44d4837f0702 0xb8419f80b3058a)) (q (w 0x1cd418b873b0326 0x1c44296876a8e73 0x27744c487690a1a 0x1ce43b083170e76) (w 0x1ce600380090016 0x2d823aec1e70ea1 0x2c00480070a2e 0x1c42495c7390e9a))))) (q (q (q (q (w 0x24003892b0a06 0x1ce639c874d0016 0x1ce639c89890e81 0x3a2495cb1b1361) (w 0x1c08a811902e6 0x1d820b9c027004a 0x1c2658b0909d2 0x1c4a274c00b0012)) (q (w 0x5f41bc8ad58646 0x344074817705b2 0xb840058009000e 0x2b6e39a83170e76) (w 0x1b3415185ad0c61 0x24dc470859f1206 0x26a41bf83810e2e 0x4440c283a30752))) (q (q (w 0xb1c16280b915b6 0x1c3b08375067e 0x9400580090036 0x1c8402e805b004e) (w 0x1ce439582bf0e4e 0x1cd417084e90e82 0x4f2575c3170e76 0x1c1bb83230a0e)) (q (w 0x7b438b4b0980b6 0xe440408483159a 0x1c283813d0646 0x16c00580090036) (w 0x37453387270e42 0x2dbc1d3833b01b6 0x2c241d182d905ae 0x1cd418b873b05c2)))) (q (q (q (w 0x66c0c284e90e82 0x1c5a584c7390e56 0xffc21e873d080e 0x1c295855b09c2) (w 0xac012800b0012 0x2042f682468057 0xca4015864b051a 0xddc3278507027a)) (q (w 0x1c584832b0746 0xb8402e805b0012 0x61439a83170e76 0xae39c872b0336) (w 0x268617083791341 0x6144d0802b0e25 0x1cd40058009000e 0x7ca015c3170e76))) (q (q (w 0x2c40d686c11672 0x123c16382c50d16 0x138c272815f0656 0x3a456d8b1d05b6) (w 0x2bac015811101a2 0x9c012801b000e 0x1cec17087270e42 0x1cd439c872b062e)) (q (w 0xc340fd84e90e82 0xc5c39c872b02e6 0x614088402b857e 0x240c5b88ae482e7) (w 0xb540d6892a95cb 0x1332495c7210036 0x1045724aeb87b6 0x2bac4d881bd0382))))))) (q (q (q (q (q (q (w 0x2c439387210036 0x159a572c2c7058a 0x240c1f284d10586 0x1c9c00d8ae50676) (w 0x2ad619e8ab495cb 0x26c419d81c10589 0x107c1f283db0cfe 0x1384272848701b6)) (q (w 0x19cc33b859f0806 0x1c9c390801b15ca 0xac2778ab50e7a 0x13a43a087390e56) (w 0xc5c39d873505c2 0x1384243855c87b7 0x1c841ed88e10806 0xac277873d0e4e))) (q (q (w 0x13a43a087390e56 0x266e170899a87b7 0x1ab4357867715c9 0xdfc53383a7032e) (w 0x1cf455a899b07b6 0x1cec170802b09de 0x152439c872b062e 0xae27487410e6a)) (q (w 0x243a1edc53d02f5 0x1c7c38984e98482 0x20438886250c52 0x14fc2a0853d02f6) (w 0x16c0058009000e 0x24015876a8103 0x7ca015c0070016 0x28543b4417b8d82)))) (q (q (q (w 0x243e58180408d5f 0xe8c4d0832b15a9 0xb840058009000e 0x2b5618b873b0e6a) (w 0x14cc270840f0e2d 0xe841288a671582 0x2c004801b000e 0xac3a687270e42)) (q (w 0xb5c0d6899b156a 0xcb4162874506f2 0xc5c39d873505c2 0x61456d811095cb) (w 0xb8401380250746 0x1cd41bc87390e56 0xc4c1b7873b065a 0xc5c15f805d00b6))) (q (q (w 0x2bae02084aa95b7 0x1a4c34c859f0cf2 0x7f433cca67017a 0xb5c16c83a1012e) (w 0x6440c582c5058e 0x2b6c276873d0746 0xde41968ae50ed2 0x1c840058009000e)) (q (w 0xc5c39d82e10e4e 0xac3a687390e56 0xe8256dc7350e8a 0x1c9c39082c70cf2) (w 0xb6406d899b0e72 0x1cec170802b0e9a 0x19e63a28735062e 0x100447081e90cd5))))) (q (q (q (q (w 0x1384481867f0806 0x1434388852d154e 0x19e419f833b0ec2 0x2c004801b000e) (w 0x132c4cd87270e42 0x1d3416c80db05ae 0xc5c39d82e10056 0xe8a200c7450e6a)) (q (w 0x2b5233cc33d0322 0x6140d3817502e2 0x7ec186810f15ab 0xb6406886790802) (w 0xafc02d8027004a 0x1cec17087390e56 0x1cd4015874d062e 0xb1c19583228803))) (q (q (w 0x43c05e81a702e2 0x9c01280d101b6 0x1c4c39c872b00b6 0x1c005800915b6) (w 0xac18b873b05c2 0xb6a572c7350e8a 0xc5c39d82e10eba 0x1434388475d8e6a)) (q (w 0xc8c57d83750a5a 0x2b9408781a702e2 0x9434a875d01a2 0x1cac02e805b004e) (w 0xac3a6873b0e72 0x10041bb84cb0e8a 0x2c0048adb0e26 0xc5c0fd830d000e)))) (q (q (q (w 0x2d54273405d857e 0x2b8447084030db6 0x940fd830d00ba 0xafc3938721004e) (w 0x1d344cd87390e56 0x10041bf87450056 0x17618b873b0e6a 0xcf41d48b630545)) (q (w 0x14b42a9404f809e 0x240c28684af0e22 0xb1c19f833b0ec2 0x6c003804f017a) (w 0x132c393800b0012 0x2f4163404f8d2a 0x13a1cdc1910736 0x1a541cd86db1466))) (q (q (w 0x13e26587270e42 0x13c33a8aeb11c1 0x1a2a027c7270e42 0x1394299840702f6) (w 0x406d82db09c6 0x10041bf805d009e 0x1c9c39084ed0e7a 0xb844cd87390e56)) (q (w 0x1cec3a2802b0e9a 0x272027c735062e 0x2394209405d8162 0x1bb402e84cd0796) (w 0x14cc352868b024e 0x138c272852d15c2 0x1c9c390801b05b6 0xac3a68ab51336)))))) (q (q (q (q (q (w 0x1cec39a82e10e8a 0x15cc3a8417b862e 0x161452f439b89be 0x8ba200c5f30bbe) (w 0x71416281b10676 0x15bc20080190ba2 0x238403686c70e1a 0x138438b8b39081e)) (q (w 0x5ec06d82d50736 0x2b6c39387210036 0x2400387411336 0x1cd417087450016) (w 0x13c420d83170e76 0xe82200c02b009e 0xcec16284e784a2 0x10244d981f28d2b))) (q (q (w 0x14cc2708b390db7 0x1c9c390801b1582 0x1cf40f687508e7b 0xb6416b80db0d2a) (w 0x1d0455a899b0802 0x1d14015874d009e 0xc5c39d873505c2 0xb5c0f787508803)) (q (w 0x1cec170840106fe 0x138a200c735062e 0x942998a2716aa 0xe6c2a6473d804e) (w 0x240c0ef8b7105b6 0x1c8400d88e11582 0x71c55a899b0e4e 0xb843a2802b0e9a)))) (q (q (q (w 0x71e18b873b0e6a 0x71c1bf81e305ad 0x10040fd830d0e7a 0x1cac15f804f0e82) (w 0xc5c39d82e10e72 0x1cd43a2802b0e9a 0xe9c0688172809f 0x941bf8a67163a)) (q (w 0xc5c39d82e1004e 0x5ce39a87390e56 0xb640688ad50221 0xb8402d8027004a) (w 0x1ce439583170e76 0x296a0e3c7350056 0x34416a81110736 0x1ce43958027004a))) (q (q (w 0x1d3439a804f038e 0xb121cdc7450056 0x133449583e509ea 0x5ec57084cf0162) (w 0xe6c16d84e309ca 0x1c9c390801b156a 0xb8402781c702e6 0xac3a687350e8a)) (q (w 0x1abc56d83170e76 0x13c003800b0012 0xa7c25a86008057 0x28542678740809f) (w 0x614088871901da 0xa4168832b0746 0x940058009000e 0x1cc418b873b004e))))) (q (q (q (q (w 0x1cd416c80d10056 0x1cc416f8a6e82e7 0x14fc5ab417b8056 0x5ce0bd8172838f) (w 0x1c7c2f1890d0031 0x1d84040864b0c3e 0xa4168832b06b6 0xddc0158731004e)) (q (w 0xc5c39d83790e26 0x2400381730e6a 0x280c16840818016 0xac39880270052) (w 0x193c32987610032 0x1c00580090102 0xd6c50a85288103 0xde4389808105a2))) (q (q (w 0x17c003802902e6 0x16c013800b0012 0x1cc418b873b0e6a 0x35c16e405f8056) (w 0xd6c16840818e32 0xe6e013802902e7 0xea21f2c3e3079d 0x24343b044018bf6)) (q (w 0x1cc41bc87130736 0xc5c39d87350056 0x13d60058009000e 0x71e32981c70c95) (w 0x15542b684070971 0x264438681910bbe 0x24dc2cf806d0df2 0x1d343188b3f0b62)))) (q (q (q (w 0xdfc39387210036 0x2d342bf87450702 0xde4389839b0ec2 0x1c5c27a802b0e62) (w 0x2418b873b0e6a 0x13a2357c00b000e 0x194c0e3864b07b6 0x1d645a685e30d5e)) (q (w 0x1d841bb805b09ea 0x1cec1bc87130736 0xac3988735062e 0x16e00380090016) (w 0x16c0e3c32b05a1 0xac39880270052 0x1c6406b876a80b7 0xe8414f872d0612))) (q (q (w 0xb3c168832b05b2 0xac39880270052 0x1cec02d873502f6 0x2c0048007062e) (w 0x155424384b88737 0x9c01481c687b7 0x1d120e3c02b0e62 0xc4407581970956)) (q (w 0x1b3c15181fb0402 0x2644481859f0d5a 0xc5c39387210036 0xac39882cf0736) (w 0x1caa255c0270052 0x6440c6874d09d6 0x63602f83170e76 0x13ac255818b0e99)))))))) (q (q (q (q (q (q (q (w 0x9dc15181fb0622 0xe6c02f83170e76 0xa40158731059e 0x63448186cf004e) (w 0xb5a0c6c7270036 0x12ae39a817b00b6 0xe84488818d0ed1 0x1cec0bd805b0746)) (q (w 0x1c0e384ab062e 0xb620c6c00b0012 0xb3c184871901de 0x11ac21282010e5a) (w 0xa4255818d07ce 0xe8c0158731004e 0x1c0e383a104aa 0x16c39a800b0012))) (q (q (w 0x3be0bd83170e76 0x16c1d082510ac9 0x3bc0bd83170e76 0x272c0c64201838e) (w 0x882077c0ef0402 0x63601280290aee 0x9c01484ed13c9 0x17c0158731062e)) (q (w 0x6345188714804f 0xe6c3ac84ab03ba 0x16c0e383a1052e 0x1c740bd83170e76) (w 0x2c003800901de 0xc5c5b7873a8403 0x1daa255c17b00b6 0x1c0bd82d901b6)))) (q (q (q (w 0x16c39a800b0012 0x123c0ef8acc89eb 0x61c4eb82dd09ca 0x1c9c390801b01ae) (w 0x1cd40bd83170e76 0x77c335418780b6 0x13442b083e3040a 0x19dc34b802f0176)) (q (w 0x61c01587210036 0xa6401387410956 0x1c7427a87450e2a 0x8041d0825501de) (w 0x1cec02d81c70746 0x1c39a817b062e 0x15320efc00b0012 0x1a2c33f853308d6))) (q (q (w 0x13bc3a6818b03be 0x1d0425581870e56 0x6c38a80270532 0x80412a87270e42) (w 0x1c743a284f50742 0x17c0e383a301de 0x16c0058009000e 0x6e18b873b02f6)) (q (w 0x89c0ee83090101 0x1d1400d8577031a 0xe8414b80ef0e3a 0x1cec0128029038e) (w 0x5ec0158731062e 0xe6c3ac805b0e6a 0x1e0058009000e 0x7c2004c2770741))))) (q (q (q (q (w 0x6b4162400b91e6 0x2613e80088037 0x1642012c4a50b21 0x192a013c45b0bca) (w 0x14b44ee40298946 0x16e14d8a8a8057 0x138202fc19301e5 0x3be20380818a5a)) (q (w 0x3ca0bdc3450589 0x6fc47b418781ae 0x1974583418d8392 0x138c0b380f2838f) (w 0x2b0c2b740d581aa 0x123c27141c983ca 0x11341e741df89ca 0x23d2100c937081a))) (q (q (w 0x18c213ec3eb07c6 0x1c0e342dd867e 0xc5e3148712838f 0x133421f83e90e39) (w 0xb3416881d9042a 0x56c3b483fb098e 0xdc03c85211452 0x16f42df85b7007a)) (q (w 0x1c38588ed06da 0x12ae17382c48737 0x13461cd86250e3d 0x18e227ac1570349) (w 0x196c1b284d189a2 0x1c38589710e22 0x17960a983c28b7b 0x6942ac85f10c95)))) (q (q (q (w 0x1dc03c870b12ae 0x1c2de836500ea 0xefc1e1830702ae 0x1344388455986ca) (w 0x1c4a268c3650a26 0x1c7c2ac838b0c4e 0xd9438584d112ae 0x12042e444d1800e)) (q (w 0x18e41cd82690ab3 0x194426885bd06ca 0x16f6267876889a3 0x2b9a2e4c25f0489) (w 0x99c15d46af8602 0x1c4627681108e17 0x23b2390cb49099d 0x1c23a4727800e))) (q (q (w 0x19e003806688eb 0x25c2395c0071215 0x1c4a0472d800e 0x1cd6003897c8e63) (w 0x25da39cc00712a1 0x1c4bd473b800e 0x1d0600389ac8e7b 0x28a22e3c0070b8d)) (q (w 0x1c5154745800e 0xf6003803c8e9b 0xe203cc00700f1 0x1c03a4039800e) (w 0x155e003855680eb 0x1da3a8c00714fd 0x1c5464077800e 0xee003803a8eb3)))))) (q (q (q (q (q (w 0x2b1a3aec00712dd 0x1c3e248ed800e 0x23ce00389568f8b 0x2cda47ac0071629) (w 0x1c49348f7800e 0x242e1e584e0800f 0x24120bdc1cd02f5 0x10cc1fc4927853a)) (q (w 0x24ae484889a87f3 0xb640f380d70fe5 0x20aa4a0c92b05ae 0xb8416b49518ba2) (w 0x44006871892af 0x9f24b7c7a3001e 0x2afc16284cd156a 0x15a24b8c2f7067e))) (q (q (w 0x21222b4c0230042 0x25de439885f144a 0x3c00680110ec9 0x16c44e5497b8f5a) (w 0x1ce41ae863892fb 0x19a4d6c51d0e8a 0x19a4d9c48102ba 0xc8c194815d04c2)) (q (w 0x280e338870e93cb 0x19a50ac26f00cd 0xb2c513c35706b2 0xb2c0ac8a149453) (w 0x19cc5644a15859e 0x257c59c859f037e 0xb5c0b5856f080e 0x19ce16d80db01ae)))) (q (q (q (w 0x1c9a515c35b0641 0xadc30a436986d2 0x10641ea85909463 0x110c599844494b7) (w 0x45c04f80e894bf 0x18840a24a6f8232 0xf141c5837294ff 0x244047898a951b)) (q (w 0x24c04889f69317 0x2b1e37d84b893ef 0x51c13fc27f0971 0x2b561a382c49593) (w 0xe8256dc139064d 0x124c2fe4ae584aa 0x3341684aeb890e 0x14ee348853a960f))) (q (q (w 0x2c7448b81df02de 0x1d8c04180d713ae 0x124e2498ad28d23 0x15243ec82f10d21) (w 0x1eb43e087a309ee 0x13bc4e2469180b2 0x29c0688110938b 0x23448e84cf09ca)) (q (w 0x59c56e491d811e 0x1a42569c0bb032e 0x24743e649c5938a 0x1f0426683d9138a) (w 0xa6c49346918d22 0x1ef42818058923b 0x7e410e40598d22 0x249e2d589908d23))))) (q (q (q (q (w 0x1b4a4e2c46b0aa9 0xc1c59d46e58dca 0x2c56236834a9613 0x178258dc59d0bfd) (w 0x6b42b24b379406 0x2d361bc87ac9693 0x18c43d8832b1315 0x5b45934b4f8c46)) (q (w 0x2d9c54584b31322 0x155457583430f5a 0xc044d489dd121a 0x1d8c04187250326) (w 0x7fc3ee85a7129e 0x2d563ec80590f92 0x2d543da85a7169d 0x14925a7c1ff0fba))) (q (q (w 0x1f7431187b10716 0x2d3c3308b4f03fe 0x14960ff80590be6 0x25ca05ac0b5099d) (w 0x24c048861b0bc6 0x9e436782a28127 0x25ce1d183a91206 0xe8c1d482790545)) (q (w 0xcfc0598972969f 0x64c04187250396 0x1f2418085b10b66 0x7fc3ee87d900b2) (w 0x7fc3ee82dd0a4a 0x167c2078a848b67 0x9e41c086cd12e7 0x7ec1d183a9169e)))) (q (q (q (w 0xb3c16883110656 0x26a405385b30f52 0x1eb417580d701e6 0x20c1cb81930f82) (w 0x3ac02c87c90ec6 0x9e60dd85250f9a 0x16ce4ff834f1315 0x1ed429287d50caa)) (q (w 0x1ea60ff87dd04f2 0x23ec4c5832b1631 0x2cc31189910f62 0x1ee417d897d07ba) (w 0x7143d285770fb2 0x1ea457181cb039a 0x19544fb80930ac6 0x1c9403982790f6a))) (q (q (w 0x1d8c041807100de 0x7fc3ee85250faa 0x1f744fb85648127 0x14943ea8a0504f3) (w 0x2ba23d4c1ff0126 0xc043d487b1169a 0x9e432a87d90f6a 0x1f540ff87dd0126)) (q (w 0x16602c87c90a4a 0x1f52049c5a7125d 0x292213cc5a713ee 0x149618484ed0192) (w 0x24ba3d4c6830d09 0x2a341e347b984f2 0x244047805700aa 0xc2c3dc87a480ab))))))) (q (q (q (q (q (w 0x1f7402c87a300aa 0x1cc038806f15c6 0x15416e87b480ab 0x1c4037807315c6) (w 0x1ef202ac7dd04f2 0x43c05380c9099e 0x7743d682db01a2 0x2342b281bb043a)) (q (w 0xc2413c8091011e 0x15e50b80590f46 0x15cc24886730f81 0x1eb43e681e70ade) (w 0xbfc3b180830e4a 0x16cc3da80570f4a 0x1f640ff87dd00aa 0x15e121859280ab))) (q (q (w 0x1543118a050f61 0x13b421e40558fba 0x1be205856c80b3 0x152038c4490699) (w 0x6d40ec405583fe 0x20e390856480e7 0x2360648309059d 0x26ba047c2f71661)) (q (w 0xb8416240918316 0xea13cc33f03ff 0x154147403b801e 0xd3606180a4851f) (w 0x3c00680110ecd 0x188c427444980aa 0x3400887168b67 0x1112392c055001e)))) (q (q (q (w 0x172224bc441092e 0xa240db45c9836a 0x1d8e01a8b1e836f 0x1e3a3d1c4a514f9) (w 0x21c358474f8e9e 0x1e3e01a8b388d63 0x63213ec02104f9 0x2a6c0ca418d8042)) (q (w 0x1e9600f8b4a832b 0xea3d6c5a51679 0x11c112403b80aa 0x1ed602382268f63) (w 0x8923dcc1bb129d 0x11dc1fd47bd850e 0x1f0620c84410886 0x3c008800d0ec1))) (q (q (w 0x189445747c980aa 0x1f5631488ae8f9b 0x2de05b82f500bd 0x14040a8847d0a51) (w 0x11bc26342f592fe 0x11e429447d9892a 0x1f763ec850102a2 0x254641689511051)) (q (w 0x23d602a800d11e9 0x2ba24c5c6211155 0x1f8440d82eb06f2 0x4ea4d7c81d1032) (w 0x188c42549f78146 0x28162d3885a93ff 0x1842944a178c46 0x14040a8813a94fb))))) (w 0x2ba60be8394951b 0x3d0c7a10ffd 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(3,9445872506200609169552),(4,292766964886396967),(5,12628761323979081256974991411682344964),(6,927837191354343568),(7,927837191689978000),(8,927848737300267152),(12,1080970574069645424),(13,270246767524896803),(18,1062978719642673354),(19,1085497268340744399),(20,1153043564290695358),(21,436899197473005593),(22,106663500726279),(23,145140366901257),(27,106663500726409),(28,106663500767378),(29,113261375971486),(30,109414427410578),(32,145138219417609),(33,145140367032329),(34,109961364504713),(36,92369178460297),(37,13423149193),(38,131954281685163),(39,4169459609948582846505),(41,15089778950057228369924),(42,145),(43,1071986469458370723),(44,64382974645346056633786504),(45,18777313034759424133576833969275584516),(46,382835107129638931),(47,3578961115063435575316),(51,112161730035856),(54,14942214005766452543494),(55,60480052387907),(56,2515206976177037316018260806860804),(57,94569476980901),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,53332421566534),(65,32644133386865030761332740),(70,959366237774971033),(71,563016478237302820),(72,16118471665027722502496899308154044420),(73,68727060471849),(77,1270064574820999191),(89,562980743303897113),(90,5704491033),(91,3579051192005664382998),(93,10182836931263069331474),(94,10182981046451145187346),(101,810733705035423890),(102,954848893111279762),(103,954862087519248530),(106,391843955987390484),(111,1582161660512826952449269436645382),(112,10256777031044749778962),(114,10201784466),(115,10604445847),(116,10604437650),(119,463924094040727625),(145,1270046982970499095),(162,981897980142665818),(180,7969822188495894118536),(185,1139513522209980564),(189,68723235266605),(195,3209985700643312181268),(198,188186834760201105790816354310),(202,2292152473992378264038368631513092),(203,10625756950164884652056),(210,1008894837821505688),(211,1008911880453079196),(212,1008911880453062808),(219,102266125508775),(227,1139539913442074768),(228,463901551099191332),(231,10773132750418941878306),(236,94569275629730),(237,98967590576290),(239,5839118358),(248,10846928735012546469922),(249,10847144907794660253730),(251,11678318759),(252,11678310562),(255,292766964819337252),(256,817072466263005420091039318083),(295,1342130966160039973),(316,562985691240636452),(317,499930348118155272),(318,210470662604424519479910858758),(319,2271830445472209030954462866440196),(327,113262516822174),(336,11215908654132681343016),(337,11216124826914795126824),(348,1080961229026328744),(349,1080969475564880044),(350,1080969475564880040),(366,68726725025845),(377,4169256928722958065705),(378,9298167941526634266821),(382,92369177813049),(395,873800593164091483),(411,265743167897444377),(420,1541621604640814286542195166150660),(421,2515206977083842388215272709423108),(422,959351393294139539),(436,9335119983614289748112),(461,76473302905768810835624082),(466,35737886433325),(469,12175256455500821782597),(474,51682885427231),(486,2089320948200522271119745751318532),(493,101553901355202757373001760),(495,5704884291),(498,46734210809923),(502,11953868503918762827842),(507,112163609419970),(508,1049458024417632450),(509,116561924366530),(510,116561924391109),(512,34156176159148650839605280),(520,12027664488512367419458),(521,12027736546106405347394),(523,13423403202),(524,13826056386),(526,436900845800972357),(528,47833655304200),(548,927847088032825408),(568,13624737989),(570,8781708628913437245584),(573,1067476271016558792),(585,7449796687),(587,8560262141533687939208),(592,14966907074),(597,544968543952085028),(603,12396644407632502292552),(604,12396716465226540220488),(610,1008921229322191048),(611,1080987069898670284),(612,1080987069898653896),(616,9334926305739763105938),(617,14124629597067598885097520321049706500),(627,2398355985748245979173),(628,129205167055002),(634,123156108132504),(658,7859218298442515480729),(659,3187055),(667,954869236425367636),(669,237713202851774099552966148102),(683,1071985918897512661),(684,131957302050988),(686,46734613487686),(692,884741),(696,16039862310),(698,14647174204573161676866),(719,14351918195407746891782),(721,7181344845),(729,116560715817044),(734,954869784503271444),(738,138554573168874),(739,8781708629464334024848),(740,102266259726501),(754,77378373754336014173970581),(789,1801508027783397434),(817,128656686538949),(818,66524480446505),(819,62128917299273),(820,53332622417941),(821,14647012050793696116740),(822,12064521930267762491398),(823,14794631044877875544068),(824,15089787958356128956422),(825,140210792108084561404427785351983341289476),(827,3252489),(828,3578961118364051087389),(829,1058450378654703789),(830,12628964172837243437454691235851796484),(831,14610163604140780027908),(832,14794640053176776130566),(833,14942204997467551956996),(834,1819522426292879418),(835,14630715499),(836,12483125350),(837,14610172612439680614406),(838,1751968431882321978),(839,1769982830391803962),(840,55617081739906142700847240),(842,292768064398073901),(843,3252501),(845,3350805),(847,151099661696032836200064473421676856606726),(849,3186971),(850,3219739),(853,60480052191267),(855,4464548950739855573017),(856,193137990638882247014594314246),(858,3219749),(859,3252517),(861,3350821),(862,3186983),(864,3252519),(866,3186987),(867,3219755),(872,3285297),(874,3350833),(875,436899197472923673),(877,138849662660683214131357996978021152636932),(878,106663500726277),(880,3219781),(881,3252549),(882,2662705),(884,3187015),(886,3252551),(887,3318087),(889,3187019),(890,3219787),(894,3285329),(896,106663500726289),(897,869297544769216676),(899,116560715669588),(901,1080969476370210990),(904,64382716206256697879199880),(905,873800593164091450),(906,873790697559441448),(907,106663500726374),(908,873787398353469464),(909,873797294629208116),(910,900826588974825544),(911,1053948976305422442),(912,25692219556204164170170372),(913,12080996517),(914,113261375897702),(915,1139541013624488080),(916,106663500726392),(917,139102919164048),(918,1139543211574304912),(920,1139522868864327824),(921,8120606725),(922,1139543211171651728),(924,1139543212781961360),(925,1067481769648160912),(926,9445872508950462038160),(928,1085497818096042128),(930,139103321817232),(932,8265069193209423577184),(933,15033917536),(934,139102516510864),(935,30830486434547406045691932),(936,8892402629445491589264),(938,53332152934431),(940,8781708629464333967504),(942,9445872506202085662864),(944,1135013769598091388),(945,14462675234789779685392),(946,106663500726326),(947,873803891698974784),(948,954869784503271508),(949,106663500726358),(951,7248125993),(953,463906499706937385),(955,130857655943341),(957,1058466322244468931),(958,35738087759913),(960,828761848514101396),(962,118761551593629),(964,562982392772861993),(965,7010609527555657932954),(966,9298240007917838893258),(967,2089303612203088261587729672962052),(968,1071986469458288813),(970,119859250700378),(972,14631256189),(974,981868287690989591),(976,6641584539996273442870),(977,1058468521871622306),(978,3136185203653248942086),(980,2515281261344770740849067579015172),(982,7181082669),(984,70125113957525223174881433),(986,70125113957525223174865049),(988,11073986673),(990,70124745022643199228035208),(992,70125667485964718849933448),(994,9445872505651927195792),(996,1135020367473262716),(998,138553095848043),(1000,1613932),(1002,138553095847995),(1004,131956429430987),(1006,76171182081805395611517137),(1022,864790095776915513),(1127,864790092622274615),(1128,105565196853305),(1129,864794493554991161),(1130,756671262214266934),(1131,864783495552507958),(1132,864757652734263349),(1133,972894630655205529),(1134,1071986469458452675),(1135,15033172059),(1136,14462598659850004201478),(1137,1582191371073917402547305542893572),(1138,2089281327771555914135819929124868),(1139,986402131338100931),(1140,1941572),(1141,869299194237984922),(1142,9445872505652329848976),(1143,1067457577909444781),(1144,1351788),(1145,9445872505650249171088),(1146,113261375897751),(1147,1139522868595826832),(1148,1062978719374139562),(1149,14351864145614343290884),(1150,62129588461606),(1151,1220693),(1152,1541621601013594069809542570573828),(1153,14499483139698522718212),(1154,1582216129875072045039775274549252),(1155,60480052191273),(1156,463904850238169129),(1157,51682885541955),(1158,8389533756),(1159,188180185631259202587132502020),(1160,696393),(1161,130857655967946),(1162,139104261865660),(1163,391847256200241177),(1164,8191340768108928786603),(1165,2089303614319446410256819423412228),(1166,18776927656597554358921924727409786884),(1167,68727060734025),(1168,103366240927781),(1169,1071985917487964323),(1170,5704851492),(1171,117269973957713831009583108),(1172,247727119315271700),(1173,387343656572870697),(1174,1153060608667033781),(1175,7248191529),(1176,56630956449871),(1177,972894621258915876),(1178,56631224819782),(1179,6912925775),(1180,3758530565),(1181,12080054277),(1182,5),(1183,60480052387913),(1184,684581231979323433),(1185,77380144655277889508679840),(1186,106115422920858),(1187,696325),(1188,9445818463006959984816),(1189,1139515171880214682),(1190,77380144655278989020307616),(1191,8389533732),(1192,1080992565509873716),(1193,13355565159),(1194,56630687899686),(1195,292768064330965030),(1196,279808000149081972489715122208),(1197,959375035143200932),(1198,60480052453449),(1199,61026653888559),(1200,104466155388989),(1201,53332421566496),(1202,1736709),(1203,62266837830567208183529592),(1204,1139516820946329748),(1205,68010047216050380687458440),(1206,9445818460806728720560),(1207,927837191354384408),(1208,309521582963627666901850701828),(1209,64635800623417374229290706573256163334),(1210,14228693186),(1211,9298023806540972490790),(1212,119860593516738),(1213,113261375897654),(1214,8389238857),(1215,14228742341),(1216,7248453705),(1217,544982288182976537),(1218,70730351788226115544768659),(1219,56631157776457),(1220,5704687641),(1221,131956026089584),(1222,391847256200241183),(1223,46734143561769),(1224,14315015698961427202052),(1225,508966138030923824),(1226,62129588314185),(1227,544971292999589924),(1228,46733808017433),(1229,391848905400557599),(1230,98966449619093),(1231,977398229745705124),(1232,292766415063523360),(1233,17115575208504905251154860534378053636),(1234,391843957598109721),(1235,508967238280945737),(1236,292764765124861984),(1237,47833453879321),(1238,9445872508951267336336),(1239,58035302341029124538900532),(1240,14499438098204019703812),(1241,130304812875920),(1242,53331683188761),(1243,508960089106292761),(1244,7584178244),(1245,139104396083388),(1246,101167217803349),(1247,7248453709),(1248,292766415130648598),(1249,56629546901545),(1250,59929893904416),(1251,959370086870974617),(1252,3210026235240592629785),(1253,7248388169),(1254,70730351788226115544826010),(1255,16040648807),(1256,53332421566544),(1257,508967238280683561),(1258,927837191354318968),(1259,51682885427225),(1260,959372286162698389),(1261,4169428084752130842692),(1262,53332622712857),(1263,7969930299079092404295),(1264,4169256925423215099912),(1265,4563836969),(1266,918838790138839184),(1267,68727060938832),(1268,56630687899670),(1269,959370086870974611),(1270,140754468438125),(1271,62129588461638),(1272,70730351788226115544473747),(1273,103366240927852),(1274,8389533764),(1275,837756402579759255),(1276,129758144487643),(1277,463901551636062230),(1278,846776245681102961),(1279,105565599539264),(1280,508966136890007593),(1281,13540261456164526620678),(1282,1080966173539803194),(1283,1351748),(1284,7584178212),(1285,53332421566486),(1286,11208024134),(1287,15704178747),(1288,7583670308),(1289,4169428084752130941001),(1290,8744675526429528850576),(1291,131953878605933),(1292,102266661855284),(1293,128655344173108),(1294,981894675970039877),(1295,981894677178040405),(1296,128657491050555),(1297,14630608950),(1298,292766415130648614),(1299,918838240383246480),(1300,7527113856371033145488),(1301,1139515171880214698),(1302,463922444504735766),(1303,131957302050973),(1304,77380144857966264442167465),(1305,11252865191024542220294),(1306,1582186420220897410657437207363590),(1307,1004407183126257823),(1308,7969898772228406386757),(1309,77378373754336014710841499),(1310,138554170310740),(1311,123156108107928),(1312,119860995530836),(1313,131399223705648),(1314,132506923524301),(1315,128657088274516),(1316,65289410679062857581273236),(1317,391847256133115929),(1318,1058450378654703779),(1319,2292187139033561434403867447132166),(1320,71939757236704607144108230),(1321,855787295844180133),(1322,60755311598650549368701076),(1323,855787295844130979),(1324,70125667467947571359850649),(1325,1071986469458526407),(1326,12684599404),(1327,8560262142083779338376),(1328,1157557611157856458),(1329,1153060609002922172),(1330,1062978719374237866),(1331,30790016966703),(1332,65289410679062857581273238),(1333,9298167936027264000180),(1334,3578961118364319522841),(1335,7969822190145497145480),(1336,8633891473697612832933),(1337,508965588677877833),(1338,131957099831405),(1339,8389484612),(1340,15705260157),(1341,15704998013),(1342,1135030265628426413),(1343,981897980142665853),(1344,128651249950774),(1345,92369178271801),(1346,3579060206902641614873),(1347,1053948976305422461),(1348,15704498262),(1349,2292152470062705267505270049783812),(1350,8191340768108593004690),(1351,8781713157803979694253),(1352,98967321780281),(1353,696397),(1354,62128917299277),(1355,1541621599501957116888347532460036),(1356,7181017129),(1357,6510329873),(1358,4169450602749328105513),(1359,14315051718962084749330),(1360,132043018340425329124535490640242781765636),(1361,8855491107651666583633),(1362,508967236401635369),(1363,53332622811209),(1364,14026547294),(1365,292766415130632212),(1366,972894621258915881),(1367,2515296122368746694291070814126084),(1368,13958476097590253086810903092945616902),(1369,62129789739085),(1370,382841706212925469),(1371,382838407678042141),(1372,3578961118364319547423),(1373,3578961116714783645727),(1374,1071986469458256035),(1375,5704687635),(1376,115708965801159593283899495581450191814660),(1377,499930348118155300),(1378,3578961118364252413977),(1379,14462751801482010001480),(1380,18610835009308336381578962550992797700),(1381,544971292999589929),(1382,115708965659177771275718529090860410257412),(1383,12212095882857438904326),(1384,1724197948860790897544003651158020),(1385,5842017337770796250433802786242581),(1386,562980743303954461),(1387,51682885197843),(1388,71032657030107717078442184),(1389,986391685037899923),(1390,51682885148691),(1391,510089935508051612032952303656),(1392,970574310756137012088499470342),(1393,927840490963058740),(1394,4021682976133348786221),(1395,3578961118364319547417),(1396,864796144299262103),(1397,62129655504975),(1398,8388976681),(1399,9740241199025705254936),(1400,960675626698579776166997131268),(1401,5704687645),(1402,1071986469458387117),(1403,128106796474565),(1404,1157564208428966090),(1405,53332622712861),(1406,51682885574723),(1407,508967237542584389),(1408,6510215199),(1409,9777116656828877504516),(1410,712711),(1411,64080005230588764028600466),(1412,959372836119945369),(1413,7584202769),(1414,62129588052009),(1415,382841706481360921),(1416,123709353328730),(1417,77380144857966262831554733),(1418,20605244888168064547345541649697734660),(1419,70125667436420724566597785),(1420,270246767524782099),(1421,62129789820976),(1422,30790016950294),(1424,869297544567750809),(1425,1927017100693637863179502787624964),(1426,15033409632),(1427,963140927015837300539846164486),(1428,4611978783192714027033),(1429,104466155413658),(1430,76169411041232688092774554),(1431,103366643761309),(1433,13826056389),(1434,463918595274367001),(1435,274854729019061305799199555590),(1437,959370087072440473),(1438,7248191533),(1439,8389140525),(1440,864796144299262107),(1441,8855310942778535420013),(1442,1724175665335251888982071854546948),(1443,14124447072712326717601454937149063172),(1444,7248076835),(1448,554662426678488025538321612936),(1449,3800281511003091705892),(1452,77379554359468630516039833),(1453,981891382267494525),(1455,1071986469458370735),(1458,508960090314432585),(1459,4169450585156001128495),(1460,119988322769652000655196164),(1461,4169459609949052608575),(1462,5704753181),(1463,382841706615603229),(1464,5704917069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2176902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200258fc1cb1001 0x2702049c85b0126 0x11cc2304b3185c2 0x2d2e30f882a9673) (w 0x156c0d087410c31 0x12a42fe455b80aa 0x15410b8048969b 0x2d3e0be80a4842f)) (q (w 0x18625aac2b5078d 0x15dc30e4b578552 0x2d8602384f296bb 0x157a5b1c43b087e) (w 0x2d9c2cf455f8346 0xf9c20f4b739322 0xd0c31844b18962 0xd0414e83a096eb))) (q (q (w 0x2de6311883096ef 0x2dee0f381ed039d 0x17f25bec6271055 0x18a440d4b7f895a) (w 0x2e0e312882a9703 0x1ec25c2c2f11031 0x4c419347b18aee 0x27de0bb89f6970f)) (q (w 0x26c4057811f0139 0x14240334b899206 0x91a5c5c05508aa 0x23ca5c6c01708b2) (w 0x154288851311ee 0x27ce2cd89f2971f 0x154479863902b6 0x2e4e14582449723)))) (q (q (q (w 0xde45cac2ed1345 0x20f45ccc937172f 0x13342b683cb112e 0x1e1c3a387c30b9e) (w 0x1e1e2c88629114e 0x22b25cdc6470b21 0x1d3423988890f0e 0xdac47b863710ce)) (q (w 0x2e3c3148b9106ca 0x44389478780aa 0x2e4602a800f001a 0x2e6a5cec9071001) (w 0x15431c88f708e6 0xc245ce8832973f 0x1d344278857137a 0x173c2cb828d0b92))) (q (q (w 0xdac47b84730b22 0x1543c3863906b6 0x19140728182937b 0x17b45c889bd0352) (w 0x5042cb8591051a 0x1d140ae83650026 0x2e3c47b847306d6 0x2e7c3c3863906b6)) (q (w 0xa34122464580aa 0x19143c3c5970b22 0xdac47b835b08e6 0x27ca322c0550c72) (w 0x1914393815b0c6e 0x441cd463780aa 0x19a1cdc055001a 0x145602a85150a32))))) (q (q (q (q (w 0x27da28cc181146d 0x4456f464582a2 0x15439549bd80aa 0x15439385928e57) (w 0x153457d827e93e7 0x31c18382cc84ff 0x289e02a8a26946f 0x1542a1854513a9)) (q (w 0x154008896693ab 0x2b7e13682d092cf 0x2e7602a88f70c72 0x1a2a0edc26b03b5) (w 0x19a08ec67f023a 0x2e7e02a850f0a16 0x7342b2825b0589 0x1c9e02a87269743))) (q (q (w 0x19a23ac05508e9 0x154022406780aa 0x12602a8048808b 0x1cc2396c0550e59) (w 0x15439a473180aa 0x1ce602a87388e6b 0x1cf239dc0550e75 0x1543a0473d80aa)) (q (w 0x171e02a85c68e83 0x1d323a2c0550e89 0x154008474d80aa 0x3602a800c8023) (w 0x1d42007c055001d 0x1543ac475180aa 0x1d7602a875c8eb3 0x1f12476c05511d9)))) (q (q (q (w 0x15447947c580aa 0x23de02a88f691e7 0x71a003c055000d 0x1544d641c780aa) (w 0x28a602a8a28935b 0x279250ac0551429 0x1544d949e580aa 0x15602a83689367)) (q (w 0x5e41ae82370641 0x139a1b4c13d00ce 0x96c57244e784ae 0x26b632c89ac95cb) (w 0x276616589d905a1 0x1d325d1c621112d 0xd740334ba586ba 0xd440334ba786be))) (q (q (w 0x5e409e4ba986a6 0x6141d14bab864e 0x8fe11f800e975b 0x15622e0c5c111ed) (w 0xd94165863904da 0x92613082488ab3 0x18e45d7c51f11ed 0x170639e85c11763)) (q (w 0x2ece313862510a5 0x2ed63fa830110d9 0x2ede18082f11069 0x2edc3f382ed0fc5) (w 0x19ee1ae867a976f 0x2ee61b1836100cd 0x227a5ddc1d905a5 0xae25dec5650b3a)))))) (q (q (q (q (q (w 0x187c43f4bbf84ca 0x99415d4bc1910a 0x1daa15dc2250446 0x2f0e008800d001e) (w 0x19fa5e2c45d0f0d 0x1bb433f4bc78d6e 0x2f2e19f83a29793 0x32a5e6c45d0b21)) (q (w 0x23ea065c4dd0f0a 0x19342e04785838a 0x2f3e4bf843e8b83 0x243a5e8c1470d61) (w 0xb4a487c1910326 0x11bc1eb4bd383ae 0x19b2237c3ef087e 0xb5c4af841102d6))) (q (q (w 0x15bc248867305b6 0x170c31c466d83ce 0x5b407b467386d6 0x238207bc1890a9e) (w 0x3a20c4c383070a 0xca25eac1770146 0x2e1a0bbc17d02ee 0x11543a84b87944e)) (q (w 0x11f41eb4bd780ce 0x244e22a891297b3 0xb7c17382cd0e35 0x2f7647282d697b7) (w 0x14cc57186951599 0x1e3c08784e10612 0x7b40f78719137a 0x245c48480db01ba)))) (q (q (q (w 0x1da43a482d905ae 0x11245ad850f0a12 0xddc1c587250ed6 0x1b7401b88f513ca) (w 0x50c031802d0e02 0x5745ed815102ae 0x44006897b02b6 0x1dae31187128e33)) (q (w 0x1c640088b5b801a 0x2f6e30f88cc8e33 0x187c45d4bdf918a 0x227c4dc889c97c3) (w 0x2f9630f88c497c7 0xb2c16883090199 0x2f9e50488c6819b 0x220645e84071101))) (q (q (w 0x228c4638a731181 0x205c4f1883097d3 0x22145f488ca97d7 0x20ac0e5881097d3) (w 0x22725f6c56714ee 0x17444834bef930e 0x205c42488c117e3 0x1fca5f9c8cb118e)) (q (w 0x215c4358829158a 0x7dc0dc4ac59162 0x20ac539881e83ef 0x231a5fac8291046) (w 0x29d42b14bf79372 0x2fe45fb88ca97f3 0x2fe60a6813a97ef 0x29ec42f8627118d))))) (q (q (q (q (w 0xa4c145859297f7 0x1f7c48487e297fb 0x231c2ce88ca8fbf 0xe4c0074a7594ea) (w 0x11dc1fe4bff8722 0x1df440b4c01885e 0x1df642f883110e6 0x8725fcc0a117f1)) (q (w 0x196c30c4c038376 0x236646788d8980b 0x236442382e110e1 0x301e53b871e91b3) (w 0x22ea604c00d0031 0x13125f7c87f17de 0xb32605c42f08ee 0x188c42d4c0d8612))) (q (q (w 0x304631188cc981f 0x2c7c40d4c1390ba 0x305e54387c8982b 0x1fc1ca4c198022) (w 0x21ac539886e9837 0xb4260ec86510c2 0x24ac4044c1f9772 0x2ee44f5492b9076)) (q (w 0x308e14985909843 0x30965c886230f91 0xb42613c9f50031 0x5e409d4c29944e) (w 0x2252616c1511857 0xad46024c2f899a 0x30b43248500980b 0x19264bf8975002a)))) (q (q (q (w 0x1f40bc86630a01 0x30c6616850082f3 0x44007800d180d 0x14345fd4c078f92) (w 0xb32324c6491867 0x546154c359772 0x11c41fb850f0a02 0x2e42238c47d07fa)) (q (w 0x188c42e4c2b8c46 0x23044848816986f 0x245c4954c399092 0x159c3ef8c150f42) (w 0xbf443847df958a 0x195458942fd8ffa 0x25d400a8c30958b 0x29446124c3b92fe))) (q (q (w 0x30f42f68c24987b 0x2ba40528074987b 0x2e6c5fe84ff072a 0xccc40e4c3f957a) (w 0xcfc3574c418672 0x212c3f2885d1036 0x1aba621c62310aa 0x233441887fb065a)) (q (w 0x310c42f88b910e6 0x2e7c3238c3e9887 0xe3c1c68c3c987f 0x10bc23e8af7187e) (w 0x30ec1f8850d09b6 0x3a238c64908e2 0x42532c23914ca 0x1e8e4ba80170f46))))))) (q (q (q (q (q (q (w 0x14340c085431849 0x13ec61181810f46 0x42238c64908e2 0x195c2af44a5894a) (w 0x1926266884e8abf 0xb423d1cbf51059 0x19a5fac15b02ba 0x11746184c238a12)) (q (w 0xbbc4844c31802a 0x1abe357896e9877 0x5d4088821b0225 0xddc1ca8ae91886) (w 0xfe626a83f882eb 0x1da261fc7190f91 0x178c2c94c43899a 0x2fb4623c23b188b))) (q (q (w 0x1aba624c57717d6 0x1f24394833f0222 0x11243a488f515c6 0x29942c985ed001a) (w 0xddc6248bf70476 0x1abe1c9838b0722 0x1c944de890912f5 0x178c2ca845b001a)) (q (w 0x46417e8bed0476 0x31262bb8beb061a 0x29462a185ed14a1 0x1c42357cc290d5d) (w 0xb34193831117aa 0x31262bb8c491897 0x97c13581d71895 0xb940c98bca9897)))) (q (q (q (w 0x1d2457187c912f6 0x464528896f0892 0x312c2bd821517ee 0x1abc135825f1892) (w 0x2bdc1fb8435085e 0xfe423e837707b2 0xe445cf850d09b6 0xe2c2878393034e)) (q (w 0xfe64ba850308e2 0x20c44248a4b0ff5 0x6040bc46af9146 0x31262bb83f682f3) (w 0x442a185e9094d 0x42625c3910726 0x30046254c4d894e 0x11c41fc83d307a2))) (q (q (w 0x281e50382709803 0x281a627c23b0b2d 0x1264280831f0636 0xe4462580110c22) (w 0xf4c1e88b9f02f2 0x30041ec847107f2 0x11c46008b9f189e 0x420bcc3f907a6)) (q (w 0x230a18dc3910a86 0x126646583d18c3e 0x133444889b9111d 0x5e4503c3d90c23) (w 0x14040c084a49803 0x165c5fe88dd063e 0xfc42bc418187a6 0xfe40c081791802))))) (q (q (q (q (w 0x26bc413417988e2 0xfe63268bfa8303 0x2304238c9551145 0xde461c44a5910a) (w 0x205c424887305de 0x25d24d7c85f119a 0x3409d4c018a06 0x314615786189897)) (q (w 0x2fec629c50d12e9 0x315e0e5883098ab 0x158a62ccc150acd 0x261c4424a819502) (w 0x215a62dc8a31182 0x31764268851130e 0x1d262fcc5b0c46 0x1e2440e4c61957a))) (q (q (w 0x1e8416c83791006 0x19923c4ca9118b2 0x2e444b38ae31882 0x21c2332c00d137a) (w 0x1f7c42e884706f2 0x344071878905fa 0xb443328075014a 0x13fc11a825f04c2)) (q (w 0xf643258a610b26 0x2af46248c0109b6 0x5e42f18975173e 0x2bdc1fb842f14a2) (w 0x26bc2ab8c5508fa 0x11f42f189751892 0xfdc2178ac518aa 0x178c23e8975173e)))) (q (q (q (w 0x318403342fd98aa 0x7da095c12b026a 0x8fc2c943f783aa 0x1e2613089f28ccb) (w 0x314c17e436f86de 0x1e8613082d085fb 0xb2a3efc49f0cc5 0xbf42bd4a6183ae)) (q (w 0x31063118856958b 0x31562f782350b25 0x167a4fac9f5181d 0x16a43c78991150a) (w 0x158c58e81c5066e 0x22e442488310ff6 0x1f6c46588a31182 0x844fa885f0f3e))) (q (q (w 0x34407182df0ace 0x294168821d012a 0x97c12e81f900ea 0x164c55e812b04c2) (w 0x18c2010c15f0496 0xde45734a17942e 0x21cc45c88490ff6 0xb7c1848a1710be)) (q (w 0xb441678c1f0656 0x8e40dc4a8583ae 0x15b43c7809500ea 0x6ec0e281dd03de) (w 0x212441885670ade 0x1d7c3ed88a31182 0x842e78a8513ea 0x2e7c62a8c3d02be)))))) (q (q (q (q (q (w 0x109c21a83d909b6 0x15e417a83f5085e 0x8617e8bfb158a 0x1c4408a830b034d) (w 0x109e0e881b885fb 0x343e4800f184d 0x27d62f78a8e885f 0x865fd89f90041)) (q (w 0x27e617382fb0fc5 0x2a162c8828d0b2d 0xb3a010cc010041 0x189c4624ac5860a) (w 0x3006188878095cf 0xe260fc37910c5 0x314c010409f813e 0x309e573885c8043))) (q (q (w 0x211260fcc1f1071 0x73a61ec86f06f2 0x158c2d58bc7978e 0x133460f4c538ace) (w 0x192a62cc6490632 0x318633187df0a86 0xefc1e1830b147d 0x3196311885498c7)) (q (w 0x912633ca9b0f8d 0x4be030812f00ee 0x21022f2c1590bc9 0x24aa634c837130e) (w 0x214441d886506f2 0x31b620389c298d7 0x192a0a7c14f1475 0x29cc41d4a3b8bc6)))) (q (q (q (w 0x20dc42288411086 0x31c662a806698df 0x1fc2639c62310a1 0x31d644588271332) (w 0x95630082550bf9 0x31de42a86271165 0x31e644e89d70fe9 0x31ee44d89d70fe5)) (q (w 0x31f6022830f0439 0xe2012c45b0049 0xc141654c7f8146 0x13344474c819772) (w 0x22e44ed88849907 0x276e46088a31196 0x2252642c4cd10c5 0xde44204c878c46))) (q (q (w 0x24c40d4c8990d6 0x1ffc17988348127 0x178c5eb4c8b908a 0xd3c5908b0697af) (w 0x32360078c16960f 0x1d42174c8f826e 0xb2a648c07700f2 0x2c22083c2d1020e)) (q (w 0x294c6144c93869e 0x136c5cf8a53944e 0x840bc897508fa 0x325e1218328992b) (w 0x228a64ccc691075 0x24bc4184a899512 0x315c40b4c9b902e 0x82e105829498af))))) (q (q (q (q (w 0x278e38d89e30e29 0x6e264ec61f1905 0x72c2554c9f846e 0x231441588111086) (w 0x17ac32a8c509943 0x2fac30f8ca098a3 0x328e0fa829497d7 0x235c17682ef1005)) (q (w 0x8cc105827091af 0x20840e588068417 0xef41078294994b 0x263c4474ca78556) (w 0x263e43f88111056 0x8260ecc1d10d9 0x11f40bc84fd13ca 0x32ae2a280109953))) (q (q (w 0x32a427d8025150a 0x11f40bc89e4804b 0x942868bfb09fa 0x32b60888310950b) (w 0x941ec8c9d185d 0x17ac5ab4c9d950a 0x15143268c0b0022 0x141c3958ca90a86)) (q (w 0xd743c54b57993a 0x2d5c0128a068f17 0x1dcc4304025950a 0x2134402887d106e) (w 0x281e30f886c900b 0x3132542cc0f1195 0xc8430686050466 0x2d5e1598ba918c6)))) (q (q (q (w 0x2792605c1f5084d 0x31365cf8c4f09fe 0x8dc190832b17d5 0x4e427f8c4f13c6) (w 0x8464a8c4913ca 0x11f42868b9f07b2 0x183425349e382f2 0x1fd2306c5e90c96)) (q (w 0x187c16d889d01ae 0x45446884a51502 0x774107821117be 0x8cc105829506ae) (w 0x4dc5ab80110bd6 0x143426d83d9189e 0x13542808bd50a06 0x2e7c1f8857d0566))) (q (q (w 0x2bdc4f183d30c1a 0x82e0bc802508fa 0x23021e9c5e311b9 0x1296451888512ba) (w 0x278c10583d317f5 0x31345fb420b8a1a 0x82c2bc83f10042 0x143423e817907b2)) (q (w 0x82e13382948043 0xf4e40381e71071 0x22424f1c00f1885 0x188c3244b57899a) (w 0x99c1e24beb985e 0x17ac3254bf78782 0x183630686530022 0x1842621c1d70199)))))))) (q (q (q (q (q (q (q (w 0xf6409b8c4f0c1a 0x1424033897f0a02 0xfec01282f515ee 0x2fac0bc847d0042) (w 0x159a0bcc02107b2 0x1842284c4cd194a 0x18361ae8c4f1376 0x19342bb80070a11)) (q (w 0x2232003c3fd07b2 0x245914509899a 0xcb44ee8a6d066e 0xb7c26688210fd6) (w 0x15b42b781dd043a 0x2c2c5598509127a 0x4443248c8518ea 0xcc462c40cf819e))) (q (q (w 0x16a40d68b0b18a6 0x24f42b1856f0ace 0x173c3248c850a12 0x2d5c06782bf16ae) (w 0x18e432885cf03f6 0x8a4130825d04be 0x15ec30888dd11f2 0x27dc09d8171000e)) (q (w 0x10d421983d90c1a 0x141c289801507fa 0x140408d872b0496 0x11f41fd802502f2) (w 0x1402003c02112fe 0x1c52010c011026e 0x1d9438b87291876 0x33e1358374804b)))) (q (q (q (w 0x21cc42482ff1211 0x5e64608817119a 0x91a135cb1300cd 0xcc619183270516) (w 0x6c21fdc06514f9 0x2e7a0dec1bd03c2 0x141461141e19656 0x10ce2f38b5e87fb)) (q (w 0x327a21ac00d12cd 0x1e2284c35114ae 0x11cc294460d91ce 0x14045cf83fd02ba) (w 0x192609c8b2b0646 0x1c5646389ef1195 0x228a38bca270645 0x26f246ec885080e))) (q (q (w 0x25ec39289671876 0x341bb83910726 0x23ba473c3930722 0x163419348ef86a2) (w 0x200417788328b1b 0x2084173883892cf 0x207c173883694af 0x29f61508600903f)) (q (w 0x1402577c67715dd 0x13b446d4af782a2 0x123624683aa91b7 0x158a591c1910aa9) (w 0x1ca5abc3eb0b62 0x2ae44704c2384be 0x1a038c90300e2 0xff2624c3d911d2))))) (q (q (q (q (w 0x49c02e4c4d8b76 0xd4019857280bb 0x316611d806698a7 0x31d644a83eb185d) (w 0x158a64ac4b90aa9 0x64c4e2855508d2 0xc840988c58938b 0x156c1e14c9d8646)) (q (w 0xe262f382af0712 0x270a135c74104d5 0x13fc193455b8cda 0x15341258ac8993f) (w 0x329639584cf0a9e 0x9f2654c4850ad9 0x32be2b18565157e 0xe9a658c00d1379))) (q (q (w 0x3272659c0870112 0x24bc4004cb5944e 0x16ec5cf4cb79036 0x12e40c585509973) (w 0x2f343944cbb91c2 0x1bec65d4bcd8eb2 0x32f62a68903090a 0x32fe11d81d704e1)) (q (w 0x32fa660c23b0b25 0x225265fc3570566 0x19a661c8851222 0x10cc0104b87970e) (w 0x32662c45d004e 0x22525a7c649169e 0x2132663c8851302 0x11743bb4cc98c46)))) (q (q (q (w 0xc2c0d183c69997 0x10960208424999b 0x333e0e8823904e1 0x11741eb89cf0ea1) (w 0x179e2f38664939f 0xb325e2c0171789 0x8560ad8bf5042a 0x179e01385e7001d)) (q (w 0x32fa668c35714c1 0x2ea464e4cbf8b76 0x1efc203842299a7 0x228a042c08b010a) (w 0x21c2aa4c7398e6 0x24444274cd58116 0xbdc1d04cd7909a 0xf8c2664cd9865a))) (q (q (w 0x1d26008874899b7 0xc8a66ec2330641 0x62c64a4cdf8516 0x2644481859f0df6) (w 0x338e09880cc99c3 0x33963f286230ff5 0xb62673c2430371 0x1b4c53e4ce985ce)) (q (w 0x3da53ec06d1516 0xb0c31840f78086 0x33ae2d3894f099e 0xb6a676c777173d) (w 0x33be272840d11ca 0x1caa678c4c70879 0x33ce182836514c2 0x1c9a67ac13900f1)))))) (q (q (q (q (q (w 0x2e9c31c4cf78a26 0x8ec56d4cf98a22 0x206c17d87e499f7 0x159413e856299fb) (w 0x3406058827c99ff 0x1af42cf899b03e1 0x17d458088e09a07 0x6542714b018bb2)) (q (w 0x7ae0f5856e832b 0x2642682c20111f5 0x9dc2ff4d07866e 0xb4213bc5d90ade) (w 0xff4130825f11fe 0x4ac18f83949a13 0x342e2d98894863f 0x164c1fe8d090476))) (q (q (w 0x313662685e30a0e 0xb42684c3fb17ad 0x56c0ae859300e6 0x34361fd85e31a12) (w 0x188c40089091065 0x31346864d0f9882 0x13cc21e4d0d8aee 0x344e0ae82149a23)) (q (w 0x33244424d159a12 0x343468a857c9a2f 0x343b44c4d989a 0x34361c98bff0022) (w 0x23aa68ac64d171d 0x34661c5864b09fa 0x1d82626cd151899 0x1514325476b8ed6)))) (q (q (q (w 0x31c1884d1b871e 0x2e1c0398a1505a2 0x16e42dd874106b2 0xd661f1855a80e7) (w 0x1ebc42788011066 0x24f42b1862318a6 0xb7c2adc9af1882 0x34540ad815d059a)) (q (w 0x166c2be841b00e6 0x1d02039cc4d0e82 0x1ce62680731a26 0x30e250ac38b1969) (w 0xf0c16f83771a1e 0x34541b18157078e 0x54c1664a15942a 0xd8c50a83051286))) (q (q (w 0x182c3a085b900e6 0x2762039cc4d0c12 0x1daa0a9c59304be 0x2bd40a94943801a) (w 0x26f20a9c0730bc6 0xe344bd80c51282 0xf0c26e82df06ee 0x69425e8437078e)) (q (w 0x346c5dc82b51626 0x2e7c03081530caa 0x15f4285850311b6 0x54e00380730bc6) (w 0xb4422e80c50ed5 0x10de0eb8abd0b22 0x10dc4a0c26108e9 0x19c65f85e31a2a))))) (q (q (q (q (w 0x10dc0328bd6886f 0x10dc0308b9e886f 0x1cc65c807302a6 0x96006802480e7) (w 0x194c26187910c31 0x444a141538bc6 0x15f40a983fa886f 0x27cc13089ba82a7)) (q (w 0x54c4a1c0610bc6 0x239c2398c9c82a7 0x29ac2f180270b22 0x1cac039815307fa) (w 0xb1440d49bd82a6 0x2fac2b0862f0c46 0x156e3fe89af0ab6 0x1cc4de857d0836))) (q (q (w 0x206c047884a8ffb 0x26bc3118c15137b 0x54c39587fc942b 0x11541a98c9c82a7) (w 0xe2c623859117ae 0x315461247fd8bc6 0x195468d8b13097a 0x15346324af58bc6)) (q (w 0x2c4c27188a29627 0x12a42f280a501a2 0xabc03b852b0a7a 0x914097864b18a2) (w 0x346c2f385931726 0x19545eb8bc50bc6 0x54c3fe872d15ea 0x1b744b8412f8afa)))) (q (q (q (w 0x1c6c3b48767005a 0x19240a9c7610e02 0x17962f18759198a 0x440a9c00d02a5) (w 0x17942a185450e37 0x1d6453583210482 0x1796329863f0bc6 0x311c0138c3f17ad)) (q (w 0x1d9e1c883930bce 0x150c2a284330e35 0x17943b387590c96 0x1caa2f2c0730bc6) (w 0x17962f2871b9286 0x150c29e8ad90b21 0xadc1c586190c96 0x15dc2f185e50caa))) (q (q (w 0x188c41945e5825e 0x250e4f48c408ecf 0x250e4a189e91181 0x2940c185e70ed5) (w 0x56c0ab894301a2 0x117422a84ff0a52 0x250e2f1859118e6 0x230257ac9871881)) (q (w 0x31cc57acaf5130e 0x345c31f89430a56 0x4bc2bb864d0ca6 0x133c2d949438bca) (w 0x2940538cc31627 0x2ba45c58abd0ed6 0x164c5fe845d063e 0x14f4282864b1736))))))) (q (q (q (q (q (q (w 0x15dc2f189430bca 0x56c0ba431f825e 0x13c43258bfd1a12 0x2bd20bac5e30aee) (w 0x31cc68b81750a56 0x4bc2bb8073063e 0x5d638d89430bca 0x192c18fc38d1849)) (q (w 0x195468d853d1292 0x9c56c44f18bc6 0x250e2f1864b1736 0x250e4a185430989) (w 0x29144a1850709e1 0x5d432a82b70c32 0x178c09785770bca 0x4bc6238b9e825f))) (q (q (w 0x13c66608b9e82eb 0x15dc0ba864d1429 0x12ac41945e580e6 0x1594311862f1036) (w 0x2e7c11a8c449293 0x188c4de4ad9825e 0x2ba60138436937b 0x2940fc80e318f9)) (q (w 0x4ac1638af5814e 0x6ec19f82f70ed6 0x26f440d884b139e 0x143c3078c410c46) (w 0x2e7c55e8ad915d2 0x17942be850b0bc6 0x1c097864d02ea 0x4ac57a49bd80e6)))) (q (q (q (w 0x273c16381bb0ed6 0x20c419682f7132e 0x26f4460887310be 0x142c55e8ad915d2) (w 0x1c2f1850f173e 0x15f4326860f025e 0x17960ba85e500e6 0x18644a185771429)) (q (w 0x164c2818b9f04ba 0x178c09780730a1a 0x5d60ba85e5148a 0xddc1c68c310049) (w 0x3092012cd1b0c96 0x12f401284fb13ea 0x2e7c13589430aee 0x179c39a85030a1e))) (q (q (w 0x195452285e31a36 0x5d43fe8175025e 0x24441618820804b 0x345c58986311292) (w 0x15dc2ad412f998e 0x1cc287812f0836 0x943a085b70b36 0xe443ac8076825f)) (q (w 0x9ae65c802482eb 0x156e2808a6b0b19 0x248c1c8831b02a5 0x150c53584fb0646) (w 0x1cc135855b0a8a 0x1d0409885e30b6e 0x16ec1fe8025025e 0x3c38c4073804a))))) (q (q (q (q (w 0x140422d87c9025f 0x346c325838d02a2 0x57418f83c282a7 0xc2c1e2415782ae) (w 0x54c2a1815684d7 0xe2c66941539a36 0x16e4039815302af 0x182430585b70e82)) (q (w 0x61a012c5e3004a 0x1fd442180738326 0x1fd20a9c86d1166 0xc6e43688b313ba) (w 0x2fea18fc02507f1 0x244443f43f9804a 0x335c313855b911e 0x312c00889cc8b1b))) (q (q (w 0x1434012858c8b73 0x257438e458d87f2 0x3c00680111786 0x2fbc3138c5c8bcb) (w 0x20cc2c089068bcf 0x189c42b8cb71002 0x19cc4dd832b1942 0xfe4012872b0b86)) (q (w 0xc7e2c68577063e 0x25f44ab81ef0121 0x22cc43f88431796 0x1f3c3c9875310da) (w 0x163645d88c71056 0x182e45d889d126e 0x101c2b982d513d1 0x227443f88430c16)))) (q (q (q (w 0xf7448d460b9176 0x176c2c089e90ac6 0x183e203857312ba 0x230444288491146) (w 0x186630f875f0fb6 0x194c32688d10c16 0x1c660a9889c8c17 0x212445180730ff5)) (q (w 0x187c3b5c8731172 0x1ff605387198e32 0x334461482df0612 0x142c125860b03ae) (w 0x193418f8025173e 0x330a305c57d0ca6 0x25c444749438c3e 0x1f3c3c9875310da))) (q (q (w 0x250c4a4c8c71056 0x182c4a1855a937b 0x2122305c64d004a 0xcfc650460f8c1e) (w 0x231c41589cd90da 0x241c2c0892e939f 0x23044188849102e 0x273e4e785818c3e)) (q (w 0x94326860b0aee 0xb3c0ea8b9e93bb 0x2a0c3fe87818f02 0x194c32688db0622) (w 0x1ff62bb8609000e 0x320c1acc2ed06b1 0x21b444788111086 0x22ec3e787930ea6)))))) (q (q (q (q (q (w 0x15cc206866c942b 0x212440b82ed03ce 0x1f6c46088731146 0x193430f875f0f3e) (w 0x1ff450a85770836 0x182c20d857713ba 0x13f40f0460b804a 0x2fbc299858c83c3)) (q (w 0x173c0bd864b06ee 0x21fc44e895d05ee 0x231c415886d1166 0x143401286191176) (w 0x187c62d417b8c16 0x5ec2c6c52b17de 0x5ee281850d004a 0x15dc2868025139d))) (q (q (w 0x944de417b82f6 0xd744dd461982f6 0x18643fec72b0b86 0x16044a44619863e) (w 0x9430c85770ffa 0x54a0bdc17b063e 0x30a416f8309014e 0x2e7c28581d719a2)) (q (w 0x2ca20a9c89d0afa 0x1bec2cf89030532 0x27142aa84b90df2 0x14d4299819315da) (w 0x204418d8bb50fea 0x54c20d857711b6 0x22cc44e88c71892 0x1f3c3c9875310da)))) (q (q (q (w 0x5ec18f80250be6 0x29c3b541538a1a 0x30a416f83090533 0x142c30f81d719a2) (w 0xa6218dc57d173e 0xc4454187810c3e 0xc6c2bb8c4911b6 0x54c286831f02f6)) (q (w 0x19cc39541538a06 0x156c0bd89430533 0xc6e012860b02a6 0x106c0a980251429) (w 0x228a18dc31b0aee 0x37448245818c3e 0x1f2c04287b68c33 0x1bee2bb8942810b))) (q (q (w 0x182c0bd829902a6 0xd64617476b8636 0x21cc44a88171092 0x1d7c3cf87db1182) (w 0x1dac2be841b0c3e 0x182c0bd829902a6 0x14ac5f741538636 0x173c5fd838b0c96)) (q (w 0x22ec2bb887f12ba 0x19542868025113a 0x177c2b6417b82a6 0x1b9c1f683cb126e) (w 0x16c448180530e12 0x72c4978ad50392 0x1f3c4158bed05f2 0x22ec4088aed0ea6))))) (q (q (q (q (w 0xf0c3038d188393 0xd3c64988eb147e 0x106c619838b0392 0x132c2f9817b0afa) (w 0x195428688c7113a 0x5ee281802502a6 0x22120e4c0251865 0x2bf448d431b88e2)) (q (w 0x192c2958849145a 0x101c2e785db0ae6 0x230444288a312ba 0x7241c5861f0ebe) (w 0x19542868577010a 0x241a1acc17b02a6 0x192c42484718b9e 0x230440b81e10bb7))) (q (q (w 0x5ec32a850d0c3e 0x54c0e4838b06b2 0x726313885082f7 0xd6632584711085) (w 0x14ac2a78ac90a99 0x24dc4088aed06b2 0x2d5c26783e90aee 0x231c4598c830ab6)) (q (w 0x1f3c3a9888f113a 0x11c632a85f31176 0x187c46085db102d 0xbbc336455b8caa) (w 0x138420688490bb7 0x1d7c3cf88c1102e 0x156c2958c670c3e 0x160437d857d0836)))) (q (q (q (w 0xe2c0bd802508e2 0x54c3968153063e 0x20442bb887e863f 0x22ec44e835912ba) (w 0xd6632a864b0b9e 0xd644a185770ab5 0x14f439683f90716 0x5ec0a98025063e)) (q (w 0x47635b811c804b 0x9a0a9c773108d 0x178c5f240278e82 0x94609417b8c96) (w 0xd662db871a863f 0xc7e012831f184e 0x9a1fcc45b19d9 0x2f94013c45b15ee))) (q (q (w 0x23341c88393086a 0x2f92238c025063e 0x5ec3048605179a 0xc7c46684710c92) (w 0xe440f0417b804a 0x1d0409884e888e3 0x5ec4ea8bdf0866 0x2caa012c025063e)) (q (w 0x5ee1c8872b09fa 0x9618f87fd0049 0x24ac40482ef1075 0xf4c16b8838863f) (w 0x10ce239850087a7 0x312a2adc16d0a75 0x1d20a5c1710296 0x192a2bec3930c92))))))))) (q (q (q (q (q (q (q (q (w 0x22fa302c5eb071a 0x17b42c8415382a6 0x3104460460788b6 0x181c240878c8c13) (w 0x182e01285ed08b6 0x277a37dcbe71195 0x182c5fd4709808e 0x64601894e8c17)) (q (w 0x3401d800f006e 0xe3c1d983af0022 0x2d6a1d7c661071a 0x1ddc22e866518aa) (w 0x13d410880588767 0x3094653829500b3 0x285c19583b304c6 0x142c2638b9f0562))) (q (q (w 0x1ddc22e84191892 0x35c3584211973e 0x2a2c49b84e50aaa 0x15940e282770f1e) (w 0x20cc502881b068e 0x1cdc3ba87af10a2 0x30846328c0f0c46 0x164c03a85c9012a)) (q (w 0x57c03d8397199e 0x285c19582b10496 0x24dc51a86028767 0x206c1a382771516) (w 0x1cdc3ba87af10a2 0x32043118b25181e 0x285c1d9859b04da 0x92c0af839703f6)))) (q (q (q (w 0x2e7c285877708ba 0xef2108c63b0422 0x84462043b38562 0x15e43058661075e) (w 0x1f22108c0250af6 0x329a1d7c38d071e 0x8d414a826f00b2 0xac41d787c918aa)) (q (w 0x1e3c2724059973e 0x35c16d8b1d03da 0xd36071834c8e37 0x20c4173871b0ff6) (w 0x1d842e480951842 0x1f6c3af8abd0b26 0x1ddc27f845d0a16 0x1dae0af807b173e))) (q (q (w 0x109c38d80950ec1 0x1d7c185820f0ff6 0xcdc545420f8fb6 0x6140cc85550ff6) (w 0x20c4173820f077a 0x98c13682771902 0x57c3b5859b04de 0x212422e841900b2)) (q (w 0x23043cf875f0eee 0xebc45188b910be 0x2e7c158824b0a16 0x2b40e7856680b3) (w 0x1acc36f809d07da 0x239453e859f023e 0x1d7c35581ef1236 0x2acc2b787db0f3e))))) (q (q (q (q (w 0x22e42b6840d081e 0x18ec02c411f9146 0x3124465850b098e 0x15e42bd86610422) (w 0x2fec281860b004a 0x213c675881a80b3 0x14a410a8c0f0c46 0x83e50b832b1226)) (q (w 0x84612b81490691 0x33ac5ab84cf142e 0x216c3d7884f129e 0x8561cb86230e6e) (w 0xcde012866100b2 0xb9c16283151345 0x344c41883158e42 0x244c617806707c6))) (q (q (w 0x1f6c3cf875f07f6 0x109e44a88a3126e 0x30d218ac3e30629 0x109c424460b860a) (w 0x15ec19b88c110be 0xd2219bc02500b2 0x3c5a1471b84ae 0x9442ff476b801a)) (q (w 0x1e065c485ab0aca 0xcde5fd863b066d 0x12dc3018399142d 0x2e541c086710dfe) (w 0x2d5c2b1893707c6 0x2814428883304ee 0x216c3d7884f1096 0x1ede3118c530e6e)))) (q (q (q (w 0xdc623a826106e1 0x942bc841b0f6d 0xcdc32b854900b2 0x336c5cb49439882) (w 0x1d7c45189371092 0x225442f87db0f3e 0xcdc32b887300b2 0x2fea02cc9431182)) (q (w 0x103448d43378bda 0x25261c78c2a9287 0x17b44dec45b0f19 0x1f924e7c50b17f6) (w 0xbb448b881b11b6 0x212c428883305ba 0x285c311862f1892 0xe344a449d586ee))) (q (q (w 0x1642bc864b13aa 0x2e524eac025139e 0x103c1e585ff0732 0x1ebc42588511066) (w 0x24f42b1856d10b6 0x3104311862f18a6 0x173c01289dd942e 0xa842568a3293bf)) (q (w 0x253c2ff85fd04ae 0x1ebc42a8a0504ee 0x3104311877510b6 0x277c1cb81fb142e) (w 0x30ac0af85cf0af6 0x944e789d50bde 0x83c2bd49cf97f6 0x83e01289cf17f6)))))) (q (q (q (q (q (w 0x83c2e7821513b9 0x2fea107c025139e 0x29c5554215937a 0x13b446d84dd1062) (w 0x21cc17689170ff6 0x31242858215075e 0x192c45183771092 0x217c02c80250af2)) (q (w 0xfb42b14215841e 0x47c2cf85ab0dbe 0x1fea08fc7db0f3e 0x33a4178883111b6) (w 0x7bc08f83851346 0x103c2068b971236 0x2acc2b7856d1146 0x1e7c3af841b1892))) (q (q (w 0x132c46088b90fb6 0x15e410a85cf1092 0x94465857b03f6 0x2fea08fc20f10be) (w 0x85642f8849084e 0x14d4213c78111c1 0x103c206891b09c6 0x212435581ef1146)) (q (w 0x173c559856f0ada 0x22e408f8895042a 0x1e7c3ed88c110be 0x15ec10788cb0ebe) (w 0x14144de411f804a 0x9408f8bfb041f 0x346c1c68c2a842b 0x192c10a8c410f6e)))) (q (q (q (w 0x47c28185490836 0x856012857900b2 0x1e062a487b71881 0x285a149c2931291) (w 0xff415883c30656 0x2fec2f78c2b033a 0x140c20d87810526 0x47c2bd8215066e)) (q (w 0x856012857900b2 0x8040f780dd159d 0x2e5c16b82d907c6 0x83c1d7887305da) (w 0x24dc5fd862718ea 0x192c45183771092 0x1f6c3cf875f09ee 0x14ea100c89510be))) (q (q (w 0x138c2f787c902be 0x21240f7891b17f6 0x15bc2b68337081a 0x8042e788a3126e) (w 0x1d7c3cf87db1182 0x47c2a48503042a 0x16601284f700b2 0xd2208fc45b0eed)) (q (w 0x2d4c41942018f5e 0x10cc4f8420f9002 0x1ec2f840a38146 0xf5c03c421580fa) (w 0x19ba149c4a3093e 0xbdc5498ba1156a 0x213c40d884b0c56 0x2e5219bc7370f5e))))) (q (q (q (q (w 0x20642b3893707c6 0x20a43b688211046 0xc52251ccb3132e 0x21946428315926e) (w 0x20d4431881d0f03 0x1ede43587790f66 0x1dfc4438b991071 0x158c1f583e1111a)) (q (w 0x1a0c36682a30b52 0x6bc11686cb0d8a 0xe8c1638319028e 0x139c6598cd9065a) (w 0x2dbc30c82d8835f 0x208c40c8a93126e 0x6bc414876d1042 0x24ec65984a309ce))) (q (q (w 0x222c4e280bc835f 0x1aa434b866f1526 0xc6405ec1250d4e 0xb1c13881470452) (w 0x336419682970746 0x2dca116ccb30496 0x2a4c49b8b6f0ac2 0x20844118819099a)) (q (w 0x8b4414882d0eda 0x24ec65984a30376 0x1e24479422d8496 0x278a30cc72b0a26) (w 0x1c040168769062a 0x1c945718bc312f6 0x1e044314315801a 0x21ac3bc87b3106a)))) (q (q (q (w 0x1dc43d5827c8ef3 0x307c1bc8ab5099a 0x24ec3bc822d132e 0x20641bc822c8ef3) (w 0x1d404a8779103a 0x315455e831502be 0x13dc39586330c6a 0xc62116c8d11276)) (q (w 0xcb466c81af04ea 0x116c22e822c835f 0x13dc19b861915f2 0x1434012857f0c5a) (w 0x34066422d80b2 0x9d60eb8c55023e 0xb2c060821b1a21 0x296c3bd807505a2))) (q (q (w 0x2af413a807d098e 0x18cc31a81d7000e 0x2e3c39585110a26 0x942bc822d000f) (w 0x25ea10dc0590a1a 0x2f2116c44906f2 0x139c65982c70132 0x2a4c49b811c817b)) (q (w 0x208441181cf0536 0x2f4414882d0eda 0x128c65983a109ce 0x7bc56840bd9276) (w 0x9d632888ec823b 0x1f8a10dc0590436 0x128e41c88191312 0x2f23bcc63b0435))))))) (q (q (q (q (q (q (w 0x299418a40bd828e 0xe8c05e81ae862b 0x1dc439040bd858e 0x30f41bc84cd1616) (w 0x265c0e280bd183e 0x47205ec93b0f6e 0x20642b789370d56 0x1e9c3b688211046)) (q (w 0xc540af80bd1052 0x24ec125857f09ee 0x98447c833711a2 0x13dc3bc88f30656) (w 0x940fd857f0c5a 0x86c2f785ed0b9e 0x1cac2df85130a1a 0x18ec5c740bd80b2))) (q (q (w 0x86c02c80bd023b 0x164283805904ea 0x212c14f820e817b 0x6be42b885b1002) (w 0x2f601280bd0af5 0x83e4a88b1b1059 0x5422b813b0a01 0x1c84504421b80fa)) (q (w 0x1ebc42788591036 0x986011877510b6 0x167455f8ab519fd 0xcde03e8c1a862b) (w 0x1f3c3c98083111d 0x268c41c40838046 0x22343bf87bb110e 0x2df4313808288af)))) (q (q (q (w 0x246c29a84e28107 0x9dc47e893715a2 0x16741f185d10d56 0x213c42c883310a2) (w 0x215c42d87af10aa 0x2e62390c0230eea 0x21b444e884307c6 0x22ec3e78793111e)) (q (w 0x184439086270046 0x214403987e48e43 0x1ce42a884b1066 0x1dc644d85d1113d) (w 0x1de643682ed1085 0x1c823c0ca0910b5 0x164286872b0496 0x20a390c025017a))) (q (q (w 0xd9c679826113da 0x1944286872b0c22 0x15ec05e80590e42 0x64c3fa4083804a) (w 0x245c3fa40bd9166 0x1dcc4094261913a 0x1c8645e886f108a 0x1f923c4c49f08c1)) (q (w 0x213c40d884b016e 0x189c40840b790aa 0x20ac4cb886c8f6f 0x23e631388c291db) (w 0x16602c85070105 0x1c2bd40839826 0x1e28685070af2 0x2e4266827d03fd))))) (q (q (q (q (w 0x20bc1968949899e 0x1ca404a8847000e 0x1e6c30c8af908ba 0x224c42e80250fae) (w 0x2af402c88710a1a 0x1e041872b0b7e 0x1a30cc0db05b1 0x73a003c08304ea)) (q (w 0x2e468046bb8d76 0x2b9a4d1c4cf0e53 0x1e02c885d000e 0x23641bc86191291) (w 0x1e6c2868893108e 0x21c4417832d0fae 0x20c02c88a110ba 0x309c0418007023a))) (q (q (w 0x9d4041400780b2 0x1e02c8c27000e 0x20ba02cc6450a01 0x85468d408385c6) (w 0x22ec30f88c085c7 0x22141f489da8c8b 0x99413382d09293 0x273e0078c08937b)) (q (w 0x275601e807919e1 0x14024eec4810b99 0x20aa3c4c0150f12 0x1c8442d49df8b3a) (w 0x79c0e582048e43 0x22ea102c8351006 0x22e24f1c8570c4e 0xbac4e449ed964a)))) (q (q (q (w 0x205c62b89289393 0xcb458749299092 0x2856313886c93e3 0x20e24d3c59d134d) (w 0x221c43187eb1392 0x28b663d88408fd7 0x2a4c5d08aaf19fd 0xb1c55a80b11467)) (q (w 0x188c3af879f0fb6 0x17cc1968c1105ee 0x21ca51acb790afe 0x321c51a8a3f8c46) (w 0x23e3d2808e946b 0x1dd4425881b099e 0x1ebc42e884f10be 0x291451a8bfa948b))) (q (q (w 0x2916313888e946b 0x2c1431387cf1465 0x283c49c862d0be6 0xbdc1638ab50162) (w 0x28545be8ae7065a 0x15ba49cca35148a 0x17762ee8a1583de 0x2e8449b89910b3e)) (q (w 0x2ad44cd8a5b9526 0x216440d82f71066 0x213c3ba88511096 0x1cdc3d7885710ba) (w 0x36456049399272 0x28ce5198ba10002 0x24e651a83591271 0x14c4c886f71a09)))))) (q (q (q (q (q (w 0x2a4c5d081c51a02 0x167467f4a358162 0x299646487d70f36 0xf3c27085330899) (w 0x29ae2eb88e0889b 0x1bcc47d840d0899 0x16a467f4a7d9322 0x7340e28d0114fa)) (q (w 0x29f619682c7058a 0x2a0e2ec80090add 0x1d6c53e80b1058d 0x228445f87d70f36) (w 0x13dc464832d1126 0x17640f54a7d8afe 0x2abe0c5854e83d7 0x23644174ac98a6a))) (q (q (w 0x2b3c5798a7c959f 0x22dc417887115ce 0xea249cc9391126 0x23ea53ec0870112) (w 0x2b044c885d700de 0x2e8467f81c50b52 0x1e0c3df87431506 0xcb416380b90162)) (q (w 0x1be4cb82f71576 0x1a2a1bec37d1571 0x180a55cc4d316d2 0x94412c89a90a96) (w 0x18042a583a69353 0x2c04568837b0536 0x16ac0008add0a6a 0x1ed618587b48a97)))) (q (q (q (w 0x264447081eb11f5 0x9d44624acf9206 0x9bc4d94ad18c4e 0xeae23383aa9367) (w 0x236256ac07f1719 0x119c24648d9857e 0x123632a860488cf 0x5d2302c5c31809)) (q (w 0xbdc33c41758bde 0xe6e007839a95b3 0x9a529c06514a5 0x443b540278a86) (w 0x2b9e0328b9c8ed7 0x802487c01d121d 0xda40a042018e6e 0xda601b89d48283))) (q (q (w 0x2d3a17ec4ed05f9 0x4421749d58272 0x115e39f845695d3 0x1c213fca9b04fd) (w 0x15a45b940719966 0x37406d8bdc95db 0x19cc3a24af585b2 0x16fc62746738cb2)) (q (w 0x28de1b18a3695ef 0x502487c087121d 0x11c17e41418026 0x7e00f827e85fb) (w 0x9fe42e82bf1271 0x240a49cc5ab1679 0x2a4c49c8afd95e6 0x188c56888cc961f))))) (q (q (q (q (w 0x9fe42e827f15a3 0x296627784c314b1 0x9fc589c5071825 0x2c6e007876884ff) (w 0x34008800f0e39 0x269e2e889a68e3b 0x374594c68f11c1 0x340088b1a967b)) (q (w 0x186c23d86149637 0x13840f6878e88f7 0x23f25a1c99b12ae 0x193414c4b4f9236) (w 0x1cac31989f48533 0x18d453049f589f6 0x27243fc4b538e56 0x21744238b530612))) (q (q (w 0x54c40a4b5390e2 0x18dc438885d16a6 0x23344508627118a 0x9fc417885d186e) (w 0x88c14281f882a7 0x2b4442e4223844e 0x1ca4162415382a6 0x2acc20683ec84ff)) (q (w 0x3432142c95d0ada 0x340c36f4ad18722 0x15b42b78285081e 0x5d422e859896a7) (w 0x820bac5ef0482 0xe4c224402188ba 0x842be4b5b8722 0x325c5b4c07b0a8a)))) (q (q (q (w 0x4e42744b73826e 0xe4c5b9417582ea 0x2de614d85fe89d3 0x153a591cb231205) (w 0x10342b64b7d831e 0x49e3548126970f 0x2e261bf829b074d 0x1a2a5c5cb2b048d)) (q (w 0x2c145704aef95de 0x16b41d0854d1206 0xb742fb85f50b5e 0x16b619f85d914fa) (w 0x1224501ca030bbd 0x210a54dca9b0a9a 0x19a5c6c8490c3e 0x2ffc5b94b939226))) (q (q (w 0x2925b9c175001e 0x30625ccc0c101c6 0x2da45e14b9b801e 0x187c45c4b9d96e6) (w 0x29c46114bb59166 0x2f366118320978b 0xdd25ebccf719f1 0x16744224bdd84de)) (q (w 0xb8416c4be59086 0x2ce659c850097cf 0x22d443d89951165 0x1fc44f8882690f7) (w 0x27c642a888b10d2 0x110c2208477098d 0x7740dd822088ef 0x2fb637f84b897d7)))))))) (q (q (q (q (q (q (q (w 0xc9a601c5130e71 0x1dcc4064c0599be 0x203642a8869107e 0x1d4c3c987cf1209) (w 0x18c03085cc9813 0x1ec03e80209837 0x192464b80748043 0xc9a010c021026e)) (q (w 0xff2610c26317ba 0x171a613c1371656 0x345434c2f8482 0x1662543c011001e) (w 0x126c21d4c358516 0x30fe30f88729873 0x39607281a90305 0xc9a0d4c4331309))) (q (q (w 0x4e40d44433846e 0x8ec2dd85928353 0x2e2e5c58328930b 0x20ea622c4e1113d) (w 0x1ec5c54c4789c2 0x31264d986169717 0x305e007800d182d 0x2e2e09b83931715)) (q (w 0x86e28081510435 0x256a625c45d1519 0x30924adc9b304da 0x212a626c5430a8a) (w 0x30c26e4a3f947e 0x8d4152829498a3 0xe5414787bc854b 0x8b45c847bd866e)))) (q (q (q (w 0x25f64be8aec98bb 0xda5b4c07d16d1 0xfe263ac00d0022 0x5d45718c7b8bda) (w 0x150c6554b6996d2 0x11de5998476990b 0x143406581e10c91 0xe4c09b80e483c3)) (q (w 0x2cce26b80a481cb 0x5409c857d01ce 0xd5c12f83268afb 0x18c4fb4c879852) (w 0x16602c84611672 0xaa42628c490649 0x2e7c28584fd0466 0x23142d088cc80c7))) (q (q (w 0x118630f89cc864b 0x21244188c570955 0x2d2a2d0cca10c3e 0x314643446188c2) (w 0x27de2ce85fc939b 0x232c45c86671109 0x32863118cb69893 0x2a823beca7b0ef9)) (q (w 0x15345648191095e 0x22e445188730a9e 0x29ec633875f0f3e 0x272442444af9a2e) (w 0x2ce2550c8a310e6 0x2c7c1624ca7826a 0x32840c086230c5e 0x153430f8aa28303))))) (q (q (q (q (w 0x14ac286874b17d2 0xc8258fcc330a7a 0x8f6007823d17fe 0x227443f8c6d1021) (w 0x31b630f8bff9176 0xacc113826d0c2d 0x1c742e7895c9943 0x305a655c7251786)) (q (w 0xabc23d4c17990a 0x18a65ac5eb0caa 0x14f42a185eb0722 0x15142a18c1680c7) (w 0x32de06482d2982f 0x305c1398063095d 0x2e7c125850d0a56 0x18e58f80250a7a))) (q (q (w 0xad465a8cab08f5 0x2e7c2a280630caa 0x2c7c012853d0a86 0x22c433388bc80c7) (w 0x255c3d144af90fa 0x25744424b1f98de 0x29d416e4c179146 0x17c2655cbe90f46)) (q (w 0xc8411982370526 0x192c3248cab144e 0x120c55845f180c6 0x29b40a3818b012e) (w 0x2f9c54381ef058e 0x32cc5f0833f1796 0xcc5da8be90f46 0x30744688b1f18de)))) (q (q (q (w 0x37449b897c9563 0x1e4c44e887f1186 0x2dd430f82d91176 0x31bc176808517d2) (w 0x30742f8837714ea 0x92c286850b0cc2 0x257443f45f1973e 0x12945f0861f113a)) (q (w 0x221430788c6894b 0x23043af87db1146 0x25f638785de8c1f 0x266c49b895f1405) (w 0x187c44e882b1086 0x21450388d118a6 0x17cc252860f17c2 0x88418480448c1f))) (q (q (w 0x7741598a6103ae 0x270c2b98817163f 0x228c4428849080e 0x2c7c2b94bb59182) (w 0x21fc421840717fe 0x2ed45f0861f113a 0x17c4012860f144e 0x17c6286850b173e)) (q (w 0x18c32585cf0949 0x2ac2252c50d0cc2 0x12941bb83910726 0x2b6a252c50d0996) (w 0x125430b825d04ce 0x4e40d487890a02 0x143430784a484cf 0x69c0258cac892b)))))) (q (q (q (q (q (w 0xb341c98bd503ae 0x289c5298c871852 0x17c426a84db092a 0x12562858b9f0a1e) (w 0x9dc2aa80dd0d61 0x27a449b84071356 0x227443f88c31546 0x314c3a5861f068e)) (q (w 0x2fa43d18be10c62 0x12961cb8c6f14ea 0x17a426288ef0c39 0x9432a82b50c96) (w 0x143425245f18716 0x2e7c28584950be2 0x31b463744a580c6 0xc8412f8c8117d2))) (q (q (w 0xe2c1a885f1094a 0x142c5cf8063092a 0x18e2868bfb0a1a 0x18c24ac50d17bd) (w 0x261c5e140638a06 0x12960ba871d0e4a 0x17c66328667181d 0x187642e850d1821)) (q (w 0x16543c4c25d0c2d 0x14ac2528c5e8f47 0x18c2a1850d0a8a 0x2154333885a894b) (w 0x1f1632887c490ff 0x212429983dd1729 0x1e7c45c88a313b6 0xa524d5c08510e6)))) (q (q (q (w 0x2e7c1538235141a 0x2142506c8a3080e 0x26ac624495592aa 0xddc68b875f1357) (w 0x198430485ef0c96 0x18c25281750a1a 0x2a7459a8aee9547 0x20cc25a84070a6a)) (q (w 0x21543ba88511096 0x17c46078aeb0c46 0x2ff42cd80851546 0x19843048d170c96) (w 0x12940ba850d04e6 0x25522f8c0630bde 0x14343048a0d0c46 0x8d414a81dd1a2e))) (q (q (w 0x17c41c68b9f054e 0x18c0ba85ef0a1a 0xe4c1fc8724854f 0x17c603184a50c96) (w 0x17c42f684e90e49 0x239a2f8c0630a1a 0x15e463a803b0442 0x9b41c983f9047a)) (q (w 0x13c43258bdd04d2 0x2e7c286866100c2 0x17921fcc063094a 0xfe42e785ed09d2) (w 0x143415386610be2 0xd4464e43f980c6 0x2e7c03283f90716 0x26ac30443f980c6))))) (q (q (q (q (w 0x257456c85ac89e3 0x188c428881b1096 0x18242788c65181e 0x23441bb893b1a2e) (w 0x143433084a50c96 0x257445144f187f2 0x143427886090b9e 0x257442845ad87f2)) (q (w 0x18242e785ad0c46 0x345c1fc850d09e2 0x2942278c3f90a1a 0x86c28584170992) (w 0x105e252806308b6 0xf742b9891b13d1 0x212420386670a66 0x221445188cb13b6))) (q (q (w 0x1824042875f1172 0x9dc1f38900894b 0x28141a381fb1326 0x2e7c1258a170126) (w 0x206c20384b5083e 0x215439b885110b6 0x33243118085072e 0x13c42868609094a)) (q (w 0x3244fe409387f2 0x1f245e18b3512de 0x31ec4bd871d0a1a 0xd5c0328c9d0726) (w 0x4400c8063173e 0x19842f88c7b16e6 0x327467d838b0726 0x2e7c03283570a1a)))) (q (q (q (w 0xfe604982a700c6 0x270c4c8818f0081 0x2e7c2aa824b0962 0x1a2c2cf88490cee) (w 0x305c21185d70bb2 0x232c0af84b5080e 0x1e7c45c88851146 0x23043e4875f0fb6)) (q (w 0xfe42868417054e 0x12961fc8c41031f 0x1a2c12886b716f5 0x264c13b85650ae6) (w 0x281441984070a66 0x21543ba885110fe 0x2146078623057e 0x12c609a8500810b))) (q (q (w 0x35c1788b1d12e5 0x12940428cc889e3 0x105c0c78c2b02be 0x21604983f9054e) (w 0x24e2f18985173d 0x3154031418f80c6 0x2e7c3a08abd086e 0x18c1ac85e30a1e)) (q (w 0x2140138085031e 0x1e242c9402780c6 0x2e7c2858741098a 0x94013807d0a1e) (w 0x9e03180850bc6 0x165406285c90f41 0x1fc22d821b00f2 0x140c0134085957a))))))) (q (q (q (q (q (w 0x63e2748434804f 0x18c0ba8c7b0a1a 0x9e013861d004e 0x18e1c685ef0c95) (w 0x23f42ff825116f5 0x17444fb421b8ba2 0x25ba153c8cb1182 0x12421f43f993ae)) (q (w 0x1e1441844178af6 0x22e2252c6fb0f3e 0x11a42a644c58a9a 0x11c62388bfa8b5b) (w 0x321464645e58a1a 0x14342a285430bca 0x1794238800c8bcb 0x11c628685430a8a))) (q (q (w 0x2302245c48b0755 0x289c11e45e58ada 0x64c17581868be3 0x23043848714830f) (w 0x18c230eca751936 0x29d430e86b792c2 0x131c5cf82330722 0x142c28684ed00fe)) (q (w 0x2d3430e4709804e 0x230446385d114ea 0xc2c348461d9196 0x204428480470562) (w 0x253c497838b0376 0xb7430f88c310da 0x29d45cf80271696 0xd4433045098a1a)))) (q (q (q (w 0x1872348c64b0642 0x9c28684ed0a12 0x24bc33e45098e12 0x230c42185ff1566) (w 0x1d2c30f893d0f9e 0x2d2c16e834713f2 0x2a406a461d8c62 0x1ba4252859f0822)) (q (w 0x1c541e583ed0dbe 0x26e40f784ad0966 0x17444fc856f0bfa 0x20c43fd88c11092) (w 0x1d7c3ed879f1172 0x2a653a88c71196 0x98463c816f149d 0x187c3e788c31086))) (q (q (w 0x27e45f082dd18a6 0x2a4189861d12a2 0x92c013841b0996 0x14242868a75173e) (w 0x2a62868a750fa2 0x3561c981371655 0x15f2054c0a90929 0x125601384ed0026)) (q (w 0x3372252c01106d1 0x183460c45098722 0x142406a850d004e 0x15f60548b9f06ae) (w 0x85c26b8219092d 0x28a4614838b057a 0x754007832104e2 0x85e1ab8509046e))))) (q (q (w 0x85c2be81391399 0x17145cf850b01aa 0x2a401388db0a1a 0x136c4788c28842f) (w 0x85c1fa850d14ea 0x29a2054c0a9004e 0xf5459c42178616 0x2a461942bd8936)) (q (w 0x13b41fc40a98a06 0x345e1850b06d2 0x5d44bd8b73190a 0x150c29580a9004e) (w 0x1abc50d0a8a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372529668),(3,128108004597946),(4,292766964886396967),(5,12628761323979081256974991411682344964),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,270246767524896803),(15,2271870064389243246587865330974741),(16,76170997605355808047456415),(18,16175145179),(19,14698586312),(20,1153043564290695358),(21,436899197473005593),(22,106663500726279),(23,145140366901257),(27,106663500726409),(28,106663500767378),(29,113261375971486),(30,109414427410578),(32,145138219417609),(33,145140367032329),(34,13423018121),(36,11275534473),(37,13423149193),(38,131954281685163),(39,4169459609948582846505),(41,15089778950057228369924),(42,1139541013624791229),(43,1071986469458370723),(44,70730351788226114873671831),(45,18777313034759424133576833969275584516),(46,5719862363128656155833301779791891),(47,3578961115063435575316),(49,1153050712122859695),(51,13691617436),(54,14942214005766452543494),(55,2454451367624149528023047069982773),(56,92796677174373202453330539077414905488675096538169348),(57,67706930285896635718762516),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,53332421566534),(65,810713907450011689),(66,39549320105166630940858937533779058861),(70,959366237774971033),(71,309521582963627666902186328070),(72,16118471665027722502496899308154044420),(73,1085496717511139515),(77,1270064574820999191),(79,106663500767381),(81,8634076146023695310995),(84,131957100601557),(89,562980743303897113),(90,5704491033),(91,554661217752677431302473334806),(93,10182836931263069331474),(94,8634085116382598930465),(101,7969952814327376576658),(102,64080005230591513344573586),(103,9298023808193998921884),(106,120409074016415),(111,1582161660512826952449269436645382),(112,10256777031044749778962),(114,4543809462791189899692043245125778),(115,10604445847),(116,10604437650),(119,463924094040727625),(123,79792683087205787364483097),(131,977384485380456601),(142,1139542113136631989),(143,1071985918628978861),(145,1270046982970499095),(147,14757800614821955338267),(149,589330793994154389098380648603),(151,7600842271575453442169),(160,9335034398176925941915),(162,981897980142665818),(165,927843789497966747),(167,9445602264933326889115),(169,120410751844472),(171,1058466322647097531),(180,7969822188495894118536),(185,1139513522209980564),(186,129207314636975),(187,102815747006615),(188,1135012670488936510),(189,1139533315969605807),(192,554655172902191401077251743800),(195,3579060199205053341716),(196,118477608298068373619736582),(198,188186834760201105790816354310),(199,76170997591837862138331256),(202,2292152473993226904346548179763204),(203,10625756950164884652056),(210,1008894837821505688),(211,1008911880453079196),(212,8634076146023695605907),(215,72542633564363948510609444),(219,102266125508775),(222,463899901496205347),(227,139103993340097),(228,12483125334),(231,10773132750418941878306),(236,94569275629730),(237,103915929772194),(239,5839118358),(240,542283027060451535774639620248),(245,62129319567395),(248,10846928735012546469922),(249,10847144907794660253730),(251,783719804926460067),(252,11678310562),(255,292766964819337252),(256,460536666566192133118213062684),(258,58034637911416916545019912),(261,71938096881094993976311974),(263,8855491096656617046064),(264,1541621604640814286538346405691396),(266,131957436268703),(267,65289410719595254227607702),(269,722991139082044855525206032421),(273,8560118005452407849096),(278,7600923345164905734203),(286,927844889882026142),(287,1058459173606678686),(292,1053946229137195179),(295,1342130966160039973),(298,62129789599789),(304,8633760831917707952183),(307,40047780601113116739883625595343839379),(309,77378373754329416634466457),(314,139103993290945),(315,62129655570479),(316,562985691240636452),(317,499930348118155272),(318,210470662604424519479910858758),(319,210470662862764518648861294598),(322,802219301670078151718691569733),(327,113262516822174),(329,1076474123549687954),(332,139104395944117),(336,11215908654132681343016),(337,11216124826914795126824),(338,71939757092565227463319718),(339,1135039055815073872),(348,1080961229026328744),(349,594281343638898662748470952072),(350,8634076146023494377626),(366,68726725025845),(369,9445813958307418218655),(377,4169256928722958065705),(378,9298167941526634266821),(382,4543787174429467893747834472808596),(394,279806790780409890753910800390),(395,873800593164091483),(397,1135017065582485542),(399,92367097610302),(402,138554169557101),(408,8633923006041897058458),(411,113812339941562),(420,1541621604640814286542195166150660),(421,2515206977083842388215272709423108),(422,959354142140342419),(427,72543814322645900084150459),(428,139104396075227),(439,626469599635503999223128817820),(440,76171108344352201986490524),(446,3578961117264740810783),(452,5192893616666457123424463413010607),(461,76473302905775407905489054),(466,35737886433325),(469,1486237360290619461),(471,1135020368748601468),(473,58337681405931763935813792),(474,51682885427231),(486,2089320948200522271119745751318532),(488,131957099831408),(489,7822176148620734611512),(493,101553901355202757373001760),(495,5704884291),(498,46734210809923),(502,11953868503918762827842),(507,6678505076137185837219),(509,138553499222189),(510,15101288620),(512,34156176159148650839605280),(520,12027664488512367419458),(521,12027736546106405347394),(523,72543223927744803563176088),(524,13826056386),(526,436900845800972357),(528,47833655304200),(530,9740241199025571037208),(531,84566687501061220858190601412097134244353205055045636),(535,76171182000725206135717956),(537,846779545894019226),(538,113261375897720),(539,9298086856939111989406),(548,927847088032825408),(550,6693457641813151671963850465902659),(555,7821797832506932183096),(560,1053947878001934461),(563,1486240109874995269),(567,8560212598639050645640),(568,128657827520725),(570,1071985916615409820),(571,594281344819634416248291893384),(573,633898146676441619514552549552),(581,1486237360089260101),(582,132506050896047),(585,7449796687),(586,76170517976497994748878995),(588,138554573144176),(592,14966907074),(593,116560313385014),(594,326708295009493469916860592242964548534418),(597,544968543952085028),(599,1080987069293838430),(600,999919527356784787),(603,12396644407632502292552),(604,12396716465226540220488),(610,1135030259721945168),(611,1080987069898670284),(612,1080987069898653896),(616,9334926305739763105938),(617,14124629597067598885097520321049706500),(627,292768064398008357),(628,9298217479472395280543),(632,64636165721648543925964090609563205638),(634,123156108132504),(644,103366643802285),(650,15101239468),(652,122608164495519),(658,7859218298442515480729),(659,3187055),(667,954869236425367636),(669,237713202851774099552966148102),(677,19685683811729995131810935867736046249611315728343258393264132),(683,1071985918897512661),(684,77380587588830130597200053),(685,237713202851774099552496386054),(686,46734613487686),(687,8302034751047790502041),(692,884741),(696,16039862310),(698,14647174204573161676866),(704,16912310358),(710,138554170400968),(719,14351918195407746891782),(720,9298212954429740490812),(721,7181344845),(726,53332622811205),(729,116560715817044),(732,4746633558828223189341617905713308),(734,954869784503271444),(736,139104395894965),(739,1071985916682657962),(740,102266259726501),(749,20106662702720855225334605857175945220),(750,58830784749615),(754,138546787500102),(755,128656283746398),(760,7600977395508804083870),(770,9335137999663073337517),(771,129758144454863),(772,16912957542),(773,918840439003750548),(775,76171219020317442864218233),(776,131957100544068),(780,391847256200241171),(789,1801508027783397434),(795,140754468823221),(802,16913350758),(804,9298158932676165722259),(817,128656686538949),(818,8781713157804248031390),(819,62128917299273),(820,53332622417941),(821,14647012050793696116740),(822,17115270955029689704737737296297639940),(823,14794631044877875544068),(824,15089787958356128956422),(825,139104395993269),(827,3252489),(828,3578961118364051087389),(829,1139539911093215405),(831,14610163604140780027908),(832,14794640053176776130566),(833,14942204997467551956996),(834,1819522426292879418),(835,14630715499),(836,12483125350),(837,14610172612439680614406),(838,1751968431882321978),(839,1769982830391803962),(840,5111761503278429337685700109508778),(842,292768064398073901),(843,3252501),(845,3350805),(847,151099661696032836200064473421676856606726),(849,3186971),(850,3219739),(853,60480052191267),(855,1135006072345428030),(856,193137990638882247014594314246),(858,3219749),(859,855786744947122284),(861,15089670863666976956450),(862,3186983),(864,3252519),(866,3186987),(867,3219755),(872,3285297),(874,3350833),(875,436899197472923673),(877,138849662660683214131357996978021152636932),(878,106663500726277),(880,3219781),(881,3252549),(882,2662705),(884,3187015),(886,3252551),(887,3318087),(889,3187019),(890,3219787),(893,1135039063197188132),(894,3285329),(896,106663500726289),(897,869297544769216676),(899,116560715669588),(901,1080969476370210990),(904,64382716206256697879199880),(905,873800593164091450),(907,918838790139060378),(908,76170960720860013924909076),(909,1541621604640814286538346875453444),(910,927851486079336520),(911,1053948976305422442),(912,1080969476168810608),(913,12080996517),(914,113261375897702),(915,139104127639708),(916,25692219556204164505796614),(917,16980336812),(918,139104395944129),(920,139101912703165),(921,8120606725),(922,139104395894977),(924,139104396091548),(925,130307833209004),(926,1153060609002741948),(928,132507057873052),(930,16980385964),(932,1008919577906888800),(933,15033917536),(934,16980287660),(935,30830486434547406045691932),(936,1085498367852232860),(938,53332152934431),(940,1071985916682657955),(942,1153060608667246785),(944,1135013769598091388),(945,14462675234789779685392),(946,106663500726326),(947,12483272758),(948,954869784503271508),(949,8855364992571938938989),(951,7248125993),(952,131948845293654),(953,463906499706937385),(955,130857655943341),(956,1053947874042003513),(957,1058466322244468931),(958,9298212961028018700456),(960,1080966172331425828),(963,8707921659766498492578),(965,9334908288042316177562),(966,9298240007917838893258),(967,2089303612203088261587729672962052),(968,1071986469458288813),(970,119859250700378),(972,14631256189),(974,981868287690989591),(977,596759038729742039197922443437),(978,3136185203653248942086),(980,2515281261344770740849067579015172),(982,7181082669),(984,72845197051658138817970329),(986,70125113998057619821199513),(987,128654135222312),(988,11073986673),(990,574462213715251956607731613832),(992,70125667485964718849933448),(994,139103993241793),(996,1135020367473262716),(998,138553095848043),(1002,138553095847995),(1004,131956429430987),(1006,76171182081805395611517137),(1007,131407344656581),(1013,954868684320047163),(1022,139104395944123),(1026,900825491073990728),(1030,8265006138416190775392),(1039,900818889641361465),(1085,8855491120852114341973),(1088,1080973869248602183),(1127,864790092622274615),(1128,105565196853305),(1129,864794493554991161),(1130,756671262214266934),(1131,105564391546937),(1132,12885368885),(1133,959377234703327385),(1134,1135017065582485575),(1135,15033172059),(1136,14462598659850004201478),(1137,1582191371073917402547305542893572),(1138,2089281327771555914135819929124868),(1140,1941572),(1141,869299194237984922),(1142,70729244807894571682324516),(1143,1067459227311104173),(1144,1351788),(1145,1153060608599883932),(1146,113261375897751),(1147,139101912670389),(1148,131957099724859),(1149,14351864145614343290884),(1150,62129588461606),(1151,1220693),(1152,1541621601013594069809542570573828),(1153,14499483139698522718212),(1154,1582216129875072045039775274549252),(1155,60480052191273),(1156,463904850238169129),(1157,51682885541955),(1158,8389533756),(1159,29319255323512129057988617),(1160,696393),(1161,130857656082637),(1162,139104261865660),(1163,391847256200241177),(1164,8191340768108928786603),(1165,2089303614319446410256819423412228),(1166,18776927656597554358921924727409786884),(1167,68727060734025),(1168,103366240927781),(1169,1071985917487964323),(1170,5704851492),(1171,117269973957713831009583108),(1172,9297969753449839370260),(1173,92364748603448),(1174,1153060608667033781),(1175,7248191529),(1176,56630956449871),(1177,972894621258915876),(1178,56631224819782),(1179,6912925775),(1180,7583735853),(1181,12080054277),(1182,5),(1183,60480052387913),(1184,1071985916615434396),(1185,2089303614319630877697556518928388),(1186,106115422920858),(1187,696325),(1188,9298240000218908033109),(1189,1139515171880214682),(1190,77380144655278989020307616),(1191,8389533732),(1192,1080992565509873716),(1193,13355565159),(1195,292768064330965030),(1196,279808000149081972489715122208),(1197,1067470222897094829),(1198,60480052453449),(1199,61026653888559),(1201,53332421566496),(1202,1736709),(1203,837761897788293177),(1204,1139516820946329748),(1205,68010047216050380687458440),(1206,9445818460806728720560),(1207,927837191354384408),(1208,309521582963627666901850701828),(1210,14228693186),(1211,9298023806540972490790),(1212,119860593516738),(1213,113261375897654),(1214,15053047628335269134382),(1215,14228742341),(1216,7248453705),(1217,544982288182976537),(1218,1085498367852109997),(1219,56631157776457),(1220,5704687641),(1221,131956026089584),(1222,391847256200241183),(1223,8634031099580316450922),(1224,14315015698961427202052),(1225,508966138030923824),(1226,62129588314185),(1227,544971292999589924),(1228,46733808017433),(1229,391848905400557599),(1230,98966449619093),(1231,977398229745705124),(1232,292766415063523360),(1233,3136257270044453634054),(1234,391843957598109721),(1235,508965588677959753),(1236,34155733500341276325027877),(1238,139104395993275),(1239,1135012671697256572),(1240,14499438098204019703812),(1241,1941693),(1242,53331683188761),(1243,508960089106292761),(1244,7584178244),(1245,139104396083388),(1246,99517682000020),(1247,7248453709),(1248,292766415130648598),(1250,53331481862169),(1251,959370086870974617),(1252,391848905669009433),(1253,7248388169),(1255,8855365003568129228912),(1256,53332421566544),(1257,508967238280683561),(1258,623988883263422019092392083603),(1259,51682885427225),(1260,7859177769894965215396),(1262,138554573168812),(1263,1053941276435390516),(1264,4169256925423215099912),(1265,15704997990),(1266,112162938249370),(1267,68727060938832),(1269,959370086870974611),(1270,16913268832),(1271,62129588461638),(1272,67707668182699881750790240),(1273,1139541563380416668),(1274,9482765993800017600687),(1275,62129789821008),(1276,83571004350517),(1277,463901551636062230),(1279,105565599539264),(1280,508966136890007593),(1281,277332120402480537225142599686),(1283,128655746375744),(1284,7584178212),(1285,53332421566486),(1287,15704178747),(1288,7583670308),(1289,4169428084752130941001),(1290,60480052191279),(1291,131953878605884),(1292,102266661855284),(1293,128655344173108),(1294,981894675970039877),(1295,981894677178040405),(1296,128657491050555),(1297,14630608950),(1298,292766415130648614),(1299,112162871140533),(1301,1139515171880214698),(1302,10201383006),(1303,131957302050973),(1304,77380144857966264442167465),(1305,92798047644383608701784103369119057341873594619183108),(1306,9683596958211065330326690527593347666986861117444),(1307,106115020071065),(1308,7969898772228406386757),(1309,1153054011530395838),(1310,138554170310740),(1311,138551351525440),(1312,119860995530836),(1313,131399223705648),(1314,128657088217147),(1315,128657088274516),(1316,65289410679062857581273236),(1317,391847256133115929),(1318,1058450378654703779),(1319,2292187139033561434403867447132166),(1321,855786745685713044),(1322,60755311598650549368701076),(1323,954862085169905721),(1324,72846340934452039373889689),(1325,1193230078913638362362287433212173662105419780),(1326,12684599404),(1327,8560262142083779338376),(1328,846777897163530409),(1329,1153060609002922172),(1330,72539976877387333704581138),(1331,30790016966703),(1333,970579147049783329211019296774),(1334,3578961118364319522841),(1335,7969822190145497145480),(1336,8633891473697612832933),(1337,508965588677877833),(1338,138554573144173),(1339,8389484612),(1340,15705260157),(1341,15704998013),(1342,35738154893329),(1343,981897980142665853),(1344,128651249614902),(1345,4169428067158132719663),(1346,138554572750960),(1347,1053955574180593789),(1348,16913350742),(1349,2292152470062705267505270049783812),(1350,8191340768108593004690),(1351,8781713157803979694253),(1352,98967321780281),(1353,696397),(1354,62128917299277),(1355,1541621599501957116888347532460036),(1356,7181017129),(1357,277332120402566132007415562246),(1358,4169450602749328105513),(1359,14315051718962084749330),(1360,1135012667535613977),(1362,508967236401635369),(1363,53332622811209),(1364,14026547294),(1365,292766415130632212),(1366,972894621258915881),(1367,53332622712863),(1369,62129789739085),(1370,382841706212925469),(1371,382838407678042141),(1372,947887850003094863999823411633983974864371716),(1373,3578961116714783645727),(1374,1071986469458256035),(1375,5704687635),(1376,115708965801159593283899495581450191814660),(1377,499930348118155300),(1378,869294245227561108),(1379,14462751801482010001480),(1380,53332152950815),(1381,544971292999589929),(1382,115708965659177771275718529090860410257412),(1383,1260132313013666219597906757123945458846187524),(1384,954876383519531092),(1385,5842017337770796250433802786242581),(1386,932356736383549611),(1387,51682885197843),(1390,51682885148691),(1391,1067456477927940244),(1392,970574310756137012088499470342),(1393,927840490963058740),(1394,490928097672495149),(1395,1153060604975882388),(1396,9298239990321558831172),(1397,62129655504975),(1398,1260139118661004635894923645913445309326950406),(1400,960675626698579776166997131268),(1401,5704687645),(1402,2089303614319446441791364811325444),(1403,1139539911898521773),(1404,1157564208428966090),(1405,53332622712861),(1406,118780098065932558729871364),(1407,508967237542584389),(1408,7950984372632046650567571154272262),(1409,9777116656828877504516),(1410,712711),(1411,64080189725060445274079378),(1412,959372836119945369),(1413,7584202769),(1414,62129588052009),(1415,14499649795426401517572),(1416,123709353328730),(1417,123709756489848),(1418,20605244888168064547345541649697734660),(1419,70125667436420724566597785),(1420,270246767524782099),(1421,954876382378442836),(1422,30790016950294),(1424,869297544567750809),(1425,973050190281255911930487504900),(1426,15033409632),(1427,963140927015837300539846164486),(1428,2515281261344844527826462063067142),(1429,104466155413658),(1430,76169411041232688092774554),(1431,103366643761309),(1432,292766415063523350),(1433,977398227463749779),(1435,274854729019061305799199555590),(1436,8634076146023695663258),(1437,959370087072440473),(1438,168797668089361917484829327573879842013190),(1439,8389140525),(1440,864796144299262107),(1441,140211955365107706171598968904925029990404),(1442,1724175665335251888982071854546948),(1443,14124447072712326717601454937149063172),(1444,7248076835),(1447,18777515913331472540855935208326823940),(1448,554662426678488025538321612936),(1449,84566687701793790932905803350810754877836309777481734),(1450,77380144655277889710039200),(1451,8389304397),(1452,77379554359468630516039833),(1453,927847089173913664),(1454,77380144848943669944123561),(1455,1071986469458370735),(1456,8265118742702741332105),(1457,574471885896671213276527886505),(1458,508960090314432585),(1459,4169450585156001128495),(1460,623992812272367291835004239924),(1461,4169459609949052608575),(1462,5704753181),(1463,382841706615603229),(1464,5704917069),(1465,9298217479472395280547),(1466,68726725025821),(1467,4612194960923569881133),(1468,508967238280683567),(1469,88255385108873683681992741),(1470,53332622417945),(1471,508967238280945743),(1472,102266661724212),(1473,128654940790836),(1474,810714457205800985),(1475,60480052453443),(1476,4169256925424154697760),(1477,1053962721878622367),(1478,16913350710),(1479,1153060608600137909),(1480,927843789497942074),(1481,1071985918628692124),(1482,164713781164942721221635172343550213931012),(1483,164713781164942721221635158832751331819524),(1484,815238954064486547),(1485,9298212968723794608274),(1486,76170997591837862138331222),(1487,14698586284),(1488,3758530605),(1489,14630756438),(1490,139102516650171),(1491,139101912670395),(1492,112163139592379),(1493,65893504672012992762839186),(1494,725115278295793720),(1495,139102516650165),(1496,1153060608667197621),(1497,14631256171),(1499,105563317805113),(1500,112163139592373),(1501,56826302738952798155849876),(1502,131948576686116),(1503,1080961229026295973),(1504,138554170212424),(1505,113261375897686),(1506,1053941830285353125),(1507,1541591888941272553707278082113540),(1508,12064512921968861904900),(1509,4611978786491785977888),(1510,855787295844139173),(1511,70125519893996081396629640),(1512,193137990638882247014325854214),(1513,6936804533563641110676),(1514,1269911),(1515,1153060608600137915),(1516,112713499459779),(1517,16912416875),(1518,9298226471827102138524),(1519,16913350776),(1520,15704498278),(1521,131957099511876),(1522,131957099700278),(1523,292768064330965014),(1524,1135039063197810812),(1525,8560081976653508829221),(1526,15053047611840715653192),(1527,128656283091038),(1528,508965588677615657),(1529,1135039063197548668),(1530,12148048029),(1531,9445602264933327020192),(1532,102265185853589),(1533,16913350842),(1536,7084364968206871494804),(1537,139104396091611),(1538,103366643802266),(1539,9298212968723794608196),(1540,579387977797812130688010534940),(1541,788225053955530915),(1542,846776247090618516),(1543,131953878605936),(1545,16912957560),(1546,837768498012176421),(1548,76170960639785325699514514),(1549,138554573168797),(1550,1080992566852714560),(1551,954868679756472379),(1552,623993415739035821730203664538),(1553,11476992165),(1554,1135020368278700190),(1555,1013430325433819295),(1556,918837140468826260),(1557,927843789497942141),(1558,105015843971218),(1559,1071985916682657967),(1560,8670969634170376544442),(1561,128657559036090),(1562,1071985917487997103),(1563,12483272824),(1564,70125667467950870230540484),(1565,544992183921860649),(1566,1080969471201894459),(1567,138551350878272),(1569,64080005230593712703373458),(1570,131948912296006),(1571,6308806710),(1573,71032583243123724316295314),(1574,1135029716342227118),(1575,1062978718233223341),(1576,972894630654976147),(1577,843783),(1578,129758144094381),(1579,1135006073419169829),(1580,1058458075168858268),(1581,138551887888478),(1582,7600923351763050020927),(1584,9445786928462243078334),(1585,633893007081312119729128022171),(1586,123157785583712),(1587,15033155601),(1588,109957471723574),(1589,864793394311512120),(1592,1062978718367342748),(1593,16912957526),(1594,927837191622869129),(1595,128657894359136),(1597,129207314849999),(1598,495234050795114205149765337240),(1599,106663500800151),(1601,128657088397380),(1602,122610244935854),(1603,7527113854721228750996),(1604,105559961886779),(1605,72542633483240881168760885),(1607,5111746642254896061063819489927314),(1608,9298239983723683659844),(1609,959372836052836505),(1610,101553901355193411524165664),(1611,1058450378587398298),(1612,13422542902),(1614,8670956115124821655739),(1615,986399931442356394),(1616,596759038582046463027678879880),(1617,71938096822548198619160739),(1618,344402145212244401486457354453520616652804),(1619,70730351788226114873450643),(1620,60480052404303),(1623,3984879555028526956550),(1624,927837192025522216),(1625,35738289111057),(1627,7859159753297432445081),(1629,4371403417024303444512576232959259943127613446),(1630,10231593175417248251390275869612305034063055470596),(1637,1071985918628880557),(1638,77379554359467530467483801),(1642,794641),(1644,4464404833902310891568),(1645,696387),(1648,1248973773637594820365643699342456467914539012),(1649,4442372646602786243496596137533586),(1650,138550948593688),(1651,1058448727910678691),(1652,544969643463712790),(1653,68727060734005),(1655,17115575208501882678234295197388374020),(1658,8080606256072827879579),(1662,6862999526923884249145),(1663,32644133314793692962357254),(1667,7869763110936541615660325146853380),(1669,138552693702740),(1677,1153052361188974751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2176902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda64fc8b850fc1 0xf5603b82351815 0x20ba1fcc5ef0aad 0x313224bc8d911a2) (w 0x14341ab80a907f2 0x126e20c843a86af 0x10622abc56f0c11 0x137421d80c31896)) (q (w 0x15f6003802709da 0xe342e2c30f043d 0x9a420b8ca303ea 0x1dc332841904da) (w 0x8d42f780271896 0x1ec0ba857d000e 0x10ea11ac0a900fe 0x39c20c84ff1666))) (q (q (w 0x15f411a80150eee 0x5d42f784c7000e 0x2e7c013807f00f6 0x1292073c0a90a16) (w 0x9c63d8b7309d2 0x15b430442358152 0x11743bb85cf094b 0x131c21d83ff0832)) (q (w 0x116c546457d800e 0x8d42be860d80fa 0x142c5cf802709da 0xd5c07380a90a1a) (w 0x18045b582a08afb 0x13c454585cf0d9a 0xddc3aa81e70d22 0x2cc48b82db163a)))) (q (q (q (w 0xb400c870101ae 0x25ec5e182fb0dba 0x1f243a487250022 0x8ec4b78b69086a) (w 0x143463d8b7309d2 0xd5c0738b9f0496 0xbec4d2461d8152 0x228c3fd88311092)) (q (w 0x20cc67e89a48cfb 0x19f431188510fca 0x6e40ee8c130cfb 0x1d420b823903a2) (w 0x2e7c0138ccb0832 0x1834612850b098e 0xd5c073861d0152 0xbec68346918a1a))) (q (q (w 0x20c442484f11566 0x22e442f88a30ff6 0x1c26465875f0fb6 0x20cc278834715e1) (w 0x1cdc40d88510fca 0x303c50b86231616 0x1824278c70918ca 0xd438acc130e13)) (q (w 0x57c34885cf094a 0x14345cf824b184a 0x15f430e860d01ce 0x31422bec0a906ae) (w 0x13a4006461d89da 0xbec48b469198f6 0x228c3fd88311092 0x1f94525883285f7))))) (q (q (q (q (w 0xbec311881b10a2 0x2a408f800c85f7 0x15ac27288a28eab 0x188c3d78a4e8eef) (w 0xe5c0688777181e 0x192c3048661014a 0xbec01983770e12 0x4d460982fb8cfa)) (q (w 0x2e7c125875502be 0x187428680e70d22 0x2a41ab80270afa 0xd40af87148eef) (w 0x173c2f684a5001a 0x39c3488b9f0496 0x9c2be861d0a1a 0x126a38ac0a906ae))) (q (q (w 0x2674280845b0fb2 0x1c543bb449b89ae 0x39c34880070936 0x15f400a861d0a1a) (w 0x39e01380a906ae 0x644a781bb1851 0x8d400887c909ae 0x5d463d8b7309d2)) (q (w 0x8d6286850b0152 0x312c20c83d5082d 0x11d44cf43d580f6 0x10640ea82390876) (w 0x2e7c2878ccb00ea 0xb3c10681b88937 0x105c03a81d70472 0x12922bec77b087e)))) (q (q (q (w 0x135c2be44a587fe 0x126c2e784a50876 0x183426383d5184a 0x142c5cf8235000e) (w 0x236c05483570a1a 0x275211ac02701ce 0x2b7a1eac17518f6 0x2a8442f449b9366)) (q (w 0xcac50b8ce5094b 0x3140eb860b13d6 0x131c20c84168afb 0x105c2f68084882f) (w 0x3141ea849b0afa 0x39c46d8235002a 0xd5c5cf850b0a1a 0x1992073c0a9004e))) (q (q (w 0x10ba11ac07711d2 0xd5e2a2854302ea 0x150c62685ef0469 0xfc428683570a8a) (w 0x2a407383d9004e 0x17bc4748592846b 0x2a4648800f047e 0x9c07383f107b2)) (q (w 0x23a455e423f8a1a 0x30543118c5686af 0x11dc02383d58ace 0x105e00383d909da) (w 0x173c2b7803309e1 0x57c1ec860906ae 0x105a1abcb9f0496 0x8fc28684e9046a)))))) (q (q (q (q (q (w 0xd5c054802701ce 0x8fc27480751826 0x39c1f880a90a1a 0x8fe0548c7b004e) (w 0x8fc2a283f90019 0x1a421abc0a90a86 0x31545cf43f982ea 0x39c1ec80a911d2)) (q (w 0x3427f834c882f 0xfd4054811f0f1a 0xfd42878067004e 0x136c17d442f804e) (w 0x57c09a8b9f0496 0x2a411f83f91826 0x2e7a17dc0e706ae 0x8fc21782fb0eaa))) (q (q (w 0xbee20b850d01ce 0x11c33e80330e11 0x92c26a847707aa 0x17b4006815f173e) (w 0x304c00382fb0b9e 0x1434054823f07f2 0x39c1ab83d9004e 0x18f45c74033882e)) (q (w 0x13ec24d8a8e847f 0x9b44f542fb973e 0x17bc17d435784de 0x151411a80c5001a) (w 0x8d601980a90a86 0x1dc332895b0b99 0x143463d807b0bde 0x2a401383f107ea)))) (q (q (q (w 0x1364106847685f7 0xb2c16881b903ee 0x18411c81d508ea 0x13a403a8b9f000e) (w 0x143463d83d915d2 0xbec054802707e2 0x7de0738033046a 0x143463d83d915d1)) (q (w 0x39c01982fb0152 0x6e40ee8556841b 0x1d45cf823903aa 0x7dc2e7820d09d2) (w 0xfc40548c7b0a1a 0x7de01380e70066 0x2e7a106c3570b99 0x21600685ed010a))) (q (q (w 0x135423b857d0091 0x1f409a8b9f1732 0x1c1068417010a 0x8d40fb850d07f2) (w 0x9c07383f50066 0x1912019c5030152 0xc3408940858ae6 0x74410f40a985fa)) (q (w 0x39e154857703ea 0x2120e8c0470441 0x1684023844107fe 0xc9416e8870810b) (w 0x13b4042882f119a 0x21c44da87f8810b 0x10e411385a1116e 0x12a4042830f03c2))))) (q (q (q (q (w 0xcac4d980cf0c2e 0x8cc14a81dd0a12 0x9c012850d0722 0x143c238848d0bd6) (w 0x2160198b9f0552 0x1292067c4ed162d 0x33c0f0cce514f6 0xaf4246850d0efa)) (q (w 0x214546850f0276 0xcc012807b08e2 0x13b405440cf804e 0x2fe40f080a9834e) (w 0x33c00a80a31672 0x1ec246850f010a 0x1434238802700fe 0x12f461c40858066))) (q (q (w 0x118449488308147 0x29c0748112819f 0x111402380cf061a 0x13b40d38b9b097a) (w 0x4dc1c989e4819f 0x143c28680ce8227 0xcc0138025010a 0x4e40518500819f)) (q (w 0x44c06740a38352 0x94276850b0146 0x33e23880270066 0x2f741318c9f094d) (w 0xacc6508617085a 0xddc0bc413b897a 0x168419584610642 0xc94497881482f3)))) (q (q (q (w 0x8dc0bcc179105e 0x12421f8415007a 0x7d409d80ca83eb 0x143c0128b9b097a) (w 0x28a065c30f173e 0xcc2868027092a 0x143408980ca8147 0x28c067850b010a)) (q (w 0x9c019802508e2 0x17a40728b9a8197 0x33c28780a30196 0x11c401980250a1a) (w 0x42c22040cb810a 0x4463a81a5007a 0x3541e1823d077e 0x143c5cf82b506a2))) (q (q (w 0xe2c051864b0bd2 0xcc01280cb0caa 0x30cc0428471004e 0x32e65385b8810b) (w 0x1abc5408a7704c1 0x236448b40cf91a2 0x20bc45087f9108e 0x3a2067c377019e)) (q (w 0x308413340e58c92 0xcc2868bd501d2 0x39c11881788217 0x5e2073c30f00ee) (w 0x129c11b84291942 0x39c5cd84bd00f2 0x14343248b2b09fe 0x2e7c1f88033004a))))))) (q (q (q (q (q (q (w 0xc3c01383f50226 0x44c08580a9019e 0x942878b9f09b6 0xf64019850d08e2) (w 0x2a6013808507ea 0x17a428081a9191d 0x143405487df0bd6 0x2141f884710066)) (q (w 0x1c42054cc33004e 0x4dc60340cf808e 0x192c63085e90a02 0x12341ec850d0716) (w 0x172a073c0330caa 0x12f44b68613056a 0x42e32a87df0cc6 0x21405480e717f5))) (q (q (w 0x1c62042c4710a1a 0x1260248a6105be 0x1112054c5f11831 0x12605384d70092) (w 0x30a424d82650c2d 0x142405484bd0092 0x28c05485e9144e 0x143451380d50a12)) (q (w 0x2e7c2388033004a 0x9c04288db0a16 0x21446d81e08093 0x1262868049004e) (w 0xc4401b80390e21 0x75c0ea8139034e 0x30a464380d5059a 0x185a051c027144e)))) (q (q (q (w 0x1c4424d82a90862 0x2e7c28781a70b72 0xfc402c84db0a16 0xfdc12482d080b3) (w 0x5c403a852503aa 0x2ce402c807b026a 0x136c0518033004a 0x142c013804907e2)) (q (w 0x11c4042850f173e 0x126c4de861680b3 0xcc0128059097a 0x2e7c013804909b6) (w 0x29ec4d74059810a 0x17a4280814b0a4a 0x143402c87df0bd6 0xfc426d80a30066))) (q (q (w 0x2e7c28580270092 0x78423880850a1e 0xfc426d80a30a1a 0x2e7c28580270092) (w 0xf0a024c0850a1e 0xd841c580d509ea 0x236c5cf82b517f6 0x195404280270a1a)) (q (w 0xf0a02cc0330092 0x25b4065814b185a 0x14042878b9f056a 0xfd40738bb90216) (w 0x123432a805907e2 0x9423880850092 0x126019850d004e 0x1661e18101077d))))) (q (q (q (q (w 0x1852042c74118e1 0x143c04240a9856a 0x21601980490a16 0x30aa049c0930065) (w 0x116c3d140cb8716 0x2af421b40d5897a 0x2e7c287874101aa 0x214049850d0bc6)) (q (w 0x1240138033004a 0x87c0c089ae81cf 0x172412e834d061e 0x304c2c981f911a2) (w 0x24c07380750256 0x214012850b0a1a 0x143c3a08abd1996 0x2e7c01980490bc6))) (q (q (w 0x136c26b84408127 0x1a440518c75007a 0x214285850d09d2 0x1d0406a8abd1996) (w 0x178c0128b9f0a1e 0x24c01380330092 0x2142868c248147 0x2e7c287874101aa)) (q (w 0xcc02485e3004a 0x27aa013c0a3004e 0x1d41b885930b92 0x143404980a3004e) (w 0x1d0455e8ccb010a 0xcc02485e30a1e 0x19540544027973e 0x143c5cf8741004e)))) (q (q (q (w 0xcc02485e3004a 0x21ec44540278a06 0x21d4539888c8067 0x1e2a024c8871122) (w 0x2fba042c72b09fa 0x14ac0428be90c3e 0x122c2b140938722 0x24c2f340a38b0e)) (q (w 0x189c42d40938a56 0x2d4a06ac8c30153 0x28244dc85d1038a 0x218c446859d125e) (w 0x39e3bf888b110e 0x134c11585d30145 0x264406c86c50de6 0x138c3948af304fa))) (q (q (w 0x26e41898b0509c2 0x16742b485a30f5a 0x1042080ca09038a 0x2bec25689910dd2) (w 0x1dc443289ef13ee 0xf8c080889b1132 0x26e43d685a30ad2 0x42e63380e70b3a)) (q (w 0x2bcc49c8a930f51 0x42c447875319d6 0x23ea085c31318ce 0x24745a4899101b2) (w 0x2bec20784e3053a 0x15bc5598b870ada 0x20744148823041e 0x1cbc413895113be)))))) (q (q (q (q (q (w 0x319c085882b0eda 0x2a4c3d68cbc8227 0x21bc4168c4515e6 0x1e5c3ab88b51186) (w 0x319c13981131122 0x4e658289a28257 0x219439482f71555 0x26e409c878310a2)) (q (w 0x39e63380e71412 0xbdc1968a35058d 0x22ec42c88ed15e6 0x1d4c3c9889d10da) (w 0x286c63380e7111e 0x39e139812b01aa 0x153209cca45109d 0x6c40e0890316e2))) (q (q (w 0x266c06d878f11c2 0x39a09dc40f15f6 0x106c013852b09ee 0x8ac05140938126) (w 0x14c34186f70d96 0x29943d685a30002 0x22fc2e887d70eb6 0x1384051c8c90b3a)) (q (w 0x228457d827309ee 0xc4c01388930a56 0x22dc417887102a6 0x24e0138093118a) (w 0x212a0a5c62710a9 0xa7400541718c4e 0x274c2ff8b491236 0x10342ce85d111fa)))) (q (q (q (w 0x2bec2d189371102 0x24f402484e109c6 0xcc60e84af17de 0xa7435d400b98ce) (w 0x274c2ff8b490dce 0x26e42e888fd050a 0x2244446859d1412 0xce445888f10c6)) (q (w 0x2124024c937169d 0xe4430f80851182 0x215c024883282f3 0x5e40c0c6270093) (w 0x251c63389b907c6 0x24c15f803309c6 0x232a0bcc0270a56 0x187c49b85a3194a))) (q (q (w 0x319c0bc88b5117a 0x251c139800b0836 0x14ac04982bf0066 0x70c2b24179804e) (w 0x2b3c3c785ab034b 0x6a620680dd01b6 0x2bec49b8a931086 0x230c459886d1176)) (q (w 0x13842718b0502f2 0xafc1398033128e 0x9c2958c670126 0x104414e8bc88127) (w 0x16741f184ad0bfe 0x2bec4f789f71566 0x1dc44328be3134e 0x221c44c889d113e))))) (q (q (q (q (w 0x319c049889b0e86 0x23f2049c0270a56 0x201a0bcc9371286 0x218c42788211596) (w 0x305449241c19126 0x189c4c741e1909a 0x70601381c103c2 0x183a0f0c4e118e5)) (q (w 0x5ec5ef809302f6 0x11ec15681c083eb 0x942f585430c9a 0x7d45fd81f50126) (w 0x24c14c858c8383 0x1bfc65d41c18382 0x168c3d680531206 0x240c2d281a483eb))) (q (q (w 0x36c06e88e10f1e 0x2bec2d18849081e 0x231c43988c11172 0x2cfc65e41f784e6) (w 0x22cc4368afb16ae 0x2c1463381f70c3e 0x9cc4a384e109c6 0x106c2f9852b147a)) (q (w 0x9c049817b0382 0x7d20bdc17b1512 0x251c1398a1915f6 0x5c4270840f160a) (w 0x17cc63386890296 0xa6409c81c10836 0x9c295809302f6 0xde406d8b428273)))) (q (q (q (w 0x2164415884309c6 0x1d4c3e7886d1176 0x9cc29582990272 0x2fea09cc17b0126) (w 0x264209cc13902f6 0x2bec564859f0682 0x255c1568bea83eb 0x1fb43db8047132e)) (q (w 0xcb41bc89831876 0x226c14c88231076 0x9c443885110ca 0x5ec0a9813918e6) (w 0x24c01380250382 0x7f437282a08127 0x17fc47e828504a2 0x17442ce8a091372))) (q (q (w 0x223c448888d0273 0x5ee1cb80271116 0x122042c38d0109 0x2143138857081a) (w 0x19a426740498126 0x24dc54981a90383 0x12445988bb1086 0x319c2708b05128e)) (q (w 0x14ac139817b09c6 0x24c04280d50126 0x23040bc88488093 0x319c4a3861f02f3) (w 0x2f420fbc4e309c2 0x153c076840f02c6 0x22ec26784e309c2 0xe5c0fb87931166)))))))) (q (q (q (q (q (q (q (w 0x83630f88ca83ef 0x5ec02481f70931 0x12604982730a56 0x22ca0fbc61f0989) (w 0x186c25481f70a9a 0x17ac32a82af004a 0x24c29580490e5a 0x160404281c88093)) (q (w 0x126024889d0126 0x1382042c0271a15 0x7b406d80dd0f1e 0x307c17682d705b2) (w 0x218c3dd873f1072 0x22340fbc84f0127 0x54c139852b110e 0x83e0248175004e))) (q (q (w 0x1384271840f1679 0x1dd442b88511066 0x2b042eb856c844f 0xde41768abb0d2a) (w 0x8d64fa8b8e8463 0x7b4118823d9046 0xbb41bc82d715f6 0x1d0c3c1889910ca)) (q (w 0x31142708c471136 0x54c3168c67044e 0x9cc024857f02ea 0x8c627b80270a56) (w 0x20fc207840d172d 0x2b02124c0351162 0x1a54179801b0db6 0x20a2130c035065a)))) (q (q (q (w 0x36c06e8261046a 0x2104176837905ae 0x2bec271894704e6 0x2b7406f42658a56) (w 0xcb44c182c71576 0x37e27188d11032 0x103c2068b97047e 0x89c4a3824904ca)) (q (w 0x5d40a9862d18ce 0x14ac13980490afe 0x8fe01a84f7004e 0x226c44c806f0479) (w 0x18b46338227047e 0x1242bf817502a6 0x13dc013852b04e6 0x10341768af4847b))) (q (q (w 0x22f44228c3d081e 0x89c11e8757113e 0x5d40a9862d18ce 0x14ac13980490afe) (w 0x8f611884f7004e 0x207457986b10a9d 0x275c06e840f046a 0x219441a886b09c6)) (q (w 0x8c401a823d10d2 0x83c295804904e6 0x10345cb80de841f 0xd6410740df881e) (w 0x7dc443420f8092 0x7d42d7863083ef 0x2b242a685ad1516 0x216c42f8afb099a))))) (q (q (q (q (w 0x21220fac94710aa 0x8d65cb82318c46 0x28fc4a38c6703ea 0xd4639840f081a) (w 0x9cc30481f703c2 0x19c42d68bec83eb 0x101c2668ac90a9a 0x1ebc42b81e1081e)) (q (w 0x8d211ec8550eea 0x103c206894718ce 0x8f430481e1006a 0x31cc51f85f304e6) (w 0x5d468541e19a16 0x83c0f081f4846b 0x14ac024817502a6 0x9d411a41f5804e))) (q (q (w 0x83e02481f5004e 0x1240fa827513d9 0x24dc0d484e2846b 0x7060e0823d89c2) (w 0x1e7c42484c50966 0x232c3ed88c10ebe 0x103c06e8bd0847f 0x138427189d70a9e)) (q (w 0x1dd442b8833099e 0xe5c139823f0c46 0x94554861a84cb 0x8d41328655055e) (w 0x7d413a85ef0a56 0x31cc107804902ea 0x1240ba81f504ea 0x6a42ec856e8093)))) (q (q (q (w 0x103406e88e51526 0x51c0d4c0db081e 0x133c27184e10a9e 0xf64554843e83eb) (w 0x944c384cd0e3a 0xb401b81f50032 0x3401e87010dba 0x1c940138b1b001e)) (q (w 0x2f0c295897b041f 0x150c0248c850e92 0x26a450840498a8a 0x8d642d8a931206) (w 0x2474481832f0741 0x6b44cb42659966 0x1442678acd0176 0xc62133c6810d32))) (q (q (w 0x93619783a1049a 0x9344e482671321 0x1aa4092823505ae 0x32cc34088e10b3e) (w 0xbb44a38b0516de 0x99211ac5330a6a 0xa16549826596de 0x2244019841b0215)) (q (w 0x1934325410b8016 0x103c1e642958bd6 0xe5c08542a9881a 0xa540ba827309ee) (w 0x42e01380490722 0xa54085817b10c5 0x9cc02481750722 0x9cc0fb410b804e)))))) (q (q (q (q (q (w 0x9c449888d072e 0x1cb40bd410b8216 0x9cc085886304ea 0x2d4c2b1410b804e) (w 0x28242ce8b0d038a 0x222c3bf87bb0066 0x223c44885d1072e 0x1424395417b911a)) (q (w 0xe4414a817a855b 0x9cc013804902ea 0xace3ec8bce855f 0x30d415ecaf90c95) (w 0x106443a80470566 0xf4c02083c90842 0xbb43b989c9172e 0x17bc41c87eb183e))) (q (q (w 0x223439f807f02f6 0x1dfc29a868b0cee 0x42c29987bb04e6 0x12400383971116) (w 0x9c44982af109e 0x42e5c38b968083 0xa541438c030c29 0x1042f582958c9a)) (q (w 0x10602482af000e 0x1cb444781391121 0x2234020886304ea 0x10601382731116) (w 0x9cc005841b0255 0x1eb457989048017 0x22c441485350a66 0x2bcc52d412b9176)))) (q (q (q (w 0xbce422882d055f 0x12432586350559 0x168c09542fb8722 0x73a095c7cb1176) (w 0xc365048b0f1352 0x2c2c4a38bf10d56 0xc3c5878818861f 0x2c2c03688e10d72)) (q (w 0xe5c4688b05128e 0x1f4c179430f8a6a 0x24dc3a58535061e 0x23444a38b050256) (w 0x2c3c47042f3872e 0x230c4158535061f 0xbcc188c7cf1166 0x28ac005812b126e))) (q (q (w 0x2c1417d85cf051a 0x9c13984f7128e 0x1041c88175072e 0x28e57980a28017) (w 0x138217dc35b0559 0xc3a051c3130146 0x1d6c05185350a66 0x20bc46487d70f36)) (q (w 0x2c45b88c505f6 0x10413984f702ea 0x189c587881a8017 0x9cc073853511c2) (w 0x29cc49b8b05128e 0x138a051c5d11616 0x27bc20689470302 0x7c2073c5d11616))))) (q (q (q (q (w 0x16745a489d30436 0x1ae436186270f02 0xafc073853500da 0x23f45858c770146) (w 0x24dc58282730ba2 0x54c27b839713c6 0x28e02080270016 0x9cc57d823d1085)) (q (w 0x39e3e78b05128e 0x210c0c0c3790509 0x23844a383970ef2 0x216454980e70a6a) (w 0x24dc05187cf1166 0x54c582827313c6 0x35401380410016 0x98427040a38016))) (q (q (w 0x266c55b8619046a 0x21044148379144a 0x23443e588b110ae 0x17dc66c40e7872e) (w 0x2adc1bc856d195e 0x2154413883f0492 0x234458289470f8e 0x37c113423d872e)) (q (w 0x2c141cb8c6709c2 0xc3c0c0881881bf 0x251c03688e10d0a 0x14d41cb88d1160a) (w 0x26843d741818a66 0x60404387a70f56 0x251c073823d01be 0x139449b855a810f)))) (q (q (q (w 0x1f1c42a824909c2 0x37e58289471162 0x6064a3826511c1 0xa5c02383090449) (w 0x2a94300887d101e 0x60425684030922 0x37406d823509c2 0x289416c87f303ba)) (q (w 0x2a4c17683791392 0x2c143e588571082 0x1ffc2548b62847b 0x158c3b7860307b2) (w 0x238448e89030b56 0x2e5c6348a931592 0x89c1ff840d081e 0x1c31684e115f6))) (q (q (w 0x37c2bf8b05128e 0x9c02081530092 0x1132113c4f704e6 0xc11a424987c6) (w 0x8d62998379172e 0x13cc082810d0599 0x106447b82b30876 0x1f644bf845d08aa)) (q (w 0x1ef2082c027057a 0x2edc3ff810d808e 0xddc0c082df05fe 0x2a4c5098837020a) (w 0x14cc0368685046a 0x1ec03f82270a6a 0x8f45828947072e 0x37c316857f010e))))))) (q (q (q (q (q (q (w 0x1c0a980a30bde 0x9c020800b0092 0x37c66a84f704e6 0x9c020800b02a6) (w 0x1382051c4f704e6 0xbb451282350552 0x1f4c45e885b108a 0x251c58280df0146)) (q (w 0x2c0a9827309ee 0xa52005c041004e 0x402051c5eb004a 0x1f2c45d88290256) (w 0x73a095cb05128e 0x24043678af30d6a 0x17fc0fe82510542 0x28242ce85a3035a))) (q (q (w 0x174447e82279616 0x210a132c94704c3 0x2bcc27184e10352 0x9943e7882b0622) (w 0x251c582812b126e 0xa561aa82ac8353 0xbec14a81a910dd 0x10413984f702ea)) (q (w 0xab602480a30016 0x206c3c089a30ac5 0x1d7458586270b36 0xe34328864b0b9e) (w 0x33a2187cb0502e2 0x238442180dd070a 0x22ec4158b0f126e 0x12418787cf10b2)))) (q (q (q (w 0x54c582894704e6 0x984344430f804e 0x2042130c94704e6 0x15642e78907060a) (w 0xe34328864b1086 0xc3c130886d1176 0x6244c642618092 0x20744688b0f11c2)) (q (w 0x62641a87b3128e 0x70658289470381 0x36c2b9824911c9 0x2eda124c53509be) (w 0x92416c82df021a 0x70429a86710dee 0x4141bb8c3b1006 0x2a4c49b88610312))) (q (q (w 0x21a43d988351426 0x17bc13a886b1096 0x1fc27b82610afe 0x1c005827300f6) (w 0x1240518b05128e 0x9c02082ad02a6 0x216c13a88f88083 0x28c005804110de)) (q (w 0x2352005c2ad0092 0x14d41da404185da 0x6260138a3c821b 0x230a0e0c00b02ea) (w 0x232a130c8c7121a 0xaa435c861f061a 0x241c53e806d11c2 0x251c176810d0d56))))) (q (q (q (q (w 0x15b42b78937160a 0xab430f8848855b 0x21ca156c27304c2 0xcac156830d940e) (w 0x192c2e7828d0642 0x832156c3910cc2 0x2db438d420d84ca 0xfac318856519d6)) (q (w 0x1f3c64188c71186 0x1d2c1568397041a 0x9cc53a89470c8a 0x1240ba80270626) (w 0x1592106c1c10016 0x2db44c8825b04ae 0x1eb457e4265928e 0xc2452a42ad8b46))) (q (q (w 0x26443fd8a99102e 0x15540c281910326 0xfa40538bc10972 0x1f6c4a384cd099e) (w 0xab4418830f8b46 0x19c4470859f0dfe 0x1f6c45c8849021a 0x3942f9817504e6)) (q (w 0x251c1c8804900f6 0x191430f893718a6 0x1242468c3f02ea 0x1bfc0c88c94864b) (w 0x2b2459f86711812 0x231c43683e907d6 0xc943e788b31906 0x9c3228c53126e)))) (q (q (q (w 0x12424685f304e6 0x2c0e0820d02ea 0x9c0058d0a8383 0x176c40b420d8382) (w 0x10fc21d84f3008e 0x92427283ff081a 0x24dc33886f7047e 0x21245098a93021a)) (q (w 0x232c3ed88b91292 0x8fe5828609128e 0x2cfc56487af1209 0x188c10043258666) (w 0x2d5c4a78ceb04ae 0x24dc1928c0f0403 0x285c5b68b0516ae 0x1f7417a823f164a))) (q (q (w 0x251c3048bfb0afe 0x9c005827309ee 0x83402481c1000e 0x14d4501810a864b) (w 0x217c42488730a66 0x1f6c3af879f1172 0x9261248cee865f 0x19c417680af0dee)) (q (w 0x2cfc3d7883319c2 0x14d429989470c46 0xfac1f484cf160a 0xd3659289ff099a) (w 0x15fc0f08609065e 0xc942f9848d17f6 0x2c13984f7041a 0x70602481c1004e)))))) (q (q (q (q (q (w 0x786272856b05b5 0x2f7a04dc09b0499 0x2c0e0815302ea 0x9c443800b804e) (w 0x219418a889e8383 0x1efc3c1889d1046 0x70400580a302ea 0x12417d829511a2)) (q (w 0x5d40058a888147 0x283c42840a38146 0x836051800b0383 0x215441f837910d1) (w 0x17bc152872a852b 0x17bc28989f2854b 0x2d8421d428b8516 0xbee4bf87d90566))) (q (q (w 0x30ec404828b0549 0xbb41bc82d703ba 0x9d4432883b1136 0x28c106800b10a2) (w 0x28c0058c72841b 0x2e00588a1041a 0x1fa2051c4e70ac9 0x174c4fb420d8326)) (q (w 0xc427287828517 0x16c2ff4031806a 0x238201ac59d13ee 0xd448185d50926) (w 0x15a42d18cb316de 0x16e50484e70b3a 0x602152c6271065 0xc961bc895f0926)))) (q (q (q (w 0x77a197c53309c1 0xd5e2cf88fb01b6 0x5ec1b8c5d11429 0x17cc44688631072) (w 0x1744579803482f7 0x1c94571810d0f5a 0x14444f2403592f6 0xd41c2c1370726)) (q (w 0x14d40808070806b 0x168c02d84e700d2 0x32cc5b783131412 0xa042e8812a80b7) (w 0xa6c179811280d3 0x17cc2ce89950bfe 0xd4241805b00d2 0x1d2c4b2862d0016))) (q (q (w 0x9c468803109ee 0x6a41b88834806b 0x13dc0bd803510d6 0x247201ac0270be6) (w 0x251c2ff85fd16e2 0x23fc0b9405b9616 0xcc034ca090376 0xd401382bf0be6)) (q (w 0xd61c28bc28067 0xbb43c187bf0629 0x4064328027110e 0x86c20886ef0d71) (w 0x1674504899507c6 0x4044f785f317c6 0x20ec44d80350906 0x9c0058033110e))))) (q (q (q (q (w 0x1ac29980928067 0x218c41c85d10216 0x1dfc445888d109e 0x86a01ac73f0f76) (w 0x1ad42ce8a09161e 0x251c08681ef11c2 0x1744585893711fa 0x52c34482a500d7)) (q (w 0xcc0e480350062 0x1e4c5944033804e 0xb5a01ac10d0f9e 0xd4049c1ef06fe) (w 0x21b4459862d09ee 0xcba01ac3131176 0xc1334101881e 0x2e5c4af8b6f064a))) (q (q (w 0xde408589c905ae 0x434080803510b2 0x21b442187791176 0x1e4c3e788b3113a) (w 0x9c019888f0ea6 0x22443fe87068007 0x1ff445e4033804e 0x15cc26f813a806b)) (q (w 0x1a545604113928e 0x161408981ed05aa 0x4344a38af303c2 0x2ec55c41138202) (w 0x137c3c78afb0362 0x1a4c4a38573081a 0x4ae06d80d70b3e 0x4ac2b583e51235)))) (q (q (q (w 0x251c0f085850b06 0x1f4c0898101021a 0x2bcc02e41138ffa 0x252c5388ce280bb) (w 0x174416835b1456 0x1a9416c809506ee 0x204c470891b11ca 0x1ff418984f70fa6)) (q (w 0x44c2b78b87120e 0x4040868947004e 0x2384156881c80bb 0x17443787b30532) (w 0x40408689470bba 0xd4019874b0062 0x21ba01ac00b0006 0x17646882ed0532))) (q (q (w 0x211201ac003006a 0xd600180350ffa 0x206c0b88ab514b5 0x2a414c86270f5e) (w 0x1744a38031021a 0xa94019814b0d12 0x722019c003006a 0xc019889f0ffa)) (q (w 0x2a4c5d087a88067 0x1d4c31684f70626 0xa644158af30f9e 0x28ca01ac027111e) (w 0x21645128b3103de 0x20ac5798101006a 0x230c3bc88bb0532 0x22cc44e886d1086))))))))) (q (q (q (q (q (q (q (q (w 0x223c3a987930f9e 0x18b401380030066 0x19bc093809c8007 0x24e42d180db0162) (w 0x17cc3eb875b14ca 0x54c18984f7021a 0x9c44988b715e6 0x1a444940339142)) (q (w 0x54c019882f004e 0xc42388c5004e 0xcc3fe88c88067 0xe013800302a6) (w 0xaea019c25f048d 0x1ac38f4035808e 0x3c006801118a6 0x25ec3928b1b0e92))) (q (q (w 0x23bc395405d9786 0x19441c583550c72 0x20e42ee813880d3 0x2f9413b82268153) (w 0x52c054894700d6 0x314c2f985d111fa 0x15bc04a88e48153 0x173c24f8a8d170e)) (q (w 0x2b12089c4830c96 0x133c1368311014e 0x166c395827703ea 0xddc61d88110eba) (w 0x22cc421810d0226 0x2a444787530f9e 0x120c1cb89e318a6 0xb8c034815300ba)))) (q (q (q (w 0x12400186510be6 0x1a40e080270016 0x1cb406a405d8006 0xe001806900ba) (w 0x212202ec17b111d 0x3022034c61f00d6 0xd0c1a08b5704ee 0x231c43682611592)) (q (w 0x1914018893700d2 0x17cc53a874b00ba 0xc54480270006 0x2ea02ec00317f6) (w 0x1a6416c891701b6 0x1ae5498b3f0cde 0x5c59c40a996de 0x1243e48b8b026e))) (q (q (w 0x39418740d58016 0x39603e86f9118e 0x1c412885a50ac9 0x3941bb8b6f0742) (w 0xab4132883101aa 0x168c2ee88e10b3e 0x22e44638101021a 0x191418980490fb6)) (q (w 0x1c61768031128e 0x302437a80af0491 0x133c086837f15c2 0xbb459f8a930f9e) (w 0x2cfc1f4801f0152 0x187c3e789711526 0x24dc3a584cd099e 0xc403882ed128e))))) (q (q (q (q (w 0xc345c6864509ee 0x2a24001805d0312 0x7e0018bfb0006 0x2f7a02ec00317f5) (w 0x2c7200fc003003e 0x2644335835701b6 0xb9c41140718cfe 0x114428040d59076)) (q (w 0x39609b89e51672 0x195432585e90f92 0x231c46080691196 0x2c024879f1172) (w 0x95c60440698716 0x43413b894f07d6 0x18c408088430292 0x1844267861f17c2))) (q (q (w 0x1a43a585f314ea 0x9c001801f147a 0x17a407287488227 0x12445a86550c96) (w 0x2392072c38b0016 0x4342b783e3157e 0x335430f88431056 0x251c2668be10202)) (q (w 0x4c45e28b06824f 0x49c1a788eb0642 0x195432585cf004e 0x44c07283d10716) (w 0xe2c324800b00d2 0x124001801f147a 0xe0018a89004e 0x7e3da81b303f1)))) (q (q (q (w 0x19ea001c00300b9 0x1765eb872b0c7e 0x84431840698006 0xc4c3b5894f19d6) (w 0x3960138b1b0f92 0x1f2409789130a51 0xd0c02d41138042 0x1f243b580e5121a)) (q (w 0x2c6c2668aff099e 0x173c2f18019004e 0x83c29a85330226 0x1d2436e802d0e02) (w 0x2c4bd8011001e 0x19240018021004e 0x3272010c0690092 0x17b430389b31226))) (q (q (w 0x1aa010c0030042 0x1c0401686dd011e 0x133c006800f0022 0x2d6c176837716de) (w 0x1f240138ad10716 0x1a4005897b0726 0x166202dc0210726 0x191c02d845b1232)) (q (w 0x8600180490042 0x14041fd81311725 0x2e7402dc5ed08b6 0x12401380690042) (w 0x63a010c0030016 0x9c010805d00b6 0x86001800b0092 0x36c08582670649)))))) (q (q (q (q (q (w 0xb64080810d03de 0xbb45b789c9144a 0x6436e802d0e02 0x3c3a487250892) (w 0x25ec5c88b1b001a 0x4240c1405b98ba 0xf4c071821f0442 0x213c41c83790fd6)) (q (w 0x322202ec863111a 0xf2c16d8cd511ca 0x2dc25189f105b2 0x34407184e503be) (w 0x133405380a505a2 0x234c4b2805d099e 0x18d44f985c9009a 0x1d404a81350a26))) (q (q (w 0x1760af800703f2 0xf3c17d83dd10e9 0x1e3c299845700d3 0xb640f780db03ee) (w 0xbb41bc82d707a6 0x218c446884f1072 0x111c39f87bb1116 0x1aa4092824c80d7)) (q (w 0xb6406d800500e2 0x2dbc5498cdb000b 0x215c4208c8905da 0x2de4a387cb10d6) (w 0x37c17681ef05ad 0x2ca206fc869052a 0x6ba072c37906fe 0x213408282fb182a)))) (q (q (q (w 0x9d4013885b1426 0xaf422e8419000e 0x8d4270410986b2 0xb5c08581ef0ad6) (w 0xbb4080894701ca 0x44c1bc8cb28227 0x18b42bf82ed0212 0x1ac01880b701be)) (q (w 0x57c325805d0356 0x117420c800b00b6 0x9d41ac82bd000e 0x9c01080030092) (w 0x81440e410989ee 0x41417d803f11a2 0x21bc5098861087e 0x25fc3ec80df0212))) (q (q (w 0x10640358031016e 0x192c02e81ab000e 0x2c22e805b02be 0x1241ac8275057a) (w 0x13dc01380210006 0x20641bd8c8a8213 0x20dc08282fb010e 0x20fc42288331426)) (q (w 0xc405b8109106a 0x57c02e81ab00d6 0x1c22e841900b6 0x2c27b864b057a) (w 0x18b4010857f004e 0xc024827506b2 0x14cc034891a80b7 0x7b406d81f70f1e))))) (q (q (q (q (w 0x289416c83d303de 0xbb40038419111a 0x222c431884f1072 0xd64013873f0f76) (w 0x111c0af8c3106ee 0x841ca8b410a02 0xc02d82750016 0x79c103405d8092)) (q (w 0xbec1598801007e 0x284c549891d109a 0x215442b885b0202 0x1ae06f88b080d3) (w 0x2dc5c781e901cd 0xe540af84f70c7e 0xd6445e89470016 0x32cc03482d70226))) (q (q (w 0x18b42bf82ed16de 0x1c280815f06ee 0xe545a089470062 0x9d41ac806b0016) (w 0x9c01080030092 0xbec401406989ee 0x21ac50988611876 0x13dc035806910de)) (q (w 0x2c5a0850106ee 0xd64010800704ea 0x1a601380030092 0x60414f81e5040d) (w 0xacc02087ff007e 0x284c549883705f6 0x210442288330202 0x1a441a883f0f56)))) (q (q (q (w 0xddc1ac80270062 0xe545a0850102be 0x1c00182750016 0x17420c80210092) (w 0xc024805b1862 0x9d4431403f8042 0x22342b6840f0216 0x1eec3bf884f1072)) (q (w 0x16e01385cf0e7e 0x4045c380e51729 0x4343d788571096 0x22f411e80e680bb) (w 0x1a40f480b680d3 0xde45128cb30226 0x1ac02e810d05da 0x109a034c62d128e))) (q (q (w 0x15bc0f7891b1526 0x21ac08086ab170e 0x17403487b310de 0x251c316806b021a) (w 0x1dec1ec84cc80bb 0x16ac0c8890280d3 0x21e14f89d30752 0xbec0d584b100e9)) (q (w 0x2de01387ff03e2 0x99405b82ff010d 0x2384345859f0d82 0x21143d589470062) (w 0x1a441f8a9302be 0x133a043c0490006 0xa145b78acf0a96 0x2a4c5c38101128e))))))) (q (q (q (q (q (q (w 0xd45db40b78b56 0x7943ff80b705be 0xffc043837b04ee 0x57c41b81dd0ada) (w 0x25ec080895d0ade 0x1eac42088451066 0x13dc02e8835107e 0xc400385cf0afe)) (q (w 0xfc005802100b6 0x9d4001804906b2 0x254c03440358006 0xfe22e82bd0b9e) (w 0xbec411811d0579 0x1064488887700de 0xbb41bc892b007e 0x2144443827510ca))) (q (q (w 0xd6444f889b000e 0x8444c883b004e 0xfe01a80490006 0x244443b82fb0a01) (w 0x2d04618831f0832 0x1c01f8377071e 0x221c001804906b2 0xd40058bc3004e)) (q (w 0xcdc15e40358042 0xd42f6827508b6 0xd602480030042 0x20cc17680a9099d) (w 0xfe39b87af10be 0x99457d890d0699 0xdfc470859f1206 0x2cfc080808f007e)))) (q (q (q (w 0x57c26784cd07d6 0x1ebc42f88331722 0xfe42a87370eea 0x2b3202dc06b107d) (w 0x238406d86a50136 0x2dbc16c81ef03da 0x4341bc8a251966 0x251c11880310202)) (q (w 0x174176823080bb 0x16c51f8d0b007e 0xfe63986091a16 0x285c42d81490401) (w 0x17632a8a3a80b7 0x16e42f805b099d 0x8fa034c5d91429 0x212403482f50fba))) (q (q (w 0xc2bf84f71196 0xd43048049000e 0x16c31180270042 0xfc02e8085072e) (w 0x13dc005857f0042 0x9c01a80490006 0x16e010803518e6 0x16c1c78c2b075d)) (q (w 0x15fc00584f7007e 0x9c01a80210006 0x18340098244806b 0xfe22d811f0b32) (w 0x12401a805b8bda 0xe01080030016 0x54a005c27f0999 0xe01380210006))))) (q (q (q (q (w 0x9aa010c80d1161 0x43448240358332 0x2e845798a930202 0x2c9c37c404985ce) (w 0xa9c2d1806b896e 0x231c176879f0fb6 0x17442b6840f02f2 0x230443988cb14e6)) (q (w 0x1f6c3af88c71092 0x194c32b864f147a 0x1be01380030a92 0xff428482330415) (w 0x1ada042c3910006 0x29d41c880850512 0x1bc00186530c9e 0x1be001864f1512))) (q (q (w 0xbb42d1817900d5 0xa9c2f28995126e 0x231c46088731196 0x1ba035c9470fb6) (w 0xc3278bfb0c76 0x1be001864f17be 0x1bfa042c5070005 0x94425b82a10daa)) (q (w 0xa9c2ff83970b46 0x103c53a806b0df6 0x9cc2a48a730ada 0x1e7c01388950b9e) (w 0x212445185eb1196 0x7ec46380031182 0x17ac0428bf3119a 0xc29e83910c96)))) (q (q (q (w 0x2145fd406b80de 0x29d4318406b80d6 0xc8419585eb0c5a 0x14f41c8864b051a) (w 0x29ec037806b0006 0xe0429d406b80d6 0x103c2ee82a9172a 0x13dc424856f081a)) (q (w 0x1d7c3ed80030a92 0x21cc451856d0f3e 0x232c46388c10ba2 0x194c32b864f00df) (w 0x8dc14940878006 0x13345d483d90642 0x19243e4850507fa 0x1bc1c582e30c96))) (q (q (w 0x9c44a80030a7a 0x23e1c98c2680df 0x9a41fe409b8006 0x12fc2f4861b0c26) (w 0x9404d87c90153 0x21c042800300de 0x1be0428bfb00d6 0x1bc035808f150d)) (q (w 0x187c03740878006 0x302406e8b26811f 0x1f3c3c987531322 0x180c1cc8af4816f) (w 0xd0405b8b7107be 0x1f3c3a986310686 0x9c447848316ce 0x29d444e8843016f)))))) (q (q (q (q (q (w 0x230c32b886d0c5a 0x22ec3bc80030ca6 0x195c0378087011e 0x3c38f40878006) (w 0x2fea06fc011001a 0x21e037862d010e 0x9600180250151 0x2da054c3fd0005)) (q (w 0x230c176862d14ea 0x1bc012889d1176 0x1ac04d80df1086 0xa4a012c08f010e) (w 0xc84641823707b2 0x192c32480a906a2 0x37c012886d0716 0xc29e8027011e))) (q (q (w 0x26c037862d00d6 0x1bc3168bfb010e 0x23140428bda804b 0x8ec2e34025804a) (w 0x2b32035c00307fa 0xb640f680dd01b6 0x1be5ba82d716ee 0x17f44ae8b71096d)) (q (w 0x1ac2cf85cf0df2 0x2d9c03783770702 0x24dc17680030a92 0xe842fb8b8680d7) (w 0x169c035406f95ea 0x1b7401680191786 0x1c94224897b0e02 0x1f2458d8011001a)))) (q (q (q (w 0x9c0ba8b7309d2 0x21e23684cc80d7 0x124c5758b87000a 0x36c3c784e10a76) (w 0xb640f781ed01ba 0xde41768b6f12ee 0x1f6c3af879f10be 0x23044518873112a)) (q (w 0x99448640059092 0xe041bf859f16ae 0x21443d78775126e 0x1382047c8570b66) (w 0x7bc06e840d0a76 0x23c16b82d915ea 0x1ebc4288857126e 0xbb42a487370eea))) (q (q (w 0x143b389ff0c46 0x23e27b80058a92 0x194c32b864f00d6 0x1ac54280270006) (w 0x193c32b8653004a 0x21c2fe409b8006 0x444e7408796e2 0x14046658cf48153)) (q (w 0xc29e892307fa 0x16a05bc45b0bda 0x2dc001853d00fe 0x55a02dc0250136) (w 0x214001806b0a0a 0x9c047409b8be6 0x21404d83970006 0xac44838816811f))))) (q (q (q (q (w 0x2adc4188bb90786 0x1d7c3ed808700e2 0x92c3558b870f3e 0x39416f8bf681cb) (w 0x1f240af819d07fa 0x192c2e785ef0a0a 0x228c4398849075e 0x9c44a88c110be)) (q (w 0x14f4047809b010a 0x2db450b408f8006 0x21e043807081cb 0xb7c4b382b10789) (w 0x2e1c35580e5010e 0x346c1fe85cf0496 0x2e440af838f033a 0x1ebc42888571066))) (q (q (w 0x23c42787370eea 0x26c042800500c6 0x14f427b80270be6 0x16c04786230006) (w 0x26141fe4005804a 0x214001806b0bc6 0x296429d8c5a804f 0x1fec06e81ef126e)) (q (w 0x10644e489c112ee 0x178c176864b1862 0x228c4398849135e 0x1f6c3cf88c110be) (w 0x142a484f71196 0x16c0428027000e 0x1ae001853d004a 0xff42dd87910c29)))) (q (q (q (w 0x9c0038c0f0bc6 0x1403580030a7a 0x172013c02500b6 0x303a035c8cb075e) (w 0x1ac03180a909d2 0x21e001853d010a 0x178c02e8d1b0195 0x9c031806b010e)) (q (w 0x14001853d010a 0xfa002c02500b6 0x1403f85ed016e 0x1601280030a7a) (w 0x140128175031d 0xfe17587f8804f 0x2144668027186d 0x2dc5894027800a))) (q (q (w 0xc0128005004e 0x5940b182d88007 0x14cc20484e0800b 0x1afc36189b100da) (w 0x146c47b402583e6 0x295202dc639004f 0x2fea031c0e30332 0x10fc17d847f0f0e)) (q (w 0x149452484bb09de 0xadc15583b7001a 0xd841a78969008e 0x18e1858063059a) (w 0x7e4148847517f5 0xd3c0db836312d2 0x74c18582cd06c2 0x1792035c30b059e)))))))) (q (q (w 0x11bc2e783ff0f32 0x5fc01c80030c96 0x1284014403981c6 0x23d4074801500c6) (w 0x74c1d683b90072 0x25a4305834f059e 0x8941db810f0556 0x11c18582cd00d6)) (q (w 0x89414783bc8053 0xe603f807b0556 0x22ba031c30b12d1 0x285c45188b91416) (w 0x216001857700d7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,219),(2,30790016835615),(3,128108004597946),(4,292766964886396967),(5,25691887528330432709001222),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,270246767524896803),(15,574464933872088024324381139097),(16,1008911882130882656),(18,1137470049139714648391864940006532841111339012),(19,139103321956533),(20,70125113998060368600178836),(21,436899197473005593),(22,106663500726279),(23,145140366901257),(24,7),(25,1053937981793280162),(26,77378373754329416634458265),(27,106663500726409),(28,574462515836017383675710931080),(29,113261375971486),(30,109414427410578),(31,684613118420525111),(32,92367097438265),(33,145140367032329),(34,13423018121),(36,164713781367789105920887681178640851189764),(37,13423149193),(38,131954281685163),(39,4169459609948582846505),(41,15089778950057228369924),(42,1139541013624791229),(43,1071986469458370723),(44,77378373754336014173937813),(45,1153060608667295925),(46,1085496717712302270),(47,3578961115063435575316),(49,9334921795542260588692),(51,13691617436),(52,62129319632943),(53,76171182081803194372423702),(54,14942214005766452543494),(55,1260140483944532945171441133451444503995088900),(56,970185872942892988299760815662323831563927556),(57,67706930285896635718762516),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,53332421566534),(65,810713907450011689),(66,623992207993870881511489110038),(70,959366237774971033),(72,16118471665027722502496899308154044420),(73,463906499505610799),(79,106663500767381),(81,486424498045124653),(84,1080977171944816752),(89,562980743303897113),(90,5704491033),(93,10182836931263069331474),(94,8634085116382598930465),(102,64080005230591513344573586),(103,64382716246792943017574548),(106,98964167376953),(111,1053955574180593770),(112,10256777031044749778962),(116,10604437650),(119,463924094040727625),(123,79792683087205787364483097),(128,56631359103055),(131,977384485380456601),(134,53332152868895),(145,1270046982970499095),(160,9335034398176925941915),(162,981897980142665818),(167,9445602264933326889115),(180,7969822188495894118536),(185,1139513522209980564),(187,102815747006615),(195,3579060199205053341716),(198,188186834760201105790816354310),(202,2292152473993226904346548179763204),(203,10625756950164884652056),(210,7248125987),(211,1008911880453079196),(222,463899901496205347),(227,139103993340097),(231,10773132750418941878306),(232,70125113921492577663877273),(236,94569275629730),(237,103915929772194),(245,62129319567395),(248,10846928735012546469922),(249,10847144907794660253730),(250,18777434768839893415060963440810049540),(252,11678310562),(255,292766964819337252),(262,7379382229958327279649),(266,131957436268703),(267,65289410719595254227607702),(273,8560118005452407849096),(278,7600923345164905734203),(295,1342130966160039973),(298,62129789599789),(315,62129655570479),(316,562985691240636452),(317,499930348118155272),(318,210470662604424519479910858758),(325,62129588273231),(327,113262516822174),(336,11215908654132681343016),(337,11216124826914795126824),(340,255044061059602535053017612292),(343,145657968617387495405552665187032112349188),(348,1080961229026328744),(366,68726725025845),(382,4543787174429467893747834472808596),(395,873800593164091483),(397,1135017065582485542),(408,8633923006041897058458),(420,1541621604640814286542195166150660),(421,2515206977083842388215272709423108),(436,98966248038457),(439,626469599635503999223128817820),(446,3578961117264740810783),(452,5192893616666457123424463413010607),(461,76473302905775407905489054),(466,35737886433325),(469,1486237360290619461),(473,58337681405931763935813792),(474,51682885427231),(493,101553901355202757373001760),(502,11953868503918762827842),(512,34156176159148650839605280),(520,12027664488512367419458),(521,12027736546106405347394),(526,436900845800972357),(530,9740241199025571037208),(537,846779545894019226),(538,113261375897720),(548,927847088032825408),(563,1486240109874995269),(585,7449796687),(587,12886376505),(589,130304276013204),(597,544968543952085028),(603,12396644407632502292552),(604,12396716465226540220488),(611,1080987069898670284),(612,1080987069898653896),(616,9334926305739763105938),(627,292768064398008357),(644,103366643802285),(650,15101239468),(652,122608164495519),(658,7859218298442515480729),(659,3187055),(667,954869236425367636),(686,46734613487686),(687,8302034751047790502041),(692,884741),(696,16039862310),(698,14647174204573161676866),(719,14351918195407746891782),(726,53332622811205),(729,116560715817044),(734,954869784503271444),(736,139104395894965),(738,574462213309378542743309287576),(739,1071985916682657962),(754,138546787500102),(770,9335137999663073337517),(773,918840439003750548),(789,1801508027783397434),(795,140754468823221),(819,62128917299273),(821,14647012050793696116740),(822,17115270955029689704737737296297639940),(823,14794631044877875544068),(824,15089787958356128956422),(825,139104395993269),(827,3252489),(828,3578961118364051087389),(829,1139539911093215405),(831,14610163604140780027908),(832,14794640053176776130566),(833,14942204997467551956996),(835,14630715499),(837,14610172612439680614406),(838,1751968431882321978),(839,1769982830391803962),(842,292768064398073901),(843,3252501),(845,3350805),(847,151099661696032836200064473421676856606726),(849,3186971),(850,3219739),(853,60480052191267),(856,193137990638882247014594314246),(858,3219749),(862,3186983),(866,3186987),(867,3219755),(872,3285297),(875,436899197472923673),(878,106663500726277),(880,3219781),(881,3252549),(884,3187015),(886,3252551),(889,3187019),(890,3219787),(894,3285329),(896,106663500726289),(897,869297544769216676),(901,1080969476370210990),(905,873800593164091450),(907,918838790139060378),(910,927851486079336520),(912,1080969476168810608),(913,12080996517),(914,113261375897702),(915,139104127639708),(916,25692219556204164505796614),(920,139101912703165),(921,8120606725),(922,139104395894977),(924,139104396091548),(925,130307833209004),(926,1153060609002741948),(928,132507057873052),(930,16980385964),(932,1008919577906888800),(933,15033917536),(934,16980287660),(935,30830486434547406045691932),(936,1085498367852232860),(940,1071985916682657955),(944,1135013769598091388),(945,14462675234789779685392),(946,106663500726326),(948,954869784503271508),(953,463906499706937385),(956,1053947874042003513),(967,2089303612203088261587729672962052),(970,119859250700378),(972,14631256189),(974,981868287690989591),(978,3136185203653248942086),(984,72845197051658138817970329),(986,70125113998057619821199513),(988,11073986673),(992,70125667485964718849933448),(994,139103993241793),(996,1135020367473262716),(998,138553095848043),(1002,138553095847995),(1004,131956429430987),(1026,900825491073990728),(1039,900818889641361465),(1088,1080973869248602183),(1127,864790092622274615),(1131,105564391546937),(1134,1135017065582485575),(1135,15033172059),(1136,14462598659850004201478),(1137,1582191371073917402547305542893572),(1138,2089281327771555914135819929124868),(1143,1067459227311104173),(1144,1351788),(1145,1153060608599883932),(1146,113261375897751),(1147,139101912670389),(1149,14351864145614343290884),(1151,1220693),(1152,1541621601013594069809542570573828),(1153,14499483139698522718212),(1155,60480052191273),(1156,463904850238169129),(1157,51682885541955),(1158,8389533756),(1159,29319255323512129057988617),(1160,696393),(1162,139104261865660),(1163,391847256200241177),(1165,2089303614319446410256819423412228),(1166,18776927656597554358921924727409786884),(1167,68727060734025),(1168,103366240927781),(1170,5704851492),(1171,117269973957713831009583108),(1174,1153060608667033781),(1175,7248191529),(1176,56630956449871),(1177,972894621258915876),(1178,56631224819782),(1179,6912925775),(1180,7583735853),(1181,12080054277),(1182,5),(1183,60480052387913),(1184,1071985916615434396),(1186,106115422920858),(1187,696325),(1190,77380144655278989020307616),(1191,8389533732),(1195,292768064330965030),(1196,279808000149081972489715122208),(1198,60480052453449),(1201,53332421566496),(1204,1139516820946329748),(1205,68010047216050380687458440),(1206,9445818460806728720560),(1207,927837191354384408),(1210,14228693186),(1212,119860593516738),(1213,113261375897654),(1214,15053047628335269134382),(1216,7248453705),(1219,56631157776457),(1220,5704687641),(1221,131956026089584),(1224,14315015698961427202052),(1225,508966138030923824),(1227,544971292999589924),(1228,46733808017433),(1229,391848905400557599),(1232,292766415063523360),(1238,139104395993275),(1240,14499438098204019703812),(1241,1941693),(1243,508960089106292761),(1244,7584178244),(1245,139104396083388),(1247,7248453709),(1248,292766415130648598),(1250,53331481862169),(1251,959370086870974617),(1252,391848905669009433),(1253,7248388169),(1256,53332421566544),(1257,508967238280683561),(1259,51682885427225),(1260,7859177769894965215396),(1262,138554573168812),(1264,4169256925423215099912),(1267,68727060938832),(1270,16913268832),(1273,1139541563380416668),(1277,463901551636062230),(1280,508966136890007593),(1284,7584178212),(1285,53332421566486),(1288,7583670308),(1294,981894675970039877),(1295,981894677178040405),(1296,128657491050555),(1297,14630608950),(1298,292766415130648614),(1299,112162871140533),(1301,1139515171880214698),(1302,10201383006),(1303,131957302050973),(1304,77380144857966264442167465),(1307,106115020071065),(1308,7969898772228406386757),(1312,119860995530836),(1313,131399223705648),(1315,128657088274516),(1316,65289410679062857581273236),(1317,391847256133115929),(1318,1058450378654703779),(1321,855786745685713044),(1322,60755311598650549368701076),(1323,954862085169905721),(1326,12684599404),(1327,8560262142083779338376),(1329,1153060609002922172),(1331,30790016966703),(1333,970579147049783329211019296774),(1334,3578961118364319522841),(1335,7969822190145497145480),(1340,15705260157),(1342,35738154893329),(1343,981897980142665853),(1345,4169428067158132719663),(1349,2292152470062705267505270049783812),(1352,98967321780281),(1353,696397),(1354,62128917299277),(1355,1541621599501957116888347532460036),(1357,277332120402566132007415562246),(1358,4169450602749328105513),(1359,14315051718962084749330),(1362,508967236401635369),(1363,53332622811209),(1366,972894621258915881),(1367,53332622712863),(1370,382841706212925469),(1375,5704687635),(1377,499930348118155300),(1379,14462751801482010001480),(1380,53332152950815),(1382,115708965659177771275718529090860410257412),(1383,1260132313013666219597906757123945458846187524),(1385,5842017337770796250433802786242581),(1386,932356736383549611),(1387,51682885197843),(1390,51682885148691),(1393,927840490963058740),(1394,490928097672495149),(1395,1153060604975882388),(1397,62129655504975),(1398,1260139118661004635894923645913445309326950406),(1401,5704687645),(1402,2089303614319446441791364811325444),(1403,1139539911898521773),(1405,53332622712861),(1407,508967237542584389),(1408,7950984372632046650567571154272262),(1409,9777116656828877504516),(1412,959372836119945369),(1415,14499649795426401517572),(1416,123709353328730),(1418,20605244888168064547345541649697734660),(1420,270246767524782099),(1422,30790016950294),(1424,869297544567750809),(1425,973050190281255911930487504900),(1430,76169411041232688092774554),(1431,103366643761309),(1435,274854729019061305799199555590),(1437,959370087072440473),(1439,8389140525),(1442,1724175665335251888982071854546948),(1443,14124447072712326717601454937149063172),(1444,7248076835),(1448,554662426678488025538321612936),(1450,77380144655277889710039200),(1451,8389304397),(1452,77379554359468630516039833),(1454,77380144848943669944123561),(1455,1071986469458370735),(1458,508960090314432585),(1459,4169450585156001128495),(1461,4169459609949052608575),(1463,382841706615603229),(1466,68726725025821),(1467,4612194960923569881133),(1468,508967238280683567),(1469,88255385108873683681992741),(1470,53332622417945),(1471,508967238280945743),(1472,102266661724212),(1473,128654940790836),(1475,60480052453443),(1476,4169256925424154697760),(1480,927843789497942074),(1482,164713781164942721221635172343550213931012),(1483,164713781164942721221635158832751331819524),(1489,14630756438),(1490,139102516650171),(1491,139101912670395),(1492,112163139592379),(1493,65893504672012992762839186),(1494,725115278295793720),(1495,139102516650165),(1496,1153060608667197621),(1497,14631256171),(1499,105563317805113),(1500,112163139592373),(1501,56826302738952798155849876),(1502,131948576686116),(1503,1080961229026295973),(1505,113261375897686),(1507,1541591888941272553707278082113540),(1509,4611978786491785977888),(1510,855787295844139173),(1513,6936804533563641110676),(1514,1269911),(1516,112713499459779),(1523,292768064330965014),(1528,508965588677615657),(1530,12148048029),(1536,7084364968206871494804),(1538,103366643802266),(1540,579387977797812130688010534940),(1542,846776247090618516),(1549,138554573168797),(1553,11476992165),(1556,918837140468826260),(1559,1071985916682657967),(1565,544992183921860649),(1569,64080005230593712703373458),(1575,1062978718233223341),(1577,843783),(1579,1135006073419169829),(1580,1058458075168858268),(1585,633893007081312119729128022171),(1587,15033155601),(1589,864793394311512120),(1598,495234050795114205149765337240),(1599,106663500800151),(1603,7527113854721228750996),(1609,959372836052836505),(1611,1058450378587398298),(1612,13422542902),(1620,60480052404303),(1623,3984879555028526956550),(1624,927837192025522216),(1627,7859159753297432445081),(1638,77379554359467530467483801),(1651,1058448727910678691),(1653,68727060734005),(1663,32644133314793692962357254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2176902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec44a6838f051d 0x1ac15b865512da 0xcac1b2834f010a 0xc2c07e84ef01a2) (w 0x14b40fa406b8006 0xc2c03582cc810b 0x12ec21f406b81f6 0x2ee41d98066810f)) (q (w 0xa406080e8811f 0x75c23c80668053 0x11c03e8a5f0446 0xa40cc8a49018e) (w 0x1f0204dc06b0616 0x664292809b002e 0x1ac023802900fa 0x74c1b280cc8053))) (q (q (w 0x26e00b897480fb 0x221c05bca0b1111 0x33623c843c8197 0x26e0be808f0136) (w 0x27c066c3ef0199 0x23e0be808f0136 0x14dc4458007016d 0x10ac2af84cf110e)) (q (w 0x292405380c7011e 0xc2c023819902fe 0x1e014806b01a2 0xffc2668a390aa9) (w 0x2e8c451402989ca 0x27b406589ed0052 0x68c07c89690053 0x11c0038a6f030a)))) (q (q (q (w 0xc03580d10616 0x137423e860a800f 0x1e03580070192 0x2922035ca411129) (w 0x23e18580c7033e 0x19a04dc4810a45 0x13441b280cd1886 0x304064808f00fa)) (q (w 0x11c1858007022a 0xd943288058813f 0x66420a80110556 0x324047807d09a2) (w 0x11c18581150182 0x441c68007042e 0x134410b8199082a 0x304064808f00fa))) (q (q (w 0x1c023830b022a 0xc2a34059813e 0x222426f8080811f 0x27b42a784cf110e) (w 0x324053896b0052 0x614023830b022a 0xc02c8007042e 0x11c00f82248053)) (q (w 0x67c52a401f8616 0x166003830b018e 0x27e26785370b65 0x13b404f84cf1129) (w 0x1054043409f8052 0x1e52043c3ef0022 0x22ba05bc621128a 0xb32065c8a312c6))))) (q (q (q (q (w 0x32c05b813f069e 0x6140cc800313da 0x13bc003805914aa 0xc2c04f80a70052) (w 0x40c01c81f8800f 0x89400383650052 0x1ed40e9830b008e 0xe6003830b12d2)) (q (w 0x21c328838f0781 0x304081807d09a2 0xac4155806700c6 0x13b418580470072) (w 0x1c1b280590052 0x84c32883c68073 0xd9408383650616 0xe418589690206))) (q (q (w 0x2ec2003c029000e 0xd743a240299366 0x237c45240398c72 0x9440fe8bc680b3) (w 0x18e2b285ff1692 0x1d1203ec3cb0821 0x16a449340878b7e 0x2de3ce8896813f)) (q (w 0x20fc3f889c910a9 0x2f443640cb90d2 0x336001883c817b 0xc3e140e38a5a) (w 0x39e32d8a6281cb 0x3a6030823b13e5 0x48c07cc44b09f1 0x238425986a50dea)))) (q (q (q (w 0x3ee2a6854f1536 0x2a42db89790b21 0x15fc01680fb0bb2 0x173c086852d0626) (w 0x204206891b0ade 0x3c00886dd0e02 0x282c4bd8931001a 0x1c945e18003028a)) (q (w 0x3ee31087c88153 0x1d2400181450152 0x3f60018a7e8153 0x37a081c62501bd) (w 0x18843128761038e 0x514008800f001a 0x3bc5e141058006 0xc0a281050e92))) (q (q (w 0x2f0c0428018820f 0x67c17e82b70ed2 0x1c0436e802d003e 0x1d24008800f001a) (w 0x25ec0018145020a 0x1b5c5e1401f91ea 0xc0a28749010b 0x1a400c410992f6)) (q (w 0x1da42bb8bc30092 0x1b7401682fd003e 0x4143a484350e02 0x2b8c0cf88f512f6) (w 0x34083871d000e 0x192a00fc011001e 0xeec206891b0ae2 0x20450589310762)))))) (q (q (q (q (q (w 0x6ec5e1808f043a 0xb9c00f80a70592 0x25bc003830b15c6 0x1c0401b86dd0212) (w 0x10d4008800f001a 0xc0a281050e92 0x41c38e803b12f6 0xee05385bc803f)) (q (w 0x85c185810f09da 0x44007800d006e 0x2144b7410991ea 0x51408287490212) (w 0x41c38e897b0006 0x8b400fc725003e 0x21e0438038810b 0x14b432582a90ae1))) (q (q (w 0x1b743a4808f0102 0x44007800d0e02 0x25ec0438003028a 0x193c05441058e4a) (w 0x1c4c31280df020a 0xc0a28377010a 0x4400680fd0ec2 0x1d22042cbc3001e)) (q (w 0x30344b781930e8a 0xcec1298ae3074e 0x21400f84490496 0x123c49a40a98656) (w 0x7bc0f68105959a 0xb640b680970e4a 0xb40a480a905ae 0x1d8404287010dba)))) (q (q (q (w 0x3c008800d01fa 0x112417684cf014e 0x412054c435003e 0x7b41848ae30d2a) (w 0x3b44b78725021e 0xb5c16c8a67012e 0xdc36e802d11ea 0x3c008800d0e02)) (q (w 0x133c0a38185014e 0x2141d083a302ce 0x10d400f844905da 0x3c00687650152) (w 0x7b45a240a98022 0x133405c89570d2a 0xb439284cf157e 0x4400687010dba))) (q (q (w 0x10d41768085001e 0x2f0a00fc01f0892 0xd6c606896f13ae 0x133c05386210ec2) (w 0xc0a2800f001a 0x4400f8ae30152 0xc3148144803f 0x34007801f0e26)) (q (w 0x3c00687650022 0x2bdc081401f8022 0x147c22f874d028a 0x34001801f0ed2) (w 0x51418b8011001e 0x3c008800d0006 0x7c07e87c8803f 0x1c742e7804e803f))))) (q (q (q (q (w 0x131c06f843f0b2a 0x15ec327859d0e92 0x117c4dd86390032 0x1594032836b07b2) (w 0x6ec61181d90ace 0x1124001803d006e 0x3400f8cb109a2 0xea00cc011001e)) (q (w 0x1c4c1ad817313b2 0x1344224897b0ee6 0x32c40068011001e 0x193c02d400d803e) (w 0x3600c800c801f 0x514006839b0205 0xe64101400d8006 0x25ec22481e712ae))) (q (q (w 0x166c19586390ca2 0xbe40e5892f058a 0x7c658800d15c6 0xc0a280fb086a) (w 0x52412d8b14801b 0xb142b285670592 0x52412d834a8023 0x1c9200cc2c9058a)) (q (w 0x2eac515400d801a 0x194291401f86b6 0xb61ad833100c2 0x219a01bc51d11e5) (w 0xf6314803b8006 0x171202dc25d0571 0xc44b406183a2 0x1cc41e040858c52)))) (q (q (q (w 0x1dc00640a98cba 0x22aa03ac07500f2 0x333203bc8a91412 0x1e603385230562) (w 0x19a06fc629109d 0x3ee19188ef02a2 0x3207ec6251185 0x18e2081c3930722)) (q (w 0x199c44f4105945e 0x24e42d58062820f 0x4262bb806080c7 0x42e4d883e11205) (w 0x43e2eb8ca90bf9 0xae2089c5410019 0x4561e083c7050e 0x148a089c53f0225))) (q (q (w 0x229a08ec0030c9e 0x834430411f8ee6 0x31e06381688247 0x18e2082c36d0209) (w 0xd9c5aa409b8136 0x26cc07d41278e8a 0x53400f40fb8902 0xd6c0b983270142)) (q (w 0x2ecc51088588257 0x29403a412f8006 0x4c65d2873c814b 0x214209ac51b0e61) (w 0x18a44194085810a 0x17b42f7800c826f 0x29e43e688c68273 0x20fc071883a8277))))))) (q (q (q (q (q (q (w 0x4fe0648b5081c7 0xf020a5c0031315 0x1484479414d8716 0x216a0abcba502a7) (w 0x52c46541678c52 0x5a600188aa8297 0x104a0b8c287177d 0x14b40b441758dd2)) (q (w 0x31412f801e82d3 0x7e0ad874d0a1a 0x56e1e381710781 0x22bc45c852d1145) (w 0x5e629c83b482e3 0x4f2009c0130279 0x25403a4015802a 0x2860508074812b))) (q (q (w 0x1d2060c0c100e9 0x2fc03a40c38186 0x4ce0998074817f 0x1d2096c12d00e9) (w 0x1440314075818a 0x3166298ace80c7 0x42a037ca7d00dd 0x4f62b28563038a)) (q (w 0x1cea0bdc0030f31 0x217a0bfc5b70b86 0x250401b41818f32 0x178c0c4c51d0e8a) (w 0x1e640c4885e831f 0x102c47d41898006 0x2a0c0af809f0b3e 0x714058856d19fe)))) (q (q (q (w 0x12ac16388571722 0xcac2e785ef0bda 0x1dd455a80370312 0x20cc17087370f5e) (w 0x216c42586371036 0x213c32781c7031e 0x217a0c4c85d0a2e 0x624097417b82f6)) (q (w 0xa40a9418982f6 0x133455f8b468053 0x2c8c580419d899e 0x2420d4c5d70bea) (w 0x2462a6854f08d6 0x192a0d5c0030275 0xfd426e41af8226 0xadc2618b5c8367))) (q (q (w 0xc2409f41b78cbe 0x7062ec8a6a827f 0xb2a01dc52d0075 0x117a0adc36502b6) (w 0x7262c98597093e 0x21bc42289c9113d 0x41404d41d18fee 0x78600b81c883bf)) (q (w 0x2aba0f2c4ad0515 0x14bc2a641f58a62 0x1d6c47141f7895a 0xac403342018f36) (w 0x81e1828702840b 0x1642105c3db0a9d 0x75c28a420d88e6 0x3ec01c420f811a))))) (q (q (q (q (w 0x16dc3ed42118cba 0x18943e986210f9e 0x166c044808b0c06 0x1f1c2968c668113) (w 0xe632780388117 0x22c01c86210fb5 0xe607287bf0112 0x18e2044c12d00cd)) (q (w 0x1ec2045c35501f6 0x18a43d740fb8616 0x3ea01cc03901ca 0x147403c40e5856e) (w 0x2c0c02140fb8006 0x28c200ec039003a 0x114c03340438aee 0x90c11d81330252))) (q (q (w 0x1c9c48a85908427 0xc8419181290426 0x1e643ea42178726 0x56a111c1890437) (w 0x1c183865d024e 0x9a408a41278346 0x18840664115878e 0x26a112c84902b7)) (q (w 0x2ee2113c65b146e 0x13b40648b090366 0x5361a7814c8367 0xc1c0d186570446) (w 0x86c0c042238006 0x222a116c3130437 0xb4a118c8890a5a 0x5ec1a7838b179a)))) (q (q (q (w 0x8c40bdc4cf014e 0xc0b88ba30006 0x16e141805a8463 0xef40c2854f00b1) (w 0xd3c1c5832100b6 0xc11682310302 0x4c0608bba80b7 0xefc0cc82b5002a)) (q (w 0x25141c5814d029e 0x19540018307069e 0x78c0f7880e8183 0x16c060821a829b) (w 0xc00383070446 0x67c08a405b8366 0x1944113809b0c72 0x6cc02d8365024e))) (q (q (w 0x16e00383070006 0xc1b2865103bd 0xd6c597809a822b 0x21a401d8864824f) (w 0x53e01c88e48077 0x26420c0c0391235 0xe448141998072 0x77e01c867e8367)) (q (w 0x1a0a029c03900a5 0xe433741e38072 0xc401c806c8447 0xc401c868080db) (w 0xc401c8670844f 0xe4018859e845b 0xc401c868a8463 0xc401c88e08467)))))) (q (q (q (q (q (w 0x8de01888fa846b 0x26c211ec0310cd5 0xe434f423f8062 0xc454542458062) (w 0xc401c8acc848f 0x93601886b08493 0x1d8a128c0390f1d 0xe413e42538072)) (q (w 0xe40c6425b8062 0xe43d2418d8062 0xc4576425f8062 0xe433642618072) (w 0xe45ca42658062 0xc45cb42678062 0xe41a442698072 0xe40188cfe84d7))) (q (q (w 0xe4018872884e7 0xc401c891c84eb 0xc401c82ae84fb 0xa0e01c890084ff) (w 0x2c3a062c0390189 0xe457a42858072 0xc401c8048850f 0xe4018800a8093)) (q (w 0xc401c80708017 0xa2601c82a880e3 0x62145c039178d 0xe401240198072) (w 0xe45a240258062 0xc459b428d8062 0xe4008428f8072 0xe4018810a8023)))) (q (q (q (w 0xc401c8cae8217 0x27e01c809e8523 0x4f2031c03900c5 0x70209ec0390062) (w 0x6720e0c0310072 0x2420cec0390062 0x6a2048c0310072 0x2a5a018c0390062)) (q (w 0xe410041a98072 0x8065bd85668073 0x1fb2149c2310331 0x32c44c4295936e) (w 0xa664c388788197 0x9442b642a5914e 0xe2c04542a78d56 0x20c423408b8ca2))) (q (q (w 0x22b2041ca91102a 0x22dc450852d0006 0x53c67380948553 0xb9c421414f83ba) (w 0x214a156c8c51056 0x8da157c8251456 0x9f206cc23101b2 0x147c39842b38316)) (q (w 0x1b4c15142b58c72 0x5a444f42b980da 0x9c6138874c82d3 0x23ca15dc30917a5) (w 0x194431b4027804e 0xb26314885c857b 0x1a1a166c003115a 0x23a167c8c50006))))) (q (q (q (q (w 0x1e6203dc07f00f6 0x2dea03fca5d0646 0x15945bb8b75027a 0x1ad438785df0b4e) (w 0x7bc5c38235045a 0xb5c13380db01ba 0x229c44b82ed05b2 0xddc3a3861f115a)) (q (w 0x188441e838b10ce 0xe4c1c8800d0906 0x9e441242d38f32 0xb8661781ae84f3) (w 0x20f2169c13b05a6 0x188c0bd42e386f2 0x4fa0bdc8af1112 0x31e0238309018e))) (q (q (w 0x78202cc00300b1 0x147c3a6850d0472 0x2e9c0a08432827f 0x50628f874d0a1a) (w 0x1b7a0f0c307196d 0x9dc2d683ed01b2 0x17d44c040d98ac6 0xe3c01a42398aba)) (q (w 0x5a60b488b4806b 0xc8a14ac29510ed 0x25c16c42eb8266 0x28e57280a285e7) (w 0xb4a17ac6050e89 0x18b453c86530bc6 0xe840b283a885f3 0xe8a0b2c5f70382)))) (q (q (q (w 0x1d1a17dc381000a 0xb2183c1b30c42 0x49c5fa8151036a 0x4da016c35b0136) (w 0x56c424864f010e 0x20d204dc003107a 0x20f411287c50056 0xc41d883f0fc6)) (q (w 0x38c64c402b8136 0xae01584eb09da 0x26e42180031445 0x1894421402b8056) (w 0x3e607c862a824f 0x287a0adc16f09c5 0x20943f7886700b6 0x22b417382f105da))) (q (q (w 0x2d5c311826a8617 0xafc02d87ef016a 0x95c48f88790e8e 0xb0c267430d90ce) (w 0x133a186c30d104a 0x1a6414580010176 0x65ab82570446 0x122413d81e70bc1)) (q (w 0x274c50089e10c3e 0x149c33a802f0002 0x219c1a181990366 0x2d5c41e805b0616) (w 0x1d1c2d3891f10f2 0x607582bf04ae 0x22a2017c2f90f31 0x42414c405b8c4e)))))))) (q (q (q (q (q (q (q (w 0x2414b880b004a 0x2b740ee81ad03fa 0xb1c51283a10376 0x1d1c44b837d132e) (w 0x20f41bc82ed072e 0x96456832d057e 0x38415186d10d41 0x9601288528213)) (q (w 0x229432c818f025d 0x214c31188af004a 0x19640c7805a804b 0x16e4298623115e) (w 0x14cc34a82b90741 0xde417d80931876 0x16c41e88a7114a 0x22b417b85f3004a))) (q (q (w 0x17f2012c853065a 0x16e0568247013e 0x17fc12c846b0365 0x268441e418f8c02) (w 0xa6631188ae84f7 0x7f404b80ed0211 0x270434a83a10012 0xbec4cb82c7144a)) (q (w 0x9ec41e8379004a 0xcb418988ad05ee 0x270441e40099156 0x158c1f0823d012e) (w 0x1b2436281e3013e 0x22b417b87470d96 0x27c1f08562804b 0x1aa4351823d0446)))) (q (q (q (w 0x58404c81250d4e 0x714012824f0632 0x189c0a3832d0e8e 0x1a541d183a10536) (w 0xbdc19682c70012 0x2617188ad132e 0x18042b684850469 0x2bfc1414025831e)) (q (w 0x5b42a840978bfe 0x1fc08d809d02c6 0x1b343678231027a 0x26649782a10bf2) (w 0x7c43f780d301e9 0x4b4050857305fa 0xfb41e483cb18fe 0x57c35e86e300fe))) (q (q (w 0x21e400e819903be 0x180c4c98469048e 0x17444548a4d0132 0xb0c13b810f012e) (w 0xcac3a382c1038a 0x24bc4058345068e 0xe2c4528ceb1112 0x1594433833910a6)) (q (w 0x40f08888803b 0x9aa03fc1bb0656 0xfac31184cf0292 0x27ea04bc7471112) (w 0x81c4058099816e 0x22b4433883d05e2 0x1fc3ca80ed8fde 0x74412894f0376))))) (q (q (q (q (w 0x91c2aa401d90ce 0x1fc069883c80ff 0x3243f7819301e6 0xb2c16882df014e) (w 0x63407b407f8e8e 0x2ac33a82350602 0xf8c26781b30fde 0x222448f83eb0002)) (q (w 0x1d1c13b810f00fe 0xd0c45288ad0656 0x7419f88250682 0x276200ec5650376) (w 0xcac0008889041e 0x8d2000c1bb072e 0xa2c0d989090702 0x243459f82dd0686))) (q (q (w 0x9dc176874708d2 0x229c2b2810f0ac6 0x8c203fc8ad0b4e 0xb6435987ef01a6) (w 0xe6441281cf0002 0xa7448682dd003a 0xbb403f8a010c06 0x1594087856304ee)) (q (w 0x645685a7114e 0x1fe3f7808d1015 0xe640d984690c05 0xe040e0890d0686) (w 0x159435581c305ae 0x229c00081ed0ac6 0x22b417687470b4e 0x23606d82508003)))) (q (q (q (w 0x22b4069c2e71079 0x13b406340f3904a 0x324c10d4007800e 0xbc443387ef018f) (w 0x22b4316883d05da 0x19541df40f581e6 0xadc3cc834f0716 0x3cc16f85a71156)) (q (w 0x133412b809681ef 0x219c07b86310aca 0x3d444480f3057e 0x25c17680cc812f) (w 0x18b40634097915a 0x219c0bd88670fde 0x25c405830305fe 0x3cc16f88ad0c5a))) (q (q (w 0x31e2d388aa812f 0x71c496826d0e75 0x4ba079c8af0cba 0x1d1407ac2630256) (w 0x71c32e80f3125a 0x2c8407640f3915e 0x229c4a781bb0f32 0xefa076c0f3072e)) (q (w 0x3ca07bc2b7060a 0x3b607688ab005e 0xbd2079c02f115d 0x3ec3f74109897e) (w 0x1d1428d8a4b06ce 0xddc07688250a2e 0x202c32b8897107a 0x229c08488ab17e2)))))) (q (q (q (q (q (w 0x3414c81c71152 0xe3c1c6883d10a6 0xd9c03c40fb8716 0x145c28e87450a36) (w 0x68410240798cba 0x197439880a9077e 0x113c56a80888153 0x90411d8213001a)) (q (w 0x6bc61787948113 0x42653c80fb0cae 0x4bc08481c7115d 0x3ec08488af0422) (w 0x192c1c481ae81f7 0xfa44cc41098cbe 0x145c03c88890fde 0xbc45780ed104a))) (q (q (w 0x145c492888880f3 0x22bc03c880b0396 0x1e60768825005e 0x3ec2e789071079) (w 0x21e40db880b114e 0x5fc079407980f2 0x31640e4407980f2 0xd405987ee821f)) (q (w 0x17bc14b8283001a 0x17fc2b184690bda 0x1d1c2d389e714f2 0x202c49c85cf072e) (w 0x2ce0e38214806b 0x4e408dc08b025d 0x241c01a88af0166 0x195c2e7883d00d2)))) (q (q (q (w 0x209403c88ab114e 0x22b406980fb01da 0x214a01ac0ed104a 0x229a03cc8250012) (w 0x3ca059c80b1876 0xbc45540d38ce6 0x219c41e8001005f 0x3ce58880ed806a)) (q (w 0x3ee2e3823b0a29 0x20f2079c0f31111 0x26b445741258002 0x22ac0048853005e) (w 0x2092017c03510ce 0xbe455802f01a6 0x169c01740d3921a 0x4ac52182d28257))) (q (q (w 0xe64429862d005e 0xd443380d30666 0x22a41908bb281a7 0x1d1431c803704c6) (w 0xde06988af06ee 0x1e2005c00b099d 0xdc3a2835d06d6 0xd443380d3115e)) (q (w 0x5ac0ad40378c9e 0xdc09288ae80f3 0xde017803510ce 0x9f424982a7114d) (w 0x1ab40cb83a71712 0x2dbc2a487470366 0x2f9c06d8a4b1336 0x225c17b80370d2a))))) (q (q (q (q (w 0x22b401a8867005e 0x16a413940d381e6 0xdc5f380db16de 0xbc44b82f701a6) (w 0x3cc456803510ce 0x49654980f281a7 0xaea069c0d31079 0x1d14267836b014e)) (q (w 0xc0440587ef0257 0x22bc069882505fe 0x3cc01a886701da 0x2704429412d915a) (w 0x75c614883d0f3a 0x146c01a88670256 0x22bc06988250e8a 0x225c26780a701da))) (q (q (w 0x634104412b81e6 0xe9c56980ab01e2 0x1a5c095880b053e 0xf8c0d981df0d5a) (w 0x1d1426684cf0496 0xdc2a4874716de 0xbc06980ed115e 0x3cc44b803510ce)) (q (w 0x782017c125025a 0x202c412836503a6 0xbbc17388670fde 0xd645682ed05e2) (w 0x2443387c50531 0x55c0148853104a 0x103c113862a8053 0x15b444b815f1506)))) (q (q (q (w 0x29342e781390656 0x2417b88530eb2 0x219c31688ad0afe 0xa432688ab0f8a) (w 0x90c5154037914e 0x28c1f082608157 0xde408682690ac6 0x27cc41e859b0286)) (q (w 0x22943a3863b0b26 0x24dc32688ab005e 0xa43e28867115a 0x2ac42988a7112e) (w 0x20f2014c037104a 0x272403f4035806a 0xa40da883d0ee6 0x225c0558853006a))) (q (q (w 0x1f144338037104a 0xd610d8029914e 0x22ac20787b9029d 0x15bc2b68b8702be) (w 0x1d642e781390bc6 0x1d1c44b883d006a 0x229c01488af002e 0x6ec0e982788053)) (q (w 0xb5c40581dd19ce 0xe2c41e88671876 0x25c45683770436 0xd601488a7115e) (w 0x55a01bc63f0c6d 0x209400488530c7e 0x1f144338029006e 0x14840a04029806a))))))) (q (q (q (q (q (q (w 0xde1b280e6806b 0x4bc32d87350059 0x1d3203fc02f0afe 0x194408a863901ea) (w 0x15fc03f80770376 0x15fc09d8365005e 0x1fc15e88a880ff 0x253c18686308147)) (q (w 0x742b140ab8b4e 0x34e051821a803b 0x30429589d70fdd 0xe2c07b889700ba) (w 0x20f403f88a90caa 0x222203fc0d3069e 0x28c45783970156 0x81a055c07f1156))) (q (q (w 0x34c05188af0f72 0x20f203fc07f1156 0x324c03f880b0132 0x25c45380d30156) (w 0x7203fc0a3115e 0x76486862f005e 0xe2c02e852b0b59 0x22ac316813b099a)) (q (w 0x26601788a5003a 0x4342a783450351 0x97c44b852b058a 0x133c066838b00ba) (w 0x2bcc04c813b1312 0x20941cb88a50e8e 0xbc04b862d00fe 0x94204cc01d1156)))) (q (q (q (w 0xa1c0de89070502 0x103406d82291016 0x7e43f780e5090a 0x153427084e30b8e) (w 0x1ec4eb810d054a 0x1742f180cd0a56 0x22943a3813b0052 0x2224316807f104a)) (q (w 0x22ac44b838b0132 0x1e540178097003a 0x743e288ae803b 0xb5a014cbb31152) (w 0x1240218383029a 0x3342db85e305ce 0x22a443c87471156 0x222432888971766))) (q (q (w 0x214c01788a50052 0x22bc456807f104a 0x1a40244043803a 0x222444b8043107a) (w 0xbc45287470052 0x2444456807f104a 0x22243e2812e8053 0x22c00e88af0052)) (q (w 0x9200ec01d115e 0x7445340258506 0xd7c2398750803b 0x178c2db89bb174e) (w 0x10e32681308053 0x1fba03dc5ad07d9 0x229405380c900be 0x17e00e8867005e))))) (q (q (q (q (w 0x22bc45588f71375 0x166c23285b10b52 0x29e45af879880ff 0x138424280908133) (w 0x16c40cc40a38a9a 0x24c05185330462 0x2cb4453883d0286 0x96431687471592)) (q (w 0x1644044833f058a 0x166c02b82bf0b26 0xbc452809705ba 0x29e43cc801d10ce) (w 0x8c454f40a3912e 0xbcc241801b0492 0x5140c58a6712ae 0x19e41d08a6d107a))) (q (q (w 0x28c1bb83931796 0xb1c3cc87470132 0xb1416e82590b36 0xcfc04b802f114a) (w 0x31a00dc01d10ce 0x219c16e8a790bc6 0x2dfa00dc01b003a 0x64418340998bae)) (q (w 0x244459f8a930416 0x74433802f114a 0x28e11886f9046a 0x22aa055c1b3158d) (w 0x20f400e88670002 0x159403f83ec8003 0x2cfc05181cf0402 0x1aac2b78b8712ba)))) (q (q (q (w 0x1b7c38685df120e 0x24dc118806d0d66 0x24c00d88250c3e 0x74433810d114e) (w 0x225c01788a5012e 0x600085f3107a 0x147c47b89210acd 0xa3a00dc001115e)) (q (w 0x14cc01885611586 0xf9c333804f153a 0xf6426e84ed10f2 0xaec40582ff0036) (w 0x92c28f88f70e8e 0x170456488ab0e9a 0x744338001115e 0x6e456802f114a))) (q (q (w 0x6c3f789c91079 0x15fc00e8867112e 0xddc059883c8037 0x214c0b98a5303ae) (w 0x22bc3a688ad0036 0x23c40b9401b8002 0x6c454812f0b3a 0x445785c11156)) (q (w 0xc0405b805e8037 0x219c00d80c90fde 0x222200dc8ad003a 0x17e053801b099e) (w 0xb6402f8c0d016d 0x22b400e886705da 0x295450e407f907a 0x6140c987ef0612)))))) (q (q (q (q (q (w 0x34403f832b0746 0x20f4176805f05b2 0x74433802f114a 0x1fe456801b1112) (w 0x1a3c0a284830469 0x22bc2bf82170482 0xb204bc8530002 0x6ec04b80770c9a)) (q (w 0xabc429835b02e6 0xddc1bc837f0702 0x22bc15f801d10ce 0x17c017801b0002) (w 0x1dc03f84cc80ef 0x1de00d8889107a 0x193431b802d025d 0x6c00088af005e))) (q (q (w 0x219c08f88528037 0x1dc405883d003a 0x80c0f388a6805b 0x17c01681730376) (w 0x22b417f8001115e 0x219c00d88ab053e 0x20f403b880b003a 0x5bc5f3883c8037)) (q (w 0x209400e886702da 0x62c2a7802d8036 0x1a3c13b8099046a 0x6c41280010012) (w 0xbc452801d10ce 0x94c2a8405f914e 0xea40b285fb0ada 0xcf433c81911506)))) (q (q (q (w 0x1a3c453805f013e 0x229400487470d1a 0x7443382f7005e 0x22b4000801b104a) (w 0x1de2ea8b7880bf 0x161c03fc5d1114d 0x1b1c37a822b08ce 0x26e449c8009046a)) (q (w 0x2bac03b8565038a 0x6c412805f0b3a 0xb6016801d10ce 0x1bcc11583ab0b0d) (w 0x2bec45240978d8a 0x26600e8867005e 0xbc45285ad1371 0x79403f80968147))) (q (q (w 0xb404c80a30332 0x16742b281c500ee 0x1d1c49c805f1372 0x219c01788a50012) (w 0xb600d8825003a 0x20f44cd827f114d 0xa445482f70e8e 0x22bc44b80431112)) (q (w 0x214c01688ab0002 0x22b400d88250012 0xe92000c01d10ce 0x13c44f400985ee) (w 0xdd200dc80910ee 0x42c11a401d82ba 0x153c25a8122805b 0x1b5c3f3402f8a9a))))) (q (q (q (q (w 0x6d4019404f90ca 0xc31480008067 0x1de0c882b280bf 0x339a03fc0030001) (w 0x159416b81bb03ba 0x21cc17683770b36 0xe2c0008621119a 0x1d6402b80030436)) (q (w 0x4310821b1092 0xbb416b40578006 0x4246318322812f 0x19541c58353056e) (w 0x228c49b81808133 0x194c17040a38ebe 0x5c448580a28167 0x2cc00086211146))) (q (q (w 0xb2051c0030436 0x120c45180dd01b6 0x28c1c88393001a 0x15942b182d909ce) (w 0xbb404b81ef03da 0x30ec40b809910e6 0x50c2cd875f0436 0x233446088490e82)) (q (w 0xb600180010c42 0x188416a8a0b1145 0xddc059874b0002 0x1c3a051c0030436) (w 0x15bc24885df045a 0xdfc1c080a30ae6 0x15fc40b809910e6 0x18843a085f30436)))) (q (q (q (w 0x1b204cc0030002 0x177c38682db02d6 0x15cc2b784910502 0xb404c82ef03ce) (w 0x17cc466857f1182 0xc00086211092 0x158c1ee8286805b 0x33c19e8bac8133)) (q (w 0x98435980c316f6 0xf841188885112a 0x2643fd83c907c6 0x1d7c48b826701ba) (w 0x139c5b38563012e 0xbb416c80d10aca 0x2664668c3b102e 0xa3c36189d303e5))) (q (q (w 0x228c06e809900da 0x25c0d68b6705b2 0x21cc24182ed0aca 0xe441c9838b001a) (w 0x15c10d857f06ee 0x431088cd0296 0xc2410e406d8006 0x71440b8831008e)) (q (w 0x1034203808d04ca 0x1fec16a85730636 0x228c3af80dd01ae 0x8ec4ee40a38376) (w 0x2124036821b0b8e 0x4310859b005a 0x2fc052402d8006 0xb6448b80d10ff6))))))))) (q (q (q (q (q (q (q (q (w 0x113c176810f1146 0xe2c006887308b2 0x212446683770726 0x22412080010c42) (w 0xc10d80570b22 0x262036c02d0b26 0x52c43985d700de 0x20446f86530cae)) (q (w 0x37406d808d054e 0xb5c16c81ed03de 0x1be00086210ebe 0xb542b981b104a1) (w 0x228c3af80db0146 0x2bc03180708133 0x944206856b099e 0x3ec0358a9309ca))) (q (q (w 0x13404c82db03da 0x8a43af86530296 0x228c037824103f2 0xc8c19582fb072e) (w 0x164c02b85910112 0x86c4248093005a 0x188403688c10c96 0x15ba026c0030002)) (q (w 0x17cc144822d12fa 0x5c43308081126e 0xbec049804d0e96 0x21243af857f072e) (w 0xc8c19588c11146 0x164c02b85910112 0x1b4325821b005a 0x13600180010c42)))) (q (q (q (w 0x12ac03480a309c5 0xee4418814b02e2 0x21cc4a2805d0cae 0x192c424806f009a) (w 0x2304451824103f2 0xcac0008621119a 0x1644044806d0646 0x86c016859300ae)) (q (w 0x2514418404d8006 0x13417682e710e6 0x23342c985910112 0x86c424802d00ae) (w 0x13600180010c42 0x86c2c980890b21 0x15e001802d00ae 0xc026849d12f1))) (q (q (w 0x23202ec02d0b22 0xb1443981c50126 0x20c41958353119e 0x1c5c28c88491182) (w 0x14ac3af808109c6 0x8ec229806700ae 0x188445188cd0e96 0x23c1c9815f0002)) (q (w 0x9040898591093a 0x134016805d0b26 0x2372016c0030436 0xb142f28c5700c2) (w 0x76c17b856f03ba 0x289c439870b1062 0x173c10d832b1752 0x230446685e30bde))))) (q (q (q (q (w 0x5c00180010c42 0x163c1908453005a 0xb410d81390726 0x173c2f2404d8006) (w 0xc0008621005a 0x1761f783d680af 0x1884460805711ba 0x19c02bc0030002)) (q (w 0xe4c191812900c7 0xc016821b0272 0x103c0c084e280db 0x1d7c29584e10ade) (w 0x228c01688c10b9e 0x1be00180010c42 0x1bc0c1815500c5 0x86c01681390726))) (q (q (w 0x2ea2031c3c90006 0x1334035406f97b2 0xf5c00183d907e6 0x88407f8c7c80d7) (w 0x289c3918061043e 0x7e4037870b00d6 0x241c40b85ef002e 0x173c2f1821b009a)) (q (w 0x4310802d1182 0xc7411280630006 0x1342cb8c4f00da 0xa9a00bc0030436) (w 0x186451804d80d2 0x5dc1218095044a 0x4e40af85cf0ebe 0xb446085e30296)))) (q (q (q (w 0xc10d80010c42 0x173c3af806080c7 0x178c0a5813902be 0x4310802d1182) (w 0x325c04a80618006 0x86c01681390726 0xb14418406b8006 0x7740dc81bb03a6)) (q (w 0x173c483856f102e 0xb400086211182 0x4cc18e806f8006 0xb409c822500d6) (w 0xcac00b80030436 0x21cc1a7883080d7 0x2124038c2ed05ce 0x431088cd00d6))) (q (q (w 0xbaa035c0030436 0xe4c00b806b149a 0xc10d802d0272 0x173c1ff85e4802f) (w 0xc01680010c42 0x1c603888cc80d7 0x86c00086211092 0x66c06740898006)) (q (w 0x2c6405887fb112a 0x2bc04e408f814e 0x27c100812107da 0x1acc25b85fd04aa) (w 0x8b411886e70dfe 0x134046840f081a 0x9204cc1ef03da 0x12ac0f780ad039a)))))) (q (q (q (q (q (w 0x184012c56f058e 0x2ea41a784651062 0x23343af821b072e 0x230409c815f0b9e) (w 0x178c2bd81fb0296 0xb404482250656 0x18600180010c42 0xb1c047805b0e95)) (q (w 0x57c3af821b0012 0xcac2bd85790272 0x23042e7856f03de 0x431088cd044a) (w 0xc01685e30296 0x282c04c405b8112 0x16c4188a2708ca 0x23420782a70462))) (q (q (w 0x15bc2b681ed03de 0x86c451806110e6 0x4e40af85cf0ebe 0x431088c10296) (w 0xb42f185790836 0x1ac00b82250006 0x18c035805c80b7 0x174513801c80bb)) (q (w 0x5dc2c7823b0af2 0xb42f1821b0272 0x9411f401d8006 0xe1c23288310db2) (w 0x741cb8ba9069e 0x15bc0f681ef05b2 0x16c06880630792 0x18a41958089044a)))) (q (q (q (w 0x4e40af85cf0ebe 0x2304466814b0436 0x15ec0fd80010c42 0xb42f1806b002e) (w 0x163c03640178006 0x4e41c983210476 0xc016806b0436 0x5c52682eb002e)) (q (w 0x86c01681390726 0x1ac02b40178006 0x306c13780670b12 0x5c2c583210bc6) (w 0x86c01681390726 0x1bc099401d8006 0xcac4248071003a 0x5c2c583210652))) (q (q (w 0xb410d81390726 0x6ac00180010c42 0x211c01f88708007 0x83447b4017976e) (w 0x16dc32685e30c72 0x178c0ae836e803b 0x1cc200ec01d0052 0x16dc4dd801d041a)) (q (w 0x212a00ec0030bc6 0xec3334025807a 0x18b4001402990d2 0xfe52b8892805b) (w 0x231202bc81f1105 0x354450405b8ef2 0x186399875a80bb 0xa32031c065190d))))) (q (q (q (q (w 0x374046406b8046 0x1be2b4813c80db 0x2038c5110001 0x13dc23140018a1a) (w 0x5627b80148113 0x148a009c4f70025 0x194415a408d89ee 0x1e1078006811f)) (q (w 0x2052039c01700e5 0x106020884705d2 0x26616f8b5906d1 0xc02f808b1035) (w 0xe34155809880bf 0x1fa04ec0830cae 0x2a9c03b40a39706 0x1552052c4b50aa6))) (q (q (w 0x108c20f8aff121e 0x2b625a8255154a 0x1dc0c98aff0849 0x14c411986770aaa) (w 0xa6c0568405014a 0x1de25a8aa50c02 0x28a052c05f092d 0x2e04001864f010e)) (q (w 0x7ac11640ad80fe 0x104437586f1047e 0x8b404f82768163 0x2c437886e9015e) (w 0x13341f181f50822 0x282c41140af899e 0x2c603f80ad104e 0x91c0e081a5047d)))) (q (q (q (w 0x7d457d8add0bea 0x10342ec84cf13a2 0x17d42a640b38102 0x704370807b0ac6) (w 0x58c0b5895880f7 0x20420680b300f6 0x294414872f1046 0x74416805f103a)) (q (w 0x1fc05688270146 0x17c296882280bf 0x17e03f80ad104e 0x208c29682891031) (w 0x20a4397856f0ada 0x17c03f80ad104e 0x3bc411405f8162 0x209c414807f00be))) (q (q (w 0x1a6c378405f815a 0x1382051c4130176 0x62c14940a5881a 0x301401940ad8322) (w 0x1c40334033864e 0x19e0a8801303aa 0x2312058c2e50ff1 0x5405040b78c4a)) (q (w 0x2fe266803e8143 0x10740c28a5500ad 0x13842a780a701a2 0xb7c05f84cf09c6) (w 0x211c1b4803f0106 0x25ac0be8a6e817f 0x20c02384970346 0x157a060c4ef05be))))))) (q (q (q (q (q (q (w 0xda424b809d0226 0xdca04ec36909de 0xf0415881591752 0x130405486570132) (w 0x13bc04e81190182 0x211c24b82df0346 0x2fa04cc083008e 0x2924276805d01c6)) (q (w 0x26441f808305be 0x2a631282ac813b 0xc03f84970f8a 0x2fc267803e817f) (w 0x17201fc09d014e 0x26441f807f12c6 0x211c1b4803f030a 0x20cc31480cc807f))) (q (q (w 0x176001849706aa 0x244441c81530151 0x1fc01688490ca2 0x17401f8057092e) (w 0x33341588744805b 0xb9c02f403f8cba 0xe2c1644057805a 0x15402ec19f0782)) (q (w 0x1fc00186510e4e 0x2a402b82df092e 0x36c01c405580fe 0x2c4417403981ba) (w 0x154016c02d06d2 0xfe09a803e80ab 0x15c164808b092d 0x174046407180e2)))) (q (q (q (w 0x1cc401f807f0ca2 0x20c016805705be 0x1540478071092e 0x222016c003092e) (w 0x14b4144403f88e6 0x15e298823480ab 0x21c202ec5d7127d 0x2cea020c04111ae)) (q (w 0xbb4071407186b6 0x3262041c2a90076 0x145c041800705da 0x1c401280170082) (w 0xaea003c01705be 0x1c4166404186d6 0x1e003801705be 0x22fa00bc3d90acd))) (q (q (w 0x74442d407181de 0x2260eb8c008107 0x224168408d9852 0x1d3401a808c8113) (w 0x754044408d8a3e 0x234097408985a2 0x28ac1c98014811b 0x7e4110825d064e)) (q (w 0x7c03a89d90af2 0x1d3400080350a12 0xea00fc5c10a42 0x32c017852d052a) (w 0x114000801f0106 0x23400fc5c10a2e 0x2045de889c805f 0x5401f84a707fe))))) (q (q (q (q (w 0x40c1c986410c86 0x18c5298ae70376 0x446f812f1852 0x147c28b84c90a42) (w 0x170401780c90e9a 0xd6044874c805f 0x91400d401f803e 0x6e048852d0a62)) (q (w 0x6c437802910c1 0x8c46f82d7029a 0x25401585650ace 0x2f5400a84830222) (w 0x18c0d3800d06ee 0x410b867b0a12 0x3ac09f824b0a42 0x16fc06480410096))) (q (q (w 0xbc00385c10a2e 0x1d3400f89c70376 0x31ac5b28020801b 0x400688050e42) (w 0x1d3400f80c90082 0x1e00385c10a2e 0x271c0dd801709b9 0x2272006c0c909da)) (q (w 0x13c31287f5030e 0x26c053807f11be 0x1c00680350a2e 0x85c09c80e8802b) (w 0x5c3148072802f 0x145c3a68001014e 0x63a68089002a 0x131c3ec85ed0b29)))) (q (q (q (w 0x1c0068000802b 0x13c4344001975e 0x199c4264007906a 0x3603f852d10b6) (w 0x4ba00bc6291095 0x18a40c4401b935a 0x2df40558552803f 0x258a010c193138a)) (q (w 0x16a44e540238322 0x1dc0e081b30053 0x12d42aa81911136 0x14b429888770012) (w 0x237c02f803b02d2 0x125c021893b00fe 0x132017c0010a2e 0xd64cd80db00f6))) (q (q (w 0x199c43e840d106e 0x132c0408a0b1102 0x21da01fc04300fe 0x237c02f803f020e) (w 0x125c021893b00fe 0xfe01780010a2e 0xfc430866710dd 0x10c03f88df005e)) (q (w 0x1c4450402f8a2e 0x145c0178883116e 0x10045b5402f80fe 0xc433c8191067a) (w 0x1d3201fc09f0b52 0x1f42b685cf01d2 0x8cc376803f0ac6 0x24e43a1841b0462)))))) (q (q (q (q (q (w 0x104034883a8083 0x14bc312889d1136 0x5a402c852d0a62 0x10c02f807f0076) (w 0x145c0008497005e 0x45c10c84428083 0x11c0c284a904e2 0x6ec4b1854d0476)) (q (w 0x1d3431a8813008b 0x13b43198aad1266 0x22f449880210fee 0x189400488c302ae) (w 0x106c021875710de 0xbc02c8a0b01a2 0x10427083ff00be 0x145c000849700fe))) (q (q (w 0x103401a81268043 0x106c265886d1176 0x10402c8a0b09c2 0x1894010805f005e) (w 0x145c24b893b00fe 0x114407404b8002 0x2ab4499874d0c6a 0x34451684ed0c66)) (q (w 0x55c27083ff1416 0x8dc56b80f8808b 0x16a404f82230de6 0xac49981c501b2) (w 0x18b40118939006a 0x106c189805f0996 0x24c449d86251416 0x125c03f84e1081a)))) (q (q (q (w 0x1a4036402b8002 0xac0088835038a 0x282c189862d008a 0x138402f802f00b2) (w 0x24ec010807f0082 0x12c0008517092e 0x1e40c589588023 0x86270840d00f6)) (q (w 0x15340fb84b30159 0x1d0c049802b8a9e 0x227c49c889b1076 0x10402c801110ca) (w 0x17c03f8517092e 0x2d42008c0430002 0x110c21e821909b6 0x11c11d801504e2))) (q (q (w 0x148428f86350376 0x2ab449988150e9a 0x275c3fc84ed0c66 0x17c021815707fe) (w 0x22dc03f80810002 0xb3c15488470a2e 0x145c01780111142 0x1552008c001005a)) (q (w 0x103401a4015815a 0xd6008812e805f 0x204505841b005d 0x20cc00688570a5a) (w 0x18a403f84cb10a2 0xd400e88df02ce 0x145c02f807f00c2 0x52000c0110002))))) (q (q (q (q (w 0x3625a802900ba 0x600880010049 0x3603b85d90019 0x27c25b827d0c05) (w 0x257420382388023 0x4637c8010802b 0x8c40d9809f137d 0x1440084025846a)) (q (w 0x1382008c231004a 0x18e2012c485090e 0x2a540cc402986b6 0x184397402f95f6) (w 0x10637e84b8806b 0xc9c1c980130141 0x1d14131849b1456 0x3e007807f06b6))) (q (q (w 0x19cc3278105025e 0x9e28e80268027 0x28aa009c64f0026 0x76461180670726) (w 0x2d45c48c088087 0x10c60687f5017a 0xa40a8811d00ca 0xcc2b28a110b36)) (q (w 0x29c0fb81730376 0x16c0fa8a93099e 0xd6c436888f1086 0x3f446f812f0c4a) (w 0x10e009807f0002 0x1ce45fa81510065 0x1934097835b0052 0x132019c0430053)))) (q (q (q (w 0x282c06d888d0042 0x221c296810d0cce 0x2244445873f00fe 0x218c00e883905da) (w 0x8601980130002 0xba021c01300b1 0x16ac296808102ea 0x244445e889b03ee)) (q (w 0x1a642fa8040805f 0x2b7402a80bb0ade 0x2044e88023126e 0x15b2020c52d0dae) (w 0x7dc2d580af0062 0x15940178041113e 0x133c4a38a931222 0x312017c4cd07c6))) (q (q (w 0x7dc57d8add1422 0x2114071883b1082 0x29c0b981bb005e 0x133426781f507c6) (w 0xafc0218a93128e 0x4c019801d00fe 0x1a4126402f8042 0x153c086886b028e)) (q (w 0x1c01d886501d6 0x21bc26781f7106a 0x21a4019801d00fe 0x1e0108013005e) (w 0x28a010c0df00fd 0x204505802301b6 0x59c0fb80850dae 0x13341f184cf1222)))))))) (q (q (q (q (q (w 0x36c059804c805f 0x18a4428852d1416 0x7d44a3802f02ce 0x4dc03f801d11be) (w 0x4010801700fe 0x4c01982bf00fe 0x23fc6064007800e 0x1c000889306b6)) (q (w 0xaa44eb87f90592 0x2284009807f108e 0x6fc2b24017800e 0x274c2eb84e30072) (w 0x22fc03488a1014a 0x842d5802a8043 0x232445f875b00d2 0x5c40a8033003a))) (q (q (w 0x1fc42388710552 0x1e0038013116e 0x3a009c52f00ad 0x3e3278673020a) (w 0x1a4498801110d9 0x227445d801502f2 0x2bcc31288c31086 0x400d893d148e)) (q (w 0x1c02f854900fe 0x7c32780868023 0x7fa008c07f0022 0x15d200ac1cd0676) (w 0xcec4e881df004a 0xf8c12d84e1058a 0x2afc29680b907d6 0x227448884cf099a)))) (q (q (q (w 0x237c312875310da 0x22740498048802f 0x189400b886d1086 0x125c523894711be) (w 0x4402f807f0002 0xbcc1634017800e 0x180c037839d073e 0x8c4123803f0aaa)) (q (w 0x7dc01585310026 0x1f2009c093002a 0x8cc2b685630dda 0x7dc1c085f90bf6) (w 0x19e419e85550752 0x4c04981910046 0x22344488015001a 0x3644588631072))) (q (q (w 0x21041bf81e9012d 0x16d40fb80c50e9e 0x9d438283e30aca 0x14c55f84cd033a) (w 0x237c00484cf03ea 0x62004ca9315e6 0x13341488275007a 0x2bcc5498009099e)) (q (w 0x17c03f8035001a 0x5c00e857f092e 0x1c00880010c5a 0x1fc00e80b68013) (w 0x7b411781b0801b 0x27c035825b0d8a 0x24e455f84cd065a 0x1d6c312800b0522))))) (q (q (q (q (w 0xb44498af300d2 0x21c446488bf108e 0x1fc003805f0012 0x6004800d0002) (w 0x1a7411a80e11639 0x14c4002854e800f 0x260e38000800b 0x6541f185350189)) (q (w 0x2a4c5798abf099a 0x46a006c1011272 0x215a008c0010f8a 0x9340d48069066a) (w 0x258c14280068027 0x262457980050026 0x2102002c1f7157e 0x2c002883b001a))) (q (q (w 0x22c06f89891526 0x402f807f072e 0x1602c893d005a 0x403f808b02cd) (w 0x1600087c5000a 0x16002811b0001 0x400280090235 0x1415e8000800b)) (q (w 0x140008011022a 0x9c007801e800f 0x1fc3288005000e 0x7409740078002) (w 0x1600280010116 0x1400380370051 0x30002 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4034,(R u1 Z15 1),(R u1 Z15 1)⟩,Z957,Z1748,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4109,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1130 7),(R u110 (R u70 Z1951 70) 110),Z3376⟩,⟨Z565,Z1394,(R (R Z2328 u105 105) u125 125),Z3756⟩,⟨(R u71 Z732 71),Z1540,(R u61 Z2702 61),Z3958⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4052,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1000,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u65 Z399 65),(R (R Z4129 u107 107) u124 124),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1184,(R u71 Z2002 71),Z3427⟩,⟨Z587,(R (R Z1476 u89 89) u125 125),(R u110 Z2374 110),Z3897⟩,⟨Z781,(R (R Z1609 u64 64) u160 160),(R u50 Z2758 50),Z3976⟩⟩,⟨⟨⟨Z162,(R (R Z4071 u91 91) u115 115),Z162,Z162⟩,Z1045,Z1849,(R u127 Z3246 127)⟩,⟨⟨Z450,(R Z4156 u115 115),Z450,Z450⟩,Z1280,Z2048,Z3501⟩,⟨(R Z631 u69 69),Z1496,(R u127 Z2418 127),Z3918⟩,⟨Z850,Z1636,Z2793,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4090,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1091 70),(R Z1901 u69 69),(R Z3316 u124 124)⟩,⟨Z496,Z1376,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3633⟩,⟨(R u7 Z688 7),Z1518,(R u50 Z2560 50),Z3936⟩,⟨Z902,(R u50 Z1699 50),(R Z2832 u63 63),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4038 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z977 u52 52) u148 148),Z1757,Z2896⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4114,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1148 71),(R u7 Z1968 7),Z3384⟩,⟨Z570,Z1415,(R u110 Z2359 110),Z3820⟩,⟨Z746,Z1562,Z2729,Z3962⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4057 u115 115),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1004,Z1829,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z424,Z4135,Z424,Z424⟩,Z1193,Z2011,Z3446⟩,⟨Z609,(R (R Z1480 u89 89) u125 125),(R u110 Z2381 110),Z3902⟩,⟨Z791,(R (R Z1613 u64 64) u160 160),(R u50 Z2765 50),Z3984⟩⟩,⟨⟨⟨Z188,(R Z4075 u91 91),Z188,Z188⟩,(R Z1054 u69 69),(R Z1874 u5 5),(R u127 (R u123 Z3256 123) 127)⟩,⟨⟨Z463,(R Z4162 u124 124),Z463,Z463⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z2063,Z3521⟩,⟨(R u6 Z650 6),Z1502,Z2435,Z3922⟩,⟨(R u50 Z858 50),Z1640,(R Z2802 u114 114),Z4000⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4094,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1099 70),(R u6 Z1918 6),Z3320⟩,⟨(R (R Z526 u91 91) u107 107),Z1380,Z2260,Z3642⟩,⟨(R u7 Z697 7),Z1523,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3944⟩,⟨Z909,(R u50 Z1707 50),(R u127 Z2840 127),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4043,(R u65 Z27 65),(R u65 Z27 65)⟩,Z987,Z1768,Z2904⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4119,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1155 71),(R u7 Z1977 7),Z3390⟩,⟨Z575,(R (R Z1426 u91 91) u124 124),(R u110 Z2363 110),Z3854⟩,⟨Z755,(R u127 Z1575 127),(R (R Z2747 u113 113) u125 125),(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4061,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1031,Z1838,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨Z431,(R Z4141 u115 115),Z431,Z431⟩,Z1200,Z2023,Z3472⟩,⟨Z616,Z1484,Z2386,Z3908⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z1621,(R u50 Z2770 50),Z3988⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4080 u107 107),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1069 6),Z1883,(R u127 Z3294 127)⟩,⟨Z474,(R (R Z1320 u89 89) u122 122),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3548⟩,⟨(R u110 (R u70 Z668 70) 110),Z1509,(R (R (R Z2459 u46 46) u64 64) u176 176),(R Z3928 u115 115)⟩,⟨Z872,(R u65 Z1670 65),Z2807,Z4006⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4099 u124 124),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1105,(R u70 Z1938 70),Z3328⟩,⟨Z538,Z1385,(R (R Z2270 u107 107) u124 124),Z3651⟩,⟨(R u71 Z714 71),Z1531,(R (R (R Z2617 u49 49) u52 52) u179 179),(R Z3949 u91 91)⟩,⟨Z919,Z1721,(R Z2855 u115 115),Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4048 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z995,(R (R Z1798 u107 107) u115 115),Z2909⟩,⟨⟨(R u1 Z373 1),(R Z4124 u107 107),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1168,(R u71 Z1993 71),Z3417⟩,⟨Z579,(R (R Z1449 u25 25) u157 157),(R u110 Z2368 110),Z3868⟩,⟨Z771,Z1589,(R (R Z2752 u113 113) u125 125),Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4066 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1037,Z1843,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z440,Z4145,Z440,Z440⟩,Z1212,Z2034,Z3495⟩,⟨Z625,Z1488,Z2395,Z3912⟩,⟨(R (R Z840 u89 89) u113 113),Z1628,Z2782,Z3992⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4085,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1076 6),Z1890,Z3304⟩,⟨Z487,(R (R (R Z1345 u25 25) u59 59) u155 155),Z2158,Z3608⟩,⟨(R u70 Z676 70),Z1513,(R u110 Z2465 110),Z3932⟩,⟨(R Z894 u114 114),Z1693,Z2813,(R Z4010 u124 124)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4104,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1118 7),(R u110 (R u70 Z1946 70) 110),Z3355⟩,⟨Z554,Z1390,(R (R (R Z2298 u41 41) u46 46) u173 173),Z3689⟩,⟨(R u71 Z726 71),Z1535,(R (R (R Z2694 u114 114) u115 115) u124 124),Z3953⟩,⟨(R (R Z950 u91 91) u115 115),(R Z1743 u114 114),Z2869,(R Z4029 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4035,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z973 u52 52) u148 148),Z1751,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z315,(R Z4110 u124 124),Z315,Z315⟩,(R u71 Z1139 71),Z1958,Z3378⟩,⟨Z566,Z1395,(R u110 Z2356 110),Z3757⟩,⟨Z735,Z1545,(R u61 Z2714 61),(R Z3959 u107 107)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4053 u107 107),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1001,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u65 Z405 65),(R Z4130 u107 107),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1186,(R u71 Z2003 71),Z3441⟩,⟨(R Z601 u5 5),(R (R Z1477 u89 89) u125 125),(R u110 Z2377 110),Z3898⟩,⟨Z784,(R (R Z1610 u64 64) u160 160),(R u50 Z2759 50),Z3980⟩⟩,⟨⟨⟨Z163,(R Z4072 u91 91),Z163,Z163⟩,Z1048,Z1850,(R u127 Z3247 127)⟩,⟨⟨Z451,Z4158,Z451,Z451⟩,Z1286,Z2054,Z3505⟩,⟨Z633,Z1497,(R u127 Z2422 127),(R Z3919 u107 107)⟩,⟨(R u50 Z852 50),Z1637,Z2794,Z3997⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4091,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1093 70),(R Z1903 u69 69),Z3317⟩,⟨Z501,Z1377,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3635⟩,⟨(R u7 Z691 7),Z1519,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3940⟩,⟨Z903,(R u50 Z1701 50),(R u127 Z2834 127),(R Z4017 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4039,(R u65 Z23 65),(R u65 Z23 65)⟩,Z981,Z1758,Z2898⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4115,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1150 71),(R u7 Z1971 7),Z3385⟩,⟨Z572,Z1418,(R u110 Z2360 110),Z3823⟩,⟨Z749,(R u127 Z1564 127),Z2730,Z3963⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4058,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1025 u5 5),Z1831,(R (R u61 Z3129 61) u63 63)⟩,⟨⟨Z425,Z4136,Z425,Z425⟩,Z1194,Z2016,Z3469⟩,⟨Z610,Z1481,Z2382,Z3904⟩,⟨Z792,Z1614,(R u50 Z2766 50),(R Z3985 u91 91)⟩⟩,⟨⟨⟨Z189,Z4077,Z189,Z189⟩,Z1057,(R Z1875 u5 5),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z468,Z4163,Z468,Z468⟩,(R (R Z1317 u89 89) u122 122),Z2117,Z3524⟩,⟨(R u70 Z661 70),Z1505,Z2444,Z3923⟩,⟨(R u50 Z860 50),(R u1 Z1644 1),(R Z2804 u114 114),(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z4096 u115 115),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1100 70),(R u6 Z1921 6),Z3321⟩,⟨Z527,Z1381,Z2262,Z3644⟩,⟨(R u7 Z703 7),Z1525,Z2613,Z3946⟩,⟨Z911,(R u50 Z1710 50),(R u127 Z2841 127),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4044,(R u65 Z31 65),(R u65 Z31 65)⟩,Z990,Z1769,Z2906⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4120 u124 124),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1156 71),(R u7 Z1978 7),Z3412⟩,⟨Z576,Z1428,(R u110 Z2365 110),Z3865⟩,⟨Z758,(R u127 Z1576 127),(R (R Z2748 u113 113) u125 125),Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4063 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,Z1839,(R u110 Z3198 110)⟩,⟨⟨Z433,Z4142,Z433,Z433⟩,Z1202,Z2025,Z3488⟩,⟨Z618,Z1485,Z2387,(R Z3909 u91 91)⟩,⟨(R u65 Z821 65),Z1622,(R u50 Z2771 50),Z3989⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4081,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1071 6),Z1884,(R u127 Z3298 127)⟩,⟨Z480,(R Z1321 u122 122),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3550⟩,⟨(R u70 Z670 70),Z1510,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3929⟩,⟨Z873,(R u65 Z1673 65),Z2809,Z4007⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4100,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1110,(R u110 (R u70 Z1940 70) 110),Z3351⟩,⟨(R (R Z550 u44 44) u140 140),Z1386,(R (R Z2272 u107 107) u124 124),Z3661⟩,⟨(R u71 Z717 71),Z1532,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),(R Z3950 u91 91)⟩,⟨Z921,Z1724,Z2859,(R Z4026 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4049,Z35,Z35⟩,Z997,Z1799,Z2910⟩,⟨⟨(R u1 Z379 1),(R (R Z4126 u107 107) u115 115),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1172,(R u71 Z1997 71),Z3420⟩,⟨Z580,Z1457,(R u110 Z2369 110),Z3870⟩,⟨Z772,Z1590,Z2753,(R Z3973 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4067 u91 91) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1039,Z1846,(R u127 (R u123 Z3242 123) 127)⟩,⟨⟨Z442,(R Z4153 u115 115),Z442,Z442⟩,Z1213,Z2038,Z3496⟩,⟨(R Z627 u69 69),Z1492,(R Z2406 u63 63),Z3914⟩,⟨Z845,Z1633,Z2783,Z3993⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4086,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1077 6),Z1892,Z3305⟩,⟨Z490,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u110 Z2161 110),Z3610⟩,⟨(R u110 (R u70 Z677 70) 110),Z1514,Z2470,(R Z3933 u124 124)⟩,⟨(R Z896 u114 114),Z1695,Z2818,Z4011⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4105,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),(R u70 Z1947 70),Z3372⟩,⟨Z557,Z1391,(R u110 Z2304 110),Z3690⟩,⟨(R u71 Z727 71),Z1536,(R (R (R Z2695 u114 114) u115 115) u124 124),Z3954⟩,⟨Z951,(R Z1744 u114 114),Z2875,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4036,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z975 u52 52) u148 148),Z1752,Z2890⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4111,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1142 71),(R u7 Z1965 7),Z3380⟩,⟨Z568,Z1412,(R u110 Z2357 110),Z3817⟩,⟨Z739,Z1546,(R u61 Z2715 61),(R Z3960 u107 107)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4054,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1002,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4132,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1190,(R u71 Z2004 71),Z3443⟩,⟨(R Z602 u5 5),(R Z1478 u125 125),(R u110 Z2379 110),Z3900⟩,⟨Z787,(R (R Z1611 u64 64) u160 160),(R u50 Z2760 50),Z3982⟩⟩,⟨⟨⟨Z164,(R Z4073 u91 91),Z164,Z164⟩,(R Z1051 u69 69),Z1851,(R u127 (R u123 Z3254 123) 127)⟩,⟨⟨Z457,(R Z4159 u124 124),Z457,Z457⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z2059,Z3517⟩,⟨(R u6 Z635 6),Z1499,(R u127 Z2424 127),(R Z3920 u107 107)⟩,⟨(R u50 Z854 50),Z1638,(R Z2800 u114 114),Z3998⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4092 u107 107),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1095 70),Z1905,Z3318⟩,⟨(R (R Z524 u91 91) u107 107),Z1378,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3639⟩,⟨(R u7 Z694 7),Z1520,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3941⟩,⟨Z905,Z1704,Z2835,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,Z985,Z1760,Z2902⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4117 u115 115),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1152 71),(R u7 Z1973 7),Z3386⟩,⟨Z573,(R (R Z1423 u91 91) u124 124),(R u110 Z2361 110),Z3824⟩,⟨Z751,(R u127 Z1569 127),Z2736,Z3964⟩⟩,⟨⟨⟨Z88,Z4059,Z88,Z88⟩,(R Z1027 u5 5),Z1834,Z3158⟩,⟨⟨Z427,(R Z4137 u124 124),Z427,Z427⟩,Z1196,Z2019,Z3470⟩,⟨Z612,Z1482,Z2383,Z3906⟩,⟨(R u1 Z795 1),Z1615,Z2767,(R Z3986 u91 91)⟩⟩,⟨⟨⟨Z190,Z4078,Z190,Z190⟩,(R u6 Z1060 6),(R Z1876 u5 5),(R u127 Z3292 127)⟩,⟨⟨Z469,(R Z4165 u124 124),Z469,Z469⟩,(R (R Z1318 u89 89) u122 122),(R (R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58) u170 170),Z3545⟩,⟨(R u70 Z664 70),Z1506,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3924⟩,⟨(R u50 Z863 50),(R u1 Z1647 1),(R Z2805 u114 114),(R Z4004 u115 115)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4097,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1102 70),(R u6 Z1924 6),Z3322⟩,⟨Z528,Z1382,Z2264,Z3645⟩,⟨(R u7 Z704 7),Z1526,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3947⟩,⟨Z913,Z1715,(R u127 Z2846 127),(R Z4022 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4045 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,Z992,Z1773,Z2907⟩,⟨⟨Z368,Z4121,Z368,Z368⟩,Z1158,(R u71 Z1988 71),Z3413⟩,⟨Z577,(R u61 Z1432 61),(R u110 Z2366 110),Z3866⟩,⟨Z760,(R Z1581 u91 91),(R Z2750 u125 125),Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4064 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1034,Z1841,(R u110 Z3200 110)⟩,⟨⟨Z434,Z4143,Z434,Z434⟩,Z1204,Z2028,Z3489⟩,⟨Z619,Z1486,Z2389,(R Z3910 u91 91)⟩,⟨(R u65 Z824 65),Z1626,Z2777,Z3990⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4082,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1073 6),Z1886,(R u127 Z3299 127)⟩,⟨Z481,Z1339,(R u110 Z2154 110),Z3551⟩,⟨(R u70 Z673 70),Z1511,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3930⟩,⟨Z876,(R u65 Z1679 65),Z2810,Z4008⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4102,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1113 7),(R u70 Z1941 70),Z3352⟩,⟨(R (R Z551 u44 44) u140 140),Z1387,(R (R Z2274 u107 107) u124 124),Z3663⟩,⟨(R u71 Z720 71),Z1533,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3951⟩,⟨Z925,Z1730,Z2862,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4050,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z998,Z1800,Z2911⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R Z4127 u107 107),(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,Z1178,(R u71 Z1999 71),Z3424⟩,⟨Z583,Z1462,(R u110 Z2371 110),Z3871⟩,⟨Z775,Z1595,(R u50 Z2754 50),(R Z3974 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4068 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1041,Z1847,(R u127 (R u123 Z3243 123) 127)⟩,⟨⟨Z443,(R Z4154 u115 115),Z443,Z443⟩,Z1214,Z2043,Z3498⟩,⟨(R Z628 u69 69),Z1493,(R u127 Z2411 127),Z3916⟩,⟨Z847,Z1634,Z2787,Z3994⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4087 u124 124),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1086 70),Z1895,Z3306⟩,⟨Z493,(R (R Z1347 u59 59) u155 155),(R (R Z2167 u105 105) u122 122),Z3613⟩,⟨(R u110 (R u70 Z679 70) 110),Z1516,(R u110 Z2473 110),(R Z3934 u124 124)⟩,⟨Z898,(R u50 Z1696 50),Z2819,Z4012⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4107 u115 115),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1127 7),(R u110 (R u70 Z1949 70) 110),Z3373⟩,⟨Z560,Z1392,(R u110 Z2306 110),Z3692⟩,⟨(R u71 Z729 71),Z1537,(R (R (R Z2697 u114 114) u115 115) u124 124),Z3956⟩,⟨Z952,(R Z1745 u114 114),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4037,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z976 u52 52) u148 148),Z1754,Z2892⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4113 u107 107),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1144 71),(R u7 Z1967 7),Z3382⟩,⟨Z569,Z1413,(R u110 Z2358 110),Z3818⟩,⟨Z745,(R Z1558 u63 63),(R (R Z2723 u49 49) u181 181),Z3961⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4055,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1003,Z1828,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z421,(R Z4134 u115 115),Z421,Z421⟩,Z1191,Z2005,Z3445⟩,⟨(R Z604 u5 5),(R (R Z1479 u89 89) u125 125),(R u110 Z2380 110),Z3901⟩,⟨Z789,(R (R Z1612 u64 64) u160 160),(R u50 Z2764 50),Z3983⟩⟩,⟨⟨⟨Z187,(R (R Z4074 u91 91) u124 124),Z187,Z187⟩,(R Z1053 u69 69),Z1852,(R u127 (R u123 Z3255 123) 127)⟩,⟨⟨Z459,Z4160,Z459,Z459⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),Z2061,Z3519⟩,⟨(R u6 Z644 6),Z1500,(R Z2430 u107 107),Z3921⟩,⟨Z856,Z1639,(R Z2801 u114 114),Z3999⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4093,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1097 70),(R u6 Z1912 6),Z3319⟩,⟨(R (R Z525 u91 91) u107 107),Z1379,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3641⟩,⟨(R u7 Z695 7),Z1522,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3942⟩,⟨Z907,(R u50 Z1705 50),Z2836,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4042 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,Z986,Z1763,Z2903⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4118,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1153 71),(R u7 Z1976 7),Z3388⟩,⟨Z574,(R (R Z1424 u91 91) u124 124),(R u110 Z2362 110),Z3825⟩,⟨Z752,(R u127 Z1570 127),Z2742,(R Z3967 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4060 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1028 u5 5),Z1837,(R u61 Z3167 61)⟩,⟨⟨Z428,Z4138,Z428,Z428⟩,Z1198,Z2022,Z3471⟩,⟨Z613,Z1483,Z2384,Z3907⟩,⟨(R u1 Z798 1),Z1620,Z2768,Z3987⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4079,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1063 6),Z1881,(R u127 Z3293 127)⟩,⟨Z472,(R (R Z1319 u89 89) u122 122),(R (R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58) u170 170),Z3546⟩,⟨(R u70 Z667 70),Z1508,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),(R Z3927 u115 115)⟩,⟨Z866,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2806,Z4005⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4098,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1103 70),(R u70 Z1935 70),Z3323⟩,⟨Z532,Z1384,Z2267,Z3649⟩,⟨(R u7 Z706 7),Z1528,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3948⟩,⟨Z916,Z1720,(R u127 Z2847 127),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4046,(R u65 Z33 65),(R u65 Z33 65)⟩,Z994,(R (R Z1796 u107 107) u115 115),Z2908⟩,⟨⟨(R u1 Z370 1),(R Z4123 u107 107),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,(R u71 Z1991 71),Z3415⟩,⟨Z578,(R u61 Z1443 61),(R u110 Z2367 110),Z3867⟩,⟨Z761,Z1587,(R (R Z2751 u113 113) u125 125),Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4065 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1035,Z1842,(R u110 Z3204 110)⟩,⟨⟨Z437,(R Z4144 u124 124),Z437,Z437⟩,Z1207,Z2033,Z3491⟩,⟨Z622,Z1487,Z2393,Z3911⟩,⟨(R u65 Z830 65),Z1627,Z2781,Z3991⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4084 u115 115),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1074 6),Z1889,(R u127 Z3300 127)⟩,⟨Z484,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u110 Z2156 110),Z3602⟩,⟨(R u110 (R u70 Z674 70) 110),Z1512,(R u110 Z2462 110),Z3931⟩,⟨Z882,(R (R Z1687 u105 105) u113 113),Z2812,(R Z4009 u124 124)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4103 u107 107),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1116 7),(R u70 Z1944 70),Z3353⟩,⟨(R (R Z552 u44 44) u140 140),Z1388,Z2276,Z3670⟩,⟨(R u71 Z723 71),Z1534,Z2692,Z3952⟩,⟨(R (R Z949 u91 91) u115 115),(R Z1742 u114 114),Z2863,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4051,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z999,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u65 Z396 65),(R Z4128 u107 107),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1181,(R u71 Z2000 71),Z3425⟩,⟨Z586,Z1468,(R u110 Z2372 110),Z3896⟩,⟨Z777,Z1601,Z2755,Z3975⟩⟩,⟨⟨⟨Z141,(R Z4069 u91 91),Z141,Z141⟩,Z1043,Z1848,(R u127 (R u123 Z3244 123) 127)⟩,⟨⟨Z448,(R (R Z4155 u115 115) u124 124),Z448,Z448⟩,Z1269,Z2045,Z3500⟩,⟨(R Z630 u69 69),Z1494,(R u127 Z2416 127),Z3917⟩,⟨(R u50 Z849 50),Z1635,Z2788,(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4088,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1089 70),(R Z1900 u69 69),Z3310⟩,⟨Z495,Z1375,Z2188,Z3632⟩,⟨Z686,Z1517,Z2486,Z3935⟩,⟨Z900,Z1698,(R Z2830 u63 63),Z4015⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4108,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1129 7),(R u70 Z1950 70),Z3375⟩,⟨Z561,Z1393,(R u110 Z2311 110),Z3696⟩,⟨(R u71 Z730 71),Z1539,Z2700,Z3957⟩,⟨Z954,Z1746,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4033 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
