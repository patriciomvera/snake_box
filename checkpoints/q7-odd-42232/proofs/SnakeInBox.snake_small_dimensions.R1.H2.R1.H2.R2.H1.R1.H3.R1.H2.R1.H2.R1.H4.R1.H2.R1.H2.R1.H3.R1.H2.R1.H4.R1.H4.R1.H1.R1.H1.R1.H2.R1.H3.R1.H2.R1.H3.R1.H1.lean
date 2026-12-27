import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 136351925076026) (lf 548883) (lf 548883)) (lf 15906349229) (lf 14832738507) (lf 2007219)) (node (node (lf 1204243) (lf 139654620758136) (lf 1204243) (lf 1204243)) (lf 35737953558581) (lf 9003002018649834406036) (lf 3260685)) (node (lf 120409073868947) (lf 864795044384964764) (lf 53332555767885) (lf 3375485)) (node (lf 774711505958748292) (lf 5704884293) (lf 15504007331) (lf 14228267092))) (node (node (node (lf 565253) (lf 128656283091016) (lf 565253) (lf 565253)) (lf 106114751783085) (lf 13893198023) (lf 140754200461496)) (node (lf 12147925139) (lf 12416639145) (lf 999917878962077846) (lf 3391797)) (node (lf 14832378013) (lf 140200686117039) (lf 53332690034775) (lf 12482723845)) (node (lf 100617059360931) (lf 118210990497987) (lf 7584145481) (lf 100066832859176))) (node (node (node (lf 7379454313395251101828) (lf 126458199326806) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12282388643) (lf 123709085556937) (lf 141304358756543)) (node (lf 12282224791) (lf 105016045559963) (lf 14564384981) (lf 3457353)) (node (lf 12819095703) (lf 11806208975238511067168) (lf 140202699612367) (lf 17046741118)) (node (lf 97318121808009) (lf 114912455614661) (lf 129758144512202) (lf 105565196386356))) (node (node (node (lf 1302663) (lf 136354475212896) (lf 1302663) (lf 1302663)) (lf 9002857885867424645268) (lf 14698569875) (lf 1157564758855909600)) (node (lf 14564139157) (lf 35738221977629) (lf 1794139) (lf 3440993)) (node (lf 11476967587) (lf 9445602264933595480224) (lf 123710025179345) (lf 15436144742)) (node (lf 129205167022243) (lf 120410282221763) (lf 131957301805228) (lf 123157516910646)))) (node (node (node (node (lf 1597573) (lf 119859653066816) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 15906513101) (lf 134155586912434)) (node (lf 12013707411) (lf 66524279136297) (lf 1761367) (lf 3211535)) (node (lf 1286173) (lf 35738356211759) (lf 68725987057693) (lf 3539325)) (node (lf 30239321546787) (lf 918844288368394372) (lf 892965) (lf 15033573472))) (node (node (node (lf 1613957) (lf 139651399532616) (lf 1613957) (lf 1613957)) (lf 132504104607919) (lf 1712209) (lf 1040509)) (node (lf 12147990677) (lf 136902151184565) (lf 48934106603593) (lf 3359031)) (node (lf 8117414157133615939732) (lf 140200551866551) (lf 123710025195735) (lf 14228168788)) (node (lf 6715398561535624495238) (lf 127008023060679) (lf 991345) (lf 116559507521576))) (node (node (node (lf 1679505) (lf 14362312790) (lf 1679505) (lf 1679505)) (lf 6863008549520194945170) (lf 8265082710607389065360) (lf 140754602934462)) (node (lf 118208171532435) (lf 102816351084699) (lf 14564384969) (lf 3375445)) (node (lf 53330676293663) (lf 141300197744829) (lf 9371954918371161194702) (lf 12080701492)) (node (lf 828755251310133384) (lf 114912455614601) (lf 129207784521898) (lf 119858847760436))) (node (node (node (lf 1695903) (lf 131956831289446) (lf 1695903) (lf 1695903)) (lf 1396146674501730326) (lf 1531272257522401300) (lf 3162371)) (node (lf 972878685320429716) (lf 68723570810925) (lf 122610245066955) (lf 3309935)) (node (lf 12013854883) (lf 13624713411) (lf 123709890961617) (lf 16644104312)) (node (lf 3288703013) (lf 129206509461699) (lf 1974385) (lf 136351656640566)))) (node (node (node (node (lf 1335443) (lf 136352327729216) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 8707854109071898132676) (lf 136355885252788)) (node (lf 14161207443) (lf 66524816023593) (lf 12617996333166656798742) (lf 3227925)) (node (lf 6241361941) (lf 69823216705591) (lf 121510733455565) (lf 1089543)) (node (lf 56628540203047) (lf 1630279) (lf 127008761233574) (lf 16107044881))) (node (node (node (lf 319495) (lf 126458065109076) (lf 319495) (lf 319495)) (lf 132504104607913) (lf 62128917192781) (lf 1040491)) (node (lf 7822230220957683957892) (lf 12953526441) (lf 66526426882121) (lf 3522871)) (node (lf 4228112407) (lf 140200551833759) (lf 123710025162959) (lf 15033475168)) (node (lf 3288670247) (lf 127008023109831) (lf 991273) (lf 126455112319016))) (node (node (node (lf 1417373) (lf 128657491050586) (lf 1417373) (lf 1417373)) (lf 99517816152213) (lf 14430150867) (lf 141304358969537)) (node (lf 14563860629) (lf 855787295844155546) (lf 136903762026697) (lf 3359063)) (node (lf 12953329823) (lf 141300197744801) (lf 1843297) (lf 12886007872)) (node (lf 102816082665643) (lf 7969930299079227113608) (lf 68727060930605) (lf 131953475846196))) (node (node (node (lf 139273) (lf 131957099724906) (lf 139273) (lf 139273)) (lf 105015642841239) (lf 134704738771141) (lf 3416479)) (node (lf 102815008792731) (lf 103916399665325) (lf 999920078253867162) (lf 3408249)) (node (lf 1351717) (lf 15235342531) (lf 141302345441441) (lf 17046757502)) (node (lf 11611234469) (lf 1053955576194228418) (lf 140753663525072) (lf 109963645616186)))) (node (node (node (node (lf 1089541) (lf 117661166649416) (lf 1089541) (lf 1089541)) (lf 855780697969082534) (lf 100949364644900102929465414) (lf 141303956283577)) (node (lf 46732801122323) (lf 136901614297269) (lf 122609976533143) (lf 3277089)) (node (lf 12684861595) (lf 140200686117051) (lf 1008927827197264028) (lf 1187973)) (node (lf 127004935774371) (lf 56630687883331) (lf 991335) (lf 1187964))) (node (node (node (lf 1368199) (lf 14228095060) (lf 1368199) (lf 1368199)) (lf 12550840499) (lf 132505178595533) (lf 876603)) (node (lf 10256777031044682629126) (lf 9150449853405433594024) (lf 66526963769417) (lf 3440961)) (node (lf 14966595743) (lf 1581121) (lf 140202833862815) (lf 16644087928)) (node (lf 92919941079177) (lf 1646665) (lf 130307900334283) (lf 11275305000))) (node (node (node (lf 9961593105864873607174) (lf 139652607492186) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 9002857885867424759972) (lf 14698602707) (lf 141303956250849)) (node (lf 12416376969) (lf 35738222026805) (lf 15101272265) (lf 3539287)) (node (lf 8265006124671624773776) (lf 141300197728417) (lf 12986944728738600517664) (lf 14630469639)) (node (lf 129205167038635) (lf 972891882211803272) (lf 132507057873069) (lf 102266795671606))) (node (node (node (lf 1187977) (lf 136355548954736) (lf 1187977) (lf 1187977)) (lf 828762948696850582) (lf 134705007206549) (lf 3260681)) (node (lf 120409073885339) (lf 864795044787683500) (lf 1810525) (lf 3506553)) (node (lf 3557138469) (lf 46734412128323) (lf 9445746397715736690848) (lf 12482723857)) (node (lf 12685025453) (lf 7315529805) (lf 140753663295664) (lf 123157785346106))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12483264570) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488486564) (lf 15906480331) (lf 1859795)) (node (node (lf 1543675923) (lf 17046683772) (lf 1543675923) (lf 1543675923)) (lf 66524279136309) (lf 9002984002601856041108) (lf 3293453)) (node (lf 837756402579759250) (lf 1564735) (lf 68725987057749) (lf 3391869)) (node (lf 810742502000967812) (lf 112713432342723) (lf 15772442819) (lf 14362484822))) (node (node (node (lf 1122437) (lf 131954818023496) (lf 1122437) (lf 1122437)) (lf 132503030849709) (lf 14966972619) (lf 1153058410180837560)) (node (lf 14295408787) (lf 136901614297257) (lf 999917328870719638) (lf 3424565)) (node (lf 12684861589) (lf 140200686117023) (lf 53332690001999) (lf 12483338298)) (node (lf 127005338427555) (lf 127007083520195) (lf 8121016393) (lf 102265856147496))) (node (node (node (lf 9887797121271134814212) (lf 128657222615126) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12282388627) (lf 132505178579145) (lf 17181958366)) (node (lf 14429708439) (lf 103916399648923) (lf 136904298930391) (lf 3440975)) (node (lf 14966579351) (lf 11806208974138999439392) (lf 140202699612319) (lf 1105937)) (node (lf 6789194545579406164104) (lf 119310502125765) (lf 129758144512170) (lf 109963242962996))) (node (node (node (lf 1433735) (lf 15033401440) (lf 1433735) (lf 1433735)) (lf 1499191) (lf 1744981) (lf 1157564758855778496)) (node (lf 12416458889) (lf 68723839311925) (lf 122610379350219) (lf 3490145)) (node (lf 12013838499) (lf 9445602264933327044768) (lf 123710025179297) (lf 15704580202)) (node (lf 837765199746654370) (lf 129206375243971) (lf 69826438291535) (lf 126456051843126)))) (node (node (node (node (lf 1204359) (lf 126456722931776) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 14832738501) (lf 16712114389)) (node (lf 14161191059) (lf 35737953542185) (lf 1540282755513507910) (lf 3244303)) (node (lf 2214830101) (lf 35738356211743) (lf 123709890978005) (lf 3383707)) (node (lf 30239724216359) (lf 954873085387358340) (lf 127008828350631) (lf 15435874321))) (node (node (node (lf 1105927) (lf 117661971955796) (lf 1105927) (lf 1105927)) (lf 106114751766697) (lf 53331750412361) (lf 1024107)) (node (lf 14295474325) (lf 12416622761) (lf 66526426882133) (lf 3408183)) (node (lf 1302559) (lf 140200551866543) (lf 123710025195727) (lf 14362386518)) (node (lf 8486285992611741450374) (lf 118211393151171) (lf 925769) (lf 117659019165736))) (node (node (node (lf 1286277) (lf 139652339056726) (lf 1286277) (lf 1286277)) (lf 1482805) (lf 8855378520966094717072) (lf 17114579134)) (node (lf 118209782145171) (lf 7010609527555859234970) (lf 16711885015) (lf 3391829)) (node (lf 53330676293661) (lf 106115691389105) (lf 8265145767599913156766) (lf 12214919222)) (node (lf 828759099802173576) (lf 119311039013061) (lf 1941613) (lf 123157382692916))) (node (node (node (lf 1695919) (lf 136354877866086) (lf 1695919) (lf 1695919)) (lf 1396149973036613654) (lf 121510599237829) (lf 3195139)) (node (lf 972878684649324680) (lf 106115557187765) (lf 122610245066907) (lf 3482023)) (node (lf 12013887651) (lf 15235326147) (lf 141302345474257) (lf 1015815)) (node (lf 4094009381) (lf 129207314800843) (lf 141303419347121) (lf 12214829110)))) (node (node (node (node (lf 1597587) (lf 12885917760) (lf 1597587) (lf 1597587)) (lf 11745452199) (lf 1695823) (lf 2039929)) (node (lf 12013756563) (lf 106115288719541) (lf 122610110881991) (lf 3277077)) (node (lf 6241624093) (lf 106115691405495) (lf 121510733455517) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 47834058006599) (lf 15503769766) (lf 16107315312))) (node (node (node (lf 581639) (lf 128657088397396) (lf 581639) (lf 581639)) (lf 7084346957107568115856) (lf 62128917192777) (lf 1040475)) (node (lf 1237015) (lf 136902151184553) (lf 53332287332425) (lf 3350935)) (node (lf 10805829787) (lf 7084410014100092207262) (lf 140202833862871) (lf 15436128358)) (node (lf 3288670245) (lf 7896134315035445444742) (lf 598057) (lf 128654135607336))) (node (node (node (lf 1679517) (lf 131956025983066) (lf 1679517) (lf 1679517)) (lf 103916265447573) (lf 14698586323) (lf 141304358904033)) (node (lf 10805764233) (lf 846779546229620890) (lf 14564368585) (lf 3408215)) (node (lf 12953329821) (lf 106115557171377) (lf 53332690051105) (lf 13422878792)) (node (lf 129204361732267) (lf 936859236700815496) (lf 8389501005) (lf 136351522422836))) (node (node (node (lf 270353) (lf 136355146301546) (lf 270353) (lf 270353)) (lf 105015642742935) (lf 134704738771093) (lf 3449251)) (node (lf 120407194837147) (lf 103916399665309) (lf 999920078253801626) (lf 3424633)) (node (lf 3557072931) (lf 15235375299) (lf 9445746397716005191888) (lf 11275477032)) (node (lf 12684992683) (lf 1053962173398212802) (lf 140753663525040) (lf 116560715481146)))) (node (node (node (node (lf 73733) (lf 119860189937736) (lf 73733) (lf 73733)) (lf 1450033) (lf 14027448523) (lf 136905641107641)) (node (lf 46732801187861) (lf 106115288719529) (lf 999917878962176198) (lf 3211559)) (node (lf 14832345243) (lf 106115691372719) (lf 995415378645057692) (lf 11275378728)) (node (lf 100617059377319) (lf 56630687948871) (lf 843849) (lf 17046683665))) (node (node (node (lf 1630343) (lf 139652204838996) (lf 1630343) (lf 1630343)) (lf 12148170915) (lf 123709085573321) (lf 745531)) (node (lf 10671546515) (lf 1531963) (lf 123709622509781) (lf 3522881)) (node (lf 10671579287) (lf 35738356260897) (lf 122610245099727) (lf 1015813)) (node (lf 101716705222823) (lf 44535120453701) (lf 130307900334251) (lf 139649252048936))) (node (node (node (lf 1302673) (lf 126458870415456) (lf 1302673) (lf 1302673)) (lf 9002857885867424759956) (lf 14430134467) (lf 141303956250817)) (node (lf 14563860617) (lf 68723839311931) (lf 16711950553) (lf 3318163)) (node (lf 1335331) (lf 141300197630113) (lf 12986944728738332016672) (lf 14630838362)) (node (lf 102816082649251) (lf 1663051) (lf 131957302051020) (lf 105565330604086))) (node (node (node (lf 1319057) (lf 16107143280) (lf 1319057) (lf 1319057)) (lf 855785096552431766) (lf 134704470204565) (lf 3178765)) (node (lf 102815008776339) (lf 864795044787683484) (lf 53332555817045) (lf 3539321)) (node (lf 99517145063587) (lf 5704818755) (lf 9445746396616225063072) (lf 12483436602)) (node (lf 15906250925) (lf 6241755205) (lf 1153054011597390000) (lf 126456320278586))))) (node (node (node (node (node (lf 1204357) (lf 139650460008506) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 14027432133) (lf 1859763)) (node (lf 10134659219) (lf 35737953558569) (lf 9003002017000365523092) (lf 3326221)) (node (lf 981871590655615122) (lf 35738356244535) (lf 53332555767837) (lf 3416479)) (node (lf 810742502202318980) (lf 117111478853827) (lf 15772442787) (lf 14630469649))) (node (node (node (lf 1220741) (lf 136352864600136) (lf 1220741) (lf 1220741)) (lf 106114751783081) (lf 14966972615) (lf 136905573990584)) (node (lf 117108525670547) (lf 16711622839) (lf 1777753) (lf 3506485)) (node (lf 14832345237) (lf 105015911309487) (lf 69825498701911) (lf 12885991488)) (node (lf 127005875298467) (lf 118211393167559) (lf 8121016361) (lf 105564391079976))) (node (node (node (lf 1286289) (lf 131955757547606) (lf 1286289) (lf 1286289)) (lf 12550824099) (lf 132506252353741) (lf 17181958334)) (node (lf 14429905047) (lf 105015911276699) (lf 15101272279) (lf 3178833)) (node (lf 14966841503) (lf 106115691421881) (lf 140202699579599) (lf 1187975)) (node (lf 828759099802173604) (lf 110514274869385) (lf 129758144315562) (lf 116560312827956))) (node (node (node (lf 1695879) (lf 139653010145376) (lf 1695879) (lf 1695879)) (lf 1396149973103861798) (lf 1531274456747122756) (lf 1157564758318907584)) (node (lf 828750302433935496) (lf 68723839311917) (lf 122610379350171) (lf 3514795)) (node (lf 15235063971) (lf 9445602263833815416992) (lf 141302345490641) (lf 16107044871)) (node (lf 1053937981860438178) (lf 129207314784459) (lf 69826438291503) (lf 128655075131446)))) (node (node (node (node (lf 1335431) (lf 128655746220096) (lf 1335431) (lf 1335431)) (lf 11879702699) (lf 15906480325) (lf 16712114357)) (node (lf 10403111059) (lf 66524816023605) (lf 1540282755513507862) (lf 3260687)) (node (lf 6241394717) (lf 69823350956087) (lf 123709890977997) (lf 3441023)) (node (lf 56628540153895) (lf 954875284410613892) (lf 15503999174) (lf 15436226662))) (node (node (node (lf 73735) (lf 119860995244116) (lf 73735) (lf 73735)) (lf 132503030833321) (lf 62128917192783) (lf 1024091)) (node (lf 14295670933) (lf 136901614280873) (lf 53332287348809) (lf 3424567)) (node (lf 2214846487) (lf 140200551866527) (lf 140202833862875) (lf 14630469637)) (node (lf 8486322024707295297670) (lf 127007486173379) (lf 925737) (lf 119858042454056))) (node (node (node (lf 1417349) (lf 123159932829786) (lf 1417349) (lf 1417349)) (lf 1387141674337476644) (lf 8855446076609906966672) (lf 141304358969585)) (node (lf 7896026205551422750854) (lf 855787295844221098) (lf 123709622493385) (lf 3424597)) (node (lf 10625612834976808796176) (lf 141300197744825) (lf 9371954918371161194654) (lf 12482723847)) (node (lf 828759099802157192) (lf 114912455598217) (lf 8389501035) (lf 126455917625396))) (node (node (node (lf 927837191354318982) (lf 15436054630) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015777091763) (lf 134705007239381) (lf 3219847)) (node (lf 972878685320429704) (lf 106115557187757) (lf 122610245001371) (lf 3252619)) (node (lf 15235113123) (lf 13624729795) (lf 141302345474209) (lf 1106044)) (node (lf 7315234853) (lf 129207314768067) (lf 132507057660081) (lf 139650191573046)))) (node (node (node (node (lf 1597603) (lf 139650862661696) (lf 1597603) (lf 1597603)) (lf 12819226795) (lf 5436465223) (lf 206716306915384)) (node (lf 7748434236364146507923) (lf 101717107974313) (lf 122610110881943) (lf 3211543)) (node (lf 10805813403) (lf 106115691405487) (lf 1008927827197329612) (lf 1187845)) (node (lf 96218610196643) (lf 56630687899719) (lf 127008761233574) (lf 16644186232))) (node (node (node (lf 1122439) (lf 131955623329876) (lf 1122439) (lf 1122439)) (lf 8855301943827497320592) (lf 101553901283135817486237712) (lf 1040443)) (node (lf 47832446984211) (lf 16711688377) (lf 66526963769429) (lf 3375425)) (node (lf 10805829783) (lf 9371810785588483047582) (lf 123710025162911) (lf 15704563818)) (node (lf 97318121824421) (lf 8486430125394151096454) (lf 8121098313) (lf 131952670539816))) (node (node (node (lf 1679533) (lf 136354072559706) (lf 1679533) (lf 1679533)) (lf 103915996881045) (lf 14295916739) (lf 141304358904001)) (node (lf 12416458903) (lf 855786745484361882) (lf 16711885013) (lf 3424599)) (node (lf 15100813469) (lf 141300197728441) (lf 53332555800609) (lf 14228185172)) (node (lf 102815948431523) (lf 972888033719779464) (lf 8389500973) (lf 12080611380))) (node (node (node (lf 401425) (lf 15704490090) (lf 401425) (lf 401425)) (lf 855785096552530086) (lf 134705007206597) (lf 3547567)) (node (lf 102814874558611) (lf 106115557138605) (lf 990912328639266970) (lf 3449251)) (node (lf 29140078370853) (lf 8338874188302428700867) (lf 8302034753247350751392) (lf 12080783412)) (node (lf 15906218155) (lf 5436448837) (lf 132506990543024) (lf 117660227125306)))) (node (node (node (node (lf 172037) (lf 123158724870216) (lf 172037) (lf 172037)) (lf 62126769446953) (lf 14027448519) (lf 141303956054201)) (node (lf 10182836931262867980292) (lf 12953526455) (lf 999917878962176150) (lf 3211569)) (node (lf 10805813397) (lf 106115691372703) (lf 1008927826794610844) (lf 12080685108)) (node (lf 127005338443943) (lf 98531217821735768159698950) (lf 843817) (lf 17046839422))) (node (node (node (lf 9740061023700435124228) (lf 119861129461846) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12148170899) (lf 132505178595529) (lf 1711436585126035516)) (node (lf 12282159251) (lf 105016045559987) (lf 119311441764553) (lf 3547567)) (node (lf 12819095707) (lf 11806208975238779568176) (lf 140202699612375) (lf 1089660)) (node (lf 97318121824393) (lf 48933703852103) (lf 130307900137643) (lf 100067638165556))) (node (node (node (lf 1433745) (lf 128657893703776) (lf 1433745) (lf 1433745)) (lf 9002839869819446395028) (lf 14430134419) (lf 141303956119745)) (node (lf 10805747849) (lf 68723570860085) (lf 16711885001) (lf 3375457)) (node (lf 2617548835) (lf 7121298999747529801888) (lf 123710025212121) (lf 15033491552)) (node (lf 129204361715875) (lf 120410416455883) (lf 131957302050988) (lf 117659958689846))) (node (node (node (lf 1450129) (lf 139654083887216) (lf 1450129) (lf 1450129)) (lf 855784546461073558) (lf 9003002018649834406084) (lf 3195149)) (node (lf 120407194820755) (lf 864795044787617948) (lf 68725987057755) (lf 3187075)) (node (lf 99517413499043) (lf 46734412161093) (lf 15772475619) (lf 12886089792)) (node (lf 12684992677) (lf 14027432139) (lf 2007267) (lf 128655343566906))))) (node (node (node (node (node (lf 1335429) (lf 109964048269376) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 14832771277) (lf 1728691)) (node (lf 10403094675) (lf 66524816023607) (lf 9003002018649834291348) (lf 3162383)) (node (lf 981886983952629915) (lf 69823350956091) (lf 68725987057741) (lf 3441021)) (node (lf 1368103) (lf 117111747322053) (lf 1053968771877191842) (lf 14630920282))) (node (node (node (lf 1351813) (lf 13422788680) (lf 1351813) (lf 1351813)) (lf 132503030849705) (lf 999913480378728646) (lf 140754200232120)) (node (lf 117110136283283) (lf 106115288703145) (lf 53332287348821) (lf 3522869)) (node (lf 14832607389) (lf 105015911309471) (lf 53332690001951) (lf 13422862408)) (node (lf 127005875364007) (lf 127007486189767) (lf 6912811049) (lf 109962437656616))) (node (node (node (lf 1417361) (lf 136353804124246) (lf 1417361) (lf 1417361)) (lf 12550824083) (lf 132506252353737) (lf 140754602934462)) (node (lf 100615985488019) (lf 105015911211163) (lf 136903762043081) (lf 3342673)) (node (lf 1318945) (lf 106115691421857) (lf 140202699579551) (lf 11275395112)) (node (lf 792726454291169416) (lf 119311039013063) (lf 1062978719843958954) (lf 117659824472116))) (node (node (node (lf 1433759) (lf 128658296356966) (lf 1433759) (lf 1433759)) (lf 1396149973103861782) (lf 1531274456747122708) (lf 1157561459784024256)) (node (lf 972865490509791368) (lf 68723839311901) (lf 121510733373595) (lf 3285391)) (node (lf 11476983971) (lf 13356277955) (lf 141302345490593) (lf 16107233392)) (node (lf 1053944579064422562) (lf 120410416439491) (lf 110621361578709332567834670) (lf 131953610063926)))) (node (node (node (node (lf 1597575) (lf 131954281152576) (lf 1597575) (lf 1597575)) (lf 11879702695) (lf 15906611405) (lf 16443416757)) (node (lf 12013723795) (lf 66524279119913) (lf 1540279456911376406) (lf 3178773)) (node (lf 4093878293) (lf 69823350956079) (lf 123709890977949) (lf 1105925)) (node (lf 56628540137507) (lf 954875284611965060) (lf 15503999142) (lf 15704662122))) (node (node (node (lf 188423) (lf 123159530176596) (lf 188423) (lf 188423)) (lf 132504104607917) (lf 53331750395977) (lf 1024059)) (node (lf 117110136348821) (lf 16711622837) (lf 66526963769431) (lf 3506487)) (node (lf 4228128799) (lf 140200551833775) (lf 123710025195679) (lf 14630821978)) (node (lf 1384489) (lf 127008023044291) (lf 991305) (lf 123156577386536))) (node (node (node (lf 1679493) (lf 126458467762266) (lf 1679493) (lf 1679493)) (lf 1387141674337476628) (lf 8855446076609906933904) (lf 141304358969569)) (node (lf 10805764245) (lf 855787295844221082) (lf 15101272277) (lf 3490133)) (node (lf 123705863954589) (lf 141300197744817) (lf 9371954918370892693662) (lf 12483354682)) (node (lf 96218878664867) (lf 972891882211819716) (lf 8389533805) (lf 128654940913716))) (node (node (node (lf 1187857) (lf 139653412798566) (lf 1187857) (lf 1187857)) (lf 105015777091735) (lf 121510599237781) (lf 3227907)) (node (lf 972878685320413320) (lf 106115557187741) (lf 999920078253867210) (lf 3375481)) (node (lf 8338730055520019054755) (lf 14161600707) (lf 123709622460577) (lf 17046683655)) (node (lf 11879686315) (lf 981897982156300482) (lf 141303419117745) (lf 105565599039546)))) (node (node (node (node (lf 873787397950718084) (lf 116561655005256) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226791) (lf 6375989319) (lf 141303956283609)) (node (lf 1220629) (lf 12416639157) (lf 118211661586583) (lf 3277079)) (node (lf 10537361557) (lf 106115691405471) (lf 1008927827197329564) (lf 1089553)) (node (lf 100616656707747) (lf 47834057990211) (lf 925799) (lf 1015825))) (node (node (node (lf 1237127) (lf 136353669906516) (lf 1237127) (lf 1237127)) (lf 12282405043) (lf 114912858317001) (lf 876635)) (node (lf 47832447049751) (lf 16711622825) (lf 66526426865737) (lf 3408193)) (node (lf 12819112095) (lf 9371806279240076607646) (lf 140202833862863) (lf 16107217008)) (node (lf 101716168335525) (lf 8486466157489704943750) (lf 8121098281) (lf 136350717116456))) (node (node (node (lf 918828892453732484) (lf 14630748250) (lf 918828892453732484) (lf 918828892453732484)) (lf 6936804533563976614036) (lf 14295916691) (lf 141304358772929)) (node (lf 14563942551) (lf 1548349) (lf 136904298930377) (lf 3490135)) (node (lf 15101075617) (lf 106115557105825) (lf 12986944728738600517712) (lf 14362402902)) (node (lf 129204227498147) (lf 972891882211819656) (lf 132507057873101) (lf 139650057355316))) (node (node (node (lf 663569) (lf 139653681234026) (lf 663569) (lf 663569)) (lf 855785096552530070) (lf 121510330671253) (lf 3383707)) (node (lf 120407060603027) (lf 106115557138589) (lf 999919527894007962) (lf 3473785)) (node (lf 3557105701) (lf 1613893) (lf 9445746397716005126304) (lf 12215001142)) (node (lf 11879686309) (lf 6241787981) (lf 1153054011597390000) (lf 119859250413626)))) (node (node (node (node (lf 303109) (lf 126457259802696) (lf 303109) (lf 303109)) (lf 91882494582086001678942224) (lf 14966989007) (lf 140754200461528)) (node (lf 10182981046450943836164) (lf 136902151184567) (lf 972895731106496662) (lf 3375413)) (node (lf 12684894365) (lf 140200686117047) (lf 1826911) (lf 12214902838)) (node (lf 127005875314855) (lf 113812943986883) (lf 8121098343) (lf 98967321215016))) (node (node (node (lf 13490266249) (lf 123159664394326) (lf 13490266249) (lf 13490266249)) (lf 12550856883) (lf 132506252353743) (lf 1720444884026638398)) (node (lf 14429642899) (lf 105016045559979) (lf 136903762043093) (lf 3260743)) (node (lf 14966579355) (lf 11806208975238779568160) (lf 122610245099679) (lf 17046683653)) (node (lf 101716168335497) (lf 99135164195684672269221896) (lf 129207851638955) (lf 102266661453876))) (node (node (node (lf 1695889) (lf 131956428636256) (lf 1695889) (lf 1695889)) (lf 9002857884217955877012) (lf 14698569923) (lf 141303419248833)) (node (lf 14563942549) (lf 35738221977645) (lf 9150593986187843240136) (lf 3408225)) (node (lf 11208532131) (lf 9445602264933595545776) (lf 141302345490653) (lf 15435874311)) (node (lf 129205167055019) (lf 129206509478091) (lf 130307833036972) (lf 119858981978166))) (node (node (node (lf 1712273) (lf 16644014200) (lf 1712273) (lf 1712273)) (lf 1515577) (lf 8117540287063797563540) (lf 3244301)) (node (lf 120409073901723) (lf 851282596235411612) (lf 68725718605909) (lf 3219847)) (node (lf 99517413531813) (lf 5704851525) (lf 15504007363) (lf 13422960712)) (node (lf 15906218149) (lf 13758980293) (lf 2007251) (lf 131953878499386))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20dc42384a710c1 0x12d4255883e910b 0x20ac257882e910f 0x21a2442c885110e) (w 0x21e2443c5990b52 0x2226443886b0b2e 0x222e14182870f81 0x222c3ed828d0f79)) (q (w 0x223e14887a0911b 0xa343ed48918fb6 0x225605684829127 0x164244bc19f0b21) (w 0x19cc38348998332 0x227634480589137 0x16433586ff0d11 0x63c0c8889f8006))) (q (q (w 0x228e1f383749143 0x22962ff85fd073e 0x126a453c37f1039 0x181444b48a98752) (w 0x8e417582ce912f 0xfac2a084ee9157 0x22be38586a8915b 0x10c33486fd0cf5)) (q (w 0x5a458c0030cd3 0x171a459c5830b0a 0x19f245ac58307da 0x19f6021866d8cda) (w 0x5c40b746898d12 0x18b443148b7830e 0xcac43248b9909a 0xfa4426806d0c66)))) (q (q (q (w 0xfa63c4875d07da 0x7fc45dc21702dd 0x3e41f5805700da 0x100c1f480171172) (w 0xb3409e85c30b92 0x1cc43ae88b30f12 0x22f61f685c887d3 0xfa412280171172)) (q (w 0xfa6398875d1166 0xfa61f481011171 0x1724100840300ad 0x40445988bf8b86) (w 0x1cc41f481191172 0x218a1f4c7890eba 0x91c00b48c18c52 0xfb445c48c3848a))) (q (q (w 0x21342a184f6918b 0x5c46288630c5a 0xb543038245048e 0xfa43ae8731065a) (w 0xb52463c8c110ca 0xfac036832b1186 0x2314431862d109a 0x231c2e483e90e62)) (q (w 0x1d743c488c110ca 0x1b41f588b8918b 0x2304432832d0656 0x181416a87890eba) (w 0x13da463c3e9118a 0x218c316884d0a82 0x1d74196832b00da 0x181416a86030f12))))) (q (q (q (q (w 0xfa646383e9118a 0xfa4460c8c110c9 0x118422f801687d3 0xc0bc8668918b) (w 0x231e33b86c88cd3 0x93a464c57d0c11 0x1b2465c6710d42 0x2304466c5430a82)) (q (w 0x77c45c87890eba 0x13dc45c48cf87d2 0x229c41748cf919e 0x234620785c0914f) (w 0x2334459805709de 0x18b4426810101f2 0x1e243ae873110c6 0x233c1f481df03b2))) (q (q (w 0x231c36848c19182 0x230446288b8918f 0xfa40f0875d0e62 0x230608084f09173) (w 0x21341f688cd002e 0x1cc4314862d10ca 0x77c0f087890eba 0x13c2466c8b907d2)) (q (w 0xb3a467c2cf028a 0x404123832d024e 0x5c0368057119a 0xfb41f583e5118a) (w 0x18a43168865109a 0x7643c4875d0e62 0x22e41f481df03c2 0x115c30443e990c6)))) (q (q (q (w 0x23162a3864a9173 0x100c27a48cd865a 0x2174315886291a7 0x160400b43e987d2) (w 0x235e326864291ab 0x172246cc60d0c11 0xbd402b48db83c2 0xb7616e824c91bb)) (q (w 0x9e246fc6590c3d 0x1882470c2370532 0x14f425148e3853e 0x239e207851891cb) (w 0x23a630682ad0c49 0x1a92475c7050d95 0x23b636786a58dca 0x23be11b829504f1))) (q (q (w 0x23c633886f10c29 0x8c40e548f38d96 0x1a9e33a86a691eb 0x13da47bc50b09e1) (w 0x23c435048f987da 0x23da47dc24d11e3 0x1bbc30a48f788a6 0xa4c13b48fd8cee)) (q (w 0xaa431048ff846e 0x8400e84689203 0x11a6305861e8043 0x1882481c7050e05) (w 0xfac27b49058566 0xa6413b49078a76 0x8fc13b4909846e 0x243626886249217)))))) (q (q (q (q (q (w 0xcd2487c239059d 0x19cc3794911828a 0x1aa438586b48de7 0x244e294849c8d6b) (w 0x1adc350c7050d41 0x245610b806c8d6f 0x1632477c19f11dd 0x151432149178752)) (q (w 0x8fc19482ce9233 0x24760cf858e9237 0x2432485c3131215 0x226c351490d8c16) (w 0x247e18f88fe9137 0x1892490c60d0c49 0x40416a49238546 0x249e1b383b4924b))) (q (q (w 0x1b2e36587050dbd 0x170a382c4591225 0x8c41ae49138c0a 0xabc4904929854e) (w 0x1c2e38586d09243 0x1b52495c8c70915 0x1b4424546d58dea 0x15f42c6492d8cee)) (q (w 0x18341578620925f 0x24ce0c3858e9263 0x232249ac8eb0de1 0xe9425049378472) (w 0x1b0637586c09273 0x5ec375c1950391 0x24f614386149277 0x163249fc28d0c29)))) (q (q (q (w 0x13642bc4941874e 0xac40ab80ec9287 0x251e21e85f8928b 0x1e9a4a4c41b0bf1) (w 0x1ec24a5c59b0b3a 0x25364a5881f0b66 0x253e41185b30f69 0x21024a8c5b30e4d)) (q (w 0x16b43d349538b2e 0xe324a7c94f0b56 0xa6c13a49558816 0x25660d1858e92af) (w 0x256e14d819f0395 0xbe24aec45309e1 0xe3217cc2fb00a2 0x241a17dc36907fe))) (q (q (w 0x16ac3bf490788b2 0x25862d4879292bf 0x1dfa4b1c3950915 0x18ac3c749658b5e) (w 0x25a626e895e92cf 0x10a4b5c5f50f25 0x16643c6467b8cf6 0x25be16c833e92db)) (q (w 0xd0a4b8c5970f25 0x17d20f5c1eb03d2 0x12402389738bbe 0x1624bac07f00fa) (w 0x1bfc33546898d12 0x1a6e001869b0cd7 0xd9237fc62b0f31 0xadc3b949778526))))) (q (q (q (q (w 0x19d435d497982ee 0x1aee1f884f68ceb 0x16424bdc9610f29 0xab4310497d834a) (w 0x2606151827892ff 0x155a4c1c4610205 0xdfc23249858a42 0xdce1b983ee930f)) (q (w 0x19dc05986d10919 0x23ce47984669313 0xf624c5c70b0ddd 0x119a4c6c07f00f2) (w 0x15fc46a492b9256 0xf4a46ac7450e32 0x12438c83b7071a 0x1fc03c805f0e8a))) (q (q (w 0x122c4638464931f 0xe561ca837f118f 0x161a4c8c2b50c41 0x1aba4c9c0110026) (w 0x146a357c6d70dca 0x124022851d0a5a 0x265631487988a37 0x146e28d89978f3a)) (q (w 0x1ab24ccc57d0b81 0x10cc2ab46ad8dea 0x267626386249337 0x14624cfc5970f19) (w 0x11402485330a7a 0x268e053825e9343 0x177a4d2c1770499 0x26844cb49a79166)))) (q (q (q (w 0x26a605680ee9343 0x1dca4d5c6290f39 0x1a9c12649ad8b62 0x1b72353c1770e12) (w 0x1f42fc46dd8e16 0x2f44d3470980fe 0x1dd411b82770c12 0x11c38c893f0bea)) (q (w 0x1fc03e87450092 0x12324d3c783095e 0x8dc13b89af8166 0x26ce317877a9363) (w 0x26c44dac3011236 0x269c37786770da2 0x1e0c2578047008a 0x26d24d3c7990efa))) (q (q (w 0x1e640238045052e 0x11b423c80ee9363 0x1ec03c89b1134e 0x139428d84530c82) (w 0x268402d805f0a96 0x1e5432a855f0f12 0x147c4cb87090c9a 0xc0416789b2934f)) (q (w 0x11c02286010c1e 0x181416749b18f32 0x172c3c7877b0b82 0x26d631e862b0c5e) (w 0x1143ba830105c6 0x26de3cc877d008e 0x22cc24680b30129 0xb54304816d03ca))))))) (q (q (q (q (q (q (w 0x2b4317877b0472 0x1b4438189b1136e 0x1bbc37886770ce2 0x269c3bb82870c2a) (w 0x12bc22984e309ca 0x1e242a587950efa 0x157c320864d0caa 0x1d1402387190e12)) (q (w 0x13e402f805d00b6 0x26843c1851b0a3e 0x25840b6c799132e 0x26c62e7863c934f) (w 0x5b43c9879909f2 0x1dd43b986a705ae 0x9fc15482b305ae 0x1f403d836306c2))) (q (q (w 0x265c4d387950ca2 0x1a9c18c89b28d4f 0x187a353c9970f32 0x146c4dbc60b09aa) (w 0x12424dcc9a70f2a 0xf5c07383910166 0x10cc04b877f09a2 0x1b7c3518557049e)) (q (w 0x19dc33886730da2 0x26d438087030e0e 0x1dd418082e30502 0x1ec03c8047008a) (w 0x12463be879900fe 0x1e415784d51351 0x1246248867180f6 0x93c04b897901dd)))) (q (q (q (w 0x1c1c33986a3049a 0xc041718281136a 0x124425286710eea 0x1e242a584e309ca) (w 0x1144dc855f0c82 0x1e402f805b008e 0x1e0c28f84f900f6 0x1e4c3cc89971342)) (q (w 0x146c4d3879502da 0x18920b6c6a70efa 0x157c30f4491854a 0x1b7e31787988ce7) (w 0x139428c855f0c89 0x1b7c3bd891b0652 0x12402380450602 0x5b43bb86a7132e))) (q (q (w 0x146c4d387950ce2 0x25ea28dc64b02db 0x99a2afc64f0ca6 0x23544cf46a78166) (w 0x4c08086ba8dbf 0x17c02486df0e03 0xc0236fc45302da 0x13dc2df82d30ce2)) (q (w 0x199c36f88b30202 0x1d1402387190f26 0x12428e845302da 0x252338c605008a) (w 0xb4c18080a70d4e 0x22cc08084f70b7e 0x1d1402380450e32 0x1aa4302845302da))))) (q (q (q (q (w 0x14744b386ef0cee 0x1df414380450092 0xea44b646778f32 0x12e43c1877f0936) (w 0x19dc30a84a5095e 0x19c446b8795050e 0xc643be830302da 0x1e2428d83290eee)) (q (w 0x114024851d08a6 0x13dc1f689668ce3 0x19c430488c3058a 0x11438c851d08a6) (w 0x146c0b687450092 0x22a2338c55f0f32 0x157c28c467788a2 0x157e02480450ce2))) (q (q (w 0x23f2338c6e50dc5 0x1e4a353c6d1050e 0x1a2c02c46a98b6a 0x1b3c352824e8d17) (w 0x1b3e228849a8d4b 0x1192368c23d0c11 0x18b43cc46e3926a 0x1f42e585f48e07)) (q (w 0x1c0c3c3477b80fe 0x22a6256899a8e07 0xf5c1ec8385076d 0x1fc03c874500be) (w 0x246e158835c91fb 0x114049c0930205 0xea44b2493580b6 0x1e344ba857d0b1a)))) (q (q (q (w 0x25962d487930b32 0x259e009808d0d75 0x1272358c6bd0d61 0x12f433b46bd818a) (w 0x25964b287828cef 0x25b645983710d75 0x15e44bcc64f1355 0x1ec02280490a3a)) (q (w 0x25943ca879900fe 0x16fc27b497b82da 0xcfc35a82668b7f 0x25b64b686089337) (w 0x40c2ef86df12d5 0x2fc304896d1166 0x1c643a2805f0092 0x1f402d8047008a))) (q (q (w 0x25ec305849b00fe 0x5b43c18459093a 0x1b7e38189650f2a 0x13dc162851b1355) (w 0x1c643a288c306da 0x5b43c184590936 0x1e6436f89b30e06 0x12fc261851c8a37)) (q (w 0x1e543c180450092 0x1dfa25fc51b12ca 0x16b43b9451b8b36 0x22ce15b894e8dbf) (w 0x18224b2c60b0a39 0x1bfc3c7496b847e 0x25b632786428dff 0x265a366c6f50d99)))))) (q (q (q (q (q (w 0xcca4bdc16d12da 0x192c2af865104da 0x5b402e805b0c86 0x25ec28e84530c12) (w 0x1bfc2be80450092 0xb242e4426d8e06 0x15f41f684f7126a 0x17c1d9858c8593)) (q (w 0x157e2be84890e8a 0x1344312826d1355 0x114c30482c90abe 0x11402487990a3a) (w 0x15f438184bf02da 0x25ec4b2897b0dfe 0x146a136c0450092 0x25c2164c57909ae))) (q (q (w 0xb24136878d0cb2 0x1ec02280490a3a 0x9b43c6816d00fe 0x166c47e877e8593) (w 0x9b425f84890f1a 0x9b616484d50592 0x199a164c32904f9 0x12fe32586430632)) (q (w 0x146e01280290909 0x1a1a2afc36907e1 0x1da403646878dfa 0x1934265861e8dfb) (w 0x1c0e15b86208dff 0x23f601280290905 0x17e249ac64d0c3d 0xcac3224965844e)))) (q (q (q (w 0x245601c891492e3 0x11224bdc30504c9 0x30413b49a18812 0x129c23249a7863a) (w 0xd541a482749353 0x156c20a848a9357 0x16044be49b38a46 0x26d60cf827492fb)) (q (w 0x176e2ed80550bb9 0xb541668119117d 0x26e62cc88308bbb 0x9324ddc53d0c95) (w 0xfc1ec417182e2 0xfc26e80ec937b 0x27061c8858c937f 0x270e0b481670599))) (q (q (w 0x60a4e2c03f01c9 0x137431349c782c2 0x82410382649393 0x27361d4892e9397) (w 0x1a72489c9130599 0xa336c0430cda 0x132c313466b8cd6 0x273e48186d28d3b)) (q (w 0x27462f984090bf1 0x5a4e9c4fd1059 0x1b6c34149d581f6 0x275416746838086) (w 0x191a36dc06d1186 0x1a1c02c48c38a66 0x175c2ec80568d0f 0x275e09f82ce93ab))))) (q (q (q (q (w 0x19444ecc5a9106d 0x27762d5881693b7 0x27741d383a30db5 0x1ca42c7858d1386) (w 0x72a36dc7550f02 0x18a441c49dd807e 0xac41af49df9076 0x276415989c893c3)) (q (w 0x20d24f1c9d1106a 0x20d24edc65513b6 0x1bd435149e58b52 0x1bd64ed89de8d47) (w 0x276e41a85971061 0x24124f0c6f513c1 0x20d411286db0bfa 0x20d44ed89d90462))) (q (q (w 0x1b6e37a89e10462 0xbbc02b86f513c5 0x1b6c17687810e52 0x20d44e489d893c3) (w 0x1b6c4f0823106a6 0x10744d043538dea 0x17cc2fc83630ade 0x16342d588350462)) (q (w 0xacc48286270bfa 0x20da2b7c8170f02 0x166c418856f0b5e 0xd4e37a8353102e) (w 0x18922b7c03f01dd 0x6e41e946db89ba 0x276601f83d68deb 0xd4e1a9831913bd)))) (q (q (q (w 0x26624f0c57d0b29 0x107c2fc49e387d6 0x27a61f585c093cf 0x13ba4f5c4db0c4d) (w 0xfc07649ed87d6 0x27c602a830093df 0x26d24f9c1270a3a 0x7bc11a49f5847e)) (q (w 0xbee01482fa93ef 0x6022afc3ff0abd 0x9c0c14181804e 0xe3e014838e8307) (w 0xe321c4c0290711 0xe40d5438d8052 0x6b601c81ac8357 0x6120acc07b02b1))) (q (q (w 0x1f411a4185804e 0x33601b80cc846b 0x8ca0d4c0390351 0x94058423380fa) (w 0x112e03f844a8163 0x1122226c07f0899 0xd4020444980fe 0xe2e014838a8083)) (q (w 0xeca1dac03b0769 0xec1db43b38076 0x113e03f844e876f 0x249a4aac02912a9) (w 0x1fc4d049278076 0x27de03e89f69343 0x2724e3c1f1138d 0x1dc21a409d803a)))))))) (q (q (q (q (q (q (q (w 0x6e00d803c886b 0xe7201ec5811131 0xc40c9439d8066 0x27e00e809e8327) (w 0x87a0a6c0730299 0xbc05c407580ea 0x87e257893e8173 0x25fa49fc58112b1)) (q (w 0xa744d3497f8c1a 0x269e15b89be853b 0x1c024dfc2b71391 0x11844b3470188c2) (w 0xc601888a092cf 0xa450c58511b5 0x1a0402140038cde 0x19fe33f80428cdf))) (q (q (w 0x162021c6850085 0x1b0c20c40598d1a 0x1a0637286d68833 0xa342c6ed0d21) (w 0x1b9c33c40038dda 0x1a3637386be8cf3 0x162337c6e70cdd 0x1acc02140598dce)) (q (w 0xde01b80168087 0x5a032c065002d 0xac00b46918e1e 0xd601a80168057) (w 0x5a01cc039002d 0x18400b403b8076 0x18e031801680c3 0x5a359c743002d)))) (q (q (q (w 0x1d6c00b46bf8e8a 0x1b5e3a780168d87 0x5a372c747002d 0x1d2400b46e78ec2) (w 0x1c3e3a980168ddb 0x5a3a1c763002d 0x1da400b47458ee2 0x1d263ae80168e8f)) (q (w 0x5a3a7c76d002d 0x1d4400b474b8e96 0x1d4e3aa80168ea3 0x5a3aac757002d) (w 0x2c03640178ece 0x36006806c8017 0x1b2007c00f00d9 0xb400d406d8e26))) (q (q (w 0x8c020401b80e2 0x10610689f6805b 0x1a42038c027138d 0x1c4401546918032) (w 0xd601180348057 0x1afa359c7170d65 0x1c6403646bf8e32 0x1b0e39786c280db)) (q (w 0x1b9236bc7230dad 0x1ccc37346e58e36 0x1bb638e86ec8dcf 0x1d0a387c7270e1d) (w 0x1d043a247138e6a 0x1cbe39c87468e33 0x1d3a39ac7310e91 0x1c7c3a5473d8e7a))))) (q (q (q (q (w 0x1d1639287508e87 0x1d523a3c7290ea5 0x1cdc00b47498e56 0xe562548394802f) (w 0x63413286b50679 0x17220c6c305050a 0xdd23a5c5c103ea 0xa2c4d2474f87da)) (q (w 0x96c0fe81808517 0x1d2c02b418184ba 0xb723a8c4e30a26 0x1d2c2f042dd82ee) (w 0xe42ca47538b82 0x9413047558076 0x13f439a4757804e 0x18bc3fb44fd8d86))) (q (q (w 0x1d423aec62d0eb7 0x22e23a8c16d0a22 0x161400b4761847a 0xb743de47638b06) (w 0x78c023800a85bb 0x9223b3c0110426 0xb23b4c005000e 0x15fc2c6402d80f2)) (q (w 0x1dc60a180cc8edb 0x182245cc38707a1 0x201246dc4550b06 0x153a4e3c62f0c52) (w 0x15224fbc06500c2 0x18222a4c54d00d2 0x27e62c2854d8476 0x27ee013802504b9)))) (q (q (q (w 0x21c24fec0670a9d 0x40a4ffc5cf0b9a 0xc443ed4a01827e 0x18ac4284307860e) (w 0x10941db43118c5a 0x280e20f844e8fb7 0x281601d8037093d 0x281e317862b0ff9)) (q (w 0x28262e4874b03c5 0x170a505c9d50b81 0x1652506c1e113aa 0x16c43dd4a0f8346) (w 0x284e09f81049423 0x183c05782f704b5 0x28563158712815f 0x210250bc3cb0be9))) (q (q (w 0x10b43444a198b32 0x12bc3d544318862 0x17723d5c5b10f5e 0xb6c19e4a1b83c2) (w 0x10941eb4a1d860a 0x151c0074a1f883e 0x74c2e24a218a8a 0xa2e16c828a9447)) (q (w 0x28963cf82830f41 0x2894144828f0f79 0x1e9414787c0944b 0xa44146879e944f) (w 0x16c43d14291944e 0x28a62d887ac944f 0x1192515c59d10d5 0x188a516c5010702)))))) (q (q (q (q (q (w 0x16c442a4a2f856a 0x28ce26e861e9463 0x1ec20c6c21d0319 0x343614a358b62) (w 0x1e1e3c3800f0016 0x28de03b80730ab5 0x28ba51cc6850cfd 0x188a517c60b09aa)) (q (w 0x21ba51dc4d5054a 0x1a3c04f4a3d8b3a 0x129c25688168d1f 0x20bc254881c947f) (w 0x1b74454481d947e 0x24b437746dd8916 0x28fe3658464925b 0x9da0bac1750499))) (q (q (w 0x87419e4a41818a 0x291614786149487 0x261a523c42f0aad 0x14045234a4989f6) (w 0x293636684649497 0x293e28285010cf9 0x21fa528c4230abd 0x2c01c4a538b62)) (q (w 0x26c1274a55801e 0x16140eb85c294af 0x26264c480e483af 0x119252cc4b50c29) (w 0x264479437986f2 0x293c1bc800314b7 0x1a1c345889d0cf6 0x12d430a86f111d6)))) (q (q (q (w 0x1e9e2d787a68d17 0x1fb2352c6a508cd 0x1a7252ec815060a 0x59c0f1469d856a) (w 0x298648b882694bf 0x19aa531c6351105 0x1a1c44e867b06f2 0x299e04c846694cb)) (q (w 0x3aa534c57d0b1d 0x20c2464a6b818a 0x28ea537c09f14db 0x141c5234a3b8c16) (w 0x29c6342809e948f 0x1b92539c00d0e5d 0x140c4e94a75801a 0x29de257884a93a7))) (q (q (w 0x2c007800d0dd9 0xff422447758eea 0x296052812894f3 0x4a615d89c714c5) (w 0x1652531c5b710a5 0x16434c4a7b834e 0x69c2c74059829a 0x1a6609f84f4829b)) (q (w 0x182253ec5b10f71 0x90c3044a7f8b0a 0x1a642774a8188c2 0x2a0e20e844c8d33) (w 0x2a1626a860b0921 0x1892543c2a50db5 0x10c2544c60b09aa 0x226c127407780ee))))) (q (q (q (q (w 0x226e48186aa8863 0x4460a581110ab1 0x2a2e1b483ff0711 0x122a546c5970f99) (w 0x16c443c4a8f894e 0xb6616c8a4290f3 0x1b1a225c3e50895 0xbc24740438086)) (q (w 0x17fc24d402f8066 0x1ec03f85788d8f 0x1fc0b6857a9523 0x29520b6ca9100f6) (w 0x1202298c5350a62 0x189a29ac4530a16 0x1232548c65d056a 0xa42434a938956))) (q (q (w 0x55c0774a95804a 0x340078036952f 0x28263028a089533 0x237254dc03f07a9) (w 0xa8c0e440af815e 0x160438948dd833e 0x15143254a9d8afe 0x2a8614c8274953f)) (q (w 0x15a334c1730cd1 0x13c427b81270802 0x2c39a4aa38bfe 0x1fe2552c789001a) (w 0xb32553c62f07d2 0x165c4374aa98652 0xb3c0f982d49557 0xb540f98300955b)))) (q (q (q (w 0x99c46586aa955f 0x2ac62ce87ba9197 0x111c2bd4ab390de 0x2ade1b383b6956b) (w 0x13d255cc0970901 0xe6c44f4abb81f2 0x1442ef43998732 0xb9431e489f80a6)) (q (w 0x4e40ac45d58baa 0x2afe09b8646957b 0x1b92560c13d0665 0x13744a8c2b712a2) (w 0x13d2561c0e701ca 0x18d43914ac58846 0x13c2564c23f158f 0x181c0ac8133157a))) (q (q (w 0x33409d84f09597 0x2b1a566c6070ee2 0xaa43ab4ac78472 0x2b4618c8644959f) (w 0x2b3c12486290e82 0x2b3e3008007000a 0xaf431486450e81 0x1cf4567824b0492)) (q (w 0xaf600280070012 0x180415e89010e39 0x24063148740857b 0x2439e82bd0ca2) (w 0x5a15ec005000e 0x18740734acf8b9e 0x1b0c5658acd01ca 0x12c01280230c5a))))))) (q (q (q (q (q (q (w 0x1c004873d057a 0xdec4584acb800a 0x5e40b9809b0702 0x1d5a0b9c46514ce) (w 0x12c11c82af05fa 0x1192458c601009a 0x5dc1bf824d11da 0xadc26e86e50e4e)) (q (w 0x1c00286210c3e 0xa0417186010012 0x1c9456588b10dda 0x1cac253871f057a) (w 0x2439e87310a06 0x146c3948005000e 0x1c8a15ec6010c0e 0x23b611f88b18c5e))) (q (q (w 0x1c002873d057a 0x166c37342bd8012 0x147426a88fc9597 0x12c02786010c0e) (w 0x16ac00b42bd857a 0xf5454183d8959b 0x2a0e0148023009e 0x3bc075813502b1)) (q (w 0x2b5626d861e95a7 0x189256bc5970dcd 0x2b6615e860109b6 0x196456dc5ad002d) (w 0x2b6415b86e5057a 0x187c00380050012 0xaf615e860109b6 0x189256cc5ad0dc9)))) (q (q (q (w 0x1c00284cb12a2 0x254630082bd0012 0x1b9256ec5030e61 0x1c00282b70b3a) (w 0x18941d486e70012 0x144a884c707aa 0xa40118009000e 0x5a15ec601057a)) (q (w 0x8c535495195ae 0xadc3114a6b804a 0x734107823495bf 0x13401180270392) (w 0x3ac061815895c3 0x12c012802301de 0x2af41a3864495c7 0x1dc407580e50ac6))) (q (q (w 0x12c0128023000a 0x190c11b86010eae 0x1d5e2cc86e6868f 0x2af4072849515c5) (w 0x151c03686450642 0xd1c32185450a66 0xd1e02580250046 0xd1e1a38ac70e81)) (q (w 0x1c6c563c2310399 0x51c059899a95cb 0x9401180ef01d6 0x2cc0a380e49337) (w 0x19d4133833f15cf 0x185437786fb115e 0x8c186899b094a 0x1415e872f004a))))) (q (q (q (q (w 0x1d0a574c009000e 0x1cbc1468ae91592 0x240038005057a 0x14ce29986429593) (w 0x12ac25a87490e62 0x1c00282bd0e5e 0x266c38f4ae98012 0x230e4618a6b0606)) (q (w 0x191c385851f1525 0x33430a82710dde 0x2cc0ac88c30e56 0x8c07780eb026a) (w 0xaf4397804b004a 0x1c940048007000a 0x191c2b18abc9187 0x158e0a3833f0606))) (q (q (w 0xc0c13882670e3d 0x2cc549851f0c8e 0x1c2c33a856301ca 0x185437786fb115e) (w 0x1cbc02580250046 0x240038005057a 0x190a138c8c30e4a 0x2afc0ac4495892a)) (q (w 0x131424a80e5157a 0x8c46182710e92 0x1cbc146804b004a 0x2b243a08ae9057a) (w 0x241a386ed0e4a 0x1da2138c007000a 0x1da224ac32d0662 0x13160368971065e)))) (q (q (q (w 0x158e0a2813f05a1 0x1cf2461c9170e65 0x1c94138899b85c6 0x1c00283470dda) (w 0x111c1ec42718012 0x9c2d88ae4957f 0x1415e872f0046 0x2b1a564c009000e)) (q (w 0x9c2563c023004e 0xc7c3b442719592 0x262437747698632 0x1cc455e872b043e) (w 0x190c28f855d0a8a 0x1cbc376804b0046 0x121447e84a5057a 0x2400382710e8e))) (q (q (w 0xa40128607000a 0x19143b487250c02 0x191424a84c5068e 0x18cc3614271868e) (w 0x14314873c868f 0x1d0424ac009000e 0x1c9a138c271098b 0x185439747698b5e)) (q (w 0x240038005057a 0x26262d886e491fb 0xaf4564c5b10e5d 0x2b960048007000a) (w 0x9c457282b10e35 0x1c3c48b874895cb 0x16642d784ab0e66 0x23f425284830e52)))))) (q (q (q (q (q (w 0x18043028029004a 0x1415e872f0c0e 0x9c413f8009000e 0x1c7c186826495d3) (w 0x1c6c2c7891d030e 0x18142cc85b10e66 0x1c00282bd0e5e 0x12940734aeb8012)) (q (w 0x51c05980250046 0x1bbc4578aea95db 0x9fc572872515d2 0x18b4361427184e2) (w 0x1c0048ae58e7a 0x25c44584ae9800a 0x514574854100da 0x2439e86450c86))) (q (q (w 0x9c43a08005000e 0x24476873c84e3 0x1d1a458c005000e 0x1427c85030a36) (w 0x180428dc009000e 0x77c2e148ed8c0e 0x15042e5806d15d3 0xb8c325863d0a86)) (q (w 0x8e436187130dda 0x18bc36b862d0c56 0x23b432a87250c0a 0x1400380090e7a) (w 0x23b613886530e62 0x296425284830e8d 0x1804014802511fa 0xa1c32987310c0e)))) (q (q (q (w 0x195439288b10e3e 0x1415e872f04e2 0x1b2458c009000e 0x1b0c38984f707d6) (w 0x18ac19682c50656 0x18bc32086d70c5a 0x22c4378890311da 0x2400380050e7a)) (q (w 0x1cf448082710c0e 0x9c60048007000a 0xaf4162c5a90e5d 0x1c0028271002e) (w 0xc6c13d42718012 0x89410c427b8336 0x22c60e3871a857b 0x119a476c4c90939))) (q (q (w 0x119a087c113021e 0x43c19f810d0216 0xfd41fb84648217 0x43e2558466821b) (w 0x5a089c597002d 0x23f639783f78b52 0x170c16b85cb0c79 0xd1412f4901859a)) (q (w 0x114c3a3434584ba 0x1c00285030a36 0x8c54b451b8012 0x136c5484a97804a) (w 0x2a542ff847e9523 0x2bbe26c876895d7 0x185254bc2b5152d 0x2b1c1fb4af18956))))) (q (q (q (q (w 0x2400380050562 0x2bd6229848495e7 0x2bde30a898b091d 0x1c0028af31311) (w 0x6a42c74af38012 0x2bee32d862695f3 0xad426e8a971506 0x1c6c5638acc9507)) (q (w 0xad454187270b66 0x140048af30e72 0x114c28c4a97800e 0x940278483152a) (w 0x13f2027c04b0052 0x2400380050a36 0x167c00b44fd8e62 0xa40128aea8a37))) (q (q (w 0xa40118abe952b 0x16bc55fc7370e1e 0x2400380050b52 0x2400380050e5e) (w 0x2bce16786d695d7 0x4ec1338141060a 0x1c00280b3019a 0x1c9414082710012)) (q (w 0x2bf638f8489152e 0x25be140830512dd 0x22c257fc14701cd 0x61c01180270362) (w 0xb8452b41b18436 0xc2c05b82669163 0x2bbc5754a578502 0x2400380050e5e)))) (q (q (q (w 0x2c060f282d295d7 0x191c167852d1425 0x1418183050dae 0x9c40258009000e) (w 0x2c0e54b87250e3e 0x1b0c582c52d0c85 0x1c002873d0c5a 0x12543a0864f0012)) (q (w 0xcac16a4aeb95d6 0x1c4c36b8b0783be 0x1b436186370c76 0x14dc29c852d1426) (w 0x12c0048007000a 0xc0c3224a1384e2 0x2c2e0ef85c89613 0x192a1a0c1b10681))) (q (q (w 0x290c00b4b0d8606 0x99c35688d70d72 0x1c00282b70dca 0xb8c38f82810012) (w 0x18f2521ca970e4a 0xcfc49e85550b12 0x1a8435c86fb049a 0x1aac35686b11206)) (q (w 0x2cc521872f04ce 0x1c0028ae301ce 0xa0401280230012 0xb8c57587310e3e) (w 0x1a522aaca970e4a 0x119405c837d0cfa 0x99c19f81ed0292 0x19d431e824d1162))))))))) (q (q (q (q (q (q (q (q (w 0x23ac48186a1115e 0x1bc437786fb14b6 0x1c9c394893d0a06 0x132c26484c10e5e) (w 0xb8c5868555094a 0x1c00c80050e7a 0x1c9414087170012 0x56424487310e3e)) (q (w 0x155654b8aeb0096 0x1bbc45781b104c9 0x39c265872f0c2a 0x1c00280b315da) (w 0xcf401280230012 0x1c9438f8281067e 0x105c1ce41b1952e 0x6c33583bf031e))) (q (q (w 0x10bc525837d06f2 0x293c33e86790d1a 0x6405c86950d2e 0xb5200dc7170e22) (w 0xc0416740b983be 0x1c29e8ae486f3 0x13142aa80050012 0x39c55e849c86fb)) (q (w 0x9401184c108a2 0x11641a3439d8096 0x940738abd093a 0x24003804b0046) (w 0x2bac1be80c3000a 0xb5c5794347952e 0x1c002833f12de 0x1c7c14082710012)))) (q (q (q (w 0x1d021dfca970e4a 0x2af409b83470c96 0x12c012802301ce 0x2a5c575837d0186) (w 0x105e462837c868f 0xefc13381470361 0x1bec33a86ef115e 0x132c39784a50c2a)) (q (w 0x240038005068e 0x2a5c392871f0502 0xc3420b8740885f 0x9c416782d7085e) (w 0x105e54b87250e3e 0x296c0d882df0035 0x1b0c22c84f109f2 0x39415c8633035e))) (q (q (w 0x4dc13382650e82 0x105c1818145065a 0x122412580250046 0x23ac26487270256) (w 0x1bbc45786f70d82 0x1bec33a86f90ce2 0x185437886a11162 0x132c39784a50e62)) (q (w 0x240038005068e 0xdf4061839d0e52 0x1c9438f828115d6 0x2924361401b952e) (w 0x1324393801b01fe 0xa0430a86f111d6 0xdf4061839d0e52 0x2a5c3928aeb0e62))))) (q (q (q (q (w 0xd1c265872f094a 0x1c7c0048007000a 0x4ae317873c8037 0x1c002801b0e46) (w 0x16cc372401b8012 0x1c002812a8363 0x4cc1df412b8012 0xd1e0a38159026e)) (q (w 0x1439784d30ed1 0x192a1bec009000e 0xefe181839d8a3e 0x1b420bc19d0b25) (w 0x1b0c32585430a82 0xf4c214855709f6 0x8c0048007000a 0xe443ab87310052))) (q (q (w 0x1c2c18183bf0916 0x1ca437786f90ce2 0x1439784af0c2a 0x1cac3988009000e) (w 0x2a5c392871f0502 0x6c575837d09be 0x9340f4833c8053 0x1a6c0c941e985be)) (q (w 0x148c2458399072e 0x1c5c38880190d16 0x12bc30a86ef0e16 0x5744cd824c8327) (w 0x99405a81e90326 0x1bec33a802904ce 0x22c437788af14ae 0x1bc4350837d0e52)))) (q (q (q (w 0x1439784af0c2a 0x2bac3988009000e 0x1c7c140801b0e56 0xa638d8a970e4a) (w 0xc244e5899b0679 0x19d437788af0052 0x1c9414086150df6 0x1439784af152e)) (q (w 0x1cac3988009000e 0xa600d8aeb0e3e 0x2a4a0bac2df02e9 0x8c29189b315ce) (w 0x155a0c9c4af004a 0x6240868265077e 0x22743458a4f0cfa 0x23ac38b87110032))) (q (q (w 0x22bc52b86f90ce2 0x1a840ba88b10dde 0x1cc425786150de2 0xa0400d872b15d6) (w 0x5d654b87250e3e 0x5d4184818b04c9 0xa40d782b90326 0x22bc125837d0e52)) (q (w 0x1be433886ef0e16 0x2a5c39282810c2a 0x1c002872f095e 0x1cac57587310012) (w 0x39a014c71f0036 0x8c13380b3068e 0x1c94140804b004a 0x5d638f8aeb152e)))))) (q (q (q (q (q (w 0x134025830115f9 0x185437788af0496 0x6c39584af0502 0x2bac398872f0e3e) (w 0x240038a970e4a 0x4cc1bc4189800a 0x62407381590317 0x19d401481750606)) (q (w 0x185437786fb115e 0x94011872f095e 0x92c138804d0096 0x1cc454b87250502) (w 0x1c7c00d872b15d6 0x24003812b0dae 0x4dc0c54029800a 0x9c4026804b02b2))) (q (q (w 0x39430e8644809b 0x1dc4325417581ce 0x8c0ba80050036 0x1b5c014804d004a) (w 0x1400480070256 0x5d654b824b15d6 0x5d419680cd1585 0x4ac36b8029009a)) (q (w 0x8c0048007000a 0x2bac1258a97004a 0x119a00dc4c50036 0x1c14361402989fe) (w 0x940118afe809b 0x2a5c39283410166 0x4ae38f826704ca 0x5d61c08a390139)))) (q (q (q (w 0x2d408589a908ce 0x1c9438f87170032 0x9720c4c01b152e 0x1ce40c5c60d055e) (w 0x94013818a8327 0x62e00d871d04e2 0x9c12e82ab1311 0x940048007000a)) (q (w 0xb7e00d871d04e2 0x18b4398804d0e91 0x1cf439484b50956 0x1cbc16f860f0c2a) (w 0x4ac35c86f30316 0x1c00282670166 0x6c38e871f0012 0x16a455f8730809b))) (q (q (w 0x185439484b5096e 0x2400380050c1e 0x16c4155871a8257 0x6c38e812b04ba) (w 0x64c1388025004e 0x9c02686b10df6 0x6c38e8271004a 0x27ec3068738809b)) (q (w 0x1c7c138827f050e 0x6c38e8a970e4a 0x2c22026c04d0257 0x1c9418687410c9e) (w 0x1d020c9c71f152e 0x2a5c392830d1612 0xb1216fc04d0e3e 0x2400380050326))))) (q (q (q (q (w 0xb16509864a8327 0xb7c3298193002d 0x1d040028009000e 0x1c9438f804d061a) (w 0x14f43b84193952e 0x2af431680e70d86 0x1d0402580250046 0x1c9438f804d061a)) (q (w 0x140c9873d152e 0xc0c3258009000e 0x1c94026830d0e82 0x1712026c71f152e) (w 0x1b458381df09da 0x1b0c32585430a82 0x18ac31685cb0e26 0x2400380050c7a))) (q (q (w 0x13f2036c2d704e2 0x1bc448189b115de 0x134252873d127a 0x1cbc54b87250e3e) (w 0x2400380050316 0xb1456e89b08327 0xc0c0c9860f0e52 0x1bc4481830d0e82)) (q (w 0x6c38e873d127a 0x1c9438f804d094a 0x140c5872f152e 0x17020c9c009000e) (w 0x243c36185fd09da 0x1b431685cb04be 0x9401385030c7a 0x1bc4481830304e2)))) (q (q (q (w 0xc1436b873d127a 0x134252801b0e3a 0x1c002818b0e5e 0x1c7c18687410012) (w 0xb163988a970e4a 0x183c12f84fd00d9 0x9401382c50e8e 0x1bc4481830304e2)) (q (w 0x134252873d127a 0x6c38e818b0e5e 0xc1436b830d0e82 0x1c38f8a970e4a) (w 0x192c32980050012 0xc343a083030c8a 0x1cdc54b87250e3e 0x1439e8a150326))) (q (q (w 0x2c0a036c009000e 0x1c7c18687410ca6 0x1b416b8a970e4a 0x140c1ce85588327) (w 0x1be433881930e62 0x134252873d127a 0xc0c19d818b0e5e 0x2a5c392830d0e82)) (q (w 0x1400480070e3e 0xb5c12f860f0e52 0x9c4012802700da 0x1cbc1fb801b0e3a) (w 0x2400380050316 0x64e26c804c80db 0x1cbc28187310ed2 0x1cf430787290316))))))) (q (q (q (q (q (q (w 0x9401382d704be 0x2400d871d04e2 0x1d22162c005000e 0xc0c4818f1186) (w 0x20c0c9867f0e62 0x994387837b0702 0x16bc233846504ce 0x1c5c3888019058a)) (q (w 0x22bc37888eb00da 0x185437d86750dde 0x1cbc02684a50256 0x1ca42fe871f0316) (w 0x1cf417282e70c1e 0x9401382d704be 0x2400d871d04e2 0x2a5c3928005000e))) (q (q (w 0x664c4872e8007 0x2400380050316 0x62415581cc8313 0x19d4001833d0436) (w 0x8c01386150df6 0x6c38e8a970e4a 0x1b402684a50256 0x1c002818b0e5e)) (q (w 0x81c19e40038012 0x1360ae824c8037 0x191200dc20b0035 0x6aa036c655063e) (w 0x1504325412b842e 0x626109890082bb 0x16c438d819f0391 0x8c01385990e66)))) (q (q (q (w 0x9c46e418b8006 0x9720c9c0030046 0x9c401280270c1a 0xc2658a6a840f) (w 0x2a542b6804e8417 0x8c51d84d501de 0x13e3058003004a 0x1cba138c5210919)) (q (w 0x14003818b8316 0xca432242c58012 0x13e02782c485bf 0x12c012802315a5) (w 0x1b5c32682de804b 0x1c1c4d8862f0e6e 0xb8c28189a90d9a 0x1cac393837f0e7a))) (q (q (w 0x1d04105802509ba 0x1ca43928551092a 0x81c3768003009e 0x9600380050012) (w 0x12e01289eb0e61 0x196400b8ae115b1 0x1c00280090096 0x240c580250e62)) (q (w 0x2b2a012c007000a 0x2400380050326 0x143b487390362 0x12e3938009000e) (w 0x2b1c00b819f15ad 0x1c00280270392 0x8e00180230012 0x1c0028a831591))))) (q (q (q (q (w 0x1b9402580250012 0x8c0048007000a 0xed42514023804a 0x9e17488fa804b) (w 0x62025c57d15d1 0x1401182a50542 0xe0018009000e 0x1614d831313e9)) (q (w 0xec2cc89e10dcd 0x19a2003c0030072 0x18f2004c38106f6 0x7c40f1401985c6) (w 0x13e1ff83ee8047 0x11f20c5c4d301cd 0x10341c4419389a6 0x49c08d82d08363))) (q (q (w 0x82e00188be840f 0x275202bc00300ad 0xc2ee42c58006 0xba6001875485bf) (w 0x281201dc0030075 0xc01c433b8006 0x19600180648073 0x18201bc003006d)) (q (w 0xc3a840618006 0xd1e0018a0a8683 0x18a1bcc00313ed 0xc50d40638006) (w 0xdf60018a0c86f7 0x2a621c0c00314a9 0xc29843978006 0xefe0018aa2873b)))) (q (q (q (w 0x9a001c003015d 0x6343df402782f2 0x1f343de87d10f82 0x14142ac40af8f3e) (w 0xa0413241798296 0x5e43658466831b 0x2572217c4a70136 0x96a24ac453158a)) (q (w 0x95a262c0ad0c1e 0x163212bc2610c02 0x8e4504826186da 0x8f42be823b05d2) (w 0x200c4bd87ea89bf 0x3c3a144fd9026 0x14c63bb800d0016 0x19122aac6511209))) (q (q (w 0xe8c2c8456d8642 0x17760ce858e8b13 0x187622384cd0ae5 0x15a082c1150209) (w 0x1d0a334c40f024e 0xb7a335c245048e 0x19e62c281ff1176 0x1a2e17882f300ad)) (q (w 0x9da346c1e10b8d 0x5ca34ac2790256 0x261a0b9c8eb0a06 0x8c42f944b7896e) (w 0xf5c55b83d88d2f 0x183c05684808d37 0x3b404280cc8d83 0xa840e546c381de)))))) (q (q (q (q (q (w 0x1b2e03e8079033e 0x2bdc3c78391125d 0x194c3c484af0c56 0x1fc03e85f90f32) (w 0x26543ce827f12c2 0x1e402d86c28ddb 0x194c4b046f780f6 0x87c3c4816d0e23)) (q (w 0xb8c12786a10de2 0x2cc07380970f32 0x1e7403d80790dda 0xac43be827f132a) (w 0x98c37b82ab0eea 0x17c02e805b0912 0x23c304405b935a 0x17e1b581b080bb))) (q (q (w 0x187a0d8c36b0711 0x40427a46ed8bfa 0x1c5e1b5838c8def 0x257c0248463131a) (w 0x1e4c326899688c7 0x25ca231c6ed08c6 0x11c05186bf0b0a 0xdac240807f00fa)) (q (w 0x9b4231878108fa 0x1afe2fe80490c06 0x1bb635f899f0f25 0x60c2c581c70dbd) (w 0x160446a80a707ae 0x1afc3c983890dda 0x1e0423e848106d6 0x1e4023804908c6)))) (q (q (q (w 0x180c2fe807f00fa 0xdc41e9426d84da 0x25a41364371931e 0x1e4c2be897488c7) (w 0x131c1b8446388c6 0x118c3c6859b0efe 0x1fc03c80490e2e 0x118c3c6437184da)) (q (w 0xdc4268877f0b36 0x10c21a426d84da 0x1242be85de8087 0x1e4c3c685f5008e) (w 0x1fc03e85a90b32 0xb4a023c26d0f2a 0x78c2e440498202 0x1fe1f684ee80fb))) (q (q (w 0x26d2136c4611181 0x117c30443718536 0x1dfc38486a888c7 0x5b426d84d90f2a) (w 0x3b404280b082db 0x1ec03c804501de 0x1e60f48688808b 0x1d203dc2e3049d)) (q (w 0x1c440b640758cda 0x25e43ca458b932e 0x5b63cc816d0b16 0x170a2c5c2b70c49) (w 0x245c3c1466d83c2 0x16bc257878d0efe 0x1e2402386150b32 0xdb41da468982da))))) (q (q (q (q (w 0x1afe11b8aa08d53 0x2b42376c4dd11d1 0x1c243c947118caa 0x134c056856e8e2f) (w 0x1164472471b8556 0x1e542d487168e3b 0x26a417381748e2f 0x18f42ea801908ce)) (q (w 0x23ac48187810a06 0x12bc04086f109a6 0x1e0c003868900b6 0xe8c3be8199050e) (w 0x19542c787770752 0x1dec3658975125e 0x1dfc3c987990ee6 0x16bc2d485b10f1a))) (q (q (w 0x11c03787150b32 0x26543ce816d0f12 0x1202023c7170f2a 0x24c4023405b89a6) (w 0x20615b86de80df 0x1120b6c969008d 0x5b403780458102 0x5b42348793008e)) (q (w 0x1be38480470f26 0x19343c9816d0089 0x26543ce804700de 0x19343c9816d1242) (w 0x26543ce804700de 0x1e4c0b6858a808b 0x26543ce806f0c9a 0x1b7c02380450c16)))) (q (q (q (w 0x11c037864d0f26 0x28ba022c9950f3a 0xa5c13c40478ca2 0x23ea037c237018a) (w 0x1822040c28d05c6 0xa04126416d88a2 0x26a2173c2e302eb 0x341c044698a06)) (q (w 0x1a2602289148703 0xba2365c0a30129 0x114005800f001a 0x1d12384c9410dbf) (w 0x114006800b001e 0x2c00786e68e2b 0x2a7238bc045001a 0x584011471f8afa))) (q (q (w 0x58621086a88047 0x2aa2354c21314bd 0xa6c13d4723847e 0xa6e2c2868c84f7) (w 0x283a346c60f0ec1 0x1cc02c47258b02 0xce019839880b3 0x5ca004c01f0011)) (q (w 0x14c28b401f803a 0x16b43d840738a2a 0xe401b827c82e7 0x2884006800b0a62) (w 0xe021ccc0450a8e 0xfc0e64381808a 0x207c2d588688a2b 0x172c2e089fe8a2f)))))))) (q (q (q (q (q (q (q (w 0x14ce32785328e4f 0xf541eb84050719 0x1ee2395c3b70e53 0x2c39e47318b3a) (w 0x1cce022800d001e 0x191239bc59710f5 0x18ec40147398c9e 0x14b439988570656)) (q (w 0x209a3a0c537028a 0x1d0432147438b36 0x1b1a3a0c64f0e72 0x1d462a28745874a) (w 0x1d5641389bf0e61 0xb623abc73710d9 0x215a16cc28b0d6e 0x190c2a0863b8c76))) (q (q (w 0xcbc19487331006 0x26fc4d047618662 0x170c2ce87b912ca 0xce4199806b042a) (w 0x1d523b4c8d7028a 0x212442b84fb072a 0x182c41c89190a82 0x1da440947558a3e)) (q (w 0x1d5439989710642 0x1d842fe88d7028a 0x18e4401475590c6 0x18dc42b476192e2) (w 0x1d8439985410c6f 0x1d5443a8643028a 0x26fc11989e68eab 0xb540b381aa8ec3)))) (q (q (q (w 0x1d5432241ab8546 0x1d063a0886d0eae 0xf3c3a9840d0b81 0x1d56212841f0846) (w 0xb7a3b4c1230601 0x11430085fd03be 0x1dde0cd82748ee7 0x14723bdc0c30939)) (q (w 0x13dc277811b0816 0xff4226477d85f6 0x101c28e477f8836 0x13dc277811b0f03) (w 0x76c16647838efe 0x1cda3c4c0350656 0x1cde43687410c9a 0x1d062cb85ab103d))) (q (q (w 0x1e36434859b1045 0x1e241cb47418e82 0x1d041ec83a50742 0x23408d89f30206) (w 0x1e0c27b84ef0276 0x182c30686010efa 0x1142ff849d0ca2 0xeac1c584108f13)) (q (w 0x10423c7c751083a 0x10423c9c44f124e 0x3ba3cac3c50792 0x21323ccc0bf0162) (w 0x13fe4e9882f09fe 0x1e762ce85970f69 0x5ce3ce817310d1 0x127430c81590f31))))) (q (q (q (q (w 0x1834328860b0bfe 0x1e4c3ca80c300a6 0x1cc2ff849d0f1e 0x5d2039c60b0f12) (w 0x1f8c3d882e302ee 0xfc3ce87cd1016 0x1d042ff86a30d7a 0x186630687370ca2)) (q (w 0x18b43e480191011 0xe3430c83d88d7b 0x1d041d283a1089a 0x182c27f86bd0e0e) (w 0x183439b86510f12 0x8542e4407380e6 0xe5a30cc5fd0c96 0x1f423c7c0450016))) (q (q (w 0x165c4114793951a 0x1d443a047998b36 0x176c30c877b0f1e 0x1ce2ff849d00e6) (w 0x1af42e7862d10a5 0x50410a878e8c33 0x1af62fe864b0b86 0xdb41f983ef0806)) (q (w 0x17fc24e86c70842 0xfcc393807287e7 0x1ce39b86c70bfa 0x1ffa1f9c08d0205) (w 0xfc05747278b9e 0x1d463e087bf05b6 0xfc23bdc0510a39 0x61402a81ff0d7a)))) (q (q (q (w 0x2fc01f833b02de 0x504344878f042a 0x5841b683d90c96 0x1df43c187890842) (w 0x1b1c24e864300e6 0x183430085ff0bfa 0xdb41db40738c16 0x1af617d877f079e)) (q (w 0x13dc277811b0205 0x1e260a083328d8f 0x1f043df82db015d 0xb6e16e87a0815f) (w 0xb763ff85970ff5 0xcb43cec62f0f7d 0x163c1d382170702 0x1e8630687d50bfa))) (q (q (w 0x26123d8c60d1519 0x18b43e447bd894e 0x22c620083f08f83 0x2bea3e6c59b0f99) (w 0x1f5245dc4d7056a 0x1f5a45fc60d0c52 0x68c0b748c18c52 0x1f02461c6010bfa)) (q (w 0x1f5445f87d70a5a 0x19e403148bf8c1a 0xf9407c810100ae 0x61233cc04507da) (w 0x1f5215ec15f057a 0x1f0a462c60d0c56 0x1e862c685ab0f42 0x163c2c684250d11)))))) (q (q (q (q (q (w 0x1f2a46ac1450bfa 0x16ac3e148dd917e 0x1f1428188dc91cb 0x237630687d50c16) (w 0x1f52480c4c30935 0x6640e449159182 0x249e52687069243 0xf3a4afc4c702c1)) (q (w 0x6243ba496189ba 0x18bc30c87bf0a86 0x129c24586d31206 0x163c2c687c70722) (w 0x182c3e28601122e 0x1f2c46e851f0faa 0x185c3aa8651117e 0x183446287cf0c8a))) (q (q (w 0x18343e88a8d0bfa 0x1f5429e87c08313 0x186c0e546198c1a 0x17243a880af0d7a) (w 0x844195832f0642 0x17f43448775042a 0x23143e787d50c16 0x13743aa40af8c1a)) (q (w 0x23143e785fd015e 0x22fc0c48619028a 0x23940c488d50c1a 0x1f32057c60d0fa2) (w 0x2bc326864511aa 0x8543ba41898c1a 0x17f42e085c30846 0x51430688c50f9e)))) (q (q (q (w 0x279c1a589c88c33 0x193430683210eea 0x1ac3b0461b828a 0x25c43ce46bd8c9a) (w 0x176430d86bd0eea 0x5140c487c30c32 0x1f54057864d0c8a 0x230430688c50f9e)) (q (w 0x9da057c60d0faa 0x6263008143028a 0x1ec430685fd0f41 0x186630687d51182) (w 0x230230dc0bb00c1 0x1f5405786190c96 0x106c53c46198c1a 0x1d4615b856e8d7b))) (q (q (w 0x18643e888d71181 0x2be30687d5015e 0x126a30cc1410129 0x4dc0734755874a) (w 0x1e760ec85c28ec3 0x18043d0c0f905a5 0x1f06210858c8f63 0x9f21f9c13b07e5)) (q (w 0x3cc27847c38196 0x1141f280570a1e 0x10841b683ee8f8b 0x1f2e1598afa8f8f) (w 0x78a3e6c5ad0f59 0x16142e281e3842a 0x3c36b47d18b82 0x22fe022800d0016))))) (q (q (q (q (w 0x21f2460c5ad0f45 0x18cc42b48c58c52 0x18b442c48dd8c52 0x1c624b4c8dd1106) (w 0x117c4b7c73d0c52 0x13d24b9c96908c2 0x12b44b149758a22 0x25ee0a289d692f3)) (q (w 0xfca4c2c32b0c95 0x1c7427789878236 0x29d24c4c45909ee 0x10a4c6c045001e) (w 0x95a021c5570222 0xbf24c7c20103fe 0xc0fe8995824e 0xe02284c504ba))) (q (q (w 0x1bf2262c0450d15 0x1a2e02285410a86 0x1bf6022800f14e5 0x60a4cbc1ff04bd) (w 0x2b4001499b83fa 0x114426084828007 0x144c2888056933f 0xec2c949a9808a)) (q (w 0xe04005800f001a 0xe9c2c949ad808a 0x76407c80569367 0x11430082cd059e) (w 0x82e022820a9393 0xb1202bc04500ad 0x11416f42c5808a 0x3e022800e85bf)))) (q (q (q (w 0x32005c0450015 0x1141a3400d808a 0xdee022837a868f 0xe5a1bec04506f9) (w 0x1141ce4397808a 0xefe02283be873b 0x28d2022c0450cd1 0x28c02d46698b32)) (q (w 0x1386270875c93a7 0x21120f1c2c703c5 0x18b441e49d58b52 0x22de45b826493af) (w 0x170c10084030bc1 0x15a4f5c6031142 0x32177c2ef05da 0x5ec12c41dd83ba))) (q (q (w 0x255c302891c93eb 0x1ef24abc19f063e 0x1ef627d837f147e 0x9324fbc4d11269) (w 0x1b9a35bc33d0d6e 0x15a4fdc45f08c2 0x27fe27780f907ca 0x13c2502c45312ba)) (q (w 0xbd402b49ff93fe 0x67c13c42f585ee 0x282e11385f485ef 0x192a3e2c52f0f89) (w 0x199c3214a0d8652 0x69c1978274941f 0x16042bf80369427 0x8dc14a8776942b))))))) (q (q (q (q (q (q (w 0x2c00687489437 0x2c01d4a21801e 0x26d2517c3af0762 0x192214ac237052a) (w 0x7ec1194a358caa 0x1c6251cc5f90be2 0x9e251dc45d08b6 0x8dc149831b0f1e)) (q (w 0x128a149c31d0d12 0x1c62065c0cb08ba 0x165218dc00b001e 0xb8c19f4a3f875e) (w 0x285451f80369487 0xea51fc27d0f86 0xfb42e04a49875e 0x70e11281c29497))) (q (q (w 0x1d5244bc3a3112d 0x90403044bd897a 0x2c0d387c28eab 0x126439247c38486) (w 0x28fe0d3827d147e 0x18141208a490b29 0x15143e181a7147e 0x16c43d347c38a8e)) (q (w 0x151c2a283808f4f 0x293617d83d2947f 0x972527c17f04ad 0x122a52ac5fd0c0a) (w 0x250a52dc521095e 0x5ec4904943888e 0xf4c1fe83749243 0x23c41274a5f8706)))) (q (q (q (w 0x11f404b84a511e3 0x157c27a4a6b890a 0xc6a24ac453092a 0x117c03f431b801a) (w 0x2194294884a80ff 0x332539c4b50956 0x1e8209dc13b011a 0x175c16287a1898a)) (q (w 0xd1a53ac2390b86 0x99253cc05707ca 0x48c16940318062 0x16a443d4a8381f2) (w 0x2a564ea8846951b 0x2a5e43d85a910fd 0x29de4328a771101 0x218243cc8790f69))) (q (q (w 0x21ca54cc8470a4a 0x11a441d4a9d8c56 0x18ac43b4aa190ca 0x2a8442548778c52) (w 0x20ec253884a9543 0x16844364aa390ca 0x2aa62c086088b43 0x220c424852510c5)) (q (w 0x2b0e398886c957f 0x21ea562c2ad04b1 0x27d22d0c8270b42 0x18c443a49f5855a) (w 0xc7c50746318c52 0x3b408e80b0941f 0x5a43044ac781d6 0x45c0814ac98b2a))))) (q (q (q (q (w 0x2b2e2cb87fe822f 0x13ca16ec12905b9 0x20ea569c145027a 0x18c44414a7394e6) (w 0x2b6610a85c295af 0x18d64e386351005 0x1ea243bc87715ad 0x16a443e4ad78b3a)) (q (w 0xcac196800c95bb 0x2b8e0ed816e95c3 0x2572572c245042e 0xeca573c145027a) (w 0xa2c3dc4aeb8926 0xa2e40187d51026 0x2bb6414859b10dd 0x21d254eca9d10fd))) (q (q (w 0x2bbe50388030c72 0x220208bc087022d 0x16ac43e4add95ba 0x11840324af39052) (w 0x15042778af788be 0x222e445889295fb 0x222c3f482811021 0x20fe259883e8fd3)) (q (w 0xeca445c2ab04b5 0xa0c3eb489386ce 0x18bc43f4aff8fda 0x8dc12e4b039002) (w 0x157c1b4806484bb 0x2c3603583329613 0x9be073826f01dd 0x126a587c2f504bd)))) (q (q (q (w 0x8f44d14b118996 0x1bde23086f69347 0x13ba589c00b0846 0x13c258ac26d1612) (w 0x2c5e09e806108c2 0x27b623089ed0015 0x97a555caab10f9 0x4f40814b19898a)) (q (w 0x13da58ec11b1637 0x2c7e034813d0abe 0x2122590cb1d09ed 0x192591c863095e) (w 0x96a592c2410486 0x4c58d4b2785ea 0xe24229851309ee 0xe3e205838f1516))) (q (q (w 0x15a1a2c23d0689 0x4a44024b1b8a1e 0x4c1f68b209653 0x8e458c4b2188be) (w 0x2cae29e86429633 0x2cb63c783eb0b89 0x171a58fc145163d 0x8fc5804b2f83b2)) (q (w 0x14ac2134b01864a 0x2cce28589549663 0x17da59ac00b0205 0x5dc3ea45f78452) (w 0xe2420584ee82ef 0x12ec38243899516 0x20942d987b6966f 0xe5c1c0827c9673)))))) (q (q (q (q (q (w 0x4fc08b43978016 0x2cf60eb80609677 0x2cee2778b3b09e9 0x15a59fc0bd006d) (w 0x2cf607980fd167a 0x2d062c281dd0b85 0x2552367c5290d9d 0xa8413a4b4388ea)) (q (w 0x21b21cbc3970336 0x90c3aa4b458b32 0x74e0e985c28eab 0x1c9e31e862f0e4d) (w 0x62c07582b102b1 0x2d262cc8716968f 0x44a5a5cb4100c5 0x2d360058717001a))) (q (q (w 0x2d3e24086010129 0xda5a8c50310b5 0x2d40194085810a 0x1c941744b538322) (w 0x74c02b4b558dbe 0xfac29584ee96af 0x46608c809296b3 0x200a110c2210405)) (q (w 0x2a644404b5b8c52 0x1fe428187f29533 0x29744024b5d9006 0x966157825894bb) (w 0x217a5a8cb5110d9 0x20c25afc87b0a06 0x20fc4154b5196a2 0x60240ec81d1032)))) (q (q (q (w 0xa6412e860902ca 0x1a408b4165846e 0x114c59d84950abe 0x9760d382748303) (w 0x3213ac06b13f9 0x18ac433482b95c6 0x3fc29784f2907f 0x21cc2d887b293fb)) (q (w 0x2d8627582d495c7 0xb525b1c5031065 0x5dc3dc4b6583c2 0x2d9e12282e882ef) (w 0x325b4c1d502dd 0x9142c0882b0346 0x2dae21285949057 0x17da5b6c0ff05a9))) (q (q (w 0x65410c45f78caa 0x4045838b1296df 0x2d925b8c543048e 0x19344b84b65848a) (w 0xa1c14487a496e7 0x20942cd886a8513 0xbb40e882208f4b 0x15045b9800e8443)) (q (w 0x20842d987b2904b 0x2d8e5b1885c90d7 0x1ee25bac5ab104d 0x18225bbc8270b66) (w 0x14bc0074b798472 0x14fc0074b7b8a56 0x2dd443d4b7d8a76 0x2dfe2d687b896eb))))) (q (q (q (q (w 0x2e0612281d505a9 0x171a5c1c2ef05a1 0xdc2504b8583e6 0xc1c52e4b878076) (w 0x3c07f84f6860f 0xec1d58a5d88be 0x13dc08081d503a2 0x7f418041d588b2)) (q (w 0xb4c10a81e48757 0x10042628b89921e 0x1543bd4b8b89ee 0x2e361f3800e8ef7) (w 0x26a25c7c3e700c9 0x2b42424b91955a 0x2e56285847c9727 0x96007878f0049))) (q (q (w 0x2c6a5cbcad90ee5 0x8fc3354b1b8a1a 0x117c23080608cd7 0x2e6e00586fc9733) (w 0xb3a452c8a500c9 0x2da21dfc601077e 0xefa4e1c2ed1386 0x14721dfc601155a)) (q (w 0x26a458d81270802 0x9b455682cf09ee 0xf8402b4b698202 0x117c27884ef01f2) (w 0x4045c5826c973b 0x91c0244b8b8472 0x86407f800c8093 0x325cfc24505aa)))) (q (q (q (w 0x190a5d0c327064a 0x16944c64ba38a82 0x2bf22d2c7170dfa 0xcb42d246fd971e) (w 0x3e418045a58656 0x2e961f886f6971f 0xcb4195800b0b49 0x2e9e4d4895c8b4b)) (q (w 0x13cc30385bd05a5 0x1b443734ba993fe 0x46c27b46d193f6 0x134c22988948dcf) (w 0x27ee0538af4912b 0x18725d5c3a10075 0x183c44a461d8a16 0x114c2668b94912b))) (q (w 0x2eb60ec8056972b 0x2eb23a7c5830e9d 0x2eb616782cd01f2 0x10425d7c00b1319) (w 0xf9422183870a22 0xbb18bae 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,604181540182031094403858604210),(2,1040437629345521833),(3,1058452575932792953),(4,210470662604424519479910858758),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,14020088505352482988085),(13,11806208974138999431207),(15,69288544821676163459494435249046290438),(16,186922882998277),(17,102266259726501),(18,569519521387309359252769194142),(19,4612231002364569886765),(20,12544348970109601751060),(21,106663500726279),(22,13423149193),(23,188022394642439),(24,421967250374600801396880600072947041959940),(25,2089303612203088261587729672962052),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(30,127006881947811),(32,131954281685163),(33,263407902679500067437372813025305231098442426580336644),(34,130306960498860),(35,140204444393665),(36,986391685037899923),(37,1062978720179380399),(38,11363464596172608692259),(39,981897982089142466),(43,13691617436),(44,23576414872910430543773702),(45,9003002017000365564052),(46,1099002567986438291),(47,130307363242181),(48,106663500832914),(49,106664373272722),(50,113812473921682),(54,140203907358903),(55,118209782390950),(56,12080996517),(57,5172631017126302001985940874789079),(58,2271818057305997054198241195851780),(59,2292152470062705267505270049783812),(60,239480563036646273383140525551223712120281604772904964),(61,11363757335096391540756),(62,71032730740510171719893154),(63,1058467972988494019),(64,4612231002365173866532),(66,106663500767381),(73,837767947586076827),(78,1243022086335799314),(79,1243039678521843730),(82,66498779238544706291056787),(87,16712114228),(88,954862087519248530),(92,8670825501388973662362),(101,999917328065290387),(102,963870386419851410),(130,981873240057274514),(133,841895944026637555944877654045),(134,1531272257522507853),(135,12544330956260780974100),(136,106389051217824414873919509),(137,1080970574069645415),(139,102265185853589),(140,851282596168188059),(148,2080827),(149,1035932928931324066),(157,117659959255191),(166,127008761110703),(172,1008911880453079196),(174,140202431078590),(176,126457461932231),(178,75264635227975175596474516),(182,1099002568322490546),(184,1387199398966394933),(185,16108011688),(186,11363487116369903132708),(187,98967321804837),(188,106389051217824416216391709),(192,70730278001253668527489173),(193,98967590576290),(194,98967590600869),(196,1103504516601798815),(197,7859218286896368222344),(198,11437274093764252966950),(201,9003002017000365564100),(212,819750800968704162),(213,41376886793488085464959554867162308762),(214,1035927981531652258),(216,124808261599429),(225,58337459986447837458366600),(233,1062978719843737773),(234,549711574064342531236320092331),(235,129758144077987),(238,1058459173606678686),(241,860282098304696475),(244,96725429056287803458363437),(245,11806208971939237896224),(259,995399983804268701),(261,1058470169930973340),(271,13872496532316647596085),(272,8707732500335073534116),(281,864788446912544936),(282,1080969475564880044),(299,846777897163456660),(300,9187577530382676279460),(302,8523251547150365376687),(304,127008761274563),(310,999920078253678739),(311,7969853727987406635144),(312,12618009845614873600022),(314,1144037465621446831),(317,869295345141883030),(324,864783495552507959),(325,11364059142800201285756),(328,864790095776915513),(329,927847638929694901),(330,1040435979809628329),(333,1062978718233223331),(334,106115154460831),(350,477902285782204572036498759843),(354,132507057873052),(356,9408681751339450286230),(364,34154552760098472675680297),(365,762626076966171254961583095862),(366,139654084739258),(367,8670987632625430446250),(371,11363757335096324431908),(372,1040455771756970130),(375,112163139592379),(378,112163139592373),(379,8523224525002509721750),(380,105565801365684),(381,14228742341),(387,9371810782839703068731),(392,15705260157),(397,1144027566728003710),(413,7969961829224152318098),(416,8670987650769654341845),(418,73751596299991877181145235),(419,1085496717980811420),(425,954869236425367636),(440,8523265061247782371497),(441,1022436976006627531),(444,76775054691294352141205650),(445,8670987632625430446243),(446,8892389113697800577180),(448,113261375971486),(452,8191340772507579359426),(453,116561655931074),(454,116561924366530),(455,67103537435890781596934330),(458,3800452668132514504777),(459,7600914342914796363934),(460,631416825583015253458940182582),(462,8302039254095380144290),(469,864795044384907420),(473,963883583378350274),(474,1035941177416278210),(475,1035945575865442498),(479,9039904515644231999642),(500,15033917536),(505,102265051635863),(507,1080970574069645433),(523,127006881996969),(524,126941269766614630185648198),(535,240188780772717486579781115933),(536,1715904447135522836),(538,12396716465226540220488),(548,1008921229322191048),(549,72544220132995625156960456),(550,1080987069898670284),(551,1080987069898670280),(561,1099002568590778546),(564,12544348973408069525572),(584,136905573990583),(586,8634067138824910708890),(603,1531290399934160969),(606,8191322759759008489673),(607,9408956502255888744635),(610,112162871140533),(623,1058472918173245614),(624,12483272795),(638,93698835407627660078546982),(639,1008926177526521949),(650,905324691983769764),(651,131956832010342),(653,8855310942778535387239),(664,927841590474686518),(665,140204444491991),(666,9003024538297440051348),(676,1144037465621479638),(678,1099002567986684067),(682,1148554810553278633),(687,128656686538949),(689,1004406083547381919),(694,140754602696879),(695,7969898764534040232084),(708,1040455772227002534),(709,136905573990569),(720,131956832010364),(722,77078171621434346637320360),(735,71032767724088456044175514),(746,1711436584052072493),(749,16108069098),(750,127008761045161),(763,9408924974858399916207),(780,63475652987732343903125651),(781,106663500832919),(782,77380144799411771832705225),(792,1917055),(794,17047175295),(795,14630748267),(797,14630748219),(820,15436415097),(821,106665178718262),(822,1062978719843836067),(823,14794631044877875544068),(824,3514721),(825,9187577550726460317912),(826,3547457),(827,1040453574143418569),(828,4807512974080088863470573134889115),(829,14315015698961427202052),(830,14499483139698522718212),(831,14610163604140780027908),(832,3514711),(833,14942204997467551956996),(834,3252501),(835,14351918195407746891782),(836,113262516822174),(837,9408956492909703970936),(838,124259109609619),(839,1747442836787339282),(840,106663500726277),(842,69520023853916902279889046),(843,1153054011597267113),(844,990912328639266975),(845,69521204585165703364550792),(846,140754200223937),(848,3416373),(849,3449141),(850,27808540860932401333182484),(851,1544801198547673143),(852,102266125508775),(854,3449143),(855,2810167),(856,3547447),(857,106663500726289),(858,2629943),(859,19647332235249631598346276),(861,579423041849166354041907200154),(862,123159329726664),(863,1121500773102297254),(864,990910679573217461),(865,65289890294415920855236744),(867,67103463608383188885553298),(869,7859258829188887658643),(870,3449173),(871,8302021240249378316486),(872,604184260744808131628205621350),(874,3449175),(875,873800593164091450),(877,136905573867704),(878,279803768798023862292153180230),(879,1040455772562374814),(881,1697907642959831108),(882,873790697559441448),(883,8191349784655307554973),(885,6789190041979644567688),(886,136902688022697),(889,3449209),(890,62871559102898838026117285),(891,990912328102273171),(894,9408830389920308936850),(895,1148554810553671895),(896,70730351788226115544768659),(897,140754200461481),(898,1013430327178879126),(900,1040455772226830494),(901,3383639),(903,900826588974825544),(904,140203907358907),(905,1053948976305422442),(906,927847088032825408),(907,1035941175671111782),(908,1144020968852832382),(909,959377233696596128),(910,1148538315932745878),(911,127008827916394),(913,1148521271623344298),(914,127006881996963),(915,14020606462192798892092),(916,7969948313477736579208),(917,569517707961695456360910045320),(919,1116999371088609400),(920,11275305063),(921,113261375897724),(922,1008912980031717472),(923,1148554810620690556),(924,140204444491966),(926,106663500726396),(928,16108011720),(929,13422788711),(930,9039904513996642443465),(931,954869784503271508),(932,963876983758012502),(933,129207784521901),(935,8670956118423893475523),(936,9187451436739130032276),(937,1080993118353457354),(938,106664910282911),(939,16108011644),(941,119859250700378),(942,14631256189),(944,7969853714792596013192),(945,1080993118420090992),(947,7600896321918478827667),(948,864795044384964757),(950,15503769795),(952,1004420376862843026),(953,1103511114074251439),(954,927840490963058740),(955,7010591510958326538409),(957,123160135106733),(958,8265141264549907415237),(959,131956429430987),(960,1008927826794651804),(961,72543814318142300389785809),(963,981897980142665818),(964,7084410014100092207255),(966,131956832010352),(967,113261375897751),(969,131956831846452),(970,71334740848004541286244489),(972,16107765863),(974,1062978719843836077),(976,66196215737755668879589533),(978,136354878521464),(979,13423149177),(981,1008923975550443609),(984,9039890987802718191773),(990,29319808829440774294339657),(992,127008761307339),(993,77077544400615590856155311),(994,71032693923596414051778719),(995,119860459299015),(997,1121528812863496361),(998,119858042642522),(1000,8707921659766834151596),(1005,1035950524204638402),(1012,9150449851756030926901),(1038,1008923978503880793),(1042,631424684560150017519197315230),(1045,8523323606392395554974),(1055,128658296512614),(1077,128656283598954),(1083,2081002),(1084,136355549347952),(1090,1117015867253227609),(1091,16108011641),(1092,16644964582),(1093,9002857884217955917972),(1094,864791196093849657),(1095,6715371514092491055158),(1096,7084369471803746623542),(1097,963883583378350277),(1098,986405429872984245),(1099,8523301092793580413097),(1100,1040455772025462947),(1101,3121463),(1102,14462598659850004201478),(1103,15906717853),(1104,129206173786275),(1105,68312389428000567644946627),(1106,74054787057655958673309842),(1107,1008922878186094661),(1108,106389641527148872808980553),(1109,869299194237984922),(1110,9408897944465281007823),(1111,3383607),(1112,1053963822665654466),(1113,136905305424057),(1114,1062978719374139562),(1115,6288106579833246423264789705187365),(1116,65289853509026811628535944),(1117,1121528813467541697),(1118,1058470171944444074),(1119,927843789497942074),(1120,102265856598074),(1121,9039945023850280157347),(1122,139654083879024),(1123,28413151358217949832331332),(1124,1099007517198532786),(1125,18740564065547416613601300),(1126,140202162479263),(1127,544759813722670512407171031194),(1128,1058470172078743754),(1129,8744747603266966757530),(1130,134705678377151),(1131,140204444623070),(1132,1121520566123536562),(1133,1099007515990450354),(1134,1785983),(1135,1121530463808921816),(1136,1121496924677259414),(1137,1153058410180649143),(1138,109963243298868),(1139,1067476271821963420),(1140,136903694655657),(1141,3416405),(1142,999917328870744214),(1143,1040432131384615062),(1144,4464508415594027458580),(1145,4464526445387645911060),(1146,8892199939422498898056),(1147,1013431976647631002),(1148,8670969634171383210138),(1149,4464508415594027458596),(1150,1117024662003662994),(1151,869299193969549462),(1152,9187491980683735875782),(1153,3416445),(1154,1153058410180649129),(1155,1058466323385409690),(1156,1121500773102297238),(1157,869297544769233046),(1158,136903493492920),(1159,855787295844245658),(1160,9371950397727291392174),(1161,8707921653169563066538),(1162,17047126068),(1163,127008761372873),(1164,140754602877135),(1165,7121298999746992873632),(1166,127008761110697),(1167,1148524020133961878),(1168,8523224523902394065032),(1169,1121530462130856105),(1170,8080529691030267969683),(1171,1715922041469313092),(1172,72844901930781155104465056),(1173,28413151358217949832331284),(1174,1697908742471475270),(1175,15772475590),(1176,17181909173),(1177,15503999015),(1178,1148554810553671896),(1179,9003069580890380656821),(1180,8191327264457946112150),(1181,6789217066876279218312),(1182,1693419986250899511),(1183,15503581347),(1184,127008761307337),(1185,9445818456959444656288),(1186,8302007716803024961672),(1187,1153054009651175600),(1188,1153054009651191984),(1189,13423149159),(1190,15436677288),(1191,16107765928),(1192,1080990367426560146),(1193,126458199416918),(1194,121510263562434),(1195,1148544911525994665),(1196,127008761045155),(1197,8523265057399021838472),(1198,999920078253891738),(1199,9187514495933093601479),(1200,1121510669915046084),(1201,12618036868861905264713),(1202,1153054009718071465),(1203,70730351788226115544473747),(1204,2080986),(1205,1099002567986733239),(1206,140204444491998),(1207,139650997174418),(1208,140754602647727),(1209,17047380130),(1210,8080633286467893411994),(1211,77378373745326066475860128),(1212,12618036870511575359561),(1213,1004406083547447455),(1214,127006882062499),(1215,140754199945385),(1216,9187302805307043135638),(1217,8080624266071344644251),(1218,140202632241327),(1219,121508518387863),(1220,77077212341207866380173498),(1221,3088727),(1222,7600842277073078861864),(1223,1067454278904684692),(1224,140754200461505),(1225,128658297348243),(1226,995401083450245292),(1227,73753219599959565679304852),(1228,129758144553162),(1229,103915929772194),(1230,1121530462063894712),(1231,1098996520874180756),(1232,1067476271016558792),(1233,9002970478057132163219),(1234,1387141674337476649),(1235,1121506819476553878),(1236,121510733455532),(1237,9482495752530923241638),(1238,127007418859678),(1239,1540314091997560919),(1240,1711436585461579836),(1241,127007486189734),(1242,8523251547150365376681),(1243,17181909205),(1244,126458065264724),(1245,140202431144126),(1246,972891882211803305),(1247,140754200109225),(1248,15503999047),(1249,559607235438393309120177668259),(1250,7416419872882147115156),(1251,17047175293),(1252,74055377407511161772409019),(1253,1396146674501820463),(1254,129208120172745),(1255,3121495),(1256,140753663271088),(1257,9003002017000365564051),(1258,131955757621334),(1259,119861129748566),(1260,972891882211819689),(1261,131956832108628),(1262,905324691983769766),(1263,17047388244),(1264,129208120033446),(1265,1062978720179642575),(1266,131955623403604),(1267,1153054010724966576),(1268,1062978719844098255),(1269,72544220096955831746379939),(1270,71032583247640517277892755),(1271,7969898764534040232086),(1272,923343489412268188),(1273,8265136757100646998196),(1274,75264635128894884081377443),(1275,9408961008055680147657),(1276,1099007515789009059),(1277,73752592550290241397104787),(1278,8302025745497400500383),(1279,71032583247640519694049452),(1280,1004404981955256466),(1281,1080987070838218952),(1282,71032583247640519895376044),(1283,15704998013),(1284,8670879544034813395106),(1285,1085497266528444585),(1286,140202632241335),(1287,77078171666480240596082871),(1288,139649252049017),(1289,9408879910273146044591),(1290,127008827957394),(1291,8892393612350565425328),(1292,126458199482454),(1293,855784546662473897),(1294,96718677547955176495046704),(1295,1004421478052601992),(1296,963883581633183830),(1297,1062978718233125037),(1298,819754099503210553),(1299,102265856663610),(1300,119858042708058),(1301,136354877866025),(1302,1531277205526192205),(1303,8523364145386782736542),(1304,136354072313897),(1305,140754200461513),(1306,1148550411030372542),(1307,1585320401457315857),(1308,9445818447611582333096),(1309,1144032517013389438),(1310,139653412798505),(1311,1148540514955804839),(1312,968378385838825650),(1313,96718677547956825762471968),(1314,1693419986250801193),(1315,106390084249006641569701961),(1316,1040449724778561682),(1317,1062978719844098243),(1318,7822356347589263671432),(1319,6936804533563641110676),(1320,128657827389637),(1321,16644014121),(1322,1022418282630906004),(1323,11437373174605322559519),(1324,1693419986855043128),(1325,12618117935304666701894),(1326,67103463590368790980288686),(1327,68312057364085944201273480),(1328,1040455773165944904),(1329,1080983765457256489),(1330,254426609642326730393683722865885989214686525366779908),(1331,12544200349672429494291),(1332,15772475558),(1333,4949452701291341560526097938317365),(1334,12617996333166656397331),(1335,846834406221137767903053185045),(1336,1787975233433673746),(1337,76775017779790702137253977),(1338,72846451619429976125120682),(1339,9372063005311704744025),(1340,8892389113699948134556),(1341,1040455772025577647),(1342,11275305081),(1343,1099007515788984483),(1344,1099002568590680211),(1345,8080516175283046555797),(1346,16711852215),(1347,136905573867703),(1348,16711852216),(1349,13624737989),(1350,16107143289),(1351,12618009847264073916486),(1352,16711950529),(1353,12618117933655130808342),(1354,136355549724758),(1355,16644964476),(1356,9372063005311704694879),(1357,972888033719779497),(1358,16644915320),(1359,140202162643134),(1360,841876001768709347782824009796),(1361,9371954913422955495513),(1362,8265069193209423577184),(1363,15033409632),(1364,1099005316765728931),(1365,139654084739198),(1366,855786745484386458),(1367,475426406035729252407584194714),(1368,139649252048999),(1369,139653413142654),(1370,77380144799410672119652512),(1371,1035945575865442501),(1372,9003002018649834405909),(1373,8117553796212875288733),(1374,1008928924963709084),(1375,1144037465016729695),(1376,7084410014100092207259),(1377,15436415100),(1378,75264635128894884081377444),(1379,65289816507438525834215560),(1380,9003051563743092195491),(1381,131953878425658),(1382,1080970574069645385),(1383,8855310942778535420013),(1384,140754602696891),(1385,990912328102305951),(1386,140754200461537),(1387,116559507677268),(1388,1062978719843868847),(1389,1080970574069645353),(1390,139654621692030),(1391,1153058410180837545),(1392,1148531167496462499),(1393,136355146694762),(1394,8338788611661627687075),(1395,990912328840503455),(1396,1062978719843836079),(1397,8228225251256720482498),(1398,139653413404798),(1399,1917114),(1400,1693419986183954488),(1401,139654084493438),(1402,9003002020299101733012),(1403,120410684907682),(1404,8523413675636835025058),(1405,1121528812863496376),(1406,9408830389920309264546),(1407,9371765743541136859193),(1408,579413671530262612657850040474),(1409,16644522104),(1410,140754602959067),(1411,9408897926320587399322),(1412,1053953926456688786),(1413,1058470170803527855),(1414,7637816842660053696670),(1415,73752002137368698985676948),(1416,1121518367436062918),(1417,67405731997299143102152851),(1418,579423041886100376784526074018),(1419,67103500542399335240056991),(1420,9002929945110730014868),(1421,123709890977964),(1422,995400533492850834),(1423,8634062630276407222431),(1424,71032583252144118314819770),(1425,1008923972597653593),(1426,113812474093747),(1427,73752002137370348454559892),(1428,17047175294),(1429,140754602909911),(1430,71335294313361752112480407),(1431,8707921672961711890605),(1432,8302021235850794844358),(1433,1013431426891686082),(1434,7600896323567142273179),(1435,1013430327111753878),(1436,136352864993400),(1437,8117553796212875280533),(1438,71335294313378246397517979),(1439,106664910143639),(1440,1062978718501462174),(1441,134705007075522),(1442,15436054649),(1443,37222765409875244695836953944110825608),(1444,1035941175671111801),(1445,71335294254825952408486034),(1446,8855473096557598195870),(1447,544758907139085326925528465555),(1448,1035951073825439837),(1449,17115575191170419306506276129692844036),(1450,69823804938916539466498194),(1451,8707921672961846010012),(1452,8670983145520625238223),(1453,12483289146),(1454,1008922877246545978),(1455,1080987063388184661),(1456,67405695067783848804106410),(1457,8634085149369223168093),(1458,1058450378587398298),(1459,8523413682234777297042),(1460,67103463608376591883059347),(1461,1040455773703495846),(1462,8080529691030267969695),(1463,7010555477762724143267),(1464,77077691974570931257827475),(1465,1148554810351902895),(1466,16107765884),(1467,13423149180),(1468,1099002567986733237),(1469,1013432526403297454),(1470,1004423127856865454),(1471,11275305073),(1472,855786745148760218),(1473,7527140881267734954138),(1474,8707921672961711906989),(1475,8191327264457073377426),(1476,579412764798977389192006615194),(1477,4746633558828370686730265003573395),(1478,986399931912011934),(1479,66195773024908397774209179),(1480,66801232166983733471494298),(1481,9003002017000365523125),(1482,9003024538297238626500),(1483,9039967574837524127919),(1484,120410684539039),(1485,1117005968963780728),(1486,8191345281054673428652),(1487,542280003897311731716694786211),(1488,927846539149631651),(1489,140754602909903),(1490,579422437386238531228627591315),(1491,999919528095088794),(1492,4807512974987410561600737579991194),(1493,968384434159239314),(1494,71032472495102539003814066),(1495,927837192025522216),(1496,8892389109851255054537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1846902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ece11c84c51759 0x2da2502c9a91409 0x9141bd4bb5848e 0x77c005437b8b0a) (w 0x2da448382d50a7e 0x2ede22c8101048e 0x1cbc525c5831495 0x5fc1014bb986f6)) (q (w 0x2eee178822d03b2 0x1e8611c87a100ad 0x95a5dec0f909ed 0x2efe02b84c5024a) (w 0xfb44f48ae914b9 0x18640054bc18b06 0x1cd230cc24716d2 0x15a39ac7470a06))) (q (q (w 0xa6a5b4c3e5024a 0x18bc3f8429b87ca 0x2f1631787fa9787 0x2f1e2c183ed0e95) (w 0x2f262c289e91681 0x2eea5e5c06507e1 0xbbc5d64bbb8bb2 0x2e4e3078b92979b)) (q (w 0xb141f689a91575 0x114c5dc872f0bb2 0xb145114abb86f6 0x2a960078aa49447) (w 0x260e277898309e5 0x3e45dcc215059d 0xb4a3d8c6010f62 0xb145e44bcf848a)))) (q (q (q (w 0x1b0626986c097a3 0x15ca5cbc5fd172d 0x5ba220c50d0882 0xa0c1334bd383c2) (w 0x70e0ca81c297ab 0x2f5e42d84af1081 0xf425ecc74b1409 0x114c02d4bdb889a)) (q (w 0x2f76080806480b7 0x225efc1d90091 0x2ac02d40098132 0x19040f184f697c3) (w 0x2f8e05f803683c7 0x2b84007800b0e8d 0x17f412d4be5865a 0x1b5e31786d697cf))) (q (q (w 0x1fd25f4c543162d 0x1d3a5f5c8490c5e 0x18bc5ae474f88be 0x209a5f7c63d17db) (w 0x1b5c39e4bc39786 0x170c30282d48daf 0x4042df804897e3 0x3c36b45bf8c06)) (q (w 0x16c44c646d78016 0xdec031498d8016 0x3c35d4bf38656 0x2d8c43a46bb966a) (w 0x2e462728b9096c7 0x2fd641c84ab1091 0x13d24fdc60f13f5 0xb144f44bf789f2))))) (q (q (q (q (w 0x2f661f58bd897f3 0xfac5fc86e71159 0x2fee1238b908dcf 0x1a2c1958abb16e2) (w 0x2dc62728aac9577 0x257457a813d022d 0x2ffe20084f697fb 0x3dc00583dd00ad)) (q (w 0x4cc08a8b349803 0x2ed62308bb49807 0x1922602c32d00c2 0x103c4c146498642) (w 0x45c23f498380a6 0x3026115835c980f 0x302e19083230e65 0x2c9a468c3e511a1))) (q (q (w 0x3456742a7854e 0x5040764acf8016 0x7cc17e40ed826e 0xfac3a941f38416) (w 0x303631788be964f 0x1d2a507ca0f0c95 0x10042784c0f87d6 0x259e046896709ee)) (q (w 0x304658d87c509dd 0x4c1f3810309ed 0x1a458643e780d2 0x304e0508060961b) (w 0x305619083231735 0x26605a80991195 0x13da004c09b0011 0x1ee2465c4ef130e)))) (q (q (q (w 0x2122d3c8270b4e 0x59430486950b06 0xa6430689f9046e 0xa660af803882cb) (w 0x24c2287c50f0161 0x260c59346958cca 0x7dc0fc825e9263 0xec0328bda83ef)) (q (w 0x260e20785e084bf 0x116427781611621 0x2c9e2cd8828930f 0x2b1a5edc7070031) (w 0x1ada60bc78f0016 0x16743d7421d843a 0x1ebe2ce87a28d6f 0x1fea2d6c5ad0f75))) (q (q (w 0x16cc3dd4c198252 0x167460c4c1b9052 0x17ea3d1c1290f46 0x4841b24c1d880e) (w 0x103c60e4c1f824e 0x307460f851c983b 0x21b260fc231183b 0x20e23fdc7fb0c5e)) (q (w 0x18d45944c218c5e 0x2d6e5ad88048c6b 0x209a4a5c94b1831 0x30843f94c19872a) (w 0x308e265858a9843 0x17fc3be878307b1 0x309626e803f0c4a 0x2b2a613c8d70c69)))))) (q (q (q (q (q (w 0x2f146138acb8c5e 0x2cca5e2cc270eae 0x38c1ec83d706ce 0x196422389430ae6) (w 0x15ce4a9884486cf 0x135c1b3c3670c4d 0x19641b349438cb2 0x254e586864a86cf)) (q (w 0x136c599c2b70c4d 0x1d4626e8750984f 0x201a614c6510c41 0x257c25148078b56) (w 0xabc36d495f893a 0x20600f80809857 0xc3e18785e50c7d 0x149e29381490ab1))) (q (q (w 0x26e04d85050d49 0x1452216c42d0aad 0x80402245158562 0x13e1b4804e808b) (w 0x462082c1330209 0x182c4fb41198586 0x17962128aea8587 0x268a3f4c24b0fd1)) (q (w 0x195432449a38c1e 0xaee15d83068c93 0x25d2183c58506f9 0x115c365437d88a6) (w 0x25d63068ac48d97 0x274a228c4510979 0x8ec4fa49d388ae 0x27de590807e93eb)))) (q (q (q (w 0x1b3a562cb1304d9 0x14451146cf8976 0x2bae2898be09447 0x2c5a4c4c53d1311) (w 0x115c5a74b13828a 0x60623b8180962f 0x2b3a373c5410dcd 0x14142174acf801e)) (q (w 0xe662a28398885f 0x19e2039c53300e5 0x7844f545338b7a 0x27ae2c08ac88cf3) (w 0x962564c00f1699 0x9144e142598c1a 0x2c8611c8b889387 0x26a5a6c60516cd))) (q (q (w 0x1c415e409b894e 0x97e01a825e857b 0x18625a3c4d3168d 0x12b436e46198202) (w 0x10e51b8042895b 0x99c05b80b50061 0x2b6420187c68063 0x165436f82150b92)) (q (w 0x246432185470d12 0x1b76595857d0c8a 0x1f0a4fac60d13e9 0x91c5a647c3865e) (w 0xaf615e8182946f 0x1ef2001c60f0005 0xfc5a347bd894e 0x7600e8042968f))))) (q (q (q (q (w 0x20043178bc510fd 0x5441b14043978a 0x136422389d8969b 0x1fc44df87ae93b3) (w 0x2d6c28f864d072a 0x18bc3fa87f316ba 0x137449a47af9596 0x1ebc39b87430fe3)) (q (w 0x1ebc40181290086 0x343a347f38086 0x3c006870e8e8f 0x1ebc3ab4acb8016) (w 0x269a3d7c0430fe6 0x287c2a781430272 0x191209cc4dd007e 0x3c3a347f38c9a))) (q (q (w 0xc843f947478016 0x153c0a28b4c969f 0x2bea5a6c23113ce 0x1fea5b3c2b509ba) (w 0x26842f947af8f5e 0xacc5a649a18bf2 0x14b40944b4d8cb6 0x2ad25c4c0430f5e)) (q (w 0x2e245ad4ab589ae 0x10e02187af0a5a 0x63c01947af9606 0x295c0c6848b0067) (w 0x5920c7c8af0e16 0x105400e4a1b9436 0x105632d88e2803b 0x6b2471c62f1001)))) (q (q (q (w 0x2d6e0e681c9041e 0x19545d18c150c89 0x13743944b899112 0x1f6c39a83951596) (w 0x3c0068a21006a 0x150c00587170e8e 0x1cdc5d188d70a3e 0x184c3d78b730c9a)) (q (w 0xfb40f0806097c3 0xfc400a81e4982b 0x49430c8c2d982a 0x27cc3bd851d05a6) (w 0x3fc27884f70802 0x47c3d84c2f80ce 0x1d445764c3182b2 0x1a9404b8ab31862))) (q (q (w 0x1fb428182e30502 0xc6c55188151106 0x184c3d7883b10ca 0x1cca619cbe1015e) (w 0x27cc3d84c358c52 0x2e5c2ec82c513fe 0x1ec661a88770bfe 0x18046178be11866)) (q (w 0x2e5e30987af0bfe 0xc6c19283971561 0x17fc3008c2f10de 0x1ebc6178b970f62) (w 0x2f8430085ff0c26 0x48c04a8c2c872f 0x2ab427a830100a6 0x50c0a289f305aa))))))) (q (q (q (q (q (q (w 0x153c13a897b027e 0x17fc30987af072e 0x2fe21cbcbe10c02 0x21dc3d8c3eb177a) (w 0x17fc30987af0bfa 0x21221cbcbe1072e 0x4e45584b978c52 0x220c28183951052)) (q (w 0x21bc41d884b10ca 0x4e43984bbd8a3e 0x18a4436859b104e 0x4e65f08397177a) (w 0x1cd41ca87f11595 0x1c5c3a3800d1442 0x150c41287330016 0x19345d188d70a3e))) (q (q (w 0x4e430987af16e6 0x2a84004824c872f 0x1e6c3b786cd0d46 0x2a8c43285030d4a) (w 0x1d4455847319076 0xe544148559028e 0x7c1264559812e 0xc240c686ab0d42)) (q (w 0x19ec29186870322 0x18f42ea85590ba6 0x1cc437087070a4e 0x212c14086a50136) (w 0x2a8c3cd876f0e7e 0x20ec43282e30a06 0xa9436d8b268137 0x21bc40a809b0fda)))) (q (q (q (w 0x9362c184628137 0x4e404dc6290135 0x1b6c4134463872e 0x2afc4248395054a) (w 0x122c0c880328a47 0x1b545338a57031a 0xc2019c6cd0d5a 0x1b24457818f0002)) (q (w 0x1a1c3628435021a 0x149c187863f0bc6 0xcc370870d0aae 0xa0418684a7072a) (w 0x99c5a9848a8003 0x1ab436a8a57031a 0x1a7c03c40318502 0x26419f818f0292))) (q (q (w 0x14407c8ba905ae 0x18fc2f183070b86 0xc435c870d061e 0x1cf40ad858503c2) (w 0x13e4280826d00fe 0x17a418682810002 0x129c3cb876b0e76 0x2e841bd4031885e)) (q (w 0x93427c826d0e7a 0xc43f5823f0a46 0x20e44098abf0c62 0x2124441886310da) (w 0x4e430987af08c6 0xc61cb8915072e 0x8fc13b81ab04f9 0x2ab43b480948067))))) (q (q (q (q (w 0xde403cc24712f6 0x13e44b9869907da 0x1fac318800116ca 0x204c39d876b0f2e) (w 0x220c431886d1072 0x4e42f4809b1092 0x50c0a280330a3e 0xc413a854f027e)) (q (w 0x245430987af072e 0x22840324031872e 0x1faa04cc3eb049a 0x21242f485230002) (w 0x1cec40988631106 0x655f87970ed6 0x19407c858317f1 0x427c8ac509ea))) (q (q (w 0x18c41f588a112e6 0x118c441886d1072 0xe5c09c86130f5e 0x2454018806b00d2) (w 0x150c6174001872e 0x18042ff878f0063 0x43619587728137 0x27a409cc77b1305)) (q (w 0x44ed413f915a 0x1e44004817482b7 0x26c13b418f8fce 0x63c0868329054a) (w 0x119c017859710e2 0x1b3435186d508d2 0xb8c25385030c02 0x18042ff80308137)))) (q (q (q (w 0x21c40868ace8063 0x1c5a0c8c9b10c7a 0x1c1a0d5c867021a 0x140c17181910136) (w 0x43438a409b8062 0x4345104191901a 0x6ac0c8809b1086 0x1ebc553862b0062)) (q (w 0xc60ad80010c26 0x26e2ff85fd027d 0x18ac438859710cd 0xc600080310136) (w 0xc404dc6291555 0xc600087570002 0x171209fc32b17c9 0x13dc3bd8983058e))) (q (q (w 0xfac4508af715fa 0x22f20adc54102ba 0x6460ef8bf30b06 0xdfc0c78a871045) (w 0x1b34351846908ce 0x63e17184a70eca 0x6ae195832d159d 0x5c187c3ed14b9)) (q (w 0x150c07f8bb516ca 0x4045f8439780ce 0xe5c56781df0322 0x21c42e5815b0356) (w 0x63c383862b0c7a 0x217c4078b5f05c6 0x13742c5418f908a 0xcac19687148357)))))) (q (q (q (q (q (w 0x150c1878c04872f 0x165c0c7442f80ce 0x137424887e2831f 0xdfc004881f02ea) (w 0x1b34351846908ce 0xb8c2e7863d0e0e 0x202c5a88869094e 0x1d7c3c5884110b6)) (q (w 0x276c30987af031e 0x10ba004c0010062 0x2c1a018c0ff16ca 0x63e0c882470202) (w 0x1ccc0c8c32d0061 0x1d5a21ac15b031e 0x1d5a004c0010012 0x400484638136))) (q (q (w 0x2a02000c0010f26 0x8fc4c040099326 0x1d1c2a186468923 0x2dcc3268ba3027e) (w 0x150c19686468a03 0x156655681e48a47 0x78e2e48af703c5 0x1e3c298866b0591)) (q (w 0x1c5a164c381001e 0x174e0c7815d0062 0x131402b80f91641 0x28406d80948bc7) (w 0x17844c188d281b7 0x19ae1f284c48c7f 0x1b4234ac6950001 0x1824230824d0226)))) (q (q (q (w 0x183430987af0472 0x2b8401841138002 0x1d8a018c18f001a 0x44c00587170b2e) (w 0x63c0ad8031085e 0x44e30987af0d2a 0x1c6403180611869 0x1a7e12686958132)) (q (w 0x1ebc00082390c1a 0x2ec04a46c58c26 0x118430446d18142 0x1ebc11c860d0d8a) (w 0x2422362c0010c26 0x1afa063c327018e 0x2cb42fa82bf036a 0x8e412a8045012a))) (q (q (w 0xfac27b841f158a 0x1afe063800b0202 0x2142fa81b511c1 0x1afc024825b0b76) (w 0xab42c182390c1a 0x180c1f584f7083e 0x16ee063800b0202 0x2142e282bf1211)) (q (w 0x16ec4ba8a55008a 0x8e40058ac507d6 0x31e06382ad0b06 0x1a5406383251435) (w 0x184c3d782390c1a 0x1b42063c5830c06 0x1b1434f81010c06 0x1ebc000860d0472))))) (q (q (q (q (w 0x306443645bb8c26 0x21bc1ca88288d2b 0x7041e986950c52 0x70406d8b5a8383) (w 0x147c3ed85f513be 0x13e44aa80450872 0x2b145d98bb5059e 0x180c2dd83350016)) (q (w 0x40415686250b06 0x44c36280c70d3e 0x1ebc000860d0472 0xf943d040c78c26) (w 0x31c13a81df09ee 0x18345dd869f0202 0x44c30987af0472 0x31e36286030002))) (q (q (w 0x180c2df866b09ed 0x8e436840db8202 0x17d20e0c1010c06 0xb3c20f80450466) (w 0xcd40058ac5155a 0x1a7c0e080db0202 0x1b1430180c702ca 0x1ebc000860d0472)) (q (w 0x36c13a81130c26 0x8e430686c50d3e 0x31e00086130f5e 0x36e2c281e114e9) (w 0x1cd41ca87f10e1d 0x150c00587330e2e 0x235c1268ba30a3e 0x31c0c785010c9a)))) (q (q (q (w 0x8e4306811301b6 0x31e30987af0002 0x21f2089cb7f10f5 0x31c43b41658b5a) (w 0x93641f886c8383 0x1bb43c644398b2e 0x5cc00080c70872 0x21dc326897e8873)) (q (w 0x60008439018e 0x148c38b859d175d 0x7045b9864d1746 0x421c86130f5e) (w 0x31e5cb884a8003 0x148c51041c18002 0x10e65b9864d1746 0x10be018842f1441))) (q (q (w 0x40e084390ae5 0x13d2000c6130f5e 0x2b1a0e0c3eb15ee 0xd456582b509ba) (w 0x1e3c281800b072a 0xc40078aa50e8e 0x10d429185d30a3e 0xc64323815b031e)) (q (w 0x184c3d784630ca2 0x2b4221ac8770002 0x1ebc21a84398ca2 0x21b221ac0010c26) (w 0x16ee43785ad8c52 0x18341548c2908c5 0x1d0a154c001086a 0x196c482443596ce)))))))) (q (q (q (q (q (q (q (w 0x2d9c31488288b7f 0x2ac22e9c503072a 0x16fc2e9c5d30a4a 0x19ae1548001086a) (w 0x433585bf0d6d 0xd4c56b466b8552 0x430987af0cd6 0xe044ee84488cd7)) (q (w 0x176407f8ae90bf6 0x1ec44ff84f100aa 0x8c41598b4d183a 0x174c21a46958cb6) (w 0x19ac2fe85ff0d2a 0x1ebc00082a90b76 0x17fc34a86b70c26 0xaa42dd866b0bfa))) (q (q (w 0x2b5c30987af0002 0x19ac2fe85ff0d2a 0xaa430987af0b76 0x2b2a21ac8770002) (w 0x2a94281839516ce 0x148c38b87330a3e 0x14045a78ba30c8e 0x184c3d784350632)) (q (w 0xaa600082a90cb6 0x2d9c40c43958ae6 0x41ca88410b36 0xe413c40018552) (w 0x1a2413c42a9806e 0xe563148aec84f3 0xc0221ac2010c7d 0x58427745018402)))) (q (q (q (w 0x6122b9c4590936 0x7f40c245bb83fe 0xc941938ac8830b 0x19ae14082668ba7) (w 0x234ac807101d 0xa143cf469f9846 0xc943bb46b78502 0xdac39446bf847e)) (q (w 0x22c4278436b87aa 0xa9431346c589ee 0x1bb62658b328da3 0xf5c1ea84050899) (w 0x84c10b82cc8e1b 0x1c661228a7e8e2b 0x16b62d686290e85 0x2bb239dc4591621))) (q (q (w 0x6544ee45ad8b5a 0x2fc3c7833b044e 0x127415b8c2f0742 0x23a422c87450936) (w 0x2c23a1c601098e 0x3bc10980bf1506 0x89c61889dd134e 0x23a415b803f182e)) (q (w 0x14ec29f8601098e 0x118c2d6869f0e86 0x169c43640ef8002 0xfb45858b7c8b4f) (w 0x18a456145ad8b06 0xb4a077c0ef1566 0x3bc31a469f9772 0x1d0e2cd886c81df))))) (q (q (q (q (w 0x89c3a3c19b0395 0xa9413c8a408eaf 0xda13cc53b018a 0x3e427b895f07da) (w 0x241c012475f8a3a 0x2edc0808317062a 0x1d960d681ca8ec7 0x261c3a0865b183d)) (q (w 0x2dd43148af28eef 0x26742df87408f17 0x407782b30b7f 0x131c57d8c248f1b) (w 0x1ddc00080ef0566 0x1dde00080ef0566 0xb323c8c4cb0f95 0x1e443a047939336))) (q (q (w 0x1c40af87928f3f 0x89401f85150396 0x131c57d8ac9062a 0x1ddc29d853f0f3e) (w 0x3bc159878d0c02 0x18342df47778002 0x3bc00082b30eee 0x11643af89868b7f)) (q (w 0x2f0401d475f8002 0x43af85d70e76 0x1d7e22c87628e77 0x16143d883b51621) (w 0x11643af873b002a 0x16cc38743b58002 0xc54005473b8dca 0x1d7e29f853b176e)))) (q (q (q (w 0x1dca3b1c7190e75 0x1d8c39d800d062a 0x14ec29f85ad0ebe 0x422c878b076a) (w 0x2b0a1dac5bf01de 0x2d9c231409b8136 0x128a1dac0ef076a 0x21da231c03b006e)) (q (w 0xd5434f43b5876a 0x16b62d98bae8947 0x3bc3a087911295 0x1e8a2dfc001076a) (w 0x16fc26382dd0f96 0x3be00080ef076a 0x2caa16ec069185d 0x1ce29e80730c2e))) (q (q (w 0x1d021dac3190c8d 0x4077853d11ae 0x1cc3268b2a8b7f 0xf62039c00101de) (w 0x1e0c3be862501b2 0x131c24e86430c9a 0x3bc29e80730b7e 0xca000c00108b2)) (q (w 0x3fc03383270182 0x19c034830e8067 0x2ed45b2806080e7 0x15d206cc07301fe) (w 0x4dc0348ad30896 0x181c33c82d281df 0x2b4c2788b13182a 0x112e03980ff04da)))))) (q (q (q (q (q (w 0x1e740ec804505a5 0xe561ca85a0898f 0x1fc58d8045165d 0x2c6c4ff45a187da) (w 0x124434482768b7f 0x17e213bc23f0546 0x140416944918422 0x2c6c5ce467983ea)) (q (w 0x1d060ff81828e77 0x43afc659184d 0x13ca1cac94d072a 0x131416080450806) (w 0x13ce12389248583 0x162a3b1c52f01b1 0xe5404d800109ae 0xe7c5c68b308137))) (q (q (w 0x91403147778876 0x27fa3c5c69f0092 0x1e7419a8b1b0a5e 0x131c608478d95b2) (w 0xcd429780ff0896 0x25442c185c88897 0x1bdc19a88a1042a 0x85628683e513fa)) (q (w 0xcd2263c1f50091 0x237c04d44918922 0x26e000839509ae 0x8844a887771591) (w 0x88603880571386 0xb3416a81f9171d 0x1dca1cac245173e 0x1dcc5644777864a)))) (q (q (q (w 0x2eb42808b2e8ee7 0x2d641f5850d1636 0x17f41df80f90ee6 0xcc30686010bfe) (w 0x1d4a019c0010136 0x174c5ac83eb0a1a 0x26c2ff85fd0066 0x14344ff40338002)) (q (w 0x19b44a845d380aa 0x3e45d685a10a02 0x18042fe83bf176a 0x1a7a2d0c5ff0ba6) (w 0x178410087530a66 0x168422587738f1a 0x17f400080330ba6 0x26c30686010bfe))) (q (q (w 0x112e21083ce8067 0x17fc27884f71686 0xce01988768b43 0x3e427685010b81) (w 0x1dca3c6c2cd05aa 0x1ddc0ef878d042a 0x183430085ff0bfa 0x856297852b1592)) (q (w 0x21da151c2a30d7d 0x26c0008033042a 0x8563c782768067 0x2534000875f0065) (w 0x4019894304ef 0x253415182148ebf 0x43af852b0a5e 0x85426b86d0842b))))) (q (q (q (q (w 0x85600080330cb2 0x38c55a8b711635 0x111c313869b0922 0x14bc10a827709ae) (w 0xcc32c875f0a56 0x2a4404d86010002 0x174c5e640e38002 0x88210ac6010bfe)) (q (w 0xb3407f80f90bb6 0x17f41df8bb5042a 0xefa10ac2ef0c02 0xca110c0ff0282) (w 0x14a4261827706ce 0x15e2019c00101c6 0xc540128157083a 0x2c6c17781d5059a))) (q (q (w 0x18042b981610a1a 0x14a42ff849d0442 0x1e3c18a8214804b 0x943a288bb0882) (w 0x127411080330cba 0x38c29484c31202 0x26c30685ff0002 0x10c2948bc4804b)) (q (w 0x960008613004a 0x2b52019c59b0e2d 0x14b44b640438c9e 0x601280010137) (w 0x961d980390b21 0x1c3a01ec3b3007a 0x16042bf80170b56 0x55e0cc858e81c7)))) (q (q (q (w 0xec01a877f07a5 0x58613684ef162a 0x75601d803507a5 0x16545aa816716d9) (w 0x59c5b689ac842b 0xba4110c58f0346 0xa8e1d1876c84ef 0x38c01d877f12c1)) (q (w 0x180c13684ef162a 0x42be85810afe 0xc6e61a831a86cf 0xba21dfc3b316a9) (w 0x1db40008a37042a 0x13ba10acbb50002 0x8541d9836d08be 0xe8c51b8276842b))) (q (q (w 0x410a82778b1a 0x3c1df4215976a 0x2ed400080d90096 0x85610a813910ee) (w 0x3c006803b16a9 0xefe5da80d90096 0x2ed400082770429 0x1df43c181d4842b)) (q (w 0x180c2bf858101c6 0x45da821501c7 0x85613082e883ab 0x253a13bc2130b1d) (w 0x9b4032858f0332 0x13ba20ec00103aa 0x1ac034845f171a 0x278a20ec1d5083a))))))) (q (q (q (q (q (q (w 0x420e88770272 0x59c2c7441d83aa 0x4384841c8883 0x10760ea806b00d2) (w 0x15fc2c08bb500c9 0x75600081d5083a 0x10762bf858108c5 0x2c42261ca490b19)) (q (w 0x34231450d8762 0x3640258573801e 0x23622cdcbb508b2 0x38c00046278472) (w 0x19761d688a281c7 0x457b82e90efa 0xe9c4b046d181c6 0xdec2314745929e))) (q (q (w 0x42cd813900fe 0x75443b8459176a 0x40ea84590a1a 0x14362c6800083ab) (w 0x17d210ac21509dd 0x1474107840f080e 0x297427b80f90b1e 0x117c10a850d06da)) (q (w 0x166e5da800105d2 0x42cd82450441 0x1c7c315873c8b37 0x21da38fc57f0b02) (w 0x16341d6806506f6 0x2ed4000871f0b36 0x1a7c30c41d583aa 0x14741748125048e)))) (q (q (q (w 0x13dc4f9840107da 0x166e000862709e2 0x166a39ec6890b1d 0x3fc039806108c2) (w 0x13dc1b68a368b37 0x3fc000862705ba 0x117c23082e885bb 0x1cf42c682dd0ebf)) (q (w 0x1cf216ec1d50002 0x75400082dd062e 0x1dce3138c2e85bb 0x187c2c684dd0765) (w 0x19943b985ff08b2 0x54000873d062e 0xb760ea82dd048a 0x3441585bb0095))) (q (q (w 0x91400086270ee6 0x1c065ff87008b77 0x15f407183670202 0x38e00082dd0c06) (w 0x2bdc27b81010da1 0x38c00087c101c6 0xd9e210897c85bb 0x1a419a81a50b1d)) (q (w 0xb7400080e300d6 0x6643a241a583aa 0x1df43c180010b1e 0x2282368c2dd01c6) (w 0xad436d474587d6 0x163c0cc894f056b 0x69436880010bfe 0x25844a741a585ba))))) (q (q (q (q (w 0xb7619a8593033e 0x14740f281270091 0x10043b9c77b0da3 0x194080826d09ee) (w 0x180c2bf85810afa 0x4071806b034a 0x1cf418b859a81c7 0x2bdc3d841a58002)) (q (w 0x38c0ea8877034a 0x122c357818c834b 0x2afc3f587d51026 0x1dde314859b9092) (w 0x1e0e43184a71091 0x1dde4ef87770c52 0x1adc281873117b5 0x20543eb87ed1106))) (q (q (w 0x11643bb883b10ca 0xb4c18b85bb05ae 0x2e840c381990b96 0xe442e180f90e7a) (w 0x78418387450b1e 0x75418180db125e 0x69412280e30002 0x38e02989f081b7)) (q (w 0x21da0d2c7831071 0x1c0413640db81b6 0xf7436841d58202 0x75427b877b00d6) (w 0x15f438f810104da 0x406d86030b02 0x16ee193876281b7 0x1cf41df85011759)))) (q (q (q (w 0x1a922ddc23f0b76 0x204c41382810952 0x12a642488390fd6 0x173c0c6889b0031) (w 0x18a443e88150fda 0x61c0d489a70952 0xa0410e44a9815e 0x1fac3dc881302ee)) (q (w 0x18a40b246a590f6 0x269c352c6a502cb 0x2bc25485910766 0x13e404b860905ae) (w 0x50409b824717be 0x18458986190606 0x16ec03380730ec6 0x174c31385bf00a2))) (q (q (w 0x12a600080db0ebe 0x2ed417483ed0ea5 0x132c38245bb8e7a 0x1d8c0a083170952) (w 0x43af85d30b76 0x7fc41544a981b6 0x1a921dfc0d9077e 0xb5c0fe816f0332)) (q (w 0xc9c18b80ff05a6 0x2bc1df83030e7a 0x42df86271552 0x12a40f0824501b6) (w 0x3bc28780e6877f 0x401e802d09b6 0x872016c1370282 0x1ee43ea881302ee)))))) (q (q (q (q (q (w 0x9fc4d3816510f6 0x4401684d70c4a 0x4dc0a08303002a 0x1312016c0010e7a) (w 0xb5c01682c10536 0x1cf418b80ff05a6 0x9141df85ff08b2 0x36c254837b03c2)) (q (w 0x6744a7402d8002 0xb6016887681df 0xeca0b2c15f0b1d 0x170a0bbc61f09ae) (w 0x5da10ec1d90bb2 0x16fc39d85ff08b2 0x5de32c892f043a 0x19640fc80450be5))) (q (q (w 0x75410a82e90e76 0xb43af80db02ee 0x180430f429b8002 0x74439e8569059a) (w 0x196403382230bf2 0x29741b6850c8583 0x1cec10a829b0582 0x5dc3af81d505d2)) (q (w 0x85606d8001005a 0x3fc36285ff15a9 0x85400a893f001a 0x4016865902ee) (w 0x2c6c277402d81b6 0x1d141f58c0f15ee 0xb606d802d10ee 0x4016857d10ed)))) (q (q (q (w 0x36e0f28048805b 0x40bbc4250b19 0x15743394215805a 0x15842b2861e8537) (w 0xefe107858e8583 0x14bc5bd800b05d1 0x13cc1f6803a8953 0x21dc26dc1df0b92)) (q (w 0x14bc2c6873d0952 0x143e0008215005a 0x1e22acc55905a9 0x203cc143028a) (w 0xe8c459455d8eda 0x199430086210aba 0x1a644f982cf0002 0x51403c82e907da))) (q (q (w 0x4313802d01fe 0x29222aec8770a1e 0x153c2c6873d176e 0xb400088770aba) (w 0x153a287c50f042a 0x10d43c544c38986 0x77c2e484ed07da 0x59441544358096)) (q (w 0x5940a2822082cb 0xb4000850f048a 0x1d7c0004165842a 0x1cf416a450f82ca) (w 0xb522aec00d03b6 0x143c2ae81450882 0x40b2860709d6 0x26b20b2c215005a))))) (q (q (q (q (w 0x1faa10ac73d09b6 0x166c186c813061a 0x273c00c44eb8c52 0x20543eb88830916) (w 0x25ec11f84eb1096 0x207427c89f30b96 0xfb41d186990b82 0x14bc29f807905d2)) (q (w 0x29e40c380f9042a 0x24bc10e858f0722 0x147c3af862710ee 0x4016816502ee) (w 0x5145b2887680f3 0x1e449f800d01fe 0x1e6016800102ee 0x9dc27984c31522))) (q (q (w 0xb40bb873d0dbe 0x113c20841658002 0x1e5401e838b0a52 0x176c0c282b30396) (w 0xb3427284ed05de 0x91441581a305aa 0x1e43138165002a 0x9dc27983bf0b1a)) (q (w 0xb40bb873d0dbe 0x181c5b0403d8002 0x1b7c39e8277007a 0xf6016800102ee) (w 0x61627683e11705 0xdec29584db0951 0x4295873d0b1a 0xcec21a800c842b)))) (q (q (q (w 0x153c1d78493176e 0x8540bb873d0b1a 0xace000802d007a 0x8541bc87450a9d) (w 0xacc22f846108b2 0xad201ec02d007a 0xdd420582ef1392 0x1e40a286990746)) (q (w 0xfb4016803d0002 0x12b4414421590ee 0xace425886510fa 0xace159862916e9) (w 0x62614f818912d5 0x20e442481a51255 0x212c551892a856b 0xe4415a86291076))) (q (q (w 0x13e44aa840712c2 0x2f3404b83e50d32 0x8540308247012a 0x2d9429781430a3e) (w 0x1e40a280ff10ee 0x856016803d0a7e 0xdb434c84f90565 0x85428683910766)) (q (w 0x14fc29780690a3e 0x2d945cc802d007a 0xf407f814510ee 0x24fc006403d805a) (w 0xb40bb8165042b 0x5457c41658002 0x18412385588567 0x2d9c1d942b580ce))))))))) (q (q (q (q (q (q (q (q (w 0x91416a81670b22 0x6241598177056a 0x14fc07f8145169a 0x594033802d0a5e) (w 0xace0008079007a 0x6241598b6515f1 0x2d340a280ff00ce 0x401e80790a7e)) (q (w 0x59601681650a5e 0x196c0b285ff1321 0x1bda01ec079007a 0xf5c1e7803505f6) (w 0xfc415780e280f3 0x26b408086f70d3e 0x135c31280790076 0x15f42c0857f0c0a))) (q (q (w 0x17f4160829b0a56 0x1e6000802d007a 0x18c0b2c21309e5 0x164a0c4c9ad0b26) (w 0x6260c4829b8d12 0x14a429580790766 0xf42c0857f005a 0x255416e40798002)) (q (w 0x1940808ac50ab2 0xb40c4806b083e 0x15f42c0857f0c0a 0x1892157c001007a) (w 0x153c1d484931166 0xb403c82af084a 0x1e6000803d0bfa 0x1e2157c3350ab1)))) (q (q (q (w 0x1dec06d42b39522 0x15640d489050692 0x10940808ac50b26 0xb42a7827506f2) (w 0x16042bf86050bfa 0x1e4000803d0afa 0x128c31240db8566 0x124c51781010c3e)) (q (w 0x36c29d81890076 0x15fc30285fd005a 0x1e4000803d0b02 0xaa4080855881b7) (w 0x36c189829f04ba 0x16042bf860500f2 0x1e6000803d0afa 0xf42fe865915a9))) (q (q (w 0x15fc4b740db80f2 0x27cc5d241898b02 0x94c312425d81c6 0x94e24c8493012a) (w 0x94c2c9868902c9 0x1ac13a869f04ba 0xb40c48101055e 0x15fc30286030bfa)) (q (w 0x401e857d0b02 0x196c4c8418981b6 0x1e401e85fd0312 0x94e02285f48313) (w 0x1dec0cf82331602 0x40456285930ab2 0x9d41bc8425083e 0x181401682790a9e))))) (q (q (q (q (w 0xf42be85810afe 0x36c0c480790002 0x17f403c8189082a 0x51415a4079807a) (w 0x16042be807901fe 0x4016803d0afe 0x163201ec09b005b 0x1cf43254079875a)) (q (w 0x113206dc2e900f2 0x5844aa83d3080e 0xd403285ab0e1e 0x15fc2be80170076) (w 0xb400080db0c06 0x1c244a740db807a 0x42c0858f0332 0xf743b940db81b6))) (q (q (w 0x9b400584f707d6 0x261400884610202 0xb44c280db005a 0x13741b540db807a) (w 0x3c174803b006a 0x626151806282c3 0x36c2a0800102c2 0x2b345654161805a)) (q (w 0x163a13cc00f04eb 0x9e4031857f01de 0x36c0b085410002 0x2b8411040ef805a) (w 0xeca0b0c581048a 0x9742c985fd1856 0x63c279821304ee 0x404005869f0656)))) (q (q (q (w 0x5840778013048e 0x150429e803d0002 0x1cca01ec02d01b6 0xb206dc7130c56) (w 0x26b201ec03d0872 0xf43268b731746 0x192a01ec02d0002 0xf42a180ef865a)) (q (w 0xecc2c6402d805a 0x88626a8ade807b 0x17e545805f0b91 0x9e631780190f7d) (w 0xa7e3a789fb00c5 0x1202110c60b0441 0x1e62151c4531676 0x193428b89b70c9a))) (q (q (w 0x10c400c42a9936e 0x4740908480855f 0x3c01a411d82b2 0x160c5ee41218016) (w 0x15041f58bd909ee 0x182c2c581728567 0x114c159417389a2 0xad601d870c8567)) (q (w 0xaa44db864d02e5 0x64140843082e7 0x150c007428185c6 0xcbc32542a98a82) (w 0x200c16c87d48583 0x2f2a16cc8130f72 0xb763638b8d06ce 0x2aa2157c2e3055d)))))) (q (q (q (q (q (w 0x15fc2f24313848a 0x1934310433b8b26 0xe2e2bf83b286cf 0x13dc1d6c36d0ed9) (w 0x101e325813d0d8a 0x2c6417881f105a5 0x25c44d644158472 0x52e0a5833e8863)) (q (w 0x10c221ac8b31511 0x10d43268ba30a46 0xcec39e443982e6 0x19142a18333042e) (w 0x193449a8ba30c86 0x11c3058439086a 0x297219dca8502e6 0xf221ac57f00f2))) (q (q (w 0xaa418744398a82 0x63c12382b305d2 0x114c464857d0e32 0xfca187c1730c16) (w 0x232c1f886c500a6 0x128e31787ee889f 0x12a63f586b705b1 0x4045c8849508f9)) (q (w 0x19044d68189048e 0x134430f85410a86 0x182c0b983130676 0xf3a261c30f08a6) (w 0x97c22684db8746 0x97e229847d0a22 0x97c1c280350569 0xad622981d504bf)))) (q (q (q (w 0x26cc506858b0351 0xc3c2618985056a 0x193c16184530626 0xcec26881730c3e) (w 0xb6c3ec42b58c16 0x200c18282d8861f 0x281c43d88130fd6 0x243413f8c2b0b16)) (q (w 0x2434152860b09a2 0xb660b4858e854b 0xb0c15a80470549 0x1d8434440478676) (w 0x12041e283410c96 0xe4044808f0906 0x163c1d183a702d2 0x11c2be88c90b1a))) (q (q (w 0xcec268817308a6 0x199c21840478c16 0x23e2a085430a5a 0x5a643985b51041) (w 0x92047c047011d 0x181412381d10552 0x14442728b911706 0xc642a081611352)) (q (w 0x13d408c835c804b 0x15fc1308609077e 0x16bc565411980c6 0x37c05181190d16) (w 0x150457a847d01c2 0x38602384530a86 0x9dc20882ef0599 0x180421c82a904c2))))) (q (q (q (q (w 0x5842ed80e10bfa 0xc642968a030a82 0xb42012c08f004a 0x744111844904a6) (w 0x23e4d4851109ca 0x2a72070c62b10fd 0x173443f41198f4e 0x177408c417390e6)) (q (w 0x2bd405180630afe 0x38c22485f48233 0xb5416680f90a02 0x17f43008277077e) (w 0x19040478b930232 0x9421889ad0caa 0x15042a1852d02c2 0x12fa012c04708a6))) (q (q (w 0x54448d408f808e 0x2b2c2d78b9a8233 0x986012808e84a7 0xa963e085810df9) (w 0x13bc13680ff04a6 0x11c229850b11ee 0x94e0128261130a 0x131a03cc57f00f1)) (q (w 0x6a411685f50402 0x13dc20d84210b26 0x2ce2130c0650202 0x163c0cc82b58f4e) (w 0x114c4d482610b02 0x9b41524261935a 0x26b403c826109de 0x2834129864b065a)))) (q (q (q (w 0x11c2298025130a 0xe245458434804b 0x4041be4253930a 0x26b43b681b100c6) (w 0x150c10a88930b1a 0x9454582530a82 0x2fec031402588a6 0x197400741b18656)) (q (w 0x150c36f42158afe 0xcb436f42538a82 0x63c1298bd90c96 0x21fa012c0250afa) (w 0xe2c2c94261940e 0xa2a168c19d0b1e 0x15b2145c6a1140e 0xb4415a433b8caa))) (q (q (w 0x150c2a089ad056b 0xc84333438b808e 0x1cf21dfc64b0c86 0x13c45fe813d0bfa) (w 0x1604030441188a6 0x6dc10144318afe 0x2bba0dbc22b06ba 0x17f43e04435804a)) (q (w 0x114c2778bfd0822 0x10e65038a8c8823 0x101a261c04704c2 0x1044325440780d2) (w 0x199c19186de898f 0x11c4d48c0f077e 0x1346321864b0afa 0xf2275c64b0822))))))) (q (q (q (q (q (q (w 0x27dc1c484eb0dce 0x94229838b0c96 0x2782012c4350afa 0x192c09e83b30d12) (w 0x14b447b88ad00fe 0x114c21a80250a16 0x113c57089ba804b 0x2341d883af0076)) (q (w 0x114c59b88f70d9e 0x14f4047438b8a7a 0xe2e26180250716 0x126a21ac0fd0d89) (w 0x23344d683b10982 0x9429e8453130a 0x13bc54584108937 0x944dd853d08a6))) (q (q (w 0x11b40b644118936 0x1b142278093093a 0x14f42298595075e 0x5b64dd86890a26) (w 0xec44a980cb05b9 0x267a065c53d00d6 0x15fc20e86c5010e 0x114c065816d0bfa)) (q (w 0xe3c2888b2b0caa 0x126c1c589bb0822 0x114c20380250a7a 0x26b20b6c0250a7a) (w 0x14f44c28bd9119a 0x504603438b8afa 0x142c59b88f70976 0x27dc229838909d6)))) (q (q (q (w 0x9429e864b0716 0x7bc2fa438f82da 0xb1422485c3075f 0x131c28989a90a22) (w 0x192c1c589f70712 0x114c37386530a7a 0x5b436e838f0afa 0x18ac53e4025804a)) (q (w 0xe26023888882db 0x340ed8ae10599 0x7fc2fa438b848a 0x207a1c7c22d039a) (w 0x1e9401285990b5e 0x36a012c025008e 0x7e402440db801a 0x13dc20d85f503de))) (q (q (w 0x7320fcc10103aa 0x1712208c22d02fe 0x16643fd43af875e 0xfac45082b28937) (w 0x3cc1628b3c8567 0x1fc27784f107ca 0x87610e8a048983 0x18a261c1911735)) (q (w 0x612263c6f70716 0x15fc2ca83750426 0x61622983850746 0x289413b85fd14d5) (w 0x14340b687ce8a1b 0xb5c1aa89ab038a 0x13cc34f8213041a 0x20ac03182470202))))) (q (q (q (q (w 0x114c02a8387057a 0xbbc263416d8cce 0x199c0c2816d07e2 0x150401280470c8a) (w 0x64a0b6c32b0a86 0xd64361418588a6 0x134c23f419386aa 0x22221aac0a3057b)) (q (w 0x18a0b6c04702da 0x1824263c57f0b02 0x183c1c389fb1112 0x11c22980250472) (w 0xb340e885e28a1b 0x8e428684c50716 0x150c2a0832b02da 0x74600683f682db))) (q (q (w 0x5b4286c2a90016 0x920b6c5430a82 0x27ac444450f830a 0x60403184810786) (w 0x11c229850f070a 0x9228bc16d004a 0x145e28b852393a6 0x2224294c5fd12b1)) (q (w 0x13d41f0852f80c6 0x156622980531402 0x18a2aec3a306e9 0x15a62ae856192b2) (w 0xfc22cdc5fd08a6 0x1504012859b075a 0x5b428b85591112 0xe1429743ad808e)))) (q (q (q (w 0x145c0128047075a 0x145e2ab8862875b 0x14be012845306a9 0x16a443c4559875a) (w 0x3dc0468b470b6b 0xeb42ac8181092a 0x5b42a18025008e 0xfec1fa855682db)) (q (w 0xfd61b687da875b 0x150c2a0816d0a19 0xfee4de85b482db 0xfea286c4c70ab9) (w 0x131c4ac43fb89a6 0xfec1c280631112 0x14442268025008e 0x7421fdc16d0a82))) (q (q (w 0x150c2a083fb0552 0x2c0d88aee87f7 0xfec008844d8026 0x5b60b685410a86) (w 0x13944d48b810361 0x131e11c8b9087f7 0x2a72272c4c50715 0x920b6c04702da)) (q (w 0x114c3604559912a 0x23e0b6808e8b77 0x2ab22e9c5a910e1 0x40a2f1c32d01fe) (w 0xf8602983e100c2 0x15c5e580f3001d 0x27ba1f0c8a507c2 0x4f432545e58562)))))) (q (q (q (q (q (w 0x13c402981030c33 0x1886047845302da 0x5431082a507e1 0x614277808f07c2) (w 0x11c22984f1077e 0x30021f0c02502da 0xefc27783e101fa 0x11c229816d09e2)) (q (w 0xaf423983ce87c3 0x114c0c284ef0efe 0x13bc03483f10746 0x5b41f08055004a) (w 0x1f0459a447388a6 0xefc1f0805108e6 0x13c4277808f008e 0x5b40c285fd08a6))) (q (q (w 0x6160238889004a 0x16d41f0c22b0a29 0x1d54124866702c6 0x2c74304855d0c8e) (w 0x11c22986c70862 0x940b6808f1352 0x120a0b1c18509ce 0x114c0b1808709a6)) (q (w 0x17942da4163804a 0x2c7409986470cce 0xfcc0b680470d8e 0x58c2368513011e) (w 0x114c012818509ce 0x4cc07e87088267 0x11c1df81630bfa 0x97a099c02502da)))) (q (q (q (w 0x945e583e709a6 0x23c0c285110a26 0x5b4229813309ee 0xfc421089ea82c7) (w 0x1bd41014249802a 0x16d41a783491366 0x190c32584210cce 0x79c0b1801307e2)) (q (w 0x176c28889a90492 0x11c0c283bf011e 0x4cc27b877f004a 0x2f2a0b1c16d08a6) (w 0x1dfc012851109b6 0x5b4229813309ee 0x79e0c2816308da 0x54101c5a107e1))) (q (q (w 0x1dfc012851103ce 0x5b4229813309ee 0x79e0c2816308da 0x11b40f380130405) (w 0x4cc27b877f02c6 0x14440b6802508a6 0xdb43624133830a 0x4cc44441638842)) (q (w 0x23c5814133808e 0x4ce0238133030b 0x163415285fd13a5 0x4cc2af8421004a) (w 0x2224229816d09de 0xd442b741e7808e 0x192c3218333069a 0x11ac0c08453080e))))) (q (q (q (q (w 0x23c0b685b5077e 0x11c012813303ce 0x22240b68047141e 0x4ce0238185008e) (w 0x8f412d41858ab2 0x190c15282f5069a 0x192c2af8b1f0666 0xa9c0d441e789de)) (q (w 0x24c00889531366 0x183c01286c7166a 0x182101c45309ee 0x80c07e84310a9a) (w 0x80e307845309ee 0xf5c1a281b90351 0x192c4a989b31612 0x139c2af824902c6))) (q (q (w 0x144c23582030efe 0xe14307845303ce 0x941c383bf0302 0x22240238a0f008e) (w 0x6140b6808f0266 0xf7436f408f808e 0xf42099c52d130a 0x10ec1d3857501ba)) (q (w 0x261410a813307e2 0x11fc5ca85fd09de 0x94266850b08a6 0x222429688f701fe) (w 0x45a099c08f008e 0x11fc099816d8c32 0x142c01288f7099a 0x4ce229808f0a5a)))) (q (q (q (w 0x14d42fe87c11111 0x10842ba83d701ba 0x13bc099855f0876 0x23c285852d099a) (w 0x23e012804708a6 0x5c4f0859f0e2d 0xaa41c0800b0076 0x11c0c780310d16)) (q (w 0x5e2a18541011e 0x2241f682d900c5 0x114c57a88c91676 0x230a06ec08f0afa) (w 0x15c0ee8b4103fe 0x2ac1f683e505d2 0x134c1aa847f0b36 0x150406e857d08a6))) (q (q (w 0x15f412980170a86 0x5e1c48025011e 0x1d4c2f083ed1695 0x1f4a06ec05300a2) (w 0xe22099c7e9111a 0x5c04783410afa 0xc41fb8b9a802f 0xefc03f88ad01fe)) (q (w 0x5c2788047011e 0x13ac444418588a6 0x5c023808f030a 0x61407e89ec830b) (w 0x13c40478047077e 0x40a0c2c453002e 0x1b1a0f3c067031e 0xe22101c06907d6)))))))) (q (q (q (q (q (q (w 0x5c0c2808f09a2 0xacc0c8800a802f 0x9260228996830b 0x94e2be856104a5) (w 0x23c00b83851112 0xd0212fc047004a 0x2b9c39e42d98b0a 0x1344325857d115a)) (q (w 0xba6444808f08a6 0x163212fc04704be 0xd0404484810786 0x94229857d1192) (w 0x5c02388890113 0x170a1a0c08f04be 0xc3c3f5434584ee 0x1bbc35088af04d2))) (q (q (w 0x16c43da430f8de2 0x8640ce8b030b52 0xd142f081fb03ea 0xd042fe88890e7a) (w 0x15042a1800b031e 0x5c1c3808f008e 0x11c174825f004a 0x8040ff89a2802f)) (q (w 0x18c2c280dc83eb 0x2e6a06ec06703ce 0x374023861903a2 0x114c28588ad00fe) (w 0x23c00b852d11ee 0x192c39e888880ff 0x21c07e85350bfa 0x23dc45684cd00fe)))) (q (q (q (w 0x14b42858047004a 0x5e0478453002e 0x2a7403fc5990499 0x19a2047c047010f) (w 0x23a06ec3d5007e 0x9422984ed0ad2 0x1a7a047c50f0bfa 0x1804055808f155e)) (q (w 0x114c15e832b0a1e 0x68c0c4408f804a 0x37207ec5fd0b1e 0x134c23f8b3b07ea) (w 0x1c410c40dd88a6 0x37401241c5838a 0x3f40478b030a7a 0xcec02380250a1e))) (q (q (w 0x1434043408f802e 0x11c229832b07f6 0x21e04784e3004a 0x23e5a382b901d1) (w 0x376150803f0ead 0xf52043c08715dd 0x3f6090803b09a6 0x9404382a9001a)) (q (w 0x1b0a043c5430a82 0x6542fa82b9079a 0x2af41ca82230342 0x3e40ed85010602) (w 0x14f4023832b0716 0x134c00b85430a82 0xfc15c4195804a 0x1dc40e8c0e90316))))) (q (q (q (q (w 0x28ac3db41db89a6 0x76c06e81e78cd2 0x28041518529022a 0x14f426981950302) (w 0x18c00b8a51008e 0x21c24a8025070a 0x86206ec0170676 0x76a08ac32f0342)) (q (w 0x73c08a833b157a 0x144c4d484770446 0x5c29e806301ba 0x940438385008e) (w 0x16644d68716810f 0x21c0cac68b01bb 0x21e2a18541008e 0x145a0d0c32b098d))) (q (q (w 0x76e37c8671140e 0x9360ed861504c1 0x9212fc559010d 0xf340c542a18b76) (w 0x4542fa8abd0ee2 0x5f40e78249161e 0xa8428989a90446 0x18c11d84e50302)) (q (w 0x150c2a0853d002e 0xe1c1c280870c1e 0x1c5a043c02504be 0x3401d85990b26) (w 0xe14043868b0702 0x1504012804704be 0x17dc07140878a86 0xb3c1f884430806)))) (q (q (q (w 0x40437b82470656 0x4560098017004a 0x11320e7c52f010d 0x73c00885410a86) (w 0xa4430a41cf810e 0x97e29180868477 0xf1415c8a7b03cd 0xa860c580e9168e)) (q (w 0x2af412f85fd08e2 0x29442298b3b008e 0x125407b8115011a 0x21c0058025039e) (w 0x2c19d85410a86 0x5c2a08543010e 0x17d40ff81c6822b 0xa2c214819d007e))) (q (q (w 0x88c30a86f103b6 0x97e01f81c683b7 0xf042fa428b833a 0x674145859303fe) (w 0x1eac0ed42e98446 0x76e1748b030522 0xa82148c59917ad 0x114c0ed858700ba)) (q (w 0x9429e851f008e 0x11d423b846b09f2 0x4c0d889a9039e 0x442a085430016) (w 0x144c55e8017010e 0x21c005833b022a 0x17600b85410a86 0x10a412687ab1539)))))) (q (q (q (q (q (w 0x92400185f504fe 0x26a40d0871b0446 0x134c360811d09f2 0x2c29e851f08a6) (w 0x73c1c385410a86 0x183c0238017004a 0x21c02e80a7047a 0x88c0fa8a168007)) (q (w 0x1bdc15180f700ae 0x4563078387092a 0x88c12486550be5 0x29c08a89a90006) (w 0x294402e860f047a 0x150c043800b039e 0xe01280170a82 0x192c19581170579))) (q (q (w 0x19c012845309e2 0x1fa4157405d8006 0x1f4c43f81731022 0x4560018984810f) (w 0x79c08ec4d31535 0x144c08181630eda 0x114c08a86c707e2 0x17428880670006)) (q (w 0x40e023802500d6 0x23e0ac84d3011d 0x4c4b386c5022e 0x144c08a82c10206) (w 0x1ac033864900ba 0x5c001802508a6 0x10f4225405d808e 0x48422188b88207)))) (q (q (q (w 0x40c00683f10076 0x13c413680ff171a 0x36a08ac45309de 0x19a404340db801e) (w 0x25c06680e8810f 0xe9c04384bd0572 0x10f41ec83cf007e 0x114c269815901b6)) (q (w 0x454506851309f2 0x94023805d09a6 0x13da043c003002e 0x36e0ea81010206) (w 0x134c06d80ef010d 0xc012801708a6 0x36e1d381e6810f 0x21c081c6550769))) (q (q (w 0x11fa043c003002e 0x114c27884d302da 0x4560438003004a 0x192a0b6c3330c95) (w 0x58c27b41738006 0x4740b9813d02c7 0x114c0b6840703ce 0x21c02e8003008e)) (q (w 0xfc06d411d804a 0x36e21e83d9079e 0x36c35d83310c95 0x11c00b8453023a) (w 0x144c043805d0006 0x9426981150a22 0x21e21a86ba80bb 0x5c06dc6550c85))))) (q (q (q (q (w 0x2a7202ec00300ba 0x134c1eb803f0cd2 0x157c21082a5087a 0x5c22984ef04da) (w 0xc012805d008e 0x2ed44dd80cc822b 0x19e40fc411d941a 0x12f409d80cd048e)) (q (w 0x114c08e832b0f1e 0x23c5068017004a 0x144c4d4847701de 0x11c0018a0d022a) (w 0x79a08ac02500ba 0xf5c2fe803f0e12 0x60402384d300b6 0x1ac0348421022a))) (q (q (w 0x13bc2af8017087a 0x94001845300ba 0x2c34227808e80b7 0x9cc365408f88a6) (w 0x79c27389b305ba 0xf3401f8b25084e 0xcbc13786bb078a 0x192c58f8159011e)) (q (w 0xe14001804708a6 0x4540c08025070e 0x17402d846b0a26 0x23e081801680b7) (w 0x251c2f8822f0bbd 0x40e32a855f087a 0x251c59a8b1f0c8d 0x13dc28989a9045e)))) (q (q (q (w 0x1954047810309de 0x1741c3805b0c92 0xc012801708a6 0x26b45a48b9a80b7) (w 0x16c360802480bb 0x225402d411588a6 0xdc0c5411d804a 0x5f40808159006a)) (q (w 0x8e458c84150bc6 0x17d209dc60f004a 0x62c1248223079a 0x183c0ac80930d76) (w 0x11dc28889a90a26 0x114c1c2844f0d8a 0x24c58f864a8127 0x11dc09d801708a6))) (q (w 0x1444012811d070a 0x16c08a85131352 0x11dc09d89530006 0x1444012811d070a) (w 0x16c08a85131352 0x938006 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136904634491092),(1,9408893443064945402069),(2,1040437629345521833),(3,1058452575932792953),(4,9003065076741601419411),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,140203840463061),(12,14020088505352482988085),(13,11806208974138999431207),(14,32154284995056160575851174371697444682343410663445),(15,69288544821676163459494435249046290438),(16,186922882998277),(17,102266259726501),(18,140202431127752),(19,4612231002364569886765),(20,12544348970109601751060),(21,106663500726279),(22,136903896236219),(23,188022394642439),(24,9408897943914652590243),(25,1035941175671111753),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(30,8523413693231168815298),(32,131954281685163),(33,140204444647649),(34,15906611389),(35,140204444442837),(36,986391685037899923),(37,1062978720179380399),(38,11363464596172608692259),(39,119860593516741),(43,13691617436),(44,23576414872910430543773702),(45,9408893443064676917428),(46,136353267695774),(47,1067482317726458026),(48,106663500832914),(49,106664373272722),(50,113812473921682),(54,140203907358903),(55,118209782390950),(56,12080996517),(57,8670969634170376511647),(58,2271818057305997054198241195851780),(59,2292152470062705267505270049783812),(60,15503843523),(61,11363757335096391540756),(62,71032730740510171719893154),(63,15705358457),(64,567611759665971245376400723029940806746118),(66,106663500767381),(67,318541185957249133500614251298033453203603),(68,5172618634703262526225345400053907),(71,9408839397119966585019),(73,77077655085585833307668662),(76,73753145952609153544765586),(77,140204444491995),(78,1243022086335799314),(79,1243039678521843730),(82,66498779238544706291056787),(87,16712114228),(88,954862087519248530),(92,8670825501388973662362),(99,17047404630),(101,347126898864012842690178769583699729531038),(102,963870386419851410),(108,8670969634170040967327),(109,140203907596481),(110,113261375897721),(112,16643981419),(113,112712828297396),(118,972882535221813384),(119,140202632241311),(126,4320663337629745810080029230743698),(129,631422266450170794040303853761),(130,119857573224594),(133,841895944026637555944877654045),(134,1148552610925994159),(135,12544330956260780974100),(136,106389051217824414873919509),(137,16107503740),(138,9408893443064744075477),(139,102265185853589),(140,7121298999746992873631),(142,9408893443064676917444),(144,927837191622869129),(148,2080827),(149,1035932928931324066),(153,1116998272919437369),(156,1080994217731006676),(157,2843649942205352654404893105031402622043783316),(159,9408794353975390855252),(165,96717644530288698296041501),(166,127008761110703),(171,127008760996003),(172,1008911880453079196),(173,631421964255699459319807991995),(174,140202431078590),(176,9408879929516143108259),(177,8634076146023964139674),(178,8080529691030066618515),(180,1117021363871031402),(184,1387199398966394933),(186,11363487116369903132708),(187,127008761438415),(188,106389051217824416216391709),(193,98967590576290),(194,77077691956552682310058131),(196,1040442026586554514),(198,11437274093764252966950),(199,1148547112294113455),(200,9408897943914652590239),(201,636366470083020413465418514568),(202,77078171589916297077833886),(210,1008923978503258201),(212,819750800968704162),(213,136905573867689),(214,1035927981531652258),(219,4787126568747871563520468321624224),(224,8670960626971926872218),(225,58337459986447837324140680),(226,57430765644258712608907430),(232,41210449397229993163206702101458763924),(233,1062978719843737773),(235,129758144077987),(238,1058459173606678686),(241,42706621960939484446536124582686195874),(243,16644882600),(244,96725429056287803458363437),(245,11806208971939237896224),(249,8670987633725076357276),(251,9002826357371229806740),(257,71032583243131972063019154),(259,995399983804268701),(261,1058470169930973340),(266,69823546702512806597869726),(270,72846451619431627540308155),(271,13872496532316647596085),(272,140754200207529),(281,864788446912544936),(282,1080969475564880044),(285,13872816333525359730776),(292,73753219748578353382531220),(297,77077692010601377544290450),(299,846777897163456660),(300,1121499673456427172),(302,318541518264253031489370674883874814066835),(303,905320293467472036),(304,136355146842232),(310,999920078253678739),(312,12618009845614873600022),(314,594273485916264108833992065170),(315,127008761045163),(316,114854815862901851202224193),(317,869295345141883030),(320,37782916774043986510127124),(324,864783495552507959),(325,8523301082347682996388),(328,1035951073959813209),(329,927847638929694901),(330,1040435979809628329),(332,106663836426386),(333,1040444776909365406),(334,106115154460831),(335,4766911016671975945645397758042274),(339,73752002137368698985717908),(340,1148540515224412334),(345,9408897943915122516155),(346,9150625509735430422703),(349,1144019870682701883),(352,140202632208559),(353,1148554810352115913),(354,132507057873052),(356,9408767321931125080118),(360,8523359645637191000233),(364,8670974138871126335651),(365,762626076966171254961583095862),(367,8670987632625430446250),(371,11363757335096324431908),(375,112163139592379),(378,112163139592373),(379,8523224525002509721750),(380,105565801365684),(381,14228742341),(387,1085496715363246236),(390,864791192537104447),(391,933463011387214390656502120470),(392,15705260157),(393,1099005316765802659),(397,139651802579102),(413,140203907358895),(418,1062978720179699887),(419,1085496717980811420),(425,954869236425367636),(435,1148554810553671864),(437,8375794703545371508872),(440,8523265061247782371497),(441,1022436976006627531),(444,76775054691294352141205650),(445,129205368479907),(446,986405430141468826),(448,113261375971486),(454,116561924366530),(455,8892267493417177915528),(459,9408767324681045237824),(460,77077249216667869783638070),(462,8302039254095380144290),(469,864795044384907420),(470,12986944728738331992133),(471,8892393622246639878317),(473,963883583378350274),(474,1153061707239137467),(475,1035945575865442498),(496,905329639584768164),(500,15033917536),(506,1035950524204671175),(520,8892159405376853581960),(523,127006881996969),(524,126941269766614630185648198),(526,8523418201229446758546),(534,106389641527148872808988751),(535,631420452508084087529856680022),(540,131957100331129),(544,127008761012387),(548,1008921229322191048),(551,579423041849166354041236045975),(552,999917329072120009),(561,8191322758108666937490),(564,12544348973408069525572),(584,633902075795927727517377937566),(589,15436562553),(593,105565599539264),(596,3894683212608501259865212311838782),(598,34155733495852522185236550),(603,1531290399934160969),(607,9408956502255888744635),(608,72846451601416129519173791),(609,631424382107316163431516979320),(610,112162871140533),(623,1058472918173245614),(624,12483272795),(633,986392784549527699),(638,93698835407627660078546982),(639,1008926177526521949),(640,1067458677488124060),(650,905329639786094756),(653,8855310942778535387239),(659,106389051208817217095868447),(664,927841590474686518),(665,586854611093760847591622697115),(676,1144037465621479638),(682,1148554810553278633),(689,1004406083547381919),(694,140754602696879),(695,7969898764534040232084),(697,67103316034432797427089554),(708,1040455772227002534),(709,136905573990569),(722,77078171621434346637320360),(723,126457260343420),(726,927837192025522249),(735,71032693937112161206100140),(745,131957099798634),(746,1711436584052072493),(750,127008761045161),(754,7969898769481842557078),(781,106663500832919),(782,77380144799411771832705225),(792,1917055),(794,2080954),(795,14630748267),(797,14630748219),(799,8855504628902889095322),(804,1148550411030372527),(820,15436415097),(821,11437274093764252966934),(822,1062978719843836067),(823,14794631044877875544068),(824,3514721),(826,3547457),(827,1040453574143418569),(829,14315015698961427202052),(830,14499483139698522718212),(831,14610163604140780027908),(832,3514711),(833,14942204997467551956996),(834,3252501),(835,14351918195407746891782),(836,113262516822174),(837,9408956492909703970936),(838,124259109609619),(839,1747442836787339282),(840,106663500726277),(842,131954818678848),(843,1153054011597267113),(844,990912328639266975),(845,69521204585165703364550792),(846,140754200223937),(847,846779546229661850),(848,3416373),(849,3449141),(851,1544801198547673143),(852,102266125508775),(854,3449143),(855,2810167),(856,3547447),(857,106663500726289),(858,2629943),(859,810740296265965623),(861,38884422113922013366774196199052525724),(862,123159329726664),(863,842274297670394025),(867,67103463608383188885553298),(869,959364587500781715),(870,3449173),(874,3449175),(875,927843789497974942),(877,136905573867704),(879,1040455772562374814),(881,1697907642959831108),(882,873790697559441448),(883,77077913389546309835964623),(885,6789190041979644567688),(886,140754200223913),(889,3449209),(891,990912328102273171),(895,1148554810553671895),(897,140754200461481),(900,1040455772226830494),(901,3383639),(902,72543814291113555061686408),(904,140203907358907),(905,1053948976305422442),(906,846779546229661863),(907,1035941175671111782),(908,1099007515789058211),(909,959377233696596128),(910,1148538315932745878),(913,1148521271623344298),(914,127006881996963),(915,14020606462192798892092),(916,7969948313477736579208),(917,569517707961695456360910045320),(919,1116999371088609400),(921,113261375897724),(922,67707668191693884584075357),(923,1148554810620690556),(924,140204444491966),(926,1040455772562514078),(928,130304208838818),(929,15436054601),(930,1058466322848374947),(931,6789226074625692475528),(932,963876983758012502),(933,129207784521901),(935,1058466322244468931),(936,1121506819476553876),(939,8892159406476499427464),(941,119859250700378),(942,14631256189),(943,1040455773435093154),(946,569508035374384771429181964424),(947,7600896321918478827667),(948,864795044384964757),(950,15503769795),(954,927840490963058740),(957,123160135106733),(958,8265141264549907415237),(959,131956429430987),(960,1008927826794651804),(963,981897980142665818),(964,7084410014100092207255),(965,66195846807381092649484442),(967,113261375897751),(981,1008923975550443609),(983,8486488679886760657016),(990,3579078225700204445769),(992,127008761307339),(993,9408879931715770310831),(994,71032693923596414051778719),(995,119860459299015),(998,119858042642522),(1000,8707921659766834151596),(1016,1148554810553671881),(1017,140204444623038),(1038,1008923978503880793),(1077,128656283598954),(1083,2081002),(1090,1117015867253227609),(1091,16108011641),(1092,16644964582),(1093,9002857884217955917972),(1094,864791196093849657),(1095,6715371514092491055158),(1096,7084369471803746623542),(1099,8523301092793580413097),(1100,1040455772025462947),(1102,14462598659850004201478),(1103,15906717853),(1104,129206173786275),(1107,1008922878186094661),(1108,106389641527148872808980553),(1109,869299194237984922),(1110,9408897944465281007823),(1111,3383607),(1114,1062978719374139562),(1115,6288106579833246423264789705187365),(1119,927843789497942074),(1120,102265856598074),(1122,139654083879024),(1123,28413151358217949832331332),(1125,8191340772507713486999),(1126,140202162479263),(1127,544759813722670512407171031194),(1128,1058470172078858445),(1130,134705678377151),(1131,140204444623070),(1133,1099007515990450354),(1134,1785983),(1137,136351925117048),(1138,109963243298868),(1139,1067476271821963420),(1140,136903694655657),(1141,3416405),(1142,999917328870744214),(1143,1040432131384615062),(1144,4464508415594027458580),(1145,4464526445387645911060),(1146,8892199939422498898056),(1148,8670969634171383210138),(1149,4464508415594027458596),(1150,1117024662003662994),(1151,869299193969549462),(1153,3416445),(1155,1058466323385409690),(1157,869297544769233046),(1159,855787295844245658),(1160,9371950397727291392174),(1161,8707921653169563066538),(1163,127008761372873),(1164,140754602877135),(1166,127008761110697),(1167,1148524020133961878),(1168,8523224523902394065032),(1169,1121530462130856105),(1171,1715922041469313092),(1172,72844901930781155104465056),(1173,28413151358217949832331284),(1174,1697908742471475270),(1175,15772475590),(1176,39881647386523672597282413916370452638),(1177,15503999015),(1179,9003069580890380656821),(1180,8191327264457946112150),(1181,6789217066876279218312),(1182,1693419986250899511),(1183,15503581347),(1184,127008761307337),(1186,8302007716803024961672),(1187,1153054009651175600),(1188,1153054009651191984),(1191,16107765928),(1193,9408839390521487474870),(1195,1148544911525994665),(1197,8523265057399021838472),(1198,999920078253891738),(1201,12618036868861905264713),(1202,1153054009718071465),(1204,2080986),(1208,140754602647727),(1209,17047380130),(1211,77378373745326066475860128),(1212,12618036870511575359561),(1213,1004406083547447455),(1215,140754199945385),(1218,140202632241327),(1220,9408825884121323061434),(1221,3088727),(1222,927837192025522297),(1223,1067454278904684692),(1226,995401083450245292),(1228,129758144553162),(1232,9445818456408615092400),(1234,1387141674337476649),(1236,121510733455532),(1238,127007418859678),(1239,1540314091997560919),(1240,1711436585461579836),(1241,127007486189734),(1242,8523251547150365376681),(1244,126458065264724),(1245,140202431144126),(1247,140754200109225),(1248,15503999047),(1250,7416419872882147115156),(1251,17047175293),(1253,1396146674501820463),(1254,129208120172745),(1256,140753663271088),(1257,1098999269653291155),(1258,131955757621334),(1259,119861129748566),(1260,1085491218744918185),(1262,905324691983769766),(1264,129208120033446),(1265,1062978720179642575),(1266,131955623403604),(1267,1153054010724966576),(1273,8265136757100646998196),(1274,1121499673456353443),(1275,8670969634170376544442),(1276,1099007515789009059),(1277,8117553797861740028051),(1284,8670879544034813395106),(1285,1085497266528444585),(1286,140202632241335),(1287,9408956502255888744631),(1288,139649252049017),(1289,9408879910273146044591),(1290,127008827957394),(1291,8892393612350565425328),(1292,126458199482454),(1294,96718677547955176495046704),(1295,1004421478052601992),(1297,1085496716369977517),(1298,819754099503210553),(1299,102265856663610),(1300,119858042708058),(1302,1531277205526192205),(1304,136354072313897),(1305,140754200461513),(1306,1148550411030372542),(1308,9445818447611582333096),(1309,1144032517013389438),(1310,139653412798505),(1311,1148540514955804839),(1313,96718677547956825762471968),(1314,1693419986250801193),(1315,106390084249006641569701961),(1317,129758144454851),(1318,7822356347589263671432),(1319,6936804533563641110676),(1321,16644014121),(1324,1693419986855043128),(1325,12618117935304666701894),(1327,68312057364085944201273480),(1328,1040455773165944904),(1329,1080983765457256489),(1330,254426609642326730393683722865885989214686525366779908),(1332,15772475558),(1334,12617996333166656397331),(1335,846834406221137767903053185045),(1336,1787975233433673746),(1337,76775017779790702137253977),(1338,72846451619429976125120682),(1339,9372063005311704744025),(1340,8892389113699948134556),(1342,11275305081),(1346,16711852215),(1350,16107143289),(1351,12618009847264073916486),(1353,12618117933655130808342),(1354,136355549724758),(1355,16644964476),(1356,9372063005311704694879),(1358,16644915320),(1359,140202162643134),(1362,1008919577906888800),(1363,15033409632),(1366,855786745484386458),(1371,1035945575865442501),(1372,9003002018649834405909),(1373,5172628540037113112642078031437944),(1376,7084410014100092207259),(1379,65289816507438525834215560),(1381,927851486079336520),(1382,1080970574069645385),(1385,990912328102305951),(1389,1080970574069645353),(1390,139654621692030),(1392,1148531167496462499),(1393,136355146694762),(1394,8338788611661627687075),(1397,1098998719897477277),(1399,1917114),(1400,1693419986183954488),(1403,120410684907682),(1406,9408830389920309264546),(1407,9371765743541136859193),(1409,16644522104),(1410,140754602959067),(1413,1058470170803527855),(1414,932350688801276086),(1419,66498890031595840227934355),(1421,123709890977964),(1422,995400533492850834),(1423,8634062630276407222431),(1425,1008923972597653593),(1428,17047175294),(1431,8707921672961711890605),(1437,8117553796212875280533),(1438,71335294313378246397517979),(1439,106664910143639),(1442,15436054649),(1444,1035941175671111801),(1448,1035951073825439837),(1451,8707921672961846010012),(1452,8670983145520625238223),(1453,69520023849408354581758088),(1454,1008922877246545978),(1457,1053965472334954589),(1458,1058450378587398298),(1460,8670965130571285889173),(1461,1040455773703495846),(1463,7010555477762724143267),(1466,16107765884),(1467,13423149180),(1468,1099002567986733237),(1471,11275305073),(1473,7527140881267734954138),(1474,8707921672961711906989),(1475,8191327264457073377426),(1476,9408956496757994823800),(1477,4746633558828370686730265003573395),(1480,67405768890801585246396594),(1488,927846539149631651),(1489,140754602909903),(1491,999919528095088794),(1493,968384434159239314),(1494,71032472495102539003814066),(1496,8892389109851255054537),(1497,8670956115124821647541),(1503,66800678647564632935727268),(1505,13423296584),(1507,129207314702509),(1508,1062978719373877406),(1510,71032472495104188405473458),(1511,846779545692692634),(1512,8892389109847899226268),(1513,71032730672951778725888163),(1514,11437526295343385714710),(1518,8080606256072827879579),(1521,118210520432791),(1523,8375668587361300005012),(1524,77077138554220025931382943),(1525,14362820694),(1526,1008922877246808157),(1527,114856217959600177449631804),(1528,8707921653169495818394),(1530,963886876812320857),(1531,986403780672307293),(1537,927843789497966747),(1540,58337681405931763935813792),(1541,1148531167630712956),(1542,927843789497942141),(1543,1058470171944542381),(1545,873797844385128597),(1546,71032472490597288967921810),(1549,139651399876734),(1552,14228602964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1846902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17d458f843d0d75 0x9422982c10c96 0x8dc12481f7002e 0xe1423b813b0126) (w 0x144c4d48511023a 0x183c0018025022a 0x2c741b0409380b6 0x8bc4a380871806)) (q (w 0x13bc27b85131352 0xe1c04782f50206 0x192432a811d070a 0x114c001805b0126) (w 0x3f2001c017004a 0x63c01881850552 0x150c2a080250006 0xb140e98a7880b7))) (q (q (w 0x11f423f85fd0156 0x5c012845309a6 0x23e07b80a4810f 0x1cca043c0870005) (w 0x15040438093981a 0x2632043c05b0a86 0x48401181ef038e 0x288c2e2868b0702)) (q (w 0x26a416c84e3058a 0xc02d80870a26 0x150c2a08047002e 0x2aec0c780dc8047) (w 0x150402380170006 0x2f44031405b8a86 0x150c00189d315d6 0x5c0128023070a)))) (q (q (q (w 0x17ac10685c2810f 0x3f61628b56814b 0x18c0ee8b6f0cd1 0xe142a1854104a6) (w 0x1eac11d4103804a 0x223410c8187061e 0x35405e85bd039a 0x60c27a80b301a6)) (q (w 0x4407b808f162e 0xbe429e84530206 0x11ec238864100b6 0x3f402880a50046) (w 0x945d880870bfa 0x19a2047c0170006 0x60c1e68767038e 0x17d42e1834500c6))) (q (q (w 0x150c2a0808f1792 0x294011805b070a 0x21c2fe80fd00a2 0x5c00180251762) (w 0x14602d80471606 0xb1402b82230be5 0x235424d8b02810f 0x1440438aeb0c8a)) (q (w 0x9402380031762 0x1a028c01700b6 0xc345800b001a 0xe1402385430a82) (w 0x288a003c0250046 0x144011c9a909c6 0x1e0018017000e 0xa7c59d818907e9))))) (q (q (q (q (w 0x14f4012848513f6 0x183c22989f9031e 0x15c1118a1680a3 0x282c0f3405b858a) (w 0x16c07b84f50b72 0x1a3404484810796 0x1441c28063014e 0x183c00b8bb113f2)) (q (w 0x1c01280470006 0xc00b802308a6 0x150c2a08047032a 0x8e19d8016800f) (w 0x8bc2f9405181ba 0x8c028868a80b7 0x11c2a08543000e 0x192c2be873c800f))) (q (q (w 0x126a011c06700d6 0x1c0018023031e 0x63c0238b0280a3 0x1f62028c0510006) (w 0xa4430a40878c5e 0x22b4023805c8113 0x1c00b84c100a2 0x71a047c4530006)) (q (w 0x1694169822d0756 0x4842e2864b09ce 0x7644d686050702 0x11c159821d0322) (w 0x5c28982c503ae 0x15f438440a59352 0x10f41f583ae81a7 0x3540eb86d681ab)))) (q (q (q (w 0x2944d48513058a 0x5c0038051011e 0x1b2a06ec003004a 0x28c0e840fd8176) (w 0x4dc198878909a6 0x29406e80610c96 0x1440038047004a 0x144c16281d7178e)) (q (w 0x23c4d480170006 0x11dc23783d4808f 0x61409d81210076 0x2f1c0288bb10322) (w 0x144c16280d503ae 0x5c001808f1352 0x24a052c047004a 0x144c16280d500a2))) (q (q (w 0x5c001808f1352 0x192a028c0a5004a 0x8f405380950282 0x11c0288061167a) (w 0x1c0128bb108a6 0x144c16281d7178e 0x23c4d480170006 0x1c32a805a800f)) (q (w 0x23c28989a9058a 0x1872001c0170006 0x5c001852d0ca6 0xb444a74003804a) (w 0x21c431c87fe800f 0xcac3338644802f 0x941308439004b 0x11e2fe858e804b)))))) (q (q (q (q (q (w 0x14626e858b033a 0x16e3fc84a70fe9 0x23e3fe862f10e9 0x1c31c80511181) (w 0xc000802d011e 0x5c29e8541004a 0x5e0018025005a 0x96419862b1071)) (q (w 0xb44435862b16ed 0x1a7a028c53d0a82 0xc080824704ba 0x19042f9408f8026) (w 0x1c40c1821903fe 0x24fc113819d0516 0x29651388008127 0x24c052863915c5))) (q (q (w 0x14449f8189011e 0xad2028c0170a82 0x1bda047c5410a7a 0x110c2fa80450806) (w 0x13cc487820d098a 0x2faa049c32b0202 0x296377870b0916 0x24fc0c4809315dd)) (q (w 0x1fc00b8051011e 0xb9433d4051953a 0x140c0bc85270d0e 0x26841e385f8811f) (w 0x84446a861f0b26 0x43f9864d042e 0x1504001801700a2 0xd4c2db87a8802f)))) (q (q (q (w 0x5c19d8837106a 0x18ac5ba40518006 0x24c0b488708127 0x6240b285928127) (w 0x122c1c887250126 0xc8428f86ef0e16 0x5c19d853d110a 0x71451240938006)) (q (w 0x84c1068a131156 0x62427982470202 0x2bc413f8161000e 0xcec2a0853d0126) (w 0x2a7402880170642 0x5c19d8a9515de 0x14644480078a7a 0x156c05b850500b1))) (q (q (w 0x218c3f5839b0aae 0x122c315805990da 0x1c2c3388a93005e 0x24e19c86ef0df2) (w 0xbd4100811f05fd 0x29e1af836305de 0x19c442e8b630aad 0x9fc30a86f90126)) (q (w 0x17e421489b9014e 0x8a403689d10be6 0x81428f80510caa 0xc44280170642) (w 0x2122028c53d000e 0x144049c8430c56 0x5c0038b890a7a 0x1c328856c800f))))) (q (q (q (q (w 0xa1c1324007802e 0x163c0d38890802f 0x147c05286150512 0x15f42ee818f0a7a) (w 0x2c0c003892f0722 0x14f44428007031e 0xddc3a740518006 0x23c2e88bee814b)) (q (w 0x149c2ab83ad00ee 0x200c5ae817908d2 0x8601087f90ffe 0x21ea03bc62f0fd5) (w 0x1eba047c7ff0c5e 0x1c0c780510936 0x122a028c0030a7a 0x147c377870b1382))) (q (q (w 0x15f4001853d110a 0x263c31f40b7800e 0xfb4276803b0142 0x170c2e481a309d2) (w 0x177413b858f144a 0x2dc30a827f0b1a 0xcec001853d110a 0x534003857d00a2)) (q (w 0x14f44ea80070afa 0x238a05bc0510676 0x1c05b887f031e 0x14f42cc87ae816f) (w 0x1c0c780b71062 0x166442d40d58006 0xc05b87af01bb 0x40e003818f0a7a)))) (q (q (q (w 0xbc2ab850300b1 0x1c2c338848b1526 0x9fc04486ef0df2 0x17cc2fc80a70852) (w 0x222432a822913a2 0x2214102851f0206 0x1ebc02883210672 0x63c29e8003016e)) (q (w 0x1ebc50c80d5000e 0x63c29e8003016e 0x2dc444402f800e 0xbe028802f00da) (w 0x15f42a185410e79 0x1772028c0030002 0x63c61040598afa 0x2036c003000e))) (q (q (w 0x992044c003125e 0x122c36c86b11266 0xc1414280890722 0x204c40187eb0f72) (w 0x63c29e851f1092 0x14432286510afa 0xbc001800100b2 0x10b40104089800e)) (q (w 0x1b5447589030dc2 0x16341c8848b0da6 0x1ffc3f787f516ba 0x18bc3fc874d0ef2) (w 0x1fcc322865100da 0xbc000857d00a2 0x14f41028007031e 0x8604480030a3e))))))) (q (q (q (q (q (q (w 0xc000857d0299 0x16c31781a480a3 0xbc03680510042 0x14f40018007031e) (w 0x150c2a089ac800f 0x150c3458b49000e 0x1c4a010c0070a82 0xb44f088bf0c72)) (q (w 0x3401d80210002 0x1c15483810016 0x1e00185410a86 0x165422f836d0d8d) (w 0x2932010c0130afe 0xa1c447402f8efe 0x26140118aee80a3 0x63c03f405b800e))) (q (q (w 0x1b602d849b00b6 0x1b43d7818f1539 0x16e001848900b6 0x2f0a036c0071309) (w 0x1c741d480898b5e 0x11640338021089e 0x2fac4dd821700d6 0x126c003805b00da)) (q (w 0x8c24d402180da 0x860368021000e 0x1c325832b11c5 0x2bba010c02110fe) (w 0xc010805b805a 0xc01080010046 0x1c3254021800e 0x1b62c081568047)))) (q (q (q (w 0x29e33380070c85 0x272012c0030049 0x19bc3498267016a 0x240c4758a2d0baa) (w 0xf4a05ac10b013b 0xfc1d3843d0efa 0x16bc036882715ee 0x1b6003800314fa)) (q (w 0x10f41e9837708d1 0x2084475803f074e 0x16c42d786f10f66 0x217440687e5127a) (w 0xcb44d6806d0c56 0x9401080070c96 0x24c0538003110a 0x2832012c07f15de))) (q (q (w 0x2a745778025000e 0x1c06d8a8c804b 0x18ac2e9406d804a 0x1b4012800701b6) (w 0x14540af81ac804b 0x960128a9c80db 0xfac3a28c0f03c5 0x15f419686430dbe)) (q (w 0x234428e40938c96 0x1a44040809c814f 0x3400786b30056 0x1bbc45788f30016) (w 0xc0c37d86750216 0x24f437888eb050e 0xc09f8319072e 0x2a9439a832d0e66))))) (q (q (q (q (w 0x14c4005800f001a 0xc01088850e66 0x262011c023065a 0x13dc2fe86050202) (w 0x12fc4508af70dce 0x94003802307d6 0x57406c82c88047 0x2342015c2630652)) (q (w 0x15c3a480998b06 0x13dc3bd80f90202 0xfac4508af715fa 0xc0158023085e) (w 0x8e0128021000e 0x40402b80990e5d 0x2bf427b877b01f2 0x130c1f588a115ee))) (q (q (w 0x8400380030046 0x146c38b4023804a 0x15f419886de8057 0x1aa42c740998c96) (w 0xfac2be8c0f0b92 0x2de0b381a8813b 0x22bc27e8265010d 0x21e44686150dde)) (q (w 0x23ac45786750169 0x1bc437786fb11e6 0x2d743ec893d050e 0x1fe439087791006) (w 0x22bc00b8076816b 0x304c4e240178dde 0x185413f80510332 0x21c12580b5002e)))) (q (q (q (w 0x128c4094017830e 0x163c1d9801700a3 0x4dc6108beb125e 0xc0c19189f70f12) (w 0x1c325857d0dbe 0x8c01288850042 0x5e011849b0006 0x26432583311691)) (q (w 0x1c0108025002e 0x3dc16287d0802f 0x80c45684f70ef6 0x126a03bc3eb0006) (w 0x8c0128017013a 0x15ca00bc0231606 0x58c38e40238016 0x192c22c8141027a))) (q (q (w 0x5c01084590046 0x30c4764025800e 0x15f448b8088810f 0x5c22c80230322) (w 0x126c01280070042 0x8401180250322 0x8e00b8459000e 0x1c7405f841d0b19)) (q (w 0x2261d88888804b 0x12204ecb0d1375 0x1dec0f28b8b13e6 0x1c001806504da) (w 0x16042c640498042 0xec410a83190092 0x8c0348021153e 0x5c22c80070efa)))))) (q (q (q (q (q (w 0x22d2024c07f0006 0xb1c032807f858a 0x56c45080f90202 0x1241f5890702ba) (w 0x12601180170006 0x2260118089002d 0x195404484590049 0x1240038643013a)) (q (w 0x19544448023002e 0x8c0248643013a 0x2622012c007002e 0x11641d880cb07ba) (w 0x6e4095408980d2 0x1bc14b825701ca 0x45c07b861102b2 0x44004877b132a))) (q (q (w 0x1b1c27784f71196 0x22403480030842 0xc7c22c8a0f00ee 0x31438e40099376) (w 0x5c01180250012 0x384004c049000e 0x1cba011c00910e6 0x3e408082c700fe)) (q (w 0x241c0ae815b1142 0xc01184c307d6 0x238c00480170042 0x16c004c00910fe) (w 0x6343df40178006 0x1adc13240238fb2 0x2e8c3288952804b 0x15f401e8003005a)))) (q (q (q (w 0x5c016864b13ee 0xc00480070002 0xfac49889e2807b 0x15f432580990662) (w 0x4e435485c28093 0x9416d405b8ef6 0x8e35186ad0046 0x9fc011870704f1)) (q (w 0x12a45f684a90db6 0x17fc016808f00a2 0x172c2f0820104b2 0x6640b3815f0b86) (w 0x13c45f483e50c0e 0x163c0c3805b15a6 0x27dc181857d007a 0x235c02483331582))) (q (q (w 0x5c32586430ca2 0xb401080070002 0x163a011c0030012 0x8c22c84f100b6) (w 0xb401080491582 0x19442be864b11ae 0xc00080170c86 0x2a32000c009000e)) (q (w 0x2001c0010ca6 0xe0018007960a 0x18ac00086530ba5 0xe54e80070006) (w 0x644007800b0055 0x14b40c780930062 0x16a404740098002 0xc00086530012))))) (q (q (q (q (w 0x13dc5e38bdc8013 0x14b44508af70b7e 0x12200bc3eb0002 0x5c03580010a5a) (w 0x5c0ae83331112 0x195c004806900d6 0x1c00180010ca6 0xc0c784c2800f)) (q (w 0x1e0038b03000e 0x1a419986530091 0x1ac32186570c96 0x1c00b80010a5a) (w 0x190c32988890006 0x2001c0010a5a 0x99a000c0030136 0x1fda001c12f025a))) (q (q (w 0x1e27089c70002 0x2605d81511389 0x5e1db80130199 0x8620685fb1111) (w 0x722011c9d11111 0xdc066817b032e 0xae1188888804b 0x1d44444403192fe)) (q (w 0xc6118803106b6 0x8dc0d680670199 0x19c00b403d847a 0x9200bc1ad00d6) (w 0x2f40cd878f073e 0x57c01e8017053a 0xfc01881cb0a2a 0x24ec3c740318562)))) (q (q (q (w 0xe941d080c3006e 0xac401f8031017e 0xbd452780568063 0xf540a98405007b) (w 0xac401f856f07ae 0x72c344835c8093 0x1460358067044a 0x72c1ae82730359)) (q (w 0x8c42fa405b80a2 0xc41e9840d1112 0x137401f88890886 0x57c02d82f501a2) (w 0xfc11889dd0a2a 0x137444480d70562 0x1be27f87268063 0x1de436859910fd))) (q (q (w 0x2ec0308a150b11 0x2f9a03fc9b30f1e 0x334044c709047a 0x1fc0da835d0646) (w 0x248406b84c900a2 0x255c06882b1007e 0x249c4f2408f8062 0x2a7454684ff00de)) (q (w 0xf4c1bb840d0bea 0x1e3c1d3843701a6 0x9c442240938002 0x218204cc85310be) (w 0x16a442a884704e2 0x1bc38386d50132 0x50c51a806f952e 0x72c0ce80930646)))))))) (q (q (q (q (q (q (q (w 0x1fa049c0010166 0xbd40498225036a 0x129404782d705d6 0xfc49084d309b2) (w 0x137426480310562 0xbac118806e80ff 0x1fc12b851505ae 0x129405982b10002)) (q (w 0x134c06884d909ba 0x13d4037407f8992 0x1982047c0b30462 0x67419b8363142e) (w 0xb5c175808f0396 0x1632047c2fb094a 0x234047825b0bfa 0x8f400480bd0122))) (q (q (w 0xf0c206840b006e 0x134c26c84dd0706 0xfc49080d70992 0x344018807f0562) (w 0x23621b83d2806f 0x6d42c8408f874e 0x18450a835d0746 0x1443c780bb0282)) (q (w 0xfc49080d704ae 0x14606880310562 0xf4c22f844300dd 0x18450a83a314be) (w 0x72a037c0b30176 0x23a048c19d044a 0x24e018803f006e 0xd941e9843d0cc1)))) (q (q (q (w 0x256c0668013071a 0xbd4048878f074e 0x17f430282a68133 0x26412b81b50b22) (w 0x1e3c1d3809305ea 0x132426984d909ba 0x24403f80d101ae 0x1fe01f82b10062)) (q (w 0xbac17a803700dd 0x1fc034805105ae 0x134c26480311242 0xfc25284dd09b2) (w 0x302402b40318562 0xf5c1ea840505ea 0x1842b783a30152 0xc405d814102a2))) (q (q (w 0xde158803f1242 0xdac48e89170199 0xe9c02480ad0142 0xfc04880370f1e) (w 0x16a01bc0310562 0xe0c17a80570456 0xe943944051810a 0x5ec375800d004a)) (q (w 0x8943a3405b802a 0xe7c1d0878f019a 0x16c042805107aa 0x2b405080a9019e) (w 0xdc01882b1007e 0x125c24c846280a3 0x66c00b80bf0742 0x89428a81cb02f6))))) (q (q (q (q (w 0x12401b82b1007e 0xac0e540178062 0x4405e81ad00b7 0x1e3c1d2839f004a) (w 0x14402488e9002e 0xdc01882b1007e 0x24a447488888023 0x3045ad814104aa)) (q (w 0x5442b7803f006e 0x5e00880310562 0x1c6c00b80150e55 0x4403480c302a2) (w 0x4601b8031007e 0x15ba00bc98b1525 0x9615880a902a6 0x15c018c17f07c1))) (q (q (w 0x152c000854e806f 0x12422d849e8093 0x3ac056872880a3 0x1be01f82b10022) (w 0x1fe0bd81c30019 0x5444a2805100dd 0x2eac01f80110bca 0x2844a2804900fe)) (q (w 0x54401f82b101d6 0xfc50f80110bca 0x57c1cf803880a3 0x10f40e5851507ae) (w 0x2224158803f0462 0xfc15880eb0142 0x27d43b2406f8022 0x248c4df819306b6)))) (q (q (q (w 0xac401f806f015e 0x442f281510496 0x10dc01b406f80d6 0x9401f83a707ae) (w 0x144008893900de 0x12841d08b86806f 0x13bc3c0869a80df 0x2662e28aee8127)) (q (w 0x84c02b82cb0812 0x5fc12a82510d12 0x89434d8b5b0396 0x24c082800f04f6) (w 0xec1d1836f06da 0xdc0a8807f00de 0x251401280ad00a2 0xfc15880eb0142))) (q (q (w 0x15a049c0110bca 0xf5438684050822 0x3c394409b8d36 0xac407580ad0122) (w 0x442f28151007e 0x24c04d8093006e 0x14401b807f00de 0x942f280a102a2)) (q (w 0xac401f80eb128a 0xe0c01c40258022 0x8c422189dd07a6 0x104402b82b1007e) (w 0x222401bc2b1007e 0xac403f802509ba 0x10341e94051807e 0x89444484430bea)))))) (q (q (q (q (q (w 0x144050800b007a 0x9426e82b1007e 0xfc03681ca80a3 0xc7408c406d8562) (w 0xac28a806d04aa 0x394033802509ba 0x4401f82b102a2 0x2a40a989c480df)) (q (w 0x8203fc0110562 0x1b41e988ff06a2 0xf44e2802b086e 0x137400882b1007e) (w 0x1bc028806b004a 0x19844bb402180fe 0x57c48f8255006e 0xac0e5806d0a2a))) (q (q (w 0x137400882b1007e 0x1bc028806b09b2 0x8406f80a100fe 0x16645a84021804a) (w 0x21ba015c8eb08ce 0x14624585990a4a 0x374028802b0da5 0x140c495402b9372)) (q (w 0x20dc43f88611532 0x2864423402b8056 0x2594036402b8056 0x8c4015891f0caa) (w 0x841c883c71112 0x136426e84a50022 0x8601284c909a6 0x271412b83570a29)))) (q (q (q (w 0x8a015c0110562 0xf401284dd06b2 0x4415889c500fe 0x8404b802b036a) (w 0x85c024864a8047 0x4448f806d00d6 0x14601284c909b2 0x110c2fa85d710ed)) (q (w 0x1fc01e835f0cc2 0xac0da802300a2 0x8404b89c502a2 0x137426c80110562) (w 0xe7c046406f804a 0xe41c1806f0d12 0x54403f803d007e 0xac40108097138a))) (q (q (w 0xac0bd805b0022 0x25c01f802509ba 0x222201ec2b10042 0x271a02dc02509ba) (w 0x1c54036406f8202 0x1dc03781071216 0x96c02885ff012a 0x16c11889dd0046)) (q (w 0x27140a8803d047a 0x441588021012e 0x8601284dd00fe 0x8e302860706e9) (w 0x137447e876d0041 0xac401f8921004a 0xe8c47e403d8042 0x248401284dd007a))))) (q (q (q (q (w 0xf601082b1007e 0xd5c0da804704b5 0x2840048088808f 0x841588091007a) (w 0x1aa404c4051807e 0x11c0e5805105d6 0xe9c047802f081a 0x2400589c50056)) (q (w 0x136401e823d0142 0x8401f82b10122 0x1fc01880570022 0x17d2004c02509a6) (w 0x96221808f081a 0x28401b83a30531 0x941c0815101ca 0x2411888f50a2a))) (q (q (w 0x244490803100ae 0xfc008807f0042 0x6640c140098562 0x8c415888f50a2a) (w 0x21da008c03f0012 0xf1c1c74021925e 0x6dc07683230042 0x440ff81f103fa)) (q (w 0x23d428a838102a2 0xfc15880910462 0x86316887a8023 0x215c43184fb1071) (w 0x1ec441402589fe 0xb3a015c8150fae 0x992018caad0ed2 0xdfc41340378576)))) (q (q (q (w 0x215c2e68850807b 0x1463178804808f 0x18d4016c02d12d1 0x18a4016805080b7) (w 0x24bc3e385c0805b 0x112402a823280db 0x1fb400087de80df 0x1fe292852100f7)) (q (w 0x1e6a03dc62d00f5 0x15a044c7850002 0x160c2058369170a 0x28e2046c045024e) (w 0x220a037c9a100de 0x2962047c83b0a06 0x5c5784091850e 0x1354305858a802f))) (q (q (w 0x16442fe87028127 0x3c005803b0702 0xce2d68033001a 0xce019864d0635) (w 0xd401987291595 0x34007800b0076 0x2660198acb09ba 0x2b2c04c82c30635)) (q (w 0x3c13a80338066 0x2b6a04cc00b001a 0x3c006800b0066 0x3c0198acc8137) (w 0x1c3204ec00d0016 0x2c01d803509ba 0x1544019800d001e 0x262019c09d1596))))))) (q (q (q (q (q (q (w 0x884563403b89ae 0xd43c7824b056e 0xd6007800d0016 0x1dd405782ad0c45) (w 0x2c04d86e5006a 0x2a94327800f001a 0xcc552803b0066 0x7ec11a400b8636)) (q (w 0x2e005805c801b 0x213a019c06b0669 0x440440358b2e 0x15f41a3403b902a) (w 0x11fc2ff848680bb 0x26e0cf8a688133 0x1d7c04ec7c50f8d 0x20a2056c57d0f8e))) (q (q (w 0x17e422380b58b5e 0x1ad401b40bb9102 0x4940724037943a 0x53c2bc857b0286) (w 0x2f625282c50bda 0xff4056c0ad125d 0x2f4060c5c10be2 0x15f406040bd8afa)) (q (w 0x25c05980e48183 0x30e3f6802b04d2 0x137c5df897b0aed 0x53c061814f05e6) (w 0x3042eb82c50bda 0x1bc437786a1115e 0x220c01b8805127a 0x20541438187017a)))) (q (q (q (w 0x6f4440821b0fda 0x8b40cc81bb036a 0x26c05d8231044e 0x175c22285f0817b) (w 0x30e58d89688183 0x2f62be80bd0b1d 0x30c0aa81770aed 0x15c05e800b087e)) (q (w 0x2ec11682270182 0x15f403640bb8afa 0x2c4f1805300db 0x61c53440bd844e) (w 0x26c3f68805006e 0x2b2060c21b102a 0x3042e185c103c2 0x220c2be8053017a))) (q (q (w 0x26c3f68815050e 0xa441d40ad845a 0xecc26c83d88053 0x12ec04b8028817b) (w 0xe74064849d012a 0x1bc447580bd1476 0xa601c80690c2a 0x15d41ec839d0765)) (q (w 0x91c2c68029094a 0xffc1f1803901f6 0xdc2e088050802 0x220c0c38199037a) (w 0x26c3f68815050e 0x216402b82270436 0x8b42be80ad14f2 0xa62be858f00d2))))) (q (q (q (q (w 0xa400583df00b9 0x89c11680ad00ae 0x4d451d849c8053 0x1f041ec800b0766) (w 0x6f42e083ff07c6 0x15f4534858d0332 0x55402b4037844e 0xa42b38571006e)) (q (w 0x197c2f785eb045a 0x1b43af84c08053 0x15ac2b2843f0016 0x13d201bc57d0bea) (w 0x2744b4803981e6 0x2c5ac896880bb 0x1764162858d00ba 0x15f42ee8199006e))) (q (q (w 0x20a202eca690052 0x30c02e409d922e 0x66401b85d912e6 0xa42be85dd14d2) (w 0x17d201bc8810176 0xa401b85d7088a 0x42014c8810176 0x220405a857d1282)) (q (w 0x2bfa01bc0290cc6 0x2a44e2405d8012 0xcf417187d70556 0x2a61818141026e) (w 0x170c1238c1500d9 0x13a036c57d0b82 0x134c07e8099182a 0x1f5c01580811076)))) (q (q (q (w 0xb3c1798123024e 0x1a8433a80a900da 0x29dc49e86f10df6 0x1af4005891701e2) (w 0x1dbc2e185c10836 0xa4432857d0f36 0xa1c113821b0be2 0x1fb44408697102a)) (q (w 0x8b402b88830136 0x1702015c0370be6 0x220c028802b07fa 0xae01b857d0be2) (w 0x29da027c7c7125d 0x220430a85af013a 0x13cc29f837880a3 0x23c181895d06f6))) (q (q (w 0xb8c00c833d09f2 0x3e453a800b0fae 0x16f402783eb07da 0xb142eb85cb10ca) (w 0x19d437889031106 0x13e2be80510df6 0x1b631e897317ed 0x2060a2875f09ed)) (q (w 0xb8c3eb8bb30922 0x17b402788a100da 0x3e42eb8037044e 0x1bc4481862d10b2) (w 0x220440a828700a2 0xa42be809b0fda 0xac16288830b96 0x2a403489a0813b)))))) (q (q (q (q (q (w 0xb8c3eb8bb3066a 0x172445081df00da 0x18b442c80f9102a 0xb5c0b840a99106) (w 0x6743c587d704be 0x1af402783ed14ea 0x2742fc80a90b7a 0x19d435085d7006e)) (q (w 0x18b442c80f90df6 0xa1c02886f11206 0x26c3f68881102a 0x220c2e580290afa) (w 0x1d2027c02b058a 0x6401389cb0a0e 0x29d448b87d714ee 0x1e6c39f85bd0d7a))) (q (q (w 0x22bc16281090bd2 0x240c31688590dde 0x220414380510de2 0x220c2e588650afa) (w 0x2ecc040833480eb 0x77c03682e30fae 0x17e403a85c91142 0x216407c804f0436)) (q (w 0x14437889030c5a 0x22040d78815050e 0xa404d87ed0afa 0xb142eb85cb006e) (w 0x155a027c02b1106 0x13dc4d4851f14e6 0x18b442c897309ea 0x114c27a406d9106)))) (q (q (q (w 0x228403684f9011e 0x1b6441862d10b2 0x1b44a480110d79 0x19c4316885901f2) (w 0x176416288650df2 0x8c42fc84291106 0x14402e88288023 0x220402780110b5e)) (q (w 0xdc014809b0afa 0x4644189c70056 0x18403280630015 0xae14982948053) (w 0xa201bc5a910a5 0x2a027c46108be 0x1f1c2c64051862e 0x1f202ec57d0806))) (q (q (w 0x2f3a030c57d00d6 0x117c47c406383c2 0x1b62a3800a80cb 0xb4c166813d0669) (w 0x1f619280b880eb 0x20622e845b0051 0x170c2e4840307dd 0x180c22d8459011f)) (q (w 0xce0348032813b 0x5ac054c2470051 0x2a056c78b0d3e 0x1ee205ac5370a72) (w 0x2e600087bb0c52 0x2e43d6862d0f71 0x25604a80288173 0x27604081dd0139))))) (q (q (q (q (w 0x2ee188863710e9 0x2ec05ec00110ed 0x1f8403f87dc8183 0x171c3e3802e80ff) (w 0x83c11a800d00aa 0x360e681c90082 0x2852017c1450e79 0x844294041817e)) (q (w 0x8643d88c50002 0x2ae05585130901 0x2bc2054c2450151 0x2bc205fc4ab0dc6) (w 0xa2061c4ab125a 0x177438440c581ee 0x32e18688828193 0x215c43185211091))) (q (q (w 0x4e00980b0819b 0xa2058c2430051 0x22c01440cf88ae 0x34608080288117) (w 0xa2050c0a10051 0x3ec01440a38146 0xa607a802881a7 0x33a058c2410161)) (q (w 0x225c05840cf88aa 0x1f611f807c8163 0x21ea055c4530155 0x119206ac8630866) (w 0x21206bc3bb077a 0x190a042c57f0b02 0xbe3228b0d005e 0x200a06cc0970129)))) (q (q (q (w 0x18b43fb4007800e 0x376255893c81b7 0x37e30188990101 0x37c24f80410b19) (w 0x14fc29d800a8083 0x105c1e485f481bf 0x50400582110eae 0x26cc05889b505ee)) (q (w 0x2d432140b1833e 0x38632980b592e2 0x2a036c54500d9 0x21e0368451010e) (w 0x10c072c8d50c85 0x1912075c7390c9e 0x1d7439b40e581ca 0x2d400080eb0086))) (q (q (w 0xcac03640438c9e 0xea075c6430c8a 0x233a01dc5210a4a 0x108c00540f181fe) (w 0x3c434f84f109ea 0x1664008886e81e3 0x1cf2008c6131422 0xec424e864b0282)) (q (w 0x28404a40f38b1a 0x3de0d5811281eb 0x1ac03380491309 0x1944072855481f7) (w 0xc9c192800a81fb 0x82c0314101859a 0x41601688828207 0x2ca4083c0a90c11))))))))) (q (q (q (q (q (q (q (q (w 0x306c49783a30afa 0x42422989688213 0x220c01680c10c16 0x252016c7bb147a) (w 0x49c091803907da 0x24c0824039809e 0x4456e402d805a 0x182008c02d1102)) (q (w 0xdbc1d984210e96 0x1e5a030c6090102 0x18b404441058c52 0x32044c1050f2e) (w 0x132c079400d807e 0x2062be808100da 0x1f1c2e180550d51 0x185c3048a0900ba))) (q (q (w 0x163c2c68001005e 0x3941b3402f8afa 0x1c416f40558c9a 0xfc384800d01da) (w 0xb8c4d8403f8afa 0x1b4c481869500bb 0xec1f440ed8916 0x1abc135403b8502)) (q (w 0x25c04a80b3091e 0x1e42e482c70076 0xc0c196800b0f82 0x147c03f864b0b9e) (w 0x61c2c6839101da 0x4012857d0b1e 0xee40e800113ae 0x215c41c80d50f79)))) (q (q (q (w 0xec413884910c6 0x18340728617007e 0x42ff8601015e 0x163c0cc80810086) (w 0x15f402c80fd123a 0xadc02a80210126 0x20e401e88c68077 0x20740128849019a)) (q (w 0x22a4316881a807b 0x231c36a88a70dc2 0x148440d403f8916 0x239203fc8a706fe) (w 0x1b34383869500ba 0x22c445807f08ca 0x17240548107057e 0xcb400587c100f2))) (q (q (w 0x401f851f0c96 0x163c0cc858d0722 0x12b201fc81d0afa 0x20bc41688170a42) (w 0x16341c88001007e 0xe4401e89d70afa 0x4012857d0b1a 0x24c021803b0db6)) (q (w 0x15f42c781990102 0x154010805901fa 0x181c0174021856e 0x16436d862500c2) (w 0x6642c6891d01fa 0x8415b857d0b1e 0x10c3ae803c805f 0x1d042e1403b8002))))) (q (q (q (q (w 0x183401d800d00e2 0xadc02a8021005e 0xe440cc80810126 0x10c07e858d0b1e) (w 0x362be80590002 0x86006860b00b5 0x19c034810100e9 0xee3ae863a805f)) (q (w 0x25201ec0db1005 0x20b201fc04f018a 0x7ca02cc83d151e 0x1dba02ec20b03c2) (w 0x132402040618c52 0x403040418752 0x1863b5862d0eb2 0xf2034c62900f5))) (q (q (w 0x15f4064403b8076 0x1724211808e807b 0x1d6044867a80e3 0x19fa03cc0890cf9) (w 0x224341407b8112 0x224030868680ff 0x184044889c8103 0x1840448a648117)) (q (w 0x184044801e815f 0x1860408074803f 0x206a044c2e10295 0x13d2062c84f12c6) (w 0x15d2064c04f01a2 0x14ac26784ef0836 0xe402b40cd88a6 0xb3c55683e516ca)))) (q (q (q (w 0x50c5c8869901fe 0x2f40548453028a 0x1c6405180948073 0x2ab405e814108a6) (w 0x3fc01c8ba70152 0x39c0df82b880af 0x11b404a816f01d2 0x15c2fe860b08f2)) (q (w 0xc5c01782f103fa 0x76409b8141064e 0xe44ae8ba7155a 0x114c00080a9017a) (w 0x7645c1402f81fe 0x2cbc10085628073 0x160c34c89a903b2 0xbc229807307da))) (q (q (w 0x186c04a402f817a 0x1bc20f8a3880af 0x122037c64d11ae 0x2a2033c06b00ce) (w 0x166442740238046 0xb4314885680e7 0x30206ac043017b 0x206c26e858b0042)) (q (w 0x25a2010c0350b56 0x8601088530c9a 0xd6006851f0189 0x1c1c00c80470c86) (w 0x119436486cd0e16 0x206c1bf84b3107a 0x23740168021137e 0x1bb442b80d5109a)))))) (q (q (q (q (q (w 0x8434e40478042 0xed2062c0471012 0x18ac0038851006a 0x1194364870b0c5e) (w 0x12cc42b80c5107a 0x206c1bf80d5109a 0x23740168021137e 0x1f22003c0471012)) (q (w 0x1e010800712fe 0x1e00380931059 0x24c00380d50049 0x213c07287f0800f) (w 0x16cc40d864d0b3a 0x1f3442980bd0f5a 0x161402e4007800e 0xd605a89688043))) (q (q (w 0x11e3d680071461 0x212202ec001018d 0x17602e883d0c5a 0x1742578aa71645) (w 0x1714200851880bb 0x419581df040e 0x151c249829a816b 0x187c3f988d71232)) (q (w 0x1bfa05ec64d01ca 0x2f65ba80bd0e6e 0x10c46b806700dd 0x279a021c0bd16ea) (w 0x191402a8c0b0696 0x193402185a711ae 0x394381404396ea 0x1d0c5ba80430c9a)))) (q (q (q (w 0x3945194043904e 0x84c05b40558086 0x16341d383a3011e 0x19e000857d0b1e) (w 0x15602a864d0225 0x3602a800d0181 0x1cdc02187f101ed 0x12c0d4400d801a)) (q (w 0xc4c0608a69058a 0x18cc42b80ab08a6 0x2dfc43d81291006 0x135400688830c16) (w 0x10c2ce886c8087 0x10e0498a850f72 0x16a02ac3eb0015 0x1b2006c043001a))) (q (q (w 0x20c13340438f86 0x15602a85c480b7 0x2f5403d808314e1 0x19d437788af03d2) (w 0x1bc4350824f0df6 0x194c01a406f850e 0xc19f403592d2 0x19d437788af0616)) (q (w 0x9cc2c740038df6 0x24e1228bd2811f 0x2ae003859910a9 0xd43ae40b7909e) (w 0x1eb404d884e806b 0x1c42a85b10b32 0x3163178856817b 0x143ad40c78fee))))) (q (q (q (q (w 0xa3440480ab109e 0xa0c3ef828f0f5a 0x163e4800710aa 0x215414380091011) (w 0x1afc17e4009800e 0xac005825b131e 0x23c4d985fd010a 0x23bc0cf889f0282)) (q (w 0x8dc05e80b1052a 0x206c42780090fbe 0x21542d78599006e 0x28a4002827f000e) (w 0x2152002c00710aa 0x142004c0070b46 0x17a401b402b862a 0x215c01a885280a3))) (q (q (w 0xd6003885500a2 0x11a028ca0d018d 0x3143fb8329052a 0x67c4d287ac808f) (w 0x185437886a104fa 0x1fdc194823f000a 0x1f2442b82e3018a 0xd402e8809008e)) (q (w 0x144021800710aa 0x1854377870b135e 0xd402e8857000a 0x10c41e800710aa) (w 0x298a021c0510a3e 0x10c1b887ad0e22 0x3143fb823f0652 0x772021c00710aa)))) (q (q (q (w 0x1c40a2816716d6 0x17433b881a808f 0x213400388550972 0x10844f04051806a) (w 0x99457088a1030e 0x1bbc31788af0fee 0x215442b80050c2a 0xc0c02187df000e)) (q (w 0x54023896900a2 0x110403840478b0a 0x544b480470c96 0x2ec023c0b70b0a) (w 0x28340ef806c80a3 0x81c47340718e46 0x190403681df016a 0x10440d408581d6))) (q (q (w 0x1062d887ad0b5e 0xda047c18713c1 0x152431787f70e22 0x1c01a885710aa) (w 0x2ac42788550082 0xc643254037800e 0xdc31787f712d2 0x2734039403790ae)) (q (w 0xdc404821f107a 0x1c42a8035109a 0xe4c2f384188083 0x199c215883d0bd2) (w 0x22c374851f00da 0x1fc03c864b0c8a 0xc0f683030612 0x1f7c1ed82e700de))))))) (q (q (q (q (q (q (w 0x213c02189990096 0x3143fb88590e5a 0x172c379885105c6 0x12e430a86f10d42) (w 0x213401b8809051a 0x1e60038855006a 0x17142e180e306e5 0x1ac0ef832b1226)) (q (w 0x14602880ce80d7 0x2ae203fc5850cd9 0x1a84325824f010a 0x21c378810d0656) (w 0x20b440d80510082 0x129425a84b900ba 0xd4426800710aa 0x25a4188875d000a))) (q (q (w 0x10601b880905c6 0xc443ae803700d5 0xfe400e405d92d2 0x199c2ab848b0bd2) (w 0x25a432586450a3e 0x1be433886ef0e16 0x23ec0f686a1049e 0x240c00c83b905c6)) (q (w 0x1402086150de2 0x1c42a8035109a 0x192a00ec0371012 0x25a400e883d00da) (w 0x240c00c85cb00ba 0x1402086150de2 0xdc404800710aa 0x204347401d8496)))) (q (q (q (w 0x16c209804d015e 0x1e1c0a489cb031a 0x290c044833d0fbe 0x741818329065a) (w 0x25a43ae872d00ba 0x1bbc45788eb0496 0x1a8412786fb0cea 0x240c00c81ed0b96)) (q (w 0x10447d86150de2 0x1c42a8035109a 0xdc40482e3000a 0x25a4077875c803b) (w 0x25e406b8078809b 0x291c08885570916 0x233441e804d0a3e 0x25a4315875d0c52))) (q (q (w 0x19c4377870b11d6 0xb8c350824f0df2 0x240c00c801d1036 0x213400286150de2) (w 0x20240038855006a 0x1f7a026c041006e 0x2403c405b941a 0x18a45238111003e)) (q (w 0x93c37c86710c56 0x206c17188fb0d42 0x1bc44818019003a 0xd442680050c2a) (w 0xdc404800710aa 0x23c0c640098082 0x192c4cc83030842 0x28343ef85a3109e))))) (q (q (q (q (w 0x1343c380090a3e 0x172c02e801d1036 0x25a4188875d0032 0x22bc37889030496) (w 0x202402086150dde 0x1c42a8005006e 0x272c18580608013 0xd0c52181eb0fbe)) (q (w 0x1cb428f8553141a 0xb8c47d89690eba 0x1bec33a86ef115e 0xdc40480410c2a) (w 0x14240038855000a 0xd442680090a0e 0x1cb401380748033 0x1400388550082))) (q (q (w 0x213400485070a12 0x104013401d806a 0x7e002800710aa 0x20f4134806d00b5) (w 0x81400d8a6d0106 0x1d740a48081013e 0x1bbc38588af12d2 0x1a8412786fb0cea)) (q (w 0x215402086150de2 0x20241718005000e 0x1a1400e8503006e 0x142400c801f00f6) (w 0xd442680090a0e 0x236c014401b8e5a 0x17403e82010602 0x20f41cc8071021a)))) (q (q (q (w 0x1f7c246823f141a 0x82404080030262 0x6c1a18a430606 0x25a43ae8019003a) (w 0x1bbc38582e30496 0x10430a86fb0cea 0x215400280371012 0x240128047000e)) (q (w 0x1212001c311006a 0x77c025891700be 0x15f40058049021a 0x2334537883c8033) (w 0x7c03d86850032 0x1bc181864b0a3e 0x104c05b80430fbe 0x142428380510006))) (q (q (w 0x2427c80250a06 0x1a84385824f012e 0x10430a86f10dde 0xdc404872d05c6) (w 0x1c42a8035109a 0x25a4188875d000a 0x183c0288b788007 0x15f400187c90eba)) (q (w 0x34c02b40098622 0x1e1c03383a30332 0x206c4a0858d0b1e 0x8e449b810d096e) (w 0x15f43ae80030f92 0x9447980970622 0x1bc44758005096a 0x2134004882d0122)))))) (q (q (q (q (q (w 0x1f7c01b8809006a 0x1c42a89690086 0x147c4e080588007 0x1d74466832d0c96) (w 0x1bbc38583110afa 0x2134004882d0122 0x1f7c01b8809006a 0x1c42a89690086)) (q (w 0x250425b881a800b 0x6600388550afa 0xc443ae80fb0016 0x24437888eb004a) (w 0xd44268009105a 0x10c3ef80371012 0x14003885512d2 0x6c00c809c8037))) (q (q (w 0x1bc44758003000a 0x2441680250122 0x1c42a80430fbe 0xdc4048035109a) (w 0x215403989690622 0x2202001c857000e 0x18b40014005805a 0x16140494007801a)) (q (w 0xb4314800c8013 0x1814607400d8002 0x26a417781d905a6 0x6601581c10a22) (w 0x2d12003c00d000d 0x36003887f0136 0x1c43f892f1689 0x13c1f584f7084a)))) (q (q (q (w 0x6e441863112d2 0xe443a780230129 0x13c28f84e30916 0x7e0548094803b) (w 0x204c3ea828d11e1 0x25c16b82ef098a 0xfb4054809501e2 0x18d443f84f507ca)) (q (w 0x8e003804f0002 0xa0c05c800d0fd5 0x1c43f87d5148a 0x2fd447980a1001b) (w 0x25c08788eb0de2 0x1c41c887f1092 0xac29580a6804b 0x160c03280131156))) (q (q (w 0x431a8125004a 0x9e000801a8027 0xe4437c800d0185 0x23400e83750d02) (w 0x9c01582cf1156 0x160c1f680650a3e 0x431a887f012a 0x8c02788491072)) (q (w 0xe44052401d800e 0xa0c28f80c3017e 0x2a43ea87eb00ca 0x1c43f8239047e) (w 0xb540ef80de8053 0x9c0158065003a 0x2e0a00ec0010c6a 0xb60ef85c1081e))))) (q (q (q (q (w 0xb406f80291091 0x194013802b003a 0x431a858307da 0x7c01184f91072) (w 0x7602780010c6a 0xac37888ab0019 0x119c479890711d6 0x18d443f88390026)) (q (w 0x1c04b84f90002 0x642888038801b 0x3400e40139352 0x431a80230026) (w 0xac016800e801b 0xfb403280270286 0x3e00086350b06 0x21243f58283002d))) (q (q (w 0x13dc28f80df167e 0x2f343ea81df0802 0x13c43f88ab05aa 0x431a80a90166) (w 0x6c0154017800e 0x431a800f002e 0x2a45e6400f9072 0x13d401583e507da)) (q (w 0x3a00bc04f0382 0x18d400680170026 0x1c54b400d8002 0x18d4009c0f9068e) (w 0x5e1f685830002 0x5c0328b0b01bd 0xfb42c180010c6a 0x2c6c0138048802f)))) (q (q (q (w 0x560328015178e 0xa416780450b81 0x5401781451072 0x13e4000863500ca) (w 0x5c42483ed0b06 0x18d42c183ed0026 0x6c00540138002 0x49c08d869f00c6)) (q (w 0x15ac33140158c6a 0x2fc410885f30bea 0x3400d800b03be 0x5418382c501a2) (w 0x431a80130152 0x12c4434015800e 0x21fc00580ad008a 0x4c00080150c6a))) (q (q (w 0x28c0124015800e 0x123435387ea802f 0x5c04a80b3167e 0x241c27b88490a3e) (w 0x34409801507d6 0x2a427c887f009e 0x1c00086350026 0x7842c28102802b)) (q (w 0x560008635002a 0x3c0058b3f0065 0x1a7c5d68063007e 0x14c09381250a26) (w 0x18d400980a9002a 0x139c450400f8002 0x431a800f01a2 0x12d441c400f8026)))))))) (q (q (q (q (q (w 0x21fc58d89a910c6 0x4c27a4015800e 0x42009c3ed08be 0x22bc45b40178c52) (w 0x12ac00cc6ef11f6 0x212c40a87d701ba 0x18a403480051076 0x2bc2002c0070266)) (q (w 0x21245fa87eb0032 0x1443f87d51072 0x4cc0008459009e 0x40084005800e) (w 0x170c2be8b448033 0x48c0188501057e 0x276200dc00710fe 0x2a3404c803d156e))) (q (q (w 0x12c428580cd104e 0x2f8c4248bf51646 0x51c25287b90c36 0xcf419f86150366) (w 0x1a8435c86fb02ea 0x19ac35586ad0d62 0x2a402780950166 0x1c43f80010c6a)) (q (w 0xbc00284f0803b 0x2457286891222 0x18d45b2858503c2 0x29a443640058002) (w 0x49c002815f0b32 0x74450802107d6 0x2a406587eb0036 0x21fc16b80010c6a)))) (q (q (q (w 0x1600388130faa 0x22845b283eb1741 0x431a8b3f0013 0xafc19380548037) (w 0x25409180310a02 0x1f4004804f0036 0x431a80a9000a 0x32400a800c800b)) (q (w 0xbb417783e51142 0x362006c0010c6a 0x13dc00788f30286 0x20e402784f9002a) (w 0xf941be80210192 0x1417884c505e6 0x3443f86350152 0x3d2002c0070002))) (q (q (w 0x1fac004801b009e 0x1414682870faa 0x2a443f800d1026 0x5c00380010c6a) (w 0x18a400c40058002 0x13dc5b480948013 0x3602781450282 0x241c4428009001d)) (q (w 0x2c6c4d4800d0016 0x18c0ec804f01e2 0x1405682cf05a6 0x1c00086350152) (w 0x1400b8012800b 0xb1454640058002 0x3e4314887f1496 0x1c0008635000a))))) (q (q (q (w 0xcd2004c0010022 0x14cc1f5802b1742 0x16142e482df00fe 0x2405480d103c2) (w 0x431a800501fe 0xc31680768003 0x294a002c0070002 0x1c00080030c5a)) (q (w 0x212451f864a8013 0x1c2c1328a5b0606 0x18b443f8969115e 0x1c0c380010006) (w 0x16bc5308b228017 0xe4400586ef0c2a 0x1ee42c785dd125e 0xfa440982870012))) (w 0x1407087110afa 0x21fc01d89690fd6 0x1c00080030c5a 0xb)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1925339),(1,1785946),(2,16175161526),(3,249),(96,234),(1166,127008761110697),(1342,11275305081),(1350,16107143289),(1442,15436054649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1846902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (w 0x21fc2be891d14f9 0x1c00080030c5a 0x18b443f8005168a 0x2a3400380010006) (w 0x4001862d10fe 0xc1000e 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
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
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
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
  intro h50 h52 h58 h59 h61 h64 h76 h114 h119 h123 h125 h126
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4087,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1103 70),(R u70 Z1940 70),(R u121 Z2934 121)⟩,⟨⟨Z368,Z4166,Z368,Z368⟩,Z1376,Z2166,Z3376⟩,⟨Z625,(R Z1533 u126 126),Z2340,Z3873⟩,⟨(R Z894 u114 114),(R u50 Z1710 50),(R u121 Z2529 121),Z3994⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4108,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1191,(R u71 Z1997 71),(R (R Z3100 u116 116) u123 123)⟩,⟨(R u76 Z450 76),(R u76 Z1409 76),(R Z2221 u123 123),Z3564⟩,⟨(R u70 Z674 70),Z1569,Z2383,Z3911⟩,⟨Z935,Z1774,(R u52 Z2653 52),Z4033⟩⟩,⟨⟨⟨Z190,Z4126,Z190,Z190⟩,(R u121 Z1257 121),Z2048,Z3247⟩,⟨(R u76 Z506 76),Z1457,(R u76 Z2253 76),Z3656⟩,⟨(R u71 Z729 71),(R Z1612 u64 64),Z2422,Z3938⟩,⟨Z989,Z1826,(R (R Z2747 u119 119) u125 125),Z4050⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4144,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1321,(R u121 Z2109 121),(R Z3311 u126 126)⟩,⟨(R u76 Z569 76),Z1493,Z2276,Z3760⟩,⟨(R u65 Z824 65),Z1637,Z2466,Z3968⟩,⟨Z1048,Z1883,(R (R Z2805 u114 114) u126 126),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4093,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1118 7),(R u70 Z1947 70),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨(R u65 Z402 65),Z1384,Z2170,Z3384⟩,⟨Z633,Z1539,Z2345,Z3879⟩,⟨Z900,(R Z1742 u114 114),(R u52 (R u50 Z2554 50) 52),Z4000⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4112,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1198,Z2011,(R u61 (R u57 Z3106 57) 61)⟩,⟨(R u76 Z459 76),Z1414,Z2225,Z3572⟩,⟨Z682,Z1573,Z2409,Z3918⟩,⟨Z945,Z1780,(R u52 (R u50 Z2658 50) 52),Z4037⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4130 u126 126),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1263,Z2059,(R (R Z3262 u119 119) u123 123)⟩,⟨Z513,Z1471,(R u76 Z2258 76),Z3707⟩,⟨Z749,Z1617,Z2429,Z3948⟩,⟨(R Z1001 u116 116),Z1832,(R (R Z2752 u119 119) u125 125),Z4054⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4154,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1346 u25 25) u59 59),(R (R Z2141 u41 41) u58 58),Z3317⟩,⟨(R u76 Z576 76),Z1499,Z2313,Z3824⟩,⟨(R u65 Z832 65),(R u65 Z1673 65),Z2472,Z3974⟩,⟨(R u6 Z1069 6),Z1890,Z2859,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4099,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1144 71),Z1952,(R (R Z2998 u114 114) u126 126)⟩,⟨(R u65 Z409 65),Z1393,(R Z2195 u59 59),Z3415⟩,⟨(R u6 Z651 6),Z1547,Z2360,Z3897⟩,⟨Z916,Z1746,(R (R Z2644 u116 116) u123 123),Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4117,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1207,Z2025,(R u61 (R u57 Z3116 57) 61)⟩,⟨Z472,(R u76 Z1418 76),Z2231,Z3579⟩,⟨(R u7 Z703 7),Z1579,Z2413,Z3924⟩,⟨(R u52 Z958 52),Z1789,(R u52 (R u50 Z2662 50) 52),Z4042⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4135,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1303,(R u121 Z2093 121),Z3297⟩,⟨(R u76 Z557 76),(R Z1478 u125 125),Z2263,Z3716⟩,⟨(R u76 Z771 76),Z1623,Z2435,Z3954⟩,⟨Z1032,Z1847,Z2768,Z4059⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4158,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1360,Z2157,Z3331⟩,⟨Z609,Z1512,(R Z2325 u125 125),Z3859⟩,⟨Z845,(R u65 Z1682 65),Z2480,Z3978⟩,⟨(R u70 Z1089 70),(R Z1901 u69 69),(R (R Z2906 u116 116) u119 119),Z4078⟩⟩⟩,⟨⟨⟨⟨Z35,Z4103,Z35,Z35⟩,(R Z1158 u119 119),Z1979,Z3091⟩,⟨Z431,Z1405,Z2214,Z3472⟩,⟨(R u70 Z667 70),Z1564,(R Z2379 u126 126),Z3902⟩,⟨Z928,Z1760,(R u52 (R u50 Z2649 50) 52),(R Z4012 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4121 u126 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1249 121),Z2040,(R u61 (R u57 Z3123 57) 61)⟩,⟨(R Z496 u12 12),Z1423,Z2240,Z3616⟩,⟨(R u71 Z721 71),Z1587,Z2418,Z3934⟩,⟨Z980,Z1799,Z2732,(R Z4046 u126 126)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4139,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1317,(R u121 Z2102 121),Z3307⟩,⟨(R u76 Z561 76),Z1482,(R u76 Z2267 76),Z3724⟩,⟨Z789,Z1629,(R Z2458 u64 64),Z3961⟩,⟨Z1039,(R Z1851 u116 116),Z2783,Z4063⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4162,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1372 u123 123),Z2162,Z3355⟩,⟨Z616,(R Z1529 u126 126),Z2329,Z3863⟩,⟨(R u50 Z863 50),Z1698,Z2486,Z3987⟩,⟨(R u70 Z1097 70),(R u6 Z1921 6),(R (R Z2910 u116 116) u119 119),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4088 u126 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1105,(R u70 Z1941 70),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z370 1),(R Z4167 u126 126),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1379,Z2167,Z3378⟩,⟨(R Z627 u69 69),Z1534,Z2341,Z3874⟩,⟨(R Z896 u114 114),Z1720,(R u121 Z2531 121),Z3996⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4109,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1193,(R u71 Z1999 71),(R Z3101 u123 123)⟩,⟨(R u76 Z451 76),Z1410,(R Z2222 u123 123),Z3566⟩,⟨(R u70 Z676 70),Z1570,Z2387,Z3912⟩,⟨Z937,Z1775,(R u52 Z2655 52),Z4034⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4127,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1258 121),Z2049,(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,⟨(R u76 Z507 76),Z1460,Z2255,Z3683⟩,⟨(R u71 Z730 71),(R Z1613 u64 64),Z2424,Z3941⟩,⟨Z998,Z1827,(R (R Z2748 u119 119) u125 125),Z4051⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4145 u126 126),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1322,Z2117,(R Z3313 u126 126)⟩,⟨(R u76 Z570 76),Z1494,Z2304,Z3762⟩,⟨(R u65 Z826 65),Z1638,Z2468,Z3970⟩,⟨(R Z1051 u69 69),Z1884,Z2823,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4096,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1127 7),(R u70 Z1949 70),(R u121 Z2975 121)⟩,⟨(R u65 Z403 65),Z1386,(R (R Z2191 u41 41) u59 59),Z3385⟩,⟨(R u6 Z644 6),Z1540,Z2356,Z3881⟩,⟨Z903,(R Z1743 u114 114),Z2636,Z4003⟩⟩,⟨⟨⟨Z88,Z4113,Z88,Z88⟩,Z1200,Z2016,(R u61 (R u57 Z3110 57) 61)⟩,⟨(R u76 Z460 76),(R u76 Z1415 76),Z2226,Z3574⟩,⟨Z686,Z1575,Z2410,Z3920⟩,⟨Z947,Z1783,(R u52 (R u50 Z2659 50) 52),Z4038⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4131,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1269,Z2060,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨Z516,Z1475,(R u76 Z2259 76),Z3708⟩,⟨Z755,Z1618,Z2430,Z3950⟩,⟨(R Z1002 u116 116),Z1836,Z2753,Z4055⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4155,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1348 u25 25) u59 59),Z2154,Z3319⟩,⟨(R u76 Z577 76),Z1508,Z2315,Z3830⟩,⟨(R u65 Z835 65),(R u65 Z1676 65),Z2475,(R Z3975 u126 126)⟩,⟨(R u6 Z1074 6),Z1892,Z2900,(R Z4075 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4100 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1148 71),Z1958,Z3052⟩,⟨(R u65 Z411 65),Z1402,Z2201,Z3417⟩,⟨(R u6 Z653 6),Z1561,Z2362,Z3898⟩,⟨Z921,Z1751,(R (R (R Z2645 u116 116) u119 119) u123 123),Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4118,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1210,Z2028,(R u61 (R u57 Z3117 57) 61)⟩,⟨Z474,Z1419,Z2234,Z3613⟩,⟨(R u71 Z714 71),Z1581,Z2414,Z3928⟩,⟨(R u52 Z964 52),Z1794,(R u52 (R u50 Z2663 50) 52),Z4043⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4136,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1307,(R u121 Z2096 121),Z3298⟩,⟨(R u76 Z558 76),(R Z1479 u125 125),(R u76 Z2264 76),Z3718⟩,⟨(R u76 Z777 76),Z1624,Z2439,Z3956⟩,⟨Z1034,(R Z1848 u116 116),(R u50 Z2770 50),Z4060⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4159,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1365,Z2159,Z3333⟩,⟨Z610,Z1513,(R Z2326 u125 125),Z3860⟩,⟨(R u50 Z854 50),(R u65 Z1685 65),Z2482,Z3982⟩,⟨(R u70 Z1091 70),(R Z1904 u69 69),(R (R Z2907 u116 116) u119 119),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4104,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1163,(R u71 Z1988 71),Z3094⟩,⟨Z440,Z1406,(R Z2217 u123 123),Z3500⟩,⟨(R u70 Z668 70),Z1565,(R Z2380 u126 126),Z3906⟩,⟨Z929,Z1763,(R u52 (R u50 Z2650 50) 52),Z4013⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4122,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1251 121),Z2042,(R u61 (R u57 Z3124 57) 61)⟩,⟨(R u76 Z501 76),Z1428,Z2250,Z3619⟩,⟨(R u71 Z723 71),Z1590,Z2419,(R Z3935 u126 126)⟩,⟨Z982,Z1800,Z2733,Z4047⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4141,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1318,(R u121 Z2104 121),Z3308⟩,⟨(R u76 Z562 76),Z1485,(R u76 Z2268 76),Z3756⟩,⟨Z792,Z1633,(R Z2460 u64 64),Z3962⟩,⟨Z1041,Z1852,(R (R Z2800 u114 114) u126 126),Z4064⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4163 u126 126),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1373 u123 123),Z2163,Z3372⟩,⟨Z618,(R Z1530 u126 126),Z2330,Z3864⟩,⟨Z873,(R u50 Z1701 50),Z2487,Z3988⟩,⟨(R u70 Z1099 70),(R u6 Z1923 6),(R Z2911 u116 116),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4089,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1110,(R u70 Z1944 70),(R u121 Z2943 121)⟩,⟨(R u65 Z396 65),Z1380,Z2168,Z3380⟩,⟨(R Z628 u69 69),Z1535,Z2342,Z3875⟩,⟨(R Z897 u114 114),Z1721,(R u121 Z2532 121),Z3997⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4110,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1194,(R u71 Z2002 71),(R (R Z3102 u116 116) u123 123)⟩,⟨Z454,(R u76 Z1411 76),Z2223,Z3569⟩,⟨(R u70 Z677 70),Z1571,Z2388,Z3914⟩,⟨Z939,Z1777,(R u52 Z2656 52),Z4035⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4128,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1260 121),Z2051,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨(R u76 Z510 76),Z1466,(R u76 Z2256 76),Z3689⟩,⟨(R u71 Z732 71),Z1614,Z2425,Z3942⟩,⟨(R Z999 u116 116),Z1829,(R (R Z2750 u119 119) u125 125),Z4052⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4146,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2138 u41 41) u58 58),(R Z3314 u126 126)⟩,⟨(R u76 Z574 76),Z1496,Z2306,Z3763⟩,⟨(R u65 Z828 65),Z1639,Z2469,Z3971⟩,⟨(R Z1053 u69 69),Z1886,Z2824,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4097,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1139 71),(R u70 Z1950 70),(R u121 Z2976 121)⟩,⟨(R u65 Z405 65),Z1388,(R (R Z2193 u41 41) u59 59),Z3386⟩,⟨(R u6 Z648 6),Z1541,Z2357,Z3883⟩,⟨Z907,(R Z1744 u114 114),(R (R (R Z2641 u116 116) u119 119) u123 123),Z4004⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4114,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1202,Z2019,(R u61 (R u57 Z3111 57) 61)⟩,⟨(R u76 Z463 76),Z1416,Z2228,Z3575⟩,⟨(R u7 Z691 7),Z1576,Z2411,Z3921⟩,⟨Z950,Z1784,(R u52 (R u50 Z2660 50) 52),Z4039⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4132,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1291 u25 25) u58 58),Z2061,Z3295⟩,⟨Z526,(R Z1476 u125 125),Z2260,Z3710⟩,⟨(R Z760 u12 12),Z1620,Z2431,Z3951⟩,⟨(R Z1003 u116 116),Z1838,(R u50 Z2758 50),Z4057⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4156 u126 126),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1349,Z2155,Z3320⟩,⟨(R u76 Z578 76),Z1509,Z2317,Z3854⟩,⟨(R u65 Z837 65),(R u65 Z1679 65),Z2477,(R Z3976 u126 126)⟩,⟨(R u6 Z1076 6),Z1895,Z2901,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4101,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1150 71),(R u7 Z1965 7),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨Z417,Z1403,Z2203,Z3424⟩,⟨(R u70 Z661 70),Z1562,(R Z2376 u126 126),Z3900⟩,⟨Z925,Z1754,(R (R Z2646 u119 119) u123 123),Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4119,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1213,Z2034,(R u61 (R u57 Z3118 57) 61)⟩,⟨Z490,(R u76 Z1420 76),Z2235,Z3614⟩,⟨(R u71 Z717 71),Z1585,Z2415,Z3930⟩,⟨Z978,Z1795,(R u52 Z2664 52),Z4044⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4137,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1312,(R u121 Z2098 121),Z3299⟩,⟨(R u76 Z559 76),(R Z1480 u125 125),(R u76 Z2265 76),Z3719⟩,⟨(R u76 Z778 76),Z1626,Z2448,Z3958⟩,⟨Z1035,(R Z1849 u116 116),(R u50 Z2771 50),(R Z4061 u126 126)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4160 u126 126),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1370 u123 123),Z2160,Z3339⟩,⟨Z612,Z1518,(R Z2327 u125 125),Z3861⟩,⟨Z856,Z1687,Z2483,Z3984⟩,⟨(R u70 Z1093 70),(R u6 Z1918 6),(R (R Z2908 u116 116) u119 119),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4105,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1181,(R u71 Z1991 71),Z3097⟩,⟨(R Z442 u12 12),(R u76 Z1407 76),(R Z2219 u123 123),Z3546⟩,⟨(R u70 Z670 70),Z1566,(R Z2381 u126 126),Z3908⟩,⟨Z931,Z1772,(R u52 (R u50 Z2651 50) 52),Z4014⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4123,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u121 Z1252 121),Z2043,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u76 Z503 76),Z1455,Z2251,Z3620⟩,⟨(R u71 Z726 71),(R Z1609 u64 64),Z2420,(R Z3936 u126 126)⟩,⟨Z983,Z1804,Z2736,Z4048⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4142,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1319,(R u121 Z2106 121),Z3309⟩,⟨(R u76 Z564 76),Z1488,(R u76 Z2269 76),Z3758⟩,⟨(R u1 Z795 1),Z1634,Z2462,Z3964⟩,⟨Z1043,Z1880,(R (R Z2801 u114 114) u126 126),Z4067⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4164,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1374 u123 123),Z2164,Z3373⟩,⟨Z619,(R Z1531 u126 126),Z2332,Z3866⟩,⟨Z876,Z1704,(R u121 Z2525 121),Z3990⟩,⟨(R u70 Z1100 70),(R u70 Z1935 70),(R u121 Z2932 121),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4090,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1116 7),(R u70 Z1946 70),(R u121 Z2944 121)⟩,⟨(R u65 Z399 65),Z1382,Z2169,Z3382⟩,⟨(R Z630 u69 69),Z1538,Z2343,Z3876⟩,⟨Z898,Z1730,(R Z2537 u114 114),Z3998⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4111 u126 126),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1196,(R Z2005 u119 119),(R (R Z3103 u116 116) u123 123)⟩,⟨Z457,Z1412,Z2224,Z3570⟩,⟨(R u70 Z679 70),Z1572,Z2389,Z3916⟩,⟨Z942,Z1778,(R u52 Z2657 52),Z4036⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4129,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1261 121),Z2054,(R (R Z3260 u123 123) u125 125)⟩,⟨Z512,Z1468,Z2257,Z3696⟩,⟨Z739,Z1616,Z2427,Z3946⟩,⟨(R Z1000 u116 116),Z1830,(R Z2751 u125 125),Z4053⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4153,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2140 u41 41) u58 58),(R Z3316 u126 126)⟩,⟨(R u76 Z575 76),Z1497,Z2311,Z3823⟩,⟨(R u65 Z830 65),(R u65 Z1670 65),Z2471,Z3972⟩,⟨(R Z1056 u69 69),Z1889,Z2828,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4098,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1142 71),(R u70 Z1951 70),(R u121 Z2982 121)⟩,⟨(R u65 Z408 65),Z1390,(R (R Z2194 u41 41) u59 59),Z3412⟩,⟨(R u6 Z650 6),Z1543,Z2359,Z3896⟩,⟨Z913,(R Z1745 u114 114),(R (R (R Z2642 u116 116) u119 119) u123 123),Z4006⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4115,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1204,Z2022,(R u61 (R u57 Z3112 57) 61)⟩,⟨Z466,(R u76 Z1417 76),Z2229,Z3578⟩,⟨(R u7 Z694 7),Z1578,Z2412,Z3922⟩,⟨Z951,Z1786,(R u52 (R u50 Z2661 50) 52),Z4040⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4134,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1292 u25 25) u58 58),Z2062,Z3296⟩,⟨(R u76 Z554 76),(R Z1477 u125 125),(R u76 Z2262 76),Z3713⟩,⟨Z769,Z1622,Z2433,Z3952⟩,⟨Z1031,(R Z1846 u116 116),(R u50 Z2764 50),Z4058⟩⟩,⟨⟨⟨Z315,Z4157,Z315,Z315⟩,Z1354,Z2156,Z3321⟩,⟨(R u76 Z579 76),Z1510,(R Z2323 u125 125),Z3858⟩,⟨Z840,(R u65 Z1681 65),Z2479,Z3977⟩,⟨(R u70 Z1086 70),(R Z1900 u69 69),Z2905,Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4102,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1153 71),(R u7 Z1976 7),Z3090⟩,⟨Z421,(R u76 Z1404 76),Z2211,Z3427⟩,⟨(R u70 Z664 70),Z1563,(R Z2378 u126 126),Z3901⟩,⟨Z926,Z1757,(R u52 (R u50 Z2648 50) 52),(R Z4011 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4120,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1246 121),Z2038,(R u61 (R u57 Z3122 57) 61)⟩,⟨Z493,(R u76 Z1421 76),Z2237,Z3615⟩,⟨(R u71 Z720 71),Z1586,Z2416,Z3932⟩,⟨Z979,Z1798,(R u52 Z2665 52),Z4045⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4138 u126 126),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1316,(R u121 Z2100 121),Z3300⟩,⟨(R u76 Z560 76),Z1481,Z2266,Z3722⟩,⟨(R u76 Z784 76),Z1627,(R Z2456 u64 64),Z3960⟩,⟨Z1037,(R Z1850 u116 116),Z2782,Z4062⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4161,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1371 u123 123),Z2161,Z3341⟩,⟨Z613,Z1519,(R Z2328 u125 125),Z3862⟩,⟨(R u50 Z860 50),Z1693,Z2485,Z3986⟩,⟨(R u70 Z1095 70),(R u6 Z1920 6),(R Z2909 u119 119),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4107,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1186,(R u71 Z1993 71),(R (R Z3099 u116 116) u123 123)⟩,⟨(R Z443 u12 12),Z1408,(R Z2220 u123 123),Z3563⟩,⟨(R u70 Z673 70),Z1567,Z2382,Z3910⟩,⟨Z933,Z1773,(R u52 Z2652 52),Z4032⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4124,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u121 Z1255 121),Z2045,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u76 Z504 76),Z1456,Z2252,Z3647⟩,⟨(R u71 Z727 71),(R Z1610 u64 64),Z2421,Z3937⟩,⟨Z985,Z1821,Z2745,Z4049⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4143,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1320,(R u121 Z2107 121),Z3310⟩,⟨(R u76 Z566 76),Z1492,Z2270,Z3759⟩,⟨(R u65 Z821 65),Z1635,Z2464,Z3967⟩,⟨Z1045,Z1881,(R (R Z2804 u114 114) u126 126),Z4068⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4165 u126 126),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1375,Z2165,Z3375⟩,⟨Z622,(R Z1532 u126 126),Z2335,Z3868⟩,⟨Z882,(R u50 Z1707 50),(R u121 Z2528 121),Z3992⟩,⟨(R u70 Z1102 70),(R u70 Z1938 70),(R u121 Z2933 121),Z4086⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
