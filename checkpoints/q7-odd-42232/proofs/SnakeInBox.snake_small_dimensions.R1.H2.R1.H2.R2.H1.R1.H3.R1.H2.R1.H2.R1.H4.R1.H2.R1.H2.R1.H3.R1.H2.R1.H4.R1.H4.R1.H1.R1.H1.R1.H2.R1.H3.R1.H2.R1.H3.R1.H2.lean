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
private def s2172568 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12215001142) (lf 286739) (lf 286739)) (lf 15906218149) (lf 129206509461699) (lf 69826438324327)) (node (node (lf 139273) (lf 116560715481146) (lf 139273) (lf 139273)) (lf 101717107859607) (lf 1531272257522401300) (lf 17249067257)) (node (lf 10404368998033204142098) (lf 12685107381) (lf 999920078253867210) (lf 3424565)) (node (lf 3557072931) (lf 1450199766641705027) (lf 12986944728738600517664) (lf 3383707))) (node (node (node (lf 303109) (lf 15436226662) (lf 303109) (lf 303109)) (lf 855780697969082534) (lf 15906513101) (lf 1859763)) (node (node (lf 10403111059) (lf 136352327729216) (lf 10403111059) (lf 10403111059)) (lf 66524816023605) (lf 122610110881991) (lf 141303956250849)) (node (lf 4093878293) (lf 35738356211743) (lf 14832853205) (lf 3391811)) (node (lf 56628540203047) (lf 112713432342723) (lf 15772442787) (lf 14362386518))) (node (node (node (lf 7379454313395251101828) (lf 123156577386536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12550840499) (lf 14966972615) (lf 140754200232120)) (node (node (lf 14295670933) (lf 131955623329876) (lf 14295670933) (lf 14295670933)) (lf 136901614280873) (lf 53332287332425) (lf 3383707)) (node (lf 10805829787) (lf 105015911309471) (lf 69825498701911) (lf 3408215)) (node (lf 26940786663461) (lf 118210990497987) (lf 8121098343) (lf 12080021511))) (node (node (node (lf 253969) (lf 131953475846196) (lf 253969) (lf 253969)) (lf 99517816152213) (lf 8855446076609906966672) (lf 16443482301)) (node (node (lf 12416376981) (lf 126458870415456) (lf 12416376981) (lf 12416376981)) (lf 105015911276699) (lf 16711885013) (lf 3162391)) (node (lf 15100813469) (lf 11806208974138999439392) (lf 122610245099727) (lf 3285391)) (node (lf 129204361715875) (lf 119310502125765) (lf 129758144512170) (lf 15033491552)))) (node (node (node (node (lf 1335429) (lf 12886089792) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 1053955576194228418) (lf 1974385)) (node (node (lf 1187977) (lf 126456320278586) (lf 1187977) (lf 1187977)) (lf 855785096552530070) (lf 8117540287063797563540) (lf 141304358969585)) (node (lf 102814874558611) (lf 106115557138589) (lf 999919527894007962) (lf 3408183)) (node (lf 95119098552483) (lf 15235326147) (lf 141302345490653) (lf 1106053))) (node (node (node (lf 1351813) (lf 16107315312) (lf 1351813) (lf 1351813)) (lf 91882494582086001678942224) (lf 8707854109071898132676) (lf 16712114389)) (node (node (lf 7748434236364146507923) (lf 119860189937736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639157) (lf 122609976533143) (lf 9482770504547611443392)) (node (lf 10537361557) (lf 69823216705591) (lf 15101305045) (lf 3260743)) (node (lf 127004935774371) (lf 918844288368394372) (lf 1892455) (lf 15435874309))) (node (node (node (lf 630829) (lf 136350717116456) (lf 630829) (lf 630829)) (lf 12282388643) (lf 53331750395977) (lf 876635)) (node (node (lf 47832447049751) (lf 123159664394326) (lf 47832447049751) (lf 47832447049751)) (lf 16711688377) (lf 119311441764553) (lf 3244301)) (node (lf 10671579287) (lf 140200551833775) (lf 69825364451415) (lf 3359067)) (node (lf 97318121824393) (lf 127008023060679) (lf 925737) (lf 12483354682))) (node (node (node (lf 647199) (lf 105565330604086) (lf 647199) (lf 647199)) (lf 9002857885867424759972) (lf 14295916739) (lf 140753864720572)) (node (node (lf 10805747849) (lf 139653010145376) (lf 10805747849) (lf 10805747849)) (lf 855787295844221082) (lf 16711885001) (lf 3326231)) (node (lf 1335331) (lf 141300197744801) (lf 140202699612319) (lf 3375481)) (node (lf 1053937981860438178) (lf 936859236700815496) (lf 1941613) (lf 15704580202)))) (node (node (node (node (lf 1597575) (lf 14228267092) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 5436448837) (lf 132506990543024)) (node (node (lf 1204243) (lf 139650460008506) (lf 1204243) (lf 1204243)) (lf 1515577) (lf 9003002018649834291348) (lf 141304358904001)) (node (lf 120407194820755) (lf 12685058221) (lf 51133398294605) (lf 3391803)) (node (lf 774711505958748292) (lf 15235375299) (lf 8302034753247350751392) (lf 12080021509))) (node (node (node (lf 319495) (lf 17046839422) (lf 319495) (lf 319495)) (lf 106114751766697) (lf 6375989319) (lf 16443416757)) (node (node (lf 10182836931262867980292) (lf 131954818023496) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 136902151184567) (lf 999917328870719638) (lf 3219847)) (node (lf 12684894365) (lf 106115691405471) (lf 14832803997) (lf 3211601)) (node (lf 127005338427555) (lf 47834058006599) (lf 15503999142) (lf 16107217008))) (node (node (node (lf 1679505) (lf 105565196386356) (lf 1679505) (lf 1679505)) (lf 6863008549520194945170) (lf 114912858317001) (lf 17248985325)) (node (node (lf 12282159251) (lf 136353804124246) (lf 12282159251) (lf 12282159251)) (lf 11584834534455803985946) (lf 15101272279) (lf 3211535)) (node (lf 14966579351) (lf 9371806279240076607646) (lf 123710025195727) (lf 3375457)) (node (lf 828759099802173576) (lf 127008023109831) (lf 8121098313) (lf 13422878792))) (node (node (node (lf 1695889) (lf 119858981978166) (lf 1695889) (lf 1695889)) (lf 9002857885867424645268) (lf 14430134419) (lf 8523604031)) (node (node (lf 14564139157) (lf 139653412798566) (lf 14564139157) (lf 14564139157)) (lf 1548349) (lf 122610379350227) (lf 3211559)) (node (lf 12013838499) (lf 7121298999747529801888) (lf 8265145767599913156766) (lf 3473785)) (node (lf 11879686315) (lf 1663051) (lf 132507057873069) (lf 16644104312)))) (node (node (node (node (lf 873787397950718084) (lf 14630920282) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819243183) (lf 14832738507) (lf 2007267)) (node (node (lf 10134659219) (lf 119859653066816) (lf 10134659219) (lf 10134659219)) (lf 35737953558569) (lf 1540279456911376406) (lf 17249018049)) (node (lf 981871590655615122) (lf 35738356244535) (lf 12839352759550854397980) (lf 3440961)) (node (lf 30239724216359) (lf 5704818755) (lf 15772475619) (lf 12483338298))) (node (node (node (lf 1368199) (lf 105564391079976) (lf 1368199) (lf 1368199)) (lf 7084346957107568115856) (lf 14027448519) (lf 140754200461528)) (node (node (lf 117108525670547) (lf 119860995244116) (lf 117108525670547) (lf 117108525670547)) (lf 106115288703145) (lf 66526426882133) (lf 3449251)) (node (lf 14832607389) (lf 140200686117047) (lf 53332690034767) (lf 3473749)) (node (lf 8486285992611741450374) (lf 56630687948871) (lf 925799) (lf 17046741118))) (node (node (node (lf 1417373) (lf 119858847760436) (lf 1417373) (lf 1417373)) (lf 1387139475112755220) (lf 123709085556937) (lf 17248919741)) (node (node (lf 14429905047) (lf 128657491050586) (lf 14429905047) (lf 14429905047)) (lf 103916399648939) (lf 123709622493385) (lf 3326223)) (node (lf 53330676293661) (lf 96716463925156082222497824) (lf 140202833862871) (lf 3514795)) (node (lf 102815948431523) (lf 44535120453701) (lf 130307900334251) (lf 14362402902))) (node (node (node (lf 1433759) (lf 136351656640566) (lf 1433759) (lf 1433759)) (lf 1396149973103861782) (lf 1744981) (lf 17181958334)) (node (node (lf 972878684649324680) (lf 136355548954736) (lf 972878684649324680) (lf 972878684649324680)) (lf 35738221977629) (lf 121510733439131) (lf 3260721)) (node (lf 12013887651) (lf 9445602264933327044768) (lf 9371950412022486253726) (lf 3195259)) (node (lf 11879686309) (lf 120410282221763) (lf 16175177901) (lf 11275477032))))) (node (node (node (node (node (lf 548899) (lf 12482723857) (lf 548899) (lf 548899)) (lf 15906349229) (lf 129207314800843) (lf 69826438291535)) (node (node (lf 270353) (lf 117660227125306) (lf 270353) (lf 270353)) (lf 105015642841239) (lf 121510330671253) (lf 17249067249)) (node (lf 10404369013426501156891) (lf 12685107373) (lf 999920078253867162) (lf 3506485)) (node (lf 29140078370853) (lf 13356277955) (lf 12986944728738332016672) (lf 3441023))) (node (node (node (lf 565253) (lf 15704342545) (lf 565253) (lf 565253)) (lf 1450033) (lf 14832738501) (lf 1728691)) (node (node (lf 14161207443) (lf 139650862661696) (lf 14161207443) (lf 14161207443)) (lf 66524279119913) (lf 122610110881943) (lf 141303956250817)) (node (lf 6241361941) (lf 69823350956087) (lf 121510733455517) (lf 3162439)) (node (lf 88859811084653856798556166) (lf 117111478853827) (lf 1053968771877191842) (lf 14630469637))) (node (node (node (lf 237585) (lf 126455112319016) (lf 237585) (lf 237585)) (lf 12148170915) (lf 999913480378728646) (lf 1040491)) (node (node (lf 7822230220957683957892) (lf 136353669906516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16711622837) (lf 66526963769429) (lf 3260681)) (node (lf 10805829783) (lf 140200551866551) (lf 53332690001951) (lf 3424599)) (node (lf 3288670247) (lf 127007083520195) (lf 8121016361) (lf 12080701492))) (node (node (node (lf 385041) (lf 136351522422836) (lf 385041) (lf 385041)) (lf 103916265447573) (lf 8855446076609772716176) (lf 15906611389)) (node (node (lf 14563860629) (lf 128657893703776) (lf 14563860629) (lf 14563860629)) (lf 105015911211163) (lf 136904298930377) (lf 3211543)) (node (lf 123708011454621) (lf 106115691421857) (lf 140202699612375) (lf 3342703)) (node (lf 129205167055019) (lf 119311039013063) (lf 129758144315562) (lf 15435874311)))) (node (node (node (node (lf 1597573) (lf 13422362641) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 1053962173398221003) (lf 141303419117745)) (node (node (lf 1319057) (lf 128655343566906) (lf 1319057) (lf 1319057)) (lf 828762948696850582) (lf 9003002018649834406036) (lf 141304358969569)) (node (lf 120407060603027) (lf 12953559221) (lf 1810525) (lf 3424567)) (node (lf 99517145063587) (lf 13624729795) (lf 123710025179297) (lf 1089553))) (node (node (node (lf 1613957) (lf 16643981329) (lf 1613957) (lf 1613957)) (lf 106114751783081) (lf 1695823) (lf 16712114357)) (node (node (lf 1220629) (lf 123158724870216) (lf 1220629) (lf 1220629)) (lf 136901614297269) (lf 999917878962176198) (lf 3162371)) (node (lf 12684861595) (lf 69823216672815) (lf 15101305037) (lf 3342663)) (node (lf 100617059377319) (lf 954875284410613892) (lf 61029808136231) (lf 15436128358))) (node (node (node (lf 9887797121271134814212) (lf 139649252048936) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12282388627) (lf 62128917192781) (lf 876603)) (node (node (lf 10256632915856606773254) (lf 126458199326806) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 16711622825) (lf 136903762043093) (lf 3260685)) (node (lf 12819095707) (lf 140200551833759) (lf 69825364418639) (lf 3391835)) (node (lf 6789194545579406164104) (lf 118211393151171) (lf 991305) (lf 12885426183))) (node (node (node (lf 9961593105864873607174) (lf 109963377180726) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 9002857885867424759956) (lf 14295916691) (lf 140753327849660)) (node (node (lf 12416458901) (lf 128658296356966) (lf 12416458901) (lf 12416458901)) (lf 855787295844155546) (lf 9150593986187843240136) (lf 3162395)) (node (lf 2617548835) (lf 141300197728441) (lf 140202699579599) (lf 3408249)) (node (lf 3288703019) (lf 972888033719779464) (lf 7584194667) (lf 16107044871)))) (node (node (node (node (lf 1335443) (lf 14362001425) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 6241787981) (lf 1153054011597390000)) (node (node (lf 1543675923) (lf 109964048269376) (lf 1543675923) (lf 1543675923)) (lf 35737953558581) (lf 1761367) (lf 141304358772929)) (node (lf 120409073901723) (lf 12685058205) (lf 51133398294557) (lf 3350935)) (node (lf 810742502000967812) (lf 8338874188302428700867) (lf 9445746397716005191840) (lf 12080685108))) (node (node (node (lf 581639) (lf 98967321215016) (lf 581639) (lf 581639)) (lf 132503030833321) (lf 7449731143) (lf 2039929)) (node (node (lf 10537312403) (lf 136352864600136) (lf 10537312403) (lf 10537312403)) (lf 12416639145) (lf 1777753) (lf 3227907)) (node (lf 14832378013) (lf 140200686117051) (lf 8265136760400524181660) (lf 3375445)) (node (lf 127005875298467) (lf 56630687899719) (lf 127008761233574) (lf 16643981317))) (node (node (node (lf 1286277) (lf 109963242962996) (lf 1286277) (lf 1286277)) (lf 1482805) (lf 123709085573321) (lf 17248985309)) (node (node (lf 14429642899) (lf 139652339056726) (lf 14429642899) (lf 14429642899)) (lf 105016045559987) (lf 136903762043081) (lf 3244303)) (node (lf 14966841503) (lf 1581121) (lf 140202833862875) (lf 3408225)) (node (lf 828759099802157192) (lf 7896134315035445444742) (lf 8121098281) (lf 14227767303))) (node (node (node (lf 1302663) (lf 126456051843126) (lf 1302663) (lf 1302663)) (lf 1499191) (lf 14698569923) (lf 1720444884026638398)) (node (node (lf 14564139169) (lf 131957099724906) (lf 14564139169) (lf 14564139169)) (lf 35738222026805) (lf 122610379350219) (lf 3309863)) (node (lf 11476983971) (lf 9445602264933595545776) (lf 9371954918371161194654) (lf 3506553)) (node (lf 11611234469) (lf 12175328513094859710530) (lf 15906726093) (lf 17046683655)))) (node (node (node (node (lf 1089541) (lf 15033171985) (lf 1089541) (lf 1089541)) (lf 11745452199) (lf 15906480331) (lf 2007251)) (node (node (lf 10403094675) (lf 126456722931776) (lf 10403094675) (lf 10403094675)) (lf 66524816023607) (lf 12617996333166656798742) (lf 17248952545)) (node (lf 981886983818403986) (lf 35738356244511) (lf 123709890978005) (lf 3506497)) (node (lf 56628540153895) (lf 46734412161093) (lf 15504007363) (lf 12885991488))) (node (node (node (lf 1630343) (lf 109962437656616) (lf 1630343) (lf 1630343)) (lf 8855234388183685070992) (lf 14966989007) (lf 140754200461496)) (node (node (lf 117110136283283) (lf 123159530176596) (lf 117110136283283) (lf 117110136283283)) (lf 12953526453) (lf 53332287348809) (lf 3482023)) (node (lf 8117414157133615939732) (lf 140200686117039) (lf 69825498701915) (lf 3490133)) (node (lf 8486322021408760414342) (lf 98531217785703672605851654) (lf 991335) (lf 1187975))) (node (node (node (lf 1679517) (lf 123157382692916) (lf 1679517) (lf 1679517)) (lf 11363464596172608667668) (lf 132505178579145) (lf 17248788669)) (node (node (lf 118209782145171) (lf 131956025983066) (lf 118209782145171) (lf 118209782145171)) (lf 103916399648923) (lf 15101272277) (lf 3522835)) (node (lf 12953329823) (lf 11806208975238779568176) (lf 123710025162911) (lf 3391845)) (node (lf 129204227498147) (lf 48933703852103) (lf 130307900137643) (lf 14630469639))) (node (node (node (lf 1695903) (lf 139650191573046) (lf 1695903) (lf 1695903)) (lf 1396146674501730326) (lf 51132995510293) (lf 140754602934462)) (node (node (lf 972878685320429704) (lf 139654083887216) (lf 972878685320429704) (lf 972878685320429704)) (lf 106115557187757) (lf 121510733373595) (lf 3309873)) (node (lf 15235113123) (lf 9445602263833815416992) (lf 1843297) (lf 3219847)) (node (lf 12685025453) (lf 129206375243971) (lf 1080994218401956012) (lf 12080021521))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12483436602) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488486564) (lf 129207314768067) (lf 69826438291503)) (node (node (lf 401425) (lf 119859250413626) (lf 401425) (lf 401425)) (lf 105015642742935) (lf 134704470204565) (lf 17249067233)) (node (lf 87421711769747) (lf 12685107357) (lf 999920078253801626) (lf 3522869)) (node (lf 3557105701) (lf 13624713411) (lf 12986944727638820388896) (lf 3539327))) (node (node (node (lf 1122437) (lf 15704662122) (lf 1122437) (lf 1122437)) (lf 62126769446957) (lf 15906480325) (lf 134155586912434)) (node (node (lf 12013756563) (lf 116561655005256) (lf 12013756563) (lf 12013756563)) (lf 66524816023593) (lf 122609976631447) (lf 141303956119745)) (node (lf 6241624093) (lf 69823350956079) (lf 14832853197) (lf 3211591)) (node (lf 96218610196643) (lf 117111747289283) (lf 565285) (lf 14630821978))) (node (node (node (lf 368657) (lf 128654135607336) (lf 368657) (lf 368657)) (lf 12148170899) (lf 1712209) (lf 1040475)) (node (node (lf 1237015) (lf 139652204838996) (lf 1237015) (lf 1237015)) (lf 12953526441) (lf 66526426865737) (lf 3178765)) (node (lf 12819112095) (lf 140200551866543) (lf 69825498701903) (lf 3490135)) (node (lf 97318121824421) (lf 118211393167559) (lf 991345) (lf 12214255623))) (node (node (node (lf 647185) (lf 139650057355316) (lf 647185) (lf 647185)) (lf 103915996881045) (lf 14430150867) (lf 140753864851676)) (node (node (lf 14563942551) (lf 131956428636256) (lf 14563942551) (lf 14563942551)) (lf 102816351084699) (lf 15101272265) (lf 3227927)) (node (lf 15101075617) (lf 106115691389105) (lf 122610245099679) (lf 3482023)) (node (lf 129205167022243) (lf 972891882211819716) (lf 1062978719843958954) (lf 15436144742)))) (node (node (node (node (lf 1204359) (lf 13422960712) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 1679437) (lf 140753663525072)) (node (node (lf 1450129) (lf 131953878499386) (lf 1450129) (lf 1450129)) (lf 855785096552431766) (lf 9002984002601856041108) (lf 141304358969537)) (node (lf 120409073885339) (lf 12953559213) (lf 53332555817045) (lf 3506487)) (node (lf 99517413499043) (lf 14161600707) (lf 141302345474265) (lf 1187973))) (node (node (node (lf 73735) (lf 16644186232) (lf 73735) (lf 73735)) (lf 132503030849705) (lf 5436465223) (lf 2007253)) (node (node (lf 46732801122323) (lf 126457259802696) (lf 46732801122323) (lf 46732801122323)) (lf 106115288719529) (lf 999917878962176150) (lf 3187075)) (node (lf 14832345243) (lf 106115691405495) (lf 15101304989) (lf 3457353)) (node (lf 127005338443943) (lf 1630279) (lf 127008828350631) (lf 15704342533))) (node (node (node (lf 1286289) (lf 100067638165556) (lf 1286289) (lf 1286289)) (lf 12550824099) (lf 62128917192777) (lf 745531)) (node (node (lf 10256777031044682629126) (lf 128657222615126) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 9150449853405433594024) (lf 14564384981) (lf 3293453)) (node (lf 14966579355) (lf 7084410014100092207262) (lf 69825364418591) (lf 3277149)) (node (lf 792726454291169416) (lf 127007486173379) (lf 991273) (lf 12886007872))) (node (node (node (lf 1302673) (lf 116560447045686) (lf 1302673) (lf 1302673)) (lf 9002839869819446395028) (lf 14698602707) (lf 134156258083004)) (node (node (lf 14563942549) (lf 131956831289446) (lf 14563942549) (lf 14563942549)) (lf 846779546229620890) (lf 1794139) (lf 3195163)) (node (lf 11208532131) (lf 141300197728417) (lf 140202699579551) (lf 3424633)) (node (lf 3288703013) (lf 972891882211819656) (lf 16175177963) (lf 16107233392)))) (node (node (node (node (lf 1597587) (lf 14362484822) (lf 1597587) (lf 1597587)) (lf 11879702699) (lf 14027432139) (lf 140753663295664)) (node (node (lf 1812127763) (lf 116561118134336) (lf 1812127763) (lf 1812127763)) (lf 31339772813353) (lf 1540282755513507910) (lf 17249018097)) (node (lf 120409073868947) (lf 7084401006900703232156) (lf 53332555767885) (lf 3375425)) (node (lf 1368103) (lf 1613893) (lf 9445746397715736690848) (lf 12214255621))) (node (node (node (lf 1122439) (lf 100066832859176) (lf 1122439) (lf 1122439)) (lf 132504104607917) (lf 7449862223) (lf 206716306915384)) (node (node (lf 12147925139) (lf 139651399532616) (lf 12147925139) (lf 12147925139)) (lf 136901614297257) (lf 53332287348821) (lf 3350935)) (node (lf 12684861589) (lf 106115691372719) (lf 1826911) (lf 3391829)) (node (lf 127005875364007) (lf 47834057990211) (lf 15503769766) (lf 16644087928))) (node (node (node (lf 1417349) (lf 116560312827956) (lf 1417349) (lf 1417349)) (lf 1387141674337476644) (lf 132505178595529) (lf 17248985277)) (node (node (lf 12282224791) (lf 123159932829786) (lf 12282224791) (lf 12282224791)) (lf 105016045559979) (lf 14564384969) (lf 3260687)) (node (lf 1318945) (lf 35738356260897) (lf 123710025195679) (lf 3440993)) (node (lf 102816082665643) (lf 8486466157489704943750) (lf 8120770601) (lf 14228185172))) (node (node (node (lf 1433735) (lf 128655075131446) (lf 1433735) (lf 1433735)) (lf 34638307581975) (lf 14698569875) (lf 141304358756543)) (node (node (lf 828750302433935496) (lf 136355146301546) (lf 828750302433935496) (lf 828750302433935496)) (lf 35738222026797) (lf 122610379350171) (lf 3211569)) (node (lf 12013854883) (lf 9445602264933595545760) (lf 9371954918371161129118) (lf 3539321)) (node (lf 12684992683) (lf 120410416455883) (lf 15906726061) (lf 17046757502)))) (node (node (node (node (lf 73733) (lf 15033573472) (lf 73733) (lf 73733)) (lf 12819226795) (lf 14027432133) (lf 2007219)) (node (node (lf 12013707411) (lf 128655746220096) (lf 12013707411) (lf 12013707411)) (lf 66524279136297) (lf 1540282755446259734) (lf 17248952513)) (node (lf 2214830101) (lf 69823350956091) (lf 15101305051) (lf 3522881)) (node (lf 30239724199971) (lf 5704851525) (lf 15504007331) (lf 13422862408))) (node (node (node (lf 9740061023700435124228) (lf 117659019165736) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8855301943827497320592) (lf 13893198023) (lf 1153058410180837560)) (node (node (lf 12147990677) (lf 126458065109076) (lf 12147990677) (lf 12147990677)) (lf 136902151184565) (lf 66526963769431) (lf 3514795)) (node (lf 1302559) (lf 140200686117023) (lf 53332690034719) (lf 3539285)) (node (lf 8486322024707295297670) (lf 98531217821735768159698950) (lf 843849) (lf 11274616839))) (node (node (node (lf 1679533) (lf 126455917625396) (lf 1679533) (lf 1679533)) (lf 103916265447603) (lf 132506252353737) (lf 16443613405)) (node (node (lf 7896026205551422750854) (lf 136354072559706) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399583387) (lf 136903762026697) (lf 3227925)) (node (lf 15100813471) (lf 11806208975238779568160) (lf 140202833862863) (lf 3457381)) (node (lf 129205167038635) (lf 99135164195684672269221896) (lf 129207851638955) (lf 14630838362))) (node (node (node (lf 1695919) (lf 105565599039546) (lf 1695919) (lf 1695919)) (lf 11437260579666835849238) (lf 1531274456747122756) (lf 140754602934462)) (node (node (lf 972878685320413320) (lf 139654620758136) (lf 972878685320413320) (lf 972878685320413320)) (lf 106115557187741) (lf 122610245066955) (lf 3375413)) (node (lf 8338730055520019054755) (lf 4765294659) (lf 53332690051105) (lf 3416479)) (node (lf 15906250925) (lf 129207314784459) (lf 69826572574827) (lf 12080783412))))) (node (node (node (node (node (lf 1204357) (lf 12885426193) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 981897982156300482) (lf 110620845065368920025317422)) (node (node (lf 663569) (lf 123157785346106) (lf 663569) (lf 663569)) (lf 855785096552530086) (lf 9003002018649834406084) (lf 17249067201)) (node (lf 102815008792731) (lf 106115557138605) (lf 990912328639266970) (lf 3359031)) (node (lf 3557138469) (lf 14161584323) (lf 123710025212121) (lf 1089543))) (node (node (node (lf 1220741) (lf 16107044881) (lf 1220741) (lf 1220741)) (lf 62126769446953) (lf 15906611405) (lf 2040053)) (node (node (lf 14161240211) (lf 117661166649416) (lf 14161240211) (lf 14161240211)) (lf 101717107974313) (lf 118211661586583) (lf 141303419248833)) (node (lf 10805813403) (lf 69823350956063) (lf 14832853149) (lf 3227975)) (node (lf 100616656707747) (lf 117111747322053) (lf 195720318058532) (lf 15033475168))) (node (node (node (lf 630801) (lf 131952670539816) (lf 630801) (lf 630801)) (lf 12550856883) (lf 62128917192783) (lf 1040443)) (node (node (lf 47832446984211) (lf 119861129461846) (lf 47832446984211) (lf 47832446984211)) (lf 136902151184553) (lf 66526963769417) (lf 3195149)) (node (lf 14966595743) (lf 140200551866527) (lf 69825498701855) (lf 3539287)) (node (lf 101716168335525) (lf 127007486189767) (lf 925769) (lf 12214919222))) (node (node (node (lf 385055) (lf 102266795671606) (lf 385055) (lf 385055)) (lf 6936804533563976614036) (lf 14698586323) (lf 140753864851644)) (node (node (lf 14564139159) (lf 136354475212896) (lf 14564139159) (lf 14564139159)) (lf 855787295844221098) (lf 16711950553) (lf 3277079)) (node (lf 8265006124671624773776) (lf 141300197744817) (lf 140202699612367) (lf 3252619)) (node (lf 837765199746654370) (lf 7969930299079227113608) (lf 129207784521898) (lf 15704342535)))) (node (node (node (node (lf 1335431) (lf 14227767313) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 5436448843) (lf 140753663525040)) (node (node (lf 1712273) (lf 136351925076026) (lf 1712273) (lf 1712273)) (lf 855784546461073558) (lf 9003002017000365523092) (lf 141304358904033)) (node (lf 102815008776339) (lf 12953559197) (lf 53332555817037) (lf 3522871)) (node (lf 99517413531813) (lf 15235342531) (lf 9445746397716005191888) (lf 11275378728))) (node (node (node (lf 188423) (lf 17046683665) (lf 188423) (lf 188423)) (lf 132504104607919) (lf 6376005711) (lf 2007221)) (node (node (lf 46732801187861) (lf 128656283091016) (lf 46732801187861) (lf 46732801187861)) (lf 12953526455) (lf 972895731106496662) (lf 3195139)) (node (lf 10805813397) (lf 106115691405487) (lf 14832804045) (lf 3195211)) (node (lf 127005875314855) (lf 47833655337027) (lf 15503999174) (lf 15704563818))) (node (node (node (lf 1417361) (lf 102266661453876) (lf 1417361) (lf 1417361)) (lf 12550824083) (lf 101553901283135817486237712) (lf 1702429935492874298)) (node (node (lf 10671546515) (lf 131955757547606) (lf 10671546515) (lf 10671546515)) (lf 1531963) (lf 123709622509769) (lf 3162383)) (node (lf 12819095703) (lf 9371810785588483047582) (lf 123710025195735) (lf 3318163)) (node (lf 828755251310133384) (lf 127008023044291) (lf 598057) (lf 13422362631))) (node (node (node (lf 1433745) (lf 117659958689846) (lf 1433745) (lf 1433745)) (lf 9002857884217955877012) (lf 14430134467) (lf 2089087)) (node (node (lf 14563844233) (lf 136354877866086) (lf 14563844233) (lf 14563844233)) (lf 855786745484361882) (lf 12765570287955624935450) (lf 3277083)) (node (lf 11476967587) (lf 141300197630113) (lf 9371954918371161194702) (lf 3449251)) (node (lf 4094009381) (lf 972891882211803272) (lf 132507057873101) (lf 16643981319)))) (node (node (node (node (lf 1597603) (lf 14630469649) (lf 1597603) (lf 1597603)) (lf 11879702695) (lf 13758980293) (lf 1153054011597390000)) (node (node (lf 1234000593027235859) (lf 117660629778496) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 66524279136309) (lf 1540282755513507862) (lf 17249018081)) (node (lf 837756402579759250) (lf 1564735) (lf 53332555767837) (lf 3408193)) (node (lf 30239321546787) (lf 46734412128323) (lf 9445746396616225063072) (lf 12214902838))) (node (node (node (lf 1237127) (lf 102265856147496) (lf 1237127) (lf 1237127)) (lf 132504104607913) (lf 14027448523) (lf 141303956054201)) (node (node (lf 14295408787) (lf 117661971955796) (lf 14295408787) (lf 14295408787)) (lf 16711622839) (lf 48934106603593) (lf 3416479)) (node (lf 14832345237) (lf 106115691372703) (lf 53332690034775) (lf 3424597)) (node (lf 6715398561535624495238) (lf 56630687883331) (lf 127008761233574) (lf 17046683653))) (node (node (node (lf 1679493) (lf 117659824472116) (lf 1679493) (lf 1679493)) (lf 1387141674337476628) (lf 132506252353743) (lf 17248919773)) (node (node (lf 14429708439) (lf 126458467762266) (lf 14429708439) (lf 14429708439)) (lf 105016045559963) (lf 16711885015) (lf 3293455)) (node (lf 53330676293663) (lf 35738221944865) (lf 123710025162959) (lf 3490145)) (node (lf 129204361732267) (lf 1646665) (lf 1925227) (lf 14362001415))) (node (node (node (lf 1695879) (lf 131953610063926) (lf 1695879) (lf 1695879)) (lf 1396149973103861798) (lf 8043744303020015894674) (lf 17181958366)) (node (node (lf 972865490509791368) (lf 139653681234026) (lf 972865490509791368) (lf 972865490509791368)) (lf 35738221977645) (lf 121510733439179) (lf 3244337)) (node (lf 15235080355) (lf 9445602264933595480224) (lf 9371954918370892693662) (lf 3187075)) (node (lf 15906218155) (lf 129206509478091) (lf 16175177933) (lf 11274616849)))) (node (node (node (node (lf 172037) (lf 15435874321) (lf 172037) (lf 172037)) (lf 12819226791) (lf 14832771277) (lf 1859795)) (node (node (lf 14161191059) (lf 131954281152576) (lf 14161191059) (lf 14161191059)) (lf 35737953542185) (lf 122610110882003) (lf 17248821441)) (node (lf 6241394717) (lf 35738356211759) (lf 121510733455565) (lf 3547567)) (node (lf 56628540137507) (lf 5704884293) (lf 15772442819) (lf 14228168788))) (node (node (node (lf 13490266249) (lf 119858042454056) (lf 13490266249) (lf 13490266249)) (lf 12282405043) (lf 14966972619) (lf 136905573990584)) (node (node (lf 14295474325) (lf 128657088397396) (lf 14295474325) (lf 14295474325)) (lf 12416622761) (lf 66526426882121) (lf 3547567)) (node (lf 6375858207) (lf 105015911309487) (lf 53332690001999) (lf 3359063)) (node (lf 1384489) (lf 113812943986883) (lf 843817) (lf 11275395112))) (node (node (node (lf 918828892453732484) (lf 128654940913716) (lf 918828892453732484) (lf 918828892453732484)) (lf 103915996995733) (lf 8265082710607389065360) (lf 16443613373)) (node (node (lf 10805764245) (lf 139652607492186) (lf 10805764245) (lf 10805764245)) (lf 105015911276715) (lf 14564368585) (lf 3277077)) (node (lf 12953329821) (lf 11806208975238511067168) (lf 140202833862815) (lf 3211631)) (node (lf 102816082649251) (lf 114912455614661) (lf 129758144512202) (lf 15033171975))) (node (node (node (lf 927837191354318982) (lf 109963645616186) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015777091763) (lf 1531274456747122708) (lf 17114579134)) (node (lf 10404224882845128286226) (lf 12953559227) (lf 122610245066907) (lf 3391797)) (node (lf 1351717) (lf 5033746499) (lf 12986944728738600517712) (lf 3359103)) (node (lf 12684992677) (lf 120410416439491) (lf 69826572574823) (lf 12214255633))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230c46884b511cd 0x130c25c88c891ff 0x22dc25e88ba9203 0x23b247fc8ff1202) (w 0x23e2480c5bb0b8a 0x2404481c8ef0b72 0xa5c14d8850920b 0x21a4150884c920f)) (q (w 0x12fc4554909920e 0x131c453490b897a 0x2302485c90b1192 0x21a2486c8bd0b82) (w 0x1714472490f8542 0x244e0d785b29223 0x6a42d949158792 0x24662e288e6922f))) (q (q (w 0x1b4248dc6d100d5 0x1403586af0ef6 0x247e0cf81a1123b 0x12aa490c3ff0725) (w 0x188448949238792 0x17062e088e69227 0x1402492c62d0cd9 0x17a493c4030ace)) (q (w 0x2392494c5f50be6 0x24ae34186811232 0x239c496c6810cf1 0x19da497c8e50b8a) (w 0x1e0438349318d02 0x24d613b87691267 0x12c35587770d89 0x6249cc005126f)))) (q (q (q (w 0x179249dc59f0b42 0x1249ec59f080a 0x1ac436346ab8d56 0x1b1e36886b18096) (w 0x235418183fd00bd 0x1b4640e87a70c8a 0x1a0c49fc6811209 0x178430c85990cca)) (q (w 0x250646a864511d2 0x25024a1c6810cf5 0x4ac181805f0832 0x25062f1881d0f4e) (w 0x1fc322834511d1 0x1f84202840111aa 0x189c3344945903a 0x191409688e90d02))) (q (q (w 0x5f24a3c8d50232 0x1fc1008949843e 0x251c086840300be 0x179c20d89450032) (w 0x2074173814b0bc2 0x252e3d387e11276 0x23a24a6c4050bcd 0x251c322814d1286)) (q (w 0xb8400c894d11aa 0x1f8449d894b049a 0x17b448849438f4e 0x1e9c3f0893b0bc2) (w 0x199a4a1c94311ce 0x24a42f086191256 0x42446a864511d2 0x20743d38943022a))))) (q (q (q (q (w 0x1e9c49489409287 0x25064a1812b103a 0x179c101841b00bd 0x45449d894b8bc2) (w 0x1e9c4a1812b1282 0x141a4a0c81d0fc2 0xc1429382ed0c46 0x1b424a1c5e51252)) (q (w 0x93c00c46d1860a 0x1b44176894f849a 0x191446a8943080a 0x250440e87e10f4e) (w 0xc14181805e9287 0x20743d383fb12a3 0x2556182892892a7 0x93c00c89530bca))) (q (q (w 0xd1c17582ef049a 0x250440e87e10f4e 0x25524a1c94311d2 0x254e40e85e10f4e) (w 0x93412789450031 0x179c4a982ed05d6 0x25043f087a71286 0x1fc1fb89509287)) (q (w 0x1b444748347068a 0xbbc40e87e10f4e 0x25044a1862105da 0x1e9c4aa85e2928b) (w 0x250c31082ed103a 0x17a4a0c9451282 0x11cc00c49438a4a 0x1494283894588ea)))) (q (q (q (w 0x2354182805f12a3 0x20743f087a70c8a 0x250416e81e503ba 0x140c3893685bb) (w 0x254e3408918926f 0x23824abc6c10e65 0x187c2ef49598b72 0x2576341867892b7)) (q (w 0x17024afc5990c49 0x23944af88e1125a 0x1bfc12b496192ba 0x189c48c49638d6e) (w 0x2574472896112cb 0x20743d3895512b6 0x23a44a082d505b2 0x159c03f42d985ba))) (q (q (w 0x149c02f42dd8ad2 0x1f843d3850712a2 0xb7c3124951903a 0x177c32b865d0cf2) (w 0x199c33a82e892b7 0x258630c86210bb2 0x25842ef85ed125d 0x235416c864511d2)) (q (w 0x25040ee81e512a2 0x19d44b28668925f 0x177c2f688e5125e 0x1914474896112b6) (w 0x7940ee895111aa 0x177a497c2d91282 0x18924a8c6190ca2 0x19dc4a8866d0bb2)))))) (q (q (q (q (q (w 0x23924adc67f05be 0x1a0c34088e10b82 0x23a42ef86670b32 0x24bc28488d50c8a) (w 0x195c33b45c185b2 0x1914474895b0b82 0xb64497850911aa 0x194c33b45c19282)) (q (w 0x1914474895b0b82 0x2504497850911aa 0x16644ac45c185b2 0x24a44ae88e50bbe) (w 0x20743d3812d05c6 0x19e2497c5c11282 0x17b449f495192a2 0x2544336866912be))) (q (q (w 0xb8c17282d9125e 0x177a497c9410b82 0x454086893b1252 0x24bc474864511aa) (w 0x20743f087a70b82 0x41c4a389188b83 0x207449482d9014e 0x187c2ef85ed11ca)) (q (w 0x25040f285c1128a 0x2382053c7a70fc2 0x1cfa48cc5b90b5e 0x125c23f892f92ae) (w 0xe7425b847c927f 0x19dc2208918928f 0x1fc32288e912a6 0x239405382e9068e)))) (q (q (q (w 0x191447485df0bda 0x187c311894511aa 0x1f843d382d90b82 0x25040f181e5103a) (w 0xb6619882e8814f 0x140a2e0c1150a05 0x2546174891982a6 0x19da4a9c92b0cf1)) (q (w 0x1fc21f892b9256 0x20743f08953068e 0x255e4a080a703c6 0x454127852712a1) (w 0x251400c807f00be 0x2354202840307fa 0x1f843d386450da2 0x78c0f281dd103a))) (q (q (w 0x19fa053c0a71282 0x25061a386d18ada 0x29e053895711d1 0xe4a4abc6830ced) (w 0x256623e83ad072a 0x254a4adc41b0cc9 0x23543f082dd068a 0x190c474881d0c92)) (q (w 0xbba16ec0a711c6 0xb74495495383be 0x29c471864311d2 0xb762ce8018814f) (w 0x179a495c6890ced 0x10644ad496183ca 0x1a2c273863c92b7 0x8fc155828a92cb))))) (q (q (q (q (w 0x25a6185837a92cf 0x25ae23284c9095d 0x25aa393c7670e4d 0x7c12c496b8792) (w 0xac431d496d8042 0x25c6313869912df 0x1dfa4b9c5630961 0xb0431f477f8f02)) (q (w 0x1df439a49758c56 0x25e63ac870292ef 0x25ee11f82a70515 0x18d24bec30d00bd) (w 0x1cd44bfc6b70ed6 0x260e11b81d09303 0x1afc3824985858e 0x261e28d85028e0b))) (q (q (w 0x1bfa4c4c6990c75 0x262e12c897f92fe 0x261a4c6c97f04a9 0x1da431a498788ce) (w 0x1bf24c7c7070d82 0x132c31c49919266 0x8c00f84809327 0x265e3148638932b)) (q (w 0x14224ccc52f0cc9 0xa224cdc5610806 0xc04174499d848e 0x268611b8378933f) (w 0x141a4d1c2ff05d1 0x137431f49a5880a 0x268e12389a2934f 0xba2376c77b0dd9)))) (q (q (q (w 0x54c1a749a98482 0x26b631386389357 0x1c624d7c62b0c71 0x1baa4d8c76d0ede) (w 0x1ae43b646eb8eee 0x1c1c3c087148d73 0x1c562fc805e8e0f 0x12b23adc77d0eb5)) (q (w 0x133c256476d8a9e 0x1bfe3be86fe899f 0x26ce31582bd0c79 0x18f238bc6ff0e2d) (w 0x1fa155c2ab0c56 0x6bc4bd49b5843e 0x26de1e485ae92f7 0xba24dcc56b0ced))) (q (q (w 0x16c24ddc2470686 0xcb44ce49bd835e 0x269e31489a6933b 0x18fa4dfc5f70e29) (w 0xc2c33449c18c56 0x271608a82ee9387 0x271e39a877d0ea5 0x14223b6c46d0ed9)) (q (w 0x1ad436c49c9822a 0x8dc1b846b580d6 0x7c4c546d98572 0xb0c4e0498b8042) (w 0x272e3c0873e9383 0x1d0a4e6c92f0929 0x117430647438ede 0x1b0439f8494939f))))))) (q (q (q (q (q (q (w 0x274e2cc85ae93a3 0x275631582c30c75 0x1daa4ebc1950b61 0x8341af49d992ee) (w 0xc640ca8276841b 0xeb42db49db8b62 0x277e120895e93bb 0xa2a396c7650e59)) (q (w 0x6940e74765834e 0x18d24f0c18b034b 0x8dc1b949e38542 0x4cc213871493cb) (w 0x279e1e385ae8e2b 0x250a4f4c30b04d5 0x16fc41d49438a4e 0x173c42149eb8b7a))) (q (q (w 0x27ae4f589ed915a 0x27be45885cf108d 0x1994333830d1285 0x27ce187866893e3) (w 0x17e42fb894300be 0x173c3ce49f193e2 0x27de2e7880c93eb 0x20ea4fcc5cf1169)) (q (w 0x27be4f785c70b92 0x17a4fdc4230755 0x27fe21389fd8a5a 0x164a500c95b080d) (w 0x16c20b1c1630a5a 0xc3c4be4a038362 0x28160d781d092fb 0x14c44df4a07855a)))) (q (q (q (w 0x282631686690cce 0x28244be85f71331 0x140a4ccc62d0d3a 0x105c1d54a0b88ce) (w 0x11b44cd4a0d870a 0x283e2e3880c9337 0xce41bc4a119052 0x284e2e2882886f3)) (q (w 0x200250ac6171051 0xecc24a437986f2 0x1aae35686aa942f 0x1ab61d6839507d1) (w 0x203250cc5011031 0x203250dc5cb09ca 0x13a45074a1d8b96 0x172c26f880c943f))) (q (q (w 0x14ec50c4a21905a 0x190c4184a198a6a 0x17a42f58a149447 0x2852512c08f011a) (w 0x2856047808d0b8a 0x1852362c6c50095 0x289e047808d0d06 0x17144148a299446)) (q (w 0x28b64168a2b904a 0xbcc12a4a2f8c4e 0x16ec4104a318542 0x28d6179835c9467) (w 0xa8414b83791011 0xd821bcc08d0116 0x1aa0f7c1ef03da 0x1dec35746c78d8e))))) (q (q (q (q (w 0x28de00286f10d5f 0x28ac41682cb03a5 0x28ae0bf808d0112 0x28e6120864b1009) (w 0x9bc32583011009 0x12cc2408a390156 0x13744088825145e 0x18ea51cc5cf101a)) (q (w 0x169451c4a3b8d2a 0x6143fe873502fe 0x20b22d2ca2b0ff2 0x1fe42d28a398b9a) (w 0xc6413c45a59456 0x28f614886349457 0x2242e687f903a6 0x1adc3b5817f011a))) (q (q (w 0x74a2d2c4b30b4a 0x28fe0468089056a 0x2906046808903a5 0x290e0c282cb0ff1) (w 0x290c522c2c30ff9 0x18ea521c5a5105a 0x13a44fb4a478d02 0x290c0bf8a410ff2)) (q (w 0x1c722d2c5a5105a 0x74c3fc46bf8d7e 0x1c7604680890b9a 0x199212dc97f04b5) (w 0x1a0c333497f8d06 0x2906204850893ef 0x20b2521c5c51059 0x1a5c34d8a499426)))) (q (q (q (w 0x12541d683e89497 0x293e28e8668949b 0x20c2528c1b30b65 0xb0431d4a538a82) (w 0x28862708a2094ab 0x17ac41486951449 0x1ce435d875d0b4e 0x13a4406839d0902)) (q (w 0x2ac5108811145a 0x16962d288250966 0x23404482b51409 0x1aee29b857e8bd7) (w 0x11da39cc39d08f9 0x14402685330ab2 0x1d7600b801309e2 0x30a510c73f092d))) (q (q (w 0x2896026878d013e 0x288636080c51441 0x11fa50aca151059 0x22407d49819302) (w 0x17544064a2d8116 0xe1c41687f907ce 0x644d782bf071a 0x1e3407b809f144a)) (q (w 0x23c04580890f76 0x272c3b449af945a 0x1fe42ea882c945b 0x289407e82b3056e) (w 0x24fa2eac08b0112 0x175415480fd0156 0xe1c1f3880d096e 0x28c06e8019071a)))))) (q (q (q (q (q (w 0x1a142c389af018a 0x13c42bc85330eba 0x1eec028804d0f1a 0x22c044807100da) (w 0x205429a850b011e 0x12e449f40a39022 0x26406e82ab105a 0x205403687bb0156)) (q (w 0xfbc40642ab818a 0x23c04483ee89e3 0x1d761ce880c8bab 0x1ccc23e83950baa) (w 0x12e424b873f0d82 0x3f24d7c0c5102a 0xaac4d7882d0586 0x20c2155c08b0112))) (q (q (w 0x9e418b83230cf2 0x20341d583e6944b 0x125c24e84b7075a 0x289438686bd0e8a) (w 0x3f414882c91012 0x200406e80150132 0x1b43dd80510f1a 0x2054047808b0112)) (q (w 0x3f2512c0c51022 0x289406882b70186 0x22c044804d0f1a 0x14d42c482ab8556) (w 0x3f2512c8110a16 0x2ac3608769147a 0x12e424b893f0e7e 0x22c0448a25105a)))) (q (q (q (w 0x204440a85350a16 0x1a04155493f818a 0x24fc2bb89af105a 0x14d4285807100da) (w 0x61412c42ab9022 0x11fc39d86bd0e06 0x3dc16580ab0ff2 0x12d4148808b0112)) (q (w 0x142c40e8a451022 0x11fa35ec2ab102a 0x16244d64703939a 0xaac04580fb0d7a) (w 0x2ac4c045898112 0x22407d80f70522 0x12e4155850b0116 0x204440a8589105a))) (q (q (w 0x22414880fa8d7b 0xf9c3ae493f8116 0x125423e83ad072a 0x1b0435b873f0e6a) (w 0x24fc31a87690ed6 0xaac2c4882d0972 0x142c04780890b0e 0xaae40888150a6a)) (q (w 0x1eec3c6859b05b9 0x1254356847c85bb 0x1b0435b873f0e6a 0x23c04487690ed6) (w 0x6bc5194589896a 0xa6c3fc880103a2 0x162431a8291054a 0x234044863309d6))))) (q (q (q (q (w 0x204440a881d096a 0xeac1f446ad9012 0x1eec028878d07aa 0x1d76047808900e2) (w 0x1d741c7838907d1 0x11f23aec08f0112 0xecc1ce8495125e 0x24bc3ae880c925f)) (q (w 0x20844088815096a 0x39c31d475d903a 0x257c16e85a50152 0x1ab441686810eba) (w 0xb2431d46ad8c4a 0x1a1c51388291486 0x3c407380a88ebb 0x142c3ae86ac927f))) (q (q (w 0x15c427a86bd0a6a 0x28c03680710556 0x16cc497882089eb 0x1eec00b817507a6) (w 0x188440a881100e2 0xeb44e846ad901a 0x11f42d987330ebb 0x6dc497839d1042)) (q (w 0xadc165880d0d5a 0x12d403787bb09d2 0x18844088815103a 0x26be2858a470d5b) (w 0xa5c2c4c5890c69 0x90c12487fd1002 0x207425a85350a16 0x204441684eb102a)))) (q (q (q (w 0x16224e6c2ab0d7a 0xa5c25a85350a16 0x12522c4c82d0ffa 0x1adc39f873512b2) (w 0x1ade3b4876b0d82 0x2024148868706f1 0x6435b89e30c6a 0x1ff42c488010496)) (q (w 0x14d428587bb0f1a 0xde64168621096a 0x202412f868706f5 0x224148829b01ea) (w 0x8fc400808d0116 0x6406e86b70c6a 0x27341bc823f048a 0x18844d7882d09d6))) (q (q (w 0x142c3dd878d09ea 0x12d435e80a30a6a 0x13cc4088815103a 0x1b403882ab0ae2) (w 0x194c32e8a148147 0x15e2051c0a30c4e 0x1b405185770a3a 0x36407d40a380e2)) (q (w 0xaae2cc85de84bf 0x15fa1bcc76f0e15 0x162626084f5889a 0x2241e484d307d9) (w 0x16e441046b7811e 0x203452186b70d7b 0x1852051c0a30b8e 0x23c04686b78d2a)))))))) (q (q (q (q (q (q (q (w 0x185432b86108d83 0x20b2385c08f011a 0x1c2c41447358b76 0x264a051c0a30e7f) (w 0x24024acc62d0d02 0x22426483ed0792 0x28c4ac882d011e 0x20b42e8880d144e)) (q (w 0x28c513882912b2 0x25660c282549203 0x1b429085290ae9 0x3ea4c9c0a300e2) (w 0x22c04480d9056e 0x2242e584f0935f 0x24044c944f1811e 0x148429485709203))) (q (q (w 0x2404051807100da 0x1d464e587508147 0x2406047808d0c29 0x264e31484e10c71) (w 0x19fa4e6c2b70c7d 0xb942844a158146 0xb963118405127a 0x289600a81151481)) (q (w 0x248a51ec3c91465 0x1d643ab492388ca 0x174451388288eaf 0x203441686451062) (w 0x14429984df09c2 0x20c2520c819009a 0x1b4c0354a458c8a 0x4c00b84768da7)))) (q (q (q (w 0x28c33b8a4488ef 0x1636520858d1032 0x1cee39d897904ad 0x18924bcc69b0b29) (w 0x276423e4a41848a 0x253e4a781e693b3 0x206252bc6970b29 0x12ec27a4a598c8a)) (q (w 0x1a0452c883089eb 0x29662c6862d0c72 0x284c40c8a271489 0x2922522ca59105a) (w 0x14cc2ca869b14ae 0x134028858d148a 0x1636051808f0116 0xdc2522c0a105d1))) (q (q (w 0x29408b4a49858a 0x295e036804d014b 0x45428485dd05dd 0x190c40288251276) (w 0x18843c687bb0c8e 0x1cfe2e2873e8bbb 0x17842028179129d 0x1c3a49dc6250bbe)) (q (w 0x1a744b4470f8e3e 0xa6c14b88090ffa 0x253e046808b0522 0x248a4b4c0d90959) (w 0x1c1c13c49238992 0x1a6431c4a5986ba 0x26b44164a5b8c4e 0x190c4124a5d8e7e))))) (q (q (q (q (w 0x1e343dd85dd1276 0x20c4236806f009e 0x296c1a78a5d0cae 0x20b4313806f00da) (w 0x28c2c688150e7e 0x205439f882d135e 0x24ee34089ac8bbb 0x135c39f882d0bba)) (q (w 0x177640a873f105a 0x27ba4d7c5c90ff1 0x18ec2748a5b8596 0x1a045114a2f945e) (w 0x28a44128a2f1447 0x288c31c4a29904a 0x91c3124a238c4e 0x28a45118824945f))) (q (q (w 0x1cde3b78736904b 0x16ba511c51d0b19 0x13a41f74a2987a6 0xeac514808f0112) (w 0x1e343dd807100a2 0x1ab2514c5990926 0x285431c863b14a6 0x295c17282e10cae)) (q (w 0x189451484050a12 0x177424980a30a16 0x288c40e88250b32 0xbb2172c58d0a42) (w 0x17760f285e50cc6 0x177440286471061 0x1eec4a284f709f2 0x166417286230f1a)))) (q (q (q (w 0x28c49888250b1a 0x1c2c41486bd0c4e 0x20c44ab882885cb 0xb9439f882c8b1b) (w 0x9c015848e8bbb 0x9c09a89be8d5b 0x1cfe1c284088e17 0x141a367c7770d9d)) (q (w 0x1fc403f48058256 0x1194265848a904b 0x1a2426b8638928b 0x7ec18a4a158c4e) (w 0x28a6165863a9447 0x130439c4a538c4e 0x9c015848c94af 0x297e344863894bb))) (q (q (w 0x19e2530c22d0c29 0xe44da4a63868a 0x29961ce88a8936b 0xa64533c31904ed) (w 0x29ae210845e94d3 0x29b619b80d50511 0xc52537c4b508f9 0x1252538c05b00ba)) (q (w 0x29ce29f8583085a 0x17a4fec52b13f9 0x294253ac5310a5e 0x256c02f4a518b3a) (w 0x29de28082030256 0x119c29086691416 0x16c02c85fa94f3 0x29f60d9828e94f7)))))) (q (q (q (q (q (w 0x1c8a53fc1af050d 0x4ac4a547238eee 0x22f2540c2ef05ce 0x117430a4a838b76) (w 0x11b43124a858d4e 0x2a262b1867e950f 0xb9a522c24f1489 0x5cc1734a8b83ca)) (q (w 0xfc07a4a8d82ea 0x2a460b78192951f 0x199a549c4e90c81 0x78c1734a9585fe) (w 0x82c1048276952f 0x2a661e489d28417 0x1b32357c6af0009 0x9da366c04b0e9e))) (q (q (w 0x9da108c2130422 0x156433d42138b56 0x2a760fb81e89537 0x199a367c6cf00d5) (w 0x17c402f4a9f8c5e 0x1c543344aa18bde 0x53417447158cce 0x2a9601f81d09547)) (q (w 0xdd2553c2c506e5 0x17144604aa9824e 0x1c02556c8c31557 0x16e445e47018ede) (w 0xfc07e476f9182 0x2ac6274863e955f 0xaaa559c5990b6d 0x189c54a4ab58806)))) (q (q (q (w 0x2ade21d8614952b 0x177a55cc15f06f5 0x17b43334abb8806 0x2afe2738640957b) (w 0x3ea560c3d10b6d 0x91c53f4ac3807e 0x2b1e0f8823c958b 0x1cfa506c02b1419)) (q (w 0xa40c8473f882e 0x64e01481928323 0xeaa1d4c02b0751 0xe40dc43ab8056) (w 0x6f601c81bc8373 0x59a0ddc0390375 0x23411e41678116 0x37601b80dc847b))) (q (q (w 0x8e20dbc039036d 0x23411d4239811a 0x30e01380c28477 0x117a230c08f08c1) (w 0x23c231445f811e 0x10601a804088c7 0xf521e9c03b07a5 0xac4fd43d58076)) (q (w 0x2516314894493f7 0x2b1a535c08f14d5 0x1a6454a4ac7811a 0x2a460f98a90952b) (w 0x113a00fc01f0161 0x7401e40b1810e 0xf62ce8916803b 0xef21ddc0330775))))) (q (q (q (q (w 0xc40d143bd8066 0x32e01780ca8347 0x332114c0850451 0x12f44f140cd805e) (w 0x262e14b898a889f 0x280a0b1c69f02c5 0x18ac52a49e38b3a 0x267e120899e94ab)) (q (w 0x29f2536c2af14d9 0x18bc4e14a7d8492 0x2b261658a929387 0x28924f8c69d13e1) (w 0x22c38a4a2588ea 0x247e018891e8e2b 0x124b0c5a112c1 0x1b2c02540058d66))) (q (q (w 0x12e364804a8d67 0x1aa364c6d500d5 0x1b6c04b406b8dae 0xe063908380812f) (w 0x1d12327c7790c9d 0x1c7c04b46cb8eb2 0x1b563c08748812f 0x1d2a36bc77d0e21)) (q (w 0x1df41c046db8efa 0x1b863bb86e08703 0x193a388c77b0e5d 0x1d9c36e464f8ef6) (w 0x1b963b386e48dbb 0x1b0a002c7670009 0x1d8437c46c38ec2 0x1c7e3b087288df3)))) (q (q (q (w 0x1b22359c7610d65 0x1d3c03546c98ec2 0x1ba638986e880d7 0x6201bc0370031) (w 0xd400c407780ee 0xe601c8018806b 0x6201dc03b0031 0x1d400c407380e6)) (q (w 0x1c4e3dd801880eb 0x62390c7dd0031 0x1efc00c47298f92 0x1d163f280188e5f) (w 0x623a4c7c30031 0x1fa400c474b8fa2 0x1d663fa80188e9f 0x623b0c7f10031))) (q (q (w 0x1f1c00c47678fc2 0x1de63e680188eef 0x623bdc7d50031 0x1fb400c477d8fb2) (w 0x36006807e8033 0x1fa007c00f00fd 0x1e2403f40118022 0x204016801c80ff)) (q (w 0xb60128040803b 0x2a42020c215158d 0x9401a40818052 0x1c4e3c68712806b) (w 0x268a03fc78d00fd 0x1e943904781865a 0x1ca63cc87288e43 0x1d12397c78f0e5d))))))) (q (q (q (q (q (q (w 0x1e4c3a447458f56 0x1d2e3ce874a8e93 0x1d623a7c7af0e9d 0x1ed43b047598f72) (w 0x1d9e3d387668ec3 0x1de23bbc7970eed 0x1e7c3bd47798f36 0x1df63d0877c8ef7)) (q (w 0x24ba00cc7b10031 0x1c1c1ad4789896e 0x177c0fb85e68f1b 0xc6414c835a8f4b) (w 0x1efe14f89588f77 0x9b413581ff0321 0x148c3d2805e8f87 0xe42db47c789e6))) (q (q (w 0x9c13847c98076 0x12f443147cd8052 0x1df23e8c85b10ae 0x17823eac767097a) (w 0x147c3e347d983e2 0x4dc24347c78146 0x2412847dd891a 0x22401647e1800e)) (q (w 0x9c41218190805b 0x166c2d747e584d6 0x1fb60a880dc8fd3 0x1fc603b80730aed) (w 0x15be2b9807b0add 0x15ce2d082430c49 0x45a3fac0790aed 0xca4434492f829a)))) (q (q (q (w 0xdc257431d863a 0x1e940f343298076 0x1f421f88698bce 0x268e55085de92b3) (w 0x2a460f28aa10bc1 0x212a563c1b10b6d 0x53408c4acb8b9a 0x2b3e2dd88ca959b)) (q (w 0xfb2568c1e51501 0x42569c43b0882 0x237a56ac56b0ada 0x2b5e47488d30a6e) (w 0x2b6629d8541118d 0x2b6446a85491191 0x1914442454995ae 0xbcc3df4ad78c8e))) (q (q (w 0x20cc14b88348f7f 0xa74151884c95b3 0xa8c428484d95b2 0xa844194ad99072) (w 0x20da56ccad9054a 0x2b2c47e4adb8b9a 0x216429b885695bb 0x2b862e6883e95bf)) (q (w 0x11f2571c5cd1079 0x18f2572c515073e 0x1b943694ae78592 0x19a418789288dcb) (w 0x193446f4ae98cca 0xadc31d4aeb8c8e 0x2bbe2e688dc95db 0x210a578c4e90c71))))) (q (q (q (q (w 0x3c3904af38b9a 0x206640c8011001a 0x2bd6494897d0ccd 0x21e04380830b05) (w 0x2b9a57bc4dd0c71 0x2292573c62909c2 0x22aa57cc4b50976 0x12de57c88bb096e)) (q (w 0x1d4624a875109e9 0x1da257cc1390a65 0x27443b4475d8eba 0x1d763ae863493a3) (w 0x95257dc9c708f9 0x36414441838306 0x2bfe224857e95fb 0x1334243450f8a1e))) (q (q (w 0x207c3f186c69603 0x2c1628687389607 0x1efa57fc51515fd 0x145435849919322) (w 0xe144024b078a2e 0x137421283a900be 0x1484356848b091e 0x201610184670c4e)) (q (w 0x256c283809b125d 0x29e4402813500be 0x199410184670d5a 0x1ab631385210cd2) (w 0x199a402c43f0e7d 0x149c57a4a799252 0x140a57acae90a4a 0x29de334866514ee)))) (q (q (q (w 0x2c26008800d0071 0xd72585c0af04ad 0x1782586c2f302ae 0x3d2587c5a103b6) (w 0x189c31d4a219442 0xe7405684809623 0x2c5626186349627 0x9e410886e50199)) (q (w 0xe5e1cb847c8dcb 0x1458bc0ad1301 0x246c3628b07072e 0x1dac4bb86cf0da6) (w 0x12aa58cc4c30c6a 0xabc1b94b1b89aa 0x6cc1e88b08963b 0x13541e484ae963f))) (q (q (w 0x2c8e2e288469643 0x2c82592c5cb1075 0x92c3ac4b2781b2 0x172447d4b298492) (w 0x1cee39d847e9657 0x2cb6451831910f5 0x27e2597c6471595 0x2cbc47e862715e2)) (q (w 0x79a4fcc6471096 0xf242584b2f82e6 0x1b141cb86ae9663 0x1252599c6cf1236) (w 0x2b423f4b358866 0x2ce62e687ee966f 0x16c204ac095092d 0x17344154b3b8b32)))))) (q (q (q (q (q (w 0x2cfe06c80f8967b 0x1e525a0c093092d 0x3c3b047959316 0x2d0e007872e9317) (w 0x2d1609f853f1235 0x234a5a3c13301f9 0x3c3a44b49897a 0x1ff63fe800d0022)) (q (w 0x246a22fc41508bd 0x1d5c0434b4b960e 0x174c46d40878ee6 0x21e0438634969b) (w 0x16025a7c1b50b6d 0x16c25a8c5830826 0x5342834b53836a 0x2d5e2d0862496ab))) (q (q (w 0x14025acc5c91091 0x10e42304b5596aa 0x138431489cc96b7 0x2d7615b8ab0939b) (w 0x2d7e31484e10c7d 0x14842454b618592 0x122a5b1c62d08ce 0x24c0664b65899a)) (q (w 0x1194264848696cf 0x564091858096d3 0x2dae3238adc8247 0x2dac42586951655) (w 0xea24fcc64713f2 0x121c595c385082e 0x2db6070863e96d7 0x17245b7c5cd11f1)))) (q (q (q (w 0xa8c14f88a096e3 0x1446288847c96e7 0x2dd6019802f0931 0x12aa5bbc5290cd1) (w 0x23c2ca4b798c36 0xc344fe45958116 0x165a5bdcae914f2 0x1654045808f0146)) (q (w 0x2ba42968b7a8147 0x2dc459188488b2b 0xe2c21e83d295d3 0x119c28d848a96e3) (w 0x1a94164864096f7 0x2dfe34b863896fb 0x18d25c0c4e70c4e 0x125a5c1c497145a))) (q (q (w 0xac2484b858972 0x59407e4b87804e 0x3c00880369713 0x21a631088689717) (w 0x73a5c6c03f07d5 0x12625c7c1af056a 0x83c13d4b91875e 0x4fc48d4b9384f2)) (q (w 0x2e5601986b10862 0x1d9a49bc181126d 0x1d9e40e800f001a 0x221a5cbc0a7110d) (w 0x23c25ccc0a70c9a 0x7d41774b9b8b72 0x258c3844b9d85d2 0x4b4176496384f2))))) (q (q (q (q (w 0x2e862dc88fa973f 0xf525d1c45d0b2d 0x11741f64ba58706 0x2ea60868506974f) (w 0xc0c182842500bd 0x1ab429086690cca 0x17c21286648d5b 0x2eae181830514ea)) (q (w 0x2eb6188831300bd 0xede1db83b91239 0x3d41dcc14702cd 0x259449884d70fda) (w 0x18f40138025000e 0x51433d49658d02 0x291e30e8a46975f 0x1c18582ff04a1))) (q (q (w 0x9745234bb18012 0x27d43974a478fc2 0x3d42748bb38596 0x240038bb581ee) (w 0x2ede01380250016 0xb4c33d87ed0772 0x14c0038bb1148e 0xb4e30e86810cd2)) (q (w 0x8fc123896f0629 0x14c340866905a6 0x141a169c61d00aa 0x191c3cc496f887e) (w 0x1ee45dcc247148f 0x140a5dec2d31777 0x188c0b381410772 0x3740a48502977f)))) (q (q (q (w 0x2efc5db86230fda 0x2400386450e42 0x1ee45de80530016 0x90452342d385a6) (w 0x1a645d88668948f 0xb4e30e8bbd05a6 0x1cba5d8c3330cf1 0x3cc5db4bbd844e)) (q (w 0x3ce31c80e781ce 0x24e61cf83991271 0x16f43a24bb7815e 0x2f0e2708a5c9783) (w 0x1ee25e2c5c70031 0x2f1e29a85411262 0x3ca5e4c21f0b61 0x8fc3c940f38c3a))) (q (q (w 0x2d6c1f74bcb8eee 0xac012805707d6 0xe7457d84f496b7 0x18dc00c8b5b0f3a) (w 0x1e7c25a80f30d2a 0x142c0058009000e 0x18745e187a7178e 0x3ce3d082d30c46)) (q (w 0x28ea5e1c5ed0bbd 0x18745584bcd8c3a 0x1d5439b8946979f 0x645e7879d0b12) (w 0x142c270879f179a 0x240058bc705a6 0x3cc3d087a7000e 0x3e40a1816685a7))))))))) (q (q (q (q (q (q (q (q (w 0x18f434c873781fa 0x9c01280f305a6 0x18e2079c61d00a6 0x16e43a242d389ce) (w 0x251e273863e8eab 0x1eea5e3c0f30c3a 0x172400c47bb844e 0x1cbc07986a1179b)) (q (w 0x1c0058bc70596 0x187427386390012 0x172439740f381e6 0x135c5d9863e978f) (w 0x3cc0058009000e 0x16fc3974bb38c3a 0x2400382cb179f 0x18fc1e487450016))) (q (q (w 0x1c5d984d307d6 0xac012800b0012 0x2cfa079c61d01e6 0x18f259fc027004a) (w 0x2ece26b863d8596 0x73c0e982170479 0x2f4602a80250052 0x3f407c80d702cd)) (q (w 0x2f4e0298027004a 0x162c1dc83630cf1 0x1c3f680f901ea 0x1f340298027004a) (w 0xd8e33b823f0c3a 0x2f4a3e6c5bb0e89 0xcec1dc80f50946 0x15642b6807f0cf2)))) (q (q (q (w 0x941b186770ad6 0x1ee21b1c053004e 0x74a1b1c363148e 0x2f563c78a47846e) (w 0x3e40aa80c514b1 0x2966013802501fa 0x2f5e062815501e9 0x24cc35f827906ba)) (q (w 0x12cc31a87690eea 0x9c012832314b2 0x2400380f30ec2 0x2ee43bb4bd98016) (w 0x3cc3b082a117b2 0x2ee60058009000e 0x1e9c5ecc5590ced 0x1d8425c84c30efa))) (q (q (w 0x2c004800701e6 0xc5c52c879697b7 0x2e1252cca9b167e 0x1da433d89cb0a6a) (w 0x1e8406e86350506 0x50c062816714b2 0x9c01280fd01f2 0x1c079876100a6)) (q (w 0x29663cd800b0012 0xc5c33d858b0771 0x1e5a2c5c15506ba 0x19ec18b828304f2) (w 0x3d40628b850a6a 0x24cc4e586bf0b16 0x9431a87690eea 0x3cc3b08053004e))))) (q (q (q (q (w 0x1e6c0058009000e 0x128c33b428394b2 0xee45d781668947 0x134425180f50b17) (w 0x9452c82830efa 0x1d841508053004e 0x2ee43dc8bdb01e6 0x2c1b187490f36)) (q (w 0x1f82141c009000e 0x255a251c3470696 0xd243f04a598aba 0x14ca54dc07f14c6) (w 0x15c4ab8a590ace 0x5341754b3f80a6 0x2cfc03f83470cf6 0x1540048a6303d2))) (q (q (w 0x187433385ed0cd2 0x2cfc32187b8967f 0x1ca433385ed0f5e 0x1e6c14182f105e6) (w 0x1c1b187490c3a 0xa0e23c800b0012 0x2f523d7c45d07dd 0x1d8401280290b9a)) (q (w 0x2c004800701e6 0x940148a46967f 0xa0e59f8282948f 0x2cfe19983390fc1) (w 0x1e842278a210ed1 0x161c2b587a70772 0x14c01286770a6a 0x12cc07987610e92)))) (q (q (q (w 0xa0c3bd848f14ba 0x188c003800b0012 0x1e6c30e802b004e 0x2a6c1b18679167e) (w 0xd8e1b186790946 0x1484251c6450e41 0xac0138623091e 0x2400385878c3a)) (q (w 0x1dec1b187b90016 0x2c00480070506 0xd8e2e5879c8507 0x1c07986350ec1) (w 0x1cba510c00b0012 0x17343b04a9b8b9a 0x2400380f3167f 0xb143c74baf8016))) (q (q (w 0x1df25d7c283175e 0x12e43d5874b136e 0x12343cf85bb0b96 0xac0138a210966) (w 0x1d84311861d0c42 0x2c004800701e6 0x9da510c2830522 0x6543cb8bb98646)) (q (w 0x1eac3c785b1137a 0x1d8431085bb0b9a 0x2c004800701e6 0x9425980f697ab) (w 0x2f6e0aa80c5004e 0x28843b4893317a9 0xa0c1488baf0f36 0x298c3268798975f)))))) (q (q (q (q (q (w 0x29642a9807f0e42 0x54c0058009000e 0x2ebc3dc86790cee 0x6840cf83b697ab) (w 0x12541d685b70e8a 0x31c0648bd50faa 0x1e2c3c3801b0f42 0x1c07987610c42)) (q (w 0x19dc29a800b0012 0x9dc0ca82791396 0x1e5c14883171266 0x2ebc3dc867904fe) (w 0x133452e47d58506 0x1f8412e86690a66 0x158c2b5807f14c6 0x14c02b87d50ab2))) (q (q (w 0x19dc0a986230c3a 0x2ebc3dc867904fe 0x15e51087690506 0x1dea12ec1e30bc1) (w 0x1a0c02b427f891a 0x12cc261827e8507 0x188c30e802b004e 0x2400380f30ec2)) (q (w 0xa6c5e5427f8016 0x1c07987610542 0x1ee23eac00b0012 0x2400382830b0e) (w 0x191c3dc45878016 0x16c43d547e18506 0x24cc13b8195033e 0x91c3cb83230ed2)))) (q (q (q (w 0xa0c3dc87e10e52 0x1a743cd87d50c6a 0x1e9c13f80f30ec2 0x2431080570d36) (w 0x952510c00b000e 0x12c5d7c18705ee 0xe7c1cc8a21000a 0x2cdc4c0847d015e)) (q (w 0x1f8439482410e92 0x1e2c3c3801b0a16 0x18d43b586ff12ee 0x9fc34e879b0faa) (w 0x1d8402b869b0f4e 0x2c004800701e6 0x8a23f0c5870f3e 0xd6c0c381c10416))) (q (q (w 0xbc4191827704aa 0x91c33687490f2e 0x1d3c39485ed0482 0x182430e86430c8e) (w 0x1dac37f82830f72 0x1dd435f87691266 0x1a743cd87d50c6a 0x15c34d87a704fe)) (q (w 0x2400380f30ec2 0x2eea5e5c7e10016 0x1bdc5e54bbb8506 0x1bde3c3801b000a) (w 0x9045838baf0e91 0x191c5e587290dea 0x1e2c00d839908fa 0x1bfc4bb82830f72))))) (q (q (q (q (w 0x1e6c3ea86350ed6 0x1a6c3d3827f0d3a 0x1c079876100ae 0x161c3cf800b0012) (w 0x13545df80f68deb 0xe74286874b0e42 0x24c3be84811302 0x1bd451086f7018e)) (q (w 0x1e5c1918279018a 0x161c3cf87e11776 0x1dac3b489771266 0x1e6c13f87d50c6a) (w 0x1ee434d869d0f4e 0x9c01280570506 0x1c079876100a6 0x1d8202bc00b0012))) (q (q (w 0x15c00c80f30b8a 0x15e0058009000e 0x1e3a079c53709e9 0x66411e827f839a) (w 0x1540128029040e 0x48423f4283832a 0x47423f4121824a 0x476090835d023e)) (q (w 0x47e208841308f9 0x11fa090c6850ced 0xc6c58641258972 0x104e58a87608823) (w 0x125a27ac5c50031 0x1c9c1dd45878192 0x9c0128b888deb 0x1f562738b7c8def)))) (q (q (q (w 0x1f865c3861b0911 0xd8a510c2b91535 0xb2437b4b0d89ca 0x24761d7891c8def) (w 0x27925bec4b90c69 0x291c27a49e58d3a 0x2c0048007058a 0x2e26233848e970f)) (q (w 0x18b401580270a42 0x1c5c38a9a9777 0x19025c3c00b0012 0x1bdc5ad86a38d46) (w 0x2f1237bc2c909d2 0x1e742e7878f148e 0x2e1c3da82c90dee 0x2d6e00480070016))) (q (q (w 0x2c4634c82c91621 0x1ee25c3c2f71729 0x1e5c18b8323125a 0x1aba5cacb5b0f36) (w 0x9c3f04b919722 0x50c06e47e18056 0x9400380f901fa 0x943d74143804e)) (q (w 0x172c3d8874b0056 0x2c00480070b8a 0x2c00480070ec2 0x2efe17487288f5f) (w 0x52413c814f0632 0x2400380c501ba 0x1e6c14980570016 0x2f2e3cb849316b6))))))) (q (q (q (q (q (q (w 0x28d25eac2230399 0x3da51ac2930632 0x2f541af4bdd82aa 0x152c1d8849497ab) (w 0x18d44d8835c8a97 0xa40e1827e9363 0x2f7e1118195004a 0x6c13a816b1721)) (q (w 0xbe458542758f0e 0xc8406482789617 0x2c343d74b918526 0x2c00480070ec2) (w 0x1fb40a7867a8f5f 0x1eba586c0f701ba 0xd1417747af9702 0xc5c33c4be183c6))) (q (q (w 0x2f9618b867e97c7 0x1da44998bdf04ed 0x135c3b08be78c6a 0x1c0628bdb01ee) (w 0x9c012800b0012 0x1e5c149835d06b6 0x2ef25edcb5b0f36 0x28545e980190596)) (q (w 0x2c004800709ae 0x18b452e4bbd8f36 0x130c3bd8a5d88ca 0x2ef43b086350966) (w 0x1c3c38c877506b6 0x2c004800706f2 0x2f6a5dec7a70f36 0x1d8431a87750d7e)))) (q (q (q (w 0x31407b84b309ae 0x240038bbd04f2 0xa4c01380250016 0x1ebc3cb8b5b0f36) (w 0x1d8434184f4977b 0x2ef418b8b950cf6 0x59c0058009000e 0x2e565ad87af00a6)) (q (w 0xf740cf84310779 0xe6c1cb801d0d5e 0x1b0c38f844915fe 0x1b8c3738b070d62) (w 0x1e2c3c3801b019a 0x1e740df8b13003b 0x3dc07a84d5059a 0x9dc1af80c502ae))) (q (q (w 0x24cc3ab86bf04f2 0x1dcc3ba89770e5a 0x18d43b587710ed2 0x94c01380250986) (w 0x1e5c5ad879b0526 0x18cc24987af0f4e 0xef62668a5c872f 0xa4c2618be7072d)) (q (w 0x1e7c3d787a70f2e 0x1e6c17c82f7077a 0x24c43da43dd96b6 0x59c5ca8be507ba) (w 0xf765ad87af00a6 0x1e6418b82f31779 0x59c3418a630cf2 0xf742b5807f00a6))))) (q (q (q (q (w 0x11265ad879b0f5e 0x135407b84a907cd 0x1b0e0158027004a 0x9424f84a501ed) (w 0x78c177449f804e 0x168c10d85b4894b 0x1ca41a28be105de 0x14c56680570c9a)) (q (w 0x158c390856b00fe 0x1c005800907ba 0x9c01280f70952 0x59c1ee849f0c4a) (w 0x15c5ad87af00a6 0x174422487b0893f 0x13543b084498f3a 0x2c004849f09ae))) (q (q (w 0x1b0c224449f800e 0x1dcc3ab857f088a 0xa4c28684c30c6a 0x1c8429a805302ce) (w 0x2c00483dd0ac6 0x1ebc3d38797000e 0x1ed21eecb5b0f36 0x18b43cf83dd0c4e)) (q (w 0x16fc3a243dd893e 0xbdc58344498b32 0x2c1c17b8256893f 0x6c372891b015a) (w 0x1ebc3d3878b0f0e 0x8443b586ff0646 0x1e5c14987691266 0x1eaa2d1cb5b0f36)))) (q (q (q (w 0x2f522e8c6031676 0xa42e885a302ae 0x1ebc3d38493004a 0x2400386430e9e) (w 0x6543ba86bf0016 0xa4c3b4893304ee 0x1e5c5ad879b0646 0xbdc1058b4a8b47)) (q (w 0x15f42a2835d06be 0xb342d186730a8e 0x1afc13c80c501ea 0x1da43ba877f1266) (w 0x12cc26b87610c6a 0x1e1c01380250036 0x59c14982530f16 0xc8c3d787a700a6))) (q (q (w 0x1e6c3cb83dd0f72 0x1c004800b16b6 0x1894224872e8b47 0x2c00480070596) (w 0x1c3c3ba841300ae 0x2f4c07b80c504f2 0xa4c01380250b46 0x1ebc3d3805302ce)) (q (w 0x2d6c3cd87970646 0x1c8423686430e9e 0x241ee87b90c8a 0x72209c0070016) (w 0x1e740df85810a8e 0xe5c26a82cd06ae 0x31417b80f701ea 0x1afc13c827717b6)))))) (q (q (q (q (q (w 0x25dc39689330eae 0x1dc43b487730eea 0x260431a80af0ed6 0x1c3b084c3162e) (w 0x9c012800b0012 0x59c249829304a6 0xc8c3d787a700a6 0x1e6c3cb83dd0f72)) (q (w 0x1d121abc41316b6 0x2f4c2cc82cb179e 0x11b41ab84d70c4a 0x191432187210e9e) (w 0x15c0058009000e 0x2d6c1ee87b90f5e 0x3dc26a836286af 0x1da44998279018a))) (q (q (w 0x189c3b084c30c6a 0x2c004800706ae 0x59c1498027004a 0xc8c3d787a700a6) (w 0x1e6c3cb83dd0f72 0xef43bd435796b6 0x2c004800706ae 0x3dc1dc84ac86af)) (q (w 0x9c01284cd08ca 0x11b4251439780a6 0x9c07b83b9095a 0x2c0048053004a) (w 0x1ebc1ab80d7000e 0xbc45df43bd96b6 0x24003835d146a 0x1e5c14980570016)))) (q (q (q (w 0x1ee21eecb5b0f36 0xee40a283bd0cfe 0x14c013802501ee 0x2d6c3d7835701ae) (w 0xef636883568773 0xf7413c815517b5 0x1dd435f87691266 0x135c3b084b30c6a)) (q (w 0x2c00480070772 0x2d6c3cd87970526 0xc8c1de87b88827 0x15c17482f10826) (w 0xef65ad879b0f2e 0x2c5c5ed82f70039 0x1c8423685030a16 0x3d41668645037e))) (q (q (w 0x51413c82770f72 0xef418b8153068e 0x124c1298027004a 0x25dc26a879d027a) (w 0x1da449987710e5a 0x1dd435f87730eae 0x18d43b586ff1616 0x135c3b084b30f4e)) (q (w 0x2c00480070772 0xd5c06b83970f3e 0x1e6c3cb82930f5e 0x2c14390401d96b6) (w 0x13543ce801d0226 0xa4c31a876b12ee 0xd5c06b83970f3e 0x2d6c3cd87af0f4e))))) (q (q (q (q (w 0xee426b87610966 0x1e5c0058009000e 0x1ee40aa8bbc803b 0xc641798647146a) (w 0x1dd435f801d0f32 0x12cc26b87610c6a 0x2c00480070772 0x2d6c3cd87970526)) (q (w 0x88c0e0827e803b 0x1afc012802906b6 0x24cc13b81950eea 0x1bfc12a83190ed2) (w 0x1e5c14982f30ed6 0x1cba09ecb5b0f36 0x2594165827f8b9e 0x2c00480070c4e))) (q (q (w 0x1ed4274879d00a6 0x1ebc3d3813d089e 0x743d08b5b0f36 0x24cc5e580f6827b) (w 0x18d44d8876902aa 0x1e841498027004a 0xbcc3cb8319003a 0x14c16783150f36)) (q (w 0xd5e5ad825300aa 0x12d41ab893b0f69 0x4f43d787a70f42 0x162c586413d803a) (w 0x9c01280070d02 0x743d78b5b00a6 0x1d8425e8356872f 0x1e843d787a7072e)))) (q (q (q (w 0x1c0058009003a 0x9dc5ef835a86af 0x1da43ba89330d7e 0x13843b083978c6a) (w 0x4f43bd83570966 0x24003831905e6 0x2d6c3cd82930016 0x12f41cb413d8f2e)) (q (w 0x1e6c14987af0f4e 0x743d0879716b6 0x246c0ce800486af 0x1ac402583b1075e) (w 0x1c8429b850f092a 0x1c1ab82f71776 0x1e1c00580090036 0x1dcc3ab89cb0f16))) (q (q (w 0x9e406382771722 0x12f431a87691266 0x1e6c14987af0f4e 0x743d0879716b6) (w 0xbe40ac89b086af 0x5041ee4397897a 0x5540b38145075f 0xa4c1cb83568763)) (q (w 0x1c3b08b5b0f36 0x1ebc3d3800b0012 0xd5e3cb801d0f42 0xe5e29b8bbb0e41) (w 0x1c3b084df06c5 0x25a1dcc00b0012 0x127c23f4097815a 0x12f43c5801b04ae)))))))) (q (q (q (q (q (q (q (w 0x7be0f78254877b 0x6c2be8b0705ee 0x247c1dd44138f16 0x25c209847d06fa) (w 0x1bb436981030e4e 0x126429b8b450a7e 0x1e1c00d827b092e 0x1afc4e589770f16)) (q (w 0x1da44998b910eea 0x18d43b586ff1616 0x1e843d787a7097a 0x1e6c3cb8293003a) (w 0x14d433f409796b6 0x6b42da4103862e 0x15a42b3807f0893 0x15fc28687210cfe))) (q (q (w 0x2400383e9088a 0x1e9c01580250016 0x40c24a83ad0f9a 0x1dcc3ab89cb062e) (w 0x12f431a879f0ed2 0x2c00480070ec2 0x1e5c14987a10f4e 0xee42758b5b0f36)) (q (w 0xd6a015c01d0f5e 0x1fe17b825503da 0xedc1da8a370345 0x6c58c853f092a) (w 0x1da44e5878b0f0e 0x16d20f6c4bd0c6a 0xb9a24fc495075a 0x255c020823d068a)))) (q (q (q (w 0xbc40e6849f0a6a 0x5ac0cf82550f56 0x31c0ca807f03da 0xa4015827904ee) (w 0x1ca402b8055004a 0x1dd435f89cb027a 0x2c2c3b489331722 0x1dac37f83b90f3e)) (q (w 0x1c3b084bd0c6a 0x1ebc3d3800b0012 0x1e5c149801d0f42 0xae3c78b5b0f36) (w 0x127c0f6c53512ad 0x6540d082830f56 0x24cc015831f04ee 0xa4c31a87691396))) (q (q (w 0x1d8425e8b5b0f36 0x1e9c0058009000e 0x743d787970f42 0x60e17b81828057) (w 0x14fc5398bd71709 0xa0e25e8027004a 0x47c13b81030afd 0x2c6458386b1032e)) (q (w 0x1e2c3c3801b1236 0x2e443b9875712ee 0x60c58587691266 0x12f431a876b0dfe) (w 0x743d087af0f4e 0x2d6c3cd87970526 0xc7c0cc8276823f 0x6fc1668283023e))))) (q (q (q (q (w 0x94c1dc879f0056 0x1d5c3b489cb1266 0x1e6c14986350ee6 0x1c3b084bd16b6) (w 0x1ebc3d3800b0012 0xae3cb801d0f42 0x2e4c1af80c517b9 0x9c012831f0416)) (q (w 0x1e5c5ad879b0526 0x3141d880f6823f 0x14c013802504f2 0x1ebc5ad879b0526) (w 0x7bc58341998f2e 0x1604174891b05e2 0x5540b3814114e6 0x6c06280f70206))) (q (q (w 0x1e1c0298027004a 0x1dac37f80570f16 0x2e443b987571396 0xac0cc8317023e) (w 0x1da449987750d7e 0x1e5c25e82930c6a 0x1e6c3d787a70ec2 0x2409e872916b6)) (q (w 0x743d080070016 0xe6c5c382548207 0x104c056847d04ea 0x126404b8b45077a) (w 0x2c2c081827b092e 0x25dc3c587870036 0x47c4e5876b0dfe 0x1dd435f802b0332)))) (q (q (q (w 0xa4c31a87691266 0x1e5c00e87a1097a 0x1e6c3d787a70ec2 0x2c004813d16b6) (w 0x196c33d4097800e 0x66418b87ed1796 0x1da449987750d7e 0x1e8425e82930c6a)) (q (w 0x1e9c3b08797003a 0x1f845ad879b0f5e 0x2c00480970ef6 0x1602081c02b000e) (w 0x40c07b8155072e 0x25c3bd87e10a16 0x18d43b987570056 0x9c0128761097a))) (q (q (w 0x1e9c5ad879b0526 0x1e5c00e87a10f5e 0xae003800b0012 0x25e02986810b15) (w 0x3dc07a86370cf1 0x743f6867e8207 0x9c0128103000e 0x2d6c3d7802b012e)) (q (w 0xd1c06e8bb48207 0x1ca401580970206 0x2c0048007027a 0x1ebc5ad8027004a) (w 0xf5c4fa402b803a 0xb2c1ab84ea812f 0x1ebc1eb80970f1e 0xac3dc8323003a)))))) (q (q (q (q (q (w 0x25e5ad879b0f2e 0xa427481cd0599 0x40e5ad8253004a 0x25e08180970f39) (w 0x3dc07a8219043e 0x1c0b380dd069e 0xac0298027004a 0x40e5ad87af003a)) (q (w 0x53c07b809701e9 0x40c0a28025004e 0x1d3c55987aa812f 0x125432185ab075a) (w 0x24cc4e5867304ee 0x1d8431a87690efe 0x25c11c82cb023f 0x1540058009000e))) (q (q (w 0xc8c3d385410526 0x1e843cb802b0f72 0x2d6c3cd87af003a 0x3dc25980f500f2) (w 0x5140128027029e 0x1dd431a40558206 0xb2c3878761012f 0x1540ca81b704ee)) (q (w 0x51407b80f50966 0x1c0818079029e 0x9c012800b0012 0xac3dc83230526) (w 0x1565ad879b0f2e 0xb2c1d689d30375 0x190c3da84950e9e 0x1c3c3658775089e)))) (q (q (q (w 0x1c0ca82770e1a 0xc8c149800b0012 0x15045ad879b0f2e 0x1ebc3d3802b0f72) (w 0x40e259801d0f42 0x1c08180e7023d 0xc8c149800b0012 0x15045ad879b0f2e)) (q (w 0x1ebc3d3802b0f72 0x39e259801d0f42 0x40e0aa83af02cd 0x1afc13c80c501ea) (w 0x943b487751266 0x1ebc1498053004e 0x1e5c01587b90646 0x47e02a8b5b0f36))) (q (q (w 0x152c24a816b1239 0x1c64380874304aa 0x84417483dd05e2 0x1c32386730e52) (w 0x1e1c00580090036 0x1542a080570f16 0x1ed4274879d0966 0x2e443d3811f089e)) (q (w 0x5040aa80c704ee 0x9e406280f502ce 0xa4c01587b90646 0x1e5c00e87a10f36) (w 0x14c0738027004a 0xf7209ecb5b0f5e 0x50409e87850d7e 0x31407a815502ce))))) (q (q (q (q (w 0x14c013802504f2 0x1ee402a83230526 0x2d6c3cd80e70056 0x83209ec7970f5e) (w 0x1ac407a891b02aa 0x1fc33980c50192 0x47424b854b15fe 0x1b2c3ab87190f06)) (q (w 0x1c341bc89770dfe 0x1e7c3ce813d0e12 0x113c3da84e109d2 0x6c25980e7023e) (w 0x1e2c3c38027004a 0x1e6c3cb83230526 0xac3dc854116b6 0x743d087af0f4e))) (q (q (w 0x31408180f681cf 0x2eec3cf84b5092e 0x1b2c38c86450e42 0x24003870d06f2) (w 0x14c01380250016 0x2d6c3cd87970646 0x1e9c01587b90a82 0x15400e87a10f5e)) (q (w 0x60c583405581ce 0x1604165891b0e5e 0x113c25a87b514e6 0x1d0c35c87570f3e) (w 0x1c6438d8bbb0e02 0x191410881990e42 0x2400d80070ce6 0x15043c587870016)))) (q (q (q (w 0x2e440a187af0f4e 0x9e406280f702aa 0xac3dc832300aa 0x1e845ad879b0526) (w 0x940138797003a 0x1afc0cc401b81ce 0x39c02a801b0f0a 0x1e5c01587b90646)) (q (w 0x9b200dcb5b0f36 0x18e200ec62b0586 0xa400e402b8d2a 0x6c3c98057004e) (w 0x9b415f8a9a803b 0x2c00480070052 0x6c3c98057004e 0x1c00e87610c5e))) (q (q (w 0x6c3c9800b0012 0x76180826e8037 0x1562c2842f0161 0xd6a02bca9b0ec1) (w 0x19e2073c20f0412 0x13443b641038672 0x86411e411f81b2 0x1e3c0d781ce827b)) (q (w 0xa42dd87ab0b9a 0x2e3a0a1c01b004a 0x60e00d80250052 0x125a0ccc6271311) (w 0x50c3b041bb8a6e 0x7be1a186788287 0x1cda104c5c70f39 0x9e0298027004a))))))) (q (q (q (q (w 0x6401384e90411 0x24005857b0d2a 0x9e313863b000e 0x14e0138abf0f4d) (w 0x1a8400c8bd1178d 0x24003800b00a6 0x2c0a180270f4e 0x2f02013c009000e)) (q (w 0x2c00480070306 0x1c1b187b504fe 0x14e3ce800b0012 0x291c00c81af0ea9) (w 0x240038029039e 0x9600d80250016 0x2400386f7167d 0x1cbc02980270016))) (q (q (w 0x940058009000e 0x15942564025804e 0xecc29b8494804f 0x1a5c27189ac8053) (w 0x50e2cc825c80a7 0x9415b82b300ad 0x6c0058009000e 0x260c08258800f)) (q (w 0x2e156832d1589 0x125a00dc69f0b29 0x24da012c4990862 0x199202bc39f0732) (w 0x1c00d41838d0a 0x9ac12083508037 0x19a4099813706ea 0x1d844b382bd0d32)))) (q (q (q (w 0xe401b80750b8a 0x1c189862f00e6 0xd40e887e48413 0x2f1a106c0070072) (w 0xd410682610396 0x1c4c49483130c5e 0x17d403a8353047a 0x1c01c85ed0032)) (q (w 0x83e1608bc6841b 0x24a41048779041a 0x1c2f680190e26 0x83e1078018841b) (w 0x83c13481d10321 0xd4104823d041a 0x642fa862f00ea 0x1c4c49483130bda))) (q (w 0x642104c0070072 0x836135826f0582 0x2804106824110d1 0x1a043348943026e) (w 0x18bc03a80770412 0x1c4c49483130bea 0x209800e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696116740),(3,133),(4,1387139475112747028),(5,1040437629345521833),(6,927837191354343568),(7,927837191689978000),(8,927848737300267152),(12,1080970574069645424),(13,1099007516795740304),(14,9002853380618328506516),(15,1243022086335799314),(18,1540279456911450134),(19,8080646800015889784982),(20,103366958043229176145305673),(21,136905574195416),(22,13423149193),(26,106663500726409),(27,873787398286360708),(28,873790147803627652),(29,896322989347455108),(30,127006881947811),(32,131954281685163),(37,14610163604140780027908),(41,16711950537),(42,58492846981491014125376546817803092000),(43,1724175668055445663579429754945540),(53,14942214005766452543494),(57,873787398823231620),(58,873794545850138756),(59,932351786366419076),(63,96725429056287803458363437),(64,12080996517),(67,4464548966684518973457),(74,12617996333166656446483),(75,237502632493112),(81,140752589619345),(82,837767947586076827),(83,15033917536),(88,12396716465226540220488),(97,954862087519248530),(101,1252030385236402194),(102,1252047977422446610),(110,963870386419851410),(115,11806208974138999431207),(121,106389641527147773230243913),(129,140754602696887),(142,841895944026637555944877654045),(143,123709756727479),(144,17114603742),(145,106389051217824414873919509),(146,12544330956260780974100),(158,1080969476504428716),(161,1062978720179380399),(177,1013431976446140573),(179,1008911880453079196),(193,1148552061237600476),(200,94569275629730),(201,98967590576290),(204,16711688376),(209,10847144907794660253730),(210,6789190041979644567688),(219,819750800968704162),(220,1035923583082487970),(221,12618009845614873600022),(222,1035927981531652258),(246,17114734687),(247,140754602647735),(260,75264377086154181660917906),(261,1396146674501820463),(262,616567890975906890394845331604),(264,1396176911138742319),(265,93695846661227923003342903),(276,11216124826914795126824),(284,864788446912544936),(285,1080961229026328744),(286,1080969475564880044),(301,36573252940546272940818452),(303,7969961814929762943112),(341,129758144553162),(361,140754200461537),(364,7121289991998116454554),(366,127008827916433),(370,16711917713),(398,864791192536604731),(404,65289927305004255789858948),(444,3449143),(448,1878041731241902147),(468,112163609419970),(469,116561924366530),(475,17115575191167699038926681480905146372),(477,12027736546106405347394),(489,963883583378350274),(490,1035945575865442498),(520,96717644530287048760139807),(548,127006881996969),(551,13872496532316647596085),(559,1008921229322182856),(560,1080987069898670284),(561,1080987069898653896),(571,981902380739748003),(591,12618613369197029949527),(594,8670825501388973662362),(603,1008922878186037335),(615,8302034750498168971414),(632,118760410325113),(634,1080970574069645433),(648,12544195846072802320452),(676,1144037465285902431),(695,1144037465621479638),(697,1099007515789009059),(707,12617996333166656675871),(708,106389641527148872808964169),(710,122055522500720),(722,128657424294033),(736,8191345281055680061587),(746,118760746287249),(750,1810577),(757,1121523313090568337),(798,1153058410180837545),(807,1769983929903431738),(849,1121528812863496376),(853,14351864145614343290884),(854,633900564749383224814342373508),(855,14499438098204019703812),(856,14499483139698522718212),(857,14794631044877875544068),(858,15089787958356128956422),(859,136905372598448),(860,3449209),(861,106389051208818866430599248),(862,15436226673),(863,3547457),(864,16712081553),(866,14315015698961427202052),(867,1582216129875072045039775274549252),(868,14794640053176776130566),(869,3514711),(870,14942204997467551956996),(871,14351918195407746891782),(874,3383643),(875,3416379),(876,72844901930781155104465056),(877,3416411),(878,3252501),(880,3186967),(884,3350807),(885,3186971),(890,14647174204573161676866),(892,3285297),(895,3416373),(897,28413151358217949832331284),(898,3547445),(899,2629943),(901,1085497815008977040),(903,3547447),(904,3219787),(905,106663500726417),(906,9445831976552137760900),(907,2629941),(910,101166076797049),(912,981891382267494490),(913,3187015),(915,3252551),(916,873800593164091450),(919,873790697559441448),(922,16644186215),(923,67707815756651370304929928),(924,1531274456747122761),(925,27808540860932401333182484),(927,128656686538949),(930,1035934577795940454),(932,873797294629208116),(933,900826588974825544),(935,1053948976305422442),(936,279803768798023862292153180230),(939,3514721),(940,1144020968852832382),(941,3416421),(942,7342349128574266171448),(944,1116999371088609400),(946,6789226075724801400982),(947,8265069193209423577184),(951,131956832108628),(955,873798394140835894),(957,954869784503271508),(958,963876983758012502),(959,3383679),(960,106115422937242),(964,3800452668132514504777),(966,11474167581912007639088),(970,819721658540924933),(978,129207784521901),(989,96718234826097957422948393),(991,1387144423317872681),(993,73751264213560905136619668),(995,71032730835105008368394372),(996,8523413682233099305092),(1000,9150593984536293089332),(1002,16711950529),(1004,1062978719843754157),(1006,9002984002601856041117),(1010,73751411801025943231070356),(1012,15503769795),(1014,1004420376862843026),(1016,628941248031083332740756684932),(1018,9371954918370892693679),(1022,927840490963058740),(1026,128657827389637),(1036,981897980142665818),(1042,9150512897751291920504),(1062,819754099503210553),(1076,8670879544034813395106),(1151,1117015867253227609),(1152,17181843601),(1153,136355549855864),(1154,16644964582),(1155,864790092622274615),(1156,864791196093849657),(1157,1008923977697927257),(1158,1080990368634183764),(1159,7084369445960928378933),(1160,131956428709984),(1161,1040440377856123049),(1162,8523413693780588945577),(1163,1040455772025462947),(1164,8117553796212136861850),(1165,14462598659850004201478),(1168,68312389428000567644946627),(1169,1040453574143418569),(1170,129757137772732),(1171,9408897944465281007823),(1172,1067482314773233796),(1173,140204444623070),(1174,17114800318),(1175,1004404981955256466),(1176,17114800350),(1177,3383607),(1178,1697891148137685030),(1180,1724175665335251888982071854546948),(1181,17114800344),(1182,1062978719374139562),(1183,8006832785628465414291),(1184,140202162479263),(1185,995415925716025476),(1186,1121517267924459668),(1187,136905574064312),(1188,68311356266199657768845475),(1189,71032730681954579262865540),(1190,1058470171944444074),(1191,1085447232909942839),(1192,544759813722670512407171031194),(1193,7010605019008228155546),(1194,8744815140767158894724),(1195,17114734814),(1196,8670987650768714547362),(1197,140753864597707),(1198,17114734782),(1199,1099007517198532786),(1200,129206173786275),(1201,18740564065547416613601300),(1204,999917878962176183),(1205,1040449725718405270),(1206,169328549208069),(1207,8228238769203099328666),(1208,16711688375),(1209,9408825884121859932310),(1210,136903694655657),(1211,3416405),(1212,8892344075504450142368),(1213,1040432131384615062),(1214,918840439540416644),(1215,1148552061573234908),(1216,4464526445387645911060),(1217,8892199939422498898056),(1218,9187564022331767832712),(1219,1013431976647631002),(1221,614080526323379183558149144696),(1222,4464508415594027458596),(1223,170982179012664),(1224,1400655222199984169),(1225,17181909205),(1226,186922882998277),(1227,140754200232149),(1228,1085484621137838212),(1229,1058466323385409690),(1230,869297544769233046),(1231,104466155479194),(1232,77380144655278989221634208),(1233,72846451619420628195606660),(1234,8670960626972128469146),(1235,136903493492920),(1236,855787295844245658),(1237,9371950397727291392174),(1239,11275477105),(1240,36573252963067570082480160),(1241,1153058408301600949),(1242,927846537807249552),(1243,127008761372873),(1244,140754602877135),(1245,1148521271623344282),(1246,127008761110697),(1247,1085497812794343556),(1248,16711876789),(1249,140752253886645),(1250,8080529691030267969683),(1251,2892117),(1252,8191340772507713495187),(1253,3383639),(1254,16711852215),(1255,1153054011597529289),(1256,1697908742471475270),(1257,15772475590),(1258,17181909173),(1259,15503999015),(1260,1697907642959831108),(1261,93700274433745068726091831),(1262,127008760971335),(1263,9003069580890380656821),(1264,6789217066876279218312),(1265,15503581347),(1266,8892199942722308997289),(1267,127008761307337),(1268,9002880403865561612436),(1269,15436677288),(1270,126457260343398),(1271,16107765928),(1272,9003096595889933910148),(1273,1153055659790966941),(1275,1148552061573234876),(1276,17047027771),(1277,121510263562434),(1278,1013431423737135236),(1279,8744770122362064601220),(1280,9445831963908962345154),(1281,127008761045155),(1282,8523224525002375504008),(1283,8523265057399021838472),(1284,9445818450360092721284),(1285,999920078253891738),(1286,14228742341),(1287,13422960753),(1288,16107765905),(1289,16107315321),(1290,140204444623063),(1291,12618036868861905264713),(1292,66498668621122410465992799),(1293,123709621936249),(1294,13422960761),(1295,136903761469553),(1296,58640023527787414598860921),(1297,7084401006900703273116),(1298,70730351788226115544768659),(1299,17114734737),(1300,140754200461481),(1301,11437274092115052650518),(1302,3088727),(1303,1099002567986733239),(1304,11363739320698083385380),(1305,15436226681),(1306,11806208973589176557600),(1308,16644186153),(1309,136905574195384),(1310,968384434159100025),(1311,1121496923871936657),(1312,1099002567986684051),(1313,16644186225),(1314,855787295843999891),(1316,7121298999746992873632),(1317,17248821393),(1318,846813858430293966679389700183),(1319,1153055660126724284),(1320,127006882062499),(1321,17181909161),(1322,140754199945385),(1323,1531277205794627657),(1324,140203907621071),(1325,136905305424057),(1327,1148554810553671896),(1328,1153054009718071465),(1329,140754602647727),(1330,981894675970039877),(1331,11437274092115052650534),(1332,11437274092114985426982),(1333,1067476271016558792),(1334,106115154460831),(1335,12544222869869724082244),(1336,923343489412317364),(1337,106398090135931332913127456),(1338,995412627181142148),(1339,633899052780456474183688388740),(1340,77380255524893514437623940),(1341,131957302050973),(1342,1040435979809480854),(1343,8523251547150365376681),(1344,581900129783541974758851739780),(1345,126458065264724),(1346,1085491218744877232),(1347,1099002568590942386),(1348,140202431144126),(1349,8670825501939333480611),(1350,855787295844130979),(1351,7416419872882147115156),(1352,596758131666226236033095303300),(1353,140754200109240),(1354,136905036931259),(1355,8670825501939333480623),(1356,129208120172745),(1358,1067481766225600674),(1359,140753327587509),(1360,8892398125842777112708),(1361,8228103644170304241823),(1362,905324691983769766),(1363,9445602264933595480233),(1364,77378373754336014710841499),(1365,131955623403604),(1366,136355549708372),(1367,7969898764534040232084),(1368,136905573867704),(1369,129208120033446),(1370,1062978720179642575),(1371,1153054010724966576),(1372,9445602263833815416989),(1373,1062978719844098255),(1374,1153055661200597180),(1376,1040455773166624934),(1377,7969898764534040232086),(1379,1040455772025512099),(1380,140754200109225),(1381,139649252049017),(1383,126458199482454),(1384,581900129783541974758381977732),(1385,1004421478052601992),(1386,9408843898519362584720),(1387,14631256191),(1388,864790095776915513),(1389,102265856663610),(1390,139654621102206),(1391,8043744285420178628660),(1392,119858042708058),(1393,117659019452502),(1394,1531277205526192205),(1395,140754200207553),(1396,16644964520),(1397,17047437371),(1398,140754200461495),(1399,136354072313897),(1400,140754200461513),(1401,126455112474726),(1402,77380255524910559350882436),(1403,1153058410180813001),(1404,8265136760400524181693),(1405,1589821251902939204),(1406,968378385838825650),(1408,9003002018100078592196),(1409,4665206772184756009858194104090628),(1410,12544222869320035377225),(1412,62266099929281262238433412),(1415,129758144077987),(1416,2040001),(1418,1693419986855043128),(1419,36573400640615595303673875),(1421,999917328870744262),(1422,9445602264933595537584),(1423,4685768992811240399326955795775620),(1424,1040449725517078678),(1425,131952670613544),(1426,109962438058024),(1427,1040449725517078711),(1428,1144020970262388862),(1429,13624737989),(1430,9371810780636921716795),(1431,837765199746654375),(1432,8523395679382683590806),(1433,254426609642326730393683722865885989214686525366779908),(1434,12618072897658924228687),(1435,12544200349672429494291),(1436,16643334151),(1437,15772475558),(1438,16643334161),(1440,12617996333166656397331),(1441,510089935508051612032952303656),(1443,8154433759264740901000),(1444,9371909829042063024217),(1446,1080983765457256489),(1447,1040455772025577647),(1448,12986944728738331992096),(1449,127008761110703),(1450,990912328639266975),(1451,1099007515788984483),(1452,136350717116529),(1454,136905573867703),(1455,16711852216),(1456,16711852225),(1457,120411020501140),(1458,9003002018100078592148),(1459,1252047977422446613),(1460,9003002018100078518468),(1461,73752592536779443454697672),(1462,1121530462130593941),(1463,136355548889129),(1464,117661368910023),(1465,1116998264529788969),(1466,188022394642439),(1467,1153055660126675132),(1468,1103503968993730758),(1469,9003024538297440051348),(1470,1693419986183954488),(1471,136905574064344),(1472,2040033),(1473,4464535452587034869782),(1474,12618117933655130808342),(1476,9003002020299101733012),(1477,62266099888742817472839812),(1478,972888033719779497),(1480,11437373174605322559519),(1481,1396146674501804054),(1483,15033172026),(1484,15033172059),(1485,139653412798577),(1486,855786745484386458),(1487,8154307660125851435165),(1488,139654083887207),(1489,77380144799410672119652512),(1490,1035945575865442501),(1491,8892344072204908544136),(1492,8117553796212875288733),(1493,633899052448311481571269017732),(1494,918838239980290180),(1495,1387144423116546093),(1496,140754602696891),(1497,1153058410180829353),(1499,14124447072712326717601454937149063172),(1500,11437553318590484504614),(1505,132506923581642),(1506,1080970574069645385),(1507,873790697559441521),(1508,127008761176239),(1510,1080970574069645353),(1516,140754602959063),(1520,9408897926320587399322),(1521,17181958207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2172568,get4 s2172568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2172568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8243b085ed09e9 0xc2c38a837a8413 0x83e003869d0c5e 0x26fc3f281370cd1) (w 0x8d433380070c5e 0x1a74185820f046e 0x1d82107c62f0e26 0x83c12ec2bd1442)) (q (w 0x1d842e9872e841f 0x19a2130c2bd0572 0x9d6317830b0266 0xc2c13a826106f5) (w 0x2602130c20f0032 0x1dec3b088ff053a 0x3b406089b30652 0x1cbc31180ab02ca))) (q (q (w 0x8040e5826904e2 0x1ddc33384270bf6 0x29e41078039006a 0x142c317871304c2) (w 0x1c185825d06f6 0x3b411f828a81db 0x1c01c803704ba 0x3b6317830b0cd2)) (q (w 0x8240fe84270bf5 0x18bc18589c30cce 0x13d2076c0ed041e 0x3b434c8761041e) (w 0x8260f981e681db 0x3da107c69b0cc9 0x137c243425d89be 0xea213ac3a704c3)))) (q (q (q (w 0x4b4175427f884a 0x1c4aa42838272 0xce60038928857b 0x17a1a8c0071295) (w 0x1c4a1405f800e 0xd8e00389f086af 0x26621cbc00712f9 0x1c4df439b800e)) (q (w 0xec600389fe875f 0x2a821d9c0071411 0x1c54043b9800e 0xf5e00389fc877b) (w 0x1c521eec00714e9 0x1c3e44413800e 0xee003803a8863 0xe2194c0070651))) (q (q (w 0x1c03b4039800e 0xde003803680ef 0x1f1a039c00700e5 0x1c4d144a3800e) (w 0x152e00387f08a1f 0x2b4203ac00700e9 0x1c5484585800e 0x16560038b088b17)) (q (w 0x2bd22d1c007163d 0x1c53b45ab800e 0x18de0038a788ba3 0x2eb2350c0071715) (w 0x1c5d546c3800e 0x1e00386ac8da3 0x284a1bec37d0929 0x145c2c046ad944e))))) (q (q (q (q (w 0xa4c13b46d382b2 0x119c4b78a0a8dcb 0x117435385968ddb 0x9c430e82668d4f) (w 0x9c61c585ae84cf 0x1bde34e82370c2d 0x3c00680110eed 0xcec33c47019002)) (q (w 0x19ea38dc6870e2b 0x6b42d8471f867a 0x117426c858e8e5b 0xce418986688e5f) (w 0x199418283ae8e87 0xc0c33347558cd2 0x1d5429683d7075e 0x1dc609381188edb))) (q (q (w 0x1fa4069859d0071 0xf244b589b70b6a 0x109c09c805e8ef3 0x11d423987768ef7) (w 0x18a426584868f0b 0x25241de478788ca 0x17921dec5a10402 0x131439c478b83ca)) (q (w 0xc0412082e68e73 0x1e4e15a863a8f1f 0x183a3cbc30f0671 0x2e941f74799846e) (w 0x6a40e6479b87da 0x18c4060848a8f3b 0x74415187f88f3f 0x30438981b30ffa)))) (q (q (q (w 0x3ec07e809901ba 0x1bc03680710522 0x1be046808b0112 0x14d42a085911039) (w 0x18d2389c08f0116 0xe0c1d5806f13a2 0x1441f683ef075a 0x2084249808f0112)) (q (w 0x28742dd85dd0e26 0x3ec04c80dc80df 0xacc0e8471381fa 0x1e860468089035e) (w 0x28c2e2869b1051 0x1be03784bd103a 0x22c044806d0e25 0x1e9e285898080db))) (q (q (w 0x18e23d5c3890751 0x45428347af8c32 0x1ed630f8a188f63 0x17543dcc3890755) (w 0x1756507805108f2 0x1ebc2ea86951051 0x1ebe34a87ae8bab 0x1af63d786bd1051)) (q (w 0x64c2d681cd135d 0x167416e80bb07da 0x1ebc41483a90d7a 0x2044243848b0712) (w 0x22402780510baa 0x187c30c808f011a 0x20a22eaca1f05ca 0x290c2eac5d50d82)))))) (q (q (q (q (q (w 0x1ebe39880b08d7b 0x175441685991465 0x1f2608a82ec8f8f 0x169239ac5d50e69) (w 0x187c24784870f8e 0x20c23e3c6190bba 0x137c3d546ad8d5a 0x1ab23e6c0510f8e)) (q (w 0x1f342ea882d00de 0x205451e83ec80df 0x20b4047808900de 0x1443e387ab0baa) (w 0x1a14334406f8f9a 0x1f3634e89c28f8f 0x253c07a80d11001 0x20b404580890522))) (q (q (w 0x1cd441082dd0baa 0x34c5c188148fc3 0xb742ea882d018a 0x13aa16ec7351042) (w 0x23c0448815149a 0x272c028806f0f72 0x1f8425986350ed2 0x16642d286bd1052)) (q (w 0x175441687351042 0x1fc45908a1c8fe3 0xb742ea882d0c3e 0x169435e88290fc2) (w 0x12cc39a88210b32 0x20a434d861485bb 0x20b4047808d0b8a 0x1af42c645a58baa)))) (q (q (q (w 0x207416e85350f6a 0x166c20485dd0b4a 0x1c439a88210b32 0x1443dc84f100a2) (w 0x1be03785d5105a 0x2842038c6270cc9 0xb7605184e30d82 0xb744168a1b0145)) (q (w 0xb7620285008147 0x1702051ca4b0145 0x10d459a44f188ea 0x16361568a7e886b) (w 0x30a13ec29b04f9 0x13407e80fb0132 0x2082026c08b0112 0xb2c31f408b8f42))) (q (q (w 0x169631484dd01fb 0xea41c18b6d095d 0x1e1c23284cb128a 0x14631482e500a2) (w 0x14427082cb00d9 0x287c03640518b4a 0x25d4026406d8596 0x14403682cb09ae)) (q (w 0x17b433240519486 0xb960f285e080db 0x208440689b71029 0x18d42dd85cb097a) (w 0x28e051881d00de 0x16962d881951771 0x1da44998a3300de 0x1be400829b0146))))) (q (q (q (q (w 0x74c0e8816d0325 0x74c0b681d08147 0x20b2044c08d0112 0x144414806f0d6e) (w 0xaa028c08f011a 0x1724406882909d2 0x1443fc86270b9e 0xae02887f91472)) (q (w 0x25d2028c0890325 0x28fc044819309d2 0x16f43fc880d056a 0xac02788210b7e) (w 0x2263138ab080df 0x173c406808d856e 0xac03785eb0ff2 0x16ec04587f880df))) (q (q (w 0xac037882d0b9a 0xac58888088057 0x17743e68a1280df 0x1bc416802b1012) (w 0xb14028871c8117 0x202402785cd0ff2 0x22c037882d0056 0x137c0608aae8057)) (q (w 0x69c143404f857e 0x1be236897280a3 0x22e060863104dd 0x23e416802b0d59) (w 0x19b22e0c4df0915 0x6422eac62f0602 0x12f40dd45dd82de 0x1ab64ea808e8bd7)))) (q (q (q (w 0x23a35bc2cb135d 0x1adc02646bd943e 0x23c35e86ad009b 0x20a435e89971052) (w 0x132356c901011e 0x1ab434488290d7a 0x1360158831011e 0x13235bc2c30c7d)) (q (w 0x1a2441486bd1382 0xac418808f0d5a 0x20a435e80fc809b 0xac41886ad0d12) (w 0x26bc047804d0c52 0x23c35686891052 0x2b9a015c02b1062 0xafc136404d8d1a))) (q (q (w 0xd0c143408f8182 0xa4c12a46ad848e 0x1b0617f86688d7b 0x26d22cac00f0b29) (w 0x189c43c471d8056 0x4400784308e6b 0x279c3c3c02b001a 0x3400887448f43)) (q (w 0xfba3a2c02b001e 0x8223dac3eb0872 0x86c597420982de 0x1e2e2d0878a8f73) (w 0x2c0a3e6c59d158d 0x18ac10647a98f52 0xede01983b6841b 0x27e2010c02100ad))))))) (q (q (q (q (q (q (w 0x4a402f40578cde 0x6fc02b47e18056 0x1fc62e48842837f 0x1c0401c8037051d) (w 0x15b456a800f001a 0xac2ca47018056 0x1fe601f81d28b2b 0x23b2400c21903a1)) (q (w 0xeaa404c8ad0b8e 0x20361f583ed083a 0xf145bc481187aa 0x20761a48678902b) (w 0x59c097803f01f1 0x10dc20a84609043 0x20b62e388ac9053 0x211a418c5bd1161))) (q (q (w 0x23b2480c5bf0b72 0x1a82480c9010fe2 0x22c2350c02b001a 0x1a8248ec5bd0b72) (w 0x28408b491f81ae 0x140409681169253 0x61441b49378a12 0x22342dc88889287)) (q (w 0x1aee25a86ba928b 0x213a4a4c4190811 0xef403a494b8c8e 0xff4086811500be) (w 0x7842f0802b080a 0x100c20287fd0e92 0x454089861d0c32 0x16bc220871c877b)))) (q (q (q (w 0x1d260a986190b62 0xf924a7c1a9039d 0x33c03943e589d2 0x25961658aae92ab) (w 0x21724b3c5cb10a5 0x1d2442e496b8b76 0x25be31388630b76 0x255c4b9c5c510c1)) (q (w 0x25be4b7862710c6 0x2ada4bec03f0395 0x25cc4314989846e 0x2666321885e932f) (w 0x268e0a9814b0a05 0x17824d6c3c50955 0x19741ab89af83ba 0x1ff24d9c02b0c32))) (q (q (w 0x186c10e82e31232 0x197c1de82ec9233 0x26cc48c85e10bce 0x191c321884f10be) (w 0x191442c861d0c32 0x16ba1dec96f10ca 0x191442c465f887a 0x217c08683389233)) (q (w 0x141c3238643109e 0x19744b788650c36 0x25bc43289190056 0x190c2ef885e9233) (w 0x24644b788650c32 0x216420189989233 0x24644b788650c8a 0x52449443bd877a))))) (q (q (q (q (w 0x24a606d828e9233 0x100600b840103d1 0x25be21e838b080d 0x18dc334813704d5) (w 0x19924ccc02b0602 0x18da3a1c02b0e86 0xac29285270d86 0x223432688da9367)) (q (w 0x26fe2e4883e936b 0x237431d864d0582 0x199c2f689b50b8a 0x19343a189b3059e) (w 0x275610e81e69387 0xb3c4f8c5a10bc6 0x1b0c20c86790bbe 0x2bac4e183110cc6))) (q (q (w 0x270e01587431366 0x1ca24f8c9f10bbd 0xac007800d0022 0x27c620c89f08e53) (w 0xc043a183110d86 0x224433c802b0cce 0x26cc333830115ae 0x24124fac9c30e86)) (q (w 0x25644348599041a 0x19dc0a98729087e 0x4dc2fa86630cf2 0x26cc56b88910bda) (w 0x270c3a189f50672 0xf2455948698056 0x171c444887f13fb 0x19dc10f85710b72)))) (q (q (q (w 0x21a403e80790cf2 0x17b44da83390a5a 0x26cc56b889113ea 0x21a601589c30e86) (w 0x62c4ffc5c9106d 0x198c434824304de 0x17b44da8339026e 0x270c3a189b313ea)) (q (w 0x16c448248698056 0x191447e49b38bda 0x71c4d949b591ba 0x17640f28191041a) (w 0x9044cc82ed04de 0x17d4096813710d2 0x1d0c4fa86630672 0x147c28341c78056))) (q (q (w 0x21a625d8a16841b 0x4c1d5805d0325 0x54c55143ab802a 0x26ce1a2867e9333) (w 0x14044e1c12d1231 0x27d6236850900de 0x282601580111685 0x17c1ab83fd0a09)) (q (w 0xac182830305ae 0xac19c85e085af 0x2f415d87e4941f 0x23ec191889e8fcb) (w 0x159c2b488249423 0x444c548258056 0x804137498b8056 0x28661598afc9427)))))) (q (q (q (q (q (w 0x11ac136818b006d 0x286e318862308d2 0x287623284cd0919 0xac291851f00bd) (w 0x148e2f685e28a3f 0x16d212fc2b304bd 0x34008800f0076 0x16d250fc02b0b2a)) (q (w 0xac15e4a21878e 0xce60158338857b 0x17a1a8c02b06a1 0xac1ab405f8056) (w 0xd8e015836286af 0xe6a1cbc02b072d 0xac1d7439b8056 0xec601583b0875f))) (q (q (w 0x1c2a1d9c02b0765 0xac1dc470b8056 0xf5e01583d68773 0x2b521eec02b07b9) (w 0xac0084a278056 0x36015800c8023 0x143a007c02b001d 0xac2c2450f8056)) (q (w 0x162e015858a8b0b 0x16aa2d1c02b0b45 0xac2e845ab8056 0x18de01586368ba3) (w 0x1b42361c02b0d85 0xac00346d18056 0x6e015801a800f 0x1db23aac02b0ea9)))) (q (q (q (w 0xac3bd476d8056 0xae01587968ef7 0x1e5e473850d11b9 0x1702519c5bb15e5) (w 0xb8c4ea4a37816e 0xc0c0ec82e685c7 0x275608c805f0296 0x65e14c81971771)) (q (w 0x233a14cc32d050d 0x3543504a398b8a 0x1df40d48ae2947b 0x16ec465846b08d2) (w 0x16ec46585b108ca 0x1db23bec4650c3e 0x1a0c3aa476d8d36 0x290e18183dc947f))) (q (q (w 0xc14523c30300bd 0xbf417d805e9497 0xbb40a5811885fb 0x29762948182949b) (w 0x1b0a0f0c1e1001d 0x19a43328a758bee 0x29e6313862494ef 0x14341ce8afb0d75)) (q (w 0x199429786c29503 0x137452f4a918cce 0x18b453a8a909537 0x19244424aa18766) (w 0x18b43e34aa38c96 0x1c5c12a47c78a52 0x1e943dc471786b6 0x17a55bc61f0bce))))) (q (q (q (q (w 0x2afe280810d07fa 0x140a562c4671416 0xc1c02f4abf957e 0x6bc14543078612) (w 0x9ac05e83ae958f 0x18bc18085d5159b 0x18bc3318acc95a3 0x2b3619e86788cc7)) (q (w 0x178c2ef817b03cd 0x5d40b881cc82f7 0x2b561a1867e82e3 0x289e513846f0961) (w 0x2b9e01684eb01f1 0xf4a4f4c62f13d1 0x166c01b44398872 0x7e411e4aeb8b3a))) (q (q (w 0x3a11ec1d1039e 0x2bce0d9859d1582 0xf3c1e8800d0075 0x8fc1538a7e95eb) (w 0x18340fe823895f7 0x11bc3ac4aff8c2a 0x11c42584b0388e2 0x443ac4b0781b6)) (q (w 0xcb41744759801a 0x2c2e1e785b69613 0xf4419f8341143d 0x2bac5858036961b) (w 0xea585c28f1252 0x10142ef4b11879e 0x441e58a269627 0x289e1e189128797)))) (q (q (q (w 0x16da4d6c4c91359 0x1dc2cd83cb050a 0xd2c5798af5143e 0x2bd21e5c67f0692) (w 0x2c1c33f83490696 0x287a1e5c3cb0026 0x15ac2b686790692 0x6d44944af38796)) (q (w 0x1f32494c24b001a 0x6d41478b0b0952 0x92458885b6960f 0x24a40da8b070c42) (w 0x1e1a494c56d0ad6 0x19d449487010c42 0xf2c2b6856b15e6 0x1c062e68b248797))) (q (q (w 0xfa2494c6831541 0xf242da4a0d941a 0x18c40608a1c9543 0x12b41e8891e943b) (w 0x63c133491f8956 0x108c1ee86c315e7 0x133450e80c10916 0x13343cf4a1d8c5e)) (q (w 0x12f424a4b078efa 0x62c4a74b0b8a6e 0x1bb439f8506929f 0x90400e46ed88ce) (w 0x17e454f401d8c5e 0xcb458e4b198622 0x1d6258ec357061a 0x11cc16e4759801e)))))))) (q (q (q (q (q (q (q (w 0x52405080dc85bb 0x17c1fe850e963f 0x2cbe15f8268964b 0x2cd64748b4911f9) (w 0x239a59fcb6f108d 0x18925a1c8d10a82 0x15044724b458b3a 0x30a5a4c8fb119e)) (q (w 0x2d2e07c80fb025e 0x5d62db81750c49 0x22cc46884bb11cd 0x4a408b4b5b9216) (w 0x2dbe2dc888c96db 0x2b6a4a2c9f91289 0x52c2824b798c8e 0x8742f0450582a6))) (q (q (w 0x2e1e2e288fa9707 0x2e2e1a28347001d 0x282a5c7c1df02f9 0xf4a5cac1530296) (w 0x11d403a4ba58942 0x26c5b64bab88e6 0x2eb65c388fc96db 0x23da5dac5c511f9)) (q (w 0x222a5ddc8910c96 0x2eec5dec6470c86 0x2efe34e86129777 0x2f0645a85c711f5) (w 0x2f2e239847500ed 0x243a5e7c5670a02 0xa4c4504907920e 0x2322483c90710f2)))) (q (q (q (w 0x21a446648c98982 0x29c32188af11d6 0xafc13548699396 0x2f462e2888c921f) (w 0xe0c1e94bd3911e 0x21ec14b88648707 0x2f5e233850097ab 0x1da5edc943109d)) (q (w 0xd321c2c73f070a 0x6fc4244bdd80fa 0x12aa0dfc88f11fa 0x11d43d84bdf89ae) (w 0x2f96006843f0f63 0x2f9e27883850a01 0x45a5cdcb9b11f5 0x2efa5f4c12d0296))) (q (q (w 0x2fa42844bbf846a 0x2fae183826a97d3 0x2fb609b813904dd 0x2fa25f7c9f91121) (w 0x1ca5f4c015080a 0x15ce3128573048a 0x19da5f4c47317d1 0x9341944bf18ac6)) (q (w 0x238a5f9c625049e 0x17925fac8cd0a82 0x272403b4bf783ba 0x23b430088f29393) (w 0x17fc2fe88ea8c03 0x14844fd45fd8c02 0xea421185008bff 0x173c42443a99656))))) (q (q (q (q (w 0x5345b646019166 0x2fe62808507029b 0x17925fdc0d1006d 0x219a5fec5a103b6) (w 0xa1a5ffc87d0646 0x4440394c018566 0x300e0eb85e08223 0x97407c82c502cd)) (q (w 0x5f60c4817c980b 0x2222603c5bb0e89 0x171443b4c098c8e 0xda606c8791817) (w 0xc6443b40998132 0xb3407a4c0f913e 0x2aa60958aa89823 0x228a052c12b0149))) (q (q (w 0x220a609c8650542 0x122a60ac8870a82 0x2d0c47e4c17817e 0x2cb659688909687) (w 0x223260cc0a1006d 0x3841474c1b80ae 0x66c53440e1850e 0x229c46488b68337)) (q (w 0x1ec5b644b7896e 0x2fe4376873f116f 0x6d414348c988ce 0x1fd603e87f494d3) (w 0x2fe641b85bf1111 0x21125c7cb8f001d 0x21ca60ec8f50b9a 0x21da60fc89b0646)))) (q (q (q (w 0x2f1c00c4c219422 0x21dc2e48834978f 0x309612684309847 0x16745c781b1001d) (w 0x11042db4b8f849a 0x1b4631686d0984f 0x1dda614c11305dd 0xe41488297051a)) (q (w 0xc8c44e428d806e 0x9345454c2b90ea 0x152e194854a9517 0x184a616c68914c5) (w 0xa7441c4c2f8876 0x16f4477429d8536 0x13144554c319166 0x24941d28a46898b))) (q (q (w 0x229426388ba9157 0x8be1178376914b 0x22ee45785cf1089 0x291e173821506e5) (w 0x2e72619c2410c49 0x304261ac62309f2 0xc745964c11805a 0x440898508863b)) (q (w 0x8740f44c3788e6 0x13124d4c9a905da 0x42262c8a50986 0xffc03b48a587fe) (w 0x30ee060848e9873 0x8ba61ec51b090d 0x2e0c54b422f865e 0x262e006898a987f)))))) (q (q (q (q (q (w 0x2fd23e4c24f0f91 0x3a434c8690c86 0xd5a5fac341067e 0xffc2844c418606) (w 0x159c33b43ff85c2 0x2f3e61c8bce9887 0xb9a584c2471611 0xbb217dc2fb03ee)) (q (w 0x42c2814c398bb6 0x1e145208776988b 0x215414b886c8eef 0x214c14b886a8f0b) (w 0x2906323888c90ab 0x1772623c2ff0cd5 0x136461e45dd83e6 0xd5c55f4c3d88ce))) (q (q (w 0x31260ee805e957f 0x19b25cbc647172d 0x2822625c62f0d86 0x2141af4a09801a) (w 0x147c5624c4d8106 0x16841268584958b 0x2c4e2cf8b128b0b 0x2c725b4c62d16d1)) (q (w 0x140a58ec357046a 0x313e3aa810d0c36 0x3146162816506f5 0x8160c481db0409) (w 0x14261dc6311875 0x18b424340518492 0x3156525866a98a7 0x1d9a629c46718a5)))) (q (q (q (w 0xc3433547678022 0x1bb45c44c578bf2 0x19941d7870b0256 0x148431683b300da) (w 0x7560ea82e698b3 0xbb262dc21d05d1 0x137c3cf4c5d849a 0xdec0af83ae98bf)) (q (w 0x2a9a630c69d0cd6 0x72a553c2ff065e 0x1e9456241cb8102 0x318e0c7805e958b) (w 0x319644d82a110b9 0x30f2633c3fd1495 0x119c2e04c698c5a 0x86c0b981bc98d7))) (q (q (w 0x31be41485de98db 0x1422638c0ad0041 0x1d2171c67505c6 0x1022639c3450b0a) (w 0xee455d4c75802a 0x13cc30c806c9577 0x8742f685231706 0x2b162018ac489e7)) (q (w 0x31de5058b6d1711 0x282c5c4814b16d9 0x19f619d867c9713 0x2faa63cc23106e1) (w 0x62c1334beb8572 0x53c07d42b98572 0x100c3d24c7b828a 0xd5c27b87a498fb))))) (q (q (q (q (w 0xff42ef4c7f8c3e 0x1a1c33b4c819896 0x321626f8c529907 0x21d25eec07b17b9) (w 0x227a643c89d0536 0x148463b4c898b8a 0x21dc0cd88469917 0x192c422419b913e)) (q (w 0xcec19e898a991b 0x31c0568962991f 0x258e0578c70815b 0x44616e81110a05) (w 0xd5c27b85f517f9 0x14044e1850897fb 0xa5614a88629387 0x119c290862d0ba1))) (q (q (w 0x1e363c686e48ba3 0x212a53aca750cd1 0x1a642d54c718b92 0x173c42545ab8c4e) (w 0x172441c4c91916a 0x227c4c8819a9073 0x211c44688ed10c2 0x264627489ea8337)) (q (w 0x211a649c4d701f9 0x27044304c958b7e 0x259627489649383 0x264264bc68d0c75) (w 0x1a0431c863b0596 0x7ec30749918c4e 0xd5c1d786671933 0x26445dd4c9b8a4e)))) (q (q (q (w 0x1a5464d806c993b 0x21fa64dcc9d0c4e 0x171c4494c9d8b8e 0x327e21e83ec9127) (w 0xc52650c41b0bf5 0x3286650866d0256 0x2e6a044c2cb0111 0x25125cdc9911936)) (q (w 0x25164c88c9b0112 0x29024c8c2c31561 0x20b464d8b9b0b72 0x326c5cd89451482) (w 0x25162dd889a905b 0x223a5cdc64b11e9 0x191c47e4c9b8b76 0x32962dd88f09947))) (q (q (w 0xc9619286050ce5 0x1602302c82d1209 0x145c39d4ca782ae 0x2141b04ca9815e) (w 0x55c4d843618106 0xb143fc431b8636 0x1dee101877a8ff3 0x2923b8c1410ee1)) (q (w 0x18bc0e340a585b6 0xb6e03e8400838f 0x2e92200c6291535 0x94c48349b18882) (w 0x2a6e2908c52920f 0x19f2090c5530241 0x1a7462b467d8d22 0xc76167831c974b))))))) (q (q (q (q (q (q (w 0x168a2c5c5a10b15 0x18bc3a145a3836a 0x836233820c8e87 0x2a42014c4bb0051) (w 0x124c5834a918c5e 0x26b623289ac960f 0xb7251bc46b146d 0x2f942784be997d2)) (q (w 0x2efe2fc8bbe97cb 0x27d2629c34512b9 0x143435d49f58ac6 0x28762328a1c8d77) (w 0x313a464c4831191 0x1643f24c4f8a4e 0x2b461208ad08fcb 0x26a20bac59d02e9))) (q (q (w 0xcbc52349a98482 0x30963108c24948f 0x32a262bc5211909 0x275408d4c85896a) (w 0x27561158aa68237 0x30123c6c2930f19 0x106c4b74aa789be 0x1e1c10e85e71706)) (q (w 0x54c602c71d0b6e 0x154c2cc855d0cf2 0x32ae3458ca98cee 0x1a6c58c83d714ed) (w 0x15b46024cad8c5e 0x166433c89b90cee 0x189c0034bf197e2 0x287615f8a1c800f)))) (q (q (q (w 0x3092184c3090fc9 0x4c08d47e5849e 0x2a0625a8a808237 0xc6a553c03f154d) (w 0x255c651431b897a 0x1816302882d111e 0x11fa602c0af08fd 0x442612c0af0a2e)) (q (w 0x44616e876108ea 0xb76272815d0b25 0x32be00a801704a1 0x294a658c4e914bd) (w 0x32c44f58cb38d2a 0x32cc4fc4cb58c4e 0x32cc5fc4cb5996a 0x2b2448e4bf9996a))) (q (q (w 0x1a042dc82530336 0x44007874a8337 0x1a045764cb5801a 0x66e5fc86270336) (w 0x2fe40cd86471741 0x19e20cdcbf916de 0x13a43514b6f8d12 0x189c64b46a38592)) (q (w 0x16ac5dd4ba18592 0x27b20cdc19b1742 0x16ae3138cb31962 0x210c2e38ac91159) (w 0x16ac47686810b92 0x16ac32388f08b57 0x183a0cdc19b1112 0x25722d5c61514d6))))) (q (q (q (q (w 0x192c47a84f389e6 0x328c48288250d06 0x66c302c88f0c0a 0x12540cf83b68337) (w 0x24cc4e58b910dca 0xede651888e833f 0x2c641ab8a7512fd 0x85c0de49ed8d06)) (q (w 0x1812535c1d3039e 0x258c12a4605905a 0x292c1d78666905b 0x1a543aa85250a4e) (w 0x18cc3028a758c4e 0x31cc2cf894c9723 0x13a407e494d83c6 0x93c08a8be09743))) (q (q (w 0x3104333494d929a 0x22448e4be18cca 0x23b464a8b9111da 0x2fe62dc8b919722) (w 0x31062e380891159 0x1fc20abc1570b05 0x160e5c88bf91882 0x1fc62b483470cf5)) (q (w 0xb8a5c8cb9d03d1 0xbaa171c5e71796 0x17f433944fb89f6 0x2fe663888fa8bfb) (w 0x2ec2620c6431199 0x13ec5fb4bb18d1a 0xdc01c828a89f7 0x292c1fe87b08517)))) (q (q (q (w 0x3643b24c718cb6 0x17f43218c2a8ecb 0x31ce14982788bfb 0x203264ac64311d5) (w 0x118a1c4c3eb0712 0x110e28084430a4a 0x118e28489490a05 0x118211ec5950479)) (q (w 0x25261f683eb083a 0x325e0ca817f0399 0xbb25abc24d16ad 0x6ac0e84c5b98b6) (w 0x12c2658c22d1947 0x1b1a65bc03b006e 0x1b1e3d687e71046 0x28221b5c36b18b5))) (q (q (w 0x32ee65a8cb98b9e 0x292c21084e70b1d 0x1a5c28e8a4f17c2 0x22ee32188ba97c3) (w 0x1f224e2c24f1389 0xb2c5524cbd83ee 0x1d162de8744997f 0x16ca345c68b05a5)) (q (w 0xf4660c3d30072 0x9c42804cc387a6 0x330e2788cc308e6 0x30da662c5c7115d) (w 0x330413885830e5a 0x30d4312824d049e 0x33062c18cc306ae 0x166c00c85c70e95)))))) (q (q (q (q (q (w 0x149427840198b3a 0x33042cc8019144a 0x9c43f2474b8b06 0x16c2660c6250a02) (w 0x11cc2188cc38352 0x331e2c184f11982 0x149c19c81dd09f5 0x13ee2928a4b06ae)) (q (w 0x9c42d981ad186d 0x30d431287e50786 0x1d2c2c18cc706ae 0xd441483e8998f) (w 0x13c42808be70076 0xec01a83e89993 0x14942ff8461144a 0x166c2ce85991992))) (q (q (w 0x160c3a58cc70c3e 0x5cc6148a1e8e97 0x10c4614c5b10362 0x13c4660862308e6) (w 0x1d2c4f74cc18b06 0x331e1e187e88e97 0x30d431287e50e96 0x1d2e2c18cc106ae)) (q (w 0x6401d882907c9 0x187c278850117ce 0x160c2cc859d0b36 0x6401d83e49983) (w 0x14942ff8461144a 0x166c2ce85991982 0x1d2e2c1874b0033 0x1d2a660c21b0b61)))) (q (q (q (w 0x6a44f7474b8c4e 0x1d2c27880770b62 0x22942804cc98b06 0x332e03e807b08e6) (w 0x110a664c74b1992 0x18943f283cd114a 0x1f403d8357186a 0x1d2c66484438b06)) (q (w 0x89c3c647e58c4e 0x23cc61588450f1b 0x308c321885f113a 0x160c3d087e4986b) (w 0x1f963a5807d00f6 0x4542788b9d06ad 0x18842cd859d00ee 0x1d2e2c1874b0fca))) (q (q (w 0x18941268b1117bd 0x166c2ce8cb68fcb 0x2c4658885ae973b 0x13c45ce86270fc9) (w 0x93458847e588da 0x189c27d8a87144a 0x28945ce4a878a4a 0x14942368a870b32)) (q (w 0x29145ce8442944b 0xf4425584b109a6 0x189c2928a4b144a 0x160c3a587e508da) (w 0x440078cb68887 0x189c34c86c08957 0x1f961e689208e97 0x110a490ccc511e5))))) (q (q (q (q (w 0x9c4284444394ea 0x10c42398a7905c2 0x11d41278a7884e3 0xce2138c27105c3) (w 0x79433682ed021a 0xb5e12682d717fa 0x219443d878d1095 0xc0461a88fb1146)) (q (w 0x6a40b982ed05e2 0xb5c5fa8317032a 0x110c138824d168a 0xcc408985830c4e) (w 0x110c2c185b10e3a 0x16c200cc5830032 0x11d421842718e3a 0xffc03b42d788e6))) (q (q (w 0x645e582e114f2 0x76417643ff8886 0x14941ab8a4b0f1b 0x6cc2d84a25849a) (w 0x1f403d834f148b 0x110c1ff85830032 0x1d2c27c8a24950f 0xffc1268a79150e)) (q (w 0x13e6201896087ff 0x16d40d783e513dd 0x2a7454a83e5869e 0x1ec2218a4b0f92) (w 0x27ec20c859900fa 0x142421e882909e2 0x16742cd8077022a 0x641ff861f0b06)))) (q (q (q (w 0x189c5f0401994ea 0x110e0d689ee87ff 0x28960ee85f10bc1 0x16ba00cc3ff0031) (w 0x642c183ff8882 0x85e10b85b0950f 0x15da54acb9105dd 0x54c6144b119622)) (q (w 0x77c13882ee9723 0x29428342ef801e 0x1a5c28e838b149e 0x189c2188b110b5e) (w 0x160c53c82e10032 0x293e24a88ce814b 0x22d2490c6431241 0x234c47488fb0ea2))) (q (q (w 0x12dc5aa850b1242 0x16bc1d683c30716 0x160c17080730a6a 0x2a1c05285650aaa) (w 0x13ec4d244b78032 0x44c0a98073096e 0xb845438019014a 0x2942398430814b)) (q (w 0xbba052c58305c2 0x9345a284ff1722 0x160c5438627014a 0x7a2052ca750032) (w 0x278c00742e183e2 0x1cc1278a9485df 0x138c5bf44b780f2 0x271227dc0a50c32))))))))) (q (q (q (q (q (q (q (q (w 0x287c2da80750436 0x1d4438e85b48ea3 0x154427d83d30ea3 0x16742cd80190a9e) (w 0xf9227dc583014a 0x4545f28a9513f6 0x1d4403e843b00ee 0x16742cd86210032)) (q (w 0xf962c180a50b32 0xf242508a5b0c7d 0x13ec1f284410aee 0x160c05286190032) (w 0x66227dc7d507cb 0x11042da81b7058e 0x167400c85770fea 0x13ec1f28583014a))) (q (q (w 0x18e41b5863e89f7 0xec2508af5022a 0x6427d85610ea2 0x16742cd86210c32) (w 0xdae1f28583014a 0x29a414581151529 0xf941b5832d0562 0x16642ce859b0c42)) (q (w 0xa2e53a8583014a 0xa2c0898153096d 0x2942cd859d0b32 0x16ba00cc5830032) (w 0x24c400c40a5879a 0xd427483888517 0xac600884310076 0xac41b5ccc700e9)))) (q (q (q (w 0x6414585670b06 0x445e28cb48563 0x166c22185b087cb 0x160c1f2c3e500ea) (w 0x6414582b10ace 0x9345c58c288563 0xd1449644318b3a 0x160c21882b1001a)) (q (w 0xa2e00c828b0ace 0x5c00783d30f99 0x30b46218a1e8563 0x642c1828b0d12) (w 0x15a41a3867e8517 0x21da145c0190516 0x1c54d444384ee 0x1286270863c800f))) (q (q (w 0x128225bc62915ed 0x18a435b44a18c52 0x1c7440044fb89c2 0x247231ecbdd069a) (w 0x1a2440489930d12 0x4cc245463f9326 0x240235bc167025e 0x1a2426e862901fa)) (q (w 0x4231fc63f1326 0x2d123a8c5670ad2 0x166c4d847cd849a 0x166c1e947f58b6a) (w 0x20261c587e89003 0x19fc0a584630a12 0x24865318a1e923b 0x2d7a0acc15906b9))))) (q (q (q (q (w 0x1fc4490499394b6 0x18fc4c986891886 0x87c3fa82708fe3 0x19dc33c8569069a) (w 0x264c3448a5f1886 0x18fc02686290fe2 0x29461b404d939a 0x16c48c463f8b36)) (q (w 0x1fc64e1840908c6 0x137431486810c71 0x8f45e3404d809a 0x123c05b83e48feb) (w 0x159c2b4843108ce 0x123a1f2c62d0a42 0x246623385210c5a 0x15a41f286831241))) (q (q (w 0x56c52443e58ace 0x1fd621887f49243 0x264e32f859d179d 0x3c407788a50fea) (w 0x140427886870226 0x174454d85031232 0xf944d984670a42 0x2962cd80a48feb)) (q (w 0x8cc30882031979 0x10dc21e85b5036e 0x229603b81150a12 0x6a4300c7010c01) (w 0x147c452859d0b62 0x264a28fca1f08ce 0x147c278c50109e2 0x19fc1a38a1f014a)))) (q (q (q (w 0xf944d98ad50fea 0x18fa1f2c04d08ce 0x147e4d983a91656 0x1eac03a81150419) (w 0xe0c2d78a1f0fd2 0x147c2b3856905de 0x83623383e51656 0x42177c62d147d)) (q (w 0x1e1a1c1c59b0fca 0x16d21f2c5670ad2 0x147e0d685b11002 0x1c5231fc68318b1) (w 0x147c30047e58d22 0x1342b48567143e 0x1e439f8c768c03 0x1fa6233850100fa))) (q (q (w 0x1894128891313dd 0x102400b859b0716 0x328404d807b00ba 0x18b434389191916) (w 0x2cac28189570ba2 0x9c2128c4670a02 0x140c5c4814b0c32 0x172c42a45d188ce)) (q (w 0x2cac61d82508feb 0x83430084670a02 0x174430c865e84a3 0x174623385011712) (w 0x2472400c2b3158d 0x148412848a580f6 0x244e19e878684a3 0xea433f85210ba1)))))) (q (q (q (q (q (w 0x180433f8be90ba3 0x836128820d08ce 0x250450f852109e1 0x8342b189b308ce) (w 0x186429087e884a3 0x22945448a1f04e2 0x322a278c4670ac6 0x2942d783a90c32)) (q (w 0x119c45284f107a2 0x946128820d0ac6 0x287a1d4c5cb115d 0x158c4d98ac51282) (w 0x119c2e844f18b32 0x158c33f84f117d2 0xb9a106c251041a 0x93400781df1716))) (q (q (w 0x74c100861083bf 0x172c45642518466 0x30c410684f18b76 0x74a106c20d009a) (w 0x19b22e8c233031e 0x148431685f50606 0x1fa61d18c568c03 0x1d2452c3a718ad)) (q (w 0x102452587b103be 0x159c10687e9114a 0x119c13047e98ad2 0x2dc26f848884c3) (w 0x166c2ce8074914b 0x13d248ec6251233 0x13d63a8800d001e 0x1fa62b485670fd2)))) (q (q (q (w 0x24124a0c2610419 0x122c1f0817582ea 0x25041d188c900ea 0x1fa4106804d08ce) (w 0x250451b820c9283 0x241430c8a029283 0x141c1fc899380ea 0x24be233805b125e)) (q (w 0x1d24d2c3c30725 0x119c4d289c39406 0x202420449a58c32 0x24142b3820d134a) (w 0x1343f48941125e 0x20241d189929013 0x20264a0820d009a 0x202410684671149))) (q (q (w 0x2a9c2e28b3e925f 0x2324376810b0142 0x8340268809125e 0x16c2085c7e90ad2) (w 0x6b41b587e98b3a 0x312c3618a129013 0x159c08584f4925f 0x2022085c5210ad2)) (q (w 0x20941068467114a 0x17244248905009a 0x1484026810b11f2 0x7fc5c7890489eb) (w 0x4343b0805f03be 0x77e2b485670f62 0x8343b0c62d18d5 0x201437681df1192))))) (q (q (q (q (w 0x13d410683a3074e 0x42e290804d0216 0x2f9c39f843d02e9 0x1404106804d04c2) (w 0x148431684670216 0x5d62e288f28217 0x2b0a0eac34503a9 0x52c33f41df858a)) (q (w 0x13d662b820c84c3 0x118a376c2310ff1 0x1d82231c43d0716 0x1484106810b1192) (w 0x192c447410b89ea 0x26cc1fa87868ec3 0x3a41f343f58aa6 0x102422983c70b22))) (q (q (w 0x14044d9838307ea 0x119c2448c3d0c32 0x44c10684d90a36 0x1344828553130e) (w 0x9845b643838216 0x261c26c84890706 0x42c2a9851b041a 0x197c482426188ce)) (q (w 0xfb40748b7b0c32 0x1cfc229843d0b22 0x154c26c850104c2 0x134233810b0a36) (w 0x242443140e9841a 0x1dec509410b920e 0x16644e183e484c3 0x3a427a83a3120a)))) (q (q (q (w 0x9c21c1c04d041a 0x19fc2cc8927172a 0xf9607484670a42 0x45e02f8601022d) (w 0xe0c1f2c3e51209 0xf842d74383809a 0x257c251809d0916 0x241410684670b32)) (q (w 0x3a41c184f5009a 0x8362e6884681d3 0x3a21c1c03f0f35 0x13602683e50c5a) (w 0x32c2047c631011d 0x18d2074c2b3007e 0xfc0e643e195b2 0x18421f3c1ad07cb))) (q (q (w 0xf7e2da820107be 0x14221fac4df1719 0x6bc510443d88c6 0x118e2dd8c6488a7) (w 0x262a251c03f04b9 0x13227aca1f180e 0x3ac1b9404d8c7e 0x300c59240eb86ee)) (q (w 0x7860f085e686ef 0x1f433f859904e1 0x147c4f7451b80f2 0x24142b385630aa7) (w 0x13fc4a98baa8b23 0x172c45844ff8c46 0x293c516844e8c03 0x171447288cf113e))))))) (q (q (q (q (q (q (w 0x271410d85b5075a 0x14d44b9843106d6 0x1342b188ff0ace 0xf9a1b5c3450b22) (w 0x20244e280410102 0x23e42e483451092 0x2232020c59106d6 0x17141b5c8f30c96)) (q (w 0x23d22c8c0410863 0x1042c8863f8ec2 0x45448e4041920a 0x90427f862f133e) (w 0x192c44344ff868a 0x10427f84308b23 0x241402084ff0c7e 0x10c630c85b08083))) (q (q (w 0x13fe27480fd035a 0xa7c38b83171259 0x89e11382f3030a 0x217c11384ff1089) (w 0x2642113c88b113a 0x13fc4ff462b8c56 0x154c11385530c96 0x160c2a9828b0c56)) (q (w 0x158c2b38041009a 0x134020828b06d6 0x89e2e5887e8083 0x2b9c2838c750fd9) (w 0x49c097805b0266 0x15a42b3871302ce 0xb42b1804d09d6 0xd244ae4127859a)))) (q (q (q (w 0xac45d5851f024e 0x158c02085690ace 0x80433a860e824f 0xf9c04081930442) (w 0x2064f1822d035a 0x3072097cadb111d 0x314c040812f0c96 0x27b2040c041024e)) (q (w 0x10404081278c5e 0x4be62980408103 0x1a0c2d5821912b9 0x2222110c0410ace) (w 0x4bc30285bb0c96 0x31c0cf42b18102 0x217c43a8b850632 0x208c44e88eb1116))) (q (q (w 0x1da415889cb0f5a 0x2a0c40e89090c6a 0x81c29a8683024e 0x4bc302804111fe) (w 0x67e0408563009a 0x28c4372822d192d 0x1bfc4998c8d007e 0xc643b587690b86)) (q (w 0x215c484886f0c6a 0x232c3418127103a 0x18140cf8883112e 0x23fc0408221025e) (w 0x2060208563009a 0x16d42d583e30c29 0x87c10c87490c72 0x2042c18b6f0d12))))) (q (q (q (q (w 0x10638d85670082 0x1cb41d684951079 0x23fc29a85d30b5e 0x1042cc804d0ac6) (w 0x110a040c7691396 0x65460788770536 0x293c1d68ab3169e 0x272c040889f111a)) (q (w 0x253429a87691266 0x1664026856311fe 0x10143bb40818082 0x179c0da81b10c5e) (w 0x33042d883e1053a 0x23fc04086350e5a 0x1042cc804d0ac6 0x23e43968b588103))) (q (q (w 0x20602085990102 0x204093c68309e5 0x10409389050082 0x16ec47040818e36) (w 0x15a42b38270824f 0x1cb2097c5830b32 0x275c13b419f8b32 0x204097892c8363)) (q (w 0x159c50f40418082 0x209460380410ad2 0x20602085670ad2 0x2acc394864b0e9d) (w 0xec04085830516 0x1d442ca800d001e 0x1342b385690082 0x1f448c82708083)))) (q (q (q (w 0x4be33f808180f2 0x1044ab804d1559 0x11cc1c589368443 0x4be020812e853b) (w 0x178450786571889 0x164447182b18b32 0x19dc4d9812f08ea 0x4be020867f043a)) (q (w 0x2c543b489cb093d 0x124c47f8c0b0536 0x192c28d88f4859b 0x13416689b3111e) (w 0x19fc1a4821f12ae 0xb3609782210082 0x542cd829d0b6d 0x7c0b58a30853b))) (q (q (w 0x12428a89811666 0x2c543b586ff12ee 0xb42024c6c90dbe 0x7ae17a835b03d6) (w 0x9dc0f580490d89 0x1b3c377810117a2 0x2dd408e8c4d0d92 0x24cc4e586bf132a)) (q (w 0x1da43ba89770dae 0x150c14d8b150ed6 0x2040488c0b0a7e 0xd2418b820709da) (w 0x2e6c23a82b08093 0xb34024888f0102 0x19dc4ab88ff025e 0x19fc4d98221043a)))))) (q (q (q (q (q (w 0x12602684930082 0x1c6c0248c891141 0x2832024c04112ae 0x255c48240819052) (w 0x12602080490123 0x26ca080c5430b0d 0x12451c411d8082 0x7ae2e28600825f)) (q (w 0xa743f8806f0792 0x1f4020867f043e 0x4bc236811d00f2 0x1044ab851b120a) (w 0x20601f8080825f 0x1044ab812f1209 0x81e2618126825f 0x87c037829d0fe1))) (q (q (w 0x1e403e867f0792 0x171c459421d88da 0x23e4482821d0443 0x1044ab804911a2) (w 0x2412024c12f023a 0x1044ab80490a36 0x47602089308093 0x171411040498092)) (q (w 0x4bc30088f8825f 0xa760208957043b 0x2122158c0410cfd 0x330a166c5c90b8a) (w 0x2044e442d18b3a 0x2941e382d10c3e 0x1040268a1f0f42 0xa7416680818092)))) (q (q (q (w 0x1044ab82b1068e 0xd1c14e8081167e 0x20602089570562 0xdac04085c50c7d) (w 0x206040804112ae 0x1b3c35580c70049 0xbc24c87d6804b 0x204482429d8066)) (q (w 0x192c44042cd8c12 0x16ec4ab88ec85a3 0x2060208081059a 0x204166895711f1) (w 0x7cc0f440818082 0xbd60688aea859b 0xdae30c859d0f85 0x1401280c71725))) (q (q (w 0x2182002c04b0d8a 0xb8a012c877052e 0x1e1c20184f918fa 0x19fc2cc83470cee) (w 0x2044ab8049120a 0x24cc4ed42e38082 0x225414d86350ed2 0x1664026886d1102)) (q (w 0x141463f850887c3 0x23fc1f0890c87c7 0x320c1718957009a 0x6c21f0c0410102) (w 0xa6c5be87691266 0x320c4ab8c890b32 0xc5c4ab8c0b0082 0x2041f080410562))))) (q (q (q (q (w 0x6c402080908363 0x16641a587868363 0x12404882b18cfe 0x6c604081b10082) (w 0x6c402089571471 0x179c3dc85b08363 0xf86201859918fa 0x241404081b105c6)) (q (w 0x6da0d8c04112ae 0x244c33f417382e6 0x1bfc416847c87cf 0x1c244ed449992ee) (w 0x6a44ee8380893f 0x142c36281110d56 0x12640c3818112c6 0x1ecc57287bf1092))) (q (q (w 0x25dc2cc882b0fde 0xbcc37f825504ae 0xbcc642849f015a 0x22842cc88d1120e) (w 0x2f409d40ad90f2 0x1b0c63f8c810672 0x218a088c62f0ae6 0xfc41fe8111015a)) (q (w 0x223c02688c307c6 0x52c0a28be9062e 0xf9c158867f1316 0x239c47f80490b32) (w 0x10402681b10c0a 0x18141f0808105c6 0x2b604082e30362 0xd1c5c58011196d)))) (q (q (q (w 0x4445458cb68223 0x77418187c9127a 0x4462368abf0bea 0x1ba0a2c00d0955) (w 0x11b40a7814b087a 0x12423681450cfe 0x23020d8c041015a 0x1ce44584381825e)) (q (w 0x1dac4bb8381025e 0x12cc2b989090c6a 0x12b428586530792 0xcf40a789a300de) (w 0x16645f882b117d2 0x11b40a2804d0cfe 0x2b40d8811112ae 0x10404880410092))) (q (q (w 0x34c5ce85ae809b 0x13423683d100de 0x255c48280ad0082 0xf14459404d8082) (w 0xf2411041118b8e 0x23e433f814f00de 0x104048898b12ae 0x12602680ad0092)) (q (w 0x124201811113e9 0x104040895711f2 0x47402682e3015a 0x172442240418242) (w 0x1f64307404991e6 0x190c479404d8be2 0x104040c8fb00df 0x171404040918b8a)))))))) (q (q (q (q (q (q (q (w 0x2b608088d28103 0x1252080c69b0e5d 0x1abc035853f076a 0x1ae0d186f10de6) (w 0x1b0a088c6271475 0x56c547411d8a56 0x5406e4121819e 0x69c0e741b187aa)) (q (w 0x88601b80dd0316 0x2954158c2371209 0xdbc4b2890485c7 0x372171c23705c6) (w 0x91411f81bd00f2 0x1f403c81b08703 0xefc11041b1837a 0x29b406881ab0d42))) (q (q (w 0x1fe40b683810362 0xb1401f82e303a2 0xdc4f086a085c7 0x34c1e283c101ae) (w 0xb8e162803f05c6 0x10741838af300bd 0x2abc1f683eb02be 0xdc21c0c2c5007e)) (q (w 0x1e411581d10e3a 0xa140de43d180fa 0xa161e881d106e2 0xfa421286f71209) (w 0xfc482845b05c6 0xa1418380e309d2 0x8dc55287f902da 0x241407282c5007e)))) (q (q (q (w 0x6ec46742e389d2 0x27a21eac8db11ca 0xe8401b83e1848a 0xb8c162803f129e) (w 0x11441f4403781c6 0x16ca1f3c3c707c7 0x2bac1b883c3038a 0x1a84067814f00e6)) (q (w 0x253c072826707a2 0x38c17182c5007e 0x6b411581d081cb 0xfc01b83e686e3) (w 0xf8406e403785c6 0x18845f543d1940e 0x99c0e285b30c32 0xf1c01b830707a2))) (q (q (w 0xdc407184d50d42 0xde01f82c505c6 0xdc03d830b01c9 0xc1c63c805e806f) (w 0x2f41f683eb083a 0x56c0398aaf0786 0x253c01b80cf029e 0x372067c2c5007e)) (q (w 0x2d41c489bd136e 0x1a841e383810182 0xb1401f8371019e 0x8c414240cf806e) (w 0x2641d0830700be 0x8841e2880c81c7 0x5c0c581a5001e 0x3741158ca281cb))))) (q (q (q (q (w 0xfac1df83c10d42 0x37c072809901c6 0xfc06080b5017a 0x3760678037058a) (w 0xf0425384a9196d 0x62c0d581b101a6 0xfc11587f903a2 0xdc1c080cf058a)) (q (w 0x6f415881d081bf 0xefc110801301a2 0x25d406f86a1078a 0xb1401f80dd0702) (w 0x241206ec0cf006e 0x53c13286d912ea 0xfc06780d514d6 0xdc162815b155e))) (q (q (w 0x5c40840df81ba 0x35c0ad804f01be 0xdc01f80dd00f6 0x18bc5974037819e) (w 0x13e0c582430616 0x2aba067ca2d1709 0x37616280bd02be 0xfaa06fc4270a65)) (q (w 0x63c37640e38742 0x3b4071805f01cb 0x3e405a80dd009e 0x37601f82c5006e) (w 0xc2c07586991209 0xefc008822b0786 0x2d402780ed02b6 0x77c01f82c501f2)))) (q (q (q (w 0x32fc48240e3806e 0x8ac1e180e30e3a 0x77c0ad83bf0022 0x3e405a804f01da) (w 0x38e01b803f058a 0x38c552821f13c9 0x3741df80110456 0x3b418581df02b6)) (q (w 0xdc07c80b5009e 0x15da027c03f058a 0x2a3a06ec5710082 0xdc16280bd02be) (w 0x441df83e281c7 0x13a448240eb8742 0x107c29941a5809e 0xd8c1d78c610dee))) (q (q (w 0x137c27282c5046e 0x18bc18580e3009e 0x107c210866c809f 0x6920d8c62f0616) (w 0x3ac076404f809e 0x2a3c15c824502b6 0xdc162803f13d2 0x188c1c940378616)) (q (w 0xe841f440eb8c42 0xdc05a80ed0786 0xfc4a783710362 0x39402f804f058a) (w 0x2cc090403781c6 0x6a40c9404f858a 0x8dc16289830ff2 0xdea071c03f006e)))))) (q (q (q (q (q (w 0x56c07181ff0d3a 0x8dc4c187f90b2a 0x38e01f82c506e2 0x396461879708fd) (w 0x96407282971815 0x2ed2072c9770dfe 0x3943a08a4f177a 0x189428483bd0a92)) (q (w 0xeb42d68a0f0812 0x27c1d5809d07d2 0x17402c80c3002a 0x8240c980ab02fe) (w 0x139426f84d501ea 0x54c0a584b309d2 0x31ec0a78331067a 0x281c0e887f90b2a))) (q (q (w 0xdc401b836706d2 0x276071803f058a 0xe62ca804f0071 0x7440e782310325) (w 0x27e5078bba809f 0xcf404f8cc70071 0x13c2ca833103ce 0xdc01f82c506e2)) (q (w 0x16645de8bac8073 0x27456480e30072 0x13c2ca833d0662 0xfc1628371006e) (w 0x1fe40ff837a8073 0x16540ad80390462 0xb141b88037009e 0x37201cc09d007e)))) (q (q (q (w 0x2c14460404f82a2 0x12cc27484e11162 0x27e3bd8a90813b 0x199c332830307ad) (w 0x19a42fa83d68187 0x3b62e588fc81cb 0x236207ac24d0f19 0x21da090c6430c8a)) (q (w 0x308444f886118e6 0x4c40a08166834b 0x6f610b86148363 0x71643883231131) (w 0x79e596831d17fd 0x119c1c2854b17ad 0x88651086a0842f 0x20ba088c2c30221))) (q (q (w 0x332a12cc8170082 0x1df424542678876 0xac614d8b14850b 0x3f2067c0cf16f9) (w 0x262a15cc4e10c52 0x1a7455e42e38b76 0x1640ee8a0e860f 0x18b4294848a863b)) (q (w 0x14a4101818286cf 0xc5c372437b8f8e 0xca623283288703 0x2e9a1c2c52900d9) (w 0x132c194438989c6 0x26143518cba8653 0x44007800d006a 0x134c40643938b2a))))) (q (q (q (q (w 0x16cc30c8a288743 0x44006803b0b2a 0x1a5465c8745001e 0xec01a83a08757) (w 0x32d40078011001a 0x203465a43a18756 0x3401d80350756 0x32d4274800f0022)) (q (w 0x19143ac43bd8756 0xef41d58cb50802 0x122c0948116877f 0x45e233800d1416) (w 0xd4350848304b9 0x976008800f001a 0x1adc12e8117042d 0xe9c1df872108ce))) (q (q (w 0x18a426e840107d6 0xe241c980dd077a 0xec01a83ab196a 0x45e0078011001a) (w 0x3408b83290741 0x2f3408bc011001e 0x85e008800f001a 0x3400881171789)) (q (w 0x13a465a425d801e 0x13a44a4432984ba 0x44006803b006a 0x32d42bd8117001e) (w 0x85c504425d84ba 0x18a44068cba842f 0xd43208639058e 0x3c008800d0076)))) (q (q (q (w 0x9743b383290d4a 0x12842738b4a858f 0x4401a86a10596 0x9743b3800f001a) (w 0x1d9c34b821704a6 0xb0411e425d84ba 0x44007800d006a 0x9743fe82c7022e)) (q (w 0xaf4072400d842e 0x4611b8a84801f 0xb8a01ac3390cd9 0x7c40e640e5801a) (w 0x3e00780c2822f 0x1a140c1811d0ccd 0x85e00684f48187 0x295a11ec62d06f5))) (q (q (w 0x29343c7425d938e 0x97612e85888583 0xb02163c44d1501 0x1752160c2410602) (w 0x16402e81f70a66 0x90418082ed1352 0xca603e834e85c7 0x101a1bdcbdd0cf1)) (q (w 0xd44309839108ae 0x14b431b43518bc6 0xd2c10b43898cd2 0xe4e11986168723) (w 0xe8610b855d0ced 0x1f121d5c2c51341 0xef6017803104f6 0x36412f81471041))))))) (q (q (q (q (q (q (w 0x179a12fc03f12d2 0x114c10b43bf8f72 0xd9a1e2c3490696 0xf8606083d189b6) (w 0x85a11dc1f10475 0x15ac2b683c90892 0xfae2cc850e87c7 0x2ad21f8cb7917dd)) (q (w 0x11b4280812d0672 0x10064cd84030ac2 0x1076244861b0921 0x77a213c1af1675) (w 0x22d20efc16509ca 0x185422e843d8b96 0x1054525444991fa 0x177c306866b0f72))) (q (q (w 0x16642f683d70bc2 0x16642d884490466 0x10541f544498d36 0x114e02d85ef0c22) (w 0x10542a4875d07d1 0x23f402f8b25082e 0x2cd446985ed0bbe 0x140c127899888af)) (q (w 0x1ee416b852718e2 0x16c02c810512de 0x4161c5803b0b32 0x26dc3878b35012d) (w 0x1844448845f14ce 0x112402f8233063a 0x23f434e88a30536 0x4140ca842710f6)))) (q (q (q (w 0x6a4396865f042e 0x17842ef8b3b0b5e 0x24d204bc5ed0b32 0x23141748b15062e) (w 0xf4a16bc29b124a 0x19543128b0308ae 0x724127810f05ae 0x17422984190f72)) (q (w 0xec10b8105012e 0x197c0ca81a90716 0xa6c3968b3b0b5e 0x17b445185e10bbe) (w 0x21ec2cc88fd0d3a 0x25e22488e9084e 0x292c1278999189d 0x1ee41c5803b12de))) (q (q (w 0x85c59d85af0352 0x177c20a843700be 0x8cc30685990bc2 0xee04b860f045a) (w 0xea04bc4150bbd 0x1d410b403b8bda 0x236a039c07300ee 0x171444740758b8a)) (q (w 0x11d4239807280ef 0x7261988216820b 0xb9a16bc19f042d 0x54438943d38662) (w 0x16641df8ab28833 0x85c0db8c26877f 0x62408b817c8893 0x5f60ca8380822f))))) (q (q (q (q (w 0x39619e833b01c9 0xb9a0c4c1e518b9 0x2e4039438185fe 0x114e2b682168173) (w 0x115e1a38345042d 0x235222fca7b0ccd 0x191445a44739732 0xb9c0a5834e88eb)) (q (w 0x11d4454414b85da 0x191447d44758b8e 0x11d4244c8db0907 0xa2c52986810d2a) (w 0x11d616586271562 0x976476825d1159 0x122a044c0891781 0x1292248c0bf0272))) (q (q (w 0x11bc039449f867e 0x106c203447188e2 0x11b4250c5e10bce 0x1782237c61f08de) (w 0x90417644a58c3e 0xca603d8328894f 0x1db2254c69700e1 0x166c2d844ab8c5a)) (q (w 0xbd42d844cb835e 0x134e0d78ac705eb 0x132c59484dd8566 0x138e21c86148997) (w 0x85a275c24f00e5 0x9aa279c55d0abe 0x13e605e84f58552 0x90e121824500e5)))) (q (q (q (w 0x1c60388af90ccd 0x2d1a122c15301b9 0x161423844ff817a 0x150402088648a0b) (w 0x117a287c85715be 0x37c333445f8626 0x13942cb40df8cd2 0x1914425451b82ca)) (q (w 0x2a2c589828c8a3f 0x2c8c34e8b1c8a87 0x213456c89f9106e 0xbfc41b454b8082) (w 0x154e0208ad913f2 0x29a414381b303d1 0x15742dd88428abb 0xcb412382fb0772))) (q (q (w 0xa34133861085f7 0x157411a81d9042e 0xbec2a18a3314d2 0x2c24173810d0226) (w 0x91c591854b0aa6 0x27e441b832d0522 0x1044268ad91066 0x99e0688288846b)) (q (w 0x20dc123832d046a 0x2134148804113f2 0x1ab428f423595b2 0x21120dcc83f0372) (w 0xee60f182fb8c92 0x213411a82910371 0x6e40f282fa8373 0x6e611a883f0772)))))) (q (q (q (q (q (w 0x85c0d980a50519 0x6e45348a6d050e 0xa44419824704ce 0xe044268ad9065a) (w 0x2b644268247065a 0x2943268836814b 0xb02052c235107e 0x74176809b0252)) (q (w 0x18320dcc2410602 0x17a11ac695083e 0x199c09c82351932 0x8d634a86270cca) (w 0x2a8c445864d11b1 0x32bc27185ae84cf 0x24fc03942878c42 0x138c2d7861f0b3a))) (q (q (w 0x18941c685ae851b 0x16aa146c28d0b36 0x93c2d78073079a 0x188431182870f9a) (w 0x18ec26b8af1051a 0x4b42fc83b10c72 0x189c34a8235075e 0x1a543138aed0222)) (q (w 0x1a543138af08223 0x7a2088c11113d6 0x4b414182e902f2 0x93e06e892a82f3) (w 0xa0e33c81530ced 0x6da088ccb30221 0x5de2da85af02ee 0x48446f864911ed)))) (q (q (q (w 0x17b42fc8357050f 0x1e4c1bd428d846a 0x86406e823908ea 0x19dc141863b06ca) (w 0x4441468a150cf2 0x1a5431383b107ba 0x1ca088c2350bf2 0x17b445d40a98152)) (q (w 0xe42146ccb3046a 0xbee52c895d103a 0x1a541bd8283049d 0x139c26b82b71922) (w 0x19a41878755051a 0x32cc11a83af0222 0x1a5431386390c76 0x1a54313863909d2))) (q (q (w 0x7d40fd83508223 0x1642998ba4846b 0x14ac1cb424f80ba 0x25642208a50851b) (w 0x19dc0a980dd06f6 0x295a1a8c5990cf2 0x192447943578a1a 0x26fa1c6c8db06cb)) (q (w 0x4441c686271452 0x33121d8c2870d02 0x189c1d8864915e2 0xa1c3408111071a) (w 0xa2c2708006871b 0x227432188a2800f 0x1243218bf88763 0x104313811101fa))))) (q (q (w 0x2eec14584e1071a 0xc52024c38d0082 0x3f609a81ff04ca 0x99602d8a7b1895) (w 0xe362cd859d00e5 0x9a1dcc6471101 0x9e23684d701ae 0x327a06bc5c710ed)) (q (w 0x2cac39f8437007e 0x138e0608736879b 0x9c024840105ad 0x191446d40278b06) (w 0x9e47d802705af 0x27ba138c15304e1 0x186c649861f136e 0x803))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2096685877483642310338304965106838032386533840699581841412),(3,140754200256699),(4,1387139475112747028),(5,1040437629345521833),(6,136903023509662),(7,1153055660797862075),(8,1085491218744877225),(12,1144051209248342203),(13,134156191015105),(14,102816485245076),(15,1243022086335799314),(16,210470662604424519479910858758),(18,8855256909476933795897),(19,9372067517707492597872),(20,12618036870511374032969),(21,130307900055741),(22,13423149193),(26,1099007516460155036),(27,110513872085161),(28,571991169893429535729608106146),(29,76775940216086230847529086),(30,127006881947811),(32,2089179),(36,2040042),(37,14610163604140780027908),(38,1153054011530428589),(39,1008928926440472727),(40,855785096552456355),(41,16711950537),(42,58492846981491014125376546817803092000),(43,11275329595),(47,13691617436),(53,255924100857834345073420514192101551017127112266006532),(54,1153055661200597212),(55,131957099847792),(56,633900564749459792056731467980),(57,13020446866),(58,131956026056794),(59,136351925018682),(63,96725429056287803458363437),(64,139654084771961),(67,4464548966684518973457),(68,1144051210657276030),(69,959370086871089316),(70,16711753911),(71,959366238378991780),(72,131957100601465),(74,12617996333166656446483),(75,1062978719844016333),(76,106663500767381),(78,102767882226775402304249947),(79,1153043014937452725),(81,6789212563826609037448),(82,810740300024061992),(83,15033917536),(84,63475763668198435427893396),(86,846827761556519607416551563295),(88,12396716465226540220488),(92,959373384130732181),(97,1148552061237600437),(101,1252030385236402194),(102,1252047977422446610),(103,4464535452037144838166),(107,131953609744438),(110,1008928926440472734),(111,77380255475370414969421980),(112,855784546461073557),(113,8892371088305114587305),(114,1148531167630712935),(115,11806208974138999431207),(116,1085478023397236905),(117,909835989534924979),(118,139654620758089),(121,106389641527147773230243913),(122,846779545894019226),(126,864795044787560597),(128,8892344075504718618825),(129,140754602696887),(130,14698569890),(133,1116998272919437369),(136,2040049),(139,68310876628332444380323976),(141,8043699248328822980763),(142,123709890732213),(143,123709756727479),(144,15705260159),(145,106389051217824414873919509),(146,12544330956260780974100),(147,126458870571104),(151,16644636785),(158,1080969476504428716),(161,1062978720179380399),(162,8191322758109472342174),(165,628931575333132726761755623594),(166,122608030015637),(171,106389051217824415880847391),(172,96717644530288698296041501),(177,1013431976446140573),(179,1008911880453079196),(184,806241101665296520),(185,819750801170038951),(186,131957099798634),(187,1040440377788973224),(188,579422738547701204470283468957),(189,8707921659766498508972),(190,11437841605042333212725),(193,1148552061237600476),(196,1058449279075770522),(200,94569275629730),(201,98967590576290),(203,11437553318590417281059),(204,16711688376),(205,1035948323301687349),(207,129208119845033),(209,10847144907794660253730),(210,767599600001783245966729412630),(216,1008911882332151963),(219,819750800968704162),(220,981887535252062372),(221,12618009845614873600022),(222,9445818460258248032431),(223,1144050657277575288),(226,8043645207329901330495),(227,17181794485),(228,927847638929727662),(229,55617229322867031479206024),(234,9408686257138100986029),(239,1013420430030348438),(240,8670987641422529978526),(243,1144019870952112191),(245,16107765881),(246,17114734687),(247,140754602647735),(258,71335294173751263377039523),(259,1035951067718426709),(260,102266259726501),(261,1396146674501820463),(262,131952670613616),(263,1099010816069083356),(264,1396176911138742319),(265,93695846661227923003342903),(267,13825851550),(270,16644964552),(272,8523301081247567298711),(275,109963646017594),(276,11216124826914795126824),(279,77380144655277889911382176),(282,42540184510210519222112576483867599004),(284,864788446912544936),(285,1080961229026320552),(286,140202833780909),(289,13020602547),(290,1008928926440472767),(295,8892339569705530957997),(296,8892267493417177915528),(300,8456454161),(301,36573252940546272940818452),(302,594280739470767423107560603733),(303,4543794606302456801369307429134505),(304,73753219748578353382531220),(306,1080992568194801821),(307,15705260218),(312,1040455773703487679),(314,9003002017000365596873),(318,93696215424967663082061846),(319,130305551278274),(321,17181958303),(322,73752592536779439293276246),(323,17047568602),(325,136903896236219),(326,123709890764989),(330,9150395774467387613225),(332,7121285486749557342374),(334,188030850367495),(341,129758144553162),(344,13872496532316513378359),(348,16711852201),(350,130307900022971),(352,8043622688784894886034),(355,4169401059855831834697),(358,1053937981793280162),(360,116560715669588),(361,140754200461537),(363,131956026105968),(364,7121289991998116454554),(365,932356736383549611),(366,9445746397716005068959),(368,1053939631262097570),(369,579423646275191669961425961114),(370,1062978719843836067),(375,1148550410896318651),(378,127005875290263),(381,1153061708514468023),(382,112163139592379),(387,1099010816001712316),(388,1098984424098562205),(397,299610809168213917073624465439),(398,129207784399021),(402,14093884486097931083823),(404,1144028117692047542),(412,15906726044),(424,633902377806125302675316146362),(427,1531277205727518793),(432,1441187618913452049),(433,134156593619137),(434,131957099724891),(435,1013428677710069908),(437,69823841733316148160954516),(440,8523265057948710543496),(443,72846488553454370628690076),(444,3449143),(445,9445881497456609804470),(446,12617996333166656790595),(448,869299194237960362),(449,69521204585165703364550825),(450,9445831976555292401877),(452,1153055660797862076),(454,15504007314),(456,1148531167496429742),(457,9445818463005818855593),(459,13691789501),(461,16174981313),(464,1153061707440308382),(468,128656283213930),(469,9445818439365110866080),(471,16175177884),(472,139653681774656),(473,140753663336636),(475,139654621249656),(476,116560715833428),(477,12027736546106405347394),(478,170436516577287),(479,8671010157221375328428),(482,9408879919619531792553),(485,1148544913002389558),(486,1053961073685209257),(488,123709354033300),(489,7121289991998116544671),(490,846823530685500233177390317590),(491,15101305004),(494,14832804012),(495,596756921818114460862683332773),(496,123709354033333),(497,9408879931715770458281),(498,905320293467472036),(499,8523328119890110873736),(501,1085496718316355740),(504,139650460352633),(506,959377234837668009),(511,127008761438415),(512,1121528264114495699),(520,96717644530287048760139807),(521,1153055661200212129),(524,552186547411574018525864583304),(526,990910679573102740),(531,129208119910569),(536,16443564198),(538,1540292101362344015),(540,963885232645791938),(542,139651399532665),(545,93700606277005850618298406),(548,571996610686721521227194974366),(551,13872496532316647596085),(553,1148540514956066990),(555,140201558532283),(559,9445831976005469118621),(560,1080987069898670284),(561,1035933479492067385),(567,1058464124093710506),(568,14430134434),(569,15034171488),(570,136903426269353),(571,981902380739748003),(577,139654083772507),(580,139654084640880),(584,9002984002601855983773),(588,69287875479875414630545204979186139142),(591,8670811988391068295322),(592,8670987648019868434602),(593,7859218291844841652372),(594,129758144389290),(595,846779546430947482),(596,136905037193436),(597,132506252386491),(603,140754200207561),(610,1008922878186299481),(613,1144041311227420798),(615,8302034750498168971414),(617,1040432681274720425),(622,127005875388585),(625,554662427453287320826183647368),(629,106665178718370),(632,15436677241),(633,140202833862830),(634,9002857885317668946068),(636,9002857885317668946077),(637,16711852213),(639,8154433759266351587464),(642,1058464124093579451),(647,963869282814124084),(648,12544195846072802320452),(653,9445746396615688134849),(657,132506923385002),(676,1144037465285902431),(695,1144037465621479638),(697,73753145984136000673587359),(705,16711991515),(706,129205368479907),(709,1085496715363246236),(710,8523265061247782371497),(721,8523364145387386757278),(722,93700274433779153989206071),(725,9445818456408615092400),(736,9003002017000365564052),(744,8892159405376853581960),(746,129757137559733),(750,11476992165),(757,12618117935304666701846),(766,945858734197319567749109768286),(767,121510733324482),(768,131954818097264),(789,16711753909),(795,1153055660797558940),(798,475426708156490181922646114440),(807,1769983929903431738),(815,127008761307339),(817,8892398118148075069618),(830,1148550411030372527),(837,140204444647649),(851,72846082657525255842046112),(854,1148520721666203814),(856,14499483139698522718212),(857,14794631044877875544068),(858,15089787958356128956422),(860,3449209),(861,12986944727088997507152),(862,11363487116369903132708),(863,3547457),(864,1153055659790966971),(865,13691756725),(866,14315015698961427202052),(867,579387977797812130688010534940),(869,3514711),(870,14942204997467551956996),(871,14351918195407746891782),(872,1153038615817199803),(873,106389051217824416216391709),(874,3383643),(877,3416411),(878,3252501),(880,3186967),(882,11437274093764252966950),(884,3350807),(885,3186971),(890,14647174204573161676866),(891,1085497266528592041),(892,3285297),(895,3416373),(896,13423149177),(897,28413151358217949832331284),(898,3547445),(899,2629943),(901,132507057496213),(903,3547447),(904,3219787),(906,140754602696879),(907,19647332235249631598346276),(909,17114341551),(910,113262516822174),(911,1153061707239137439),(913,3187015),(915,3252551),(918,127008761045161),(922,134702389198902),(923,67707815756651370304929928),(925,27808540860932401333182484),(927,128656686538949),(929,140753260740789),(932,134705678377151),(933,136903963189435),(938,1153055661200474299),(939,3514721),(941,3416421),(946,7932928714643804070051),(950,134156593668283),(951,131956832108628),(952,119857573224594),(956,127008023158985),(958,117112149319766),(959,3383679),(960,106115422937242),(962,7822239241349198676025),(964,3800452668132514504777),(965,1062978718233223331),(967,104466155479210),(970,819721658540924933),(972,1153054011597267113),(974,8523188488507969790088),(975,990910679573217461),(976,1040455772226830494),(978,129207784521901),(979,8154005864518749978644),(980,569483248557709473859642834972),(981,124808261599429),(983,14462751801482010001480),(986,972891332455989384),(988,102266125508775),(989,96718234826097957422948393),(995,140202833780924),(1000,9150593984536293089332),(1002,16711950529),(1006,9002984002601856041117),(1008,112161730027669),(1010,140203907358895),(1012,15503507619),(1018,900819993112813625),(1024,1040432131183288470),(1026,128657827389637),(1034,9039904513996642443465),(1036,981897980142665818),(1038,140754602614959),(1044,131956429430987),(1048,131954818023527),(1052,105564391481408),(1062,819754099503210553),(1066,7379517383580169338937),(1076,1022609203096682760757489131647),(1097,109964048605248),(1109,71334740884030589123387548),(1115,113811936993429),(1151,1117015867253227609),(1152,16108011688),(1153,136355549855864),(1154,16644964582),(1157,1008923977697927257),(1159,9002857884217955917972),(1160,131956428709984),(1162,8523413693780588945577),(1163,1040455772025462947),(1165,14462598659850004201478),(1167,8523395679932775022766),(1168,7121298999746992873631),(1169,1040453574143418569),(1170,129757137772732),(1172,140203907522741),(1175,73752592482718653592477844),(1176,17114800350),(1177,3383607),(1180,1724175665335251888982071854546948),(1181,17114800344),(1182,1062978719374139562),(1185,837761893560393765),(1186,126456723087424),(1187,136905574064312),(1189,102266662019124),(1191,8523224523902394065032),(1192,544759813722670512407171031194),(1194,106663500832919),(1195,17114734814),(1197,140753864597707),(1198,17114734782),(1199,1099007517198532786),(1200,129206173786275),(1203,109963243364404),(1204,999917878962176183),(1205,126455917781044),(1206,169328549208069),(1208,16711688375),(1211,3416405),(1212,8892344075504450142368),(1213,1040432131384615062),(1214,7416419876731041923236),(1215,1148552061573234908),(1216,4464526445387645911060),(1220,9445818455858926330025),(1222,4464508415594027458596),(1223,170982179012664),(1224,136905573867701),(1227,136355549446196),(1228,1004406083547447455),(1230,869297544769233046),(1235,136903493492920),(1236,70729097265500169176367258),(1237,9371950397727291392174),(1238,999917329072120009),(1239,1062978719843836077),(1240,1004422027338637506),(1241,140202632241327),(1242,139654621511800),(1243,127008761372873),(1244,140754602877135),(1245,1148521271623344282),(1246,127008761110697),(1247,119858042642522),(1248,1121528263107018804),(1253,3383639),(1254,16711852215),(1255,1153054011597529289),(1256,1697908742471475270),(1257,15772475590),(1258,1153027620029718697),(1260,1697907642959831108),(1263,9003069580890380656821),(1267,127008761307337),(1268,869295895300423828),(1271,16107765928),(1272,71335294322385995206967468),(1273,1153055659790966941),(1275,1148552061573234876),(1276,17047027771),(1278,1058472920455127206),(1279,102265856598074),(1280,9445831963908962345154),(1282,8523224525002375504008),(1283,8523265057399021838472),(1287,129207784259740),(1288,9372026958915654115383),(1291,12618036868861905264713),(1292,968378385771675817),(1293,64383085249239957565005972),(1294,118211795656873),(1296,127007486189734),(1297,7084401006900703273116),(1298,1085496717980688557),(1299,8523301092793580413097),(1300,140754200461481),(1301,11437274092115052650518),(1303,1099002567986733239),(1304,11363739320698083385380),(1305,15436415097),(1306,11806208973589176557600),(1308,131955757621334),(1310,113261980008599),(1311,1148552061573103803),(1312,131953878622320),(1313,121510330605755),(1314,127008761110691),(1315,77378373745328265700458671),(1317,13691756731),(1320,127006882062499),(1326,1148552061237600469),(1328,1153054009718071465),(1329,140754602647727),(1330,981894675970039877),(1331,11437274092115052650534),(1335,12544222869869724082244),(1336,923343489412317364),(1337,106398090135931332913127456),(1339,1153055661200474293),(1341,131957302050973),(1342,1040435979809480854),(1343,8523251547150365376681),(1344,3579078225700204445769),(1345,126458065264724),(1349,1058450378654703779),(1350,855787295844130979),(1351,7416419872882147115156),(1353,140754200109240),(1355,8670825501939333480623),(1356,129208120172745),(1357,120411020501188),(1358,1067481766225600674),(1359,140753327587509),(1360,127008023060646),(1364,9445602264933326889115),(1365,131955623403604),(1367,7969898764534040232084),(1368,136905573867704),(1369,129208120033446),(1371,1058461924466311335),(1372,9445602263833815416989),(1373,8892389113699948421276),(1376,1040455773166624934),(1379,8523224525002509721750),(1380,140754200109225),(1381,139649252049017),(1382,140754602696863),(1383,126458199482454),(1384,1085488469026209973),(1385,1004421478052601992),(1387,14631256191),(1388,864790095776915513),(1389,102265856663610),(1390,139654621102206),(1392,119858042708058),(1393,117659019452502),(1394,1531277205526192205),(1396,16644964520),(1397,127008827957394),(1399,136354072313897),(1400,140754200461513),(1401,6936804533563641110676),(1405,1040435979809628329),(1406,968378385838825650),(1407,9445818447611582333096),(1408,9003002018100078592196),(1411,990910129817165945),(1413,12618117935304666701894),(1414,8523364145387923792055),(1415,129758144077987),(1417,129758144454851),(1418,1693419986855043128),(1419,36573400640615595303673875),(1420,140753663074477),(1421,999917328870744262),(1423,117659959255191),(1424,1040449725517078678),(1427,1040449725517078711),(1429,13624737989),(1432,8523395679382683590806),(1435,12544200349672429494291),(1436,16643334151),(1437,15772475558),(1438,16643334161),(1440,12617996333166656397331),(1441,9372063005311704694879),(1444,9372026976514685665375),(1446,1080983765457256489),(1448,12986944728738331992096),(1449,127008761110703),(1450,990912328639266975),(1451,1099007515789058211),(1453,1117015867253129305),(1454,136905573867703),(1456,16711852225),(1457,120411020501140),(1458,9003002018100078592148),(1459,1252047977422446613),(1460,990910129817329860),(1461,73752592536779443454697672),(1464,117661368910023),(1465,1116998264529788969),(1467,1153055660126675132),(1470,1693419986183954488),(1472,2040033),(1473,1062978719843868847),(1475,139654083887225),(1479,8523323606392395554974),(1483,15033426016),(1484,15033172059),(1487,8154307660125851435165),(1488,136905573867689),(1489,77380144799410672119652512),(1492,8117553796212875288733),(1494,139654621692030),(1495,1387144423116546093),(1496,140204444229819),(1497,1153058410180829353),(1499,14124447072712326717601454937149063172),(1500,11437553318590484504614),(1501,17047568570),(1503,132505111371949),(1505,132506923581642),(1508,127008761176239),(1512,131953878573114),(1513,136355549495354),(1514,9371765743541136859193),(1516,140754602959063),(1517,837768498012176421),(1521,17181958207),(1526,9003006503005659103389),(1529,73752813897709427480871099),(1531,8707921672961711890605),(1532,139654084231294),(1533,106664910143639),(1536,855784546461098150),(1538,12544200349672429494301),(1540,126456320483430),(1542,136355549462582),(1544,5030532815756483184334211273375892),(1545,9371810779537410564153),(1546,8265105217605241397306),(1547,9003002018649834406045),(1548,106663500800151),(1549,1080966176425631856),(1551,8486367065098930667583),(1552,9372026958920352137279),(1553,131953610522678),(1554,12544222867670566346781),(1555,1040455773703495846),(1557,8633941017688607113279),(1559,9445818463006825767088),(1560,136354878521464),(1561,1099002567986733237),(1564,71637525696215513090637978),(1565,990909030104334517),(1567,71335294344894647226482863),(1568,128657222787158),(1571,1153051261744455867),(1572,1058458075168858268),(1573,129757137698997),(1576,9445746381770938777769),(1578,1153051261744545979),(1580,140753663385813),(1581,846779546229661850),(1583,990909030104375477),(1585,918833841128644764),(1587,1058466322579955899),(1588,1013430326977437892),(1590,126456052408487),(1591,8855500134100428914897),(1593,11437274093764252966934),(1597,972882535221813384),(1601,17114579137),(1603,8633941017688204460089),(1604,131954281226304),(1607,9408956483562110443640),(1610,128658296528998),(1613,136351924936762),(1614,109963645952058),(1618,139653412798585),(1619,106389051217826615440973855),(1620,1153061708111864033),(1621,1148554809949610209),(1622,16175079605),(1624,8892159406476499427464),(1633,127008760996003),(1635,15503794371)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2172568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e60d800705ad 0x2baa013c02713dd 0x2c844db80d381a6 0x9c26b893a89cf) (w 0x2582013c40109ce 0xd1422480dd087e 0x32ac33b83510506 0x27ba1a8c5990cf2)) (q (w 0x1a043138af11452 0x189c51480068803 0x2902003c40111f6 0x1434224c8db0032) (w 0x23ec23e869711ca 0x135e23c80070802 0x2e8460d80190911 0x11e420088fb0c4e))) (q (q (w 0x122626b839d1162 0x1bf449981c30dc9 0xa7c0c286bd0e2e 0x2d8c05f8034830b) (w 0x138431480490a42 0x28440c282f105ae 0x227c15c884711f6 0x59a0c2c4011182)) (q (w 0x3ec07c8c7b017e 0x119c46d41678512 0x3445758a2f0c8a 0x91c558802d02ce) (w 0x1a5c0c28877056e 0x18a427082b91836 0x100447d84891182 0x70e0038699000e)))) (q (q (q (w 0x19e03380690c0d 0x2702034c4fb10c1 0x274224429f8386 0x2394034840111f6) (w 0xb0c4a3829f0386 0x2760e1862710c2 0xb5a0e1c697000d 0x23ec323888d0032)) (q (w 0x119c51740198802 0x31406883d5071a 0x91c558802d02ce 0x22340c28877056e) (w 0x1c47d86990c8e 0x100404e87331396 0x13843148479004e 0x70c00c80690572))) (q (q (w 0x22c44d388c08033 0x1a9447284bb096a 0x1c01388cf0592 0x2644430402d8032) (w 0x61443b40698c4e 0x23044d38069056e 0x239425d84b51162 0x1c00c802d0d2e)) (q (w 0x18da003c027119e 0x120a00cc6690a62 0x1c2c188db0d02 0x9e31384e90c72) (w 0x20c2016c64d1119 0x1e00388ed004e 0x19ca013c04111b5 0xefa034c32b0422))))) (q (q (q (q (w 0x2d2204ec5990f4a 0x124c2bd8537004e 0x1dc42f98b12804f 0x144050807303d2) (w 0x8ec0f8805f133a 0x291c1b983751552 0xcb41c0878105fe 0x2ec0f982c080a3)) (q (w 0x28609b83dd0a42 0x2df2068c24d09d5 0x2df20b3c4b913b2 0x1e820c2c4b913a2) (w 0xd2c1d041c38e5a 0x143465341e9903a 0x4e009811883e3 0x1ca00ac0150231))) (q (q (w 0x26c03941198496 0x8ee23580728137 0x1ca08ac11500e5 0x2dc03940b5816a) (w 0x2ce0598072816f 0x1ca06dc0db00e5 0x424039410f821e 0x1ce05d80728213)) (q (w 0x8ea05dc2490231 0x289c05d411988d2 0x92e123849e8477 0x13e2080c5290201) (w 0x9243b2424d847e 0xa7e13983ca8493 0xade1ec83db08f9 0x146a15cc4d112d1)))) (q (q (q (w 0x167404c42c18d26 0x117421c40998b36 0x1c74530859b0b6a 0xa0c2ac84f304e2) (w 0xb0e4ab867906f6 0x2074195c4f30cf5 0x97a0f4c68503d2 0x22221a5c2b309aa)) (q (w 0x1045dd438d8b76 0x89e01b82268743 0xefe0d7823b051d 0x273a1e5c64717a1) (w 0x223443f869b0bda 0xd321eac5c50b96 0x257430c8b830506 0xd321ecc5ed00da))) (q (q (w 0x17844ae828303ae 0xf641eb85ed0c32 0x8d41c441d785f6 0x14b41eb852b03ae) (w 0x1042f682fb07b2 0xf54169888e83af 0x17245148836846b 0x17b444686270d2e)) (q (w 0xe261ea888e85a7 0x12a41c442d385a6 0xb4e1698ad70a3a 0xf5444786270469) (w 0x8d616988910d0a 0x8d4133c3a104cd 0xb4e2e5888e846b 0x27e00c809f0e85)))))) (q (q (q (q (q (w 0x22343138ba113fd 0x151c0ab43898222 0x22341c48c9c82af 0x10fc12243898222) (w 0x187426e8ada8743 0xf564338389111e 0xf662d783ad1615 0xe244478041110a)) (q (w 0x169444843db8c32 0x272c11a888707b6 0x18645be87691266 0xe24447887d0536) (w 0xf6e441862d1102 0x1a443f28acd0f41 0xe2403b44018c32 0xf541ed8401111a))) (q (q (w 0xa5c113884e80ef 0x223c2e68635106e 0x274c13342278712 0x1da44e58495075a) (w 0x221c25e8541044e 0xf6c4418389111e 0x8d403b889107aa 0x11f459b8bb680ef)) (q (w 0x26dc03b4125824a 0xe2464d40778c32 0x1ee203bc0771112 0x89e30c8b3b009a) (w 0x19dc2ef843f01c9 0x39630c86910cf2 0x1dc43f838905a5 0xb4e34d838480ef)))) (q (q (q (w 0xe1660c81490029 0x5261c281490025 0xcd619a8337042d 0xcde30f891708e1) (w 0xcdc25780d30b5d 0x29442388b2681a7 0x6bc2da43378792 0x155c2ad8216870b)) (q (w 0xf6e279867687ab 0x10e6347840194c6 0x3e2224c56b08a5 0xafc2714453816e) (w 0x19e43a4867688d3 0x120e313868a88d7 0x12260b881a9022d 0x19dc33c83450891))) (q (q (w 0x18743118486893f 0x12ee08989508953 0x140c283843f042d 0x23c225dc4bb18b6) (w 0x18cc56585bb0076 0x189c34b800e8077 0x134621f85e6801f 0x16d2003c5b9000d)) (q (w 0xf1457d44d78882 0xd0419f821689bb 0x2f240a544e185ce 0x331c12144e385ce) (w 0x13ae1e180d089d3 0x299a27cc11117f1 0x190c45f44fb8e0e 0x141c63384ba8a3f))))) (q (q (q (q (w 0x1232295c105022a 0xaf43344543816e 0x290c00c454b8cca 0x14f40f840198a96) (w 0x27e317809e83e3 0x14f65aa80dd0a01 0x111e22385390afd 0xbb229cc11305b1)) (q (w 0x1043ed455381a2 0x15762dd87a88ab7 0x17822b1c5cb1015 0xffc13845678b32) (w 0x19e419d83da84e3 0xffe20280d08677 0x22627c81110111 0x22447e803b1759))) (q (q (w 0x22d404480ec8077 0x13e60448bac81db 0x2b7202ac0550b01 0xe8c24645698112) (w 0x20c18c8358891b 0xb641134359810a 0xc1c335812d0c3a 0x8e410b839700be)) (q (w 0x13410a8437082a 0x17842ef860f0c1a 0x2cf2026c5990bda 0x172441342158222) (w 0xe8c2434215842a 0x8e61238298844f 0xa6605d83a30951 0x23e047818b0231)))) (q (q (q (w 0x158a0c5c5c5104d 0xb6610a87f7006e 0x202c01f8a050ab9 0x11c02180450b96) (w 0xa44032806300c2 0x1ffc10a87f7046e 0x62c16c87fb052e 0x6bc17a897a85b3)) (q (w 0x8543fb85bb103e 0x1fec14d87ff05eb 0xb6616c88070542 0x96629b854104b1) (w 0x6bc2c68a210669 0x16ec2e5881f1016 0x207a19ac2150fee 0x172c2dd880b0476))) (q (q (w 0xcd619a82150fee 0x964043c2d9010d 0x200c1238a18882b 0xd841af82f3062e) (w 0x1dd412c86bf1026 0x2140418635010e 0x1fec16c82150fee 0x96619a880705ea)) (q (w 0x204c159846504bd 0x130c25e880b101e 0x206c12c84b3098e 0x96619a82150fee) (w 0xae42ac8645105d 0x47c124881708e2 0x96410a87f70566 0x7e43f48192823f))))))) (q (q (q (q (q (q (w 0x207c0d78a05039e 0xfc15982f50b76 0x47c40984bf1016 0x157208fc2150fee) (w 0x11c10a87f7035e 0x18c02280650086 0x30043fb419380c2 0x200c1238193042a)) (q (w 0xd841af82f3062e 0x47c31a87750d7e 0xbd43fd8335100e 0x47e16c80850106) (w 0xf6a0c9c10900bd 0x96622e868f14c2 0x1b1c12c8643105d 0x1fdc2dd881f1676))) (q (q (w 0x18c0218061042a 0x62c0228065008e 0x11625e84148087 0x206c0228aa11025) (w 0x158c2dd881f0086 0x20c191835e8087 0x47c3ff82d9010a 0x1861098672808f)) (q (w 0x18e30c859d0a85 0x292c40184fb06b1 0x47c3ff82d905e2 0x11a032c043032a) (w 0x299c41783790e32 0x1ffc16c88030586 0x207c0218195023e 0x202c00888070b76)))) (q (q (q (w 0x1a6c10a87f70b96 0x138a023c5c5104e 0x1db430c861d08d6 0x17dc54e8065008e) (w 0x44403860d0bda 0x6a40d6811f0d36 0x8543fb85bb103e 0x1714413845d0086)) (q (w 0x34a023c5cb1016 0xf2410a87f70992 0x11c40d80451026 0x172c40585bb103e) (w 0x21c29a8b1a80cb 0xf24032880f0986 0x202c022881308e2 0x16ec40f81a90b96))) (q (q (w 0x206c02182150fee 0x171c4054043808e 0x1fdc31388271742 0x10c4158111042a) (w 0x116224891e8087 0x11e46d811111b9 0x1a742f687990099 0x20e1858a9e80cb)) (q (w 0x23bc2df86f71091 0x17b4088845b00ca 0x4446184085872e 0x85c29c819a810f) (w 0x19ac2938abb06ee 0x214333861d0c32 0x20c4318065010e 0x26d434e85ed0222))))) (q (q (q (q (w 0x21c042866701ca 0x44447785ed0d3a 0x13840a5408380ca 0x17a042c07900f6) (w 0x774087810707f6 0xce42ef408783ca 0x2a2c087859f020e 0xd1c17482e7010e)) (q (w 0x47e287885a81cb 0x25ec2d8809904d5 0x26611f81af054e 0x19e20c5c2230c29) (w 0x1faa0cdc6150432 0x4443f542138b72 0x9662dd87ee842b 0x84a12fc62d14b9))) (q (q (w 0xa5c3e242138222 0x84e10982588573 0x1122124c2b30491 0x2e0c2244259903a) (w 0x1f3a161c6790cee 0x1242cc89b70b8e 0x84c3f181110fd6 0xbd62ad87f285b3)) (q (w 0x1f3a10ac5c70429 0x1f3a046c215011a 0xbd2029c21500a6 0xcc24d81bb0a82) (w 0x150424e42f5805e 0x1f4c25b86810fe6 0x1c3436582f5096a 0x18ac3e0829304f6)))) (q (q (q (w 0x2343e280530fbe 0x1f5c018802f0066 0x14e10a87cf05b2 0x6644b882910779) (w 0x12d424a87470e1e 0x1f2c0198b610fa6 0x1f7c3f9854100a6 0x2a4a046c2d90fae)) (q (w 0x1f3c046868d0592 0x1f5402987cb042a 0x1f3a029c0530f96 0x14c3f7808d8b96) (w 0xf2426a80d28333 0x2ce20ccc19901a7 0x9ee3de821580a6 0x1fbc3eb84b90539))) (q (q (w 0x288451e429380a6 0x1f140d7897b01d2 0x1fbc150829b0f82 0x3a610987e300a6) (w 0x8dc3e08a070571 0x2df407487cb006e 0x1fbc069803f0fae 0x8543de87d300a6)) (q (w 0x1fbc04682130fc6 0x17143f540e980a6 0x14c3f780e9053b 0x272c0cc829281d3) (w 0x1f4c10987e30ed2 0x3a607482150f7a 0x66602985c50fdd 0xa4e10983850fc5)))))) (q (q (q (q (q (w 0x84c3f1823b1001 0xae43f48bfa8573 0x1f8c0d782930786 0x14c3f7808d0426) (w 0x1b4418a427b84f6 0xf8431684870922 0x1a1411e85290f8e 0x330c08c429389b6)) (q (w 0x3a410987e30c3e 0x2cec32487e68573 0x84c3f180410fb6 0xa6c4c783bc8593) (w 0x14c3f7827b0f8a 0x2c2c14987de85b3 0xb6425980450fae 0x1043ed82c9035a))) (q (q (w 0x3a410987e30066 0xef438686cb06a6 0x1fbc13d87c50536 0x3162019c2b900a6) (w 0x19143ef87db0d36 0x1dd407487d7089e 0x1fbc14d83bd0e1e 0x11613d87c500a6)) (q (w 0x1fcc02280d30119 0x1f8c0cc87eb0066 0x11602987ef0426 0x1143e082b907c1) (w 0x12cc17a408d81d2 0x1f6c50e8b630fae 0x1b2c04687df0c8a 0xbc191827d0e1a)))) (q (q (q (w 0x1f1402987ef0062 0x1143e080c104f6 0xcc3f9402f81d2 0xbe10a87bd005e) (w 0x14c3f7839b0539 0xbe01787cb01d2 0x210a018c67d042d 0x2d401b85bb198e)) (q (w 0xa1a019c2bb13d2 0x17dc1b189f700ca 0x17c2e28a33108e 0x9a40c680370612) (w 0xc2c01982bb0c5e 0x116060848c8067 0xdc01984e91465 0x187426f80448067))) (q (q (w 0xca022c2430c46 0x193444840338b9a 0x19656b88df00a7 0x12ba046c1c70241) (w 0x26e401840e98292 0x16640e140318d22 0x6662828c32831b 0x223c44181851101)) (q (w 0xc045cf80de8387 0x10c36242138c5e 0x9ee02186b0842b 0x1b32025c0430095) (w 0x10c359427d8086 0xbc02186b4853b 0x10c01786ce8573 0xbc021891a8577))))) (q (q (q (q (w 0xbc02180208593 0x10c01784988043 0xbc021800485b3 0xbc021806a800b) (w 0xbc021893880d7 0x10c017812485eb 0x10e17c8158805f 0x12ea092ca171151)) (q (w 0xa5443c415988ce 0x237214ac84d1092 0x23445a185370082 0xa5c43a430991ce) (w 0x2212185c8f510be 0x2da219ac8590f1e 0x137c20e4359874e 0xd8e4a5886486c3))) (q (q (w 0x12a1a4c3490721 0xa0405443778dba 0x188c04742818176 0x317c50d80f8811f) (w 0x30415f84df007e 0x9e01388ce81f3 0xde632b8c170671 0x2bca039c0730915)) (q (w 0x292c4924391857e 0xf262328b64877b 0xe421edc56b1359 0x105606083dd0cb6) (w 0x4763a1811d0c6d 0x18bc09b831304d5 0x10fc220809c826f 0x19dc33c8333191e)))) (q (q (q (w 0xc4e4828687013b 0x23d4020864911b9 0x1e406e43138626 0x3ac068407980fa) (w 0xcce2dd88d681d7 0x177a138c2710cf1 0x19da1d0c6790742 0x171c023427184e2)) (q (w 0x2e8445444378c66 0x11c4df8627086e 0x10de57780478c66 0x66c57f446b907e) (w 0x12461598aae891b 0x11461d3845107dd 0x73e0e781f903a1 0x73c0d38bfb08a5))) (q (q (w 0x114402f87b50746 0x2b3a0d3c03f0566 0x12cc63d80d5077e 0x7e6485803f0566) (w 0xfbc20f829901c1 0x86402f8737074e 0x6ac0e881cf0456 0xfc15981a7042e)) (q (w 0x4cc316828481c3 0x23fc25980bf0922 0x382099c6331216 0x23fc48584b303f2) (w 0x38657181330c66 0x232c1e184890a85 0x17c23082330b76 0xfd41f787b5083e)))))))) (q (q (q (q (q (q (q (w 0x2b8c01f84870fba 0xe3c03141338efa 0x1df42dd83f51196 0xa12031cae30266) (w 0xfb2099c0bf0a62 0x183a0d3c3c708aa 0x231c32288d30d06 0x8cc1d185f90bfe)) (q (w 0x6ae1d3813300be 0x5c40d4859d022d 0x8cc0d5848b016e 0xe9c3be813300be) (w 0x16ec465803f0746 0x13ec51a41339472 0x50405480d11106 0x225c4aa80f702aa))) (q (q (w 0xfc0d380e3042e 0x2a60d681a9032a 0xe8c14b877d1472 0x8cc1ef81cc81ef) (w 0x21bc07b85c5119e 0x122a07bc3dd007e 0x1df407b80a90862 0x2b3c1d1886f052e)) (q (w 0x4ce242813281ef 0x3de09980f71471 0x107c23080a90b61 0xfd41f787b50786) (w 0x107401f82970efa 0x116c51c40a9959e 0x2dc0d4811700be 0x2b3c1fa83ef0786)))) (q (q (q (w 0x186430e80a9017e 0x21bc01f80f700c6 0x17740a5406395c6 0xafc27f84688153) (w 0xcc57180f7807e 0x38403187d10f3e 0x23fc48584b30efa 0x148423940638c66)) (q (w 0x18c25e863311fe 0x18c25e847281c3 0x4ce19c8b0e822f 0x2b4c280414180b2) (w 0x2dc0a083cd0a7a 0x119c54d8b630746 0x23fc070803f022e 0x45e259890b0c66))) (q (q (w 0x1ed456983cd0a01 0xe2c1fa4141807e 0x50429e84090e7e 0x45c420414188ce) (w 0x244208bc063097a 0x2fc02f83ef08b6 0xce404b4171883a 0x10741f780bf00be)) (q (w 0x2cea04bc599007e 0x2fc24581190352 0x38404b83a700be 0x12f4259890b1082) (w 0x23fc316811700c6 0x18c25e81270c66 0xfc08b8170812f 0x18cc47f884101c2))))) (q (q (q (q (w 0x18c25e84b31216 0x186430f848a822f 0xe9c0a08472824f 0x21040708097022e) (w 0x12f447f890b0966 0x18e2e6863300c6 0x2dda04bc62d0cc9 0x46a070c0630c5a)) (q (w 0x2dc07a80d10122 0x45e01f879c8123 0x2f4c4828b8700ae 0x2dc0fe82010122) (w 0x1f1c3198a7b0bf6 0x109403180e10d36 0x2fc19c40578746 0x171416b405780ae))) (q (q (w 0x1a6c02b8c69170e 0x15e03187c701c2 0x18c31685290cd9 0x2fc1d7821c8123) (w 0x15e319809100ae 0xb0406084010629 0x80c02f8421026a 0x24632c8529026a)) (q (w 0x562070c62d06f1 0xd40868ba907fe 0x46e31684670a42 0x50644f829b10ed) (w 0x14dc0448041008d 0x191c1c441598a82 0x23840ac88ca82e3 0x9e01388e482b3)))) (q (q (q (w 0x12820b9c21b02e5 0xe7c28841a78652 0x6ae08782e88353 0x9e20d6c5571029) (w 0x2d41b541cd8126 0xf5a0e8c59d0b36 0x7e622e86a7177e 0x7f61a5824908e1)) (q (w 0x240210cc2c51571 0x86e34086271766 0x9743408ac91201 0x22f410d850d02b2) (w 0x120c470804111ae 0x11c2e588dc82b3 0x68418f82768437 0x2fb415f85dc8343))) (q (q (w 0x27dc06f86630426 0x29dc02083010482 0x5bc17142338c5e 0x37c1098bed025a) (w 0x84e31783010482 0x19e41c284410691 0xe8433b424992ae 0xb5433342858bda)) (q (w 0xa1421f86190bc6 0x85c24f85ed12ae 0xbba142c347068a 0x30bc4ab42999486) (w 0xb5611f895e8583 0xb2e08882cb1845 0x2ac4435811101ad 0x35e16586330e6a)))))) (q (q (q (q (q (w 0x46e08d86591625 0x21e2138c59904e1 0xb2e43980d70b76 0xb5e06b85cb10f1) (w 0x303214cc2990765 0x34429540d781ae 0x18b400c85210236 0x46431880728237)) (q (w 0xe9c05c805e80e7 0x2e608c84870916 0x33a171c62d0069 0x4fe0648279027e) (w 0xbbe02385c511b9 0xcca02ac35500a9 0x10dc1a5c83f01a6 0xde602388dd06d7))) (q (q (w 0xe3e02385bb11b9 0x109c46b43b391ae 0x23742e685bb107e 0xd0c4ae43bf808e) (w 0x1afc0c5835a878f 0xa84179844f0eea 0x207422488c7110a 0x237434182fb11aa)) (q (w 0xd2421d8317008e 0x198c306418b92ae 0x18bc11f8a770552 0xd2421d818b10b2) (w 0x1a0c33c868312ae 0x1ac1f281248317 0x7040738223107e 0x5fc5a0819502d6)))) (q (q (q (w 0x28c412b8a6706b6 0x1bfc49989cb0d7e 0xc6c3b587690eea 0x1e8c4638063089e) (w 0xbcc43883190536 0x1ae02388dd0af6 0x33411486f90dcd 0xd6c0e080e70126)) (q (w 0xc645338a2b00fe 0x104446f818b10e2 0x1afc51882570c8e 0x1da43ba86ff1266) (w 0xbcc15086090ed6 0x24e02388dd110a 0xcca073c0d311ad 0x131c45c88a90ef2))) (q (q (w 0x124c0498635162a 0x24e02388dd0542 0x1ac323818b11bd 0x99a035c8850126) (w 0x235446f869b03ae 0x22141a9806b0c8e 0x14d44ab806480d7 0x1d446e406b80d6)) (q (w 0x172c4544093808e 0x5ae22e819a824b 0xbbc46d82cf00d5 0x66e342840080d7) (w 0x3e20e0c3210591 0xde01b84df01ee 0xcea019c0330249 0xcbc0e440f78d26))))) (q (q (q (q (w 0xb3e30480748393 0xc6e00585d3107d 0x85c1fb82db0325 0x21e0f181dd010e) (w 0x17344548011107d 0x236c02388dd0b96 0xe1446b401185de 0x23742e685bb107e)) (q (w 0xd3c2208193808e 0x54c00884f31032 0x235c55088a885b7 0x11c46e85bb0b96) (w 0x87c03e81530af2 0x5ac454421f85b6 0xb6c10f86750436 0x5ae02388dd00ea))) (q (q (w 0x87e10d83791151 0x21c441f8afb10b1 0x237414d82a50542 0x5ac33c42db808e) (w 0x2372197c0930d1e 0x235a1a7c0470c6a 0xeb403081950b6e 0x1db430c849504ee)) (q (w 0x1dfc49989cb15ae 0x231c29a834f0ed2 0x237414d8093043e 0x4444c8323008e) (w 0x2b5a1a7c32f11be 0xd3c25c88b90956 0x237c049821f118e 0xd3e02388dd065e)))) (q (q (q (w 0x22e40c283ad0325 0x14d432388850956 0x237c049821f118e 0x21c402388dd065e) (w 0xb6c1994193869e 0x11c46e816b0326 0x1ca0b5c0111132 0x1ce08c8631044e)) (q (w 0x1d445c816b0201 0x2e2080c04711ba 0x49205cc119044e 0x40602388dd0202) (w 0x12b40a2814918b5 0x5840ae8661035a 0x12e44bc858f118e 0x5ac02388dd0966))) (q (q (w 0x187430d869b0202 0x133a0a2c45d0eda 0x65c41f415d8c36 0xf5c32e802f0726) (w 0x231c272858f0a16 0x31cc03f80c502ba 0x25dc37f89330d7e 0x18d43b587690eea)) (q (w 0x5ac3d1845d028a 0x11c46e829b0202 0x10e446f83230d36 0x226403588850eda) (w 0x237446d81250022 0x32b442c4011808e 0x482008c8db0022 0x1a6c17d88df077e))))))) (q (q (q (q (q (q (w 0xb3c46d801110e2 0x72008c04711ba 0x2b0427041018252 0x277c23881b303ca) (w 0x24a092c23f0b32 0x24a094c3430316 0x40a094c12912ba 0x4a609488990d0e)) (q (w 0x131c03189231151 0x4446a804711ba 0x5761d68a50828b 0x5ae23881e50949) (w 0xce023803311b9 0xc6348871f0061 0x1a4401887150891 0x104c11781788063))) (q (q (w 0xbfc06f86c1060e 0x22e206fc24f0d3a 0x11c46e84c3028a 0x15220a2c01111aa) (w 0x14d40088c83043e 0x2a2c0438bc282f3 0x18741c082e90242 0xbfc1cd80df0c32)) (q (w 0x237c0088647110a 0x65455940df9906 0x61413b83ad0242 0xe6c06f88b9062e) (w 0x18d43b489330126 0xcc42c8871052e 0x5140bc804711ba 0xe3c46b8c8311be)))) (q (q (q (w 0x1e0206fc21f118e 0x29442f08885010e 0x109c2f68bc313f2 0xe3c46b8c830b32) (w 0x6141d6828701be 0x87c4638c8302f2 0x22e2043c04711ba 0x2b5a043c0870736)) (q (w 0x237c04388db0636 0xe3c46b80df1906 0x2b5a043c04711ba 0x21c151883f0016) (w 0x216464188df01be 0x235c02388dd0066 0x135c06e400b871e 0x24cc13b8195067a))) (q (q (w 0x12f414b86350ed2 0x2374019885911aa 0x15bc0948871008e 0xe3c46b80110926) (w 0x21e17f82668067 0x15bc34380330cf1 0x2f8c008800b0926 0x44249856f0d0e)) (q (w 0x1c6c22440338016 0x51c1d5846a81bf 0x48634e800b02a6 0x4842ba898915c1) (w 0x4417788db0d3a 0x231c06f804711ba 0x19e2005c00b0066 0xa62019c683050a))))) (q (q (q (q (w 0x24a404940df8d06 0x18c4060890e8243 0x19a43418074828b 0x26ec0a48288828f) (w 0x9041548343049a 0x16ec04c88d68293 0x22a204cc04711ba 0x231c26384370696)) (q (w 0x4446a844f0c6a 0x237400588990542 0xdac0314179808e 0x11c46e84c71152) (w 0x168a0c5c01111aa 0x29f40788281021e 0xf3c5868afd051e 0x36412389690962))) (q (q (w 0x43e2d082e481b3 0x1eba0c9c4490cfd 0x17b4143419784f6 0x1920d6c0931252) (w 0x6b60d685d50242 0x19400e818f15c1 0xf7402388dd0242 0x7740dc418f835a)) (q (w 0xf7403282870142 0x286090818f035a 0x260414d812910e1 0x22e4261800b1132) (w 0x237400888d50142 0x1a0c46d4121808e 0x221413387bb038e 0x1dd435f82f10602)))) (q (q (q (w 0x226400888d50562 0x237405088b90016 0x1a0c5a6418f808e 0x18bc41f818f0cd2) (w 0x21c405581210a16 0x63e02388dd0252 0x6541ad822312f9 0x3f45338319031e)) (q (w 0x19b444282f104c6 0x24cc14d862f0baa 0x22a43ba86bf0ed2 0x1204090850b073a) (w 0x21c4158876b12ee 0x130c00588990252 0x11c46e801111aa 0x3f605088b90156))) (q (q (w 0xc0436185f304cd 0x23743178147031f 0x2ac090850b008e 0x26441f40fd81fa) (w 0x260414d82a510e2 0x1aa42f685d50a16 0x194143808d0602 0x226405580fd11be)) (q (w 0x22e4261862f0016 0x237400888d50142 0x90427a4099808e 0x19404c862f0602) (w 0x235c0a180a881fb 0x11c46e883f0b86 0x2c14385ed00ca 0x7435480fd121e)))))) (q (q (q (q (q (w 0x19404682410602 0x44317800b11be 0x243a032c099008e 0x23604c862f0482) (w 0x99c0e386830125 0x2992049c065011a 0xd740aa82bf151e 0x9e4062809305e2)) (q (w 0x1da4499829b0132 0x21c415887750d7e 0x2c44c801111aa 0x11c46e80a11172) (w 0x206421582c88127 0x175c07281e30c9e 0x28fa04cc8850cde 0x26403a86830426))) (q (q (w 0xcd444282410602 0xc5c18c831f0642 0x18bc129800b1132 0x11c46e80110142) (w 0x17b403a409980ca 0x18bc046866d04ce 0x264049847d0a16 0x21c4158876b12ee)) (q (w 0x22e4261800b1132 0x237400888d50142 0x8941bb408d808e 0xd6c4bf88db003e) (w 0x73404682f1031e 0x120428585150a2e 0x1afc04c809308fa 0x1da43ba89771266)))) (q (q (q (w 0x21c414d82b10ed6 0x94c00588990f46 0x28445c84c30c5e 0x11c46e801111aa) (w 0x26fc032812900ca 0x29dc1098266803f 0x18bc0088683038e 0x236a032c0650142)) (q (w 0x16d200fc065003e 0x16ec46b895d02fa 0x24cc1d683c710e2 0xbbc46d81790ed2) (w 0x7c42c806b110a 0x2c44c804711ba 0x272c0f6849480cb 0x22e426181790ed2))) (q (q (w 0x1a0c24f88c701be 0x1ac44282ef11b6 0x4446a801f10b2 0x2c44c804711ba) (w 0x19c4091406580ca 0x10e17c804304ae 0xa1c46f83bf0389 0x21c2046c00b00ca)) (q (w 0x8a40e9820b0566 0xfc046835b0446 0x2264150825502fe 0x1bfc02388dd0016) (w 0x1afc3b489330ed6 0x7c42c81790eea 0x1522046c83f0c12 0x4403481a101ce))))) (q (q (q (q (w 0x237400588990542 0x1da4499877f008e 0x237c00f885902f2 0x1524192409380ca) (w 0x21c421381fd11ae 0x4400588990126 0x21640bc87690efe 0x19414388df003e)) (q (w 0x180c07388c68127 0x23542a28673086a 0x1da44e5877f0022 0x237c00f885902f2) (w 0x55c15d409980ca 0x22a40498099032e 0x10c3d182150c12 0x1dd435f806511be))) (q (q (w 0x1dac37f87730eae 0x7c42c82a102f2 0x2c44c804711ba 0x231a04cc01111aa) (w 0xd5415d81fd14e6 0x24c04c8327038a 0x173437d883f011a 0x272c3d1821504fa)) (q (w 0x19446f80430ed2 0x1dcc3ab87750d7e 0xa840bc876b0dfe 0x11c46e801f10b2) (w 0x4446a800b1132 0x2eba046c21b1152 0x159c1d940938542 0x77403282870bda)))) (q (q (q (w 0x292c45c892507ba 0x17b4046840d15ca 0x4446a806b110a 0x24c032828712ee) (w 0x21640bc876b0dfe 0x23740058899003e 0x18b400c400b808e 0x237400580748023)) (q (w 0x2e2005c18b008e 0x34c45a401f87ba 0x11e31a85cb00c6 0x223a035c08911f9) (w 0x1a040f740758712 0x17245d08842811b 0x444476862704ba 0x14ec5c088e10a1a))) (q (q (w 0x2a04ccb8111c2 0x1c04c40a18c8a 0x1dbc044800b0222 0x28404440078222) (w 0xa2c0d786ad0133 0xa2c00340a1856a 0x4444f780a1011a 0x176408482ec800f)) (q (w 0x2d74003408d8b3e 0x2402003c9cd0c4e 0x2d5c08d40a18222 0x62054c62908ce) (w 0x3200cc6290d02 0x222006c347068a 0x2c00c80b98c8a 0xe2c07440198152))))))))) (q (q (q (q (q (q (q (q (w 0x18840688bf7127a 0x2a60ee82e705d6 0x69a05cc6810171 0x4b42a5874b0d02) (w 0xaf419c8a8b0312 0x5c2d081e5021e 0x189c00c828b000e 0xa2c05c800a81cf)) (q (w 0xa2c04c40b98032 0x236310808c81d3 0x24c416f84d10019 0x23414580990cf2) (w 0x2e400c80e7057a 0xd44050400d8672 0x189423880e91762 0xce40468007001a))) (q (q (w 0x2e423a80e7057a 0x282003c0190c4e 0x64074400d8b52 0xaac4ad8070811b) (w 0x34046868102b2 0x44431380190516 0x3c00c8475000e 0x5bc16640078092)) (q (w 0x2240038170801b 0x1934005400f8082 0x1e0038389001e 0x192007c62103a1) (w 0x11c47840198082 0x11e0358acb0b76 0x6aa024c2b90ec5 0x1c574406581a2)))) (q (q (q (w 0x226347833a80e3 0x224347843903ad 0x2364f886788113 0x2c6454f87430d86) (w 0x17b434180890066 0x255c16183a08133 0x17b434180890c32 0x167c50085228143)) (q (w 0x7ec0fa82c1141e 0xcc0208139062a 0x1b404c85ed0112 0xe5a04cc6830142) (w 0x27dc04c830d011a 0x1a0c2f680a100da 0x2a5a019c0890066 0x1312036c4490cea))) (q (q (w 0x1c482408983fa 0x26600388ee811b 0x23fa050c0071185 0x1c46840b9800e) (w 0x3a600388b281cf 0x21e207ec00711f1 0x1c47a4109800e 0x46e00386a88223)) (q (w 0x1eca090c0071141 0x1c4734123800e 0x4e600388488253 0x265a0a3c00716e5) (w 0x1c5ad4157800e 0x5be00381be82b3 0x30420b8c0071205 0x1c0974179800e))))) (q (q (q (q (w 0x5f6003821c825f 0xeda0bfc0070385 0x1c04e418b800e 0x63e0038312813b) (w 0xa520cbc0070611 0x1c08541a1800e 0x1e003830a8217 0x6d42cd80db051d)) (q (w 0x134a06dc6210b3a 0x29fa0d3c9bd0c42 0x8ec50281cf027a 0x1424005413d835e) (w 0x2b1c11d89668357 0xa8406a8ad90522 0x118a06ac4630216 0x6b656c810b035e))) (q (q (w 0x2b1c09e8cb10441 0x214c01f84630476 0x21440d680d50b96 0x35656c810b0522) (w 0x16ec44d8291034d 0x42c56c80d50542 0x4f601f813c81ab 0x1aa052c0a50271)) (q (w 0x2f5403541a79826 0x6ce3c280a0835b 0x4420dac85501d1 0x2aac05041b9990e) (w 0x70e31682d2837f 0x3f20e2c52f06b1 0x1e5409141418282 0x73e3178a76839b)))) (q (q (q (w 0x4720e8c5991581 0x18b400f411d8c5e 0x8e01182f4803f 0x212028c24700a1) (w 0x1040a4408587a6 0x22604480b88083 0x24ba0a4ca830141 0x18bc22f41d78c5e)) (q (w 0x24604887c683db 0x2320fdc2d90e75 0x119c00541fd8c12 0x86e236800a8427) (w 0x2a082c1050015 0x1014005421d87fa 0x8862b0800a843f 0x2a111c4030015))) (q (q (w 0x153c00542258a3a 0x8a62a8800a844f 0x2a117c5550015 0x1494005423b8aca) (w 0x93e1fc800a849b 0x2a129c5210015 0x13f4005425589ee 0x44e089800a84bb)) (q (w 0x2a086c10d0015 0x45400542638a4e 0x9f6281800a822b 0x2a140c5010015) (w 0x13b4203400b8a0e 0xa1e276840a850b 0x52144c4ed08ed 0x13b4009401589da)))))) (q (q (q (q (q (w 0xa2e27685328027 0x75a124c6830491 0x24412f41d780ba 0x97e2ce8a448123) (w 0x217a0abc60902ad 0x55c43080330c92 0x34c03841578032 0x1a0c12c8956852b)) (q (w 0x192420783f284b3 0x1ba4065809509de 0xeec392872b0e22 0x10fc1424095885a) (w 0x17842f380170be6 0x32a20b9c173036e 0x2b1c00741b78d0a 0x166c11f82a917f6))) (q (q (w 0x1a1433c400f8b3a 0xa86347832a8533 0x4e2061c62f0185 0x192400c42a38b7e) (w 0x262154c111054b 0x190c08842b58b7a 0xad42ce8bf28573 0x121c07483a5016e)) (q (w 0x18b426681c50792 0x2da15ac2530426 0x1aa15ec59d0b36 0x22dc13e42c18572) (w 0x2a161c8050e7e 0x18920a6c281029a 0x34c074400f801e 0xb3634e87988593)))) (q (q (q (w 0xe5a167c5cf01d1 0xb4e3338665049a 0x88611d8221042d 0x88419f80db16a5) (w 0x1a7462340d981b2 0x8ee2df809881b7 0x362538c5b0019 0xb8216cc24d00bd)) (q (w 0x8e45238373151a 0x15fa11cc32d05ce 0x292c33640b18162 0xb6613182d885b7) (w 0xa0216fc4651601 0x192408842e1820a 0x5600a809a85cb 0x9f204dc61b041d))) (q (q (w 0x894170420f822a 0x962e2802485c3 0x165a177c10d0015 0x184217ac69f07ae) (w 0xb2a17dc23708aa 0xfc128845501c6 0xa4401f82370146 0x424012810b0342)) (q (w 0x3ec20c859284a3 0xb2e31682de81f7 0x6d216fc21d0501 0x177a0dac25105ae) (w 0xc3c10c42518446 0x8c41018c5085af 0x2cc10f800a8407 0x4340c4813b020a))))) (q (q (q (q (w 0x17ec21082f48167 0x2ca09dc69f0406 0xce4015815f04c6 0x191c322811100ea) (w 0x42c01281ad0c86 0x4ee0b2813a82bf 0x58c11583d501f5 0xce401582190cba)) (q (w 0x6e0b2869f0036 0x57c343809d0119 0x1a015c0250216 0x64015809d8c92) (w 0x1a7416b402b82be 0xac07dc237075e 0x17a015c10b0342 0x177c512815f843a))) (q (q (w 0x6d414b896a82c7 0x19ac11883d6836b 0x38a101c69f18a2 0xac08587f505f6) (w 0x9601281a1036a 0xa02071c15f0bbd 0x1664128415f8a6a 0x85c17e8064836b)) (q (w 0x88c10f821d0392 0x50c2cc810f0bbe 0x146c22c83968433 0x8ae34f8203051a) (w 0x42c01580870cd5 0x5f411588290556 0x5c408581a10056 0x940b84087804a)))) (q (q (q (w 0x8de325800682e3 0x10a411b864d0439 0xac33582ff00ea 0x21e04380250216) (w 0x7f401582ab04cd 0x9407e8087082e 0x42c015866b05fe 0x7f63238074810f)) (q (w 0xdd464182ff035a 0x2ac547814f009e 0xeb410b870302b6 0xf9c07381970172) (w 0x5c4069837107d2 0x14bc20f84230366 0xfc14880870a16 0x684015817d0456))) (q (q (w 0x72a027c0250216 0xe040c5408798da 0xdbc33680870c3a 0x684148836906da) (w 0x42c34380250056 0x56e10e82aa829f 0x56a003c643000d 0x1a1c0d680070c8a)) (q (w 0x5c4085802b009e 0x85c01c8920809f 0xdc42cc81b518de 0x4541764039807e) (w 0x17840adc6210b3e 0xe40c5808702e3 0x941488007040a 0xac0be822b007e))))))) (q (q (q (q (q (q (w 0x17c118866f072e 0x42c0d0804f04c6 0x193403a40398c8a 0x63c01c81ac810f) (w 0x94a01cc10b004a 0x34c046418f8c8a 0x1e00381ac8367 0xe5c01c866b0d0e)) (q (w 0x6d6085802b009e 0x17a0e5c21903f9 0x53c0c580b3135e 0x19b430c86450396) (w 0x19ac34381ad036a 0x42c02783970072 0x5f401f80250056 0x167c2ef402b8342))) (q (q (w 0x20c04e4039843e 0x13e012810b0056 0x20c0278019000d 0x1e012810b0056) (w 0x43401c858b0229 0xae1118280804b 0x13e28c829d0e99 0xf7424581350cd9)) (q (w 0x2762fd862d00be 0xe42059c31f0381 0x24a40be410b8622 0x62e26e808c829f) (w 0x46a0d0c3a706c1 0x75c02f41ad875e 0x3040a780450342 0xae4035892904ca)))) (q (q (q (w 0x75422b8192836b 0x42c038419387b6 0x24a40da83dd0182 0x7f20dac2b900d6) (w 0x17b4035818f0baa 0x1c20e0c1b51252 0x1c207cc17d01f2 0x6d404f80f9082a)) (q (w 0xe1c13f409f8382 0x6d6656817c81f3 0xbba0d0c0c10341 0x30ec59582670c8a) (w 0x2494334811b075e 0x23c38041c18c5a 0x27c21e809f0382 0x3e607c841c811f))) (q (q (w 0x70606084db07c2 0x23e0a781b5011d 0x23c49285ed02f9 0x3040858700811f) (w 0x23e04783dd013e 0x84c0a682c3090d 0x214009410b8c5a 0x249207ac1d901ea)) (q (w 0x6b63168669035a 0x6d6005880504f9 0x1cc0b685b11465 0x51426f809f024e) (w 0x23c022808b0182 0x22e322856880e7 0x1140a2807304a6 0xdc0384045811e))))) (q (q (q (q (w 0x23c02289290f8e 0x84c085848a806f 0x62c03840458c5a 0x70404d817c80e7) (w 0x1b0c29781a107c2 0xc04133408f806e 0x1e40bd409b806e 0x14bc109821d0502)) (q (w 0x191401d40c18be6 0xc0404d80c10217 0x27c583808f0622 0x53c01b86c30a5e) (w 0xdc361852f0342 0x23e3228b86806f 0x26e1098b6b0501 0x27e59587ab0bc9))) (q (q (w 0x3060e184ab04cd 0x57c2fe414582fa 0x1f43bf8b8f0e7e 0x2140a580f50ed2) (w 0x7dc06880b70c6a 0xe8c33680570402 0x121c05f8a4b013a 0x14a431683d104ea)) (q (w 0xdc0a284db000e 0x1f6322821280af 0x1914022405780ae 0x15e26d852900ae) (w 0x18b413a80e10779 0x38603e80858022 0x288c046811700e1 0xe8c17181ff016e)))) (q (q (q (w 0x9d424380bf00be 0x14a401b862d07a2 0x15c070807d09b6 0x2e1c0a284db0a52) (w 0x7f2070c2c100af 0x51426d8529010a 0x15c035807d00d6 0x1024140405781c2)) (q (w 0x3d417382270652 0x17c0688a4b03b2 0x2140478044810b 0x2fc0e2846509b6) (w 0x5145b483a3016e 0x14a431680570792 0x714099805e811f 0x2da41d180b7017e))) (q (q (w 0x386294862d0792 0x21404781b302dd 0x2fc1d180b701c2 0x11941e481c516d2) (w 0x514294862d00ae 0x5841d7809680af 0x15c34d845d0b2e 0x15e29484db028a)) (q (w 0x782042c1b70119 0xa1409885930abe 0x1b441bd805f0bf6 0x10740938017074e) (w 0x5f426c801f0122 0x60c11e87c70032 0x15c342862d0a52 0x136c07c8292802f)))))) (q (q (q (q (q (w 0x1c2c31685290306 0x15c0c187c7002e 0x2e8a047c62d0a52 0xebc098808f09b2) (w 0x1f1c0c18685002e 0x5e294862d00ae 0x4ac2478b2b0015 0xaf45224057826a)) (q (w 0xd9c00b80b7011a 0x18b426c84870746 0x232047c17d0a52 0xacc09e409184be) (w 0x4640488016812f 0x1aa00bc0c1011e 0x2fc247408f8c8a 0x21a2048c10d036a))) (q (q (w 0x93c05b803d807a 0x28c305842916e2 0x35431a87690e02 0x121c07880ef02b2) (w 0x1da401e87008147 0x11040ac80d50c6a 0x44c05b8079042e 0x2cac0da88ab0502)) (q (w 0xebc3aa80370146 0x6b4525830302fa 0x1e600b862d0122 0xf658f803d02f1) (w 0x26c401e8a5109e1 0x22ac14081b1022a 0x122c2478b2b036a 0x2441d781ad00f2)))) (q (q (q (w 0x18d43b4817d0c5a 0xdc00b815901aa 0xf6160843d0c8a 0x2e10e80250015) (w 0x1e62cf83fb0bbd 0x123a048c6450015 0x43c03c8b2b016e 0x234c01488f107d6)) (q (w 0x272c04888e9116a 0x56406a86350ed2 0xc14005808f0016 0xf42f6866d1496) (w 0x5f400b80370c5a 0x99c014c0ed031e 0x213c06a825a807b 0x74c4fc8bdb00ea))) (q (q (w 0x121c05580ef01e2 0x7d40ff809f091e 0x29c402b83151446 0x18b42f6892505e2) (w 0x5f400b8159006e 0xf601e82530052 0xa401e80530c8a 0xf6266809a8053)) (q (w 0x13e2c08b51009d 0xb6a029c6430751 0x46c29185ed043a 0x94c316801103c6) (w 0x6b415a8a4a8023 0x94c31683c9017e 0xf4110801100a6 0x5c014862d04a6))))) (q (q (q (q (w 0x46076864501da 0xf241658b2b0299 0x4401482530c5a 0x3b403e80ed0c8a) (w 0x292c05f81ac8023 0x18b426f82750916 0x44014c01704a6 0x132c2b4403d8c8a)) (q (w 0x192401d88f680af 0xf4008802900f3 0x84c03c807d0053 0x137c02240298052) (w 0x191c60a403d84a6 0x250c05584a280f3 0x13c4c6825702aa 0x10c04982f1018a))) (q (q (w 0x220c43e8925092e 0xf2c5cb86470bda 0xf403c836312da 0xa4008847904a6) (w 0x1da44e5876b0dfe 0x1dd435f87730eae 0x5c06a80630c6a 0xe3201ec645006e)) (q (w 0x94c02286471532 0x4401e84c90052 0xf601481fd0c8a 0x193431682530b81) (w 0x1dac37f82570156 0x228c1798017008e 0xdc0d388651122 0x10c32682128087)))) (q (q (q (w 0x44014803d1122 0x4406f817c8023 0x37c2e280268053 0x23201ec0170022) (w 0x37c32488f313a6 0x6401e8495075a 0x18d43b489cb0022 0x5c031803701aa)) (q (w 0x13ac4af403d8b8a 0x28e2021c62d13a6 0xf600880df007a 0xa404680430551) (w 0xf601e801101be 0x3441d183c101d5 0x6404e82870326 0x292c1ed84c901be))) (q (q (w 0x17d40544043838a 0x115c5ab801f00b2 0x13241ed80431496 0x18b401e8029038a) (w 0x245c038401f8022 0x244458583ad011a 0x1df431a87691396 0xdc00b80d500c6)) (q (w 0x187c00880df0032 0xb9400f811908ca 0x115a00bc0110032 0x2342c289610cbe) (w 0x7c30f8119002e 0x91200bc01101be 0x1a0c33c895706f6 0xa600b8266803f)))))))) (q (q (q (q (q (q (w 0xcc00c85c50059 0xa400b8011005b 0xde01989108053 0x16aa01ec0330119) (w 0x26e422483e3045a 0x10e3418957003e 0x116124809702f9 0x6400b8029010d)) (q (w 0x115424640118022 0x257400f83c50692 0xa6082820e802f 0x844023c0490c0d) (w 0x25841704049827e 0x18e0868188809f 0x87c525805f0052 0x13e112804f043a))) (q (q (w 0x33a03cc33901c5 0x8d203ec54d0192 0x79423740878c8e 0x30cc0cc84710652) (w 0xc74027408f8c5e 0xc04092404f8b32 0xc7c06540918c5e 0x34204dc6e10576)) (q (w 0x78c62d85e7043e 0x1e410b8305021a 0x13c1178229063a 0x244047404f8b32) (w 0x1714037408f8b32 0x20604082c08123 0x23204ec09701ad 0x13e0408645009e)))) (q (q (q (w 0x312a04fc9bd00e1 0x17619c807900ba 0x612027c04f010d 0x13e2051c42d085e) (w 0x2a64046404f809e 0x14e029843c8153 0x325205bc5bb183d 0x8bc13e40bf8b76)) (q (w 0x1914060c2250226 0x186c4f381bd042e 0x117434d876d0c32 0x2fc0438053009e) (w 0x85c32480c08193 0x186430d89e7037a 0x329422e869b0eda 0x13c06488f704ce))) (q (q (w 0x2c62a405380a6 0x186c2f6869b044a 0x14c060c6450eda 0x326029803b009e) (w 0x14c06480870075 0x21a064c2c100a7 0x14c03580c90182 0x144c602404f809e)) (q (w 0x306323838c80a7 0x502064c301153d 0x32e31a81eb066e 0x12206fc04f1221) (w 0x6143b484331266 0x27c43b81410562 0x175c0278027119e 0x230404085990b52))))) (q (q (q (q (w 0x110a070c0df0022 0x1802071c1411842 0x204071819513fa 0x130c06587691266) (w 0x38e00880df1182 0x3840718599013d 0x6bc106409f8102 0x91c06780c5051e)) (q (w 0x71c18b8c2101aa 0x46c01388cf0ce6 0x13e4323888d1182 0x14d459888b081c3) (w 0x19cc06285cb0436 0x31661081a50c8a 0x5f42cc891500e1 0x23c3b48933018a))) (q (q (w 0x191c44680e10196 0x20402784f9013e 0x37c00888c10986 0x7ac04e8070811f) (w 0x23c3c186b90562 0x171406f80111182 0x27615880d6811f 0x322204fc1cd0f21)) (q (w 0xbba047c08d011e 0x19ac30d861d1872 0x98c182810d0a96 0x191c03a831d00f2) (w 0xa5407440c58c8a 0x46c06284f88197 0x2042cc808f009e 0x23e12682de8103)))) (q (q (q (w 0x2e5a040c0810119 0x150462040c5809e 0x139c43540d7818a 0x172c27388ae81bf) (w 0x2fc06b821b0c86 0x13c32188e281af 0x147a06bc0d70a76 0x10cc02440e18022)) (q (w 0x30ac43a84950ce6 0x272c32188cd0372 0x130c3b4877f1266 0x9343f0826a8093) (w 0x2b4418082411352 0x190c0dc40e38c5e 0x2043048049162a 0x2a8445740498b52))) (q (q (w 0x21d45dc85cb032a 0x1da449986430372 0xac406f40eb8092 0x12410d80eb0b96) (w 0x17341c288448093 0x190c4668495075a 0x130c06b87691396 0x190c06c888a81bf)) (q (w 0x12432380df0436 0x36606b80c501c2 0x8fc12f8105001d 0x36458a80d50c5e) (w 0x38406280d70092 0x2c2007c0bf0762 0x25dc28684c306ae 0x1263b987570ed6)))))) (q (q (q (q (q (w 0x22d2007c645001d 0x2c610d85cb09ce 0xafc2e8894f01c5 0x172c2b488b5007e) (w 0xba05fc00f0102 0x1b941af819d0afa 0x9ec15d80b30416 0x47c6128093042a)) (q (w 0x234c056853f017e 0x272c49986ff0f6e 0x99c3ba86bf0ed2 0x130c3b5897715ca) (w 0x44462804f11d2 0x3c451887b0536 0x3c02b800f0162 0x2f41268c62805f))) (q (q (w 0xafc4878ad104d2 0x15e12083010c5e 0xbe007802f1949 0x2ce43d84cb1949) (w 0x99c04080570ad1 0x6542da4057801e 0x141da809b0dca 0x1da406a89cb1266)) (q (w 0x1bfc0498215075a 0x16ca002c0c70ed6 0x6542f4866d0c32 0x142c23d86e50b4e) (w 0x29cc178857f06aa 0x241dd898d0146 0x2b400280030302 0x15a42e584cb10f6)))) (q (q (q (w 0xeb404982150e46 0x234c57280cf030a 0x1bfc4bb875b0f6e 0x1da44e589330ed6) (w 0x1dcc3ab802f0da6 0x231445188e90986 0x219402780d50022 0x2c42d4800f00ae)) (q (w 0x19240078ca5001e 0x2ca001c00f11ee 0x23a400185690562 0x4400788a3118a) (w 0x2d41364003809e 0xc16040058486 0x600080cc8007 0x10d41088061008d))) (q (q (w 0x150403e8673030a 0x22fc26188e28013 0x7cc05a826e801f 0x312c131807903b6) (w 0x178410e82430d86 0x17b42cc8bc30072 0xbe31780810006 0x11e131824d1891)) (q (w 0x9418085d5094e 0xbc06040578bda 0xbe040800300ae 0xba44d582630051) (w 0x43c0b180d11496 0x87401c80250286 0x2042f685990bbe 0x2a6443f40298006))))) (q (q (q (q (w 0x219c00485cb1106 0x175c3048b970c8e 0xc01483b903ce 0x272c499877f0102) (w 0xbc06a86350ed2 0x2a0a014c011009e 0x1e9a02bc0290022 0x14d42a3827d16ce)) (q (w 0x19c00081a280c3 0x86c030867300d2 0x1b8c378875f0b9a 0x309403f827b1196) (w 0x2b94004827704f2 0x25dc04f887310ba 0x24cc3bf876b0dfe 0x1dd435f87691396))) (q (q (w 0x182402b85bb0c6a 0xa401780d50bae 0xc04085ed004a 0xa405b804f014e) (w 0xa40608029128a 0x522000c0030076 0x426280b91532 0x81c02780030022)) (q (w 0x426280b91532 0x6001804f0022 0x9f4004c26300bd 0x98c1774029811e) (w 0x77410b805f0446 0xba417681050682 0x92c1238a4b0312 0x2c3c58104805f)))) (q (q (w 0xbc005c24d043a 0x27e2017c5ed004a 0x187c02e4057884e 0x954625805b011e) (w 0x166416a85df04ba 0xbc604862f0bda 0x16e04080030002 0x41460a815d02fd)) (q (w 0x1dc05d895f0436 0xbc2f680570072 0x4402d80d51812 0xc000802f009e) (w 0xc01d85bb0102 0x77410f85528003 0x9452580290356 0x398bda))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139650862620762),(1,17047568576),(2,9002884907465188868258),(3,12215287865),(4,121509726486618),(5,8892393622246438428762),(6,70729097265500169579045018),(7,8634085149368954732633),(8,1745088),(9,734173611150237787),(10,5977456734395329323099),(11,5192928280801167208938134237085882),(12,2089050),(13,4807512975893957235263330114150536),(14,102816485245076),(15,77077913340000115052986550),(16,3136257270044453732370),(17,3136257265096450080786),(18,8892393622245230207066),(19,1080987070233444447),(20,8670969629221030412378),(21,8670969634721139122266),(22,140203504648313),(23,1085496715363410010),(24,140203907539137),(25,17114734827),(26,1099007516460155036),(27,1148547112629117024),(28,72846451601410630954213466),(30,17114685670),(32,9408938459267593593013),(33,631422266339580395542273245353),(34,1148544911458885801),(35,1058467421017694298),(36,62646684490606330480957328832732971084),(37,1783467236833591300),(38,1153054011530469544),(40,9445813935765282291895),(41,12544195846072802123805),(42,479173402472374386808242678822486351011901),(47,13691617436),(49,8670816494188712140890),(50,7158192487895150117023),(53,17046683768),(54,636378257884660029478548234418),(55,131957099847792),(56,1966248),(57,1148549859865190581),(58,12483231802),(59,16443195450),(60,1058470168790007898),(64,17047617728),(65,132506923311224),(66,140203840594145),(67,15101018239),(68,67707668182698231744897113),(69,17047027803),(70,1966310),(72,131957099847801),(73,1387175210046103597),(74,2121229752659214568640411246865997993638615450919427620887),(75,8855477597408312352937),(76,15436021862),(78,113647882300652182152323137),(79,100067638444037),(80,14228062292),(81,4464503925739973369912),(82,98967321255976),(84,131957167677641),(92,123159665344601),(97,140203572076725),(100,140753327579317),(101,1080990918591316040),(102,1252047977422446610),(104,13020651699),(105,127008023060649),(106,105565196853305),(109,1085497267333898427),(110,1008928926440472734),(114,9408897926870947217567),(115,14362280022),(116,13422755912),(121,106389641527147773230243913),(123,17114603713),(125,132507057529001),(126,16107110512),(128,842272647127736475),(129,140754602696887),(130,14161297498),(132,12214796342),(133,17047576667),(134,102814874558554),(136,15704457322),(137,102815008776282),(142,1153050712324087964),(144,12885884992),(145,983045),(148,15033368672),(151,1638513),(155,995396684866797725),(156,11275272232),(157,72544293987534711169753257),(163,105556941905961),(171,17114234932),(173,71032767570948473843105882),(179,4464526444837890195512),(181,1062978719105835195),(184,71335294173757310489608282),(185,581900131001004563426388009051),(186,131957099798634),(187,1040440377788973224),(190,1966280),(194,4464535452037144952888),(196,1058449279075770522),(198,1058472919515340958),(200,94569275629730),(203,123159664590943),(205,17114603707),(207,129208119845033),(212,1531273906991308877),(219,140203505017057),(221,12618009845614873600022),(223,16107864148),(228,113262651236539),(231,140753663393973),(232,1058472920455176358),(239,1013420430030348438),(244,17114603703),(245,16107765881),(246,1153053461707137181),(247,140754602647735),(248,106389051204313617334280223),(252,8892344072204908503200),(253,126033911292098154500390965),(254,12483289208),(257,1062973220071112873),(258,71335294173751263377039523),(260,102266259726501),(266,1747438439814627332),(267,13825851550),(271,129206240960602),(272,122609976328282),(273,129206509461594),(277,1062973220608024745),(281,77380661380304528779731125),(284,633896029395852148553591218354),(285,15436021801),(292,1148550411634270377),(294,14832738394),(300,140203907539127),(304,73753219748578353382531220),(305,14832345178),(307,1917114),(312,140754603040999),(317,1769956437951479812),(318,999920077649428570),(321,17181958303),(322,927853687049044059),(324,963886882651136091),(325,8265136757101452034139),(326,123709890764989),(332,17114603710),(335,140203236450487),(336,1148550411231674542),(337,11275272295),(338,2089067),(340,17114677368),(347,12544200348022893781063),(348,15704514680),(352,17047568504),(355,4169401059855831834697),(356,1040449722764951624),(358,132506990420137),(359,13422755881),(360,116560715669588),(361,1153055660864708698),(364,14832468058),(366,9445746397716005068959),(370,15704457307),(375,8117513259417175564378),(398,129207784399021),(412,15906726044),(427,1531277205727518793),(434,131957099724891),(446,12617996333166656790595),(448,869299194237960362),(449,69521204585165703364550825),(471,16175177884),(477,12027736546106405347394),(483,140203907309751),(491,15101305004),(492,103371680990692890999742551),(504,139650460352633),(540,140203907621051),(547,106389641527147773230252111),(568,14430134434),(591,140754602877115),(595,846779546430947482),(610,1008922878186299481),(622,9408879919618994905257),(632,15436677241),(692,17047027838),(697,73753145984136000673587359),(757,12618117935304666701846),(798,475426708156490181922646114440),(861,12986944727088997507152),(862,11363487116369903132708),(874,3383643),(877,3416411),(880,3186967),(885,3186971),(890,14647174204573161676866),(895,3416373),(896,13423149177),(898,3547445),(909,17114341551),(910,113262516822174),(915,3252551),(925,27808540860932401333182484),(929,140753260740789),(939,3514721),(964,3800452668132514504777),(967,104466155479210),(1052,105564391481408),(1097,109964048605248),(1160,131956428709984),(1177,3383607),(1191,8523224523902394065032),(1195,17114734814),(1198,17114734782),(1199,1099007517198532786),(1211,3416405),(1216,4464526445387645911060),(1222,4464508415594027458596),(1228,1004406083547447455),(1237,9371950397727291392174),(1241,140202632241327),(1243,127008761372873),(1244,140754602877135),(1253,3383639),(1258,1153027620029718697),(1273,1153055659790966941),(1276,17047027771),(1305,15436415097),(1312,131953878622320),(1317,13691756731),(1328,1153054009718071465),(1335,12544222869869724082244),(1344,3579078225700204445769),(1360,127008023060646),(1371,1058461924466311335),(1413,12618117935304666701894),(1418,1693419986855043128),(1419,36573400640615595303673875),(1435,12544200349672429494291),(1473,1062978719843868847),(1475,139654083887225),(1484,15033172059),(1516,140754602959063),(1526,9003006503005659103389),(1555,1040455773703495846),(1567,71335294344894647226482863),(1597,972882535221813384),(1601,17114579137),(1604,131954281226304),(1622,16175079605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2172568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x18740ee80090cd9 0x2652582e905d6 0x26ac0f1815b1705 0x62408280390012) (w 0x2042f680251496 0xc2f6800b0006 0x403581fd0102 0x2401781fc8013)) (q (w 0xc040800100d6 0x408580028003 0xd1c00980148003 0x7dc130878f094e) (w 0xc04120866907ae 0x30c342862f0032 0x1a140f682670007 0x7aa004c001195a))) (q (q (w 0x14b43a1400b80e6 0x1a140048013823a 0x17141b240098002 0x3200ac0010032) (w 0x3241d78bed025a 0x73c31783010482 0x543418267001b 0xc0402040158002)) (q (w 0x62201cc62f0002 0x744238816d0202 0x904180862f12be 0x10601981be8077) (w 0x13e0088001002a 0x257c01d833902d5 0x1b44d982170c5e 0xc0412080e5093e)))) (q (q (q (w 0x6428689108077 0x5400080090066 0xa240c84057809e 0x16644af818d063a) (w 0x39431780190022 0x16e18080010482 0x2400080370029 0x16c1ec88a6806f)) (q (w 0x23400080190b32 0x272c23f80ab003a 0x2743b5876912ee 0xcc02b85cb006e) (w 0x760278001002a 0xcc00e803b0119 0xcc6448001002a 0x200ec0150002))) (q (q (w 0x7600e8015005a 0x400a80330015 0xadc04a400b803a 0x2c2c2f586bb06fa) (w 0x76286847d0a6e 0x18f2016c99901b9 0xde15f803f18f6 0x4a007c649001d)) (q (w 0x2a426240138d0a 0x4c008800b0172 0x2e00080150066 0x7b400180370531) (w 0x40098cad0d0a 0x3f42e380e909ca 0x32b4038800b195a 0x1a0c119801e8007))))) (q (q (q (q (w 0x39c540844d01fa 0x400c80110142 0x2009c00b0252 0xa1200ac00b0552) (w 0x82455b85e10836 0xf0c002857300b6 0x67c2d885af00f6 0x253c00a8599031a)) (q (w 0x3a401f82bf0c5e 0xc00080190026 0xf400a40038016 0xe0008003000b) (w 0xc00a803300e1 0x40f480038002 0x3a416380fc8027 0x5600c84dd0492))) (q (q (w 0xb3c0388683002d 0x4a407380150272 0x400880a10026 0x5600580030072) (w 0xa2c1d7845b0c19 0x4434181cf026e 0xa9c11f80010032 0x1e24074800300e6)) (q (w 0x14340cb80150132 0x400c80130252 0x2c00880a101ce 0x2c00a80990546) (w 0x1c42e382c88007 0x4e005800301fa 0x1c7409c8aa1059d 0x255c00681530086)))) (q (q (q (w 0x4c34189b912ba 0x2c00480030002 0x26dc019817c8013 0x400180090b32) (w 0x2e341849e8013 0x1600080090009 0x1412c829f0119 0x99a001c0030002)) (q (w 0x1600081b70336 0xe0c150807b0699 0x13c4272845d14c2 0x1a1404684391466) (w 0x232002c0050002 0x2f6400240098016 0x40f480010d0a 0x61c17b86bc800b))) (q (q (w 0x400282a8801b 0x140198084800b 0x192445f40058002 0x12c05186f48027) (w 0x26343ab82f70d76 0xe640108773030a 0x2c5429b80af073e 0x172c4c08167162e)) (q (w 0x14343d6889d119a 0x4c00acb990c92 0x40ab80190022 0x16a4001800501aa) (w 0x19240058174803f 0x400c801f04ce 0x400c8011001e 0x16ec00a400b800a)))))) (q (q (q (q (q (w 0x99a009c0d50026 0x6400880130012 0xc002800102ae 0x3c00c40098016) (w 0x400880050012 0x124051857e8013 0x1dcc3ab8027119e 0x25dc0d485c50a1a)) (q (w 0x152005c6350ed6 0x3e49982790b8a 0x21ac2e980d31069 0x124c066800f10ee) (w 0x9ec37087310016 0x172c0fd8093042a 0x1bfc3b4809f0352 0x25dc2868b1700a6))) (q (q (w 0x1d5c5cc81f10ed6 0x55c01986350ee6 0xcc0208c890032 0x2e019808d01aa) (w 0x2c02084c31221 0x400880090066 0x22fa004c003000a 0x1a0c01981ef05a2)) (q (w 0x4400085c51182 0x74467400b8012 0x6447281f1053e 0x17144e585a904e6) (w 0x1dcc3ab87690db6 0x3e31a876b12ee 0x227c44980971071 0x1c02007c0d5001e)))) (q (q (q (w 0x96412481ef002e 0xc002800f0d06 0x2e00580010012 0x401983c704cd) (w 0x2e0058009011a 0x2e4044829f1465 0x400880090016 0xf0c0324009800a)) (q (w 0x16640c685af068e 0x1d403886490222 0x8c17882f302d2 0x64084800d0d7a) (w 0x1c2005c0210dfe 0x3a4005800f812e 0x14c1ab8b3708fa 0x4a4286812112ee))) (q (q (w 0xbe439d400b8032 0x3fc2774013815e 0x1bac1dd864d06fe 0x3402582150e4e) (w 0x1ccc39e86d50e0a 0xfc1f4839514de 0x111422580c7075a 0x65c35d81bb092a)) (q (w 0x111c0f8812301ce 0x4a428681090026 0x4bc03885c701a6 0x16a400c80a10242) (w 0x3c074400d81fa 0x3414f80e701e6 0x3f400587410ea6 0x6409480a10a1a))))) (q (q (q (q (w 0x3601982e48017 0x55c005800f8032 0x1400480110006 0x114052400b8002) (w 0x55c0058007028e 0x3c04680010006 0x32a001c0090002 0x28405c808d0982)) (q (w 0x24001800d0252 0x400c8011000a 0xba408383388003 0x417f83310cd6) (w 0x77c0a882dc8007 0x190c4798071031a 0x5f4000869f11f6 0x80c03840058b8a))) (q (q (w 0xa3404883390002 0x2e1c002852d0002 0x6c09d4005811a 0x4162803f0456) (w 0x3440e48380800f 0xbbc10f82230bb6 0x417f866d006a 0x8c410281708013)) (q (w 0x93419c805f03ba 0x2e00082ff04c6 0x2401a80630209 0x85a004c00105fe) (w 0x275400182ef0446 0x186c00086510672 0xe00580090c3a 0xbbc01482230059)))) (q (q (q (w 0x417f8059021a 0x36004861d0c36 0xac13e8113042d 0x3418e8078801f) (w 0x187461f800f0442 0xc00486190c36 0xe00082ff0016 0x1bc002864500e2)) (q (w 0x2e1c2e28a410b8a 0x43438270800b 0x171400c83650013 0x85a002c08d000a) (w 0x16641418173184e 0x320c38d86870032 0xb644f9400b8002 0x3616985f9075e))) (q (q (w 0x8e2007c0fb0599 0x2008c00105fe 0x139400340138062 0x144043400782fa) (w 0x3dc0358007055a 0x1e00280010d3e 0x191c03a86450005 0x1c004800500d6)) (q (w 0x190c152806a8007 0x140018111000a 0x20c15c4003811a 0x1a7400640078002) (w 0x3c00040098002 0x3603880038006 0x32007c2af0021 0x91c0074007800e))))))) (q (q (q (q (w 0x1c081806a801f 0x1e000800d0d3a 0x24008c9f900ed 0x340198003005e) (w 0x5e001808a802b 0x560068033002a 0x1a74081800307e1 0x3c0038001001a)) (q (w 0x4006869d002a 0x140098016800f 0x3742208176801f 0x1c6c641895d067a) (w 0x400780171466 0x3e00280070006 0xc2e686431089 0x3c00c80030ad2))) (q (q (w 0x36c02382ec8027 0x187400082ff004a 0x4c00885ed0012 0xc00780190012) (w 0x261608005800a 0x4004808300e1 0xaa2004c0050006 0x2c11d400f800a)) (q (w 0x4e40038009001e 0x7e2002c0050006 0x20ec272800102ca 0x1400185cd0b96) (w 0x1407b8000800f 0x28ca003c0070582 0x40418003009a 0x4002869f000e)))) (w 0x1a 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2172568 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3986,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1102 70),Z1890,Z2817⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4079,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1356,(R (R Z2141 u41 41) u58 58),(R u126 Z3291 126)⟩,⟨(R Z602 u5 5),(R u126 Z1514 126),(R Z2323 u125 125),Z3566⟩,⟨(R u50 Z854 50),(R (R Z1661 u41 41) u49 49),(R Z2458 u64 64),Z3881⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4004,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1158 u119 119),(R u70 Z1947 70),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z405 65),Z4099,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1388,Z2201,Z3307⟩,⟨(R u6 Z650 6),Z1540,(R u126 Z2361 126),Z3623⟩,⟨Z916,Z1720,(R u121 Z2532 121),Z3920⟩⟩,⟨⟨⟨Z190,Z4040,Z190,Z190⟩,(R u121 Z1249 121),(R u71 Z2002 71),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u76 Z463 76),Z4119,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1416,Z2234,Z3341⟩,⟨(R u71 Z714 71),Z1572,Z2388,Z3718⟩,⟨Z952,Z1774,(R u52 Z2652 52),Z3947⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4059,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1303,Z2061,(R u126 Z3203 126)⟩,⟨⟨(R u76 Z556 76),Z4141,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1466,(R u76 Z2265 76),Z3422⟩,⟨(R u76 Z778 76),(R Z1613 u64 64),Z2419,Z3823⟩,⟨Z1043,Z1827,(R (R Z2748 u119 119) u125 125),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1116 7),(R Z1901 u69 69),Z2859⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4084,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1371 u123 123),Z2165,Z3295⟩,⟨Z612,Z1519,(R Z2328 u125 125),Z3574⟩,⟨Z872,(R u65 Z1676 65),Z2464,Z3898⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4008,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1186,Z1952,(R u121 Z2975 121)⟩,⟨⟨Z417,Z4104,Z417,Z417⟩,(R u76 Z1404 76),Z2214,Z3315⟩,⟨(R u70 Z664 70),Z1547,(R u126 Z2367 126),Z3647⟩,⟨Z928,(R Z1742 u114 114),Z2594,Z3927⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4045,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u121 Z1257 121),Z2022,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z493,Z4124,Z493,Z493⟩,(R u76 Z1420 76),Z2251,Z3375⟩,⟨(R u71 Z723 71),Z1578,Z2394,Z3733⟩,⟨Z983,Z1780,(R u52 (R u50 Z2660 50) 52),Z3952⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4064,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1317,(R u121 Z2098 121),(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨(R u76 Z564 76),Z4146,(R u76 Z564 76),(R u76 Z564 76)⟩,(R Z1477 u125 125),(R u76 Z2269 76),Z3430⟩,⟨Z792,Z1623,Z2424,Z3858⟩,⟨(R Z1053 u69 69),(R Z1848 u116 116),Z2753,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3994,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1129 7),(R u6 Z1918 6),(R (R Z2908 u116 116) u119 119)⟩,⟨⟨Z368,Z4089,Z368,Z368⟩,Z1375,Z2169,Z3299⟩,⟨Z619,(R u126 Z1525 126),Z2334,Z3591⟩,⟨(R Z894 u114 114),(R u65 Z1685 65),Z2483,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4014,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1200,(R u7 Z1976 7),(R u121 Z2982 121)⟩,⟨⟨(R Z442 u12 12),Z4109,(R Z442 u12 12),(R Z442 u12 12)⟩,Z1408,(R Z2222 u123 123),Z3320⟩,⟨(R u70 Z673 70),Z1563,(R u126 Z2374 126),Z3690⟩,⟨Z937,Z1751,(R (R (R Z2642 u116 116) u119 119) u123 123),Z3932⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4050,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1263,Z2038,(R u126 Z3195 126)⟩,⟨⟨(R u76 Z503 76),Z4129,(R u76 Z503 76),(R u76 Z503 76)⟩,(R Z1449 u25 25),(R u76 Z2256 76),Z3384⟩,⟨(R u71 Z730 71),Z1586,Z2410,Z3758⟩,⟨(R Z1002 u116 116),Z1789,(R u52 Z2664 52),Z3956⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4068,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1321,(R u121 Z2106 121),(R u61 Z3227 61)⟩,⟨⟨(R u76 Z569 76),Z4157,(R u76 Z569 76),(R u76 Z569 76)⟩,Z1481,Z2303,Z3500⟩,⟨(R u65 Z826 65),Z1634,Z2430,Z3862⟩,⟨(R u70 Z1086 70),Z1852,Z2783,Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3998,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1144 71),(R u70 Z1940 70),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z396 65),Z4093,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1380,(R (R Z2194 u41 41) u59 59),(R u126 Z3303 126)⟩,⟨(R Z628 u69 69),Z1535,(R Z2354 u62 62),Z3616⟩,⟨Z903,(R u50 Z1701 50),(R u121 Z2525 121),Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4035,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1210,(R u71 Z1991 71),(R (R Z3099 u116 116) u123 123)⟩,⟨⟨Z454,Z4114,Z454,Z454⟩,Z1412,Z2226,Z3333⟩,⟨(R u70 Z679 70),Z1567,Z2384,Z3712⟩,⟨Z947,Z1763,(R u52 (R u50 Z2648 50) 52),Z3938⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4054,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1293 u25 25) u58 58),Z2048,(R u126 Z3199 126)⟩,⟨⟨(R u76 Z510 76),Z4135,(R u76 Z510 76),(R u76 Z510 76)⟩,Z1459,Z2260,Z3390⟩,⟨Z755,Z1608,Z2414,Z3763⟩,⟨Z1035,Z1800,Z2733,Z3960⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4074,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1345 u25 25) u59 59),Z2117,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨⟨(R u76 Z577 76),Z4162,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1493,Z2309,Z3548⟩,⟨(R u65 Z835 65),Z1638,Z2434,Z3867⟩,⟨(R u70 Z1095 70),Z1883,(R u126 Z2794 126),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3987,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1103 70),Z1892,Z2823⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4080,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1360,Z2161,(R u126 Z3292 126)⟩,⟨(R Z604 u5 5),(R u126 Z1516 126),(R Z2325 u125 125),Z3569⟩,⟨Z856,(R u65 Z1670 65),(R Z2460 u64 64),Z3883⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4005,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1163,(R u70 Z1949 70),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z409 65),Z4101,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1390,Z2203,Z3308⟩,⟨(R u6 Z651 6),Z1541,Z2362,Z3642⟩,⟨Z921,Z1721,(R Z2537 u114 114),Z3921⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4042,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u121 Z1251 121),(R Z2005 u119 119),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z472,Z4120,Z472,Z472⟩,(R u76 Z1417 76),Z2235,Z3355⟩,⟨(R u71 Z717 71),Z1573,Z2389,Z3719⟩,⟨(R u52 Z958 52),Z1775,(R u52 Z2656 52),Z3948⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4060,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1307,Z2063,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z557 76),Z4142,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1468,Z2266,Z3424⟩,⟨Z781,Z1616,Z2420,Z3825⟩,⟨Z1045,Z1830,(R (R Z2750 u119 119) u125 125),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1118 7),(R Z1902 u69 69),Z2905⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4085,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1372 u123 123),Z2166,Z3296⟩,⟨Z613,(R u126 Z1520 126),Z2329,Z3575⟩,⟨Z873,(R u65 Z1679 65),Z2468,Z3901⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4009,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1194,Z1958,(R u121 Z2976 121)⟩,⟨⟨Z421,Z4105,Z421,Z421⟩,Z1405,(R Z2217 u123 123),Z3317⟩,⟨(R u70 Z667 70),Z1552,(R u126 Z2369 126),Z3651⟩,⟨Z929,(R Z1744 u114 114),Z2613,Z3928⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4047,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1258 121),Z2025,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R Z495 u12 12),Z4126,(R Z495 u12 12),(R Z495 u12 12)⟩,(R u76 Z1421 76),Z2252,Z3376⟩,⟨(R u71 Z726 71),Z1579,Z2399,Z3735⟩,⟨Z998,Z1783,(R u52 (R u50 Z2661 50) 52),Z3953⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4065,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1318,(R u121 Z2100 121),(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R u76 Z565 76),Z4153,(R u76 Z565 76),(R u76 Z565 76)⟩,(R Z1478 u125 125),Z2270,Z3441⟩,⟨(R u1 Z795 1),Z1626,Z2425,Z3859⟩,⟨(R u6 Z1060 6),(R Z1849 u116 116),(R u50 Z2754 50),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3995,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1130 7),(R u6 Z1920 6),(R Z2909 u119 119)⟩,⟨⟨(R u1 Z370 1),Z4090,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1376,Z2170,Z3300⟩,⟨Z622,(R u126 Z1526 126),Z2336,Z3613⟩,⟨(R Z896 u114 114),Z1687,Z2484,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4032,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1202,(R u7 Z1977 7),Z3052⟩,⟨⟨(R u76 Z448 76),Z4110,(R u76 Z448 76),(R u76 Z448 76)⟩,(R u76 Z1409 76),Z2223,Z3321⟩,⟨(R u70 Z674 70),Z1564,Z2377,Z3707⟩,⟨Z939,Z1754,(R (R Z2644 u116 116) u123 123),Z3933⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4051,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1269,Z2042,(R u126 Z3196 126)⟩,⟨⟨(R u76 Z504 76),Z4131,(R u76 Z504 76),(R u76 Z504 76)⟩,Z1455,Z2257,Z3385⟩,⟨(R u71 Z732 71),Z1587,Z2411,Z3759⟩,⟨(R Z1003 u116 116),Z1794,(R u52 Z2665 52),Z3957⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4071,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1322,(R u121 Z2107 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u76 Z572 76),Z4158,(R u76 Z572 76),(R u76 Z572 76)⟩,Z1482,Z2304,Z3505⟩,⟨(R u65 Z830 65),Z1635,Z2431,Z3863⟩,⟨(R u70 Z1089 70),(R Z1875 u5 5),(R u126 Z2787 126),Z3977⟩⟩⟩,⟨⟨⟨⟨Z35,Z3999,Z35,Z35⟩,(R u71 Z1148 71),(R u70 Z1941 70),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z399 65),Z4096,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1382,(R Z2195 u59 59),(R u126 Z3304 126)⟩,⟨(R Z631 u69 69),Z1537,Z2356,Z3618⟩,⟨Z907,Z1704,(R u121 Z2528 121),Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4036,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1212,(R u71 Z1993 71),(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z457,Z4115,Z457,Z457⟩,(R u76 Z1413 76),Z2228,Z3335⟩,⟨Z682,Z1569,Z2385,Z3713⟩,⟨Z948,Z1769,(R u52 (R u50 Z2649 50) 52),Z3942⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4055,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1295 u58 58),Z2049,(R u126 Z3200 126)⟩,⟨⟨Z516,Z4136,Z516,Z516⟩,Z1460,(R u76 Z2262 76),Z3410⟩,⟨(R u76 Z771 76),(R Z1609 u64 64),Z2415,Z3776⟩,⟨Z1037,Z1804,Z2736,Z3961⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4076,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1346 u25 25) u59 59),Z2135,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u76 Z578 76),Z4164,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1509,Z2311,Z3550⟩,⟨(R u65 Z837 65),Z1639,Z2435,Z3868⟩,⟨(R u70 Z1097 70),Z1884,(R Z2802 u114 114),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3988,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1105,Z1895,Z2824⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4081,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1365,Z2163,(R u126 Z3293 126)⟩,⟨Z607,(R u126 Z1517 126),(R Z2326 u125 125),Z3570⟩,⟨(R u50 Z860 50),(R u65 Z1673 65),(R Z2461 u64 64),Z3886⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4006,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1178,(R u70 Z1950 70),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R u65 Z411 65),Z4102,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1393,Z2209,Z3309⟩,⟨(R u6 Z653 6),Z1543,(R u126 Z2363 126),Z3644⟩,⟨Z925,Z1724,(R u52 (R u50 Z2557 50) 52),Z3922⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4043,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u121 Z1252 121),Z2011,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z474,Z4122,Z474,Z474⟩,(R u76 Z1418 76),Z2237,Z3372⟩,⟨(R u71 Z720 71),Z1575,Z2390,Z3722⟩,⟨Z978,Z1777,(R u52 (R u50 Z2658 50) 52),Z3949⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4062,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1312,(R u121 Z2093 121),(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R u76 Z560 76),Z4143,(R u76 Z560 76),(R u76 Z560 76)⟩,Z1471,(R u76 Z2267 76),Z3425⟩,⟨(R u76 Z784 76),Z1618,Z2421,Z3830⟩,⟨Z1048,(R Z1846 u116 116),(R Z2751 u125 125),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1120 7),Z1905,(R (R Z2906 u116 116) u119 119)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4086,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1373 u123 123),Z2167,Z3297⟩,⟨Z616,(R u126 Z1522 126),Z2330,Z3578⟩,⟨Z876,(R u65 Z1681 65),Z2473,Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1196,(R u7 Z1965 7),(R u126 (R u121 Z2978 121) 126)⟩,⟨⟨Z431,Z4107,Z431,Z431⟩,Z1406,(R Z2219 u123 123),Z3318⟩,⟨(R u70 Z668 70),Z1561,(R u126 Z2371 126),Z3656⟩,⟨Z931,Z1746,Z2636,Z3929⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4048,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1260 121),Z2028,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R Z496 u12 12),Z4127,(R Z496 u12 12),(R Z496 u12 12)⟩,Z1423,(R u76 Z2253 76),Z3378⟩,⟨(R u71 Z727 71),Z1581,Z2401,Z3746⟩,⟨(R Z1000 u116 116),Z1784,(R u52 (R u50 Z2662 50) 52),Z3954⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4066,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1319,(R u121 Z2102 121),(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R u76 Z566 76),Z4154,(R u76 Z566 76),(R u76 Z566 76)⟩,(R Z1479 u125 125),Z2276,Z3443⟩,⟨(R u65 Z821 65),Z1629,Z2427,Z3860⟩,⟨(R u6 Z1069 6),(R Z1850 u116 116),(R u126 Z2781 126),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3996,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1139 71),(R u70 Z1935 70),(R (R Z2910 u116 116) u119 119)⟩,⟨⟨(R u1 Z379 1),Z4091,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1377,(R (R Z2191 u41 41) u59 59),(R u126 Z3301 126)⟩,⟨Z625,Z1528,Z2340,Z3614⟩,⟨Z898,Z1693,Z2486,Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4033,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1204,(R u7 Z1978 7),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u76 Z450 76),Z4112,(R u76 Z450 76),(R u76 Z450 76)⟩,Z1410,Z2224,Z3328⟩,⟨(R u70 Z676 70),Z1565,Z2382,Z3708⟩,⟨Z942,Z1757,(R (R (R Z2645 u116 116) u119 119) u123 123),Z3934⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4052,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1291 u25 25) u58 58),Z2043,(R u126 Z3197 126)⟩,⟨⟨(R u76 Z506 76),Z4132,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1456,(R u76 Z2258 76),Z3386⟩,⟨Z739,Z1590,Z2412,Z3760⟩,⟨Z1032,Z1798,(R u52 Z2667 52),Z3958⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4072,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1339,(R u121 Z2109 121),Z3247⟩,⟨⟨(R u76 Z574 76),Z4159,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1483,Z2306,Z3546⟩,⟨(R u65 Z832 65),Z1636,Z2432,Z3864⟩,⟨(R u70 Z1091 70),Z1880,(R u126 Z2788 126),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4000,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1150 71),(R u70 Z1944 70),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z402 65),Z4097,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1384,(R (R Z2196 u41 41) u59 59),(R u126 Z3305 126)⟩,⟨(R u6 Z644 6),Z1538,(R u126 Z2358 126),Z3619⟩,⟨Z909,(R u50 Z1707 50),(R u121 Z2529 121),Z3916⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4038,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1213,(R u71 Z1997 71),(R Z3101 u123 123)⟩,⟨⟨(R u76 Z459 76),Z4117,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1414,Z2229,Z3337⟩,⟨Z686,Z1570,Z2386,Z3715⟩,⟨Z950,Z1772,(R u52 (R u50 Z2650 50) 52),Z3945⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4057,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1296,Z2054,(R u126 Z3201 126)⟩,⟨⟨Z526,Z4137,Z526,Z526⟩,Z1462,Z2263,Z3415⟩,⟨(R u76 Z772 76),(R Z1610 u64 64),Z2416,Z3780⟩,⟨Z1039,Z1821,Z2745,Z3962⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4077,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1347 u59 59),(R (R Z2138 u41 41) u58 58),(R (R Z3262 u119 119) u123 123)⟩,⟨⟨(R u76 Z579 76),Z4166,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1510,Z2313,Z3563⟩,⟨Z840,(R u1 Z1644 1),Z2439,Z3875⟩,⟨(R u70 Z1099 70),Z1886,Z2808,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3989,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1110,(R Z1900 u69 69),Z2829⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4082,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1370 u123 123),Z2164,(R u126 Z3294 126)⟩,⟨Z609,Z1518,(R Z2327 u125 125),Z3572⟩,⟨(R u50 Z863 50),(R u65 Z1675 65),Z2462,Z3897⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4007,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1181,(R u70 Z1951 70),(R u126 (R u121 Z2973 121) 126)⟩,⟨⟨(R u65 Z412 65),Z4103,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1403,Z2211,Z3310⟩,⟨(R u70 Z661 70),Z1544,(R u126 Z2365 126),Z3645⟩,⟨Z926,Z1730,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3924⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4044,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u121 Z1255 121),Z2019,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z490,Z4123,Z490,Z490⟩,Z1419,Z2240,Z3373⟩,⟨(R u71 Z721 71),Z1576,Z2392,Z3724⟩,⟨Z979,Z1778,(R u52 (R u50 Z2659 50) 52),Z3950⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4063,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1316,(R u121 Z2096 121),(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨(R u76 Z563 76),Z4144,(R u76 Z563 76),(R u76 Z563 76)⟩,(R Z1476 u125 125),(R u76 Z2268 76),Z3427⟩,⟨Z789,Z1622,Z2422,Z3854⟩,⟨(R Z1051 u69 69),Z1847,(R (R Z2752 u119 119) u125 125),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3993,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1127 7),(R u6 Z1909 6),(R (R Z2907 u116 116) u119 119)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4087,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1374 u123 123),Z2168,Z3298⟩,⟨Z618,(R u126 Z1523 126),Z2331,Z3579⟩,⟨Z882,(R u65 Z1682 65),Z2482,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4013,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1198,(R u7 Z1967 7),(R u126 (R u121 Z2979 121) 126)⟩,⟨⟨Z440,Z4108,Z440,Z440⟩,(R u76 Z1407 76),(R Z2220 u123 123),Z3319⟩,⟨(R u70 Z670 70),Z1562,(R u126 Z2372 126),Z3663⟩,⟨Z933,Z1748,(R (R (R Z2641 u116 116) u119 119) u123 123),Z3930⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4049,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1261 121),Z2034,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨(R u76 Z501 76),Z4128,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1428,Z2254,Z3382⟩,⟨(R u71 Z729 71),Z1585,Z2409,Z3756⟩,⟨(R Z1001 u116 116),Z1786,(R u52 (R u50 Z2663 50) 52),Z3955⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4067,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1320,(R u121 Z2104 121),Z3211⟩,⟨⟨(R u76 Z568 76),Z4155,(R u76 Z568 76),(R u76 Z568 76)⟩,(R Z1480 u125 125),(R Z2298 u41 41),Z3446⟩,⟨(R u65 Z824 65),Z1633,Z2429,Z3861⟩,⟨(R u6 Z1074 6),(R Z1851 u116 116),Z2782,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3997,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1142 71),(R u70 Z1938 70),(R Z2911 u116 116)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4092,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1379,(R (R Z2193 u41 41) u59 59),(R u126 Z3302 126)⟩,⟨(R Z627 u69 69),Z1534,Z2342,Z3615⟩,⟨Z900,Z1698,Z2487,Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4034,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1207,(R u71 Z1988 71),Z3097⟩,⟨⟨(R u76 Z451 76),Z4113,(R u76 Z451 76),(R u76 Z451 76)⟩,(R u76 Z1411 76),Z2225,Z3331⟩,⟨(R u70 Z677 70),Z1566,Z2383,Z3710⟩,⟨Z945,Z1760,(R (R Z2646 u119 119) u123 123),Z3937⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4053,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1292 u25 25) u58 58),Z2045,(R u126 Z3198 126)⟩,⟨⟨(R u76 Z507 76),Z4134,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1457,(R u76 Z2259 76),Z3388⟩,⟨Z749,Z1601,Z2413,Z3762⟩,⟨Z1034,Z1799,Z2700,Z3959⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4073,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1344 u25 25) u59 59),Z2112,(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,⟨⟨(R u76 Z575 76),Z4161,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1492,Z2307,Z3547⟩,⟨(R u65 Z834 65),Z1637,Z2433,Z3866⟩,⟨(R u70 Z1093 70),Z1881,(R u126 Z2793 126),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4003,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1153 71),(R u70 Z1946 70),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z403 65),Z4098,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1386,Z2197,(R u126 Z3306 126)⟩,⟨(R u6 Z648 6),Z1539,Z2360,Z3620⟩,⟨Z913,(R u50 Z1710 50),(R u121 Z2531 121),Z3918⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4039,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u121 Z1246 121),(R u71 Z1999 71),(R (R Z3102 u116 116) u123 123)⟩,⟨⟨(R u76 Z460 76),Z4118,(R u76 Z460 76),(R u76 Z460 76)⟩,(R u76 Z1415 76),Z2231,Z3339⟩,⟨(R u7 Z706 7),Z1571,Z2387,Z3716⟩,⟨Z951,Z1773,(R u52 (R u50 Z2651 50) 52),Z3946⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4058,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1301,Z2059,(R u126 Z3202 126)⟩,⟨⟨(R u76 Z554 76),Z4139,(R u76 Z554 76),(R u76 Z554 76)⟩,Z1465,(R u76 Z2264 76),Z3417⟩,⟨(R u76 Z777 76),(R Z1612 u64 64),Z2418,Z3820⟩,⟨Z1041,Z1826,(R (R Z2747 u119 119) u125 125),Z3963⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4078,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1349,(R (R Z2140 u41 41) u58 58),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨(R Z601 u5 5),(R u126 Z1511 126),Z2315,Z3564⟩,⟨Z845,(R u1 Z1653 1),(R Z2456 u64 64),Z3880⟩,⟨(R u70 Z1100 70),Z1889,Z2811,Z3985⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
