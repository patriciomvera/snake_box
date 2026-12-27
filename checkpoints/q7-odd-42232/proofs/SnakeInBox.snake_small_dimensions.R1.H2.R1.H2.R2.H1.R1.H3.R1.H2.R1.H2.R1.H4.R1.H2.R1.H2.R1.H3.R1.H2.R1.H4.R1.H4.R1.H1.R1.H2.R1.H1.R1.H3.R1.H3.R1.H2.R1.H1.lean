import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s1859804 : Store4 := (node (node (node (node (node (lf 286739) (lf 103916399665309) (lf 69826572574827) (lf 286739)) (node (lf 14832345243) (lf 14161633475) (lf 140754603065534) (lf 14832345243)) (node (lf 8560118009301034107016) (lf 1794259) (lf 3539307) (lf 8560118009301034107016)) (node (lf 846777897163571348) (lf 1585317652275527712) (lf 131953878499386) (lf 846777897163571348))) (node (node (lf 1433759) (lf 35738356244527) (lf 9372026984762365821102) (lf 1433759)) (node (lf 14966579351) (lf 99135754527527676485877768) (lf 3219847) (lf 14966579351)) (node (lf 11611234469) (lf 1777753) (lf 3539325) (lf 11611234469)) (node (lf 31339772715033) (lf 127558517047462) (lf 1785946) (lf 31339772715033))) (node (node (lf 85772108734610) (lf 105015911309471) (lf 1728691) (lf 85772108734610)) (node (lf 3020234789) (lf 129207314768067) (lf 3391797) (lf 3020234789)) (node (lf 12819226795) (lf 122610245066907) (lf 105564391079976) (lf 12819226795)) (node (lf 136902151184565) (lf 1117024664621220008) (lf 139654889193596) (lf 136902151184565))) (node (node (lf 7969822190145161576584) (lf 141300197744829) (lf 208915598770236) (lf 7969822190145161576584)) (node (lf 12282290339) (lf 8707854109071898132676) (lf 3359067) (lf 12282290339)) (node (lf 1080961229026328744) (lf 1826911) (lf 131953475846196) (lf 1080961229026328744)) (node (lf 855787295844221098) (lf 8389501035) (lf 855787295844221098) (lf 855787295844221098)))) (node (node (node (lf 1597603) (lf 106115557138605) (lf 17114734831) (lf 1597603)) (node (lf 12684861589) (lf 112163609419970) (lf 141304359002353) (lf 12684861589)) (node (lf 58827831861283) (lf 14698569875) (lf 3441009) (lf 58827831861283)) (node (lf 105015777091751) (lf 15772442819) (lf 1572928) (lf 105015777091751))) (node (node (lf 1812111379) (lf 34638576148511) (lf 13577312605488510992432) (lf 1812111379)) (node (lf 106113677893785) (lf 114912455614601) (lf 3482023) (lf 106113677893785)) (node (lf 12685025453) (lf 16711884953) (lf 3506559) (lf 12685025453)) (node (lf 35737953443865) (lf 7584161865) (lf 2064508) (lf 35737953443865))) (node (node (lf 10671562903) (lf 140200551833775) (lf 1040439) (lf 10671562903)) (node (lf 99517413499043) (lf 1679437) (lf 3359035) (lf 99517413499043)) (node (lf 16040583343) (lf 999920078253801626) (lf 128654135607336) (lf 16040583343)) (node (lf 136902151184537) (lf 1630363545496281130) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 102815008792731) (lf 7121298999747529801888) (lf 141304224653533) (lf 102815008792731)) (node (lf 89464347826477860678565896) (lf 14966972619) (lf 3408225) (lf 89464347826477860678565896)) (node (lf 12148170915) (lf 14967070927) (lf 102266795671606) (lf 12148170915)) (node (lf 855786745484361882) (lf 139104396091627) (lf 855786745484361882) (lf 855786745484361882)))) (node (node (node (lf 13423018121) (lf 139101174472861) (lf 140203907735727) (lf 13423018121)) (node (lf 2214846491) (lf 179225630400578) (lf 141304224751857) (lf 2214846491)) (node (lf 129205167038635) (lf 14967054487) (lf 3449251) (lf 129205167038635)) (node (lf 828762948696850582) (lf 195720318353444) (lf 138551351017536) (lf 828762948696850582))) (node (node (lf 10403111059) (lf 106115691405471) (lf 9445818464107210014928) (lf 10403111059)) (node (lf 11476967587) (lf 8560262142083443769540) (lf 3260685) (lf 11476967587)) (node (lf 15906349229) (lf 52233044189211) (lf 100065759117336) (lf 15906349229)) (node (lf 136901614297269) (lf 16712081641) (lf 136355146301546) (lf 136901614297269))) (node (node (lf 12282224791) (lf 9371810785588483047582) (lf 136904835801273) (lf 12282224791)) (node (lf 98967590576290) (lf 14832738507) (lf 3440961) (lf 98967590576290)) (node (lf 35737416605737) (lf 8389369947) (lf 139649252048936) (lf 35737416605737)) (node (lf 1414164371881812010) (lf 130307900334251) (lf 1414164371881812010) (lf 1414164371881812010))) (node (node (lf 120409073868947) (lf 9445602263833815416992) (lf 140754468700348) (lf 120409073868947)) (node (lf 128104447402121) (lf 16040845519) (lf 3514795) (lf 128104447402121)) (node (lf 12282388627) (lf 140202699612319) (lf 128655075131446) (lf 12282388627)) (node (lf 68723570860085) (lf 139104127639725) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 1679517) (lf 9298023808194401632412) (lf 140203773485263) (lf 1679517)) (node (lf 10671579287) (lf 13893165251) (lf 1157564759124410608) (lf 10671579287)) (node (lf 837765199746654370) (lf 122060287918230) (lf 3416479) (lf 837765199746654370)) (node (lf 31339772813353) (lf 15235342503) (lf 128656283091016) (lf 31339772813353))) (node (node (lf 1243008891927830546) (lf 140200686117047) (lf 9445818464106941382832) (lf 1243008891927830546)) (node (lf 12013854883) (lf 120410416455883) (lf 3277077) (lf 12013854883)) (node (lf 11879702695) (lf 122610379350219) (lf 128653061865496) (lf 11879702695)) (node (lf 136901614297257) (lf 16712016041) (lf 138554572243056) (lf 136901614297257))) (node (node (lf 101715094462601) (lf 11806208975238779568160) (lf 136904768684216) (lf 101715094462601)) (node (lf 100617059377319) (lf 15906513101) (lf 3547567) (lf 100617059377319)) (node (lf 106114751783081) (lf 138553297944780) (lf 109963242962996) (lf 106114751783081)) (node (lf 103916399648923) (lf 1071985919098699946) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 6241361941) (lf 15235326147) (lf 141304358887647) (lf 6241361941)) (node (lf 8560118009301034123428) (lf 114912791199944) (lf 3457381) (lf 8560118009301034123428)) (node (lf 1387141674337476644) (lf 1585318752055656528) (lf 139650191573046) (lf 1387141674337476644)) (node (lf 106115557187757) (lf 1135039063399415980) (lf 106115557187757) (lf 106115557187757))))) (node (node (node (node (lf 141841429446674) (lf 139100906021045) (lf 62129856929871) (lf 141841429446674)) (node (lf 10805813397) (lf 8338874188302428700867) (lf 140754602934462) (lf 10805813397)) (node (lf 1400875) (lf 1728707) (lf 3285391) (lf 1400875)) (node (lf 828761849185206420) (lf 1925347) (lf 136351925076026) (lf 828761849185206420))) (node (node (lf 1695903) (lf 69823350956091) (lf 1974385) (lf 1695903)) (node (lf 14966841503) (lf 99135754527527676485861384) (lf 3227907) (lf 14966841503)) (node (lf 12684992683) (lf 5973286937) (lf 3359103) (lf 12684992683)) (node (lf 35737953542185) (lf 130857454583974) (lf 1917034) (lf 35737953542185))) (node (node (lf 98966516703378) (lf 140200551866551) (lf 15168323762) (lf 98966516703378)) (node (lf 3557105701) (lf 981897982156300482) (lf 3424565) (lf 3557105701)) (node (lf 16040452267) (lf 122610245001371) (lf 109962437656616) (lf 16040452267)) (node (lf 136901614280873) (lf 1925227) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 1269787) (lf 141300197744817) (lf 208915598639164) (lf 1269787)) (node (lf 12282355879) (lf 14966989007) (lf 3391835) (lf 12282355879)) (node (lf 1080969475564880044) (lf 6376087631) (lf 136351522422836) (lf 1080969475564880044)) (node (lf 855787295844221082) (lf 7315742765) (lf 855787295844221082) (lf 855787295844221082)))) (node (node (node (lf 13020446866) (lf 106115557138589) (lf 16175194319) (lf 13020446866)) (node (lf 14832345237) (lf 13423386818) (lf 141304359002305) (lf 14832345237)) (node (lf 10994736874783114616866) (lf 14967054547) (lf 3457393) (lf 10994736874783114616866)) (node (lf 105015642742935) (lf 15772442787) (lf 119859653066816) (lf 105015642742935))) (node (node (lf 10134659219) (lf 69823216705591) (lf 13577312605488242360368) (lf 10134659219)) (node (lf 88521290514584) (lf 128106595147913) (lf 3547567) (lf 88521290514584)) (node (lf 15906250925) (lf 136903761928345) (lf 3539327) (lf 15906250925)) (node (lf 106115288719541) (lf 7584161833) (lf 2080894) (lf 106115288719541))) (node (node (lf 12282175639) (lf 140200551833759) (lf 141303956185305) (lf 12282175639)) (node (lf 99517413531813) (lf 7315628109) (lf 3391803) (lf 99517413531813)) (node (lf 1450033) (lf 990912328639266970) (lf 131952670539816) (lf 1450033)) (node (lf 136901614182553) (lf 1630362445917274154) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 120409073885339) (lf 9445602264933595545776) (lf 139104127525053) (lf 120409073885339)) (node (lf 97318121824421) (lf 16040714443) (lf 3440993) (lf 97318121824421)) (node (lf 12148170899) (lf 17114587355) (lf 105565330604086) (lf 12148170899)) (node (lf 1548349) (lf 132507057873101) (lf 1548349) (lf 1548349)))) (node (node (node (lf 13423149193) (lf 139100905971885) (lf 17114718443) (lf 13423149193)) (node (lf 10805829787) (lf 13490512067) (lf 141304224751809) (lf 10805829787)) (node (lf 102816082649251) (lf 14967005383) (lf 3219847) (lf 102816082649251)) (node (lf 855784546461073558) (lf 15638225095) (lf 139650862661696) (lf 855784546461073558))) (node (node (lf 12013723795) (lf 140200686117051) (lf 9445818464107210014896) (lf 12013723795)) (node (lf 12013838499) (lf 8560262138234951729288) (lf 3293453) (lf 12013838499)) (node (lf 8707709976289488486564) (lf 1558297154291458122) (lf 105563317338136) (lf 8707709976289488486564)) (node (lf 106115288719529) (lf 16175145161) (lf 138554169589866) (lf 106115288719529))) (node (node (lf 819742003801809042) (lf 9371806279240076607646) (lf 140754200363224) (lf 819742003801809042)) (node (lf 98967590600869) (lf 15906480331) (lf 3473729) (lf 98967590600869)) (node (lf 62126769446957) (lf 6241869853) (lf 100067638165556) (lf 62126769446957)) (node (lf 1414164371881811994) (lf 1071986469458690250) (lf 1414164371881811994) (lf 1414164371881811994))) (node (node (lf 837756402579759250) (lf 4765294659) (lf 1153060608667254972) (lf 837756402579759250)) (node (lf 97318121808009) (lf 8781650092566125297862) (lf 3539297) (lf 97318121808009)) (node (lf 12550824099) (lf 17114587343) (lf 131953610063926) (lf 12550824099)) (node (lf 68723839311925) (lf 139104396091597) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 1679533) (lf 9298023808193998979228) (lf 140203773485231) (lf 1679533)) (node (lf 12819095707) (lf 1630403) (lf 1157564759124410560) (lf 12819095707)) (node (lf 1053937981860438178) (lf 118761350283414) (lf 3441021) (lf 1053937981860438178)) (node (lf 31339772813337) (lf 16040648871) (lf 131954818023496) (lf 31339772813337))) (node (node (lf 99516071190675) (lf 140200686117039) (lf 9445818463007429755056) (lf 99516071190675)) (node (lf 15235113123) (lf 120410282221763) (lf 3424553) (lf 15235113123)) (node (lf 12819243183) (lf 122610379350171) (lf 131951596797976) (lf 12819243183)) (node (lf 136901614297241) (lf 15638012073) (lf 139654083887216) (lf 136901614297241))) (node (node (lf 119309428007061) (lf 11806208975238779502624) (lf 1153058409375531192) (lf 119309428007061)) (node (lf 11745435815) (lf 14832738501) (lf 3227975) (lf 11745435815)) (node (lf 132504104607919) (lf 121510666272924) (lf 1474612) (lf 132504104607919)) (node (lf 105015911276699) (lf 1941613) (lf 105015911276699) (lf 105015911276699))) (node (node (lf 10805813403) (lf 13624729795) (lf 141304358887615) (lf 10805813403)) (node (lf 8560081976655523119240) (lf 131955422773452) (lf 3539301) (lf 8560081976655523119240)) (node (lf 1387141674136010772) (lf 1585318752055656480) (lf 105565599039546) (lf 1387141674136010772)) (node (lf 106115557187741) (lf 1080994218401956012) (lf 106115557187741) (lf 106115557187741))))) (node (node (node (node (lf 1335443) (lf 139100906021037) (lf 62129856929839) (lf 1335443)) (node (lf 12684894365) (lf 1613893) (lf 140203706269886) (lf 12684894365)) (node (lf 58827831877675) (lf 1728659) (lf 3375473) (lf 58827831877675)) (node (lf 846776247694688404) (lf 1859779) (lf 139650460008506) (lf 846776247694688404))) (node (node (lf 1695919) (lf 69823350956087) (lf 62129856716849) (lf 1695919)) (node (lf 4362346521) (lf 128106595147973) (lf 3416479) (lf 4362346521)) (node (lf 15906218155) (lf 16711885001) (lf 3383707) (lf 15906218155)) (node (lf 35737953542169) (lf 130857051930790) (lf 1966192) (lf 35737953542169))) (node (node (lf 98966516727957) (lf 140200551866543) (lf 1040505) (lf 98966516727957)) (node (lf 95119098552483) (lf 1053955576194228418) (lf 3473717) (lf 95119098552483)) (node (lf 12819226791) (lf 999920078253867210) (lf 1376296) (lf 12819226791)) (node (lf 136901614280857) (lf 61030076604459) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 50031738724379) (lf 141300197744801) (lf 1711436585126035516) (lf 50031738724379)) (node (lf 819750800968704162) (lf 16040730831) (lf 3318163) (lf 819750800968704162)) (node (lf 12282405043) (lf 8523604059) (lf 138550545711156) (lf 12282405043)) (node (lf 855787295844155546) (lf 8389533805) (lf 855787295844155546) (lf 855787295844155546)))) (node (node (node (lf 40134926082057) (lf 139101174472885) (lf 16175194287) (lf 40134926082057)) (node (lf 14832607389) (lf 13691822274) (lf 141304358969585) (lf 14832607389)) (node (lf 102816082665643) (lf 14564352199) (lf 3482023) (lf 102816082665643)) (node (lf 855785096552530086) (lf 7315431461) (lf 128655746220096) (lf 855785096552530086))) (node (node (lf 10403094675) (lf 106115691405495) (lf 13577312604388730732592) (lf 10403094675)) (node (lf 105563922088092) (lf 128107132035269) (lf 3383707) (lf 105563922088092)) (node (lf 12684992677) (lf 136354006106264) (lf 92369177608216) (lf 12684992677)) (node (lf 101717107974313) (lf 7047028777) (lf 128657491050586) (lf 101717107974313))) (node (node (lf 10671546515) (lf 7084410014100092207262) (lf 141303956185273) (lf 10671546515)) (node (lf 94569275629730) (lf 100344827939109294114947140) (lf 3522875) (lf 94569275629730)) (node (lf 35737416622121) (lf 999919527894007962) (lf 136350717116456) (lf 35737416622121)) (node (lf 7084382990303170461848) (lf 131407546245323) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 120407194820755) (lf 9445602264933595545760) (lf 140754468831452) (lf 120407194820755)) (node (lf 101716705222823) (lf 14966972615) (lf 3473761) (lf 101716705222823)) (node (lf 12550856883) (lf 14967070879) (lf 109963377180726) (lf 12550856883)) (node (lf 35738222026805) (lf 132507057873069) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 147339658756124) (lf 139100905971869) (lf 16040943823) (lf 147339658756124)) (node (lf 10805829783) (lf 13490512067) (lf 141304224686273) (lf 10805829783)) (node (lf 129205167055019) (lf 14966907031) (lf 3375485) (lf 129205167055019)) (node (lf 1515577) (lf 15638225063) (lf 1638472) (lf 1515577))) (node (node (lf 12013756563) (lf 106115691372719) (lf 8892402629997261095088) (lf 12013756563)) (node (lf 15235063971) (lf 8560262142083443769480) (lf 3211535) (lf 15235063971)) (node (lf 4228243499) (lf 1558297154291458074) (lf 109961363914776) (lf 4228243499)) (node (lf 106115288719513) (lf 16175145129) (lf 139653681234026) (lf 106115288719513))) (node (node (lf 1253401) (lf 1581121) (lf 140754200363192) (lf 1253401)) (node (lf 100616656707747) (lf 14027432133) (lf 3506497) (lf 100616656707747)) (node (lf 62126769446953) (lf 139103053766861) (lf 102266661453876) (lf 62126769446953)) (node (lf 11584834534455803985946) (lf 1071986469458690218) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 981871590655615122) (lf 13356277955) (lf 139104060407996) (lf 981871590655615122)) (node (lf 128104984289445) (lf 1712209) (lf 3391845) (lf 128104984289445)) (node (lf 12550824083) (lf 17114587295) (lf 136351656640566) (lf 12550824083)) (node (lf 68723570810925) (lf 139104396091565) (lf 68723570810925) (lf 68723570810925)))) (node (node (node (lf 13691617436) (lf 1564735) (lf 17114718415) (lf 13691617436)) (node (lf 14966579355) (lf 1695943) (lf 1157564759124345024) (lf 14966579355)) (node (lf 90673421238059478307651620) (lf 122060287819926) (lf 3473789) (lf 90673421238059478307651620)) (node (lf 35737953558569) (lf 130857454813382) (lf 138551887888456) (lf 35737953558569))) (node (node (lf 99516339626131) (lf 140200686117023) (lf 1859795) (lf 99516339626131)) (node (lf 8338730055520019054755) (lf 120410416439491) (lf 3309867) (lf 8338730055520019054755)) (node (lf 16040468655) (lf 121510733439131) (lf 98967321215016) (lf 16040468655)) (node (lf 106115288703145) (lf 136905372803241) (lf 138555109113976) (lf 106115288703145))) (node (node (lf 6789122479188201341064) (lf 11806208975238511067168) (lf 2072701) (lf 6789122479188201341064)) (node (lf 12282306727) (lf 15906480325) (lf 3424585) (lf 12282306727)) (node (lf 132504104607913) (lf 138553297944732) (lf 119858847760436) (lf 132504104607913)) (node (lf 105015911211163) (lf 7584194667) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 10537361557) (lf 14161600707) (lf 141304358756543) (lf 10537361557)) (node (lf 8560118005452542083208) (lf 131955422773448) (lf 3359083) (lf 8560118005452542083208)) (node (lf 103916265447573) (lf 1585318752055590944) (lf 1523770) (lf 103916265447573)) (node (lf 139101174472891) (lf 1135039063399170220) (lf 139101174472891) (lf 139101174472891))))) (node (node (node (node (lf 1597587) (lf 139100906021021) (lf 16175194347) (lf 1597587)) (node (lf 14832378013) (lf 42336097181763) (lf 141304359002361) (lf 14832378013)) (node (lf 58827831894059) (lf 14698569923) (lf 3408241) (lf 58827831894059)) (node (lf 846777897163456660) (lf 1859747) (lf 109964048269376) (lf 846777897163456660))) (node (node (lf 13825851550) (lf 34638576148527) (lf 13577312605488510992464) (lf 13825851550)) (node (lf 106113677910173) (lf 110514274869385) (lf 3449251) (lf 106113677910173)) (node (lf 11879686309) (lf 14564270233) (lf 3473791) (lf 11879686309)) (node (lf 31339638497305) (lf 1908841) (lf 2031736) (lf 31339638497305))) (node (node (lf 10268893331) (lf 140200551866527) (lf 991287) (lf 10268893331)) (node (lf 99517145063587) (lf 1053962173398212802) (lf 3522869) (lf 99517145063587)) (node (lf 16040452263) (lf 999920078253867162) (lf 119858042454056) (lf 16040452263)) (node (lf 136902151184553) (lf 1630363545496281162) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 50031738707987) (lf 106115557171377) (lf 1711436585126035516) (lf 50031738707987)) (node (lf 1384489) (lf 13893198023) (lf 3375457) (lf 1384489)) (node (lf 12550840499) (lf 6376087583) (lf 139650057355316) (lf 12550840499)) (node (lf 846779546229620890) (lf 8389500973) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 11275534473) (lf 139101174472877) (lf 140203907735759) (lf 11275534473)) (node (lf 8117414157133615939732) (lf 13691846853) (lf 141304358969537) (lf 8117414157133615939732)) (node (lf 102815948431523) (lf 14967054535) (lf 3252619) (lf 102815948431523)) (node (lf 855785096552530070) (lf 195720318353476) (lf 136352327729216) (lf 855785096552530070))) (node (node (lf 12013707411) (lf 106115691405487) (lf 141303419314353) (lf 12013707411)) (node (lf 11208532131) (lf 128107668906181) (lf 3195149) (lf 11208532131)) (node (lf 15906218149) (lf 52233044189259) (lf 98966247473176) (lf 15906218149)) (node (lf 101717107974297) (lf 62129453998121) (lf 131957099724906) (lf 101717107974297))) (node (node (lf 12282159251) (lf 9371810785588751483038) (lf 141303956054201) (lf 12282159251)) (node (lf 98967322140834) (lf 13758980293) (lf 3408193) (lf 98967322140834)) (node (lf 62126769446959) (lf 1810525) (lf 138549740404776) (lf 62126769446959)) (node (lf 1531963) (lf 131407546245291) (lf 1531963) (lf 1531963))) (node (node (lf 120409073901723) (lf 9445602264933595480224) (lf 140754468831420) (lf 120409073901723)) (node (lf 101716168335497) (lf 16040714439) (lf 3490145) (lf 101716168335497)) (node (lf 12282388643) (lf 140202699612367) (lf 1490998) (lf 12282388643)) (node (lf 68723839311931) (lf 139104127639757) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 1417373) (lf 7084401006900703232156) (lf 16040943791) (lf 1417373)) (node (lf 12819112095) (lf 1646791) (lf 141303956250817) (lf 12819112095)) (node (lf 129205167022243) (lf 122060287918278) (lf 3391869) (lf 129205167022243)) (node (lf 35737953558581) (lf 16040927431) (lf 119860189937736) (lf 35737953558581))) (node (node (lf 7748434236364146507923) (lf 106115691372703) (lf 9445818464107209818288) (lf 7748434236364146507923)) (node (lf 11476983971) (lf 1663051) (lf 3244303) (lf 11476983971)) (node (lf 11879702699) (lf 122610379350227) (lf 1245208) (lf 11879702699)) (node (lf 136902151184567) (lf 16712016073) (lf 136355548954736) (lf 136902151184567))) (node (node (lf 88520954929301) (lf 11806208975238779568176) (lf 140754200232120) (lf 88520954929301)) (node (lf 11342766243) (lf 14832771277) (lf 3522881) (lf 11342766243)) (node (lf 106114751783085) (lf 139103053766813) (lf 105565196386356) (lf 106114751783085)) (node (lf 1414163272302936090) (lf 1062978719843958954) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 981886983952621714) (lf 13624713411) (lf 1720444884026638398) (lf 981886983952621714)) (node (lf 128105521225897) (lf 7583965257) (lf 3424613) (lf 128105521225897)) (node (lf 1482805) (lf 6376103969) (lf 138550679928886) (lf 1482805)) (node (lf 106115557187765) (lf 1135039063399416012) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 148439304618014) (lf 35738356244535) (lf 17114718383) (lf 148439304618014)) (node (lf 12819095703) (lf 1646665) (lf 3195139) (lf 12819095703)) (node (lf 11879686315) (lf 122059885166742) (lf 3506557) (lf 11879686315)) (node (lf 35737953558553) (lf 130857454813350) (lf 139651399532616) (lf 35737953558553))) (node (node (lf 99516339658901) (lf 105015911309487) (lf 1859763) (lf 99516339658901)) (node (lf 1351717) (lf 129207314800843) (lf 3522861) (lf 1351717)) (node (lf 11745452199) (lf 121510733373595) (lf 100066832859176) (lf 11745452199)) (node (lf 106115288703129) (lf 136904835670185) (lf 139654620758136) (lf 106115288703129))) (node (node (lf 7969822186296669536392) (lf 11806208974138999439392) (lf 208915598770268) (lf 7969822186296669536392)) (node (lf 11745419427) (lf 15906611405) (lf 3457357) (lf 11745419427)) (node (lf 864788446912544936) (lf 138553297830044) (lf 128654940913716) (lf 864788446912544936)) (node (lf 102816351084699) (lf 68727060930667) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 12684861595) (lf 15235342531) (lf 140754603065566) (lf 12684861595)) (node (lf 8560118009301034123400) (lf 131955422757064) (lf 3457387) (lf 8560118009301034123400)) (node (lf 846777897163571364) (lf 1585318751787155488) (lf 128655343566906) (lf 846777897163571364)) (node (lf 103916399665325) (lf 1957999) (lf 103916399665325) (lf 103916399665325))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6a2e1c0c70305 0x35c1d045c58096 0x129e253851a8b8f 0x12d400f45c988be) (w 0x173615e82828b97 0x11822e7c297062d 0x174e1f285d183e6 0x17560b381f703c5)) (q (w 0x175e1f883ef0039 0x17661c482c107ad 0x128600a84a1095d 0xb4c00e44af896a) (w 0x12d61ea83d90262 0x110a2edc3550039 0x12a427c45dd8706 0x13e603883468953))) (q (q (w 0x177e12383750909 0x1786207848908fd 0x11b2086c10d03c9 0xb4c1a545e385a6) (w 0x179e246847e8bcb 0x13f22f4c149004d 0xee41d044fd8a4a 0x45c1ec45eb81ae)) (q (w 0x107c17780268bdb 0x17a617785e88bdf 0x5e22f1c2d10bc5 0x10f418d45f183e2) (w 0xa5c1db83250742 0x5940d881908be7 0x12dc28784da8beb 0x70424b845489b7)))) (q (q (q (w 0x12b625684c88bef 0x124c264c1b708a9 0x17ee1a884628bf3 0x148a2fec36b063d) (w 0x12a426245ff8a4a 0x18060e18458898b 0x180e0b281ad0321 0x3fa302c20f0039)) (q (w 0x131a303c1c702ba 0xb041a644c78956 0x182e0ae82708c13 0x63a306c36d063d) (w 0x1152307c1650356 0x146428b46118382 0x185620484808c27 0x185e1dc81c708a9))) (q (q (w 0x18661b482bf0699 0x63a30dc1ef08c5 0x11fa30ec1650362 0x5b40c7461f883a) (w 0x8340d5826c8c43 0x18960b381e28c47 0x72313c3bf0c01 0x146427a462987ea)) (q (w 0x130628c84c089eb 0x6c422b462b899e 0x18be1d884528c5b 0x180a318c145004d) (w 0xa5c1ce460381ba 0x18d61b9861e8c67 0x18de0b6824303c5 0x188231cc0dd073d))))) (q (q (q (q (w 0x129c2614621845a 0x18a61f986288c77 0x93a31ec63b08c5 0x1906051863f828a) (w 0x11c225dc5110975 0x1c40f44643841a 0x191e14b831a8c8b 0x114a324c1b108b1)) (q (w 0x7c40e9464b876e 0x182e0de860a8c9b 0x115a327c40908fd 0xedc22c4651838a) (w 0x195619484588ca7 0xe7232bc0dd0321 0x102c1ce46598706 0x35606a81908cb7))) (q (q (w 0x176a32ec20d0301 0xeb42a545db86ae 0x83c2ed454b8b36 0x11c2107c46d08de) (w 0xeac2a1459b8422 0xa322a5c54b0752 0xa7432d465f85b6 0x19860d9818c8cb7)) (q (w 0x198e20680df073d 0x3fa302c2110c09 0xcc029466581ba 0x9dc167828c8067) (w 0x199e1118476859f 0x1862334c4c50721 0x172427b46198602 0x7cc23145c9871e)))) (q (q (q (w 0x19b61f0845e8cd7 0x7a330c0dd0cc1 0x144c24f44af895e 0x144e1f08460893f) (w 0x19be1d8849108a9 0x109a338c2f70859 0x129c27b467385ee 0x12ae25584d6894f)) (q (w 0xd3226bc48908d9 0xb141a24675858a 0x19e607083a08cef 0x115233dc0e10749) (w 0x6e40c8467d8386 0x1a0618480728cff 0xf4a214c1550851 0xc9422c46838706))) (q (q (w 0x136e26d801e8d0b 0xe42328c3290ca1 0xffc24046878186 0x1a2e03183348d13) (w 0x13a2346c1bb00c1 0xdec231868f8c26 0x1a4e05281f30d23 0x148e29185250a09)) (q (w 0x1a5629084c702f1 0x1296252851708bd 0xd3228bc1f108c5 0x110416085d903be) (w 0x1a5e1ee839083bf 0x19d600380710ce9 0x13ba34cc3df08bd 0x122432744ef89e2)))))) (q (q (q (q (q (w 0x7e25b801e8913 0x134c25bc50d0a15 0x13c601881e289a7 0x1c14d8053063d) (w 0x193e01a80728a17 0x18ba26ec51109b9 0x144427b469b892e 0x117c253839089ef)) (q (w 0x5b4221469d8752 0x109c25285068d3f 0x10b60aa842c894b 0xb12350c48708fd) (w 0xa061a383490502 0x1782351c09f063d 0x91424045e186e6 0x18c41d146a58822))) (q (q (w 0xdd4354c30f0d4f 0x122431783b10902 0x12262f0848d0812 0xbe22f0c3bd0cf9) (w 0x7bc2c642d985b2 0x22402046ab8afe 0x114a356c18302fe 0x6c10b46af891a)) (q (w 0xe1c33c46b18032 0x6400b83fa8cf3 0x1ad607081928d67 0x10a235bc22b03a5) (w 0x3740c646b98756 0xfdc00d83f88d77 0x78403f84b487ef 0x184c28343f983d2)))) (q (q (q (w 0x24c03d80aa896b 0x1af618084428127 0x13c235fc36b0909 0xa4c18d44f182ea) (w 0x1b0e1a8845e8d83 0x1b1605c80b703c1 0x168a363c0b101a1 0x7f423746c987ba)) (q (w 0x1b361a886988d97 0x168224fc49f0005 0xf7c23046cf86a2 0x5427284b28da3) (w 0x1396092811a8967 0xfae1f583ed0039 0x9b2369c09d03c5 0x11242b746d580f6))) (q (q (w 0x130e28884c28daf 0xf4a27fc50d09fd 0x144615f8383082a 0xb9621982e50875) (w 0x86a36cc29d0749 0x2341af86db8036 0x2940d282588dbb 0x1b2e24986ca8dbf)) (q (w 0x17aa363c1210d8d 0xe1c33145eb870e 0x1ad60b786b48cc7 0x1a7233ac3090ce9) (w 0xe2c2f6469d87ca 0xe25180028bdb 0x47200ac4b10029 0x137c166411d897e))))) (q (q (q (q (w 0x136426642cd8a1a 0x47626c811c8947 0x132a258c52509c1 0x146427144bf8a32) (w 0xe28780028997 0x142a00ac5030029 0x6a412f44cd8606 0x4941ec44d9814a)) (q (w 0xb0414144df87a6 0x87c0ce825689c3 0x68c061817889c7 0x60409680cc8a07) (w 0x30c2f8450b8306 0xf4c26f83fc8a1b 0x146600c80728a1f 0xf94286863b08c1))) (q (q (w 0x47c1ea452583e2 0x18ee027818e8be3 0x6760d4819d0a61 0x67429f819f0a59) (w 0x110c05a817e833b 0xe141ce46e182d2 0xe2c0b484428dc7 0xf941f085ae8dcb)) (q (w 0x1ba604e80728dcf 0x1bae1c783e10b69 0x8ae111822b0ad5 0x462376c3510b59) (w 0xe92377c3d909be 0x111c2bc46f181be 0xfe608b83f88de7 0x1bd610f81ef04ad)))) (q (q (q (w 0x9fe005827f0635 0x1bde17182ed0569 0xdcc37cc375004d 0x140e0f685028df7) (w 0x11b423882110bad 0x1bfe1d884548dfb 0x1c060aa81a304ad 0x1662381c08d06b5)) (q (w 0x1362382c5af05ee 0x12c0c744d982aa 0x1c2602583188e0f 0x1c2e17b8401084d) (w 0xc8c1bc470d87ba 0xca422b470f85ee 0x1c4e203839c8e23 0xa8a38ac5d708dd))) (q (q (w 0x72438842a3801a 0x166e1ab859a8e23 0x9a325c3250c95 0xc9c3234717853a) (w 0x191e1b48026864f 0x1c661808717063e 0x15e238dc04b064d 0x83a2bcc593043e)) (q (w 0x4622cdc59b0bae 0x29412c471d816e 0x1c86111871f83de 0xd2a391c4bf099d) (w 0x7b436f4725813a 0x110a393c2230dbf 0xd12394c30902e2 0xa9414447258e4a))))))) (q (q (q (q (q (q (w 0x7b4380428984ea 0x173e19285ce8e03 0x1a3602583290d19 0x18ca329c32b0ca5) (w 0x12ac279472b876e 0x6a4052825c89e7 0x1cb61d8845884bb 0x1a5a397c4f70721)) (q (w 0x85a34bc3ab0186 0x128c29047318262 0x1cce203839e8947 0x3f2377c43f0ddd) (w 0x2a39ac0dd0372 0x1ce61c28737870e 0x1c4239dc09900a5 0x1074242473d891e))) (q (q (w 0x6c40c6473f86e6 0x7d41f384608e83 0xf9e1c1871283eb 0x1ae4389c4f50a0d) (w 0xeac200838f0d73 0x1d16061872e8e87 0x18940f3814109c9 0x78c09181e88e8f)) (q (w 0x84c10a801c8247 0x1d2e27982588e93 0x1bba3a6c09b0499 0xefc22c474f882a) (w 0x8cc24784828ea3 0xe0434784668ea7 0x138a233c0a503e6 0x146c23044e382aa)))) (q (q (q (w 0x1d5e04f805c8eab 0x103e207837308fd 0x5823acc11507a9 0x3941d2475b827a) (w 0x1d7e061869c8ebb 0x79a3b0c3b908b1 0x52412847638236 0x133c309866a8ecb)) (q (w 0x55417b842a8ecf 0x1da630984ce8857 0x6d60da804b0c41 0x1dae1a282f107a5) (w 0x126239ac3b90e69 0x10be1368269085e 0x12023b6c0510325 0x105c3ac476f8826))) (q (q (w 0x70c06647598706 0x1d23b8c181030a 0x21c05547738102 0x83404384708eeb) (w 0x1de603f80728eef 0x7923bdc14b01f5 0x12ba3bec08d0102 0xed41fe415382a6)) (q (w 0x9ec1ce83a501ca 0x5940b386ef05a6 0x5ac1c181690016 0x1bbe2478616895f) (w 0x1dfe20f823b0901 0x8f424147818916 0x1e0411ec02706ea 0xe7a3c1c48b0c6a))))) (q (q (q (q (w 0x81c314478581b6 0x723c3c47108da 0x18023c4c2df011a 0x80400e478b8772) (w 0x45c1eb478d83fe 0xf1e1ee83c68f1f 0x1e46101816703c1 0x1e4e1de81b908a9)) (q (w 0xeb406186690a05 0x33407582688cd3 0x7840f180b700f6 0x8b40d58187031a) (w 0x1f42ea4795802e 0x1a623cac22d0f2a 0x1c41a547978c26 0x1e6e13c828c8f33))) (q (q (w 0x17223cec76904b1 0x16c02245c987ca 0x1e7e03881e680b7 0x11823d0c2c10689) (w 0xc2427c47a383de 0x53e0a7815289f3 0xe440f580bf02fd 0x1d020a9c3e10a26)) (q (w 0xe34338451382ca 0x137425b80e90546 0xdfc27584ed0976 0x6a4052815505ee) (w 0x190a1c6c3ad001a 0xee422a44ed8916 0x1e9611984808e83 0x1d560f987450ea9)))) (q (q (q (w 0xf522fec3010bf9 0x80c23a47a7822e 0x1eae05880cc8f53 0x1a523d6c1f108c1) (w 0x7bc271469583e6 0x1c2e1d7870a89c7 0x59402581af0321 0x1ec618684528f5f)) (q (w 0x1ece1b2835106f1 0x1ed60f9819702f1 0x1cea3dbc1fd08e1 0x4fc38e473b8062) (w 0x1e3e1c5878e8e3b 0x9fa378c3870de1 0x641ae427f887a 0x1f400e435986b2))) (q (q (w 0x18ee0b8863a86bb 0x117a3a1c3dd0e85 0x51c01347b98d9e 0x1ef604f85e88f77) (w 0xa323dfc13b01fd 0x1f0615982b505aa 0x11fa3e1c41b0901 0x1eea3e2c3730832)) (q (w 0x22410d47c78142 0x36606c818c8437 0xd1404082db06bd 0xb823e4c2cf069a) (w 0x1c7a153c2a70552 0x14bc2aa819f043e 0x1ca154c5570aa6 0x5c1af47cb8062)))))) (q (q (q (q (q (w 0xd1404080728f9b 0x27c12647cf869a 0x1f4e16882c48fa3 0x136026806d006d) (w 0xda3eac4090bcd 0x52c07f47d7813e 0x1f6e12480268fb3 0x38400547dd8496)) (q (w 0x1f861ef855e8fbf 0x12123e5c0990f95 0x13c0c947e3883e 0x1f9e1dc839e8fcb) (w 0x1fa6173827b0585 0x4623f5c1410231 0x4661eb83d30286 0x17d40d8802b0a15))) (q (q (w 0x3923f6c171000a 0x28c36947ef828e 0x1fc604087ca8da7 0x6441d087bd073d) (w 0x18d405187da8f7b 0x1e8a3edc48108fe 0x4bc0c347f38ed2 0xc1402947f58262)) (q (w 0x1fe609781848fef 0x1dca3fdc74908de 0x1dce0f381e10136 0x6323f5c1dd0fd5) (w 0xb4c1fe47fd845a 0x81c102801c8fff 0x7ec0fc801c840f 0x79c04d807483f3)))) (q (q (q (w 0x200620f848083f7 0x11b41f9c3f30e91 0x31c0bf480388e2 0x17ee30985fa900b) (w 0x5e2262c4c50a19 0x137c38e450d8c56 0x7226fc43d07b2 0x602104c20b0412)) (q (w 0xfa408d4807807e 0x78c09b817302c2 0x4ac00e80810efa 0x24c0f2480985be) (w 0x21c0e4801d024a 0x124c404826f04d6 0x4e40b0409385be 0x2e405980fa9013))) (q (q (w 0x2e622285aa8167 0x202e37d8303063d 0x202a406c3850885 0x107c013480f8532) (w 0x9240c64811883a 0x49c0b0481381c6 0x10400b80cc82c3 0x49c0b148158d5a)) (q (w 0x10207ec0ff01fa 0x17ec26748178116 0xc7a2fdc1ef0e3e 0x9a38fc0e30e2e) (w 0x1074013481986e6 0x1b6240ec47f1037 0x3841c38027083a 0x5940d686ba8db3))))) (q (q (q (q (w 0x4661608118903f 0x10e4218812b02bd 0x102c20680269043 0x2096181800a9047) (w 0xc0c3ef4827860a 0x9a3efc191060a 0xc7a414c237046a 0x1982415c04f060a)) (q (w 0x13c39c46618f7a 0x6cc1da8660905b 0x8b40f1466181ba 0x6ce0d98656905f) (w 0x5c407182350fc9 0x20ce14d83a49063 0x8d611b82350e2d 0x96241ac7bb0741))) (q (q (w 0x92c3b6425983e6 0x20ce419800a8edb 0x1db43f288110e72 0x206640c882a906f) (w 0x2a028c0511021 0x203c01348118536 0x20ac1ba8818901f 0x20e605d84e49033)) (q (w 0x20ee12487171031 0x110a405c80b0015 0x92c013483d870e 0x1eb425181d2907f) (w 0x1f74241484183e2 0x62c1d248438c6a 0x1c5c0058385101e 0x924125847b0db2)))) (q (q (q (w 0x1ad4408880a8db3 0x1b6424287e300a2 0x12141cd87e480a3 0x1c5a1cdc82b02e2) (w 0x20ac1cd82490496 0xe6c02888428737 0xdcc20f86f880a3 0x1f921cdc7db00a2)) (q (w 0x1b660b8802701c6 0x64c41b83150de1 0x5bc41947db81c6 0x1b6407187db087e) (w 0x1be43edc37506e6 0xdcc1cd847d08f2 0x1c02028c0b900a2 0xf7435c40b98ed2))) (q (q (w 0x111c2b7439b8d2e 0x11c18f405180a2 0x61a223c43d0e72 0x104c24246b98196) (w 0x7410488068e03 0x89c11485ca900f 0x8a618387a0844f 0xa2a3d0c5d10b11)) (q (w 0x11142de480b876e 0xda41a244458b82 0x20de1678301101f 0x2012421c1c302fd) (w 0x1442df48058386 0x211e0d5817e908b 0x10a424c301062d 0x10e02f80610106)))))))) (q (q (q (q (q (q (q (w 0xd2202fc07d00e5 0xa2a030c0a30136 0x52437840738012 0xa941678061004e) (w 0xf52039c83700e6 0x163a41bc1490282 0x15342d887438e86 0xf742dc484b8b6e)) (q (w 0x91c01345b98b66 0x44c05e484d848a 0x15d62248574909f 0x16fa428c84500a2) (w 0x1b9c2dc46f38de6 0x1bac25385d28b73 0x129e2b385bb0b26 0xa2a375c1731079))) (q (q (w 0x862429c2a504ea 0x146210cc0190036 0x1466145828f000e 0x215618383090015) (w 0xc400582790749 0xb3c1a588530636 0xb3c1a58519055e 0x215401081450292)) (q (w 0x17e016805e90af 0x142a42bc07310ad 0xc041a548598356 0x9c42a880e90b7) (w 0x1972407c2cf00c2 0x215c407485d82ca 0x214c1d2480f80e6 0xd2c038800b04f2)))) (q (q (q (w 0x1cc0a4814510aa 0xd12039c80f059e 0xb3c03086470602 0x1d761dc875c80c3) (w 0xbe2030c07300c1 0x2102039c2ad05aa 0x60a156c5630dce 0x204418d46e782ca)) (q (w 0x215e13b800a901f 0x160a42fc0250499 0xca439d42ad855a 0x1e62430c31f062e) (w 0xc241a347998612 0x612431c09b0016 0xc1c18b48658f1a 0x197c1478867855e))) (q (q (w 0x21a603082db10a6 0x21ae0a281490749 0x21a4323c0a30c8e 0x18416d879b10a6) (w 0x1c46249871080c3 0x17262de85c90b6d 0x17223cdc49d0c59 0x8240c045c980a2)) (q (w 0x7c40f7855690d3 0x145c25181d090db 0x21660b288588947 0x21be045808d0309) (w 0x1b94438c16b0015 0x21b425146e58886 0x21960b388648947 0x2a424c36b1091))))) (q (q (q (q (w 0x21d60ba887382e6 0xecc14748778886 0x21ee08883d690f3 0x1d8a43ec69f10a1) (w 0xa3a3b1c23f02da 0x5141d2487f876e 0x118c33686aa9103 0x1c6607187188d57)) (q (w 0x17a441c3b30515 0x2761a2834b013a 0xc6c442c02b0015 0x15ec1128568910f) (w 0x1d0e3a1854c844b 0x641a587cb0635 0xabc32f828d059e 0xa9644183c1054a))) (q (q (w 0xc0415283bb0515 0x220e1f287ac854b 0xf5a05ec0c50179 0x16221ebc3d30286) (w 0x1bc40054889843e 0x222e23c86f1804e 0x1b52444c8890add 0x7cc2bd46d580fe)) (q (w 0x74c09a810a8af7 0x13642c4410b83ae 0x5fa09ac5370a8a 0x1daa0d6c165035a) (w 0x3dc13741d3857e 0xc0430640f7885e 0x13662bc858483af 0x2a2bcc7e10ac1)))) (q (q (q (w 0x15ec2aa45858062 0xe5c35f455590da 0x1c94327457b9092 0x102306c4410696) (w 0x193e0c2817f038a 0x1b9c22180b50a15 0xa9235fc1650362 0x38c0c642a59016)) (q (w 0x1dae42780268dcf 0x7a23f0c4010ae5 0xd04221480b8682 0xe1c013811303d2) (w 0x1842bd411382ce 0x7a405b83a48683 0x8c010806f0842 0xda4089457b870e))) (q (q (w 0x1e3c2bd8301062e 0x59c1d983410016 0xa9403082cf0f32 0xa2a089c8530516) (w 0x44e32f8113055e 0x1b42157c11703d1 0x37c013434183e6 0x5cc1c3876b0767)) (q (w 0x34c00583690af7 0xeec3cc8725068a 0xa3414582cf0036 0x44e18082a50226) (w 0xa9617682f10749 0xaba167c1750885 0x123435242af82e6 0x74c1eb80268da3)))))) (q (q (q (q (q (w 0x15c20e9c3070e4a 0xbc421b476b8892 0x4e41d2478f85c6 0x57c3c74437886e) (w 0xc1c43e478f804e 0x129a424c11304f2 0xdac42444a7903e 0x156c06185449093)) (q (w 0x4fc0a183a4909f 0xab2436c11b10a7 0x13142b142ad8446 0x15d41f081ab071e) (w 0x160c2de85b10a9a 0xe9c1da884500a2 0x10da217c42f032a 0x1e3c012840d00e6))) (q (q (w 0x5c13a83b50936 0x1de4374807b085e 0x9e40e9834b000e 0x212418382770e4a) (w 0x1ce14280610226 0xe9207bc49901ed 0x1264137875b1012 0x1de413c827501ee)) (q (w 0x1c374807b002e 0x3de25386f280f7 0x160c2c7881f0559 0xf0407b805110a2) (w 0x3de1428445074e 0xeec42280511095 0xa14039807b01ee 0x74c031872500c2)))) (q (q (q (w 0xc1c1a5884904f2 0x1ce1b5811304ee 0xd2c392877908e9 0xc1c003884900e6) (w 0xc1c1a2811304ee 0xec4039c11304ee 0x3de36b85aa80f7 0x44c18382790d3e)) (q (w 0x123c400802684df 0x1cc030826f06de 0x44c13b83070e4a 0x15dc28e87a080c3) (w 0xe3c22484a90aa6 0x16e434f844302ce 0xc1c14283a70b56 0x1ec13c81d304f2))) (q (q (w 0xdac030811304ee 0x1ee178842080c3 0xda4137c36d004d 0x8428c834a855b) (w 0x1cc18382ad076e 0x186030811304ee 0x1c9422181d90ef1 0xd12039c4750696)) (q (w 0x9dc13c807300c2 0x1860898007060e 0x44e0b9810f03d1 0xab20ecc65f00c1) (w 0x18419c827907ae 0x1d1428d427783b2 0x18416d88788673 0xa141d385c906df))))) (q (q (q (q (w 0x4321c7c061069e 0x10442c410d840a 0x2144099871b019e 0x16fc3a1860502ae) (w 0x214c02885b10b6e 0xb6c142828f0776 0x9d40048007066e 0xab41b7835704f2)) (q (w 0x1841c785db03b2 0x83a067c27706d6 0xe6c2ad41338926 0x55e2a285a30b12) (w 0xa3a0ecc1f903c9 0x33c1db806105b6 0x48c0ba8856819f 0x1652089c34d0226))) (q (q (w 0xcf4091420f85ee 0x8ac26c42758882 0xa3c433828c8457 0x18416d8289019e) (w 0x9c037834c80c3 0x50408d40cf860e 0x1f3213bc62503ce 0xaf401342858036)) (q (w 0xa3611f80268513 0xd7a0dfc1bf100d 0x78c1a6808d05a2 0x1e7a156c07109f2) (w 0x8142ed42db82ea 0x76c15e834c840b 0xcde1628798857b 0x74219ec16d105d)))) (q (q (q (w 0x11242b9436f83e2 0x13d43098152871f 0xf0609087aa82a7 0x11d21ebc38909c1) (w 0x5d4156442f8e92 0xe2c0b983f8886f 0xdb408a802687f3 0x5d4156861903d2)) (q (w 0x9a222c30100e2 0xab60ba82ad0fae 0x46600483890231 0x12661a286810691) (w 0x18a224dc14103c5 0x125423982710152 0x20c0428180894f 0x216038800a8107))) (q (q (w 0x11fa1ebc30707ad 0xb040e944a986d6 0x1e8c2c441d38712 0x13162be85a307c2) (w 0x10da270c2d10699 0x91c00584378612 0x6416f849889eb 0x14660de88688933)) (q (w 0x158e0de80c7030d 0x2a287c2bf0a1d 0x15d617782eb0506 0x15de096807f0039) (w 0x14e22c1c02310bd 0xbac162458f814a 0x13f627e85048b7f 0x14161a287f10699))))))) (q (q (q (q (q (q (w 0x1ab22e4c2df07f9 0xbc0204619818e 0xfce1f98470805f 0x5fa312c7130721) (w 0xbe09787f5005e 0x10ea2cdc4930b35 0x1162340c2df05ae 0x1f402046ad8396)) (q (w 0x8642bb46e9805a 0x60e37481810306 0x156c2d285250a89 0x65c0cd85328433) (w 0x15de0d884548337 0x14ba379c5830909 0x115238dc19b033e 0x1da43904743891e))) (q (q (w 0xb9417c47218c36 0xb4c1fd42e58876 0xa6014810a85f3 0x2172085c1310f11) (w 0x95438d47458356 0x8ae0e7822a8e37 0x1e52132c2650eed 0xe1c33d475b82ca)) (q (w 0x1dde0b488048cf7 0x191a3bcc0a310c5 0x59c3a34647870a 0x1e2600d87fa8e8f) (w 0x1f6a049c46b0125 0x59c13b446b883e 0xab603882ac84ef 0xf6441b82d30fd1)))) (q (q (q (w 0x18c41d280270282 0x1dbc31a847f06ea 0x12a620984a90706 0x1f92100c2010eb5) (w 0xa6c323475b82e2 0x24e04986ca8c8f 0xe32235c24908d5 0x5dc251438d8646)) (q (w 0x123420884808947 0x8ec3e144118476 0x10e416c84328f1f 0xfce1f984d685b3) (w 0x135e16081170015 0x135c16280090235 0xd7c0f3808b055a 0xd3416886dd050a))) (q (q (w 0x135e010806f068e 0x1b4c091821b006d 0xa142e4421b82ea 0x1e5616080ce8da7) (w 0xcae19583bf0d59 0x11ba1dfc51b0f41 0x120a102c46d040a 0x1e661b886ad848e)) (q (w 0x792091c1230235 0xdc427a479f867e 0xff42e485e489eb 0x17963cf887a8b93) (w 0x3523cfc6310321 0x4c42e440d58096 0x1e8609e80fe8b93 0x34a3d1c12f01a5))))) (q (q (q (q (w 0xaec103412d825a 0x14fa039c07308ea 0x15c42b585730736 0x8fc06c439b8aa6) (w 0xe342a440d982da 0x16be2d785990a72 0x9e615982790f81 0xbfa0abc1570b49)) (q (w 0xbce1a282f306aa 0xbfe2c7870506fd 0xdfe1a687d3068d 0x16322c7c11b03c9) (w 0x67c2b742ff85fe 0x1952382c5890a6e 0xb5417d47ab838a 0x1952159c2b50566))) (q (q (w 0xc8c29b42b58396 0x12443c942d58b2a 0xc04430834c8f27 0x1f0e1f085a28f83) (w 0x14c36047cd88c2 0xd5c31446c18016 0x81624882050f0e 0x57a3e9c4490ad9)) (q (w 0x10ee21d8431027a 0x1c1a24dc49b03cd 0x1e7e02581bb0f3e 0x24e24980930f6d) (w 0x7623a8c3250ea1 0x2c067811b05a2 0x1f5e011802100de 0x71c24b83bd08a9)))) (q (q (q (w 0x126c044805a8fb7 0x5d40388027006e 0x1f9600b83fc80b7 0x1e523f8c02309ad) (w 0x2a3cac0210046 0x1e540378437055e 0x1fee09780d0855f 0x21ca322c1750c89)) (q (w 0x362402c49b05b6 0xbbc1d040d98372 0xb9c1ce42ef873e 0x1eec1ce480785d6) (w 0x175c0ef48098742 0x175c08885e483bf 0xd5410385db06ae 0x179620085a28223))) (q (q (w 0x434417c4210eb9 0x9d40888283067e 0x13e439c433f8bb6 0x1bc641a86f0908b) (w 0x20d61dc80db0741 0xe841ce81470841 0xabc3ac8026828f 0xa6414482f2855f)) (q (w 0x5cc0ba88750aea 0x176c14782750886 0x9d6012802306aa 0x1a7c0b9881110c1) (w 0xd1c39c828f8886 0x51a179c30109f2 0xa3c4088113067e 0x1af433a817310ea)))))) (q (q (q (q (q (w 0xd5418081110d3e 0x19d439c41118bb6 0xd5408883830227 0x13c439c82748223) (w 0xa7418b831f064a 0xc041aa82070222 0x21b43be411185e6 0x204414182d106be)) (q (w 0x110a13ac2850016 0xabc13ac27502e6 0x1ce43e482f30da6 0xa3e1808111086e) (w 0x1ce4147851104e9 0x44421b86d30f92 0x1eda088c30105e6 0x124c30b42758926))) (q (q (w 0x3e2049c093051f 0x3e60e380db02b2 0x1732179c1670885 0x1b740f2433f8532) (w 0xc1c08d806f05e6 0xe74005840d0f76 0x81414283b10742 0x1ac42a860889e3)) (q (w 0x10dc15783eb0016 0x202413d800a855f 0xfae1a2834700de 0x4e416f82d70869) (w 0x1034035839f06be 0x13c413d80cf069a 0xabc005830707d6 0x1ae10284370762)))) (q (q (q (w 0xa540ad840d05b1 0xa143eb8809004e 0xabc005830707d6 0x125c10284370762) (w 0x1ce432d86eb00d6 0xec410284370602 0x9ec0a3406b8222 0x76c1ab834d03be)) (q (w 0x2c183844307d6 0x44618482ce819f 0x20ba0adc1df0015 0x56c005827b10d6) (w 0x76c1a3834d06ae 0x44406784430d3e 0x33c183800a819f 0x1f841cd40cf8222))) (q (q (w 0x76e0a4842082b7 0x33c0efc1730d79 0xd5408940cf80d6 0x33e0678383108a) (w 0x22c0ba849b0559 0xb44160835f0016 0xbcc1a3834d0dba 0x18c42f4839e8227)) (q (w 0xc2408942959012 0x44e03787950016 0x1fc41a6827b10e9 0x51c42a806f05e6) (w 0x33c03582950226 0x22c156800a8227 0xb04369835f106e 0x1ac1a6834705a2))))) (q (q (q (q (w 0x1b4c2ec42ad819e 0x1c40ee800b0452 0xc04067806b055a 0x9ec440882e83bb) (w 0xa1436e82c50ec6 0x33c1a6834705a2 0x1ac08981dd03b6 0x18c4419411385e6)) (q (w 0x76c089806f00e2 0x44e42a81dd00d6 0x776118822f004d 0x135a089c06b0226) (w 0x8c4180822985e6 0x5cc06782ad852a 0x1d62157c06b0226 0x8a4013857b0f46))) (q (q (w 0x33c180817305e6 0xb3e15783b90226 0x34c00d82850ced 0x2417982290af6) (w 0x44c167830102e6 0x77406782af0772 0x138433a40cf80d6 0x1ce4422807101a7)) (q (w 0x33e067843d0706 0x44422182bd0015 0x44e03580cf10aa 0x81c087c10f03cd) (w 0x7760b983550bb6 0xabe17582e70cf5 0x17b2089c1df0225 0x94215ec2bf082a)))) (q (q (q (w 0xb6c27286cb1056 0x94011806b040e 0xb9c27c82d10706 0xe140058071069a) (w 0x33c089843d070e 0x46c04682da859f 0xb66142811b86be 0x13e41a682d1059e)) (q (w 0xe1c1c1800b00e2 0x94089843d070a 0x9ec0eb40cf819e 0x8a41a681750016) (w 0xa54118809f00de 0x33c102806b0762 0xd3414c80848227 0x44c2058807073a))) (q (q (w 0x21606783b110aa 0xa04089c0190db5 0xec415641d78dba 0x1ac067820502e6) (w 0x33c1d8865b010a 0x1c406984f880d7 0x9415c811a810b 0x13e4042834d050a)) (q (w 0xe1c1c1873900e2 0x33c102806b087a 0x21618086ea80d7 0x1692067c69f01c9) (w 0xda403540d38bca 0x4fc0a1839e8237 0x4f409c839e8453 0x48e09181e88273))))))))) (q (q (q (q (q (q (q (q (w 0xa0608d826f00d5 0x8a414a86451021 0x46c0a382810042 0x284051821a8503) (w 0xa661b6806a8437 0x202414a84451021 0xa0608d82810532 0x220214cc8111011)) (q (w 0x172440242ad83b6 0x4541ec83430582 0x1daa08ac759082e 0x5b40adc44902b6) (w 0x2c141834303d2 0x1ac42982ad0c8a 0x21da156c2f30236 0x46c01382ad0536))) (q (q (w 0x16ac030836d0772 0xab6140806b07ee 0xf4c030839707ad 0x2c16087250da6) (w 0x454013806f0436 0x46c0358281055a 0x86e18086eb05e6 0x21fa140c2bb0695)) (q (w 0x1cc14182ad85ba 0x1ce088833b0686 0x7942ed8281040d 0x191c4298073021a) (w 0xa6400580271022 0x1ac1b6806b0222 0x77c180821b0236 0xbb4178839c80e7)))) (q (q (q (w 0x4340038298821b 0x8a432241118762 0xa54088800b004e 0x1cc1b683b1021a) (w 0x198c137411180d6 0x1cc1d8810d0222 0x191414c407380d6 0x43414a80270452)) (q (w 0xbf4170411180d6 0x71c07f82a70516 0xd0c0fc83f7025a 0x37c0f481e10676) (w 0x44400481730af6 0x4e4404807305e6 0x43414a80270452 0x110440540df80d6))) (q (q (w 0x9c14a822901be 0x76206fc06b021a 0x214c14183430576 0xcfc0138811045e) (w 0x1f841e4411b800e 0x147427f85a30892 0x19140f581030f9a 0x9c117849b1062)) (q (w 0x21d4005807106d2 0x1ac2d585a90236 0xfdc03085b900e6 0x37e18086eb01be) (w 0x774176875d0219 0x8bc19d802700f6 0x37c0498275045a 0x9a049c07300d6))))) (q (q (q (q (w 0xa9206fc10d022a 0x166c08a83b9019e 0x166c06f8115004e 0x33e03580730126) (w 0x45406782bd004d 0x1cc049859b00d6 0x1ce035836d0602 0x24e03983b10221)) (q (w 0x4340498663004d 0x1ce03580730762 0x8400581750245 0x1ac1b680728127) (w 0x50c322800a80e7 0x4fc32240cf80f6 0x9c1d1800b01bf 0x76c1d140cf819e))) (q (q (w 0x1ac1b480cf0c62 0x1cc1c18387070a 0x72c0ad85aa819f 0x5f404480450f3e) (w 0xc3c24d803708b2 0x2c0138071062a 0x10f403580cf05da 0xe0c1c38385087e)) (q (w 0x944091408980e6 0xda4146875a819f 0x2241ca873901ee 0x48a044c07300d6) (w 0x6dc373800b00e2 0x10fc04480f7045a 0x1cc1c18387070a 0x116402c800e8113)))) (q (q (q (w 0xa5c19282790636 0x1b7419b4059887a 0x5f422c41118226 0xde18a830f006e) (w 0xdc1d1863101bd 0x94206849b0222 0x1ac39c8071019e 0xe1c1c2843f087a)) (q (w 0x8141d880730706 0xc4402d40378112 0x1154229873906d2 0x1ac01b84970bee) (w 0x2241d88073087a 0x9c11f86d8806f 0x1cc03583690e72 0x28c0494037806e))) (q (q (w 0xe1c1c1803700de 0xde0358073070a 0x1f8a02dc1350b49 0x1a8416c406b848a) (w 0xd3420e82bf0572 0xc2403884f9004e 0x1c601b806b000a 0x2c19f86a10f91)) (q (w 0x9c01b841d10aa 0x1ce4038803700d6 0x20c056407180e2 0x1c6042807080e7) (w 0x14da044c1c50ca5 0x15142ca8093871a 0x16bc2c640ad8b12 0xdc1b58070819f)))))) (q (q (q (q (q (w 0x75c142858e80e3 0x48c1838167068e 0xdc4010802309ea 0x20f2037c06f048e) (w 0x21403740df8602 0x1e643a98701090e 0xdc0388371048e 0x1c620b83d880df)) (q (w 0x182042c8150a15 0x9ec4044061855a 0x1ef435d4111900e 0x143a089c0dd0372) (w 0x105c3c24115882a 0x48e0b584428237 0x1efa096c2fb0561 0x4e62c1824d0c62))) (q (q (w 0x50e01387bb0f41 0x2a0adc1a30a59 0x6420bac289055e 0x37407e417d872a) (w 0x5d60ba87ce81fb 0x1bfa0ebc16f1079 0x107437941d9891a 0xe1413d875c83b7)) (q (w 0x26c1bf834d0012 0x1b8a0eec021090a 0xdfc1a681df84f6 0xe8a0f2c4850136) (w 0x643e541f981b6 0x81628282c506fe 0x81e2d883e10b79 0x86e2b086710ab1)))) (q (q (q (w 0x5d2036c06d06fd 0x9414e81db1056 0x13f4213417586d6 0x8a6359873083b7) (w 0x8be21787490ff1 0xd34173827b06fd 0x1c041c18294847f 0x11b2126c021004a)) (q (w 0x1692114c4710452 0xeec0fc426f841e 0x6c40b2881284eb 0xa06389867084f3) (w 0x46a144c0510b4d 0x1f3a146c3830772 0xe141d2830704f6 0x1934154427b800e))) (q (q (w 0x148425684ab0afa 0x142c2d484c50a2a 0x4421f83870272 0x112c194844f052a) (w 0xdfc18c806300be 0x8ec10e8025040a 0x9ec23f86a10492 0x107c03787e3028a)) (q (w 0xdac18085cf0042 0x5c3e5405f8512 0xb4c1fe8319068e 0x20dc1ec844b0da6) (w 0xc0402f8383049a 0x5042f386a108fe 0xa2403787e3083e 0x35c177405f86d6))))) (q (q (q (q (w 0x87c2b84139870e 0xe1c28541418afe 0x8ee41f8700828b 0x16242ad86df0a6d) (w 0x26c11f85fc8493 0x922126c301013e 0xc040ba427b9112 0x17c01341758046)) (q (w 0xa241b584870c3e 0xea40ed83c68533 0x168c2d2826f0b2a 0x104c126829883b7) (w 0xdac24386a10906 0xea4252424d8512 0x17c1b5881c8533 0x123c0ba8026854b))) (q (q (w 0xa24037805f054a 0x8c0ee81e482eb 0x16520eec4850496 0x16a42d2826f0532) (w 0x1c9415b81da83cb 0x21bc3274299869e 0xa9e1dc867c854b 0x16e42e783ff03c9)) (q (w 0xc040ee8409049a 0xa64144836b02ea 0x10242dc83ff0b9e 0xdac0ba830103ba) (w 0x11920bac24d0512 0x15140f784e30ed2 0x16a42be856f0b4a 0x144424c811483bb)))) (q (q (q (w 0x1c0411d824b057e 0x1c741ea41158706 0x15f20f2c2850da6 0x112c1cf42198432) (w 0xc041a3831903ca 0x17c08a874d0fa2 0x1c043ea824d00de 0x104c23f848f0706)) (q (w 0x17e144836b02ea 0x10ca08ac2430905 0x51a0bac3ed0be2 0x79602f8369052e) (w 0x17c1b4830f028d 0x15a43d685528477 0x5543b382568497 0x4ec0f0424d83e6))) (q (q (w 0x7209bc15f026e 0x3fa0afc2090d72 0xd6a06dc0db02b2 0xc0c18d429985be) (w 0xab601d800a8553 0xabe21f84410505 0x44a158c8070589 0xaac00942b98772)) (q (w 0xaf636785a88557 0x30c1d583e50e5d 0xb3e0258042857f 0x15a2087c173021d) (w 0x154c298856b0e4e 0x15a4200866682e7 0x1dac22485730ad6 0x12ac224817285a3))))))) (q (q (q (q (q (q (w 0xb66050831682e7 0x8920b9c1730a41 0x1d92112c4d90456 0x7860f381e10136) (w 0x8ae2b584490b25 0x15f216dc66d0b45 0x14dc2d587050e42 0xfcc15e42ef8b12)) (q (w 0x3dc1a7805f091a 0x195c188834685f7 0x142c0158084866f 0x60c18083468677) (w 0x19bc15e806f0bee 0xd3c17d81b102ca 0x1c640c841838762 0x19240c1831106da))) (q (q (w 0x19bc15e81650762 0x192419482fb0362 0xbca0c1c2fb0762 0xec41f38383061a) (w 0x184c30d82db0afa 0x14dc052837b09d2 0x17dc2c485a90f56 0xec439683210306)) (q (w 0xd942d541918cde 0x76403782fb8b42 0x3743ec41918322 0x6a4255854504b6) (w 0x7bc39080a50a42 0xbbc29b861b0446 0x16242d585a90afa 0x1cb43d583250022)))) (q (q (q (w 0x60c2fb81d90322 0x7420c8c66f0762 0xe0c17941d1820e 0x6440e2853685df) (w 0xdec0528588867f 0x1abc190851f09de 0x79c08f81368687 0x18c34186ab02ce)) (q (w 0x7ac1998335056e 0xde427484cb08c6 0xf6c219843105ea 0x102424681c30d86) (w 0xcfc1a186af0642 0xec42fb81830322 0x12a433685ac826f 0x17c2468343026e))) (q (q (w 0xcfc0c183b10bee 0x4de0c881b101ee 0x60e0c881b101ed 0x4de09b83610faa) (w 0x79c24d83d11071 0x10fc3c6886506ba 0xcfe3f783a085eb 0x44a1a1c7f30de9)) (q (w 0xee40b28603105a 0x1c1c04b807286bb 0x1ce0e281650d1a 0x5a4019881105b1) (w 0x38419d403382ca 0x5940e085130c1e 0xd7e359829885b3 0xdae18a80a11011))))) (q (q (q (q (w 0x6421b8c4470739 0xedc34243978386 0x125c1d884c88737 0xf261de8606878f) (w 0x11ba08fc11f01f5 0xaac18e43d78426 0x1cc3d7804b01e2 0xe02078c7ab0652)) (q (w 0x1b0a155c0a50646 0x1f1411e438187ca 0xaca1f5c48f0f1e 0x7ec3c843ed8dee) (w 0x9da0fdc1670406 0x9fc1c4804900ea 0x2c0b383030886 0xec01f806f0652))) (q (q (w 0x1260b381c50302 0x12213fc7610781 0xfc0fd80b10242 0x60401d817f00de) (w 0xee0b38203038a 0xa9404580b10ee1 0x59c3b98125003a 0x80c237847105be)) (q (w 0x5c04587708093 0x1d1c01687888117 0x140458715003a 0x11bc23882df02ce) (w 0x1bc02443898406 0x1043b840498712 0xa9405881210116 0x59c10180370ee6)))) (q (q (q (w 0x22e02484870076 0x9441ec80250585 0x2d404d80190d66 0x79c0f081fb0012) (w 0x4bc1e080cd0f22 0xe7a058c1670406 0xbd41e7811701ca 0x5c35981e70936)) (q (w 0x61432786e90032 0x70c0d8844d0162 0x124c01d81670406 0x22c3d48491090e) (w 0x1b8a058c04900de 0x9fc225844304fa 0xf441e781170016 0x10437486b303ce))) (q (q (w 0x1ea4058817f0302 0xec0b382030116 0xda045c0490922 0x602024c049090e) (w 0xd6c11740b18362 0x80c3b8801b002e 0x124045800502ce 0x4941ad87a8816b)) (q (w 0xe0c13b40cd8036 0x1ba401e81e7019a 0x1401d8203016a 0x22c18284430092) (w 0x213c0bc403b82ce 0x1292024c17703da 0x1452045c2f706a2 0x38c40c40b58962)))))) (q (q (q (q (q (w 0x20ec0c940cd8732 0x13c21f80cd0eda 0x45e0d78706819b 0xdd414b8275004d) (w 0x33439b412186e6 0x18cc2a540cd870a 0x3361d380cd0c72 0xed4092c3830e65)) (q (w 0x26c134418581ba 0x101c2574193811e 0x6f43fa851907fa 0x7861e6839c835f) (w 0x207a0fdc16510a1 0x124c30842039052 0x21c2128c3b9045f 0x4443a7427582d2))) (q (q (w 0x64a13bc383004e 0x9dc1d080a701d6 0x59c0b5800b1022 0x6f40c381810ac6) (w 0xe0c08d85d7041a 0x46e05186a2814f 0x64e245825103f5 0x5fc22180c71049)) (q (w 0x175c053803d0326 0x11a410681bd0706 0x19743598040814f 0x64e0de8441060a) (w 0xe1444281b310a1 0x122c128865d0886 0x6ce10681bd0dc2 0x51c011810d0999)))) (q (q (q (w 0x5940b582751022 0x64c37081b3087e 0x122c10681bd014e 0xc0c22140a7892a) (w 0x13c063800b0e72 0x8340b28603035a 0x5fc22080328327 0x27c04a826901ea)) (q (w 0xce10681bd00a6 0x6ce2208169101d 0x31c00588110551 0x6f401981b302fe) (w 0xe4c4434033841a 0x5ac182865d0886 0x64c0198005000e 0x6f405383bb065a))) (q (q (w 0x94442840a784a2 0x7416f84ed018f 0x19740bf803d025e 0xf610681bd02d6) (w 0x21c1d080eb04e1 0x158c0af843f1022 0xb7c40b81870302 0x29c10681bd0c86)) (q (w 0xeec1968032814f 0xce128803d014e 0xe9420a86610d65 0x80c02787390082) (w 0x180c40f8745046a 0xce019816501ba 0xe141c382ad0cb9 0xd7c276403d887e))))) (q (q (q (q (w 0x3d413840a780be 0x1d140d680570f7a 0x59406e8603103e 0xf410680a7018e) (w 0x180a02bc1bd0066 0x46c31840a78096 0x51a063c811074a 0x3ae408839d0aea)) (q (w 0xcc12880a710a1 0x129a02bc0570916 0x1254314860b010e 0x21e10681bd02ba) (w 0x3d4079875704ed 0x29e138826d02b2 0x3cc13b809900b9 0x1c202ec15901ea))) (q (q (w 0x26c12980770582 0x23c02e82690fd6 0x2c053848b08d2 0x158c3a2816702d6) (w 0x2a401f81bf030e 0x15c1f785d707e2 0x834019803d010e 0x9bc1bc4033837a)) (q (w 0xfe1dc82b4807b 0x13bc01e40578512 0xaf42d484610a3e 0xc84247832505f6) (w 0x18440f581bd08b2 0x186442a405d8772 0x17430684430612 0x82408581f705a6)))) (q (q (q (w 0xcc0de83db0416 0x6ba02ec0570706 0xb0439282df102e 0x48c221800b04ee) (w 0xe0c019803710aa 0xee4308848f051a 0x5ac3f2804080e3 0x5fc09783fc80ef)) (q (w 0xcc0de81af00ee 0xce02b805d051a 0xee41c1811301ed 0x2c14d828280ef) (w 0xb7403b844102d6 0x184424783830066 0xce02e87770772 0xe0c16987e903c1))) (q (q (w 0x1743bb80710066 0x2022019c0570772 0xdac18b4057821a 0x47c05e405d8636) (w 0x20c0554071818a 0x20e277870e80ef 0x21e037828f06b1 0x1564047c2f70555)) (q (w 0x29e2b0852f0aae 0x120c0a482471035 0x106c37d40a988fe 0x120c40086f8817b) (w 0x3ce31a884d018b 0x6e42b784490b56 0x18d4062411b8e82 0x47e24480f6818b)))))))) (q (q (q (q (q (q (q (w 0xee407e412f8f26 0x6e406c87510022 0x124404384490ade 0xd6408d84870b56) (w 0xf5a043c03f00de 0x9412740d9805e 0x7e401340fd8046 0xda41b6830f0286)) (q (w 0x1a9405180268237 0xb0a0a1c47f0902 0x51e1ea83d905a6 0x1c1c3d7864101e1) (w 0x23a078c1650376 0xebc21541498e96 0x11b4381846e82cf 0xc7401187f68327))) (q (q (w 0x6b61f682b3062e 0x11ba0d7c3f9104d 0x5220d9c4710532 0xe720a4c0a5033e) (w 0x25403b419f867e 0x2560b2818f0c46 0x63e3bf86350479 0x86a0dec48f0f49)) (q (w 0x5542118559075e 0x173c178805c837f 0x17619283b7052e 0x10ec04385e1042d) (w 0x6c34082d704ce 0x21e2488455011a 0x74094832505c9 0x11bc0468453010e)))) (q (q (q (w 0x602043c49108da 0x12240c1408d8386 0x60622485aa8253 0x131c2c480490af9) (w 0xeb4061839109f6 0xc942ca85450ab6 0x208c05d839e8307 0x9040f387630312)) (q (w 0x60a05dc16d03c6 0x4a40ca845307b6 0x115408f80bb0992 0x42c31480810922) (w 0x20604383e907ea 0x2ee24080a308fd 0x15f2040c12f0101 0x16242a2855b0cd2))) (q (q (w 0x200c3c383db0b2a 0x18a404084710422 0xc94248812f010e 0x1c9a040c49108a6) (w 0x15f429b85030c56 0x21e2ad85890a8a 0x21c085c1b701ed 0x2061d88080823f)) (q (w 0x64a094c3650b41 0x67a097c46f0d62 0x60e0b2816b1022 0x9ea03dc6fb00f5) (w 0x156c2be81ed0a1a 0x8c26641898b12 0x3ca03dc07b0842 0x66c2ab40f3890e))))) (q (q (q (q (w 0x28436041938e36 0xa4c0dc83170636 0x240038751064a 0x123c0c740a18606) (w 0xee43d885ea831f 0xd7c097419b904e 0x66c0ab412f8452 0x12a423f87d507fe)) (q (w 0x73422b830b031e 0x63c31a87dd0336 0x112c186839c8337 0x64c10c419f887a) (w 0x14c18e41e18ade 0x7844268247053a 0x12340c783050b52 0x11ec0cf848708fa))) (q (q (w 0xa7433d40538336 0x35c3f3419f8fba 0x66c23d819f00a6 0x7a2029c827087a) (w 0x1b1c00e818900d2 0xfdc07d82e1017e 0x17bc0ca8163058e 0x1f9c3b087e30e02)) (q (w 0x1c4145830d0626 0xee42f580d70226 0xc0c4138441087a 0x1cfc17e818f0022) (w 0xc042438359091a 0x55a00ec053018a 0x1a6242870107fe 0xc0c18983751115)))) (q (q (q (w 0x63c0344071860a 0x1cfc038801d091a 0x22a00ec053018a 0x1b24213405387be) (w 0x155c0d4853c80d3 0x69c0d2854080e3 0x56c297407180e2 0xae2038c0710a66)) (q (w 0xcd20adc441087a 0x18c1b287cd016a 0x2dc36281e903d6 0xf9c37883a10462) (w 0x110421e83b10cb6 0xaf41828303104e 0x742d5869b061a 0xc042d080810b52))) (q (q (w 0x16ac08f86fe816b 0x1f6c00e8497016a 0x4a434985a8816b 0xb542c485370b56) (w 0x2d4040855b057a 0x169205ac01d0602 0x14dc0948545071a 0x47e2ca85ab0b12)) (q (w 0x47c224815b0add 0x2d400e83010b56 0x17ac1868760823f 0x63e0e38163904e) (w 0x213c1d48625084d 0x124c23683db0c2e 0x66e2d2834f057a 0x15bc0db80e10319)))))) (q (q (q (q (q (w 0x17fc23b8449043a 0xb540cd803d09ce 0x636094826f0b2a 0x1f9c1d386870a89) (w 0x17b426f83db073e 0x132c19982b707a6 0xf427584e909ee 0xf62d08129087a)) (q (w 0xd3c15e84930df9 0x6341ff80d3007a 0x156c16a811f0882 0x16ac4138301016a) (w 0xafc28d401d803a 0x6ec167403d8ba6 0x4a05ac329060a 0x11040dd80b501aa))) (q (q (w 0x1a5a05ac01d104e 0xebc0aa83dd0502 0x8439c811081ab 0x8617584210b7e) (w 0xac2088c29b0dc5 0x8601081df0e6e 0xdc08fc0870b55 0xbc249818d80be)) (q (w 0x1acc0988471089a 0xb4c01083b907f6 0x1af2017c08100be 0xaec0208275028a) (w 0x4cc0c6842f042a 0x11b422683b908ea 0x9d435e419b805e 0x11d401b81330d62)))) (q (q (q (w 0xaec0058387005e 0x20402f819b0042 0x66e0e185c2805f 0x17c01b860d01bd) (w 0xc1c40640df805e 0xdc30680df0016 0x216a06fc02f00be 0x37c359847500fe)) (q (w 0x1322017c081005e 0x110c07b81b702fa 0x178c1a5860d0f96 0x124c35984710c0a) (w 0x20402f80370266 0x3da03fc02f0612 0x4c417c809d0d7e 0xa9c184846d08e2))) (q (q (w 0xbc03f80370452 0x11d206fc08100be 0xc7a098c2d30d62 0xba417383470062) (w 0xc240038131058a 0x1fc02f8037005e 0xbfc1d4870c8263 0x12dc27782d50b2a)) (q (w 0x169416885270a52 0xc9407782b282fb 0xe6c14b80590be6 0xda42d5817d076e) (w 0xd84040805f006e 0x1c6433f811e81df 0xd4018844301de 0x4c41a58725068a))))) (q (q (q (q (w 0xbc184805f006e 0x1de431f403580fe 0x3be02f861d0bea 0xc41dc83370c01) (w 0xdc0d880ef0676 0xc24003800500be 0x14ac255805a81df 0x1e2c08fc5ab05a2)) (q (w 0xb1400d877103d6 0xd1c1b082e90622 0xdc018802b0696 0x9d40778309000a) (w 0x1fc01a805f000e 0xe32018c081005e 0x15ac29f853106c2 0x16ac3e984490632))) (q (q (w 0x162098c5ab071e 0x17c0408131076e 0x11d40f5811e82fb 0xd8417482c505a6) (w 0x142c04e86e9068e 0x1401b817d089e 0x9d407783090246 0x37c01a805f000e)) (q (w 0xc4040802f00fe 0x1b2406981da813b 0x96a06fc0810b56 0x29435b811f8e46) (w 0x16ec2c0853b0ae6 0x3fc0f5814b01be 0x18c0168399011a 0xd141a3831f056e)))) (q (q (q (w 0x48c008822b0236 0x9d407782250612 0x17c01b802f000e 0x70c1dc803100fe) (w 0x20401a809d0f16 0xd404e81c30ea2 0x173c02c81e4805f 0xc604083b70602)) (q (w 0x17c07b40358656 0x10c1c9872880c7 0x171407886550026 0x1c44194803f0096) (w 0x6ec02f80370602 0x18c01780350087 0xd40218062805f 0xa94064800a806b))) (q (q (w 0x10e22083070612 0x9c413580970ee9 0x1814095810b00ff 0x176c02f81330926) (w 0x23601a802f06aa 0x27604680350319 0x1622064c2230b11 0xda409640df811a)) (q (w 0x173c14b83250cbe 0x2861dc83010142 0x14dc12484f30555 0x324050859504de) (w 0xd40408355069e 0x37c04e808d005e 0x27602f80370afa 0x274050c05f0b55))))))) (q (q (q (q (q (q (w 0x5940eb8084813b 0x3dc0d880e30fda 0x17c1b68369004e 0x2741098043006a) (w 0xdfa064c02f0bb6 0x18ec374800701fa 0x59435f81d7010a 0xd402f80370362)) (q (w 0x2741098043011a 0x37e064802f0bb6 0xb43c4844f0289 0xdc102837f0262) (w 0x10c02f808d006a 0xbc2ed809d0426 0xe1406f80c90062 0xc604086bd0e72))) (q (q (w 0x3943e082eb0745 0x20f40188025053a 0x176c04e82130086 0x9606f80c9005e) (w 0x10fc018c1690305 0x1fb2012c09d004a 0x75c0428443072a 0x362046c1b102ca)) (q (w 0x36610984510896 0xc6418b873b047d 0x9404680c901b2 0x84c021803506ae) (w 0x9601785db013a 0x210c0c3816b102d 0x84c01280cb0386 0xbc2ed8035013a)))) (q (q (q (w 0x1040af849c804b 0xbe00b801b00be 0x5ac42182090939 0x9400d80cb005e) (w 0xee433e839700be 0x207c07b402f8386 0xee433e849d04c2 0xd6012805f072e)) (q (w 0x1dc401586030dad 0xbc002816b006a 0x82015c05f0b56 0x2a017c05f0576) (w 0x3aa01ac2750336 0xe5c1dc80250f92 0xd418380090e72 0x10e02f802b0dd2))) (q (q (w 0xbc00c80410069 0xe5c1dc805f0042 0xd4183834c8033 0x640218349102e) (w 0xac39c823b0056 0x661dc83970f16 0x6540e380bf0311 0x2cc07f80fb0226)) (q (w 0x4f400c80370022 0x4e406b839f0842 0x17ac14b805f0772 0x1ea010c7390016) (w 0x44441a83a101ba 0x2439c83b91022 0x1b2004c05f0042 0x8618480070046))))) (q (q (q (q (w 0x44a011c8070f81 0x82015c3b902e2 0x434011402186da 0xac01080270e2e) (w 0x3da010c0090772 0x98c010843f0d76 0x71c02f81590c2e 0xa7441580628043)) (q (w 0x9a011c00906d2 0x1d4400880db009a 0xa1416280450c1a 0x94068801b002e) (w 0x641dc805f006e 0x71c1848007000a 0x9c1b685ce8057 0xac08080f90022))) (q (q (w 0xee40e380210046 0x109a004c0090612 0x165417b83a901a6 0x192c262851d096e) (w 0x12742d285ab0b52 0x942dc805f006e 0x342004c0090043 0x4439a8665024e)) (q (w 0xee40dc875103ae 0x16a40b984c48047 0xc0401180250b56 0x1f6c02f80370032) (w 0x17431940098012 0x2601f80088033 0x14c42a981a50ad5 0x6c172402b8326)))) (q (q (q (w 0x6200dc7fb01a2 0xa5c02c8679104e 0x204418a86b4805f 0x18ec0708084806b) (w 0x6c40b2835d0a26 0x15c0c5871e806f 0x10611a82370742 0x17a40b78171018d)) (q (w 0xa7438480a30f3e 0xd2021c3290b8a 0x10fc3cf40358c76 0xa7401a80a30086) (w 0x6ec19487090b8a 0xd422087de806b 0x19aa01ac1bb0096 0x18f40bc40438d2a))) (q (q (w 0x640238738808b 0x114a00cc3b7064e 0x4ec0b04047890e 0x1622025c27104da) (w 0x16842be85370bf6 0x6842b5404d8b52 0x15e0ce85330a82 0x161a02ec1dd0b11)) (q (w 0x19c2031c6730852 0x1ab4013406d896a 0x63c011407b8df6 0x1d2042c03506ba) (w 0x1c03a4005800a 0xb6016800a800f 0x92005c04f0015 0x59408b404f8b36)))))) (q (q (q (q (q (w 0xce1cb803280eb 0x120204ec1a30499 0x89c0e840a3890e 0xe001849f003e) (w 0xedc14b86490359 0x7e1928627001e 0x2ce1c0868f011d 0x10b2063c2750885)) (q (w 0x72432a40c9875e 0x3c0e387608197 0x3461928297035a 0x1c72011c35d0045) (w 0x1a06cc12502ea 0x12003c5850132 0x1754003c0070132 0x8040d5822d0c42))) (q (q (w 0x36e24b86fe8133 0x37621e85c7104d 0x1a9a06fc1b10321 0xe141d240e19046) (w 0x2e33d800b0316 0x123405482e30285 0x1044207823c8153 0x1b44207807a81c7)) (q (w 0x1e74231407b891a 0x161c3aa855881cb 0xee431c40eb8a86 0x2e605c834081df) (w 0x1a078c03d0aa1 0x3c42dd407d80fa 0x3c62b385c10b26 0x11fc24082450df5)))) (q (q (q (w 0x2c60b280b081f3 0xedc319843d0031 0xe400080288033 0x834025817e8003) (w 0xb601683468053 0x21a01cc40707a9 0xaf40378219078e 0x14dc2ad81a708ba)) (q (w 0xb2025c5ab0a8a 0x19e41c2814506d2 0xb6411a80411052 0xc040118577093a) (w 0x2340d880df02ca 0xd3c19480230096 0xb622e86cf0602 0xb0414d8061055d))) (q (q (w 0xe0c35e82750062 0xb601680f68063 0x1ecc27486130701 0xc942ca85ab05ee) (w 0x1062d085a50642 0x1bb42d680b30b19 0x12dc107842c8097 0x322030c7b90a3a)) (q (w 0x136a043c2f7096a 0x1842c4408d86ce 0x1862a285b90b52 0x2ce1db83b9074e) (w 0x1b6075806d0d31 0x3262ce80d50ac9 0x155a036c15500da 0x1b42c885870ebe))))) (q (q (q (q (w 0x162c1a8859080db 0xd4406a855c81bf 0x37c06480eb81d6 0x37e2a280c980da) (w 0x1692059c0b30b49 0xa4207dc5ab0802 0xa8c3878273011a 0x147c26e84ef0542)) (q (w 0xbdc1a886990a36 0x123c23f408d801a 0x3f43bf86fa81fb 0x2cc07d83ff091e) (w 0xd94041851e8167 0x168a041c35108be 0x34c05040b38166 0x8dc03b40b38166))) (q (q (w 0xa60b280950052 0x3e42438025025d 0x1a8437d8781090e 0x1de05983ff0b56) (w 0x121c32880930a89 0x1dc1dc83610b4a 0x2cc1ff85ab0d42 0x1a8437d87810b12)) (q (w 0x165405983ff0b56 0x1d0a03bc0d3076e 0xd841be40938382 0x97c10e8425090a) (w 0xffc0f980a504b2 0x1640908316812b 0x16543198297087a 0x25202cc07707fe)))) (q (w 0x147c29084ef0956 0xc8419180588167 0x19ac0d280b280b3 0x252059c55f0b1a) (w 0x13bc2558589034a 0x2cc34c851f0a42 0x4ac5a506a2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,52178243675994776642885488228629151765),(1,52174369245524134358627785199549923346),(2,981874339568910491),(3,119857237680279),(4,136904902926505),(5,1071965575784620183),(10,220457182003228),(12,136905171214489),(13,633898146454936551250692710562),(14,1121512319115231384),(15,1121528262100951192),(16,1121528264315855040),(17,1121511768218476696),(18,139104932937947),(20,5192923328737376479802746553565336),(21,864791196094103609),(22,1144051209113411677),(23,1121523864054456488),(24,1121525514529841320),(25,9187546031024613269673),(26,16711606425),(27,1121500773102297240),(28,1085497268340801706),(29,139104932552885),(30,563012080190791721),(31,16711491737),(32,9372067517707694317693),(33,4612100385330992422948),(34,4612100382582213353508),(35,1148557009912398040),(36,11363950989880569823285),(37,579421831926839702330221862937),(38,76170370280931168608567352),(39,139104932815041),(40,121),(41,37783101322572609931141193),(43,864791195288797241),(44,77078208559973878123405337),(45,11806997176649073754172),(46,623994322433396030201633013852),(47,2089179),(48,5111761502069282058064092854100072),(49,911184322289079305327239561257),(52,13577857542692824481872),(53,140202632241327),(54,343037860450868947162221532187239601897513),(55,16711901371),(56,864790095777169465),(57,9187343340453273739400),(58,104465887043737),(59,1121528264315969647),(61,140204444623035),(62,119857170538645),(63,77379406785514941327999128),(64,16980582641),(65,38388006967749041313095705),(66,136902151168169),(67,14056927950303098576937),(68,136902688022681),(69,37783101322573159686955081),(70,170159960976385040293601538960838273343513),(71,12987016785231851560985),(73,1148554809747972277),(74,42374010723363043316000945757783236633),(76,981890834189705397),(78,37783101241484724075405353),(80,1794174),(81,1148557009912447166),(83,871582330585647010857989406772),(84,9408961006406211346619),(86,7379562412981453987934),(88,1121499673590669460),(89,42373888924914829299351723792652795929),(90,1121512319115255988),(92,309519165923645181837409951785),(93,140754603065503),(94,140203773485279),(98,17181958334),(99,124258908389557),(100,343040851376148454241898401481844490829865),(101,136904768495769),(102,1148549862348218473),(103,594281948396992400739753869406),(104,75264487753111674132283544),(105,131957099847791),(106,4169446085955024232489),(108,633898146676455134712823234731),(109,136905372475576),(110,127557510414505),(111,41875103927752496855700488462139220072),(112,8892375591904540614814),(113,1153061709051470017),(114,37782326356634788933599264),(117,19915190144520174155779592544040014212816393740329),(119,1121527164267061417),(120,76776087785511577974014078),(121,140204713124027),(123,2080950),(124,140754603065531),(135,846779545894019226),(136,15973810371),(138,1153061707239088311),(140,8707921669112951423148),(142,130870204740245898366631972),(143,11621741534501683986464),(144,1148548761830105257),(148,14630772831),(151,633901773527696443596695093428),(154,11806780990671746375740),(155,136905372377213),(160,8633913996089433268287),(161,9445881516151394648251),(163,71939757254718455763452074),(164,279802256865864481424481378329),(167,34155032438498081972142108),(169,126037305911893614056530024),(171,8855491103258586710126),(173,136903359127721),(177,136903359135913),(179,13577312605486161862697),(192,2080823),(194,132506923229353),(200,136905372401845),(207,1148548759682474147),(215,1071985918091968699),(217,1153060607459033244),(218,106115422937241),(222,1148554810150625467),(223,911184321846357446455812587561),(233,1062978719441445059),(236,140204444623032),(250,208915598319661),(259,1135043461243666541),(263,13422698577),(268,8855274923878597500984),(279,1139547610493231285),(292,11806780997268815724603),(293,114854815871939288167710774),(302,11806208975237974138905),(306,9334921801040624099485),(311,16107765841),(314,13020602547),(316,1148554806459539631),(322,16913244333),(324,248),(326,136904969674921),(327,139104932602025),(330,1044959372189884574),(339,140754199945385),(350,16913219677),(358,128452353245149422426865732),(362,13423018073),(365,208922913775708),(375,129206710657205),(377,124258908332213),(383,7140002462433784981621373026418776),(412,1715930838635814953),(414,869298094726373530),(416,14020088508102268690485),(417,37782916652443498103365680),(439,11585118262331840045098),(440,1071984269562790041),(448,208915598811227),(473,113260906176670),(479,1891617405001367605),(483,136905372475575),(484,9187564022331767832712),(501,140204444573889),(502,72544109470549429364244616),(519,140754603090127),(532,111225344864161882050142249),(563,309517654213071934027091845145),(565,140202699317423),(592,216059135492124),(593,58033051441885882312204330),(594,37783101322573159686963280),(596,17181958379),(597,3547457),(598,3383611),(600,3383643),(601,222656205258780),(602,3121521),(603,3481969),(605,3449129),(607,3416379),(608,3416373),(609,3449141),(612,1153058409375342775),(617,3023169),(631,3514721),(635,3449189),(651,1711436584052023349),(657,3137905),(658,4612194957624632320041),(677,131954818482281),(682,864793395117137981),(699,1153058409375260853),(700,8855491096657825472564),(732,138554573144173),(741,215509513912350),(743,136904097546441),(744,1711436585125814325),(745,1711436585461358645),(750,15772303538),(751,140203705983135),(752,1153058409979224233),(755,1148554810352320734),(758,1071985917487964323),(764,1139547610493231287),(765,37782289463146641447387161),(777,3416445),(778,140754603090110),(782,1121500773102297238),(784,869297544769233046),(790,1153058408301519029),(791,140754200436952),(793,130857454813385),(794,17181958351),(795,1148521271623344282),(805,17181909193),(808,140754199945369),(810,136904768422041),(812,130857656189126),(821,1711436584052072501),(824,13577312604388730675248),(825,13577312605488510992457),(835,1603340847951552553),(836,140754602672239),(837,1558330689530331227),(840,4612109407375801679904),(846,563012082002894884),(848,1148557009912447198),(852,71939646560742664868192414),(857,131957302050973),(862,15168397490),(870,1711436585461702747),(872,1148554810351902895),(874,9445602264933326889115),(875,1491071),(879,11806208975238712434713),(882,1058470171340456117),(886,1053962167961600093),(887,140204444229801),(893,17114587310),(894,1153060608600146113),(896,140203504943294),(898,105565331324985),(901,111225861386506745001091113),(904,139104932602009),(907,13356089502),(912,38388006873149807490695193),(917,136905171419337),(926,140204444229785),(929,1148554809747972280),(932,139101912670389),(951,140754603040958),(957,8560050449808729636913),(961,17114833089),(971,1878069771674411100),(973,628949711471168432664829419701),(979,8781713157805590405283),(981,136904768397465),(982,1711436585125765173),(986,11363757335096324431908),(993,15704498285),(995,1076482920313839767),(998,208922913775676),(1002,140204444623070),(1006,140201558532279),(1022,7121285486749557342374),(1023,1135039063399162028),(1040,633898146676441610717519790248),(1043,1728674),(1056,4612172441275964235802),(1059,7121289989799294681252),(1062,140201558532283),(1063,12080971813),(1064,17047683254),(1082,13020651699),(1083,124258908389563),(1089,1711436585461309493),(1092,105565330595899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1859804,get4 s1859804 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1859804 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x18cc1b0843d062d 0x29c1bd8325052e 0x29c3cb84e8814f 0x2cc04a8557014a) (w 0x1dc1ff805500b2 0x1b202ac3510b4a 0x6429e8559075e 0x14bc2af8579007e)) (q (w 0x1541a885a507fe 0xe7c14e83b280b3 0x25621e8827073a 0x1dc1ff811110ed) (w 0x19c405f877a814f 0x440e6869d0752 0x37c2d140bf8a6a 0x16e405f803f0a96))) (q (q (w 0xc3c053839908b2 0xa5c013806b08d6 0x15402f85a5053a 0xd44335851d096e) (w 0x1dc2ef809500b2 0x1a2c0f4402787fe 0x1ac122813f06c2 0x1ae43a85150962)) (q (w 0x1ac37d83710a6d 0x1dc08880270746 0xd44335805507fe 0xc8417f402780b2) (w 0x1a84229864b06c2 0x16d403b83ff090e 0xe042d9405581a6 0x135430984ef00aa)))) (q (q (q (w 0x17c2d685a5099e 0x166202ac0d30b6a 0x28c2d9801f0096 0x55402a825d043a) (w 0x16341ff81c30a92 0x169406985b500be 0x1bb4059404b8a72 0x15f202cc53900be)) (q (w 0x3cc02a821d0dbe 0x157c02c85b30146 0x16341ff85390096 0x12e2d280d30b6a) (w 0x1bb401381410139 0x15242af80470b66 0xd40e581c50652 0x163402f85ad0096))) (q (q (w 0x169406980770b6a 0x92c043856c8097 0x1562be821f0a7e 0x151c1d780eb00d9) (w 0xffc00c80270b2e 0xf7c02f81c50396 0x6fa013c04b0b4a 0x55405c825709a6)) (q (w 0xa1c166405987be 0x1940a784ad0006 0xf14084809100ce 0x3941a1851d0a2a) (w 0xbdc1a084a31082 0x150c29f853d06a2 0x155402a80590a8e 0x100c0ca80270afa))))) (q (q (q (q (w 0x72c1ff8019006a 0x16941ef805f038a 0x3542a740038096 0x1694001859d0aca) (w 0x640e581c50096 0xebc064400387fe 0x16442c3854107be 0x12c2d2805f0006)) (q (w 0xffc00c81cb038a 0x7140e580d301e2 0x167c06a85508007 0xc02385670b26) (w 0x640e581c50652 0x1dc1ff85a501a6 0x34c2d540038096 0x2ec31a86a88033))) (q (q (w 0x11c24386a10146 0x1dc1ff85ab004f 0x152c030404781a6 0xc2d2801f00ab) (w 0x70c00c805f008e 0xc941f685ce80b3 0x73406680df052e 0x169403b83ff001e)) (q (w 0x17c02c85b90096 0x3e00180470032 0x119a025c1210b9d 0x16a429b8589041e) (w 0x1962ad806185aa 0xffc2dc800f0096 0x17c15e80030b4a 0xe02c8019008e)))) (q (q (q (w 0xe7c39580d700a9 0x17c001843d104e 0x1dc1ff80470032 0xc3422c40038b4a) (w 0x444063843d073a 0x3e001807707fe 0x121c2dc82bd00c9 0x115400780210032)) (q (w 0xca439580030b4a 0xa52007c07707fe 0xa7418c8485013e 0x3c22c4021873a) (w 0x182007c0770006 0x23a023c5b9057a 0x16541d4815309d2 0x10fc2d485370b12))) (q (q (w 0x11c2ad85a3057a 0x6402f84870b4a 0x195422a8459064a 0xe03b8003001e) (w 0xc06987430b55 0x1494297400f80ee 0x168c2028403011a 0x16a42be85450b2a)) (q (w 0x16ac2d08027037a 0x34c1ff80a105aa 0x152c0e081950b4a 0x1dc0db80d1038e) (w 0xe001800f0392 0x9c404b82650155 0x124c0e0820d04d6 0x1604d8004801f)))))) (q (q (q (q (q (w 0x6630985d30b49 0x643e183830071 0x88c1ed836f0206 0x6625f86130ba2) (w 0x162201cc2bd0a2d 0x3641ea40198032 0xe0c20384970762 0xf6c44187cd0b4a)) (q (w 0x184c0f881cf0f5a 0xe200cc0a10032 0x6401cc61308ba 0xe602f80388033) (w 0x1694023c6131105 0x12e425e80008097 0x153400a84b3034e 0x144428818503ea))) (q (q (w 0x5e401c8019097e 0x118c03c82cb0096 0xf0c26081f102f6 0x630987ad0f86) (w 0x30c2a68185040d 0x1eb4000845d10a2 0x11c2db86130072 0x6a000c0510032)) (q (w 0xf242f08101015e 0x71c24b815d077a 0x664138442802b 0x211a003c6d5000d) (w 0x1ff200dc165041a 0xac026403982da 0x177c10e83290dca 0x1bec38b87010042)))) (q (q (q (w 0x17c0138111104e 0x35c1c18413073a 0xa3437780ef073e 0x861dc83830826) (w 0xa2013c1af05e5 0x6c249800f01ea 0x602007c0810362 0x1043cd401b890e)) (q (w 0xae0d881910053 0x188411680070679 0xce44414007836e 0x1234071404187ca) (w 0x12e20981bc808f 0x14623786b30365 0x15603186730a85 0x90c31b807d0c39))) (q (q (w 0x7ac0f780b10afa 0x186142811880b3 0x382031c48d0c29 0x179c2078375061e) (w 0xec4204862f00c6 0x19640014065891a 0x7f4003406787fe 0xbc43e3400780de)) (q (w 0x6dc08a80390c42 0x51a01cc1bd091e 0x1840e9406b816e 0xc04019844304ea) (w 0xce018838300de 0x1860ad80350045 0xa74413800b063d 0x1f7420e87dd033e))))) (q (q (q (q (w 0x2e13c86fb006e 0x12d41d387c300a9 0xde1dc800305b6 0x37418b84790241) (w 0xee43258325052e 0x1de24780c480db 0x5c0ff8005021d 0x5e03a855a800b)) (q (w 0x75203ac38b0f4d 0x884083814d023e 0x47428083ca80f3 0xf8c08280c102a2) (w 0x1e603c85cb0942 0xba003c493000d 0x55a017c3b700c2 0xc003803b00c2))) (q (q (w 0x5b405a85dd0102 0x1622003c02f0076 0xf7c041403b878e 0x165401d807d8b4a) (w 0x6d401785370b46 0x16ac03785a10b12 0x156a01dc0070b52 0x29434881f3026e)) (q (w 0x1f401a82d50a6e 0xd401785370b2a 0x168c2d082bd0252 0x1bc01d85ab0b52) (w 0xbc2ca403b800e 0x1b3428e84b702ce 0x168403d85a50006 0x168c030854500de)))) (q (q (q (w 0x16a401d80390b12 0x90c031403b800e 0x118c02c855a80c7 0xf42a2407d8cd6) (w 0x16402d403d8b12 0x12ac01e855b002e 0x18c2d2807d0a42 0xe412182bd0b12)) (q (w 0x1c2d4806f00c2 0xa601485a8802f 0x16a400b806f0055 0x213c0214017800e) (w 0xaf400b855b0346 0x16a4030854500de 0x1772003c255000e 0x6d40178099003a))) (q (q (w 0x1bc0b680070b12 0x16ac36b80078076 0x6e00d856e802f 0x120a00ec4191099) (w 0x121c07c801d017a 0x84427401d802e 0x156c0f98197008a 0x1bc15e80070ade)) (q (w 0x742d480170b12 0x17b400287fe8057 0x104c013882700ea 0x1ec015838305de) (w 0x1600e806f002e 0x16002804b002d 0xedc24b80cb01a1 0x8cc03b401d8c96))))))) (q (q (q (q (q (q (w 0x9e003856f0302 0x213c3da84c3077d 0x1c2b7817707c2 0x9c2c480050b46) (w 0xeac2d2402b81ce 0xae015855b026e 0x16ac1d4806d0b29 0xac2a285a50892)) (q (w 0x60403d80070ade 0xe8a015c0070ade 0x76421c82ed01da 0x1b440a180a91042) (w 0xec420487d5091a 0x10a403685448073 0x22c28e8595096e 0xc2d283df0d9a))) (q (q (w 0x168401580170072 0x162400285a300de 0x3cc2d44005804e 0x1c2b78181000a) (w 0x169413784a4800b 0x16a2003c5b9057a 0x7c0408017826e 0x1c8429b40278112)) (q (w 0x1274229802d0b12 0x16a4002857d0b56 0x15f4444804c8057 0xac02f8039800a) (w 0xae3d5801700ae 0x5c2bb800b0939 0x17ec2d0403b8f56 0x14dc444870500be)))) (q (q (q (w 0xac153849d0b12 0x142be87ab0076 0x172015c0170b52 0x16841a885a507ca) (w 0x5c2d4800500be 0xee07b802b0772 0xb42d28031006d 0x16a4014849d0c5a)) (q (w 0x5c01583b90076 0xec039800b004e 0x9c01583b90026 0x1541ee80ce8027) (w 0xd9405640178a96 0x12a4014c5ab004f 0x16840098081003e 0x121c014402b8062))) (q (q (w 0x7c01885a10056 0xae00980298102 0x58c011802101ed 0x6a015c02b0386) (w 0x70c15381630046 0x148c00b40238026 0x16ac111836508ee 0x142be84870b12)) (q (w 0x5e01285a10102 0x4c040801f004d 0x151403c85a2804f 0xd4c198832f06ee) (w 0xc62d0836706c6 0xc429b81490b29 0x1d241648589015a 0x1442b7821d03d6))))) (q (q (q (q (w 0x9c2d5800b018a 0x942d08023002e 0x142be801f0056 0x6a005c0130102) (w 0x2c00bc651006a 0x2042d2400b8026 0x2e005801b8026 0x9d435e806b0031)) (q (w 0x19c088839f053a 0xffc04080030706 0xc014801a8033 0x2c00c83b90102) (w 0x2e00980170026 0x1652009c7050071 0xc2d485b90116 0xd42678248802f))) (q (q (w 0x156c2c480010446 0x142be84490ade 0x16ac04085a90016 0x130c024400180ca) (w 0x6e00085a48033 0x1c409a801909a1 0x16240f6803500c2 0x142be801b0ab6)) (q (w 0x6e07b80198016 0x2742a2401f80da 0x2c1a885a50ab6 0x142be821f0002) (w 0x192a011c0190ade 0x168401185a9090e 0x162400f801b00be 0x96243812e803f)))) (q (q (q (w 0x17c000800b000a 0x9c01f8012804f 0x60400c805f0042 0x5a009c0190ade) (w 0x40058005004a 0x2e02f85a1003e 0x121c2d480230b11 0x17c2d0800b0952)) (q (w 0x4c00f80010a96 0x600085a50036 0x2e000802f0039 0x4e00282190b51) (w 0x11ca005c00b0b29 0x6dc36b401780fe 0x69c02240198002 0x54016884f0a8a))) (q (q (w 0x2c14f80110a6e 0x116c002857d03e2 0x156c2d580190762 0x2042d48001092e) (w 0x406d81c9008e 0xa7c22e80068023 0x16a2003c0110016 0x1a2400380158f06)) (q (w 0x132411c83a70ede 0x1e000848f00be 0x4a00cc7830001 0x642ad85450332) (w 0x437780070ade 0xebc02040078022 0x2c002857d0a8a 0x442d485a50ab6)))))) (q (q (q (w 0x1404286d6800b 0x1600385ab0002 0xf6c0a581eb002d 0x130c34380e902f2) (w 0x1a2009c4f70976 0xde41a786fd0006 0x3400984eb0a12 0x151429b884f034e)) (q (w 0xe9c17b83650ab6 0x11242b781b70bf2 0x168438882d50b4a 0x140278493051e) (w 0xa7c00080070b56 0x141a002c0110016 0x15bc385816502a6 0x151422483df075e))) (q (q (w 0x70401980090b46 0x2c2d28001000a 0xf94041400788ba 0x169429b80070b42) (w 0x3c36b40078016 0x400385a9045e 0x14c00a4007800a 0xe9c1f580030b46)) (q (w 0x16ac02f85a10126 0x2c00085a5000e 0x140e08191000a 0xd436b40038002) (w 0xc000873d0b56 0x512 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h42 h48 h58 h59 h64 h106 h107 h112 h114 h115 h122 h125
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u50 := (R (R (R Z4116 u42 42) u106 106) u114 114)
  have good : Claims4 f s1859804 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1513,Z2808,(R u1 Z15 1)⟩,⟨(R u70 Z668 70),(R u65 Z1684 65),(R (R Z3259 u123 123) u125 125),(R u70 Z668 70)⟩,⟨Z1003,(R u121 (R u107 Z2102 107) 121),Z3809,Z1003⟩,⟨(R Z1318 u122 122),(R (R u48 Z2461 48) u64 64),Z4086,(R Z1318 u122 122)⟩⟩,⟨⟨(R u71 Z311 71),Z1536,Z2856,(R u71 Z311 71)⟩,⟨(R u71 Z730 71),Z1824,Z3320,(R u71 Z730 71)⟩,⟨(R u70 Z1089 70),Z2223,Z3879,(R u70 Z1089 70)⟩,⟨Z1383,(R (R u115 Z2644 115) u123 123),(R (R Z4114 u42 42) u106 106),Z1383⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),Z1572,(R u121 Z2944 121),(R (R Z469 u66 66) u106 106)⟩,⟨(R u50 Z858 50),Z1895,Z3564,(R u50 Z858 50)⟩,⟨(R u71 Z1150 71),Z2315,Z4035,(R u71 Z1150 71)⟩,⟨Z1414,(R Z2699 u114 114),Z4167,Z1414⟩⟩,⟨⟨Z578,Z1617,(R (R (R Z3180 u58 58) u61 61) u64 64),Z578⟩,⟨(R u115 Z939 115),Z1952,Z3733,(R u115 Z939 115)⟩,⟨(R Z1212 u72 72),Z2382,Z4059,(R Z1212 u72 72)⟩,⟨(R Z1476 u125 125),(R u50 Z2758 50),(R Z1476 u125 125),(R Z1476 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1518,(R u115 Z2837 115),(R u65 Z33 65)⟩,⟨(R u70 Z676 70),(R (R Z1742 u66 66) u114 114),Z3292,(R u70 Z676 70)⟩,⟨Z1022,(R u121 Z2109 121),Z3828,Z1022⟩,⟨Z1353,(R u121 Z2531 121),(R (R Z4091 u42 42) u106 106),Z1353⟩⟩,⟨⟨(R u1 Z373 1),Z1546,(R Z2881 u64 64),(R u1 Z373 1)⟩,⟨Z777,Z1832,Z3335,Z777⟩,⟨(R u70 Z1097 70),(R u107 Z2259 107),Z3885,(R u70 Z1097 70)⟩,⟨Z1392,(R u50 Z2659 50),(R (R Z4121 u42 42) u106 106),Z1392⟩⟩,⟨⟨(R u107 Z507 107),Z1578,(R u59 (R u57 Z3012 57) 59),(R u107 Z507 107)⟩,⟨Z876,Z1905,Z3589,Z876⟩,⟨(R u71 Z1156 71),(R Z2326 u125 125),Z4043,(R u71 Z1156 71)⟩,⟨Z1420,(R (R Z2722 u49 49) u61 61),Z1420,Z1420⟩⟩,⟨⟨Z609,Z1634,Z3198,Z609⟩,⟨Z977,(R u71 Z1999 71),Z3759,Z977⟩,⟨(R u121 Z1251 121),(R u107 Z2419 107),Z4063,(R u121 Z1251 121)⟩,⟨(R Z1480 u125 125),Z2781,(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1523,Z2841,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u7 Z688 7),(R (R (R Z1772 u3 3) u43 43) u51 51),Z3301,(R u7 Z688 7)⟩,⟨Z1039,(R u107 Z2203 107),Z3861,Z1039⟩,⟨(R Z1372 u123 123),(R (R u50 (R Z2563 u49 49) 50) u58 58),Z4100,(R Z1372 u123 123)⟩⟩,⟨⟨(R u65 Z405 65),Z1563,Z2906,(R u65 Z405 65)⟩,⟨(R u65 Z824 65),Z1846,Z3376,(R u65 Z824 65)⟩,⟨(R u70 Z1103 70),Z2280,Z4017,(R u70 Z1103 70)⟩,⟨Z1405,(R u115 Z2678 115),Z4159,Z1405⟩⟩,⟨⟨(R u107 Z519 107),Z1585,Z3098,(R u107 Z519 107)⟩,⟨(R (R Z896 u66 66) u114 114),(R u70 Z1940 70),Z3616,(R (R Z896 u66 66) u114 114)⟩,⟨Z1174,(R u48 Z2332 48),Z4047,Z1174⟩,⟨(R (R Z1450 u25 25) u61 61),Z2733,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩⟩,⟨⟨Z625,Z1639,(R (R Z3207 u122 122) u125 125),Z625⟩,⟨Z987,(R u71 Z2004 71),Z3763,Z987⟩,⟨(R u121 Z1258 121),Z2424,Z4072,(R u121 Z1258 121)⟩,⟨Z1488,Z2788,Z1488,Z1488⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1531,Z2846,(R u70 Z278 70)⟩,⟨(R u71 Z723 71),(R u115 Z1784 115),(R Z3311 u112 112),(R u71 Z723 71)⟩,⟨(R Z1051 u69 69),(R (R u107 Z2219 107) u123 123),Z3875,(R Z1051 u69 69)⟩,⟨Z1377,(R u115 Z2636 115),Z4108,Z1377⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),Z1567,Z2910,(R (R Z443 u2 2) u42 42)⟩,⟨(R u65 Z832 65),Z1880,Z3417,(R u65 Z832 65)⟩,⟨(R u71 Z1142 71),Z2304,Z4027,(R u71 Z1142 71)⟩,⟨Z1410,(R u115 Z2682 115),Z4163,Z1410⟩⟩,⟨⟨Z561,(R Z1610 u64 64),(R (R Z3102 u122 122) u123 123),Z561⟩,⟨Z929,(R u70 Z1947 70),Z3620,Z929⟩,⟨Z1194,(R (R Z2376 u106 106) u112 112),Z4051,Z1194⟩,⟨Z1460,(R Z2752 u125 125),Z1460,Z1460⟩⟩,⟨⟨(R u6 Z651 6),(R u65 Z1676 65),Z3245,(R u6 Z651 6)⟩,⟨Z999,(R (R Z2059 u72 72) u112 112),Z3780,Z999⟩,⟨(R (R Z1291 u25 25) u58 58),(R (R u48 Z2456 48) u64 64),Z4076,(R (R Z1291 u25 25) u58 58)⟩,⟨Z1509,(R Z2801 u114 114),Z1509,Z1509⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1514,Z2809,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u70 Z670 70),Z1687,(R (R Z3260 u123 123) u125 125),(R u70 Z670 70)⟩,⟨Z1004,(R u121 (R u107 Z2104 107) 121),Z3823,Z1004⟩,⟨(R Z1319 u122 122),(R u121 (R u115 Z2525 115) 121),Z4087,(R Z1319 u122 122)⟩⟩,⟨⟨(R u71 Z312 71),Z1538,Z2859,(R u71 Z312 71)⟩,⟨(R u71 Z732 71),Z1825,Z3321,(R u71 Z732 71)⟩,⟨(R u70 Z1091 70),(R u48 Z2241 48),Z3880,(R u70 Z1091 70)⟩,⟨Z1386,(R (R u115 Z2645 115) u123 123),(R (R Z4118 u42 42) u106 106),Z1386⟩⟩,⟨⟨(R (R Z472 u66 66) u106 106),Z1573,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R Z472 u66 66) u106 106)⟩,⟨(R u50 Z860 50),(R Z1900 u69 69),Z3566,(R u50 Z860 50)⟩,⟨(R u71 Z1152 71),Z2317,Z4036,(R u71 Z1152 71)⟩,⟨Z1416,Z2700,Z1416,Z1416⟩⟩,⟨⟨Z580,Z1622,(R (R (R Z3181 u58 58) u61 61) u64 64),Z580⟩,⟨(R u115 Z942 115),(R u71 Z1993 71),Z3735,(R u115 Z942 115)⟩,⟨(R Z1213 u72 72),(R u48 Z2384 48),Z4060,(R Z1213 u72 72)⟩,⟨(R Z1477 u125 125),(R u50 Z2760 50),(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1519,(R u115 Z2838 115),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z677 70),(R (R (R Z1743 u66 66) u106 106) u114 114),Z3294,(R u70 Z677 70)⟩,⟨(R Z1027 u5 5),(R u107 Z2197 107),Z3829,(R Z1027 u5 5)⟩,⟨Z1365,(R u121 Z2532 121),Z4093,Z1365⟩⟩,⟨⟨(R u65 Z396 65),Z1547,(R Z2884 u64 64),(R u65 Z396 65)⟩,⟨(R (R Z787 u72 72) u112 112),Z1835,Z3339,(R (R Z787 u72 72) u112 112)⟩,⟨(R u70 Z1099 70),Z2269,Z3886,(R u70 Z1099 70)⟩,⟨Z1402,(R u50 Z2660 50),(R (R Z4122 u42 42) u106 106),Z1402⟩⟩,⟨⟨(R u107 Z510 107),Z1579,Z3095,(R u107 Z510 107)⟩,⟨Z882,(R u6 Z1925 6),Z3591,Z882⟩,⟨Z1163,(R Z2327 u125 125),Z4044,Z1163⟩,⟨Z1421,(R (R Z2725 u49 49) u61 61),Z1421,Z1421⟩⟩,⟨⟨Z616,Z1635,Z3204,Z616⟩,⟨Z978,(R u71 Z2000 71),Z3760,Z978⟩,⟨(R u121 Z1252 121),(R u107 Z2420 107),Z4064,(R u121 Z1252 121)⟩,⟨Z1481,Z2782,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1525,(R u115 Z2843 115),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z714 71),(R u107 Z1774 107),Z3303,(R u71 Z714 71)⟩,⟨Z1041,(R u107 Z2207 107),Z3868,Z1041⟩,⟨(R Z1374 u123 123),(R u115 Z2623 115),Z4101,(R Z1374 u123 123)⟩⟩,⟨⟨(R u65 Z408 65),Z1564,Z2907,(R u65 Z408 65)⟩,⟨(R u65 Z826 65),Z1849,Z3378,(R u65 Z826 65)⟩,⟨Z1105,(R (R Z2297 u41 41) u61 61),Z4019,Z1105⟩,⟨Z1406,(R u115 Z2679 115),Z4160,Z1406⟩⟩,⟨⟨(R Z521 u67 67),Z1586,(R (R Z3099 u122 122) u123 123),(R Z521 u67 67)⟩,⟨(R (R Z897 u66 66) u114 114),(R u70 Z1941 70),Z3617,(R (R Z897 u66 66) u114 114)⟩,⟨Z1178,(R u48 Z2333 48),Z4048,Z1178⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z2747 u125 125),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩⟩,⟨⟨(R Z627 u69 69),(R u1 Z1644 1),(R Z3208 u125 125),(R Z627 u69 69)⟩,⟨Z989,Z2005,Z3764,Z989⟩,⟨(R u121 Z1260 121),(R u107 Z2425 107),Z4073,(R u121 Z1260 121)⟩,⟨Z1494,Z2793,Z1494,Z1494⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1533,Z2847,(R u70 Z279 70)⟩,⟨(R u71 Z726 71),(R u115 (R u107 Z1786 107) 115),(R Z3313 u112 112),(R u71 Z726 71)⟩,⟨(R Z1053 u69 69),(R (R u107 Z2220 107) u123 123),Z3876,(R Z1053 u69 69)⟩,⟨Z1378,(R u115 Z2639 115),Z4109,Z1378⟩⟩,⟨⟨Z450,Z1569,Z2911,Z450⟩,⟨(R u65 Z837 65),Z1883,Z3510,(R u65 Z837 65)⟩,⟨(R u71 Z1144 71),Z2306,Z4028,(R u71 Z1144 71)⟩,⟨Z1411,(R u115 Z2683 115),Z4164,Z1411⟩⟩,⟨⟨Z569,(R Z1611 u64 64),(R Z3103 u123 123),Z569⟩,⟨(R u115 Z931 115),(R u70 Z1949 70),Z3645,(R u115 Z931 115)⟩,⟨Z1198,(R (R Z2377 u106 106) u112 112),(R (R Z4052 u42 42) u106 106),Z1198⟩,⟨Z1466,Z2753,Z1466,Z1466⟩⟩,⟨⟨(R u70 Z661 70),(R u65 Z1679 65),Z3246,(R u70 Z661 70)⟩,⟨Z1000,(R (R Z2061 u72 72) u112 112),Z3783,Z1000⟩,⟨(R (R Z1294 u25 25) u58 58),(R (R u48 Z2458 48) u64 64),Z4077,(R (R Z1294 u25 25) u58 58)⟩,⟨Z1510,(R Z2802 u114 114),Z1510,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1516,Z2810,(R u65 Z31 65)⟩,⟨(R u70 Z673 70),Z1693,(R (R Z3263 u123 123) u125 125),(R u70 Z673 70)⟩,⟨Z1013,(R u121 (R u107 Z2106 107) 121),Z3826,Z1013⟩,⟨(R Z1320 u122 122),(R u121 (R u115 Z2528 115) 121),Z4089,(R Z1320 u122 122)⟩⟩,⟨⟨(R u71 Z313 71),Z1541,Z2869,(R u71 Z313 71)⟩,⟨(R u48 Z758 48),Z1828,Z3331,(R u48 Z758 48)⟩,⟨(R u70 Z1093 70),(R u107 Z2257 107),Z3881,(R u70 Z1093 70)⟩,⟨Z1387,(R (R u115 Z2646 115) u123 123),(R (R Z4119 u42 42) u106 106),Z1387⟩⟩,⟨⟨(R (R Z473 u66 66) u106 106),Z1575,(R u59 (R u57 Z3000 57) 59),(R (R Z473 u66 66) u106 106)⟩,⟨Z872,(R Z1901 u69 69),Z3568,Z872⟩,⟨(R u71 Z1153 71),(R Z2323 u125 125),(R (R Z4037 u42 42) u106 106),(R u71 Z1153 71)⟩,⟨Z1417,Z2716,Z1417,Z1417⟩⟩,⟨⟨Z590,Z1623,(R (R Z3182 u61 61) u64 64),Z590⟩,⟨(R Z945 u67 67),(R u71 Z1994 71),Z3756,(R Z945 u67 67)⟩,⟨(R u121 Z1246 121),(R u48 Z2385 48),Z4061,(R u121 Z1246 121)⟩,⟨(R Z1478 u125 125),(R u50 Z2764 50),(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩⟩,⟨⟨⟨Z161,Z1520,(R u115 Z2839 115),Z161⟩,⟨(R u70 Z679 70),(R (R (R Z1744 u66 66) u106 106) u114 114),Z3295,(R u70 Z679 70)⟩,⟨Z1032,(R u107 Z2198 107),Z3830,Z1032⟩,⟨(R Z1370 u123 123),(R u50 Z2560 50),Z4097,(R Z1370 u123 123)⟩⟩,⟨⟨(R u65 Z399 65),Z1561,(R Z2885 u64 64),(R u65 Z399 65)⟩,⟨(R (R Z789 u72 72) u112 112),Z1837,Z3341,(R (R Z789 u72 72) u112 112)⟩,⟨(R u70 Z1100 70),(R (R Z2275 u106 106) u112 112),Z4015,(R u70 Z1100 70)⟩,⟨Z1403,(R u50 Z2663 50),Z4135,Z1403⟩⟩,⟨⟨(R u107 Z513 107),Z1581,Z3096,(R u107 Z513 107)⟩,⟨(R (R Z894 u66 66) u114 114),Z1926,Z3596,(R (R Z894 u66 66) u114 114)⟩,⟨Z1168,(R Z2328 u125 125),Z4045,Z1168⟩,⟨Z1422,Z2729,Z1422,Z1422⟩⟩,⟨⟨Z619,Z1636,(R (R Z3205 u122 122) u125 125),Z619⟩,⟨Z982,(R u71 Z2002 71),Z3761,Z982⟩,⟨(R u121 Z1255 121),(R u107 Z2421 107),Z4065,(R u121 Z1255 121)⟩,⟨Z1482,Z2783,Z1482,Z1482⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1526,(R u115 Z2844 115),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u71 Z717 71),(R u115 Z1775 115),Z3305,(R u71 Z717 71)⟩,⟨Z1045,(R u107 Z2214 107),Z3873,Z1045⟩,⟨Z1375,(R u115 Z2624 115),(R (R Z4102 u42 42) u106 106),Z1375⟩⟩,⟨⟨(R u65 Z411 65),Z1565,Z2908,(R u65 Z411 65)⟩,⟨(R u65 Z828 65),Z1850,Z3384,(R u65 Z828 65)⟩,⟨(R u7 Z1124 7),(R (R Z2299 u41 41) u61 61),Z4020,(R u7 Z1124 7)⟩,⟨Z1407,(R u115 Z2680 115),Z4161,Z1407⟩⟩,⟨⟨Z527,Z1587,(R (R Z3100 u122 122) u123 123),Z527⟩,⟨Z926,(R u70 Z1944 70),Z3618,Z926⟩,⟨Z1181,Z2363,Z4049,Z1181⟩,⟨(R Z1452 u61 61),(R Z2748 u125 125),(R Z1452 u61 61),(R Z1452 u61 61)⟩⟩,⟨⟨(R Z628 u69 69),(R u65 Z1670 65),(R (R Z3209 u122 122) u125 125),(R Z628 u69 69)⟩,⟨Z990,Z2011,Z3776,Z990⟩,⟨(R u121 Z1261 121),(R u107 Z2427 107),Z4074,(R u121 Z1261 121)⟩,⟨Z1499,Z2794,Z1499,Z1499⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1534,(R u115 Z2849 115),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u71 Z727 71),(R u115 (R u107 Z1789 107) 115),(R Z3314 u112 112),(R u71 Z727 71)⟩,⟨Z1079,(R (R u107 Z2221 107) u123 123),Z3877,Z1079⟩,⟨Z1380,(R (R u115 Z2641 115) u123 123),Z4111,Z1380⟩⟩,⟨⟨Z453,Z1570,(R u121 Z2942 121),Z453⟩,⟨Z840,Z1889,Z3524,Z840⟩,⟨(R u71 Z1146 71),Z2309,Z4032,(R u71 Z1146 71)⟩,⟨Z1412,Z2691,Z4165,Z1412⟩⟩,⟨⟨Z574,(R Z1612 u64 64),Z3158,Z574⟩,⟨(R u115 Z933 115),(R u70 Z1950 70),Z3654,(R u115 Z933 115)⟩,⟨Z1207,(R (R Z2378 u106 106) u112 112),Z4054,Z1207⟩,⟨Z1468,(R u50 Z2754 50),Z1468,Z1468⟩⟩,⟨⟨(R u70 Z664 70),(R u65 Z1681 65),Z3247,(R u70 Z664 70)⟩,⟨Z1001,(R (R Z2062 u72 72) u112 112),Z3801,Z1001⟩,⟨Z1307,(R (R u48 Z2459 48) u64 64),(R (R Z4079 u42 42) u106 106),Z1307⟩,⟨Z1511,(R Z2805 u114 114),Z1511,Z1511⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1517,(R u115 Z2833 115),(R u65 Z32 65)⟩,⟨(R u70 Z674 70),Z1694,Z3291,(R u70 Z674 70)⟩,⟨Z1019,(R u121 Z2107 121),Z3827,Z1019⟩,⟨(R Z1321 u122 122),(R u121 (R u115 Z2529 115) 121),Z4090,(R Z1321 u122 122)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1545,(R Z2880 u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z768,Z1829,Z3333,Z768⟩,⟨(R u70 Z1095 70),(R u107 Z2258 107),Z3884,(R u70 Z1095 70)⟩,⟨Z1389,Z2647,(R (R Z4120 u42 42) u106 106),Z1389⟩⟩,⟨⟨(R u107 Z504 107),Z1576,(R u59 (R u57 Z3003 57) 59),(R u107 Z504 107)⟩,⟨Z873,(R Z1904 u69 69),Z3570,Z873⟩,⟨(R u71 Z1155 71),(R Z2325 u125 125),Z4039,(R u71 Z1155 71)⟩,⟨Z1419,(R (R Z2721 u49 49) u61 61),Z1419,Z1419⟩⟩,⟨⟨Z599,Z1624,(R (R Z3184 u58 58) u64 64),Z599⟩,⟨Z951,(R u71 Z1997 71),Z3758,Z951⟩,⟨(R u121 Z1249 121),(R u48 Z2386 48),Z4062,(R u121 Z1249 121)⟩,⟨(R Z1479 u125 125),(R u50 Z2771 50),(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1522,Z2840,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z682,(R (R (R Z1745 u66 66) u106 106) u114 114),Z3297,Z682⟩,⟨Z1035,(R u107 Z2201 107),Z3854,Z1035⟩,⟨(R Z1371 u123 123),(R (R u50 (R Z2562 u49 49) 50) u58 58),Z4099,(R Z1371 u123 123)⟩⟩,⟨⟨(R u65 Z402 65),Z1562,Z2903,(R u65 Z402 65)⟩,⟨(R u65 Z821 65),Z1839,Z3373,(R u65 Z821 65)⟩,⟨(R u70 Z1102 70),Z2278,Z4016,(R u70 Z1102 70)⟩,⟨Z1404,Z2666,Z4158,Z1404⟩⟩,⟨⟨(R u107 Z516 107),Z1584,Z3097,(R u107 Z516 107)⟩,⟨(R (R Z895 u66 66) u114 114),(R u70 Z1938 70),Z3615,(R (R Z895 u66 66) u114 114)⟩,⟨Z1172,Z2329,Z4046,Z1172⟩,⟨Z1428,Z2730,Z1428,Z1428⟩⟩,⟨⟨Z622,Z1637,(R (R Z3206 u122 122) u125 125),Z622⟩,⟨Z985,(R u71 Z2003 71),Z3762,Z985⟩,⟨(R u121 Z1257 121),Z2422,(R (R Z4066 u42 42) u106 106),(R u121 Z1257 121)⟩,⟨Z1485,Z2787,Z1485,Z1485⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1528,(R u115 Z2845 115),(R u70 Z277 70)⟩,⟨(R u71 Z720 71),(R u115 (R u107 Z1780 107) 115),Z3308,(R u71 Z720 71)⟩,⟨Z1048,(R (R u107 Z2217 107) u123 123),Z3874,Z1048⟩,⟨Z1376,(R u115 Z2626 115),Z4104,Z1376⟩⟩,⟨⟨Z417,Z1566,Z2909,Z417⟩,⟨(R u65 Z830 65),Z1852,Z3385,(R u65 Z830 65)⟩,⟨(R u71 Z1139 71),Z2303,(R (R Z4021 u42 42) u106 106),(R u71 Z1139 71)⟩,⟨Z1408,(R u115 Z2681 115),Z4162,Z1408⟩⟩,⟨⟨Z554,(R Z1609 u64 64),(R (R Z3101 u122 122) u123 123),Z554⟩,⟨(R u115 Z928 115),(R u70 Z1946 70),Z3619,(R u115 Z928 115)⟩,⟨Z1191,Z2365,Z4050,Z1191⟩,⟨(R (R Z1453 u25 25) u61 61),(R Z2751 u125 125),(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩⟩,⟨⟨(R Z632 u69 69),(R u65 Z1673 65),(R (R Z3235 u61 61) u64 64),(R Z632 u69 69)⟩,⟨Z995,(R u48 Z2028 48),Z3778,Z995⟩,⟨Z1269,(R u48 Z2439 48),Z4075,Z1269⟩,⟨Z1508,(R Z2800 u114 114),Z1508,Z1508⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1535,(R u115 Z2850 115),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u71 Z729 71),Z1799,Z3319,(R u71 Z729 71)⟩,⟨(R u70 Z1086 70),(R (R u107 Z2222 107) u123 123),Z3878,(R u70 Z1086 70)⟩,⟨Z1381,(R (R u115 Z2642 115) u123 123),Z4112,Z1381⟩⟩,⟨⟨Z459,Z1571,(R u121 Z2943 121),Z459⟩,⟨Z845,Z1892,Z3534,Z845⟩,⟨(R u71 Z1148 71),Z2311,Z4033,(R u71 Z1148 71)⟩,⟨Z1413,Z2693,Z4166,Z1413⟩⟩,⟨⟨Z577,(R Z1613 u64 64),(R (R (R Z3179 u58 58) u61 61) u64 64),Z577⟩,⟨(R u115 Z937 115),(R u70 Z1951 70),Z3675,(R u115 Z937 115)⟩,⟨(R Z1210 u72 72),(R (R Z2381 u106 106) u112 112),Z4058,(R Z1210 u72 72)⟩,⟨Z1471,Z2755,Z1471,Z1471⟩⟩,⟨⟨(R u70 Z667 70),(R u65 Z1682 65),(R (R Z3258 u123 123) u125 125),(R u70 Z667 70)⟩,⟨Z1002,(R (R Z2063 u72 72) u112 112),Z3806,Z1002⟩,⟨(R Z1317 u122 122),(R (R u48 Z2460 48) u64 64),Z4085,(R Z1317 u122 122)⟩,⟨Z1512,Z2806,Z1512,Z1512⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
