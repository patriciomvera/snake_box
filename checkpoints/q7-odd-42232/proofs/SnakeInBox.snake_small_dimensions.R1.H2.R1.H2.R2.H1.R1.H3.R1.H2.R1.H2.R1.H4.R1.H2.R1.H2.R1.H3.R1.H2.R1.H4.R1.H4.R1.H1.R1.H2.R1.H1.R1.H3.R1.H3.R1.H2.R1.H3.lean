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
private def s2475431 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15704662122) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 90673421238059478307651620) (lf 1053955576194228418) (lf 208915598770236)) (node (node (lf 663569) (lf 138551351017536) (lf 663569) (lf 663569)) (lf 34638307581975) (lf 1558297154291458122) (lf 3260687)) (node (lf 120407060603027) (lf 103916399583387) (lf 16040878247) (lf 3391835)) (node (lf 55528894275619) (lf 140200686117047) (lf 1135039063399170220) (lf 10201636888))) (node (node (node (lf 1122437) (lf 128653061865496) (lf 1122437) (lf 1122437)) (lf 11879702695) (lf 6376005711) (lf 1720444884026638398)) (node (node (lf 1946329107) (lf 139653681234026) (lf 1946329107) (lf 1946329107)) (lf 66524279136309) (lf 6241869853) (lf 3408169)) (node (lf 10805813397) (lf 35738221977645) (lf 16712016041) (lf 3457381)) (node (lf 100616656707747) (lf 11806208975238779568160) (lf 140203907735727) (lf 16644087928))) (node (node (node (lf 368657) (lf 100067638165556) (lf 368657) (lf 368657)) (lf 106114751783081) (lf 16174948559) (lf 141304224751809)) (node (lf 10268893331) (lf 66524279021593) (lf 6376087583) (lf 3408183)) (node (lf 10671579287) (lf 139100906021037) (lf 131407546245291) (lf 3482023)) (node (lf 89464347790445215167578120) (lf 1017928978064244931) (lf 13577312605488510795824) (lf 12886007872))) (node (node (node (lf 385055) (lf 136351656640566) (lf 385055) (lf 385055)) (lf 6863008549520194945170) (lf 14967005335) (lf 3482023)) (node (lf 119309428007061) (lf 136901614280857) (lf 1585318752055656480) (lf 3547567)) (node (lf 864779649745649808) (lf 69823350956091) (lf 68726792478765) (lf 3441021)) (node (lf 58827831861283) (lf 58829979623499) (lf 1040505) (lf 10201735192)))) (node (node (node (node (lf 1204359) (lf 16644186232) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 100344827939109294114947140) (lf 1711436585126035516)) (node (node (lf 1712273) (lf 131956025983066) (lf 1712273) (lf 1712273)) (lf 105015642841239) (lf 122610379350219) (lf 3424531)) (node (lf 120409073868947) (lf 855787295844155546) (lf 15973810342) (lf 3539291)) (node (lf 55528894341157) (lf 105015911309471) (lf 62129856929839) (lf 12214902838))) (node (node (node (lf 73735) (lf 139648178307096) (lf 73735) (lf 73735)) (lf 16040452267) (lf 14027448523) (lf 140203773386943)) (node (node (lf 3556974613) (lf 138555109113976) (lf 3556974613) (lf 3556974613)) (lf 31339772715033) (lf 761933) (lf 3162411)) (node (lf 14832345237) (lf 68723839311901) (lf 16175145129) (lf 3359083)) (node (lf 12282306727) (lf 141300197744825) (lf 140203773485263) (lf 1187847))) (node (node (node (lf 1417361) (lf 12080414772) (lf 1417361) (lf 1417361)) (lf 7084346957107568115856) (lf 1728659) (lf 1157564758855909568)) (node (lf 10671546515) (lf 136901614297269) (lf 17114587355) (lf 3440955)) (node (lf 14966579351) (lf 139101174472885) (lf 1071986469458690218) (lf 3375481)) (node (lf 101716168335497) (lf 6778560579) (lf 141303419347177) (lf 1106020))) (node (node (node (lf 1695889) (lf 119859250413626) (lf 1695889) (lf 1695889)) (lf 1387139475112755220) (lf 14899937430) (lf 3178761)) (node (lf 7969822190145161576584) (lf 136901614182553) (lf 1925347) (lf 3342667)) (node (lf 11208532131) (lf 69823350956079) (lf 68727060930637) (lf 3359103)) (node (lf 102816082649251) (lf 12175328513094859710530) (lf 8121032793) (lf 12080783412)))) (node (node (node (node (lf 1597587) (lf 17046839422) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 15906480331) (lf 140754468831452)) (node (node (lf 10403094675) (lf 15704342628) (lf 10403094675) (lf 10403094675)) (lf 855785096552530070) (lf 999920078253867162) (lf 3424537)) (node (lf 2214830107) (lf 35738222026805) (lf 62129454227497) (lf 3440993)) (node (lf 774711505958748292) (lf 140200551833775) (lf 69826438324271) (lf 14630821978))) (node (node (node (lf 1237127) (lf 105564391079976) (lf 1237127) (lf 1237127)) (lf 1450033) (lf 16040714443) (lf 140203706269886)) (node (lf 99516339658901) (lf 35737953542169) (lf 8389369933) (lf 3178801)) (node (lf 4228112411) (lf 95509714816837451367415836) (lf 61030211084331) (lf 3506539)) (node (lf 6715398561535624495238) (lf 9445602264933327044768) (lf 9372026984762365821102) (lf 11274616839))) (node (node (node (lf 1679493) (lf 138550545711156) (lf 1679493) (lf 1679493)) (lf 12550840499) (lf 186923151458372) (lf 3195139)) (node (lf 1253401) (lf 101717107875993) (lf 17114587343) (lf 3309885)) (node (lf 4362346527) (lf 139100905971869) (lf 1941613) (lf 3473785)) (node (lf 8560081976655523119240) (lf 15638143173) (lf 8892402629997261095088) (lf 16107233392))) (node (node (node (lf 1433759) (lf 136351925076026) (lf 1433759) (lf 1433759)) (lf 103915996881045) (lf 729113) (lf 3195149)) (node (lf 32437539397651) (lf 1531963) (lf 15772442787) (lf 3244369)) (node (lf 12013854883) (lf 69823216705567) (lf 139104127639757) (lf 3473791)) (node (lf 837765199746654370) (lf 120410282221763) (lf 141303956054201) (lf 12483436602)))) (node (node (node (node (lf 73733) (lf 102264782405656) (lf 73733) (lf 73733)) (lf 1433647) (lf 14832738501) (lf 139104060407996)) (node (node (lf 12013756563) (lf 17046683748) (lf 12013756563) (lf 12013756563)) (lf 1515577) (lf 1810525) (lf 3490077)) (node (lf 10805813403) (lf 33539064504365) (lf 16712081641) (lf 3539297)) (node (lf 1368103) (lf 9371810785588483047582) (lf 17114734831) (lf 15704563818))) (node (node (node (lf 9740061023700435124228) (lf 131952670539816) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 62126769446957) (lf 7583965263) (lf 141304358969585)) (node (lf 1237015) (lf 66524279119897) (lf 138553297830044) (lf 3424565)) (node (lf 10805829787) (lf 139101174472891) (lf 13355938164705535279146) (lf 3375473)) (node (lf 26940786647049) (lf 14161584323) (lf 62129454063665) (lf 12214255623))) (node (node (node (lf 918828892453732484) (lf 119858981978166) (lf 918828892453732484) (lf 918828892453732484)) (lf 12282388643) (lf 1531274456746983444) (lf 3326211)) (node (lf 84628054252200188107194376) (lf 106115288703129) (lf 6376005665) (lf 3408193)) (node (lf 4362346521) (lf 1564735) (lf 68726792478821) (lf 3219847)) (node (lf 1400875) (lf 127557845942408) (lf 1859795) (lf 16912539772))) (node (node (node (lf 1187857) (lf 12885721152) (lf 1187857) (lf 1187857)) (lf 828761849185206420) (lf 1777817) (lf 3326221)) (node (lf 50031738707987) (lf 1414164371881811994) (lf 1603340847951945764) (lf 3473749)) (node (lf 8338730055520019054755) (lf 106115691405487) (lf 1135039063399416012) (lf 1106053)) (node (lf 3020251173) (lf 129206509461699) (lf 136904768684216) (lf 14630920282))))) (node (node (node (node (node (lf 1204357) (lf 16107044881) (lf 1204357) (lf 1204357)) (lf 11879686315) (lf 5436448843) (lf 208915598639164)) (node (node (lf 1187977) (lf 139650862661696) (lf 1187977) (lf 1187977)) (lf 11437260579666835849238) (lf 1558297154291458074) (lf 3293455)) (node (lf 120409073885339) (lf 105015911211163) (lf 15973810402) (lf 3440987)) (node (lf 29140078370853) (lf 140200686117039) (lf 1957999) (lf 11275378728))) (node (node (node (lf 1220741) (lf 131951596797976) (lf 1220741) (lf 1220741)) (lf 12819243183) (lf 7449731147) (lf 141304358887647)) (node (node (lf 3556941843) (lf 136355548954736) (lf 3556941843) (lf 3556941843)) (lf 35737953558569) (lf 6241869901) (lf 3424553)) (node (lf 12684894365) (lf 35738221977629) (lf 1908905) (lf 3506533)) (node (lf 11342766243) (lf 11806208975238511067168) (lf 17114718443) (lf 16912523388))) (node (node (node (lf 630801) (lf 102266661453876) (lf 630801) (lf 630801)) (lf 106114751766697) (lf 1080978823360118928) (lf 141304224686273)) (node (lf 100615985504407) (lf 106115288719541) (lf 8523604047) (lf 3424567)) (node (lf 12819095707) (lf 139100906021021) (lf 130307900334251) (lf 3506545)) (node (lf 89464347826477860678582280) (lf 1613893) (lf 13577312605488242360368) (lf 14630469639))) (node (node (node (lf 9961593105864873607174) (lf 138550679928886) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1482805) (lf 14899937490) (lf 3514795)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 1585318752055590944) (lf 3211591)) (node (lf 1335331) (lf 35738356211759) (lf 68727060930661) (lf 3473789)) (node (lf 10994520702001000833058) (lf 58829979639883) (lf 991287) (lf 11274616849)))) (node (node (node (node (lf 1335431) (lf 16912449553) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 14027432139) (lf 141304224653533)) (node (node (lf 1204243) (lf 136354072559706) (lf 1204243) (lf 1204243)) (lf 100617327796375) (lf 121510733439179) (lf 3522835)) (node (lf 837756402579759250) (lf 846779546229620890) (lf 15973761190) (lf 3318163)) (node (lf 88253503491431971867082756) (lf 140200551866551) (lf 69826572574799) (lf 12483338298))) (node (node (node (lf 319495) (lf 98967321215016) (lf 319495) (lf 319495)) (lf 12819226791) (lf 14966989007) (lf 140754603065566)) (node (node (lf 3557007381) (lf 139654620758136) (lf 3557007381) (lf 3557007381)) (lf 66524279136297) (lf 1024093) (lf 3195179)) (node (lf 14832607389) (lf 68723570810925) (lf 16712016041) (lf 3391851)) (node (lf 11745419427) (lf 7121298999747529801888) (lf 140203773485231) (lf 1187975))) (node (node (node (lf 1679505) (lf 128654940913716) (lf 1679505) (lf 1679505)) (lf 8855234388183685070992) (lf 14698569923) (lf 1157563659344281792)) (node (lf 12282159251) (lf 106115288719529) (lf 14967070879) (lf 3506491)) (node (lf 14966841503) (lf 139101174472877) (lf 1071986469458493610) (lf 3408249)) (node (lf 128105521160357) (lf 6778626117) (lf 132507057856689) (lf 15704342535))) (node (node (node (lf 1302663) (lf 12483067962) (lf 1302663) (lf 1302663)) (lf 1387141674136010772) (lf 14899888278) (lf 3211529)) (node (lf 7969822190145161560200) (lf 7084382990303170461848) (lf 1859779) (lf 3391821)) (node (lf 11476967587) (lf 69823350956063) (lf 68726792429645) (lf 3383707)) (node (lf 129204361715875) (lf 12175328519691929477186) (lf 1693419987324829752) (lf 12214255633)))) (node (node (node (node (lf 1597603) (lf 92369177608216) (lf 1597603) (lf 1597603)) (lf 15906218149) (lf 14027432133) (lf 140754468831420)) (node (node (lf 12013707411) (lf 16107044964) (lf 12013707411) (lf 12013707411)) (lf 828762948696850582) (lf 999920078253801626) (lf 3490073)) (node (lf 4093911069) (lf 35738222026797) (lf 66527500738601) (lf 3473761)) (node (lf 810740302977712260) (lf 140200551833759) (lf 13503584176538449985582) (lf 819205))) (node (node (node (lf 1368199) (lf 119858042454056) (lf 1368199) (lf 1368199)) (lf 62125695688745) (lf 16040845519) (lf 141304359002361)) (node (lf 702645114753925252) (lf 66524816023605) (lf 139103053766861) (lf 3211569)) (node (lf 6375596059) (lf 106115557187765) (lf 59930564976683) (lf 3539307)) (node (lf 1384489) (lf 9445602263833815416992) (lf 1974385) (lf 11275395112))) (node (node (node (lf 1417373) (lf 139650057355316) (lf 1417373) (lf 1417373)) (lf 12148170915) (lf 186923151458324) (lf 3219847)) (node (lf 84626873552489231146975240) (lf 136901614297257) (lf 17114587295) (lf 3277119)) (node (lf 35736342732825) (lf 7084401006900703232156) (lf 62129722712165) (lf 3506553)) (node (lf 8560118005452542083208) (lf 127557846040772) (lf 9445818464107209818288) (lf 16643981319))) (node (node (node (lf 1695903) (lf 138550948364346) (lf 1695903) (lf 1695903)) (lf 6936804533563976614036) (lf 8120901657) (lf 3244301)) (node (lf 50029725442067) (lf 34638710399019) (lf 59930430971973) (lf 3375445)) (node (lf 15235080355) (lf 96114251527134608588390430) (lf 139104127639725) (lf 3506559)) (node (lf 1053937981860438178) (lf 129206375243971) (lf 140754200363224) (lf 12885426193)))) (node (node (node (node (lf 172037) (lf 105563317338136) (lf 172037) (lf 172037)) (lf 3288719403) (lf 15906611405) (lf 2089087)) (node (node (lf 7748434236364146507923) (lf 131957099724906) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953558581) (lf 761947) (lf 3391779)) (node (lf 10537361557) (lf 33539064504349) (lf 1974505) (lf 3375461)) (node (lf 30239321546787) (lf 1581121) (lf 16175194319) (lf 16107044869))) (node (node (node (lf 11342651529) (lf 136350717116456) (lf 11342651529) (lf 11342651529)) (lf 62126769446953) (lf 7583965261) (lf 141304358969537)) (node (lf 30238650327059) (lf 35737953443865) (lf 1826911) (lf 3473717)) (node (lf 10805829783) (lf 103916399665325) (lf 1630362445917274154) (lf 3408241)) (node (lf 57727649128457) (lf 15235326147) (lf 13577312605488510992464) (lf 12214919222))) (node (node (node (lf 253969) (lf 12214632502) (lf 253969) (lf 253969)) (lf 12282388627) (lf 14967054547) (lf 3350935)) (node (lf 84122774184073) (lf 136902151184565) (lf 6241853521) (lf 3440961)) (node (lf 106113677910169) (lf 35738356244535) (lf 59930565189709) (lf 3375485)) (node (lf 58827026571307) (lf 127557846040712) (lf 1859763) (lf 17046683655))) (node (node (node (lf 139273) (lf 128655746220096) (lf 139273) (lf 139273)) (lf 846776247694688404) (lf 16711884953) (lf 3162383)) (node (lf 10404224882845128286226) (lf 1414164371814563866) (lf 1603338648727093284) (lf 3490133)) (node (lf 1351717) (lf 140200686117051) (lf 1135039063399415980) (lf 1187845)) (node (lf 3288703013) (lf 129207314800843) (lf 1153058409375531192) (lf 819217))))) (node (node (node (node (node (lf 1335429) (lf 16107315312) (lf 1335429) (lf 1335429)) (lf 11611234469) (lf 5436448837) (lf 1711436585126035516)) (node (node (lf 1319057) (lf 14630551642) (lf 1319057) (lf 1319057)) (lf 105015777091751) (lf 12765570287955624935450) (lf 3326223)) (node (lf 102815008776339) (lf 855787295844221098) (lf 130857454813350) (lf 3473755)) (node (lf 55528357437477) (lf 140200686117023) (lf 69826572574827) (lf 12080685108))) (node (node (node (lf 1351813) (lf 136349643374616) (lf 1351813) (lf 1351813)) (lf 11745452199) (lf 7449862223) (lf 141304358887615)) (node (node (lf 29139004497941) (lf 138554572243056) (lf 29139004497941) (lf 29139004497941)) (lf 35737953558553) (lf 8389369947) (lf 3457321)) (node (lf 14832378013) (lf 68723839311925) (lf 16712081641) (lf 3539301)) (node (lf 100617059377319) (lf 11806208974138999439392) (lf 16040943823) (lf 17046683653))) (node (node (node (lf 9887797121271134814212) (lf 105565196386356) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132504104607917) (lf 1794259) (lf 141303956250817)) (node (lf 10671562903) (lf 101717107974313) (lf 8523603999) (lf 3359035)) (node (lf 14966579355) (lf 106115557138605) (lf 131407411962027) (lf 3539313)) (node (lf 89464347826477860678565896) (lf 5167947843) (lf 13577312604388730732592) (lf 14630838362))) (node (node (node (lf 1302673) (lf 139650191573046) (lf 1302673) (lf 1302673)) (lf 1387141674337476644) (lf 122060287918230) (lf 3547567)) (node (lf 7969714099905612644488) (lf 136902151184553) (lf 1585318751787155488) (lf 3162443)) (node (lf 2885984291) (lf 35738356211743) (lf 62129722662989) (lf 3506557)) (node (lf 102816082665643) (lf 58829979607107) (lf 1040439) (lf 11275477032)))) (node (node (node (node (lf 1597575) (lf 16912621692) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 13758980293) (lf 141304224653501)) (node (node (lf 1234000593027235859) (lf 138553095848026) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 105015642742935) (lf 121510733373595) (lf 3162391)) (node (lf 981871590655615122) (lf 855786745484361882) (lf 1908841) (lf 3375457)) (node (lf 88255274378863047984037892) (lf 140200551866543) (lf 69826572574767) (lf 12885991488))) (node (node (node (lf 581639) (lf 100066832859176) (lf 581639) (lf 581639)) (lf 16040452263) (lf 16040730831) (lf 140754603065534)) (node (node (lf 99516071190675) (lf 139654889193596) (lf 99516071190675) (lf 99516071190675)) (lf 66524279136281) (lf 761885) (lf 3309867)) (node (lf 1302559) (lf 68723570810909) (lf 1925227) (lf 3441003)) (node (lf 12282290339) (lf 9445602264933595545776) (lf 17114718415) (lf 10200743943))) (node (node (node (lf 1286277) (lf 131953475846196) (lf 1286277) (lf 1286277)) (lf 8855301943827497320592) (lf 14698569875) (lf 3162371)) (node (lf 12282224791) (lf 106115288719513) (lf 140202699612367) (lf 3522875)) (node (lf 1318945) (lf 139101174472861) (lf 1062978719843958954) (lf 3424633)) (node (lf 6789194545579406164104) (lf 112163408068740) (lf 9445818464107210014928) (lf 15704580202))) (node (node (node (lf 1433735) (lf 128655343566906) (lf 1433735) (lf 1433735)) (lf 11363464596172608667668) (lf 1777753) (lf 3227913)) (node (lf 1269787) (lf 9150449853405433495704) (lf 1859747) (lf 3539279)) (node (lf 15235063971) (lf 69823216705591) (lf 132507057873101) (lf 3408255)) (node (lf 129205167055019) (lf 120410416455883) (lf 141303956185305) (lf 12215001142)))) (node (node (node (node (lf 873787397950718084) (lf 98966247473176) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 14832771277) (lf 140754468700348)) (node (node (lf 10403111059) (lf 16643981412) (lf 10403111059) (lf 10403111059)) (lf 855785096552431766) (lf 990912328639266970) (lf 3522841)) (node (lf 6241624093) (lf 35738222026781) (lf 66528037642281) (lf 3490145)) (node (lf 810742502000967812) (lf 7084410014100092207262) (lf 16175194347) (lf 1089636))) (node (node (node (lf 1122313) (lf 11275108392) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 1071978771065200842) (lf 141304359002353)) (node (lf 810733704834072708) (lf 31339638497305) (lf 139103053766813) (lf 3375413)) (node (lf 6375596055) (lf 106115557187757) (lf 1630363545496281162) (lf 3285391)) (node (lf 26940786663461) (lf 1597507) (lf 62129856946257) (lf 12080021511))) (node (node (node (lf 1679517) (lf 102266795671606) (lf 1679517) (lf 1679517)) (lf 12148170899) (lf 186922882859028) (lf 3227907)) (node (lf 84628054252200188107210772) (lf 136901614297241) (lf 1144036915530023070) (lf 3309887)) (node (lf 2214830105) (lf 9298010295745849426076) (lf 68727060930667) (lf 3539321)) (node (lf 8560118009301034123400) (lf 118761216049288) (lf 9445818464106941382832) (lf 16644104312))) (node (node (node (lf 1695919) (lf 139650460008506) (lf 1695919) (lf 1695919)) (lf 846777897163571364) (lf 8120901657) (lf 3260685)) (node (lf 50031738724379) (lf 34638710399003) (lf 59930162274341) (lf 3391829)) (node (lf 12013887651) (lf 96114251522628260181950494) (lf 139104396091597) (lf 3539327)) (node (lf 1417261) (lf 129207314784459) (lf 140754200363192) (lf 12886089792)))) (node (node (node (node (lf 303109) (lf 119856968712216) (lf 303109) (lf 303109)) (lf 7449485359) (lf 1695823) (lf 8523735135)) (node (node (lf 1220629) (lf 136355146301546) (lf 1220629) (lf 1220629)) (lf 31339772813353) (lf 6241869901) (lf 3227941)) (node (lf 12684861595) (lf 68723570860085) (lf 16175145129) (lf 3391845)) (node (lf 30239724216359) (lf 35738356260913) (lf 16175194287) (lf 16107217008))) (node (node (node (lf 6198790635083801870468) (lf 138549740404776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 91882494582086001678942224) (lf 12396716465226540220432) (lf 141304358904001)) (node (lf 10256632915856606773254) (lf 66524816023593) (lf 6376087631) (lf 3506485)) (node (lf 12819112095) (lf 103916399665309) (lf 1630363545428901930) (lf 3441009)) (node (lf 89462576903014139050622984) (lf 14161633475) (lf 13577312605488510992432) (lf 12483354682))) (node (node (node (lf 385041) (lf 128655075131446) (lf 385041) (lf 385041)) (lf 12550824099) (lf 14564352151) (lf 3416479)) (node (lf 119307280507029) (lf 101716973658265) (lf 5973352481) (lf 3473729)) (node (lf 106113677893785) (lf 35738356244527) (lf 59930565189677) (lf 3391869)) (node (lf 58827831877675) (lf 1044953874766004360) (lf 1728691) (lf 17046757502))) (node (node (node (lf 270353) (lf 131954281152576) (lf 270353) (lf 270353)) (lf 846777897163456660) (lf 16711884953) (lf 3211535)) (node (lf 102815008792731) (lf 105016045559979) (lf 15638225063) (lf 3539285)) (node (lf 29139809902627) (lf 106115691372719) (lf 1080994218401956012) (lf 1089553)) (node (lf 4094009381) (lf 129207314768067) (lf 2072701) (lf 1187940))))) (node (node (node (node (node (lf 1597573) (lf 16643981329) (lf 1597573) (lf 1597573)) (lf 12684992683) (lf 7315529805) (lf 1711436585126035516)) (node (node (lf 1450129) (lf 128657491050586) (lf 1450129) (lf 1450129)) (lf 105015777091735) (lf 1558297154224209946) (lf 3391763)) (node (lf 120409073901723) (lf 855787295844221082) (lf 15571108006) (lf 3490139)) (node (lf 55528894308389) (lf 105015911309487) (lf 62129856929871) (lf 12214255621))) (node (node (node (lf 1613957) (lf 138548666662936) (lf 1613957) (lf 1613957)) (lf 12819226795) (lf 100949364644900102929465414) (lf 141304358756543)) (node (node (lf 1946361877) (lf 139654083887216) (lf 1946361877) (lf 1946361877)) (lf 66524816023607) (lf 6241869853) (lf 3506473)) (node (lf 12684861589) (lf 68723839311917) (lf 136905372803241) (lf 3228009)) (node (lf 11745435815) (lf 141300197744829) (lf 16040943791) (lf 17046741118))) (node (node (node (lf 1286289) (lf 119858847760436) (lf 1286289) (lf 1286289)) (lf 132504104607913) (lf 1728707) (lf 1157564759124345024)) (node (lf 12282175639) (lf 101717107974297) (lf 14967070927) (lf 3391803)) (node (lf 12819095703) (lf 106115557138589) (lf 1071986469458690250) (lf 3252619)) (node (lf 101716168335525) (lf 55530505150531) (lf 141303419363561) (lf 819207))) (node (node (node (lf 1433745) (lf 105565599039546) (lf 1433745) (lf 1433745)) (lf 1387141674337476628) (lf 14497235094) (lf 3383707)) (node (lf 7969822186296669536392) (lf 136902151184537) (lf 1585317652275527712) (lf 3195211)) (node (lf 1306066984232058915) (lf 69823350956087) (lf 62129722662957) (lf 3539325)) (node (lf 129205167038635) (lf 12175256455500821782594) (lf 2039929) (lf 12080021521)))) (node (node (node (node (lf 1335443) (lf 17046683665) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 14832738507) (lf 141304224522429)) (node (node (lf 10134659219) (lf 139652607492186) (lf 10134659219) (lf 10134659219)) (lf 855785096552530086) (lf 999920078253867210) (lf 3408153)) (node (lf 1286173) (lf 1548349) (lf 66528037642341) (lf 3408225)) (node (lf 99517413531813) (lf 140200551866527) (lf 69826438324303) (lf 14630469637))) (node (node (node (lf 1122439) (lf 102265856147496) (lf 1122439) (lf 1122439)) (lf 16040583343) (lf 14966972619) (lf 140754602934462)) (node (lf 99516339626131) (lf 35737953542185) (lf 8389369933) (lf 3457325)) (node (lf 2214846491) (lf 95509714830349899919622172) (lf 61030211084363) (lf 3457387)) (node (lf 12282355879) (lf 9445602264933595545760) (lf 17114718383) (lf 10201653272))) (node (node (node (lf 1417349) (lf 136351522422836) (lf 1417349) (lf 1417349)) (lf 12282405043) (lf 5973254165) (lf 3187075)) (node (lf 6715326495144419672198) (lf 136902151184567) (lf 140202699612319) (lf 3277117)) (node (lf 2214846489) (lf 139100905971885) (lf 1071985919098699946) (lf 3449251)) (node (lf 8560118009301034123428) (lf 179225160597510) (lf 9445818464107210014896) (lf 16107044871))) (node (node (node (lf 1695879) (lf 131953878499386) (lf 1695879) (lf 1695879)) (lf 103916265447573) (lf 991321) (lf 3178765)) (node (lf 50029859676187) (lf 9150449853405299277976) (lf 15772442819) (lf 3211601)) (node (lf 11476983971) (lf 69823216705583) (lf 132507057873069) (lf 3441023)) (node (lf 129205167022243) (lf 129206509478091) (lf 141303956185273) (lf 12482723857)))) (node (node (node (node (lf 1089541) (lf 100065759117336) (lf 1089541) (lf 1089541)) (lf 8707709976289488486564) (lf 15906513101) (lf 1153060608667254972)) (node (node (lf 12013723795) (lf 16912449636) (lf 12013723795) (lf 12013723795)) (lf 855784546461073558) (lf 999919527894007962) (lf 3162395)) (node (lf 85837127663781805736280084) (lf 68723839311931) (lf 1621361844068098088) (lf 3514795)) (node (lf 810742502202318980) (lf 9371810785588751483038) (lf 140203907735787) (lf 15704342533))) (node (node (node (lf 9739988966106397196292) (lf 128654135607336) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 35737416605737) (lf 1712209) (lf 141304359002305)) (node (lf 810733705035423876) (lf 66524279119913) (lf 121510666272924) (lf 3391797)) (node (lf 6375858207) (lf 106115557187741) (lf 1630363545496281130) (lf 3342703)) (node (lf 31339370061861) (lf 13624713411) (lf 62129856913489) (lf 12080701492))) (node (node (node (lf 1679533) (lf 105565330604086) (lf 1679533) (lf 1679533)) (lf 12550856883) (lf 186923151294484) (lf 3293443)) (node (lf 84628054252200188107210760) (lf 106115288703145) (lf 6376104017) (lf 3350935)) (node (lf 4362346525) (lf 9298023808193998979228) (lf 62129722712109) (lf 3187075)) (node (lf 8560118009301034107016) (lf 127557309071496) (lf 9445818463007429755056) (lf 16912449543))) (node (node (node (lf 927837191354318982) (lf 119859653066816) (lf 927837191354318982) (lf 927837191354318982)) (lf 846777897163571348) (lf 2040025) (lf 3293453)) (node (lf 50031738740763) (lf 1414164371881812010) (lf 1603340847951945796) (lf 3424597)) (node (lf 15235113123) (lf 106115691405495) (lf 139104396091565) (lf 1089543)) (node (lf 3288703019) (lf 120410416439491) (lf 140754200232120) (lf 14630469649)))) (node (node (node (node (lf 565253) (lf 10201366552) (lf 565253) (lf 565253)) (lf 7449600047) (lf 5436465227) (lf 8523735103)) (node (node (lf 1677893651) (lf 138554169589866) (lf 1677893651) (lf 1677893651)) (lf 31339772813337) (lf 8389369947) (lf 3211559)) (node (lf 14832345243) (lf 68723570860061) (lf 2040041) (lf 3424613)) (node (lf 10846928735012479320070) (lf 11806208975238779568176) (lf 140203907735759) (lf 16643981317))) (node (node (node (lf 237585) (lf 139649252048936) (lf 237585) (lf 237585)) (lf 91882494649641645491191824) (lf 14027448525) (lf 141304224751857)) (node (lf 100615582834835) (lf 66524816023577) (lf 8523604059) (lf 3522869)) (node (lf 14966595743) (lf 139100906021045) (lf 131407546245323) (lf 3457393)) (node (lf 89464347826477860678582308) (lf 15235375299) (lf 111225344864161882050265136) (lf 12885426183))) (node (node (node (lf 647185) (lf 131953610063926) (lf 647185) (lf 647185)) (lf 12550824083) (lf 14967054487) (lf 3449251)) (node (lf 101715094462601) (lf 136901614280873) (lf 1585318752055656528) (lf 3522881)) (node (lf 725166411895472272) (lf 35738356244511) (lf 68726792478797) (lf 3416479)) (node (lf 58827831894059) (lf 1663051) (lf 15168323762) (lf 10200743953))) (node (node (node (lf 401425) (lf 136352327729216) (lf 401425) (lf 401425)) (lf 1499191) (lf 1794139) (lf 3244303)) (node (lf 102814874558611) (lf 103916399648923) (lf 16040927399) (lf 3359067)) (node (lf 55528088969251) (lf 106115691372703) (lf 1135037413930401964) (lf 1187973)) (node (lf 7315234853) (lf 981897982156300482) (lf 208915598770268) (lf 15704342545))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22be15082a71089 0x215c458c2bd1059 0x22d615988569167 0x119a45bc1a90a0d) (w 0x68c28348b9818e 0x22f632f87609177 0x27404d48bf8bfe 0x19f403148c181da)) (q (w 0x19443ac867c9187 0xf02462c00100c6 0xc9430048c787ee 0x22da465c5631193) (w 0xccc18348cd8bb6 0x133424748cf84a2 0x15c402c48d187f6 0x1d5c33748d38ae6))) (q (q (w 0x446ac0450c9a 0x13bc1fe854c91af 0x236e326800091b3 0x194e02286530ce1) (w 0x5ec0bc46718cfa 0x85420880588cfb 0x234a46ec5490a9e 0x12cc02c48df8686)) (q (w 0x40c488d491c3 0x238e27485de91ab 0x1c82472c46d08c5 0x42424848e78cc2) (w 0xe3c269863091d3 0x23b63af874a91d7 0x18d431548ef8e3a 0xbfc24848f18b3e)))) (q (q (q (w 0x104430842ff8bba 0x23d6276801491e7 0x1ca247bc6390c55 0x23e63ad87298ed6) (w 0x153a47dc5590a69 0x148428348fd8b2a 0x154c29b48ff8346 0x240e0f7854e9203)) (q (w 0x23ca482c21b03c5 0xc7413248f3881e 0x24262ec8466920f 0x242e28f84770a0e) (w 0xa4a486c51b0a11 0x1ada487c24f0592 0x16642ea48ed91da 0xb6c32285f49223))) (q (q (w 0x197437a84549227 0x245e2cc8508922b 0x17d2333c6670d89 0x127c30146c5859e) (w 0x246e264846a9233 0x1aea3b4c76b0ed1 0xb7c2fc491d91ce 0x24863af86f4923f)) (q (w 0x1bec491c7170d79 0x1d0437c492584d2 0x198c37d46f98e42 0x93c16282928e43) (w 0x1d7c35b8268924f 0x24ae1a580589253 0x141235fc6650d7d 0x91c1d9492d8b06))))) (q (q (q (q (w 0x93c1618290925f 0x233e1bd88ce9263 0x17d2499c4770be5 0x1d7c3ae493585b6) (w 0x24e62cc862c926f 0x17d249dc2cb0529 0x125a49ec52105ca 0x1a9249fc4c707f6)) (q (w 0xc5c30146618cc2 0x25062d6862a8d4b 0xc1a4a1c2570521 0xce41834945867e) (w 0x944183494784ae 0x247e295891e9293 0x252e3a6874f0db5 0x1d3234bc7570d2d))) (q (q (w 0x14942f9494d8cbe 0x254638b8692929f 0x1c724a9c57700b1 0x1d7c35b49558ebe) (w 0x255e16d85f68d6f 0x1c424acc6b70db1 0x8ac03b495b8cbe 0x257e0d4892692bb)) (q (w 0x1a824b0c4d11281 0xe2c183496392aa 0x6a4282496584ae 0x250e1bb894292cf) (w 0x1ae24b4c8bd0ded 0xe04498496b917a 0x15d62ba895292db 0x1c6a4a9c96b0c05)))) (q (q (q (w 0x1d3c351496f8ed2 0x25c61a486148d47 0x17e24b9c1090619 0x93c47149758592) (w 0x25e628f85f292ef 0x25ee37a875f0e1d 0x196e031865b0d09 0x362342c2d7125d)) (q (w 0x1664315492f82b2 0x1a0439a86d292fb 0x1b4e17085f68d03 0x23da4bfc51f0bf1) (w 0x11ec2fc49818b2e 0x26160d482929307 0x1d2a4c3c2e10be9 0x262e2f589899242))) (q (q (w 0x140a4c6c1ad0525 0x684149498f8b36 0x264612383ac8343 0x9da4c9c51b0a09) (w 0xe0431749958692 0x238625a88e0932f 0x11ac04a84b50215 0x26662228497091e)) (q (w 0x1844309834b11c1 0x266e1a686148697 0x12c044857f0bad 0x10641e6499d8092) (w 0x141c2ce81b0933f 0x1da4d0c0130a06 0x11ac2ce859b019a 0x268e22389a10a06)))))) (q (q (q (q (q (w 0x1412479c8f307fd 0x24aa4d2c59d0356 0x6a40ea434d869a 0x25e04b80ce9257) (w 0x269e1db840d0799 0x9a2372c7570dc9 0x26a60548187056a 0x13e24d5c3610c41)) (q (w 0x24760c389a9123a 0x3e41f283e111ad 0x784241848101ea 0x122c30849ad83ba) (w 0x122e2ef83bd11e6 0x1c7a479c445127d 0x24fe27b88bf917e 0x180a4d7c0a904cd))) (q (q (w 0xe041d849b1864a 0x26d628788049367 0x17fa4dbc9b30fd9 0x193c46d49b98ab2) (w 0x26ee054845291b7 0x26f60ea81a90fd9 0xe044dfc5e30fd9 0x270e33780449383)) (q (w 0x24424e2c5230a05 0x271e04480870c6a 0x2726159831104c9 0x1fd24e5c3110741) (w 0x21415982a1136e 0xd941d149b7810e 0x7ec1d249cd82a2 0x15fc2e841fd83fa)))) (q (q (q (w 0x12c0248599138e 0x18a2bfc089010e 0x273e0ab86718ce2 0x224041852307ad) (w 0x19463ac865093a3 0x1fb40d4852303a1 0x5ec04380830bc6 0x154c28784f683a3)) (q (w 0x74423b880893a7 0x27c05388d683a3 0x27563d4877b00f2 0x20124ebc5590c01) (w 0x95405949d98afe 0x11c3bf827504fa 0xe940dc80d893b7 0x197c33186db0d26))) (q (q (w 0x5642f5874d0ea6 0x144c23689dd8582 0x156c1e584f693bf 0x94c12a801493c3) (w 0x2744ea8279076a 0x27844ef87ab0efe 0x276c18783490fea 0x1fa40bf818502f6)) (q (w 0x27560688513030e 0xc3c1a489dd0fe9 0x277e12789be93bb 0x202438e89d51001) (w 0x27560e887e508ee 0x27564ea84790fc1 0x276c18784ab0c0d 0x2754406855908f2))))) (q (q (q (q (w 0x1fa43ae817b1002 0x27560e887e5030e 0xd8425d862f1021 0x5641d084e106b2) (w 0xcfc30787f50fe2 0x277c13d830f0692 0x1d3432f86db0e22 0x12643f082991012)) (q (w 0x277e14c85ea93b7 0x27544ef817b13b5 0x1fa423b88090a26 0x11b40e887e5030e) (w 0xbb4321857c93b7 0x9ec12786150c32 0x2f24f1c04b0092 0x6e432780d70d1a))) (q (q (w 0xe841d2866f06be 0x1fc40ac827f008a 0x1fd4176809f014e 0xc3c1a489dd067e) (w 0x1b6c34989db13c6 0x1d343a9865f0cc6 0x1ea43bd807913be 0x1f8414c87e908da)) (q (w 0x61c0c289d513c2 0x7443f2851302f6 0x200438e84771012 0x154424c8618817b) (w 0x114a331c4f708a2 0x19bc022868d895a 0xf24000864d0c9e 0x1ea43bd80790cc6)))) (q (q (q (w 0x9bc059808b13c2 0x11c3bf80bd013a 0x1fa437a880108da 0x11dc4ea88090a26) (w 0x1f940c3818502fe 0x17fa03cc71d03a2 0x19362ac80bd8956 0x1d744008079101a)) (q (w 0x1e416389be80f3 0x20240c387e913aa 0x1e60e887e508ee 0x7320dac1b5073d) (w 0x178c3f681a90596 0x17aa0e8c0870106 0x25b406387e10582 0x17842f188110fda))) (q (q (w 0x1f940c385130fd2 0x7320e8c17b03a2 0x1f9404380830352 0x178c3f68299057a) (w 0x143428789d88c9f 0x1784408864f0bd6 0x1d2c0e887f502f6 0x1e623680790cba)) (q (w 0x746164824f04e9 0x1b7a327c8bd0e3d 0x100424b46638cca 0x19be2f088088ccb) (w 0x142a349c1ad0a0d 0xab44de46df835a 0x1bd604380830532 0x17d238ec14f09c9))))))) (q (q (q (q (q (q (w 0x1bdc229477b85be 0xc3c30c465f8cbe 0x22f64b784f88f53 0x24aa4b7c44d0215) (w 0x26f6043808305a6 0x16f24eac6111019 0xefc1ff49d98476 0x12c2a585490912)) (q (w 0x122c2a343bf80d2 0xbf40f8817502ee 0x18ac3098611077e 0x1a403380490c5a) (w 0xbf60ac84e082eb 0x180a1dfc23b0385 0x256c3a64489861e 0x1dfc27588f48917))) (q (q (w 0x11c25c474d8f56 0x113c27d48f58096 0x1d3c361495b84d2 0x276e05482688d87) (w 0x17e217ec47105f9 0x11dc1ed49dd88ee 0x22404189df8a3e 0x177c12b81f093c7)) (q (w 0x12400984ef0a9e 0x278c33749e580ce 0x17524f3c8110cdf 0x21c31f89e98a32) (w 0x278c40449eb8112 0x1b4e23d86d293db 0x11c4f384c9096d 0xf0c1ea49e78096)))) (q (q (q (w 0x27c60c384f893df 0xd642de85830c59 0x27d612b830493e7 0x21c04286371365) (w 0x17e416786469367 0x27e649b870e93ef 0x27ee3b386bf04c9 0x197632e875d0bfd)) (q (w 0x27f640085970ba5 0x180a4cec0871339 0x166432549ff863a 0x280e47c85369403) (w 0x99a502c55309f1 0x4243324a078d72 0x15542ff4a098022 0x1c5638b87149417))) (q (q (w 0x1f92506c637132d 0x17aa37ac2c10dea 0x122e0ac84e10916 0x24424bec63512f9) (w 0x244604480870a1a 0x283e023804b096d 0x13e233fc67f00c5 0x1e6400855300f2)) (q (w 0x1bee37d892304cd 0x248e054898b08a5 0x1cfa4c4c98908a1 0x68c282473f8e82) (w 0x17442ca88009317 0x22404385510ab2 0x284e4d685369423 0x279c507844508c5))))) (q (q (q (q (w 0x285e2d1862a942b 0xa24285862f0b61 0x19c03485df0516 0x26641fe80149433) (w 0x11ac065825704b2 0xae44914a1b888a 0x93c28387e90a1a 0x32c3a685df0516)) (q (w 0x279c24c87e108d6 0x283c50a846d088a 0x42a491ca1508f2 0x248c4df4a1d8132) (w 0x287e06387ec9247 0x199600880950cc9 0x281e3b0874f140d 0x1a42332c4e90cc9))) (q (q (w 0x19943a646918e9e 0x111423580690096 0x2862332c9e7141e 0x286c28385ed0a32) (w 0x19942ef80970516 0x23d450a847b08d6 0x1eac22289231012 0x283c4f380650efe)) (q (w 0x19963a7871e812f 0x177a38fc64f09f1 0x197439d474d84ae 0x1d3c37b465d8b76) (w 0x17fc4b484508def 0x248e11d85c491eb 0xa5a4f3c6330c55 0x1be427d4a0f8716)))) (q (q (q (w 0xdec3254a1588a2 0x100250cc6310c56 0x1d5c33d4a1b876e 0x124c1de84008cf7) (w 0x1f5403b43bd8922 0x27ae2cc89ea9443 0x18b2511c477129d 0x2572512c5a1071a)) (q (w 0xc5c43d495d8066 0x30c1484a2790da 0x49c0594a2986fe 0x17ca515c27904ea) (w 0x52c1cb4a2d8c72 0x15402b8352945f 0x28ce0ac80d49463 0x15f2349c4ed0d25))) (q (q (w 0xa5a2bec05500a6 0x14444ec4a35835a 0x28e60d4828e946f 0x15e62bc80570af5) (w 0xc34182811d11b9 0x180449b873a8af7 0x11041eb4a3b8b7a 0x28fe12b8a38947b)) (q (w 0x177a520c5631475 0x13243184a43888a 0x291e0f78304948b 0x1d763af875d0c01) (w 0xc12524c49f0bfd 0xc12525c17102de 0x127c5054a4d83da 0x19463288000949f)))))) (q (q (q (q (q (w 0x19da340c68100c5 0x7ca33bc0450e16 0x19ec0314a518412 0x294e0f383048cf7) (w 0x15b62b6856f00b1 0x1d2a52ac145060d 0x4641d7475d8eba 0x1cae3af872a8233)) (q (w 0x3aa35cc74f0d71 0x1d043974a578076 0x2966274850a8e5f 0xd5a52dc03b01d1) (w 0x4ac25c8a5d80ae 0x56415883a094bf 0x269e01389a694c3 0x64a206c40d1435))) (q (q (w 0x940c84193804a 0x65601281948323 0x5821e6c0270799 0x940cb4161810a) (w 0x936043824c832f 0x6c205bc023016d 0xc406741b18066 0x57e042815e819f)) (q (w 0xf20fbc1f71209 0x21c124403d805e 0x92e043824a8493 0x2ca05ac0230169) (w 0x22422140b38046 0x2416013899e8887 0xe24cfc5211379 0x20421e40398032)))) (q (q (q (w 0xde00c8036887b 0xf3a47fc4ed11fd 0xac0cf402d805a 0x63600e818c833f) (w 0x8f20c5c01d0315 0x13a447e423d80fe 0x8fe03f823e879f 0x269247ec299136d)) (q (w 0x18d448849a589da 0x251612889449223 0x28d24dbc2cd1451 0x18cc0ba49bd84b2) (w 0x28262268a0882eb 0x268a4d0c00d1341 0x13c448149a3801a 0x195632a80009207))) (q (q (w 0x232bc6570001 0x19d402240018cb2 0x19ce33980448cb3 0x18a022c6790089) (w 0x1a2c04640638d06 0x19e6344808c8ceb 0x45a046c6870119 0x1a6c0b341178d32)) (q (w 0x806357820082cf 0x109a204c6eb0811 0x1d0410044278dda 0x1a0e38b87068403) (w 0x1a5208bc717022d 0x1b8436646878dc2 0x19d637086748d13 0x1b1a345c76b0dfd))))) (q (q (q (q (w 0x1d7c38046958ebe 0x2363af808c8d33 0x10220b3c75f02cd 0x1d3c33c44098ebe) (w 0x1a6e3ab86a88cf3 0x1b9a354c7590d55 0x1d1c33646ab8eb2 0x1a763a3869c8cdb)) (q (w 0x1952357c7470e4d 0x1cd432c46558e8e 0x195e38586568cb3 0x2031c70b00c5) (w 0x1b5c02240018dae 0xc60188014808b 0x52037c06f0029 0xcc00a402f805e))) (q (q (w 0x1ae03580148067 0x52036c06d0029 0x1f1400a46c78f56 0x1b5e3de80148d9b) (w 0x52370c7b30029 0x1ebc00a46e78f92 0x1bb63db80148dd7 0x5237fc7cd0029)) (q (w 0x1f5400a47018fba 0x1c2e3ec80148e0f 0x5238bc7bb0029 0x1f4400a47278f82) (w 0x260048076802b 0x1da005c00b00ed 0x1de403b400d801a 0xe6014803880ef)))) (q (q (q (w 0xe201bc029006d 0x1ec01b403980f6 0xf6010803c806f 0x1b1a017c021005d) (w 0x1dfc03b46c78efe 0x1cd61bb894680ef 0x1b5a366c7910d99 0x1e0c37046d78f16)) (q (w 0x1b9e3ca86e68dc3 0x1bb2375c7810dd5 0x1e6437f46ed8f0a 0x1c063d387008dff) (w 0x1c2a383c7a10e0d 0x1e2438b470b8f46 0x1c9e3c687268e2f 0x1e200ac79d0029))) (q (q (w 0x13ac4d040798a1e 0x1d1e27589a28e83 0xe923a7c18509f1 0x153a3abc1590576) (w 0xe7a3acc5470412 0x9923afc35b0546 0x1de6157876b830e 0x9e413b82110321)) (q (w 0x1e460c389068eff 0x18023d1c0330a15 0x1413047ab92d6 0x158c44847af8006) (w 0xa8c40b47b38aaa 0xa9440947b78576 0x6423dbc7b7105a 0x1eee13b827d04a6)))))))) (q (q (q (q (q (q (q (w 0x1ef628885151129 0x177a3e0c4eb0a05 0x8c13c47c584a6 0x156444947c9804a) (w 0x21523d9c7b31136 0x156444c47cd8bca 0xdb442b47d19142 0x56427147d586c2)) (q (w 0x1f762f288168fb3 0xf024a3c03108cd 0x146c28149a1885e 0x6ae0d5850a9347) (w 0x286e114822d02f1 0x28a644c8513107d 0x216a51ac1450219 0x204a531c85d0ab2))) (q (q (w 0x205a409c2ad0556 0x204e409882d0582 0x299621d84390ce1 0xf6a2bdc1ef0af5) (w 0x134c0064a678856 0xc443bc4a6989a2 0x20ac150882c94d7 0xaac15b884094db)) (q (w 0xadc4224a6d94da 0xacc41548459062 0x1c0a415c845057a 0xf2c22848458dee) (w 0x15741004a6f8952 0x1a2c3948a128403 0x2400586cc9427 0x13923fcc7f9001a)))) (q (q (q (w 0x235a538c08100fa 0x7741004a7381f2 0x8060c28313046e 0x19c253ac5190be9) (w 0x170a53bc37106de 0x4ac25b42338466 0x1c0c4d682f694f3 0x25ec2284a7b8d92)) (q (w 0x29fe0c1826494fb 0x31c14843198632 0x2a0e11d839e9503 0x26ea542c0c708c9) (w 0x2a44928a8788e2 0xc6615b83189513 0x12a625684a90ca5 0x140a545c47b0bed))) (q (q (w 0x234c3094a8d8b2a 0x159421d85ba951f 0x3400480329523 0x2a5605582669527) (w 0x5441d04a978636 0x25641334a998622 0x2a2a54dc0a914c2 0x12d44cd4a9d85ce)) (q (w 0x21ec2c2887c953f 0x224c2c288909543 0x2a9623b89789547 0x11621e2c3c508a1) (w 0x230c4e184a90796 0x1fc0e244598cf6 0x13a42834aa780f6 0x2aae23c84669553))))) (q (q (q (q (w 0x6b423584c71525 0x31c5554aad888a 0x1bee37d8452955f 0x2ac6441835b10c9) (w 0xd2a559c3111535 0x7c254fca9f11a6 0x12a41e24ab582de 0x230c33f86551386)) (q (w 0x12a454343c58cf6 0x212c2c2884c956f 0x2aee05184529573 0x141255ec0ab04d5) (w 0x31c0734abf89d2 0x2b0e34a82f89583 0x1b82562c00b0e0d 0x340048ac78016))) (q (q (w 0x3400586ec9593 0xe82565c7e90012 0x2b3e18b8acd82b2 0x16341194ad186c2) (w 0x2b4e0c387fa8467 0x151a56ac6950db1 0x6bc2854ad787be 0x2b6e0a2849495b3)) (q (w 0x120a56ec50f1069 0xc445304adf81ea 0x128456f4ae186c2 0x2b6e56d848e95bf) (w 0x118a571c68b0e19 0x11f44bf4ae588ee 0x2ba628f850295cf 0x2992575c2b11565)))) (q (q (q (w 0x27e426f4aed8102 0x25ac4ff4aef93fe 0x5441ae867095e3 0x1c62579c4390876) (w 0xd845664af58cc6 0xaec0ac83a295ef 0x2bee28c85f895f3 0x2a0a57ec5510c31)) (q (w 0xabc43f4a838622 0x128c2284aff856e 0x2af618d8abc8947 0x2a9a580c66509f1) (w 0x1fc2e14ad395a6 0x61c5024b038102 0xd4a582c511140b 0x1a243b34215842a))) (q (q (w 0x1d6c34584808d13 0x2c262ca8504960f 0x2c2e005800d0061 0x2c360d482d303a5) (w 0x33a587c1371185 0x18ec54e4b118282 0x2c562d686309627 0x129437d4b1789a2)) (q (w 0x13a45464b19863a 0x23560c088d4951b 0xe9258dc38b0609 0x1cea0a9c32902a6) (w 0x2c7e51b8b1d92aa 0x170a590c1871601 0x2942591c23b0a2a 0x2c964a4830b044e)))))) (q (q (q (q (q (w 0x2c9e18382070619 0x162594c49b150d 0x38a595c34f06a2 0x4fc0b04b2d82c2) (w 0x2cbe23b85f6827f 0x2cc600a85630f29 0x2cce1e583c911ad 0x18ba59ac52b0bf1)) (q (w 0x1e1259bc37b0c76 0x138259cc717049e 0x5644dd8b3b92f6 0x9c01083d8967b) (w 0x39c09d8160967f 0x17943d340e781d6 0x2d0e11d875e9683 0x99a5a2c7610c01))) (q (q (w 0x11dc1ec47ab8f56 0x2b025a3c0270042 0x2d1a560c0230042 0xba42fb4b478a3e) (w 0x88412645f788f6 0x8401281d303ae 0x17943c44221809e 0x8c01080e69693)) (q (w 0x167c03b40e7809a 0x178c3c44b4b8b42 0x2d3e2f08706969b 0x1ebe1bd83810f5d) (w 0x2d462cf84d10c55 0x268a5a9c5e10f4d 0x16644d14b558b2a 0x176c2f087a716af)))) (q (q (q (w 0x140018b470e0e 0x7b42a44b59800e 0x2d1c237870696b7 0x2d7600380050006) (w 0x1c1c15982a71671 0x1c0028003168e 0xc5ac8b309673 0x1c1a598c007000a)) (q (w 0xc5a38b5f8bc6 0x1e525b0c007000a 0x545a387070a1e 0x1c002800316b2) (w 0x6a4063829496c7 0xa642f087a70f5e 0xae43c08b390e4e 0x2d1c38382b70f06))) (q (q (w 0xc003824f0dda 0x16bc03b4b65800a 0x1ebc26984d10c5a 0x17843d38637141a) (w 0x140018b470e0e 0x1c5a506c24f000e 0x25342f585e316ca 0x2d7425585ff0ec2)) (q (w 0xc5a3870716c6 0x1c2c5988007000a 0x2cc600380050006 0x8e41ce8a9514c9) (w 0x543be8777002e 0x1c002800316b2 0x2d9e23c8464873b 0x44e1d18113073d))))) (q (q (q (q (w 0x1c5c5b18b650bd5 0xc5a3870716c2 0x1c9a5b4c007000a 0x2a41338311141a) (w 0x95c3c58b310572 0x2d8438b824f0dda 0x140018b470e0e 0x2da43a586b7000e)) (q (w 0xa245964b6b96ba 0x13401180210726 0x1c0028b610e2e 0x4fc31842898006) (w 0x8c010828901c6 0xd7c57640e3809a 0x2a0c18c85c506ba 0x38c16886e10476))) (q (q (w 0x1c1c3bb80170f1a 0x2d8c5ac8015168e 0x95c3c5824f0dda 0x1c0028b610e2e) (w 0x1cfc3a586b70006 0x2da43aa86630ea2 0x1ebc31640e396ba 0x38a144cb310c6e)) (q (w 0x134144835315fa 0x2dac3c08b31009e 0x1e2c12786ed152e 0x145b0871704ae) (w 0x1d2c35b8003000e 0x2a62071cb5d16d2 0x8d411c8aed06be 0x18642a885bb0b7a)))) (q (q (q (w 0x13400b878d06a6 0x2d6400a8777009e 0x1d4439f8b3116c6 0x1bb454b87550cc6) (w 0x1c5c12b878b049e 0xc003800516c2 0x2d745b4874b0d6e 0x31c2c180e28513)) (q (w 0x2d9450687a70512 0x1c1c5b587810bc2 0x2d8438b8b31168e 0x38e0018007000a) (w 0x2aba144c4bb0c61 0x2d8438b83198bba 0xd4e0018007000a 0x298424583590511))) (q (q (w 0x1e3418883530dd6 0x1c1c2f08a0d0f4e 0x1bb45988b63168e 0x1c5c12b878b049e) (w 0xc003800516c2 0x2d745b487550cc6 0x2d942c180e30932 0x1c0028b610e2e)) (q (w 0x283459842898006 0x140018b610e2e 0x55c5794353800e 0x5c1d285c3073e) (w 0x2d6400a877d0eee 0x198c3a8873f16c6 0xa245ae8b690eaa 0xd4c3c683111672))))))) (q (q (q (q (q (q (w 0x93c37682570f16 0xc0038b610e2e 0x13d4228435d800a 0x272407184991242) (w 0x95c3c583530f1a 0x2d745b4874b0d6e 0x93c3768b470e0e 0xc0038b610e2e)) (q (w 0x54453240e3800a 0x1df43bb801702ae 0xe841af839c8f5f 0x8d407185bb0f5e) (w 0x2d6400a818906ba 0x198c3a8873f16c6 0xc4459c82890eaa 0x1bb41a9878d1392))) (q (q (w 0x1c5c12b878b049e 0x2da43a586b716c2 0xc5a3870716ba 0x38e3ca8007000a) (w 0x1da144c3330609 0xce418243538b5a 0xd4e2d7835286bb 0x18ba1cec0a91631)) (q (w 0x2d7c1c2863b09a6 0x1c002800306a6 0x18ec5af47af8f12 0x1400180070c56) (w 0x18b2506c7af0f12 0x7b403b4a658c76 0x1e245328b5e9533 0xc00280070f5e)))) (q (q (q (w 0xe1426880768f5f 0x1ebe50687af0706 0x1b3a4c8c6431321 0x163c33d46598cb2) (w 0x28362c289008d9f 0x299632285250bf5 0x1ebe3c487af1681 0x28d403b82290619)) (q (w 0x18bc26484d109a6 0x1b5c3d386330c5a 0xc1ac835b06ce 0x38c0268007000a) (w 0x2bce3d7878d0f12 0x18bc1c780cf08d5 0x185425b84450992 0x2a6c575830f0dae))) (q (q (w 0x2bcc5a487a70c66 0x1c00280510006 0x1ebc3c6829b009a 0x1bea54dc0d10f12) (w 0x2bce05484ab08e2 0x2a6c3858afd864a 0xa6c00380050006 0x2d7c3c487af0f1a)) (q (w 0x1e2400380050006 0x1dc2d481f29537 0xd6c4e54b198452 0xc8c54a49cb8536) (w 0x2cb65a68706952b 0x26c2598c22f0731 0x18c259cc6d9126e 0xd6c36b83051632))))) (q (q (q (q (w 0x1c002800306b2 0x1e343c480e3009e 0x6d41414b198f5e 0x1ae4361866304ca) (w 0x26c414d87610ece 0xc17486e10956 0x1e043c48007000a 0x1ebc3c683251536)) (q (w 0x39c07280b916be 0x8400380050006 0x2a6c3c087890046 0x11ec5af46c38f5e) (w 0xd5c58c86c3169b 0x1c00280030e16 0x1e043c48263009e 0x1ebc02681611536))) (q (q (w 0x1e841a989e68d87 0x1b0e36187890bc6 0x8422d846101c9 0x18cc1ab445b8046) (w 0x1341c6862d060e 0x29aa230c0e3009e 0xd6c1888a7b0d72 0x1e643ca84610f16)) (q (w 0xba41a988e30dc2 0x39c24d85e30f42 0x1e343be8777002e 0x28d425d878904c6) (w 0x1c00284c90d9a 0x116c26880770006 0x1ebc02681610d86 0x2d340718a9b0f02)))) (q (q (q (w 0xc00380050f12 0x1e245a08a9b0f02 0xc342d181f281cf 0x586071804f000a) (w 0x27fc385863316bd 0x1b6449b81610f16 0x126c09c80710f12 0x1423284450d9a)) (q (w 0x18bc3188003000e 0x1ebc09f8b490f4e 0x8c072813d009a 0x2a6c3c080c50042) (w 0x58436b445b81ce 0x1e9c318845b1396 0x4fc09e81391692 0x1400180e5029a))) (q (q (w 0x1340118021000e 0x314038878d0f12 0x1ebc54d878101ce 0x4e62cb864a81cf) (w 0x140018b4d01cd 0x2a6c3c08789000e 0x4fe25589fe81cf 0x114a0a6c32114fd)) (q (w 0x12ac3014161894a 0x253a230c93708b7 0xcfc13d46c38c7e 0x38c01180250eef) (w 0x178c4bc87a09397 0x116c3854a7f8f12 0x1b6449b8a7f0c66 0x1ebc3c6823b0eae)))))) (q (q (q (q (q (w 0xb84375827b061e 0x9413c82df0dc2 0x39c3c280e30046 0x1c00285e50f4e) (w 0x1e242f187a10006 0x1e7431c894e81cf 0x17943d087a701ce 0x2cb423b87890bc6)) (q (w 0x39e00380050006 0x116e27384210879 0x1e2c18881b51391 0x31c17741b58716) (w 0x39c071828f052e 0x1e241ac81b48f13 0x1b842f380e70332 0x1e3400380050006))) (q (q (w 0x1d54331874b0d6e 0xd6456641b584c6 0x1b623c4c30f0f1a 0x29fe30087af926e) (w 0x2a406a4a9b873e 0xe4c03b4acd82b2 0x31c4a14b198722 0x2d06111824c965b)) (q (w 0x18c25a4c28d08d5 0x7325a6c5a9099a 0x2d660d48a391682 0x28e25afc38116a5) (w 0x38c2f087a70702 0x2d3454c4b6181ce 0xb0406387809533 0xc51c82910dc2)))) (q (q (q (w 0xa640718007000a 0x2d7c3934b6381ce 0x1c0028003057a 0x9325afcb6301ce) (w 0x74c111851d16c2 0x2d7c3c181a9039a 0x13c010802516c6 0x2c320e6c29901ce)) (q (w 0x39c01080250a42 0x1f2607187c8849b 0x1e0a586c6410be9 0x11ec560424d849a) (w 0x1e8414c8ac181ce 0xad41264b5f839a 0x1f243768b5f0dd6 0x1400181cd0f42))) (q (q (w 0x1e0a0e6c299000e 0x38c2f585131472 0x2d7e0e6879501ce 0x1baa5b0c6350c5d) (w 0x1e340e68ac115fa 0xc00387c90dda 0x147c1ee4b63800a 0x139c5b2c43708ee)) (q (w 0x2b925b4c0270042 0x126c36684450976 0x1b360018005000e 0x2da43668b6509c9) (w 0x1bac0ac80270042 0x1c00180051582 0x8ec12646cd8f1a 0x2e414883590746))))) (q (q (q (q (w 0x1c64348866301aa 0x2a40ac86cd0e22 0x7340718ac10dd6 0x1f2437680e70f1a) (w 0x2d8c385863f002a 0x2cbc00380050006 0x840128b58849b 0x16cc07380e3009e)) (q (w 0xa3c1c58b528d9b 0x29ac0df86d70332 0x1b3437081870476 0x1e543c680e701c6) (w 0x1d44330874b0d6e 0x934383850d0bd6 0x73400380050006 0x1b3428d879c8d9b))) (q (q (w 0x1b3413c87848d9b 0x1b3601280e30046 0x1222560c0c300ed 0x2d7c3a584ab126e) (w 0x93438380e70716 0xc00280070e16 0x1e662ac87988913 0x934383848916a5)) (q (w 0x122600380050006 0x2e40638acd0dd5 0x39c00380050006 0x1c1268b4e959b) (w 0x2d2a597c0050006 0xa44316862f0292 0x2cbc3d3838b0c6a 0x122607380e30912)))) (q (q (q (w 0x39c1c4838700ed 0x1d4c4a88acc9697 0x39c0718b5f0522 0x934383878d039a) (w 0x2b3600380050006 0x1bb45668a3d1695 0xc012848904e6 0x8c0108007000a)) (q (w 0x9ce36680e3004e 0x1b3401380211479 0x2d4c58c80e68913 0xc003824d0e0e) (w 0x2b043c04acd800a 0x99c3c180a9034a 0xa3c3a586b714d6 0x12245668b5f0522))) (q (q (w 0x1e540e680e701c6 0x1bb4188824d0e0e 0x1400180070f92 0x696139878b0f1a) (w 0x2be421583590c61 0x2c8c22186eb0b06 0xf5c1ec843708f2 0x8ec013802100a2)) (q (w 0x1c0028003002a 0x1d543318b2f0f4e 0x143c2f587510e7e 0x88437081cd0f2a) (w 0x1c1c36681a5002a 0x1c0028003049a 0x2d1c3d041a58f1a 0x2c5c03b42218bc2))))))))) (q (q (q (q (q (q (q (q (w 0x6bc27f86310292 0xe040718291051e 0x69407382210f4e 0x16b422183d680ef) (w 0x84028845f0c62 0xe0431e8b3f004e 0x5241a9405181ce 0x1dc028862d0c5e)) (q (w 0x8843d383810522 0x1460d280e701c6 0x9ea03bc0cd052d 0x8c01281a5861e) (w 0x886188878501c6 0x93611b8185037d 0x9b2139c68106e9 0x24ba136c3210312))) (q (q (w 0xf2c329866b0072 0x5c35b8a95122a 0x5e05487950efa 0x17843ce89170f4d) (w 0x1e542f5850d0a1e 0xb4c38381a9039a 0x1400180e700a2 0x254400b4353800e)) (q (w 0x1e0c1a9874b0ea6 0x66455f4017839a 0x170c0df86ff0b06 0xc11d8511140a) (w 0x61c0e68007000a 0x1b0c38544898f2a 0x10dc244879d15fa 0x1a84013802107ba)))) (q (q (q (w 0x1aec47389290e76 0xc002851f04d2 0x3440d982ef000e 0x61c1cd805104c6) (w 0x2a43ca81cd002e 0xe940dd84f88043 0x1854308830f0aa2 0x12ac0ac870b01b2)) (q (w 0x26ec24c80210be2 0xc13486bb11ce 0x6cc1778007000a 0xe6c028826301a2) (w 0x61c49486d90d1e 0x7340548795002e 0x73400b8187124a 0x1d5a00bc0a90f2a))) (q (q (w 0x1d2c1a986e1046e 0xc8413686b70db2 0x1c0028003002e 0x5e0548795039a) (w 0x17ac3a586b71351 0x1c1c37085130043 0x5c39382cf0596 0x39c00380050006)) (q (w 0x5e3ca8051039a 0x17aa013c6430c25 0x144459041bb8a1e 0x17ac230874a846f) (w 0x1c1c16286e10a26 0x39c00b87850592 0x1c002800300a2 0xc3858795039a))))) (q (q (q (q (w 0x940d28007000a 0x5c3c280e30046 0xd4e31a862c834b 0x198c16185990f12) (w 0x1b8428985eb0eaa 0xb243838795058a 0x14001805101ce 0x9413d81cd000e)) (q (w 0x5c3c280e30046 0x8ec3d3879d034a 0x198c1d083a506c2 0x1b8428985eb0eaa) (w 0xb243838795058a 0x73400380050006 0x6944e5878b0442 0x5c3c282c30f1a))) (q (q (w 0x18b2011c05101ce 0x56401140258b46 0x5c3c282c30f1a 0x6fa00bc0e700a2) (w 0x1d44330823b036a 0x1c1c0e685130bd6 0x61c166878d05aa 0xb1c37682d10dc2)) (q (w 0x39c02880170f02 0xc00380050f2a 0x39c1c58a988047 0x6943cc8600834b) (w 0x2c6c4b28a35028a 0x18d43858357064a 0x1e742cc89390c62 0x13c026838b0046)))) (q (q (q (w 0x272436b893701c6 0x144c2f5874b0d6e 0x1e3416a8707039a 0xb443708187059a) (w 0x5c3c082c70dda 0x143ca80e700a2 0x2d6a011c003000e 0x2d4a026c4e90b4e)) (q (w 0x1e0416a87070046 0x140018051002e 0x241a001c0e7000e 0x2d74001400595e2) (w 0x1e29385fa8007 0x5e1658377147d 0x8e0c2817f11ad 0x13e1e583c911a9))) (q (q (w 0x1c02028c3250c11 0xb7c0c840e38bca 0x142a073c27704f6 0x2c3a0d2c4e90b46) (w 0x47c08641b58842 0x886092815e839b 0x141a1abc62908d5 0xc2ed80330a1a)) (q (w 0x2adc335803888c3 0x2a40ac826d01b2 0x170e00188de8913 0x23722f8c00311a5) (w 0xc02c46098006 0x19ae00188e080b3 0x15d21a6c0030699 0xc51545758006)))))) (q (q (q (q (q (w 0x15b6001856c8d03 0x251a366c0030f45 0xc01946ed8006 0x1be001806e8067) (w 0x1aa018c0030061 0xc036406b8006 0x15ee001857a80db 0x2a4a3bec0031559)) (q (w 0xc1a547818006 0x1e0e0018a9e8697 0x2c2a3c2c003151d 0xc59547898006) (w 0x1e2e11c86708007 0x13823c6c9111369 0x1baa3cac157095a 0x1f84005800d0012))) (q (q (w 0x1e764bd84528f33 0x2c004800d0e2d 0x18ec49e47a18fda 0x1e9e1c1862c8f47) (w 0x18ba3e4c6370b5e 0x1e84469c4d3070a 0x235631b89610f92 0x235e28e81a70a09)) (q (w 0x23762f883510c29 0x185430883430ae9 0x104426483fe91bf 0x894115854f0c62) (w 0xb8401e48e180ea 0x97c38b490785be 0x196c39b491184ba 0xcec19e80588cb7)))) (q (q (q (w 0x1d7c56a82f6867b 0x154c29a473786b6 0xcfc12883048ebf 0x245e12385ce922b) (w 0x27456583250f55 0x1a407480e505ba 0x214041806700ca 0x6a416881d481cb)) (q (w 0xd52494c0870106 0x27f2497c3b106f6 0x22404385510ab2 0x251e1dd83cc9273) (w 0x251c044808307a9 0x12ac50549658096 0x26d623b896492f7 0x24fa47ac55511e9))) (q (q (w 0x1bbc21e493f8ac6 0x1bbe2b18804887b 0x13e205bc0e1016d 0x42418540e18ab2) (w 0x27f60a784e09397 0x20140dd88ef00f1 0xf5c3f2851b0582 0x2024044808313a2)) (q (w 0x12c4a387fd136a 0x1fb2477c46d09d2 0x23bc3f085e3155e 0x25944da88090bb2) (w 0x251e4f9839e91df 0x10942dd49658476 0xc5c30044218842 0x23a622688e8884b))))) (q (q (q (q (w 0x224043859913d1 0x1e2e11a878a936b 0x2d24e8c2d50bf1 0x11c07580e9011e) (w 0x6524f4c0850106 0x27ce0eb81d502d2 0x642515c5671385 0x14645084a3582d2)) (q (w 0x2bf251fc563100a 0x16644c94a8f8562 0x27b62f189ec9327 0x6ea1eec3c307b9) (w 0x27bc4e94a9388ea 0x142c2d1880100f2 0x264c40280890106 0x27be477866f1022))) (q (q (w 0x154451f81751019 0x920bac66f1022 0x19bc40886371382 0x164e32d8592947f) (w 0x1fb232dc6391369 0x17424cfc99f13da 0x20142a885990a36 0x2240438a0509f2)) (q (w 0x26d60c3866f1022 0x26d439286bf1351 0x1e41ee49b58a26 0x154c3a5895509ee) (w 0x20141eec50f1526 0x26d43f285230afe 0x20044f188090572 0x19bc40880890106)))) (q (q (q (w 0x26d647785028aff 0x2a4c3a586b713b5 0x146c3f28805030e 0x168c15c89b50a46) (w 0x27b633788110afe 0x5d454cc5111239 0x27b4404865b100a 0x19bc408857f0b46)) (q (w 0x5d44cf87e482eb 0x20020bac9ed1012 0x16642d1880507ba 0x22404186f5136a) (w 0x278c404866f1022 0x15fe27f89ee87bb 0xee440089e50361 0xf344d389d30026))) (q (q (w 0x2014033804b0786 0x112422386c68097 0xee60d6824f11c6 0x3c0b881690d01) (w 0x28fc1dc82ed0362 0x17fa1dcc80900ce 0x24dc25586c78ac6 0x146c4028a930e96)) (q (w 0xf7429187e50582 0x1e237ac9e31012 0x20c28583d50772 0x12c40488ef0112) (w 0x201440488ef0a16 0x25542bf86f5101a 0x20141608a930e96 0xf74291851b0fca))))))) (q (q (q (q (q (q (w 0x5d43f489e31012 0x18dc4b8404b81a2 0x17542cb899c80f3 0x19bc4088089010e) (w 0x5d61bd862c8113 0x20442b189391009 0x22440243b98cde 0x204428d89c68113)) (q (w 0x198c4a343dd8cde 0x8ec3a887550e7e 0x1bd623785ea8aff 0x19bc40882bd0afe) (w 0x20c23c80ea8aff 0x12c3f082dd01d7 0x148c0eb47e9810a 0x21c04187e904e2))) (q (q (w 0x1f9402587e105ba 0x1fd42a8830f0afe 0x25c03c86110c2a 0xf74402866f1022) (w 0x1f8404280ea80f3 0x24c4c240eb8096 0x11c4f480b501ba 0x3ac4df804b0fc2)) (q (w 0xb444df409380f2 0x24e02587e10126 0x1fb43f8838b0049 0x1adc3fa85e314d6) (w 0x1d2c4aa8a051002 0x204447e846f0376 0x2b2c1ee88050cde 0x2d6034806700ca)))) (q (q (q (w 0x19bc40882cd1365 0x2d44df804b0fc2 0x202403c80930fca 0x11c49783b280f3) (w 0x24e04380850092 0x24c05ac2cd137d 0x19bc408804b0fc2 0xc945908b448127)) (q (w 0x178c50f80e481bb 0x12c3f085eb08da 0xc943ae80dd0fca 0x2b2c47e80930fea) (w 0x2044033806500d2 0x24e40683b90cde 0x1d2c072c9370179 0x11bc2f583b901d7))) (q (q (w 0x6a406382928377 0x1fb4127804b0fc2 0x1f8416e81bb054e 0x111448d41bb8096) (w 0xaf407585ea84e3 0x1fd40dd80eb8fca 0xec20ddc46f0772 0x24c0dd82d91382)) (q (w 0x21c0428079101a 0x12c3f0866f1022 0x1e3404440799012 0x204403c850d0a1e) (w 0x26fa03cc8090cde 0x143428987e51252 0x226404804b0fc2 0x1fb4494846f01d5))))) (q (q (q (q (w 0x12c3f08a110bc6 0x18f43fa80891012 0x24e337881100f2 0x20142e388ef1345) (w 0x2014406809300f2 0x1fb4063896c8127 0x1f8433788110bc6 0x16cc32588090096)) (q (w 0xeaa075c0790126 0x12402383551382 0x19bc4088087010a 0x24c2d9864b1012) (w 0x1fb2023c0eb00f2 0x1f8402385e3165a 0x16cc32588090096 0x192c05a80790126))) (q (q (w 0x12c3f080930b66 0xcc2023c0791012 0xcfc30c40498cb2 0x24e0b58190810f) (w 0x214041847901d1 0x20242f187ed018e 0x283a041c04b0fc2 0x27240df87f10332)) (q (w 0x61c11d86b70cc2 0x2b2c3f2874b0ea2 0xa6416382d10bd6 0x19c03280690106) (w 0x1fd431a88050112 0x204403c80470c6e 0x1fb4063846f0cde 0x12c3f088090bc6)))) (q (q (q (w 0x20242f187ed0632 0x11f4023c04b0fc2 0x203203cc04b0fc2 0x204431986390dde) (w 0x2752041c0470cde 0x25c2a880830772 0x12c36987e08107 0x17dc3f04085808e)) (q (w 0x1f82044c0470096 0x2d6023804b1516 0x1fd436d873d12c9 0x2d414c82e71602) (w 0x2243f281870a22 0xc3c041804b0fc2 0x19bc40880970c2a 0x20140428acb008e))) (q (q (w 0x27ac034806700ca 0x226023866f1022 0x1440c385110e3d 0xb9c17487f50fca) (w 0x12c3f089e90956 0x1940428acb0106 0x11c03c806900ce 0x196c044880d100a)) (q (w 0x216023866f1022 0xba43b082370fc9 0x1a456589e900a2 0x12c3f0806700ca) (w 0x1e431d87f50106 0x20342558639100a 0x204402380850c66 0xb844bf40658cde)))))) (q (q (q (q (q (w 0x11c03c804b0fc2 0xba459a404780ca 0x1960cc892c8097 0x1802033c1710361) (w 0xc944fd4069863a 0x20e18b8b4280f3 0xa4a042c31d0f55 0x22612780c7058e)) (q (w 0x99204bc151139d 0x1a1c37e40b58536 0x11e02387fc81d7 0x25720b8c00b0f01) (w 0x2c36641bb808e 0x8de0238009001a 0x1c9a16cc5a30a91 0x11c0058009001a))) (q (q (w 0xc6604a8b1085bb 0x2c6a198c2251569 0x13b40d5435584ae 0x6d604081b48357) (w 0x5321d8c59d11ad 0xafc245414d855e 0x13e00e804e8773 0x162011c01d0045)) (q (w 0xee21eec0470236 0xc414b43b988ea 0x2c00487a10066 0x122e02384d314d2) (w 0x205a0b8c04702e1 0x8b40b8457f951e 0x196601d81d68b8f 0xf3232dc1871511)))) (q (q (q (w 0xf361ec83db0826 0x18aa337c5ab0c59 0x28ca343c4d10b52 0x2cf2366c0a90562) (w 0x106425c46ef88e2 0x269c24b848f023e 0x10a420584428833 0x11c00487888817)) (q (w 0xa941ad8ace8e3f 0x1e0604a810a8ebb 0x1e36437856310d5 0x42a3d5c0530971) (w 0x42e24b848f023e 0x20ba3f0c1470729 0x10023f2c86b030e 0x136408b47e9881e))) (q (q (w 0x3e40508adf063e 0x1aac32881f707ce 0x86c57688c30d52 0xf240b281f90872) (w 0x278427c85bb0b7a 0x19943b28559127e 0x1d6c345873f0ec2 0x1d8c397890111f6)) (q (w 0x23da08bc4ab1372 0x54457641f98b32 0xf9e2f28840863f 0x18aa26cc0c900d5) (w 0xe4456546ab8b3e 0xab442047ed8726 0x1fd60d6806e8fe3 0x18c23c0c1410f01))))) (q (q (q (q (w 0x32c14b47fd8b5e 0x201629185069003 0x194405080f10ce9 0xfe40f946758ca6) (w 0x191400343f98026 0x2374308400785ca 0x89c0f84809808e 0x7c62a3854b09e2)) (q (w 0x2c004800d0dad 0x8b40d846d7808e 0x20460a58a54901b 0xe3418282290c61) (w 0x23be04780ce91af 0x123c08fc11f0f01 0x23de222849704e2 0x3456348fd8862))) (q (q (w 0x11e4067491b808e 0x1522494c46308d6 0x2b22496c0470be2 0x18ac4b0814b0722) (w 0xcf2497c0470c5a 0x1124067433d808e 0x18b42e382969273 0x13342678a2092bb)) (q (w 0x345624965808e 0x84c13d4971808e 0x11c0018613133b 0x26ce0b88508933f) (w 0x26d628d859b0a11 0xc2c18281430399 0x170e02385c2839b 0x18222f8c0470be1)))) (q (q (q (w 0x11c02c4609808e 0xf6023803c80b3 0xd32335c0470cd5 0x11c2ba434d808e) (w 0x1d1e02387468aeb 0x29a22b6c0470ad9 0x11c00649bf808e 0x260238008801b)) (q (w 0x15ea005c0470015 0x11c3be457b808e 0xd2e023834a8efb 0x1e123c1c0470f05) (w 0x11c3c44785808e 0xe02380028f13 0x237246fc04711bd 0x11c48348dd808e))) (q (q (w 0x241e2d6850a808f 0x156450149c18bb2 0xf8433849c793ae 0xd0c1a080589393) (w 0xcdc19a8058939f 0xc2c0a1810c866b 0x27562d7862c866f 0x2be20f5c1eb0015)) (q (w 0x24dc48c49e38476 0xafc156885693cb 0x206c1538816855b 0xd0452942ad855a) (w 0x27ae3228a2293d3 0xe7e1cf895904c9 0x123c08183f500b1 0xd1402c49598922)))))))) (q (q (q (q (q (q (q (w 0xe143164345868e 0x1b3e2c886ce868f 0x2aba4f6c38b0c61 0x111c55749ef8892) (w 0x27ec4f7803293f7 0x17aa4f7c089035a 0x111c235494b9296 0x13ac2ef4a03937e)) (q (w 0x16b42d7871e940b 0x287e29185089423 0x2922510c20b0495 0x14c0c84a33926e) (w 0x1e2251fc6810166 0x32c14681af162e 0x13b4275803094a7 0x294c534c50b14ab))) (q (q (w 0x1b62529c0cb1422 0x279618b8acf13ca 0x11d428a894b13c5 0x6bc58a81709517) (w 0x2a7e1278a53052e 0x6bc556c4d102e1 0x93c5298297153e 0x2ad64b081ba953f)) (q (w 0x1fe4286849b0771 0x13244d982dd0f32 0x27bc25d862909a2 0x294c54f896d0722) (w 0x1e6454580148ff3 0x2416e891b0016 0x18ac2d685991406 0xa4c49382990ff2)))) (q (q (q (w 0xd644f7824f156a 0x294c4b68a9f0722 0x8dc2ec846a8f33 0x11243fa850a8ff3) (w 0x1fe4501846b0bb2 0x294c3cc86250c4e 0x2a3ccca9f0722 0x1fd60d684ed120e)) (q (w 0x28e2483c23b1475 0x2bb2493c24f058a 0x1124035496d814e 0x1c44de8a0308d6) (w 0x28ee26980cd0726 0x1e62529c69d0ce5 0x83c12447999476 0x1c7a2eac5d50b9a))) (q (q (w 0x226254fc59b0b3a 0x169438f4ab58aa6 0x111c3804ab78b4e 0x26f42358abf8892) (w 0x1cfc55a85bc9583 0x228411d85eb0ea2 0x2a7c55b8883114e 0x142c28682c30b06)) (q (w 0x11cc0d68693051e 0xb0412784470e02 0x29540668927107e 0x32c52a85df0196) (w 0x27bc414824f1582 0x29a255ac5e10f32 0x2b06065828d153e 0x111c562c1ad0e01))))) (q (q (q (q (w 0x2b0423582930892 0xdf438f8292958f 0xdfc0dd824f0586 0x32c52a88049593) (w 0x178441f81a912be 0x76433e4acd8f32 0x22842a9890109f2 0xa4c2858583156e)) (q (w 0x1cac4aa81ad09da 0x32c224846a8cfb 0xf4421883c0959f 0x11ac231828d0a16) (w 0x19f403784eb088e 0x2b3c23985eb0e96 0x27bc41482c11592 0x2b1c4538acd0a2a))) (q (q (w 0x93c55a82c306fe 0x2b1e3cc85e11132 0x13ac2238b490a0d 0x2b1c567869300de) (w 0x20fa563cab51592 0x154c39d8a37100a 0x229c45088990cfa 0x51c1438ac1156e)) (q (w 0x2b1c4418ab5049e 0x142c2c186930a1a 0x17843cc84ed035a 0x20fc15f8a8a850f) (w 0x19f428d88a68cfb 0x178441483590cfb 0x2ad4349828712be 0x27bc3cc8ac71106)))) (q (q (q (w 0xf0c4e942878bc2 0x10c43a583c112aa 0x1c7c45085eb1132 0x229c1178ab70a1a) (w 0x2b04236850b0a0e 0x11ac2318147051a 0xa1c38084eb088e 0x2b3c5638883057e)) (q (w 0x17843cc89ef1052 0x14343494287956a 0x52c117800a857f 0x2c7c27c4ab58866) (w 0x220c0bd8ac18aa6 0x2adc1618a1b1142 0x26f414781490e3e 0x10cc44c88a7156a))) (q (q (w 0x1a4c285851b0b06 0x13b40d68287049e 0x20fc2f08799057e 0x142a15fc5e10f32) (w 0x13b415f8927156a 0x1c0215fc287035a 0x8bc563c009001a 0x220a566c14b0866)) (q (w 0x257c14982c30cfa 0x142427587010196 0x27bc414824f0a16 0xa1c15f8acd06b2) (w 0x120a33ec5e10f32 0x126c38084531182 0x248434c83d11342 0x143427e85eb0e96)))))) (q (q (q (q (q (w 0x11d441f82c10976 0x29ea460c5e11052 0x5ec43a8275061e 0x1bdc4418a1506ee) (w 0xf5c22983b90786 0x2264514809d0936 0x140c274877f1142 0x1e9412784671182)) (q (w 0xd6425d87db101e 0x10ac14282bf159a 0x1df444781a9007a 0x6ec23a828d035e) (w 0x20a4143814b0cfa 0xa162f089ef0f32 0x126c11b84cb111d 0xee427583d11342))) (q (q (w 0x20a425d850d09fe 0x126c51483b887a3 0x34265867d911e 0x220c1e887c10866) (w 0xa5c2338931035e 0x12ec4f78829049e 0x2afc1428927050e 0xf462f08799057e)) (q (w 0x226424d89891525 0x223c4d183c3114e 0x13ac26384331342 0x135223ac4750bc2) (w 0xb0412784751486 0x2afc1428927107e 0x13ac4f78829057e 0x17843cc83d10292)))) (q (q (q (w 0xf7c1e042c1850e 0x274c3af83d18786 0x131c33e477d8e56 0x2cec229467d8976) (w 0x26c447809d0936 0x19f400481450996 0x6bc236888302b2 0x32c40084671262)) (q (w 0xa1449382c10e02 0x12ec4f78829049e 0x1e6415f8abf050e 0x27ec56242858bc2) (w 0xafe2a9891c850f 0xc1a160c0cb14a9 0xb2c4c2467d86ee 0x6bc1be88008f33))) (q (q (w 0x26a444c48c184b6 0x17ac3a589898d6e 0x20a44f7c4731343 0x20fc15b8515155e) (w 0x214c065825b0f32 0x27ba4fdc5e1050a 0xa142f08853056e 0xb34143829293df)) (q (w 0x20fc28a89ef1052 0x27ba143c5e10f32 0x6a440247998a2a 0x1e6450ac83f13df) (w 0xa1c0638a551052 0x176c4f742878bc2 0x20fc28a89a08f33 0x214c15c84730f32))))) (q (q (q (q (w 0x20a24d0c5e1050a 0x27ec14389a1155e 0xa5a4d0c5e1114e 0x2a4fdc0cd06fe) (w 0x13b4285859b0b3a 0x2304534829694f7 0x26d4563837d0b3a 0x23062f089fb14f6)) (q (w 0x23042ed851b0a0d 0xc3c01348c19342 0x1e441328551115a 0x1adc44c818709f2) (w 0xadc2f5874b12aa 0x28a42f08853107e 0x21d4233846d0bc2 0x268414282570516))) (q (q (w 0x9e2f088c10352 0x22b411886430b9d 0x13e407081bf0aa2 0x1d2c3a889550cc2) (w 0x61c233846d0bd6 0x1c0444c8a290196 0x13ac28084fd1142 0x6b40cc89a109d2)) (q (w 0x23040d4883f056e 0x8c614285e110a6 0x82145c51b1341 0xadc44c80219452) (w 0xa142f08853107e 0x334414846708da 0xa2c4c78171136e 0x6bc0d480270462)))) (q (q (q (w 0x9e2f089a11182 0x14244668acd052d 0x2b32118c1a90d26 0x148c118428b956a) (w 0x173e47685ea8463 0x20a41188021107d 0xacc235889908f2 0x178442980271106)) (q (w 0x1a3a010c46d050a 0x11b42f086cd1312 0x32c4148a55142a 0x220c01080b9018e) (w 0xa142f08853004e 0x8c619283a08043 0x142a460c02108cd 0x32c52a84630516))) (q (q (w 0x1d7c1e8870091db 0x72c44c8a1b13a6 0xa142f3828f05de 0x160c28380c7004e) (w 0x10cc38f8ab71142 0x2a7c453802108c6 0x3340658a550a16 0x26ba0e5c5e11182)) (q (w 0x72c12b88750622 0x1d2c4aa86b70e56 0xacc283850d0bd6 0x32c52a80c71052) (w 0x220c01088c111da 0x17841428853004e 0x1784063882908e6 0x11d423141cb9182))))))) (q (q (q (q (q (q (w 0x6bc0d681710e02 0x33406588290396 0xacc01088c1018e 0x178442980271106) (w 0xafc44c4021850a 0x229c4508805107e 0x142c53d850d156e 0x31c06688290a0e)) (q (w 0x6b42ec828510a6 0x9e2f08021157e 0x146c1778287114d 0x112414285e7100a) (w 0x17742ec85070526 0x9c0108abf035a 0x20a20e5c0d10bc2 0xa2c23481cb08f2))) (q (q (w 0x9c14b85d90a16 0x8455f81ad0bba 0xe4c03b40218bc2 0x20045088a68804f) (w 0x2842013c027052e 0x30c14a4077819a 0x1dc1ab41cb8726 0x233428485d9004e)) (q (w 0xa1e29181a9100a 0x82145c17714a1 0x13b42ef4287850e 0xe441c9800c857f) (w 0xd4e2d0835286af 0x137c088812f15d9 0x1c540a6848309c2 0x1d2c3a986b70d32)))) (q (q (q (w 0x44628a82b70bd6 0x1a40a6c68905f1 0x14544a543d1863a 0x1b8400a8a8308da) (w 0x1fd400482dd08d2 0xe4c3f680770dae 0x20ac1ac838b0722 0x265c317862b06ae)) (q (w 0x1e243fc447592c2 0x280c146850a8d13 0x1fd4344806f09d6 0x18961c883930c4a) (w 0x280c2ee8033052d 0x1ff403b89bd08d6 0x11d2312c6250c62 0x2b3c312862b0b32))) (q (q (w 0x255458286e688eb 0x1bb423685eb0e96 0x177423086ff056e 0x1fd4565891b002a) (w 0x168c31489bf0916 0x134426985af0b32 0x173c535401588ea 0x242428686e708da)) (q (w 0x1e2411b89b305ba 0xd5c15b86d70fea 0xe2c1c883810fda 0x134c00a862d125e) (w 0x257200ac47509a2 0x32c12d80090722 0x11d426884d3002a 0x240d78800802b))))) (q (q (q (q (w 0x6bc01342dd84b6 0xd5c2ed850a86af 0x176c11b4357835e 0x189c31183570916) (w 0x11d426984d1002a 0xa1c01082850bc6 0x2c142a98b1e802b 0x17845ab88648043)) (q (w 0x2ab2142c0150bc6 0x30404d846b028a 0x176c2758717015a 0x69c0d182850bb2) (w 0xe6c15685e110ca 0xaf441682b31082 0x147428480150bc6 0x21942cc82bd105a))) (q (q (w 0xa1e2f085e3002a 0x3b405680c10135 0x178c1dc8483102e 0xace12a80150892) (w 0x21941dcc5991219 0x11862f180150bc2 0x1c5a23ac4ed0f89 0x142c245c4ed09d6)) (q (w 0x2ab22e7c0150bc6 0x269c1eb462589a6 0x1a4406b8435006a 0x5c43b081590882) (w 0x304064864d102e 0x25f423588630172 0x1764245885d0c4a 0x20b40d38503151a)))) (q (q (q (w 0x166428685e90a26 0x178c42d85e110ca 0x10d62308287002a 0x5ec187827b1081) (w 0x24dc07086011192 0x11b42f5874b12aa 0x298c2358463011e 0x17642ed848b10ba)) (q (w 0x216c0b8898f151a 0x25f44318435050e 0x14742f185e110ca 0xa1e2308015034e) (w 0x11aa2f4c48b0a05 0x17a4064c4490192 0x21942cc851d050e 0xa1e2f180150bc2))) (q (q (w 0x17a60d8822b0c61 0x17a2314c22b0361 0x1664143828509da 0x17842f1801510ca) (w 0x1a2c159428588c2 0x26e406e875b1082 0x13a4245885d14c6 0x127c00a85e310b6)) (q (w 0xd4c41688631346 0x18940dd8859034e 0x12ec26984d10992 0x16642308435050a) (w 0x17842f1801510ca 0xd1c1c187a0850b 0x215c31e89610c5a 0x544328599050a)))))) (q (q (w 0x2aaa142c5e10bc6 0xaf454588170182 0xd1e07a8a72850f 0x5443285af143d) (w 0xd4e11585e10bc6 0x142c2ec82870915 0xe0c42b8353105a 0xa1442f83590456)) (q (w 0x178c00a88650b5e 0x179c32543538bc2 0x219221ac2850736 0x541a985e113aa) (w 0x10d621a84618bc6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(1,139101912670389),(2,4612100382032457539620),(3,1121528812863496361),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1499257),(11,106115422937257),(16,34156213169750180115161129),(17,2048711556803578913924463196241926),(18,140754603040958),(19,1148522370866495654),(22,21878071362),(23,106663500726409),(24,106663500767378),(25,106663836401810),(27,17716936713),(28,17717067785),(30,11275534473),(34,15089778950057228369924),(35,136901614280841),(36,2515206976177037316018260806860804),(37,136903694557337),(38,129758144192687),(39,250084743861556688276682833926),(40,14020088505352482988085),(44,13691617436),(49,14942214005766452543494),(50,127558516334631),(51,819753550150434983),(52,1711436585125765173),(53,106663500832914),(54,106664373272722),(55,113812473921682),(59,140203773059223),(60,14056981969857986076708),(65,96718677764131257345040425),(66,4612172439626495467540),(67,1139540462862295221),(68,100617462005913),(70,1878015339741216787),(73,94569476980901),(75,1582216135617543538238702254866436),(89,85772108734610),(90,11363487116369903132708),(91,977382836045840533),(94,25502392428),(100,14899470483),(103,819742003801809042),(110,37782916828106973918961705),(112,13134644789265474297892),(113,1144020968852832311),(114,27985420396),(115,75262569062031781549850772),(117,2793753),(133,67103463608383188885553298),(136,1349348907761246121736379777402698663251197956),(137,11806208975238511067165),(139,20771479618803674398715890552205787140),(140,77378373754336014710841499),(143,121508518387863),(156,77682892884760977926348992),(159,208915598368821),(166,1715905546915635226),(169,96718677547953526690521113),(175,88521290514584),(176,1531292598890332180),(179,1878024136908111907),(184,113261375971486),(186,1153061708312879291),(197,10773132750418941878306),(198,10773348923201055662114),(200,94569275629730),(201,98967322140834),(202,98967590576290),(203,98967590600869),(207,1324087980348203042),(208,6789226075724801400982),(210,17114685606),(213,15973343395),(216,819750800968704162),(218,14462675240287337824262),(221,113262516822174),(229,9408668240539762811033),(230,66801195160903945496641682),(232,1121499673590669476),(245,1058459173606678686),(248,71939794188730202729169068),(251,1342104578082299938),(252,140204444623070),(254,11806208971939237896224),(256,128452316392185424108691497),(266,8744621485983115149468),(272,121506840690840),(280,96718677547956825762471968),(281,111225861386504544165683241),(283,1071980969953968286),(286,11216124826914795126824),(287,11216124835161333678124),(292,864788446912544936),(293,1080961229026328744),(294,732891939054790170753278222374),(310,93091014645394101443600404),(312,17114554518),(313,2555776747748960717202868393869318),(322,1974393),(323,4259756671373639159294942115184681),(324,7121298999197572677802),(325,1067481769782395051),(342,864791194214801465),(345,7018161901590187725674766777671745),(351,14094319779),(352,15235211415),(364,1148547663123988650),(366,927845989125177491),(382,1585318752055468057),(383,8191345281054270775475),(396,100065961246871),(399,2292112851145744856879605846425604),(408,102266125508775),(410,112163139592379),(411,539799590273130441112164728978),(414,112162871140533),(418,112163139592373),(419,15121510078609214046209153087049875460),(421,1153060608667246785),(422,139101912703165),(425,12819226745),(426,1148521271623344298),(427,1148548759615365295),(430,9334921800491271078058),(462,37782289566727783408115737),(463,19647332235249631598346276),(472,132506319184041),(476,17114734758),(478,70730351792736862132076698),(479,732894659248564768110910160904),(482,3791246476104268163093909385374601497645465604),(486,127557845926024),(487,132506923385002),(488,4612172441275964235802),(494,112161730027669),(499,100067638763572),(508,7637866384454172639403),(516,126034501605920164077453380),(517,16107839691),(518,128656686538949),(524,1135029166586609861),(528,13577312604388730855503),(530,1711436585125814331),(531,130568047225458517709766726),(538,138550210142273),(542,1765472632016846924),(545,131955422773452),(556,3791264172449532088687253647128071859028934660),(557,871611341558253907438639611936),(560,17181302905),(570,14094344355),(580,3791545958151281123987177379282358310610796548),(581,124806784761910),(593,1531273906991243332),(596,1769965783800217604),(620,106663500832919),(694,132507057873052),(698,139104396091548),(700,138554573168874),(701,71939757254703061325463715),(702,131957302050973),(703,6715299458697476358197),(713,311994441502471184922318077958),(737,1139541013624758459),(739,131405465313438),(743,130853024972921),(746,633898146676441610717519790248),(760,139104127639708),(763,140754199847065),(772,8781708649255677542556),(786,140202699243687),(788,860287595661549730),(806,208915598762085),(807,3121509),(808,14499438098204019703812),(809,14499483139698522718212),(810,14647012050793696116740),(811,14942159955973048942596),(812,8560118009301034107033),(813,3726656664844930195481),(814,37783101322573159686963280),(815,231453372383252),(816,3481897),(817,3547457),(818,3449189),(819,3383611),(821,139103053766828),(822,3252489),(823,1153061708111528111),(824,1582216129875072045039775274549252),(825,14610163604140780027908),(826,589434359373984908506813147938686396055556),(827,14942204997467551956996),(828,1896029738250698771),(829,14351918195407746891782),(830,7121289991998452154522),(831,14610172612439680614406),(832,6789217068525211025554),(833,3514715),(834,77380144655277889508679840),(835,140754603040975),(837,3383643),(838,186922882539540),(840,3449113),(841,15570755747),(842,3416379),(843,3186971),(844,3416411),(845,3186987),(846,3252517),(849,3449129),(850,1711436584052072507),(852,3219755),(853,1153061708514443471),(855,3252585),(859,3416373),(860,3449141),(863,3547445),(865,139104932995288),(866,1153058409375342775),(867,1711436585461653596),(870,10330573033782242385942),(871,117572721930475793989894150),(873,140754199945369),(879,130857051807907),(882,3187019),(885,873787398353469464),(887,423388946870214681),(890,206716307046456),(891,3449173),(892,2924885),(893,3394597259318873464852),(899,1116999371088609400),(901,1135013769598091388),(906,3514721),(907,873798394140835894),(910,12986931214640377749529),(911,113261375897751),(912,3514709),(915,873803891698974784),(916,3383659),(917,3416427),(919,3481963),(922,1139516821147672730),(923,19647258443769187041361961),(927,3481969),(928,1085495066632831144),(931,1085495068444876968),(934,124258908332215),(935,13134568226422339772457),(939,11806208974138462511129),(940,1071985919098699949),(942,11806479192865622122521),(943,13355951676603929239626),(948,3383679),(949,11363649245956555579433),(955,9334894773945100435604),(956,11363649248705603084329),(957,1153058409375244457),(958,69293230377720013427078706956073787493),(959,6789217068525479542932),(960,102265051635863),(961,1153060608600137921),(962,1153060608599883932),(965,18776927656597554358921924727409786884),(966,1080966173539803194),(968,93091900251240875556249641),(970,1585318751787032605),(972,12282388649),(974,194069977038868),(976,927841590474686518),(977,140204444229801),(979,1153061708312879279),(980,139104060407869),(981,138553297830061),(983,3121473),(985,131957099831405),(987,819747501359243321),(989,6936804533563573993620),(990,136347026006057),(992,15973810371),(996,140204712665263),(998,102266796236858),(1000,1144042956669296749),(1002,864791192536604731),(1004,12986931216839401283609),(1006,100065759715352),(1008,7084410014100092207255),(1010,837761893560393765),(1012,1053963822665654466),(1016,6715425557287482589209),(1022,140202632265903),(1026,15167987878),(1028,1153060608600146101),(1030,1076460377775333538),(1032,1004406083547447455),(1033,819747501359702073),(1058,2842965),(1111,864790092622274615),(1112,6715371514092491055158),(1113,7084369471803746623542),(1114,7084369445960928378933),(1115,127558516924585),(1116,118761350160537),(1117,127558516809891),(1118,1724938037890949156),(1119,196271215050844),(1121,14462598659850004201478),(1122,1582191371073917402547305542893572),(1123,8338914725097725526211),(1125,14020088508101866037301),(1126,127555631210665),(1127,1148524020402397338),(1128,9408897944465281007823),(1129,140754602696863),(1130,1148557006153891894),(1131,9408839380075791401135),(1132,1062978719374139562),(1133,14351864145614343290884),(1134,9445872506752915439797),(1135,1153060609002799291),(1136,631421359866626171743042396327),(1137,15772303538),(1138,14899888217),(1139,3481957),(1140,999920078253678739),(1141,140203705983135),(1143,819742003801809045),(1144,1148557009375445199),(1145,129207314800794),(1146,4612194984015327592516),(1147,1148539965468655802),(1148,3121515),(1149,13356005719799457685578),(1150,9408915959963302092986),(1151,16711491747),(1152,13355951676603929239594),(1153,1071985917487964323),(1154,14832672962),(1155,309519166034519324153791086633),(1156,15235481750),(1157,16711467158),(1158,16175186086),(1159,1121496924677259414),(1160,873801144262352950),(1161,1121528813937238197),(1162,1139515171880214698),(1163,77380144857966264442167465),(1164,208915598630972),(1166,3984965149811403989017),(1167,136903694655657),(1168,3416405),(1169,111225344855152482161532969),(1170,1535758262815981588),(1171,104465887043753),(1172,999914578212274322),(1173,8560118013149794607240),(1174,9335124487216131555484),(1176,869299193969549462),(1177,17181909224),(1178,1153058409375342773),(1179,3416445),(1180,950359587537748119),(1181,7121298996997744017558),(1182,140754200043689),(1183,4612194982366664163396),(1184,140754602934479),(1185,869297544769233046),(1186,1139515171880214682),(1187,500948818420381056964006116135963753644080),(1188,855787295844245658),(1190,3449209),(1191,140754200436952),(1192,3514649),(1193,169882935853116),(1194,3416421),(1195,1153058408301600949),(1196,71032583247640519694049452),(1197,881506399096678762000605945892),(1199,100617462030486),(1200,17181958351),(1201,2924841),(1202,9408956492909703970936),(1203,1071984269831102633),(1204,3121493),(1205,3121461),(1206,2292112845403273363679029128904708),(1207,8080624266071344644251),(1208,9150512897751291936888),(1209,8080529691030267969683),(1210,1121523865061089461),(1211,129206710624437),(1212,17181909208),(1213,208915598811243),(1214,140204713058526),(1215,16711876792),(1216,1148554810352296158),(1217,136904768422041),(1218,828762948696875158),(1219,1153058409375244441),(1221,1071984269830987939),(1222,828762948696826006),(1223,132506722255055),(1224,76473450290568017609162921),(1225,140203907629222),(1226,9334921797192333541524),(1228,9335052420824390123678),(1229,1153060607593291933),(1230,8744603467186022228116),(1231,77380587426671405947003028),(1233,16175186146),(1234,132506721837219),(1235,1663173),(1236,1387164214124421145),(1237,14093884489946221781051),(1238,57491281268285738268900803298793144324),(1240,1711436584052072501),(1241,1071984268488851614),(1242,16174932134),(1243,869295345343127705),(1244,1711436585059000412),(1245,1531274456746860569),(1246,104465886896278),(1248,140201894207654),(1249,14315015698961427202052),(1250,15973761193),(1251,4612181473217049231402),(1252,145655974592827369775372087065332959723524),(1253,8080520683831013228691),(1254,11806208971939909074975),(1255,139101912670395),(1256,1121523865061089433),(1257,13134626778165701025860),(1258,140754602672303),(1259,1711436585059000380),(1260,111225344864161882050142249),(1261,1387139475112755225),(1262,16712007864),(1263,16711811208),(1264,1603340298196131917),(1265,11806425149670294888473),(1266,37782289463146641447387161),(1267,1148557009912447198),(1268,9335110951675620638893),(1269,16712081601),(1270,1148548761762881719),(1271,15168102569),(1272,13134568226422339837993),(1273,70124486750212318741995656),(1274,855787295844262058),(1275,636377956280511531664539320503),(1276,3121505),(1278,12986931216839937875993),(1279,1711436584052023349),(1280,9482775010346799063232),(1281,140200820195478),(1282,14094459058),(1283,1715904447135522836),(1284,70730351788226115544768659),(1285,1711436585461702748),(1286,13356014728647979868202),(1287,9408681751339450286230),(1288,140203772854423),(1289,562164749229097569010686127702842412154884),(1291,140754603040990),(1292,77078319276470424458477755),(1294,837767947586076827),(1295,15973294246),(1296,1080961229026295973),(1297,17181909233),(1298,1153061708514156719),(1299,8633941019887496151101),(1301,960675626661704320010273554436),(1302,1148554810352271576),(1303,9371950397727291424942),(1304,923343489412317364),(1305,229256563884123),(1306,94569275646117),(1307,111225344864161881848815657),(1308,855785096552530089),(1309,17114259615),(1310,1085495067438252168),(1311,455616644918155087181675405458),(1312,37783101322570960462118960),(1313,15168397490),(1314,140203706245310),(1315,8670825501939333480611),(1316,208915598770267),(1317,855787295844130979),(1318,8670825501939333480623),(1319,1711436585461702747),(1321,10810134324956612395012),(1322,15234949266),(1323,7969822195093433688212),(1324,15973834918),(1325,7969822195093433688214),(1326,9298082356639026282652),(1327,1135028615018684596),(1328,11806208975238779543577),(1329,1053942376752324662),(1330,1121528812863496376),(1331,1044957723593662600),(1332,130853025013906),(1333,11363649248705535975465),(1334,819754099503210553),(1335,186923755438157),(1336,193520355442705),(1338,140754200436920),(1339,21103076649220553042591711637287256068),(1340,121510666272957),(1342,194069977038916),(1343,176480005750844),(1344,855785096552530073),(1346,999917878626410649),(1347,186923151171609),(1348,414361955600728089),(1349,36574175300271255291502617),(1350,16175161576),(1351,68723839246361),(1352,13577312605488242532429),(1353,13872496541113680068633),(1354,1387144423116546077),(1355,1387141124581662749),(1356,4169450604947008987161),(1357,37782916652445147639250992),(1358,140754200043673),(1359,132507191459991),(1360,8855491103255029473344),(1361,1080992561953103972),(1362,2097401),(1363,10920940896786378424337),(1364,15772483750),(1365,14094114966),(1367,14094360729),(1368,9371810780636921716795),(1369,2398355985198490230809),(1371,131407411396759),(1372,8855491096657959706676),(1373,1531274456746860563),(1374,1387141124380196893),(1375,139652138025086),(1376,279807698286607006094296686628),(1377,1878035133500973082),(1380,927847638929694901),(1381,927840490963058740),(1383,14899667091),(1384,96718751605150747711701017),(1385,10920940896787183771665),(1387,1071986469458690123),(1388,130857051807919),(1389,990912328639266975),(1390,756671265435885608),(1391,1558297154224087069),(1392,11806488200064876847129),(1393,2892123),(1394,16711925970),(1395,16711614617),(1396,16712057058),(1397,292768064599400473),(1398,279798931323641768027426439172),(1399,37782400265222568704172085),(1401,562982942528675865),(1402,2892097),(1403,96718751334932021290401817),(1404,11806208975237974138905),(1405,136905372663992),(1407,1116998264529788969),(1408,1896074823731028004),(1409,1657386792662138897),(1410,13134590746069744132137),(1411,1715923141249425482),(1412,1085496718383661222),(1414,1139547610493231288),(1417,140204444229785),(1422,3023205),(1424,15532644956004581548073),(1426,586854307718535750471763902618),(1427,855786745484386458),(1428,186923084062745),(1432,9372022455321329320094),(1433,2048694218993678615765227875123204),(1434,136903694680233),(1435,1148554809076883643),(1436,1445724206037213237),(1440,1080969476504428716),(1441,96718234826097957422948393),(1444,999914578816458919),(1446,1148547112294277310),(1448,140754603090127),(1450,16175161570),(1451,17114734818),(1456,1148557009375445182),(1459,122059884798102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475431,get4 s2475431 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475431 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a42a482250a15 0x217c2a8855310ba 0x1eea2f4c85b0b5e 0xf5413080df01b6) (w 0x111c1db88e31556 0x18342b9840b0022 0x8942a4854f11c2 0x16bc23c850b0356)) (q (w 0xc7c1d140db89d2 0x198c56f892304c3 0x1d5434c873f0402 0x1bd411d874b0ea2) (w 0x1e1c17880db10ba 0x291442c82190f72 0xd4c31884bb10b6 0x10d42f48a8b102e))) (q (q (w 0x20b428a82bd08c2 0x21942d7828510be 0x36e2f085e3002a 0x245415982250b9d) (w 0x4443a588410d32 0x2154237849b0bd6 0x10d431884bb01b6 0x8643dc8787057a)) (q (w 0x16bc1a98a4510b2 0x20b428a85e110ca 0x178c00a828510be 0x21541a382f881b7) (w 0xa6413e830f0666 0xf2432f85eb013a 0x1fac3c3846f0796 0x253424f893f0f72)))) (q (q (q (w 0x13e40bd875b0cce 0x158c52487610cca 0x178443288d510c6 0x178c42d828510be) (w 0x6140bf8841002a 0x1d8433284f913e2 0x145442d85631492 0x218c142885f105a)) (q (w 0x542f0886511aa 0x291442c81118bc6 0x36c42b85af06a6 0x178c00a85e110ca) (w 0x14544a686f481b7 0x178c00a828510be 0x9f636a83748403 0xe9409882f504e5))) (q (q (w 0x1fac26d84dd0906 0x291442c82190f72 0x178443285af06a6 0x20b411d82bd01b6) (w 0x54142885f0872 0x2b7c13e42738bc6 0x9f621c8aed00c6 0xe9427081150091)) (q (w 0x61413e815106be 0x1d2c4aa84f9160a 0x248c21d82730bd6 0x1b6c38187110e7a) (w 0x1fac3c385530402 0x291442c82190f72 0x8ec15e80db0a2a 0x17f4142885f105a))))) (q (q (q (q (w 0x16bc1a986310976 0x17842f1801510ca 0x4562f1801510b6 0x17ac240868b0e91) (w 0x153c1ef846f0936 0x217427481a5044a 0x192c31884bb022a 0xd4c52288590bce)) (q (w 0x14542f088650b5e 0x217c41682bd0736 0x18b42f18015050a 0xd4c2f088650b5e) (w 0xdca08ac5e3002a 0x4c4100c0630daa 0x1fac240848307c6 0x127c06d82190f72))) (q (q (w 0x45442b88d510c6 0x16bc1a98a4510b2 0x542f185e110ca 0x4dc21082008263) (w 0x694112854e826f 0x4c41ef885d09d2 0x1cfc34581370902 0x1fac52487630eb6)) (q (w 0x20b428a82190f72 0x127c142885f01b6 0x45442b88d510c6 0x16bc1a98a4510b2) (w 0x542f185e110ca 0x36c2b1885a81b7 0x45442b88d510c6 0x54432828510be)))) (q (q (q (w 0x287a06dc5e10bc6 0x16bc06d8115834e 0x178c00a85e110ca 0x19440da879481b7) (w 0x122c04582870046 0x160c2c4850b0bb2 0x248c2de83c902fe 0x154c4e989e109f2)) (q (w 0x178443281a510ba 0x8ec3dc87eb0f0e 0x1d4439f874b12aa 0xaf42f587530e2a) (w 0xa1442f851508de 0x205a098c5e3002a 0xf541ac84791516 0x10dc2c183c30c62))) (q (q (w 0x255449185bd09ee 0x70c01a86250e96 0x1cfc42d81310332 0x17ac3a886610476) (w 0x219406d846f057a 0x20b428a88570bc2 0x178c00a828510be 0x154c16c885c806b)) (q (w 0x5bc27680350aa2 0x20b442d81310362 0x36c142885f10ae 0x178c00a85e110ca) (w 0x13a42d18502806b 0x21742a9885a8263 0x1df209bc5230262 0x216c549874b12aa)))))) (q (q (q (q (q (w 0x280c0628817055a 0x20140d18717088e 0x4c442e828510be 0x3242c180350a46) (w 0x21942d687a109a6 0x542f180db0bc2 0x1e8426980c90916 0x36c2f088650b5a)) (q (w 0x122064c0150bc6 0x1b341d081fd014e 0x198c4f084f901aa 0x1d4c3aa895512a2) (w 0xab40ac8a930e96 0x3042fe82f1102e 0x192c1ac80b90fc2 0x18ac318850f08d6))) (q (q (w 0x189442d85d90916 0x4dc06485090a06 0xd4291813110ba 0x178443285e708de) (w 0x215c06d87eb0f0e 0x178c00a828510be 0x12942488858806b 0x176c13c40498932)) (q (w 0x284409681168193 0x217406485030b06 0x204c42085230262 0x274054817b0532) (w 0x253432f84f90bd6 0x1242ff87610cca 0x1fac3c388170632 0x158c287846d0f72)))) (q (q (q (w 0xd446a886310b6 0xa1442f85e110ca 0x1a04420404988ba 0x17ac054817b0532) (w 0x19944a6865f09f2 0x112425285ff0ec2 0x9c423588590bba 0x158c23c88170092)) (q (w 0x218c236885b0a1e 0x1784432803511aa 0x270a024c28510be 0x194446d88c303b6) (w 0x29c1f183e107ca 0x114c29b8535013e 0x1d843b186f70e5e 0x168c42e85551416))) (q (q (w 0x4b41c286310b06 0x1e1c40b80cf08e6 0xa1442f87b90fd6 0x11a4223803102c6) (w 0x111442c84a50892 0x2354431804908c6 0x4de2f08865006a 0x18c40d183590221)) (q (w 0x4dc0628a110a16 0x1124222803110b2 0x118c23485d9088e 0x178443280350092) (w 0x134426987a0806b 0x178443280db006a 0x1261ef875e806b 0xd206dc5a30c61))))) (q (q (q (q (w 0x1dda00ac0150bc6 0x14740ea403584a2 0x4d406b4111848e 0xc3206bc14f09c2) (w 0x16209ac1470282 0x5442741378686 0x76e00a88a882c7 0x9d2100c0151155)) (q (w 0x154c45242738586 0xe3c005427d913e 0x7a40bc4285871a 0x542f2886083d3) (w 0x225a159c201050f 0xafa13ec7b304fa 0x1ecc30042bd84ba 0x119c04a8a6885b3))) (q (q (w 0xc7e32185d285eb 0x12521a1c2c30efd 0x11340374353888a 0x133424783738896) (w 0x10d6127899486eb 0x21fa22ec8af1169 0x117622e88610536 0x1186004801512e1)) (q (w 0x1ba239c7e51085 0xe521dbc40d076e 0xbe4438440d80ea 0x137655c885289b7) (w 0x123a11bc5b1046d 0x9ea1dbc8e9076e 0x91418f450f867a 0xc7e3208a9c848b)))) (q (q (q (w 0x145643586a510f1 0x21b21a1c24f0685 0x4ac13d45cf9416 0x282c42545d38252) (w 0x20a22f0c9ff109a 0x178e42988830dde 0x1c7a2f4c63b12ad 0x94428745eb828e)) (q (w 0x18360f3854c8a1f 0x145430189b9144d 0x21b41b0887a8a2b 0x21cc1b088808c4b) (w 0x1a062f288628cbf 0xa5a344c4711049 0xd9c42a46d5835e 0x158c03446d790ce))) (q (q (w 0x21bc4ff884c80d3 0xa8415c88168dc3 0xae6176877e8543 0x62a373c08f0061) (w 0x47408c418b94a6 0x1bb625588728233 0xc237acab110e9 0x15542de46ff812a)) (q (w 0x5c438f82948e03 0x30e061871e8e2f 0x177424a8adb1439 0x9d417080b28e93) (w 0x12ac452474b84f6 0x1d4e32784f68ea3 0x2a3aac1af051d 0x156443d41e983d2))))))) (q (q (q (q (q (q (w 0x7bc186477790f2 0x1bc03582368efb 0x10cc285423780da 0x1df612e877c8f13) (w 0x291a180c3010a99 0x18e451247c584ba 0x1f962f2885c8fc3 0x20c23c4c1b10f11)) (q (w 0x1fb645982a70556 0x1fd6430836710fd 0x2f23fcc33d0609 0x10cc2d848018ec6) (w 0x20ae16d82749027 0xd2a418cb210ec1 0xcd4184434b8c82 0x21b60188468866b))) (q (q (w 0x143c12882050ff1 0x212c4d8887a8ff3 0x1f563ea86f490f7 0x112c0068107092d) (w 0xc2c11381f2915f 0x103c19e88b39292 0x15c3d548b5892e 0xfde1fb800c8f57)) (q (w 0x25c2460c2571221 0x103c25c48c98012 0x23a418384970256 0x22d447448d58212) (w 0x272a45ac2510212 0xe1c00548e184be 0xd0433548ed8712 0x1aae26686aa8683)))) (q (q (q (w 0x19f23fac7f51155 0x2fc018467d84ae 0x241e18b8906817f 0x382488cac90521) (w 0x15ac27b491b830e 0x814049492f8796 0x252633589588127 0xc1408181e700b1)) (q (w 0xc30c494b860e 0x252c4f48136929b 0x1f403f83a2826f 0x254601b81c49297) (w 0x255e1c483871191 0x15ea46ac25f11a9 0x10022bdc4f104ba 0xb2c4c8495980de))) (q (q (w 0x1f4273495d869a 0x257443049718102 0xd641b0836d10fe 0x257600780b286db) (w 0x25be247896f0925 0xc2a113c227060d 0x48c13b498984ba 0x7bc0bc41238242)) (q (w 0x170e2e1861482f3 0xc24c8c921150d 0x12ac28a49958182 0x265e255889e8a2b) (w 0x23524d0c40f092d 0xe3c03588d5889a 0x15420d896e935f 0x26e612183aa92df))))) (q (q (q (q (w 0x3a609e814701d1 0x173e2f085cf0dc1 0x2082206c0730819 0x10c420045e182b2) (w 0x10941ad814c8dc3 0xe14464414d862e 0x1ca439c49bf8706 0x123c08f84969397)) (q (w 0x274e14e884e823f 0x1932478c8f11191 0x1b9c3bf47538ea6 0x27fe20d858093f7) (w 0x2204428865f15d5 0x197e43988ad104e 0x13e23e6c7cd10e9 0x19043c14a03963a))) (q (q (w 0x282e54788288f07 0x2856048811b0165 0x286e3b386630eb9 0x18c250ec2c90be9) (w 0x2bb42734a27881a 0x291e17485fa9453 0x220c4298a0b1159 0x1a943d78ad09417)) (q (w 0x2104559881694a3 0x214c575888294a7 0x5442704a699052 0x1f403f83a494e7) (w 0x1966171865894f7 0x10d21fcc07507f1 0x98c22e44358586 0x1f5617887d488bb)))) (q (q (q (w 0x91236fc4ed0dbd 0x132447b42458aee 0x1b3623886cc91ef 0x1fe20f4c25d03d1) (w 0x94459247f980ae 0x267e02b899e9507 0x22ca1abc5af06ad 0xac424448b384a2)) (q (w 0x134c0dd850a8913 0x13a401289610c56 0xe441ab4a8b8b46 0x2a4e055845286af) (w 0x632346c0ab0d19 0x28c133826b055e 0x270c33988db0d3a 0x149423e8a2c831b))) (q (q (w 0x14962d0862c84cf 0x299234ec3830c72 0x19ba532c2e708fa 0x149c523466f8706) (w 0x18bc35589be948f 0x26fc2924a9d8c7a 0x18f454e86ab12ca 0x25963d589fe8a4b)) (q (w 0x1eac4ff83030a95 0x240c1b98375092e 0x13345a683fb0b52 0xff61fe88ae899b) (w 0x26ba4ffc47d0095 0x1df403884cf07fa 0x184a54ec38f020e 0x16f21a0c6110682)))))) (q (q (q (q (q (w 0x1ae42444aad846a 0x1382244c6f70d22 0xe3c317415582aa 0x60c0e24ab1899e) (w 0x60e33489c3006e 0x8d61b182350745 0x283a559cb2703e5 0x3438f87a11182)) (q (w 0x123418447a182e2 0x230626789ae891b 0x1d5a4d7c6811159 0x281c3014a0f8f5e) (w 0x1236246860c8c07 0x682306c1bb0525 0x154c51b41a1818e 0xf641dd83cc956b))) (q (q (w 0x2294010883c8777 0x20f644f88511102 0x1242244c4710911 0xc223f4c4970fd2) (w 0xb4c59a4ab983e6 0x21d437a8a68958b 0x2b1e170898294d3 0xf6c1ec84130885)) (q (w 0x13942dc83a29593 0x2122272c47102b2 0x17fc4d8887b0ab2 0x21e643d864d10f2) (w 0x119a2bfc57f1081 0x33438f40cf819e 0x2b362ac884a90f7 0xd0446f84b50ae9)))) (q (q (q (w 0x89c18543418c7e 0x21e62558878844f 0x31c16a860d1501 0x237e23b8b348c1b) (w 0x22bc0f9840f0669 0x1cc038810700d6 0x191429385f4866b 0xa7c4ed440f85ca)) (q (w 0xc6018846a915f 0x1e4c3e387fb0ce1 0x1f2c3ff86708f27 0x49c05b46718f2e) (w 0x424004809b044e 0x14c2c040b784be 0x2a4135412780aa 0x1e5e1bd862e8b03))) (q (q (w 0xff6038807307f9 0x41c46a877d00d5 0xa6c30147cb87fa 0x48609083b28fff) (w 0x924101820d0609 0x83612f89728407 0x140a124c4310a05 0x186246ac5070b8e)) (q (w 0x177c4a482ff0ae6 0x1864180849285ff 0x177409b857107ea 0x79c246413785fe) (w 0x273c33584b50be2 0x102c1eb42ff8966 0x23a424783b7005e 0x140c11685b08603))))) (q (q (q (q (w 0x1114572422d8a0e 0x1236320893c876f 0x16c2249c2510bbd 0x26845044571845e) (w 0x268621886de92e7 0x2382504c2e715cd 0x1eac25c81f30256 0xef402a8a5c8257)) (q (w 0x25cc47443bd94be 0x111415e49738212 0x20f641e8896857b 0x141244bc4c7076d) (w 0xc3252ec2250452 0x132c1db4ab39566 0x225e28f889711aa 0x2b4646a84330a05))) (q (q (w 0x2aca4d2c9a50015 0x2b56038806b04be 0x204c114820d00d9 0x2b6e112820c8453) (w 0x8a44d9850900da 0x6ec2b885088453 0x13ac1db84c70452 0x8a644b84e909da)) (q (w 0x297a2b8c3991565 0x147c1144a5f8cd6 0x13ac071848a8453 0x37c01e40e389da) (w 0x11dc1dd84670bf2 0x6ec56d448b8bb2 0x15c403a859d0a12 0x13b42ed80e30212)))) (q (q (q (w 0x8a428c889709d2 0x2954019890a81c7 0x2da2b8c4ed09d6 0x17cc2b884c708be) (w 0x38c32289130bea 0x146444b85d9076e 0x2a3c56540b78452 0x1c9c38586eb121e)) (q (w 0x13ac52a803300da 0xe1c16e403389da 0x131c30680330012 0xd0444b85db076e) (w 0x1b12019c0b70452 0x2dc01980e38c8a 0x2b52019c2290a32 0x13a401981070296))) (q (q (w 0xedc44b84eb09da 0x2de2d685028067 0x1054221422991aa 0x1bc180890507ae) (w 0x176427584e9005e 0xca017c0330452 0xbc00584ed016e 0xbe1c687fc8017)) (q (w 0xfec1f689e70255 0x23a400484970b5a 0xbc007844d0212 0x147c00540098066) (w 0x26019802f0012 0x22005c2e115cd 0x26ca004c0330992 0x18e43f086ab0b32)))))))) (q (q (q (q (q (q (q (w 0x2601980090a32 0x12441de87ab1571 0x2304559844b04a2 0xe3c267807100e6) (w 0x111415f40b7820e 0x18cc15e80b68257 0xe3c5588b3701b6 0x260198009099e)) (q (w 0x1dfa114c5a70a9d 0x92446a42bd947e 0xb7612a85de857f 0x24fa180c44307a5) (w 0x281c02843418a22 0x213419287fe80a3 0xc441cf43bd90be 0x25621e9c187073f))) (q (q (w 0xfde08583f71342 0x14220ac39113a9 0x18e453a4051864a 0x117e2d68a268887) (w 0x143c19d82050615 0x55c1d044cf84a2 0x1fa402a87808743 0x228a08fc11f0802)) (q (w 0x15644544571802a 0x32306c89d112a 0x1aa355c4eb118e 0x85a362c4eb09da) (w 0x71e12183ab038e 0x1d422f8acf07ed 0x15f410a42178992 0xfde54e88c8842b)))) (q (q (q (w 0x117e27584ed00d9 0x1bae4a680031339 0xb6629a88f905b1 0x2052385c2e314b5) (w 0x42a150c2a10fe2 0x20e2085c07307f6 0x2b4c3f147278a26 0xe3c31847818fce)) (q (w 0x1fc631e862a8fc3 0x85630a82150c21 0x38216ac2d515cd 0x1ffe1e485110046) (w 0x142a40ac23b12a1 0xc4c32948c189d6 0xa9e15388b0918f 0x47a017c4c9005d))) (q (q (w 0x16bc11582711182 0x47e22280750ffa 0x47a3fec0111251 0x692017c02f0992) (w 0xbc2d58a450456 0x47e26483b6805f 0xede3de8add1075 0xedc45187271125)) (q (w 0x29bc37c89e0876f 0x29e05384528df3 0x77c4ec89cb1201 0x16f2393c5530b12) (w 0x23c211cc2390aae 0x7ca2abc6351562 0x44c13047bd840a 0x1e5e31b879684c3))))) (q (q (q (q (w 0x18ba458c4ed0efd 0x1fc2478c6311402 0x79c2a547f18b32 0xdcc1ba89490c16) (w 0x4da1b9c3fb1206 0x1514106413785fe 0x41c3be813700d6 0x16a41b9862a826f)) (q (w 0x2d343e587a0841b 0x1f8217fc27f0716 0x23241fe838f026e 0x5bc0d84137841a) (w 0x18c409c862e841b 0xdce38f82708273 0xe3c142800d0061 0x4c3d583348063))) (q (q (w 0xdcc08387e90922 0x11144b9803111e2 0x1fa2018c4c9005e 0x2de08380b70026) (w 0x2d9a142c14704e1 0x11e42314335818a 0xfb44cc4373888a 0xdd60398445042e)) (q (w 0x7cc45a8a5f11c1 0x132403788e90f56 0x15b446c43fd805e 0x1a3c39585388a8b) (w 0x213c18486cd03b2 0x251441283df0c1e 0x3142c184970922 0xe3c47581071562)))) (q (q (q (w 0x2e43cb887f088a 0x1b344c8868e8613 0x19ac2678539909e 0x125c24883ed0932) (w 0xdcc412831911de 0x2e43cb887f088a 0x154c13883091192 0x4dc44e88951146)) (q (w 0x5401784c90aae 0x41c0848928826f 0x160c47d83df092e 0x1cbc22284c91432) (w 0x4dc454864d0ec6 0x2dc4644309802a 0x54222802f0992 0xff40078928816f))) (q (q (w 0x1cc22284190d56 0x22741848525016e 0xbc00a8137112a 0x151438340b78992) (w 0x240c08181090606 0xfec4798b4d099a 0xbc05b83f70b52 0x232205bc137002a)) (q (w 0x1fe429c41379476 0x2e40638825142a 0x125c13884990cd6 0x21fc09b8431091e) (w 0xe2c4f684450f2e 0x4dc17f8030826f 0x132401780b7002a 0xccc543884e8063)))))) (q (q (q (q (q (w 0x1cbc29b81d906aa 0x1d843b188250dee 0x9c44bd8555018e 0xc42cf88a30c96) (w 0x22a417f84ab113a 0x27b43178583026e 0xbc26480b70716 0x8d44b64031802a)) (q (w 0x1c5433180d509ce 0x1cc439981f50d22 0x1d7c24c866b0e5a 0x2e418c83df0922) (w 0x23dc23882a502b2 0x111419a882504e2 0x218409687d30f3e 0x160c44e8031112a))) (q (q (w 0x21fc5228b611146 0x2324142862f0c6e 0x2de00a84c9005e 0x232405b80cd04e1) (w 0xdd205bc015005e 0x2dc47e862b0c6e 0x36a05bc0310992 0x132406ac8c9050a)) (q (w 0x4de05b8015005e 0x2dc09b83fb11ed 0x23ec44a40b78062 0x228c4bd87630e5e) (w 0x227445488f10fe2 0x286c352413787be 0xc409b88f683eb 0xa145228583016e)))) (q (q (q (w 0x132401780151192 0xf443ff818a826f 0x10ec09980e10ea6 0x53c27384e10b6e) (w 0x124425c810f078a 0x25441281e103ba 0x11e429d85890116 0x1e7c44a875f1252)) (q (w 0x12ac43888070fa6 0x11b41388359083a 0x29141c083df08c6 0x1bdc332855511fa) (w 0x1c543b1872f0ec2 0x1fc4451897b0eca 0x23dc1f68073042e 0x132422281370062))) (q (q (w 0x5405b88a9113a 0x12e44b781f08267 0x234408581010f56 0x2d342d483fb11e6) (w 0xc406a844500e6 0x2dc099802f002a 0x174c3a5402f8992 0xbe08f802e8063)) (q (w 0xc5c04187af0c09 0xc4454b818c8107 0x27843ff84f6816f 0xa9441240d58aaa) (w 0xbc263822c8203 0x47e02784548217 0x2a5411a81fd1451 0x1afc331870f114e))))) (q (q (q (q (w 0x1bf4490863f0982 0x11c445685e31512 0x564547849b1652 0x220c41487db0f4a) (w 0xa6444785f310a6 0xb4c43282e905ca 0xcc534413385be 0xb9416982df0266)) (q (w 0x1904309413385d2 0x9040ea41378692 0x26e402c414f834e 0xf6c1ec8413068a) (w 0x51c0ad8a570162 0x148c171803b08f2 0x10b41dd85028317 0x53c0c5871f07b6))) (q (q (w 0x11e4171803b0a46 0x2c40ae8a568317 0x106c25b415d85c6 0x63c1218658831b) (w 0x148c1ed843f00b2 0xf320aec15d0076 0xb8c291814f001a 0x62c385815b0076)) (q (w 0x652006c47902ba 0xb8c08886590346 0x3601d800d048e 0x8440e3847901d1) (w 0x56c0068213040a 0x91c088865902e2 0x3601d82e3029e 0x2232074c2490801)))) (q (q (q (w 0x552088c4ab0936 0x158c580414f8942 0x28aa0aac1870a22 0x2b8442a415b8aca) (w 0x576420881710ae 0x215a0c5c6630bca 0x62c3b3418f8bca 0x65625f88588317)) (q (w 0x21520d3c0eb01b1 0x2194431881714a2 0xd9c43b41c790ae 0x156444341f190b2) (w 0x22b2108c885111a 0x298c43142178fa2 0x1bd43ea86d6845b 0xc140a18b308483))) (q (q (w 0x165456b42438616 0x1794456424989d2 0xa1625589ae84e3 0x63c3db85e5038d) (w 0x21940fa8828838f 0x21d20e3c1c71106 0x71c3e641f58bca 0x2b1c0048285135e)) (q (w 0x8b20e3c5191226 0x17fc24085510492 0x138438789370d32 0x17940ca885908e2) (w 0x2b1c3ee811102b2 0x1464489818f0a32 0x92621b89de831f 0xa163b2871509ce))))))) (q (q (q (q (q (q (w 0x124c2a481ef157d 0x154410b84e90b2a 0xa1435285ff10ea 0x220c414847102b2) (w 0x71c08889af031e 0x1464563803d1226 0x71e2f28858831f 0x63c142c4770d85)) (q (w 0x1dfc04782bc85ff 0x117c03789b2811f 0x2bea15ec4ed0d8a 0x29f4270430388ee) (w 0xc54463430982b2 0xd562748492868b 0xb240c786391445 0x63e2fe830305be))) (q (q (w 0xd9e3fb802f101d 0x2aac4d180c5153d 0x89c2a1828a86e7 0xcf428783dd0616) (w 0x2034283428b8bb6 0x257c16088b6867b 0xb2417f43758a42 0x6b404742ff8606)) (q (w 0xf162be818c8777 0x22b21e6c14911a9 0x10b41ed43d18956 0xb7c18143d99592) (w 0xf7628f89dc87b7 0x118438f81711215 0x255435b895a82e3 0xfde24d8a8887db)))) (q (q (q (w 0x29221a7c34f0c25 0x234c0b843fd8ac6 0x18ec33786870827 0x10765338ac88833) (w 0x94419f83371229 0x31408688b2866f 0x111c2ef890909de 0x1354436442d84a2)) (q (w 0x11ec216806f00d6 0x9dc05680b10012 0x5c2216c25105c2 0x1ae037806d00d6) (w 0x10b2036cb350125 0xcdc0b582050c66 0x2b413a80090162 0x94419f82e104ee))) (q (q (w 0x184c20d861480df 0xcdc102805900de 0x9dc00480b1015a 0x94419f82e104ea) (w 0x4a40b580e680df 0x73410480590062 0x184c30a841b04a2 0x4a4073442d867e)) (q (w 0x2444cf443f80a6 0x10fc3c280591506 0x185420d8251001e 0x10b220dc33f0c26) (w 0x39a20dc41b0012 0x5ac102843f0166 0xcfc01981cd0062 0x106c319806f04a2))))) (q (q (q (q (w 0x153c03a83fe8063 0x50c02a857d0732 0x90c19b801302da 0x24c0c889150616) (w 0x50e128833f0426 0x15040f781b10a09 0x15f418582270516 0x1d2c50a805500a6)) (q (w 0xb242f7814304f6 0x1bc128833f05be 0x21c31f86330c82 0x50e20d80090062) (w 0x1ac03685ed0f81 0x15f4185854103de 0x9d413b80b3142a 0xcfc01880870286))) (q (q (w 0x106c31f806f04a2 0x106c31980328063 0x14c25b86ea80db 0x94419f80e700ae) (w 0x2ce0368031001e 0x15c10484b7010d 0x39c27488b281cf 0x2cc50a80af0616)) (q (w 0x1b4007806f067e 0x94401884490bbe 0x1b603a83988063 0x2172037c39302e1) (w 0x5c2057c83705a6 0x1d6a059c4d309a2 0xcc42a740e78d16 0x5b60b481b08287)))) (q (q (q (w 0x5c20e6c2c71501 0x81626884d3022a 0x82644285111065 0x5c2145c4e91611) (w 0x17ea19bc59d0b36 0x140a1c9c2e708f6 0x91c0e743998a7e 0x161445141cf8a3a)) (q (w 0x10b632089348837 0x176c1298255046d 0x10fe24d8858846f 0x1186226844b00d5) (w 0x12e62d285a702e1 0x132644c84bf1109 0x6921ccc4e90731 0x50e27485a30286))) (q (q (w 0x5c2266c2130321 0x11bc344450f8f12 0x20a42c2882088df 0x119c1e684628a4b) (w 0x127c5838a48879b 0x14fe0f789888a73 0x582091c12302bd 0x24ca0afca4912d2)) (q (w 0x16b40b845418a56 0x18ac317822f071e 0x15162d580b28a87 0x18bc4ea84d302e1) (w 0xe340b8454b92c2 0x25842a58557871e 0x15b62be86128a97 0x237a2cec8cd1309)))))) (q (q (q (q (q (w 0x11dc099459f85be 0x223a099c52b11be 0xf6428145a78936 0x2c23b803d0916) (w 0x16cc1ecc1330a3e 0x1cc03a83968b6f 0x8ec28881be872f 0x28940a581708ba7)) (q (w 0x1aa2f1c62b0c5a 0xffa224c449088e 0x11142a4854f0822 0x142a2f6c5d9088e) (w 0x10c42a645fb8b4a 0x182e2ec86058a92 0x194a185c2510615 0x1b21e3c651078e))) (q (q (w 0xb04283406d80e6 0xb060d4851d130a 0x92a12fc25f00d5 0x88e1d783b30446) (w 0x92e129825500d5 0x184a046c0b90119 0x1eea12ac61114f2 0x15d42bb85cb0242)) (q (w 0x1cc49c41218692 0x1074564846308d2 0x15b61a8856c875f 0x63630a818d0c25) (w 0x140a2e5c4490e99 0x156441a433d867a 0xe140b8460f906e 0xcc42343858c5e)))) (q (q (q (w 0x1da430d8621097e 0x54010884f0e72 0x18fe288855313b2 0x78a326c61b0065) (w 0x1aa4560818502fe 0x24043af83e31186 0x154c4ec873b0e56 0xdac3da87e70a22)) (q (w 0x84421863f06d2 0x18fc32688468c7f 0x54010884f1086 0x1da425f86208c7f) (w 0x14444ec87390c9b 0x31417546518aa6 0x17e423480771422 0x2a9428f86470c46))) (q (q (w 0x10cc1e6465988ee 0xf3623b851f15ca 0x210442d876b1059 0x18b40a5862a8cd7) (w 0x5760ae88648cdf 0x179442b8a5310a9 0x26e04d806a8d13 0x1a22352c18707ed)) (q (w 0x28c412a46898482 0x211424042558c26 0x1aae1f189c88d53 0x210a361c24f0679) (w 0x1b1643488191652 0x201236bc6330a95 0x2ca442541a38346 0x4ca375c821110e))))) (q (q (q (q (w 0x33a2a0c5410c66 0xb4c23184670292 0x111c00888df08ee 0x8541e28254819f) (w 0x16a42d58170842b 0x11240f585ec878b 0x16a6543881a83d7 0x20a2073c0e70905)) (q (w 0x1d822d5c88f07ee 0x17b20aac8cb02aa 0x18cc545406d80da 0x1bd61c781708bdb) (w 0x16c4038845f057d 0xaf407440718862 0x147c038c0710f82 0x3a6142802f0822))) (q (q (w 0xd2c51882371485 0x13b407486190066 0x147c03883f100d6 0x4aa038c285005e) (w 0x1c401780330e92 0x1ac2258a0481d3 0xbc019874901d2 0x4741a940e980e2)) (q (w 0x1c4074857d0c32 0x105c4ef4071850a 0x24f430a803d069a 0x1862074c34b0c82) (w 0x11aa095c4111462 0x10042178491012a 0x1c422680110256 0x3a6074802f0066)))) (q (q (q (w 0x242c23b81c91591 0x131c28f83dd0916 0x26404a85df050a 0x11340748495091e) (w 0x147c245409580e2 0x1c404a844d05ba 0x42a038c0950b3e 0x147c2228ae50916)) (q (w 0x2664ff8095850a 0x4f4110407180e2 0xc02074c3b3075a 0x2b9423b8905098e) (w 0x12cc2908445019e 0x2540388099050a 0x176c12986c280e3 0x26617288de812b))) (q (q (w 0xbc085c6471549 0x237a04cc09900e2 0x62c28a412b85a6 0x4ac0388a0b0cbe) (w 0x103c01780330b3e 0xf3428140338132 0x62e4ff80328133 0x88623e8b291045)) (q (w 0x2cd211bc52b0261 0x29243b086f70442 0x14ea110c02f1112 0x224c34d818103ee) (w 0xd8c11e86ab0d62 0x8c41d281fd06ca 0xc943ae80b5014a 0x21f442f83bd02b2))))))))) (q (q (q (q (q (q (q (q (w 0xba417282d31046 0x8dc44d82210532 0x1d9c35c872f0cc6 0x127c52487610ec6) (w 0x6cc131802f1112 0x29640187cf0f36 0x2620c0c59f1099 0x7de24586930892)) (q (w 0x179442f82218a3e 0x17fa118c0151146 0x228c31988a50ea2 0x2940c04237802a) (w 0x228a052c0151146 0xeba0c0c01507ba 0xb2402385ef05c2 0x228c23b884d0302))) (q (q (w 0x1de44494181802a 0x29441c8181064a 0x229443e87610d72 0x228c319863b046e) (w 0x544518aa5002a 0x8c4562885e814b 0x60600a88a30bca 0x4c4552863304f9)) (q (w 0x54451851f014a 0x26c44b58778814b 0x8de24f8231864a 0x29445384770301) (w 0x60600a80a59146 0x196211ec14b11a9 0x147c55285030c66 0x1e603c89b084a7)))) (q (q (q (w 0x295215ec95304c9 0x2aac04c80c18182 0x61c03c40998a3e 0x16b40e5871680f3) (w 0x72e1c0862d09fe 0x1e215fc3510f75 0x1d640a140798546 0x97412f414389d2)) (q (w 0xb762d28ac884bf 0x209a180c35b13c9 0x16a21a5c88102b2 0x126c539435192d2) (w 0xa94054805086a7 0x134c26881ea80a3 0x4320f5c46908ce 0x44086400f801e))) (q (q (w 0x22e045806a8023 0x1aa086c25b00d5 0x42403540918122 0x2b6056806a8213) (w 0x1aa065c0cb00d5 0x3fc0354105820a 0x3fe12c810c80d7 0x732086c78300e1)) (q (w 0xf6c17f41cd849e 0xbfe0828ad484b7 0x1ff20d0c2590341 0x168c0a14363888e) (w 0xd9612589fa8287 0x1c9a1b6c28506d9 0x161432843818a22 0xb6629682d8877b))))) (q (q (q (q (w 0x1b9a0d3c1a708a5 0x248a1e6c4eb09da 0x44c130867b02b6 0x44e288823b139a) (w 0x27f20adc0a304d1 0x25d41d743db898a 0x11dc48f803d0a3e 0x6a43cc829687bb)) (q (w 0x105e23988ae87e3 0x21a403884e9112d 0x111e24d86ed0863 0x17fa0fac63303e9) (w 0x2a3c421444b9062 0x11361428873031e 0x38c207841710a9 0x210c54386fd0d7e))) (q (q (w 0x146422688671226 0x105e223847d1032 0x11364f5844d10cd 0x105c28c89d110a9) (w 0x1e4025882e88bf 0x105c1428873088e 0x206422f886b10ce 0x210a03cc9eb089a)) (q (w 0xa144398079031e 0x105e173898280f3 0x219c0aa89ff105d 0x1e4437886b082e) (w 0x11ec0fa85f2889b 0x210a226c44d10e6 0x17d2226c44d158e 0x11c34441f583ea)))) (q (q (q (w 0x2a9431983af10ea 0xa9413f807908ee 0x7d4226881910ce 0x1441ee8842808f) (w 0x206403c84470f1a 0x1134433804710e6 0xf41728b34808f 0x1e4028c477075e)) (q (w 0x147c023844d04fe 0x2ba401e82dc808f 0x7d628f82d508ee 0xa9628f89f712f1) (w 0x11cc36280a91249 0xa6416482d31086 0x215416a881908fe 0x147c164c9dd008e))) (q (q (w 0x11dc15242dd8862 0xb7403c804710aa 0xb244344047805e 0x25a023c51f008e) (w 0x25e26f84e1080e 0x4637f81410021 0x460088141001d 0x5d631e859902e9)) (q (w 0xb2628d84410b99 0x207a16ec0150c19 0x2122203c8210ab2 0x93c4884431959a) (w 0xdf41bf8170888f 0x9f418182dc86fb 0x15643c9427d8532 0xcdc2e8437f8ac2)))))) (q (q (q (q (q (w 0x176445d8448889b 0x3140608ad088bf 0x30622f846708c6 0x32a239c45f08cd) (w 0x85a24ac3370f82 0x134e31c84d18bca 0x101a27fc0a9034d 0x11dc30180a90096)) (q (w 0x8b2025c49f063a 0x11ec16a8a4709a6 0x101a23dc7b30bfa 0x12e23d804b0562) (w 0x11ee2fe802f0422 0x11ec3bb8599122d 0x1ecc31c85270aa2 0x84425f8aee88f7))) (q (q (w 0x11b421b80330956 0x191400383930bae 0x1ecc2938551048e 0x1e2fe847b042e) (w 0x1ddc025818b0421 0x101a003c5fd000e 0x17941168a8f05aa 0xce2fe802f042e)) (q (w 0x120425d81f90991 0x1fec2af80b707ca 0x1ae434588910f8e 0x740ff818702fa) (w 0x246415e87610eb6 0x1ecc0198211093e 0x1c13e860f063a 0x19141c940078bfa)))) (q (q (q (w 0xc7457940338f66 0xcc20385fd04fa 0x1ecc28c80070eee 0x5c419b8114800f) (w 0x1e6451c8985028e 0xb72019c1a9136a 0x1a4c224846708ee 0x12e2fe87b30a36)) (q (w 0x1a4c02580cd0929 0x2302025c7b30a36 0x2de36f80cb051a 0x10c448983010eed) (w 0x1464025822d000e 0x1ecc2fe80150c1a 0x10ac2f141478532 0x101a0bec6390a86))) (q (q (w 0x10c42218987028e 0x17340be8079000e 0x154401786390422 0x17f400a860d0a32) (w 0x12c11684d10f66 0x166426840078bfa 0x12c11687b3000e 0x2d4420940078bfa)) (q (w 0x1bd4317404b8d3a 0x51e27580ca80f3 0x17aa0bec5630849 0x1b42bd418b845e) (w 0x1b6249844903de 0x2ca0fcc009008d 0x7fe315862d071a 0x147c28185d90131))))) (q (q (q (q (w 0x8b62558a88842f 0x221a13ec5231255 0x2a8a146c8890b0a 0x137441b85250d4a) (w 0x10b449e829905ce 0x186c28f8641161a 0xaf6038828d0b0a 0x20da057c5e5015d)) (q (w 0x1f94312837513c6 0x1c6426e86630062 0x126c23884e10dde 0x186c29285e1097e) (w 0xa3415e8aa10b0a 0xb543f2428d80e2 0xa361468585057b 0x147c0d980af0be9))) (q (q (w 0xa341cd86470b0a 0x55455140af8c36 0x2bc41b828d113e 0x28743f240af8b0a) (w 0xe6c32380af09ba 0x1614146861b0a3e 0x2a8416d89dc815f 0x221a057c51f015e)) (q (w 0x2160af808503f2 0x2a441b82b5000e 0x149423880af09ba 0x1614146889f0c36) (w 0xcac2b4867083f3 0xa7c3018085065a 0xf6c0fc812b10ba 0x16344cb84710152)))) (q (q (q (w 0x2bc26e85250b16 0x1614146889f0c36 0x1bac00485ce810b 0x1bdc49b889f132e) (w 0x2bc04287110e1e 0x161415e8585051a 0x122c28140858302 0x7e6076809a815f)) (q (w 0x2ba146c583042d 0x21428f85830a82 0x107457240858216 0xa3428f803d08ee) (w 0xa361028ae4815f 0x2160428583015e 0x160c04285d915d1 0x140c46f848a810b))) (q (q (w 0xaf628f8583015f 0xb9c28f82cf00a1 0x22b2042c085057a 0x229c4bd802f00e2) (w 0x25ec45642bd9142 0x2a1c41442dd914e 0x1c8c4418721063e 0x16dc4298b050042)) (q (w 0x21444c8133107e 0xb742d388a1114e 0x226215ec8a1057a 0x214c099883f160a) (w 0xaf43b0866507b2 0x5c215ec8a71142 0xb761828389070e 0xc06142818f1159))))))) (q (q (q (q (q (q (w 0xf72195c241073d 0x2a62180c00b0602 0x214c44c88ad0ac6 0xcb6453883f0602) (w 0x61c196810d0b55 0x214c41482b51132 0x22b2196c83f0602 0xad41968285045a)) (q (w 0xc0442981871052 0x112a116c83f1132 0x22b41e885110ac6 0x8b4532831f114e) (w 0x20fc44c830110a6 0x29ac3be8046845b 0x11a435b823d028a 0x171c2e980c50d42))) (q (q (w 0xcf42d285ab0332 0x7d428188970a0e 0x147c44c818708ee 0x20fc1168883055e) (w 0x13a4453830110a6 0x13a45aa4145857a 0x22b41e8823083eb 0x8b44418145050a)) (q (w 0x20fc44c830110a6 0x8b62b6818c828b 0x8c62b588bf125d 0x30e3aa80c30521) (w 0x1b443368815065d 0x184211ec6770ce6 0x13041a942bd8b86 0xc7e12782728603)))) (q (q (q (w 0xcb621c84bd09bd 0x2aba197c04d02e1 0x24dc09f433d8892 0xd4e28e8916827f) (w 0x222a1bac5630ff5 0x1e7c4624393802a 0x32c04d439f8fa6 0xb2c0d481ce87a3)) (q (w 0x4cc0a241cf8566 0x13820a2c2010267 0x13d422a420188b6 0x101e2f2880e87b3) (w 0x104e00a851f100d 0x201a20ec1d10fd5 0x39439d4425802a 0x10c616a87de81cb))) (q (q (w 0x112e14e82b50fd6 0x10d40c6812911b9 0x4de1a481370c82 0x4dc3f982bb0861) (w 0x1fac12785df088a 0x10c61428424826f 0x19658180650385 0x1fdc3f386a50fbd)) (q (w 0x434216829905ce 0x160c281410d961a 0x1e04351873d1606 0x200c28884e90366) (w 0x252a216c4130862 0x12fc1b084e315ea 0x184c24c86330266 0x1fbc03e80810c32))))) (q (q (q (q (w 0xd6c20e445b8062 0x2a9c1d1817b083b 0x1cf43a286a30cc6 0x20422d85510b8a) (w 0xc43f7807f00fa 0x1a8c39f806488b7 0x1fc03d86db0dba 0xd9a032c41309d2)) (q (w 0x29ec1b0830f08b6 0xc43f780650746 0x144403f807d085a 0x4343f984311006) (w 0x1962098015100e 0xabc15181370fcd 0x201c08687f300ca 0x1fec20984e9002a))) (q (q (w 0x436590873c80cb 0x1fcc4038a650fbd 0x6f415782b7056a 0x4de0c3807f00f6) (w 0x13a41e783990a91 0x1fda0dec4130b2a 0x5440380091232 0x66409b86a1126e)) (q (w 0x194405830f0516 0x104c14583310826 0xfc0208793040e 0x17c02e805b0086) (w 0x29ea103c1bd0fce 0x10b633086dd055e 0x19144a181190021 0x544038009059e)))) (q (q (q (w 0x4fc3f783770cfa 0xa2c0cc81370d42 0x466032880b0826 0x4643f983250859) (w 0x6640b781b1026e 0x13a40d9828b14ba 0x1f9c032880b0826 0x4663fd8207037a)) (q (w 0x1e4c28885630219 0x16c02e805f007e 0x46440180410086 0x1714032880b0fce) (w 0x200c3c985630a22 0xfc04080410232 0x17c02e805b0086 0x436032880b00fe))) (q (q (w 0x200c08cc5110ff5 0x202c086818f026f 0x243fb41bd80ca 0x24dc0be83fd0fde) (w 0x1e4c2b185c50e76 0x1040c78803037a 0x16c021803f0102 0x202c03f805f00ba)) (q (w 0x10943f98065021a 0xb3e28987fa840f 0x6f616781bd100d 0xb3e23684ab12e1) (w 0x1c4c39f83750b89 0x63c2fc8803059e 0x109403f808105b6 0x202c0868207037a)))))) (q (q (q (q (q (w 0x1fca032c41300ca 0x436187834914f6 0x6f600a800b100d 0x1704103c5530ff5) (w 0x1e4a1bac07f0102 0xc3c1a4880b13ae 0xa6415d82750fe6 0x1cec348893701b2)) (q (w 0x19c403d807d0e7a 0x17401f805b00ca 0x274020805f0086 0xdd206cc1bd0fbe) (w 0x16c33885b3010a 0x17c021805d007e 0x63c40543758082 0xdd4209c803050a))) (q (q (w 0x54403806501b2 0x10b61a4882a81b3 0x198c4a5810d0839 0x1fcc1ba82bb0e8a) (w 0xc421688030fde 0x544038065050a 0xa0408c81c28063 0x252c18781d10fd6)) (q (w 0x1fcc15d80d314f6 0x1a4403f807b00fa 0x1d14331873d0d46 0x202c0c7880306ea) (w 0xb6c4bf40d380ca 0x364236803101a6 0x201c04e81bd0fbe 0xdd440140d3802a)))) (q (q (q (w 0x1b74405873f031e 0x1fcc3ef8a7b0062 0xa6416d82e1061e 0x201c069827904f6) (w 0xdfa018c065002a 0x17402d8043007e 0x29fc53d40d380be 0x1fea06cc325055e)) (q (w 0x43639e8665160a 0x20440180850b82 0xfc02d867100fe 0x10402f804300ba) (w 0x3643f989eb00ca 0xfc02d867101a6 0x10402f804300ba 0x46603280310fce))) (q (q (w 0x16c338810d06e9 0x17c021805d007e 0x19401887e70082 0x46440582851006) (w 0x2b4c4b18b048063 0x10c01f80410f26 0x200c02f805d00b6 0xc60188424821b)) (q (w 0x243c3ef82a90fd5 0x64c3bf8365015a 0x66428384ed09d6 0x6cc03f807b0382) (w 0x46614c803102f6 0x64e28883031005 0x17c01f87930232 0x104021805b00ba))))) (q (q (q (q (w 0xa640c941198532 0x1fdc25f880e8327 0x38440580710c66 0x255438a8a710326) (w 0x11b408c86a10d4e 0x19433885f50bf2 0xfc3c9803102f6 0x10c02d805d00be)) (q (w 0x16fa038c2990082 0x200c04285531406 0x204038850d0a32 0x1e4c018817b00fe) (w 0xfc02d80650ce2 0x10402f804300ba 0x2142a985be80e3 0x38440582851006))) (q (q (w 0x1a8435189550e7a 0x19c403f8081154e 0x10c02e803f00b6 0x1f9a08cc04100be) (w 0x19140c787f301b2 0xdfc51182851016 0x144440182851016 0x5ec33880710232)) (q (w 0x17c01f87930062 0x104021805b00ba 0x1faa018c42500ca 0xadc15587e7049e) (w 0x1c4225880680e3 0xa6457341198062 0x1c60188071100e 0x1fac03882a90fbd)))) (q (q (q (w 0xc408c87e7049e 0x46628f893480e3 0x1f7c3a2866313c5 0x1fbc12787eb06b6) (w 0x2520c9c03104a2 0x81c0c985bf0a1a 0x16cc04281190fe6 0x19c40d9807f0102)) (q (w 0x17401f805b00ca 0xc4020805f0086 0x203a04ac4250826 0x64c3f985e50c76) (w 0x200c04285550b82 0x1fc0408425031e 0xfc02d80650ce2 0x10402f804300ba))) (q (q (w 0x254018824f0fd6 0x109431984068233 0x1fac04a81191016 0x2560de8031049e) (w 0x1c3a08cc9eb026d 0x97c16787ef027e 0x38c322894f0e82 0x6cc142880b0a32)) (q (w 0x43404a87e70062 0x16c03286710232 0x17c021805d007e 0x2543f380710082) (w 0x843fd4031884a 0x17401f805b0ce2 0x1f9c020805f0086 0x200c01887f3012a)))))))) (q (q (q (q (q (q (q (w 0x544038065010a 0x202c06980d880e3 0x544038071050a 0x2543f380310fe6) (w 0xfc02080650ce2 0x17c02e805b0086 0x1961928a7a8063 0x1f424d847109fd)) (q (w 0xd24139407180f6 0x1ac02c407b849e 0xc43d187e280d7 0x1f64078015100e) (w 0x1c544b8846d1669 0x19c42aa85c10e86 0x20402085830b46 0x17402d8043007e))) (q (q (w 0xc43f1807f00be 0x14840578015100e 0x203c24f80310fc6 0x200c1b38015100e) (w 0x1f9c59c8064807f 0xc43f1829905be 0xfa020c015100e 0xd9c24f80410886)) (q (w 0x1fcc4078015100e 0xa64038403f80fa 0x1dec2fa87df0fce 0xfc40586330bee) (w 0x201c290880f06ce 0xfe01887e3002a 0x201c16985e50fd5 0xfc01887e3002a)))) (q (q (q (w 0x5446f8806807f 0xc601f80310fc6 0xfe44482851115 0x41407e83f300b1) (w 0x36a020c1ef03ce 0x9da021c38f1022 0xb144af8507079a 0x1f4a02dc24f0352)) (q (w 0xb440d0405d802a 0x2b142f287b880bf 0x160c10b87ac80cb 0x1cfc1df89d90576) (w 0x29243b087630d46 0xe6c323802f0f86 0x158c2d9802b0052 0xa63e385110fae))) (q (q (w 0x147c50482a500a1 0xa43df863b0057 0x284414640298b66 0x33c17284d90c8e) (w 0x30422f847311fe 0xa43d8852113ba 0x9243ec40298b66 0xb5456287ad007a)) (q (w 0x17943b287b90e2a 0x1c624f84bf1362 0x13ac27680cb05d5 0x277444b809908ce) (w 0x1f0c22285190366 0x1efc0c787b500e2 0x1c631c87db0c8a 0x1f6c03880650f61))))) (q (q (q (q (w 0x1f5c01487cf0c72 0x2b140fb402988ee 0x11dc28f85e50f72 0x2a9401486330fb6) (w 0x11e4060402980ba 0xcdc281405d8a46 0x1a4c0a34065936e 0x148c16589ef0b3a)) (q (w 0xecc107822280e3 0x1f61a48223069e 0x1d0423384ed1329 0x2ca03fc47906e6) (w 0x13b426c40818356 0x18dc116409589d6 0x17fa057c02f0692 0xc44d64007800e))) (q (q (w 0xc44e140c18052 0x34e0188652819f 0x19da022c0310089 0xc403140d98062) (w 0xa433d40638052 0xc433f40e38062 0xc446140fd8052 0xa446d41058052)) (q (w 0x4660148654821b 0x195a000c0290001 0xa457641378052 0xc40148a76827f) (w 0xc401484588327 0x6f601884a88343 0x13a0dac0290369 0x8a027c0290062)))) (q (q (q (w 0x284a011c0290062 0x19d20e0c0290062 0x45a0e1c0290062 0x1b3a08bc0310052) (w 0xd1a0e8c0290062 0x1e2a103c0290062 0x1222107c0290062 0xc40c142178062)) (q (w 0xa401880d48307 0x88e014826081ab 0x47e0188029023d 0x8b601480311665) (w 0x92601880290b25 0x97e0188029078d 0x44a130c0310689 0x1aaa089c0310052))) (q (q (w 0x25a139c0310052 0x8f2014c0290062 0xc41cf40978062 0x8f607180ce8063) (w 0xe82086c10d019d 0x274c43042798646 0x2272140ca6d1076 0xe24559428d8836)) (q (w 0xa32152c25702e2 0xe44037428d810a 0xaa627583c080df 0xaae27485a50a9d) (w 0xade0ef81dd04e5 0x53e56f8ae3029d 0xdec4df842f0285 0xa22012ca17004a)))))) (q (q (q (q (q (w 0x1b1c444428984a2 0x26c443b42cf910a 0x1bdc3b082cf081e 0x4fa167c0a908a6) (w 0x7c411a84e704f2 0xf6c169815910b2 0xfc3c7854111be 0x9b443b82b10bce)) (q (w 0x248435f86630e1e 0x21dc15889bb0dfa 0xb3c44680a9110a 0x7c41728b0c83e3) (w 0x11c429582cf111a 0x7c42cf884683e3 0x7c44ff881c83e3 0x18cc2f2813283e3))) (q (q (w 0x7c608881f084db 0x9e60f8861b0a81 0x72426a8433143d 0x117c1d784630292) (w 0xa1423b88df08e6 0x9e40f889ff0a42 0x72611081498256 0x248a0f8c28507b9)) (q (w 0x4940c642798446 0xb6c1a4807d1012 0x71a03ec2850c82 0x412092c1330392) (w 0x63c42341c78b16 0x158c11d8a9a8393 0xfc088865a859f 0x207422182990bce)))) (q (q (q (w 0x494419888504ce 0x7240a482091112 0x824444803f111a 0x223201fc1490bce) (w 0x12a0e4c285031e 0x12025c1250c72 0x1615781870956 0x178c21585190ba9)) (q (w 0x26040028047144a 0x223409286390b2e 0x12c43b8885050a 0x52441981c9108e) (w 0x1410880dc800b 0x724423804b10ee 0x20cc4428285111a 0x2002002c03f0292))) (q (q (w 0x5244198b0511ce 0x221c44488850ac6 0x6e406b404b800a 0x384380881d036e) (w 0x1a4439f871508fa 0x1d843b187650cca 0x11b408880bd022e 0x524419878f0bd2)) (q (w 0x158c09285fd007e 0x2144438889110a 0x12e0258847000a 0x12c43b80e513b1) (w 0xfc0a48833010a 0x1444488850ac6 0x35e50786008097 0x21dc0aa800b108d))))) (q (q (q (q (w 0x222444281491066 0x87c0da40dd800a 0x54c57c832701a6 0x35e15d82fd01ae) (w 0x10ec06b80dd1039 0x1c5433189d91246 0x1d8c3b287670e7e 0xfc3c78111017a)) (q (w 0x8ec44285630bfa 0x22240a4883310ee 0x4940258419000a 0x1f603e80ae8097) (w 0x2c3442c84150395 0x160414c829d103a 0x1afc0c3863304ca 0x20cc4438b050e4a))) (q (q (w 0x12c446807d108e 0x144448149024a 0x15f40c6407d910a 0x1403e830f0c26) (w 0x494025888d0c66 0x251a03ec1250832 0x2be58086db0e7a 0x49402585ed1119)) (q (w 0x1d5c369881c81af 0x15b4331818d061e 0x842de88470e8a 0x35c44380850aa6) (w 0x18cc03e88770476 0x14444804b111a 0x5244198125007e 0xfe1c98005910a)))) (q (q (q (w 0x12e0e9820b03a9 0x1f605180ab0219 0x38a051c11d0021 0xb4c3348863046a) (w 0x1bf446f80390cc6 0x2ca425e84c1034e 0x44423886ef0152 0xac40d9802f000a)) (q (w 0x216042883c8073 0xe406bc48b04a5 0x18e4452851f10a2 0x18ec1a588271102) (w 0x2a9431c83dd154a 0x376112820c8073 0x147c4ff81310109 0x2c552863b0c72))) (q (q (w 0x218c13880398072 0x3960e880ce810b 0xe445682210d01 0xe456280848073) (w 0xac085403988ee 0xf840ee810c8057 0x11dc015408587ca 0x98c2f2857e8217)) (q (w 0x1dec12d86468223 0x14ac09985fd07ce 0x49417289dc824b 0xd4443c41258a56) (w 0xac0fa8111081e 0x4cc25585fd00ba 0x44623b812504c6 0x20b442d823710ad))))))) (q (q (q (q (w 0x96c00285e51082 0x11dc245802b112e 0x147c08881330bfa 0x11dc4f5802a800b) (w 0x4ac002c5fd000a 0x42e2fe810a8057 0x1d32088c7690c41 0x14640fb412589d2)) (q (w 0x1601580050216 0x11aa015c02309f1 0x2de36f8449016e 0x26f4085c44908d5) (w 0x1be2d6807700de 0x1be03780b70c61 0xd5c0594077800a 0x1de0028077016f))) (q (q (w 0x28b4589805d01ad 0x14005851f08fa 0x11dc31c83ae8017 0x2c01e851f154a) (w 0x812005c00500ee 0x11dc22f84630c46 0x2c03bc521154a 0x2cc03c4005800a)) (q (w 0x1972005ca2516a2 0x22c203cc41f0846 0x2b627684eb015a 0x6600c801d0389) (w 0x174c42e81991551 0x147c473885b160a 0x217c35d866110ae 0xf4c42d401d850a)))) (q (q (w 0x35e00488550482 0x217c42e828d0041 0xa6401780d68043 0x20b411d82e11082) (w 0x218c142885f05d2 0x35e1738857000a 0x215c420832b10a9 0xa6400e88628263)) (w 0x20b417382e11082 0xec00505d2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1842008533760098308),(1,139101912670389),(2,2039933),(3,208922913775708),(4,16711901371),(5,140754603090107),(6,8892375591904204890265),(7,981874339568910491),(8,119857237680279),(10,121),(11,106115422937257),(12,10920940896786848227333),(14,93398706877044807992524836),(16,39881586408043292800318076995198427177),(17,30528181147628708391256082),(18,9445881519999483912312),(19,1148522370866495654),(20,58488242829943632366324622535810187268),(21,7220805245384278207657705856008210),(22,21878071362),(23,2089179),(24,614054530138126393590352691218),(25,132503500677289),(26,1139513522209980564),(27,17716936713),(28,16913473660),(30,11275534473),(31,1785946),(32,8670884048183659585691),(33,9408897926870947217567),(34,1842014031989407748),(35,16711630906),(36,13356357002219861401701),(37,8560118007651766681736),(38,129758144192687),(39,3726553080403159384082),(40,9187559540174227947672),(44,13691617436),(45,1044938479925371049),(46,1384601),(47,100616656674969),(49,222656339492894),(50,72846340938951239948189849),(51,819753550150434983),(52,14020088508101865988149),(53,7527145383217088184475),(54,628945479714227883809592230069),(55,17114579127),(56,12953510057),(59,17114800297),(60,37783101313563760603553867),(61,1139516820879220900),(62,22972025781610655768551428),(63,8892375594102489940121),(64,140203706278051),(65,309519165960660268824035516457),(66,2170443155347414701820859834843140),(67,1139540462862295221),(68,100617462005913),(69,13020446739),(70,1878084059486388243),(71,55617266225360728415731863),(72,106663500800149),(73,11476992165),(74,15235014807),(75,221504824038595987367743570783335208188512678881460228),(76,16711827609),(77,63475763668198435427893396),(81,119859452272791),(82,16107110512),(83,1531274456746663961),(86,8375650571313321672857),(87,348491515161586342476866651955807448858660),(89,17114587310),(90,11363487116369903132708),(91,17114587319),(94,25502392428),(95,873798943896707223),(96,856686849419560108615469981700),(97,7600914343464887795865),(100,1022418282630906004),(101,106664910143639),(103,1747438439814627332),(105,1769956437951479812),(106,7220847338065918491768883603800082),(107,9187464938742791479350),(108,1823999633479925764),(109,140203504943294),(110,100067035119783),(112,13134644789265474297892),(113,213860246470686),(114,314470321617926425320769159172),(115,1715923141249425434),(116,77379406785514941327999128),(117,2793753),(126,217708537167902),(127,13020618931),(128,9150269673678358126647),(130,215509513912350),(132,986394983572717723),(133,14899495062),(134,22972025741072761161400324),(136,1860056472475123774),(137,33618105931666944952287266946092745903124066410500),(138,15973343401),(139,309519166034514820556579389444),(140,1787965338231652356),(143,841829755337869524414041849874),(144,5192923329041231468866769788510376),(145,6789217068525009748120),(146,129206710657207),(147,138554573168797),(149,16711606441),(152,5152207464524375911309972867514404),(153,17047691390),(154,842270998262964375),(155,1823994135250616324),(156,77078319276467674605420734),(159,34155142983842989261160452),(161,140203504779450),(162,2080894),(163,124806852001943),(166,4612172442925231693850),(167,3468397761805957701657),(170,4612194980714980483113),(173,1387139475112755219),(174,792358399016576398790831046710),(175,563009333156839444),(176,1531292598890332180),(177,16644472884),(179,1878024136908111907),(182,819750800968704165),(184,13825851550),(186,140203907358907),(188,71032730672951778725888163),(190,14020088508101866037307),(192,1966192),(193,528167417006699319775116979159579077312516),(197,131405465510039),(199,136905372377213),(200,94569275629730),(201,314460346836157933512206548996),(202,981884782848499766),(203,98967590600869),(207,1324087980348203042),(208,56494238562129916082132662044883845124),(209,15167987875),(210,17114685606),(213,15973343395),(216,819750800968704162),(221,113262516822174),(222,216060276342788),(224,8376907545761727824966402764660740),(225,8783256402224077411097484051267588),(227,14462819373070820950046),(230,104465887043737),(231,9372063014656144646308),(237,16913465468),(244,68311909709049317496742046),(245,1148548762635534486),(248,139104932503704),(250,1974507),(251,136904768413864),(252,63475763668198435159441435),(254,11806208971939237896224),(255,140754603065531),(256,106397868842558641899405344),(257,58035449946521208748359848),(258,140203706278057),(259,225328059175747842285173432324),(263,279798025736176287515788148740),(266,633901773527696443596695093428),(267,127243169049505725489029124),(273,53171411944247781251359023818839785476),(275,846779546229661850),(276,1058470170803429546),(278,30527922794128635760623620),(280,563007134804705357),(281,111225861386504544165683241),(282,96718234826095758131191840),(284,111225344864161332294328365),(286,23576857594774246886965252),(287,11216124835161333678124),(289,628945780359091657592909742250),(290,9335137999663073337517),(292,4649079464412796272670),(293,13020602547),(294,732891939054790170753278222374),(298,77380587570806935927603380),(303,973051398801103024706472263684),(304,14499483151245609754628),(310,141304224751671),(313,264946674236686412472698241028),(316,33618105931668108554126228442424936231732953554948),(318,828762948562657416),(320,1116992775226982457),(322,16980582641),(323,16644489343),(324,869299194237984938),(325,132506923630758),(326,1080992561953177711),(336,819754098429468729),(338,70729761348287922366070938),(339,819747499278868537),(340,115462278512835),(341,129206509453482),(342,864791194214801465),(345,17047683254),(347,264946674236744958718098243588),(348,5030513005693503166717893411012756),(350,1153060608600146107),(351,76471347307690522244784276),(352,1085468677548425385),(356,1153054011731837135),(359,309519165702284252952962465833),(362,16711606425),(364,72540161358351517690183740),(366,7600905337914900496554),(378,1071975472664199323),(382,1585318752055468057),(383,8633950029289935356063),(384,1585317102519590943),(388,3468402265406189346841),(389,846779546430947482),(396,100065961246871),(399,869298094457921700),(406,12987016785233059709007),(407,1062978718501658782),(408,102266125508775),(410,122059884847257),(411,16175194270),(414,12282249369),(416,4612194980716792545321),(417,7121267470700773654676),(422,139101912703165),(425,9445818464107209695401),(426,129206710657205),(430,9334921800491271078058),(433,122058878402718),(438,626470505186066960744297521211),(446,113262651236535),(448,34156102462244348481626153),(450,9445881505703886594222),(459,1144028117692047546),(460,130307900375243),(462,37782289566727783408115737),(472,132506319184041),(475,136355549347945),(476,17114734758),(477,455617249491790398234335314071),(478,314470926080948848466913116201),(482,140203773485214),(486,15234949269),(487,132506923385002),(488,63475763690725230194671764),(492,12544276918013121568788),(493,12987079835627641102361),(494,136905305268376),(502,126034354072504917440241700),(504,104465886945430),(507,409858355973357593),(508,932356736383549611),(510,1711436585461653595),(516,126034501605920164077453380),(517,16107839691),(518,932350688801276086),(523,136904768495769),(528,13577312604388730855503),(531,130568047225458517709766726),(538,1139516820879220884),(542,1765472632016846924),(543,119858982002742),(547,7600927854263769931926),(548,1728674),(550,8892393620597372223646),(558,1116998272918429749),(559,15570985129),(560,14698569890),(567,16644243545),(570,14094344355),(582,139104932602025),(585,124258908332213),(593,1531273906991243332),(604,16040943774),(614,130303403532450),(615,7527113854721228750996),(620,106663500832919),(621,94909827262544455701856282),(626,7140200496266559276348224345407513),(647,68312536875834223799582878),(668,563009333358190666),(671,1058449279075770522),(674,140203773485279),(677,17181958331),(683,140201558532283),(696,16644964464),(698,139104396091548),(700,138554573168874),(704,1387141674136010777),(741,124257364795554),(745,732894659137884303668652851236),(760,139104127639708),(765,129207784562854),(770,1062978719843999914),(772,8781708649255677542556),(773,1062978718837366954),(774,1135043461243666541),(788,860287595661549730),(799,3651148199583492332650509724237865),(806,1860056472475099198),(807,3121509),(814,37783101322573159686963280),(816,3481897),(817,3547457),(818,3449189),(819,3383611),(821,93094003535909572659576886),(823,140754603065503),(828,1896029738250698771),(833,3514715),(834,77380144655277889508679840),(835,140754603040975),(837,3383643),(838,186922882736157),(841,15570755747),(842,3416379),(843,3186971),(844,3416411),(849,3449129),(852,1535779156154605642),(855,3252585),(859,3416373),(860,3449141),(863,3547445),(870,1261043633348616214),(873,140754199945369),(874,855784546461147286),(875,140204713124027),(879,15973408931),(880,1076488967493869762),(882,3187019),(883,106663500767381),(887,423388946870214681),(891,3449173),(892,481942341512003661),(893,3394597259318873464852),(896,111225787599531549674766384),(906,3514721),(910,12986931214640377749529),(912,3514709),(916,3383659),(917,3416427),(919,3481963),(922,1139516821147672730),(923,19647258443769187041361961),(927,3481969),(931,1085495068444876968),(934,124258908332215),(935,13134568226422339772457),(938,855785096552530095),(943,13355951676603929239626),(948,3383679),(962,1153060608599883932),(968,93091900251240875556249641),(970,1585318751787032605),(972,12282388649),(974,194069977038868),(979,1153061708312879279),(980,139104060407869),(990,1053937981793280162),(992,15973810371),(994,1058450378654703779),(996,140204712665263),(1014,864791195288543289),(1016,140203907596481),(1018,9372062987717371166783),(1026,15167987878),(1028,1153060608600146101),(1032,1004406083547447455),(1033,9372026984762365960366),(1085,113261980008599),(1112,8375650571313321672852),(1113,70729097265500169176367258),(1116,118761350160537),(1118,1724938037890949156),(1120,15973507238),(1127,1148524020402397338),(1131,9408839380075791401135),(1137,15772303538),(1138,14899888217),(1139,3481957),(1141,140203705983135),(1142,927846539149631651),(1146,4612194984015327592516),(1152,13355951676603929239594),(1154,14832672962),(1155,309519166034519324153791078441),(1158,16175186086),(1162,1139515171880214698),(1163,77380144857966264442167465),(1165,107599010113662765448470569),(1166,3984965149811403989017),(1168,3416405),(1169,111225344855152482161532969),(1171,104465887043753),(1174,9335124487216131555484),(1176,869299193969549462),(1179,3416445),(1181,7121298996997744017558),(1183,4612194982366664163396),(1184,140754602934479),(1186,1139515171880214682),(1194,3416421),(1195,9150512907099087233144),(1198,89620667891861),(1199,100617462030486),(1202,138554573168861),(1203,1071984269831102633),(1211,129206710624437),(1213,208915598811243),(1214,140204713058526),(1218,828762948696875158),(1221,1071984269830987939),(1222,828762948696826006),(1223,132506722255055),(1225,140203907629222),(1226,106663500783767),(1229,1153060607593291933),(1232,113813078073507),(1233,16175186146),(1234,1085495067370872990),(1235,1663173),(1236,1387164214124421145),(1237,14093884489946221781051),(1241,1071984268488851614),(1246,104465886896278),(1248,140201894207654),(1250,15973761193),(1251,4612181473217049231402),(1254,11806208971939909074975),(1255,139101912670395),(1261,1387139475112755225),(1262,16712007864),(1264,1603340298196131917),(1268,9335110951675620638893),(1269,16712081601),(1270,1148548761762881719),(1271,15168102569),(1272,13134568226422339837993),(1273,70124486750212318741995656),(1274,855787295844262058),(1276,3121505),(1286,13356014728647979868202),(1288,140203772854423),(1290,10403119253),(1296,1080961229026295973),(1303,9371950397727291424942),(1305,229256563884123),(1306,94569275646117),(1307,111225344864161881848815657),(1308,855785096552530089),(1310,1085495067438252168),(1312,37783101322570960462118960),(1316,208915598770267),(1317,855787295844130979),(1318,8670825501939333480623),(1319,1711436585461702747),(1324,15973834918),(1328,11806208975238779543577),(1333,11363649248705535975465),(1346,999917878626410649),(1347,186923151171609),(1348,414361955600728089),(1349,17181958379),(1350,16175161576),(1351,68723839246361),(1352,13577312605488242532429),(1353,1531274456746860573),(1362,2097401),(1365,14094114966),(1366,111225344864161882050142255),(1367,14094360729),(1369,70729171052474814881349786),(1370,111225344864161332093001769),(1371,131407411396759),(1373,1531274456746860563),(1374,1387141124380196893),(1377,1878035133500973082),(1388,130857051807919),(1391,1558297154224087069),(1392,11806488200064876847129),(1393,2892123),(1395,16711614617),(1397,292768064599400473),(1403,96718751334932021290401817),(1407,1116998264529788969),(1424,15532644956004581548073),(1428,186923084062745),(1440,1080969476504428716),(1441,96718234826097957422948393),(1444,999914578816458919),(1448,140754603090127),(1451,17114734818)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475431 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x3b429f84490131 0x10fc38d868b0906 0x13ec42c8865032a 0xc3c2f380210a22) (w 0x61c098801d0cd6 0x217c416823b1082 0x35c432885b10ae 0xba4173829905c2)) (q (w 0x860028863050a 0x1c54241830101f5 0x1a5c35086a70d32 0x113c1e580cf012e) (w 0xc8419182690042 0x74178815b0cd6 0x216c0c385110262 0x3443c38865032a))) (q (q (w 0x8ec17088410532 0xa1442f82e9105a 0x10fc173885710c6 0x7606b8859000a) (w 0x8600288630dae 0xc44057855104a9 0x61c288802110aa 0x8ec17088410532)) (q (w 0xa1442f82e9105a 0x18cc06b82e710ae 0x216c0028863003a 0x2421f401d95ce) (w 0x1c4425d815d05fa 0x85c22f84630db6 0x7440b878708ee 0xe6c42d85210366)))) (q (q (q (w 0xf74420400984c6 0x186c2d9801d0012 0x2424688568013 0x218a004c00510c6) (w 0x2442f8285000a 0x2403b88648013 0x147c4f580508013 0xf741754021803a)) (q (w 0x84004851f13ba 0x63c4314077803a 0x27741758077050a 0x84004801d0a3e) (w 0x2400a88608013 0x245c09e8336803b 0x8612383ad0d0a 0xfa03bc25d02f1))) (q (q (w 0x28c1824097805e 0x48c09d84468133 0xb0c127837d0756 0xfbc1fc806a815f) (w 0x7b40f3804102e2 0x52c21981708083 0x28c186406b845e 0x34612b82dd0147)) (q (w 0x11aa06bc1870ba5 0x46c01a40fb819a 0x7bc2fd82dc8247 0x13a41aa8449035a) (w 0x4740074131849e 0x11240f7860a823b 0xb0c127828e8277 0x2cc2d087a6827b))))) (q (q (q (q (w 0x26520a4c63d0fe2 0x2adc285414b86c6 0x17ec1be893b019a 0xe120a9c4e90352) (w 0x56e31b87c91282 0x36a0aec7c90165 0x6b4085417986f6 0x63e063846a831b)) (q (w 0x65627580cb08d5 0x10f20d3c74d09da 0x162455641b581a6 0xf941f0810c836f) (w 0x6e609988aa821b 0x8f2023c04710e1 0xa6c1d282350642 0x4ac0fb41c9841e))) (q (q (w 0x1401c412b8a3e 0x1dc2b981968397 0x1de27881ef0a9a 0x28e0b780a31495) (w 0x4cc09585e50011 0x2613680088267 0x7b402683990451 0x105c028404d89d2)) (q (w 0x146552851f0c8a 0x1401c86d70265 0xe60b587bc800b 0x14d2056c5db0159) (w 0x72a0cbc537056e 0xb5400441d183e2 0x260e581d10da6 0x2c602980b1057d)))) (q (q (q (w 0x1ba0e8c2850395 0x18cc10a406f816e 0xbc0e88009000a 0x18cc0e540058396) (w 0x1609980051516 0x16002812b00a1 0xc2a004c15d02b5 0x432028c33b03ca)) (q (w 0x21c444e80f901ea 0x76a05bc0050f3e 0x192c316410d800a 0x474186412b800a) (w 0x4208ec135060a 0x4655981f300a6 0x14e1c589bd0891 0x4ce0ba82030ba1))) (q (q (w 0x213c527864f1235 0x22a444e88951076 0xd0c2b88015000a 0x10ac09983b70256) (w 0xbfc04889ed1366 0x2acc27e84eb0a02 0xfc02985df02e6 0x95c1c58297005e)) (q (w 0x2cc4f64053800a 0x14c2bc85990123 0xe2c12b82970352 0x2acc008809880a7) (w 0x22744e388948023 0x7a204cc0051152 0x177c0b581411382 0x44051811d02ee)))))) (q (q (q (q (q (w 0x95c017838b00a6 0x2642c180908147 0x4408e81d9002a 0xc1c1878053005e) (w 0x4612b838b0146 0x3441128257004d 0x4401780750716 0xe2c12b80110daa)) (q (w 0x2184080887e8023 0x2932013c005055a 0x26ca017c0b30c4e 0x1724274898f009a) (w 0x2e2cb88eb0016 0xe641458331079d 0x15bc0058a8b0b92 0x13627489928017))) (q (q (w 0x2cc2248b490c61 0x5bc546851d0362 0x13a42a4804d044a 0x137a005c00b0b2e) (w 0x28cc29c870f0806 0x3344c6404d8ad6 0x1d6002889480a7 0x213a048c0051049)) (q (w 0x143254099800a 0x34600288a88147 0x2272080c00510c1 0x14324411d800a) (w 0x4ce002887e8257 0x20ea09ac0050f3d 0x141774141800a 0x57600282ec82b7)))) (q (q (q (w 0x58a0b5c00515fd 0x1426d4163800a 0x5ce002845c82df 0xa1a0bbc0050565) (w 0x143fa41b1800a 0x74600289568397 0x4e20e9c0050c19 0x142374139800a)) (q (w 0xc6002803083ab 0x920e7c005039d 0x1415c4025800a 0x79600283b683b7) (w 0xa5a002c0050501 0x13b40d784eb0196 0x176c16041e78bb6 0x28e20f4c51d12ce))) (q (q (w 0x1e6413e804b1682 0x125c01f404b8352 0x142c035846a83e3 0x6a44c282950bb6) (w 0xec291804a80d7 0x17c224806a8097 0x5409a405f818e 0x68e27681a280d7)) (q (w 0x17a020c1ef0081 0x13a42fd405f85a2 0x7de2cd89a283e7 0xb72101c59b0591) (w 0x964029420984ae 0x82e02b84ce80a7 0x32106c01f0459 0x7c12f400d8a46))))) (q (q (q (q (w 0x6e00d807c803f 0x1fa032c51b00c9 0x144406a407d80ba 0x3562c2863e80ff) (w 0x482010c2d70041 0x640c141218b92 0x136257804c8033 0xfa089c2a30225)) (q (w 0x118401f4183888a 0x8561fa803e8423 0xfa10fc4c7007d 0x132c01f422187f6) (w 0x8a6259803e844b 0xfa083c107007d 0x12d401f41038206 0x426084803e845b))) (q (q (w 0xfa117c491007d 0x11fc1ff403f891e 0x3e23f800e846b 0x22c211bc47f096d) (w 0x2abc03e42418bb6 0x8628e802080fb 0x8ae044822b0399 0x1f2129c2c50065)) (q (w 0x50212ac51b0892 0x96615381010546 0x112409d85570f89 0xd7c07b82f88277) (w 0x976349833c84b7 0xb1c05f89850159 0x2b627684eb049e 0x474052855300e9)))) (q (q (q (w 0x2d440dd83b8817f 0x18d4316866f0c6a 0x74c05f825f8b32 0x99e2f2810084c7) (w 0x34c134c0f70209 0x3d411e426d890e 0x1644297848501ee 0x128413642718b1e)) (q (w 0x163c2c8852f04e2 0x9a2136c699097e 0x9a617b82fb04c2 0x5cc0b581e90281) (w 0x8f20f4c0990532 0xa920a8c15702a2 0x79c275821f0212 0x55e3a681a709da))) (q (q (w 0x60c2ef84750329 0x12b4053423d8976 0xdb41148610814f 0x190c1a942718c86) (w 0x115c27a8abc84fb 0xa0605586f70d72 0x5ec0c381cf0281 0xa165578090839f)) (q (w 0x1a2c2408a870306 0xa1e35e87210d6a 0x502145c1110d69 0x2bac535809100be) (w 0x112404d405f8266 0xed407f8293035a 0x24404e801b018e 0x9942c0826b0532))))))) (q (q (q (q (q (q (w 0x6e4145805f039e 0x60c2c082848037 0x1a0c02f8487039e 0x5bc36486cb0d72) (w 0x6e178801b01da 0x3a207fc51b04b9 0x276c0a08299048e 0xa1c07f80911352)) (q (w 0x190c0e786170932 0x6c18783110266 0x5dc2ae855b0aa2 0x6e0f085310a66) (w 0x67c11f82b5037d 0x1a7c35984f30282 0x126c0de845504e2 0x1af414386610e42))) (q (q (w 0x75405485810d76 0x154c09a85510122 0xd84099827f0aba 0x14cc0bb81cf01fe) (w 0x4cc17981e103be 0x6e0dc801b06c2 0x184c30882290699 0x4cc0cfc64301d3)) (q (w 0x2b7a11fc361039f 0x99624d82810e06 0x99459482730d51 0x8fc24d80ff0122) (w 0x4d42a8836f06e2 0x44437942658aba 0x9ae07f80911652 0x26a4138c0710281)))) (q (q (q (w 0x17c557827f8122 0x6e408886b50503 0x6e4132826b0306 0x6d4271426b82ee) (w 0x41430b812f0932 0xc6c09980d30c86 0xbdc17d830f0622 0x1ad435e86670e2a)) (q (w 0x4be2c8858f026a 0x5c2143c0ff0121 0x146c281837d03ce 0x34c082812d0406) (w 0x9f40a08187157a 0x994097805f0c86 0x156c2a981350aa2 0x16442c785830aba))) (q (q (w 0x5dc0dc801b04d6 0x24c41dd813c8037 0x249c0e681330586 0x4b6127835906c2) (w 0x64451a808912b9 0x185c094823700ae 0x1ec21a80e90042 0x632010c6430692)) (q (w 0x8ac04480c7145e 0x1e7417e4057839a 0x87c0b841298936 0x9b4088412f844a) (w 0x126c17e870f0e1a 0xbec04e81f88223 0x1da4310853108a6 0x1c3c38686f70d2a))))) (q (q (q (q (w 0x2b0a09ec2fd0e22 0x2bdc04d86d901da 0x126430c830f04de 0x4bc0d78293027a) (w 0x11d427580cb08d6 0xaec08881830bbe 0x50402b81d50122 0x93c17881350aa2)) (q (w 0x26e09981b9025a 0x62c4d288c10195 0x14740d48397019a 0x8404d892712be) (w 0xbc40bb801b0132 0x15740e980bf04c6 0x6e2a8811d0ab6 0x5dc04dc24f0479))) (q (q (w 0x7c2066c1b9097e 0xbec29e80ed07be 0x23940f486fa8223 0x10043708429048a) (w 0xc411483b500b2 0x3b4078822f03e2 0x43c055831b02de 0x78408281bd01a6)) (q (w 0xbc408e813503be 0x392078c0990306 0x3c417b81110636 0x47409a86c90e5a) (w 0x5da072c0990306 0x8fc07286b90502 0x130c0c180cd0132 0x6c25d84bf098a)))) (q (q (q (w 0x74c2ae855b0aa2 0x47413181b9017e 0x11ac05c86cc8037 0x146c03e40e58122) (w 0x276a078c1d500fb 0x73c05482b107b2 0x1bdc35c807d0122 0x43e0c180f10aa2)) (q (w 0x392088c0ff02ed 0xbf425d8a8701d6 0x55a075c1110122 0x60c0c7812f070e) (w 0x56c147413d82ee 0x95c1d88387035e 0x2443d48a6082b7 0x4cc0758499027a))) (q (q (w 0x43c36d8711033e 0x11c13185510132 0x2fc0c181d30036 0xf34097846a81d7) (w 0x164084820b00a2 0x177c116822909d6 0x60c043825108ea 0x55c0cf81ca80a3)) (q (w 0x14407583590306 0x11c13180bf0aa2 0x822028c1d30036 0x16c049803d147a) (w 0x2a404c833f006a 0x146c04e825d0122 0x114c22883c302ee 0xa202dc49b008e)))))) (q (q (q (q (q (w 0x1cd4099862106d2 0x5dc29783e301da 0x1a2c38784810906 0x16c37989210ed2) (w 0x12fc023855d026a 0x752014c49b0372 0x144014805b8222 0x6c08e8263017e)) (q (w 0xb14049401b83a6 0x251450a827704f6 0xe2014c33f122a 0x16201cc30b044e) (w 0xcd40a540518452 0x21e2248a8508ca 0x9dc13a8a150071 0x14611680508073))) (q (q (w 0x9ca00dc01b00e9 0x120456f821901ee 0x126c25d80b30906 0x2b8c27040bf812e) (w 0xbf409940eb8902 0x4f60a48176821f 0xf020a4c29f0121 0x52e00984eb0892)) (q (w 0x55e3aa887b0521 0x14a412384410899 0x62e24c803e82df 0x151a0c6c215007d) (w 0x174002418f8442 0xa840a48098800b 0x84c0eb401d803a 0xee01d852913e6)))) (q (q (q (w 0x5ba002c0050039 0x63a006c00d00e6 0x1d200ec4e90b4a 0x16340e340738ac6) (w 0x5be276898a8293 0x14da0c7c221007d 0x6c09a8535010a 0x16bc10240858a5a)) (q (w 0x67e26081048323 0x6be12c87ed0265 0x12a0e3c9a10555 0x10ec0a8404b85a2) (w 0x54627084df065a 0x7c069849d0811 0x21409f8587020a 0x6c08e80b703be))) (q (q (w 0x3e407b872b026a 0x65a00fc04701ea 0xa2030c0610b12 0x5408e4029839a) (w 0x2de1e584a2810b 0x90a069c33f0261 0x124c036844903de 0x13a4128833f01a6)) (q (w 0x72c128802880db 0x3540a0402986b2 0x54099811d00ea 0x12c0a040d38302) (w 0xac40b9816b0122 0x13a44f7404b8266 0x3d62538a9281ab 0x32c409838707e1))))) (q (q (q (q (w 0x6a42758509034e 0x148c0d1845f13de 0x18841de823c81ef 0x3dc0a080d30052) (w 0x1d409982f104ae 0x51408e828d02ee 0x262014c015014a 0x2abc0488aeb0136)) (q (w 0xd844d584bf0306 0x4cc0bb8029008e 0xa600a8145051a 0xc410684c50f29) (w 0x1740d1808b03aa 0xf240b2841f0296 0x8e40db85bb0786 0xf7c29b84f709f2))) (q (q (w 0x2ad40a0872b0a6a 0x12fc0c584e68063 0xe8c27285b90976 0x2440ac80270396) (w 0x51c4af409b8266 0x85c04c809b13de 0x68c22f809103aa 0x504291803100ba)) (q (w 0x198c29a8ab507be 0x1994395873f0e2a 0x1db43b887730eea 0x4d403a80290ede) (w 0xa3400d80a50266 0xa60a28015023a 0x8b411480030f09 0x273c3c240039012)))) (q (q (q (w 0xc615e822d0452 0x25dc04dc6df0891 0x5142c185e50202 0xa12069c029002a) (w 0x60c07bc04715d6 0x4cc014812b0062 0x1b7c19e4105802a 0x1bbc09fc0910263)) (q (w 0x179408081050936 0x187c00a8133028a 0x26430e81450b06 0x34e0698145002a) (w 0x4cc4d5806d008d 0x4ac0148003097e 0x6c2082c015028a 0x43c048806d00ae))) (q (q (w 0x12fc08287730e2a 0x51440480030932 0x34c00a80290256 0xc407b80988007) (w 0x1b625f81830362 0x4ac1b08031008d 0x51425f81330052 0x4ac0a2806d002a)) (q (w 0xc01480150266 0x31c4de833c80db 0xc424d86ef0122 0x26ac1ac81cb008e) (w 0x4ac0a2806d0c42 0x26401480d30266 0x5da069c0150006 0x514023836100be)))))))) (q (q (q (q (q (q (q (w 0x4ac01880990266 0x5400180750052 0xc6069876f0d72 0x11c19e819900ed) (w 0x61c5358101037e 0x7940a0823b0bca 0x2441ef804b00ba 0xc424d8b290902)) (q (w 0x2940998029028a 0x54001809900ea 0x1dbc35c86a30dee 0x1b4069876d0d32) (w 0xa6114818c8007 0x11d412781950bbd 0x177c0f3812e8063 0x17e0c1824f0062))) (q (q (w 0x13e2036c55d0e9d 0x139c0da855d03fa 0x6ec19b890c80ef 0xc402f821f044a) (w 0x13ac04540318306 0x50408f81a313de 0xac405489a913b6 0x1adc03e868d0122)) (q (w 0x56a02fc0751242 0x4bc02381d103ce 0x2440728ae1043e 0x2abc04c81830266) (w 0x26402f868f0db2 0x4cc0d881830062 0xc600a80030372 0xc018818301e1)))) (q (q (q (w 0x3b422483d08063 0x52c28d84830d26 0x1c3c1e183df0d32 0x43c18480eb013a) (w 0x126c09981590252 0x15c0d685ca80bf 0x17c04880ad0112 0x6e425f8003049e)) (q (w 0x226088809080af 0x5dc02b80990dde 0x6e425f80030266 0xc600a80310936) (w 0xc40ea80ff0361 0xe00180150372 0x11240b481230a7d 0x94419f88e303e6))) (q (q (w 0xc42f8813a8063 0xbc46b817111c6 0x94402183c503fe 0x82c459402f867e) (w 0x2ca018c3190dce 0x13ac018846b0322 0x148c0d1845f0bbe 0xe2018c25100ba)) (q (w 0x3a01cc25102ba 0x5b418580350236 0x314508850b01ba 0x235c043846909da) (w 0x11e4128833f012e 0x112406e82f4801f 0x89c2d781ab122a 0x11e400780b3071a))))) (q (q (q (q (w 0xcfc12880310072 0x4541ca400f8006 0x65a018ca110c62 0x1b04490872b014e) (w 0x20142c181990506 0x2e40188095138a 0x25c25d84c10216 0xc602e80270346)) (q (w 0x1cac060806104d1 0x1c3c1f186950d32 0x53c17e80eb0796 0x2440ac80310612) (w 0x25c24d813500ba 0x404099804706b6 0x77400f8ac28063 0x2d0c39b86d903c2))) (q (q (w 0x8ec023835b023a 0xd625e819e803f 0x70433185870225 0x1c4c38687190e7e) (w 0xc4c130803502a2 0x7941c086f9003e 0x11c1ad80310282 0x4cc09a80a5001e)) (q (w 0xc04b849b00ea 0x5408e801b0202 0x2712018c00304be 0x8d201cc4e90b46) (w 0x4e20686290026 0x1cfc331824d04f1 0x1c0c38287090d46 0x12ec05984810432)))) (q (q (q (w 0x1542a8801301b6 0x3741ef892d0a92 0x8ec52c81430332 0xe40d7814103ca) (w 0x13a4052804706b6 0xc4005802f0b46 0x126c03a8133026a 0x540808003012e)) (q (w 0x232009c00300de 0x5fc0118469040e 0x278405f844f0792 0x255434c84f709f2) (w 0x9e2011c46d012e 0xc4c01186d90e76 0x7c11d8381062a 0x4d404b80a503ca))) (q (q (w 0xd6c08e801b00ea 0x95200fc141008e 0x7c2cc897d0102 0x754007805d035e) (w 0x40400981330006 0x37c058400f802a 0x102c4d3892d07aa 0x29640a181eb01ba)) (q (w 0xbc2d184e900ba 0x3c0ea800b08da 0xa007c0130006 0x2d2007c00f00de) (w 0x502009c1890642 0x6640cd85050a46 0x13a42a481d902ce 0x7e2a8801b0b46)))))) (q (q (q (q (q (w 0x13e4011c05d03c9 0x404009820d003e 0x1d402786b712aa 0x2aec228809100de) (w 0x4cc49080f51652 0x502009c0970936 0xbe048801f80ba 0x72407181590032)) (q (w 0x47437c81b7041e 0x50200cc1350036 0x296402e819901ae 0x4d40e481590122) (w 0x171410e82488063 0xc421d85651522 0x186c00c852d0b46 0x126c196830100ea))) (q (q (w 0x6608080a5012e 0xc605583230df5 0x24407284bb021d 0x14340f2805d08be) (w 0x126c09980310032 0x1c3c39d806f012e 0x4c34786a10db2 0x2d5c2ec807c8027)) (q (w 0x12ec37780910033 0x3c0b1801312fa 0x25c00a849b0266 0x1bc00240138006) (w 0x4e001800f0026 0x248a018c18707d9 0x19a400d80e30872 0x6640ce8037034a)))) (q (q (q (w 0x1cec0df81c5139a 0x8ec01886a10db2 0x4040a081e5030e 0x4cc037804b00ba) (w 0x58c052847100ea 0x4c0ea801903aa 0xe001800f002a 0x5c2007c6930999)) (q (w 0x4bc0c7822f020e 0x10cc01440138306 0x17c402c84ef0a8e 0x40c084821102e2) (w 0xd740f68041020e 0x1cd412b87c513d2 0xa6001833906ee 0xc6001837706b9))) (q (q (w 0x26c01bc0530971 0x71c26640418892 0x10e27480930c0a 0xdf405787551441) (w 0x12e161824f0086 0x10e021837d0185 0x12a027c37d02ad 0x10e161824f0086)) (q (w 0x12e001815302ed 0x14e2da871d0291 0x18840c98439084d 0x8cc0d0405380a6) (w 0x14c26284c309ae 0x13ec1e4802d07d6 0x1c8438a86e30dca 0x11c473873f0ed2))))) (q (q (q (q (w 0x1afc25681bd019e 0xa435d86b50d7a 0x276c54485650ace 0x247405482b507ee) (w 0x29409a809103aa 0x540c3852d0372 0xcf401b81308053 0x7940018029059a)) (q (w 0x5dc00a814100ea 0xa602580150132 0x6e400180710361 0x1444cd402d802a) (w 0xde07485770aea 0x5da025c0090005 0x12c016405180e2 0xc3218036805b))) (q (q (w 0x11b445c81d4806f 0x84090800e80a7 0xc161807b005a 0xad41fb8036801f) (w 0x2640168141030e 0x540488075002a 0x3c001813d01fe 0xa2007c003027a)) (q (w 0xad400783f7012e 0x5404c802d0282 0x3c0f2891d0036 0xb40a08075030e) (w 0xa4a010c0150132 0xcf455581ad0bba 0xc0bb82cd018e 0x2400a80210122)))) (q (q (q (w 0x12c06640098006 0x1882010c0150012 0x6e400d828d117a 0x12c0bb807b02f6) (w 0x5403a80090006 0x10c007802d03ca 0x6e409683490042 0x1ec0498031008e)) (q (w 0x5dc127802d0006 0x5400780090096 0x2625882308007 0x3e12382e30075) (w 0x1d8435c811104fd 0x12ac03a81f5000e 0x860bb800301a2 0x32014c2cb0065))) (q (q (w 0x8404c400d801e 0x1ae43c88140801f 0x181c0488761001a 0x6c023831d073a) (w 0x3c04b800b02ea 0x344255809900ea 0x5402d800d8006 0x5400681d50032)) (q (w 0x3445478088801b 0x5404c80030266 0x2a3c0488019001f 0x34404c800d0266) (w 0xa1a006c003002a 0x2640148141056a 0x160068005002a 0x14007859903d1))))))) (q (q (q (q (q (q (w 0x23b2002c015001a 0x8443e281ef038e 0x246c08e400d824a 0x34400b800d0282) (w 0x1ca4506400f8006 0xc1438d811d03b2 0xddc12b800f001a 0x1a43008047061e)) (q (w 0x5dc00180d10ac6 0x6e406885631492 0x27c4138400d8006 0x1994068856300ea) (w 0x14052800d0ec2 0xc00a80750132 0x1440f2400d82ee 0xba006c005001a))) (q (q (w 0x340998a8f02aa 0x1d400280a50132 0x36001801501a2 0x17fc3b08b21003d) (w 0x34404885630956 0x2ca404880230006 0x1bdc04c800d012e 0x158c25585ff0ec2)) (q (w 0x1d40688005014a 0xcba002c003002a 0xc051400d803a 0x7e001810c801f) (w 0x4e2010c00312c9 0xc09340238006 0xe0018010805b 0x7fc2ab85450045)))) (q (q (q (w 0x1e429c40118d0e 0x27d2011c49f0842 0x78408c402f86ee 0x129407385fe8063) (w 0x4600780108067 0x1412780ad00c9 0xee1298004806f 0xb0c127801d009d)) (q (w 0x89407d401d800a 0x1740ea40438306 0x14127804e8097 0x14616b8004809f) (w 0x1202ac3330009 0x9dc002405784a2 0x18613a800480b7 0x12032c24f0009))) (q (q (w 0x249c00240698586 0x1ee064800480f3 0x12040c2410009 0x92c0024087811e) (w 0x22e46780048113 0x12046c31f0009 0xa24002408f83b6 0x2e0058010800b)) (q (w 0x161bc81ed0009 0x15401780930119 0x7c18b825a8023 0x87c043846a805f) (w 0x84401b8029009e 0x1a4032851b0d26 0x1f2043c09702ee 0xec0bb407d8306))))) (q (q (q (q (w 0x269c482803e811b 0x23401e874707ae 0x10dc17e84bb0a36 0x1f4048815909ce) (w 0x1d9438a818301e2 0x4cc0fa84ab000e 0x7c00a8097010e 0x540fa801a807b)) (q (w 0x13c04081f6807f 0x57c04e80690052 0xf400f803703aa 0x1d1c0654029807e) (w 0x17c22484bb08d6 0x3fc04881d50d26 0xec28d8065007a 0x5da014c0150052))) (q (q (w 0xa407885d916ae 0xee014813c806f 0x1bc403b86af0a2d 0x23c10084bd0366) (w 0x13b40ac80a705fa 0x2d5c04880270bb6 0x6e408e85b30032 0x199401481010bca)) (q (w 0x1d9c33187650e2a 0x58404e8075016e 0x17fc3b086f7006e 0x4cc0fa801b094a) (w 0x1ac00a803d0076 0x6e0c08019803e 0x6c00f801500e5 0x540e88078804f)))) (q (q (q (w 0xe406a81768053 0x8410f818e806f 0x60c034801d009e 0x6e400a82670032) (w 0xaec09f401d802a 0x241c1678583035e 0x5040998361062e 0x1d42b1803703ca)) (q (w 0x5400f80470372 0xaa01cc0190036 0x1340a7809f0792 0x24425f815f08a2) (w 0x1a40208aaf00a6 0x129401b81e50282 0x29243b086f70cca 0x6c00f80750ac6))) (q (q (w 0x11c0bb8019002a 0x540dc8039003a 0x3401080128057 0x64274804315b2) (w 0x6bc1268222801b 0x29640cc800d0396 0x28dc49185830b1a 0x1d9c351873f0cc6)) (q (w 0x79405e87610ec6 0xac0dc80750ac6 0x50400e81330476 0x54035801b006e) (w 0x112006c019003e 0x614374800101e6 0x13e41e483e902fe 0x14e401183410012)))))) (q (q (q (q (q (w 0x1d8439d86650066 0xff424f84bf1466 0xdc0f281410a5a 0x1ac0dc80750ac6) (w 0x6400a801b003e 0x19c0304001801a 0x36c10983830752 0x104425d80590c12)) (q (w 0xf7c2a48539005a 0x13a452c814301ba 0x20c09980250b46 0xdc0a0806f0202) (w 0x158c04b849f008e 0x6400a800100ea 0x143a004c01b003e 0xdec0bc88110f8a))) (q (q (w 0xdc2748055000a 0x2c00480570002 0x6000800900de 0x27e41ed4005810a) (w 0x79408b897b0956 0x1d40dc828d00e2 0x31c048846308da 0x1a4027821f08d6)) (q (w 0x6c002801f0306 0x400a801900d6 0x3b425d81f08013 0x199c1ef82f91356) (w 0xc5c3ad82d90ed2 0x24099836102fa 0x6e414680750306 0x1400d8015008e)))) (q (q (q (w 0x4013801f0032 0x1d6c25f81c08013 0x6e414684a51492 0x9c00f80470012) (w 0x54002806b0032 0x5c00840098002 0x24dc4bd400b8012 0x6e41468ab50e76)) (q (w 0x7c002801500ea 0x3600c80010036 0x504014821f034d 0x2c0998183001a) (w 0x1d7a004c0150012 0xc9c194872b04e6 0x290439d836906d6 0x79411d8ab5077a))) (q (q (w 0x1d40dc828d0282 0x7c03580050036 0x3600080150032 0xd64524864d0eb5) (w 0x4cc004800d00f2 0x540dc828d0016 0x640008027003e 0x2e04b800982ee)) (q (w 0x3b431884bb0065 0x9c00f808b06f6 0x22006c0090016 0x2e40e1401180de) (w 0x2fc0198469006a 0x504036817f040e 0x1d9c2c4805d08f2 0x3844f0875b0d16))))) (q (q (q (q (w 0x1d84332893f0792 0x1ac03a84a5000e 0x24013801f0016 0x400d8015000a) (w 0x14403d89c48027 0x27404f807f0282 0x2440ea8161014e 0x5ec37b85830026)) (q (w 0x1c3b0866501c2 0x1400a8075094a 0x4005801f0036 0x3e401882688027) (w 0xbc0a6835b01fa 0x16242c380130266 0xf244f0875b0cce 0x19940088101127e))) (q (q (w 0x1d425280070ec2 0x7c005806b000a 0x400d8015004e 0x152c006800e8023) (w 0x242c18011008e 0x16a006c0150032 0x18c400783a70752 0x11ac04486e70c56)) (q (w 0x5bc22f87c1040a 0x2400c81e50a1a 0x362c1800d001f 0x6c00584c1022d) (w 0x704002801f00d6 0x1c006875b008e 0x1ac00a8075094a 0x7c0058027000a)))) (q (q (q (w 0x28433c40118002 0x36409b80bb01de 0x78c08086ad00c6 0x5941f182f10006) (w 0x1d7c10d81fb0022 0x1cbc07087011202 0x10141e486650e7e 0x197449f87610ec6)) (q (w 0x3403a84a5000e 0x2400a806b0016 0x7c00d80050002 0x1cbc0244003804e) (w 0x13643b183c30552 0x1294235800711ea 0x16b42d780b302e2 0x117c00781a30096))) (q (w 0x1d4001850d03ca 0x7c002801b001a 0x54004800b0002 0x32) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h42 h48 h58 h59 h64 h100 h106 h107 h112 h114 h115 h122 h125
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u99 := (R u115 (R u107 (R u100 Z1780 100) 107) 115)
  have u36 := (R u100 Z1799 100)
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
  have good : Claims4 f s2475431 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1079,(R Z1901 u69 69),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4100,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1339,(R (R Z2297 u41 41) u61 61),Z3386⟩,⟨Z613,Z1462,(R u115 Z2633 115),Z3735⟩,⟨Z854,Z1567,(R Z2805 u114 114),Z3904⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4027,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1142 71),(R u7 Z1967 7),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u42 Z428 42),Z4161,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1379,(R u48 Z2333 48),Z3509⟩,⟨(R u70 Z670 70),Z1492,(R u115 Z2682 115),Z3780⟩,⟨Z926,(R Z1610 u64 64),Z2841,Z3934⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4048,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1194,(R u100 Z2043 100),Z3303⟩,⟨(R u107 Z504 107),Z1395,(R u48 Z2386 48),Z3574⟩,⟨(R u71 Z723 71),Z1516,Z2730,Z3830⟩,⟨Z974,(R Z1687 u99 99),(R Z2883 u64 64),Z3954⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4074,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1263,(R u107 Z2209 107),Z3335⟩,⟨Z569,Z1417,(R (R u48 Z2458 48) u64 64),Z3620⟩,⟨(R Z789 u112 112),Z1538,Z2762,Z3876⟩,⟨Z1022,Z1860,(R u59 (R u57 Z3000 57) 59),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1093 70),Z1926,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4136,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1360,Z2304,Z3405⟩,⟨Z625,(R Z1478 u125 125),(R (R u115 (R Z2645 u99 99) 115) u123 123),Z3741⟩,⟨Z863,Z1572,Z2810,Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4031,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1152 71),(R u71 Z1988 71),Z3257⟩,⟨⟨(R u42 Z437 42),Z4165,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1383,(R u48 (R u42 Z2340 42) 48),Z3517⟩,⟨(R u70 Z677 70),Z1497,(R u100 Z2692 100),Z3801⟩,⟨(R u115 Z933 115),Z1620,Z2846,Z3940⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4056 u114 114),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1210,(R u121 (R u107 Z2106 107) 121),(R Z3315 u112 112)⟩,⟨(R u107 Z513 107),Z1405,(R u107 Z2420 107),Z3593⟩,⟨(R u71 Z730 71),Z1520,(R Z2748 u125 125),Z3858⟩,⟨Z985,(R u42 Z1701 42),Z2896,(R Z3966 u114 114)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4081,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1293 u25 25) u58 58),(R (R u107 (R Z2221 u99 99) 107) u123 123),Z3351⟩,⟨Z578,Z1421,(R u121 (R u115 Z2525 115) 121),Z3670⟩,⟨(R u65 Z821 65),Z1543,Z2767,Z3880⟩,⟨Z1041,(R Z1875 u5 5),(R u59 Z3060 59),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1100 70),(R u70 Z1941 70),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u65 Z399 65),(R Z4148 u114 114),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1371 u123 123),(R Z2325 u125 125),Z3434⟩,⟨(R u6 Z635 6),Z1482,Z2660,Z3760⟩,⟨(R Z894 u114 114),Z1578,Z2821,Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4035,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1163,(R u71 Z2000 71),(R (R Z3263 u123 123) u125 125)⟩,⟨Z459,Z1387,(R u42 Z2346 42),Z3545⟩,⟨(R u7 Z700 7),Z1506,Z2704,Z3808⟩,⟨Z945,Z1638,Z2856,Z3945⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4061,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u121 Z1249 121),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3319⟩,⟨Z527,Z1409,(R u107 Z2425 107),Z3603⟩,⟨(R u48 Z749 48),Z1526,Z2753,Z3862⟩,⟨Z1000,(R u100 Z1839 100),Z2908,Z3972⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4087,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1312,(R u48 (R u42 Z2236 42) 48),Z3373⟩,⟨Z586,Z1428,(R u121 Z2532 121),Z3691⟩,⟨(R u65 Z832 65),Z1550,Z2787,Z3884⟩,⟨(R Z1051 u69 69),Z1883,Z3097,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4018,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1110,(R u70 Z1949 70),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u65 Z411 65),(R Z4152 u114 114),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1375,Z2329,Z3456⟩,⟨(R u70 Z661 70),Z1486,(R u115 Z2678 115),Z3764⟩,⟨Z898,Z1585,(R u115 Z2837 115),Z3930⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4044,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1178,(R u48 Z2019 48),Z3295⟩,⟨Z474,Z1391,(R (R Z2381 u106 106) u112 112),Z3566⟩,⟨(R u71 Z714 71),Z1511,(R Z2724 u61 61),Z3826⟩,⟨Z963,(R u65 Z1675 65),Z2878,Z3949⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4068,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 Z1257 121),(R (R u42 Z2143 42) u58 58),Z3327⟩,⟨Z553,Z1413,(R u48 Z2444 48),Z3615⟩,⟨(R u48 Z758 48),Z1534,Z2758,Z3868⟩,⟨Z1004,(R u100 (R Z1849 u99 99) 100),(R u121 Z2942 121),Z3976⟩⟩,⟨⟨⟨Z315,(R Z4095 u114 114),Z315,Z315⟩,(R Z1319 u122 122),(R u107 (R u100 Z2258 100) 107),Z3380⟩,⟨Z599,(R (R Z1451 u25 25) u61 61),(R (R Z2563 u49 49) u58 58),Z3712⟩,⟨Z840,Z1562,(R Z2800 u114 114),Z3898⟩,⟨(R u6 Z1063 6),Z1890,(R (R Z3102 u122 122) u123 123),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4007,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1086 70),(R u6 Z1909 6),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4101,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1343 u25 25),(R (R Z2299 u41 41) u61 61),Z3388⟩,⟨Z616,Z1468,(R (R u115 (R Z2641 u99 99) 115) u123 123),Z3737⟩,⟨Z856,Z1569,Z2806,Z3906⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4028,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1144 71),(R u7 Z1974 7),Z3245⟩,⟨⟨(R u42 Z431 42),Z4162,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1380,(R u42 Z2334 42),Z3510⟩,⟨(R u70 Z673 70),Z1493,(R u115 (R u100 Z2683 100) 115),Z3782⟩,⟨(R u115 Z928 115),(R Z1612 u64 64),(R u115 Z2843 115),Z3936⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4049,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1200,(R Z2061 u112 112),Z3305⟩,⟨Z506,Z1402,(R u48 Z2390 48),Z3575⟩,⟨(R u71 Z726 71),Z1517,Z2733,Z3831⟩,⟨Z976,Z1693,(R Z2884 u64 64),Z3961⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4075,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1269,(R (R u107 (R Z2217 u99 99) 107) u123 123),Z3337⟩,⟨Z574,Z1418,(R (R u48 Z2459 48) u64 64),Z3644⟩,⟨Z792,Z1539,Z2764,Z3877⟩,⟨(R Z1025 u5 5),Z1866,(R u59 (R u57 Z3003 57) 59),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1095 70),(R u70 Z1935 70),Z3198⟩,⟨⟨Z368,Z4137,Z368,Z368⟩,Z1362,Z2307,Z3410⟩,⟨(R Z627 u69 69),(R Z1479 u125 125),(R (R u115 (R Z2646 u99 99) 115) u123 123),Z3756⟩,⟨Z866,Z1573,Z2814,Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4032,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1153 71),(R u71 Z1993 71),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u42 Z440 42),Z4166,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1384,(R u48 (R u42 Z2341 42) 48),Z3519⟩,⟨(R u70 Z679 70),Z1499,(R u100 Z2693 100),Z3803⟩,⟨(R u115 Z937 115),Z1634,Z2847,Z3942⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4058,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1212,(R u121 Z2107 121),(R Z3316 u112 112)⟩,⟨(R u107 Z516 107),Z1406,(R u107 Z2421 107),Z3595⟩,⟨(R u71 Z732 71),Z1522,(R Z2750 u125 125),Z3859⟩,⟨Z992,(R u42 Z1710 42),Z2898,Z3969⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4083 u114 114),(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1294 u25 25) u58 58),(R (R u107 (R Z2222 u99 99) 107) u123 123),Z3352⟩,⟨Z579,Z1422,(R u121 (R u115 Z2528 115) 121),Z3672⟩,⟨(R u65 Z824 65),Z1544,Z2770,Z3881⟩,⟨Z1043,(R Z1877 u5 5),(R (R Z3078 u58 58) u64 64),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4015,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1102 70),(R u70 Z1944 70),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z402 65),(R Z4149 u114 114),(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1372 u123 123),(R Z2326 u125 125),Z3437⟩,⟨(R u6 Z647 6),Z1483,Z2662,Z3761⟩,⟨(R Z895 u114 114),Z1579,(R Z2832 u51 51),(R Z3925 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4039,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1170,(R u71 Z2004 71),Z3291⟩,⟨(R Z469 u106 106),Z1388,Z2363,Z3546⟩,⟨(R u7 Z701 7),Z1508,Z2710,Z3809⟩,⟨Z951,Z1639,Z2859,Z3946⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4062,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1251 121),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3320⟩,⟨Z548,Z1410,(R u107 Z2427 107),Z3610⟩,⟨Z751,Z1528,Z2754,Z3863⟩,⟨Z1001,(R u100 (R Z1846 u99 99) 100),Z2909,Z3973⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4088,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1316,(R u42 Z2239 42),Z3375⟩,⟨Z587,Z1430,Z2553,Z3707⟩,⟨(R u65 Z834 65),Z1559,Z2788,Z3885⟩,⟨(R Z1053 u69 69),Z1884,(R (R Z3099 u122 122) u123 123),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4019,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1113 7),(R u70 Z1951 70),Z3211⟩,⟨⟨Z417,Z4158,Z417,Z417⟩,Z1376,(R u48 (R u42 Z2330 42) 48),Z3479⟩,⟨(R u70 Z664 70),Z1487,(R u115 (R u100 Z2679 100) 115),Z3775⟩,⟨Z900,Z1587,(R u115 Z2838 115),Z3931⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4045,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1181,(R u48 Z2025 48),Z3297⟩,⟨Z486,Z1392,Z2382,Z3568⟩,⟨(R u71 Z717 71),Z1512,(R (R Z2725 u49 49) u61 61),Z3827⟩,⟨Z970,(R u65 Z1676 65),(R Z2880 u64 64),Z3950⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4070 u114 114),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u121 Z1258 121),(R u107 Z2197 107),Z3328⟩,⟨Z555,Z1414,(R u48 Z2446 48),Z3616⟩,⟨Z771,Z1535,Z2759,Z3873⟩,⟨Z1008,(R u100 (R Z1850 u99 99) 100),(R u121 Z2943 121),Z3977⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4097,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1320 u122 122),(R u107 Z2259 107),Z3382⟩,⟨(R Z601 u5 5),(R (R Z1454 u25 25) u61 61),(R (R Z2565 u49 49) u58 58),Z3713⟩,⟨Z845,Z1564,(R Z2801 u114 114),Z3900⟩,⟨(R u6 Z1069 6),Z1892,(R Z3103 u123 123),(R Z4001 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1089 70),(R u6 Z1918 6),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4133 u114 114),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1353,(R Z2300 u61 61),Z3390⟩,⟨Z618,(R Z1476 u125 125),(R (R u115 Z2642 115) u123 123),Z3738⟩,⟨Z858,Z1570,Z2808,Z3908⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4029,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1148 71),(R u7 Z1978 7),Z3246⟩,⟨⟨Z433,Z4163,Z433,Z433⟩,Z1381,(R u42 Z2335 42),Z3512⟩,⟨(R u70 Z674 70),Z1494,(R u100 Z2690 100),Z3783⟩,⟨Z929,(R Z1613 u64 64),(R u115 Z2844 115),Z3937⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4050,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1204,(R u121 (R u107 Z2102 107) 121),Z3308⟩,⟨(R u107 Z507 107),Z1403,(R u48 Z2392 48),Z3589⟩,⟨(R u71 Z727 71),Z1518,Z2739,Z3832⟩,⟨Z977,(R u42 Z1698 42),(R Z2885 u64 64),Z3962⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4076,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1291 u25 25) u58 58),(R (R u107 Z2219 107) u123 123),Z3339⟩,⟨Z575,Z1419,(R (R u48 Z2460 48) u64 64),Z3661⟩,⟨(R u1 Z798 1),Z1540,Z2765,Z3878⟩,⟨Z1032,Z1869,(R u59 (R u57 Z3012 57) 59),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1097 70),(R u70 Z1938 70),Z3199⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4138,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1365,Z2311,Z3422⟩,⟨(R Z628 u69 69),(R Z1480 u125 125),Z2647,Z3758⟩,⟨Z868,Z1575,Z2815,Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4033,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1155 71),(R u71 Z1994 71),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z450,Z4167,Z450,Z450⟩,Z1385,(R u48 (R u42 Z2342 42) 48),Z3524⟩,⟨Z686,Z1500,Z2700,Z3805⟩,⟨(R u115 Z939 115),Z1635,(R u115 Z2849 115),Z3943⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4059,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1213,(R u121 Z2109 121),Z3317⟩,⟨(R u107 Z519 107),Z1407,Z2422,Z3596⟩,⟨Z739,Z1523,(R Z2751 u125 125),Z3860⟩,⟨Z998,(R (R Z1744 u106 106) u114 114),Z2906,Z3970⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4085,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1295 u58 58),Z2223,Z3353⟩,⟨Z580,Z1426,(R u121 (R u115 Z2529 115) 121),Z3688⟩,⟨(R u65 Z828 65),Z1547,Z2782,Z3882⟩,⟨Z1045,Z1880,Z3095,Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4016,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1103 70),(R u70 Z1946 70),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u65 Z405 65),(R Z4150 u114 114),(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1373 u123 123),(R Z2327 u125 125),Z3439⟩,⟨(R u6 Z653 6),Z1484,Z2665,Z3762⟩,⟨(R Z896 u114 114),Z1581,(R u115 Z2833 115),(R Z3926 u114 114)⟩⟩,⟨⟨⟨Z141,(R Z4041 u114 114),Z141,Z141⟩,Z1172,(R Z2005 u99 99),Z3292⟩,⟨(R Z472 u106 106),Z1389,Z2365,Z3563⟩,⟨(R u7 Z704 7),Z1509,(R (R Z2721 u49 49) u61 61),Z3823⟩,⟨Z952,Z1640,Z2862,Z3947⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4063,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1252 121),(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3321⟩,⟨Z550,Z1411,(R Z2432 u112 112),Z3611⟩,⟨(R u48 Z752 48),Z1532,Z2755,Z3864⟩,⟨Z1002,(R u100 (R Z1847 u99 99) 100),Z2910,Z3974⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4089,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1317 u122 122),(R u48 Z2242 48),Z3376⟩,⟨Z590,Z1431,Z2560,Z3708⟩,⟨(R u65 Z835 65),Z1560,Z2793,Z3886⟩,⟨Z1057,Z1886,(R (R Z3100 u122 122) u123 123),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4023,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1120 7),Z1958,(R u59 Z3228 59)⟩,⟨⟨Z421,Z4159,Z421,Z421⟩,Z1377,(R u48 Z2331 48),Z3491⟩,⟨(R u70 Z667 70),Z1488,(R u115 Z2680 115),Z3776⟩,⟨Z903,Z1589,(R u115 Z2839 115),Z3932⟩⟩,⟨⟨⟨Z188,Z4046,Z188,Z188⟩,Z1186,(R Z2034 u36 36),Z3299⟩,⟨(R Z500 u43 43),Z1393,(R u48 Z2384 48),Z3569⟩,⟨(R u71 Z720 71),Z1513,(R (R Z2726 u49 49) u61 61),Z3828⟩,⟨Z972,(R u65 Z1684 65),(R Z2881 u64 64),Z3952⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4072,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u121 Z1260 121),(R u107 Z2200 107),Z3331⟩,⟨Z557,Z1415,(R u48 Z2453 48),Z3617⟩,⟨Z777,Z1536,Z2760,Z3874⟩,⟨Z1013,(R u100 Z1851 100),(R u121 Z2944 121),Z3978⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4098,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1321 u122 122),(R u100 Z2269 100),Z3384⟩,⟨Z609,Z1456,(R u115 Z2624 115),Z3715⟩,⟨Z847,Z1565,(R Z2802 u114 114),Z3901⟩,⟨(R u6 Z1074 6),Z1895,Z3158,(R Z4002 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4009,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1091 70),(R u6 Z1921 6),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4135,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1354,(R (R Z2302 u41 41) u61 61),Z3403⟩,⟨Z622,(R Z1477 u125 125),(R (R u115 (R Z2644 u99 99) 115) u123 123),Z3739⟩,⟨Z860,Z1571,Z2809,Z3909⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4030,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1150 71),Z1979,Z3247⟩,⟨⟨(R u42 Z434 42),Z4164,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1382,(R u42 Z2336 42),Z3514⟩,⟨(R u70 Z676 70),Z1496,Z2691,Z3795⟩,⟨(R u115 Z931 115),Z1617,(R u115 Z2845 115),Z3938⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4054,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1207,(R u121 (R u107 Z2104 107) 121),(R Z3314 u112 112)⟩,⟨(R u107 Z510 107),Z1404,(R u107 Z2419 107),Z3591⟩,⟨(R u71 Z729 71),Z1519,(R Z2747 u125 125),Z3854⟩,⟨Z979,Z1699,Z2890,(R Z3965 u114 114)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4077,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1292 u25 25) u58 58),(R (R u107 (R Z2220 u99 99) 107) u123 123),Z3341⟩,⟨Z577,Z1420,(R (R u48 Z2461 48) u64 64),Z3663⟩,⟨(R (R Z814 u25 25) u49 49),Z1541,Z2766,Z3879⟩,⟨Z1039,(R Z1874 u5 5),Z3052,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1099 70),(R u70 Z1940 70),Z3200⟩,⟨⟨(R u65 Z396 65),Z4139,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1370 u123 123),(R Z2323 u125 125),Z3433⟩,⟨Z633,Z1481,Z2658,Z3759⟩,⟨Z882,Z1576,Z2820,Z3921⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4034,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1156 71),(R u71 Z1999 71),(R (R Z3260 u123 123) u125 125)⟩,⟨Z453,Z1386,(R u48 Z2343 48),Z3531⟩,⟨(R u7 Z688 7),Z1505,Z2703,Z3806⟩,⟨(R u115 Z942 115),Z1636,(R u115 Z2850 115),Z3944⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4060,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u121 Z1246 121),(R u42 Z2132 42),Z3318⟩,⟨Z521,Z1408,Z2424,Z3602⟩,⟨(R u48 Z746 48),Z1525,(R Z2752 u125 125),Z3861⟩,⟨Z999,(R (R (R Z1770 u36 36) u43 43) u51 51),Z2907,Z3971⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4086,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1307,(R u48 (R u42 Z2235 42) 48),Z3372⟩,⟨Z584,Z1427,(R u121 Z2531 121),Z3690⟩,⟨(R u65 Z830 65),Z1549,Z2783,Z3883⟩,⟨Z1048,Z1881,Z3096,Z3987⟩⟩⟩,⟨⟨⟨⟨Z35,Z4017,Z35,Z35⟩,Z1105,(R u70 Z1947 70),(R Z3208 u125 125)⟩,⟨⟨(R u65 Z408 65),(R Z4151 u114 114),(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1374 u123 123),(R Z2328 u125 125),Z3441⟩,⟨Z656,Z1485,(R (R Z2672 u36 36) u51 51),Z3763⟩,⟨(R Z897 u114 114),Z1584,Z2834,Z3929⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4043,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1174,Z2011,Z3294⟩,⟨(R Z473 u106 106),Z1390,(R (R Z2377 u106 106) u112 112),Z3564⟩,⟨(R u7 Z706 7),Z1510,(R (R Z2722 u49 49) u61 61),Z3825⟩,⟨Z962,(R u65 Z1673 65),Z2865,Z3948⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4064,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1255 121),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3325⟩,⟨Z552,Z1412,(R u48 Z2437 48),Z3613⟩,⟨(R u48 Z755 48),Z1533,Z2757,Z3866⟩,⟨Z1003,(R u100 (R Z1848 u99 99) 100),Z2911,Z3975⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4093,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1318 u122 122),(R u107 (R u100 Z2257 100) 107),Z3378⟩,⟨Z596,(R (R Z1450 u25 25) u61 61),(R (R Z2562 u49 49) u58 58),Z3710⟩,⟨(R u65 Z837 65),Z1561,Z2794,Z3897⟩,⟨(R u6 Z1060 6),Z1889,(R (R Z3101 u122 122) u123 123),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4025 u114 114),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1130 7),(R u7 Z1962 7),(R u59 Z3229 59)⟩,⟨⟨(R u42 Z425 42),Z4160,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1378,(R u48 Z2332 48),Z3500⟩,⟨(R u70 Z668 70),Z1491,(R u115 (R u100 Z2681 100) 115),Z3778⟩,⟨(R Z924 u51 51),(R Z1609 u64 64),Z2840,Z3933⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4047,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1187,(R u100 Z2038 100),Z3301⟩,⟨Z503,Z1394,(R u48 Z2385 48),Z3570⟩,⟨(R u71 Z721 71),Z1514,Z2729,Z3829⟩,⟨Z973,(R u65 Z1685 65),Z2882,Z3953⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4073,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u121 Z1261 121),(R u107 Z2203 107),Z3333⟩,⟨Z561,Z1416,(R (R u48 Z2456 48) u64 64),Z3619⟩,⟨(R Z787 u112 112),Z1537,Z2761,Z3875⟩,⟨Z1019,Z1852,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3979⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4099,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1322,Z2276,Z3385⟩,⟨Z612,Z1460,(R u115 Z2627 115),Z3733⟩,⟨Z849,Z1566,(R Z2804 u114 114),Z3902⟩,⟨(R u6 Z1076 6),(R Z1900 u69 69),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4005⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
