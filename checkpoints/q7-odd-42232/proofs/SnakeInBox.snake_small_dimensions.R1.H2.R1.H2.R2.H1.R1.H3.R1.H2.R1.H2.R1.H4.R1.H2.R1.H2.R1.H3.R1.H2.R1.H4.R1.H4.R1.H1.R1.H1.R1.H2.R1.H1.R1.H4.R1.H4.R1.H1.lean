import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2422356 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 11274616837) (lf 286725) (lf 286725)) (lf 92370185240710) (lf 111063963566275) (lf 7181459523)) (node (node (lf 9961593105864873607174) (lf 12080783412) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449485359) (lf 7315497035) (lf 1135037413930401964)) (node (node (lf 88520954929301) (lf 12482723894) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163456660) (lf 51132995624981) (lf 140754468831420)) (node (node (lf 14966595743) (lf 16107159664) (lf 14966595743) (lf 14966595743)) (lf 7084401006900703232156) (lf 123709890977949) (lf 3195179))) (node (node (node (lf 873787397950718084) (lf 15033171973) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 954875284611965060) (lf 16108036264)) (node (node (lf 1187977) (lf 1187942) (lf 1187977) (lf 1187977)) (lf 8781505959783715651750) (lf 8707854109071898132676) (lf 69826438324271)) (node (node (lf 102815008792731) (lf 12483084346) (lf 102815008792731) (lf 102815008792731)) (lf 34638710399019) (lf 1630359) (lf 141304157438144)) (node (lf 123708011454623) (lf 69823216705583) (lf 9298167940976408625308) (lf 3277119))) (node (node (node (lf 1237127) (lf 10201653272) (lf 1237127) (lf 1237127)) (lf 129204361715875) (lf 128107132035271) (lf 130857723322570)) (node (node (lf 10403111059) (lf 119856968712216) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 16040714443) (lf 62129655382064)) (node (node (lf 4093878299) (lf 123158724870216) (lf 4093878299) (lf 4093878299)) (lf 35738222026805) (lf 423388948615217178) (lf 3244301)) (node (lf 11476967587) (lf 35738289045536) (lf 14967070879) (lf 3342667))) (node (node (node (lf 9887797121271134814212) (lf 15033491552) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315365933) (lf 12175328513094859710530) (lf 68727060930637)) (node (node (lf 117110136348821) (lf 128654135607336) (lf 117110136348821) (lf 117110136348821)) (lf 3959840787) (lf 123709085556937) (lf 9445818463007429755056)) (node (node (lf 12684861589) (lf 131956025983066) (lf 12684861589) (lf 12684861589)) (lf 106115557187765) (lf 51133398294605) (lf 3162395)) (node (lf 774711505958748292) (lf 9445602264933595545760) (lf 141302345490593) (lf 3211631)))) (node (node (node (node (lf 548883) (lf 442373) (lf 548883) (lf 548883)) (lf 26940786663461) (lf 5704818755) (lf 7248560196)) (node (node (lf 1302663) (lf 12483436602) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 7315497029) (lf 69826572574827)) (node (node (lf 6789122479188201341064) (lf 14630469686) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34088551858198) (lf 51132995510293) (lf 1153060608667254972)) (node (lf 12819095703) (lf 9298023808193998979228) (lf 139103053766861) (lf 3178801))) (node (node (node (lf 303109) (lf 15704342533) (lf 303109) (lf 303109)) (lf 1400875) (lf 12027628456416746422278) (lf 59930565173323)) (node (node (lf 1204243) (lf 16107315312) (lf 1204243) (lf 1204243)) (lf 35737416605737) (lf 7449747535) (lf 110621361578709332567638062)) (node (node (lf 120409073885339) (lf 12483280954) (lf 120409073885339) (lf 120409073885339)) (lf 279256166205636634) (lf 696345) (lf 3195139)) (node (lf 123708011454617) (lf 96111964126363120197550110) (lf 69825498701903) (lf 3195205))) (node (node (node (lf 79791760533807327459983364) (lf 12080701492) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1053937981860438178) (lf 1044949476249747652) (lf 130857655943338)) (node (node (lf 46732801122323) (lf 131951596797976) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607917) (lf 8781650092566125297862) (lf 141303419347177)) (node (node (lf 6241394717) (lf 138551887888456) (lf 6241394717) (lf 6241394717)) (lf 68723570860085) (lf 122610379350171) (lf 3162383)) (node (lf 29139809902627) (lf 106115691389089) (lf 53332690051153) (lf 3277139))) (node (node (node (lf 1286277) (lf 15704580202) (lf 1286277) (lf 1286277)) (lf 15906218155) (lf 129206375243971) (lf 110016824881924623630434348)) (node (node (lf 30238247673875) (lf 12080037940) (lf 30238247673875) (lf 30238247673875)) (lf 29140480991253) (lf 8265082710607389065360) (lf 6577340466)) (node (node (lf 1302559) (lf 128657893703776) (lf 1302559) (lf 1302559)) (lf 103916399665325) (lf 68725718605853) (lf 3178785)) (node (lf 30239321546787) (lf 1597507) (lf 1013431976714698912) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 12885426181) (lf 1335429) (lf 1335429)) (lf 26391030824968) (lf 97926090784102505085681668) (lf 61029808365607)) (node (node (lf 1695903) (lf 13422960712) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 14832738507) (lf 62129856897103)) (node (node (lf 828750302635278472) (lf 16107044918) (lf 828750302635278472) (lf 828750302635278472)) (lf 106115288703129) (lf 120960574849172) (lf 8523595838)) (node (lf 53330676293663) (lf 35738356211759) (lf 123709890928797) (lf 3162419))) (node (node (node (lf 1351813) (lf 16912449541) (lf 1351813) (lf 1351813)) (lf 10994736874783114616866) (lf 13893165251) (lf 495455339820105802)) (node (node (lf 5570207763) (lf 1187966) (lf 5570207763) (lf 5570207763)) (lf 91880723694654925561987088) (lf 6375989319) (lf 131957436268718)) (node (node (lf 120409073868947) (lf 123158187999296) (lf 120409073868947) (lf 120409073868947)) (lf 103916399583387) (lf 1794139) (lf 3293443)) (node (lf 1335331) (lf 106115691405471) (lf 12913153249393756454942) (lf 3162439))) (node (node (node (lf 7379454313395251101828) (lf 12483354682) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3020251173) (lf 1044949476249747592) (lf 8389501035)) (node (node (lf 99516071190675) (lf 11274731560) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 62128917192781) (lf 141303419314385)) (node (node (lf 3394471143134332141588) (lf 14227914836) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 35738221977629) (lf 999920078253801626) (lf 3293455)) (node (lf 3020234789) (lf 106115557105825) (lf 53332689952801) (lf 3211615))) (node (node (node (lf 1679533) (lf 16912539772) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 129207314800843) (lf 139104127639757)) (node (node (lf 10268893331) (lf 116560312827956) (lf 10268893331) (lf 10268893331)) (lf 29140413874196) (lf 5704933443) (lf 8389492796)) (node (node (lf 6375612447) (lf 15704342630) (lf 6375612447) (lf 6375612447)) (lf 139100906021021) (lf 68725987057693) (lf 3195173)) (node (lf 56628540153895) (lf 5033746499) (lf 1153045214430625952) (lf 1089543)))) (node (node (node (node (lf 1597575) (lf 14227767301) (lf 1597575) (lf 1597575)) (lf 128105521160357) (lf 117111747322053) (lf 56631426072614)) (node (node (lf 139273) (lf 14630920282) (lf 139273) (lf 139273)) (lf 16040452267) (lf 15906513101) (lf 69826438324327)) (node (node (lf 50031738707987) (lf 109963645616186) (lf 50031738707987) (lf 50031738707987)) (lf 105565532881048) (lf 120960574849172) (lf 141304224555201)) (node (lf 106113677910173) (lf 69823350956063) (lf 139103053717661) (lf 3244349))) (node (node (node (lf 188423) (lf 139271) (lf 188423) (lf 188423)) (lf 102815948431523) (lf 5436416071) (lf 495454789460115498)) (node (node (lf 5570256915) (lf 102264782405656) (lf 5570256915) (lf 5570256915)) (lf 97318524526761) (lf 14966989007) (lf 62129856946225)) (node (node (lf 981886983818403986) (lf 138551351017536) (lf 981886983818403986) (lf 981886983818403986)) (lf 855787295844155546) (lf 51133398278171) (lf 3211529)) (node (lf 3422871587) (lf 105015844126878) (lf 123710025195679) (lf 3342663))) (node (node (node (lf 368645) (lf 14227767303) (lf 368645) (lf 368645)) (lf 4094042157) (lf 50033081278531) (lf 68726792478765)) (node (node (lf 117110136283283) (lf 116559507521576) (lf 117110136283283) (lf 117110136283283)) (lf 3959873587) (lf 114912858317001) (lf 9445818464107210014896)) (node (node (lf 14832345243) (lf 14228111444) (lf 14832345243) (lf 14832345243)) (lf 68723570810925) (lf 1810525) (lf 3277077)) (node (lf 95119098552483) (lf 141300197695665) (lf 141302345490653) (lf 3178861))) (node (node (node (lf 647185) (lf 10201735192) (lf 647185) (lf 647185)) (lf 1433647) (lf 1053962173398221003) (lf 1135039063399416012)) (node (node (lf 1253401) (lf 128654940913716) (lf 1253401) (lf 1253401)) (lf 103366442524836) (lf 12470404363979179180050) (lf 141304224653501)) (node (node (lf 6375596055) (lf 131957099724906) (lf 6375596055) (lf 6375596055)) (lf 139101174472877) (lf 105181121531399715324264476) (lf 3227943)) (node (lf 88858040197222780681601030) (lf 3615931174303144902723) (lf 811043) (lf 1089553))))) (node (node (node (node (node (lf 155655) (lf 11275378728) (lf 155655) (lf 155655)) (lf 95668787273862) (lf 1613893) (lf 7181459491)) (node (node (lf 1302673) (lf 442385) (lf 1302673) (lf 1302673)) (lf 3154468903) (lf 5436448837) (lf 1135039063399170220)) (node (node (lf 84122774184073) (lf 12885426230) (lf 84122774184073) (lf 84122774184073)) (lf 34638307680295) (lf 46734814781461) (lf 140754468700348)) (node (node (lf 10671579287) (lf 16912466044) (lf 10671579287) (lf 10671579287)) (lf 9298023808194401697964) (lf 121510733455565) (lf 3244331))) (node (node (node (lf 1089541) (lf 15033475168) (lf 1089541) (lf 1089541)) (lf 8560118005452542083208) (lf 1630279) (lf 15638003880)) (node (node (lf 1319057) (lf 15704342545) (lf 1319057) (lf 1319057)) (lf 1450033) (lf 1695823) (lf 69826438291535)) (node (node (lf 120407194837147) (lf 128655343566906) (lf 120407194837147) (lf 120407194837147)) (lf 34638710399003) (lf 14899789974) (lf 141303352131776)) (node (lf 106113677893785) (lf 69823216705567) (lf 1826911) (lf 3309887))) (node (node (node (lf 1368199) (lf 11274616839) (lf 1368199) (lf 1368199)) (lf 129205167055019) (lf 128106595147913) (lf 130857723322538)) (node (node (lf 84672462880915) (lf 123155503644696) (lf 84672462880915) (lf 84672462880915)) (lf 132504104607919) (lf 14966972615) (lf 141303419363561)) (node (node (lf 6241361947) (lf 13422608456) (lf 6241361947) (lf 6241361947)) (lf 68723839311931) (lf 414381199000682522) (lf 3260685)) (node (lf 11476983971) (lf 35738154827808) (lf 1008928926708908190) (lf 3178833))) (node (node (node (lf 1286289) (lf 835591) (lf 1286289) (lf 1286289)) (lf 11879686315) (lf 120410416455883) (lf 68727060930605)) (node (node (lf 6641530511650192507012) (lf 131952670539816) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 92484965266054652776169490) (lf 132505178579145) (lf 811091)) (node (node (lf 14832345237) (lf 138553095848026) (lf 14832345237) (lf 14832345237)) (lf 106115557187757) (lf 68725718605909) (lf 3195163)) (node (lf 810740302977712260) (lf 9445602264933595480224) (lf 141302345474257) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 1089590) (lf 548899) (lf 548899)) (lf 26391030841380) (lf 5167980613) (lf 7248560164)) (node (node (lf 1433735) (lf 12885426193) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 7315628109) (lf 62129856929871)) (node (node (lf 720660063086346376) (lf 15033172022) (lf 720660063086346376) (lf 720660063086346376)) (lf 30239925518358) (lf 414377900465750036) (lf 69826438225983)) (node (lf 14966579351) (lf 1564735) (lf 139103053766813) (lf 3211569))) (node (node (node (lf 565253) (lf 15704563818) (lf 565253) (lf 565253)) (lf 58827831877675) (lf 12027736546106405347334) (lf 59930565173291)) (node (node (lf 1543675923) (lf 16912449553) (lf 1543675923) (lf 1543675923)) (lf 62125695672361) (lf 5302214727) (lf 132507192090831)) (node (node (lf 102815008776339) (lf 109964048269376) (lf 102815008776339) (lf 102815008776339)) (lf 270248416591036442) (lf 794697) (lf 3219847)) (node (lf 7084274890716363292816) (lf 96114251527134608856825886) (lf 69825498701855) (lf 3227973))) (node (node (node (lf 110512261243017) (lf 442375) (lf 110512261243017) (lf 110512261243017)) (lf 1053944578930204834) (lf 936859236700815496) (lf 1941613)) (node (node (lf 46732801155093) (lf 138548666662936) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607913) (lf 1712209) (lf 132507057856721)) (node (node (lf 4093878293) (lf 13422805064) (lf 4093878293) (lf 4093878293)) (lf 68723570860077) (lf 121510733373595) (lf 3211535)) (node (lf 2751766563) (lf 141300197744825) (lf 53332690051105) (lf 3195229))) (node (node (node (lf 1417349) (lf 16107044871) (lf 1417349) (lf 1417349)) (lf 11879686309) (lf 129207314784459) (lf 139104396091627)) (node (node (lf 30238650343447) (lf 102266661453876) (lf 30238650343447) (lf 30238650343447)) (lf 33538661720085) (lf 8855378520966094717072) (lf 2072701)) (node (node (lf 2214846491) (lf 131956428636256) (lf 2214846491) (lf 2214846491)) (lf 103916399665309) (lf 68725987057749) (lf 3211553)) (node (lf 56627600613411) (lf 4765294659) (lf 1153045214564941984) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 12885991488) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 112713432342723) (lf 61029808136231)) (node (node (lf 1695919) (lf 14227767313) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 15906480331) (lf 62129856897071)) (node (node (lf 828750302635262088) (lf 16912449590) (lf 828750302635262088) (lf 828750302635262088)) (lf 101716973658265) (lf 14765695124) (lf 69826371108926)) (node (lf 53330676293661) (lf 35738356211743) (lf 139103322218701) (lf 3195187))) (node (node (node (lf 1613957) (lf 16912523388) (lf 1613957) (lf 1613957)) (lf 10994736881380318609451) (lf 927851487757353094) (lf 495455339820105770)) (node (node (lf 1812127763) (lf 92369177608216) (lf 1812127763) (lf 1812127763)) (lf 91882494582086001678942224) (lf 7449731143) (lf 131957436039342)) (node (node (lf 837756402579759250) (lf 12885737536) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911211163) (lf 52233044189267) (lf 3326211)) (node (lf 2617548835) (lf 105565935583406) (lf 12913288357932668928030) (lf 3211591))) (node (node (node (lf 237585) (lf 12886007872) (lf 237585) (lf 237585)) (lf 4094009387) (lf 1044949476249731208) (lf 7315742797)) (node (node (lf 117108257235091) (lf 102265856147496) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 62128917192777) (lf 141303419314353)) (node (node (lf 10805813403) (lf 128657088397396) (lf 10805813403) (lf 10805813403)) (lf 68723839311925) (lf 122060556427418) (lf 3326223)) (node (lf 3557105701) (lf 141300197728433) (lf 53332555735073) (lf 3277151))) (node (node (node (lf 918828892453732484) (lf 1032199) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218149) (lf 129207314768067) (lf 139104127639725)) (node (node (lf 10671562903) (lf 119858847760436) (lf 10671562903) (lf 10671562903)) (lf 270245118056103956) (lf 5704933395) (lf 8389361724)) (node (node (lf 2080595991) (lf 16107044966) (lf 2080595991) (lf 2080595991)) (lf 106115557138605) (lf 68725718556749) (lf 3227941)) (node (lf 56628003266595) (lf 5570617411) (lf 843875) (lf 1106053)))) (node (node (node (node (lf 1335443) (lf 14228168788) (lf 1335443) (lf 1335443)) (lf 128104447385737) (lf 918844288368394372) (lf 60480052314150)) (node (node (lf 270353) (lf 15033171985) (lf 270353) (lf 270353)) (lf 12819226791) (lf 14832738501) (lf 61030076833871)) (node (node (lf 10404224882845128286226) (lf 116560715481146) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716906541208) (lf 1827015) (lf 141303419248833)) (node (lf 123705863954589) (lf 34638576148527) (lf 8265136760400524181660) (lf 3277117))) (node (node (node (lf 319495) (lf 1187847) (lf 319495) (lf 319495)) (lf 129204227498147) (lf 44535120437257) (lf 131407546245291)) (node (node (lf 3025491222364862709779) (lf 105563317338136) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 106114751783085) (lf 16040730831) (lf 62129789829200)) (node (node (lf 1286173) (lf 12885934144) (lf 1286173) (lf 1286173)) (lf 103366643761306) (lf 52232909905947) (lf 3227913)) (node (lf 6644129827) (lf 1581121) (lf 15101321423) (lf 3162443))) (node (node (node (lf 368669) (lf 14228185172) (lf 368669) (lf 368669)) (lf 7315267629) (lf 58829979639883) (lf 8389533805)) (node (node (lf 99516339658901) (lf 119858042454056) (lf 99516339658901) (lf 99516339658901)) (lf 3691405347) (lf 123709085573321) (lf 8892402629997261095088)) (node (node (lf 10805813397) (lf 123159932829786) (lf 10805813397) (lf 10805813397)) (lf 68723570810909) (lf 53332555817045) (lf 3211543)) (node (lf 99517145063587) (lf 141300197630113) (lf 123710025212065) (lf 3195245))) (node (node (node (lf 253959) (lf 11274616849) (lf 253959) (lf 253959)) (lf 3288719403) (lf 1679437) (lf 1135039063399415980)) (node (node (lf 2214797335) (lf 131953475846196) (lf 2214797335) (lf 2214797335)) (lf 103366442524820) (lf 1744981) (lf 141304224522429)) (node (node (lf 6375858207) (lf 138554169589866) (lf 6375858207) (lf 6375858207)) (lf 139101174472861) (lf 123709890978005) (lf 3309863)) (node (lf 88859811084653856798556166) (lf 13356277955) (lf 7181492323) (lf 1187973))))) (node (node (node (node (node (lf 286727) (lf 12080021509) (lf 286727) (lf 286727)) (lf 95668720124038) (lf 4899512387) (lf 7315677221)) (node (node (lf 1433745) (lf 1187894) (lf 1433745) (lf 1433745)) (lf 4228243499) (lf 6241787981) (lf 1957999)) (node (node (lf 88520954929289) (lf 13422362678) (lf 88520954929289) (lf 88520954929289)) (lf 30239992635415) (lf 6241820741) (lf 1153060608667254972)) (node (lf 12819095707) (lf 9298023808194401697948) (lf 139103053766869) (lf 3260715))) (node (node (node (lf 73733) (lf 835589) (lf 73733) (lf 73733)) (lf 8560118009301034123400) (lf 56629748359235) (lf 1925227)) (node (node (lf 1450129) (lf 15704662122) (lf 1450129) (lf 1450129)) (lf 35737416622121) (lf 5436465223) (lf 69826438291503)) (node (node (lf 102814874558611) (lf 131953878499386) (lf 102814874558611) (lf 102814874558611)) (lf 34638576115755) (lf 794709) (lf 3162371)) (node (lf 123705863938201) (lf 69823216672815) (lf 69825498701915) (lf 3350935))) (node (node (node (lf 1630343) (lf 11275395112) (lf 1630343) (lf 1630343)) (lf 129205167022243) (lf 128107132035269) (lf 1071986469458493610)) (node (node (lf 1220629) (lf 10201382936) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 16040714439) (lf 132507192074449)) (node (node (lf 2214830101) (lf 128656283091016) (lf 2214830101) (lf 2214830101)) (lf 33539064504365) (lf 423388398255423514) (lf 3293453)) (node (lf 93469629776035) (lf 141300197744829) (lf 1843297) (lf 3211601))) (node (node (node (lf 1417361) (lf 1106022) (lf 1417361) (lf 1417361)) (lf 11611234469) (lf 129206509478091) (lf 8389501005)) (node (node (lf 7822122132367603810436) (lf 138549740404776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482805) (lf 132506252353741) (lf 811059)) (node (node (lf 14832607389) (lf 14630764634) (lf 14832607389) (lf 14832607389)) (lf 106115557187741) (lf 51133398294557) (lf 3244315)) (node (lf 810742502000967812) (lf 9445602264933327044768) (lf 123709890896033) (lf 3309935)))) (node (node (node (node (lf 9518817198302440767492) (lf 12482723845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542538801160) (lf 5704851525) (lf 6577225764)) (node (node (lf 1695879) (lf 12886089792) (lf 1695879) (lf 1695879)) (lf 7449600047) (lf 14027432139) (lf 62129856929839)) (node (node (lf 828750302635278484) (lf 835638) (lf 828750302635278484) (lf 828750302635278484)) (lf 34088551759894) (lf 121510330671253) (lf 8523726942)) (node (lf 14966841503) (lf 35738356244535) (lf 123709890928845) (lf 3244337))) (node (node (node (lf 1122437) (lf 16107044869) (lf 1122437) (lf 1122437)) (lf 58827831894059) (lf 13490512067) (lf 61030076801099)) (node (node (lf 1812111379) (lf 16912621692) (lf 1812111379) (lf 1812111379)) (lf 62126769446957) (lf 6375989323) (lf 132507192090799)) (node (node (lf 120407194820755) (lf 116561118134336) (lf 120407194820755) (lf 120407194820755)) (lf 279255615845777434) (lf 794649) (lf 3227907)) (node (lf 8264866511433774596240) (lf 96114251522628260181950494) (lf 69825364451407) (lf 3293509))) (node (node (node (lf 6198790635083801870468) (lf 1105974) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 8560226109437932765320) (lf 7584194667)) (node (node (lf 46732801187861) (lf 10201579544) (lf 46732801187861) (lf 46732801187861)) (lf 7084346957107568115856) (lf 62127843434569) (lf 141303419347153)) (node (node (lf 6241361941) (lf 119860995244116) (lf 6241361941) (lf 6241361941)) (lf 68723570860061) (lf 122610245001371) (lf 3244303)) (node (lf 3557072931) (lf 141300197744801) (lf 6510338129) (lf 3277149))) (node (node (node (lf 1417373) (lf 16107233392) (lf 1417373) (lf 1417373)) (lf 12685025453) (lf 120410416439491) (lf 132507057873101)) (node (node (lf 10256524826167014998022) (lf 105565196386356) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 32988906012708) (lf 8855446076609906966672) (lf 68726792364093)) (node (node (lf 2214846487) (lf 138553498501216) (lf 2214846487) (lf 2214846487)) (lf 139100906021045) (lf 53332555767837) (lf 3277089)) (node (lf 30239724216359) (lf 5033730115) (lf 9445746397716005126304) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 13422362629) (lf 1204359) (lf 1204359)) (lf 128104447402149) (lf 117111478853827) (lf 60480052543558)) (node (node (lf 927837191354318982) (lf 14228267092) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 14027432133) (lf 69826572574799)) (node (node (lf 1269787) (lf 1032246) (lf 1269787) (lf 1269787)) (lf 106115288604825) (lf 14295793812) (lf 141304224686305)) (node (lf 53330676293657) (lf 69823350956087) (lf 139103322218653) (lf 3178813))) (node (node (node (lf 1105927) (lf 1032197) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 1646665) (lf 495455339819909162)) (node (node (lf 5570224147) (lf 98966247473176) (lf 5570224147) (lf 5570224147)) (lf 91882494649641645491191824) (lf 7449862223) (lf 131407344681134)) (node (node (lf 981871590655615122) (lf 128655746220096) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466222637226) (lf 52233044189259) (lf 3350935)) (node (lf 2885984291) (lf 105565935583390) (lf 15101321435) (lf 3227975))) (node (node (node (lf 368657) (lf 13422362631) (lf 368657) (lf 368657)) (lf 7315234859) (lf 1663051) (lf 7315742765)) (node (node (lf 99516339626131) (lf 105564391079976) (lf 99516339626131) (lf 99516339626131)) (lf 3557187619) (lf 101553310987325458780586000) (lf 132506789224625)) (node (node (lf 10537361557) (lf 131955623329876) (lf 10537361557) (lf 10537361557)) (lf 68723839311917) (lf 120960977551514) (lf 3195157)) (node (lf 3557138469) (lf 141300197728417) (lf 436900847076114464) (lf 3318163))) (node (node (node (lf 253969) (lf 1106046) (lf 253969) (lf 253969)) (lf 15906349229) (lf 981897982156300482) (lf 139104396091597)) (node (node (lf 10671546515) (lf 123157382692916) (lf 10671546515) (lf 10671546515)) (lf 32988905898004) (lf 6107586627) (lf 68726725247036)) (node (node (lf 4228112411) (lf 16912449638) (lf 4228112411) (lf 4228112411)) (lf 106115557138589) (lf 68725718556701) (lf 3309861)) (node (lf 56628540137507) (lf 5570650179) (lf 876643) (lf 139269)))) (node (node (node (node (lf 1597587) (lf 14630469637) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 954873085387358340) (lf 132506789159081)) (node (node (lf 401425) (lf 15033573472) (lf 401425) (lf 401425)) (lf 16040452263) (lf 15906480325) (lf 61030076833839)) (node (node (lf 10404368998033204142098) (lf 119859250413626) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105565532782744) (lf 14966907031) (lf 141304157569248)) (node (lf 106113677910169) (lf 34638576148511) (lf 9298167940976811278492) (lf 3309885))) (node (node (node (lf 581639) (lf 1105937) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 128106595147973) (lf 130307900137643)) (node (node (lf 10134659219) (lf 109961363914776) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 13893198023) (lf 62129789829168)) (node (node (lf 2214830107) (lf 116561655005256) (lf 2214830107) (lf 2214830107)) (lf 104466155389082) (lf 423388948615282762) (lf 3178765)) (node (lf 3615787041520735256611) (lf 35738289143856) (lf 15101321375) (lf 3195211))) (node (node (node (lf 630813) (lf 14630838362) (lf 630813) (lf 630813)) (lf 4094009381) (lf 58829979607107) (lf 7584194637)) (node (node (lf 117108525703317) (lf 123156577386536) (lf 117108525703317) (lf 117108525703317)) (lf 3691405331) (lf 132505178595529) (lf 9445818464107209818288)) (node (node (lf 12684894365) (lf 14630568026) (lf 12684894365) (lf 12684894365)) (lf 95507501207548606221221916) (lf 68725987057755) (lf 3227927)) (node (lf 99517413499043) (lf 7121298999747529801888) (lf 141302345490641) (lf 3309933))) (node (node (node (lf 385055) (lf 11275477032) (lf 385055) (lf 385055)) (lf 3288719399) (lf 5167996997) (lf 1080994218401956012)) (node (node (lf 18143619751945) (lf 138550545711156) (lf 18143619751945) (lf 18143619751945)) (lf 101167217803412) (lf 5704933397) (lf 139104127525053)) (node (node (lf 10805829787) (lf 15704506474) (lf 10805829787) (lf 10805829787)) (lf 139100905971885) (lf 123709890977997) (lf 3326247)) (node (lf 88859811120685952352403462) (lf 13624713411) (lf 6913024067) (lf 10200743941))))) (node (node (node (node (node (lf 286739) (lf 12080685108) (lf 286739) (lf 286739)) (lf 1384489) (lf 5167947843) (lf 6644342821)) (node (node (lf 1695889) (lf 12482723857) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 6241755205) (lf 62129856929895)) (node (node (lf 88520954912905) (lf 14227767350) (lf 88520954912905) (lf 88520954912905)) (lf 34088551858214) (lf 6241820693) (lf 139104060407996)) (node (lf 14966579355) (lf 9298023808194401632412) (lf 121510733455517) (lf 3309867))) (node (node (node (lf 172037) (lf 1089638) (lf 172037) (lf 172037)) (lf 8560118009301034107016) (lf 56630151028807) (lf 61030211084363)) (node (node (lf 1712273) (lf 16107044881) (lf 1712273) (lf 1712273)) (lf 62126769446959) (lf 6376005711) (lf 110620845065368920025317422)) (node (node (lf 120407060603027) (lf 138550948364346) (lf 120407060603027) (lf 120407060603027)) (lf 279256166205636650) (lf 696393) (lf 3187075)) (node (lf 123708011454621) (lf 69823216672799) (lf 53332690034719) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 12080021511) (lf 40134926082057) (lf 40134926082057)) (lf 837765199746654370) (lf 128106595131529) (lf 129758144315562)) (node (node (lf 29138736029715) (lf 128653061865496) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833321) (lf 16040845519) (lf 132507192074417)) (node (node (lf 4093911069) (lf 131954818023496) (lf 4093911069) (lf 4093911069)) (lf 33539064504349) (lf 122610379350219) (lf 3326221)) (node (lf 1351717) (lf 106115691389105) (lf 6510338141) (lf 3342673))) (node (node (node (lf 1679505) (lf 15704342535) (lf 1679505) (lf 1679505)) (lf 12684992683) (lf 120410282221763) (lf 8389500973)) (node (node (lf 1237015) (lf 11275321384) (lf 1237015) (lf 1237015)) (lf 33538661834789) (lf 132506252353737) (lf 679987)) (node (node (lf 8117414157133615939732) (lf 15033221216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472891) (lf 68725718605901) (lf 3277083)) (node (lf 1368103) (lf 9445602263833815416992) (lf 1153045214564942032) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 12483338298) (lf 1204357) (lf 1204357)) (lf 26391030841352) (lf 5704884293) (lf 7248314404)) (node (node (lf 1433759) (lf 13422362641) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 13758980293) (lf 69826572574823)) (node (node (lf 828746454143238280) (lf 15704342582) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115288703145) (lf 14765695172) (lf 8523726910)) (node (lf 1318945) (lf 69823350956091) (lf 139103322218709) (lf 3309873))) (node (node (node (lf 1220741) (lf 16107217008) (lf 1220741) (lf 1220741)) (lf 10994520702001000833058) (lf 13893181639) (lf 61030076801067)) (node (node (lf 3422724115) (lf 1032209) (lf 3422724115) (lf 3422724115)) (lf 62126769446953) (lf 7449731147) (lf 131957436268750)) (node (node (lf 120409073901723) (lf 119859653066816) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559963) (lf 598041) (lf 3260675)) (node (lf 8265006124671624773776) (lf 106115691405487) (lf 69825364451359) (lf 3342661))) (node (node (node (lf 7379382255801213173892) (lf 12482723847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288703019) (lf 1044945627757707400) (lf 68727060930667)) (node (node (lf 83418980732527781374738436) (lf 98967321215016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8855234388183685070992) (lf 62128917192783) (lf 132507057660081)) (node (node (lf 6241624093) (lf 123159530176596) (lf 6241624093) (lf 6241624093)) (lf 35738221977645) (lf 122060556427466) (lf 3260687)) (node (lf 29140078370853) (lf 141300197728441) (lf 6510338081) (lf 3342685))) (node (node (node (lf 1679517) (lf 16912449543) (lf 1679517) (lf 1679517)) (lf 15906250925) (lf 129206509461699) (lf 132507057873069)) (node (node (lf 87421443301523) (lf 109963242962996) (lf 87421443301523) (lf 87421443301523)) (lf 32988906012692) (lf 6107603027) (lf 8389492828)) (node (node (lf 4228128799) (lf 15033417824) (lf 4228128799) (lf 4228128799)) (lf 139100906021037) (lf 68725987057741) (lf 3178789)) (node (lf 56628003282983) (lf 5570601027) (lf 1153045214564843680) (lf 1105925)))) (node (node (node (node (lf 1335431) (lf 13422862408) (lf 1335431) (lf 1335431)) (lf 128104984289445) (lf 117111747289283) (lf 60480052543526)) (node (node (lf 1187857) (lf 14630469649) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 14832771277) (lf 69826572574767)) (node (node (lf 50031738724379) (lf 105565599039546) (lf 50031738724379) (lf 50031738724379)) (lf 105565532881064) (lf 120960574849172) (lf 141304224686273)) (node (lf 87046200935750735069642768) (lf 69823350956079) (lf 139103053717709) (lf 3195197))) (node (node (node (lf 73735) (lf 1089662) (lf 73735) (lf 73735)) (lf 129204361732267) (lf 40136939708425) (lf 486447590205374506)) (node (node (lf 3422773267) (lf 10200989720) (lf 3422773267) (lf 3422773267)) (lf 91882494649641645356941328) (lf 14027448523) (lf 1974385)) (node (node (lf 981886983952629915) (lf 131954281152576) (lf 981886983952629915) (lf 981886983952629915)) (lf 104466222637210) (lf 52233044189211) (lf 3178761)) (node (lf 2886000675) (lf 105565935485086) (lf 123710025195727) (lf 3293511))) (node (node (node (lf 630801) (lf 13422878792) (lf 630801) (lf 630801)) (lf 3288703013) (lf 58829979623499) (lf 68726792478797)) (node (node (lf 117108525670547) (lf 109962437656616) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 101553901283135817486237712) (lf 9445818464107210014928)) (node (node (lf 12684861595) (lf 138552693194836) (lf 12684861595) (lf 12684861595)) (lf 68723839311901) (lf 122060489179290) (lf 3227925)) (node (lf 88253503491431971867082756) (lf 106115288670369) (lf 123710025212113) (lf 3342687))) (node (node (node (lf 385041) (lf 10200743953) (lf 385041) (lf 385041)) (lf 8707709976289488486564) (lf 1053955576194228418) (lf 139104396091565)) (node (node (lf 711652314142883974) (lf 12080431156) (lf 711652314142883974) (lf 711652314142883974)) (lf 103915996881045) (lf 6107586579) (lf 141304224653533)) (node (node (lf 6375596059) (lf 1032294) (lf 6375596059) (lf 6375596059)) (lf 139101174472885) (lf 105180088500219139439820828) (lf 3211559)) (node (lf 56628540203047) (lf 6644392003) (lf 811075) (lf 1187845)))) (node (node (node (node (lf 1597603) (lf 14630821978) (lf 1597603) (lf 1597603)) (lf 8560118009301034123428) (lf 954875284410613892) (lf 16108036296)) (node (node (lf 663569) (lf 835601) (lf 663569) (lf 663569)) (lf 16040583343) (lf 15906611405) (lf 69826438324303)) (node (node (lf 10404369013426501156891) (lf 123157785346106) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1531963) (lf 1826967) (lf 141304157569216)) (node (lf 123705863954585) (lf 69823216705591) (lf 9298154428528259072156) (lf 3211583))) (node (node (node (lf 1122439) (lf 1187975) (lf 1122439) (lf 1122439)) (lf 102816082649251) (lf 110514274869385) (lf 131407411765419)) (node (node (lf 10403094675) (lf 116558433779736) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 14966972619) (lf 62129789599792)) (node (node (lf 1946378261) (lf 119860189937736) (lf 1946378261) (lf 1946378261)) (lf 1548349) (lf 423388948615282714) (lf 3195149)) (node (lf 11208532131) (lf 35738289143840) (lf 14967070927) (lf 3293515))) (node (node (node (lf 630829) (lf 15033171975) (lf 630829) (lf 630829)) (lf 7315234853) (lf 12175256455500821782594) (lf 7584194605)) (node (node (lf 117110136316053) (lf 11275124776) (lf 117110136316053) (lf 117110136316053)) (lf 3959840803) (lf 132506252353743) (lf 9445818464106941382832)) (node (node (lf 14832378013) (lf 128657491050586) (lf 14832378013) (lf 14832378013)) (lf 95509714830349899919622172) (lf 53332555816989) (lf 3277079)) (node (lf 99517413531813) (lf 9445602264933595545776) (lf 123710025113761) (lf 3342701))) (node (node (node (lf 647199) (lf 12080021521) (lf 647199) (lf 647199)) (lf 4228259887) (lf 6241755211) (lf 9298240007368015970476)) (node (node (lf 2214797333) (lf 12080627764) (lf 2214797333) (lf 2214797333)) (lf 103366241058964) (lf 51132995625029) (lf 140754468831452)) (node (node (lf 10805829783) (lf 138554572243056) (lf 10805829783) (lf 10805829783)) (lf 139100905971869) (lf 139103322218715) (lf 3162411)) (node (lf 96218610196643) (lf 13624729795) (lf 6913024035) (lf 10201636888))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbf24c2c0df0a29 0xff4320498783b6 0x262e3a580809313 0x20439487ed0e95) (w 0x7d40fb898d801a 0x26461a986f0931f 0xe7c38749938cb6 0x265e1b08336932b)) (q (w 0x2666339867100e5 0x1eec4cdc7eb0f85 0x266e4cd8748933b 0x18439287eb0e79) (w 0x191a4d0c00d133f 0x1c9400649a388e6 0x269639380c90e4b 0x1844d3c72b0e7d))) (q (q (w 0x1ca4d5c74b1353 0x190c32482750926 0x26be1b88998935b 0x267a4d8c58900e5) (w 0x324cfc00d03aa 0x7c418349b38e52 0x26de1d88336936b 0x154a4dcc1310aa5)) (q (w 0x18324ddc337031a 0x8d419c49bd8806 0x270624986fe937f 0x270e249826900e5) (w 0x2524e2c5f50c71 0x119c2368073046a 0x2524e3c129025e 0x8e411f807308c6)))) (q (q (q (w 0x4c409789c70042 0x194431849c78252 0x71c17f49c98bea 0x17d432686329397) (w 0x273e1228648939b 0x27463dd87eb0f4d 0x324e9c27b045d 0x275639587290bee)) (q (w 0x1824e0c4911381 0x182a4ebc6610cc6 0xd2417649d98be6 0x1f8c3c249db85a6) (w 0x13bc40c47858ece 0x1ed63f487b493bb 0x16f42f749df8e9a 0xa401382f093c3))) (q (q (w 0x1de63f4877893c7 0x18524f2c5f30c19 0x15743794427884e 0x27a61bc807293cf) (w 0xf9a4f5c57b0aa5 0x139c2f749ed8596 0x27c62d2871093df 0x1bfa4f9c5a30e21)) (q (w 0x105c28749f58b2e 0x16fc238855693ef 0x27ee1a186f293f3 0xf924fec36d066d) (w 0x196c4ec49ff8596 0x1d8e3f687629403 0x280e040811d0e96 0x281638884b50e1d))))) (q (q (q (q (w 0x143a3b0c7eb0ec1 0x28262c68a078832 0x1ca505c68f0e1d 0x168c3864a0d8cee) (w 0x12a6254870c941f 0x252508c4230c29 0x1a3c30b4a138536 0x17cc30c4a158be6)) (q (w 0x28662f98614942f 0x19d45064a1b8d1e 0xac01489e4943b 0x2886351870c943f) (w 0x108c511c5a30a45 0x289e1bb8702944b 0x2092514c2d105e1 0x4c42ab4a2b943e))) (q (q (w 0x28be1a48328945b 0x1cd604087350ea5 0x1d4e18782cb07b9 0x27b2518c36105f1) (w 0xc3c4ff49ed861e 0x12a625384a89467 0x1e5a51ac65b0de1 0x1f8c3d047978fda)) (q (w 0x1e8604083a90e9e 0x1c4251bc5cf0781 0xe543874a39872a 0x28f632888289477) (w 0x88a51fc6850e19 0x127c5064a4183fe 0x168c51c4a0d82be 0x29161bb82fa9487)))) (q (q (q (w 0x291e18a81a90221 0xf8a4d8c58b1361 0x26c2524c17f0312 0x292e37f870106f2) (w 0x1cc526c37b0e05 0x292c33b86751362 0x294624d841e949f 0x127c03985950d01)) (q (w 0x69c2ca85ea94a7 0x27a61bd89e894ab 0x1c0c38085991439 0x27a433a89f494af) (w 0xe0a4fac71714ae 0x107a1c1c38500da 0x1eea1c2c3fd091e 0x1f543f247bb8fd6))) (q (q (w 0x296604086a70ea2 0x1bca52dc40d0c11 0x19443774a5d86a6 0xe2c19f83e294bf) (w 0x1c96393872494c3 0x1c92393c38b0669 0x1cf40304a6385ae 0xb4c1a082ec94cb)) (q (w 0x29a61a083be94cf 0x6460c883930781 0x2642535c6991475 0x120422f4a6d8ca2) (w 0xc22537c6390c66 0x26ac0404a7185a2 0x1cac20489b29357 0x1ca63f687288e57)))))) (q (q (q (q (q (w 0x17d44d9c64d0c11 0x29d632886f094e7 0x17d4329840f0c11 0x29e60f8861894ef) (w 0x145a53dc64b0e0d 0xe341844a7d8806 0x2a062d1854e94ff 0x185a541c40b0c11)) (q (w 0x1a6430b4a858d0a 0xf8c1b38888950f 0xc22544c38b073e 0x1a6430a4a8b85b2) (w 0x2a3e1c789f0951b 0x1c32548c5f50c15 0x15fc3814a938d12 0x2a5e19f8706952b))) (q (q (w 0x185254cc38b0e21 0xabc35e4a9b8d0a 0x2a7e0e982f0953b 0xbd2550c1d313c9) (w 0xcfc3794aa383a6 0x18640f8887c954b 0x2aa61a08328954f 0x2aae2f981f50c2d)) (q (w 0x18c2d085b50b3d 0x14a443c4aad80ce 0xe2c1bb83e2955f 0x28c51c8711111a) (w 0x22c444285a3014a 0x2292558c5d9155a 0x2ad63448ab38c82 0xcdc37e86dd1152)))) (q (q (q (w 0x1a141c5838f1112 0x1c34388811508aa 0x29c052853f0a7a 0x176455685a30ab2) (w 0x16d444c889509de 0x2ace3428ab2956f 0x1ba438684550c5a 0x18b627785a30a7a)) (q (w 0x18b437e8a9907c5 0x168c2ac80a50146 0x22642ec8aad112a 0x223444282d10b6a) (w 0x22c45588881156e 0x2ab60f886168c5b 0x2252558c64b0c11 0x1a3c3864ab78a4a))) (q (q (w 0x2aee19b88889573 0x18b455bcab71139 0x2af6201844a8c5b 0x145255fc1d313b1) (w 0x37c18e4ac18806 0x3145604317862e 0x2a6e2118a9a9587 0x2232562c2d105d9)) (q (w 0x14b443c4ac787c6 0x1a1c2fd86149593 0x2b36286844a9597 0x28408881130a3a) (w 0x2b3e31680a70146 0x170a568c1d305d9 0x21c04185850b1e 0xcfc1ee462d8c5a))))) (q (q (q (q (w 0x2b3c4484ad38716 0x2b3e296852b10f2 0xf3c388839f1575 0x168c3908acf0796) (w 0x2274442862d1162 0x20c2ec85c30a92 0x1acc3204abb810e 0x29e62f98a78959f)) (q (w 0x1b7256ac65b0ddd 0x1c3437786850c96 0x22a256bc0a7014a 0x168c2ac8ad715aa) (w 0x2aec31688ad1162 0x2aee2f988a08c5b 0x1bca56bc61d10f9 0xc440894ad98692))) (q (q (w 0x1af256dc87901be 0x196c3044add8cb6 0x193e32786ee95bf 0x2a423a6c74d0101) (w 0xe3c3874ae18c9a 0x2b9621d821095c7 0x29c2573c3951109 0x192c5594ae9872a)) (q (w 0xe543778a6b0e1e 0x20435288a09567 0x1c3c38884b50b5e 0x1cf43f58ae70e92) (w 0x199c332835700c2 0x223445886ef0de6 0x1fdc56a88a90e36 0x17bc44c883b012e)))) (q (q (q (w 0x22b42ac80a70146 0x18b403180670b3a 0x2ad63428ab48e7b 0x223405280a31511) (w 0x2a262d287111472 0x1694575cae70e21 0x226438b88b1111a 0x2bb639e858f113a)) (q (w 0x2bb44428a891161 0x1cf42c7889d1132 0x169455c88a09513 0x227454488a91162) (w 0x1cf644c873d0b1e 0x2b9c387868f1141 0x22a4458888d1513 0x17bc573c7150e32))) (q (q (w 0x19c39e859b0b3e 0x18b405380a300c6 0x1cf6060833680cf 0x19c2bf8585156d) (w 0x19042a58336956f 0x192c19f838b1112 0x1bcc3878995114a 0x19c2ac864f0dde)) (q (w 0x228435988b10d1e 0x22b435b8085010e 0xc541ee464f956e 0x193e327888495db) (w 0x1c3a577c6850c85 0x196c35d4a6194c2 0xcdc2a58ab295e3 0x2a9445880670ab2))))))) (q (q (q (q (q (q (w 0x22341db89fb1112 0x22b404280830ab2 0x2b5c36d4ab3910a 0xc34325868503e2) (w 0x14ac44886ef0e1e 0x1564559871b113a 0x193c45480a7014a 0x228444288b1115a)) (q (w 0x187455d8aa69567 0x11cc29184230866 0x1a6436d88a50c82 0x1bbc387864b0d0a) (w 0x29441f80870ab2 0x22a4033862d014e 0x22b445088b10c9e 0x2a9e55980e7110a))) (q (q (w 0x21f43a981e50441 0x1b0c102861703e2 0x229432082450d0a 0xcd42a585f30ca2) (w 0x1943fd883f066e 0x29405180a1010a 0x192c03388a1110a 0x222437786f3067e)) (q (w 0xe2c1ca839f111a 0x193c4548559154e 0x1d4e44288b1115a 0x1c3c1c58395158d) (w 0x192c19f86dd0d0a 0x29405186ef0de6 0x15644428753014e 0x22c4456864f1152)))) (q (q (q (w 0x28c2f7464f956e 0xabc3604753814e 0x2ace16982ec954f 0x2ade01780330a2d) (w 0x2aee01781611439 0x1d22563c3fd08ed 0x17d44b847498fd6 0xb444804ad78be6)) (q (w 0xcc28a4af385a6 0x10c5094af5805e 0x2bde27786e89427 0x2be616c838d060d) (w 0xbf417c816101c9 0x1bc038838095f7 0x164c2ca807295fb 0x16642cb807295ff))) (q (q (w 0xed404783b29603 0x55c4e080728767 0xed62a9854f04ea 0x19f2581c5850e06) (w 0x240a582c06f00da 0x26543878b07871e 0xb641cf83289613 0x183c2fb84109617)) (q (w 0x1fac3d84b0d8c16 0x19e4038867a8f63 0xcd40ab89ac8cf3 0x17cc30b467b867a) (w 0x2c4627186da961f 0x255c37880730c96 0x1c5c19f836506c6 0x225440d83e507ba))))) (q (q (q (q (w 0x1c6c27386de9627 0x2c5e32d8954962b 0x6b258cc46f0801 0x87258dc17d02a6) (w 0x185c0e382a303ce 0x2c762f9860b0d7a 0x2c7e4ac868f0cb6 0x4d2590c68f1639)) (q (w 0x254c0ac823d1362 0x2c84325864d0e0e 0x255c1b38335066e 0x256444a881b163e) (w 0x2c86078804b01e6 0x8421689bd089d 0x89c11281c7037e 0x2c844aa82cb0c3a))) (q (q (w 0x216c40d804b01e2 0x26c42a94b218be6 0xf742d282c5129a 0x60c0c5817f0e1a) (w 0x225440d873d01ee 0x1c644a7836710b6 0xcdc4e3854e9647 0xcfc28f894d066a)) (q (w 0x1ba438685590a66 0x255c32d8ad50de2 0x285438783031646 0x216c44a881b0d1e) (w 0x147e4ac89070be6 0xc0c17681c7043d 0x185c38788f103ce 0xf74342833f06c2)))) (q (q (q (w 0x187416589071626 0x271e296894e8a67 0x147c589c9550e36 0x1c1228fcb21117e) (w 0x112c2098a51093a 0x254039842f09b2 0xf8415f82c50346 0x225440d836707be)) (q (w 0x792591c04b10b6 0x8941b08363037e 0xb2c30e83df044e 0xcfc1ef4b2592aa) (w 0x196c35e86f10546 0x1cf40bf80f6964f 0x2c9a39ec36707c2 0x139c3704b298d1e))) (q (q (w 0xd9437881ad0c96 0x14cc1ef817f067e 0x2ca44aa82cb0c3a 0x147c590873d12ae) (w 0x216c44a85f312b2 0x1afc3c682b08a3f 0x112c3d584cb0fd2 0x183420183eb0822)) (q (w 0x7dc211821d038e 0x197c50a8a1b03ce 0x10d41038b1d0cba 0x25544ac868f0be6) (w 0x241c1dd88931032 0x14ce025811107b6 0x6fc10282950669 0x14cc30e8225044e)))))) (q (q (q (q (q (w 0x44442d83db07aa 0x2c7c59245338096 0x6742998b2312ae 0x147c40d804b0222) (w 0xcdc58d83dc8a67 0x2564511870c8e7b 0x2c7612283349447 0x1a3c50d84231445)) (q (w 0x288e30e895512b2 0x255c1b387190e79 0x87c0e3860b0cb6 0x1c644e3473d912a) (w 0x1af432d8957163f 0x28540f3873d0546 0x1cf645f85f30d1e 0x22fa4cdc99b0101))) (q (q (w 0x1a643864b139626 0x2c4a591c5a51643 0x147c51189590e7a 0x2c6c19b451f8a66) (w 0x288e32587008a67 0xd9c1ef82a30d7a 0x2c4e3478b2712ae 0x138c378864b0dc1)) (q (w 0xd941b1895700e6 0xf7c592c33f06ce 0x2c4c4aa82cb0c3a 0x225440d851f12b2) (w 0x5ec1d2899a8a3f 0x1c3438784a909aa 0x224c42c871d0b8a 0x147c4a8499b92b2)))) (q (q (q (w 0x2c4e13283348a3f 0x442594c55d0ddd 0x19344a94b2b8096 0xd9c57f8704965b) (w 0x255c1b38700965f 0x1ea2598c64b0cb6 0xcfc19a47a98fda 0x2cd612183349667)) (q (w 0x2cde13f827d060d 0x1aec56a84851335 0x2c7c35b89570cb6 0x1eae3f487aa9337) (w 0x2c7e03084110e82 0xd6c1ac856f07de 0x2ce637886ef0c12 0x1cc0b4813b1355))) (q (q (w 0xcd4121823d012a 0x199c36d84e309ba 0x254c59c864b0cca 0x1a8c35286990dd2) (w 0x216444a881b0be6 0x10d442d88931032 0xfcc2144b398d0a 0x2cee2f986150dd2)) (q (w 0xac403089a70f15 0x255c59c894e934f 0x255430e87170e36 0xf3c1ec82d10d1e) (w 0x147c483830f11e2 0x2cea1e7c95912a2 0x16ac2d4808113be 0x255438d894f0e1a))))) (q (q (q (q (w 0xf3c30b81f71336 0x21644a889590be6 0xc5445f84351126 0x241c18788f105a2) (w 0x1f543d643cf8a3e 0xac4241878f0822 0x18240ea86bd0d76 0x224c40c8b3113b2)) (q (w 0x14cc1f143d98776 0x1ca6394800c8a67 0xb2c30e8b15138d 0x2544342868f12aa) (w 0x147c18a88bf12b2 0x266e0d383e28f5b 0x277e44a881b1649 0xf62592c3f30c29))) (q (q (w 0x2cc40fb860907d6 0x25642f98a1b142a 0x147c18788f1079e 0x1eb41038907086a) (w 0x17cc319895287b3 0x2c54370864b0c76 0xcd4299822909ce 0xb2c30e889513be)) (q (w 0xc541e783d912aa 0x22fa1e7c7ad0a3e 0xf3c4a843d9938e 0x1b6424c86de879f) (w 0x14ce2ae894c8a3f 0x24f431dc52b129d 0x271e19f8a348f5b 0x6a44efc52f117d)))) (q (q (q (w 0x1843ea87449663 0x1adc1e7861e8e8b 0x255c38c863a9673 0x2cf634789509677) (w 0x2ce41ee81a90e79 0x1adc375871d12b2 0x2b7239ec9c712a2 0x256459e873d0546)) (q (w 0x1cf61e7893d1676 0x1bcc4e3c14d05dd 0xc544ef4add86b6 0xf3c49e873d13bf) (w 0x2ce62d587108e7b 0xa2c1834b3b874e 0x15bc0304b3f851a 0x1bc4377835b06b2))) (q (q (w 0x2d0e1ad86f29683 0x1c6c31d4b458ae2 0xf3c49e873d12aa 0x14ac598894e8c77) (w 0xf3c49e836107c2 0x14ac49e473d8c76 0x9225a3c3cf1663 0x1d240404b4984d2)) (q (w 0x2d2e59e89588e93 0xf7c1b38b2712ad 0x275a593cb4b0c76 0x1d2c3f6873f15ba) (w 0x1c3c1d283a70102 0x2cbc4ab49d785a2 0x1af4266864b13ae 0x2c9c15182c50d7e)))))))) (q (q (q (q (q (q (q (w 0x206c39e88f11696 0x224c40c8859112a 0x18ec48383cf127a 0x13365a3894f12b2) (w 0x1a140f386050c2d 0x71c36e821d12a2 0x139437882ed0c96 0x255c039804f05a2)) (q (w 0xd941b181a911e2 0xf9419f836106ce 0x13344aa82cb07be 0x225440d8b47129e) (w 0x18ec48383cf10b6 0x18ee11e8334899b 0x1cf6336866f00e5 0x275e3808a0d0e05))) (q (q (w 0x1332506c4e50bd9 0xf3e1e7893d13be 0xa82266c187066d 0x195c03049df846a) (w 0x1fb439f8b410cb2 0x2d1434f80810e96 0x196631e85548caf 0x1c3a39fc04b0225)) (q (w 0x25543a5c68f0716 0x1142593c3cf12b2 0x10bc45f8b2f8096 0x253c30e84dd0a5a) (w 0x121435d4b319662 0x2c9e59389509683 0x2d1e36c84bb0dc1 0xf9a598c5c51661)))) (q (q (q (w 0x19ac3804b4b8346 0xd940d383e6969b 0x1b7439e8952969f 0x225440d86850d32) (w 0x25641c58b4f0e1e 0xec404a84df0596 0x216c44a83cf075e 0x2d462dd85ee969f)) (q (w 0x112a5a9c1a90be1 0x11c43234b5589b2 0x2d66238854e96af 0x1c6c598cb31129d) (w 0x22541d783b1012a 0x2d6e1e78b2710b6 0x2545ad8b4f1661 0x216c44a83af0762))) (q (q (w 0x2cc64a883cf164e 0x14b44a784df16a1 0x22541d783b1012a 0xf241e58b2710b6) (w 0xf3c5988315117e 0x2c9e0ca83be879f 0x1b9416d81d70c15 0xe1601983849663)) (q (w 0x2c6a563c48f158d 0xc40f14b1b8146 0x78601881e083c7 0x10820f2c03103c9) (w 0xcc20d44218066 0x107e019841e8837 0x802102c0430409 0x28c0d742018086))))) (q (q (q (q (w 0x80e0218202835f 0x6b207bc04101ed 0x93c4e941ad8146 0x13e01f804e849f) (w 0x6aa026c03f0099 0x29416641ab8146 0xb3e05282ce859b 0x38a072c02f01c9)) (q (w 0x29c27540e3805e 0x13b605384ec89d7 0x142274c0a709d1 0xcc20e4051807e) (w 0x10ce0228432883b 0x135a4e9c03314a1 0x9402444d7813e 0x135604f84d48093))) (q (q (w 0x10aa208c02b0821 0xf4214442b807a 0x7f601d81fc8853 0x7ea0fcc03b03f1) (w 0xa40eb41fb8076 0xac604e82b083af 0x65a067c027019d 0x27415b41978136)) (q (w 0xace04e82b2856f 0x3b215ac09d0569 0x1c6452a40ed8072 0x293e38b8a4e94a3) (w 0x263a4ebc0a313ad 0x1cb4006498f8076 0x1cbe397800c8e5b 0x32398c7310019)))) (q (q (q (w 0x1d0c030400d8e66 0x1d063a080608e67 0x202030c74700c1 0x1d4404047438e9e) (w 0x1d1e3c882e28103 0x13e2171c79305c5 0x1fac3bf44f98f92 0x1d1e3f587468e9f)) (q (w 0x1dc23a8c7ed0ea9 0x1fb43c047558fda 0x1dfe3f687bc8ee3 0x1f6a3c0c7ed0f95) (w 0x1fb417147918fda 0x1cee3f4873a85c7 0x1d723abc7e90ead 0x1fa43b9475d8fd2))) (q (q (w 0x1cb63f4872c8ee7 0x1cca397c7e30e5d 0x1f8c3a147338fc6 0x1e4e3ea87b68e87) (w 0x1cc23dbc7d50f7d 0x1f5404047318faa 0x1df63d2877c8103 0x182006c7a50019)) (q (w 0x10401040618f4a 0x23604680208083 0x823d2c7ef0041 0xfc0104035806a) (w 0x10e0218020807f 0x82022c0450041 0x22c01040898112 0x1ef641e80208117)))))) (q (q (q (q (q (w 0x823dfc83f0041 0x214401047c990ba 0x1f5642280208f97 0x823edc8650041) (w 0x212401047e39082 0x1fae42b80208fd3 0x823f6c8690041 0x218401047ef90ea)) (q (w 0x20fe4388020907b 0x82420c84d0041 0x216c010484590a6 0x8643680209093) (w 0x25200ac0150129 0x6404a4017802e 0x2563f980948033 0x12604c80370091))) (q (q (w 0x132027c02d009d 0xb4028404d805a 0x1e9601187a480a3 0xfa01ac7f10069) (w 0x1fe43de403f805a 0x1efe3fd87be8f7b 0x1f2204ac7fb0129 0x203c3e547c9903e)) (q (w 0x1f5640187d48f97 0x1f8a3edc8270fb5 0x201c3f447e38ffe 0x1fae40b87ea8fd3) (w 0x1fba3f6c82b0fd9 0x208c41e47ef906e 0x1fee419883e8fe7 0x2112413c80b1081)))) (q (q (q (w 0x206c424482b9026 0x8641780209067 0x276241ec2d11661 0x6541e1483f83a2) (w 0x190413486489083 0x21261698ad0908b 0xbf417d827103c1 0x21460e989da909b)) (q (w 0x214e32088450d05 0x190a42bc06f0265 0x58c287485b84c6 0x284028485d8a2a) (w 0x218620c844a80a3 0x21964a0852d1179 0x2194295852f1185 0x1b0c364864090cb))) (q (q (w 0x25dc53c891490d3 0xe7c388486d91ce 0x196c328897890e3 0x29562fa860890eb) (w 0x28e44804b318fda 0x19443044b4f922e 0x29544be4b5195ae 0x2d760c3813296b7)) (q (w 0x243a5afc6870c61 0x2d8643889111526 0x2d6c5b1c65112f9 0x1c444388b0696b7) (w 0xe3c1cf8902960f 0x2c1e5838b4e96cb 0x22da543c5fb150d 0x10025a7c8b910e2))))) (q (q (q (q (w 0x19025b3c4c3097e 0x1cf43214b698e7a 0xa740e24b6b848a 0x11c1084b6d8532) (w 0x2dc6328890e96df 0x2dce070837505f5 0x2dd626884cf1355 0x114233dc2450cf5)) (q (w 0x19125bbc4b90986 0xb641834b79846e 0x2df61a0884896f7 0x25425bfc7631315) (w 0x1d743a64b818be6 0x1c0c1bd89989707 0x195441f4b858dfe 0x2dfe5bf811a970f))) (q (q (w 0x1f225c4c2d30dd1 0x226400c8015002e 0x26644f487009717 0x2e142cc8597171b) (w 0x22c44be893b171f 0x1d5c3a04b91906e 0x2e5654988e29727 0x26aa5cbc1191341)) (q (w 0xd1c5ccc3a30742 0x1c3434f86530caa 0x194c4d44b9b8e22 0xc225cec60b1316) (w 0xe7c4da4b9f873e 0x2e8e15289aa9743 0x2e9623087bb14c9 0x2a1a5d3c2af0d7d)))) (q (q (q (w 0x73c1764ba983e2 0xef25d6c3451757 0x7ac4c64baf855e 0x13d4374498d83de) (w 0x18325d9c6011763 0x2e4406285f51582 0x239c0e98b7d05e2 0x2b0c1784ac185a6)) (q (w 0x2b044c14b918c1a 0x15642a04ac191fe 0x17d40e98b90976b 0xad41084bb785a6) (w 0x227c43189aa9773 0x182c5cd8ab29777 0x23425cdc1d30bea 0x2c8c46f4bbd90e2))) (q (q (w 0x2ede5608bb711b6 0x23545dfc38f0e21 0x236c47085a5171e 0x2b04472887d1006) (w 0x1843ef4bc1976e 0x288c3074bc38cd2 0xbc406285150806 0x1c0c2cc89989447)) (q (w 0x204c44689350e02 0xbb419f8a22978b 0x1b8c29f4a2383a6 0x3142898b910ab2) (w 0x12244d44bc785e2 0x28845e4c60d1316 0x2f2e0e985f3157e 0x26aa5dac4551769))))))) (q (q (q (q (q (q (w 0x2f1c4b14bcd895e 0xbb438883231446 0x24ba511c1d305a6 0x22644b1895f171e) (w 0x2df451185a5103e 0x22665608bb71782 0x1ba4511c4f70e59 0x27d447d4bb79766)) (q (w 0x23b444088071526 0x23b25e0c5a5177e 0x2f0447c8b8f177e 0x220447e88f30b4a) (w 0x22665608899100e 0x2e3c4b485f51721 0x74c1698b7d1262 0x208c44e88dd11ea))) (q (q (w 0x236244cc89912da 0x13cc3924ac18a4a 0x1a3c4ca4bc189e2 0x14fc371860a978f) (w 0x2e1438085590c96 0x2e6c19f832312a6 0x206c44a81d31566 0x24b442c88931032)) (q (w 0x2ed43824b9b871e 0x2e6c3884bb58c82 0x2e6e560894d12ae 0x140e37185030c19) (w 0x14945cd4bcf85e2 0x2eb61698bac9737 0x16945e8c5251299 0x1afa5cdc8991736)))) (q (q (q (w 0x14944ac4bd38546 0x2e6e44c8b9b17ab 0x2f5e4b3868f12d5 0x259a5ecc6891329) (w 0x13bc16986e90be6 0x22645cd894f12b6 0x2f6e29288f49737 0x226644c8b9b11e2)) (q (w 0x2d725cdc5850a25 0x1cc4e08555017e 0x2adc5818b9b02c2 0x161438186ff04ea) (w 0x2f7625f8ac69607 0x2e325efc9990e01 0x2e365c285890b16 0x293c4aa8a9312a6))) (q (q (w 0x206c44a8b7d125a 0x2f8e548895297c3 0xed638183b50dfd 0xa9406787570e99) (w 0x2c9c1df80ad027a 0xa961778329077a 0x2382501c2871405 0x23545c78a4f172a)) (q (w 0xed42d18711071e 0x2e562c28ab710fa 0x21225f2c1d30c1d 0x16145f3c703067e) (w 0xa925cacb9517d3 0xa96169838f0682 0x192c33981d317c5 0xa9449683790e02))))) (q (q (q (q (w 0x16ac2d483b51362 0x206c44a8be10b46 0xa9646c88591126 0x2e762fa86a11739) (w 0x17cc55f86a51791 0x194c3194bc983a6 0x134435d4be18bea 0x2e541524be38cba)) (q (w 0x239c5f48958854b 0x21c448942a5854a 0x2fa64ca8912972b 0xd1c5f48bc912e9) (w 0x20c4455886f1092 0x16a42d588e5175a 0x540214be9972a 0x6041f14beb8032))) (q (q (w 0xa945f4898297db 0x33417742a59132 0x2fbe169834717d3 0x8c25f8c23b0c85) (w 0x24ca3c2c11d0f0a 0x10343074bf38d1e 0xca408a855297eb 0x2e0c0764bf7867e)) (q (w 0xca25c1c309167e 0x2fdc3824bf9822a 0x2fde14389aa8e0b 0x2fee140828b0415) (w 0x2ff604c809d0421 0x2ffe01b803b0419 0x300649d838d1229 0x1ca2152c5250549)))) (q (q (q (w 0x242a601c4f109e6 0x1a244b44c05873e 0x293c5c68c0792d6 0x3014387889d1046) (w 0x1cd43eb85b0971b 0x302634c89688faf 0x23745c68b7d1261 0x2264152896d12de)) (q (w 0x27562fc89d4854b 0x1ba430682df0e55 0x1dfc4c5472b93aa 0x23ec34788f6971b) (w 0x2f6c58188f09817 0x2264152888111fa 0x149446e42a5863e 0x18be31782309133))) (q (q (w 0xa94292885111b9 0x1c00584f89607 0x2ee60248bb8981b 0x33a315c62b0461) (w 0x21441524c0f800e 0x304e1cf88d09823 0x30561cf8c1111a1 0x2b625c9cb93019d)) (q (w 0x23c1014c178b8e 0x97c5fb4c19838a 0xb4c55983270e1e 0x2fde60b87109567) (w 0x2fda60bc0170fa9 0x1f325fbc2a5182a 0xca260ac5770e66 0x122c5d68c150286)))))) (q (q (q (q (q (w 0xb4c1a48ad90de2 0x2374602889b1042 0x2c0c29882a517ee 0xa9442888e69607) (w 0x2cc08e4b039606 0x1a3c4aa4bf782e6 0x157456c4c0592a2 0x30760af81129837)) (q (w 0x304446e8c1b11b5 0x14ca152cb03054a 0x5c3f445338ad6 0x2c0e44080150032) (w 0xb641cf89b511ed 0x1bc2608c8cf11d2 0x307e1a58c1b8cce 0xa94608cc1111fd))) (q (q (w 0x308629688b4854b 0x20fa5cfc2d9173d 0xe844c54c238cce 0x9541934c258746) (w 0x2a7a613c34b0de2 0x7241784c29818a 0xc240558a9e9857 0x241c1cf89951706)) (q (w 0xb4c292889310b2 0x2b0429685a90b56 0x30b629289069583 0x3092560cac110e2) (w 0x8c2425c39f1096 0x26a2617c98b0ee2 0xd1c4e34c318916 0x30ce5be88dc938f)))) (q (q (q (w 0x30cc498871717ad 0x280a619c90b132a 0xca419380c902ee 0xa92501c2d305de) (w 0x21c44854c339866 0x2b04619896c986b 0x30ce0e98b9c9583 0x2d924e3c2d3138d)) (q (w 0x30de1cf89110e2e 0x1c1a614cc290a25 0x20c19f84771332 0xff424782ef0122) (w 0x3140aa80bf0266 0x143c28985530a9e 0x257223bc585156e 0xc7c23b89091742))) (q (q (w 0x236a5d0c5a305a6 0xb4c18f8ba108ee 0x2dea23bc5a50b46 0x30e61cf8ba183e2) (w 0x239461dc91312ea 0xac223bcac108ee 0x134c35d86bf04b6 0x16a42d58bc889a7)) (q (w 0x55405f80e29583 0x30fe438890c987b 0xa9461b870d0d1e 0x832152c4770e22) (w 0xde01b803b03a6 0x155261bc7430ed9 0x1a7c6194c41830e 0x21c415289129867))))) (q (q (q (q (w 0x11fc2a242a588ee 0x45c29f44778a7e 0xe7c5d0896688ff 0xa9615288dd1216) (w 0xa9223fc55f08fd 0x15bc559455f90a2 0x2d141a48ad90de2 0x304c3888a050b56)) (q (w 0x157c421880110f6 0x212446e455f854a 0xa9615283490abe 0x153a2afc757019d) (w 0x10f420d4ab39882 0x192c5f24c4187f6 0x311632689349887 0x2dd2623c2d3153d))) (q (q (w 0x6ec3154b75813e 0x18ae61b81968377 0x2e4461bc5f312ed 0x312e296896e9893) (w 0x3122626c52b1295 0xa9447382d303a6 0x1806300872c9893 0x134626884890d75)) (q (w 0xa944b78c4917a9 0x26a40e88b0c9893 0x123c20d4c4f8f52 0x314e2878c5187fa) (w 0x31562ff81eb0c2d 0xad262bc559152d 0x3166107820d04ae 0x316e140828b041d)))) (q (q (q (w 0x1bc2624cc491821 0x31761a586638cc6 0x15c462fc34d0de5 0x318e1cf891298c3) (w 0x318c387868f12e9 0x319e38c897f18cb 0x2eba634cb7d126d 0x1c3c34789330682)) (q (w 0x319c634cc6916ca 0x149c4ab4c679892 0x31b6293892c98d7 0x2442637c52912a9) (w 0x2f9a638c711073e 0x1cac6124be78b1e 0xbc428180c917fe 0x2f9c48381d317fa))) (q (q (w 0x1c44438870d0d2a 0x2f925ffc2d313c6 0x2992639c40f0cba 0x2eb45f782f1134a) (w 0x1843e349a585a6 0x16d42f547c789aa 0x2ffc6244c758afe 0x2e566338c71172a)) (q (w 0x143c2018aa112e5 0x9f415a4bff8b1e 0x124638c211041a 0x32439587390f16) (w 0x74c17880cb0a06 0xb4c5d68bff12aa 0x20b443583bb086a 0x1a243874bff92fe))))))))) (q (q (q (q (q (q (q (q (w 0x31e62c7870298ef 0x29445ef8ae112a5 0xcfc63c88951036 0x31ee2d181d31092) (w 0x2e145ef837915fd 0x83401d89a498fb 0x1ba402485f70bf2 0x26a406585030e72)) (q (w 0x74c6398bfd05e2 0x10d46248c7b17de 0x31945d682d313c6 0x31962bf83b4841b) (w 0x31245ca820d17fd 0x144a106cc6918ce 0x17e44d24b958b1e 0x149c4aa49a58bee))) (q (q (w 0x74c17880c5172a 0x2ffe4bf894705a6 0x28c053862d0be1 0x206c2c785188c5b) (w 0x1d4a28cc02f0066 0x14bc463462d8c5a 0x212e4d4884a98f7 0x2fbc0e98c7317fa)) (q (w 0x2eb416989e3120e 0x13ec28c8b8e98ff 0x1a545b0862d18fe 0x312438888710e1a) (w 0x2ff60e98bfc98ff 0x1c3a640c40d14e5 0x32161d08c838d2e 0x321e04f809d0d7d)))) (q (q (q (w 0xbc428189a50dd1 0x215449e81d318e6 0x25324d2c2d313c6 0x168c293875318ca) (w 0x102c5f2475397ce 0x262c1a389a90cba 0xb4c4f188591092 0x1c12644cbfd175a)) (q (w 0x207c206857f1886 0x168c16987531036 0x149c644470597ce 0x1c2c25a87050b5e) (w 0x241a382cbe7190a 0x269438289950a4e 0x312463f8bfd17ce 0x319c6248bff1876))) (q (q (w 0x31f2106cc69041a 0x2342382cb850b2a 0x2e3c4708689132a 0x1d4e38c880310fa) (w 0x1ba24d2c7c309a9 0x31f44708b858bea 0x236c3a988d909de 0x2ef42d18a5118ca)) (q (w 0x238c401887d05a6 0x8344728c490e32 0x7540bb8c2e8ea7 0x299c1938329039a) (w 0x2814344834105a6 0xe3c3888c850e1e 0x210c471875311aa 0x25c2106c20d10f6))))) (q (q (q (q (w 0x1d4e3868a930d1e 0x207a528c1d315c1 0x207e38287030afe 0x207e40f8a9512bd) (w 0x17aa570c57b0a25 0x15a45cc4bbd8352 0x156456c4be78ace 0x21441064bff8a26)) (q (w 0x1c3c34788de985f 0x6d412882309877 0x238c6098c3a9887 0x15ec4b14c13985e) (w 0x26f42884c3b8b1e 0x319e38a8702937b 0x1c54316881f1789 0x2f1637189bc903f))) (q (q (w 0x31a60fe82b50415 0x27542fc87770f16 0x1adc61d8bc50dd2 0x30ee2da8c64978b) (w 0x225440d894d0e2a 0x2f2c5e24c6592ae 0x311c06280c705d6 0xe7c1d182d318ca)) (q (w 0xd141a3838f0742 0x1c543358bb4978b 0xbac4de895712a6 0x1b8c2ac8c47018a) (w 0x1a7c25785450a82 0x1c343428323067e 0x18dc245854085d7 0x6f44c686a708ae)))) (q (q (q (w 0x13dc27a87290392 0x1cd43f384770dc6 0x2f141758c251732 0xe841d186b705a6) (w 0xc841918345068e 0x207c48942eb8e1a 0xe3c1cf869f18ca 0x1a9a40fc70d067e)) (q (w 0x1f9c38686b71796 0xd1c3868c330e6a 0x207c1a283a10746 0x26f606289bc903f) (w 0x1b8c2ac81d305e2 0x2ed625785450a82 0x13d40678c2b0e51 0x2e643a8847709ee))) (q (q (w 0xb4c40f8bb5184a 0x1c341918345068e 0xbae1cf82eb120e 0x216423bc71518f1) (w 0x278c175481f90de 0xbae169833f103e 0x212240fc2c90db9 0xbae6098c4905d6)) (q (w 0x22ac44989f51115 0x304c17587f9012e 0x11dc48942eb871e 0x11de424839f067e) (w 0x254c2d68be11731 0x1c2c5278705129a 0x225440c88591126 0x1c541c7892d1036)))))) (q (q (q (q (q (w 0x255c1a383450642 0x312417584771092 0x13bc29f42eb9826 0x17e42f98c6888ef) (w 0x1cac37487770f16 0xbc401b80c90a06 0xd1416981d313c6 0xe3c1d0839f0d6e)) (q (w 0x13942f840379092 0x304c01b82ea8a07 0xbae2d6870c806f 0xda395c4030a1d) (w 0x16b4510403790a2 0x2ed60d4811293c7 0x2f1600b80190081 0xc2a5e5c2d705dd))) (q (q (w 0x262a619c3090512 0x31962588c4782f6 0x28c2634c18301ed 0xa2450a4c7d8622) (w 0x32264d48c6498ff 0x1a3c32d84390d75 0x322e1f584288873 0x1cd43dc86090962)) (q (w 0x5ec2f9865b190e 0x10e401e870f18fe 0x10e6347870d0962 0x185263fc03d1911) (w 0x10e62f9868f0872 0x32262fc82d50dd1 0x267a60dc3591835 0x12045d2499f839a)))) (q (q (q (w 0x150c1fb86290b5a 0x1fca1fbc6e90a7e 0x18a644e8017002a 0x6aa5d2c47d0821) (w 0x1b941764c8d8302 0x1f12648c60b191f 0x2d22627c4d5189e 0x324e19b833b052e)) (q (w 0xa0e14181b7045d 0xcf264ac17d0bd1 0xcea64bc33704ce 0x56419d4c9984d2) (w 0x327609485549937 0x2c04039849d0dfd 0x1ca64fc36f06e2 0x1a02650c37d06fe))) (q (q (w 0xbea651c06f00da 0x7545484ca581be 0x199c1aa86f4994f 0x32ae25f85549953) (w 0x32b620784091341 0x6ba657c1f10fa9 0x5fe089810f02fe 0x17a2658c4390fb5)) (q (w 0xabc1054cb3831e 0x17dc2fc8724996b 0x1dbe3b781d6996f 0x20ca65cc2cb044d) (w 0x6240844cbb95ea 0x6340c383388213 0x32fe0e9860a997b 0x330641184e708a5))))) (q (q (q (q (w 0x32e601680311971 0x17ba661c1d31521 0x14241784cc58a3a 0x332627f86e8998f) (w 0x1ffa5dbcbb708bd 0xbc01680fb0216 0x20ca07dc18f01ce 0x90c3214ccb956e)) (q (w 0xe9463f8a18999b 0x1a14387870d0fb6 0x4c0088023001e 0x2cfc3874ccf8ff2) (w 0xd3c1764cd1874a 0x1c643814cd383aa 0x1a542d4870c99ab 0xf040a383bc99af))) (q (q (w 0x3ee07d83be99b3 0xcd259cc3a31671 0x14644114cdb86c2 0xc41bb82fe99bb) (w 0xd9c19a4cdf805e 0x338e292881a99c3 0x3396399879b06b9 0x117a673c5291035)) (q (w 0x14b43f14ce987da 0xbc0168bb499d7 0x15642838cca976b 0x141e0098011001e) (w 0xb641a482ef15b2 0x1f6c1878cae9997 0x3c018830705fa 0xb6401780130022)))) (q (q (q (w 0x15cc3774caf873e 0x201c657883699db 0x32be407880b1996 0x1fec294852d19b9) (w 0x332e0098011001e 0x4400780131975 0x139c662844a99bb 0x83441b4cc58fd6)) (q (w 0x4c008800f0fd2 0x149c662810a841b 0xb40098011001e 0x834662c033005e) (w 0x208c0d48719040e 0x1ffc66f8cdd0a4a 0x4400987fb1996 0xc545da420d801e))) (q (q (w 0x208c106880319bf 0x332c3ff8cdd0a4a 0x338a106c80f195e 0x16fc238854f0b0a) (w 0xa3c09a8249012a 0xcdc19a821d0306 0xc24185838b03ce 0x44007803101ce)) (q (w 0xb440358069005a 0x208c10683671016 0xb40878315176a 0x339a034c315005e) (w 0x1e6a035c7030b1e 0x1aa04ac35f0e66 0x4400987fb0e32 0x45419b406b801e))))))) (q (q (q (q (q (q (w 0x1694388853f0716 0xbc2c285169007 0x14b4411480f8066 0x4c3fd836700d6) (w 0x1a43f1800f0022 0x4c008800f0ff6 0x14b46604069841a 0xc543f18033005a)) (q (w 0x44007861d1972 0x3c658406b8026 0x1ac01080130022 0x1ae0098011001e) (w 0x2ed61d380eb0611 0x1f8a1acc3590cc5 0x440078cdf0a5e 0x1a403588170026))) (q (q (w 0x31c05d4663906e 0x32242fb872501d2 0xb443f880230dd2 0x198c2958822995f) (w 0x20dc034806b102e 0xb4428382f080d3 0x15ec288406b83a6 0x33c05883f70f92)) (q (w 0x44011800f1066 0x1fe4019802f0026 0x1ffc0d4871b198a 0xcdc2a585108a0f) (w 0xc243e4838b0c82 0x33c05880ab07ee 0x141c41185251066 0xcfc1788033005e)))) (q (q (q (w 0x19443f68ccf0c96 0x20bc0098011001e 0x19943a0875715aa 0xbb41ad87f90dde) (w 0xce60d802305a2 0xcc1fbc0ad0235 0xbc418f876100d6 0x74c16882ed06b6)) (q (w 0x1ae24386ee8067 0x1c42283c66517ca 0xe9c184866382f2 0x2dbc59b82b4902f) (w 0x183432d83ef0822 0x46c65786e3197e 0x205c01980cb018e 0x1d043c587610f56))) (q (q (w 0xd6c28389a914ca 0x8c60d82f105da 0xb4418f83bb0ff2 0x1c5c380403383a6) (w 0x1e743a2865d105e 0x8c325826106be 0x4c3fd83bb0ff2 0x1e760a5800f0022)) (q (w 0x20be38684af0a89 0x208c3a487c90b4a 0x20cc28c8c33101e 0x1c9405680c90156) (w 0x32fc37185f90bee 0xbc417688170f3a 0xb443fc87f10046 0x4400987fb03a6))))) (q (q (q (q (w 0x10ec26a4519801e 0x2d3401086c10952 0x4400785c50e32 0x32c208479d8026) (w 0x14ac3d387370092 0x17dc3f6879d1046 0x84465f8be5194e 0xd7c02f825904c2)) (q (w 0xeec17882ed0296 0x4c3fd81d305a2 0x1f0c3ca800f0022 0xcc3fd83670a32) (w 0xc7c0098011001e 0x146634f87488067 0xcfc3cec5590de5 0x1a401987d48f93))) (q (q (w 0x20dc0098011001e 0xbfa019c20d1016 0xc4019880706c2 0x339a019c20d005e) (w 0x28143eb406995ea 0xe34534420d8e22 0x29a61a88be8901f 0xeda57ac3530779)) (q (w 0x1de40fd4b37853e 0x19ac50d8020969b 0x108c1df833f0e02 0x39c0858523031e) (w 0x1f6c53583090fda 0x44168802f005a 0x1a43ff800f0026 0x204c4058837072a)))) (q (q (q (w 0x286c3ed4be98066 0x4400785230846 0x8418480e70026 0x441688be90e2a) (w 0x20dc1ca800f0026 0x2fa601988131016 0xcc4098a391015 0x2fa641b8be90b46)) (q (w 0x39c085818f077d 0xbc01683950612 0x1a43ff880b05a2 0x4c5f487fb06a6) (w 0xcc409800f0022 0x12c430a402d906e 0x63e28e844a80d3 0x32ec01685251045))) (q (q (w 0xb60098011001e 0xbb43ffc2570779 0xd3c5d54823869e 0xbfc19f80fa9757) (w 0xcc409802f0062 0x202c184802d100e 0x2fa62b186f281f7 0xcc4098395106d)) (q (w 0xbfa07dc0fb1016 0xbc0188caf86da 0x5c412d89aa9963 0x1c441df83bd0502) (w 0x8c378870f140a 0x20dc1ca87f90fe2 0x15cc2ba80331026 0x1fec2ac8ab71036)))))) (q (q (q (q (q (w 0x3ec16c87cb1962 0x4c01688071016 0x154a011c00f0022 0xcfc0114033825e) (w 0x201c017803105fe 0x32c43fd86f3005a 0x4c07d82d90f96 0xcfc405800f0022)) (q (w 0x201c017803105fe 0x13cc374400f805a 0xef2009c2dd0023 0x6cc176402384fa) (w 0xa24011402d8372 0xbe0d085e88047 0x1ba2018c5590ddd 0x5c438840fb85ae))) (q (q (w 0x131c320416f82de 0xe644d547f18a9e 0x10142fb860c8ff3 0x202e15186da900f) (w 0x1c72409c6990e1d 0x206e1f083dd0da6 0x1c4241bc4390041 0x15a43794ab78b5e)) (q (w 0xbd265cc3571963 0x1bc265dc34f03aa 0xbc2660c66706aa 0x2682662c1cd05aa) (w 0x332e0e889a18396 0x185a382c7190e09 0x26a2667c1ef17f6 0x26344c5820b04b6)))) (q (q (q (w 0x276441f89a099bb 0x26846678cdc9343 0x267a4d0c5f31996 0x7ea4cfc40f0812) (w 0x1c9c3874ccb836e 0x3376007808b1692 0x1f6a382c00f0e09 0x337e51881c713b2)) (q (w 0x55438183cb13f9 0xc3c0f082ff02c6 0x1f6a66fc37f19be 0x1f2c4ca8ce38d1e) (w 0x337e3f7882719be 0x339e41985250fe5 0x19ac0108ce30fdd 0x8466f882b1476))) (q (q (w 0x19cc3df89990cd6 0x209c00787ef0c96 0x16642ca8ce699bf 0xc943e08bb699c7) (w 0x5ec3e587350e9a 0x120c0da828507da 0x2a4c3878cdd0952 0x2cc430589cd0c62)) (q (w 0x842fa86890d76 0x1ef43d28ce3143a 0x1fb432587bf006a 0x1bf600786fd19be) (w 0x1f2c415836719b9 0x1c3c413839f072a 0x8433c87ed0d12 0x2ede2538c469663))))) (q (q (q (q (w 0x1c5c1bb89d707cd 0x78417c49d7801e 0xddc4eb82cb0592 0x2bfc29687f293af) (w 0x6b60af81ac988f 0xc443f187bf188d 0xddc381800f13ae 0x19dc38049d78e2e)) (q (w 0xddc38b89d7188f 0x1c0437e87ee93af 0x1bf61bb870306ee 0x33762c285251065) (w 0x1fbc4eb8cdf1661 0x2cc6132824693af 0x2b360b18acd0b35 0x3c02080450a45))) (q (q (w 0x3374671c5c319bf 0x22404689d70e0e 0x1bf438c87f306ee 0x1c5437f46fd801e) (w 0x55c09949d78b1e 0x33be247847499bb 0x2c7a678c49d0835 0x2d141f7856f0ad6)) (q (w 0x26ba58fc6e90dde 0x3c4cc49af801e 0x26b600789ac9333 0x270a039c00f00e5) (w 0x3c4d849c3801e 0x293e0078a4e9363 0x27d24f4c00f13d1 0x3c50e49f5801e)))) (q (q (q (w 0x294e0078a52943b 0x2bea52bc00f14ad 0x3c39e4afb801e 0x2bfe0078afe8e7b) (w 0x112580c00f1601 0x3c0214045801e 0x236007808c8087 0x222020c00f0081)) (q (w 0x3c5b44089801e 0x22e007808a96d3 0x2daa33dc00f0cf5 0x3c5f54b6b801e) (w 0x292e0078a4a97d7 0x30ea1dac00f0769 0x3c5c74c3b801e 0x2f7e0078bde971f))) (q (q (w 0x32825e2c00f1789 0x3c64f4ca1801e 0x327e15689aa801f 0x1f8a679c2d1060d) (w 0x21e400b8019002a 0x21e665585528fc7 0x1d12655c605191d 0x183a3fec7fd10ee)) (q (w 0x17c267ac02b0052 0x262a67bc4e70e36 0x1c3c502816f0502 0x33ee2e386f299f3) (w 0x5c00a8019104d 0x19945414cfd910a 0x33fe27385e69507 0x34064cc837f0e05)))))))) (q (q (q (q (q (q (q (w 0x1c0c37f83711439 0x5d40a18b7e9a07 0x1c025bfc5450a7a 0x165457f8a1d06de) (w 0x54c0994d059a06 0x288e27a8a229a0f 0x342624f816500e5 0x1ca685c6050dd1)) (q (w 0xcdc19e816504ce 0x19841a68a649a1b 0x320a687c6ef0de6 0x15343234c8384fe) (w 0x9d40394d118676 0xda41b580729a27 0x344a68ac2f906d7 0x344e17e82f902c2))) (q (q (w 0x248a68bc2450c8d 0x346648089291752 0xcd268dc64d0c61 0xdec4cc4d1d86da) (w 0x348616586d89a3f 0x348e30686e505e1 0x1c4a692c0df0a25 0x30aa693c3a50d2e)) (q (w 0x4c42aa4c2b85aa 0x34ae19f82f49a53 0x1bba696c5630ddd 0x19443054d2f8cca) (w 0x34ce098833a9a63 0x227269ac25b0779 0xdb453d4d378a4a 0x28c2da85e89a73)))) (q (q (q (w 0xabc1e14d3b814e 0x34fe239854e9a7b 0x1aea573cae70c59 0xef26a0c4a7096a) (w 0xd0c3784d4386aa 0x228455c88b09a8b 0x3526352870e9a8f 0xe943874d4b872e)) (q (w 0xa9c64f4d4d8d2e 0x17a42d18aea993f 0x22c405380a30c9e 0x353e2ba86f295d7) (w 0x19944564d5186ae 0x22b42b986ef15ce 0x2af42854d5395ce 0x44c08880c50a3a))) (q (q (w 0x147605380a30142 0x1c34693835b1799 0x205c37983590a7a 0x21c1888b0305a2) (w 0x25c04280830fee 0x158c277851d1076 0x22442d18b8b110a 0x193c29385e91a76)) (q (w 0x21c316871b1152 0x29c05180850106 0x2b9c45688b1155e 0x14766a98aeb111a) (w 0x147444a857b00cd 0x147600d813280cf 0x2abe12386b30c85 0x2af62b485671351))))) (q (q (q (q (w 0x22a42f485a31a8d 0x29c051888d0e36 0x19e575862d00ce 0x31417780df1101) (w 0x2b9e0a483be8c5b 0x1bfa575c0671a6d 0x28ec4424bcd8cd6 0x1b6c33587209a4f)) (q (w 0x19c05380a50dbe 0x10ce1ff84329a6f 0x91a69dc5a51471 0x21403287bf0262) (w 0x6c122813280cb 0x18e041806300ca 0x11cc0318a430aa5 0x19ac32080658c86))) (q (q (w 0x22744428d3b1716 0x20c042808700ce 0xd541ab8a648f7f 0x2cec51c874919f6) (w 0x22443df88ad1506 0x1a644528d370c3a 0x22842f986a30d4a 0x20ec04b87f70c9e)) (q (w 0x22a469386850776 0x19c44e88851512 0x2246342870e8f7f 0x172c1aa8ba30781) (w 0x28e4502814f0ade 0x192c37786f11676 0x227441d80970fee 0x1efc43e839500ce)))) (q (q (q (w 0x1b7204bc8ad110a 0x1fde44885cb8e42 0xe541dd80a7014a 0x20ee0338885012e) (w 0x2a7434280651569 0x21f441d88a90c9e 0x34ec5c580970f7e 0x21c033889d110a)) (q (w 0x2282032c083010a 0x194452870f0d32 0x22a2032c885072a 0x25c032865b0fee) (w 0xeec05380a5115a 0x196442839500ce 0x2dec44089fd1111 0x190c239806319e6))) (q (q (w 0x22a4452866b0c82 0xedc347869903e2 0x1efc43e83950776 0x34ec5c580650d0a) (w 0x21c033889d110a 0x18e4508083010a 0x2992032c5f31559 0x19445040978cbe)) (q (w 0x22143df887d00c6 0x29e2ae8a5e80c7 0x182c19f81c705f1 0x1efe32885f514ea) (w 0x1c423fbc5a50e19 0x22062d5883b8732 0xf0a444c2590565 0x38a448c25b04c2)))))) (q (q (q (q (q (w 0x14b456d48a1803a 0x19c44e80a30142 0x18c4468aeb112a 0x18b45698308914b) (w 0x284088811301ce 0x21f2050c0a50146 0xb4405083151852 0x14943278895110a)) (q (w 0x18c4468067113a 0x21404188a51606 0xa245874063810e 0x2b22041c6a50e1e) (w 0x18e033889d00c6 0x182a033c0c50a2d 0x143a042c5f90366 0x7c20f4087882a))) (q (q (w 0x28e39586088143 0x9fc15940a58be6 0x2a2a316c3bf0786 0x37c17f464f871a) (w 0x2216122864290fb 0x1c1a446ca110895 0x7040f0489586da 0x18e03188b0913b)) (q (w 0x229612e82590415 0x1bc2454c39519e5 0xc4c17e48ad8692 0x28824fec0df1163) (w 0x26a45db4a118b52 0x2a2600d80e29487 0x1c0a545c39f16f5 0x5c5f54ab586ce)))) (q (q (q (w 0x284e0318a129593 0x5c00a80191055 0x643ed4ad380c6 0x2b6e0318017002a) (w 0x2cc2575c0c118d1 0x12f42194b318382 0x6ee12a81ba8867 0x319212ac3ed1749)) (q (w 0x27c5db4b8b807a 0x2a362fd8a8c9747 0x2eea5d2c5f51a35 0xec4c64bb7904a) (w 0x2eee1728c12931b 0xda4cfc029133d 0x27c6274037840e 0x1abc04986b097d7))) (q (q (w 0x18c0aa80728d5f 0x304e32a8ca68d63 0xa925a8c62516a1 0x81c61742a585ca) (w 0xde17280369853 0x2b2614e80631591 0x89a617c04b0449 0x190443a4c4f8096)) (q (w 0x125420f4c658c96 0x1fea634c44f08a2 0x18c00b8019002a 0x56424d85a0994f) (w 0x33ce1c285570a9e 0x346e25b848d09d9 0x153c0ac84970b41 0x256a693cd1b0aae))))) (q (q (q (q (w 0x14ce299894f0ac6 0x2f1269bc5f30c11 0x24da5e2c063002a 0x4ca6a3c8fb14ba) (w 0x1b42d04d538182 0x355e0e988d29aab 0x356647582d911d1 0x14f414684af14b1)) (q (w 0x8ba6adc7110e1a 0x27226aeca650e9e 0x2dc08d4d5f88aa 0x69c39e86dc816f) (w 0x23ea6b0c0630bbe 0x23dc47f8d638872 0x3046834d658d5a 0x6240614d078306))) (q (q (w 0x2bfc4f487089acf 0x1b6436b82c909ca 0x149c4774d6980c6 0x35b629488b49ad7) (w 0x1b826b7c2c907cd 0x5dc1fb4d718c3a 0x17ba1fbc5430a7a 0x7d40eb4d738352)) (q (w 0x133c35d4d7583e2 0x35e6025821c9aef 0x23e2617c61d185d 0x29cc47c4d7b8d32) (w 0x35fe094833a9afb 0x15da6c0c1850aa5 0x1f344c585ab0b5e 0x53c12e87331352)))) (q (q (q (w 0x297c350860b1506 0x360e2fa8a750ca2 0x6aa6c0c18d1b01 0x71c13b4d8582b6) (w 0x17ac36685e89b0f 0x354e0c18d529b13 0x362e00f846f0491 0x12f625e83ff08e9)) (q (w 0x34060318d010dfd 0x16242c58ca117bd 0x643e54d8d80c6 0x363e0318017002a) (w 0x191c3208299048d 0x1c4e1ca87129b23 0x18c2c6859100e5 0x13360c684cc9b27))) (q (q (w 0x305a6cac0bd01ed 0x190a60bc0630032 0x297a6cbc0631332 0x1d443b54d998ad6) (w 0x367618882fa9b37 0x9cc1804d9f81b6 0x5941c34da184ea 0x18c1b54da384e2)) (q (w 0x242c0f8896686d7 0x26041ca89369b4b 0x18c580867e9b4f 0x36a613982fe8cff) (w 0x34c26d5c27103c9 0x160c0394d318bea 0x19126d6c0630b0e 0x9841764daf8cd6))))))) (q (q (q (q (q (q (w 0x263a6d8c1d513b2 0x33926d9c4f109e6 0x18c4d74db584c2 0x26660318998935f) (w 0x1ca4d6c0631359 0x18c027407380c6 0x136031804c809f 0x26c24e1c0631385)) (q (w 0x18c52749b180c6 0x27a603189e8949f 0x28724fac06313e9 0x18c5294a1d80c6) (w 0x295e0318a5694a7 0x1cf255dc0631575 0x18c57f473d80c6 0x2c060318b0095ff))) (q (q (w 0x5200cc0630031 0x18c00b401580c6 0x2da60318b68802f 0x2daa33dc0630cf5) (w 0x18c5254b6b80c6 0xed603183b49497 0x2e3a61dc0631875 0x18c5ef4b8f80c6)) (q (w 0x32860318ca097bf 0x1c12007c063001d 0x18c681470580c6 0x34160318d049a07) (w 0x344a68ac0631a29 0x18c6864d1380c6 0x34260318d089a1b 0x52031c0631a3d)))) (q (q (q (w 0xcd268fc6ab0d5a 0x1cc0c2836f0472 0x9743ff4db7826a 0x34d61308d348fff) (w 0x29663878a0514b1 0xbfa682c7151a09 0x26aa6dcc2f9062e 0xdbc0394dbb88ae)) (q (w 0x1ca6dfc3711b7b 0x17a26e0c36506c6 0x61409a4dc38356 0x1b442f54dc58676) (w 0x37261c783269b8f 0x343a120c241002d 0x16bc3a4898b157a 0x321462e8711140a))) (q (q (w 0x2f9c3a48d0e957b 0xbaa5f3c3a318ba 0x2af45f38c5d8d2a 0x19d46504abd990a) (w 0x321638186ff17cf 0x1cf2687c1db05f1 0x165c6504dcb8b22 0x2f9c6e6c7010dfe)) (q (w 0x32342f34dcf94ae 0xdbc31d4c8d8be2 0x33e40a48c309ba3 0xefc4c88a5d04b6) (w 0x1ca12dc35315ea 0x154c2a7812908d6 0xdd41b9807295eb 0x1b4c36482769863))))) (q (q (q (q (w 0x375606d82fa9ba7 0xcd228cc6a10a31 0x7841804dd784d2 0x148a6edc0db1bb3) (w 0x364c2894ddd885e 0x378613582ce9bbf 0x2bec072806d03c1 0x1dce3b9874095f7)) (q (w 0x131c0c6829f002d 0x5400c87ee9bc7 0x634263829f1bcb 0x1bfc5f38c669bcf) (w 0x319e14986dc97cf 0x22f26f1cde31bcd 0x87245ec5290a4e 0x17642874de7857e))) (q (q (w 0xd4c4c9862c8bb3 0x1e3c3164de9832a 0x45e08b8b969bd7 0x32845cbc1df0601) (w 0x37c289849b1602 0xb843744ded930a 0x37c624d8c309bdf 0x37560398c311ba9)) (q (w 0x11346f9c48d0801 0x2b1c2aa444d8826 0xdf46234df590f2 0x125424d85f0988f) (w 0x140e38d85029bef 0x1b726f2c0171bc9 0x379416183e51bc6 0x17bc68485bd0b76)))) (q (q (q (w 0x30c41b984e50a06 0x378e18881a90e36 0x37e62de85bb1bc9 0x14403981630225) (w 0x17ac2f789ef09ca 0x27b416182c91bf2 0x6a41888de307ce 0x1a7430b4de38e36)) (q (w 0xe744c54dfb83de 0x16d44b7439b8736 0x1c6c6b94dfd8a4a 0x25d42b1895c9ae7) (w 0x380614d83b69bff 0x2da26bfc36b1afd 0x38160398e0388d6 0x2bd4046849b0801))) (q (q (w 0x27e42df84c50262 0x1316235823d048a 0x131457a849f0c81 0x1316235823d0b7e) (w 0x6456d8837194d 0x155409781311bca 0x3814320849f1332 0x914037846b098a)) (q (w 0x3792262c23d0486 0x168c2e08d0d1532 0x27e412185570aaa 0x8f426280730252) (w 0x37429687e2898b 0x5429288330a26 0x154c2da85c10c52 0x36142f44e078252)))))) (q (q (q (q (q (w 0x33fc273871b15c2 0x121460a4d858af6 0xdc61b880729c13 0x25ea6becd7d11f5) (w 0x26d2705c97f14e6 0x36fc3834e0d85a2 0x384652888d89c1f 0x2552709c52512d5)) (q (w 0x39270ac95314e6 0x385e17c82ff0626 0x259a70cc5bf0a9d 0xd9c3914e1b8872) (w 0x9da70ec7070dfe 0x18841db81d9058a 0x23ea70fc0930122 0x330e4bc88e31986))) (q (q (w 0x118c0948e1f00e5 0x21e4199832f1c32 0x25cc54389789c33 0x23f2710c9811c3f) (w 0x388e4ba88e51542 0x239c5b18cbf11fd 0xb3616685ca9c4b 0x18322e5ce251305)) (q (w 0x7140e38e2595ae 0x100c04982031c4f 0x38ae3288cbe9c53 0x11c420d861d1c51) (w 0xccc00f854f08c6 0x3292231ce1910f2 0xf1c36e4ca58622 0x16fc23143c78796)))) (q (q (q (w 0x23e40e988e088c7 0x2b5c70cc60d16a2 0x38b609985549c53 0x6c20f838500de) (w 0x38be2318091003e 0x2ab2718c9e90e0d 0x25d43438e338bf6 0x25fc4bd88e51226)) (q (w 0x28be1698a2e9c6b 0x38de09981550a25 0x118c048801b10f2 0x76c0e244639c5e) (w 0x38be624892690f3 0x33fa71cc1550265 0x10e44924e3b8e36 0x234c71589229c7b))) (q (q (w 0x38b2152c2a5124e 0x6142a84e2b8036 0x38ae7158551831a 0x1b72716cdfd12b1) (w 0x36644b74e3f8e36 0x39064c1895912fa 0x107c1c2806f1c55 0xa5c3214e2b803e)) (q (w 0x14a445c4e43853e 0x2d6c4c14e459236 0x25f42fa860c9c8f 0x389e68b8e269c93) (w 0x392e4be8a731301 0x389a726c1c70c19 0x63400b823f1426 0x25ec326897e9c4f))))) (q (q (q (q (w 0x1c447234e4f90ea 0xe14713854e9ca3 0x389e71584630806 0xa6c715c23f0389) (w 0x6c71b8df49ca7 0x389e721808f1c4e 0x233271bcca510c9 0x395e4b78e558a5a)) (q (w 0x118c6c08e27002d 0x39662da87209c4f 0x39426c3cd871c49 0x396e2d1838b0806) (w 0x1c1c2318ac70a9e 0x389e7138df5065e 0x389a72ec1dd04ed 0x118c6c080171c86))) (q (q (w 0x10f41fd841c88c7 0x1bc03883869c4f 0x398624a86dc9cbf 0x11141e38e4d05f1) (w 0xf1e56b84030c46 0x398e22284950841 0x1074210801d10ad 0x251429389529ccb)) (q (w 0x39a6292896e9ccf 0x14944b64e6b92b2 0x1bc2737c9571cdb 0x26cc4bf4e7190ea) (w 0xa9447549b392f6 0xf141e385cb1892 0x187456b8e591c7e 0xa4c14f8e630dba)))) (q (q (q (w 0x37f2152c08f1cca 0x38e21e3c5a30e22 0xf1c70a4dfd817e 0x153c152838b0806) (w 0x354a152c3850aaa 0x1c5c36e43c782ae 0x292c1e287069ccb 0x107a152c2a50766)) (q (w 0xf1600c801510ae 0x215e48d8525123d 0xee21e2c3c50aa9 0xa9615283850aa2) (w 0x3942739c3850a9d 0xe2c2018e730b46 0x78e0f182769ce7 0x39cc383832f0aa9))) (q (q (w 0x144a152c385054a 0x37d40c28e739bfa 0x12542744e75854a 0xc4c17d4e77888a) (w 0x248c53989249cf3 0x39f634c89749cf7 0x35ec47b4e7f92f6 0x355e6ab88ea9af7)) (q (w 0x232740cc4d12dd 0x3792741cac707fa 0x1b7430f4e858e22 0x10542da8e770e42) (w 0x2cdc04982930116 0xcbc3838d81076e 0x37d40988e830a9e 0xa961528e7508c6)))))))))) (q (q (q (q (w 0x3a162d185bf1d09 0x3a0c2a782a5075e 0x360473a8df50262 0x24ca152c4630716) (w 0x2aa273ac9351026 0x30c417f4aa985a6 0x248468c88d29d0f 0x25d45d488e49a33)) (q (w 0x34a2744c97b1226 0x153a745c015097e 0x1902741c9b91d06 0xe141e24e8d853e) (w 0x23fc16982ee878b 0x390c1524e8f9252 0x3a4e73985529d23 0x3a567488d810771))) (q (q (w 0x22a5accb590029 0x18a274bc29f1312 0x20cc04685b50a4a 0x3a5c32084c70032) (w 0xe142a88d290a9e 0x154674a82a508c6 0x118c69f89b919bd 0x191a74bce95054a)) (q (w 0x3a6662885550666 0x1cc11e83631a21 0x3a2c04683b71c0e 0x118c74c8419082a) (w 0x3a5474b8e91054a 0xbfa152c5511b02 0x614099446386d6 0x1bbc4d9455182b2)))) (q (q (q (w 0x344656b86089367 0x274c00e85510aad 0x39426c0c2a5070a 0x62703c5a30716) (w 0x381c6c04e918b7e 0x1c447244d818806 0xecc4f48277038e 0x168c14982970716)) (q (w 0xb2473243b39362 0x6341d983b89c93 0x742a88d810aae 0x126c201838513a6) (w 0x2b1c2ab43b3854a 0x26ca2a8c091030a 0x354c2ab49b39c9e 0x24c1dc4d818a46))) (q (w 0x148c56381891ccb 0x126c62085871b02 0xbea74ac2a50766 0xa7c6334e979862) (w 0xecc2c28e5a98cf 0x1d9ce95054a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,15089733908562725355524),(7,9445872493556225515707),(8,53881774424083),(9,53881774465043),(10,113261375897747),(11,113261375938718),(12,113262785314974),(16,1080970574069645424),(17,35738154819623),(22,32988905922595),(23,8302034753246813757599),(24,14832083052),(25,999920078253678751),(26,106663500726279),(27,571991791252185129),(31,106663500726409),(32,106663500767378),(33,106663836401810),(34,109414427410578),(36,145140366901257),(38,11275534473),(39,13423018121),(40,13423149193),(48,15089778950057228369924),(49,1139541013624791229),(50,60480052191273),(51,120960574849045),(52,495452590437032015),(53,68726725124165),(57,13691617436),(64,14942214005766452543494),(65,8523669551),(66,7248076835),(67,120960574890179),(68,106663500832914),(69,106664373272722),(70,113812473921682),(74,2515206977083842388215272709423108),(75,117269973957713831009583108),(80,116561924366499),(81,120960574128226),(82,120960574128231),(83,68726658179163),(91,10404224894390134603803),(103,10182981046451145187346),(113,810733705035423890),(114,954848893111279762),(118,1252017190694215698),(123,86871620378770),(125,53881573122067),(132,57732997009081030029770888),(139,15121510078609214046209153087049875460),(183,8523096095),(191,67706930276891641863372936),(199,8228184716111026249864),(200,436884901674221599),(203,10625756950164884652056),(213,864779649745649816),(214,1008927823371681944),(215,1008911880453079196),(221,1342132618984276011),(235,10773132750418941878306),(240,94569275629730),(241,584364524697841972512619298978),(242,98967590576290),(252,10846928735012546469922),(253,10847144907794660253730),(254,10847144912193109418018),(256,11275657378),(257,11678318759),(258,11678310562),(262,314465787518850522659967598598),(288,1058459173606678686),(295,1342104578082299938),(298,1459212463790161989),(301,314474551308705528883357728772),(321,1342104577746755623),(338,8707912662465063198911),(344,11215908654132681343016),(345,11216124826914795126824),(346,11216124835161333678124),(347,11216124835161333661736),(358,41875570517270123637318566968848384168),(359,1080961229026328744),(369,118779101842672837326028818),(373,69826371084367),(395,959372286162698389),(428,68727060471853),(437,112162871140533),(440,1139522868595876012),(449,1135012671898730676),(450,14228742341),(461,118477608298068373619736582),(473,71335257482948740300398778),(474,1153060607727730907),(482,544759813796538558993397039262),(483,103916332343447),(487,954869236425367636),(492,123159530635348),(507,698225990808482368784529850389),(520,11953868503918762827842),(525,112163609419970),(526,116561655931074),(527,116561924366530),(528,116561924391109),(531,495452590436900937),(532,1468216364308684866),(533,1468229558850879559),(537,13624737991),(540,69827377897575),(550,8560212598639050645640),(561,918837140468826260),(571,423388948615307290),(575,3579091738697908314141),(596,8523489359),(606,119860459299015),(610,8781708645408259399851),(614,122608164495519),(616,508967237542584389),(617,752701700098635905929279029288),(618,12396644407632502292552),(619,12396716465226540220488),(628,1008921229322191048),(629,1080978823360118984),(630,1080987069898670284),(636,14757800629119163580434),(641,8892344074404200194208),(643,68724644552745),(652,117572721930475793989894150),(654,837759151493054619),(655,9445818464106941358256),(665,1008926177526521949),(680,8634076146023091658911),(687,14647093112288856678418),(741,9298212954429740531810),(748,1157548814259364036),(768,119989835645858775448993796),(788,8265069193209423577184),(789,1947304454500553425822304321011718),(790,91882494654151292298264608),(791,90069069184355891866329122),(797,1058450378654703789),(807,35738087776278),(811,172884213834883293242057598706275743481860),(812,8744815157811736830106),(817,69823149367319),(828,138554573168874),(829,1071985916682657955),(831,72544293987532511945261228),(855,16108085482),(856,112161730027669),(894,9334926305739763105938),(898,139103993340097),(905,572017632124346423),(914,14351864145614343290884),(915,103366643761215),(916,14499438098204019703812),(917,14765695045),(918,14647012050793696116740),(919,14794586003383372529668),(920,14942159955973048942596),(921,14794631044877875544068),(922,15089787958356128956422),(925,3252489),(926,132507057873052),(927,7416419872882147139732),(928,14610163604140780027908),(929,14794640053176776130566),(930,14942204997467551956996),(931,117570176023058208151322642),(932,14351918195407746891782),(933,105011884204135),(934,14610172612439680614406),(935,3186987),(936,3219733),(937,128651384201310),(938,3219749),(939,3252501),(942,3252503),(944,3186971),(945,3219739),(951,14314907612571175788578),(952,3219755),(953,10810134324956612395012),(956,3252519),(958,3350823),(959,3219787),(960,3219805),(962,17614096474918247351157474233877225490),(968,3219821),(969,3318087),(971,3219773),(974,14832083004),(976,1582186424452580546205703156662278),(978,106663500726277),(980,3219781),(981,3252549),(982,123159531028564),(984,3187015),(986,3252551),(987,3318091),(989,3187019),(990,106663500726289),(991,101167217483883),(995,1947311891813782304171306845863940),(996,14832607357),(997,873800593164091450),(1002,873790697559441448),(1003,237713202851774099552966148102),(1005,106663500726374),(1009,927837191354384408),(1012,873797294629208116),(1013,900826588974825544),(1014,1053948976305422442),(1015,106663500726398),(1016,8707921669664318021834),(1017,1008912980031717472),(1019,69826371133531),(1020,172876403910419723494068121908872589918212),(1021,1135013769598091388),(1022,14942547288632491999256),(1023,35738289020965),(1025,56826413176181623748255826),(1027,4899495972),(1029,8892402629997261094961),(1031,292766415063523360),(1033,69826169856062),(1035,69822679760927),(1037,623992207993834854914769485984),(1039,77380144857966262831554733),(1041,292768064196722733),(1043,106663500726326),(1045,873803891698974784),(1047,4685896383120481574938),(1049,954869784503271508),(1051,72542707243241762295095399),(1053,69825297129503),(1054,88255569576313871021703172),(1055,59380540481577),(1056,436884902009765913),(1058,130857655943341),(1060,32989308690473),(1061,2576059161281805791331996049473540),(1062,828761848514101396),(1064,68723436593193),(1065,9298240007917838893258),(1067,123159530913850),(1069,1071986469458288813),(1070,14295793821),(1072,7859249836836194402440),(1074,15034024088),(1076,1157557611157856458),(1078,11275321414),(1080,69825297080375),(1082,131957099831405),(1084,815245002385178787),(1086,959370086870974617),(1088,69825498456095),(1090,1071986469458370723),(1092,11216124833512066236456),(1094,62871559093858649462595682),(1096,59927746158624),(1098,1139540462862295221),(1100,123156577296424),(1102,94569476980901),(1104,878300893853974677),(1106,33538124881958),(1108,571992890495377446),(1110,68726724976693),(1112,815244452293714068),(1118,13423018069),(1218,117111143178393),(1219,828761848581218452),(1220,1071986469458452675),(1221,14462598659850004201478),(1222,2089281327771039405301756061679620),(1223,2089281327771555914135819929124868),(1224,68726725025845),(1225,68727060570165),(1226,69826370822199),(1227,869299194237984922),(1228,139104127639708),(1229,77379554359468630784475293),(1230,2761035),(1231,210470662604424519479910858758),(1232,140209296686012100231980354602061877264388),(1233,1062978719374139562),(1234,14315105791298295660616),(1235,1541621601013594069809542570573828),(1236,14499483139698522718212),(1237,1582216129875072045039775274549252),(1238,1071985916615409820),(1239,1139541013624758459),(1240,139103053766828),(1241,9298240005709620805700),(1242,463904850171019305),(1243,869298094726176922),(1244,999920078253678739),(1245,8117553784117240520858),(1246,990909022586830869),(1247,7010609527555657932954),(1248,140754468577483),(1249,130305752391836),(1250,60480320782378),(1251,51131250548765),(1252,68726859587658),(1253,103366240927781),(1254,62129789820970),(1255,1071985917487964323),(1256,2711877),(1257,121510263562434),(1258,1769969080590188548),(1259,1139543212715417813),(1260,7248601124),(1261,68723436593188),(1262,116554340130821),(1263,71938096872088344611627174),(1264,1153045213624926367),(1265,69825901322319),(1266,6912770084),(1267,68725987041340),(1268,139101912703165),(1269,1013431976647631002),(1270,77380144655277889508679840),(1271,9445818456959444656288),(1272,69825498669118),(1273,14966317118),(1274,139104395894977),(1275,120960574922947),(1276,129207314800794),(1277,68725651284027),(1278,959366237774971033),(1279,77380144655278989221634208),(1280,68727060881444),(1281,1237820680773418691505349101235053078585147398),(1282,8523472958),(1283,120960574922953),(1284,123709353992393),(1285,69826572509246),(1286,77380144799411771899748512),(1287,14966317166),(1288,69825901371471),(1289,113262516822174),(1290,69826572509222),(1291,6912786470),(1292,7382818886),(1293,69826572509254),(1294,139104396091548),(1295,843781),(1296,69825901346895),(1297,14647124667723489001476),(1298,10067107911),(1299,1153060607593291957),(1300,30240126828564),(1301,5),(1302,999919527357014163),(1303,562984042241630234),(1304,869297544769216676),(1305,77380144655278989020307616),(1306,8389533756),(1307,436901395019841584),(1308,69825297129527),(1309,69826370871351),(1310,128651249950725),(1311,16040058974),(1312,70124486727690471777525896),(1313,15786225513309700026372409321471393796),(1314,1139516820946329748),(1315,8301904120816382165128),(1316,9445602263833278406807),(1317,1153060608667246785),(1318,1153060607593291933),(1319,139104395944129),(1320,62129588052009),(1321,1067481769648562348),(1322,7248633924),(1323,1153060609002741948),(1324,2576143350272859703850055873200134),(1325,59380205264969),(1326,68725651284021),(1327,8389484636),(1328,77378373691270222939275325),(1329,117570471166459236979884036),(1330,14315015698961427202052),(1331,35738087759908),(1332,382841706011574301),(1333,572015983460884535),(1334,68726657916981),(1335,817073675336435017756311044138),(1336,34088551882774),(1337,7584178244),(1338,8389484604),(1339,7181344845),(1340,56629546901545),(1341,139102986403949),(1342,120960574455877),(1343,292766415063498774),(1344,120960977551455),(1345,68726054035529),(1346,131398552535078),(1347,69826169856038),(1348,810737553594581141),(1349,69822948237350),(1350,69826169856070),(1351,572010485097439291),(1352,7248633892),(1353,69826572542046),(1354,1153060607929049276),(1355,139104060407869),(1356,12818833502),(1357,131404995027042),(1358,508967238280683561),(1359,29140413915156),(1360,56629412667433),(1361,32988905938964),(1362,12684599388),(1363,508966136890007593),(1364,292768064599400474),(1365,60480052191267),(1366,495452590436704297),(1367,594282554151237353505874608290),(1368,15905603652),(1369,120960977551519),(1370,1153060607593291963),(1371,69825095778335),(1372,69826572509278),(1373,1139543212782231701),(1374,314474553079723567647203311620),(1375,59380540547113),(1376,1416248422593385540852269279136796977997594628),(1377,14294753301),(1378,32989040255012),(1379,128656686538949),(1380,131405465313438),(1381,62129588461638),(1382,4543806986609470246422481086881928),(1383,8855500134099086557358),(1384,32988906012713),(1385,927847088032825408),(1386,8389533788),(1387,1917027),(1388,68725651234869),(1389,113261375897702),(1390,68723033915421),(1391,68727060840516),(1392,123709756711060),(1393,69826370871355),(1394,2988701340650118127652),(1395,418870503634599965),(1396,571992890495377430),(1397,10403119255),(1398,58337681405927365620793497),(1399,129758144053359),(1400,68727060938832),(1401,12482682931),(1402,8670969634721742938284),(1403,53882177364018),(1404,35738087776294),(1405,524942193923181557990164701330),(1406,923343489412317364),(1407,139103322218668),(1408,139103053717676),(1409,927840490963058740),(1410,131957302050973),(1411,105565599555678),(1412,105561639993403),(1413,571990141984759834),(1414,97926976263849039387459588),(1415,7382818854),(1416,72846562344937562689839280),(1417,855787295844180133),(1418,72846562326919315621159088),(1419,1080980467190964308),(1420,1058459725174702275),(1421,123156108107928),(1422,1058450378654703779),(1423,170159130026328651384667212895127003594756),(1424,69826169856094),(1425,572015983461146715),(1426,495452590436933699),(1427,436884902144081945),(1428,68726725288027),(1429,7416419872882147139734),(1430,1053958868621434964),(1431,8560226109437932544153),(1432,102266259726501),(1433,104466155388989),(1434,1058450378654703791),(1435,131404525985950),(1436,69825498406943),(1437,69825498374175),(1438,954832947575119956),(1439,61026586738735),(1440,508967238280912973),(1441,68725651185693),(1442,68725986730013),(1443,9445818463007429746864),(1444,1067481766225600674),(1445,77378373745326615895974041),(1446,14647174186978827886626),(1447,837753102098219032),(1448,8389484612),(1449,9445746396615688069273),(1450,7637875394953573073032),(1451,1062978719374237866),(1452,71032583247640517277892755),(1453,128651317190724),(1454,1004404981955256466),(1455,4169450608248899780682),(1456,1080992561952964667),(1457,128651317190765),(1458,105561639608379),(1459,122609439637699),(1460,1085498367852232860),(1461,8892402629444485013660),(1462,131403384914083),(1463,328789163828871193),(1464,128651249950774),(1465,959372835851509917),(1466,2292152470062705267505270049783812),(1467,1044957722989633672),(1468,8781713157803979694253),(1469,34088820334630),(1470,35738087759913),(1471,127961291594075644193300841144209903845382),(1472,14227890260),(1473,18444620622985982013049774640757604358),(1474,7181320242),(1475,58830784667689),(1476,53881573171253),(1477,14462675234789779685392),(1478,12212095882857438904326),(1479,1153060608600088769),(1480,959320600256856100),(1481,1703910586891928834940339568640004),(1482,139103322153108),(1483,6936804533563641110676),(1484,21103076649220553042591711637287256068),(1485,139102919499924),(1486,172881887604689214683500412041150859362308),(1487,69822948237334),(1488,463904850439495721),(1489,14462675240287337824262),(1490,62129789821002),(1491,508967236401635369),(1492,572015983460802601),(1493,292763116193030185),(1494,32439150157865),(1495,508942496182009897),(1496,53882177216562),(1497,58829979541554),(1498,571987392601514009),(1499,30830486434547406045691932),(1500,50516018673282499037405266477230358552),(1501,1080956278068961333),(1502,9445746397716005003417),(1503,69825297129531),(1504,14351949740946371952644),(1505,2515296122368746694291070814126084),(1506,113261375897751),(1507,572019281995718711),(1508,1416248422593000071080116403602661934895251460),(1509,32988905766931),(1510,1153060609002922204),(1511,382851601616224292),(1512,119860995301466),(1513,97314363261008),(1514,14228111457),(1515,1080987064394965088),(1516,572019282264154167),(1517,123157382602804),(1518,128657827389637),(1519,1153060608599883932),(1520,60480320806954),(1521,62129789739085),(1522,59378191736873),(1523,9445872508951267606709),(1524,68725584339004),(1525,17946525262416725070387565329289281540),(1526,77379480572492335946268831),(1527,46733204037661),(1528,1071986469458256035),(1529,864760955027710016),(1530,59379332751396),(1531,1270064574820999191),(1532,698092031129903154),(1533,61026049794084),(1534,3557105681),(1535,959348092879462453),(1536,105561572499515),(1537,14499523693536048365572),(1538,1080980467325198420),(1539,8855491120847215517792),(1540,8634085102639039438944),(1541,1080962875139153972),(1542,1801489334609272867),(1543,10182981050299704344597),(1544,98967321272372),(1545,7181082669),(1546,1947341606001797778061369811271684),(1547,7600842277073078861864),(1548,765704306636906655),(1549,8389042221),(1550,8154289629232989634696),(1551,8389091373),(1552,98966247841844),(1553,68726389317673),(1554,118479416146543790858043398),(1555,562984042241605677),(1556,8855247873136459685929),(1557,29139809886228),(1558,14227873846),(1559,72845197051658138817970329),(1560,112163139592373),(1561,30239925592086),(1562,1008876141962575931),(1563,1032291),(1564,572013781484757033),(1565,140754468741339),(1566,98966449619093),(1567,69825834238011),(1568,128106796474565),(1569,1342130966160039973),(1570,1053947873505157184),(1571,1153060609002479789),(1572,123157383282747),(1573,15033417753),(1574,13422805089),(1575,70125113957525223174865049),(1576,13624737989),(1577,120960574906568),(1578,60480052076579),(1579,139104059367485),(1580,91882494649639995888156680),(1581,61026049794056),(1582,69826572410959),(1583,68725651234845),(1584,68725986779165),(1585,1134976933407744059),(1586,1080994766009639021),(1587,9445818463005819003055),(1588,8560244123836442230920),(1589,138552693194825),(1590,116561118044224),(1591,131955623329817),(1592,91882494649638896376512520),(1593,508953492304863273),(1594,1153060607929049248),(1595,69826572542014),(1596,1153060607929000124),(1597,128653061865545),(1598,869297544567750809),(1599,1927017100693637863179502787624964),(1600,62129588314185),(1601,69826572066863),(1602,1153060609002799285),(1603,7584202769),(1604,5503361059),(1605,1468216364308684869),(1606,77379554481075716596400280),(1607,54429852540964),(1608,59377654865956),(1609,8744810636617775857818),(1610,8302034753246813479067),(1611,104466155413658),(1612,1067456478330593434),(1613,995398884292640925),(1614,990912328102273181),(1615,18776927656597554358921924727409786884),(1616,139101912670389),(1617,138554371817629),(1618,959372836119945369),(1619,1135020367473262716),(1620,68725651284013),(1621,59930027982901),(1622,1724175665335251888982071854546948),(1623,1139513522209980564),(1624,68725584134173),(1625,1013431976714698785),(1626,508942494772543524),(1627,1751954682080706564),(1628,68725584175133),(1629,35737685041172),(1630,1004406083547381919),(1631,59380205002793),(1632,8389140525),(1633,8855491096660711178348),(1634,3557056532),(1635,3431477241615011430436),(1636,441403896477818930),(1637,10847144907794861588519),(1638,1071986469458370735),(1639,463924640843374628),(1640,69822679760943),(1641,35737685082157),(1642,1139534415548391612),(1643,69826572460111),(1644,35738289045533),(1645,869299194237984938),(1646,851282594758877330),(1647,122058811130002),(1648,1139516821349032106),(1649,67707889606683557887197330),(1650,1541621604640814286542195166150660),(1651,1008922877783982226),(1652,12175256455500821782597),(1653,873787398353469537),(1654,68726725189709),(1655,981897982089142466),(1656,130305551278274),(1657,9298167941526634266821),(1658,884741),(1659,8892344074403931758752),(1660,118479416074478498493890566),(1661,68725987074108),(1662,113261375897654),(1663,9445818456959444811977),(1664,1153060608600146101),(1665,1153060609002799291),(1666,139104395993275),(1667,102265387180183),(1668,130306960498860),(1669,59928887050277),(1670,995407680587128986),(1671,846777897163497635),(1672,15704358980),(1673,1067465274222354596),(1674,918837140670292132),(1675,1062978718233223331),(1676,128655344074810),(1677,131956429430987),(1678,1139515171880214698),(1679,1085498917607686291),(1680,77380144857966264442167465),(1681,37386952409108),(1682,120960574726297),(1683,76171182081805395611517137),(1684,990912328102273171),(1685,103907405889556),(1686,68726725238869),(1687,8389361741),(1688,8389484580),(1689,986391685037899923),(1690,59927746297901),(1691,7248601156),(1692,1139531664554631277),(1693,572010485097439287),(1694,508942496047636512),(1695,1058467972988494019),(1696,62129655504975),(1697,562985691710357549),(1698,68726725025851),(1699,8855301945473475936348),(1700,69825901084719),(1701,69825901109295),(1702,69826572116015),(1703,68725181480989),(1704,68725181521949),(1705,102265051635863),(1706,9298167940976408625325),(1707,837768498012176421),(1708,102266661404723),(1709,172882053737965714429857608114666477846534),(1710,1541606744826354489052078899593220),(1711,111608819728491),(1712,5192893617573520432040601749684385),(1713,8855247873140889280564),(1714,8818602112113389314100),(1715,860274950338150547),(1716,633901773564607956040913002689),(1717,109963243069492),(1718,98966247743540),(1719,77380144655277889710039200),(1720,77380144848943669944123561),(1721,8892344075503913148569),(1722,88255385108873683681992741),(1723,508967238280945743),(1724,60755311630180695435149465),(1725,1053941277374930996),(1726,1080992565509521460),(1727,8080592741425252483229),(1728,8191340768109398540444),(1729,172884213834883292638738531170358724182020),(1730,596755109204247389549368688792),(1731,71335257280263115957944388),(1732,8892398120349648781472),(1733,7637866384454172639403),(1734,9445872505652464279733),(1735,927843789497942074),(1736,8707921659766498492578),(1737,123709890928812),(1738,86871620378773),(1739,1139541563380416668),(1740,68726658179157),(1741,2367765),(1742,869298094323474580),(1743,869298094323507353),(1744,1067454278904684692),(1745,9298154414233064259749),(1746,123151745097767),(1747,1080969471201894455),(1748,1067456477927940244),(1749,103915929772194),(1750,121510733455532),(1751,9335137999664885350570),(1752,56628406009901),(1753,2089298664070889265111775794298884),(1754,2210970833029067331860461986643972),(1755,626463553862685261213461602450),(1756,7859177769894965215396),(1757,145655974592827369775372087065332959723524),(1758,1139522868595875996),(1759,139101912670395),(1760,112163139592379),(1761,557140121178913982342218612888),(1762,65893504672012992762839186),(1763,72846377827951733141807264),(1764,4685765761687313858602),(1765,8892398125847408255189),(1766,1153060608667197621),(1767,1153060609002741941),(1768,1139539911093215405),(1769,77682376290325531360313508),(1770,7527140877968797434009),(1771,1067457577909444781),(1772,56826302738952798155849876),(1773,465521072037501322492722258073),(1774,122059683864726),(1775,123709353722004),(1776,1080961229026295973),(1777,8892344059559182278782),(1778,113261375897726),(1779,58337459986447837458366600),(1780,752705326396335277715820445721),(1781,122105640144517021665919008),(1782,9335011869184880877721),(1783,53881573171219),(1784,995403832497774773),(1785,941365035351441603),(1786,1053963273782206618),(1787,1153045213423902880),(1788,123710024827006),(1789,481941791554527273),(1790,102265185853589),(1791,1135026959710658645),(1792,105565935427742),(1793,8892402629446632841372),(1794,8892402629446632571036),(1795,1135035763924656196),(1796,1947341606001797800579367948124164),(1797,1135039063197188164),(1798,463904850171043881),(1799,1139540462862434491),(1800,7822176154119836434485),(1801,131956428636245),(1802,1080992567657136196),(1803,64080005230591513344573586),(1804,8633886966796362989636),(1805,1008876143908888672),(1806,9335133494965008302267),(1807,1080992561953112102),(1808,131957099724838),(1809,1135006073419169860),(1810,15704031268),(1811,128107333345477),(1812,1053941280126509124),(1813,842269348727128227),(1814,122610245075070),(1815,9298167921732807360636),(1816,1139540462862434497),(1817,495454789795504169),(1818,1135039063197548668),(1819,8265100721706625368245),(1820,837756402512601234),(1821,8892344075504718520513),(1822,8855274894738653503546),(1823,72846562344933714600403120),(1824,1135035763991937150),(1825,129758144225455),(1826,116560716038202),(1827,138554169606212),(1828,76473450493255290950525101),(1829,131957099839556),(1830,11073765444),(1831,138554573144173),(1832,1135035755266605118),(1833,860290344910356643),(1834,10201579617),(1835,15033630846),(1836,1157563657666388160),(1838,71333560148283137287602339),(1839,1135019818925662394),(1840,77380144857966262630260912),(1841,128107333427397),(1842,113812272791710),(1843,128657089167466),(1844,15033417813),(1845,15034122366),(1846,138553498501205),(1847,138553499222140),(1848,131957099831356),(1849,990909028493410459),(1850,1053947874444312638),(1851,1049461872507076805),(1852,846776247090618516),(1853,1080992565912174650),(1854,1134976933408137323),(1855,1135035757481656431),(1856,15034024062),(1857,70730351792736861527957666),(1858,1004423125105098814),(1859,918840439003709588),(1860,1135035760233144444),(1861,67405731997299143102152851),(1862,1062978718233256111),(1863,837768495193620500),(1864,1004423126514516126),(1865,8191345281055881379998),(1867,918840439205175444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2422356,get4 s2422356 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2422356 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x396e72786ef1c15 0x62474ace430771 0xa9424d8c410a46 0x3a341dc4e998766) (w 0xa9474c818d0a8e 0xd0c47643b38766 0x2d5c00b4e998692 0x131c00c4b578476)) (q (w 0x3a760e2808a9d37 0xf261e483cb0bdd 0xbfa732c0911cc9 0x254274fc16302ca) (w 0x3a864a989591026 0x3a8e4a4852b12d9 0x24a2752c58100e5 0x11c43594ea79892))) (q (q (w 0x8f432186471d53 0x274c1524eab9c86 0x3abe72786089d5b 0xedc0c4818d0a45) (w 0x15ec3908c671d63 0x11146208ead0b0a 0x3ace152849b0836 0x152475acaeb0a45)) (q (w 0x118c65282650676 0x78a75bcdad06c6 0x388c714823d16ae 0xec41b182c91d6e) (w 0x100c6208eb3075e 0x36b428683b30936 0x2d5e1528ead0b0a 0x38a60498e7718cd)))) (q (q (q (w 0x25c44708e0d121d 0x2d5e5ab86209c1b 0x106a2a8c18d0aa1 0x393c6884e778c3a) (w 0x260456f89829d67 0x36b47558eb295bf 0x39dc1d984030b0a 0xa94756849b16ae)) (q (w 0x2624355801896af 0x100c0c68e071c86 0x393413b4e0796ae 0x2b5c75882931c9b) (w 0x3aac6b98eb49d57 0x62197c32f0666 0x268c1974eab8992 0x155c2c0833300e6))) (q (q (w 0x398c2018e0719e6 0xecc5ab83fd07f6 0x361a197c2a50936 0xdbc75882970526) (w 0x2d5c1fd8403149e 0xcbc1d982a51362 0x381e11e86469b0f 0xa9419789b11b0e)) (q (w 0xcbe5ab83fd0766 0x15443908e29076d 0xa94197857b0b0a 0x38a6295896e9b0f) (w 0x3a142ab83331c99 0xd8c1d7838b15ae 0x188c1638d871b5a 0xff41d984030aa2))))) (q (q (q (q (w 0xcbc20a82a51b5a 0xcbc6d68e0716ae 0x2d5c1fe83b3054a 0x15642018e5a865f) (w 0x1c026c3c2a5065e 0x26c41b7857f0e46 0x642df84c89c9b 0x361c3578e4d075e)) (q (w 0xfec1fe83b30aa2 0xa94731832f16ae 0x155c0c68e9a854b 0x191c72189890666) (w 0x105430f455187fa 0x2d5c2a8832f054a 0xa4c13b42a58766 0x16dc264432f852e))) (q (q (w 0x25cc34c89788767 0x1a3c34489708aa3 0x14944b445518aa2 0xa826c3c95316af) (w 0x2445634e4d8da6 0x3a6e2a78e931d0b 0x4ca756c57b13a5 0x16144e94eb1802a)) (q (w 0x3ade0e988fc9d67 0x3ae6491838f1269 0x24e275dc69915c5 0x153a75ec927071e) (w 0x3afe628841b0936 0x34942a78e851b09 0x153c74d83849b0b 0x243c5b88a549d0b)))) (q (q (q (w 0x3b0e5a889229d83 0xd3459f80391355 0x2e7c40b8c27140a 0xb641cf8b0b132a) (w 0x244c34c89948073 0x3b16493897512f6 0x3b02763c4450bcd 0x39c68c8e89173e)) (q (w 0x100c723843d0a46 0x3b2675f861d1d7e 0x3b06760839f1d85 0x247a631cc63124d) (w 0x1c42761c9190a56 0x395c760cec51d82 0x100c7608e469d8b 0x1c32764cec90b46))) (q (q (w 0x3b2e5a88e7d9cfa 0x33da766ce511d72 0x2fc5cd4ecf8352 0x10742aa806f16ba) (w 0x3acc7428c510836 0x61c6fe4ed19d92 0x3b566fa8b9b1da7 0x3ac437f86c31c99)) (q (w 0xa9410081870b7e 0x2d7400d824b0c3a 0x1c41c2855500de 0x3a147688ed5083e) (w 0x2342125cec91d66 0xe7c4834e4d83a6 0x3b4618881109d93 0x222579caf31ab1)))))) (q (q (q (q (q (w 0x1ac405f8d5997e2 0x212276ac5531d26 0x305c6c78b031d32 0x6c6c84ed7802a) (w 0x3b662aa8b5d1b23 0xe1403780710a9e 0x3b4c2aa4edb883e 0x2efc3e54edd8a9e)) (q (w 0x1cc5f887ef1056 0x22a76fc0e101b2 0x91e039824701ae 0x91c11b8ed7194d) (w 0x3b5e3218edf0482 0x37946c78bbf15a5 0x168c76b8edf8d5a 0x3b7423884191d26))) (q (q (w 0x92c3118edb0a26 0x355c4f289209daf 0xe143204ee19892 0x5546a985229dc7) (w 0xe1428985c10aa6 0x188c21e8ed71566 0x3b966ac80729daf 0xb32773c123025a)) (q (w 0x62c2dc80c31ab2 0x11ac0478ee70aa6 0x3b6475f4ee99566 0x18740378071091e) (w 0x3b5e1258ed71cee 0x33ea42dc85b0db9 0x1fcc76f8cfb8686 0x5c3fd882b0f96)))) (q (q (q (w 0x216c3568d1f0d56 0x1c8442d4edf8e42 0x3bae11d864690b7 0x155c776c18b0185) (w 0x3bbe7758089025a 0x3bc60ee82030389 0x30c42680ef0639 0x18fc7708ef10112)) (q (w 0x23c42d8eef0a96 0x106c73b84451dbe 0x274c2868dad1d5a 0x92c2018ed70936) (w 0x906120864281df 0x363c3ea8c39104d 0x8dc00a8de515b6 0x3b742388241048e))) (q (q (w 0x3b8c20c86430a26 0x3a4a123c24b0c46 0x1aac6f283c5141e 0x92c12386850d5a) (w 0xf161a4832a848f 0x107442dcedd0a25 0x91c73b861d091e 0x38406c8ee4848f)) (q (w 0x154c28985b91dc2 0x39dc1c284031dce 0x92c1238ab308d6 0x1cc72e80889daf) (w 0x3b7e07080d91862 0x144a772c1a119ed 0x18fc7728ee11dbe 0x314473b8ed70d8e))))) (q (q (q (q (w 0x91c559846b070a 0x91e077824b0806 0x143432182651d0d 0x3b5e24d89d31b5a) (w 0xf8c1ef83110359 0x92c1528ed70d86 0x274c6d682c91d5a 0x30a0d6c49b1862)) (q (w 0x3b9c5f8808901ea 0x29240c085229daf 0x6b476b86c307c6 0x39dc1648ee11862) (w 0x14346d68ead1882 0x3bc123849b13a6 0x3be12582a50806 0x245c0c0c3951201))) (q (q (w 0xe041338d96835b 0x10645cd8ca102c2 0x293c38386c31dc6 0x188c0778eb3179a) (w 0x3b745cd42478496 0x39dc30e848f083a 0x3be0778eb3048e 0x144a123c4c1158d)) (q (w 0x92e74d8df51da6 0x242a524c0ef0c41 0x25aa74dc9070a4a 0x382c71685251c36) (w 0xe142a785b51c2a 0xafc1ef4e1b8806 0x3b7e21c89369daf 0x2442777c9331272)))) (q (q (q (w 0x77c17c4ef18872 0x92e1258e1a9de7 0x100c12585591cb5 0x8dc321424b81de) (w 0x249456c88fa9c37 0x196c69b89209deb 0x1aca77acef515b2 0x3a4c76a8ef7811e)) (q (w 0x3b562a784710a26 0x3be604786b31dcd 0x42c0878315035d 0x249c5848982835f) (w 0x190c34286f31df7 0xbfc743833f04ce 0x3bd46b24e8783be 0x3bd65e282370c86))) (q (q (w 0x23c07a86b31ab1 0x3bf60ec81c49ab3 0x3bfe4b6852d1195 0x3bf404580f11dea) (w 0x2f1411b8643053a 0x148c2388e871ab2 0x161c2868dad1b02 0x10f42018ed50ab2)) (q (w 0x292430f8cf30832 0x712524c0ef0496 0x1c476c4d5983fe 0x274c20f838500de) (w 0xbc46b288fc9d0f 0x22c1208b6d038e 0x2abe00b8aae9acb 0x3145578af31ac9))))))) (q (q (q (q (q (q (w 0x2abe03980e101ae 0x356611b8d590115 0x2b6c00b88371bc9 0x30dc56f4837994e) (w 0x190c342870d15bf 0x20da61bc5a3046e 0x30dc5574837802a 0x191a557c5bf106e)) (q (w 0x144c6d68547046e 0x3a1c20c8403155e 0x2482557c5bf106e 0x21c44924c37987e) (w 0x30fe61b868f1222 0x92c30f8aaf1491 0x92e52485c101de 0x3ab42a78e930709))) (q (q (w 0xa643234a498496 0x16d45244aaf8c82 0x111464a4a498496 0x29242dc8ebf0aa6) (w 0x2442125c24b1d5a 0x1c32524c90f14e6 0x168c7258d658aa2 0x3acc74280ef0806)) (q (w 0xc744264e878496 0x3b667598eda9dab 0x1c8a76dc0bd0081 0x3b6420c86ff1c62) (w 0x92c75980ef0c3e 0x36440994ed99d0e 0xe1403780710aaa 0x3a1c1258eb3083e)))) (q (q (q (w 0x1a143868e8e9b23 0x1cc65082671b2e 0x31476e816108d6 0x3a4c19f85a315c2) (w 0x3a1c76c8d910e0e 0x154a6c8c24b1d66 0x1bfc39185b9192a 0x314438389e9088a)) (q (w 0x2445598ac708d6 0x92c75980ef1b22 0x92e16c86e881df 0x2c6a3b9c77303ad) (w 0x2c6e1ef83e3062a 0xcac19482850461 0x24cc69e88de992b 0x13c18c821c9a7b))) (q (q (w 0x3a1e0ba811c9b23 0x190c5648e9d0d65 0x11c42db854e9593 0x16e477c85529d27) (w 0xf1c2914e9d9d26 0x242a1e3c5b50aa6 0x24da01cc91f0072 0xaec13b4bf397e6)) (q (w 0x11c43f84eb3846e 0x3b6606e85128fe3 0x5f436186c50bd9 0x3bd62dc85531dce) (w 0x1c3277cca931249 0xe5448b4f01987e 0x24841c789329e07 0x300660089289e0b))))) (q (q (q (q (w 0x154a060c0c10081 0x17a429181a71aa6 0x3c1e222843d0b6a 0x248a784c0c505fd) (w 0xbe25b0cb611df2 0x3c1277ccc31061e 0x3ae63888eb90d32 0x2544785c52512cd)) (q (w 0x247c75d89309e1b 0x2fcc3864ebb92ce 0x16d42a74f0f977e 0x23ac52e89169e23) (w 0x2be274cc6f31d32 0x1a1477d4f1383e2 0x2abc3f88ace9df7 0x3c560488dfc959f))) (q (q (w 0x3c5e76e8df5158e 0x3c664678aad11d1 0x22c0468089106d 0x234c55089209e37) (w 0x190455786b29e3b 0x38ae71580169e3f 0x38ae71581ff106d 0x23644a98ba9120d)) (q (w 0x20c4d54f2192a2 0x3c961c28f109e47 0x168c7238ecb1b0d 0x3c946738d170a9e) (w 0x22541c28d290806 0x71c3074ecb81de 0x3ca63438a9c9e4f 0x2c82765c9d31d95)))) (q (q (q (w 0x3a0c3ed87ef0b46 0xcd411e82390fda 0x38420c836b00e6 0x3c42795c51301b2) (w 0x3bc1528f2b18a2 0x33ac3f94f2b9d96 0xdac03983350472 0x33ac20c886499d7)) (q (w 0x144c07080d91e56 0x3bc76582a51a4a 0x3cae328893499d7 0x118a796c3611949) (w 0x36b4589c36b1626 0x3b2c675849b0a1a 0xcf2675c0ef054a 0xe544864ecb848a))) (q (q (w 0x1c6c2f34f2f9266 0x369e6d389109e63 0x2392300c6010e99 0x8541504eb79d6e) (w 0x239c55088fe842b 0x3cd652888d09e67 0x238448781d31589 0xdbc3834f3791f2)) (q (w 0x243c1ca89349e73 0x123c09480729e77 0x233279ec54f0aa6 0x3d064ac8f3f8a52) (w 0x1f6c3f68b210fdd 0x3a0c2d18bdd1a52 0x2d4479b4e8381de 0xdbc7574e239c46)))))) (q (q (q (q (q (w 0x100c79e8239066a 0x16fc00b4eaf95ae 0x3d1619a823f1e87 0x100c7058e71067e) (w 0x382c2da8e1c9c17 0x3a0c7578bdd1566 0x1832705c2a501de 0x3abe56b8e191d6e)) (q (w 0x187411c833506de 0xa942018ebf1e7a 0x382c0778e8319d6 0x33ac2018eae9d7f) (w 0x7fc51f82a09e8f 0xb2c72385bf002e 0xa9420183310712 0x4a455985a31d06))) (q (q (w 0x3bc75f8bdd0aaa 0x3d1c73b807119d6 0x3a0c1528f451c16 0x3bc75f8bdd1566) (w 0x237c34c88e08713 0x1c346bd860d03a6 0x1cc20c8e2d15ae 0x1c1c2d1840306de)) (q (w 0x15540948ceb0c46 0xe240778ebf17ba 0x3d0c0ff82a09e8b 0x3c19886c30da6) (w 0x3d1430e841d0e0e 0x2f742aa8ab30712 0x3a0c07782a51d7e 0x2a843ea400f9c16)))) (q (q (q (w 0x5a1c4c7e90fb6 0x9c41c4867b16da 0xa9420183351372 0x154c097854f08e2) (w 0x3c0778af5047a 0x9c4564441d99d6 0xcd411e812f1372 0x11c411e841d1cee)) (q (w 0x153c2a98af5091e 0x107600780ef054a 0x1f562aa83310c8d 0x1904564ca3f0fdd) (w 0x2ae43f74e0b9a52 0x3a2a741c7db0042 0x1cc0b08e831dda 0x168c19e823d0486))) (q (q (w 0x3a0e3ea854d1d96 0x168c705854d066d 0x107400780ef054a 0x3c07782a5163a) (w 0xe247748e8a9c17 0x18fc039836502c2 0x153419e823d0486 0x1f542478dbf0faa)) (q (w 0x153476543898806 0x11141c44e8b9a2e 0x10747458ceb0c46 0x382c15280ef001e) (w 0xcc456486448713 0x39dc2478d290aaa 0x3a2c2d18e0b0712 0xa94077800f083a))))) (q (q (q (q (w 0x1f542478e828663 0xa9420e83311c16 0x2382007c00f01de 0x38c28943319642) (w 0x10766b28e468713 0x2acc3f88aaf0031 0xa6473080728fab 0x28e44874299846a)) (q (w 0x3cbc3f8c699126a 0x2b267238e510e1a 0x34a625c84c70db9 0x34a400c82350669) (w 0x28fc36e4e0b858e 0x16fc00c82c11ca3 0xa947058073092a 0x3a0431181290b46))) (q (q (w 0x100c6e08ac89c17 0x3a0e5a88e669cc3 0x382c73084171cde 0x2acc3ea85a30806) (w 0x16d400783fd0aaa 0x382c30e8eae9c17 0x3c1fe87d50806 0x391c24a8e509c17)) (q (w 0xb0414c833506d6 0x100c31185bf0032 0x6214cc5a3054a 0xcd411a82631a52) (w 0xa64209807306d6 0x1f5409482a51c16 0x3c1fe85551566 0xb0611a8e908533)))) (q (q (q (w 0x85611a821504ed 0x382e3868e831cfd 0x382a728c5271209 0xb040394e0b8b46) (w 0x149429389408583 0x396438d83cf1cc3 0xb0420984170c46 0x2b22160c2a5066a)) (q (w 0x105c7054ac98b46 0x391c5648dc10826 0xa6409482c10806 0xff43ea8ab30aaa) (w 0x100c20e4299801e 0x3c1fe87d50b46 0x3ce403942998532 0xff42aa81290532))) (q (q (w 0x1a6479742c1801e 0xa6220ec70d0e22 0x10747334ac98e0e 0xd9c68285a31cd6) (w 0xb0420984171592 0x3c1fe82990faa 0x1c1c20b8dbc8533 0x23c40e988d89593)) (q (w 0x104c14c861e9b7b 0x1c3214cc00f0582 0x3b0474042c19d72 0xb2c1f1871b1c17) (w 0xb0c00c4e598c46 0x3a0e38d85b707c6 0x187477083111d89 0x168c741881b1cb2)))))))) (q (q (q (q (q (q (q (w 0x206c7668e469037 0x2acc66e85a30806 0x155400e8b5d02a6 0x3c14c83fd0faa) (w 0x3b047254b5d854a 0x1f545ae84030b46 0x1f5600783fd0532 0x2d76379848b0de1)) (q (w 0x1c1a3d6ce610f59 0x1f542aa8ab319ba 0x3c1fe801d0532 0x1f566e385e88533) (w 0x153a559c5f512f5 0x3e00783fd0532 0xcd214cc7f10e19 0xb0c1f147f19b82))) (q (q (w 0xcd414783de99bb 0x29545f288e09b8f 0x396452a88f89cb3 0x242c2b589069cb3) (w 0x16fc2e080189d07 0x126c2a48d0c9d17 0x3a4600782a501de 0x3c2a38aaf1d15)) (q (w 0xa9464b4eb99d22 0x3afe0078dad0a92 0x3ae42d184031c15 0x15ec2c28e91082a) (w 0x2542705cebf001e 0x3b3275fc9430a4e 0x170472383371036 0x15242d182a50806)))) (q (q (q (w 0x5940af8eb91d22 0x126c70585b50b42 0x15642018e5b001e 0x26fa0afceb9001e) (w 0xb04716481b86de 0x206c7058a4f0b46 0x57c4d88e911d16 0x3ae4152800f0a92)) (q (w 0x25ac53989688a93 0x382c2018e150a4a 0x3c0af85490afe 0x370419c415f9d72) (w 0x24440f88e208a93 0x191a40dc8e312e6 0x370413b49bf84ce 0x152c64b4e0b8592))) (q (q (w 0x36b411e8dad0c8e 0xcd419f8e229c2b 0x152c66f8e070472 0x33ac73b8d0d0262) (w 0x36b4152840301de 0x57c007849b0b0a 0x388e11a8eaa99d7 0x2c6c19a86d10d86)) (q (w 0x244a368c2c71b82 0x24e44ba897b14d6 0x251429589689637 0x2c6c37786511cb7) (w 0x188c09786d11c8e 0x10542ab8d811c0e 0x100c6208ceb07fa 0x57c24d8559054a))))) (q (q (q (q (w 0x15ec2c28dad0b0e 0x7fc77e46d1801e 0x3c6c2648bc50472 0x4c42a5812f0a46) (w 0x3bc70a86af192e 0x187c3108445082a 0x126c15286d11882 0x3c2c28dad02be)) (q (w 0x1b5415e8eaa81df 0xece26f83b2857b 0xaf41d989df0031 0x24d215ec557025e) (w 0x241a1d9c8f914ba 0xf8a368c8d903e2 0x29ac48049df8bca 0x248c4948921122e))) (q (q (w 0x2d965b28c0099d7 0x27bc0808b131d5d 0x187410082bd0d86 0x26cc2ab8aeb003e) (w 0x156415284030a46 0x381c56b84211882 0x57c679858100e6 0x126c0778385083e)) (q (w 0xe146208d81001e 0x3bc0af8cf30b02 0x385a15ec00f0936 0x388c19a442183be) (w 0x310415287010d86 0x4bc4d8836f1cc6 0x107c0af82bd0aae 0x3bc1c2800f0936)))) (q (q (q (w 0x6415c82149367 0x26cc31086af0992 0xa941b78e07025e 0x155c4d88e631882) (w 0x126c20f815f057a 0x36040778385001e 0x57c15e858b1882 0x3bc1c2800f0936)) (q (w 0x640978556801f 0x20a412d897a81df 0x25d20afc8a310ce 0x227c431882504b6) (w 0x1c3c6bd815f1026 0x6a43ea415f9cea 0xcec14b8248842b 0x1c46aa42a5866e))) (q (q (w 0xaf623680188573 0x72416a81eb0379 0x1d243c482b4837b 0x11b62bd850e8393) (w 0x19024d9c3af19b9 0x3a92620c4710d56 0x390c59a4cdd8afa 0x33363568ccc99e7)) (q (w 0x37526aaccdd15e9 0x33742f54dd58622 0x388e6d6850e9c2b 0x33740b284910b41) (w 0x325c19b85571b5a 0x153a73ac1311372 0x1ca73bc55908aa 0x154c2a7812908ce)))))) (q (q (q (q (q (w 0x3a460d485e888cf 0x145a752c42d0801 0xb0c1504eab9b5a 0x3ae66d685529d5f) (w 0x375a760c56b12dd 0x15443874dd786c6 0x369c3478f2e9d8b 0xcea765c7110e1a)) (q (w 0x3704766c5550c7a 0x3ba62bd8d249dc3 0x3bb61a482d3064d 0xc9c387822915dd) (w 0x3bf6093855295df 0x2332755c0e11d55 0x14943eb4f399ae6 0x3d162da85229e87))) (q (q (w 0x263a675cb0919d5 0x2aa453f81730166 0x2b8c496417385b2 0x36428b4f479236) (w 0x248434c89229e93 0x2464293891a9e97 0x3d3e297893c9e9b 0x11245ec8bd117e)) (q (w 0x357c2a74f51885a 0x168c6afca5f0ab2 0x24ca7a9c6990e1a 0x29b67a988f714da) (w 0x74c7aac50905e9 0x254c1d98e1906a6 0x2b5c49a88f911c2 0x41c2884f5794da)))) (q (q (q (w 0x54c00781ab0896 0x33fc3ea86c902fa 0x3d664f584e70af6 0x100c033c06705e9) (w 0x38641a981d30ab2 0x24d447c88e10766 0xece56b8f5714da 0xfac141845f1389)) (q (w 0x183432987710efe 0x32fc2588a6d9716 0x3adc18f83971826 0x39fc47e8a87151a) (w 0x3af449c88e51cfa 0xecc455897512f6 0x57e56b853102be 0x23dc1d9c1d31a61))) (q (q (w 0x35ca70ccf5311be 0x3d4e2d18e7d89ce 0xe9c5e4c6a31791 0x243c706835b155a) (w 0x20a443388a31e6e 0x2b5c65f866712e2 0x3d0a706c8e111f2 0x185438784b102f6)) (q (w 0x33742f34f378e1a 0x139c2da881f1eaf 0x1a1479b4f5b8e36 0x1e8279bc5311eb6) (w 0x204c258817b006e 0x84429680489ebb 0x1d043c7873b056a 0x1ea42084f5f8e8a))))) (q (q (q (q (w 0x18543878b8b07d6 0x15ec67f4f618e1a 0x383670c8e0c9ec7 0x7bc0f88f5d1519) (w 0x39fc47e870d161e 0x22ac4ba897b11ca 0x57c1dd8e0d10de 0x32fc0e98a6c82bf)) (q (w 0xa242588bfd006e 0x33140fc4a6d9826 0x29dc532877b019a 0x23643a48081072a) (w 0x304c536887b11aa 0xa240bd84b10076 0x18e432a828294db 0xb8c004845f0c62))) (q (q (w 0x1dfc60186e905c7 0x31541c78a770ee2 0x23b44788b8b1752 0x287c536887f119e) (w 0x12c401d8ad70a62 0xa2434c870d151a 0x143a31cca871026 0x29de3648a6d801e)) (q (w 0x168c31c8585076a 0x18e634c815f0e1a 0x18e2706c2d10dd1 0x3d0a31cc15f149e) (w 0x33fa70cc863113e 0x259c7aec57f0e2a 0x168c2988e190b52 0x3d9e0a981aa9ecb)))) (q (q (q (w 0xe5c7b24f6982fa 0x24cc386870f02f6 0x3dae38a87089ecb 0xefc4b3833f0afe) (w 0x1c2c70c816f0b56 0x386634f86a10a62 0x2e74066835105e9 0x1a7c70c87110732)) (q (w 0x2094431889f1eca 0x3146954b9d9266 0x34ae2c285170e0e 0x23dc46f81d31739) (w 0x3c6958951149e 0x32fc0e9864b0caa 0x188c31c88df11ee 0x3ea31cc15f15ae))) (q (q (w 0x5ec5c5898d1806 0x185c386870f0962 0x10246678c550c2a 0xefa5cec1d30c1a) (w 0x1d243a2816f06a2 0x34d433487d90fba 0x36c416b89a09c33 0x1d243ec866900b6)) (q (w 0x26841cc8e189343 0x12246678b9d0d46 0x74c3068409197e 0x30ac53182f09343) (w 0x1f643ee8745019a 0xd9c38447d98cd2 0x9345d689b11246 0x268449a87170fb2))))))) (q (q (q (q (q (q (w 0x34ac24489530812 0x74c325800f0c1a 0x25c447c88e1197e 0x18e445188671052) (w 0x2b5c35b815f0dd6 0x18e60d489ee82bf 0xb8a3eccd850a1d 0x2712171c77f0ee2)) (q (w 0xb84192898d07e2 0x12c41f98428864b 0x17c1178be08fbb 0xc9437442e385c6) (w 0x1e8c3da83a90fba 0x7bc01d80810e9a 0xc960bd84b103e2 0x2b8c3ee82e30dd1))) (q (q (w 0x1d3419287710f6a 0x7bc01d86991716 0x5ec25881eb03e2 0x287c54688831026) (w 0x14c4587870d03e2 0x2b5c21a869905ca 0x121c0a78c7e85c7 0x2a34041881304ba)) (q (w 0x34c45a88a5f14ea 0x21ec40088e5064b 0x1f740dc86e8938b 0x1d343bd87b503f2) (w 0x12c41cb817b0102 0x2c3c546881314d6 0x293c46a89ef8d32 0x1c3443d8843138a)))) (q (q (q (w 0x188c21a869905c6 0x33a2171c15f15ae 0x38ec49949c5895a 0x8bc2d5834312ce) (w 0x272431b86a10a32 0x29943c387c1138a 0x121c0a7874500c2 0x29d412e81cb0ab2)) (q (w 0x227c6988b5114be 0x19442d1882510c6 0x29ae5278f2e94c7 0x2f862c28a771b9d) (w 0x2f9e2bf871517cd 0x25d45f089511e16 0x298e56b853114c6 0x14645cc839906b9))) (q (q (w 0x299438687110d3e 0x121c0a787330f36 0x2d4452f8a7503a2 0x218c44f82e51a62) (w 0x29ac3884be1904a 0x237c5318be112ea 0xb8e0af862305c6 0x7c418681791e85)) (q (w 0x103c332860894c7 0x7ac214861894d7 0xc42f34be18016 0x1c6c2738f370c96) (w 0x1c2c556890e9857 0x108c073852298ff 0x7c430c830d199f 0x3616470890f1a57))))) (q (q (q (q (w 0x36123ecc57b0fb1 0x31fe2d188e118fe 0x31fa6c2cd35107d 0x31fe171897115ae) (w 0x30aa6e7cd510ff1 0x373c49a8c2b8b6a 0x1c343528c2314d6 0x219c4148a210e22)) (q (w 0x25ec29289691146 0x99444e4e1992a6 0x38645f38b56913b 0x23844b88ad712a6) (w 0x15c40c985d496af 0x3a70cc9a909ae 0x34ba558c4031562 0x14b44b44d2f8ade))) (q (q (w 0x2ac44c288c708da 0x57c1718c7f16ae 0x33720afc62315ae 0x139c7ad85e70cde) (w 0xd6c6a742e38e36 0x31fe1548d4296af 0x2bd26a1c46b0941 0x207c6aa4d4f9362)) (q (w 0x1c2c12d892d0e36 0x192c48d8f610d0a 0x32fc42885070c1a 0x23c442c8dbd1126) (w 0x139c2f985a3086a 0x21fa428c083143e 0x12c43eb4bfd97fa 0x2c3c30a803b1c77)))) (q (q (q (w 0x20c79bc70b02f6 0x96c4744f438be6 0x3d9629488ba9eb7 0x17cc6158f5b1205) (w 0x1cb2615c083143e 0x1ecc5f08bc101f6 0x26a453287410812 0x287c0e98b570c1a)) (q (w 0x3ee2f98a6b1846 0x28140418a631855 0x30ae29885c51e86 0x3d6e01e803b0c31) (w 0x17cc7ad8c2b10a1 0x1a14171893890a3 0x23f44ab8b9d1342 0x189435b8bfd10a2))) (q (q (w 0x17cc7ad8a1f0b46 0x19940358d3690a3 0x2e7671d861480d7 0x30ae44985f31e6d) (w 0x38ee2d18d2b120d 0x2b9e1ab8ae70de5 0x17cc2988c2b1c75 0x1282615c0830b8a)) (q (w 0x3cde336846b0afa 0x8f45f889a3104d 0x182c32589011aaa 0x2421486190412) (w 0x2f0437487470152 0x29941a187b317c2 0x35441e083bf1352 0x17cc7ad8a1f086a)))))) (q (q (q (q (q (w 0xb8c48147479846 0x8f403942e38b46 0x1cc0d38e14904f 0x2f84337881e97c3) (w 0xb8a5f0c4e70e36 0x3d6c2988a630e8e 0x1f5c0b785a30be6 0x3d0c3878a050d0a)) (q (w 0x17cc7ad85c50a62 0x220a171c06b0106 0x27404c820f03e2 0xb8e1718c2a8133) (w 0x18223a3c5291195 0x34ac4894c2b8916 0x38562f98d2b8b46 0x8f40f086b105fd))) (q (q (w 0xdac19a8b1d066e 0x2c3a7b6c38b1d7a 0x244a7b7c1ef0d4a 0x3dc65f08685155a) (w 0xb8c7b88f6d1c29 0x21441728f370132 0x17cc2d1815f1562 0x1f8a171c62309ce)) (q (w 0x17bc35586ad0342 0x139c38d8be11ae6 0x15c41ab86f290a3 0x16ac4c589a91c2b) (w 0x298c4854f718b52 0x3dce7a18a0514c7 0x287c2988f71129e 0x1ac7b785f31eb6)))) (q (q (q (w 0x149444d4f759846 0x3dd47bcc8931eef 0x14947b94f759cde 0x3dbc2f98f5b0a62) (w 0x124368820e9ee7 0x1cdc3c482b50a5a 0x253c2d485ab0e92 0x17cc7ad84351ee6)) (q (w 0x39bc7bc8c231ede 0xb8c31186b71eea 0xacc0b883c085c7 0x26a4502878f1316) (w 0x35446608f430e8a 0x1c3a0b8c08300d6 0x2f8434286d19e86 0x2ac479b817111aa))) (q (q (w 0x17cc2d186b70a62 0x171443d88431002 0x239444c88d909ce 0x57c31182e311b2) (w 0x3d0e53589a885c7 0x1a9c40b87e10dca 0x3d0c3e84f738fae 0x1f459f85b10dca)) (q (w 0x3cbc3878a051ee6 0xeec6a88cc1121a 0x227c31286b70a62 0x17144a8882510c6) (w 0x19b40078f368b63 0xf8c3e485ec8fa3 0x1c3c56d838b0342 0x1a1436386ab0d5a))))) (q (q (q (q (w 0x139c3e8871b17c2 0x3d0c2d889329e87 0xa2410545b18b46 0x9fe5fd870f04fe) (w 0x25444ba85b11e15 0xb8e0af862305c6 0x17cc7ad853114c5 0x26c22d8c5251ede)) (q (w 0xe3c48f88951ba2 0x28142d848958716 0x268447a8525112a 0x3d6c50f86eb0c4a) (w 0x24c22d8c5250be6 0x14942d88a63949e 0x168c7ae866b0d6e 0x149444a88f48b63))) (q (q (w 0x3d747bb85b0912b 0x17cc71d45b18b46 0x246c6e88d4e9c77 0x168c71d838b071e) (w 0x38ee527892c9a9f 0x33622d8c5b11a9e 0x226446c4d4f8566 0x168c7ae85b11e87)) (q (w 0x168c1718f5d1e1a 0x373a171c15f0c46 0x268447e45b180d6 0x1c442d88f739eda) (w 0x3d6c50f86251442 0x3dd61dd8f6f0be6 0x3dde27387d10d6e 0x3ddc6118f731b09)))) (q (q (q (w 0x139c3e886250d6e 0xeec2f98f5b143e 0x4c44d188329eef 0x1cc5f88c97047a) (w 0x262c4d4813b0e7a 0x1c44342838b0732 0x1ac611870d1442 0x1f447bb89571236)) (q (w 0x17cc7ad8a1f09ce 0x209a64bcbbf1ede 0xcdc413c3350252 0x23b47bdc36b1eef) (w 0x1f4421a80fb160e 0x28842f98f5b09ce 0x2f8449c87110716 0x139c3e8870d0d0a))) (q (q (w 0x24b451f8be09efb 0xb8c04c8c971efa 0x57c31184e70fa2 0x3dd46118f72947f) (w 0x3d6c50f86250e22 0xf8a5f0c3bb0be6 0x1ab416183af1ac2 0x30c44138996992f)) (q (w 0x265e2da8a3e904f 0xb3436e828f0c89 0x1c4336846b09c6 0x1adc3868be10d0a) (w 0x3862166c3bb0e42 0xe644c587490f86 0x33040358a210e22 0x3de41668957129e))))))))) (q (q (q (q (q (q (q (q (w 0x1adc50f8f5b1ede 0xb8c0af8623086a 0x24c2166c9970be6 0x15d462f4a3f8a4a) (w 0x23d4413891f1732 0x1ac61180fb0a4a 0xe2c2f98f5b143e 0x1a8c0af8e6d0e22)) (q (w 0x265c1668a3f0e1a 0x3ee311843505c6 0x3ec5f0c06f1c05 0xb8c386868502be) (w 0x2cd66e08b3481f7 0x241a701cc611731 0x23c45a28bc9074e 0x380c48d838b104e))) (q (q (w 0x1a8c0358c230e22 0x216440c894f0e1a 0x2f26386868517c2 0x2f865108b990e21) (w 0x39b60358c2318c2 0x3ec4ab8bc91259 0xb344cb82e302be 0x1c4207dc9971ef2)) (q (w 0x1a8c3528cc10b62 0x21ec42188010e1a 0x16d442842cd91b2 0xb3446a88518a52) (w 0x226446c84e70fa2 0x188c07d88d911ca 0x2f3207dc2e302be 0x1c1a166c57f0e2a)))) (q (q (q (w 0x37441b848999942 0x268444a43719eee 0x19ac37586250d6e 0x298a44ac7110be6) (w 0x162425049978a4a 0x2686335846b09c6 0x287c7ad8f791129 0xdc244ac9970be6)) (q (w 0x2efc48d87110716 0x265e2a5833a86e3 0x268444a83711c75 0x2256252861486e3) (w 0x27941a884891785 0x17cc65f82ed1756 0x19ac00783709343 0x5460b4371859a))) (q (q (w 0xb341b88f4294c7 0xb8c0af862301f6 0xdc67aa860c81f7 0x1bcc47b8cab03a6) (w 0x3ddc19f836b0de2 0x2efc49087110716 0x3c2c42889509793 0x25d44a88bc91266)) (q (w 0x138c3e88f0a90a3 0x3c2a428c95110a2 0x237c4a88851059a 0x57c31182e301f6) (w 0x1444069804481f7 0x3c7ac81ab0482 0x1b0c38d815302fa 0x1f547498d3f0d92))))) (q (q (q (q (w 0xb8e2bd89eb19fe 0x36b411e89970c89 0x265e1b5850f10a3 0x2f266d6823d0c85) (w 0x2fc43f4825b0ff5 0x2f2469f89b915ea 0x168c3878685132e 0x2f26007815f01f6)) (q (w 0x3dc44f281d311e9 0x244c611806b1ec2 0x1c2c1ca8f7706d6 0x13ec21a8bc90716) (w 0x57c07d85a305c6 0x17cc7ad8a1f0c46 0xe2c7bb4c179ede 0x2ff41e0836b1c77))) (q (q (w 0x57c60b809b013a 0x27ec7b8891e982f 0x3d6c50f8eff00d6 0x38e2785cf6f0be6) (w 0x34fc7a485171dce 0x2741e04e398aa6 0x15647854ee78136 0x3c2e2d189851c72)) (q (w 0x3124717825b11d5 0x36143428ee71e16 0x17cc7ad8a1f0e1e 0x36141c781809b0b) (w 0x3ec2d182e3182e 0x606007862302be 0x261460bc52d1175 0x262c4d48b4511da)))) (q (q (q (w 0x308c03585a90b56 0x60449c89311116 0x57c07d85a305c6 0x3d6c50f800f0c46) (w 0x21420c0cf6f0be6 0x2fc40f148519b82 0x214457a82c9047a 0x78e6e085a3132e)) (q (w 0x78c3428e3b0e1d 0x5dc01c48519b82 0x247c1a689a91316 0x265e29688b88073) (w 0x16ac4c589a918c2 0x281403586f30072 0x361629688768073 0x93469580391136))) (q (q (w 0x261471c85591b5a 0x17cc7ad8a1f0b46 0xe638786851ede 0x247c6118b451581) (w 0x31247178bfd11d6 0x3d6c50f870f0072 0x380c3eb40398be6 0x5ec04087a30752)) (q (w 0x308c03588830962 0x1c2c30a8aad1226 0x6041dd88510072 0x14c450f8f5b1ede) (w 0x57c07d85a305c6 0xe600785f30c46 0x1ac66080831ee1 0x210c40088d50303)))))) (q (q (q (q (q (w 0xc0c374485190f6 0x18541d487dd0607 0x78c3428b0f0e1e 0xeec2f98435063e) (w 0x217412680729583 0x2b044698c611352 0x2043a687a30f6a 0x200403580831316)) (q (w 0x16ac2d4887b1086 0xe447288dd10a2 0x57c07d85a305c6 0x144a01cc00f0c46) (w 0x19bc6d68eb90d62 0x3ec2d1803910a3 0x160c250403982be 0x19b423584e30832))) (q (q (w 0x141c1b588f69583 0xe2c1cb8f711eee 0x2094431889f1792 0x33042d182e312ce) (w 0xe44ba88df1266 0x188c0af80fb1582 0x2f2467d89209793 0x168c17189671266)) (q (w 0x3ec560803912ea 0x143a5e4c62302be 0x2b6c1c5812f1a1a 0x1a1435586ad0e1e) (w 0x78e0078ac103c6 0x1c3c1458b7b1219 0x1bbc3328bb71732 0x143c0398559049a)))) (q (q (q (w 0x78c4908c6110ba 0x218c44f800f1792 0x16ac2d48975104a 0xe42d182e312ce) (w 0x188c0af80fb1582 0x3ec56085a310a2 0x11b201cc62302be 0x8f459941e3801e)) (q (w 0xa2e2ac8dad0de6 0xb8e5df8997123d 0x24c44458e03122d 0x3dec0358c2305c6) (w 0x2884388838b1eda 0xb8e2f98a1f1eb6 0xb8a428cc171261 0x53417a42e3930a))) (q (q (w 0xd5c47a86f303a6 0x1ac61189a91c32 0x32ec42080ce9667 0x19a419f805b0552) (w 0x268424482d71eee 0x23f475b8cbf13ca 0x1f0c599896d124e 0x262c3a487510f22)) (q (w 0xe2c2f986250732 0x1cec5dc47518e22 0x306c7af473b8f1e 0x24e40e98b450a0e) (w 0x3d6c3a8893111da 0x1a8c3528a1f17fa 0x10d41718c490e1a 0x26aa171c5f309f6))))) (q (q (q (q (w 0xe646608751968a 0x1a8c352825b00d6 0x22cc4c2870d119e 0x239446e88d50a5a) (w 0xb8c400884310f6 0x209c61a891e85c7 0x39b44cb47918716 0x209c3c88d851083)) (q (w 0x3d6c77f87110716 0xb8c4c285f3143e 0x37047bb4791801e 0x209a421c91f104f) (w 0x1cec3a049a19582 0x21045a280f90e8a 0x3d6c50f806b1846 0x23ac7178f6f0be6))) (q (q (w 0xe2c42189a11aae 0xeec21a8bfd0e22 0x312435b8ac105c6 0xe400781e30f22) (w 0x188c0af80fb1582 0x14b4459473b8d6e 0xe2c4d04791930a 0x312446988418e22)) (q (w 0xb8c39d88dd0f22 0x2b0401c800f03c6 0x1adc311815f01f6 0x1e4629688c48e77) (w 0x210e4b3800f130a 0x24cc145835300cd 0x74c38888410716 0x210c62488f71242)))) (q (q (q (w 0x78c39d88df12ea 0x188c0af80fb001e 0x56c57040678072 0x38428941e38be2) (w 0x3b8239dcdad0517 0x32fc46948418252 0x2ac4171484391d6 0x192c2f988431082)) (q (w 0x188c39d8c491b5a 0x2644420893285c7 0xb8c4ba88f71242 0x36b40f1873b1892) (w 0x19bc36486cb0e7a 0x1adc01c80670c96 0x188c0af80fb1582 0x16143358a6c8073))) (q (q (w 0xe60af80fb0072 0x2bd2033c4731d49 0xe5c6e740fb9b5a 0x6842f7415f84b6) (w 0x1704121801483c7 0x4c473a89f9067a 0x21062c2850e85c7 0x9da421c36b1d99)) (q (w 0x20ca4d0c23d03be 0x1ef43fd882b02e2 0x2682599c0350f4a 0x3cda4d0c369058e) (w 0x26846aa4bb989ca 0x76429387ea9793 0x2a945fec2771a66 0x24b452e88f0982f))))))) (q (q (q (q (q (q (w 0x31ac4a44c17982e 0xf3a60bcc1718d7 0x305a5fecdc117fa 0x305e11e89a30ab2) (w 0x2c3a67dcccd002d 0x7143428d0d83ce 0x2ccc695c1d917e2 0x268c5fe8c171372)) (q (w 0x1adc298823d058e 0x2ee42e285a3040e 0x1fac293883297fb 0x2f245fe8d54982f) (w 0x3c2d180390c3a 0x2ff6797870e9793 0xe430e8bc91d7d 0x355e6bf80729793))) (q (q (w 0x11cc6208ccd01dd 0x39d46b3801481df 0x35fe1c5833c9acf 0xe430e8bc90f59) (w 0x5ec1cb8b9c9793 0x199460a8ae70e16 0x2e762f9899114ba 0x8641f381a90711)) (q (w 0x2ee438d83631c16 0x2684163823d001e 0x2e7441542198af6 0x1fa43de87fb0432) (w 0x33ec3ed80350f4a 0x4a4097824d1342 0x27ac74989b915ea 0x3bc29885c50af6)))) (q (q (q (w 0x3c8a10cc4fb0b46 0x14ac3f54389968a 0x8146c847e98fe6 0x13a46338d6701a6) (w 0xd8c13884710e42 0x4c473a8d330aae 0x8f403880ef0fd2 0x168c07d89a1058e)) (q (w 0x168c07d823d1a56 0x250c29589668fd3 0x2f2410c87e90ff7 0x345a10cc0390c3a) (w 0x35543d647e988d6 0x187410c866f01f6 0x2b4a10cc5a30072 0x10c4fd821d061e))) (q (q (w 0x1f2c044808d007e 0x2f2605f82fe8087 0x33ee38d81a113d9 0x34ae49089fb1265) (w 0x10cc00a80f50a45 0x10c5e4855708e2 0x2a9413b823b046e 0x10e0ef82c70b46)) (q (w 0x64362817d0bdd 0x3104434855716d2 0x10c13b8473046e 0xb1c03685a3154a) (w 0x187410c8c6b03be 0x34445840438072 0x11cc422423799be 0xc540d483e69163))))) (q (q (q (q (w 0xcfc6b3c8bd1793 0x187474c86f30e36 0x10c6358559058e 0x86401c861d0ab2) (w 0x1ef43d281708087 0x20ac3ed8833006a 0x347c70d4035840e 0x3a4c09680150f4b)) (q (w 0x2d6407247bd8aa6 0x33ec5e48eb30602 0x1c4187871b1862 0x20ae0ef82c700da) (w 0x2d6636186c50bcd 0x20ac3de803517e2 0x34fc2e286b70a62 0x8ec13b40358b46))) (q (q (w 0x2ccc3ed41d983b2 0x1ef6103838303b2 0x4ce04481330aa5 0x1ab42f681a1002d) (w 0x4cc5f88c410d8a 0x1adc29887bd0e36 0x34fc2e282c700da 0x1e9475841338b46)) (q (w 0x4cc2a98e93025a 0xe401a806d0b46 0x31aa01ac0430432 0x1eb401c80350c3a) (w 0x39ca01ac0390c3a 0x15ec4f58d3f1dea 0x2614432404380e2 0x4b6021800f0c3a)))) (q (q (q (w 0x213c44383891241 0x2b6447a413391d6 0x203409946c5923e 0x20144238f228267) (w 0x2b641a688f710fe 0x1b142d485ab0266 0x4b437986ef0cca 0x10c12680390ab2)) (q (w 0x143c2d18219006a 0x2da2096c035001e 0x4ce23984011536 0xd4021812d1d45) (w 0x8642d180390c3a 0x4b638d89ec806b 0x1f5210cc6ad0481 0x2d6462082410336))) (q (q (w 0x2ee4039861d182e 0x168c66e8d3f001e 0x2ee466e80731dfa 0xd43d6800f0b46) (w 0x5a0cdc0390c3a 0x144210ccc410432 0x3ae42a7846b0d62 0x168c0cd82419b5a)) (q (w 0x1eb201ac035001e 0x145a0cdc5a31eae 0x3ae42a7815518a2 0xe430e819b1b5a) (w 0x19bc36586c90b46 0x1f5a01ac0350e7a 0xa24258819b82f6 0x224c40c83248d8b)))))) (q (q (q (q (q (w 0x25123d2c95112a6 0xc944a147bd8a4e 0x194467a8a5b111e 0x226c19247bd8f7a) (w 0x1f564b389691042 0x1e9656b87bd0f49 0x31aa3decc6d1255 0xd401c861d0f4a)) (q (w 0x1f6e63d89448f4b 0x194452f8e770c6d 0x9dc06f82290fb6 0x168c1b481df08c6) (w 0x38c288482b80e2 0x24d41b1871b1792 0x17142bd8b9d1372 0x93427d85a30a62))) (q (q (w 0x219c45182c700da 0x1d42071c8f91052 0x1d463ea85a90b56 0x23e4035808301c6) (w 0x228c433882912e2 0x360c4a140e3849a 0x1a6434f889f10c6 0x168c3288d5f19ea)) (q (w 0x20ac071484789f6 0x1f6a415c847058e 0x24d2427c51701be 0x168c2e28b9d1e62) (w 0x20a443388a309f6 0x213c47c8c1b0ea2 0x153c0948073091a 0x20c4158dad1d72)))) (q (q (q (w 0x219c414897100d6 0x168c29888471146 0x16ac63089aa8ea3 0x20c23687d50b52) (w 0x20a44b8892300d6 0x211c3eac8a310ce 0x307c3ea482b849a 0x1d4430e88471246)) (q (w 0x1f6a3a8cab10c3a 0x20ac23180df108e 0xd2449147d580e2 0x1f5442380e311f2) (w 0x192c378860b038e 0x1a04249854e81c7 0x192c377855901c6 0x168c30e8ab10ea2))) (q (q (w 0xda477940e395ae 0xd407180388d03 0x94430540e38f4a 0x7e41cf82830caa) (w 0x1dfc3bc8a6f036e 0x10940bd874d0ee2 0x204c14484b11716 0x252473f8a87151a)) (q (w 0x21bc455897512f6 0x1874103853101c6 0xd601a8ad70072 0x3812071c66f1341) (w 0x1a141c58f7b00de 0x38c01a870d0e22 0x16d43d642518072 0x1d46730893c8513))))) (q (q (q (q (w 0xf7a3d2c4e50fa1 0xb2c187871b1862 0x1c44495838b0fa3 0x24643a887a5177e) (w 0x94401a80390c3a 0x246c5df892c8ea3 0x1c441c587d10a4e 0x94401a80390f4a)) (q (w 0xe430e87ad0ea2 0x16c4413892a84a3 0x223c42a88151836 0x16c649e88ef0716) (w 0x305404081491bd5 0x306c1a98a5d0732 0xf3c478892d0ea3 0x287c7ad85271126))) (q (q (w 0x20c51087110b62 0x14c42e287a500d6 0x17cc30e82070d6e 0x1874635861d0f5a) (w 0x307c5ab8be08b63 0x246449e88ef00d6 0x1e9640a8855111e 0x50c17981cd1929)) (q (w 0x30945cc8771029a 0x1ac56c8c1f0e22 0x246c47882d30692 0x149c42c88931032) (w 0x31ac31287a51442 0x94475f85b11d7e 0x50e01a80390c3a 0xccc7558843001d)))) (q (q (q (w 0x36b47bd8d5700e6 0x9443368a6c84a3 0x11b2128c0e31b5a 0x250c199c5f31562) (w 0xe9c48245b18c3a 0x1c3438886a50e92 0x223c53288551442 0x1ac60d8b45102a)) (q (w 0x94447785b11282 0x25244a18143006a 0x2412128c0390c3a 0x94430e891910e2) (w 0x1cf2128c0350072 0x143c0078c51193a 0x50c01c861d0af6 0x90c74580fa8b63))) (q (q (w 0x1fcc2398649108a 0xe2c33d852b05c6 0xd438687110d0a 0x16c62d882510286) (w 0x4cc09485870aa9 0x854583413388e6 0x1e9629785b5169e 0x15ec7888c5108d9)) (q (w 0x50c2bd87a48fa3 0x50e2d8803504a2 0x18742958c351d85 0x16c401a82510072) (w 0x1a6473341438286 0x396a128cebf0e1a 0x1fec3e8870d0d32 0xe430e82510fa2)))))))) (q (q (q (q (q (q (w 0x18b201ac143006a 0x21043d641438292 0x12243344251859a 0xb4c47a42cd8c1a) (w 0x187412845b1923e 0xef2128c66b001e 0x94401c47a58682 0x16143d64251806a)) (q (w 0x1c5468147d58afe 0x153a3edc61d0f5a 0x18743ea87db18a6 0xed23edc0350072) (w 0x143a3f9c7ad0e2a 0x1f6c01a87d51d0a 0x1fcc01c861d04a2 0xe430e80350faa))) (q (q (w 0x1f6e29388928fab 0xa242c28a771a05 0x27d416047f38c3a 0x168c30e87f30512) (w 0x94401a80390faa 0xc3c0ef821c806b 0x94600d80e48073 0x2de2144cbcf0dd1)) (q (w 0x18a23eac73d0d5a 0x1ab46b046298032 0xa5c19b47f38586 0x1fee0c68bec852f) (w 0x3bc5f88d330fdd 0x2d8c3774815847a 0x4bc19d482b9306 0x8f435586ad1bca)))) (q (q (q (w 0x160466e873d102a 0x1fbc1218d32902b 0xcea421c2191bca 0x39ac75c8845847a) (w 0x11c45164847825e 0x211c10c88430fde 0x2f52423c81501de 0x25bc423866f01f6)) (q (w 0x149c4ac4847902a 0x27ec4238928909f 0x260c49d85591056 0x4a439e8218908f) (w 0x91458e833b030a 0x21564dc8d3f0fde 0x20ac4ac85051c8d 0x24f60da8d5c90b3))) (q (q (w 0xd4007850f10b1 0x36642f3896e90b3 0x24f24d0c98312fa 0x17b44b78d310ade) (w 0x9cc17f80df0356 0x272431b80730d3a 0x153c09784550926 0x328c4d089590aa6)) (q (w 0x53c42c86c90d96 0x264437888ff06aa 0x21545b1897d1056 0x24ec41a88af063e) (w 0x25dc2f988471306 0x3c4c48a469d806a 0x1b2e49d861d11ce 0x1b2c415c5271295))))) (q (q (q (q (w 0xd4494897712b2 0x3c02182408d97 0x1ac472e87ee8087 0x1b1c31f85171e92) (w 0x154c69f800f1c72 0x3252120c54f08d6 0xb4c1778de9181e 0x1e2c12088ff1092)) (q (w 0x1d044d4874f0eae 0x10c4b78c6114ca 0x1b2c27d8553022a 0x192c5b186650cce) (w 0x24a41a18d4514ea 0x20d445788470d3a 0x10e01a89831276 0x862120c7c91305))) (q (q (w 0xce4dc87ef0066 0xcfc53a897d1a7e 0x3554760469d9306 0x1a7432582750dea) (w 0x29d44be89590482 0x1fba120c983067e 0x1a762a581311dd6 0x3bc019879d1305)) (q (w 0x25f412080fb0cde 0xce4c1833f14ea 0xbdc3f78d0d0389 0x145c7a486850c7e) (w 0x34fc2a7800f1c72 0x1bcc37885590c96 0xcc72f86cb0706 0x10c19f8a7512fa)))) (q (q (q (w 0xce01a89771306 0x10e11c81dd1ba5 0x9062c2857f1cd5 0x1c5454a4383806a) (w 0x295c36487068c7f 0xd44b7838317aa 0x20aa1c1c0330c7e 0x25645ea896f1eba)) (q (w 0x19d40078e228c7f 0xcc1c1836f1b7e 0x18fe01980350c7e 0x1ba417082df0e49) (w 0x39aa170c40909fe 0x143c019803517ce 0x9046508675001e 0x1b1e01a80330706))) (q (q (w 0x1874365c84f1295 0x239c0628ab10a2e 0x23fc169884905de 0x904494833f0d8e) (w 0x17cc01983830c7e 0x3ce2019c03512ee 0x252c120c4e70a52 0x39a440a8e47081a)) (q (w 0x23346f18e688707 0xcc01a89590a52 0x18fe2bd8c4a881b 0x312a363c52f1295) (w 0x18fc42a86c70fb2 0xd842068f2d119a 0xca206c0350066 0x39a21c1c0350706)))))) (q (q (q (q (w 0xcc1c1836319ba 0x1a7419d4383806a 0xd8c337823d01de 0x18fe30e8c4c81df) (w 0x36b44b780ef0b96 0x17cc1c189590af6 0x103401a803312ee 0xe0e30e882a81df)) (q (w 0x19b43f4469d8b96 0x215469f8dc10fde 0x1f4474046f59372 0x172c34e861d12b2) (w 0x17cc20680ef0dea 0x3be01a803312ee 0xd44ac82410c45 0x18746b342418066))) (q (q (w 0x337461882c90482 0x906019871b0afa 0x10365e08def0e49 0xd44ac82411cd1) (w 0x2b441c188e68483 0x90447f834905a6 0x256407789291306 0x33fc3114241806a)) (q (w 0x256401983830e36 0x25647348241006a 0x8544664241806a 0x15ec7b1894b0a5e) (w 0x90401a80330e36 0xe0e6d0800e842b 0x23344c280df0622 0x31246d6896f0a5a)))) (q (q (q (w 0x349472a469d806a 0x312434ec69d0deb 0x90407789290066 0x18fc01a821512de) (w 0x3be01a821512de 0xce0778a4f0065 0x1442077c46d1c59 0x31410aca5d0ab2)) (q (w 0x23fc1a981d305ea 0x38b429688cd130a 0x24ec55880ef12de 0x260c01989770be6) (w 0xca077c03511ce 0xd471642418b6a 0x3cb472a463f8066 0x1704421479d92de))) (q (q (w 0x370400781330b7e 0x172c65f8ac10c96 0x90431f879d11fe 0xcc4bb85f301de) (w 0x4ce311803511ce 0x172e29689851199 0x25bc624869d1cd5 0x4cc49480ef0b6a)) (q (w 0x33a019c0350066 0x90471440ef8162 0xd4019861d1296 0x4ce55d86fe8067) (w 0x17cc55888410c7d 0xce01a803312ee 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(6,15089733908562725355524),(7,129758010237125),(8,53881774424083),(9,53881774465043),(10,113261375897747),(11,113261375938718),(12,113262785314974),(16,1080970574069645424),(17,35738154819623),(22,32988905922595),(23,8302034753246813757599),(24,14832083052),(25,16175145179),(27,571991791252185129),(28,58337349310489194053025928),(31,106663500726409),(32,106663500767378),(33,636374026570346760601007923363),(34,109414427410578),(36,145140366901257),(38,11275534473),(39,13423018121),(40,13423149193),(48,15089778950057228369924),(49,1139541013624791229),(50,60480052191273),(51,1058466322445795523),(52,495452590437032015),(53,8389451853),(57,13691617436),(64,14942214005766452543494),(65,8523669551),(66,7248076835),(67,120960574890179),(68,106663500832914),(69,106664373272722),(70,113812473921682),(74,2515206977083842388215272709423108),(75,117269973957713831009583108),(76,6912548881),(80,116561924366499),(81,120960574128226),(82,120960574128231),(83,68726658179163),(91,10404224894390134603803),(96,106663500800151),(103,10182981046451145187346),(113,8892389092256921264297),(114,954848893111279762),(118,1252017190694215698),(119,10182981076687983411221),(123,86871620378770),(125,8670969634171584471212),(132,57732997009081030029770888),(139,15121510078609214046209153087049875460),(150,72846082535912671397879968),(153,9445872508950931808405),(161,752701397239847581429616934941),(175,172884213307468836678417816041562895859716),(183,8523096095),(184,11602063195352566215560814527524761165267453657092),(185,140209296483185534663315665351550823432196),(191,67706930276891641863372936),(192,2576175535807002440214726397968388),(199,8228184716111026249864),(200,436884901674221599),(203,10625756950164884652056),(205,237713202851774108899888726022),(213,864779649745649816),(214,864793391559860282),(215,554648220545602854194234163336),(221,1342132618984276011),(222,3800470661087526985763),(228,2271823013599736708748040867020806),(235,10773132750418941878306),(236,71335294173751263377039523),(240,94569275629730),(241,9445746397715199697055),(242,98967590576290),(252,10846928735012546469922),(253,10847144907794660253730),(254,10847144912193109418018),(256,11275657378),(257,11678318759),(258,11678310562),(262,314465787518850522659967598598),(266,7859195762299483201589),(268,8892393622247377756318),(283,67102541140556970796007577),(291,131407344656581),(293,53881573171255),(295,1342104578082299938),(296,954852741670437013),(298,1459212463790161989),(301,314474551308705528883357728772),(319,69822142816292),(321,1342104577746755623),(324,441399496283668516),(325,120960574726301),(331,846779546028302490),(332,1053947874444632158),(338,8633923006041897058458),(344,11215908654132681343016),(345,11216124826914795126824),(346,11216124835161333678124),(347,11216124835161333661736),(348,1135030266232471725),(350,986399931912011934),(352,1053947878404251742),(358,901257829432726516781994573860),(359,1080961229026328744),(368,963146972678083653901712670724),(369,9298217479471321538707),(373,69826371084367),(385,441397847687356455),(395,959372286162698389),(402,38388006940724695037771780),(407,8707723493685574607012),(408,8633832901059369746472),(409,1049462422934036583),(428,68727060471853),(437,112162871140533),(440,3615980719945688719396),(449,70428009553766728020107412),(450,14228742341),(452,1416267478405933071323213547929573153367441412),(461,118477608298068373619736582),(473,68726657818665),(474,1153060607727730907),(482,4611951759945816686618),(483,8302025745497132081338),(484,8302034746648737341625),(487,954869236425367636),(492,123159530635348),(507,698225990808482368784529850389),(518,963146972382850174830203944964),(520,11953868503918762827842),(525,112163609419970),(526,105561639968862),(527,116561924366530),(528,64080005230593712703373458),(531,495452590436900937),(532,1468216364308684866),(533,1468229558850879559),(537,13624737991),(540,69827377897575),(550,8560212598639050645640),(561,918837140468826260),(563,8191345281054673428652),(566,123709756711108),(571,423388948615307290),(575,3579091738697908314141),(596,8523489359),(606,119860459299015),(610,8781708645408259399851),(614,122608164495519),(616,508967237542584389),(617,752701700098635905929279029288),(618,12396644407632502292552),(619,12396716465226540220488),(628,1008921229322191048),(629,1080978823360118984),(630,1080987069898670284),(636,14757800629119163580434),(641,8892344074404200194208),(643,68724644552745),(652,117572721930475793989894150),(654,837759151493054619),(655,9445818464106941358256),(665,1008926177526521949),(676,7527140881267734954138),(680,131957099847791),(687,14647093112288856678418),(728,1008908583192756275),(741,959374484917174369),(748,1157548814259364036),(768,17780432595306561345418996226648489988),(788,1008919577906888800),(789,1947304454500553425822304321011718),(790,91882494654151292298264608),(791,90069069184355891866329122),(796,77380144799411770624581785),(797,1058450378654703789),(807,35738087776278),(811,172884213834883293242057598706275743481860),(812,8744815157811736830106),(817,69823149367319),(828,138554573168874),(829,1071985916682657955),(831,72544293987532511945261228),(832,842274297536159913),(855,16108085482),(856,112161730027669),(866,237713202851742583702027370502),(867,13422805017),(869,14228717694),(872,38387453520384236951650320),(890,990909028157603937),(894,9334926305739763105938),(898,139103993340097),(905,572017632124346423),(914,14351864145614343290884),(915,103366643761215),(916,14499438098204019703812),(917,14765695045),(918,14647012050793696116740),(919,14794586003383372529668),(920,14942159955973048942596),(921,14794631044877875544068),(922,15089787958356128956422),(925,986405428530610333),(926,132507057873052),(927,7416419872882147139732),(928,14610163604140780027908),(929,14794640053176776130566),(930,14942204997467551956996),(931,138548666662997),(932,14351918195407746891782),(933,105011884204135),(934,14610172612439680614406),(935,3186987),(936,6378301694740420505061505357151949066516581900441986690760708),(937,128651384201310),(938,3219749),(939,3252501),(942,3252503),(944,3186971),(945,3219739),(951,14314907612571175788578),(952,3219755),(953,1541591888941272553707278082113540),(956,3252519),(958,3350823),(959,3219787),(960,3219805),(962,17614096474918247351157474233877225490),(968,10201383009),(969,3318087),(971,3219773),(976,1582186424452580546205703156662278),(978,292768064599400496),(980,3219781),(981,3252549),(982,15034122440),(984,3187015),(986,3252551),(987,3318091),(989,3187019),(990,116561655889984),(991,101167217483883),(995,1947311891813782304171306845863940),(997,873800593164091450),(1002,8892389100502855819420),(1003,237713202851774099552966148102),(1005,14227677201),(1006,1468225710895726663),(1009,927837191354384408),(1013,900826588974825544),(1014,1053948976305422442),(1016,918840439607877802),(1017,633898146565729629324275212449),(1019,69826371133531),(1020,172876403910419723494068121908872589918212),(1021,9445737374571684036767),(1022,14942547288632491999256),(1023,35738289020965),(1025,56826413176181623748255826),(1027,4899495972),(1029,8892402629997261094961),(1031,292766415063523360),(1033,69826169856062),(1035,69822679760927),(1037,131957100183664),(1039,77380144857966262831554733),(1041,292768064196722733),(1043,8670956115125022998715),(1047,4685896383120481574938),(1049,954869784503271508),(1051,9298239990322901139614),(1053,69825297129503),(1054,88255569576313871021703172),(1055,59380540481577),(1056,139102919499972),(1058,1058449279075852442),(1060,32989308690473),(1061,2576059161281805791331996049473540),(1062,828761848514101396),(1064,123158188458048),(1065,9298240007917838893258),(1067,123159530913850),(1069,990912328840593594),(1070,14295793821),(1072,7859249836836194402440),(1074,15034024088),(1076,1157557611157856458),(1078,11275321414),(1080,69825297080375),(1082,131957099831405),(1084,815245002385178787),(1086,959370086870974617),(1088,69825498456095),(1090,1071986469458370723),(1092,11216124833512066236456),(1094,62871559093858649462595682),(1096,59927746158624),(1098,495452590436917327),(1100,1139540462862434485),(1102,11476992165),(1104,878300893853974677),(1106,33538124881958),(1108,571992890495377446),(1110,68726724976693),(1112,1071985918628880557),(1118,14228717720),(1218,117111143178393),(1219,828761848581218452),(1220,1071986469458452675),(1221,14462598659850004201478),(1222,2089281327771039405301756061679620),(1223,2089281327771555914135819929124868),(1224,68726725025845),(1225,68727060570165),(1226,69826370822199),(1227,102264782725178),(1228,139104127639708),(1229,77379554359468630784475293),(1230,2761035),(1231,210470662604424519479910858758),(1233,1062978719374139562),(1234,14315105791298295660616),(1235,1541621601013594069809542570573828),(1236,14499483139698522718212),(1237,1582216129875072045039775274549252),(1238,1071985916615409820),(1239,1139541013624758459),(1240,139103053766828),(1241,77380144655277889911382176),(1242,463904850171019305),(1243,869298094726176922),(1244,999920078253678739),(1245,8117553784117240520858),(1246,990909022586830869),(1247,1062978718233239725),(1248,140754468577483),(1249,130305752391836),(1250,12175278980096028401733),(1251,51131250548765),(1252,68726859587658),(1253,103366240927781),(1254,62129789820970),(1255,1071985917487964323),(1256,2711877),(1257,121510263562434),(1258,1769969080590188548),(1259,1139543212715417813),(1260,7248601124),(1261,68723436593188),(1262,116554340130821),(1263,633893310345870262656795377840),(1264,1153045213624926367),(1265,69825901322319),(1266,6912770084),(1267,68725987041340),(1268,139101912703165),(1269,1013431976647631002),(1271,21103664905958400491657863396635836422),(1272,69825498669118),(1273,14966317118),(1274,139104395894977),(1275,120960574922947),(1276,129207314800794),(1277,68725651284027),(1278,959366237774971033),(1279,77380144655278989221634208),(1280,68727060881444),(1281,1237820680773418691505349101235053078585147398),(1282,8523472958),(1283,120960574922953),(1284,123709353992393),(1285,69826572509246),(1286,77380144799411771899748512),(1287,14966317166),(1288,69825901371471),(1289,113262516822174),(1290,69826572509222),(1291,6912786470),(1292,7382818886),(1293,69826572509254),(1294,139104396091548),(1295,843781),(1296,69825901346895),(1297,14647124667723489001476),(1298,10067107911),(1299,1153060607593291957),(1300,30240126828564),(1301,5),(1303,562984042241630234),(1304,869297544769216676),(1305,77380144655278989020307616),(1306,8389533756),(1307,436901395019841584),(1308,69825297129527),(1309,69826370871351),(1310,128651249950725),(1311,123158187909184),(1312,70124486727690471777525896),(1313,15786225513309700026372409321471393796),(1314,1139516820946329748),(1315,8301904120816382165128),(1316,131957099364406),(1317,1153060608667246785),(1318,1153060607593291933),(1319,139104395944129),(1320,62129588052009),(1321,1067481769648562348),(1322,7248633924),(1323,1153060609002741948),(1324,2576143350272859703850055873200134),(1325,59380205264969),(1326,68725651284021),(1327,8389484636),(1328,77378373691270222939275325),(1329,927837192025522216),(1330,14315015698961427202052),(1331,35738087759908),(1332,382841706011574301),(1333,68726054101069),(1335,817073675336435017756311044138),(1336,34088551882774),(1337,7584178244),(1338,8389484604),(1340,56629546901545),(1341,139102986403949),(1342,120960574455877),(1343,292766415063498774),(1344,120960977551455),(1345,68726054035529),(1346,131398552535078),(1347,69826169856038),(1348,810737553594581141),(1349,69822948237350),(1350,69826169856070),(1351,572010485097439291),(1352,7248633892),(1353,69826572542046),(1355,139104060407869),(1356,12818833502),(1357,131404995027042),(1358,508967238280683561),(1359,29140413915156),(1360,56629412667433),(1361,32988905938964),(1362,12684599388),(1363,508966136890007593),(1364,292768064599400474),(1365,60480052191267),(1366,495452590436704297),(1367,129758144315567),(1368,128107803091042),(1369,138554169589859),(1370,1153060607593291963),(1371,69825095778335),(1372,69826572509278),(1374,314474553079723567647203311620),(1375,59380540547113),(1377,14294753301),(1378,32989040255012),(1379,128656686538949),(1380,626468994619286449688080244892),(1381,62129588461638),(1382,4543806986609470246422481086881928),(1383,8855500134100026220746),(1385,927847088032825408),(1386,8389533788),(1387,1917027),(1388,68725651234869),(1389,113261375897702),(1390,68723033915421),(1391,138554572259396),(1392,123709756711060),(1393,69826370871355),(1394,2988701340650118127652),(1395,68723839320093),(1396,571992890495377430),(1397,10403119255),(1398,58337681405927365620793497),(1399,71335293898969006360453170),(1400,68727060938832),(1401,12483723315),(1402,8670969634721742938284),(1403,53882177364018),(1404,35738087776294),(1405,524942193923181557990164701330),(1406,923343489412317364),(1407,139103322218668),(1408,139103053717676),(1409,927840490963058740),(1410,131957302050973),(1411,105565599555678),(1412,105561639993403),(1413,571990141984759834),(1414,97926976263849039387459588),(1415,7382818854),(1416,72846562344937562689839280),(1417,7527127368819182772372),(1418,72846562326919315621159088),(1419,1080980467190964308),(1420,1058459725174702275),(1421,1135035761843757180),(1422,1058450378654703779),(1423,170159130026328651384667212895127003594756),(1424,69826169856094),(1425,572015983461146715),(1426,495452590436933699),(1427,436884902144081945),(1428,68726725288027),(1429,7416419872882147139734),(1430,1053958868621434964),(1431,8560226109437932544153),(1432,102266259726501),(1434,8670888555083097137327),(1435,131404525985950),(1436,69825498406943),(1437,69825498374175),(1438,954832947575119956),(1439,61026586738735),(1440,508967238280912973),(1441,68725651185693),(1442,68725986730013),(1443,9445818463007429746864),(1444,1067481766225600674),(1445,77378373745326615895974041),(1446,14647174186978827886626),(1448,8389484612),(1449,9445746396615688069273),(1450,7637875394953573073032),(1451,68725181423645),(1453,128651317190724),(1454,8389238844),(1455,4169450608248899780682),(1456,1080992565912658014),(1457,128651317190765),(1458,105565599031355),(1459,122609439637699),(1460,1085498367852232860),(1461,8892402629444485013660),(1462,131403384914083),(1463,328789163828871193),(1464,128651249950774),(1465,959372835851509917),(1466,2292152470062705267505270049783812),(1467,1044957722989633672),(1469,34088820334630),(1470,35738087759913),(1471,127961291594075644193300841144209903845382),(1472,14227890260),(1473,18444620622985982013049774640757604358),(1474,7181320242),(1475,58830784667689),(1476,53881573171253),(1478,12212095882857438904326),(1479,1153060608600088769),(1480,959320600256856100),(1481,1703910586891928834940339568640004),(1482,139103322153108),(1483,6936804533563641110676),(1484,21103076649220553042591711637287256068),(1485,139102919499924),(1487,69822948237334),(1488,463904850439495721),(1489,14462675240287337824262),(1490,62129789821002),(1491,508967236401635369),(1492,572015983460802601),(1493,292763116193030185),(1494,32439150157865),(1495,508942496182009897),(1496,53882177216562),(1497,58829979541554),(1498,571987392601514009),(1499,30830486434547406045691932),(1501,1080956278068961333),(1502,9445746397716005003417),(1503,69825297129531),(1504,14351949740946371952644),(1505,2515296122368746694291070814126084),(1506,113261375897751),(1507,572019281995718711),(1508,77379554359467530467483801),(1509,32988905766931),(1510,1153060609002922204),(1512,119860995301466),(1513,97314363261008),(1514,14228111457),(1515,1080987064394965088),(1516,572019282264154167),(1517,123157382602804),(1518,128657827389637),(1519,1153060608599883932),(1521,62129789739085),(1522,59378191736873),(1524,68725584339004),(1525,17946525262416725070387565329289281540),(1527,46733204037661),(1528,1071986469458256035),(1529,1080969472208920640),(1530,59379332751396),(1531,1270064574820999191),(1532,698092031129903154),(1533,61026049794084),(1534,105561639993446),(1535,959348092879462453),(1536,105565599547455),(1537,14499523693536048365572),(1538,1080980467325198420),(1539,8855491120847215517792),(1540,8634085102639039438944),(1541,1080962875139153972),(1542,1801489334609272867),(1544,98967321272372),(1545,7181082669),(1546,1947341606001797778061369811271684),(1548,765704306636906655),(1549,8389042221),(1550,8154289629232989634696),(1551,8389091373),(1552,98966247841844),(1553,68726389317673),(1554,118479416146543790858043398),(1555,562984042241605677),(1556,8855247873136459685929),(1557,53882311516228),(1558,14227873846),(1559,72845197051658138817970329),(1560,112163139592373),(1561,30239925592086),(1563,102263105044574),(1564,572013781484757033),(1565,140754468741339),(1566,98966449619093),(1567,1080966173674037342),(1569,1342130966160039973),(1570,1053947873505157184),(1571,1153060609002479789),(1572,123157383282747),(1573,15033417753),(1574,13422805089),(1575,70125113957525223174865049),(1576,13624737989),(1577,120960574906568),(1578,60480052076579),(1579,139104059367485),(1580,91882494649639995888156680),(1581,61026049794056),(1582,69826572410959),(1583,68725651234845),(1584,68725986779165),(1585,1135009369202589759),(1586,1080994766009639021),(1587,9445818463005819003055),(1588,8560244123836442230920),(1590,116561118044224),(1591,131955623329817),(1592,91882494649638896376512520),(1593,508953492304863273),(1594,1153060607929049248),(1595,69826572542014),(1596,1153060607929000124),(1598,869297544567750809),(1599,562985691710332969),(1600,62129588314185),(1601,69826572066863),(1602,1153060609002799285),(1603,7584202769),(1604,5503361059),(1605,1468216364308684869),(1606,77379554481075716596400280),(1607,54429852540964),(1608,59377654865956),(1609,8744810636617775857818),(1610,737844302162181460226912567322),(1611,5192893616666457123424463413010607),(1612,1067456478330593434),(1613,995398884292640925),(1615,18776927656597554358921924727409786884),(1616,139101912670389),(1618,959372836119945369),(1619,1135020367473262716),(1620,68725651284013),(1621,59930027982901),(1622,1724175665335251888982071854546948),(1623,1139513522209980564),(1624,68725584134173),(1625,1013431976714698785),(1626,508942494772543524),(1627,1751954682080706564),(1628,68725584175133),(1629,35737685041172),(1630,1004406083547381919),(1631,59380205002793),(1632,8389140525),(1633,8855491096660711178348),(1634,3557056532),(1635,3431477241615011430436),(1636,441403896477818930),(1637,10847144907794861588519),(1638,1085497268340482223),(1639,14898749463),(1640,69822679760943),(1641,35737685082157),(1642,1139534415548391612),(1643,69826572460111),(1644,35738289045533),(1645,869299194237984938),(1646,123709890977964),(1647,122058811130002),(1648,1139516821349032106),(1649,67707889606683557887197330),(1650,1541621604640814286542195166150660),(1651,1008922877783982226),(1652,12175256455500821782597),(1653,1053947878404251758),(1654,68726725189709),(1655,981897982089142466),(1656,130305551278274),(1657,1062978717293699247),(1658,884741),(1659,8892344074403931758752),(1660,118479416074478498493890566),(1662,113261375897654),(1663,9445818456959444811977),(1664,1153060608600146101),(1666,139104395993275),(1667,102265387180183),(1668,130306960498860),(1669,59928887050277),(1671,846777897163497635),(1672,15704358980),(1673,1067465274222354596),(1674,918837140670292132),(1675,1062978718233223331),(1676,128655344074810),(1677,131956429430987),(1678,1139515171880214698),(1680,77380144857966264442167465),(1681,37386952409108),(1682,120960574726297),(1683,76171182081805395611517137),(1684,9445818463006825767088),(1685,864793391425962076),(1686,68726725238869),(1687,8389402701),(1688,8389484580),(1689,986391685037899923),(1690,59927746297901),(1691,7248601156),(1692,1139531664554631277),(1693,572010485097439287),(1694,7084306391171118628896),(1695,1058467972988494019),(1696,62129655504975),(1697,71335294317890093301997764),(1698,68726725025851),(1699,8855301945473475936348),(1700,69825901084719),(1701,69825901109295),(1702,69826572116015),(1703,752701396206816394806418538525),(1704,68725181521949),(1705,102265051635863),(1707,8080592741425252499626),(1708,71031550027285117208395922),(1709,172882053737965714429857608114666477846534),(1713,8855247873140889280564),(1714,131957099847774),(1716,633901773564607956040913002689),(1717,109963243069492),(1718,98966247743540),(1719,77380144655277889710039200),(1720,77380144848943669944123561),(1721,8892344075503913148569),(1722,88255385108873683681992741),(1723,508967238280945743),(1724,60755311630180695435149465),(1725,1053941277374930996),(1726,1080992565509521460),(1727,102815746965567),(1728,8191340768109398540444),(1731,128657894572138),(1732,8892398120349648781472),(1733,7637866384454172639403),(1734,9445872505652464279733),(1735,927843789497942074),(1737,123709890928812),(1738,86871620378773),(1739,1139541563380416668),(1741,2367765),(1742,869298094323474580),(1743,869298094323507353),(1745,9298154414233064259749),(1746,123151745097767),(1747,131954281152575),(1748,1067456477927940244),(1749,103915929772194),(1750,121510733455532),(1751,9335137999664885350570),(1752,56628406009901),(1753,2089298664070889265111775794298884),(1754,2210970833029067331860461986643972),(1755,626463553862685261213461602450),(1756,7859177769894965215396),(1757,145655974592827369775372087065332959723524),(1758,954862088324022309),(1759,139101912670395),(1760,112163139592379),(1761,557140121178913982342218612888),(1762,65893504672012992762839186),(1763,77378373754336014912389295),(1764,4685765761687313858602),(1765,8892398125847408255189),(1766,1153060608667197621),(1768,1139539911093215405),(1770,918840439003775129),(1771,1067459227311104173),(1772,56826302738952798155849876),(1773,465521072037501322492722258073),(1774,122059683864726),(1775,123709353722004),(1776,1080961229026295973),(1778,113261375897726),(1779,58337459986447837458366600),(1782,9335011869184880877721),(1784,995403832497774773),(1785,941365035351441603),(1786,1053963273782206618),(1787,1153045213423902880),(1788,123710024827006),(1789,481941791554527273),(1790,102265185853589),(1791,1135026959710658645),(1792,105565935427742),(1795,1062978718233223341),(1796,1947341606001797800579367948124164),(1798,53881573138485),(1799,1139540462862434491),(1800,7822176154119836434485),(1801,131956428636245),(1802,68725986828317),(1803,64080005230591513344573586),(1806,9335133494965008302267),(1807,1080992561953112102),(1808,131957099724838),(1810,15704031268),(1811,128107333345477),(1813,5111761493605915818486710765117598),(1814,122610245075070),(1815,9298167921732807360636),(1816,1139540462862434497),(1817,495454789795504169),(1818,1135039063197548668),(1819,8265100721706625368245),(1822,8855274894738653503546),(1823,72846562344933714600403120),(1824,1135035763991937150),(1825,129758144225455),(1826,116560716038202),(1828,76473450493255290950525101),(1829,131957099839556),(1830,92362601046053),(1831,138554573144173),(1832,13422469174),(1833,860290344910356643),(1834,10201579617),(1835,15033630846),(1836,1053941280126369860),(1841,128107333427397),(1842,13893099706),(1843,128657089167466),(1844,15033417813),(1845,15034122366),(1847,138553499222140),(1848,131957099831356),(1852,846776247090618516),(1853,1080992565912174650),(1854,8892344075503443386521),(1855,1135035757481656431),(1856,15034024062),(1857,1008922873152905270),(1859,10404369016175146000402),(1860,1135035760233144444),(1862,1062978718233256111),(1863,837768495193620500),(1864,8302034753246813757593),(1865,1058469622255935695),(1866,1062978717495017630),(1867,918840439205175444),(1869,15034122294),(1870,4868362683607637529342054244040863),(1871,121508182917277),(1872,128657088217150),(1874,111064164892867),(1875,1008908583193346174),(1876,8855513644898841092270),(1878,1013431426891686082),(1879,72846562151259686955204774),(1881,71335294196275858717909156),(1882,122059079508120),(1883,1135006073419169829),(1885,8265006138413439344736),(1886,9298023806541174374463),(1887,14228717670),(1889,123158725607482),(1890,131957099847742),(1891,77379849651506592546889925),(1892,954832945628569659),(1893,131954281275486),(1895,8892344074403931758745),(1896,7121258451955640090760),(1897,122608030015637),(1898,7084364968206871494804),(1899,77378373754336014710988969),(1900,120960574529689),(1901,106663500767381),(1902,990912328102264981),(1903,8855301916336417726528),(1905,1071986469458575557),(1906,8892344074403931758751),(1907,4362584081),(1908,1013430326977274009),(1909,1062978718233108643),(1910,562984042241630250),(1911,1135039060378640448),(1912,1080933737946734646),(1913,846777897163530409),(1915,131957436039327),(1916,918840439003750564),(1917,1135038510623309948),(1919,138553498730620),(1920,131953878622302),(1921,7084387463658375430199),(1922,864793391560179775),(1923,576948068501894322258806579386),(1924,103366241058837),(1926,15034122342),(1927,1080969472208781371),(1928,123709823869130),(1929,463906499706937385),(1930,113811936993429),(1931,8634067138823836876949),(1932,6641584531752889368628),(1933,1135039060513144978),(1934,837761894231523381),(1935,1080993668713267402),(1936,1053958872312569940),(1937,21103583714416332946942206356913963012),(1938,1013430877135995077),(1939,11073847364),(1940,4169450608248899510313),(1941,1053947874310463552),(1942,959372836052836505),(1943,105561639927871),(1945,810740300359983172),(1946,756666866986303541),(1949,1053947874444656703),(1950,8191345281054807646380),(1951,10201579605),(1952,14228324478),(1954,123709756588182),(1955,7822284280644410130516),(1957,1053944575909814330),(1958,116561655840826),(1959,116561655005209),(1960,110514274582674),(1961,8892344063958034096223),(1965,6913015815),(1970,105563317510208),(1971,864779649745641624),(1972,105563922063512),(1973,9335137998564702781628),(1975,69825900961833),(1976,172884213550899841883573532533079089922052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2422356 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77c11e8d331c2d 0x16042be8cdd06d6 0x20dc7298b1c806b 0x3c6c0be836903be) (w 0x17ac2a98af51d26 0xd603380351372 0x34dc28286ef1635 0x17cc55880351c9e)) (q (w 0x255421c8956806b 0x15f427085e68483 0x119c4dc8f1a8c7f 0x119e0ef81db19ba) (w 0x187c31080350481 0x232a01ac0330e3e 0x1a7645c88bb13f6 0x344c5528efb17e1))) (q (q (w 0x77c033823705f2 0x1544675479d8626 0x2ac434e879d0f93 0x187c38f863f0c42) (w 0x1a7666e85590066 0x3bac5f88d591d51 0x19c11b8d130036 0xe146c0423783be)) (q (w 0x17cc34e479d887a 0x229c0b889368d3b 0x17cc7ad8a1f0872 0x3d14683855282e3) (w 0x1f462f585e70882 0x187c3e885290d39 0xcc12080350e3e 0x4a41b58e16806b)))) (q (q (q (w 0x26e423385530c7e 0x2b542ac87d10c7f 0x188401a897312ea 0xd6019871f0c3e) (w 0x1c3234ec4391a8d 0x286c50a870f0d8a 0x1a744bf88ab0d1e 0x17cc2e285311eb6)) (q (w 0x2ba4489469d8ab2 0x3b2c0b8893911fa 0x179c2208f4501ce 0x1c7c31082070a62) (w 0xcc30f869d0b8a 0x5c601a80330482 0x25d447b89931265 0xd40b8869d92e6))) (q (q (w 0x11b201ac5b50066 0x32320b8c57b1d8e 0x2b8428780e1088a 0x96a222c57b1dd2) (w 0x1a8c352806b0ea2 0x21ac49b88fb0e1a 0x1b1621c88a7105a 0x1b143a8cab912fd)) (q (w 0x13ec2e282070a62 0x5c42d184450d3a 0x1c7c30f8621006a 0x10e470940358066) (w 0x5c678682411cde 0x232234ec033006a 0x17cc2968ab1130a 0x20c3fc46c58872))))) (q (q (q (q (w 0x96c5108cc1168a 0x1b1447d818100d6 0x20b4435893712d6 0x244a0c0c439114e) (w 0x1a3c38786c5872a 0x6043e8c97f1272 0x1aec34b8f708303 0x330437785c90ade)) (q (w 0x2094431889f0cb6 0x2eda2e4c96712ea 0x15bc2b886970732 0x1bbc3868cd70e22) (w 0x259c2e4865b1982 0x6044b989751266 0xd601980350d3a 0x79c0c0c2450389))) (q (q (w 0x2e7c18681db124a 0x291c08989111db6 0x172618781a90096 0x172434ec5291191) (w 0x11c471545c982f2 0x17243eb47d9939e 0x229c2e2853100ce 0x10e4351870b10d6)) (q (w 0x5e453889108b93 0x1c2c2e488fb0fae 0x2ac404186d10d46 0x1884298832512f2) (w 0x17cc2e280350c3e 0x10e4435882d114e 0x1922192c0330482 0x19c239879d098a)))) (q (q (q (w 0x19ec1718f1a898b 0x1a140338c3f05c7 0x1c346b287110716 0x187c19285f31562) (w 0x119c78343258066 0x17262bd8ef908da 0xc92368c41908d9 0x119c51843258666)) (q (w 0xc3c4898995124e 0xcce2d1897f0d1e 0x244c53881f70335 0x17142988f4501ce) (w 0xccc47e88ab10de 0x286c50a84230962 0xc944bf80350c42 0x7fc6f3419b8066))) (q (q (w 0x119e36885c88667 0xcc192819b0ea1 0xf741d78dfc8337 0xafc0d4804b0226) (w 0xc9429488c4864b 0x11ac56d85c912a2 0x1f5c788855302d2 0x14c42a886971d26)) (q (w 0x168c431889f0b8a 0xcfc37785591a82 0x25d44b9865b0de2 0x12145214325861e) (w 0x1aec38782591906 0x24322e4c14f0d7a 0x1f5c47b817914e2 0x172434b870b064a)))))) (q (q (q (q (q (w 0x14c437786f11a82 0x2094431889f0b8a 0xc964ba89730cb6 0x154c56d8d5919b9) (w 0x76c3ec8d5313f2 0x34406d84c51db6 0x6a402581130222 0x3cc34285511dd2)) (q (w 0x1c3402581a90222 0x119c4a88529118a 0xb8a262c5b5061e 0x24843428d3f0716) (w 0x1c343a987110ab2 0x25d44b986ef115a 0x16d426288f70b93 0x25cc4ba865b064a))) (q (q (w 0xcc30f86210336 0x37c4652419b806a 0x25aa192c9851a4a 0xc940b844c58872) (w 0x1b4629688c882e3 0x10e477f475192d6 0x1e463c889668ea7 0x5c43a887538ea6)) (q (w 0x1ac60d838882e3 0x20b445385a90b56 0xb8c492438990d6 0x2e6434280670716) (w 0x1c346b287111442 0x1ac5588c1b168a 0x25fc435882d114e 0x25fc1c489730be6)))) (q (q (q (w 0xb8e4b588fb12e6 0x15c460d8d4d176d 0x16a42d58ad50ade 0x10e44b388f7121a) (w 0x286c3ee86e88713 0x2c3c0fb874d0f6a 0x1a3c2d485ab05a2 0x25b447e89130be6)) (q (w 0xe2443788ab12ea 0xe2c76b4389886a 0x1bc43888adb067e 0x23dc2e485bf0b82) (w 0x15be18a84390cb6 0xe242b78ab912e9 0x66c38e817105c6 0xcc310861f006a))) (q (q (w 0x187c0b882e30ea6 0xd6019819b006a 0x37c4c283831b59 0xc431f41719a4a) (w 0x1c7c6a284451252 0x260432d86211276 0x187c2da80351306 0xb84532419b8066)) (q (w 0x1bbc12e857519ca 0x119c4ac8a6b0de2 0x1884172819b0776 0x196c4398835115e) (w 0x260450085f315be 0x16d401a898312ee 0x30520cdc0330c3e 0xd6c17384871992))))) (q (q (q (q (w 0x23fc0ea86f10dde 0x20d445785310336 0x280456f85c50cb6 0x17cc4c180331302) (w 0x25620cdc03512ee 0x1884189852502e2 0xd40cd896f0066 0xd40cd896f1caa)) (q (w 0x5c44c888fe82e3 0x26044c1865b1276 0x39520b8c0350066 0x14944ac82e1864a) (w 0xb9c58f42e392de 0x28040ea83838de2 0x20d4457843515be 0x5c417188ff0cb6))) (q (q (w 0x17cc0cd896f0c3e 0xcc4c0898312ee 0x1ac473c4035806a 0x3c442358ca1046e) (w 0xc4c2da857f0aa6 0x25e44f7841c82e3 0x229c4358973126e 0x2e9479d8ec48337)) (q (w 0x1ca11bc55108aa 0x8dc0cd42e383be 0x3c4421a820702e2 0x27bc59041718afe) (w 0x107634e89548713 0x49c17f81db19bd 0x226433989990d62 0x3c44033846b1942)))) (q (q (q (w 0x49e2da857f0aa6 0xe140b8841d046e 0x3d120b8c57f1e22 0x11b421e823795d6) (w 0x49c56b443d9dd2 0x154c21e838502e2 0x49e2bf8f110b6a 0x34720b8cd8d1a01)) (q (w 0x9a47628ceb0716 0x16244d88ca10e02 0xed221ec1710aa2 0x5c42a8843d141e) (w 0x49c01a80330e46 0xd4019861f0c42 0xed62708d42824f 0x15fc6808ca10df2))) (q (q (w 0x36c0d2873e887b 0x10f438344458626 0x10f62bf8999001e 0xc3c1bb8ef31361) (w 0x4a432c8d5688cf 0x3b7423986fc8adf 0x2664339856f01aa 0x29141bb87070ce2)) (q (w 0x356233830f03b6 0x25422b7c37705f1 0x3542b745c98a4a 0x49c0198621061e) (w 0x146c2a740d5806a 0x126424e84930896 0xbe410d81df00e6 0x119c3838b05061e))))))) (q (q (q (q (q (q (w 0x1884093837701aa 0x35601a80330c3e 0x5c439184450879 0x5c65848856824f) (w 0xe3c1a082d315dd 0x119e2928954887b 0xb4c6e4456f92d6 0x365c49082290682)) (q (w 0x1a145f9868f1816 0x1c8c2c58bde8c7f 0x196601980350afe 0xdbc0b8863f0add) (w 0x26c42c5857f0cb2 0x35401a80330b0a 0x18fe4cc870682e3 0x196603685b515e9))) (q (q (w 0x168c08a89eb12a9 0x3c3c50283291406 0xe3c1a082d315c6 0x18fc09d8659124a) (w 0x229c435893711f6 0x28ec480469d8a62 0x22323a9cb09122e 0x1e762f9868f1562)) (q (w 0x1f6634786bb0996 0x1f623f4c0dd15c1 0x187c31087ef8096 0x2fe40b347f98066) (w 0xd0416982ef018a 0x24cc47b8f051242 0x1c1c32586590ff2 0xcc34e863f034a)))) (q (q (q (w 0x59e0b880d5006a 0xcc0b387230e05 0x24920b3c171006a 0x24dc1da8dbf087a) (w 0x17ac2d18f0e887b 0x26644d781a5124a 0x15ba21ec43d0df2 0x1bfc4cc81610a2e)) (q (w 0x17cc558843d0e46 0xcc30f897311f6 0x59c0b880d5006a 0x286c21183c6887b) (w 0x1c445028a02878f 0xb4c17780cd15c6 0x23dc4a88f051242 0x196644f88631266))) (q (q (w 0xed46df846d078e 0x35401a8531001e 0x10f40b3833f02e2 0x19621e3c0330c3e) (w 0x26bc3f486598ff2 0x14c41e3864b1332 0x59c19f80d5006a 0x1bfc01a43c7887a)) (q (w 0xcc1e3872302e2 0x5842898658878f 0xf1c3258999135e 0x5c40b3833f087a) (w 0x59e06a80350a62 0x5c601a857f0e0d 0x59c56b87f90335 0x187c3108207086a))))) (q (q (q (q (w 0x33a21e3c64b0066 0x135431887c30f76 0x1aec3868483094e 0xf1c4b8843d94e6) (w 0x14c42e281710c96 0x59c56b819b0aa2 0x1884103861f086a 0x19346c341718066)) (q (w 0x28fc49643c78fb2 0x66c02583c68cb3 0x16147868207086a 0x1fbc0cd43c78e12) (w 0xf1c3258207086a 0x59c56b81710e46 0xcc310861f006a 0xcc0b3855117fa))) (q (q (w 0x13846df892282e3 0x193449a879d15c6 0x154402580350ff2 0x10d40b38ad70336) (w 0x187c0b88621040e 0x193421e43c78066 0x14c42e283c712e2 0x59c56b819b0aa2)) (q (w 0x1884103861f086a 0x19343ec43c78066 0x36fc3268922887b 0x2b8c37f85890fb2) (w 0x12c2a884350336 0x10f449a469d840e 0x66c02580350d3a 0x187c21a816715ae)))) (q (q (q (w 0x1c8c0b88621040e 0x24b234ec033078e 0x192c3ec46f98a4a 0x2b5c0cd804b0d3a) (w 0x81c30f843502ce 0xefa34ec0330c42 0x1aec38685d11e5e 0x24cc4b389710c9a)) (q (w 0x5c419f83c70d3a 0x10d431082070336 0x59c2a88ad70c3e 0x6a463a41678066) (w 0x136478f41718e32 0x1624235800f0942 0x143a031c9e900c6 0x25542c283c79562))) (q (q (w 0x59c2f981711c26 0x2322e8c033006a 0x12e42ab8d810262 0x1e742118d1b09da) (w 0x12c033869d9436 0x187c01a816702e2 0x3c2e880330c42 0x162c33982c503b2)) (q (w 0xd40b385891362 0xd23cec0330c42 0x63a3f4c79d0e0e 0x13b42aa8553070a) (w 0x44406e815513f2 0x26640c7c1a30226 0x12c3ce87e90ce2 0xd40b38171062a)))))) (q (q (q (q (q (w 0x18c01986210c3e 0xcc30f803502ce 0x10f621e896880c7 0xf3c48d8995120d) (w 0x1614292879d8d1e 0x14941e3879c8fd3 0x5c4025843d0fd2 0x59c2e880630be6)) (q (w 0xcc310861f006a 0xf1e2c285c880c7 0x3c1e3850f0b91 0x63a21ec17112ce) (w 0x10f433889990b16 0x63e0b883150096 0x2e9454984551501 0x259c4b983c7087b))) (q (q (w 0x63c4b8855102e2 0x187c01a816700c6 0x812031c0330c42 0x1c020b3c2950386) (w 0x39120b8c5891b7e 0x15bc34780631612 0x16142bf872302e2 0x3c7a0b8c033006a)) (q (w 0x34ca0c7c5bf0a8e 0x308447a4295847a 0x3d42388bc4878f 0x86c2918d811d66) (w 0x1d4414a869d0886 0x15fc2c5806319be 0x76430f800f00ce 0xcc31089b1058a)))) (q (q (q (w 0xd42c4817113d2 0x190207ac033031e 0x5c668d84ed0976 0x3d9c2f48441046d) (w 0xed42da8e9d0aa6 0x1bfa033c00f00ce 0x3d403180670e46 0x19e019861f006a)) (q (w 0x2b3a0c7c5251185 0xcc0338e3108d6 0x1e42033c0f5006a 0x14a44a840f58afe) (w 0x3d4007850f03b3 0xd40318067118a 0x22ec1c488c680cf 0x14b4294894e81eb))) (q (q (w 0x24b41c489528437 0x321c7ad80f50a52 0xf64294818e81eb 0x8de2c2857f031f) (w 0x23c214ac063006a 0x154407a43899ada 0x1c6452540f5883a 0x3d621a846d01ea)) (q (w 0x3d607a850f031d 0x3d44b9843d12e1 0x19c56b8551052a 0x1884103861f001e) (w 0x19e03180350066 0x1f1a07ac1d91189 0x111c3ec41d9894a 0xf1c29488f108da))))) (q (q (q (q (w 0x31ba14ac8fb116a 0x17cc4648ab108da 0x75424181d887b3 0x34dc64386bb1436) (w 0x7663478a1f13b2 0xa5421a85c507b2 0x19c32589990276 0x187c01a80d500c6)) (q (w 0x18c3a843d98066 0x10a21ecc3d90066 0x133c03083eb0f72 0x1aec2688a1b03aa) (w 0x287c4ec8d37190e 0xa541ec868f03b2 0x19c32589990276 0x10d401a80d500c6))) (q (q (w 0x37d214ac0330c3e 0x2b8423683d9987a 0x3c5a1c4c389078e 0x1c64570846d156a) (w 0x17cc21a819b083a 0x1f0c3d884288337 0x12941e3c4d507d6 0x34dc35d8a1b087b)) (q (w 0x17140cd81d900ba 0x15441c4864b040e 0x10d40338237052a 0xd406a80630c42) (w 0x143a033c0330c3e 0x19c0c7851307b2 0x3540318237052a 0x16d44f54067806a)))) (q (q (q (w 0x14a44a88ae1187a 0x3540318791118a 0x267c304406380ce 0x26bc381406793b2) (w 0x19e2f9806681ab 0x383a0cdc7b70f1d 0x7662bf800f076a 0x12742498edd0a2d)) (q (w 0x1c0c37f836d1942 0x5b40cb42378b0a 0x1dac48a880f14fe 0x324033865d1352) (w 0xd045f78db11d1e 0x3e40ec892905a6 0x17144398835115e 0x226447f846d12b2))) (q (q (w 0x25dc2bf800f076a 0x3a3a14ac9811276 0x76406589290682 0x226447f8295119a) (w 0x3c23683b512b2 0x3d02007c93b0afe 0x266431081270e76 0x187c031800f0ce6)) (q (w 0x42065c0350066 0x11b44ac806705ae 0x4ec06588ff1562 0x187c007864b1332) (w 0xcc43988af006a 0x3e03189770be6 0x1aec241843d1595 0x25f4326868714e6)))))))) (q (q (q (q (q (q (q (w 0x260430f8435001e 0x171403189770066 0x3c38c8c3a801f 0x21044ac400f806a) (w 0x3244cf40119cd2 0x17cc55880108067 0x18c007803512ee 0x2c3c13e86bc801f)) (q (w 0x3c402040118d26 0x18e06d8e78806b 0x2522033c1a70bd9 0xc1437440cb8a4e) (w 0xda402141278c32 0x76624e850e8087 0x9f658183491b1d 0x3a5a14ac2c507b9))) (q (q (w 0x76c1804305861e 0x66c1584389861e 0x26b413383868337 0xed62388852870f) (w 0x2d7a1ecc34105dd 0xae42a9443d8bf6 0x111e24885528883 0x11b649b834111f5)) (q (w 0x23da0ffc1ff10f1 0x121c61544838be6 0x9ec0b58784894b 0x1ca13dc3bd077e) (w 0x30c417c415782ae 0xce0668032899f 0x145e4a9869912b1 0x24a22e4cec91235)))) (q (q (q (w 0x9b417f45d19c7a 0x1234275426d84d6 0x1a1c4be469d896e 0x127c341473b8aa2) (w 0x1dae0488ef68d07 0x1e164bf868f1305 0x5ca3c8c29b0409 0x132c6594173871a)) (q (w 0x1e763268a9c871b 0x26c465082730e01 0x2a7447647b18b12 0x193447c47c7919e) (w 0x127c24b86e08fb3 0x2fc0aa80e48fd3 0x259c262896e81cb 0x19bc35a44c592da))) (q (q (w 0x3ab236fc6e10dbe 0x178c229845107f6 0x90612089588fdf 0x1fe65578b310c8d) (w 0x13a63708b4709d1 0x262a407c4930cf9 0x7cc30b48158d22 0x2741e141f38d26)) (q (w 0xc54627482b8136 0x210e13a8d08906f 0x33a2423c3fd19dd 0x24c6c5484f88fa) (w 0x216623e89c490ab 0x19fa435c31f16c9 0xb4c1e2467f893e 0x21be33b8e48878b))))) (q (q (q (q (w 0xe20dec5ff0379 0x1b43ea4039858a 0x21e62c38ed88fab 0x37ea446c71b1ad1) (w 0x1c458948998bf6 0x17862f087f2927b 0x30a20f9c5ff03e5 0xebc6e345ff85ca)) (q (w 0x72604e81c88fe7 0x4e241eccf51079 0x33d458641399b6e 0x26e604e8cf89343) (w 0x32124e2ccf517d5 0x27ae38a8c4715fe 0x37b239dc6b70e75 0xdd46cf49ed8626))) (q (q (w 0x4e600d813886eb 0x195a0d7c04b035d 0xa41c146578d42 0x197c0ea89d88707) (w 0x27be2738b2e8d43 0x13b24fcc19f0bd5 0x5c3f54a038932 0x249a3f5c0150032)) (q (w 0x196c4c045d18ba2 0x88c1488204943f 0x3bc44894223844e 0xf9c14983e08523) (w 0xe2c342867a945b 0x84251fc7110e1a 0x1cdc5328049039e 0xe4415383c08e6f)))) (q (q (q (w 0x292e1a78b749487 0xdac03981290549 0x9061208950854b 0x2442536c2dd0e59) (w 0x23ea53bc90f0c9a 0xe2c40947d98fb2 0x13f627e82ee94ff 0x2a061848b9f1e05)) (q (w 0x1144227849509d9 0xa647978710952b 0x2a7632888f88533 0x26aa14bc2970675) (w 0x20a641488671146 0x23f228bc51712a1 0x26ae47b88ff1ac6 0xa4648a82911219))) (q (q (w 0xefa558c5511475 0x3b7c4994abb82de 0x231421c88c89583 0x17462e889209597) (w 0x18ca0f2c27303c9 0x2ac45604acf8bf6 0x2b4656588ca9563 0x153a56fcc0712dd)) (q (w 0xaf60498091057a 0x2b8649d8baf11cd 0x23ba574c2390675 0x23ec47888f91902) (w 0x8f4337864295df 0x1b16362893895eb 0x2c364928b7b1221 0xfa57dcafb1099)))))) (q (q (q (q (q (w 0x34da589c0150032 0x99419d4b1b8c96 0x2bb258fc46306d2 0x2be44984aed833a) (w 0x32fc4724b2f9216 0x77c1134b3191fa 0x14ac4a44227858e 0x2d3e743832a9667)) (q (w 0x3ea5acc52b0fd5 0x274442740fb95ea 0x98c1ee49d184aa 0x2cae18a8b2a96bf) (w 0x34da5b2c1070895 0x28644ba4b758706 0x2e2e4218da896f3 0x25a447a8a5111b9))) (q (q (w 0x2cbe597891e9733 0x2e760e380c5195d 0x2c3a5d7c22f0c6d 0x1e4c3ba4bb983ee) (w 0x1e4e18982f88eeb 0x812124c2650491 0x2ee241bc837037e 0x18ac1e04bb98d26)) (q (w 0x33b20f6c2af03da 0x5c3f64bcf8cc2 0x251a3f6c019002a 0x18aa5f0c9550a4e) (w 0x8ba09ec16b027a 0x47464a416b8f0e 0x260c549897a8c57 0x24dc51c891097cf)))) (q (q (q (w 0x2f9e5f3897e97d7 0x25f453984031081 0x2ebe4278bae9083 0x21064208551141d) (w 0x2602507c52b128d 0x21062d188411aca 0x168c7168a931b0d 0x16d4420856f1082)) (q (w 0x2e92420c5a317ce 0x40c2914be78d12 0x384139807297db 0x25925f8c2fb1a2a) (w 0x131c2f74bf989de 0x288c60a4bfd8976 0xb9c1ad86e90e82 0x17d452f8a75094a))) (q (q (w 0x301e69881cd1826 0x303e16b80c705e1 0xa7428f85211529 0x43c02582050126) (w 0xc1402581a907aa 0xbf410981db05f6 0x84e18a873f062a 0x84c11283d10e7d)) (q (w 0x84e18a804b05f6 0xbf66188b9700e5 0xafc1128a1307b9 0x892182c093011e) (w 0x1ca182c305040a 0xc1228fcc31052a 0x104c6188073058a 0x10bc63443059db6))))) (q (q (q (q (w 0x7c0ed8a41002e 0xc14216844e8a43 0x36c08085211db6 0x84c18a804b01be) (w 0xddc70b421381e6 0x274c2f4430583b6 0x284e2dd84e10896 0x284c60bc5250989)) (q (w 0x76c1998bc50482 0x36c28f84131db6 0x187418a804b0e7e 0xc941098e2701e6) (w 0x308660b82409427 0x1ca4c3c9870081 0x7c20982050072 0xcca4c3c093130e))) (q (q (w 0xbf4209804103b6 0x4040d18987178a 0x3c418a804b1426 0x1364267498781e6) (w 0xccc5e2842f0896 0x147a267c04103b6 0x147e18a80db0202 0x147c39f81a305f9)) (q (w 0x10b42258df3062a 0xc540258987099e 0x11e217ec0f301e2 0x398c200848d096e) (w 0x1cfe0d1873e8a3f 0x8124c3c31501b6 0x1cc0ef8039065e 0x147c22584131862)))) (q (q (q (w 0x3c025801f085a 0x284e4c383250426 0x1abc26485bb182d 0xe141998bc50482) (w 0x133c0ed8e631c4e 0x12c33c8a130082 0x3cc078861d062a 0x133e17e8213064a)) (q (w 0x1cc020841316a9 0xd8419d823d048a 0x1abe5e283b9085e 0x10420984691d49) (w 0x87401c81db00e6 0x12c35782bf0536 0x3c4c38135062a 0xe607980f10426))) (q (q (w 0x166a15fc2fd099e 0x147c22542fd893e 0x1cc1ee84130072 0xbe408081df042e) (w 0xc14020842d148a 0x3c44c382bf06ee 0x12c109800f064a 0x125c3834039862a)) (q (w 0x112c30e84d91406 0x1ca020c413089e 0x1bf421680410842 0x261c5238377060a) (w 0xc5408780d101be 0xb8a020c0390096 0x170c0078223089a 0x291c6734213803e))))))) (q (q (q (q (q (q (w 0xe408780d101be 0x5a10bc04b062a 0x85a15fc1db0666 0xafc52389870426) (w 0xc5401c8b2b033a 0x34415f8f510096 0x6740258315021e 0x3082109c0391656)) (q (w 0x291c1098b770c3a 0x12c18a810f01be 0x3772020c0410072 0x337a109c0410072) (w 0x84c15f8523085a 0x2cac068819d0082 0xe418a804b021e 0x12c41b82248073))) (q (q (w 0xb2c6174041862a 0x85e4218dcc8427 0x299215fc6030dd1 0xbd416b872506a2) (w 0x2bfa171c6e91912 0xc1638086ff06de 0x255a199c5bb1bb9 0x14cc4b1896d0ab6)) (q (w 0x108637a896e8827 0x21412b82090ee5 0x25a104c9d90d7a 0x3bcc03940978cba) (w 0x249450d892084af 0x12040a08db4899f 0x2dea26cc6ef0de6 0x158c496451f90d6)))) (q (q (q (w 0xe5449745339272 0x19444af455b9212 0x2d8c4c1460392c6 0x1bd65b889128d5f) (w 0x6b6600886b0359 0xcec19a8185166d 0x20de74189128dfb 0x2f642680bd15f5)) (q (w 0x243448a868f0fed 0x1a06187868090d7 0x126c1fe89bf00e5 0x166a0b2c84302ca) (w 0x126c17f8e9f0a1a 0x25642b58982930f 0x3c429080448ad7 0x3c6025831301e6))) (q (q (w 0x148650e80e11729 0x6445218a4b0785 0x31a420c88268323 0x28e43888ad30716) (w 0x2c8443887ed0f96 0x33f40228b130b46 0x2d6400c8017002a 0x1f2e3148de50b86)) (q (w 0x209e036823d1b2d 0x139c66f87cb15b5 0x11401f844f08a2 0x1f2e00b8019002a) (w 0x1a1434c86410fd9 0x168c4238cf10e1a 0x18a466f8df90b6a 0x5c00a87eb0a56))))) (q (q (q (q (w 0xb2418b49bf8032 0x175c08886df058e 0x14542ec85db1b26 0x1f8c56d89bf0a1e) (w 0x14bc66f88330c52 0x1f2c3f585270a56 0x6400a803f178a 0x2da43f64317802e)) (q (w 0x176638686850d32 0x168c6fc851301ba 0x5c00c801519be 0x272c4f245db908e) (w 0x1bcc19f83531606 0x329c08581a915a6 0x2f142ac858f0a1a 0x5c00c8015007e))) (q (q (w 0x176e56d85db0806 0x1a143f68b1b0c81 0x298c0f8870d150e 0x18742d18df919fa) (w 0x1f8c29787eb19be 0x5420188470bb6 0x176e56d80170032 0x1fb236fc4e70895)) (q (w 0x9f4342869915ea 0xb4465382ef0e1a 0x2c0c6c9858f018a 0x33f44c2850f0a2a) (w 0x337c3f185a31bf2 0x176c36f87eb0a5e 0x6400a8045007e 0x3c6718adb002e)))) (q (q (q (w 0xc5c00c8017002a 0xe1403785d884fb 0x168c6fc8adb083e 0x18a43f58cdf0dbe) (w 0x9f441985250a4e 0x6400a8045007e 0x2ae46f2403f802e 0x8466f85a315b6)) (q (w 0x5c00a8019007e 0x3740d2810a802b 0x662c78bcc802f 0x86165861d1629) (w 0xfe273861d08a1 0x185a022c6850c89 0x1cb44c6874d0d4a 0x9f637282d505ae))) (q (q (w 0x288435184b10c35 0x52c1308094862f 0x2ca204ac2f105da 0x2ddc54a45d98cb6) (w 0xdb46e28d1c8bb7 0x22c04480148c37 0x12743584089811a 0xeda045c50f0a26)) (q (w 0x17cc57b408d8126 0x1a6618a89fe8c53 0xa36386828d0e21 0x3314176814b1725) (w 0x3c236fc1cd000e 0x37c5ca40f1885a 0xfe025803e8f97 0x1ca3f1c52b1261)))))) (q (q (q (q (q (w 0x19447147eb81c2 0xb3a032c9731222 0x27a41f0426384c6 0x29e446747ed8e32) (w 0x158c4b2483391d2 0xec41f1498d92b2 0x139436b49bf9b82 0x158c4ac49cb8cda)) (q (w 0x280e287895893ff 0x18e0378ca100c5 0x95a509c6ef1305 0x95e1878b731862) (w 0x143a521c1fb060d 0x52523c49d093e 0xec419a4a4b8762 0x2a5613981e094c7))) (q (q (w 0x231a569c64d0d75 0x144a56dc8cd0d12 0xba57dc0e10b22 0x1054224402f8b7a) (w 0x17f62fe8bb09607 0x1c3a033c71b00cd 0xcea1d0c6a50742 0x3c4c4944b13848a)) (q (w 0x25dc49d891511ce 0x2c6e6e08336962b 0x143c2898419187a 0x35e06b80889657) (w 0xcdc6eb815900e5 0x2d56644872c966f 0xeda5accb050e01 0x61619d8335030a)))) (q (q (q (w 0x250a1dbc2e90a15 0x2d8e4a389490872 0x826350865f0411 0x191a5b8c18d0029) (w 0x2325c9c6430982 0x225435d408d8122 0x1b9c17140918d22 0x32ec17884890812)) (q (w 0x74c2f98abf0c1a 0xb5c1a88cac85c7 0x32ec1788cc505ea 0x1aac3568014912b) (w 0xf9c14982ce8d57 0x169454946ad87c2 0x2f1606d8c1c9763 0x1c025acc37f16b1))) (q (q (w 0x1c2217ec70305fa 0x163c7b54bcd8e32 0x2bfc1bc8d6e9803 0x127c4218b3686f3) (w 0x307632888e0966f 0x14fc19f81150671 0x1c6c1f34c298de6 0x16bc42c4c2b8352)) (q (w 0x8bc3c387b70102 0x55430d44ad895a 0xdb4657833b017e 0x2fe65fc89588f6f) (w 0x30d649482d311fd 0x2472061c0c30111 0x2e5261dc92f071e 0x4ce52b858f0266))))) (q (q (q (q (w 0x27a22e4c5c912b1 0x116c6dd4a578b26 0xcdc0c4852288b7 0x25aa0c4c121099a) (w 0x2332266c9690c9a 0xa7c00a4ad195a2 0xa6e14d8202987f 0x58413882f70701)) (q (w 0x23b41ca88fe84e3 0x259c604896e9883 0x5fe06f817e9813 0x93c2d384f708fd) (w 0x1d3c3a4872500c2 0x1a9a127c7a70f5e 0x2f7a23fc07d00fe 0x1bfa2d3c7030b32))) (q (q (w 0x169c1b789af1602 0x6fe0df8200935f 0x3782623c33f0c7d 0x13fc3044c4f8526) (w 0x166a27fc6e30dde 0x266424f8a530cfe 0x1c040b187b104e6 0x244233fc377144e)) (q (w 0x99430d47b185a2 0x58c580858501b2 0xbe438c867e82c7 0x1b4230dca4506ee) (w 0x186c4b5856f194a 0x15be3d888fb06ee 0xf822b5c56b12dd 0x313c1f0461b8716)))) (q (q (q (w 0x37fc4a846d187ce 0x289e62088e88f63 0x2c4a362c6c51305 0x11220a9c15d02a6) (w 0xf020aec4db085e 0xe361578aa7071a 0x4d207bc01b01ed 0x7409a401b8036)) (q (w 0x2a60548088803b 0x22205fc0bf0111 0x34404441318262 0x34e069808881a3) (w 0x222095c12b0111 0x3640444125824a 0x2462f980908113 0x180206cc05f0411))) (q (q (w 0x18d431b868d0d16 0x1b8c3738288826b 0xb5c06482f08413 0x136e1cb870e8513) (w 0x75464846018d2e 0x3c8a345c65f069e 0x30fc1f14c4f80d6 0x19c0d384c70ff6)) (q (w 0x19ac33b8a1d14a6 0x139c30e80210dc2 0x14bc45c47fb8596 0x12d4140874894a7) (w 0x31ae3478a3a987f 0x8260e682091911 0x85e2d382171a01 0x1a62303c607198d))))))))) (q (q (q (q (q (q (q (q (w 0x1bc2637c1a90e36 0x17cc3748a0105ce 0x20ee2d7883a98eb 0x2b7263dc39504b5) (w 0x1a8c2134c8185a2 0x32461688816990b 0x32764758af305dd 0x1a200cc7150031)) (q (w 0x72034ca210d46 0x6a060c0c10306 0x231a060c0c10306 0x19444a24a218ca2) (w 0x328e3288952928b 0x199c4518c4f12e1 0x19444b44ca78ca2 0x194433388289967))) (q (q (w 0xafe16d82be998f 0x30c406d810907c1 0xb246c941098622 0x337632889709993) (w 0x2d1e36c8b470d69 0x337e2e085bf0029 0x52671c52f1441 0x2e32673c5bb0b7a)) (q (w 0x12bc313846110ce 0x5042a0853f07ea 0xfd602985690de6 0x2ef2313cee90c05) (w 0x149c4a248679b26 0x2e3643a871b0c72 0x5d425783f5198d 0x1c4414684770a7a)))) (q (q (q (w 0x13bc2b186650e1a 0x16d430186af07eb 0x11de5c685a30dd6 0x6a42d18a990d31) (w 0x1bac35788750e36 0x540c580168d33 0x1b6416482c300e6 0x139c26f862300a2)) (q (w 0x364a00bc71b09ca 0x5c2f8818b903e 0x1abc34c870d0d0a 0x168c23b8ca30dd6) (w 0x192c43a871b0352 0xcfc14f83e2802f 0x188c37986d9168e 0x2f2234cc8750c96))) (q (q (w 0xb242ac8699154a 0x5c31c8867177a 0x1c6c0d484771946 0x14bc4a2401790ea) (w 0x11da31cc4e708ef 0x1c6c32586e10c3a 0x21d416580171442 0x1a662b48b4288ef)) (q (w 0x5c510863908ed 0x5c671447790ea 0x219e2738d708c73 0x33fa54cc6391289) (w 0x28f46534aa59b26 0x2d0e56b8cdd1eb6 0x180c342800f0dad 0x192c0bd85af0e1e))))) (q (q (q (q (w 0x2a942948ca2968f 0x251400b8a210e36 0x1e82552c8750c72 0x2d0c029856918be) (w 0x2ab43018b4703de 0x3c386870f0c2e 0xb2440f86e10d0a 0x18e44a284e7154a)) (q (w 0x11dc60e8f5b00d2 0x2b5c32586eb0d5e 0x21d438d83bb19ba 0x1c6c165886688ef) (w 0x1cc26188608c73 0x17c477281a7002a 0x180c1fa8ca31b26 0x1b5c40f82c3001e))) (q (q (w 0x1abc38686851c7e 0x5c02684770b46 0x2a6427386eb0c72 0x5e32588750e36) (w 0x2d146538b3b0de9 0x28846518325153a 0x284451e852d0a4a 0x32cc37586af19ba)) (q (w 0x337456b8f5b002e 0xfd61cc8aba802f 0x15a42b887d70531 0x331c02983570de6) (w 0x2b5c6428f5b0cca 0x3cac37586af1a96 0x189a23bccdd002e 0x96c3888a9d0b5e)))) (q (q (q (w 0x11dc03a807b0732 0x1abc00b8f2b147a 0x14bc510852b1966 0x11de37585271946) (w 0x52261c42d1605 0x3440cf81db1482 0x12c078810f0222 0x331a0cfc42d085e)) (q (w 0x199450888811c2a 0x337400b8f2b1a96 0x153c12384488c4f 0x1c3430a85a30846) (w 0xf0c15186db0d0a 0x15642b481490c06 0x2b5c32583570de6 0x139c00b8f2b19ba))) (q (q (w 0x251443a86271966 0x202a0a4c6eb08ee 0x5bc38783c10d0a 0x5240348b430732) (w 0x3cac66e8ad70c96 0x189c65984e7002e 0x52623b894510ea 0x180c41d8cb91685)) (q (w 0x1bac0a4800f00d2 0x5c7958cdd15ae 0x5fe189817e8293 0x91e37581490d5d) (w 0x364c2f384950a1d 0x1a4c40a447780e6 0x7c4620830c892b 0x186421185228c07)))))) (q (q (q (q (q (w 0x7c462083070dca 0x23fa301c60301ce 0x23b430185a31472 0x180e46788f711d2) (w 0x186645b852d1215 0x20ec3a4851905d5 0xddc36882f885d7 0x2c3c14186348c4f)) (q (w 0x1d3c4bb864d0e76 0x22bc41a835114ca 0xe3447342838c4a 0x3942a6838b0626) (w 0x3454657833b1a3a 0x934139828311fe 0x115424989c3101e 0x1c8c27d864d1252))) (q (q (w 0x1c1c58283bb0e06 0x3c4431286b7067e 0xeec19f87030e46 0x39a2141c40f0d6e) (w 0x26ea141c2830afe 0x12fc00a438d825e 0xe3414b85530aaa 0x124e204860c871b)) (q (w 0x242c4b78adf1329 0x21b44ca84ce8c6b 0x1a4e3c28974899f 0x257a37ac73b12ed) (w 0x30a39dc9610d12 0x2db4359480b81a2 0x191c2608474902b 0x163464644c18c86)))) (q (q (q (w 0x219e0d089be90c3 0x2182359ccf30d65 0x2664564486189ca 0x21d6289850f01ba) (w 0x42a4a2c4970895 0x37fc377410b887e 0x1c1a21fc4390cb6 0x7c26049bb8b0a)) (q (w 0x35606a86fe9443 0x15b42848bcb133d 0x18dc346822e8adb 0x1cb41f68ba5133f) (w 0x17d43a287410f0e 0x29cc2b68a02947b 0x17d424e88ff0c16 0x192c19f8dbf06da))) (q (q (w 0x35437f870312fa 0x260445788730ab2 0x18cc257808081ab 0xeb411487a3026a) (w 0xa9c08a8175067a 0xefc1e181510716 0x17d4326831f0326 0x1cc40b58636822b)) (q (w 0x1344203847d0d1a 0xba41738115147a 0x193418f82d105ae 0x4560e681d50bea) (w 0x4d6268847d133d 0x29a40a8c52b0821 0x1e1c3d78135147a 0x7340ea8731001a))))) (q (q (q (q (w 0x1ba41f7864d0c16 0x1c0a006ca730bea 0x256419f81358b0a 0x13dc27982ef12ca) (w 0x21cc374800d0162 0x17d418f88af106a 0xa0c09a8958801b 0x3209ac31f067e)) (q (w 0x21cc539860b022a 0x17d432688af106a 0x4d41898ae0801b 0x8dc1c58a7301ca) (w 0x34543db8d1d0676 0x1cc1398b8b04d2 0x2d643808703093e 0x260400688ff06da))) (q (q (w 0x1c8c06a86251276 0x26bc735400d92de 0x36391800d12fa 0x26045398ac305dd) (w 0x2564494893b0682 0x25bc47f8c350a4a 0x130206ac97d001a 0x594580884304ce)) (q (w 0xbbc06285130a2a 0x2bf45cd893b0682 0xbbc06a80c50b4e 0x30d41a0852512b2) (w 0x24ec391896f11fe 0x1ba2006c00d1252 0x12c429e40d585be 0x172a08ac4290956)))) (q (q (q (w 0x25644b78e4b0806 0x1c8c7348959042e 0x264c47f400d801a 0x156456a41359276) (w 0x23344ac81351a4a 0x260c4b7852d0a4a 0x30a006c981001a 0x10b44a24135806a)) (q (w 0x2174026808900e6 0x1364c2850f0a2a 0x280435085f316e9 0x23fc21a88af12ee) (w 0x26044b789830cb6 0x594170896e82cb 0x5964b78c4d001a 0x196c0b2856b1425))) (q (q (w 0x114a0b2c9811306 0x4bc4db416b801e 0x9a615c82bc846f 0x120424483f70a15) (w 0x1b42cf42839352 0x210c63342a780e2 0x1c6c0d48c2b07ca 0x1c645c742b98586)) (q (w 0x1fd42fb8b54857b 0xb7e16986e91072 0x1e0c08e81bb0789 0x1d402982df0eca) (w 0xb4c37488ad00ee 0x32430282f28377 0x158c45686e90376 0xbba0ddc2d30692))))))) (q (q (q (q (q (q (w 0xd2416981bb0a02 0x2ffc44941bb95b2 0x31417741bb8376 0x6ee1a482d30376) (w 0xf1216fc625048d 0xb8629c8a23036a 0x255216fc2df1159 0x3bb2174c96117d2)) (q (w 0xb8468542f39886 0xd2437988ad05a6 0xa40dd85690e82 0x97c1a486f30916) (w 0x3252170c9db115a 0xb8429c800505be 0x17141778501182a 0x1ba412f87450f0e))) (q (q (w 0x1bcc456848b0c0a 0x6ec4ed80290692 0x29d431542df85a6 0x1ec002885f13ce) (w 0x5d417940038006 0x325405c811d00fa 0x1ccc3b382d314ea 0x6ec01487450f0e)) (q (w 0x97c1a486f30916 0x472002c9db115a 0x6d4193832b0746 0xc1708005000e) (w 0x1e1c16f86050dd2 0xb4c39987450ece 0x276c12f80290376 0x22b41a486f30916)))) (q (q (q (w 0xe1a486f3138e 0x28bc0da85390009 0xd2437989db1dda 0xd244e386f280f7) (w 0x1c0da8b4e8173 0x1d9c374807b000a 0x97c24587330c0a 0x25bc4f388ad0de6)) (q (w 0xa40dd834905a6 0xb7c05c800313b6 0x281c03940038172 0x4a41c640059b26) (w 0x47616280728173 0x1bbc1ab86650e89 0x159c3a2425f8de6 0x3cfa12fc25f0ad2))) (q (q (w 0xc3c51842df8626 0xbce1888c2a85c3 0x6842f286ab1c7d 0x285c25984288657) (w 0x144a1a4cc5503d6 0x39fc5bc438d8112 0x320c15843ad9306 0x224c06f8876878b)) (q (w 0x35921f2c5270a5e 0x1a3c64343f78b4a 0x15c04c8bb6880f 0x1dc02a807900a6) (w 0x1a3c35f409980ea 0x127e2038bb688fb 0x377a1bcc37919ed 0x12ae06f89fd03be))))) (q (q (q (q (w 0xcfc35580170de1 0xe2c51983df0342 0x5e38d82cb0e1e 0xd9c1828b370e05) (w 0x49403943058e32 0x18e459b8b2a89a3 0x2edc21c88a718de 0xe544458a0904ae)) (q (w 0x26443d8883115e 0x1d403b807900a6 0x229a280c05500ae 0xc545db84390426) (w 0x140444d852d10ee 0x220c45783951116 0x1e4029809910f6 0x15402b807500ee))) (q (q (w 0x27d424f88a68427 0x14c02a82131156 0x1e403b807500ae 0x220c45783951116) (w 0x2edc23e88a68427 0x11f644d887718de 0x15444985250a52 0x1d402b8053013e)) (q (w 0x21ec04e807900ee 0x22bc1ca888b0132 0x14bc23e449f9106 0x127c109888f0a56) (w 0x15445783951116 0x1d402b8053013e 0x21ec04e807900ee 0x229a109c8830132)))) (q (q (q (w 0x26443d8c6f1416 0x127e773888a88fb 0x14bc43b8bb708fa 0x15c0298055115e) (w 0x223c03c807700ea 0x14e64f888968a03 0x140444d852b111d 0x226c23e88768a03)) (q (w 0xf0444585250a52 0x11f604d809d115e 0x8407d85391135 0x1c3c38886850b46) (w 0x222c451847d1126 0x101c45383c11026 0x84c2808bb7115e 0x15c04d805300aa))) (q (q (w 0x27403c807700ea 0x30ba04dc09910f6 0x84e43b80fb862a 0xb2c295852d111e) (w 0x87a23ec09910f6 0x187431c80f703ca 0x95c297888f0666 0xf246b9858d10ee)) (q (w 0x1c6c2dd84df0bce 0x229c165847d1136 0xec400a88af080e 0x26c04c887b075e) (w 0x1e40298057176e 0x127c03a807700aa 0x127a07bc09b0716 0x139c4f7851b1ae6)))))) (q (q (q (q (q (w 0x22bc20388a70c3a 0x226c4478877176e 0x224c29285270a52 0x15c029805501ee) (w 0x21ec03c807700ea 0x26e04d838b0132 0x18e43fd867513d1 0x22ac4fa87da81ef)) (q (w 0x229c773888b0376 0x6ee441839f080e 0x2da424783e50a29 0x265440986851146) (w 0x21ec187825716e6 0xe7c20388a70132 0x127c0dd887f1106 0x220c457839f0fb6))) (q (q (w 0x1e40298057176e 0x6ee03a807700aa 0x228c12b866d1621 0x2654409887f0d0a) (w 0x27d437488ab00f6 0x17cc773888b0596 0x229c30e82d900a6 0x21ec441839f080e)) (q (w 0x14a4109407b8132 0x229c04c887b0596 0x223c03d8893080e 0x14c02b8bb70376) (w 0x1d403b805500f2 0xe7c24f809b110e 0x22bc04d88871106 0x26e16580fa80f7)))) (q (q (q (w 0x1bc207dc58d0a05 0x59c32141bb94c2 0x228c643868500f6 0x27c360864b0c9a) (w 0xcfc393409d813a 0x2be44158ee7110e 0x1ec0f381671106 0x1ec0b38334813f)) (q (w 0x84c1b289ac8427 0x1a1404f888b02ce 0x1ec0f38bb7161e 0x1d403b807900a6) (w 0xe22109c05500ae 0xd9443f833b02aa 0x1e441838b6b05a2 0x26443d82130716))) (q (q (w 0x59c04e88a71106 0x79c5db8b0f0d0a 0x1dc03c805300f6 0x222c02a805700ea) (w 0x2a2c4574099813e 0x79c4418099110e 0x2a1c44f409980f6 0x14c04c8829115e)) (q (w 0x15c03a807700f2 0x14e03d81e700aa 0x61202ac61d1a41 0x11a40394057811e) (w 0x8f4095812100eb 0x2fa448e4077848a 0x1c4203cc91b124e 0x13bc141407b8646))))) (q (q (q (q (w 0x118204cc0530ec6 0x142c2a183ed14be 0x26402e814b0282 0x158c277898b0efe) (w 0x16bc6968be904c2 0x118204cc0530b5a 0x2761f6877f0ca2 0xe1a04fc2db14d9)) (q (w 0x285a0aac9ad048a 0x27e201dc03b007a 0xec431403d8b7a 0x347444e8cae8077) (w 0xa0e34289948427 0xc4438c83790c4d 0x339a1bcc1a90072 0xae62738d730572))) (q (q (w 0x138400a8c311459 0x17ac01e8b530b76 0x33da01ec1a90622 0xde414842b98572) (w 0x13842be85e8870f 0xf266528c2c8713 0x242a1f2c1dd01a1 0xde448543c98792)) (q (w 0xddc65289070a4a 0x1bcc19f83c8880f 0x20da1e4c4071226 0x101c1e485591a4a) (w 0x156467b83868793 0x244223ec3c90352 0x244c67b849f95aa 0x11f41e481a9080e)))) (q (q (q (w 0x139c2f186ac8a03 0x140c6b9849e8a07 0x6a401c8501054e 0x11f4379833f194a) (w 0xf2420389130622 0x245403d84d88a03 0xeec2d1853d0a7e 0x241c277880905ca)) (q (w 0x11f4379833f194a 0x140402984071226 0x39f41c3407b9212 0xf2403d85b50792) (w 0xcd414783dc80f7 0x2f4c1ee4387875e 0x2fda1e4c38b0e16 0x101e193832d0282))) (q (q (w 0x260423ec56315a9 0x14064b2898312b2 0xbf2281c2a71ba9 0x18fa29cc71706ea) (w 0x98a2b5c37706ea 0x18842244263851e 0xf222b6c42f051f 0x206c6b28ec50b9a)) (q (w 0x3c7c147842310da 0xa3e1bb80390622 0x259c4b48adf1c65 0x15b478f828f11ba) (w 0x166c24b849b0922 0xc443838a4501b6 0xe4192837700f6 0x71c56b860a851f)))))))) (q (q (q (q (q (q (w 0x15ac325837705f2 0xe418886270dee 0x1a14267428f851e 0x70468e84978542) (w 0xf341ed81bf01a2 0x148c17e8423085a 0xc9403d85c3002a 0xbe40ce81a30072)) (q (w 0xc44522810106ee 0x18845bb42fd851e 0x41c08082fd1bba 0xa3c01c8311148a) (w 0xa3e1bb83250a72 0x151c15d8e8d07b9 0x337c2b589991362 0xddc37583111082))) (q (q (w 0x3b1472542fd949e 0x40c22784cf8806 0x10b44d18523001e 0x7741ee80d10716) (w 0x189c4d886f704d6 0xbe401c889d149e 0x203a29cc3770622 0x1c1c2b5854f04e6)) (q (w 0x36c17e82f90a72 0x291452783770622 0x146c2ed42fd8622 0x227419a84968a73) (w 0x19fc0df83cd07b6 0x148c17c80150846 0x40400785391bba 0xbf40ce8a45020e)))) (q (q (q (w 0xc441bb828f149e 0x1fca0dfc07b0072 0x3c040b2428f86c2 0x6fc38e8311051e) (w 0x3082147ccdf0b46 0x114217ec1bf064a 0x416291800f020a 0xa5c19a823f0261)) (q (w 0x10b42178015075e 0x41c22643db86c2 0x8fc1528dd90262 0xa5c19a82350486) (w 0xd8401c8311075e 0x5426e8104847f 0xf6c11f810599be 0x40417d423f833a))) (q (q (w 0xe1476e42a58a46 0x168417d8107089e 0x68c19283111862 0x1b841ea82fa889b) (w 0x11442248107093a 0x414161844d09c6 0x3c11f819d0622 0x14743f48552820b)) (q (w 0xbec28d884d07aa 0xc4421780150586 0x3c11f81a30072 0xf561888e97033a) (w 0x113603981dd05f1 0xa0c68c44519862 0x5ac24e82190db6 0x344436845109c6))))) (q (q (q (q (w 0x5416183d5020e 0x414211842d085e 0x67417e800f047e 0x1ec01c83110346) (w 0x94c3174105837e 0x1e1c3748b0b065a 0x2e0c04080b50166 0x2e7c6688817096a)) (q (w 0xb644ca8871073e 0x234a059c0530076 0x2e0a0b5c92114f2 0x2cc40b84b5000e) (w 0xb644ca8871073e 0x14c01d886d02d6 0x123c24d8edc82d7 0x3e40b584230892))) (q (q (w 0x155211fc4e3001e 0x1bc6a9848f0936 0xa0e211816a84a7 0x43412982fd8892) (w 0xe418880f9047e 0x8fe271800f00f6 0x337c224849b1e79 0xd8411b838707b6)) (q (w 0xc4400784e3047e 0x354c223423f80e2 0x94e03785231b02 0xcb606880350219) (w 0x1ab41b0828304a5 0x1c411f871d051e 0x1ec01c831101f2 0xf6a11fc105037e)))) (q (q (q (w 0x3e4211816b046e 0x349a129c07b0072 0xe1c66f801509ba 0x2cc7204237846e) (w 0x1b341f343d59a32 0x13b400a82190586 0x137425d83b48433 0x3cc2e08522876b)) (q (w 0xf541da821887b7 0x6c420f8449046e 0xe418880f9003e 0x94c1ed832500f6) (w 0x6fc082823f1862 0x16fc1348dd48433 0x37f42204237864a 0x30c418882fb1baa))) (q (q (w 0x1c44720426987b6 0x376c03943b59162 0xe2c14f83b50883 0x168c14782c307ba) (w 0xe1c192803904d2 0x8641968237002a 0x30c40df825307b6 0x3c1888105047e)) (q (w 0x1c7430d8710820b 0x1b4c1ee421982ca 0x1c44735423787c2 0x8fe10c82370716) (w 0x3462134c3110b46 0x1b0c184864305b2 0xf741f3833b0716 0x9cc13580c10c42)))))) (q (q (q (q (q (w 0xbe46ea80db04ca 0x9a429180e705f6 0xc9403d80390622 0x1c72134c105037e) (w 0xf741f3832f0d92 0x5403982bb03ba 0x44408980f301b6 0x10b42178443065a)) (q (w 0x4460df831104d2 0x10c11a82010541 0x108c217816b002a 0x2fe437440438d86) (w 0x3462089c2d910e2 0x191456b8113066a 0x170c25f82f904ca 0x1b0c02182a50b46))) (q (q (w 0xc4407c86c9079a 0x4140ce807b0072 0x34a2021c2c9064a 0x10bc15282f904e6) (w 0xa941d782828227 0xf7c08985c3002a 0xc4407c82c90086 0x674082807b0072)) (q (w 0x68c03980390c42 0x2840f040438222 0x43406d844c8143 0xf74161871c8223) (w 0x3cc00a83af07c2 0x3e4196816b0222 0xf9417c41118622 0x4440d1807305f6)))) (q (q (q (w 0xc44211842d085e 0x4460df807b0072 0xe141dc8e8d1c49 0x113c1ee833b0806) (w 0x994139826b0182 0x375406d8103038e 0x148c07982fb05f2 0x10c1928311054a)) (q (w 0x3992089c111020a 0x3041ee81a38676 0x414036826b04ca 0xc0405083110602) (w 0x2ddc25c81030892 0xe418880f30b86 0x4440828043064a 0x68c2e140a18226))) (q (q (w 0xf74196818d003a 0x1cc135826503ba 0x28408680db05f2 0x28608981050622) (w 0x170c5bb810705f5 0x10c08980a1033a 0x1bba021c1050622 0x148a050ce351c9e)) (q (w 0x3e40798a630506 0x8dc3368e948183 0x148c0818c690c42 0x3e41ea816b0846) (w 0x5ac21182a481b7 0x30400d833b01b6 0x1ec01c831101f2 0x10c0378105064a))))) (q (q (q (w 0x7040df81b1003e 0x432060c31105f6 0x389206dc19d01e6 0x100c24e848f0c8e) (w 0x41c27182188223 0x2d92083c44f0892 0x41c310823f09c6 0x367428d85a30222)) (q (w 0xe418881c10182 0x71c0218325037e 0x10c038803903c2 0x39ba021c31105f2) (w 0x10c19f84130de6 0x10e19281bf020a 0x249c4ba8bc71305 0x188417e40c192fe))) (q (q (w 0x138401c80f90936 0x26d2082c07b0086 0x263429f82d90646 0x2594494897717f2) (w 0x2632083cf0111ce 0x168c08386f31e02 0x138406081050bd2 0x6a4192807b0072)) (q (w 0x1ec2082c04306f2 0xba403c898d178e 0x3a4203cc0c10de6 0x1e408385a30a06) (w 0xde406081050072 0x1e603d83250086 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8389091381),(2,1013427027637010588),(6,131956429291646),(7,1908955),(8,62129655570479),(9,53881774465043),(10,13825851550),(11,40047841426047218558893104221213663342),(12,1139543212648308949),(13,981874339568910491),(14,981891931754954907),(16,8892402623947866644649),(17,35738154819623),(22,32988905922595),(23,1013430876397641887),(24,14832083052),(25,25692219556204164505796614),(26,106663500783767),(27,571991791252185129),(28,905329640121639065),(29,7),(30,77379554481071868373016729),(31,8892344063958369771673),(32,70125113998057620156784793),(33,1008916830403076249),(34,1062978718233084015),(36,145140366901257),(38,64382716368401679103885474),(39,13423018121),(40,13423149193),(41,17),(42,77380144857966262361792681),(43,864794495098896543),(48,15089778950057228369924),(49,1139510222869733529),(50,131952670539886),(51,72846082666534654589804701),(52,69825901379663),(53,8389451853),(57,13691617436),(58,1058457525949923484),(59,8670884048183659585691),(60,594277112988902393545231868057),(61,905329640121507894),(64,14942214005766452543494),(65,8523669551),(66,7248076835),(67,120960574890179),(68,959373385405841557),(69,1067474072261460123),(70,13893107903),(72,62129655570511),(74,20605244905499224986637886356963065860),(75,14315182367881767813124),(76,2576175533388929395016740982800388),(77,8892235973167320187033),(78,118781573954090989240541253),(79,14647012062340782800900),(80,1135039063197548636),(81,120960574128226),(82,120960574128231),(83,68726658179163),(84,13020446739),(89,571989591960338456),(91,10404224894390134603803),(92,990912327162749085),(94,64079857656638373778096279),(95,106663500800149),(97,873787398487720084),(101,138551887888469),(103,10182981046451145187346),(104,873797844385079445),(105,959373384130699413),(106,53881573171235),(107,959373384130732181),(108,279807698138767307039261720580),(109,869295893823824020),(113,8892389092256921264297),(114,116558635663509),(118,1252017190694215698),(119,10182981076687983411221),(120,574468258713343456373684510871),(122,14228324454),(123,77380587593328782959190185),(125,8892344070555909496992),(132,5192801996408205302106557800194184),(133,60755865127073550221623444),(138,98530848909374491195924546),(139,15121510078609214046209153087049875460),(142,918840438735315100),(146,873801142919995547),(147,3800470677032324751383),(149,873801142920011931),(150,72846082535912671397879968),(152,986394983572717723),(153,1153060609002840277),(154,873787398487744660),(156,9335034398176925941915),(158,237708063293524586463538315270),(161,752701397239847581429616934941),(164,128651384299629),(168,11953927055112233590850),(169,1058448727709327517),(170,76171108344352201986302108),(171,112162871017627),(174,1044958822501261508),(175,172884213307468836678417816041562895859716),(177,76472712510875412037148821),(178,138554573062270),(179,1400999),(181,837761894365716504),(183,8523096095),(184,8855500134100294574284),(185,17115392637107609101132045614391099396),(191,554661519984109810914585419912),(192,1058448727910678691),(194,864794495098929322),(196,891816092863029405),(197,5192893617573557325527650999599297),(199,15034122392),(200,153823748380749204315982275758569914679300),(203,10625756950164884652056),(205,12212032834112997130280),(207,4706076165145350886489937468006553),(213,864779649745649816),(214,12886425663),(215,554657892357997149697965473940),(221,633883637278885666319550496876),(222,463899901496205347),(228,277322145214811609954594832390),(235,10773132750418941878306),(236,130306893586637),(240,94569275629730),(241,9445746397715199697055),(242,130304208838818),(246,10322925855597931044168452111229647224799234228230),(249,62129319567395),(252,10846928735012546469922),(253,10847144907794660253730),(254,10847144912193109418018),(255,815247751231381667),(256,11275657378),(257,11678318759),(258,11678310562),(260,5704687651),(262,314465787518850522659967598598),(265,9334908288042718789780),(266,7859195762299483201589),(267,1153060608600088757),(269,15034122265),(273,8560118005452407849096),(275,72846340749793457857699976),(288,138554572963924),(291,15704498285),(292,1053937981793280162),(293,53881573171255),(295,243202733820328651448662172066333514453707729506713604),(296,954852741670437013),(297,66196105111341019891671193),(298,1459212463790161989),(299,959378883769442473),(301,314474551308705528883357728772),(303,122408351331862934498443268),(305,131953275003048),(310,99517682000020),(312,864795044787560597),(317,144294678707940635749781767462558315536402),(318,172880557788473843421422762808845055082500),(319,69822142816292),(324,46732801245203),(325,120960574726301),(326,8523595823),(328,16913399862),(330,58337681405931763935813792),(331,103366643802266),(332,128655746392158),(333,12819169447),(339,1135028616763703469),(344,11215908654132681343016),(345,11216124826914795126824),(346,11216124835161333678124),(347,11216124835161333661736),(348,72846082571944217397166233),(350,1139539913442238657),(351,58829375463459),(352,1053947878404251742),(358,901257829432726516781994573860),(359,1080961229026328744),(367,833265448208285781),(368,869297544567791780),(369,2089298658629800676581417947283460),(373,963155737906811713424965369862),(377,72846082535912671397937305),(385,441397847687356455),(386,1139534413736427707),(395,69825901223974),(402,117110941851801),(405,596758434229893701691321483425),(408,8633832901059369746472),(409,123708951306390),(420,12027741046407094935587),(428,68727060471853),(437,112162871140533),(440,3615980719945688719396),(442,106115020071065),(444,9335065921727063564441),(449,20771378177042071702229884386209472528),(450,14228742341),(452,8302034752696856682656),(454,990909029030469794),(461,118477608298068373619736582),(464,69825901060143),(470,138554169589830),(473,68726657818665),(475,27808430166961558038929445),(482,91883048272648485057429544),(483,29017208394613598349484101),(484,3914970574576034927200992120930367),(487,954869236425367636),(492,292766414929281044),(506,69823350931487),(507,1080992561952989275),(515,85232590976020240381853719),(518,963146972382850174830203944964),(520,11953868503918762827842),(525,112163609419970),(526,131955623657584),(527,116561924366530),(528,1008927277105717374),(531,495452590436900937),(532,1468216364308684866),(533,1468229558850879559),(537,13624737991),(540,69827377897575),(542,508966138702258250),(543,9298140867695758680149),(544,505136362331174104956998533273),(546,8301940156211544694937),(557,17780270328602092265278209970992627716),(561,918837140468826260),(563,131955623329889),(566,8855301945472603103291),(571,9445746397715535069340),(574,68727060783189),(575,13503521126143666995231),(577,12080406580),(585,53881774563364),(586,118478899786350502980222982),(591,131949784694838),(594,6577430605),(596,8523489359),(597,1013427026294808729),(598,172879228499638258845803380607088704225286),(606,119860459299015),(608,8707921668563799654570),(609,1044952225498603715),(610,138554573062240),(614,1080992568462647392),(615,131957100421182),(616,7527145383217088184475),(617,752701700098635905929279029288),(618,12396644407632502292552),(619,12396716465226540220488),(620,2535529004093407875217087199838212),(621,69826370871343),(628,633898146602654643219580125360),(629,1080978823360118984),(636,14757800629119163580434),(638,382851602086010930),(639,68726725189715),(640,1135039062124167294),(643,68724644552745),(651,128657088438356),(652,117572721930475793989894150),(655,105557076140070),(656,9335137999114458538165),(665,9298113881829974696000),(676,7527140881267734954138),(680,131957099847791),(685,981890280406597695),(687,14647093112288856678418),(695,9335133471322823065651),(728,1008908583192756275),(740,116560715481151),(744,138554572750906),(748,68727060832347),(752,72846451614928575923609761),(766,56630956286002),(767,1080933733517140009),(768,69826572197935),(769,105565197238324),(771,3652874208093711802418),(780,15033630774),(787,633901773527511777319536885920),(788,56630956433458),(790,91882494654151292298264608),(794,1080992568462540859),(796,8892393616748611903657),(797,1058450378654703789),(799,1139539913106489500),(807,35738087776278),(811,21104030009141027007087100420042047492),(812,123159530963008),(817,69823149367319),(828,138554573168874),(829,1071985916682657955),(832,869297544567824553),(833,1135039063399309484),(837,62126769479725),(841,138554572243055),(844,68725584076829),(846,131955422748872),(848,62129319616557),(853,132507192090782),(855,138554169606253),(856,112161730027669),(857,72544367783523702149710011),(866,138551351017535),(867,13422805017),(869,14228717694),(872,633897842784581568847011946656),(879,1703910589612823675892187963457540),(890,128651317092463),(892,116561118240832),(894,1076465876675813546),(898,139103993340097),(905,572017632124346423),(914,14351864145614343290884),(915,103366643761215),(916,14499438098204019703812),(917,14765695045),(918,14647012050793696116740),(919,14794586003383372529668),(921,14794631044877875544068),(922,15089787958356128956422),(923,64469099436977683058063609892345872388),(925,8855491117548680634458),(926,132507057873052),(927,60755643707602818621972628),(928,14610163604140780027908),(929,14794640053176776130566),(930,14942204997467551956996),(931,138548666662997),(932,14351918195407746891782),(933,105011884204135),(934,14610172612439680614406),(935,3186987),(936,131956428963952),(937,105565599555694),(938,3219749),(939,3252501),(942,3252503),(944,3186971),(945,3219739),(949,16108085407),(951,14314907612571175788578),(952,3219755),(953,1541591888941272553707278082113540),(954,2679077),(956,3252519),(958,3350823),(960,3219805),(962,1135039055815106663),(969,846776247090708633),(971,3219773),(974,508967238213574697),(976,1582186424452580546205703156662278),(978,292768064599400496),(980,3219781),(981,3252549),(982,15034122440),(986,3252551),(987,9335034388832285180068),(989,3187019),(990,116561655889984),(991,101167217483883),(995,58035080926035603012550708),(996,1080992566315794559),(997,1139534415078531225),(1000,9298239982621823041639),(1002,1085496716369977517),(1003,237713202851774099552966148102),(1004,1080992565509857332),(1006,1468225710895726663),(1009,123158187810880),(1013,959378882964062357),(1014,76472860044298904206246048),(1015,77682044212921552598540424),(1016,918840439607877802),(1019,69826371133531),(1020,1062978718233215141),(1022,14942547288632491999256),(1023,35738289020965),(1025,56826413176181623748255826),(1027,4899495972),(1029,7158151941202637955222),(1033,69826169856062),(1034,1080995316034207907),(1035,69822679760927),(1039,77380144857966262831554733),(1041,292768064196722733),(1043,1139541563380555949),(1047,4685896383120481574938),(1049,810740298816208948),(1053,69825095802911),(1054,10773384958046126833704),(1055,59380540481577),(1058,1058449279075852442),(1059,119860593516741),(1060,32989308690473),(1061,2576059161281805791331996049473540),(1063,1486237360290619461),(1064,123158188458048),(1065,9298240007917838893258),(1066,932356736383549611),(1067,123159530913850),(1068,1486240109874995269),(1069,990912328840593594),(1070,14295793821),(1072,633898146196740694758883819672),(1074,15034024088),(1075,77379554409009875885883551),(1076,1157557611157856458),(1077,62128917274678),(1078,11275321414),(1079,9335137999663073337517),(1080,69825297080375),(1082,76473229051248967887052953),(1084,120410818715801),(1086,959370086870974617),(1088,69825498456095),(1090,1071986469458370723),(1092,11216124833512066236456),(1094,76473450493255292561400001),(1096,59927746158624),(1098,1724175671682813454263572515307524),(1100,58830784684073),(1102,11476992165),(1104,878300893853974677),(1106,33538124881958),(1108,571992890495377446),(1118,14228717720),(1182,855786745685713044),(1218,117111143178393),(1219,67708000341192846685413540),(1220,1071986469458452675),(1221,14462598659850004201478),(1222,981901275456053341),(1223,2089281327771555914135819929124868),(1224,68726725025845),(1225,68727060570165),(1226,69826370822199),(1227,102264782725178),(1228,139104127639708),(1229,77379554359468630784475293),(1230,2761035),(1232,11953976594708134690852),(1234,14315105791298295660616),(1235,1541621601013594069809542570573828),(1236,14499483139698522718212),(1237,138554572701748),(1239,1153060608600088763),(1241,77380144655277889911382176),(1242,463904850171019305),(1243,869298094726176922),(1244,14462819345029113585670),(1245,1139540462795399356),(1246,990909022586830869),(1247,77378779596215884910428319),(1248,140754468577483),(1249,130305752391836),(1250,2190737947072354134568794595860508),(1252,68726859587658),(1253,77380144857965714686615757),(1254,62129789820970),(1255,1071985917487964323),(1256,3320792278522405650501),(1257,121510263562434),(1258,1769969080590188548),(1259,1139543212715417813),(1260,7248601124),(1262,116554340130821),(1263,633893310345870262656795377840),(1264,1153045213624926367),(1265,69825901322319),(1266,6912770084),(1268,139101912703165),(1269,139104395993269),(1270,1139527815861182617),(1272,69825498669118),(1273,14966317118),(1274,139104395894977),(1275,120960574922947),(1277,68725651284027),(1278,959366237774971033),(1279,954832398624464987),(1280,68727060881444),(1282,8523472958),(1283,120960574922953),(1285,69826572509246),(1286,77380144799411771899748512),(1287,131954818023521),(1288,69825901371471),(1290,69826572509222),(1291,6912786470),(1292,7382818886),(1293,69826572509254),(1294,139104396091548),(1295,131949852074093),(1296,8707921668563799457955),(1297,14647124667723489001476),(1298,10067107911),(1299,105565196378164),(1300,30240126828564),(1301,5),(1306,8389533756),(1307,436901395019841584),(1308,69825297129527),(1309,69826370871351),(1311,1058448727709048926),(1313,727939572995847765295007858722),(1314,1139516820946329748),(1315,15906545869),(1316,131957099364406),(1317,927847638929727662),(1318,1153060607593291933),(1320,62129588052009),(1321,102264782528570),(1322,7248633924),(1323,1139534415615500477),(1324,2576143350272859703850055873200134),(1325,59380205264969),(1326,68725651284021),(1327,8389484636),(1329,869298094726267039),(1330,14315015698961427202052),(1331,35738087759908),(1332,382841706011574301),(1333,68726054101069),(1335,817073675336435017756311044138),(1336,34088551882774),(1337,7584178244),(1338,8389484604),(1339,131957099700278),(1341,139102986403949),(1342,120960574455877),(1343,105011884154983),(1344,7084387463657838493718),(1345,68726054035529),(1346,131398552535078),(1348,810737553594581141),(1349,69822948237350),(1350,69826169856070),(1351,572010485097439291),(1352,7248633892),(1353,69826572542046),(1354,130303403532450),(1355,139104060407869),(1357,131404995027042),(1359,29140413915156),(1360,56629412667433),(1361,32988905938964),(1363,508966136890007593),(1364,292768064599400474),(1365,60480052191267),(1366,495452590436704297),(1367,129758144315567),(1368,8855491103255029588023),(1369,138554169589859),(1370,1153060607593291963),(1371,69825095778335),(1372,69826572509278),(1374,314474553079723567647203311620),(1375,59380540547113),(1376,1080969472209035328),(1378,32989040255012),(1379,128656686538949),(1381,1080947481976479768),(1382,4543806986609470246422481086881928),(1383,495455339820146730),(1384,138554572472344),(1385,62129789821008),(1386,8389533788),(1387,1917027),(1389,1053925883272618008),(1390,68723033915421),(1391,1080992568462663776),(1393,69826370871355),(1394,2988701340650118127652),(1395,68723839320093),(1396,846779545894019226),(1397,10403119255),(1398,58337681405927365620785305),(1399,8855491114255045263412),(1400,68727060938832),(1401,12483723315),(1402,1085498367852109997),(1403,53882177364018),(1404,35738087776294),(1405,123709353795741),(1406,923343489412317364),(1407,139103322218668),(1408,139103053717676),(1410,131957302050973),(1411,105565599555678),(1412,105561639993403),(1413,571990141984759834),(1414,1080966172667002918),(1415,7382818854),(1417,1058449279075770522),(1418,105565599891582),(1419,1080980467190964308),(1420,1058459725174702275),(1421,918840439607877786),(1422,1058450378654703779),(1423,7527113854721228750996),(1424,69826169856094),(1425,572015983461146715),(1426,495452590436933699),(1427,436884902144081945),(1428,68726725288027),(1430,1053958868621434964),(1431,1008911882130292774),(1432,9297969753449839820898),(1433,138551887888481),(1434,8670888555083097137327),(1436,69825498406943),(1437,69825498374175),(1438,954832947575119956),(1439,61026586738735),(1440,508967238280912973),(1442,68725986730013),(1444,1067481766225600674),(1445,77378373745326615895974041),(1446,14647174186978827886626),(1448,8389484612),(1449,9445746396615688069273),(1451,68725181423645),(1453,128651317190724),(1454,8389238844),(1455,58337681405931763935830176),(1456,1080992565912658014),(1457,1135039060915511368),(1459,122609439637699),(1460,1085498367852232860),(1461,8892402629444485013660),(1463,328789163828871193),(1464,122609372487854),(1465,959372835851509917),(1468,138546787500102),(1469,34088820334630),(1470,35738087759913),(1471,127961291594075644193300841144209903845382),(1472,14227890260),(1473,18444620622985982013049774640757604358),(1474,7181320242),(1475,58830784667689),(1476,53881573171253),(1477,1067474619869798548),(1479,1153060608600088769),(1480,959320600256856100),(1481,129758144356522),(1482,139103322153108),(1483,6936804533563641110676),(1484,8634085131779922862176),(1486,1139513522208940053),(1487,69822948237334),(1488,463904850439495721),(1489,14462675240287337824262),(1491,508967236401635369),(1492,572015983460802601),(1493,292763116193030185),(1494,32439150157865),(1495,3680028592285670980589248279334514784429506594),(1496,572019282264465499),(1497,58829979541554),(1498,571987392601514009),(1499,30830486434547406045691932),(1500,62129319632943),(1501,1080956278068961333),(1502,9445746397716005003417),(1503,69825297129531),(1504,14351949740946371952644),(1505,2515296122368746694291070814126084),(1506,8154289642427397644424),(1507,572019281995718711),(1508,77379554359467530467483801),(1510,9335115474518916210876),(1511,68727060734029),(1512,119860995301466),(1513,97314363261008),(1514,14228111457),(1515,1080987064394965088),(1516,572019282264154167),(1517,123157382602804),(1518,128657827389637),(1519,1153060608599883932),(1520,131955624050800),(1521,62129789739085),(1522,59378191736873),(1523,69826572542026),(1524,68725584339004),(1525,1080969472208928862),(1526,999907979196276873),(1527,46733204037661),(1528,71636714043979869497786549),(1529,1080969472208920640),(1530,59379332751396),(1532,119860995539027),(1533,61026049794084),(1534,1153052911347556512),(1536,9335137998564702724284),(1537,14499523693536048365572),(1538,1080980467325198420),(1539,309517352129172953714269405188),(1540,128657893744736),(1541,1080962875139153972),(1542,1801489334609272867),(1543,29139474259987),(1544,98967321272372),(1545,7181082669),(1546,1947341606001797778061369811271684),(1547,138554573062229),(1548,765704306636906655),(1549,8389042221),(1551,8389091373),(1553,68726389317673),(1554,118479416146543790858043398),(1555,562984042241605677),(1556,470473738482967475073474846802),(1557,72846082535912671599263897),(1558,14227873846),(1559,72845197051658138817970329),(1560,112163139592373),(1561,30239925592086),(1562,102266662010931),(1563,102263105044574),(1564,572013781484757033),(1565,8043645209528924586047),(1566,98966449619093),(1567,117572131562575955409108998),(1570,1053947873505157184),(1571,1139539913106227261),(1572,123157383282747),(1573,15033417753),(1574,13422805089),(1575,21104029989325219710870354255985819652),(1576,13624737989),(1577,120960574906568),(1579,139104059367485),(1580,91882494649639995888156680),(1581,61026049794056),(1582,69826572410959),(1583,68725651234845),(1584,68725986779165),(1585,1135009369202589759),(1586,1080994766009639021),(1587,9445818463005819003055),(1589,572019281995767863),(1590,116561118044224),(1591,8892344059559786389657),(1592,91882494649638896376512520),(1593,508953492304863273),(1594,4612194984565821554741),(1595,69826572542014),(1596,1153060607929000124),(1597,314474551308674003685966135300),(1598,869297544567750809),(1599,562985691710332969),(1600,68723168157725),(1601,69826572066863),(1604,5503361059),(1605,1468216364308684869),(1606,77379554481075716596400280),(1607,54429852540964),(1608,69822679785503),(1609,8744810636617775857818),(1610,737844302162181460226912567322),(1611,5192893616666457123424463413010607),(1612,1067456478330593434),(1613,995398884292640925),(1614,837768490764419092),(1615,18776927656597554358921924727409786884),(1616,139101912670389),(1618,959372836119945369),(1620,68725651284013),(1621,59930027982901),(1622,1724175665335251888982071854546948),(1624,68725584134173),(1626,508942494772543524),(1627,1751954682080706564),(1628,68725584175133),(1629,35737685041172),(1630,1004406083547381919),(1631,59380205002793),(1632,8389140525),(1633,8855491096660711178348),(1634,3557056532),(1636,8892344074954492879025),(1637,10847144907794861588519),(1638,1085497268340482223),(1639,14898749463),(1640,69822679760943),(1641,35737685082157),(1642,1139534415548391612),(1643,69826572460111),(1644,35738289045533),(1645,869299194237984938),(1648,1139516821349032106),(1650,1541621604640814286542195166150660),(1651,15101321390),(1656,130305551278274),(1657,1062978717293699247),(1658,884741),(1659,8892344074403931758752),(1663,9445818456959444811977),(1664,1153060608600146101),(1666,139104395993275),(1671,846777897163497635),(1672,15704358980),(1675,1062978718233223331),(1678,1139515171880214698),(1681,37386952409108),(1682,120960574726297),(1685,864793391425962076),(1686,68726725238869),(1687,8389402701),(1688,8389484580),(1690,59927746297901),(1691,7248601156),(1692,1139531664554631277),(1693,572010485097439287),(1694,7084306391171118628896),(1696,62129655504975),(1698,68726725025851),(1700,69825901084719),(1701,69825901109295),(1702,69826572116015),(1703,752701396206816394806418538525),(1704,68725181521949),(1709,172882053737965714429857608114666477846534),(1714,131957099847774),(1717,109963243069492),(1718,98966247743540),(1721,8892344075503913148569),(1722,88255385108873683681992741),(1723,508967238280945743),(1724,60755311630180695435149465),(1725,1053941277374930996),(1726,1080992565509521460),(1727,102815746965567),(1732,8892398120349648781472),(1737,123709890928812),(1738,86871620378773),(1739,1139541563380416668),(1741,2367765),(1745,9298154414233064259749),(1746,123151745097767),(1747,131954281152575),(1749,103915929772194),(1751,9335137999664885350570),(1752,56628406009901),(1753,2089298664070889265111775794298884),(1754,2210970833029067331860461986643972),(1756,7859177769894965215396),(1758,954862088324022309),(1759,139101912670395),(1760,112163139592379),(1761,557140121178913982342218612888),(1765,8892398125847408255189),(1768,1139539911093215405),(1771,1067459227311104173),(1775,123709353722004),(1787,1153045213423902880),(1790,102265185853589),(1792,105565935427742),(1795,1062978718233223341),(1796,1947341606001797800579367948124164),(1798,53881573138485),(1799,1139540462862434491),(1800,7822176154119836434485),(1802,68725986828317),(1806,9335133494965008302267),(1807,1080992561953112102),(1808,131957099724838),(1815,9298167921732807360636),(1819,8265100721706625368245),(1823,72846562344933714600403120),(1825,129758144225455),(1829,131957099839556),(1830,92362601046053),(1831,138554573144173),(1832,13422469174),(1834,10201579617),(1835,15033630846),(1836,1053941280126369860),(1842,13893099706),(1843,128657089167466),(1845,15034122366),(1848,131957099831356),(1852,846776247090618516),(1853,1080992565912174650),(1854,8892344075503443386521),(1855,1135035757481656431),(1856,15034024062),(1860,1135035760233144444),(1864,8302034753246813757593),(1869,15034122294),(1872,128657088217150),(1875,1008908583193346174),(1879,72846562151259686955204774),(1882,122059079508120),(1883,1135006073419169829),(1885,8265006138413439344736),(1886,9298023806541174374463),(1887,14228717670),(1889,123158725607482),(1890,131957099847742),(1893,131954281275486),(1895,8892344074403931758745),(1896,7121258451955640090760),(1897,122608030015637),(1898,7084364968206871494804),(1900,120960574529689),(1905,1071986469458575557),(1911,1135039060378640448),(1913,846777897163530409),(1919,138553498730620),(1920,131953878622302),(1922,864793391560179775),(1924,103366241058837),(1929,463906499706937385),(1930,113811936993429),(1932,6641584531752889368628),(1934,837761894231523381),(1935,1080993668713267402),(1936,1053958872312569940),(1938,1013430877135995077),(1939,11073847364),(1940,4169450608248899510313),(1942,959372836052836505),(1943,105561639927871),(1945,810740300359983172),(1946,756666866986303541),(1949,1053947874444656703),(1951,10201579605),(1952,14228324478),(1954,123709756588182),(1955,7822284280644410130516),(1957,1053944575909814330),(1958,116561655840826),(1959,116561655005209),(1961,8892344063958034096223),(1970,105563317510208),(1972,105563922063512),(1975,69825900961833),(1976,172884213550899841883573532533079089922052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2422356 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf62eb85dd0079 0x17440b58ccf173d 0x3e403c803d0a02 0xde4192807b0072) (w 0x6a415c403d8086 0x54121872680f3 0x16f42dd8d650e22 0x2d7c19a407b8b46)) (q (w 0x1c4451f838b0882 0x3061b083111aca 0x1961e4870b00c9 0x25844b98f6f0131) (w 0x10fc01d882d11c6 0x304032870f0d26 0x90403d8e910996 0x6a419280390a02))) (q (q (w 0x1e401e8361063e 0x19602183790622 0x2fe44c682631851 0x1ec1ee89651306) (w 0x168c2dd8015075e 0x194270802f0bd2 0xd840d483250072 0xde41888079007a)) (q (w 0x3b8c0ae402f8086 0xec438780150d0a 0x33cc16783dd0716 0x188428086830142) (w 0xd840178559054e 0x6a41928039007a 0xc44021807906f2 0x113c3f78f24805f)))) (q (q (q (w 0xbec17c81030da2 0xe2461882531e8a 0xe401785b5001e 0x10c03c81a9064a) (w 0x30dc4bb400f8622 0x364c3f58512805f 0x10e1b08a62807b 0x263a032c6730115)) (q (w 0xec32b407980a6 0x14c532407b80a6 0x28602989a88133 0x182060c0530e81) (w 0x14c3a2406180a6 0x41602987328207 0x20601d80530101 0x41e01d80530e85))) (q (q (w 0x44601d80530e69 0x44e029803b0e91 0x57601d80530e99 0x5ae01d80531315) (w 0x1cb20cec03b0e49 0xec39441a38076 0x6fe01d872e8363 0x86601d80531705)) (q (w 0x212a11bc0531829 0x14c612423f80a6 0xec4ea42538076 0x99601d8bc084c7) (w 0x2e8a134c03b1805 0xec4dc426b8076 0xa3e01d8a228507 0xa7e01d805316fd))))) (q (q (q (q (w 0xa8601d80531ab5 0x36d2152c0531b65 0xec55e42a780a6 0x14c28c42b980a6) (w 0xec65b42bb8076 0xec0298116859f 0x14c01d839a822f 0x14c01d8a5885d3)) (q (w 0x14c01d8f7085fb 0x14c01d87d68603 0xec029815e8613 0x5ce029817282bf) (w 0xe0a0e4c03b0391 0x14c672432380a6 0x14c01d8032864b 0xcb601d840c8067))) (q (q (w 0xcbe01d8053193d 0x2f0a1bcc0530e6d 0x14c4d3438380a6 0x14c01d81ec870f) (w 0xe26029877283db 0x4f601d80530279 0x301a04ac0530129 0x13621cdc0530076)) (q (w 0x14c65643b180a6 0xec0c843b58076 0x14c01d825a8323 0x14c01d827c84b7) (w 0x14c01d889484fb 0xec02982e28773 0xf2602986de85c7 0x36204bc053012d)))) (q (q (q (w 0x14c25640d980a6 0xec62743d58076 0x14c3d043db80a6 0xec61f43dd8076) (w 0xec22d43e580a6 0x14c127440d80a6 0x14c24a424f8076 0x14c17544138076)) (q (w 0x14c10642eb8076 0x14c704420d8076 0xec0298c7a887f 0x14e029825e8883) (w 0x1ca01dc03b013d 0x26204fcd9303b2 0x67404c41d98226 0x14f443883b084bf))) (q (q (w 0x68c0ae43b18a7e 0x111e1688e4c8887 0x1bba224cb0f12ed 0x194c04a444d848e) (w 0x11460a78236889f 0x121c228445b84ba 0x125e1b58296892b 0x1af2256c1db05c1)) (q (w 0x7c0f044b99906 0x138e08989a489b3 0x2662276c37719a9 0x2e5a280c6f71db2) (w 0x32f42e145038626 0x8b4115840c8a33 0x8b633a87088457 0x2f32206c5211801)))))) (q (q (q (q (q (w 0xf9404c451b93d2 0x5743bc81f88a3b 0xffc2188f1e8a43 0x14e634a816a87ff) (w 0x137c27288670029 0xf941e045479c7e 0x1af412782548ad7 0x1a1c21e8acf17c6)) (q (w 0x18342018214849f 0xd4c17a8c8f018a 0x95614786e8842b 0x40c3c7443d8182) (w 0x5fe5e2817e8adb 0x34922cdc04b0626 0x12c189803902fe 0x167e18a873e82ff))) (q (q (w 0x2c042c2823b1441 0x4e457445a18b2e 0x165c58085851b7e 0x18fc23589e88273) (w 0x169e2c2887910b6 0x31222cfc0dd0b3d 0x10b456645cb857a 0x105401a45cd81a6)) (q (w 0x5c42e68515021e 0x27a22e6c5970b42 0x26642e6863f140e 0x172c18a804b0b3e) (w 0x167e18f85a7057a 0x1fe430f8167043d 0x4dc09a83fd0c8e 0xb1418a851501b6)))) (q (q (q (w 0x4d62188b1881b7 0x2bb40c683ff0a45 0x404291418d81e6 0x390c5578295097a) (w 0x4d40c680150b86 0xb1406d850d01a6 0x2c042cb85a10df6 0x169c15e8b8f0b32)) (q (w 0x187c10f40db862a 0x34c32387f90386 0xf4c4f48417091e 0x36c383850f0a26) (w 0x327206dc315171e 0xcfc06280db1892 0xaf438385131c3a 0x2482080cb8f0a02))) (q (q (w 0x24a448f85a51572 0xaf42d38925123a 0x2fb4225418d8b3e 0x4d428a81710a32) (w 0x4320b8c415085a 0xd419a83cd0796 0x168411e817101a6 0xd9c58085970b0a)) (q (w 0x140415e818d1c3a 0x11bc359410d971e 0x8f470388270982 0x36c6248ec282e3) (w 0x165c2c286fb02e2 0x140408681011602 0x219406dcb8f057a 0x18fa080c2bd13ea))))) (q (q (q (q (w 0x84a05cc5850172 0x2dcc07082570796 0x4365c789990ce2 0x1edc1e581631489) (w 0x3874580823d1ba2 0x2e3c4fa80b9021a 0x38da05cc377057a 0x4060808377057a)) (q (w 0x32606480cd04bd 0x1832086c77102d5 0x31c13141718822 0x636083876c818f) (w 0x65a0e1c2cf0c19 0xa340b5418d831a 0x228467842139076 0x241469d892a852b))) (q (q (w 0x14fc0ba83dc857b 0x1694388828d1422 0xa6c14e867a8797 0x35ca100c2010406) (w 0x80e00a84df0b76 0x44a14dc2431afd 0x237a1e6c83b13c6 0x7a405943318662)) (q (w 0xb2c5e443d39516 0xffe4378afe87fb 0x30ca218c3151695 0x14bc4a1444b85a2) (w 0xf0c0a7819088df 0x14240e141918ba6 0x2643e785790512 0x534242819100c2)))) (q (q (q (w 0x64453d8aa68323 0x2a7c5628975067e 0x20945d581d31326 0xb442ac8973055e) (w 0x7f43bc80c08323 0x34f417a802d028a 0x2fec54b84bd904a 0x192c245865f196a)) (q (w 0x15641dd86bf154e 0x130615781d3040e 0x25d2011c0230979 0xabc360865b0982) (w 0x25d225ec19112e6 0x8a260c64b18ae 0x264c26040238776 0x12143458cb50046))) (q (q (w 0x1042260c20703a6 0x1b942fb843b0c0e 0x1ebc2608cbf17ca 0x844011814f00c2) (w 0x12f4242868b196a 0x20944b982af0322 0x1c1a011c1d3040e 0x25d465f8ad70cd6)) (q (w 0x32fa0c8c33f06a6 0x15640c881d3191e 0x14444a841918046 0x3140a683b50806) (w 0xbd416a82d70c1a 0xd4c33382ed191e 0x12160e98559104a 0xcfc64789bd05e9))))))) (q (q (q (q (q (q (w 0x323c1b844bd8e0e 0x259c38a8709067e 0x25d425e89510a4a 0x8c0e98559090a) (w 0x28e2011c1910c96 0x2ac2af41918b8e 0x208c5388b270182 0x832055c2d105de)) (q (w 0x24741cf82d9176a 0xa410843719182 0x7c41864025804a 0xb743ae80ec890b) (w 0x352c24289b502ba 0xa3a16ec395140a 0x101430444bd93ba 0x106406b8072880b))) (q (q (w 0x230206bc50f0a26 0x149c294893f001e 0x24745df89648983 0xa1c09e45098b9e) (w 0xbbc1938aa901fe 0x2b8c284834105a6 0xc7c1dd8c3b140a 0x30ec1a083bf12ca)) (q (w 0x3fe4b2831f0776 0xc1a09ec52b127d 0x572143c08505b6 0xe4c0b54509969a) (w 0x146621c89648a23 0x256a2afc2cb1855 0x166c692413d827a 0x17cc03483da8b37)))) (q (q (q (w 0x169e29688c08b3f 0x329200bc685002d 0x16ee0d480fb1862 0x24fa2e1c9f70719) (w 0x123c32345c78a5e 0x1634038809f0a1e 0xdc416c8cd0813f 0x31e44a64371923a)) (q (w 0x258c38c83770982 0x14664ae85190983 0x151c2e5c1a70e79 0x7c446d82cb025a) (w 0x1c3c342871b12ba 0x2e7c48e8361061a 0xe9c388809302f2 0x116a2e6c51912c2))) (q (q (w 0x204c4ae445b94b6 0x90c75745cf92be 0x173c2e68015075e 0x2e7c186891d03ce) (w 0x5e4387868502d2 0x14644b083a70e22 0x119421784c88b9b 0x2ea4039801512be)) (q (w 0x17bc4ae81a70342 0xb2438d84e719ce 0x258416588db0586 0x1994050442f8a32) (w 0x35cc29788c08993 0xb0c673842f127e 0x26da2e7c51912c2 0x68408483710242))))) (q (q (q (q (w 0x139400a8c3100e6 0xb2438d85c509be 0xb2c21780510586 0x4262e7851912c2) (w 0x1bc4272864b1c7d 0x2572090c33f1862 0x3c2405d442f93b2 0x1d840ce811f01d2)) (q (w 0x1b8c37285f90bee 0xc941ae84a50f2a 0x207421781c704ba 0x257a05dc14f05ca) (w 0x1bc208fc95d1752 0x38fc32586ef0176 0xdc418f88c10776 0x25842e2812105e6))) (q (q (w 0x171a05dc4c10a32 0xbcc46080bb09ce 0x258426081090242 0x47a05dc5cd0a32) (w 0x139c0f181098d56 0x168c38d852f127e 0x258405d86850e1a 0xc3c00b411f8a32)) (q (w 0x230418883e0802f 0x236c084811f0342 0x1c3c1c5871b002e 0xd84260851912c2) (w 0x2ec3428995123a 0xb2c18783de802f 0x5e00b89088177 0x113453a845b1a61)))) (q (q (q (w 0x2a0c40e895f048e 0x5c4b241098bea 0x47e1d78a4a802f 0x1c244cc8c7712bd) (w 0x17c2090c06f0b26 0x8320f1ca1d034e 0x24241688817167e 0x5c47985c50e1e)) (q (w 0x832179c9650716 0x69c08e43e1902e 0x1c644f487ed07be 0xf7e287894c823b) (w 0x12e4050826b0d75 0x2074386870f1682 0x9ac347895c84d7 0x2154268426b8dde))) (q (q (w 0x8f403b801508ca 0x196c13540778486 0x10be1ad8a3484d7 0x2594217835904d5) (w 0x2422135c01711e6 0x258a1b8c31506e2 0xf7a217c26b0e0a 0xbbc30584030066)) (q (w 0x257c2fa864d14e6 0x129c11f812087bf 0x1c3419f8345068e 0x259439d83df15a6) (w 0x207408e847b0b26 0x258c38c86b705e6 0xb4c217895f04d6 0x47600b88f3123a)))))) (q (q (q (q (q (w 0x259408e85c506e1 0x47452888da823b 0x10bc4af801711e6 0xbcc1358963060a) (w 0x1c240338a1c823b 0x277a033c71b07fe 0x1c6c446851b0daa 0x1b3c4cd412189ca)) (q (w 0x1c6c0338121143a 0x17b41e886dc80cf 0x27a42c984e50cea 0x17c2033c71b00ce) (w 0x139433a86dd07a2 0x258438d89e90b26 0x78c384426b823a 0x4744b0871b07fe))) (q (q (w 0x1b3c1f141e384d6 0x9ac0f181210bbe 0x4744b080670e36 0x15642f8406785e6) (w 0x1c6c36e83d10de6 0x4744b0806712c6 0x1bc44b14121867e 0xcfc090864b00ce)) (q (w 0x3704001891c8243 0x5c479812109ca 0x19c4b1811d12c2 0x26cc2e58e3e8243) (w 0x2da20f1c71b0586 0x5440f807308ca 0x1c6c0d381a10e7a 0x9ae08e896109ce)))) (q (q (q (w 0x82c4ae81f11211 0x78c13583e30546 0xc1d9891d12be 0x139c01088db03a6) (w 0x1c6c179801711e6 0x4744b0806712c6 0x2fd422841e38242 0xb2c46d81d30a0e)) (q (w 0x1bc437781a707c6 0x171440e864b0e7a 0x24fc0908c1b0e36 0x2584033896303c6) (w 0x5c47982f3023a 0x190403b8336823b 0x48408e8335163a 0x258c1798003123a))) (q (q (w 0x5e00b88f300ce 0x24fc00b810912bd 0x19c4b185c503c6 0x2c840bd83dc802f) (w 0x17ec0348ba91026 0xb4466840679132 0x2ed4074807880ef 0x1a41844079973e)) (q (w 0x1c3c0bd85f30106 0x17144b2870d12ba 0x146a00bc0170d0a 0x213a084c71b141a) (w 0x1af404880110336 0x29443268a730c62 0x21d4069411d8d42 0x66e043838c8243))))) (q (q (q (q (w 0x113453a849514a9 0x330440e895f0292 0x52600b892f0b8a 0x282a043c08701ad) (w 0x27ec48e40d78ab6 0x1bf20f1c017125e 0xcfc0a48af5047a 0x5c0f186f304d7)) (q (w 0x9ae00b826a85e7 0xd165738b5d046d 0x24bc1ca85c5103a 0xbce179824d002e) (w 0xbcc1a1826b1239 0xd12135c017125e 0x78c16c8343184e 0xe542e2881d123a))) (q (q (w 0x1bc20f1c017125e 0x207437983451a6a 0x5c49783950b8a 0x38479382fe85e7) (w 0x114423d848700e6 0x25342e2881d0dda 0x5c4978355067e 0x11a44c484a0868b)) (q (w 0x1cc5b584e50112 0x5242898d9301c2 0xbcc1a286ef0c96 0x96c479870f0d0a) (w 0x364c0f18395103a 0x24bc4a6896104d6 0x27ac4794149802e 0x258c682891d01fe)))) (q (q (q (w 0x5c49789610292 0x524635895c8293 0x5264848017125e 0x2f940e98ae5154d) (w 0x5244b241e3855e 0x207422089648293 0x2472135c017125e 0x5c49780ff1a0a)) (q (w 0x9ae4b0826b12c6 0x236c0f38313185d 0xf04242830d0546 0x352c106816f02f2) (w 0x17141ca8a3912ba 0x5c49785291182 0x25940a48527127e 0x24244b0826b11e6))) (q (q (w 0x182c57f8d388293 0x2572135c1c703be 0x259400b814901ae 0x4e62cc8138802f) (w 0x169a09ec0170279 0x5c4ad813d001e 0x1914092873c827b 0xc3c0f041258676)) (q (w 0x5261b082ff05f6 0x2422151c3a51a91 0x284460d83db1676 0x256c40e8965168a) (w 0xbce00b813d11e6 0x4721a2c1070fa5 0x257c1dd85f30d0e 0xbcc4b189f512c2)))))))) (q (q (q (q (q (q (q (w 0x169a1aac13d11e6 0x4f400b895b01b6 0xbcc4b1835513ea 0x4f600b895b17a2) (w 0x2572179cccb080d 0x1ec386413d827a 0x16ac23f870c80f7 0x1ec2d4816a86ab)) (q (w 0xdc616b81a280f7 0xece19a823d1601 0x37c73c43d18e0e 0x10be118840687bf) (w 0xb6405980070431 0xf4c4844007940a 0x24fc460817f11b6 0x1494295852d129a))) (q (q (w 0x256c07f88f312ca 0x2ce09e892f002e 0x1c442d582dd12b9 0x126c1b583df11b6) (w 0x2cc48e8d25130a 0x25942ad890901f2 0x5c4ad813d125e 0x169c00b895b17a2)) (q (w 0x28da059c01712b6 0xb4451c88230566 0x81c484855b01ae 0x44c3c480b311e6) (w 0x25944408d4b1422 0x5c4ad813d125e 0x236c16e89088167 0x24bc4b288810166)))) (q (q (q (w 0x5c4ad852d027a 0x2d410c401792ba 0x35e24483828167 0x25a07fc6911aed) (w 0x32fc54f82ed0296 0xb1c13b413d83a6 0x9de67981848433 0x21a090c1210a25)) (q (w 0x8f410c40879602 0x94c48b42c786de 0x1c3478286a30426 0x33a129c5a513e2) (w 0x18b417781950326 0x94c494893b0682 0x1e340d881bf0eb2 0x13bc14784f509ee))) (q (q (w 0x25dc78289f08327 0x64e0c986e90be6 0x6fe22e845704bd 0x24d2129c36b17e1) (w 0x2174039425f94a2 0xb76320898908d2 0x115e26384bb0bd1 0x8ba12fc25f11a9)) (q (w 0x704124410d821a 0x92656b86e88383 0xf04502883b0319 0x8ac318418d99b2) (w 0x311c725422b8c66 0x31406e840305de 0x104222dc5130a1e 0x1e9c1af852b00ba))))) (q (q (q (q (w 0x13dc147819d0f32 0x73406282ef0dd2 0x2ecc201860b0a2a 0x25f4725864d0bea) (w 0x5c12683bb01b6 0x1614580896f001a 0x13ec168845b0b1e 0x23344c1831f106a)) (q (w 0x3222dc8ff0d6e 0x245422d8f2d0f96 0x116e46689830d6e 0x211c306812515ad) (w 0x1bf402b808d003a 0x227458f893d038e 0x2c042cc8403130e 0x37c09c85850b2e))) (q (q (w 0x34944c2836d07be 0x3cca092cd0513ea 0x30c0958977035e 0x49468280350836) (w 0x16642cb845b1302 0x144c09c85150806 0x3132095c983119a 0x34144b7812b082a)) (q (w 0x260c28a845b1302 0x30432986368257 0x1ba427b828f037e 0x8644be82290bea) (w 0x1c1c00b8b01058e 0x71c19f83511376 0x33141778a1d11ce 0x31406e8a9f05e2)))) (q (q (q (w 0x23fc1688cd30256 0x24ec4668835024a 0x260c22d898113ea 0x3bbc49d4125922a) (w 0x27b41b58da28257 0x261424d83df13fa 0x6fe08887e6835f 0x18cc4708cbf11f1)) (q (w 0x6bc692421995ae 0xb1e08d8540835f 0x26d427b819d0edd 0x1aa222dc6e90bfa) (w 0x7d45558a170966 0x150c0bb80b688bb 0x285c49040b78a7a 0x6de0db827a82ef))) (q (q (w 0x24aa13dc557002d 0x165c50344658fc6 0x3de38c80f6890f 0xe2224ac071163d) (w 0xac1da43898052 0x15e5318056876b 0x32204ec4890139 0x1c5409940c9804e)) (q (w 0x128603788608267 0xf221dcc02b0771 0xc4c0cf40018002 0xd260058348833f) (w 0x362012c02506f1 0x11ac00b405980b2 0xde6239801681b3 0x5a1e4c5bf002d)))))) (q (q (q (q (q (w 0x15ec00b446b88e2 0x11ce2be801688e3 0x5a253c57f002d 0x16d400b44b98b02) (w 0x13062db80168977 0x5a263c5b9002d 0x162400b44d18b82 0x146e2c280168a33)) (q (w 0x5a097c12f002d 0x48c00b41298252 0x14f62a680168247 0x5a2a5c54b002d) (w 0x161c00b454d8b16 0x156e2c180168aaf 0x5a098c131002d 0x153c00b45538aa6))) (q (q (w 0x5e2aa80168a9f 0x11d209bc531026d 0x14c423c44758a62 0x76298801c88f3) (w 0x167200dc5310035 0x1b9c05b45318a62 0x616a8000816f 0xada02cc05b00b1)) (q (w 0x11c42a742b7878a 0x69425c85e8878b 0x15ee29788b48aab 0x109e2fd869b084d) (w 0xc1c0fa87ff08b5 0x6c40f9811088b7 0x7ce21487b30f72 0x24da2becb2d12a9)))) (q (q (q (w 0xa3c060457f988a 0x160e28d85128b03 0x2f745638f150aa5 0x153c76980168b0b) (w 0x161c2c2850e8b0f 0x160e28d85830b0b 0x4da2c4c5850a25 0x14644f44187830e)) (q (w 0x522c5c7010dfe 0x15a1e4c4d10792 0x1ca0e0c08f0382 0x11542a745938a32) (w 0x164e2a6859288ab 0x336a086c2850219 0x69c2f542858452 0x169e2d185528b3b))) (q (q (w 0x1ca107c047041d 0xcb225cc4730972 0x4c42a940d581aa 0x16d6253854e865b) (w 0x17c22dbc129002d 0x1022dcc71915fe 0x26c30e82cb053a 0x6a438c8df68083)) (q (w 0x2dc4084409b8a1e 0x295c2728e6518ce 0x27a41bd8367143a 0x3642a741098e36) (w 0x11ac260854e853b 0x1cc09485528b7f 0xdee1bd84308b83 0x10c616282751791))))) (q (q (q (q (w 0x16e2275c49909d5 0x1c64218867d0932 0x27a2218c1a90cf2 0x1a5c1584499948e) (w 0x287438b837a8563 0x9741c4437b8596 0xe26304860f0bf2 0x1c1a020c04100a9)) (q (w 0x36403940558a36 0x2bfa2dcc64115ea 0x1c645e48709058a 0x2cec29c870c8b8f) (w 0x1a5c29c45cb9a9a 0x47c2a585488a73 0x27a22a4c23d1c0e 0x171c52b8b5309c2))) (q (q (w 0x2e4c2a444e18e32 0x152e06c8f1e8a93 0x4262e3810918dd 0x2a41bc89890801) (w 0x2aac2118425033a 0xde432045cd9432 0x173c5b581308b9f 0x36432345d38252)) (q (w 0x176e68780888baf 0x87410f861d009d 0x18cc34f845e843f 0xcac1f3445f8c6e) (w 0x12e461882c90cde 0x326c2f643e788e6 0x9140a98365097e 0x54e26f8b6b139e)))) (q (q (q (w 0x55a239c46b0a9d 0x9d42a785531382 0x27cc0abc6ff0e06 0x1f3213ac51b0e46) (w 0x19476244bf820a 0x19628d87070aa6 0x1922eecc530a9d 0xce2032c9f10b46)) (q (w 0x1c422efc0171386 0x123c287406580ca 0x27a438885a30a9e 0x27c428d827500ca) (w 0x1942cb809a80cb 0xddc652409b93d2 0x144c0b0870684eb 0x19f4247c0731602))) (q (q (w 0xe461c885108bc7 0x144635789911305 0x140a2f2c1a901f5 0x170c039450386fa) (w 0x7060e0801c8bdb 0x1c8a250c7150941 0x1aac6d745f7943a 0x36e40b18ed48bf7)) (q (w 0x85c37d8b0101c6 0x115a302c66b0b42 0x190440a876b0356 0x9c428785c318a2) (w 0xa2e145863e8357 0x219222ac5a308a9 0x13ac6e144579a4a 0x3594049808f0b46))))))) (q (q (q (q (q (q (w 0x36e430f8221040a 0x178c00f827304de 0x13c3838a4719e2 0x143c5ca80e1081a) (w 0x143c2018e4b1a4a 0x15a049c457081a 0x324c00e808f1692 0x1694160408f803e)) (q (w 0x24e14580928443 0x9be17f81df1da9 0x3024160ca3b1215 0x9ba22bc96f1262) (w 0x2192137c2ff03ba 0x1252275c0930b1e 0x247a0e0c4630382 0x25bc48588dd07a6))) (q (q (w 0x6b44f88c4c8c0f 0x261420d81c10c0e 0x13ac07c80df0a06 0x1664580851b0b1e) (w 0x1e20e0c0930b2e 0x2cbc4b38a0505b2 0x25bc461890b123e 0x11d42fd4079835a)) (q (w 0x125402b808d003a 0x21f2303cdd1047a 0x181c4c28c510ff2 0x163c39184eb01be) (w 0x85c2cb85990a36 0x24c58081c10ce6 0x70637385428127 0x153c5758333158d)))) (q (q (q (w 0x1cc25d858515d2 0x13ae2c7850f090e 0x8e457480570035 0x100c3e48e4a8037) (w 0x6c206858f0a1e 0x1cc2c7819b09d6 0x8e60708093090e 0x103638185f70e0d)) (q (w 0x8861108ebb12d1 0x13ae11c80e10819 0x342a887f708ad 0x137423c84008b0b) (w 0x22430e842d0986 0x121c09c81631b72 0x395a09cc50d0a36 0x146c2c281390442))) (q (q (w 0x4e6049823909d6 0x58e00b8bdd0aa5 0x2c02110c1390a25 0x4e609c822104de) (w 0x34740d642219a4a 0x49458a42398716 0x146c11c845713e2 0xf7c43e889d0442)) (q (w 0x4e407c80df172a 0x88614581398dd6 0x28ac03c89f11ca9 0x163c3918605035a) (w 0x168404483e90a36 0x4e411082170dee 0x1e61108b0104de 0x4dc291817d0215))))) (q (q (q (q (w 0x105401a80c3030e 0x1c8c0ee85150c0e 0x146c58085990b2e 0xbfc10b82210b1e) (w 0x1e4049813901be 0x165c267850e806b 0xd41b681ad1942 0x219401a8ca10942)) (q (w 0x1e601a8ca1090e 0xdfc1b681ab1729 0x6465086710b2e 0xdf4002803500f2) (w 0x121c432803506fe 0x249200cc0351942 0x247a03cc981071e 0x62049c96f071e))) (q (q (w 0xd465085971a4a 0xd608689cc8033 0x2922061cb050529 0x1c1c19f82ef05a2) (w 0x143c06184031afa 0x642c78b95018a 0x42e1ec89288187 0x3c7429181891b29)) (q (w 0x4367658bbb0b46 0x252c4c081e311cd 0x88c301810d1276 0x7c1fd81e50c3e) (w 0x18fc383864b19e2 0x143c201804f0632 0x111c17a410d8032 0x187c111860305de)))) (q (q (q (w 0xcfc0b08a891b56 0x13c00c8319021a 0x163c0618b95018a 0x30f40b140c38266) (w 0x2c4c0368086821b 0x2a2404341378c7e 0x30f409b816106de 0x1c1a09bc513010f)) (q (w 0x4e66df85e31932 0x100c2438e4b0f92 0x31ac49241618a1e 0xbbc1a089011242) (w 0x2bcc3a98c0b17e6 0x23fc085893a82c7 0x21c57981630217 0x2e540628c3d02c2))) (q (q (w 0x58606180190b1e 0x32342f8815b0a25 0x30c0b0871509ce 0x91404f40c38b1e) (w 0x163c31f8dbf0242 0x56e25d85dc813f 0x3b1479d8a731b4d 0x100c07c86eb024a)) (q (w 0x5862c780c30a1e 0xd042368c771269 0x2bcc6be8e7b05de 0x143c2018513018a) (w 0x163c0b081ad0032 0x640b08af30216 0x42e2c78513018a 0x99c0b0cc510c8d)))))) (q (q (q (q (q (w 0x18fc4cc809f0702 0x144c28780dd0216 0x4cc061858f0032 0x281c2808e0e813f) (w 0x1dac6fe4133935e 0x2e4c23a84bb0aa6 0x266411d86470c86 0x37424380730266)) (q (w 0x144c287841501a6 0x27c061810b0b1e 0x69450e89d681a7 0x34c38a84e70be2) (w 0x27e2c780c3013e 0x10640438c3d0271 0x15ec47740878a1e 0x34e15e89408187))) (q (q (w 0x42e2e9812f0d55 0x1902099c0d9002e 0x28e4485413988d2 0x24c49841639262) (w 0x17742d182988127 0x364707417d8a36 0x90c39185fb0cd6 0xf240be851b135e)) (q (w 0x27c28d85dd09a2 0x61e625812482fb 0x5f604f86eb02fa 0x27c0be85a508ad) (w 0x6ae04f88648313 0x34a0f1cc090e19 0x62404f81e30a56 0x73414740d382fa)))) (q (q (q (w 0xa8c5c886e902ba 0x242c4b382d10be6 0x16b42d7882111ea 0x1bec1d941898b4a) (w 0x221438881210716 0x6244d7870d0d0a 0x19ac0be80190356 0x34c04f89af0e46)) (q (w 0x34e04f86eb030e 0x4864988bbf123d 0x144c2878c510b0d 0x2e220bec0d30a36) (w 0x46429d828304c6 0xd0419487a5077e 0x24c448f88f50126 0x24e2d288210b62))) (q (q (w 0x5f4049852b0241 0x46600c809f01a6 0x48408c8a8f1231 0x27c069817d0126) (w 0x3a0404f84650032 0x4cc6df40d3813e 0x26bc391866b0e0e 0x37420641198a36)) (q (w 0x37650385131b7e 0x374287810d0a25 0x27c00c851b0232 0xfc414f410d81a6) (w 0x15c35540098012 0x19ac247823d104e 0x36fc22b89af0e46 0x46604f80d3090e))))) (q (q (q (q (w 0xa641d980dd026d 0x27c00c89f10716 0x169406984871b7e 0xf4206ec10d0232) (w 0x492086c7110716 0x27c4b786eb0a5a 0x2c240bb40dd81ba 0x108c34281c503ce)) (q (w 0x10342918d9704e2 0x1ac409181830476 0x27c2a98dfd017e 0x144c06e8589090e) (w 0x34c28d850f082a 0x3742d18b06817f 0x24c58340bf817e 0x6404f80dd017e))) (q (q (w 0x144c0c9851a8127 0x3a9c103896f106a 0x734669800d0d6e 0x27c17780c514ce) (w 0x23fc494893b0682 0x3740498019186a 0x24e1a880968033 0x10a204fc3450b65)) (q (w 0x1a3411540bf8a56 0xb541b8407d80fa 0x9440728c9281a7 0x35040bd803481bb) (w 0xd65498c770d12 0x241a072c01917c1 0x73401a41199476 0x23c42fa860b03aa)))) (q (q (q (w 0x13545d34121965a 0x5de25d85b48247 0x18fa0bec1bf0d4d 0x154c06c81291b7e) (w 0x60e25d84a702ee 0x149c4a141879076 0x1b020c9c68f0313 0x6ae04b84d5065e)) (q (w 0x39400c81931679 0x54097855281cb 0x396072870e8327 0xe547288019120d) (w 0x6463640e581ca 0x6436580e51256 0x20ec28488a881cb 0x9da0dfca050c02))) (q (q (w 0x1f0c0d541c5847a 0x23c06880dc8357 0x2bfc2538b8b0036 0x4844a9401b86da) (w 0x32246098034811f 0x154451d891081bb 0x2b3c7974121926e 0x31dc1c58d1d0452)) (q (w 0x24420783c683c7 0x25c430486bb1436 0x171400c81e312a6 0x15440908ad7086a) (w 0x28ec53b41e381ca 0x78e2a881e30afe 0x97c15682090069 0x79634487c70d7a))))))))) (q (q (q (q (q (q (q (q (w 0x1b942fc80c905e1 0x32fc0e98c730812 0x23e44708e590d16 0x330c04781e5126a) (w 0xed406683b88193 0x74c10482890c1a 0x25e447186550bea 0x12a420784e283cb)) (q (w 0x18041cc86bb14e6 0x85e2e285510e1e 0x23b408e84ef01b9 0x2b5c2a882171266) (w 0x7e43be87b881bb 0x24463584090852 0x73400886091436 0x25c447c860b161e))) (q (q (w 0x2b5c04780dd126a 0x4606482070aa2 0x482047c2d50a41 0x78c18f84350022) (w 0x1482008c01901ca 0x352c10380690732 0x388451d870f0412 0x154456b897303ca)) (q (w 0x25c4635890e8193 0x15f43ec80c90c9a 0x640f180110afe 0x75c3ba8c8a8023) (w 0x1643ce86150122 0x182c72584490366 0x1bd44be85f50c9a 0x10d417289771302)))) (q (q (q (w 0x185404883c680b3 0x103c37a89770d76 0x260432685f51c96 0x64008897d12b2) (w 0x4607284350b8a 0xbba02cc0591275 0xd04725860b0066 0x17d402c8c3511fe)) (q (w 0x25644c089290c9a 0x443e4893b12fa 0x142a008c0e50032 0x103c2b0860f173a) (w 0xce2778cf50356 0x148404280930059 0x7e2016c113027a 0x14d41db40598372))) (q (q (w 0x34c20483f90c1a 0x34da042c4ef0dd2 0x44c0508097081e 0x174091409182d6) (w 0x77c57f409380b2 0x24402f81aa8193 0xa9437440dd8226 0x285c5128eca823b)) (q (w 0x48624281f101ce 0x48e1e08889077d 0x48c0cb805b1a9d 0x1e3c3b481210a52) (w 0x25cc35280810226 0x255400885c5030e 0x4864888da70032 0x4860908da70e1d))))) (q (q (q (q (w 0x60c09085ad17d5 0x205c08e41218022 0x20b44888b0d05b2 0x25cc2f9811d924a) (w 0x1e4502801912aa 0x1e649b89810242 0xab4143883d1485 0x81c294818d0d72)) (q (w 0x5743bc816b0eaa 0x1a3c62e86011076 0x25c01941218e16 0x48446f82af19b2) (w 0x180462e883b0226 0xce385868f1456 0x6fc13180e903d9 0x2145348a711152))) (q (q (w 0xcc47b82d10412 0x3014385842b121a 0x5743da816b0d1e 0x28ac62e86011076) (w 0x37404986e88067 0x241c2f98a1509de 0xcc38783951e5e 0x44c3e1815d0ef2)) (q (w 0x28ac3008c5d1076 0x10d42e280191d96 0x440c180e500f2 0x14fc09f850a8067) (w 0x3740d885650812 0x1a442778413013e 0x9ac16f82f8810b 0x5b41e0409386da)))) (q (q (q (w 0x24c47382af090a 0xb6c47f80850726 0x1714374801305a2 0x2ee42f984ef106a) (w 0x24544ac8183086a 0x4400c807912ee 0x1e4a042c03301ca 0x23fc466836d04d6)) (q (w 0x13bc37482d10a52 0x21455688e70be6 0x60c00c8959122a 0xcc4bb85f30022) (w 0x205c29480068067 0x2484602890d05b2 0x1e40d687531416 0x1ca042c0330032))) (q (q (w 0x37f446680630a06 0x5a407588ff01b2 0x129c25d81770aa6 0x13c427782a502e6) (w 0x24a416c88350dd2 0x25dc58a85f30d22 0x2be4327895900f2 0xcc0428929122a)) (q (w 0x12ea031c0110032 0x2864211852315ee 0x39c03189770be6 0x256448a82d90c9e) (w 0xcc04289290032 0xcc5f9893a8067 0x17cc1818a1480c7 0x60c277870f1266)))))) (q (q (q (q (q (w 0x240c0318995122e 0x64496801100f2 0xbe2008c0331276 0x180429040338192) (w 0x462031c83b13c6 0x131c2a940798aa2 0x34140084085825e 0x27e2fa89528127)) (q (w 0x3d2a064cafd0459 0x3a843a984ef0496 0x12ec0ab40dd835a 0x372072c715094e) (w 0x394049801915ae 0x204c48640dd8022 0x24c0d680dd121e 0x107c4e980c881bb))) (q (q (w 0x12c216819f08a6 0x139c30e88cd007e 0x1c54293894b0a52 0x239c00c89590022) (w 0x24a44bb8f130193 0x24c06e893b122a 0x20ec66882fc8127 0x184425e812681bb)) (q (w 0xc1c0ae81f50c26 0x281441d8d4b1502 0x2432075c0dd0ea6 0x2bcc07589070c52) (w 0x1adc00c8d05035a 0x39404989eb0c4a 0x17cc70640938022 0x24cc47684ef01d7)))) (q (q (q (w 0x64049892d1206 0x24e00880e513d6 0x34144948b7d0191 0x27ac049893b11fe) (w 0x13f437440118022 0x326249827c8127 0x23d2072c36d0e01 0x1e2090c8f91762)) (q (w 0x196400684570a4a 0x2f7a03cc0110032 0x34042a685191942 0xa46918804824f) (w 0xb02013c02b004e 0xa6008800d17ae 0x14946028713120d 0x6409380290b4a))) (q (q (w 0x1e40088723001a 0x18c06682e28053 0xe641ca83090122 0x282c034870d0d42) (w 0x180410485f3161e 0x25ac4b38bd711ea 0x3012015ca2b129e 0x34014802b0a4a)) (q (w 0x46203cc0190022 0xa401580790a4a 0x196400c8011001a 0x115a006c0110032) (w 0x145c08c40298022 0xae01480190a4a 0x1be203cc2a50605 0xa600c80290056))))) (q (q (q (q (w 0x17d432a81d10c15 0x640148e6a8057 0x1e2409140298022 0x34ec48340cd832a) (w 0x1fda08cc94f125a 0x332093c94f0a2e 0x2ce425a80070226 0x3d1c4388f130742)) (q (w 0x241c4a883951236 0x16e2066c94f125a 0x173c442832d0a9a 0x1c3c38886850b46) (w 0x640068e6b0cd6 0x39ac1ca80290022 0x4be00c80111d36 0x14944b382a307c1))) (q (q (w 0x4bc42b80cd05b2 0x39ac74d8659072a 0x3435b80110032 0x34d46ba830c819b) (w 0x86c69b860d01da 0x1d543ae803b0812 0x5ac0ae80130dd2 0xe544b385f30546)) (q (w 0x24c44a7890b09de 0x16942d685af1042 0xb9406680110032 0xee00880191cd6) (w 0x4be08c852502c5 0xec06680110032 0xee00880191cd6 0xe5437485f301b9)))) (q (q (q (w 0x242c47a84ef05a2 0x1adc2d28931129e 0x28e432c41578c4a 0xec73581571d36) (w 0x3401480110032 0x1d7c076400d819a 0x664ce84d68023 0x112a014c0130769)) (q (w 0xee3ad816b01da 0x13b400640cd8362 0x1c6400d80e482af 0x6e2ca800d0e0a) (w 0x396549845517cd 0x3438c801b1569 0x254c2e48c768037 0x23c41e78e1082c7))) (q (q (w 0x2ea4471416d92a6 0x5ce488897912e6 0x1c6463c84990dfd 0x171a0bbc58f001a) (w 0x189a0c1c00d0862 0x2f4a0c3c3110352 0xe2c2f783e30996 0x1a245498c770b46)) (q (w 0x231c5ec88b6831b 0x6560b185291172 0xddc187803302ad 0x13844a34033801a) (w 0x255420e85270862 0x29fc4634157801a 0xf3c2948305118a 0x5dc0ab800d032a))))))) (q (q (q (q (q (q (w 0x2bcc04981628357 0x138419f836715de 0x55c0d584310306 0x5dc56b800d0066) (w 0x5cc0c381948067 0x5dc00687190036 0x2ab445b401b8066 0x5b429488c51166)) (q (w 0x25c2049cad7032a 0x55e48788e1155a 0x6342d18a570bd5 0x24c0d481570e1a) (w 0x5dc019801b02e6 0x3438c8ad70aa2 0x10c200dc00d0e0a 0xce00684e10e0a))) (q (q (w 0x23fc4c08a5112f9 0xcc473800d001e 0x14a446685271296 0x1c1400d817712b2) (w 0x18d448f401b801a 0x259c3a5896a8067 0x1bdc08685a51ba2 0xd9c00d81371602)) (q (w 0x144a049c00d171e 0x16940194087810e 0x121c12b403396c2 0x30f42d3410d801a) (w 0x265209bc5131e02 0x1694485891f17ae 0x5ce00d80931e02 0x5cc28d8087026d)))) (q (q (q (w 0x4de00d8865021a 0x13344b38aab0069 0xfdc4b5890b12d2 0x178c126831f0aa2) (w 0x6c01984870036 0x146c04385888067 0x219408681370066 0x47c67040338036)) (q (w 0x18fc2db846b0c7a 0x21e00683670e0e 0x2664039823d0a91 0x21c006854d0a32) (w 0x154c2198eb4821b 0x11cc0c941378a9e 0x58e0b1895482e7 0x242c48f8bc712cd))) (q (q (w 0xb641cf82f282ef 0x60e5e38a8b173e 0xce00d8033031d 0x3405c80930201) (w 0x21e28d80868127 0x24e00d818f0126 0x4f2080c5590aa5 0x2b6c4708a9f018e)) (q (w 0x2a4c2e582d10226 0x16940908c5d0fee 0x29f2063c3a7074a 0x238447c8be5187a) (w 0x3943258b050bbe 0x9c063851b0e0e 0x1941c5800d06ce 0xcc049801b1732))))) (q (q (q (q (w 0x23a2063c01b031e 0x24c063890f1e6a 0x74c22740c78066 0x238c47d8cc30ade) (w 0xc6c063882d12f2 0xcc00683bb0dd6 0x2742063c093063e 0x29cc66b85a50a56)) (q (w 0x23744708a9317ce 0x154456b8156827b 0xe2c14289cc82af 0xcc0ab8c770d12) (w 0x1d440638093001a 0xe7c4cb40338036 0x6c019817700ca 0x6c30c801b031e))) (q (q (w 0x7ca019c01b0ea2 0x1ba4009806907e6 0x149c4b385f31436 0x208400680db079e) (w 0x6c47a8c9105a2 0x149c1e740938066 0x24c00780b91282 0x24e00680330036)) (q (w 0x5ca063c0db0019 0x2e406341578792 0x340498525079e 0x21ac48540938066) (w 0x24e00d810d0126 0x2e600780b90f59 0x1b045f2843b0049 0x96404b805f0422)))) (q (q (q (w 0x2b140a5879506be 0x32440e98a9f0226 0x341dd86eb05a2 0x2e400640259a9a) (w 0x1aec32e8094812f 0x74c01286950952 0x237404b88f505a2 0xeec375890b1042)) (q (w 0x25e18f80f9001a 0x43646c802511e1 0x3e462e8525018e 0x4320bbc027063e) (w 0x21c66b8525004e 0x25c18f80f902ee 0x21e00d80330126 0x227466d8b93023d))) (q (q (w 0x341ba8c7d1332 0x3406d8e9a812f 0xcc04b80870036 0x6d401a40878126) (w 0x23d460989cd1522 0xd64b48adf099a 0x375c045409387ee 0x1c1c1c58b050bbe)) (q (w 0xd9c00d851b00ca 0x14941e74065801a 0xd4006809300ca 0xd6043801b063e) (w 0x1960078f2d0f59 0xcc00d800d006a 0x2944012890e806b 0x92049c12118ba)))))) (q (q (q (q (q (w 0x39448788f919ae 0x13ec09e80930a36 0x5b2012c027063e 0x345cc80250a4a) (w 0x6c006803500ca 0x96043803301f2 0x9e00680db08cd 0x94019801b12d6)) (q (w 0xcc00d800d0172 0x3340e68b90806b 0x2ecc37484f71676 0x20b407c870d0d3e) (w 0x21e2d282d10bea 0x146c287409392d6 0x8740f38e1e812f 0x251c16282730096))) (q (q (w 0x25c24e852b0cfa 0xc54049851b0e0e 0x25e400d896b001a 0x21c32580548127) (w 0x6c4b580931986 0x119c02ac8fb12f2 0x244400683670066 0x9401a801b12d6)) (q (w 0x3c7968be0806b 0xcc0068025006a 0xd60638032804b 0x205c1cf80071329) (w 0x1722043c90b123e 0x215a049c9f10a4a 0x5743b187790306 0x335c6a6881702d6)))) (q (q (q (w 0x21c01a8093040e 0x9401980f915e6 0x312442b40938036 0xd400d80250126) (w 0x2bcc0438035185a 0x6c01980f9004a 0x160c2928162806b 0x21c01a8b610b4a)) (q (w 0xcc07c801b15e6 0x9d40064035804a 0xd4007801b0f5a 0xca01ac00d0066) (w 0x6c01a896b004e 0x3404d8054804f 0x24941cf896b0066 0x9c00d80251222))) (q (q (w 0x6c4b58467006a 0x3c5074025806a 0xcc01a896b004a 0xc22012c01b001a) (w 0x1482013c15d051e 0x6c6254033981a 0x944668035804a 0x1540638e6a80ab)) (q (w 0x93a043c0250036 0xd1c4bb807d01fe 0x146c49482ef1766 0x14542878125018a) (w 0x20d437584fb0a56 0x304c2fa82d112de 0x193454881cd0806 0x15473580f912fa))))) (q (q (q (q (w 0x6c48a80871c96 0x156012898111fe 0xddc01a8ca51199 0x39ac012800d00aa) (w 0x22f200dc0250036 0x2932012c00d01ee 0x162c33b8a1d0b26 0x96012801a806b)) (q (w 0x340d4837b0211 0x1544fa802480ab 0x63c012c00d0036 0x10401287ac80ab) (w 0x6c38b805506f6 0x3400d89f5001a 0x3438b8034804b 0x23d4075890a806b))) (q (q (w 0x2e12020c94f09de 0x1044b3405589de 0x2f5429281268083 0x22940a5838280fb) (w 0x2a8454f8ac50912 0xb4465f8dbd03e2 0x23c446c8b8112a2 0x18942928e9b1032)) (q (w 0x1adc01286eb00fa 0x6c01a80410036 0x10600d800d13ea 0x1f60c7800f0f59) (w 0x82a020c00d0082 0x27d400d40878396 0x1060208093801a 0x243c4838af300a9)))) (q (q (q (w 0x254204bc0411a0a 0x26e57980551752 0x26c4a984ef0491 0x104682809715e6) (w 0x1ad463383e28137 0xffc50e82c917fa 0x3b3c52b859515fe 0x139c29488b30352)) (q (w 0x26c46c852711ae 0x340208719004a 0xb4402a8958804b 0x9447f809712fa) (w 0x1c140204025806a 0x24c00d8025001a 0x344f5801a801b 0x6e3a3800d8082))) (q (q (w 0x962a783790659 0xa2404c83b50385 0x82460d8b570a0e 0x34065403583a6) (w 0x1aac0cc81ba8083 0x84325873d0d0a 0x15638d86390596 0x1134049c5050c11)) (q (w 0x3447e8483048e 0x205c2dc8af2812f 0x1cf4387820d0d0a 0x12ec73e8555144e) (w 0x23a427388ff0b8a 0x23b47a983b08137 0x2e6006880511fa 0x2e46a883cd0131)))))))) (q (q (q (q (q (q (w 0x13bc5f48d2d04c2 0x35b404b809b0ac6 0x201447482a300d6 0x3447f88f711fa) (w 0x178467340979ad6 0x26e2738cff0be2 0x22ec0fc8a850041 0x20c3fe815f0ef6)) (q (w 0x22cc2f9806900d6 0x2d5c01a8529118a 0x861048a2b1836 0x3244294859f1189) (w 0x845158c1b16ae 0x6e04b801b1e7e 0x20c44728eb70191 0x244a010c00d0be6))) (q (q (w 0x31600680b985a2 0x9a44898c910075 0x1a406286e909e6 0x17cc41880f90412) (w 0x344c18975001a 0x110476789328077 0x114c216890d13a6 0x237c30e804b007e)) (q (w 0xfc46840c589ce 0x32440fc8a170846 0x1a408183db0ef6 0x3142f9806b0106) (w 0x28ac60d8b57006a 0xb4448a40c58412 0x994064c6e9018f 0x29ac60d8b570132)))) (q (q (q (w 0x25dc2f988350412 0x6c01d80c50197 0x3244482401b812e 0x28ac2f9806907b6) (w 0x149c4a58b571836 0x25c00d80410312 0x154c38d8f688037 0x12ec2738cff0bd2)) (q (w 0x4a439e810a8077 0x241a062c553012f 0x402066c3db1922 0x1cf425d86f30216) (w 0x36e09d869906b6 0x246c4a98069019a 0x1714001839b1836 0x23c400689571032))) (q (q (w 0x6c5c0895912a2 0x3a6c64883da8037 0x39ac60d8b5700d2 0x17cc292882112da) (w 0x2f6c2928967001a 0x284406640eb8036 0x20644a88c1b168a 0x25640068957129e)) (q (w 0x6e00d80eb11e2 0xf72066c00d1356 0x12c4048807917de 0x17cc350808302f6) (w 0x2c3c3878b790e1a 0x1a4c4bf898312ea 0x1af203cc00d1456 0x2f3c05083870a72))))) (q (q (q (q (w 0x33442cf89730cb6 0x2d5c60d80351922 0x1e414880cb05a2 0x33400683bb1456) (w 0x81c01040358036 0xe64184802d00c6 0x17cc6a58069072a 0x1e43868b0f0e1e)) (q (w 0x1a4c4bf898312ea 0x344d58a2b0412 0x17cc034815e8043 0x24dc4c0897300d6) (w 0x264c09540639836 0x26ac515802100c6 0x6c01a85c5001a 0x2b42d785448043))) (q (q (w 0x90201aca9f08c2 0x86006801b0042 0x6c010800d182d 0x6e006801b0482) (w 0x5ac29c84a915e1 0x18e16180148043 0x182c252825d046d 0x10ec4e24079829e)) (q (w 0xaac30786c10422 0x20ec089409184ba 0x24419280990c02 0x317415c85d90ace) (w 0x2b5432d86f1029e 0xe7c2038b9e8123 0x15dc02f823106ba 0x1d8c3b887970f02)))) (q (q (q (w 0x17d42fc88170042 0x53c32d80790dca 0x32e25f857880bf 0x3360a6814f05e9) (w 0x42fc8b6f02e1 0xad410581fd0016 0xa82000c1d304fe 0x1bb40b5828f0b5a)) (q (w 0x82c5628c9103d2 0x28432881d30002 0xad406087ab0ef6 0x1a6433281030f1e) (w 0x334065400b8cce 0xbaa065c00d1062 0x264075c2bb09b6 0x3441d88310706))) (q (q (w 0xe5c2d6844281ef 0x7041df853f07da 0x4fc0a286e705aa 0x2a8c176860d015e) (w 0x32c07b83511956 0x2be006883b1062 0x5ac05685ad105d 0x1b8c1678c911452)) (q (w 0x74c65f800104fe 0x1dec04c80a11322 0x3043d581030f1e 0x15a467a85671836) (w 0x325c67340018dde 0x20ec07540ad8e36 0x3ae10a893a8197 0xb5c0cb8d9b019d)))))) (q (q (q (q (q (w 0xaa45d582f50786 0xe6a02dc05b039e 0x33411b40cf8b8a 0x3fe0068b3281ef) (w 0xaca080c55702ad 0xa041f287891046 0x2b8c5df87a507ea 0x249c75e82d30682)) (q (w 0xac2084c00d1272 0x268457886c103a6 0x1e3c3e287ab09aa 0x159c08180a10182) (w 0x264c32d8ad519ea 0x4361ac869918ba 0x1b9416780350225 0x32fc13f88070dc6))) (q (q (w 0xd63dd8cf503a6 0x48633085670ddd 0xc22092c3471091 0x5ec01b83dd015e) (w 0x1c3c5568b870c9a 0x20c73f897b0e1a 0x12242f9898300d2 0xde006897513ca)) (q (w 0x20c40928bad0705 0x2e404a40af801a 0x1adc05788310776 0x3adc4f284890c4a) (w 0x3447e88e512ea 0x16c07e8210812b 0xd3c15488911976 0x16e08887df0cd2)))) (q (q (q (w 0x11c425d810b0aa5 0x25449c805b1076 0x13ec35b80af124e 0x20c32588fd0b8a) (w 0x279424485f300d2 0x18944ba88e51d6e 0xb41ee405b801a 0x1c341f5817b04fa)) (q (w 0x28645058a15155a 0x16c4bf85ff0d26 0x27940418069006e 0x171400d84fb1662) (w 0x3adc47288fd1062 0x344ba85f31306 0x139c0c5809a806f 0x25604d8dcb00b7))) (q (q (w 0x16c19589bf0d55 0x364c2c6866f0592 0xc841ea40af8136 0x20fc37889c90e1e) (w 0x8640f781eb1a6e 0x233c6bd8b0f0e1a 0x91c47f88f711f2 0x20041cd88e081fb)) (q (w 0x3f41238ad7197e 0xdc2e2801b09f6 0x25638d809481fb 0x33dc26085e10029) (w 0x1c6c238808519fe 0x364c2ce84768217 0x272c6e080ad15ea 0x2bc3118f190d0a))))) (q (q (q (w 0x6c47b84830e36 0xf3465c8098824b 0x4a6238815a824f 0x304447581250c05) (w 0x49600680fd1356 0x9fc094800b0001 0x237c49081d3015e 0x1adc515800309f6)) (q (w 0x18a000c71b0776 0x1aac36b86d909be 0x1a64238400b8e36 0x6842de83db0bd6) (w 0x10f2031cc1b02d2 0x4ec11b81cd05ce 0x1cf437789d90de2 0x254311800b0c96))) (q (w 0x1a403580630d56 0x13ec38d80010be6 0x660d8a2b0b8a 0x24cc46f802314b9) (w 0x18e64889028047 0x85448b80db0b3e 0x25660d800303a6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4888642614308453236485877077614645),(1,8389091381),(2,1013427027637010588),(3,38387490229204455998603288),(4,1906771832616264273028881444192302),(5,72846488553457669566374046),(6,253),(7,110513872085145),(8,1801456345233416210),(9,53881774465043),(10,13825851550),(11,120959836307546),(12,12212249024489444704328),(13,1736884),(14,878288799226093659),(16,14462819379668024934430),(17,864783495821312053),(18,8670969634719595249754),(19,237713202593519682521300975620),(20,29621818837829559215472668),(21,7181017129),(22,153823914473401448317279931573849976717316),(23,12483084382),(24,14832083052),(25,66463225414109136984164693175081164830),(26,64636287428488286459612130630800154665),(27,123707139096700),(28,905329640121639065),(29,8892344074403931422810),(30,1013427027838410924),(31,8892344063958369771673),(32,13422788693),(33,869297544567799967),(34,1062978718233084015),(36,145140366901257),(38,64382716368401679103885474),(39,13423018121),(40,13423149193),(41,14942425699690299621380),(42,596758131629395814774006079613),(43,103366643761311),(44,10846928737761728200743),(45,5192893617573557370565846296502465),(47,11602063196712532547888646554478093010036716847108),(48,1842014031989407748),(49,864760951738900511),(50,1008912431953911961),(51,4685954936511499026473),(52,69825901379663),(53,8389451853),(57,13691617436),(58,1058457525949923484),(59,69822679785519),(60,267424670710416444194231394308),(61,7951019039184313195844386435612676),(62,123159530971317),(64,222656339492894),(65,8523669551),(66,1013430874988077146),(67,26391030841379),(68,959373385405841557),(69,1067474072261460123),(70,13893107903),(71,193134968582668701063782391838),(72,314474553079723581393514864644),(73,59380205330517),(74,328071252348230441993946465785363296493572),(75,1085496715363180634),(76,1747438439814627332),(77,77380144844449417440862401),(78,14499703851817747701829),(79,128657088340052),(80,1769956437951479812),(81,120960574128226),(82,120960574128231),(83,68726658179163),(84,13020446739),(85,16118593359485345002887323041516453892),(86,72846451614928575923716283),(87,633898146565729623827254091963),(89,2251552987628197916659656348074007),(91,85232664893609171287957532),(92,138546787033139),(93,77380144655278989490167977),(94,64079857656638373778096279),(95,1468226810071801922),(96,1783467236833591300),(97,109963243618356),(98,8892389111500992110682),(99,8456151091),(100,69275809890357),(101,1751970081216880705),(102,51130847756317),(103,8301597841952229203972),(104,873797844385079445),(105,1787965339506991108),(106,117571651902212187045191684),(107,307042983687591145357162283012),(108,129206375243866),(109,72846451614908780149907485),(110,2576143350272859834464892575211570),(113,8892389092256921264297),(114,990861744594051162),(117,7859177735806345715748),(118,1252017190694215698),(119,10182981076687983411221),(120,574468258713343456373684510871),(122,14228324454),(123,1947341606001797778066318687502340),(125,8892344070555909496992),(126,128657961418920),(127,13422788705),(128,8670929084180134600794),(129,1823999633479925764),(130,1805985234970443780),(131,220457316237342),(132,58035302102322950252699688),(133,596758131629449862369192140890),(134,314474553079746103242090151989),(136,224855362748446),(137,213860246470686),(138,98530848909374491195924546),(139,225328059175747842285173432324),(140,8265096213704521506900),(142,4868238856958542370571233413152830),(143,113262651236539),(144,68727060783181),(145,91882494654152391944110112),(146,123707139096628),(147,2576175535806780993717450976886788),(148,123709353951322),(150,72846082535912671397879968),(151,8265096213704521531483),(152,873801142919979098),(153,72846488553451071154380890),(154,129206509404355),(155,999920076978323546),(156,1071986469458518211),(161,752701397239847581429616934941),(164,7121285485099551572116),(168,11953927055112233590850),(169,5192893617573520432031805656752291),(170,76171108344352201986302108),(171,1058466871261904986),(174,217708537167902),(176,1062978718099087530),(178,138554573062270),(179,1400999),(181,215509513912350),(183,8523096095),(185,8670969634719595348058),(190,33854018603831621241389086),(191,8265100722255575720089),(192,1058448727910678691),(194,864794495098929322),(199,15034122392),(200,572010485231657015),(203,10625756950164884652056),(205,990909029500231842),(206,1751936541212688388),(207,574472188128094590635777269913),(209,1787965338231652356),(214,12886425663),(215,959372285894271129),(216,1769950939722170372),(219,144294678707940635749781767465307094605842),(222,463899901496205347),(226,8707921654269074694317),(228,33852800929542432855785502),(235,10773132750418941878306),(236,23576857594774246886965252),(240,94569275629730),(252,10846928735012546469922),(253,10847144907794660253730),(255,815247751231381667),(256,129205166997671),(257,8892344059558712557721),(258,11678310562),(263,328789163828887577),(265,14462819362624118571073),(266,959335444469162020),(271,72844569826326987182211224),(275,72846340749793457857699976),(283,237712598388891330329757057028),(287,314460346836157933512206548996),(288,138554572963924),(291,15704498285),(297,8744716069821694279861),(298,14647156197320001077252),(299,959378883769442473),(301,4686035980413936508932),(310,99517682000020),(315,8707921654269074694314),(317,122059347935322),(321,1765480877078749217),(326,8523595823),(327,1787979085415464964),(328,16913399862),(331,103366643802266),(333,1058448728514576447),(334,1058467972988379226),(336,2576143350272859847990536810676254),(337,69825901027375),(339,269893900516243570783747801092),(347,11216192389155744219176),(348,4686036006804161781764),(351,58829375463459),(355,5719872268765808202900952330764306),(358,901257829432726516781994573860),(359,213861655527428),(366,8781713157804718055596),(368,869297544567791780),(372,1765453939111059511),(382,38387527320874626991898654),(384,2576175533993539838248096891240452),(388,3542202753600092225566),(395,69825901223974),(401,2535568625127206018338608933863461),(402,188186231035255650212670308356),(405,596758434229893701691321483425),(408,1053934680305025064),(409,123708951306390),(420,1468230108203786275),(426,110621398472194730939392031),(437,112162871140533),(444,129206240960602),(450,14228742341),(452,32643801340972504824741916),(454,990909029030469794),(456,1765453939245310007),(461,4612167956369712259076),(464,69825901060143),(470,138554169589830),(472,21104029967046531978330310413061095428),(482,1013431976244887642),(484,14966702170),(485,2576121064631700668614900539932726),(487,954869236425367636),(489,571989591960395800),(493,314474552710730131132458958852),(494,23576414949485369715179550),(496,38386936952984683546034222),(499,5192893616666457114417263889784922),(506,69823350931487),(510,77380144799395826833367193),(514,59380205166659),(520,11953868503918762827842),(525,112163609419970),(528,1008927277105717374),(531,58830784946249),(532,1468216364308684866),(535,405663438806768332667537969678156092948503),(540,69827377897575),(543,237712598388891333078536126468),(546,8301940156211544694937),(548,8456618022),(550,15704498268),(552,237712598388891330330898038788),(557,17115798347196684209490002197612896260),(558,906210194052764332745143205923),(559,6693509638619974900721425469423658),(561,918837140468826260),(565,129206509461594),(567,13422608409),(568,123709890928730),(570,927853687049044059),(571,9445746397715535069340),(574,68727060783189),(575,13503521126143666995231),(578,463904850170945558),(586,842272647731691668),(587,918837140468916378),(591,131949784694838),(594,6577430605),(597,1013427026294808729),(598,869297544567791779),(604,123709890592858),(605,15101321306),(608,123710025097306),(610,138554573062240),(612,14499703851815465615364),(617,752701700098635905929279029288),(620,107213927809189),(628,633898146602654643219580125360),(636,14757800629119163580434),(639,68726725189715),(643,68724644552745),(648,1135035757414064181),(654,274851403513696068247367155716),(655,105557076140070),(664,9298167940975871361115),(665,9298113881829974696000),(668,1765480880501809182),(670,122609170866266),(675,5192893617573557325512256091717806),(677,8855500134099086581850),(679,122060556288090),(680,131957099847791),(681,122060555894874),(682,8302034746646321111130),(683,121510330343514),(685,121510330736730),(687,72846082535912671599206553),(693,117572131562584753649745950),(694,1373639670742876164),(704,27506124898046812728033284),(717,67707705116723724418359449),(719,38388006922677856573292548),(731,990902981246558298),(732,72846562344939210748952666),(733,8892344070555104092313),(735,1058469622255837274),(736,8191345272807799226458),(737,990909029768667298),(740,116560715481151),(742,529518912249085397642042568213570787926020),(743,1071986469458436186),(744,138554572750906),(747,1062978718434410586),(748,68727060832347),(749,64382458077957500022628501),(754,8892344070555909496985),(758,8117526758670178992284),(766,56630956286002),(796,8892393616748611903657),(797,1058450378654703789),(812,123159530963008),(817,69823149367319),(829,1071985916682657955),(832,869297544567824553),(841,138554572243055),(844,68725584076829),(846,131955422748872),(853,132507192090782),(855,138554169606253),(866,138551351017535),(867,13422805017),(869,14228717694),(894,1076465876675813546),(917,14765695045),(926,132507057873052),(935,3186987),(937,105565599555694),(938,3219749),(939,3252501),(944,3186971),(956,3252519),(962,1135039055815106663),(980,3219781),(981,3252549),(982,15034122440),(986,3252551),(989,3187019),(990,116561655889984),(991,101167217483883),(1000,9298239982621823041639),(1002,1085496716369977517),(1006,1468225710895726663),(1016,918840439607877802),(1019,69826371133531),(1020,1062978718233215141),(1025,56826413176181623748255826),(1027,4899495972),(1029,7158151941202637955222),(1033,69826169856062),(1035,69822679760927),(1049,810740298816208948),(1053,69825095802911),(1058,1058449279075852442),(1064,123158188458048),(1065,9298240007917838893258),(1068,1486240109874995269),(1074,15034024088),(1076,1157557611157856458),(1078,11275321414),(1080,69825297080375),(1088,69825498456095),(1090,1071986469458370723),(1102,11476992165),(1118,14228717720),(1218,117111143178393),(1224,68726725025845),(1225,68727060570165),(1226,69826370822199),(1227,102264782725178),(1237,138554572701748),(1241,77380144655277889911382176),(1242,463904850171019305),(1247,77378779596215884910428319),(1252,68726859587658),(1260,7248601124),(1264,1153045213624926367),(1265,69825901322319),(1266,6912770084),(1272,69825498669118),(1277,68725651284027),(1279,954832398624464987),(1280,68727060881444),(1282,8523472958),(1285,69826572509246),(1288,69825901371471),(1290,69826572509222),(1291,6912786470),(1295,131949852074093),(1301,5),(1308,69825297129527),(1309,69826370871351),(1311,1058448727709048926),(1321,102264782528570),(1322,7248633924),(1326,68725651284021),(1327,8389484636),(1333,68726054101069),(1335,817073675336435017756311044138),(1336,34088551882774),(1338,8389484604),(1349,69822948237350),(1350,69826169856070),(1354,130303403532450),(1357,131404995027042),(1359,29140413915156),(1365,60480052191267),(1366,495452590436704297),(1367,129758144315567),(1368,8855491103255029588023),(1369,138554169589859),(1371,69825095778335),(1375,59380540547113),(1376,1080969472209035328),(1381,1080947481976479768),(1384,138554572472344),(1386,8389533788),(1387,1917027),(1390,68723033915421),(1393,69826370871355),(1395,68723839320093),(1397,10403119255),(1400,68727060938832),(1401,12483723315),(1402,1085498367852109997),(1405,123709353795741),(1411,105565599555678),(1413,571990141984759834),(1415,7382818854),(1417,1058449279075770522),(1418,105565599891582),(1419,1080980467190964308),(1421,918840439607877786),(1424,69826169856094),(1425,572015983461146715),(1426,495452590436933699),(1428,68726725288027),(1434,8670888555083097137327),(1436,69825498406943),(1437,69825498374175),(1439,61026586738735),(1442,68725986730013),(1448,8389484612),(1453,128651317190724),(1457,1135039060915511368),(1459,122609439637699),(1461,8892402629444485013660),(1465,959372835851509917),(1468,138546787500102),(1469,34088820334630),(1476,53881573171253),(1477,1067474619869798548),(1487,69822948237334),(1488,463904850439495721),(1495,3680028592285670980589248279334514784429506594),(1497,58829979541554),(1499,30830486434547406045691932),(1502,9445746397716005003417),(1503,69825297129531),(1520,131955624050800),(1524,68725584339004),(1542,1801489334609272867),(1543,29139474259987),(1548,765704306636906655),(1549,8389042221),(1551,8389091373),(1553,68726389317673),(1564,572013781484757033),(1573,15033417753),(1576,13624737989),(1580,91882494649639995888156680),(1581,61026049794056),(1582,69826572410959),(1583,68725651234845),(1584,68725986779165),(1585,1135009369202589759),(1586,1080994766009639021),(1591,8892344059559786389657),(1592,91882494649638896376512520),(1594,4612194984565821554741),(1599,562985691710332969),(1600,68723168157725),(1605,1468216364308684869),(1608,69822679785503),(1610,737844302162181460226912567322),(1618,959372836119945369),(1620,68725651284013),(1621,59930027982901),(1624,68725584134173),(1631,59380205002793),(1632,8389140525),(1634,3557056532),(1636,8892344074954492879025),(1638,1085497268340482223),(1639,14898749463),(1640,69822679760943),(1641,35737685082157),(1643,69826572460111),(1645,869299194237984938),(1657,1062978717293699247),(1658,884741),(1663,9445818456959444811977),(1672,15704358980),(1675,1062978718233223331),(1682,120960574726297),(1685,864793391425962076),(1686,68726725238869),(1687,8389402701),(1688,8389484580),(1690,59927746297901),(1691,7248601156),(1693,572010485097439287),(1698,68726725025851),(1701,69825901109295),(1702,69826572116015),(1704,68725181521949),(1714,131957099847774),(1724,60755311630180695435149465),(1732,8892398120349648781472),(1737,123709890928812),(1746,123151745097767),(1752,56628406009901),(1756,7859177769894965215396),(1760,112163139592379),(1765,8892398125847408255189),(1775,123709353722004),(1790,102265185853589),(1792,105565935427742),(1802,68725986828317),(1815,9298167921732807360636),(1823,72846562344933714600403120),(1825,129758144225455),(1831,138554573144173),(1843,128657089167466),(1845,15034122366),(1848,131957099831356),(1855,1135035757481656431),(1860,1135035760233144444),(1869,15034122294),(1887,14228717670),(1890,131957099847742),(1896,7121258451955640090760),(1911,1135039060378640448),(1913,846777897163530409),(1919,138553498730620),(1936,1053958872312569940),(1940,4169450608248899510313),(1942,959372836052836505),(1943,105561639927871),(1952,14228324478),(1958,116561655840826),(1959,116561655005209),(1970,105563317510208),(1975,69825900961833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2422356 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x36c1a983f50b3d 0x8c04a88d311aa 0x28ac001801b0002 0xd408640019836) (w 0x33411b809918ba 0x196c56a81d30a0e 0x8e60d897311be 0x167c01acc910521)) (q (w 0x306c5158699012b 0x3643f840db801a 0x55c2a78243075e 0x36e06d84710976) (w 0x401180030ba2 0x3f431281251456 0x6c27d85c5006e 0x49c07b410d801a))) (q (q (w 0x74c0868ac114ba 0x10e4041806b11c6 0x6c27d80010046 0x28ac07e86250b8a) (w 0x601b81251836 0x214011c6230015 0x21b207bc4710216 0x2bc638894b086e)) (q (w 0x3dc34c80a10f16 0x306c51583bb0e36 0x279428380031252 0x28044c08abf0c96) (w 0x3ac4bb88e703a6 0x6c00088e703a6 0x609280fd006e 0x244c1688aab04a9)))) (q (q (q (w 0xde0bd815d0612 0x20c473f870d0e1e 0x344ba898300d2 0x3de6d8866881d7) (w 0x1c6c04d8dcb0c71 0x1ba420280d281fb 0x5743ef828f0cd2 0x25d42f988310222)) (q (w 0x42e00681d5039a 0x4360068c911225 0x2e2405b84810c11 0x17420584a50dd2) (w 0x5740858767051e 0x20c40e6810d020e 0x1adc31289750be6 0x34c07b410b801a))) (q (q (w 0x20c4088815d0fbe 0x201c244810d001a 0x20c08589d90c1a 0x18944ba85f300d2) (w 0x2524094800d0d6e 0x1c3207bc00d01fa 0x25fc3498a0b006e 0x3ac034883101ee)) (q (w 0x25d42f989830106 0x35a01bc00d0b8a 0xbb44ec860d0296 0xb540e68cc519a6) (w 0x35e00685f31062 0xa3c05cc0b90dd1 0x23f4418883b02ba 0x24e42f980690106))))) (q (q (q (q (w 0x31408440f7801a 0x35c07b84710976 0x24e431288fd0d6e 0x23c01640c5801a) (w 0x2854386817b072a 0x3144bf86931416 0x1a407580371272 0x81c2e2801b0106)) (q (w 0x260c47e88310002 0xb600689750be6 0x12ec5de8cff026d 0xb344ec403788e2) (w 0x1ba46d8828f039a 0x4440ae87df01a6 0x23e00685f31062 0x209447b80cf12e1))) (q (q (w 0x316016801b09f6 0x1bbc052c5590149 0xb4123801b018a 0xff42f28dc0818b) (w 0x2b46c440cf8e36 0x1cf42c881a706ca 0x231402a846e81af 0x6c0018921019e)) (q (w 0x25dc47b80c50002 0x8fc55b40eb805a 0x17cc034806b07b6 0xd3465840f7983e) (w 0x974305410981ee 0x30a085c6670de2 0x42402a88eb019e 0x31bc52989188187)))) (q (q (q (w 0x151c2728b34821b 0xe2c08680d71c7e 0x5a42d786ab0e22 0x424061869907b6) (w 0x1a402a82cb0e36 0x28ac01b85f30216 0x438d802d0036 0x1b1a02ac0eb018a)) (q (w 0x24a406788cd01fa 0x4016801b0006 0x15602a88ff018a 0x46c10984590a89) (w 0x34c2d6870d08fe 0xe5c3748bb705ae 0x73412d828f07ea 0x32ac53a8003042a))) (q (q (w 0x1f9406080a106a6 0x1a64082876700a6 0x306c41289910cca 0x23dc49986b70036) (w 0x4ec35585b880a7 0x15640298237010a 0x24844b8864b0cca 0x29d460d899114ba)) (q (w 0x171400d84fb0006 0x23dc4998353104a 0x14e02a802d12ee 0x23b434c806307b5) (w 0x20c035810b024e 0x1bca031c5f300d2 0x2041ab878f0286 0x17cc03480830b3e)))))) (q (q (q (q (q (w 0x2b9c2b681228187 0x42c061816f0732 0x30e041806b0be6 0x1304388829b0029) (w 0x21404b85530b46 0xc1cd8917126a 0x18c23880c311da 0x1adc10385c509f6)) (q (w 0x73414780c880c7 0x42c34c80c1042a 0x3164c886650be6 0x31411b8c811229) (w 0x24ec4c88a5d0cca 0x28ac085806311fe 0x13ec02a80530be6 0xb400085c50036))) (q (q (w 0x1af401a853880a7 0x40c050878f056e 0x306c51582070242 0x1bc40a789771326) (w 0x344b98ad50cb6 0x47c33d80a8806b 0x1e241bc846b059e 0x1b0434282b710a6)) (q (w 0x1e421f847b15e2 0x1bc40a78035046e 0x264c32d8ad51582 0x81c4b9897712e2) (w 0xe6c00185d11836 0x3427d85c51456 0x10e406d8978806b 0x28ac1cd80030ba2)))) (q (q (q (w 0x3401a84fb0b8a 0x53c2c0845080ab 0x280437884a5039a 0x306c32d8ad518ea) (w 0x15456040638be6 0xd403189810186 0xb402989ab1456 0x6c27d8001040e)) (q (w 0x2e2000c00d0b8a 0xb600689750be6 0x10ba01ac4f5011d 0x2e7c40989f103ea) (w 0x1e1c4898c631516 0x2ce408380810ece 0x17cc034896d124e 0xb43738db10106))) (q (q (w 0x244a029c00d12ea 0x25b459180351676 0x3404185f300d2 0xeb41f98a6e806b) (w 0x344c1897b1cfe 0x18e29680ee80ab 0x19a402e835f05de 0x41c3cd87591b62)) (q (w 0x1b9c40b81110fbe 0x1762f980690106 0x90c1bc83c904f5 0xe2c58983390152) (w 0x2d41778a71067e 0x34dc1f784f90162 0x154312809700ba 0x30343e08787045e))))) (q (q (q (q (w 0x205c08381110102 0x14c18f80351226 0x20c01686e71b62 0x25b44c185f300d2) (w 0x6c27d88fd12ea 0x341dd86b70002 0x15741aa82a0806b 0x2432029c5a5014e)) (q (w 0x90c1e4405585a2 0x2a41bc864904f6 0x1763868a3f0d0a 0x2edc03bc0771219) (w 0x25c1aa805d0b52 0x1ba456b85f5059e 0x2643f0805300aa 0x2d1460d89210142))) (q (q (w 0x209435b80031a5e 0x14e00088f712ce 0x1563738063153d 0x1a9c257847f058d) (w 0x29c27b855d051a 0x3b202ec5a50fee 0xea418580b50a5a 0x1d6c373807b05fa)) (q (w 0x1d5c02a81fb0f3e 0x17460687770182 0x2843f080990ec2 0x34bc5a281050006) (w 0xc8a02acc1b104a 0x2d44698845f080a 0x8bc02a83550ca2 0x30343dd874f0dc6)))) (q (q (q (w 0x1f8404c876100ba 0x2d1408280030142 0x1dc60d88251a5e 0x23dc4b383bb0d6e) (w 0x14c00d84fb0002 0x23a2029c03512ee 0x42c47a859f1676 0x9ea02ac8ff0be6)) (q (w 0xa5c08f83c908d6 0x200c02ec097066e 0x23ac22686f3067e 0xd402a8c610ae2) (w 0x23d447f80531456 0x14ac00c40638002 0x13d42a085d508c2 0x13e200cc5710b4a))) (q (q (w 0x7c418583f3016a 0x23a437388cf1066 0x18341f7815080ef 0x1ea4606820703ae) (w 0x5ac08380770eaa 0x51c00c88e9102e 0x15c452f86f30282 0x20c03186e700aa)) (q (w 0x23fc47a806b00d2 0x28ac35b801b09f6 0x14c2f980010216 0xb444854055806a) (w 0x303c1f7819c80c7 0x1de0e981bd13ca 0x2b742cf8c911215 0x18e2f9810b00c6))))))) (q (q (q (q (q (q (w 0xcc203dc55d0795 0x4ca040c247197e 0x2c6c047c55b0cda 0x2bcc04080b1812e) (w 0x20600d87110716 0x34dc12380b115e5 0x16450b84251916 0x34c03d8081040e)) (q (w 0x1ed43bc83bb0dd2 0x2cec388838b0182 0x18c5a2859f0b56 0xc03580690106) (w 0x451585f30216 0x1dc07740598036 0x150203bc6e7153e 0x1ee27a855d08c2))) (q (q (w 0x7e450b83f3017d 0x16403b807b181a 0x1c44590823302ea 0x1de43da87870f82) (w 0x2642d58b3b0eae 0x3040818061020a 0x20c0318b450b3e 0x6c27d806b00d2)) (q (w 0x17cc0858a2b0002 0x155c2db40598006 0x1734054873d06f2 0xfcc214828f033a) (w 0x1aa433d86151556 0x1adc0b4807f0d56 0x18e31287b50be6 0xc1c0fa828f0161)))) (q (q (q (w 0x18e1dd80630756 0x2d43548b250345 0xc1c53884a303ea 0x2454031838b023e) (w 0x1ba449486b70c4a 0x109c5d740638be6 0x2ca41f78411039a 0x1abc4be8b5b0c16)) (q (w 0x26400184fb00c6 0x1e8c3c380c10f56 0x1843e081030fca 0x1ba40858b451a5e) (w 0x1122030c00d0be6 0x2454031cb3f03ee 0x25bc51580c700c2 0xd4029805500b2))) (q (q (w 0x240a01ac0010036 0x42c2cf8c911102 0xe6412d40538be6 0x42c2cf80531262) (w 0x74c06640538be6 0xd6c49886f30186 0x14e35b8053168a 0x244a02ac00d0171)) (q (w 0x2cc5384059801a 0x1b9c02c83950e1e 0x14b42f9806900aa 0x14c4b689391102) (w 0x38542cf4053801a 0x23d4476810b1102 0x342f9805311fa 0xcf41c580aa80a7))))) (q (q (q (q (w 0x24a41a98243122a 0xf2400689830006 0x15642ae80970aa6 0x34bc52e85111252) (w 0x25bc49d8003168a 0x28ac029898311fe 0xd4000801b09f6 0x6444864053801a)) (q (w 0x24cc1a989670de6 0x23dc4bb800d12ea 0xd6000803500a6 0x131460d8b450129) (w 0x14e00681651456 0x81c016839f0065 0x185c3878e2f0ba2 0x1c342d581070fee))) (q (q (w 0x13ec4d580530f0a 0x1a404184c50036 0x401a81650be6 0x134c3ee401b801a) (w 0xf741688aad0dd2 0x1e243dc801b063e 0x2de42d581130222 0x1e144bf870d0e1e)) (q (w 0x26ac26283bb00a6 0x59404185f300d2 0x6e0068001006a 0x1f4460d8b4507b5) (w 0x1a400d8eef1102 0x26ac26281650be6 0x3401a80011456 0x2edc648890c8037)))) (q (q (q (w 0x3944b8815704f2 0x176466b85d10ab2 0xc60d8b4515aa 0x6c4ba89731a5e) (w 0xd40b284c51356 0xda000c00d0002 0x199c26440038e36 0xb600689268037)) (q (w 0x2522019c00d11c9 0x344c14035801a 0x14e006896c806f 0x25fa02ac00d12e9) (w 0x344ab4061801a 0x1ee00688ca80ef 0x1c8203fc00d1271 0x344bd4081801a))) (q (q (w 0x2a6006871e812b 0x318a055c00d1061 0x3472740b1801a 0x2e60068e888167) (w 0x131205fc00d1cfd 0x3412040c5801a 0x3260068290818f 0x14ca066c00d1565)) (q (w 0x345b140cf801a 0x36e00686c481a7 0x1a4a072c00d15a1 0x340b240eb801a) (w 0x3be006815481db 0x174207ec00d1dfd 0x34298410d801a 0x4462ab8072801b)))))) (q (q (q (q (q (w 0x46e46c806712a5 0x68438d84e713c1 0x17ac66489be8247 0x16f40d0871b01f6) (w 0x4962ae894e81f7 0x4a66308b390b3d 0x4ae04285bf0029 0x4ce095823d0971)) (q (w 0x48662e812103b1 0x170209bc3a3156d 0x4f625d84b9053a 0x18ea09fc74f1929) (w 0x45c09f414386c6 0x45e2b385690132 0x30a09fc2e50001 0x248440689290d6e))) (q (q (w 0x3dc4b74145821a 0x15742b489671042 0x42c09440f78de6 0x1efc4b8897d12d2) (w 0xf2414e414d8002 0x3643fc41518ab6 0x418782f904ae 0x169400c83b082ab)) (q (w 0x51c0a0873d02aa 0x1bcc2268a5f067e 0x2cec1ed813b0ae2 0x17cc697810b00d2) (w 0x2404494891f0d6e 0x43448b8921101a 0x205c4854019827e 0x51e60f81290b3e)))) (q (q (q (w 0x5365158ad70299 0x54400b808b155d 0x95c038855b01b2 0x22e000830f029a) (w 0xb642ac8c5f028d 0x214440889031a4a 0x51e00089331276 0x4244b385a5005d)) (q (w 0xa3c3f2845c829b 0x18c37480c10206 0xb6435b8d2f014e 0x2454076896f0be6) (w 0xd2c1a6814d12ee 0x51c0458a2b01ee 0xa0c21040198032 0xefc69a848b0142))) (q (q (w 0x15645158d45077a 0xeec0d689fb15ce 0x640a280010686 0x14b40034019840e) (w 0x164058870f1672 0x1e016803700a6 0xd5c48b8ca5132d 0xf6c2b886f3067e)) (q (w 0x247c6118b3b1422 0x2484480892911a6 0x242a045c0011456 0x307c09488dd1872) (w 0x33442d481d8814f 0x34bc6308b3905b2 0x29c4b3890d005e 0xba2053ca2b183e))))) (q (q (q (q (w 0x2ab44da80a10966 0xb646978c611846 0x25bc473886d0be6 0x22c0538977122a) (w 0x6600380191456 0x4340a28003122d 0xec56040038032 0xf1414e8c5104ae)) (q (w 0x11c42878d250976 0x91c688408b8002 0x12d41408308814f 0xfd4571838f077a) (w 0x29c0458343177e 0x11c428784030b8a 0x260401d8c508117 0x25dc69b865b078a))) (q (q (w 0x100c69284bb0116 0xc00084710a1e 0x2c3a001c2070032 0x31440f38167008a) (w 0x91c0e38639043e 0x100c69b860d0c96 0x4165830f0be6 0x192c195812c808b)) (q (w 0x364c377844d06e6 0xb2c022850f0ab2 0x30c48b80458b76 0x248440689290d6e) (w 0x22e0008207021a 0x168c23b83731de5 0xbc4b9830f0e36 0x3060008afb1266)))) (q (q (q (w 0xe7c1a18a7501b9 0x42448680c105b2 0x6404580030572 0x11400040c19456) (w 0x2b5432d80a4808b 0x27ec6988116814b 0x24ec22d81f50686 0x260402281ad0a3e)) (q (w 0x17cc2fe810b014a 0x3044bb891505b2 0x6404580031456 0x4244994003827e) (w 0x364c2f640459022 0x22e00081df03b6 0x205c37481f5004d 0x16416c88711516))) (q (q (w 0x2ac2e283a100d2 0x15401b85f3005a 0x188a001c0190006 0x1cf4355800b00b6) (w 0x234c38d80671246 0xeec57d810d1242 0x308c093400b8002 0x245c03580278106)) (q (w 0x16e515892111a6 0x37f40ee823b1831 0x31442a9803d0336 0x100c05383c5053a) (w 0x11c425d85130a1e 0x83c48c40678002 0x5a409188b90392 0x20c4f181f11846)))))))) (q (q (q (q (q (q (q (w 0x2c48086b70b76 0xeec086892111a6 0x6c2005c00100ce 0x7a4074816b1766) (w 0x2e7c2d68cd102fa 0xf4c16c89951516 0x42446f890d005e 0x19c00582b9026e)) (q (w 0x2e0018a2b0032 0x66c07781dd1b71 0xf1414e8c51007a 0x11c42878403014e) (w 0x1a1458385a315f6 0x2c2a017c0010ea6 0x243469583430a6e 0xbc02d8109008a))) (q (q (w 0x28ac00c800b160e 0x21c0d1400b8006 0xfcc05a81c902ba 0x2ab4374839d0966) (w 0x308c4da80630616 0xeec16c85f303e2 0x24a4473886d014a 0x2c4bb8b15122a)) (q (w 0x2e82005c0031456 0xdc01980590162 0xc0058055005a 0x31429280c68007) (w 0x6629280768017 0x13fc06a402f80a6 0xd3422884090132 0x42c37786f11a6e)))) (q (q (q (w 0x1aac36e403d8be6 0xf2022c64b048e 0x17cc53586ef0ac6 0xfd428e83bc80b7) (w 0x15cc60f8bbf15c6 0x18e1a189fb15ce 0x205c184406792a2 0x4001807c810f)) (q (w 0x14a400788b880fb 0x296000891b1e9a 0x17bc02283d707cd 0x1c6c27381230136) (w 0x29e00084bb048e 0x6a418883e70bd5 0x2c600084bb0e36 0xf82052c0030149))) (q (q (w 0x2d648385c905b2 0x29e05380b11179 0x1ac084803d048e 0x32201ec5c51456) (w 0x2d401e811d073e 0x20c03480a50212 0xc2f984391456 0x21a01ec07d0b8a)) (q (w 0x2312034ccd1140a 0x254475f8529001e 0xf6001803d0002 0x260437484ef014d) (w 0x16c16c82470cb6 0x20d449489150be6 0xc01e897712b2 0x21c201ec07d0b8a))))) (q (q (q (q (w 0x16e1cf82d900d2 0x171416c86e909de 0x1c03b80590be6 0xc02a802d006e) (w 0x2b9c331859e800f 0x24040a28c23090a 0x6b4490880d122e 0x16c0318902805b)) (q (w 0x20c0848129016a 0x6b40018a2b183e 0x16e003803d005a 0x16c41280671265) (w 0xf40d68003005a 0x6dc5bd402d800e 0x42c53a83270652 0xb645f48ae70026))) (q (q (w 0x24ec48a85f30686 0xb44bb89591252 0x1c01e81ad0006 0x1e0cd80008007) (w 0x3b42016c0d1021d 0xc9201ec0010352 0x14a02dc13f0216 0x6201ac0350a56)) (q (w 0x1da00cc05302fe 0x353402f40638a52 0x19e2b1812480bf 0x2034c65b19e9) (w 0x6bc000406b801e 0x20e7b2892c80fb 0x401f861d033d 0x29612b8000810f)))) (q (q (q (w 0x252a053c529018d 0x2d629380b181a6 0x176000836100b9 0xd8401c855f0f59) (w 0x40018f2d0622 0x26cc07982028183 0x1eb40d4871b007a 0x40018f2d06c2)) (q (w 0xf6060806b00a2 0x3cb41e78039016a 0xa01cc0010006 0x17a028c00100ca) (w 0x2b5432d86f1027e 0x20644ac8955120e 0xf400780b480bf 0x1a441640658002))) (q (q (w 0x1714032805e80d3 0xc0288f2d0776 0x2562028c001007a 0x4fc40c88d90122) (w 0x3c0288be108fa 0xf401c80031e5a 0x3c02040398002 0xc796803900ee)) (q (w 0x30c4a8400f8002 0x81c49688190073 0xf6000800f0b36 0x149441080c312cd) (w 0x175a028c6b70cb2 0x914589836b0cda 0x1adc028803c80bf 0x4007859b040e)))))) (q (q (q (q (q (w 0x4007859b1cd6 0x196007807c807b 0x17e000809700bd 0xf601e80650f59) (w 0x125a032c4bb0a9d 0x5e00b812b01b2 0x1ae67a809f00f1 0xfc02a84231519)) (q (w 0x12ac0434079806e 0x30a043c001007a 0x3c3de8ebf1456 0x425582070d6e) (w 0xf425580870d96 0x400c803d8002 0x6601e805301fe 0x127468b80f10059))) (q (q (w 0x1cc1fd8095070a 0xfc03c822708a6 0x12c30e84e7088a 0x64255803d0626) (w 0x1dc02080010006 0x401e80190956 0x77409884948033 0x156c20a807308c6)) (q (w 0x37c69285150aae 0x3dbc180402d8002 0x253c4a88c231a5e 0xf6a01eca2b11b2) (w 0x36944b3830d02f2 0xf4028852518fe 0xe5451c8ae7140a 0xb451586591d36)))) (q (q (q (w 0xf600780190006 0x1b40ac8b1303c1 0x11341b5800d08c6 0x144c4c285590832) (w 0xc01fc00101be 0x1461ab859e8097 0x14942d7865912ce 0x9845158119025e)) (q (w 0x19c00786ef0de6 0xf600c803d0096 0xf4735803f0059 0x13a201ec0190006) (w 0x7c54a826d0c46 0x156c20d846300e6 0xc28985150aae 0x3c04080df0002))) (q (q (w 0x1eb40008019007a 0x1b426c401f807a 0x126c00684630836 0x37c0018513130a) (w 0x7c00c803d0002 0x3c8200fc03d0f5a 0xf61238ad70126 0xf400bc097002d)) (q (w 0xcea01ec0010ab2 0xcfc04b82970266 0xf401fc6f3089a 0xf6001802d0006) (w 0x28407383910909 0x112453585230966 0x7c42f98c230846 0x354425d897710da))))) (q (q (q (q (w 0x239c49d8959122a 0x64007803d106a 0xf6001802d003e 0xa200bc0170001) (w 0x13fc2fa802b057e 0xa6123897d16b6 0x206446c802712a1 0xae2b180cf0ace)) (q (w 0x11d2025c83b0b3d 0xcec04687d5003a 0x8f419a818500ae 0x16442c6844d06d2) (w 0xc28985591b26 0xf400f80df0002 0x5aa00ec001001e 0x16bc2858543013a))) (q (q (w 0x278c1d8814b0282 0x240c19284ef0546 0xc18f892d1266 0x1c3a02bc13f04c2) (w 0x237c17e804918b6 0x6c2cf87391e5e 0x199402b883b06ae 0x3c379826101f2)) (q (w 0x1bbc1238a2b0c4a 0x1adc024c00f0056 0xfc405b4057886a 0x17cc3b381150dd2) (w 0x25dc43681050f66 0x1bbc6a886650036 0x256427785631952 0x7402b88351276)))) (q (q (q (w 0xc18f8435007a 0x71200dc019001e 0x364c22683691716 0x37c69280010ab2) (w 0x4007801f0006 0x399c2828a54803b 0x91c2e286f100d6 0xfc0018559002e)) (q (w 0x65c2b540178006 0xe5451c876d0e1e 0x330441d81050132 0x33c2b38819120e) (w 0x3c07c85630ad2 0x3afc41d8050807b 0x984515800f0f7a 0x5c01e86f30dde))) (q (q (w 0x7400d801f0b8a 0x5e00d801d0d96 0xdc02980db13e1 0xc016800f002e) (w 0x377c57a80b88037 0x6c06d870f0d0a 0x5c00c80370006 0xd400080df001e)) (q (w 0x334306401b802e 0x100c23181c715ea 0x1a144c28ddf0b1a 0x6c06d870f0a26) (w 0x5c01b800301be 0xbc00dc001001e 0x39c405401d802e 0x17c39e80970b9e))))))) (q (q (q (q (q (q (w 0xc02a80b9090a 0x155400080590066 0x168c387868509ce 0x4c008401f8e22) (w 0x352c2f98485020e 0x281400f883b00aa 0x3e400e80db00b2 0x64019803700fe)) (q (w 0x5c00d8077001e 0x5c00d80770082 0x37c01885128023 0xc4c00040138002) (w 0x661878000802f 0x200dc1df0001 0xbdc000401d83ba 0xb61b08000803f))) (q (q (w 0x2017c3690001 0xbe4000403585f6 0xfe06f8000807b 0x2020c0e10001) (w 0xdac000405196e6 0x17e09f82a680af 0x2035cdb90001 0x38c000406d88c6)) (q (w 0x1e609f832480ef 0x2040c4450001 0x2f4000408784a6 0x2463408000811b) (w 0x2049cafb0001 0x224000409581a2 0x10e02180008113 0x204ec2e10001)))) (q (q (q (w 0x336c000404d809a 0x2d62568000813f 0x205bc1490001 0x2ec00040bd871a) (w 0x3062e180008177 0x2066c1ff0001 0x4fc1c440018bb6 0x1b444e8276819f)) (q (w 0x126c32580b300ae 0x1f428985150026 0x3c0088003007e 0x4c008800a8027) (w 0x8f401782768017 0xfe32580b3027a 0x1b600b801b1af1 0x76012801d0301))) (q (q (w 0x74558802911cd 0xcd4700829300da 0x15c0398015046a 0x69434e848d096e) (w 0x19404285eb0bce 0x12ec00185590aea 0x4c063800f0152 0x1bbc008800b0192)) (q (w 0x3c008800b007e 0x6c03a401d8006 0xd401e8c65012a 0x5e00b80b30102) (w 0x2f8400dcd4d0241 0x1c3c3428885002e 0xcfc13080691076 0x2b041ca8ae70de6))))) (q (q (q (q (w 0x2cc325800b001e 0x31c2b180c90006 0x287c00e80130022 0x196c5f0400b8022) (w 0xd5c00d40178022 0x1a456080491076 0x98450f8011001e 0x10d4005849f0de6)) (q (w 0x4c58b8563002e 0x31a005c011003a 0x4c00580111a5a 0x282c02a400b803a) (w 0x4e030803701b6 0x2e005800f0022 0x15c03982970201 0xc03b808f012e))) (q (q (w 0x5cc20b8b66801f 0x156c000854b19e6 0x2d40528091016e 0x24da008c02d0032) (w 0x287c008882d0186 0x81c001800f12e6 0x892007c2470c96 0x47c02780bb10d2)) (q (w 0x10041028135085a 0x4666841708d2 0xb2c05a80a5016e 0x1dc005802d0032) (w 0xe9c38840018006 0x2a6c20040118b5e 0x22420b84690272 0x377c0018277048a)))) (q (q (q (w 0xcfc2968931002f 0x4ec2b480730de6 0x199c2f9801107b6 0x24ec45d890313c6) (w 0x6e123864b0016 0x1cc0208ddf1895 0x345a00ec00b119a 0x14060850f18a2)) (q (w 0x192c2ac855d12de 0x25ba014c06f048e 0x1bcc19f852d002e 0x23342f9801d0052) (w 0x81c005801b0186 0xc12380770c96 0x221416e80bc802f 0x1c3c4b386851b26))) (q (q (w 0x24344bb83951a76 0x192c00080171266 0x91c0018077001e 0x22c4b5400f9456) (w 0x14b400c809d00a2 0x81c00180c3126e 0x287c416800b1192 0x3e32d800f12e6)) (q (w 0x6052866d0001 0x28a00bc72b019d 0x2b5c00cc6ef0ab2 0x2d406080a48037) (w 0x33429e8024803b 0xa5c12186fd0c92 0xcfc2ac800302ae 0x159c00b40258de2)))))) (q (q (q (q (q (w 0x740a78207004a 0x3c37785590de2 0x3e007801b0006 0x5e0c786391179) (w 0x14a400b8acb1199 0x3c1e7800b0c96 0x90c04f40178006 0xc40ab401b875e)) (q (w 0x5c69680030036 0x5e001800f079e 0x15cc515805b0de1 0xc18f86ef0aea) (w 0xf3c00b8ad7048e 0x5e1dd8003001e 0x76496803912b1 0x14a446680c31189))) (q (q (w 0x28ac00e800b0106 0x5c00782070d6e 0x5c05380e4802f 0x582007c00f0016) (w 0x3040038073047a 0x91402186aa800f 0x10439e800716d6 0x5e001850f0a26)) (q (w 0x13200ec71b015d 0x1c4248849b1a2e 0x2c0018865001a 0x3ec00e8022801b) (w 0x199409d805e803b 0x1bcc325801d001a 0xc7c00b85590dde 0x1740078a2b0776)))) (q (q (q (w 0x35c00e400d8006 0x55c11e8110802f 0x25c02b82970676 0x2274035401d811e) (w 0x192c19f8cf3030a 0x3c00186ef0de6 0x2374013896e8047 0x15742b3893112ce)) (q (w 0x340078a2b0046 0x612012c003003a 0x6041228ccd003e 0x1564289850f000e) (w 0x24c39e82010046 0x34001800f004a 0x1c6c04d8f4e801b 0x15642b18067117e))) (q (q (w 0x7e001805d0016 0x22f2011c00b031d 0x232012c00d0016 0x17bc0a9833307ae) (w 0x139c3558015008a 0x2c37780250246 0x2b438d801f0036 0xb4007800d0046)) (q (w 0x340c740158006 0xbc422401b8016 0xc04b801b027a 0x7e01589fe8037) (w 0x3d02011c00b01e9 0x20c1ab80230096 0x1bcc37782611456 0x7e007800b003e))))) (q (q (q (q (w 0x3600680150036 0x47c19d8aeb0665 0x24c0028143047a 0x14b429780c50162) (w 0xc016800b01ca 0x21c7214015801a 0x8f418e8185066a 0x24c0028071005e)) (q (w 0x14b429780c50162 0x5400580e50006 0x394053800d001e 0x62002c00b001a) (w 0x360028ad7048e 0x63c45e80310075 0x46c4a840158016 0x66001831f12b2))) (q (q (w 0x14123800d0029 0x12c0658970802b 0xeec69680188037 0x14123800f003e) (w 0x25f2006c00d002a 0x239c4bb89811e52 0x27240108978802b 0x6c42c8399072e)) (q (w 0x542a88d651d8a 0x28403c80990f76 0x28ac0858609094a 0x3473886ef029e) (w 0xc7c002824715ae 0x302002c00f0006 0x3605a80a50b1a 0x22007c01d0005)))) (q (q (q (w 0x27c41a48429051e 0x316402980470b4a 0x44c3da8789002e 0x285c18b801102ba) (w 0x1ec055831f0546 0xeec00780370d6e 0xc02c81f10016 0x14000803300aa)) (q (w 0x2600580fc8003 0x1cf43428885000d 0x36c28780930e1e 0xc03b8d93006e) (w 0x333c50b40078012 0x28e40f884850b46 0x1fc01b805901b6 0x15400080070066))) (q (q (w 0x140044001800a 0x2e40068002800f 0x140008037000e 0x2fc51d80588013) (w 0x24002807f006e 0x2ab402c40018002 0x3ac003800d0066 0x1542f980010006)) (w 0x140008013000a 0x2c002807b00c6 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h50 h52 h58 h59 h60 h61 h64 h107 h114 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2422356 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3905,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z948 u91 91) u115 115),(R (R Z1687 u105 105) u113 113),(R u57 Z2505 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3984,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1120 7),(R u6 Z1915 6),(R Z2804 u114 114)⟩,⟨⟨Z554,(R Z4063 u91 91),Z554,Z554⟩,(R Z1321 u122 122),Z2124,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z721 71),(R Z4164 u127 127),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1528,Z2359,Z3519⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3923,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1000,(R Z1745 u114 114),(R (R (R Z2695 u114 114) u115 115) u124 124)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4004 u115 115),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1158,Z1952,Z2821⟩,⟨⟨Z609,(R Z4084 u115 115),Z609,Z609⟩,Z1430,(R u123 (R u107 Z2216 107) 123),(R (R Z3313 u124 124) u127 127)⟩,⟨Z775,Z1549,Z2381,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3944,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1043,Z1831,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u65 Z405 65),Z4023,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1196,(R u71 Z2000 71),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u6 Z641 6),Z4105,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1482,(R (R Z2300 u61 61) u173 173),Z3375⟩,⟨(R u65 Z824 65),(R (R (R Z1612 u28 28) u64 64) u160 160),(R u107 Z2421 107),Z3670⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3964,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1077 6),(R Z1875 u5 5),Z2767⟩,⟨⟨Z466,Z4043,Z466,Z466⟩,(R u57 Z1235 57),Z2048,Z2911⟩,⟨⟨(R u70 Z676 70),Z4136,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1508,Z2334,Z3441⟩,⟨(R Z894 u114 114),Z1636,Z2471,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3909 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,Z952,(R u50 Z1701 50),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z308 71),Z3988,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1127 7),(R u6 Z1924 6),Z2808⟩,⟨⟨Z574,(R Z4068 u91 91),Z574,Z574⟩,(R (R (R Z1345 u28 28) u59 59) u155 155),Z2135,(R Z3210 u122 122)⟩,⟨(R u71 Z729 71),Z1533,Z2363,Z3545⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3929,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1004,(R Z1768 u43 43),Z2706⟩,⟨⟨Z368,Z4008,Z368,Z368⟩,Z1174,(R u7 Z1968 7),Z2830⟩,⟨⟨Z616,(R Z4089 u127 127),Z616,Z616⟩,(R (R Z1451 u61 61) u157 157),(R u60 (R u44 Z2239 44) 60),Z3319⟩,⟨Z784,Z1555,Z2390,Z3633⟩⟩,⟨⟨⟨Z163,Z3948,Z163,Z163⟩,(R Z1053 u69 69),(R Z1846 u108 108),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z431,Z4028,Z431,Z431⟩,Z1204,Z2005,Z2896⟩,⟨⟨(R u6 Z648 6),Z4111,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1488,Z2306,Z3382⟩,⟨Z847,Z1619,Z2437,Z3703⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3970,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1093 70),Z1884,Z2777⟩,⟨⟨Z477,(R Z4048 u91 91),Z477,Z477⟩,Z1277,Z2059,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z686,Z4142,Z686,Z686⟩,Z1512,Z2339,Z3469⟩,⟨Z900,Z1640,(R Z2483 u108 108),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3913,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z977 u28 28) u52 52) u148 148),Z1715,Z2607⟩,⟨⟨(R u71 Z312 71),Z3992,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1142 71),(R u70 Z1940 70),Z2812⟩,⟨⟨(R Z578 u108 108),(R Z4073 u91 91),(R Z578 u108 108),(R Z578 u108 108)⟩,Z1413,(R (R Z2165 u105 105) u108 108),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z749,Z1539,Z2368,Z3553⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3935,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1027 u5 5),(R u107 Z1783 107),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u1 Z377 1),(R Z4014 u127 127),(R u1 Z377 1),(R u1 Z377 1)⟩,Z1184,(R u7 Z1976 7),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z625,Z4094,Z625,Z625⟩,Z1462,Z2276,Z3325⟩,⟨Z792,Z1563,(R Z2404 u43 43),Z3642⟩⟩,⟨⟨⟨Z190,Z3952,Z190,Z190⟩,(R u6 Z1063 6),(R Z1850 u108 108),(R u50 Z2758 50)⟩,⟨⟨Z450,(R Z4033 u91 91),Z450,Z450⟩,(R u57 Z1220 57),Z2025,Z2902⟩,⟨⟨(R Z656 u142 142),(R Z4117 u115 115),(R Z656 u142 142),(R Z656 u142 142)⟩,Z1493,(R Z2324 u105 105),Z3388⟩,⟨(R u50 Z858 50),Z1627,Z2444,Z3752⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3976,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),Z1892,Z2787⟩,⟨⟨(R u107 Z504 107),Z4052,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),(R u57 Z2072 57),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u7 Z695 7),(R Z4153 u115 115),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1517,Z2345,Z3489⟩,⟨Z907,(R u1 Z1653 1),(R Z2487 u108 108),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3917,(R u65 Z27 65),(R u65 Z27 65)⟩,Z992,Z1730,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3998,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1152 71),(R u70 Z1947 70),Z2817⟩,⟨⟨Z599,Z4078,Z599,Z599⟩,(R (R Z1424 u91 91) u124 124),(R (R Z2169 u108 108) u122 122),Z3306⟩,⟨Z768,Z1544,Z2374,Z3601⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3939,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1035,(R u44 Z1804 44),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u1 Z386 1),Z4018,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1190,(R u71 Z1993 71),Z2863⟩,⟨⟨(R Z631 u69 69),Z4100,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1478 u125 125),Z2283,Z3352⟩,⟨(R u1 Z806 1),(R (R Z1586 u91 91) u127 127),Z2412,Z3651⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3957,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1071 6),Z1863,Z2762⟩,⟨⟨Z457,Z4037,Z457,Z457⟩,(R u57 Z1229 57),Z2038,Z2907⟩,⟨⟨(R u70 Z668 70),(R Z4122 u127 127),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1499,Z2329,Z3417⟩,⟨Z872,Z1631,Z2464,Z3810⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3980,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1110,(R Z1902 u69 69),(R Z2800 u114 114)⟩,⟨⟨Z527,Z4058,Z527,Z527⟩,(R (R Z1317 u89 89) u122 122),(R Z2086 u43 43),Z3199⟩,⟨⟨(R u7 Z704 7),Z4158,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1522,Z2355,Z3501⟩,⟨Z919,(R Z1661 u161 161),(R u57 (R u50 Z2497 50) 57),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3906,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z949 u91 91) u115 115),Z1693,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z301 71),(R Z3985 u91 91),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1122 7),(R u6 Z1918 6),(R Z2805 u114 114)⟩,⟨⟨Z555,(R Z4064 u91 91),Z555,Z555⟩,Z1333,Z2126,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z723 71),(R Z4167 u127 127),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1529,Z2360,Z3521⟩⟩,⟨⟨⟨Z35,Z3924,Z35,Z35⟩,Z1001,Z1746,(R (R (R Z2697 u114 114) u115 115) u124 124)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4005,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1163,Z1958,Z2823⟩,⟨⟨Z610,Z4085,Z610,Z610⟩,Z1431,(R (R u107 (R Z2218 u105 105) 107) u108 108),(R (R Z3315 u124 124) u127 127)⟩,⟨Z777,Z1550,Z2382,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3945,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1045,Z1835,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4024,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1198,(R u71 Z2002 71),Z2890⟩,⟨⟨(R u6 Z642 6),(R Z4107 u115 115),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1485,(R (R Z2301 u61 61) u173 173),Z3376⟩,⟨(R u65 Z830 65),(R (R (R Z1613 u28 28) u64 64) u160 160),(R Z2432 u127 127),Z3689⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3967 u115 115),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1086 70),Z1880,Z2768⟩,⟨⟨Z468,Z4044,Z468,Z468⟩,Z1237,Z2049,(R u57 Z2926 57)⟩,⟨⟨(R u70 Z677 70),Z4138,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1509,Z2335,Z3443⟩,⟨(R Z895 u114 114),Z1637,Z2475,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3910 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R Z973 u28 28) u52 52) u148 148),(R u50 Z1705 50),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z309 71),Z3989,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1129 7),(R u6 Z1925 6),Z2809⟩,⟨⟨(R Z575 u108 108),(R Z4069 u91 91),(R Z575 u108 108),(R Z575 u108 108)⟩,(R (R (R Z1346 u28 28) u59 59) u155 155),(R (R Z2142 u58 58) u170 170),Z3231⟩,⟨(R u71 Z730 71),Z1534,Z2365,Z3546⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3930,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1013,(R Z1771 u43 43),Z2707⟩,⟨⟨(R u1 Z370 1),Z4011,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1176,(R u7 Z1971 7),Z2835⟩,⟨⟨Z618,Z4090,Z618,Z618⟩,(R (R Z1453 u61 61) u157 157),(R u60 (R u44 Z2240 44) 60),Z3320⟩,⟨Z786,Z1558,Z2392,Z3635⟩⟩,⟨⟨⟨Z187,(R Z3949 u91 91),Z187,Z187⟩,(R Z1055 u69 69),(R Z1847 u108 108),Z2753⟩,⟨⟨Z437,Z4030,Z437,Z437⟩,Z1207,Z2011,Z2897⟩,⟨⟨(R u6 Z650 6),(R Z4112 u127 127),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1490,Z2311,Z3384⟩,⟨(R u50 Z849 50),Z1620,Z2439,Z3743⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3971,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1095 70),Z1886,Z2781⟩,⟨⟨Z480,Z4049,Z480,Z480⟩,Z1286,Z2060,Z3158⟩,⟨⟨(R u7 Z688 7),Z4143,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1513,Z2341,Z3470⟩,⟨Z902,(R u1 Z1644 1),(R Z2484 u108 108),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3914,(R u65 Z23 65),(R u65 Z23 65)⟩,Z978,Z1720,Z2613⟩,⟨⟨(R u71 Z313 71),Z3993,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1144 71),(R u70 Z1941 70),Z2813⟩,⟨⟨(R Z579 u108 108),(R Z4075 u91 91),(R Z579 u108 108),(R Z579 u108 108)⟩,Z1415,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z755,Z1540,Z2369,Z3555⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3936,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1028 u5 5),(R Z1795 u115 115),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u1 Z379 1),Z4015,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1186,(R u7 Z1977 7),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R Z627 u69 69),(R Z4096 u115 115),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1468,Z2277,Z3327⟩,⟨(R u1 Z795 1),(R (R Z1582 u91 91) u127 127),(R Z2407 u43 43),Z3644⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3954,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1065 6),(R Z1851 u108 108),(R u50 Z2759 50)⟩,⟨⟨Z451,Z4034,Z451,Z451⟩,(R u57 Z1223 57),Z2028,Z2903⟩,⟨⟨(R u70 Z661 70),Z4118,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1494,(R (R Z2325 u105 105) u125 125),Z3390⟩,⟨(R u50 Z860 50),Z1628,Z2450,Z3754⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3977 u127 127),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1102 70),Z1895,Z2788⟩,⟨⟨(R u107 Z507 107),Z4054,(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R Z1294 u58 58) u154 154),(R u57 Z2074 57),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u7 Z697 7),(R Z4154 u115 115),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1518,Z2346,Z3491⟩,⟨Z911,(R u1 Z1655 1),(R u57 (R u50 Z2490 50) 57),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3918,(R u65 Z31 65),(R u65 Z31 65)⟩,Z993,(R Z1742 u114 114),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3999,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1153 71),(R u70 Z1949 70),Z2818⟩,⟨⟨(R Z601 u5 5),Z4079,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1425 u91 91) u124 124),(R u123 (R u107 Z2213 107) 123),Z3310⟩,⟨Z769,Z1545,Z2377,Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3940,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1037,Z1812,Z2730⟩,⟨⟨(R Z391 u137 137),Z4019,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1191,(R u71 Z1994 71),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z633,(R Z4101 u127 127),Z633,Z633⟩,(R (R Z1479 u89 89) u125 125),Z2289,Z3353⟩,⟨(R u1 Z811 1),Z1587,(R u107 Z2413 107),Z3661⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3958,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1073 6),Z1866,(R u50 Z2764 50)⟩,⟨⟨Z459,Z4039,Z459,Z459⟩,(R u57 Z1231 57),Z2042,Z2908⟩,⟨⟨(R u70 Z670 70),Z4132,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1500,Z2330,Z3424⟩,⟨Z873,Z1633,Z2465,Z3811⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3981,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1113 7),Z1905,(R Z2801 u114 114)⟩,⟨⟨(R u44 Z534 44),Z4059,(R u44 Z534 44),(R u44 Z534 44)⟩,(R (R Z1318 u89 89) u122 122),Z2117,Z3200⟩,⟨⟨(R u7 Z706 7),Z4160,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1523,Z2356,Z3505⟩,⟨Z921,(R u65 Z1670 65),(R u57 Z2499 57),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3907,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z950 u91 91) u115 115),(R u50 Z1696 50),(R u50 Z2548 50)⟩,⟨⟨(R u71 Z302 71),(R Z3986 u91 91),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1124 7),(R u6 Z1920 6),Z2806⟩,⟨⟨Z558,(R Z4065 u91 91),Z558,Z558⟩,Z1336,(R u44 Z2128 44),(R Z3208 u125 125)⟩,⟨(R u71 Z726 71),Z1530,Z2361,Z3522⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3927 u115 115),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1002,Z1749,Z2700⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4006,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1168,(R u7 Z1965 7),Z2824⟩,⟨⟨Z612,Z4086,Z612,Z612⟩,Z1439,(R u60 (R u44 Z2235 44) 60),Z3317⟩,⟨Z778,Z1552,Z2385,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3946,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1048,Z1837,(R Z2750 u125 125)⟩,⟨⟨Z421,(R Z4026 u115 115),Z421,Z421⟩,Z1200,(R u71 Z2003 71),Z2891⟩,⟨⟨(R u6 Z644 6),Z4108,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1486,(R (R Z2302 u61 61) u173 173),Z3378⟩,⟨(R (R Z840 u89 89) u113 113),Z1617,Z2435,Z3690⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3968 u115 115),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1089 70),Z1881,(R u50 Z2770 50)⟩,⟨⟨Z469,Z4046,Z469,Z469⟩,Z1269,Z2051,(R u57 Z2927 57)⟩,⟨⟨(R u70 Z679 70),(R Z4139 u127 127),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1510,Z2336,Z3445⟩,⟨(R Z896 u114 114),Z1638,Z2476,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z975 u28 28) u52 52) u148 148),(R u50 Z1707 50),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z310 71),Z3990,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1130 7),(R u70 Z1935 70),Z2810⟩,⟨⟨(R Z576 u108 108),(R (R Z4071 u91 91) u115 115),(R Z576 u108 108),(R Z576 u108 108)⟩,(R (R (R Z1347 u28 28) u59 59) u155 155),Z2161,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z732 71),Z1535,Z2366,Z3547⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3931,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1019,(R u107 Z1774 107),Z2712⟩,⟨⟨(R u1 Z373 1),Z4012,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1178,(R u7 Z1973 7),Z2836⟩,⟨⟨Z619,Z4091,Z619,Z619⟩,(R (R Z1454 u61 61) u157 157),(R u60 (R u44 Z2242 44) 60),Z3321⟩,⟨Z787,Z1560,Z2396,Z3639⟩⟩,⟨⟨⟨Z188,(R Z3950 u91 91),Z188,Z188⟩,Z1057,Z1848,(R u50 Z2754 50)⟩,⟨⟨Z440,(R Z4031 u127 127),Z440,Z440⟩,Z1210,Z2017,Z2899⟩,⟨⟨(R u6 Z651 6),Z4114,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1491,Z2317,Z3385⟩,⟨(R u50 Z854 50),Z1623,(R u44 Z2440 44),Z3746⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3972,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1097 70),Z1889,Z2782⟩,⟨⟨(R Z496 u43 43),Z4050,(R Z496 u43 43),(R Z496 u43 43)⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),Z2061,Z3178⟩,⟨⟨(R u7 Z691 7),Z4145,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1514,Z2342,Z3472⟩,⟨Z903,(R u1 Z1647 1),Z2485,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,Z981,Z1721,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3994,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1148 71),(R u70 Z1944 70),Z2814⟩,⟨⟨Z580,(R (R Z4076 u91 91) u127 127),Z580,Z580⟩,Z1418,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3304⟩,⟨Z758,Z1541,Z2371,Z3598⟩⟩,⟨⟨⟨Z88,(R Z3937 u127 127),Z88,Z88⟩,Z1032,Z1799,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u1 Z383 1),Z4016,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1187,(R u7 Z1978 7),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R Z628 u69 69),Z4097,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1476 u89 89) u125 125),Z2278,Z3328⟩,⟨(R u1 Z798 1),(R (R Z1583 u91 91) u127 127),(R u107 Z2409 107),Z3645⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3955,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1067 6),Z1852,(R u50 Z2760 50)⟩,⟨⟨Z453,Z4035,Z453,Z453⟩,(R u57 Z1225 57),Z2033,Z2904⟩,⟨⟨(R u70 Z664 70),Z4119,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1496,(R (R Z2327 u105 105) u125 125),Z3413⟩,⟨(R u50 Z863 50),Z1629,(R (R Z2459 u64 64) u176 176),Z3756⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3978 u127 127),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1103 70),(R Z1900 u69 69),Z2793⟩,⟨⟨(R u107 Z513 107),Z4055,(R u107 Z513 107),(R u107 Z513 107)⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R u57 Z2081 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u7 Z700 7),(R Z4156 u115 115),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1519,Z2348,Z3495⟩,⟨Z913,(R u1 Z1658 1),(R u57 (R u50 Z2493 50) 57),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3921,(R u65 Z32 65),(R u65 Z32 65)⟩,Z998,(R Z1743 u114 114),Z2692⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4000,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1155 71),(R u70 Z1950 70),Z2819⟩,⟨⟨(R Z602 u5 5),Z4081,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1426 u91 91) u124 124),(R u107 Z2214 107),(R (R Z3311 u124 124) u127 127)⟩,⟨Z771,Z1546,Z2379,Z3603⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3941,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1039,Z1828,Z2736⟩,⟨⟨(R u65 Z396 65),Z4020,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1193,(R u71 Z1997 71),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u6 Z635 6),Z4102,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2297 u61 61) u173 173),Z3372⟩,⟨(R Z814 u145 145),(R (R (R Z1609 u28 28) u64 64) u160 160),(R u107 Z2415 107),Z3663⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3962,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1074 6),Z1869,(R u50 Z2765 50)⟩,⟨⟨Z460,Z4040,Z460,Z460⟩,(R u57 Z1232 57),Z2043,Z2909⟩,⟨⟨(R u70 Z673 70),(R Z4134 u115 115),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1502,Z2332,Z3425⟩,⟨Z876,Z1634,Z2469,Z3816⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3982,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1116 7),(R u6 Z1912 6),(R Z2802 u114 114)⟩,⟨⟨Z538,Z4061,Z538,Z538⟩,(R (R Z1319 u89 89) u122 122),(R u44 Z2121 44),Z3204⟩,⟨⟨(R u71 Z714 71),(R Z4161 u127 127),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1525,Z2357,Z3506⟩,⟨Z924,(R u65 Z1673 65),(R u57 Z2502 57),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3908,(R u1 Z15 1),(R u1 Z15 1)⟩,Z951,(R u50 Z1699 50),(R u50 Z2551 50)⟩,⟨⟨(R u71 Z303 71),Z3987,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1126 7),(R u6 Z1923 6),Z2807⟩,⟨⟨Z564,(R Z4066 u91 91),Z564,Z564⟩,(R (R (R Z1344 u28 28) u59 59) u155 155),(R u44 Z2130 44),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u71 Z727 71),Z1531,Z2362,Z3524⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3928 u115 115),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1003,Z1752,Z2703⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4007,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1172,(R u7 Z1967 7),Z2829⟩,⟨⟨Z613,Z4088,Z613,Z613⟩,(R (R Z1450 u61 61) u157 157),(R u60 (R u44 Z2237 44) 60),Z3318⟩,⟨Z781,Z1553,Z2386,Z3632⟩⟩,⟨⟨⟨Z161,Z3947,Z161,Z161⟩,(R Z1051 u69 69),Z1841,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z424,Z4027,Z424,Z424⟩,Z1202,(R u71 Z2004 71),Z2892⟩,⟨⟨(R u6 Z647 6),Z4109,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1487,Z2304,Z3380⟩,⟨Z845,Z1618,(R u44 Z2436 44),Z3696⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3969,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1091 70),Z1883,(R u50 Z2771 50)⟩,⟨⟨Z474,(R Z4047 u127 127),Z474,Z474⟩,Z1274,Z2054,(R u57 Z2928 57)⟩,⟨⟨Z682,(R Z4141 u115 115),Z682,Z682⟩,Z1511,Z2337,Z3446⟩,⟨Z898,Z1639,(R Z2482 u108 108),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3912,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z976 u28 28) u52 52) u148 148),(R u50 Z1710 50),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R u71 Z311 71),Z3991,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1139 71),(R u70 Z1938 70),Z2811⟩,⟨⟨(R Z577 u108 108),(R Z4072 u91 91),(R Z577 u108 108),(R Z577 u108 108)⟩,Z1412,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z739,Z1538,Z2367,Z3550⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3932,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1025 u5 5),(R u107 Z1777 107),Z2713⟩,⟨⟨(R u1 Z376 1),(R Z4013 u127 127),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1181,(R u7 Z1974 7),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z622,Z4093,Z622,Z622⟩,Z1457,(R u60 (R u44 Z2243 44) 60),Z3323⟩,⟨Z789,Z1562,Z2398,Z3641⟩⟩,⟨⟨⟨Z189,Z3951,Z189,Z189⟩,(R u6 Z1060 6),(R Z1849 u108 108),Z2755⟩,⟨⟨Z443,Z4032,Z443,Z443⟩,Z1212,Z2019,Z2901⟩,⟨⟨(R u6 Z653 6),Z4115,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1492,(R (R Z2323 u105 105) u125 125),Z3386⟩,⟨Z856,Z1626,(R u44 Z2442 44),Z3749⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3975,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1099 70),Z1890,Z2783⟩,⟨⟨Z501,Z4051,Z501,Z501⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R u57 Z2070 57),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R u7 Z694 7),(R Z4146 u127 127),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1516,Z2343,Z3488⟩,⟨Z905,(R u1 Z1649 1),(R Z2486 u108 108),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,Z990,Z1724,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z315,Z3997,Z315,Z315⟩,(R u71 Z1150 71),(R u70 Z1946 70),Z2815⟩,⟨⟨Z590,Z4077,Z590,Z590⟩,(R (R Z1423 u91 91) u124 124),(R (R Z2168 u105 105) u122 122),Z3305⟩,⟨Z761,Z1543,Z2372,Z3599⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3938 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1034,Z1803,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u1 Z385 1),(R Z4017 u91 91),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1189,(R u71 Z1988 71),Z2859⟩,⟨⟨(R Z630 u69 69),Z4098,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1477 u89 89) u125 125),Z2280,Z3351⟩,⟨(R u1 Z804 1),(R (R Z1585 u91 91) u127 127),Z2410,Z3649⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3956,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1069 6),Z1860,Z2761⟩,⟨⟨Z454,Z4036,Z454,Z454⟩,(R u57 Z1226 57),Z2034,Z2906⟩,⟨⟨(R u70 Z667 70),Z4121,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1497,(R (R Z2328 u105 105) u125 125),Z3415⟩,⟨Z866,Z1630,Z2463,Z3757⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3979,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1105,(R Z1901 u69 69),Z2794⟩,⟨⟨(R Z521 u91 91),(R Z4057 u115 115),(R Z521 u91 91),(R Z521 u91 91)⟩,Z1312,(R u57 Z2083 57),Z3198⟩,⟨⟨(R u7 Z701 7),(R (R Z4157 u115 115) u127 127),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1520,Z2351,Z3500⟩,⟨Z916,(R u1 Z1659 1),(R u57 (R u50 Z2496 50) 57),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3922,(R u65 Z33 65),(R u65 Z33 65)⟩,Z999,(R Z1744 u114 114),(R (R (R Z2694 u114 114) u115 115) u124 124)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4003 u115 115),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1156 71),(R u70 Z1951 70),Z2820⟩,⟨⟨(R Z604 u5 5),Z4082,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1428,(R u123 (R u107 Z2215 107) 123),(R (R Z3312 u124 124) u127 127)⟩,⟨Z772,Z1547,Z2380,Z3608⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3942,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1041,Z1829,Z2742⟩,⟨⟨(R u65 Z399 65),Z4021,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1194,(R u71 Z1999 71),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u6 Z638 6),Z4104,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1481,(R (R Z2299 u61 61) u173 173),Z3373⟩,⟨(R u65 Z821 65),(R (R (R Z1610 u28 28) u64 64) u160 160),(R u107 Z2419 107),Z3668⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3963,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1076 6),(R Z1874 u5 5),(R u50 Z2766 50)⟩,⟨⟨Z463,(R Z4042 u115 115),Z463,Z463⟩,(R u57 Z1234 57),Z2045,Z2910⟩,⟨⟨(R u70 Z674 70),Z4135,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1505,Z2333,Z3427⟩,⟨Z882,Z1635,Z2470,Z3817⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3983,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1118 7),(R u6 Z1914 6),Z2803⟩,⟨⟨(R u44 Z540 44),(R Z4062 u127 127),(R u44 Z540 44),(R u44 Z540 44)⟩,(R (R Z1320 u89 89) u122 122),Z2122,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4163,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1526,Z2358,Z3517⟩,⟨Z925,(R u65 Z1679 65),(R u57 Z2503 57),Z3904⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
