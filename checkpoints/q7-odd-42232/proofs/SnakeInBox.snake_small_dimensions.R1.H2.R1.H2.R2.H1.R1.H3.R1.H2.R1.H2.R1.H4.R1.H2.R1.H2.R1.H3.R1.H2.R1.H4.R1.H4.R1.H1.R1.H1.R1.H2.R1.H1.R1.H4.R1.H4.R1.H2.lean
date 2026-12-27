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
private def s2422356 : Store4 := (node (node (node (node (node (lf 155655) (lf 1482805) (lf 123709890978005) (lf 3359103)) (node (lf 10403111059) (lf 9298023808194401632412) (lf 13355938164705535475754) (lf 13422362641)) (node (lf 14966579351) (lf 5436416069) (lf 132506789224625) (lf 105565599039546)) (node (lf 129204227498147) (lf 114912858317001) (lf 3211569) (lf 129204227498147))) (node (node (lf 1351813) (lf 450585) (lf 8265136760400524181660) (lf 14228168788)) (node (lf 7822230220957683957892) (lf 105015844126878) (lf 8389533805) (lf 98966247473176)) (node (lf 3422871587) (lf 129206375243971) (lf 139104127525053) (lf 138551351017536)) (node (lf 11879686315) (lf 1744981) (lf 3342661) (lf 11879686315))) (node (node (lf 1286289) (lf 104466222637210) (lf 1008928926708908190) (lf 12080701492)) (node (lf 10404368998033204142098) (lf 4765294659) (lf 1135039063399170220) (lf 109962437656616)) (node (lf 810740302977712260) (lf 13758980293) (lf 141304157569216) (lf 14228111444)) (node (lf 11879702699) (lf 794709) (lf 3375461) (lf 11879702699))) (node (node (lf 1433759) (lf 139101174472891) (lf 6913024035) (lf 15704580202)) (node (lf 14832345243) (lf 117111478853827) (lf 131957436039342) (lf 12080431156)) (node (lf 128104984289445) (lf 6375989319) (lf 3260685) (lf 138554572243056)) (node (lf 132503030849709) (lf 122060556427466) (lf 3441009) (lf 132503030849709)))) (node (node (node (lf 1204359) (lf 12617949348) (lf 121510733455565) (lf 3473791)) (node (lf 83418980732527781374738436) (lf 69823350956091) (lf 131407411765419) (lf 14630920282)) (node (lf 123705863954585) (lf 128106595131529) (lf 9445818464106941382832) (lf 12483084346)) (node (lf 129205167055019) (lf 123709085556937) (lf 3424567) (lf 129205167055019))) (node (node (lf 581639) (lf 532521) (lf 69825498701915) (lf 15704563818)) (node (lf 10671546515) (lf 141300197744801) (lf 8389500973) (lf 109961363914776)) (node (lf 11476983971) (lf 129207314768067) (lf 1153060608667254972) (lf 123158724870216)) (node (lf 11879686309) (lf 6241820741) (lf 3342663) (lf 11879686309))) (node (node (lf 1679517) (lf 1548349) (lf 6510338129) (lf 12483354682)) (node (lf 120407194820755) (lf 5570650179) (lf 69826572574823) (lf 11275124776)) (node (lf 56628540153895) (lf 14832771277) (lf 3187075) (lf 15033221216)) (node (lf 11745452199) (lf 794649) (lf 3359079) (lf 11745452199))) (node (node (lf 1187857) (lf 139100906021037) (lf 195719646969892) (lf 16912539772)) (node (lf 14832345237) (lf 954873085387358340) (lf 1657386792661942320) (lf 12080627764)) (node (lf 1044928033423917192) (lf 16040730831) (lf 3211535) (lf 1044928033423917192)) (node (lf 106114751766697) (lf 122060489179290) (lf 3391859) (lf 106114751766697)))) (node (node (node (lf 1597587) (lf 103366241058964) (lf 139103053766813) (lf 12080021509)) (node (lf 117108525670547) (lf 69823216672815) (lf 1071986469458493610) (lf 1187942)) (node (lf 123708011454621) (lf 1044945627757707400) (lf 2072701) (lf 12483280954)) (node (lf 1053944578930204834) (lf 8265082710607389065360) (lf 3391803) (lf 1053944578930204834))) (node (node (lf 1630343) (lf 34638576115755) (lf 12913153249393756454942) (lf 1032197)) (node (lf 84122774184073) (lf 141300197630113) (lf 139104127639757) (lf 10201382936)) (node (lf 3557138469) (lf 5167996997) (lf 210015244632126) (lf 138551887888456)) (node (lf 15906218149) (lf 120960574849172) (lf 3244369) (lf 15906218149))) (node (node (lf 385055) (lf 68723570860061) (lf 1153045214564941984) (lf 13422878792)) (node (lf 981871590655615122) (lf 111063963566275) (lf 69826438324327) (lf 11275321384)) (node (lf 92370185240710) (lf 15906611405) (lf 3350935) (lf 15033417824)) (node (lf 16040452263) (lf 52232909905947) (lf 3539303) (lf 16040452263))) (node (node (lf 1319057) (lf 139101174472885) (lf 1612349146650951718) (lf 10201735192)) (node (lf 6375858207) (lf 12027628456416746422278) (lf 132507192074449) (lf 14227767350)) (node (lf 58827831877675) (lf 14966972615) (lf 3277077) (lf 58827831877675)) (node (lf 8855234388183685070992) (lf 51133398294605) (lf 3449251) (lf 8855234388183685070992)))) (node (node (node (lf 303109) (lf 3691421737) (lf 139103322218701) (lf 12483338298)) (node (lf 117110136316053) (lf 105565935583406) (lf 7584194667) (lf 16912621692)) (node (lf 1335331) (lf 58829979607107) (lf 1711436585126035516) (lf 123158187999296)) (node (lf 7315234859) (lf 5704933443) (lf 3547567) (lf 7315234859))) (node (node (lf 368645) (lf 105016045559963) (lf 15101321423) (lf 10201653272)) (node (lf 87971199090824) (lf 9445602264933595480224) (lf 1135039063399416012) (lf 10201579544)) (node (lf 99517413499043) (lf 7315529805) (lf 141304224686273) (lf 14227914836)) (node (lf 3288719399) (lf 1827015) (lf 3391835) (lf 3288719399))) (node (node (lf 1695889) (lf 95507501207548606221221916) (lf 843875) (lf 15033171975)) (node (lf 6241624093) (lf 5704851525) (lf 132507192090831) (lf 109963242962996)) (node (lf 2751782949) (lf 5436465223) (lf 3383707) (lf 1032294)) (node (lf 62126769446959) (lf 122610379350219) (lf 3457387) (lf 62126769446959))) (node (node (lf 5570207763) (lf 139100905971869) (lf 15638003880) (lf 442385)) (node (lf 10671579287) (lf 927851487757353094) (lf 132507057856689) (lf 15704342582)) (node (lf 10994736874783114616866) (lf 1712209) (lf 3326245) (lf 10994736874783114616866)) (node (lf 3959873587) (lf 68725987057749) (lf 3391869) (lf 3959873587))))) (node (node (node (node (lf 286727) (lf 3557187621) (lf 123709890977997) (lf 3383707)) (node (lf 84672462880915) (lf 9298010295745849426076) (lf 13355938164705535279146) (lf 13422960712)) (node (lf 14966841503) (lf 128106595147973) (lf 9445818464107210014896) (lf 109963645616186)) (node (lf 129205167038635) (lf 123709085573321) (lf 3326257) (lf 129205167038635))) (node (node (lf 1613957) (lf 532533) (lf 9298154428528259072156) (lf 14630821978)) (node (lf 1237015) (lf 1581121) (lf 7584194637) (lf 10200989720)) (node (lf 6644129827) (lf 129207314784459) (lf 140754468831452) (lf 12885934144)) (node (lf 11611234469) (lf 5704933445) (lf 3162439) (lf 11611234469))) (node (node (lf 1417361) (lf 855787295844155546) (lf 1843297) (lf 442375)) (node (lf 120407194837147) (lf 5033730115) (lf 1957999) (lf 116559507521576)) (node (lf 810742502000967812) (lf 14832738507) (lf 141304157438144) (lf 123159932829786)) (node (lf 11879702695) (lf 696393) (lf 3391845) (lf 11879702695))) (node (node (lf 1695903) (lf 103916399665325) (lf 7315677221) (lf 16107044871)) (node (lf 10805813397) (lf 117111747289283) (lf 1974385) (lf 128654940913716)) (node (lf 128104447385737) (lf 7449862223) (lf 3293453) (lf 16107159664)) (node (lf 106114751783081) (lf 999920078253801626) (lf 3457393) (lf 106114751783081)))) (node (node (node (lf 1335431) (lf 12617949332) (lf 139103053766869) (lf 1187973)) (node (lf 99516071190675) (lf 69823350956087) (lf 130857723322570) (lf 15033171985)) (node (lf 123708011454623) (lf 1044949476249747652) (lf 9445818463007429755056) (lf 128655343566906)) (node (lf 129205167022243) (lf 132505178579145) (lf 3473719) (lf 129205167022243))) (node (node (lf 1122439) (lf 532505) (lf 53332690034719) (lf 16107044869)) (node (lf 711652314142883974) (lf 106115557105825) (lf 139104396091627) (lf 116558433779736)) (node (lf 93469629776035) (lf 981897982156300482) (lf 139104060407996) (lf 13422608456)) (node (lf 12685025453) (lf 12544200348022960848916) (lf 3162443) (lf 12685025453))) (node (node (lf 1679533) (lf 68723839311931) (lf 141302345490653) (lf 12885426183)) (node (lf 120409073901723) (lf 13356277955) (lf 62129856897103) (lf 128654135607336)) (node (lf 56628003266595) (lf 15906513101) (lf 3195139) (lf 128657893703776)) (node (lf 12819226795) (lf 598041) (lf 3408231) (lf 12819226795))) (node (node (lf 401425) (lf 139100906021021) (lf 1612349146651181126) (lf 1032199)) (node (lf 14832607389) (lf 954875284410613892) (lf 141303419363565) (lf 12482723894)) (node (lf 1044931881915957384) (lf 13893198023) (lf 3244303) (lf 1044931881915957384)) (node (lf 132503030833321) (lf 1810525) (lf 3424627) (lf 132503030833321)))) (node (node (node (lf 1597603) (lf 3691405351) (lf 123709890928845) (lf 12080685108)) (node (lf 117110136283283) (lf 96111964126363120197550110) (lf 129758144315562) (lf 15704662122)) (node (lf 123708011454617) (lf 1044949476249747592) (lf 208915598770268) (lf 109964048269376)) (node (lf 1417261) (lf 8855378520966094717072) (lf 3277117) (lf 1417261))) (node (node (lf 110512261243017) (lf 11584834534455804051498) (lf 15101321435) (lf 1089662)) (node (lf 87971199107220) (lf 869299194305052832) (lf 139104127639725) (lf 128653061865496)) (node (lf 88253503491431971867082756) (lf 6241755211) (lf 210015244501054) (lf 13422805064)) (node (lf 15906349229) (lf 14765695124) (lf 3342673) (lf 15906349229))) (node (node (lf 9961593105864873607174) (lf 68723839311925) (lf 9445746397716005126304) (lf 14227767303)) (node (lf 981886983952629915) (lf 1613893) (lf 61030076833871) (lf 12080037940)) (node (lf 95668787273862) (lf 8707854109071898132676) (lf 3416479) (lf 15704342630)) (node (lf 16040583343) (lf 12765570287955625001034) (lf 3359083) (lf 16040583343))) (node (node (lf 1450129) (lf 139101174472877) (lf 132506789159081) (lf 11274616849)) (node (lf 10805829787) (lf 13490512067) (lf 132507192074417) (lf 14630469686)) (node (lf 58827831894059) (lf 16040714439) (lf 3277083) (lf 58827831894059)) (node (lf 3691421747) (lf 68725718605909) (lf 3187075) (lf 3691421747)))) (node (node (node (lf 565253) (lf 450613) (lf 139103322218653) (lf 12885991488)) (node (lf 117110136348821) (lf 105565935583390) (lf 62129722712109) (lf 1032209)) (node (lf 2617548835) (lf 12175256455500821782594) (lf 141304224653533) (lf 12885737536)) (node (lf 3288703013) (lf 5704933395) (lf 3178821) (lf 3288703013))) (node (node (lf 368669) (lf 103916399583387) (lf 15101321375) (lf 11274616839)) (node (lf 1269787) (lf 1153027620231053472) (lf 1135039063399415980) (lf 98967321215016)) (node (lf 99517413531813) (lf 6241755205) (lf 141304224555201) (lf 128657088397396)) (node (lf 4228259887) (lf 14966907031) (lf 3277149) (lf 4228259887))) (node (node (lf 1302663) (lf 106115557187765) (lf 876643) (lf 15033491552)) (node (lf 10805813403) (lf 5704884293) (lf 132507192090799) (lf 116560312827956)) (node (lf 3288670245) (lf 6376005711) (lf 3178765) (lf 131957099724906)) (node (lf 62126769446957) (lf 122610379350171) (lf 3285391) (lf 62126769446957))) (node (node (lf 5570256915) (lf 7084401006900703232156) (lf 1925227) (lf 1187894)) (node (lf 12819095707) (lf 1646665) (lf 141303419347153) (lf 16107044918)) (node (lf 102816082665643) (lf 62128917192783) (lf 3227943) (lf 102816082665643)) (node (lf 3691405331) (lf 68725987057693) (lf 3416479) (lf 3691405331))))) (node (node (node (node (lf 286739) (lf 11363464594523139899412) (lf 139103322218715) (lf 3408255)) (node (lf 1220629) (lf 9298023808193998979228) (lf 13355938164155175485482) (lf 14227767313)) (node (lf 123705863954589) (lf 128107132035271) (lf 8892402629997261095088) (lf 116560715481146)) (node (lf 102816082649251) (lf 132505178595529) (lf 3391797) (lf 102816082649251))) (node (node (lf 188423) (lf 434217) (lf 9298167940976408625308) (lf 15033475168)) (node (lf 10268893331) (lf 141300197744829) (lf 7584194605) (lf 102264782405656)) (node (lf 11208532131) (lf 129206509461699) (lf 140754468831420) (lf 116561655005256)) (node (lf 12684992683) (lf 51132995625029) (lf 3211591) (lf 12684992683))) (node (node (lf 1679505) (lf 103366643761306) (lf 6510338141) (lf 1105974)) (node (lf 120407060603027) (lf 5033746499) (lf 62129856929895) (lf 119858042454056)) (node (lf 810742502202318980) (lf 15906480331) (lf 141303352131776) (lf 128657491050586)) (node (lf 12819243183) (lf 696345) (lf 3424613) (lf 12819243183))) (node (node (lf 1695919) (lf 103916399665309) (lf 195720318304324) (lf 16107233392)) (node (lf 14832378013) (lf 117111747322053) (lf 1657386792662171728) (lf 131953475846196)) (node (lf 792726454291169416) (lf 14027448523) (lf 3326221) (lf 16912466044)) (node (lf 132503030849705) (lf 122060556427418) (lf 3482023) (lf 132503030849705)))) (node (node (node (lf 1597575) (lf 12148048020) (lf 121510733455517) (lf 10201636888)) (node (lf 117108257235091) (lf 69823216705591) (lf 130857723322538) (lf 15033573472)) (node (lf 106113677893785) (lf 936859236700815496) (lf 679987) (lf 131953878499386)) (node (lf 837765199746654370) (lf 132506252353741) (lf 3522871) (lf 837765199746654370))) (node (node (lf 1237127) (lf 335897) (lf 69825364451407) (lf 16107217008)) (node (lf 204821) (lf 141300197728433) (lf 132507057873101) (lf 119856968712216)) (node (lf 1351717) (lf 1053955576194228418) (lf 1153060608667254972) (lf 128656283091016)) (node (lf 15906250925) (lf 121510330671253) (lf 3195211) (lf 15906250925))) (node (node (lf 918828892453732484) (lf 68723570860085) (lf 1153045214564942032) (lf 12886007872)) (node (lf 120409073868947) (lf 13624713411) (lf 62129856897071) (lf 131952670539816)) (node (lf 88858040197222780681601030) (lf 14832738501) (lf 3219847) (lf 131956428636256)) (node (lf 16040452267) (lf 1794139) (lf 3424615) (lf 16040452267))) (node (node (lf 663569) (lf 106115557138605) (lf 1612349146651181094) (lf 1106046)) (node (lf 4228112411) (lf 954875284611965060) (lf 132507192107217) (lf 12885426230)) (node (lf 1044931881915941000) (lf 14966972619) (lf 3293455) (lf 1044931881915941000)) (node (lf 132504104607917) (lf 68725987057755) (lf 3473779) (lf 132504104607917)))) (node (node (node (lf 873787397950718084) (lf 4228309031) (lf 139103322218709) (lf 442373)) (node (lf 99516339658901) (lf 106115691405487) (lf 130857655943338) (lf 16107044881)) (node (lf 8264866511433774596240) (lf 1663051) (lf 208915598770236) (lf 116561118134336)) (node (lf 3288703019) (lf 8855446076609906966672) (lf 3309887) (lf 3288703019))) (node (node (lf 7379382255801213173892) (lf 11584834534455804051482) (lf 123710025195727) (lf 1187975)) (node (lf 84122707067016) (lf 1153027620231151792) (lf 139104396091597) (lf 131951596797976)) (node (lf 95119098552483) (lf 5436448837) (lf 1720444884026638398) (lf 119860995244116)) (node (lf 8707709976289488486564) (lf 14295793812) (lf 3424597) (lf 8707709976289488486564))) (node (node (lf 1302673) (lf 68723570810925) (lf 1153045214564843680) (lf 14228185172)) (node (lf 6241361947) (lf 5704818755) (lf 69826438291535) (lf 102266661453876)) (node (lf 95668720124038) (lf 1695823) (lf 3449251) (lf 16107044966)) (node (lf 8781505959783715651750) (lf 12765570287955625000986) (lf 3391851) (lf 8781505959783715651750))) (node (node (lf 1712273) (lf 139101174472861) (lf 16108036296) (lf 12080021521)) (node (lf 10805829783) (lf 13893181639) (lf 141303419347177) (lf 15033172022)) (node (lf 58827831861283) (lf 16040845519) (lf 3227941) (lf 58827831861283)) (node (lf 3959857203) (lf 51133398294557) (lf 3219847) (lf 3959857203)))) (node (node (node (lf 1122437) (lf 532535) (lf 139103053717709) (lf 13422862408)) (node (lf 6641530511650192507012) (lf 864796144299262110) (lf 8389501035) (lf 1187966)) (node (lf 2885984291) (lf 120410416455883) (lf 141304224653501) (lf 128655746220096)) (node (lf 4094009381) (lf 6107586627) (lf 3195205) (lf 4094009381))) (node (node (lf 630829) (lf 105015911211163) (lf 14967070927) (lf 11275395112)) (node (lf 50031738724379) (lf 1153027620096835744) (lf 1080994218401956012) (lf 11274731560)) (node (lf 6641602578041397330052) (lf 7315628109) (lf 141303419248833) (lf 131955623329876)) (node (lf 4228243499) (lf 1630359) (lf 3318163) (lf 4228243499))) (node (node (lf 1433735) (lf 106115557187757) (lf 811043) (lf 835591)) (node (lf 10537361557) (lf 97926090784102505085681668) (lf 131957436268750) (lf 119858847760436)) (node (lf 97318121824421) (lf 7449747535) (lf 3195149) (lf 138554169589866)) (node (lf 91880723694654925561987088) (lf 121510733373595) (lf 3375473) (lf 91880723694654925561987088))) (node (node (lf 10134659219) (lf 9298023808194401697964) (lf 59930565173291) (lf 12885426193)) (node (lf 14966579355) (lf 44535120453701) (lf 141303419314385) (lf 16912449590)) (node (lf 129204361732267) (lf 62128917192781) (lf 3162411) (lf 129204361732267)) (node (lf 3959840803) (lf 68725718556701) (lf 3441021) (lf 3959840803))))) (node (node (node (node (lf 9518817198302440767492) (lf 103915996881045) (lf 123709890977949) (lf 3441023)) (node (lf 46732801122323) (lf 1564735) (lf 130307900137643) (lf 14228267092)) (node (lf 106113677910169) (lf 128107132035269) (lf 9445818464107209818288) (lf 123157785346106)) (node (lf 129204361715875) (lf 132506252353743) (lf 3408183) (lf 129204361715875))) (node (node (lf 319495) (lf 434201) (lf 1826911) (lf 1089638)) (node (lf 10671562903) (lf 141300197744817) (lf 8389501005) (lf 105563317338136)) (node (lf 11476967587) (lf 129207314800843) (lf 140754468700348) (lf 119860189937736)) (node (lf 15906218155) (lf 51132995624981) (lf 3227975) (lf 15906218155))) (node (node (lf 1417373) (lf 104466155389082) (lf 53332690051153) (lf 12482723847)) (node (lf 120409073885339) (lf 5570617411) (lf 69826572574827) (lf 123156577386536)) (node (lf 1368103) (lf 14027432133) (lf 3162371) (lf 138553095848026)) (node (lf 16040468655) (lf 794697) (lf 3457381) (lf 16040468655))) (node (node (lf 927837191354318982) (lf 139100906021045) (lf 195720318304292) (lf 16912449543)) (node (lf 12684861589) (lf 918844288368394372) (lf 1657386792662171696) (lf 138550545711156)) (node (lf 1044931881915957412) (lf 14966989007) (lf 3162383) (lf 1044931881915957412)) (node (lf 132504104607919) (lf 120960977551514) (lf 3359091) (lf 132504104607919)))) (node (node (node (lf 1335443) (lf 103366241058964) (lf 139103053766861) (lf 11275378728)) (node (lf 99516339626131) (lf 69823216705567) (lf 1071986469458493610) (lf 835601)) (node (lf 123705863938201) (lf 8560226109437932765320) (lf 203416228479026) (lf 138550948364346)) (node (lf 1053937981860438178) (lf 132506252353737) (lf 3359035) (lf 1053937981860438178))) (node (node (lf 1368199) (lf 1531963) (lf 69825364451359) (lf 16912523388)) (node (lf 88520954929301) (lf 141300197728417) (lf 132507057873069) (lf 123155503644696)) (node (lf 3020234789) (lf 1053962173398221003) (lf 210015244632158) (lf 131954818023496)) (node (lf 12684992677) (lf 14765695172) (lf 3178833) (lf 12684992677))) (node (node (lf 253959) (lf 68723570860077) (lf 1013431976714698912) (lf 13422362631)) (node (lf 837756402579759250) (lf 13624729795) (lf 69826572574767) (lf 138549740404776)) (node (lf 96218610196643) (lf 15906480325) (lf 3227907) (lf 138553498501216)) (node (lf 12819226791) (lf 51133398278171) (lf 3457383) (lf 12819226791))) (node (node (lf 1187977) (lf 106115557138589) (lf 1612345298024710182) (lf 10200743953)) (node (lf 6375596059) (lf 1630279) (lf 141303419363561) (lf 13422362678)) (node (lf 1400875) (lf 16040714443) (lf 3326223) (lf 1400875)) (node (lf 132504104607913) (lf 53332555816989) (lf 3252619) (lf 132504104607913)))) (node (node (node (lf 172037) (lf 11437260579116744491030) (lf 123709890928797) (lf 1089590)) (node (lf 117108525703317) (lf 106115691405471) (lf 1941613) (lf 16107315312)) (node (lf 8265006124671624773776) (lf 58829979639883) (lf 208915598639164) (lf 119859653066816)) (node (lf 3020251173) (lf 6107603027) (lf 3350935) (lf 3020251173))) (node (node (lf 7379454313395251101828) (lf 11584825526706189451290) (lf 123710025195679) (lf 10200743943)) (node (lf 87971199107208) (lf 1153027620231151776) (lf 139104396091565) (lf 138548666662936)) (node (lf 99517145063587) (lf 6241787981) (lf 141304224686305) (lf 123159530176596)) (node (lf 3288719403) (lf 120960574849172) (lf 3359067) (lf 3288719403))) (node (node (lf 1433745) (lf 68723570810909) (lf 1153045214430625952) (lf 14630838362)) (node (lf 6241361941) (lf 5167980613) (lf 69826438291503) (lf 105565196386356)) (node (lf 26940786663461) (lf 5436465227) (lf 3482023) (lf 16912449638)) (node (lf 1450033) (lf 12765561280206010400794) (lf 3441003) (lf 1450033))) (node (node (lf 1812111379) (lf 139100905971885) (lf 16108036264) (lf 12080783412)) (node (lf 14966595743) (lf 13893165251) (lf 132507057856721) (lf 835638)) (node (lf 10994520702001000833058) (lf 8781650092566125297862) (lf 3309861) (lf 10994520702001000833058)) (node (lf 3557187619) (lf 68725718605853) (lf 3375485) (lf 3557187619)))) (node (node (node (lf 1220741) (lf 450601) (lf 139103053717661) (lf 14227767301)) (node (lf 7822122132367603810436) (lf 105565935485086) (lf 7315742797) (lf 92369177608216)) (node (lf 3422855203) (lf 120410282221763) (lf 141304224522429) (lf 131954281152576)) (node (lf 7315234853) (lf 6107586579) (lf 3227973) (lf 7315234853))) (node (node (lf 9887797121271134814212) (lf 104466222637226) (lf 14967070879) (lf 12080021511)) (node (lf 50031738740763) (lf 1597507) (lf 1135037413930401964) (lf 105564391079976)) (node (lf 774711505958748292) (lf 14027432139) (lf 141304157569248) (lf 138552693194836)) (node (lf 4228243495) (lf 14899789974) (lf 3342687) (lf 4228243495))) (node (node (lf 1695879) (lf 106115557187741) (lf 7181492323) (lf 1106022)) (node (lf 12684861595) (lf 112713432342723) (lf 131957436268718) (lf 123157382692916)) (node (lf 128104447402149) (lf 5302214727) (lf 3244301) (lf 15704506474)) (node (lf 97318524526761) (lf 122610245001371) (lf 3408241) (lf 97318524526761))) (node (node (lf 10403094675) (lf 9298023808194401697948) (lf 13355938164705535475786) (lf 12886089792)) (node (lf 12819095703) (lf 5436416071) (lf 141303419314353) (lf 1032246)) (node (lf 102815948431523) (lf 101553310987325458780586000) (lf 3309867) (lf 102815948431523)) (node (lf 3959840787) (lf 105180088500219139439820828) (lf 3473789) (lf 3959840787))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9e10d821d0dad 0x1d9c37682230da5 0x1af23b5c2090ed3 0x1dbe376876d8452) (w 0xed23b8c2230dd9 0x4dc10647738132 0x1dde166848a8eeb 0x144c3bcc5550bf9)) (q (w 0x15a62b480528ef7 0x14c2129c2530a29 0x96c120477d851a 0x12cc258804c8eff) (w 0x16ac2f985ae8f03 0x119a3c1c31b06fe 0x17cc2ad4785825a 0x1e1e003803f0a8e))) (q (q (w 0x1a3c4c3290925 0x131423645478a8e 0xfc2a6855c8f17 0x6cc1a2804c8a9b) (w 0x1322aec48d092a 0x155c2e3478d881e 0x171e06683e48aaf 0x148a2e7c5e50b9d)) (q (w 0x69c026478f868a 0x116c2424791868a 0x1e5630185d28f27 0x1e5e22d849d08fd) (w 0x1e6622d84990901 0x166a3cdc18b0929 0x5da3cec5ab0be6 0xd0c3c7479f836e)))) (q (q (q (w 0x1e86136804c8f1f 0x1323d1c45908cd 0x180c2e447a5869a 0x1ea613882bc8f4f) (w 0x11522d3c5ef0b4d 0x15642c747ab8876 0x15ee2f7857a8b1f 0x145a3d6c45908d1)) (q (w 0x180c30043ed87da 0x1ec6139804c8f5f 0xaf23d9c40107c9 0xe3c22a47b583de) (w 0x1ee62fd85f88f6f 0xeba3ddc41d0a45 0xc9c1f447bd85c6 0x92c28b47bf887a))) (q (q (w 0x1f0e0f782ba8f83 0x14c23e2c4a10f45 0xeba1b1c53306c6 0x132429847c785ca) (w 0x1f2e25b804c8f93 0x16123e6c5fb0b85 0xd7429745858bf6 0x1f3e177846a86bb)) (q (w 0x11b23e8c1cf00cd 0x11ba3e9c4590992 0x1164235446f88b2 0x12d43e547d58992) (w 0x6c00c87ac8faf 0x15642e084688f5b 0x1ebc2e047d98c02 0x1f7606683e88fb7))))) (q (q (q (q (w 0x15ba3efc24d0469 0x8222a8c0530aa2 0xd6c1ae456f84b6 0xd76250851486b7) (w 0x14ca3f0c7a70b81 0x1ebc2fb47e38516 0x14cc3f3c5130fcb 0xa2c29847e987f2)) (q (w 0x1fb60a781688fd7 0x1f2e07283510f95 0x11323f7c1130f69 0x9c410547f18872) (w 0x1fd608980b68fe7 0x9cc3c6c4110f19 0x149a3fbc5230a4a 0x12d43c6804d04ea))) (q (q (w 0xbaa3fcc7f7096e 0x9d43d847fb869a 0x1564300877c8f63 0x1f5a3fec5170bee) (w 0x1ffe2938525083e 0x1ffc3d884b50f75 0x11c13e47bb8a72 0xd04175427d84fe)) (q (w 0x17cc2d5427f859a 0xccc1ab87828b57 0x17f43cb84e50a26 0x154c2aa85d30bbe) (w 0x17042e185c50ab2 0xcce22d849d08ca 0x154e232877b0b89 0x127428945d385b2)))) (q (q (q (w 0x151e2a485468ef7 0x11922a4c287047d 0x156c01f478385b2 0x200626887ea8ab7) (w 0x11922a5c5f50a95 0x201622d88038932 0x1452403c6070a61 0xb6c2324809893a)) (q (w 0x11b2405c45b093e 0x1de42e2480d89a2 0x203e0ab84e68ef3 0x11aa408c7791011) (w 0x116c233481389a2 0x205e2028526902b 0x11aa40cc4c70a5d 0xbbc186481b8986))) (q (q (w 0x207e1248516903b 0x143a410c0b70ce1 0x108a2f3c5590bce 0x11402084250866) (w 0x20961e286709047 0x1c410e87a90cfd 0x112c411867b00e6 0x19dc10d867a8897)) (q (w 0x17c42e6444b8896 0x1622411c6070f53 0x125c23245898be2 0x20a61e08686904f) (w 0x17342aa86070a5d 0x20a6414868c8aab 0xb4c186444b8896 0x20b610e867a9057)))))) (q (q (q (q (q (w 0x11aa40dc2ef1035 0xc32417c4c508be 0x1f942974831875a 0x145a41ac5131067) (w 0x26405c48378fca 0x86c11086770ce2 0x112c41cc07100de 0x180c2ee444b8cf6)) (q (w 0x20f627286011077 0x17242ac85f70a25 0x20fe25084e68ab3 0x141a420c4a108c9) (w 0x15ac02948438986 0x21162f285e28ad7 0x19fa423c8390cf5 0x1154424c53b105a))) (q (q (w 0x11442384210846 0x112c03a80710082 0x101420588289097 0x88441048299096) (w 0x1a4a410c07100de 0x130415f87770666 0x1a0c18682d305d6 0x20e434383c10786)) (q (w 0xef434e84e10992 0x10c3058059008a 0x1d4037806900ae 0x1a64271884b079a) (w 0x1a4433d88211052 0x116425087828087 0xafe2cc858c80d3 0x874212853d0cfd)))) (q (q (q (w 0x1a5c02080451072 0x1092021c67b0086 0x104022883908aa 0x19ec225807500e2) (w 0x1f52020c8290086 0x1712021c4a10ab2 0x17c42da40458be2 0x1d403884548667)) (q (w 0x156622c88408983 0x163623587e108c9 0x159a196c2cd0659 0x116c3a945678be6) (w 0x7cc375459988b2 0xbc3e841f383ea 0x17a62f4850e8b6b 0x1a46385824b0e39))) (q (q (w 0x1a4e20c841b0099 0x1a7620f841d0099 0xa623c1c83d0ef9 0x13214cc29b00c2) (w 0xf840d980df0f1e 0x11c25e429b87ca 0xa2437647d18092 0x20863be85310fc3)) (q (w 0x20a60fc828d0469 0x12ea41cc21b0de1 0xaca25cc4b90096 0x12ee10d86db04b6) (w 0x142241ec45908d9 0xb42425c53d071e 0x20ec2e4484d864a 0x213e3e984e51077))))) (q (q (q (q (w 0x139c09681d702c9 0x180c2e185dd08ce 0x170e2e585c90bf6 0x1fd2428c3790619) (w 0xb0416e48538066 0x11943ea84e5066a 0x17942e285cd0bc6 0x116430386090be2)) (q (w 0xd6417843358992 0x1f5427285a30582 0x17342f185f308ca 0x17c42f2859b0b8a) (w 0x11643038609066a 0x4a40aa43598992 0x78c15685c3047e 0x14c410a84bb0fa6))) (q (q (w 0x128429f83590226 0x195430f86530a22 0x132427184590de2 0x112442745a38e82) (w 0xd64298852f042a 0x1e3406845c38992 0x14ac39d80e10306 0x1cdc2e184970932)) (q (w 0x98429d823f0482 0x1a1c31085a30e7e 0x1d0417d861f0ca6 0x29401980a70de2) (w 0x13442e4846c8b47 0x123c2e0873b0c06 0xb4c13f84fb08d2 0x7240e883110626)))) (q (q (q (w 0x49400a815505e6 0x5b40b5812d028e 0x168c39e81ef08e6 0x19543108033014a) (w 0x1aaa247c74108b2 0x168e37884fb8442 0x168a2e4c3c90e6d 0x96c15b448f891e)) (q (w 0x1cdc10d81130db6 0x187c32984a10b86 0xd3c29445c38de2 0xe0418682df0ff6) (w 0x434033804d05ea 0xad415b81e303d2 0x1954343862104c2 0x4940a145298066))) (q (q (w 0x5b40b5825b04ba 0x1cf40f78473056a 0x14a439f85c3109f 0xbec31080a70066) (w 0x1bc427d848f0e82 0xb7c1a5830c891f 0x54026852b05e6 0x15bc09381a30f1a)) (q (w 0x1dfc045823f01a2 0x1a1c29f821b0db6 0x41c42986f10caa 0x2d405b80e3055e) (w 0x8fa27dc6210066 0x5b409281550392 0xabc27d847302d6 0xcc05b86550562))))))) (q (q (q (q (q (q (w 0x213c2e187408563 0x41c15885290e7e 0xbec3108033016e 0x62c11f42b1891e) (w 0x10a4268852e891f 0x1ce415885a289f7 0x14a60d1823e8563 0x2da2e1c0330d55)) (q (w 0x4a411f484f8066 0x1cfc130852490ab 0x167242bc4970942 0x62411f459d8bea) (w 0x152e2a5800690b3 0x14222e4c5c90d55 0x1cda42dc5030696 0x217e392885d878e))) (q (q (w 0x1aaa25dc2af0975 0x158a430c1130796 0x21722b1c03f0b7a 0x1ce2431c73f0a76) (w 0x44c2d148658992 0x138c288853f0566 0x1f4a25dc6f10976 0x17343008531042a)) (q (w 0x17842ee85f10c06 0x12ec0eb883f0c03 0x1d0437888650e72 0x12ee158872510c6) (w 0x12ec39e853d10b9 0x1cda25dc2b10e4a 0x96c15b83c710c2 0xac625d82b10e4a)))) (q (q (q (w 0x63a25dc3c70e49 0x159c029418f834e 0x20fe10d86da8acf 0x132158c6f10562) (w 0x149a42ec4ad095e 0x114a3e5c5250f96 0x5ec0ea4861871a 0x17562fd85d490c7)) (q (w 0x2e2432c48707cd 0x17942ec48678066 0x144c19d837e8bb3 0x17142fc85b108ca) (w 0x167c2f885fb0bde 0xcd422186070c0a 0x14fc298860109ca 0x1a1430f85110942))) (q (q (w 0xa5c0338355050e 0x1bc432a8687052a 0x1d0439e84c908b2 0x170c0b543358562) (w 0x17343e981470442 0x1aac01983128b3f 0x11cc1c283c905ea 0x13921c2c4bb0e6e)) (q (w 0x11943ea82fd85fa 0x17942e285cd0bc6 0x14c430386090be2 0xac43a084c9050e) (w 0x1e142b744bb88b2 0x171441c86db10ae 0x116429886070be2 0x1d0439e84c9050e))))) (q (q (q (q (w 0x142a2d8c7390562 0x14222e1c50306d2 0xe122e6c37506ce 0x43415e43858886) (w 0x179612d87ee8bc7 0x20e411086db0d56 0xe0418645f98de2 0x3a4169804d0c03)) (q (w 0x167c295846902c6 0xd642f884970b8a 0x4b409d85310c0e 0x194c310856f0416) (w 0xa9c37882870c3e 0x11643a084c9054a 0xa5c033872505ea 0x195434382b1052a))) (q (q (w 0x1bc439c83c7107e 0xa9e221853f0e7a 0x1ce419a84a10975 0x1cdc29d873f0e7a) (w 0x201a153c5b1054e 0xe1439b4335898e 0xa5c033853d06b3 0xa9c32a8687052a)) (q (w 0x17e41ac43858562 0xa5414b8067070a 0xac415386550d0e 0x9fe011827e854f) (w 0x4f2158c3410659 0x840a0413d8042 0x4fe010813e8283 0xbb20a1c0210285)))) (q (q (q (w 0x8c17342ed8046 0xbae01182ea85cf 0x5420aac02f02a9 0x1c408b4151805e) (w 0x5160108144822f 0x2aa0a9c02f02a5 0x1c408a40ab805a 0xcb60ca879e822b)) (q (w 0x7c201ac02b0069 0x7c050407380e6 0x27e00f809e8143 0xe4a04ec01f0139) (w 0x1d41ca41f180ea 0xe1603a839086b3 0xba201bc02b006d 0xc417c42e98046))) (q (q (w 0x8e01187fa85f3 0xb721bfc06d06fd 0xa417842dd8036 0x536013814c85e3) (w 0x772099c0190265 0x5c04441dd80d6 0xe4629c87f88113 0x16321c9c0710f95)) (q (w 0x153c003439588b2 0x12ee2b0803e800f 0xfa2a7c55f007d 0x15b4029403f8aca) (w 0x157e2f6850e80a7 0x16da287c5eb0a1d 0x17ec2c845618c06 0x15b62fd85b88acb)))))) (q (q (q (q (q (w 0x143a2c6c5fb0bd1 0x17cc2be450f8be2 0x16462fa85ac8afb 0x1a2bac5ef0ae9) (w 0x176c25d40078bde 0x14e2de80528977 0x160a2bcc5970af1 0x165c01f45838b2e)) (q (w 0xb60168014807f 0x5202fc05f0029 0xbc00a402b8056 0xc60188014805f) (w 0x5202dc05b0029 0x18d400a405d80ba 0x167e32b80148b2f 0x522d6c6490029))) (q (q (w 0x197c00a45b18c7a 0x16e631c80148b6f 0x522dec6410029 0x198400a45c58ca2) (w 0x17a633680148bb7 0x522f5c65b0029 0x191400a45ed8cd2 0x17c632680148bdf)) (q (w 0x522f9c6550029 0x2403340158cca 0x2e00580668013 0xd2006c00d00cd) (w 0x7401b4035803a 0x7600e802a806f 0x167a015c60b0b2d 0x18642d640678c46)))) (q (q (q (w 0x167e30785b08b2f 0x16e22d6c6270b6d 0x184c2de45b18c1a 0x16e630e85c48b6f) (w 0x17a22dec6290bb5 0x18942f545c58c66 0x17a631785ec8bb7 0x17c22f5c6170bdd)) (q (w 0x18842f945ed8c36 0x5631680148bdf 0x4f2097c12f0f45 0x69c24a413d8346) (w 0x6bc09f45f18916 0x1322f9c20d0416 0x17d61ec840d0be2 0x33a09ec1270279))) (q (q (w 0x68424645f98092 0x112c20485f48bf7 0xde03780368beb 0x180e39483c90d51) (w 0x180c1e383cb0d5d 0x13bc27a848a8c07 0x8400f820c8c17 0x861468532803f)) (q (w 0x1836250849d0eb5 0x1baa307c45b08c9 0x119230cc7010fc6 0x1d7a30dc599093a) (w 0x3f4067460f8c1e 0x187e262847e8c3b 0x183c310c49d0ebd 0x14cc01087e08c1f))))) (q (q (q (q (w 0x117c40646198c32 0x1a9401086a28c47 0x189e42e848a8c4b 0x18a60c5885d0919) (w 0x18b60e681d10255 0x1b0207bc0f70229 0x1be2317c6c7078e 0x87c34f4633893a)) (q (w 0x8b435146358442 0x82a31ac6350d7a 0xc4a31cc09b04de 0x1af231ec36706e2) (w 0x1b4a320c6bb0436 0x1906320821f044a 0x191635f82250dad 0x191411482230d75))) (q (q (w 0x19262c686048c8b 0x148c29382750f01 0x2400580668c9b 0x1492033c689001a) (w 0x107c20e87810f62 0x7e432446518c9a 0x19562d5855a8c93 0x1b4232bc1490c45)) (q (w 0x1a32dc6e9044a 0xe6c2a34007873e 0xf0439a43998732 0x197e1e087408737) (w 0x1b7a330c4c70ef9 0x102c1d946658782 0x19b61b682b08cd3 0x148a344c7810a49)))) (q (q (q (w 0x120214dc5270536 0xdf4272449f893e 0x2401744a38946 0x604246469f801a) (w 0x1c74263871e8d77 0x1cde264871a8d83 0x1e163a684c70e95 0x10c62a885bf0861)) (q (w 0x16fe37184c70dc9 0x1e7e37284c90dc1 0x1b1a3e5c45b0dc5 0x11f40bc47e18782) (w 0x1f8e005859e88fb 0xffe1ff84bb0b75 0x16da2ddc0e50171 0x19dc004800d0016))) (q (q (w 0x1fbe25485148cef 0xf24350424f849e 0x4be254812e8ff3 0x1bea254c0210de9) (w 0x2723fdc6ed0a72 0x1bda403c0dd00fe 0x3f41f3480d8042 0xfbc05e83d4907f)) (q (w 0x20fe41f83e087df 0x215e165830305cd 0x1c72434c2890a65 0x1694178486b8932) (w 0x21be0a387d290db 0x11f21aec24d06b9 0x11643ac41238246 0x21c61e3873288fb)))))))) (q (q (q (q (q (q (q (w 0x21ce166834105cd 0x203c3d14875875e 0x1cfa407c7d30942 0xf0c38a48778786) (w 0x21ee169880490f3 0x21f6202843308a1 0x149a43fc4c70a61 0x9cc3494881882a)) (q (w 0xa6a441c64d0d12 0x112c22b4885880a 0x112e260807100ea 0x1ae036806b09d1) (w 0x1b640287db1031 0x1306326841b1105 0x114422b836703e1 0x193620083b283e3))) (q (q (w 0x114243dc87b075d 0x65c0bc48838226 0x14dc2934197823a 0x22162198884910f) (w 0xf52444c1ed0a0d 0xe3422b488b872e 0x223e16983ae911b 0xb23f8c3870fe1)) (q (w 0x1e2a448c00b001a 0xcc188478b88be 0x1e8631c87a09127 0x15a61b080f10ad1) (w 0x139a44ac0f90155 0x6fc0dd87d31076 0xeba0ddc4c90942 0x144c169868507d6)))) (q (q (q (w 0x1143dc846500d2 0x128403585e10bbe 0x15342b4406988b2 0x67416b80d90376) (w 0x1eb428985150a62 0x1ee43d787a308ca 0x17842ef85dd008a 0xa426484590942)) (q (w 0x6fc17f84e4837f 0x132403484c90942 0x211417e846480d3 0x14bc3038609008a) (w 0x132422c84a100d2 0x774129813280d3 0x15342b185810aee 0x46c19d81b901b2))) (q (q (w 0x145403584e7033a 0x1eb43e9880f0a26 0x1ee442287a308ca 0x181430480450f52) (w 0x132422c84a10c0e 0xd8416082f0837f 0xcdc223837e85af 0x11942ab85ff0a26)) (q (w 0x15442d785a905ae 0x128403584e50ace 0x14c40dd80f108b2 0x14bc1b080690052) (w 0xb720ddc4c9037e 0x21b419d859d0752 0x1ee423285130582 0x6ec2f085df008a))))) (q (q (q (q (w 0x1164250806906c2 0x1a626481bf0a5e 0x111c2d9830106fd 0x3640ce803f06b6) (w 0x1e8c28a806b09ca 0xcec3e687b90bc2 0x10c2e587a90036 0x14bc034846b072a)) (q (w 0x128422c84c9037e 0x11740fb858c8037 0x1a612a87ee8087 0x1a3400580090bb5) (w 0x6ee19882dc80d7 0x113a0dfc7cd0bbd 0x69412341f781e6 0x31c1f342558482))) (q (q (w 0x1341a785228583 0xb5e134826b0d3a 0x148c13b82790f49 0x9e402642dd8a4a) (w 0x11c25f42fd84ee 0x26410542ff8092 0xd6e1b683e6866f 0x111e16d82d50f0d)) (q (w 0x2e405a80f5022d 0x40c07e824281eb 0x12fe0c4848c8487 0x9622a6c53b0a4d) (w 0xc6a12cc4bb0b26 0xf242d845698586 0x160610d86168aef 0xf5414380bb0481)))) (q (q (q (w 0x144a1eac4290a66 0xfac28b45938676 0x10c22d7c2490b3b 0xa7a1b1c53306c6) (w 0xeec18645dd83a6 0x185e1f985168bbf 0x7e2c0801f0c25 0x144a2c0c0cb07c9)) (q (w 0xdd4245461387d6 0x21442dc478787c2 0x1fbe26885308f4b 0xadc15984ff0a7d) (w 0x20ee00d8014901f 0x1302276c4ed08a5 0x152429844c18a76 0x63e00f805d031e))) (q (q (w 0x17ba260c01f0981 0x13042ed83c10c72 0xf042ed45498056 0x8742f648518bde) (w 0x7c01587810a92 0x106c42845498bd6 0x6c4104441b883e 0xac20d804d112f)) (q (w 0xae00f852106a2 0x139416983010f49 0x1824022884508ca 0x7c018801d0c0e) (w 0x17b4130818e8603 0x17ac146828b0b2e 0xc042de84c70a62 0x131c24b845b0972)))))) (q (q (q (q (q (w 0xaf20c7c0150b7a 0x7c29c82710726 0x7b409f82088603 0xc06138830103de) (w 0x14921c9c4b70a49 0x9c429382710056 0x102c1e085ee8057 0xc042a4818e8837)) (q (w 0x68c0c6418f8b8a 0x3a441884208603 0xb401883be8843 0x106c22084b7803e) (w 0x16c02f818f0a56 0xac29d85db04e2 0x37c067402b803e 0x106e00f8780831f))) (q (q (w 0x132290c01f0ab9 0x7c3c8404d803e 0x157600f878c8a93 0x1ec21c8c01f0721) (w 0x7c3dd4597803e 0x1e3600f87d68f03 0x21723c8c01f0ffd 0x7c34947a5803e)) (q (w 0x1a7600f869c8d27 0xba018c01f0061 0x7c02f402f803e 0xb600f802c80bf) (w 0x17d202dc01f00b5 0x7c31345f5803e 0x17600f805c8c4f 0x1a7a314c01f0c51)))) (q (q (q (w 0x7c3fb469f803e 0xa6e00f829a8f63 0x19423ddc01f1109 0x7c3444651803e) (w 0x1f5e00f88908d13 0x1e8217ec01f05f9 0x7c16b47a1803e 0x7e00f82dc85af)) (q (w 0x2c00680090b61 0xd6c1f242dd8ce2 0xe3c29e845686b7 0x14e40f7850a8ce3) (w 0x2400685ea8fef 0x113233dc67b0016 0x9e429347ff871e 0x9ac3c642798836))) (q (q (w 0x1a135c5270a46 0x3ac0264007873a 0x118c2c6439d86a2 0x3ac0d2804c9063) (w 0x124a42ec241048e 0x132442c24507be 0x99402648918366 0x2266104826584c6)) (q (w 0x83410480e71121 0x226e0c584929123 0x8fa44ec49908fd 0x9d420d489f84ce) (w 0x228e04c83b29143 0xf9a2e9c3f90ba5 0xfcc28948a5819a 0x22a624e8466914f))))) (q (q (q (q (w 0x113a455c0cd0489 0x22b603a80710866 0x112a457c32907c1 0x92c28a444b9092) (w 0x19c25088a68497 0x16433888ad0d2e 0x104038805700aa 0x14c234bc44b0d32)) (q (w 0x145a267c4cf0522 0x20ac1d5484987fa 0x2e405b80850776 0x1be03a807100de) (w 0x1bc19985fd0d2d 0x1a0c03383f3072e 0x1041e1844f115a 0x1c402b805500b2))) (q (q (w 0x112c34c882500ea 0x1232020c82d0cfe 0x1a1a02ac18d09c2 0x1060208057908e) (w 0xbe202cc4ab0a45 0x4940a14067859e 0x822037c16d02d6 0x119c1248071825a)) (q (w 0x1d624e845b1012 0x15a042c8370a61 0x106020868d0782 0x15e22e811b08cd) (w 0x46e22c888f08c9 0x16320a1c00f0141 0xc3217cc55b0732 0x99c29543338f9e)))) (q (q (q (w 0x112e22c85d28757 0x83222ec24d0a29 0x132c43645d38132 0x19fe005869e8997) (w 0x17b22dac0410b69 0x1040058009001a 0x2400685ac8d07 0x22522d6c0410016)) (q (w 0x49c18046878102 0x19e1b58066824f 0x6ea091c1990245 0x117c40941998586) (w 0xc0622d889c8377 0x137626e806509bd 0x137e02080dd0099 0x19fa30dc47b0c35))) (q (q (w 0x5aa33fc1d10082 0xcc0b6468d8066 0xc4c1a382ea8d2f 0x242f446998622) (w 0x17a6020800b001a 0xf84070834d0849 0xd6234fc27f07d2 0x11923e7c365067e)) (q (w 0x243eb481388b2 0x20406747d78082 0x1b540fc86d28103 0xdc61b885b4904b) (w 0x1dea415c3150f2d 0x6c372482d9066 0x211e08584509067 0x85e14681f9042d))))))) (q (q (q (q (q (q (w 0x20a436c37909c9 0xf14350488f81fe 0x22760f682bc912b 0x1152285c4730a15) (w 0x88436948ad8226 0x1a36239868c9163 0x912459c4d10dc5 0x3ec1f248b5818e)) (q (w 0x3e404048b78206 0xdac167832a8103 0x10413c852281f3 0x104417e868884f3) (w 0x632344c041081e 0x22e6249848b039a 0x20f245dc40907cd 0x13229ac5351046))) (q (q (w 0x208e0208413082e 0x1f8e020800d0fc5 0x1232275c4eb09d9 0x842276c0410836) (w 0xa0245ec1b30362 0x1e84140c1af01d6 0x1e860208337041a 0x22a2132c04104c9)) (q (w 0x2643d048a988b6 0x1034204804c917f 0x10420d48c18082 0x148602085208837) (w 0xd2026c0410099 0x1042a440358082 0x1576020855c8a93 0x165a1c8c0410721)))) (q (q (q (w 0x1043c045978082 0x1e36020878c8f03 0x1e923c8c0410f21 0x10434947a58082) (w 0x1a76020869c8d27 0x22006c0410019 0x10400540098082 0x189e02086268017)) (q (w 0x1ec2314c0410c51 0x10414d47b18082 0x1eee02087ba8537 0xbf2328c0410ca1) (w 0x10416b42fd8082 0x7e020801e85af 0x9aa260c0410981 0x10444c426b8082))) (q (q (w 0x224602088909133 0xe7242ec04110b9 0x104450439d8082 0x228604683b28083) (w 0x124c0e684d90fc5 0x136c00448c38916 0x83432048c589b2 0x97c12e804c918f)) (q (w 0x232e27e84509193 0xbf20c3c1870015 0x149c29188cd896a 0x234609b8208919f) (w 0x155626885550c45 0x234e11582210dd9 0x234c353821d0d45 0x31c191804c8d4f))))) (q (q (q (q (w 0x132469c3e507c2 0x6d2137c26f04da 0x82a46ac4ff09ea 0x69c11f48d7812a) (w 0x236e17a83be91b3 0x1ca46ec8230765 0x202439641a98352 0x15d42a748df8e62)) (q (w 0x2400685c48aeb 0x148c466888691c3 0x23360e28506910f 0x1aa61e283c30d51) (w 0x1bc2471c1e302c9 0x4ec10848e58ee6 0xd3434e82fd11cf 0x23a63b980990766))) (q (q (w 0x235a475c34d04dd 0xb4246bc04d04de 0xb7c18788ed867e 0xd6c15883e6861f) (w 0x9de13b839291df 0xe4e1a3834d08ad 0x2382446c53d1119 0x10cc3a848e18016)) (q (w 0x14f445648f18782 0x22d613288b4915b 0x23ce02683230c4d 0x234c02f834d05a1) (w 0x1efc21e8373019a 0xdce19181830316 0xdcc46983510915 0xdce1918183087a)))) (q (q (q (w 0x342d6883b0bd1 0xf9c06580cd11c2 0x23cc24583510836 0x62c024832306e6) (w 0x176a1b9c1830312 0x17a414385ef0fd2 0x2174470800d0012 0x10cc21f855d0bea)) (q (w 0xfa41f38497084e 0x1efc0c4818b0916 0x60c1b9804d018e 0x25c1e482dc86e7) (w 0x241e085ef0766 0xf94219843f00d6 0x1d9c36945f5818e 0x23ce11187208fd3))) (q (q (w 0x1cf247ac3c10e99 0x23de3a0873b00da 0x1d843b2806d0eb9 0x23ee21e83e091f3) (w 0x151247ec01b0e91 0x23fe295852304c2 0x1192480c27f11f5 0x6d23edc5330fb6)) (q (w 0x11dc14f813503d2 0x31c026806500c6 0x8f411c88fb063a 0x15543ab48fb86b6) (w 0x1b9a481c7650eba 0x86636786fd0432 0x1902482c04508d1 0xefc1d980ab0132)))))) (q (q (q (q (q (w 0x1d5a055c063001e 0x2aa483c75d0fde 0xc741b582e708e6 0x23ec480801307c2) (w 0x33c1f340ab887a 0xbac13f804906d7 0x2ac0318013001e 0x24062cb852a91f7)) (q (w 0x1f7a484c8050eb9 0x183423247df83ea 0x242c48487609217 0x33c06e83b29213) (w 0x18c007835b1217 0x33a055c8fb0156 0x3c1b5435b81ba 0x40c07d83e286d7))) (q (q (w 0x1c8a1b5c36b07c7 0x14cc47dc6d10452 0x109c23485c10f5e 0x23c43a0490d8b32) (w 0x17043d78533121f 0x141a488c42708d2 0x1f6429949138a7a 0x9fc024836a8fb3)) (q (w 0x12321b5c01305d6 0x1e2a48ac1d30396 0x183c0a485c10f4e 0x1d643af87630dfe) (w 0x24420a4c6d10eca 0x4aa3c5c75f08b6 0xa1c44d890d025a 0x1c8c10e86fe922f)))) (q (q (q (w 0x246e09689109233 0x1664143891702ca 0xa540c285b51136 0x245e081800b038a) (w 0x18343ae84990ec1 0x181c0228908923b 0x16640a489098a66 0xc2448b83e08293)) (q (w 0x4c169827f05d2 0x4aa1b5c36b0156 0x242c4774917830a 0x2454030836b001e) (w 0x247e1e486b89217 0x2a490c21b0dfd 0x242e05588b71216 0x141c491c4330a85))) (q (q (w 0x249e1738347124b 0x249e49384730c89 0xb9402681350369 0x228c493814908ea) (w 0x4c14382d30d4e 0xa540e281cb03a6 0x109c06388b70016 0x14ac05582b107c2)) (q (w 0x242c1b588ef0472 0xdae09c81b48293 0x22dc00589150291 0xb2c17440ab8156) (w 0xd1c28341498606 0xb4c48d82089217 0xbb248dc599050e 0x17e2493c307068e))))) (q (q (q (q (w 0x17e617482ed0022 0x1cea494c60f0ec9 0x1d42495c72d0786 0x24be3a0892d8782) (w 0x24c639f83c10e9d 0x1d64310844b0ea1 0x112e3a087330eca 0x1d82499c60d0a29)) (q (w 0x112a401c75d1006 0x1902225c5991212 0x11cc49182a51236 0x7140e989270a0e) (w 0x23c22fcc0610bf2 0x23e430685990fb6 0x1fc1ad48f1884e 0x246e49086e89213))) (q (q (w 0xb4c478c8f111ed 0xf842fc8427050e 0x2022fcc27f07ce 0xa9429540df81be) (w 0x17e62fc82990f62 0x1ec638283c10e0d 0x17e413f83e30541 0x109c219844a8bf3)) (q (w 0x11cc486444b924a 0x243421388f0921b 0xb7c02681b5025a 0x112e49382d30896) (w 0x112a3b3c7670ee1 0x8e4063805d0a56 0x7141f383e1019a 0xa1c0e982950396)))) (q (q (q (w 0x112e2fc827f0156 0x522fcc27f07c1 0x3400485bd00da 0xf84213843d11c2) (w 0x11cc10f87e28ee3 0x34004867b05d2 0xb4c3b885f9087a 0x112c055827f07c6)) (q (w 0x17e648483b28897 0x1dc622588ef01f6 0x23c618383470709 0x16f422d849d0fb5) (w 0x22cc37045bd8bd2 0x22ce43887508fb7 0x243615882cd00bd 0x16f6470800d0b79))) (q (q (w 0x23c42a1850708e9 0x71402e82e10866 0x22dc14f85dd00ca 0x24341f082390a56) (w 0x1dc405588ef019a 0x10f42de444b8896 0x112c14a85bd884e 0x8e4295890d07c2)) (q (w 0x22dc3b888ef019a 0x112e055828705a6 0x177638e87ef0e35 0x1ba23b8c26f041d) (w 0x195c36745bf8b7e 0x195e3ae86fd0eae 0x2292450c8a10c05 0xf821b6c00906da))))))))) (q (q (q (q (q (q (q (q (w 0x122a486c5c7121a 0x14cc48d492583a6 0x112a49ac9050c0e 0x17e41f24937922a) (w 0x24dc45b82a09273 0x74c3bb805c9277 0x10cc1e0806a927b 0xdd400685ef00be)) (q (w 0x22941f0893d0916 0x112c055827f07c6 0x171c25b406b9276 0x24ec22580ab115e) (w 0xf9c11e849287c7 0x974442493d90e6 0xa7c2fa804d0306 0xb94170836d00be))) (q (q (w 0x24dc22580ab127a 0x1ac45b893b07c6 0x2ae132820e80d7 0x38607080fb019d) (w 0x1f343dc85131005 0x112e2cc855287c7 0x8c00880e107d1 0x18d22a9c06b04fe)) (q (w 0x112c30684730172 0x10cc21280e901ca 0x56448845f587d6 0x11cc3ab86cf0aaa) (w 0x1d743b288f908b6 0x17d621382870bea 0x154a442c43d0019 0xbb418482d30bea)))) (q (q (q (w 0x1e2a2a9c06b069a 0x165c0da812d0fb2 0x7140e582870532 0xa842ae84270b32) (w 0x3842a983e90206 0xb4c13f80230022 0xfa2070c06b069a 0xa6603180fb0562)) (q (w 0xfa21f1c91d07c5 0xa822a9c3bf0102 0xac407f878b80ca 0x215c2068553077e) (w 0x1f6603580e1069a 0x233245bc26f0415 0xa742a188cd83a6 0x4b409d8934853b))) (q (q (w 0x72c44482a511aa 0xb9c23c800d03a6 0x1664478829d1182 0x10041a68103087a) (w 0x38420587d9084e 0xa96169828700d6 0xa9423988b70c81 0x102c1d6834d053a)) (q (w 0x1ac070840111e2 0xa763ec8103087a 0x1143d785331251 0x23e428985fd0bee) (w 0xa1c169829d123a 0x1ac070840b07d6 0xa82070c7d9084e 0x215c1df80ff122a))))) (q (q (q (q (w 0xa76070806b069a 0x40c1ec89250541 0x386070806b053a 0x17214ec3750019) (w 0x18c3c542a58256 0x1d043f787388f17 0xf1c3a747d98e76 0x132488c73111ab)) (q (w 0xc9c2704925880e 0x60c2468493126b 0x8c0354937922a 0x3fc08183be9277) (w 0x150c466893d853e 0x215c49d840b0802 0x1ac1a682e7060e 0x250634383be927f))) (q (q (w 0xcdc0d1824507b6 0x250e460825d0156 0xd3442b893f0c82 0x1ac49d83ad01c2) (w 0x19447888cc927f 0x33402e829e91e3 0x68c09c82450196 0x11da4a2c2650156)) (q (w 0x40c14c493f927e 0x251e23982e68533 0x24743f4844b11e5 0x1d8c42087648fd3) (w 0x251449b87e89083 0x1fa620588c107d6 0xf8c2258605120d 0x24dc48e85991236)))) (q (q (q (w 0x102c1f582871286 0xb4c42b87e91182 0x24fc4a383ad01c2 0x1fa6035893b069a) (w 0x24543bb84d90019 0xc2416981030bea 0x1fa4035834d05da 0x8a43bd86ca8beb)) (q (w 0x1e9c2ff85dd0cae 0x11a42e085570f5e 0x24f40e281b5025a 0x23ce47d8599050e) (w 0x8f447988ad1281 0xddc00642398472 0x1343c4823891e7 0x1a7c1f48407047a))) (q (q (w 0x11cc1f582d30bea 0x1fa416682cb124e 0x1ac1a682ed01c2 0x177411487e08473) (w 0x11a42e087af0fb2 0x6d40968599125e 0x24f414381cb038a 0xb2c169839104d2)) (q (w 0xd3417684730fd2 0x384035855d080a 0x60c24945f58472 0x8e42ae85f50fb3) (w 0x1fa416680e100d6 0x150c478829e8473 0x8e4200840b0532 0xf1c3a8429f80d6)))))) (q (q (q (q (q (w 0x23c61e386f48beb 0x1f6c10d89078dde 0x22cc48286070a62 0xfa411e81b5025a) (w 0x10042cc89430b7a 0x97414a82870816 0x11e40f5829f1182 0x3841a682d30532)) (q (w 0xb2c16680130022 0xb8403588c1075a 0x23043ec87e90472 0xb34070806b0472) (w 0x18143e442398fd2 0xf8c3ab87610eca 0xb4c48e85990896 0x1ac11c83eb050e))) (q (q (w 0x10142a28524853f 0xdda2dec55d04d2 0x16f414a800d087a 0x38414c829f09ba) (w 0x8e43f482cb059a 0xa72035c06b124e 0x1ddc11e83e90206 0xa661668493122a)) (q (w 0x8e403582e108e9 0x1ae07087e90532 0x3860e581c50369 0x1d6a11cc43506ed) (w 0x1d4a14cc75509a2 0xa6614c84c9098e 0xa7628b877b0d21 0xa7e39d83c10e95)))) (q (q (q (w 0xac2165c4ff03a9 0x16f61f0893900c6 0x114234812d118d 0x1bf2348c29d0bfa) (w 0x8a3a9c6cf043e 0x2406747778802 0x1fa620580228f93 0x24de38582890e39)) (q (w 0x21cc173834d07c1 0xfac1d686909277 0x1d4c2cc82d30b7a 0x1a4634f893b08e6) (w 0x1d4e1f085bd04fd 0x1df2348c6910eee 0x1d5c3ae86fd09a2 0xc1c226475d8e1e))) (q (q (w 0x24a43bc877a927b 0x19023bcc75f0eca 0xeb417286350f42 0x1e8649d869f0b7a) (w 0x1e8429e87771279 0x1a46348893b08e6 0x1e8638183c70e0d 0xd3445d88a10c39)) (q (w 0x21cc17382e90092 0x20403f80b49143 0x9fc02483e70c3a 0x22ee31a802305d6) (w 0xb9432088bf1145 0xc2423986351176 0x1912450c6911142 0x10cc45048bb8422))))) (q (q (q (q (w 0x1fc33446918d22 0xba41f380490c3a 0x1fa43a9887305ce 0x3f448448a18d22) (w 0x24f647786691253 0x1f2429184ef0595 0x1ac0a880fd087a 0x1874007819108e6)) (q (w 0x12c13f83e70092 0x1d4c450893d05d6 0x209207ec6910fd2 0x1aec02d41f383e6) (w 0x24e426f807f0597 0x89433b469187ca 0x22e2412c0090fc6 0xf9c30e88a1801e))) (q (q (w 0x12402583e11173 0xf9a49fc2eb04fe 0x167a4a1c3e11252 0x13435d85ed0452) (w 0x1724a2c09b0126 0x636026818d0122 0x61c0c6817d1049 0x1a0a0c6c48d128a)) (q (w 0x136c46287e30452 0xc9c172818d0fc7 0x11e449f83b31286 0x9fc245418d81fa) (w 0x37404083be904b 0x9fc1d9843f07ca 0x11e4181818d107e 0x2516165804c831b)))) (q (q (q (w 0x24ea061c0c30192 0x12402583411172 0x3f40c6894708e6 0x17ee2fd8506831b) (w 0x150c2fd84d90fc5 0x17ee2a185fa8fc7 0x20a4a4c1810925 0x3241f481018202)) (q (w 0x4aa4a5c94900b6 0x19142f9813902a6 0x1842fd894b0912 0xb9c4a383070fc6) (w 0x8c1d688c10eee 0x4e607e818d069a 0x18d20a9c1870919 0x3f441286411146))) (q (q (w 0xb9e10f867a831b 0x231426c800b0b3e 0x63607e818d09b6 0xeca2f9c24d046d) (w 0xd0417485fb9286 0x6360c6894708e6 0x190404d80931289 0xc8c4a3827f0766)) (q (w 0x1f8e07e818d107e 0x9bc026836b00b5 0x19041d9809b0126 0x251c3f184f30912) (w 0x63441f832304fe 0x1dc20c6c13901fa 0x23041d6848d0346 0xad20d1c34d0046))))))) (q (q (q (q (q (q (w 0x3f403581a309de 0x9bc01188c103da 0xd344a38641069a 0x13b209cc139031a) (w 0xbf4073827b034a 0x13bc41282e50cd2 0x1fa402c83910a56 0x3f607e84790272)) (q (w 0xd0417489430cd1 0x1fa407e894708e6 0x24a41d940fd8272 0x11da09cc5bd11de) (w 0xf0437a418d81fa 0x1d3213dc6f10347 0x23e448783c111fa 0x10cc2dec42711ee))) (q (q (w 0x19a6169827f07c2 0x3dc35381e30575 0x1c8400d871e81ef 0x6c37d47718e36) (w 0x209609d82088fc7 0x1d72334c1390cd1 0x16641f186050896 0xb4c33483eb0ef2)) (q (w 0x12321f1c0fd123a 0x184270444b82fa 0xc9c1d989390d22 0xaec353466987c2) (w 0x4563eb811503be 0x18405484e10595 0x1a4609a812a8597 0x1d763a783c90d6d)))) (q (q (q (w 0x1a4402e80a50229 0x1f5c0be848d03a2 0x154c1df83270596 0x1ac334840d1182) (w 0x11d434f82e50606 0x3f41f1818d0a7e 0x2c2ac8014822b 0x5600485e90b5a)) (q (w 0xb2e37d821b0dc9 0x22e22acc14f0255 0xbac13f80490096 0xae435346698046) (w 0x71e02e8153038e 0x38c0e3800b00a9 0x13404b80e70122 0x5f42ac805c80ab))) (q (q (w 0x2c41d88e08123 0x2102071c5e90b5a 0x23407b41c788fa 0x12340e8869100ba) (w 0x38a07bc04702fa 0x3dc02a40e38012 0x124a02ac43d01c6 0xecc46083d902fa)) (q (w 0x19a4172806b00aa 0x1c2202ac43d01c6 0x8438640f7901a 0x3de07b84c90df6) (w 0x11d408a853f00a9 0x10fc07e83e3031a 0x89c3514055822a 0x24e413f41158436))))) (q (q (q (q (w 0x63602a877707c2 0xf8e24581cd0925 0x63602a84330319 0x24ec1f2830703ed) (w 0x1543bb818d086e 0x1be403686fa80ab 0x11b44148708831b 0x181c30287a90aca)) (q (w 0x51c14c818d0a5e 0xab413881d51236 0x148c29585450492 0x1664213843d0f92) (w 0x3c0c884dd0176 0x12402583e7019e 0xb4c49e82eb04fe 0x1fa43a980fd00d6))) (q (q (w 0x1fa43a9843300aa 0x1fa449f40bb80aa 0x1f603e802c8323 0xb9429189010a89) (w 0x1fa407e84750322 0x33a0c8c0bb00aa 0x12402583e71142 0x1543f482eb04fe)) (q (w 0x19fc0b2447d8176 0x6bc0d2847709da 0x21cc02683090356 0x19344a180e70646) (w 0x11f42958939086a 0x1fa407e80bb0322 0x7dc1f240bb80aa 0xc1c2918545086e)))) (q (q (q (w 0xc8c439852b0b2e 0x2ec031883f0562 0x15602a87e901fa 0x5e205dc5750265) (w 0x3f611b8235037a 0x13820bcc03502c9 0x646246867f054a 0x6ae193843507c1)) (q (w 0x10cc1f280df077d 0x7de39b871e81bf 0xa9637482230e45 0x1e1a095c1870255) (w 0x25c46e4187864e 0x11f604b83b28613 0x3cc27784f108a5 0x14fe21b83e50186))) (q (q (w 0xa2638482890e35 0xefc088808107c9 0xc1c1818433089e 0x15d613782088ab3) (w 0x14cc49b84d10511 0x1ce41e087488513 0x19a621384508bd3 0x242239bc43307c1)) (q (w 0x250c47782b100c6 0xac6264847080c7 0x17402f805b01c5 0x122c1f184e088e3) (w 0x1e1e48b800a8eef 0x1fa63c3814f01c5 0x1fa2406c27f0e6d 0x4dc1f0883f087a)))))) (q (q (q (q (q (w 0x9fc452847708e2 0x141a41dc0550756 0x2c3c3862d0386 0x1b3c11487209083) (w 0x2046408861a9143 0x92412d829f1142 0x10f40058185047e 0x214444d83e1107e)) (q (w 0xb4c406883b08e6 0xba4035827f114a 0xa7e01180550756 0x13411f817f08e1) (w 0x26c23a82e504ca 0x8b42cf480d8126 0x13411f817f0b62 0x228c172847304ca))) (q (q (w 0xecc40680930136 0x16c443987368b63 0xa7c02a83ab00d6 0x5fc2bb85da8b63) (w 0x15de132804d047e 0x16c42bb82e50c05 0x228c1d9809b0126 0x15de02a829f00d6)) (q (w 0xcda2d8c49d0e39 0x14a4055480d84b6 0xeb4460852984ca 0x1ac14f8577069a) (w 0x62c123429f80aa 0x1c6c14586f68aef 0x57e0af81d48517 0x20ee371821b0df1)))) (q (q (q (w 0x132450c21b0bd5 0xf841f28341018e 0x1d041e286b89173 0x228645085b691fb) (w 0x24343368917914a 0x20ea486c055053e 0x1da210cc2191022 0x22e40bf823f04ba)) (q (w 0x183c14c852e9253 0x17f42fb80450f5e 0x24de21e800a8c1f 0x9240c2c23f030a) (w 0xb4c47c860f1266 0x10cc47f460f884e 0x24a4336883f0c1e 0x1ac02a829f121a))) (q (q (w 0x8fc12e86448c1f 0x22e4239817f1253 0x243414f806b1276 0x231a45cc60f00aa) (w 0x51402682e50142 0xf9c063800f04ba 0x1e1a0a2c6450cda 0x8fc42a813d087a)) (q (w 0x24340358479028a 0x15445c866d107e 0x20443b2413d853e 0x4b442041458ebe) (w 0x13bc2978607120a 0x2c0a781d50986 0xa140f78145087a 0x1ac16982490476))))) (q (q (q (q (w 0x20fc213890d0b32 0x22e433683e7018e 0xd1c025829f00aa 0x614307813d128e) (w 0x19b441f890d00d6 0x7520c2c0551172 0x13bc27f8937029e 0xba429582d70476)) (q (w 0x20fc0c2813d08e6 0x1ac45c866d07ce 0x4f6307890d00aa 0x234c0c1806b1251) (w 0x61614f813d00aa 0x32c2e381af0321 0x6144a3823f0306 0x234c1a083270306))) (q (q (w 0x15403583e107ca 0x8ec2494185827a 0x8942db419187ce 0x896452883f1186) (w 0x39c450810106d9 0x91c0c18189009a 0x4060c883df0aee 0x894142c3df0481)) (q (w 0x4f402a829f00d6 0xd0448b4225830a 0x123c11282d7928e 0x4f402a829f00d6) (w 0x13412f8644844b 0x6441ef82470306 0x15da123c1910682 0x91a12fc89b07be)))) (q (q (q (w 0x15409e8185053e 0xa7c16b822500d6 0x15409e818504be 0xa140c2422580d6) (w 0x61c3bb806b00aa 0x402112c225027a 0x61411281910682 0x4f402a829f00d6)) (q (w 0x27604e83b28203 0x1143dc89331005 0xa6429786070c0a 0x3209ec599028a) (w 0x61641f818707c6 0x5ec0e6890b0099 0x6464648644830f 0x7361b383750a0d))) (q (q (w 0x340f282b50ed1 0x89623c806b087a 0x24aa123c8c90ed1 0x91c17189311022) (w 0x61416982250492 0x10cc08082cd107e 0x7340d0823e844b 0x5ec0f081b484bf)) (q (w 0x4c0a0825f001a 0xb7c239804d0322 0x20fc063806b044a 0x50608082cd07ce) (w 0x24ac1e188110e7d 0x14bc30287b911be 0xd1c17185070986 0x8fc1248265028a)))))))) (q (q (q (q (q (q (q (w 0x10f400681e5030e 0x109c03582d308f2 0x6840e6800c830f 0x134132823f02f6) (w 0x1ac0a0818705be 0xf9c41f8185018e 0x1afa0a0c101059a 0x1dbc0c3c21d043e)) (q (w 0x6860bd88848323 0x57e0bd815f0369 0x86c0f2c3c30ddd 0x12741fc8834844b) (w 0x1b8c3ed86df0dce 0x109c29e82a7044a 0x68402642259246 0xf041e1872884bf))) (q (q (w 0x248c29e82a7050b 0x97c16f82e308f2 0x11e212fc06b047e 0x232416f82e3044a) (w 0xb4c12481450ed2 0x51c4088902828b 0x10f4006892b03aa 0x51413282df05c6)) (q (w 0xb4c12f82490476 0x13bc063842700d6 0x20fc1f3814109fe 0x50608082cd030a) (w 0x13412481a1047d 0xb4c23a82df027a 0x31c41f842700d6 0x404166818507ce)))) (q (q (q (w 0x506295813d8282 0xeac0a082610ed1 0xa24297413d827a 0xae40f3800c8283) (w 0x516407853d086a 0x1874024813905d9 0xb340c283e70022 0x22ea09cc101027a)) (q (w 0x51409c8473027e 0x20fc0c789430026 0x4430e80db008e 0x40409e82cd07ce) (w 0x78c159413980d6 0x11dc4078435001a 0x4430e80db031e 0xb8422b85bc828b))) (q (q (w 0x5142a08475060e 0x20fc03582d30272 0x4430e80db030a 0x40416683e7027a) (w 0x4e6142885e81b7 0x14aa0a2c21f0de1 0x36c1f3883f031e 0x4041668011027a)) (q (w 0x4f6465844e81b7 0x40416680db07c1 0x4060f382b881b7 0x61611f81c10569) (w 0x63e21e843f0019 0x1541a683db10b9 0x63a0d0c0db00d6 0x68406d83d907c6))))) (q (q (q (q (w 0xf6c0358254831f 0x1be20e0c0db1182 0x756126821b1022 0x7543ed882d0dc5) (w 0xb4c45987a11222 0x235446f41d5884e 0x50430287b9053a 0x4ec108824904de)) (q (w 0x87c483422588f2 0x894459423b8c5e 0x109c1a683eb03aa 0xeb40d082e1031e) (w 0x36c200840b1182 0xf0c39c41c18382 0x84432041d58e56 0x4c1768473027e))) (q (q (w 0x3ac07480470342 0xd340e08433084a 0x1e14297413f81b6 0x144c2fb87af0782) (w 0x23dc48e88f90ef2 0xfac1698433027e 0x7040c780db084e 0x61c3b687fa827f)) (q (w 0x11cc1c88645003e 0x138c0e0834d05da 0x1d2a00fc0db027e 0xf04487874d00da) (w 0xb4c21388f7084e 0x4fc00f84050382 0x6d200fc18f01b6 0x95209fc1ed1192)))) (q (q (q (w 0x60c460849307ba 0x92410c418f9182 0x12dc3ec817f047e 0x251c42e80cd07ba) (w 0x1ac1698055053e 0x36c1a6840b1182 0x5ec47941a1803e 0x8fc27e84ef02f7)) (q (w 0x7060f588c9056a 0x84639683c70e95 0x7043b4813b0155 0xfa42a984790196) (w 0x215c0d082cd05c2 0x103400f834d00d6 0x2ae06d88c1075a 0x1f5c0bf814f0d21))) (q (q (w 0x32c1df847106ee 0x137412a80cd07ba 0xc1c1708055031e 0x2ac42b847508ee) (w 0x230400f834d00d6 0x23ca02ac0db0816 0x8e2055c50103c2 0x218c006417f870e)) (q (w 0xfa406580ab02fe 0x1c0440086ea8157 0x5fe38587110e12 0x1edc05785290c81) (w 0x11cc0a880ab09de 0x2ae1f486870026 0x77c0af8263048d 0x11dc26e8377001a)))))) (q (q (q (q (q (w 0x215c03583bf0156 0xfa406582ed124e 0x1a7c203804d0fb2 0x15413f82eb003e) (w 0x215c2a980db069a 0x7c34f840704fe 0x2ae06d834d00aa 0x1494277817b047d)) (q (w 0x9a4493885700d6 0x2ac1f480cb0aba 0x36c1a682eb003e 0x57a0a8c05504fe) (w 0x13741bb800d03be 0x1f64065815108ee 0x249c42b806b04d2 0x7c05583e90aba))) (q (q (w 0x9fc06d834d05d6 0x104442b855300aa 0x36c1a6801f0156 0xfa200fc05504fe) (w 0x4f202ac00d0196 0x10041d7406b8226 0x36e14a81008157 0x40619384d90915)) (q (w 0x21620a8c4031249 0x136c25f415f922a 0x63e0a888d282f7 0x10920d0c15108a1) (w 0x23040a880eb0686 0x171c12a824107d2 0xc7c02641c1819a 0x77e1f283e1018e)))) (q (q (q (w 0x12da0f0c113089d 0x54409c4219863e 0x86402642259182 0x171c1f283e1018e) (w 0xbcc1684219844a 0x91e46083b68473 0xf9212ac7e70a61 0xfe43a8425f9182)) (q (w 0xa2612e88d884d3 0xa761f384870489 0xa7e37783c311c9 0x8ca15cc4011145) (w 0xf9216bc24d03ea 0x26c12342e9818a 0xc1e45686b8848f 0x1bba18fc8390db5))) (q (q (w 0x1bd21a1c6d90436 0x10041b6c6df0436 0xf1c1e1831f075e 0xf2c35143758686) (w 0x10c21ecc6ef053e 0x10cc1df43db8782 0xf7e2ec860887bb 0x1bea0bfc82102fd)) (q (w 0xeda212c70d0efa 0xf0c38244878126 0xe3402644bf8e06 0x894228844d0222) (w 0xf2c39244fd8a7a 0xc227fc6a90d56 0x20ac1f0450185e6 0x17543dc877b07d6))))) (q (q (q (q (w 0x22b2292c4d10866 0x5442264529871e 0x16f620087fe8aef 0x13d4307c01f075d) (w 0x18be08987b68c3b 0xb1e1b082c705e1 0x1d63e687b900e9 0x564322c8a90cad)) (q (w 0x8c424246578c46 0xb1c178855f058a 0x15ac2ca85a70526 0xd8401480f100a6) (w 0xc6c2c885a480a7 0x1e4c24f82c505e2 0x14e1b08053037a 0x11141d480d907fd))) (q (q (w 0x4bc3bd88090676 0x1ee43d686fd0c36 0x4be10f83cd0f9a 0x17042ab879500a5) (w 0x18140dd87ef0cae 0xbec1e6812f0b96 0x87c11484d10b32 0x1143d4864480a7)) (q (w 0x14bc2aa860702b2 0x19e4029412f89a2 0x1bb2029c21f025e 0x8a410f80530722) (w 0x1fbc10a86bc80a7 0x1d42e586050c46 0x61c35e412f8d9e 0x4be097839102b3)))) (q (q (q (w 0x3641af86550ad1 0x20243cb833b033a 0x11441688a90c36 0x18142ea87b90c0e) (w 0x14c09740d98a5e 0x1bda029c64108f2 0x14dc443412f843e 0x4bc3644187880a)) (q (w 0x129c232405380a6 0x87c37c412f85b6 0x7a029c0530d96 0x21220dec2d3104e) (w 0xc8c1a9423184ae 0x129c2c9881284af 0xd4a149c7b90f9a 0xb1e25683230806))) (q (q (w 0x68216dc1830099 0x22220d0c04d0222 0xe3c29e81a1095e 0x136c08582dc8343) (w 0x684456845509b2 0xb1a0d0c38f0a7a 0xb6a18dc4ad003e 0x994120823f018e)) (q (w 0xc6c0d086ec85b7 0x87c1168433071e 0xcee02984790452 0x51419d821f0345) (w 0x56615181588347 0x1afc1e284330341 0x1b0c1c7831b02b2 0x11e40d186c30fc2))))))) (q (q (q (q (q (q (w 0x14dc02c415980a6 0xbf42954059880a 0xedc061835a8343 0x30e1f288af090e) (w 0x56432087730c69 0xf2435841a3803e 0x230404d83b28677 0x12bc3d2864106c3)) (q (w 0x14e02981590346 0x234a0acc3290471 0x102c1d741a39182 0xa76132829c8723) (w 0xea60c1813b0369 0x16dc222c2230bd9 0x98c0f583a8890b 0xb1e1c682c684c7))) (q (q (w 0x16e21d4c263031d 0x6d445581350786 0x129e43b8730893f 0x127e464849f054d) (w 0x1da22aac17b0015 0x60c0f58789093e 0xf0c2f7449f858e 0x127c0c7455f8b72)) (q (w 0x109c02984730752 0x22d402643a9803e 0x4040bd8054893f 0x223c00440558652) (w 0xea409c45918382 0x2721d4c05308e6 0x14f412e82bd0226 0x1114200826303d6)))) (q (q (q (w 0x32c13185550b6e 0x6ac2e388d3018e 0x109c02a84010f66 0x176c1e385b8813b) (w 0x2340aa8178888b 0x150c1c288cd0b22 0xfa412e81af064e 0x111406681c11156)) (q (w 0x7ac0c1804b00aa 0x1da20bcc4270346 0x12c0bc8135027e 0x109c0d182630306) (w 0x1cac1e38748827f 0xea404e813e82f3 0x4e204ec05308e6 0x27425781a3031e))) (q (q (w 0x276213805308e6 0xbe00e802f02c9 0xefa09fc07f041d 0xc9c03380090152) (w 0x5f4017813f07d2 0x109c40f81b50302 0x1152054c13b03d6 0x189c00684f101e6)) (q (w 0x5f4080860b07d2 0x207c05481b50652 0x4ec0f58047084e 0x2a60298473094e) (w 0x3ce25b808b0419 0x1aec07983290be1 0x13fc14f877d0986 0x2a42fb87af097e))))) (q (q (q (q (w 0x109c02984730276 0xaf2054c01f013a 0x5f627f813f8226 0x11cc1f580a906e9) (w 0x112a054c01f00a6 0x32400481c1918a 0x113212ec3e50356 0x1aec14fc4ef09e2)) (q (w 0x7ac09d825d005e 0x6d2017c427115e 0x121409ac1350302 0x33c1f241b584fa) (w 0x42c00540cf80b6 0x40427884db08a6 0x6d429e80cf0d76 0x109c45781eb008e))) (q (q (w 0x3240e087c8819f 0x109c06783e50356 0x274029802f008e 0x14c23981390152) (w 0x22bc29f85f8805f 0x2a602584010f66 0x11cc064c7730c05 0xdb2067c0a9003e)) (q (w 0x6d61a181ab878e 0x2a40298473019e 0xbe213809d005e 0xca4168881b0c4d) (w 0x2a629e87b4813b 0x4f2067c4db02a5 0xa7c0808153020a 0xb1c02684730abe)))) (q (q (q (w 0x109c0a888af003e 0xb1c0a8804d05d2 0xbc09c801f084e 0x2a082c05308e6) (w 0xec2067c101019e 0x97c1f0832309be 0x7c21381051182 0x15dc09c402f805e)) (q (w 0x21cc1db4101884e 0x230412f83e101ba 0x109c02984730202 0x1e9425784f709ea) (w 0x1dec495402f805e 0x12c44c41018f72 0x54e1ba81058276 0x4fa0e0c0751255))) (q (q (w 0x18142ee853d04de 0xf6410e828d0382 0x7ac02584bf09fe 0x129c0e0c13906ea) (w 0x2bc106415382a6 0x19c3b48137077e 0x89439b813d0432 0x11cc09c84ff09fa)) (q (w 0x89643c87128433 0x13f43b483d9043a 0x7c0a9825d8272 0xbc213805308e6) (w 0x181414385dc82a7 0xf64080821d047e 0x113409f83eb0ed2 0x704213813909fe)))))) (q (q (q (q (w 0x100c0d381b305da 0x129c09c844d02a2 0x54c27a84f909ee 0xbc213805308e6) (w 0x32605580c88203 0x3241d784010369 0xfac1f0415388e6 0x125c2ab85ff0a26)) (q (w 0x54c00f81bd10e6 0x1664213805308e6 0x1da2017c101005e 0x1adc200806b0572) (w 0x1cc41e383cb0e9e 0x109c0298473005e 0x12bc131402f8202 0x54e02982190203))) (q (q (w 0x54c0d3c4330271 0xad20a9c05308e6 0xa1c0e0c26d0a7a 0x7ac43485330e26) (w 0x4d413687128433 0x4ec1ec80f3043a 0x1ea427f809d0866 0x11c38182190c0e)) (q (w 0x12c17681eb095e 0x98e14287248433 0xad2142c38d0635 0xa7e0f7853d04de) (w 0xbb4163c43304b9 0x11cc1318219050a 0x11640a9802f00a6 0x7060f581c08433)))) (q (q (q (w 0x70425f886910f1 0x1c520e0c533050e 0x3cc10e813504da 0xf0c219809d0de2) (w 0x70430387a909fe 0x11c25781eb0276 0xa1417682c708b2 0x54c017805308e6)) (q (w 0x14c23981390432 0x276029847303aa 0xd0c09ac3c3063d 0x2760298473013a) (w 0x8f4123829d003d 0x230416d849f009a 0x54c256860e82a7 0x2aa080c1011182))) (q (q (w 0x4041a14153837a 0x7060298473013a 0x7ae02281bd0191 0x181c010c0210ddd) (w 0x1c0c395845903d6 0x84381421988e6 0x6f41d7402188e6 0x8411ec607008a)) (q (w 0x11cc39584590802 0x11cc0e08219036a 0x8604e802f00a6 0x7c43982c10f49) (w 0x14c2398401075e 0x40402941c1813a 0x840e081ab013a 0x203)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647124667723489001476),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,881489479153191480934312165444),(13,69827377897575),(14,106663500726409),(15,129758010237125),(16,76171219024839186244952136),(17,121510263562434),(21,9334926305739763105938),(22,106663500767378),(23,9298244508767612821599),(24,109414427410578),(26,13423018121),(27,13423149193),(31,15089778950057228369924),(32,1139541013624791229),(33,229253677752355),(34,3449189),(38,13691617436),(41,1085495617999143039),(42,72846488553452171605598395),(43,195720317820963),(44,1139543212648308955),(45,106663500832914),(46,106664373272722),(47,113812473921682),(49,8634067138823836876949),(51,13624737991),(52,208915598319661),(53,72846377827951733141676185),(54,572019282264440900),(55,8560099994902725992584),(56,12617949221),(57,1080961229026328744),(58,229260322119787),(62,106663500767381),(64,102265051635863),(66,4686036005154961473596),(68,10182981046451145187346),(72,71031550027285117208395922),(78,76171219024839186245648511),(79,954848893111279762),(80,954862087519248530),(84,8892344059559652171936),(85,123709756711108),(93,1541591888941272553707278082113540),(97,323988030301525040969969259140754234097845),(100,986405429805875381),(103,8892393622247377756318),(108,2576175537922991554931949603782660),(109,77380144655277889911382176),(111,8302025745497132081338),(112,8707723493685574607012),(113,9298239990322901139614),(121,8191228166571560288409),(122,8265006121922510094472),(123,14094393438487771471966),(124,119860459299015),(126,6369414459848786694579663816376346),(128,76171219024839186245443711),(130,102816485318825),(138,1245237),(139,1008911880453079196),(141,1603402427918024807),(145,1342132618984276011),(147,102266259726501),(149,8670897547437199876254),(151,1603350193397997645),(153,10773132750418941878306),(154,14228553801),(156,15034122440),(158,8892380105951139299488),(159,9445746381770938777753),(160,14094366420192501686366),(161,954862087989067925),(162,14227767337),(164,128107333345477),(166,10846928735012546469922),(168,123709890977964),(169,13135131242904134787170),(170,11678310562),(172,1058466322445795523),(175,1062978717293699247),(188,15034024038),(189,1085497268340482223),(190,77379554445042521598296240),(191,14094366420192501686382),(194,9445602264933595570351),(195,1139543211977171125),(198,8855491067518686625846),(199,8670983146620136677548),(200,1573032),(203,1342130966160039973),(204,1459212463790161989),(208,1139540462862434485),(209,8670969634171584471212),(211,122610245075144),(212,1080961229026295973),(218,15034024116),(221,1612358492768493638),(222,1603409575146987618),(223,3023205),(227,1603420021916155972),(230,9445818463006825767088),(234,14228717670),(238,11215908654132681343016),(239,8191345281054673428652),(240,8302034753246813757593),(242,13422469174),(245,127248039683583499094630498),(248,77380107905922523895234720),(249,12483723315),(251,1080969472208920640),(264,128657894473834),(267,11437553315291882373142),(274,116561655889984),(280,1711436583582212125),(284,111064164892867),(285,15034024104),(286,14131255420135671504994),(289,1004406083547381919),(293,1711436585125814331),(295,208915598368813),(297,1711436585125814325),(298,4686036005156035461182),(299,71335294317890093301997764),(300,1541621604640814286542195166150660),(302,72845971972555014867026092),(303,999919528095088794),(306,112162871140533),(308,1008875594152910933),(309,1153060609002799291),(311,112163139592373),(315,1153060609002479789),(316,1153060608600146101),(317,15034122294),(318,1135012671898730676),(319,14228742341),(320,9298154414233064259749),(324,1067459227311104173),(325,105561639927871),(329,229256563843149),(332,131957099847791),(333,1153060607727730907),(335,72846082585455016682102953),(338,12886376574),(339,954869236425367636),(344,13208440776058034765862),(348,1013430326977274009),(351,3547447),(357,16107602032),(363,11585118262331840045098),(366,927837191354384408),(371,113261375897641),(373,116561924366530),(376,1468216364308684866),(380,567607272791266720585911492469111528669188),(382,139101912670389),(383,138554371817629),(384,1630365194897940554),(387,72846082666528056512856088),(388,1013427025690730649),(391,8560212598639050645640),(399,14228553812),(406,1342104578082299938),(409,886427939687426135477235540066),(410,1891581670068150334),(411,117110606307481),(413,10201383009),(417,13423247432),(428,1080987069898670284),(429,837756402512601234),(430,1711436585461309493),(432,986405428530610333),(433,7748194934382456952470509958856710),(437,71333560148283137287602339),(438,15033860192),(440,1004412131129745566),(441,8781708645408259399851),(447,12396644407632502292552),(456,139102919499972),(457,1153045213423902880),(458,495455339551440964),(460,14351949740946371952644),(461,119860995301466),(462,130306960498860),(469,1139540462862295221),(490,7748737179928536761279703933476946),(493,235235811431461379979604000774),(494,123709756588182),(495,3137899),(497,129758144315567),(502,1711436584387829820),(503,104575662488404121520398365),(511,1947341606001797778061369811271684),(525,139104127639708),(528,4543806986609470246422481086881928),(530,14094393438487771480174),(536,237713202851774099552966148102),(547,1724175665335251888982071854546948),(558,1711436585125765173),(567,196819494158374),(568,1135039060513144978),(574,120960574529689),(579,990909029164687507),(583,1058450378654703779),(591,8080592741425252499626),(593,1657386792662081613),(595,138552693817468),(596,14094321348456060010555),(603,122058811130002),(604,138554573168874),(605,14794631044877875544068),(608,139103993340097),(613,118478899786350505799245890),(615,1720444884227645487),(622,16108085482),(623,112161730027669),(629,72846599242925462586622112),(630,1139541563380416668),(637,14093884488297558581339),(639,14228717720),(640,110514274582674),(645,77380144848943669944123561),(647,231453774987314),(656,1071985916615409820),(658,126038818716016406533333095),(660,8892344075503443386521),(666,4685968447312394436646),(675,14351864145614343290884),(676,130305752391836),(677,14499438098204019703812),(678,1139534415548391612),(679,14610163604140780027908),(680,15089787958356128956422),(681,8191340768109398540444),(683,3481957),(684,576948068501894322258806579386),(685,14315015698961427202052),(686,139103053766828),(688,3383643),(689,14942204997467551956996),(690,3416379),(691,14351918195407746891782),(692,12175256455500821782597),(693,14610172612439680614406),(694,3416411),(695,106115422920868),(698,112163139526820),(700,3350821),(701,3252519),(702,3186987),(704,999920078253678751),(705,3350833),(706,3416373),(708,3449143),(710,229254751731762),(711,3383611),(715,139101912703165),(716,1917027),(718,208922041360444),(719,873790697559441448),(721,14228324436),(725,3187019),(726,113261375897702),(727,208922041884797),(728,1053947874310463552),(730,113262516822174),(733,995381839580528776),(734,77380144799411771832705225),(735,1080992565509873716),(737,9445818463007429746864),(738,106663500726398),(739,999920078253678739),(740,123159530635348),(742,9445818460807802511536),(743,3481959),(745,117110136406169),(746,3416427),(748,3481963),(751,8228184716111026249864),(753,9445602263833278390425),(754,633898146196650612869993668761),(755,227055728476210),(756,15034122342),(757,106663500726326),(761,94905288791508336031121434),(762,15033417801),(765,990912328840593594),(768,7637875394953573073032),(769,15034024088),(773,1157557611157856458),(774,131957099831405),(777,208922041360492),(779,1711436583985127484),(780,1720480623255085150),(782,9482711949504776200405),(783,109411956125732189210689610),(784,128651317190765),(786,14094150225416195653656),(788,8892402629444485013660),(790,131403384914083),(791,77380144799411770624581785),(793,128651249950774),(794,1376408),(796,117110941851805),(798,1044957722989633672),(800,1474728),(804,1724932538856071223),(806,123709756711060),(808,1153060608600088769),(813,12080971902),(815,14228111457),(816,14093884491596361588791),(818,123157382602804),(820,1153045214430232671),(824,8892344074403931758752),(827,927840490963058740),(829,113261375897654),(831,131405465313438),(833,927847088032825408),(835,10403119255),(836,9445872505652464279733),(838,8892235963821471350937),(841,139103322218668),(843,8560194570494699405465),(844,8560244123836442230920),(846,139103053717676),(851,1573016),(852,13423018069),(861,1071986469458256035),(864,8855491103255029473344),(923,123709823869130),(937,8634076146574323916986),(942,138553498730620),(947,12886376501),(948,1573044),(949,12886442148),(950,11274821686),(952,1135039060378640448),(953,117111143178393),(954,99517145047188),(955,1080993668713267402),(956,1135035757414285380),(958,1720444884026351671),(959,869299194237984922),(960,139104395894977),(961,38387564232380472663433271),(965,13893099706),(966,139104396091548),(967,140754468577483),(968,1153060609002741948),(972,1630365194897940522),(973,1071985917487964323),(974,2711877),(975,1080962875139153972),(976,123158725607482),(977,195720318345252),(978,132507057873052),(979,3383655),(980,3449191),(981,1153045213624926367),(982,23891599365),(983,3383679),(984,123159530913850),(986,9445818439364976648352),(988,3416445),(989,140754468741339),(990,120960574922947),(991,129207314800794),(992,1711436584052072507),(993,9445818439365110866080),(994,1603350194404778020),(995,120960574922953),(997,128654940856372),(998,3416421),(999,131956429430987),(1000,131957302050973),(1001,1612358493171146790),(1002,1612358493171146822),(1003,113261375897751),(1004,1062978718233223341),(1005,1053941277374930996),(1006,999919527357014163),(1007,11585118262331840045082),(1009,1080933737946734646),(1010,3137917),(1012,5111761493605915818486710765117598),(1013,1720444884026400823),(1014,8560077473055761522824),(1015,1720444883825385534),(1016,1153054010859290831),(1017,139101174407316),(1018,1013416029299327112),(1019,76473450484245892672528553),(1020,98966247841844),(1022,38388006954229444257472567),(1023,9445818456959444811977),(1026,195720653922372),(1027,98966449619093),(1028,208915598762044),(1029,195720251088973),(1030,959372836052836505),(1034,195720318378020),(1035,1153060607929049276),(1036,1720444884228071518),(1037,1612420071593664610),(1038,936859236566106183),(1040,1720480619295522875),(1041,123709890928812),(1042,103366241132713),(1044,11585127268431583174682),(1047,1612350796187099206),(1048,1878060973500547109),(1049,8855247873140889280564),(1050,4686036005156035477596),(1051,210564866080828),(1053,15704948842),(1054,196819964190758),(1057,9445818463005818880111),(1058,3481969),(1059,9445746397716005003423),(1061,72846562326919315621159088),(1062,1058459725174702275),(1063,905316444572688534),(1064,1008922877783982226),(1065,8301940162808614428822),(1069,9445818464106941358256),(1072,77380144799411771899748512),(1074,8744815157811736830106),(1075,905316444572688532),(1077,1053947873505157184),(1078,1657439569421647980),(1079,1612380484343308391),(1080,13422805089),(1081,13624737989),(1082,120960574906568),(1084,116561118044224),(1085,1603402427918065771),(1086,1153060607929049248),(1087,1720444884228071486),(1088,1153060607929000124),(1089,9445746397716005003417),(1093,12765570287955625025562),(1094,8892344074404200194208),(1096,130305819582628),(1097,8560194582591139291289),(1098,98966247743540),(1099,130304745840813),(1100,112162736873636),(1102,9445818439364976681120),(1103,1139515171880214698),(1105,120960574726297),(1107,1711436585126027349),(1109,986391685037899923),(1110,8892344075503913148569),(1111,1058467972988494019),(1112,12080021529),(1115,112163139526804),(1118,130304276013204),(1119,76170481055981100927983769),(1120,121510733455532),(1124,112163139592379),(1126,9445818463005819003055),(1127,1153060609002799285),(1128,103366241099939),(1131,918840439003775129),(1133,122059683864726),(1134,123709353722004),(1136,113261375897726),(1137,7121231435306550722696),(1139,846776247359185044),(1140,1139527815861182617),(1141,995403832497774773),(1142,941365035351441603),(1143,1053963273782206618),(1144,15032983606),(1146,131956428636245),(1149,12886278270),(1150,14228324478),(1151,9335133494965008302267),(1152,1139540462862434497),(1155,15034023990),(1156,102265185853589),(1159,122610245075070),(1160,138553499123836),(1161,72846562344933714600403120),(1162,129758144225455),(1164,1572990),(1165,1474686),(1167,10201579617),(1168,1032245),(1171,128107333427397),(1173,128657089167466),(1174,15033417813),(1175,15034122366),(1176,138553499222140),(1178,8855513644898841092270),(1184,122059079508120),(1185,990912328102264981),(1188,1062978718233108643)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2422356,get4 s2422356 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2422356 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10cc312806b0c31 0x21cc05541ab8796 0x6aa0e0c4010e6e 0xbc010809d0802) (w 0x12a43d041ab8202 0x840298473078e 0x4060d58101005e 0x1d2422c81eb0369)) (q (w 0x40430383c70382 0x27402984730042 0x181c02281528043 0x14bc268892a813b) (w 0x4e4292892a8203 0x129c0ea81010c0a 0x14bc26882108203 0x6ec34580d882a7))) (q (q (w 0xd0c10883c709a2 0x1143d481eb0f5a 0x16641e681530c0e 0x7040bc81c11222) (w 0xbc02984730202 0xe4409c40218042 0x12ac00f847300b2 0x4e2017c02100a6)) (q (w 0x9aa02cc4050816 0x36623981390a6e 0x16406c887507c1 0x366010805308e6) (w 0x40609c85370535 0x8402c8753075d 0x14c239802f01b2 0x11cc01080590202)))) (q (q (q (w 0x1874135405980a6 0x36623981a70816 0x102c3c0823d0281 0x166423980d9034e) (w 0x840298059084e 0x4ec0b24021805e 0x14e0d28520805f 0x171202cc1cb0481)) (q (w 0x60c02a86bb1156 0x40623988fa81b3 0x5063bc82d90e66 0x136c47080cb0489) (w 0x1e9406c818309b2 0x22aa06cc40702a2 0x33c47085c50312 0x97c0c1824482a7))) (q (q (w 0x1f720bcc0cb125e 0x33c0a985c5064e 0x54e06c805502f2 0x54c25781a30cbd) (w 0xa9206cc0d90ea2 0x1d0447d84730192 0x3263bc814105a6 0x1ccc0f583c30e81)) (q (w 0x116447d8473054a 0x1c420a0c0210eb2 0xfac06487c101b2 0x33a064c7650e46) (w 0x91407d80c70f4a 0x22bc2e2818b091e 0x41412e40d98b8e 0xebc47d801f08e6))))) (q (q (q (q (w 0x1c8c12986e9003e 0x5042fe87650c42 0x225c02640fb8042 0x3ec17f83e1068a) (w 0x36431082530dd2 0x17f406487650e46 0x1cca06cc0210282 0x1d0408080fb8786)) (q (w 0xdac2e241018042 0x12241db848709be 0x22bc00f80c309e6 0xa941f0832307ca) (w 0x92c24b86210202 0x1c8c06480d90e22 0x5042fe80210eca 0x3262d787648187))) (q (q (w 0x171c2e28581019d 0x20243af88af019f 0x9a206cc7650492 0x125c0d98519031e) (w 0x1d7c3a080c901b2 0x3263b282491012 0x154067859d0ec9 0x1d7c06481a3095e)) (q (w 0x1563b282491012 0xedc04c822b0d71 0x14541f58497003e 0x154080827d0a2e) (w 0x5042fe80c30492 0x15601087230eca 0x30e2058405125d 0x14dc40b40c98042)))) (q (q (q (w 0x1e4427a852a819f 0x843a880c90cbe 0x151a064c055019e 0xe942c681ff03fa) (w 0x61c49740cf85aa 0x7c1d780550042 0x32406182fd096a 0x84152802100aa)) (q (w 0xe3c1e2830680ab 0x32623988708187 0x196c06cc47301f5 0x1d04061847881f7) (w 0x5f2061c0550042 0x9bc0f680c308e6 0x15429e840302a2 0x3ec0108741125a))) (q (q (w 0x11e2061c0210e82 0x15406c853d0ffe 0x24b406180210e82 0x1ae2061c0210e82) (w 0x16f439983cb00d6 0x8402a853d0802 0x22f400f40558186 0x1ae43b9809900d7)) (q (w 0x190446087510792 0x228c48f40d98042 0x30c32080d981b2 0x32401080550ea2) (w 0x15601080550ea2 0x36449740c38866 0x15421987510c82 0x30c2fa40558042)))))) (q (q (q (q (q (w 0x8402a84730e66 0x1cf400d873e8043 0x100c1c4844c80ab 0x77c2e384708187) (w 0x32609d813702a2 0x24d2061c0c31132 0x3c4a486bb0122 0x4ec0ac80f31122)) (q (w 0x1c8410e86fc801f 0xc0c13f855281b3 0x1c6c10e86f681e7 0x24c400d88f481f7) (w 0x1bea080c5e900aa 0x1c7c00d8105843a 0x8407d80d90036 0x3ee1e286b481b3))) (q (q (w 0x5063cd83270fd1 0x85c3df81470255 0x4dc0a0870d06b6 0x2e437d80a500fa) (w 0x4ae08980330fea 0x54e35a82210df5 0x12520bcc21b0df5 0x56419480f306e6)) (q (w 0x7e412882f881e7 0xa4c386824f1052 0x161c0a087b90aca 0x1f40958119026e) (w 0x135c1ed80ef01e6 0xf34261829909aa 0x198c315869508b2 0x109c3fa80a70146)))) (q (q (q (w 0x1bec10d86e5012a 0x1ad401981130172 0x46600d8055078a 0x1e9c29882151079) (w 0x77c071417d8f5e 0x7a40f1835502a2 0xa4412d82b30862 0x14c4212828701e2)) (q (w 0x198c34a8443079a 0x52071c6fb084e 0xe8c1c181370c5a 0x143c186807d0256) (w 0x1d6c10982ef02b2 0x1ea403a883d08d6 0x181c30280158b12 0x5f42e081bd01c6))) (q (q (w 0x29c10d86e50232 0x1fd405c86fb0146 0xf1435a81130066 0x116406c847508ee) (w 0x1d601080550036 0x16240a0860701ed 0x3cc03e812b026e 0x29c05184c30532)) (q (w 0x52071c0950866 0x17043038605037a 0x1b94071817d0a5e 0x1bec05180a70436) (w 0x44c01980b9016e 0x15403a83c50d6a 0x364010847508ee 0x156200ac01b08b2))))) (q (q (q (q (w 0x10042ba80ab0192 0xc8c051c2cb00eb 0x38e200829907c2 0x28c07bc2e50155) (w 0x38a051c01b084e 0x27429740e38866 0x6c00a80a301c6 0x364010847508ee)) (q (w 0x3242b7401588b2 0x27637e877d0e1e 0x13a402681d7005d 0xc3404a83790712) (w 0x28e08980330172 0x326373821b0df9 0x28a071c14f11c5 0x1f543e982ef028e))) (q (q (w 0x1143d48845037a 0x1b9c04e86070c12 0x1d204ec6fd0436 0x116404e407581ee) (w 0x27621987610992 0x89c39f80750dcd 0x10cc04e86b7078a 0x8423a8477002a)) (q (w 0xa54484401581b2 0x44c01980b90566 0x86c37b409d83c6 0x2440a840a38dc2) (w 0x2043df83e50b5a 0x3cc03e81370282 0x2e405b808b012a 0xa6415c81130066)))) (q (q (q (w 0x44c05b80a70986 0x2742d640818066 0x10c412d83550efe 0x1df414380f10e12) (w 0x110c1e684cf0a62 0x113a048c65d0d1e 0x144c27283eb06f2 0x181430487b9108a)) (q (w 0x1bdc05380810122 0x1ac40898033016e 0x1d5403a8739078a 0x128405184270eae) (w 0x21b2048c7570eaa 0xfac304844f108a 0x44c04088350a5e 0x1d439c83c50d62))) (q (q (w 0x28c21987570eaa 0x1d543ab84a10122 0x8423a8477002a 0x23ac19b401581b2) (w 0x1d32040c7731146 0x20408040918036 0x1d341e486b4813b 0x3ce00d875c81e3)) (q (w 0x3c4079833b0e91 0x6c051409d813a 0x5404e82cb0192 0x230200ac02101b2) (w 0x228c04c877300d6 0x92c061871080d7 0x128423b87230a82 0x543b287630f72))))))) (q (q (q (q (q (q (w 0x27601084750866 0x30e28a82490411 0xff412c80cf0ab5 0x1ee428a8513033a) (w 0xa8c03a8741025e 0x1a6c23b8201013a 0x71c250866b0c62 0x1d8c3e687c508b2)) (q (w 0x10cc00a87650eb2 0x235a04ec02108ea 0xfac09d844f0712 0x30e08985130186) (w 0x11b4237854b0995 0x143c08f821303f6 0x71c3e283a305aa 0xbec06185fd008a))) (q (q (w 0x1d6422c866b0c62 0x1bfc3b187650942 0x1d04487809d0b96 0x5448c84770572) (w 0x1d204ec02108ea 0x1ae41e287410866 0x5448c8477013a 0x5448d802108ea)) (q (w 0xf04035874080eb 0x247c00a80750ea2 0x1ae00a80750ea2 0x1ac04ec2230dd1) (w 0x247a035c0150e46 0x1d441e087410102 0x1d403580c39236 0x137c1054015802a)))) (q (q (q (w 0x1cdc19182fd001e 0x3e219840507ca 0x1be2035c1050e3d 0x152203ac71d043a) (w 0xa1c44f83ab018e 0x1764304853102fe 0xa6418a80750602 0x33e09d804c8193)) (q (w 0x1cdc00780c900d5 0x3e219840507ca 0x12da06cc0fb0e79 0x137c062820f026e) (w 0xbf40d084b30836 0xf9439b81590646 0x3640648433080a 0xf9439b827f001e))) (q (q (w 0xf72007c433080a 0xae405583030d0e 0x101421983e5001e 0x3163448278801f) (w 0x103c2ae82fd1049 0x1e3c4a180b88193 0x1f4413382fd022e 0xa6c2918527087e)) (q (w 0x11dc01980c9018a 0x54010854508ea 0x11d423b800f0d4e 0x95a007c0150042) (w 0xbf428e80c98712 0x219a06cc40504f2 0x14aa078c095021e 0x101420d801f01b2))))) (q (q (q (q (w 0x9c4412855c81b3 0x31c432849e81e7 0x250c194802a81ef 0x106c25980f7011e) (w 0x1fcc138852b0962 0x822047c0f3026e 0x11dc04780f784e2 0x23e00a800f0042)) (q (w 0xd1418683b907c1 0x4ec026834b069e 0x1f44019820901f7 0x40613880f30a56) (w 0x1f44104816301f5 0x9c404780f30a56 0x8423a8477001e 0x3c406c400f802a))) (q (q (w 0x12f2047c0c50a8a 0x31639b8345104a 0x1da206cc3c10e79 0x106c29540f3801e) (w 0x1c043f586ea81f7 0x6f4199410f9042 0x13941bc84590992 0x37e17780de822f)) (q (w 0x1143d48845022d 0x21f208bc6070c12 0x36208cc53b0226 0x25c06c411f8816) (w 0x14ac20d810d0172 0x4643a68033023e 0xd4c1c0877681b3 0x1042078323003e)))) (q (q (q (w 0x36606c80418b2e 0x7c02682870511 0x6f42e087af0fde 0xebc04b82e500c6) (w 0x23d439e840b0766 0x3643ad84590232 0x11dc23a801501e6 0xf041b640638042)) (q (w 0x3cc08c800f063e 0x36600a840b002a 0x47e06c852b0029 0xf9c1f2827f0bbd) (w 0x25c06e87bf06b2 0x106c08680b9016e 0xcc06c811f0962 0x11d400a80f30232))) (q (q (w 0x3cc020802108ee 0x1060108475002a 0x126408b877d0de1 0x1324153873b0e0a) (w 0x102c08bc3c101b3 0x47c1d78116823f 0x7c08c803306da 0x3c07980630082)) (q (w 0x8423b8475002a 0x1e9c4378164822f 0x12f42e081e90362 0x3641d782e5037a) (w 0xcc1b6811f0782 0x10408b84590232 0x5400780f300c6 0x28c010847708ea)))))) (q (q (q (q (q (w 0x4a40aa4041801e 0x1fe436f40638392 0xd641b4848a8147 0xf0435740d98f9e) (w 0x1014079c5c9078a 0x225436d41178816 0x130411586d68233 0x10408a86a10146)) (q (w 0x23ba08fc015001e 0x28c32680ab100e 0x45c08f81150232 0x3e00a800f0082) (w 0x23fc48083231285 0xeda020c40b076e 0xbf41a783451286 0x102c293852304ce))) (q (q (w 0x3240d082a48147 0x23f2055c405003e 0x106c23b808f06c2 0x11d400780ab0966) (w 0x1c8c04e80150042 0x37c417408f801e 0xc5418085d70f52 0x684295838906a6)) (q (w 0x1d7c26284050756 0xbf204ec01f054a 0x101439b80c5068a 0x11dc047809d054a) (w 0x843b1801508ea 0x1eea047c00f0eb2 0x23e00a808f0a76 0x151415280a30cbd)))) (q (q (q (w 0x23c3a88021002a 0x23c497409d801e 0x8400f8041001e 0x7e04e808f002a) (w 0x133441e81b909cd 0x247a020c5cf108a 0x10441e0874108fa 0x1d4400a801f0836)) (q (w 0x247a00fc00f011e 0x27400f84750202 0x8423b808f0ea2 0x3c48d8015001e) (w 0x56052802c801f 0x187a00fc1e90565 0x1164370402188be 0x27624c86e2811f))) (q (q (w 0x1fe03f80dd013d 0x1d3c3a480910ea1 0x15602a87408123 0x27e1f181270925) (w 0x11b203bc07701f9 0xe72051c4cd0296 0xcc42b440ab8366 0x3261008766818b)) (q (w 0xba06ec1f50be5 0x103423e402f83d2 0x28e23080a281bf 0x233a080c2950309) (w 0x45e29b82770d26 0x1e8a08cc0330169 0xd6208fc4a50262 0x70c0aa41278696))))) (q (q (q (q (w 0x1bf2095c16d02d2 0x15439c412f8fc6 0x1be424c86fa80ab 0x27604e86e48263) (w 0xc4c188834706b1 0x51e24e86e28283 0x1b9a02cc0590489 0x52e37086e91066)) (q (w 0x53e37f812f0ded 0x546358801b0d69 0x1ada0acc45f0901 0x130c042416382a2) (w 0x11fc1ef853082d3 0x5f6263849908b6 0x13920bfc8370a5d 0x173c2374185837e))) (q (q (w 0x62608382b2830f 0x63e0cc879d0189 0x67608a88b10d41 0x1bc20d1c21d0ed9) (w 0x6ae38a81a7843a 0xf0437a821d0e31 0x126c27341b58356 0x160c2d941b983b6)) (q (w 0x79437841bb83ba 0x6fe06080fc837b 0xdfc09985790b65 0x70626383008267) (w 0x502058c0b1077d 0x1940e8885b077a 0xabc05a803302aa 0x82c45b80330226)))) (q (q (q (w 0x219c106815d026e 0x5ac15588668283 0x506019820b0282 0x57613788e70099) (w 0x78c0b585b50565 0x5aa030c06500c2 0x132030c06102aa 0x1820e1c26f003e)) (q (w 0xb7c137804d03d2 0xbd434c406180fa 0x4c09b87ed0016 0x1841798310838f) (w 0x25405781c700fa 0x29c0a080330132 0x3de09b80f680c3 0xe241868023089d))) (q (q (w 0xf0404841418872 0x1f5c02a81410393 0xb7c03e813701c6 0xcc43380950386) (w 0x1840a480a708e6 0x72402a407d8102 0x72e3ba802c8283 0xb7c0aa802f0099)) (q (w 0x19603281cb0026 0xb7c016813701c5 0x43403287d702ba 0x294019807d015e) (w 0xe042ba4065814e 0x38c3eb82f5061a 0x70a03ec02d026e 0x5720e1c095015e)))))))) (q (q (q (q (q (q (q (w 0x23b40e18867021a 0x19403e82f3061a 0x19605380a50066 0xb4419f8365065d) (w 0x43443341c3924e 0x5520e5c095021b 0x13409d802f01c2 0x70c18682df04de)) (q (w 0x3c019801305e6 0x7460e5808100c2 0x13741bb84390391 0x9fc07187d700aa) (w 0x1f409b89270292 0xcc25c81d1005a 0x20405380a508e6 0x180203ec06500c2))) (q (q (w 0x62c026802d05be 0xbd412d82450306 0x8e20a4c7d70542 0x13401682df0642) (w 0x73c0b2802f026e 0x344019814903c6 0x294030800f0396 0x19403e802f814e)) (q (w 0xbc0e1830c80cb 0x58402682b305be 0x1fcc10480af0276 0x9c407b802d05e6) (w 0x20405281cb00ca 0xb60198061001e 0xe0409383490a55 0xb7c188830d08e6)))) (q (q (q (w 0x186412804c805f 0x3dc01582f3005e 0x22c0e587f504e2 0xae0168033016a) (w 0x3c095830f019d 0x2142007c0130882 0x2d404580990fea 0x2a017c033005a)) (q (w 0xba032c13701c6 0x1943fa81cb001e 0xcc016884f020e 0x2d404580650a02) (w 0xb442781070066 0x18f42398140801f 0x2d404c87f5001e 0x3e015802d0066))) (q (q (w 0xae007802d11b5 0x1941df82f3096d 0x22c083800f0056 0xb401980b5109e) (w 0x66c0ab80ba801f 0xae3d184e700ae 0x1dca016c0450235 0x1d12017c26505ca)) (q (w 0x1d92032c747093a 0x18cc37e407d8c42 0xc5c269847e819f 0x2940e3803081a3) (w 0x13b2018c033014e 0x4e2052c0470306 0x2d43fa800f0132 0x88410d82dd0cee))))) (q (q (q (q (w 0x1f5c173859f0cf6 0x2c0068009003a 0x1a0c10e85ea803b 0x2c0068009003a) (w 0x7bc239884a8013 0xe3c23983128017 0x1ebc2b083d4801b 0x17402d8008803b)) (q (w 0xbcc018405b80be 0x36019800c8063 0x18202ec3c70e31 0xeba02fc63904de) (w 0x1bfa030c34f06a2 0xaf2071c6b90442 0xa5c00440f782c2 0x26c20b83b28237))) (q (q (w 0x49e170830a8137 0x26413782e50769 0x6c395412b866e 0x2ea0a0c72f0e62) (w 0xaa05dc1210406 0x11a2015c11f094a 0xfd401584470176 0x2ee090845907e2)) (q (w 0x3ae04b80eb0765 0x2208fc34d0769 0x136c00441218206 0x714039414989b2) (w 0x16ea039c2b7057a 0x14ec2964095812a 0x586263878282af 0x62e34982731139)))) (q (q (q (w 0x1b2a0e1c01b0d91 0x14f415e41c7893a 0x20c02d41c98226 0x72e20c85968107) (w 0x3d20b1c1630d71 0xe7c1f740f58132 0x151c01f832d0856 0x166c2d0857d0ace)) (q (w 0xbe0178336839f 0x1320d4c1c50351 0xadc15a80e5035a 0x6a415b40e586a2) (w 0x4440f841a9857a 0x4600880a0838b 0x16a050c0cd00b5 0x23402d408b8116))) (q (q (w 0x16e049805a811b 0xaa049c45f01a1 0x14f43e1402b807a 0x1274359403d8226) (w 0x34610f80ce819b 0x127439641d18d9e 0x75e24e873a83ab 0x71a0edc49d0e95)) (q (w 0x332068c1d101a2 0x10ec00441c78796 0x208c44141d18872 0x77e1e181d483bb) (w 0x796306853d0c5e 0x14bc261800b01a1 0x7ae30685110f5e 0x185c12487b501a1)))))) (q (q (q (q (q (w 0x77c03e81eb0bee 0x14f4288843300ca 0x79421381130c1a 0x1f610d814680cb) (w 0x24466838d04de 0x73409f8103019e 0x14f408981ef0f86 0x34428884970c1a)) (q (w 0x1f406741478a22 0x7b409f826f00fb 0x75c0a381dd0096 0x183429e851100ca) (w 0xe3c2854065838e 0x19603281d4828f 0x51e29e81ef028d 0x1834032851101a2))) (q (q (w 0x20403e4065892e 0xf041e481d7019a 0x196288806503b6 0x1f617982e11125) (w 0x16c4288821d019d 0xbcc093406580ca 0x4dc3f68008819b 0x2d405b808b0212)) (q (w 0xbcc17a80330062 0x22400280768063 0x22e0d4820880ef 0xdbc19540cf84e2) (w 0x1382068c48d0926 0x1f94453410982be 0x6bc073804c824f 0x4e00980d081cf)))) (q (q (q (w 0x23ec1e488e90d71 0xa943a8892d0e82 0x6be3b982a482bf 0xa94451802f117d) (w 0x1ae43a081af05ca 0x1ccc3a883c90782 0x20a017c15f0bea 0x30c0174083802a)) (q (w 0x1bfc10f86d0805f 0x12c02384228187 0xaec05588cc8097 0x79c29e81130392) (w 0x6be29d865082bf 0xd720e3c21b0cf1 0x14406041cd8f72 0x1c08e80dc83ab))) (q (q (w 0x65c16b4007879e 0x7d4003883081bb 0x93428b845d0aca 0x75409140078f72) (w 0x30407682d70fbe 0x7d41d380870b1a 0x93428b845d0aca 0x3f41f987b90462)) (q (w 0x15cc2b8857f00ee 0x1a402184bb0ac6 0x5c0e3856503ea 0x145c06b845d067a) (w 0x93410287b9049a 0x1174032847b0b0a 0x10e11381f50f72 0x71c2b880690975))))) (q (q (q (q (w 0x93428b845d067a 0x2b404440698f72 0x10c1d3807900d2 0x1ee428b80d7002e) (w 0x16140fa824d040a 0x1bb401e8114802f 0x804320821b0dea 0x173405584ea8087)) (q (w 0x1a61c385c30a12 0x71c1fb80070a9d 0x93428b833d0032 0x5c3dc845d033e) (w 0x1de0e68178800f 0xffc060804f0731 0x1f7c08e807b079e 0x19043e1828705ae))) (q (q (w 0x14f408984630b1a 0x15940fa82010886 0x15cc2ad8077022a 0xcf40cf81c70976) (w 0x1ee422e824d0a2e 0x6fa03cc0170032 0xc32c83ed1012 0x372000c001009e)) (q (w 0x1ec060805101da 0x15940fa880901fa 0x158c2bf84bb0ae6 0x145c19e81c70032) (w 0x1ee422e819f049a 0xa3c0604003802e 0x1408e8233046e 0x163400080070006)))) (q (q (q (w 0x15cc2bf807908c6 0x15940fa84bb0ac6 0x5c0cf8019038e 0x11741268517067a) (w 0xa1c02140018f72 0x41fd80d5046a 0x9340fa851700ee 0x32415185650f72)) (q (w 0x16c1d940019242 0x1a1404c866e8007 0x1a14040866e800b 0x1e34583c10792) (w 0x161e183cb0009 0x19e200bc18b0ce1 0x3c3374019843e 0x19e410d82210cea))) (q (q (w 0x572027c0190ce6 0x14451809b0826 0x1a1433c821b0cea 0x1a041e583c30cde) (w 0x1600c8673009e 0x662e9813b11b9 0x13e33e821d0cf1 0x26400c4005800a)) (q (w 0xd4442180848033 0x14003405187d6 0x140e38674800b 0x7bc3464005809e) (w 0x13e209888c800f 0xac203bc01b0cd5 0x190a03cc0270052 0x874321407b8436))))))) (q (q (q (q (q (q (w 0x20431b40878c96 0x19641e083c90ca6 0x18fc331853d0113 0x199a056c08700f6) (w 0x2b4043853b00ee 0x2b61e3864e80ef 0x1ec31f80770111 0xa40c34077810e)) (q (w 0x179431d4029804e 0x87410f863f0c96 0x162c10b86470436 0x1dc01380250052) (w 0x3c05640298c86 0x87c31f864b0c76 0xa432c821b043a 0x88431b40298c86))) (q (q (w 0x194a014c6430052 0x191c327880d0786 0x18ec31b8217001e 0x88415f863f0c96) (w 0x174410d821d043e 0x190c014866300f2 0x19743358027004a 0x14ec00b80ce804b)) (q (w 0x74200bc113001e 0x9e1c788ad02be 0x1b3400b81c30d9d 0xf0436380270053) (w 0x1b44007812b0d86 0x19c40144077801e 0x1b1c08980770da2 0x3c09586c30782)))) (q (q (q (w 0xaf40d680728053 0x9e013867080ef 0x18bc1c4826f0115 0x1e6089800f08aa) (w 0xd9c21a804b08ad 0xadc07081030cf6 0x12e03b81a900e6 0xfac0bf84c90ded)) (q (w 0x924137838908ae 0x1bf4089800f0096 0x109c10f86ff002e 0x12e01484e300f2) (w 0x26419b826d11b9 0x12c01386fa80e7 0xa410f811300e6 0x14f400b814e804f))) (q (q (w 0x9ec014821f004e 0x5e0408029043e 0x9e08380a70165 0x1b32014c4730615) (w 0xfa00dc6c90036 0x142a8403f800a 0x142b5404b804a 0x942a54073804a)) (q (w 0x9400280ba80ef 0xae002802a80f3 0x1ee0128005039d 0x16012800506c5) (w 0x203404c811f117d 0x4dc2b740259146 0x226138854c810f 0x22e28d847d0835))))) (q (q (q (q (w 0xdc204cc2430881 0x165c0ab40ad8206 0x1cc2bd814c8177 0xb3c17b877680e7) (w 0x139c03d81988183 0x131401081590946 0x25604a80f48193 0x25445140d58066)) (q (w 0x4a04ac033001e 0x107434e840b0302 0x3ec19185968027 0x35e20580df0bf6) (w 0x108204bc0970219 0x5206ec08d05e6 0x3741da80b505c2 0x37620e801301b2))) (q (q (w 0x37e07d87c70b2d 0x2d604680150169 0x25c20d80dd01bd 0x35c0d786410066) (w 0x11d4031816681bb 0x20c1668493013e 0x7a41da802701a6 0x18e17b884c804f)) (q (w 0x62408180c1077d 0x2bc1df4083814e 0x24541f1801f01f2 0x18c04180090882) (w 0x7a401383ad011a 0x1a7420e80130a3e 0x35c0d78651083e 0x4a423a8166804f)))) (q (q (q (w 0xd040468493013e 0xecc156859705c6 0x1944013852b075e 0x6bc47f80278c82) (w 0xc32041c6510116 0xed406c80990162 0x26617082f300c6 0x5411f82a90165)) (q (w 0x4c0c18099011a 0x98434e841d0816 0x22c0d780dd11fe 0xc9408440138ca2) (w 0x60c3ec80a501a2 0x1074205851f004e 0x22c00980830d3a 0xfc2d940138ca2))) (q (q (w 0x4400a402786fe 0xe1c21c88ac807f 0xc6406440838012 0x1ab2010c0210126) (w 0xf0c1e28727002e 0x26610e86f28117 0x72204fc3c70e4d 0x86c37940a583de)) (q (w 0x2ce04f87428163 0x228a058c0b10db9 0xf2435640c181aa 0x2c43a180950193) (w 0x1d0c1cd8743013e 0x1b1410f86f2812b 0x26438b4095812a 0x27e058808b0133)))))) (q (q (q (q (q (w 0x1b14068c0190d59 0xcda069c2290456 0x356089804f04de 0xa06bc2070765) (w 0x88406840038f7a 0x25404f87350de6 0x9435640d18162 0x1c5c06886c5045a)) (q (w 0x25404f873501a6 0x1cd2012c5110162 0x14ec138808b1102 0x7bc15a408b8e8e) (w 0x96012808a812b 0x2c2045c2950235 0x218405d4025804a 0x87438b409f8a7a))) (q (q (w 0x2cc012c6f3004a 0x2c400b80c88163 0x82a012c0250e86 0x86c36e40b184b6) (w 0x9604c86f3004a 0x16ac0bb80c50905 0x15c01040998afa 0x15e07b81a88043)) (q (w 0xa02059c7710e45 0xcdc2e988e904ca 0x3164518773069a 0x1c4a064c3e90049) (w 0x10743e3405d80ba 0x34e05580e481a3 0x10a06cc53b0315 0x6cc44b40438446)))) (q (q (q (w 0x37e02481c481bb 0x1ea015c0390055 0xd240284039832a 0x1ee191802480a3) (w 0x92070c3290049 0x10f401240e5863a 0x3d6193802481db 0x9207bc4010049)) (q (w 0x101401240f98806 0x3f6203802481f7 0x92083c4330049 0x10fc0124109886e) (w 0x4562058024821b 0x92065c0cb0049 0x102401240c7818e 0x28605080248237))) (q (q (w 0x9208fc3e50049 0xec015402587c2 0xe60db80388057 0xee273833909d1) (w 0x48e0ce803d0c81 0xc640cc811d0071 0x1e6404984a309ce 0x17542f0846708fe)) (q (w 0x172c3d487cd0ada 0x12a049c82f072a 0x16942d480770146 0x21ac38f404b85e2) (w 0x434076800880ef 0x9bc1c688ac8147 0x14f4084884681db 0x3e407e804c8213))))) (q (q (q (q (w 0x3f607d802481f3 0x12d43c685970bc5 0x43629c81ef0fee 0x14a400680ad000d) (w 0x67432087690246 0x4bc29d8454815b 0x78c48d816b060a 0xbd41dd80090b6a)) (q (w 0x44c3fa80ff0dee 0x4a632080330ed2 0x3a41d680110045 0x8e01981e1061a) (w 0x39c097853b00ad 0x16d402bc16b02ca 0xe0c00481e31236 0x39e32087690712))) (q (q (w 0x78c29d839300ad 0x10e40e8812f0b6a 0x39c18680231236 0x1fd407f86f70252) (w 0xcc3b481130172 0x14ec09740238c82 0x1a4c22b40578576 0x7a409780e78a76)) (q (w 0x246c37b811300ae 0x2b401186410ed2 0x78c02b40ff833a 0x44c05386f70012) (w 0x190401987690fea 0x3fc1c180ad0046 0xf0418f40238dfe 0x3fe00086ea80af)))) (q (q (q (w 0xf04378807d0169 0x5b409286f50066 0x11cc003803303de 0x1da4320819d0046) (w 0x1da404b8056816b 0x67401186f50c82 0xb7c0a180148253 0x44175412b85ca)) (q (w 0x4c401683348023 0x4400983ad1076 0x4ac026801f050e 0x1bdc09482cb1236) (w 0x1da442780b5029e 0x67432080330172 0x211402080208023 0x1b4022856d0baa))) (q (q (w 0x14d430386050c12 0x4c408a887f0852 0xe8400983af1076 0x1bd417d86150ed2) (w 0x246c264819d0046 0xfa010c0b50596 0xa1c010402d8286 0xebc34e8193003e)) (q (w 0x213c05c8011005a 0x67432080330ed2 0x2d40a786f70252 0x8c02b86f48023) (w 0x11240c2401f833a 0x20ec098818d100a 0xb4c00fc01f0026 0x1bdc48d84c9029e))))))))) (q (q (q (q (q (q (q (w 0x8c37a82cb0ed2 0x15a010c0b5033a 0xd9c1df80af076a 0xcc17a8021061a) (w 0x190401186f50022 0x7c0a74011833a 0x1da437b891b0992 0x67401186f50596)) (q (w 0x2074049401f816a 0x20ec098811506b2 0xe8400983af01a2 0x53c01982fb0c2a) (w 0x1da448d84c908b2 0x8c37a80b50596 0x440ce86410dee 0x1bd402b801f05a6))) (q (q (w 0x1bc2008c19d0046 0x53c2cb83c101a2 0x67401187690dea 0x1142008c011016a) (w 0xf1c1a1401f83a2 0x140a011c0110043 0x36405586fd02d2 0x1bd201fc24907d6)) (q (w 0x19a429940418046 0x1bac01f80010c0a 0x1a4143808b1236 0x1bd402181130a7a) (w 0x1b4c0ce86fd0046 0x6320876903de 0x4342cb838d11e1 0x6743b486410002)))) (q (q (q (w 0xe4a000c0110686 0x1bd41d781130a76 0x1da41e183c70de2 0xfe0088343033a) (w 0x165c01f81cb11e1 0x53c00883430ed2 0x138c23a40018002 0x27a01fc0010022)) (q (w 0xe343c588cd0242 0x9d4130878d0396 0x3fa034c53d0b2e 0x14cc00f8605052a) (w 0x109c09e406d850e 0x14f408986d300da 0x3bc1e8800480db 0x163c2f38533046a))) (q (q (w 0x135c0f986eb0f5e 0x145c04288c90bee 0x1bf403683eb00a2 0x14f4143891b00d2) (w 0x8c37a80430226 0x1bec0f786f708b2 0x1da41248001007e 0x6369819d0c82)) (q (w 0x1da40f781c911e1 0x441a1819d0c82 0x7a002c14f0002 0x4fc0f481e30d26) (w 0x432080050a76 0x6743b480410226 0x1602383088003 0x460f481b3027d))))) (q (q (q (q (w 0x7e000821b0295 0x39c06f834b0099 0x14ec00886930a76 0x7c32087690226) (w 0x8c01086de8047 0x1992011c0010436 0x106c04b831f0982 0x1904000821b0ed2)) (q (w 0x5d401c403f8046 0x1e64273818f0332 0x211440283c10592 0x114287856d0baa) (w 0x1814304837b06fa 0x19840b0817d0c0e 0x18440f986d5051a 0x166c01c80988083))) (q (q (w 0x6640db811d06f6 0x139425182c30336 0xf040e0879909ce 0x1754422880508ce) (w 0x181430480450ada 0x45443d40398c0e 0xf042e5831f0f9a 0x85421486e10fa6)) (q (w 0x8bc01c887f1032 0x1ba430884970082 0x10e17d80010436 0x4425e834b01cd) (w 0x10c36f81130a76 0xfc41d85bf0f96 0x86c32082cb0ed2 0x86c0a580230002)))) (q (q (q (w 0x6c40b640238002 0xce019847300de 0x44c02780050099 0x7bc0198020800b) (w 0x19043b4819d0046 0x4400281348043 0x86c01086df0a7a 0x8c0f780330686)) (q (w 0x67400086410ed2 0x2b41e18342800b 0x410d8665063e 0x86c288814b063e) (w 0x12405d40118002 0x214c433802d01d2 0xd0c1e086df0226 0xc7c00886e70786))) (q (q (w 0x86c002819d0ed2 0xe2008c6410002 0x1b7c27d8041045e 0x2744808415022a) (w 0x34404786e11076 0x184400287690026 0x410d86e90596 0x2ea009c19d05f6)) (q (w 0x14ec20a83af0726 0xd0c1e386df0226 0x140ce87690026 0x1da43c080010436) (w 0x5404681188027 0x1c03e8697024a 0x1b7c1e3834308e6 0x7bc000821b033a)))))) (q (q (q (q (q (w 0x1242003c6410ed2 0x6940e9806510e6 0x1ee414181d10a2a 0x181407583af08a2) (w 0x2324042853107d6 0x44c0e48287009e 0x1c05681230a7a 0x140ce876903de)) (q (w 0x410d86e90dce 0x5600880130c82 0x540088013003d 0x86c3cf86e8802b) (w 0x13200fc0150002 0x72402780eb00a6 0x1da40f784c30226 0x86c374801f0fb6))) (q (q (w 0x67400a86410002 0x1c3cf401f8022 0x1ba40088015003e 0x1a008c0010436) (w 0x6743b481ef0392 0x15c32080110492 0x1da40f781c90dbe 0x86c0088249033a)) (q (w 0x4a003c6410002 0x1c0a586e90f3e 0xb2009c0010436 0x214c433852d01d2) (w 0x1b7c1a181130a76 0x4c18f83c10786 0x6743b480070296 0x1904000821b000a)))) (q (q (q (w 0x122a000c0110492 0x18a4050400581c2 0x16a002c0c7000a 0x11cc01a400791a2) (w 0xcda008c16502ce 0x874483401384e2 0x1a9c4748190802b 0x86001804c803f)) (q (w 0x2011c50d07ad 0x32c0a4401f803e 0x41c07e4005800a 0xf0c10e86ee805b) (w 0xe600f81a68067 0xe2013c02709d1 0x7c43c40338066 0x682019c0330e26))) (q (q (w 0xb607d802d00f6 0x1143d1812d0ed5 0x5bc14581590bae 0xe61338287113e) (w 0x181c022807108cd 0x1d4133803910fe 0xe614c806b0b32 0xe403b821d0261)) (q (w 0x43a01cc9190ed2 0x474099403f898e 0x1e6427281b906ae 0x202c40a82290382) (w 0x182402285d5108a 0x126401f86070c0a 0x41403a8201098e 0xfe17d84430356))))) (q (q (q (q (w 0x5c41bf815b0375 0x1394273835702e6 0x202c40a81c10f32 0x182402285d5108a) (w 0x1c0408786070c0a 0x1b0438e871f00ee 0xbec221803f0e2a 0x7c01c89190ed2)) (q (w 0xec01340398066 0x1a9c07881a2804f 0x82409d86928077 0x10613383ab007f) (w 0xb1401380bd0045 0x7f4039804b03b2 0xd7c1e9402383fe 0x2fc4454027885a))) (q (q (w 0xac0138023085e 0x1f543e981ff00f2 0x1ea4287856d108a 0x181c3028609008a) (w 0xe5c020810f0dd6 0x1bdc01684c908b2 0x1bc430a803b0836 0x7c37f80010346)) (q (w 0x1ac01982fb0886 0x8e10e82290072 0xe5c3808649021d 0x7dc016804108b2) (w 0x644078841b0e36 0x7c38a86ed0d4e 0xe401187230ed2 0x8e00081170066)))) (q (q (q (w 0x7e011801f0369 0x44c06740238112 0x9c401f8022804f 0x18d2011c001003e) (w 0x8c00f853b004e 0x34402f40238002 0x8c3018001003e 0x47c0338940804f)) (q (w 0x9c079402b804a 0x7a013c6350046 0x5c01181390026 0x4e00f80270002) (w 0x8e07980170271 0x4a013c01f0002 0x7e013801f0f02 0x7c00081170025))) (q (q (w 0x31c3d280048027 0x220c3ff802a800b 0xa200fc0f7020e 0x9e1c7800b1036) (w 0x22c05180f50191 0x16002824100b2 0x7a014c0130df9 0x4c367401f8a7a)) (q (w 0xb600987308057 0x1cfa019c0130e9d 0x4c35b40398026 0xfe00988be8077) (w 0x152020c0130121 0x4c0a740438026 0x1260098140808f 0x2ca025c01302c5))))))) (q (q (q (q (q (q (w 0xe3c3d540138026 0x14ba026c10b0a7a 0x46c3e34053824e 0x244c33f801080ab) (w 0x18406b810b0fe2 0x2543e1838d0826 0x40f780d5053e 0x4dc411802080af)) (q (w 0x122010c0010276 0x52428340598786 0x3e202dc49700ca 0x41c3ff814701ba) (w 0x20435240678002 0x1a600087070792 0xca035c4290de9 0xea019c02d078e))) (q (q (w 0xf0c1e5803901aa 0x1a43d840398002 0x1ff4035817e80d3 0x130c1f580070492) (w 0x33428283af076a 0x1541c582e500c2 0x5c23980e300be 0x180a02ac00103de)) (q (w 0x401180550102 0x18d400b823a8047 0x8e00080690046 0x15637a82210d5d) (w 0x18600080ed0149 0x7c27f853d00cd 0x7e011810700c2 0x9bc1c6815f1119)))) (q (q (q (w 0x29403081030542 0xf60008113007a 0x16d4085804f00bd 0x8402b80110f16) (w 0xf40f7853d0136 0x34c3ff40118002 0x14c12a8427050e 0x1340a3805b0986)) (q (w 0x7bc29e838f0016 0x168c354800b87e6 0x7c01e80e30022 0x8b435c40118046) (w 0x144446401f8da2 0xaec124826f050e 0x29c04181e7057a 0x5c0898037016e))) (q (q (w 0x14f400886350186 0x1bda008c0010046 0x2010c6b10442 0x440198023802e) (w 0x44011802d0072 0xec1108028805b 0x46008802d0053 0x172016c0c50001)) (q (w 0x1a9c0c880c1002a 0x200ac1b50002 0x11cc01840338032 0x6f2006c001001a) (w 0x6440068225043a 0x1a9c019800d8d4e 0x4600880150322 0x56015822d0075))))) (q (q (q (q (w 0x122015c05f0001 0x3c0178041078e 0x12a017c0010022 0xbc00880410792) (w 0x11c110804a805f 0xbc00880330063 0xf0c0248732805f 0xc4021800f0067)) (q (w 0xbe000802f0022 0x228c3b9834d007d 0x8b400d40398002 0x18d200ac01502a2) (w 0x30a00dc02f0072 0x44021801700b2 0x6e000801b005e 0x4400d8015003d))) (q (q (w 0x5143614015805e 0x4c10e80468037 0x12008c0150022 0x4e2002c00104b6) (w 0x203412d800f014a 0x20a00ac0010022 0x14f43fa80db014e 0x203412d81390226)) (q (w 0x8c01b80010022 0x3c0198015802a 0x4008880d054e 0x5400b8032801f) (w 0x44406801b0002 0x6d2007c001001e 0x56000800f0182 0x5409c800f0059)))) (q (q (q (w 0x5e0838024802b 0x400c800f0019 0x360078191002a 0x200ac25b0001) (w 0x15bc000401982ba 0x7e04380008037 0x2011c0b10001 0x1c00040038006)) (q (w 0x3c10e80128003 0x5aa003c00d008e 0x22c01a80950c16 0xb440aa806305e6) (w 0x40bd82e30642 0x7bc00f802b0046 0x60088007002a 0x19424b80070d4e))) (q (q (w 0x340038152801b 0x12b4000400d8942 0x17fc30940018056 0x166423385570006) (w 0xac00d812d0002 0x60068011003e 0x4001c0070d4d 0x12a000c0070062)) (q (w 0x51c27f400d878a 0x54435c400f81e6 0x1c24b83c5001e 0x3e0088001054e) (w 0x4400380050061 0x15400584fe800b 0x17dc01880e3003a 0x141f983970a26)))))) (q (q (q (w 0xa9c00a8007001e 0x62002c0110002 0x47c004807f01ca 0x5c08481010222) (w 0x15429e80a9020e 0x5400383eb07f2 0x13fa004c011054e 0x119416980f3004e)) (q (w 0x144c2fe80450f52 0x400380210012 0x1c006859900ca 0x4400082a7000a) (w 0x1ae4005804a800b 0x1407984ff078a 0x4400082a7000e 0x1c31a40018006))) (w 0x380290002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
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
  have u92 := (R u28 Z1375 28)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2422356 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1269,Z2356,Z3880⟩,⟨(R u65 Z405 65),Z1531,(R Z2722 u61 61),Z3991⟩,⟨(R u71 Z730 71),(R u44 Z1810 44),Z2904,Z4077⟩,⟨Z1037,Z2038,Z3546,Z1037⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u60 (R u28 Z1385 28) 60),Z2377,Z3918⟩,⟨Z472,(R (R Z1586 u91 91) u127 127),(R u50 Z2764 50),Z4016⟩,⟨(R u1 Z806 1),Z1884,Z3204,Z4100⟩,⟨(R u70 Z1086 70),Z2117,Z3641,(R u70 Z1086 70)⟩⟩,⟨⟨(R u70 Z271 70),(R (R Z1477 u89 89) u125 125),(R Z2432 u127 127),Z3948⟩,⟨(R Z602 u5 5),(R u1 Z1644 1),(R Z2805 u114 114),Z4036⟩,⟨(R Z895 u114 114),(R u70 Z1938 70),(R (R Z3312 u124 124) u127 127),(R Z4122 u127 127)⟩,⟨(R u71 Z1139 71),(R u60 (R u44 Z2235 44) 60),Z3775,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 Z311 71),Z1511,(R u57 Z2503 57),Z3970⟩,⟨(R u70 Z668 70),Z1721,(R (R Z2857 u115 115) u127 127),(R Z4057 u115 115)⟩,⟨Z990,(R u7 Z1976 7),Z3376,Z4163⟩,⟨Z1193,(R (R Z2323 u105 105) u125 125),Z3828,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1317 u89 89) u92 92) u122 122),Z2360,Z3884⟩,⟨Z443,Z1538,Z2742,Z3998⟩,⟨Z772,Z1841,Z2910,(R Z4084 u115 115)⟩,⟨Z1045,Z2048,Z3575,Z1045⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u60 (R u28 Z1393 28) 60),Z2385,Z3930⟩,⟨(R u107 Z513 107),Z1623,(R u50 Z2771 50),Z4020⟩,⟨(R u65 Z830 65),Z1895,(R Z3208 u125 125),Z4105⟩,⟨(R u70 Z1095 70),(R u44 Z2128 44),Z3651,(R u70 Z1095 70)⟩⟩,⟨⟨(R u70 Z278 70),Z1481,(R u44 Z2440 44),Z3952⟩,⟨Z619,(R u1 Z1658 1),Z2811,(R Z4042 u115 115)⟩,⟨Z907,(R u70 Z1946 70),Z3318,(R Z4141 u115 115)⟩,⟨(R u71 Z1148 71),(R u60 (R u44 Z2242 44) 60),Z3784,(R u71 Z1148 71)⟩⟩,⟨⟨Z315,Z1516,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3976⟩,⟨(R u70 Z677 70),(R Z1743 u114 114),(R (R Z2884 u52 52) u64 64),(R Z4062 u127 127)⟩,⟨(R Z1001 u92 92),(R u71 Z1994 71),Z3384,(R Z1001 u92 92)⟩,⟨Z1200,(R (R Z2328 u105 105) u125 125),Z3835,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1321 u92 92) u122 122),Z2365,Z3907⟩,⟨Z454,Z1552,(R Z2750 u125 125),(R Z4004 u115 115)⟩,⟨Z781,(R Z1849 u108 108),Z3158,(R Z4089 u127 127)⟩,⟨(R Z1055 u69 69),Z2059,Z3591,(R Z1055 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1439,(R Z2404 u43 43),(R Z3937 u127 127)⟩,⟨Z555,Z1633,Z2787,(R Z4026 u115 115)⟩,⟨(R u50 Z863 50),(R u6 Z1912 6),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4111⟩,⟨(R u70 Z1102 70),(R (R Z2165 u105 105) u108 108),Z3691,(R u70 Z1102 70)⟩⟩,⟨⟨(R u7 Z295 7),Z1491,(R Z2484 u108 108),Z3956⟩,⟨(R Z628 u69 69),(R (R Z1687 u105 105) u113 113),Z2817,(R Z4047 u127 127)⟩,⟨(R (R Z948 u91 91) u115 115),(R u70 Z1951 70),Z3328,(R Z4146 u127 127)⟩,⟨(R u71 Z1155 71),Z2289,Z3792,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1520,(R (R Z2619 u52 52) u59 59),Z3980⟩,⟨(R u7 Z706 7),(R Z1768 u43 43),Z2891,(R Z4066 u91 91)⟩,⟨Z1013,(R u71 Z2002 71),Z3417,Z1013⟩,⟨Z1212,Z2334,Z3861,Z1212⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u28 Z1377 28),Z2369,Z3912⟩,⟨Z463,(R (R Z1582 u91 91) u127 127),(R u50 Z2754 50),Z4012⟩,⟨Z792,Z1869,(R (R Z3184 u58 58) u64 64),Z4094⟩,⟨(R u6 Z1067 6),(R u57 Z2072 57),Z3620,(R u6 Z1067 6)⟩⟩,⟨⟨(R u6 Z259 6),Z1457,(R u107 Z2413 107),Z3944⟩,⟨(R (R Z579 u92 92) u108 108),Z1637,(R Z2800 u114 114),(R Z4031 u127 127)⟩,⟨Z876,(R u6 Z1921 6),Z3305,(R Z4117 u115 115)⟩,⟨(R u7 Z1116 7),(R u123 (R u107 Z2213 107) 123),Z3735,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 Z303 71),Z1502,(R u57 (R u50 Z2490 50) 57),Z3963⟩,⟨(R u6 Z653 6),(R u50 Z1707 50),Z2835,Z4051⟩,⟨(R u28 Z953 28),(R u7 Z1965 7),Z3341,(R (R Z4157 u115 115) u127 127)⟩,⟨Z1172,Z2304,Z3806,Z1172⟩⟩,⟨⟨(R u1 Z377 1),Z1526,(R (R (R Z2697 u114 114) u115 115) u124 124),(R Z3985 u91 91)⟩,⟨(R u71 Z723 71),(R Z1795 u115 115),Z2898,(R Z4072 u91 91)⟩,⟨(R Z1027 u5 5),Z2011,Z3496,(R Z1027 u5 5)⟩,⟨(R u57 Z1229 57),Z2341,Z3874,(R u57 Z1229 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u28 Z1271 28),Z2357,Z3881⟩,⟨(R (R Z417 u89 89) u105 105),Z1532,(R Z2724 u61 61),Z3992⟩,⟨(R u71 Z732 71),Z1828,Z2907,Z4078⟩,⟨Z1039,Z2042,Z3551,Z1039⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u60 (R u28 Z1388 28) 60),Z2380,Z3922⟩,⟨Z474,Z1587,(R u50 Z2765 50),(R Z4017 u91 91)⟩,⟨(R u1 Z811 1),Z1886,(R (R Z3205 u122 122) u125 125),(R Z4101 u127 127)⟩,⟨(R u70 Z1089 70),(R u44 Z2119 44),Z3642,(R u70 Z1089 70)⟩⟩,⟨⟨(R u70 Z272 70),(R Z1478 u125 125),Z2435,(R Z3949 u91 91)⟩,⟨Z610,(R u1 Z1647 1),Z2806,Z4037⟩,⟨(R Z896 u114 114),(R u70 Z1940 70),(R (R Z3313 u124 124) u127 127),Z4132⟩,⟨(R u71 Z1142 71),(R u60 (R u44 Z2237 44) 60),Z3776,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 Z312 71),Z1512,(R u50 Z2548 50),Z3971⟩,⟨(R u70 Z670 70),Z1724,Z2859,Z4058⟩,⟨Z993,(R u7 Z1978 7),Z3378,(R Z4164 u127 127)⟩,⟨Z1194,(R Z2324 u105 105),Z3829,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1318 u89 89) u92 92) u122 122),Z2361,Z3902⟩,⟨Z450,Z1541,(R (R Z2747 u113 113) u125 125),Z3999⟩,⟨Z775,(R Z1846 u108 108),Z2911,Z4085⟩,⟨Z1048,Z2049,Z3577,Z1048⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u60 (R u28 Z1394 28) 60),Z2386,Z3931⟩,⟨(R Z521 u91 91),Z1627,Z2781,Z4021⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1900 u69 69),(R (R Z3209 u122 122) u125 125),(R Z4107 u115 115)⟩,⟨(R u70 Z1097 70),(R Z2142 u58 58),Z3661,(R u70 Z1097 70)⟩⟩,⟨⟨(R u70 Z279 70),Z1485,Z2464,Z3953⟩,⟨Z622,(R u65 Z1670 65),Z2812,Z4043⟩,⟨Z911,(R u70 Z1947 70),Z3319,Z4142⟩,⟨(R u71 Z1150 71),(R u60 (R u44 Z2243 44) 60),Z3786,(R u71 Z1150 71)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1517,(R (R Z2615 u52 52) u59 59),(R Z3977 u127 127)⟩,⟨(R u70 Z679 70),(R Z1744 u114 114),Z2887,(R Z4063 u91 91)⟩,⟨(R Z1002 u92 92),(R u71 Z1997 71),Z3385,(R Z1002 u92 92)⟩,⟨Z1202,Z2329,Z3837,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u28 Z1324 28),Z2366,Z3908⟩,⟨Z457,Z1555,(R (R Z2751 u113 113) u125 125),Z4006⟩,⟨Z784,(R Z1850 u108 108),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4090⟩,⟨Z1057,Z2060,Z3602,Z1057⟩⟩,⟨⟨Z187,(R Z1450 u61 61),(R u107 Z2409 107),(R Z3938 u127 127)⟩,⟨(R (R Z576 u92 92) u108 108),(R Z1634 u92 92),Z2788,Z4027⟩,⟨Z866,(R u6 Z1914 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4112 u127 127)⟩,⟨(R u70 Z1103 70),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3696,(R u70 Z1103 70)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1494,Z2485,Z3957⟩,⟨(R Z630 u69 69),Z1693,Z2818,(R Z4048 u91 91)⟩,⟨(R (R Z949 u91 91) u115 115),Z1952,Z3331,(R Z4153 u115 115)⟩,⟨(R u71 Z1156 71),(R Z2297 u61 61),Z3801,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1522,Z2692,Z3981⟩,⟨(R u71 Z714 71),(R u107 Z1774 107),Z2892,(R Z4068 u91 91)⟩,⟨Z1019,(R u71 Z2003 71),Z3446,Z1019⟩,⟨(R u57 Z1220 57),Z2335,Z3866,(R u57 Z1220 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u60 (R u28 Z1379 28) 60),Z2371,Z3914⟩,⟨Z466,(R (R Z1583 u91 91) u127 127),Z2757,(R Z4013 u127 127)⟩,⟨(R u1 Z795 1),(R Z1874 u5 5),Z3198,(R Z4096 u115 115)⟩,⟨(R u6 Z1069 6),(R u57 Z2074 57),Z3632,(R u6 Z1069 6)⟩⟩,⟨⟨(R u6 Z261 6),Z1462,(R u107 Z2415 107),Z3945⟩,⟨Z580,(R Z1638 u92 92),(R Z2801 u114 114),Z4032⟩,⟨Z882,(R u6 Z1923 6),Z3306,Z4118⟩,⟨(R u7 Z1118 7),(R u107 Z2214 107),Z3746,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z308 71),Z1508,(R u57 (R u50 Z2493 50) 57),Z3964⟩,⟨(R u70 Z661 70),(R u50 Z1710 50),Z2836,Z4052⟩,⟨(R u28 Z962 28),(R u7 Z1967 7),Z3372,Z4158⟩,⟨Z1178,Z2306,Z3823,Z1178⟩⟩,⟨⟨(R u1 Z386 1),Z1528,Z2700,(R Z3986 u91 91)⟩,⟨(R u71 Z726 71),Z1799,Z2899,(R Z4073 u91 91)⟩,⟨Z1032,Z2019,Z3501,Z1032⟩,⟨(R u57 Z1232 57),Z2345,Z3875,(R u57 Z1232 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1294 u58 58),Z2358,Z3882⟩,⟨Z421,Z1533,(R Z2726 u61 61),Z3993⟩,⟨Z769,Z1831,Z2908,Z4079⟩,⟨Z1041,Z2043,Z3564,Z1041⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u60 (R u28 Z1390 28) 60),Z2381,Z3924⟩,⟨(R u107 Z504 107),Z1617,(R u50 Z2766 50),Z4018⟩,⟨(R u65 Z821 65),Z1890,(R (R Z3206 u122 122) u125 125),Z4102⟩,⟨(R u70 Z1091 70),Z2122,Z3644,(R u70 Z1091 70)⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1479 u89 89) u125 125),(R u44 Z2436 44),(R Z3950 u91 91)⟩,⟨Z613,(R u1 Z1653 1),Z2807,Z4039⟩,⟨(R Z897 u114 114),(R u70 Z1941 70),(R (R Z3315 u124 124) u127 127),Z4135⟩,⟨(R u71 Z1144 71),(R u60 (R u44 Z2239 44) 60),Z3778,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 Z313 71),Z1513,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3972⟩,⟨(R u70 Z674 70),Z1730,(R (R Z2880 u52 52) u64 64),Z4059⟩,⟨(R Z998 u92 92),(R u71 Z1988 71),Z3380,(R Z4167 u127 127)⟩,⟨Z1196,(R (R Z2325 u105 105) u125 125),Z3830,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1319 u89 89) u92 92) u122 122),Z2362,Z3904⟩,⟨Z451,Z1547,(R (R Z2748 u113 113) u125 125),Z4000⟩,⟨Z777,(R Z1847 u108 108),(R u57 Z2928 57),Z4086⟩,⟨(R Z1051 u69 69),Z2051,Z3579,(R Z1051 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u60 (R u28 Z1395 28) 60),Z2396,Z3932⟩,⟨(R u44 (R u28 Z543 28) 44),Z1628,Z2782,Z4023⟩,⟨Z845,(R Z1901 u69 69),(R Z3210 u122 122),Z4108⟩,⟨(R u70 Z1099 70),Z2161,Z3663,(R u70 Z1099 70)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1488,(R Z2482 u108 108),Z3954⟩,⟨Z625,(R u65 Z1673 65),Z2813,Z4044⟩,⟨Z919,(R u70 Z1949 70),Z3320,Z4143⟩,⟨(R u71 Z1152 71),Z2276,Z3787,(R u71 Z1152 71)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1518,(R (R Z2616 u52 52) u59 59),(R Z3978 u127 127)⟩,⟨(R u7 Z700 7),(R Z1745 u114 114),Z2888,(R Z4064 u91 91)⟩,⟨(R Z1003 u92 92),(R u71 Z1999 71),Z3388,(R Z1003 u92 92)⟩,⟨Z1204,Z2332,Z3839,Z1204⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u28 Z1327 28),Z2367,(R Z3909 u91 91)⟩,⟨Z459,Z1562,(R (R Z2752 u113 113) u125 125),Z4007⟩,⟨Z787,Z1852,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4091⟩,⟨(R u6 Z1060 6),Z2061,Z3611,(R u6 Z1060 6)⟩⟩,⟨⟨Z189,(R Z1451 u61 61),Z2410,Z3942⟩,⟨(R (R Z577 u92 92) u108 108),(R Z1635 u92 92),Z2793,Z4028⟩,⟨Z872,(R u6 Z1918 6),(R (R Z3236 u59 59) u64 64),Z4114⟩,⟨Z1105,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3710,Z1105⟩⟩,⟨⟨(R u71 Z301 71),Z1499,(R Z2486 u108 108),Z3958⟩,⟨(R u6 Z642 6),(R u50 Z1701 50),Z2823,Z4049⟩,⟨(R (R Z950 u91 91) u115 115),Z1958,Z3333,(R Z4154 u115 115)⟩,⟨Z1158,(R Z2299 u61 61),Z3803,Z1158⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1523,(R (R (R Z2694 u114 114) u115 115) u124 124),Z3983⟩,⟨(R u71 Z717 71),(R u107 Z1777 107),Z2896,(R Z4069 u91 91)⟩,⟨Z1022,(R u71 Z2004 71),Z3491,Z1022⟩,⟨(R u57 Z1223 57),Z2336,Z3868,(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u60 (R u28 Z1382 28) 60),Z2372,Z3916⟩,⟨Z468,(R Z1584 u127 127),(R u50 Z2758 50),(R Z4014 u127 127)⟩,⟨(R u1 Z798 1),Z1880,Z3199,Z4097⟩,⟨(R u6 Z1074 6),(R u57 Z2081 57),Z3633,(R u6 Z1074 6)⟩⟩,⟨⟨(R u6 Z263 6),Z1468,(R u107 Z2419 107),Z3946⟩,⟨Z590,(R Z1639 u92 92),(R Z2802 u114 114),(R Z4033 u91 91)⟩,⟨Z892,(R u6 Z1925 6),Z3310,Z4119⟩,⟨(R u7 Z1124 7),(R u123 (R u107 Z2216 107) 123),Z3756,(R u7 Z1124 7)⟩⟩,⟨⟨(R u71 Z309 71),Z1509,(R u57 (R u50 Z2497 50) 57),(R Z3967 u115 115)⟩,⟨(R u70 Z664 70),Z1715,(R (R Z2853 u115 115) u127 127),Z4054⟩,⟨Z978,(R u7 Z1968 7),Z3373,Z4160⟩,⟨Z1184,Z2311,Z3826,Z1184⟩⟩,⟨⟨(R u65 Z396 65),Z1529,Z2707,Z3989⟩,⟨(R u71 Z727 71),Z1800,Z2902,(R Z4075 u91 91)⟩,⟨Z1034,Z2025,Z3517,Z1034⟩,⟨(R u57 Z1234 57),Z2348,Z3876,(R u57 Z1234 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1312,Z2359,Z3883⟩,⟨Z431,Z1534,Z2736,Z3994⟩,⟨Z771,Z1837,Z2909,Z4082⟩,⟨Z1043,Z2045,Z3574,Z1043⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u60 (R u28 Z1391 28) 60),Z2382,(R Z3928 u115 115)⟩,⟨(R u107 Z507 107),Z1622,(R u50 Z2770 50),Z4019⟩,⟨(R u65 Z824 65),Z1892,(R (R Z3207 u122 122) u125 125),Z4104⟩,⟨(R u70 Z1093 70),Z2124,Z3645,(R u70 Z1093 70)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1480 u89 89) u125 125),Z2437,Z3951⟩,⟨Z616,(R u1 Z1655 1),Z2808,Z4040⟩,⟨Z898,(R u70 Z1944 70),Z3317,Z4138⟩,⟨(R u71 Z1146 71),(R u60 (R u44 Z2240 44) 60),Z3780,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1514,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3975⟩,⟨(R u70 Z676 70),(R Z1742 u114 114),(R (R Z2881 u52 52) u64 64),Z4061⟩,⟨(R Z999 u92 92),(R u71 Z1993 71),Z3382,(R Z999 u92 92)⟩,⟨Z1198,(R (R Z2327 u105 105) u125 125),Z3833,Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1320 u89 89) u122 122),Z2363,Z3906⟩,⟨Z453,Z1550,(R Z2749 u113 113),(R Z4003 u115 115)⟩,⟨Z778,Z1848,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4088⟩,⟨(R Z1053 u69 69),Z2054,Z3589,(R Z1053 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1428,Z2398,Z3936⟩,⟨Z554,Z1629,Z2783,Z4024⟩,⟨(R u50 Z858 50),(R Z1902 u69 69),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4109⟩,⟨(R u70 Z1100 70),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3689,(R u70 Z1100 70)⟩⟩,⟨⟨(R u7 Z292 7),Z1490,(R Z2483 u108 108),Z3955⟩,⟨(R Z627 u69 69),(R u65 Z1679 65),Z2815,Z4046⟩,⟨Z925,(R u70 Z1950 70),Z3321,Z4145⟩,⟨(R u71 Z1153 71),Z2283,Z3789,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1519,(R (R Z2618 u52 52) u59 59),Z3979⟩,⟨(R u7 Z701 7),Z1746,Z2890,(R Z4065 u91 91)⟩,⟨Z1004,(R u71 Z2000 71),Z3390,Z1004⟩,⟨Z1207,Z2333,Z3854,Z1207⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1348 u59 59),Z2368,(R Z3910 u91 91)⟩,⟨Z460,Z1563,Z2753,Z4008⟩,⟨Z789,Z1866,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4093⟩,⟨(R u6 Z1063 6),(R u57 Z2070 57),Z3613,(R u6 Z1063 6)⟩⟩,⟨⟨Z190,(R Z1453 u61 61),Z2412,Z3943⟩,⟨(R (R Z578 u92 92) u108 108),(R Z1636 u92 92),Z2794,Z4030⟩,⟨Z873,(R u6 Z1920 6),Z3304,Z4115⟩,⟨(R u7 Z1113 7),(R (R Z2168 u105 105) u122 122),Z3733,(R u7 Z1113 7)⟩⟩,⟨⟨(R u71 Z302 71),Z1500,(R Z2487 u108 108),Z3962⟩,⟨(R u6 Z651 6),(R u50 Z1705 50),Z2824,Z4050⟩,⟨Z952,(R u7 Z1962 7),Z3335,(R Z4156 u115 115)⟩,⟨Z1163,(R Z2301 u61 61),Z3805,Z1163⟩⟩,⟨⟨(R u1 Z373 1),Z1525,(R (R (R Z2695 u114 114) u115 115) u124 124),Z3984⟩,⟨(R u71 Z721 71),(R u107 Z1783 107),Z2897,(R (R Z4071 u91 91) u115 115)⟩,⟨(R Z1025 u5 5),Z2005,Z3495,(R Z1025 u5 5)⟩,⟨(R u57 Z1225 57),Z2339,Z3873,(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u60 (R u28 Z1384 28) 60),Z2374,Z3917⟩,⟨Z469,(R (R Z1585 u91 91) u127 127),(R u50 Z2759 50),Z4015⟩,⟨(R u1 Z800 1),Z1883,Z3200,Z4098⟩,⟨(R u6 Z1076 6),(R u57 Z2083 57),Z3635,(R u6 Z1076 6)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1476 u89 89) u125 125),(R u107 Z2421 107),Z3947⟩,⟨Z596,Z1640,(R Z2804 u114 114),Z4035⟩,⟨(R Z894 u114 114),(R u70 Z1935 70),(R (R Z3311 u124 124) u127 127),Z4121⟩,⟨(R u7 Z1127 7),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z3757,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 Z310 71),Z1510,(R u57 Z2499 57),(R Z3968 u115 115)⟩,⟨(R u70 Z667 70),Z1720,(R (R Z2854 u115 115) u127 127),Z4055⟩,⟨Z981,(R u7 Z1971 7),Z3375,(R Z4161 u127 127)⟩,⟨Z1190,Z2317,Z3827,Z1190⟩⟩,⟨⟨(R u65 Z399 65),Z1530,(R Z2721 u61 61),Z3990⟩,⟨(R u71 Z729 71),(R u44 Z1804 44),Z2903,(R (R Z4076 u91 91) u127 127)⟩,⟨Z1035,Z2033,Z3524,Z1035⟩,⟨(R u57 Z1235 57),Z2351,Z3877,(R u57 Z1235 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
