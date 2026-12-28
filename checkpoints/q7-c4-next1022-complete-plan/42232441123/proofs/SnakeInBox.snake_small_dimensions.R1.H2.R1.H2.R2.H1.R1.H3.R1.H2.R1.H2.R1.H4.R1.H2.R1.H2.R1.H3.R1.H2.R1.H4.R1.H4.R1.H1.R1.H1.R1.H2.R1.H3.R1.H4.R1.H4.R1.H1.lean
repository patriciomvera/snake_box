import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s2474192 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (lf 58827831877675) (lf 99135164195684672269221896) (lf 61030211084363)) (node (node (lf 1302663) (lf 1187975) (lf 1302663) (lf 1302663)) (lf 97318524526761) (lf 8855446076609906966672) (lf 132507057660081)) (node (node (lf 10330573028833030750216) (lf 15033761832) (lf 10330573028833030750216) (lf 10330573028833030750216)) (lf 466985) (lf 136904298930389) (lf 3514795)) (node (node (lf 2885984291) (lf 126458467762266) (lf 2885984291) (lf 2885984291)) (lf 4228341791) (lf 1004422578034032798) (lf 3506487))) (node (node (node (lf 73733) (lf 3441021) (lf 73733) (lf 73733)) (lf 7315234859) (lf 12175328513094859710530) (lf 7315742797)) (node (node (lf 1812111379) (lf 14630838362) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 51132995510293) (lf 140754200232120)) (node (node (lf 4093878299) (lf 136351522422836) (lf 4093878299) (lf 4093878299)) (lf 34638576115739) (lf 14967087323) (lf 3326223)) (node (node (lf 3557138469) (lf 138554169589866) (lf 3557138469) (lf 3557138469)) (lf 1441185969377509408) (lf 9445746396616225063072) (lf 3342661))) (node (node (node (lf 1630343) (lf 1187973) (lf 1630343) (lf 1630343)) (lf 15906218149) (lf 15906480325) (lf 1135039063399415980)) (node (node (lf 117110136283283) (lf 12080783412) (lf 117110136283283) (lf 117110136283283)) (lf 103366241058964) (lf 52232775720983) (lf 1711436585126035516)) (node (node (lf 14832607389) (lf 119859250413626) (lf 14832607389) (lf 14832607389)) (lf 68723570860077) (lf 121510733455565) (lf 3522847)) (node (lf 88859811084653856798556166) (lf 5167980613) (lf 565285) (lf 3359063))) (node (node (node (lf 1417361) (lf 14630821978) (lf 1417361) (lf 1417361)) (lf 11879702695) (lf 16040714443) (lf 132507192058063)) (node (node (lf 118209782210711) (lf 15436226662) (lf 118209782210711) (lf 118209782210711)) (lf 104465886920854) (lf 66526426882133) (lf 141304157634800)) (node (node (lf 14966595743) (lf 117661971955796) (lf 14966595743) (lf 14966595743)) (lf 851282596235411612) (lf 6376087639) (lf 3457325)) (node (lf 26940786663433) (lf 98531217821735768226848774) (lf 8121098343) (lf 3514795)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375481) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736874783114616866) (lf 119311039013063) (lf 61030076801067)) (node (node (lf 1695903) (lf 12080701492) (lf 1695903) (lf 1695903)) (lf 797232803100295312) (lf 5704933395) (lf 9445818464107209818288)) (node (node (lf 50031738740763) (lf 136350717116456) (lf 50031738740763) (lf 50031738740763)) (lf 101717107974313) (lf 1117012018962530504) (lf 3211529)) (node (node (lf 6644129827) (lf 138553095848026) (lf 6644129827) (lf 6644129827)) (lf 105015911309471) (lf 123710025179345) (lf 3440955))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (lf 4094009381) (lf 1053955576194228418) (lf 8389533805)) (node (node (lf 10403094675) (lf 15436144742) (lf 10403094675) (lf 10403094675)) (lf 11363464596172608782372) (lf 12544200348022960848916) (lf 2072795)) (node (node (lf 4093878293) (lf 116560447045686) (lf 4093878293) (lf 4093878293)) (lf 11584834534455803985946) (lf 68725718605909) (lf 3277079)) (node (lf 99517413499043) (lf 5033730115) (lf 811043) (lf 3342663))) (node (node (node (lf 900799099506311300) (lf 12080685108) (lf 900799099506311300) (lf 900799099506311300)) (lf 3288719403) (lf 6376005711) (lf 7584211051)) (node (node (lf 1237015) (lf 12483436602) (lf 1237015) (lf 1237015)) (lf 11437260579666835947558) (lf 12617969311018801217558) (lf 141304224653533)) (node (node (lf 4228128799) (lf 131953878499386) (lf 4228128799) (lf 4228128799)) (lf 8389107765) (lf 139103322218709) (lf 3211559)) (node (lf 127004935774371) (lf 117111478853827) (lf 7449927751) (lf 3539287))) (node (node (node (lf 1679517) (lf 15436128358) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 8781650092566125297862) (lf 1080995317913600174)) (node (node (lf 2214780949) (lf 16107315312) (lf 2214780949) (lf 2214780949)) (lf 3825655861) (lf 8120901719) (lf 3162371)) (node (node (lf 12819095703) (lf 128657088397396) (lf 12819095703) (lf 12819095703)) (lf 1135011022027194524) (lf 6376054863) (lf 3211569)) (node (lf 97318121824421) (lf 127007486189767) (lf 8121016361) (lf 3359083)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (lf 102816082649251) (lf 936859236700815496) (lf 13355938164705535279146)) (node (node (lf 139273) (lf 12483354682) (lf 139273) (lf 139273)) (lf 3557187619) (lf 6107586627) (lf 811059)) (node (node (lf 10404369013426366930962) (lf 109963242962996) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 101717040857256) (lf 51133398278219) (lf 3260685)) (node (node (lf 93469629776035) (lf 16644833400) (lf 93469629776035) (lf 93469629776035)) (lf 105015575691422) (lf 141302345474265) (lf 3408193))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (lf 11879686315) (lf 6241755205) (lf 8389501005)) (node (node (lf 3556941843) (lf 16107233392) (lf 3556941843) (lf 3556941843)) (lf 11363464596172608667668) (lf 120960776315076) (lf 1794235)) (node (node (lf 10805813403) (lf 126456051843126) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 68725718556749) (lf 3473689)) (node (lf 810742502202318980) (lf 13356277955) (lf 7181459491) (lf 3244363))) (node (node (node (lf 237573) (lf 12483338298) (lf 237573) (lf 237573)) (lf 3154468903) (lf 7449731147) (lf 7449960551)) (node (node (lf 5838725143) (lf 14228267092) (lf 5838725143) (lf 5838725143)) (lf 11437260579116744491030) (lf 122609976533143) (lf 25636487230)) (node (node (lf 6375596059) (lf 117661166649416) (lf 6375596059) (lf 6375596059)) (lf 68723570810909) (lf 139103053717709) (lf 3375401)) (node (lf 100617059360931) (lf 954875284410613892) (lf 15973802150) (lf 3539291))) (node (node (node (lf 385041) (lf 16107217008) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 123709085573321) (lf 7584210993)) (node (node (lf 3825475607) (lf 16912621692) (lf 3825475607) (lf 3825475607)) (lf 8120639543) (lf 8120901705) (lf 3227907)) (node (node (lf 1318945) (lf 119861129461846) (lf 1318945) (lf 1318945)) (lf 516155) (lf 123710025195727) (lf 3375413)) (node (lf 101716705222821) (lf 127008023044291) (lf 925737) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 1663051) (lf 1941613)) (node (node (lf 1187977) (lf 14228185172) (lf 1187977) (lf 1187977)) (lf 3691405331) (lf 48933972369429) (lf 206716306915384)) (node (node (lf 120407194820755) (lf 15033860148) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399003) (lf 12765570287955625000986) (lf 3211535)) (node (node (lf 3557072931) (lf 136354877866086) (lf 3557072931) (lf 3557072931)) (lf 4094042145) (lf 8302034753247350751392) (lf 3547567))) (node (node (node (lf 581639) (lf 1089543) (lf 581639) (lf 581639)) (lf 11879686309) (lf 13758980293) (lf 132507057873069)) (node (node (lf 5704491029) (lf 16912539772) (lf 5704491029) (lf 5704491029)) (lf 103915996881045) (lf 120960574849172) (lf 208915598770268)) (node (node (lf 12684894365) (lf 138550679928886) (lf 12684894365) (lf 12684894365)) (lf 8389107771) (lf 123709890978005) (lf 3195163)) (node (lf 56628540153895) (lf 46734143692867) (lf 7315677221) (lf 3391829))) (node (node (node (lf 630813) (lf 14228168788) (lf 630813) (lf 630813)) (lf 7449468967) (lf 14027448519) (lf 7449927727)) (node (node (lf 84023517546408279781031942) (lf 14630920282) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 104465954168998) (lf 999917878962077846) (lf 141304224751857)) (node (node (lf 86441664369572614550798358) (lf 128656283091016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021037) (lf 9298154428528259072156) (lf 3195179)) (node (lf 6715398561535624495238) (lf 56630687899719) (lf 925799) (lf 3162463))) (node (node (node (lf 9961593105864873607174) (lf 16912523388) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288703017) (lf 132506252353741) (lf 132507192107217)) (node (node (lf 5973155861) (lf 109962437656616) (lf 5973155861) (lf 5973155861)) (lf 466997) (lf 123709622509769) (lf 3350935)) (node (node (lf 88521290514576) (lf 131955757547606) (lf 88521290514576) (lf 88521290514576)) (lf 516143) (lf 122610245099727) (lf 3522869)) (node (lf 828755251310133384) (lf 8486466157489704943750) (lf 8121098313) (lf 3457393))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 286725) (lf 286725)) (lf 58827831894059) (lf 114912455614661) (lf 61030211084331)) (node (node (lf 1433735) (lf 11274616839) (lf 1433735) (lf 1433735)) (lf 132503030849709) (lf 5839167571) (lf 1153054011731837136)) (node (node (lf 10330573028833030733832) (lf 126455112319016) (lf 10330573028833030733832) (lf 10330573028833030733832)) (lf 8120639529) (lf 136903762026697) (lf 3547567)) (node (node (lf 2886000675) (lf 128657491050586) (lf 2886000675) (lf 2886000675)) (lf 4228309039) (lf 123710025212121) (lf 3522871))) (node (node (node (lf 172037) (lf 3473789) (lf 172037) (lf 172037)) (lf 3288703013) (lf 12175328519692063703115) (lf 7315742765)) (node (node (lf 1812127763) (lf 1835015) (lf 1812127763) (lf 1812127763)) (lf 33538661834789) (lf 12544200349672429731908) (lf 16711876792)) (node (node (lf 6241361947) (lf 138550545711156) (lf 6241361947) (lf 6241361947)) (lf 32439015923739) (lf 999920078253801626) (lf 3162391)) (node (node (lf 88253503491431971867082756) (lf 136355548954736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441184869865881632) (lf 843875) (lf 3162439))) (node (node (node (lf 4899282953) (lf 11274616837) (lf 4899282953) (lf 4899282953)) (lf 15906349229) (lf 15906611405) (lf 1080994218401956012)) (node (node (lf 117110136348821) (lf 12214255633) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 52232641470487) (lf 17249050845)) (node (node (lf 1302559) (lf 15033909306) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 139103053766869) (lf 3227941)) (node (lf 88859811120685952352403462) (lf 5704851525) (lf 7315431461) (lf 3408215))) (node (node (node (lf 1679505) (lf 1835013) (lf 1679505) (lf 1679505)) (lf 12819243183) (lf 14966972615) (lf 132507192058031)) (node (node (lf 819742003734659206) (lf 15704342545) (lf 819742003734659206) (lf 819742003734659206)) (lf 1515577) (lf 5973401685) (lf 141304157634784)) (node (node (lf 10671579287) (lf 119860995244116) (lf 10671579287) (lf 10671579287)) (lf 1135011022429913260) (lf 52232909938719) (lf 3522861)) (node (lf 3288670247) (lf 118210990497987) (lf 7584145481) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (lf 10994736881380318601250) (lf 114912455614601) (lf 61030076604459)) (node (node (lf 1695919) (lf 12214255623) (lf 1695919) (lf 1695919)) (lf 1080961229026328720) (lf 6107619411) (lf 1153054011731607728)) (node (node (lf 50031738707987) (lf 138549740404776) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297269) (lf 1794139) (lf 3178765)) (node (node (lf 11208532131) (lf 15436873830) (lf 11208532131) (lf 11208532131)) (lf 105015844192430) (lf 141302345490649) (lf 3522875))) (node (node (node (lf 1220741) (lf 3408255) (lf 1220741) (lf 1220741)) (lf 7315234853) (lf 1053962173398212802) (lf 7584194605)) (node (node (lf 10403111059) (lf 15704342535) (lf 10403111059) (lf 10403111059)) (lf 11363464596172608782356) (lf 12544200349672429617172) (lf 2072763)) (node (node (lf 6241361941) (lf 117659958689846) (lf 6241361941) (lf 6241361941)) (lf 11584825526706189451290) (lf 51133398294557) (lf 3375385)) (node (lf 99517413531813) (lf 5570601027) (lf 7181492323) (lf 3424585))) (node (node (node (lf 237585) (lf 12214255621) (lf 237585) (lf 237585)) (lf 3288719399) (lf 7449747535) (lf 7584211047)) (node (node (lf 3691175955) (lf 13422362641) (lf 3691175955) (lf 3691175955)) (lf 11437260579666835947542) (lf 12617996333166656798742) (lf 1153060608667254972)) (node (node (lf 6375612447) (lf 136351925076026) (lf 6375612447) (lf 6375612447)) (lf 8389107757) (lf 123709890928797) (lf 3227943)) (node (lf 100617059377319) (lf 117111747289283) (lf 61029808365639) (lf 3359067))) (node (node (node (lf 1679533) (lf 15704342533) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 1712209) (lf 1076488969238724782)) (node (node (lf 3825393685) (lf 16643981329) (lf 3825393685) (lf 3825393685)) (lf 66524279136309) (lf 66526426865737) (lf 3187075)) (node (node (lf 14966579351) (lf 131955623329876) (lf 14966579351) (lf 14966579351)) (lf 1564735) (lf 6376054815) (lf 3244337)) (node (lf 101716168335525) (lf 127008023060679) (lf 6912811049) (lf 3391851)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (lf 837765199746654370) (lf 972888033719779464) (lf 13355929156955920744490)) (node (node (lf 270353) (lf 13422362631) (lf 270353) (lf 270353)) (lf 3557187603) (lf 6107586579) (lf 679987)) (node (node (lf 87421711769747) (lf 116560312827956) (lf 87421711769747) (lf 87421711769747)) (lf 136351858475176) (lf 51133398278171) (lf 3293453)) (node (node (lf 1351717) (lf 16913268860) (lf 1351717) (lf 1351717)) (lf 4228358193) (lf 123709890961569) (lf 3440961))) (node (node (node (lf 73735) (lf 3539327) (lf 73735) (lf 73735)) (lf 11611234469) (lf 7315497029) (lf 8389500973)) (node (node (lf 5704425491) (lf 16643981319) (lf 5704425491) (lf 5704425491)) (lf 103916265447589) (lf 990910679573102740) (lf 138554170359994)) (node (node (lf 10537361557) (lf 128655075131446) (lf 10537361557) (lf 10537361557)) (lf 4094124085) (lf 68725718556701) (lf 3490073)) (node (lf 1368103) (lf 13624713411) (lf 893027) (lf 3342667))) (node (node (node (lf 368645) (lf 13422362629) (lf 368645) (lf 368645)) (lf 4228243499) (lf 6375989319) (lf 7449960527)) (node (node (lf 5838921751) (lf 14362001425) (lf 5838921751) (lf 5838921751)) (lf 105015777091751) (lf 122060287959238) (lf 25636356158)) (node (node (lf 4228112407) (lf 119860189937736) (lf 4228112407) (lf 4228112407)) (lf 103916399665325) (lf 139103053717661) (lf 3408169)) (node (lf 127005338427555) (lf 1630279) (lf 15503769766) (lf 3178845))) (node (node (node (lf 647185) (lf 16643981317) (lf 647185) (lf 647185)) (lf 1450033) (lf 132505178595529) (lf 7583965233)) (node (node (lf 5972959255) (lf 98967321215016) (lf 5972959255) (lf 5972959255)) (lf 3825655849) (lf 123709622509781) (lf 3252619)) (node (node (lf 270367) (lf 15034138710) (lf 270367) (lf 270367)) (lf 4228309039) (lf 123710025195679) (lf 3391797)) (node (lf 101716705222793) (lf 127008023109831) (lf 991305) (lf 3309935)))) (node (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (lf 3288703019) (lf 58829979623499) (lf 7584194667)) (node (node (lf 1319057) (lf 14362001415) (lf 1319057) (lf 1319057)) (lf 3959840803) (lf 51132995624981) (lf 141303956054201)) (node (node (lf 837756402579759250) (lf 126455917625396) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064487979) (lf 12765570287955624935450) (lf 3244303)) (node (node (lf 29140078370853) (lf 138553901154406) (lf 29140078370853) (lf 29140078370853)) (lf 1441185969646010416) (lf 9445746397716005191840) (lf 3391811))) (node (node (node (lf 1122439) (lf 139269) (lf 1122439) (lf 1122439)) (lf 12685025453) (lf 14027432133) (lf 139104396091597)) (node (node (lf 5704687637) (lf 11274616849) (lf 5704687637) (lf 5704687637)) (lf 103366442524836) (lf 990910679573102740) (lf 208915598770236)) (node (node (lf 14832378013) (lf 109963645616186) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 123709890977997) (lf 3244315)) (node (lf 56628540137507) (lf 5167947843) (lf 6644342821) (lf 3424597))) (node (node (node (lf 630829) (lf 14362001413) (lf 630829) (lf 630829)) (lf 7449600047) (lf 14966989007) (lf 110620845065368920025317422)) (node (node (lf 100615985488019) (lf 1835025) (lf 100615985488019) (lf 100615985488019)) (lf 104465954168982) (lf 122060220711062) (lf 141304224751841)) (node (node (lf 10805829787) (lf 131954818023496) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 9298167940976408625308) (lf 3244331)) (node (lf 8486285992611741450374) (lf 56630687883331) (lf 991335) (lf 3277151))) (node (node (node (lf 1302673) (lf 139271) (lf 1302673) (lf 1302673)) (lf 7583703085) (lf 132506252353737) (lf 141303419363537)) (node (node (lf 10330428900450144256008) (lf 116559507521576) (lf 10330428900450144256008) (lf 10330428900450144256008)) (lf 8120639541) (lf 136904298930391) (lf 3416479)) (node (node (lf 123156108116112) (lf 136353804124246) (lf 123156108116112) (lf 123156108116112)) (lf 516127) (lf 122610245099679) (lf 3359031)) (node (lf 828759099802173576) (lf 1646665) (lf 7583899689) (lf 3482023))))) (node (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (lf 58827831861283) (lf 119310502125765) (lf 59930565173291)) (node (node (lf 1695879) (lf 11275395112) (lf 1695879) (lf 1695879)) (lf 132503030849705) (lf 6107603027) (lf 1153054011731837104)) (node (node (lf 1269787) (lf 128654135607336) (lf 1269787) (lf 1269787)) (lf 991289) (lf 136904298930377) (lf 3383707)) (node (node (lf 3422871587) (lf 131956025983066) (lf 3422871587) (lf 3422871587)) (lf 4228309023) (lf 123710025212113) (lf 3359035))) (node (node (node (lf 303109) (lf 3539325) (lf 303109) (lf 303109)) (lf 4094042157) (lf 120410282221763) (lf 68726792478797)) (node (node (lf 5570256915) (lf 1835143) (lf 5570256915) (lf 5570256915)) (lf 29140480991253) (lf 12544200349672429731860) (lf 140754200232120)) (node (node (lf 2214830101) (lf 102266795671606) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051498) (lf 1810525) (lf 3211543)) (node (node (lf 95119098552483) (lf 138554572243056) (lf 95119098552483) (lf 95119098552483)) (lf 1597507) (lf 876643) (lf 3211591))) (node (node (node (lf 79791760605864921497911300) (lf 11275378728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709976289488486564) (lf 8707854109071898132676) (lf 1135037413930401964)) (node (node (lf 810733704834072708) (lf 12215001142) (lf 810733704834072708) (lf 810733704834072708)) (lf 34638307680279) (lf 12617996333166656897094) (lf 16980484317)) (node (node (lf 2214846491) (lf 126456320278586) (lf 2214846491) (lf 2214846491)) (lf 4094074925) (lf 121510733455517) (lf 3309861)) (node (lf 96218610196643) (lf 5704884293) (lf 1603340847549022244) (lf 3424599))) (node (node (node (lf 1417349) (lf 1835141) (lf 1417349) (lf 1417349)) (lf 16040468655) (lf 16040714439) (lf 131407411994831)) (node (node (lf 963857191810515078) (lf 15704662122) (lf 963857191810515078) (lf 963857191810515078)) (lf 3825655861) (lf 66526426882121) (lf 141304157569248)) (node (node (lf 12819095707) (lf 15034122324) (lf 12819095707) (lf 12819095707)) (lf 1135011022429913244) (lf 6376087631) (lf 3457327)) (node (lf 3288670245) (lf 127007083520195) (lf 7584145449) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (lf 96218878664867) (lf 114912455598217) (lf 13355938164705535475786)) (node (node (lf 927837191354318982) (lf 12214919222) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691421747) (lf 5839151171) (lf 1153054011597390000)) (node (node (lf 10404224882845128286226) (lf 100067638165556) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297257) (lf 52233044189259) (lf 3195149)) (node (node (lf 11476967587) (lf 15705309290) (lf 11476967587) (lf 11476967587)) (lf 105015844192414) (lf 141302345490641) (lf 3350935))) (node (node (node (lf 1351813) (lf 3441023) (lf 1351813) (lf 1351813)) (lf 7315365933) (lf 5167996997) (lf 68727060930637)) (node (node (lf 84672462880915) (lf 15704580202) (lf 84672462880915) (lf 84672462880915)) (lf 11363446580124630417428) (lf 121510599237781) (lf 1925339)) (node (node (lf 6241624093) (lf 119858981978166) (lf 6241624093) (lf 6241624093)) (lf 11584834533905444192282) (lf 68725718605901) (lf 3408153)) (node (lf 774711505958748292) (lf 5033746499) (lf 6913024067) (lf 3457353))) (node (node (node (lf 368657) (lf 12214902838) (lf 368657) (lf 368657)) (lf 4228259887) (lf 5302214727) (lf 7584211023)) (node (node (lf 5838659603) (lf 13422960712) (lf 5838659603) (lf 5838659603)) (lf 11437233557518980268054) (lf 12617996332616565440534) (lf 7449862207)) (node (node (lf 2080595991) (lf 138550948364346) (lf 2080595991) (lf 2080595991)) (lf 8389107741) (lf 139103322218701) (lf 3260711)) (node (lf 127005338443943) (lf 117111747322053) (lf 131407143297191) (lf 3391835))) (node (node (node (lf 918828892453732484) (lf 15704563818) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452263) (lf 12396576851988690042896) (lf 1974385)) (node (node (lf 5972877333) (lf 16644186232) (lf 5972877333) (lf 5972877333)) (lf 3825655849) (lf 5973385289) (lf 3195139)) (node (node (lf 14966841503) (lf 136353669906516) (lf 14966841503) (lf 14966841503)) (lf 4228341815) (lf 12913148743045081579550) (lf 3309873)) (node (lf 101716705222823) (lf 118211393151171) (lf 991345) (lf 3441003)))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (lf 1053937981860438178) (lf 972891882211819656) (lf 13355938164155175485482)) (node (node (lf 401425) (lf 13422878792) (lf 401425) (lf 401425)) (lf 3959873587) (lf 1744981) (lf 203416228479026)) (node (node (lf 120407194837147) (lf 117659824472116) (lf 120407194837147) (lf 120407194837147)) (lf 136351858458792) (lf 52232909905947) (lf 3326221)) (node (node (lf 29139809902627) (lf 128658296356966) (lf 29139809902627) (lf 29139809902627)) (lf 4228358177) (lf 123709622460577) (lf 3506497))) (node (node (node (lf 188423) (lf 57349) (lf 188423) (lf 188423)) (lf 12684992683) (lf 7315628109) (lf 139104396091627)) (node (node (lf 46732801122323) (lf 16644104312) (lf 46732801122323) (lf 46732801122323)) (lf 103916265447573) (lf 120960776315028) (lf 2072701)) (node (node (lf 12684861595) (lf 131953610063926) (lf 12684861595) (lf 12684861595)) (lf 4094124077) (lf 12839352759550854397980) (lf 3522841)) (node (lf 30239321546787) (lf 13624729795) (lf 811045) (lf 3178833))) (node (node (node (lf 630789) (lf 13422862408) (lf 630789) (lf 630789)) (lf 7449468971) (lf 7449731143) (lf 7449960495)) (node (node (lf 47832446984211) (lf 14362484822) (lf 47832446984211) (lf 47832446984211)) (lf 101717107859607) (lf 122060287959190) (lf 210014103650366)) (node (node (lf 6375596055) (lf 15034024008) (lf 6375596055) (lf 6375596055)) (lf 103916399665309) (lf 8265136760400524181660) (lf 3457321)) (node (lf 127005875298467) (lf 47833655337027) (lf 130857387475110) (lf 3277149))) (node (node (node (lf 385055) (lf 16644087928) (lf 385055) (lf 385055)) (lf 3288719401) (lf 132506252353743) (lf 13577312605488510795824)) (node (node (lf 5973155863) (lf 100066832859176) (lf 5973155863) (lf 5973155863)) (lf 8120639543) (lf 119311441764553) (lf 3285391)) (node (node (lf 270365) (lf 126458199326806) (lf 270365) (lf 270365)) (lf 4228309023) (lf 123710025162959) (lf 3424565)) (node (lf 828759099802173604) (lf 7896134315035445444742) (lf 991273) (lf 3342703)))) (node (node (node (node (lf 873787397950718084) (lf 3391869) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020251173) (lf 58829979639883) (lf 68727060930667)) (node (node (lf 1450129) (lf 14362402902) (lf 1450129) (lf 1450129)) (lf 3959840787) (lf 51133264076821) (lf 17181909208)) (node (node (lf 1286173) (lf 128654940913716) (lf 1286173) (lf 1286173)) (lf 33539064422427) (lf 12765561280206010400794) (lf 3260687)) (node (node (lf 3020234789) (lf 131957099724906) (lf 3020234789) (lf 3020234789)) (lf 1441185969646010400) (lf 9445746397716005126304) (lf 3490115))) (node (node (node (lf 1237127) (lf 1187845) (lf 1237127) (lf 1237127)) (lf 15906250925) (lf 15906513101) (lf 139104396091565)) (node (node (lf 46732801187861) (lf 11275477032) (lf 46732801187861) (lf 46732801187861)) (lf 103366442524820) (lf 1761367) (lf 208915598639164)) (node (node (lf 12684861589) (lf 116560715481146) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 139103322218715) (lf 3277083)) (node (lf 56628540203047) (lf 5704818755) (lf 892997) (lf 3490133))) (node (node (node (lf 9887797121271134814212) (lf 14362386518) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 91277957943850287122169894) (lf 16040730831) (lf 132507192090855)) (node (node (lf 118208171532435) (lf 1835153) (lf 118208171532435) (lf 118208171532435)) (lf 101167352037526) (lf 1777753) (lf 141304224686305)) (node (node (lf 10805829783) (lf 136352864600136) (lf 10805829783) (lf 10805829783)) (lf 139100905971885) (lf 1826911) (lf 3260715)) (node (lf 1384489) (lf 56630687948871) (lf 843849) (lf 3318163))) (node (node (node (lf 1433745) (lf 1187847) (lf 1433745) (lf 1433745)) (lf 7583703081) (lf 8265082710607389065360) (lf 141303419363505)) (node (node (lf 10330573028833030750228) (lf 117659019165736) (lf 10330573028833030750228) (lf 10330573028833030750228)) (lf 3825639465) (lf 136903762043081) (lf 3449251)) (node (node (lf 1335331) (lf 138552827412566) (lf 1335331) (lf 1335331)) (lf 4228341815) (lf 1008928926708908190) (lf 3408183)) (node (lf 828759099802157192) (lf 40136939708425) (lf 8120770601) (lf 3359091))))) (node (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (lf 10994520702001000833058) (lf 110514274869385) (lf 61030076801099)) (node (node (lf 1433759) (lf 12080021511) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 5704933443) (lf 1085498367919390896)) (node (node (lf 50031738724379) (lf 131952670539816) (lf 50031738724379) (lf 50031738724379)) (lf 8120639529) (lf 1008925627905638600) (lf 3178761)) (node (node (lf 3422904355) (lf 136354072559706) (lf 3422904355) (lf 3422904355)) (lf 105015911309487) (lf 141302345490653) (lf 3391803))) (node (node (node (lf 565253) (lf 3359103) (lf 565253) (lf 565253)) (lf 7315267629) (lf 981897982156300482) (lf 68726792478765)) (node (node (lf 10134659219) (lf 15435874311) (lf 10134659219) (lf 10134659219)) (lf 93089501971846011145191444) (lf 12544182333624451366932) (lf 2072811)) (node (node (lf 6241394717) (lf 109963377180726) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051482) (lf 51133398294605) (lf 3227927)) (node (node (lf 99517145063587) (lf 138555109113976) (lf 99517145063587) (lf 99517145063587)) (lf 4765294659) (lf 811075) (lf 3227975))) (node (node (node (lf 756683911430455428) (lf 12080021509) (lf 756683911430455428) (lf 756683911430455428)) (lf 1433647) (lf 1695823) (lf 1957999)) (node (node (lf 954848892909928580) (lf 12482723857) (lf 954848892909928580) (lf 954848892909928580)) (lf 34638307581975) (lf 12617996333166656897046) (lf 16980484285)) (node (node (lf 2214846487) (lf 128655343566906) (lf 2214846487) (lf 2214846487)) (lf 4094074909) (lf 123709890928845) (lf 3162407)) (node (lf 100616656707747) (lf 97926090784102505085681668) (lf 1892455) (lf 3490135))) (node (node (node (lf 1417373) (lf 15435874309) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 16040845519) (lf 131407411994799)) (node (node (lf 963870385950048390) (lf 16107044881) (lf 963870385950048390) (lf 963870385950048390)) (lf 31339772813353) (lf 5973401673) (lf 141303889133792)) (node (node (lf 14966579355) (lf 126458065109076) (lf 14966579355) (lf 14966579355)) (lf 1135011022429847708) (lf 6376087583) (lf 3178801)) (node (lf 89462576903014139050622984) (lf 118211393167559) (lf 8121016393) (lf 3424613)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (lf 102815948431523) (lf 972891882211819716) (lf 13355938164705535475754)) (node (node (lf 1187857) (lf 12482723847) (lf 1187857) (lf 1187857)) (lf 3959857203) (lf 5839151123) (lf 811091)) (node (node (lf 10404368998033204142098) (lf 102266661453876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280873) (lf 52233044189211) (lf 3244301)) (node (node (lf 11476983971) (lf 16107962480) (lf 11476983971) (lf 11476983971)) (lf 105015844126878) (lf 123709890961617) (lf 3375425))) (node (node (node (lf 1613957) (lf 3473791) (lf 1613957) (lf 1613957)) (lf 90673421238059478307651620) (lf 6241755211) (lf 68727060930605)) (node (node (lf 1220629) (lf 16107044871) (lf 1220629) (lf 1220629)) (lf 11363464594523139899412) (lf 121510330671253) (lf 1925307)) (node (node (lf 85837127663781805736280084) (lf 15033876534) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855787295844155546) (lf 68725718605853) (lf 3424537)) (node (lf 810742502000967812) (lf 97322144410151951708749891) (lf 7181459523) (lf 3195211))) (node (node (node (lf 630801) (lf 12482723845) (lf 630801) (lf 630801)) (lf 7449485359) (lf 6375989323) (lf 7584210991)) (node (node (lf 3691241495) (lf 14227767313) (lf 3691241495) (lf 3691241495)) (lf 11437260579666835849238) (lf 122610110881943) (lf 25636487262)) (node (node (lf 4228112411) (lf 116561655005256) (lf 4228112411) (lf 4228112411)) (lf 68723570810925) (lf 139103322218653) (lf 3309863)) (node (lf 127005875314855) (lf 918844288368394372) (lf 15973802182) (lf 3490139))) (node (node (node (lf 253969) (lf 16107044869) (lf 253969) (lf 253969)) (lf 16040583343) (lf 12396716465226540220432) (lf 62129856946225)) (node (node (lf 2214780937) (lf 16912449553) (lf 2214780937) (lf 2214780937)) (lf 466999) (lf 8120901717) (lf 3219847)) (node (node (lf 8191210140627843104918) (lf 138552693194836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341791) (lf 123710025195735) (lf 3309875)) (node (lf 101716168335497) (lf 127007486173379) (lf 925769) (lf 3457387)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 1053944579064422562) (lf 972891882211803272) (lf 1071986469458493610)) (node (node (lf 663569) (lf 14227767303) (lf 663569) (lf 663569)) (lf 3691405347) (lf 51133264076883) (lf 2039929)) (node (node (lf 102815008776339) (lf 119858847760436) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 12765570287955625001034) (lf 3162383)) (node (node (lf 2751766563) (lf 131956831289446) (lf 2751766563) (lf 2751766563)) (lf 4228259873) (lf 9445746397716005191888) (lf 3522881))) (node (node (node (lf 319495) (lf 1105925) (lf 319495) (lf 319495)) (lf 15906218155) (lf 14027432139) (lf 132507057873101)) (node (node (lf 3557007381) (lf 16912449543) (lf 3557007381) (lf 3557007381)) (lf 101716973625493) (lf 118761551593620) (lf 68726792364093)) (node (node (lf 10805813397) (lf 136351656640566) (lf 10805813397) (lf 10805813397)) (lf 4094124061) (lf 12839492372788972978204) (lf 3162395)) (node (lf 30239724216359) (lf 1613893) (lf 7315677253) (lf 3375445))) (node (node (node (lf 368669) (lf 14227767301) (lf 368669) (lf 368669)) (lf 4228243495) (lf 7449862223) (lf 7449927759)) (node (node (lf 47832447049751) (lf 14630469649) (lf 47832447049751) (lf 47832447049751)) (lf 105015642742935) (lf 118761685827734) (lf 210014103650366)) (node (node (lf 6375858207) (lf 126457259802696) (lf 6375858207) (lf 6375858207)) (lf 139100906021045) (lf 9298167940976811278492) (lf 3162411)) (node (lf 127005875364007) (lf 47834058006599) (lf 130857387475110) (lf 3342685))) (node (node (node (lf 647215) (lf 16912449541) (lf 647215) (lf 647215)) (lf 7583703087) (lf 132505178579145) (lf 141303419363565)) (node (node (lf 5972959253) (lf 102265856147496) (lf 5972959253) (lf 5972959253)) (lf 3825639465) (lf 136903762043093) (lf 3326211)) (node (node (lf 123705863954589) (lf 128657222615126) (lf 123705863954589) (lf 123705863954589)) (lf 516151) (lf 123710025162911) (lf 3506485)) (node (lf 792726454291169416) (lf 8486430125394151096454) (lf 598057) (lf 3375473)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 4094009387) (lf 58829979607107) (lf 8389501035)) (node (node (lf 1712273) (lf 14630469639) (lf 1712273) (lf 1712273)) (lf 92484965266054652776169490) (lf 48933972254741) (lf 17181909176)) (node (node (lf 1946378261) (lf 131953475846196) (lf 1946378261) (lf 1946378261)) (lf 34638576115755) (lf 12765570287405265141786) (lf 3293455)) (node (node (lf 3557105701) (lf 136355146301546) (lf 3557105701) (lf 3557105701)) (lf 1441185969645944864) (lf 9445746397715736690848) (lf 3195205))) (node (node (node (lf 1368199) (lf 1089553) (lf 1368199) (lf 1368199)) (lf 12684992677) (lf 14832738501) (lf 1135039063399416012)) (node (node (lf 117108525670547) (lf 12080021521) (lf 117108525670547) (lf 117108525670547)) (lf 101167217803412) (lf 52232775721043) (lf 1711436585126035516)) (node (node (lf 14832345237) (lf 117660227125306) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 123709890977949) (lf 3522845)) (node (lf 88858040197222780681601030) (lf 46734412161093) (lf 892965) (lf 3539285))) (node (node (node (lf 1286289) (lf 14630469637) (lf 1286289) (lf 1286289)) (lf 11879702699) (lf 13893198023) (lf 132507192090799)) (node (node (lf 118209782145171) (lf 15435874321) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552431766) (lf 48934106603593) (lf 141303956250849)) (node (node (lf 12819112095) (lf 138551887888456) (lf 12819112095) (lf 12819112095)) (lf 139100905971869) (lf 52232909938767) (lf 3309867)) (node (lf 2751782949) (lf 98531217785703672605851654) (lf 843817) (lf 3342687))) (node (node (node (lf 1695889) (lf 1105937) (lf 1695889) (lf 1695889)) (lf 91882494582086001678942224) (lf 8855378520966094717072) (lf 132507191877809)) (node (node (lf 10330573028832359645192) (lf 119858042454056) (lf 10330573028832359645192) (lf 10330573028832359645192)) (lf 8120639541) (lf 123709622493385) (lf 3482023)) (node (node (lf 2617548835) (lf 15034171482) (lf 2617548835) (lf 2617548835)) (lf 4228341807) (lf 1008928926440472734) (lf 3424567)) (node (lf 1400875) (lf 5436416071) (lf 1925227) (lf 3391859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26444b284e112e5 0x176c2f689969353 0x26642ec89a29357 0x23124d5c9ab135b) (w 0x30c03689af85de 0x26a64d486989363 0x26ce1f581cf0ba5 0x20824dac1c90ba5)) (q (w 0x26e635c89b78dfa 0x1c624ddc71900f1 0x2403c86ed1032 0x26fe1e18954937b) (w 0x1aea4e0c3eb09a5 0x271631489c38692 0x1dea4e3c37d0da1 0x272e40489c99052))) (q (q (w 0x17437488170e15 0x224e7c009139b 0x1bbc38649d18dd2 0x275638c89d380ba) (w 0x273600481a11399 0x1eda4ebc7710555 0x137425249d98e0a 0x27762ec898a93b7)) (q (w 0x1dcc15549df931e 0x26fc4b249e18df6 0x278e4ec87c0937f 0x25524f2c0d30595) (w 0x2bc25249e78bde 0x27ae05d891893d3 0x263a4f6c81f1015 0x9bc04649ef8bb2)))) (q (q (q (w 0x1fa641487e893e3 0x270c30689f39036 0x18324fac5a50c3e 0x183a4fbc5a50c3e) (w 0x27c24fcc5a50c36 0x92410349f188ca 0xe7407482ca93f7 0x1dc43c7877f0556)) (q (w 0x209c41687050dfa 0x13dc26a49fd851a 0x1bb42d3800893ff 0x18bc02e4a018dde) (w 0xcfc1544a038c5a 0x1fc43ae4a05851e 0x408682070e7a 0x281e02980510006))) (q (q (w 0x1a72504c3eb0ba5 0x283627d8a0b8dbe 0x9f4507c86310de 0x284e18582dc9423) (w 0x1dca50ac48510ad 0x13d426b49ed93da 0x286624284a6942f 0x286e26283d30ba5)) (q (w 0x214a3d3c8070f4d 0x216c50eca090bee 0x287e43381b301a6 0x1f14510c80f1059) (w 0x1c143e08a1a9447 0x284c42382a70ee2 0x157c24585f510e6 0x1ca4087807901b2))))) (q (q (q (q (w 0x1bcc37a87390e36 0x1d243a5874d0dde 0x219c50f884b0386 0x8c0018001106a) (w 0x324028883b004a 0xc8c0d980f301e2 0x5341288a07063a 0xfac50b42a78bbe)) (q (w 0x9401182ac863b 0x2322afc28f0647 0x20f441b8389070e 0x1e1250fc2e11437) (w 0x289e1928a258e0a 0x211a514c28f0559 0x219a515ca130abe 0x28760d981b9143a))) (q (q (w 0x20d403b85df0385 0xccc19240778006 0x1dc03c82570387 0x157c3b887050f0a) (w 0x1c6c3a6810d051e 0x1bbc37986f50e72 0x1c943938729108e 0x287442580d91426)) (q (w 0x20d442d85f510e6 0x324028883b0002 0xa9c0d980f1029a 0x1d2e403874a80ef) (w 0x1a7250ec36b05c1 0x28741cd4a2d8a02 0x28ac3b986fb0f22 0x211c50f884f0666)))) (q (q (q (w 0x28741924a2f9426 0x1dc438287850666 0x284c4238a2b051e 0x28c635588769457) (w 0x1c143b882b10692 0x1e412c86d1104e 0xb84377836b0e32 0x28ac427810d0e72)) (q (w 0x940118001106a 0x284c42380511076 0x21cc51784470366 0x1dc069884b0bea) (w 0x53406482a703c6 0x209a03bc1b301e2 0x28ae40482a79052 0x27f43684a2f8da2))) (q (q (w 0x21dc43783490c96 0xc3c36d86df108e 0x218c27d86a30d3a 0x28d618786a29467) (w 0x1dda51bc81f0f71 0x1c043de4a398fc2 0x28f618482dc9477 0x214a51fca2b0d31)) (q (w 0x176c43385f31412 0x202c34c4a418366 0x29163dc8a438df6 0x283a523c5db10cd) (w 0x219c50488530bde 0x290443981b31466 0x1dc42180f1058e 0x1e140e14a0f90b6)))))) (q (q (q (q (q (w 0x9442af87710e0a 0x4340df828f04ae 0x1bd442387390e9a 0x1c943948a3d0dde) (w 0x20d4507884b01b2 0x32402880030002 0x210c0d980f1029a 0x1c0c3bc41c380ee)) (q (w 0x1d3632c80788e53 0x290c3b947798e32 0x211c519c2ad141f 0x940118a41947a) (w 0x212c42181b30192 0x3cc03b81c301a6 0x209c3684a4381e2 0x202412c8a498e0a))) (q (q (w 0x1bbc38c869900f2 0x43450f8739088e 0x28f4423828f109e 0x14441d8001106a) (w 0x212c4218a430366 0x3cc03b81c301a6 0x290e064814d01e2 0x290c439830d05b9)) (q (w 0x34c42588430366 0x290e06480770386 0x28f44238a0f0551 0xb7c1868873004a) (w 0x1ce408683210632 0x95c0df87490dde 0xc000883506d6 0x212c42181b300a2)))) (q (q (q (w 0x1dc0e180d31486 0x3cc078814d0192 0x6fe32385d080ef 0x1dec38288090d31) (w 0x157436941c38592 0x13cc521c4d50e93 0x1ee425388571497 0x202c38286fb104e)) (q (w 0x293601380231012 0x70c34988630d32 0x1b4422b874c8387 0x202438288270da6) (w 0x1d3641d88350d32 0x210a527c5f51085 0x73c5204a518bd2 0x211c14780250046))) (q (q (w 0x290652781cf147a 0x218a529c55d09a9 0x29044334a4b9496 0x1ce438d810d0e9a) (w 0x1c9439386ef0de6 0x20d40e1884b01b2 0x53406480510002 0x216c03b80f301e2)) (q (w 0x290627d88628387 0x27243b84a55946a 0xa3415682c914af 0x211a52cc0250046) (w 0x1a7252aca5914aa 0x28440f34a5989fa 0x1dec382875114b7 0x27fa52ec0250042))))) (q (q (q (q (w 0x1ee425388570e92 0x1d4c38286fb104e 0x8450881e70ea2 0x1a4c01380250046) (w 0x29544218a5d0592 0x284627b869c8e93 0xe3c52ac57709a9 0x284c16d81cb14bb)) (q (w 0x21ba52fc4fb061a 0x298636f86d10c96 0x1dc438288270d4a 0x13ec52f88471452) (w 0xc5c012802310c6 0x8c50c4a29861a 0x73c16e4a19804e 0xc34514886714c7))) (q (q (w 0x299618586a29453 0x1c144138a610d39 0x211c14782ad0ee2 0x9401184fb14ca) (w 0x75c52e4a6790c6 0x13ec509830b05b6 0x1bec3a98a5a94bb 0x211c14782ad0ee6)) (q (w 0x8c010886314ba 0x299c4338317004a 0x1a8a514ca291086 0x28a40864a5b89ee) (w 0x36439286ef0e72 0x441a87491096 0x3c40a680c900a2 0x70c439807701e6)))) (q (q (q (w 0xa9c3b841c390b6 0x28a618482da8e93 0x202c52ec81f1039 0x1ce440c872494cf) (w 0xdc41bb810d01b2 0x5340288001106a 0x12c20e1c1c314d3 0x28a44214a6b8796)) (q (w 0x1dc441487fc9453 0x28b442b4a6d8d2a 0x29c619c86bc94df 0x1f4c42788770a6a) (w 0x1cdc37586b10d52 0x1584253885f021e 0x1ee440e86d30986 0x202c38286fb104e))) (q (q (w 0x8c00086991012 0x53402a8051004e 0x29ce0e180f301e2 0x215a53ac30b05b5) (w 0x1a742618501094e 0x1b6c01380230da6 0x1ef43b88705104e 0x129a53bc7770e02)) (q (w 0x1aac4274a798906 0x29dc53dc2b10666 0x29d442380250046 0x205c3e94a7d8192) (w 0x129c03c85350e2e 0x130c2b48561049e 0x1b44369839b0d7a 0x209c3c888210f7a))))))) (q (q (q (q (q (q (w 0x1c1437d86fd0e02 0x1dc43b987750eee 0x29f443b83490562 0x29cc4398a75108e) (w 0x9c0128023106a 0x53402a80511076 0x3cc069884b10c6 0x1f4e0e180c901e2)) (q (w 0x1b6c53ec30b0d3d 0x29fc53d884694ff 0x29de012802314ee 0x1b441cd866f0d75) (w 0x1bf441387911042 0x1eec53dc7050df6 0x29e253fc7b70f72 0x1a8a540c0270046))) (q (q (w 0x2a0442b8a838a02 0x29fe36f886f14fe 0x1dc43b98a7b0ee9 0x9401183490562) (w 0x13141ff846c94f7 0x1bf43fb87c50cea 0x1b4c413882d0e0a 0x1584324861d0f6a)) (q (w 0x217c43586eb0916 0x1ac43578737088e 0xe64427810d1436 0x211c1858a7f0672) (w 0x436f886f14f6 0x218c02a80511076 0x1ef45408a6e87ff 0xac23fbc7770e02)))) (q (q (q (w 0x29f442387f70692 0x21cc53b887707fe 0x534012802314e6 0x34c42580f301e2) (w 0xffe3e988630386 0xac40f38a29108d 0x1bec37f87730eaa 0x8c010880b1022)) (q (w 0xb6a3e9c36b004a 0x1d4c0f38843061a 0x211c15887730df6 0x1f4c34c887314ea) (w 0xdac01280230042 0x1fde0f388428fa7 0xffc1cb83950fa5 0x1dc07980f10192))) (q (q (w 0x1de0e180d31096 0x3c616d8309149d 0x70e38288270da5 0x1b3a1ffc64d0d9d) (w 0x1dc23e9c4c508aa 0x176443341c38386 0x140c3514a1b839e 0x1b74338886e9453)) (q (w 0x19c61d086d110c6 0x1c64527c8190e71 0x1a72537c079021e 0x19c434c88731482) (w 0x1e4c3958705104e 0x1c04409872f0dfa 0x194c36846718e66 0x1abc38c886b00f2))))) (q (q (q (q (w 0x213c08687390dde 0xe741d083390496 0x14441d8001106a 0x1e4c3958705104e) (w 0x19c443b872f0dfa 0x215a338c14d058e 0x1a4c43984a713fe 0x1b4c16486990aba)) (q (w 0x9c011867106ee 0x1c14413877b0192 0x1cb437d87b90e56 0x19c639987011026) (w 0x29ce36984570da1 0x8c01086710205 0x19c642582ef00ee 0x21ba53bca351085))) (q (q (w 0x219a542c6dd0bda 0x285c13f83eb0372 0x43439b86eb0ece 0xe741d083390496) (w 0x14c028883b0002 0x1c144138a42950f 0x2a1c544c78f1487 0x2a1443b86e10cda)) (q (w 0x13c442b886310a6 0x1374177869709de 0x2a1636d88628dc3 0x184434786b70a2d) (w 0x1bec3e687eb0c2a 0x194c20e86d31056 0x217c43580790aba 0x1ac4357871909aa)))) (q (q (q (w 0x43450387390dde 0xe8419c824b109e 0x20ec0008835073a 0x184643b8a8900a2) (w 0xbbc3708873150a 0x137434e461589ba 0x281e34e88728dc3 0x15dc2d0813702f1)) (q (w 0x12d450b84d50806 0x218c42985490962 0x20f427784f110ae 0x13745038a8789ba) (w 0x203440787929513 0x185454486109517 0x1cda308c4dd05de 0x2a263b38615902e))) (q (q (w 0x1842546c6fd1019 0x1dc0a680c9058e 0xb1e42d86711096 0x184650b83eb148d) (w 0x2a3e3bd88290f1d 0xa5419c82c9073a 0x2a4e1e684b09523 0x13c442b861110a5)) (q (w 0x1924307461189de 0x218c36f886f0c3a 0x27ec34886af10d6 0x1fac3bf83a10592) (w 0x1c1437d86fd0f1e 0x1b4c413882b105a 0x14c00189ff0aba 0x2a1443b8a91109e)))))) (q (q (q (q (q (w 0xe177861110e6 0x12a429486b110bd 0x2a5601380230f6e 0x157454bc3eb09b1) (w 0x2a6653086d310ce 0x2a543bf86930591 0x209c41687050dfa 0x13b443188531532)) (q (w 0x1bd43ae800310ae 0x2a44427810d0e7a 0x18444398a8510ee 0x137417780510002) (w 0x9fa001c84b10b6 0x1e3c1d085e10bd2 0x23441382470e0a 0x15742bb88670da6))) (q (q (w 0x285c26a846307d6 0x20f441b80531076 0x1cdc375876700a7 0x214c43b8a91021a) (w 0x21cc2788a8710c6 0xbbc02880010d3a 0x13bc50345e989ba 0xc26e85e910ae)) (q (w 0xb1c534884b10b6 0x1dc0a680c90ce2 0x2884368400390b6 0x17a627b8a34858f) (w 0x204c338c7e10e65 0x1b237ac6990206 0x207c3f247378c7a 0x1f962b784d48ebb)))) (q (q (q (w 0x1dca503ca1910be 0x112c3674a21903e 0x157c53288468897 0x93c03c4a8789ba) (w 0x1b4436983a10aca 0x1c1437d88270f22 0x20ec41a87710ee6 0x28843c84a87950e)) (q (w 0x2a5618586a09523 0x21ca54dc7910739 0x1c6c03b80f5150e 0x43c08687270de6) (w 0x36439286ef0e72 0x441a80030586 0x21da543c051029a 0x2a161ce8339150a))) (q (q (w 0x211c5428a411529 0x1bf43b987930abe 0x40c396872f0df6 0x209a2afc0230042) (w 0x297c43146fd93b2 0xbe418088471086 0x1a7a2afc55f062e 0x9ac04649d985c6)) (q (w 0x324543855e94bf 0x1ce4086885b00ee 0xb0c06c87250dde 0x53400088350006) (w 0x157e534887300a2 0x40c1588a210e59 0x1c9601280230042 0x13bc42b84dd00a5))))) (q (q (q (q (w 0x29a4278885310c6 0x216c03b80c901ea 0x36439186eb0ece 0x53441a80030586) (w 0x28f2029c55f0002 0x8437a4a69839e 0x73c52346f58046 0xbfc4218847147a)) (q (w 0x1bd637a8a47860e 0x1bd2542c3eb0b9d 0x157c00180770192 0x29dc423400380a6) (w 0xe741d0834904fa 0x1b4c41387050f1e 0x1b6c36f887710de 0x9f43c883a280a7))) (q (q (w 0xc343b988430df6 0x211c1a482db0562 0x21dc437836b14ea 0x1a7436d86df00a6) (w 0x130407a887310c6 0x9401184dd09d2 0x14e069884b0192 0x15a42b0824f14dd)) (q (w 0x441a86d30da2 0x17422afc0511076 0x219c4218a77839e 0x1e412c865903ce) (w 0x43c39c86ef0e32 0x1b442b485610c8e 0x441a86d30abe 0x14441d80250042)))) (q (q (q (w 0x1d543958705104e 0x8c08187310dfe 0x1b7c43140518042 0x2a0442b455f90de) (w 0x218c51a86ef8a02 0x211c41387050f6e 0x1cc453088628e63 0x210c50981cf10ce)) (q (w 0x14417c8301108e 0x212c029805113b2 0x53403b800301a6 0x26dc3dd40518192) (w 0x1cc6518884e829b 0xbe439283190692 0x1d564db87748633 0xdac53a8319108d))) (q (q (w 0x34c42580c900a2 0x14603b800300a6 0x21ca18cc63b0e6d 0x212c02980510dea) (w 0x1dc064800301a6 0x14626e8a348007 0x209c54c85fb10a5 0x9f41d0878f0e0a)) (q (w 0x210c43186df10de 0x21ba028c4dd00a2 0x1b6c36f887714f6 0x14403bc84710c6) (w 0x1bd63aa86bc80a3 0x3cc064837700a1 0x146370885b01ea 0x1cde18584dd0d45)))))))) (q (q (q (q (q (q (q (w 0x1da518c30d0d45 0xe4c15840778e6e 0x843a8877103ce 0x157a1c9c0250046) (w 0x2954046455f8c9a 0x294c2af86ce8e6f 0x210c1c98705104e 0x287c16d81b3061a)) (q (w 0xdc403c884f088e 0x137441d883506f2 0x1c6c1b58a75108e 0x54c06c87270de6) (w 0x324000883500ee 0x144425885b01ea 0x20dc0eb873680a3 0x195c3674077907a))) (q (q (w 0x14602886e08abf 0x21cc42d80c90c21 0x191c345405180a2 0x1c1441386118d9e) (w 0x3cc02980508dc3 0x168c31485c480a3 0x1b6c36f887710de 0x209c38287e310c6)) (q (w 0x941f588670da6 0x21ba029c55d004e 0x214c43186df0bde 0x3244ff84d700a6) (w 0x290c3db405390b6 0x14c42b8863140e 0x290442d80510192 0x18a435c405390b6)))) (q (q (q (w 0x219c03b88628e6f 0x111c52988270abe 0x1c6c1c980790e0a 0xc3437981b31086) (w 0xb6c39382e1108e 0xde442580d914ea 0x20ec000883506ee 0x54c1b5885b0192)) (q (w 0xb6c425439380a6 0xe4c34d836b06ee 0xfda029c0c900a6 0x14c34e43938762) (w 0x1a8a029c85b1482 0x111e52083f785c6 0x14a3a8c2e30d41 0x1c92029c85b088e))) (q (q (w 0x1bbc53244478692 0x1bec3dc8447108e 0x8c01081030e5a 0x1fda223c6db10ee) (w 0xb6c170830d0366 0xdac1cb86fb0ea6 0xd241588a7b0ee6 0xe5e01280230042)) (q (w 0x1d4c0f38a1b1085 0x2a041cc87b90df6 0x6cc280885714fe 0x284c1858a6506d6) (w 0x111c1cb884714ea 0x1b6c36f887710de 0x212c012802110c6 0xd241998730872f))))) (q (q (q (q (w 0x1c043bb84478562 0x29f44238a810f7a 0x8c431850110ae 0x1441cb869d004a) (w 0x14c069884b0192 0x298437e8a80872f 0x219c431850110ae 0xdac1808843039e)) (q (w 0xfde1fb8a751426 0xfde1fb82f9108d 0x1a7a377c33f064d 0xe5c171805107ee) (w 0x32402980d31096 0x281c525885680a7 0x209c42d837710c6 0x1bec3dc88090e0a))) (q (q (w 0x21cc17a86991016 0x1e437c8720872f 0x96437cc7df07ef 0x1b4c16484570ada) (w 0x20ec41a83770da2 0x215c2538a190d26 0x1ee4431839709e6 0x1c1437d877b104e)) (q (w 0x8c34c88091016 0x21cc17a885b004e 0x14c06780510192 0xfac2fc8852872f) (w 0xf4c23584008bf3 0x1f6237ec4db0b3a 0xc245284721902e 0x1c963a6836b05b6)))) (q (q (q (w 0x1354170857500ed 0x218c52584f306d6 0x1126224844a80ef 0x100422485f908dd) (w 0x162c42984db07a6 0x1dc42b8a0709f2 0x1ed438d872510ce 0x1c8c39386eb0de6)) (q (w 0x40c0a380d910c6 0x209c3dc87ad0e66 0x1c1437d86ff0e02 0x202440588111026) (w 0x8400088350d32 0x15441d80270046 0x212c42d80510192 0x21cc1828847072e))) (q (q (w 0x15bc37e405580a6 0x149427c885f10a6 0x215c2558a071432 0x1c6c392886700ee) (w 0x36443187270de6 0x1ccc0818171028e 0x1c0441387b90f5a 0x204c38286fb0dfe)) (q (w 0x1a64404880b1022 0x8c0108001106a 0x216c02880c9004e 0xc1442383971096) (w 0x602a805310e6 0x94011828d1465 0x1a4c526886280ab 0xac41568103072a)))))) (q (q (q (q (q (w 0x1bec38087730e66 0x8434c880b1026 0x417f80250046 0x144029887310b6) (w 0x180c19440018192 0x213c43583390d76 0x1aa435886ad10ee 0x1b4c368856110be)) (q (w 0x32442380f106d6 0x1e14069884b0006 0x20744048705104e 0x434c880b0df6) (w 0x111c028805310e6 0x1a6440586fb0ee6 0x21cc02880250046 0x18a435d400380a6))) (q (q (w 0x212c523800280a3 0x14c439800101a6 0x20a43e040018192 0x14e4f184c48007) (w 0x131203bc80f0f89 0xddc36940d99446 0x51e153881a81e3 0x1f0426243978d72)) (q (w 0xddc36844478e0a 0x112e51b880a8893 0x175a237c61f10d5 0x6cc2eb45f987a6) (w 0x1c1441380f08de7 0x1bfe33085ce8dfb 0x1a0a380c2f10d31 0x2a02391c68d04ca)))) (q (q (q (w 0xbec34c472589c2 0x1cc61f485ce8e4f 0x1cce2ee85df11f1 0x1ccc4ab85f71205) (w 0x256c2fb89068e9b 0x1e162fb88548ee7 0x1a323d6c5f71199 0x184031809f0c8a)) (q (w 0x1f7e2ec89748fb3 0x235446e84fb0b3d 0x1a2a3fbc09b013e 0x17c447c48118cc6) (w 0x281e3b985ef10a7 0x25ca50dc43f07a1 0x254250fc4fd0a0a 0x28ce50f895509f6))) (q (q (w 0x173c2e9866303b1 0x232520c01b07e2 0x136c331866101c2 0x29061f88a410b9e) (w 0x1bfa521c1150a45 0xfac4ae46ff87e6 0x291e33685ef1356 0x74e33181d30ba1)) (q (w 0xd8a525c1cf03f5 0xf421b1c36500ce 0x273a1b2c3b30872 0x41c085841f0836) (w 0x80410285190a2e 0x1c7c3ee87f2949b 0x23323f9c0790cb6 0x2ec1554a518bde))))) (q (q (q (q (w 0x29861a486bc94ab 0x23a253dc5ed11d1 0x187c35c4a7f8d1a 0x2a1e1ec84c49503) (w 0x10424e8c6eb13a1 0x17bc4744a99876e 0x2a7e2f988cc953b 0x2a8e46a8aa189f2)) (q (w 0x2a9624180bb0949 0x2a9e0fd81cf1189 0x29fa4dcc9b91019 0x29fe04f809d0bda) (w 0xb82385c70b00b9 0xccc1544aa9839e 0x2382555c2fb051e 0xccc1ce4aad8bb6))) (q (q (w 0x29e605d8a78955f 0x2304558c8d111aa 0x2334187850309fa 0x17742e081fd11da) (w 0x137404e80990bb6 0xb2a559c7b90326 0x17644744ab5851a 0x2ae606982cc956f)) (q (w 0x1e255dc3d30991 0x206437649d593aa 0x5d405b80fc8ddb 0x13241fe80fe957b) (w 0x2afe32385ce87fb 0x232434386ab0c89 0xb2436882950c8e 0x1c143bd882706ee)))) (q (q (q (w 0x18c03086991012 0x231426e809f013a 0x7f42f688e905c6 0x2640fb81b3039e) (w 0x2acc4708193013a 0xb24163877e9583 0x1a2c3238377058f 0x2ac2561c09f013a)) (q (w 0x17bc466850309fa 0x2342558c7b909ba 0x13f427b88cd0786 0x2af41e0870a958b) (w 0x1ba439588cd0dd6 0x234400487050a06 0xeac241848f0ef6 0x23540698695059a))) (q (q (w 0x2b0c4748ab1158a 0x23040cc81a1051a 0xb8c34d830f118a 0x7dc0fe81b3039e) (w 0x2acc4708ac111da 0x20f404e8099011e 0x23942d284dd10fa 0x1a521d5c7ff0326)) (q (w 0x187c35d43c1852a 0x23241ab88f10dd3 0x2bc16083310782 0x23942d284dd094e) (w 0x13f446888d50906 0x23142fb88cd0a06 0x2bc15f46eb8616 0x1caa558c483094e))))))) (q (q (q (q (q (q (w 0x1a7a3bdc77b1052 0x140c3d64ab38db2 0x2ac626e8ab111a2 0x23543d6c4fd0f59) (w 0x64c2e086eb1562 0x230440e87ff0f72 0x1bae1d588bd033e 0x273a4e5c9cb0595)) (q (w 0x23b2558c4870912 0xeac45e86eb0bea 0x1bae35485808757 0x34c560c36d0595) (w 0x2b1624689d09587 0x7f4563c2e30d31 0x27404c85f5117a 0xeac37d880b0326))) (q (q (w 0x26dc3f34ac989ba 0x27404c81fc936f 0x2b361bb82c89597 0x23140d98acf851a) (w 0x67c45e830d03ee 0xb8c0c9809d0132 0xc3c3d688bc95a3 0x2b244768ad11182)) (q (w 0x1eb61d586fb0efa 0xd5c3ec85f111d1 0x141446e4ad3813a 0x137407f8043119a) (w 0x2bc56982c095ab 0x1eb446a80d315aa 0x1a6c171872d0326 0xc2c462830f117a)))) (q (q (q (w 0x1bec3be8ad11182 0x1eb656488ed0756 0xdb414a81df0591 0x22f446287ad1192) (w 0x2b44460830f0616 0xeac37d877d05c6 0xafa3d6cac911da 0x13ec46e4ad18326)) (q (w 0x23141c782da95a7 0xc0456a80c901a6 0x2b4c46a807d00f6 0x230445e8ad1015e) (w 0x64c56588bd033e 0x23a436f868895a3 0x1b4446e86470c92 0x34c46282db06d6))) (q (q (w 0x23541808ad50192 0x2bc1ab8ad30c8a 0x230456882bf0576 0x1eb456588bd033e) (w 0x1cb44158ac911da 0x1840c983ab0df6 0x239404f809d00c6 0x1bee38187968757)) (q (w 0x23b2381ca0f0561 0x1b6c36e879794f6 0x283e54f88ec8f5b 0x175a564c1d50ba5) (w 0x191c3674acb83aa 0xb8c17a8aa695a3 0x129217ac09d0132 0xc3c34f4aa78906))))) (q (q (q (q (w 0x2b5632486ce95a7 0x292a56bc0030ee1 0x27404c8ad9861a 0x2b7624184a295b7) (w 0x231256fc6470d0d 0xaaa570c0c914ea 0x34c2634ad795ae 0x2b96001880895c7)) (q (w 0xac2573c4171199 0x14c5534ae9833e 0x2bae19886bc80a7 0xc1c45e82f51559) (w 0x1ec290858095db 0x278c2514aef80fe 0xf641e18af1898a 0x207c3ff4af38906))) (q (q (w 0x1f843c04af58f86 0x15bc2ac4af78f8e 0x2bbc031805f0ab6 0x210406f80c695f3) (w 0xc1434c484180be 0x12a257ec4ef15f7 0x202457e4aff815e 0x1b4c580c8270e0a)) (q (w 0x157435588c906e2 0x129257cc8d115f2 0x203c3bf4a45948a 0x23b2581c82d0eff) (w 0x160c2c38af90d3a 0x2be605d82ac8b07 0x1052582c4fd0d45 0x264583c3eb09fa)))) (q (q (q (w 0x17844704b09813e 0x2c2e2ec88e08bc3 0x2c3604f80990829 0x27c04e86d90d15) (w 0x1a2c3648686961f 0x2372364c09f013a 0xa3415445838b06 0x2c4e0cf82a89623)) (q (w 0x1ec2a185490af9 0x15f258ac58300fe 0x1b3a58bc5870a42 0x2c6e35c8b19828e) (w 0x1a3434586190c8e 0x2c7e0a386bc963b 0x2332590c5f51179 0x1cda591c8e11612))) (q (q (w 0x1c1641387051036 0x2c5e03f807b162d 0x2c9641287290551 0x2c724dcc6291371) (w 0x29ec58ec09f013a 0x15742928a1111da 0x2c5c58a88f10b06 0x2743ec458395de)) (q (w 0x29ee06484c68fb3 0x2b8a577c33f0d79 0x18643434b158916 0x27ce4f9860e962f) (w 0x1ae2593c3eb1559 0x3040714b298c3a 0x22f2440c07b1102 0xb2a183c30705ea)))))) (q (q (q (q (q (w 0x191c3444b039606 0x2b6c2fb88bc9657 0xc843038694965b 0x47c216810d0842) (w 0x280a190caa70946 0x1ae435e88e90242 0x23442a488f1163a 0x1ce438687af0642)) (q (w 0x28c03c87191032 0x96c22a8153075a 0x1b3c36984c5098e 0x20b43e085170a32) (w 0x1ee440e87cd0ffe 0x202440f880f1052 0xc1434c880b101a 0x21f4047883d0a4a))) (q (q (w 0x2364245859109ba 0x1c6c03c40a391ba 0x23642b080a28643 0x11564e487b68147) (w 0xddc303caf70595 0x1c3606982ef15c6 0xf6438cc0d90d9d 0x2c3c54e471b8c96)) (q (w 0x20a4413856115a2 0x23341e184a30f6e 0x140428288d10ab2 0x149424580a311da) (w 0x137446c805f00c6 0xdc436840a391ba 0x1ef451c82aa8e73 0x1fdc27c8a0e8f73)))) (q (q (q (w 0x23742c880a311aa 0x112c25140a38b06 0x1ef636d859e8897 0x13123e0c7fb0ff1) (w 0x191c36847f787a6 0x280e0e485d08ff3 0xdc447286af1191 0x20a441386d315aa)) (q (w 0x18a42b086b91036 0x28e647886df11d2 0x187c343865d11c9 0x2b4604f809d0c32) (w 0x203c3e284e90989 0x122c56886b91042 0xf4c1f588d50ac2 0x233447488e1082a))) (q (q (w 0x14942f985ed0bb6 0x28c46c88f10132 0x176459147c5813e 0x28e447488d50bde) (w 0x1f144764a398dbe 0x167c46c85251472 0x26c02f80630aae 0x1f162c1809f0146)) (q (w 0x1fc31a866b0d91 0x27c04e868d00fa 0x1f142a488dc8d93 0x1b743de87968f8b) (w 0x1f142aa85590b3e 0x26c02f80630146 0x12aa051c583013e 0x38c26d45558786))))) (q (q (q (q (w 0x1e0a2acc01907e2 0xbac4e547838f32 0x1aa40514797851a 0x20843bf82ca8f7b) (w 0x1ae430c868c8f8b 0x272e405881f103a 0x1ae42f68ad111d1 0x1494405881f103a)) (q (w 0x234251cc8f1155a 0x28c27788dd0a72 0x2ab451c8698955b 0x2ab627a89c09473) (w 0x28e63de83051471 0x2b9a3d5c80f0f55 0x129425484ed076e 0x1eec3ba82ab0d26))) (q (q (w 0xbe45308821101e 0x27c04c83490176 0xaf4358836695cf 0x17c57388c10616) (w 0x135442088f100c2 0x237429c84fb11a2 0x23b405185830a4a 0x1f12420c8d51472)) (q (w 0x2b9e1468a6105ca 0x1924587c6ad11c9 0x1c143684b1d91d2 0x1b7c4748377163a) (w 0x18c292855b0b3e 0x23c404f809b00be 0x23b40518841118a 0x2322382c5831472)))) (q (q (q (w 0x14e446e48418d62 0x1c160518705163b 0x156a591c37715cd 0x17c03184f709f6) (w 0x1c1451c88ed11aa 0x1cbe407872e8e0b 0x1c1251cc5dd1199 0x22f2382c0a30d52)) (q (w 0x20c43674b2f8be2 0x2942418c7c70fc2 0x140c5284b318a0a 0x23a402f8b310ab6) (w 0x1f9a528c0630f7a 0x1f6452847e7901e 0x164446e47d98f7a 0x2b6c59747d98fb2))) (q (q (w 0x1b441bb88c514a3 0x206c4148649104e 0x23a430e85250d72 0x209e47287bd11e2) (w 0x1a7441386df11b9 0x203c3dd47d98fb2 0x1ae40a684a28f77 0x23a4413c6290786)) (q (w 0x1f6435680a29663 0x167c2828a388fb3 0x2ade36f8ab69473 0x156c51c87d911c2) (w 0x27c04d805f00c6 0x17e3ec88e10b06 0x17a2adc66b0d0d 0x1b2202fc0a3163a))))))))) (q (q (q (q (q (q (q (q (w 0x17e02f86d90fb2 0x17c47487d91615 0x1b2606484c880bf 0x1a623ecc28f0551) (w 0x2084407880d05ea 0x23a445e8ad10d72 0x234427085ed0bea 0x28c29288dd0a72)) (q (w 0x23c402f88ed0e0a 0x1ef647082f58f7a 0x2036015802f0971 0x28e634a8af50989) (w 0x260258ec3b30851 0x205c38b4b338bba 0xf0457a8ae28e2f 0x168c2d289948783))) (q (q (w 0x2cd62ee895095eb 0x249259bc4f70969 0x12da59cc28f051a 0x259a59dc02b005e) (w 0x297a59ec94f0bba 0x29643a64a5f807e 0x1ffe3ff8694967f 0x2d0614a836d0591)) (q (w 0x10f423e4b4385da 0x2d1e19c8946968b 0xafc15d813d018d 0x2d2e0b6838e9693) (w 0xd86034806b06c1 0x15362a6854f00d9 0x2d362a9855100d9 0xfd422c84650d0d)))) (q (q (q (w 0x24040218954969f 0xdc41cd4b5181fe 0x24044c7894304fa 0x34c27384c896a7) (w 0x2d5e2b586d296ab 0x21c1c54b59870a 0x754170438b871a 0xa541be8326871b)) (q (w 0x2d760e782d896b7 0x19023d1c8170f45 0x259a31fc63f00d6 0x122c4b146418bb6) (w 0x2d862ec896a96bf 0x1a925b1c6510d9d 0x207435d4b6589fa 0xf4c2e74b67903e))) (q (q (w 0x20643cf4b698c8e 0x2dae3498ae28f3f 0x225b6c0af0555 0x51c59446ed8dda) (w 0x29743e14b2995aa 0x1a1421e868a96df 0x2dc630e86ba887b 0x207640f881d00a1)) (q (w 0x2dce2b0848b0989 0x1c4e02e87dd0e25 0x2dd605b83510555 0x2dde12d82590591) (w 0x1b238bc71700f1 0x202a5bcc6370c72 0x17cc4a74b7b96ce 0x1fae40f87ea96fb))))) (q (q (q (q (w 0x25aa5bfc56112c5 0x203c3ba4b818bda 0x259a5c1c2a90eeb 0x1a625c2c96b0bb2) (w 0x1a625c3c821151a 0x13e42074b7b96f6 0x1fec3f74b8987d6 0x2e2e1d885d28fdf)) (q (w 0x2e36342845d0d19 0xa2a1b4c06b06d1 0x2aec2ea4b8f8462 0xb2c0d986931577) (w 0xbc1b24b91859e 0x2c7621c8b1c86cb 0x6ba0d6c02d0359 0xbc1e741af805a))) (q (q (w 0xf4601783d0879f 0x6c20edc03f03b5 0x27414541b1805a 0x76601f81d88517) (w 0x392073c03d01cd 0xf407140e5807a 0x27c602089f081c7 0x1224fdc21b13f5)) (q (w 0x26c0bd40498076 0x11e01d804682f7 0xa220bcc09b02f1 0xac0634289813a) (w 0x31601580c4818f 0x120223fc09f08fd 0x27c23e4481813e 0xfd602083f488fb)))) (q (q (q (w 0x286a1fcc04107f1 0x1041c94a1b805e 0x2d1604f8b448727 0x1125c7c09d171d) (w 0x25c23640458042 0xf1e01383c6812f 0xf821efc03907bd 0xdc0e043e18072)) (q (w 0x68e01281a28383 0x15213fc09504fd 0xbe455e405585d6 0x26c601589b088db) (w 0x2d3a2acc0150ab1 0x26a44c84abd8082 0x290600a8a409353 0x224fec2e913f9))) (q (q (w 0x1bdc00446f18de2 0x1bde388805c8013 0x172387c70f00b9 0x1c7403c405d8e2a) (w 0x1e638f80788e23 0x562097c73f025d 0x1d8411741598e82 0x8be3b1822e8e2b)) (q (w 0xa7a12ec76504b9 0x1e741d7429f8ede 0xebe3cd83ae8e3b 0x1a5238fc7fd0d29) (w 0x200c34a473f9002 0x1a5640286948e83 0x97238ac7fb0e29 0x1f843e3425d8ff6)))))) (q (q (q (q (q (w 0x1d8e3f087ce8ec3 0x1cd238ec7e10e39 0x1e643c547358f32 0x4be3cc812e8ecb) (w 0x8ba0acc79902b1 0x20a43e5422f8f32 0x1c7e414871e8edf 0x1f323c3c81f0f0d)) (q (w 0x207c1d7478b903e 0x1e6640f87fe875f 0x1d1a39fc80f0e7d 0x205c3ab4747902e) (w 0x1d6640c87588eaf 0x1d0a3cdc8190f5d 0x201c3784743900e 0x1bde3f886f68de3))) (q (q (w 0x1e2388c7f10e21 0x1e3400440798fba 0x1763c6805c8013 0x7201ec03d0039) (w 0x20dc00e4085810a 0xc6018801c8f1b 0x7201dc03b0039 0x10400e403f807e)) (q (w 0x206040801c8083 0x72041c0830039 0x228400e479d90fe 0x1f1e448801c8f5f) (w 0x723e5c8850039 0x222400e47cd9152 0x1f7644a801c8f9f 0x723f0c8ad0039)))) (q (q (q (w 0x229400e47f1916a 0x1ff645c801c8ff7 0x723ffc88d0039 0x227400e48019132) (w 0x76458801c9007 0x232008c0110119 0x5404640138026 0x2440198044802b)) (q (w 0x1260148048808b 0x2e3a023c029008d 0x7c3c6408d84be 0xc641c803084bf) (w 0x1e7201dc0290075 0x21843d7478d907e 0x1ebe42887c68f3b 0x1f323e3c8450f95))) (q (q (w 0x21243e747cb90d2 0x1f3e42a87dc8f9b 0x1fc23eec86d0fc1 0x21943fd47e190ea) (w 0x1fee43c87fc8fe3 0x20023fec84d0ffd 0x217440147ff90b2 0x76438801c9003)) (q (w 0xe6a401c4df15e5 0xbb40dc82c9151e 0xe6a402c29506da 0x2c4a403c36d05da) (w 0x6b2407c28f05ee 0x205e15f82bd047e 0x176448148198182 0x20a60cf8a04903f))))) (q (q (q (q (w 0x20de020803f0bad 0x12c240cc0171031 0x25ca428c4b7027e 0x34c496486189d2) (w 0xc0417788f490db 0x21fe430899090f3 0x22164c884f112a9 0xafa444c16b01c9)) (q (w 0x15fa446c02d0056 0xdf4369457f810e 0x18a430f899c9123 0x22660788924912b) (w 0x1b4a44ec3390dd1 0x226644c88a186e2 0x2296020803d09ad 0x22a6134826d0321))) (q (q (w 0x132a456c61f1265 0x176c4ba48b181a6 0x22e619c839a916b 0x118c20a4af386da) (w 0xec426b4b1388b6 0xa541644b4f896e 0x25fc2b08972971f 0x203e199880e9727)) (q (w 0x2e5640482a71141 0x2e5e18182fb11e5 0x23da5ccca4f1375 0x70c4074b9b8bea) (w 0x17d447f41c386e2 0x2e7e2fa88fc973b 0x128a5d0c5f511e5 0x243d44ba3878a)))) (q (q (q (w 0x2601c844d07be 0xa3c34a8729101d 0x1694353898c889b 0x2e9e5c981c2974b) (w 0x22445d4c7991055 0x2eb641588a09757 0x2e9e48c8ba71201 0x43238ac6230e29)) (q (w 0x29343074b999732 0x26423f4c76f0fd2 0x261a5d7c9010bea 0xa3c3cc4bb18bea) (w 0x2ed62fa89029767 0x2ede47985f51241 0x5400880130f39 0x17c44a448d991b2))) (q (q (w 0x2eee281869c9773 0x273a5dec5f1123d 0x80438a410b8216 0x1c560ce833504f2) (w 0x27525dfc6a7133d 0xfd25e0c38106fe 0x20ac3674bc388ca 0x2f162d586510f32)) (q (w 0x20ca5e3c2e50555 0x111c4044bc98df6 0x2f2e0cd82a8888f 0x9f41cd433b8676) (w 0x119c0b5857c979b 0x2f3e556831d150a 0x1e625e8c3330555 0x2f562d78bd38922))))))) (q (q (q (q (q (q (w 0x2f5e46f88a713a9 0x17dc4ae8bcf1331 0x2e9c2fa8a110bbe 0x23e45e7890297b3) (w 0x284448485f30bb6 0x1bc25d3cba717b2 0x3244ff44938926 0x17dc4a94bd98aba)) (q (w 0x121c24489d097b7 0x2f7e2ec898497bb 0x1c7a19dc28f0675 0xa3c4078771174a) (w 0x25fc24289931202 0x173a5d3cba712ca 0x2e9c48c4be18cba 0x2f8e2f8896a974f))) (q (q (w 0x269a5f2c5f511f5 0xfa5f3c90b0bea 0xaaa5f4c0150022 0xa3c19e8beb817a) (w 0x2fbe24184c697db 0x1cfa548ca910555 0x25da2d7c4870b5e 0x16bc1044bf18b4a)) (q (w 0x2fce2d2899e8b5f 0x2fa25fac3c3094d 0x2fa25fbc1d507e6 0x2fdc0ea84db0af2) (w 0x2fde2f6890689b7 0x294a5fcc5f311f1 0x20ac16586d30192 0x63c1094a538efa)))) (q (q (q (w 0x121c24486ec8427 0x263c324898c97f7 0x2ffe328898c97fb 0x2e9c600c6a91325) (w 0x28062d48a00974f 0x300e48e8649123d 0x248a602c5a51239 0x1dd44144c078d52)) (q (w 0x157a605c8211813 0x1f4a606c56901b2 0x2d408747d38ad2 0x303e1478bed0556) (w 0xaba608c28f14a9 0x303c1934c13817a 0x208440d8775144a 0x289c3b84c15851e))) (q (q (w 0x1c2c513c33b0442 0x2bbc35d85310a66 0x1c4438b873d182a 0x1c2a60ac28f067e) (w 0xc9c2988c0f0c2a 0x1e1c5f6833b15de 0x20b4415877514ba 0xcfc60a8a730c2b)) (q (w 0x228c28582f7051e 0x303e48088db10c6 0xc9460bcc090f11 0x3066147833f04aa) (w 0xcfc60c86150da1 0x276446d8863051e 0x2ebc480850b181e 0x54460b83268c2b))))) (q (q (q (q (w 0x20b24ecc28f067e 0xbdc4ec86d31812 0x2e9c1b889010c2a 0x28439e810e8c2b) (w 0xa3c19d82ab0dee 0x303e2fa88b293b3 0x3fa60bc5f511d5 0x8601180210002)) (q (w 0x2cda302c6050411 0x19444cc4c1b815e 0x26de4db86ba983b 0x212a513c28f144d) (w 0x4c3f0405580aa 0x308600987c6983f 0x14d629a86f70fa9 0xaac3eac7750f11))) (q (q (w 0x48c09583271847 0x1aec21a8a270a6a 0x3096147833f15de 0x29ba613ca4f021d) (w 0x47c0508c1902a2 0xc9c36886d314e6 0x1dd451282a70556 0xcfc61288211036)) (q (w 0x236c43188a3051e 0x24041b882f714df 0x185630a850b174e 0xc9c369850f15dd) (w 0x1ca451282a7104a 0x25fc1b888290ee2 0x18541478ba7067e 0x185648082f71202)))) (q (q (q (w 0x4400a80130f99 0x18cc35d4ba79182 0xca414e810e9853 0xa545604c2b864a) (w 0xe041bf89ba985b 0x1aec1108324985f 0x185448c4c318682 0x30ce3ac82088c2b)) (q (w 0x240261ac43513a5 0x1aa447f4c378bea 0x4cc05480c49873 0x30f60eb85d69877) (w 0x173a61fc1d70ba1 0x6cc2fc4c4187e2 0x1ab422f84289887 0x3141d8852300d2))) (q (q (w 0x13dc59b84b11876 0x311e22c8480988b 0x1312624c4fd1381 0xcfc0284c4b8906) (w 0x2cdc0538c44989b 0x29745294c4593fe 0x314624684c4989f 0x2952629c7550555)) (q (w 0x1d545774c5585fa 0x316640e882a98af 0x29743be4c5b867e 0x26ec3248c3298bb) (w 0x1b440ca815104aa 0xc943698c5f94e6 0xa9c19d87d9064e 0x1e443c787750f0e)))))) (q (q (q (q (q (w 0xccc17b8b530f26 0xc5c36c898f06e2 0x240446d88a3051e 0xcfc62c86d296a7) (w 0x31863ba82aa98b3 0x2cdc19380af1845 0x308e14785250a1e 0x3052302c1890c09)) (q (w 0xc9c57781510a52 0x1dc43948a25104a 0xcfc14782fd18aa 0x31563ba880e982b) (w 0x2e4c6118aef1042 0x12540e18a6f0a16 0x29be17b8371067e 0x14a4298814513b1))) (q (q (w 0x2fb45778327073a 0x1dd452e87870df6 0xa3c416882b1066 0x30524ecc2f7067e) (w 0x1b4c53986d11832 0xbdc537896513b2 0x24045a9899306e2 0x2ebc451886311b6)) (q (w 0x150c25a46158c2a 0x29be27a84b093b3 0x128a5a9c3d518a1 0x10e41e74baf890a) (w 0x305625883b38766 0x246a60cc5f111e5 0x17ec4884c518bb2 0x319660c891e98c7)))) (q (q (q (w 0xd04633c62f0d75 0x24442fb88f28683 0x13dc62284d298d3 0x185630a8918988b) (w 0x129a4e0c4f91381 0x17d44d14c6b8176 0x2f361998bcc98db 0x1f641938c5f0649)) (q (w 0x1dd43c382a70676 0x317e3c987910f1e 0x128a637c5f118d9 0xcf46094c718a4e) (w 0x16ac3cc433d851e 0x31ce2a484b49827 0x31d604d809f0b3d 0x168263bc5a50e3d))) (q (q (w 0x160e04d809f0b06 0xbc42c85490975 0x160c63a4c798056 0xdfc32786d08b07) (w 0x2f3662f8bcc86ff 0x2fa262fc5a50e7d 0x242263ac5770aea 0x1a725fbcc6f17ee)) (q (w 0x280438f4c7b8a0a 0x1be637c856c98fb 0x26ea63fc5390969 0xec41e74c7d98fa) (w 0x18240c48c329903 0x95413c871f1376 0xc9c368839b0a2a 0x28941538791064a))))) (q (q (q (q (w 0x159c40787711442 0xa3c35489850aca 0xccc1b888e7115e 0x4dc062460985ee) (w 0x31cc4ff859b014e 0x1822641c6db0a92 0xbdc5e646098be2 0x23bc4d283710666)) (q (w 0xa3c0e18609116e 0x182636d869c8387 0x23ec52ac2f914a9 0x20b43ba86090a02) (w 0xa3c1b883330da6 0x30461998c10979b 0x26ec324827b1865 0xdfc36881890736))) (q (q (w 0xa9c38f8791064a 0x30443b88a21144a 0x23f464188fb090a 0x23fc2b285670ac2) (w 0x1aa41b883330ea2 0x1b6c44188bb051e 0x158461c41898aba 0x2f340c484fb11fa)) (q (w 0x2fdc0e1890b120e 0x1d9441241898c2a 0x14b42978bc08387 0x2f362928aee8ea3) (w 0x304619286030da1 0x1d944dd883306fd 0x14b4297832713a6 0xa3c57783410a1e)))) (q (q (q (w 0x143e2b38565067e 0x1b4c41682f71811 0x1cd43e44c0986e2 0x25e261cc1011867) (w 0x2bbc61285611846 0x25ac473886f067e 0x3042605c2f71816 0x26ea608c789105a)) (q (w 0x1b44539815104aa 0x28941538325064e 0x289c4e988290ee2 0x2bbc35d85310a66) (w 0x16ba414c33f051e 0xc8403c86f10ebe 0x65405a815104aa 0xc9419386d114e6))) (q (q (w 0xa9c50282ab0676 0x208440d8775144a 0xbdc19f828f1052 0x239c43788af1816) (w 0xcee2f88c0906e2 0x14d22d7c0bb01fd 0xc9c31688298246 0x2bbc35d83410a1e)) (q (w 0xcfc1478a5d0f0e 0x289e524881a8a1f 0xcee0c4833b18dd 0x82238cc3d70e31) (w 0x281210ec181043a 0x1e43af821d05f2 0x2894192832702a2 0x3134410881b0eea)))))))) (q (q (q (q (q (q (q (w 0xdfc3688a730c92 0xa3c62c850f1056 0x220c42188bb067e 0x29262708bee8a1f) (w 0x2ec39389ed0555 0x280439f49ed89de 0xcf405a810f090a 0x1cf43af821d055e)) (q (w 0x54438880791376 0x1dd45128325064e 0x192462688211036 0x1b4c1bf86d114e6) (w 0xcfc147850f18b6 0xdc444188431176 0x6260c4833b120e 0xcf62a485391311))) (q (q (w 0x312287c4670cd5 0x121428c4c09814e 0x308e2b286ce9817 0x2fd2612c5f71465) (w 0x25ea5fac7771476 0xe4a62cc4f109ce 0x12ea1c9c4d708c6 0x174262dc02b005e)) (q (w 0x15942af4c6f8cba 0x4c00a803c9907 0x321e1e68a6e990b 0x322605882930555) (w 0x322e0e7830d03f1 0x323624683d50991 0x323e16582570599 0x274c22981571375)))) (q (q (q (w 0xc2c16c4c918072 0x16a414887989927 0x30a61a78c28992b 0x1fc24e6c1991399) (w 0x1fc646e80130022 0x5e2216c42d078d 0x1a441544c9782c2 0x323c1ba87169933)) (q (w 0x5d41d14c8f8596 0x1f144e14c9b869a 0x81a3e2c377051a 0x1df20c1c2510306) (w 0x138c552425193c2 0xfe61d883f893c3 0x129a64ec47b0829 0x120c27180bb0f72))) (q (q (w 0x120c2718c6a993f 0x32863c1869498d7 0x328e1ae835f00d9 0xf6e1ed83dd1379) (w 0x329603480670c89 0x1b02653c4f30969 0x206a654c6330696 0xef44e74cab8e3e)) (q (w 0x311c20b4cad878a 0x15843864c478826 0x32c62b080f0995f 0x138c05d8ad715c5) (w 0xf0c64f4ad78906 0x32d62ec87ca9967 0x7265bc27d100d 0x17c43e34cb98be2))))) (q (q (q (q (w 0x32f62ef87c69977 0xa2a65accb50039 0xb40fc81fd04c2 0x274265fc0650052) (w 0x762660c5a70b52 0x330e2e785d30cc6 0x105a662ca090f09 0x17cc42a4cc788f6)) (q (w 0x332e34c87e09993 0x1f1a666c65d1509 0x12841564ccf8bea 0x33462a184b88943) (w 0x334e34c8a6714c1 0x1b42406c80d0ffd 0x21121c1c38316ee 0x4a45534cd583ee))) (q (q (w 0x4945534129825a 0x4a6094839d024e 0x335e32685690da9 0x7266cc2ff13d9) (w 0x1c7c4044cdb8bb2 0x337e02280fe99bb 0x1ae2670c61f16f5 0x140463c4ce38a62)) (q (w 0x3c006800b0ffe 0x2174659885499cb 0x2cea673c4fb0a0a 0x138434c4ce989ba) (w 0xa4663878499d7 0xac6684ced805e 0x16d41564cd1805e 0x129c2e082ac99df)))) (q (q (q (w 0x1d0434a8a3b0e52 0x33c635587fa9477 0x33ce34c8ae50991 0x33d61c280cf0595) (w 0x1b4a67bc34f18cd 0xe161c282cb02aa 0x27e267cc6530e2d 0x314c35d49f98c92)) (q (w 0x3fc3bd82cc99f7 0x33f627d86088ef7 0x722aac4ed0aa9 0x1fec34e86df138a) (w 0x2c3ba88210c12 0x33fe27d800f001a 0x1fec680c6ab0f5d 0x3400583490666))) (q (q (w 0x33fc1554d03801e 0x213414682e51a06 0x13ec59d88590176 0x34161bb82ca99ff) (w 0x2ec15587711392 0xbc01584bb10b2 0x2174069828d05ca 0x12ee1a4884d19fe)) (q (w 0x2ec27187b91549 0x1ee425b87fe8f73 0xbc01584bb0a4a 0x33fc42e828d05ca) (w 0x3c3fd8349109a 0xff225dc00b001a 0x1dc43bb80030ce2 0x120c1fecc9f0556)))))) (q (q (q (q (q (w 0x141442c88550176 0xd2425d84dd0a02 0x3c006800b0ff6 0x2174069828d05ca) (w 0xff225dc84d19fe 0xff624184e30176 0x141407e81710b35 0x14943bb87cf0ce2)) (q (w 0x1ee415583fd0aba 0x2ec2718d0315ae 0x34c25d86db19ca 0x340058cff10ba) (w 0x213414682e5001e 0x12ee27b8b3a87fb 0x1e522cdc3331a01 0x208453047778ce2))) (q (q (w 0x1ee615587750f2b 0x29821fec3fd10c9 0x13cc63987fb189e 0xb9401585611002) (w 0x3c006800b051a 0x31e264fc865109a 0xd2434c87fb09ba 0x3c441689fd151a)) (q (w 0xff43f0884d05ca 0x2194007800d0016 0x213263ccc9f092a 0x31e663c8c9f86ee) (w 0x3234318817f139d 0xaa46448b75059a 0x272400186c11952 0x20240698a5d1442)))) (q (q (q (w 0x1c9c42a885d1016 0xd2426e84ff09e6 0x334429c87fb0966 0xac00f8c790f3a) (w 0xb9441f8839005e 0xff43f0884d051a 0x2194007800d0016 0x2dd61a489ec90ab)) (q (w 0x21645ba86a90ff5 0xa341fe87e110aa 0x34007884d05ca 0x12145224c798016) (w 0x2ec2778c790f3a 0x2134172885510b2 0x3400583fd0fc2 0x27b4406479d801e))) (q (q (w 0xa34007800d0016 0x1b4c53986f8901b 0x27b61de86f090ab 0x1e74292859b1019) (w 0x3400583fd0fc2 0x166e42682e5001e 0xac25984ff1991 0x2dd43ff8525005e)) (q (w 0xff43f0859b0ff6 0x3c00682e5051a 0x2134432879d0016 0xbc0148cc687fb) (w 0x1e7632486d08b37 0x2036172836d155d 0x2a2e34c8a8b0739 0xa401681e319a9))))) (q (q (q (q (w 0x2faa0f1c2730366 0xd241cd4aaf868e 0x2fae2ed87e096eb 0x1ffa63cc4eb0d31) (w 0x177c3e54c8d9676 0x78e0f1839a9953 0xaa2663c1cd0ba9 0x88c1cd4cc98332)) (q (w 0x33461a282a90447 0x12925e5c3451795 0x78a66ac4850a52 0xac01682c10662) (w 0x213416483fd1092 0x339636c869c83c7 0x200267fc5290d79 0x6e40698869198a))) (q (q (w 0xb415f830f0f8e 0xac007800d0016 0x6cc16583fd1092 0x3232662c84d0592) (w 0x3c006800b15fa 0x2a3466287e1191b 0x3400581e30f26 0x33b443241e3801e)) (q (w 0x1f1c1cd827d10e2 0xafc160830f0662 0x1e4c40a8c8d10ea 0xb40f1877f0f06) (w 0xac007800d0016 0x22320f1c3fd1092 0x33161fe884905c6 0x78a680c4e315c5)))) (q (q (q (w 0x128a0f1cc9f198a 0x34c1674d03877a 0xb41ab82c09a0f 0x89c4ea4d098056) (w 0xe741cd824f0296 0x1aec3688a730da6 0x205452e82a70df6 0x7c646880b1012)) (q (w 0xddc662883f1072 0x316c42c85310a66 0x1ebc68487fb0a4a 0x212442681e3052a) (w 0x2c006800f07fa 0xc3c67687c698b7 0x340078c5b10ea 0xb0419882bf0016))) (q (q (w 0xff4424802b005a 0x3234505887498b7 0x316c35e8821151a 0xa543d78d090ff6) (w 0x2c006800f03c6 0xb41608331109a 0x316e1fe88490056 0x21d413e830f1089)) (q (w 0x2a3437d8c8d0736 0xff44248821104a 0x1444268377198a 0xb041988c5b003a) (w 0x1fec015802d057e 0x78c14a87af1a12 0x3c1fe8849109a 0x146432800b001a))))))) (q (q (q (q (q (w 0x78e3bf80771721 0x14443285050f09 0xb415f830f0f8e 0x341fe88490056) (w 0xb0243ac00f0016 0xee44e74b918662 0x21d42f987e098b7 0x3236005800d001e)) (q (w 0x2124015802d1721 0xb40fb43fd87fa 0x12243cc4b918052 0x13e44324ced8532) (w 0x1f82685c0511a13 0x2c43a8ccf999e 0x341a686c00f001a 0x21746868b910366))) (q (q (w 0x9cc64687cf1a16 0x272437d83fd0736 0x331434c8809102a 0x327c426805109ba) (w 0x3400588750fc2 0x2bdc2644051801e 0x92e125839a87fb 0x5fe0c2817f0551)) (q (w 0x1e42125c2570495 0x213635d825794ba 0x98c145485d8736 0x5240a586d290eb) (w 0x2e4624184c88297 0x17d442281cf03f1 0xa401685db10d2 0xb46454c8d80a2)))) (q (q (q (w 0x1f3264fc0510052 0x3c171888d05f2 0x1fea662c00d0016 0x32343f04d0b94c2) (w 0x3c005800d191b 0x343e2b086d29a1b 0x2192688c37b13a9 0x270a541cd0d1506)) (q (w 0x1ca441082b10b7e 0x2ec25387bf0f76 0x1a9467386931a1b 0x22343e683490786) (w 0x2194006800b001e 0x1f366628a8310b2 0x1f343e785050d49 0x2194007800d0016))) (q (q (w 0x7465f8cba8f9b 0x2c00787cd0dbe 0x1a7a00ec865001a 0x743fd87cd8db6) (w 0x3c006800b10ca 0x21662b084c6803b 0x2c007801d1919 0xa444e8401d801a)) (q (w 0x223641c801f0526 0x2162541c6510da1 0x15a42af48598916 0xd4405b82b08abf) (w 0x32ee07082e0991b 0x4be0ba80b9025d 0x78608081e10741 0xdbe084836f02b1))))) (q (q (q (q (w 0x3c006800b1979 0x14942a48d0a997b 0x32fe007800d0016 0x7465e830d17d5) (w 0x3c006800b00a2 0xd140d082b097d7 0x1c240668cde868b 0x7c38589d313a2)) (q (w 0x40a384c83f1072 0x1c1c385804502ea 0xf141e183bd111a 0x20fc00f8693094e) (w 0x19fc2ea401f8176 0xfac0fb841110e2 0x17cc40085ed0f9e 0x2c01684a70906))) (q (q (w 0xbc014800f001a 0xb651b8051039e 0x20041f58d090825 0xf0c1de87cf0e12) (w 0x2abc0cc802d078a 0x28dc510801f055a 0xa4007800d0016 0x7e42280bb005e)) (q (w 0xc343f08cc50d31 0x340058051003a 0x19c400f402d801e 0x1f84016880b1026) (w 0x340058845061a 0x746628051001e 0x31ea00fcbeb10d2 0x13f420940458db6)))) (q (q (q (w 0x40e017802907d6 0x17c4438847b10c9 0x1f3c0178029082e 0x3c005800d0786) (w 0x14144324707803e 0x2c1e187cf0e0e 0x77418a800f001a 0x1c1e00f801d0542)) (q (w 0x120c40081030f09 0x1c26007800d0016 0xc543848707094d 0x7c00e82a103ba) (w 0x1c1e5f588690176 0xac43d7834919e1 0x1c1c3df8729101e 0x34005801f033e))) (q (q (w 0x7e05d8cc5001e 0x141420b847b1971 0xc542fb88650f9e 0x2884405802d0f8e) (w 0x34005801f068a 0x33140178029001e 0x7e05d82a1003a 0x1a1c55e84091675)) (q (w 0x2f842e881d70512 0x19400783150976 0x197453b865d00a2 0x18a430f88710fba) (w 0x3c006800b0c32 0x2980a2 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,188421),(1,3383639),(4,252562438029986288850331385860),(8,927837191354343568),(9,927837191689978000),(10,927848737300267152),(14,12349120600),(15,73123429523509),(16,153937533927429),(20,69823325228985131144814701),(24,106663500726279),(29,106663500726409),(30,873787398286360708),(31,873790147803627652),(32,896322989347455108),(34,139104932864201),(35,11275468937),(36,13422952585),(40,1491077),(41,232760535926521445027263594516),(42,819721658540924933),(46,15089778950057228369924),(47,16711917713),(59,3449175),(60,14942214005766452543494),(64,873787398823231620),(65,873794545850138756),(66,932351786366419076),(70,16107577515),(75,1513254010252525640),(81,14832844945),(98,98966516703378),(99,116558702747794),(108,14130629347210840129606),(113,100066162565266),(114,117658348609682),(115,117659959222418),(120,25636356151),(129,1121523315238314117),(133,123875410563966681466545386598760192196612),(148,841895944026646574139248672797),(151,15975294745731460735002),(163,3137917),(165,25635856415),(166,3121493),(172,130869688240410236721250326),(188,10805821596),(189,15033704604),(191,11363464596172608692259),(193,1342104577746755623),(196,1080962877890191413),(209,10773132750418941878306),(214,94569275629730),(215,98967590576290),(216,98967590600869),(223,15503507567),(224,10847144907794660253730),(225,3121467),(233,132506654728355),(236,819750800968704162),(237,1035923583082487970),(240,6491064346189190028628167487651862),(241,8539483772414766191041708695150614),(265,837765199746654375),(270,1342130966160039973),(273,11806195463340117303333),(279,130870204740245898366631972),(293,1441184869865873447),(296,11474145060614866092052),(299,3121473),(302,128452426897000134244384806),(303,106663500726277),(319,11216124826914795126824),(324,97318457409704),(325,131953275027628),(335,122103647846613067556470802),(339,3383679),(355,4058562950183015301158),(378,15503958161),(387,127003324784697),(396,9335137999109827461252),(398,1040449725718405270),(400,14610172612439680614406),(401,1387139475112869893),(413,8855247895676448055337),(414,1013431426488434778),(416,1711436585461309485),(418,1387139475112828948),(432,112712626946228),(433,138551150198964),(434,14228742341),(436,1135019818724262044),(439,130869688371029469389119510),(447,210014304690223),(449,14094708618988599263279),(450,14094708618988599263263),(453,12819316918),(454,1040435979809480854),(457,69521462848593782441025686),(459,210564866211932),(469,128657424261157),(471,126034132625999394608021571),(473,13624737989),(480,29622150964808873643827255),(483,11953868503918762827842),(487,112163609419970),(488,116561924366530),(493,17115575191167699038926681480905146372),(495,12027736546106405347394),(496,12027736550504854519879),(506,963883583378350274),(507,15089787958356128956422),(508,1035945575865442501),(510,11474271178448809017366),(511,210014304976975),(534,11953868503369007013954),(542,1153054011731583152),(547,13909268418326325510214),(548,25636487223),(549,13909259411126936551492),(550,441397847418904617),(554,2793783),(566,1261056277732368406),(567,128651249950725),(574,1008921229322191048),(575,1080978823360118984),(576,1080987069898670284),(585,119989245278008415965200388),(592,762599174861357561160967536676),(621,38385900758362177215100286465173749892),(647,1076488969238864046),(666,230284051237417362433687814148),(678,9335065932720770252932),(682,1531274456545697812),(684,8523395679381676802206),(685,596758434193022724396086067374),(687,210013633830991),(703,1008928926440472751),(705,140752589619345),(717,1085491219751575685),(727,84628054382817773319536648),(752,126453568970865),(756,1121514519010910377),(764,130857387212871),(770,10994750414719189090347),(771,12654745688531666354198),(772,139104932864216),(776,14094465526323815514206),(778,123157383282747),(799,138554573168874),(800,126458065264724),(824,3514649),(842,237501088940082),(868,12618253038345417015366),(880,15238163658893807714398),(884,208915598762044),(885,1139533315634217118),(886,14499438098204019703812),(887,94905288805022433649508378),(888,14647012050793696116740),(889,130857387474983),(890,169882935853116),(891,14794631044877875544068),(892,235235811468354868127023104006),(893,3547457),(894,27716730935),(895,132506655056079),(896,206716306915383),(897,36573252940546272940818452),(898,14832246870),(901,14315015698961427202052),(902,3468384250458863493170),(903,14610163604140780027908),(904,14794640053176776130566),(905,14942204997467551956996),(906,1914088669464338473),(907,14351918195407746891782),(908,33248928423652761168109641),(909,34155954856779207676674121),(910,129660910084843282132140099),(911,227055728476210),(912,3187039),(913,1153054011597389999),(914,1531290399598616581),(915,206716306915381),(916,3547445),(919,3449113),(920,130857387548873),(921,13423149159),(922,3547417),(923,208915598811228),(924,25636487227),(927,231453774987314),(928,235302065684530),(929,3252517),(931,3186983),(932,3137845),(933,3252519),(934,15436677288),(936,20771073923561113647448597567545327620),(938,3121461),(939,3186987),(940,3219755),(942,3416421),(944,3514711),(945,3514715),(946,3547451),(951,3383643),(953,131954818482288),(954,3449141),(955,2629913),(956,118478825963331667227705350),(957,217894373905068582172308439048),(959,3449143),(961,3547447),(962,13422862377),(963,3416379),(965,3416411),(966,106663500726289),(970,230905831194677),(971,13909390001220465631254),(972,229254751731762),(973,3219787),(974,210014305083454),(975,3219781),(977,3187015),(979,3252551),(981,3449161),(982,141304224555153),(983,873800593164091450),(988,37782326334113491792052244),(989,3449173),(990,14832246886),(992,3481969),(994,4612172437977160917014),(995,873790697559441448),(997,1035934577795940454),(998,139104932864184),(999,900826588974825544),(1001,14094852751771008909391),(1002,2580789),(1004,11363464597822077575204),(1006,1053948976305422442),(1007,126458199416918),(1008,1116999371088609400),(1010,1013430327178879126),(1011,3449189),(1012,37726237701609613682603340368872850858710633857028),(1013,3416427),(1015,3481963),(1016,1008919579249197214),(1017,2271904730338006148787891343589382),(1019,12618469214426132832338),(1020,25637543998),(1021,1135013769598091388),(1022,873798394140835894),(1023,954869784503271508),(1024,963876983758012502),(1025,3800452668132514504777),(1026,3800299527601094262825),(1027,11806186455591039664169),(1030,1441184320042999840),(1031,169328750534697),(1032,9445818460257039810735),(1035,828761848514101396),(1036,959367887847751827),(1038,229256563925052),(1039,126455112409128),(1043,37783101241497370002866249),(1044,230284051237417362433620705284),(1048,23019241566),(1051,8781690617263169880196),(1056,14698029114),(1062,176480005750844),(1064,118761551593629),(1065,109962437992520),(1066,945813394018091088325082480646),(1068,1540281106246066198),(1070,4612172441276031369264),(1072,123159664599129),(1078,981884780365406231),(1082,131954214576300),(1084,12215189561),(1087,136354475982937),(1088,7859132730048387391633),(1090,136354475868249),(1092,122609909031058),(1096,210013029621815),(1098,131957099831405),(1100,210019204644958),(1102,208915598762043),(1104,25636356155),(1106,7969961820425911681156),(1108,131403384914083),(1110,1053942376752324662),(1112,12617996333166656798775),(1114,126458199482454),(1116,11806479191216354689072),(1132,981897980142665818),(1236,13873068559296836042808),(1237,16644964582),(1238,136355549855864),(1239,12215001145),(1240,64382826985815726577852473),(1241,1040449724912951465),(1242,127006881947811),(1243,196271215050812),(1244,207266331369564),(1245,14462598659850004201478),(1246,1582191371073917402547305542893572),(1247,123159531028549),(1248,1040455223880638665),(1249,208915598770229),(1250,208915598811189),(1251,210014103363639),(1252,3383607),(1253,113950704317126410224246876),(1254,1541626553982344917482255098626052),(1255,1541626551262151142884897198227460),(1256,14351864145614343290884),(1257,14499483139698522718212),(1258,1582216129875072045039775274549252),(1259,15200387363504195518484),(1260,1139531116745236628),(1261,12544763301824874299412),(1262,15436873841),(1263,16108011744),(1264,1531274456680013877),(1265,2810197),(1266,11437373172956122243122),(1267,15034024049),(1268,12544457057050414456914),(1269,123157382602773),(1270,119989023854011543407607812),(1271,16107962471),(1272,1076469725167599760),(1273,14056914439506498437162),(1274,563010433742094389),(1275,1630371791967707210),(1276,199019188805674),(1277,1342104578082299938),(1278,1724912746170343477),(1279,1121518367436087446),(1280,1769969080590188548),(1281,130857387237539),(1282,11363757331797856657444),(1283,16107765928),(1284,127008023060646),(1285,136905372737752),(1286,136905372737751),(1287,16644636817),(1288,140754200223957),(1289,1121496924677259414),(1290,116554340130821),(1291,968391031363518614),(1292,1531273906991308805),(1293,121510263562434),(1294,100616455241791),(1295,136903761928278),(1296,3416373),(1297,3137879),(1298,3383611),(1299,25569378366),(1300,136903493492920),(1301,3137913),(1302,140754200305877),(1303,25300942910),(1304,136903694672041),(1305,136903760986184),(1306,136903694655657),(1307,3416405),(1308,29622150964808873643917362),(1309,242662847204281874212022796308),(1310,824258248953872534),(1311,210564597612600),(1312,72846304027460789452734608),(1313,8191345281055142961309),(1314,36573400640615597048528916),(1315,1117010918443516017),(1316,12618117933655130808342),(1317,8523224525002375504008),(1318,470968576149796767899684002923542193684484),(1319,3219739),(1320,1121523313090371697),(1321,125736255201669285199405106),(1322,1387155418501259314),(1323,2548021),(1324,140754200223945),(1325,136903627808952),(1326,3416445),(1327,927846537807249552),(1328,208915598639157),(1329,1040432681274646678),(1330,136903694672053),(1331,3121529),(1332,1040432131384615062),(1333,990910679573176515),(1334,169881123831858),(1335,990910129817329860),(1336,208915598639163),(1337,25636233278),(1338,1121500773102297238),(1339,130857387352233),(1340,12544182334724164321333),(1341,12618253041644019048530),(1342,140754199961781),(1343,140753327235193),(1344,208915598762076),(1345,210013902397502),(1346,130857387614409),(1347,103366958029716727928602697),(1348,2498843),(1349,4464508416693807546400),(1350,3449209),(1351,2629943),(1352,11843079942089057124372),(1353,990910679573176521),(1354,1153058408301519029),(1355,8523395679932774949014),(1356,936859236700323909),(1357,1873531533873578016),(1358,16107315273),(1359,13422960761),(1360,1013429227599569017),(1361,1013429222901751894),(1362,12544200349672563974197),(1363,12544200349672563974164),(1364,1040435979809530006),(1365,1387175209643450404),(1366,1040453574143418569),(1368,1724210337328127398455371941068804),(1369,139104932995256),(1370,11437260579666835972118),(1371,1157562008532557927),(1372,11437373169657520209958),(1373,846822926480610586443203100694),(1374,72846488458864483460726960),(1375,15503769711),(1376,11437247068867953836054),(1377,11437373171306854801458),(1378,117571246064808974679588868),(1379,206720602153048),(1380,127006882062499),(1381,1071983718196240547),(1382,1396146674501828646),(1383,1396146674501853222),(1384,1085494513521107053),(1385,140754199945385),(1386,210014305083486),(1387,232759024658444849163868217394),(1388,9187518980838405775496),(1389,1121523313090568337),(1390,12544200349672563974212),(1391,1085497266528452719),(1392,9187334332152090640407),(1393,12617996333166656897079),(1394,3088727),(1395,4612100383681657872406),(1396,11363464596172608708628),(1397,208919893876828),(1398,9731776569),(1399,1711436584052023349),(1400,232760535926521445027263594564),(1401,11806479189566885912624),(1402,15705358435),(1403,2810167),(1404,11363577186163293044772),(1405,25233924184),(1406,25233924181),(1407,12544457057050213105732),(1408,25703686229),(1409,14130485214428430483478),(1410,136903627710648),(1411,9187518998432739565704),(1412,1121523315238314129),(1413,15436226673),(1414,118760746303633),(1415,14698029162),(1416,11363464596172743024676),(1417,1004421478052601992),(1418,12617996334815991488567),(1419,1085498366040080493),(1420,25569378398),(1421,563010433809367132),(1422,128656686538949),(1423,210564866080828),(1424,11275477113),(1425,563000534647611414),(1426,14056689230934203318308),(1427,968384434159100025),(1428,563012083009699932),(1429,9445818463005818880111),(1430,1121523313090371657),(1431,11275477105),(1432,594255047030043960236485263433),(1433,126458467663945),(1434,117661166788694),(1435,1121517267924459668),(1436,102266795630643),(1437,14497259653),(1438,126458065911892),(1439,1153058409241305256),(1440,1396148323836420134),(1441,1396148323769196582),(1442,1067476271016558792),(1443,1053944575775555645),(1444,7822248249101095420036),(1445,122608365813934),(1446,9335047913924214259844),(1447,7969961830873486770324),(1448,693314129225165655780781899796),(1449,12617996333166656823363),(1450,12617964804669790797879),(1451,210012559884319),(1452,210012559826975),(1453,1414163272303042586),(1454,1040435979876753577),(1455,981901272838471763),(1456,131955623256148),(1457,210013902397534),(1458,1153058408234557624),(1459,229256563884092),(1460,15503056967),(1461,12617996333166656675891),(1462,11363865418738669363250),(1463,3121495),(1464,1711436585461702716),(1465,1540281106246066246),(1466,11806479191216153337904),(1467,11437481256048577101871),(1468,8892398125842777112708),(1469,4612231013361833705528),(1470,116561655308372),(1471,981901273375367252),(1472,131955623403604),(1473,15532428756830967447588),(1474,131956832108628),(1475,209465085984824),(1476,8523409190181431484612),(1477,127006815051942),(1478,1153054011597381808),(1479,11437260581316170539046),(1480,12617969311019002544150),(1481,123159933796447),(1482,25300811835),(1483,98967321780281),(1484,1582171564033141253508066162376710),(1485,102265856663610),(1486,119858042708058),(1487,117659019452502),(1488,98967321780276),(1489,12544200349672429731917),(1490,16980377699),(1491,927840490963058740),(1492,210563054059570),(1493,3615985221895981555762),(1494,27918057531),(1495,12544200351321898524740),(1496,136354072313897),(1497,1878054926186668085),(1498,126455112474726),(1499,136351522816052),(1500,131953878057001),(1501,140754200207561),(1502,131953475354665),(1503,139104864895082),(1504,1582216135013560243774555336785924),(1505,1076477972109123778),(1506,481941791286378546),(1507,11363464595622852968468),(1508,3137857),(1509,11363446580124630491177),(1510,1711489362824749109),(1511,8523404688231541416137),(1512,11363460092572981411860),(1513,1878054926790713394),(1514,1878059874593038386),(1515,4665206772184756009858194104090628),(1516,1121514519010205719),(1517,119860189937705),(1518,14351949740946371952644),(1519,131956025909338),(1520,132506923622598),(1521,131955623100457),(1522,116559507824724),(1523,138555109474428),(1524,62266099929281262238433412),(1525,8926322776),(1526,11363577187812761837597),(1527,12617996333166656921622),(1528,128657222557782),(1529,136355146301539),(1530,11400484201054459207700),(1531,16644964520),(1532,109962438058024),(1533,14499523693536048365572),(1534,131957100642415),(1535,128657893744743),(1536,15034179708),(1537,1080992565509873716),(1538,128654940856372),(1539,120408603852852),(1540,98966516719765),(1541,12765570287955625025562),(1542,3800425643785635618886),(1543,16643334151),(1544,126941232931663381042520114),(1545,1878059875398467634),(1546,990910679573160136),(1547,16643334161),(1548,98967321714740),(1549,1121517267924459541),(1550,1117019159479050347),(1551,614080526323379183558149144696),(1552,510089935508051612032952303656),(1553,210014103625807),(1554,136903760986153),(1555,14499546182396724600850),(1556,208915598319661),(1557,6369374840931900075437192479227932),(1558,1396148323836420118),(1559,14462598669197799194630),(1560,114859537981652103437107245),(1561,2810137),(1562,118780983586204341577580548),(1563,15033761913),(1564,12654862782120434253832),(1565,12080865429),(1566,1071983718196240559),(1567,130857387352239),(1568,130857387614403),(1569,130857386434599),(1570,75263823616291722141278388),(1571,72543814291112455550042248),(1572,1121523315708190921),(1573,12617996333166656921670),(1574,1711436585461309493),(1575,115158154280041279920726066),(1576,126455917715508),(1577,14056689230934203318292),(1578,231451157504041),(1579,1391681010508718133),(1580,136353803870281),(1581,115708633899865784369771796588578694283268),(1582,3121463),(1583,231454378967090),(1584,15532428756830967447572),(1585,900818889104326697),(1586,131953476304948),(1587,1711436585461317677),(1588,109963243749428),(1589,1531271707766587445),(1590,136355548889129),(1591,132506923622566),(1592,102762052371028396944760900),(1593,1139534415280119956),(1594,557140423225748309131459166340),(1595,227056332455986),(1596,1693419986049638456),(1597,140754200305865),(1598,68623058633117540774133881577303752708),(1599,1013430327178862740),(1600,112163609436357),(1601,210013633863759),(1602,62266099888742817472839812),(1603,990910129817362633),(1604,1387141674337476627),(1605,9187518980837935972488),(1606,11363757330148387749917),(1607,7890624882220976496232911356428294),(1608,1927017100693637863179502787624964),(1609,1121500773102297254),(1610,229253677752355),(1611,14966595740),(1612,11363640238757300838436),(1613,1441220603993784349),(1614,8892344072204908544136),(1615,136904701190277),(1616,170980635459634),(1617,9334971339537013407876),(1618,138554371817629),(1619,1013430876867567764),(1620,1035934577795940393),(1621,209463542431794),(1622,1724175665335251888982071854546948),(1623,3357703786016606183474),(1624,210012828524599),(1625,26297272851906477079044146),(1626,1080990367426560146),(1627,11806425146921314607145),(1628,1080970574069645353),(1629,968378385771577503),(1631,14020538927445747736629),(1632,1751954682080706564),(1633,8892371083905792802978),(1634,1089593),(1635,1071983718196175017),(1636,11363464596172608782371),(1637,113648177502623100310323256),(1638,1085496718316462281),(1639,1116999371491393682),(1640,96725429042773705840017453),(1641,4612231004565740650549),(1642,12544348970109601751060),(1643,1720437185901617214),(1644,544982288182976562),(1645,1080970574069645415),(1646,207264519176242),(1648,4612231012812077891640),(1649,1711436585125978189),(1650,139104932995288),(1652,14295277657),(1653,1693419986183954488),(1654,1878054926387961875),(1655,11363640236558076231700),(1657,36573253062157757671997462),(1658,1396146674501828639),(1659,1711436585461260333),(1660,117572131616617501670113286),(1661,37782916629923850497703956),(1662,139104932864215),(1663,1711436583985127484),(1664,12617996332616766865463),(1665,12544200349672429731907),(1666,1396146674501828630),(1667,11437373172956122243110),(1670,309511609325692415654115082293),(1671,210012828524606),(1672,1582216135013080628428638888443908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474192,get4 s2474192 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474192 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1c3c285031675 0x3c006800b193e 0x340058a8d1996 0x2fac4348cc5001e) (w 0x19641089c2805b 0x21a400e8029005a 0x12e2014c2a117d6 0xbc0158865197e)) (q (w 0x3c006801f0ffe 0x1e12015c8210016 0x327c67287c70a06 0xbe2b08ad4805b) (w 0x3c006800b0059 0x1ffc64f87c71972 0x332c005800f001a 0xa43fd802b151a))) (q (q (w 0x1ffc5f58869198a 0x2c007800d003e 0xc2c1848cce803f 0x34005801f1092) (w 0x76028801d001e 0x1ffa00fcc571409 0x34007801d19d2 0x40c65440298016)) (q (w 0x13b427187cf1002 0x74007800d0016 0x166c66d402b8052 0x327c3e584ed0f9e) (w 0x2c432802b108a 0x7426e800f001a 0x13bc014402b8052 0x2c01587e1003a)))) (q (q (q (w 0x3f2005c00f001a 0xa44156400d81a6 0x65c4e7400f8332 0x114c263401d833a) (w 0x11ec20840298992 0xf141de89cc8057 0x1461a486c0805b 0xaf4160830f0359)) (q (w 0x40e2b086ce81fb 0x1b20cbc441079d 0x2c18c406d8016 0xc660058b48833b) (w 0x1532229c00b16f1 0x2c5a644bb8016 0x166e00588368a9b 0x2292020c00b0081))) (q (q (w 0x2c01f46c18016 0x2160058084807f 0x20201ec00b0079 0x2c04140818016) (w 0x136e00584da8107 0x3212383c00b17d1 0x2c63a47098016 0x2e0058ca28f0b)) (q (w 0xb223e3c27b13a9 0x200614687e185ca 0x271c16486470de5 0x16e464c42c986fa) (w 0x52c12789ba8de7 0x38a41bc6d114e6 0x20e6556831d02d6 0x4c00880150ff9))))) (q (q (q (q (w 0x7342e8483f918a 0x11ec27f8596908b 0x53c0918b989093 0x1e62432c51f0a2e) (w 0x1bc4500810d0536 0x1c4419089bb0e7a 0x53c050811f04b6 0x145c60586d308a2)) (q (w 0x198c3c248698f16 0x6c2e784d30ba6 0x20fc14188108f0b 0x1b40b585870aea) (w 0x286c2a5831d155a 0x11ec5c48785087e 0x21c646283eb09f2 0x15d441f86631509))) (q (q (w 0x223618e8aad02d6 0x22962ea82610d0d 0x15d423449cd8cc6 0x57426c44698cc2) (w 0x11a441f85770b32 0xf441b28441139a 0x2e244388785111a 0x11ec46283eb09f2)) (q (w 0x11a624884928883 0x110e221814100d9 0x11a248c4f70961 0xd0c3854493861e) (w 0x1e1635c86bd0c5a 0x1b2438c24300d9 0xaec446c35306aa 0xaec09e8870939b)))) (q (q (q (w 0x1bec1cd4871857e 0x186c3064aaf9066 0x2d26186869e9677 0x105a5a6c3391249) (w 0x23721fcc41507f2 0x27c04d855d0b32 0xb840e78b2096f3 0x1b4c1b588b1118a)) (q (w 0xa9c00184cb0192 0xf4c18386991012 0x238404f8099082a 0x2a7c2ed87bd16f2) (w 0x22c61a48cfa8f7b 0x343a3dec4e90f79 0x160a54fc48b1752 0x95c1ce4b2189f6))) (q (q (w 0x2fa6113839a9733 0x2fae15f80a70631 0x1ef62b787bd11a9 0x166262bc53d0145) (w 0x1ef604f809b0f7a 0x29fc47684fb0dd5 0x16742c1807b00fe 0x29fe04f809b18ae)) (q (w 0x16942e286e10fc5 0x18c47286430756 0x186404f809d00c2 0x2abc36943ab8786) (w 0xeac31a8a9c8c87 0x26c62b859d0aba 0x14144668a7f013e 0x18d62c1850111a2)))))) (q (q (q (q (q (w 0x1fc03d84bd0dd5 0x27c04d8c570b3a 0x18d447685831546 0x1b861bb89e48c6b) (w 0x1ce231ac7ad0c69 0xd2c1cd46eb8c92 0x1f8e19c86ba8f5b 0x27c04d8aa10b31)) (q (w 0x21a253fc70511aa 0xa9c25186cf077a 0x29144058809146e 0x14a42428699153b) (w 0x29fc2ae856f11b2 0x1f403d883d00fe 0x18d4478887d011e 0x29fe57684ef11aa))) (q (q (w 0x2c2446684ed104d 0x1b7c47485d911c2 0x121431a88f11642 0x16642b788d90a52) (w 0x1c1453f88ed09f6 0x1f403d807f11aa 0x18d4478809f0136 0x2bf41828a9c8e0b)) (q (w 0x29fe43e808f107a 0x141436f8b311199 0x120c2718a7f11da 0x16642b0863511e2) (w 0x12f403f807b0b02 0x142c051809f0e0a 0x26e44784a7f8136 0x209c47849b98c6a)))) (q (q (q (w 0x1c1424184e30c6a 0x1a6418385e0953b 0xedc1e98af0860f 0x14145bc8417082a) (w 0x26418388ed00be 0x1c1424184e3013e 0x17864dc8a9d119a 0x15ac0a5837b02b1)) (q (w 0x1964368415981a2 0x23c2af89bb06f2 0x2b44470455f90fa 0x1cf408881590abe) (w 0x10cc11686f713a6 0x128c35e86b914e2 0x2e451b8a5d054e 0x202c40488150166))) (q (q (w 0x23b41828afd148a 0x20f42f088e90dbe 0x138c31a88f1011e 0x44653f87050906) (w 0x23c1bc837b1375 0xa9c3e9415990fa 0x15ac26345e18006 0x2ec15847d381a2)) (q (w 0xd2c3198b7a9373 0x14cc047883d13a6 0x18d447881110a62 0x2c3a53fc70509c6) (w 0x5644dd86d10caa 0x21f404787d314fe 0x44429488d90906 0xa9c03d807d00fe))))) (q (q (q (q (w 0x138c34c88090006 0x29fe382863511e2 0x2a761a5862f16f5 0x202424185e114fd) (w 0x29fe38284e30d32 0xb3c0b981e10381 0x1d3c4e98c911376 0x1c2c64782970e26)) (q (w 0x786047887d107a 0x2c2a3a7c30514fd 0xc0445e8a7f95b6 0x1d3c55b88ec9543) (w 0x2a8c52888e09547 0x1d3c47686df11d2 0xa3412886e094a3 0x2a8e17780bb0692))) (q (q (w 0x92c13d864b03c1 0x2b8c26480290da2 0x1f0c41582cf0736 0x34c396877d0f22) (w 0x78640e837705de 0x23140f083391081 0x23b436f88e914a2 0x14a429888d90e9e)) (q (w 0x1ec03f81110a66 0x138c31a88f100fa 0x1602088c7050906 0x1fc03d81e18d62) (w 0x2b8c57084c68497 0xdc4369882d00ee 0x1ec12588c9071e 0x92e2ae84bd00fa)))) (q (q (q (w 0x2e9c5518b2d1189 0x1fc03d807d0496 0x23342ae871b11c2 0x14142ce84e30906) (w 0x160c04f809b00be 0x18d447887050222 0x157432786ce8497 0x14c44e9859d1376)) (q (w 0x2a9467b85250a66 0x27c04d808f107a 0x297451b811110fa 0x1f4c2f082a71016) (w 0x23b418388090006 0x120c31a88f10496 0x1e6238dc70509c6 0xf7c00385a7053e))) (q (q (w 0x33419080790f4e 0x13141b883790c96 0x1b4c3678ae3098e 0x1f4c1fd887d011e) (w 0xd344e9855e853f 0x1ae435e88e10c5a 0x15742ce852505ea 0x1c6c1828a9d053e)) (q (w 0xa9c00185e10fa6 0xc1c405880914ba 0x20f412588ed0a12 0x125404f809b011e) (w 0x160c24184e3097a 0x18d447887050222 0x27c04e89ca8497 0x2bf4476429f8a4a))))))) (q (q (q (q (q (q (w 0x23a431a88f1053e 0x17e088805f0496 0x1a640758a99094d 0x27c04c88ed0a12) (w 0x120c27184bd092a 0x1a345f083aa8133 0x14144668a8711c2 0x131c26283d30132)) (q (w 0x20b43dd8077151a 0x160c24184e3013a 0x16742ae824b11d2 0x27c04d811100be) (w 0x16742ae86110e0a 0x26c12588e900be 0x17e088809f013a 0xb3a04cc2770f8d))) (q (q (w 0xefc251409d85e2 0x14cc35e41118a62 0x131a13bc34d0497 0x28a14fc6d302a6) (w 0x28e02f88d10a72 0x160c28084ff141d 0x274a17ac05f11a2 0x562183c52f0a5a)) (q (w 0x1ae4369852d13a6 0xd341a58a5d054e 0x1a645bd880b1012 0x16642ae84f102b3) (w 0x23c41e84f3060a 0x17c468809f0136 0xeae31a88f10146 0x13942b0830502b1)))) (q (q (q (w 0x23b430f83ab11aa 0x192432988e90dbe 0x1ac435788d911ca 0x1f403d883d00fe) (w 0xbd431a88f1011e 0xeae14682aa82b3 0x299446043bf8692 0x1abc472861d1386)) (q (w 0x23a4280863511e2 0x17c46882f50dbe 0x220464084d68a13 0x2cdc248850100c6) (w 0x157e051805f11a2 0x23142af83bf174d 0x20ac3ba8a5d0a12 0x2cdc05786cf105a))) (q (q (w 0xfec03e807b00fe 0x157431a88f102b2 0x17cc47685010b32 0x28c04f805f11a2) (w 0x1ec03f81e10136 0x17cc47685010b32 0x28c04f805f11a2 0x2a844d741598136)) (q (w 0x1b7c474815903c3 0x56617a85f311da 0xe6c21a82270a69 0xa9c37d8a711a1e) (w 0x202c404881514ba 0x2a2c5bd869902ea 0x26c4370450989ca 0x157e462806100c6))))) (q (q (q (q (w 0xa542af8bc7174d 0x2bc19c807d118a 0x1ec25e858118fe 0x20b43bf877500fe) (w 0x157431a88f10da6 0x17c46885010b32 0xdc404d80a3013e 0x23a22afc1591192)) (q (w 0x160e17a86df14fe 0x22f413e81e10735 0x20cc37d855f0b06 0x18d447883390da6) (w 0x16642ae86df11d2 0x27c02f88d10a02 0xbd41b8809b0146 0x190a2afc1591192))) (q (q (w 0x160c45e81e104fa 0x23a431a88f10672 0x14042cc855d0dbe 0x28c04f805f11a2) (w 0x232417a83710136 0xb945d341e182b2 0x18403f80631362 0x186462807d00f6)) (q (w 0x135c1e986730801 0xe7406480f301de 0x1bec0308af30596 0x20b4419877f0f56) (w 0x7844628891052a 0x23542488b37076e 0x23a42ae83710abe 0x26c28086df0b32)))) (q (q (q (w 0x28c02f88d1013e 0x564464833905ea 0xe72030c63511e2 0x13c451f4063824e) (w 0x13cc2cc855d1142 0xc14051809f0136 0x564464806111da 0x235203ec05f11a2)) (q (w 0x20f41b8807d0a12 0x232419c805f011e 0xc1431a88f102b2 0x2c32030c06111da) (w 0x234403088cd09fe 0x1ef42c08b2700be 0x27c2cc807f00f6 0x233427f80a30136))) (q (q (w 0x1ee02f88d100c2 0x1b7c4748583165d 0x1f617a807b11da 0x22f44e28a351181) (w 0x3c441585f114ba 0x1b7c474807d118a 0x16642ae807b11da 0xbd403088cd09fe)) (q (w 0x23c402f88d10146 0x17e04f809b0c6a 0x186172828d13c9 0x6b202fc05f11b9) (w 0x1eec66a407b8316 0x1fe112827e80fb 0xb32047c0190189 0x93413f409b851a)))))) (q (q (q (q (q (w 0x6b204fc39d0746 0x6cc0df40a3831a 0x5661bb880081df 0x63659b80a713fd) (w 0x32da0f0c33f0d75 0x2ec5e342258672 0xb3619f8cfa849b 0x174a17ac0170189)) (q (w 0xb9458844018316 0x1efa2afc3490a13 0x4c38345838e6a 0x18d602f8a5e8c23) (w 0x190e48481cf1331 0x166a339c16b05c1 0x17c00880150026 0x209c493459b8e62))) (q (q (w 0x4400a87ca8e0b 0x84a383c05f0026 0x884302421384ce 0x10b61d4842c8443) (w 0x2112302c4f318e5 0xeb4004471b8cc6 0x1cb617b8bca8013 0x2f5a3a7c5a51675)) (q (w 0xba456b47a790ce 0x1ef617287c48f57 0xf6a0c4c2a10311 0x9401643db8072) (w 0x76012801c805b 0x1b823d5c28d0f55 0x77419d46e185de 0xb2614a82c88677)))) (q (q (q (w 0x18423e2c5f11205 0x38426a461180be 0x1f2e13686108f8f 0x7ea40ec16913e1) (w 0x17bc4cb483d84c6 0x443fd484192ae 0x1fee02f8013002a 0x257a43ec5d91349)) (q (w 0x9444f248818bba 0x22f6282840e84a3 0xb62460c87d1335 0x17bc4ab48c58396) (w 0x17744ad48c98bb2 0x25fa464c8c9132e 0x241a466c9650a52 0x265a468c5df0bb2))) (q (q (w 0x1c2246ac8d10f8a 0x247a384c05f0022 0x17644ad48dd98a2 0x2ac08d48e18bba) (w 0x239631489488157 0x2512474c19f11ed 0x1ae2476c9490bb2 0xb9456048f19956)) (q (w 0x243c14a890c935f 0x96c22887f29363 0x1dbc36986cf0a2e 0x51c45049cb854e) (w 0x23ca528c7e3141f 0x244252fc91b0bbe 0x2c645404a7f8bde 0x2a7641586d69533))))) (q (q (q (q (w 0x2a961be8aa18f32 0x134a55bc2a70e71 0x7240fc4ac189f6 0x2b5e0a387e295a3) (w 0x2b864878adb8e72 0xb6a576c2310511 0x3c2578c16b02da 0x209a584c6b9028e)) (q (w 0xb42585c48309be 0x181a168c37d052a 0x11a303c37d052a 0xfe40f9c05f03e6) (w 0x2c3e06e8080961b 0x246a588c5f31221 0x17b448f4b218bb6 0xd2c13d839a964f))) (q (q (w 0x2cbe31487e2965b 0x2c9c4904b3194ba 0x2cee328891c964f 0x1ae25bcc3e709a5) (w 0x117c2e74bc78a52 0x2f5e09b81789797 0x109a055c1630155 0x23fa213c45f076a)) (q (w 0x543d7445f8be2 0x314602f80130022 0x1b262bc5f111ed 0x31d602f85470a96) (w 0x12d425c84ff079d 0x324605380e2990b 0xb742e9881d0ba1 0x54610481d80be)))) (q (q (q (w 0x95c3f14c2180be 0x5060a08366993f 0x17c4464ca3847e 0x343c2748a3e911b) (w 0x32de36f8a589953 0x32e649781b91315 0x1bb44e982910e59 0x17c00a8c1e8e5b)) (q (w 0x32f612082c0983f 0x1b265fc2f91911 0x150602f85450a82 0x17522a2cd0f1311) (w 0x33aa662c66107d2 0x1b2665c48319ba 0x17c4f8406d80be 0x12602f804893e3))) (q (q (w 0x672023c05f008d 0x17c520419d80be 0x114e02f84529483 0x153225dc05f0975) (w 0x17c00a454d80be 0x4602f8010802b 0x136a009c05f0025 0x17c00544db80be)) (q (w 0x273602f89cc8017 0x124a438c05f10e1 0x17c221449380be 0x110e2ed8bb480bf) (w 0xbb414b81b51599 0x88e1148222836b 0x1fca114c22d17d1 0x25e2116c6d114e6)))))))) (q (q (q (q (q (q (q (w 0x187c4f947f38bda 0xaea4f9c5a50dd2 0x106c4ea4bb58626 0xd6c1ac806c97d3) (w 0x26ec183878486b7 0x1b4c53985670e2e 0xdfc4058a5d0682 0x1e12183c809054e)) (q (w 0xe041a087510e2e 0xe043268c228703 0x2974153837f060e 0x183a183c80b1012) (w 0x20ac3f5873f0636 0x274c41b431b905a 0xe6c296852f0452 0xdc453887e3073a))) (q (q (w 0x2f0c2e9437f8672 0x17c447e43818ba2 0x1e160eb82d88ea3 0x2f0e2d08c970b2d) (w 0x134a64bc5031461 0x49c61a4ccf89ee 0x270c5308227106e 0x20844168b75073a)) (q (w 0x1c9a113c3490f26 0x195467c4c3589de 0x337e2418a3899bb 0x339e32f82850d0d) (w 0x166a674c45907e9 0x6b2678c5d103ae 0xc6618c80c700ce 0xa2a67cc3091189)))) (q (q (q (w 0x34260fd81f90472 0x102685c13902f1 0x344e1f883f30022 0x1c3a68ac30916b9) (w 0x8f41444d178e86 0x1c2211ec68b0d06 0x1a2268cc6670cca 0x37c26a4d1b84c6)) (q (w 0x347e1f885d69a3b 0x102690c3490739 0x21440624d2387e2 0x13d45bc4d25896e) (w 0x70e0e183269a4f 0x2fe2694c33f03c2 0xfac2ea4bf98bea 0x42e083810a9a57))) (q (q (w 0x25c2568c1a715a1 0x34b656e84a3090a 0x34be21d843f0b41 0x2592698c5ed1349) (w 0x23ea699c97309c6 0x17b44d34d358be2 0x31b44834d37934a 0x307660e899e98db)) (q (w 0x34e649f84831279 0x25e265cccb91201 0xf3a69dc96b0906 0xa3c3774d3d8036) (w 0x46e099811a8ddf 0x148a69fc5d91291 0x26926a0c16d02ca 0x350e44a89a10c36))))) (q (q (q (q (w 0xd9a108c2110321 0x1aea6a2c06900d6 0x2a408d4d47912a 0x35262f689488237) (w 0x352e4d086511335 0x2d1a6a6c3b107e9 0xfb40204d4f8c92 0x1354269870901be)) (q (w 0x46e08d84b487db 0x78259dcb3b1235 0x269c4d189210c36 0x148a6a8c94b133e) (w 0x13cc1f6411b8236 0x23a6474890e87db 0xc9a6a9c6510dad 0x148a6aac28f0666))) (q (q (w 0x13844a74d578156 0xa3c6944d5989ca 0x356e44682c09a53 0x24fa68dc26f1a35) (w 0xc2415f4d5d81a6 0x25a454189669abf 0x25bc241897c9ac3 0x14fe29f806c9ac7)) (q (w 0x24e26b2c1690e11 0x359e4be892300c2 0x35a64cb86511339 0x35a432586491329) (w 0x1af45408b469ad3 0x35b60cf89229ad7 0x1ce26b7c371128d 0xdc44a64d718ca2)))) (q (q (q (w 0x25341be89389ae7 0x26c659c89b09aeb 0x1b0626b80a70d81 0x2c726bbc3771249) (w 0x78448c4d7988c2 0x35f62ec89349af7 0x266a6bfc1ab0575 0x6940c84d818bb6)) (q (w 0x25bc53c89229b07 0x176c3834d8592fa 0x251444889309b0f 0x24d444889489b13) (w 0x205a6c4cd890c96 0x29c01e4d8b8626 0x363e14a89369b1b 0x68a6c8c36d1269))) (q (q (w 0xc8c4234d179a2e 0xc9c12982089b27 0x13a44b042098656 0x138c4b6432b89de) (w 0xaea195c32b12f6 0xdc44a14d958612 0x366639c89429b2f 0x148a6c4cd890d9d)) (q (w 0x25120b1c16b02c6 0x62448f4d9b86e2 0x19446cd4d9d9292 0x24ea6cfc6d31ade) (w 0x13a44a84da186e2 0x35c44a14da398b2 0xce41a4890e9b4b 0xce4530890e9b4f)))))) (q (q (q (q (q (w 0x6e45a14da98d7a 0x29c40a387389687 0x283e5078a709b57 0xb026d6ca3715b9) (w 0x203c48d4daf818e 0x355c26a4db19206 0x1ec6a282ba9aaf 0x15fe045857e9b67)) (q (w 0x25126dac16301c9 0x4a6dbc8f70bbe 0x17d448242118422 0xd245b84db9933e) (w 0x36f61bb89309b77 0x242a6dfc3771269 0x17c447a4d6d9ada 0x370e10781909b83))) (q (q (w 0x1b3a6e2c3771265 0xa243444dc79ad2 0x24cc3d589769b93 0x372e07889328f57) (w 0x24da6e6c483150d 0x2b546df4dcf86ee 0x23ea6e8c6d31b96 0x1b3a6e9c913033e)) (q (w 0x2ae44944d9f9b3e 0x375618482bc9573 0x25426ebc5a51341 0x24126ecc4e309da) (w 0x36fa6edc9590bee 0x17bc4af4ddd8bb2 0x37862fb890a9bbf 0x15cc00a4de392be)))) (q (q (q (w 0x119c3344de58ae2 0x377e6ef89a49bcf 0x250a6f4c5f11215 0x298448e4deb941e) (w 0x37be4468dae9bdb 0x26826f8c3491241 0x238c455886b044e 0x37d629c84b09be7)) (q (w 0x307a29dc53b0a7d 0x29745b8453f8022 0xe5e1cb86d096e3 0x1b4260fca5d1385) (w 0x5d44ea4df79ad2 0xcfc14783249bf3 0x37f63f7882e9bf7 0x37fe4a28651128d))) (q (q (w 0x380627784f1129d 0xc6e415831b16e1 0x165a5b8c0c90201 0x5e2701c47b09f2) (w 0x1b2a098c15b0262 0x9dc688415b8dba 0x28e11980a29a23 0x92a119c4ff1be9)) (q (w 0x9e43d6424b86a2 0xd3403186bc8f5b 0x205437d880b14ba 0x18cc1a586ba80c7) (w 0x38160088c209beb 0x381e04980950741 0x38261c483870a7d 0x1be2688c3791a21))))) (q (q (q (q (w 0x30a43854e0b82a2 0x35fe1a98d7e9c1b 0x12ac25180bd1561 0x2ac631886b88957) (w 0x1be2707c8a1121d 0xa3c48c4e1191b6 0xa3c48a4e139286 0xbec1cd4e15927e)) (q (w 0x543f84e178666 0x38663c182ce8fe3 0xaf270dc28f0e3d 0x2ad209cc1370272) (w 0x1f5c29b4e1d85d6 0xbec48d453780ba 0x387e27789648faf 0x24fa710ca711285))) (q (q (w 0x2a2413f4e2394e2 0x17d46104a89821e 0x22744c64c218022 0xa54193489d9286) (w 0x389e14a87989c4b 0x25bc4be89e11245 0x34ec71389349c53 0x1af419c88e49c57)) (q (w 0xccc48f4e2d8d72 0x38c60d58d949c5f 0x4d611f813500d9 0x241a719c9e512ed) (w 0x38d64cb89351686 0x247271bc4610851 0xdb40e14e399556 0x70e14a83390fc6)))) (q (q (q (w 0x38ee4a785eb11f5 0x25da71ec65112d1 0x640714e3f8ca2 0x38f430f8ada9c83) (w 0x390e4b7893d12d2 0x23f26d2cda51319 0x38643e44e458bee 0x38665aa80d305e6)) (q (w 0x24d4715877d1685 0xb02715c5d9120e 0x205a723c2390476 0x14042584e499b1a) (w 0x192c4d24e4b8a72 0x393e2ec8d9c9c9b 0x2402728c5dd1275 0x177c47b4e538bbe))) (q (q (w 0x395e2f889009cab 0x227272cc33313f9 0x27a415e4e5b8d5a 0x120c37c49e98d26) (w 0x3976193873f02a2 0x2a60548133018d 0xaf415f8d450269 0x2ecc41541338152)) (q (w 0x120c72fc8a1026b 0x398e1728a529cc3 0x1b82732c5dd12a9 0x399e14a87990efa) (w 0x1ab46d281471139 0x39a64c9898b1b4b 0x89a519c5dd1465 0xbe405d8c6198c2))))))) (q (q (q (q (q (q (w 0x89c3bf89ae9cd7 0x39be39f82269cdb 0x25a2738c6e50d3d 0x20a41934e7393ee) (w 0x120c73348299862 0x39de36f869e9ceb 0xdc47354e799cd2 0x282c2828b3c9cf7)) (q (w 0x39f62ee8926967b 0x168c3cc877d13ca 0xc3c3994e7f8906 0x1cce1b88e7f1362) (w 0x2cf4519850505c6 0x19aa519ce691cf2 0x2c34346868b0c72 0x14ec0bc8089010e))) (q (q (w 0x11ec2cf85970276 0xb8c39986398dbe 0x18e459a4733967a 0x2cd67228950961b) (w 0x39e451987331619 0x1ab457a47339cd2 0x120c4f2877d0f32 0x24c44ba836d052a)) (q (w 0x39e459e82e30e66 0x29e448747339cd2 0x23dc3e1830f146e 0xf0c1ec85eb16aa) (w 0x141431c4a3389c6 0x24fc4a28a331276 0x23dc2fb893a9467 0x34e4519892494f3)))) (q (q (q (w 0x39a473c8b3d0e66 0x39a4282874c8e67 0x1a7473c8733061a 0x1a72399ce690dbe) (w 0x39a436f873309f6 0x247a519cb850e67 0x1f8c31489351546 0x120c4d8873f1042)) (q (w 0x39a428286a2961b 0x2c341878e2a967b 0x2cf42d18a330e66 0x1f7e3ef89789467) (w 0x393a519c7331466 0x2c36351830d0616 0x39a428287331466 0xa541778ac29467))) (q (q (w 0xce41478e6a967b 0x1ce43568d689c57 0xce435d881b054e 0x28cc722c9970c52) (w 0x1ccc4704a338e66 0x1ccc51988411466 0x241a420c73311da 0x247c51a8a338bbe)) (q (w 0x239c457886f1c56 0xa541728e6c9cf3 0x17646c88e789cdb 0x13ec3998b61161a) (w 0x1ccc72288411cd2 0x1a92399c73311da 0x220436f85050c72 0x266c734887d1336))))) (q (q (q (q (w 0x282c43e46398e66 0x1ccc31c84fb1336 0x39ec48c46399cd2 0xce443188a311b6) (w 0xdc471547339c26 0x22064e3892e9083 0x94605d82e904a1 0x250a247c48f1589)) (q (w 0x179447c47338e66 0x178c4834ac592b6 0x25922f1cac50bd6 0x34c4b047338e66) (w 0x2c3670d8770958b 0x2e3423e4d918556 0x394c4c5447d8d1a 0x39162f7893a9c57))) (q (q (w 0x2522734c4fd140d 0x2cf44944e799c8a 0x17bc4a84e7b92c2 0x1d263a48a549cff) (w 0xe8a31cc6a90c71 0x17a740c093012a 0x1a5c6d1405f8486 0x22f623d88bc9b47)) (q (w 0x136a6e6c4df1b99 0xa344d744db83ae 0xb3614782cc935f 0x384219dc2a10675) (w 0xf746064e119146 0x3a0e2808608981b 0x39b241bc095106d 0x8c4344e6d86ee)))) (q (q (q (w 0x946146825090d3 0x39aa18dc61d0635 0x12144344e6b8692 0x1c7c3b88a5490d3) (w 0x25b4199828f0906 0x168c31c894b12f6 0x2952742c6391332 0x3a261998e87851e)) (q (w 0x1ffa600cda51801 0x4c3e747ff8026 0x1ffa3e7c011002a 0x1ae23ffc011002a) (w 0x3a2e4f08da5829a 0x1a12600cc011315 0x20a25a2c68b168a 0x10d44158a5d0f0e))) (q (q (w 0x283c1b88a511142 0x233c42b896f0666 0xa143424829851e 0x1b7c23d87229d1b) (w 0x1c3c0c086f08e47 0x126c6188325055e 0x29743c38489090e 0x20b441587750e7e)) (q (w 0xccc29885331142 0x226c4be8a0f06e2 0x20a473088d310b6 0x3a142ae828f0a16) (w 0xc3472a44878d52 0x270c410873f1362 0x1b7c39186190d4a 0x34fc282894d0542)))))) (q (q (q (q (q (w 0x108c1dc83ae8913 0xfdc4dd87b30dda 0x4443698b6306f6 0xa441498a37105a) (w 0x337c60687c300ee 0x24ec1ec84df1b9a 0x213c447894d0912 0x142c3548247118e)) (q (w 0x24fc69c8c51127a 0x15c42b9855d090e 0x31aa1d7ce851802 0x1aa44cd43b98786) (w 0x25d473089448847 0x3a142ae83af12ce 0x1c4c3af8220875f 0x29743c38c311bf6))) (q (q (w 0x1b4c29885331056 0x91c6cd8a0f14a2 0x219c46f87071336 0x157428588290b46) (w 0x1aa434885710ae6 0x8842d189448443 0x8867428c01075e 0x26642ae85a31cbd)) (q (w 0x252c4b6897b0906 0x24ba123c2211d0a 0x34cc4b984830782 0x7a458b43af8aba) (w 0x62c52e81db0fc6 0x13742638beb0f86 0x25cc24180c90d46 0x264c53a8c930616)))) (q (q (q (w 0x5ac384845b08ce 0x157448c83af14ea 0x18e4354857f1696 0x1e6457589e883b7) (w 0x2cf21d7ca3714ba 0x27ba1e0cae315ee 0x250c123896503b6 0x76e4c585a31316)) (q (w 0x2642123c2951755 0x1dc6e641db83b6 0x383c391882d1222 0x29442ec8619123e) (w 0x2e9c48d855d180e 0x18e448985730ae2 0x1c8c71d445b922a 0x1b7c32f86191d1a))) (q (q (w 0x25bc7218b6114a2 0x15cc2b887ff0aba 0x249a243c6a90c72 0x29446e686190e46) (w 0x20b441f893900ee 0xdc424186d3048e 0x15cc2ae86df14fa 0x121e24386390ae2)) (q (w 0x297419c86ad1a8d 0x121c43e88a11056 0x121e2d186390aba 0x294430f86ad12ed) (w 0x18e42ae848712fa 0x265222dc45b0d52 0x1574528861f0d5a 0x108e22d84230c72))))) (q (q (q (q (w 0x11ec352849307f1 0x34fc72886df0a0a 0x243c31c8571128a 0x168c12344238846) (w 0x121e0a386e888b7 0xa341bb82e51cdd 0x14e24180528913 0x2b4a32fce57131d)) (q (w 0x37a44d247b38dca 0x20a647089568fff 0x265a470c2990de1 0x187c58449e99466) (w 0xa6414b89ec9467 0x27b63dd873f0946 0x76a575c7bb13c1 0x1dea0edc6970d62))) (q (q (w 0xb9455a477b8176 0x24d42f78926956b 0xb9417688f295ef 0x23161c388c4962f) (w 0x255a5b2c30d16c9 0x178c4cb89030bf6 0x2eae30a8a788bc7 0x284e509863514e9)) (q (w 0x1b940ed8b651191 0x393c4c54b658d52 0x2d9446484fd152a 0x1ac40ed86a90dca) (w 0x279e4f3898e96cb 0x259448c833314a9 0x20b43ba8beb9286 0x28d44d88d891803)))) (q (q (q (w 0x15740ed88c909fa 0x301e5b286b10c72 0x1202606ce351291 0x104e20a84130876) (w 0x20b43bf89dd1819 0x1ac431c855d1b12 0x39aa240cc0716ca 0x24641bb89dd851a)) (q (w 0x228c46d8993125e 0x27f25b2c96510c6 0x1b645a44c078692 0x31460708708981b) (w 0x257a66fc61f1239 0x9941444d898bee 0x264a6e6c68d0d06 0x303459f47338e66))) (q (q (w 0x1ccc24081db0db2 0x1aa45b244818d62 0x133c35144818902 0x15ec2bc830b1426) (w 0x12040ed86b10c72 0x1cce2ee899a8af3 0x13f459fce651315 0x76e24081db146a)) (q (w 0x250c4978b431201 0x262c44c882d0efe 0x18e42ae857903b6 0x72c0fd41db8d62) (w 0x6c44544481850a 0x22ac47189d48363 0x38f44b3457990d6 0x2d0e17482c693ab))))))))) (q (q (q (q (q (q (q (q (w 0x2d9614682e50f71 0xe72606cd7d1261 0x37746de4d7d8296 0x936146824c9b7b) (w 0x24c2284c7710a11 0x9040d74ddd9cfa 0x38ee11d868c9c6b 0x1aea71ec61f1b89)) (q (w 0x108a721c6d3028e 0x76c34b86b10442 0x108e22a86e08443 0x115641680771a01) (w 0x28d2727c4250889 0x16ac3074e5f8a0a 0x15bc35886389cc3 0x2312110c1db0442))) (q (q (w 0x17743834639861a 0x174423285d29ccb 0x2f2e2308bca9cdf 0x39f62e987cb0b9d) (w 0x25a2742c30d16b9 0x7342e94e8d8c92 0x173c13686689d1f 0x9a42e8426d8ba6)) (q (w 0x29fc48f426984ce 0x3a4602085d294ff 0x37f43684e93807e 0x186c2d28dfd8c1a) (w 0x9bc3344e958c92 0x18d44f885d09d2f 0x1a41b446359cfa 0x256c324895886d3)))) (q (q (q (w 0x1714152873e9d33 0x7bc35142a58fce 0x258274dc505082a 0xfcc5604ab99572) (w 0x3a36746896a9d3b 0x173a74fc75112f1 0x1a72750c46308ce 0x17422c4c5890b1a)) (q (w 0x24e2751c26504c2 0x2c7c3674ea586ee 0x3a9e0e98012963f 0x173a754c77f1569) (w 0xc6440b4eab87de 0x174c4f88b5c8633 0x27c60e7830d0ba2 0x3ab65e583b51cf9))) (q (q (w 0x24ec4a485fb11ed 0x25dc58589589d5f 0x2a8c4924b0b8c92 0x3a6a758c90f127a) (w 0x3a6e73783e908e2 0x73c186881d16b9 0x347627d8d1c9d67 0x211275ac3f51cf9)) (q (w 0xd2415446678cce 0x178e18685e29d6f 0x34826d8cdb11289 0x2462165c2cb151e) (w 0x26c441087751d6e 0x3ade2818a34951f 0x2d9e19c8b670ef9 0x25cc4978943167a))))) (q (q (q (q (w 0x1f162ec87c49d73 0x1c2a028cc5300a1 0xd245b24c53891e 0x3af60e78d089d77) (w 0x146146834900a1 0x269a75fc3b50b9d 0x250a760c99f0c3e 0x2d044974d7b9af6)) (q (w 0x3b1637489469d87 0x255a763c5f312b1 0x3b262ed89578be6 0xc9a765c5dd12b9) (w 0x123c3cc4ecd8d26 0x10460238410891f 0xb3202fc05f1979 0x6940fa4cbd85f2))) (q (q (w 0x1f5a767c283038a 0x1a123ebc6990bb6 0x2a9c4b94ed18506 0x17cc4ad4aa792ca) (w 0x3b0e76189429da7 0x24ea75cceb91325 0x16946654ed58be6 0x25a4670896e9daf)) (q (w 0xbec6694ce192da 0x3b663f1893c99a7 0x381276dc5db1315 0x28e2702cba7147a) (w 0xcd44e94a398b4a 0x263430f81c2866b 0x257276ec993125e 0x3b744a14edf8bde)))) (q (q (q (w 0x3b861e1895c9dbb 0x268a76fc5ed1dbd 0x2422769cedf1da6 0x39ba76fc5f10bda) (w 0x2e4444d4ee38392 0x7625c8c039006a 0xff473d4ee5831e 0x258449e8929158a)) (q (w 0x39ee2d28ca087fb 0x24bc4c68295167a 0x13843f94ee792e6 0xce44874ee99702) (w 0x3bb62f889049dd7 0x1f72671c62d19c5 0x1f7600a80110026 0x3bbe31286270e1d))) (q (q (w 0x243a778c5db1261 0xa5476a4ef3849a 0x1c243088e049deb 0x3b86770896c9c0b) (w 0x21223a7c6490e9d 0xb344904ef78dba 0x7844864ef99296 0x1dfc1134efb924a)) (q (w 0xbe41bb86e11dfb 0x22640a38da89dff 0x2d740e7881c9e03 0x3c1650d85989e07) (w 0x3c1e242848312e1 0x37e2572cae51491 0x37e61cd839d04ea 0x24fa784cbcb0851)))))) (q (q (q (q (q (w 0x298a785c92b0386 0xd246304f0d8192 0x16c62d8879898c3 0x3c3e4e883470e15) (w 0x264a788c4ed12a9 0x13b42534f13919a 0x7bc6954f158176 0x27642be8b1308ce)) (q (w 0xc7455680a701ba 0x1b6450849d99072 0x642a883ce9e2f 0x3c6664880e3096a) (w 0xe4e27b839313fd 0x246449783771569 0x1b4278ec77f1e37 0x277a78fc7391aee))) (q (q (w 0x3c8650886db1e2e 0x2a461998a911019 0x1ac0628017035d 0x2e2c1e74f2380d2) (w 0x3c625c5c1eb1e46 0x3c6626b84d302d6 0x20b43bf8acd125d 0x1aac35389b11ba2)) (q (w 0x21c14581f70366 0x3140c6855d0afa 0xfcc1e7806900d6 0x1aa45c58f190762) (w 0x28d478b8491166e 0x3c844ec804905c6 0x13dc351830d0db6 0x2f64682418d9422)))) (q (q (q (w 0xa9c3c9877f1132 0x1b0c0c649d98f1e 0xd24155418d9422 0x264c5c5c9b11232) (w 0x341644c882d0eea 0x3c5e155828d125d 0x246478b83491325 0x13dc35182e3015e)) (q (w 0x3c44974f17831a 0x3c5c3b882a71e43 0xec403483ce9e2f 0x27fc0538d25018a) (w 0x13dc78b855d199e 0x38c0b584d29e2f 0xf3c00c83b1169e 0x3c5c25a84b7087e))) (q (q (w 0x14947804b4f89ee 0x13dc68280af096a 0x3c5e78e88209a0b 0x2bc78d8a571715) (w 0x3c5c6d48525166e 0x34142ae89ff0192 0xddc754882c94af 0xa345484b8b81e2)) (q (w 0x2444166893a9523 0x17140ef82ce9a0b 0x187c2d287e70efe 0x1974368898d105a) (w 0x187c75c41df8c8e 0x264c35686b1131a 0x3c478bcb931d73 0x6cc167877f105a))))) (q (q (q (q (w 0x25cc06983770ba2 0x14c46fc4f1d925e 0x1ac44a18e210672 0x3c45398b591726) (w 0x1e4c410882d0f5a 0x218c699896503c6 0x34c1bb88db1146 0xb8c78e4f2592e6)) (q (w 0x1b7c67286a314ca 0xa644e74f1d8d3a 0x1ba409684310752 0x37f40da89e51bea) (w 0x16943bf8a5d072e 0x2634416882b0c3e 0x191c32e81df0da2 0x228c43182e31e3a))) (q (q (w 0xddc51a890111b6 0x24bc351897301a6 0x1b7c672899314ca 0x13ec26a41df8d3a) (w 0xd5419744318aee 0x20467518810939f 0x24ec49f8d3916a9 0x3c763bf80771682)) (q (w 0x24fc47b8d391c31 0x3c2c4be4e199276 0x2d7e7838b5e9e17 0x8f2793cf1d1041) (w 0xddc4964f298cc2 0x14a42868e729e57 0x25441e18d2c8a1b 0x3cac2b0850d12c2)))) (q (q (q (w 0x1fbc15386d10d9e 0x2084411881b0f76 0xd9c3588de30d76 0x32946d783310486) (w 0x249a286c619002e 0x2d0447ac8f50bee 0xdc436b882d0efe 0x5dc2ce855d14f2)) (q (w 0x1434355819d0a9e 0x2b4c53e8a0d0cf2 0x1a74280850509ba 0x191c36f869f05c6) (w 0x31c09f86ca8a1b 0x11e46e6413f856a 0x19e61ae800b0a9f 0x153a09fc13f0582))) (q (q (w 0x39ce1608d5b06a6 0xe5a5edcbdb11fd 0x15844be89610a52 0x1a4c7838ab89e5b) (w 0x24a456282ce9573 0x3cc61e1895e9e5f 0x3cbc799ccd5094e 0x20b43dd877f1572)) (q (w 0x2ae65ed8f2d0dae 0xb3c796c86d12e1 0x129479888ad0a52 0x260a79acf07094e) (w 0x3cba79bc9890c3e 0x20b43dd877f1e6a 0x273c1b58ab90da2 0x39cc05780a9018e))))))) (q (q (q (q (q (q (w 0xb8c28284dd0d66 0x5c09f8a0d14fa 0x1a742808ad30d3e 0x4dc0b749cf8dbe) (w 0xb3a054c0a9018e 0x24e2063cb8f1aba 0x164c0b74ab9915a 0x3c7a2c9c5730a46)) (q (w 0x2ae4063877f105a 0x3b16762894c9ce7 0x1df452e87871c4a 0x2b6c4924e25818e) (w 0x38967398e251272 0x38946bbc3711aed 0x35147848593020a 0xe2c05482c10662))) (q (q (w 0x4fc4e785730d62 0x1f2c0d9818f0a1a 0x173c2e986470cc2 0x29f4506801701ce) (w 0xb8c34e850115a6 0x2a65f086df0d3e 0x29743c38b5b1d89 0x4fc4158f1e827f)) (q (w 0x2d7c7838960827f 0x216451186d08a1b 0x24a44b08ac512c6 0x29f40548cc28f97) (w 0x3ca2054c6df15a6 0x273e1fa8ce90116 0x283434e85051986 0x100436f8a7d15a6)))) (q (q (q (w 0x2b4c50689cf0152 0x2a636f869d0a0a 0x24a449e8339027d 0x4fc47a440192de) (w 0xce473a897c939f 0x2d3449c4b5f94f2 0x10044e78b5f169b 0x2d7e19c8a788803)) (q (w 0x4142008dd7139e 0x3712200c38b02de 0x169471949cf8b4a 0x273c368882d0efe) (w 0x169449949cf8d22 0x2d5447e49cf939e 0x34b43db85f70006 0x15845194b558786))) (q (q (w 0x14a45aa895112b2 0xddc3e54a3397b6 0x137447a8a330f97 0x10043588de30a1a) (w 0x163c2ca80150d96 0x191c331865d0b12 0x391c12086850d1a 0x141415982b7035a)) (q (w 0x39c34f869d0a02 0xfbc1e98a0d0032 0x29f4569801b1986 0x171215bc0a90dbe) (w 0x235c47f8f37003a 0x34b42998529113e 0x1d7451b8ced0222 0x20ac224401d8786))))) (q (q (q (q (w 0x187c1cb401d803a 0x254c4ac83770a52 0x14346f187cb003a 0x90c6d7401d89ba) (w 0x10f43428645194a 0x191c2e881d91d46 0xe9400c88f5003a 0x1404054801b056e)) (q (w 0x29f4569869d0a0a 0x1aea00ec6df141a 0x37bc5af88f51e4e 0x10f43428619194a) (w 0x17440d981d91d46 0x378c00e89cf0c8e 0x6434f82e30a0a 0x2a400d8cc307a6))) (q (q (w 0x1a7428082b715a6 0x7650686df14fa 0xce434286190d75 0x3c7470c8ea31042) (w 0xf4c2e881b303b2 0x4fa121cd771986 0x542c9810516be 0xb8c12186470cc6)) (q (w 0xed400c80e70d3e 0x14146f1838b07de 0x330c00e86b1141a 0x29f456980a90036) (w 0x23d436f869d0a02 0x1a742828ad314fa 0x20843f1401d8dbe 0x35dc6f18f1d1c32)))) (q (q (q (w 0x24942b08a5081cf 0x378c073892b125a 0x1a1430c86ad0d5e 0x17440d981d91d46) (w 0x1404282801d0cba 0xf4c34f82e30d3a 0x2b4c054801b1986 0x7650686df14fa)) (q (w 0x1f243c180c711e9 0x4fe2b08c4a81cf 0x191c2e881b301cd 0x4fc03b882d0dae) (w 0x2cd466183d30ac2 0x35dc28683fd17b6 0xf4c00e86ab0d52 0xb8c054801b1986))) (q (q (w 0x1a7c26e85050a02 0x283453e8ad30d3a 0x120c4b2401d8dbe 0x197479240a992e6) (w 0x264c4a18ee710f2 0x740548901125e 0x24bc1e0894281cf 0x1aa45c98973027f)) (q (w 0x740548d3301ce 0x1dc4168d0e81cf 0x24bc4bf837715c6 0x1ac42868b9312e6) (w 0x39e00e8d3301ce 0x76654086af1319 0x3c4425142439c42 0x2a1415bc965137e)))))) (q (q (q (q (q (w 0x1eec15386d10c8e 0x121412188211036 0x264c4b28f1312fe 0xe9600e892f06ee) (w 0x1dfc67a8b771c21 0x283c6d5882108ae 0x24bc14a82ef0486 0x10062fb895487fb)) (q (w 0x1dfc76181b31412 0x37e221ec92f05de 0x1eb444c8a7302a2 0x1e243c9882d064e) (w 0xce41fe8531087a 0x142c3588943052a 0x264c1778377074a 0x236c480892f12ca))) (q (q (w 0x39c25e88631146 0x309448043a5803a 0xe9467284bd003a 0x3b9c4a140e781ce) (w 0x12e469e80fc87fb 0x18f40ce863b0186 0x12e207ec6d90d96 0x1b1c0058dcd0876)) (q (w 0x140c07e835d056a 0x3f65598ce50db2 0x10ec23e8ea30511 0x149425c443d9b9a) (w 0x391c23e444981ce 0x330a21ec43d00d6 0x10f40cb801b0762 0x7434f82b50892)))) (q (q (q (w 0x390a21ec0e70a06 0x30cc5a8444986ee 0x3ae4069897f10b2 0x164e497897310f2) (w 0x1a6c15f80af0a06 0x3f426e84f7087a 0x165600e852501ce 0x1ec322c01b0701)) (q (w 0x165415c823f102e 0x140c27b843d0d36 0x2af466142b981ce 0x1ec0c582390482) (w 0x2bc2c9407b8702 0x330c1d884b90317 0x149407e807b0036 0x13dc28184dd003a))) (q (q (w 0x2dac370407b81ce 0x13740c582c0887b 0xae403d850309ee 0x7429280e701fa) (w 0x30441c840080f7 0x7448081df166e 0x62e358898281fb 0x1494073807b01f9)) (q (w 0xb3c07786d080f7 0x1f2403b8783105a 0x3f606982ef06ee 0x34c42c8eb912fd) (w 0x25cc07e892f12e6 0x7451a84dd125e 0x3f603d830f1566 0x1ec1878ab31325))))) (q (q (q (q (w 0x382c76e42b9803a 0x115c10188a311b6 0x208c3f789f70c26 0x263444e85a50c3e) (w 0x4cc29186ad0832 0x142c25e85250aba 0x164e78986b11286 0x396c40d82a71121)) (q (w 0x1ac44a182b90b26 0x3f427b8f13125e 0x1ec1878a351566 0x64444407b803a) (w 0x324c53a81d51c92 0x3f6185857f1696 0x29e40b80a70631 0x3a9c0ea81691925))) (q (q (w 0x36ca053c30b014e 0xc6400c8f0900d6 0x2f2c05382dd03aa 0x4cc78185230d5a) (w 0xc2c5598f130d62 0x29e00e852500f6 0x133c2bd84db05b9 0x299478180a701fa)) (q (w 0xc2c5598f130d62 0x1ea053c01d00f6 0x3aac01f40fd9d66 0x284c16e866103aa) (w 0x206453284f701ca 0x1ec18580a701fa 0x24041808b508573 0x1b3c5b484ca8633)))) (q (q (q (w 0xc6439582a70006 0x7540648817015e 0x13741858c9314ea 0x8d415d431994ca) (w 0xed430b80a30426 0x1acc5f0865d08a6 0x75401f88170186 0x25cc18c881d0712)) (q (w 0x28a4559801d1726 0x206415c8a6509ee 0x1ec18580a701fa 0x36d46a08a748147) (w 0x26344fb8992846b 0xc666cc882b0fd6 0x173c0ea83b5007d 0x191c18c403f8ba2))) (q (q (w 0x1ab411a8419007e 0x206415c80a30d62 0x2acc05384f701fa 0x149403d8a650616) (w 0x2cf44a1407b803a 0x100448040a3925e 0x28a407ec01d014f 0x19740f142359d66)) (q (w 0x3c430f882d131a 0x34c1778f171612 0x24bc4c9897306ee 0x1ec00e84f7046a) (w 0x8d635184dd1566 0x2594054845501e1 0x207416c42b9897a 0x1ec0ec431983aa)))))))) (q (q (q (q (q (q (q (w 0x29a440b41d9803a 0x2a9c5f780af0192 0x76441087bb00ee 0x259450789430632) (w 0x7415c8993125e 0x8d435184dd00f6 0xada0ecc4bd1566 0x26342428a81029a)) (q (w 0x1ec35886af12fe 0x37ac15cc01d046a 0x1ec00e8993143e 0x25940ec8ab30d46) (w 0x25920ecc235003a 0x2e4c27e89930572 0x2acc351801d0d62 0xada15cc1d9046a))) (q (q (w 0x2e4c4bf84fd090a 0x95472e431992ca 0x1a4c39c8a73064a 0x228c27e82b70d1e) (w 0x1eec1b8896511b6 0x205c00b803e856f 0x8fc0a08f030a46 0x28c15f8133057a)) (q (w 0x2a9c05787390c8e 0xc6428582b712e6 0x1eec3bf82a7144a 0x250c410881b0672) (w 0x157426e89931c42 0x50619b8334807f 0x8d40ec82b9007d 0x1ec00e86a31566)))) (q (q (q (w 0xfc18780fc807f 0x206c2ae86fc81fb 0x24bc0ef8243155a 0x3f4281807b003a) (w 0xc3c18586b5074a 0x19c2ab40fd807e 0x77e2808c7e83b3 0xa5c16781b71a2d)) (q (w 0x1c2c6478373051a 0x8d62328414836f 0x165c2cf813b02f1 0xfe40448b130277) (w 0xade64f8af28487 0x39e01f830b01cd 0x129215cc8690d9d 0x5ac26b43198172))) (q (q (w 0x39f219acea11cfa 0x18121b9c4d102d6 0x2a5a1d2c19d0186 0x2b9467543f989f2) (w 0x10663728a108803 0x1ff222ac30f007d 0x1c0418182fb1c0a 0x5400980110d32)) (q (w 0x4c00a8e90899f 0x3994268c0110c22 0x105423d87f089b7 0x5400880410076) (w 0x136c3e784dd0026 0x4c00a801119b6 0x31822bfc4d10e0e 0x164e1bb82e5051a))))) (q (q (q (q (w 0x32722cac6a70fb9 0x1b7c516459f8a0a 0x1cae1468efe8dfb 0x136c3e7859f0fe1) (w 0x5400880410076 0x3a4c65a403b8026 0x5400880130076 0x21642b088308077)) (q (w 0x1b445e48b7489b7 0x1eb63b084c68ebb 0x14fc2bf8a2f099d 0xb843fe44cf8076) (w 0x2b1a3e5c36b06ee 0x1f3e01d853f0afe 0x1ff43e78a631b0d 0x1c2400a80130022))) (q (q (w 0x1ff23e7c03b0a7e 0x8c40fb47f1943a 0x14fc2bf86988ffb 0x14fc3e782f10076) (w 0x1fe42ea47cf8076 0x5400880410c22 0x1f3c40482a70026 0x1c1c54185948083)) (q (w 0xa9c1bb84d10b2b 0x1652268c7cf1012 0x1f3c40482a70082 0x4c30880110fe2) (w 0x13462688709002a 0x1f2a2cac175013d 0x4c00887090c22 0x10438347f1802a)))) (q (q (q (w 0x202415387f11506 0x89c5d347f18f9e 0x184416f82e30612 0x1e3412f80310e12) (w 0x2a3400a80130022 0xb7e26887fb0f9e 0xa6414b83db0991 0x27244f280d30d26)) (q (w 0x1abc3ee43db8006 0xf6c37c47dd8fe2 0x1ebc14a837f070a 0xb7c41f82f10fba) (w 0x443c6825f0062 0x29742bf80150026 0x205437d89c91016 0x20241538a730da6))) (q (q (w 0x10438386590f9e 0x14fc26887fb099e 0xbec11340418076 0x104702839085bf) (w 0x13443fd82df03ba 0xec29f87cf151a 0x44018825f0f1a 0x1082018c0150026)) (q (w 0x158443284c5075a 0x1f2c01840418916 0x4c00887090c22 0x13fc64e4011802a) (w 0x14fc0088c208027 0x338c4e940118076 0x14c431286b8802b 0x97e58984128063)))))) (q (q (q (q (q (w 0xdfe27b83eb155a 0xaf21d6c30b1451 0x17bc4a943db8616 0x133e54f89148827) (w 0x1a32268c80f11fd 0x19bc1d1453f850e 0x241418689328aff 0x1c1e27486988c23)) (q (w 0x2d346bb8aaf1e3d 0x1b3c12d86d28e13 0xdc04d888a84b7 0xe9c253478d806a) (w 0x343a1d3c6ed17f6 0x216206cc56101b2 0x23c23d7cd0f1446 0x204411e47cb890a))) (q (q (w 0x4e609c81788f9f 0x30b23eec0191a49 0xa9c4e488910986 0x174c0d982c68fe3) (w 0x1fee54283eb0c8e 0xf3440bc0c300d9 0x224240cc4b1096a 0x13a458a4831947e)) (q (w 0x251459e89309073 0xa846008898907f 0x1eaa434cb931672 0xaac353877118ee) (w 0xbe405d83331272 0x212c49489251cd6 0x35dc59c888b1186 0x163c34147ab8a1a)))) (q (q (q (w 0x26c43f8871e9113 0x26223f8c90d121e 0x198400848918ac2 0x73c63746638cc6) (w 0x84e1098c6e91e3 0x185a47ac1b318dd 0x2d02109c6af0426 0x10dc10949bf96ce)) (q (w 0x197403586370d0e 0x18de2138be08427 0x20e04280830021 0xa9c687886d0991) (w 0x20404140858006 0x20e2f689848103 0x268a06cc48b01b1 0x17b44a549cf8c92))) (q (q (w 0x174473786689427 0x25ec26d8986943b 0x28ce0e48190944b 0x38044b684ed12b9) (w 0x2a0619583eb14eb 0x134a54bcea11cf9 0x2a041958335866a 0x387c4c84a8189ba)) (q (w 0x2ace277896a955f 0x379c334846509a5 0x152c25a44659152 0x5742cc4ac78186) (w 0x2bce2bb84d515cb 0x368c4bd84e712b9 0x135c1b984d29627 0x2cd62698575162b))))) (q (q (q (q (w 0x13a44bc4b3987e2 0x269c6d5894a9697 0x103e1e4840e96a3 0x1ff46c14b5587ca) (w 0x16b45e941a5834a 0x1ab421386168b5b 0x2e40598c5a884f 0x13b466a84a30222)) (q (w 0x53466a40b3890a 0x259a3fecbc70223 0x2fc0404b5f8bbe 0x6cc2e8898a817f) (w 0x1b4440086470c96 0x2dae1bb82a71392 0x25cc4f089e31a01 0x22c1c749e39232))) (q (q (w 0xd244dc4b778112 0x2f4e0b68010974f 0x2f6e40d82a70dad 0x2e3a56bcad70da1) (w 0x274a5c7c2951942 0x24b21ddc6ed0776 0x2c225f7c86d0f7a 0x245448985610a52)) (q (w 0x1eba5fdc917121a 0x25e4600c0d309c6 0x6dc2e24c21926a 0xa644e98cad1376) (w 0x338c6fa8691052e 0x279401487d304ee 0x1f9c3bf807714ba 0x18a4271882d1056)))) (q (q (q (w 0x9dc00a402985de 0x563c98821165a 0x1a8c0dbc5050dc9 0xb82612c30d0d3e) (w 0x32b2619c15f02ba 0x3c1588293068e 0x3c0a1a3c345055a 0x5ac0084c5b8612)) (q (w 0x2c742914c8f88c6 0x158436b4c938962 0x1b2c23c800a993b 0x327e36e84bb1b9a) (w 0x2b8a12fc25f09a5 0xbce06982f30c0e 0x22820adc54902b5 0x3c3c15846078ac2))) (q (q (w 0x2412571c00f068a 0x119c58a4ca18c3e 0x329627e83eb1892 0x243465ac5610781) (w 0x330e48b890f122a 0x2602063c0c7125d 0x354a66dc9750ac2 0x36c01e4ce586fa)) (q (w 0x26042ee8952807b 0x14344348cc281b7 0x2494779893c90d3 0x2b6056808099d3) (w 0x250267acd0f1229 0x32cc4794d0186e2 0x23ca659c8fb11fa 0x3a2268bc8f7051e))))))) (q (q (q (q (q (q (w 0x21c3354b0d961a 0x18544a14d3d8112 0x13745a488689a83 0x350463d869d09fa) (w 0x1b6463d86ab0d52 0x21a418583fc90d3 0x1aa427e8c7b0a1a 0x1a7434f86a70d56)) (q (w 0x2b4c3a643fd8db2 0x1a742838869803a 0x32ca6a0c3fd0db2 0x17dc4798d170666) (w 0xb8c1fe8d4114f2 0x32ce35586d90d3e 0x24444a785a51619 0x29e43538ddb1966))) (q (q (w 0xff4354850d1a82 0x39ec5614b0d8d56 0x32ce4c1892d1282 0x32cc2b0870d0f55) (w 0x1c7c4eb470d8a1a 0x24fc5f880bb0666 0x26c4661870d12c2 0x1a9c3558b0d1692)) (q (w 0x1a7426e869f05c6 0x3504354850d0db2 0x1c7c3b88bea8e1b 0x1eac2d2898c8f57) (w 0x121448947ab9362 0x12144bf49d7922e 0x29c5a487ab12ca 0xff435386ab0d52)))) (q (q (q (w 0x1b6434e870d09f6 0x2b4c073874c814f 0x29e36c83fd014e 0x140428186ab1755) (w 0xff636c869d014e 0x25fc4b9848b027d 0x1a7c35583fd0616 0x13dc2808b9309ba)) (q (w 0x1aa436c869d014e 0xff62d28a9e827f 0x1dfc78d8e3310da 0x35dc44c89b1105a) (w 0x24b2386cb9312e6 0x25cc386893307fa 0x2d2456989b11aee 0x29c27b8501027e))) (q (q (w 0x1a9c34f869d05c6 0x29e36c86a90d56 0x3c640b58c91096d 0x2e3a09fc4d309ae) (w 0xf0c78a436d86da 0x1b6620e8be887fb 0x13ec00e83110d49 0x2242ac470d8dbe)) (q (w 0x28222accde70cd2 0x17944c747ab8392 0xd2405d8b648bcb 0xbe418088f290db) (w 0x23340888a60961b 0x2d960698b8a8223 0x19a471b80871d59 0x3afc784446188c2))))) (q (q (q (q (w 0x34ec733446188c2 0x2eae4a48979126a 0x25e25f4c79d1319 0x122659c9510bde) (w 0x22044a14cc38a0a 0x220640d82a717fa 0x345e6a189930d76 0x88469dc4550f65)) (q (w 0xfd41364d418d52 0x13ec09985231796 0x35042c585050b22 0x115435886a90032) (w 0xc3c1108a3515a6 0x109621284609a83 0x20421281330a45 0x14142c8804915a2))) (q (q (w 0x115435886a90b16 0xc3c1108a3515a6 0x88422a8ad30dca 0x24fa099cd410d52) (w 0x359c3f184619d62 0x20b4415877f14ba 0x3941c68d770da2 0x7242e886470d62)) (q (w 0x7ea2c5c2210102 0x1f9402480e3061a 0x7242c584fb1412 0x250a2c5c2210102) (w 0xe3468b89930672 0x162c4f383eb01ca 0x19a41328e97010e 0x3b8c0e489b50ba2)))) (q (q (q (w 0x350c09986b10102 0x2462072c2210d52 0x264c2c5c943067e 0x16462e981cf1a2e) (w 0x377c518858b1a2d 0x1ac42c883e50a0e 0x1aa407282210266 0x174c0e785588a0f)) (q (w 0x6c6918c411d1e 0x22404386688ab3 0x162e11089f114ee 0x359c6a389c31dd5) (w 0x20b4415877f14ba 0x350c3238d771e3e 0x162c35881330d52 0x164611080e50ab2))) (q (q (w 0x3ac456b8d291805 0x14ec29181051e16 0x7b41b18d77048a 0x41635886a903d6) (w 0x270c1a482f91649 0x300c4d8819306c7 0xbe412b8b748a77 0x7f41398d771386)) (q (w 0x4140248c030a76 0xf940e68de5042e 0x16442e886b10b9e 0x1564283801b0b16) (w 0x18fc11080e5084a 0x41609986a91a86 0x4146bb8ad708c1 0x162c3548d430266)))))) (q (q (w 0x1ac407282210ab2 0x248c3248b4281cb 0x26844d289391aea 0x4cc4d886a901ca) (w 0x162c2c885d10366 0x279a072c6b10442 0x41635486e514b2 0x14946ef8d77072d)) (q (w 0x1ac03384291aae 0x9c40fb8647035e 0x440e682691d46 0x347402480dd0716) (w 0x15bc4e087e51d3a 0x884358810509f6 0x5c3548d430266 0x6ec0e50032)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,188421),(1,3383639),(4,30830375736082308503060484),(5,139101912670389),(6,84628054391824972708577300),(7,1387139475112747028),(8,13825851550),(9,8892344070555641102472),(10,8519585092187681096911793265180676),(14,1121528813870391477),(15,4612100382032457539620),(16,153937533927429),(20,4270762865479185021407868082069757095946797060),(21,8892344063958369992840),(22,210470662604424519479910858758),(23,1720437187243892823),(24,1711436585058869325),(29,136903023509662),(30,873798943896756375),(31,1121528813870055605),(32,2121229773485746703715341066520488841001265275509460303878),(34,139104932864201),(35,1376393),(36,1638537),(40,37782916774039038707802132),(41,28413151358217949832331284),(42,819721658540924933),(46,15089778950057228369924),(47,1067474619869798548),(48,1396163717401862197),(49,1697925783156621341),(50,230905831325749),(54,13691617436),(59,3449175),(60,14942214005766452543494),(61,1121528813870030941),(62,15532721510050549112852),(63,11216124833512066236456),(64,13020446866),(65,131956026056794),(66,1022604365621904311788442796094),(70,16107577515),(71,107214464581781),(75,1513254010252525640),(76,2292105426830165765949484571869188),(77,11437233557519181594646),(78,11437526295343385591830),(79,792373507637275007030577659936),(81,1396239042270904407),(83,16980582641),(84,123159665344595),(85,102265051635863),(86,873787398487720084),(89,462804790066117463936174295928408339693572),(95,959373384130732181),(98,98966516703378),(99,767590532098878422809338904614),(108,409875950441381950),(109,126458468565082),(110,75264487762128770468315305),(113,100066162565266),(115,9187564043225374564520),(119,15503056935),(120,25636356151),(126,1121528813870030973),(129,210014103625815),(133,15121510078609214046209153087049875460),(136,4543799557152783136233764260585492),(141,549711876443434445575661502622),(148,841895944026646574139248672797),(151,15975294745731460735002),(152,1319067),(153,9187532511430913204393),(154,1724932538856071221),(156,101167217778846),(157,9445746397715736690846),(159,76472528052456169122873526),(160,14499483149046451929092),(163,3137917),(165,25635856415),(166,3121493),(172,170427993727014),(173,9335137998564702724284),(177,990912328102043799),(188,10805821596),(189,15033704604),(191,11363464596172608692259),(193,1342104577746755623),(196,131952670105653),(197,128655410675802),(198,1139547609352544425),(203,130305551278274),(206,139104396091548),(209,10773132750418941878306),(210,779215655409049736),(214,94569275629730),(215,98967590576290),(216,8818354411384903893155),(218,170427993628707),(219,9482761497898112458953),(223,15503507567),(224,10847144907794660253730),(225,563009331009085466),(233,132506654728355),(236,9298167940976811278509),(237,1121522766086627540),(239,1121520016971964564),(240,1711436585125765173),(241,8539483772414766191041708695150614),(249,12416589961),(260,6369414459848786694579663816376346),(264,7600900822769125843102),(265,1085496718316380336),(270,1342130966160039973),(272,136904634491092),(273,1441185969377484837),(274,11806479219253901189161),(275,1039907414219230883934222991364),(276,1441211808303480877),(278,7748157799204035661956604951134214),(279,130870204740245898366631972),(281,1013430326977437892),(282,8818516559115780169864),(286,9445818464105330491560),(289,633894821650750270276411924616),(291,441404446032224311),(293,1711436583582212125),(294,1387155418501275701),(296,3210116308882675916853),(301,25636356143),(302,128452426897000134244384806),(303,72543814291118502864011400),(308,15503581355),(310,1080992568933204166),(315,208915598581789),(319,11216124826914795126824),(324,97318457409704),(325,131953275027628),(335,115465033769530252841336863),(338,127243427452557489923858453),(339,3383679),(347,4612172439626495483952),(348,69293757393517870850405782687915835398),(355,4058562950183015301158),(356,115463853794963155640057911),(357,309503750237832158852378001430),(358,4612172439626495467540),(360,1396148323769171990),(367,1039907416395973706229714305028),(377,28413003779759010004525097),(378,98966986522773),(387,933444572722413705096765423620),(396,12544200349672429731869),(397,948299853193923863182257569851),(398,1040449725718405270),(400,14610172612439680614406),(401,1387139475112869893),(405,136353804877913),(410,127008090284230),(413,131945355190313),(414,1013431426488434778),(416,1711436585461309485),(418,1387139475112828948),(419,51177002013388223837156702477665484804),(429,139101912670395),(432,112712626946228),(433,563009330606391332),(434,14228742341),(436,138552223965364),(438,3615931166055868063782),(439,130869688371029469389119510),(441,1040454123899175063),(447,616566683636700941232385892488),(448,1040449175090118822),(449,14094708618988599263279),(450,14094708618988599263263),(453,12819316918),(454,1040435979809480854),(457,75264118741675603815604374),(459,563010433809350718),(466,76473450488745644479127733),(467,65305221530102373031828195004328755204),(469,11363464596172743024660),(470,1121513418693992629),(471,8458220421365709051710911130804306),(473,13624737989),(476,1531271707766628405),(477,7971157823259966379557825250639876),(479,11363757330148522106900),(480,3468384250458863525943),(483,11953868503918762827842),(487,112163609419970),(488,116561924366530),(493,1121499673590669460),(495,12027736546106405347394),(496,12027736550504854519879),(502,557140120994469054656531415198),(506,963883583378350274),(507,15089787958356128956422),(508,8523409194030191943830),(510,1531270608053674037),(511,210014304976975),(512,4464535452037144838166),(519,7969952820925856006339),(520,936859236700815528),(521,119860190126170),(524,9298280541413258748117),(529,187472571457586),(531,8781713157804114108586),(534,1459212463790161989),(536,1121520016703086742),(542,12618969113984770957367),(544,72846304040971588737613878),(545,15436415097),(547,13909268418326325510214),(548,563009333357936695),(549,13909259411126936551492),(550,441397847418904617),(553,132507057873052),(554,1121528813870031017),(557,463922444169076791),(559,119858042642522),(562,72544367774506058138288291),(564,14647124667723489001476),(566,1261056277732368406),(567,128651249950725),(574,77380144848952466238668976),(575,1080978823360118984),(576,8892159406476499427464),(579,210564866203708),(580,309514631529439382345565126660),(583,1032559564415918351057835573252),(584,1121517267924459716),(585,136901614280841),(592,762599174861357561160967536676),(597,3791251922284464986053451287997968896386711556),(605,139103322218668),(615,64684172618651991707910194),(616,11364176226488867577909),(621,495445992696111126),(644,1855516035516899364),(646,119861130461267),(647,1076488969238864046),(666,230284051237417362433687814148),(667,307037240588836579333829165060),(671,9445818463005818855593),(672,121510733455532),(674,14094447499275284439102),(678,139103053717676),(679,77380144848953016061362344),(682,1531274456545697812),(685,596758434193022724396086067374),(687,1387177408398270500),(700,579387977797812130688010534940),(703,96718235033290478383988768),(705,2793753),(708,136904298979537),(713,37780961243507046200950788),(714,792373507637275007030577659933),(717,1071983718397493406),(719,9187564039926101622920),(726,1878057675569782834),(727,84628054382817773319536648),(728,1878059873988919331),(752,1860035030454779983),(753,9187559539075186106551),(754,131956428562473),(756,1121514519010910377),(764,130857387212871),(770,1139534415213011092),(771,210012828524603),(772,139104932864216),(776,9187532492732100952104),(778,123157383282747),(794,127007418998942),(795,8892389116448660357323),(796,1121499123834806441),(800,126458065264724),(801,9150409311109021220904),(802,1040449175089889443),(815,16107962536),(817,132507192058014),(819,129208119845033),(824,3514649),(825,1004407182790541471),(828,633901773564598942791458267304),(842,237501088940082),(864,7969961822627082551445),(868,12618253038345417015366),(876,17780270328602092265278209970992627716),(880,170430141227058),(884,208915598762044),(885,210014305083451),(886,14499438098204019703812),(887,11585118262331840045082),(888,14647012050793696116740),(889,11363685296194319745077),(890,169882935853116),(891,14794631044877875544068),(892,235235811468354868127023104006),(893,3547457),(894,136905372737749),(895,132506655056079),(896,206716306915383),(897,36573252940546272940818452),(898,4056932568687735204706883541286966),(899,206716306907192),(900,76169189644232667039186992),(901,14315015698961427202052),(902,75264524642109417539944616),(903,14610163604140780027908),(904,14794640053176776130566),(905,14942204997467551956996),(906,1914088669464338473),(907,14351918195407746891782),(908,33248928423652761168109641),(909,132506654728361),(910,129660910084843282132140099),(911,227055728476210),(912,3187039),(913,9187564045975026213039),(914,1531290399598616581),(915,206716306915381),(916,3547445),(917,37782141844153104808853508),(918,534975057619179537808024170889405196713988),(919,3449113),(920,130857387548873),(921,138553901154377),(922,3547417),(923,208915598811228),(924,25636487227),(927,231453774987314),(928,235302065684530),(929,3252517),(931,3186983),(932,1724925390554046514),(933,3252519),(934,15436677288),(935,199019188805706),(936,117659019386966),(938,3121461),(939,3186987),(940,3219755),(942,4612181448475017650224),(944,3514711),(945,3514715),(946,3547451),(951,3383643),(953,131954818482288),(954,3449141),(955,2629913),(956,118478825963331667227705350),(957,1785062511855016367125278052499464),(959,3449143),(961,3547447),(962,1040435979876753583),(963,3416379),(965,3416411),(966,1396215943801511943),(970,230905831194677),(971,13909390001220465631254),(972,229254751731762),(973,3219787),(974,210014305083454),(975,3219781),(977,3187015),(979,569483248557709473859642834972),(981,1040449724912836771),(982,15827729801992118878230),(983,409875950441316374),(985,9298280541413258469545),(988,37782326334113491792052244),(989,3449173),(990,563009330740633622),(992,3481969),(994,15436415089),(995,999917878961954975),(997,37782916801080430097506354),(998,139104932864184),(999,9445818464106874273960),(1001,1540279456911474719),(1002,2580789),(1003,1693479915809087576),(1004,11363464597822077575204),(1006,972894630655320244),(1007,131956832125014),(1008,11437260579116945915942),(1009,208915598770235),(1010,1013430327178879126),(1011,3449189),(1012,37726237701609613682603340368872850858710633857028),(1013,3416427),(1015,3481963),(1016,1022594694215761731968412614708),(1017,131955757621334),(1019,12618469214426132832338),(1020,25637543998),(1021,69823399087954143666954290),(1022,4612172457220829257748),(1023,138554572603516),(1024,1396149973036736550),(1025,3800452668132514504777),(1026,3800299527601094262825),(1027,11806186455591039664169),(1030,1441184320042999840),(1031,169328750534697),(1032,1153054011261845679),(1035,959378882964062357),(1036,8117540287063193460908),(1038,1040436529632567462),(1039,126455112409128),(1043,37783101241497370002866249),(1044,131956832010312),(1048,4464535452585155821623),(1051,14463967762934093062150),(1052,12618117933655399260215),(1054,7047484994707095077000),(1055,11438017255881013248087),(1056,37782068075191208480129028),(1058,130857387286697),(1060,77380144799411771899814089),(1062,176480005750844),(1064,118761551593629),(1065,109962437992520),(1066,945813394018091088325082480646),(1068,1540281106246066198),(1070,4612172441276031369264),(1072,123159664599129),(1074,3858156880637391879129872562009310750438457350),(1076,9445854494552757960885),(1078,563000536660893749),(1080,1067465274222354596),(1082,131954214576300),(1084,12215189561),(1086,138554572243047),(1087,136354475982937),(1088,14057499976735141609654),(1090,136354475868249),(1092,77380144857966263972634841),(1094,112162871140533),(1096,1135026961187070039),(1098,131957099831405),(1100,210019204644958),(1102,1711496516295147645),(1104,25636356155),(1106,72846562344937013135327407),(1108,131403384914083),(1110,1053942376752324662),(1112,4612172437977026674708),(1114,126458199482454),(1116,11806479191216354689072),(1118,9187564039926101622980),(1120,138554573111420),(1122,842274297670394025),(1124,16108011720),(1126,1008926177526521949),(1128,16107503719),(1130,16108011688),(1132,981897980142665818),(1134,131956831846452),(1136,119988322814695694584037380),(1138,1080966173539803194),(1140,837768498012176421),(1142,131956831895610),(1144,1085496718316200105),(1146,132506923622439),(1195,126457259958374),(1236,13873068559296836042808),(1237,16644964582),(1238,136355549855864),(1239,1396148323769294870),(1240,102266796671027),(1241,1040449724912951465),(1243,196271215050812),(1244,11363577188362517651492),(1245,14462598659850004201478),(1246,1582191371073917402547305542893572),(1247,4612172439626495483942),(1248,1040455223880638665),(1249,208915598770229),(1250,208915598811189),(1251,210014103363639),(1252,3383607),(1253,562165081495519316631958159016609311752198),(1254,918837140670292132),(1255,1117024657037189227),(1256,14351864145614343290884),(1257,14499483139698522718212),(1258,1053968770869878868),(1259,981901279079587892),(1260,6511270041899372280495275843706930),(1261,12544763301824874299412),(1262,309510701782655871852365266948),(1263,16108011744),(1264,1531274456680013877),(1265,554661821772451001299305644087),(1266,11437373172956122243122),(1268,131956831748208),(1269,123157382602773),(1270,69958675637457903765516631982135623684),(1271,16107962471),(1273,563010433741979690),(1274,563010433742094389),(1275,1630371791967707210),(1276,199019188805674),(1277,1342104578082299938),(1278,1724912746170343477),(1279,1121518367436087446),(1280,1769969080590188548),(1281,130857387237539),(1282,11363757331797856657444),(1283,16107765928),(1285,136905372737752),(1286,136905372737751),(1287,68725785722939),(1288,140754200223957),(1289,136351925018682),(1290,116554340130821),(1291,968391031363518614),(1292,1531273906991308805),(1293,121510263562434),(1294,1080992568932941990),(1295,136903761928278),(1296,3416373),(1297,3137879),(1298,74961444560359444533936150),(1299,25569378366),(1300,136903493492920),(1301,3137913),(1302,140754200305877),(1303,25300942910),(1304,136903694672041),(1305,1040424983753687203),(1306,136903694655657),(1307,3416405),(1308,32342234058941789287006258),(1309,242662847204281874212022796308),(1310,824258248953872534),(1311,210564597612600),(1312,8892371097102147149992),(1313,8191345281055142961309),(1314,36573400640615597048528916),(1315,1117010918443516017),(1316,12618117933655130808342),(1317,8523224525002375504008),(1318,470968576149796767899684002923542193684484),(1319,3219739),(1320,68726725263419),(1321,125736255201669285199405106),(1322,1387155418501259314),(1323,41875732741878284484210879735947829304),(1324,140754200223945),(1325,136903627808952),(1326,3416445),(1327,126455918166068),(1328,208915598639157),(1329,1040432681274646678),(1330,136903694672053),(1331,3121529),(1332,1040432131384615062),(1333,990910679573176515),(1334,169881123831858),(1335,990910129817329860),(1336,208915598639163),(1337,25636233278),(1338,136353670561881),(1339,130857387352233),(1340,109963646402618),(1341,12618253041644019048530),(1342,140754199961781),(1343,131954818580532),(1344,136354945728601),(1345,210013902397502),(1346,130857387614409),(1347,103366958029716727928602697),(1348,18611017479185178991377928238252908562),(1349,4464508416693807546400),(1350,3449209),(1351,943378016644366738223486402596),(1352,2176968032516986634260),(1353,990910679573176521),(1354,1153058408301519029),(1355,127008559906974),(1356,563010433742258268),(1357,1873531533873578016),(1358,228705801322558),(1359,441402797100351538),(1360,4058725100662133604402),(1361,562997787881824309),(1362,33249076024624198285975602),(1363,102766959772475376393715732),(1364,1040435979809530006),(1365,1387175209643450404),(1366,1040453574143418569),(1367,136354475966553),(1368,208915598639181),(1369,1080980466922553433),(1370,1396149973036736534),(1371,27716862011),(1372,1135035761172521014),(1373,846822926480610586443203100694),(1374,72846488458864483460726960),(1375,15503769711),(1376,1121520017173307590),(1377,11437373171306854801458),(1378,963886874127425559),(1379,1013428677709832349),(1380,127006882062499),(1381,1071983718196240547),(1382,1396146674501828646),(1383,1396146674501853222),(1385,140754199945385),(1386,210014305083486),(1387,563010433809104955),(1388,9187518980838405775496),(1389,68726859595835),(1390,12544200349672563974212),(1391,1085497266528452719),(1392,6862999512079739486260),(1393,419240505051333842832675678643351265001476),(1394,68010268698602297355395223),(1395,4612100383681657872406),(1396,11363464596172608708628),(1397,1896066026497024053),(1398,97318457401512),(1399,1711436584052023349),(1400,122607896027295),(1401,8302025743849005645983),(1402,15705358435),(1403,131954818596918),(1404,11363577186163293044772),(1405,25233924184),(1406,25233924181),(1407,12544457057050213105732),(1408,25703686229),(1409,14130485214428430483478),(1410,136903627710648),(1411,9187518998432739565704),(1412,563009333358198839),(1413,579420623296167992880735682645),(1414,12080971833),(1415,968380583385489559),(1416,109963243364404),(1417,136353804779609),(1418,1040450275608477894),(1419,98967321255991),(1420,25569378398),(1421,563010433809367132),(1422,128656686538949),(1423,563010432869826620),(1424,126455917781044),(1425,563000534647611414),(1427,136355549446196),(1428,563012083009699932),(1429,9445818463005818880111),(1430,11806479219254102523949),(1431,208915598811195),(1432,229256563925051),(1433,126458467663945),(1434,1040455223477985478),(1435,1121517267924459668),(1436,1040455223477985475),(1437,1053968768722395188),(1438,170430141259831),(1439,15436873928),(1440,1396148323836420134),(1442,77380144857959665627627696),(1443,1053944575775555645),(1444,140754199961769),(1445,1080981566434181209),(1446,1135009372893061174),(1447,616561847343077124512662585513),(1448,9298276008119837245532),(1449,12617996333166656823363),(1450,8523368656685273522371),(1451,210012559884319),(1452,210012559826975),(1453,1414163272303042586),(1454,1040435979876753577),(1455,126458064961577),(1456,131955623256148),(1457,210013902397534),(1458,51682885427253),(1459,170982447611963),(1460,15503056967),(1461,1860109798990078005),(1462,11363865418738669363250),(1463,3121495),(1464,10330856773203351830536),(1465,1540281106246066246),(1466,11806479191216153337904),(1467,13893099706),(1468,999917878962151625),(1469,4612231013361833705528),(1470,116561655308372),(1471,981901273375367252),(1472,131955623403604),(1473,15532428756830967447588),(1474,131956832108628),(1475,209465085984824),(1476,8523409190181431484612),(1477,51680737927190),(1478,1153054011597381808),(1479,29621708125842119395303462),(1480,1540348726211158023),(1481,123159933796447),(1482,25300811835),(1483,98967321780281),(1484,1715905546915610656),(1485,102265856663610),(1486,119858042708058),(1487,117659019452502),(1488,98967321780276),(1489,12544200349672429731917),(1490,16980377699),(1491,11363757346091507818532),(1492,210563054059570),(1493,72543445338206685969121378),(1494,27918057531),(1495,12544200351321898524740),(1496,136354072313897),(1497,1878054926186668085),(1498,9150431837357589463204),(1499,136351522816052),(1500,131953878057001),(1501,140754200207561),(1502,131953475354665),(1503,139104864895082),(1504,1582216135013560243774555336785924),(1505,9445746396616225063068),(1506,481941791286378546),(1507,1711436585126027349),(1508,3137857),(1509,15503843531),(1510,1711489362824749109),(1511,8523404688231541416137),(1512,11363460092572981411860),(1513,122609372487854),(1514,1878059874593038386),(1515,10805821589),(1516,1121514519010205719),(1517,209464347836478),(1518,14351949740946371952644),(1519,131956025909338),(1520,132506923622598),(1521,131955623100457),(1522,116559507824724),(1523,138555109474428),(1524,1720503715549290558),(1525,11364203272282331054130),(1526,11363577187812761837597),(1527,65893172346849453387997237),(1528,128657222557782),(1529,136355146301539),(1530,11400484201054459207700),(1531,16644964520),(1532,13423149177),(1533,539806542482014423866332250164),(1534,131957100642415),(1535,128657893744743),(1536,409875400551284791),(1537,1080992565509873716),(1538,128654940856372),(1539,1724947380920836149),(1540,98966516719765),(1541,12765570287955625025562),(1542,131956831862838),(1543,16643334151),(1544,126941232931663381042520114),(1545,1878059875398467634),(1546,990910679573160136),(1547,16643334161),(1548,98967321714740),(1549,1121517267924459541),(1550,1117021365884354671),(1551,229256563884085),(1552,72543445203058009110650942),(1553,210014103625807),(1554,9298280541411714982057),(1555,14499546182396724600850),(1556,208915598319661),(1557,6369374840931900075437192479227932),(1558,1396148323836420118),(1559,14462598669197799194630),(1560,114859537981652103437107245),(1561,100616455331999),(1562,206716306890805),(1563,15033761913),(1564,12654862782120434253832),(1565,12080865429),(1566,1071983718196240559),(1567,130857387352239),(1568,130857387614403),(1569,130857386434599),(1570,75263823616291722141278388),(1571,72543814291112455550042248),(1572,1121523315708190921),(1573,12617996333166656921670),(1574,1711436585461309493),(1575,115158154280041279920726066),(1576,968387181864665239),(1577,1764775156535430739303266443640836),(1578,231451157504041),(1579,102265856598074),(1580,136353803870281),(1581,127005875413161),(1582,3121463),(1583,231454378967090),(1584,2535454721948247244815093119107076),(1585,900818889104326697),(1586,131953476304948),(1587,1711436585461317677),(1588,109963243749428),(1589,1531271707766587445),(1590,136355549347952),(1591,132506923622566),(1592,102762052371028396944760900),(1593,1139534415280119956),(1594,123709890928812),(1595,227056332455986),(1596,1693419986049638456),(1597,140754200305865),(1598,68623058633117540774133881577303752708),(1599,1013430327178862740),(1600,112163609436357),(1601,210013633863759),(1602,8302025742198999892116),(1603,990910129817362633),(1604,1387141674337476627),(1605,9187518980837935972488),(1606,11363757330148387749917),(1607,122608902586519),(1608,100066162565269),(1609,579423041886100380084134854810),(1610,229253677752355),(1611,1121513418693992617),(1612,11363640238757300838436),(1613,1441220603993784349),(1614,1720435536902676542),(1615,76473450484242042569719976),(1616,1053934680170930216),(1617,1135028614817333413),(1618,1121527714358681801),(1619,1013430876867567764),(1620,544985588529872952),(1621,209463542431794),(1622,1724175665335251888982071854546948),(1623,3357703786016606183474),(1624,210012828524599),(1625,131955758268502),(1626,3357703786016606216247),(1627,1121528813467656393),(1628,1035951071812714535),(1629,968378385771577503),(1630,563009331009069076),(1631,169328817643539),(1632,1751954682080706564),(1633,136904298930313),(1634,1085494517682479270),(1635,1071983718196175017),(1636,11363464596172608782371),(1637,4464553466435654320178),(1638,1085496718316462281),(1639,1121518367436087494),(1640,96725429042773705840017453),(1641,563016480049528885),(1642,12544348970109601751060),(1643,1720437185901617214),(1644,544982288182976562),(1645,1035947775424774239),(1646,14352066847730554765318),(1647,1053941277240696884),(1648,623996741834678803559212351544),(1649,1711436585461522509),(1650,14093794414105383624759),(1651,8892393622246639657129),(1652,93095110367583297631387706),(1653,1693419986183954488),(1654,1878054926387961875),(1655,11363640236558076231700),(1656,1071983718397567134),(1657,36573253062157757671997462),(1658,14094276341596508635188),(1659,1711436585461260333),(1660,855784546662473897),(1661,37782916629923850497703956),(1662,139104932864215),(1663,1711436583985127484),(1664,119859250413631),(1665,12544200349672429731907),(1666,495232237406155066083593617428),(1667,11437373172956122243110),(1668,8855265913380875321480),(1669,12684894366),(1670,309511609325692415654115082293),(1671,210012828524606),(1672,63140865311457343957919810942190796804),(1673,8523364145386782736542),(1674,1040435979809628329),(1676,1076489519061254295),(1677,9445818463005819003055),(1679,1071983719337189542),(1680,11806479191216153337888),(1682,972894630655197330),(1683,999917329072120009),(1685,1071983719337238694),(1686,102766738411480520912969796),(1687,9445746394416463519904),(1688,138554572243065),(1689,123159665344601),(1690,116559507759188),(1691,138555110064252),(1692,963886880972759098),(1693,9298280536465456144553),(1694,131407344877727),(1695,131953878425658),(1697,138554573144173),(1699,1711499815500619836),(1700,131953878573114),(1701,1135035764393869423),(1702,963883583378350277),(1703,8633913964753822015549),(1704,940910601334190783687191593080),(1706,1414164371814653978),(1708,954873080286224471),(1709,918837140468826260),(1710,963872578731434007),(1711,824258248953856148),(1712,14094366441084967092286),(1713,1135024768069632083),(1714,113262516879511),(1715,93701049143017298549768254),(1716,131957100691567),(1717,1711496513744511068),(1718,1135006073419169829),(1719,128655343566911),(1720,210013902397499),(1721,138550948364351),(1723,12483739711),(1724,131407344656581),(1725,14020534404602452222060),(1726,14094753658283743445023),(1727,842274297536159913),(1728,138553901154425),(1730,841875396936855634202470318148),(1732,138551887888425),(1733,9150404815209196961940),(1734,106663500767381),(1735,1116992771199557683),(1736,242661032893111665791353634836),(1737,1387207645035118597),(1738,846777347407683748),(1739,15033909311),(1740,210021754814574),(1741,126456320278591),(1742,1080966177231274096),(1743,1720503715952541790),(1744,109963645616191),(1746,187475122028636),(1747,102266662002749),(1748,1711470125062791260),(1750,15384998937023834923076),(1752,11364230279586041364582),(1755,126456320819258),(1756,136355146694762),(1757,1711436585461702709),(1758,131956831862847),(1759,131953610063935),(1760,100066833342518),(1761,842268249215500451),(1762,128655075131455),(1763,1720507014756221022),(1764,633898146676459625114821296296),(1765,1720503712730660958),(1766,9445818463005818847400),(1767,136351656640575),(1768,1720507014755827806),(1769,954862088324022309),(1770,846777347407683732),(1771,138554169589859),(1772,117661166674005),(1773,128656283598954),(1774,126457260458038),(1775,138554572865660),(1776,138549740404809),(1778,1013432526403297454),(1779,1080995317913739438),(1780,138549740404849),(1782,14020579437296499900508),(1784,1116991672023973949),(1785,126946509272449804040339509),(1786,25502392365),(1787,1720507014756220990),(1788,3568225412492302653368173991872088716133580804),(1789,11585118262331840045098),(1790,4058770143806306730046),(1791,1053968769125048378),(1793,77380144799411771899830473),(1795,175926021652497),(1796,9150512907099087233144),(1798,960756323050346804231322861572),(1799,1720477324317278260),(1801,123157786034227),(1802,963872586918969395),(1803,11806461176817845182512),(1805,1860040527677186101),(1806,11437526295343385714710),(1809,14020489368602487259222),(1811,1878054926186668087),(1812,102767992790143510034481244),(1813,15436873896),(1814,1711499812279394396),(1815,1080962874132111419),(1816,846777347407716521),(1818,130304208838818),(1820,93095921997267403016724516),(1821,9445818463005818986669),(1822,1053942376752324671),(1823,1053959967998795862),(1824,107214598815895),(1825,563009333357953084),(1826,109963645952058),(1827,99517682000020),(1829,1121520016971964612),(1830,1135039055815106663),(1831,71334740911058234872725699),(1832,109963645870138),(1833,15033761895),(1834,102265856516154),(1835,15033761905),(1836,1724912746103234613),(1839,1121520015763742889),(1840,13355938164705535516714),(1841,125736255201669285132279858),(1843,441400597741527095),(1844,1121528263174971560),(1845,309510701782646863003843084292),(1846,309502843506564935489110982660),(1848,1135044011402985656),(1850,441400597942853687),(1851,136905372737720),(1852,131954818629690),(1854,127007419056286),(1855,117661166870614),(1856,175925887434769),(1857,139104932864213),(1858,1121523313560445097),(1859,1387155418501308469),(1861,4612172457770517962805),(1862,1080992567657357396),(1866,62129588224062),(1867,1080995317913600191),(1868,1080992566852051016),(1869,9187519003930230595753),(1870,9187519003931237343439),(1871,131955758006358),(1872,15503974607),(1873,15503597743),(1874,138550679928895),(1875,1085494517615059102),(1876,1896049531674861590),(1879,1080973874215321658),(1880,64079931448124862829879354),(1881,136904701305001),(1882,8523359645637191155870),(1883,1121513418693976233),(1885,563000534647611412),(1886,72544072401402752723656840),(1888,1135043461243666541),(1890,14020660531780699783226),(1891,128656283213930),(1892,15436677241),(1893,136352864600167),(1894,11584929111147557642266),(1895,8892159402078318698659),(1896,9445818464107209547949),(1897,16644964552),(1898,109963646017594),(1899,4464593998832300654642),(1900,14020480361403232649300),(1901,15436873849),(1903,16644374641),(1904,1117009269243183173),(1906,819750801170038951),(1908,1080981572541161561),(1910,128654135664746),(1911,119688268318817900818464772),(1912,126456051998774),(1914,900822188176105523),(1915,76473450434700800018784457),(1916,614074481177551579073395228692),(1917,114854815871939288167710774),(1918,770036485655017984006213910532),(1919,309511305987302253286496714756),(1920,6863008549516570509404),(1921,127005942538409),(1922,557140121031358052949762261152),(1923,119861129420883),(1926,1040432681274646551),(1928,123158724812885),(1929,1135030266031145053),(1933,1396239042002452502),(1935,210019204644974),(1936,210021754781790),(1937,112712022794389),(1941,119858981978175),(1942,981902378725490711),(1944,1135017065582338117),(1945,841875396419801814003538870292),(1947,1135035763588440154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474192 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3412072cc0315c1 0x41605d85ef05f2 0x7f649e8e8d15b5 0x41405d8cbd1291) (w 0x1ac46ef80e503fa 0x4163548d430266 0x39405d82f91161 0x399c49c42579362)) (q (w 0x375c4a68d6312fa 0x9c412b81fc84e3 0x3740828c251a86 0x37609986b10d52) (w 0x25cc2418e130e7d 0x20844c685a512ca 0x1a2a082c993113a 0x282a0fec5d103da))) (q (q (w 0x1ac408282578a0a 0x416354813301ba 0x1dd44bb8c11127d 0x2ec52a8aa31162) (w 0x22b445844258692 0x26c417c80bb084a 0x10a677f8928884b 0x215c467889712c2)) (q (w 0x35dc4d88271084a 0x245473a890c84e3 0x9c6138890f180a 0x25bc4b084291225) (w 0x9c442b88cf112e 0x8e40d742719362 0x322c5258645084b 0x124138830d039e)))) (q (q (q (w 0x88435886a9020a 0x109452541058266 0x289c44e42719916 0x19f435284fb1326) (w 0x1aa40f485d10c8e 0x8840828eb31aee 0x2462212c0dd0d62 0x20843bf892f0fc2)) (q (w 0x6cc5068993113a 0x1aa421281f90853 0x3acc6bb89b101ba 0x1ac41108133020a) (w 0x3743548428884b 0x4147598d771362 0x10a635882210266 0x28344c98a8f1139))) (q (q (w 0x7ec0fb82e30326 0x41475980dd0d52 0x10a435881330442 0x2dd448c44618092) (w 0x264c44e88250df6 0x9cc21282e3141a 0x374354804908c2 0x4cc0828eb31aee)) (q (w 0x198a099c6b10442 0x4cc6248d2b0af6 0x37411081050852 0x4166528a8481bb) (w 0x379475085731d69 0x14e461d83b30a46 0x2452099c1df1c96 0x22c440d8c050fe2))))) (q (q (q (q (w 0x12dc29280af1b52 0x18640cb89b10236 0x2f2c1f78abd0d62 0x1f7208dc0111d42) (w 0x2241fa81979a9a 0x17442e781ed0236 0x4cc4c986e505c6 0x1a8c18686a9146a)) (q (w 0x311208dc0dd0d3a 0x28d45a7856f0a72 0x46a099c6a3061a 0x46e06e8133108a) (w 0x105423884730dc9 0xece1f485d503de 0x1ac4290838b02dd 0x12dc4288d8d02f6))) (q (q (w 0x5be04081190962 0x35dc410877f018d 0x18643588d7b018f 0x1b940b784030d0e) (w 0x5ee34e86a91326 0x5ec29c85731925 0x7b41f280810232 0x17442e781b30392)) (q (w 0x21141d98011020a 0x1aa451a869d0236 0x374351830d05c6 0xab40728d668233) (w 0x374441687750efe 0x353420381f70326 0x35dc4d881cd04ca 0x379c2b9856f152e)))) (q (q (q (w 0x350c358855d1d42 0x2bc61d8d790a46 0x77c72585390dbe 0xc3417186a9146a) (w 0x46406e869d0d46 0x1dd4156891881cb 0x64c6cc89b1105a 0x101c05786b103ee)) (q (w 0x36a208dc4b1096a 0x46a0bdcd7717b6 0x191c1718a350a42 0x1a8c372867d061a) (w 0x37408c869d0d52 0x1504521806c855b 0x35e41e68407034a 0x36a21c5c0171a4a))) (q (q (w 0x7dc2928193151e 0xe2c0b784070236 0x28d42e982ad0d62 0xc344c9864705c6) (w 0x19ec5aa867d0cc6 0x1aa435180e50dca 0x46e06e81190d3a 0x46c0f785cd0829)) (q (w 0x1a8c07286e50cf6 0x46e08c869d0d52 0x5be25a8c3b1925 0x149435880c71b51) (w 0x3bea063c1b302de 0x35dc4d882c71572 0x31c2ae8b190d62 0x65c1c040c78366)))))) (q (q (q (q (q (w 0x46c09980c70ba6 0x3944c986e50cc2 0xc341718a350d52 0x191c06e869d0d46) (w 0xa1c0d740c78232 0x3960fd81f90c8a 0x46617782f91219 0x1aec1bb861f1be5)) (q (w 0x1df43bf8a5d0692 0x46449786a9159e 0x246435485011326 0x3740d981cf0a02) (w 0xc34138411b818e 0x1a7c07286e48267 0x65e1408a1c82df 0x65e0cb8ea30515))) (q (q (w 0xe5c4aa85ef1b7d 0x31425c85251a86 0x174c32380190762 0x19c4c985d10702) (w 0x1240cb81f7035e 0x1ac23e40198c8a 0x3160f88e35035e 0xe0433f83cb1c9d)) (q (w 0x1ef448741978ba2 0x4643848ad71aba 0x174432386b11aee 0x7c602481f704e6) (w 0x5ec4c686b70dd1 0x20ac358855d14ba 0x198c1da86d11486 0x17441c085d30c8e)))) (q (q (q (w 0x5ee71e854100da 0x5ea0fcc6630ba9 0x264c0f88619032e 0x1240fb82870a82) (w 0x1a6c00c80c50032 0x46c322813302de 0x12428084f70d52 0x34ec06e80c70a06)) (q (w 0x37435480c70a02 0x36f41a48e428033 0x1a8c28188c8818b 0x1ef2063c0dd0032) (w 0x10644c987df01a6 0xc3c46e80dd1a86 0x64063830d181a 0x22c4460411b8d52))) (q (q (w 0xa3408d81df015e 0xc3c18688dd181a 0x350c00c80c705c6 0x2cea063c6a901ba) (w 0x1a94498830f0b26 0x77c36f80af1692 0x237c453898b0a02 0x1aa46a5865110ce)) (q (w 0x46e063801901ba 0x3742808a0b018d 0x5be5ff898a8267 0x31a0bdc1931915) (w 0x5b431a41978d5a 0x164c2928c1a83e3 0xd245c141fb94c2 0x1bd41544271844e))))) (q (q (q (q (w 0x67c38f85088503 0x1aac4a4428b851a 0xab677e88008553 0xe0600886650b35) (w 0x1384241844b19d5 0x120c27085e08717 0x13842238cea8767 0x369c5bd43cb8906)) (q (w 0x1f8c4a143ef972e 0x25ac6108984884b 0x23ec5e388fe8853 0xddc49544479216) (w 0x3c444b2444b8ac2 0xddc4ee896a88c3 0x239c4d2891f126a 0x2432238c86f115e))) (q (q (w 0x15843d6447d86ee 0x25f43c080d309c6 0x262449c896f1ace 0x3a9436845078a1a) (w 0x2ec02845099c9a 0x5c071405185de 0x37e06f8080802f 0x202071c1170101)) (q (w 0x30404041138226 0x30622a80e68103 0x2e9a073c5491ded 0xa54561411785f2) (w 0x14ee7098bea8a43 0xb2a2a0c2e51521 0xb9415642cb851a 0x156616189d8855b)))) (q (q (q (w 0x26422c5c3011bf1 0x1abc1368ea11382 0x134a2c8c9ad07d6 0x116623f84590aea) (w 0x11fe4a585911da5 0x1aec78183091be1 0x269c30e89ad1dbe 0xbc4158a5d0d56)) (q (w 0x267c358898712f6 0x268c4a5847f0d5e 0xa640c386f08b23 0x87c39f841f0e1e) (w 0x27e44fb852f0a5a 0x24dc58d86bb0b4a 0x20ac52e87eb0b22 0x122c0178561105a))) (q (q (w 0x192430e847f12f6 0x1ac44d3899f130e 0x23ac4a586ab0d5e 0x87e43988b31346) (w 0x20b4245829518bd 0x10bc629447f95aa 0x27dc1a1873f040a 0xd0435d85a513f2)) (q (w 0x1aa44d3861d1636 0x23ac14a847f130e 0x192410f88731166 0x20ac3f58a5d105a) (w 0x261a1a0c9a315aa 0xa3c3548371153e 0x3c0c18489211aa2 0x268c4d58edf0b4a))))))) (q (q (q (q (q (q (w 0x24dc2ff821f062e 0x2b544158a5d0682 0x3a8413643419346 0x268c4d58a47155a) (w 0x269c6a18ada8687 0xd042b089870d52 0x17fc324834312f6 0x29421a0c21f1346)) (q (w 0x269c10f89a30c52 0x1ab44c385610d4e 0x2b21a1c341133e 0x3462089c03d0226) (w 0xc745568a8502d6 0x267c1a1897b1356 0x2cd21a0ced30682 0x26441a1c3eb09f2))) (q (q (w 0x1a9c5e389a6885f 0x16cc415899f14ba 0x11fe54f8d0f0b4a 0x19242d2831b0da1) (w 0x1ab4354899f134e 0xa541be847f130e 0xa3c3a4431b8906 0xc2449087390666)) (q (w 0x24dc53b8f030c8e 0x3b7c217897b0636 0xd044b68ed31356 0xb4210fc21f1346) (w 0x1dfc15389c701de 0x2512168c8211036 0xde4368431b8bb6 0x2d5a217c64f0683)))) (q (q (q (w 0x3374368447f86f6 0x9dc018870b1a22 0xe2c21986b88b23 0x33ac4058a5d0a62) (w 0x14cc05c8a448867 0x32dc2b0893e8173 0x1fdc49f459b9286 0x166c4a18cb7117a)) (q (w 0x128c1db83c31276 0x121441087bb00ee 0x2b022cdc93d0a52 0x2c1c1f5825f0b1a) (w 0x13f451a804714b2 0x115c127871684bf 0x3c7c2b387788c7f 0x27b44168c831132))) (q (q (w 0x37d4318870f13a6 0x14a42cd86b904ee 0x223c69f80a7129a 0x12142d1884f118e) (w 0x8844a0893d0586 0x28d472a459b928a 0x369c304894c8c8b 0x26c438f877119d2)) (q (w 0x250c2cd84dd0c8a 0x250424285a30586 0x166e1108945127a 0x2514322ca311ca9) (w 0x13742cd89250ccb 0x25245188c568cd3 0x2ec03e469b8a0a 0x14a46d4890f1042))))) (q (q (q (q (w 0x29c36f894d152a 0x24f472885050d36 0x249411089451282 0x1f64a186690b36) (w 0x28d408c8a0d14ad 0x39542cdc4f7014e 0x29c4a6807d128a 0x13dc322466991da)) (q (w 0x19164a2807d0cd2 0x1f433285031ca1 0x1cac4874665928a 0x1b7c6db86a5061e) (w 0x231c44789430a02 0x29c4a6807d109e 0x2494322893f11da 0x324266407d8cca))) (q (q (w 0x35dc4d88e6a8c8b 0x243c42788c7111e 0xfac2b784d28ccb 0x1dd447481168cd3) (w 0x15a41ff469b921e 0x89c67b8d1107ff 0x252434d8821105a 0xbe463d8a310dbe)) (q (w 0x213c463888f0cca 0x19a449f8531121e 0x18244a685291282 0x45a332c07d0a0a) (w 0x1f43ba869b02f6 0x1edc1dc46f5921e 0x89c6fa8d110bc2 0x14c475886f51042)))) (q (q (q (w 0x125442788c7111e 0x12449d84df0906 0x25021dcc90f05f2 0x24944d886a9195e) (w 0x1b6c34f8a79061a 0x137c24183b9129a 0x3aba1dcc6651276 0x37c0708ea71d66)) (q (w 0x3aa411346f580fa 0x1bd44928d7705ca 0x15bc3f28e9d0192 0x2ce44a685291282) (w 0xee449f84fb19fa 0x213c463888f0cca 0xee6487894300fa 0x160e253858301fd))) (q (q (w 0x3aba332c0151375 0x1f44a183b9003a 0x14a40cb89408deb 0x1bd456986db129a) (w 0x1f44a183b9003a 0x191c0f18014832f 0x10bc78f8cd71376 0x213c463888f08fe)) (q (w 0xa6014892500fa 0x24fc69c8d5d09c6 0x35dc29489410cd2 0x28d44a6892510f2) (w 0x65c282860914ca 0x250c1dc801d1292 0x1f442788c7111e 0x10ec22c4197892a)))))) (q (q (q (q (q (w 0x14042488ac71786 0x24f451689428773 0x282c5dc443b832e 0x140451a845991ee) (w 0x65c49e86f59286 0x1404505825e8e13 0x1dfc6ae8ab48e93 0xb940578227194e)) (q (w 0x35dc384890f0b26 0x249421d86db129a 0x149442788c7111e 0x10ee4a18197127a) (w 0x140421d8a3108b1 0x65e0cb893d1286 0xdd61ba81730741 0x10ee4a486df1285))) (q (q (w 0x17c421d8bbb14f1 0x3a0c4a1443b91ee 0x1c262ae8aac88b3 0x3c045918bd9127d) (w 0x140451889250e56 0x10ec22c894d1286 0x65c42788c7111e 0x33a221dc6f5121e)) (q (w 0x29e46d3811702f6 0x24fc4f087bf0e52 0x250c00e84fb121e 0x24f40cb807d0092) (w 0x5ee053894d0876 0x5ee0bd85051285 0x5ee0bd8a0b1285 0x250222cccfd1285)))) (q (q (q (w 0x251c354864909b6 0x138c353817b1292 0x24f422c893f1aba 0x35dc01444598876) (w 0x252442788c7111e 0x5ec22c894d05de 0x138c6ae82c31a72 0xa621d893d127e)) (q (w 0x144487825f1c89 0x24f40cb807d11ca 0xa40bd89490876 0x39e2014c459129a) (w 0x2ec088405182f6 0x144022894280fb 0x28c4532869a88b3 0x14449e89430a0a))) (q (q (w 0x1ae44108029124a 0x25340cb817b11ca 0x284c014c43b08b2 0x16ec25040519292) (w 0x65e1a48cfe82f7 0x10ee2b3837b0da5 0xb7a22cca2b1a1d 0x10fc1e744a186ee)) (q (w 0x13cc1f984d28b77 0x1bd623986828d37 0x32823bcc3011215 0x25623bcc7790602) (w 0x187c4b447ad8c3e 0x1f8630f89768fbb 0x263214fc56b053d 0x18cc2bc47f18c3e))))) (q (q (q (q (w 0x198c34347f78c3e 0x16c614b85b09003 0xfcc0708ea701bd 0x198c62080de908b) (w 0x22b6185803e909f 0x13dc351830d0b35 0x232630f8994917b 0x23a63428b8d0cd5)) (q (w 0x1a1a476c5f30f59 0x98c2408cc70816 0x298c0b480110cc6 0x98e0e78cc516ba) (w 0x1a1c342847b0dc5 0x33140088663050a 0x102e131830d039e 0x2aa43fb80c908d9))) (q (q (w 0x1b3c1b583790ad2 0x10d415386710da2 0x1c1c66988091026 0xc2466f82e309d2) (w 0x50c131830d1d82 0x1ad432386190816 0x1f82131c89514ee 0x1fc2131c2631366)) (q (w 0x102e1f584d709f2 0x2b2420580e1109d 0x173a205c89507d6 0x3cda236c8950cc6) (w 0xe2c26d852502c6 0xcac3ee8365076e 0x167c009802b1d82 0x3243f088950fe2)))) (q (q (q (w 0x11c2e786470d6a 0x1ad4131877908da 0x363463f40138816 0x14e42cc815d1d4e) (w 0x122c3ee8f3709fe 0x225423d86b50906 0xc265855d0fe2 0x13a43838cf31012)) (q (w 0x286c2cb402b8192 0x1bf46478163882e 0x1c8c282847b0dbe 0x11c0158ec10fe2) (w 0x4c1e983e907ca 0x98c3bc88950c32 0x4e20587e10d6a 0x141436f86fd02c5))) (q (q (w 0x28bc383402b88f6 0x191c2e682e106d6 0x1f8435a82630ef2 0x29120b1c0130816) (w 0xe841cd80e90d6e 0x15a421987f706f2 0x33cc1e580b901a2 0x205437d84e90906)) (q (w 0x14e42cc43658e0e 0x32a41d08f3702e2 0x20472382888717 0xb6c170831503ae) (w 0x13fc1c5836b071a 0x205437d83650fba 0x58c34382730e0e 0x1de430c802b1d82)))))))) (q (q (q (q (q (q (q (w 0x4c20587e10d6a 0x11ec131804707a6 0x15cc008402b912a 0x122c1708f3703ae) (w 0xc36984c506d6 0x13a43838809054e 0x1f8435a82630ef2 0x15741e980130816)) (q (w 0x58469783d08027 0x1b7c37e8011082e 0x4c76087230a0a 0x186435a847b0056) (w 0x4e1318047112a 0x1fc2015c5f51d81 0x1fda009c7ad0026 0x15a4031839b04ea))) (q (q (w 0x1ad476288a106e2 0x205437d8809054e 0x29746b584350d6e 0x98c3bc8ca11016) (w 0x50c20587e10d6a 0x1c1c515810282c3 0x22542cf87f082c7 0x11c35a8ca10056)) (q (w 0x4e3d6801304c6 0x1c1c79b86b102c1 0x39f4131877902c6 0x3b0420587e10c8e) (w 0xae35a83e50b9e 0xac3f880470b3d 0x98c44a801307ca 0x1cc43d640138f5a)))) (q (q (q (w 0x4e44a80130cc2 0x3b02015c5f71941 0x58635a80130be6 0x4c36f8b490055) (w 0x4e3f8889502c2 0x42015c1cf0ba9 0x7020b0c5750aee 0x58e38587470bfa)) (q (w 0xa5c0b189c10f59 0x5541c287e1013a 0x11bc31887f708fe 0x29cc3f882f10b8e) (w 0x2724078855d1c7a 0x4c55c87011012 0xfe447641558d6a 0x27406480d30fc2))) (q (q (w 0x20244e4815504b2 0x38f436887f10e02 0x4c55c80f10aba 0x13a43f041558d6a) (w 0x191c27887ad150a 0x58e0098e3d0da2 0x55440a86fb0451 0x2ae417881630e02)) (q (w 0x5560098e3d0d6a 0x55403780710fed 0x4c71e863114e6 0x58e13f83a082ab) (w 0x2ab4331815d1e09 0x75e23d8a8507f2 0x15dc33188a50021 0x2ce41f58b8903ae))))) (q (q (q (q (w 0x15d455641d788f6 0x2bf43f087dd03ae 0x17cc3d681d78e0e 0x20b4546870109ba) (w 0xbc444a861902aa 0x4c3f886b51572 0x225430c81d682ab 0x1eb438084dd0fe2)) (q (w 0xbc40aa80630be6 0x4c71e86b51572 0x94450687e082ab 0x1bf43ee80131572) (w 0x225400e8cdf067e 0x1fc435a81551d82 0x1ad40098ab906fa 0x1ca42dc8af883af))) (q (q (w 0x33543db87bf0e3e 0x121427682e90176 0x337c3d68f37051a 0x7423d87dd0d62) (w 0x1a0c0098ab90dfa 0x75c01488950c32 0x1fc435a81551d82 0x98e36f87f083af)) (q (w 0x554760889503ae 0x3f476041d78d6a 0x55635a889502aa 0x1b440aa8c0719bd) (w 0x2ae40eb864706ee 0xa20aac6b50026 0x55446441d78d62 0xe2e23d868c86cb)))) (q (q (q (w 0xd921e5c5db06c9 0x17a45a743658bba 0x11e421f8bc287a3 0x2e6435e440b80d2) (w 0x11b61bd8d7c887f 0x349a237c5770f8d 0xf8c20744818aea 0x58e0a58162881f)) (q (w 0x1a94121c1f30485 0x131623d85050d1a 0x1eb444a86190fe2 0xf2c760815506ca) (w 0x3b0444a82630d6a 0x19aa131c6b50796 0x1a3434181f3046a 0x1b7c23d87230d4a))) (q (q (w 0x186413184fd0fe2 0x1ad41e58ec102aa 0x5561b287ad112a 0x24ba0f9c61503ad) (w 0x73c07242358dfa 0x3062072c8ad061a 0x98e6ce80290312 0x2ca1b2c0bb12c5)) (q (w 0x9bc6b240b38a52 0xddc62789c28997 0x28d45034569851a 0x178a2f4c4fb0b3f) (w 0x15dc64886a3162a 0x13ec56084d70aea 0x2f4449145e3994e 0x20ac3ba8a5d0fc6)))))) (q (q (q (q (q (w 0xa44d88dd1105a 0x7dc43a808d065e 0x199c0e681191a86 0x15746898a071462) (w 0x36344ff83930862 0x1ac791836905ea 0x178c1d883cf00d2 0x124465380af1876)) (q (w 0x284436d804909f6 0x320425b408d8bd2 0x152c4ff8ccf1812 0x284404685870a8e) (w 0x692046c4fb0bd2 0x1c3448c41cd8392 0x1a8c282891885eb 0x13245b486d08727))) (q (q (w 0x1e043bf8761105a 0x245c3588029185a 0x34c241847d0f5e 0x24341c9891109ce) (w 0x246437e8bbc8863 0x209a218c4311226 0xe4c63144c98a52 0xe4c17a891e8727)) (q (w 0x23cc58b8431122a 0x2edc1888a5f121a 0x9a4576868685eb 0xb5433d85d48727) (w 0x10c618e83eb082a 0x178e0cf8a31120d 0x170415845e98b8a 0x17a41db84b7015e)))) (q (q (q (w 0x1ba441087e70eea 0x169428082f902aa 0x17a674189a5133a 0x10ec38b8cdd1845) (w 0xde432a875c8cf7 0x84213ac2f704ea 0xf6a0e2c08b038a 0x640ed42118662)) (q (w 0x1ade46686ad119a 0x23340ed807b03e6 0x240203dc4fb09ee 0x263c35b89550bf6) (w 0x13dc27e84fb00f6 0x846057821080f7 0x1ade4978bfd138d 0xdba386c43b0af1))) (q (q (w 0x19244c1436f81a2 0xdac3d74723930a 0x30e442c47318192 0x1d7627d8bfc8e8f) (w 0x2d9460147798d3a 0x376c0ee8ad30c22 0x25dc2b0898d008a 0x1c8c324869f0ef2)) (q (w 0x1b6c5fe47798d52 0xf4c5b947798ef2 0x1f1e2fd8e988f5b 0x1de44d083491a8d) (w 0x5cc2bc47dd8c92 0x18b4317857f1936 0xb340eb457f8cde 0x3482317c1df015e))))) (q (q (q (q (w 0x8ba337c37b02e6 0x1cb40cd80070416 0x1d7c1bb83710c22 0x26403c89bb165a) (w 0x14b4337852f0af2 0x32242bf862f0e46 0x208441287750df6 0x193c60183490fba)) (q (w 0x238c43588ab0c9a 0x1a8c17187791342 0x66e324898d0a02 0x15e45a3852d0315) (w 0x2cb41cd8c9b06ea 0x260c3588b468317 0x82e316852d0d76 0x238c435870d0a69))) (q (q (w 0x15fe1a68d46845f 0x8bc317c34b18cd 0x2974153820b0afe 0x9f40c587910f1e) (w 0xc3c4998dc5120a 0x1934327819b0616 0xb8c24a87791342 0x19244c685010d46)) (q (w 0x1a8c1878eec8317 0x66e324898d0a02 0x2b9c105c0e91a41 0x17c430883770b26) (w 0x300c6f688250df6 0x1a8c171818b0336 0x238c43588ab0a02 0x19244c687791342)))) (q (q (q (w 0x28c43dd89da8317 0x1ee449988210d26 0xd2417c859314c2 0x2ec471886b1156) (w 0x19243bc89a1120a 0x300c2f8818b1d1a 0xb3417e89048337 0x1ac40148d43018e)) (q (w 0x2ec0cd85291306 0x19243bc89a11806 0x26ea0cdc18b1d1a 0x9f43c9801506ea) (w 0x97c4bb40158602 0x2c24059856112b2 0x1ac431685310e46 0x326c59680290af2))) (q (q (w 0xc0413e8375044a 0x543bf81b50f76 0x26840c58e8d1b8a 0x22ac43588e30ef2) (w 0x66c499864f0c9a 0x75a059cd690c92 0x159c0678983185a 0x6d43178578836b)) (q (w 0xa9c13b8ce31b96 0x2cc3c8878f14ba 0x24cc6e280150efe 0x21ac455864d0c9e) (w 0x3a343bc89a111c6 0x5632483010316 0x2ce23f8a230fa5 0x5453285050f8d))))))) (q (q (q (q (q (q (w 0x56324898d0336 0x31c58585290e45 0x241451a850509f6 0x62c746819b002a) (w 0x19243bc89a1131a 0xa842f48310802b 0x1ad434e86e50692 0x3bba0c5c0150d46)) (q (w 0x5fc0e085690e96 0xab44bc80b70eea 0x36fc3958593044e 0x62c0ee830d126a) (w 0x22bc6b485c70d46 0x267432a88e710de 0x2de00a82f90692 0x5405b8501131d))) (q (q (w 0x62e53e8934816f 0x1ba20cdc50117f9 0x2674014833905a2 0x2dc6018a65126a) (w 0x1ac46b4819b002a 0xb3c62184cc836b 0x343c416877f00ee 0x6d4391848b0ac2)) (q (w 0x1a8c171864701a6 0x29946df89351ad2 0x5405b8c030336 0x25e43a4808c836b) (w 0x66c34e86e5036a 0x546b480b71806 0x29dc50340b78d6a 0x35a432385cf07ca)))) (q (q (q (w 0x22c75e8a068337 0x263c282804907ea 0x35a40cd8a650616 0x35a432385cf002a) (w 0x66c7598e688337 0x281a0cdcd6914ca 0x1a8a0dacd6904be 0x6d60da830f0eba)) (q (w 0x7064ce85a51755 0x1c8c42c8b6f178d 0x1ad46a181c10d62 0x34c05b8e8d09c6) (w 0x66c49a81b512f2 0x13742f1419b802a 0x1eec3ba84a5022e 0x12142948cff1042))) (q (q (w 0xd244a486b10e46 0x21bc45784711082 0x300c05d86b511ce 0x2dc74680150336) (w 0x1a7c1868772816f 0x26945fe80450db6 0x2ff20cdc015016e 0x18245fe41b599fa)) (q (w 0x5405b89a509ba 0x2dc0da89a4845f 0x30b415441b5802a 0x263c36d869f05c6) (w 0x34c26387c90f06 0x1584245819b126a 0x2dc4d286a90e46 0x8bc00a81b512f2))))) (q (q (q (q (w 0x66e2dd84b6802b 0x25444be882712c1 0x312c6d687c2836b 0x34406689bc845f) (w 0xb4600485168553 0xdd61bb8a271b75 0x15fe04580870b01 0x16ee23c85471785)) (q (w 0x33521edc0af07b5 0x109a108ccff0422 0x29922f1c28900d6 0x25820dbca7d036e) (w 0x36fc21445e996fe 0x112e2258f2a8853 0x3b616780ed0951 0x18b649a8b3d12f1))) (q (q (w 0x25a20a3c147178d 0x2e4a317c96b1652 0x15845ef46498d5a 0x2cf40eb470d99b6) (w 0x20b426d877f1312 0x25f436880d309c6 0x75e4b78ea51272 0xa478f8b311055)) (q (w 0x111a391c1d70d62 0x20ac52e86290be2 0x1b3c22586d0888f 0x75c39184470897) (w 0x111e46a825f036e 0x1584391c6af1131 0x217c46b86648e97 0x24b479684e303c6)))) (q (q (q (w 0x11fc3a5889f1e56 0x2f1c22f41e390f2 0x78c4158a5d0c52 0x26220f1cd350ea2) (w 0x3a9449c897d1802 0x97c0db8d3503c6 0x193c00a864711aa 0x5435684470c9a)) (q (w 0x1ab40e041e3888e 0x78c0e0c4290d62 0x78e46a81b704be 0x2ab418e816b002d) (w 0xcfc1478cd8802f 0x3acc2a088c284bf 0xa3c157819f1176 0x12541108093067e))) (q (q (w 0x235c12f88eb0176 0x29745778a210a52 0x10a62ed87a684bf 0x29740f086ad0795) (w 0x19962dc81e0888f 0x122c4698bcd194d 0xa3c50286650f32 0x236c510825f119e)) (q (w 0x111e52e844711ae 0x111a332c5f31195 0x144c3cc444785f6 0x8223aec5a30e97) (w 0x235c28984690eb6 0xf2c2dc87990d5a 0x29740f086bd0dd2 0x66443d883b0f0e)))))) (q (q (q (q (q (w 0x111c057804d055e 0x111e510833f051e 0x235a3adca5d1899 0x234c68788db03be) (w 0xbe415541df966e 0xa9c0ef80af0ee7 0x29841cf85250f1e 0x297419f828f06e2)) (q (w 0x23ac04a80931442 0x77e12f88cf088e 0x18a4457848f12f1 0xbe450281810b72) (w 0x1c2c0578525166e 0x28846fd87730046 0xa3c61881df067e 0x1e1c1b886ef0246))) (q (q (w 0x29744e18a61086a 0xe7e52a896a84bf 0x288419f825f138a 0x3a1a12fca5d051e) (w 0xfd2223ca21067e 0x7b4789859b1452 0x1a0c14486df11e2 0x1ac109843704c2)) (q (w 0x1ab41da84271796 0x19746378be10c2e 0x24ba109c6b5062e 0x1dfc35184dd087a) (w 0x986450882d00ee 0x1e343858181091d 0xb8c1918a050de6 0x77c510833f04c2)))) (q (q (q (w 0x10d46fd828f1862 0xdc437781231386 0x1dfc52e8a610f0e 0x2cfa130c8a1105a) (w 0x2e4c4b98261192e 0x37ec0ff81550426 0x270c30c878706e2 0x1bf412f8a5d14c2)) (q (w 0x98612f8317117a 0xc5c268875d1b61 0x984510828f0542 0x97c0aa82130dde) (w 0x1e1c1b88dfb03fe 0x297453089c30c32 0x12d41718b6c84c3 0x1ab413043238d46))) (q (q (w 0x98652e89c302aa 0x8842d1874b12c5 0x111c109826112ce 0x1bbc0ff825f02aa) (w 0xdc453086191bf6 0x1e1c52e828f1386 0xa8405d8dd28427 0xcfc14782ab140a)) (q (w 0x7c675081f084bf 0x98645988731379 0x268a10ec21d1bf5 0x1f643ad821305fe) (w 0x38321daca21067e 0xbfc05888b31982 0x1f6410981df0f32 0x4ac0f084350046))))) (q (q (q (q (w 0xcfc1578a5d0d7a 0x261a058ca21051e 0x28921fac5130d5a 0x14d42858991194e) (w 0xfd41938bc10cae 0x242461488f11332 0xbf4459896d126e 0xbfc17480f901d6)) (q (w 0x1e1c0aa80b10936 0x8c3ec821303be 0x78421a83b5015e 0x297435e812b0a4a) (w 0x2884147833f055e 0x1d40a7821c8163 0x1ba410480a5021e 0x1bdc39e8787051e))) (q (q (w 0x77c01287130ebe 0x8ac19f86bd086a 0x144c0588a5d03c2 0x60409185b90f32) (w 0xa3c1b88dfb0dde 0xcfc35e80b10f0e 0x12ca052ca5d03c2 0x13e433440b1876e)) (q (w 0x53e06087b28257 0x2a4a0c0c6ad0265 0x1c4a0f0c06d18ea 0x1af435c834d0c62) (w 0x14bc2968712843b 0xbfc383421d843a 0x26245b9897c8457 0x227c081889a855f)))) (q (q (q (w 0x175c68c82dc85d3 0xfd60538c16876b 0xfd421bc5f111cd 0x185c21c863687eb) (w 0x79a21cc65d0d5a 0x67c04a809105ee 0x77c35788c683cf 0x31bc0d981e70ea6)) (q (w 0x10dc45f83f511de 0x79c07e843683cf 0x79e60b83f511de 0xd2417b884d1d01) (w 0x10de35888d687eb 0x23bc07e83f5117d 0x29c477861f014e 0x12c2bc85f111ce))) (q (q (w 0x13c037807100e6 0x79e60b81e7009a 0x1e9a1fac3c90961 0x12c02781e70bbe) (w 0x1bc038804d00e6 0x10f61a48e8083cf 0x239a223c5d90f4d 0x328c15e448f8bda)) (q (w 0x2bc25a8c73057e 0x381c3c9872f01f6 0x72c1b58a3d0192 0x120400888c519f2) (w 0x233c46588d308de 0x13bc27884e911b6 0xc14048809309ba 0x126e0f388bb0612))))))))) (q (q (q (q (q (q (q (q (w 0x32470387770201 0x33e40e5836b147a 0x22ec04880930022 0x40624d830503ce) (w 0x5a40808cc5091d 0x22ec0e78d1514d2 0x12c026842903ce 0x1cc038806f009e)) (q (w 0x2bc63941018cca 0x1dd40ef82ab11de 0x3a0414787930f22 0x40445f83050666) (w 0x1aac477416991b6 0x329a0efc8bf087a 0x18144778a610a4a 0x1cbc52e80fb015e))) (q (q (w 0x3240ef87930f22 0x5a4463838705c2 0x120423780110396 0x13bc27888cf1196) (w 0x79c45d80910126 0x236c08088bf060a 0x13a446940fb89ba 0x73c21440fb81f6)) (q (w 0x12c02781e71176 0x1bc038804d00e6 0x24c5b882e08203 0xe841b581010122) (w 0x204c40a86710df6 0x25404980fb0d32 0x2f243684091860a 0x230c18283771c0e)))) (q (q (q (w 0x176c46f81bf0122 0x24c1bb83a081f7 0x2444618305012a 0x13041fc88d28203) (w 0x1a6407880c90aba 0x1dfc54682a7059e 0x4041bb87930f1e 0x6cc04888c3060a)) (q (w 0x237c2f988cb01f6 0x236a048c8db0bb6 0x1dfc37088d319fa 0xddc14683a10f26) (w 0xc3c18688bf1186 0x23ac04a809305c6 0x2560f388bb0122 0x29da07dc5ef1195))) (q (q (w 0x1f3446d410184ca 0x25604888eb012a 0x230c04a886d11dd 0x13ec51a88bf1462) (w 0x23ac0f388bb11b6 0xb9416541698122 0x1ac40648d77037f 0x5a429488d70fca)) (q (w 0x22fc04a88ef0126 0x13ec51888c3146a 0x23ac0f388bb11b6 0x1abc47141698122) (w 0x15a421e85590c3a 0x233c37e811911ce 0x230c45f828d02d2 0x236c27d8a31146a))))) (q (q (q (q (w 0x79c45d809111d6 0x10da0b4c09511de 0x84c15388c71a1e 0xb9469087910f1e) (w 0x244475809306ee 0x5a4469809511de 0x2b640808d088127 0x236c28286df0092)) (q (w 0xc3451881cf0d3e 0x24447580931186 0x3ea049c1e71176 0x11544738a350a0a) (w 0x79c45d8093117e 0x24e46d809111d6 0x1cc025804f088e 0x3ee0378071009a))) (q (q (w 0x239a080c5d911cd 0x24447580fb1416 0x24450588ea81f7 0x14a440141018202) (w 0x140428288cf1196 0x244475856101f6 0x24c3d3816911a6 0x134039804b009e)) (q (w 0x254477806f00e2 0x1404080409591b6 0x25446b822111b6 0x24447580930f4e) (w 0x13c037807100e6 0x20a2025c04d0096 0x2e8a026c8dd1d6e 0x1c1449c404f8a62)))) (q (q (q (w 0x1c6448897c80df 0x1ce4c280a7130d 0x35644a884eb12c1 0x96c1628c7c8123) (w 0x35415383b30da6 0x24e02580031492 0x22ba04ac29711c1 0x1bf411040d58bb2)) (q (w 0x3ee2e388a301aa 0x3ec080c5db1165 0x1a94121868a81f7 0x1774449850508f6) (w 0x191c32588af0dbe 0x12f417484bd0b8e 0x15842668077105a 0x3ec44f848b006a))) (q (q (w 0x3ee08088a30072 0x40406a86df1145 0x177452c889281ab 0x40406a80fb1136) (w 0x222c3de888681ab 0x3ee01a8a31146a 0x3ec080c5f11105 0x22bc45b80fb8c52)) (q (w 0x228c36f86db09f6 0x77e2f788ae82d3 0x1dea0f3c5f71105 0x46444b828d09da) (w 0x3acc4438a111116 0xdc019803515a6 0x229c0b48a591126 0x296444981e701aa)))))) (q (q (q (q (q (w 0x11540ef416982d2 0x2ec44385f71106 0xcc01a83c30b06 0x137c24180d5114e) (w 0x79e0b4889b112e 0x354453803f03bd 0x221a0efc1e705c6 0x77e0f381df05f2)) (q (w 0x77c45786fd1145 0x18a445741df8bde 0x22dc44382571386 0x228c282860914ca) (w 0x79e40d81df1126 0x1d8429a849d1721 0x49c11484350556 0xd240df87810ac2))) (q (q (w 0x29844e1828d05ca 0xd441a81591716 0x1dc43c7881b006e 0x6fe02583771136) (w 0x7451a8101115d 0x182445b81bf110e 0x77c44981690a0a 0x79c44580d5114e)) (q (w 0x138c5c8401d9146 0x226c00e8003112e 0x3ec457401d82d2 0x182445b801d0dfa) (w 0x228c0ef88930a0a 0x742f988b2803b 0x4062f9889281f7 0x220c0b4c01d181d)))) (q (q (q (w 0xd427785ae837f 0x77e00e88b30066 0x2e420f3c66319e1 0x74459889b09c2) (w 0x9961bb809c8487 0x992162c5770cc5 0x2724165c037006a 0x13bc18286991012)) (q (w 0xba600e88b3112e 0xed42ba86631d2d 0x224c1f589c11a56 0x29a468a80e101f6) (w 0xba444581cf0612 0x19c412181df110e 0x228c40488130006 0x220c27783050d32))) (q (q (w 0x354453889702d2 0x229a07dc01d1166 0x31fa0b4c0d51366 0x2dcc07f889f015e) (w 0x202440980030ce2 0x13a4451869909fe 0xcc01a8039060a 0x226c00e88b301f6)) (q (w 0x23c4009403382d2 0x22cc01981008027 0xf2a019c1bf003a 0x29c435c888f0d5e) (w 0x74459877d14ba 0xdc01a852504ca 0x7445980331116 0xcc165888a806b))))) (q (q (q (q (w 0x1b0201bc01d1166 0x224c00b83eb1672 0x1374278889b096a 0x205401cc6990e0e) (w 0x229c01a80370f06 0x222c17888a301aa 0x3ec00e88b30066 0x35401c88a6806b)) (q (w 0x222c17888a30a92 0x22dc00e88b30066 0x1e0c40a80fb006a 0x119c341401d806e) (w 0x2614294896a8067 0xde0b3832e806b 0x252c4cc845b126d 0x3566c7894a8073))) (q (q (w 0x139c245856105e5 0xf3a07dc907130a 0x13fc40c40ff8816 0x3fc258410198ea) (w 0x31d440b8c8481ff 0x6fe2458cb482d3 0xae20efc5f312bd 0x312c11787c3077a)) (q (w 0x14a408185c900a6 0x14e025801d0ac2 0x1d32117c3cd0889 0x12c526424384ae) (w 0x12c3854265803a 0xb2e02589d28573 0x172174c04b0e1d 0x12c37b405d8096)))) (q (q (q (w 0x74025807885e7 0x74025871080f3 0x7402583f6876b 0x12c00e87168797) (w 0x74025832087ef 0x7402589ba8643 0x102e00e89d087f3 0x1bb2214c01d0de1)) (q (w 0x12c29a4437803a 0x12c00e8bc0887b 0x740258c2e888b 0x116e00e8a00888f) (w 0xb2247c01d17b9 0x20da016c01d0096 0x74234449b803a 0x7402587e888d3))) (q (q (w 0x7402588648983 0x12c00e872c89a3 0x7402589ca89e3 0x12c00e83068a27) (w 0x740258cdc860f 0x15e600e8cc08a6b 0x89e025801d044d 0x42e00e804b0215)) (q (w 0x8b6025801d0459 0x12ae025801d0955 0x160e00e804b1a21 0x16be025801d0df1) (w 0x210229bc04b0a6d 0x2622dcc01d0096 0x122204cc01d0096 0x27b2244c04b003a))))))) (q (q (q (q (q (q (w 0x12c73645c9803a 0x7439545d7803a 0x12c2c5461d8096 0x12c630458b803a) (w 0x12c2c94637803a 0x12c6564593803a 0x740204665803a 0x7416f40418096)) (q (w 0x741a342df8096 0x7457143478096 0x741dd46698096 0x12c0a043bb8096) (w 0xe9e00e83a68283 0x7ee00e804b03f5 0x164600e804b0b21 0x9c6025801d04e1))) (q (q (w 0xab600e804b0559 0x18fe025801d0c7d 0x1b06025801d0db1 0x19ee00e804b0cf5) (w 0x1b6600e804b10a9 0xaa600e804b0551 0x128600e804b0941 0x872130c04b04c1)) (q (w 0x74049404b8096 0x7600e80948127 0x245204ac70d0fbd 0x87642d897d0b26) (w 0x245a376c3f70571 0xddc0698aa30f5e 0x1bc620582b88ddf 0x25ca379c83f12e9)))) (q (q (q (w 0xddc3d746f78146 0xae237cc0d312fe 0x267a312c6270c4a 0x55435c4627939e) (w 0x1c2e27489748e0b 0x2502313c0150c4d 0x6c0d6470d8d56 0x81415441ad8482)) (q (w 0x30fc00842418406 0x30b2387c6ff0cc6 0x2b2388c4d70192 0x1b7c4c942d585aa) (w 0x17ac4c547138d3a 0x24042fd898e8e2f 0x1c5c4aa472b92aa 0x25442fd89788e2f))) (q (q (w 0x24bc0698f1a8e5b 0x20425a472f92e6 0x76603581d88ea7 0xa2207c4f5081d) (w 0x1dfc370475b8d5e 0x57c0ae82da8ebb 0x804360476197ae 0x18f40ad46c18406)) (q (w 0xe961d2815a8ee7 0x2ab418e866106e5 0x61c12e4373950a 0x176c4c04185830a) (w 0x14d438c83f684bb 0xd9238cc2750c4a 0x18742c989711422 0x313c0fd436590be))))) (q (q (q (q (w 0x1dde39b898483f7 0x1ee23bcc7bb0f29 0x1a4c58282e30692 0x1de44f084a512e2) (w 0x33f44bf477b8176 0x26244f089710f03 0xe5412647838ef6 0xbe405d800d00c2)) (q (w 0xe5636d897e801b 0x25c4006892d1692 0x272439a87290f02 0x26243c187b70f7e) (w 0x17bc039400d8ef6 0x254c2aa87791312 0x3605d8697001a 0x26242c98a311259))) (q (q (w 0x138c4b8897f19fa 0x217c05d800d09ba 0x1ce22a8b32801b 0x3448b85ef130a) (w 0x28d4282897e8aab 0x3448b855512a6 0x258c75b8412801b 0x254c0398985001a)) (q (w 0x1ce00689631d6e 0x13dc24888510aad 0x164c10587bc8aab 0x28c417c892d1e56) (w 0x209437d897f0a02 0x258c42f86290eee 0x26140398917001a 0x1cc1ca898880e7)))) (q (q (q (w 0x1cc36f897e80e7 0x1a74280897e80e7 0x36006896300e6 0x27f4067842f0db1) (w 0x3cac1a48bef0f7a 0x28d45188917125a 0x1b6c4c289890c52 0x25fc2808a2d0dbe)) (q (w 0x33e2c9892c80e7 0x1a9430c830d17dd 0x17744a98505098a 0x2b4c48b85c7097a) (w 0x26242ec89850dbe 0x82e039800d1e26 0x1ec352830d019d 0x245c05d820b12e2))) (q (q (w 0x17644c286df15a6 0x3c4c4c4896310be 0x24b2067c073001a 0x1b7c4c48a3106ca) (w 0x245c039800d1e26 0x82e067898108aa 0x1240728aa31259 0x82c03d850512e2)) (q (w 0x26244b18455122e 0x2604039800d1e26 0xdac36c407b819e 0x24b47428c6b085e) (w 0x45c126866f005a 0x258c29982f9197e 0x1eec1a480cf1302 0x206c15388210eea)))))) (q (q (q (q (q (w 0x344e288250df6 0x1ec4c2898900e6 0x28d42828412819f 0x3478980cf122e) (w 0x3603d898500e6 0xf0c635828d0845 0x254c4b88917125a 0x31ec27d8ad3061a)) (q (w 0x258c36d87cd0c12 0x364bf800d00e6 0x23fc2fb825712a5 0x9f442e4073801a) (w 0x1cc4c2407b8c52 0x36006897f08be 0x33e47f80739762 0x3961f484730829))) (q (q (w 0x2c2105c5530339 0x2d2a1b2c525015e 0x15ec54b43958bda 0x263a1f4caad07d6) (w 0x1ac45c944138c52 0x108e324898c882b 0x1054014841315b5 0x104e21185ff002a)) (q (w 0x117e416877f0e5d 0x17fc22f811b0da1 0x1054014837115a6 0x7ca20acb491726) (w 0x25520f9c4150542 0x262c11085030bd6 0x7cc48c869d01fa 0x2e4c20a89010826)))) (q (q (q (w 0x19f453b41f38846 0x2a0a209c30d1496 0x104c20ac98b090e 0x1ab464b8049131a) (w 0x1ac401483710672 0x104e0f986b50dca 0x104c0ed88f10031 0x76e0f986b50dca)) (q (w 0x1ad437288ad0c29 0x76c358802903e6 0xa41b88339082a 0x1ab44c641db8d62) (w 0x1ab45ff41db83b6 0x3f44c581b9058e 0x1b9448082ed0c2a 0xa541b881f30d6a))) (q (q (w 0x1ac401481db125e 0x55408d8ada8373 0x1ac401486ad131a 0x2f4378411b8372) (w 0x46c5c940b5816a 0x6e63ac83f88237 0xa20edc2671dc9 0x4ac11041f38666)) (q (w 0x5426d800c8257 0x7ca133c6af0d62 0xcf406383230d5e 0x28844168d0f0a8a) (w 0xa34030877d0efe 0x28c449189391d4a 0x264c280897d146a 0x2c1a030c9a51bd2))))) (q (q (q (q (w 0x31e1bf8aad0b12 0x18420c81050119 0x1bf44c940619182 0x14d415c406180c2) (w 0x129c51b8a5283e7 0x3cc40068507090a 0xa841778ea509da 0x25bc49c828d0176)) (q (w 0x1b62191c95f00c2 0x27f4217854102e6 0x1c4c19989a504a2 0xc8c28586b10052) (w 0x3a94030896f0176 0x28d43ff42519272 0x18412889230182 0x1eba128c95f0e66))) (q (q (w 0x24e44be80d31d4a 0xcf635680dc8647 0x18427d83231312 0x37844c9825109ba) (w 0x3acc399425192be 0x9446c4890b12be 0x10ec12d83f884a3 0x3ac07483a08647)) (q (w 0x1cfc0c28665094e 0xfe42bc864f06f2 0x1eec05980cd0132 0x26944b788770572) (w 0x1bec41780611ac6 0x20b403b88591066 0x146204cc97d001a 0x1eec29584a5023e)))) (q (q (q (w 0x3ae415878b105a 0x6161e2852715b9 0x3c4c6f48e5f1245 0x129c152cadd054a) (w 0x21f41ef83bd0b4e 0xfec3d280990c56 0x1dc15789a504a2 0x6146b1807101d6)) (q (w 0x25f4006882d0f76 0xe9a04cc06112de 0x1c1de85a7054a 0x9444b78877000a) (w 0x1eec4be80611ac6 0x19d2002c077055e 0x1e8c3da8abf012e 0x21f44cd800507be))) (q (q (w 0x264165862b04f6 0x269412883fb10ee 0xabc1e9882f0f82 0x358c03880eb00ee) (w 0x3441687bb030a 0x16030896f12fa 0x37a40308eb303ad 0x1432683dd1336)) (q (w 0x26944168077055e 0x1abc00a400592fa 0x344508103129a 0x25bc2718004800f) (w 0x1c44be800700c2 0xcf40f18262800b 0x1412880078d62 0x2ea4284400580c2)))))))) (q (q (q (q (q (q (w 0x1fec4cd40718b46 0x3a9414682e500e2 0x4ac00684851272 0x28d4491806112de) (w 0x94400284fd0ffe 0x1427e87ff1462 0x1b9452c406184a2 0x944002806100e3)) (q (w 0x1412b8992800b 0x116022800584a2 0x107c20d82010de1 0x1b5c2b383f880c3) (w 0x25e14e831f086e 0x111c1fc85671541 0xb2c29583188133 0x25c38f87b70132))) (q (q (w 0x106c10182050402 0x1834307841d083e 0x32458186d6812f 0x13ec56084d70aba) (w 0x3ae35580048133 0x25ac1cf848514d9 0x122c2b08aa0830b 0x16940c2808d12f2)) (q (w 0x54354899d001a 0x1402286a7014e 0xa4199828f06e2 0xff447c418581d6) (w 0x94667e8e7e83af 0x20b434f875d0c21 0x2a7c687833b0b4a 0xdc436d80a704a2)))) (q (q (q (w 0x1a9c354800d051e 0x1402281850052 0x3ec49a418581d6 0x1a8454a8979061e) (w 0x256c2a485010772 0x3ee36d86a9014e 0x25e42b083c10315 0x13b4354800d090a)) (q (w 0x3ec4b58cfd014e 0x1b6c053891f12b6 0x3ac0148045000a 0x2b4c42940fb830a) (w 0x3ec2f789110db6 0x1160028045030a 0x1ad4060814f0cbd 0x61659f80fb892a))) (q (q (w 0x320c5c2131759 0xa2088c4950222 0x27ac08886b10b72 0x12540c2891908c2) (w 0x62c48c411190c6 0x46c35880c10052 0x1f448c4185892a 0x61400684950182)) (q (w 0x2a9a0c2c97309c6 0x34c3dd892f07b6 0x136c48c8331105a 0x25cc03e8b1f0206) (w 0x1254466800d0236 0x61424a82211a66 0x94637c892e8317 0x1dc1d785cb1895))))) (q (q (q (q (w 0xc2c029882d1056 0x34cc03e891904a2 0x233400680a90236 0x62c4b984950442) (w 0x164a029c1851316 0x24bc43182a113d6 0x12540608e2a80fb 0x2c1403e8919061e)) (q (w 0x45a03ec11100a6 0x20843ba80a9833e 0xc2c48c800d032e 0x1f45188901160a) (w 0x1f6088805309fa 0x14c03e81050441 0x442029c111092a 0x14c35a8495000e))) (q (q (w 0x44435a8070800f 0x278c497407180a6 0x17c44808a351462 0x14c4c780710236) (w 0x342428495119a 0x3a2c48c4071800e 0x23340388a1f01f6 0x18a40888495000e)) (q (w 0x14c4ef8053131e 0x14e3578154800f 0xfe2038c41f0039 0x1c1203ec10f149e) (w 0x432060c0151632 0x39c207dc0a1023e 0x1cfc3ca410f861a 0x28d465b81e28223)))) (q (q (q (w 0x41446a41858a0a 0x28c41268c0c8317 0xa341bb8e6284a3 0x20843ba825084c7) (w 0xd0c46e8a610692 0x3429485050316 0x125400381850d62 0x6160038cb70d6a)) (q (w 0x278408b819f11f9 0x298441087bb0eea 0x62e51a81e2822f 0x1d442b086af0181) (w 0x946358800d0a52 0x14a41288117123d 0x14140c586b1001a 0x1ad424a818504ae))) (q (q (w 0x1de44f04117800e 0x2782128c979123e 0x934495427b8a52 0x9361a4827b1462) (w 0x1254518862917f5 0x9ee006852904a2 0x1dd413d824d0019 0x94439b88210f76)) (q (w 0x1ac40068529022e 0x14140c282570316 0x45e35a8495000e 0x16e20c2c1890051) (w 0x46467d424d90de 0xa3c05d8a310c52 0x369c0148185049a 0x1c282818b022e)))))) (q (q (w 0x23ca126c6b5092a 0x158403d800d067a 0xdc43518a5105c6 0x93448f89150c52) (w 0x62c08b80291b4e 0x1ad424a80070a0a 0x26c4529890c849b 0x319451883710232)) (w 0x369c67f8a5d0052 0x1ad4282818b022e 0x1254126812b001a 0x251800e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,188421),(1,3383639),(2,16913473660),(3,136904231067733),(4,30830375736082308503060484),(5,139101912670389),(6,16711893082),(7,1387139475112747028),(8,13825851550),(9,8892371075658582827117),(10,136905305702511),(11,8523364153085176234147),(12,1121524965579645097),(14,1787965339641208836),(15,4612100382032457539620),(16,153937533927429),(20,16711630906),(21,1071983718196240553),(22,3136257270044453732370),(23,1720437187243892823),(24,1711436585058869325),(25,9445818463006825775311),(26,8855419056655973613661),(27,8228103644170304176287),(28,74961887156150509528399954),(29,136903023509662),(30,873798943896756375),(31,1121528813870055605),(32,31608786783900062795211986698515546932835359506450),(34,16711950460),(35,1376393),(36,1638537),(37,14943574136288721600516),(38,75264487744111070335795252),(39,12544348968460132958285),(40,16107651130),(41,12550381677),(42,819721658540924933),(46,1842014031989407748),(47,1067474619869798548),(48,2170443155347414701820859834843140),(49,1697925783156621341),(50,230905831325749),(54,13691617436),(55,5111662451146229269950502716194870),(56,119989835609852520901795844),(57,14630469673),(59,3449175),(60,222656339492894),(61,4612194959274168221737),(62,27203708840586732533669906),(63,11216124833512066236456),(64,959373385405841557),(65,131956026056794),(66,1022604365621904311788442796094),(70,9187559536327413899464),(71,107214464581781),(72,963886881912594521),(73,8376934776210613824380403431227396),(74,1080990369037598815),(75,4259935080065726246156995236696253790293549060),(76,5050877129314012567056124928778290),(77,11437233557519181594646),(78,11437526295343385591830),(79,792373507637275007030577659936),(81,1396239042270904407),(82,229256563482677),(83,16980582641),(84,1387177410411536425),(85,102265051635863),(86,873787398487720084),(88,990910679572709445),(89,48384350765087),(90,210472778704296257388619669508),(91,1121528264315084911),(92,37783396371386501377228829),(95,959373384130732181),(96,9187559541269175451740),(98,72544035498875515782807605),(99,75264487748615772428640392),(103,14631108698),(106,1116994974384062515),(108,409875950441381950),(109,126458468565082),(110,1121524964774281385),(111,968380584794800279),(113,873801142920011931),(114,8892371093803075444872),(115,9335137992517187444937),(117,16711639164),(118,462835528463515038355910204440691402530854),(119,15503056935),(120,25636356151),(125,1270046982769172501),(126,1121528813870030973),(127,633898146196772226004999012546),(128,1013427027637084332),(129,210014103625815),(130,136904701567177),(133,225328059175747842285173432324),(135,9298280541413258485929),(136,4612127421773908451378),(137,7158160948402228273300),(139,1121506820684226645),(140,12215287865),(141,1121519466879885407),(148,841895944026646574139248672797),(149,9187491979034468450505),(151,15975294745731460735002),(152,1319067),(153,1121524965176991913),(154,1724932538856071221),(156,101167217778846),(157,9445746397715736690846),(159,76472528052456169122873526),(160,1769956439092584452),(163,1724947384008138837),(165,25635856415),(166,3121493),(167,76171514154725018816651433),(170,15704498285),(172,170427993727014),(173,9335137998564702724284),(176,123710025162926),(177,63477127922504297561801359015194984479),(180,8301994212053134778540),(183,128658297323631),(188,10805821596),(189,762600988545306953025147281458),(191,11363464596172608692259),(192,136904298946729),(193,1342104577746755623),(194,1121528261094211637),(196,131952670105653),(197,76171514195253017416638645),(198,1139547609352544425),(203,1711436583985127477),(205,8154433775210545561748),(206,139104396091548),(209,10773132750418941878306),(210,779215655409049736),(214,130305215496357),(215,98967590576290),(216,8818354411384903893155),(218,5111697122537482735754535563346002),(219,9298280541411714982069),(220,164382223220766),(223,409875950441291831),(224,1080981572541661296),(225,563009331009085466),(226,6899870506421901877406),(230,1040426633021120648),(233,132506654728355),(235,102766074121524435816456232),(236,1135030266232520877),(237,100067035119783),(239,138551887888505),(240,8302007727800288903324),(241,76171514195250817655021736),(243,1085494517279678622),(248,15503974591),(249,33551639439835496391606276),(252,1085494517078212766),(253,338957130970386367361153736392555714985988),(254,77380144857963514052419753),(260,6369414459848786694579663816376346),(261,1139543212782493909),(264,7708157523876733414248788852932693),(265,1878137942200246325),(270,9298122882431689613332),(271,16644964472),(272,136904634491092),(273,1441185969377484837),(274,11806479219253901189161),(275,15495828005958063661060),(276,1441211808303480877),(277,206716306907189),(278,115456548321307236879417374),(279,71334740884036637108551881),(281,1013430326977437892),(282,1121528812662079542),(286,9445818464105330491560),(288,264945465421637342525537837060),(289,1121528813803282600),(291,441404446032224311),(293,1711436583582212125),(294,9187559530279159701589),(296,9187559523127233519668),(299,136905372737737),(301,25636356143),(302,126458467917914),(303,93095110286487160137121845),(304,614054530138126393590352691218),(305,1873616206670782517),(306,7017978670445036409790575547867140),(307,9187559515428169113622),(308,15503581355),(310,1080992568933204166),(312,37781219511453021240590340),(314,563008780850552873),(315,208915598581789),(319,11216124826914795126824),(320,37782326334113491792052260),(324,97318457409704),(325,3615931166605556752425),(335,14094852751771008909343),(339,3383679),(340,26297014565956549695692804),(342,4611965271844411719684),(347,4612172439626495483952),(348,1747438439814627332),(354,8892407130847639757015),(355,4058562950183015301158),(356,115463853794963155640057911),(357,1769956437951479812),(358,4612172439626495467540),(360,470967745382299402327263496606319045132292),(362,58639728370867339409965204),(367,15495828038394059333636),(372,1783467236833591300),(377,1805985234970443780),(378,100067639099444),(387,13909408043658937589764),(397,126456320434234),(398,1040449725718405270),(400,217708537167902),(401,1765621066959118414),(405,136353804877913),(410,127008090284230),(414,136903896236201),(416,25636487215),(417,127008694264009),(418,1387139475112828948),(419,762596756419363973098348118020),(429,139101912670395),(432,112712626946228),(433,563009330606391332),(434,972894623742074901),(436,138552223965364),(438,3615931166055868063782),(439,130869688371044864363855903),(441,1085494518219448521),(442,4612194985665601396789),(448,1058472919515381918),(449,14094708618988599263279),(450,14094708618988599263263),(453,9445818463006959935664),(454,1040435979809480854),(457,72846562344937013135106216),(458,131955757621337),(459,563010433809350718),(466,76473450434696951258120373),(469,11363464596172743024660),(470,1121513418693992629),(473,1860053172396662863),(474,220457316237342),(477,118779507625996565514174468),(479,11363757330148522106900),(483,11953868503918762827842),(485,224855362748446),(487,112163609419970),(488,75263897380746719300862121),(496,12027736550504854519879),(500,1040451924875976905),(502,557140120994469054656531415198),(503,56221692196620257058455640),(506,990910679573143747),(507,213860246470686),(508,215509513912350),(511,210014304919631),(512,4464535452037144838166),(517,1751936541212688388),(519,968391031833305283),(520,936859236700815528),(530,1711491016186372204),(531,8781713157804114108586),(532,1787965338231652356),(534,1459212463790161989),(535,25636511791),(536,42706337997298490546771179006967865480),(537,4612231001816760426552),(539,1769950939722170372),(540,8892393622248183341226),(541,25636331551),(542,28110846098317549125206020),(543,4612100383681993441312),(544,72846304040971588737613878),(545,15436415097),(546,23576857671343687828996100),(548,563009333357936695),(549,1720494918785745006),(550,441397847418904617),(553,132507057873052),(554,1121528813870031017),(556,207264049455166),(557,216060678782980),(562,72544367774506058138288291),(564,1787979085415464964),(566,1720550983542964255),(567,1013428677844066463),(568,9298239993620630765680),(574,100067638239284),(575,25636298783),(576,1013428127954231497),(580,4612127416274538373124),(583,1751946989861617668),(584,1121517267924459716),(585,136901614280841),(589,1765621064811290657),(592,15495828038393589571588),(597,56494056020445599944195915579765571588),(605,139103322218668),(608,562164749229097570219685738814962668101636),(612,37783101236993770375495753),(613,131405465510039),(615,64684172618651991707910194),(616,57491017589530227767376192838092308498),(632,7971749568271332052469613714358276),(646,119861130461267),(647,1076488969238864046),(649,8376912496917237589239450678476830),(656,1396163717200543799),(666,213862461562910),(667,37480131907816965250711556),(669,1387231844761026740),(671,9445818463005818855593),(678,139103053717676),(679,77380144848953016061362344),(682,623997043697225917167725805764),(684,794832768786544467825440251954),(685,596758434193022724396086067374),(687,1387177408398270500),(692,65289926922151001349087285),(703,122610177982639),(705,940872211925049781172272726020),(709,6490564214786541294169268628471812),(712,7748821340807674839994561112293380),(713,562980193548009476),(714,792373507637275007030577659933),(717,616566985277810478990073602173),(719,1121528263107739829),(726,1878057675569782834),(727,3505286745255513014302),(728,1878059873988960291),(732,562996686625349636),(733,77380144799408472895103132),(740,8539877397150623018251541990006788),(747,4611951761045529477124),(752,1860035030454779983),(753,589330793994064302261084176552),(754,131956428562473),(756,981902380738797652),(764,130857387212871),(770,1139534415213011092),(771,210012828524603),(778,123157383282747),(782,562997785868541956),(786,14315236411082597957636),(787,131957099790447),(790,11438062307270449823803),(791,72544183207936093340794964),(794,127007418998942),(795,37781219511453021240459268),(796,1121499123834806441),(799,1751961284318208030),(800,126458065264724),(801,9150409311109021220904),(802,12618253041643951898694),(815,16107962536),(817,132507192058014),(818,25692219515670119061798916),(819,129208119845033),(820,6247170344760028166065747717668868),(823,1441220603993825311),(824,3514649),(825,1004407182790541471),(828,633901773564598942791458267304),(829,1752110268949422126),(842,237501088940082),(845,8523409194030192042191),(859,14094393464882560679995),(864,264946674236744958718098243588),(868,12618253038345417015366),(876,14093717843563721900062),(880,170430141227058),(884,208915598762044),(885,210014305083451),(886,23576857594774246886965252),(887,65893098559862163232170039),(888,22972025741072761161400324),(889,11438017271274445127782),(890,9445818464107209810121),(891,1396239044149985462),(893,3547457),(894,136905372737749),(895,132506655056079),(896,206716306915383),(897,36573252940546272940818452),(898,208922913775708),(899,206716306907192),(900,1040449725718405215),(901,1035945570160394329),(902,139102851383354),(903,1085494518219202718),(904,93699720981956379061714999),(906,1914088669464338473),(907,126458871218217),(908,11419197077917472223607108049928191063691626774532),(909,132506654728361),(910,129660910084843282132140099),(911,227055728476210),(912,3187039),(913,210022492979294),(914,1531290399598616581),(915,206716306915381),(916,3547445),(917,131956429357224),(918,1080981571735568425),(920,860270548063289431),(923,208915598811228),(924,25636487227),(927,231453774987314),(928,235302065684530),(929,3252517),(931,27506309415033742660124680),(932,75264155680200847892488373),(933,15385025961370646364187),(934,15436677288),(935,199019188805706),(937,8117540287062723698850),(938,3121461),(939,3186987),(940,3219755),(941,16712032314),(944,101167351996565),(945,3514715),(946,3547451),(951,3383643),(953,9335137992516583260333),(954,3449141),(959,3449143),(962,1040435979876753583),(963,3416379),(965,3416411),(971,13909390001220465631254),(972,229254751731762),(973,3219787),(974,210014305083454),(975,3219781),(981,1040449724912836771),(982,1540340480075300951),(983,409875950441316374),(985,9298280541413258469545),(988,37782326334113491792052244),(989,3449173),(990,563009330740633622),(992,3481969),(994,15436415089),(997,37782916801080430097506354),(999,9445818464106874273960),(1002,2580789),(1003,1693479915809087576),(1007,131956832125014),(1009,208915598770235),(1011,3449189),(1013,3416427),(1015,3481963),(1017,131955757621334),(1020,25637543998),(1022,4612172457220829257748),(1024,8892393620047616409758),(1025,3800452668132514504777),(1026,3800299527601094262825),(1027,11806186455591039664169),(1030,1441184320042999840),(1031,169328750534697),(1032,1153054011261845679),(1036,8117540287063193460908),(1038,1040436529632567462),(1039,126455112409128),(1044,131956832010312),(1048,4464535452585155821623),(1052,12618117933655399260215),(1054,7047484994707095077000),(1058,72846303995926795901132951),(1060,77380144799411771899814089),(1068,1540281106246066198),(1072,123159664599129),(1076,9445854494552757960885),(1080,1067465274222354596),(1084,12215189561),(1087,136354475982937),(1088,14057499976735141609654),(1090,136354475868249),(1092,77380144857966263972634841),(1094,112162871140533),(1100,210019204644958),(1102,1711496516295147645),(1104,25636356155),(1108,131403384914083),(1110,1121528813870047413),(1112,4612172437977026674708),(1114,126458199482454),(1116,11806479191216354689072),(1122,842274297670394025),(1128,16107503719),(1130,16108011688),(1132,981897980142665818),(1134,131956831846452),(1138,1080966173539803194),(1140,77380144848957965541441710),(1144,1085496718316200105),(1146,132506923622439),(1195,126457259958374),(1236,13873068559296836042808),(1237,16644964582),(1239,1396148323769294870),(1240,102266796671027),(1243,196271215050812),(1244,11363577188362517651492),(1247,4612172439626495483942),(1248,1040455223880638665),(1249,208915598770229),(1250,208915598811189),(1251,210014103363639),(1252,3383607),(1254,918837140670292132),(1258,1053968770869878868),(1259,981901279079587892),(1263,16108011744),(1264,1531274456680013877),(1266,11437373172956122243122),(1268,131956831748208),(1269,123157382602773),(1271,16107962471),(1273,563010433741979690),(1274,563010433742094389),(1275,1630371791967707210),(1276,199019188805674),(1277,1342104578082299938),(1278,1724912746170343477),(1279,1121518367436087446),(1281,130857387237539),(1282,11363757331797856657444),(1283,16107765928),(1285,136905372737752),(1286,136905372737751),(1287,68725785722939),(1288,140754200223957),(1290,116554340130821),(1291,968391031363518614),(1292,1531273906991308805),(1294,1080992568932941990),(1296,3416373),(1300,136903493492920),(1304,136903694672041),(1305,1040424983753687203),(1306,136903694655657),(1307,3416405),(1308,32342234058941789287006258),(1309,242662847204281874212022796308),(1311,210564597612600),(1312,8892371097102147149992),(1316,12618117933655130808342),(1319,3219739),(1320,68726725263419),(1321,125736255201669285199405106),(1322,1387155418501259314),(1325,136903627808952),(1326,3416445),(1328,208915598639157),(1331,3121529),(1332,1040432131384615062),(1333,990910679573176515),(1335,990910129817329860),(1336,208915598639163),(1337,25636233278),(1338,136353670561881),(1339,130857387352233),(1341,12618253041644019048530),(1342,140754199961781),(1343,131954818580532),(1344,136354945728601),(1345,210013902397502),(1346,130857387614409),(1347,103366958029716727928602697),(1348,18611017479185178991377928238252908562),(1349,4464508416693807546400),(1350,3449209),(1356,563010433742258268),(1357,1873531533873578016),(1358,228705801322558),(1359,441402797100351538),(1360,4058725100662133604402),(1361,562997787881824309),(1362,33249076024624198285975602),(1364,1040435979809530006),(1365,1387175209643450404),(1366,1040453574143418569),(1367,136354475966553),(1368,208915598639181),(1369,1080980466922553433),(1371,27716862011),(1373,846822926480610586443203100694),(1378,963886874127425559),(1379,1013428677709832349),(1380,127006882062499),(1381,1071983718196240547),(1382,1396146674501828646),(1388,9187518980838405775496),(1389,68726859595835),(1390,12544200349672563974212),(1391,1085497266528452719),(1394,68010268698602297355395223),(1396,11363464596172608708628),(1397,1896066026497024053),(1399,1711436584052023349),(1400,122607896027295),(1401,8302025743849005645983),(1402,15705358435),(1403,131954818596918),(1405,25233924184),(1406,25233924181),(1407,12544457057050213105732),(1408,25703686229),(1410,136903627710648),(1412,563009333358198839),(1414,12080971833),(1415,968380583385489559),(1416,109963243364404),(1417,136353804779609),(1418,1040450275608477894),(1422,128656686538949),(1423,563010432869826620),(1424,126455917781044),(1427,136355549446196),(1429,9445818463005818880111),(1430,11806479219254102523949),(1431,208915598811195),(1436,1040455223477985475),(1438,170430141259831),(1439,15436873928),(1440,1396148323836420134),(1442,77380144857959665627627696),(1443,1053944575775555645),(1444,140754199961769),(1445,1080981566434181209),(1446,1135009372893061174),(1448,9298276008119837245532),(1449,12617996333166656823363),(1450,8523368656685273522371),(1452,210012559826975),(1453,1414163272303042586),(1455,126458064961577),(1456,131955623256148),(1457,210013902397534),(1459,170982447611963),(1460,15503056967),(1461,1860109798990078005),(1465,1540281106246066246),(1466,11806479191216153337904),(1467,13893099706),(1468,999917878962151625),(1469,4612231013361833705528),(1470,116561655308372),(1472,131955623403604),(1474,131956832108628),(1475,209465085984824),(1479,29621708125842119395303462),(1482,25300811835),(1483,98967321780281),(1485,102265856663610),(1486,119858042708058),(1487,117659019452502),(1488,98967321780276),(1490,16980377699),(1495,12544200351321898524740),(1497,1878054926186668085),(1498,9150431837357589463204),(1501,140754200207561),(1503,139104864895082),(1505,9445746396616225063068),(1506,481941791286378546),(1507,1711436585126027349),(1509,15503843531),(1511,8523404688231541416137),(1513,122609372487854),(1514,1878059874593038386),(1515,10805821589),(1520,132506923622598),(1521,131955623100457),(1522,116559507824724),(1523,138555109474428),(1524,1720503715549290558),(1526,11363577187812761837597),(1528,128657222557782),(1529,136355146301539),(1530,11400484201054459207700),(1531,16644964520),(1532,13423149177),(1538,128654940856372),(1540,98966516719765),(1541,12765570287955625025562),(1542,131956831862838),(1545,1878059875398467634),(1546,990910679573160136),(1548,98967321714740),(1550,1117021365884354671),(1551,229256563884085),(1555,14499546182396724600850),(1556,208915598319661),(1557,6369374840931900075437192479227932),(1558,1396148323836420118),(1561,100616455331999),(1562,206716306890805),(1563,15033761913),(1565,12080865429),(1566,1071983718196240559),(1567,130857387352239),(1568,130857387614403),(1571,72543814291112455550042248),(1576,968387181864665239),(1578,231451157504041),(1580,136353803870281),(1581,127005875413161),(1582,3121463),(1588,109963243749428),(1589,1531271707766587445),(1590,136355549347952),(1591,132506923622566),(1592,102762052371028396944760900),(1593,1139534415280119956),(1594,123709890928812),(1595,227056332455986),(1596,1693419986049638456),(1597,140754200305865),(1599,1013430327178862740),(1603,990910129817362633),(1604,1387141674337476627),(1606,11363757330148387749917),(1607,122608902586519),(1608,100066162565269),(1610,229253677752355),(1611,1121513418693992617),(1612,11363640238757300838436),(1614,1720435536902676542),(1615,76473450484242042569719976),(1619,1013430876867567764),(1620,544985588529872952),(1621,209463542431794),(1624,210012828524599),(1625,131955758268502),(1628,1035951071812714535),(1629,968378385771577503),(1631,169328817643539),(1633,136904298930313),(1634,1085494517682479270),(1635,1071983718196175017),(1636,11363464596172608782371),(1637,4464553466435654320178),(1638,1085496718316462281),(1639,1121518367436087494),(1640,96725429042773705840017453),(1642,12544348970109601751060),(1644,544982288182976562),(1645,1035947775424774239),(1648,623996741834678803559212351544),(1650,14093794414105383624759),(1651,8892393622246639657129),(1653,1693419986183954488),(1654,1878054926387961875),(1655,11363640236558076231700),(1658,14094276341596508635188),(1660,855784546662473897),(1661,37782916629923850497703956),(1663,1711436583985127484),(1664,119859250413631),(1665,12544200349672429731907),(1667,11437373172956122243110),(1668,8855265913380875321480),(1669,12684894366),(1670,309511609325692415654115082293),(1671,210012828524606),(1673,8523364145386782736542),(1674,1040435979809628329),(1677,9445818463005819003055),(1679,1071983719337189542),(1680,11806479191216153337888),(1685,1071983719337238694),(1686,102766738411480520912969796),(1688,138554572243065),(1691,138555110064252),(1694,131407344877727),(1697,138554573144173),(1699,1711499815500619836),(1700,131953878573114),(1703,8633913964753822015549),(1706,1414164371814653978),(1709,918837140468826260),(1711,824258248953856148),(1712,14094366441084967092286),(1713,1135024768069632083),(1717,1711496513744511068),(1718,1135006073419169829),(1719,128655343566911),(1720,210013902397499),(1721,138550948364351),(1723,12483739711),(1727,842274297536159913),(1728,138553901154425),(1730,841875396936855634202470318148),(1733,9150404815209196961940),(1736,242661032893111665791353634836),(1737,1387207645035118597),(1738,846777347407683748),(1739,15033909311),(1741,126456320278591),(1742,1080966177231274096),(1743,1720503715952541790),(1744,109963645616191),(1746,187475122028636),(1747,102266662002749),(1752,11364230279586041364582),(1756,136355146694762),(1760,100066833342518),(1761,842268249215500451),(1763,1720507014756221022),(1764,633898146676459625114821296296),(1766,9445818463005818847400),(1767,136351656640575),(1768,1720507014755827806),(1769,954862088324022309),(1770,846777347407683732),(1771,138554169589859),(1772,117661166674005),(1774,126457260458038),(1784,1116991672023973949),(1786,25502392365),(1787,1720507014756220990),(1790,4058770143806306730046),(1791,1053968769125048378),(1793,77380144799411771899830473),(1796,9150512907099087233144),(1799,1720477324317278260),(1801,123157786034227),(1802,963872586918969395),(1803,11806461176817845182512),(1805,1860040527677186101),(1806,11437526295343385714710),(1809,14020489368602487259222),(1811,1878054926186668087),(1812,102767992790143510034481244),(1813,15436873896),(1814,1711499812279394396),(1815,1080962874132111419),(1816,846777347407716521),(1820,93095921997267403016724516),(1821,9445818463005818986669),(1823,1053959967998795862),(1824,107214598815895),(1825,563009333357953084),(1827,99517682000020),(1833,15033761895),(1835,15033761905),(1836,1724912746103234613),(1840,13355938164705535516714),(1850,441400597942853687),(1851,136905372737720),(1854,127007419056286),(1859,1387155418501308469),(1866,62129588224062),(1869,9187519003930230595753),(1871,131955758006358),(1872,15503974607),(1873,15503597743),(1874,138550679928895),(1875,1085494517615059102),(1881,136904701305001),(1883,1121513418693976233),(1885,563000534647611412),(1886,72544072401402752723656840),(1888,1135043461243666541),(1891,128656283213930),(1892,15436677241),(1893,136352864600167),(1894,11584929111147557642266),(1895,8892159402078318698659),(1896,9445818464107209547949),(1897,16644964552),(1898,109963646017594),(1899,4464593998832300654642),(1900,14020480361403232649300),(1901,15436873849),(1904,1117009269243183173),(1908,1080981572541161561),(1912,126456051998774),(1914,900822188176105523),(1916,614074481177551579073395228692),(1921,127005942538409),(1923,119861129420883),(1926,1040432681274646551),(1929,1135030266031145053),(1935,210019204644974),(1936,210021754781790),(1941,119858981978175),(1942,981902378725490711),(1945,841875396419801814003538870292),(1947,1135035763588440154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474192 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20843ba8e870051 0x14140c58da719fe 0x934095800d0d6a 0x45c1288007092a) (w 0x24aa08bc00704ae 0x65c75d882115d6 0x1bba095c5290176 0x4ac48a890d09c6)) (q (w 0x98c57b412b8a16 0x1cdc52e811709f6 0x1ad4003849508e2 0xbd20c5c11714fe) (w 0x1ac406e80290312 0x282c0c58529001a 0x62e003849509f6 0xbd41888e770311))) (q (q (w 0x3435880dd0052 0x1254003818b0256 0x4ac356800c81bb 0x3740c5c69d09f6) (w 0x26fa0cbc0070dbe 0x1322126cadb01de 0xa4358800d13ae 0x18a408c84ed049a)) (q (w 0x24340cb847111ba 0x45c35a84951222 0x249c276806e832f 0x4ac52e84fb04c6) (w 0x344e284850a52 0x4ae08b86b5000e 0x26c431480bb1161 0x11c408c812b0d62)))) (q (q (q (w 0x4ae0cb86b5092a 0x37409586df0315 0x2bbc3ad40dd800e 0x5543dd88210257) (w 0x2ec27687fd1e66 0x20a446e84850a52 0x1ad419e8eb3001a 0x281c08b80dd092a)) (q (w 0x125412f418b822e 0x1f8c410877518d2 0xa417186ad02aa 0x2d2408b86b10d3e) (w 0x62c06e80070dbe 0x2d2408b8c68832f 0x62c06e80070dbe 0x14a40958704849b))) (q (q (w 0x2a40eb412b801a 0x4ac41087bb0eea 0x1c36f8b49022e 0x34242818b01ba) (w 0x21a2054c24d032e 0x45c05480070dbe 0x442ba813a81bb 0x62e035854e8257)) (q (w 0x2a451b8a5d0421 0x18d4134832e832f 0x37424a81c083af 0x55405b8ada8383) (w 0x37435880290d5a 0x93606987ae8423 0x14a40da806f06ee 0x3764108800d0a1a))))) (q (q (q (q (w 0x70408b86b5092a 0xce4176807a80df 0x343a0dac92b11fa 0x3745034147828e) (w 0x51c006833d022e 0x281a0a3c4950c52 0x65c3e141c1867a 0x28c447c419790b2)) (q (w 0x65c26e84df0be2 0x7040064197822e 0xdac16d80c9032e 0x37408b8495028e) (w 0x1be054806f0616 0x30440185ff0a25 0xd469685610f6e 0x2cc1e18211001a))) (q (q (w 0x120c037895b1bb2 0x32cc06e8117092a 0x2a201ac0dd022e 0x13ec08b80dd0b3e) (w 0x253a003c007006a 0x2e1436f85dd18f6 0xab201ac00712ce 0x325c046406f86ee)) (q (w 0xdd43ef80a9981a 0xa9c05b89970206 0x26540aa89c31036 0x14045058133001a) (w 0x90c4cb40b7806a 0x234205bc0b70f8a 0x2de05b874d04ae 0x371c1bb80a90129)))) (q (q (q (w 0x2dc50581331bee 0x5544e1881b054e 0x1f7a04ac0350a02 0x192c437861d03f6) (w 0xa341bb89fd0da2 0x282c5188c0d0232 0xd2401a85010542 0x2a40c4875a8153)) (q (w 0xd42808a0b012a 0x2de35780948153 0x36c41718775044d 0x23436f8b490d42) (w 0x84c4158d0f12ea 0x3405b80291b36 0xd428082a10d5a 0x2560548867012a))) (q (q (w 0x28c43e28257132d 0x2a401a8501012a 0x15744ff8cda812b 0x31fc3de80c50192) (w 0x164c4cb80af0c52 0x219c04a89311416 0x25601a85010152 0x84c518882b1131)) (q (w 0x2a615083170c2a 0x1abc0aa85690469 0x28c435182e30b36 0x1ad404a869d0dca) (w 0x5542248234816f 0x46c05480290d5e 0x1b945188349016e 0x259435a80950d3a)))))) (q (q (q (q (q (w 0x432054c095000e 0x146407d87b90526 0xc8c1908a4f08d2 0x1b4c1bd825b0692) (w 0x2de530881b0ede 0x31620d85270a2d 0x135a06ec0950089 0xfac5648b3901be)) (q (w 0x17cc4c3411789f2 0x14c41654133801a 0xb2a0a3c85f12c6 0x51c296852910ae) (w 0x62650a8468828f 0x65e4b684851825 0x2c7c08f8451016d 0x1a4c14885190a2e))) (q (q (w 0xd24140801f0562 0x24ba00fca610eaa 0x2de4948007008a 0x24e20e0c0a71819) (w 0x140c48681c10152 0x2a605b8ddd1d6e 0x81c4fc86af1265 0x123439f89b1051e)) (q (w 0x1fbc0d08199086e 0xa9c217892b1046 0x212c22d87591036 0x27144108775197e) (w 0x24341a486fd126a 0x1c4948501146a 0x10449640b7808a 0x8cc02d8b2d0e9e)))) (q (q (q (w 0xa441db83bb085a 0xd8c64685c5140a 0x1dc3f38629016e 0xfec3b788230fde) (w 0xb8c41286fb15ee 0xa9c217892b0d46 0x116c3cd879f1036 0x20843ba8cbf1096)) (q (w 0xd2437e8935138a 0x24a42808a35121a 0x62020c045000e 0x112c78f80b78d5e) (w 0x10425f873e8333 0x1dd465f884b08b6 0x24ac1ff83491042 0x5435788991362))) (q (q (w 0x271440d82a70332 0x24d42808a35121a 0x2a400389290dfa 0x10bc1ff83f9008a) (w 0x19bc40d82a71256 0x24d44e288250df6 0x243435182e30dfa 0x1c4948501146a)) (q (w 0x1bf457b8105008a 0x2a402280071252 0x24a2054c92f0083 0x29c49c8007046a) (w 0x24d40548dc08333 0x17cc49b40a98332 0x249a0ccc9270152 0x2fc03641c18be6))))) (q (q (q (q (w 0x2fe25884b5079a 0x1a1a0fdc16b15c9 0xb5c40e42118cba 0xcbc13482148467) (w 0x178421986ec842b 0x261a11ac6991012 0x2ac2128c00d0bda 0x2a3457e42578a62)) (q (w 0x344c382571042 0x342ed898684af 0x2602134c98104bf 0x17d42ed88ff11e2) (w 0x250213dc00d130e 0x2846134281972a 0xe746aa81250936 0x1e1c680856b0736))) (q (q (w 0x205437d8809054e 0xccc4058a210556 0x261c17d8941051e 0x1d9c13f42a5801a) (w 0xa061528280855b 0xa960068083130d 0x2a22157c5f312a5 0x49412481450142)) (q (w 0xe74668839b03ca 0x2aac15583251aaa 0x20cc3ba87870df6 0xa3c17d882d1056) (w 0x3dc15541258666 0x796199828f1442 0xe6c12784e90db1 0xbec0a581e50f22)))) (q (q (q (w 0x340409287390666 0x7960068987062e 0x544050811f00f9 0xaac1928d5504aa) (w 0x1e4c3c887750f0e 0x1a6203ec333051e 0x29cc03e839d03ca 0x1ce419982fb1142)) (q (w 0x261c18b8d01024a 0xa042b640a1801a 0x93c1da87db0142 0x1f41ce839b0296) (w 0x49439c88a114e6 0x344c382fb1a02 0x2861288333062e 0x245c00682fb130d))) (q (q (w 0x341788986823f 0x34541198a688297 0x176c4c0814b125a 0x47c171800d130e) (w 0x47e0068987173a 0x261a0a5ca6b0ea5 0x32420f2c00d0bfa 0x2ab418e8ca70aee)) (q (w 0x92631882ca8467 0x2602128c66d0105 0xa341c142558bce 0x9be1378bd28503) (w 0x9740e786730cc5 0xb5e0068987054a 0x198c19881ff006d 0x20c37485a50c1e))))))) (q (q (q (q (q (q (w 0x9a435589891e6e 0x20ac3f58a5d1306 0x344c38f2b0daa 0x20e16b855d0c8e) (w 0x20c152865d04b9 0x3cb2041c00d130e 0x17cc4c089530686 0xb0c1788c2d0bb6)) (q (w 0x972134c00d130e 0x245c134892d1a2a 0x20b43bf89410142 0x261c2ae80830d9e) (w 0x9bc0678647001a 0xac4c0408388ce 0x261c2fa85db11fe 0xe4423180a1801a))) (q (q (w 0x9a60b6808311b2 0x17cc4c08d2b12a5 0x9be00689870bb6 0x22c0b680830b02) (w 0x9ba134c26904d6 0x25043bf8b410366 0x157407886ab105a 0x344c382f10106)) (q (w 0x9bc0e580ce84d7 0x24b4137c1610106 0x1634343426b84d6 0x8cc12e42d78d0a) (w 0x344c386b90a4a 0x186416b42ed92c6 0x1cc47f82ed050a 0x2974099895315fa)))) (q (q (q (w 0x3c4416882b151a 0x20c2ae826f125a 0x2624006898702c2 0x245a099c2a504d6) (w 0xbec49688ff1a2a 0x344c382f10606 0x9be0aa87e284d7 0xbb60068699130d)) (q (w 0x261c09984e912e1 0x228438642f5801a 0x15741768809054e 0x972176c2f51312) (w 0x261c13482ed04d6 0x17f447f426b801a 0x24b413480db1a2a 0x1a6440482a701e2))) (q (q (w 0x4cc4b8895309ca 0x15740068987023e 0x79400988fe81b7 0x202415380f1125a) (w 0x245c4e1855d054a 0x1a644058a5d01b6 0x4cc4b8895309ca 0x9ac0068987023e)) (q (w 0x344c3895304aa 0x36e1fa87528027 0x3c1c27082770469 0x344c3897110be) (w 0x20418a41e5823e 0xb6c554816705aa 0x323c008838d05c2 0x13fc5aa80a108c6))))) (q (q (q (q (w 0x96c49681e512c6 0xa9c6fa80f108fe 0x9a4405880914ba 0x11ec006857f12e2) (w 0x9ac009825f1302 0x15740418133054a 0x4cc4b8811f0e0e 0x1c1a009c00d130e)) (q (w 0x1c1c4b84083951a 0x261c1788013155a 0x17e404240a1801a 0x1b8404e86930366) (w 0x1b443238f2d09d2 0x28440482a71392 0x2ab44b889871e56 0x258c496800d0026))) (q (q (w 0x270c62d8916810b 0x28404188208143 0x47c06788f11e6e 0x21415280e71312) (w 0x344c38aad12e2 0x261c12e89630026 0xfd405f4013801a 0x261c00982ae8107)) (q (w 0x13bc4c34013801a 0x126a042c013001a 0xe6c35e8229028e 0x58a050c39d0d76) (w 0x1c843b4856d00ea 0x1cc12b82b90596 0xd2c53980f110be 0x1bec1bb82770142)))) (q (q (q (w 0x297440482a7102a 0xbc404286991016 0x344c38013092a 0x79412c8d0680e7) (w 0xd2c03984bd16b2 0x125413b86d10142 0x2724153880b14ba 0x1a6440a86fb1012)) (q (w 0x261c1788013010a 0x1b62039c377001a 0xa5432a83851dae 0x1a9c4a08f1f1306) (w 0xddc03989890d56 0x1a6440482a71392 0x4c16182f1010a 0x33a039c00d130e))) (q (q (w 0x260c328898114ee 0x24b436886470d4e 0x45c157408580e6 0x261c57e80128143) (w 0x13e409d40bf801a 0x1aac68040cf88f6 0x2fc40482a7010a 0x45c12e40859312)) (q (w 0x1384275897112a6 0x1cc4968013130e 0x2844c040bf801a 0x1cc496897104be) (w 0x260a050c00d130e 0xecc23f859104f6 0x297415380a11bea 0x2fc34c880b1012)))))) (q (q (q (q (q (w 0x24b44c3801310be 0x21408f800d00e6 0x344c38251130a 0x54c0ab8a48801b) (w 0x1ce1f981f88027 0x10a2042c535138d 0x86c61540a18526 0x126c1cc8a4f0596)) (q (w 0x344bf40bf86e2 0x39e1438244801b 0x47e20f841b0de1 0x281a099c0291295) (w 0x1a7c34e830d0a06 0x8c01282b08277 0x28c46618ebc804b 0x18e4186810f170a))) (q (q (w 0x2d22087c005000e 0x1c08789650dbe 0x2592087c6ab000a 0x29f20a3c005000e) (w 0x65415441538dbe 0x17845a984c7003e 0x206c03b82a70ede 0x244c13a8a611042)) (q (w 0x253c273830102a6 0x215c31786df18f6 0x1c4b0896911f6 0x2d4c278832282af) (w 0x1dd403b82a70bc2 0x1c644e188211036 0x23ec42b80cd01a2 0x14bc296810f000e)))) (q (q (q (w 0x336358800d000a 0x1f0c52e87191385 0x1d1c3d788590292 0x139c02182fd019a) (w 0x215c36f8c7b129e 0x14bc087800711f6 0x1ac400686ab000a 0x25844b488fb17c6)) (q (w 0x1c2f4814702ae 0x43c35580050a1a 0x253a021c6b1001a 0x78c066c96b0bf6) (w 0x23ec021891302a6 0x1aac0a38005000e 0x1c0664043821e 0x3340828b84819b))) (q (q (w 0x10c0a384fb1416 0x1aac002800711f6 0x3062021c6af021e 0x40c4158a5d1386) (w 0x20ac60f891e819b 0x41474f8103019a 0x5435a8a07036e 0x3360aa8eb30dfa)) (q (w 0x90c02186af11aa 0x1abc021800d019a 0x33602185011462 0x22b4068c6e50275) (w 0x43e06686b50086 0x10c35a80cd01a1 0x4ee1b4821481a3 0x10c248855503b2))))) (q (q (q (q (w 0xf3c035813a828f 0x17440ea80e3028e 0x284452d84310e1e 0x10c759804709ee) (w 0x1cc01d40e39882 0x296c1c4838705a6 0x173458a403b8086 0x38c33186611976)) (q (w 0xee02184f70076 0x1aec071c3491231 0x14b41d484f08277 0x1714646832309a2) (w 0x194c2d28655003e 0x67c644848b1a1e 0x24044b9898d0692 0x46c367891910c6))) (q (q (w 0x3acc58683170076 0x20843ba87e701a2 0x4ec40d876f054e 0x334029810f0d6a) (w 0x1b3a01dc6af001a 0x4ea029c11b02de 0x20ac52e8b3f075a 0x38aa029c15500a6)) (q (w 0x1abc02984f71462 0xee066803b0086 0x3aa021c72d11f9 0x166201dc6b10076) (w 0x11742cc40538a02 0x2b143d740cd88ce 0x1c26e84fb12c2 0x192068c377008a)))) (q (q (q (w 0x187c6e9855f0eea 0x25a401d80a90542 0x2f8a032c1dd0d5e 0x196032891301fa) (w 0x2a451a80d1029d 0x1ad4358800d0076 0x15a2032c06511f6 0x1224286896509f6)) (q (w 0x244c17285a50c3e 0x1ac401d80a900ca 0x3ac357896910ae 0x3ae00380ea80cb) (w 0x34c4b9406580ca 0x24643bf809b021f 0x55409d88210232 0x1abc01d80a9000a))) (q (q (w 0xf4c08784cc8137 0x46c4b9848b0ba6 0x26c0d9882100ee 0x1abc00681550276) (w 0xec05486ab000a 0xf3a00cc6af0032 0x72474d821500d6 0xec50e80110722)) (q (w 0x26e03286fd0d5e 0x26e04d808b03ad 0x9b41e980d30999 0x33473e410f8112) (w 0x2f5c04d83b10b9e 0x8742458561021e 0x12d425880af1876 0x1dc00685010152)))))))) (q (q (q (q (q (q (q (w 0xcc43828525105a 0x1aac00281550d76 0x2dc225882b14ba 0x1abc03286fd002a) (w 0xf4200cc03b0032 0x23204dc0650076 0x19404d80b78dfa 0x99a00cc019020a)) (q (w 0xec054897301a6 0x140427b845509ba 0x660328019146a 0x1caa04dc6b10019) (w 0x19407e86e51776 0x33635580050032 0x640218065016e 0x10e03280cd0dfa))) (q (q (w 0x158402187491d3d 0x33403286fd0032 0x11ac0b880528087 0x27ea029c6750742) (w 0x24144fc804b0ebe 0xc5c029827d1086 0x20bc3e087eb002a 0x36c0be88330df6)) (q (w 0xd2c1bb80c10a4a 0x6443c85010d76 0x10c6e8882b14ba 0x33437e803b0152) (w 0x1aac00286af00ca 0x1b8403889f680a7 0x2674437897905d2 0x1dfc00a834b00a6)))) (q (q (q (w 0x297435d87eb105a 0x14bc2968dd11056 0x1abc02187490182 0x33437e803b0152) (w 0x56355800500ca 0x287400881db006d 0x542bf81f11d42 0x143a486bb0662)) (q (w 0x20ac52e850b0032 0x1bf401d80431ba2 0x1abc3558065019a 0x6403286fd140e) (w 0x140aa809b019a 0x1a8a00ac6af0d56 0x140400a80190622 0x197a01bc03b00ca))) (q (q (w 0x9c2021c0370032 0xa340cf82e706ee 0x2a443189191202 0xdc00a80190076) (w 0x5602180a7000a 0x13dc05485691231 0x3ac4b240198076 0xdc01a8044806f)) (q (w 0x2540264035802a 0x13dc505808d07f6 0x6201bc18d000a 0x13dc01d8a350232) (w 0x1abc0c6800502aa 0x6600a8035006e 0x6401ac01511a9 0x545068e2a806f))))) (q (q (q (q (w 0x262a00cc0370032 0x240a01bc6fd002a 0x25446e85f1146a 0xdc4cb8501008a) (w 0xde00a898b002a 0xda021c1b9040d 0x1774026405393de 0xd40298045012a)) (q (w 0x1bf401ac037002a 0x1347298036809b 0x390c75b80e280a7 0xec054837712aa) (w 0x13408d86af02aa 0xd400c80a7000a 0xd601b85dd00a6 0x2a6478980d11415))) (q (q (w 0xec05489d50bd2 0x25a4358800d0032 0x1abc0028035002a 0x6601a8015170a) (w 0x259c00c80a716c1 0x560758035002a 0x6648c80a50ef9 0xd6022809511b9)) (q (w 0x614479837100f5 0x369c6ce8a2905c6 0xde02280150052 0xee2908c5d165d) (w 0x31c2ac8225103d 0x2a414a8493008a 0x5401480370616 0x13401d81b4809b)))) (q (q (q (w 0x35dc0548029008a 0xee00a80370616 0x343c21a8127017d 0x38b4403839d08fe) (w 0x1e1c3c9882d0fc6 0x18b43be877f14ba 0x21bc0548d7712f2 0x5401480450672)) (q (w 0x13406389e8809b 0xdc1858493120e 0x136356800c806f 0x1404351803b006d) (w 0xdc1718a28806f 0x1dfc4f24037940e 0x6040068d0f105a 0x2a46bb89b105c6))) (q (q (w 0x5401a8eb30d46 0xdc51a80370a02 0x140451a403b8a02 0x175c0748a9a80a7) (w 0x216c48a821d0426 0x546d386b50052 0x191c04c4065808a 0x19404683eb150a)) (q (w 0x2a46bb89b105c6 0x5401a8eb30d46 0xdc01d80530a02 0x25aa01ac5011416) (w 0x3f45af403780f6 0xd4022800711f6 0xce41b88301006e 0x1c47d80150052)))))) (q (q (q (q (q (w 0x9c201bc035008a 0x244c14782f71ba6 0xdc442b88fb006e 0xa40228007006a) (w 0x3a42c94037802a 0x2b6201dc2f9185a 0xec0208a311986 0xbe41cd839d04e6)) (q (w 0x1e443be833906e2 0x11400a80290426 0x1c01a885701ba 0x2e1201dc037008a) (w 0x10602280071416 0x253c029c3d901b1 0x137427d850512c2 0x8844b3800d0082))) (q (q (w 0x17a2020c045000e 0x2b6c72186270d5a 0x28d44b584fb0c52 0xec489804101fa) (w 0xd41b88339006e 0x1c00a80290d2e 0x4241944035808a 0xee4078918806f)) (q (w 0x28c426e8f0d0f5d 0x20b43bf80a3061a 0x1a9c3548be9001a 0xa41b880a7131e) (w 0x10601a8973002a 0x28c48c88ad0f65 0x20b4415877f014a 0x104002811b1142)))) (q (q (q (w 0xd44b980150052 0x10401a89de8083 0x48c7668a86808b 0x20ac21e80770f0e) (w 0x3643188633105a 0xdc472188a1141e 0x28a426e895507b2 0x1044c588630d46)) (q (w 0x54014833912e6 0x1400389650236 0x10601a8045014e 0xc3418780190145) (w 0xd44b980150052 0x10402280a7000a 0xb3407489ae8033 0xb8c4c78629101a))) (q (q (w 0x1e443be830d0152 0xa41878919014a 0x25942cd8035002a 0xc3400c8015000e) (w 0x2dac0544041806a 0x29c4c78919061a 0x140c6853b0ee2 0x5401a80190082)) (q (w 0x29c4ef4041861e 0x1164b28007000a 0x20ac68486670d6d 0x29c1b687990366) (w 0x5401482950092 0x11475980a905de 0x25940038005160a 0xd400c804114b6))))) (q (q (q (q (w 0x1c5d28004808b 0x640208a5b12ca 0x1aa40064065806a 0x11403dc48500e3) (w 0x2594003800500ca 0xd400c804114b6 0xd44c78e570033 0x10401f86148083)) (q (w 0x6401a80150052 0x24045148716807f 0x1c4b2803f0032 0x179401a80a7000a) (w 0xfc4c580191202 0xc2c01d403f806a 0x24043ba877f0146 0x54014803f0032))) (q (q (w 0xa201dc03512e6 0xec41680151142 0xd405380050236 0x29c07e80048077) (w 0x263421c84908083 0x7fc30186190a4a 0x208419289c314c2 0x1c4b283390f12)) (q (w 0xa41b880a7000a 0x540148c55002a 0x333c42289fe808b 0x11436a855d1482) (w 0x246418880a51056 0xfc48080411c26 0x1c4b2803b06e2 0xd400c80a7000a)))) (q (q (q (w 0x162a020c0150052 0x26fc32b81730c62 0x15641638279073a 0x2a465c8295100a) (w 0x1044c586150616 0xce44b2803b06e2 0xa40538005000e 0x24041808863002a)) (q (w 0x1601f80350032 0x6400280350cbd 0x1e3238a76800b 0x5630786c10c19) (w 0x34da00ccc150c2d 0xf2c3fa4029800a 0xee0028be6806b 0x144d389f3133d))) (q (q (w 0x1060028bf6807f 0x3b2a022c1550275 0x2362ed8065800a 0x1418282ef126d) (w 0x26608382b8812b 0x28e54687010331 0x1d4a053c005155d 0x1472054c0810336)) (q (w 0x1abc09940b78842 0x31e00289908183 0x2662066c0051355 0x1449040d1800a) (w 0x38e002896c81bb 0x25ea074c0051351 0x144ae40eb800a 0x41600289a681fb))))))) (q (q (q (q (q (q (w 0x268a087c0050dc5 0x1449b411b800a 0x4ee002899e824f 0x21ca0a3c0050dcd) (w 0x144844149800a 0x54e0028314829f 0x2efa0abc0050625 0x1443f4163800a)) (q (w 0x61600288848303 0x190a0c6c00518b1 0x145934195800a 0x66e0028bb48333) (w 0xcaa0dac0051b71 0x146f841b7800a 0x75e0028dce8373 0x3b020ecc0051c11))) (q (q (w 0x1463641db800a 0x7960028ce083c7 0x3be20fcc0051dc1 0x1453a4207800a) (w 0x8560028a808427 0x3b4a10dc0051625 0x145a8421d800a 0x87e002821e8443)) (q (w 0xe2112c00517e5 0x141304039800a 0x35600280d48453 0x65a121c0051b15) (w 0x1460e4197800a 0x916291800c800b 0x38a128c7250291 0x2acc08d42559702)))) (q (q (q (w 0x96638580d084af 0x52212ec551190d 0x45c220405580aa 0x98633086f484bf) (w 0xefa0e2c0870389 0x5841f6426785ca 0x9ae5cf80ea84d3 0x1992136ce390275)) (q (w 0x8c05a4275804e 0x31624280c4816b 0x38a0f0c4ff03c1 0x13bc05c42798c82) (w 0x9ee03485ba8173 0x90213ec56306dd 0xfa45e740018002 0x9e01383468483))) (q (q (w 0x332140c2eb0501 0x14e400642a58cda 0xabe29e800c8553 0x32161c56f0019) (w 0x15cc00642cb8ae2 0xb562a1800c85a7 0x10aa006c1150019 0x142c2be41158a16)) (q (w 0xb9e28586b285cb 0x1a6a175c50b0b01 0x5cc13e42ed8aea 0x9f62428f3282e7) (w 0x420bdc69102f5 0xbbe27c816116f2 0x3642039c1cf00e5 0x32ac67f42f5851e))))) (q (q (q (q (w 0x47c28f42f7890a 0x4ec30d811a85f7 0xc0e27a84b485fb 0x1e64605829b0215) (w 0x107c28b430b8f16 0x53a185c78b0616 0xdc29a430d8bbe 0x4241fc40378c06)) (q (w 0x42408386ec861f 0x194c32a86010a36 0xcb40a0830e8623 0x1aac099430f864a) (w 0xc562ee80d08627 0x37409381190755 0xc7e18a80fc8633 0x53a195c0d51549))) (q (q (w 0x17dc07e432f8bee 0x37a19ec14f0677 0x3842658ea71a3e 0x345453481cf16ee) (w 0xd8e29a86d0868f 0x782021c2530085 0x11ec25a813d1c76 0xbf436e854902b6)) (q (w 0x31c30c84ff03b6 0x272438880ea84a7 0xf3c3b8848b0762 0x4641b0831905ea) (w 0x4cc198812701ba 0xc6613d800a85eb 0x1b7425a80af05ea 0x3aa17ac6ab0a92)))) (q (q (q (w 0x137427981bf837e 0xd8417a84b086c3 0x1c40ad8549024e 0xbf417ac6ab0266) (w 0x31c30c81db044a 0x15941fb425384a6 0x180c10182b90dae 0xc9c1928109020e)) (q (w 0xb040fc8afe8407 0x38c14381ab0716 0x49c112828a86d3 0x38c24281330666) (w 0x20b4101428b829e 0x180c4e342038f12 0xae21b7c73f105a 0xc940908109010a))) (q (q (w 0x18840a4836f065a 0x20b434a87650c46 0x1c41be84850e7e 0x38c093813b044a) (w 0x76c06a813304a6 0x5543558104810b 0x11d40194085810a 0x4862a481da8067)) (q (w 0x14fc0a74253818e 0x3f4237858f0bee 0x198c768436f822e 0x12ec36e836f0022) (w 0x1b74067806486df 0x34f4444437581a2 0xdbc36e837508de 0x214063861903b6)))))) (q (q (q (q (q (w 0xdee1b8831286eb 0x5060a0817307f1 0x50419480370131 0x194c18887d10eca) (w 0x20ac36b86030caa 0x1aac09983710616 0xabc31086230ac2 0x4ec0a481db044a)) (q (w 0x3ac2418525018e 0xde12980e306ea 0x4ca04cc25b0cf5 0x41450781418136) (w 0xdc41858a9c82e7 0x5ca129c6ab0266 0x1a0a0b9c525055e 0xc2c41586d70c8e))) (q (q (w 0x1884355813306e2 0x76c25d8219044a 0x161c29281490c32 0x38c07584830b0a) (w 0x31c01b855d02e6 0x188412941738276 0x191c33180d10b56 0x12ec10c82830d12)) (q (w 0x5842bb848503b6 0x186407181730586 0x1574292813b0292 0x31c01b85850b0e) (w 0x33a01bc0c70242 0xc2c18940cf8112 0x1b5a090c4850292 0x1884090882b06f6)))) (q (q (q (w 0x12ec10c85250aba 0x76c157854901c6 0x3442d58005018e 0x31418541218276) (w 0xdc436b882b0f16 0x5241898173890a 0x192129c5ab0432 0x158407586dd019e)) (q (w 0x1524071800504a6 0x48415785250976 0xdc0ed80d10276 0xa1c19740cf818e) (w 0x1984130868901fa 0x76c36e84bb019e 0x31c30c803708ea 0x11d43308682806f))) (q (q (w 0x31c36e8dcc819f 0x57c55441218c32 0x2aa20aec59d02ba 0x440ae816d02d6) (w 0x33c0428121050a 0x186406386dd006e 0x186406386dd0d1a 0x2ec5fa8a548243)) (q (w 0x3f424a821302bb 0x4cc06e828f08f6 0x48423c835b0016 0x31c36e86cb0662) (w 0x7da090c619006e 0x53c0ca838b0092 0x4cc06e8225089a 0xd6411f835d0476))))) (q (q (q (q (w 0x1b2c04285c70242 0xdc30c80c70dba 0x11bc387407b80f6 0x1cfc101412189e6) (w 0x52411286210c46 0xcc406e828f0276 0x3ac245813306e2 0x1b7436586ab0242)) (q (w 0x38c0388085006e 0x57e063861900f6 0xd741598f03193d 0x167457882ea82d7) (w 0x62a0b6c2bf0ec2 0x11e40b5816d0612 0x1c4090815f0016 0x1b2c067807b01c6))) (q (q (w 0xdc06386190dba 0x594170407b810a 0xb4c122800d0156 0x1ec0ed400d85ce) (w 0x135c18c8c0880f7 0x181409e84f30dba 0x3f4142838a810b 0x1b742ef85dd029e)) (q (w 0x31c0ed80d10c32 0x11ec34140ab80f6 0x1b74055866b00ca 0x34430c80c703b6) (w 0x342c2ce407b80f6 0xcc23a80890dba 0x76c36e86cb00f6 0xce01b80c70c32)))) (q (q (q (w 0xde3c28c5105b5 0xbf203dc56102e5 0x1340aa40338066 0x2ae02680328113) (w 0xcb2067c5290f95 0x369413e413d840a 0xc9c49f415f8a52 0x14fc18641659c2a)) (q (w 0x12ec31e86dd08f6 0xa1c145416b80ca 0x5b631e86dd0d0a 0x191c33181430029) (w 0xa8408c8bed02da 0x1fb409980330292 0x89438f87710e7e 0x38c24280d50bfe))) (q (q (w 0x3ac3238c9c802b 0x3f423d83430d06 0xd741b4814f0bee 0x20b43db801501ba) (w 0x17fc112873f0e3e 0x12ec31e85250dba 0xabc2a480e3090a 0xdf406a816b01a2)) (q (w 0x563558133024e 0x3aa0b6c47b0675 0x19841b7814900f6 0x149436e86830c8e) (w 0x8642a480e3055e 0x5ac06884bb0c7a 0x89400a86ab0266 0x1edc251407b8bfe))))))))) (q (q (q (q (q (q (q (q (w 0x158426f86470982 0xdbc14380eb0d0a 0x5b407e81f9029e 0x52403d847b08ea) (w 0x18f429286dd0066 0x152407184850976 0x4cc0b580d1055e 0x17fc11280150d56)) (q (w 0x8043f58e60802b 0xdc436b81731056 0x5ae701806480f7 0x194672855d1c05) (w 0x4ca0b6c0150dba 0x183a0b9c1270656 0xcc0a4860d00c2 0xdec3d740618bfe))) (q (q (w 0x12f4038821b0317 0x6562ee819483b7 0xe3a101ca690629 0x3840ca82d9107a) (w 0xc040a782e30406 0xd747184203812a 0x1243558202840b 0x76c101c0eb01fa)) (q (w 0x12e41e6800a83b7 0x62c038423f857a 0x1b412e80eb0302 0x153411f80c303c2) (w 0xb8c04a81db040a 0x62c180814e8317 0x3d402980708317 0xc040a78a6901a2)))) (q (q (q (w 0x3f404a818b0192 0x31a029c3710406 0x53c102805303c2 0x4cc03480950602) (w 0x29a418f405386ae 0xc040a7818b0192 0x67406640f5812a 0x11dc2ad41db80d2)) (q (w 0x51c5bb81cb03d2 0x1aac36582db05ba 0x1a9c07a81e103b6 0x32453480530576) (w 0x53c102854d0316 0x1a417180950602 0x1b406182bc80a7 0x53c10280530016))) (q (q (w 0xc1404a82e30602 0x1a61b887ae80a7 0x2f0c0ce847b05e9 0x1c40998361158e) (w 0x31c2a486dd0d56 0x1a9c10f8225024e 0xd741af81e081eb 0xb046ea81ac828f)) (q (w 0x67431d80c302d2 0x2caa0c5c15b0c7a 0x41cd860f04e6 0xf5c1ea87eb0df6) (w 0x1a406c882b1066 0x3f411280eb1a1e 0x9ec08084dd09e6 0x2c1ae86c708f2))))) (q (q (q (q (w 0x4cc1b8818b0662 0x14c36e86ab00e2 0x31c019813b01ea 0x1a60a5806c8003) (w 0x53c0a5c1a71b29 0x87427f80db0be2 0x410e41ad8236 0x6b41ae835f03c2)) (q (w 0x606380f50002 0x1a9c0008549018d 0xa9c0b78f1e8003 0x3d60c286991012) (w 0x40d6c5f312a9 0x76c1d2821c83b7 0x81668789728407 0x1bca11fc62d1291))) (q (q (w 0x272478f8d0f1c7e 0x174c34c8809054e 0xb041d8815703d6 0x30c0b482bd0972) (w 0x56c0ce863b0c7a 0x1c40008053043a 0x76c10d86ab1aee 0xbc4a441698406)) (q (w 0x158468788a11ade 0x25e4375893e805f 0x3682017c02f12ee 0x316c4ab42038be6) (w 0x5a40008bf90bb6 0xa9c10241698d4e 0x35dc129c6991012 0x152416a86ab030a)))) (q (q (q (w 0x986029800102d2 0x90e16081ab0485 0x2040d481cd0335 0x3d4024813f07e2) (w 0x9842a684ad0d56 0x14c00081690a92 0xb040d4824281eb 0x5a42a680f5039b)) (q (w 0x4fe1d8813e81eb 0x407a8e3117f1 0x3d635381690a9a 0x20b43bf85ed047d) (w 0x5a63558071005e 0x13fc40c87730002 0x102121c54901ea 0x36c121818b0296))) (q (q (w 0x52e07a854909fe 0x20241538d970409 0x90e038818b8d32 0x1aac0c0800100a6) (w 0x8cc066414b8296 0x8ce1d280f50a92 0x440e8820d0321 0x6a4119846f0902)) (q (w 0x1b427a854901b6 0x30c07a814b04ba 0x1a1c28784d283a3 0x8340fb840d080e) (w 0x67414380e7031e 0x6a400b819b019a 0x97403684f501b6 0x30c07a814b14de)))))) (q (q (q (q (q (w 0x3341f58aca802f 0xdcc221418f88ca 0x5c718818f041b 0x13d400080db0352) (w 0x30c0a5825d00da 0xfac19a401781ea 0x3d4066818f89ea 0x324417284d88467)) (q (w 0x85c1f1808b010e 0x1a1445484f50102 0x6ac14380e711d2 0x1aac361844306e6) (w 0x4119820b06e6 0x30c0a5825d00da 0x5c16a80f503a2 0x83427a8c46810f))) (q (q (w 0x38c400b84af008e 0x52c12e806d010e 0x40e880f50186 0x152427f84b4802f) (w 0x27242ed86f2810f 0x1a640f588090ba6 0x25ca045c18102ae 0x191c51f80e78206)) (q (w 0x22c6ea84430b9e 0x12d425c82c1080a 0x60403886ab057a 0x5c043800100a6) (w 0x5c07a830301ea 0xf9c0b382e48117 0x37c50b84d5015a 0xf2416081cd0352)))) (q (q (q (w 0x15340a584f5096e 0x5c043808b05aa 0x2184129401781ea 0x5e3538016810f) (w 0xe6c13987f90d11 0x202440a82a70df6 0x11e413d84dd15f6 0x51c10e86dd0c76)) (q (w 0x2c198800100a6 0x22e00b83571aee 0x272437b40ad83b6 0x9740c086991012) (w 0x4029808b015a 0x22e00b83570016 0x2522056cd0f12f1 0x9cc34640f586e2))) (q (q (w 0x30f46e441478736 0xf4c6cf864714d2 0x2dcc2b081030192 0xa9c1b8893f10b2) (w 0x205437d81470006 0x137427986991012 0x1c431d847904f6 0x14c10e86a70dba)) (q (w 0xd741ab83310002 0x78404580170016 0x22e00b835f06ba 0x76a0a3c24f0b5d) (w 0x14c0c5414b8116 0x9740c083570002 0x22c00b800b0296 0x6fc099400180e2))))) (q (q (q (q (w 0x5fc214400b824e 0x2f5419983210196 0x24fc1408e1d02b2 0x159c48a892b12ee) (w 0x1b4c53980711a1e 0x288415389c91b26 0x46434c880b1012 0x86c6bb80011362)) (q (w 0x1b7409f80fe802f 0x14e27985490962 0x86c00b800b00e1 0x87435386ab00a6) (w 0x5e1ca8afa8017 0x37da029c6a702d1 0x38ba045cdd10e12 0x20b43ba82ab0bda))) (q (q (w 0x26c46bb80510116 0x408c81990d56 0x14c30280af0d4e 0x1e740b140538016) (w 0xa34370877f105a 0x396402840cb81ba 0x3ac35386ab0116 0x75c08d80dd0196)) (q (w 0x2c0008053024e 0x168409b84b480a3 0x1b74029c47b1786 0x152400584ff00a2) (w 0x14623e8cf48017 0x5a045cc05099d 0x1a9c017882d151a 0x1c2017c6ab00e2)))) (q (q (q (w 0xaac3b882a71a1e 0xdc406e80af05f2 0x374075828f0666 0x31cc355802f0266) (w 0xbe10e84ff0002 0x2b2a065c31d0199 0x3341f587ab0362 0x32c60480df00ce)) (q (w 0x87424083c90022 0x11bc00085490962 0xbc302800b09e6 0x24542b08e0e805f) (w 0x386c28a81648197 0x24fc5f8833306e2 0x80c36941378ac2 0x1aac35380cb026e))) (q (q (w 0x2024153880b0f0e 0xc1403880010d32 0x2a7c03840cb8436 0x4cc112828f06e2) (w 0x1a9c06580dd01d6 0x14a065c0010d56 0x14e36e854909fe 0x7da065c02f0196)) (q (w 0x6bc3408bf90396 0x9a4042806702b6 0x6c1d8808f0b42 0x1b7407f8bd70092) (w 0xbc005846f0c0a 0x152406584f30962 0x1a040fb413f8002 0x56c0d7814f032a))))))) (q (q (q (q (q (q (w 0x3f404280670bee 0x6c1d8808f0b42 0x3fc5eb8049027e 0x181401786dd0002) (w 0x13cc258800b08de 0xbc02985490196 0x6e20f84368017 0x31a017c00b0359)) (q (w 0x1342017c02f0016 0x6e3c58c950036 0x90a029caad1db5 0x2c18286ab10c2) (w 0x14e2ae805280cf 0xaac34c80f70739 0x20cc3ba8a8d0df6 0x365c19988a1105a))) (q (q (w 0xc1470989431232 0xbc355806700a6 0x2c06380010016 0x2e14880a08003) (w 0xbe32383d30055 0x100201ac0350cb5 0x31c2029c56b01ae 0x1652033c485078a)) (q (w 0x2c151802d0ed6 0x2ec1de8027068a 0x28dc51086fb18d6 0x332c40588150526) (w 0x16940ee83050d32 0x25ac0f1891f09c2 0x1fcc2f6886f133a 0xc840098128805b)))) (q (q (q (w 0x1384149800b04ea 0x158404c400b877a 0x24d2009c2b90a6e 0x25ac665829514ee) (w 0x2164a489790002 0x2144048647156d 0x1694020830519d6 0x26744b589791292)) (q (w 0x2162f686ab0002 0x29a400481b70d91 0x1cfc06a829b053a 0x17c4416814f00ee) (w 0x120c1b887391d2a 0x189c11280eb0266 0x52409d811b01c6 0xfec00085c7010a))) (q (q (w 0x21606686ab043a 0x4cc39c84830269 0x189c11280eb01ba 0x4042802d01c6) (w 0x20c449a402d8d56 0x135c2ae825701be 0x27043d583051292 0x1042f68b3907d6)) (q (w 0x2702042c4f9019a 0x23e1f58cc702c2 0x1aac0168085043d 0x33aa016c001043a) (w 0x1a9c016409988b2 0xe8403f839c805b 0x12141788b8e80ff 0x25845f8892b127e))))) (q (q (q (q (w 0x173c0d983d301b2 0x28c41640a18ba2 0x24405086470da2 0xbc42b088308143) (w 0x176c4988975128a 0x1aac6bb80a10147 0x246000809100e2 0x286153813700a1)) (q (w 0x1a2c31d81e910e1 0x32e0fe85d10d06 0x20b454681b70d31 0x36632386d101af) (w 0x32e23d86dd0196 0x406580d90479 0x25423d86dd1022 0x1c40db80a28197))) (q (q (w 0x35dc06580010d56 0x24601680910d56 0x1e1c15380a11131 0x1a64038880b1012) (w 0x24408c8001036e 0x8b2048c6a70d56 0x4f2050c3830b4a 0xc843cc81890a2a)) (q (w 0x25a449e8655052a 0x3bd43cc40a38f0e 0x282051c0a3090a 0x29cc21d80a30d22) (w 0xa9c4e48f1f1132 0xbc42e3880b1012 0x28e10a86988143 0x70433682f10142)))) (q (q (q (w 0x28603880010686 0x32e4e082c5011d 0x16942da826d128d 0x244050802c81b3) (w 0x37fa048c6ab1aee 0x358478f84851c4e 0x35dc4058809054e 0x28457e82788143)) (q (w 0x2bd4355800100e2 0x2460488ef10122 0x10ec050c3830459 0x24206fc2a71392) (w 0x4240f940918d4e 0x182c132851f0a56 0x194c32a830f0402 0x5242b08173018a))) (q (q (w 0x1c424180d50266 0x1a543a087650ec6 0xdb2062c0d50906 0x84c04a809701de) (w 0xcc09381490686 0x1cfc3f687991056 0x89409d80e3090a 0x35406280eb00e2)) (q (w 0x407186ab0266 0x244112813b03ae 0x4cc73a8126812f 0x65c415816c818b) (w 0x35406280eb00e2 0x25c06886ab0266 0x4071802d044a 0x1a9c048813b024e)))))) (q (q (q (q (q (w 0x258406b8d0e8123 0xecc00d8322812f 0xa4c4058809054e 0x210c665856119d6) (w 0x16941bc848511fa 0x26200dc1b50bea 0x316c5f2826b060a 0x2e6a062c00100e2)) (q (w 0x1aac62d80c506e2 0xc1404b40c58122 0x25e000893d06e2 0x385449f833319b1) (w 0xb8206bc099122a 0x24fc2b084010192 0xc1406b836b06e2 0x6c48740ef839e))) (q (q (w 0x3bc5cb80d706e2 0x31403886ab012e 0x1c368401b8122 0xdc434c8809054e) (w 0x2fe418282131daa 0x4355801b022e 0x35c44ba401b8122 0x367c2b08977127e)) (q (w 0x1b1468d40979602 0x4e409585a119f2 0xc2423d84f908de 0x190404b84431d92) (w 0x24401686dd0002 0x25e35580710036 0x1f5c4058bb30635 0x2c84277848515ea)))) (q (q (q (w 0x6c00080970c82 0x6e35386ab00e2 0x1b4404bc24f1c2d 0x366c4a2891b045a) (w 0x35e2d2844c818b 0x18423d86470f9d 0x17dc14d829d01fa 0x53c24287eb0f32)) (q (w 0x2dcc5b486d681df 0x47407787c31056 0xdc409d86dd033a 0x316c112800101c6) (w 0x19e436540ef8ac2 0x5436e80eb01de 0x1aac03881330276 0xb404880dd18b6))) (q (q (w 0x45c19d40ef8036 0x37462d814f01de 0x53a077c01b0122 0x35c51c8aa1005e) (w 0x158414783710b4a 0x38c242809101d6 0x572017c01b0002 0x45c07e8333051e)) (q (w 0x1c424280ef005e 0x4ec00080e30122 0xbe00d86ab0266 0xa7441587eb00c1) (w 0x2a8436b852b0536 0xdc4019814900f6 0x186242813b0b56 0x15742b0816b01d5))))) (q (q (q (q (w 0x344002807100c2 0x1b743558133005e 0xb400a800101c6 0x84a017c01b0276) (w 0x404881b7022e 0x11ec109407b805e 0x4cc030855d0b2e 0x34400280710d56)) (q (w 0x5401784dd00f6 0x38c01686dd0276 0x5635380010036 0x211a00dc25110b5) (w 0xb8c781402d80aa 0x1c742f983e0805f 0x1e6400e83bd083e 0x12142d2880b1026))) (q (q (w 0x171c4b2886315fa 0x24040e78d2a80ab 0x24ba030c5f5035a 0xc843d4806100aa) (w 0x159432386550796 0x1562b089730ace 0x1ce403dc6ab1285 0x15457e8809054e)) (q (w 0x540008965131a 0x15600a8edb00e2 0x202415388a100f5 0xbc4804071802a) (w 0x403885f501d2 0x191c4978061002a 0x202415386cf01e2 0xa9c5b1898b002a)))) (q (q (q (w 0x1544c680151012 0x2bf44b2402f802a 0x601780150002 0x1a9c0008015018d) (w 0x1a4c681801c8003 0x1ec407d80b6802b 0x1e6414a80150e76 0x129450c80670f16)) (q (w 0x121451b84a3077a 0xbe05a8cee802b 0x244c48a85610125 0x244c241891480ab) (w 0x19e1a1821c80c3 0x28ea038c4ff082d 0x9d203dc4ef0176 0x1ec05c82910526))) (q (q (w 0x24e1d985908123 0x24540308df50166 0x2974491891d1226 0x8440482a71016) (w 0xc1434c88130ce2 0x9a05ac001036e 0x6dc6b68d850176 0xde409440278002)) (q (w 0xd141e2800b0026 0xecc3cc80bb192a 0x375c6b18e291b0a 0x288451b897d1342) (w 0x1bec4048003054e 0x204c3388021102a 0x6dc18286991016 0x5544e1400b8002)))))))) (q (q (q (q (q (w 0x202c52e800b0027 0x2e0db83050d32 0x2de4b7834903c9 0xc140db80b50016) (w 0x264026400b8002 0x37d41d984330b06 0x20244918913122a 0x19c4010880b14ba)) (q (w 0x6dc18286991026 0xdac16f40b98002 0x7541c0803d05b6 0x173c6378c3f07ca) (w 0x845468bf90cba 0x9c0a988130ce2 0x202c51b8a2111e2 0x2e40db83050d32))) (q (q (w 0x2c4788be50016 0xd1429982748017 0x1eec3ba89e118d6 0x33ec41082910526) (w 0x2ec17c83491386 0x9c3578032804f 0x38c07585b90266 0x2c0a4810501ba)) (q (w 0xa3403d400b8002 0x449c8dd71ac6 0x129c0bd8090804f 0x28dc05d800f091e) (w 0xae434c880b1442 0x29743828531007b 0x1a641a783511016 0x464048cb7b005a)))) (q (q (q (w 0x4640db802702aa 0x258430e8928804f 0x9c05cc85712de 0x132013c001016a) (w 0x1a64029880900aa 0x244c48a8061121a 0x9c08c81b7108e 0x1e5c57d40538016)) (q (w 0x25f449c80d31d4a 0x13202ac001036e 0x1a644058a3719aa 0x2ec0db80618232) (w 0x14c005802700aa 0x400580530172 0x3ac5518126804f 0x9c08280dd01c6))) (q (q (w 0x2c42005c0010016 0x77a013c00b022e 0x8401e40538002 0x19c476380310e0a) (w 0x204c1a7835114ba 0xbfc3938b7b1016 0xc608b805302aa 0x45c01888f117f1)) (q (w 0x45c109802716fa 0xb0c4e040278016 0x17cc5e389110063 0xf6000892302aa) (w 0x297401e8ccd1621 0x244c27786991016 0xf601381190016 0x121416189c103bd))))) (q (q (q (q (w 0x24e46eb828d00f6 0x55404840558002 0x2c277811900aa 0x13202ac03d004e) (w 0x31e44058a3704fa 0x4666895f0176 0x1ec05d806080f7 0x84c01e80270232)) (q (w 0x1560058055199a 0x84a030c001016d 0x17d447d80610196 0x1846668b7c80c3) (w 0x9c08c803d00aa 0x26c10340278016 0x2ec000810502be 0x84c17c811701ba))) (q (q (w 0x38c06e800b022e 0x164c093403d804e 0x524019803d00ab 0x38c06e80bb020a) (w 0xcba01ec001004e 0x15466680fd11e2 0x37407180bb007a 0x2c0138149020a)) (q (w 0x401d400b8002 0xee250892a804f 0xc153829f0469 0x2c8201ec6991012) (w 0x46c040558016 0x335404d894480c3 0x30d44058a37014a 0x1842ed84ef0176)))) (q (q (w 0x2c32080550016 0xac42e186be80ab 0x1efc3dd87291042 0x2460a684aa80f7) (w 0xd44299807b0949 0x92c29980bd0122 0x166148869300b2 0x16413a81b91a19)) (w 0x1a4c07181050292 0x15406e82930522 0x598002 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,253),(1,3383639),(2,128658296471663),(3,127005875314799),(4,30830375736082308503060484),(5,1085494518890528948),(6,5111746644068801335348074986651807),(7,1387139475112747028),(8,13825851550),(9,208922913775669),(10,69288159458370783303665336693821988894),(11,206724293902457),(12,589330793994158899296353190058),(13,186931338715141),(14,1787965339641208836),(15,63477654821966019381840253306248921092),(16,153937533927429),(18,1387141674337476613),(19,1376380),(20,16913399932),(21,1071983718196240553),(22,100067638444037),(23,51177286006742801326478315735048618018),(24,1040455223410761818),(25,15704457325),(26,33854018603831621241389086),(27,8523364149236147355831),(28,8486340043500696617042),(29,1039934317246246672886034505732),(30,170161289818972950965146812338690588901380),(31,9298212921440498843690),(32,1966248),(33,23576378033471526839533598),(34,1711496516295098493),(35,1376393),(36,1638537),(37,14943574136288721600516),(38,1925210),(39,12544348968460132958285),(40,14094276342701993189428),(41,13422788729),(42,1085491219482968185),(44,596755108835136798960501809196),(46,1842014031989407748),(47,1067474619869798548),(48,15436054649),(49,1697925783156621341),(50,13422755943),(51,131956899324119),(52,66498890031610685111419036),(54,13691617436),(55,562980193548156932),(56,8301994214252627918984),(57,72846303995931193209331870),(59,3449175),(60,222656339492894),(62,6510928334176216541603665642192949),(63,792373507637284014229966618656),(64,959373385405841557),(65,8117540287063193387170),(66,72543851180101401388204153),(67,8265105181868697305144),(68,8389501018),(69,70730056464617319275331634),(70,1638503),(71,8781690634309157331113),(73,562209948497814242345836152867295898877956),(74,1491001),(75,96718530181169819146428463),(76,4464521941238262775864),(77,1531994),(78,11437526295343385591830),(79,792373507637275007030577659936),(80,63476924623037474046548225030481133598),(81,1693480467712385080),(82,229256563482677),(83,15034122329),(84,7969952816527339593890),(85,8053956698),(86,14094393453879927463998),(88,990910679572709445),(89,48384350765087),(95,63477005698197458394547529224875638788),(96,15771566138),(98,63477127739311541228952320629134901278),(99,1835128),(102,1966310),(103,4612172461069321281586),(104,15436021862),(106,102266796179507),(108,1387237340574285923),(109,8117540287063193460898),(110,12080578612),(111,8376912496917237575712156772917298),(113,14228062292),(114,8892371093803075444872),(115,1720498217320038491),(117,14362280022),(118,462835528463515038355910204440691402530854),(120,25636356151),(122,131953878499391),(126,13422755912),(128,1013427027637084332),(129,210014103625815),(130,16912449656),(133,225328059175747842285173432324),(135,17249042656),(136,4612127421773908451378),(137,7158160948402228273300),(138,1053955576127045723),(139,1040455223410761911),(143,264946674236677399775751061508),(144,8892371098751414739127),(146,115759111844619221639585845),(147,12214796342),(148,841895944026646574139248672797),(151,15975294745731460735002),(152,1319067),(153,12483231802),(157,15704457322),(160,8053801018),(163,33551196781051215111135262),(164,983045),(167,11275272232),(169,12416614568),(170,15704498285),(171,12416630952),(176,123710025162926),(183,128658297323631),(188,10805821596),(193,1342104577746755623),(194,15034024025),(198,14362026057),(199,127008023158985),(204,16107601972),(205,846776797651861668),(209,10773132750418941878306),(210,779215655409049736),(214,15034024057),(218,15704850538),(220,98964436090941),(225,563009331009085466),(226,842269348928454819),(233,132506654728355),(235,12214796351),(236,927846539149631608),(240,1013427027637010588),(243,1085494517279678622),(248,15503974591),(252,116561655300165),(253,8302025743848535482519),(258,1720498217319882814),(260,6369414459848786694579663816376346),(264,8892393622248183431344),(265,14228717657),(266,15503884377),(269,14362935385),(270,1966280),(271,1966200),(272,1135009368732713052),(273,1441185969377484837),(274,15704457315),(275,15495828005958063661060),(276,36270652577777240387076114),(277,206716306907189),(278,115456548321307236879417374),(279,71334740884036637108551881),(286,9445818464105330491560),(287,11438062307270718832752),(288,1040454673655046345),(290,999920077112557658),(291,441404446032224311),(292,14499703851815465615364),(293,1711436583582212125),(294,409875950441316407),(298,16107864148),(299,131955623329881),(300,126458199326809),(301,25636356143),(303,8892371098751414640694),(305,1873616206670782517),(307,1387177408398270484),(308,68010010412641923806544030),(309,14362673238),(311,208922913775675),(312,37781219511453021240590340),(314,3136257265096450080786),(315,208915598581789),(317,9445818456959042101453),(319,11216124826914795126824),(320,14094708654722727190575),(324,97318457409704),(335,14094852751771008909343),(338,1884273),(339,3383679),(340,123709890928730),(342,14315177831297999798312),(347,4612172439626495483952),(348,1747438439814627332),(353,123710025162842),(355,4058562950183015301158),(356,115463853794963155640057911),(357,123710025097306),(358,4612172439626495467540),(360,470967745382299402327263496606319045132292),(361,123710024704090),(363,8892402629996791455920),(367,15495828038394059333636),(371,138554170097755),(372,1783467236833591300),(373,1004420378473513051),(374,1040455223410860239),(375,1013428127148654750),(377,1805985234970443780),(379,4612127421224354021426),(381,470968576149794289298120272882238476140548),(387,13909408043658937589764),(390,11275272295),(394,15436021833),(397,126456320434234),(398,1040449725718405270),(400,217708537167902),(407,11275272265),(413,13422755881),(414,13423149176),(416,25636487215),(417,127008694264009),(418,1387139475112828948),(419,72846303995919648337338537),(433,1752110268949184542),(434,972894623742074901),(441,1085494518219448521),(450,14094708618988599263263),(454,1040435979809480854),(457,72846562344937013135106216),(459,563010433809350718),(483,11953868503918762827842),(487,112163609419970),(503,56221692196620257058455640),(508,215509513912350),(517,1751936541212688388),(519,968391031833305283),(520,936859236700815528),(530,1711491016186372204),(531,8781713157804114108586),(541,25636331551),(542,28110846098317549125206020),(543,4612100383681993441312),(545,15436415097),(546,23576857671343687828996100),(553,132507057873052),(566,1720550983542964255),(567,1013428677844066463),(574,100067638239284),(575,25636298783),(576,1013428127954231497),(589,1765621064811290657),(656,1396163717200543799),(666,213862461562910),(713,562980193548009476),(714,792373507637275007030577659933),(726,1878057675569782834),(728,1878059873988960291),(740,8539877397150623018251541990006788),(752,1860035030454779983),(753,589330793994064302261084176552),(771,210012828524603),(786,14315236411082597957636),(795,37781219511453021240459268),(799,1751961284318208030),(800,126458065264724),(802,12618253041643951898694),(817,132507192058014),(819,129208119845033),(820,6247170344760028166065747717668868),(824,3514649),(829,1752110268949422126),(880,170430141227058),(884,208915598762044),(893,3547457),(895,132506655056079),(897,36573252940546272940818452),(898,208922913775708),(899,206716306907192),(900,1040449725718405215),(906,1914088669464338473),(909,132506654728361),(911,227055728476210),(913,210022492979294),(920,860270548063289431),(924,25636487227),(927,231453774987314),(929,3252517),(933,15385025961370646364187),(938,3121461),(939,3186987),(951,3383643),(954,3449141),(959,3449143),(963,3416379),(965,3416411),(981,1040449724912836771),(982,1540340480075300951),(983,409875950441316374),(988,37782326334113491792052244),(989,3449173),(990,563009330740633622),(1002,2580789),(1009,208915598770235),(1011,3449189),(1013,3416427),(1015,3481963),(1024,8892393620047616409758),(1052,12618117933655399260215),(1060,77380144799411771899814089),(1072,123159664599129),(1080,1067465274222354596),(1088,14057499976735141609654),(1094,112162871140533),(1102,1711496516295147645),(1104,25636356155),(1114,126458199482454),(1116,11806479191216354689072),(1122,842274297670394025),(1138,1080966173539803194),(1144,1085496718316200105),(1146,132506923622439),(1240,102266796671027),(1243,196271215050812),(1244,11363577188362517651492),(1248,1040455223880638665),(1249,208915598770229),(1252,3383607),(1254,918837140670292132),(1269,123157382602773),(1274,563010433742094389),(1275,1630371791967707210),(1281,130857387237539),(1287,68725785722939),(1296,3416373),(1305,1040424983753687203),(1307,3416405),(1320,68726725263419),(1321,125736255201669285199405106),(1326,3416445),(1331,3121529),(1332,1040432131384615062),(1336,208915598639163),(1337,25636233278),(1339,130857387352233),(1341,12618253041644019048530),(1345,210013902397502),(1346,130857387614409),(1349,4464508416693807546400),(1350,3449209),(1356,563010433742258268),(1359,441402797100351538),(1364,1040435979809530006),(1366,1040453574143418569),(1373,846822926480610586443203100694),(1379,1013428677709832349),(1382,1396146674501828646),(1389,68726859595835),(1390,12544200349672563974212),(1391,1085497266528452719),(1396,11363464596172608708628),(1401,8302025743849005645983),(1405,25233924184),(1406,25233924181),(1412,563009333358198839),(1415,968380583385489559),(1422,128656686538949),(1436,1040455223477985475),(1438,170430141259831),(1442,77380144857959665627627696),(1443,1053944575775555645),(1445,1080981566434181209),(1446,1135009372893061174),(1449,12617996333166656823363),(1450,8523368656685273522371),(1453,1414163272303042586),(1457,210013902397534),(1459,170982447611963),(1466,11806479191216153337904),(1469,4612231013361833705528),(1470,116561655308372),(1475,209465085984824),(1488,98967321780276),(1495,12544200351321898524740),(1505,9445746396616225063068),(1506,481941791286378546),(1507,1711436585126027349),(1509,15503843531),(1520,132506923622598),(1522,116559507824724),(1532,13423149177),(1538,128654940856372),(1541,12765570287955625025562),(1556,208915598319661),(1558,1396148323836420118),(1561,100616455331999),(1563,15033761913),(1567,130857387352239),(1568,130857387614403),(1581,127005875413161),(1591,132506923622566),(1594,123709890928812),(1595,227056332455986),(1612,11363640238757300838436),(1620,544985588529872952),(1624,210012828524599),(1634,1085494517682479270),(1636,11363464596172608782371),(1637,4464553466435654320178),(1638,1085496718316462281),(1640,96725429042773705840017453),(1651,8892393622246639657129),(1653,1693419986183954488),(1654,1878054926387961875),(1661,37782916629923850497703956),(1663,1711436583985127484),(1671,210012828524606),(1673,8523364145386782736542),(1674,1040435979809628329),(1680,11806479191216153337888),(1688,138554572243065),(1697,138554573144173),(1699,1711499815500619836),(1700,131953878573114),(1703,8633913964753822015549),(1709,918837140468826260),(1711,824258248953856148),(1713,1135024768069632083),(1717,1711496513744511068),(1721,138550948364351),(1723,12483739711),(1727,842274297536159913),(1728,138553901154425),(1741,126456320278591),(1744,109963645616191),(1746,187475122028636),(1747,102266662002749),(1761,842268249215500451),(1768,1720507014755827806),(1771,138554169589859),(1786,25502392365),(1790,4058770143806306730046),(1803,11806461176817845182512),(1805,1860040527677186101),(1809,14020489368602487259222),(1814,1711499812279394396),(1824,107214598815895),(1825,563009333357953084),(1827,99517682000020),(1873,15503597743),(1874,138550679928895),(1875,1085494517615059102),(1892,15436677241),(1895,8892159402078318698659),(1898,109963646017594),(1900,14020480361403232649300),(1901,15436873849),(1908,1080981572541161561),(1935,210019204644974),(1936,210021754781790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2474192 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x30a441087751371 0x41402c834f0342 0x402a80e301ba 0x1ee060803280b3) (w 0x2ec31b8cfb06e2 0x37408281490372 0x16402a800101c6 0x16602a80dd05f2)) (q (w 0x26a03dc28f00f5 0x20843dd84a90a52 0x41405d81b90d76 0x1ec00080e301ba) (w 0x37414781330d26 0x1d54334407b80aa 0x16f42e081b90d76 0x1ec1de83c5093e))) (q (q (w 0x37408281490526 0x402c805501c6 0x127424c811080f7 0x1dc424b871e8123) (w 0x6e404882ab0f72 0x1ec00080dd020a 0x15406885a301c6 0x1712005c00b00b2)) (q (w 0x1660008105136e 0x2c02a82f901b9 0x169c027802e8017 0x264a017c68f0b52) (w 0x129a02ac0010016 0xa44149827513d6 0x29741258c290d26 0x1ee34c880b146e)))) (q (q (q (w 0x1ec0178ccb12e5 0x270c6148155199a 0x297451b891900aa 0x2c34c880b1442) (w 0x2c053800b1db6 0xbc0058964805f 0xbe00581ad060a 0x2e017800b018d)) (q (w 0x4698402f8332 0x1ee000802880ab 0xa6000800b0051 0x2ec5bd85bf0e05) (w 0xa41a485ed04ae 0x954005802f060a 0x2c10f40298016 0x11ec1c9400b8052))) (q (q (w 0xc53d8aa88053 0x1c1c654880906d6 0x2454245856109d2 0x369a017c919022e) (w 0x24542748b7b0136 0x248c4788155022e 0x26c48740918002 0xbc0488918814f)) (q (w 0x17d42f988f31222 0x282017c5ed123e 0x248a048c37d070a 0x198a050c0010112) (w 0x26c205ac31d161e 0x333448a8a9f0d5e 0x11f449181550b66 0x42f98911005e))))) (q (q (q (q (w 0x14438480f0816f 0x745664051921a 0x183c3068183083e 0xa6414b82fa8173) (w 0x245404581450916 0x1954047856700fe 0x301405c86470a6a 0xae448c81dd123a)) (q (w 0x14bc423852d05d2 0x1abc35c80011246 0x1f8c3af876d121e 0x1fac37d8df50096) (w 0x20cc3bf8a5d0f16 0x2dc028882d1056 0x2c23e85f31222 0xbc48688471246))) (q (q (w 0xbe000891f1742 0x202c52e87e3014d 0x245438380011246 0x244405089190062) (w 0xbe2f6802f0be6 0x23da028c47b00e1 0x202c05280718d5e 0x2fe466688fd0e0e)) (q (w 0x9c0aa80410bea 0x14d41a0408b805e 0xae2050c43b0cf6 0x1c2053c7670b2a) (w 0x333447e856114a2 0x1712038c0a1036a 0x31d464c80af0162 0x2be10c81a1068a)))) (q (q (q (w 0x3dc135859304bd 0x1d9c057809f0456 0x2a3415386fb00e2 0x206c41287e70eea) (w 0xd244e18b7b1042 0x2fe4421890109fe 0x22c01380410bea 0x23a038c02f0016)) (q (w 0x11ec5aa87ab016a 0xf4c322408b89fe 0x3a940e7802b05c2 0x40c687864706d6) (w 0xc153848b0ac2 0x22c4c9402b8002 0xac4be85f312be 0xae00089a51012))) (q (q (w 0x404584e912f9 0x1a642f9895f1326 0x1c400589a50056 0x96c01a402b8002) (w 0x158408185e1053e 0x23e00182a70916 0x23c439185610075 0xee15389c302aa)) (q (w 0xec01182671095 0x29744e1815511e2 0x2c3c26a40239442 0x199c5018d1302c2) (w 0xee59c865d17c2 0x2c01184f30026 0x1abc6a3401394ba 0x3c82011c9490692)))))) (q (q (q (q (q (w 0x2c607382050d9a 0x23c405883730359 0xa9c0118013008a 0x20245468a5d014a) (w 0x1c4017800b1016 0x1abc6bb40138056 0x8b4140892a8047 0x272421d80231a1e)) (q (w 0xac2011c5c7054e 0x1e3c3b883a301ee 0x23c410882730046 0x18640aa861f0b7e) (w 0x4c03886990692 0x2dd2022c02b005e 0xb34007827f0086 0x184c07b86550ca6))) (q (q (w 0x29c04f841b13ee 0x1fbc2d280a10ece 0x9441286fb1046 0x10ec1a488210eea) (w 0x3e4e1881b054e 0x8a012c4e912ed 0x2bc007802511e2 0x208440d87e70eea)) (q (w 0x11ec1a480451386 0x1c40ee802f0016 0x4c34c84dd0056 0x8e00986990436) (w 0x20843f38775015d 0xd24007c9c3001e 0x22c01d815512b2 0x774017800b0046)))) (q (q (q (w 0x13742f9802b00e2 0x2d2a011c0130d32 0x4c34c802300ce 0x9612088608047) (w 0x4c34c8023030a 0x12fc45040138016 0x9ac06c88f71c36 0x206c3ba82a70bea)) (q (w 0xfbc6d386bb1042 0x9c044804d0136 0xc45fc4023805e 0x8e0098c370046) (w 0x16c66887d5017d 0x18fc3b3827f00ae 0x385c236839d049e 0x1ce44508a7300fa))) (q (q (w 0x35cc1478333024a 0x26c0008877129a 0xbc009802303ba 0x198c58e800c8057) (w 0x13fc4788a770962 0xaa400081cf198a 0x2f2c58e84b0801b 0x16640988245009a)) (q (w 0x339c0aa40458552 0xb2c72180110c32 0x35dc022855d05a6 0x3627f847b001a) (w 0x368416680f71a41 0x209437d85f31276 0x15e0aa86bb16f6 0x15a02dc4f30075))))) (q (q (q (q (w 0xbc6d3800d009a 0x250a006c09b0016 0x1a6440580a50136 0xb7a033c37310c2) (w 0x61434c802d151a 0x369c02b88f11aee 0x2c017800d00ce 0x8c009802b0136)) (q (w 0x350c5a58b7a801b 0x44d2802f0692 0x11fc04b80348047 0x49439c8a730f22) (w 0x26944a480f5014a 0x8c2ff809b0002 0xbc2e3803112f2 0x344c7821d0026))) (q (q (w 0x4e2b08838801b 0x110c006c5ed0019 0x40068d808047 0x251435789948057) (w 0xd2452e80a50dd2 0x2652016c00d1236 0x13741a48155001e 0x17fc35780c4801f)) (q (w 0x8c0ee800b001e 0x20ac23686990cda 0x202c3c8891b0692 0x3e006802b005a) (w 0x5c4690809b1b35 0xaa412c82c30b32 0x3b2426e847b001e 0xb43c8880b0d32)))) (q (q (q (w 0xac006800b1236 0x3e00680cd0bb6 0x36007800d1db5 0x2532007c6330491) (w 0x41b340238002 0xb6000897c8057 0x264a017c00112bd 0x44b740358002)) (q (w 0x19e000810480af 0x43a038c0011271 0x46b9407d8002 0x27e0008dd6812f) (w 0x358a053c0011699 0x411040b18002 0x2de0008ea4816b 0xb9a01fc001007d))) (q (q (w 0x3406340018002 0x67c0d082ac8173 0x9c4236863f049e 0x20ac3698b750da2) (w 0xa3c05283710f22 0x4438d8152814b 0xbb423781d9006e 0x23d4037403789e6)) (q (w 0x292037c14900ce 0x19b40338149067e 0x2f606e80c10177 0x113c02182911991) (w 0x2bc23686cf1506 0x1f9c3ba82a70df6 0x27d4410881b104a 0x4ec002803f1386))))))) (q (q (q (q (q (q (w 0x2ec0dc80bd0066 0x3f427f80dd00ce 0x2c00680d10bba 0x1c367403f8172) (w 0x270c2b0881b054e 0xdc04d803301d6 0x4cc05c800b11e2 0x37433681b9014a)) (q (w 0x1e006814900ce 0x130c07584f304c5 0x270c3de8e4314ba 0x89c01982250e7e) (w 0x49c0eb828d00de 0x7a021c14900ce 0x1dbc2e28ae906ca 0x206c3f38775054e))) (q (q (w 0xcc11289c31042 0x13fc04d85610d5e 0x53c0cf85f701fa 0x10c01b800701d6) (w 0x2c0dc80a50266 0x2e406e80670292 0x1e01f866d001a 0x189415c852d0d71)) (q (w 0x7e5c386bc8017 0x1a01bc305000d 0x1e01b80dd05f2 0xde4bc80131269) (w 0x822003c007043d 0xc14006403f8eae 0xae4085803e801b 0x1a01fc52d0a5e)))) (q (q (q (w 0x361508007801a 0x5e2021c457028d 0x3b2423d859915e6 0x2b1c15482c3019a) (w 0x1be0038edb09e6 0x446af8ecf0101 0x11ec24081ab081e 0xc240668ec903c2)) (q (w 0x3b6c2798ac708de 0x1ba406f40a5800e 0x2be405880914ba 0x1f8c19385b30e95) (w 0xce452e878714e2 0x30b4079839c8173 0x1a6405c877d0f22 0x176c4988295015e))) (q (q (w 0x1bc6bb82a50672 0x1a2037c0a50636 0x1c0d581a718ea 0x110c037806080d3) (w 0x2dec294808880df 0x259c19c84ef003e 0x18403785db128a 0x1c27f80da80df)) (q (w 0x18e1b88062814b 0x18c31986310879 0x1c1c654801f16f6 0x25d4433849504b2) (w 0x126c1cd401f8672 0x18c00782a70df6 0x2a2c5bd8809102a 0x7c4b384e119d6))))) (q (q (q (q (w 0x25146cd89750672 0x7e03785db10ce 0x182031c29d0815 0xc1c49a401f803e) (w 0x6c42b406f9096 0x2be27789668037 0x4ba05cc4e9127d 0x2ee083852b066e)) (q (w 0x12da05ecc5b000d 0x8f404084090806 0x2f8461f81d507ca 0x1c32e88f118de) (w 0x1a644058a5d113a 0x1f400f837310c2 0x202c52e889c817f 0x7c66682150d32))) (q (q (w 0x109a05fc0bf018b 0x1a0c14484770462 0x23c45f08c3f0d0a 0x109430c889d0cba) (w 0x218434c880b14ba 0x2fe03e801f017e 0x1f8a065c373003d 0x202c52e82050112)) (q (w 0x218434c8809054e 0x2fc06589431aee 0x9cc45c4089818a 0x7c44e865d0d0a) (w 0x205437d8d7700fa 0x297421286191286 0x22443086991016 0x391c1084089817e)))) (q (q (q (w 0x2040898c7508a6 0x31bc0f381d5014a 0x1c23d84ff16aa 0x2941698ea6817f) (w 0x13fc23d82a9008a 0x16840bb82ea818b 0x13fc23d88491786 0x16640f8838c8197)) (q (w 0x7547538c3303f6 0x35e27f847b014a 0x11c07280010189 0x31605e84ff017e) (w 0x178a06cc52917c9 0x1ae430c82110052 0x2f8461f804d01b2 0x31405e847b0cba))) (q (q (w 0x11fc6fa809281b3 0x1f8c153893d127e 0x28dc00d880914ba 0x2d1c00dc6991016) (w 0x45c06c815516f6 0x85434c880b14ba 0x24e00f8089018a 0x14a449e860712c1)) (q (w 0x391c02f821081b3 0x280c052808118ea 0x11ec27f8b550cba 0x8dc16b40dd800e) (w 0x7243318191050e 0x294169806903c2 0x13fc1548045158e 0x2e206fc00708f6)))))) (q (q (q (q (q (w 0x2a3452e86990fc6 0x29205cc82d1056 0x28cc04040e99406 0xa1c343823700be) (w 0x191c0748c750356 0x3740aa80b91e3e 0x13fc5aa80930116 0x1c00f808908f6)) (q (w 0x13fc56384528173 0x8e40cd40ef800e 0x3bc10881010476 0x2002077c00708f6) (w 0x66c43882d30476 0x6a40ab8045079a 0x2b1c05284b103c2 0x1c23d84ff0552))) (q (q (w 0x2e4077800101e7 0x24e00f80890126 0xa9c04780d91c45 0x202c4048a5d009a) (w 0x17fc66682150d32 0x24c00f866d0b8e 0x224018801a8173 0x6e00f8093042a)) (q (w 0x35ac00d85291db1 0x2dec4058b4714ba 0x2e40aa82150d32 0x178a00dc093003e) (w 0x8445f080291d46 0x24f2014c47b0cba 0x297425186bd0672 0x22634c880b146e)))) (q (q (q (w 0x24e4928013127d 0x2e649e88e5178d 0x7c05c82c900dd 0x2724153880b14ba) (w 0xc1c049406f9012 0x102049c8090006 0x2e600f801b017a 0x24a07ac18f003d)) (q (w 0xa9c0568ca910b6 0x35dc00d80171012 0x24e02680f50172 0xfac026806f0145) (w 0x24c00f80b90036 0x28e774869880df 0xa9c71680d90099 0x28c405880914ba))) (q (q (w 0x1be00d809300de 0x29c3bf8c2d1a91 0x3246e88e43105a 0x7c556831d0aba) (w 0x55405c8d770036 0x220444e409380de 0x2e400d8093010a 0x353c11f408580de)) (q (w 0xa9c4e48d471e3e 0x5c405880914ba 0x6c05c806f010a 0x1be14a80908037) (w 0x7c2e3893d1252 0x246037892a810b 0x2040f681e9057d 0x280c620807d168a))))) (q (q (q (q (w 0x197402d86ff18de 0x7c00d8bf9000e 0x1f600d81ac80b7 0x22405385b70029) (w 0x12142948cff178e 0xa9c4e4808514e6 0x1a64405880914ba 0x50c03e803b09ba)) (q (w 0x1c6c6bb86ff0022 0x19b402685ff11e2 0x6c5fc805b003e 0x343c048893e802b) (w 0x7c2e382a71392 0x202410d86988077 0x7c4788d770076 0xee33685ff0036))) (q (q (w 0x14b415c8063007d 0xec5fc403f8a5e 0x87400a804d0036 0x11e41e740158036) (w 0xaa416184b1008a 0x2dec26e81851672 0x6c00f8ed50672 0x3b5201dc01502aa)) (q (w 0x86c5bd80458672 0x540aa801b0076 0x1aea000c0150002 0xee0aa8a5d008a) (w 0xec40582130d31 0x87400a801b0002 0x120c01e40018036 0xae42228362802b)))) (q (q (q (w 0xee32a86d08037 0x3ca01ec0bd004d 0x7c01a80c501be 0x401a40458002) (w 0xa5463b806e80b7 0xa9c4e4803d00e2 0xb40588ceb1012 0x11402b805b0062)) (q (w 0x19b4011801f0b8e 0x374077403d8002 0xdcc0168a9f013e 0xd40628071052a) (w 0x404b8023003e 0x15741234045807a 0x333412f809f1382 0x121401a8099005a))) (q (q (w 0x7c01e804500ae 0x14c00080970046 0x600080550002 0x7d40e381cb04d1) (w 0x1a415d802b050e 0x1c279846f158e 0x78414381f4803f 0x36c56381c7034e)) (q (w 0x2011c00709fe 0xd1c0034001860a 0xf604d80008057 0x1c12022c6af0001) (w 0x1662029c69914ce 0x284005405588f2 0x24bc1bb80868017 0x1864014815480b7)))))))) (q (q (q (q (q (q (q (w 0x24a465889608053 0x1be184800680c7 0x1a03ec1a7000d 0xd5400340858352) (w 0x2261a98006810f 0x1a048c2bd000d 0x340d140938582 0x25e15a8006801b)) (q (w 0x1a04cc0c3000d 0x2234003409f939a 0x29e68a80068147 0x1a056ca69000d) (w 0x35fc00340b99ab6 0x17e02f80068187 0x1a064ce47000d 0x20400340d9958e))) (q (q (w 0x36e06d80068103 0x8a003c0a9000d 0x2640f040a998ea 0x165a077c0931b86) (w 0x58463a867d0cfe 0x280c0e981a503ee 0x36400380690392 0x25da079c4f31672)) (q (w 0x23e15380a1011e 0x2861b580a7016d 0x2e201dc3790075 0x5bc07340b78132) (w 0x191c0d98aba81cf 0x105c2578af281eb 0x71424081ef0022 0x2e4040820f0322)))) (q (q (q (w 0x784034806b0186 0x3b6c23d80d9081e 0x110c066800109ea 0x39c04d40119d92) (w 0x218434c8809054e 0x403780c30152 0xc147648443019a 0x962035c011008a)) (q (w 0x4c04d40a98bb6 0x202400185db1262 0x22d403580a915f6 0x2ba008c0010022) (w 0x2f1a009c0110bb6 0x26c2948baf0b7a 0x202c52e8a370002 0x44320806b8d32))) (q (q (w 0x460098061060a 0x2f404a80dd00b5 0x25402d40138022 0x8bc05b806c80b7) (w 0x4546e180cb0cee 0x2d5403e81c90cc2 0x13fc23d80a501d2 0xdcc05e801300b6)) (q (w 0x4e29280110002 0xae202dc0bd0021 0xd2c3388021011e 0x2bec5bd88091026) (w 0x1140aa805b012a 0x1240d680f30436 0x171c297852d0026 0x4e01e866d0022))))) (q (q (q (q (w 0x7d2012c0250021 0x3a404b81c90cfa 0x151c03484b30106 0x22404383cd04f6) (w 0x18600880010146 0x36c03e81c901dd 0x1b603080110002 0x24c04081c91b85)) (q (w 0x1b42a58c7500d2 0x9423d8b5500c2 0x254022805309ba 0x4c0088001017a) (w 0x6b4079821a804b 0x124022830500a6 0x4e0088013004a 0xa9c04a806b00c5))) (q (q (w 0x4410a8afb1012 0x33340358b7c804b 0x8544788095004a 0x9601e80110026) (w 0xa9c42b800b12d1 0x14a4297834b14ba 0x14c5bd880b1012 0x4410a809515f6)) (q (w 0x9405e800b82aa 0x4e0088013007a 0x202400185ed006d 0x63c0084017802e) (w 0x87401e805b002e 0x544bc40178026 0x263c1a5803b0062 0x19c401085ed133a)))) (q (q (q (w 0x4b44048813054e 0x2dec02986990016 0x85412a8305017a 0x8740228155002e) (w 0x30dc005c0130022 0x6d42d285c48027 0x24c41081930fce 0x28c29284af0d72)) (q (w 0x3941db83cd01ae 0x400984ff00a2 0x2fe402080470022 0x56005804502aa) (w 0x264040808503c1 0xf34051809f0122 0x13fc23d805116aa 0x400a81570026))) (q (q (w 0x2fe402080470022 0x14a401e40018016 0x8545f2830500a6 0x2c00880450002) (w 0x272005c0350003 0x272400186d101ea 0x2bf40698809054e 0x15c10a802d0162)) (q (w 0x1c405080df0062 0x9c2f9802f017a 0xe00580010022 0xc65483430059) (w 0x2842f9802f0016 0x41828011004e 0x19c000c00100f6 0x2e00081488007)))))) (q (q (q (q (q (w 0xc09d80051531 0x406340118002 0xcc0028ada8027 0x13400ac0010006) (w 0x8600080178266 0xfa00fc06f003d 0x20ac0dd87870b5a 0x191c05a8f1f058e)) (q (w 0x78410c82870d0e 0x4cc1b8833908f6 0x2c00180d5024e 0x5d421f40258002) (w 0x2540128064804f 0x13cc06c8453003e 0x5400985ff01a2 0x7e00080210266))) (q (q (w 0xfc07e821b16a5 0x1bc03b87870046 0x20b441586330a4a 0x294450780390536) (w 0x122c2b08a9f1a1e 0x168c010801f01d6 0x17fc1b8833901a2 0x40098133002a)) (q (w 0x88a00ac00b0006 0x128c254800d01f2 0x1d0c00783bd00b2 0x2ec19083f90452) (w 0x19642b387bb0df6 0x283c41088250cae 0x33fc14e829b016a 0x168c17b8529090a)))) (q (q (q (w 0x38c09983710672 0x5c001800b0002 0x406881dd002a 0x5600080d1061a) (w 0x231417740178136 0x7e27c806f08de 0x3dc086807500fd 0xbcc5d784a90e7a)) (q (w 0x9dc605876d04ea 0x33b437d82970096 0x1eec39f8a5d0f16 0x20ac41986330c62) (w 0x12140788b09105a 0x86001800b0a52 0x8e001834d004d 0x1bec25480f700fd))) (q (q (w 0x20941de87bb0b92 0x33c5e3801d1042 0x1e41fc876d001e 0x14a401184850642) (w 0x1722007c0030016 0xba43dd877f01da 0x18cc31885bd105a 0x19640de83970da2)) (q (w 0x159c2b28023001e 0x49c04a81d70042 0x1214294808d003e 0x77418b85a301c6) (w 0x3e00080030016 0x5e463a816100a9 0x11bc06188c5013e 0x13cc06c806900de))))) (q (q (q (q (w 0xa646fa811e803b 0x144439f8a5d0b62 0x37f4416882b0a5e 0xcc0028a83072e) (w 0x49c0eb86af0276 0x168c336800f003a 0x5c009801501a2 0xc3400080030016)) (q (w 0x1712007c00101a2 0x1e841e385df001a 0x1743a28187083e 0x37d4025860f0c1a) (w 0x1f9c52e87eb062a 0x14bc296882d1056 0x140088b63178a 0x1254357813b0066))) (q (q (w 0x122c00a80d10b46 0x3c07580170ac2 0x1600080030016 0x14a400886af0029) (w 0x3ac00b856101c6 0xc0008005001e 0x3600080aa800b 0x3ca007c0bd0009)) (q (w 0x46002808b0092 0x20b41378d0f0099 0x2cf43be877f14ba 0xdc4093801101d6) (w 0xc0098133001e 0x31419d40158002 0x540a780050026 0x7fc00c40178002)))) (q (q (q (w 0xc9430c865d0a4a 0x1e1c3f1826f14e2 0x13cc1b98a5314ba 0x49c1b88339000a) (w 0x10f200cc0010006 0x2d6c68786310246 0x20b43f18df514e2 0x1df43bf8a5d0f0e)) (q (w 0x35400c80eb167a 0xdc41808017024e 0x4c00a814f0672 0xc00584950266) (w 0x135a00ac09b0002 0x2b7a00bc3f11c82 0x12bc54c80c900be 0x158406b852518ea))) (q (q (w 0x3ac07284170276 0x11ec27f80bf008e 0x4c00280bd06e6 0x660008003002a) (w 0x7600281210025 0xcbc0568731014d 0x5400e80eb0436 0x400c80fd000a)) (q (w 0x5c2bb84d28033 0x13cc1b9800707e2 0x1e00c8013000a 0x149414c829705a1) (w 0x1e2c06d86e1099a 0x86c0c6877f00ee 0x1ebc416882b09ba 0x158424580d31962))))))) (q (q (q (q (q (w 0x142e3800701d6 0x640eb8127002a 0xcf2003c0010016 0x4c00283730022) (w 0x27dc09d40118002 0x242ea86470cba 0x133414c81b307a6 0x1dc3f586e1059e)) (q (w 0x20b4415818d0efe 0x122c0698cb10f5e 0x5f400880eb0ac2 0x49c04a81d7000e) (w 0x142e380150032 0x1e00580030002 0xac070807303b1 0x400280ad014e))) (q (q (w 0xc4004c0fd065e 0x460008013000a 0x294456d81510085 0x50400181c3056e) (w 0x49c25e804d0066 0x460008011012a 0x1bec094804f0035 0x194c3dd8715054e)) (q (w 0x2084411881b104a 0x120c137837115b6 0x2c019813b01c6 0x1340a080010006) (w 0x2cc007814f0602 0x4407580e30906 0x40038005042a 0xc5b385208017)))) (q (q (q (w 0x49c04a800d0282 0x400880eb0016 0x53c014833a8017 0x1401988f1018e) (w 0x31a006c0030002 0x3e0008005022e 0x4600382150009 0x4c23d87ad0821)) (q (w 0x1eec03b8add076e 0x38c29486b91042 0x3ac00280bd000e 0x3c00880030002) (w 0x24007c00d0016 0x36945d740098002 0x7e400480eb09be 0x14a4006800f01fa))) (q (q (w 0x400380e30016 0x29c406040098006 0x7e45d787bb1042 0x2c2948033199a) (w 0x14008800701c6 0x2eba006c0030002 0x191c54287bb03f2 0x3435c83971042)) (q (w 0x38c0058529000a 0x240eb8011000e 0x3aa001c0030002 0x2c0eb8003049a) (w 0x40088009024e 0x1043e 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  intro h12 h32 h48 h50 h52 h58 h59 h63 h64 h114 h123 h125
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u76 := (R u12 Z527 12)
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474192 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1013,Z1821,Z2703⟩,⟨⟨(R u71 Z308 71),Z3942,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1190,Z2061,Z2901⟩,⟨⟨(R u12 Z552 12),(R Z4040 u48 48),(R u12 Z552 12),(R u12 Z552 12)⟩,(R u32 (R u12 Z1392 12) 32),Z2261,Z3337⟩,⟨⟨(R u1 Z798 1),Z4134,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u63 Z1550 63),(R Z2434 u127 127),Z3578⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3876,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1067 6),(R Z1875 u5 5),(R u50 Z2759 50)⟩,⟨⟨(R u1 Z373 1),Z3962,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1269,Z2135,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u6 Z641 6),Z4060,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1440,(R u125 Z2305 125),Z3390⟩,⟨⟨(R u50 Z863 50),Z4160,(R u50 Z863 50),(R u50 Z863 50)⟩,(R (R u32 Z1612 32) u64 64),Z2487,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3902,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1102 70),(R u70 Z1950 70),(R Z2801 u114 114)⟩,⟨⟨Z457,Z3984,Z457,Z457⟩,(R (R Z1320 u89 89) u122 122),Z2177,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4081,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1490,Z2360,Z3467⟩,⟨Z921,(R u50 Z1705 50),(R u52 (R u50 Z2557 50) 52),Z3716⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3922,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1142 71),(R u71 Z2000 71),Z2838⟩,⟨⟨Z519,Z4004,Z519,Z519⟩,(R (R Z1374 u89 89) u123 123),Z2226,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R u71 Z721 71),Z4113,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1528 u96 96),(R u63 Z2394 63),Z3531⟩,⟨Z957,Z1771,(R u52 Z2652 52),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3858,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1027 u5 5),Z1830,Z2713⟩,⟨⟨(R u71 Z312 71),Z3948,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1210 u96 96),(R u57 Z2074 57),Z2909⟩,⟨⟨Z596,Z4045,Z596,Z596⟩,Z1403,(R Z2273 u76 76),Z3352⟩,⟨⟨(R u1 Z811 1),Z4138,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1572,Z2466,Z3593⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3881,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1074 6),(R Z1901 u69 69),(R u50 Z2764 50)⟩,⟨⟨(R u65 Z399 65),Z3968,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1291 u58 58),(R Z2142 u58 58),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u6 Z650 6),Z4066,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1452 u61 61),Z2335,Z3427⟩,⟨Z876,(R u1 Z1647 1),(R u57 (R u50 Z2497 50) 57),Z3651⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3908,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u7 Z1113 7),(R u7 Z1967 7),(R u63 Z2808 63)⟩,⟨⟨Z474,Z3988,Z474,Z474⟩,(R Z1344 u59 59),(R Z2194 u59 59),Z3198⟩,⟨⟨(R u7 Z694 7),Z4086,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1494 32),Z2367,Z3500⟩,⟨Z928,Z1721,(R u52 Z2600 52),Z3724⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3928,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),Z2005,(R Z2856 u127 127)⟩,⟨⟨(R u12 Z528 12),Z4008,(R u12 Z528 12),(R u12 Z528 12)⟩,(R u12 Z1378 12),(R u12 Z2233 12),Z3317⟩,⟨⟨(R u71 Z729 71),Z4118,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1533 u96 96),(R u63 Z2399 63),Z3546⟩,⟨Z978,Z1778,(R u52 Z2656 52),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1041,(R Z1848 u116 116),(R Z2724 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3952,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1225 57),(R u57 Z2081 57),(R u57 Z2927 57)⟩,⟨⟨(R Z605 u5 5),Z4051,(R Z605 u5 5),(R Z605 u5 5)⟩,(R (R Z1422 u76 76) u96 96),Z2281,Z3376⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4144 u48 48),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1585 u96 96) u127 127),Z2473,Z3615⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,(R u70 Z1086 70),(R u6 Z1923 6),(R u50 Z2770 50)⟩,⟨⟨(R u12 Z424 12),Z3972,(R u12 Z424 12),(R u12 Z424 12)⟩,(R Z1295 u58 58),(R (R Z2164 u105 105) u122 122),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u70 Z661 70),Z4071,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,Z2346,Z3436⟩,⟨(R Z897 u114 114),(R u65 Z1670 65),(R u57 Z2506 57),Z3665⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3912,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u7 Z1122 7),(R u7 Z1974 7),(R u63 Z2817 63)⟩,⟨⟨(R u12 Z481 12),Z3994,(R u12 Z481 12),(R u12 Z481 12)⟩,(R Z1348 u59 59),Z2214,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4103,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1500,Z2372,Z3508⟩,⟨Z935,(R Z1744 u114 114),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3741⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3932,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1158,Z2042,(R u52 Z2866 52)⟩,⟨⟨(R u12 Z533 12),Z4012,(R u12 Z533 12),(R u12 Z533 12)⟩,(R u32 Z1382 32),(R u12 Z2243 12),Z3321⟩,⟨⟨Z739,Z4123,Z739,Z739⟩,(R u63 (R u32 Z1538 32) 63),Z2410,Z3563⟩,⟨Z988,Z1786,(R u52 (R u50 Z2660 50) 52),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1057,Z1852,Z2753⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3958,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1232 57),Z2121,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z619,(R Z4055 u48 48),Z619,Z619⟩,Z1431,(R Z2299 u61 61),Z3384⟩,⟨⟨(R u50 Z854 50),Z4155,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u32 Z1601 32),Z2483,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3897,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1095 70),(R u70 Z1938 70),Z2783⟩,⟨⟨(R u12 Z434 12),Z3976,(R u12 Z434 12),(R u12 Z434 12)⟩,Z1312,(R (R Z2168 u105 105) u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4075,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1485 32),Z2356,Z3443⟩,⟨Z907,Z1695,(R u50 Z2548 50),Z3708⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3918,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1129 7),(R u71 Z1991 71),(R u63 Z2824 63)⟩,⟨⟨Z500,Z3998,Z500,Z500⟩,(R (R Z1370 u89 89) u123 123),(R Z2221 u123 123),Z3301⟩,⟨⟨Z709,Z4108,Z709,Z709⟩,Z1516,Z2380,Z3519⟩,⟨Z945,Z1754,(R u52 (R u50 Z2648 50) 52),Z3750⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3936,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 Z1174 32),Z2051,Z2888⟩,⟨⟨(R u12 Z543 12),Z4036,(R u12 Z543 12),(R u12 Z543 12)⟩,(R u32 (R u12 Z1387 12) 32),Z2254,Z3328⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z4128,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,(R u63 (R u32 Z1543 32) 63),Z2419,Z3570⟩,⟨(R Z1001 u116 116),Z1798,(R u52 Z2664 52),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1019,Z1826,Z2704⟩,⟨⟨(R u71 Z309 71),Z3945,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1193,(R u57 Z2067 57),(R Z2906 u116 116)⟩,⟨⟨(R u12 Z553 12),Z4042,(R u12 Z553 12),(R u12 Z553 12)⟩,(R u32 Z1393 32),Z2263,Z3339⟩,⟨⟨(R u1 Z804 1),Z4135,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 Z1552 63),Z2462,Z3579⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3877,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1069 6),(R Z1876 u5 5),(R u50 Z2760 50)⟩,⟨⟨(R u1 Z379 1),(R Z3963 u48 48),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1274,(R Z2138 u58 58),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u6 Z642 6),Z4061,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1445,(R Z2324 u105 105),Z3422⟩,⟨⟨Z866,Z4162,Z866,Z866⟩,(R (R u32 Z1613 32) u64 64),(R u57 (R u50 Z2490 50) 57),Z3642⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3905,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u70 Z1103 70),(R u70 Z1951 70),(R Z2802 u114 114)⟩,⟨⟨Z466,Z3985,Z466,Z466⟩,Z1322,Z2183,(R u125 Z3187 125)⟩,⟨⟨Z686,(R Z4082 u48 48),Z686,Z686⟩,Z1491,Z2361,Z3491⟩,⟨Z924,(R u50 Z1707 50),(R u50 Z2560 50),Z3718⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3923 u48 48),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1144 71),(R u71 Z2002 71),Z2839⟩,⟨⟨(R Z521 u76 76),Z4005,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1375,(R u12 Z2227 12),(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R u71 Z723 71),Z4114,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1529 u96 96),Z2395,Z3534⟩,⟨(R u52 Z958 52),Z1774,(R u52 Z2653 52),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1030 u5 5),Z1832,Z2716⟩,⟨⟨(R u71 Z313 71),Z3949,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1213 u96 96),(R u57 Z2076 57),(R Z2910 u116 116)⟩,⟨⟨Z599,Z4046,Z599,Z599⟩,Z1405,Z2276,Z3372⟩,⟨⟨(R u65 Z821 65),(R Z4141 u48 48),(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1582 u96 96) u127 127),Z2467,Z3596⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3882,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1076 6),(R Z1904 u69 69),(R u50 Z2766 50)⟩,⟨⟨(R u65 Z405 65),Z3969,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1292 u58 58),(R Z2143 u58 58),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u6 Z651 6),Z4067,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1453 u61 61),Z2336,Z3432⟩,⟨Z882,(R u1 Z1649 1),(R u57 Z2499 57),Z3654⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3909,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1116 7),(R u7 Z1968 7),(R u63 Z2811 63)⟩,⟨⟨(R u12 Z477 12),Z3991,(R u12 Z477 12),(R u12 Z477 12)⟩,(R Z1345 u59 59),(R Z2195 u59 59),(R Z3210 u122 122)⟩,⟨⟨(R u7 Z695 7),Z4087,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1496 32),Z2368,Z3501⟩,⟨Z929,Z1724,Z2606,Z3733⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3929,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),Z2011,(R Z2858 u127 127)⟩,⟨⟨(R u12 Z530 12),Z4009,(R u12 Z530 12),(R u12 Z530 12)⟩,Z1379,Z2237,Z3318⟩,⟨⟨(R u71 Z730 71),Z4119,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1534,(R u63 Z2401 63),Z3547⟩,⟨Z979,Z1780,(R u52 Z2657 52),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1051 u69 69),(R Z1849 u116 116),(R Z2725 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3955,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1226 57),(R u57 Z2083 57),(R u57 Z2928 57)⟩,⟨⟨Z607,Z4052,Z607,Z607⟩,(R (R Z1426 u76 76) u96 96),Z2283,Z3378⟩,⟨⟨Z845,(R Z4145 u48 48),Z845,Z845⟩,(R u32 Z1589 32),Z2474,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1089 70),(R u6 Z1924 6),(R u50 Z2771 50)⟩,⟨⟨(R u12 Z425 12),Z3973,(R u12 Z425 12),(R u12 Z425 12)⟩,Z1306,(R Z2165 u105 105),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u70 Z664 70),Z4072,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1482 32),Z2348,Z3437⟩,⟨Z898,(R u65 Z1673 65),(R u52 (R u50 Z2542 50) 52),Z3670⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3915,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u7 Z1124 7),(R u7 Z1976 7),(R u63 Z2820 63)⟩,⟨⟨(R u12 Z484 12),Z3995,(R u12 Z484 12),(R u12 Z484 12)⟩,Z1353,(R (R Z2217 u105 105) u123 123),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4104,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1512,Z2374,Z3509⟩,⟨Z937,Z1746,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3742⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3933,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1163,Z2043,(R u52 Z2878 52)⟩,⟨⟨(R u12 Z534 12),Z4032,(R u12 Z534 12),(R u12 Z534 12)⟩,(R u12 Z1383 12),Z2250,Z3322⟩,⟨⟨(R u32 (R u12 Z745 12) 32),(R Z4124 u48 48),(R u32 (R u12 Z745 12) 32),(R u32 (R u12 Z745 12) 32)⟩,(R u32 Z1539 32),Z2412,Z3564⟩,⟨Z994,Z1789,(R u52 (R u50 Z2661 50) 52),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1060 6),Z1860,(R u50 Z2754 50)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3959,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1234 57),Z2124,Z3097⟩,⟨⟨(R Z627 u69 69),Z4057,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1433,(R Z2300 u61 61),Z3385⟩,⟨⟨Z856,Z4156,Z856,Z856⟩,(R (R u32 Z1609 32) u64 64),Z2484,Z3623⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3899,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1097 70),(R u70 Z1944 70),Z2793⟩,⟨⟨(R u12 Z437 12),Z3981,(R u12 Z437 12),(R u12 Z437 12)⟩,(R (R Z1317 u89 89) u122 122),(R Z2169 u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4078,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,Z2357,Z3445⟩,⟨Z913,(R u50 Z1699 50),(R u50 Z2551 50),Z3710⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3919,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1130 7),(R u71 Z1993 71),Z2829⟩,⟨⟨Z512,(R Z3999 u48 48),Z512,Z512⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),Z3302⟩,⟨⟨(R u71 Z714 71),Z4109,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1517,Z2381,Z3521⟩,⟨Z947,Z1760,(R u52 (R u50 Z2649 50) 52),Z3754⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3939,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 Z1178 32),Z2054,Z2893⟩,⟨⟨(R u12 Z548 12),Z4037,(R u12 Z548 12),(R u12 Z548 12)⟩,(R u32 Z1388 32),Z2255,Z3331⟩,⟨⟨(R (R Z791 u76 76) u96 96),Z4129,(R (R Z791 u76 76) u96 96),(R (R Z791 u76 76) u96 96)⟩,(R u63 (R u32 Z1544 32) 63),Z2421,Z3572⟩,⟨(R Z1002 u116 116),Z1799,(R u52 Z2666 52),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1022,Z1827,Z2707⟩,⟨⟨(R u71 Z310 71),Z3946,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1196,(R u57 Z2070 57),(R Z2907 u116 116)⟩,⟨⟨Z580,Z4043,Z580,Z580⟩,(R u32 (R u12 Z1394 12) 32),Z2266,Z3341⟩,⟨⟨(R u1 Z806 1),Z4136,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u63 Z1553 63),Z2463,Z3589⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3879,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1071 6),Z1883,Z2761⟩,⟨⟨(R u1 Z386 1),(R Z3964 u48 48),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1277,(R Z2140 u58 58),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u6 Z644 6),Z4063,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1450 u61 61),Z2329,Z3424⟩,⟨⟨Z872,Z4163,Z872,Z872⟩,Z1640,(R u57 (R u50 Z2493 50) 57),Z3644⟩⟩,⟨⟨⟨Z164,Z3906,Z164,Z164⟩,Z1105,Z1952,(R Z2804 u114 114)⟩,⟨⟨(R Z468 u76 76),Z3986,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1334,(R Z2191 u59 59),(R u125 Z3192 125)⟩,⟨⟨(R u7 Z688 7),Z4084,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1492 32),Z2362,Z3495⟩,⟨Z925,(R u50 Z1710 50),(R (R u50 Z2566 50) u58 58),Z3719⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3924 u48 48),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1146 71),(R u71 Z2003 71),Z2844⟩,⟨⟨(R Z522 u76 76),Z4006,(R Z522 u76 76),(R Z522 u76 76)⟩,(R u32 Z1376 32),Z2231,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R u71 Z726 71),(R Z4115 u48 48),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1530 u96 96),(R u63 Z2396 63),Z3540⟩,⟨(R u52 Z964 52),Z1775,(R u52 Z2654 52),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1031,Z1838,(R Z2721 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3950,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1220 57),(R u57 Z2078 57),(R Z2911 u116 116)⟩,⟨⟨(R Z601 u5 5),Z4048,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1410,Z2278,Z3373⟩,⟨⟨(R u65 Z824 65),(R Z4142 u48 48),(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1583 u96 96) u127 127),Z2469,Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3883,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1077 6),(R u6 Z1912 6),Z2767⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3970,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1293 u58 58),Z2156,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u6 Z653 6),Z4068,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1454 u61 61),Z2337,Z3433⟩,⟨(R Z894 u114 114),(R u1 Z1653 1),(R u57 Z2502 57),Z3656⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3910,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1118 7),(R u7 Z1971 7),(R u63 Z2814 63)⟩,⟨⟨(R u12 Z478 12),Z3992,(R u12 Z478 12),(R u12 Z478 12)⟩,(R Z1346 u59 59),(R Z2196 u59 59),(R u63 Z3231 63)⟩,⟨⟨(R u7 Z697 7),Z4088,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1497 32),Z2369,Z3503⟩,⟨Z931,Z1730,Z2639,Z3735⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3930,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1155 71),(R Z2033 u48 48),Z2859⟩,⟨⟨(R u12 Z531 12),Z4010,(R u12 Z531 12),(R u12 Z531 12)⟩,(R u32 Z1380 32),(R u12 Z2238 12),Z3319⟩,⟨⟨(R u71 Z732 71),Z4120,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1535 32),(R Z2404 u48 48),Z3550⟩,⟨Z982,Z1783,(R u52 (R u50 Z2658 50) 52),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1053 u69 69),(R Z1850 u116 116),(R Z2726 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3956,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1229 57),Z2117,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z610,Z4053,Z610,Z610⟩,(R (R Z1427 u76 76) u96 96),Z2289,Z3380⟩,⟨⟨Z847,Z4153,Z847,Z847⟩,(R u32 Z1590 32),Z2479,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3895,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1091 70),(R u6 Z1925 6),Z2781⟩,⟨⟨Z431,Z3974,Z431,Z431⟩,Z1307,(R (R Z2166 u105 105) u122 122),Z3158⟩,⟨⟨(R u70 Z667 70),Z4073,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1483 32),(R Z2351 u48 48),Z3439⟩,⟨Z900,(R u65 Z1679 65),(R u52 (R u50 Z2545 50) 52),Z3689⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3916,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u7 Z1126 7),(R u7 Z1977 7),(R u63 Z2821 63)⟩,⟨⟨Z490,Z3996,Z490,Z490⟩,Z1356,(R (R Z2219 u105 105) u123 123),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u7 Z704 7),(R Z4105 u48 48),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1513,Z2377,Z3512⟩,⟨Z939,Z1748,(R (R Z2645 u116 116) u123 123),Z3746⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3934,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u32 Z1168 32),Z2045,(R Z2883 u64 64)⟩,⟨⟨(R u12 Z537 12),Z4033,(R u12 Z537 12),(R u12 Z537 12)⟩,(R u12 Z1385 12),Z2251,Z3324⟩,⟨⟨(R u32 (R u12 Z751 12) 32),Z4126,(R u32 (R u12 Z751 12) 32),(R u32 (R u12 Z751 12) 32)⟩,(R u32 Z1540 32),Z2413,Z3566⟩,⟨(R Z999 u116 116),Z1794,(R u52 (R u50 Z2662 50) 52),Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3874,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1063 6),Z1866,Z2755⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3960,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1235 57),Z2130,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z633,Z4058,Z633,Z633⟩,Z1436,(R Z2301 u61 61),Z3386⟩,⟨⟨(R u50 Z858 50),Z4158,(R u50 Z858 50),(R u50 Z858 50)⟩,(R (R u32 Z1610 32) u64 64),Z2485,Z3629⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3900,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1099 70),(R u70 Z1947 70),Z2794⟩,⟨⟨Z440,Z3982,Z440,Z440⟩,(R (R Z1318 u89 89) u122 122),Z2170,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4079,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,Z2358,Z3446⟩,⟨Z916,(R u50 Z1701 50),(R u52 (R u50 Z2553 50) 52),Z3713⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3920,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1132,(R u71 Z1994 71),Z2833⟩,⟨⟨Z513,(R Z4000 u48 48),Z513,Z513⟩,(R (R Z1372 u89 89) u123 123),Z2223,Z3304⟩,⟨⟨(R u71 Z717 71),Z4110,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1525,Z2382,Z3522⟩,⟨Z951,Z1763,(R u52 (R u50 Z2650 50) 52),Z3756⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3940,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1181 32),Z2059,Z2894⟩,⟨⟨(R u12 Z550 12),Z4038,(R u12 Z550 12),(R u12 Z550 12)⟩,(R u12 Z1389 12),Z2257,Z3333⟩,⟨⟨Z792,Z4130,Z792,Z792⟩,(R u63 Z1547 63),(R Z2432 u127 127),Z3574⟩,⟨(R Z1003 u116 116),Z1803,(R u52 Z2667 52),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1025 u5 5),Z1829,Z2712⟩,⟨⟨(R u71 Z311 71),Z3947,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1202,(R u57 Z2072 57),(R Z2908 u116 116)⟩,⟨⟨Z590,Z4044,Z590,Z590⟩,(R u12 Z1395 12),(R Z2271 u76 76),Z3351⟩,⟨⟨(R u1 Z809 1),Z4137,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1571,Z2464,Z3591⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3880,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1073 6),(R Z1900 u69 69),Z2762⟩,⟨⟨(R u65 Z396 65),Z3967,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1290,(R Z2141 u58 58),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u6 Z648 6),Z4065,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1451 u61 61),Z2334,Z3425⟩,⟨⟨Z873,Z4165,Z873,Z873⟩,(R u1 Z1644 1),(R u57 (R u50 Z2496 50) 57),Z3645⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3907,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1110,Z1958,Z2806⟩,⟨⟨(R Z469 u76 76),Z3987,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1339,(R Z2193 u59 59),(R u125 Z3193 125)⟩,⟨⟨(R u7 Z691 7),Z4085,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1493 32),Z2366,Z3498⟩,⟨Z926,Z1715,Z2594,Z3722⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3927,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),(R u71 Z2004 71),Z2845⟩,⟨⟨(R Z524 u76 76),Z4007,(R Z524 u76 76),(R Z524 u76 76)⟩,Z1377,(R u12 Z2232 12),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u71 Z727 71),Z4117,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1531 u96 96),(R u63 Z2398 63),Z3545⟩,⟨Z972,Z1777,(R u52 Z2655 52),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1035,(R Z1846 u116 116),(R Z2722 u61 61)⟩,⟨⟨Z315,Z3951,Z315,Z315⟩,(R u57 Z1223 57),(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨(R Z602 u5 5),Z4049,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1416,Z2280,Z3375⟩,⟨⟨(R u65 Z830 65),(R Z4143 u48 48),(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1584 u96 96) u127 127),Z2472,Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3884,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1079,(R u6 Z1914 6),Z2768⟩,⟨⟨Z421,Z3971,Z421,Z421⟩,(R Z1294 u58 58),Z2161,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z656,(R Z4069 u48 48),Z656,Z656⟩,(R Z1475 u89 89),Z2339,Z3434⟩,⟨(R Z896 u114 114),Z1661,(R u57 Z2505 57),Z3663⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3911,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1120 7),(R u7 Z1973 7),(R u63 Z2815 63)⟩,⟨⟨(R u12 Z480 12),Z3993,(R u12 Z480 12),(R u12 Z480 12)⟩,(R Z1347 u59 59),Z2203,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4102,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1499,Z2371,Z3505⟩,⟨Z933,(R Z1742 u114 114),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3739⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3931,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1156 71),(R Z2035 u48 48),Z2863⟩,⟨⟨(R u12 Z532 12),Z4011,(R u12 Z532 12),(R u12 Z532 12)⟩,(R u32 (R u12 Z1381 12) 32),(R u12 Z2239 12),Z3320⟩,⟨⟨Z735,Z4121,Z735,Z735⟩,(R u32 Z1537 32),Z2409,Z3560⟩,⟨Z985,Z1784,(R u52 (R u50 Z2659 50) 52),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1056 u69 69),(R Z1851 u116 116),(R Z2749 u113 113)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3957,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1231 57),Z2118,Z3052⟩,⟨⟨Z618,Z4054,Z618,Z618⟩,Z1428,(R Z2297 u61 61),Z3382⟩,⟨⟨(R u50 Z849 50),Z4154,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u32 Z1595 32),Z2482,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3896,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1093 70),(R u70 Z1935 70),Z2782⟩,⟨⟨(R u12 Z433 12),Z3975,(R u12 Z433 12),(R u12 Z433 12)⟩,Z1309,(R (R Z2167 u105 105) u122 122),Z3178⟩,⟨⟨(R u70 Z670 70),Z4074,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1484 32),(R Z2353 u48 48),Z3441⟩,⟨Z903,Z1693,(R u50 Z2547 50),Z3707⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3917,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1127 7),(R u7 Z1978 7),(R u63 Z2823 63)⟩,⟨⟨Z493,Z3997,Z493,Z493⟩,Z1365,(R (R Z2220 u105 105) u123 123),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R u7 Z706 7),Z4107,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1514,Z2379,Z3517⟩,⟨Z942,Z1751,(R (R Z2646 u113 113) u123 123),Z3749⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3935,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u32 Z1172 32),Z2049,Z2887⟩,⟨⟨(R u12 Z540 12),Z4034,(R u12 Z540 12),(R u12 Z540 12)⟩,(R u32 Z1386 32),Z2252,Z3327⟩,⟨⟨Z769,Z4127,Z769,Z769⟩,(R u63 (R u32 Z1541 32) 63),Z2415,Z3569⟩,⟨(R Z1000 u116 116),Z1795,(R u52 (R u50 Z2663 50) 52),Z3826⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,(R u6 Z1065 6),Z1869,(R u50 Z2758 50)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3961,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1237,Z2132,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u6 Z638 6),Z4059,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1439,(R Z2302 u61 61),Z3388⟩,⟨⟨(R u50 Z860 50),Z4159,(R u50 Z860 50),(R u50 Z860 50)⟩,(R (R u32 Z1611 32) u64 64),Z2486,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3901,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1100 70),(R u70 Z1949 70),(R Z2800 u114 114)⟩,⟨⟨Z454,Z3983,Z454,Z454⟩,(R (R Z1319 u89 89) u122 122),Z2171,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u70 Z677 70),Z4080,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,Z2359,Z3458⟩,⟨Z919,Z1704,(R u52 (R u50 Z2554 50) 52),Z3715⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3921,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1139 71),(R u71 Z1997 71),Z2836⟩,⟨⟨Z516,Z4003,Z516,Z516⟩,(R Z1373 u123 123),Z2225,Z3307⟩,⟨⟨(R u71 Z720 71),Z4111,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1526,Z2393,Z3524⟩,⟨(R u52 Z955 52),Z1769,(R u52 (R u50 Z2651 50) 52),Z3757⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3941,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1186,Z2060,Z2895⟩,⟨⟨(R u12 Z551 12),Z4039,(R u12 Z551 12),(R u12 Z551 12)⟩,(R u12 Z1391 12),Z2260,Z3335⟩,⟨⟨(R u1 Z795 1),(R Z4132 u48 48),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 Z1549 63),(R Z2433 u127 127),Z3575⟩,⟨Z1004,(R u52 Z1805 52),Z2700,Z3835⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
