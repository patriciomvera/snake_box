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
private def s2474192 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16644104312) (lf 155653) (lf 155653)) (lf 12684992683) (lf 7449747535) (lf 203416228479026)) (node (node (lf 1433745) (lf 117660227125306) (lf 1433745) (lf 1433745)) (lf 11437260579116744491030) (lf 122060287959190) (lf 3244303)) (node (lf 50031738740763) (lf 68723570810909) (lf 995415378645057692) (lf 3178833)) (node (lf 99517413531813) (lf 56630687948871) (lf 1925227) (lf 3408255))) (node (node (node (lf 1597587) (lf 14362484822) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 5436465225) (lf 2072701)) (node (node (lf 1712273) (lf 119860995244116) (lf 1712273) (lf 1712273)) (lf 3825639465) (lf 729173) (lf 3424547)) (node (lf 6241624093) (lf 516127) (lf 122610245099727) (lf 3539287)) (node (lf 127005875298467) (lf 4899512329) (lf 68726792478797) (lf 12214255621))) (node (node (node (lf 1122439) (lf 109962437656616) (lf 1122439) (lf 1122439)) (lf 97318524526761) (lf 5839151123) (lf 25636487230)) (node (node (lf 3557007381) (lf 138553095848026) (lf 3557007381) (lf 3557007381)) (lf 136351858475176) (lf 52233044189259) (lf 3375413)) (node (lf 12819095707) (lf 175926021685296) (lf 893027) (lf 3457383)) (node (lf 101716168335497) (lf 50033081294923) (lf 7584211051) (lf 16107044869))) (node (node (node (lf 1679505) (lf 128654940913716) (lf 1679505) (lf 1679505)) (lf 11363464596172608782372) (lf 120960776315028) (lf 3416479)) (node (lf 84023517546408279781031942) (lf 1548349) (lf 51133398294605) (lf 3375425)) (node (lf 11476967587) (lf 5167980613) (lf 925799) (lf 3408249)) (node (lf 837765199746654370) (lf 6241787981) (lf 1076488969238724782) (lf 12483354682)))) (node (node (node (node (lf 548871) (lf 11275477032) (lf 548871) (lf 548871)) (lf 15906218149) (lf 6375989319) (lf 17181909208)) (node (node (lf 1695879) (lf 131953878499386) (lf 1695879) (lf 1695879)) (lf 104465954168982) (lf 1777753) (lf 3162391)) (node (lf 120407194837147) (lf 139100905971885) (lf 6376087639) (lf 3227987)) (node (lf 30239321546787) (lf 118211393167559) (lf 61030076801067) (lf 3539327))) (node (node (node (lf 73733) (lf 15436226662) (lf 73733) (lf 73733)) (lf 16040452267) (lf 7583965257) (lf 208915598639164)) (node (node (lf 5570224147) (lf 136353669906516) (lf 5570224147) (lf 5570224147)) (lf 66524279119913) (lf 729161) (lf 3227943)) (node (lf 14832345237) (lf 4228309039) (lf 6376104025) (lf 3375457)) (node (lf 8486322024707295297670) (lf 119310502125765) (lf 68727060930637) (lf 13422362629))) (node (node (node (lf 4899282953) (lf 126455112319016) (lf 4899282953) (lf 4899282953)) (lf 1080961229026328720) (lf 1744981) (lf 141304224751857)) (node (node (lf 117110136283283) (lf 138553901154406) (lf 117110136283283) (lf 117110136283283)) (lf 33539064487979) (lf 12765570287955625001034) (lf 3522869)) (node (lf 14966841503) (lf 4765294659) (lf 892965) (lf 3457387)) (node (lf 828755251310133384) (lf 12175256455500821782594) (lf 7449960551) (lf 16912449541))) (node (node (node (lf 1679533) (lf 102266795671606) (lf 1679533) (lf 1679533)) (lf 11363464596172608667668) (lf 1761367) (lf 3547567)) (node (lf 819742003734659206) (lf 8389107771) (lf 6241820749) (lf 3522881)) (node (lf 24741763391523) (lf 112713432342723) (lf 7584145481) (lf 3539321)) (node (lf 3288703019) (lf 14027432139) (lf 141303419363537) (lf 14228185172)))) (node (node (node (node (lf 9518817198302440767492) (lf 12215001142) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228259887) (lf 14966989007) (lf 140754200232120)) (node (node (lf 927837191354318982) (lf 117661166649416) (lf 927837191354318982) (lf 927837191354318982)) (lf 3825655861) (lf 5973401685) (lf 3424537)) (node (lf 837756402579759250) (lf 1564735) (lf 778319) (lf 3473749)) (node (lf 56628540203047) (lf 127008023044291) (lf 13355938164155175485482) (lf 139269))) (node (node (node (lf 1122437) (lf 16107315312) (lf 1122437) (lf 1122437)) (lf 1450033) (lf 941365585509941392) (lf 17249050861)) (node (node (lf 10134659219) (lf 128657222615126) (lf 10134659219) (lf 10134659219)) (lf 991289) (lf 136903762043093) (lf 3195179)) (node (lf 4228112411) (lf 105015844192430) (lf 193520355442768) (lf 3514795)) (node (lf 26940786663433) (lf 119310502125705) (lf 139104396091627) (lf 14362001413))) (node (node (node (lf 237585) (lf 138549740404776) (lf 237585) (lf 237585)) (lf 3557187603) (lf 12544200349672429731860) (lf 3162371)) (node (node (lf 954862087519248516) (lf 136355548954736) (lf 954862087519248516) (lf 954862087519248516)) (lf 34638576115739) (lf 12765570287405265141786) (lf 3506487)) (node (lf 2617548835) (lf 6644392003) (lf 7449927751) (lf 3309935)) (node (lf 32438747504683) (lf 1053955576194228418) (lf 7449927727) (lf 1187975))) (node (node (node (lf 647185) (lf 119858981978166) (lf 647185) (lf 647185)) (lf 103366442524820) (lf 12617996333166656897046) (lf 3178765)) (node (lf 5973155863) (lf 68723570860077) (lf 8389369885) (lf 3162439)) (node (lf 29140078370853) (lf 918844288368394372) (lf 925769) (lf 3391869)) (node (lf 3288703013) (lf 15906513101) (lf 1153054011731837104) (lf 14630838362)))) (node (node (node (node (lf 1204359) (lf 13422960712) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 14966972615) (lf 1925339)) (node (node (lf 663569) (lf 131954818023496) (lf 663569) (lf 663569)) (lf 466999) (lf 5973401673) (lf 3162395)) (node (lf 4093878299) (lf 4228309039) (lf 6376087631) (lf 3408215)) (node (lf 100617059377319) (lf 8486466157489704943750) (lf 68727060930667) (lf 11274616837))) (node (node (node (lf 73735) (lf 16912621692) (lf 73735) (lf 73735)) (lf 62125695672361) (lf 5704933443) (lf 141304224653533)) (node (node (lf 1220629) (lf 126458467762266) (lf 1220629) (lf 1220629)) (lf 136901614297257) (lf 136354006221012) (lf 3457327)) (node (lf 6375858207) (lf 4228358193) (lf 811075) (lf 3424613)) (node (lf 97318121824421) (lf 972888033719779464) (lf 139104396091565) (lf 15435874309))) (node (node (node (lf 630813) (lf 116560312827956) (lf 630813) (lf 630813)) (lf 3959840803) (lf 121510599237781) (lf 3227907)) (node (lf 5838659603) (lf 11584834534455803985946) (lf 6241869909) (lf 3506491)) (node (lf 3422871587) (lf 111063963566275) (lf 15973802150) (lf 3424627)) (node (lf 58827831861283) (lf 5167996997) (lf 132507192058031) (lf 12080701492))) (node (node (node (lf 647199) (lf 136351656640566) (lf 647199) (lf 647199)) (lf 11437260579666835947558) (lf 122610110881991) (lf 3293453)) (node (lf 1261056277933621256) (lf 8389107765) (lf 139103053766869) (lf 3162443)) (node (lf 88253503491431971867082756) (lf 47834058006599) (lf 598057) (lf 3506557)) (node (lf 7315365933) (lf 1695823) (lf 1153054011597390000) (lf 15704580202))))) (node (node (node (node (node (lf 286725) (lf 16912449543) (lf 286725) (lf 286725)) (lf 11879686309) (lf 5302214727) (lf 2039929)) (node (node (lf 1695889) (lf 119859250413626) (lf 1695889) (lf 1695889)) (lf 105015777091751) (lf 118761685827734) (lf 3260687)) (node (lf 50031738707987) (lf 95509714816837451367415836) (lf 1135028616763637916) (lf 3211601)) (node (lf 774711505958748292) (lf 98531217785703672605851654) (lf 61030211084363) (lf 3441023))) (node (node (node (lf 1597603) (lf 14630469649) (lf 1597603) (lf 1597603)) (lf 12819243183) (lf 7583965263) (lf 68726792364093)) (node (node (lf 1812111379) (lf 126458065109076) (lf 1812111379) (lf 1812111379)) (lf 466997) (lf 5973385289) (lf 3522851)) (node (lf 10537361557) (lf 4228341815) (lf 122610245099679) (lf 3359067)) (node (lf 127005875364007) (lf 5436416009) (lf 68726792478765) (lf 12214902838))) (node (node (node (lf 1237127) (lf 116559507521576) (lf 1237127) (lf 1237127)) (lf 132503030849705) (lf 6107586627) (lf 25636356158)) (node (node (lf 5704491029) (lf 128658296356966) (lf 5704491029) (lf 5704491029)) (lf 136351858458792) (lf 51133398278171) (lf 3391797)) (node (lf 14966579355) (lf 175926021652528) (lf 811045) (lf 3178857)) (node (lf 101716705222821) (lf 58829979623499) (lf 7584211047) (lf 16107217008))) (node (node (node (lf 1417349) (lf 131953475846196) (lf 1417349) (lf 1417349)) (lf 11363464596172608782356) (lf 118761551593620) (lf 3449251)) (node (lf 118208171532435) (lf 4094124085) (lf 68725718605909) (lf 3408193)) (node (lf 11476983971) (lf 5704851525) (lf 991335) (lf 3424633)) (node (lf 1053937981860438178) (lf 7315529805) (lf 1974385) (lf 13422362631)))) (node (node (node (node (lf 286739) (lf 12080021521) (lf 286739) (lf 286739)) (lf 8707709976289488486564) (lf 7449731143) (lf 17181909176)) (node (node (lf 1433759) (lf 136351925076026) (lf 1433759) (lf 1433759)) (lf 101167352037526) (lf 5973401685) (lf 3227927)) (node (lf 102815008776339) (lf 139100905971869) (lf 778331) (lf 3375445)) (node (lf 30239724216359) (lf 127007486189767) (lf 13355938164705535475786) (lf 57349))) (node (node (node (lf 172037) (lf 15704342545) (lf 172037) (lf 172037)) (lf 12819226791) (lf 101553901283135817486237712) (lf 1711436585126035516)) (node (node (lf 3422773267) (lf 138552693194836) (lf 3422773267) (lf 3422773267)) (lf 8120639541) (lf 991321) (lf 3375401)) (node (lf 14832607389) (lf 4228309023) (lf 1585318752055656528) (lf 3408225)) (node (lf 1384489) (lf 110514274869385) (lf 68727060930605) (lf 13422862408))) (node (node (node (lf 79791760605864921497911300) (lf 128654135607336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3691421747) (lf 48933972369429) (lf 17249042680)) (node (node (lf 117110136348821) (lf 131957099724906) (lf 117110136348821) (lf 117110136348821)) (lf 33539064487963) (lf 12765570287955625000986) (lf 3359031)) (node (lf 8191210140627843104918) (lf 5033730115) (lf 565285) (lf 3539307)) (node (lf 828759099802173576) (lf 12175328513094859710530) (lf 7449960527) (lf 16912523388))) (node (node (node (lf 918828892453732484) (lf 109963377180726) (lf 918828892453732484) (lf 918828892453732484)) (lf 103916265447573) (lf 52232641470487) (lf 3383707)) (node (lf 963857191810515078) (lf 33539064504365) (lf 8389369941) (lf 3547567)) (node (lf 29139809902627) (lf 117111478853827) (lf 7584145449) (lf 3187075)) (node (lf 3020251173) (lf 13758980293) (lf 141303419363505) (lf 14362001415)))) (node (node (node (node (lf 1204357) (lf 12482723857) (lf 1204357) (lf 1204357)) (lf 7449485359) (lf 16040730831) (lf 2072811)) (node (node (lf 1187857) (lf 119860189937736) (lf 1187857) (lf 1187857)) (lf 3825655861) (lf 5973401673) (lf 3473689)) (node (lf 981886983818403986) (lf 4228341815) (lf 778271) (lf 3490133)) (node (lf 88859811120685952352403462) (lf 127008023109831) (lf 1071986469458493610) (lf 1187845))) (node (node (node (lf 1220741) (lf 16643981329) (lf 1220741) (lf 1220741)) (lf 3288719401) (lf 1080978823360118928) (lf 17249050845)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (lf 8120639529) (lf 136903762043081) (lf 3260715)) (node (lf 6375596059) (lf 105015844192414) (lf 193520221225040) (lf 3539297)) (node (lf 3288670247) (lf 114912455598217) (lf 132507057873101) (lf 14362386518))) (node (node (node (lf 368657) (lf 100067638165556) (lf 368657) (lf 368657)) (lf 3959873587) (lf 12544182333624451366932) (lf 3187075)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 32439015923739) (lf 14967087323) (lf 3359035)) (node (lf 2885984291) (lf 13356277955) (lf 13208364209366475784230) (lf 3482023)) (node (lf 58826892337187) (lf 1053962173398221003) (lf 110620845065368920025317422) (lf 11274616839))) (node (node (node (lf 385031) (lf 126456051843126) (lf 385031) (lf 385031)) (lf 101167217803412) (lf 12617969311018801217558) (lf 3195149)) (node (lf 1261056277933637652) (lf 68723570860061) (lf 68725718556749) (lf 3227975)) (node (lf 3020234789) (lf 954875284410613892) (lf 925737) (lf 3416479)) (node (lf 4094042157) (lf 14832738501) (lf 1085498367919390896) (lf 15435874311)))) (node (node (node (node (lf 1335431) (lf 14227767313) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 16040714439) (lf 1925307)) (node (node (lf 1187977) (lf 136352864600136) (lf 1187977) (lf 1187977)) (lf 8120639543) (lf 8120901719) (lf 3195163)) (node (lf 6241361947) (lf 4228309023) (lf 6376087583) (lf 3424599)) (node (lf 127005338443943) (lf 1646665) (lf 8389501035) (lf 11275378728))) (node (node (node (lf 188423) (lf 98967321215016) (lf 188423) (lf 188423)) (lf 7583703085) (lf 5704933395) (lf 1153060608667254972)) (node (node (lf 3556941843) (lf 128657491050586) (lf 3556941843) (lf 3556941843)) (lf 136901614280873) (lf 136354006221000) (lf 3178801)) (node (lf 10805829783) (lf 1441185969646010416) (lf 811043) (lf 3457381)) (node (lf 101716168335525) (lf 972891882211819656) (lf 1080994218401956012) (lf 15436128358))) (node (node (node (lf 9887797121271134814212) (lf 117659824472116) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3959840787) (lf 119311307415701) (lf 3252619)) (node (lf 3691241495) (lf 11584825526706189451290) (lf 6241869901) (lf 3522875)) (node (lf 3422904355) (lf 1613893) (lf 15503769766) (lf 3506547)) (node (lf 10994520702001000833058) (lf 6241755211) (lf 131407411994831) (lf 12214255623))) (node (node (node (lf 647215) (lf 138550679928886) (lf 647215) (lf 647215)) (lf 11437260579666835947542) (lf 122610110881943) (lf 3326221)) (node (lf 1269787) (lf 8389107757) (lf 121510733455517) (lf 3195211)) (node (lf 95119098552483) (lf 56630687899719) (lf 8121098313) (lf 3539325)) (node (lf 90673421238059478307651620) (lf 5436465227) (lf 811091) (lf 16107044871))))) (node (node (node (node (node (lf 155655) (lf 16912539772) (lf 155655) (lf 155655)) (lf 15906250925) (lf 6375989323) (lf 206716306915384)) (node (node (lf 1302663) (lf 126456320278586) (lf 1302663) (lf 1302663)) (lf 101717107859607) (lf 999917878962077846) (lf 3293455)) (node (lf 10404224882845128286226) (lf 103916399665325) (lf 1135028616360984732) (lf 3342673)) (node (lf 810742502000967812) (lf 118210990497987) (lf 61030211084331) (lf 3473791))) (node (node (node (lf 873787397950718084) (lf 14630920282) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040468655) (lf 5436448841) (lf 208915598770268)) (node (node (lf 5570207763) (lf 128657088397396) (lf 5570207763) (lf 5570207763)) (lf 8120639541) (lf 8120901717) (lf 3178789)) (node (lf 12684861595) (lf 4228341807) (lf 122610177917086) (lf 3391835)) (node (lf 6715398561535624495238) (lf 99135164195684672269221896) (lf 8389533805) (lf 12482723845))) (node (node (node (lf 1368199) (lf 117659019165736) (lf 1368199) (lf 1368199)) (lf 132503030833321) (lf 6107586579) (lf 210014103650366)) (node (node (lf 5704687637) (lf 131956831289446) (lf 5704687637) (lf 5704687637)) (lf 1531963) (lf 51133398212635) (lf 3424565)) (node (lf 12819095703) (lf 175925887434800) (lf 7315677221) (lf 3359083)) (node (lf 6789194545579406164104) (lf 58829979639883) (lf 7584211023) (lf 16643981317))) (node (node (node (lf 1417373) (lf 136351522422836) (lf 1417373) (lf 1417373)) (lf 11363446580124630417428) (lf 120960574849172) (lf 3482023)) (node (lf 118209782145171) (lf 4094124077) (lf 68725718605901) (lf 3440961)) (node (lf 93469629776035) (lf 5704884293) (lf 843849) (lf 3449251)) (node (lf 1053944579064422562) (lf 6241755205) (lf 62129856716849) (lf 13422878792)))) (node (node (node (node (lf 548883) (lf 12080783412) (lf 548883) (lf 548883)) (lf 3288719403) (lf 7449862223) (lf 140754200232120)) (node (node (lf 1695903) (lf 138550948364346) (lf 1695903) (lf 1695903)) (lf 104465886920854) (lf 48934106603593) (lf 3375385)) (node (lf 120407194820755) (lf 1135011022429847708) (lf 6376054863) (lf 3391829)) (node (lf 56628540153895) (lf 127008023060679) (lf 13355938164705535475754) (lf 1105925))) (node (node (node (lf 303109) (lf 15704662122) (lf 303109) (lf 303109)) (lf 16040452263) (lf 132505178595529) (lf 1711436585126035516)) (node (node (lf 5570256915) (lf 119861129461846) (lf 5570256915) (lf 5570256915)) (lf 466985) (lf 8120901705) (lf 3408169)) (node (lf 1302559) (lf 105015911309487) (lf 193520355475544) (lf 3440993)) (node (lf 26940786663461) (lf 119311039013063) (lf 8389501005) (lf 14227767301))) (node (node (node (lf 756683911430455428) (lf 131952670539816) (lf 756683911430455428) (lf 756683911430455428)) (lf 3959857203) (lf 51132995624981) (lf 17249042672)) (node (node (lf 810733704834072708) (lf 136355146301546) (lf 810733704834072708) (lf 810733704834072708)) (lf 33539064422427) (lf 12765570287955624935450) (lf 3408183)) (node (lf 10805805200) (lf 5570601027) (lf 1603340847549022244) (lf 3211631)) (node (lf 828759099802157192) (lf 120410282221763) (lf 7449960495) (lf 139271))) (node (node (node (lf 253969) (lf 116560447045686) (lf 253969) (lf 253969)) (lf 103915996881045) (lf 12617996333166656897094) (lf 3178761)) (node (lf 3825393685) (lf 33539064504349) (lf 6241820701) (lf 3178821)) (node (lf 29140078338083) (lf 117111747289283) (lf 6912811049) (lf 3219847)) (node (lf 4094009387) (lf 14027432133) (lf 132507191877809) (lf 14362402902)))) (node (node (node (node (lf 1335429) (lf 12483436602) (lf 1335429) (lf 1335429)) (lf 4228243499) (lf 13893198023) (lf 2072795)) (node (node (lf 139273) (lf 126457259802696) (lf 139273) (lf 139273)) (lf 66524279136309) (lf 8120901719) (lf 3490073)) (node (lf 1286173) (lf 4228341807) (lf 52232909938767) (lf 3539285)) (node (lf 100616656707747) (lf 7896134315035445444742) (lf 1941613) (lf 1089553))) (node (node (node (lf 1351813) (lf 16644186232) (lf 1351813) (lf 1351813)) (lf 7583703087) (lf 5839167571) (lf 16980484317)) (node (node (lf 10403111059) (lf 136353804124246) (lf 10403111059) (lf 10403111059)) (lf 101717107974313) (lf 136903762026697) (lf 3309867)) (node (lf 4228112407) (lf 105015844126878) (lf 843875) (lf 3375461)) (node (lf 26940786647049) (lf 972891882211819716) (lf 132507057873069) (lf 14630469637))) (node (node (node (lf 630801) (lf 102266661453876) (lf 630801) (lf 630801)) (lf 3691405347) (lf 12544200349672429617172) (lf 3195139)) (node (node (lf 2080563219) (lf 138555109113976) (lf 2080563219) (lf 2080563219)) (lf 11584834534455804051498) (lf 999920078253801626) (lf 3391803)) (node (lf 6644080675) (lf 13624713411) (lf 131407143297191) (lf 3359091)) (node (lf 58827831877675) (lf 1053962173398212802) (lf 132507192090855) (lf 11275395112))) (node (node (node (lf 647175) (lf 128655075131446) (lf 647175) (lf 647175)) (lf 103366241058964) (lf 12617996333166656798742) (lf 3244301)) (node (lf 10330573028832359645192) (lf 4094074925) (lf 68725718556701) (lf 3342663)) (node (lf 3557105701) (lf 1630279) (lf 991305) (lf 3441021)) (node (lf 7315267629) (lf 15906480325) (lf 9445818464107209818288) (lf 15436144742)))) (node (node (node (node (lf 1597575) (lf 14228267092) (lf 1597575) (lf 1597575)) (lf 7449600047) (lf 16040845519) (lf 1794235)) (node (node (lf 1319057) (lf 138551887888456) (lf 1319057) (lf 1319057)) (lf 3825655849) (lf 5973385289) (lf 3244315)) (node (lf 4093878293) (lf 516151) (lf 6376054863) (lf 3473751)) (node (lf 127005875314855) (lf 48933703852101) (lf 7315742797) (lf 12080021509))) (node (node (node (lf 319495) (lf 100066832859176) (lf 319495) (lf 319495)) (lf 7583703081) (lf 6107619411) (lf 7449862207)) (node (node (lf 5704425491) (lf 131956025983066) (lf 5704425491) (lf 5704425491)) (lf 101717040857256) (lf 136354006204616) (lf 3211569)) (node (lf 12819112095) (lf 1441185969646010416) (lf 7181492323) (lf 3506533)) (node (lf 92919941079177) (lf 972891882211803272) (lf 1135037413930401964) (lf 15704342533))) (node (node (node (lf 1286289) (lf 119858847760436) (lf 1286289) (lf 1286289)) (lf 1482805) (lf 121510330671253) (lf 3260675)) (node (lf 5838725143) (lf 11584834533905444192282) (lf 8389369947) (lf 3178813)) (node (lf 87650737709102135901454371) (lf 46734412128323) (lf 130857387475110) (lf 3252619)) (node (lf 10994736874783114616866) (lf 7315497035) (lf 131407411994799) (lf 12214919222))) (node (node (node (lf 9961593105864873607174) (lf 109963645616186) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11437233557518980268054) (lf 122609976533143) (lf 3162383)) (node (lf 50029725442067) (lf 8389107741) (lf 139103053717709) (lf 3244363)) (node (lf 99517145063587) (lf 47834057990211) (lf 7583899689) (lf 3359103)) (node (lf 11879686315) (lf 5436465223) (lf 811059) (lf 16107233392))))) (node (node (node (node (node (lf 286727) (lf 11274616849) (lf 286727) (lf 286727)) (lf 12684992677) (lf 7449731147) (lf 141303956054201)) (node (node (lf 1433735) (lf 128655343566906) (lf 1433735) (lf 1433735)) (lf 104465954168998) (lf 122060220711062) (lf 3490067)) (node (lf 10404368998033204142098) (lf 139100906021045) (lf 1826911) (lf 3162451)) (node (lf 1368103) (lf 127007083520195) (lf 59930564976683) (lf 3506559))) (node (node (node (lf 1089541) (lf 15435874321) (lf 1089541) (lf 1089541)) (lf 11745452199) (lf 7583965261) (lf 208915598770236)) (node (node (lf 1812127763) (lf 131955623329876) (lf 1812127763) (lf 1812127763)) (lf 3825639465) (lf 8120901705) (lf 3227941)) (node (lf 12684861589) (lf 4228341791) (lf 122609909481630) (lf 3318163)) (node (lf 8486285992611741450374) (lf 114912455614661) (lf 7584194605) (lf 12483338298))) (node (node (node (lf 1630343) (lf 119858042454056) (lf 1630343) (lf 1630343)) (lf 797232803100295312) (lf 102157552558725185994768402) (lf 210014103650366)) (node (node (lf 46732801187861) (lf 136354877866086) (lf 46732801187861) (lf 46732801187861)) (lf 34638710399003) (lf 50033349713947) (lf 3506485)) (node (lf 14966579351) (lf 1597507) (lf 6644342821) (lf 3391851)) (node (lf 792726454291169416) (lf 58829979607107) (lf 7584210991) (lf 16644087928))) (node (node (node (lf 1679517) (lf 138550545711156) (lf 1679517) (lf 1679517)) (lf 11363464594523139899412) (lf 990910679573102740) (lf 3514795)) (node (lf 118209782210711) (lf 4094124061) (lf 68725718605853) (lf 3506497)) (node (lf 1351717) (lf 97926090784102505085681668) (lf 843817) (lf 3506553)) (node (lf 1417261) (lf 7315628109) (lf 7583965233) (lf 14227767303)))) (node (node (node (node (lf 548899) (lf 12214255633) (lf 548899) (lf 548899)) (lf 3288719399) (lf 14027448519) (lf 16711876792)) (node (node (lf 1695919) (lf 116561655005256) (lf 1695919) (lf 1695919)) (lf 1515577) (lf 66526426882133) (lf 3408153)) (node (lf 120409073901723) (lf 1135011022027194524) (lf 778327) (lf 3424597)) (node (lf 56628540137507) (lf 127007486173379) (lf 13355929156955920744490) (lf 1089543))) (node (node (node (lf 565253) (lf 16107044881) (lf 565253) (lf 565253)) (lf 16040583343) (lf 132505178579145) (lf 1711436585126035516)) (node (node (lf 82814444134824463330082835) (lf 126458199326806) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8120639529) (lf 119311441764553) (lf 3457321)) (node (lf 2080595991) (lf 105015911309471) (lf 193520355475536) (lf 3490145)) (node (lf 2751782949) (lf 114912455614601) (lf 8389500973) (lf 14228168788))) (node (node (node (lf 900799099506311300) (lf 136350717116456) (lf 900799099506311300) (lf 900799099506311300)) (lf 3557187619) (lf 12544200349672429731908) (lf 17249009904)) (node (node (lf 954848892909928580) (lf 138554169589866) (lf 954848892909928580) (lf 954848892909928580)) (lf 34638576115755) (lf 12765561280206010400794) (lf 3424567)) (node (lf 1335331) (lf 5033746499) (lf 1892455) (lf 3285391)) (node (lf 1400875) (lf 981897982156300482) (lf 7449927759) (lf 1187847))) (node (node (node (lf 385041) (lf 117659958689846) (lf 385041) (lf 385041)) (lf 103366442524836) (lf 103366625961301253300994070) (lf 3211529)) (node (lf 5972877333) (lf 68723570860085) (lf 8389369933) (lf 3227973)) (node (lf 3557072931) (lf 117111747322053) (lf 991345) (lf 3375485)) (node (lf 7315234859) (lf 14832771277) (lf 1153054011731837136) (lf 14630469639)))) (node (node (node (node (lf 1597573) (lf 13422362641) (lf 1597573) (lf 1597573)) (lf 7449468971) (lf 16040714443) (lf 2072763)) (node (node (lf 401425) (lf 128656283091016) (lf 401425) (lf 401425)) (lf 3825655849) (lf 729175) (lf 3522841)) (node (lf 1946378261) (lf 516155) (lf 6376087639) (lf 3359063)) (node (lf 127004935774371) (lf 8486430125394151096454) (lf 7584194667) (lf 1187973))) (node (node (node (lf 1613957) (lf 16912449553) (lf 1613957) (lf 1613957)) (lf 3288703017) (lf 6107603027) (lf 16980484285)) (node (node (lf 84672462880915) (lf 138552827412566) (lf 84672462880915) (lf 84672462880915)) (lf 136901614297269) (lf 119311374647496) (lf 3457325)) (node (lf 6375596055) (lf 4228358201) (lf 876643) (lf 3391845)) (node (lf 89462576903014139050622984) (lf 936859236700815496) (lf 139104396091597) (lf 14630821978))) (node (node (node (lf 368669) (lf 109963242962996) (lf 368669) (lf 368669)) (lf 3691405331) (lf 121510599237829) (lf 3219847)) (node (lf 3691175955) (lf 11584834534455804051482) (lf 1810525) (lf 3440955)) (node (lf 2886000675) (lf 13624729795) (lf 15973802182) (lf 3391859)) (node (lf 58827831894059) (lf 5436448843) (lf 132507192058063) (lf 12080021511))) (node (node (node (lf 385055) (lf 131953610063926) (lf 385055) (lf 385055)) (lf 1499191) (lf 12617996332616565440534) (lf 3260685)) (node (lf 1261056277933637640) (lf 4094074909) (lf 121510733455565) (lf 3457353)) (node (lf 3557138469) (lf 47833655337027) (lf 991273) (lf 3473789)) (node (lf 7315234853) (lf 8707854109071898132676) (lf 1153054011731607728) (lf 15704342535)))) (node (node (node (node (lf 1335443) (lf 14362001425) (lf 1335443) (lf 1335443)) (lf 91277957943850287122169894) (lf 1712209) (lf 138554170359994)) (node (node (lf 1450129) (lf 117661971955796) (lf 1450129) (lf 1450129)) (lf 8120639543) (lf 8120901717) (lf 3277083)) (node (lf 6241361941) (lf 516143) (lf 6376054815) (lf 3490135)) (node (lf 127005338427555) (lf 5436416069) (lf 7315742765) (lf 12080685108))) (node (node (node (lf 581639) (lf 102265856147496) (lf 581639) (lf 581639)) (lf 91882494582086001678942224) (lf 5839151171) (lf 25636487262)) (node (node (lf 46732801122323) (lf 136354072559706) (lf 46732801122323) (lf 46732801122323)) (lf 136351858475188) (lf 1794139) (lf 3309873)) (node (lf 10671579287) (lf 175926021685304) (lf 7181459491) (lf 3424615)) (node (lf 101716705222823) (lf 1663051) (lf 1957999) (lf 15704563818))) (node (node (node (lf 1417361) (lf 126455917625396) (lf 1417361) (lf 1417361)) (lf 33538661834789) (lf 120960776315076) (lf 3326211)) (node (lf 5838921751) (lf 855787295844155546) (lf 6241869853) (lf 3350935)) (node (lf 11208532131) (lf 5704818755) (lf 130857387475110) (lf 3375481)) (node (lf 96218878664867) (lf 5436448837) (lf 1080995317913600174) (lf 12482723847))) (node (node (node (lf 1302673) (lf 116560715481146) (lf 1302673) (lf 1302673)) (lf 11437260579666835849238) (lf 122060287959238) (lf 3211535)) (node (lf 50031738724379) (lf 68723570810925) (lf 139103053717661) (lf 3342667)) (node (lf 99517413499043) (lf 56630687883331) (lf 13282196226605658472488) (lf 3383707)) (node (lf 11611234469) (lf 6376005711) (lf 679987) (lf 16643981319))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235e454848b1169 0x235c24f8495113d 0x158c2b788c491af 0x231c2b088d091b3) (w 0x156a46cc8d911b7 0x1dd246ec38d033a 0x19fc03e48df8cc6 0x19543b6867e91c3)) (q (w 0x11fa471c01100fa 0xbe431348e5871a 0x1902474c5a511cf 0x1dac38048eb8646) (w 0x1dfc36548ed8cfa 0x19443b5867091df 0x42478c01100b6 0x195c33948f38ca2))) (q (q (w 0x19fc47bc05b11eb 0x23ee335870a91f3 0x37c13d48fd8e2e 0x2406332873a91ff) (w 0x1142481c0b904c9 0x1d4c3a049058172 0x241e3b987608e83 0x1d12484c22f0121)) (q (w 0x24363b7890b8efe 0x14dc2cd88e70b16 0x14dc2cd858a921f 0x14dc2cb858c9223) (w 0x242620d89089227 0x245637c876b0dd9 0xcfa106c20d03b5 0x245e3be866b0dc2)))) (q (q (q (w 0x4248cc4b10901 0x246e32b86550a72 0x247612682ef04c1 0x1a7c359c74f0d65) (w 0x24861c6855a923f 0x1b0a491c2b70515 0x12bc2414907920e 0x14541c0846c924b)) (q (w 0x1d743794515887a 0x249e3b287828de7 0xe3449249298e36 0x24b63d687a91257) (w 0x24be016802b04c9 0xcb40484931849a 0xa343c9878d065e 0x1b4e33586d28f1b))) (q (q (w 0x1d74354493385aa 0x1e2c03e81930d02 0xa32001c7910006 0x185c3e441938622) (w 0x18a249ac2f90d53 0x1dfc3be493789ba 0x183a49dc75f1273 0x1dcc386493d8576)) (q (w 0x1c4c39886c6927f 0x1c424a1c2651283 0x1c4a4a2c73b0ea6 0xad414547138cce) (w 0x252649d8604928f 0x252e33087610c09 0x1b224a6c5630f71 0x252c36146c98cd2))))) (q (q (q (q (w 0x19024a7c2651297 0x18124a8c66b0efa 0x141c32149538ebe 0x148c24349558902) (w 0x2566283848092af 0x1b024adc50b0c85 0x12cc304495d91de 0x2586258860892bf)) (q (w 0x183a4b1c19d0515 0xae44b14965856e 0x25a6258860e92cf 0x18a24b5c9390d81) (w 0x13744b6c6610ee2 0x25c63b9877092df 0x13ac22a49738ec2 0x25de1b6845e92eb))) (q (q (w 0xa224bcc2e90c51 0x10d4229497b856e 0x25fe15b860a92fb 0x2606017802b12f9) (w 0x1e624c1c2b90511 0x190a4c2c2b9036e 0x18fa4c3c66b0efa 0x1b024c4c46d0816)) (q (w 0x2636132898b930e 0x41a4c7c4b50c1d 0x19fc32b869b0a16 0x1db434d465780fa) (w 0x1f4083867f0d37 0x264e30a87b49323 0x2656321840d0c81 0x2556335877d12a9)))) (q (q (q (w 0x1b924cbc4890c11 0x1a624ccc7630eca 0x198c3b146998ed6 0x24941c6894c9337) (w 0x1b2c3bf86e0929b 0x1eb44a687a8933b 0x154a4a6c4a5095a 0x1284496499f8b92)) (q (w 0x249c320492d8952 0x2686258893c924f 0x1d9c4d1c7310d29 0x269e30280f9134b) (w 0x1cda4d4c5b900d5 0x1dcc36149ab8ee6 0x1006200863e8d87 0x1b8a4d6c5110a62))) (q (q (w 0xadc30649af8d86 0x1984371833e9363 0x23ee47d877c9367 0x14cc4dac6630e59) (w 0xa3c30549b78e1e 0x26ee11580909373 0x9a44dec6c30d1d 0xb4015802901f2)) (q (w 0x270649c8728937f 0x6744a349c38c7e 0xac01489a6928f 0x27161c68556934f) (w 0x15624e3c50f0c85 0x237c38749c9833a 0x1aa635487a49397 0x26a24e6c8df0d89)))))) (q (q (q (q (q (w 0x159c3cc49a98b6e 0x19124e7c489127a 0x122449e49d18a22 0x24b649687b893a7) (w 0x141c4c649cf939e 0xac25087ad1232 0x273c3ce824b005a 0x273e4e68628931b)) (q (w 0x3c4069831d1319 0x1224307498d8f62 0x183a4ebc2b713ab 0x276e24489d98572) (w 0x1f24324856b0f81 0x19ac360826905f2 0x246428386430efa 0xb401584a10f5a))) (q (q (w 0x1e6449689d70f3a 0xce4134456b93b6 0xa435586c1036e 0x24b2355c02d0056) (w 0x1df44ac863f0b9e 0xae43cc86ab0cd6 0xfe43c68289030e 0xc7c18b807d0f4a)) (q (w 0x1e7424487910f16 0x196c340831112f6 0x15ac09a80e10d16 0x3c406980010f16) (w 0x64c687a10f62 0x265a1fcc5cf0c7d 0x34c4a640018002 0x600087c50f62)))) (q (q (q (w 0x18fc2b5c5bf0bed 0x624b80008cb7 0x1df4335868d01f1 0x255434646ab8c86) (w 0x34c015802901f2 0x121a3c6c7b10002 0x14c41d2850706ea 0x1f2432487c10852)) (q (w 0x1cb437b845509d6 0x198433186650e1a 0x3e434786910d26 0x12c425987ad0f52) (w 0xbc01580290f1a 0xe963d8800101a6 0x26fa37bc5a50c49 0x1e844bd879d126a))) (q (q (w 0x34c18b831d0f4a 0xe961d283110002 0x13ac26c89930f91 0x1a3c330870d08aa) (w 0xbc015802901f2 0xe961d286088f1b 0xe94258878d0f59 0x183a1d2c7b10002)) (q (w 0x6e4137478d851e 0x107c17085950be6 0x14cc31486250b7e 0x1df439587750c82) (w 0x1c3c33586610cc6 0x13ac22a870b0e1a 0x15a43e086490f92 0x1caa3c8c02f0056))))) (q (q (q (q (w 0x1152496c70d0ee6 0x1e443dc4935936e 0x1e743cc892312ce 0xa6415182ad0f42) (w 0x1eb425987a9051e 0x25ea3c8c78d0962 0x1e443d0879d0622 0x18323c8c2990546)) (q (w 0x1e444dc494d851e 0x1ec400080d3074a 0xa240018984874b 0xc7c19c84230b86) (w 0x190c298863f0622 0x1f2432487c10a1e 0x25943ce89bf05f2 0x19ac3be87a1005a))) (q (q (w 0x1a44331872d0d1a 0x3e434986650d5e 0xa22001c0290056 0xc444e343398622) (w 0x1a34335877d0512 0x181c014802b01f2 0x26fa001c7a10006 0xb8c354469385f2)) (q (w 0x25fc3ce89bf0d26 0x34c00080dd0006 0xe1d280df0f42 0x1eb425a85650f51) (w 0x1df4335870b1302 0x6743dc8311138e 0x25ec49182ad0f32 0x10a429846938f1a)))) (q (q (q (w 0x1a4c151879c8d53 0x1abe17782d68d27 0x1e8400180010d25 0xe06983a501be) (w 0xe96017802b12e9 0x269a1ffc3ff0801 0xc3e282b10002 0xac125894e8003)) (q (w 0x16943134003805a 0x1a4e47d863e8803 0x11b23c6c77f0e2d 0x1d9438d479191fa) (w 0x23ee494846c8f53 0x253e1bd850f138e 0x143c4aac31d0c85 0x260649c876e92eb))) (q (q (w 0x61c2ac49858c4a 0x264e18e8640931b 0x157a4d3c323138d 0x175c2ab49b7830e) (w 0x276e0ca828a93af 0x18124eec29b0c09 0xc4c19f49df854a 0x278e1c5855693c3)) (q (w 0x18544f2c50b117d 0x15942b3884093cf 0x22542bc884893d3 0x15e442649eb93d2) (w 0x12407c49ed9132 0x1eaa4f8c2a713df 0x15e440c49f38af2 0x2842de85f893eb))))))) (q (q (q (q (q (q (w 0x22ba4fbc05f00c2 0x17642fb49f98ac2 0x27f62b9884093f7 0x6924f6c9ed0ae2) (w 0xe442ab855b0bb2 0x39c04849ff8046 0x155c24385d90bae 0x1352500c39113fe)) (q (w 0xe4c4eb41098212 0x23641c6889a93af 0x1562501c5e30ae2 0x72a502c5d9033e) (w 0xa141394a07833a 0x1dac37c4a0982be 0xf1c1e188f08df3 0x132c26480ff0206))) (q (q (w 0x1d42505c1d503b2 0x1f42e986850e4e 0x1d462b888188d0b 0x18a2506c0c504c5) (w 0x15bc4184a0f85f2 0x284e2fc88309423 0x11b250ac59b0c49 0x194c4794a1786f6)) (q (w 0xdd41ad83b691e7 0x286e23684531433 0x114250ec5751031 0x288621a8a1f818a) (w 0x288e0e5819d1021 0x27c2ca85971425 0x17044184a138142 0x289e338805a944b)))) (q (q (q (w 0x20a2514c19d0519 0xb8c19f4a2b8ac6 0x2084062897c945b 0x12cc406897d903a) (w 0x20d440c82bb096a 0x158c2b2854b039a 0x59c244809f0136 0x28c60608262945f)) (q (w 0x9ea517c70d145d 0x16f42f94a338496 0x28de1ba8472946b 0x195247cc8f900f9) (w 0x30407946558eda 0x18fc2df85569473 0x17cc30b85bc9477 0x190412985bf102a))) (q (q (w 0x1b2c3be831d04f2 0x17c302875f0cd6 0x1224050809f00c2 0x15bc418828f1022) (w 0x71c0c3819d039a 0x20a40b3809f0136 0x249c3674a3d945e 0x16fc18e892784f2)) (q (w 0x28fe050809f0bee 0x206425a84b312f9 0x25f638684890ae2 0x12c440c83631039) (w 0xd845134a418966 0x1a3440c86531472 0x4433584b50ca2 0x10d422086cb103a))))) (q (q (q (q (w 0x37c300827d069a 0x20c44be8a411042 0x5bc0bb824b147e 0x181c15d8811101a) (w 0x7340c3819d051e 0x20a451e8835038e 0x27c04d8093145e 0x14dc24487cf0f26)) (q (w 0xd363ab8167105a 0x17e21b0c2530c01 0x166c31346518c92 0x205418388390ca7) (w 0x2e413a82e106c2 0x20b429b848908a6 0x12cc40e8821086a 0x20442bc8819096a))) (q (q (w 0x2e4139497d856e 0x1a32517c43508a6 0x182a365c6cb0efe 0x12d44fa4a3d8c92) (w 0x28be2448a2f103a 0x208451fc4b313e9 0x59c2a5897d145e 0x20343b887570e1a)) (q (w 0x152e1a6880902ea 0x152c386c5771069 0x9ea1a6c34d1012 0x25f606f854b8626) (w 0x1812517c43f11e5 0x20240e68a43851e 0x59c04f809b0aee 0x12241a686610ec2)))) (q (q (q (w 0x26c15c81cc948b 0x237c39c4a47813e 0x27c04d81cc91bf 0x292e18e82789493) (w 0x20440c38a4d8496 0x5d440482b9038e 0xa3c0b3809f0136 0xaec51f8808949f)) (q (w 0x291441a8a4f101a 0x28fe1a686610d9a 0xc1c4fb85731061 0x12240794a51813e) (w 0x2e4528827494a7 0x28fc41080df14a6 0x181c147868f02ce 0xadc40882bb1012))) (q (q (w 0x19843668a4f101a 0x28fe5228835069a 0xc4c12981af04f1 0x20244088a3f102a) (w 0x293c40682bb056e 0xd3433086cd051e 0x9ca0d7ca45106a 0xab407c4a3f82ce)) (q (w 0x12cc40c8a4f8092 0x6d419d4a518912 0x18b20dac2ad01f2 0xc440da433b9396) (w 0x34c06f88110512 0x294441082ad14a6 0x9cc13780b905c2 0x29244048175101a)))))) (q (q (q (q (q (w 0x1b8c5228835035e 0x59c1a686610d1e 0xcec22841af8912 0x18fa0dac43509d6) (w 0xd362df833b8a1e 0x1df42b888310be6 0x2064329876f0cd6 0x166c0da881d096a)) (q (w 0x18402f88390b7a 0x20b424480a1013e 0x170419d41b58172 0x291632488310c5b) (w 0x12d4068826b0c15 0x1743cb85711032 0x20c41a685f69493 0xd36050809f1492))) (q (q (w 0xa3c13582691019 0x1b0430582e10172 0x6bc1a6877d0cd6 0x73413680d0869b) (w 0x15cc40c8809096a 0x1cd4298854d073e 0x1df4287866b0e52 0x19243038a451062)) (q (w 0x26c02e8797069a 0x20b429b8489013e 0x34617081b5035e 0xcfc1a6c6690dd1) (w 0x194632888308cd3 0x6d406885950b2e 0xb8441680a1013e 0x165c328883881a3)))) (q (q (q (w 0x28404f85950b36 0x20e2328c82d036b 0x10dc27588250c2a 0x1994388845308aa) (w 0x2074328854d0e76 0x34441084b11482 0x6bc41685370912 0x73440440d18172)) (q (w 0x9ac04f809b0aee 0x252c134426d84da 0x9b440682ab0ca3 0xb8405c81af0912) (w 0x20b2068c0d1106a 0xc5c4ad426d9426 0x185440a88250dd3 0x1d7c335877d0c2e))) (q (q (w 0x192441a82b10c0a 0x165c41c883104da 0x9b6244882d0b36 0x34c4148a291011) (w 0xc442e488110aee 0x190c31f895501e6 0x19ac333877d0d2a 0xac4302875f0ece)) (q (w 0x244a333c649106a 0x19ac39187451416 0x10dc26c84510e16 0x12d435488188d2b) (w 0x15bc41a494b8912 0x19ac394894b148b 0x1a5440e863f0efa 0x142c33388310b82))))) (q (q (q (q (w 0x12243e787930126 0x185c30a8815104a 0x1402333c82d0172 0x16ec31d861508b2) (w 0x344030805f00ba 0xdd41db40d18cce 0x251422a45bb88da 0x282c2b5858c8d2b)) (q (w 0x1c2c33587230e8a 0x14dc21b84d908a2 0x12bc50e88348ad7 0x15540e549458962) (w 0x181440483b7051e 0x26c30185770976 0x252e24480a1013e 0x206414783a101f1))) (q (q (w 0x252c41a84b50c16 0x2514244868d0ebe 0x180416786468743 0x1d143aa877d0b1a) (w 0x208421e83a10cd6 0x17dc2df85e1128a 0x14dc04180810a9a 0x185c40a856b103a)) (q (w 0x20b424481af0a16 0x27c05087930f9e 0x6842ad42cf8126 0x2042fb85e10743) (w 0x252e050809f0106 0x92524c1a10abd 0xd6440680c91296 0xd841ba824d1022)))) (q (q (q (w 0x1e5c21e846d0c02 0x2514410494b8fa2 0x19ac38b87551296 0x1841e982cf0e6a) (w 0x15ac40e845b0106 0x20942858617102a 0x199c06885370c2a 0x20b424480b904da)) (q (w 0x27c05087930f9e 0x16fc31f40d18126 0xa3c14f8a22859f 0x19c214fc09f0136) (w 0x48402d83c90df2 0xf640f684c1080a 0x153432986250696 0x1dc4488858d0c7e))) (q (q (w 0x19843a2877d0e6e 0x18143af87610cd6 0x20a42f985bf053e 0x15dc2b188311012) (w 0x28404f80930ade 0x16f441685370f26 0x7b641c806100be 0xe7c40e84b51031)) (q (w 0x14b4298854d09d6 0x1df433587290e6a 0x14dc244850f0c7e 0x1a52260c82d035e) (w 0x290440e854d09d6 0x11422b5c4890962 0x143c2954667886a 0x12d440c839f0ce3)))))))) (q (q (q (q (q (q (q (w 0x1ce42a68667103a 0x1984331872b0e1e 0x122431287710eea 0x130234ac56b1042) (w 0x15c441885f30b7e 0x13ac40e84b51032 0x2084050809f0d2a 0x20b429b81af0ad6)) (q (w 0x15ae15d860a8983 0x16f40f684c11069 0x17c13680d11072 0x2e40d7848900c2) (w 0x1cec0da854c81a3 0xd8c22987110cca 0x20e20dac537086a 0x7b62cd8a130c92))) (q (q (w 0x674136c9751021 0x130604f809b0396 0x9b626082b904d9 0xe7c23284d70a55) (w 0x1ca439a854d06b6 0x143c136877d0cd6 0x20c4414880903da 0x20742b885650af2)) (q (w 0x14dc2448819036a 0x6d606881af105a 0x198c385871b1435 0x26c3be87830cd6) (w 0x196a136c4350142 0x199c27588390c92 0x143c13680a1013e 0xe7e24484b5103a)))) (q (q (q (w 0x1cec2368a190a99 0x1c4433586650e2e 0x26c0f6839f0e16 0x20b429b84890142) (w 0x12d440e8435035e 0x18fa0d7c1b50a1e 0x6bc41881ed8b82 0x1224416850f04da)) (q (w 0x6be0da84b5103a 0x27c04d82b9140d 0x9b621a844e836b 0x16f41cfc5bf0be5) (w 0x18402f86490c7e 0x2042260c0a1013e 0x113a32dc31112f6 0xeec40c466386c6))) (q (q (w 0x1a5606f84708ccb 0x206239ac3bb1439 0x1ca42964737877a 0x11c4335c7170cd6) (w 0x1e44333471781be 0x1d1617086288e77 0x1e4629689b50ec5 0xeda4a2c2b10c0a)) (q (w 0x1843cb839906e6 0x28404d80830fa2 0x11b447e844e9297 0x23f621a837b06c6) (w 0x1d5a4dac2b71019 0x1b42509c7190ee6 0x141250cc71f0e62 0x181250dc06100ba))))) (q (q (q (q (w 0x29062528a238562 0x1b3a39fc7650e7d 0x29463c186cf8eca 0x1274529c4290a55) (w 0x295e062826494ab 0x183a52cc4a10a59 0x12cc1dd4a5b8966 0x28404d8a5d871a)) (q (w 0x29862b0882894bf 0x28404f86490bed 0x17dc31c85f294c7 0x251231cc0a1013e) (w 0x92c13049458956 0x299e0ba826094cb 0x18a4534c9710e55 0x29b617c8a6b8a5a))) (q (q (w 0x1cda537c4d30a49 0x1cde050809b0aea 0x1894538c9810c7d 0x17dc2ca85bf14e7) (w 0x26043144a758bf2 0x29e62bb880894ef 0x29ee041807f14dd 0x1fc3e880b101d1)) (q (w 0x28404f8a7494fb 0x29fe2e1863e94eb 0x198633087710c49 0x27da540c78d0e51) (w 0xbbc31449f7813e 0x2a1621e86949507 0x1632543c5950be5 0x1664312490d921a)))) (q (q (q (w 0x2a2e398872e9513 0xa7e159829f1011 0x20c2159c9c10a59 0x142c296457b8af6) (w 0x26c38d85ba951b 0x1cb45464a8f8142 0x12ec21e8a8f0eca 0x142c30184891042)) (q (w 0x16fc31c857a951f 0x1cc43c3850b0c7e 0x12bc40c852d0e5e 0x122426b850b151e) (w 0x1594414445788ae 0x7b4309882c8af7 0x14ac39787310f0e 0x2a3e28488310852))) (q (q (w 0x17e2548c5791011 0x208454786490c6a 0x20d425a84b11032 0x28404f84d708ae) (w 0x18428085030912 0x1f222bc82500ba 0x286413d45018d02 0x37c14c8695063a)) (q (w 0x1a0618b86408c6b 0x20b2547c1970ab1 0x16542cd85f30baa 0x140a549c0a1013e) (w 0x294a54ac05d00c2 0x18cc54a4a538926 0x16c42f08638952f 0x27c2fc80810106)))))) (q (q (q (q (q (w 0x2a5c3044a998142 0x12a42964a9788ae 0x17d42d8882c9537 0x28404f85bf0b92) (w 0xef41b583988b63 0x26c3e880830776 0x28ac41a45f58142 0xdd439a4a9d952e)) (q (w 0x1e0c3b2871b08da 0x26c31c85bf0c7e 0x142421e84570142 0x20d454a8495104a) (w 0xdc439b4639952e 0x208423f8391071a 0x1e5c0308a9d0c72 0x2a5c41a845714f6))) (q (q (w 0x115e54b88351422 0xd0a31cc36308a9 0x185422b47358bca 0x1dd4367827a8e6f) (w 0x2a4e54988309423 0x1dcc3b886250ade 0x20e451584d70ec2 0x239254ac4ab0c0a)) (q (w 0xac454a4a97895e 0xa3c4d94a958e6e 0xba418b82870ee2 0x187440a833512f2) (w 0x1f441c880250342 0x1e5e040807f0f2e 0x20a415c85671011 0x20e425887970c1e)))) (q (q (q (w 0x12c448c847f01ca 0x17403084d70a0a 0x2a5441a845714f6 0x267413d47979042) (w 0x20541748253067e 0x20e440882990c3a 0x20523e8c48101a6 0x1f4419189b38c3a)) (q (w 0x29ec41087971022 0x12c4282479788ae 0x20d4410805d00c2 0x1a423cbc797152a) (w 0x1f463c186918eca 0x1e5e22b86150f2d 0x18fa53dc5731011 0x2a5638f87310f0e))) (q (q (w 0x17428284b50ea1 0x17603087371062 0x17239cc7650e71 0x13023a8c73713ee) (w 0x14b439787310f0e 0x135c3a8805d0a1e 0x199202ec4890f2e 0x1ca42368a5306ea)) (q (w 0x1df43b2877f0e36 0x1704287863f0f06 0x10d424586491062 0x135c27c881d0c12) (w 0x1e5c22b80a10136 0x20440da8a7a8ccb 0x17043be8641063a 0x135c312876f0efe))))) (q (q (q (q (w 0x199441c88310b32 0x1302332c82d00ba 0x125c29644c18a1e 0x1df43bf87290ea3) (w 0x1824332850f0982 0x17602e879709ae 0x115a260c7650e1d 0x206202ec05d0c32)) (q (w 0x11a441485650bea 0x19962f085f288af 0x286c02e84570f2d 0x34c32d880c88af) (w 0x11d450789c712aa 0x1cc438d87710f0e 0x1cac39787650ee6 0x20e4287852d0e5a))) (q (q (w 0x122425a881906f6 0x17441484d708ae 0x2a6222bca1b0f2e 0x115e22b864900ba) (w 0x115c418805d14c1 0x115e126826080bb 0x15bc418864b14e9 0x135c2878839106a)) (q (w 0x196e39b805d0f2e 0x1c3e019803708c9 0x1c6e01981271351 0x1cbe45f84b51125) (w 0x22e239bc35507a1 0x1dac33e477d8aca 0xd8450986948cfb 0x14d429b88c286c3)))) (q (q (q (w 0x27de25884608f2f 0x284e126824b10d1 0x198a4dec9bd04c5 0x220c331c49d086e) (w 0x118a50dc87f10fa 0x26ea529c033006e 0xaec4f549bb808a 0x29d64af89ea94c3)) (q (w 0x9e23abc7570c01 0x2a761298a998626 0xfc42184a9f852e 0x2a86174888687e3) (w 0x9cc1378127019d 0x2a8e0a48334824f 0x143429883fd08d9 0x2a96285894487fb))) (q (q (w 0x2a9e27f84fd00d5 0xe54207841b0be5 0x2aae28f86429553 0x2ab639684f10a59) (w 0xcc6199808b0661 0x1bc2199c19d050d 0x19f435d46f18ed6 0x1e0c31f4aaf80fa)) (q (w 0x22823b1c7630eca 0x15844534ab1887a 0x26964d280f69567 0x72a55ac68d01ed) (w 0x3da55bc231030e 0x23b403e4ab98956 0x2aee2e4863e91db 0x12cc3084abd8a16))))))) (q (q (q (q (q (q (w 0x1dcc3b886268c23 0x2afe26e86248ee3 0x16fc560c3750aad 0x2b162ff86949587) (w 0x9e2563c0b904c5 0x1bba107c211041e 0x23d435e46ef8eba 0x195400848f580b6)) (q (w 0x7b44c08a888cab 0x2b264b887189513 0x189a565c4dd1141 0x10f42364acd8b32) (w 0x1c9c33c4acf8a2e 0xc04131467980b6 0x144c32147278182 0x9e2569c32b15a3))) (q (q (w 0x16a10dc21d0436 0x189418082ff09de 0xc043144ad58c4e 0x19f403e4ad789e2) (w 0x16cc2da806a8cfb 0x1dc63b887608b6b 0x2b542d185a100b5 0x1f433f876d0ce6)) (q (w 0x223a2d0cad70b96 0x1dcc3a346738aea 0x1d1e2b788a68cff 0xcea362c7650d89) (w 0xca43204ad59292 0x1dc63b8860495b3 0x14c23a4c7530e91 0xd4c2ad4adb9382)))) (q (q (q (w 0x17c420985f895bb 0xc3e034830e8827 0x157256fc2a3067d 0x9ec0c385ff146e) (w 0xfac39b4a3784fe 0x60e01a81828e6f 0xdc20c2c0350309 0xdc1b94371806e)) (q (w 0x69e02281a686e7 0x9220d4c0450351 0x1140d24249813e 0x3ae02180ea834b) (w 0x2422074c04301d1 0x7a41064909808e 0x13e020804e841b 0x13204ec09d0299))) (q (q (w 0x27c123404d8082 0x33e01980ce829b 0x10ca066c0330199 0x28421842478142) (w 0xe5e02383968863 0xe621cac0470729 0x2841f84399808e 0x12e014804a87e3)) (q (w 0xd9a215c0990855 0xfc1c1402f805e 0x38601d80e086cf 0x8fa0bcc02d02f1) (w 0xa54001423f812e 0xa5629e899e8007 0x17d21c1c2a31471 0x11c5544433896a))))) (q (q (q (q (w 0x267e00e89fe8beb 0x245a4ffc01d1401 0x19640084a018526 0x197632e80108cb3) (w 0x16a008c65f0021 0x19d402d465f8cee 0x16e33d805a8ceb 0x2ba03ec68300f9)) (q (w 0x1a8c0ae40af8d0e 0x576350815c8cef 0x87a0fdc6b703f5 0x1c24223421f8d72) (w 0x111e38384468cf7 0x1802341c7550c01 0x1d6c30046878eb2 0x7ee3a981fa8c03))) (q (q (w 0x1c7a10fc753043d 0x1cc405746a18e62 0x1a5e3758696815f 0x19da351c6eb0db5) (w 0x1dfc39146778dd6 0x1a0e3bf86828d6f 0x1c9235cc7730da9 0x1dcc3ab46d58ee6)) (q (w 0x5763b2815c8db7 0x1a22343c7650d0d 0x1dac22346898ed6 0x1ac63b686b0888f) (w 0x1a2a375c76d0df5 0x1d74353468b8eba 0x19663ae86588d4f 0x197233dc75d0cf5)))) (q (q (q (w 0x1d3c32f465d8e9e 0x1f63a7807c8cbf 0x16a008c6df0021 0x10c012405b8dbe) (w 0x22604480248087 0x92020c0410049 0x11c0124045808a 0x2160428024808f)) (q (w 0x92043c0870049 0x1f8401246df8fe2 0x1c1e3ea80248df7 0x92384c7f50049) (w 0x1f94012471f8fb2 0x1c963fc80248e47 0x92398c8010049 0x1f74012474f900a))) (q (q (w 0x1d563f480248ea7 0x923abc7ed0049 0x6404840258ffa 0x6e00d80908033) (w 0x12a00ec01d0121 0x13a025c0950072 0xc4026404f8062 0x1060188040809b)) (q (w 0x1bea048c7b70dbd 0x1e6c38346df8f4e 0x1c1e3dd87088df7 0x1c8a384c79f0e3d) (w 0x1efc392471f8f56 0x1c963e387308e47 0x1d4a398c7cb0e9d 0x1ebc3aa474f8f46)))))) (q (q (q (q (q (w 0x1d563d987568ea7 0x23f2012c7c30049 0xab41a24757891a 0x9341508a668eb3) (w 0x1d7610381828eb7 0x3243b2c27304e2 0x1db60ba891c8ed7 0xa3c15b89e110ed)) (q (w 0x11c022855e8ee7 0x216c24a88648eff 0x1efe24b88b48f6f 0xa223b5c01f0ed5) (w 0x4a422f47c781ca 0x37c43847cb88c6 0xab414c883c8fab 0x1f764c789ec8fb3))) (q (q (w 0x226a3dfc4ab0f7d 0x3aa3f0c4ab0952 0xcc13947e5828e 0x22c29347e9806a) (w 0x1fc619186428fdb 0x1fd62d2859b1195 0x194a3fcc95510d1 0xc5c32147fd85d2)) (q (w 0x120a3fcc7f91003 0x157a402c0470086 0x8b40b2419f833e 0x166c43a48fd8452) (w 0x28e606f847493c3 0x109e213842311f1 0xeea533c2e90679 0x22fa554c4110832)))) (q (q (q (w 0xd4c2414ae189ba 0x94c13c4ae388c6 0x142c28788ac95cb 0x1d6e171875a95cf) (w 0x18143af89391001 0xabc152883a95d3 0x1a6c47042af95d2 0x2bae2bb883e95d3)) (q (w 0x262e18b898b0eb5 0x2bac57388d7055d 0x222c4c58864855f 0xabe57382af109e) (w 0x2bae4508509113d 0x2112576c535115d 0x196437e4aef8aee 0x14d44514af18796))) (q (q (w 0x13a41b2844e95e7 0xbac4798a2715eb 0x14e429d80c7017e 0x1b0c36d826508ae) (w 0x211a57bc24d127e 0x2bda57ccae71316 0x4437a49b99372 0x1bd601f840306ce)) (q (w 0x1e0257dcae71315 0x2bfe3f88afd8db6 0x26e2580c7811001 0x24fc36d844f0a8e) (w 0x211426c848b1602 0x2bec40387990fa6 0x9345738af9086e 0x26e630988a48a8f))))) (q (q (q (q (w 0x2b9c2a3898b1085 0x14d429d86f48a8f 0x9642b386f495f3 0x195257dcaf90db6) (w 0x101c47086db0a76 0x190c31f832505a2 0x2bec23686a10f0e 0xd8c1af81010206)) (q (w 0x1b5422784cb0992 0x10dc2458b01127e 0x202c42e885b09b2 0x216441d879d0fae) (w 0x7ea168cae70a8e 0x1cac29645478b3e 0x122c44184d915f7 0x196434e4b0390fe))) (q (q (w 0x4bc36d8105049e 0x2be6236847115f2 0x2be2574cae90209 0xd7c06380bf0cd6) (w 0x199c26584c90736 0x24fc36a8a1b089e 0x136421b848b1606 0x1f7c42a88831102)) (q (w 0xb4450dc87f0f4a 0x282c2c642d195ce 0xaba485c6b71216 0x262c42d42af85a2) (w 0x15dc45f42d1908a 0x93436d4a0b908e 0x2bbe57788b495f3 0x2192581c5771091)))) (q (q (q (w 0x2c1e41d8b058aee 0x7400c801b0121 0x15cc4444825904a 0x2c2e04c85309613) (w 0x212a586c4b50c11 0x2c02587c5370c26 0x21445878b118db6 0x2c4e21e824d1316)) (q (w 0x218258ac10311e1 0x2c6629b8b178c26 0x14b41f08121144d 0xd0c17282330cfa) (w 0x37429883fd067e 0x34c4298289051e 0x2a2c1a6847104a6 0x1e1c3c487a90d0e))) (q (q (w 0x2c6418b89c70f06 0x1e743eb880b10ce 0x2c4e21e8b131076 0x190a587c98b161d) (w 0x93458786db0f02 0x151a58dc311087a 0x5cc172823703aa 0xddc58688568a8f)) (q (w 0x19d42a38b16963b 0x196440584df09b6 0x2c5e3ce87d7163a 0x3fc33a85470795) (w 0x14ac265840307ae 0x196437e8b170992 0x11b412c825b163a 0x1ea434386d51516))))))))) (q (q (q (q (q (q (q (q (w 0x1e0c3c087850f0e 0x1f5c40589c71632 0x10f458d883b0f3a 0x262c42844038622) (w 0x100c58bc8670dfb 0x2172201c9971626 0xb4420188471316 0x2b9c58742d195ce)) (q (w 0x93421e8b108807 0xc9c19288f8961f 0x100c5878a0a9623 0x2c5c5778b0715ce) (w 0xb141578ae705a2 0xb4620d8394855f 0x2b7c201c34d0f11 0x223a577c9c71417))) (q (q (w 0x2952587c48b0926 0x1d624e1c5c31386 0x5c41304b13847a 0x51c292417185d6) (w 0x2a5c49589c5083a 0x2c5e212852a85d7 0x2c6e5138b1989b6 0x23e258ec2e304c5)) (q (w 0x231a58fc8270fe6 0x159c2bc889b05d6 0x2c86157857712c2 0x158c42082eb1091) (w 0x2c844b0884f0aea 0x111432c4b21855e 0x2c9606989189647 0x282c3214b278a0e)))) (q (q (q (w 0x2ca618b8a0b85c6 0x128450f4b2b8a16 0x2cb65958846943f 0x12cc597c579111d) (w 0x14dc36d84370c12 0x14aa598c781049a 0x26e2599c4290952 0x1b141268265018a)) (q (w 0x2cc415381750f06 0x2cc62bc88929373 0x23ca59ac6090966 0x2cd259bc4390876) (w 0x142c4c549b99372 0x26e64dc88bf166b 0x250e0628943143d 0x257c4494b39854e))) (q (q (w 0x268c59ec9f11677 0x5d415382650d8e 0x22f259fc529089a 0xd8c59d4b418ac2) (w 0x994363871308aa 0x5d425082a7018a 0x1b1e285824d167e 0x31457b868f1679)) (q (w 0x208c3f787b5054e 0x1b1c285852902ea 0x9340ba86c71672 0x200428588a1117e) (w 0x2cd446046c79372 0x15dc59646c78d8e 0x5c612681709373 0x2bde27684e911ed))))) (q (q (q (q (w 0xabc59689b90d8d 0x17542ab42af9642 0x40c1fd8af08d8f 0x132c264852b06ca) (w 0x113c29c853b0a6e 0x130434386d51516 0x10dc3c187810f0e 0x1f5c3ce880109b2)) (q (w 0x8e40fd49b98a16 0x289c21581730b4e 0xb2c1fd88f30e02 0xd941b182d301fe) (w 0x132c264852b06be 0x130436a8a8b089e 0x1e0c3c087850f0e 0x96c12c84d9086e))) (q (q (w 0x1f5c3ce89b91002 0x216442e850b1016 0xabc41d8b05132e 0x15cc45341739642) (w 0x8e610b899083f7 0xc5c157c2e315bd 0xb4e3c4834d0597 0x1bf42878961116d)) (q (w 0x169e0b986151156 0x1bf6428857711a9 0x2646131811705ad 0x26e600e80190089) (w 0x5cc2d386150df9 0x2bc606382628b4f 0x11c2582c24d05da 0x26bc1314b21886a)))) (q (q (q (w 0x2cd60628adf165b 0x181259cc5371161 0xffc2954b3b893e 0x10e41ae844e967b) (w 0x2bdc1b2845486bb 0x2cfe33e88e1144e 0x23325a1c21711f1 0xe4c4dc4b458a6e)) (q (w 0x14844dc4b478342 0x2d1e5a381a1090e 0x21025a4c56f1099 0xb8c59a4b4b8aea) (w 0x2d3e30a8172969b 0x9ec32180d312b1 0x7824acc6cd0f02 0x2bdc1ae41e182c6))) (q (q (w 0x23842808659144e 0x10ec32a4b518cfa 0x2bdc50f8b538872 0xa9c18b8b4c96ab) (w 0x9342d38b4f10a2 0x2d3e2878b208b4f 0x195248dc53b1235 0x218a1aeca2706ba)) (q (w 0x217a5abc8610b82 0x21825acc8630b86 0x18544334b5b8a6e 0x23820b9c1730b4e) (w 0x2cf21aec67d06ba 0xd761ae85a78a22 0x1dd459ec6c50ed9 0x147447d83f896bb)))))) (q (q (q (q (q (w 0x2d86205846c96bf 0xd724c4c51d1311 0x1ffc419816b017e 0x115c582817104c6) (w 0x1b1412682ef1676 0x2a2c3b789391336 0x1dd426083a50ef2 0x11421aec4eb1506)) (q (w 0x2d4a5b1c43b017e 0x31c133845102d6 0x238434d8b63020e 0xd7415487ff1066) (w 0x130412682ef074a 0x13ac54187750d8a 0x98c05f81068553 0xaa21aec24d160a))) (q (q (w 0x2cea154c4bf0942 0x266c154884f0556 0x144c2758a830eea 0x93450642a98a22) (w 0x2d4a5b2c2a10d8a 0x31c133845102a6 0x1f4470869f020e 0x2d8c5b288070fa6)) (q (w 0x1b1426084bf074a 0xb5410b82d70eea 0x1904177824d0da6 0x24e432185110a26) (w 0x2d962758a830ede 0x1a1c359858903b9 0xd740b5844b0d3e 0x93422b817104c6)))) (q (q (q (w 0xbbc4a682170d8a 0x112e2448775097e 0x1f434f894d06b9 0x122422588070fa6) (w 0x144c28882a916ca 0xb543208643042e 0x1b14369893905ae 0x13ac54187750ede)) (q (w 0xaa625f824d05de 0x5c40f789330d81 0xb5459e86d686bb 0x112e12682ef042e) (w 0x190c499cb3d0f05 0x5cc18b82a8929b 0x28c34f81068553 0x9340b882630cbe))) (q (q (w 0x2d962bb8832967b 0xac014800101e9 0x2da605c89f696cf 0x231a210c4210a61) (w 0x13bc58b4b6b8b92 0x2db6545852c962f 0x144c59e4b6f8ef2 0x2b5c16b864309de)) (q (w 0x1b0c35c89391506 0xbbc3b0875f12e2 0x9341ae4b71849a 0x1ae459e82d686bb) (w 0x19043c187810d8a 0xd7447b88e10896 0xbbc541862709de 0x112e2888513049a))))) (q (q (q (q (w 0x190411cc0bb0471 0x24e413182d705aa 0x1dd43b786c50da6 0x934177844b16e7) (w 0x1c9a5bac5110a26 0x2dd4393cad7139a 0x12fc12689330c86 0x24ce3f3881b0f5a)) (q (w 0x1dbc36286d31321 0x24ca4c8cad70eea 0x18143ff49338542 0x2a0c2948b710896) (w 0xbbc29489bf16e3 0x1242154b779506 0x25325bcc53101ee 0x253625f8b6516ee))) (q (q (w 0x2dd404a8ab91065 0x1624343867b0012 0x1a2c35980e103ba 0x144c083869d0d3e) (w 0x190c0b580a3042e 0xb5c16a89c70c82 0x24bc22b817104c6 0x1a4436286d31272)) (q (w 0x9dc4a687750ede 0x1a2e25f824d05de 0x14a43e280030f41 0x2de2001ca8316e2) (w 0x9ec2cc88790956 0x1dc03c812f03ba 0x5ac59e87030d6a 0xb5c16a88f70cf2)))) (q (q (q (w 0x1ae4545892f08ae 0x1e1c34886c50d9e 0xc32187830f02 0x189c277835d16ca) (w 0x12fc12682ef1506 0x253625589de8007 0x19ec0048b751066 0x1acc0ee85890d0e)) (q (w 0x144c083869d0d3e 0x190c0b580a3042e 0xb5c16a89c70c82 0x24bc22b817104c6) (w 0x1b144cd86d31272 0x1a2c00187750ede 0xe25f824d05de 0x5c612682ef1321))) (q (q (w 0xb5c07b86910dad 0xec01c869f020e 0x934225865f000a 0x189c1ae84ef02e2) (w 0x2a0c294851305de 0x34c4de80f68b13 0x207c4fb89190172 0xbbc4df8589012a)) (q (w 0x143c28384d7049a 0x2de22c4ca830a52 0x1e409781dd0b32 0x2cf438186b500ee) (w 0x122458588f70cf2 0xb540b580b908c2 0x24bc22b826305ae 0x1a4436286b91516))))))) (q (q (q (q (q (q (w 0x190c3c187810f0e 0x135c277835d0b12 0x9341778a830c4e 0xc1aecb5d02e2) (w 0xe49984bf02e2 0xa2c4c01b0e49 0x7dc5a140038542 0x24e422b82d50c82)) (q (w 0x1d843af86c30d72 0x2584427467b849a 0x13bc294867b0c0a 0x201c1778a830c4e) (w 0x144c0b887d30f32 0x2dcc28788450a22 0x93417785130a22 0x19ee0b887d3100e))) (q (q (w 0x41c329807703b9 0x19e432f86b50d3e 0x7ac0a980a309de 0x98c54182d705aa) (w 0x1b144b886b908ae 0x19ec32187830f02 0x201c12682ef02e2 0x6c37d467b8f32)) (q (w 0x210c151867a8d17 0x12fc0b983170006 0x143447040038552 0x29c08342a98272) (w 0x1f3400840a7825e 0x461e586ff00b6 0x142c54189810c85 0x112c321412f89ba)))) (q (q (q (w 0x1b0436489390ef6 0x1ed43f788230eda 0x5cc18b8171025e 0xc5c09741718006) (w 0x5cc0b8844b908e 0x13ac56541718006 0x5c615081708a1b 0x112a33dc9711505)) (q (w 0xe001817302e2 0x25e20b8c61910c1 0x6c384444b89d6 0x1ace4068019003a) (w 0xd3436bc2e9067d 0xc5c22586ff8ef6 0x1f3641d82ad0edb 0x23e2499c5af0c4d))) (q (q (w 0x14ac2d382f107c6 0xc9419386290c4a 0xc58349918c86 0x26fe2558604937b) (w 0x152a55cc3170dad 0x258442d454b84a6 0x21644de88010a1e 0xe00181730f9a)) (q (w 0xd34305828f1571 0x189c0f782d48f9b 0x1f343c441ef85e2 0xe0b989bd0006) (w 0x1cb20b9c61511a9 0x14cc07c87cd8d22 0x2d324dec099012a 0xbb45184acb849a))))) (q (q (q (q (w 0x2bdc47042ed849a 0x1d9c5458b0a9463 0x2d0e30a8846967b 0x2d7637e850b0aee) (w 0x2b7c16b86b90dc5 0x23525b8c24d05c6 0x2d765ae8b7393ce 0x33259ecb3d0c09)) (q (w 0x157a5bbc1230166 0xf842964b798346 0x68c2ac43e18a62 0x2df61c8855696f7) (w 0x132a5aecb5d1001 0x266c4a64b7f81fe 0x2dfa4a6cb5d0f06 0x262c4274b5d89be))) (q (q (w 0x25345b9498b929a 0x29c16b494d9316 0x2dce2ba842a9317 0xc4a686210c95) (w 0x186420a83d0929b 0x3341a984d500ce 0x12c44fb845f16ee 0x98c11c82d496ff)) (q (w 0x1b8c36286b905da 0xb8c1658b710dca 0x200c25f824d054e 0x144c4ca8641106e) (w 0xc5c30a82d30c86 0x98c05d81068473 0x1f4362869f05da 0xb2c5b885c70dca)))) (q (q (q (w 0x1fbc41188bd05c6 0x19044ca850b0a26 0x192418b824d0c86 0x103c12342ed854e) (w 0x253416982ec881f 0x14d434342ed8006 0x2e0635b872896e3 0x8e41768b2b1181)) (q (w 0xbb625988e48473 0x234a472c43508d9 0x142c5a14b838ae6 0x8e611c88511652) (w 0x1002565c2a31595 0x264213440185de 0x27dc0588b7e9687 0x25c44ac4b7f9232))) (q (q (w 0x2e1e21f846c970b 0xc5c28582a706b9 0xd7611c894d1652 0x13ac06284a11379) (w 0x273413149bd9036 0x2e261538a0c9653 0x4bc3d687e716e9 0xa9c4de824d0e4e)) (q (w 0x26f64e68a828e4f 0x282a5bac4eb1712 0xbbc1268b750e4e 0xd7611c835d062e) (w 0x2dfc37184d70cf5 0x12c423f82a30dae 0x190c4e38507108a 0xc5c097884705a6)))))) (q (q (q (q (q (w 0x8e61ae8239129a 0x19ee42183171595 0x98a11cc35d0472 0x13e4230435d8d8a) (w 0x240e0b389028e4f 0x11924a6c4af08bd 0x47c2964b758172 0x2e2e1bb8b869713)) (q (w 0xcfa5c6c437089d 0x8e45834b8f862e 0xd541f58370960f 0xfae0c68ae486ab) (w 0x20ea5c8c2ad0685 0x96c16b4b938ae6 0x2e5e2b0885e972b 0x2c1c3248b9310c5))) (q (q (w 0xe11c800310ce 0x189a5ccca690c49 0x289a2d5c2f10b56 0x2e6e3968aad162e) (w 0x2e7627882f30c51 0x2174174865302e1 0x1e044b8897909ba 0x2e7e1568ab882e3)) (q (w 0x5c618b81710c85 0x2dfe2588b7f08fd 0x2e8626b84eb10b2 0x25e43bd834d173d) (w 0x143c42e885b1742 0x2c1c0b885070a16 0xe11c883b0006 0x5c62b9857711a1)))) (q (q (q (w 0x190211cc05b0e09 0x1a1a192c3250b8e 0x2d244274b078a6e 0x170c461417182e2) (w 0x210a5a4c63f03da 0xa8c5064ba1886a 0x2e8e3898600941b 0x13225d2c6a30ef5)) (q (w 0x2c425d3c76f0d6e 0x1c825d4c4e509ce 0x25443b747218d2e 0x54c0f581dc92a3) (w 0x277c483826283d7 0x1782483c4a5018a 0x10dc2654bab883a 0x2ebe28c863e975b))) (q (q (w 0x2ec625684991169 0x119e019803708cd 0xfe25d9c5d50ab1 0x7402145198a32) (w 0xdbc4a64bb58036 0x2ec1288262976f 0x67415c81c89773 0x10fc1bb84729777)) (q (w 0x9ec10c827c86ef 0x102409c88e08433 0x98c4a084508273 0x4e221fc2ef09c6) (w 0xa1a09cc03f11ee 0x93c36d4941856e 0xbfc4994bbd8a76 0x14ec127868685ff))))) (q (q (q (q (w 0x2efe1ec802e9267 0x19f25e0c5fd04c1 0x2f0e13d82190636 0xc741258a1111cd) (w 0x2f162488a209423 0x10dc5e3c4d9143d 0xc24185806a9793 0xdfc1c088e28617)) (q (w 0x16bc17d862e9797 0x2f3e28787f8979b 0x10f45e8c6150121 0x9ec36886a10d2a) (w 0x5c00a801301be 0xd941af88f08d43 0x14cc534862e8da3 0x24b429648f185f2))) (q (q (w 0x2f4e2458a2114d3 0xef61dc840f0779 0x92207c5610e0d 0x159c37d4bd58ae6) (w 0x103e207802497af 0x14ee29c853b11e5 0x155c2ad85d90349 0x2f6e49089f297b3)) (q (w 0x1a9659b86a502f1 0x271259bc6050e49 0x15dc37d4bdd8baa 0x2f8627c846497bf) (w 0x2f8e3028973141d 0x135c275870f0ea5 0x2f9600b80150026 0x86e194821b0c81)))) (q (q (q (w 0x1e6a194c56f0e49 0x14743224be7838e 0x17144e84be98b8a 0x241e155890693a3) (w 0x10fa5f5c32715a1 0x1a8221fc437018a 0x25cc59d46a1892e 0x2cee1a583c892e7)) (q (w 0x18925f6c59b0ee1 0x143c35044f389e6 0x1a863d3832304a6 0x18125f7c48914a5) (w 0xcc5f04bf1891e 0x185c3984be1806e 0xcac06d827a97e7 0x9ec09b864297eb))) (q (q (w 0x172c33e41378656 0x244e2e089128657 0x9f25fbcb290c4d 0x18e207ac0f50d96) (w 0x185c36f46398946 0x2fe618e827a8d97 0x13a427682f50271 0x9ec10c8b2108e6)) (q (w 0x23bc3c68a2104c6 0x1a3c346893f0d86 0x9c062843501e6 0x125c12582910f2a) (w 0x18d209cc7a301be 0x2f84048843d0a12 0x4c24b81390ea6 0x1e8c1258017002a)))))))) (q (q (q (q (q (q (q (w 0x8662588a528273 0x1b2a5fdc2e30d95 0x540098bfd8626 0x1b2a5ffc7a3002e) (w 0x2ffc10c87af1596 0x5c00a81390eaa 0x23fc3d941398026 0x1d4c37282190d9e)) (q (w 0x92c1488b35067e 0x4e439882f90f46 0x1b2e0098015002e 0xaa447083791471) (w 0x9f41bb81510caa 0x1b3c3d48bb904c2 0x1e543c780270d8a 0x283a0a8c0df0496))) (q (q (w 0x1eac0a8877517ca 0x86424484b50f66 0x1cc417c829114a6 0x4c00a80170272) (w 0x1e8c365831b0632 0xaa63ba8a0e82a3 0x13ac1bbc2630d8a 0x1d4a1bcc2f9018a)) (q (w 0x4e4398837902a2 0xa4400b80150026 0x2b7a09cc7a30496 0x1da41a682f9063a) (w 0x1c9425587a313be 0x5c00a80130272 0x1cc45fe87a282a3 0x4c00a801702a2)))) (q (q (q (w 0x24426b8aa48d97 0x3143a98be10e1e 0x71437d81b101f2 0x9e41a181870462) (w 0xd340a887310d96 0x1d9c3b488ef1346 0xd425589df0ebe 0xafc12582910062)) (q (w 0x4e439287a304ba 0x4e600b80150026 0x19020a8c31d0f45 0xc4c51641c58b82) (w 0x266419f42bf8522 0x6cc5f346cb8c0a 0x8c40c38031006a 0x1c3e17b8af08367))) (q (q (w 0x6b44ccc2f90679 0x1b3c1a6826104f2 0x158c39241ad8d8a 0x28b6529875293bf) (w 0x2a0a578c4eb141d 0x6cc19e4b3589d6 0x2f9e0cd855c8367 0x25d25fec18b11f1)) (q (w 0x138c2284bff8f06 0xb840d94c01886e 0x1e7c019803504ea 0x6ce3d182790272) (w 0x1b8c4b88be50c51 0x301632486089807 0x1d52603c4e30c51 0x63406f87bb17b6))))) (q (q (q (q (w 0xd413982bb0df6 0xcc00b80150026 0x61c13d81390f3e 0x28b25edc7a304f2) (w 0x5c00a80131482 0x1b944cd8bdb0e4a 0x5c00a80130366 0x9d4170833e8367)) (q (w 0xd40d986cf0dca 0x6ce09c879f0066 0x4e43cf828f0fd1 0x2f6e2488694945b) (w 0x6ce0a88a2d0365 0xcc01a830704e9 0x19a6334877a9813 0x2f941708c0b8c52))) (q (q (w 0xcc01a831d04ea 0x1b7c6048731145a 0x1e7c3d181b304a6 0x4c00a80170272) (w 0x1b3c3d48a368367 0x28b4601833e946f 0xcc01a827505c2 0x1e8c18e81390f3e)) (q (w 0x30c0c586569807 0xb5c4ca864301ae 0x3dc07c8ae5026e 0x1a4436786b91272) (w 0x2e3c37286e30dc2 0x12cc3d787ab0092 0x28b43ca878f0432 0x1bec17081b30912)))) (q (q (q (w 0x94c18e82730576 0x1cc418387a70f46 0x4c00a80171806 0x1e7c019803504ea) (w 0x1a843d940d78272 0x300c398830701ae 0xd413a8a2d0f46 0x5409c879f0066)) (q (w 0x9d206bc0170026 0x1e7c019803505c2 0x2f7c39240338272 0xd34019833e8273) (w 0x122451686050ed2 0x35c39281510366 0xce00b80150026 0x189c06bc9710dc5))) (q (q (w 0x6ce11581a682a3 0x72232bc2230491 0x1eec2bb879b033a 0xcc01880350ac6) (w 0xc401a8bba8d43 0xa8c38447a38066 0x4c00b828f0fd2 0x142423847a7802a)) (q (w 0x1a843924a2d887a 0x5c00980150d43 0x300e28b864297bf 0xce2604c32111f1) (w 0x24e42388c0301a6 0xcc39687290f52 0x12d438f4339887a 0x14c426b842908ce)))))) (q (q (q (q (q (w 0x2f8404883390a5a 0x8643d9850f0c9a 0x4c0128bdf0c16 0x29b2048c017002a) (w 0x244324873117ca 0x8643d9860b0a1e 0x4c3f4870917be 0x287a048c017002a)) (q (w 0x130419cc3790bfe 0x1e9c2758a0f0eea 0x1fa438480910f5e 0x119e00a8013002e) (w 0x183c25985710f55 0x5c0098015004a 0x5c23387310c92 0x2cfa3d5c013002a))) (q (q (w 0xd0c4e882f5046a 0x374144831115be 0x24e41a680f301a6 0x1ca439984c10d22) (w 0x1e543c780270e5a 0x192401280330f4e 0x13b406284670e62 0x5c3f4870917a6)) (q (w 0x1ecc28780150026 0x274604887af0f56 0xd0c17a82351685 0x2cfe3c7802715be) (w 0x2cfc37287a90b75 0x34c06e82890622 0xcc3d380370062 0x107c28787e90e12)))) (q (q (q (w 0x4c00a84290e3e 0x1c845a745bb802e 0x274429885bb01e6 0x1e9c0628bd309da) (w 0x192401287e90e12 0x5400984670e62 0x2443d78435002e 0x182c3d587b30a1e)) (q (w 0xce627583388123 0x4c00b80910d41 0x93c4794091802a 0x119e3c7802704a2) (w 0x16ee20f82310be5 0x9a2350c5c90c81 0xa32180c3010182 0x4c5eb470981ce))) (q (q (w 0x277a390c017002a 0xcc04887210572 0x1c8600b80150026 0x9a23c7c37b159d) (w 0x3e23d5c2f502ee 0x119c33687af8096 0x17fc229836306be 0x17b42ae4467818a)) (q (w 0xe340e383b70f86 0x15d43aa856f0e3e 0x4c01a8453086a 0xdc0188017002a) (w 0x19b649f8033033a 0xd8c47b866f0f5d 0x119c387866d06ca 0x1e54013893f0d86))))) (q (q (q (q (w 0x1812013c79b018a 0x24415c87250f4e 0x5c00a80130066 0x1d9c4d1802688cf) (w 0xae439284670ec2 0x5c00a80130f36 0x1eec04887a70066 0x12cc1dc40278e42)) (q (w 0xde01b8031071a 0x2f9426c8bd10e61 0x1c7c01b87b31442 0x5c00a801306c6) (w 0x6ac16187210f76 0x19b6013809104ba 0x10d43aa803713e5 0xde00b80150026))) (q (q (w 0xb0c01b866d08a5 0x9c048825d0356 0xde39087bb018a 0x9a436f82f917e5) (w 0xdc38a86c90eb6 0x54009802702ea 0x9e06287a7002e 0x119c37d82370eb1)) (q (w 0x1eac36186e30ec2 0x54009802705ea 0x9e06287a7002e 0x17cc2fa83ad14a5) (w 0x1b1c2ac81a3029a 0x18c00b82c30432 0x17544e485d50066 0x16942cd87c30e46)))) (q (q (q (w 0x5c00a80130b2a 0x12d452940378066 0x4c3d186fb13e6 0x266c59b8017002a) (w 0x1e9c00b80150026 0x239a031c7210f76 0x24401b80630eea 0xde12e87210f76)) (q (w 0x6740e382310689 0x1e9c01880350586 0xcc39087bb0122 0x27ca018c6e504ba) (w 0x1e8c60286fb096a 0x1c843dd8031006b 0x9c3a980370e62 0xc60098017002a))) (q (q (w 0x4c3d18b130df5 0x7b2031c017002a 0x18c19442198a2e 0x1c843dd8031004a) (w 0x1b940098017002a 0x1d4c01b873117f6 0x4c00b8015004e 0x540098034804b)) (q (w 0x1e8c37d8bd5002e 0x4c00b80150ea6 0x1cc4012899b166e 0x1c843dd87a7006e) (w 0x5c00a80270ea6 0xad409c40258026 0x4c012879f056e 0xcc0488017002a))))))) (q (q (q (q (q (q (w 0x9e4de891c804b 0x5c0128bef0ea5 0x92009c013002a 0x3ca009c0130942) (w 0x93c132401581be 0x1024238401782de 0xbe4317402588e6 0xce21a86348063)) (q (w 0x9c413a82bb0305 0xde0928110806b 0xdc2031c5170c7d 0x19bc025409187ea) (w 0x5c3d580f916aa 0x24c3c9804b818a 0x4c03541398f9e 0xb0e00989a880d7))) (q (q (w 0x16d2093c013024d 0x4c55343298026 0x1026009877e87eb 0x2012023c013008d) (w 0x4c02244678026 0x2260098088808b 0x212021c0130085 0x4c04340858026)) (q (w 0x11ce0098b46810f 0x2ed22dac0131371 0x4c185462f8026 0xc2e1a48b868027) (w 0x22021a4c23b11f1 0x218a1f5c8af07d6 0x14b231ac8570ad2 0xa4413c466d89da)))) (q (q (q (w 0x26da36fc24b0cdf 0xc8c47582790b7e 0x1c3e2a28bc08df7 0x1c864468a9910f5) (w 0x18a4365c5290d95 0x1a8c3a546698cd2 0x167c0ea858f05b2 0x51c07446a38a6e)) (q (w 0x1d3a391ca971256 0x204400d8019003a 0x66e0cd85588e4b 0x1324098811b15d1) (w 0x96436d474b89a2 0x1a7c32c891b020a 0x87403e850111c2 0x101c09880a3022e))) (q (q (w 0x1b542648bad0c86 0x1dfe2218b2280fb 0x1323cac4b108bd 0xbcc513479b8576) (w 0x1e7e31286290b52 0x18fc236840b06cd 0x6cc144440b8a1e 0xd3419e41b38516)) (q (w 0xae430547a38f12 0x1ebe17488688f4f 0x2044146819d14f1 0x34c32183111472) (w 0x1d7c49c878d08ea 0xeec1ba829f0c0a 0x143c41480a10136 0x2fda14fca1d0ac6))))) (q (q (q (q (w 0x126c14f47b385f2 0x10f457e8c02853f 0x1b6c36688fe8f77 0x1845318a348f87) (w 0x1fa6050809f00be 0x10aa402c7030855 0x2c409342398472 0x2724404491b84e6)) (q (w 0x26de18e88fe9353 0xcf24dcc5c10d01 0xba431349bd85f6 0x1e3449c898893a3) (w 0x277e2068b609313 0x27ce06e851f08e1 0x26ca50ec0c504d1 0x34c4bd49b385d2))) (q (q (w 0xd2611a83489443 0x13d617e84f50c51 0x11c2330c6610e31 0x23da09ac643026a) (w 0x2032272c4e709ca 0x286451c44e7927a 0x28d6287849711fe 0x29f448c86150a49)) (q (w 0xdd451a882113ee 0xeec148824b0c9a 0x12d449e86b30c12 0x26c040807f0106) (w 0x174408831d0142 0xd4c53e8482946b 0x1e5425889f706e2 0x14c2529c05d00c2)))) (q (q (q (w 0x143c18e89870e52 0x294c410849314f3 0x204451a88190852 0x1ea45ff4a358bc6) (w 0x143c21a848b0d2a 0x2074408882114fb 0x179c1a14a99946a 0x1e24545834d0a62)) (q (w 0x128418e89550f0e 0x12cc27345e78532 0x6ac40c813909cf 0x1b1434884c10942) (w 0x4e640882990ae2 0x109c40c82f709cd 0x238457b85330852 0xcfc1a181f3046a))) (q (q (w 0x144c09c86e50e5a 0x128414c85e70a22 0xc743e780930f26 0x2a6451a881d1022) (w 0x59c52b4093948a 0x92c36f8187038e 0x1b1404f809b0522 0x13ac29641398d9e)) (q (w 0x15ac3248839084f 0x207424e8139101a 0x204452f881914a6 0xa6456288fe89cf) (w 0x23fa2f3c93d0912 0x20523c9c2910496 0x187441c881d0896 0x15ac49e86490962)))))) (q (q (q (w 0x9ec592881c8897 0x1acc148824b0272 0x142c41088250896 0x1fc04185070a1e) (w 0x112e367831d0102 0x20840e3890313ed 0x4e43c98187103a 0x26c148824b0dbe)) (q (w 0x1b3c362805d013e 0x139c2f3882080bb 0x7340e5817d0352 0x112c02e880d0576) (w 0x1b3c3d489711516 0x2043c187810f0e 0x204418e809f0136 0xc7432080931062))) (q (w 0x264c408405d9022 0xeec1c688208273 0x122424a88291032 0x266c30285630aea) (w 0x20d414d81390f06 0x2044050809b00ba 0xbb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,188421),(1,12080971835),(8,17613853160288775911932482322849480708),(9,1139522868595826832),(10,10330573045877071863828),(11,1387139475112747028),(12,927837191354343568),(13,927837191689978000),(14,927848737300267152),(18,12617969311018801291286),(19,4612100382032457539620),(23,11953868503918762827842),(24,1711436585126035509),(25,3468384250459064819762),(26,9187325324954648723604),(27,851282594758877330),(32,106663500726409),(33,106663500767378),(34,106663836401810),(35,109414427410578),(37,3791545958151017445236805292038890947401007108),(38,11275468937),(39,13422952585),(45,15089778950057228369924),(46,100066900713582),(49,210014103625815),(53,112161730035856),(62,38094646016370567862757734129905995770752204324868),(66,106663500832914),(67,106664373272722),(68,113812473921682),(72,130305551278274),(73,100066900713585),(78,1319068),(83,1270064574820999191),(87,129660319644891343849947155),(102,98966516703378),(103,116558702747794),(104,128657424294033),(107,3121473),(112,10256777044239291965458),(116,100066162565266),(117,117658348609682),(122,217894373905068582172308439048),(132,8191345281055142961309),(147,954864288220348562),(151,562999985361608757),(154,115465033769530252841336863),(155,14094708618988599263263),(166,97318457409704),(168,176480005750844),(174,127243058301481241373081635),(184,16644964520),(185,136354139701368),(188,10773132750418941878306),(193,94569275629730),(194,98967590576290),(201,100616455241791),(205,130857387286697),(207,1071983718196175011),(210,819750800968704162),(211,1035923583082487970),(214,71953004475805459359577655071859949609),(215,9187532510326904512532),(217,8486331036854419472534),(218,1121523313090568337),(226,210014305083454),(240,837765199746654375),(245,1342130966160039973),(246,210014305083486),(247,114859537981652103437107245),(253,131955623100457),(262,1342104578082299938),(263,11437233557518980358191),(268,1720437187243892823),(269,14094708618988599263279),(271,128452426897000134244384806),(284,2271830445472209030954462866440196),(287,11216124826914795126824),(291,131955422773452),(292,131953275027628),(310,12544200349672563974212),(330,1612347497383510054),(335,118756987576407),(340,230905831194677),(343,175926021677109),(345,210562785706072),(351,175925820317749),(353,1139543212781961360),(357,21475319861),(359,25637544030),(360,1076477972109123778),(361,25703178293),(373,1040451375120163017),(374,1121523315708190921),(383,208915598319661),(384,11363757330148387749917),(389,12617996333166656790595),(391,1135019818724262044),(402,210014304690223),(404,1085497818096042128),(405,117572131616617501670113286),(408,12819316918),(409,1040435979876753577),(412,1531292598487416885),(413,25636487255),(420,2292105426830165765949484571869188),(422,3547457),(426,13624737989),(430,15532428756830967447572),(432,29622150964808873643827255),(435,12027736546106405347394),(440,112163609419970),(441,116561924366530),(443,37782326334113491792052244),(444,562996686424023090),(449,1261056277732368406),(458,963883583378350274),(459,1035941177416278210),(460,1035945575865442498),(463,1085497266528452719),(464,127006882062499),(466,1531292598688980997),(478,8855410045063773323400),(496,193520355442765),(501,6288116494234483031871838868660265),(504,130306155331784),(506,1139532216055201936),(508,210013633888335),(510,12988048107348435812431),(511,25636249679),(512,1711436585461309493),(513,3137857),(516,1071983717927633042),(517,7748727318113027132803796947238978),(519,1080990367426560146),(521,1153054011597381808),(528,1585318751787147337),(531,1585335794620104789),(533,12396716465226540220488),(536,114912791199944),(537,9187514494283691925649),(543,309512516130751096919064748082),(547,117571356758811707972272146),(555,11363464597822077575204),(563,972895730032459922),(569,4685778901167257960827671687643280),(608,3449173),(626,118781573882040539880226820),(633,1711436585125978189),(634,208915598581789),(640,14610172612439680614406),(646,119860995530845),(650,12618036867212637823055),(652,210013633863759),(669,1751954682080706564),(675,1914088669464338473),(677,1396148323836420118),(693,140754199945385),(701,15436226633),(708,614080526323379183558149144696),(720,63140865375838989864324995017575809028),(723,1720568577876754511),(725,1711436585461309485),(728,9445872508945898004583),(730,7600842276523591581840),(733,1085498367918350385),(762,72846488458864483460726960),(768,235302065684530),(776,1153058408234557624),(790,210014305083479),(791,7600842271575050961040),(794,1080973873812135988),(796,1531274456545697812),(808,36573252940546272940818452),(809,208915598762044),(810,14499438098204019703812),(811,131954214576300),(812,14647012050793696116740),(813,1810577),(814,14794586003383372529668),(815,14794631044877875544068),(816,188574633656412),(817,1531274456948449353),(818,596758434193022724396086067374),(819,12544200349672563974164),(820,4612231006213263294520),(821,188572553150552),(822,1585318751787196445),(823,11437260579116945915942),(824,1585317652275585104),(825,116561655308372),(826,14610163604140780027908),(827,130869835760325128897200163),(828,14942204997467551956996),(829,954855483939135528),(830,14351918195407746891782),(831,3416427),(832,25636487227),(833,227055728476210),(834,2271904730338006148787891343589382),(835,231453774987314),(836,3186967),(837,510089935508051612032952303656),(840,3449113),(841,22885023838),(842,12617996333166656897079),(843,3547417),(844,3186971),(845,3219739),(848,210013902397502),(849,32341496072070405642625050),(850,1724210330074572507794143667339268),(851,3252517),(852,1585329197550338121),(853,3468384236713223028744),(855,94905288805022433649508378),(856,3219755),(857,927840490963058740),(859,3383643),(860,3416379),(865,3416373),(866,3449141),(867,132506923622598),(868,3547445),(869,4464539958933763620920),(871,3449143),(872,1724175665335251888982071854546948),(873,3383611),(874,3416411),(875,1441220604396527672),(877,229254751731762),(879,1396149973036736550),(884,25636331579),(885,3219787),(887,3252549),(888,3187015),(889,3252551),(890,252562438029986288850331385860),(891,208915598811228),(892,3187019),(893,945879890288338171003354406962),(894,138555109474428),(895,1715940181666127928),(899,1035934577795940454),(900,968378385771577503),(902,16644186153),(903,11363685296194319745077),(905,3514709),(907,3468402265407464554551),(909,9335137999112042094736),(911,900826588974825544),(912,767598993546580010801077567526),(913,8523364153085176234130),(914,927841590474686518),(915,1139531116745236628),(919,8043757814362546061384),(920,1135013769598091388),(922,11806425174960337567800),(923,128656686538949),(924,3449189),(925,232760535926521445027263594516),(927,3449191),(928,3481959),(930,208919893876828),(931,131955623403604),(932,3481963),(933,3858156880637391879129872562009310750438457350),(935,873798394140835894),(936,193520355475543),(937,954869784503271508),(938,963876983758012502),(939,3800452668132514504777),(940,175925887369257),(941,169328750534697),(942,103915124465826),(945,25300942942),(946,828761848514101396),(949,959367887847751827),(950,68725181472824),(952,4612231013361833705528),(953,792356889630184807426532278331),(958,126458467663945),(959,14647124667723489001476),(966,3383639),(967,12618036867212637823049),(968,207264250822744),(969,1396163717401862197),(970,1121517267924459716),(971,15705358435),(973,1121498024188706953),(975,7870515798429806254981881165643780),(977,1724912746170351664),(979,140754199961769),(980,3449175),(981,1387139475112828948),(983,837769594638147638),(985,4612172437977026674708),(987,1117010367412379700),(989,441402797100351538),(991,16644751449),(993,29621892683356498305671218),(995,968378385838825619),(997,118761551593629),(998,2892057),(1000,3137817),(1002,981884780365406231),(1004,12215189561),(1006,1121528262906282152),(1008,16644636761),(1010,122609909031058),(1012,1121528814340227217),(1014,122609909481647),(1016,210013029621815),(1018,131957099831405),(1020,210019204644958),(1022,208915598762043),(1024,25636356155),(1026,14462751801482010001480),(1042,981897980142665818),(1131,136353804877913),(1132,16644964582),(1133,136355549855864),(1134,1040449724912951465),(1135,3121509),(1136,14462598659850004201478),(1137,1582191371073917402547305542893572),(1138,12617996333166656921670),(1139,208915598770229),(1140,208915598811189),(1141,210014103363639),(1142,12433456811741953523718),(1143,3383607),(1144,4612172457770585030709),(1145,14351864145614343290884),(1146,11252856182725641633796),(1147,14499483139698522718212),(1148,1582216129875072045039775274549252),(1149,14130629347210840129606),(1150,131403384914083),(1151,11437373172956122243122),(1152,3481957),(1154,12544457057050414456914),(1155,544982288182976562),(1156,1076469725167599760),(1157,37726237701609613682603340368872850858710633857028),(1158,14056914439506498437162),(1159,563010433742094389),(1160,1630371791967707210),(1161,199019188805674),(1162,2711877),(1163,210560637960248),(1164,1121518367436087446),(1165,954864288220348567),(1166,11363757331797856657444),(1167,2449691),(1168,127008023060646),(1169,1121496924677259414),(1170,968391031363518614),(1171,4058562950183015301158),(1172,3137879),(1173,1040449725718405270),(1174,2892117),(1175,1387139475112869893),(1176,1387141124581662725),(1177,231452701007907),(1178,3394597273064379547668),(1179,208915598630972),(1180,3383679),(1181,3137913),(1182,136903694655657),(1183,3416405),(1184,1121500773102297254),(1185,27808430166954960969154596),(1186,8120942684),(1187,1040432131384615062),(1188,210564597612600),(1189,8486466160788374044817),(1190,990910129817329860),(1191,3800425643785635569726),(1192,25569378366),(1193,226507516215352),(1194,25636356151),(1195,986406529182982294),(1196,125736255201669285199405106),(1197,25636331582),(1198,2548021),(1199,140754200223945),(1200,140754200223957),(1201,1040432681274646678),(1202,136903694672053),(1203,1121523313090568342),(1204,136903627808952),(1205,3137845),(1206,229256563753020),(1207,229256563744828),(1208,3416445),(1209,209465085960248),(1210,25636298807),(1211,990910679573176515),(1212,208915598639163),(1213,1121500773102297238),(1214,11437373171306854801458),(1215,140754199961781),(1216,3137917),(1217,1121500773102198934),(1218,210564866211932),(1219,27716730942),(1220,1860035030454779983),(1221,6369374840931900075437193016082455),(1222,15973802023),(1223,136903493492920),(1224,4259959620605636194995077312444950291255705604),(1226,25636233278),(1227,17181909081),(1228,11806479191216153337904),(1229,3449209),(1230,2629943),(1231,8892371093252514169000),(1232,1121514519010910377),(1233,3514649),(1234,1697905441788575752),(1235,210012559859767),(1236,1071983717189296168),(1237,3416421),(1238,210030343946319),(1239,2629941),(1240,1153058408301519029),(1241,120406255050813),(1242,1121498024322932788),(1243,1396163716999209010),(1244,210014305083451),(1245,927846537807249552),(1246,11806479191216153296941),(1247,25233924152),(1248,3137889),(1249,4169428083103199043657),(1250,130857387614409),(1251,25636298814),(1252,130857387352233),(1253,3121493),(1254,3121461),(1255,169882935853116),(1256,208915598770235),(1257,136901345747033),(1258,16711614553),(1259,132506655056079),(1260,136903694672041),(1261,828762948092846230),(1262,206716306915383),(1263,12618072894360322195535),(1264,1053942376752324662),(1265,130857387548873),(1266,136354072559711),(1267,139104864895071),(1268,13423149159),(1269,15436677288),(1270,16107765928),(1271,10330573038180490354708),(1272,10330573038180289028116),(1273,1540279456911474719),(1274,13422960681),(1275,1121517267924459668),(1276,126458199416918),(1277,9445818460257039810735),(1278,109962437992520),(1279,72846304027460789452734608),(1280,1724912746170343477),(1281,1117010918443516017),(1282,132506654728355),(1283,8523224525002375504008),(1284,6752323574330410852500),(1285,51681207738421),(1286,1387155418501259314),(1287,208915598639157),(1288,4612172437977160917014),(1289,102266795630643),(1290,208915598762076),(1291,103366958029716727928602697),(1292,2810167),(1293,65894353330326225373872186),(1294,11363577188362517651492),(1295,1531274456545771573),(1296,1121500773102297111),(1297,25233924184),(1298,131951127027819),(1299,14315015698961427202052),(1300,1040435979809530006),(1301,15436226681),(1302,1540281106246066198),(1303,117571246064808974679588868),(1304,1886474566522034645188754758746116),(1305,11437260579666835972118),(1307,8539483772414766191041708695150614),(1308,12617996333166656798775),(1309,210022224674910),(1310,139104932995256),(1311,101167217672229),(1312,25233924181),(1313,206720602153048),(1315,1121496923871936657),(1316,1071983718196240547),(1317,1396146674501828646),(1318,1396146674501853222),(1319,1261056279074643988),(1320,3137847),(1322,12987016786332638421065),(1324,193520355475541),(1325,136903627710648),(1326,9187518998432739565704),(1327,1121523315238314129),(1328,1121522764475736245),(1329,1139547611097579665),(1330,11363464596172743024676),(1331,11806479191216354689072),(1332,187473041522776),(1333,563001636642553916),(1334,563001636642553909),(1335,122610379243678),(1336,25569378398),(1337,563010433809367132),(1338,1153058409241305256),(1339,210564866080828),(1340,48384350748727),(1341,11275477105),(1342,5839167543),(1343,210014305050718),(1344,2892119),(1345,1711436584052023349),(1346,12617996334815991488567),(1347,1085498366040080493),(1348,563012083009699932),(1349,3514721),(1350,193520221249624),(1351,130857387237539),(1352,11275477065),(1353,1040411236905123949),(1354,23019241566),(1355,1040453574143418569),(1357,193520355475529),(1358,1396148323836420134),(1359,1396148323769196582),(1360,1053944575775555645),(1361,122608365813934),(1362,8120926299),(1364,1004421478052601992),(1365,210012559884319),(1366,1891580569281298461),(1367,11252865191024542220294),(1368,981901272838471763),(1369,131955623256148),(1370,1855531428746543112),(1371,828755249295925287),(1372,175930249535544),(1373,210013902397534),(1374,210013902397531),(1375,208915598770267),(1376,15973802055),(1377,15503056967),(1378,12617996333166656675891),(1379,11363865418738669363250),(1380,3121495),(1381,46733405413429),(1382,1711436585461702716),(1383,1540281106246066246),(1384,25636093983),(1385,25636036639),(1386,544996033957650488),(1387,208915598319645),(1388,210014103330863),(1389,210562785673296),(1390,127006815051942),(1391,175926021685301),(1392,1117012562744901725),(1393,7969961830873486770324),(1394,11437260581316170539046),(1395,14631485535),(1397,981902380738797652),(1398,126458199302230),(1399,47832917049397),(1400,208915598581813),(1401,126458065084500),(1402,1531272257522516045),(1403,14499559723433250127876),(1404,1878054926186668085),(1405,228704727564376),(1406,210563054059570),(1407,3615985221895981555762),(1408,27918057531),(1409,126455112474726),(1410,11363577187812761837597),(1411,231454378967090),(1412,131953878057001),(1413,193520355442705),(1414,140754200207561),(1415,116561655046231),(1416,1582216135013560243774555336785924),(1417,175929444237353),(1418,123875410563966681466545386598760192196612),(1419,12987070829527898366025),(1420,12986931216290182438985),(1421,64474697436509138918827340287623430148),(1422,11363460092572981411860),(1423,4665206772184756009858194104090628),(1424,12617996333166656921622),(1427,1121514519010205719),(1428,14056689230934203318292),(1429,6107390005),(1430,11843079942089057124372),(1431,116561655005225),(1432,119860189937705),(1433,1585329197550370889),(1434,1711436583582261301),(1436,128657222557782),(1437,12175256455500821782597),(1438,544987237864374289),(1440,131956025909338),(1441,279798931323641768027426439172),(1442,136355146301539),(1444,1720503715951943774),(1445,109962438058024),(1446,3136225748146872295474),(1447,1540279456911499286),(1448,31057891141779388018424301542543539786455239933956),(1449,14499523693536048365572),(1450,7971828799153449755057960710619140),(1451,1080992565509873716),(1452,1080990366486618164),(1453,128654940856372),(1454,12765570287405265018909),(1455,3800425643785635618886),(1457,12544200349672429494291),(1458,16643334161),(1459,153937533927429),(1460,1121517267924459541),(1461,1117019159479050347),(1462,235851553144920),(1463,209463274078296),(1464,231454110531634),(1465,12396757014665818128460),(1466,120960574849045),(1467,12080865429),(1468,1071983718196240559),(1469,130857387352239),(1470,130857387614403),(1471,75263823616291722141278388),(1472,2892123),(1473,138554572242985),(1474,115158154280041279920726066),(1476,1585318751786737685),(1477,12617996333166656823363),(1478,12544200351321898524740),(1479,175925887459384),(1480,175926021586985),(1481,98967321714740),(1482,11584834534455803854867),(1483,126455917715508),(1484,194072191795292),(1485,8519572712786587280351088701734916),(1486,208915598368797),(1487,175930249535529),(1488,954855485818429480),(1489,187473309876274),(1490,3121467),(1491,14056842373115293614154),(1492,20771073923561113647448597567545327620),(1493,1076488969238864046),(1494,12765570287955625025562),(1495,210014103625807),(1496,136353803870281),(1497,132506923622566),(1499,990910129817362633),(1500,1387141674337476627),(1501,9187518980837935972488),(1502,229253677752355),(1503,11953868503369007013954),(1505,7890624882220976496232911356428294),(1506,1531274456680013877),(1507,1531273906789957685),(1508,186923084324917),(1509,17115575191167699038926681480905146372),(1510,208915598639149),(1511,210019204644951),(1513,423388948346871861),(1516,8892371083905792802978),(1517,12617996332616766865463),(1518,1085496718316462281),(1521,4612231004565740650549),(1523,1071983718196175017),(1524,1720437185901617214),(1525,25636069407),(1526,4612231012812077891640),(1528,1693419986183954488),(1530,1396146674501828639),(1532,1396146674501828630),(1534,106180727260934236618593082678155732369412),(1536,12544348970109601751060),(1537,210012828524606),(1538,139104932995288),(1539,1711436583985127484),(1540,1582216135013080628428638888443908),(1541,563000535117430840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474192,get4 s2474192 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474192 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17dc2f986310c95 0x255209cc0a1013e 0x180c09c41a98a16 0x24c418805d0b7e) (w 0x7340af81ca8273 0x6a2225c09f0136 0x2092273c4dd130a 0x20e42f3c4e70c32)) (q (w 0x17cc32485950b7a 0x16fc09c88350bee 0x184049883100ba 0x20403f805f0106) (w 0x17640880a1013e 0x24e2ea85671051 0x20404185950bcd 0x19f209cc81100fe))) (q (q (w 0x4e42de45e78466 0x18641c805f00c2 0xe7a049c0930be5 0x189a09cc0a1013e) (w 0x19043c089711366 0x20942b988310272 0x20403f808309ce 0x1744048811063a)) (q (w 0x20b209cc0611072 0x16942cd88310126 0x27c41c80610272 0x18602e88090142) (w 0x24e02e870d1011 0x298c418805d14f5 0x24e2df809300c2 0x170c41886490b61)))) (q (q (q (w 0x1e0c3d48b208273 0x143c40e864501be 0x30144108489096a 0x15cc40c883114be) (w 0x174404831d0af2 0x1c3403080931022 0x17440485671052 0x1860af818280bb)) (q (w 0x2a4a049c48b169d 0xa8c19c439f8b4a 0x20a40da88088673 0x12cc40c85650af2) (w 0x281a2d8c2b70c1e 0x158c4048829056a 0x26c2d888350aee 0x237440c409b813e))) (q (q (w 0x158c2ba88091052 0x27d440445b18aee 0x16c441a81b514be 0x291c22581848b7b) (w 0x20a42b388090572 0x26c2d888350b7a 0xacc19d409b80be 0x19242d8c83909d6)) (q (w 0x20740c2848b0ad6 0xae452384330896 0x159440488311032 0x17c41485670ac2) (w 0x17404d88210a1e 0x19242d8881c80bf 0x183c305898f0912 0x6ba225c50f056e))))) (q (q (q (q (w 0x20e45318c050baa 0x143c5e980c509d6 0x20403f844b0d66 0x20642b988310106) (w 0x17c0da88090af2 0x6be02e809b1042 0x20e44b8839f11cd 0x12d431f8c050f02)) (q (w 0x112c35981af103a 0x15e42b988191062 0x20c02f81b51012 0x2084287808100fe) (w 0x119202fc05d0136 0x17542ad80d10752 0x20c44e4819d0972 0x2024414865b1032))) (q (q (w 0x158c2ba856f053e 0x208402f88350aee 0x26a202fc05d0136 0x144421040d18aee) (w 0xa7e0f9823e835f 0x17c2df80d100b9 0xf8c29940d1906a 0x7e41a2439f87ce)) (q (w 0x344515442183ea 0x4bc4da40d1906a 0x2054412860f062e 0x20b441c861b0c32) (w 0x297c41485c90272 0x20c41084a91032 0x125c244808100fe 0x13ac330846c825f)))) (q (q (q (w 0x20e2225c50f086a 0x1cb429684eb0c26 0x155c1ba846d0f52 0x6ca25cc4350a1e) (w 0x252c010802301d6 0x1fa451241b380fe 0x16fc0d984b9105a 0x17402f80d1025e)) (q (w 0x14b20d9c81d08d2 0x13ac2ca84b99732 0x4e441888390be6 0x27c0da88290b86) (w 0x20e204fc5bf0142 0x2f4c40a84eb0c2e 0x6cc15b86b30006 0x1fc041881d013e))) (q (q (w 0x17c068812f0102 0x193203fc50f00ba 0x205430d86170fd2 0x263c30482b70006) (w 0x1fc21981b5096a 0x34402f85bf00ba 0x6d42bd405f88d2 0x17c40c80d100ba)) (q (w 0x17e02f88191522 0x208203fc4eb0c49 0x17602e805f0136 0x9f202fca770c81) (w 0x84411f40818496 0x60a041c33f068a 0xc7436f409b82c2 0x27dc0588918813f)))))) (q (q (q (q (q (w 0x34617786268143 0x2552097c51107f1 0x189209cc31d1402 0x271a0b0c4eb12e6) (w 0x6d623a81b39252 0x84628584dd0a55 0x9f617c829114c9 0xfe64558093116d)) (q (w 0x26ea219c01b0b69 0x674463457b80ba 0x6c20445b1909e 0x16d602e8019003a) (w 0x6c00c801d0e0d 0x89c0f045bd80ba 0xd2e1a58bbe83c3 0x1bd2318c5d90335))) (q (q (w 0xa8c1bc465b869e 0x19863dc8b1e86f3 0x10fa37ac2911421 0x974001443f849a) (w 0x1c3601f8bca8e0f 0x1bea3e7c299136d 0x15cc42446fb84a6 0x20262b388468fd3)) (q (w 0x8b4219c05d0865 0x20460a28908901b 0xdca40ac2230395 0xdce1dc83bb07da) (w 0x1cc240cc56710a1 0x17400d801d0032 0x20862b088d2903b 0x3ca414c5651139)))) (q (q (q (w 0x287a416c0c50546 0x2252418c4a114d2 0x20e62b088358ae2 0x20e446285651131) (w 0x159c2b0884c9073 0x1fa63f488c49207 0x202445c49039206 0x242619c885e9013)) (q (w 0x18be02e80190c5d 0x22624a5cb9710c5 0x1b5a4b9c5650ac2 0x21544c9c2990626) (w 0x2d408849a990a6 0x26ce2d28888816b 0x20fa4dac0650a09 0x158444249b782ea))) (q (q (w 0x94c42949bb9112 0x159442b49f590aa 0x87420386849423 0x1adc321863f0992) (w 0x26044004a259272 0x112a51ac9d11457 0x15c442b444b8916 0x291e5388a14948b)) (q (w 0x294e36d87810c8d 0x1a0452bc98113a1 0x218a531c85514bf 0x26044aa4a658ac2) (w 0x2152548c62514f7 0x94c1404a938006 0x16bc11c42818646 0x19c41b2811d0702))))) (q (q (q (q (w 0x199c23686250c52 0x1ea44b88a8b04da 0x1e0c3c087870982 0x143c3ab848b086a) (w 0x15d442b436589d6 0x2a6611881ca8eaf 0xcf2553c56f10c5 0x274211dc2fb0476)) (q (w 0x2192574c9710b4a 0x17244304aa7954e 0x2c862718624963f 0x2d2591c4150aad) (w 0x8407540b5827e 0x10541ab83ce964b 0x10562b98846879f 0x285a59bc573107d))) (q (q (w 0x2c40744a178926 0x156c4088558967f 0x1a2a408c05d0516 0x2852345c05d003a) (w 0x2e2411c4b4789d6 0x35c4e84b4f8a56 0x4ac1864b619572 0x300c24d89488257)) (q (w 0x17400e8588970f 0x2e261518bb88b13 0x17427d84f700d5 0x175c1c5855c89ef) (w 0x1ae02e806a89f7 0x132027c05d009d 0x174161404d80ba 0x27fe02e89fe8587)))) (q (q (q (w 0xca238dc05d0e35 0x1741fa432980ba 0x7602e801c87eb 0x6a00cc05d0031) (w 0x174239401b80ba 0x4e02e801288e7 0x22fa02ec05d0f35 0x158c581479b89b2)) (q (w 0x9540c48a4a9607 0x26543424189852e 0x15bc45946858c82 0x194c2cd890c972f) (w 0xb04137490d8a6e 0x2ed61e188f89733 0x19f447084e50f3d 0x16ac32189950a36))) (q (q (w 0x24e4192876112e2 0x19f43cf44e58ebe 0xc9e19385ab1752 0x139419385c5175d) (w 0x1d7c4b88939064a 0xb242c643278ec2 0x1e0c3c0867f0d0e 0x1564168855a8593)) (q (w 0x13962b9884485a3 0x1e7e5c784030351 0x2e420bec17d04dd 0x159c4574ba9847a) (w 0x12d44ec4bb9908a 0x2f06258847e977f 0x2f2e17c86e5067d 0x2dba267c4e3099d))))))) (q (q (q (q (q (q (w 0x271a5e8c4eb0a1e 0xcde28783370566 0x18a419b879117e1 0x125428784eb17a2) (w 0xcae2e6832a866f 0x60a3c8c971157d 0x49e09380cf00ca 0x72c0e482030491)) (q (w 0x1b5c4b786e297a3 0x6c3aa496f85d2 0xcca3aac01d0032 0x1a9c33a4bd5856a) (w 0x17bc102814c8d4f 0x176c31742058bee 0x39424345db8bba 0x157e1c8855e97af))) (q (q (w 0xcfa5efc80d0ab5 0x1f2c0664be185f2 0x23a40414be588c6 0x2e9416b4bef85f2) (w 0x2d2e2bb8b4a974b 0x2c525f8c38d0ab9 0x12542364b1581fe 0xd625f9c43d0a12)) (q (w 0xda61b483b707d2 0x9b422784371159 0x2fee2b788d297ef 0x2ffe24b84a1113d) (w 0x2352606c5731085 0x22d2607c8d30ade 0x143c4594c118a1e 0x305628788ae9827)))) (q (q (q (w 0x232260bc50f116d 0x2dac4664c199032 0x220421a887e96d7 0x229429e88a29837) (w 0x229c21a88b28a7b 0x22245658862983b 0x2214157885e983f 0x308e01183709843)) (q (w 0x2232357c24d0d5d 0x48c0884c258006 0x30a62b08888984f 0x5060a4814109a9) (w 0x190460985c31829 0x159c42141498c86 0x2312616c8a31857 0x165c4694c2f8ae6))) (q (q (w 0x2e7a618c7f5119e 0x11e41ca4c338806 0x19c034830c88f3 0x30d63fa8626861b) (w 0x2222613c0b3184d 0x17244644c378ade 0xd4c1ca4c39919e 0x30ce61988009877)) (q (w 0x119a61ec5c11541 0x30fe290801d0032 0x217a620cc2708c1 0x165c0684b1f963e) (w 0x233446a88d110ca 0x310426a4c439116 0x26de4db88549883 0xb5a498c9310f49))))) (q (q (q (q (w 0x229a622c24d05c6 0x311e44788a30ad2 0x2112624c5991161 0x13521f5c86f07d6) (w 0x170c44440b5816a 0x10d46244c4b910a 0x2c42414c49983a 0x22da626c9f70962)) (q (w 0x19344d84c4f892a 0x314e06f888098a3 0x31564558435116d 0x220262bc99d1751) (w 0x5143174c598676 0x23142e488ca98b7 0x170c2e088c298bb 0xabc4334c5d98ba))) (q (q (w 0x28545504c5f911a 0x5d44334c618c52 0x319618b888698c7 0x22a2633c3171119) (w 0xc8c4364c698942 0x22c463289c698d7 0x27d650989f498db 0x21a2637c2ef05b5)) (q (w 0x105c39b4c71863a 0x31d62b0887698e7 0x218a63bc5631191 0x59263cc8891506) (w 0x158c2de416582f6 0x22143f8887298f7 0x21dc3f8888898fb 0x1d9263fcc7d0b86)))) (q (q (q (w 0x2c40214c818582 0x16d40cf84089907 0x10261298878833f 0x227a0bcc6a702f1) (w 0x285c44745b589d6 0xfaa353c8a3113e 0xfae440886f0626 0xb6c16b821503b9)) (q (w 0x85634a88ae83bb 0x220216dc2b504dd 0x321618b8a178a1e 0x18fa62cc68118b1) (w 0x4fc26a4c7f98fe 0xc5c442413f828e 0x2234275887e990f 0x31f660a8c7c9913))) (q (q (w 0x322e444870710c5 0x190c63285c9190d 0x323e18b887c991b 0x2ec65d8849b1121) (w 0x221c4678b9f1095 0xba417c88549923 0xba450788549927 0x63454f4c958c52)) (q (w 0x25e44c08680953f 0x28ae5158978992f 0x232264cc93f04d9 0x16d445b4c9b89d6) (w 0x327e64d88a2993b 0x2c3c448849d113d 0x32861898872961f 0x328e424875b10bd)))))) (q (q (q (q (q (w 0x9ba05ac0b50901 0x1fb2030c061061a 0x4fc07547ed811e 0xc59b8c8a827f) (w 0x329e27588a4994b 0x21da654c31d10e5 0x318c4284cab863a 0x32b62b9883c98c7)) (q (w 0x18fa657c31d10e9 0x255443a4cb198ba 0x32d618e88789967 0x190c65981ed1955) (w 0x3236646863e996f 0x221a65cc4a7111d 0x319456f4cbb8b36 0x32f646788611542))) (q (q (w 0x233a65fc2b504e1 0x17246594cc18a6e 0x13ac4364cc38c7e 0x331e2bc8850998b) (w 0xd2664c41d0bbd 0x444613803700ca 0x309e50788608223 0x332e421818d10d9)) (q (w 0x2192666c429111d 0x2f2c4674ccf85f2 0x32e624f8cb899a3 0x16224dac0691369) (w 0x25c456645898032 0x26164c28640959b 0x283a669c4eb111d 0x334c44e4cd59592)))) (q (q (q (w 0x32ac2e18ca899af 0x289a66cc6430c7e 0x93416a4cdb8656 0x1d243c24cdd85de) (w 0x3386340885499bf 0xb263c082c91599 0x3022566c0d301ed 0x7fc04d4c0989ea)) (q (w 0x7fe11b89bc8137 0x26f61a682fd067d 0xbf43144ce38ed2 0x144c47088f709e2) (w 0xbec3134ce58a22 0x1c042154ce78b5e 0x33ae5ce8b1099d3 0x14ba676c0190d15))) (q (q (w 0xcb42c44cef8856 0x10ac2984cf1865e 0x3022679c05b0e0a 0x1c0c6774c09863e) (w 0x33be1568b8e8e07 0x221267ac97910f9 0xbfc5134cf792f2 0x16bc178862699f3)) (q (w 0x33ee125895885e3 0x33f627785ad0c49 0x2152178c2f119d5 0x2642994ceb9002) (w 0x3406287889099ff 0x22ca681c43510d9 0x13bc3124d058ac2 0x342648b86a09a0f))))) (q (q (q (q (w 0x33d644e8cd719e9 0x1a2a685c91d1351 0x21d2345c0190aee 0x1ff46534d0d802a) (w 0x22c23fecc611912 0x329c4674d0d9a1a 0x9cc0bf84f6994f 0x1b6a687c4650eca)) (q (w 0x2b944364d1184a6 0x21da665c87f1996 0x1bda689cc1d1a22 0x26ca68ac8c5193e) (w 0x345e312862905d2 0xb6a68cc2e310c5 0x14d442f42db8302 0x21b450f88529a37))) (q (q (w 0x247e48f81069a3b 0x496103812500d5 0x213268fc8ff1161 0x34864628877153e) (w 0xba44e883131749 0x17244524ba584a6 0x34962e488969a47 0x21fa693c5c91161)) (q (w 0x166c52f4d2998d6 0x22ac43f88a51a46 0x31b42e48c589a57 0x2e865d088449a5b) (w 0x2112697c15f0089 0x143c6194d318af2 0x34d664187649a67 0x2b2a03fc98100fd)))) (q (q (q (w 0x22ac4338d3798ce 0x15846454d39911a 0x34f62b2887c9a77 0x52404983111441) (w 0x159c41f4a21915e 0x35065d1844e9a7f 0x307a6a1c0031109 0x229a6a2c8a71956)) (q (w 0x34cc44f4c1f983e 0x28aa699c8ab1086 0xd944ba4d478a1e 0x28aa6a4c88d10d2) (w 0x352e44288c9182a 0x1e944098d491101 0x22ac6a3889e9a9b 0x21bc1b28bce9a9f))) (q (q (w 0x1b5a6a8c7a1101e 0x1dec1a68d538532 0x354618b8d5112f2 0x305c019c2530065) (w 0x35466a8887b116e 0x355e6a58d559a9e 0x204c4408d4910fd 0x143c5e94d498f4a)) (q (w 0x2a4c440887f1ab3 0x356e15b82b90006 0x353c6a584891aa1 0x35245ff8d569aa3) (w 0x350a6a4cd4b1ab6 0x350e15b82b913d2 0x210c665899d173d 0xb2a6abc8ab18d6)))))))) (q (q (q (q (q (q (q (w 0x22ac42c8c9501ae 0x7ac582891e81af 0xb5c4d48d0b0ba2 0x1a845f5864105aa) (w 0x24e4369834d0876 0x1dbc3bd86c50d0e 0x27d464a82e90eea 0x2b2c433491f862e)) (q (w 0x247e18b891f160b 0x27a415d853501ae 0x12fc69e8d43051e 0x178c3058d4912be) (w 0x1bfc67b49e989ae 0x1bfe44288c9190e 0x135c305828f13d2 0x22dc60b8bd293d3))) (q (q (w 0x350e06286389a17 0x34dc6a4c24d06f1 0x272c19c4d5b81ae 0x22346afcc951abb) (w 0x356e6ad887f1ac3 0x21fa6a7cd4f10fd 0x14d448f40d781ae 0x35c14780030572)) (q (w 0x358625f80d71ac2 0xedc19a808d0731 0x248c4bd81bd0456 0x2c41f983ef0306) (w 0x33c282801f0042 0x4ac138826f0252 0x351c43341bd936a 0xde4685439990b6)))) (q (q (q (w 0x6f41bcc399049a 0x12dc26b8d4f1aa2 0x1fe40de8cea876f 0x2234287836517a6) (w 0xedc3d288131102 0x135c6a78607096e 0x35345ff8d54837b 0x356444043b79a9e)) (q (w 0xadc15c80031526 0x135c6a783b70c1e 0x6f62f189e9037a 0x24cc5b1870d08d9) (w 0x174419084c10f52 0x325431f89c70eea 0x306c245850f06ca 0x1e944098881111a))) (q (q (w 0x23419a43b79a9e 0x1f1c1cb89230456 0x33c0108bd701ca 0x9c2094c2710252) (w 0x34921cbc5ff120a 0x325c30c83ef8aca 0x14160de84b309ae 0xb9c109842511f1)) (q (w 0x14cc5f5868105ca 0x1e0c5c783430b4e 0x241618b86e50e5a 0x6f425985051051) (w 0x28466ad8a108a0b 0x6f425985051a79 0x159c2a5883c8a0b 0x206463087750d9e))))) (q (q (q (q (w 0x135c15d82b70c32 0x183c147848101a6 0x247a0dec1bd0a0a 0x35c6b082b91a36) (w 0x135c25f81bd0006 0x35e282860f051e 0x21520dec2bb1a7d 0x183c06b81bd1ac2)) (q (w 0x21ca06bc4d70a0a 0x12cc37f81290532 0x26d409584d70c0e 0x183c14786fe8253) (w 0x228c48484d70252 0x33dc3ba84c11a96 0x27a406b84d71192 0x2cc09180ce81af))) (q (q (w 0x1dbc49c8d2c8167 0x11d2067c61918c2 0x1a9c1bd85ff1316 0x8fa091cc9d19ae) (w 0x14c41a0842b00f6 0x48c1cd8d330356 0x1e0c3d483170912 0x1e1c54587810d72)) (q (w 0x143c4008789069a 0x1afc5138699193a 0x206c02d87050cf2 0x16bc307805b8f5a) (w 0x13bc28782e9146a 0x322464e84eb09e2 0x1ee2f184bf019e 0x4b416c81d10a01)))) (q (q (q (w 0x19d419a80a705ca 0x197432c822b0d3e 0xe0443d897b1246 0x96c33680d306fe) (w 0xfe4236825304b2 0x1a1c35c8a8b15ea 0x1e043c384c10f52 0x122c21a88010f06)) (q (w 0x22dc60b8c670a6a 0x1f2440188371156 0x1ee25f807b111a 0x9c4139830d0249) (w 0xfbc64b40a78166 0x20a46958d3d09d6 0x1ec30784b30c32 0x7540ec86a480f7))) (q (q (w 0xefc2c7854d089e 0x13542cd8363055a 0x1e5c46188950dfe 0x186424484b3014e) (w 0x24e44e388af0c1e 0x1dbc39c84c10e92 0x321c67b87750eee 0x1fcc46488a3193e)) (q (w 0x97403d88850f72 0x16bc02d407b81ae 0x143c27884ef146a 0x21fc44f8d4f05d2) (w 0xde41db885480b7 0x34aa059c05b09d6 0x2cc30740cf8c32 0x2ce03d85e3097e)))))) (q (q (q (q (q (w 0x35e4008af90f01 0x219c29a8123886a 0x223445588b7182e 0x352a059c07b0166) (w 0x2ce0598125993e 0x183c27584b31421 0x34e4059807b019e 0x352442f40b380f6)) (q (w 0x221446481299146 0x1f3a03dc07b0166 0x2ce12986db0d9a 0x4ae69689810ff9) (w 0x3140dec35d1795 0x355c43f41d18546 0x1dec1a68ab88457 0x1db469f42d992f2))) (q (q (w 0xa3c15b82bb0456 0x358455c8854861b 0x32543bd834d051e 0x1ec18680cf09d6) (w 0x2c1415d8818819f 0x33c44688ab18ce 0x327c37f40cf80f6 0x1ec067830d851e)) (q (w 0xd9430c8cb080f7 0x158428787c1105e 0x33e03d8ab31a0a 0x1ec30784b312e5) (w 0xd74067882086bb 0x288463e40cf80f6 0x183c259883486bb 0x2d521aec8c506ba)))) (q (q (q (w 0x99c470817702de 0xc9425080c50b4e 0x209c3f987b917d6 0x221412682ef0d8a) (w 0x1de4545835d10be 0x13043d4876f1272 0x327c4628d150eea 0x33c03d88c91146)) (q (w 0xc96326860a819f 0xadc15d876d1aad 0x15846a2435d851e 0x30a41ae8d3b0572) (w 0x2c1415d8c1886f3 0xde444688ab18ce 0x1ee03d80cf061a 0x21b2067c1291109))) (q (q (w 0x21aa094cc6b1aa6 0x34c4448430d8aca 0x20fc2bc887c86f3 0xede4fc88b286ff) (w 0xfbe129829912f9 0x227c43686d7133a 0x1416635886d0532 0x19761658403138d)) (q (w 0x227c42c86a5862e 0x2a0c4e58bc48d4f 0x143c2964705993e 0x20d62208a2e9043) (w 0x32f42e4833919c1 0x1dec2608939069a 0x13ac64a87750ede 0xc5c6844909819e))))) (q (q (q (q (w 0x242443f88a505d2 0x1a64083491f819e 0x21b45a688529317 0x27a61b1887c936b) (w 0x2164157899d0f25 0x10c23c9c86d113e 0x21f2218c5f90826 0x12cc4f649f98ae2)) (q (w 0x288618b8c1e9423 0x24f2517c9f91111 0x344c3c04a938966 0x2c1616588569573) (w 0x2d366478acb10ad 0x1ea4b5c96b1419 0x8fc1a0407b8c2a 0x2d8e04b834496ab))) (q (q (w 0x11e21ecc3d91675 0x180c5d844798832 0x2ec6249878e9677 0x11ca5ebc24d18dd) (w 0xb145e741a38346 0x20b6250882c88e7 0x2d7a5e7c4491891 0x124c4a74b5f8702)) (q (w 0x102e24a840a929f 0x2d3a5f7c2a317dd 0x2c2c6794b4f9616 0x1f6015807c983f) (w 0x2642025c2a30095 0x10dc26749919616 0x30fe2918c3e899f 0x1682164c5990591)))) (q (q (q (w 0xbe40e845a18b9a 0x2d3e0158b4e83a3 0x114203ec43700f9 0x2832063c0c709da) (w 0x93421a86830d82 0x222c45a88a905c6 0x1ec463853500f6 0x4ae310812a9893)) (q (w 0x31be3108c9d1455 0x1e4a095c6190255 0x1e9c615479398d6 0x22ac324825d0f26) (w 0x93450647938256 0x4ac30a8d369857 0x185444647938f26 0x1832095c12b0f26))) (q (q (w 0x6c3a9460d896e 0x7400d871e8f27 0x48c1db471f8032 0x31240958ab30a0e) (w 0x1e4a091c12b1852 0x1892095c019003a 0x264446447939396 0x1c4c06386151936)) (q (w 0x180439587810eea 0x10d41268af90d0e 0x1ee445788850916 0x141c09187f31146) (w 0xfc42f840c79892 0x1c1446441238bee 0x14d445788a3110a 0x35a063c0c70c2a))))))) (q (q (q (q (q (q (w 0x10d446385070a6a 0x312444588a9116a 0xd7430740c7818e 0x178c45584bf00b6) (w 0x31c42c86151566 0x219c275839880b7 0xd846628a2a81af 0xd765ff8c6f086a)) (q (w 0xd7445b803310f5 0x2a1a019c50717fe 0x25c40d389d10372 0x11c448d871902be) (w 0x10d4069860f0912 0x25ec4a082b718de 0x319c0d983f8834f 0x104420e81a7116e))) (q (q (w 0x25ec06981470c5e 0x2a8c28380d70066 0xce03d86150fda 0x25c436d8745072d) (w 0x69e38c80d7927e 0x6ce34a8a1907dd 0x141c2b08ab919b1 0x31c03d805b0066)) (q (w 0x1e0c3d4809286bb 0x25ec18b89c701a6 0x1fb4551856110c6 0xd74682803300f6) (w 0xce063805b0066 0x185444683650ff1 0x1e9403d85070bc6 0x30a4440887f1026)))) (q (q (q (w 0x34c0d3809280b7 0x32243f68aa312f6 0x122c60d8615111a 0x16c15b888110fe) (w 0x1ec063803310aa 0x16e05c87648067 0x34c4bd8d1110e5 0x1e0c3c087a90126)) (q (w 0x10d43f68aa31002 0x228c457888510be 0x1ec28380c70066 0x185409240338a6a) (w 0x94c57f40338066 0x25c457a82f0818f 0x15442364125927e 0x18fc32181250e32))) (q (q (w 0x20cc3e2856106ca 0x22d421a8b5f0ffe 0x22a446b88c702e6 0xce019888b1822) (w 0x4962cd86191161 0x12a0b9c9810ca5 0x69e26086910d8a 0x8d618c82350685)) (q (w 0x15aa178c4350e75 0x25cc44a435d8c9a 0x23dc4de877a872f 0x2b4c4aa88e119ca) (w 0x2e8c50f4399863a 0x180c30e80328823 0x10c022828a8067 0x3d606280f488e3))))) (q (q (q (q (w 0x21aa2fbc2911465 0x1c1643b86018ae2 0x1484291801b187d 0x12e250804a8e27) (w 0x69a308c2b90c21 0x2b2c44241a78942 0xdfa39dcc8710be 0x15ec4bd47458006)) (q (w 0x184441c457b9246 0x184630a864d0066 0x26c46128d3b019d 0x193430888390966) (w 0x33e30e80330c2a 0x21b2308cb4d10f9 0xabc43f49738532 0x1cea4c8cd2910b2))) (q (q (w 0x1e241a689910ac2 0x12cc49e8d4518fe 0x1ec28380331072 0x222239dc0cf0c3a) (w 0x2ea442449b19a42 0xfb412349bd990e 0x26f2123c3bb0772 0x1b3c1a689b10ac2)) (q (w 0x141c63f87830f12 0x1cec067861d00f6 0x21ec5078852819f 0x74612581d08773) (w 0x1cee25484a1111d 0x3e24d8c2f91401 0x32a432149bd818a 0x19243d34a199986)))) (q (q (q (w 0x237e46f854c943f 0x309a519cd5d141d 0x166c6534ab9968e 0x286257cc6290c4e) (w 0x28cc4294aff9272 0x166c4304b4789d6 0x2d362bc889c90c3 0x532519c4eb1465)) (q (w 0x17e62fc85ef044a 0x2ae24b6c2e112d9 0xa8c42c4ab989d6 0x242669c8909123e) (w 0xcc3248a1f14e9 0x187430c8909019e 0x32542758990819f 0x1e043c48971069a))) (q (q (w 0x33c30a8d390ff2 0x33e30e807b0a0e 0x212464f82ad0dfd 0x15ec23d860e8dff) (w 0x1ec2918521056e 0x148606780330c3a 0x109a484c5651191 0x24243fc87871516)) (q (w 0x1fe43c0897119ea 0x22ac094887e923f 0x1fe43c4834d123e 0x141c49e84890966) (w 0x1854019861d00f6 0x21ea067c521019e 0x247e4468851153e 0x1e1c545873b084d)))))) (q (q (q (q (q (w 0x1fe43c186cf123e 0x264637f828f0456 0x1e1c5458427123d 0x109e3fc87830d9e) (w 0x109c69489731995 0x1b3c4c8860f0912 0x247e37f87f90f06 0xa3c11584a1084d)) (q (w 0x247c259860f0dfe 0x109e52887f88457 0x185429080cf0455 0x187403d85070066) (w 0x90c0cc81ca8067 0x11c021848680f7 0x1fdc41588f88087 0x348c45140cf8f7a))) (q (q (w 0x1c7c2bc8cec8457 0x1bde37b8c788a43 0x21ba37fcc7510e5 0xc34439491f9a06) (w 0x8261048184861b 0x189a4c8c59b195d 0x2f6a50fc6431302 0x92c57e4a75886a)) (q (w 0xf361e683f695fb 0x16f25afcd251129 0x106c2ad45bd8aca 0x105c5914ba38ab2) (w 0x156c4068556882f 0x2c8e15c8332901b 0xec630783b10395 0x67a612c5c11149)))) (q (q (q (w 0x8b42ef419f97be 0x1562116c55b0aae 0x156a113c2270452 0x2f7e0228229808e) (w 0x224444c862d112d 0x162c66f86409853 0x312624588b6987f 0x225a187c067061d)) (q (w 0x229a637c8990b82 0x13944594c25984a 0x106420e855698eb 0x89411085588833) (w 0x27e04f8866844b 0x18fa63cc31d10f5 0x281400d4a7794ee 0x17de36785f698fb))) (q (q (w 0xec264dc38f0aad 0x2cbc42143b18576 0x306c5ed8868965f 0x1d9264ec88110fe) (w 0x15f441f4127824e 0x329e43e8889193f 0xcca658c5711111 0x32f60ce82b91022)) (q (w 0x9822eec5dd0335 0x328c4424cc385f2 0x26764ce8be09947 0x330c4d44cd984f6) (w 0x1dd43bd86c5069a 0x12d449e4cc393ea 0x3386594803099bf 0x2ca2676c835144d))))) (q (q (q (q (w 0xbe4018824b0522 0x2ca60ce8bd08063 0x2f4612582f919c1 0x155a670c3950aad) (w 0x166c46a4cf386ae 0x194c4434cf7919a 0x34162ba88949a07 0xd62685c8350db5)) (q (w 0xf7c2954d11870e 0x24541ec43df87ca 0xa6400a43d98696 0x24562ba8898802b) (w 0x22aa689c57510f9 0x2fb645488a517da 0x21fc282c5051155 0x2f8e1528be29a2b))) (q (q (w 0x346e43d8cc512f1 0x226a690c2e511ed 0xd8c44d4d238ae2 0x348e2b78d229a4b) (w 0x2456691891511a1 0x348e2b9856f109d 0x2162238c01908e1 0x32846104d29855e)) (q (w 0x1d1c2478b969a57 0x26364c68278891f 0x13ca5cbc5731095 0x349445444f38b52) (w 0x21a406888528b53 0xc744ce87ce9a4b 0x97464a499d8546 0x2f2c0d6877a9a5b)))) (q (q (q (w 0x6b617c831d141e 0x26063fc89811929 0xc5611983151721 0x34c6199819d1021) (w 0x23021b4c38706d1 0x22b2699c50d09b2 0x114269dc437086a 0xf42699cd3b1a66)) (q (w 0x2e9444043d1882e 0xbe40de4ba590de 0x23cc17b8a26837b 0x230426c88aa9a8b) (w 0x1e6c4544d478a1a 0x352e26f852c8f37 0x3536011815f05a1 0x2aa420e81c117e1))) (q (q (w 0x2c407187270a4a 0x38e391892b152e 0x1c9e06f84971459 0xdc26a7c64912c1) (w 0x3a4230802109fa 0x100c1574d51967e 0x35561518b1c9aa7 0x355e42982cb10d1)) (q (w 0x1b3c1a68d5997f2 0x19026adc7830f12 0x356c6aec68118e2 0x185c6adc9f518ba) (w 0xae41478d4f0c26 0x34c258893d0c1e 0x35664fa8d589ac3 0x1e0c36289f51aa9))))))))) (q (q (q (q (q (q (q (q (w 0x26ec6958a6518fe 0x299663f8789069a 0x2a2c23084d70a59 0x29943c380b901de) (w 0x184c30b8d5b0ff2 0x353c6b089190a0e 0x24f430782b9051e 0x2cb415f40ef8962)) (q (w 0x7c0c24a6585c6 0x2cb60338069019a 0x6ec5968add06e1 0x11fc0a38d5095bb) (w 0xd346ac4b2d8906 0x292c6ab4d518d9e 0x1e0c3c486cf069a 0x185c30989f5196e))) (q (q (w 0x22c12481c7030e 0x33405085070a4a 0xe4c1b8806700d2 0x185456e8b2d06a6) (w 0x24f46a7879513ee 0x3bc071804f051e 0x286258860f0572 0x1b3c3fc8b2717f1)) (q (w 0x38e37089390dca 0x2864b086330141 0x27d44d482f904c5 0x3bc6338c5e81df) (w 0x2b763fc87830d8a 0x1b144298b1d10d1 0x27d456e86e501c6 0xbe44aa887a95bb)))) (q (q (q (w 0x2c9e30d8cae963b 0x1b8449c8b1d04c5 0x2cb605c86e50d8a 0x2b5c27781af11f1) (w 0xbfc190831f0952 0x203c43d886b0772 0x92c32187db0f42 0x24e43718971165a)) (q (w 0xee63738a8b0dc2 0xee4596c95510a5 0x14c21dcc6e11272 0x1a4454580f90746) (w 0x12a44aa87830f0e 0x3ca5fcc85710a6 0x19f407081af0f9a 0xc8418f86bb0d12))) (q (q (w 0x21ac2548adf0106 0x92c12881770fb6 0x3865b1826304d2 0x292c36787831639) (w 0x59c11881c7030e 0x92c18e82650686 0x11a407082f910f6 0x19342f1804f0356)) (q (w 0x258405c83b917f2 0x284258860f051e 0x13c447a8bee81c3 0x283c3d0880f0b5a) (w 0x2fe417f895511ce 0x12c4307828f0356 0x183c14783b90172 0x1b0449c80a10962))))) (q (q (q (q (w 0x1a2607086c50eea 0x219c18e8b1d067d 0x1b0449c868910f6 0xa3c05083b901c2) (w 0xdc2070c4b10c1e 0x2f94066835300ce 0x141c5e089190162 0x11fa070c4b101c2)) (q (w 0xd4c57180e9028e 0x118c1f983710042 0x38625880e108c2 0x219c44680e30595) (w 0x135c4c043b990f6 0x12c456e80b908c2 0x1dd46a8877a8d13 0x35644ae80ee8f9b))) (q (q (w 0x23d6285887081df 0x2dfc05c80ef01c6 0x1f3464a84d713ee 0x1a24283891901a6) (w 0x17dc3c140ef93ea 0x29922fbc955063a 0x33bc44646898496 0x8944fd47cd90a2)) (q (w 0x27ee69d8ab092bb 0x211a532c31d10e1 0xd8c44e4ab19662 0x2b8e3ea88ac95bb) (w 0x2c76460859b1175 0x2f065728c5304fd 0x22325f7c9e110f5 0xc5c6384bf99a06)))) (q (q (q (w 0x27ec69d889e98bf 0x1ebe3d7887a93f7 0x1412638c51711c9 0x185462a829d0eda) (w 0x247c5d089fb1836 0x1db63ec82d88a0b 0x16d645b85b51102 0x25c464e8bdb1a35)) (q (w 0x271c3c187810f52 0x317c2da8d150a1e 0x136415945b58a0a 0x2e860d9887108e6) (w 0x1e0c2ea86cf1319 0x94c06389551672 0x2e84436498d90de 0x2ffc573898d0366))) (q (q (w 0x220c26c8716931b 0x2ce6440887f10d2 0x2b9c5ff8c5f131a 0x185451e828f131b) (w 0x271a282c5050b6a 0x262457a8bcd1812 0x1e84407886d10f6 0x1cb426087170fb6)) (q (w 0x1ca449c872b12e2 0x21ba2dacbff0a5a 0x1ca449c85b512aa 0x2b9c2dacbff0a5a) (w 0x187430b8d4713f6 0x285445245058a0a 0x4a627581288e2f 0x2b4c17289951461)))))) (q (q (q (q (q (w 0x200c3e488370f9a 0x21ec4558851062a 0x317c37287830252 0x24842bc8cd6862b) (w 0x21ec1568ae5030e 0x2be2518c50510a2 0x1b8c17489710c32 0xc543678a310252)) (q (w 0xc5630e8c5f1912 0x28c64b982d910fd 0xe645a8843b15e9 0xcfc0ff823305fa) (w 0xd3456989951722 0x12843b7877b1272 0x204c41f87d90312 0x1ff43d288690fbe))) (q (q (w 0x130462f8a310eda 0x24845a641898d9e 0x223414c8a9d030e 0x1b3c0c4885110f6) (w 0x24141768cf48313 0xab44aa84a10a0e 0x214443d88ab111a 0x318441b87c91006)) (q (w 0x18640c487750f06 0x626282861d062a 0x142c18ac2b30351 0x22ac46084a10edb) (w 0x179c4234a9d90f6 0x14442898a270fde 0xd0c1f184210a16 0x1894296853319fe)))) (q (q (q (w 0x2a2c1a683a509ea 0x1e1c3c484c112e2 0x2cc21d2c7830f02 0xe621f1c41f14ba) (w 0x2f341a185ad0426 0x1ccc4b8834d0c4a 0x211c1f185330e56 0x19043f787b51046)) (q (w 0x12841d281a9132a 0xe3439d43a5863a 0x2a2c452852d0d8e 0x6a427387870b36) (w 0x1341d288a10a16 0x189430d8bee874b 0x1284296872b12e2 0xe9443688f510d2))) (q (q (w 0x2a743ec8d4705b2 0x62628281891a8e 0x113c0d4836310d5 0x1cb439484c11272) (w 0x2ac421b850b0a5a 0x21b43b688a0874b 0x12cc2448615074a 0xe962828189180a)) (q (w 0x2ff21f1c4d91561 0x30fc4938547078a 0x136c29b812d0f0a 0x229409588eb04a6) (w 0x21b4421887f1142 0xf8c3d6881b0fce 0x4544ae82050b7e 0x317c2ca82c307e2))))) (q (q (q (q (w 0x21fc3cf88a0822b 0xb841f1812b90da 0x12cc4eb81150c76 0x192430b8613051e) (w 0x62430a8a3d180a 0x2ad208ac4d70a0a 0x1f5402483e3930e 0x122439788ad108e)) (q (w 0x1194611803487e3 0x16e416185b70196 0x1192282c6490c76 0x18dc00985f907da) (w 0x12d4282830904d6 0x9ae51e8c050c92 0x287a282c35317b1 0xa641f84547863a))) (q (q (w 0x32421f8c87114ca 0x287c3c4859b069a 0x8c16845b98c86 0x17e657383f08bcf) (w 0xa6402480df07c5 0x305c45b889d063a 0x1f3a1f1c85110f6 0x1b3c3d48637958a)) (q (w 0x25d4287879f8f06 0x12c4244837912bb 0x18744344ab5896a 0x20f4438850f1866) (w 0x13742588ab510de 0x122425884b507c6 0x2ad626b811504d6 0x2b16648861d1175)))) (q (q (q (w 0x2d630e85230169 0xd544eb8c7d1562 0x32406584670e46 0x13744cf89f70f2a) (w 0x2ac626b8115156a 0x22b4572c49712b9 0x1ebc3294af990e2 0x25c41a68bc1158a)) (q (w 0x1e0c3c087890d9e 0x175430e8c5f1aba 0xfb40a685f30b7e 0x117c048837100d2) (w 0x8c50282d1030e 0xfb6307828f04d6 0xfb4064850517bd 0xfb657c846108be))) (q (q (w 0x14162ab85e90775 0x16e431184971749 0x543d74ac58a52 0x143c3c185b90d22) (w 0x166c5d24015938e 0x2b1400a4b319162 0x16e200acc5f1662 0x28e2562c88105d2)) (q (w 0x16e43c187af0f52 0x141c56284970ff2 0xdd400a80fb09aa 0xf4430e8c5f0a0a) (w 0x2e41b5836f0c32 0x1824135846108be 0x2ac41f6860f00ba 0x135c08a8ab509ba))))))) (q (q (q (q (q (q (w 0x5626e8ab115f2 0x3dc36781b104fd 0x1b8434687830686 0x261c24b80df138e) (w 0x6c618e8c17116e 0x1a341f6c9390351 0x12405a80f91182 0xd544eb881d0952)) (q (w 0x119c3918a05113a 0x1e5405c80c90196 0x21ec0d8899f13ee 0x183c147801510a2) (w 0x135c08a826b156a 0x25d452883ee802b 0x2d8409288ac816b 0xa6405a88b709ba))) (q (q (w 0x4563cf8974816b 0x28f405a895d1101 0x5449e84890576 0x49660b8114816b) (w 0x22dc26e861d1159 0x2d449e848912ba 0x2d600a82bb147a 0x21a451a861917dd)) (q (w 0x143c26e88710c3a 0x28f405a886f10f6 0x21ea05ac0150576 0xb9466d41b1998a) (w 0x1b943c18b8f0c82 0x1c8455b834284d7 0x1e0c3c486cf069a 0x1c8630c88ce8b73)))) (q (q (q (w 0x61c13c86cf04d6 0x190456985bf0ab2 0xa6427484ed0b72 0x20dc3e488031156) (w 0x94c62f84b3009e 0x6c46a3861d1912 0x28f449e80b50962 0x4a20d8c0150576)) (q (w 0x18643fe877b069a 0x6c46a3861d1912 0x24f451e80b50962 0x1f9205ac0150576) (w 0x25ec0d08d350042 0xadc3f68aa31282 0x1d9405881268253 0x6840a289408163))) (q (q (w 0x6c615b80b118fa 0x841e8806900c1 0x6c414581a1024e 0x34c426a8619082e) (w 0x28f46a3861d014e 0x18626b80b5056e 0x11ec29181a30515 0x259469880610252)) (q (w 0xadc51e8d470c3a 0x32f405a4061816a 0x68464d8044814f 0x3ac2bd828b0bae) (w 0x29c3b589650962 0x4a605a82b700c2 0x68e45b84dd1159 0x211c0d8c2ad01e5))))) (q (q (q (q (w 0x13740d8885084d7 0x2b0c23a41b184d6 0x1a3449c878d0c7e 0x34c3b280b90362) (w 0xadc4a0897b0342 0x9ba0d8c9650912 0x164c04d81e10402 0x1b1c2ea832906ae)) (q (w 0x1143b280cb0c3e 0x6c4408832f0342 0x12c451e8ae70346 0x29c3b5812912ca) (w 0x26e05a82b700c2 0x4fe09f814112f5 0x5064288a4f1139 0x19fc1a68c911222))) (q (q (w 0x1e0c3c087890d22 0xd5c02241b198b2 0x1162ac85570342 0x6c625884890361) (w 0x16fc0d8873716e9 0x186409f83bf008a 0x4a4046809b0c3a 0x263c25880a70ed6)) (q (w 0x259415b8a3d00c2 0x6c2022c4d7016a 0xefc68780b90c3a 0x17542df898f06aa) (w 0x3382030c60f147a 0x263c0308cf3082e 0x343a030c60f0962 0x22c0d2813f08b2)))) (q (q (q (w 0x135204dc76b0962 0x343c22c861d0222 0xe3c04d85270ed6 0x8c2ab855906a6) (w 0x116426a409b8962 0x234139861d006e 0x34bc23c839504de 0x263c04d85590aae)) (q (w 0x17a01bc76b0962 0xf8c1378c5f05c2 0xb440d08d4d0c3a 0x12c43b5848917be) (w 0x2854648405f931e 0x1a444b8834d0282 0x19043c187810f12 0x116430e813f18be))) (q (q (w 0x263c24487650172 0x21ea04dc76b0962 0x26c00e40a7824a 0x17642ea805f0046) (w 0x18401b85bf0bae 0xde3078a3d008a 0x14b202fc2b30ff1 0xacc51d40618e5a)) (q (w 0x1843d4846d06ea 0x6a2030cae7087a 0xc54437409b9382 0x2b9c24483f100c2) (w 0x28b405c826a80c3 0x25ec0d080d30eca 0x24e432183111282 0x1cb439486910f52)))))) (q (q (q (q (q (w 0x18457384890a5a 0x11430784b1006e 0x263c25883790c06 0x255201bccbd0c1e) (w 0x21bc29680619382 0x271c50a8b268223 0x1ca44b889390ff2 0x44429680450e56)) (q (w 0x183c24484b1006e 0xb841384125808a 0x44409280a68253 0x12c42448a3d008a) (w 0x2202088c0370c1e 0xa64092c2d90c3a 0x2b9c60b850f10de 0x12c451e80450222))) (q (q (w 0x1d7201bc0370c1e 0x9cc13889470742 0x239405c80d306ea 0x13043d4866707f2) (w 0x21ec455852d0e5a 0x57c058411188d2 0x9bc199894112f6 0x18a44e382e10622)) (q (w 0x1ca449c872b12e2 0xa1a09fc037008a 0x14b20afc1a11022 0xdc08a8111027e) (w 0x11451e860f0912 0x44448f85b48223 0x122401b811508d2 0x4460228a3d0c1e)))) (q (q (q (w 0x456446861d1181 0x24e42278801086e 0x14b439687290982 0x122445b84b315ba) (w 0xccc0af8182827f 0x9c41398a65060a 0x49a0afc3110c3a 0xccc4a087c71412)) (q (w 0xc440af87f912f6 0x115421b80b90c86 0x2dbc67a4127889e 0x25b4138415f86c6) (w 0x14b405c872b034b 0xd8c4498c010363 0x1e020afc15f0c3a 0x115409380b9034a))) (q (q (w 0x4fc24484b302be 0x183c51e80370222 0x28ac4404127808a 0x18740d88d3282bf) (w 0x4fc244812702be 0x183c51e80370222 0x183c2448a69008a 0x186c43f4111808a)) (q (w 0x1cac4b889790e2e 0x11408888ab0a5a 0x28f401b860f0912 0x49e2858b1c8223) (w 0x153209fc50b1181 0xd8c29b80b9147e 0x228444988bb0c72 0x1dd439c84c10a16))))) (q (q (q (q (w 0x186c093813f0c4a 0x11430e8ae70966 0x44401b8a3d0c1e 0x21bc65e8844824f) (w 0x220416c8299055a 0x44460b8045024e 0x57e088850f147a 0xd040d2c19d1531)) (q (w 0x1dec156834d1086 0x25e418b82e905b2 0x6c6455887f1462 0x16fc3b281a10ab1) (w 0x210431c86810172 0x2a1c2a64201940e 0x113c34085fb0b7e 0x21ac0e6836302ce))) (q (q (w 0x107c1188201074a 0x2e7c4c985330682 0x12cc02781b10912 0xba418b81270c1e) (w 0x24e43ba84c10e72 0xd343bc8a8b0ede 0xdc02289790ef6 0x8060af81cd947a)) (q (w 0xab44348a07107d 0xd0419f82310532 0x4a4314877b069a 0x282405841298c7a) (w 0xc444bd83331282 0x2e40948d5d0c82 0x6c4100887d0c72 0x183c08884b3009e)))) (q (q (q (w 0x1dbc49c87750982 0x49c0af861918c2 0x4a651e8037008a 0x23dc1e482e50d45) (w 0x1b645458533084a 0x10e45a981d905ba 0x1f32100c6eb0bfe 0x9c443d82e11a62)) (q (w 0x350438a8253069a 0x30c0838201089e 0x12fc24480b9017a 0x319c40187c9106e) (w 0x153205ec69b111a 0x30e11f81f503e2 0xd040f8c2e71a41 0xd340a081ab0186))) (q (q (w 0x1c4438a89010d2e 0x2f449a8455084a 0x173419588e10d76 0x20dc28885130912) (w 0x319c44e88030f92 0x34c443d40c3911a 0x24e434b88eb0282 0x2e422a870b0e2a)) (q (w 0x223424482e104e2 0xd040d2887a8283 0x1c5449c834d11d6 0x75c16a41a58e16) (w 0x17fc3c088e10d72 0x18e42278681017a 0x319c40188370912 0xd343e640bd911a)))))))) (q (q (q (q (q (q (q (w 0x50405e8715034a 0x233c633888d0186 0x4a444e8add1982 0x6c42f185130a22) (w 0x183c08884b3009e 0x11451e8037024e 0x220a01bc15f0c32 0x2b9c09f850b039a)) (q (w 0x28f40888127006e 0x1dbc49c87f8806f 0x30e16c887c817b 0x17c28582d91105) (w 0x28aa061c0c30952 0x11406141118a16 0x30e01b82b7051e 0x1dec1a68c5f0dad))) (q (q (w 0x11430c8c60824f 0x84c21283988253 0x7fc29981af0c82 0x21a441f84a91722) (w 0x21f440987df0f4a 0x49c49c8a8b069a 0x4a43b787790ef6 0xa3c0228c5f0186)) (q (w 0x30e01b82bb056e 0x49e45884971a19 0x2a2c50a8a9b112d 0x6a43c0878712e2) (w 0x2b3448c41298a16 0x1dd42838ae70d22 0x12a402486251522 0x4a44498847163a)))) (q (q (q (w 0x12a425c41298c42 0x4a447a886b13c2 0x30c30e828f0c36 0xadc15d86210312) (w 0x3132061c045006e 0x1c8c216814714de 0x297454b838d1256 0x18840c480c300ba)) (q (w 0x4a601b82bb056e 0x5063fc861b1965 0x9d405c861b024d 0x156428283871a5e) (w 0x57e0328502824f 0x118c230803507e6 0xd600f80c90c3a 0x49a0d2c7511161))) (q (q (w 0x17415b828f006a 0xd625a8609006e 0x61c01a8c5f1781 0x2a2c0d285d50ab2) (w 0x1e0c3c386910d9e 0x18a450a82e10282 0x30c147804514f6 0x4a415d86210312)) (q (w 0x50201ac037056e 0x1ca44b88939142a 0x21bc24b852d0e56 0xadc0228129006a) (w 0x4944564035806e 0x141c285850f152e 0x6240618035051e 0xdc15d82b7008a))))) (q (q (q (q (w 0x10141e540358c42 0x3405184cf175a 0x4965b480f88187 0x95413f818b02f1) (w 0x289c5e183190496 0x1b3c3c189c6824f 0x22f2094c8811782 0x5e644981418ae2)) (q (w 0xdc02282b70749 0x1f603e863e8317 0x10dc26c850b1061 0x184430e8893034b) (w 0x51c24141b190ae 0x20320e6c419101a 0x29a0fac47d028e 0x452053c8b7092e))) (q (q (w 0x1a4449c89050352 0x12a402480f90d1a 0x2d40538723113a 0x20dc40187c9057a) (w 0x21ec428828f0172 0x2d406482bc816b 0x219c12583b8816b 0x6bc557411590f6)) (q (w 0x7cc107823f0952 0x24ac56f8343113a 0x34c3678a8b069a 0x17dc3c187870f12) (w 0x1874460813f0352 0x2074096831d022a 0x178c41b880313ae 0x92c31881ab051e)))) (q (q (q (w 0x21ec05a82bb10ce 0x34c28385f683ff 0x29c070892b152e 0x80643d82bb10ce) (w 0x141c20f80610a5d 0xfcc1b88a9714ba 0x7fc026899f08c6 0x183c26b887b0402)) (q (w 0x27da030c0a70962 0x1c8446041ff87e6 0x1b3c3c181a90d42 0x27e43d831d013e) (w 0x41426d83c10999 0xbdc34e85010cea 0x2a43bf80db05ea 0x1b6c2fb8a010daa))) (q (q (w 0x230409f81a912b2 0xc7441b88030f92 0x64430e824b0522 0x454162809f031e) (w 0x21ec4338291014e 0x804307409f8a6a 0x27e49e809f1192 0x1182054c64d12c1)) (q (w 0x2a43078061016a 0x186053809f1832 0x2e0a04fcd471539 0x27c01988510312) (w 0x187469c893d00c2 0xda030c061013e 0x10c3aa40b58576 0x6c00e82288087)))))) (q (q (q (q (q (w 0x36e2de80190866 0xdcc49284970ea9 0x10431780db0e3e 0x6c00e8019008e) (w 0x92c0de41158912 0x11c20c4c31d0522 0x1d4a0c7c01d0036 0x6c00e801909b2)) (q (w 0x145c5e98033104a 0x643a98033104a 0x11c0cf801b003a 0x18bc21989230d66) (w 0x64600d801d0032 0x6443aa895f0a41 0x20720c7c18f0572 0x1d4c0c786491466))) (q (q (w 0x1acc00e801b0032 0x63e31784331246 0xc444e3840317c1 0x12c42334191851a) (w 0xa3430b8334833f 0x1acc15181910e62 0x1d5431784331246 0x6c00e818f033e)) (q (w 0x12cc1b9418f8032 0x6f6125899c8323 0xeec3aa841f14f1 0x1c9408a84b5033e) (w 0x10406d871f031e 0x6c00e8019008e 0x63c53e8724833f 0x7400c819f0ea6)))) (q (q (q (w 0x1040c8418f8036 0x6c00e8019008e 0x1d52020c0db0e3e 0x1060cf8041031e) (w 0x6a43c187a90e4d 0x1045ef840e808f 0x10600e80190036 0x36e51685171529)) (q (w 0x63e26c84371285 0x64283850f0085 0x290a021c01d0036 0x6460208589022a) (w 0x1d3c0c8896318f5 0x18bc00e801b0032 0x6464ee80410b12 0x255432181930e9d))) (q (q (w 0x6c00c862f0866 0x7f40e34019803a 0x24e402180188037 0x162408a81910ebe) (w 0xa945e540198082 0x162400c868a803b 0x13cc47b40198082 0x45625485328087)) (q (w 0x198a0c8c5a5157d 0x91a0c9cb33125a 0xe3454b819f9552 0xadc4c742018962) (w 0x231435488948453 0x228c53e8872848f 0xadc138426b915e 0x9fe4c3872884f3))))) (q (q (q (q (w 0x224a17ac92d08a1 0x1d6c42343058ae2 0xc662b088b8862b 0xca642582b910e9) (w 0x35721aac49b0c09 0xdce3d78c5f0f46 0xde631f821d0c85 0xec01e80810fb5)) (q (w 0xe665b887828103 0xee628b88fb1805 0xf0660189291459 0x152a1e4c02117c9) (w 0x24e447787f108d6 0xdbc065806a87a3 0x21ba1f1c45f08c2 0x1fc21f8c88104a6))) (q (q (w 0x126c54243f39292 0x142426e8a6c880b 0x22cc43188d3092e 0xfbc439440f917a) (w 0xa644c64425910a 0xd3429a8d5704d6 0x1fe43c187890d0e 0x27ec5738a1304ba)) (q (w 0x27d41e886828867 0x621e8c85310aa 0x2eca21cc5d90bae 0x7845d94467833a) (w 0x17cc1f4861b0b26 0x7862ea80690b66 0x621f4c97113a1 0x2160428089010e)))) (q (q (q (w 0x12f2043c43d0771 0x2262438481071a 0x177a1dcc4d910e1 0x226a235c5591746) (w 0xe3465c88a90946 0x1064406447191ae 0x235c0e6847e88f3 0x31a20e6c48908e2)) (q (w 0x129445344718956 0x177c20d847e88f7 0x226a20dc8fd1992 0x11f659d88b50932) (w 0x126624181f508fd 0xed2252c49b1165 0x5921dac38706d6 0x164a00dc17b0036))) (q (q (w 0x2afa0b2c619079e 0x30020bdc4dd174e 0x12f659083cf9396 0xc12267c50b14e5) (w 0x10a408a44e994b6 0x13b6418885c822b 0x2262282c4371061 0x64c44a45218cc6)) (q (w 0xc445914193918a 0x18fc3218b590a4f 0x1ca449c895510a6 0x185c1ae457b94b2) (w 0xaec274457b8af6 0x15ec285885d117a 0xec42ae44e98c3a 0x60419a8657045e))))))) (q (q (q (q (q (w 0x2f540ce891b028a 0x2b9a1d8c037128e 0x23c19a457b8c2a 0xbe450e4589811a) (w 0x16d657e89548b67 0x16e63b789390c8d 0x2a422deca570c81 0x216c42c851709c6)) (q (w 0xf022ecc85d10a6 0x22cc2efc0df0922 0x49c2a6461f90ee 0x95c47b86d111c2) (w 0x13cc67385fd04aa 0x23fc01289f309ea 0x1ce436787a912e2 0x169424887830f02))) (q (q (w 0x13d402140258532 0x10e37287750476 0xa32093c2b90649 0x34c209dc13d0276) (w 0x1cdc26a413d856a 0x14240d9423b88be 0x95e159880084ab 0x216a0cfc19f08fd)) (q (w 0x100c5c843258a1e 0x2002201c3170dd2 0x351413444f38a2e 0x212a00bc0170f56) (w 0x7c447045fd8b36 0xbb420e84988c5f 0x214a318c4b3071a 0x217442a885b04aa)))) (q (q (q (w 0x21b429e83608c8f 0x355a1b0c87f113e 0x6a445d453d9782 0x19ec41f468390ea) (w 0x191a33dc5791076 0x21a2219c9fb0866 0x2292323c9f5136a 0x1a2e5ad8537141a)) (q (w 0x221a05bc0b70109 0x1a5e5ad85370e0e 0x184633d8611111d 0x19ee0018ae71435) (w 0x12cc24487a70865 0x185c30a867b0c12 0x10ce32486090966 0x27ec59c8ba11771))) (q (q (w 0xadc2b5818b185a 0x18542598ae70866 0x1824244860b0c2e 0x14dc2da44338c92) (w 0x16d644188870a16 0x19ee34386e50595 0x14dc36089390d05 0x16d4171867b0d16)) (q (w 0x142c06345b593ea 0x16d442e885516b6 0x217421b88588b6b 0x21fc171812a8cf7) (w 0x10dc56588828257 0x191c2da867b0256 0x182c14787a718be 0x1d6c4d782ca8257))))) (q (q (q (q (w 0x185409586108597 0x192421986130c2e 0x15ac0c589ea8257 0x4ae32484330256) (w 0x4ac25a86170e89 0x14b2219c6490c12 0x1e1c4398a8b002a 0x21ac4348473129e)) (q (w 0x11e21e8c5f008e 0x2ee44aa80150565 0xadc2fc804710de 0x182c30b86030866) (w 0x12c457384b50912 0x185432486090256 0x21bc6a98954802b 0x11e62f888110b6))) (q (q (w 0x1f54219c5370f75 0x1b3c1a68d591a3e 0x1fe44fa87830f12 0x16d6573804718be) (w 0x16d443a843310e1 0x15ac4fa8c5f008e 0x12c457380150f4e 0x182c304828f0256)) (q (w 0x192430a86170c26 0x22e421b88a2802b 0x10ce28588a08257 0x198a2dac3c51769) (w 0x2f1c42f45f989b2 0x6c444746119172 0xa8c156883a8363 0x192617c88588c8f)))) (w 0xf3e28683cf141d 0x6b20c9c5650325 0xd6c24b0542 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,188421),(1,12080971835),(8,17613853160288775911932482322849480708),(9,139101912670389),(10,16980582641),(11,419240505051333842832675678643351265001476),(12,13825851550),(13,779215655409049736),(14,1891580571093024821),(18,4270762865479185021407868082069757095946797060),(19,4612100382032457539620),(23,11953868503918762827842),(24,4612172457768370216980),(25,136904634491092),(26,1121528813870030973),(27,1121528813870055605),(32,136903023509662),(33,8519585092187681096911793265180676),(34,1121528813870030941),(35,7896044233146017497174),(37,56498437496288963642952000014515224580),(38,1376393),(39,1638537),(45,828761848514101269),(46,136901614280841),(47,837769592558026840),(48,1135044009792028796),(49,210014103625815),(53,13691617436),(61,8892159406476499427464),(62,69293757393517870850405782687915835398),(63,210564866211925),(64,1396215943801511943),(65,96725281694003296756662312),(66,13020446866),(67,409875950441381950),(68,9150625514134081011862),(72,130305551278274),(73,188022327517206),(77,23690174519),(78,1319068),(79,1135026967093362812),(80,1139547609352544425),(83,138552827887740),(84,1135044011402911957),(87,129660319644891343849947155),(88,7822248249101363986583),(89,441400597741527095),(90,1121528813870031017),(91,873787398487720084),(94,209469448831070),(97,57495804322383866304505198210952896531),(99,441404446032224311),(102,98966516703378),(103,579387977797812130688010534940),(104,1711436585125765173),(107,8458220421365709051710911130804306),(109,495445992696111126),(112,75263565330339045240635561),(113,6511270041899372280495275843706930),(116,100066162565266),(117,117658348609682),(119,5111783779247407021242923827044408),(122,1785062511855016367125278052499464),(132,8191345281055142961309),(136,68725651497019),(138,193521630543945),(145,9445818464105196486832),(146,693321685749619748065616789512),(147,1135044011402649769),(148,64684393817433147292704806),(149,1035947775290556499),(151,25636429903),(154,115465033769530252841336863),(155,14094708618988599263263),(156,51681073487925),(157,100616455331999),(158,127005875413161),(159,138553095848031),(160,131956025802825),(164,1720507014487654462),(166,97318457409704),(168,176480005750844),(174,127243058301481241373081635),(175,1135028616763637933),(176,563016481123246136),(178,8781713157804114108586),(184,16644964520),(185,210564866203708),(188,131956026703962),(189,4612172458870298001482),(190,846777897163497635),(193,94569275629730),(194,98967590576290),(196,68723168157716),(197,9187564043225374564520),(199,3357690258173347643428),(200,208915598811227),(201,594280739470731391561561186377),(205,130857387286697),(207,8855410051111087292552),(209,1135026967226851414),(210,6107602997),(211,1042371205408526861720757518340),(212,25636331575),(214,563000534647611433),(215,193519952715849),(216,116561655791688),(217,3468384250458863525943),(218,3468384250458058244118),(222,68725315657781),(226,210014305083454),(230,136354945728601),(232,562996686826692661),(238,6369414459848786694579663816376346),(240,1085496718316380336),(245,1342130966160039973),(246,210014305083486),(247,114859537981652103437107245),(248,14499483149046451929092),(250,1040454123899175063),(253,131955623100457),(255,9187446939738988650644),(256,75264487748615772428640392),(258,9445818464105330491560),(260,130304208838818),(262,1342104578082299938),(263,11437233557518980358191),(264,1585335794418778192),(266,846820508001493831601179213879),(268,1720437187243892823),(269,14094708618988599263279),(271,128452426897000134244384806),(274,15503597743),(275,15503581355),(276,1121513418693992629),(277,1053968770869878868),(278,1080992568933204166),(282,1441214006924075055),(284,2271830445472209030954462866440196),(285,579423041886100380084134854810),(287,11216124826914795126824),(291,106394327599180620262785112),(292,131953275027628),(298,3357703786016606216247),(299,51683221241915),(309,1035945576267956326),(310,12544200349672563974212),(316,1121499673590669460),(318,1387177408398270500),(319,23690199102),(320,1396148323769171990),(330,1612347497383510054),(335,11216124833512066236456),(340,230905831194677),(343,175926021677109),(345,210562785706072),(351,175925820317749),(353,139104396091548),(356,948299853193923863182257569851),(357,3959857193),(359,25637544030),(360,1040449175090118822),(361,25703178293),(364,68725651234872),(365,846777347407716521),(373,1040451375120163017),(374,1121523315708190921),(376,28413151358217949832331284),(378,13023815695588878073876),(383,208915598319661),(384,11363757330148387749917),(386,119860190126170),(389,12617996333166656790595),(390,126457260458038),(391,138552223965364),(394,11364176226488867577909),(396,126458467852378),(402,117659824545844),(403,933444572722413705096765423620),(404,9187532492732100952104),(405,14352066847730554765318),(408,12819316918),(409,1040435979876753577),(411,68727597621333),(412,186925366026293),(413,25636487255),(420,2292105426830165765949484571869188),(421,1459212463790161989),(422,3547457),(426,206716306907192),(430,1135044011402633385),(432,38884584360820045912224699619167862866),(434,948299853156998838841457639428),(435,12027736546106405347394),(436,1040444227354910856),(440,112163609419970),(441,76169189644232667039186992),(443,37782326334113491792052244),(444,25636356143),(447,109963646402618),(449,1261056277732368406),(458,963883583378350274),(459,131956832010312),(460,210563389603890),(463,193521362075725),(464,127006882062499),(466,75264524642102268499656796),(472,5050891983687900649713544507859113),(474,8523368656685273522371),(475,131956832125014),(476,981884780566716470),(478,8855410045063773323400),(480,409875950441316374),(484,972894630655320244),(486,71334740911058234872725699),(487,539805934808961269579972517908),(488,1022594694215761731968412614708),(492,3320792278522405650501),(495,1585318751787130949),(496,193520355442765),(497,8117540287063193460908),(500,229256563884091),(501,767592345487607844760214749240),(502,27716706359),(503,170430141259831),(504,963872587053187123),(505,4464535452585155821623),(506,139103053717676),(508,12618707971185402937366),(510,12988048107348435812431),(511,25636249679),(512,1711436585461309493),(513,50031738880041),(514,12618117933655399260215),(516,1116992771199557683),(517,7748727318113728172128992693387330),(519,9298239996921313132656),(520,3615976216347537743922),(521,1153054011597381808),(522,119858042642522),(523,15503843531),(524,15503974607),(525,72544367774506058138288291),(528,175929175769133),(530,11438017255881013248087),(531,170986541858910),(533,12396716465226540220488),(536,9445818463005550641328),(537,119860995285076),(540,132507192058014),(543,37782289566742077260628021),(547,117571356758811707972272146),(549,563009332888379462),(555,11363464597822077575204),(563,1085496718316200105),(565,1080992568932941990),(568,16644735065),(569,210018935431227),(572,127008559906974),(573,1080980466922553433),(574,136353804779609),(583,1080981572541161561),(588,1040450275608477894),(594,1080981566434181209),(604,563009333358198872),(606,4612172457220829257748),(608,3449173),(615,563010433809350747),(626,117659019386966),(627,68726725238839),(628,616566683046238472390578970676),(630,65893098420252774008266834),(633,210012828524603),(634,208915598581789),(635,121510733455532),(637,1085494517682479270),(640,14610172612439680614406),(642,423388948615307317),(646,119860995530845),(650,12618036867212637823055),(652,210013633863759),(656,102767550005180364734816341),(659,1121523313090568255),(669,1751954682080706564),(670,6491138660677285829365731057664038),(675,563009333357936695),(677,1396148323836420118),(687,1071983719337189542),(693,140754199945385),(701,16980295775),(708,13893099706),(720,7707625167949095442413687710728196),(723,1720568577876754511),(724,1117009269243183173),(725,1711436585461309485),(728,9150409311109021220904),(729,11363757346091507818532),(730,17780270328602092265278209970992627716),(732,209464347836478),(733,1085498367918350385),(734,563010433809104955),(748,539806542482014423866332250164),(749,1076489519061254295),(750,129208119845033),(751,409875400551284791),(755,1040449175089889443),(762,72846488458864483460726960),(763,51680737927190),(764,186923084324937),(766,1053934680170930216),(768,109963377516598),(774,9445854479708478570680),(776,102767181151401067902836818),(783,72543445203058009110650942),(790,210014305083479),(791,1582216134409097342975539515801604),(792,1121527714358681801),(794,1080973873812135988),(795,12618969113984770957367),(796,1531274456545697812),(803,12080971833),(804,954862085438341181),(808,36573252940546272940818452),(809,208915598762044),(810,14499438098204019703812),(811,131954214576300),(812,14647012050793696116740),(813,30830375736082308503060484),(814,47832917041205),(815,14794631044877875544068),(816,569483248557709473859642834972),(817,1531274456948449353),(818,596758434193022724396086067374),(819,12544200349672563974164),(820,4612231006213263294520),(821,188572553150552),(822,1585318751787196445),(823,11437260579116945915942),(824,1585317652275585104),(825,116561655308372),(826,14610163604140780027908),(827,130869835760325128897200163),(828,14942204997467551956996),(830,14351918195407746891782),(831,3416427),(832,25636487227),(833,1720503715147202666),(834,7748157799204035661956604951134214),(835,231453774987314),(836,265743168031858708),(840,3449113),(841,22885023838),(842,12617996333166656897079),(843,1053944579467051107),(844,3186971),(845,3219739),(848,210013902397502),(850,5838954549),(851,963886880570114107),(852,1585329197550338121),(853,3468384236713223028744),(855,11585118262331840045082),(856,3219755),(859,3383643),(860,3416379),(865,3416373),(866,3449141),(867,132506923622598),(868,3547445),(869,4464539958933763620920),(871,3449143),(872,1724175665335251888982071854546948),(873,3383611),(874,3416411),(877,229254751731762),(879,1396149973036736550),(884,25636331579),(887,3252549),(888,3187015),(889,3252551),(890,563009330740633622),(891,14020606462196490149980),(892,3187019),(893,115463853794963155640057911),(894,138555109474428),(895,131956831862838),(897,970651380404358284346969915464),(898,131954818596918),(899,11274772533),(900,968378385771577503),(902,2089303612203088261587729672962052),(903,11363685296194319745077),(905,1004423127924138158),(909,1139543212782231701),(919,8043757814362546061384),(922,11806425174960337567800),(924,3449189),(925,14228717657),(927,3449191),(928,3481959),(931,131955623403604),(932,3481963),(933,3858156880637391879129872562009310750438457350),(936,193520355475543),(939,109963243364404),(940,175925887369257),(942,103915124465826),(945,25300942942),(946,828761848514101396),(950,50583642505271),(952,4612231013361833705528),(953,792356889630184807426532278331),(958,126458467663945),(959,14647124667723489001476),(966,3383639),(967,12618036867212637823049),(968,229256563884123),(969,187475122028636),(970,1121517267924459716),(971,15705358435),(973,1117012568583372893),(979,140754199961769),(980,3449175),(981,1387139475112828948),(983,1135009372893061174),(985,4612172437977026674708),(987,1117010367412379700),(989,441402797100351538),(991,16644751449),(993,29621892683356498305671218),(997,118761551593629),(999,170430141227058),(1000,3137817),(1004,12215189561),(1006,1121528262906282152),(1008,16644636761),(1012,131956831748198),(1016,210013029621815),(1018,131957099831405),(1020,210019204644958),(1022,14020660531782445645949),(1024,25636356155),(1026,14462751801482010001480),(1028,126458468302938),(1030,127007419056286),(1034,7047484994707095077000),(1036,138549740404839),(1040,193520221225047),(1044,138551887888487),(1046,153937332576278),(1048,423388948212629557),(1050,14351958748145626693636),(1052,16108011720),(1072,1053941277240696884),(1131,136353804877913),(1132,16644964582),(1133,136355549855864),(1134,1040449724912951465),(1135,1715930838233284644),(1136,14462598659850004201478),(1137,1582191371073917402547305542893572),(1138,12617996333166656921670),(1139,208915598770229),(1140,208915598811189),(1141,210014103363639),(1142,12433456811741953523718),(1143,3383607),(1144,4612172457770585030709),(1145,14351864145614343290884),(1146,119858982019126),(1147,14499483139698522718212),(1148,1582216129875072045039775274549252),(1150,131403384914083),(1153,16108011688),(1155,544982288182976562),(1156,138553901154377),(1157,37726237701609613682603340368872850858710633857028),(1158,563010433741979690),(1159,563010433742094389),(1160,1630371791967707210),(1161,199019188805674),(1162,16644964552),(1163,210560637960248),(1164,1121518367436087446),(1166,11363757331797856657444),(1167,963886880704323638),(1168,127008023060646),(1169,1121496924677259414),(1170,968391031363518614),(1171,4058562950183015301158),(1172,3137879),(1173,1040449725718405270),(1174,2892117),(1175,1387139475112869893),(1176,1387210943570026501),(1177,231452701007907),(1178,3394597273064379547668),(1179,208915598630972),(1180,3383679),(1181,3137913),(1182,136903694655657),(1183,3416405),(1186,8120942684),(1187,1040432131384615062),(1188,210564597612600),(1189,131956831846452),(1190,990910129817329860),(1191,463918595878494270),(1192,25569378366),(1193,226507516215352),(1194,25636356151),(1195,986406529182982294),(1196,125736255201669285199405106),(1197,25636331582),(1199,140754200223945),(1200,140754200223957),(1201,1040432681274646678),(1202,136903694672053),(1203,1121523313090568342),(1204,136903627808952),(1205,1724925390554046514),(1207,562999985361608760),(1208,3416445),(1209,116560447045689),(1211,990910679573176515),(1212,208915598639163),(1213,1121500773102297238),(1214,11437373171306854801458),(1215,140754199961781),(1216,6863008549516570509404),(1217,1121500773102198934),(1218,563010433809350718),(1220,1860035030454779983),(1221,14351972229807048187922),(1223,136903493492920),(1224,1053942376752324671),(1225,175930249535543),(1226,25636233278),(1227,17181909081),(1228,11806479191216153337904),(1229,3449209),(1232,1121514519010910377),(1233,3514649),(1234,1697905441788575752),(1235,210012559859767),(1236,11806753976772442693684),(1237,3416421),(1238,210030343946319),(1240,1724947380920836149),(1241,1080966173539803194),(1243,837768498012176421),(1244,210014305083451),(1245,131956831895610),(1246,10330573044777560219656),(1247,25233924152),(1249,4169428083103199043657),(1250,130857387614409),(1251,25636298814),(1252,130857387352233),(1254,3121461),(1255,169882935853116),(1256,208915598770235),(1257,136901345747033),(1258,16711614553),(1259,132506655056079),(1260,136903694672041),(1261,828762948092846230),(1262,206716306915383),(1263,12618072894360322195535),(1265,130857387548873),(1266,136354072559711),(1267,139104864895071),(1268,900822185760301114),(1269,15436677288),(1270,16107765928),(1271,10330573038180490354708),(1272,10330573038180289028116),(1273,1540279456911474719),(1274,102266796671027),(1275,1121517267924459668),(1276,109963645952058),(1277,119861130461267),(1278,109962437992520),(1279,8892371097102147149992),(1280,1724912746170343477),(1281,1117010918443516017),(1283,8523224525002375504008),(1285,51681207738421),(1286,1387155418501259314),(1287,208915598639157),(1288,1121528263174971560),(1290,208915598762076),(1291,117660227199034),(1292,1720503715952509022),(1295,563009333357953084),(1296,8855392020768249217083),(1297,25233924184),(1298,562165081495519316631958159016609311752198),(1299,14315015698961427202052),(1300,1040435979809530006),(1301,68725785722939),(1302,1540281106246066198),(1303,131954818629690),(1305,8389304373),(1306,68726725263419),(1307,8539483772414766191041708695150614),(1308,12617996333166656798775),(1312,25233924181),(1314,109963243298868),(1315,563010433742258268),(1316,1071983718196240547),(1317,1396146674501828646),(1318,1396146674501853222),(1320,3137847),(1321,4058725100662133604402),(1322,12987016786332638421065),(1324,193520355475541),(1325,136903627710648),(1326,9187518998432739565704),(1327,68726859595835),(1328,1121522764475736245),(1329,6862999512079739486260),(1330,119858981978175),(1331,11806479191216354689072),(1332,187473041522776),(1333,563001636642553916),(1336,25569378398),(1337,563010433809367132),(1338,1540282755446382647),(1339,563010432869826620),(1342,5839167543),(1343,210014305050718),(1344,2892119),(1345,1711436584052023349),(1348,563012083009699932),(1349,3514721),(1350,193520221249624),(1351,130857387237539),(1353,1121514518205604009),(1355,1040453574143418569),(1357,193520355475529),(1359,1396172513293557801),(1360,1053944575775555645),(1362,8120926299),(1363,136355549446196),(1365,210012559884319),(1366,1891580569281298461),(1369,131955623256148),(1372,1711496513341857877),(1373,210013902397534),(1374,210013902397531),(1375,208915598770267),(1376,15973802055),(1377,15503056967),(1379,11363865418738669363250),(1380,3121495),(1381,46733405413429),(1382,1261090914697674760),(1383,1540281106246066246),(1384,25636093983),(1385,25636036639),(1386,544996033957650488),(1387,208915598319645),(1388,210014103330863),(1389,210562785673296),(1391,175926021685301),(1392,1117012562744901725),(1393,981902378725490711),(1394,712759),(1395,14631485535),(1396,229256563925051),(1397,981902380738797652),(1398,126458199302230),(1399,47832917049397),(1400,208915598581813),(1401,126458065084500),(1402,1531272257522516045),(1403,14499559723433250127876),(1404,119861130215514),(1405,228704727564376),(1407,1860115304400994398),(1408,27918057531),(1409,15436415097),(1410,1441261844001521723),(1411,231454378967090),(1412,131953878057001),(1413,193520355442705),(1414,140754200207561),(1415,117661972889689),(1416,1582216135013560243774555336785924),(1417,175929444237353),(1418,15121510078609214046209153087049875460),(1419,12987070829527898366025),(1420,12986931216290182438985),(1421,64474697436509138918827340287623430148),(1422,1135035763588440154),(1423,1053968768722395188),(1424,1711436585126027349),(1426,117660831694999),(1428,72544072401402752723656840),(1429,6107390005),(1430,1720475125294022708),(1431,116561655693396),(1434,1711436583582261301),(1435,102265856598074),(1438,544987237864374289),(1439,100066162565269),(1440,131956025909338),(1441,279798931323641768027426439172),(1442,136355146301539),(1443,819754096617234486),(1444,1720503715951943774),(1445,13423149177),(1446,138551887888425),(1447,58488303677172443321335900426622828565),(1450,792373507637284016428989906984),(1451,1080992565509873716),(1453,128654940856372),(1454,12765570287405265018909),(1455,1053968770064572488),(1456,68726724976696),(1457,175925887434769),(1458,16643334161),(1459,153937533927429),(1461,1117021365884354671),(1462,235851553144920),(1463,209463274078296),(1465,12396757014665818128460),(1467,12080865429),(1468,1071983718196240559),(1469,130857387352239),(1470,130857387614403),(1471,75263823616291722141278388),(1472,2892123),(1473,138554572242985),(1474,115158154280041279920726066),(1475,544985588529872952),(1476,169328817643539),(1477,12617996333166656823363),(1478,12544200351321898524740),(1479,175925887459384),(1481,98967321714740),(1482,11584834534455803854867),(1483,128654135664746),(1484,9150431837357589463204),(1485,8519572712786587280351088701734916),(1486,208915598368797),(1487,175930249535529),(1492,175929444253737),(1493,1076488969238864046),(1494,12765570287955625025562),(1495,210014103625807),(1496,1540287703517159497),(1497,132506923622566),(1499,990910129817362633),(1501,9187518980837935972488),(1502,229253677752355),(1503,1121513418693992617),(1506,1531274456680013877),(1508,186923084324917),(1509,1891580567133552693),(1510,208915598639149),(1511,72544183216943293602111571),(1512,37782916774039038707802132),(1514,1040435979809628329),(1515,11585118260682169860122),(1518,1085496718316462281),(1520,1441220604396503093),(1521,563016480049528885),(1522,972894630655197330),(1523,1071983718196175017),(1524,1720437185901617214),(1525,25636069407),(1526,623996741834678803559212351544),(1527,1135035761172521014),(1528,1071983719337238694),(1529,1540297599121809478),(1530,1396146674501828639),(1531,102766738411480520912969796),(1532,14020660531780699783226),(1533,138554572243065),(1535,14363033689),(1536,12544348970109601751060),(1537,210012828524606),(1539,1711436583985127484),(1541,563000535117430840),(1542,116559507759188),(1543,138555110064252),(1544,136353804124255),(1545,131955757547615),(1546,126458199326815),(1547,138552827412575),(1549,963886880972759098),(1550,1080981572541087827),(1551,58488303677171234026572394923099914244),(1552,11806952137355070062654),(1554,1080992567657357396),(1555,14020579437296499900508),(1556,14094393464881889738824),(1557,1387155418501308469),(1559,131956831207465),(1560,138554573144173),(1562,1711499815500619836),(1563,131953878573114),(1564,1135035764393869423),(1565,963883583378350277),(1566,8633913964753822015549),(1567,4058770143806306730046),(1568,549711876443434445575661502622),(1569,940910601334190783687191593080),(1570,1414164371814653978),(1571,1080990368634830932),(1572,1135024762163765333),(1573,1080990366889271354),(1575,1135024762164027481),(1576,9298280541412721615029),(1577,963872578731434007),(1578,1135024768069632083),(1579,170981641928745),(1580,210021083725934),(1581,113262516879511),(1582,131957100691567),(1583,12483739711),(1584,1711496513744511068),(1585,1135006073419169829),(1586,128655343566911),(1587,138550948364351),(1589,954863182198333499),(1590,1720503714878799978),(1591,1080992566852051016),(1592,12617982822367774810182),(1593,131407344656581),(1594,131955758006358),(1595,138553901154425),(1596,138550679928895),(1598,1085494517615059102),(1599,14094393462680987287646),(1600,9150404815209196961940),(1601,106663500767381),(1602,117660227199039),(1603,126456320278591),(1604,1135023666812919866),(1605,1080966177231274096),(1606,1720503715952541790),(1607,109963645616191),(1608,11807051242935554474090),(1609,102266662002749),(1610,1711470125062791260),(1611,68726859464763),(1612,15384998937023834923076),(1615,837761897251545146),(1616,1035927976698961979),(1617,11364230279586041364582),(1618,131953879056552),(1619,1080973874215321658),(1620,126456051843135),(1621,131953610063935),(1622,100066833342518),(1623,128655075131455),(1624,131953878179898),(1625,1720503712730660958),(1626,136351656640575),(1627,1720507014755827806),(1628,116561655308377),(1629,1053944575775580218),(1630,136904701305001),(1631,846777347407683732),(1632,138554169589859),(1633,115157047326842945460961316),(1634,954863184950042678),(1635,138549740404809),(1637,6288071919930440816244659912687672),(1638,954873079749312593),(1639,1116991672023973949),(1640,126946509272449804040339509),(1641,954873080554692680),(1642,188574633525301),(1644,37781219511454120953659414),(1646,11585118262331840045098),(1647,1121513418693976233),(1649,1697925783156621341),(1650,7707625163112248434305100209504260),(1651,25502392365),(1652,14315177848892333588552),(1653,1720477324317278260),(1654,1764775156535430739303266443640836),(1656,9150512907099087233144),(1659,1135043461243666541),(1660,960756323050346804231322861572),(1661,125736255201669285199405109),(1662,25502392397),(1663,193520221224977),(1664,117661166723144),(1666,126457259958374),(1667,208915598770253),(1668,481941789138714680),(1669,1032559564415918351057835573252),(1670,693317152056286586710121709588),(1672,1040442578087477443),(1673,109963646017594),(1675,1711499812279394396),(1676,1080962874132111419),(1678,102766516906484827102527542),(1681,16644374641),(1682,114854815871939288167710774),(1683,1053959967998795862),(1684,11806871069256799731771),(1685,96722551909213838699708475),(1686,1711470121371533365),(1688,127005942538409),(1689,841875397084438611581171572756),(1691,9297996750855730585653),(1692,1135023666813632636),(1694,109963645870138),(1695,102265856516154),(1696,29622077177831479294066738),(1697,1531274456545697845),(1699,138553096568925),(1700,68725181472821),(1701,1585318751988547613),(1707,1441254147555229750),(1710,210019204644974),(1711,6862999512078531338293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474192 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ee2988a810d29 0x22cc43b8c1d0165 0x15c40d8468b9112 0x21a453e88808363) (w 0x94c517469590fe 0x15c445946a38e0a 0x288444446b39122 0x1b5e05a835c8d83)) (q (w 0x6c236cc6150066 0x187432686c112be 0x298a0d8c6d90c2a 0x309452f46eb96ae) (w 0xa8c3d9470590fe 0x1bae4fa86eb018a 0x315445b80b310f5 0x1c12059ccc1111a))) (q (q (w 0x49c61880b30dd6 0x1b6430e86150362 0xce42878cea8167 0x216a093c9390982) (w 0x21fa093c1271466 0x1dd43b781270d4e 0x1b6430e8d390ffa 0x80c0c241278c2a)) (q (w 0x1ff20d8cbbb140e 0x15642df8d3912a2 0x32f462f86150372 0x80e30e80330db2) (w 0xd346ab866f1351 0x1ff43ba877b0d9e 0x72419cc1871a72 0x317c4fa86150406)))) (q (q (q (w 0x187401986d9197a 0x27d430a83388407 0xcc36c8cbd18be 0x330c3fe43398c3a) (w 0x71c14781671a72 0xcc65e86150396 0x13c19c861d0db2 0xd344cc89a88cdf)) (q (w 0xa3c69c87fd0ef6 0x13c33782310406 0x1b6465e8c5f0c2a 0x10e2101c61d0066) (w 0x80c1768bf10a46 0x2cc01981270672 0x49e31889c48167 0x1dbc5ad83d110b5))) (q (q (w 0x135c05c8c950f66 0x2444fa8c4108c6 0xe3c2fa861d0b2a 0x24600c8419082e) (w 0xe54101cc3b0791 0x155c0df8091011a 0x184326828f0ab2 0x183c15c8615127a)) (q (w 0x382046c0b30c12 0x24630782b9127a 0x2cc048819b0119 0xeec216864c811b) (w 0xbb61c5855d0382 0x187426983310295 0x118c3e58c83013a 0x276042810d08be))))) (q (q (q (q (w 0x1dec367834d0a79 0x3492086cc5f0eea 0x317c08689d10252 0xe9c2f985950c3a) (w 0x1854030864d013a 0x65c0df83870c12 0x49c2ac8557030e 0x2340cd82ed0032)) (q (w 0xa3c30a893d0c12 0x236059860f0572 0x1b141a682651351 0x31644fa87830f12) (w 0x2e430e81c702ce 0x4a622f84610756 0x65e62f85b91929 0xa3c49e84d30251))) (q (q (w 0x17ac15c80610b7e 0x182430a860f0c9a 0x1aa0cdc0b3011a 0xeac00d84f70212) (w 0x7c5f28c7306de 0x59c6618c948037 0xeac09481c709ae 0x66c30e801b013a)) (q (w 0x16fc147893d0ab6 0x17ac21c82b900c2 0x19342f483b50c62 0x23430486150c1e) (w 0x15541dd401b8166 0x19342f4801b0382 0x23430486150c1e 0x11845bb823a8037)))) (q (q (q (w 0x18740868c94813b 0x2760c3809d09ae 0x3492086ca47184d 0x317c4fa892717de) (w 0x2742838a710c3a 0x80c168409d830e 0x6c048809d0ab6 0x1854030864d0bae)) (q (w 0x183c15c828f127a 0x2342df80b30c12 0x236287886e8037 0x92c048cae510b5) (w 0x276258831d124e 0x234094ca7111cd 0x27443d8bef10a6 0x61204ec6150962))) (q (q (w 0x72c0e485e7048a 0xa64151885282cf 0x7a4127815c8337 0x13c4513865902ee) (w 0x14b41a2832b0a02 0xc845c48b8b162e 0x1b143d48a8b069a 0x1dd43bc877b143e)) (q (w 0x17342e588e705f2 0x21ac437808d0a6e 0x1f6c407887510a6 0x66c43d8bef0f42) (w 0xc742cd8cd082bb 0x1b3c4b882f90c4e 0x57430a8a4d0d9a 0x122425a819b013a)))))) (q (q (q (q (q (w 0x24430a84b1014e 0x18540cd809d02ba 0x67425a84b10912 0x27600d80b3030e) (w 0x19320d8c2b90361 0x11aa0e4c60b02ce 0x89412441cb8482 0x15c465541cb8396)) (q (w 0x1dbc49c89851852 0x119426b8c310c4a 0x16fc0108353019a 0x29c2ac82d10ab6) (w 0x72c0e3818500ca 0x10c2010c5e7009e 0x70c104818500d2 0x17b41b683cc80cb))) (q (q (w 0x2152066c55905a2 0xdcc2de8c530dea 0x16fc30e8c5f0336 0x13c0e382310ab2) (w 0x34343118652830b 0x2e43488971032e 0x1e0c3c0861d0a0e 0xd4c320810908ca)) (q (w 0x156c2df843906ae 0x66c035855905a2 0x1572084c99109ee 0x33408441978872) (w 0x29c24481850b2a 0x13c0e3824509ee 0x181c01080650042 0x2742f381b10392)))) (q (q (q (w 0x12d402784b10c2a 0x1b5c010c0b30036 0x12d441c40658c2a 0x27605980650c1e) (w 0x29c1db80df0de9 0x252c0598c310152 0x27415c86ff0576 0x221204ec61500ca)) (q (w 0x143c2cd8a350c3a 0x185461c85c900ca 0x25c467d40cd80ca 0xae447388731952) (w 0x26843078b1f051e 0x2cc06688af0962 0x185461c859b0b92 0x28405440cd80ca))) (q (q (w 0x6164e782608213 0x133a0d8c6171111 0x12a443e41c389ba 0x72e4e88c888393) (w 0x7a6453861f1179 0x211a101c23d0805 0x82642888431642 0x89628b831d10dd)) (q (w 0x22ac450896f10fd 0x8f6189896e8477 0x21dc18e81d1114d 0x312a0e8c8d310c6) (w 0x14b2120c63f1002 0x3145e8424989b2 0x7c07542d18532 0x3a600f80e881d7))))) (q (q (q (q (w 0x21200fc01f0225 0x42c04240e581ca 0x21606480848217 0x235a064c0b50315) (w 0xa8c2d94113932e 0xbb6129897c8317 0x1a22198c0b50749 0x143c0da43398522)) (q (w 0xd4e24b867a836b 0x1ff21b2c56106c9 0x92c66c436d8c42 0xe2e695888486e7) (w 0xec21c7c4491a65 0x18840e543a5977e 0x38e13b80e28397 0x170430e81c3117d))) (q (q (w 0x235430d88cd0b32 0xec6445861711a2 0x1e0c21e8253160d 0xf6c67643c983da) (w 0x2444179868703b2 0x16ac31385371226 0x185446a859914e6 0x20cc12983c9117e)) (q (w 0x17041d887c50ffe 0x1e0433f89710f06 0x22fa179c8d103da 0x93430a83170f76) (w 0x34c415a88651886 0x234446c8d230a6e 0x21e42c083b1058a 0x7b43c0897105e6)))) (q (q (q (w 0x106411642f391a2 0x234446c8a03152e 0x23546188a5e845b 0xbcc28b88bf0c2a) (w 0x16042e0822d116a 0x28d2116c3b111a2 0x23541d888d10b4a 0x186445f85170c26)) (q (w 0x176a179c22d119a 0x24ac54b89c5028e 0x233417988b511b2 0x14b2116c915045a) (w 0x141c23c89570f36 0x34c24184870912 0x1e1c3678a8b0502 0x21e40c388eb0f06))) (q (q (w 0x271446e89210b7e 0x2c8446a4281871a 0x1e0446689710c26 0x1eec60185370a82) (w 0x14dc164864085e7 0x185446688d50b82 0xc8c17988bf0c32 0x25aa164c43504a6)) (q (w 0x219434082e3049a 0x272469885bf056a 0xa0445a82c910f2 0x22a448a88d91a46) (w 0x8b61d888d1045a 0xa0605c81cd1801 0x14b2164c5631109 0xc7c32042f38a26))))))) (q (q (q (q (q (q (w 0xc8455543b18b8e 0x2a2c28582488793 0xf2a1e6c87f0ef2 0x1324061810500f2) (w 0x2d3a03cc4370996 0x1b5439587810a32 0x289c34c86f900f2 0xf3450a84f5179a)) (q (w 0x1e944098af506be 0x3004224839b0bc6 0x223421b84dd089e 0x7e411c4079802a) (w 0x18a431283dd07f6 0x1dd455684c90a56 0x24fc26086b70e56 0xd444280790e16))) (q (q (w 0x13742f187a51026 0x10dc00a888d0736 0x10dc26c844f13d2 0x1341c6819e80f3) (w 0x19f2061c4b3127a 0x2a3211cc40d0426 0xf2e3bc8a8b09ba 0x27d40c382911495)) (q (w 0x842338bb310d2 0x7241e5402190aa 0x222c36780211106 0x8643e87750aea) (w 0x215444688e71962 0x142c12043cd90fa 0x142c250805e87a3 0x21fc441827709b2)))) (q (q (q (w 0x276469f405f8066 0x21a41eec88507b7 0x90202fc48900be 0x1ca4260893900f2) (w 0x20c429688550e5a 0x10dc02f84d90a16 0x17e43f80331106 0x3ba03ccae51101)) (q (w 0x12c400a893d0336 0x17c4428d3f01df 0x10364dd8015111a 0x17c20684b107b5) (w 0x12d469e43db910a 0x17e442805f07ba 0xf6c1eec07910d1 0x19ac5d8405f80be))) (q (q (w 0x103626e83db8a12 0x2f84210831f11f1 0x11da20cc2a311ce 0xacc1e8442d81a6) (w 0x10c47043d18a16 0x16fc51b80428863 0xec46ae8be911c2 0x1e9440987df0792)) (q (w 0x96012886900be 0x3224021c6151105 0x329a1d8c44909b2 0x1774443446b927a) (w 0xae449c8b290c5a 0x2b9429888690e52 0x327c08488810a1e 0x178c02f804f0392))))) (q (q (q (q (w 0xec443f84290736 0x263c15b8ca4899f 0x8044408ae510d2 0x178c02f81ab009a) (w 0x2efc08483dc89a7 0x133c43e84d3107e 0xf762f183b110fe 0x237a03cc10900f1)) (q (w 0x1a5c5fc89b70b36 0xd6c443888d1926 0x220c65e84cf8c32 0x11400a888d09ba) (w 0x14f602f83dd1112 0x1cb41e481af0831 0x1a444b889390dca 0x21f44f8868f0d1a))) (q (q (w 0x117c05c8489096a 0x32f441f853d08ca 0x1e9440987df1102 0x13c4022885509ae) (w 0x17c00a888d09de 0xec443f83dd1112 0x1c4c21c8b7a8833 0x10642588b7f0a46)) (q (w 0x1141d8887f09ae 0x223426e888300be 0x10661ee8889002a 0x215400a81bd1119) (w 0x62229ec88110d2 0x215426b84610172 0xec443f805f008a 0xf744448015111a)))) (q (q (q (w 0x14f22a0c41910d2 0x11420c85410962 0x21fc02f83dd1112 0x51407540458762) (w 0xec6143892301d7 0x1cac4b889b30c55 0x220c44685090a56 0xb8410384f707ea)) (q (w 0x11422c827104e6 0x10a425888810912 0x263c43e80371112 0xec21eec05f056e) (w 0x2c921d8c2b70342 0xadc1438923028a 0xdc2be88888833 0x20fc02f82b708b3))) (q (q (w 0x21420c805f033a 0x12c41ee83b108ca 0xadc4c7887d12ca 0x7fc1b843dd80be) (w 0x24f40c180230762 0x9cc1388207131e 0x195c5034023856e 0x12c41d8875d17aa)) (q (w 0x9c413982070046 0x263c02783dd006e 0x11aa011c05f056e 0x263c1ee802308b6) (w 0x8e02f82b7006e 0x17c4c7845910f9 0x28e4561833a8307 0x1cb439487a91272)))))) (q (q (q (q (q (w 0x12c444086710a1e 0x1140c1883f127a 0x10a40e4802310d2 0x263c43e80371112) (w 0x804653418380be 0x17c2f18ae51102 0x5401a888c8393 0x21a402f81c91112)) (q (w 0x60c15d805d0046 0x17600a8b088047 0x22242be84d310f9 0x34b44464183802a) (w 0x7260118855008a 0x17641f877b00ba 0xc8426485b51449 0x8cc11b8adf0a16))) (q (q (w 0x1e9440987df068a 0xa8c022805f0a9e 0x17fc35b802310aa 0x324c180876f04c2) (w 0x60c2b9888d0392 0xa8c02e86c9069a 0x8c4db883f10aa 0x12d4267846280bb)) (q (w 0x324c13480b906fe 0xa8c3648183111a 0x8c4db883f10aa 0x7220c1c05d1106) (w 0x220c0c1877b0c2a 0x34c4434405d80ba 0x17400a805f00f2 0x220457288690572)))) (q (q (q (w 0x26ca03cc05d0142 0x8644683cd0042 0x317a0c1c507152d 0xd3456f8021177e) (w 0x11402f8d2d0ef6 0x2234649805d10aa 0x2152010c02300f2 0x11402f80351abe)) (q (w 0x54446802110fe 0x221c30c88828047 0x1ca449c81c50352 0x1a54259887d022a) (w 0x84022860f18be 0x17613b80231112 0x20fc15d8d4310a9 0x8443f8c5f1752))) (q (q (w 0xd3439684c104ee 0x11443e81150e66 0x1e602e80231112 0x67c02681c11241) (w 0x17c03c84b3071a 0x220a02ec05d0046 0x221c30a85c101b6 0x124430980231112)) (q (w 0x21fc02e888118a6 0x317c012405d8042 0x22243d288130fbe 0x8c02e888d0532) (w 0x124462982771836 0x96010887f1102 0xb4442a80c313f1 0x21fc022805f1366))))) (q (q (q (q (w 0x9401188890042 0x28ba012c05d111a 0x1934304405d8046 0x45606283ce80f3) (w 0x130465e805b08a1 0x1cb415b80c30762 0x1284418852d10aa 0x8c010887f008a)) (q (w 0x17c02e802510d2 0x17430784b315ce 0x8443f8437097e 0x222415c8b3680b7) (w 0x16c01288690046 0x208444040258086 0x21fc03c84a10966 0x18943bc8a8b00ba))) (q (q (w 0x223402280231366 0x190a010c021004a 0x190a012c51b0642 0x266c49c860513ca) (w 0x256a021c7750ede 0xab442840459276 0x16c15685fc80b7 0x1762cd889680b7)) (q (w 0x22c202fc59b1149 0x147c09a41c58b36 0x166c2d780ce826b 0x10e45be80e48393) (w 0x81e001802083ff 0xcc064861d0166 0xb4652889a684ef 0x3ba180c2b7006d)))) (q (q (q (w 0x17a1bfc7f5177e 0xb141bb837f018a 0xdfe26e82ef049a 0x12c430782b901dd) (w 0x12a421f805f079b 0x1fd4162837f00ba 0xb141698c8c86ff 0x188426e8b1d00ca)) (q (w 0xdfa169c50f1456 0xf34059437f8546 0xb4c0e2837f163a 0xb4e3fa8621058a) (w 0x1c1a1bfc59b1185 0x104c2f042d385a6 0xebc2f943cf8be2 0x10e4111807b17ce))) (q (q (w 0xccc4b181450032 0x17c203dc19d09f6 0x6421c82430c96 0x1ec15c819d09f6) (w 0x7240698382828b 0xc4418f851d1452 0x24e44d186410c7e 0x2f8c3af876707ce)) (q (w 0x2184147849b06aa 0x1ec15c8cf7056a 0x16fc2ca8145025a 0x1ee3fa89c90c42) (w 0x1ee03d88dd0389 0x12cc67b84eb1289 0x121c241805f0a0e 0x516310838d1256)))))))) (q (q (q (q (q (q (q (w 0xe840a280e703fd 0x9da0a2c7f5071a 0x181458e8cf7131e 0x143c24b876301b6) (w 0x34c0e286210fea 0x155c2ad85bf050a 0x514310807b00b6 0x1e34287847483ff)) (q (w 0x34c24d83550ebe 0x137466a846e8447 0x187458e8509087a 0x188424b82d30042) (w 0xc0443080d3038a 0x7fc1ba822319ee 0x188403d805b0fea 0x11b20ffc145038a))) (q (q (w 0x88e21e84dd19aa 0x88c199c61d1639 0x218416980210a1e 0x125c3fa86210602) (w 0x33da111c145038a 0x17f411183838aee 0xdd402e862100f6 0xcf411981c88447)) (q (w 0x200418b851d19c6 0x1d7c49c862117f2 0xf9c3118769069a 0x17f43b0897118c2) (w 0x714310807b00b6 0x17a096c12d028a 0x2c7405b80850502 0x24fc096810b0c3a)))) (q (q (q (w 0xc0467b83550ec2 0x714310807b00b6 0x1fd41d081ff028a 0xd5449d806283ff) (w 0x137417c8a768503 0x155c58e85bf0a2e 0x5140e286210c3a 0x1fd41698022867b)) (q (w 0x7fc430833d0706 0x7fe03d86210bfa 0x7fc21c8b790031 0x7fe3fa805d0446) (w 0xd5458e861d0259 0x203403d805b0502 0x33dc0a281c50b7e 0x16e31083870aae))) (q (q (w 0xed203dc49515a9 0x17c29884b5083e 0x25c45458ab9092e 0x143c19d87810f0e) (w 0x155c2df805b0602 0x7143fa81ff070e 0x17202dc05d028a 0x1fd402d85d713c6)) (q (w 0x4b62bc85fc80b7 0x51602d857519ed 0x137419941ff8c42 0x843c08971021a) (w 0x16fc28782d30676 0x7fc18088610c42 0x12c402f410d8fea 0xa342aa84831466))))) (q (q (q (q (w 0x21841698021065e 0x4340e280e70602 0x18840a287f50872 0x5161bc81c8821b) (w 0x27220ffc19d0ab9 0x4b402d410d821a 0x1fdc342405b821a 0x144c0e480510b36)) (q (w 0x190c2d687f50bc6 0x2b4c0a2410d932a 0x86c086412d8b5a 0x153c302875f11de) (w 0x2fbc65d82530646 0x4b2086c62100b6 0x24e45458aad0b4e 0x13743af87671336))) (q (q (w 0x2b5c430412d8a16 0x27740968332828b 0x188402d8bef0956 0x24e414d810c825b) (w 0x2fbc25589dd0ebe 0x436096862100b6 0x2182096c577047d 0xfb43b74223806a)) (q (w 0x9dc55c8b1d0503 0x16c5f7805f0192 0x18840868cf70fea 0x19401a82bc84ef) (w 0x2b940e284b10c1e 0x33dc13b805b17de 0x9de3fa8621021a 0x1e044b88a0f0445)))) (q (q (q (w 0x9dc58e84dd0352 0x33dc02d8bef0fea 0x8202dc621021a 0x159c461410d8c3a) (w 0x88e2fe805b0b36 0x158c13bc05b06fd 0xcce2b385fc85a7 0x38219ec56504ed)) (q (w 0x2e1431440e19342 0xdfe3108bef1322 0x35a1c1c32115a1 0x14b45f7872b056e) (w 0x145c08a8a7d10c2 0x10dc2718797038a 0x16c2248033163a 0xebe31082d319ee))) (q (q (w 0x14b44b28aff0e51 0x138c08a850b10c2 0x16c2248033163a 0xb4c67b83af0966) (w 0x45619e805d0c42 0x2b945f78bbf0665 0xcf402e8277038a 0xb4c67b811500be)) (q (w 0x25940a243338c42 0x28641c1812f0392 0x1ca44b8893906f2 0x33dc02d85ad0e56) (w 0x51613b862105a6 0x25940e4c0030219 0xed625a83af977e 0xed44c889171431)))))) (q (q (q (q (q (w 0x14b431184dd163a 0x183c147805b028a 0x18841698cf7096a 0x264a1dac33d00ba) (w 0x1874011825301c6 0x12d4307828f17de 0xccc1da850b163a 0xcf402e811500be)) (q (w 0x18841698cf70fea 0xed42858b1d075e 0x33dc08a805f096a 0xcf402e862105a6) (w 0x10ac1c188ec8047 0x14bc49c87f71056 0x1dbc2e485d10b9e 0x142c5078a77028a))) (q (q (w 0x8430e8b1d09ba 0x16b42f18bbf0006 0x259443082f904ee 0xb4c67b80230912) (w 0xcf402e87f50c42 0x454250805e822b 0x128401141158046 0xdfc2948a18828b)) (q (w 0x16c17c824b1402 0x2fbc14c89910912 0x188424b81c5022a 0x337c11140238046) (w 0x51402f802310c2 0xb4c67b833d00ba 0x159c43940238c42 0xd6c05c846280b7)))) (q (q (q (w 0x21ca02ec54d04d2 0xaf441e8567006a 0x19f41e2890e80bf 0x6c3a188710656) (w 0x21d430188730afe 0xc840d587db101e 0x187447a401b863e 0x355c56f801b1576)) (q (w 0xe6c17c88750bc6 0x1dec1a6876f1272 0x8c15d885311ce 0x23200dc05f096a) (w 0x14b406985071232 0xe8c3488a8b01ee 0x2afc47887750ef2 0x19443884a909ba))) (q (q (w 0x6c435856510e6 0xa3c02f82bb10a6 0x574523401b8046 0x59c04684dd030e) (w 0x19424484b110e2 0x1594439860f006e 0x21d4310886b009e 0x17e00d898f0036)) (q (w 0x20f42bc898f10d5 0x2e4a00dc01b00be 0x17e64580210e0e 0x456153829d10a5) (w 0x316a0a2c43d0f85 0x2e14473415d845e 0x218a0b3c24b063a 0x218a0e2c8bd1792))))) (q (q (q (q (w 0x17a42ae42238afa 0x24ac1c683bb050a 0x22cc07182be845f 0x229c367887705da) (w 0x1c1c6a48bcb0572 0x84126828f062e 0x5d44ec884c84ef 0x19f41958bae850b)) (q (w 0x15f4453429d804a 0x334c42180030192 0x143430e80210066 0x1864059850c857f) (w 0x186403242ed8a1a 0xbb427582be8667 0x2a3215fc4b10966 0x10dc227893f0e56))) (q (q (w 0x229c2be884285db 0x27f444c42ed85da 0x1cac4b88190867b 0x12cc19e84290422) (w 0xd8c453437f8912 0xafc19e82ed06fe 0xbb624484b10966 0x5e617684b302f1)) (q (w 0x22ea176c4d90a41 0x2c6a19ec8bd0b82 0x12a411b829d1a96 0x8de39687830a16) (w 0x319465e8ba91095 0x24e41a686171966 0x128429687290e66 0x170462e850b09b2)))) (q (q (q (w 0xdfe30a833d184a 0x22c45d481091095 0x32bc3c48ae5069a 0x2e5a1d1c68310ea) (w 0xdfc1d189c90b82 0x170462e85bf0c2a 0x22c4572832886ff 0x28cc61289610c16)) (q (w 0x233c0d5856b16ae 0x2e5c1bf864d0b82 0x24a44f943298b82 0x188403c437f8792) (w 0x187413b860a8747 0xe8c258840f0c9a 0x9de310832904ba 0x1934572897f10ed))) (q (q (w 0x188419484b11166 0x188403c827716ae 0x30941ba844a80f3 0x1e445986211862) (w 0x31742df85570652 0x9dc65e8a1084ef 0x27b213bcc5d12ca 0xebe62e83a38186)) (q (w 0x10dc6a084e90d45 0xaec307833d057e 0x128c1b183af019a 0x309462e80c318de) (w 0x14dc13b825d00f2 0x1a2a1d7c3291196 0x2c821dac8cb0a6e 0x187419e8a2d1592))))))) (q (q (q (q (q (q (w 0x12443108c31076a 0x22cc06f8079184a 0xca413b8877075e 0x62c244828484ef) (w 0x1dd426086c508a2 0xcf421b84e3180e 0x352417c88890c3a 0x2d5c062862103a2)) (q (w 0x1e4612832904ee 0xcf40d28c2480f3 0xca403c88d30c2a 0x142c12b418b96ae) (w 0x2594010848909b2 0xcf4612818b0c2e 0xca403c88d30c2a 0x9640b486768317))) (q (q (w 0x21340c3853f03a6 0x251c4918655144e 0x3645c5867d11c2 0xf043d4837f01a6) (w 0x1e2426f84db087a 0x95c4598c6f0f06 0x12c425a83170dd2 0x185c4b280210912)) (q (w 0x173441787c10ff6 0x62c28588cb0b96 0x234c30a833d18ba 0x6c20b4c32900f2) (w 0xcf40b48b571656 0xca403c88d30c2a 0x424026820082d3 0x125c61288991166)))) (q (q (q (w 0xca462e84a10952 0x1dcc5fa862e8317 0x2a2c1a68b1904a6 0x1e2463780210d9e) (w 0x80430b87830f0e 0xa3c02682bd196e 0x1f043fd89690212 0x232c2e585cd105e)) (q (w 0x142c0c5816910ee 0x234c30a833d18ba 0x820d2c32900f2 0x309426c861704ae) (w 0x185419e850b034a 0x62c194807911a6 0x62e57288b280f3 0xca40b4887700f2))) (q (q (w 0x5a6354889080f3 0x6964728c990e31 0x6c606e80d911c5 0x9e20e8c2ad01ed) (w 0x19344bf41d38172 0x7a665581e88403 0x22ca112c22514c9 0x229213bc87707de)) (q (w 0x2b9a142c8a71512 0xfbc08642bd8c32 0x1e0c06d86cf1182 0x22dc32080df0922) (w 0x36e4558c7910f6 0x846ae8ae90f01 0x822086c0db0c3a 0x1e044b885a50ae6))))) (q (q (q (q (w 0x18fc11286408413 0x80406d810d0412 0x1fe206dc9030186 0x10c2086c5170c36) (w 0x124451b87b51046 0x1fbc532887115c6 0x4363ec83c9021a 0x25c42d28b210829)) (q (w 0x3034272810d0f02 0x22dc2ef88c0821b 0x30340868c7910f6 0x16fc48180c30402) (w 0x36c2e285c700f2 0x36e06d80790c32 0x7a430e86190769 0x240c10080c301b6))) (q (q (w 0x2f605e8d1681b7 0x2a5c495814701d1 0xbbc126890681d3 0x32f419c880e821b) (w 0x9341338175100e 0x314224803305de 0x138c411810d1066 0x4364b88a830d86)) (q (w 0x25c4068861905a5 0x7a449b882283d3 0x1b6a0f4c2ef12e2 0x89629a82098986) (w 0x207a169c9710801 0x98a194c9f7138e 0xca405c83398546 0xd0426b86e11272)))) (q (q (q (w 0xbbc1268317141e 0x20cc04b86c312e2 0x436086881b03d2 0x16943fd8d0b1165) (w 0xa8c48e81530a8a 0x289c05c84d713ee 0x1b0c66e83390056 0x9340f7810d05de)) (q (w 0x1ae418b86af0236 0x25c44738a0f07ce 0x23a450688a683d3 0x93436182ef03d2) (w 0xbbc61541e992e2 0x263c1ca43298d86 0x119c0df8d4701de 0x1a40f08221029a))) (q (q (w 0x18641ab8165082e 0x17545d986c70b26 0x355a0f0c621058a 0xb1430784890c6e) (w 0x1e0c3d486cf04ba 0x8864008789069a 0x20451381531a15 0xa3c497891d0e1e)) (q (w 0x43436182ef0442 0xf9c66e824d03de 0xc5c357811b11ce 0x1b3c4b88a0f0d72) (w 0x2c12040c8010f06 0x2045df8c210aca 0x68c4008789069a 0x188412e82c515ce)))))) (q (q (q (q (q (w 0x33740e7802303c2 0x239c2ca86b9062e 0xf340f48971141e 0x328a040c1e9058a) (w 0x9741628315044a 0x1abc04086c3049a 0x73c0f4802303c2 0x165435c831719ba)) (q (w 0x2064b88a0f11ce 0x183c230828f158d 0x8c30c80808347 0x2282040c97111ce) (w 0x228c01985350412 0x8c19481e10102 0x337435781cf03d2 0x239c18b8a0f0b2a))) (q (q (w 0x20635c8971049a 0x97408a82931079 0x1ffc3e288e2822b 0x7860f58cdc839f) (w 0xb4c04082ab11a1 0x7a636182ef08ae 0x2ec3ff853b19f1 0x20408686db0556)) (q (w 0x3441f3802b08ae 0x99c4b88629023e 0x2ee361824d05de 0x7ae2618619117d) (w 0xe043c1873f0aa5 0x289c2fd8447025e 0x12fc57042098b9e 0x2c4400781570412)))) (q (q (q (w 0x7ac16b8bd703ba 0x119c33c88c70d6a 0x1ffc43c884f05fe 0x2941558293054e) (w 0x8c2c080bb089a 0x115c040810d0d72 0x3441f381e90056 0x99c4b88629023e)) (q (w 0x3e361824d05de 0x782052c0e5016d 0x2b408380770262 0x1ae4126865303ba) (w 0x19e435a865f0d3e 0x18a41f3810d005a 0x25c406881f705de 0x151436d84c3001e))) (q (q (w 0x337435781530236 0x3c35c824d062e 0x25c406882ef0c52 0x1de064835c801f) (w 0x2b64608acf116d 0x20ba05dc01516c9 0x2ee05d80d18ae6 0x25c04a82a1036d)) (q (w 0x186c409411b82ea 0x46c356810d023f 0x2ec41b8bb3030e 0x342086c0d11016) (w 0x2ec41b810d006a 0xafc40f40bb96ca 0x12245858cff0a1e 0xa840a88b6281a3))))) (q (q (q (q (w 0x1874411410d85f2 0xd4086880a8237 0x20dc2cd8015106e 0x33c2b9882f002a) (w 0x1b4037807100a2 0x2d9405d805300aa 0x33e1b5845e8177 0x15405d85670cc1)) (q (w 0x1bc029807100a2 0xbe45b140bb80da 0x5462b08660821b 0x143c0a9c2b11679) (w 0x12ac0a941b7892a 0x6dc40f8a970a0e 0x15d440b8563104e 0x268c566848683bb))) (q (q (w 0x18140a987670a0e 0xe340ee881b093e 0xac404a81b7103e 0x158c4138575102e) (w 0x206c39d89bc82a7 0x207c0c380a11242 0x1a4436787cf0dbe 0xc7412583430dca)) (q (w 0xaec15c880b101e 0x20cc04b8095051e 0x25605d880702a6 0x25e52d8571102d) (w 0x2642878adb138d 0x61c04b881e830f 0x122430b8813062e 0x5441780950c1e)))) (q (q (q (w 0x202a04ac1531066 0x12c440d80771466 0x54c41980bb100e 0x68c40d4097906e) (w 0x302c36284d709d6 0xa4408682f90dca 0x203c405824b063a 0x20cc04b89d9127a)) (q (w 0x20dc05d880702a6 0xa441b94097812a 0x204c601811a8347 0x1b8c37080811272) (w 0x20cc18e829117c2 0x207c04a883702a6 0x149c0c3411b812e 0x27642448097103e))) (q (q (w 0x2ec403811b101e 0x47a08dc1531066 0x7b4407882b0646 0x1ca4188893917aa) (w 0x20bc068850f030e 0x202c49e80b50912 0x20dc04b881f0236 0x201c0a98833012a)) (q (w 0x158441740958176 0x3462b28816812f 0x15404a85650cc1 0x1bc029807100a2) (w 0x20ca08dc81700da 0x46e08d815314b6 0x206c4fb84d70c51 0x25c41318a0d0172))))))))) (q (q (q (q (q (q (q (q (w 0x43437286e30d8a 0x203c125828f05f2 0x46c15d880b0572 0x2ec40381531066) (w 0x20dc00a8096821b 0x19840a98833021a 0x1c40288055012a 0x25e036806f00a6)) (q (w 0x1c4028805502a1 0x20bc036806f00a6 0x54c4198095002a 0xb840e9880a821b) (w 0x206c3148bc9071e 0x13044b88817177e 0x203c396872b07b6 0xd4c26e852f092e))) (q (q (w 0x26425f843d0a1e 0x54c41980bb100e 0x14402a80950cc2 0x1b4037805300e2) (w 0x43441b8097103e 0x203c5df80d08133 0x198405d880715ca 0x14c038805100aa)) (q (w 0x25c40f806d00de 0x25404c88230066 0x23e2028c1531066 0xa602880290072) (w 0x14e475808d0c7d 0x15645e8015117d 0x1fea036c4ed1141 0x125c23a406f8ac2)))) (q (q (q (w 0x1c6287803b007e 0x1d0414a86190fed 0xf401f80710e3a 0x25e2b187fe812b) (w 0x16bc2d681190021 0x13242658abf0c52 0x1fec00a880309ba 0x1c002878b14fe)) (q (w 0x1b544b880750012 0xa543d487830e32 0x145c23b871d0e82 0x2543f7843d0076) (w 0x1604b803f007a 0x159c3f18a930fa5 0x143f587d70aca 0x1f6c18e81a2800f))) (q (q (w 0x1f8c3e98a5b0572 0x1fac01d85650ace 0x1c00a8803000a 0x1812002c09700de) (w 0xe401d84ab134a 0x262f1864c800f 0x107c2bc8a5d0fc5 0x276402687d30a5e)) (q (w 0x17dc3bc87db1516 0xec26e850b141e 0x1f8a008c0050fe6 0x1fcc2bc806f824e) (w 0xccc3e94095800a 0x1f5c00887ef012a 0x1fcc00487fb006a 0x1f5a004c803000a))))) (q (q (q (q (w 0x15c43fd80351466 0x200c3f380050fe6 0x2425884b30fc6 0x542b887fa8013) (w 0x143f9806f0012 0x462bc87d28013 0x1f9c12584a301e9 0x1f5c4b087db0336)) (q (w 0xe401d856b197a 0x244af87e3007a 0x1f8c00880050fe6 0x174a004c00912be) (w 0x23dc17c874d0ca6 0xd455687d705fe 0x1cb43c18b170676 0x11d438c87a912e2))) (q (q (w 0xec3c5803f0a1e 0x54401807500e6 0x143f987fb0926 0x15c402880090fd6) (w 0x1f4c24b81d08023 0x1fac01c803b177e 0x1a3400887e30012 0x1a3401d882c807b)) (q (w 0xe9201fc03d0fce 0x7443e980770c2e 0x122c01f87d7056e 0x243f580390076) (w 0x143f980110fc6 0x1601e87e70d1a 0xec14c849701ed 0x1fac00287db0072)))) (q (q (q (w 0x1faa002c68d0012 0x143c6800900e2 0x1ffc1588006800b 0x10244454005800a) (w 0x2612a88b2800f 0x4614580eb050d 0x189201cc5751139 0x6b4437403b8396)) (q (w 0xf642d8845116e 0x69438c835f00f9 0x18c2a882f111ca 0x144002851709c6) (w 0x14400285a0807f 0x1c60288a2680df 0x19d2039c05111ed 0x14433c407580a2))) (q (q (w 0x144002867c812b 0x140288500812f 0x1402888e08133 0x34600288f28177) (w 0x1952075c0050cb1 0x145a140f5800a 0x4360288af681ef 0x2e6a08cc0510e19)) (q (w 0x143bf411b80a2 0x14028890a823f 0x14028874a82a3 0x140288a2482a7) (w 0x68e0288364830f 0x6960288005064d 0x6de00280510655 0x2c520e5c0050a75)))))) (q (q (q (q (q (w 0x1a120e8c00500a2 0x33920e9c051000a 0x12a0eec051000a 0xd22025c00500a2) (w 0x69a0f0c00500a2 0x20d20d3c00500a2 0x14436841e9800a 0x14403e41eb800a)) (q (w 0x1400b407d800a 0x1440f8401780a2 0x144002823883db 0x14400285b483e3) (w 0x144002823683ef 0x14028829c8413 0x1402881b08443 0x14602881ce800b))) (q (q (w 0x1c20d8c09700e1 0xbdc19f40d181a2 0x89621288ae839f 0x1d211bc98b00e1) (w 0x1344266811f09be 0x95632988d48473 0x1ef2133c0230c49 0x220a149c7b90b92)) (q (w 0x76400242958c2e 0x2dec00c400583ae 0x292a14ec9d70872 0x1c0a153c1a914a2) (w 0xf5c1fd84a900e6 0x2ea155c52f0a5a 0x24442942d383da 0xbbe04284608123)))) (q (q (q (w 0x2620afc06902bd 0x135457342f18de6 0x7540fb43158a0e 0x175c0fa41d583ae) (w 0x7d64e28a971256 0xc9e5ae8b811a95 0x5660ac815b043d 0xdda0adc4c10551)) (q (w 0x17fc52d828f05f2 0x56c5e28451115a 0x1cd4320421f818a 0x1b9439687830a66) (w 0x296c15c81a714ca 0x6ac3da8bc5115a 0x87c46080550736 0x3da194c2a30c06))) (q (q (w 0x299411a8533039e 0x296c17982b910e2 0xa8c30180550f6a 0x27ec57384ec839f) (w 0xd3439587ab039e 0xca438a893f0d92 0x31412e84490546 0x1520e7c21f1182)) (q (w 0x56c460821f8ae2 0x180c0e788930c72 0x17fc131415b818a 0xaa426086c508a2) (w 0x73e06282a305f2 0x6260c489d910e1 0x1df20adc4a102b5 0x15c445e82a9816a))))) (q (q (q (q (w 0x2962194c15b10ba 0xaec29a80d70e56 0x2b9c22489fb13a6 0xca4449893d0966) (w 0x12e2195c15b10ba 0x2d445e83338b4a 0x274c573832b1172 0xca4449893d0966)) (q (w 0x152194c15b10ba 0x180c19488c10ac2 0xe9457c432b9172 0x183c2b888930966) (w 0x180c02a82bb0656 0x217419488c10c2e 0x337c182415b82b6 0xaa445e815b1142))) (q (q (w 0x56c4508cdf1126 0x1e543e585028553 0x1cbc30743298962 0x1884326432b8c06) (w 0x158465e88b88673 0x2844568ae510e2 0x228445e83391182 0x2b9c296433982b6)) (q (w 0xae44ec89690912 0x2a2c1a68adf14ca 0xbe450787790ef6 0x228419c80151182) (w 0xaa6154885d02b6 0xaa43d3896115f1 0x6220adc15b1142 0x12c44fb88c10172)))) (q (q (q (w 0x6260ad84d70142 0x21c415c85650655 0x22b400a88c1037a 0x2be20decb410312) (w 0x6f445c8cbd0312 0xcac05a81408313 0x1df40c4885d0576 0x62442e82bb0656)) (q (w 0x5046a3815a8283 0x56c18c805482b7 0x87c0ad41898c06 0x10745f841bd8c06) (w 0x11fc0a381c10a4a 0x296c1c68483033e 0x21c453e88ad0966 0x62400a81411142))) (q (q (w 0x32f40ad81bd1126 0x32403641418312 0x2b9c4fd8d470c9a 0x51c2b98054828f) (w 0x50442386030c16 0x105402a41478892 0xadc0368d4702b7 0x27ec0a08603028e)) (q (w 0x22e2036cae70892 0x211c03681478ace 0x50420a406d8282 0x67e30180550313) (w 0x31420dec1411011 0x6f401b817982f2 0x5040e7885d056e 0x67c46084a11a8e))))))) (q (q (q (q (q (q (w 0xc1201bc44900da 0x11240a088bd01b6 0x1b4198814680db 0x50442381ad10ba) (w 0x11246a3803710e2 0x504301815b1182 0x22f401a81bc806f 0x180c0c480551182)) (q (w 0x1b14397805c80db 0x194c3ba85790e72 0x186c45d8b1d0a6e 0x21740ba82a105f2) (w 0x22840a0884700da 0x62402a88c1006e 0x1b400140558c06 0x1560a080550042))) (q (q (w 0x17617d84210ee1 0x1292036c4ff0585 0x148c23c41418ade 0x304a0a3ca97071a) (w 0x143c458415b8b4a 0x67e30e8ae68313 0x297a0d6c2bd0311 0x1e40cf802102b6)) (q (w 0x21120adc1ad0b02 0x26c419241bd8a1e 0x19020e0c08d063a 0x15ac2c081c1019a) (w 0x2b9c0cf8021062e 0x9740e4419f8f4e 0x15b468041c1833e 0xd460a8033096a)))) (q (q (q (w 0x56c0e083250c12 0x6b4573819f037a 0x281c2f589c882b7 0x5cc350419f8572) (w 0x6240cf8173982a 0xba430c8bbf009e 0x193430e8021062e 0x1920cfc15b0c42)) (q (w 0x19340cf803308ce 0xc920cfc15b0c42 0x188432683010e0e 0x67c30e802102b6) (w 0x8418b82e902e6 0x18640c441738c3a 0x1724648417382e6 0x249c36786e50c32))) (q (q (w 0xd460a818d153e 0x19340de82970006 0x94c18b815b0c42 0x18740108173011a) (w 0x8c0668a5e82b7 0x187401086190312 0x82066cae702b6 0x27a0adc61d1a6e)) (q (w 0x5ce03084b10066 0x152a0adc15b1155 0x1e9c053418985a2 0x6365c188510c9a) (w 0x12c405340a98152 0x186c660419f80c2 0xffc04b8ce8835b 0x70629883e1037b))))) (q (q (q (q (w 0x7020e7ccbd033d 0x24e439683c906f2 0xa20e0c68d0d22 0x5c05682f706fa) (w 0x1ea430e82690f56 0x6f4298872d0d8a 0x5e45b87c906f2 0x17fc17b83fd183d)) (q (w 0x2a2c13282690f56 0x1e0c3c386c50f52 0xb2c44687c9002e 0x3cc06e80d901f2) (w 0x5e45b84970382 0x17fc2df8ac108d9 0x1ea449c82650c7e 0xf8439687290d8a))) (q (q (w 0x15e445b8497002e 0x6dc03840178bc6 0xf2431f84210b3a 0x186c49c834d119e) (w 0x153429687290e66 0x1f240d6846109ae 0xd6c06088b7092e 0x223400b80b908c6)) (q (w 0x219c6318c170596 0x263c147822f056e 0x2a425a8061161a 0x1344288579113a) (w 0x2db439e4029839e 0x2e4230802909ae 0x22dc60b8497002e 0xadc117886718c6)))) (q (q (q (w 0x263c5868061051e 0x1342bc889d096a 0x5e05481cf10a2 0x5c46489d91031) (w 0xa425a88288053 0x5e0cf80171192 0x5c014c6190165 0x22746638017013e)) (q (w 0x227465e890880c3 0x1860308b4d10a2 0x27e01283790175 0x7ac22980ed0685) (w 0x171c18f868702b2 0x3640f080bb0396 0x2a603884c106fe 0x9b4228835f00f9))) (q (q (w 0x1c643d4893f0f06 0xa406d805e80fb 0x19344af405f8c3a 0x2ce030818d015b) (w 0x12cc433896502e5 0x15421b883100c2 0xcc09f8d471156 0xc444c14061802e)) (q (w 0xfe44e380d318f2 0x15421b807d0566 0x22dc019813f1a8e 0x5c45580611892) (w 0x1412030c8c91032 0x56c02a8d47027e 0x18406488671156 0x185c00bc0b3002e)))))) (q (q (q (q (q (w 0x136439d876c80c3 0xacc3f840b38892 0x20458040c18a16 0x49c01940d98042) (w 0x283c1408b4681db 0xfa07cc25d09d6 0xfe3d0886f0346 0x6a43c0853501ad)) (q (w 0x13ac224826b007e 0xaec24484b3086e 0x15422480c9127a 0x214c04d8a58807f) (w 0xfc326409b8a16 0x13ac310809b0ad6 0x24a453a403f80aa 0xccc43b409b8fe2))) (q (q (w 0x1fa04dc4eb0136 0x22cc43787f10b4a 0x324048407f8136 0x49c0668bff00fe) (w 0xfc019861d0042 0x247c68e403f8892 0x97427580cd0fe2 0x130422480810f02)) (q (w 0x1fe01f8b350eea 0x1fe428580ed006d 0x84040878100fe 0xfa03fc03f0892) (w 0x1fc30e805501f2 0x2fc499865a807f 0x5ec2ec84bd0eea 0x4363802304ce)))) (q (q (q (w 0x1f46388a2d06ea 0x122c21a861d00aa 0x13ac064803d1302 0x1fe2a786210892) (w 0x24cc01580bf0cb5 0x5ec2ec844b097a 0x122c0c885a50eea 0xf4207805513f6)) (q (w 0x1fc05e80db0c3a 0x188422484eb019a 0x49c2a7803f0736 0x1fe30d8022807b) (w 0x10440c785450979 0x13ac08a84a1018a 0x252c37f824b086e 0xcc02a862101b6))) (q (q (w 0x186c133409b8892 0x1e0406bc971017f 0x13ac05f40ed89d6 0x1640de852e817f) (w 0x1a1c34d80ab020a 0x101c09885350176 0xde426484cb1952 0x1adc545863f0c86)) (q (w 0x1dd43b787791272 0xe6c2758021017e 0xcc02a850b086e 0xf404d85e30892) (w 0x1542858a2b007e 0x13ac224803d0066 0x28ac0768020807b 0x345a01fc4eb0a16))))) (q (q (q (q (w 0xcc30e8c930192 0x15204dc4490c52 0x1e044b8809b007e 0x6a443540ab89d6) (w 0x12745348662817f 0x2ac275850b017e 0x41c34d80ba817f 0xb5408b821701db)) (q (w 0x17fc21d82e905ae 0x35745f5844f08aa 0x2ac24e83630b4e 0x130430e8c5f0042) (w 0x2a2c3b786d30eea 0x2fc01b809b0ef2 0x21aa055c4eb007a 0x2ac30e80211326))) (q (q (w 0xdc04d877b069a 0xf601e84eb017e 0x26e03c8a7104cd 0x412055c61b040d) (w 0x215a05fc0a3022e 0x7142858bc914aa 0x32f401980f980aa 0x2a2c3ba84c10892)) (q (w 0x270c30841078ef2 0x45652a872d0982 0x4bc1bc82f3012d 0x130449c872b0236) (w 0x23140e2870b127e 0x10dc27581150f82 0x112401980550a16 0x170c3498bc8822b)))) (q (q (q (w 0x45444a889910ae 0x32f401980550a16 0x189431481f90e76 0x13ac15c8a5b020e) (w 0x1bda083c03d0892 0x45627582670c36 0x2a2c05681c901f1 0x4543ba87790982)) (q (w 0x2b62758621020e 0x8403c84eb192d 0x142c01b861d0c32 0x13ac30c809a806f) (w 0x188465e803702f2 0xe5a01bc03d015a 0x1542858a5b0326 0x2b415b80370066))) (q (q (w 0xde01e844909d6 0x25ec069807d0125 0xf427581490622 0xcc4fd8055019a) (w 0xacc1db848b0892 0x33427583b70916 0x2c44bd409b806e 0xadc32183b10622)) (q (w 0x112404d803d019a 0x18645e740ad806e 0x9e405c8451071e 0x25c4312862905c2) (w 0x2b43c187810982 0x112427580db161e 0x4f401b803d0c42 0x103a04dc03d0136)))))))) (q (q (q (q (q (w 0x44c25b805f0666 0x26c310864d0c12 0x11242758037019a 0x840148002806f) (w 0x1124019861d0192 0xfc31f4029806e 0x28540c3405f8a16 0x2964395872912e2)) (q (w 0x142c21b80370bc6 0x153c275802900aa 0xa402a803f004a 0x26e5458a58806f) (w 0x173c04f40ad8ef2 0x1cc285805f007e 0x2b427a8cfd19ce 0x13ac519879d10be))) (q (q (w 0xdc01480550a16 0x2bec27580d6806f 0xadc4ea850b09d6 0x142c5158021006e) (w 0xf4275802900aa 0xde5ff852c8053 0x1fe201ec0df0781 0xc04089d90f02)) (q (w 0x6a01fc25d058a 0x3bc30d802302ce 0x19344ec860f051e 0x6a02fc6210c12) (w 0x8430d80230a8e 0xbe402f80cd007e 0x1884304864d13b2 0x21b42198138807f)))) (q (q (q (w 0xa44ec803f0066 0x944082403f85f2 0x47c26580bf06ee 0xbe404f80990d36) (w 0x1adc321832106f2 0x230a02fca0f0ede 0xaaa040c12f0b96 0x41413084cd02da)) (q (w 0xbe402f800b049e 0x1dd436286430642 0x1de4545876f0d6e 0x2e04f869b141e) (w 0x8c3cb81750a99 0x29ac29781bd073a 0x2c02b80590106 0xa4c04080970d76))) (q (q (w 0xc841bc82f91692 0x1dd439c863f0c86 0x1dec1a687791516 0x191c02a861b141e) (w 0x97401f80030042 0x1d9c54582f280af 0xf0c27084c88103 0x245c36589548133)) (q (w 0x17a056c29b063a 0x132453b8117080e 0x9a42ff824f0996 0x9e17c8185004e) (w 0x28d453b85cb00bd 0x2734013405f85f2 0x185c1e84027941e 0xee4250887b002a))))) (q (q (q (w 0x21b401988710052 0x35e00a86fe8163 0x214c06b803f10f5 0x2c41868cdf096a) (w 0x35e30d80648163 0x355c52c861d0771 0x11fc372872d0a0e 0xe6c259838d034e)) (q (w 0x21b405881ab0f42 0x317c56540f984ba 0x24d41dc861d10d2 0x3e4435842906c6) (w 0x42443684a1018a 0x30c30040f98bc6 0x2c42f180f910a6 0x3845ee801a81f3))) (q (q (w 0x21ec014886d0162 0x38607c8877002a 0x21b4310864d1619 0x3e62f186010052) (w 0xd0417281ed0151 0xf8433683fd03c2 0x1ea4545834d0126 0x1e0c3c287870f12)) (q (w 0x21a462f847306fe 0x1e84436891f0c2e 0x3844378497011a 0x1972054c0f910f6) (w 0x185c082c86918be 0x21ac0548cdf10a6 0x21bc07c887b0ae2 0xa981c2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,188421),(1,12080971835),(2,264945465421637342525537837060),(3,1116994974384062515),(4,594275900520812463073471717431),(5,4259612492713908204565092523912221279417237508),(7,229256563482677),(8,963871487609323683),(9,139101912670389),(10,16980582641),(11,16913473660),(12,13825851550),(13,75264524655613617137229878),(14,1891580571093024821),(15,981886984288174235),(16,16711630906),(17,15704498285),(18,25636331551),(19,63477654821966019381840253306248921092),(20,16711131221),(23,11953868503918762827842),(24,4612172457768370216980),(25,136904634491092),(26,1121528813870030973),(27,1585384730806435932),(28,138551887888505),(29,1711484419116605548),(30,409875950441316407),(31,9187514495380250140725),(32,136903023509662),(33,14057535996726939729976),(34,25300787262),(35,7896044233146017497174),(37,841892324332728440209507942404),(38,1376393),(39,1638537),(40,614054530138126393590352691218),(41,1720492717614415931),(42,16711893082),(43,7748497032255780602428309962981429),(45,126456051449897),(46,11806479223653893865517),(47,4259612492049557882949544927378590887085047812),(48,16711639164),(49,210014103625815),(50,1121524965579645097),(53,13691617436),(54,1139543212782493909),(55,114852565049366585052217348),(56,1747438439814627332),(57,1769956437951479812),(58,1783467236833591300),(59,9298280536464650838185),(60,136905305702511),(61,66527836168248),(62,849255280101142597879403814994),(63,12550381677),(64,207264116572191),(65,96725281694003296756662312),(66,959373385405841557),(67,409875950441381950),(68,9150625514134081011862),(70,117659958763574),(72,117659959459892),(73,188022327517206),(74,1823999633479925764),(75,213860246470686),(76,104576031423285595912945741),(77,235851553144917),(78,1121528264315855017),(79,1765621066959118414),(80,1139547609352544425),(82,7932973750639003910292),(83,138552827887740),(84,1121496374115704886),(85,136904969715880),(86,66526695096375),(87,129660319644891343849947155),(88,1121522763267645494),(89,109957270380599),(90,1121528813870031017),(91,873787398487720084),(93,215509513912350),(94,8855274924975223193692),(95,1270046982769172501),(96,414381199403212855),(97,9187559539625948684469),(99,441404446032224311),(100,1121528813870284981),(102,136903559979103),(103,990910679573143747),(104,22972025741072761161400324),(107,1121523315506634921),(108,1121498570186014773),(109,76171514195250817655021736),(112,1121514516930437174),(113,794832768786544467825440251954),(114,968380584794800279),(116,8523364153085176234147),(117,1787965338231652356),(118,27203708840586732533669906),(119,616566985277810478990073602173),(122,1769950939722170372),(123,34155142983842989261160452),(130,837769592087953461),(132,1121528263040737449),(133,873801142920011931),(134,1769965786551910404),(136,68725651497019),(140,255041944849009797557095907332),(145,9445818464105196486832),(146,693321685749619748065616789512),(147,136904701567177),(148,563010433809367093),(149,1035947775290556499),(150,11216165393946259079212),(151,25636429903),(154,14094852751771008909343),(155,14094708618988599263263),(157,100616455331999),(158,127005875413161),(160,131955757621337),(162,29622040279827086118936626),(163,1040451924875976905),(166,97318457409704),(168,562164749229097570219685738814962668101636),(169,57491017589530227767376192838092308498),(174,131405465510039),(175,138553297944749),(176,563016481123246136),(178,8781713157804114108586),(179,65289926922151001349087285),(180,106393368233332969252257878),(184,16644964520),(189,4612172458870298001482),(190,846777897163497635),(193,1040449725718405215),(195,8376912496917237589239450678476830),(196,391845606932799510),(197,131955757547575),(203,1085494517078212766),(205,12215287865),(210,13909408043658937589764),(212,25636331575),(215,193519952715849),(216,23576857594774246886965252),(217,3468384250458863525943),(218,396364600662540310),(219,213862461562910),(225,68726859595867),(230,136354945728601),(232,225328059175747842285173432324),(233,115456548321307236879417374),(234,264946674236744958718098243588),(238,114852564977291948114411524),(244,1751948089373245444),(247,114859537981652103437107245),(248,1751961284318208030),(250,1085494518219448521),(251,264946674236686412472698241028),(253,131955623100457),(255,1071983718196240553),(256,1135044011402649781),(257,62128514359337),(258,9445818464105330491560),(259,136901681381544),(260,1039901975123030333374746402820),(262,1342104578082299938),(263,11437233557518980358191),(264,1585335794418778192),(266,846820508001493831601179213879),(268,1720437187243892823),(269,14094708618988599263279),(272,1752110268949422126),(273,1080962871514791977),(274,11438017271274445127782),(275,15503581355),(276,1121513418693992629),(277,1053968770869878868),(278,16644964472),(279,42706337997298490546771179006967865480),(282,1441214006924075055),(283,222852178285389729306398310404),(284,7017946483096730252800011519868932),(285,76170370371003156592574520),(286,562999985160257591),(287,11216124826914795126824),(288,1720507014487425118),(291,106394327599180620262785112),(292,1585318751988547669),(298,14020660539472852377660),(299,51683221241915),(307,208922913775708),(315,11438062307270449823803),(318,1387177408398270500),(319,23690199102),(322,72544183207936093340794964),(330,139102851383354),(334,1085494518219202718),(335,11216124833512066236456),(339,409858356107690022),(343,175926021677109),(345,210562785706072),(351,1121515618656297053),(353,139104396091548),(356,126456320434234),(359,25637544030),(361,23576857662336488708489220),(364,68725651234872),(365,846777347407716521),(373,1040451375120163017),(374,12544866943991743733845),(375,8117540287062723698850),(376,179775386009630),(377,193520221224991),(378,13023815695588878073876),(383,208915598319661),(384,1121528813870047413),(389,12617996333166656790595),(391,138552223965364),(394,990909579322933343),(402,117659824545844),(403,3468397761807501451293),(404,76171514096173275925807300),(411,68727597621333),(421,1459212463790161989),(422,3547457),(426,206716306907192),(430,1135044011402633385),(432,38884584360820045912224699619167862866),(435,12027736546106405347394),(436,1040444227354910856),(438,1711496515489841277),(440,112163609419970),(444,25636356143),(447,48384350765087),(449,3129375),(453,11806952137355204919398),(459,131956832010312),(460,210563389603890),(463,193521362075725),(464,127006882062499),(465,9187559539625948520616),(466,616563962446631010063885967529),(472,9187518997881305866403),(478,8855410045063773323400),(480,409875950441316374),(485,209465354444888),(487,77380144848957965541441710),(492,3320792278522405650501),(495,1585318751787130949),(496,193520355442765),(497,8117540287063193460908),(500,229256563884091),(501,767592345487607844760214749240),(504,963872587053187123),(505,4464535452585155821623),(506,139103053717676),(510,12988048107348435812431),(513,50031738880041),(514,12618117933655399260215),(517,7748727318113728172128992693387330),(518,4612149939222692421705),(519,9298239996921313132656),(525,72544367774506058138288291),(531,170986541858910),(533,12396716465226540220488),(534,12618253041643951898694),(537,119860995285076),(540,132507192058014),(563,1085496718316200105),(568,16644735065),(573,1080980466922553433),(574,136353804779609),(583,1080981572541161561),(588,1040450275608477894),(608,3449173),(627,68726725238839),(633,210012828524603),(650,12618036867212637823055),(652,210013633863759),(677,1396148323836420118),(687,1071983719337189542),(701,16980295775),(708,13893099706),(724,1117009269243183173),(728,9150409311109021220904),(733,1085498367918350385),(764,186923084324937),(774,9445854479708478570680),(794,1080973873812135988),(803,12080971833),(804,954862085438341181),(808,36573252940546272940818452),(814,47832917041205),(818,596758434193022724396086067374),(819,12544200349672563974164),(820,4612231006213263294520),(825,116561655308372),(831,3416427),(832,25636487227),(835,231453774987314),(840,3449113),(848,210013902397502),(850,5838954549),(853,3468384236713223028744),(856,3219755),(857,131955758268502),(859,3383643),(860,3416379),(864,1080980471285186672),(865,3416373),(866,3449141),(867,132506923622598),(869,4464539958933763620920),(871,3449143),(874,3416411),(877,229254751731762),(884,25636331579),(887,3252549),(888,3187015),(893,115463853794963155640057911),(894,138555109474428),(900,968378385771577503),(909,1139543212782231701),(924,3449189),(925,14228717657),(931,131955623403604),(932,3481963),(936,193520355475543),(939,109963243364404),(940,175925887369257),(946,828761848514101396),(952,4612231013361833705528),(966,3383639),(967,12618036867212637823049),(968,229256563884123),(969,187475122028636),(970,1121517267924459716),(971,15705358435),(980,3449175),(983,1135009372893061174),(987,1117010367412379700),(991,16644751449),(993,29621892683356498305671218),(1000,3137817),(1004,12215189561),(1006,1121528262906282152),(1008,16644636761),(1012,131956831748198),(1020,210019204644958),(1024,25636356155),(1026,14462751801482010001480),(1034,7047484994707095077000),(1132,16644964582),(1133,136355549855864),(1139,208915598770229),(1140,208915598811189),(1141,210014103363639),(1143,3383607),(1150,131403384914083),(1153,16108011688),(1158,563010433741979690),(1159,563010433742094389),(1162,16644964552),(1163,210560637960248),(1170,968391031363518614),(1173,1040449725718405270),(1174,2892117),(1175,1387139475112869893),(1176,1387210943570026501),(1179,208915598630972),(1180,3383679),(1182,136903694655657),(1183,3416405),(1187,1040432131384615062),(1188,210564597612600),(1190,990910129817329860),(1191,463918595878494270),(1193,226507516215352),(1194,25636356151),(1196,125736255201669285199405106),(1197,25636331582),(1200,140754200223957),(1202,136903694672053),(1203,1121523313090568342),(1204,136903627808952),(1207,562999985361608760),(1208,3416445),(1209,116560447045689),(1211,990910679573176515),(1212,208915598639163),(1213,1121500773102297238),(1218,563010433809350718),(1220,1860035030454779983),(1223,136903493492920),(1226,25636233278),(1229,3449209),(1232,1121514519010910377),(1233,3514649),(1236,11806753976772442693684),(1237,3416421),(1238,210030343946319),(1241,1080966173539803194),(1244,210014305083451),(1247,25233924152),(1250,130857387614409),(1251,25636298814),(1252,130857387352233),(1256,208915598770235),(1259,132506655056079),(1260,136903694672041),(1261,828762948092846230),(1263,12618072894360322195535),(1265,130857387548873),(1267,139104864895071),(1269,15436677288),(1270,16107765928),(1271,10330573038180490354708),(1274,102266796671027),(1277,119861130461267),(1279,8892371097102147149992),(1280,1724912746170343477),(1285,51681207738421),(1287,208915598639157),(1291,117660227199034),(1295,563009333357953084),(1297,25233924184),(1301,68725785722939),(1302,1540281106246066198),(1305,8389304373),(1306,68726725263419),(1312,25233924181),(1314,109963243298868),(1315,563010433742258268),(1316,1071983718196240547),(1321,4058725100662133604402),(1324,193520355475541),(1325,136903627710648),(1327,68726859595835),(1328,1121522764475736245),(1331,11806479191216354689072),(1333,563001636642553916),(1339,563010432869826620),(1348,563012083009699932),(1349,3514721),(1351,130857387237539),(1355,1040453574143418569),(1357,193520355475529),(1360,1053944575775555645),(1362,8120926299),(1363,136355549446196),(1366,1891580569281298461),(1369,131955623256148),(1374,210013902397531),(1375,208915598770267),(1377,15503056967),(1381,46733405413429),(1383,1540281106246066246),(1387,208915598319645),(1388,210014103330863),(1391,175926021685301),(1394,712759),(1395,14631485535),(1396,229256563925051),(1397,981902380738797652),(1398,126458199302230),(1399,47832917049397),(1400,208915598581813),(1401,126458065084500),(1408,27918057531),(1409,15436415097),(1414,140754200207561),(1417,175929444237353),(1419,12987070829527898366025),(1423,1053968768722395188),(1424,1711436585126027349),(1429,6107390005),(1430,1720475125294022708),(1431,116561655693396),(1439,100066162565269),(1442,136355146301539),(1445,13423149177),(1450,792373507637284016428989906984),(1454,12765570287405265018909),(1455,1053968770064572488),(1456,68726724976696),(1459,153937533927429),(1461,1117021365884354671),(1463,209463274078296),(1465,12396757014665818128460),(1469,130857387352239),(1470,130857387614403),(1472,2892123),(1475,544985588529872952),(1478,12544200351321898524740),(1479,175925887459384),(1481,98967321714740),(1482,11584834534455803854867),(1484,9150431837357589463204),(1486,208915598368797),(1487,175930249535529),(1492,175929444253737),(1493,1076488969238864046),(1494,12765570287955625025562),(1497,132506923622566),(1499,990910129817362633),(1502,229253677752355),(1503,1121513418693992617),(1509,1891580567133552693),(1510,208915598639149),(1514,1040435979809628329),(1518,1085496718316462281),(1520,1441220604396503093),(1521,563016480049528885),(1526,623996741834678803559212351544),(1529,1540297599121809478),(1530,1396146674501828639),(1531,102766738411480520912969796),(1533,138554572243065),(1535,14363033689),(1537,210012828524606),(1543,138555110064252),(1544,136353804124255),(1546,126458199326815),(1547,138552827412575),(1551,58488303677171234026572394923099914244),(1559,131956831207465),(1562,1711499815500619836),(1563,131953878573114),(1566,8633913964753822015549),(1567,4058770143806306730046),(1570,1414164371814653978),(1571,1080990368634830932),(1575,1135024762164027481),(1579,170981641928745),(1580,210021083725934),(1583,12483739711),(1584,1711496513744511068),(1586,128655343566911),(1587,138550948364351),(1589,954863182198333499),(1590,1720503714878799978),(1594,131955758006358),(1595,138553901154425),(1596,138550679928895),(1598,1085494517615059102),(1599,14094393462680987287646),(1600,9150404815209196961940),(1602,117660227199039),(1603,126456320278591),(1604,1135023666812919866),(1606,1720503715952541790),(1607,109963645616191),(1609,102266662002749),(1616,1035927976698961979),(1622,100066833342518),(1626,136351656640575),(1627,1720507014755827806),(1628,116561655308377),(1630,136904701305001),(1631,846777347407683732),(1634,954863184950042678),(1637,6288071919930440816244659912687672),(1638,954873079749312593),(1639,1116991672023973949),(1647,1121513418693976233),(1651,25502392365),(1653,1720477324317278260),(1656,9150512907099087233144),(1659,1135043461243666541),(1662,25502392397),(1666,126457259958374),(1667,208915598770253),(1668,481941789138714680),(1672,1040442578087477443),(1673,109963646017594),(1675,1711499812279394396),(1676,1080962874132111419),(1683,1053959967998795862),(1684,11806871069256799731771),(1688,127005942538409),(1699,138553096568925),(1701,1585318751988547613),(1710,210019204644974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474192 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137402a80d70209 0x21ec42982f914d6 0x2a443b8015016a 0x384046886f092e) (w 0xd4055408d8162 0x21ec014886d0036 0x32b200dc08d002a 0x6e00d8877011a)) (q (w 0x2a65d482c71625 0x23441e801b00b5 0xb7c11381e28037 0x22ac5f188a880b7) (w 0x211c23388b8811b 0x15445f85770ac6 0x15d444940ab90e2 0xb8c15289168163))) (q (q (w 0x28c08b80ec816b 0xb5462282170266 0x1b8c36286b904c6 0x35e171824d0dca) (w 0x38602a84ab117d 0x1b6a076c97705dd 0x8c4e840f98882 0x33e06782ee820b)) (q (w 0x65a083c4ad13dd 0xbc41b341138726 0x24e4037863e822b 0x1be3b0875f12e2) (w 0x1be03785110175 0x2002017c3df005d 0x45e18b89170d96 0x158c45c8a970161)))) (q (q (q (w 0x84c05d810d1142 0x24e41a686810686 0x14a4302875f0ed2 0x141c57385130a22) (w 0x45c17283170f6a 0x26fa058c055117e 0x190c3c1810d9336 0x15445f83170162)) (q (w 0x3dc35d812c8163 0xb94173821303e2 0x1ed45c783430a66 0x2a2c0588081062e) (w 0x1a043b4834d0ece 0x18143af89391002 0x22fc2558055117e 0x15445f82b100aa))) (q (q (w 0x10ac083823e8163 0x47409085330bca 0x1b74380830300b2 0x84c0f881f30d76) (w 0x2a2c1a68343067e 0x18143b387691346 0xac4255825d0c42 0x341a02cc055117e)) (q (w 0x84c07bc1dd073e 0xbec545834d0686 0x19a402187670ed2 0xac425587b50c0a) (w 0x2302021c055117e 0x19044ca804300b2 0x10e1c180b10c86 0x1c202cc0b10529))))) (q (q (q (q (w 0x3dc55680b187c2 0xd344d6805d012e 0x1da44cd89711516 0x230430287610ece) (w 0xe0c021831f00b2 0xac425587b51272 0xac44a98055117e 0x10e02a88bf0956)) (q (w 0x17608c825101f1 0x1cc1c1831f00dd 0x266c2d189391796 0x1dc427884ef0ebe) (w 0xbe41528be30c0a 0x22fc3da80e100df 0x217402c88c100aa 0x2b405540f78086))) (q (q (w 0x22ec2b788bd05f2 0x217402c88c101ee 0x2ae02a88bf0086 0x230405580e117c5) (w 0x22fc021885d00b2 0x1cc402404380aa 0x914105405583e6 0xf1c1e180d080b3)) (q (w 0x346010888a8157 0x182415c84b513d9 0xb413440e18c16 0x146404f402b8056) (w 0x2f3417e80730566 0x12245b78cfd0c52 0xae445184330c1e 0x18746a387ad0086)))) (q (q (q (w 0xae469880170052 0x2b0c31f402d8c2e 0x1ca43d48939159e 0x5ac07a40f78e5a) (w 0x9c04f80fd078e 0x172c00584cb0992 0x1dbc53b89390d6e 0x2a2450782f90542)) (q (w 0xd41158a468017 0x351c142800b10b2 0x229442187ad0086 0x5c0148aeb13f6) (w 0xb1430e802d0c2e 0xd455e88a28017 0xbe439488591272 0xa439d8a6b0a5a))) (q (q (w 0x25943248a76805b 0xb409384b30456 0xa44528a89114e 0xa40218d470866) (w 0x185c30e800b002e 0x1934070400b8c36 0x18840058301005b 0x2c310802c813f)) (q (w 0x16e187805a805b 0x2c3ca832902be 0xdc4034805a81c3 0x15640d0810b01c2) (w 0x25844b4822f053a 0x2c65e804d0962 0x44c020405b96fa 0x25a4197832d0506)))))) (q (q (q (q (q (w 0x155424c40418016 0x16c21c85d70e12 0x10600584b10082 0x211402f84971a95) (w 0x13740ba816f1096 0x137417c802b004e 0x9c3a8885a804f 0x1adc49c864709ba)) (q (w 0x32f402080cd004f 0x1dbc3ba86c5005a 0x188455f87791516 0x186c021807f013e) (w 0x349c094885a8057 0x2a2c013402d915e 0x1dd43b787790d8a 0x25ec14482b9157e))) (q (q (w 0x15a013c0cd0046 0xb458f8a2d0912 0xb602184dd0c7e 0xadc4c78a9b16bd) (w 0x1ea4545802d0083 0x9c3ba877901a6 0x190c18884dd0c4a 0x33401180430c7e)) (q (w 0x9c3c88780804f 0x2c7a013c0230086 0x137431f80570082 0x8c3c887810e56) (w 0x9c258850b0086 0xac021800b0c36 0x5c00a89028017 0x18740058060804f)))) (q (q (q (w 0x2fc18d8ade8017 0x5541a880eb0d3a 0x166c273402b8146 0x1874021800b0036) (w 0xb6030861b114a 0xb6016802900c1 0x5c021802309cd 0x186c005801b0c2e)) (q (w 0x1e42020c61b00ca 0x142c65b87810046 0x5c00580350c36 0x187402140578c2e) (w 0x27b202bc05700b7 0x196093805f8082 0xbe4018802b04f9 0x132c125892f0d0e))) (q (q (w 0x5ec36286b71726 0x10f43ba876f0dc6 0x31d455f84dd0f22 0x2c00d82c5081e) (w 0x5c06680570082 0x17c4c7828f00ca 0x185c30e8043005a 0xc658689ec8057)) (q (w 0xac00a84dd002d 0x2c0d4801a8083 0x104312876f1272 0x16c0158015002e) (w 0xac01180608057 0x2c7c0e1402b8c36 0x12c430d801b02ce 0x66c02d802b0016))))) (q (q (q (q (w 0x8c258800b127a 0xb430d80a1002e 0xb40158902805b 0x6c273805a805b) (w 0x5c020c0230016 0xb630d802d002a 0x22bc0058ae50035 0x6a015c02b005a)) (q (w 0x1584016800b0316 0x186c020400b8056 0x2e0058015002e 0x2aca013c029004d) (w 0x1864021402b802a 0x106156884c805b 0x6c2a580df07d5 0x21a02bc00b0042))) (q (q (w 0x2c103405f86f6 0x19630a804280c3 0x1a600588010041 0x5401ac035002d) (w 0x8421e81b280ff 0x2c287801b0086 0xadc18087dc810f 0x21e24b8087197a)) (q (w 0x27430a864d0061 0xc603f80870c32 0xadc00d80df0311 0x21e0058021051e) (w 0x1dc06d864d0c19 0xc4064808708d2 0x3332043c61500ef 0x27e298852d09b2)))) (q (q (q (w 0x2eb41b180a91081 0x130436a834d17ee 0x14b4396872b0e66 0x12dc49e8b2f09b2) (w 0x8404380430a1e 0x11a40188bff0016 0x143c07b82488147 0x10c234803117fe)) (q (w 0x80c42140a9810e 0x6cc00d82b7074a 0x2c01080a30152 0x21c4fd80430a1e) (w 0x28e234803117fe 0xbb405c83a50ec9 0xec439684c10cce 0x136400d8a59056e))) (q (q (w 0x8405188a70012 0x27ec021850f0016 0xc45ff8015010e 0x1932004c07708d2) (w 0x2444f8b0d00fe 0x30a018c0170052 0xb62018c03100fe 0x843268609057e)) (q (w 0x8ea03bc0170016 0xa4005802118d6 0x1f6403b4087802e 0xd41004077806a) (w 0x28c1ae80768147 0x142c05e4035806a 0x1de005804309ba 0x12a40b48ae90e55))))))) (q (q (q (q (q (q (w 0x2244066807f1166 0x8400b8031006a 0x2722018c0090016 0x5435940358b7e) (w 0xb4a03fc0090062 0xf8411a8b8f0846 0x2a2c1a68bf50a62 0x1e0c3c387890d9e)) (q (w 0x15ec051c29912aa 0x1fc1d2801b07e2 0x1ec415d893d0912 0x54459800b0042) (w 0x162a03fc0090062 0x31d2054c58d03aa 0x24018801500fe 0x28400a83a28013))) (q (q (w 0x27a03fc0090062 0x23ac28587871516 0x2c0108cbd0036 0x54061807f0e76) (w 0xc430a80430012 0xc400a80c313da 0xe8c004407f8012 0x19205ec031002a)) (q (w 0x2f465e801b0166 0x1fc00480c3114e 0x49205ec031002a 0x82412b869109ae) (w 0x232c201850b0466 0x12430a80430c26 0x2f40508041109a 0x1f0406188990952)))) (q (q (q (w 0x54005802100fe 0x1332004c0090062 0x1e2020c23909b6 0xc400480150c26) (w 0xc621380568013 0xc202bc00914c1 0xb2018c00b0fb2 0x1a43c08971126e)) (q (w 0x8400b82e9019a 0x184c02b89690016 0x186403b801680af 0x8a402b40698c26) (w 0x1f6411e804280ef 0x2c00b80210036 0x1a400a861900ff 0x15e02b8cdf00ee))) (q (q (w 0xc600b80cd0061 0x2a2c5ff80cd0a59 0x2c01089790ef2 0x1a600b8d4714b6) (w 0x2402b80330c26 0xacc1204077856e 0x10c285873b0016 0x9fc04f40bd8066)) (q (w 0x1cec26c88a7062e 0x2c01080bd0a16 0x15c04fc0330086 0x29aa05ec0770012) (w 0x5c6a382e90a16 0x1dc39d80bd002a 0x2402b80330086 0x25ca03bc00b0042))))) (q (q (q (q (w 0x21e00b80870052 0x1dc0438015188d 0x2f602b80090066 0x1dc05e80b30035) (w 0x2402b80330086 0x1f429a82148167 0x2ffc57380c715da 0x25cc26c843714b6)) (q (w 0x10c0058021051e 0xcc05980770036 0x6a03ec00900ae 0x136400580210182) (w 0x15c019804300ee 0x332a05ec4a10012 0x12cc49e884318ae 0x31ac5798145113e))) (q (q (w 0x1f405e88a3114e 0x94c04380150166 0xcc02180770036 0x24005802100ae) (w 0x240c00a807e80af 0xd8203bc4bf0012 0x296c24489fb15d6 0x1dc15d8cdf127a)) (q (w 0x12fc02b80090016 0x337c015806880ef 0xae03b82b7097e 0x210c034801503f5) (w 0x1dc0158229056e 0xfa44ac402b897e 0x6c62f803104a6 0x263c011828f056e)))) (q (q (q (w 0x185466f84b5002e 0x2400580210066 0x24013403180ae 0x9e01880430056) (w 0x9c15d8a5b00a5 0x6c12986870f06 0x243cb800b0042 0x5c00a8079086e)) (q (w 0xc4021802b0052 0x26c3c3402780ae 0x296c573824100a7 0x10c26c80090016) (w 0xadc0148017002a 0xc4021802b004e 0x2400a87e8804f 0xa44c788a28057))) (q (q (w 0xadc004802b002e 0x23142cb81508057 0x296400a872900f2 0x3054021806909b2) (w 0x296c01988a30256 0x8415b802b19be 0x230c3dc87970016 0xae0048057004e)) (q (w 0xcc09587c3115d 0x94c15d8cdf14b6 0x2d82018c00b0042 0x30bc00a80170046) (w 0x328414c80311092 0x1e5c013802b0036 0x15c004800b0042 0xae00489eb004f)))))) (q (q (q (q (q (w 0x3345738615002d 0x1acc3c782468063 0x27402183970952 0x2a2c3c187a9004e) (w 0xac0188c8d0f0e 0x1a602b80090016 0x5400b80231469 0x2c010803100d2)) (q (w 0x10cc515405780ae 0x5c15f80330052 0x8400a893d1342 0x15c01580090016) (w 0x1de4b4809e80d3 0x2401382bb00ae 0x10a004c02b00d2 0x840198d470222))) (q (q (w 0x9e00a80170016 0x2c02015c00900c1 0x2c06c4057801e 0xb5c58b823680c3) (w 0x2a2c06e8b9d03de 0x11040da89710d72 0x1e043c3840d0bfe 0x33ac18b894f06f6)) (q (w 0x1e7442f885710b6 0x122425880cd00c2 0x324c01089d9177e 0x186004800b002e) (w 0x8406680570121 0x26a202bc0090016 0x15c25880e3007e 0x18400d89f50336)))) (q (q (q (w 0x5c00480270056 0x15a013c00b002a 0x2c00a801701de 0x34a2013c027197a) (w 0x216400783170dc6 0x2c0108009004e 0xc00a80170052 0x5600580210012)) (q (w 0x1972013c1d10081 0x2c01088af190e 0x217c0158cbd0053 0xfe0158cbd0012) (w 0x844488c8f0cb9 0xac5df85690016 0xc5c5774057807e 0x8402b8d191166))) (q (q (w 0x18d400a80090016 0x240158bbf007e 0x136452c403f802a 0x34c4b380330086) (w 0x1e1c3d48a8b0126 0x8440080030f06 0x216c01f88590016 0xaa02bc009064a)) (q (w 0xe64014402b997a 0x15c1268ae71002 0x84015803313f6 0x1da014c03f0016) (w 0xa415c802b002a 0xa015c02b13d6 0xa401584b313b2 0xa6004800b0042))))) (q (q (q (q (w 0x170c29a843714a5 0x1e241a6838b1a52 0xcc021850b18fe 0xa40108c5f13ea) (w 0x5400580090d82 0x54084402b824e 0x2c01080030056 0x3c4ac40038012)) (q (w 0x244fa80a1002e 0x2c01083130962 0x27b4014801b0522 0x88a00bc003002a) (w 0x215c41d8009002a 0x5c08480090006 0x35c3404017802a 0x2cac5008a8b035e))) (q (q (w 0x34a417186e70146 0x1cec42c87ad111e 0x54360819b1596 0x27d4001801718be) (w 0x8400480290036 0x543608a450016 0x2c0048003002e 0xa400480910007)) (q (w 0x2c3528020802b 0x2c0234015802a 0xc00a80290012 0x2aa001c0030062) (w 0x222c466810301fe 0x303a004c0030f8a 0xc37e400b8006 0x5e0018170802b)))) (q (q (q (w 0x21e200dc023157d 0x8600182b10532 0xc46a896f1115 0xae15889be8053) (w 0x14aa018c00308e1 0x1e440bd872b07ae 0xbf453540338b5a 0xe0c1bc8096807f)) (q (w 0x15e30d80d0808f 0xc45484eb1456 0x184285802c80c3 0x2362030c00311aa) (w 0xc46340698006 0x1e6001886480ef 0x22d203ec0031151 0xc25d407f8006))) (q (q (w 0x246001889a810f 0x192a049c00311a9 0xc468409b8006 0x27e0018878813b) (w 0x193a050c0031199 0xc3e240a38006 0x2f6001884e8167 0x279a05fc0030581)) (q (w 0xc3df40c18006 0x31e00187e08187 0x16c2064c0030f6d 0xc55340cd8006) (w 0x36e0018b9881b3 0x333a06ec00311b5 0xc65a40df8006 0x38e0018cf081c3)))))))) (q (q (q (q (q (q (q (w 0x2fb2075c00319ed 0xc2d440ef8006 0x3de00181cc81eb 0x245207cc00308f9) (w 0xc11640fd8006 0x41e0018b448207 0x222028c00300a1 0xc00340898006)) (q (w 0x4260018c80800f 0x3042085c00304a9 0xc04641198006 0xe0018b6a811b) (w 0xac429885bb0689 0x47662780928237 0x27208fc74700f9 0x13f45db412588f6))) (q (q (w 0x4a62558092824f 0x262095c5d713c5 0x40024099886e 0x160a382ea8003) (w 0x442096c2990479 0x13bc019411189ba 0x4c629180428067 0x10a099c4f90085)) (q (w 0x12fc1ea4043821e 0x4e625f83d2821f 0x149200fc4bf003d 0x30c296413f897e) (w 0xfe278803e828b 0x215a089c19d0225 0x181425380c9138a 0x24b452c40c980f2)))) (q (q (q (w 0x5262578460828f 0x54606882590011 0x6c20aac7810dd1 0x160c266810101fe) (w 0x9a07fc5cb0b9a 0x164426481d90886 0x17fc26382dc804f 0x132c0a88a5282b3)) (q (w 0x1ae40ac86d5058a 0x2aa0a8c50b062e 0x131416e825b04b2 0x161c0ac8b5d02a2) (w 0x2842cf85370166 0x1b5435c83170a16 0x2e3c1568b5482a3 0x10404a82cd0d7e))) (q (q (w 0x9c0eb81d909be 0x1e241a681510b22 0x165c29b80b30c8a 0x142c050859f0b3a) (w 0x9e33f86d5062e 0x40426885ff05b9 0x3fc26f80730176 0x172c2e685850b06)) (q (w 0x9c36a86b90a16 0x2842cf859d0166 0x342013c155062e 0x3ac01380958c2e) (w 0x3fe2b28076804f 0x9c03241018122 0x15e405e402781d6 0x5462bc809081d7))))) (q (q (q (q (w 0x10dc26c82f514b1 0x31f42af80e482ab 0x6742c480e702ba 0xc20accbd5128e) (w 0x6dc320415b8892 0x159c03b415f8706 0x5a6215852a82cf 0x11e49c8989008d)) (q (w 0x14b20a3c147089d 0xd620b5c4c91702 0xc5c04a416d8722 0x5ce02d80d082e3) (w 0x4d420589df05e1 0x10f424a806306f2 0x5e60168022826b 0x2820bdc4dd0059))) (q (q (w 0xb401341858c36 0x5f60be80848313 0x241738b9500a1 0x162c05980a9078a) (w 0x284013858d03ae 0xdac688405181a2 0x5c60b883c08317 0x636234806501f2)) (q (w 0x3fa066c5650199 0x205419a418f928e 0x63c07380cd050e 0x8415680bd051e) (w 0x64618482da831f 0x2440278617031d 0x6360c6804f80fe 0x4a008c1950021)))) (q (q (q (w 0x63e138846506de 0x1fc061817100c9 0x63c065806b024e 0x840c6819107ea) (w 0xab405e4171851e 0x17c032417182e2 0x2f44a3807701e2 0x840b880d3055a)) (q (w 0x13e18b804f0122 0x9c28a80010b1d 0x184c03283470142 0x251c03b8011010a) (w 0xfdc1df807f01a6 0x19fc5458531083e 0x1e0c3c087870f52 0x49c03f8119138e))) (q (q (w 0xfd4078804f062e 0x251c03b85350322 0xab405e817101a6 0xc1c068828f0042) (w 0x251c38d80688003 0xab405e817101a6 0x276c07640118042 0xa3c008800108b6)) (q (w 0x6441fa817101a6 0x601082ad017a 0x5c406989470201 0x4601082ad017a) (w 0x17e03382c300d1 0x6640dc842f0cc9 0xa2414580a30b12 0x4402f86170c76)))))) (q (q (q (q (q (w 0x251c000826f0c26 0x6441fa817101a6 0xa3c01082ad017a 0xc1c02780d08003) (w 0xfd40008271031e 0x8415680bd0322 0x32c1384001851e 0x644000801300d6)) (q (w 0x8414782ad017a 0xc5c1e040018562 0x55c16680408023 0xb9c10781f70b1e) (w 0x2fd45c7834305ca 0x19400380d1054e 0x1b5433f834d0c2e 0x1e0c3c087890d9e))) (q (q (w 0x2cc00085070c86 0x27c18e8107004e 0x6dc05840418142 0xb9c24080a90912) (w 0x2fd419f80d305ca 0x19fc545834d04f6 0x1e043c387890d9e 0x1c06887f90f06)) (q (w 0x430b80650182 0xc7408380270166 0x1e02080a1013e 0x27c0038ae500fd) (w 0x32fc07540078c26 0x1f4464640418122 0x574069855f01e6 0xa1c145817d0b12)))) (q (q (q (w 0x2e40d582b5019a 0x2f402486aa809f 0xc5c02080b9009e 0x430b80d10182) (w 0x10600380c70122 0x251c34889ef0179 0x118406987830172 0x19406880110dd2)) (q (w 0x3fc00380010c2e 0x244020807f010e 0x1ba40324011818e 0x3445c786e11272) (w 0x400882e1060e 0x111406a80ae8023 0x2ac004805104b6 0xb9c1e386b90cfe))) (q (q (w 0x1e1c05c814f03ce 0xf8c6848c3f0f02 0xc6468461019e 0x2cc0fa84af00ee) (w 0x34418b80a1004e 0x2e3c02a83428013 0xd341f083fd0a62 0x1e2419387a91516)) (q (w 0x271c21e87830f0e 0xc5c004807f0186 0x185c06880650182 0xe6c2f180b30002) (w 0x260818011020e 0x2f40a881f502cd 0xfd418482db0023 0x452020c0070012))))) (q (q (q (q (w 0x24e45678abd06f2 0x1ca41e383c50f52 0xdfc296816b0e5a 0x10403f80c3087a) (w 0x135c28581510736 0xb6c05e80a10266 0x2400383f50612 0xfd418482db002e)) (q (w 0x1e30980070012 0x1d7c49c8c5f12b5 0x185c03280c70c0a 0x2222004c0070002) (w 0x864444404184ee 0x145c601880118ca 0x22cc4dc88808093 0x3412024c0491162))) (q (q (w 0x1c5a58563027a 0x60408440098012 0x13e13a817f04ea 0x185c62f895b00c9) (w 0x1c511875f1272 0x4f403440518186 0xda409c4055802e 0xb3c2ac405f821e)) (q (w 0x21400f81a1062a 0x4f4026805f0316 0x7e49c80cb0256 0x7c6468c8512b5) (w 0x194302875f1272 0x24003800100aa 0x7e30b80510186 0x1d9c545850b0289)))) (q (q (q (w 0x135c09980518c0a 0x1c00080c3003e 0x17cc5d5847e803f 0x77c0e383b30756) (w 0xb0c122805902c6 0x5fc07480db00d2 0x49c03584af019e 0x32c004801f129a)) (q (w 0x1a41c68a4880ab 0x7d4581405f8836 0x15416d805f00cf 0x12bc00380cf02fe) (w 0x32c00f812700d6 0x1403440558012 0x4fc242405f8012 0xe14047808b167e))) (q (q (w 0x23f4257808503ca 0x91402c83cf0be2 0x18cc58181f50302 0x17c03681f50c2e) (w 0x7c093806b000e 0x15409980090196 0x19c25783bc80b3 0xb6c02a845d009a)) (q (w 0x7c093806b00b2 0x7e00380090196 0x156c47785630449 0x2fc30281bb0ebe) (w 0x142c31f404d8186 0x155c2df894900ab 0xea40268cbf1606 0x9c4230846504ea))))))) (q (q (q (q (q (q (w 0x406180650c2e 0x524004801f000e 0x142026c01f0012 0x135c00380010186) (w 0x4fa028c04d0266 0x120405b83890286 0x13c0bf80e5124a 0x12bc231836b04ea)) (q (w 0x13409983f500a2 0x7e3098009003e 0x2222026cc031165 0x16dc08d404f862e) (w 0x15402485bf0c7a 0xd343098939024e 0x1d9c3b480451516 0x1c00086050ebe))) (q (q (w 0x49c061830705c2 0x19400f80130012 0x1e0a08a228003 0x2642d851719d5) (w 0x4e3c1899b0055 0x15d442b8b2b10f9 0x7e000861700ca 0x40688b2b00f1)) (q (w 0x7e30b8065003e 0x54a022c53500b9 0x4d2006c00d069e 0x277c5de800d008a) (w 0x944408bf3087a 0x87431e86d51002 0x244ad80551262 0x1b0c49c878d00ca)))) (q (q (q (w 0x12ac30287610ebe 0xac430b801f0736 0x2f7442f40098002 0x2714164400d8ac6) (w 0x142c31f88010b7e 0x7c30b800900ca 0x142c50540098026 0x1e4068831700ca)) (q (w 0x630b80010012 0x21da004c2430245 0xa7c19f401f9392 0x3dc30240458686) (w 0x14610d81d28093 0xd3415885770089 0x57c35d85cd0ed2 0x29043af89390c82))) (q (q (w 0x15bc08f88cb009e 0x1902027c0010c2e 0x13c081405581c2 0x34c044404f8c26) (w 0x1663af88ef0a96 0x2dca02ec50b00c9 0x1d9c545853107c2 0x884380863f0b96)) (q (w 0x17e3af893906f2 0x2004000861710fd 0x5a2033c75f1272 0x24fc26c849f0bf2) (w 0x2643b38a8b0ec2 0x8842e5870100ce 0x1d8436a804f0bc6 0x1d7c49c83790c7e))))) (q (q (q (q (w 0x13642b1818680cf 0x403388a5086e 0x9402e804f0bc6 0xac3af893900ca) (w 0x14c4008094804b 0x403e84d90a16 0xe8407d80a48003 0x1b540b6838d175a)) (q (w 0x1cac1ad80f5077e 0x29640a3816b0172 0x1f426c843702aa 0x940008064809f) (w 0x961928b2c8003 0x21b2022c6bb0089 0x184c00040538352 0x136404081868003))) (q (q (w 0x24e402984370ac6 0x162029c6050ebe 0x3ba02cc3f30a0e 0x9a02ec8ab05f2) (w 0x401c40658c36 0x176000805c8073 0x31da00ac0010029 0x15c01340678002)) (q (w 0xcdc006885a80d3 0x443381610046 0x540d5804a801b 0x24fc006839b0f92) (w 0x1d9c4d187610d86 0x2bc2025c0010c0a 0x12c302876112e2 0x232006c031001a)))) (q (q (q (w 0x22ac42c805d02f6 0xac40188001001a 0x25c45788038801b 0x32e43ab86050ec2) (w 0x19ca025c2b1001a 0x1f2006c04b001a 0x3404980791466 0x12e06c800d8002)) (q (w 0x2a02ec00117f5 0x34005406b8002 0x1524328400b8002 0x15bc09280c50ee2) (w 0x12c158800b05f2 0x2e006811f001a 0x2e005800d0205 0x1dd42df899b0191))) (q (q (w 0x119c011801b0386 0x2152006c00110ce 0x1d844b8810500b6 0x20ec233800d0056) (w 0x443388630aee 0x4dc028400d8ade 0x60c012402b8646 0x215c009885312aa)) (q (w 0x36006800b0aea 0x1d84007861b107d 0x2d2c5ee884506aa 0x5401180170aee) (w 0x4343ba4013801a 0x4e0098015157e 0x7fc14683750859 0x16fc1888c79033a)))))) (q (q (q (q (q (w 0x10f428b80631806 0x96000878d1272 0x4a4467850700bd 0x15d444e8bdd152e) (w 0x234c3af8025116e 0x4a430240258002 0x4009800b004a 0xbe430d8c348027)) (q (w 0x12ac10840259112 0x16542ea85ef083e 0x9404d8abf0036 0x1d9c4b8800f1516) (w 0x4009800d0ec2 0xc2c0174013937e 0xf9403a850f0dde 0x7a436d401b8242))) (q (q (w 0x960b7854304be 0x15342fd85390815 0x33f403886f1004a 0x15dc3cc88450036) (w 0x1d7c3c689391356 0x48417f87671516 0x1d844b886270c4a 0x6e2ba84ab0c0a)) (q (w 0x5e400d81f51695 0x342a78449002a 0x6e00b800b0026 0x20044ca80d7067d) (w 0x319c17180b50d02 0x4c02d8001111a 0x4ec0a54025801a 0x10c0738131065e)))) (q (q (q (w 0x15d46478be0805f 0x8c313877b069a 0x1fe42338c6c8087 0x12ac4988a1700de) (w 0x1b0c007893900b6 0x12ac30287610ebe 0x266c00e404b83ea 0x119c62f80c70c0a)) (q (w 0x340258c930086 0x2400c401d8016 0x67401784390226 0x9402d801c8013) (w 0x7a009c01b0026 0x1ec5f185bf015a 0xbe400288b30956 0x4c07e800111a6))) (q (q (w 0x3600d800b001a 0x32009c5170809 0x137402d400d8ade 0x25c40078a0f110a) (w 0x26fa00cc0011192 0x158c42f80190ec2 0x4446400d801a 0x6e000889c8033)) (q (w 0x21ea00ec0010125 0x404d401f8002 0xbe00088ce804b 0x305a021c0011911) (w 0x408e404b8002 0x17e00087ae80a3 0x29a031c00118f1 0x4085406d8002))))) (q (q (q (q (w 0xa6000802880df 0x18203ac0010251 0x2b6404b40018002 0x2b5c0394061836e) (w 0xaba039c2ff19fa 0x7400783170dc6 0x18fc01a809e80f7 0x1ec034403592aa)) (q (w 0x1e403d805680d3 0x5dc0b781da8103 0xf6405d854d0d62 0x1a84487890d063e) (w 0x2040508003157a 0x1a447387750e72 0x37c03c844900f6 0x4bc2b28535003a))) (q (q (w 0x20a034c38300ee 0xd3417f80730d7a 0x1a43c0878912e2 0x1e405980770ace) (w 0x1a62f1801d01be 0x2b7a008c0350021 0x15e405e800901c2 0x141c2858a970122)) (q (w 0x239c3bd834d0022 0x1e403d80d100ca 0x26012801d01be 0x93c2c7820d0eb1) (w 0x15e42a682610696 0x1ac44e480bd02ea 0x172c0db80bb0dda 0xd3430d80a1020e)))) (q (q (q (w 0x1dec39c86c50e92 0x19447387750eee 0x18fc04f80d10b7e 0x4644aa880106f2) (w 0x1e422483830012 0x34034801d01be 0x61406840098016 0x1e044b8800f00de)) (q (w 0x7406f80790012 0x46401a4009801a 0x37400580fd000a 0x1dbc49c8573017a) (w 0x74004809d11d2 0xac4004c00d00f2 0x1e415180088017 0x45c16c40098016))) (q (q (w 0x2e03382c905d2 0x363d081a510ed 0x3312007c13d0011 0x2c133804300b2) (w 0x46302876112e2 0x2141d683a708c5 0x2dec0d08387040a 0x17542338bb30d8e)) (q (w 0x172c60f40358012 0x285c6738c5909de 0x189c550812113a2 0x2d9c01a8c610046) (w 0x25c449c89a31516 0x18143b0875f0ece 0x178c1cd81f50956 0xdb201ac0250016))))))))) (q (q (q (q (q (q (w 0x3dc302876112e2 0x592021c00b17ba 0x17bc0a6842f03fa 0x119c3638b7b0be2) (w 0xec2ca836d0baa 0x12ac302876112e2 0xd6012800b006a 0x1fe202cc1f50015)) (q (w 0x5e44e84069942e 0x24e43b0897112b6 0x317c25586050ebe 0x18143af893900d2) (w 0x16601a80590956 0x8c453340438086 0x2c1b685d50be2 0x1da41a68c5f004a))) (q (q (w 0x16543af893900d2 0x18143b089710076 0xd402c80430956 0x21fc279889e806b) (w 0x4c440403b89c6 0x26cc590401390d2 0x1bec006404390fe 0x1d844b8800b0086)) (q (w 0x363af88ef1272 0x1d7c3c681a50025 0xd400780168027 0x3dc00840178016) (w 0x1400540118016 0x2e1c3d88012800b 0x1c3af8939009a 0x1400b8c5f006a)))) (q (q (q (w 0x340244005805a 0x5c01a838d005a 0x1812006c0050016 0xec0164013891e) (w 0x1d7c4b889391a2e 0x1400680130ec2 0x152c61b4005806a 0x287c3c1805f0d9e)) (q (w 0x24ac28380d3196e 0x317c01a800b152e 0x440028023002e 0x102006c005002e) (w 0x23bc61a8d5d187a 0x1d843af89711272 0x5c002800d000e 0x94c0154005806a))) (q (q (w 0x6e4139400790de 0x940918085037e 0x275c5d98a8f16fa 0x145a580090baa) (w 0x142c029400d8016 0xb42c080051972 0x3400584670bc6 0x2202006c0051696)) (q (w 0x24e44778c03000e 0x1812003c00b0a9e 0x317c003875f01f2 0x1604002800b08ce) (w 0xb40028b4b0bc6 0x1e00280fd001a 0x344c17480c70ee1 0x160038023000a))))) (q (q (q (q (w 0x52003c5cd0c81 0x12c1f9400d801e 0x3400f81f500a2 0x3600280190016) (w 0x20042df89c50095 0x18143af89390d02 0x1400c800b0062 0x1740028039001a)) (q (w 0x22002c2b1000a 0x2f54004400b82b2 0x264a38008801b 0x46188800d00c5) (w 0x2a92003c31f000d 0x16002805b09ba 0x1c022401380ce 0x1da449c834d02be))) (q (q (w 0x2f74302802f0ebe 0xac42f1806d00ea 0x6c00780110356 0x4c00280150aea) (w 0x74002c00500d6 0x4600280b2800f 0x1c0508003148d 0x4440164013800a)) (q (w 0x56002800701a2 0x1c013800314bd 0x140688015000a 0x4a00ac05b0007) (w 0x5426e850b0c36 0x512001c0070006 0xa009c0050232 0x6245b04015801e)))) (q (q (q (w 0x5404f8021025a 0x56003800501a2 0xab45b0802902f1 0x34400a80bd062e) (w 0x2afa00ac005000e 0x194063805b0796 0x1c00a800303ea 0x11c0384017800a)) (q (w 0x29ac019872905f6 0x16c26e843d0026 0x1fc08c80c3007e 0x1c0088015002e) (w 0x46401b4011800a 0x1c002807d09d6 0x1842e680448027 0x27c07080550042))) (q (q (w 0xc2f181ab001e 0x2e7c0b94015800a 0xd340508015017a 0x296428882f30ef6) (w 0x24e43bc8a8b02b6 0x1f427582670ede 0x1c00280110002 0x39c08980e2802b)) (q (w 0xc004800d0016 0x2604880eb000a 0x140088001004d 0x2244ff80e48003) (w 0x3dc1d0804f0a0e 0x3c00a8011071a 0xc2005c0050006 0x44009400d8022)))))) (q (q (q (w 0x138c31287791516 0x1c002801100fa 0x2e00080150016 0x2e32004c0050012) (w 0x2403f848d0f26 0x4005809101ea 0x4403e801509c6 0x15a000c007000a)) (q (w 0x2e34260877512f2 0x138c0138bdd01ea 0x34008807d002a 0x2600380050006) (w 0x271426080f51719 0x18944c287750b7e 0x5427180030012 0x384006801100fa))) (q (w 0xe00380050002 0x384001803d00fd 0x34000809f002a 0x28103000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u16 := (R u48 (R u32 (R u12 Z758 12) 32) 48)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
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
  have good : Claims4 f s2474192 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3974,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u70 Z1091 70),(R u7 Z1968 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z302 71),Z4080,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1348 u59 59),(R (R Z2219 u105 105) u123 123),Z3385⟩,⟨Z596,Z1500,(R Z2377 u112 112),Z3689⟩,⟨Z882,Z1763,Z2700,Z3882⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3996,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1142 71),(R u48 Z2016 48),Z3158⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4114,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1386 32),(R u48 (R u12 Z2236 12) 48),Z3481⟩,⟨(R u6 Z653 6),(R u63 (R u32 Z1544 32) 63),Z2419,Z3724⟩,⟨Z939,(R u52 Z1815 52),Z2761,Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4036,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1190,(R u57 Z2080 57),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u12 Z433 12),Z4138,(R u12 Z433 12),(R u12 Z433 12)⟩,(R (R Z1426 u76 76) u96 96),Z2278,Z3563⟩,⟨(R u71 Z726 71),(R (R u32 (R Z1611 u16 16) 32) u64 64),(R u52 (R u50 Z2542 50) 52),Z3789⟩,⟨Z985,Z1854,(R u63 Z2808 63),Z3931⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4058,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1291 u58 58),(R (R Z2166 u105 105) u122 122),Z3331⟩,⟨Z500,Z1481,Z2334,Z3614⟩,⟨(R u65 Z824 65),(R u50 Z1705 50),(R u52 (R u50 Z2648 50) 52),Z3859⟩,⟨(R Z1051 u69 69),(R u6 Z1920 6),(R Z2858 u127 127),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3982,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u70 Z1102 70),(R u7 Z1976 7),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u71 Z310 71),Z4086,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1371 u89 89) u123 123),Z2223,Z3422⟩,⟨Z610,Z1525,(R u48 Z2383 48),Z3701⟩,⟨Z900,Z1777,Z2713,Z3886⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4004,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1152 71),(R u48 Z2028 48),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z383 1),Z4120,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1390,(R u48 (R u12 Z2241 12) 48),Z3501⟩,⟨(R u70 Z677 70),(R u63 Z1552 63),(R u48 Z2436 48),Z3758⟩,⟨Z950,Z1827,Z2767,Z3915⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4042,(R u12 Z161 12),(R u12 Z161 12)⟩,(R Z1213 u96 96),Z2117,Z3301⟩,⟨⟨Z457,Z4156,Z457,Z457⟩,Z1433,(R Z2297 u61 61),Z3570⟩,⟨(R u71 Z732 71),(R u1 Z1644 1),(R u52 (R u50 Z2554 50) 52),Z3806⟩,⟨(R Z1001 u116 116),(R Z1874 u5 5),(R u63 Z2817 63),Z3935⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4063,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1295 u58 58),Z2170,Z3339⟩,⟨(R Z521 u76 76),(R u32 Z1485 32),(R u48 Z2340 48),Z3619⟩,⟨Z846,Z1720,(R u52 Z2653 52),Z3864⟩,⟨(R u6 Z1060 6),(R u70 Z1935 70),Z2893,Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3986,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1118 7),(R u71 Z1993 71),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4103,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u32 Z1376 32),(R u12 Z2227 12),Z3434⟩,⟨(R Z627 u69 69),Z1534,(R u63 (R u48 Z2390 48) 63),Z3712⟩,⟨Z916,Z1786,(R Z2726 u61 61),Z3899⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4008,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1163,(R Z2059 u112 112),(R u125 Z3186 125)⟩,⟨⟨(R u65 Z396 65),Z4127,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 (R u12 Z1394 12) 32),Z2252,Z3519⟩,⟨(R u7 Z700 7),(R (R Z1582 u96 96) u127 127),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3763⟩,⟨Z957,Z1834,Z2781,Z3919⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4046,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1226 57),(R Z2140 u58 58),Z3317⟩,⟨⟨(R Z473 u76 76),Z4162,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1440,(R Z2302 u61 61),Z3578⟩,⟨(R u1 Z795 1),(R u1 Z1659 1),(R u52 Z2600 52),Z3824⟩,⟨Z1006,(R Z1901 u69 69),(R u63 Z2824 63),Z3942⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4068,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1318 u89 89) u122 122),(R Z2193 u59 59),Z3372⟩,⟨(R u12 Z537 12),Z1490,(R u48 Z2345 48),Z3642⟩,⟨Z856,(R Z1742 u114 114),(R u52 (R u50 Z2659 50) 52),Z3874⟩,⟨(R u6 Z1069 6),(R u70 Z1947 70),(R Z2907 u116 116),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1127 7),(R u71 Z2002 71),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4109,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 (R u12 Z1381 12) 32),(R u12 Z2232 12),Z3441⟩,⟨(R u6 Z641 6),(R u32 Z1539 32),(R u63 Z2396 63),Z3718⟩,⟨Z929,Z1798,Z2755,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4012,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1176,(R u57 Z2072 57),Z3198⟩,⟨⟨Z421,Z4134,Z421,Z421⟩,Z1410,(R (R Z2272 u76 76) u112 112),Z3540⟩,⟨(R u7 Z706 7),(R u32 Z1589 32),(R u57 (R u50 Z2496 50) 57),Z3778⟩,⟨Z978,(R Z1849 u116 116),Z2794,Z3927⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4052,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1234 57),Z2156,Z3321⟩,⟨(R u12 Z478 12),(R Z1452 u61 61),(R u48 Z2330 48),Z3595⟩,⟨(R u1 Z806 1),(R (R Z1687 u105 105) u113 113),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3837⟩,⟨Z1022,(R u6 Z1912 6),Z2839,Z3948⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4074,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1344 u59 59),Z2201,Z3378⟩,⟨(R (R u12 Z553 12) u16 16),(R u32 Z1494 32),Z2361,Z3661⟩,⟨Z866,Z1751,(R u52 (R u50 Z2663 50) 52),Z3878⟩,⟨(R u6 Z1077 6),Z1958,(R Z2911 u116 116),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3975,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u70 Z1095 70),(R u7 Z1971 7),Z3052⟩,⟨⟨(R u71 Z303 71),Z4081,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1353,(R (R Z2220 u105 105) u123 123),Z3386⟩,⟨Z599,Z1506,(R Z2379 u112 112),Z3690⟩,⟨(R Z894 u114 114),Z1769,Z2703,Z3883⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3997,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1144 71),(R u48 Z2019 48),Z3178⟩,⟨⟨(R u1 Z373 1),Z4117,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 (R u12 Z1387 12) 32),(R u12 Z2238 12),Z3486⟩,⟨(R u70 Z664 70),(R u63 Z1547 63),Z2421,Z3733⟩,⟨Z942,(R u52 Z1818 52),Z2762,Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4037,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1196,(R u57 Z2081 57),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u12 Z434 12),Z4153,(R u12 Z434 12),(R u12 Z434 12)⟩,(R (R Z1427 u76 76) u96 96),Z2283,Z3564⟩,⟨(R u71 Z727 71),(R (R u32 (R Z1612 u16 16) 32) u64 64),(R u52 (R u50 Z2545 50) 52),Z3793⟩,⟨Z988,Z1860,(R u63 Z2811 63),Z3932⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4059,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1292 u58 58),(R (R Z2167 u105 105) u122 122),Z3333⟩,⟨Z513,(R u32 Z1482 32),Z2335,Z3615⟩,⟨(R u65 Z830 65),(R u50 Z1707 50),(R u52 (R u50 Z2649 50) 52),Z3860⟩,⟨(R Z1053 u69 69),(R u6 Z1921 6),Z2859,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3983,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1105,(R u7 Z1977 7),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u71 Z311 71),Z4087,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1372 u89 89) u123 123),(R u48 Z2224 48),Z3425⟩,⟨Z618,Z1526,(R u63 (R u48 Z2385 48) 63),Z3707⟩,⟨Z903,Z1778,(R Z2721 u61 61),Z3895⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4005,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1153 71),Z2034,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u1 Z385 1),Z4121,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u12 Z1391 12),(R u48 (R u12 Z2242 12) 48),Z3508⟩,⟨(R u70 Z679 70),(R u63 Z1553 63),(R (R u48 Z2456 48) u64 64),Z3759⟩,⟨Z951,Z1829,Z2768,Z3916⟩⟩,⟨⟨⟨Z164,Z4043,Z164,Z164⟩,(R u57 Z1220 57),Z2121,(R (R (R Z3313 u96 96) u112 112) u127 127)⟩,⟨⟨Z466,Z4158,Z466,Z466⟩,Z1434,(R Z2299 u61 61),Z3572⟩,⟨Z735,(R u1 Z1647 1),(R u52 (R u50 Z2557 50) 52),Z3809⟩,⟨(R Z1002 u116 116),(R Z1875 u5 5),(R u63 Z2820 63),Z3936⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4065,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1307,Z2183,Z3341⟩,⟨(R Z522 u76 76),Z1486,(R u48 Z2341 48),Z3620⟩,⟨Z847,Z1721,(R u52 Z2654 52),Z3866⟩,⟨(R u6 Z1063 6),(R u70 Z1938 70),Z2894,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3987,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1120 7),(R u71 Z1994 71),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z315,Z4104,Z315,Z315⟩,(R u12 Z1378 12),(R u48 Z2228 48),Z3436⟩,⟨(R Z631 u69 69),(R u32 Z1535 32),(R u63 (R u48 Z2392 48) 63),Z3713⟩,⟨Z924,Z1789,(R Z2749 u113 113),Z3900⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4009,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u32 Z1168 32),(R Z2061 u112 112),(R u125 Z3187 125)⟩,⟨⟨(R u65 Z399 65),Z4128,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u12 Z1395 12),Z2257,Z3522⟩,⟨(R u7 Z701 7),(R (R Z1583 u96 96) u127 127),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3764⟩,⟨(R u52 Z958 52),Z1838,Z2782,Z3920⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4048,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1229 57),(R Z2141 u58 58),Z3318⟩,⟨⟨Z474,Z4163,Z474,Z474⟩,Z1445,(R u125 Z2305 125),Z3589⟩,⟨(R u1 Z798 1),(R u65 Z1670 65),(R Z2620 u59 59),Z3830⟩,⟨Z1011,(R Z1902 u69 69),Z2829,Z3945⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4071,(R u7 Z293 7),(R u7 Z293 7)⟩,(R (R Z1319 u89 89) u122 122),(R Z2194 u59 59),Z3373⟩,⟨(R (R u12 Z550 12) u16 16),Z1491,Z2346,Z3645⟩,⟨(R u50 Z858 50),(R Z1744 u114 114),(R u52 (R u50 Z2660 50) 52),Z3875⟩,⟨(R u6 Z1071 6),(R u70 Z1949 70),(R Z2908 u116 116),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3993,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1129 7),(R u71 Z2003 71),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4110,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1382 32),(R u12 Z2233 12),Z3443⟩,⟨(R u6 Z642 6),(R u32 Z1540 32),(R u63 Z2398 63),Z3719⟩,⟨Z931,Z1799,(R u50 Z2758 50),Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4032,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u32 Z1178 32),(R u57 Z2074 57),(R Z3210 u122 122)⟩,⟨⟨(R u12 Z424 12),Z4135,(R u12 Z424 12),(R u12 Z424 12)⟩,Z1416,(R (R Z2274 u76 76) u112 112),Z3545⟩,⟨(R u71 Z717 71),(R u32 (R Z1608 u16 16) 32),(R u57 (R u50 Z2497 50) 57),Z3780⟩,⟨Z979,(R Z1850 u116 116),(R Z2802 u114 114),Z3928⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4053,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1235 57),Z2158,Z3322⟩,⟨(R u12 Z480 12),(R Z1453 u61 61),(R u48 Z2331 48),Z3596⟩,⟨(R u1 Z809 1),Z1693,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3840⟩,⟨(R Z1025 u5 5),(R u6 Z1914 6),Z2844,Z3949⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4075,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1345 u59 59),Z2203,Z3380⟩,⟨Z580,(R u32 Z1496 32),Z2362,Z3663⟩,⟨Z872,Z1754,(R u52 Z2664 52),Z3879⟩,⟨Z1079,(R u7 Z1962 7),(R u57 Z2926 57),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3976,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u70 Z1099 70),(R u7 Z1973 7),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z308 71),Z4084,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1356,(R Z2221 u123 123),Z3388⟩,⟨(R Z601 u5 5),Z1512,(R Z2381 u112 112),Z3696⟩,⟨(R Z896 u114 114),Z1774,Z2704,Z3884⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3998,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1146 71),(R u48 Z2022 48),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z377 1),Z4118,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u32 Z1388 32),(R u12 Z2239 12),Z3488⟩,⟨(R u70 Z667 70),(R u63 Z1549 63),(R (R Z2432 u112 112) u127 127),Z3735⟩,⟨Z945,Z1821,(R u50 Z2764 50),Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4038,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1202,(R u57 Z2083 57),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z437 12),Z4154,(R u12 Z437 12),(R u12 Z437 12)⟩,Z1428,Z2285,Z3566⟩,⟨(R u71 Z729 71),(R (R u32 (R Z1613 u16 16) 32) u64 64),(R u50 Z2548 50),Z3801⟩,⟨Z998,Z1866,(R u63 Z2814 63),Z3933⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4060,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1293 u58 58),(R (R Z2168 u105 105) u122 122),Z3335⟩,⟨Z516,(R u32 Z1483 32),Z2337,Z3616⟩,⟨(R (R Z840 u89 89) u113 113),(R u50 Z1710 50),(R u52 (R u50 Z2650 50) 52),Z3861⟩,⟨(R Z1056 u69 69),(R u6 Z1923 6),Z2869,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3984,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1113 7),(R u7 Z1978 7),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z312 71),Z4088,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1374 u89 89) u123 123),Z2225,Z3432⟩,⟨Z619,(R Z1531 u96 96),(R u48 Z2387 48),Z3708⟩,⟨Z907,Z1780,(R Z2722 u61 61),Z3896⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4006,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1155 71),Z2043,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u1 Z386 1),Z4123,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u32 (R u12 Z1392 12) 32),(R u12 Z2243 12),Z3509⟩,⟨Z686,Z1571,(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3760⟩,⟨Z952,Z1830,(R u50 Z2770 50),Z3917⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4044,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u57 Z1223 57),Z2124,(R (R (R Z3314 u96 96) u112 112) u127 127)⟩,⟨⟨(R Z468 u76 76),Z4159,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1436,(R Z2300 u61 61),Z3574⟩,⟨(R (R (R Z791 u76 76) u96 96) u112 112),(R u1 Z1649 1),(R (R u50 Z2566 50) u58 58),Z3820⟩,⟨(R Z1003 u116 116),Z1883,(R u63 Z2821 63),Z3939⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4066,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1312,(R Z2191 u59 59),Z3351⟩,⟨(R u12 Z530 12),Z1487,(R u48 Z2342 48),Z3632⟩,⟨Z850,Z1724,(R u52 Z2657 52),Z3868⟩,⟨(R u6 Z1065 6),(R u70 Z1944 70),Z2895,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3988,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1124 7),(R u71 Z1997 71),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4107,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1379,(R u48 Z2229 48),Z3437⟩,⟨Z633,(R u32 Z1536 32),Z2393,Z3715⟩,⟨Z926,Z1794,Z2753,Z3901⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4010,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u32 Z1172 32),(R u57 Z2067 57),(R u125 Z3192 125)⟩,⟨⟨(R u65 Z405 65),Z4129,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1403,Z2263,Z3524⟩,⟨(R u7 Z703 7),(R (R Z1584 u96 96) u127 127),(R u57 (R u50 Z2490 50) 57),Z3775⟩,⟨Z963,(R Z1846 u116 116),Z2783,Z3921⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4049,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1231 57),(R Z2143 u58 58),Z3319⟩,⟨⟨(R u12 Z475 12),Z4165,(R u12 Z475 12),(R u12 Z475 12)⟩,(R Z1450 u61 61),(R Z2324 u105 105),Z3591⟩,⟨(R u1 Z802 1),(R u65 Z1673 65),Z2639,Z3833⟩,⟨Z1013,(R Z1904 u69 69),Z2833,Z3946⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4072,(R u7 Z294 7),(R u7 Z294 7)⟩,(R (R Z1320 u89 89) u122 122),(R Z2195 u59 59),Z3375⟩,⟨(R u12 Z551 12),(R u32 Z1492 32),Z2348,Z3651⟩,⟨(R u50 Z860 50),Z1746,(R u52 (R u50 Z2661 50) 52),Z3876⟩,⟨(R u6 Z1073 6),(R u70 Z1950 70),Z2909,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3994,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1130 7),(R u71 Z2004 71),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4111,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u12 Z1383 12),(R u48 Z2234 48),Z3445⟩,⟨(R u6 Z650 6),(R u63 (R u32 Z1541 32) 63),(R u63 Z2399 63),Z3721⟩,⟨Z933,Z1810,(R u50 Z2759 50),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4033,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 Z1181 32),(R u57 Z2076 57),(R u63 Z3231 63)⟩,⟨⟨(R u12 Z425 12),Z4136,(R u12 Z425 12),(R u12 Z425 12)⟩,(R (R Z1422 u76 76) u96 96),(R (R Z2275 u76 76) u112 112),Z3546⟩,⟨(R u71 Z720 71),(R (R u32 Z1609 32) u64 64),(R u57 Z2499 57),Z3782⟩,⟨Z980,(R Z1851 u116 116),(R Z2804 u114 114),Z3929⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4054,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1269,Z2161,Z3323⟩,⟨(R u12 Z481 12),(R Z1454 u61 61),(R u48 Z2332 48),Z3598⟩,⟨Z814,Z1698,(R (R Z2645 u116 116) u123 123),Z3854⟩,⟨(R Z1027 u5 5),(R u6 Z1915 6),Z2845,Z3950⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4078,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1346 u59 59),Z2214,Z3382⟩,⟨Z587,(R u32 Z1497 32),Z2372,Z3665⟩,⟨Z873,Z1757,(R u52 Z2666 52),Z3880⟩,⟨(R u70 Z1086 70),(R u7 Z1965 7),(R u57 Z2927 57),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3981,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u70 Z1100 70),(R u7 Z1974 7),Z3097⟩,⟨⟨(R u71 Z309 71),Z4085,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),Z3408⟩,⟨(R Z602 u5 5),Z1514,Z2382,Z3697⟩,⟨Z898,Z1775,Z2710,Z3885⟩⟩,⟨⟨⟨Z35,Z4003,Z35,Z35⟩,(R u71 Z1148 71),(R u48 Z2025 48),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z379 1),Z4119,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u12 Z1389 12),(R u48 Z2240 48),Z3491⟩,⟨(R u70 Z676 70),(R u63 Z1550 63),(R (R Z2433 u112 112) u127 127),Z3756⟩,⟨Z947,Z1826,(R u50 Z2766 50),Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4039,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1210 u96 96),Z2086,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z440,Z4155,Z440,Z440⟩,Z1431,Z2294,Z3569⟩,⟨(R u71 Z730 71),Z1640,(R u50 Z2551 50),Z3803⟩,⟨(R Z1000 u116 116),Z1869,(R u63 Z2815 63),Z3934⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4061,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1294 u58 58),(R Z2169 u122 122),Z3337⟩,⟨Z519,(R u32 Z1484 32),Z2339,Z3618⟩,⟨Z845,Z1715,(R u52 (R u50 Z2651 50) 52),Z3863⟩,⟨Z1057,(R u6 Z1925 6),(R u52 Z2878 52),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3985,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1116 7),(R u71 Z1991 71),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u71 Z313 71),Z4102,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1375,Z2226,Z3433⟩,⟨Z622,(R Z1533 u96 96),(R u63 (R u48 Z2388 48) 63),Z3710⟩,⟨Z913,Z1784,(R Z2725 u61 61),Z3897⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4007,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1156 71),Z2049,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z391,Z4126,Z391,Z391⟩,(R u32 Z1393 32),Z2251,Z3512⟩,⟨(R u7 Z697 7),Z1572,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3762⟩,⟨(R u52 Z955 52),Z1832,(R u50 Z2771 50),Z3918⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4045,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u57 Z1225 57),(R Z2138 u58 58),(R (R (R Z3315 u96 96) u112 112) u127 127)⟩,⟨⟨(R Z469 u76 76),Z4160,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1439,(R Z2301 u61 61),Z3575⟩,⟨Z792,(R u1 Z1653 1),Z2594,Z3823⟩,⟨Z1004,(R Z1900 u69 69),(R u63 Z2823 63),Z3940⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4067,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1317 u89 89) u122 122),Z2192,Z3352⟩,⟨(R u12 Z531 12),Z1488,(R u48 Z2343 48),Z3635⟩,⟨(R u50 Z854 50),Z1730,(R u52 (R u50 Z2658 50) 52),Z3873⟩,⟨(R u6 Z1067 6),(R u70 Z1946 70),(R Z2906 u116 116),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1126 7),(R u71 Z2000 71),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4108,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1380 32),(R u48 (R u12 Z2230 12) 48),Z3439⟩,⟨(R u6 Z638 6),(R u63 (R u32 Z1538 32) 63),(R u63 Z2394 63),Z3716⟩,⟨Z928,Z1795,(R u50 Z2754 50),Z3902⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4011,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u32 Z1174 32),(R u57 Z2070 57),(R u125 Z3193 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4130,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1405,(R (R Z2271 u76 76) u112 112),Z3531⟩,⟨(R u7 Z704 7),(R u32 Z1588 32),(R u57 (R u50 Z2493 50) 57),Z3776⟩,⟨Z972,(R Z1848 u116 116),Z2793,Z3922⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4051,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1232 57),Z2154,Z3320⟩,⟨(R u12 Z477 12),(R Z1451 u61 61),Z2329,Z3593⟩,⟨(R u1 Z804 1),(R u65 Z1679 65),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3835⟩,⟨Z1019,(R u6 Z1909 6),Z2838,Z3947⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4073,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1322,(R Z2196 u59 59),Z3376⟩,⟨(R (R u12 Z552 12) u16 16),(R u32 Z1493 32),Z2360,Z3656⟩,⟨(R u50 Z863 50),Z1748,(R u52 (R u50 Z2662 50) 52),Z3877⟩,⟨(R u6 Z1076 6),Z1952,(R Z2910 u116 116),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3995,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1132,Z2011,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4113,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u12 Z1385 12),(R u48 Z2235 48),Z3446⟩,⟨(R u6 Z651 6),(R u63 (R u32 Z1543 32) 63),(R u63 Z2401 63),Z3722⟩,⟨Z937,(R u52 Z1811 52),(R u50 Z2760 50),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4034,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1186,(R u57 Z2078 57),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z431,Z4137,Z431,Z431⟩,(R (R Z1424 u76 76) u96 96),Z2276,Z3550⟩,⟨(R u71 Z723 71),(R (R u32 (R Z1610 u16 16) 32) u64 64),(R u57 Z2506 57),Z3787⟩,⟨Z982,Z1852,Z2806,Z3930⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4057,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1274,(R (R Z2164 u105 105) u122 122),Z3327⟩,⟨(R u12 Z484 12),(R Z1475 u89 89),(R u48 Z2333 48),Z3613⟩,⟨(R u65 Z821 65),(R u50 Z1701 50),(R (R Z2646 u113 113) u123 123),Z3858⟩,⟨Z1031,(R u6 Z1918 6),(R Z2856 u127 127),Z3951⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4079,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1347 u59 59),(R (R Z2217 u105 105) u123 123),Z3384⟩,⟨Z590,Z1499,Z2374,Z3670⟩,⟨Z876,Z1760,(R u52 Z2672 52),Z3881⟩,⟨(R u70 Z1089 70),(R u7 Z1967 7),(R u57 Z2928 57),Z3973⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
