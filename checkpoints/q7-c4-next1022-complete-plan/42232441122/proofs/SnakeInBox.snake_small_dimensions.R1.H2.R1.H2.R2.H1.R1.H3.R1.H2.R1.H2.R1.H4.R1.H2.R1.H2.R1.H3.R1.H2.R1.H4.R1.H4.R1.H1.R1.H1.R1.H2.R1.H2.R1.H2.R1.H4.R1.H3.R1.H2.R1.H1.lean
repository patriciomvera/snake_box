import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s2167789 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 119859653066816) (lf 286739) (lf 286739)) (lf 1384489) (lf 43985364615176) (lf 9372022478413690945710)) (node (lf 1695889) (lf 3154468903) (lf 16040714443) (lf 3244301)) (node (lf 252219172996694036) (lf 66524816023593) (lf 8523604059) (lf 1105925)) (node (lf 14966579351) (lf 106115557105825) (lf 131407546245323) (lf 12482723857))) (node (node (node (lf 172037) (lf 131955757547606) (lf 172037) (lf 172037)) (lf 6789194545579406164104) (lf 8560262142083443753096) (lf 9445818464107209818288)) (node (lf 1712273) (lf 91880723694654925561987088) (lf 1080978823360086160) (lf 3244315)) (node (lf 32437539397651) (lf 103916399583387) (lf 1144036915530088654) (lf 14362001413)) (node (lf 1335331) (lf 13624713411) (lf 13429734148749316948012) (lf 983057))) (node (node (node (lf 1122313) (lf 139654083887216) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 5436448843) (lf 1941693)) (node (lf 1946361877) (lf 4026990628) (lf 122060287959238) (lf 3309873)) (node (lf 981871590655615122) (lf 12953559227) (lf 884772) (lf 1187975)) (node (lf 3020234789) (lf 47833655337027) (lf 62129856897071) (lf 100066832859176))) (node (node (lf 1286277) (lf 7315365933) (lf 8707854109071898132676) (lf 141304358904001)) (node (lf 84023517438318590189256710) (lf 4362543159) (lf 122060556427418) (lf 3342673)) (node (lf 12684861589) (lf 34638576148511) (lf 1071984270166769830) (lf 15435874311)) (node (lf 56628540137507) (lf 127008023060679) (lf 132507192058063) (lf 126456051843126)))) (node (node (node (node (lf 1204357) (lf 12885884992) (lf 1204357) (lf 1204357)) (lf 252227970163589156) (lf 128107132035271) (lf 62129856716849)) (node (lf 1433759) (lf 11879702699) (lf 8781650092566125297862) (lf 3162383)) (node (lf 119307817394327) (lf 106115288719513) (lf 6376054815) (lf 1089553)) (node (lf 4362346527) (lf 141300197630113) (lf 130857723322538) (lf 13422362641))) (node (node (node (lf 1220741) (lf 128657491050586) (lf 1220741) (lf 1220741)) (lf 8560118009301034123400) (lf 12175328519692063703115) (lf 1040475)) (node (lf 1812127763) (lf 132503030849705) (lf 753684) (lf 3244321)) (node (lf 10404369013426501156891) (lf 103366643761306) (lf 1144036915261587614) (lf 15435874309)) (node (lf 23092294615075) (lf 4899512387) (lf 15906726093) (lf 92369177608216))) (node (node (lf 110512261243017) (lf 129205167022243) (lf 7315529805) (lf 8523735135)) (node (lf 85771907383428) (lf 1499191) (lf 122060220711062) (lf 3277119)) (node (lf 4093911069) (lf 12953559197) (lf 61029808136231) (lf 11275395112)) (node (lf 92370051022980) (lf 56630687899719) (lf 61030076833871) (lf 117659019165736))) (node (node (lf 1679517) (lf 15906218155) (lf 7449747535) (lf 3187075)) (node (lf 100615985504407) (lf 35737953558569) (lf 1810525) (lf 3342701)) (node (lf 2214846491) (lf 96111964126363120197550110) (lf 132506789404873) (lf 16107044871)) (node (lf 96218610196643) (lf 127008023109831) (lf 140203773485287) (lf 139650191573046)))) (node (node (node (node (lf 1335431) (lf 126457259802696) (lf 1335431) (lf 1335431)) (lf 128104447402149) (lf 128107668906181) (lf 62129789599792)) (node (lf 1187857) (lf 16040452267) (lf 7583965261) (lf 3293455)) (node (lf 119309428007061) (lf 105565532897432) (lf 69825364418591) (lf 11275378728)) (node (lf 4362346521) (lf 1153027620096835744) (lf 1941613) (lf 14630469649))) (node (node (node (lf 73735) (lf 128658296356966) (lf 73735) (lf 73735)) (lf 58827831861283) (lf 129207314784459) (lf 745531)) (node (lf 10403111059) (lf 132504104607917) (lf 52232641372183) (lf 3227943)) (node (lf 102814874558611) (lf 35738222026797) (lf 6241787937) (lf 16107044869)) (node (lf 93469629776035) (lf 5167980613) (lf 1080994218401956012) (lf 109961363914776))) (node (node (lf 368657) (lf 1417261) (lf 14027432139) (lf 69826371108926)) (node (lf 30238650343447) (lf 30790016876566) (lf 14564262040) (lf 3227975)) (node (lf 6241624093) (lf 35738356244511) (lf 6912786470) (lf 12483354682)) (node (lf 25841275035683) (lf 56630687948871) (lf 110620845065368920025317422) (lf 131952670539816))) (node (node (lf 385041) (lf 12684992677) (lf 7449731143) (lf 3252619)) (node (lf 118208171532435) (lf 66524279136281) (lf 761933) (lf 3252619)) (node (lf 4228112407) (lf 35738356260897) (lf 131957033582792) (lf 17046683655)) (node (lf 127005338443943) (lf 8486466157489704943750) (lf 140203773485231) (lf 119859250413626)))) (node (node (node (node (lf 1597603) (lf 139651399532616) (lf 1597603) (lf 1597603)) (lf 128104984289445) (lf 7969930299079227113608) (lf 141303419347177)) (node (lf 663569) (lf 62126769446959) (lf 132505178595529) (lf 3277079)) (node (lf 7969822186296669536392) (lf 4094124075) (lf 140202699612367) (lf 12483338298)) (node (lf 106113677893785) (lf 4765294659) (lf 7315742797) (lf 15704342545))) (node (node (node (lf 1122439) (lf 131957099724906) (lf 1122439) (lf 1122439)) (lf 102816082665643) (lf 129207314768067) (lf 2105533)) (node (lf 1677893651) (lf 8855301943827497320592) (lf 51682885550102) (lf 3244331)) (node (lf 120407194820755) (lf 4362575901) (lf 6308888608) (lf 17046683653)) (node (lf 3020202019) (lf 109964384813188) (lf 62129856929871) (lf 128653061865496))) (node (node (lf 9887797121271134814212) (lf 4094042157) (lf 14027432133) (lf 17181958366)) (node (lf 47830836371475) (lf 101167352037526) (lf 122610379350171) (lf 3195211)) (node (lf 14832345243) (lf 69823350956087) (lf 128108608413863) (lf 13422878792)) (node (lf 56628003282983) (lf 118210990497987) (lf 140203907735787) (lf 105565330604086))) (node (node (lf 647215) (lf 3288719403) (lf 14966989007) (lf 3227913)) (node (lf 7895918115861830975622) (lf 3825541145) (lf 121510666272924) (lf 3219847)) (node (lf 10805829783) (lf 292768064666533920) (lf 1925227) (lf 11274616849)) (node (lf 127005875298467) (lf 43985364631620) (lf 9372026984762366017710) (lf 12483231802))))) (node (node (node (node (node (lf 548883) (lf 126456722931776) (lf 548883) (lf 548883)) (lf 26940786663461) (lf 128106595147973) (lf 1974385)) (node (lf 1302663) (lf 4228243495) (lf 14966972615) (lf 3260685)) (node (lf 252215324504653832) (lf 66524816023577) (lf 6376087583) (lf 1089543)) (node (lf 999887088878043286) (lf 141300197728433) (lf 130307900137643) (lf 12483436602))) (node (node (node (lf 303109) (lf 14362280022) (lf 303109) (lf 303109)) (lf 8560118009301034123428) (lf 1663051) (lf 9445818464106941382832)) (node (lf 1204243) (lf 91882494582086001678942224) (lf 1080978823225868432) (lf 3277083)) (node (lf 32437673615379) (lf 12617998506) (lf 1004422578034032798) (lf 14362386518)) (node (lf 2617548835) (lf 13624729795) (lf 16175177963) (lf 1187960))) (node (node (node (lf 79790579942186610048679940) (lf 17046683768) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102816082649251) (lf 5167996997) (lf 1810621)) (node (lf 204821) (lf 4026990612) (lf 122060287959190) (lf 3277117)) (node (lf 1286173) (lf 12685107373) (lf 557092) (lf 10200743943)) (node (lf 335909) (lf 56629748359235) (lf 69826572574799) (lf 102265856147496))) (node (node (lf 1417349) (lf 11879686315) (lf 1695823) (lf 17248952513)) (node (lf 87421443301523) (lf 3825655849) (lf 999920078253801626) (lf 3318163)) (node (lf 14832607389) (lf 69823216705591) (lf 127558852591782) (lf 15436144742)) (node (lf 56628540203047) (lf 118211393151171) (lf 132507192058031) (lf 128655075131446)))) (node (node (node (node (lf 1335429) (lf 139650862661696) (lf 1335429) (lf 1335429)) (lf 252224121671548936) (lf 114912455614601) (lf 62129722499121)) (node (lf 1695903) (lf 11879702695) (lf 1712209) (lf 3211535)) (node (lf 101715094462601) (lf 101717107875993) (lf 8523604047) (lf 1187973)) (node (lf 35736342732825) (lf 869298094524989600) (lf 1071986469458493610) (lf 13422960712))) (node (node (node (lf 1351813) (lf 131956025983066) (lf 1351813) (lf 1351813)) (lf 8560118009301034107016) (lf 129206509478091) (lf 1040443)) (node (lf 14295127719955) (lf 132504104607919) (lf 557076) (lf 3277089)) (node (lf 87421711769747) (lf 12550750362) (lf 6376104017) (lf 15436128358)) (node (lf 11208532131) (lf 5167947843) (lf 15906726061) (lf 100065759117336))) (node (node (lf 6198790635083801870468) (lf 837765199746654370) (lf 6241755205) (lf 8523735103)) (node (lf 1237015) (lf 34638307581975) (lf 119311441666201) (lf 3350935)) (node (lf 6241394717) (lf 864795044787617948) (lf 7382818886) (lf 12214255623)) (node (lf 94569074278532) (lf 47834057990211) (lf 61030076833839) (lf 119858042454056))) (node (node (lf 1679533) (lf 11879686309) (lf 5302214727) (lf 3195139)) (node (lf 118208171548823) (lf 35737953558553) (lf 761947) (lf 3285391)) (node (lf 2214846487) (lf 96114251527134608856825886) (lf 132506789404841) (lf 16107233392)) (node (lf 100616656707747) (lf 7896134315035445444742) (lf 131407411994831) (lf 105565599039546)))) (node (node (node (node (lf 1597575) (lf 128656283091016) (lf 1597575) (lf 1597575)) (lf 128104984289447) (lf 128106595131529) (lf 62129655382064)) (node (lf 139273) (lf 16040452263) (lf 7583965257) (lf 3326223)) (node (lf 6789122479188201341064) (lf 105565532782744) (lf 122610245099727) (lf 12214255621)) (node (lf 87045020344130017658339344) (lf 1153027619828400288) (lf 7584194667) (lf 14630920282))) (node (node (node (lf 188423) (lf 131956831289446) (lf 188423) (lf 188423)) (lf 10994520702001000833058) (lf 120410416439491) (lf 1702429935492874298)) (node (lf 84672462880915) (lf 132504104607913) (lf 6308945990) (lf 3309863)) (node (lf 120407060603027) (lf 4094124077) (lf 6308986960) (lf 16107217008)) (node (lf 1351717) (lf 598085) (lf 1957999) (lf 117657945423896))) (node (node (lf 630801) (lf 3288703019) (lf 13758980293) (lf 141304358887647)) (node (lf 47830836387863) (lf 101717107859607) (lf 1794139) (lf 3260743)) (node (lf 10805813403) (lf 69823350956091) (lf 60480052314150) (lf 12885426183)) (node (lf 30239321546787) (lf 98530627489893313900199942) (lf 110621361578709332567638062) (lf 11275272232))) (node (node (lf 647185) (lf 15906349229) (lf 7449862223) (lf 3350935)) (node (lf 118209782145171) (lf 4362543145) (lf 761885) (lf 3162491)) (node (lf 6375858207) (lf 35738356162593) (lf 131957033582760) (lf 17046757502)) (node (lf 127005875314855) (lf 1646665) (lf 140203773452495) (lf 126456320278586)))) (node (node (node (node (lf 873787397950718084) (lf 119861129461846) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521160357) (lf 8560226109437932765320) (lf 9445818464107210014928)) (node (lf 1187977) (lf 35737416605737) (lf 132505178579145) (lf 3326231)) (node (lf 7969822190145161576584) (lf 4094124059) (lf 140202699612319) (lf 12885426181)) (node (lf 725166411895472272) (lf 5033730115) (lf 7315742765) (lf 15704662122))) (node (node (node (lf 1237127) (lf 15704457322) (lf 1237127) (lf 1237127)) (lf 129204361732267) (lf 981897982156300482) (lf 17248919773)) (node (lf 1946329107) (lf 8855301943827363070096) (lf 122610110881991) (lf 3309867)) (node (lf 120409073901723) (lf 11658630518499585654812) (lf 6174670880) (lf 17046741118)) (node (lf 3020202019) (lf 112163408068740) (lf 62129856929839) (lf 131951596797976))) (node (node (lf 1286289) (lf 7315267629) (lf 14832771277) (lf 17114710238)) (node (lf 47832446984211) (lf 101167352037526) (lf 121510733373595) (lf 3342667)) (node (lf 10805813397) (lf 69823350956079) (lf 131407143297191) (lf 14362001415)) (node (lf 56628540153895) (lf 127007083520195) (lf 132507192090831) (lf 109963377180726))) (node (node (lf 9961593105864873607174) (lf 3288719399) (lf 16040730831) (lf 3260681)) (node (lf 7896026205551422750854) (lf 8120639529) (lf 1826911) (lf 3277179)) (node (lf 14966595743) (lf 292768064398032928) (lf 7449976939) (lf 11275477032)) (node (lf 127005875364007) (lf 360328107062231048) (lf 8855513644349823500462) (lf 139650460008506))))) (node (node (node (node (node (lf 548899) (lf 128655746220096) (lf 548899) (lf 548899)) (lf 26940786663433) (lf 110514274869385) (lf 62129856946257)) (node (lf 1433735) (lf 7449468967) (lf 16040714439) (lf 3293453)) (node (lf 252219172996677640) (lf 66524279021593) (lf 6376054863) (lf 1106053)) (node (lf 1318945) (lf 141300197728417) (lf 131407411765419) (lf 12885426193))) (node (node (node (lf 565253) (lf 139652339056726) (lf 565253) (lf 565253)) (lf 8560081976655523119240) (lf 12175256455500821782594) (lf 9445818463007429755056)) (node (lf 1543675923) (lf 97318524526761) (lf 6241689621) (lf 3178785)) (node (lf 10404224882845128286226) (lf 12617998490) (lf 1144036915530088606) (lf 14630469637)) (node (lf 2885984291) (lf 111063963566275) (lf 132507057873101) (lf 17046683665))) (node (node (lf 79791760533807327459983364) (lf 129204361715875) (lf 5436448837) (lf 140753327849660)) (node (lf 237589) (lf 3758391316) (lf 118761685827734) (lf 3309885)) (node (lf 1946378261) (lf 12685107357) (lf 7248314404) (lf 10201653272)) (node (lf 368677) (lf 47834058006599) (lf 69826572574767) (lf 105564391079976))) (node (node (lf 1679493) (lf 11611234469) (lf 5436465223) (lf 141304291786944)) (node (lf 100615582834835) (lf 3825655833) (lf 120960977551514) (lf 3178861)) (node (lf 8117414157133615939732) (lf 69823216672815) (lf 1071984270166769830) (lf 15704342535)) (node (lf 88858040197222780681601030) (lf 127007486173379) (lf 140203907735759) (lf 131953610063926)))) (node (node (node (node (lf 1597573) (lf 117661166649416) (lf 1597573) (lf 1597573)) (lf 252227970163589128) (lf 128107668906183) (lf 62129789829200)) (node (lf 1695919) (lf 16040468655) (lf 7583965263) (lf 3244303)) (node (lf 119307280507017) (lf 106115288604825) (lf 8523603999) (lf 10201636888)) (node (lf 2214830105) (lf 1153027620096901296) (lf 129758144315562) (lf 14362001425))) (node (node (node (lf 1613957) (lf 14630715482) (lf 1613957) (lf 1613957)) (lf 1400875) (lf 120410282221763) (lf 876635)) (node (lf 10134659219) (lf 106114751766697) (lf 6174572564) (lf 3162407)) (node (lf 102815008792731) (lf 1548349) (lf 6376103969) (lf 15704342533)) (node (lf 11476967587) (lf 5167947843) (lf 16175177933) (lf 102264782405656))) (node (node (lf 7379382255801213173892) (lf 1053937981860438178) (lf 7315497029) (lf 8523604031)) (node (lf 30238247673875) (lf 34088619008038) (lf 14564376776) (lf 3162439)) (node (lf 4093878293) (lf 35738356244535) (lf 7382818854) (lf 12214919222)) (node (lf 94569275629700) (lf 56630151012419) (lf 69826438291535) (lf 126455112319016))) (node (node (lf 918828892453732484) (lf 12685025453) (lf 6375989323) (lf 3219847)) (node (lf 118209782161559) (lf 66524816023607) (lf 6241869901) (lf 3309935)) (node (lf 4228128799) (lf 1581121) (lf 128108608430249) (lf 983047)) (node (lf 127004935774371) (lf 8486430125394151096454) (lf 131407411994799) (lf 109963645616186)))) (node (node (node (node (lf 1335443) (lf 131954818023496) (lf 1335443) (lf 1335443)) (lf 128105521160359) (lf 128107668971721) (lf 132507192107241)) (node (lf 270353) (lf 1071953480082866342) (lf 101553901283135817486237712) (lf 3162391)) (node (lf 7969714099905612644488) (lf 1531963) (lf 140202699612375) (lf 12214902838)) (node (lf 106113677910173) (lf 9445602263833815416992) (lf 62129722712141) (lf 15435874321))) (node (node (node (lf 319495) (lf 15436021862) (lf 319495) (lf 319495)) (lf 10994736874783114616866) (lf 129206509461699) (lf 2105581)) (node (lf 1220629) (lf 7084346957107568115856) (lf 6308945942) (lf 3162411)) (node (lf 120409073885339) (lf 4094124061) (lf 6308986912) (lf 983045)) (node (lf 2751766563) (lf 630853) (lf 62129856929895) (lf 119856968712216))) (node (node (lf 368669) (lf 3020251173) (lf 14832738507) (lf 140754603065566)) (node (lf 47832447000599) (lf 12349530278) (lf 423388948615217178) (lf 3342663)) (node (lf 10537361557) (lf 35738356211759) (lf 131407277777095) (lf 12886007872)) (node (lf 56627600613411) (lf 98531217785703672605851654) (lf 110621361574202983892762670) (lf 139649252048936))) (node (node (lf 385055) (lf 8707709976289488486564) (lf 14027448523) (lf 3178761)) (node (lf 118209782210711) (lf 4362543129) (lf 14832853197) (lf 3187075)) (node (lf 3468267126628559306774) (lf 35738221944865) (lf 128108541313192) (lf 10200743953)) (node (lf 100617059360931) (lf 44535120453701) (lf 140203773452463) (lf 128655343566906)))) (node (node (node (node (lf 1089541) (lf 126458199326806) (lf 1089541) (lf 1089541)) (lf 128105521225897) (lf 8560262138234951729288) (lf 9445818464107210014896)) (node (lf 1319057) (lf 62126769446957) (lf 941365585509941392) (lf 3162395)) (node (lf 7969822190145161560200) (lf 4228341803) (lf 140202699579599) (lf 12885991488)) (node (lf 864779649745649808) (lf 40686628405315) (lf 7584194637) (lf 16107044881))) (node (node (node (lf 1368199) (lf 139653681234026) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 1053955576194228418) (lf 17248788669)) (node (lf 172051) (lf 3825508373) (lf 119311441649815) (lf 3178801)) (node (lf 120409073868947) (lf 106115557187757) (lf 7315431461) (lf 1187847)) (node (lf 303139) (lf 112163609419908) (lf 69826572574823) (lf 10201530392))) (node (node (lf 1417361) (lf 4094009381) (lf 15906513101) (lf 17249067249)) (node (lf 47832447049751) (lf 12282282134) (lf 122610245001371) (lf 3178833)) (node (lf 12684894365) (lf 69823350956063) (lf 130857454854342) (lf 14362402902)) (node (lf 30239724199971) (lf 118211393167559) (lf 132507192090799) (lf 117659958689846))) (node (node (lf 1302673) (lf 4228259887) (lf 13893198023) (lf 3178765)) (node (lf 1253401) (lf 8120639513) (lf 6376087639) (lf 3309947)) (node (lf 10671579287) (lf 292766964886405152) (lf 7449960491) (lf 12214255633)) (node (lf 8486285992611741450374) (lf 40136872591368) (lf 9372026984762365821102) (lf 109964048269376))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131954281152576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786647049) (lf 119311039013063) (lf 62129856946225)) (node (lf 1695879) (lf 7449600047) (lf 16040845519) (lf 3326221)) (node (lf 119307280507029) (lf 106115288719529) (lf 8523604055) (lf 1187845)) (node (lf 2214846489) (lf 141300197695665) (lf 130857723322570) (lf 12886089792))) (node (node (node (lf 1122437) (lf 126458467762266) (lf 1122437) (lf 1122437)) (lf 8560118005452542083208) (lf 12175328513094859710530) (lf 1040491)) (node (lf 1812111379) (lf 106114751783081) (lf 753732) (lf 3211553)) (node (lf 10404368998033204142098) (lf 103366643761306) (lf 1144036915530023070) (lf 14630821978)) (node (lf 2886000675) (lf 1613893) (lf 132507057873069) (lf 17046839422))) (node (node (lf 79791760605864921497911300) (lf 129205167055019) (lf 6241787981) (lf 2089087)) (node (lf 86321931657363) (lf 32989107224596) (lf 999917878962077846) (lf 3211583)) (node (lf 2214830101) (lf 12953559213) (lf 1892455) (lf 11274616839)) (node (lf 95119098552483) (lf 56630151028807) (lf 69826438324327) (lf 109962437656616))) (node (node (lf 1417373) (lf 12684992683) (lf 6376005711) (lf 3162371)) (node (lf 118207768879251) (lf 8120639543) (lf 122060489179290) (lf 3309933)) (node (lf 1302559) (lf 69823216672799) (lf 130857387475110) (lf 15704580202)) (node (lf 88859811084653856798556166) (lf 127008023044291) (lf 140203907735727) (lf 12214796342)))) (node (node (node (node (lf 1204359) (lf 119860189937736) (lf 1204359) (lf 1204359)) (lf 252227970163572744) (lf 128107132035269) (lf 62129789829168)) (node (lf 927837191354318982) (lf 11745452199) (lf 5436448841) (lf 3260687)) (node (lf 119309428007063) (lf 105565532897448) (lf 69825364418639) (lf 11274616837)) (node (lf 4362346525) (lf 1153027620096901280) (lf 130857655943338) (lf 14362484822))) (node (node (node (lf 1105927) (lf 139652607492186) (lf 1105927) (lf 1105927)) (lf 25841543503907) (lf 129206375243971) (lf 876603)) (node (lf 10403094675) (lf 132503030833321) (lf 1761367) (lf 3211559)) (node (lf 120407194837147) (lf 4362575931) (lf 6376005665) (lf 15704563818)) (node (lf 11476983971) (lf 565315) (lf 16175177901) (lf 105563317338136))) (node (node (lf 237585) (lf 1053944578930204834) (lf 7315628109) (lf 69826438225983)) (node (lf 47830433718291) (lf 34088619008022) (lf 14564376728) (lf 3211591)) (node (lf 6241361941) (lf 35738356244527) (lf 60480052314150) (lf 12482723847)) (node (lf 1368103) (lf 56630687883331) (lf 69826438291503) (lf 128654135607336))) (node (node (lf 253969) (lf 15906250925) (lf 6375989319) (lf 3227907)) (node (lf 100615985488019) (lf 66524279136297) (lf 6241869853) (lf 3342703)) (node (lf 6375612447) (lf 35738356260913) (lf 132506789159081) (lf 1106040)) (node (lf 100617059377319) (lf 8486466157489772093574) (lf 140203773485263) (lf 117660227125306)))) (node (node (node (node (lf 1597587) (lf 13422755912) (lf 1597587) (lf 1597587)) (lf 128104447402121) (lf 8560262142083443769540) (lf 141303419363561)) (node (lf 401425) (lf 1450033) (lf 114912858317001) (lf 3211543)) (node (lf 7969822190145161576596) (lf 4228358203) (lf 122610245099679) (lf 12482723845)) (node (lf 106113677910169) (lf 1597507) (lf 62129722712109) (lf 15436226662))) (node (node (node (lf 581639) (lf 139653412798566) (lf 581639) (lf 581639)) (lf 10994736881380318609451) (lf 129207314800843) (lf 2105565)) (node (lf 1677893651) (lf 8855234388183685070992) (lf 5839044630) (lf 3195179)) (node (lf 102815008776339) (lf 4362575917) (lf 51683221176352) (lf 1089656)) (node (lf 2751766563) (lf 112713432342723) (lf 69826572574827) (lf 126454038577176))) (node (node (lf 630829) (lf 3288703013) (lf 15906480331) (lf 17181958382)) (node (lf 30238650327059) (lf 12349530262) (lf 122610379350219) (lf 3162443)) (node (lf 12684861595) (lf 35738356211743) (lf 131407277777063) (lf 13422362631)) (node (lf 30239724216359) (lf 98531217821735768159698950) (lf 132507192090855) (lf 102266795671606))) (node (node (lf 647199) (lf 1433647) (lf 14027448519) (lf 3211529)) (node (lf 6715326495144419672198) (lf 8120705081) (lf 14832853149) (lf 3195259)) (node (lf 10805829787) (lf 292768064666533936) (lf 131957033337000) (lf 10201735192)) (node (lf 127005338427555) (lf 44535120437257) (lf 9372026984762366017742) (lf 131953878499386)))) (node (node (node (node (lf 73733) (lf 128657222615126) (lf 73733) (lf 73733)) (lf 128104984289417) (lf 8560262142083443769480) (lf 8892402629997261095088)) (node (lf 1450129) (lf 62126769446953) (lf 1080978823360118928) (lf 3195163)) (node (lf 1269787) (lf 279256166205571098) (lf 140202699579551) (lf 13422862408)) (node (lf 864779649745617040) (lf 13356277955) (lf 7584194605) (lf 16107315312))) (node (node (node (lf 1630343) (lf 16107110512) (lf 1630343) (lf 1630343)) (lf 129204227498147) (lf 1679437) (lf 1941725)) (node (lf 1946361877) (lf 4093943829) (lf 122609976533143) (lf 3211569)) (node (lf 837756402579759250) (lf 106115557187741) (lf 884804) (lf 1105937)) (node (lf 3020234789) (lf 1630279) (lf 62129856897103) (lf 139648178307096))) (node (node (lf 1679505) (lf 7315234853) (lf 14832738501) (lf 17249067201)) (node (lf 84022336846697872777953286) (lf 1515577) (lf 122060556427466) (lf 3211601)) (node (lf 14832378013) (lf 34638576148527) (lf 130857454854310) (lf 14630838362)) (node (lf 56628003266595) (lf 127007486189767) (lf 140203907735783) (lf 119858981978166))) (node (node (lf 1433745) (lf 7449485359) (lf 14966972619) (lf 3195149)) (node (lf 18143619768341) (lf 35737953443865) (lf 6376087631) (lf 3342715)) (node (lf 14966579355) (lf 141300197728441) (lf 495455339819909162) (lf 12215001142)) (node (lf 8486322024707295297670) (lf 43985364631560) (lf 9372026984762097385646) (lf 117660629778496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211617382f70fb1 0x1ea423c0ed0989 0x1be434548498d16 0x212e003807b0cd6) (w 0x1962426c1e103c6 0x10cc1d2484f8c6e 0x214e1f084c090a3 0x1b242ac51909bd)) (q (w 0x1b7242bc5ab0b52 0x150242cc6890dea 0x19f242dc5910366 0x164333885d8dea) (w 0x1632430c00710bf 0x199c00348638872 0x219e33480bd10cb 0x19fa434c5b50a99))) (q (q (w 0x21ae02c866d8cda 0x115c036468b8d16 0x9ce2c4858f04e6 0x1b2436c34510ad) (w 0x71442f486f89ea 0xf242a5485f800e 0x21ce05e82c290e3 0xb3243ac6370ca9)) (q (w 0x354167487783b6 0x21ee1d7853e90f3 0xc9243ec13d09c1 0x2d4162487f82b2) (w 0x220e05a84a89103 0x221606e80db1099 0x1952443c5930a7d 0x222e2f288898cba)))) (q (q (q (w 0x22361df83a70749 0xc9a447c5930afd 0x76c2a648918472 0x17d4242808e9127) (w 0x225e1d98542912b 0x1b4244cc5df0c45 0x2276346889b8de2 0x152a44fc3e10ac5)) (q (w 0x22861e884b308e6 0x228e01180210589 0x150a358c6f10d61 0x152a452c0250046) (w 0x145426448a7878e 0x22ae1a3806c9153 0x195a456c5170991 0x10dc27348af8bbe))) (q (q (w 0xd0419248b18a26 0x1a7e37c869e9167 0x1b234ec6f50d39 0xefc2a548b58b5e) (w 0x22e61f0855c916f 0x153245dc5f30ca9 0x16f42a548bd8b7a 0x22d62d688b4917f)) (q (w 0x1942460c5ad0c49 0x4f419548c38a16 0x231e27d8538918b 0x124c20048c98926) (w 0x23361df84c89197 0x14e2467c4fb0985 0x182429c48d18926 0x194446ac37b11a7))))) (q (q (q (q (w 0x1ec339869291af 0x9400f88ca8ce7 0x2366153838a8d27 0x1b2634786eb0d91) (w 0xb6246dc07b06d2 0x73c16648dd839e 0x2386159838c91bf 0x21ba471c3df0ab9)) (q (w 0x5e41c8486f89ee 0x130c20384c891cb 0x23a622f83ba91cf 0x22aa475c30705a9) (w 0x7cc11448ab8692 0xe8422983ba91db 0x1b5e37a86d691df 0xb0a478c3b30a7d))) (q (q (w 0x18943cf48f38186 0x23de1e484b291eb 0x106a432c66910c9 0x30c25448f9874e) (w 0x27416f838a91f7 0x189c3d348fd813e 0x2741c8865f11ff 0x152c3cb4901813e)) (q (w 0x240e2c9879f0bbe 0x1dec482c1c3112d 0x241e2b4856b0f16 0x162480c9010f35) (w 0x18bc3c149098cfa 0x24063cd89010682 0x14fa485c1f305b9 0x15b42c983bf11f2)))) (q (q (q (w 0x1e3c266879f0966 0x195c27d85150bbe 0x23e6050809b0cb2 0x1dea486c56d0ab9) (w 0x18b40e1879311f2 0xcb431c879b0582 0x1e8c480878705ee 0x1e4c27584a691f3)) (q (w 0xecc1e4878f0a2a 0xb740878776921f 0xb1c3bf80c305aa 0x15bc3bd81c303b6) (w 0x18940e7890f0f16 0x16cc2fd854d0a96 0x20403f86590cae 0x18e432080a1013e))) (q (q (w 0x24043c382f7065a 0x23fc47c87970f46 0x141c25948f98f36 0xefc1f087a70f1e) (w 0x241c312841b0cba 0x16442c983a70f3e 0x225c2a085430f16 0x23fe050809f0136)) (q (w 0xb341a683230f05 0x7b40f9824d0efe 0x244603f805d039e 0x1e2c489c59311e1) (w 0x8942b5856d0f3e 0x6cc0e1877b1222 0x1e6c04f809b11fe 0x226247fc7a305ee)))))) (q (q (q (q (q (w 0x2266050809f0cba 0x1912488c6270f35 0x64408046158c2a 0x1ddc48bc0c3122b) (w 0x195c32e879e9233 0x196248dc5b30b6a 0x15bc32e878b121e 0x13ec25a878e921f)) (q (w 0x247e442877e923b 0x1e3c26784b50616 0x24431687930a2a 0x88427d873d0e0e) (w 0x150423283af0366 0x164c306865b0a7e 0x20403f879f0bf6 0x73c2a5809f0136))) (q (q (w 0x24443d3891b0a9a 0x23e447f87970f36 0x1502490c9010f0e 0x216c31249238b22) (w 0x248432e890f044a 0x246c2a6854b039e 0x1e6c050809f0136 0x1e1c47c88ff0f2e)) (q (w 0x216e48887a71202 0x243e17b832f0581 0xb7405884d90281 0x243c3c183250cb2) (w 0x15340e781db0efe 0x197431086450b66 0x15042c885930f3e 0x27c03e805b0386)))) (q (q (q (w 0x73c2a6491b8142 0x246c42d877a9243 0x23fc3cb89110f4e 0x1e8c480878711f2) (w 0x344426485b8f36 0x1cf43838091019a 0x23fe197837891f3 0xb0a480c0c30955)) (q (w 0xe4c3c34911817e 0x27c04e82f71237 0x6241ab837a924b 0xd5c06e82ce924f) (w 0x97412b837c9253 0x16442e86ac9257 0x24b617882d090bb 0x63c345c68b00f5))) (q (q (w 0x15b41f0841a925f 0x19aa498c0a10136 0x1c357866b8df2 0x24d619c82c29267) (w 0x62c05fc0bf0201 0x16442c988f48317 0x41247ac0a1013e 0xecc2554207840e)) (q (w 0x14fa49cc78b126f 0x16662cc893b876a 0xb3a49ec1db0aa1 0x7e40d8493f869a) (w 0xe441a087829283 0x124c309494386c6 0x251e249860c928b 0x152a465c3b31195))))) (q (q (q (q (w 0x10f427349498b8e 0x25360fc85669297 0x1e2a4a7c1870a71 0x16cc2a54951912e) (w 0x255627e853292a7 0xb024abc3b3094d 0x13a44ab4959865a 0x257614f860e92b7)) (q (w 0x27c2ec85a30c41 0x35425a495f8142 0x258e065891c92c3 0x14d24b2c0cb0969) (w 0x70c16249678322 0x25ae0e1854292d3 0x27404d88830229 0x25be47d877692db))) (q (q (w 0x258e4b184e912da 0xb7c181811b0eed 0x106a4b6c09d0136 0x17c38583f10776) (w 0x28404d80810e82 0x25ce1df84b292e3 0x78c317829d0469 0xddc18f879f0f2e)) (q (w 0xcbc2b7856d059a 0xb9c3c3830f069a 0x14d24bac7a30efe 0x49c4ba836d0326) (w 0x19c435286a10d72 0x106c333866f0cd2 0xe641d380c5000e 0x12a405280dd077e)))) (q (q (q (w 0x24425a84b3094e 0x1cf438380a10136 0x7842a646698efe 0x88418586688ce3) (w 0x6b40d789710ae6 0x1e0c12580190342 0x163407e85e9064a 0x257c26684cf0b0e)) (q (w 0x216c31b863f0c86 0x27c04d807f00ba 0x1e3c4b184fb09d2 0x148c26c84d709a6) (w 0x14d2334c07d0102 0x19a429446a5828e 0x46a334c08100fa 0x70c16046b981da))) (q (q (w 0x25c6249853292c7 0x1dda4bac0c30589 0x227403d49778186 0x25e62c8853e913b) (w 0x190c31583250f05 0x17c02d84f909b2 0x145427c497b8f4e 0x17c02d866912f6)) (q (w 0x25ee0e185408cd3 0xe4a4bec5b50a95 0x25fe04f809d0cbe 0xe2a4c0c5ff0b0d) (w 0x10f24c1c09f013a 0x164c2a049858b0a 0x262620c878a930f 0x262e00b813d1295))))))) (q (q (q (q (q (q (w 0x27c04e834d1235 0x263632f86589237 0x1ea4c7c3c9096d 0xb7c492468d8d1a) (w 0xb3c44282cc924b 0x264e08a87769323 0x250e04f809d1285 0x171c31085a30f35)) (q (w 0x2656050809f0b66 0x265e32e85df0ca9 0xc0c4ccc0c30201 0x19a4427499b8322) (w 0x267e0588324933b 0x268603e874101ee 0x124c4d1c3b307f1 0x269e1f0878b134b))) (q (q (w 0x13041df88bf0f2e 0x26764ce87a70cd2 0x19524d4c30d0715 0x13a447d49ab8bd2) (w 0x268a4d7c777135b 0x26c62648493077e 0x26bc26580ed0f16 0x19524cec99d0cd2)) (q (w 0x18dc45f87a712a6 0x269c1df87970cd2 0x197c3c349a7877e 0xd8c48d834d0f4e) (w 0x1e9c1ac87869237 0xb9c16786590722 0x132406586370c86 0x19a404f809d134e)))) (q (q (q (w 0x26824cec99d0efe 0x1e1c1a0838b021e 0x2741b183590f06 0x1dfa4d0c77f013e) (w 0x252a4d3c77701da 0x13024a5c0170162 0x16cc2a583bf10b6 0x257c4cb86550f2e)) (q (w 0x26743cf86690cba 0x1e3c076896e935f 0x1554312496f89d2 0x27c31b863f0c42) (w 0x26542a549b38142 0x1e7c4dac7970c6e 0xefc4d787a7133a 0x216c2eb8620936f))) (q (q (w 0x18dc050809f0c7e 0x25bc26484c3136e 0x1e3c4ce879f0cd2 0xefc4d989b492df) (w 0x26bc3d3899d0f3e 0x26ce17382ce933b 0x130426480cb1342 0x1e9c3bf8669133a)) (q (w 0x25be3c7896f135e 0x129c1cc80a51099 0x142c2a5854d0952 0x26544d986510a1a) (w 0x1c1c27486631286 0x1e9c3cb873d0122 0x25be4b787a29287 0x26c1df83c91311))))) (q (q (q (q (w 0x73c2a849898142 0x26762cf8540932b 0x268624983c91345 0x32c44282dd0efd) (w 0x22842a884b7039e 0x129c1d383af1312 0x26be39e80910e0e 0x24924dac0cb096d)) (q (w 0x257c42d49b78cbe 0xe4a4ddc65f1373 0x106c2b989bd861a 0x197c4dd84a7074e) (w 0x28404f809d0136 0x250c2b949bb8a8e 0x44c184830d0efe 0x32c20d84a9016a))) (q (q (w 0x141c25384b5074e 0x27404d89bb0f4e 0x133426785470142 0x12bc27487a3135e) (w 0x8bc0d4494392de 0x1ec02c81d5037a 0x199c344867f000e 0x1b7436f86f50df2)) (q (w 0x180c2b784950ef6 0xfcc39e80910e0e 0xc2c48f854c845f 0x8bc3cf85730b7a) (w 0x2940c4818f0226 0x12d429985350196 0x26c04887070a0e 0xf442a3873d013a)))) (q (q (q (w 0x21d2117c0b5079e 0x1dfc426854d0b66 0x44c29a830b0312 0x13a406584b1014a) (w 0x27404d80910e0e 0xf3c1e886690e7a 0x196a333c0b512de 0xbdc1bd46dd8b66)) (q (w 0x1bd4344807b0506 0x167c30580590cfa 0x1c1c11081b30a82 0x1cf404f809b0122) (w 0x2f4426491f839e 0x244383830b0efe 0x14bc48f49bb8e7a 0x1a2403d82990c22))) (q (q (w 0x167c02c867d0dea 0x26ec11081b30a82 0x1b742a681cf018a 0x15cc33384b50a12) (w 0x27c04887070f3e 0xf3c1e885470e7a 0x106c254822f0f4e 0xed404d80a1074e)) (q (w 0xefc4a18787094e 0x1e8c4d784cf099a 0x13a44b784af0cd2 0x199c32e89b88ccf) (w 0x106c254822f0f4e 0x1e1c25383a7076a 0x133c050809b1286 0x12bc27489af099a)))))) (q (q (q (q (q (w 0x1a62117c96f077e 0x1ec06f868f0dd6 0x221405285090ccf 0x154425b84b3050a) (w 0xebc254854b1142 0x133c07e822f094e 0x24438384e9135e 0x8be4b784af0e7a)) (q (w 0x19a442d85e910e9 0x21d619b82c08cfb 0x1640c9891f837e 0x1be4378867f0d52) (w 0xb7c36786d10ef6 0x106c08983d50ada 0x32c232816b028e 0x12d42998535077e))) (q (q (w 0x26c04887070966 0x1e5c39e80a1013a 0x19fe05a878b01fa 0x106408a83bf1369) (w 0x19fc28387a70cfa 0xebc3c584a9016a 0x129c1d383b50766 0x28404e809b09d2)) (q (w 0x1e9a33ec79712de 0x155425985070cb6 0x1e2c20c8421077e 0x19f41d383b3099e) (w 0x28404d84e9094e 0x19a43cb896f095e 0x13f4259422f845e 0x19a61d0843c8aab)))) (q (q (q (w 0x1fca33ec6f50d11 0x1dbc047467f8c5e 0x1aa6317881e8d13 0x195a368c51f0cb1) (w 0x18bc3f649438bce 0x26be1fa853292df 0xb324dac6311051 0x117424e49b9869a)) (q (w 0x26ee07482d688bb 0x14e44dfc4650965 0x14044b349c18a0a 0xf2425c49c389d6) (w 0x1a403385b0938b 0x27260fc82dc938f 0x1b324e5c1f305a9 0x273635e86cd8dea))) (q (q (w 0xcac191815704e5 0x274628384b4939f 0x161a4e9c4350749 0xa5c11049d58b46) (w 0x66a4ebc60f0366 0x196a4ecc17702a6 0x92419149db8a2a 0x216642c807a93bb)) (q (w 0x1b241b549df892a 0xdae2df85c100f6 0xc8a364c17d0649 0x6141c549e1835e) (w 0x2796024811293c7 0x3224f3c1ad0395 0xb0a4f4c0af02aa 0xe3a4f5c32d016a))))) (q (q (q (q (w 0xcb419149ed8332 0x27c6123832293df 0x27ce13e827b0599 0xa8402c866d0d7d) (w 0x19ae33580068cdb 0x1a124fac3e11219 0xb32342c0590dc6 0x14e24fbc287050a)) (q (w 0x19f403d49f98916 0x27ee12083228cfb 0x27f62d285a700d9 0xc924ffc17f0649) (w 0x160c2724a0182ee 0x2816024811c9407 0x281e21b85eb0b0d 0x282630e847b0c49))) (q (q (w 0x282e24384790c45 0x159a506c1990729 0x12408d4a0f87d2 0x64417a83789423) (w 0x285613182b89427 0x19a2477c02d11dd 0xa44f4466988a6 0x276604e89d893d3)) (q (w 0x72a0e4c02b0391 0xb41de41cb8056 0xeee01683ba877b 0x7fa0fec03d03f9) (w 0x2740ce41ff807a 0x73601581cc833b 0x3ea15cc09f0571 0xec07c40fb8076)))) (q (q (q (w 0x3de01d80f681f3 0x1320cdc09d0335 0xe4025404d8072 0x67e04e819e8097) (w 0xad215dc09f0575 0x27c15b42b5813e 0x32601480c8856f 0x127224fc0a1093d)) (q (w 0x284251449d8142 0xee601683b88947 0xfba1f6c03f07d9 0xfc1f543ef807e) (w 0xfc601f83f087d7 0x23a2250c0a10941 0x19744af48e9805a 0x1176050845c92bf))) (q (q (w 0x279a50ac09f1429 0x7c02349e784ca 0x125604c8494808f 0x112021c01f0085) (w 0xdc1ea401f803e 0xf5601b83d6808b 0x7921e9c03707a5 0xd40f341e5806a)) (q (w 0x37e01980de83cf 0x64a150c0970541 0x25c1514193812a 0x38601980e08547) (w 0x26ea1ebc03f1129 0x16d443848958612 0x62e17a818a942f 0x2212426c0351099)))))))) (q (q (q (q (q (q (q (w 0x16f41b548858066 0x240e2d9890286d7 0x162003c66f000d 0x1a0402c466f8d06) (w 0x16634380588d03 0x1ea341c68f00f5 0x1bf4319407b8d22 0x1a3e37f86328d0f)) (q (w 0x18ca348c6f30c65 0x1bec31946f38dee 0x1a5637a86948c67 0x1ad2356c6f50d59) (w 0x1bd434846b58dea 0x1ade37c86b68d23 0x1bca36cc6f90db1 0x1bc433c46f38df2))) (q (q (w 0x1e37880068cf3 0x1b4a33dc6eb0cf5 0x1bac33746d38dd6 0x1a0e37586828cdf) (w 0x1a6a03dc6e300f5 0x1b2c02c469b8d96 0xee01d801a80b3 0x6a043c0870035)) (q (w 0xbc00d46cb8e02 0xe601c801a805f 0x6a01ec03d0035 0x20c00d403f807e) (w 0x216042801a8107 0x6a371c73f0035 0x1d7c00d46eb8e82 0x1bd63a8801a8de3)))) (q (q (q (w 0x6a37bc7490035 0x1d1400d46f98ec6 0x1bf63ac801a8df7 0x6a37fc7670035) (w 0x1dbc00d47018ee6 0x1d063a6801a8e7f 0x6a3a2c7550035 0x1dac00d47498eba)) (q (w 0x3e007808e8037 0x23a008c011011d 0x1c1404740138026 0x11e0188046811f) (w 0x7a021c0310085 0x24c023401f8062 0x10e0498042808f 0x13200fc093003d))) (q (q (w 0x9c025404d804e 0x1c161448a148097 0x1b2a3a6c02b13cd 0x1c0c01746cb803a) (w 0xe60138038805f 0x1baa371c7090dc5 0x1c2c04746eb8e16 0x1bc639386f0811f)) (q (w 0x1bda37ac7190de9 0x1cac37c46f78e22 0x1bee38686fa8df3 0x1bfa37ec71f0df9) (w 0x1cec38046ff8e5e 0x1c2e39b873e8e03 0x1d12393c7150e81 0x1c8c3a4473f8e3a))))) (q (q (q (q (w 0x6e399801a8e83 0x7a3a2c1c10a81 0xba40ed820d12c2 0x1d4621c83a48e93) (w 0x159a3aac2f312c5 0x4fa3acc03f007a 0x98c2c4475d80d2 0x9be15b826f0ebf)) (q (w 0x1d8e17f82e90f55 0x1d8c3e082eb0f51 0x1d8e0c080f885d7 0x186630b86190b0d) (w 0x1d9e04380830a51 0x1486292808b0a41 0x121c2ff80890a51 0x20dc49e87e88a4b))) (q (q (w 0x224293476b8faa 0x1dce0bf813e8edf 0x279e1a983630fb1 0x131250ac4790941) (w 0x157250cc03f0076 0x27f42c34a1b8ad2 0x9244fe8588943b 0x28860fb8566943f)) (q (w 0x1ea2511c17f0281 0x1eaa512c2f105de 0x289651287c1060a 0x289e248848d0d15) (w 0x107a514c249139d 0x4a515c4790906 0x20ba516c51d0a3e 0x206a517c82509fa)))) (q (q (q (w 0x28bc518c5010a0e 0x18ac31487f0945f 0x1d5619787549467 0x28d617d82e70f81) (w 0x28de17b82fb0f89 0x129a51cc0c312d1 0x1aaa51dc4f1076a 0x28fe0c98a3d8cde)) (q (w 0x1d12520c631105d 0x4437847458b36 0x1e4e3c98013001e 0x290e04c80950a71) (w 0x1272522c49307fd 0x25843f24a4788ee 0xa7c17983769493 0x293617482cc9497))) (q (q (w 0x293e41c84931025 0xb02528c29f0c21 0xb5a0dfc333037e 0x123c2994a5381da) (w 0x295e19782c294ab 0x29660ec81d51095 0x130a52dc1930a75 0x1d843454a5d81da)) (q (w 0x1643744a5f8f2a 0x16444a24a618b42 0x2996275895694c7 0x6fa52ac4f114a9) (w 0x13c44354a6785f6 0x111429d4a6989e6 0x29b62eb855c94d7 0x1512537c47f0cd1)))))) (q (q (q (q (q (w 0x12443064a718386 0xcb44b14a738b3a 0x4c007803c94eb 0x29e60bd839094ef) (w 0xcd453dc0c50585 0x29fe0c4837894fb 0x8fc2c44a81865e 0x2a162de88029507)) (q (w 0x12a21d5c3ab094d 0xeac0038a87817a 0x1a34424890914d2 0xed42564a898cfa) (w 0x19f4424890914d2 0x9fc14282089517 0x24c04b820e951b 0x7e41f48a76951f))) (q (q (w 0x132c1f084c49523 0x1fa254ac0ed1527 0x284a54bc80b069a 0x6141ca4a13865e) (w 0xa5c30583090a76 0x7c0e9820f0fd2 0x1ba433c81a90b42 0x242402c868110ca)) (q (w 0xed425283af017a 0x150c162832d0632 0x70c4b18541112e 0x1e943b887390c5e) (w 0xbec0df8a7d01fa 0x202a54cc62b0faa 0x18ac3ea8a990eaa 0x2a6e00f820a9533)))) (q (q (q (w 0x2a7e33c8a9d83aa 0x2f4484868110ca 0x2a644214aa1818a 0xbe451c4a998c56) (w 0x18ac3ea8a990f7e 0x2a660e1890e85f3 0x23ea551c1af0495 0xf842b34aa594d2)) (q (w 0x2aa61f084c8954f 0x2aae48483ab0cd5 0x29a425480c10172 0x22e205cc67d1092) (w 0xecc1fe4aad8ad2 0x242405d866a955f 0x12a425383b5075e 0x2ac633e884914d2))) (q (q (w 0x2aae33e8aab1091 0x258a559c4710965 0x64c4e04ab585f6 0x2a605484b4956f) (w 0x12d255cc2b10c49 0x443854abb814a 0x2afe00886f6957b 0x2b060b985051091)) (q (w 0x296a561c4510939 0xbec53e4a5b944e 0xcd619a8910958b 0xdc0188a450ead) (w 0xd40e1820a9223 0x7ec2b3420b8062 0x14e42238534948b 0x64c34186aa958f))))) (q (q (q (q (w 0x2b2e0bf84e49593 0x124c4b8814b0a71 0x64c2488a3c959b 0x28f629a853302d6) (w 0x13cc567c0c50951 0x2b2e56584de95a3 0x2012569c59f0c1d 0xcbc5254ad58b26)) (q (w 0x2b5e31d84de9497 0x289a56cc1cf1179 0x53c29a4adb8132 0x11343064add831e) (w 0x5bc29d4adf8922 0x182c52d8ae18a66 0x7c0d4820f03a2 0x19bc33c80070d56))) (q (q (w 0xebc25288410d02 0x15042a18663089a 0x202c06180bd112e 0x258c3aa82c50632) (w 0xbec5338ac50386 0x1dc439c82f91086 0x74631587d50f4a 0x167c17cc6790d01)) (q (w 0x7542a646ab8b3a 0x296e0db80b892c7 0xbfe17f819106f5 0x2b1617d82f31011) (w 0x129a571c5770ab9 0x167453844ed89da 0x219c4844ae5876a 0x6fc53e82c510cf)))) (q (q (q (w 0x2ba602c86e095cf 0x2bae01b8033096d 0x1842547c1c3151d 0x261a576c099012e) (w 0xbd44794aef8386 0x2bce05e800695e3 0x2bd60d282550469 0x26404984010f11)) (q (w 0x2be62eb855e95ef 0x2bee00880130075 0x12da57ec0b70585 0xa0c16843c18782) (w 0x5cc4244aff859e 0x3da581c46f1603 0x17cc32d4b0582fa 0xdc4358b02960f))) (q (q (w 0x217e0de885e9613 0x139c0b1845500d9 0xd5c33e4b0b89c2 0x8ca586c2cf15fe) (w 0xcaa0d3c281034e 0x12ca140c32504ce 0x13ac47d4b0f89f6 0x2c4e316883c9623)) (q (w 0x212e1e783d11095 0x67258ac1c50a81 0x18ac38c4b1782f6 0xed41d788609633) (w 0x6f458ec0c51637 0x195a58fca87038a 0xecc4804b218bd2 0x2c9614f82089647))))))) (q (q (q (q (q (q (w 0x1cea593c96b0ded 0xa2c15c4b29931a 0x9c01582270456 0x2c6439d4b2b80c6) (w 0x2cbe25a8722965b 0x2cc606581850225 0x12b2599c3e10e55 0xb1259ac2c50a7a)) (q (w 0x189c3974b37894a 0x2cee1ac82cc9673 0x21d259ec2470b11 0x7bc16d4875838a) (w 0x2d062fa808e967f 0x183a5a1c4a50a7d 0x14ea5a2c29913ee 0x8925a3c61106e6))) (q (q (w 0xae4388872b0ada 0xac13b81d703c6 0x2d260e78063004e 0x12a25a5c4cb0985) (w 0x12a25a6c151029a 0x2d341bc814b028e 0x111422384a6969f 0xa644fb861096a3)) (q (w 0xdec0a4837696a7 0x230e2e188c28293 0x2cba5aac2fd11e5 0x2a02597c0cb01da) (w 0x121c4c64a8186a2 0xd041914b57811e 0x2431786f516b3 0x17c4397800d0016)))) (q (q (q (w 0x25825abcb570522 0x19125adc98d09f6 0xb042c88b5d865a 0x1bdc27c81c30a82) (w 0x146c0c08113061a 0x1c340cb865f0cb2 0xa4013806516b6 0x2438582e700c2)) (q (w 0xcaa5adc00d0016 0x2d6c5ab4b5f8b0a 0x2d7c2734b5b8e2a 0x147c4c64b5f8276) (w 0x245ab8b5b0e82 0x12d25abc00d0016 0xf442a54b5b81ba 0x2d8e32f865696c3))) (q (q (w 0x2d8a5b2c1bd0351 0x226c0224b5796ae 0xe6e1cd842496cf 0xe3a212cb571659) (w 0x1062596c3410c6e 0x122c24986fd07ba 0x2cb40c281090a76 0x144c21b84df09d2)) (q (w 0x504126808f0036 0x5f414482b301f6 0x73c19283230442 0x2401580cb05a2) (w 0xb4013800d0016 0x1c54173806300c2 0x2cb618684250682 0xd04470c66311c1))))) (q (q (q (q (w 0x12225b5c42516d3 0x156438f84a31192 0x7fc21b856d0bd6 0x504147824d011e) (w 0x88411583250646 0x18401380650056 0x6c212834100c6 0x34005800916d6)) (q (w 0x1bf41ef841a8913 0x1644309848b0926 0x84c0ff85eb0b0e 0x9c006800b0012) (w 0x161a464c297005a 0x15b42f5871f14c6 0xf3c44284b494c7 0x152c26587230a0e))) (q (q (w 0x1be42b885bd117a 0x10dc464822714c6 0x934047814108c6 0xa5c15383250646) (w 0x4640c281970912 0x740158b2d0226 0x18c0308029004e 0x10941a087150e12)) (q (w 0x2dac00d8b570e76 0x340058009061a 0xcec33786c28913 0x12ac0a8844b1193) (w 0x30c384801d11f6 0x23cc162825d14c7 0xc541b682e70186 0x4141fb8494965b)))) (q (q (q (w 0x122459686fa87ef 0x1094006800b0012 0x34416744898e2a 0xa3c12640d186ce) (w 0x11342a14b2d8646 0x98419d86c50d0a 0x5341b68709003a 0x25ec5abc2c50582)) (q (w 0x1bdc18a81c305ce 0x3400580090912 0x109639b84250e2a 0x2662244c3371611) (w 0x109438e819105c2 0x25824ccc71501aa 0x118c4c24b0989fa 0xc8c42484df0cb6))) (q (q (w 0xcdc378886b0a2a 0x13c42798741065a 0x13a44cc88f309d6 0x1c24381801d00ca) (w 0x1cec1ab835505c2 0x1c741a686f506b2 0x2c0068715084a 0x4124c2c8fb0012)) (q (w 0x1bdc10289998186 0xdec0e782970442 0xac0c88985059a 0xc4438e82e1004e) (w 0x2438a842501fa 0x1cba102c00d0016 0xf04335472f8c5a 0x261619286f48783)))))) (q (q (q (q (q (w 0x3ec0be82cf069a 0x3400580090196 0x12bc212871d05c2 0xa4432b4b6b8e2a) (w 0x23c2f7824c96db 0xd3447f4b6f8522 0x61408a48ff85c2 0x143c1e284b296e3)) (q (w 0xb2c0d183c08a1f 0x29ea1e0c703003a 0xb844944a7b8672 0x2dce123832a9253) (w 0x196a5bac28f0b11 0xd3437a832316de 0x18c006800b0012 0x2dbe212871d0e2a))) (q (q (w 0xb3a5a0c5f31681 0x255c38f4b7785c2 0x9c06581150996 0x2de6102870d0052) (w 0x624534869701c1 0xddc5bc8257014a 0xb3c16082c306f2 0x1c741708709003a)) (q (w 0x12bc1028715084a 0x2df6237854a96f7 0xa745138a890a72 0x1c24381801d06e6) (w 0x184412f8ada96ff 0x19c453d8b7f0c1e 0x2d0400d86f90582 0x196432d865d0b66)))) (q (q (q (w 0x245bd835506ae 0x1c0c006800b003a 0x1840ce871d05c2 0xf525c0c715084a) (w 0x19ac1fd81e108de 0x29541d883ab0086 0x21ac33d86d3091e 0x38434b869914d2)) (q (w 0xfee3848703003a 0xff424782f90085 0x13241df83b307f2 0x132c187871f0402) (w 0xb3c06581150226 0x1c240148027003a 0x814386871505c2 0x109438e8339066e))) (q (q (w 0x6745c0832d16de 0x106217cc42500c2 0x2dcc397467b897e 0x18451186310dea) (w 0x1454378851d011e 0x24006800b05f2 0x1a6619b8a6885f3 0xfea369c3370585)) (q (w 0x71405e83790312 0xecc44b84ab057e 0x132c187871f0402 0xb3406581150226) (w 0xa40138a7b059e 0x12bc102870d05c2 0x1cec1ac8061033a 0x109438e871505f2))))) (q (q (q (q (w 0x45458b84c285f3 0x3ac03080270052 0x1094102870d05f2 0x23fc196898487f7) (w 0x34005800906f2 0x109438e871505c2 0x19c45a98b7e8e5f 0x1be4249872f06fa)) (q (w 0x16cc2f4801b030a 0x147c32d865d0306 0x29ec265871f02ce 0x34005800907f6) (w 0x3ac38e871505c2 0x1094102870d05f2 0x2de45348696930b 0xddc0c280e104ae))) (q (q (w 0x1c2400e872f059e 0x2f41608167095e 0x1c7438a82e10586 0x386212820505f2) (w 0x1cec28f89850cb1 0x93419680e106b2 0x18c005832b064a 0x224212871d0e2a)) (q (w 0x299437840e185f2 0x132c38f80e10276 0x81438683fb05f2 0x386006800b0012) (w 0xcbc47f818516f5 0x1c540708719069a 0x1be2070c4250e3a 0x894259856d07a2)))) (q (q (q (w 0x80c54487110a0a 0xddc14b825713e6 0x74004802b099a 0x1c0c013800d0016) (w 0x73c4948a7b0e12 0x1c8c1a682cd0346 0xb8419782c101c2 0xbe6212871d0e2a)) (q (w 0xde40c28b6b0229 0x1c341708029004e 0xd340708723040a 0xd2c38e832f0e2a) (w 0x10940318061062a 0x5dc39742f985f2 0x2aa1fdc185033a 0x1a64254472f817a))) (q (q (w 0x1a66384801d0586 0xcdc4c2c92b0581 0x1c2400e852d14d2 0xe64426804496a7) (w 0x226c3978b53094e 0x141434f868d0252 0x12d425b84fd1582 0x1c24381801d05a2)) (q (w 0x3843918a7b1252 0x109438e871505c2 0x4ec126832a96d7 0x196c5a085f50bd2) (w 0x12c437885510e56 0x2c00484fb09fa 0x127a5b7c063001a 0x2de632d89970be6))))))))) (q (q (q (q (q (q (q (q (w 0x23c5bdc1f10ac9 0x2de428d85191682 0x122c29984eb0de2 0x194004856d0836) (w 0xb4013800d0016 0x174c2be8b6496f3 0xcdc11b45d38c06 0x6f45b2c2c10352)) (q (w 0x15342e9801b0b6a 0x212403d86b70dda 0x2de437c884b07a2 0xb2c5b784b3077e) (w 0x1c0c00e8b6b01b6 0xbe437a86470e12 0x3400580091252 0x1c7438a82e10e46))) (q (q (w 0x38426683f3084a 0x1bb612b83768ba7 0x79a5bfc3370582 0x212c5c0c3cb1266) (w 0x7454485050966 0x2de25c1c7090e06 0xc8a5bcc4b3077e 0x2de427d89970e0a)) (q (w 0x1cac196856d044a 0x2e0c0d181e10582 0xb3406d81cf16fe 0x9c01585d3059e) (w 0x133449482f90dea 0x34005800914f6 0x1c5417080e10e46 0x174e38884250e3a)))) (q (q (q (w 0x1cac5bc84fb132d 0xd5416681e31692 0x1c7417087110ba6 0x133438a8723084a) (w 0x2cc425a45d381c2 0xa401385051382 0xb445b785329663 0x29a443581d316a2)) (q (w 0x1c0c00e88491512 0x2c17c86f50e12 0x29ec4948009001a 0xb840708723123e) (w 0x2d26212871d0e2a 0x2d241aa81d70599 0x174c100830f1662 0x1c7417082050e1a))) (q (q (w 0x1c540708723084a 0xdec0658b708ba7 0x9c1aa89f315fe 0x109438e82e10052) (w 0x2cc638a82050e1a 0xb3c06583fb0229 0xb840308029004e 0x81438684250e3a)) (q (w 0x26145344b498e2a 0x14d41928849065a 0x6140ce81771382 0x32c165811516de) (w 0x1840148027003a 0x81438687090e06 0x174c5a48b311252 0x109438e871505c2))))) (q (q (q (q (w 0x3400582f90dea 0x261607087230012 0xf041d884890581 0x1a645a980bd094e) (w 0x12d425b8b6b1582 0x7453d898505a2 0x2d2459887090e06 0x38439182e10ba6)) (q (w 0xbe4212871d0e2a 0xec6249861085f3 0x12ca1e0c3c9117d 0x1be432882cd0a92) (w 0xac18782250ada 0x9c006800b0012 0x1c7438a835905c2 0xbe439d8507084a))) (q (q (w 0x1332244c0e10e46 0xb8446f45d381c2 0x109438e871506b2 0x158234cc2f90e76) (w 0x1524244872b043a 0x16cc25985d3077e 0x1a641878651059a 0x1c7438a835905c2)) (q (w 0xbe439d8507084a 0x44a070c0e10e46 0x9c16780cb07f6 0x1c3417080610052) (w 0xbe439d8359040a 0x384212871d0e2a 0x1cec1ac8b4881c3 0x1c54212871d05f2)))) (q (q (q (w 0x2c6c2a140e181c2 0xbe62c888f0840b 0x12521fdc60b06f9 0x259c212c53b08ce) (w 0x9ec1bb44898322 0x1a6642e81e48ba7 0x174a38ac1a30581 0x1abc0f245d38506)) (q (w 0x2616330865690bb 0xb5416e80ed0625 0x7f2598c1cf01c2 0xc245294b498526) (w 0x196c30b865896a7 0x17bc28c865a96d7 0x137c243858696df 0x2de617b871c96e3))) (q (q (w 0x2ca25c1c2d701c1 0x2cbc39184fb0a0e 0x2ca60708b8301da 0x2de417e870d05be) (w 0x10dc2ed858696f3 0x2e1e243808e970b 0x2d060058b411691 0x1c8a39bcb790e6d)) (q (w 0xb5c06580ed131e 0x42416b498f81c2 0x13f425a410981c2 0x2de632e86589693) (w 0x3825c4c29915b5 0x14743b14b8b9396 0x13ec0c08b2f011e 0x22f42d9873b0cb6)))))) (q (q (q (q (q (w 0x240e781ef0a9a 0x1be45c182d501c2 0x2c00480e11716 0x73c16a4763801a) (w 0x70c14f82091707 0x1c7407087630dee 0x1cdc006800b0012 0x247c0618aa08ec7)) (q (w 0x1c24381801d058a 0xed4550c3af0386 0x1bf42b486f90a86 0x2c00481c3120a) (w 0xf0c1fe4b8b801a 0x19dc1fec8650086 0x1c0c00e886b1212 0x19d40214b8d8e12))) (q (q (w 0x113c1d5840110ca 0x30c0628b8d0892 0x97c0de84ab017a 0x1be41d9853f112e) (w 0x1c442b7856b0e3e 0x743b187331716 0x2c004871d0e06 0x1bea1d5c737001a)) (q (w 0x2406580ed122e 0x1d8e070800d0016 0x237248bc1cf044d 0x38425b85510196) (w 0x2e2e2f3865a91bb 0x274404784fb0e76 0x44c06580e9165e 0x107424c84cf0212)))) (q (q (q (w 0xb401480270836 0xb5a014c4af01c2 0xefc25b81098196 0xeac0708029165f) (w 0x1be41e488dc8053 0x2414388822703e6 0x38401380290e3e 0x24006802b0756)) (q (w 0x263c38640298016 0x7cc37c84ab0186 0xecc4828711044e 0x2407080270056) (w 0xae1d5800d0016 0x1cdc070876305ad 0x2401487410e3a 0x106a014c00d0016))) (q (q (w 0x2cbc07047118916 0x16f42ae872a8ec7 0x106c2458a510b66 0x1d0246ec02d004e) (w 0xefc3b188bf1666 0x6c59586f711ba 0x2c00483ab0052 0xb523b1c71d001a)) (q (w 0xefc1f086f9132a 0x384006800b0012 0x16cc23c865a91bb 0x106c2458a51093e) (w 0x9c03288dd131f 0x2c004801b005a 0x1944c748dd801a 0x2400d802d004e))))) (q (q (q (q (w 0x1c8c597800d0016 0x3843b1873b11ba 0xeac0148b2b0dee 0x1c74006800b0012) (w 0x9c015871e804f 0xa61d48542804f 0xae24582970c3d 0x1622016c29316e9)) (q (w 0xa4c5c343a98496 0x263432f82d50cae 0x2ca401343ab81c2 0x1d8e0c082d68e3f) (w 0xeae070898d0756 0x6c0f988bd0df1 0xe3c1c58663056e 0xb5414781cf13b2))) (q (q (w 0x18c45983410646 0xeac39d871f01c2 0x340058009004e 0x9c1d5873b1632) (w 0xb601681fc804f 0x18ac160826114c5 0x1bec1b680638e6e 0x1bdc4bd81c30612)) (q (w 0x2401380e1060e 0x1cca0fec00d0016 0x82432b86070cc2 0xb740e78b410a9a) (w 0x2c00486f701f2 0x26321d5c0e1001a 0x2d5a1d5c3ab0a36 0x1cec1d586f10c62)))) (q (q (q (w 0x70c18484af03fa 0x1cdc18386f712f6 0x2c004802701c2 0xe6457341fd801a) (w 0x22cc2a589630e32 0x26345b18a230b66 0x1c0c030801d0012 0x11340e185430e12)) (q (w 0x26321d5c1c30a86 0xb721d5c3ab0a2a 0x18c39d470381ea 0x25ec0fe87410756) (w 0xc1c37d86f70386 0x2c004836d0612 0x9c39b80e1001a 0x24142268aa080c7))) (q (q (w 0x1c7439b897b0a86 0x2437b81c300c6 0x8220fec00d0016 0x106214dc29b0382) (w 0xf242aa43ab93f2 0x11c0c881048e33 0xed41d9886b0cee 0x29ec2558709003a)) (q (w 0x80406186d3003b 0x1c7418586fb0e6e 0x38401381fd00c6 0x18e004800d0016) (w 0x25a439b80c30039 0x1cdc36980c30e6e 0x25a437b401d8186 0x30c00e873f060e))))))) (q (q (q (q (q (q (w 0x384006800b0012 0x3e200ec0270e6e 0x175c2c341fd82fa 0x197432b47098b46) (w 0x32c27d84b88e3f 0xb74391865b077e 0x73c59885e90ace 0xa7c57782090dfe)) (q (w 0x1c7439b80630e56 0xc2c37b81c30612 0x384013801d0e1a 0x12e6004800d0016) (w 0x1ccc391c65d115d 0x12e6031872b0972 0x1cdc1858a750ded 0x384013801d0e1a))) (q (q (w 0x2376004800d0016 0x82414f87090e65 0x3a421d82dd039e 0x237419281410116) (w 0x18c395806100ca 0x1c2c39b890f0dea 0x1bdc0e183090e3a 0x9c00e870d0616)) (q (w 0x24006800b01c2 0x4ec4ac832480c3 0x1bdc0e1890f0dea 0xc2438e870b0616) (w 0x240058737004e 0x38400e870d001a 0x1cce2f68b3c80cb 0x281c3998065011d)))) (q (q (q (w 0x1cac030897b0b22 0x1c2c48786f500c6 0x1bdc0e183090e3a 0x9c00e870d0616) (w 0x24006800b01c2 0x2625c873b1672 0xb6a005c0d50201 0x6f4162400d860e)) (q (w 0x9e18389ca803b 0x1860e081b710c1 0x5bc08040638a82 0x1532032c0d3096a) (w 0x21aa047c1d9151a 0x2964424820904b6 0x12dc23784b481c3 0x18c04780e082df))) (q (q (w 0x10a41ce406380c2 0x1582070c8a1079e 0xebc42f44b98bae 0x141c2994561876a) (w 0x14441ae86508def 0x1c3631386fe8a23 0x1be238ec62b0de9 0x1cae2d985bd0eb2)) (q (w 0x2c0239bc5e90acd 0xb9c160473b88ce 0x57e0af819a90bf 0x92a395c0090e55) (w 0x55c09f486184ca 0x256658f84a891bb 0x260a4c7c5610a81 0x1a1c1978787061a))))) (q (q (q (q (w 0x216c2bc89690ef6 0xb0c12e832d0d0a 0x191c0488707058a 0x12bc26784f109e6) (w 0x1e2c1d38419124a 0x28404d89370956 0x6e44354983877e 0x2a9433b8046932b)) (q (w 0x30c0c886d3020a 0x288e048870713f3 0x1ec34384d30a45 0x26441aa834d0cb6) (w 0x1dfc45083cf1252 0x1ddc265830b0f1e 0x195c32f87871446 0x24403e87070102))) (q (q (w 0x216c2bc86470e7a 0x296616f820107e6 0xb2c0f08b7f1561 0x152c25b85510b82) (w 0x24a439e80910e0e 0x2d944254a639142 0x129c54382cb12b2 0x1adc37984eb1692)) (q (w 0x26441aa834d1092 0x216c2bc8a63079e 0x15bc3cb879f1142 0x1cf404887070ada) (w 0x244364a639252 0x215e004885690db 0x1b2139c00904e5 0x24437406d8012)))) (q (q (q (w 0x22ae00488aa90df 0x27f245ac0091169 0x244e749fd8012 0x1d660048758939f) (w 0x286201fc009007d 0x2401e4a198012 0x21e0048086807b 0x20a01dc0090075)) (q (w 0x2450e40838012 0x1d9e0048766943b 0x28a2042c0090109 0x2450f4a298012) (w 0x29d60048a76943f 0x2bea53bc0091521 0x245854a8d8012 0x15342d98a588013))) (q (q (w 0x150c0d98225039e 0xefc20d83a7013e 0x157252cc09b0142 0x29643cb885b0bd2) (w 0x2c3c32d4a59877e 0x216c2f488b90f1e 0x16442c4885a9523 0x6cc3a685b30a82)) (q (w 0x15440e782250a96 0x26c52c8a910f2e 0x298c3bf4a59813e 0x1ddc265830b0f1e) (w 0xb7c10083f31446 0x2a461cc84b294c7 0x14d2550c29d0d15 0x1bda57dc18f09e6)))))) (q (q (q (q (q (w 0xb32580c49109e2 0x3c37d4b0b85c2 0x2c3e3bb80110026 0x151601280230a89) (w 0x2c6633182b30c49 0x4400780130e4d 0x17d432b4b1f8efe 0x7c42af4b298cbe)) (q (w 0x502597c56b1657 0x19cc3774b3182a6 0x2ce6124858c9667 0x19f40db86751535) (w 0x15341e489f71096 0x36c06a82cd02e2 0xd2442b41b785a2 0x2cf6159861c9537))) (q (q (w 0x2d061f883a30b0d 0x13ac5abc4df0f25 0x26241d388ef094e 0x1fc03e80810966) (w 0x12bc03e80810a52 0x262611785070c8e 0x28404d8973083d 0xe9c4b54b658a0e)) (q (w 0x10642b68b758ef6 0x141c050809b12e6 0x25ce4c48b650f2e 0x47408d80ad01f5) (w 0x2d406189929313 0xecc04e809b0956 0x27444b9878b0196 0xd942e2865092e7)))) (q (q (q (w 0x2d9609e84e49327 0x2d5e27d84fd16ad 0x12525c3c6df0929 0xca25c6c14715d2) (w 0x73c1124b8f827a 0xb7410a82d69723 0x2e5612d83769727 0x14e25cbc44f094d)) (q (w 0xc0c4d343fb87f6 0x15da4b6c2ed12da 0x269e2b3855d042a 0x4125ccc29f06f9) (w 0x10e426f4b9b808e 0x119c239860c973b 0x11ce2398ab2973f 0xcaa559c0c3058d))) (q (q (w 0x16442c34ba1835e 0x2a8614c8aa09747 0x47408d80ad0191 0x2b604e809b00b6) (w 0x159c2ae81f30aed 0x129c12f8a68974b 0x244383802911e2 0x13cc43540298766)) (q (w 0x183453989570b3e 0x1b3401483d50b7a 0xfe402186750cee 0x1c1c24983b30802) (w 0x235a014c8c30122 0xf561ac850d0312 0x16cc2de89f50f2d 0x194406588ce8ceb))))) (q (q (q (q (w 0x1e2c2658675059e 0x1ddc10084af0052 0x16f448687968053 0x194426683bf0b66) (w 0x1e3c28389730966 0x1e8c17683590052 0xc8c2c184de8053 0x1e0c3c9822f0c8a)) (q (w 0x18ac31484fb0f36 0x1f404086510c4e 0x19d63bf835900fe 0x79c467c1a30a81) (w 0x19d42de86071676 0xcb414c868d0d62 0x6441ea837906f6 0x199417688c30052))) (q (q (w 0x191c39e80910f46 0x8043bf835906da 0x24840d840298c06 0xcb43cb885f0366) (w 0x9242c483230bae 0x138421c813d0dd6 0x1e4c11785a309be 0x18a427d879b0f06)) (q (w 0x20432886270c56 0x1dfc1ac807f00fa 0xa43cf87a307ab 0x157c0e78b3a8ceb) (w 0x168c30f48d78ad6 0xfb2490c0a1013e 0x4f412549f58746 0x2e9e03f805d0dd6)))) (q (q (q (w 0x2e9c00a8249027d 0xc925d3c07d00b6 0x92437580b313d6 0x18ac16787830196) (w 0x161c2c48439174e 0x18a43c983590b46 0x1f403f80810efe 0x235c3cb85c70f36)) (q (w 0x1e7c33a85b305da 0x72a014c77f0052 0x19d611582290356 0x21da014c0290f45) (w 0xa43bd82e906b2 0x241c30f48d78efe 0x28404f897b0b22 0x25ea483c0290ef6))) (q (q (w 0xddc19686450b22 0x241c3cf8665053e 0xba41ac836d0c8e 0x1dfc11780290ef6) (w 0x235e46b87970b66 0x2422483c25d0a81 0x19f40a489eb8b3e 0x75c14f895d14e6)) (q (w 0x2cec3cf850b0a1a 0x235c3d183d50ca2 0xd64014877b05d2 0x1cf404887070efe) (w 0x1bac5d389408053 0x137c09e8439039a 0x13ec3c1879309c2 0x1944315879b0c52)))))))) (q (q (q (q (q (q (q (w 0x1f402e80810c4e 0xa4100822f00fe 0x1e2c0d988968293 0x2e9c37589310362) (w 0x137c09e843911de 0x1e0c3c9878f09c2 0x1e6c31484fb0a0e 0x7cc31386510c56)) (q (w 0x20411781490ef6 0x526014807f00fa 0x32c076899b0eed 0x13ec283878f0992) (w 0xa42a58651077e 0x14d20a4c1490f2e 0x5243d141d789d6 0x32c07689188293))) (q (q (w 0x70c54a895085d3 0x1e5c0f9877b0626 0xb7416b81cf0a9a 0xdb43c782f705d2) (w 0xb0a1eac0290f46 0xcb442582f7014a 0x6844e483230f2e 0x4f421c86eb174e)) (q (w 0x12cc3cd84e109be 0x32c3138793045e 0x141c25a85290c52 0x1e0c3d183d5095e) (w 0x5241a9835d06b6 0x1fc03e87070102 0xa4323873d0122 0xf56490885a8293)))) (q (q (q (w 0x16cc1ea85690999 0xf564b984af0292 0xfcc25983bf1749 0x21ac33b801e8dd7) (w 0xc0414f829b041a 0x159c2b681cf0ef6 0x2c0425983bf0aba 0x16cc048870715f6)) (q (w 0x8363c585070292 0x5441ae8907144d 0x1824302837d06f6 0x64418189670a72) (w 0x1e7c2e286eb041a 0x244383850707aa 0xa40a485b30e7a 0xd7452d420d8f46))) (q (q (w 0xa7c17f829b0412 0x1dec2e185c50606 0x15b43cf8777039e 0x22e455684cb0ace) (w 0x1cf4048870707c2 0x134217fc1490b66 0x8343c782ff01fa 0x25ac3bd43d58f46)) (q (w 0x26c05a81130616 0x12ac1d98029013a 0x1ddc07686eb8766 0xa417f878b07aa) (w 0xbfe106878f0f46 0x25da12cc2590545 0xf843c589370dd6 0xa44b682e9098a))))) (q (q (q (q (w 0x8343c787a305fe 0x113419c8a60841b 0x25ec2a182c705d3 0xc2c369877b0386) (w 0x1c1c08a811b016a 0xbfe04e809b0122 0x3b426586eb0f15 0x25b417f43d58052)) (q (w 0x1e8c01480ed07aa 0x8343cb85c70b7a 0xc4c16c42ff8292 0x2042c389f50ade) (w 0x15440e785a31242 0x16cc1b684c5077e 0x171c3cd85bd0f3e 0x1e5c17f80290292))) (q (q (w 0x2ba42444029841a 0xecc25280c1076a 0x1c1c2a0853f1256 0x30618181910122) (w 0xf56048870714c1 0x122622784490a75 0x1b9456e850d0cf9 0x1cf404885a107aa)) (q (w 0x96c130837c8dd7 0x30424486eb11af 0x171c01480cb0202 0x5242de85cf0b9a) (w 0xbfc3bb81910606 0xa63d1820d0f2e 0x19f4060c50d15f5 0x235c2d083d50dca)))) (q (q (q (w 0x171c39e80910912 0x5242de85cf0b9a 0xbfc3bb81910606 0xf563d1820d0f2e) (w 0x64429c8add07ed 0x1cf404880c110b2 0x5242e785cd0b7a 0x14fc17f87770606)) (q (w 0x8343cb87a307aa 0x12541f984d08183 0x14e4060886b0dbe 0x17342de80910e0e) (w 0x150449580290292 0x1ddc181819107aa 0x1e8c106879705fe 0xa8c0a682068053))) (q (q (w 0xdec1bc86c11212 0x1434327807b0cfa 0x1cf404887070052 0x5242e785cd0b7a) (w 0x6441ea85411256 0x1e5c17f87770606 0x29aa014c7a3041a 0xf5429f80290896)) (q (w 0xa617f87770322 0x1dec060c3010535 0x15241e4878b0ade 0x62433e89090966) (w 0x1cf40488707031e 0x1dec0608a68840f 0x1e2c24a856f0dbe 0x1c1c25988f70a92)))))) (q (q (q (q (q (w 0x81c29c85350122 0x171c3cd89211476 0x173c2de879f0b66 0x8343cb81490b9a) (w 0xa43c785070f46 0x107c1cf83ba8053 0x5260f982d88183 0x984062844d1191)) (q (w 0xb04103c2c50a86 0x24438381c312f6 0xa43c3834111fa 0x1dea106c62b0f06) (w 0x1e0c1a0820d1352 0x1e1c04f809d0c56 0xc1c1c542ff8052 0x2cd21eac09f013a))) (q (q (w 0x27cc30786110a56 0x18421fbc9930b8a 0x2e4150848d0b86 0x1c1c55286bf07ee) (w 0x344014873d0122 0xbf416281c5003a 0xfde3d182ff0eee 0x122624685c30c19)) (q (w 0x198c3cf80c307ed 0xd041ea877f0722 0xa43c3809f013a 0x1e0c10082ff0eee) (w 0x8343bd40298c56 0xe9c21040298052 0xbfe06582dc841b 0x18321eac93303c9)))) (q (q (q (w 0x193e24983f78b26 0x13822eacb330ba9 0x1bae21d8515174e 0x28404f82f90c41) (w 0x197401487a70bbe 0x183217cc0290f4e 0x13ec01487a70dba 0x1e7c24981910a72)) (q (w 0x17a432d485985f2 0x21642c9879b11af 0x124c0c8853909f6 0xa43d382f90f3e) (w 0x164c590879a90b3 0x23f601487a70cbe 0x23f430685b30cad 0x1e9c42c87870cbe))) (q (q (w 0xbe43cf84930052 0x177c2b4861e85f3 0x2bbc2a0879f0b22 0xa43d380a1013e) (w 0x216617c878b0386 0x832060c0c10841 0x1e7c2c9853f10b6 0x21643bd856d1132)) (q (w 0x1e9c050809b0f36 0x83617c878b0052 0xf6c26783bb0841 0x26c02f855d1172) (w 0x28e43bd48598142 0x3f417e88590ada 0x8342f482f90f16 0x8363d180290f4e))))) (q (q (q (q (w 0xfc425983a316ad 0x1fc03e80810f1e 0x2e8c47842f9877e 0x2166040878b13ea) (w 0x2e433b81871735 0x25ec2a081c5154a 0x7439e80910e0e 0x1bac2c340b98186)) (q (w 0xf6405c85910b12 0x1e6c17c885907e6 0x152c14285bf0b6a 0x20402f83bf0aa2) (w 0x1e5c01487a7045e 0x2d8c3c346eb841a 0x106c2b982011446 0x164c3cd858711de))) (q (q (w 0x180c050809b0b22 0xfcc10680290f4e 0x226627584a890b3 0x133c32a85150f26) (w 0xe9c3c384190cbe 0x21644bd853f1446 0x1fc03e808107e6 0x1e9c07e80a10136)) (q (w 0x24e406186eb0052 0xf0c47c46eb8186 0x14e451181e508de 0x1534308827b14a2) (w 0x644080801d0a96 0x2166061820d0f2e 0x1e3c3bf8749008d 0xb74249860b0a56)))) (q (q (q (w 0x32c42c84a90992 0x1e1c0c88101020a 0xcb432286530cbe 0x2a9433b86af16aa) (w 0x8bc04887070b3e 0x15340e780290f4e 0x30c2d9854b077e 0x2e23a4c20d0f2e)) (q (w 0x1834307848d04f6 0x8343cb854d11e2 0x2e42c887488173 0x1e1a05cc6eb0b66) (w 0x1e9c05c8303136e 0x154205cc7a30052 0x25ec3bd420d83ca 0x191419688f28dd7))) (q (q (w 0x1e8c17e88f10b22 0x1e7c01487a70cba 0x70c55947498172 0x19142b7832d0ef6) (w 0x1e6c32e859111ea 0x216601487a712be 0xe9c210856f0dd5 0x1e2c42c853f10b6)) (q (w 0x257c050809b0e92 0xa43d387a305fa 0x2e611780b90f3e 0xa8a3a4c5d91309) (w 0x21661bc837d04fa 0x2ac40c4835706f1 0x1dfc2a683c70ba6 0xcb42d989030f0e))))))) (q (q (q (q (w 0x1914310830d0616 0x7140de85910ef6 0x23c444b81c3124a 0x244383885b015a) (w 0x1ddc39e80a1013e 0x257c3cd822f0172 0x2dd21e3c0290f4e 0x26c20f84190ade)) (q (w 0x164437548f38142 0x16cc21086210ade 0xbe41ec854b0776 0x17c42d88f3077e) (w 0x8bc050809f0136 0x151c01487a712be 0x1e5a17cc3c70f16 0xa43d382f9115e))) (q (q (w 0x19dc53484a685f3 0x167c44b81c30086 0x1c1c1d9840111e2 0x1e7c24980b90122) (w 0x1e9a1e3c7a305f2 0x12d427d80290cb2 0x47406584cb0f1e 0x1ddc04e809b13ca)) (q (w 0x5406446eb8172 0x8842b681ff11e7 0x16c16281b30456 0x2d403f809f0136) (w 0x1e5c4c1855091eb 0x12a40e781f309d6 0x132c083878f05b2 0x2d405c8777015a)))) (q (q (q (w 0xb52083c0290f4e 0x41c47a48f983d6 0x1a1a083c9250dd6 0x13c427586eb8d0a) (w 0x24438386d30952 0x129a369ca7b0052 0x1c1c05e8b43131e 0x1b4a47ac73d0122)) (q (w 0x15e447a82c3065e 0x17402f85910b62 0x13ac34845b194f6 0x164c2ce8909094e) (w 0x71405e88f50ac2 0xd2c42f82c3062a 0x29ec2d88645065a 0x24402e805b0e0e))) (w 0x1e7c3c3822f0e7a 0x176014892505f2 0x41c186830b0efe 0x83c0b90eee))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696116740),(4,8191340760960827867280),(5,3209985700643312181268),(6,869295344739205270),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,1080970574069645424),(14,3758383124),(15,145140366901257),(19,127006546518185),(20,1187967),(21,8892402629997260054577),(22,8707921675158453280930),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,145138219417609),(34,12027736546106405347394),(35,145140367032329),(37,92369178460297),(38,109961364504713),(44,15089778950057228369924),(46,1153027067454890039),(48,1541626550355567458638367574507524),(49,1148594558451811162241908863297452767048679428),(50,391843955987390484),(54,112161730035856),(61,14942214005766452543494),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,463901551099191332),(84,51682885197843),(86,118759605084305),(92,1187865),(95,252219173265154070),(96,8560262142083645120648),(100,10470203538),(104,571987942692872217),(111,10256632915856673923090),(112,817072466263005420091039318083),(123,819742003801809042),(124,963857191877664914),(125,963870386419851410),(131,1153032016868024441),(132,12349530135),(164,1040432681274646678),(175,121506840690840),(183,5839118358),(197,35736074264598),(201,10625612834976808796184),(205,88521290514584),(206,105563922088092),(207,105563922088088),(211,1342104577746755623),(219,140210792108084561404427785351983341289476),(223,32439351484457),(228,11275640994),(229,11544076450),(230,11544101029),(232,17047027771),(235,6308978720),(242,10846928735012546469922),(243,10847144907794660253730),(254,963855542610223250),(255,1035927981531652258),(258,108949605043994703552189612036),(259,269890273628090750554498793476),(261,3758432263),(262,88859848086236092325756962),(279,1810577),(300,11216124833512066236456),(311,8855509141296394911912),(313,8781708628913437245584),(320,12550774938),(333,292764765124894758),(336,11215908654132681343016),(337,11216124826914795126824),(346,864788446912544936),(347,1080961229026328744),(348,1080969475564880044),(349,1080969475564863656),(372,2271899778576631463619379037601796),(373,819747501359243321),(380,140753662779513),(383,12282282007),(410,32439351353369),(437,2292187139033561434403867447132166),(461,12175256455500821782597),(468,71939794188721405495181474),(469,65289410742128094160338976),(472,62129789542448),(476,13423386818),(477,13691822274),(478,13691846853),(480,572019281995948105),(483,17181057097),(489,12027664488512367419458),(490,1338772745269375909803418336673796),(491,9408915964909761839248),(501,963883583378350274),(502,1035941177416278210),(503,1035945575865450695),(504,1035945575865442498),(507,62129789821008),(509,34156176217695445995421728),(510,529523229542110100347889260093698155266052),(530,101553901346193908850819104),(558,130306155331784),(569,7449796687),(580,69826572550223),(586,12396716465226540220488),(590,114912791199944),(591,131955422773452),(592,131955422773448),(593,131955422757064),(604,8892389116999288537254),(630,6107537476),(647,69824827482185),(648,572017631654584351),(656,139652943790294),(658,9372026984762097524950),(674,884741),(682,6107619398),(688,20855335573524494015315972),(716,876621),(745,292766964886396967),(746,2555858464789129534723152861593606),(778,9445818464656764403900),(780,1157557611157856458),(793,1801509127295025210),(807,62129789821001),(819,1582161660512826952449269436645382),(820,128656686538949),(821,14499438098204019703812),(822,1541621601013594069809542570573828),(823,14794631044877875544068),(824,60480052191267),(825,15089787958356128956422),(826,8560118009301235474568),(828,3252489),(829,552186547448575603512116961416),(830,14351918195407746891782),(831,126456320319590),(832,14610163604140780027908),(833,14794640053176776130566),(834,14942204997467551956996),(835,1819523525804507194),(836,927837191354318968),(837,1582216129875072045039775274549252),(838,14610172612439680614406),(839,1837537924313989178),(840,1751969531393949754),(841,7583899653),(842,3186967),(844,12628761323979081256974991411682344964),(845,3350807),(846,3186971),(847,3219739),(850,51683220758549),(852,128657222451259),(853,9777283325749218115588),(854,3186983),(856,3252519),(858,3186987),(859,3219755),(860,65289927187904618030112904),(868,103366643671191),(869,106663500726277),(870,3187015),(872,140754602877087),(873,5350033198674291916820),(875,3187019),(876,3219787),(878,17114579055),(881,106663500726289),(885,2555846080552074081696962081587204),(886,2398355985748245979173),(888,981891382267494490),(889,1769983929903431738),(890,873800593164091450),(891,69825163092048),(892,1035934577795940454),(893,873787398353469464),(894,900826588974825544),(895,1053948976305422442),(896,1144020968852832382),(897,118209782268063),(898,131954281685163),(900,132506923622602),(901,106663500726392),(902,1053948976305422463),(904,8560194582591139020881),(906,32989107249187),(908,56630956449865),(910,873800593164091519),(911,17114734830),(913,17114734823),(915,873798394140835894),(917,7158066364011812626543),(919,1745010707),(921,1062978720179380399),(923,1148547113099509926),(925,118478235568433871456436230),(927,873803891698974784),(928,963876983758012502),(930,7181017129),(932,140203907702977),(934,1400997),(936,1058466322244468931),(938,4362559529),(940,1071983717927633042),(942,923340188796805266),(943,1071986469458288813),(945,122607896027295),(947,9371950409822120460434),(949,9371981917425580884038),(951,1144036915530023087),(953,1004404981955256466),(969,981897980142665818),(1058,105565331071033),(1059,972895730301067417),(1060,14462598659850004201478),(1061,17115575191167699038926681480905146372),(1062,2089281327771555914135819929124868),(1063,17114579165),(1064,986402131136774339),(1065,1040453574210543817),(1066,1148538865957069002),(1067,130307899752592),(1068,752701396206807393104721936416),(1069,15705251985),(1070,14462490573459618586658),(1071,66524480462884),(1072,837765199679496354),(1073,1062978719374139562),(1074,14351864145614343290884),(1075,1541626551262151142886546465669124),(1076,62129588461606),(1077,14499483139698522718212),(1078,1067482316988178576),(1079,121510733119632),(1080,60480052453449),(1081,4026990611),(1082,4362534957),(1083,463904850238169129),(1084,391847256200241177),(1085,884803),(1086,999920078253678739),(1087,121508652867741),(1088,9999679524),(1089,1220700),(1090,2089303614319446410256819423412228),(1091,7584178244),(1092,140203907727582),(1093,140203907596495),(1094,111063761215557),(1095,508967238213648426),(1096,846779546028318874),(1097,60480052191273),(1098,106115154305177),(1099,598052),(1100,745492),(1101,3252551),(1102,12064521930267762491398),(1103,1044962121573015718),(1104,6912925775),(1105,458757),(1106,5),(1107,60480052387913),(1108,1148538315932745878),(1109,112163139592336),(1110,986406529182982294),(1111,140754603090151),(1112,1058466323385409690),(1113,12953542810),(1114,132507057225872),(1115,13355565159),(1116,1071984270166909129),(1117,1153061707843354831),(1118,69826572509222),(1119,69826572509254),(1120,9445818460806795862192),(1121,69826572312638),(1122,120409073991827),(1123,14965932064),(1124,188186231035255645813549957124),(1125,7583899656),(1126,122060220317767),(1127,7248076835),(1128,62128715800608),(1129,508967787096842272),(1130,34156250004671740967845920),(1131,140203505017054),(1132,7121289990348647768224),(1133,1582186424452580546205703156662278),(1134,851282594758877330),(1135,91813382127671),(1136,1085473625686343849),(1137,1071984270166843593),(1138,9445602263833278406807),(1139,999917328803635350),(1140,14832672962),(1141,106115154387110),(1142,70126220762173494508462216),(1143,1663173),(1144,884809),(1145,10940022933),(1146,79721841000469),(1147,56631157776457),(1148,101167352062115),(1149,753689),(1151,35738087776288),(1152,557081),(1154,598057),(1155,7248257069),(1156,14315015698961427202052),(1157,127005875314838),(1158,1071983718397690025),(1159,66524816039972),(1160,13422698503),(1161,7584178249),(1162,292764763782561812),(1163,8560118005452407636007),(1165,828742050257526839),(1166,122609908981782),(1167,35737886367785),(1169,1941540),(1170,140747220131897),(1171,292764765796040735),(1172,47833118335007),(1173,292764765124861984),(1174,544965794031935510),(1175,12961514582978916665251456569118343172),(1178,35737886236692),(1179,598036),(1181,884813),(1182,56629546901545),(1183,292766415130648598),(1185,140754603090095),(1186,62129655324720),(1187,62129789829193),(1188,69826169856070),(1189,70730351788226115544473747),(1190,1071983718196240547),(1191,51682415468569),(1193,16039862342),(1194,50583642497104),(1195,753737),(1196,3394511678278884966404),(1197,1810505),(1198,508967238280683561),(1200,51682885427225),(1201,60480052076579),(1202,10134208599),(1203,51683221053465),(1204,3758432276),(1205,557097),(1207,109963645902920),(1208,62128715956297),(1210,3758391321),(1212,1941572),(1213,884777),(1214,62129588461638),(1215,140200686059665),(1216,628946084214071732560241180846),(1218,140203907727553),(1219,7584178212),(1220,534854781291855223646099546248),(1221,70730351788226115544768659),(1222,17114579137),(1224,17115575208504905251154860534378053636),(1225,572019281391706159),(1226,118779765848888949812101124),(1227,140203907670238),(1228,30788473266184),(1230,7583670308),(1231,103366643605651),(1232,62129319895113),(1233,5369307206),(1234,7583899718),(1235,8855509139098915356857),(1236,7121289985950198530201),(1237,1153061708111864030),(1238,1810457),(1239,423388947407233093),(1240,999917324843491401),(1241,66524614680598),(1242,128657491050555),(1244,292766415130648614),(1245,101167351980185),(1246,9445602257235738886297),(1247,51682885640271),(1248,5839118368),(1249,69825095802905),(1250,463922444504735766),(1251,131957302050973),(1252,127005875265686),(1253,127005942538409),(1254,2679089),(1255,1071985916481192080),(1256,8523538454),(1257,1058459725174702275),(1258,132507124981962),(1259,455613017697830243396192403493),(1260,10805797016),(1261,140203706245335),(1262,129205234262179),(1263,2271830445472209030955562512285702),(1264,103366643736739),(1265,869298094524989473),(1266,60755311598650549368701076),(1267,864791192536604731),(1268,1269909),(1269,117269973957713831009583108),(1270,9445602263833815261337),(1271,12550750269),(1272,129205234262191),(1273,30790016966703),(1274,1035941177617612999),(1275,61026653888559),(1276,21763063082016478429577220),(1277,129205234262189),(1278,1085497818096042128),(1279,122608164495519),(1280,103366643687583),(1281,8744815157811736830106),(1282,65289410679062857581273236),(1283,1062978720179642575),(1284,9445818463007429746864),(1285,9445818460807802511536),(1286,77378373745326615895974041),(1287,1071983719337287846),(1288,65289410679062857581273238),(1289,35738289135641),(1290,131956362322120),(1291,508965588677877833),(1292,972895730032459922),(1293,1085498367583789254),(1294,8892402629445491589264),(1295,72846562340409221231902864),(1296,1071983718196175011),(1298,819747501359702073),(1300,1071985916481134736),(1301,8560293671679284551816),(1302,9408843898519362584720),(1303,139652608213087),(1304,119861129764959),(1305,14631256191),(1306,100066833408057),(1307,105564391546937),(1308,3758432281),(1309,77),(1310,18777252214764991626849522888004993028),(1311,1541621599501957116888347532460036),(1312,139652607492155),(1313,770065),(1314,1071983718196240559),(1315,114912656949447),(1316,8855256872091726307353),(1317,508942496182001705),(1318,292768064330866726),(1319,1080992566852010065),(1320,508967236401635369),(1321,118209849516185),(1322,6308864073),(1323,35738087784468),(1324,77077581267074443593982097),(1326,999917878961954969),(1327,4665206772184756009858194104090628),(1328,277331515939561721611654660100),(1329,576945649949125678216487354433),(1330,745545),(1331,66524413272105),(1332,1769965783800217604),(1334,1085496718383702214),(1335,128657827389637),(1336,7248314409),(1337,7584202829),(1338,7600842276523591581840),(1339,571993285255278369058466283664),(1340,9445737374571684036767),(1341,4362534941),(1342,3959881757),(1343,292768064666533919),(1344,35738087784479),(1345,1071986469458256035),(1346,8486367034861421453376),(1347,753683),(1348,1582141852867883077534492548710404),(1349,1582141852867735494570305571045380),(1350,7600842271575050961040),(1351,3758432273),(1352,51682885541955),(1353,1040449724912705686),(1354,1040449724912951449),(1355,9371810780636921716795),(1356,66524816039977),(1357,1067482317256630416),(1358,653663473239119232583699030040),(1359,982955523689030385706866073624),(1360,18776927656597554358921924727409786884),(1361,837765199746654375),(1362,1769938844490268676),(1363,1071983719337238694),(1364,1040453574143320214),(1365,125236871932964048252693018098949920178180),(1366,1085498367583903945),(1367,4899520520),(1368,193132550398911508487291846660),(1370,8120664105),(1371,87045869101541682988679192),(1372,77380144848956864553558189),(1373,51682885148691),(1374,62266837830567208183529592),(1375,510089935508051612032952303656),(1376,118478235595455469220659206),(1377,114912791191752),(1378,12885368873),(1379,6308864032),(1380,1582186419313723367543556622385158),(1381,120960977551519),(1382,62128715800605),(1383,753693),(1384,29),(1385,62129789337645),(1386,1053947873505157184),(1387,1157555411262070986),(1388,91817744670823),(1389,279798931323641768027426439172),(1390,51681408819221),(1391,62129789575237),(1392,6174670879),(1393,8855509139098915356840),(1394,7583932457),(1395,12629004745084392912778787161330728964),(1397,712711),(1398,7584202769),(1399,7584178217),(1400,4362567705),(1401,14647012050793897443332),(1402,1342130966160039973),(1403,13422329873),(1404,1085496718383702182),(1405,6308765725),(1406,32989107134483),(1407,30790016950294),(1408,69826572378189),(1409,118478235523397875182731270),(1410,819740354534367378),(1411,140203236507855),(1412,50033617985561),(1413,35738289102886),(1414,963140927015837300539846164486),(1415,927837191354384408),(1416,745497),(1417,139653681234011),(1418,884781),(1419,122608432717980),(1420,8892393620597372362921),(1421,170849024859902946555495235588),(1422,170849024859871421358103642116),(1423,927841590474686518),(1424,140754603040999),(1425,598041),(1426,4169256925423215099940),(1427,873790697559441476),(1428,140203236270255),(1429,1071984270166581417),(1430,8633923006041897099426),(1431,1085498367583576233),(1432,981873240057274514),(1434,59929558188052),(1435,51131921661988),(1436,1062978718233223331),(1437,571992890562502694),(1438,77380144857966264442167465),(1439,828762948495548566),(1440,71939794188745597435625671),(1442,4169450585156001128495),(1443,4169459607200273539135),(1444,6107619350),(1445,999917328266371222),(1446,499741),(1447,35738289111069),(1448,663629),(1449,118210453495961),(1450,8120664089),(1452,12953542826),(1453,51682885427231),(1454,140753327849533),(1455,8818602135206086795423),(1456,60480052453455),(1458,990912328102273171),(1459,14647174204573161676866),(1460,1085473625619234985),(1461,140203907686622),(1462,140754602549419),(1463,140203504918735),(1464,8707921669664318021834),(1465,129205167055002),(1467,35738289102870),(1468,17114734814),(1469,8781695141206178521257),(1470,60480052518991),(1471,35738289111085),(1472,138849662660683214131357996978021152636932),(1473,12349530151),(1474,1085497268340744399),(1475,14462751801482010001480),(1476,2292112851145855537342398836293636),(1477,140203907596463),(1478,18610835009308336381578962550992797700),(1479,986391685037899923),(1480,8560081976655388672039),(1481,128105386942614),(1482,4021682976133348786221),(1483,7315497028),(1484,4169256927623245013024),(1486,1058467972988494019),(1487,62129655504975),(1488,102815545712794),(1491,8670956109625988178065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2167789,get4 s2167789 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2167789 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196406580ed1239 0x1dfc10481cf05ba 0x1ddc3c3805d053e 0x1e9c49281c30172) (w 0x17617c879f0052 0xa43d3830912fd 0x191217cc0b90eee 0x1dfc42f832d1246)) (q (w 0x1dec0e1805d05f2 0x8bc1e3878b020e 0x3b416c405d8f46 0xbe61248588820f) (w 0x197c3c38a6314b1 0xf1e01487a700ba 0x10c1e388cb0f15 0x16742cf886b0cee))) (q (q (w 0x216c2bc86d311ea 0x1e7c05c80910e0e 0xb2418782010cba 0x197c3c382df14f6) (w 0x16c601487a700ba 0x100447886ab0085 0x24438383b30926 0x1e9c32e879f0172)) (q (w 0x302355c05d0052 0x17e050809b00be 0x1c060c3cd0a95 0xb4458681e10b7e) (w 0x2d405e81150196 0x167c36986811212 0x24438385930b3a 0x1ddc39e809d0136)))) (q (q (q (w 0x29ec32e879f0172 0x1e9c02e865f0f0e 0x22dc20c48cb8052 0x1b4c1d385b511fb) (w 0x1e5c46588f50a7e 0x1aac3c5805f0ada 0xc3c1008a7b0b62 0x19743cf80a10136)) (q (w 0x1e9c02e865f0f0e 0xb2418a82df0052 0x23c0ea884a80bf 0x2f432d85e90f2e) (w 0x25a425b84fb0a12 0x32c076878f096a 0x8243cd81cf05ba 0x1dec0e1829f15de))) (q (q (w 0x1c1c02f877f0616 0x2e43bb873d0122 0x197c3c3865d0f3e 0xb7c01487a700ba) (w 0xc2c3aa877a80bf 0xc3a048c0b90eee 0x1aac3c540a18402 0x63c05a8115078e)) (q (w 0x1dec19788ff0586 0xd3416780cb0142 0x17c3c180910efe 0x1ddc04e809b05be) (w 0x17432f87870172 0x243a02fc0290f4e 0xb340e782210366 0x17c04f809b1236))))) (q (q (q (q (w 0x197c3c387a305da 0x24601487a700ba 0xb3c06588810225 0x1d344f7885e8143) (w 0x27c04d82210366 0x2443c1805f0f46 0x2d42bc86d2813f 0x32c08d811310b6)) (q (w 0x1ddc04e809b05a2 0x1e8c176805f0172 0x1e1c04f81cf0122 0xa43d3805d0cbe) (w 0x26c0e180a08123 0x17c05c8777013a 0x197c3c387a305da 0x1dec01487a700ba))) (q (q (w 0x12f407d409f8122 0x4742f48567133e 0xcb405a87970226 0xb143cd81cf03b6) (w 0x70c577820910be 0x1ddc04e809b00fa 0xbb4164805f0172 0x2443bd829f0f46)) (q (w 0xd343c1865d0f3e 0x17432f8787013e 0xc8a014c0290f4e 0x137c09f8439174e) (w 0x12d43c984fb09c2 0x20406580e51692 0x8bc03f807d00b6 0x216c31c80290efe)))) (q (q (q (w 0x17c05c8777015a 0xb5c076878f00ba 0x1ddc02f80290efe 0xd6458540298172) (w 0xfe429588f680b7 0x30c17282c280bb 0x1f60c4892e80bf 0xb3203fc2e10581)) (q (w 0x4453a408186c6 0x1f4c0f988348123 0x4c00887588137 0x7f204ec029001e) (w 0x238c04e409f8162 0x3c009873e8143 0x1be2056c0290022 0xa4008800f0026))) (q (q (w 0x107423b84208173 0x8be0588b0483fb 0x27d20d6c1ad10c1 0xa3c551436388fa) (w 0xfe61838b3e878f 0x1cea210c0371605 0x178c59744bd8132 0x1aae179891e8b63)) (q (w 0x2b22369c72914bd 0xdc4254707812a 0x158601185608e77 0x28f2030c02300c1) (w 0x2342fc473d9486 0x166c58a45f78bee 0xf401d82dc8bf3 0x28b4008800f163e)))))) (q (q (q (q (q (w 0x24239fc0290a3e 0x1dde14980918052 0x8aa3bdc0490451 0xf74260477f8092) (w 0x1e1e2f886568f07 0x1e2e28e85ef0ca9 0x1e3e0148247139d 0x67c0ad80490231)) (q (w 0xbd448a419f833a 0x7bc16a47978186 0x11d4228849e8f37 0x1e8e47888148f3f) (w 0x1016202840b08c1 0x102e07380c90239 0x1e9e014800f1519 0x4fa425c0c30f59))) (q (q (w 0x56409f485b8162 0x1f0a430c4e709be 0xb8449f48818386 0x238e22a843c9197) (w 0x20a47ac1ef11d5 0x11d456140e381c6 0x240e078808291ff 0x195248ac96505b9)) (q (w 0x12426749198bca 0x24245a2867c9237 0x247e4508990923b 0x16223bdc56f0ef5) (w 0xa431f886f0482 0x248e09a83289243 0x196a42dc17d10b5 0x3cc16e49258bea)))) (q (q (q (w 0x227e2b6889e925f 0x19ac05d81210155 0x10d412640bb90d6 0xe8c21d41218032) (w 0xbb44c8443588fa 0x1bd2498c34d0877 0xa4008800f0026 0x24e614e8ad29267)) (q (w 0x16342c382910495 0x254631488429283 0x141c4b0495f905a 0x25ce1ac865092db) (w 0x541dd806b0395 0x56442d4977802e 0x139c45484df12ff 0xa40098abe9307))) (q (q (w 0x21bc21684de931f 0x3da4cdc02900da 0x267e26084c90996 0x26de01488570b11) (w 0x273e4208359100d 0x27be32b877705b9 0x1a224fac6ab10d5 0x1a2601485190a36)) (q (w 0x288e01480131579 0x294a513c2f515f9 0x9c40e54a3d8616 0x1ae618586b894b3) (w 0x4c008803f0ac9 0x296e0148091001e 0x150452fc2610581 0x11343404a63838a))))) (q (q (q (q (w 0xb041628543029a 0x1364007814094d7 0x1964148848713fe 0x195c3228323064a) (w 0x1b253ac0290cbe 0xc8c1928241026a 0xa44364aa38052 0x215e014885690db)) (q (w 0x1b2139c02904e5 0xa4026406d8052 0x12e014804a809b 0x21ba1ebc02907ad) (w 0xa4455486f8052 0x22d601488b49157 0x28b24fec02913f9 0xa40094a2d8052))) (q (q (w 0x3e014800e8027 0x2872008c0290021 0xa45144a1d8052 0x287e0148a1e9453) (w 0x2a3253bc02914ed 0xa40044a8d8052 0xa60148a9a8013 0x2a6e2ed85dd001d)) (q (w 0x2e52376c25d0dd9 0x35c5864ab384c2 0xd141a1806c957b 0xcfc19e806c957f) (w 0x9161228010867b 0x207a19fc591128d 0x13ac4aa4ac38b26 0x18bc31687f092ab)))) (q (q (q (w 0xc0c17887d89593 0x1ebc17687aa8607 0xd0c4fd43038606 0x2ba6218806c95a7) (w 0x2bf627084df026a 0xb5a581c56b1631 0x28b42644b058612 0x17cc2fa87a6945b)) (q (w 0x2cbe0fd82d4961b 0x196a599c56d0ac9 0x9ac15c4b438bde 0x1d02135c229044e) (w 0xae6009800f0022 0xf9c1f4800f007d 0x3d42ad84c8968b 0x178c3d34b578a3e))) (q (q (w 0x3cc2644b638bc2 0x3c009870096eb 0x2e6e4558644972b 0x159a5d1c3070291) (w 0x226c3404ba587ce 0x2c345d2803a974f 0x2e9638182dd125e 0xfa586c0f51619)) (q (w 0x3a416d4ba987ce 0x2eb60f9889e9757 0x209a077c0ef05b9 0xc2c5d54baf89d6) (w 0x2ec60f782dc9757 0xb6a5d9c5e70e3d 0x4ec05c4bb58612 0x27245d484c8976f))))))) (q (q (q (q (q (q (w 0x24ba5dcc65b161a 0x2ee45ba865b0ab6 0x14742fa873e8ab7 0x28825bac6570ab6) (w 0x7ec16e8ba5097e 0x2dd4329873f174b 0x9322adc55b0a3a 0x5fc19589ff04ce)) (q (w 0x147c28e809096eb 0x2eee477841a9773 0x1592599c3e11665 0x19dc0214bbd8aee) (w 0x3c607884c8977f 0xedc20d84510749 0xf4c0b8889c9783 0x6dc16882cd13ee))) (q (q (w 0x6de0ed854d08e2 0xe341c883090335 0xd1c27b88b30276 0x256c40c41db90de) (w 0x15ac114489d8c8a 0x445ca4bc38566 0x7642e5854c972b 0xd7c1b08848978b)) (q (w 0x5f405880fa978f 0x2f262188a1c81f7 0x21341664bcb80da 0x2f3e1a2806c979b) (w 0x2f464108887103d 0x20ec5e9c6271085 0x2f5e4bd87d097ab 0x20525ecc5071045)))) (q (q (q (w 0x20c25edc8330792 0x141c4104bdd8c4e 0x141c40e4bdf9082 0x2f8e4b587d497c3) (w 0x20ea4b5c96b0f9d 0x70c3e74be58c4e 0x104420184c097cf 0x2fae48087ba97d3)) (q (w 0x1fcc4018a130f6d 0x46c0ad80c897db 0x55409f415b8232 0x2fc65aa87ac97df) (w 0x189c41c4bf38ff2 0x20f4443884097eb 0x2fe64b087bc97ef 0xee25fdc2430361))) (q (q (w 0xef25fec403073e 0x1d72207c40f08b2 0x2ffe1dc83bd002e 0x20f2057c0af17dd) (w 0x1fd25f7c7fb0c5e 0x2fbc600c62b0c4e 0x300e331862097df 0x4c007875d0775)) (q (w 0x1fa2602c4e50ebb 0xb3c3f14c07859e 0x2022603cc070c4e 0xb8642287e705c2) (w 0x242443280a50955 0x150c2fc8afb037a 0x296019883d1016 0x714604ca7b14c1))))) (q (q (q (q (w 0x150c31388050a7e 0x10fc605caf7014a 0x22942628411077a 0x180c2948c070196) (w 0x303627d8bfd074e 0x1d9a607c00f0035 0x24143e747679432 0x23dc40f4a199026)) (q (w 0x189c608c8131062 0x1fd444387f69827 0x305e05880f8982b 0x3066201839f07d5) (w 0x305260dc2e70fd1 0xe840434c1d83a2 0x189c4024c1f8cd2 0x200c50b88069843))) (q (q (w 0x1fba611c7ff0ffa 0x18ac4214c258c56 0x2d92614c7f9184f 0x137a615c00f08fe) (w 0x1c0260fc87d183e 0xbac404470d8e1a 0x6c404242eb946e 0x30be0e887fa985b)) (q (w 0x1302177c2ef10ed 0x8bc26348778a2a 0x30ce120858c9863 0x30d627483a7094d) (w 0x30de41985c71071 0x30dc2de85b71061 0x30e6007813e986f 0x23bc28d85191809)))) (q (q (q (w 0x30164748b6b1766 0xb7261dc8810a85 0x2a360078a8d0122 0x1fe261ec1fb05b9) (w 0x23bc26f4c3f8c56 0x310e1e784b29883 0x2fba057c17f015d 0x2a0c0414c05980a)) (q (w 0x137c05784e4988b 0x4e4622806c815f 0x8fc2c64c45825e 0x31262ec871e988f) (w 0x312e3f583590fad 0x2b2c2c38a9b0ee5 0x23bc03484df09ca 0x2a6e4748c050776))) (q (q (w 0x19a2602c56f0771 0x313632d84df0902 0x313e2fa81f10acd 0xb5416e830b182d) (w 0x31465468c1783de 0x1622629c1390105 0x311262ac5f10476 0x1fca62bc0890bfe)) (q (w 0x18ac3fb4c598c56 0x317662c85bd18b7 0x317e17382fd0f55 0x31862c382910b19) (w 0x221c3e78a390f71 0x18bc41d4c6397d6 0x7ec1758c6298cb 0x288408a824f052a)))))) (q (q (q (q (q (w 0x17d442d82bb033a 0x1044209856d1652 0xee43ae806900d6 0x2bc60c83a70776) (w 0x146428a866909ca 0xaee4748c411536 0xe9c1dc856d1839 0x1f8a15dc2bb1536)) (q (w 0x18bc3dc42eb8c4e 0x45460ccc151202 0x3062631c19d183b 0x195c1498221061a) (w 0x25dc631865f054e 0x4fc1d385191872 0x13940578bef10b6 0x104c1dd88ef00d2))) (q (q (w 0xaec2b885730822 0xaee4748c411536 0x139409f80151281 0xeec477806900d6) (w 0x1f9a15dc2bb11d2 0xeea4bbc82317f2 0x22c56586690862 0x1d6215dc8e90576)) (q (w 0x1fe23acc09d1442 0x53c25348e998ca 0xd343f24a9b8956 0xc344ec4bf9900e) (w 0x92a60cc38d0722 0x4ce0338133010a 0x1ffa125c2130715 0x2e663e488211732)))) (q (q (q (w 0x3106308825b0c19 0x138427285190cd1 0x1ddc61685fe8cd3 0x145c2704c2d8b12) (w 0x184262bc08b18ae 0x2a144034c638a56 0x319e17b880a950b 0x32634c5070fdd)) (q (w 0x30b2635c03b007a 0x10dc5b84c2d848a 0x31b65ec884296e3 0xea54bca970ff5) (w 0x5c44244c6f8162 0x129c1e4805c98e3 0xd343f0405d904a 0x1d544014c739006))) (q (q (w 0x2dc44c04c758f9a 0x2f6c410498198c2 0x161c63085fe98ef 0x1f8c1ac837898f3) (w 0x2fec0084c7b900a 0x31f605a84aa97f7 0x1bea63fc2490655 0x273c3f246fb822a)) (q (w 0x6c44386fe939f 0x320e10882949903 0x32045fd85570eb1 0x189c38045578a32) (w 0x2fec0fb80108eb3 0x32163138bf69903 0x321441d8b550f71 0xd040ce830f023a))))) (q (q (q (q (w 0x159c4a689e1065a 0x155c3868c81090e 0x2b2c26f80c9039a 0x1044209856d16ca) (w 0x23bc5fe806900d6 0xaec1d383bb0772 0x8f41a18322839b 0x120c2438566861f)) (q (w 0x1f8c0e1885e8aaf 0xee2386c83b0f9e 0xeea0e6c1cd0ad2 0x2d924a6c4df08a6) (w 0x2ff61d38b2711de 0xaec5fe856d0771 0x321609d832a97fb 0x1ccc5fe82490022))) (q (q (w 0x73615d81cd140e 0xb7c17382db0e4d 0x20125fec03b007a 0x1b2643c7e306b2) (w 0x137c2708453026a 0xe9c443801a9913 0x307c5378b650dfe 0x67420886fa9917)) (q (w 0xee4064872712c2 0x197432289ef0682 0x2b2c27d85150e82 0x4d404380390076) (w 0x29bc5b28c8b09ca 0x1bfc3ac82bb183e 0xaec60f8a6f16ca 0x2d5444387b88773)))) (q (q (q (w 0x3ec08a897717d6 0x6740648c510df7 0x90c191832d16b2 0x313427d85190022) (w 0x1044209840310ee 0x7341d385730ae2 0x4d409d83b9002a 0x423acc2bb0cd2)) (q (w 0xee462685191766 0x1d6415d86690276 0xc3e1878c888cd3 0x7ac16a821b0361) (w 0x281410d8bfa83d7 0x1314008822f03d2 0x6740f586fb0a26 0x104c2088573074e))) (q (q (w 0xc8419684fb0806 0x15c456580c90682 0x29bc2728135002a 0xaec0e683b9061e) (w 0xb2c2a68830833b 0x2f4432884b50c4e 0x23ac17581e9986e 0x2fec2898bf70cca)) (q (w 0x191419189e10e9a 0x13ec5378acb033a 0xaec1dc83a7061e 0x6760e685730cd2) (w 0x7ae5f1862712d5 0x6746028669074e 0x1394190858c833b 0xee626e8324861f)))))))) (q (q (q (q (q (q (q (w 0x19141dd84530c31 0x114c55f43bb833a 0xaec0ce8403861e 0xee44a643bb8776) (w 0x194c32243b98576 0x2dc41dc8c790b0e 0x7341dd819d129a 0x6760ce82bb0806)) (q (w 0x4a0e6c59318ed 0xaee5658b7118c2 0xad423c84870c41 0x320c13a43b98026) (w 0xcb413a43bb8472 0xef42b781ea8807 0x6741d082bb074e 0x1f8c1ac8c0c83d7))) (q (q (w 0x1866331883d100a 0x6f4340872f000d 0x150c0528afb0bf2 0x1e9439c87711016) (w 0xe9c42286190c4e 0x29633184fb072e 0x186640287970f71 0x1e5c3df46698c4e)) (q (w 0x28f406586691016 0x198c2ba80a51726 0x9340468bd50a52 0x2b2c00c86450646) (w 0xe8415d84e5023e 0x7ac1db843f00d6 0x17441b40a5833a 0x13ec2898c131032)))) (q (q (q (w 0xd646058c068eb3 0x189c39688050fc6 0x2bcc1614877908a 0x2bec2fc81bd0d02) (w 0x1dc441e880b0a86 0x211443b87a50e72 0x2d543df487789f6 0x2ec451e80cb0cd2)) (q (w 0x4c2948bd510ee 0x29419683410eb2 0x7ac21f83b70aea 0xaec5658397074e) (w 0x296301819d0742 0x25945c941eb8ad2 0x15cc0f482eb17a2 0x11453486ce83d3))) (q (q (w 0x2f4452188a50966 0x129c5fb81e90a8e 0x4c231851303d6 0xd0c1f983230472) (w 0xe9c03683bd04a2 0xaec56584fb072e 0x6741d084e5026a 0x185c596856683d3)) (q (w 0x18e41dc41eb8c8a 0x18e431043b98682 0xee42f185670516 0x64052856b03d6) (w 0x103c15d8acb073e 0x6740f4806b0742 0xa3c1488566814b 0xee6191824d03d7))))) (q (q (q (q (w 0x189c207c9731009 0x7cc10b86fa8eb3 0x13ec29484cd0aae 0xbaa10bc5770ae2) (w 0x2fda3accbf70eb2 0x30f451e80cb0cd2 0x7c42b385b30eb2 0x32410b85130026)) (q (w 0x13ec2bb8571002e 0x251a10bc135162e 0x85a334c5930b6e 0x15c41dc832d0682) (w 0x7a403583b7014a 0x2b2c1cf8019074e 0x6741d084e50576 0x191432983ba814b))) (q (q (w 0xedc0368343054a 0x7a65d985710ae6 0xedc37d840300d9 0xa2c0fd84110826) (w 0x2c5c2bb81c9051e 0x17d45948c4f0ace 0x14540098bb303d2 0x641d380a50a32)) (q (w 0xaec56584fb073e 0x139409a80170192 0x2fba052c19d0742 0x3ec60e41c98cba) (w 0x201a0f4c57318a2 0x30541978805110e 0x7a42b381fb0df6 0x145432f86530eba)))) (q (q (q (w 0x104c0e48bef0a32 0x54c3228bff0822 0xaec057877311ba 0x13ec05284e51596) (w 0xe7c1d08017074e 0x6741d084df033a 0x6761558390814b 0x72619182890719)) (q (w 0x17f20f4cc231009 0x30d40524217890e 0xe861a18890814b 0xef2193c33d064d) (w 0x141c40f43b988be 0xef64f38a968777 0x139a1ddc6270775 0x4a201c0130276))) (q (q (w 0x7540d444138866 0x17743c7445f836a 0x194e0078a228bfb 0x1bee14080090649) (w 0x137c09a842d00d9 0xf641d2475989c2 0x161c2428c788ebb 0x423b9c439074a)) (q (w 0x21de19582950276 0x224619284d916d5 0x21246ec5191231 0x160c1944919874a) (w 0x259619e8324929b 0x18424b5c2e70fb5 0x103426149e78542 0x39401d440d8992)))))) (q (q (q (q (q (w 0x31419c82c69447 0x29ac57982c494df 0xebc4bd89630d56 0x258e0e182fb0a86) (w 0x19f43728a630b41 0x2acc60446e585f6 0x258c2e686e506ba 0x150c4bd844d011e)) (q (w 0xb12047c1c305f6 0x16843738685018a 0xd0432246e585f6 0x299c43787f512c7) (w 0x201433186e504a2 0x16442a1844d011e 0x20c43e7897b0386 0x189c3cc87650e5a))) (q (q (w 0x11b41cd408f8c06 0x29a40c7853a88db 0x7541e9855094d7 0x143455841d5800a) (w 0xe9c4bc80a495e7 0x2cb644d81d492f3 0x11825d8c1290e5d 0x21bc57e4beb8862)) (q (w 0x2a3e17d8a8e95fb 0x2fee01b80350aa1 0x152a5ffc44f0a7d 0x173c2a64c058c92) (w 0x2cb43464c0783b2 0x141c285850d15e6 0x2cb66038bfb114a 0x2cb2604c4950a75)))) (q (q (q (w 0xf4c6024b2d87e6 0x142c286868d1136 0x7042a183af0a0e 0x301c5fd83f3165a) (w 0x4ec4c741c1951e 0x2e3c5c289f10652 0x168c57e82410686 0x2cb431587c2965b)) (q (w 0xca20e0c4fb0382 0xd0c5c289f1176e 0x31642d18afd0482 0x23c2ba84fb0382) (w 0x25ec53186e48383 0x24f60db893c965b 0x2ede5518ad3179d 0x11825e7c6631735))) (q (q (w 0x168c218849b09ea 0x14cc1288b8c980b 0x13a443784a90a6a 0x70c372897a971b) (w 0x2f3c4528a3714c6 0x11942a54bcf8c06 0x14cc605c5cd180f 0x290c5e784e9171a)) (q (w 0x15e430188a51476 0xba42a14bcf8b46 0x25ec18082c10d56 0x30141f98bce85d3) (w 0x2a8a355c5a3014a 0x158405e82c3065a 0x1b9c2d0853f0a82 0x2bec17b8a630d0a))))) (q (q (q (q (w 0x1d1c38785790c06 0x3c4c746e78ef2 0x2f3e4558aa28e1f 0x28ec3e186e70f8a) (w 0x29460286ab0c56 0x302c5c646ab8b46 0x13a42538533088a 0x23c35585748dcf)) (q (w 0xbec59641c18382 0x1ca43e68a3b0386 0x15e430181c10f2a 0x25c1bd408f811e) (w 0x7c10741c1812a 0x2cb64bd87c28d57 0x14da3aec4390eb9 0x2e3642484950312))) (q (q (w 0x253e4248495129d 0x253a5b0c5cd16c1 0x253e02c886b0dc2 0x294602cc05176d) (w 0x302e0478c3f0aea 0x21ac23286df1719 0x305657d8c0d8a66 0x307643782b103b5)) (q (w 0x302e0478c0b17c9 0x2f9260fc13509c1 0x23e0478c0b0b46 0x6cc0e388970df9) (w 0x100a605c275171e 0x17f621c8b850bfa 0x1002611c4311671 0x8fc13a4c3d8086)))) (q (q (q (w 0x2e3c385823f838e 0x11a44d14c4d8482 0xf0c1ce446988e2 0x1e341e483fe8787) (w 0x302a63bc0990126 0x2bf41a182af0482 0x2982605c5a30bfa 0x2a6c2278c8384be)) (q (w 0xecc44b895711e2 0x18ac644c7ed0f02 0x15e430188a51816 0x2a6c6414c8b89f6) (w 0x322e2b78c8a991b 0x323e19782f706ed 0x1fb2645cc8b011d 0x302a648c62b12ae))) (q (q (w 0x29546464c0b8ade 0x1fb41d988f1112e 0x2294521862b1816 0x23c2b785790c06) (w 0x30cc6484c0b9916 0x168c274886f09ae 0x225c2798c829917 0x2f22641c95711e2)) (q (w 0x2eda5e4cbb700d2 0x185c322830f0862 0x2f2664585a31792 0x2f2431587171911) (w 0x302c2bc856f0c06 0x189c4094bc9811e 0x322633b8c3c9817 0x31ea645c9571815))))))) (q (q (q (q (q (q (w 0x13c45304c7b8c4e 0x23c412f8c8b09e6 0x189c4528799112e 0x2f242b786031816) (w 0xd1c322408f811e 0x10c45cd43478b5e 0xd2461c4b9b8b46 0x1394565830f18c2)) (q (w 0x168c5c28b9b0c8a 0x2f2611c83229737 0x22d2645c1350649 0xca2646c645183e) (w 0x27743804c918482 0x1f52649c87d173a 0xb0440c81c30ade 0x1c0264acc6712ae))) (q (q (w 0x324426d813d188e 0x168c64985fd10de 0x152c2378c148bfb 0x14240ea446f8b92) (w 0x1b3443286df171a 0x29bc484886b00c6 0x70c5e283af08de 0x20642b787d517c6)) (q (w 0x319c031ca8712ae 0x13a443782510b32 0x1dc439c87a50c06 0x20f440588371086) (w 0x180c03141d5811e 0x17e43b887390f4a 0x2cda031c83d0b32 0x29be3ea8be30386)))) (q (q (q (w 0x137c43284230785 0x225c0de84ab017a 0x29bc2b788190766 0x166403184f31212) (w 0x17e43b887390f4a 0x75463383c3907a 0x202c42188370bfa 0xcbc64a41d5811e)) (q (w 0x30222fec7fb1016 0x21ac33e86df0312 0x13a42fe4b8d9212 0x4ca5f1c08f1086) (w 0x1624622885b048a 0xecc02e86170992 0x10c440c83630c8a 0x15bc2d18b9d170a))) (q (q (w 0x137c6338c2f0786 0x20dc0ea8be309c2 0x176047880b1086 0x210c63383c31015) (w 0x21bc43e87011846 0x16b41a283431336 0x1740478837157e 0x17f42788c8283ab)) (q (w 0x1e943018bef0af2 0x1f542b788190e72 0x7541968843156a 0x1daa02ec08f00ba) (w 0x1ce43d287e9036e 0x20dc2a183af0ee2 0x76a0dbc7d50386 0x1914191886f04c6))))) (q (q (q (q (w 0x8c422f41d58682 0x1fec0df8ae70dca 0xed41d781b703aa 0xbec4bd85430b22) (w 0x1f541f981b78386 0x1ce43d286030aea 0x17433188370ee2 0x32320dfc08f1086)) (q (w 0x756331834112b6 0x198c321863f1139 0x76c5cd8bee83b7 0x6fc2b7881903aa) (w 0x176047805d0cc6 0x1f541808a6f00c5 0x20dc4bc8c051086 0x30bc047880b0aea))) (q (q (w 0x198c0db4063811e 0x15d43ea83f300c6 0x1dc439c87a50c06 0x18e04788371086) (w 0xff20dbc8f71049 0x6f425580bd0186 0x97c48486810cf2 0x225c4788afb14aa)) (q (w 0x1dc439c87a50766 0x80402e84fb106e 0x202c031856f1032 0x6dc41b41bf811e) (w 0x306419241b79032 0x18bc64141d58682 0x20f42ee8c0283b7 0x76c21f8599093a)))) (q (q (q (w 0x1e9430188f10b22 0x7543fd88190e72 0x6dc2898517172a 0x15bc0df82b30cc6) (w 0x23c02e84fb00c6 0x18e31587ac80bb 0x279a047c74d0441 0x6de03d8adb0d82)) (q (w 0x25cc0dfc8c315e5 0x1fac3eb83590ce2 0x18ac576874f0fe6 0xb5442288a318b6) (w 0x136c2ff832904ee 0x26dc2c685b30902 0x1d34108821b04e2 0x16ac12884f70ae6))) (q (q (w 0x2eda0edc05d10de 0x16f462c421189ea 0x163424085fe8437 0x16ac38282a5136e) (w 0x7fc0728b928463 0x1dcc2b9803d051e 0x17443785ab014a 0x25cc0f181be8787)) (q (w 0x1f5c2a683590ce2 0x18ac3a787f30fd6 0xc2c45181bf95da 0x9d41e1822105be) (w 0x316c10d8231047e 0x15c42b980490422 0x21bc2d5825109ee 0x316210dc1db00ba)))))) (q (q (q (q (q (w 0x200a118cc5b15b2 0x8c411043c385ee 0x31740df42318092 0x8c416f830b1146) (w 0x86c1a1826d18b6 0x15cc437825103b6 0x295a0dfc05d0ae2 0x25e447e41db85ee)) (q (w 0x1834245821b8b7a 0x280c49142318b7a 0xd644d943fd826a 0x7941e980d90542) (w 0x1b34432867d0d7e 0xe64484886b0d5a 0x9ec22288cf08ca 0x2fec45e88bf04ae))) (q (q (w 0x14fc576860f0c1a 0x8042de85410046 0x1742b883f30ae6 0xff462d8c5908bf) (w 0x19142c888570286 0x15d60df805d0cca 0x2afa2d6c86d18b5 0x16b44c08c5b0862)) (q (w 0x16b62ba81bf00ba 0x1f5c3f7850712e5 0x86c31584cb0fd6 0x17f62de80490616) (w 0x9b6138826d0441 0x27940c084cb0a51 0x55c0b08009140a 0x2b64136834b02ba)))) (q (q (q (w 0x10c455f8c590bfa 0x1245b889810f3e 0x15d40df85710ae6 0x15d4320805d0b5a) (w 0x194c4f88c3e8013 0x19141088c3e82af 0x13dc1fe8c3e82c3 0x24332816110ae)) (q (w 0xe9438541bf80ba 0x308c5f58b650812 0x29455f84f50862 0x6fc61f886d04db) (w 0x2602e85710012 0x11e43c186f7103d 0x86c2c9848b093e 0xd6c56d41bf8462))) (q (q (w 0x1bdc2888afb0ca2 0xd2e313881f0a0e 0xd445281bf0996 0x129a0dfcc370a9a) (w 0x1c6c402898712b2 0x6fc2bac7530f0a 0x15820dfcbf50092 0x2a1c443854114f6)) (q (w 0x200c41882f70b26 0x9440df87950ec2 0x191427484f510de 0x8c1a541bf97ea) (w 0x15342a084cb006a 0x9442ba834b8462 0x31ea2bac4e910de 0x1541a583390296))))) (q (q (q (q (w 0x88418582df08be 0x15040d988bd039e 0x30dc024860f052e 0x2fd433281bf0b22) (w 0x1742b985710012 0x245ee80091842 0x2afc2c987f480ab 0x1d9a0dfc4f50aea)) (q (w 0xe9414b832110ee 0x18445b284e509be 0x86c245879f092e 0xefc0528c370bee) (w 0x321a1a5cabf117e 0x274432880cb1726 0xd2c265881f0a0e 0x189c61b80490fea))) (q (q (w 0x15340e7862b037e 0x240248c3717ea 0x17402a85730ae2 0x245ee80550c82) (w 0x277a004c00917ca 0x14d429d83b50a1a 0x46c05a8185095a 0x39c00d40558232)) (q (w 0x32c4e888210eba 0x16ac54180a500aa 0x1e741f984e910de 0xa9c00740558ed2) (w 0x73c12282210036 0xefc5a0855118ae 0x1e7c218874d0832 0x1dcc4c0858916e2)))) (q (q (q (w 0x26cc3f241bf814a 0x274441086b90c96 0x215c0cc811b0196 0xc340248055037e) (w 0x1562e785cd0b66 0x21220dfcbeb1545 0x7142b0886b01b2 0x215c2a0853f0286)) (q (w 0x18ac3fb81bf0b22 0x20843738a3b13a2 0x105420884cb17be 0xfcc2e685cf00aa) (w 0x1563b487310f3a 0x1e7c24f847b0b15 0xefc11084190e9a 0xab42a6854b039e))) (q (q (w 0x23f21a5c4f510de 0x2941a589810f3e 0x1064458849e8697 0x152c4e883bf1042) (w 0x46c0aa80cb12f2 0x16a442b8199023a 0x15418680490696 0x22145da87e48697)) (q (w 0xf44065854d039e 0x208425a854b079e 0x1541a584cb17be 0x31e202ac7310f3a) (w 0x117e230834b892e 0xa427a8431014a 0x245fa80551156 0x15602e85730ae2))))))))) (q (q (q (q (q (q (q (q (w 0x88423d874d0b15 0x86c0e7879f093e 0x21bc2d582ad117a 0x24186804909ea) (w 0x15402e85730ae2 0x10641df88be895b 0x12405289810f3e 0x15402e85730ae2)) (q (w 0x23bc33d44ad895a 0x22c424f84e509c2 0x12b42c882308aeb 0x1742b985710092) (w 0x51c39e44ad80aa 0x141c4e884a90a6a 0x1d045c78c248b5b 0x1d3443185ad0bef))) (q (q (w 0x16ac156823f0442 0x3f4274886f04a2 0x19422fec30d06da 0x274413b8a6918e2) (w 0x17fc1e885ad0a0e 0x8843a685890bee 0x3f412882ad047e 0x17de2de830d06da)) (q (w 0xa9c2ff8bb70751 0xe2a1d4c1cb0442 0x6da10cc1b10432 0x12342cf86510506) (w 0x1384308860f09f6 0x8840b3812f052e 0xea410c874d048a 0x17dc03681430332)))) (q (q (q (w 0x2294186836d0402 0x22fc5fd85bd15da 0x1dcc5b888bd039e 0x275c2a041b797d6) (w 0x17f40db42198b7a 0x6de45e81cf114a 0x6dc45584f517d5 0x22f40e782190b22)) (q (w 0x12b420a84110996 0x15c4004830d0092 0x6de02a805d0ae6 0xa842998a690d7d) (w 0x130430884fb04f6 0x22fc10d83bf0916 0x167c4528aed117a 0x16f41b682010462))) (q (q (w 0x1f8a10dc0490996 0xf3c0658885001a 0x164c40f89d116c2 0x22f445f81cf0432) (w 0x12410d88a515da 0x15cc2b88009061a 0x6dc02a85bd00ba 0x39c441811880ab)) (q (w 0x22ac156823f0df2 0xc3427484f510de 0x2e44f88c58836f 0x26045b8843118ae) (w 0x2bc42d81188433 0x22ac1a4843109ca 0x6dc10c80af8682 0xc3402480a50eba))))) (q (q (q (q (w 0x46c0aa8574836f 0x215c27b8199023a 0x1240db82198b52 0x9442d641b7861a) (w 0x86e39484e910de 0x46c1df81850755 0x25e425a80cb0966 0x1240db8be1103a)) (q (w 0x2a8c62c411b861a 0x1fca0dbcbeb1156 0x27940aa862b12ca 0x6dc2d488570332) (w 0x207425a821b0196 0x105420884cb17c2 0xc341b680fd0236 0x2402a8bdd1066))) (q (q (w 0x15602e85730ae2 0x22ac1568c4d187d 0x46e3ae84f510de 0x2dc42188c5702ad) (w 0x29408d875d1302 0x15cc2b8800900aa 0x29408d80af00ba 0x15cc004830d0092)) (q (w 0x1742b884cb00aa 0xc3402484cb0432 0x1742b985710012 0x18ac12087f88237) (w 0x1e7c24f847b0b16 0x21bc25983bf0832 0x5564118bd909ea 0x2d9459c87730e15)))) (q (q (q (w 0x10643cf8c3f02af 0x2f640aa84b3077e 0x1dcc62641559046 0x6fc1a0886f055a) (w 0x105431587f90682 0x15c402480a502aa 0x27420aac05d0ae6 0x6de2a0856101b6)) (q (w 0x18ac3fc813512c9 0x46c0aa85a910ae 0x7fa004c0550012 0x2f9208dc28f035e) (w 0x18a004c0550012 0x13a4004821111f6 0x18e1208b8e80ab 0x2fc20aac2fd0f59))) (q (q (w 0x10c40dfcabf0c56 0x1994322832d1302 0x86602e80550012 0x14f406884891515) (w 0x25d453187d709e6 0x73c47584a90956 0x24cc061854d04ee 0x1d3c3c087ad02aa)) (q (w 0x316c31585bd0e2e 0x1d7462b8b71179e 0x10c44c040d1814a 0x15cc10c80d10437) (w 0x154004805d0ae2 0x191419681be81a3 0xd2c5f541bf8cca 0x6fe0df82198862)))))) (q (q (q (q (q (w 0x194406782830e75 0x141c4e88065003a 0x1eb43f781550186 0x22fc45e8aed0c56) (w 0x22945e78c5b0b7a 0x29402a80d1037e 0x86402e85710012 0x29402e857100aa)) (q (w 0x3464d687b680cb 0x34410c8bb718b1 0x2402e857100ca 0x189c3dc4065814a) (w 0x13a40dfc8fb01a3 0x34210cc0650012 0x8c63328b5d16aa 0x18ac5aa8a631191))) (q (q (w 0xbf453981bf09e6 0x30dc57688a50f72 0x2fd4118836d0c4e 0x2402e80650432) (w 0x21bc2d581be80cb 0x21b41fe421989d2 0x86442b8c5b0463 0x91602e800900ca)) (q (w 0x1acc1e981b703c9 0x16434283990daa 0x6f40e2827b091a 0x2b7c5fd88bf117a) (w 0x14fc576860f0c1a 0x6de2de88a50a82 0x80442b8143048a 0x15c41f980650b22)))) (q (q (q (w 0x6fa122c05d0ae6 0x2fd410081b709e6 0x240328591048a 0x1742b9857107e6) (w 0x18ac11887f2836f 0x194004821910ae 0x260db8bdd036e 0x3cc20684d90165)) (q (w 0x5841368c3e80cb 0x17400485710cca 0x6de2188bce82c3 0x158429f415782ae) (w 0x55c61f41bf8a82 0x174052816100aa 0x13dc11840558012 0x15461f815790ae))) (q (q (w 0x260048be50012 0x129a02ac1b71301 0x1fec53e890f0ac2 0x1e942748211150e) (w 0x132c20c41618ee2 0x3841ce8825077e 0x167448486d710ca 0x298c2b081bf037a)) (q (w 0xb0c53e890f017a 0x1e7c2188abf0ff6 0x191419689810846 0x1ce43d284d302c2) (w 0x210441b85790ee2 0x27e43df41618092 0x1e941f9820102c2 0x2f42b041618e72))))) (q (q (q (q (w 0x1fec19782c3036f 0x55c2a0853f0286 0x25e40b0859110ae 0x202c3b887a518ce) (w 0x1fa4494882482c3 0x88420c830b0996 0x2ac44fc87bf0092 0x1ce43d283f30402)) (q (w 0xa5c14c83bf0ee2 0x122c246860f12fa 0x6cc0de81c5039e 0x15042a6860d074e) (w 0x164c2da8c67110e 0x202c3328161107a 0x210442185710ae6 0x586004883700ba))) (q (q (w 0x90403188630e01 0x1c0407282da8423 0x8843f4874d10c6 0x21940d481cf03c2) (w 0x150c16083af0632 0xc3402487710e72 0x86429e84a68433 0x29f40df859d1212)) (q (w 0x2a1c3b887390f4a 0x1d7403287008463 0x1814570884880cb 0x1cf425a42458b82) (w 0xc660ef854c84db 0x142412288651092 0x28ec0df886b1212 0x19441288a104da)))) (q (q (q (w 0x12a41d780b5018a 0x1e941188c1b094e 0x2941b687710e72 0x1fec2748a8701fa) (w 0x944156823f0422 0x20dc27a886f1156 0x14f425540659082 0x2ba2122c2c50423)) (q (w 0x216c38084e5047e 0x4640cc838901ce 0x1d7426580af023a 0x2192057c30d0092) (w 0x12940de80e181c2 0xab411f82310432 0x1b5c2bc877109a6 0x1e9439c8a7d1212))) (q (q (w 0x314210cc0bd14c6 0x44c0b280fb01d2 0x10c410c806d0332 0x210441b898116e2) (w 0x209405a830d0092 0x8c620a811c8433 0x864455838517d6 0x167412280b5015e)) (q (w 0xc3402480a51082 0x1fa2057c7fb00ca 0x132c44a8825123e 0x2dc40ad8701185a) (w 0xc6c39780cb0ee6 0x6dc05182c3062e 0x14fc0df81b3075e 0x1e9453e80af0a82))))))) (q (q (q (q (q (q (w 0x29441b87710e72 0x1fec032830d0092 0x225447a8b94815f 0x1940578c1b16e2) (w 0x191410d88aa815f 0x15cc0328055015e 0x24421805d0ae2 0x26b43df406582c2)) (q (w 0x209462b8c2c815f 0x6fc05180cf0e02 0x11c2188103048a 0x19dc3b98b711302) (w 0xccc4ba8aa50366 0x1543fd82c3066a 0x1efc06182fd015e 0xfcc2b9820100ca))) (q (q (w 0x1dc439c87a50ae2 0x240b0805d1086 0x9ec3074055814a 0x56a032c5c10a9a) (w 0x2be024830d0996 0x36406b83d30419 0x16fc56d81230e5e 0x194150860f0c26)) (q (w 0x1abc35f86cf0d1e 0xed41d7886b00b2 0x6f40e2853f037e 0x164442b81430a82) (w 0x804269857900aa 0x1e942b883f30ae6 0x17442087710e72 0x5841b68009106e)))) (q (q (q (w 0x21945348a8680ab 0xa840d186bd0d7e 0x183c43483af04ae 0x1e944c3806517ee) (w 0x16d42c987710e72 0xdb402a8841107a 0x20dc2b9820102c2 0xea004c05d0012)) (q (w 0x145432a405581ce 0x33e624800880bb 0xaea0adc65d0011 0x176432a41618872) (w 0x8665148084841b 0x2daa10dc4a50a85 0x2dac00442bb8a2a 0xae443886fc8637))) (q (q (w 0x2e4008800f0026 0x1fb2199c5b30bce 0x18bc3f987ef11ee 0xe164ac890e8697) (w 0x13ec1a5c34b1821 0x2406782bb0636 0x201454c87ce8753 0x12945c643ab8c5e)) (q (w 0x22842cd8bc512d2 0x1f0c61d8afb0b32 0x1fd43f587ef165a 0x290c38b874f0fe6) (w 0x145430183ab146e 0xfcc2b7831b09f6 0xea600480cf0752 0xecc4d1852b094d))))) (q (q (q (q (w 0x204c40f8c110792 0xccc32b43ab9062 0xc6c28d85190576 0xba2199c00902b6) (w 0x1cb440287cf0386 0x11bc5c642e99486 0x166457d8bc50e8a 0x1c843ad87ff0f92)) (q (w 0x17e443543fd903a 0x14cc0a384950dbe 0x166425488a10a6a 0x12ca237c8a51486) (w 0x17e42cc8277182a 0x11bc3b088030172 0xff652183fd114a 0x263c0e18b37164d))) (q (q (w 0x250c61580110026 0x146c28c83fd09d2 0x180c27d82e9146e 0xc6c19983f30ade) (w 0x56c15d83a9019e 0x31dc3c4415b8012 0x137423042e98f2a 0x70c53386e48637)) (q (w 0x15bc51d87cf12f6 0x1e6439683ab0fea 0x18bc3f743338c06 0x2ecc31789328753) (w 0x23741998b6b0a36 0x56c33082bb019e 0x185432b40cf8012 0x198406783411122)))) (q (q (q (w 0x2e12067c00902b6 0x1974106415b93fa 0x1a2215dcc65041b 0x33c5bc83339766) (w 0x115427340cf8012 0x5dc0a98c388757 0x5e60bc82d687fb 0x2b6a237c2ad0715)) (q (w 0x84c11f44ad866a 0x196a0e3c1c70362 0xc5c4c845758bf6 0xebc4ac82e70582) (w 0x13840be840c862f 0x150412b860e8b37 0x2ee42480bb0b3e 0x252c273845509c1))) (q (q (w 0x2242fd45ad8162 0x29ec33745e78116 0x18cc17b8a3b14c6 0x17de38b87810fd6) (w 0xc5a2fec32f100d 0xc5e3ff84a71142 0x1af4151859d1275 0x8d435d86b50d0a)) (q (w 0xb0c18f8147034a 0x704647832f06f2 0x37442442358dda 0x228c11a890e8c2b) (w 0x1e1418b87d8846b 0xc7a18bc8030ea6 0xcbc647823504f2 0x9dc5348614846b)))))) (q (q (q (q (q (w 0xc5c53182cf1142 0x1e143ec87ff015a 0x228c11a88030ea6 0x2b41a68b1e84f3) (w 0x18562258bfe862f 0x1eaa30bc65b0011 0x213c004463f91f6 0x190e0be8b928c83)) (q (w 0x190c3bb87a705b9 0x191c26985f68c87 0x10342cd87a68bef 0x9e618b82788b37) (w 0x4e403681c70105 0x18e432c412f825e 0x17dc2cd8279025e 0x16042c28643108a))) (q (q (w 0x2e7426f811f0862 0x8042bc864109c2 0x17c42f780cf0ae2 0x244c680090c2e) (w 0xf52097c0cf0ae6 0x6f42a68a87075e 0x164c4c38065094e 0x1fcc3fb87f50b6a)) (q (w 0x139a0e3c7170e9e 0x22c00b8433027e 0xc5e4ac898684f3 0x1d3c3fb87810fea) (w 0x1d940db43d5804a 0x243c161862f028e 0x2012219c3790382 0x201c3a98785062e)))) (q (q (q (w 0x10ce1978432862f 0x10cc18bc025062d 0x1f8a219c4a7108a 0xc5c1a6859b8c5e) (w 0x8d218bc4a70866 0x18bc40287e3069a 0x221428484b4846b 0x19443488a11562)) (q (w 0x164c1d785b50ce2 0x1e043fa87d70fde 0x943a787f30fee 0x20742da88208867) (w 0x10cc12a857e8bef 0x164c44389870b6a 0x9563f987f70fea 0x10ce40282ed0fc5))) (q (q (w 0x29a403281bd10b9 0x164c2fc898710d2 0x1fdc3c087f5038e 0x10f2320c7170fe6) (w 0x2c4034899f07b2 0x1eea1ecc40d10b6 0x2012321c8070f2e 0x943cc8765070a)) (q (w 0x13a425381c70c5e 0x33c2b98201025e 0x18bc32041c78592 0x103407680cb0c32) (w 0x12042fd8c170592 0x15c40e384e109be 0x185c2f385730402 0xf520e3c0cf025e))))) (q (q (q (q (w 0x4bc27484a7062e 0x95218bc1c7019e 0x12041ec8845046a 0x138426f811f0846) (w 0x8042b881c7062e 0x4bc30b85e70ae6 0x4be004898d019e 0x1ee20e3c1910f71)) (q (w 0x1eb211ac81f10f2 0x201212ac7eb0f2e 0x18bc41c4317921e 0xf5625282c2870b) (w 0x6da1ecc0db059d 0x19ee2548641818a 0x284a347c62f0ff1 0x1ef43f386bd869a))) (q (q (w 0x1fe420680eb01ea 0x10360678571025e 0x152a372c29906ed 0xd341ec86e50e76) (w 0x6845c987e705c2 0x138409c817d0e16 0x1e8439a884f173a 0x17bc32981670b66)) (q (w 0x1fe4404832f0be2 0x15cc41f840d1046 0x194c4048835019e 0x185c00485f10bde) (w 0x314c27040cf825e 0x33c474440d973a 0x263400440cf825e 0x25fc27340cf819e)))) (q (q (q (w 0x222c329412f89be 0x1b961d988188c2f 0x20f2373c011181d 0x205237ccc370b6a) (w 0x274440f47018766 0x1f24577881e8e7b 0x1fcc31788308e83 0x1d9e4f481128ebb)) (q (w 0x1fb23b5c1b3122d 0x1e0e3e18773920a 0x213e3d7834d0f55 0x6b663081ad0b19) (w 0x201242ec32f15e1 0x18bc37f48778c5e 0x282424e48799266 0x193c3fe46258c4a))) (q (q (w 0x2f7c5244883900a 0x1c42448c8210f76 0x193c4084711877e 0x6fa44ec8331062) (w 0x28ec458ca6314c2 0x2bac317879911bb 0x2f435488a30c06 0xcbc17b82c314f6)) (q (w 0x1532475c87718ca 0x245e2e588fd83c6 0x298c45089090cfa 0x2de43fd491f9476) (w 0x23ae47587f50c4e 0x18ac3b887a511b9 0x228c1618a7d017a 0x248e2bc832f05ee)))))))) (q (q (q (q (q (q (q (w 0x309c491862b1015 0x248e475820d0c06 0x173e1ad85cf0ca1 0x298c00080d91511) (w 0x1c5c2bc88dd91ba 0xf442e7874f0f02 0xbdc4e884b315f6 0x1fbc3f587fb0a0e)) (q (w 0x83449187f30ff2 0x382475c60311d6 0x38602c89090db6 0x28ec53181bd036e) (w 0x164c0df4923817a 0x252e41f87a10eda 0x6fa4acc5bf1091 0x6f40db80e10b3a))) (q (q (w 0xcbc16182c1038a 0x17042e9854c81c3 0x25960328a8a836f 0x1db439a887301c1) (w 0xcbc41188350f42 0x15e426980e1907e 0xc662e0831890e7 0x14244bcc1890a69)) (q (w 0x31541fe89e492ff 0x4bc42b80c904f2 0x10e427b886f09ce 0xb5a064c70b173a) (w 0x23e406480e581ca 0xb7c56282e10fa6 0x32456888728193 0x309c42e87bd18ca)))) (q (q (q (w 0x2192064c8eb1012 0x2a2448485bf0182 0x298c0df81bd0b3a 0x1e3439081b70183) (w 0xb0c06280bd0eb6 0x243c17b8a81065e 0xff61a88a7e84f3 0x97c495852f0c25)) (q (w 0x14bc1bd470b84ae 0x142462148738c22 0x23ae4848a8910ca 0x21923bfc30d0efd) (w 0x21ac48488490632 0x18ac4c68842931f 0x26b60bb8b309323 0x4821cdc4430735))) (q (q (w 0x110c2364121811a 0xd1e33183468887 0x29da1dec3150779 0x4d4099446d83f6) (w 0x1be62a386f88267 0x2e6a10cc5f10431 0xd0453a49d78cc6 0x260e28a898293bf)) (q (w 0x1cfa4f3c4f7183d 0x2245ba473f8a3a 0x280e2fa8ba493fb 0x253a0eac2a703a9) (w 0xbd44fc494f9486 0x24762a2891c93f3 0xb3c06e80db1799 0x1be630186f89493))))) (q (q (q (q (w 0xaee3fc82bb184d 0xf2415d89a5107d 0x208c3fc80c9102e 0x167c58a40c9906a) (w 0x21ac5348ace8577 0x295651d82bb0793 0x32224dc49b1181 0x6fa064c7f91322)) (q (w 0x4437e48c1950e 0x193a37ec00f0026 0x1bcc42449918b6a 0x1efa537c0dd14af) (w 0x117430e4a7591f6 0x1e6c3e9445d8c46 0x38416f82f305c2 0x13ec57d86890c5e))) (q (q (w 0x3242698c270666 0x2cfa070c7f91012 0x1e1c41d43338616 0x309c344865f0c5e) (w 0x3263fc80c901c2 0x7fa070c88510d1 0xa2e11582270516 0x242253bc6410581)) (q (w 0x24e44844a7f96fe 0x2c042e785110cfa 0x163a288c4b307a2 0x17c412382190872) (w 0x100e21c84028433 0x86610c813d16e5 0x18422c7c2990c1d 0x14e249cc65106e6)))) (q (q (q (w 0x189c40f4a838312 0x24e649c8538954b 0x142c4248a6b1541 0x184414c89390a1a) (w 0x13cc0c6853494d7 0x2ad628d86589563 0x1842562c3cf0a95 0x1a8c0944adf9542)) (q (w 0x2b7e2498ade95c3 0x2b9e1aa829906f5 0x2b6a140c2810499 0xb7458f4ae9866e) (w 0x112578c0910f4e 0x30dc3284af39522 0x14962928586965b 0x66a598c97b0fa9))) (q (q (w 0x5761c9838d02ba 0xf601d803d05b1 0x18f455f843116c9 0xa361468228966f) (w 0x2d065968627190d 0x2d763ec87970f55 0x210440c89911079 0x164c3f24b65906e)) (q (w 0x220c4034b6b8fc6 0x1f944c887da9107 0x1eda5b8c7e30fc2 0x1ca43ca880313f2) (w 0x71c527853896e7 0x26444ae87c6838f 0x238c2704b758b26 0x18ac3f548e389ce)))))) (q (q (q (q (q (w 0x2e4e048826a971b 0x127a0e3c1c71009 0x2e6e20f841d08b2 0x2e9601f803b0991) (w 0x1cb43b287990d15 0x576155815c978b 0x100e044808b0805 0x90c11c87590109)) (q (w 0x2f24036423990fa 0x10b621684608eb3 0x15725e6c2890645 0x15725e7c48108fa) (w 0x204a5ecc5630eee 0x251c3ed4be1934a 0x6bc6428a5a928f 0x202a0fbc55f03ee))) (q (q (w 0x104c26f4be39842 0x2e92209c08d0116 0x21425f8c0130022 0x2f8441c43e587ca) (w 0x1bee09d86fa90a3 0xca21d5c3ab1315 0x13d44378abf047a 0xf2c432423d89c6)) (q (w 0x4f41d5887c9317 0x9042d385888757 0xecc47d87b097c3 0x1f44482881497ff) (w 0xa06140832a980b 0x30262948ba917b1 0x1572607c4b31041 0x1f7260ac483090e)))) (q (q (q (w 0x98c1264c178966 0x2141ed855c9833 0x17d40fb4c1f8bea 0x70c3e341f78022) (w 0xfac2fa8a208f8f 0xa02510c0190022 0x1f92611c13b0112 0x25843d64c25859a)) (q (w 0x30ae3f787d7184f 0x22ea616c5ed1655 0x31d43f948bb8a32 0x2e4c3bb828c9873) (w 0x3c0098038851b 0x146428d80129727 0x9ae0f9826a9877 0x10f4471806910b5))) (q (q (w 0x65c4d44c43825e 0x201c4a287fc9353 0xf961f28012988b 0x93a623c5f51655) (w 0x139414a813f00ce 0x4fe00b83a30ab2 0x20ec41f8a171069 0xc922acc8171046)) (q (w 0x90c191431b8636 0x246412642438022 0x4f4192832309ba 0x146428d8243064a) (w 0x24660c48aa08487 0x184c29c86150b72 0x164c4b88acd07ee 0x204441888330926))))) (q (q (q (q (w 0x313617487290ec2 0x314e40f88711025 0x13841f6817d1151 0x4e42734c55973a) (w 0x1d6664587588273 0x315e2b9804b0835 0x2caa1edc3db0749 0x11142994b2b8ada)) (q (w 0x4443c44458896 0x11ae235839a8897 0x1f920c3c18715b5 0x644005810105fe) (w 0x20843dd880705fa 0x8e611c83228017 0x88a17fc30d1421 0x7d416e42238622))) (q (q (w 0x177c2b4856483eb 0x21e602482248623 0x195a0afc15f0721 0x2afc3ac4a118c6a) (w 0x12d44ab880c8eb3 0xb0c05a80b30196 0x12d45e84c59908a 0x2d405980cb094a)) (q (w 0x31664228c590586 0x190c25a89131019 0xb7418580cb038e 0x20fa0e3cc590f36) (w 0x71c40b883b1226 0xc941968571177a 0xfac042832b051e 0x1d64230842d09ba)))) (q (q (q (w 0x146427d8a11014a 0x15c20e3ca150a2a 0x146428a81c71442 0x1f1c4c341c78a36) (w 0x311c50c8c051226 0x20520e3c1c70f37 0x3044626888711ee 0x11841d38bd103d2)) (q (w 0x13ec26e86350eb2 0xc9226ec515142a 0x137626e87c78c72 0xe8643784d90741) (w 0x195c1d081c709b9 0x15fc235853e838f 0x1b5c11981cd08d7 0x17e457d89090d6a))) (q (q (w 0x152c17b8715114a 0xba40f48c530a9a 0x2afc2ac889d087e 0xc542698323065a) (w 0x71c2d985f50522 0x71e13b851509f6 0xcbc16184a517fd 0x21146228c2b0a7e)) (q (w 0x87c597898912ee 0x15dc2668297043a 0xa54134824e839b 0x16444e38b17039a) (w 0x15dc0f885f509f6 0x21442c98c0e843b 0x13940368153039a 0x4fc1d1842d054a))))))) (q (q (q (w 0x2942b383bf07d6 0x13ec2bb81f1043a 0x28842fa81c7142a 0x1e6c28c85150a36) (w 0x244433d8540827f 0x26bc60741cd8f46 0x164c0e6421d902a 0x290c2998a4f043a)) (q (w 0x4fc27481cd894e 0x71c1a5851509f6 0x1d6209fc51509f6 0xe8431a86390636) (w 0x13ec299848b038f 0x17d432b84a7074e 0x1d6c2b08986843b 0x2f242048242843f))) (w 0x195c1d38639038e 0xe3c8870bea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14647012050793696116740),(4,139653614977243),(5,594275903472629320026042531860),(6,869295344739205270),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,3758383124),(15,145140366901257),(19,127006546518185),(20,130307900055741),(21,8892402629997260054577),(22,8707921675158453280930),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,873799495061880978),(31,109414427410578),(33,145138219417609),(34,12027736546106405347394),(35,145140367032329),(37,11275534473),(38,13423018121),(42,968380583385440407),(44,15089778950057228369924),(45,69823350890534),(46,1153061708313092311),(47,4026982425),(48,188186834760201105790816354310),(49,8670956106328527184019),(50,62129655570479),(54,13691617436),(61,14942214005766452543494),(62,1582216135617543538238702254866436),(63,35738154885156),(64,571989592027619366),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,6789194546679119134856),(72,113261375971486),(77,824250549083619368),(78,1071983718733037726),(79,117658147291287),(80,8781695141206379839646),(82,129758010237125),(84,51682885197843),(86,927847088032825408),(87,64987179264691596464144530),(92,1035941175671111782),(93,10323081960816148528164190566476570310276160733188),(95,252219173265154070),(96,153824744794638755749087519991825816403972),(100,1035948325181276280),(103,1049465171914481850),(104,128653062037528),(111,10256632915856673923090),(112,18777515913331472540855935208326823940),(113,873787398823288983),(114,101167351931027),(119,100616455315603),(120,999917328065093779),(123,819742003801809042),(124,963857191877664914),(125,117659959255191),(131,968375087236694169),(132,12349530135),(141,126456052408487),(144,932356736383549611),(151,999919527357005975),(153,8080547696631610581147),(156,999919527356784787),(159,631421964218801467571956089007),(164,1040432681274646678),(170,837753101695270969),(171,130307900268731),(173,1085496717511090332),(174,77380144655275690082680984),(175,77379406785514940790980760),(176,1062978719441445059),(183,5839118358),(188,101167351996575),(195,2292112845403273377191477546893316),(197,35736074264598),(201,10625612834976808796184),(205,88521290514584),(206,9445818439364976697504),(207,534850852578098393427893010582),(211,1342104577746755623),(214,1062978718233215141),(219,4169428067158132719663),(223,486404154126893062),(224,35738289111057),(227,347126898904607374876608613149832177918059),(228,9445602263834016809135),(229,11544076450),(230,8855491115354556186716),(232,17047027771),(234,1153027620029718697),(235,6308978720),(237,66524816039956),(242,10846928735012546469922),(243,10847144907794660253730),(244,72544183289049822015258688),(245,127006881996971),(250,100617059328150),(251,631419546256463752325141651614),(254,8560262141533687939208),(255,1035927981531652258),(258,108949605043994703552189612036),(259,269890273628090750554498793476),(261,3758432263),(262,140203907703006),(264,7315169300),(267,9372026984762365960366),(268,1148547112294113455),(269,6241419285),(270,77077544400617789678018652),(271,529872492916537450207838879760),(273,574462213383165519038147494040),(279,100065961246871),(280,576943232097481940411245297800),(282,70730056338524776046198839),(284,8191345281054203666607),(286,8191340768108660154522),(287,71335294173751263377039523),(290,7315324948),(293,70427050282542497671733408),(298,864793393237540886),(300,11216124833512066236456),(309,4868352778877179779426981237825672),(310,2292145045748528282257584197664772),(311,8855509141296394911912),(313,1071985916615409820),(316,64681995970411887071862843),(320,1053945128820162714),(325,574473698252265855907775398024),(326,4868370110340477774517897425830024),(333,292764765124894758),(336,11215908654132681343016),(337,11216124826914795126824),(346,864788446912544936),(347,1080961229026328744),(348,963883581633183830),(349,925741),(368,12886392889),(373,128655075303478),(375,544992183921860649),(380,1071986469458370723),(383,65289410719595254227607702),(385,864791194214801465),(391,71335294317890092899213499),(392,9408924972109151125670),(395,8633940984152092794916),(396,62129319567395),(403,918840439406411930),(409,824254950418882710),(410,32439351353369),(414,112163139592379),(415,130299712094281),(419,132505916678317),(433,126457461932231),(437,2292187139033561434403867447132166),(450,131957099724859),(461,1486237360290619461),(468,117660227297366),(469,8634076146023695605907),(472,62129789542448),(476,14832697541),(477,128657222787167),(478,1144019870682701883),(480,572019281995948105),(481,1035933475532488761),(483,102266125508775),(484,1769956437951381508),(489,12027664488512367419458),(490,51131921694776),(491,1148549312122773662),(492,391847256200241171),(493,1040442578087477443),(498,8523382158137434161310),(502,1035941177416278210),(503,1035945575865450695),(504,1035945575865442498),(507,62129789821008),(508,869295345141883030),(509,34156176217695445995421728),(510,292766965087797279),(513,8670969634170376511647),(514,71334740848004541286244489),(517,534855083523211045912232255624),(518,8670969634721742733471),(519,70729244569197744118022199),(521,999920078253842627),(528,14462675234789779685392),(530,101553901346193908850819104),(537,8633941017688204460089),(538,119860459299015),(541,164713781164942721221635172343550213931012),(545,1486240109874995269),(546,6308864069),(549,70729761379814769025073298),(558,77380144857964063674138800),(559,42207857228854686786692649258524942532),(564,7449731145),(565,99740438888350712683094058),(566,8523364145387386757278),(567,7121289990348513550496),(569,7449796687),(580,69826572550223),(586,12396716465226540220488),(589,9445818460806594502832),(590,114912791199944),(591,131955422773452),(592,131955422773448),(593,131955422757064),(598,18776988461733683784518721359591817220),(604,8892389116999288537254),(606,14462675240287337824262),(630,6107537476),(647,69824827482185),(648,172882219972597301838842388982872655577092),(656,139652943790294),(658,628946084214071732561382129866),(674,884741),(682,6107619398),(683,127008559980710),(685,1148544913002389558),(688,2545817330752501710854),(698,77077876491556762014040238),(711,508967238280683567),(716,876621),(717,128655074746422),(726,8634076146023695310995),(728,132506654728361),(743,572013783833649199),(745,292766964886396967),(746,2555858464789129534723152861593606),(755,1080995317913796767),(763,8855473100950074122326),(764,876589),(766,1080969471201878075),(778,761933),(779,9408924967159536533624),(780,1053947876122378262),(786,77380144848956864285180080),(793,1801509127295025210),(799,100065759428662),(800,310768716663095302),(801,1080969473886650390),(807,62129789821001),(809,113261375897720),(819,1582161660512826952449269436645382),(820,69826572542025),(821,14499438098204019703812),(822,1541621601013594069809542570573828),(823,14794631044877875544068),(824,60480052191267),(825,15089787958356128956422),(826,8560118009301235474568),(828,3252489),(829,414369101352402950),(830,14351918195407746891782),(831,126456320319590),(832,14610163604140780027908),(833,14794640053176776130566),(834,14942204997467551956996),(835,1819523525804507194),(836,1148540515224240248),(837,1582216129875072045039775274549252),(838,14610172612439680614406),(839,12483231851),(840,1751969531393949754),(841,7583899653),(842,3186967),(844,12628761323979081256974991411682344964),(845,3350807),(846,3186971),(847,3219739),(850,51683220758549),(852,128657222451259),(853,79791760677940109869613080),(854,3186983),(856,3252519),(858,3186987),(859,3219755),(860,65289927183393321821347976),(862,35738087776281),(868,103366643671191),(869,106663500726277),(870,3187015),(872,140754602877087),(873,569483248557709473859642834972),(875,3187019),(876,3219787),(878,17114579055),(881,106663500726289),(882,139651399532613),(883,8855365003568129228912),(885,2555846080552074081696962081587204),(886,292768064398008357),(888,981891382267494490),(889,1769983929903431738),(890,873800593164091450),(891,69825163092048),(892,1144042955796766823),(893,122060489056415),(894,927851486079336520),(895,1053948976305422442),(896,131954818023493),(897,118209782268063),(898,131954281685163),(899,193137990638882247014594314246),(900,132506923622602),(901,4169392038360845230117),(902,1053942379637981244),(903,927837192025522216),(904,8560194581487600410695),(906,32989107249187),(908,56630956449865),(910,873800593164091519),(911,17114734830),(913,17114734823),(915,873798394140835894),(917,7158066364011812626543),(919,1745010707),(921,1062978720179380399),(923,1148547113099509926),(925,2089303612203088261587729672962052),(926,1053959969072562198),(927,1148540514955804726),(928,1053959971824083030),(930,7181017129),(932,140203907702977),(934,1400997),(936,1058466322244468931),(938,4362559529),(942,128658297012326),(943,1071986469458288813),(945,122607896027295),(947,6789122480287914311816),(949,8560118005450527793189),(951,1144036915530023087),(953,109963645501481),(955,131405465313438),(957,72845197051658138817970329),(959,70125113998057619821199513),(961,109963646402618),(963,140754603040943),(965,1153061708111732943),(967,130857655820463),(969,981897980142665818),(971,4362280982),(975,16107839691),(979,113261375897751),(995,17248510106),(1058,105565331071033),(1059,972895730301067417),(1060,14462598659850004201478),(1061,102264782405653),(1062,2089281327771555914135819929124868),(1063,7084369463003761303576),(1064,1080992566852010054),(1065,1040453574210543817),(1066,1148538865957069002),(1067,15906726044),(1068,752701396206807393104721936416),(1069,102265051635863),(1070,4362559513),(1071,66524480462884),(1072,8191340768108593004690),(1073,1062978719374139562),(1074,14351864145614343290884),(1075,1541626551262151142886546465669124),(1076,62129588461606),(1077,14499483139698522718212),(1078,130307900022971),(1079,14832853164),(1080,60480052453449),(1081,34156213115687193176113200),(1082,4362534957),(1083,128655745876027),(1084,70125113921492577663877273),(1085,884803),(1086,999920078253678739),(1087,121508652867741),(1088,102265856147493),(1089,8855491107657438052416),(1090,2089303614319446410256819423412228),(1091,7584178244),(1092,140203907727582),(1093,140203907596495),(1094,111063761215557),(1095,508967238213648426),(1096,9372026971014980370544),(1097,60480052191273),(1098,106115154305177),(1099,598052),(1100,745492),(1101,3252551),(1103,1040449724912836774),(1104,6912925775),(1105,458757),(1106,5),(1107,60480052387913),(1108,1148538315932745878),(1109,13691789501),(1110,986406529182982294),(1111,140754603090151),(1112,2271892341868972322225266792382468),(1113,12953542810),(1114,16175177884),(1115,13355565159),(1116,1071984270166909129),(1117,1153061707843330255),(1118,69826572509222),(1119,69826572509254),(1120,486439339170070534),(1121,69826572312638),(1122,120409073991827),(1123,14965932064),(1124,188186231035255645813549957124),(1125,35738087776278),(1126,122060220317767),(1127,7248076835),(1128,62128715800608),(1129,508967787096842272),(1130,34156250004671740967845920),(1131,140203505017054),(1132,7121289990348647768224),(1133,1582186424452580546205703156662278),(1134,152464114416287352857390346952300747079684),(1135,91813382127671),(1136,1085473625686343849),(1137,8634076146023695663258),(1138,9445602263833278406807),(1139,999917328803635350),(1140,15704998008),(1141,1148606808949530114310965085944569611862196228),(1142,70126220762173494508462216),(1143,1663173),(1144,884809),(1145,10940022933),(1146,106115154436265),(1147,56631157776457),(1148,101167352062115),(1149,753689),(1150,60480052191279),(1151,14027415752),(1152,557081),(1153,968380583385489559),(1154,598057),(1155,7248257069),(1156,14315015698961427202052),(1157,127005875314838),(1158,1071983718397690025),(1159,66524816039972),(1160,13422698503),(1161,7584178249),(1162,100616454783063),(1163,58830784749615),(1164,18776927656597554358935435526291898372),(1165,977398780373835913),(1166,1260139118661004635894923645913445309326950406),(1167,17780513747230919748549830130133942276),(1168,1071985918763294907),(1169,144296839210555922122147124168654359412740),(1170,140203236507823),(1171,292764765796040735),(1172,47833118335007),(1173,292764765124861984),(1174,544965794031935510),(1175,118209782268051),(1176,164713781164942721221635158832751331819524),(1177,927843789497942074),(1178,35737886236692),(1179,598036),(1180,4685981961959567392833),(1181,884813),(1182,2089266472491121455124309776318468),(1183,292766415130648598),(1184,8707921659766498492578),(1185,140754603090095),(1186,62129655324720),(1187,7379517346745791905846),(1188,69826169856070),(1189,1080929888447463442),(1190,8744815148463807750298),(1191,152462120391747042126262166423945588293636),(1192,17046634587),(1193,16039862342),(1194,6107619408),(1195,753737),(1196,970579147049783329211019296774),(1197,1810505),(1198,508967238280683561),(1199,17047437432),(1200,51682885427225),(1201,1153051261744455867),(1202,153825576515488602971271043461053413376004),(1203,51683221053465),(1204,3758432276),(1205,900819989152989241),(1206,69824827285529),(1207,109963645902920),(1208,62128715956297),(1209,572017632124346423),(1210,3758391321),(1212,51683221053471),(1213,884777),(1214,62129588461638),(1215,50583373881375),(1216,628946084214071732561180844234),(1217,9408825884121323061434),(1218,140203907727553),(1219,7584178212),(1220,534854781291855223646099546248),(1221,963143647615507809968626647044),(1222,17114579137),(1223,1260132313013666219597906757123945458846187524),(1224,62129588461641),(1225,572019281391706159),(1226,118779765848888949812101124),(1227,140203907670238),(1228,30788473266184),(1229,999919526887129244),(1230,7583670308),(1231,67103315993896003271114898),(1232,62129319895113),(1233,5369307206),(1234,7583899718),(1235,8855509139098915356857),(1236,7121289985950198522009),(1237,1153061708111864030),(1238,119857573224594),(1239,423388947407233093),(1240,999917324843491401),(1241,66524614680598),(1242,128657491050555),(1243,130857655681180),(1244,292766415130648614),(1245,101167351980185),(1246,9445602257235738886297),(1247,51682885640271),(1248,5839118368),(1249,69825095802905),(1250,463922444504735766),(1251,131957302050973),(1252,127005875265686),(1253,127005942538409),(1254,2679089),(1255,9372026958920352137279),(1256,8523538454),(1257,1058459725174702275),(1258,132507124981962),(1259,1085496717578297537),(1260,10805797016),(1261,140203706245335),(1262,129205234262179),(1263,1148547660305096860),(1264,103366643736739),(1265,869298094524989473),(1266,60755311598650549368701076),(1267,122060489056413),(1268,1269909),(1269,117269973957713831009583108),(1270,9445602263833815261337),(1271,9445881496906249781398),(1272,129205234262191),(1273,30790016966703),(1274,118779765974993037913358340),(1275,61026653888559),(1276,2656623902581864923140),(1277,129205234262189),(1278,1053964920901877919),(1279,122608164495519),(1280,103366643687583),(1281,9408879931715770310831),(1282,65289410679062857581273236),(1283,1062978720179642575),(1284,9445818463007429746864),(1285,9445818460807802511536),(1286,77378373745326615895974041),(1287,1071983719337287846),(1289,35738289135641),(1291,508965588677877833),(1293,1085498367583789254),(1294,1085498367852232860),(1295,8892402629444485013660),(1297,873798943896707223),(1298,819747501359702073),(1299,35738154639379),(1300,130857655820451),(1301,8560293671679284551816),(1302,9408807860376494784662),(1303,139652608213087),(1304,119861129764959),(1305,14631256191),(1306,100066833408057),(1307,105564391546937),(1308,3758432281),(1309,77),(1310,118209782292633),(1311,1541621599501957116888347532460036),(1312,139652607492155),(1313,770065),(1314,1071983718196240559),(1315,114912656949447),(1316,2089303614319446441791364811325444),(1317,508942496182001705),(1318,292768064330866726),(1320,508967236401635369),(1321,118209849516185),(1322,216061618290692),(1323,2555846080552147868674356565639174),(1324,12684927138),(1325,8781695141206715383966),(1326,999917878961954969),(1327,59927142178852),(1328,277331515939561721611654660100),(1329,458797),(1330,745545),(1331,66524413272105),(1332,1769965783800217604),(1333,21103786617741742084479653552607772676),(1334,1085496718383702214),(1335,171519927024729425192536324433333987704838),(1336,7248314409),(1337,7584202829),(1338,139648178307164),(1339,2545920928937295347718),(1340,9445737374571684036767),(1341,4362534941),(1342,3959881757),(1343,960664442474383754823383252996),(1344,35738087784479),(1345,51682415747103),(1346,8855473088856519991360),(1347,753683),(1348,1582141852867883077534492548710404),(1349,1582141852867735494570305571045380),(1350,113261980008606),(1351,8120508433),(1352,51682885541955),(1353,1040449724912705686),(1354,1040449724912951449),(1355,9371810782839703584831),(1356,66524816039977),(1357,557085),(1358,653663473239119232583699030040),(1359,982955523689030385706866073624),(1360,18776927656597554358921924727409786884),(1361,1058466322647056571),(1362,128657222787158),(1363,1071983719337238694),(1364,1040453574143320214),(1365,125236871932964048252693018098949920178180),(1366,1085498367583903945),(1367,4899520520),(1368,6308470809),(1369,490928097672495149),(1370,140754602909855),(1371,87045869101541682988679192),(1372,77380144848956864553558189),(1373,51682885148691),(1374,7890050474113739166027367783202822),(1375,13691756731),(1376,118478235595455469220659206),(1377,1053959968133062742),(1378,60480052453443),(1379,6308864032),(1380,14631256171),(1381,120960977551519),(1382,62128715800605),(1383,753693),(1384,29),(1385,15772115117),(1386,1053947873505157184),(1387,1157555411262070986),(1388,91817744670823),(1389,279798931323641768027426439172),(1390,51681408819221),(1391,153825908315422366114793840595856091299844),(1392,14757800614821955338267),(1393,8855509139098915356840),(1394,7583932457),(1395,4169256925424154697760),(1396,2292112851146298268207367120273412),(1397,712711),(1398,7584202769),(1399,7584178217),(1400,113261375897654),(1401,807167736690847854188946841669),(1402,1342130966160039973),(1403,13422329873),(1404,1085496718383702182),(1405,6308765725),(1406,1058467972921122988),(1407,30790016950294),(1408,69826572378189),(1409,8892393620047616549033),(1410,106115154256022),(1411,140203236507855),(1412,50033617985561),(1413,35738289102886),(1414,9408915964910835785879),(1415,927837191354384408),(1416,745497),(1417,139653681234011),(1418,884781),(1419,122608432717980),(1420,8892393620597372362921),(1421,170849024859902946555495235588),(1422,170849024859871421358103642116),(1423,927841590474686518),(1424,140754603040999),(1425,598041),(1426,4169256925423215099940),(1427,873790697559441476),(1428,140203236270255),(1429,1071983718397501609),(1430,8855491124145750261822),(1432,139649252049004),(1433,8781690628810659405990),(1434,59929558188052),(1435,9482684920208349946003),(1436,1062978718233223331),(1437,571992890562502694),(1438,77380144857966264442167465),(1439,828762948495548566),(1440,72544183289037726178861150),(1441,140203504943311),(1442,8523364145386782736542),(1443,4169459607200273539135),(1444,6107619350),(1445,999917328266371222),(1446,499741),(1447,35738289111069),(1448,663629),(1449,118210453495961),(1450,8120664089),(1451,77077839584549566758051999),(1452,12953542826),(1453,51682885427231),(1454,864791194214252566),(1455,8818602135206086795423),(1456,69825901289551),(1457,1085498917339250839),(1458,9372026982013318267006),(1459,14647174204573161676866),(1460,1085473625619234985),(1461,1080992565644075062),(1462,140754602549419),(1463,140203504918735),(1464,8855491124150649929782),(1465,8486367048604578283560),(1466,60452489595707463358537793),(1467,35738289102870),(1468,17114734814),(1469,8781695141206178521257),(1470,60480052518991),(1471,35738289111085),(1472,138849662660683214131357996978021152636932),(1473,12349530151),(1474,1085497268340744399),(1475,14462751801482010001480),(1476,2292112851145855537342398836293636),(1477,140203907596463),(1478,105565599555648),(1479,986391685037899923),(1480,8560081976655388672039),(1481,927837191622869129),(1482,1144027566728003710),(1483,7315497028),(1484,594275903472638290937319456800),(1485,72544109439018734414512264),(1486,1058467972988494019),(1487,62129655504975),(1488,102815545712794),(1489,1040437629076971670),(1490,999917327796682898),(1491,12064512921968861904900),(1492,1040449724778561682),(1493,824251651682721945),(1494,1040449724912951465),(1495,126458467762269),(1496,85232590957989897477210131),(1497,17114734767),(1498,869295344537772182),(1499,129207314776251),(1500,1148540514955804839),(1501,8560226110537645736072),(1503,215506963595273),(1504,8560212598639050645640),(1505,72846303896839356083912840),(1506,579387977797812130688010534940),(1507,118477608298068373619736582),(1508,103366643802285),(1509,8892402629446632571036),(1510,103366643818671),(1511,127558852665547),(1512,1080992567791370308),(1513,17046634603),(1514,17047568504),(1515,131952670539884),(1516,1044962120969011358),(1517,8855473093253559672903),(1518,128658296528998),(1519,1144046261109653599),(1520,1085498367852109997),(1521,139653681774656),(1522,15704514680),(1523,128654135607333),(1524,1049460773398061253),(1525,71335294317890093301997764),(1526,8486367067299631644734),(1527,17047568570),(1528,8191322755908301471890),(1529,102264782422074),(1530,131957099847792),(1531,1144046262451945540),(1532,8855301946572114747451),(1533,843783),(1534,873787397950611513),(1536,15704998015),(1537,8892402629995650359472),(1539,60480052404303),(1540,628943666177911006172175122578),(1541,128656283263048),(1542,10231559721577191520088055858327899202066650808324),(1543,1080981565830053958),(1544,8634112172071532183646),(1545,8634112172071532355678),(1546,127558852796623),(1547,963870382124220470),(1548,1053939631262097570),(1549,1144014369366941753),(1550,77380144781395722310738103),(1551,77077581330124837706023058),(1552,128655746392128),(1553,1053962721878622367),(1554,8855256872089578569766),(1555,6862873394246198968375),(1556,17047175288),(1558,1058473471284469929),(1559,139650460352638),(1560,67103352950434545473380504),(1561,1062978718233223341),(1562,1810629),(1563,1080992568865448047),(1564,1035933479895105638),(1565,1148540515224412334),(1566,9740241199025571037208),(1567,12483289208),(1568,62129789599789),(1569,70730351788226114873671831),(1572,17114734827),(1573,7084387493899240202298),(1574,594281949503896141942959620161),(1575,1148544911861473449),(1576,7896134305687583047835),(1578,42373909301420573163175814985204433055),(1579,594280739766361240182206038168),(1583,100065759666233),(1584,129758144315567),(1585,508967237408497712),(1587,1144019866925080633),(1588,963872583362273338),(1589,7158205995944045199506),(1590,139652339007583),(1591,106663500800151),(1593,8486367065097252626491),(1596,76775645045663053291045066),(1598,1220676),(1599,129205166956698),(1600,8523323606392395554974),(1603,8633941017688607113279),(1604,14462607681895216250904),(1607,544971293200965680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2167789 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f4210fc4b3043d 0x15941df821f0966 0x307c05188c5051e 0x146c28c81c703ee) (w 0x13ec28a84f30bea 0x70c10d8968838f 0x2dea10dc2f703ef 0x86c3e7821f8ada)) (q (w 0x207c40284b3077e 0x17d409f821d038e 0x71e27d85151486 0x30340fb821f0fa1) (w 0x2b4417b85f9077e 0x20e44038c0f1476 0x290c0e387690e62 0xfcc28a827709f6))) (q (q (w 0x1f4a0e3c5f5027e 0x20fc57785f51656 0x71e09f81c71076 0x86e4c3862f1101) (w 0x15941df84b30751 0x86e10d856d03e2 0xb0c42480bd1315 0x28ec484886b1502)) (q (w 0xbdc19781bd038a 0x1fd418b8ad10966 0x1cb43b2881f100a 0x290c2fa82770436) (w 0x18bc3fb421b89f6 0x145410d821d9072 0x71c47481c7027e 0x8cc2dc846a838f)))) (q (q (q (w 0x36435a86d71516 0x190456885611212 0xc5457584b3096a 0x15142cc85f9110e) (w 0x86e4c381bd0b26 0x123448486cd07a5 0x1ffc4be83f715f6 0xebc10d881d0bee)) (q (w 0x221c2fc85990a8a 0x93e52182438b26 0x2b4415d8a3b0dd5 0x191c12782698e5a) (w 0x1f92127c3151486 0x19f43e883331252 0x32c48481f70f76 0xbdc2fc8c0d129e))) (q (q (w 0x2b4451d84b51142 0x20e44038833181e 0x93c3b487311042 0x21a20fbca4304ee) (w 0x1fcc35780db03ca 0x2b443178a690ac2 0x6f457584b50cf6 0x1ffc32081da852b)) (q (w 0x151414a875b0fde 0x261c4438aef0bf2 0xb0a0edca430b26 0x2b4417b832f1246) (w 0x201441887f5062e 0x76c3968765103e 0x7dc10e81db9486 0x13c453f429584ee))))) (q (q (q (q (w 0x1a1c03d897f02e2 0x2d4429942a58d22 0x6e4174ca6910d6 0x36c39d88490352) (w 0xc6e1e88afb1252 0xfcc27d84d30529 0x4fe28a81c7027e 0x1b6c35d823308d5)) (q (w 0x166400080590d0a 0x1e8439a894b0bf2 0x20fc2c988350b6a 0x9dc26984b30003) (w 0x13ec28a882315f6 0x20ec40480c9062a 0x4fe28a81c7027e 0xf144a289190a71))) (q (q (w 0x18bc3f541c78926 0x221414e86988697 0x21a44ae860f119e 0x2f6c1e785930b6a) (w 0x12d457d85991142 0x313460888a50966 0x3820f4ca4303d2 0x3863f987d71142)) (q (w 0x1cec2cf81bb0a81 0xf3c06e80db131e 0xf4c14e8ba68377 0x164c1d7848d0c1e) (w 0x2bec4be83f714e6 0x244c4b743a19322 0x4fe5d9813e87d7 0x1f22204c4b30fdd)))) (q (q (q (w 0x4fa216c8231532 0x2db4191446b9652 0x38226cc65f0682 0x38631787f3079e) (w 0x197c28d851913dd 0x137426c80e089bb 0x38609f846b0196 0x6ec27986a50951)) (q (w 0x20c43f188a11476 0x12cc57588a501c2 0x12d406584dd1486 0x4fc23584fb04ee) (w 0x2ecc09f84d9043a 0x4fc26c83a881c3 0x38628a80e1103e 0x2c9209fc2ed0599))) (q (q (w 0x1622235c7c31102 0xefc39b828f0c6a 0x3842f884fb0966 0x20342b6842c851f) (w 0x10b62af83bf134a 0xd3416681cf0e6e 0x159a26cc51505da 0x13643ee81fb085a)) (q (w 0x2c8414787ff0fde 0x38428a85f10432 0x1f941768c24851f 0x1cdc52281cf17f2) (w 0x201c3fb8c0f077e 0x17c410c84fb051e 0x1f4a147c0e10a2a 0x1cdc62781cf149a)))))) (q (q (q (q (q (w 0x1f9c259834d077e 0x269440b442d9046 0x1376616856d09b3 0x8643fc84fb0859) (w 0xefc26e442d8a2a 0x3840fd85f10ace 0x13743aa87d289bb 0x8643fc8809085a)) (q (w 0x2ecc147883f01c2 0x12d41e88a6e851f 0x1fcc3f787d70966 0x16fc2a5442d8e9e) (w 0xbb45408b7f1512 0xb3457d81e1069a 0x1d6c3ff82ed069a 0x12cc60b881d0e42))) (q (q (w 0x324521842d181e 0x9dc07085790432 0x134c32384fb0a2a 0x1c545c08a8889bb) (w 0xdc1978b7f1496 0xb3406d80dd0ab3 0x9dc3f082ed069a 0x13ec57d84b5114a)) (q (w 0x2a0455d86668beb 0x21141978b550586 0xf441e78931096a 0x290c21688a50bea) (w 0x3842bc82190192 0x191c27d851504ee 0x20722fac03709a6 0x290c21685f504f2)))) (q (q (q (w 0x3842bc82190192 0x191c27d851504ee 0xbb452445f589a6 0x1f945fc83d1079e) (w 0x17d439888211066 0x8640648a43085a 0x145413b80e10af2 0x1374269864709f6)) (q (w 0x6a456389948beb 0x2924568831d0e0e 0x21243ec871b108a 0xf441e7873b110a) (w 0x12d44b080db01ba 0x1ffc38d87d91006 0x10b426e80370bea 0x15e413b864709a6))) (q (q (w 0x86428a80c91486 0xa9218ec4fb01c2 0x12d457d83d105ee 0x1fac3f987ef0812) (w 0x191c26987170e9e 0x324521857904ee 0x145414784fb0432 0x2f406042a581c2)) (q (w 0xcbc4878a810586 0x1d6c060cafb05ee 0x303c259881d0e42 0x11c452844099486) (w 0xccc33387cd091a 0x2a0416187b71576 0x20cc1e1832f10ba 0x32c01b82c904ee))))) (q (q (q (q (w 0xe9c3a8442d896a 0x28c55d80850956 0x2a84198837c89bb 0x259c0c884f114d2) (w 0x9dc54088490cce 0x28da2facafb0592 0x199a31cc2df167e 0x17d42fe8a8116aa)) (q (w 0x10b41e884dd0c72 0x229425a80cb03ea 0xdc1648a4304ee 0x304410442d877e) (w 0xdc216881d0e42 0x32452182770812 0xc7427d82190a2a 0x6d454e40c181c2))) (q (q (w 0x299c43588eb0cee 0x2b1c3d783330f8a 0x1d4c13b816b01a6 0x12cc1e888f70e36) (w 0x34e25a80cb15a2 0x23ec4ba81b914d1 0x34c42486670e76 0x32c0fa863909ba)) (q (w 0x12cc25a83d1077e 0x1ffc3a9871b1006 0xc7416482a50182 0x32413b84fb1486) (w 0x38410c8515051e 0x197c3c340c19766 0x30607080c101a7 0x2a442b680610e1d)))) (q (q (q (w 0x244c2cc88870dfa 0x12d406d8a5b130e 0xa7448e4061963e 0x16641fb860f091a) (w 0xbc03085b30b26 0xfc39b86ff0dc6 0x30ec00780110122 0xbb425a80dd15f6)) (q (w 0x145415c8b1f09f6 0x2c9a030c51b0a32 0x1bf452d83b30ad6 0x3c01f83110bbe) (w 0x106a070c0910022 0xe9c37e81b58ada 0x221c327848b0e1e 0x164c2d9860d12f6))) (q (q (w 0x184056865f0cae 0x1a2401c80e10036 0x24401f87370dfe 0x146461d800f0022) (w 0x146c28c8a8d0a36 0x17042a640618182 0x3744268a3b0376 0x38606d83d1079e)) (q (w 0x13ec25a84b315a2 0x3c37186cb005e 0x145415c80111876 0x22c20dcc5190a36) (w 0x36c06e8a3b123e 0x6e41738ad1096a 0x1b2c01784fb163e 0x4461d800f0dc6))))))) (q (q (q (q (q (q (w 0x146428d85150572 0x1a5c5bf82e88373 0xf4433380df069e 0xb0c25a84b3017a) (w 0xbdc19783fd16aa 0xb740dc41f595f6 0x2e434487a70122 0x30428c851b00c2)) (q (w 0x14d40a380e080c3 0x30625484b50966 0x2182070c29f0d55 0x1c2c4ce41b98746) (w 0xa3e3fb8a3b10d6 0x2a84435833106ed 0x68c48742a58382 0xba602b84f11556))) (q (q (w 0xcc41bb8253063d 0x94c174890884a7 0x1a8c093828f059a 0x70434188490cfa) (w 0xbb44528aeb169e 0xa92129c5050a12 0x184492428f969e 0x8e45e4886e854b)) (q (w 0xc463cf8bba8473 0x7da18ecac51261 0x12bc13b81e907e6 0x17e4568868a83d3) (w 0x7de41885090a0a 0x1f94198cad1123d 0xf46030865a8667 0x1e54418859903ed)))) (q (q (q (w 0x102652a884883ef 0x142457588a515da 0x10b43ce8332885b 0x2bac0fb88a10a12) (w 0xcce1b68845114a 0x20e4216c5090811 0x2dd45ed44dd8f32 0x43c08585731736)) (q (w 0xb7419580f918a2 0xefc26e833305aa 0x7a40fb88a10a96 0x16cc3bb8291118a) (w 0x134c4528aeb07a2 0xa9413b8089011a 0x3e610c836d095e 0x7a6528859715b5))) (q (q (w 0xc542598ad10001 0x142428284088003 0x1e843b687350002 0x3e441d8001907e) (w 0xa9413b84d30432 0x9dc216829481f3 0x285c4508aeb114a 0x1d7425785b515da)) (q (w 0x3e406484d306da 0xa52216c4af054a 0x2bac452827709ba 0x10b44d084af1142) (w 0x3241b684d30eba 0x87415284af01f2 0x156425940f981f2 0x24a453e83d904a6))))) (q (q (q (q (w 0x1fcc3f0834d1372 0xa561b688450f2a 0xa3e452828f1091 0xd34498800304a5) (w 0x17c432d42538a0a 0x3e603080f907b3 0x1e5441881f70435 0x19b20fbcaeb114a)) (q (w 0x183c101825715a2 0x2bb44c385930b32 0x2294101c5b510d2 0x14564c68804885b) (w 0x201c28cc1f7085a 0x9dc2698219131a 0x1841528b8b01f2 0x9dc101867e8a37))) (q (q (w 0xf640308515114a 0x146c0308b8b01f2 0x34c1c24203854a 0x3e410188070fee) (w 0x34e28d80611716 0x241a07cc50916b5 0x22945a6890904c2 0x16642fc83c88407)) (q (w 0x12dc2a482d0870b 0x123455e8ada8793 0xfdc53985611212 0x1ca44c388870bf2) (w 0x29ec41987610f2a 0x145641882770fc2 0x32c07687970f6d 0x16cc3bb851505ba)))) (q (q (q (w 0x207440183c313b6 0x8640698089011a 0x1844928b8b131a 0x90c2958a868787) (w 0x164c48983f7037e 0x20842fb824394f6 0x1e343ad881f0ffe 0x2e2c10c827709a6)) (q (w 0x263442280d3124a 0x2dd43e8451580c2 0x43c449828d0f9e 0x2dc44418571021a) (w 0x22a4260899f01ee 0x2494044854b077e 0x23403082190756 0x145407bc9db0b66))) (q (q (w 0xf0c0308b8b131a 0x6240f4895c821b 0x31445cc87c9031e 0x1d6c40f87ff1042) (w 0x9dc044808d0e42 0x79452a86ae83d3 0xc4c2a68aed0402 0x7a407688a50c86)) (q (w 0x32c4cd80850342 0xcb41a2834305be 0xcac16a82dd118a 0x16cc3bb82910472) (w 0xf0c08682c90cb6 0x224046898d1716 0x18410c80d304ee 0x7a635487ee821b)))))) (q (q (q (q (q (w 0x1fb210cc10d01a6 0x244c3fe42399226 0x22a42d6899e851b 0x1fcc11c897d077e) (w 0x1843178089011a 0x6e600b81b88787 0x43410c82a50785 0x132c50987b88787)) (q (w 0x22a426181b907da 0x1f8c1a682cf0196 0xf0c3fa88050866 0x196432f8089011a) (w 0x43410c8061054a 0x9520dcc10d043a 0x22a406580ed0c5e 0x197c33f854b077e))) (q (q (w 0x196c2d982a50cb2 0x18408682190372 0x32c0768618821b 0x16cc2a583bf1152) (w 0x197c08688310cb6 0x8640dc82a50cb2 0x246c20b410d80c2 0x6e6477879f0622)) (q (w 0x1845c583d90219 0x208c5c580f6821b 0x4340698835131a 0x1ef207bc061124a) (w 0x32c07682198f2e 0x20243bb80f705ba 0x224046898d0cb6 0x43403080d31046)))) (q (q (q (w 0x276a07bc10d11d2 0x34c41180f70be2 0x193c00d40d3821a 0x4c00886fd0dfe) (w 0x2b9c5688ada81ef 0x43617389110a76 0x251a152c3b3102d 0x32c4d943c396d6)) (q (w 0x6142978183168e 0xa940e683c3021a 0x129c01281671106 0x21bc12884a70e02) (w 0x3dc09d84e109d2 0x265c03083ab01a6 0x18432d85f30b66 0x1c3c24581b4821b))) (q (q (w 0x221c4ae860d074e 0x2e4c37f801b0b26 0x2b41eb80130022 0x34c37d85f30b66) (w 0x196c2f983ab132e 0x2f42086c10d00c2 0xecc4d28adf078a 0x204a0dacaed0d26)) (q (w 0xf920dac1b5111e 0x137a0e6c4130772 0x159c23e82a58c6e 0x19540e6808703da) (w 0x3de00780f6839b 0x220c4888ad10369 0x1ffc4fc87b2836b 0xefc25b88a50f1a))))) (q (q (q (q (w 0x6d41f9856d0372 0x2a0dac2010846 0x6d441f87bb0186 0xb5406580e90626) (w 0x6bc4e4823d087e 0xcac1408abf045a 0x2bc40b3813b064a 0xb2432d85b30be6)) (q (w 0x1844cb80d3021a 0x4362dc83f68017 0xf1451d8299051d 0x1fd44288813191e) (w 0x24440e083eb103e 0xa3440241b5908a 0x20120dac1b5047b 0x8e43fa42818696))) (q (q (w 0x3dc0b381b5069a 0x112a07bc23d0786 0x2b6a0dac00f0026 0xfdc2fc860f04fa) (w 0x12dc3ad42398b26 0x1f8a11ec0370066 0x8f411c87f5069a 0xfdc5c4860e8473)) (q (w 0xa3611e827d8b26 0x1240d982971721 0x8d418b8c8f059a 0x2dfc14687f50fc6) (w 0x21144518a7b0472 0x2dfc14642358502 0x8e61a58a7b0472 0xcbc386856d0469)))) (q (q (q (w 0x59c11c87f5100a 0xf442d980f7036a 0x2c1c06988451146 0x11cc42440f780c2) (w 0x2d3c13e886b0b76 0x164c2a285990382 0x1f5a11ac9870dda 0x11cc14742398c5e)) (q (w 0x3da146c34d13ee 0x23a40058061132e 0x1844cb821d0016 0x36c0b740f78016) (w 0x2c1a147c67d10ca 0x2b44550431780c2 0x16641fb860f091a 0x1d3c3c087f50b26))) (q (q (w 0x7cc5d543b98e2e 0x1d5442e87cf0f72 0x196c2d983b90c5e 0x34c18b81b502ce) (w 0xa0407b800b00c2 0x2b6c30840f78016 0x2c07b821c836b 0x1844c68061132e)) (q (w 0x3de2da88fc8017 0x8d403a85090435 0x16d40fb40758382 0xccc12741f7850e) (w 0x164c489860f0532 0x134c03a81f70c06 0x1f6203ac845047a 0x1d4401851901ee)))))))) (q (q (q (q (q (q (q (w 0x1d6005806109a6 0x183c3068b511541 0x183a07bcaed114a 0x90a0fbc29d0b2e) (w 0xbb43ad878d09a6 0x78c3ff86030bee 0x1d43ee881d10d2 0x78c20440758016)) (q (w 0x228443488a501f2 0x8e410dc5b515da 0x1d41d4823d0cfe 0x1d9452b40758016) (w 0xb3211ac0f90f32 0x8d4121c1e306aa 0x20c4402864709a6 0xc1744235862a))) (q (q (w 0x24c44fb8b4f051a 0x1fd41a6831d059a 0x20c407c88a1046a 0x207c40287e30866) (w 0x1d439687650f32 0x222c05c40038016 0x1d6419865d156a 0x22942a884b10635)) (q (w 0xb2c5bf8a88846b 0xf242be823503c2 0x228407c88a515a2 0x8d62d988890f3a) (w 0x213434f8ad11761 0x134c3ce8849110a 0x15345628b79062a 0x228407c88a5046a)))) (q (q (q (w 0x1e141c28848846b 0x3e44528917046a 0xc03a823d1142 0x211403080d30016) (w 0x2ad44458b1e846b 0x18411a87e50cba 0x247a11ac00301a6 0x18bc3c0834b14f6)) (q (w 0x2114452823d01f2 0x2c11a82390cfe 0x2ad444582b8846b 0x18411a88210cba) (w 0x1baa11ac00301a6 0x134c18a8a3b14c6 0x2b443cc872d0c8e 0x232c0f188dc8473))) (q (q (w 0x228411c87f51372 0x1f8c219883115a2 0x1d943cc881f100a 0x2c00182350e5a) (w 0x19bc57080aa8007 0x166406d8235817a 0x1e8439a894b0576 0xc5426980f90c06)) (q (w 0x20ec4118ad10192 0x8e600580030fce 0x93e32e8ab50c2d 0x1840018239107e) (w 0x13a442a400381a6 0x7dc13e423992fe 0x8e456887610e52 0x12042d988311006))))) (q (q (q (q (w 0x34c030865b0bf6 0x164c03242878c06 0x165411a898e851b 0x2b145768ad101ee) (w 0x229411c8bfb03ee 0x21a40e782dd0196 0x118c240831509a6 0x196c14385b30bf6)) (q (w 0xc069860300c2 0x191c26982690016 0x196c2d98aed062a 0xa3421640f780c2) (w 0x2c14380f7100a 0x1ecc185874081ef 0xb5416e80cb0f2e 0x1ffc40e854d039e))) (q (q (w 0x18432d85b301ee 0x15d207bc0030016 0x14240ed42358c06 0x7dc2c9827d00ca) (w 0x229411e8ad10b6a 0x6dc26e41db89a6 0xbdc19781f50c06 0x1fd43cc88a5047a)) (q (w 0x34c11a846303b6 0x2c16480f70eba 0x3dc140800300c2 0x1d207bc0f703d2) (w 0x17ea03ac0d300c2 0x34c0edc65b16f2 0x15cc20f41e980c2 0x190c185810b021e)))) (q (q (q (w 0x73c16a82dd0196 0x11ec438854d102a 0x1d432d85b3090a 0x18400581e91116) (w 0x2082001c0f70006 0x18407b800316f2 0x208c14680008007 0x134c41f88351076)) (q (w 0x2c064806116f2 0x6030898d0006 0x1c14780db15fd 0x1f92001c6811212) (w 0xb9c3ee400b85ce 0x1dfc0d581fe80eb 0x18ec120858a81ef 0x42e21b885515fa))) (q (q (w 0x20c57e8b3700c5 0x18e201813b18fe 0x78c52b410f8172 0x228407c86e30a9a) (w 0x2c7c00780130022 0x134c32c810f00c6 0x235c18a85790c8e 0x16cc11e806101a6)) (q (w 0x18e00083d10bde 0x21bc218813b09c5 0x2dbc5698bb715e2 0x2d7c15c410f8592) (w 0x19520f4cb6f0cb6 0x7a2085c5ef0216 0x34c030810f00c6 0x2d7c32d40638002)))))) (q (q (q (q (q (w 0x295a085c10b0ca6 0x12ca087c34d06aa 0xc740f1854904a6 0x2284452810f059a) (w 0x43c21d41e985da 0x1fcc3f588a1158a 0x20ca087c0f90f02 0x27cc64741f5852a)) (q (w 0xd340e081e903ea 0x229408780f905da 0x221451d80ba83d3 0x19c4562854d03c6) (w 0x1e1440388031142 0x229407c810f03d2 0x2e7461a87508177 0x167c0c7886a821f))) (q (q (w 0x7a614f895d06fa 0x6e40d081390105 0x7a209cc7c103ca 0x1ac410181390602) (w 0x8f4424868d0cfa 0x59c3f2877d114a 0x184000810f1476 0xd3c13d8c8e8273)) (q (w 0x1f6c2a583bf0272 0x2c7c45088710a9a 0x2ec3ec87e10fae 0x16cc2bc864709a6) (w 0x34c031823d019e 0x18410683d10bd2 0x2ee030898d0002 0x1eda09cc6370819)))) (q (q (q (w 0x30e447c885d0616 0x263409c87f31006 0x34c46b80b90cb2 0x22dc087413980c2) (w 0x7a60698a8c821f 0x105c0d9890f0ff9 0x1e7c2c288ef0362 0x3a42678255025e)) (q (w 0x3bc16e80830196 0x834438854d039e 0xfc40f485b3131a 0x16cc0678139021e) (w 0x2ec46b806307a2 0x1ffa05dc00100c2 0x20743f7898d04f2 0x18c106882111ae))) (q (q (w 0x2dbc05d80610002 0x170447e40bb8002 0x3be53b84a6819f 0x18405d88d70191) (w 0x238a000c00100c6 0x2fc409d8c230032 0x406980610756 0x218c4ee8ba48033)) (q (w 0x16ac1208343171e 0x3c5f8406395fa 0x64405f827c8177 0x1fd43fb87eb0f5a) (w 0x21da05fc8a50e9e 0x94405f859b127e 0x5f4270830310de 0xf9c45680cb01d6))))) (q (q (q (q (w 0x16cc00c80bb02ce 0x2de42fd86590cbe 0x34c00089db00c2 0x1fdc32787ec817f) (w 0x18bc428410f8fea 0x22a41df83e1021e 0x16cc00c80bf1886 0x276c0308b790bf6)) (q (w 0x2ea200cc0d30002 0x2d5c45489c9125e 0x2de42fd8019161a 0x34c00080bb13b6) (w 0x18446b801980c2 0x2ec31b8c54817f 0x4030865901a6 0x4e62c08ad6821f))) (q (q (w 0x43e05f810f0031 0x2fb20d8c54b0fe5 0x6c42a581e998e6 0x7d60758b4a8363) (w 0x2ec1df810f0362 0x16cc4c680d300c6 0x64030800113b6 0x12b442741f7817e)) (q (w 0xdc16782d103c6 0x18440f481b116ba 0x228c3218255052e 0x21bc31e8251047e) (w 0x134418184e118ae 0x32c075817d0076 0x130421c879f11de 0x7dc0788983115a)))) (q (q (q (w 0x34c03180bb02ce 0x196409c85b3131a 0x184106800113b6 0x2dca00cc0bf0032) (w 0xc4c0e782010aa6 0xfcc0fa82d705ba 0x3d445483bf021e 0x2fc06980bb0032)) (q (w 0x276c2d98061131a 0x73457140198002 0x222c04580e70996 0xfa426088a90be6) (w 0x18e24082a48077 0x403089db0cb2 0x120402e40198032 0x8bc43e84e70c6e))) (q (q (w 0x4ec471405d933e 0x2fe1f483e70ca6 0x15d44c883dd102d 0x42c41d80bf106a) (w 0x3ac10c40bf907e 0x39e065898d1012 0xec117863709c1 0x17201dc6531176)) (q (w 0x20d44c888170996 0x130407386530076 0x20ec41f80bf1152 0x34c030824f0216) (w 0x1c0a01dc0190002 0x194c0ed805d96ae 0x196c08580630cb6 0x34c030803b0cb2))))))) (q (q (q (q (q (q (w 0x1a3c01dc0190002 0x276a031c0191076 0xefc46b883512a6 0x263435e8808817f) (w 0x2fc45480eb0f7a 0x2fe32987f90fce 0x20d438181cf0a9d 0x16cc07a88a9077e)) (q (w 0x194c05f88d713b6 0x6400080d300c2 0x136205fc0630076 0x10dc4c183bf07ba) (w 0x18c106883f017e 0x6401d800100c2 0x660cb89bc8003 0x28ec45080f90d15))) (q (q (w 0xee1738a6315a2 0x1832030c6410585 0x1bfa031cb9f137e 0x2fe009800f0022) (w 0x1b9a069c05f0f59 0x1d7c30e40e78026 0x2fd442040f18b4e 0x290c3b880608217)) (q (w 0x2f4c42285410c4e 0x10cc030885e821f 0x1d943cc883b0fc6 0x3204604410f821e) (w 0x1f54051856d182a 0x1b9457d897b0ac2 0x290c4ff87711016 0x43c0d9832d0c4e)))) (q (q (q (w 0x13ec00088870a82 0x234c493410f8b26 0x2dfc51d8bc50312 0x103c2e185c514f6) (w 0x1f8c4028433190e 0x4087883d1076 0x300441e410f89f6 0x6c60008bee8273)) (q (w 0x43e000810b021e 0x1dc441e821b1049 0xe820e6cb41106e 0x20f44058bf70df2) (w 0x441b87390f4a 0x7342578b4109f6 0x1fa20e6c4fb0002 0x13ec00081cd1682))) (q (q (w 0x43e08780010216 0x20e400086271081 0x36c5688560839b 0x20945fb8987096a) (w 0x76e3b887e9107a 0x7a62448b151789 0x21ac5e286a7156d 0x1cb456881e90b3e)) (q (w 0x264c4b080dd1602 0x189c3f1881f0e7a 0xdb427d8a4303b6 0x183c558866c83b7) (w 0x87c3bf85b30f7e 0x2bbc3ea856d054e 0x1e9439c836d0bf2 0xf842cc82770b26))))) (q (q (q (q (w 0x261c0d98bf70dca 0x145c27d883d172a 0x7a600081db0a26 0xefc0f5c1eb0645) (w 0x25ec3e741f590a2 0x7d41f081ea83ef 0x189c09c80bf0682 0x40ed85130a2e)) (q (w 0x4e608781cd03d2 0x95c15089cd07a5 0x1945fb860f075e 0x86c4c383f7091a) (w 0x224c2c983f30a96 0x1fa441e8b650df2 0x73600088370ee2 0xaec568866d0369))) (q (q (w 0x33c596836714e6 0x1e643f188311126 0x30dc313872d0eca 0x42c1b684fb039a) (w 0x42e08780010272 0x12ca087c0f91049 0x19ac03d85050796 0x4e60f386af0d66)) (q (w 0x1c420dac5610955 0x129c2aa8533074e 0xbf405b82c4839b 0x73627e81cc83b7) (w 0x8a2060c4fd0181 0x220f4c1f1054e 0x66450241eb8002 0x148c000852883eb)))) (q (q (q (w 0x12407b82288407 0x7b40e540f7861a 0xacc1868bc30efe 0x198c1ca420d8092) (w 0x2440cb820d04e2 0x7a41598bc30efe 0x72a106c049061a 0x8661148227055a)) (q (w 0x80a10dc3a70955 0x2f3c21e42298302 0xf4a11cc3a3046b 0x16744f5423f8732) (w 0x28cc52087fa849f 0x189c314882884a7 0x201c5bb87e484d3 0x22fc3f94277939e))) (q (q (w 0x27443f742798fee 0xa061de82cc84fb 0xa1e3ef83591001 0xa3654b83bd1895) (w 0x202a147c62b0fe1 0x18a43f44295971a 0x1fa400087de854b 0x1e92165c50709fa)) (q (w 0x20a2174c7910002 0x4400882b0e92 0x2ab40758b628607 0x60426243179526) (w 0xc6e2608c1517b2 0xc7625f818117b1 0xcce3a687050441 0x13ec2a583bf098d)))))) (q (q (q (q (q (w 0xd6416786510196 0x2b9c574837c8697 0xe1c3224385924e 0x249c54543958682) (w 0x79c15186410b9a 0x14fc2a088cf12f6 0x21ac53086ad0d7e 0x1b2c0178b7f1212)) (q (w 0x44009800f0dc6 0xd6432889f715f6 0xbb43138b3b1476 0x1cac0008b9509f6) (w 0xd6427d86530ca2 0x45ca80ad163e 0xe860098011001e 0xea60338241136d))) (q (q (w 0x2e521d5c42709a9 0x18b405f43b98c52 0xf0e04883bd8e6e 0x12e21dec3bd0171) (w 0x29943c943c58ad6 0x13ac06043c98002 0x2bc15982b90036 0x1b8c365802f01ee)) (q (w 0x1e4c0098011001e 0x2440068b1f0002 0x75a060c5470f4e 0x2c2415c899f09f6) (w 0x44009800f007e 0x75e58f80010f26 0xae401d80cf0035 0xbc06080af0ade)))) (q (q (q (w 0x2c7c32986e30d96 0x1bf43d38091001a 0x4c008800f0792 0x340c281d7161e) (w 0xf2437e87a70122 0x30605a8898815f 0x3c01c830d0226 0x43c980130022)) (q (w 0x2c4458741d78f4e 0x2bc000879303ae 0x4c007803f077a 0x24400087930022) (w 0x8820ebc3b9015f 0xae21dcc2ad04ca 0x1cac00d43bd974a 0x2942508bea8793))) (q (q (w 0x215c10c81eb0ada 0xee4437824d00da 0x1bd419183250266 0xe404888e10c56) (w 0x75c37880af172a 0x4c0078b0f061a 0x3c63540a58022 0x44a099c0130022)) (q (w 0x6cc05a82210702 0xc3419682c10586 0x1e9c0488b0f014a 0x3c00880130072) (w 0xf2449089d68073 0x16cc0098011001e 0x75c31586f50de2 0x2e54009800f0022))))) (q (q (q (q (w 0x15ac2b240a5815e 0x171c2db80b901ce 0x2442d980a5017e 0x44009800f007e) (w 0x2e52052c0af172a 0xae210cc0af0c4e 0x2ee27d85070176 0x16a427a89d71301)) (q (w 0xee60578aa30862 0x31043088a730cd9 0x23442498993031a 0x227c5d286fd09f6) (w 0x80437186cb0122 0x2c7c0578b9506da 0x3c009801b0266 0x25b415c401b8022))) (q (q (w 0x2fc1dc83c50036 0xfc04880a50432 0xe431586f50de2 0x2e540eb8133163e) (w 0x4c0078011015e 0x3c31586f50682 0x2bc5ca80130022 0xb9c09987268037)) (q (w 0x4c008800f0036 0xb74393401b8ca6 0x244007865106b2 0x2b43d380130022) (w 0x29600d80398176 0xac29c40af8c92 0xc2c587819106f6 0x39c2d1803d05be)))) (q (q (q (w 0x159c05c80090b7a 0x16cc01f80910e4e 0x191c00d80ad015e 0x18a437880a50c96) (w 0x2fc00780110026 0x12cc1de40098c4e 0xf1405c85490742 0xfc048872b01ce)) (q (w 0x4c31486f1015e 0x189c05f800f0022 0x2417682cd0592 0x192c00d80ad0ca6) (w 0xbc0774009814a 0x4c008800f0dc6 0x2bc417684eb0952 0x1e4c00d80ad0ca6))) (q (q (w 0xae0048b950002 0x13ec1c28b7901cd 0xdc41b785350a76 0xbc53d84eb0056) (w 0x4400787930d96 0x2bc417680010026 0x2b43298009172a 0x78458d402b8036)) (q (w 0x129c0628b0b16fe 0x1cdc05c84a9150e 0xbc048862d017e 0x3c01f86e30d96) (w 0x1e4c01580110026 0xbb40048b950002 0x2bc400d80ad0ca6 0x2e54000879309d6))))))))) (q (q (q (q (q (q (q (q (w 0x24f457840098012 0x70c2a18897075e 0x1b8c365802f05f6 0x3c32980090e1e) (w 0x2e2015c0130022 0xe2017c02b013a 0xbe1b6802f0b66 0xe616082070a81)) (q (w 0xb040a682611191 0xc5401c403d858a 0x194c17d86e30d96 0xbc004870f0386) (w 0x1c7400780130022 0x260098011001e 0xfc01583c30171 0x1e4c0088013001e))) (q (q (w 0x260048b950002 0x1f8a007c5931025 0x28ac5cd40119226 0x18a42de882a8027) (w 0xecc3d8402f8ca2 0x20043aa87ca8123 0x147c28e802a813b 0x1ae40bd819e8057)) (q (w 0x2960248a5d01da 0x2b640580011001 0x88a057c62b0c62 0x1dc02240b990f2) (w 0x2ee25a84b301be 0x2205fc3df1435 0x2be2073c5e30bc2 0x161a099c1f30ad6)))) (q (q (q (w 0x175c2d2861f08a2 0xf1c59b8324831b 0x1a4033812b086a 0x1fea095c3a3007e) (w 0xbb403683a91372 0x1fa442186631016 0x2409581cf0266 0x15740f685b1179e)) (q (w 0x175c2c4858715f2 0x1f1a095c56b0b46 0x4ac03583c7026e 0x7b41d1803f0012) (w 0x16c457c855d179e 0x175c2d185890b0e 0x27fc4f3403f8ad6 0x15741e38435157e))) (q (q (w 0x11d4036800915f2 0x186c2c4858708a2 0xfc30e82a9055e 0xfe2d185d70ad6) (w 0x20c04380850011 0x2162db883e8107 0x132426183e109a1 0x4ae2f68008810f)) (q (w 0x13020cfcc1517b1 0xca20ebc4c5063a 0x21f404142078492 0x147c0044219973a) (w 0x986275882e8447 0x21aa154c5eb141d 0x183215cc66b075a 0x2c6a18ec5bf180e))))) (q (q (q (q (w 0x14f40ed82c702a2 0x12ac06182fd003a 0x2c6a0a8c0c30b3e 0x220edc681153e) (w 0x2092194c5db0bba 0xefc07380f5096e 0xb7406585630abe 0x80a1b7c1f30ad6)) (q (w 0x1b440044385890e 0x14ca1d0c78b0f0e 0x1f0a0c3c535030e 0x2f3415b43a38682) (w 0xadc1318322856f 0x3944d642638716 0x195a131c8b304c6 0x263444a82b7870a))) (q (q (w 0xd04131438b8cbe 0x294c1c581d10f86 0x27740b08bfc84c7 0x1f3a1dcc85702c3) (w 0x43ea83bd8c4e 0x2b4c43783b88787 0x22cc09a813d0786 0x40e887c30682)) (q (w 0x28dc51a82df04c6 0x3072131c2fd0f52 0x7443e182630cc6 0xee60008a35146e) (w 0x451b81d10745 0x22d40b083c28747 0xee41d18325026a 0x40e887c304c6)))) (q (q (q (w 0x1ea451a82df01ca 0x32c5a440e585fa 0x1f2407287cb160a 0xb7c17e87a914a6) (w 0x572072ca35146e 0x121c0eb415d8112 0x2b244da87f482c3 0x9a4589882e83af)) (q (w 0x34e06987d684c7 0x20a0ebc00103ad 0xd4c3f840b38166 0x75c5f743539002) (w 0x22c044860083af 0xee615886248747 0x1ac03384f9068d 0xf0e4dd8008868f))) (q (q (w 0x1eb2155c2ab1805 0x209a1e2c7f11622 0x221e4c7b71622 0x1eba1e8c5ef0be2) (w 0x99c53c43d791f6 0x24425342678562 0x1714620409191f6 0xd14058814087bf)) (q (w 0x27bc14883230656 0x195c24385e70bf6 0xf9c2ae40b18cb2 0x207c334882087cb) (w 0xb2c3ee43eb901a 0xfb60c785388597 0x1121f8c0011055 0x27dc32843f78d9a)))))) (q (q (q (q (q (w 0xfc45ef436586ca 0x2821f8c4af09fa 0x30b4050c0090bd6 0x102627589788807) (w 0x50200ac0150281 0x28c0414017802e 0x4f609e80828147 0x20a063c0c70105)) (q (w 0x4dc04140f381e6 0x20e0988082826f 0x156a098c5d71439 0xb2414041418592) (w 0x2c600080b08503 0x2372206cbfb131d 0xfd4253440f914a 0x14fc0de82b887eb))) (q (q (w 0x220442f42b98a82 0x11ac0e982048827 0x1e043a7803d0b3e 0x104c0a68ae50e2e) (w 0x1fe417d82c5017a 0x22042a082011102 0x1a5412742058402 0x14d40b5854101be)) (q (w 0x76a209cb4909fa 0x1fbc0a087f30576 0x255c2538a870826 0x1fc42758ad11622) (w 0x1c5c3c0874f0002 0x105e17d8ae50fae 0x2a5426283bf04f1 0x28e2216c0ed0996)))) (q (q (q (w 0x10b43b9443585f6 0x10ee30184350f5a 0x76c34a86cd0175 0x150c2cf824f075e) (w 0xbec0e1897b112e 0x25a428380bd15ca 0x2b4421a843b0fde 0x70c17d84170ff6)) (q (w 0x1f5c38b87810e9e 0x30b413540bb8ff2 0x76e024830b0ada 0xc6411b8b830351) (w 0xe41b681db0fe6 0x1fd430187170f02 0xc2c2a0859f130e 0xb12135c8970fda))) (q (q (w 0x9ac4254417817a 0x1ad420b8865003a 0x15042a1824f075e 0x9ae38b87810e9e) (w 0x2b140e781070fdd 0x1fca083c5bd117a 0x1a4418581071396 0x221c48084eb0f5a)) (q (w 0x1d3c4328b1b094e 0x9ac0e28909037a 0x1e0456887171476 0x16f42838510820f) (w 0x76c21687f30fde 0x43d68bef0ff6 0x1fc41b689f90fda 0x914275833b11e2))))) (q (q (q (q (w 0x41c05e8a870586 0x9ac0e2866f0d86 0x180c38b87810e9e 0x41e5688a3b0f86) (w 0x2e8c16c8ad90fe5 0x32c076827c83b7 0x1fac0aa82df03b6 0xe2a0edc7f905ee)) (q (w 0x23d432f86590e7e 0xbdc3f581db0ff6 0x1f0c3fc87d702aa 0x1f5c05d81070176) (w 0x29626580a48177 0x27e43d681078616 0x80438b87810fda 0x28f43d641db8fd6))) (q (q (w 0x9ae0ed83b31202 0x228431385cf081d 0x1e043a781490fe6 0x2744065850715a2) (w 0x1eb459189f884fb 0x9ac3f7827d0616 0x80438b87810fd6 0xc1c08489d084d7)) (q (w 0x3d41a4819a8213 0x28f416b838d0726 0x198c15981090fde 0x9ae3fb826b060e) (w 0x1fac0848a3d0fdd 0x1fe4135815505ee 0xb5c0c0801a8213 0x261418386590bca)))) (q (q (q (w 0x7343f7401b9286 0x1fb40ed856f0092 0x12a406187ad12ae 0x19743f884eb0036) (w 0x1fdc08487fb0002 0x15e40d88ac88037 0x1c5c3c08a5f14c2 0x28ec56882fb0a82)) (q (w 0x2ec00d87c31102 0x24ca00dc7d70ff2 0x240402140bb8a2e 0xecc20088970386) (w 0x1c5c249886b0cee 0x16742cf87ed0f02 0x1fb41d98a9b0a7e 0x25cc06a81928213))) (q (q (w 0x15b40dc40d5896a 0x8143e184b3077e 0x2b2c3eb84af0c06 0x12a40a38ada82ab) (w 0x21bc37b853504a2 0x1d3c0b3815509d2 0x5563eb89930e2e 0x226c29f81bb15e5)) (q (w 0x11cc03141938d1a 0x12d4580819300c7 0x1e043a783f30966 0x43fd89930e2e) (w 0x185455041938286 0x143c46886130e0e 0x64c3f6849312e2 0x309c42b80fd0286))))))) (q (q (q (q (q (q (w 0x264c38b87810e9e 0x164400087fb1802 0x19ac2de86708327 0x17b410f41b1808a) (w 0x281c0aa89331102 0xe641e785430fe6 0x2124346889b0362 0x300438b87810e9e)) (q (w 0xefc25a80db0326 0x3e408483f30966 0xb2400087fb1326 0x21ac35380d482ab) (w 0x14cc5398c410296 0x5544e0846508e6 0x3e438b87810966 0x35651980010ff6))) (q (q (w 0x52e3f687190fdd 0x15520aac50d1505 0x17a43f8855d077e 0x64e3f781d70002) (w 0x1fec3f7850701a9 0xefc53681d681ab 0x141c06a87f70966 0x64c3fd801b0fde)) (q (w 0x129c5438b1c81ab 0xb9c3fc41938952 0x28406588ac8363 0xbc40eb8a3305a2) (w 0x73c3fc84cb0f5a 0x22e41f085630526 0x214a050c0d50036 0x58645c83e102c2)))) (q (q (q (w 0x2843fd80010789 0x28606a81610996 0x6a2015c02b0cb1 0x78418c80d5846e) (w 0x1a1458d8a610d76 0x31432081bf14c6 0x12a4543862d076a 0x1d3c17384eb094e)) (q (w 0x6c3fc87170f02 0x40dcc7f102c3 0x130c14480ba8377 0x73c06587c30172) (w 0x2c2c4d982ef0e9a 0x1fdc2d18589170a 0x6c41a585b30b7a 0x18a43f882c9051a))) (q (q (w 0x6c3f586270fea 0x2843f981bb0ff6 0xbbc4fc40b98ff2 0x1eb43fc87170f02) (w 0x1fac1f980b90996 0x6ec00d82c9051a 0x191205cc0a10fe6 0x13a41c483810b22)) (q (w 0x2f4077811d037e 0x1dfc1868049016a 0xcec5f982c30996 0x1a140d988810d8a) (w 0x298c51d803915a2 0x6c0d880b906da 0x2e638b87810e9e 0x43fd850706c9))))) (q (q (q (q (w 0x6c3f881b10076 0x1c5c3c0874f02c2 0x1fbc05087f30ff2 0x7ac0dc40a18172) (w 0x6a05cc0a10a8e 0x1fdc2b687c3040a 0x28405c87f30ad2 0xacc47f861e8037)) (q (w 0x3c41e340a18ad6 0x2a6a05cc5d715f2 0x2ee00d87ed0766 0x111c15c8a711911) (w 0x298202bc057089e 0x15c47886270212 0x129c48084ab017a 0x6c3f680bb0766))) (q (q (w 0x15e3a787810e2e 0x6c3f681c5112d 0x427587f08177 0x129c05d80570ff6) (w 0x6e00d87ed0766 0x14cc29a844900f9 0x31bc0be801680af 0x5c0be8014802f)) (q (w 0x15a424c861a802f 0x2ee076814880fb 0x67a084c45b0939 0x52626284c101d6) (w 0x180205dc30b0175 0x220b0c61d1412 0x220d8c5170a26 0x147411141b98932)))) (q (q (q (w 0x1544142854a8377 0x76e06187b4839b 0x14d2102c5c112b1 0x3fe27e8b4901fe) (w 0x2b627e85070159 0x184c12b827f0cd9 0x69c2bf42238c1a 0x69e2c986f90a9a)) (q (w 0xc2c05580cb13c9 0x2c5c085811f13d2 0x19144e384df09ca 0x27e454387bf09d2) (w 0x150415f85610cca 0x1dc419c897b0faa 0xdb419687a50e72 0xecc2c985790c06))) (q (q (w 0x8e2055c0010dca 0x124322841b08ae 0x15b454387bf09d2 0x19943cf883713f2) (w 0x108c2b086b5034e 0x2ac2a089090faa 0x1dc419b833912f6 0xdb419687a50e72)) (q (w 0xe9c2c985790c06 0x437283b50766 0x42e09d83248157 0x47e41585b71051) (w 0x17742c4823b1795 0x16a427a830e834f 0x104c41242378862 0x2a1c41787a50e72)))))) (q (q (q (q (q (w 0x19e4070833a8473 0x267434286810d8a 0x2fda070c1c305f6 0xcb455f823707aa) (w 0x2fdc05583d4846f 0x8dc3228157107a 0xc54405826118ce 0x55e421884109d2)) (q (w 0x98c03083150155 0x1dc417b88870a82 0x21042c985790f4a 0x20da030c8431016) (w 0x73c0f088790ada 0x8b43a687050352 0x8e2055c7e90646 0x2ac164830b014a))) (q (q (w 0x2c6c3ea869109a6 0x19043df80e11212 0x12a456880ef1032 0x255c51d84a711f6) (w 0xc543d287390ee2 0x319c42082bb150e 0x1584160832d1086 0x29ec54387a50ee2)) (q (w 0x129c421880b18ce 0x186332815700c2 0x1fa414085d303cd 0x202c2a389cb014b) (w 0xf3454440ab8402 0x55e0db82050a96 0x20dc055830b0149 0x2424357886502ae)))) (q (q (q (w 0x158425384f114d2 0x1ce43b882bb037a 0x80419788410f4a 0x210c5408a7d121e) (w 0xb0c05e880b0ff6 0xcbc4218b550f7e 0x30bc63387fb1016 0x432030c0611086)) (q (w 0x140c20440a5891a 0x4364ff81828157 0x12d406c89650089 0x35c0ba41578966) (w 0x1a440f28123178e 0x1944be85510cfa 0xbf408240d78d5a 0xf8420d80490f7e))) (q (q (w 0xf4c06b88370ada 0x14ac2988157104a 0x19042b084a909d6 0x19e440c8047075e) (w 0x122c249848d0d9a 0x88c484868110d6 0x70c0de81c50faa 0xdb43d287390ee2)) (q (w 0x14fc1d3854100c2 0x14fc1da88431082 0x1e943b8867a808f 0x150429f804709e6) (w 0x123427f8532808f 0x4162b58b3c81af 0x1e82091c4250a69 0xecc57b4157951e))))) (q (q (q (q (w 0x56419280b882eb 0xad4455806d0c8a 0x186c078828908a2 0x168c2c485870c3a) (w 0x189c5e240b98bae 0x60e275853a81e3 0x1e120f3c5bd15d9 0x5d43c4422385ee)) (q (w 0xefc4d1878882eb 0x3b452e84c90996 0x26343d285070f1a 0x1df4521809909f6) (w 0x88c17e877505ce 0x13f428382e88447 0x1dd211cca43046f 0x8dc3c68a3d1332))) (q (q (w 0x1de404980951486 0x1b2049c22302ae 0xc343bd42378106 0x70611181c08477) (w 0x95e17486310f01 0x197c3ce81e70f49 0x275c07841e78cc6 0x13a4275879105d2)) (q (w 0x13c04a80990a76 0x14c037807100e6 0x13ec52140f180a2 0x16cc2de87a50caa) (w 0x79c078879d0c22 0x8ea078c0970132 0xd640e041e78566 0x60a0e0c0930efa)))) (q (q (q (w 0x25617480950132 0x3c607887850382 0x1e5411c889f0f19 0x5d40ab877901e2) (w 0x151c08d858881e3 0x2bb42d980f10126 0x2ee411c878c82eb 0x1de40f880f10cb6)) (q (w 0x3c20c1c0f102ae 0x88c049877d11be 0x1e540c187a50c96 0x16442c9879902ea) (w 0x26457686130b66 0x240c0864097812e 0xf945a28083032a 0xcf403682390f1a))) (q (q (w 0x3c40f681f117c2 0xacc0c68a6d0bae 0x20e0ab87790ad6 0x2043d28661115d) (w 0x1df411180830f02 0x20e07881cf0126 0x1e140e081830f49 0x25c3ce85d70106)) (q (w 0x28a43c781fe8107 0x1b4c2a685b30126 0x13c07881cf0106 0x14c037807100e6) (w 0x20412b408380a2 0x24c3be80830f02 0x20611180f1039e 0x2045e286270129)))))))) (q (q (q (q (q (w 0x1bc0388073009e 0x13e3d0805100a6 0x188a028c2cb182d 0x2e2029c45d08ee) (w 0x198c2b485a3167a 0x1c62b78b3c80df 0x20b2039c4f513ad 0xd043fc80730c62)) (q (w 0x175c03740739156 0x7ac55c886e80df 0x1d244af40818cc6 0x13d41dc886e8107) (w 0x1cc322808303d6 0x205a049c6630b46 0x161c05087d3120a 0x1be03785d70b46))) (q (q (w 0x239408588e70191 0x20426b82b10012 0x21bc27b815b034e 0x1bc04980730c8a) (w 0x1d244af86630b46 0x32409788e6812b 0x21bc040810b04ce 0x161c2c683290106)) (q (w 0x24c0398645012a 0x1be33185a300de 0x4dc096842f00d9 0x219a039c2490482) (w 0x15342a1825f0346 0x13c010823d0a7e 0x12ac2538a9b175e 0x41d3839f145a)))) (q (q (q (w 0xf22040c43f072e 0x101420381150a96 0x11841d284a1077e 0x22404589e90102) (w 0x5dc0be88d70002 0x215c2c385d90b66 0x18dc4ee8137025a 0x1b403989ff0cb2)) (q (w 0xc8c1208325025a 0x20e4a181ba8103 0x15b41f084cb0291 0xc401b8aae8113) (w 0x1db417d820a8063 0x2240188756806f 0x1d1c5fd8761047a 0x24b43a54093806e))) (q (q (w 0x8f40188757175a 0x2fec3b080350066 0x24c3a180370e8e 0x18c43fd40318eda) (w 0xd6315801a8067 0x100a01bc2a90255 0x2b43ff40938ada 0xc4027836a812b)) (q (w 0x2660278908812f 0x1a02050c04f10d5 0x13c02c40ad809e 0x2e6027868480b3) (w 0x1ea064c04f0cdd 0x1a0a03dc031009e 0x19ca078c031009e 0x19f2085c031009e))))) (q (q (q (q (w 0x1a32086c04f0062 0x212208ac031009e 0x2192095c031009e 0xc4003412f8062) (w 0xc40278ac0800f 0x55e0188ada8293 0x2a220adc0310e0d 0x29a20bac031009e)) (q (w 0x13c2104183809e 0x65601884bc831b 0x68e018804f0ac1 0x24720d3c04f13e9) (w 0x27e20e0c04f0062 0xc40df41ed809e 0xc432041bf809e 0x13c55041f1809e))) (q (q (w 0x13c19841ff8062 0x13c288420b8062 0x13c53042238062 0x13c0188a6a8473) (w 0x8f6027866c8477 0x295212bc04f0819 0x13c01d4261809e 0xc40e3403b8062)) (q (w 0xc407741c7809e 0x13c00140ef809e 0x13c01e40038062 0x13c01881b4807b) (w 0xc40278138836b 0xc40278b1a8273 0x13c01885d484cf 0xe6027803884d7)))) (q (q (w 0x23020c3c031030d 0x93a13ec031009e 0x13c0a8424f809e 0x13c46d41518062) (w 0x13c102427f8062 0xc40c942058062 0x13c02b4193809e 0x13c07040318062)) (q (w 0x13e0278a3e80af 0x262070c10d0131 0xb8c3f3412f825e 0x20b2140ca350fa6) (w 0x208c63684fd0002 0x513 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089179),(1,14456896080715849821265948052142915588),(3,1787965338231652356),(4,13825851550),(5,1080963974248136761),(6,869295344739205270),(7,1053952271551668296),(8,1053942375946723382),(9,72544109470549429364244616),(10,981874339568910491),(11,119857237680279),(12,9445602257235738878105),(13,1523770),(14,3758383124),(15,145140366901257),(19,127006546518185),(20,130307900055741),(21,1153061706769219687),(22,8707921675158453280930),(23,8855419009925252890686),(24,269899341715526069784322342916),(25,139650460008539),(26,1523839),(27,8818602140153620512926),(28,288262265747308548),(29,4464575984431777824772),(30,32946032777860114609897476),(31,9372031486162768306302),(33,145138219417609),(34,12027736546106405347394),(35,139654083887212),(37,11275534473),(38,13423018121),(39,188186230407953749620159610884),(40,117659958558774),(41,77380144857964063271477424),(42,968380583385440407),(43,20106865536720714103322861248767524868),(44,1842014031989407748),(45,69823350890534),(46,9408915964910835785887),(47,4026982425),(48,139654084427902),(49,62129655439439),(50,62129655570479),(54,13691617436),(55,132506923311224),(56,77380144857966262361792681),(57,8670884048183659585691),(58,963870383936290873),(61,222656339492894),(62,77380144857966264375173321),(63,35738154885156),(64,1148547110213738655),(65,1153061708514451671),(66,1080933737611255915),(67,1040453574142918806),(68,1040449724912836761),(71,6789194546679119134856),(72,13423018076),(73,1058472919515340958),(74,117660629852224),(75,34156250045203587925491742),(76,1747438439814627332),(77,824250549083619368),(78,981890283158061115),(79,117658147291287),(80,1769956437951479812),(81,13020446739),(82,7584178255),(84,51682885197843),(85,6107439135),(86,1783467236833591300),(87,12885426235),(88,77380661375806427918459063),(89,873787398487720084),(92,1823999633479925764),(93,1040449723704877209),(95,1085498367583838409),(96,1220699),(99,873787398689071253),(100,1805985234970443780),(103,62129319632943),(104,128653062037528),(105,837769596450078778),(106,737844302088335933837981024291),(107,62128581730383),(111,10256632915856673923090),(112,23576857594774246886965252),(113,873787398823288983),(114,92367097372712),(115,132507192058014),(119,50581561868309),(120,220457316237342),(121,968380584794800279),(123,4706088541220902511881684694409369),(124,5838921759),(125,117659959255191),(127,414381199335825429),(130,77380144857966264375058601),(131,7933005280785607237785),(132,121510062309576),(133,224855362748446),(134,213860246470686),(135,1144031961552445471),(138,217708537167902),(141,126456052408487),(143,8855491117548680634458),(144,932356736383549611),(145,12396716471273719922720),(149,215509513912350),(151,22972025741072761161400324),(152,1085496718316355740),(153,1085496718316200105),(155,873801142920011931),(156,2069021195043428880163663530573828),(158,986394983572717723),(159,544971293200932902),(160,140203236450487),(164,1765463286570541102),(165,7896107285734656532538),(168,4464621032525229400068),(170,69824357605407),(171,34155142983842989261160452),(173,23576414872910430543773720),(174,9445818439364708262040),(175,77379406785514940790980760),(176,5192925804921273150664215358734510),(183,5839118358),(186,23575750781117127500988420),(188,101167351996575),(193,216060276342788),(195,279802862029664985249359273988),(197,35736074264598),(198,1765463285496799278),(201,50580487946244),(202,1765463286167887918),(205,88521290514584),(206,9445818439364976697504),(207,1044962122109862046),(209,37935634415634),(211,14499483151244267323396),(214,1062978718233215141),(216,122610245099694),(218,20342844325906),(219,4169428067158132719663),(220,1085482422651699358),(221,140202699579566),(223,7247986706),(224,18777536133840749202593023269078810652),(227,18777536173458155411634071908858953732),(228,9445602263834016809135),(229,11544076450),(230,6912786479),(232,17047027771),(234,1153027620029718697),(235,1917114),(237,119856968712213),(242,10846928735012546469922),(243,8892235973167320187033),(244,70126220802706440843501704),(245,15638249691),(246,324294909983137796),(248,4630814741),(250,534850852614991881575043637396),(251,128654135623786),(254,8560262141533687939208),(255,279798025736176287515788148740),(257,122609909481630),(258,1765473183786131486),(259,1058449279075770522),(261,32342566095814472189067268),(262,596757225156414555084433989785),(264,7315169300),(267,9372026984762365960366),(268,8670969634721742938274),(269,1613844),(270,131957100331120),(271,8781690621113876734121),(273,2576145827361901131851112678391812),(276,122609909481623),(279,100065961246871),(280,576943232097481940411245297800),(282,8634121188616904990914),(283,7527145383217088184475),(284,33853944816841030470172676),(285,314470926191534729070658289668),(286,188186230592479744849797677060),(287,12027664488512367419461),(289,463906499505610799),(290,7315324948),(293,70427050282542497671733408),(295,1747458785141817348),(297,17047437498),(298,864793393237540886),(299,18777434721792730981080334739743850500),(300,11216124833512066236456),(304,26374709252),(305,17047568602),(307,2545848859249099292676),(308,15705260159),(309,38085258972482823352860702),(310,2292145045748528282257584197664772),(311,8855509141296394911912),(313,1071985916615409820),(315,9372026958920352137238),(316,8855473085557984772154),(318,7248511004),(319,23576414949485369715179550),(320,12215189561),(323,8043645207329901330495),(324,14362280031),(325,574473698252265855907775398024),(327,119859250716762),(330,139650863153216),(333,292764765124894758),(336,11215908654132681343016),(337,11216124826914795126824),(338,139650191286326),(341,8892402629995650359471),(347,1153061707306418334),(349,925741),(357,117659958763574),(368,12886392889),(373,128655075303478),(375,544992183921860649),(380,1071986469458370723),(383,65289410719595254227607702),(385,1148479484744908864),(392,8855482102108055453832),(395,1085494518219350169),(397,1044962121640239302),(398,62129655570511),(403,918840439406411930),(404,132507192090782),(409,72542633555358405973295240),(410,32439351353369),(414,112163139592379),(415,130299712094281),(419,132505782460589),(425,8043645209528924586047),(433,126457461932231),(434,572008833481105455),(439,9372031483960523825278),(450,131406606549150),(453,1148535565677158553),(458,8707854100824352825521),(461,1486237360290619461),(464,140754603040983),(465,1144045712696983711),(468,130857655820461),(469,6693457640906531112244671846826010),(472,62129789542448),(477,128657222787167),(478,128654135779368),(480,572019281995948105),(481,927842690590425241),(483,102266125508775),(488,140203773485214),(490,51131921694776),(491,105563317567552),(492,140203504943279),(493,1040442578087477443),(495,572019280452116525),(498,1071984270166909123),(501,8855491115354556457046),(502,51682415747101),(503,1035945575865450695),(504,131948912304215),(506,50582971293767),(507,14352026299393808851010),(508,869295345141883030),(509,34156176217695445995421728),(510,292766965087797279),(517,534855083523211045912232255624),(523,3758391315),(537,8633941017688204460089),(538,8120508441),(545,1486240109874995269),(546,6308864069),(559,42207857228854686786692649258524942532),(564,7449731145),(566,8523364145387386757278),(567,7121289990348513550496),(569,7449796687),(586,12396716465226540220488),(589,9445818460806594502832),(591,131955422773452),(592,131955422773448),(593,131955422757064),(630,6107537476),(647,69824827482185),(656,139652943790294),(658,628946084214071732561382129866),(674,884741),(682,6107619398),(683,127008559980710),(711,508967238280683567),(716,876621),(728,132506654728361),(743,572013783833649199),(745,292766964886396967),(764,876589),(778,761933),(793,1801509127295025210),(799,100065759428662),(807,62129789821001),(824,60480052191267),(826,8560118009301235474568),(828,3252489),(839,12483231851),(840,1751969531393949754),(842,3186967),(845,3350807),(846,3186971),(853,79791760677940109869613080),(854,3186983),(856,3252519),(858,3186987),(859,3219755),(860,65289927183393321821347976),(868,103366643671191),(870,3187015),(873,569483248557709473859642834972),(875,3187019),(876,3219787),(878,17114579055),(882,139651399532613),(886,292768064398008357),(889,1769983929903431738),(891,69825163092048),(897,118209782268063),(898,131954281685163),(900,132506923622602),(911,17114734830),(913,17114734823),(919,1745010707),(921,1062978720179380399),(926,1053959969072562198),(928,1053959971824083030),(930,7181017129),(934,1400997),(945,122607896027295),(947,6789122480287914311816),(949,8560118005450527793189),(951,1144036915530023087),(961,109963646402618),(963,140754603040943),(969,981897980142665818),(975,16107839691),(1059,972895730301067417),(1067,15906726044),(1068,752701396206807393104721936416),(1069,102265051635863),(1071,66524480462884),(1078,130307900022971),(1079,14832853164),(1080,60480052453449),(1081,34156213115687193176113200),(1082,4362534957),(1085,884803),(1087,121508652867741),(1088,102265856147493),(1091,7584178244),(1094,111063761215557),(1096,9372026971014980370544),(1097,60480052191273),(1098,106115154305177),(1099,598052),(1100,745492),(1104,6912925775),(1106,5),(1107,60480052387913),(1109,13691789501),(1111,140754603090151),(1113,12953542810),(1114,16175177884),(1116,1071984270166909129),(1118,69826572509222),(1119,69826572509254),(1121,69826572312638),(1123,14965932064),(1126,122060220317767),(1127,7248076835),(1128,62128715800608),(1130,34156250004671740967845920),(1131,140203505017054),(1132,7121289990348647768224),(1136,1085473625686343849),(1138,9445602263833278406807),(1139,999917328803635350),(1142,70126220762173494508462216),(1143,1663173),(1144,884809),(1145,10940022933),(1146,106115154436265),(1147,56631157776457),(1148,101167352062115),(1149,753689),(1151,14027415752),(1152,557081),(1157,127005875314838),(1158,1071983718397690025),(1159,66524816039972),(1162,100616454783063),(1163,58830784749615),(1170,140203236507823),(1171,292764765796040735),(1172,47833118335007),(1173,292764765124861984),(1178,35737886236692),(1179,598036),(1180,4685981961959567392833),(1181,884813),(1184,8707921659766498492578),(1185,140754603090095),(1186,62129655324720),(1188,69826169856070),(1190,8744815148463807750298),(1192,17046634587),(1193,16039862342),(1194,6107619408),(1195,753737),(1197,1810505),(1200,51682885427225),(1201,1153051261744455867),(1204,3758432276),(1205,900819989152989241),(1208,62128715956297),(1210,3758391321),(1213,884777),(1219,7584178212),(1220,534854781291855223646099546248),(1222,17114579137),(1224,62129588461641),(1225,572019281391706159),(1233,5369307206),(1234,7583899718),(1235,8855509139098915356857),(1236,7121289985950198522009),(1237,1153061708111864030),(1239,423388947407233093),(1240,999917324843491401),(1241,66524614680598),(1248,5839118368),(1249,69825095802905),(1250,463922444504735766),(1252,127005875265686),(1253,127005942538409),(1255,9372026958920352137279),(1256,8523538454),(1257,1058459725174702275),(1258,132507124981962),(1260,10805797016),(1262,129205234262179),(1263,1148547660305096860),(1264,103366643736739),(1265,869298094524989473),(1266,60755311598650549368701076),(1268,1269909),(1270,9445602263833815261337),(1272,129205234262191),(1273,30790016966703),(1275,61026653888559),(1277,129205234262189),(1278,1053964920901877919),(1279,122608164495519),(1280,103366643687583),(1281,9408879931715770310831),(1282,65289410679062857581273236),(1285,9445818460807802511536),(1286,77378373745326615895974041),(1295,8892402629444485013660),(1297,873798943896707223),(1298,819747501359702073),(1299,35738154639379),(1303,139652608213087),(1304,119861129764959),(1305,14631256191),(1307,105564391546937),(1309,77),(1310,118209782292633),(1314,1071983718196240559),(1315,114912656949447),(1321,118209849516185),(1324,12684927138),(1326,999917878961954969),(1329,458797),(1330,745545),(1337,7584202829),(1338,139648178307164),(1340,9445737374571684036767),(1341,4362534941),(1342,3959881757),(1346,8855473088856519991360),(1347,753683),(1352,51682885541955),(1354,1040449724912951449),(1362,128657222787158),(1363,1071983719337238694),(1364,1040453574143320214),(1366,1085498367583903945),(1368,6308470809),(1369,490928097672495149),(1375,13691756731),(1377,1053959968133062742),(1378,60480052453443),(1379,6308864032),(1380,14631256171),(1382,62128715800605),(1383,753693),(1384,29),(1385,15772115117),(1386,1053947873505157184),(1390,51681408819221),(1399,7584178217),(1402,1342130966160039973),(1405,6308765725),(1407,30790016950294),(1408,69826572378189),(1409,8892393620047616549033),(1413,35738289102886),(1416,745497),(1417,139653681234011),(1420,8892393620597372362921),(1424,140754603040999),(1426,4169256925423215099940),(1428,140203236270255),(1430,8855491124145750261822),(1432,139649252049004),(1433,8781690628810659405990),(1434,59929558188052),(1436,1062978718233223331),(1437,571992890562502694),(1441,140203504943311),(1442,8523364145386782736542),(1443,4169459607200273539135),(1444,6107619350),(1447,35738289111069),(1449,118210453495961),(1450,8120664089),(1452,12953542826),(1456,69825901289551),(1459,14647174204573161676866),(1460,1085473625619234985),(1468,17114734814),(1470,60480052518991),(1471,35738289111085),(1475,14462751801482010001480),(1483,7315497028),(1487,62129655504975),(1488,102815545712794),(1493,824251651682721945),(1494,1040449724912951465),(1498,869295344537772182),(1500,1148540514955804839),(1503,215506963595273),(1504,8560212598639050645640),(1506,579387977797812130688010534940),(1513,17046634603),(1514,17047568504),(1515,131952670539884),(1518,128658296528998),(1521,139653681774656),(1522,15704514680),(1523,128654135607333),(1524,1049460773398061253),(1529,102264782422074),(1530,131957099847792),(1536,15704998015),(1541,128656283263048),(1545,8634112172071532355678),(1548,1053939631262097570),(1549,1144014369366941753),(1552,128655746392128),(1554,8855256872089578569766),(1556,17047175288),(1560,67103352950434545473380504),(1561,1062978718233223341),(1563,1080992568865448047),(1566,9740241199025571037208),(1567,12483289208),(1572,17114734827),(1583,100065759666233),(1584,129758144315567),(1585,508967237408497712),(1587,1144019866925080633),(1588,963872583362273338),(1596,76775645045663053291045066),(1598,1220676),(1603,8633941017688607113279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2167789 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99613282710645 0x20da042c0851075 0xb9c3f142718a9a 0xc1c46c428d9076) (w 0xad616980b28553 0x79215cc3f11041 0x7d208ac1150d62 0xbec4b441f5861a)) (q (w 0xb8e1f189d285a7 0x9fe141817104fd 0x1ed43f882fd0669 0x201c17687e485d3) (w 0x15ac029855c85e3 0x31409740538566 0x7fc1be412f817a 0xc661da84ec861f))) (q (q (w 0xc92198c87b0089 0x5140924335826e 0x1d8c15b4125814e 0x280c0dd41458cb2) (w 0x45e0c281168697 0x28321b5c0c30f71 0x41c4084399861a 0x5b41be439f8f6e)) (q (w 0x5b6303820506ee 0x8164a181bb0cb1 0xee64fe8ba105b9 0x14e215bc2b70cb1) (w 0xeac31943c582ae 0xf260b984b48757 0x209a06ec0dd059e 0xee21e7c8370002)))) (q (q (q (w 0x17941c2822902fe 0x75a114c71f16f2 0xee632e86570bb2 0xf4e3f8862b105e) (w 0xc7a1f1c089104d 0x1c940938175034a 0x2bd2078c0f10d46 0x3c4053831f0c5e)) (q (w 0xddc14c807b0d76 0xb0c4878b4f16fe 0x1ee41682f7065e 0x28429d844f0c19) (w 0x2b44415872502ae 0x20ac1fe829d06e6 0x20b417b832f07a6 0x2d1a078c7f1069e))) (q (q (w 0x3c41be852d0a5e 0xd3c0a4865b0b66 0x14141e9882b00f6 0x20b417b8a2f07fa) (w 0x12bc27d87f1065e 0x97c22480a080f7 0xf4a078c6110c1e 0x24ea0a4c82b062a)) (q (w 0x1ad405c8175849e 0x14fa0d2c7250d76 0x1c064824f075a 0x49c35086a30d3a) (w 0x2bd418f8169014e 0xcbc39281bd034a 0xddc14c862f028e 0xb0c0a48b7f06f2))))) (q (q (q (q (w 0x20b448782f7065e 0x43423889a2814f 0x13ec4b8844f0132 0x97c30885b30cb6) (w 0x49e39289450926 0x206c065807b0969 0x2d4185810713ca 0x20b417b832f0586)) (q (w 0x1f7c0c887b5030a 0xc541b680a7069a 0x524093880f013a 0x20bc1a78351121e) (w 0x51c18a836d06a6 0x20b417b832f0586 0x93a03dc0a706e6 0x2eac18e86ad05d2))) (q (q (w 0x15340e7811503ca 0xf645a185b30012 0x1f7c41687250cb6 0x2b741e2409d8f96) (w 0x235c04e8826822b 0x27427d8114813b 0xdf4495829f037a 0x52439281d700f6)) (q (w 0x243c17b832f0586 0xd341a78351105a 0xdb40538353105e 0x1194095407b862a) (w 0x27607886110a96 0x1ed2053c3570255 0x3c640d87df12c2 0x8da08ac341051d)))) (q (q (q (w 0x1cc004842b0242 0x20b2090c2470482 0x2c92093c80105ee 0x3d426441478386) (w 0x5a60b883c88293 0x69640082f714f5 0x235c11bcaef1051 0x177c41581f30f96)) (q (w 0x62c18742998cb6 0x64455f843f02de 0x1ed4196837f1002 0x32c0be80e9064a) (w 0xa6416a82dd05be 0x20ac0b3805d1036 0x196c2f985df0012 0x17639289250cb2))) (q (q (w 0x1fc44c6807b1001 0xe2c3da405d80ba 0x20b418083051002 0xb6c0c082b682df) (w 0x1f2c0f981270cbe 0x1741a582df02de 0x1c8c0a3882a824f 0x7cc3e581cf024e)) (q (w 0x206c27d8914824f 0x49e093805d0696 0xadc0bf88b31591 0x197c59088290cbe) (w 0x1741a581271002 0x20c330865880bb 0x1e1c01540838cc2 0x20a4129802b8cbe)))))) (q (q (q (q (q (w 0xdb418141279592 0x51e519882f1592 0x1f2a0b7c0cf0075 0x15340ec81cf001a) (w 0x59c0c085b30256 0x1f7c4c682b70cae 0x51c13088a102de 0x206c519882f0cbe)) (q (w 0x364168725024e 0x10040a88183177d 0x14fc0e181c5094e 0x49e1d98493112e) (w 0x153413082830255 0xdb43928169012e 0x206c450800d062a 0x195c4ff8384812f))) (q (q (w 0xd0432f8659028f 0x20bc517802e8303 0x20ac00680970302 0xd040a38b78812f) (w 0x223425941478cc6 0x13a40398137094e 0x277432283250646 0xd042a383a30b46)) (q (w 0x51c51786631036 0x98a039c00d012e 0x1b41ca84550b0e 0x4b41c8838f116a) (w 0xd1c331834102ee 0x1cc0068097028e 0x1ce0068341064a 0x2774194812113a9)))) (q (q (q (w 0x1cc192832304c6 0x3404b81470682 0x152c4ff88cc80e7 0x5c2c385b30652) (w 0xc9419181590242 0x20a42d189dd0c8a 0x20bc33183410c4e 0x5e039800d0106)) (q (w 0x14b42978b350c19 0x1ed40ed82fd0202 0x130426484cb0196 0x49c45f880f077e) (w 0x13ec2de882d0e4a 0x27204bc82f1056 0xd9c449885f047a 0x2d543da8b530fbe))) (q (q (w 0x29cc05c86c50676 0x153456882830576 0x20bc2de8097005e 0xc541b687250056) (w 0x5c4158073001a 0xa445ac4017905a 0x197c32b86590376 0x1cc006801704c6)) (q (w 0x4dc1238792801b 0x5e4ee83250646 0x73c2b386c9006d 0xb9c26480cb05a2) (w 0xfa41f380168057 0x34413882d0056 0x76c169402b8682 0x9c017cb530f96))))) (q (q (q (q (w 0x13ec416802b0fbe 0xde00688271462 0xa3a039c65f1355 0x209c039882f006e) (w 0x263413184fb001a 0x9c413403789f6 0x20b40178073801a 0x1fc40158262805f)) (q (w 0x20bc01787df0c56 0x484384402b931a 0x2d64192826913ba 0x20bc31587f10682) (w 0xbe0068827131a 0x25e0ab804f0a71 0xb9c31581c50071 0x2c044b08ad1012e))) (q (q (w 0x206c07c836d0e4a 0x263441783650056 0x20ac01b882d05ce 0xe2015c7df005e) (w 0x9c3e5802f8386 0xdb43928a33062a 0x209c015898d105e 0x1cc3e5409d801a)) (q (w 0x20b4015809d05f6 0x1ce1a081d68057 0x22bc59082371055 0xac25785210cbe) (w 0x3c204ec00d104e 0x209c02e82970032 0x164c30787cb001a 0x16cc1c28829013a)))) (q (q (q (w 0x22bc32b8b211056 0x209c25785210cbe 0x660158037001a 0x161a04ecb290375) (w 0x121c23f880f067e 0x92a078c5270126 0xf9c2b383e5042a 0x62e274819282ef)) (q (w 0x94c0ecc34113fd 0x34413802b013a 0x3c410ac0191036 0x27441786271052) (w 0x209c01580191036 0x278c46840f1801a 0x155c40789a70426 0x149c5a28093033e))) (q (q (w 0x67e00688270c06 0x22c0bd8177002d 0x1fc41a089dd033e 0x3c42d9811f0c56) (w 0x206c04e882f006e 0x34413802b0032 0x18d41c840178c06 0x161c42b88b302a6)) (q (w 0x149c243847f04de 0xd045778829042a 0x180c00b87cb051e 0x6440d809d105e) (w 0x5e00688270056 0x2740e881d90fe1 0x209c01580191036 0x45453c4037801a))))))) (q (q (q (q (q (q (w 0x27441780370566 0x209c01580191036 0x282a01bc663001a 0x203a078c2b30ad6) (w 0x164403e85430766 0x3c43e581c312f6 0x198c01b852701ce 0x206c04e80171056)) (q (w 0x34413802b0032 0x5c046876e802f 0xac00c881b013a 0x6fa006c00d104e) (w 0xdd4107401795f6 0x664ab8123003e 0x11b200fc3dd0011 0x272408882b5026e))) (q (q (w 0x13241f38a5305ba 0x8e2015c0ed14ba 0x298c56e8543089a 0xbdc00e81bd119e) (w 0x12cc2328030806f 0x2845c340318a66 0x59c1aa812a80fb 0x203c04c8093169e)) (q (w 0x1c9424684930922 0x20b4006880105ee 0xfb430a8098811b 0x13ec46b40f18a66) (w 0x1c9404680f10223 0x1bcc34888290576 0x191c006880100f6 0x93a046c05d0fbe)))) (q (q (q (w 0x25ec16982c1029a 0x2343e540f18386 0x191c03d869101e2 0x20b4006880105ee) (w 0x13ec32d408d8e4a 0x2640a7893481e3 0xf440788ac70a6a 0xc7409581670312)) (q (w 0x1bcc41482bb00ca 0xbdc323807b0d22 0x1c94416800d1002 0x14da032c08d104e) (w 0x53c305854b031a 0xb0c0db837d02da 0x93c19c8b4f031e 0x1bcc046882700ca))) (q (q (w 0xbdc03d87250d22 0x20b4323800d1002 0x16cc539809880cb 0x1c940b980f1169e) (w 0x3440082f70576 0x16ec2c7408d905a 0x110c36e857e822b 0x4ac35b86d90466)) (q (w 0x6f444382bb00f6 0x2e7c27d81150a82 0x3440080650b26 0x8cc221857e823f) (w 0x2342d986b50dae 0xaec03d811f01e2 0x4542a081bd110e 0x3440080650b26))))) (q (q (q (q (w 0x8cc1cd857e811b 0x692078c6b50dae 0x221a08fc82d001a 0x249c3ef4137888a) (w 0x209c29c805d0c12 0x3c408685b50312 0x47c09b8099014a 0x15040de8115011a)) (q (w 0xaec03288870b26 0x200417b807b0e4a 0x209a02ec82d001a 0x1f7c494820b0e46) (w 0x20a417b87250452 0x1974102881b1892 0x1ec3f8805d1056 0x1760068801105a))) (q (q (w 0x8e433b84931879 0x97c48081c30306 0x23c41d9889712ae 0x9d2032cad11476) (w 0x1c94032408d855e 0x29602e882f0c4e 0x2d3c161864d15b9 0x2d8440d40f18672)) (q (w 0x4cc083810d104e 0x98c417828706b6 0x6443da818900ba 0x1f7a08ac00d1002) (w 0xa8c11589f30616 0x12408a8377052e 0x21640d981910f6a 0x3440082f70582)))) (q (q (q (w 0x1f2c2b78603105a 0x90c1f18a2e822b 0x3440082f706ca 0x47e02e882f105a) (w 0x41c4138a2f0b9d 0x200408f87df0266 0x174131882f001a 0x17341f1881a823f)) (q (w 0x20bc285865108e6 0x554086413380ba 0x203c08f813300fa 0x3c439280990c06) (w 0x20b417b805d105e 0x206a099c00d1002 0xdc408681071382 0x47c099835d050e))) (q (q (w 0x1f2c08a81ed0f6a 0x26405c897b0d82 0x3c431387250472 0x20b417b805d105e) (w 0x294407800d1002 0xbdc43a41158c06 0x47c51d8114823f 0x456416800d1002)) (q (w 0x15b43ef81e1104d 0x73c19982250616 0x8b4382874d0352 0x15c3e580490646) (w 0x13a40ed80c30326 0xcb42c8859d0c8a 0x1c9416082c50a82 0x203c03d87f105ee)))))) (q (q (q (q (q (w 0x19944158801023e 0x4ce416800d00ba 0x200408f87250315 0x206a09bc82d001a) (w 0x2cc065805513a2 0x4bc05a81db072e 0x2afc19082c3087e 0xbdc3928645065a)) (q (w 0x1fc41248665105e 0x34400882d00f6 0x209a02ac05d04c6 0xe941ed83bf117e) (w 0x14fc1d381a30146 0x4dc02a85910b06 0x20bc03d87f10492 0x20ac400811f04c6))) (q (q (w 0x6f4416800d00ba 0x1fc4436832280ab 0x174131880100f6 0x14c41fd40a3801a) (w 0x16cc29f823b0a56 0xcb41a2827307aa 0x28ec0c984e90c8a 0x15405181bd05ee)) (q (w 0x45441586650266 0x1c94052880f023e 0x3c4131807b0fe2 0x20b417b805d105e) (w 0x232006c00d1002 0xb1a02ac3430482 0xde2011c0210046 0x3203dc18906ba)))) (q (q (q (w 0x2bbc402408d8c52 0x402e40a38f8a 0x3e0078814814b 0x195c16a82930375) (w 0x2632059c1450cb2 0xbdc161409d813a 0x4ce08586ee822b 0x4de2c481210b0d)) (q (w 0x516076830b05b1 0x320a6c2df05ad 0x234633414f89ce 0x3b42648bb90362) (w 0x23651b82e103de 0x32c04a84b50ffd 0x55605787ea82a7 0x41c0a9814d05c1))) (q (q (w 0xb8417b82fd0f5e 0x5ac0ad414d946e 0x2b3446885c10b7e 0x1ffc04a89c510e2) (w 0xb84046814482a7 0xbf40a987af011b 0x5343fe8807146e 0x138c006416d85ee)) (q (w 0x12ec4f484eb02e7 0xffc02086b90226 0x13a40b683bf06c6 0xb7c4688971030a) (w 0x3b42498547146e 0x5343fe880702a6 0xb8417b82fd0f5e 0x5b626f800c8227))))) (q (q (q (q (w 0x3b408984fb1361 0x1ebc170880702a6 0xbdc0a687fd05fa 0x291c4a9861e8227) (w 0x137c43784f5055e 0x201400685a303d6 0x2de463389490a02 0x13241b183bf0226)) (q (w 0xbf43d780ed146e 0x13ec17b809505c2 0x1520a9c14d0a8e 0x3410c886f04ca) (w 0x20142d18b390c52 0x2de463381550c4e 0x15608982f7146e 0x1542418a3d07dd))) (q (q (w 0x1ebc51b82e106c6 0xbdc0a6854705fa 0x53447b87fc80ab 0x28da089c15305ee) (w 0xbdc17e87af011a 0xbdc02a81130ffe 0x1544e5880280ab 0x28dc17082df05ee)) (q (w 0x4316805c80ab 0x17607287d28003 0x205a046cc1b1085 0x10cc41d40e592d6) (w 0x1d603a88228227 0x20fa01fcc49007d 0x924090414d85e2 0x2fe2f080be8243)))) (q (q (q (w 0x832012c02504cd 0x8409741538ada 0x4be0b1887e8043 0x12a20aac3090785) (w 0x16f411140ef81de 0x5de452820a82c7 0x320bdc4310019 0x144c006418b8872)) (q (w 0x67e21b800c831b 0x320d2c5170019 0x4ec00641b189ea 0x4d609a800c8277) (w 0x320d9c4db0019 0x4f400641b789ee 0x6ee270800c827b 0x52006c4e50019))) (q (q (w 0x134c27c401589a6 0x20e0418146837f 0x58a09bc2f9026d 0xaf42a141478a0e) (w 0x172445341638956 0x76e32e820483b3 0x13543168441084d 0x1b6434d80df0152)) (q (w 0x119402286cf0daa 0x7ae56a88068153 0x3820f7c0011075 0x412070c18f0312) (w 0x634004418f8cc6 0x17840844205834a 0xd040c78b030c8a 0x198c4b141098cc6)))))))) (q (q (q (q (q (q (q (w 0xbd41088974831f 0x4ec192420b8186 0x7ec18982d4841b 0x7540b0420f8b62) (w 0x1b20b0c6630566 0x278460c42118362 0xc8c16a81c9071a 0x20ec0f78bd28393)) (q (w 0x85624a85328427 0x866224844f0ded 0x6ea108c1b70421 0x115411a4223840a) (w 0x1ef2114c14f0376 0x18b441d423385ca 0x5f60be82dc846b 0x17211bcabf0649))) (q (q (w 0xb2c25a405d85f6 0x8ee25780cb05ce 0x27a4123c95502e5 0xa9c33a84150232) (w 0x80c035845b0092 0x12bc24f84a10012 0xa0462f805505be 0x926245879f0476)) (q (w 0x13a40c2876702e5 0x23428386f70a72 0x92e16f8955014a 0x8ec1408c5f0092) (w 0x92423c848b0f3e 0x141c08b88d084a7 0x2940b9808d13d2 0x394251845b12aa)))) (q (q (q (w 0x92423c8253099a 0x317c16f84af0476 0x45e3cf848b0016 0x12bc12580fb048d) (w 0x255400640fb98be 0x116c02480fb02fe 0x45c045849f0942 0xa0462f848b0f3e)) (q (w 0x13c1ef815a8117 0x229428784b502d6 0x141c2498acd11a2 0x4d400640fb9602) (w 0x24e04987e0822f 0x26bc0c289e501c9 0x12cc29a80b50196 0xb7c25384a9096a))) (q (q (w 0x13ac3f38c5f0502 0x281426580750596 0xa320adc28105be 0x3040ad41738c5a) (w 0x13ec4c640c1814a 0x29417084eb0a6a 0x1f9c62f80c1030a 0x3dc2f081528183)) (q (w 0x79c2b782b30526 0x6ac52c88e082a7 0x79c02482b30456 0x1f9c62f82df0ade) (w 0x10620adc2e10502 0x27a400688ef0f3e 0x25a08ec4cb023a 0x12d432881710506))))) (q (q (q (q (w 0xefc08e80750596 0x22fc45e81b714e6 0x1f8415285bd0576 0xbf4389836d05be) (w 0x2c04681430092 0x317c170828102b6 0x279208ec0c10fce 0x106c06583a718fa)) (q (w 0x22c4e883bf02e3 0x15b4044807500a2 0xa0402482df023a 0x56c62f80c1011a) (w 0x5c44e8411d8fce 0x15b402482df0116 0x2240ad808d00ea 0x3043f38c5f0502))) (q (q (w 0x22c1df80508117 0x1f9c62f82810112 0x1b422c841e8117 0x2415681fd07ba) (w 0x3ac02488d901ee 0xa3207bc4cb05fe 0x102c17f41718c4e 0xb8416f84cb0357)) (q (w 0x1f9c62f82810092 0x9fc328411d823a 0x18ac45e8b6103cf 0x47403a82cb096a) (w 0xdb404587e10b7a 0x2c060808d05c2 0x12d2045c7e702b6 0x16f445e862b03ce)))) (q (q (q (w 0x14e4146848d0126 0x234140836d0c4e 0x6140ad800b0182 0x1d4170808b032e) (w 0x1d63f38c5f0596 0x132c24588c70981 0x152c1df841918be 0x1f842de8163074e)) (q (w 0x61403a80890996 0x23414080490116 0x56c0058c5f0182 0x5ec0b6400b8fce) (w 0x39453280a480eb 0x1c4c032408b8016 0x394045808d0c4e 0x67c2c3400b8016))) (q (q (w 0x24e1a483988117 0x30607584cb05fd 0x594063818b0019 0x2a063c135040e) (w 0x6dc06340e585ce 0x1fe442b80290332 0x189c31586291076 0x3ae04680e505c2)) (q (w 0x27b208ec6310ff1 0x3ac32f88570052 0x2940b982df05c2 0x317c119402981d6) (w 0x198c049400b8016 0x2a049c2b3116a 0x54c03840298052 0x161c0bd806c81d7)))))) (q (q (q (q (q (w 0x22e2f5808a82a7 0x5ec004833d0669 0xbe42c3819f0316 0x39408e415b8e66) (w 0xd044f64163814a 0xb7c32f816313be 0x58e014800b05c2 0x13c419d80c90d85)) (q (w 0x278c29d416589e6 0x124c2de83b1052e 0x67c2ff81368333 0x13ac102816d0376) (w 0x20ec41189f10332 0xd044ad89910782 0xb7c41a862b0ff2 0x205c41f802905c2))) (q (q (w 0x6660b1808d01ca 0x1ccc2f5820d0011 0x30fc0adc34102b6 0xa34042864e83cf) (w 0x234072883f102e 0xa417081e702c6 0x3940cc8163011a 0x30cc0d98326810b)) (q (w 0x18a404241998482 0x1912042c163011a 0x1ce170802900e6 0x6b42c683c7044d) (w 0xb7c2b6807302c7 0x1e7c32283410092 0xa040058029010a 0x8c411341b385c2)))) (q (q (q (w 0x16344a0811b11e6 0x1ac0348049035a 0x210a0fec6450682 0xd0434740018002) (w 0x6cc0fe828d0c8a 0x1e7c072806b05be 0xb84140800b0052 0x318403941b3810a)) (q (w 0x125c0d981970012 0x2c01480850f3e 0x18c40bd407385c2 0x19141a087f903ae) (w 0x1cc23080e505c2 0x58c0eb40738052 0xa402482df0ada 0x28120d9c2810016))) (q (q (w 0x89c11084110702 0x16344a0811b11e6 0x114c0d981d7035a 0x21402482df00e6) (w 0x1ac03482810016 0xb8401486450682 0x6b6314808c80e7 0x474170802913be)) (q (w 0x1cc0d8806901ca 0x23431481b080e7 0x6ce17080730cbe 0xb84039865f0359) (w 0x27745e0813c835b 0x30a41df883b064a 0x3dc41184b30c4e 0xb7c33a83830712))))) (q (q (q (q (w 0xa0400580850092 0x234072806b00d2 0x6b417080730cbe 0x132c02481aa81ef) (w 0x23e08d808e8357 0xe240478b59187d 0x1a603480490356 0xe240478b591851)) (q (w 0x197c072828105be 0x5ec22f408f85c2 0x6ae32f86271076 0xbfc6148b3901c5) (w 0x189c047883b1312 0x1a41db84530822 0xb7c07b86290356 0xa0404280490052))) (q (q (w 0x1cc32f808d0016 0x1a607281b305c2 0x14040b6817b02e1 0x197c046806909f6) (w 0x1a60d982e100e6 0x1ac0ad817b02c5 0x12416f81710c52 0x15b4039865f011a)) (q (w 0xa0403482e10052 0x30a2034c00b010a 0xa407281710332 0x1a40db806d0c8e) (w 0x6fa035c62905c2 0x22ac052865f13da 0x1cc035808c80e7 0x1a4170800b05be)))) (q (q (q (w 0x1ce0b8808c80d7 0x22ac03586450cbe 0x38e170802900d2 0x30a4063846f00d9) (w 0x38c31481e7011e 0x1ac322865f011a 0xb8416f80691156 0x21402480e50052)) (q (w 0x302005c00b0502 0x62c2c34029832e 0x394037807280d3 0x5ca035c2e10016) (w 0x394170800b00de 0x2c052806a8017 0x1a450f813c80d7 0x67c0b64069826a))) (q (q (w 0x2161aa80a680e7 0x23640583010fa9 0x23e2b8811b0449 0x2092053c62900c1) (w 0x2c4a060c4fd0a02 0x18a401940c78c52 0x38e08a8be28067 0xca2072c30b1395)) (q (w 0x34034c0690276 0x10bc2c340f782f6 0xbcc04d82d4822b 0x2e05282df0016) (w 0x40204dc0890f9d 0x1fca05bc0b7019a 0x225c00740cd8296 0x4cc2e841018a82))))))) (q (q (q (q (q (q (w 0x37606e89f70237 0x6ea099c85702a5 0x17ac09ec0090276 0x93c307414b8bda) (w 0x9aa0a9c10d03fe 0x24043df416393ee 0x4341aa80de82e3 0x2b0c41041738d2a)) (q (w 0x66631381f68317 0x2820d5c44d172d 0x5d6095810d02ea 0x6b623284670965) (w 0x6ce1bd825906f1 0x2620dfc4ef159d 0x6d416341e78bf2 0x8e20dac0c3144e))) (q (q (w 0x141c0e341f7823e 0x2fd451d8ad1134a 0x3e40e041c79816 0xaec31380630fc6) (w 0x2a945fa8a3b15a2 0x706030806b17c6 0x71e1f58545038d 0x39445281ed01a1)) (q (w 0x66410081c707e6 0x2f8c068c0610382 0x4e20e3c5910383 0xd9406d81c3037a) (w 0x141c011807f00b6 0x1a5405e80de80b7 0x189c41c824f01c6 0x274456881b500b6)))) (q (q (q (w 0x151c068818b00f6 0x1545f180610046 0x19940e38645065a 0x2641fb84b280b7) (w 0x141c1d983af035a 0x129c37b88a515a2 0x151c0e0818b0356 0x6c4036825100c2)) (q (w 0x29c02d84e9036e 0x204c04487b880b7 0x1514313806503da 0x6640308c210402) (w 0x16c2c8807b80c2 0x70c04d800e814f 0x82c3dc82c100ca 0x7ac0118bf50b26))) (q (q (w 0x18402a8645065a 0x16c33280a700f6 0x3c02b809a8047 0x1ee4078806501de) (w 0x164c2ce872d0416 0x8c27481eb17ea 0xc54030805500f6 0x51a011c1d700b6)) (q (w 0x20c4283805b95f6 0x2fd44528627103e 0x129a03dc0610046 0x7fc11f837b0a5a) (w 0x26e59688c30a1a 0xd6c32681571271 0x984367809b06ba 0x152c5398a7b024e))))) (q (q (q (q (w 0x12bc31388310576 0x30dc4528bf500f6 0x2f8c02a80610046 0x8c5f280608047) (w 0x1ee23880dc8047 0x26e3f2814d0966 0xa6c05086cf0661 0x1f442bb830107e6)) (q (w 0x159c2ae81cf03e6 0x12cc2398afb077e 0x16cc39885471476 0x7cc10487d0814f) (w 0x159c12f825b039e 0x2bec02a83bf0472 0x26c05382190966 0x15e403082b91042))) (q (q (w 0x16cc39880230a8e 0x5344e78c248137 0x143457d8238814f 0x23c4247811b1566) (w 0xefc40a89a308d2 0x73c1428567154e 0x1844e7814d014e 0x1cc401185470af2)) (q (w 0xb8c00440a78b66 0x13245f480f501e6 0x2a543dd89c3040a 0x22e41f081fb03f2) (w 0x19440a40d1954e 0x26c05380d101bb 0x8c2bc80610b66 0x8e45eb409b8e62)))) (q (q (q (w 0xb7451d811f03e6 0x273c25a8afb0196 0x15e415c88210ca2 0x2052053c0610e62) (w 0x32c03284fb1552 0x1cc44e782770ca2 0x8140a4800881c7 0x3442f685eb0c52)) (q (w 0x29c07180dd07c2 0x8c2bc80610136 0x38429c409b8e62 0x3462ce8605014f) (w 0x150437680e111a9 0x192c2e285c31476 0x34206ec8a50c92 0x170c32480dd0b3e))) (q (q (w 0x154068c8a50b8a 0x24e206ec09b00c2 0x21ca071c50b091a 0x1434078864d03fe) (w 0x54a079ca73114a 0x194457d835d06b6 0x38c53988a501e6 0x26c071c06100aa)) (q (w 0x4d4192409b81ba 0xea4099834501bb 0x18ac3f5862901e7 0x26c01180610b66) (w 0xe40e280968237 0x264c4b080f915a2 0x29cc38d80950ffe 0x161455f832281f3)))))) (q (q (q (q (q (w 0x4ec0a5814f0362 0x17b42f58009040a 0x1fac02a80f901e6 0x1f6408d86290c56) (w 0x26c403802300c2 0x70c48587c481f3 0x274431580390196 0x1f1208dc71b0ffe)) (q (w 0xe43fe81c3175a 0x15408d862b00ca 0x18404d871b01f2 0x29a04dc0230af2) (w 0x2bec51d8a6300fa 0x29e15c882111ee 0x18a431580f30fed 0x34403085b30046))) (q (q (w 0x29a068c06100aa 0xae441085cf16c2 0x1b3c11f853e814f 0x3c453180a10472) (w 0x152c2858a3b00ca 0x1acc4bd81e481e3 0xd6453180b90472 0x173c32880371476)) (q (w 0x29c25780f115f6 0x38c45288330a9a 0x15e404d805501a2 0x318a01bc0610046) (w 0x6f40ba819304f6 0x1434315803915a2 0x29e15d88bd0a16 0x794308836702ad)))) (q (q (q (w 0x70c35786bf0542 0xa0c5688261037a 0x29c31586510072 0x200c02a88bd0576) (w 0xdc38d8807150a 0x45a01bc09b00c2 0xd1409a8645129a 0x1fe41d48133036e)) (q (w 0x1b204dc6290c56 0x6c455f80d193f6 0x6c400640e3836e 0xc941958abf0b0a) (w 0x17b42f580090276 0x18ac3fc86290136 0xdc011866500c2 0x208c144805a801b))) (q (q (w 0x20fc40488a500c2 0x16e01b800d106a 0x8a03ac1b100e9 0x31e204dcabf01a2) (w 0x16a40bd8075031a 0x45c2c0864481a3 0x34455f809b036e 0x34011866501e6)) (q (w 0x18a402d80371852 0x16640f3400d80c2 0xfa426884c08047 0x3d40738009155a) (w 0xae0158087041e 0xde04380cb04a9 0xdc05d8a950f05 0xc5c04340378056))))) (q (q (q (q (w 0xb3c03280cb1026 0x22943138c870fc6 0x3402a862b006e 0x6ca01bc3bb09f6) (w 0x20c202dc0e10d82 0x1924313872d01e2 0x180c01b80550a0e 0x194201bcbe3001a)) (q (w 0x321c3f184b300f6 0x180c313881f0226 0x1f3a030c547001a 0x73c409897b1666) (w 0x47c59d80650472 0x1f8c32885b31476 0x189c3968113190e 0x184006860315f6))) (q (q (w 0x25ec48587ce80c3 0x32c51d811f0472 0x180c45286270e7a 0x1ee01b8afb001a) (w 0x7ec16e84bf1489 0xac0d2820501ce 0x18ac03d86270fea 0x2f8c01b8061001a)) (q (w 0xbbc05c805a8057 0x19445bf83650b9a 0x321c3f188311476 0x189c57d872d0226) (w 0x2f1406c801680b7 0x228451d811f0472 0x1cb457d881f0e7a 0x180c31388310b9e)))) (q (q (q (w 0x5e01b802b001a 0xef40f681070f71 0x47c409823912f6 0x1cb400b8a3b00ca) (w 0x34301805b0c4e 0x308401b802b15f6 0x13ac5328214802f 0x5e31480168057)) (q (w 0xdec0ee852d0325 0x43404289f31616 0x2b4408f80990142 0x1ce4412810f0a0a) (w 0x202c3f482ed1476 0x14ac61e4037802e 0x16e1d989571202 0x20640f683170f7d))) (q (q (w 0x62030c73900b6 0x150c1608019894a 0x18416981c30186 0x16405686e10cf2) (w 0xbb401b8ad1023e 0x1ce400686030fd2 0xde00b8a3b1016 0xb0437086790031)) (q (w 0x16405680c30a86 0x28ec56882d30386 0x2343ea87450033 0x34301803706de) (w 0x5c41e880b0e72 0x1b840c18122806f 0x2284085812b01c2 0x1cbc00340618a12))))))))) (q (q (q (q (q (q (q (q (w 0x153456284b103be 0x18409485cb039a 0x17e42cc80ad0a12 0x1e56880230d3a) (w 0x249c08685c916f9 0x41c3f489170546 0x7b43df8007104a 0x19dc3ea805b1032)) (q (w 0x2e405080190d82 0x15456885f90046 0xdc41b85990c5e 0x202c39c800d0c06) (w 0x2c2a003c017107a 0x4ac0b982bf0ba6 0x941e584ab0a86 0x47c05080990006))) (q (q (w 0xe41280db0e72 0x129402280790061 0x742a188970a82 0x25840018005037a) (w 0x1f541b787e9021e 0x12d42a386030032 0x47c04c86cd0966 0x28ec57d8739104a)) (q (w 0x1544058007001a 0x68c4804003802e 0x160c880b712ea 0x100415f853110b1) (w 0x1b944ab8897126e 0x1efc02180891032 0x1f541b787e9000a 0x2e436086030032)))) (q (q (q (w 0x1ce408f80a10cee 0x2bec00680031476 0x5c02a880b000e 0xc2c3b584168007) (w 0x37c024854d0ade 0x1efc2e587d50fd2 0x644070801902ee 0x206403e85390312)) (q (w 0x209425a88f71142 0x1a542cc85f90c06 0x1639c8afb0046 0x76061893703d9) (w 0x124010821b0839 0xefc1e6856f0996 0x7642a586711032 0xa8c493812b0b92))) (q (q (w 0x8e3ea8603122e 0x73c478857b04e1 0x1fa408381451032 0x1f5400e87bf0046) (w 0x28436080050032 0x20dc2cc85f90172 0x1c57d80550006 0x202c39c800d0c06)) (q (w 0x20f43168017107a 0x8da001cbd5002e 0x8e429f400580d2 0xcbc51d80ef07aa) (w 0x6ec0db806c800f 0x6c407b401780ea 0x168c03482370033 0x340018035003b))))) (q (q (q (q (w 0x47c53d80068047 0x8c39c87fb00aa 0xc00e85790c06 0x3400e8295001a) (w 0x168c00240078006 0x168c00c8003001a 0x210c61f800d0006 0x1e3148005800e)) (q (w 0x150200cc137046d 0x180c18c81f103ee 0x6fc40587390af2 0x1c27584a71132) (w 0x2544002800d0006 0xfd40544003800a 0x2d244aa80ff1522 0x129c25484fd0aaa))) (q (q (w 0x1e0b5800589d6 0x200c40e80ab0009 0x8e4ff8202801b 0xc60e2833700fd) (w 0x255405681ad16cd 0x68c25982c1066e 0x13f406283b5075e 0x255c25484a7150e)) (q (w 0x13ac3968805103e 0xc05280378c5a 0x1f3a021c54700aa 0x22407783b500ae) (w 0xdac06280c3094e 0x20e44ab84a91026 0x18b427581db0e5a 0xc05280430c62)))) (q (q (q (w 0x90c01d404380aa 0xdc40287e3103e 0x16e02a88a50c5a 0xc641d780d704ad) (w 0x129c41c80ab0062 0x20143f18831150e 0x6fc31684eb03b6 0xc052805b114a)) (q (w 0x7740d440438086 0x162406b822d021a 0x16e2bc85910b42 0x208401581ad0a65) (w 0x142015c4eb0572 0x35c2a0804500b6 0x1b3418c84eb0056 0x11602d85408057))) (q (q (w 0x1f6c02b80890f81 0xac02287e50c7e 0x16401086df0dd2 0x68c08f80990142) (w 0xc6403280ef075e 0x6fc2a388a50af2 0x2a1c44c8b110c62 0x312405584eb094e)) (q (w 0xe2015c0a50bd2 0x2a1c253802b0346 0x2940df863109d6 0x4fa015c055114a) (w 0x1b4c3f0835503ba 0x15042d080d704ae 0x64c0f886e9075e 0x2ac02c8a87094e)))))) (q (q (q (q (q (w 0x6fc08f84eb1132 0x2bc01e40458632 0x129c13e81f100a3 0xc6402284eb1132) (w 0x294452802b037e 0xc021857900aa 0x50400288208057 0x151c16480a50156)) (q (w 0x207c54a87b88087 0x7c400289870202 0x2c4444c80ab094e 0x151c164804309d6) (w 0x3941eb4045814a 0x11427588070146 0x4441d54045814a 0x129c06b8125075e))) (q (q (w 0x18c427588990156 0x264064869d0dae 0x229432380430576 0x15e405281bf0632) (w 0x14d40038b488087 0x1ff454a80950ffe 0x10c27583d714ca 0x151c16480a5008a)) (q (w 0x31240ed8036800f 0x151c02a80a5000e 0x32003c0030056 0x15c12b87cd073e) (w 0x3bc2a0823901ae 0xebc487862d023e 0x299454384a70346 0xb242758b110156)))) (q (q (q (w 0x29418c81bf114a 0x154003802b0006 0x9f40d18050800f 0x13ac51d8a87094e) (w 0x29445281bf000e 0x1f4a003c0550006 0x73c0e9855f0ada 0x17a42c4822d0352)) (q (w 0x942a085910426 0x360d187e70062 0xa7c0d386770d55 0x68c00680e50fa6) (w 0x2a1c25387bd102e 0x6fc18c8b1114ca 0x2942758809114a 0x312411a400d907e))) (q (q (w 0xaa018c0a50057 0x3400180a5000e 0x151c0058003000e 0x2e00180071012) (w 0x68c35a81e101a9 0x129c197824f004a 0x3bc13e82bb150e 0x2b3c06788a50c5a)) (q (w 0x20d427587e700d6 0x4841e88586801b 0x1fe419283230102 0x84c160832d065e) (w 0x129c13e81a30b22 0x202427581bf150e 0xae00180a5000e 0x288c1e881150031))))) (q (q (q (q (w 0x18c43fc82d701d2 0x942c882130342 0x6fc54384a704fa 0x20fc00684eb0576) (w 0x1ef416f80a50016 0xc404802b05ea 0x1c0018031000e 0xc9409688568007)) (q (w 0x1e00183410c8a 0x22005c8f11025 0x7540038117033e 0x38c001863510ae) (w 0x5c0cf8022800f 0xd040338135022e 0xe1c047400d8006 0x2b4c5ac81cb0516))) (q (q (w 0x15c4001834113ba 0x38c003864502b6 0x30c2003c0030682 0x5e0b681bb06c6) (w 0x18ac3fb81270fd9 0x18a40268007114a 0xd8c117814e800f 0x2a00cc4c10986)) (q (w 0x5443dc400b8c4e 0x3c5fa862712e2 0x6ec1178086801f 0x2294005800f09f6) (w 0x9627480908047 0x258407d40238046 0x302c1f580110a0e 0x13ec00740119122)))) (q (q (q (w 0x8c01280170016 0x2294268836d0022 0x1e0018629000e 0x4ca005c0730279) (w 0x27fc1c2800d0752 0x38c4f8800b040a 0xc1a086290017 0x23ec12e8164801b)) (q (w 0x18ac3d680d30072 0x1ac452800306da 0x5940c3400f801a 0x2d544ba8ab104ba) (w 0x189c3f187b906ca 0x2294035800306da 0xdac081401197ea 0xc4402086270f72))) (q (q (w 0x21c065822f029e 0x5e035856d07c2 0xc1b680a71061 0x189c32480170047) (w 0x13ec0038629114a 0x1ac00783150022 0x442838bf5154a 0x3c600800f062a)) (q (w 0x17c0b288fa800f 0x3e001836d14c6 0xdb4007802f0f51 0x28944528003062a) (w 0x10d43e0400f800e 0x3e003800f0f56 0x1c5c008c8810071 0x2894001836d03a2))))))) (q (q (q (q (q (q (w 0x2a003c007001e 0x1942005c0030682 0x3e067817506ce 0x1dc03c850b012d) (w 0xc4410b816c802f 0x962b6890d03d2 0x30dc4188023001d 0x10a41ce83bf004a)) (q (w 0x2b4404c86d70006 0xb0c1ea8021002e 0x1240c984e902ca 0xe440981bd038a) (w 0x189c51d806515a2 0x18a418680fd06da 0xbac18a8003114a 0x1e006800700d6))) (q (q (w 0xdb43138be70071 0x1ac007c8a50006 0x1e0068007062a 0xd4003800d17e9) (w 0x23ec15d8164800f 0x343158bf30f5a 0x5e001836d114a 0xaa423788f90499)) (q (w 0xd0445989d916b2 0x75c010c003060e 0x3a011c017000e 0x5c011805d03a2) (w 0x8e2658846802f 0x19440b4828306d1 0x1b1c0118c690fde 0x49c45e87ed04c2)))) (q (q (q (w 0x9e43f983bf0b7a 0x9638b82c91396 0x1c5c012805d0021 0x34001830906da) (w 0x7a008c007002e 0x3b4011802907f2 0x463158010803f 0x22f406581cf1769)) (q (w 0x2d4c31388310e7a 0x4400b80070006 0x1e0018007004e 0x44003805d001d) (w 0x2d6400140078c56 0x18ac00687f68023 0x1e0038bf5000e 0x2cd200bc1d1005d))) (q (q (w 0x1ce402380c302a2 0x1efc420806b0047 0x18c401c4025800e 0x13ac05e84a70346) (w 0xc1b681bf1132 0x1c0358739004f 0xd8427d80968053 0x32c42d89b30376)) (q (w 0x3f41b6811903ea 0x14ea015c049061a 0x13a44d98535032a 0x46401581850196) (w 0x28412280b5140a 0x11c53180cf0b3a 0x1ce42658089106e 0x1fec53e830d1082))))) (q (q (q (q (w 0x94411e402b8092 0x80414b89f30cea 0x18c0b1860e8063 0x27940658afe806f) (w 0x270405a8197021a 0x22c02782450012 0xdc2c8859f049e 0x20dc2b681e90062)) (q (w 0x2094087816f1476 0x19440c80490056 0xc3400587fb14fa 0x1ac39c800306da) (w 0x3f42bc88410fd2 0x9600380250052 0xdb401280170fa9 0x1c03587390006))) (q (q (w 0x20f42c98046802f 0x1c4208017004b 0xbf40118840802f 0x9b2011c0070f7e) (w 0x7c41280c10576 0x29940df84eb1032 0xa607e873906da 0xae2bc873900c9)) (q (w 0x9b41d7850904ad 0x28ec5688a87094e 0x1ca018c8a10576 0x23d4004819f0a4a) (w 0x164401884e9112a 0x272c4128837008e 0xa40158819003e 0xc2407e873906da)))) (q (q (q (w 0x210400180170046 0x1740174017800e 0xdb400b87d503a2 0x9400387390006) (w 0x292003c0071082 0x1c03588a5004e 0x197c18380b2802f 0x8e00380170006)) (q (w 0xb2405280050e81 0x240b38b210a8e 0x197c32b84871652 0xc04e8017131a) (w 0x22cc10e80070046 0x2ca4590800902fe 0x263432f8657090e 0x1eda002c003000e))) (q (q (w 0x18c406640259622 0x15cc2a583bf0026 0x55401284cf0096 0x2941d087870302) (w 0x197c32b84870b66 0xc0038017131a 0x75a009c023000a 0x5c00280130162)) (q (w 0x1600380030cbe 0x210c314800b187d 0x346144007800a 0x210c0038be4801b) (w 0xe840f74013800a 0x1400180130cbe 0x175c2d18104802f 0x23b2011c0030cc6)))))) (q (q (q (q (q (w 0x9618380bb009a 0x9e00183410721 0xf9c043822f0451 0x15ac2d8831b040a) (w 0x27426880c70046 0xacc2b580250046 0x4240eb40258006 0x5c01180250126)) (q (w 0x29e404340238006 0x87c0dc402591ca 0x22ac01280e70c46 0x8c04483e10936) (w 0x15ac00182b30cc6 0x1b940b84023802e 0xc1a081c8804b 0x318447f82aa8053))) (q (q (w 0xae2d180030bba 0x3d41b1832913a9 0x81426184c10032 0x8c00b86290056) (w 0x7540eb402f89a2 0x5c3318019040a 0x216a00cc0230006 0xd8c0b6814f036e)) (q (w 0x57410284c30982 0xc33183070042 0x5c01786290032 0x76c01284d10046) (w 0x29e44734019802e 0x1c458c832911ca 0x198c24d88ab0b46 0x8600182b30ade)))) (q (q (q (w 0x1c432283a302bd 0x15bc331849b1156 0x88a012c0030566 0x75c001813503aa) (w 0xc33186290422 0x8401288b50b5e 0x5c0ed80230032 0xb0c3178164805f)) (q (w 0xbf4061827d0bf2 0x20f442187390f7e 0x164445a8143005e 0xdb400c8021004a) (w 0x8c00b81db0006 0x1d445588e08033 0xc186802b040a 0x6431480238042))) (q (q (w 0x299440c4025802e 0x76c0108023004a 0x3aa010c019002e 0x194409401f803e) (w 0x7c01088a50c4e 0x5c33180190126 0x63c0eb40238006 0x1b9400184a709d2)) (q (w 0x24c010801f0046 0x76c00186630032 0x140064017802e 0x60408e400d8c8e) (w 0x3442180a50033 0x3600280170006 0x20ec000800517ca 0x2da2000c005001a))))) (q (q (q (q (w 0x2752006c003060e 0x198c310807111fe 0x7e2d180030566 0x7c19481790725) (w 0xc18382b30cc6 0x400681d70002 0x18a40058034801b 0x151c2838c12803f)) (q (w 0x58406e88b48043 0x2a92011c0030682 0x75c011856f0042 0x151c00b86470002) (w 0x39a010c629003e 0xefc3dc855d1352 0x141c3f184b312c2 0xacc5ee856b0c4e))) (q (q (w 0x7c01081d70682 0x8e0018001001a 0xd040138a010011 0x2fc02940098006) (w 0x207400480258bc2 0x5c0eb81d50046 0x7c00182b30cc6 0xb3200fc0010042)) (q (w 0x1fec01d81e306be 0x210c01f800b079e 0x2e05280010e72 0x20da010c9170075) (w 0x7540048021004a 0x1ac005883d03ae 0x29442187390fd2 0xc00082b30cc6)))) (q (q (q (w 0x2062004c00d003e 0x30453a88f701d6 0xfc2d1883709d6 0xc33180171892) (w 0x7c0048b130017 0x75a010c00d0002 0x2c00180210106 0x400f800d0012)) (q (w 0x2e04183b88013 0x400b8009104a 0x1ef2000c01f0006 0x2943c381551622) (w 0x263432f8657090e 0x1400982130006 0xe4415882108013 0xc2445a819b031e))) (q (q (w 0x22cc01481350276 0x3600186630682 0x4e00e81d10035 0x5e0048c490002) (w 0x4c4194802d02f9 0x2774090815913aa 0xd044598011031e 0x31242d180170066)) (q (w 0x5e00180090002 0xac4126401b83ae 0xb740ce8391035e 0xa4184809f13b2) (w 0x6c1a088b30022 0xc0048663002e 0x16443148b30803b 0x1c0c00a812f031e)))))))) (q (q (q (w 0xe44158824d13c2 0x2d4c00689d9033a 0x6c1a088b30022 0x400e81db002e) (w 0x2600180090cc6 0xc54006c03d0a81 0x13ac2538033076a 0x18a439c87d50386)) (q (w 0x24035800106da 0x14001800b0006 0x1ac000800e8017 0x2400580a503a2) (w 0x1664006400f8002 0x1f5441e81c30c5e 0xc1b6800f0e72 0x294004806b0002))) (q (q (w 0x2c05280130016 0x2f54000c0050002 0x140378006800b 0x8d2002c0010006) (w 0x62003c0a50002 0x29432f80070742 0x8003000a 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h26 h42 h44 h48 h50 h52 h58 h59 h61 h64 h95 h114 h122 h123 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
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
  have good : Claims4 f s2167789 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4093,(R u1 Z15 1),(R u1 Z15 1)⟩,Z951,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2858⟩,⟨(R u71 Z303 71),(R u7 Z1122 7),(R u71 Z2000 71),Z3375⟩,⟨(R (R Z550 u44 44) u140 140),Z1393,(R u48 Z2385 48),Z3896⟩,⟨(R u71 Z730 71),Z1627,Z2729,Z3987⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4128,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z998,Z1851,Z2909⟩,⟨(R u71 (R u70 Z345 70) 71),Z1184,(R Z2062 u112 112),Z3445⟩,⟨Z586,Z1462,(R Z2429 u112 112),Z3919⟩,⟨Z792,(R u65 Z1673 65),(R Z2777 u62 62),(R Z4009 u124 124)⟩⟩,⟨⟨⟨Z141,Z4164,Z141,Z141⟩,Z1039,(R u6 Z1909 6),(R u126 (R u122 Z3202 122) 126)⟩,⟨(R u42 Z434 42),(R (R (R u26 (R Z1291 u25 25) 26) u58 58) u154 154),(R (R Z2217 u105 105) u123 123),Z3550⟩,⟨(R Z628 u69 69),(R u126 Z1511 126),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3942⟩,⟨(R u50 Z858 50),Z1748,Z2813,Z4033⟩⟩,⟨⟨(R u70 Z274 70),(R u6 Z1077 6),Z1952,Z3299⟩,⟨Z496,(R u26 Z1376 26),(R (R Z2325 u105 105) u125 125),Z3696⟩,⟨(R u70 Z676 70),Z1546,(R Z2643 u113 113),Z3967⟩,⟨Z913,Z1780,Z2838,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4099 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z973 u52 52) u148 148),Z1831,Z2869⟩,⟨(R u71 Z311 71),(R u71 Z1139 71),Z2005,Z3382⟩,⟨Z560,Z1407,(R u48 Z2389 48),Z3901⟩,⟨(R u48 Z749 48),Z1633,(R (R Z2748 u113 113) u125 125),Z3991⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4135,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1002,(R Z1876 u5 5),(R u61 (R u57 Z3117 57) 61)⟩,⟨(R u1 Z379 1),Z1196,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z3471⟩,⟨(R Z604 u5 5),(R (R Z1479 u89 89) u125 125),(R Z2433 u112 112),Z3927⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),(R u50 Z1696 50),(R u126 Z2787 126),Z4015⟩⟩,⟨⟨Z187,Z1048,(R u6 Z1921 6),(R u61 Z3225 61)⟩,⟨(R (R Z472 u90 90) u106 106),Z1322,(R (R Z2222 u105 105) u123 123),Z3610⟩,⟨(R u6 Z647 6),(R u126 Z1523 126),Z2613,Z3946⟩,⟨(R (R Z895 u90 90) u114 114),Z1754,Z2818,Z4038⟩⟩,⟨⟨(R u70 Z278 70),(R u70 Z1093 70),(R u7 Z1968 7),Z3318⟩,⟨Z506,Z1380,Z2329,Z3817⟩,⟨(R u7 Z688 7),Z1555,Z2679,Z3971⟩,⟨Z925,Z1789,Z2843,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4107,(R u65 Z26 65),(R u65 Z26 65)⟩,Z981,Z1839,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z315,(R u71 Z1152 71),(R u48 Z2025 48),Z3388⟩,⟨Z569,(R (R Z1424 u90 90) u124 124),Z2401,Z3906⟩,⟨(R u48 Z758 48),(R Z1637 u95 95),Z2753,Z3997⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4153,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1022,Z1886,(R u61 (R u57 Z3124 57) 61)⟩,⟨(R u65 Z405 65),Z1204,Z2188,Z3501⟩,⟨Z612,Z1483,(R u48 Z2450 48),Z3931⟩,⟨(R (R Z840 u89 89) u113 113),(R u42 Z1704 42),(R Z2802 u114 114),Z4020⟩⟩,⟨⟨(R u6 Z256 6),Z1057,(R u70 Z1935 70),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z480,(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R (R Z2275 u106 106) u112 112) u124 124),Z3645⟩,⟨(R u6 Z653 6),Z1537,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3952⟩,⟨Z899,Z1763,Z2829,Z4044⟩⟩,⟨⟨(R u7 Z286 7),(R u70 Z1100 70),(R u7 Z1977 7),Z3322⟩,⟨Z513,Z1385,(R u48 (R u42 Z2340 42) 48),Z3854⟩,⟨(R u7 Z703 7),Z1590,(R (R Z2694 u114 114) u124 124),Z3977⟩,⟨Z931,Z1798,Z2847,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4112,(R u65 Z33 65),(R u65 Z33 65)⟩,Z990,Z1847,Z2896⟩,⟨(R u7 (R u6 Z319 6) 7),Z1172,Z2043,Z3427⟩,⟨Z577,(R u61 Z1437 61),Z2422,Z3912⟩,⟨Z777,(R u1 Z1644 1),(R u50 Z2759 50),Z4005⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4158,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,Z1895,(R u126 (R u122 Z3197 122) 126)⟩,⟨(R u42 Z425 42),Z1213,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3521⟩,⟨Z619,(R u26 Z1493 26),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3937⟩,⟨(R u26 Z850 26),(R (R Z1743 u106 106) u114 114),Z2809,Z4027⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u6 Z1071 6),(R u70 Z1944 70),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨Z487,(R (R Z1372 u89 89) u123 123),Z2306,Z3663⟩,⟨(R u70 Z668 70),Z1541,Z2630,Z3956⟩,⟨Z905,Z1774,Z2834,Z4064⟩⟩,⟨⟨(R u7 Z297 7),(R u7 Z1113 7),(R u71 Z1993 71),Z3353⟩,⟨Z522,(R u26 Z1389 26),(R (R Z2377 u106 106) u112 112),Z3868⟩,⟨(R u71 Z717 71),(R (R Z1610 u64 64) u160 160),Z2700,Z3981⟩,⟨Z939,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2854,(R Z4087 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4096,(R u1 Z16 1),(R u1 Z16 1)⟩,Z952,Z1828,Z2859⟩,⟨(R u71 Z308 71),(R u7 Z1127 7),(R u71 Z2002 71),Z3376⟩,⟨(R (R Z551 u44 44) u140 140),Z1394,(R u48 Z2386 48),Z3897⟩,⟨(R Z735 u95 95),Z1628,Z2736,Z3988⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4129 u124 124),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z999,Z1852,Z2910⟩,⟨Z368,Z1186,(R Z2063 u112 112),Z3446⟩,⟨Z592,(R (R (R Z1476 u89 89) u95 95) u125 125),(R Z2430 u112 112),Z3920⟩,⟨(R u1 Z795 1),(R u65 Z1679 65),(R u126 Z2781 126),(R Z4010 u124 124)⟩⟩,⟨⟨⟨Z162,(R Z4166 u124 124),Z162,Z162⟩,Z1041,(R u6 Z1912 6),(R u126 (R u122 Z3203 122) 126)⟩,⟨(R u42 (R u26 Z437 26) 42),(R (R (R u26 (R Z1292 u25 25) 26) u58 58) u154 154),(R (R Z2219 u105 105) u123 123),Z3602⟩,⟨Z633,(R u126 Z1516 126),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3943⟩,⟨(R u50 (R u26 Z860 26) 50),Z1749,Z2814,Z4034⟩⟩,⟨⟨(R u70 Z275 70),(R u70 Z1086 70),Z1958,(R u126 Z3305 126)⟩,⟨Z501,(R u26 Z1377 26),(R Z2326 u125 125),Z3756⟩,⟨(R u70 Z679 70),Z1547,(R (R Z2644 u113 113) u123 123),Z3968⟩,⟨Z916,Z1783,Z2839,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4101,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z975 u52 52) u148 148),Z1832,Z2875⟩,⟨(R u71 Z312 71),(R u71 Z1142 71),Z2011,Z3384⟩,⟨Z561,Z1409,(R u48 Z2390 48),Z3902⟩,⟨Z751,(R Z1634 u95 95),(R Z2750 u125 125),Z3992⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4136,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1003,Z1881,(R u61 (R u57 Z3118 57) 61)⟩,⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z1198,(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z3472⟩,⟨Z607,(R (R (R Z1480 u89 89) u95 95) u125 125),(R u48 Z2437 48),Z3928⟩,⟨(R u65 Z821 65),(R u42 Z1698 42),(R u126 Z2788 126),Z4017⟩⟩,⟨⟨Z188,(R Z1051 u69 69),(R u6 Z1923 6),(R u61 Z3226 61)⟩,⟨Z474,Z1339,Z2258,Z3613⟩,⟨(R u6 Z648 6),(R Z1528 u90 90),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3949⟩,⟨(R (R Z896 u90 90) u114 114),Z1757,Z2819,Z4039⟩⟩,⟨⟨(R u70 Z279 70),(R u70 Z1095 70),(R u7 Z1971 7),Z3319⟩,⟨Z507,Z1381,(R u48 (R u42 Z2330 42) 48),Z3823⟩,⟨(R u7 Z691 7),Z1558,Z2680,Z3972⟩,⟨Z926,Z1794,Z2844,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4108,(R u65 Z27 65),(R u65 Z27 65)⟩,Z984,Z1841,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u7 (R u6 Z316 6) 7),(R u71 Z1155 71),(R u48 Z2028 48),Z3390⟩,⟨Z574,(R (R Z1427 u90 90) u124 124),Z2419,Z3909⟩,⟨Z760,(R Z1638 u95 95),(R u50 Z2754 50),Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4154,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1025 u5 5),Z1889,(R (R u61 Z3129 61) u62 62)⟩,⟨(R (R Z417 u89 89) u105 105),Z1207,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3505⟩,⟨Z613,(R u26 Z1486 26),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3932⟩,⟨Z845,(R u50 (R u42 Z1707 42) 50),Z2806,Z4022⟩⟩,⟨⟨(R u6 Z257 6),(R u6 Z1060 6),(R u70 Z1938 70),Z3245⟩,⟨Z481,Z1356,Z2276,Z3647⟩,⟨(R u70 Z661 70),Z1538,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3953⟩,⟨Z900,Z1768,Z2830,(R Z4045 u124 124)⟩⟩,⟨⟨(R u7 Z287 7),(R u70 Z1103 70),(R u7 Z1978 7),Z3328⟩,⟨Z516,(R u26 Z1386 26),(R u48 (R u42 Z2342 42) 48),Z3865⟩,⟨(R u7 Z706 7),Z1595,(R (R Z2695 u114 114) u124 124),Z3978⟩,⟨Z933,Z1799,Z2849,Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4123,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z992,Z1848,Z2906⟩,⟨(R u71 (R u70 Z342 70) 71),Z1174,Z2049,Z3430⟩,⟨Z578,(R u61 Z1438 61),Z2424,Z3913⟩,⟨(R Z787 u112 112),(R u1 Z1647 1),(R u50 Z2760 50),Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4159 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1034,(R Z1900 u69 69),(R u126 Z3198 126)⟩,⟨(R u42 Z428 42),Z1215,Z2201,Z3524⟩,⟨Z622,(R Z1505 u62 62),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3938⟩,⟨(R u50 Z852 50),(R (R Z1744 u106 106) u114 114),Z2810,Z4028⟩⟩,⟨⟨(R u70 Z271 70),(R u6 Z1073 6),(R u70 Z1946 70),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z490,(R (R Z1373 u95 95) u123 123),Z2311,Z3670⟩,⟨(R u70 Z670 70),Z1543,Z2639,Z3959⟩,⟨Z907,Z1775,Z2835,Z4065⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u7 Z1116 7),(R u71 Z1994 71),Z3355⟩,⟨Z526,(R u26 Z1390 26),Z2382,Z3870⟩,⟨(R u71 Z721 71),(R (R Z1612 u64 64) u160 160),(R u61 Z2702 61),Z3982⟩,⟨Z942,(R (R Z1821 u44 44) u164 164),Z2855,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4097,(R u1 Z17 1),(R u1 Z17 1)⟩,Z957,Z1829,Z2862⟩,⟨(R u71 Z309 71),(R u7 Z1129 7),(R u71 Z2003 71),Z3378⟩,⟨(R (R Z553 u44 44) u140 140),Z1395,(R u48 Z2387 48),Z3898⟩,⟨Z739,Z1629,Z2742,Z3989⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4131,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1000,(R Z1874 u5 5),Z2911⟩,⟨(R u1 Z370 1),Z1190,(R u42 Z2135 42),Z3469⟩,⟨(R Z601 u5 5),(R (R (R Z1477 u89 89) u95 95) u125 125),(R Z2431 u112 112),Z3921⟩,⟨(R u1 Z798 1),(R (R Z1687 u105 105) u113 113),Z2782,Z4013⟩⟩,⟨⟨Z163,Z1043,(R u6 Z1918 6),(R u126 (R Z3208 u125 125) 126)⟩,⟨(R u42 (R u26 Z440 26) 42),(R (R (R u26 (R Z1293 u25 25) 26) u58 58) u154 154),(R (R Z2220 u105 105) u123 123),Z3603⟩,⟨(R u6 Z638 6),(R u126 Z1517 126),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3944⟩,⟨(R u50 (R u26 Z863 26) 50),Z1751,Z2815,Z4035⟩⟩,⟨⟨(R u70 Z276 70),(R u70 Z1089 70),(R u7 Z1965 7),(R (R Z3315 u112 112) u124 124)⟩,⟨Z503,(R u26 Z1378 26),(R (R Z2327 u105 105) u125 125),Z3810⟩,⟨Z682,Z1552,(R Z2645 u123 123),Z3969⟩,⟨Z919,Z1784,Z2840,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4103,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z976 u52 52) u148 148),Z1833,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u71 Z313 71),(R u71 Z1146 71),(R u48 Z2019 48),Z3385⟩,⟨Z562,Z1418,(R u48 Z2392 48),Z3904⟩,⟨(R u48 Z752 48),(R Z1635 u95 95),(R (R Z2751 u113 113) u125 125),Z3995⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4137 u124 124),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1004,Z1883,(R u61 (R u57 Z3122 57) 61)⟩,⟨(R u65 Z396 65),Z1200,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3498⟩,⟨Z609,Z1481,(R u48 Z2439 48),Z3929⟩,⟨(R u65 Z824 65),(R u50 Z1699 50),(R u126 Z2793 126),Z4018⟩⟩,⟨⟨Z189,(R Z1053 u69 69),(R u6 Z1924 6),(R u61 Z3227 61)⟩,⟨Z477,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R (R Z2270 u106 106) u112 112) u124 124),Z3642⟩,⟨(R u6 Z650 6),Z1535,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3950⟩,⟨(R (R Z897 u90 90) u114 114),Z1758,Z2823,Z4042⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u70 Z1097 70),(R u7 Z1973 7),Z3320⟩,⟨Z510,Z1382,(R u42 Z2334 42),Z3824⟩,⟨(R u7 Z694 7),Z1587,Z2683,(R Z3973 u124 124)⟩,⟨Z928,Z1795,Z2845,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4109,(R u65 Z31 65),(R u65 Z31 65)⟩,Z986,Z1842,Z2886⟩,⟨(R u7 (R u6 Z317 6) 7),(R Z1158 u95 95),Z2034,Z3422⟩,⟨Z575,Z1428,Z2420,Z3910⟩,⟨Z768,Z1639,Z2756,Z4003⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4155 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1027 u5 5),Z1890,(R u126 (R u122 Z3195 122) 126)⟩,⟨Z421,Z1210,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3517⟩,⟨Z616,(R u26 Z1487 26),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),(R Z3933 u124 124)⟩,⟨(R u26 Z847 26),(R u50 (R u42 Z1710 42) 50),Z2807,Z4023⟩⟩,⟨⟨(R u6 Z261 6),(R u6 Z1063 6),(R u70 Z1940 70),(R (R Z3258 u123 123) u125 125)⟩,⟨Z484,(R (R (R Z1370 u89 89) u95 95) u123 123),(R (R Z2298 u41 41) u173 173),Z3651⟩,⟨(R u70 Z664 70),Z1539,Z2626,Z3954⟩,⟨Z902,Z1769,Z2832,Z4047⟩⟩,⟨⟨(R u7 Z295 7),Z1105,(R u71 Z1988 71),Z3351⟩,⟨Z519,(R u26 Z1387 26),(R u126 Z2363 126),Z3866⟩,⟨(R Z709 u143 143),Z1601,(R (R Z2697 u114 114) u124 124),Z3979⟩,⟨Z935,Z1800,Z2850,Z4085⟩⟩⟩,⟨⟨⟨⟨Z35,Z4126,Z35,Z35⟩,Z995,Z1849,Z2907⟩,⟨(R u71 (R u70 Z343 70) 71),Z1178,(R Z2059 u112 112),Z3441⟩,⟨Z579,(R u61 Z1443 61),Z2425,Z3914⟩,⟨(R Z789 u112 112),(R (R (R Z1661 u41 41) u49 49) u161 161),(R u50 Z2765 50),Z4007⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4161,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1035,(R Z1901 u69 69),(R u126 Z3200 126)⟩,⟨(R u42 (R u26 Z431 26) 42),(R u26 Z1283 26),Z2205,Z3545⟩,⟨Z625,Z1509,(R u50 Z2560 50),Z3940⟩,⟨(R u50 (R u26 Z854 26) 50),(R (R Z1745 u106 106) u114 114),Z2811,(R Z4029 u124 124)⟩⟩,⟨⟨(R u70 Z272 70),(R u6 Z1074 6),(R u70 Z1947 70),(R u126 Z3292 126)⟩,⟨Z493,(R (R (R Z1374 u89 89) u95 95) u123 123),Z2317,Z3689⟩,⟨(R u70 Z673 70),Z1544,(R (R Z2641 u113 113) u123 123),Z3960⟩,⟨Z909,Z1777,Z2836,Z4067⟩⟩,⟨⟨(R u71 Z301 71),(R u7 Z1118 7),(R u71 Z1997 71),Z3372⟩,⟨Z527,(R u26 Z1391 26),(R u48 Z2383 48),Z3871⟩,⟨(R u71 Z723 71),(R (R Z1613 u64 64) u160 160),(R u61 Z2715 61),Z3985⟩,⟨Z947,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2856,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4098,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z963,Z1830,Z2863⟩,⟨(R u71 Z310 71),(R u7 Z1130 7),(R u71 Z2004 71),Z3380⟩,⟨Z557,Z1406,(R u48 Z2388 48),Z3900⟩,⟨(R u48 Z746 48),Z1631,(R (R Z2747 u113 113) u125 125),Z3990⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4134,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1001,(R Z1875 u5 5),(R u61 (R u57 Z3116 57) 61)⟩,⟨(R u1 Z373 1),Z1194,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z3470⟩,⟨(R Z602 u5 5),(R (R Z1478 u95 95) u125 125),(R Z2432 u112 112),Z3922⟩,⟨(R u1 Z804 1),Z1693,Z2783,Z4014⟩⟩,⟨⟨Z164,Z1045,(R u6 Z1920 6),Z3211⟩,⟨Z448,(R (R (R u26 Z1295 26) u58 58) u154 154),(R Z2221 u123 123),Z3608⟩,⟨(R u6 Z644 6),(R u126 Z1522 126),Z2594,Z3945⟩,⟨Z872,Z1752,Z2817,Z4036⟩⟩,⟨⟨(R u70 Z277 70),(R u70 Z1091 70),(R u7 Z1967 7),Z3317⟩,⟨Z504,(R u26 Z1379 26),(R (R Z2328 u105 105) u125 125),Z3816⟩,⟨Z686,Z1553,(R (R Z2646 u113 113) u123 123),Z3970⟩,⟨Z921,Z1786,Z2841,(R Z4074 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z977 u52 52) u148 148),Z1837,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u71 (R Z314 u69 69) 71),(R u71 Z1148 71),(R u48 Z2022 48),Z3386⟩,⟨Z563,(R (R Z1423 u90 90) u124 124),Z2399,Z3905⟩,⟨(R u48 Z755 48),(R Z1636 u95 95),(R (R Z2752 u113 113) u125 125),Z3996⟩⟩,⟨⟨⟨Z88,Z4139,Z88,Z88⟩,Z1005,Z1884,(R u61 (R u57 Z3123 57) 61)⟩,⟨(R u65 Z399 65),Z1202,Z2170,Z3500⟩,⟨Z610,(R u26 Z1482 26),(R u48 Z2444 48),Z3930⟩,⟨(R u65 Z830 65),(R u50 (R u42 Z1701 42) 50),(R u126 Z2794 126),Z4019⟩⟩,⟨⟨(R u6 Z255 6),(R Z1055 u69 69),(R u6 Z1925 6),Z3231⟩,⟨Z478,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R (R Z2272 u106 106) u112 112) u124 124),Z3644⟩,⟨(R u6 Z651 6),Z1536,(R (R (R Z2617 u49 49) u52 52) u179 179),Z3951⟩,⟨Z898,Z1760,Z2824,Z4043⟩⟩,⟨⟨(R u7 Z285 7),(R u70 Z1099 70),(R u7 Z1976 7),Z3321⟩,⟨Z512,Z1384,(R u42 Z2336 42),Z3825⟩,⟨(R u7 Z695 7),Z1589,Z2692,(R Z3974 u124 124)⟩,⟨Z929,Z1797,Z2846,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4110 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,Z987,Z1846,Z2890⟩,⟨(R u7 (R u6 Z318 6) 7),Z1163,Z2038,Z3424⟩,⟨Z576,(R u61 Z1432 61),Z2421,Z3911⟩,⟨Z771,Z1640,Z2757,Z4004⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4157,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1028 u5 5),Z1892,(R u126 (R u122 Z3196 122) 126)⟩,⟨(R u26 Z424 26),Z1212,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3519⟩,⟨Z618,(R u26 Z1492 26),(R (R (R u48 Z2459 48) u64 64) u176 176),(R Z3934 u124 124)⟩,⟨(R u50 Z849 50),Z1720,Z2808,Z4026⟩⟩,⟨⟨(R u6 Z263 6),(R u6 Z1069 6),(R u70 Z1941 70),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z486,(R (R (R Z1371 u89 89) u95 95) u123 123),Z2304,Z3661⟩,⟨(R u70 Z667 70),Z1540,Z2627,Z3955⟩,⟨Z903,Z1772,Z2833,Z4063⟩⟩,⟨⟨(R u7 Z296 7),Z1110,(R u71 Z1991 71),Z3352⟩,⟨Z521,(R u26 Z1388 26),(R u126 Z2365 126),Z3867⟩,⟨(R u71 Z714 71),(R (R Z1609 u64 64) u160 160),(R (R Z2699 u114 114) u124 124),Z3980⟩,⟨Z937,Z1812,Z2853,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4127,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z996,Z1850,Z2908⟩,⟨(R u71 (R u70 Z344 70) 71),Z1181,(R Z2061 u112 112),Z3443⟩,⟨Z580,(R (R Z1449 u25 25) u157 157),Z2427,Z3916⟩,⟨(R Z790 u112 112),(R u65 Z1670 65),(R u50 Z2766 50),Z4008⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4162 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1037,Z1905,(R u126 (R u122 Z3201 122) 126)⟩,⟨(R u26 Z433 26),(R u26 Z1286 26),Z2214,Z3546⟩,⟨(R Z627 u69 69),Z1510,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3941⟩,⟨(R u26 Z856 26),Z1746,Z2812,Z4031⟩⟩,⟨⟨(R u70 Z273 70),(R u6 Z1076 6),(R u70 Z1949 70),(R u126 Z3294 126)⟩,⟨Z495,Z1375,(R (R Z2323 u105 105) u125 125),Z3690⟩,⟨(R u70 Z674 70),Z1545,(R (R Z2642 u113 113) u123 123),Z3962⟩,⟨Z911,Z1778,Z2837,Z4068⟩⟩,⟨⟨(R u71 Z302 71),(R u7 Z1120 7),(R u71 Z1999 71),Z3373⟩,⟨Z528,Z1392,(R u48 Z2384 48),Z3872⟩,⟨(R u71 Z727 71),Z1626,(R (R Z2723 u49 49) u181 181),Z3986⟩,⟨Z950,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2857,Z4092⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
