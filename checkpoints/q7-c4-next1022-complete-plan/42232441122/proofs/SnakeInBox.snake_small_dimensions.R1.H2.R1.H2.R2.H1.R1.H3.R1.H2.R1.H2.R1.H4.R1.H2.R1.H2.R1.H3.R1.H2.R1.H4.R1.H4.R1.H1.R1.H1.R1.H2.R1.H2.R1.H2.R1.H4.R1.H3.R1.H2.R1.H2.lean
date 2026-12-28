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
private def s2167789 : Store4 := (node (node (node (node (node (lf 286739) (lf 58827831861283) (lf 5436448843) (lf 140754603065566)) (node (lf 1302663) (lf 132504104607913) (lf 122060287959238) (lf 3342673)) (node (lf 119307280507029) (lf 12685107373) (lf 884772) (lf 15436144742)) (node (lf 1335331) (lf 1630279) (lf 61030076833839) (lf 128655075131446))) (node (node (lf 172037) (lf 3288703019) (lf 15906480325) (lf 3178765)) (node (lf 1204243) (lf 12282290327) (lf 122060556427418) (lf 1089543)) (node (lf 120407194837147) (lf 17114292407) (lf 132506789404873) (lf 12483436602)) (node (lf 3020234789) (lf 118211393167559) (lf 131407411994799) (lf 126456722931776))) (node (node (lf 1122313) (lf 15906349229) (lf 14966972619) (lf 3326231)) (node (lf 204821) (lf 8120639529) (lf 8523604059) (lf 14362386518)) (node (lf 10537361557) (lf 12953559225) (lf 130857723322538) (lf 1187960)) (node (lf 56628540137507) (lf 40136872591368) (lf 62129655382064) (lf 14362280022))) (node (node (lf 1417349) (lf 1958063) (lf 1080978823360118928) (lf 3260721)) (node (lf 100615582834835) (lf 32989308600346) (lf 1144036915530088654) (lf 10200743943)) (node (lf 1302683) (lf 13624713411) (lf 15906726061) (lf 102265856147496)) (node (lf 26940786663461) (lf 1663051) (lf 745531) (lf 17046683768)))) (node (node (node (lf 1204357) (lf 129204361732267) (lf 7315529805) (lf 17248952513)) (node (lf 1695903) (lf 3825508373) (lf 122060220711062) (lf 3342701)) (node (lf 6789122479188201341064) (lf 864795044787617948) (lf 61029808136231) (lf 16107233392)) (node (lf 23092294615075) (lf 56630151028807) (lf 110621361574202983892762670) (lf 105565599039546))) (node (node (lf 1220741) (lf 7315267629) (lf 6376005711) (lf 3293453)) (node (lf 14295127719955) (lf 3825655849) (lf 1810525) (lf 1187973)) (node (lf 102815008776339) (lf 17114259615) (lf 131957033582792) (lf 13422960712)) (node (lf 92370051022980) (lf 127007486173379) (lf 140203773452463) (lf 139650862661696))) (node (node (lf 79791760605864921497911300) (lf 3288719399) (lf 16040845519) (lf 3211553)) (node (lf 1237015) (lf 66524816023577) (lf 6376054815) (lf 15436128358)) (node (lf 12684894365) (lf 12953460897) (lf 1941613) (lf 100065759117336)) (node (lf 100616656707747) (lf 119311039013063) (lf 141303419314353) (lf 131956025983066))) (node (node (lf 1679533) (lf 62125695672361) (lf 753732) (lf 3350935)) (node (lf 118209782161559) (lf 12550758555) (lf 1144036915261587614) (lf 12214255623)) (node (lf 1826975) (lf 4899512387) (lf 1957999) (lf 119858042454056)) (node (lf 252224121671548936) (lf 120410416455883) (lf 2105533) (lf 252224121671548936)))) (node (node (node (lf 1335431) (lf 102816082649251) (lf 3984911095072614334532) (lf 3195139)) (node (lf 139273) (lf 3758391316) (lf 14564262040) (lf 3252619)) (node (lf 7969822190145161576584) (lf 17114341563) (lf 131407277777095) (lf 17046757502)) (node (lf 93469629776035) (lf 56630687883331) (lf 132507192090799) (lf 126456320278586))) (node (node (lf 73735) (lf 11879686315) (lf 6375989319) (lf 3244303)) (node (lf 84672462880915) (lf 35737953558553) (lf 761933) (lf 12214255621)) (node (lf 837756402579759250) (lf 1144016572148727966) (lf 1925227) (lf 14630920282)) (node (lf 25841275035683) (lf 8486430125394151096454) (lf 9372022478413690945710) (lf 128656283091016))) (node (node (lf 368657) (lf 11879702699) (lf 5436448841) (lf 3211559)) (node (lf 47832447000599) (lf 101717107875993) (lf 69825364418591) (lf 16107217008)) (node (lf 2214846487) (lf 141300197728417) (lf 7315742765) (lf 117657945423896)) (node (lf 127005875314855) (lf 128106595131529) (lf 9445818464107209818288) (lf 131956831289446))) (node (node (lf 647185) (lf 91882494582086001678942224) (lf 1761367) (lf 3260743)) (node (lf 7896026205551422750854) (lf 35738222026797) (lf 6241787937) (lf 12885426183)) (node (lf 2214830105) (lf 5167980613) (lf 62129856929839) (lf 11275272232)) (node (lf 6789194545579406164104) (lf 129207314784459) (lf 1810621) (lf 6789194545579406164104)))) (node (node (node (lf 1597603) (lf 837765199746654370) (lf 15906480331) (lf 3178761)) (node (lf 1187977) (lf 3758546966) (lf 122610379350171) (lf 3219847)) (node (lf 32437673615379) (lf 17114341551) (lf 1071984270166769830) (lf 11275477032)) (node (lf 3020202019) (lf 98531217821735768159698950) (lf 140203907735759) (lf 139650460008506))) (node (node (lf 1122439) (lf 11879686309) (lf 14027448519) (lf 3162391)) (node (lf 1946329107) (lf 4362543145) (lf 121510666272924) (lf 12885426181)) (node (lf 4093878293) (lf 35738154893344) (lf 131407546245323) (lf 15704662122)) (node (lf 56628003282983) (lf 44535120453701) (lf 62129722499121) (lf 119861129461846))) (node (node (lf 1286289) (lf 1433771) (lf 114912858317001) (lf 3195179)) (node (lf 47832447049751) (lf 105565532782744) (lf 140202699612367) (lf 17046741118)) (node (lf 10805829787) (lf 4765294659) (lf 16175177963) (lf 131951596797976)) (node (lf 6715398561535624495238) (lf 8560226109437932765320) (lf 1040475) (lf 15704457322))) (node (node (lf 9961593105864873607174) (lf 132504104607919) (lf 5839044630) (lf 3293515)) (node (lf 252219172996694036) (lf 4362575917) (lf 6308888608) (lf 14362001415)) (node (lf 106113677910169) (lf 112713432342723) (lf 69826572574799) (lf 109963377180726)) (node (lf 8560118009301034123400) (lf 129207314768067) (lf 8523726942) (lf 8560118009301034123400))))) (node (node (node (node (lf 548883) (lf 10994520702001000833058) (lf 5167996997) (lf 17249067249)) (node (lf 1433735) (lf 7084346957107568115856) (lf 122060287959190) (lf 3318163)) (node (lf 119309428007063) (lf 12685107357) (lf 557092) (lf 15704342535)) (node (lf 2617548835) (lf 47833655337027) (lf 69826438291535) (lf 131953610063926))) (node (node (lf 303109) (lf 3020251173) (lf 8707854109071898132676) (lf 3195149)) (node (lf 1543675923) (lf 101167352037526) (lf 999920078253801626) (lf 1106053)) (node (lf 102814874558611) (lf 17114292399) (lf 132506789404841) (lf 12885426193)) (node (lf 335909) (lf 127007486189767) (lf 140203773485263) (lf 128655746220096))) (node (node (lf 40134926082057) (lf 8707709976289488486564) (lf 16040714443) (lf 3162395)) (node (lf 237589) (lf 8120639513) (lf 6376087583) (lf 14630469637)) (node (lf 12684861595) (lf 12953559217) (lf 1071986469458493610) (lf 17046683665)) (node (lf 56628540203047) (lf 43985364631560) (lf 132507192107241) (lf 139652339056726))) (node (node (lf 1679493) (lf 1450033) (lf 1080978823360086160) (lf 3309873)) (node (lf 118207768879251) (lf 12685107371) (lf 1004422578034032798) (lf 10201653272)) (node (lf 14966579355) (lf 13624729795) (lf 16175177933) (lf 105564391079976)) (node (lf 26940786663433) (lf 12175256455500821782594) (lf 1702429935492874298) (lf 26940786663433)))) (node (node (node (lf 1335429) (lf 102815948431523) (lf 6241755205) (lf 141304291786944)) (node (lf 1695919) (lf 4093943829) (lf 119311441666201) (lf 3285391)) (node (lf 7969714099905612644488) (lf 12953542839) (lf 7382818886) (lf 983047)) (node (lf 11208532131) (lf 56630687899719) (lf 132507192090855) (lf 109963645616186))) (node (node (lf 1351813) (lf 4094009381) (lf 7449747535) (lf 3326221)) (node (lf 10134659219) (lf 3825655833) (lf 761947) (lf 10201636888)) (node (lf 120407194820755) (lf 864793395251757214) (lf 131957033582760) (lf 14362001425)) (node (lf 94569074278532) (lf 127008023044291) (lf 8855513644349823500462) (lf 117661166649416))) (node (node (lf 110512261243017) (lf 7449485359) (lf 1712209) (lf 3244321)) (node (lf 30238247673875) (lf 66524279021593) (lf 8523604047) (lf 15704342533)) (node (lf 8117414157133615939732) (lf 17248559281) (lf 7584194667) (lf 102264782405656)) (node (lf 127004935774371) (lf 128107132035271) (lf 9445818464107210014928) (lf 14630715482))) (node (node (lf 918828892453732484) (lf 62126769446957) (lf 753684) (lf 3162439)) (node (lf 118209782145171) (lf 103366643761306) (lf 6376104017) (lf 12214919222)) (node (lf 1318945) (lf 5167947843) (lf 62129856929895) (lf 126455112319016)) (node (lf 252227970163589128) (lf 129206509478091) (lf 17248919773) (lf 252227970163589128)))) (node (node (node (lf 1597575) (lf 129204361715875) (lf 14027432139) (lf 3219847)) (node (lf 270353) (lf 32989107224596) (lf 1794139) (lf 3162491)) (node (lf 7969822190145161560200) (lf 12953510063) (lf 131407143297191) (lf 10200743953)) (node (lf 1351717) (lf 56630687948871) (lf 140203907735783) (lf 128655343566906))) (node (node (lf 188423) (lf 11611234469) (lf 7449731143) (lf 3260687)) (node (lf 1220629) (lf 66524816023607) (lf 761885) (lf 12214902838)) (node (lf 1286173) (lf 1581121) (lf 7449976939) (lf 15435874321)) (node (lf 30239321546787) (lf 8486466157489772093574) (lf 1974385) (lf 131954818023496))) (node (node (lf 630801) (lf 11879702695) (lf 7583965261) (lf 3227943)) (node (lf 30238650327059) (lf 106115288604825) (lf 122610245099727) (lf 983045)) (node (lf 6375612447) (lf 141300197630113) (lf 7584194637) (lf 119856968712216)) (node (lf 127005338427555) (lf 128107668971721) (lf 9445818464106941382832) (lf 15436021862))) (node (node (lf 385055) (lf 97318524526761) (lf 52232641372183) (lf 3342663)) (node (lf 1253401) (lf 35738222026781) (lf 6308986960) (lf 12886007872)) (node (lf 4362346525) (lf 5167980613) (lf 69826572574823) (lf 139649252048936)) (node (lf 8560118009301034123428) (lf 120410416439491) (lf 140753327849660) (lf 8560118009301034123428)))) (node (node (node (lf 873787397950718084) (lf 1053937981860438178) (lf 14832771277) (lf 3211529)) (node (lf 1319057) (lf 30790016876566) (lf 121510733373595) (lf 3309947)) (node (lf 10404368998033204142098) (lf 17114341535) (lf 127558852591782) (lf 12214255633)) (node (lf 3020202019) (lf 113812943986883) (lf 140203907735727) (lf 109964048269376))) (node (node (lf 1237127) (lf 12685025453) (lf 14966989007) (lf 3211543)) (node (lf 172051) (lf 4362543129) (lf 1826911) (lf 12885991488)) (node (lf 6241361941) (lf 35738154827808) (lf 130307900137643) (lf 16107044881)) (node (lf 56628540153895) (lf 44535120437257) (lf 62129789829200) (lf 126458199326806))) (node (node (lf 1417361) (lf 16040452267) (lf 132505178595529) (lf 3309867)) (node (lf 84022336846697872777953286) (lf 1531963) (lf 140202699612319) (lf 1187847)) (node (lf 1319071) (lf 5033730115) (lf 132507057873101) (lf 10201530392)) (node (lf 8486285992611741450374) (lf 8560262138234951729288) (lf 1040443) (lf 139653681234026))) (node (node (lf 1302673) (lf 106114751766697) (lf 51682885550102) (lf 3342667)) (node (lf 252215324504653832) (lf 4362575901) (lf 6174670880) (lf 14362402902)) (node (lf 106113677893785) (lf 109964384813188) (lf 69826572574767) (lf 117659958689846)) (node (lf 8560118009301034107016) (lf 981897982156300482) (lf 17249067247) (lf 8560118009301034107016))))) (node (node (node (node (lf 548899) (lf 10994736874783114616866) (lf 5436448837) (lf 17249067201)) (node (lf 1695879) (lf 8855301943827497320592) (lf 118761685827734) (lf 3178861)) (node (lf 119309428007061) (lf 12953559213) (lf 7248314404) (lf 15704580202)) (node (lf 2885984291) (lf 56629748359235) (lf 69826438291503) (lf 12214796342))) (node (node (lf 565253) (lf 3288703013) (lf 1695823) (lf 3244301)) (node (lf 1812111379) (lf 1515577) (lf 120960977551514) (lf 1187845)) (node (lf 120407060603027) (lf 17114292383) (lf 128108608430249) (lf 12886089792)) (node (lf 368677) (lf 127008023060679) (lf 140203773485231) (lf 131954281152576))) (node (node (lf 79790579942186610048679940) (lf 1433647) (lf 14966972615) (lf 3244315)) (node (lf 86321931657363) (lf 35737953443865) (lf 6376054863) (lf 14630821978)) (node (lf 14832345243) (lf 12953559201) (lf 129758144315562) (lf 17046839422)) (node (lf 88858040197222780681601030) (lf 43985364615176) (lf 141303419363561) (lf 126458467762266))) (node (node (lf 1417373) (lf 62126769446959) (lf 1080978823225868432) (lf 3277117)) (node (lf 100615985504407) (lf 12685107355) (lf 1144036915530088606) (lf 11274616839)) (node (lf 1302679) (lf 111063963566275) (lf 16175177901) (lf 109962437656616)) (node (lf 26940786647049) (lf 12175328513094859710530) (lf 2105581) (lf 26940786647049)))) (node (node (node (lf 1597573) (lf 129204227498147) (lf 7315497029) (lf 3162371)) (node (lf 927837191354318982) (lf 4026990628) (lf 14564376776) (lf 3309935)) (node (lf 7969822190145161576596) (lf 12953542831) (lf 7382818854) (lf 1106040)) (node (lf 11476967587) (lf 47834057990211) (lf 140203907735787) (lf 117660227125306))) (node (node (lf 1613957) (lf 7315234853) (lf 5302214727) (lf 3162383)) (node (lf 10403094675) (lf 8120639543) (lf 6241869901) (lf 11274616837)) (node (lf 120409073901723) (lf 1144019870952046750) (lf 128108541313192) (lf 14362484822)) (node (lf 94569275629700) (lf 127008023109831) (lf 9372026984762365821102) (lf 119860189937736))) (node (node (lf 7379382255801213173892) (lf 3154468903) (lf 5436465225) (lf 3277089)) (node (lf 47830433718291) (lf 106115288719529) (lf 8523603999) (lf 15704563818)) (node (lf 1302559) (lf 17248559265) (lf 62129722712109) (lf 105563317338136)) (node (lf 100617059377319) (lf 128107668906183) (lf 9445818464107210014896) (lf 139652607492186))) (node (node (lf 253969) (lf 62126769446953) (lf 557076) (lf 3211591)) (node (lf 118209782210711) (lf 1548349) (lf 6376103969) (lf 12482723847)) (node (lf 2214846489) (lf 5167947843) (lf 69826572574827) (lf 128654135607336)) (node (lf 252227970163572744) (lf 120410282221763) (lf 1941725) (lf 252227970163572744)))) (node (node (node (lf 1335443) (lf 129205167055019) (lf 13758980293) (lf 3227907)) (node (lf 401425) (lf 1499191) (lf 423388948615217178) (lf 3187075)) (node (lf 1269787) (lf 12953510047) (lf 130857454854342) (lf 10201735192)) (node (lf 2751766563) (lf 98530627489893313900199942) (lf 132507192058063) (lf 131953878499386))) (node (node (lf 319495) (lf 12684992683) (lf 7449862223) (lf 3293455)) (node (lf 1677893651) (lf 66524279136297) (lf 14832853197) (lf 12482723845)) (node (lf 2214830101) (lf 35738221944865) (lf 7449960491) (lf 15436226662)) (node (lf 56627600613411) (lf 8486466157489704943750) (lf 62129856946257) (lf 13422755912))) (node (node (lf 630829) (lf 1450159) (lf 7583965257) (lf 3309863)) (node (lf 47830836371475) (lf 105565532897448) (lf 140202699612375) (lf 1089656)) (node (lf 6375596055) (lf 9445602263833815416992) (lf 7584194605) (lf 126454038577176)) (node (lf 127005875298467) (lf 8560262142083443769540) (lf 9445818463007429755056) (lf 139653412798566))) (node (node (lf 647199) (lf 106114751783081) (lf 6308945990) (lf 3162443)) (node (lf 18143619768341) (lf 4094124077) (lf 6308986912) (lf 13422362631)) (node (lf 4362346521) (lf 598085) (lf 62129856897103) (lf 102266795671606)) (node (lf 8560081976655523119240) (lf 129206509461699) (lf 2089087) (lf 8560081976655523119240)))) (node (node (node (lf 1089541) (lf 1053944579064430763) (lf 15906513101) (lf 3227913)) (node (lf 1450129) (lf 12416639143) (lf 122610245001371) (lf 3342715)) (node (lf 10404369013426501156891) (lf 12550856879) (lf 1071984270166769830) (lf 12215001142)) (node (lf 303139) (lf 118210990497987) (lf 140203773485287) (lf 117660629778496))) (node (node (lf 1368199) (lf 12684992677) (lf 16040730831) (lf 3227927)) (node (lf 1946361877) (lf 8120705081) (lf 6376087639) (lf 13422862408)) (node (lf 6241624093) (lf 35737886392352) (lf 131407411765419) (lf 16107315312)) (node (lf 30239724199971) (lf 43985364631620) (lf 62129789829168) (lf 128657222615126))) (node (node (lf 1679505) (lf 1433767) (lf 132505178579145) (lf 3178801)) (node (lf 84023517438318590189256710) (lf 4094124075) (lf 140202699579599) (lf 1105937)) (node (lf 14966595743) (lf 40686628405315) (lf 132507057873069) (lf 139648178307096)) (node (lf 8486322024707295297670) (lf 8560262142083443769480) (lf 876635) (lf 16107110512))) (node (node (lf 1433745) (lf 132503030833321) (lf 122610110881991) (lf 3178833)) (node (lf 252219172996694024) (lf 11658630518499585654812) (lf 7315431461) (lf 14630838362)) (node (lf 864779649745649808) (lf 112163408068740) (lf 69826438324327) (lf 119858981978166)) (node (lf 1400875) (lf 1053955576194228418) (lf 17249067231) (lf 1400875))))) (node (node (node (node (lf 9518817198302440767492) (lf 10994736881380318609451) (lf 6241787981) (lf 141304358904001)) (node (lf 1433759) (lf 8855301943827497287824) (lf 999917878962077846) (lf 3309933)) (node (lf 119309428072601) (lf 12953559197) (lf 1892455) (lf 16107044871)) (node (lf 2886000675) (lf 47834058006599) (lf 110620845065368920025317422) (lf 139650191573046))) (node (node (lf 1122437) (lf 4094042157) (lf 5436465223) (lf 3260685)) (node (lf 1812127763) (lf 4362543159) (lf 122060489179290) (lf 1089553)) (node (lf 120409073885339) (lf 17114259631) (lf 132506789159081) (lf 13422362641)) (node (lf 95119098552483) (lf 118211393151171) (lf 140203773452495) (lf 12885884992))) (node (node (lf 79791760533807327459983364) (lf 3288719403) (lf 16040714439) (lf 3277083)) (node (lf 85771907383428) (lf 66524816023593) (lf 8523604055) (lf 15435874309)) (node (lf 10805813397) (lf 17248559289) (lf 130857655943338) (lf 92369177608216)) (node (lf 88859811084653856798556166) (lf 128106595147973) (lf 141303419347177) (lf 128657491050586))) (node (node (lf 1679517) (lf 35737416605737) (lf 6241689621) (lf 3309885)) (node (lf 118208171548823) (lf 103916399583387) (lf 1144036915530023070) (lf 11275395112)) (node (lf 14966579351) (lf 1613893) (lf 1080994218401956012) (lf 117659019165736)) (node (lf 252227970163589156) (lf 12175328519692063703115) (lf 2105565) (lf 252227970163589156)))) (node (node (node (lf 1204359) (lf 129205167038635) (lf 7315628109) (lf 3187075)) (node (lf 1187857) (lf 4026990612) (lf 14564376728) (lf 3342703)) (node (lf 7969822186296669536392) (lf 12953542815) (lf 6912786470) (lf 17046683655)) (node (lf 11476983971) (lf 56630151012419) (lf 132507192090831) (lf 119859250413626))) (node (node (lf 1105927) (lf 7315365933) (lf 6375989323) (lf 3211535)) (node (lf 10403111059) (lf 35737953558569) (lf 6241869853) (lf 11275378728)) (node (lf 120409073868947) (lf 1144019870683611294) (lf 131957033337000) (lf 14630469649)) (node (lf 1368103) (lf 7896134315035445444742) (lf 9372026984762097385646) (lf 126457259802696))) (node (node (lf 237585) (lf 7449468967) (lf 7583965263) (lf 3162407)) (node (lf 30238650343447) (lf 106115288719513) (lf 69825364418639) (lf 16107044869)) (node (lf 2214846491) (lf 106115557105825) (lf 7315742797) (lf 109961363914776)) (node (lf 127005338443943) (lf 128107668906181) (lf 8892402629997261095088) (lf 128658296356966))) (node (node (lf 385041) (lf 91880723694654925561987088) (lf 6174572564) (lf 3227975)) (node (lf 6715326495144419672198) (lf 4362575931) (lf 6376005665) (lf 12483354682)) (node (lf 4362346527) (lf 565315) (lf 62129856929871) (lf 131952670539816)) (node (lf 128105521225897) (lf 129206375243971) (lf 1941693) (lf 128105521225897)))) (node (node (node (lf 1597587) (lf 129205167022243) (lf 14832738507) (lf 3350935)) (node (lf 663569) (lf 3758546982) (lf 122610379350219) (lf 3195259)) (node (lf 32437539397651) (lf 17114341559) (lf 130857454854310) (lf 11274616849)) (node (lf 2751766563) (lf 98531217785703672605851654) (lf 132507192058031) (lf 12483231802))) (node (node (lf 581639) (lf 15906218155) (lf 14027448523) (lf 3326223)) (node (lf 1677893651) (lf 66524279136281) (lf 14832853149) (lf 12483338298)) (node (lf 6241394717) (lf 35738154893360) (lf 495455339819909162) (lf 15704342545)) (node (lf 30239724216359) (lf 1646665) (lf 62129856716849) (lf 139651399532616))) (node (node (lf 9887797121271134814212) (lf 11745452199) (lf 101553901283135817486237712) (lf 3162411)) (node (lf 47832446984211) (lf 105565532897432) (lf 122610245099679) (lf 17046683653)) (node (lf 423355959239458838) (lf 1597507) (lf 13429734148749316948012) (lf 128653061865496)) (node (lf 127005875364007) (lf 7969930299079227113608) (lf 1040491) (lf 131957099724906))) (node (node (lf 647215) (lf 132503030849705) (lf 6308945942) (lf 3195211)) (node (lf 31337759301653) (lf 4094124061) (lf 51683221176352) (lf 13422878792)) (node (lf 87045020344130017658339344) (lf 630853) (lf 62129856897071) (lf 105565330604086)) (node (lf 8560118005452542083208) (lf 129207314800843) (lf 8523735135) (lf 8560118005452542083208)))) (node (node (node (lf 73733) (lf 1417261) (lf 14832738501) (lf 3260681)) (node (lf 1712273) (lf 12416639127) (lf 122060556427466) (lf 1105925)) (node (lf 102815008792731) (lf 12550856863) (lf 130857387475110) (lf 12482723857)) (node (lf 3020234789) (lf 127007083520195) (lf 131407411994831) (lf 119859653066816))) (node (node (lf 1630343) (lf 15906218149) (lf 13893198023) (lf 3277079)) (node (lf 1946361877) (lf 3825541145) (lf 6376087631) (lf 14362001413)) (node (lf 10805813403) (lf 292766964886405152) (lf 130857723322570) (lf 983057)) (node (lf 56628003266595) (lf 360328107062231048) (lf 62129789599792) (lf 131955757547606))) (node (node (lf 1286277) (lf 16040452263) (lf 941365585509941392) (lf 3211569)) (node (lf 87421443301523) (lf 4094124059) (lf 140202699579551) (lf 1187975)) (node (lf 10671579287) (lf 13356277955) (lf 15906726093) (lf 100066832859176)) (node (lf 1384489) (lf 8560262142083443753096) (lf 876603) (lf 139654083887216))) (node (node (lf 1695889) (lf 132504104607917) (lf 122609976533143) (lf 3211601)) (node (lf 252219172996677640) (lf 12953559227) (lf 884804) (lf 15435874311)) (node (lf 864779649745617040) (lf 112163609419908) (lf 61030076833871) (lf 126456051843126)) (node (lf 25841543503907) (lf 1679437) (lf 17114718431) (lf 25841543503907))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8e15682bd0eed 0x12123f2c2c70ebd 0x18bc03c47e781d2 0x184434c862e8fd3) (w 0x70c3f5c00700f2 0xfcc1b247ed8382 0x12021cdc39b0fdf 0x136424f47f1874a)) (q (w 0x1aa3fac3f70fe7 0x19f23fbc5610abe 0x18823fcc62d0d2a 0x1fee02b860d0d2a) (w 0xfe42a247fd800e 0x200630680068fff 0x1432401c60f0176 0x184c31148058ad6))) (q (q (w 0x18bc403c0570c27 0x90420c806a9013 0x1fda120c5410a8e 0x12d4035480b8606) (w 0x1c0d287fa901b 0x203e1c5850a8ff7 0x1802408c0bb051d 0x6ec14b48138bce)) (q (w 0x205e0688298902b 0x128240cc36f09fd 0x5a4250481b825e 0x207e059846a903b) (w 0x1fb2410c2e9094d 0x13fa411c0d901ae 0x180c30048258a96 0x1432414c599104f)))) (q (q (q (w 0x984046482b8376 0x20be2c58546905b 0x232418c2170a8d 0x20b2419c5a9088e) (w 0xdd4281482d888e 0x20de348866e906b 0x142a41cc3a50a35 0x20ee1c98475086a)) (q (w 0x20f601180210521 0x140a329c6910ca5 0x142a41fc0250046 0x135424448418712) (w 0xc16182806a9087 0x129a422c4d70911 0xcba423c4d307ee 0x1a54321484982d2))) (q (q (w 0x212e2b2806a8c87 0x232426c3810a15 0xe9428a484f84ba 0x214e2d3860090a3) (w 0x74428b485589ba 0x21662b9850c90af 0x212a42dc5730a15 0x132c2fc484b8ac6)) (q (w 0x217e25d84f890bb 0x13e2430c4550789 0x16dc27c486388aa 0x18da433c33d10cb) (w 0xa8a30bc0790c2e 0x6bc14b4637835e 0x21ae1c0851e90d3 0x1452436c5210a2d))))) (q (q (q (q (w 0x116c2e9486f8746 0x10dc2e948718b32 0x12dc40648738886 0x120c1e48488901b) (w 0x21d620f837c8793 0x21de300831b1059 0x21e62cb81d30a2d 0x7e2182c3070609)) (q (w 0x10541be487b83a2 0x1a5433a436186c2 0x21f61ba84fe8ceb 0x1c8243fc0c1051d) (w 0x175439e48818622 0x221618b871c9107 0x2002443c38b08e9 0x304235460f8c1e))) (q (q (w 0x222643e87289003 0xab4445c30b0e39 0x164c2858734911b 0x1d12447c54b0e7a) (w 0x22062eb85df1102 0x1c64448c1a31069 0x224e29085230e52 0x15a44ac8810e71)) (q (w 0x149428a48978c42 0x1cc425584689133 0xdd41c5872d09aa 0x1cb426384749137) (w 0x180c1c083a50e8a 0x1cf444985d507b2 0x1ca42a4854b06ce 0x26441a85010a06)))) (q (q (q (w 0x1c72449c09f013a 0x6bc0e8889d852e 0x22862a5887c913f 0x148c292873d0e52) (w 0x68c38c889f03ea 0x27404c88930326 0x224e3a082bd0e72 0x3e244fc5d70e71)) (q (w 0x1c5406088a382ea 0x12ec23b872c914b 0x22a6411871c914f 0x1cb4247847705a2) (w 0x23c2ee873109aa 0x22ae25d86db0d4a 0xf62456c5490a01 0xd9c394873d0a4e))) (q (q (w 0x140428188350a96 0xb5a457c09f0132 0xa62081c103053e 0x123c168871d1046) (w 0x1224396883b0722 0x7c436d86a5011e 0xaf41c088af0326 0x1c9444987350e82)) (q (w 0x6bc04c8739112a 0xdbc455429f813a 0x152c2dd84ff084e 0x226c39485270e7a) (w 0x7d40f88103053e 0x6bc1c088af0326 0x27404c850d0a16 0x1c9444987350e72)))))) (q (q (q (q (q (w 0x40e44f8745112a 0x174c2a485271111 0x15ac39e86030ba2 0x27c04e81030ad2) (w 0x1c9444987350e72 0x40e44f8745112a 0xa7e15e82ef0519 0xa7c444c3210e41)) (q (w 0x15a428681bb0e3a 0x152c39e86030ba2 0x2740d185010a92 0x6bc28641bb813e) (w 0x40c38c489b8ad2 0x1cd444f87450376 0x1d0444a87251126 0xbbc19c41038e72))) (q (q (w 0x2256060846c8377 0x1c9205ec0bd051d 0x221615e82ad110a 0xa6244fc16f0679) (w 0x89419f48ab81b2 0xadc14d48af8456 0x202640480789163 0xe941ec48b382e6)) (q (w 0x22d604f80990a4a 0x1944308c6990c21 0xbec14748b7800e 0x15242a588829173) (w 0x3fa441c09f013a 0xdd423641e583ca 0x13fa45ec7291177 0x153e2a788bf86ee)))) (q (q (q (w 0x1702460c1d50321 0x11542dd48c388aa 0x231e0f085bc918b 0x142a430c37510c1) (w 0xff425348c98afa 0x23362b4850a9197 0x11a2467c4bd09e5 0x234e25488d186ea)) (q (w 0x174246ac26d0b79 0x27c04e858d0ab2 0x2366068847691af 0x13d2453c0c9114d) (w 0x68c14848db82ea 0x237e0d1850291bb 0x26c04c881f0215 0x238e400871491c3))) (q (q (w 0x229e45384a911c2 0xa9416481110e29 0x11d2470c09b0132 0x70428648e58702) (w 0x17b42ff853e91cf 0x138c24b88a70206 0x13d2453c07b00fe 0x229c27448e9826a)) (q (w 0x442453c07f00f6 0x68c14648eb81d2 0x23be22a84f291db 0x1c52478c0c10521) (w 0x152427f48f38182 0x14fc2b485f891eb 0x12ec2eb87390bda 0x17402c84b9092e))))) (q (q (q (q (w 0x135425c48f78e8a 0x17402c88a711ee 0x23de0d18500914f 0x14fa47cc56b0a15) (w 0x17f41aa48fb8b5e 0xa6247ec09d0136 0x152c28048ff8192 0x240e1eb87289203)) (q (w 0x12e2482c2990e39 0x1e225cc05900ba 0x208c14b46318c62 0x42c38a49078532) (w 0x17442ac87389213 0x27c04e85690afa 0x180c2c986009217 0xb2406080f8921b))) (q (q (w 0xc5c392890f82ea 0xadc14c49118192 0x32438a89110e3a 0x1c7444282989223) (w 0x120c064891101d2 0x207c0894911914e 0x24561ba83bc9227 0xe94394891788aa)) (q (w 0xe0442d87351233 0x24443a288a70902 0x246e2ce86009223 0x1c5448ec4a91001) (w 0x24861c08914923f 0x1ca4491c48908aa 0x229c48f848b01d2 0x233430049119222)))) (q (q (q (w 0x229c2f3885b0e8a 0xe0448c83810e6a 0x247e15682989233 0x249e24489258192) (w 0x244438e88a71232 0x1c54074871c9223 0x5c05788ca9233 0xe0408184809197)) (q (w 0x180439a85690a16 0x229c30188d7121a 0x238a494c9110e7a 0x238e254872d01d2) (w 0x17b42e885110ba9 0x144604f809d0bce 0x1cd42f3890b0a15 0x1d14488873d1257))) (q (q (w 0x1742496c3811252 0x2742f681030b16 0x120c49685e7013e 0x1cf445388e30912) (w 0x24aa471c72d1222 0x244439e83810a22 0x229c49389290e8a 0x144639688e30e3a)) (q (w 0x11a41ac80a30fd9 0x132c285850d08d6 0x242c48f85f9099a 0x23c35284a90c12) (w 0x238e3a287350db6 0x1d02485c26d0679 0xe2c48145118a22 0x240e04f80990702))))))) (q (q (q (q (q (q (w 0x1402488c26d0b81 0xe2c48a49278aaa 0x240c23a492988aa 0x24ae263846906ce) (w 0x129c496c3210261 0x208c00b83630e3a 0x20ec2878479076a 0xdbc481872907ae)) (q (w 0x1fc234836706ea 0x1ec02c86df0d4a 0x1b6c04f8099011e 0x11e2497c50708e2) (w 0x24bc3a249318192 0x235c081492b9256 0x2412499c605125f 0xb4c08483170192))) (q (q (w 0x2cc1b383d90a56 0x2214235893308d2 0x141c04f809b0132 0x238c29549058e82) (w 0x42416782d30e3a 0x3241ec846b0166 0x131c234847706ce 0x26c04c89050e8a)) (q (w 0x12342478507013e 0x12a445387411256 0x238e25c851108e2 0x6d40ce81ff0311) (w 0x188c003807900ae 0x1a5434c860d0c5a 0x115c38c867d0cfe 0x23c35285b30a4e)))) (q (q (q (w 0x14320ffc3b70db6 0x14ac2b982d11152 0x5cc08481ff0e7a 0x13d406480a302de) (w 0x1a94263847709e6 0x1b6c04d8099011e 0x2cc1c883930a0e 0x1c743f6829683ff)) (q (w 0x13d415282d102de 0x32423980a30212 0x26404786a50952 0xe441c986db0136) (w 0x1702306c0b30a22 0x5cc02b855504d6 0x19f604786a509de 0x15a454c22b0675))) (q (q (w 0x16dc28088a90186 0x188c33e84fb0b6a 0x15dc03c862f0d32 0x16de36d808f0d4a) (w 0x14042dc82bd0679 0x27404c81f10326 0x2ec3f6462f835e 0x23c35282d10e3a)) (q (w 0x13bc317467d8db6 0x18b403c82650b7e 0x155402b86210d2a 0x19f40f881930a02) (w 0x16dc28681af0186 0x14ac30684770992 0x27404786a50e7a 0xe441c985070db6))))) (q (q (q (q (w 0x27c1b383d908d6 0x1c9423483770132 0x123c246838111c6 0x11c445387411256) (w 0x16de25485110972 0x1d142db8603125d 0xddc1ec846b03fe 0x238c392846906ce)) (q (w 0x1234247809f0132 0x11c425488a71256 0x7fe28883810972 0x36c319868b0c7d) (w 0x28c26485b780f2 0x11e423a824f1046 0x11ac285883b0a1e 0x3cc0ff846906de))) (q (q (w 0x1a94254892b091e 0x11c445386db011e 0x204a0ffc5110972 0x12e645381030b3a) (w 0x67c306c2f90519 0x192c02b81770c43 0x1c6434c86910c46 0x1494152866d0cde)) (q (w 0x4d41ec8109072e 0xe04064842702a2 0x11d423b84f309ea 0x26c04c808f0d4a) (w 0x3cc39a86db013e 0x24c2311c0b30e52 0x12e41eb810b0702 0x2cc31184c70e8a)))) (q (q (q (w 0xdd41b7872908d6 0x12a4234836706ee 0x144404f809b0132 0x242c39244b98e6a) (w 0x131c38e8745062e 0x1cf407a80d101ee 0x11ac23c84750e32 0xf7c1c085250a42)) (q (w 0x1c54247872907ae 0x11a425c836706ea 0x11c404f80990952 0x3de0ff87350a22) (w 0x18b20ffc4bd08e9 0x177c3c844b98d2a 0x188e386808c8a23 0x213a316c5df0f79))) (q (q (w 0x177c3c5462f807a 0x19be1dc84f28c97 0x117a33ec5e10f8d 0x1a4184441d883a) (w 0x109c23a484f80ce 0x22a626284f9114f 0x238e25584c111b5 0x11ea482c31f1059)) (q (w 0x1942b3490b8716 0x1a54335492b80ce 0x11da497c65d0cd7 0xfd41b24931898e) (w 0x24d62ac853e9267 0x16f40c9826303e1 0x1fe63fc8078926f 0x12c084493988ae)))))) (q (q (q (q (q (w 0x24f60c681aa9277 0x24fe0568141018d 0x197a4a0c249052d 0x184e13780570c26) (w 0x18a2308c611000d 0xa5a314c0570d06 0x142414b4943849e 0x251e22584f8928b)) (q (w 0x1aa25cc4b900f1 0x12922adc55b0aba 0x12c08949498a76 0xfdc2cf853e9297) (w 0x173421e85d4929b 0x112421d85d2929f 0x254e0bd835492a3 0x127a4aac3ad0a3d))) (q (q (w 0x12c088495787ee 0x5d415d833892b3 0x2576118828492b7 0x24fa1b0c02d06c1) (w 0xac0d4493f8052 0x6ae01581aa8353 0xdf21bfc02d06fd 0xf40ed437d805a)) (q (w 0x77601e81dc83b7 0x6b20bec09b02f9 0x27414241ad8056 0x3c601d80f0850b) (w 0x3ba0ecc03d03b1 0xfc41640ef8076 0x13601c804c905b 0xa1a0bfc09b02fd)))) (q (q (q (w 0x2741414287813a 0x31e01480c68507 0x117a230c09f08c1 0x27c232445f813e) (w 0xdee016837a88cb 0xeca1d8c03f0761 0xfc1d743b3807e 0xed601f83b4875f)) (q (w 0x21d2231c09f08c5 0x180c46b4875805a 0x107604f841c91af 0x24f24aec09d12b9) (w 0x7c024493d8466 0x115e04b84568093 0x11a022c01f0089 0xdc1cb4047803e))) (q (q (w 0xe6601b8398872f 0x7121cac0370729 0xd40e341c5806a 0x36e01980da838f) (w 0x5da137c09504dd 0x25413841778126 0x37601980dc84e3 0x2412419c03f1065)) (q (w 0xfc43b4905807e 0x1fb601a87ec90ef 0x223a411c0331045 0x1854003488f8ad2) (w 0x18563138056800f 0x15a312c62500ad 0x18cc03c40578c56 0x1e631a80788c4f))))) (q (q (q (q (w 0x178a315c69b0bc5 0x1a4c2f146338d3a 0x178e34b85e28c6b 0x193a31cc6950c71) (w 0x1a5432b464f8d2a 0x18d634a86348caf 0x19da32cc6990cb1 0x1a642f146778d32)) (q (w 0x1876348861c8bc7 0x1a31ec6910c79 0x1a2c30f40078d22 0x198634586608c3f) (w 0x1852338c68b0ce1 0x1a2c31346158d16 0x19e634186788c4f 0x190203cc68300f1))) (q (q (w 0x19a402b46418cd2 0xee01d801a80af 0x6a042c0850035 0xbc00d46698d3e) (w 0xe601c801a805f 0x6a01ec03d0035 0x20400d403f807e 0x20e041801a8103)) (q (w 0x6a341c6dd0035 0x1bf400d468b8dbe 0x1a4e377801a8d23 0x6a34ac6e70035) (w 0x1b8c00d46978e02 0x1a6e37b801a8d33 0x6a34ec7050035 0x1c3400d469f8e22)))) (q (q (q (w 0x1b7e375801a8dbb 0x6a371c6f30035 0x1c2400d46e78df6 0x3e007808c8037) (w 0x232008c0110119 0x1a8c04640138026 0x1260188048811b 0x11a022c0310089)) (q (w 0x24402440478062 0x11604880448093 0x132023c091008d 0x9444ae404d804e) (w 0x1bae015893c8d47 0xba334c01d0cd1 0x9c01c402f8d42 0x1a0e35386828073))) (q (q (w 0x232345c6a90d15 0x1b14348408d8d52 0x1a4e35b86928d23 0x1a5a34ac6af0d29) (w 0x1aac34c46978d92 0x1a6e35e869a8d33 0x1a7a34ec6cd0d39 0x1b5436e469f8db2)) (q (w 0x1b1635986de8d53 0x1b9a36ec6bb0dc5 0x1b4400d46df8d82 0x1b8e0d085008037) (w 0x151a373c2af1029 0xd9211bc53f046e 0xae447646ef87f2 0xfc01e851e8de7)))))))) (q (q (q (q (q (q (q (w 0x1bee03381308def 0x14fa118c2310a81 0x13a22e3c5c50b8e 0x138237ec0850102) (w 0x13a2270c4e50112 0x139622485af010e 0x1c0601f803b0909 0x862382c5210a29)) (q (w 0x22c2208547046e 0x1c362ad853e8e13 0x1c4610b855b0a81 0x1d1a49ec1d30a3d) (w 0x1d224aec2b7056a 0xb2e4ae875f0596 0x2576229844f1011 0x257e26e84df0025))) (q (q (w 0x25863e184bd0f99 0x258e26084c70f71 0x17643c7496192c2 0xbbc37949658bb6) (w 0xb04156875e8de7 0xaf4160876292cf 0x25ae06088dc92d3 0x25b6258837708d1)) (q (w 0x5dc4b7c6150c99 0x18f631e863092e3 0x1b8a4b9c5e10f99 0x4434849758aa2) (w 0x25de3988013001e 0x25e604b809309f1 0x117a4bdc4550785 0x23643c1497d8872)))) (q (q (q (w 0x9b415c833692ff 0x260e15782969303 0x26163eb84550f61 0xa324c3c26d0b7d) (w 0xcda0cfc2f5033e 0x1144279498984da 0x2636177828e9317 0x263e0dc81b50fd5)) (q (w 0x120a4c8c17709f5 0x1bfc404499381d2 0x15c34449958e66 0x12ac46849978aae) (w 0x262e258898a9333 0x201a4cdc2c1033d 0x13ea4cec4b30962 0x162c28a499f880a))) (q (q (w 0x268e0d185049343 0x26962a984530b75 0x269e009800f0079 0x26a617b80c3051d) (w 0xbbc4d5c16f0671 0x26be1068540935b 0x3724d8c5730f41 0x18f614c89430c7a)) (q (w 0x11aa1b5c36b08d1 0xdac00389b38176 0x18c43f48897133a 0xddc23749b58972) (w 0x12e43f48897133a 0x92c12781e6936f 0x24404a81ec9373 0x122c1d284849377))))) (q (q (q (q (w 0x256a4dfc0e9137b 0x5ac1aa495b85de 0x98c2dc82cf09f6 0x11c0d981ed0f0e) (w 0x1a2430e81890aae 0x225c02b86250c1e 0xddc233836f0176 0x140c14882ed05ba)) (q (w 0x68c4768501106a 0x1d0c38786d70bbe 0xb040cf89a901e6 0x1ea24e0c5db0ee6) (w 0x176c3b989c10de6 0x6d402381e89383 0x189430789c38c3a 0x271606180bb112e))) (q (q (w 0x27062ed89c10fc1 0x27043ae82bf12d5 0xa7a15fc5db0ee6 0x63c10c49c18346) (w 0x27264ce8800938f 0x12224e5c3a50a3d 0xdac30849cd874a 0x2fc05b89cf912e)) (q (w 0x12e43f4899d08d6 0x27462908850816f 0x18424e9c3750781 0xddc1b788970172) (w 0x1fa44ce846b08d2 0x273c3f449d58972 0x10cc23a49cf8972 0x276616088ec93af)))) (q (q (q (w 0x11da4edc1771151 0x9fc2ea40a7814e 0x277e051847693bb 0x1a524f0c0110d51) (w 0x104c22f49e38022 0x26464ae899093cb 0x2f24f3c2c11351 0x18243c140bd85ee)) (q (w 0x25ec37a42f78eee 0x7a24bdc0370062 0x7a601880350346 0x13d24f4c1d70a3d) (w 0x19324f5c4f9080e 0x12924f6c1770c4e 0x6bc43549ef82c6 0x23bc09b84f893e3))) (q (q (w 0x114c4b749f388aa 0x13d4279815102ee 0x25be061846a82ef 0x27bc24f49f58966) (w 0x27de2aa85bc93df 0x26024fcc54b0f45 0x17ac24f49fb85de 0x6bc42c49fd8a7e)) (q (w 0x257604b895c93ff 0x13d2500c0a301b9 0x16ea501c1730276 0x129a502c453081a) (w 0x54c27d4a07822a 0x16e44c8815389e6 0x11c0c481ed0362 0x185430e80070c9a)))))) (q (q (q (q (q (w 0xdbc23387df0c4a 0x14042818609081a 0x1ea406080bb106a 0x23b4379829105ba) (w 0xb044cd89e70346 0x1c3c36b82bf0fc2 0x6c62ed87730e86 0x155415fc61d0c49)) (q (w 0x1b8c403464d8aa6 0x23b60da850c8dc7 0xb1616281750679 0x1e9a4c8c2ef1311) (w 0x14524f3c2c10572 0x12b42344a098a5e 0xddc2a989a2895b 0xa4440188969417))) (q (q (w 0x1a02401c19f1352 0xcc23c4a0d80ae 0x68c4dd4a0f806e 0x25c04a85be9377) (w 0x284e0d189009423 0x28560c282230409 0x1c9a50bc27f0ba1 0x286604b8091078a)) (q (w 0xea50dc58b0a2d 0xa3a50ec0110026 0x57c0774a1f816a 0x1fee0ce87fa9443) (w 0x61e12681870405 0x1f6a126c4ab1001 0xe4c3f54a238bba 0x6942804a258722)))) (q (q (q (w 0x28a60ae817c944f 0x1ada515c1610655 0xdbc3fe4a2d8bb6 0x28c60618a2f86ee) (w 0x28ce4d981a5033a 0x28d626c85e10d21 0x79a51bc3751129 0x237c34a4a3984da)) (q (w 0x7ec12982849477 0x184013802b03ee 0x28b651686d884a7 0x32451ec16b0211) (w 0xa4427e846e947f 0x290e2c589d09483 0x1b32522c4670521 0x8542a04a478bae))) (q (q (w 0x18360d2860c9493 0x23ba525c5a90119 0x119c27f4a4d897a 0x9944a185bc949f) (w 0x1b2429281f494a3 0x6dc0e182850d5e 0x184013802b048a 0x122c2414a53835e)) (q (w 0x4f409c846a94ab 0x4dc09a846a94af 0x11a209bca570672 0x217252cc405080e) (w 0x181443b4a5b8af2 0x2976161887e90ef 0x1b3418885df0d6d 0x297e04685a30d9b))))) (q (q (q (q (w 0x1b3652f85a50d99 0x1b3252fc2ed0be5 0x181430046cd8636 0x298e06c847694c3) (w 0x2982532c3930a15 0x147436446cd8d9a 0x1adc51a808c94cf 0x3418883190636)) (q (w 0x1b36366800b0012 0xf8a51ac837072d 0x1b34516435b86b6 0x1b3649286b287c7) (w 0xac534c86903e1 0x11da535c6b3004e 0xd245354a6d9046 0xa401386cd0212))) (q (q (w 0xd2616986b3055a 0x1b3617e86150cc9 0x2004236813d0816 0x8ac06086a7003a) (w 0xab4060887f0522 0x115a535c2db0666 0x1a621ddc0ff0776 0x2c004834914d6)) (q (w 0xd2635983e3001a 0x140a535c0cf0531 0xbf43338629081a 0xccc353801d045e) (w 0x23dc148828d0272 0x1a5416d81a3055a 0x3400580090692 0x147a1a4c3e30d66)))) (q (q (q (w 0xd2436a43e383b2 0x29be25e88d88693 0x78c538c0c101fd 0x6bc13181f10d2a) (w 0xac0ba8297067a 0xb5c35d82a7004e 0x24359834901e6 0x23fa0f1c00d0016)) (q (w 0x1acc1a486bb054e 0x6ee15381ba94e7 0x133e267838708e9 0x292a53ac2a71155) (w 0xa9c14c4a4b8b4e 0x122c46886bc94ef 0xa401380c90216 0x37253cc1e30d56))) (q (q (w 0x28c0b7899d0c76 0xce419b8a79044a 0x7414c828d051e 0xd2435d82a70d4e) (w 0x29ee23881e30d66 0xe6253ec4310a15 0x18441df81c10862 0x262c1b8836b008a)) (q (w 0x201c30f867108a2 0x37431d863f133a 0xdc635386a1003a 0xf5a15fc2bf0089) (w 0xbe4147439988fe 0xce40b78370877f 0x11b414581a50176 0x1af40ef8375106a))))))) (q (q (q (q (q (q (w 0x42c084848b05aa 0x4dc14c82970192 0x1aac1538029004e 0x17c0be847103c6) (w 0xdc61a486bb0d66 0xa40858a290905 0xdc4073805f004e 0x187e1a481e30d56)) (q (w 0x1a4425084a914f1 0x56c14c86d90bb2 0x2c0048169064a 0x1acc1538371001a) (w 0x1a42338c3490d76 0x1af4338812d1332 0x1aac30f83710916 0x34005800903c6))) (q (q (w 0x6ec0b58a7a86e3 0x1acc1b886b705de 0x1a5a1b8c3490d76 0x7d423a85250726) (w 0x7844da86af098a 0xcdc13182251282 0x74004802b091a 0x1a84013800d0016)) (q (w 0x6bc53a81370d4e 0xdc436082970306 0x1acc15382ef051a 0x42a30fc3490d76) (w 0x9c19c816b14e6 0x78c35582a70052 0xd2435d82ef0d66 0x56c0be461f8c3e)))) (q (q (q (w 0x29ce05d80a88ce3 0xcda53cc1cf0a39 0x22dc0e34a7b844a 0x11d45128a7f871a) (w 0x1a8400e89b5098a 0xc945254a818d4e 0x149423a83810a3a 0x243419182849497)) (q (w 0x14940fa8a4b0976 0x183454081c10d92 0xa6414b80d7035e 0x1a4c03080270056) (w 0x4dc2468a750c3e 0x1b04006800b0012 0x1aec35982a706e2 0x2432540c6af0692))) (q (q (w 0x294c3648a4b0976 0x2a0414b81af0386 0xa9c30f86930d5e 0x2c00483490d76) (w 0x123435986c1001a 0x28fc23b461f86e2 0xa401384c51152 0x26d40d982969153)) (q (w 0x29d435386a1003a 0xdc43608621026e 0xd2435d86b3054e 0x28fc0db8296947f) (w 0x187c0ef82d51152 0x1aec15381e30d56 0x1acc1b886c10692 0x324338810a8c3f))))) (q (q (q (q (w 0x17c01480270532 0x1aac1a486bb054e 0x187e30f86b303c6 0x216a454c4550b7d) (w 0x142423a4a3f8716 0x149434b85f9052e 0x2401582d503ea 0xa9c013800d0016)) (q (w 0x131c1a486bb0d66 0xdc4360861f0db2 0x292c1b8848c9497 0x42412a825d1497) (w 0x5f4078832f0216 0x17c01480270012 0xdc430f81e30d56 0x292c0844a538692))) (q (q (w 0x9c01481650216 0x294c0ad81e30d56 0x14241c08a669497 0x17e414b84750ad2) (w 0x184525828303de 0x187c36c84c7054e 0x1aec1b886c10d66 0x59408480870692)) (q (w 0x78c35580270052 0xa9c4348a5302b6 0x56e1a486bb0d66 0x140a0f1c2a710d1) (w 0x16e419f41ef945e 0x13ec21484568693 0x16e60ba88db06e3 0xa3230fc249066d)))) (q (q (q (w 0x19440e246b38306 0x292e23c86c091b7 0x2320edc25d03b5 0xa12529c3270652) (w 0x112429f4a6784aa 0x1aea541c49f1503 0x299c0f84a85857a 0xeb45254a8783a2)) (q (w 0xa8c28f80c90702 0xc2c5164a4b82b6 0x28f419d4a2d862e 0x56c01480270542) (w 0x28b6516815a8677 0x163c29f4a3d950a 0x28f436a4a8587ee 0x28f618586928dab))) (q (q (w 0x17c3384a898bb6 0x19c625e847680bf 0x2a1a545c26512b9 0x56c03080270056) (w 0x1aac0b5893a950f 0x1adc177887f0672 0xa8442c86d90642 0xac53381f1035e)) (q (w 0x56c0308029004e 0x16cc54386970d76 0x14a400680090016 0x2a1e2d986d5150e) (w 0xc74046859f1495 0x1a7434981af063e 0x9b450986f303ce 0x2a1c34a852b0346)))))) (q (q (q (q (q (w 0x2435d815b0b66 0x292e36a800d0016 0xa4431080c11389 0x68c35386a1003a) (w 0x140c1bb89c586de 0x224434d85210d2e 0x3400580090346 0x1141c283c0950f)) (q (w 0x225c30d8a8d8c1e 0x1a9c350801d100e 0x183c30c8044951f 0x1024207836b078a) (w 0x2ec06080c3151e 0x20d4116819d08da 0x1af434b837509fe 0x2a1c35785270a46))) (q (q (w 0x1a8400e8a4b0da2 0x3400580090d76 0x6bc0fb436b8daa 0x143c06486368c33) (w 0x23231bc15b08f2 0x42407286a1863a 0xf6c22d848f00be 0xb4014802707b2)) (q (w 0x232014c47102b6 0xa8c0eb83a3063e 0x11e431b80c90d92 0xdac0ad80290702) (w 0x1a5c1c586368053 0x224435781f703a2 0x56c01380290d7a 0x24006802b06d6)))) (q (q (q (w 0xcec35540298016 0x20d423680c10516 0x1abc0fb81fb04c6 0x9c01583751122) (w 0x1a8202fc36b0d76 0xf62046c15b063e 0x1a6c046845b0742 0x2401486df00be)) (q (w 0xb4013800d0016 0x294c0ad402986d6 0x7ec13183368677 0x9c01589d90d5e) (w 0xbbc1b586a90daa 0x1aec0058009001a 0xa6014802b8d6e 0xaa350c44b07b1))) (q (q (w 0x216c36483a3011a 0x24014801b0702 0x1b22015c00d0016 0x261c2b485730a2a) (w 0xb401383d90896 0x6c12986950056 0x2c004836b0052 0xcea015c6bb001a)) (q (w 0xb1434c46af8742 0x9c35783db0916 0x2400d826d005a 0x862357c00d0016) (w 0x22c21b85430642 0x11840ad80610016 0x15242a585690d3a 0xf6422585c1130e))))) (q (q (q (q (w 0x9b4016802700c6 0x3400580090036 0x1b241d1833a804f 0x1b0401383810c6e) (w 0x1a5401586d90d5e 0x241b5802904a6 0x9e35d800d0016 0x9e013805f0d79)) (q (w 0xa622582630b9d 0x9a015c1310941 0x10344e24027945a 0x1b5447b85031122) (w 0x1a540d18a2d0d76 0xb6006800b0012 0x17e13381a103cd 0x1222030c94707ad))) (q (q (w 0x5d407f40638762 0xdd4403861b0092 0x11b4353801d06ee 0x3041df801d826e) (w 0xb4434c86d503be 0x9c0168a2d0d76 0x24006800b02b6 0x1b54060801c805b)) (q (w 0xefc06086d511ba 0x1a5200ec0c10daa 0x7436e82cd11ba 0x3400580090182) (w 0x7601386d502b6 0x1aa414f83210d25 0x1a540d182cf0d76 0x9c00e86ab05a2)))) (q (q (q (w 0x24006800b02b6 0xcee2d08a4884a7 0xe8c21f89350a5d 0x2342cf851f0a2e) (w 0x1a4c01686c9053a 0xb3c35d86a9053e 0x1aac16886950346 0x2c0ad8027003a)) (q (w 0x1b645238009001a 0x674148400984a6 0x6840cb87fc8017 0x143200ec501001b) (w 0x201a013c1b91372 0x263c3f481e70452 0x11e42188476805b 0x74013802c811b))) (q (q (w 0xf9c1ae401d801a 0x1462013c83b0722 0xdbc3fd402d8b16 0x131c279415b86ee) (w 0x94e26885f8832f 0x15a42b986f70d2d 0xdae2ce851e853b 0xa7228cc2ad0519)) (q (w 0x8cc10c429d8012 0x1a9e0a181308c6f 0xa4a355ca3308d5 0x1b6c04786a502b6) (w 0x1ade0ad85008d5f 0x1abc17685f30a92 0x128416988fc8d5f 0xb6c17781310e4a))))))))) (q (q (q (q (q (q (q (q (w 0x14c446e87190c56 0x8ac17686290206 0x1a940508291051e 0x17d4047807b00b2) (w 0x11c424784b10966 0xf5c35788850e62 0x22ec236872906ce 0x27c04c808f0d4a)) (q (w 0xe0425988850db6 0xb44483871c8d5f 0x11c441d8391091e 0xa9436d808f0d4a) (w 0x25dc12687148d77 0x1aec39684d50916 0x1f403d807f0c02 0x272430d80488d77))) (q (q (w 0x3040ba83bf01fe 0x1b0604786a50d7b 0x20ec364c391120d 0x122c168872d0e3a) (w 0x181439286c10e2a 0x1b6c04786a50d76 0x1aee15281df076e 0x15dc0e0860d13a9)) (q (w 0x23c352850b0a1e 0x1b2441d8a750db6 0x149c39a873d1076 0x1b6c04786a50a4a) (w 0x1b46004880a8d93 0x90236ac0090fed 0x2403542418012 0x1b66004880c80d7)))) (q (q (q (w 0x212a182c0090609 0x242ad47318012 0x1bde00486f68ab7 0x1c0201fc009007d) (w 0x2401e47018012 0x2160048084807b 0x20201dc0090075 0x2438640818012)) (q (w 0x1bf600486fc8e1b 0x1c42041c0090105 0x244d347118012 0x260048a1c8fef) (w 0x6bc28685690d75 0x274281819303ea 0x27c1c083d906ce 0x167428a46bb8132))) (q (q (w 0xe0435d87350206 0x215c0d7889c8d77 0xa94081859d0a2e 0x15242a081028ff7) (w 0x64c37585690a02 0x143c0d781f50a16 0x26435d87fb0e6a 0x1b2438e46bb813a)) (q (w 0x1c5424582d10e5a 0xa940ef83b70d82 0x1fee1ac84748d93 0x15023fec26b1011) (w 0xb9417184a10bfe 0x202e534871885c7 0xc5c0c981a30e3a 0xc24406c28d0682))))) (q (q (q (q (w 0x1ce4176888505c6 0x1642a4854b0be6 0xb8e04e809900b6 0xbb404e80991019) (w 0x212e40a87ba901b 0x215e0b984b309e9 0x23f622984b1032d 0x1a624a3c2a7052d)) (q (w 0x1c540088013001e 0x9401185048d33 0x182414085d4931f 0x3c00986c4934f) (w 0x145a4dcc71d0022 0x287629189c5839e 0x1512516c6170d1d 0x76c1514a33842e))) (q (q (w 0x291e18386d483b7 0x14fa524c2810b99 0x25da525c3b506c6 0x11a42558a53893e) (w 0x11d4481836706c2 0x13a403e807b00fe 0x17d4238807b00fe 0xf72481c0f7098e)) (q (w 0x131c04f809911ca 0x1c641b388de94d3 0x23941eb8525150f 0x1cd4263809f0132) (w 0x3c2481c90314d2 0x29a608981110156 0x11b405980c11211 0x3241ba809b0132)))) (q (q (q (w 0x240e49889030e52 0x1292484c57b0bf1 0x12f45294a8f825e 0x19fc22b4a538976) (w 0x4d450684569523 0x2a5609782ea9527 0xcda54bc1af03e9 0x2bc2504a998452)) (q (w 0x2a7620784689537 0x13e254fc1c3016d 0xb2448c43498692 0x3fa470c2b311c2) (w 0xfe424f49198092 0x10a421a85ba9543 0x10d621a89d69547 0x14fa4ebc0c10525))) (q (q (w 0x9943fe4aa58a92 0x1b6c04786a50ffb 0x44405580c6954f 0x26c04c80590226) (w 0x14540e8852e8157 0xccc1974aa98a3e 0x2aae03e85f500f6 0x173a556c1830a01)) (q (w 0x2abe04f809d0ab2 0x862558c3630761 0x1f402d868b025e 0x5410b81309567) (w 0x2ace03d80591566 0x7ec0fc818b0355 0x2ade1158500956b 0x230255cc555112d)))))) (q (q (q (q (q (w 0xfe40d6868b1566 0x25dc250849f025e 0x1ce42ec84bb0e42 0x1fc2eb85f90bb6) (w 0x3dc03e807b00b6 0x20d20d6caab03be 0x22d40c887290326 0xfe41b08ab30d16)) (q (w 0x1cb4250849f025e 0x12ec263872112ee 0x17e42ed87390bb2 0x6b438c81d10bae) (w 0x1f403d807f01ee 0x243c38a41ad9556 0x1cb424480c901d2 0x17e41c084bb098e))) (q (q (w 0x6b439a8aab0a16 0x1a2e25584f4835b 0x22920d6c1ad0e81 0x40a452c0c901d2) (w 0x148424648b5955e 0x11c40d68569116a 0xe0455448b59206 0x11a460c3b708ea)) (q (w 0x17c0f588070c36 0x6bc38c82c704da 0xe0428a851f0a4a 0x1a9442b88fd08ea) (w 0x131c0d68569011e 0xb2443341eb8e52 0x1cf446081eb02ea 0x6b42b484c7116a)))) (q (q (q (w 0xb120f5c7411556 0x1cf438a871904da 0x21444e8848b0a4a 0x1242162c1ad0ad2) (w 0x7ac39682c501e6 0xb4446f8718916b 0x26c04c80b30212 0xdd423683751556)) (q (w 0x22d438a80e91183 0x1cb455582c50e52 0x89c13842c583d6 0x22ec46088f2844f) (w 0x229424283a50e52 0x1d041628aab11c2 0x265a0f5c1eb0e5a 0x140c149840d05f6))) (q (q (w 0xefc38c81a311ee 0x42c08880b305a2 0x26c04c808f0d4a 0x122c4608728858b) (w 0xb12452caab01d2 0x2aac07488a511c2 0x1cd42be85730e82 0xa8a162c1ad03d6)) (q (w 0x14fc558852705b2 0x6bc2ac8aaf00fe 0xccc24283810a1e 0x1ce42b9873d0ad2) (w 0xb1455581ad0afa 0x16e2452c1eb0e6a 0x119c05f8377141a 0x140427f88af06ea))))) (q (q (q (q (w 0xb240ba808f0d4a 0x23c3528996817f 0x103c20484fa8b73 0x280c26684b8916b) (w 0x23c2ab85b90d0a 0x8bc19f48c18db6 0x22d446088e18452 0x229406480f9017e)) (q (w 0x15cc2c285830afa 0x1c540ba82c9035a 0x1d040f58735058a 0x22962668856817f) (w 0x155c2dc86850972 0x1b6c04788b511c2 0x15cc2c285830afa 0x1c540ba82c9035a))) (q (q (w 0x1d040f58735058a 0x13e450183ba8b73 0x23c45287f902ea 0x16142c185730db6) (w 0xb1438a82c9035a 0x1cd43a085b909fe 0xedc24843bb83d6 0xeec403867f08ae)) (q (w 0x15cc04786a509f2 0x22bc05f81ad0b06 0xb240ba85b90a02 0x7ac39a82c50e2a) (w 0x4e40f240bf8e82 0xce4331889704e2 0x133403c84b9067a 0x1b6c04786a5017e)))) (q (q (q (w 0x6b42c285830ae6 0x5d42dc8501115e 0x1cd416287150592 0x267a05fc74103d6) (w 0x16e427f80bf0816 0x2fe162871502ea 0x1c640f2c2c700bd 0x14241c587290a4e)) (q (w 0x5bc25c889708ea 0x1b6c04786a502e6 0x1c640f2899c858b 0x1ca422b85270cfe) (w 0x1a9423a88870a12 0xb1427c84f5011e 0x15f439c8aaf12da 0x16142b9873d0ad2))) (q (q (w 0x7ac39a81ad0b06 0x2fc39684c70e82 0xf741af837c817f 0x2cc47f8108835b) (w 0x26c04c81e58522 0xb160e882a283d7 0x7ac0c981a31015 0x1d04156809d0132)) (q (w 0x30c20686cc83d7 0xeee1488503045e 0x1a940d188f7051a 0x2fc392888d011e) (w 0x1d042dcc5db0e42 0xb4c0f5888a8d0b 0x176c39086850e32 0x23c20f5c0bf0e4a))))))) (q (q (q (q (q (q (w 0xa5c0d781f10326 0xc2c38e809d0132 0x1cd452d8a9e8d0b 0x1ca429385250e7a) (w 0x6940ce887d03ea 0x6bc2a488f10326 0x1a941a382970be6 0x1b6c04e8099011e)) (q (w 0x29ac07b80bf0e4a 0x16ea3fcc7410586 0x1a12405c44f0af2 0xbfc185871d0ff2) (w 0x1c5416180bf0e4a 0x176c390874103d6 0x2fc2dc8718817f 0x164c43640bf8e82))) (q (q (w 0x16e6155829883d7 0x1ce42a588c71201 0x14942b4859d0e32 0x1cb41d2851b0a3e) (w 0x6bc0f5873d01a2 0x7ae2dc80bf0e8a 0xc5c390895b0e49 0x16e605f87450642)) (q (w 0x1c820f5c1eb0e3a 0x2fc3a2832112b6 0x1fe645b81c48d0b 0x1154436c54b0b75) (w 0x167439e87391117 0x7ac39485690b26 0x1622446c0bf0e8a 0x248428f48a5945a)))) (q (q (q (w 0x1cf422a81af111a 0x128245ac1eb0e52 0x22de1fd84d51566 0x5b40b886e30fd1) (w 0x1b8e36d808f0d4a 0x1a9406780cb0fd5 0x1742067c6db011e 0x1b8c39285490c0e)) (q (w 0xda406780fd02ea 0xf0c1e0844d08a2 0x1c640d981b70086 0x145c1c088b50a46) (w 0x27c04e888d0a3e 0xaac0f58729035e 0x2fc3a285b90e3a 0x10c342889c8087))) (q (q (w 0x20342f940cf8592 0x221418b889c81fb 0x2fc3a280cf0e4a 0xcaa021c7410086) (w 0x6b41ef40cf8c0a 0x11d41b18a52835b 0x1ec03f872d076a 0x21f20f5c38100fa)) (q (w 0x1fc3948ab1154a 0x186c0b6891886d3 0x14040d289c9016e 0x1b6c04786a511ee) (w 0x14fa05bc0c10016 0x2dc2a48541116e 0x7ac1b483b7073a 0x93c2ba856b0e72))))) (q (q (q (q (w 0x1741c0850f0a16 0x2fc3a280f700fe 0x3f21b4c0430e6a 0x77c36087250c0a) (w 0x14fc1b083d90a56 0x2642a4854b0e72 0x1d1407b85b3013e 0x3f61db8043017e)) (q (w 0x25dc226c4ab08d5 0x1814247860109aa 0x1b041b3872507ae 0xedc07e88f709fe) (w 0x26403e807b00fe 0x2fc3a280f3013e 0x30445e80c106d2 0xda62fd85f281fb))) (q (q (w 0x1d1407b8a5d05da 0x92405b45b9817e 0x21f42dd85bd089e 0x10e02187350a1a) (w 0x15a402185490b71 0x2fc3a2888501fa 0x71428740438e82 0x3f647b8718816f)) (q (w 0x15242f982ed10fd 0x180c3a082c310fa 0x10c39e80bf0e8a 0x1c640d189d68b73) (w 0x220c2f9852705da 0x235c39c86030a92 0x3f2342c0bf0e8a 0x40c1b383df0a4e)))) (q (q (q (w 0x16e4394868509fe 0xb0c46b809f0132 0x1cf405f87450e82 0x2752021c0f70086) (w 0x14341c4861f1356 0xbb42b4888f0e4a 0x1c642f985d105a6 0x22140d2819d0a92)) (q (w 0x2ac43e88350346 0x27404786a50206 0x10c38a86db013e 0x1d1446b873901ee) (w 0x149c54345b9817e 0x27c04c83dd07ae 0x149c2a480fc87bb 0xdf42b483df0ba2))) (q (q (w 0xe040f5839d0a16 0x26402e810307ba 0x235c07b809f013a 0x1ca428380bf0e8a) (w 0x220439240fd8b72 0x1ce407e87351126 0x3f605f874511ae 0x11430d899d08d1)) (q (w 0x21f42aa88350346 0x23c3528375078a 0x3f439e84550086 0x4dc55341eb8e82) (w 0x15a417189a50b7a 0x3dc18b86010e4a 0x1d1444280fd0e7a 0x2a6c07842e3817e)))))) (q (q (q (q (q (w 0x12ec264897705c6 0x1cb404684770ce2 0x24ec08980c90916 0x10c38a809b0132) (w 0x1fc03e807b01ee 0xb8e00a80c6811b 0x7ec0f8852503ba 0x26402c82910326)) (q (w 0xf76059807d013a 0x12ac39a86af0a1d 0xa8c23581af03a2 0x2ac24581010e5a) (w 0x1d1405980430e2a 0x3dc04683dd017e 0x23605f8745110a 0x12c425586290c55))) (q (q (w 0x23c35283bf08d6 0x11a2080c137017e 0x1a9405d8a4f0d6e 0x4021dfc6db011e) (w 0x14c41df828f05de 0x16c02e85490ace 0x12ac31a43dd826e 0x152c2a9889708d2)) (q (w 0x69405d83bf02b6 0xc2428c828f05b6 0x4dc1ee85f305da 0x23c02d80590d4a) (w 0x1cf439280f70db6 0x2fc3a2888501fa 0xb4c168871d01fb 0x2360218715011a)))) (q (q (q (w 0x3f437988890e39 0x3f605f87450e4a 0xc2605f83170e89 0x146417688ad0be5) (w 0x68c07e83090e3a 0x7ac394808d0e32 0xa8a046c74101ee 0x85c2a040fd81d2)) (q (w 0x1c9436486ba83d7 0x2fc3a2808d0c0a 0xc2443087288613 0x1554403861b008a) (w 0x14c408083bf0aa6 0x10c04786a50206 0xb540ef86030e7a 0x1c941528137052a))) (q (q (w 0x2fc3a2808d0c0a 0x21f4326804487bb 0x1a941ba8455078a 0x180c39e8043011e) (w 0x23e04680bf0e8a 0x27c04c805d0359 0x6b61c7850a80bb 0x40405988ff0215)) (q (w 0x1c5404d80990a96 0x1c94301873d0086 0x2fc3a2808d0c0a 0x16e642683d68acf) (w 0x13fc08083670ad6 0x149439a8567077e 0xf74047872900ba 0x26416a81df026e))))) (q (q (q (q (w 0x1c94301873d013e 0x2fc3a2808d0c0a 0x17614a82db054a 0x1d1402e83210e39) (w 0x1bcc38c405d817e 0x27e021871505a2 0x1ca216ac1df05a9 0x2cc0858309011e)) (q (w 0xbbc0dd828f02e6 0xa6406482d50e32 0x174390809f0e3a 0x1c5404d8099054a) (w 0x23430287250086 0xa7a02ec0bf0e8a 0xa5c0d781f10326 0xacc02e809d0132))) (q (q (w 0x23430287250e82 0x792047c0bf0e8a 0xacc02187150136 0x23430287250e82) (w 0x7c40c980bf0e8a 0x27604c809d00ba 0x40c05985310201 0xa6c06481110212)) (q (w 0x10c38a809b0132 0x23c3a082b300ba 0x1814392809d035e 0x23e05f8745011a) (w 0x26c04c81a303c9 0xacc02e80430e2a 0x23430287250e82 0x23c38c80bf0e8a)))) (q (q (q (w 0x2664e38540811f 0x25dc25d892d0941 0x324070867108ee 0x1f403d805900fe) (w 0x1c54047871d01ee 0x16605f87450086 0xa8c2fd83210131 0x1cb202dc07d00b6)) (q (w 0x40c02d80e900b2 0x23c38e85e50156 0x234021871500ba 0x221a021c0bf0e8a) (w 0xa3a02cc3bd09d6 0x4c202dc0c10556 0x5bc459405d802e 0x1f6153828c80f7))) (q (q (w 0x18ba03fc0110fed 0x4437b408d8086 0x23e021800f0026 0x4c36e409990de) (w 0x26e0218011001e 0x4400780130d2d 0x2bc510409d8086 0x2ae0c68636813f)) (q (w 0x271a05fc43f1561 0x165c50e40f784ae 0x40e22487088203 0x2652085c2b90c41) (w 0x24c4f6418d8d8e 0xae601b8a2483cb 0x320adc02302b5 0x25e40bb400d8046)))))))) (q (q (q (q (q (q (q (w 0xb562a88a2682ef 0x97c03fc04300fd 0xef602581f88613 0x20b21dfc04b03f5) (w 0x9540fc43dd82ca 0x18be1d084808acf 0x180231bc2610b55 0x43a326c4dd0b46)) (q (w 0x5f40bf81470096 0x30415d88a282ff 0x10dc20984608d0b 0x1abe43e87b28d4b) (w 0x1ade07180c70225 0x26021800f0011 0x1eba35dc0c10e95 0x4c2360c7d1122e))) (q (q (w 0x51409846c9815e 0x1d8236dc4a7093e 0x105c1fe46dd8346 0x1bde06f80808dc7) (w 0x1802384c43713c9 0x12c24745998b32 0x225c52884b8891f 0x1c6641d89068e2b)) (q (w 0x15021dec5270779 0x17b436c871d841e 0x49c17547218086 0x5a40b084a08e4b) (w 0x1b260af86c88e53 0x2a2396c5251071 0x201c30880b9022e 0x641fa821a8173)))) (q (q (q (w 0x10fc1b183fa822f 0x1cd612c82188437 0x1a4a39cc2b3120d 0x10c008800f0026) (w 0x1d0613589f68e7b 0x151429f825b0431 0x1fae2ec87e08e8b 0x131c46c47f78f96)) (q (w 0xdf403481aa901b 0x1b2241cc017002a 0x210c24f884d828a 0x21be2218861894e) (w 0xa8c28d83dd0a2d 0x4c4f143dd8086 0xfb424f487f8086 0xfb6021806b0db2))) (q (q (w 0x1204244848b01dd 0x10c36a85409103 0x42e08588069107 0x10c26c84db0c45) (w 0x10c00989e08c47 0x222615d8a1e910b 0x23aa446c23d0355 0xfc28e488f85a2)) (q (w 0x1fc00780130022 0x8bc14648938086 0x228e0d28501113b 0x1b52368c0430da1) (w 0x10c12046d58086 0x1ae021806a8483 0x132416c0431059 0x10c419404d8086))))) (q (q (q (q (w 0x1b6602186d89067 0x1cc2182c0430609 0x10c2ad47318086 0x22b602189048ab7) (w 0x4a459c04312bd 0x10c00740138086 0x460218010801f 0x1c42386c0430e19)) (q (w 0x10c43b47118086 0x10e0218a4690ef 0x151412d858f10fd 0xba439a48b58a7e) (w 0x22f61158a7a916f 0x1aa460c22f1531 0x42463c3030602 0x152446242138426))) (q (q (w 0x23862a587bc91af 0x233a475c89f12b9 0x17743c748cf8956 0xadc3bb48f38bbe) (w 0xacc3a442c98592 0x1aa164c2c90e9a 0x127c093890387e2 0x148c4d349058942)) (q (w 0x22ce4598488921f 0xa1248cc5250a39 0xa160fc81f70472 0x4c00780110dbd) (w 0x442d389549243 0x3c01f492d83aa 0x1d124afc3ab075a 0x165c004499587f2)))) (q (q (q (w 0x167c004499f8b2a 0x3ac24449c78b42 0x22f413381ec93af 0x3c009869e84cf) (w 0x278e12a85d093c3 0xf724f2c3050be5 0x27b60e882cd0a46 0x18924fbc2cd0589)) (q (w 0xc7c0474a03906e 0x28361d688ad063a 0x1cb250ec3ab007d 0xe9c4594a1f83a2) (w 0xca400948b38026 0x4b404e4a21864e 0x1a544c8801a944b 0x1cf4496800f0136))) (q (q (w 0x25a419083270652 0x264642a83171442 0x22cc516c2a10a3d 0x24b44af808f010a) (w 0x17ee19383290bf6 0x275c193832912bd 0x164c4c848b3802a 0x17ee45985fb0c02)) (q (w 0xc9c04745ff8bfe 0x17ec26e84df0bfe 0x137c26e807e8bf7 0x22ce1b083d88bff) (w 0x262248cc3a51231 0x186c022492d858e 0x5cc0ba82be92bf 0x17cc46987b6857f)))))) (q (q (q (q (q (w 0xa0429181f89313 0x275e00889e09323 0x27860dc85810a19 0x3c60af80af01e1) (w 0x1ac0afc3f10e19 0x293e3f68296948f 0xa9415682a31371 0x127c1f4837c94a3)) (q (w 0x1d72529c01909b2 0x29ae44a87570bae 0x182c1a683470226 0x129417285f3018e) (w 0xf3c1e88a33002a 0xdf41b0837b00ce 0xf46529801906ce 0x1f64529c5d70fc1))) (q (q (w 0x2a1e47b876e94f7 0x1f3a54cc4c70f81 0x131c3df4a9b8bae 0x131c3dd4a9f8fbe) (w 0x2a9e46f8772954b 0x1db2554c8df0ed5 0x2aa42fc857d11be 0x64c28148df954e)) (q (w 0x136446f4aa98322 0x237e519849f0976 0x237a555c5d70fb1 0xd841bd85210a4e) (w 0xf461e8801906ce 0x1db246fc3671551 0x4c42524aa98346 0x5400c837d00ce)))) (q (q (q (w 0x561e8808906c2 0xf461e783c70901 0x1e443d0895b0ea9 0x4440a380c6955f) (w 0x5040984147821e 0xca419380109563 0x98412c85409567 0x2af652e874a9577)) (q (w 0x175c3eb4abf8f2e 0x1f6c41287de9583 0x2b1617284a49587 0x2b1e19183250021) (w 0x237a108c2110321 0x1ca4008825904ba 0xd7c1bd4015802a 0x2b4558435f878e))) (q (q (w 0x50c02e837c815b 0xc642fe85f3109e 0x177c3ed405d810e 0x175c3c941438f32) (w 0x50e0a183c78bb6 0xd84252849f00ba 0x237e30485d080bb 0x4c00786fb06f9)) (q (w 0x27bc3f9837d894a 0xd0c2f946fb86c2 0x17ca558c60911be 0x50a1a0c3470682) (w 0x1e1a02ec05d0df6 0xa643c046fb8532 0x1e9a37dc6fb0bae 0xa9e3f18785054e))))) (q (q (q (q (w 0x225c30780a308d9 0x140c16a8857033a 0x2b2601987db0f52 0x694565c137132d) (w 0x140c2eb87a309fe 0xffc564ca191592 0x20fc24283cf06fe 0x16cc27486fb0192)) (q (w 0x182c25d835f06ce 0x20c1ab85f3054e 0x129424f812f05ca 0x22c1868323063a) (w 0x1741b089ef002a 0x1bee007801a86bf 0x1bf2562cac50be5 0xf3c252812f0e02))) (q (q (w 0x1db2566c36106f6 0x175c567c7b11122 0x242a568c523154e 0x1f543db82bd1592) (w 0x1b5c3d487e10f86 0x1f3c44387bc9593 0x2b562eb8ad38f62 0xdfc1ff8ad11592)) (q (w 0x90a564c5b306ce 0xde4293806b0352 0xba417281271592 0xd5c00984a509a6) (w 0x5430485c9159a 0x17f425d835f13de 0x1741b0849f158a 0x2b142fe860a8353)))) (q (q (q (w 0xf3c38042e5893e 0x12321bdc37b0dfa 0x3c4535810d079e 0x24fc1bd801309a6) (w 0xd041a684a5025e 0xd9c0d482e50616 0x17f41af89ef002a 0x1741b0849f158a)) (q (w 0x1e4c412879480bb 0xb9615687868353 0x1e8a1a0c08b0655 0x176c3c6435f8bae) (w 0x1dec425876686f7 0x1e442b987948b93 0x212e2ed87e08dfb 0x11045474a6b8f2e))) (q (q (w 0x98429f4ac9801e 0xdf61b0837c959b 0x2b341be8103093d 0x275a081c36113de) (w 0x54081437d8bb6 0x255c007401580ba 0x151417484a48207 0x5600a805d06c2)) (q (w 0x129c0a281610261 0x516045833080bb 0x20a174c26113c5 0x2240a249578322) (w 0x278e0d88798828b 0x17600b83f900b9 0x16ba568c2b51029 0x2b5e24b853f0892))))))) (q (q (q (q (q (q (w 0x16ba56cc1650011 0x83c2a0854507ee 0x13542404adb9576 0x2b7e04f848695bb) (w 0x4a570c20f0a89 0x11a2571c32309b2 0x54572c4a906ce 0x1f442be87d6802b)) (q (w 0x15cc2b687ce95cf 0x3c0984ae795ce 0x2bae36e850295d3 0x2b2576c5db0f2d) (w 0x26bc04040ad82c6 0x127c05684a495df 0x4ac577806a815b 0x8342a24aef8242))) (q (q (w 0x2bce109854095e3 0x2bd62d481cf0a3d 0x150257bc12b0101 0x2bba57cc5a50412) (w 0x1e4257dc0870b5e 0x176c3ca4afd8bb6 0x2c0657e857315ff 0x1d22581caf900d5)) (q (w 0x1f62582c2ad0586 0x2c263cb8b078bbe 0x2c2e236813b08d1 0x19409280830431) (w 0x3c0928b02961b 0x16fc11485ba9607 0xc244ab85ae961f 0x135c25049578a82)))) (q (q (q (w 0x16fa57dc08915f6 0x26c43d24b1189d6 0x2c4e15e87a89363 0x255a540c3f71501) (w 0xfdc54149578426 0x2c560a5806a9507 0x16254cca990fc1 0x1663e184690716)) (q (w 0x23ee5668a8311f5 0x2c5e29f8acd0b5d 0x11b2108c2110021 0x284c3af4b198166) (w 0x8440e980109637 0x1114224851e83a7 0x1e040d185188423 0x151258ec7d90eda))) (q (q (w 0x174258fc4a505ce 0x14ba590c43b0892 0x1a143ab4b2395ea 0x96c28f4b258f46) (w 0x15b4462425b84ae 0x11242d648c58a96 0xdfe20f837e8b5b 0x107e2eb84c70f79)) (q (w 0x2c9e009812d094d 0x1a5c3548ad10d29 0xfcc00946958d8a 0x6540da81889653) (w 0x4c0048062832b 0x2cae05f848880c7 0x212596c00f1109 0xe741b2439b8736))))) (q (q (q (q (w 0x150412f85ae965f 0x28cc10b819107ee 0x14fc2238b169663 0x2cb2599c3f906ca) (w 0x166259acabb02d2 0x2b4443f4b3789b2 0x22164dc809d110a 0xbaa59ccac91035)) (q (w 0x4942504b3b8a76 0x2cf61568778824b 0x255c1fb8a810db5 0x2a0607580ed0076) (w 0xf3624483cd0905 0x24b43bb4a819502 0x232496c7830ebe 0xbec1494b3f8e52))) (q (q (w 0x23045654b418186 0xb0428188f7081a 0x30c1484acb8346 0xb042ab86870c52) (w 0x2d1617f85f29687 0x87c4cd86d90f26 0x2b2c3d186091686 0x68c2a48503081a)) (q (w 0x1cdc365876d11ee 0xd6a5a3c5b30bae 0x5cc27d442f885e 0xe542874b49933a) (w 0x27520dac005036a 0x23d400a4b4b899a 0x20dc0da48f586ce 0x2d3e1f88422969b)))) (q (q (q (w 0x26ea482c6d91209 0xd42874b518582 0x83c0354b53806e 0x2d5e20784fe96ab) (w 0x14325acc5f70a15 0x18c20dcc1b90b0a 0x132c2668b4b169a 0x6e45a9883f098e)) (q (w 0x2d6e22b84fa969b 0x2d625a6c3b71699 0x13343188837072a 0x140c1b784c70996) (w 0x2d4c1db8b4d0342 0x21fa0d0cb510372 0x2a1455d82eb025a 0x24141078301152a))) (q (q (w 0x176c3b041b98ab2 0x68625d81a10372 0x2a1455d8a2505d5 0x1564482820f0602) (w 0x14b425d81a115fa 0x228c5a141a1968e 0x18244f241b991ee 0x117425a8422944b)) (q (w 0x2a4a22ec55907e2 0x11ac27a84f3043e 0x23da549c4a90db2 0x25a445181a31686) (w 0x28962d98a25107e 0x160c5a6c4270a15 0x12a454984f316b3 0x20fc4b68979144a)))))) (q (q (q (q (w 0xedc2ac85310b66 0x28962ac801508ba 0x2a1455d872910fd 0x56c05089b30952) (w 0x1a1c2ab84ff0a02 0x215c15e88a30c52 0x1ab42ac85310b66 0x21fa343c7170dca)) (q (w 0x2aec18786ad801e 0x1d843438763150a 0x156451285db12da 0x10145ac8a928d0f) (w 0x2896254846909e6 0x6845a386870a59 0x68c16081b88343 0x1ccc363876b12da))) (q (q (w 0x2d1c29885b30342 0x24c04a833c8343 0x1a1e02381ec8373 0x2cba549c8f70ec1) (w 0x5bc27b4b2f87f2 0x2cb227bc7e908ae 0x29925a3c30d061e 0x20842a14a658b06)) (q (w 0xc7459683f70b1e 0x2d1c3cb4821863e 0x1f4c373878496b3 0x2d763b887a70dcf) (w 0x2cb2410c1a11042 0x2d740b4831d150a 0x68457681a11042 0x2a142ed8b589043)))) (q (q (w 0x13da410c1a11042 0x13cc40384270cfe 0x20845554b5990ae 0x49c25048218342) (w 0x20842ac8aaa96bb 0x20d434d41a18342 0x90c54a8193034e 0x2a1455d8b269043)) (q (w 0x6744ea4b2787f2 0x2d861f88a3296bf 0x90a5b1c0450789 0x2bca0d3c1a7041a) (w 0x20d8b22 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696116740),(4,113261375897751),(5,3758383124),(6,188186834760201105790816354310),(7,113261375897747),(8,113261375938718),(9,113262785314974),(10,129758010237125),(13,1080970574069645424),(14,1148594558451811162241908863297452767048679428),(19,817072466263005420091039318083),(20,8892402629997260054577),(21,67103500542394934978904210),(22,8892389116999288537254),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,130307900055741),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,13423018121),(43,15089778950057228369924),(44,9371909829040854868036),(45,4026982425),(46,8670969635271498817722),(47,292764765124894758),(48,65289410742128094160338976),(49,69521425950597087592038558),(53,13691617436),(60,14942214005766452543494),(61,1582216135617543538238702254866436),(62,35738154885156),(63,113261375971486),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,13825794206),(71,1071983718733037726),(76,8781695141206379839646),(77,927847088032825408),(78,1035941175671111782),(79,100065961246871),(83,51682885197843),(85,102266259726501),(86,990912328102264981),(91,88859848086236092325756962),(92,65299866919489788248327866863853813764),(94,32439351353369),(95,126457461932231),(99,10470203538),(103,9482774974058485629086),(109,10256632915856673923090),(110,10256777031044749778962),(119,819742003801809042),(120,117659959255191),(123,102266125508775),(126,968375087236694169),(128,132506654728361),(129,71032583247640517277892755),(133,118779765974993037913358340),(139,7637866384454172639403),(146,999920078253432979),(155,4362534941),(161,17047568570),(162,139651869786294),(163,7969822186296669520008),(169,6174670879),(173,2545817330752501710854),(175,8892402629446632841372),(187,2292145045747679641949404649414660),(190,105563922088092),(191,534850852578098393427893010582),(195,1342104577746755623),(198,569483248557709473859642834972),(202,56627667738659),(203,69825163092048),(207,32439351484457),(208,8892380108699716616319),(211,71335294173751263377039523),(212,1080992565912174650),(213,11544076450),(214,60480052387907),(216,17047027771),(218,98531254715223915645706275),(220,4362534929),(221,35738087776288),(226,10846928735012546469922),(227,10847144907794660253730),(233,8523323606392395554974),(236,819750800968704162),(237,8486331036854419472534),(238,1035927981531652258),(241,11207712823),(242,193137990638882247014594314246),(244,3758432263),(245,1071986469458370723),(247,108949605043994703552189612036),(255,6107619398),(262,72846488553443372559523998),(264,127008559980710),(265,1058459173606678686),(269,119860459299015),(275,11216124833512066236456),(280,1071986469458288813),(283,130857655943341),(288,1071985916615409820),(294,745497),(297,69826371051551),(301,127006881996971),(307,292764765124894728),(311,11215908654132681343016),(312,11216124826914795126824),(321,864788446912544936),(322,594281343638898662748470952072),(323,1080969475564880040),(334,7158066364011812626543),(335,66524816039972),(339,12886392889),(348,2089303612203088261587729672962052),(351,188186532639440180123306893316),(354,1040432681274646678),(356,864791194214801465),(357,819747501359702073),(362,876589),(369,10940022933),(370,1144014369366941753),(372,1153054011597389999),(379,1157525167309062198),(386,13691789501),(388,131405465313438),(413,1062978720179380399),(416,932350688465698974),(420,34156176217695445995421728),(429,12175256455500821782597),(431,128655746392128),(432,1663173),(436,1148549312458490044),(437,1148547113099509926),(440,101553901346193908850819104),(445,117660227461206),(446,1144027566728003643),(447,14832697541),(458,12027664488512367419458),(459,12027736546106405347394),(460,552186547448575603512116961416),(461,8080606259921722556562),(471,963883583378350274),(472,1035941177416278210),(473,1035945575865450695),(474,1035945575865442498),(477,269890273628090750554498793476),(478,72845197051658138817970329),(479,70125113957525223174865049),(483,15704998015),(484,999917328803635350),(486,1049460773398061206),(488,1049460773398061253),(494,1044962119492493478),(497,71939609554645283163668642),(502,999919526887129244),(526,130306155331784),(527,128657222787167),(535,12175278980096028401733),(538,7449796687),(550,745492),(555,12396716465226540220488),(558,8892389109850718150852),(559,114912791199944),(560,131955422773452),(561,131955422773448),(562,131955422757064),(583,977398780373835913),(598,6107537476),(604,14351918195407746891782),(615,69824827482185),(624,139652943790294),(626,9372026984762097524950),(635,4371403417024242592332005120806467001777258502),(648,126456320319590),(652,66524480462884),(679,876621),(685,132507057873052),(691,8560118008751278309512),(716,1153061708514443471),(726,9372026984762365960366),(731,1582161660512826952449269436645382),(732,65289669010055924976304231),(739,1157557611157856458),(740,8486466144293484150840),(753,1769983929903431738),(765,9408879927315576193145),(767,1148540514955804839),(774,4362534957),(775,14351864145614343290884),(776,14499438098204019703812),(777,1541621601013594069809542570573828),(778,14794631044877875544068),(779,15089787958356128956422),(780,8560118005452407636007),(782,3252489),(783,292766964886396967),(784,35737886367785),(785,1148540515224240248),(786,14610163604140780027908),(787,14794640053176776130566),(788,14942204997467551956996),(789,1819523525804507194),(790,128657222451259),(791,999917878962151625),(792,14610172612439680614406),(793,1837537924313989178),(794,1751969531393949754),(795,1080995317913796814),(796,3186967),(798,18444782921877194899467679409929060358),(800,3350807),(801,3186971),(805,109963645902920),(806,1153061708111732943),(807,3186983),(809,3252519),(811,3186987),(812,3219755),(816,3285297),(820,106663500726277),(821,3187015),(823,423388947407233093),(824,6107619350),(826,3187019),(827,3219787),(828,3318091),(830,128657491050555),(833,106663500726289),(834,4362280982),(835,79791760677940109869613080),(837,6308978720),(840,981891382267494490),(841,873800593164091450),(842,8486376072300937363602),(843,1035934577795940454),(844,927837191354384408),(845,900826588974825544),(846,1053948976305422442),(847,1144020968852832382),(848,8560194582591139020881),(849,131954281685163),(850,16107839691),(851,851282594758877330),(852,106663500726392),(853,3394511678278884966404),(854,927837192025522216),(855,131954818023532),(857,32989107249187),(859,534855083523211045912232255624),(861,102264782405653),(862,21763063082016478429577220),(864,1080990367828721734),(866,873798394140835894),(868,102265051635863),(870,188186231035255645813549957124),(872,130307900022971),(874,15906726044),(876,14832853164),(877,8191340768108593004690),(878,102265856147493),(879,963876983758012502),(881,1053963822665654466),(883,1035927977906937897),(885,1400997),(887,1058466322244468931),(889,4362559529),(891,873787398823288983),(893,72543150109230114912059504),(894,8855473085557985108026),(896,972895730032459922),(898,1085498367583789254),(900,14027415752),(902,1085498367852232860),(904,8892402629444485013660),(906,10323059660070949977251214507322943974006377725956),(908,255041944664587404360206565380),(910,1071986469458370733),(912,1071985918763294907),(914,986391685037899933),(916,14765744287),(918,1040449724912836774),(920,16175177884),(922,102266125508770),(924,20106662739861172024125383398060507140),(926,927843789497942074),(928,62129789476909),(930,8707921659766498492578),(1009,105565331071033),(1010,6715371514092491055158),(1011,972895730301067417),(1012,14462598659850004201478),(1013,17046634587),(1014,2089281327771555914135819929124868),(1015,986402131136774339),(1016,1040453574210543817),(1017,1148538865957069002),(1018,1148547112361484495),(1019,17047437432),(1020,1338772745269375909803418336673796),(1021,51682885541955),(1022,18776927656597554358921924727409786884),(1023,1062978719374139562),(1024,753689),(1025,12629004745084392912778787161330728964),(1026,62129588461606),(1027,14499483139698522718212),(1028,1582216129875072045039775274549252),(1029,69826572550223),(1030,69824827285529),(1031,60480052453449),(1032,4026990611),(1033,140203706269917),(1034,56628607377449),(1035,47832514355225),(1036,884803),(1037,999920078253678739),(1038,120960977199258),(1039,1220700),(1040,39216668218592873519706613814668902569),(1041,2089303614319446410256819423412228),(1042,7584178244),(1043,140203907727582),(1044,140203907596495),(1045,60480052191273),(1046,16040648862),(1047,1085496718316355754),(1048,1071985917487964323),(1049,1148549312122773662),(1050,598052),(1051,3252551),(1052,13221798035),(1053,6912925775),(1054,458757),(1055,5),(1056,60480052387913),(1057,1148538315932745878),(1058,986406529182982294),(1059,1058466323385409690),(1060,1144036913784996014),(1061,17046634555),(1062,121508518387863),(1063,112712828297402),(1064,1071984270166909129),(1065,1153061707843354831),(1066,1153061707843297487),(1067,6308765725),(1068,69826572509222),(1069,69826572509254),(1070,8523726927),(1071,14965932064),(1072,77077212341207866380173498),(1073,62128715800608),(1074,508967787096842272),(1075,4169464111898405830688),(1076,11207639095),(1077,130857387212871),(1078,62129789821008),(1079,631421661544606689548570247354),(1080,77380661380308926490812592),(1081,9445818460806728736944),(1082,14832672962),(1083,140202632339649),(1084,1085495069048692899),(1085,70126220762173494508462216),(1086,884809),(1087,7600842277073078861864),(1088,67103315993896003271114898),(1089,130857655681180),(1090,69520835506150346849501330),(1091,56631157776457),(1092,35738154639379),(1093,62129789821001),(1094,12684927138),(1095,65289927183393321821347976),(1096,598057),(1097,8781695141206715383966),(1098,557081),(1099,14315015698961427202052),(1100,1071983718397690025),(1101,16040386663),(1102,59927142178852),(1103,35737886392351),(1104,7584178249),(1105,458797),(1106,2555858464789129534723152861593606),(1107,51682885640271),(1108,62129789542448),(1109,47832514355231),(1110,131404995715255),(1111,292764765124861984),(1112,544965794031935510),(1113,8560226110537645736072),(1114,596758434229790089760484769832),(1115,94569476931739),(1116,35737886236692),(1117,598036),(1118,35737886367781),(1119,884813),(1120,59927746248749),(1121,62129655324720),(1122,69826572542025),(1123,13691756731),(1124,69826169856070),(1125,70730351788226115544473747),(1126,16039862342),(1127,6107619408),(1128,753737),(1129,1810505),(1130,508967238280683561),(1131,130299712094281),(1132,51682885427225),(1133,14462490573459618586658),(1134,3758432276),(1135,8892402629995650359472),(1136,1053959968133062742),(1137,69825095802905),(1138,13355434071),(1139,60480052191267),(1140,51683220758549),(1141,18776988476588964329739275849256976388),(1142,60480052076579),(1143,62128715956297),(1144,3758391321),(1145,14631256171),(1146,15638159557),(1147,884777),(1148,62129588461638),(1149,628946084214071732561180844234),(1150,69826572378189),(1151,10133897271),(1152,7584178212),(1153,1058466322579816604),(1154,1058467972921122988),(1155,2089303614319446414769214673960964),(1156,69826572435503),(1157,463922444504735766),(1158,140203907670238),(1159,8892393620047616549033),(1160,508966136890007593),(1161,7969822190145161461852),(1162,5369307206),(1163,7583899718),(1164,8781690628810659405990),(1165,1153061708111864030),(1166,1810457),(1167,8120623126),(1168,963883581633183830),(1169,999917324843491401),(1170,10134429751),(1171,7583670308),(1172,62129319895113),(1173,131957302050973),(1174,72542633546349554229018678),(1175,2679089),(1176,8523538454),(1177,1058459725174702275),(1178,132507124981962),(1179,455613017697830243396192403493),(1180,2271830445472209030955562512285702),(1181,60755311598650549368701076),(1182,1071983718196175011),(1183,1269909),(1184,30790016966703),(1185,61026653888559),(1186,499956188252143671),(1187,4362526758),(1188,8744815157811736830106),(1189,65289410679062857581273236),(1190,1062978720179642575),(1191,9445818463007429746864),(1192,9445818460807802511536),(1193,77378373745326615895974041),(1194,1071983719337287846),(1195,345766766418777594156069624331283289325714),(1196,65289410679062857581273238),(1197,4362559513),(1198,279798931323641768027426439172),(1199,215506963595273),(1200,139652608213087),(1201,119861129764959),(1202,14631256191),(1203,100066833408057),(1204,105564391546937),(1205,3758432281),(1206,77),(1207,753693),(1208,1541621599501957116888347532460036),(1209,139652607492155),(1210,7181017129),(1211,981897980142665818),(1212,770065),(1213,13422698503),(1214,114912656949447),(1215,8855256872091726307353),(1216,62126769537065),(1217,35737819226150),(1218,1080992566852010065),(1219,508967236401635369),(1220,9445877009800437923966),(1221,6308864073),(1222,35738087784468),(1223,884741),(1224,72846303896839356083912840),(1225,999917878961954969),(1226,71335294313373298058428578),(1227,277331515939561721611654660100),(1228,745545),(1229,66524413272105),(1230,1769965783800217604),(1231,1085498917339250839),(1232,1085496718383702214),(1233,7248314409),(1234,7584202829),(1235,8892393620597372362921),(1236,3959881757),(1237,35738154893343),(1238,35738087784479),(1239,1071986469458256035),(1240,8855473088856519991360),(1241,753683),(1242,1582141852867883077534492548710404),(1243,1582141852867735494570305571045380),(1244,927841590474686518),(1245,3758432273),(1246,1040449724912705686),(1247,1040449724912951449),(1248,66524816039977),(1249,982955523689030385706866073624),(1250,1071984270166581417),(1251,1076489519061254295),(1252,1769938844490268676),(1253,1071983719337238694),(1254,1040453574143320214),(1255,125236871932964048252693018098949920178180),(1256,1085498367583903945),(1257,4899520520),(1258,193132550398911508487291846660),(1259,1144027566728003710),(1260,8120664105),(1261,87045869101541682988679192),(1262,77380144848956864553558189),(1263,51682885148691),(1264,58830784684073),(1265,139650460352638),(1266,1153051261744545985),(1267,12885368873),(1268,1071983718196240559),(1269,6308864032),(1270,1085494516742807721),(1271,120960977551519),(1272,130857386434599),(1273,62128715800605),(1274,29),(1275,1040437629076971670),(1276,1053947873505157184),(1277,62126769528873),(1278,9482698439805539934410),(1279,91817744670823),(1280,10256777031044749778965),(1281,12064512921968861904900),(1282,62129789575237),(1283,122060489179163),(1284,8855509139098915356840),(1285,7583932457),(1286,1040449724778766519),(1287,712711),(1288,7584202769),(1289,7584178217),(1290,1342130966160039973),(1291,77380144857966262831554733),(1292,13422329873),(1293,1085496718383702182),(1294,1040449724778561682),(1295,1040449724912951465),(1296,140201558565047),(1297,139653681234011),(1298,4482954778531753467612179084738564),(1299,884781),(1300,122608432717980),(1301,864793395251757211),(1302,1071983718196240535),(1303,170849024859902946555495235588),(1304,170849024859871421358103642116),(1305,1062978718233223331),(1306,14647174204573161676866),(1307,598041),(1308,4169256925423215099940),(1309,873790697559441476),(1310,7158205995943575306298),(1311,572019281995948105),(1312,59929558188052),(1313,1085496718316462281),(1314,51131921661988),(1315,8892402629446632571036),(1316,77380144857966264442167465),(1317,71939794188745597435625671),(1318,508957341535363145),(1319,2089281327771592879681561386156036),(1320,62266099924775463050747961),(1321,17046634603),(1322,999917328266371222),(1323,499741),(1324,663629),(1325,8523751503),(1326,8120664089),(1327,140753327849533),(1328,140203706269889),(1329,51682885427231),(1330,69825901289551),(1331,131954281685164),(1332,534854781291855223646099546248),(1333,17047175288),(1334,2089320948200522271119745751318532),(1335,50033617985561),(1336,30788473266184),(1337,1745010707),(1338,47833118335007),(1339,4362526742),(1340,8781695141206178521257),(1341,17047568504),(1342,60480052518991),(1343,138849662660683214131357996978021152636932),(1344,190087290087977063820275954410536993547915460468990116),(1345,1062978719441445071),(1346,1085497268340744399),(1347,131952670539884),(1348,7158205995943575306367),(1349,2292112851145855537342398836293636),(1350,529523229542110100347889260093698155266052),(1351,990912328102273171),(1352,14462751801482010001480),(1353,102265856557114),(1354,986391685037899923),(1355,8560081976655388672039),(1356,139652339007583),(1357,128658296528998),(1358,7315497028),(1359,1144046261109653599),(1360,1058467972988494019),(1361,62129655504975),(1362,1035945570563047519),(1363,139649252048964),(1364,128654135607333),(1365,15704514680),(1366,7248076835),(1367,1035933479894974566),(1368,8892402629996455788737),(1369,140201558466723),(1370,8560118009301235474568),(1371,7248257069),(1372,117269973957713831009583108),(1373,15839617199),(1374,837753101695287354),(1375,102264782422074),(1376,131957099847792),(1377,1144046262451945540),(1378,9445795936212327415995),(1379,140201558499491),(1380,67405731997299143102152851),(1381,36574138591432340855193604),(1382,129758144315567),(1383,128656283598954),(1384,66527366144041),(1385,8634112172071532183646),(1386,8634112172071532355678),(1387,5152326321881675633142842877763758),(1388,13825851543),(1389,628946084214071732561113473197),(1390,1148538315999994054),(1391,67103352950434545473380504),(1392,1062978718233223341),(1393,9408843900718385946782),(1394,1810629),(1395,1080992568865448047),(1396,7600896323567142273179),(1397,102265856229434),(1398,12483289208),(1399,589330793994154389098380648603),(1400,1062978718233108643),(1401,8781713157804248031390),(1402,1148544911861473449),(1403,986394981894971547),(1404,1148547663123570861),(1405,345766766418777594156586245783378139299999),(1406,126456320483430),(1407,131953878622320),(1408,1080990366889402479),(1409,5172598827662191161713734290989203),(1410,100065759666233),(1411,15704457275),(1412,15704998008),(1413,557085),(1414,66195846798365096429199515),(1415,62129789599789),(1416,508967237408497712),(1417,1144019866925080633),(1418,66498447197157976790220948),(1419,76775645045663053291045066),(1420,1220676),(1421,819747498742341686),(1422,1053942379637981244),(1423,71335294317890092899213499),(1424,9445818463006825767088),(1425,77077876487053710666023087),(1426,1053947876122378262),(1427,72846488553452171605598395),(1428,986399931912011934),(1429,8486502191234794717334),(1430,113261375897720),(1431,8670956121172873871555),(1432,5152326321881675633140641572356259),(1433,628946084214071732561113546947),(1434,1062978719642665080),(1435,1153061708514418895),(1436,8117553783566612283539),(1437,8744815148463807750298),(1438,900819989152989241),(1439,120960977584295),(1440,35737886294045),(1441,20106845336025429467293531609883607044),(1442,1153051261744455867),(1443,113262651203704),(1444,118779913548947276924321796),(1445,2576101251846977147210658308210692),(1446,60480052404303),(1447,71335294317890093301997764),(1448,8120508433),(1449,843783),(1450,1058458075168858268),(1451,6241755204),(1452,1248969692575340761729499006143542382259388420),(1453,101553901332675413387313184),(1454,999920078253678749),(1455,193132550398925019286173958148),(1456,8707921669113622519971),(1457,9740241199025571037208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2167789,get4 s2167789 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2167789 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x424cac0191329 0xff2106ca85041a 0x69c3544b65810a 0x24525b3c20f152a) (w 0xd72215c4330856 0xc2c3cd4b69870a 0x20825b5c2bd167a 0x2414180827d041e)) (q (w 0x265a410c559164e 0x2c2c2078b6d845a 0xdd441a88d110fa 0x176c5b7c78b0e3e) (w 0x14c42d9883f1042 0x2c2c5b64b718976 0x2dc62938b7096e7 0x2dd617782bd066d))) (q (q (w 0x1e2a5b8cb710341 0x2de62ed8b7791a2 0x20825bdc8870d35 0x262c5b948218a4e) (w 0x2dce1ba887d106a 0x25e42ed88210f16 0x149c29885b3107e 0x2de2410cb710342)) (q (w 0x12a436c849715c2 0x231c2f94b798ab2 0x1fa4138889e96fb 0x228c09b88070cbe) (w 0x2db25b5cb6b0f36 0x234443e88350966 0x117c5588b6a96db 0x15642d9853f07ee)))) (q (q (q (w 0x2ac4033815e9563 0x17e42b485830b0a 0x14c42d9896d16da 0x2de45a98979107e) (w 0x176c35a8b6e82bf 0x149c0ef85b302be 0x16cc5b9415f8a62 0x1ebc36387330a62)) (q (w 0x2b820afc52702be 0x2082558c6d9092e 0x57e5b881a102be 0x20842ac8a851669) (w 0x175c3d8415f82be 0x2b8630d8b629043 0x265a59ac8d11041 0x8b459a84b30962))) (q (q (w 0x20fc39b883510fa 0x149c2d988210bae 0x27920afc1a102be 0x2ba20d0c55907e2) (w 0x27bc58f8acd060e 0x2a140d085f3094a 0x2d7439841a18ab2 0x83c17549e58be6)) (q (w 0x49c2ad820c966b 0x1a7c10b82eb02c2 0x1dca5b5c81b1542 0xa343db81a30a4e) (w 0x1a7a5b7cb1311a2 0x2cd424d812f15e2 0x15645b58b270db2 0x142c2188b588937))))) (q (q (q (q (w 0x13240da4b278afe 0x19ac307867f09ee 0x2d0444b8807003a 0x68c4f0836f164e) (w 0x1edc2938773154e 0x2c4c00ec9b311a2 0x12a436c821f0a9e 0x1c3c36b87430b66)) (q (w 0x1f6c3d487d50fc2 0x16cc00e41b582be 0xb5438786d70e86 0x291200ec7db0a9e) (w 0x13de3b98aa70346 0x127c30783e116d1 0x20d40ce846d0176 0x13dc29387b706ea))) (q (q (w 0x153c00e84b3112e 0xb5438786d70e86 0x6d45898b418fb6 0x1ea43f087d50936) (w 0xbbc5b741b582be 0x2d6a24dc7990f52 0x201c25c867f02de 0x12a424d4b5b912e)) (q (w 0x2c325b4c15f0fc2 0x150457786c90426 0xdd402c85c50912 0xfc43db80bf0be6) (w 0x149c2ac8aa1150a 0x127c58989e31682 0x1f540da8b690942 0x1660af87a90fc2)))) (q (q (q (w 0x1f845898b410f51 0x1b6440d869f16c2 0x158c181830107da 0x1640af87d5118e) (w 0x126c2588b6c836b 0x1d0c2d981430a62 0x1dcc29387b70dae 0x6d417687e113b2)) (q (w 0x1e1a02cc15f00b2 0x6d63b987d5102a 0x200c5a182010329 0x6d41858799033e) (w 0x23dc281837706de 0x1dcc0cac1a30582 0x1c3c36b87430b66 0x57c3f080590faa))) (q (q (w 0xbfc46989e4833f 0x17b44c441b58c12 0x1cc2100c6090be2 0x18242f9835502f6) (w 0x8040d0814287db 0x67c29387b7036a 0x1660af80590c12 0x1dcc16384f70039)) (q (w 0x18845a1401d8fc2 0x23dc206801d0a62 0x1d0c2d98aa70346 0x1dcc16387d50dae) (w 0x6540af87a90fc2 0x1b5c3a185b30ee6 0x57c3ea87e10e1e 0x65644387c2803b)))))) (q (q (q (q (q (w 0x11b405d80c11519 0x225c312861d033a 0x21f442b898b045a 0x1b5c3a18375106a) (w 0x16425d87d50e1e 0x7429387b703be 0x1f520cfc15f0f52 0x2db20cac7b7032a)) (q (w 0x164446f41b58bbe 0xffc2a7845f0fb6 0x16cc43e8549036a 0x1e643db86d70e86) (w 0x134c26b89d7061a 0x149c0cf8281032a 0x57c02c84bb003a 0x1662ed874a803b))) (q (q (w 0x2d2a0afc6eb03e1 0x2aec2d7419594b6 0x1bac44185450886 0x7436c8561096e) (w 0x1b642b08ada833f 0x8062b98afc836b 0x220c2a284430b5d 0x9ce2b086a304e6)) (q (w 0x2a042868aa50bf1 0x6bc12b81dd15ae 0x158400a8b330a52 0x126e00e81b50db2) (w 0x239c2fc81c30329 0x1bb43c887750a1a 0x20f40caca110bb6 0x126c0f882a505a2)))) (q (q (q (w 0x80413981a70486 0x14ac02581b515fe 0x158410f84b70a52 0x8060cf801d0db2) (w 0x7c457f89ff15f9 0x2c040ca42738096 0x9cc15282d1107a 0x804180823b15fe)) (q (w 0x14ac36c821f033e 0x26320cac01d0a52 0x23d42dc419f857a 0x16ec22582018ae6) (w 0x2524392423b8ae6 0x35448f4273824e 0x183c25c81c5072a 0xd6444b864f0cd6))) (q (q (w 0x9242028aad084e 0x2d4c42c885b044a 0x13fc50885bd0b76 0x77c2b985010046) (w 0x7429483b70a56 0x4cc1398aff15fa 0x182c2f985490daa 0x2bfa24dc195003a)) (q (w 0xfc446344f78da2 0x7427b88fb15fe 0x17e227bc49b032a 0x17163c68563898e) (w 0x12c10085db0916 0xfc44638afd0ae6 0x14a429588fb0d4a 0x7427b849b032a))))) (q (q (q (q (w 0x2cb20cac49b0bde 0x6d4576449b9576 0x2bb227bc01d0be6 0x13dc36a84b704e6) (w 0x188600e81950c16 0x2a3c1e583650d51 0x12d41f88b61169e 0x1b441e5c015118e)) (q (w 0x14a40ca862115da 0x65c3de4195803a 0x112c230843b0c5e 0x188611d82010a96) (w 0x175c317c5630f79 0x2b9c31088038916 0x56a310cac10096 0x26cc4128501026e))) (q (q (w 0x1e843e782bd0a96 0x12d431087330dfe 0x188656085f30952 0x12c401c8030475) (w 0x182c310854915ce 0x14ac29481951582 0x18860ca8a9b003a 0x200c463854b0f25)) (q (w 0x1a945624803896a 0x122c31749498402 0x2b9c02587931292 0x2b042ed88030bae) (w 0x14a40ca804b15ce 0x7430586210a56 0x65454d86210bde 0x24e20cac1951556)))) (q (q (q (w 0x13d427d8377099a 0x444059816b08de 0x38c00d446f821e 0x32449887bf165e) (w 0x15844d7801508de 0x1cec1db84a90db2 0x9d4007446f8e0e 0x6bc10981f10036)) (q (w 0xe04525850f15f6 0x1a941f886eb07ae 0x2ccc47d85411506 0x247c3c145ef802a) (w 0x32449887bf111e 0x17bc36a817b0222 0x15a4169804b08de 0x1bea237c5850b06))) (q (q (w 0x1bac55d8b31061e 0x17be59985411506 0x56c40380d50fd1 0x140427f8133034a) (w 0x1e542f785490daa 0x28944b689310bb6 0xf3c2458a9f0f7e 0x15a42c1858508de)) (q (w 0x1c1c367873b076e 0x118421e854288df 0x7c41eb86eb0d4a 0x143428581af0702) (w 0x17be25a86d904f6 0x17bc47d86a50b71 0x211c23045b9802a 0x24c41c087bf07ae))))))) (q (q (q (q (q (q (w 0x50406488f50a16 0x1b540bd81130222 0xb4c02585b90abe 0xc2c3c145b988de) (w 0x176c3ca850d1046 0x11dc28583910726 0x16e42458a9f0f7e 0x11be367873b08de)) (q (w 0x108c2dcc459162d 0x6542378ac08bdf 0x11be00e852b0a52 0x7c421e86eb0a85) (w 0x8040d786a508c2 0x1b642b0827b10b2 0x654169804b096a 0x11bc00e852b0a52))) (q (q (w 0xf5c1c0885a8c43 0x12c00a88fb0d4a 0x11bc00e852b0a52 0xd841cc46218c42) (w 0x211c23084a50942 0x18842a4823a8733 0x7429585290096 0x4d40bb462188de)) (q (w 0x131c498846b09ea 0x1b7c54a837a9007 0x1bac3ff880306f7 0x158413d81a703e2) (w 0x3cc25486d9043e 0xdea36fc2d30666 0x69c0f886eb0ac6 0xdee2b982d304f6)))) (q (q (q (w 0x158e0d5834b03e1 0x24e62a082610b5d 0x48425084bb0bf1 0x1ac2b189390426) (w 0x6bc2b982d306f6 0x2ccc54185f310b2 0x24dc2804121969e 0x1b7c09042138ae6)) (q (w 0x48642c81af107e 0x48418284b5169d 0x21640d782130a92 0x18841e983cf0916) (w 0x14a40ca82d30096 0x486237801d0a56 0x9bc279899d0cbd 0x12042df84bb0492))) (q (q (w 0x216c10083810896 0x155441f8a1110b2 0x15cc19981df0476 0x18ba100c04b0916) (w 0x21640d782130a96 0x654169804b0402 0x15cc00e852b0a52 0x43a090c12108de)) (q (w 0x69c34b80e3103e 0x12d436c830504f6 0x272100c2d30952 0x2a0c1f88afb1576) (w 0x1b24087421391f6 0xc1c1f884a5015a 0x84a056c2ff060a 0x12c00a8b2f0402))))) (q (q (q (q (w 0x4440a083988403 0x1b5425b817b0226 0x12c10081418abe 0x87c401420185a6) (w 0x84e36384a90db2 0x4441c0816b00c1 0x23d423b80c908ea 0x12c1008aa50f76)) (q (w 0xc3c04e406185a6 0x4465418afd1576 0x56c18580d70efd 0x1ccc2ed85010f22) (w 0x24ec059846d0dfe 0x152436a813302f6 0x11dc10980c90222 0x1842458aa50f76))) (q (q (w 0x1f44169833301e6 0x14a40ca81211536 0x2bb2030c01d0a56 0x1b64182827b16ce) (w 0x126a088cb2f096a 0x23ec54183f115f6 0x18400a8111165e 0x742958529032a)) (q (w 0xb4c025848b0282 0x742958529032a 0x28cc59986a88223 0x2ccc5b34121951e) (w 0x50617f86d904f6 0x50409083f7168d 0x14ac00a85db0f2e 0x35c4984141803a)))) (q (q (q (w 0x13fc100c50102b6 0x176c3cb830b0f0a 0x5042a486d50266 0x1c2c0ca81110f82) (w 0x772088c0610e7e 0x2aaa0a0c257031e 0x162030c0610222 0x18400e81b51002)) (q (w 0x83c54a40598952 0x656161874a8223 0x1a94230843d0a7d 0x231c2ed8abc8427) (w 0xbb447d83f10477 0x164030860b0be6 0xe42b14257803a 0x23456d80111672))) (q (q (w 0xc142f98abb068e 0xe6655d873c86f7 0x2bec541837b0bb6 0x23ea21ec015165e) (w 0x95c21e846f87e2 0x16400e85290a56 0x17cc176823a84af 0x16e45a7423b8c16)) (q (w 0x8ee11d843d87e2 0xdee541830f06f5 0x2bfc2b985db0b89 0x95c11d8b3306f6) (w 0x14ac030801500b2 0x16421e801d0a52 0x8ee00a801d0a52 0x27212bc91d0ea9)))))) (q (q (q (q (q (w 0x95c55d87291506 0x1d5a11dc0610476 0x10f640082578bae 0x126e11d80610952) (w 0x182c52f8a5d04ad 0x297445186cc8ac7 0x269421e84b30bb6 0x284441f87570586)) (q (w 0x158c19985d715ce 0x7411d849b1582 0x158421e423b80c2 0x9ca24dc4a90db2) (w 0x1b5457f82738da2 0x74030823b0936 0xe5410081c48ac3 0x18a41ac86730caa))) (q (q (w 0x694124844f00ae 0x2d4c42d8859033a 0x28442de85bb140a 0x15cc41f850109fe) (w 0x1b5409985610403 0xedc11d854903be 0x158600e852b0a52 0x77c10084b30879)) (q (w 0x8ec2a485611582 0x14ac29483b700c2 0x9cc3c84201803a 0x18424d86d50bb6) (w 0x80454d82010476 0xf3424c80b080c3 0xf2c576420181d6 0x184294860b09ee)))) (q (q (q (w 0xfc41bd423b803a 0x4841fc812106f7 0x14040ad84fe8243 0x1640908aec8797) (w 0x7429580150476 0x12dc139405980c2 0x16457681218daa 0x1660308aab00c2)) (q (w 0x186599837b11f5 0xa7c11dc15b08d1 0x6d44d987991352 0x6d638787430952) (w 0x1f0c1c0848b07ad 0x19d4307802706ba 0xf2c0ce8553112e 0xa7c05d88a302b6))) (q (q (w 0x231c3cc828f1352 0x23ec1f086a507e2 0x124c0da85f305da 0x14c438786d70e86) (w 0x6d602587df0faa 0x77c0da86bd0eb9 0x6d636b8743076e 0xa3c139c0bb02b5)) (q (w 0x13fc099879905de 0x152436a81210a02 0x1d0c58988f5036a 0x1f0a0dac7a90e1e) (w 0xb44245878714ea 0x1d7402581f107ae 0xedc0ef89d50d7a 0xe0438786d70e86))))) (q (q (q (q (w 0x16f447c826304ca 0x6940d7844b089e 0x16ec1b38193033a 0x2c4c41285010a1a) (w 0x6d43ed854b0ad6 0x14a429587a90c16 0x1f5400e87df0fc2 0x1ffc34f41b580b2)) (q (w 0x24ea088c20f0222 0x1ffc34f80e1069a 0x7040f887870dd6 0xb743078189035e) (w 0x1b5c281828d06de 0xb76169804b0e1e 0x2cc16e84fd08d1 0xf2c2a98a41112e))) (q (q (w 0x1c3c36b87431352 0x80434f437b9366 0x54c3f44201965e 0x11da0a9c5770b6a) (w 0x6fc286417782ee 0x54c30787e9087b 0xf2c40388970992 0x1f0c41d817712da)) (q (w 0xdbc05980c30402 0xdec172846908d6 0xccc38786d70e86 0x12a44d980f3002a) (w 0x8dc44d82a282a7 0xcc434f83f701c2 0x5e455d8b3313ae 0x4443cc815306aa)))) (q (q (q (w 0xc1410f827b034e 0x1f7c3ea84b50db2 0x11b2088c2d3002a 0x806148815389fa) (w 0x1a7c25281a71205 0x5ec1a980e30d92 0x122c0568113021e 0x2b6169804b165e)) (q (w 0x674013c0270c1d 0x69c1bd82dd08ce 0x14c4387849304f6 0x1b5c4d488970cea) (w 0x2ec05988a30e86 0x39455d800885bb 0x5ec084814b01e2 0x2a0c1f882dd00d6))) (q (q (w 0x12c3ef87d511f6 0xb763e180b305a6 0x2d3c1bdc3d30225 0x2b416e830506a2) (w 0x1f7c2a982010166 0x444169804b002a 0x1c643c340ad8f32 0x255c24583150f86)) (q (w 0x2ccc54181470d3e 0xa3c16f8a730192 0x64c1b782730142 0x2b428084ff0796) (w 0x1c3c36b87431352 0xb4c02580150faa 0x275a056c7990222 0xb9454183151576)))))))) (q (q (q (q (q (q (q (w 0xc12056c111015a 0x18405685f308de 0x74294852b0222 0x540da80590fc2) (w 0x44648e875c815b 0x1a7c3e18afb12ad 0x8041e580a1019a 0x23ec02483f101f6)) (q (w 0x64c30d8b331506 0x2f417a88f11392 0x4440308799051e 0x2b43ae80c10586) (w 0x14a41db852b03be 0x1f8438786d70e86 0x5402c81b5003a 0x143412485bc80c3))) (q (q (w 0x122c0a340ad8aee 0x2da05ec04b05a6 0x29cc06a80d3072a 0x17042ba895d0232) (w 0x18cc056826f0b7a 0x15c328865f0cda 0xf2c1bb836f100e 0x14040ce81a509fe)) (q (w 0x1842a486d50266 0x14ac0ef84930a62 0x1b5c3a18529076e 0x1f5400e87df0e1e) (w 0x1860da833300b2 0x197c307899d1365 0x89413781830cba 0x2b0c2de880506de)))) (q (q (q (w 0x1b5c3a18901015a 0x1f6c2b5854b0e1e 0x6d419980610fbe 0x1643ea852b03be) (w 0x22dc253401d803a 0x38c01d40598bfa 0x2de26a860080c3 0x3c4908b7b0139)) (q (w 0x180459b84bb15c6 0x1a52066c325016e 0x163438e4111801e 0x1bcc45a4147803a) (w 0x2b3404d800f0e7a 0x17cc11a8240836b 0x180426d81b5092e 0x1940a38603166e))) (q (q (w 0x2df20a3c01d0b1a 0x74301845d0db2 0x560a3852d002a 0x1504394820d0e69) (w 0x16340a380150db2 0xc4400e4015803a 0xc640098110828f 0x83450b845b062e)) (q (w 0x6d62c686070636 0xc5c59b83190221 0xc6c10681b5132a 0x14b400a81470c0e) (w 0x8340664015803a 0x180c2c68323064a 0x44600a8527003a 0x18020a3c6030039))))) (q (q (q (q (w 0x117c2e841b58b1a 0xb7636c84b504fa 0x17cc2a082350e69 0x180426d820d05ba) (w 0x742c68147166e 0x5608880150a4e 0x52088cb0d0261 0xf3459540158ab2)) (q (w 0x8d62338502841b 0x5940b0820d094d 0x166c031820d89aa 0x18e26a80b7166e) (w 0x2ddc2ef88d10f61 0x1ca459483fc85bb 0x166c2f9884f093e 0xb7e59b86010b86))) (q (q (w 0x5416f84a905b9 0x1a6a16ec01d028e 0x3c0098921101e 0x15a42cd809d0022) (w 0x1e34443878a85eb 0xa7a1a8c5df0f22 0xd44569445d8d56 0x18c16e84bb06a3)) (q (w 0xb7600e8147002a 0xf3459b859b15b1 0x23b44da446f816e 0x4dc0a6883b13c2) (w 0x1e243c6873d0ec2 0x1bb43c8871f0f26 0x1db224cc9690d6a 0x126e2ef87a30de6)))) (q (q (q (w 0x18042b4859b0932 0xb7c36c821f0a4e 0x20a416e846f002a 0x1db216fc01d028e) (w 0x12662ef87a31382 0x278446e846716b5 0x215c2a7883b0aa2 0x1e34549876115d6)) (q (w 0x1bb43c887930f12 0x12644b489790d6a 0xb7c25d84d50b66 0x5416e83b70a4e) (w 0x11bc03142dd803a 0x13ac234406389aa 0x2b4c1c58375122a 0xb7e3e787b10f7a))) (q (q (w 0xc9459b82f50c01 0x740a3806305ba 0x2cdc007888488df 0x741918321064a) (w 0xb740a3846f0a4e 0xc8c00880cc88df 0x136403182dd05ea 0x740a3846f09b6)) (q (w 0x1e8c565876c819b 0x2d6a17ac9790d96 0x215c4f08975164e 0x1be43ce87670a9e) (w 0x201a24cc7bb0d7e 0x4d422b867f05aa 0x11ac41d84f509e6 0x13de41f89790a9e)))))) (q (q (q (q (q (w 0x153c1228b5908e9 0x1bfc3d0809d05aa 0x25e424c883f09ee 0x68c5228a3a8933) (w 0x2b24008801310fe 0x136424c84a90646 0x12ec17a896909b6 0x3341db85270b66)) (q (w 0x18c16e801508de 0x2d0a066c01d028e 0x1db447b81a31336 0xb7c3c9852712da) (w 0x51e2d987370d96 0x1cf216ec5df0f19 0xc6418d82df8bbe 0x18c00a8b37028e))) (q (q (w 0xc4400e80cd0c0e 0x2cb200ac01d019a 0xca41938063966e 0x51e2ad8a84819b) (w 0x2c240dac6030369 0x156455d42f5803a 0x12663118b0708df 0x5400e879705ea)) (q (w 0x13de0da8b0685eb 0x180c191832500c5 0x5600e801505ea 0x17243b382b50ef5) (w 0xad61f4806a80c7 0x5660ac813f15d1 0xbd61b782ad120d 0x155428082250b79)))) (q (q (q (w 0x21bc00440b98172 0x98410683cd105a 0x2e605c87e8841b 0x2b7211bc3f7046d) (w 0x105c25043e98742 0x14b605788cb094e 0x16aa2a8c44710dd 0x1e8a2adc089010e)) (q (w 0x15863eb876d130e 0x1a0c01786690d55 0x26d22b1c29f08d2 0x20ec17a45ab84ca) (w 0x22fa2dcc79d08d2 0x18a432e82710aa6 0x614102865b0cae 0xce414782e1026a))) (q (q (w 0x22f40dc8b7505de 0x1dda0c2c83d053e 0x1e8437887230b72 0x61412382e0840b) (w 0x2d5a0c2c2ef16ea 0x2bcc08842478816 0x1ca42a083f11606 0x27f42508aa10fea)) (q (w 0x7430085e70bca 0x16e640087488223 0x7f429e8a0705c1 0xa7c13181930486) (w 0x1cf22e1cb7505de 0x2acc007809b0ac6 0x10c427945638652 0x70c28589d5089e))))) (q (q (q (q (w 0x1dd40a6850d0382 0x1e443ca871f0e7a 0x10c62b486b50dda 0x10c441e85c30409) (w 0x83402e85630fc6 0x1b642f685f1043e 0x168c00a85290952 0xda2102c01d0b4a)) (q (w 0x14e4394800f0d4e 0x168c10284a1093e 0x81600e81110b4a 0x26a406c883b1369) (w 0x239c0e1891f1146 0x1a0c01786690a1a 0x1cf449089b914a2 0x440098009013a))) (q (q (w 0x83418d8309001e 0x168c2d28205062e 0x14a400e81110ad2 0xdbc3fc4205802a) (w 0x11a40ce850d1366 0x15ac2a58901015a 0x1bb43c887950f26 0x2dd43d143698d6a)) (q (w 0xfcc09884a68863 0x24021f9c089002e 0x1c7c3c985638d56 0x170e01286ed0f2a) (w 0x177c09a870304e5 0xce40dc829f051e 0x1c8c2b187a28b93 0xd022b1c7a50de2)))) (q (q (q (w 0xbbc2e443418112 0x172401285628b93 0x1e8a2b1c4690fc6 0x11da0c2c5df030a) (w 0x20ec4ea88230992 0x15ac47380ad100a 0x1dd43c6854b06de 0x1e443ca871f0f26)) (q (w 0x1efa2e4c0250dda 0x14da2f8c7bb0ad6 0x24042b585c90446 0x1e543c9854b104a) (w 0xacc3c042238f22 0x24043ca45c98f46 0xa7c48087a48c43 0x6440c98b250c42))) (q (q (w 0x1b2401d8065043a 0x3a406480eb0542 0x67446d4191879a 0x2404402899d015a) (w 0x1e4c1b4854b05aa 0x1ad43c887950e3e 0x9944d68b5e843b 0xaf414f860d1076)) (q (w 0x1b2c3d187bd0862 0x1f5c3e787370e06 0x64410e82a18bbe 0x14a414a83271652) (w 0x5429581df040a 0x127c25087290c0a 0x64600e86010bce 0x19c440839d07f9))))))) (q (q (q (q (q (q (w 0x2be1e686c9015e 0xd0405782a10445 0x128424f83e10322 0x180430285e70e52) (w 0x542948205003a 0x1c0c22e87a28323 0xda42ef80250e6e 0x77c10284a908d2)) (q (w 0x87614a80150a56 0xa8624f84430c6d 0x541028191043a 0x11a42b185c2843b) (w 0x87400a82050952 0x1f8c0c2822286d3 0x4541f08443015e 0x8741b484a1093e))) (q (q (w 0x156c29581df0a52 0x2be00a82050322 0x1c0c3de82f50f01 0x177c01287cf0e6e) (w 0x11a42e18637084a 0x83415083170952 0x81400e8191015e 0x1d5a057c0150a52)) (q (w 0xff20c2c7bd102e 0x1a143a541918886 0x177c3b642058f12 0x87614f87a2841b) (w 0xc64111c31b1659 0x1f4061823a8543 0x119c147423b88d6 0xda606b829885eb)))) (q (q (q (w 0x11ac1cec0c304e5 0x11762ef87968863 0x2bc3cb8111160d 0x14ae4ad875a8223) (w 0x2bc3cb83cd01ce 0x2cb21e6c0150a52 0x14a62d285a30652 0x1e1415383690475)) (q (w 0x1cfc38584a90a52 0x1f043cb87a705de 0x16942d18b2d0e52 0x168c59687a7079a) (w 0x2bc088801d0b4a 0x2a8457b84a08477 0x2bc11d8b08879b 0x168c2d282228477))) (q (q (w 0x444057801d0447 0x2be0578b090476 0x44624f884d094d 0x2cb211dc5510c6d) (w 0x8ec30045299052 0x88e1118a608477 0x120c24080bf0221 0x156e55d832c8aa3)) (q (w 0x1bea2b1c3750f6d 0x15ac3ed45c38022 0x9740ee462f95ce 0x18de47589108c67) (w 0x1ef232ec9310f79 0x1f3a34ac7671426 0x42234bc7910bbe 0x105c015469f927e))))) (q (q (q (q (w 0x4c36d819100ce 0xca4490402b801e 0x18660c986188323 0x1d84355c8910f15) (w 0x2b3405585448d8f 0x1c662ef8b248dbf 0x1a7238ec5df0f45 0x3c39ac73d0bbe)) (q (w 0x1fe651083291566 0x17562ea894f08bd 0x200e3d1888b0f35 0x1efc3ac8a9f12fd) (w 0x1a861c086a0902f 0x207e45189970795 0x180c066484d92da 0x177c39b884c819b))) (q (q (w 0x18b441e85b3141e 0xaf414781370176 0x213e38e8b0705de 0x18042cd83290e79) (w 0x1432437c6031052 0x22162c0887f8386 0x228c41d88970972 0x4dc53a889b92da)) (q (w 0x175c3cc886f0eea 0x1e343c48793057a 0x1c7c3c887970dda 0x2132427c84f0d6a) (w 0x2ec2ed870f0e86 0xaf441e828f1352 0x1ea2437c53105de 0x16cc425886f0bb6)))) (q (q (q (w 0x17e2437c84f036a 0x3544da48b58b0a 0x213642688a30002 0x1bb438f86b50a62) (w 0x11d442b8393116a 0x1e6426382bd1262 0x1e443cb878d0f12 0x16cc42781b510de)) (q (w 0x225c33d8026909f 0x674139802780ae 0x21be05d896d1146 0x1cfc385854b0795) (w 0x13141f348b78fba 0xf2a465c35d08ea 0x67413980270aa6 0xbbc147828d034a))) (q (q (w 0x15dc30f850c804f 0x236e05689b684e7 0x1c2c3698811004d 0xbbc3e087d30e7e) (w 0x14c424980278fba 0x10f62bb843c9023 0xa12475c16f09e9 0x24ea0e4c1c9064e)) (q (w 0x31c1f98af902b2 0x1b6425381110daa 0x1aa455083f9096e 0x40c2d1881282b3) (w 0xa8c1948327011a 0x12c0e4815901c2 0xa944f382a70ee2 0x3844fa881081c3)))))) (q (q (q (q (q (w 0x212c4ad875b160e 0x38642780af0f4e 0x225c2ba81ad0c1d 0xf2c0ce8553136a) (w 0x1cac35f82731146 0xa3c06180bb0df2 0xa7c15e89ad05de 0x22bc27785c08207)) (q (w 0xcf20acc225045a 0xefa0d6c5bf09de 0x10f430741c985a6 0xefe40388970fd2) (w 0x1f642ed82230fc1 0x100c1ad42238bbe 0x45e045811686b7 0x2a821f9c403085d))) (q (q (w 0x141c317405d80ba 0x68630481a08807 0x2d72217c4d510c1 0x7c15f462f896e) (w 0xafe15d86bc803f 0x293a354c98f0e29 0x1af614c80d901ae 0x151c55d84190435)) (q (w 0x23428f808f04b2 0x2dc42a860109be 0x16cc20147158b3a 0x7e049801e8807) (w 0x13de3cb84f71095 0xe2c27b89170fb9 0x1f043cb80e10f6a 0x155451340e18fa6)))) (q (q (q (w 0x201c4ce896e8717 0x20464b6838b09ef 0x3863cb822301c1 0x1a6a111c9b30795) (w 0x1a6e00780130022 0x1fa2409c56b1115 0x215606c884f8bc6 0x1732430c8010eb9)) (q (w 0xa9a20ec5d3083a 0x188c2ef8027064e 0x212c24c84bb10ae 0x1e5c3d380e10926) (w 0x11d40e082b8804f 0xa8224cca75128e 0x384013884b09b2 0x220c0a140278f2e))) (q (q (w 0xa861ce828c81c3 0x94c25c8741112d 0x11d41c988fd116a 0x1d0613285bc84a7) (w 0x1ef2425c16f09f1 0x2d243fe48af8bae 0x17e426684cb0fd2 0x13d2476c5bf04ca)) (q (w 0x142a47ac4b302e2 0x191c08e48fb8722 0x16602c85469207 0xe5a483c3211371) (w 0x2b9c2fc49118ff6 0x1396272853e923b 0x24de01d803d0545 0x1f6a49cc09f094d))))) (q (q (q (q (w 0x1f543ef87b71026 0x1e042a587829293 0x200e40187a492af 0x1dfc3c188130ef1) (w 0x2c6c3c1497f8f02 0x1b8c25049878f02 0x176c3c446e3894e 0x120c05f89389313)) (q (w 0x64c0fa49398902 0x964175498b835e 0xfc01d8488931b 0x1c0c39b8808932b) (w 0x8fc0d5499b8d96 0x145c223851a935f 0x110c21f8514888f 0x146c18485149393))) (q (q (w 0x276648b87b093ab 0x127a4f0c35f0f51 0x278e04580891652 0x279600980111329) (w 0x1f5a3f7c3a90fdd 0x20b428b49d993b2 0xbaa416c9d5011a 0x12d436c88c70416)) (q (w 0xfdc2cf88308417 0x279e1c6860e9063 0x2816107855d0a81 0x275234ac6950f7d) (w 0x1efa503c4e9143a 0x112428a4a1788ea 0x11d43bd4a1d888a 0x169c1d48514944b)))) (q (q (q (w 0x2916450869c8753 0x24f23b2c1a30ec9 0x6400883af0b52 0x292e14b8782927b) (w 0x1b6a527c8d90e95 0x16844e24a5187f2 0x2a0626c885294bf 0xd04195808d0acd)) (q (w 0x3c009801a811b 0x3c00980388acf 0x136426d8012951b 0xa160e88284951f) (w 0x1b8c25383630a29 0x19c3644a9382c2 0x2a9608883fd0dc6 0x27123f7c7ef0025))) (q (q (w 0xd8c1f14aa78b52 0xca437184a70032 0x1dc21f1c08902c2 0x2a4a55ec7d91426) (w 0x2c8c4ea4a938112 0x2b2618d808e958b 0x12e2565c16f0ff9 0x142c12488970712)) (q (w 0x2c3c454850d134a 0x4ac253438988aa 0x22a629281f28257 0x2712569c39f06c9) (w 0x101427949c58a4a 0x4439a44058816 0x10b6216835a8817 0x25620b6c16d12b9))))))))) (q (q (q (q (q (q (q (q (w 0xd8c371473585a6 0xb5c0f94959887e 0x26ee4dd871683e7 0x2b5e2c985210a39) (w 0x7d256cc5210029 0x2b760e78adb8096 0x20b24acc959094d 0x1f72416c0870116)) (q (w 0x2b8e3da87d91142 0x1d9645087651201 0x10b629b842d09fd 0x4c4353892b0be5) (w 0xebc1b18017094a 0x136426a84db158a 0x1402098c3230bfa 0x1a9e357897b0862))) (q (q (w 0x2b163d9866f142d 0x2614562854b0d4d 0x12a4234897909e6 0xd4426a84bb0262) (w 0x4c626a84bb0646 0x23721a8c15b1201 0x29e211ac1a3046a 0x177c36e46a78a4a)) (q (w 0x11d416e49859202 0x14940e7851d0702 0x2ec4f34985930a 0x201c4d6828f0fd2) (w 0x6740d2896d112e 0x27d423a82bd05de 0x1ef43d18793043a 0x9144c286cb0e06)))) (q (q (q (w 0x261625d89790b52 0x279e3eb85df0f29 0xc8c09884d5130a 0x10b2098c3231612) (w 0x19d44db82030ade 0x56c44b80d50cae 0x11d423b839d13ea 0xb5441282db141e)) (q (w 0x6742a5898f0a9e 0x19ac1ca49859202 0x21b442b844f112e 0x1eec2f8879d11f2) (w 0x153c4c7836f130a 0x29e62a5882505aa 0x194406b81c51009 0x177c4ce815b0f22))) (q (q (w 0x283c23b843113ea 0xe740cf4ac5833a 0x2b1437c878d0f3a 0x209450982d5131e) (w 0x67e4bc854b1202 0xaf4177886f051d 0x1f3c3c9821d13ea 0x1b2c38187bd0f46)) (q (w 0x279c0cfc979033e 0x13ca437c2450646 0x29664ce880714b2 0xae43f481890332) (w 0xe4c42b8a7501ae 0x12ec249886e8333 0x10b2562c4d50262 0x18a433d865b0406))))) (q (q (q (q (w 0xb542a7800100ae 0x15ac39f86d3116e 0x10b63ee854b0fa6 0x215c122849308ea) (w 0xb6c25d84d50f82 0x2b143ec87a7004e 0x13e2098c4d50262 0x11541c388c31596)) (q (w 0x2b162ef87889187 0xae42aa819b0a01 0xe4406c80d7077e 0xe541358a028337) (w 0x152c1b7844f0b7a 0x215c47c886d134a 0x228432542b99026 0x280e2918aa68c97))) (q (q (w 0xc8c36385df159d 0x1e32501c1311406 0x17f42e64aa788ea 0x8fe2cd81ab047e) (w 0x2b74454832705ad 0x21e413b81cf047e 0x2a9c1c08704847f 0x1f044e0876685af)) (q (w 0x166c24d82d68bfb 0x280c56c8323047e 0x8fe09884d50976 0x136430182550839) (w 0x4c411f80150b36 0x1fa422b884a84ab 0xb5402b88070d02 0x20fc12288570a9e)))) (q (q (q (w 0x2b1423a8393141e 0xedc2d989790a22 0x4c411f832304aa 0x35c24c42d78976) (w 0x1e8c3e7878108ee 0xc9c16b86cb0e6e 0xb5e11f82450976 0xa7c4a382771315)) (q (w 0x2b443a8820d0096 0xc9c3bd82ef14ba 0xb5c3c6879d0f76 0x5412a8323004e) (w 0x5609884d5047e 0x4c625988e908d5 0xa5a00ac3190029 0x1b7451c420d8566))) (q (q (w 0x14942fe423f8ec2 0xe0448b87ab04ab 0xa5c0d7836b0a2e 0x28943ce84d50566) (w 0xdac1c08475154e 0xc8c25d832704ba 0xb5e00a84d50b4a 0x6bc3c182b31495)) (q (w 0x285c1c0836b13d2 0x169425d82d70f4a 0x1dc216bc01509aa 0xdac57a81af1306) (w 0x1f043c284750702 0x126e48b87b48933 0x12622feca5f0a4a 0x17f224cc4d50976)))))) (q (q (q (q (q (w 0x75c2d2851f0702 0x1bcc3b845fd802a 0x1e5c3d384990bfa 0xb5c3ee80150646) (w 0xb5c237801485af 0x11dc1c9885485af 0x1e443c6877508ea 0x15d428544998dda)) (q (w 0xacc4d6860d136a 0xacc14b88570382 0x1eec35f86f90f3a 0x126450b8475144a) (w 0x14c4191802712f2 0x12ec26a8245002a 0x26d22fec4930bea 0x18344fd86b314fe))) (q (q (w 0x364359c03705de 0x1dfc159829701ae 0x215c23b883f048a 0x277c2db47518976) (w 0xbbc52e828f135a 0xe4439c84770fc6 0x20fc3a887678726 0xc8c01389790932)) (q (w 0x135412280150a62 0xdc24985f50976 0x1d4408187ba8ea3 0xc8c01389790932) (w 0x135412280150a62 0x40e24985f50976 0xe4c1c882b30d79 0x1b3c3df87d10f06)))) (q (q (q (w 0xc8c01389790206 0x40e2fe84bb09aa 0x1ddc35c87e30d79 0x1e743d083930722) (w 0x9c4bc85fd0206 0xc9c25d832309aa 0x5600a846f05ae 0x11d441d819b08ed)) (q (w 0xc6400a41038262 0x149400686ac802b 0x153c412869b0ff6 0x35c44989011142) (w 0x1aa2006c9b908ee 0x21b42de844f04d6 0x342b4854b0a9e 0xdac34e8683005e))) (q (q (w 0x3c008807f007e 0x11dc06c8857151e 0x24844dc84bb0566 0x3626d84d909aa) (w 0x224c1ba85231475 0xfc56b85930d36 0x4c603f8011001e 0x26a16bc52507b1)) (q (w 0x4c400d800d0622 0x2a3c00780110c46 0x1a7416f84db09b2 0x4403f803f06d6) (w 0x2a3c26d84d9001e 0xa5448382de801b 0xfc1b5869d001a 0x1364007801100fe))))) (q (q (q (q (w 0x3600a8a8f09b6 0x25b40cd85770a19 0xe4c1c880d90fda 0x11d44fa813181ae) (w 0x19a401784bb08ee 0x44547800f0d06 0x136426d84d51242 0x25b444d881e88df)) (q (w 0x27d423b80d701b2 0x12ec4dc846f055a 0x3c3418669005e 0x13544908011151e) (w 0x2962237c4d909b6 0x2ec06d863b0c1a 0x26ac52e828f08ee 0x164e42b82bd05de))) (q (q (w 0x1cf42c983170135 0x12ec2378295120e 0x1a0c33484d51242 0x188c0088a8f001e) (w 0x136426d800d013a 0x4d4098400d802a 0x11ac23b847509ea 0x11be1368686802b)) (q (w 0x49226ac3630db5 0x1504092c8830bd6 0x16a4472851e89b3 0x135428f44db84ba) (w 0x26744e745fd802e 0x11c14b81c704ce 0x1fa431886550c3a 0x34409b81b900f2)))) (q (q (q (w 0x34601982b301ae 0x25b452b82f1100d 0x1dd438d892d0fd2 0x11e4019883f01a2) (w 0x24f41c083b7138a 0x21c041851f0302 0x9741938507048a 0x34604584710b52)) (q (w 0x25b44038159124d 0xbc419b41598f2a 0x99e0dc87fd100e 0x12c44e78183053d) (w 0x884170462380aa 0x225a110c2f1066e 0x56414b82210c46 0x1fa425c86470236))) (q (q (w 0x283c09b81b90c4e 0x131426482b3107e 0x88609b826682b3 0x1c6c3f4896d0fc6) (w 0x1e0c3ba86e90d62 0x124c06880a102b2 0x13241938319048a 0x25b411040d1898a)) (q (w 0x1dc4157870b0da6 0x21c041893d138a 0x11c42d483270f0a 0x1c2c39f87e90116) (w 0x99e26284c9048a 0x1f7413384d9160d 0x243426d80d10f2e 0xc8c2fe82590c02))))))) (q (q (q (q (q (q (w 0x16a4006825d010e 0x99e1b5871c81a3 0x1d8c2de8269100d 0x220c29285490266) (w 0x16243d1882d0a82 0x1e43f4868d0bbe 0xebc23a84c9098a 0x1e944b682670702)) (q (w 0x1c8c37886b90f12 0x97412c85fd01a2 0xc8c2d4890d0632 0x22c00685f50a0e) (w 0x3462388245010e 0x99e1c8839314d9 0x1ce2134c6a51165 0x166c41342f191f6))) (q (q (w 0xb544fa88088727 0x13663e784c9098a 0x136226dc9f51135 0x136639987cf0a9e) (w 0x13242c4c8110fd1 0x18ee39b87d70b37 0xb6c23a89f50859 0x13242628588885b)) (q (w 0x1cfc38586d3085a 0x166c437442d8fba 0x20ec507883f048a 0x1a5c238856b1422) (w 0xc8c01384930666 0x21ba2cdc47101a2 0x283c41f82450c76 0x1a5c2cd84711076)))) (q (q (q (w 0xc8c01383330926 0xc8c4f380d108e2 0x56435984748b37 0xa5c53a89a906d2) (w 0x1f8c39987910efe 0x1d9c24c46b38666 0xccc238897908ea 0x20fc2c44499941e)) (q (w 0x1bc626284c9141e 0x24c38d81bb0e3d 0x20fc35984990de2 0x20fc11087e88933) (w 0x1bc61b788ca8443 0x131439c800302b1 0x236025808c82b3 0x166c19385310931))) (q (q (w 0x11c40688323004e 0x126624985f5048a 0xa5c0ac826708e9 0x1cec3e887830566) (w 0x20fc50783270932 0xc8c01382450926 0x2612133c0d108e2 0x20fc39987cf09b2)) (q (w 0x27d43094499941e 0x153c2de81e1044a 0x136650889010a96 0x20fc2cdc56b100a) (w 0x11d409887808e3b 0x18ec18b89f508ee 0x20ec38e87370f46 0x4c641f8a0f0932))))) (q (q (q (q (w 0x20fc122859b0a21 0x126418c87a28933 0x283c41f81028933 0x143c37887ec8207) (w 0x166e264847301ae 0xa64152808d0591 0x132430b867b0b36 0x1e6c56887630206)) (q (w 0x1ddc494896d1076 0xc6419387a10e46 0x21c24984990a62 0x20fc0578267048a) (w 0x9c0068393141e 0x23623880d10646 0x99c04683190f49 0x1f92046c00d0726))) (q (q (w 0x132453140d18566 0x225c1178ab68207 0x13da133c83f14ae 0xa6a164c54f05aa) (w 0x26ca24cc4790a12 0x21b41e58a7909d6 0x13de09b854b1142 0x2342cdc62d0f19)) (q (w 0x22843c5462d8646 0x1c76450879a8cf7 0xe944f3864b13b1 0x17f455288430702) (w 0x22c00685a904ba 0x16a63168323010e 0xe04421852d1101 0x22c3c8867b11f2)))) (q (q (q (w 0x14b600685df010e 0x14b226ac01709a9 0x14b6191862d0b52 0xec4245895b0ead) (w 0x324421848309aa 0x1e8c2e487810532 0x21c045852d0f26 0x342d4823b0c0a)) (q (w 0xc8c4f383230c5a 0x245c3c544d5864e 0x16a648b879a8a5b 0x17f60438a510105) (w 0x180412c81251575 0x123c1ea41258b4a 0x9661b086a504d2 0x2bca092c1250bf9))) (q (q (w 0x21c04583d58bca 0x13542d28601024a 0x49600683230726 0x2c22247c6850eb5) (w 0x126a26ac1250646 0x9741b58381074a 0x38c1ea803a84bb 0x15441d884911086)) (q (w 0x17430080870116 0xc8c26a825d0b4a 0x2343e083930fba 0x14aa01dc125001a) (w 0x1f043d387970916 0xec1918125011a 0x1d6c158829887ab 0xf7c37387710096)))))) (q (q (q (q (q (w 0x32408886a506c2 0x97405783d50906 0xc8c3d3878509aa 0x49404687c10fba) (w 0xc9c01d800d0726 0x222c00d403b8632 0x4c008869b0d3a 0x4961ba87b4811b)) (q (w 0xd9c356844b05ad 0x152c41288d50b76 0x44546869d0036 0x15a404d88330026) (w 0x222c3da425d8b4e 0x291434d42b18fb2 0xb5e1928ac70026 0xdfe4f1837f0fdd))) (q (q (w 0x10fc1c9c5e7093d 0xdfc04281cb0a3e 0x4bc16b837f8c02 0x4dc1a842d7864a) (w 0xdd43d8879b0e4e 0x2843f1897b06a3 0x2ca42348b65024a 0x129c10584a9096a)) (q (w 0xc9429782d70942 0x49601d800d121a 0x82e3eb85330d5d 0x496006890d024a) (w 0x11a21eac1cb088d 0x2841a8c4a906a2 0xb5c1ea80850942 0x1f8c19288930752)))) (q (q (q (w 0xb5c3b28ace85af 0x2b8c01d800d12f6 0x82c16bc00d121a 0x496092800d121a) (w 0x243401d837f0119 0x206a105c325001a 0x49410580a106a2 0x25ec3f182d70a5e)) (q (w 0x494158800d121a 0x13c400f83c48417 0x69414584b10672 0x20d4234846d0346) (w 0x1f743d987e306ea 0x3448688030416 0x3c046401f824a 0x7c2b485a7011b))) (q (q (w 0xc94006890d0076 0xec2928098803f 0x1ab4509869c824b 0xc94563800f0026) (w 0x127c39282b48417 0x17942f385e90486 0xe6c28f818f0c02 0x1ba421842b18746)) (q (w 0x2cc05880c90532 0x206c09784a908d6 0x20940c983670562 0x1f8c48682871202) (w 0x282c4a1899a850f 0x1db409b8a7505f2 0x1ef458e87a30f02 0x26ec1058425050e))))) (q (q (q (q (w 0x7c092803b0fc6 0x18da158c00d064a 0x1b4c4c082f905f6 0x9b43c282af0e16) (w 0x1e9c2b8854b0ee2 0x7c09282b10fb2 0x14cc54342af864a 0x2b1c2b342b18fae)) (q (w 0xabc15842b5864a 0x2434192801f024a 0x6dc4ae42af801a 0x1db42b0829705f2) (w 0xa1c4fa8b1d0f46 0x82c5088103141e 0xec34a87e3107e 0xc9400f8125130e))) (q (q (w 0x2af4157800d121a 0x82e192801f024a 0x251c11a81b716b5 0x109409b854f05aa) (w 0x1e0c3b782b501a2 0x1b3c3ee87a50fae 0x494105873b0e0e 0x2434192801f076e)) (q (w 0x972068c03b001a 0x7c06885a7001e 0xc94006890d0076 0x15bc436401f8642) (w 0x25b4132822081a3 0x27643d88b75070e 0x6e432587bd0f26 0x1e8a092c7e312f6)))) (q (q (q (w 0x2a4a092c1250e3a 0x2b143d1420b8a4a 0x49410583e2846b 0xec006832b029a) (w 0x2340a681248417 0x3c009840a811b 0xcc23c86f8824b 0x2a2c2de425d806e)) (q (w 0x974143c54b10da 0x64c1318a96855f 0x8745ba82970096 0xabc3c98781030a) (w 0x1f8c41e81370c1a 0x18341574185846a 0x612157cac5026e 0x1e8c1778b1d0a4a))) (q (q (w 0x4940a682af0f26 0x20f41058569011a 0x2361a0803b0fc6 0x201c2b884350fd1) (w 0x153c0dc8137050e 0x240445e854b131e 0x82e2ef8774830b 0x8864a184350441)) (q (w 0x7c006890d0119 0x24344f3801f1612 0x11d2046c01f001a 0x15c2648673072e) (w 0x614450836f117a 0x6a4310896d026e 0x1ad4376878d0f26 0x16ac5ba42af8372)))))))) (q (q (q (q (q (q (w 0x4dc0ce89ad0c1a 0x177c3658703043a 0x109415781b9084a 0x7c006890d0a0e) (w 0x23400f803b0ff2 0x2c2400f8235057a 0x288437d408d803e 0x279a10ec3291566)) (q (w 0x34486801f011a 0xc4418d8124803f 0x3400f860510a6 0x15ac43f401f8076) (w 0x1cc2648984811b 0x97424981b9030a 0x2343bb40738fc6 0x124c03987a10262))) (q (q (w 0x16f2039c5b3003e 0x13da046c26b0a9a 0xacc37c872b0926 0x70c3ce85b30be2) (w 0x1cc3bd87bb100a 0x70c2c44073803e 0x20ec402883f0206 0x82c092c56b1422)) (q (w 0x1cc16e825d0a22 0x1c0c4274073803e 0xa5a098c1030e6e 0x124c09881858386) (w 0x4c616d87cf0bea 0x4dc11080030c45 0xbc414b87391286 0x40c41d81310f26)))) (q (q (q (w 0x1e8c3c085c90f9e 0x1b2c38187370f7a 0x272039c01f00e6 0x4c63e883251052) (w 0x20fc28784730331 0x70430689b48333 0x27d424c85350332 0x1cec41d8103107e)) (q (w 0x1af20ccc569104e 0x20fc0cc88fb0372 0xb243f441999076 0x20fc44281990e46) (w 0x4c412e883b0206 0x3401d801f00e6 0x20a44dc41318fc6 0x340988783064a))) (q (q (w 0x226a098c0730076 0x177c38f8ac5026e 0x1f8c41f825d0206 0x7c098820b0a22) (w 0xc9441489208263 0x3409887bf05ba 0x2132098c0730076 0x20ec14b8a770386)) (q (w 0x1e042e487cf13ea 0x1c0c39b87bd0f46 0x7c03981310d96 0x4c61928b2c80e7) (w 0x2ec30a89030151 0x22dc1c5854f01ae 0x40c2d9873f0da6 0x27d401382db0926))))) (q (q (q (q (w 0x1cc3c287d90f82 0xc942944199803e 0x9c0cc87dd0417 0x7c01d800d00e6) (w 0x6662a580ac80e7 0x67a110c32100e5 0x152c14380ad0992 0x9744fa856b011a)) (q (w 0x18ea046c493107e 0xbbc2c985b304e6 0x1cdc41f825d057a 0x1fe4212808d0f26) (w 0xa5411086970076 0x88411a8073003e 0xb7a046c2210b36 0x67e01d83210652))) (q (q (w 0x67c414822113cd 0x67e039808d001a 0x2acc510800f0d39 0x67c3eb88290652) (w 0x1cc01d800d011a 0x1f040cc842c811b 0x124c3ee87d30fb2 0x1cc00f8027019a)) (q (w 0x49434e4073811a 0x44007801316a6 0x23649089b9013a 0x4944ab80ad09b1) (w 0x16cc2b58805107e 0x28436d40cd96a6 0x15a447d850d0fda 0x181443b860104b2)))) (q (q (q (w 0x1e0418887370d96 0x1ec4568876d062e 0x3343c089290206 0x109405783330d2e) (w 0xc6c1888027011a 0x3403983170b66 0xc442cd803b003e 0x20a4015401f80e6)) (q (w 0x7c4f386010636 0x3403986050622 0x3c49b401f8076 0x1a015c3291442) (w 0x1e0a039c62506d2 0xab43bd408d855a 0x7240c581dc819b 0x20c411b80588333))) (q (q (w 0xc94300808f07ee 0x83c2a140598b3a 0xfdc3f989050bd6 0xc9402c809d033f) (w 0x19e41c886f083bb 0x20ec341862b0e72 0x2b1c007801312da 0x7740cf809b1372)) (q (w 0x14c42fa84930c02 0x20fc12e831105b6 0x34192801f0076 0x14340e1884e83bb) (w 0x4441d81030d06 0x2744dc800f0026 0x17d4249825d064a 0xec02c82db0a62)))))) (w 0x7742d18569001a 0x59803e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14647012050793696116740),(4,113261375897751),(5,3758383124),(6,17114587355),(7,113261375897747),(8,113261375938718),(9,113262785314974),(10,2292167329273882899939422002790404),(13,1080970574069645424),(14,139653614977243),(15,140203437809878),(19,1035948325181276280),(20,8892402629997260054577),(21,9408767320282461749410),(22,8892389116999288537254),(23,106663500726279),(28,106663500726409),(29,17114554543),(30,106663836401810),(31,109414427410578),(33,130307900055741),(34,145138219417609),(35,145140366901257),(36,145140367032329),(38,13423018121),(43,15089778950057228369924),(44,77077101638210031480414295),(45,4026982425),(46,1058467972921188538),(47,292764765124894758),(48,968380583385440407),(49,8486466144293484437590),(53,13691617436),(57,118430892693224241735810646442054447579140),(60,14942214005766452543494),(61,1582216135617543538238702254866436),(62,35738154885156),(63,113261375971486),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,1080963974248136761),(71,1071983718733037726),(76,8781695141206379839646),(77,927847088032825408),(78,1035941175671111782),(79,100065961246871),(83,51682885197843),(85,102266259726501),(86,62129655570479),(87,1049465171914481850),(91,1153061708313092311),(92,10323081960816148528164190566476570310276160733188),(94,64987179264691596464144530),(95,126457461932231),(99,10470203538),(102,963870383936290873),(103,9482774974058485629086),(104,62129588273231),(109,10256632915856673923090),(110,10256777031044749778962),(112,1144045159719452828),(119,819742003801809042),(120,117659959255191),(123,102266125508775),(126,968375087236694169),(128,132506654728361),(129,5838921759),(133,118779765974993037913358340),(136,999919527357005975),(139,932356736383549611),(144,130307900268731),(146,4169446102449175060486),(149,999919527356784787),(152,1148531167227920504),(155,4362534941),(160,126456052408487),(161,17047568570),(162,139651869786294),(163,1085496717511090332),(169,7315169300),(172,21924598693980788448239150271195507900842820812804),(173,2545817330752501710854),(175,6789194546679119134856),(182,2292112845403273377191477546893316),(187,2292145045748528282257584197664772),(190,105563922088092),(191,534850852578098393427893010582),(194,56628607377455),(195,1342104577746755623),(198,569483248557709473859642834972),(200,9408803361174108618838),(202,837753101695270969),(203,69825163092048),(204,38552277329681633377334761016601665689),(205,10323003920458451389989735423097688210424880742404),(207,636378257995394540966705225915),(208,1085496717578297537),(211,71335294173751263377039523),(212,1080992565912174650),(213,11544076450),(214,4169459608848534274096),(216,17047027771),(218,140203907703006),(220,4362534929),(221,35738087776288),(226,10846928735012546469922),(227,10847144907794660253730),(228,70125113998057619821199513),(233,8523323606392395554974),(236,819750800968704162),(237,8486331036854419472534),(241,11207712823),(242,193137990638882247014594314246),(244,3758432263),(245,1071986469458370723),(247,108949605043994703552189612036),(249,574462213383165519038147494040),(255,6107619398),(256,7315324948),(258,864793393237540886),(261,9408924967160409079928),(262,66524816007206),(264,127008559980710),(265,1080993668713291980),(269,119860459299015),(270,9408920454764420251760),(273,486439339170070534),(275,11216124833512066236456),(280,1071986469458288813),(283,1071985918628978861),(285,5192928280499046461524916219601082),(287,56221249227031518946721830),(288,1071985916615409820),(291,761933),(294,745497),(297,172882219972597301838842388982872655577092),(298,70428452352195030187253819),(299,128653062037528),(300,72544109430009885892329641),(301,127006881996971),(302,1753095),(307,213310356561936),(308,8855482102108055453832),(311,11215908654132681343016),(312,11216124826914795126824),(321,864788446912544936),(322,4868352778877179779426981237825672),(334,7158066364011812626543),(335,66524816039972),(336,2545920928937295347718),(339,12886392889),(348,18777576770468640103814597816625528836),(351,2656623902581864923140),(354,1040432681274646678),(357,819747501359702073),(362,876589),(369,10940022933),(370,1144014369366941753),(372,1153054011597389999),(376,20106804756345199368766510510263812100),(378,51131921694776),(379,1157525167309062198),(386,13691789501),(388,131405465313438),(413,1062978720179380399),(416,113812339900598),(420,34156176217695445995421728),(429,1486237360290619461),(431,128655746392128),(432,1663173),(436,47832514355219),(437,1148547113099509926),(440,101553901346193908850819104),(445,576943232097481940411245297800),(446,1144027566728003643),(447,347127563478018163997166041377374572101778),(452,2292184663153814756401363103563780),(453,925741),(457,141302144131274),(458,12027664488512367419458),(459,12027736546106405347394),(460,8707921661965521633338),(462,310768716663095302),(471,963883583378350274),(472,1035941177416278210),(473,1035945575865450695),(474,1035945575865442498),(477,269890273628090750554498793476),(478,72845197051658138817970329),(479,1260132313013666219597906757123945458846187524),(483,15704998015),(484,999917328803635350),(485,486404154126893062),(486,8670969634721742733471),(488,1049460773398061253),(494,1044962119492493478),(500,9408825884671951364297),(502,72845898068471934503747737),(505,1486240109874995269),(513,1144042955796766823),(514,6308864069),(526,77380144857964063674138800),(527,128657222787167),(533,7449731145),(535,9408825884121323061434),(536,414369101352402950),(538,7449796687),(542,62129319567395),(550,745492),(555,12396716465226540220488),(558,12483231851),(559,114912791199944),(560,131955422773452),(561,131955422773448),(562,131955422757064),(567,653666495553708809799954890776),(583,83570937307158),(589,109959216767046),(598,6107537476),(604,14351918195407746891782),(615,69824827482185),(621,2170472869535024383367898380419076),(624,139652943790294),(626,628946084214071732561382129866),(652,66524480462884),(662,900822187639357498),(679,876621),(685,9372008968162014347422),(689,139651399532613),(716,1153061708514443471),(724,900825486174240832),(726,9372026984762365960366),(731,1582161660512826952449269436645382),(732,100065759428662),(737,8855365003568129228912),(738,963872583362396218),(739,1157557611157856458),(740,8633941017688204460089),(746,77380144848956864285180080),(753,1769983929903431738),(759,42207857228854686786692649258524942532),(765,9408879927315576193145),(767,1148540514955804839),(774,4362534957),(775,14351864145614343290884),(776,14499438098204019703812),(777,1541621601013594069809542570573828),(778,14794631044877875544068),(779,15089787958356128956422),(780,8560118005450527793189),(782,3252489),(783,292766964886396967),(786,14610163604140780027908),(787,14794640053176776130566),(788,14942204997467551956996),(789,1819523525804507194),(791,122060489056413),(792,14610172612439680614406),(793,126456052375714),(794,1751969531393949754),(796,3186967),(798,18444782921877194899467679409929060358),(800,3350807),(801,3186971),(806,1153061708111732943),(807,3186983),(809,3252519),(811,3186987),(812,3219755),(814,1053959969072562198),(816,3285297),(820,106663500726277),(821,3187015),(823,423388947407233093),(824,6107619350),(826,3187019),(827,3219787),(828,3318091),(830,128657491050555),(833,106663500726289),(835,79791760677940109869613080),(837,6308978720),(840,981891382267494490),(841,873800593164091450),(844,927837191354384408),(845,927851486079336520),(846,1053948976305422442),(847,6789122480287914311816),(848,8560194581487600410695),(849,131954281685163),(850,16107839691),(851,8781690621113876734121),(852,1260139118661004635894923645913445309326950406),(853,109963645501481),(854,927837192025522216),(857,2676402514509484640533476571394615794827902980),(859,534855083523211045912232255624),(861,102264782405653),(862,255041945107354298677882650628),(864,1080990367828721734),(866,873798394140835894),(867,109963646402618),(868,102265051635863),(870,188186231035255645813549957124),(872,130307900022971),(874,15906726044),(876,14832853164),(877,8191340768108593004690),(878,102265856147493),(879,1062978718233215141),(881,8634076146023695663258),(885,1400997),(887,1058466322244468931),(889,4362559529),(891,873787398823288983),(894,8855473085557985108026),(896,972895730032459922),(898,1085498367583789254),(900,14027415752),(902,1085498367852232860),(904,8892402629444485013660),(906,1153061708111864023),(908,1053947876121993238),(912,1071985918763294907),(916,14765744287),(918,1040449724912836774),(920,16175177884),(922,65289410719595254227607702),(926,927843789497942074),(928,508967238280683567),(930,8707921659766498492578),(1011,972895730301067417),(1012,14462598659850004201478),(1013,17046634587),(1016,1040453574210543817),(1018,1148547112361484495),(1019,17047437432),(1021,51682885541955),(1022,18776927656597554358921924727409786884),(1023,1062978719374139562),(1024,753689),(1027,14499483139698522718212),(1028,1582216129875072045039775274549252),(1029,69826572550223),(1030,69824827285529),(1031,60480052453449),(1032,216061618290692),(1033,62129588461641),(1034,56628607377449),(1035,9372026971014980370544),(1036,884803),(1037,999920078253678739),(1038,120960977199258),(1040,128656283263048),(1041,2089303614319446410256819423412228),(1042,7584178244),(1043,140203907727582),(1044,140203907596495),(1045,60480052191273),(1047,1085496718316355754),(1050,598052),(1051,3252551),(1052,13221798035),(1053,6912925775),(1055,5),(1056,60480052387913),(1057,1148538315932745878),(1058,986406529182982294),(1059,1058466323385409690),(1060,1144036913784996014),(1061,51682415747103),(1062,152464114416287352857390346952300747079684),(1064,1071984270166909129),(1065,1153061707843354831),(1067,6308765725),(1068,69826572509222),(1069,69826572509254),(1070,8523726927),(1071,14965932064),(1072,139648178307164),(1073,62128715800608),(1074,508967787096842272),(1075,4169464111898405830688),(1076,11207639095),(1077,130857387212871),(1078,62129789821008),(1080,77380661380308926490812592),(1081,9445818460806728736944),(1082,14832672962),(1085,70126220762173494508462216),(1086,884809),(1087,60480052191279),(1088,67103315993896003271114898),(1089,130857655681180),(1090,58830784749615),(1091,56631157776457),(1092,35738154639379),(1093,62129789821001),(1094,12684927138),(1095,65289927183393321821347976),(1096,598057),(1098,557081),(1099,14315015698961427202052),(1100,1071983718397690025),(1102,59927142178852),(1103,35737886392351),(1104,7584178249),(1105,458797),(1106,2555858464789129534723152861593606),(1107,51682885640271),(1109,47832514355231),(1110,131404995715255),(1111,128657222787158),(1112,544965794031935510),(1114,69825901346863),(1116,35737886236692),(1117,598036),(1118,35737886367781),(1119,884813),(1120,59927746248749),(1121,1260139121319683761210214949497835921988435972),(1122,69826572542025),(1123,13691756731),(1124,69826169856070),(1126,16039862342),(1127,6107619408),(1128,753737),(1129,1810505),(1130,508967238280683561),(1131,130299712094281),(1132,51682885427225),(1133,153825576515488602971271043461053413376004),(1134,3758432276),(1135,8892402629995650359472),(1136,1053959968133062742),(1137,69825095802905),(1139,60480052191267),(1141,51683221053471),(1142,21103786617741742084479653552607772676),(1143,62128715956297),(1144,3758391321),(1145,14631256171),(1146,6308470809),(1147,884777),(1148,62129588461638),(1149,60480052453443),(1150,69826572378189),(1151,10133897271),(1152,7584178212),(1154,1058467972921122988),(1155,9408767321931125080118),(1156,69826572435503),(1157,463922444504735766),(1158,140203907670238),(1159,8892393620047616549033),(1160,807167736690847854188946841669),(1161,7969822190145161461852),(1162,5369307206),(1163,7583899718),(1164,8781690628810659405990),(1165,1153061708111864030),(1166,1080992568865448030),(1167,8120623126),(1168,963883581633183830),(1169,999917324843491401),(1170,10134429751),(1171,7583670308),(1172,62129319895113),(1173,131957302050973),(1175,2679089),(1176,8523538454),(1177,1058459725174702275),(1178,132507124981962),(1179,873799495061880978),(1180,569519521534910338388012220568),(1181,60755311598650549368701076),(1183,1269909),(1184,30790016966703),(1185,61026653888559),(1186,499956188252143671),(1187,4362526758),(1188,9372026982013318267006),(1189,65289410679062857581273236),(1190,1062978720179642575),(1191,9445818463007429746864),(1192,9445818460807802511536),(1193,77378373745326615895974041),(1194,1071983719337287846),(1196,1053964373293850778),(1197,4362559513),(1198,279798931323641768027426439172),(1199,215506963595273),(1200,139652608213087),(1201,119861129764959),(1202,14631256191),(1203,100066833408057),(1204,105564391546937),(1205,3758432281),(1206,77),(1207,753693),(1208,1541621599501957116888347532460036),(1209,139652607492155),(1210,7181017129),(1211,981897980142665818),(1212,770065),(1214,114912656949447),(1215,8855491124150649929782),(1220,105565599555648),(1222,103366643802266),(1223,884741),(1224,72846303896839356083912840),(1225,999917878961954969),(1226,999917327796682898),(1227,277331515939561721611654660100),(1228,745545),(1229,579387977797812130688010534940),(1230,1769965783800217604),(1231,1085498917339250839),(1232,1085496718383702214),(1233,7248314409),(1234,7584202829),(1235,8892393620597372362921),(1236,3959881757),(1237,35738154893343),(1238,35738087784479),(1239,15906152610),(1240,8855473088856519991360),(1241,753683),(1242,1582141852867883077534492548710404),(1243,1582141852867735494570305571045380),(1244,927841590474686518),(1246,1040449724912705686),(1247,1040449724912951449),(1249,982955523689030385706866073624),(1251,1076489519061254295),(1252,127558852665547),(1253,1071983719337238694),(1254,1040453574143320214),(1256,1085498367583903945),(1257,4899520520),(1258,1044962120969011358),(1259,1144027566728003710),(1260,1080992566852010054),(1261,87045869101541682988679192),(1262,77380144848956864553558189),(1263,51682885148691),(1264,139653681774656),(1266,8191322755908301471890),(1269,6308864032),(1270,1085494516742807721),(1271,120960977551519),(1272,130857386434599),(1273,62128715800605),(1274,29),(1275,1040437629076971670),(1276,1053947873505157184),(1278,9482698439805539934410),(1279,91817744670823),(1280,10256777031044749778965),(1282,1085498367852109997),(1283,628943666177911006172175122578),(1284,8855509139098915356840),(1285,7583932457),(1286,1040449724778766519),(1288,7584202769),(1289,7584178217),(1290,1342130966160039973),(1292,13422329873),(1293,1085496718383702182),(1294,127558852796623),(1295,1040449724912951465),(1297,139653681234011),(1298,963870382124220470),(1299,884781),(1300,122608432717980),(1301,864793395251757211),(1302,1071983718196240535),(1303,170849024859902946555495235588),(1304,170849024859871421358103642116),(1305,1062978718233223331),(1306,14647174204573161676866),(1307,598041),(1310,7158205995943575306298),(1311,572019281995948105),(1312,59929558188052),(1313,1085496718316462281),(1315,8892402629446632571036),(1316,77380144857966264442167465),(1317,1080963973643698214),(1318,508957341535363145),(1319,6862873394246198968375),(1321,17046634603),(1322,999917328266371222),(1325,8523751503),(1326,8120664089),(1327,1058473471284469929),(1328,140203706269889),(1329,51682885427231),(1330,69825901289551),(1331,131954281685164),(1332,534854781291855223646099546248),(1333,17047175288),(1335,50033617985561),(1336,30788473266184),(1337,1745010707),(1338,47833118335007),(1339,4362526742),(1341,17047568504),(1342,60480052518991),(1344,1153061707843330255),(1345,1062978719441445071),(1346,1085497268340744399),(1348,7158205995943575306367),(1350,927837191622869129),(1352,14462751801482010001480),(1354,986391685037899923),(1356,139652339007583),(1357,128658296528998),(1358,7315497028),(1359,1144046261109653599),(1360,1058467972988494019),(1361,62129655504975),(1364,128654135607333),(1365,15704514680),(1366,7248076835),(1367,1035933479894974566),(1368,8707921671313719779515),(1369,140201558466723),(1370,8560118009301235474568),(1372,117269973957713831009583108),(1373,15839617199),(1375,102264782422074),(1376,131957099847792),(1377,1144046262451945540),(1379,140201558499491),(1380,9408911461310604517550),(1382,129758144315567),(1384,66527366144041),(1385,1040442578087477443),(1386,8634112172071532355678),(1387,9408924972109151125670),(1389,70125113921492577663877273),(1391,67103352950434545473380504),(1392,14462607681895216250904),(1394,1810629),(1395,1080992568865448047),(1398,12483289208),(1400,1062978718233108643),(1410,100065759666233),(1413,557085),(1415,62129789599789),(1416,508967237408497712),(1417,1144019866925080633),(1418,66498447197157976790220948),(1419,76775645045663053291045066),(1420,1220676),(1423,71335294317890092899213499),(1424,9445818463006825767088),(1430,113261375897720),(1434,1058449279075852442),(1437,8744815148463807750298),(1438,900819989152989241),(1439,120960977584295),(1442,1153051261744455867),(1446,60480052404303),(1448,8120508433),(1449,843783),(1450,1058458075168858268),(1457,9740241199025571037208),(1466,66524816039984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2167789 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67e2d1819f0c01 0x67c02c83251241 0x7c01d800d0642 0x7760cf813080b3) (w 0x7c01d800d00b2 0x14240ac847480b3 0x20fc14b82f10386 0x1ca20acc2b31076)) (q (w 0x8d630082218bce 0x298401d80590656 0x20ec178426b801a 0x9ce38f87910f12) (w 0x2dd2143c6b30fa1 0x6e40ac82871282 0x56641f82730566 0x70c411896d0171))) (q (q (w 0x20ec47388fb0a1a 0x56439187a50f42 0x2e641f810304e6 0x5665508ae50ddd) (w 0xcfc2aa8173100d 0x202139c26d11aa 0x71412c81810256 0xb1c139412b8ebe)) (q (w 0x12e432982670256 0x20fc12e87e90c62 0x25b40a687830e36 0x4ae006801f02b2) (w 0xe04095824916e9 0x203c28687790a16 0x1dfc3ba89b91076 0x15a424980b90eee)))) (q (q (q (w 0xec02c825d015e 0x340da826b0b3a 0x23ec41140b9803e 0x247c14b86831076) (w 0x3c008809d055a 0x2e418d805d1372 0x3402c803b107e 0x7c135859d0ad2)) (q (w 0x1674194808e8173 0x9a4494869a8257 0x3c04e86db151a 0x8745598329076a) (w 0x4ac05781b500ba 0x16405c800d0076 0x9541d740b9803e 0xa5c0d7851f0a2e))) (q (q (w 0xc6c02e879d0566 0xe220acc78d0b3a 0x245c1ba85091616 0x1eac12c84a68303) (w 0xed415982970302 0x28ac02e80630f3a 0x56405787bb0636 0x1efc37c872b0d7e)) (q (w 0x53400f800d036a 0x2e43bd803b1242 0x2e401d819100b2 0xfdc4fe860080c7) (w 0x7c03185a3001a 0x2be0c781d880c7 0x2b2205cc57710fd 0x3dc28b41598b3a))))) (q (q (q (q (w 0xfdc41782370b8e 0x63e15084688303 0x183c0e5886b06b9 0xe742548897079a) (w 0x1dc40c781a5033a 0x1c2c369896d0de6 0xbbc146828f0e7e 0x1f0415389f506d2)) (q (w 0x129c1f087850f4e 0x2cb40b0859d0f2e 0x9c01d81590256 0x7c02c800d00c6) (w 0xe041d1849a8257 0x151c3ee80f70a3e 0x4ac1fb82370302 0x18c013859d0c02))) (q (q (w 0x7e006801f00b2 0xc9456380131329 0x24141078301152a 0x18e00789e480b3) (w 0x5940b089591085 0x3400f803b00c6 0x56629687948257 0x1c520c0c5a90f49)) (q (w 0x7c09580630442 0x2aba0c8c00d0076 0x39c52a421d8a16 0x7c11a80628443) (w 0x87211ac00d0076 0xe0418d82350ad2 0x59442183b10442 0x4ac02c805d0322)))) (q (q (q (w 0x3400f803b00c6 0x122c1bf8a0880b3 0x169c414808901c6 0x1761d684811086) (w 0x17407785e71035 0x1814044803b0682 0x1641d688431502 0x210c516801f001a)) (q (w 0x16400f83ad0b4e 0x12a446887b281c7 0x2764360849f11f2 0x344148381087e) (w 0x3bc492884281df 0x7c41480e312fe 0xfa2077c00d00b2 0x16400f80ef0916))) (q (q (w 0x4ae248893881df 0x129c2f38443016d 0x2de440809f1036 0x3bc09583a11086) (w 0x164044801f001a 0x33c11d40ef81c6 0x20a4044803b01de 0x38c02c801f001a)) (q (w 0x812077c321019f 0x210c06480e90e32 0x3bc11d8393087e 0x20a407180cf062e) (w 0x33e02c801f001a 0x5640c082ef05c1 0xe041d0854303fa 0x298421781150bd6)))))) (q (q (q (q (q (w 0x193442387f5033e 0x20a406785a307ee 0x33e02c801f001a 0xeac596812d0dc5) (w 0xe843da40e3875a 0x38c3e981311026 0x38e3ee81dd0fb2 0xc443d380e7091d)) (q (w 0x179c25040ef8192 0x2cb4540805d013e 0x1ed424580b680bb 0x2cb402e87d31026) (w 0x38c421848101de 0x82c0ee87d90fba 0x33c00f803b001a 0x1f6422e803b8642))) (q (q (w 0xe8424d405d819e 0x1641fb842f0702 0x3402e81b50fba 0x36067803b003e) (w 0x25b441d81031011 0x7e15688a313ea 0x16ea01dc39d051d 0x1a7202ccaa3114e)) (q (w 0x176009800f0022 0x170a05bc05b0e95 0x8c42e640cf8026 0x2b043ef40e38aba) (w 0x28740e98a0681df 0x56c3b980a10a4a 0x1ea42b1885711ee 0x175c4bc81690e1e)))) (q (q (q (w 0x3441285010326 0x227a095c54b0976 0x266c098c16f10ca 0x15ec09b860d12da) (w 0x1e8c2e485f90af2 0x3409587db0fb2 0xf1c3ed412b8976 0x606006814282b3)) (q (w 0x4ae00680ef0256 0x1c3c3ed81250f85 0xae20c8c91d0faa 0x1f6c3d48ac30806) (w 0x343ea86d70e86 0x644238891d0976 0x1e1a0c8c4bb001a 0x12ec0068191123a))) (q (q (w 0x4ae095800d01de 0x1f5c00685d70fbd 0x35c4fa815a8323 0x1f0c561890108ee) (w 0x67e38787870fb6 0x6d64058a271335 0x201c4cd864913b5 0x1b2c4fa81b50aaa)) (q (w 0x242446c80d911fa 0x175c3c087bd0cba 0xccc25d8979033e 0x16f447a861281b3) (w 0x1a9c0e485690eba 0x284c3b9852504ea 0x1d0c36b833305aa 0xe942a782450a96))))) (q (q (q (q (w 0x24040c98ac30ac6 0x135c25d87db13ae 0x67e00680d909a6 0x1720dac8f70ed9) (w 0x135c2eb8159061a 0x67c00680d909a6 0xe5206cc12b0322 0xdbc112826f125e)) (q (w 0x113c0568ac30b7a 0x142c092890110da 0x100c415854b076e 0x1c3c3c387db1292) (w 0x12ec48e800d0faa 0x3406c80ef0666 0x54414c40d98256 0x49608187c281df))) (q (q (w 0x1e4262838d08e9 0x71c32886550c22 0x5660ad846c8257 0x7fc27983670d41) (w 0x2d4148419188d2 0x5e449d419f8586 0x12f40c840df81be 0x520e9c4ab0323)) (q (w 0x9d40fc4015897a 0x3400e41cf839e 0x138c00684e883bb 0x12c0cc81f88417) (w 0x31406f419985a6 0x72c0d540df85a6 0xa0416989910392 0x18241aa41cb8096)))) (q (q (q (w 0x1fc0bc81cb047a 0x73c14089910392 0x3820e5c04b05a6 0x31c41c83d90a26) (w 0x42405581ab00ca 0x1fc0b2830f0636 0xd2c1a681f90392 0x2ae02582d3039e)) (q (w 0xf603f80df0079 0x7e40fb827b0355 0x108443a85f281bf 0x5c070851307b2) (w 0x11b200bc06b018e 0xe7c1ec80c786ce 0xc6c0558017007a 0x5940bc81090166))) (q (q (w 0x37c03f830f0432 0xd0c02582d3039e 0xd5200bc1ab0392 0x5c13d81c9047a) (w 0x73c06f807f02f2 0x5e055804b05a6 0x11d42db8003072d 0xe30b867308ee)) (q (w 0xd8c01ec9c907f9 0x37e1ac83948157 0x1e62070c5531571 0x1f1a0d5c96512e6) (w 0x1e0a10cc5d70bb2 0x1e4210ec7a514ee 0x1e32110c79510b6 0x176c3c742319262))))))) (q (q (q (q (q (q (w 0x8de4c487a8846b 0x1df211dc5d90f0d 0x131c25e8787001a 0x1cbc0068742848b) (w 0x1df418b879e84ab 0x39c4cf4267801a 0x1212135c9bd13a2 0x120450e89d502ce)) (q (w 0x11fc0b389d484df 0x1bac35181f082cf 0x142c1c0848684e7 0xa642fc80c90976) (w 0x160c44f89b6850f 0x23dc0e38271073a 0x197c27f8501155a 0x225c40389970c9e))) (q (q (w 0x1a0c334802f0c1a 0x215c0088013001e 0xa5c4b685f91286 0x275c25d82b30bae) (w 0x2cb42fc829d001a 0x275c04d89b90976 0x4c008800f001a 0x19410788828543)) (q (w 0xac62ec89d6855f 0xad61b585dd00b9 0xad404e42b980fe 0x64c4788698856b) (w 0x7e40fa82a505a6 0x44007803900fe 0x148c01642c98026 0x344cc8976805b)))) (q (q (q (w 0x6c255801485af 0x66405e82811242 0x3c3418669005e 0x344bb80130022) (w 0x141c00483171372 0x220425d868a802b 0x3c01f8a6f1242 0x344bb80110026)) (q (w 0x2e400d42dd9372 0x2f42938921003e 0x1a0c334802f002a 0x2418b89b9165a) (w 0x4400782d70d36 0x5ac16e86990026 0x5616b869b062e 0x42405ec0b30899))) (q (q (w 0x44007803905a6 0x2400689770026 0xb5c126869885af 0xad400a800d12ee) (w 0x44009800f007e 0x5603f800d12ee 0x740fb42b18562 0xa440e381930a0e)) (q (w 0x18c400080a30ca6 0xa5c14c81df0c7a 0x264406740019286 0x1fc2c18579013a) (w 0x4c008800f0072 0x161a15ac01513ae 0x1a3423a8509053a 0x250c15a80790002))))) (q (q (q (q (w 0xe4017807f0bee 0x4c15886910d06 0x1a64169800f0022 0x544eb85d7052e) (w 0xe64ca89208003 0x42fc84bb098e 0x3c008801313ae 0xa7400d4001802a)) (q (w 0x17425481a1056b 0x3bc2fc85d709ea 0x544eb8001099a 0x4400982b10d22) (w 0x3c5444001801e 0x544eb80130022 0x3bc00089b881df 0xad439081a08003))) (q (q (w 0x15a40098011001e 0xac42ed86930d22 0x275c009800f0022 0x148c28e42b5802a) (w 0x15f42b6809d019e 0x1fc2b482b500ba 0x44009800f007e 0x275a15ac01513ae)) (q (w 0x248216bc0150bae 0xb7625d84c700c6 0x12ec482827b0591 0x544eb801d0bf2) (w 0x16fc4d286128593 0x11544848171161e 0x265434d84bb10c6 0x1a0c334807f0e5a)))) (q (q (q (w 0x544eb833303be 0x4400780130036 0x6c40689208037 0xb5c02e82c9005a) (w 0x1a4401f807f056a 0x26e400085db0d26 0x544eb82b101de 0x6009800f0022)) (q (w 0x415680ef0d89 0x2cb40098011001e 0x5616e85f88003 0x5d419e802909f1) (w 0x24dc15282d10d32 0x742b980cf0ab2 0x1fc362851f013a 0x26c16e8569007e))) (q (q (w 0x1a4400a85f50002 0x3c00880130bb2 0xe200dc5d700ba 0x27428482a108ea) (w 0x1fc14e80cf005a 0x176434882dd007e 0x17400780110026 0xacc14b82950bae)) (q (w 0x404d8b2d0036 0x704517401b802a 0x11a406189470c1a 0xdac04e846b1366) (w 0xbc03f85dd00ba 0x3c01f86830cd2 0x344bb80110026 0x2cb4159801b13ae)))))) (q (q (q (q (q (w 0x11aa00ec0010136 0x1a4c15e82ef031e 0x1a0c017801d120e 0x26c0098011001e) (w 0x6c4eb8b2d0002 0x275c00689770956 0x205448340018036 0x1ab416085e10d26)) (q (w 0x2cb400689770002 0x6e0098011001e 0x440098a3d06fa 0x20544dc401d801e) (w 0x1ab459682c1003a 0xb1c40a401d8002 0x4356801d0136 0xabc4824029965a))) (q (q (w 0x82c26385f90ad2 0x176434885d700ba 0x6c4eb85db0d26 0x44009800f08e2) (w 0x4141078b14805b 0xb6446382eb020e 0x2ac429f83f1093a 0x15a42b980cf0ab2)) (q (w 0x18c38084bb0bf2 0x1a4c016892103b6 0x1742ec85db0d22 0x275c28380090bae) (w 0x1b14000801d0036 0x4c00780110052 0x4047809c8003 0x242b480148013)))) (q (q (q (w 0xa341dd85008013 0x4e411786cc802b 0x27200dc291051a 0x3c01f80010572) (w 0x344bb80110026 0x1ec2000c00913ae 0x22843c040098a96 0x17642b987c8801f)) (q (w 0xdd43a740118bf2 0xa619480008027 0x3a4447815d02fd 0x1e7a016c04b1326) (w 0x1784017c7a9001a 0x2b6c0f940398bb6 0x36c03a8396807f 0x1c1202ec47708ea))) (q (q (w 0x165400040638746 0x148c50d408f8b2e 0x8343d4409b83a2 0x26c3c387e10c12) (w 0x2762918a1b035e 0x3dc10d81690c5d 0x1ac0008a1b0a2a 0x150429f8413086e)) (q (w 0x173413b827d0b96 0x15642c58523013a 0x2140418000813b 0x15b43ee40818102) (w 0x120c1d284908107 0xc3c00040858912 0x3be50e89d4819f 0x41624281670901))))) (q (q (q (q (w 0x7618d83190039 0x202083c21705d5 0x1e8a0aecaa11036 0x137c00041678bba) (w 0xbac0b0832e82e3 0x5fe25587cc82c3 0x22e044808b0659 0x15042a3841907f5)) (q (w 0x7ce2cf895483b7 0x86e2a084430a89 0x201a117c527007d 0x16ea13bc61106da) (w 0x28ba14ec575169a 0x13f40cf8293027a 0x11b406082c30016 0x28ba09ec0c10aaa))) (q (q (w 0x20cfc6251386 0x50a150c58f0b22 0x148c28d8517115a 0x82a158c09b03a2) (w 0x5a410542b58892 0xa619380288573 0x5b627a816d09e5 0x1db2164c5e10ec1)) (q (w 0xc2c3b042d78bae 0x25a44b3800d0362 0x259c185896885b3 0xb2616c87690592) (w 0x41216cc31b0001 0x19f43c941058892 0x288c3e642dd91e6 0x2dc3ba42198432)))) (q (q (q (w 0xb7600682dc816f 0x50a058c0b10101 0x9fc2ea42dd85ba 0xae559802a84ff) (w 0x1d2a13cc27911bd 0x166216fc78f049a 0x4c23442f189ba 0x15ec58740139002)) (q (w 0x1ef446287be8653 0x9143bd432b8f56 0xcbe047851c848b 0x1f2219fc17309f1) (w 0x19ac1cb4341801a 0xd464a185f88687 0x11c425e8341153d 0x42cf80988683))) (q (q (w 0x23aa1b1ca5f0133 0x28404043698956 0x4be09780808143 0x202062c0c50101) (w 0x4a404040eb81d6 0x20609180808253 0xefa091c59d0a7d 0x20fc426437d96a6)) (q (w 0xe1e1dc846886ff 0x140427f819d04ed 0xe2636e851884ef 0x155411f81b303dd) (w 0x1ad438f86ed0036 0x2ec1c481391416 0x1b743cb82c10522 0x77c36e850103be)))))))) (q (q (q (q (q (q (q (w 0x36c31c80e083df 0x12f427a81510a02 0xe2c0cf423f8ce2 0x8fc3c685fb0f22) (w 0x93446884691366 0x343c784ab13ea 0x77c35a871f0dda 0xe261608a0b0eea)) (q (w 0x26fc24283810441 0x25aa1c9c0e90916 0xe4c355439b8582 0xe7e2d9839b0e96) (w 0x67c31c866b00b9 0x140c2aa80e106de 0xb040d188f7106a 0x237426380bb1416))) (q (q (w 0x27d41cd839f0f1a 0x68c16083890f32 0x1dd435a871f0dda 0x297c142405d8f2e) (w 0x67e02582d10a4a 0x150419685a30055 0xa8c1398abb01ca 0x10f41038189035e)) (q (w 0x54199819f0f22 0x1e4c2d986b50e3e 0x14042aa85491202 0x20d43c5804b05a2) (w 0xa1605d82908057 0x183c005802b0d75 0x3841b78657050a 0x1c7c37685010a06)))) (q (q (q (w 0x3f43c6402b8d6a 0x15cc42c88fb035e 0xb14072839881fb 0xb4454180fd0f22) (w 0x15243a5878f0c6a 0x209444a84a90956 0x28bc23481a909fe 0x6742d986ed0c1e)) (q (w 0x25b401581a5112e 0x3f638f89f50d6a 0x1e342b984c704a5 0x1e640cf83930f22) (w 0x1e2c006874b0286 0x21f43c78333057e 0xa3c10084ab05fa 0x199407e80bb1366))) (q (q (w 0x1bb401581a50c2a 0x1d842d986b50e3e 0x1e42015c9f512da 0x3f64fb82a313fe) (w 0x3f406480e90461 0xaf43c48195054a 0xc5c3cc40fd8f2e 0x1dd415e878901fa)) (q (w 0xac02e87610f2e 0xb2015c77500ba 0x176168802d8916 0x1c7c3c582bf0e96) (w 0x3f63c481df0d6a 0x3a4151808b167d 0x12ac3a5878f05a2 0xdd423488950952))))) (q (q (q (q (w 0xdfa045c5f501fa 0x1e4441d85d7116a 0x27d438f86ed058a 0x50e49880c9098e) (w 0xb443a58a37057d 0x1e24045878d0286 0x22e0ef86b50e3e 0x43c98559129d)) (q (w 0x182418983150bae 0x27b42ec878f03ba 0x1e5404581438502 0xaf40a187888117) (w 0x22e3ca87970116 0x149c02581910f19 0x1d2c468878b01fa 0x12ac18b846b0182))) (q (q (w 0x22c3cc800d0f1e 0x604479408b8f2a 0x1c7c44e89970a62 0x27d416085010d6a) (w 0x22c3b086dd12da 0xae3ba87970056 0x112045c4d70e79 0x20d40d180fd912a)) (q (w 0x201c30d8375078a 0x1e2c38f86b508aa 0x2c2c27f85530aaa 0x9620a1c78b06ea) (w 0x1d8423a83810a4a 0x1dd423885b303de 0x4d44ae418193de 0x65c27a821f08d6)))) (q (q (q (w 0x5340c084a90db2 0x53648486b50dda 0x20dc27f819b1221 0x10d402c41818c62) (w 0x11dc47e818100b3 0x1c7c37683b708ea 0x343cc89090d6a 0x91c3fe41818266)) (q (w 0x133c43185c103ca 0x6043c5845511de 0x293c36a80f30266 0x242435a871f0dda) (w 0x15240068799078e 0x18442b988e68303 0x16843534191872e 0x25340a6873d0dba))) (q (q (w 0xd641c885030f22 0x1fa431888370322 0xf1c35a871f0dda 0xe0423b80d70302) (w 0x40c0a183b708ea 0xa5400687991212 0x53421a85f8829b 0x5364b2800d0f32)) (q (w 0xae20c0c4cd1095 0xe040ff41918882 0x342ce878f0a2a 0x5320cac78d05ba) (w 0x5363cc878d098e 0x11d41c089a105b9 0x1e34263814d0f2a 0x5360ca87990056)))))) (q (q (q (q (q (w 0x11ac23489b31461 0x66e1568796832b 0xa6c04c80c91089 0x1d2c15b82dd12ca) (w 0x97c0d787970916 0xac42883a50a36 0x4143f84099829a 0xb7a082c851074a)) (q (w 0x122c04c8799001a 0x62204cc14d020a 0x70421e8105840e 0x18a451789970cb6) (w 0x30c1ce83cb1146 0x11ac4d985dd06ee 0x1bb415684ab08d2 0xac3cb86b50e3e))) (q (q (w 0x340cfc78f029b 0x120c128808a8353 0x6bc0648761007e 0x251c48f8ad10dd6) (w 0x1e542ac8541150a 0x66c14385690ae6 0x1e4c2ec878f052a 0x1e6401587890bae)) (q (w 0x1e5c04c87910352 0x1c7c56882be807f 0x122c3a587970d6a 0xac3c483b7007e) (w 0x17ca01fc0990f22 0x12a41a9834f0a92 0x2ec0c781130796 0x724169804b0166)))) (q (q (q (w 0xbf455f828f0916 0x18a40c986dd0cce 0x228c4b6801513ea 0xac0cd803f0666) (w 0xfe35a871f0dda 0x343cc84c706a1 0xac3c7819b003e 0x1ad438f86ed029a)) (q (w 0x1e3404c87910f2e 0x7740cf403f807e 0xaa045c03f0a0e 0x1e54292876103de) (w 0xfc04587910a42 0xa0438485ce8057 0x38c07b403f8a46 0x72045c58b1436))) (q (q (w 0x1634300853f0882 0xdd458540998c0e 0x2b820a6c02b0f16 0x103c20382771346) (w 0x50c4cb405580aa 0x2ec02a887d0bae 0xdd4234889508da 0x1ad4015878b029a)) (q (w 0x20d202ac6ed0e3e 0x50e015878b034a 0x1e6400684ab0f1d 0xdd4234814300aa) (w 0x1412015c02b0f16 0x15644b80e1034a 0x13cc27a840900f5 0x148422d85ca80f7))))) (q (q (q (q (w 0xc4c18a80008287 0x66e07482c4829b 0x3ba0cfc41b08bd 0x3be242848101ce) (w 0x16c20d4c2d10335 0x20e4c5cd129e 0xcba0f7c4d709a6 0x116c0004207863e)) (q (w 0x5c626e81708463 0x966287824f0a15 0x13d213bc0c10ea5 0xa1e25e867101ea) (w 0xbe25e84c7005d 0x1704112824b0c25 0x149443d42258b76 0x14340c385368497))) (q (q (w 0x24ea0c3c54b0806 0x24fc16880a90192 0x129451480d9022a 0x12a42f9892b093e) (w 0x182c15f89b30eba 0x1dcc280828b02b6 0x1b5c38782fb11ee 0x16cc19982ed0e86)) (q (w 0x158c1ba854b0a62 0x106405540a9801a 0x12a402585f307b2 0xafc29289b30eba) (w 0x61c30586a50faa 0x1dcc1f0815b0cae 0x23dc0548501112e 0x1b5c38782f905f6)))) (q (q (q (w 0x16cc19982ed0e86 0xdd41b3854b0a62 0x2a6006856306ee 0x2055c12d1039) (w 0x263425084a50882 0x15b43e340ab8156 0xc7400040d98f92 0x8245234115863e)) (q (w 0x2c7a0c3c5910a82 0xa6e1f8855f096a 0x1d0c36b823f0f85 0xbf211fc9b30f9a) (w 0x1894333861d08de 0x68c16089270c52 0xa6c17a8ac2856f 0xbd214dc2ed118e))) (q (q (w 0x4843ed8ac30152 0x5fc589829b0be6 0x1f7c25482db0f52 0xb6c05441218fc2) (w 0x209428082190076 0x14c43a1870f057a 0x1f843d487df0a96 0x2b6c29287d48077)) (q (w 0x1a8c0c481af0382 0x1e1c0b081fd0dd6 0xb44016823e8153 0x124c55d80a9052a) (w 0x14043b986350a92 0x1d7415b8897145e 0x27d40c787b7073a 0x25b4234880108d6))))))) (q (q (q (q (q (q (w 0x1d0c36b870f11a2 0xe2c4d987db05b6 0xbb43f08b130fbe 0x1d0c387815b051a) (w 0x1ea458981371366 0x48401d84690fc2 0x1ca42ad402d8c16 0x12a40bf84ff0a92)) (q (w 0x1c3c0ad8ac308d2 0x1f844d4829f0e86 0xa3c05d87a90f32 0x2c4c3cc87a905de) (w 0x342016c02d0fc2 0x130c1b4403b889e 0x35446d83968153 0x55a068c47508ee))) (q (q (w 0x18d40e2811901a6 0x2b447c850f0972 0xb0c07f41198c9e 0xe941ec804b0eba) (w 0xe5408c87d50a4a 0x13ac27880d10f86 0xe740ad846b0956 0x18743db804906de)) (q (w 0x112c22a844f0cd6 0x1dcc11288970c4a 0x1c3c0d1819d034a 0xb419987430dae) (w 0x1f7c27f83670a02 0x12627f83770fc2 0x12cc3a1870f0861 0x12628084ff0092)))) (q (q (q (w 0x34622784bf09e5 0x292207fc12f05d5 0xdc427a41198a46 0x55e5a8873e8243) (w 0x22a0bfc3751431 0x10dc1418001061e 0x17342e580e304a2 0x162c2ac85410a7e)) (q (w 0x38e2eb899a8117 0x1c8a0e2c5731421 0x5fc3934225857a 0xe0448a872682ff) (w 0x3a44c984890916 0xc5c3a184c70e56 0x25e411fc0970976 0xb0c38982ad0e36))) (q (q (w 0x8fe11f84f884a3 0x952112c2510449 0x9464bc84bd098e 0x894048809314e1) (w 0x24411f87128123 0x6e2048c093012e 0x2440dcc723044a 0x206040806a8123)) (q (w 0x1d0a11fc2d30779 0x1824302873b038a 0x9540d080e2838b 0x13ec25484ab0e5e) (w 0x1c40278093012e 0x144029806d00de 0x180425d8978809f 0x16fc2b485730e86))))) (q (q (q (q (w 0x25c0e2804f0e76 0xa0411f404f812a 0x13e02781b880a3 0x1ccc128872d0e55) (w 0x5fc0ab8717009e 0x14e4a285f8809f 0x6bc04882970e35 0x13e39f8225009e)) (q (w 0x174a036c2451449 0x22a037c41d0872 0x182429085591492 0x22e2938a4880e3) (w 0x1f2a048c4b50341 0xbfc3cb80910bc2 0x162c0384091860a 0x7744ee86d880e3))) (q (q (w 0x2643fb40938c12 0x25e3e98559012b 0x77425a827f0db1 0x156404885f3012e) (w 0x22443da40978c12 0x156429f803f0ee2 0x9a01fc0710b16 0x40b2830f0792)) (q (w 0x51c0c38093092e 0x25c04885f3096e 0x1fdc3048559007e 0xfc3e985590132) (w 0xfc04a87d280e3 0x4441e440958ab2 0x24c1878169004e 0x1c429f82a1012a)))) (q (q (q (w 0xfc04b80910be6 0x582013c6090ab2 0xfe0438089022a 0x4a408f83ef00d5) (w 0x5c2038c217041e 0x2aec0b84091864e 0x122c07740938c02 0x274a04ac525074a)) (q (w 0x7a2018c031006e 0x1bd201bc70b0582 0x1bfc12e80950062 0x25e01b86e516a6) (w 0x1bd450f88b10dd1 0xd4019825d0062 0xdc3728b530dfe 0xc638580970dc2))) (q (q (w 0x1e62019c3190001 0x70c3b540358bc2 0x176c0154037836e 0x181c1788032812f) (w 0x26629283628067 0x76c043801903b1 0x662a3844109ce 0x6600c825b015d)) (q (w 0x225a017c02f0f39 0x13c40340af809e 0x3be027862481c7 0x18a202bc04f00ad) (w 0x13c30a4111809e 0xc40278078823f 0xc4027862680f3 0xc402786168253)))))) (q (q (q (q (q (w 0x13c01884b8828f 0xc402787e882af 0x61e018860e82ff 0x2572003c031000d) (w 0xc40f241a18062 0x13c01889b6836f 0xc402789b48373 0x766027899c838b)) (q (w 0x56e018804f02b5 0x1aa2085c04f0215 0xafa0edc04f0062 0xc41e541e5809e) (w 0xc41ce41e9809e 0x13c3fe4225809e 0x13c26d423f8062 0x13c12942518062))) (q (q (w 0x13c4cb42538062 0x13c01888ec84ab 0x976027861284b7 0x204213fc04f06f9) (w 0x13c35e4283809e 0xc4027801e8537 0x13c01888c2803f 0x13c018818e857f)) (q (w 0xc40278072831f 0x6e027801a80e7 0x566027803102b1 0x4ae018804f0255) (w 0xb7e018804f145d 0xe018804f0005 0xbee02780311149 0x5b200ac04f0029)))) (q (q (q (w 0x13c111416d8062 0x13c07042238062 0xc4027813c81c3 0x13c0188194827b) (w 0xc4027807a832b 0x15602780548063 0x25c203dc04f056d 0x55c057404f809e)) (q (w 0x61e0c380ae856f 0x1e12193c8870f59 0xaa64b387710552 0x2a6425e800d0f95) (w 0xfdc578432d8f82 0x1ffc11e811501fe 0x20c3ec40ff8466 0x8ce28687d48107))) (q (q (w 0x8f63ec82ad0f01 0x9c2197c4390911 0x1efa1a9c0790cc6 0x64429f43418682) (w 0x7dc11c81f88323 0x8e616088dc83f3 0x1e0a1acc3a71265 0x14521b1c7a50566)) (q (w 0x1be140852300de 0x61e05d80c3030d 0xe5a1b4c3770959 0x5ac08643719032) (w 0xdf60608756821b 0x13d21bfc2d312a5 0x1743d74389897a 0x64430043938eaa))))) (q (q (q (q (w 0x21ccc5590b1a 0xbc61788323064a 0x2c8441443238732 0x1f5400687c48733) (w 0xe7e4148028873b 0xe642ac85df0f8d 0xaf4177833704c6 0xa43e586030f1e)) (q (w 0x4ac11783268733 0x78430f82630ed2 0x64c4ef81af0306 0xa7c1478297066e) (w 0xccc36187b91356 0x1f2c177877d0566 0x9c4330863e8307 0x187c05180dd81ba))) (q (q (w 0x183419b895b03c2 0xe643be82970532 0xa3c2ed89ad0f9a 0xbbc15e85b3053e) (w 0x1f120c9c7cb0f1e 0x11c40c9422f812a 0x176c1cc87cc8327 0x60e3c781930306)) (q (w 0x13143068353066d 0x1f144d5818515a2 0x6ac1cf890d0efa 0xaf42d981830976) (w 0x64e3c782ef0f96 0x6ee0dd839f0ef9 0x78405180f501b9 0xa6430683370c3e)))) (q (q (q (w 0x26ac14f828f052e 0x6ec1cf877d0326 0xbbc16d87cb057a 0x12ec0c140a38f92) (w 0x6ac3e482db0146 0x38445f40a385b6 0x196c32b811101bb 0xdb427f40f58d86)) (q (w 0x190c003811f01c2 0x29408d86450c8e 0x3d450a82e1029e 0x4d417786c3033a) (w 0xce419b82650bbe 0xbbc14780a30c1a 0x28e3e5829f057a 0x202052c30d019d))) (q (q (w 0x1c400083eb022e 0xb72038c215041e 0x3b4244408186d6 0x1e7c15e8136819f) (w 0xc5c051879e81eb 0xca08bc3210f1e 0xc640b840338636 0x1814326801c8237)) (q (w 0x7647987c70356 0x7c0458037052d 0x99c2ac858d055a 0x141c19986c30f92) (w 0x1ee447987c70f5a 0x744b287cd0c0a 0x2e400f40378f96 0x4d418b877c826b))))))))) (q (q (q (q (q (q (q (q (w 0x1ee44b287cd006e 0x763e586c3003a 0xf1409e81d912bd 0x13fc0d181a508d2) (w 0xde1ba8455106a 0x10241c2818708d9 0x21f41ba83c50782 0x3f441a819d034a)) (q (w 0x3f641a81a306ea 0x3f430d81d908d1 0xdd43618835034a 0xe4414d401d803a) (w 0x1df421282ad08ea 0x1ee4361830b014a 0x1f2c00e831112c2 0x13bc52085ba81fb))) (q (q (w 0x9dc16180f909da 0x122424580c90ea6 0x216c3d683810902 0x15cc3e586c3006e) (w 0x2c84197414f8976 0x1824140855911be 0x2942fc80110ad2 0x27d445181c482e3)) (q (w 0x7040e18171099a 0x247c14b87c70192 0xab456887690bae 0x2943e6877d084a) (w 0x7407e83110616 0x7ca00ec7cb0d86 0xab407ec0a510d2 0x5c600e87c50f96)))) (q (q (q (w 0x258c0b8830b0ef9 0x7440f9814c8307 0x64e302891a829b 0x64c3e681830469) (w 0x60e25d801d0f8a 0x181418c885305b1 0x64c0c182188327 0x60e00e87c50976)) (q (w 0x64c3e6830b12c9 0x6ee00e87c50357 0x176c3c781710431 0x64c3e681bb0efa) (w 0x13e20b8c01d0f8a 0x520d0c1a1009e 0x68415685db034a 0x1b0c47e88d913ea))) (q (q (w 0x5c43dc81030666 0xab40c987cd06a2 0x60c3e5801d0f8a 0x23c4f841bb8f92) (w 0x6ec1878475052e 0x1df415685db0f1e 0x64c3e681830f96 0x5c43dc801d0f8a)) (q (w 0x60e0d1801482e3 0x743e281ab02e1 0x6ae17f82dc82e3 0x2020ddc9f502ed) (w 0xc4418d820b088a 0x1df41568297035e 0x5c423884e1022e 0x2063e5801d0f8a))))) (q (q (q (q (w 0x11043d688d70a7d 0x45e27380990892 0x5c20e1c4a90329 0x1f1c08b81c582d2) (w 0x1ee408d87cd0bae 0x743e281710102 0x176c07e878e822f 0x3640a6877d055a)) (q (w 0x46c3e687cb022e 0x1f140b880810f72 0x6206cc5b3003a 0xeb422482110616) (w 0x284c3e381c509ce 0x1f3406c8769046a 0x5c404087b90236 0x254200cc01d0f8a))) (q (q (w 0x1eb206cc2810a46 0x15240a1850306ea 0x3643b481a311ee 0x18240e284e7011e) (w 0x1ee408d80190f92 0x743e281710102 0x7630183228033 0x7b2040c85703d1)) (q (w 0x23440908047066a 0x3661d08000808f 0x3f60748a0d0911 0x13cc23a84270061) (w 0x45e0718a908063 0x1b0c2298137015d 0x1f2c00c879f057a 0x1e3c19280988287)))) (q (q (q (w 0x53600c879f0146 0x13cc19f8247015d 0x91c1b9841082e3 0x1eb409b80af01c2) (w 0xe2c3618143029a 0x28c31a87c7057a 0x17d400c879f0f96 0xa3409c80e0829b)) (q (w 0x4e60d188f70472 0x5c42a483f309fd 0x50c0a683e10246 0x18ac33c87c70716) (w 0x28c31a81390ed2 0x643cf82bd0bea 0x1df2091c6c30f96 0x1e3c0aa832114ee))) (q (q (w 0x4e600c879f0146 0x13d4057813b1171 0x5fc0b7813913d6 0x178c1c580ad053a) (w 0xaf42fa80a30c6a 0x1b0c3e580190f3e 0x382056c1230f8a 0x1b0c31a80ad026e)) (q (w 0x643cf82bd0146 0x1d02056c7cb0bea 0x251c3be41238ae2 0x14dc2b58321038e) (w 0x19dc32a820307e6 0x1e3c0bf80790cb2 0x284c412838b0146 0x2a8c0918501033a)))))) (q (q (q (q (q (w 0x643cf80ad0a96 0xd6c29b41398272 0x4ee32b86750406 0x3d63e5801901e9) (w 0x55a0a1c4051049 0x2bc01d813b0262 0x48c09c80f50286 0x20942a58501033a)) (q (w 0x28c361838b015a 0x1f2c00c879f057a 0x1f140f18ad68077 0xc843be8a7504a2) (w 0x1f1c15e86c30702 0x180c17887b9003a 0x28c3c7803b0f92 0x2b600c879f0f96))) (q (q (w 0x24343be82510f89 0x11d40aa84bb0642 0x1f1c15e86c308f2 0x180c17887b9003a) (w 0x28c3c7803b0f92 0x3d600c879f0f96 0xb54236819d030d 0x1eb41ba88350706)) (q (w 0x1ee44b680f5015a 0x180c00e82f10f8e 0x1e3c361803b0f92 0x7600c879f0146) (w 0x95430d845516c5 0x8b444a81a303b2 0x21f41ba883511a2 0x90a01dc9f512da)))) (q (q (q (w 0x1b0c01d40ad84fa 0x3d600e87cd0bae 0xd440c2822f12c1 0x1f2c00c879f057a) (w 0x22d2091c01d0f9a 0x26c02e87c512c2 0x1f3400c81230efa 0x1ee204dc01d0432)) (q (w 0x17e421a8583045e 0x48e00e87cd0996 0x48c08b818102ad 0x2bc2d987ad0136) (w 0x743e681370d86 0x643cf87cb057a 0x23dc3b481e50ea6 0x4dc2eb86c304aa))) (q (q (w 0x1f2c15e801d0f9a 0x16cc07a80190f3e 0x48e15e860c8137 0x1e7c091896d0135) (w 0x45204dc7cb0032 0x15142a081610886 0x7043e241159576 0x7d416885250efa)) (q (w 0x1bac0c481af04e6 0x12c08a81fd0d46 0x3040ca807b0ed2 0x154c2f984a904ee) (w 0xa4428082ed0a92 0x1e3c15e86c3051a 0x48c3d682190146 0x7430587c90f3e))))) (q (q (q (q (w 0x70a098c7cb0032 0x643cf81230d86 0x24c43dc41398f96 0xd5c05880c900c2) (w 0xffc0c380b304ee 0xbb446382e7051e 0x1f3415e86c30be6 0x28c3c782170c16)) (q (w 0x86400c879f0f96 0x216c3e24061803a 0x2841b28ad30702 0x14ec27f836702b6) (w 0x85c09c80610a92 0x8643e680a30f1e 0x743e4879f0246 0x1860ce87cb0032))) (q (q (w 0x1f14008814f12c1 0x1e3c368803f0132 0x8643e6879f0146 0x4600c801d0f92) (w 0x96c27584f10691 0x90417a856909fe 0x12a42f982ed0606 0x67415e896d032a)) (q (w 0x68c3b480610022 0x26c3e4860b0262 0x1b0c07a87ad0246 0x4dc10c80a30f1e) (w 0x1f2c15e801d0f9a 0x2b2008c0190f3e 0xa4a00cc301041e 0x42011c0210046)))) (q (q (q (w 0x3400e403f8bb2 0x2600487b280c3 0xa3a04dc11b0325 0x51c34740a1857a) (w 0x1504038853e8147 0x209c049819080e3 0x24e2ac86030b1a 0x2b62ed86fd0bf1)) (q (w 0x2c607482d10545 0x122421c83c90761 0x92c0fc8a6681eb 0xc7c000411b83a2) (w 0x175c3d18559150a 0x176400885db0f12 0xa9c15e80871626 0x740498166810f))) (q (q (w 0x21e15e8087001a 0x2c4a098c4a70021 0x12242ff81ef007e 0x25a415381cd01d2) (w 0x5a4222807e807f 0xbc23b879c8273 0xa8c02e813b8192 0x1d3415282a712d2)) (q (w 0x2c4a0a1c2bd0586 0xa9c014831f015a 0x141c4d8850c815b 0x53e01c8788829b) (w 0xbc28380870159 0xaf4161874d00ba 0x25a415381cd00fe 0x524055407f8286))))))) (q (q (q (q (q (q (w 0x44084817d027e 0x11b425484ab0166 0xe041ec836708d2 0xbc01c84750f12) (w 0x1e7402582a50112 0xaf4161874d00ba 0x1fc4b482a708b6 0x340e9801c80ff)) (q (w 0x12c03f814d0f52 0xb0c3a6805d0f3a 0x6bc15e8969054e 0x1d3402e813b0286) (w 0x25a415382bd0586 0x1ae425581ba80ff 0x149c00887a50716 0x1e74017807f03ba))) (q (q (w 0x1d344b482a700ba 0x1fe28382bd0586 0x15dc2ba8151036d 0x242c40789f310c6) (w 0x2c2043c79d005e 0x1d3401fc2a7007e 0x1e944b482c3010e 0x2ae15e807f0f36)) (q (w 0x12ac056c4a30021 0x223c084847d127e 0xe0405f83c30082 0x23bc0b584a90156) (w 0x141c4b482a510c6 0x1e9404380e908aa 0xb0c3a6807f0f36 0x42055c2a7057a)))) (q (q (q (w 0x12ec4914109893e 0x1e9404380e90156 0x1e6c161874d054e 0x173a043c2bd00fe) (w 0x12d413e897d119a 0x15640ee849f0db2 0x232426087a30022 0xe04043839f1626)) (q (w 0x3a44b48489017e 0xbc15382c30e9a 0x1fc28384bb057a 0x1b6407f80188157) (w 0x28cc2ec801102ba 0x53c2eb87a30ab2 0x25a4153839f1626 0x2c200cc087057a))) (q (q (w 0xecc0a7831d0272 0xa9c05f8019088a 0x141c161874d12d2 0x1e6a00cc2bd00fe) (w 0x2ac15e807f110e 0x1d3401f896880ff 0x1fc3ce82bd0586 0x46a00cc2bd0032)) (q (w 0x11ea01fc04b0a4a 0x32407289c710d6 0x7442eb87a3058a 0x53a03fc19b0f3a) (w 0xbc03f87a90642 0x1d3400c87a10336 0xa9c15282bd0586 0x177400e401992d2))))) (q (q (q (q (w 0xb243b8400d801a 0x1fe17287e0803b 0x1f62043cb3d0f69 0x3343e040ab8b92) (w 0x276049809c819b 0x18a072c3630fb9 0x9416f40638b2a 0x3fe29281ca804b)) (q (w 0x5a010c021030d 0x63c23540178a4a 0x4e62b982528237 0x4209dc83f04a1) (w 0xfe4008413f87e2 0x52626980108287 0x420a6c3f70021 0x12d4008415589ae))) (q (q (w 0x4b6096801082bb 0x42093c1270021 0x4bc0084161896e 0x59e2508010825f) (w 0x1c2008c4a50021 0x131c09c407183d6 0x11b414485028273 0x5f62bf884082e3)) (q (w 0xf920c0c091073d 0x29c24a85dd0802 0x19cc33b864101b6 0x29e21383970cda) (w 0x2441d68a2d0911 0x1e92014c0290b4e 0x343ec409193f2 0x5cc0b782b6830f)))) (q (q (q (w 0x6463048118831f 0x5560aa81490001 0x243c2f98595033d 0x64630482ff0322) (w 0x23c20cdc6091689 0x54e06082bb02a6 0x1824140830d0391 0x70e0ae806a8377)) (q (w 0x7163ec818714a5 0x65a0e3c45709e5 0x70a0e5c409081e 0x105c01e41c382c2) (w 0x1d6a01ec13102ce 0x17743ec41cd8556 0x776097816683a7 0x11da00ec2c10039))) (q (q (w 0x11c406482ad048a 0x78e46780ac83c3 0x2ad41e9810f127e 0x1a420d804b04ea) (w 0x118423180010416 0x2c1400c82a508e2 0x112c35281e10552 0x5ac34f80ac83db)) (q (w 0x131c0cb84f90952 0xa94467806100fe 0xaa4582804b03df 0x10ec22586a503c2) (w 0x43443141f383da 0x2b403f893f098e 0x119420d88cf00c2 0x10ec0f9848d010e)))))) (q (q (q (q (q (w 0xa9423881e103da 0x1a94225808d160a 0x7bc07881e2815b 0x42078cb0508e2) (w 0x12c0788163119e 0x22423084630836 0x2c1422586a5015a 0xca40db40898552)) (q (w 0x133c23b8151009e 0x11544f98863107e 0xa027c8fd098e 0x49c0084003855a) (w 0x26604c877e815b 0x19bc0b5893b010d 0x11d427a80b30192 0xa94234846b08ee))) (q (q (w 0x3c63c28b050552 0x13d4086c16b1225 0x2c14152810c82a3 0xdbc1ca850a821b) (w 0x15c28185b50ce6 0x11ac06182890446 0x43427d842908a6 0x1ac4152838b02a2)) (q (w 0x122c154804b076e 0x3c2086cb05019a 0x122c06682450956 0x2f415482a51296) (w 0x64c3bf40bd80c2 0x13d41c484bb021a 0x1843c282a70956 0x2c1405e816b011a)))) (q (q (q (w 0x26bc52440bd8f0a 0x21c40fd83090316 0x149c02886070636 0xa9c15280bd0502) (w 0x1e1458282a90096 0x18cc0bc808e817b 0xccc17b83550116 0x149c0fd818b0b66)) (q (w 0x3c6028804b0502 0x97c0cc859501fd 0x3fe02885270502 0x62c44689af01e1) (w 0x144025828103f6 0x1e1458282a50a4e 0xf5a028c2a70552 0x24fc00883610d4a))) (q (q (w 0x17e2078c48b0226 0xe04078810d848a 0x8ec2b9885b02c2 0x1fc02582a50efe) (w 0x2c141548051011a 0x24ea078c0bd0f0a 0xf6406483671632 0x22449883810227)) (q (w 0x149404a80cd00da 0xaa402582a501e2 0x14458280bd00fe 0x44c49840f18f0a) (w 0x149402582a50112 0x254028807f019a 0x2f43c28b050552 0x2241c0806c8113))))) (q (q (q (q (w 0x1e1458282a9012a 0x3362eb823c8113 0x122c089c6b70e69 0xaa402582a7054a) (w 0x4340788785160a 0x1fc044877f0ae6 0x1e14028808d017a 0x2642b985f88113)) (q (w 0x1fc15485d7047a 0x5e4028808d017a 0x2c1412282a70112 0x217c24040998f0a) (w 0xf5c582848b0896 0x5c41b3850b0702 0x254245877f0ae6 0x12c044816b0132))) (q (q (w 0x2c1405e807f0552 0x1463c28051011a 0x182044c13f0211 0x23602880871332) (w 0x1fc2eb86b10075 0x1460288087011a 0xdfa043c14d0a7d 0x122c39a408d860e)) (q (w 0x50c008409981ce 0x49c083814b018a 0x3161568050817b 0x10c0bd81610179) (w 0x17643ec87970daa 0x31415385d70bb6 0x17843cb404380fe 0x3c6030831101cf)))) (q (q (q (w 0x10e06282a70086 0x1460288b050399 0xa0439886090119 0x10e0218050811b) (w 0x1aa07fc0ff0115 0x14fc5028107827e 0x41e083853e821b 0x292043c59f010d)) (q (w 0x54629f814b829a 0xc4403080c501cd 0x47c3324163854e 0x47e25984b105fa) (w 0x12ec260814b0211 0x16bc038414b91de 0x5540848167029a 0x1f0455d814b0956))) (q (q (w 0x234c4098a3f0fb2 0xa9c3e985db0f2e 0x3143da87dd0086 0x292038c16300fe) (w 0x2bb40a5c1510b3e 0x8f4041888a82a3 0x1fc06287dd0f6a 0x10c153815102c6)) (q (w 0x314038816300fe 0x1c60b1807f0bb2 0xa9c02181ab0be5 0x151407b81f68107) (w 0x149404180f78dbe 0x17cc17f804b054a 0x14402180710d4a 0x7da0a8c2a70552)))))))) (q (q (q (q (q (q (w 0x1d140a082e306f6 0x19c02586df0a8a 0x58e2f982ff00d2 0x1172006c00d0fc1) (w 0x58c11e85f305fe 0x31403482a502a2 0xaa402880430d4a 0x20a0a8c071054e)) (q (w 0x5440bc8001159a 0x10c03886a508b2 0x4fa041c2a700a2 0xbfc3cb82dd0bc2) (w 0x108c06282a70be6 0xb72041c0430106 0x12c152852501ee 0x54615480510086))) (q (q (w 0x7c41e7834f1295 0x1d140a082e303ee 0x54416e86df0a8a 0x12c1528083082a) (w 0x19c154805100e2 0x10c2f982ff00d2 0x176403f4083854e 0x31407382a70622)) (q (w 0x20e041815d02a3 0x181403f85d902b9 0x2ad20b1c2a70106 0x1c402582a50696) (w 0x20c03482a900a2 0x12c089416b854e 0x5040af41138916 0x19c1a681128283)))) (q (q (q (w 0x44e1a682a680cf 0x175c3ec813f0bdd 0x28cc37b415f8c0a 0x1f64534873514d6) (w 0x10541e785d70226 0x17640af806706f2 0x12c02182a502d6 0x1fc02882a900e2)) (q (w 0x58c15380830c0a 0x4fc07b4067818a 0x3342ec80690296 0x181403f804b054a) (w 0xa9c02185250106 0x14403882a900ce 0x21c109801680cf 0x1a610d80a4802f))) (q (q (w 0x5c53580838282 0x31415280cd034e 0x14402180710096 0x1ac13d85f5060a) (w 0xa9c154806702c2 0x314078807f0bb2 0x33403f4017854e 0x5c2f9860500e3)) (q (w 0xa9c0218067060a 0x1ac1078068819b 0x44c53580bd00d3 0x181403f80cd0bb2) (w 0x19c18280170be6 0x1440628043054e 0x10e0bc8098802f 0xcc42f9819f05d1))))) (q (q (q (q (w 0x1463048345028a 0x1c2033c1430a7d 0xa9c00b80c5004e 0x4ba00bc15100c2) (w 0x1c609380670e22 0x1dca03fc14d0211 0xb204cc7a9058e 0x13043e140bd8bb2)) (q (w 0x176451140c5897a 0xfd41048000819b 0x3de150870d1106 0x29a01ac5d90069) (w 0x2844f041138ff6 0xfe168803e8143 0x1c6038812d0541 0x542008c13f0022))) (q (q (w 0x1db2097c0610642 0x32c07c4141812a 0x28c2c340b5816a 0x32e45589430147) (w 0x298a07cc6d5020d 0x4b40b3410789a2 0x16842cf81438002 0x5464a182fa828b)) (q (w 0x1efa0afc8950eb9 0x175c0da416391c2 0x5c62068a9c82d7 0x5fc0ab80dd01c5) (w 0x14940e883dc81bb 0x109c214847482f7 0xcf411383388317 0x666257896e8327)))) (q (q (q (w 0xa4a0cfc2d5015d 0x566060888902b2 0x9520d3c20f0229 0x131c15f41ab8246) (w 0x2b044b689f5122e 0x40c0ed41b59042 0xe2c2eb80590f02 0x22bc560896d13ea)) (q (w 0x6de016801713c2 0x6d6195898f0369 0xfc41f81e504ad 0x5ac0ef81b5076e) (w 0x27840dac02d036e 0x4aa0e6c549036f 0xd4406b81a3033a 0x131c011807d128e))) (q (q (w 0x18e405d80da8257 0x175c3eb80e10142 0x24c44fa81590256 0x141c0da81631356) (w 0x644f0802d0046 0x182c0e685f305da 0x2bc1a184748143 0x131c1ba836f0316)) (q (w 0x11a40cb883f13ea 0x141c0db816302e2 0x574035821f005a 0x2f405084a902c2) (w 0x1ec404a87568143 0x263c2eb803b03ca 0x5ac016835f03be 0x2842a480bd805a)))))) (q (q (q (q (w 0x68c0a080088257 0x54c3ab828d0076 0x2440118ac10a96 0xb400c85f305da) (w 0x284305812b017a 0x2403d81408047 0x1d5c09b803b0236 0x152c2a986cb02a6)) (q (w 0x8c25480911582 0xb6c0168019017a 0x4e2011c2dd0142 0x1f3c263809190ae) (w 0x2b0441f85d70f7a 0x11a2050c02d0046 0x8fc06f833d09da 0x19b448e8a5b099a))) (q (q (w 0x269409b80370506 0x11c42eb87cf0a16 0x2b9c41f8ac10142 0x278400c802d0046) (w 0x8c555802c8047 0x28621980ca8047 0x2f63c180e508ea 0x17c071866d06e1)) (q (w 0x1dbc29782c7076e 0x147c28a81af03a2 0x11d421a88570702 0x15a4367850712da) (w 0x7440f3876e80bf 0x147c1168229035e 0x215c00c838104aa 0x2f402f81cb08ea)))) (w 0x14c401683410f7e 0x15a436780230a0e 0xbf 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,13825851550),(1,20106642474785449448297800282985971736),(3,1787965338231652356),(4,1080992566852034632),(5,3758383124),(6,8456700011),(7,1053942375946723382),(8,72846488553451071154380890),(9,13423018076),(10,288262265747308548),(11,1491001),(12,12885893177),(13,32946032777860114609897476),(14,11275280441),(15,4464575984431777824772),(16,342309858516942869),(17,139654084772032),(18,310772565826306066),(19,132506923311224),(20,140203236450487),(21,1523770),(22,139654084427902),(23,117660629852224),(24,269899341715566602180968677380),(25,140203907539137),(26,17047175259),(27,66528037380100),(28,12885426235),(29,7114137604),(30,70730720777159580685910106),(31,72544072477968894795260057),(33,7933005281334423445657),(34,145138219417609),(35,457383367937459876666785819631862218522648),(36,139654083887212),(38,13423018121),(39,4685981949313774256152),(40,5152328797760462765164703211856030),(41,4685936917165656965175),(42,14315182349742510407684),(43,1842014031989407748),(44,62129655439439),(45,4026982425),(46,7933005280785607237785),(47,5152326320369743424180592359366721),(48,2089050),(49,132506654990537),(51,1071986469458436186),(52,8707921660866480005276),(53,13691617436),(54,117659958558774),(55,77380144857963513515614377),(56,8892393622245230207066),(57,1764757822353009011385003424317444),(60,222656339492894),(61,20106865536720714103322861248767524868),(62,35738154885156),(63,1058467972988395610),(64,59379936665618),(65,39216992811422632035194314159778242696),(66,1040453574142918806),(67,1062978720179544154),(68,1058467972988379226),(69,77380144857966262361792681),(70,1085497815277576345),(71,132507192058014),(72,38387564200847579160256516),(73,17114734827),(74,1040449724912836761),(75,1523839),(76,9371810772940340797497),(77,140203236450497),(78,1085496718316085374),(79,100065961246871),(80,277332120402588646158939652151),(81,33854018603831621241389086),(82,13826007227),(83,9318121198247869802963754527245301540499396689943),(84,6107439135),(85,1053947878135644217),(86,990902981246558298),(87,1747438439814627332),(88,968374536541356185),(90,252231817850200083),(91,837769596450078778),(92,62129319632943),(95,126457461932231),(98,139652338802779),(99,1613844),(102,17047568475),(103,999917328065290399),(104,62128581730383),(108,968384434159337630),(109,10256632915856673923090),(110,34155032303378547003850756),(111,12027664488512367419461),(112,1747458785141817348),(113,1769956437951479812),(114,1080969475899916345),(115,12483231835),(117,968380584794800279),(119,1783467236833591300),(120,17114341496),(122,8486502191235197321366),(123,8892389096654430781596),(124,1071985915474444378),(126,8523395679381139939481),(127,633898146602515014587224760473),(128,132506654728361),(129,5838921759),(130,737844302088335933837981024291),(131,69824827285535),(132,122060556288090),(133,14499483151244267323396),(134,72846562344939210748952666),(136,1823999633479925764),(137,9318121198247869802963754527245315051298278801431),(138,76775497467183221668536490),(139,277323052425806766473933455364),(140,77380144857966264375058601),(141,6174507064),(143,3431382661625125634052),(144,12396716471273719922720),(145,8120705069),(146,1144031961552445471),(147,102814874558554),(148,220457316237342),(150,102815008776282),(151,17114292281),(152,122059347935322),(154,4464621029226292109316),(155,4362534941),(157,3948067150367977562142),(158,4464621032525229400068),(159,129206375243866),(161,8191345273907310870618),(162,72241988732142311156703322),(163,224855362748446),(164,122609976598618),(165,8707921675709886980186),(166,129206509461594),(167,12886425664),(168,311994441502579288907306164254),(170,122609976328282),(171,213860246470686),(173,37935634415634),(174,14832738394),(175,139648178307140),(176,14832345178),(179,122060555894874),(182,279802862029664985249359273988),(187,2292145045748528282257584197664772),(189,1040442027190706345),(190,58830784946249),(191,215509513912350),(192,140203907539127),(193,288262265747349508),(194,56628607377455),(195,17114677368),(197,5839134799),(198,569483248557709473859642834972),(199,23576857680343740258197508),(200,72846488535425676723314857),(201,91882494654149093409226784),(202,50580487946244),(204,745501),(205,1085497267333898427),(207,1747455484392341508),(208,18777252175150910443576391278979645444),(211,76775497467183221668536493),(212,1040449723704877209),(213,299615343451878867557467521028),(214,4169459608848534274096),(216,17047027771),(220,23575750781114928343449604),(221,5152328797761717319426290923036841),(225,14832468058),(226,1917048),(227,101553901341690309357699144),(228,5192925804921273150664215358734510),(231,70126220802706440843501704),(233,15704457307),(236,216060276342788),(238,8191345267310241005658),(242,324294909983137796),(244,7247986706),(245,1071986469458370723),(255,6107619398),(256,7315324948),(258,864793393237540886),(259,72846340961471987132588198),(262,66524816007206),(270,1080969475899916310),(272,8855473085557984772154),(273,7248511004),(274,4630814741),(280,1085482422651699358),(281,1144040757645918246),(283,139650863153216),(284,8120508436),(287,279798025736176287515788148740),(294,745497),(298,33853944816841030470172676),(300,6912786479),(302,188186230592479744849797677060),(308,8855482102108055453832),(309,1085494518219350169),(311,1044962121640239302),(312,11216124826914795126824),(316,8892402629995650359471),(319,18777434721792730981080334739743850500),(322,3758391315),(323,414381199335825429),(335,66524816039972),(336,132507192090782),(343,130857655820461),(344,1144046812006899881),(346,131406606549150),(348,14967029966),(357,819747501359702073),(362,876589),(363,128654135779368),(364,140201558548654),(366,1917114),(376,1153061708514386107),(378,51131921694776),(386,13691789501),(405,8855491115354556457046),(406,14362280031),(413,1062978720179380399),(416,131955757547615),(424,572008833481105455),(428,1058464123825193155),(431,128655746392128),(436,745549),(446,128653061865493),(447,77378373745322217379700889),(451,50582971293767),(453,925741),(457,569517404918453188723592462360),(459,12027736546106405347394),(461,8120508441),(462,126452293746778),(483,15704998015),(484,999917328803635350),(488,1049460773398061253),(502,72845898068471934503747737),(527,128657222787167),(533,7449731145),(538,7449796687),(550,745492),(626,628946084214071732561382129866),(679,876621),(689,139651399532613),(726,9372026984762365960366),(732,100065759428662),(738,963872583362396218),(774,4362534957),(780,8560118005450527793189),(782,3252489),(783,292766964886396967),(789,1819523525804507194),(796,3186967),(801,3186971),(806,1153061708111732943),(811,3186987),(814,1053959969072562198),(821,3187015),(824,6107619350),(826,3187019),(835,79791760677940109869613080),(851,8781690621113876734121),(867,109963646402618),(868,102265051635863),(874,15906726044),(878,102265856147493),(900,14027415752),(920,16175177884),(1011,972895730301067417),(1013,17046634587),(1021,51682885541955),(1024,753689),(1034,56628607377449),(1035,9372026971014980370544),(1040,128656283263048),(1050,598052),(1053,6912925775),(1055,5),(1060,1144036913784996014),(1064,1071984270166909129),(1067,6308765725),(1068,69826572509222),(1070,8523726927),(1072,139648178307164),(1075,4169464111898405830688),(1081,9445818460806728736944),(1085,70126220762173494508462216),(1086,884809),(1090,58830784749615),(1091,56631157776457),(1098,557081),(1100,1071983718397690025),(1103,35737886392351),(1105,458797),(1111,128657222787158),(1114,69825901346863),(1117,598036),(1118,35737886367781),(1120,59927746248749),(1123,13691756731),(1127,6107619408),(1128,753737),(1132,51682885427225),(1135,8892402629995650359472),(1137,69825095802905),(1139,60480052191267),(1143,62128715956297),(1144,3758391321),(1146,6308470809),(1147,884777),(1149,60480052453443),(1150,69826572378189),(1151,10133897271),(1156,69826572435503),(1162,5369307206),(1164,8781690628810659405990),(1170,10134429751),(1176,8523538454),(1178,132507124981962),(1181,60755311598650549368701076),(1184,30790016966703),(1185,61026653888559),(1187,4362526758),(1206,77),(1207,753693),(1210,7181017129),(1222,103366643802266),(1228,745545),(1229,579387977797812130688010534940),(1234,7584202829),(1235,8892393620597372362921),(1236,3959881757),(1240,8855473088856519991360),(1241,753683),(1247,1040449724912951449),(1253,1071983719337238694),(1254,1040453574143320214),(1256,1085498367583903945),(1264,139653681774656),(1274,29),(1280,10256777031044749778965),(1295,1040449724912951465),(1297,139653681234011),(1306,14647174204573161676866),(1312,59929558188052),(1313,1085496718316462281),(1317,1080963973643698214),(1318,508957341535363145),(1326,8120664089),(1330,69825901289551),(1333,17047175288),(1337,1745010707),(1341,17047568504),(1342,60480052518991),(1357,128658296528998),(1364,128654135607333),(1365,15704514680),(1370,8560118009301235474568),(1373,15839617199),(1375,102264782422074),(1376,131957099847792),(1382,129758144315567),(1384,66527366144041),(1386,8634112172071532355678),(1391,67103352950434545473380504),(1395,1080992568865448047),(1398,12483289208),(1416,508967237408497712),(1419,76775645045663053291045066),(1434,1058449279075852442),(1437,8744815148463807750298),(1450,1058458075168858268),(1457,9740241199025571037208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2167789 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x95205ec0e51495 0x28c46084cd10ae 0x2454215887d08a2 0x147c4e583810f66) (w 0x39405e81af049e 0x8c2838531005a 0x205ec5690d9e 0xf4407680eb06b2)) (q (w 0x1d6447181550912 0xe940eb81d5137e 0x1eca065c9cb10a2 0x2f406580e58076) (w 0x14c4016856900be 0x17e202fc6cf0046 0x1eca05ec02d0682 0x32401d84bb139a))) (q (q (w 0x3ae367821d0bf2 0x17640aa80cf0001 0xe9406585a10b3e 0x17c05e80eb01ca) (w 0x1b3c0118531005a 0x2f60c784f880bf 0x219a065c5530b6a 0x25b428088bd031e)) (q (w 0x20fc2fb857b0af2 0x33c2aa80ca819f 0x20fc2bd85790bee 0x17c01680190197) (w 0x4dc11f81ac819f 0x17e44d2883f099a 0x396016801910ba 0x15202fc0cf00be)))) (q (q (q (w 0xc4fa801502b6 0x23f40ab804f01ae 0x176c08188d91262 0x1ae4283802f0f3a) (w 0x1e94016857b0af2 0x26340aa400380be 0x156181812702ce 0x33e15780f902c2)) (q (w 0x3ae2ed87890bb2 0x8c01685690006 0x682001c05f0eee 0x40c4fa8015034a) (w 0xbc3ce890911b2 0x452081c9a50d72 0x57429c853d118e 0x55409681450262))) (q (q (w 0x33c2d0859f0002 0x176c3c480190206 0xb43bb80030bb2 0xe02f87a50046) (w 0x1d8c00c85db0305 0x11d41c0851f03a2 0xc35c802f0f3a 0x3ac02f802d0ad2)) (q (w 0x17c011802d0ad2 0xbe01785f881d7 0x1e6c0d18a1f0ec5 0xbc2ed803b002a) (w 0x1ae400180eb0032 0x8c298802d00be 0x228c08b80bc8007 0x1efc443885712da))))) (q (q (q (q (w 0x33c3ca402f8682 0x160c2c2802f0bb6 0x6441f87d10bb2 0xb400185690046) (w 0x17e01680190196 0x1efc45a8a65005d 0x37c27f402f8682 0x228c07182550cda)) (q (w 0x132c4b6803b026e 0x11c42fc80bd8a16 0x39441f87d1005e 0x14c4001801900be) (w 0x2c42017c02d0046 0x67406e81950492 0x13342ed801513ea 0x17e1c588590996))) (q (q (w 0x26c43d080190bf2 0xb401786b90f4a 0x2cec05640038006 0x58418181270be6) (w 0x176c3cb82af01f2 0xc2b4802f8bb2 0x32e016860b0046 0x231c06ec1a700d5)) (q (w 0x5140b0815d0daa 0x13042ed802f0f2e 0xc305802d0976 0x32c01685f90046) (w 0x1f041968090805f 0x1f743d3883f005a 0x246001802f0fa6 0x372044c15d0111)))) (q (q (q (w 0x32e46380230daa 0x4fc0448149162d 0x14e42f940dd8abe 0x231c0658161015a) (w 0x8c30580cf01ba 0x2440018a6b005e 0x67a001c02d0bb2 0x124424040238a9e)) (q (w 0x23c00089d1075a 0x3f4042831d01da 0x2140648204805b 0x6a44df86c6805f) (w 0x212017c02d005e 0xec06487b104d6 0x20fc2eb87810532 0xc00c85db005e))) (q (q (w 0x64a017c41f0976 0x1f3a048c18f0cc6 0x17dc2eb86cb017a 0x16cc0178019098e) (w 0x17e2017c9e10006 0x2ac3c084750142 0xc2d985d70f7a 0x24643b640a18a0e)) (q (w 0x9540d787b111ee 0x25b409182970076 0x2ac3c085f90ad2 0x16cc42b85d70d96) (w 0x81a050c0a10006 0x148447b876d03a2 0xec09187b104aa 0xb7423a896d0702)))))) (q (q (q (q (q (w 0x16cc41f85d70f7a 0x2f601788570006 0x1e4c016831d02a9 0xc2ed80bd0bae) (w 0xb64f0802f0142 0x160c56881110121 0x25b42fc860d06a2 0x1b2c05587810f9e)) (q (w 0x202048c5d710ae 0x48c12a899b01aa 0x1ef432e883b12da 0x1f3c45a86cb10ae) (w 0xb400185b30bae 0x1743ab4081805e 0x95447b82d703ca 0x25b401d81230f62))) (q (q (w 0x2442eb86cb0102 0xb442b80030b66 0x71a016c35f005e 0xb2017c4ab1332) (w 0x13b40ca402d8bb2 0x25044a3833d037a 0x27d409180af02ae 0x1b5c3e18125098a)) (q (w 0x1ea43c382b312da 0x13ac5b14081805a 0x2461ba88d1112a 0x1edc0f2826b0eb9) (w 0x11a050c6d70122 0x140c146804788ce 0x28411c81a30182 0x15c07786810c3a)))) (q (q (q (w 0xacc04089f50246 0x1b5c00185b30f0e 0x206016896d0f52 0xa34340861d008d) (w 0x15c07780c10a06 0x25b44fa82390346 0x2643b98975008f 0xc2d980810562)) (q (w 0xb43ed87a90dae 0x1a040ec81208103 0x20ec0a3817f031e 0x29cc00340998992) (w 0x143447d8473037e 0x26408e858104b2 0xb542a780ef0992 0x1e4fa80230c86))) (q (q (w 0x227c0ab857f14f9 0x1743c3888504e2 0x7943ae80070f86 0x186c3b980910f6e) (w 0x44407180470cc6 0x644fa82d50046 0x2043ea854f0bbe 0x1ea436b80030b66)) (q (w 0x251a003c02d0fb6 0x140c0bf828b0c3e 0x1cc012838d08da 0x35c36b812301c6) (w 0x1dc01840738f86 0x20d42808467072e 0x140ce800b0a06 0xac43c3812500e6))))) (q (q (q (q (w 0x141c2d980470ee6 0x2bc335847508ee 0x215c36b87c30246 0x1ea4003800312da) (w 0x2252002c02d0032 0x5d405a88f102b6 0xa2c27883388017 0x234441a88bb078a)) (q (w 0x11404a87b70ac6 0xac43c3800b0eba 0x186c2d980470ee6 0x25b436b812301c6) (w 0x1c42b8003000a 0x1601680190f52 0x149c16886190509 0x1e1c06d804b0a1a))) (q (q (w 0x4ec3ae85810ee6 0x5bc0ba818f008e 0x20ec3db811709f2 0x16cc3e18477110e) (w 0x8c31c854f05aa 0x792005c6d710ae 0xf6a011c0c11176 0x122c0258021018e)) (q (w 0x1edc1c0838f0a4e 0x15fc0be850b11ce 0x2214138889f02fe 0x8ca018c7730b66) (w 0x1edc0d7887d0a66 0xc43c3805d0162 0x11c3b980230eba 0x44407186630016)))) (q (q (q (w 0x143ea854f05aa 0x16cc00388570032 0x1f6c3d486d70006 0xb43ed85dd005a) (w 0x14c051400594f6 0x17e423a84351286 0x2d52003c4c7020e 0x2e175816102ba)) (q (w 0x434424816103b9 0x162c033833b03d6 0x8e00280030ab2 0xec3c68a430f15) (w 0x16cc2ed8775000e 0x14011883f0a62 0x11aa011c0190006 0x64c0ba84ed1402))) (q (q (w 0x4a403c863f0cc6 0x59a016c4cb099a 0x88c2548abb1092 0x25b430689f504aa) (w 0x6441f85310b66 0x14001855900e2 0x13fc08f82f48063 0x27d40ce8255032a)) (q (w 0xc4451801512da 0x14c400185b305b6 0xc600c883f000a 0x119c2c180d30371) (w 0x6542fc84ff03d2 0x6140e0802d04aa 0x2054306896d13ea 0x1e4400382970532))))))) (q (q (q (q (q (q (w 0x6441f85db0eea 0x16cc0118031029e 0x1e00285310006 0x228c315896d0221) (w 0x1b5c29882db13ea 0xbcc19c40238566 0x95427f402d82e6 0xbbc4b6811b05ea)) (q (w 0x1e64306802d805a 0x1ea43c382b30046 0xc2d980070dae 0x1aa003c0050a62) (w 0x8e044816702c2 0x1ac0a681610159 0xbac18f820f0002 0x42018c31d118e))) (q (q (w 0x1c4018801182ba 0x1c04b80318ab2 0xb2022c003000a 0x1b5c3cc80190246) (w 0xc429885b3008a 0x8dc0018005000e 0x1400180070062 0x231c59a8022800f)) (q (w 0x2122016c55900e2 0xc2ac802d1576 0x142ac8011000a 0x1c3f08aed0006) (w 0x440188aec8023 0x1400180070fc2 0x1402008c5d9000f 0x16cc1b482250356)))) (q (q (q (w 0x6643d486d70a62 0x442558469089a 0x1fac0038003000a 0xa1c0894003800e) (w 0x7fc33888cf149a 0x1e343ca80a9097a 0x29a002c4ab0f12 0x233c14387fb070e)) (q (w 0x11ac25e81ff0ce2 0x1eec05484ab08d2 0x180c17840078f42 0x69417c807c8023) (w 0x3bc0c58a34805b 0x11d414682f9119e 0x30c1bb836f02b6 0x11ac23489b3097a))) (q (q (w 0x1b2c3d187bd11a2 0x184022c5dd0956 0x11e28380190006 0x46c1bb807b0ed9) (w 0x30c0608469012a 0x234423587b106fa 0x12ac00886cb0fae 0x11c2f082dd0bba)) (q (w 0x11e00c800300c2 0x1ef4029c185003d 0x20fc2ee80450f02 0x34413f405d8032) (w 0x2a4016836906de 0x1f3c4d984690fae 0x12ac00887a30f02 0x20fc0cc82dd0bba))))) (q (q (q (q (w 0x11c001806100ba 0x55c0de81888023 0x155c2a080d103fa 0x13ca023c5310a92) (w 0xd043df802f0316 0x11c036402f8956 0xbc0688501072e 0xbe33583690956)) (q (w 0x1d7a023c0470a01 0x16e43bc807b012a 0x1a2401780470f06 0x38c02b80210cfe) (w 0xdbc0ad8123015e 0x14c41b4803b0236 0x17840cc8507107e 0x11a44d9844d049a))) (q (q (w 0x167404980a90956 0x56c00a402f80c2 0x12ac4d98469005e 0x20fc03081990bc2) (w 0x6f4106402f8032 0x34413f818d0efe 0x1a241b785010aae 0x26cc2348195044a)) (q (w 0x12ac22680a900ae 0x11e1b481990246 0x89401cc0390035 0x12ac22684690446) (w 0xbc0cc8369008e 0x14c400c8061107e 0x12008c0030022 0x113423483210052)))) (q (q (q (w 0x141c14a85e10956 0x604022400580c2 0x6403080050126 0x1600180110a0e) (w 0x9fc3b58393000d 0x140412a80d100f6 0xa7c2ee81230236 0x26cc234815b06de)) (q (w 0x12ac12680a91332 0xda40cc883f052a 0x14008800300c2 0x56c01c40058032) (w 0x25b44d984690446 0x20fc0cc80050956 0x1600c800300c2 0x6cc28b85250ee1))) (q (q (w 0x15040fe8189035e 0x14042a481c50b3a 0x56c3c2802d004a 0x42c30d8686800f) (w 0x1c01f877104da 0x11a43ad87b502b6 0xda412689991366 0x12ac3d3883f0332)) (q (w 0x74a003c7dd00c2 0x6603080118126 0xc03080050021 0x1e0018005000e) (w 0x14003812f01cd 0x412003c00300c2 0x940ad86570382 0x26cc23482ef01c2)))))) (q (q (q (q (q (w 0x177408d82230716 0x5c4b780b9107e 0x463e984ab0f0a 0x442f083210f2d) (w 0x1e9c03080070fba 0xc00c80050006 0x161878003800a 0x1a2003c87d0f61)) (q (w 0xc0b0815d0daa 0x2b40a680008023 0xc36a830d000a 0x53415c40058022) (w 0x19409380ad0046 0xd1c1a580828033 0x4400285f30296 0x2b7a011c00305fe))) (q (q (w 0x960848167017e 0x176c3ca80370f15 0x17640268023107e 0x2fc04f81308047) (w 0x1a014c4810906 0x4f43ab40078bae 0x2456085d711de 0x59c04f80848013)) (q (w 0x20fc00380090976 0x4e2548012805b 0x2364027402d805a 0x2084195800f098e) (w 0x12ec004400f902e 0xb40098025000e 0x20fc2488333001e 0x1e00185d90046)))) (q (q (q (w 0x3e2004c07f0285 0x5a415a8019055e 0x1455d800902aa 0x262ec80058022) (w 0x54400822b023d 0xccc2ed874b016e 0x2400b883f0006 0x8ac08f816c801f)) (q (w 0xd4452e88f111ea 0xccc2eb87810eae 0x2b0441f80170006 0x1d5c1be80fa8023) (w 0x4c413480410bae 0xe9404280c9013e 0x1f3a009c0170a4a 0x66001833300be))) (q (q (w 0x20fc2eb85f70026 0x4425d80070bb2 0x22bc00b800f05b6 0xb6c00884c71582) (w 0x1e00783c7001e 0x228c02d811f1001 0x1d1a007c0030666 0xb6c199800f0306)) (q (w 0x1c165883f0006 0x1d241cd875e801f 0x52007c007001e 0x6c435a80118dba) (w 0x3c16580030666 0x132c0d04007800e 0x422007c07500ee 0x22640e782690b5a))))) (q (q (q (q (w 0x642fc40138a4a 0xd741c0801315ce 0x2bc33a800307ce 0xbd4010800f13ea) (w 0x654254811f051e 0x1ec40ce81a50096 0x25b401d89f5002a 0xb4c07983330bae)) (q (w 0xb6c001883f0bb2 0x1e0048007002e 0xccc2eb8aa90029 0x5c007c83f0006) (w 0x1e004800705b6 0x25c00380091581 0x20041c5811e800f 0x242ed8abf0e96))) (q (q (w 0x260018333107e 0xb74009c30b0005 0x1e2a004c009000e 0x6a40bd878d009e) (w 0x122c3f3401981e6 0xdc3c585c50043 0x8843c883810ae6 0x4200cc6b50032)) (q (w 0xccc35a8019003a 0x240098003059e 0xc4c06c4009800e 0x22008c0210086) (w 0x4c3ca40098bb6 0x1e00480070bb6 0x2902004c1b10305 0x1b5c02480c1027a)))) (q (q (q (w 0x1d743ef80170033 0x178400a4021800e 0x12ac05d846902b6 0xc1998199089a) (w 0x1c00b86d7002b 0xb4c492810e8047 0x12410080b30096 0x87c12e40258916)) (q (w 0x77c1318941156a 0x1640a885bc805b 0x5e447f893a805f 0x21c10080010166) (w 0x73c016802f0a92 0x4d44b687d50a4a 0x12c01287c3024a 0x1e644d4803b0f6e))) (q (q (w 0xc19982d3000a 0x1f7c3c380170dae 0x1c01080230a62 0x8400487728043) (w 0x5c36b80030666 0x152c0244009800e 0x1f7c00480218fb6 0x643ef4009800e)) (q (w 0x66003875d0586 0x1f0c062838b02ed 0x66425587b70022 0x3cc36b83331332) (w 0x14c436b803a8047 0xdbc264827e804b 0x27d44d9846902ee 0xb641d838b12da)))))))) (q (q (q (q (q (q (w 0x40a684e500fd 0xb425483150626 0x1f0c3ea80490a92 0x943db801102f6) (w 0x3cc36b83330046 0xc0048019059e 0x60a000c0070fbe 0x43b981b1003a)) (q (w 0x1c36b80030666 0x600387df0042 0x1e326831905b1 0x5c41f801500c1) (w 0xc5c00140098002 0x60008009002b 0x1f842ec800515d9 0x4c53540098002))) (q (q (w 0x2455540198002 0x61a00ec0010fc2 0xc00e8605000e 0x1453540078002) (w 0x156408c401d8bb2 0x8600186090b16 0xb340d4804d10f5 0x9605280028047)) (q (w 0xeac042809f0079 0x148c080826f02aa 0x26c24880cd0042 0xa0429180230042) (w 0x64416e40238006 0x1c0108023011a 0x5a404240218006 0x1a9c118402382ca)))) (q (q (q (w 0xe94011808f0ba6 0xa043048021012a 0x8600385230006 0xa011c56302bd) (w 0x1c2413c402d8066 0x15640018591159a 0x2fc1508934805f 0x120c240802901da)) (q (w 0x1c2ec802f02aa 0xb72019c4910042 0xc0148155061a 0x58436440298042) (w 0x120405f81090262 0x4c18981550906 0xcc2ec80290006 0xb401184910042))) (q (q (w 0x5a41e44023800e 0x22c4d382a102ca 0xc29386090ab2 0x22c13081c88053) (w 0xc14085270c12 0x70c02a82dc8067 0xcc39885650bb2 0xb401080230052)) (q (w 0x177c08f4037800e 0x30411182d5051e 0x1f8436b875d0586 0x1cc409980370fb6) (w 0x8c01480330a92 0x1c01680030666 0x3d446f40238042 0x14407b82a101d2))))) (q (q (q (q (w 0xdfc1aa81c302f2 0x554044830507da 0xa043048005005e 0xc169808d005a) (w 0x8c2ec802f8052 0x1eda019c0070042 0xa401780331332 0x8c0108007005a)) (q (w 0x4600880fe8043 0x20fc2eb803b0f61 0x8c04680110042 0xa600180070c12) (w 0x11a4254819b05b9 0x4401485630006 0x1824011808d0042 0x1e003802d0006))) (q (q (w 0x462fa80010039 0xc00880f10fc1 0x455580118002 0x400887d9001a) (w 0x22c3848934801b 0xc14086090ba2 0xc5415040118ab2 0xb7400680030022)) (q (w 0x1404b40118026 0x131c56a40058bb2 0x21cc05240138a0e 0x6ec39885ed015a) (w 0x7600182810c12 0x742938013115d 0x1c2fa800d05ba 0x4e2ec80050a0e)))) (q (q (q (w 0xe0428a830f011d 0x2a6c29184c708ea 0x34002801305ba 0x18c037401d8006) (w 0x1eec01280218b2a 0x182400382dd003a 0x3400980050006 0x274029839c800b)) (q (w 0x18400686d70fc2 0x76442801e8027 0x9400e80210fa9 0x5c00987db05ba) (w 0x1843f086d70f0e 0x14001800d0c12 0x3fc3db40138022 0x12ac0628861110e))) (q (q (w 0x24c04e85590faa 0x760018609000e 0x3400280131446 0xc4416e401f8022) (w 0x4c00e8003003e 0x4600680050022 0x4e188809305b9 0x3400380110f86)) (q (w 0x62002c0050006 0x6c40154007802a 0x24c0028031001b 0xc2c01a4011800e) (w 0xc00380930022 0x1e001830b05ba 0xb6c008c01b0a01 0x12ac234803506ee)))))) (q (q (w 0x176436b87730346 0x1c00b80050666 0x400180130006 0x5c002800e8027) (w 0x1c00980610362 0x153c008400f800a 0x1dcc3ed81a30bbe 0xc199800f0dae)) (q (w 0x1840038017000a 0x2c0cd40078026 0x156400182ff00e2 0x4c0308007001a) (w 0x29ec000c001000a 0x140138008800b 0xc07880010006 0x2)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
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
  have u31 := (R u95 Z1534 95)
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
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2167789 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1022,(R u6 Z1909 6),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z308 71),Z1207,(R (R Z2217 u105 105) u123 123),Z3696⟩,⟨Z557,(R u126 Z1516 126),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3968⟩,⟨Z792,Z1746,Z2819,Z4072⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R u6 Z1060 6),(R u70 Z1950 70),Z3372⟩,⟨Z368,(R u95 Z1365 95),(R (R Z2325 u105 105) u125 125),Z3897⟩,⟨Z610,(R u95 Z1573 95),Z2679,Z3988⟩,⟨(R u50 Z858 50),Z1777,Z2845,Z4096⟩⟩,⟨⟨Z141,(R u70 Z1103 70),(R u71 Z1999 71),Z3430⟩,⟨(R u42 (R u26 Z437 26) 42),(R u26 Z1390 26),(R u48 Z2385 48),Z3920⟩,⟨(R u70 Z664 70),(R u95 Z1614 95),(R (R Z2748 u113 113) u125 125),(R Z4010 u124 124)⟩,⟨Z913,(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4129 u124 124)⟩⟩,⟨⟨(R u70 Z275 70),(R u95 (R u71 Z1156 71) 95),(R Z2061 u112 112),Z3548⟩,⟨Z503,(R (R (R Z1449 u25 25) u31 31) u157 157),(R Z2429 u112 112),Z3943⟩,⟨(R u95 (R u71 Z726 71) 95),(R u65 Z1673 65),(R u126 Z2788 126),Z4034⟩,⟨Z952,Z1852,(R u61 (R u57 Z3124 57) 61),(R Z4166 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1034,(R u6 Z1921 6),(R u126 Z3305 126)⟩,⟨(R u71 Z312 71),(R u26 Z1283 26),(R (R Z2222 u105 105) u123 123),Z3817⟩,⟨Z574,(R Z1528 u90 90),Z2613,Z3972⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z1752,Z2832,Z4077⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u6 Z1073 6),(R u7 Z1967 7),Z3378⟩,⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R u26 Z1377 26),Z2329,Z3902⟩,⟨Z618,(R u95 Z1579 95),(R (R Z2694 u114 114) u124 124),Z3992⟩,⟨(R (R Z895 u90 90) u114 114),Z1784,Z2850,Z4101⟩⟩,⟨⟨Z164,(R u7 Z1116 7),(R u71 Z2004 71),Z3470⟩,⟨Z474,Z1394,(R u48 Z2389 48),Z3928⟩,⟨(R u70 Z673 70),(R u95 Z1621 95),Z2753,Z4017⟩,⟨Z926,Z1830,Z2903,Z4136⟩⟩,⟨⟨(R u70 Z279 70),Z1176,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z3613⟩,⟨Z510,(R u95 Z1468 95),(R Z2433 u112 112),Z3949⟩,⟨(R u95 (R u71 Z732 71) 95),(R u50 Z1696 50),Z2806,Z4039⟩,⟨(R (R Z975 u52 52) u148 148),Z1880,(R u126 (R u122 Z3197 122) 126),(R (R Z975 u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1041,(R Z1926 u166 166),Z3319⟩,⟨(R u7 (R u6 Z316 6) 7),(R (R (R u26 (R Z1293 u25 25) 26) u58 58) u154 154),(R (R (R Z2275 u106 106) u112 112) u124 124),Z3854⟩,⟨Z578,(R u95 Z1564 95),Z2626,Z3978⟩,⟨(R (R Z840 u89 89) u113 113),Z1760,Z2836,Z4084⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u70 Z1086 70),(R u7 Z1976 7),Z3385⟩,⟨(R (R Z417 u89 89) u105 105),Z1381,(R u48 (R u42 Z2340 42) 48),Z3909⟩,⟨(R Z627 u69 69),(R u95 Z1586 95),Z2700,Z3998⟩,⟨Z899,Z1795,Z2858,Z4108⟩⟩,⟨⟨(R u6 Z256 6),(R u71 Z1139 71),(R u48 Z2022 48),Z3500⟩,⟨Z484,Z1409,Z2401,Z3932⟩,⟨(R u7 Z691 7),Z1629,(R u50 Z2760 50),Z4022⟩,⟨Z933,Z1841,Z2909,Z4154⟩⟩,⟨⟨(R u7 Z287 7),Z1186,Z2170,Z3647⟩,⟨Z526,Z1483,(R u48 Z2450 48),Z3953⟩,⟨(R u48 Z752 48),(R u42 Z1704 42),Z2810,(R Z4045 u124 124)⟩,⟨Z998,Z1886,(R u126 (R u122 Z3203 122) 126),Z998⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1051 u69 69),(R u70 Z1941 70),Z3351⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R (R (R Z1345 u25 25) u31 31) u59 59) u155 155),Z2306,Z3868⟩,⟨Z592,(R u95 Z1569 95),(R Z2643 u113 113),Z3982⟩,⟨(R u26 Z850 26),Z1772,Z2840,Z4089⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u70 Z1095 70),(R u71 Z1991 71),Z3422⟩,⟨(R u42 Z428 42),(R u26 Z1386 26),(R (R Z2377 u106 106) u112 112),Z3913⟩,⟨(R u6 Z650 6),(R (R (R Z1610 u31 31) u64 64) u160 160),Z2729,Z4006⟩,⟨Z905,Z1800,Z2875,Z4123⟩⟩,⟨⟨(R u70 Z271 70),(R u95 (R u71 Z1150 71) 95),Z2038,Z3519⟩,⟨Z493,(R (R Z1427 u90 90) u124 124),Z2422,Z3938⟩,⟨(R u71 Z714 71),(R u1 Z1644 1),(R u126 Z2781 126),Z4028⟩,⟨Z945,Z1848,(R u61 (R u57 Z3117 57) 61),(R Z4159 u124 124)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1198,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3668⟩,⟨(R (R Z550 u44 44) u140 140),(R u26 Z1492 26),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3959⟩,⟨Z771,Z1720,Z2814,Z4065⟩,⟨Z1002,Z1895,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),Z1002⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1025 u5 5),(R u6 Z1912 6),(R u126 Z3292 126)⟩,⟨(R u71 Z309 71),Z1210,(R (R Z2219 u105 105) u123 123),Z3756⟩,⟨Z563,(R u126 Z1517 126),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3969⟩,⟨(R u1 Z795 1),Z1748,Z2823,Z4073⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u6 Z1063 6),Z1952,Z3373⟩,⟨(R u1 Z370 1),(R (R Z1372 u89 89) u123 123),(R Z2326 u125 125),Z3898⟩,⟨Z612,(R u95 Z1575 95),Z2680,Z3989⟩,⟨(R u50 (R u26 Z860 26) 50),Z1778,Z2846,Z4097⟩⟩,⟨⟨Z161,Z1105,(R u71 Z2000 71),Z3441⟩,⟨(R u42 (R u26 Z440 26) 42),(R u26 Z1391 26),(R u48 Z2386 48),Z3921⟩,⟨(R u70 Z667 70),(R u95 Z1615 95),(R Z2750 u125 125),Z4013⟩,⟨Z916,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2886,Z4131⟩⟩,⟨⟨(R u70 Z276 70),Z1163,(R Z2062 u112 112),Z3550⟩,⟨Z504,(R u95 Z1456 95),(R Z2430 u112 112),Z3944⟩,⟨(R u71 Z727 71),(R u65 Z1679 65),(R u126 Z2793 126),Z4035⟩,⟨Z957,(R Z1874 u5 5),(R (R u61 Z3129 61) u62 62),Z957⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1035,(R u6 Z1923 6),(R (R Z3315 u112 112) u124 124)⟩,⟨(R u71 Z313 71),(R u26 Z1286 26),Z2258,Z3823⟩,⟨Z575,(R u95 Z1561 95),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),(R Z3973 u124 124)⟩,⟨(R u65 Z821 65),Z1754,Z2833,Z4078⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u6 Z1074 6),(R u7 Z1968 7),Z3380⟩,⟨(R u65 Z396 65),(R u26 Z1378 26),(R u48 (R u42 Z2330 42) 48),Z3904⟩,⟨Z619,(R u95 Z1581 95),(R (R Z2695 u114 114) u124 124),Z3995⟩,⟨(R (R Z896 u90 90) u114 114),Z1786,Z2855,Z4103⟩⟩,⟨⟨Z187,(R u7 Z1120 7),Z2011,Z3471⟩,⟨Z477,Z1395,(R u48 Z2390 48),Z3929⟩,⟨Z682,(R u95 Z1622 95),(R u50 Z2754 50),Z4018⟩,⟨Z928,Z1831,Z2906,(R Z4137 u124 124)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1178,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z3642⟩,⟨Z516,(R (R Z1479 u89 89) u125 125),(R u48 Z2437 48),Z3950⟩,⟨Z739,(R u42 Z1698 42),Z2807,Z4042⟩,⟨(R (R Z976 u52 52) u148 148),Z1881,(R u126 Z3198 126),(R (R Z976 u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1043,(R u70 Z1935 70),Z3320⟩,⟨(R u7 (R u6 Z317 6) 7),(R (R (R u26 Z1295 26) u58 58) u154 154),Z2276,Z3865⟩,⟨Z579,(R u95 Z1565 95),Z2639,Z3979⟩,⟨Z845,Z1763,Z2837,Z4085⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u70 Z1089 70),(R u7 Z1977 7),Z3386⟩,⟨Z421,Z1382,(R u48 (R u42 Z2342 42) 48),Z3910⟩,⟨Z633,Z1587,(R u61 Z2702 61),Z4003⟩,⟨Z900,Z1797,Z2859,Z4109⟩⟩,⟨⟨(R u6 Z257 6),(R u71 Z1142 71),(R u48 Z2025 48),Z3501⟩,⟨Z486,Z1418,Z2419,(R Z3933 u124 124)⟩,⟨(R u7 Z695 7),Z1633,(R u50 Z2765 50),Z4023⟩,⟨Z937,Z1842,Z2910,(R Z4155 u124 124)⟩⟩,⟨⟨(R u7 Z295 7),Z1190,Z2188,Z3651⟩,⟨Z527,Z1484,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3954⟩,⟨(R u48 Z755 48),(R u50 Z1705 50),Z2811,Z4047⟩,⟨Z999,Z1889,(R u126 (R Z3208 u125 125) 126),Z999⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1053 u69 69),(R u70 Z1946 70),Z3352⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z1346 u25 25) u59 59) u155 155),Z2311,Z3871⟩,⟨(R Z602 u5 5),(R u95 Z1570 95),(R (R Z2644 u113 113) u123 123),Z3985⟩,⟨(R u50 Z852 50),Z1773,Z2841,Z4090⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u70 Z1097 70),(R u71 Z1993 71),Z3424⟩,⟨(R u42 (R u26 Z431 26) 42),(R u26 Z1387 26),Z2382,Z3914⟩,⟨(R u6 Z651 6),(R (R (R Z1611 u31 31) u64 64) u160 160),Z2736,Z4007⟩,⟨Z907,Z1812,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4126⟩⟩,⟨⟨(R u70 Z272 70),(R u71 Z1152 71),Z2043,Z3524⟩,⟨Z495,Z1428,Z2424,Z3940⟩,⟨(R u95 (R u71 Z720 71) 95),(R u1 Z1647 1),Z2782,(R Z4029 u124 124)⟩,⟨Z947,Z1849,(R u61 (R u57 Z3118 57) 61),Z4161⟩⟩,⟨⟨(R u71 Z301 71),Z1200,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3670⟩,⟨(R (R Z551 u44 44) u140 140),(R u26 Z1493 26),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3960⟩,⟨Z777,(R (R Z1743 u106 106) u114 114),Z2815,Z4067⟩,⟨Z1003,(R Z1900 u69 69),(R u95 Z3246 95),Z1003⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1027 u5 5),(R u6 Z1918 6),(R u126 Z3294 126)⟩,⟨(R u71 Z310 71),Z1213,(R (R Z2220 u105 105) u123 123),Z3810⟩,⟨Z569,(R u126 Z1522 126),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3970⟩,⟨(R u1 Z798 1),Z1749,Z2824,(R Z4074 u124 124)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u6 Z1069 6),Z1958,Z3375⟩,⟨(R u1 Z373 1),Z1375,(R (R Z2327 u105 105) u125 125),Z3900⟩,⟨Z613,(R u95 Z1576 95),Z2683,Z3990⟩,⟨(R u50 (R u26 Z863 26) 50),Z1780,Z2847,Z4098⟩⟩,⟨⟨Z162,Z1110,(R u71 Z2002 71),Z3445⟩,⟨Z448,Z1392,(R u48 Z2387 48),Z3922⟩,⟨(R u70 Z668 70),(R u95 Z1616 95),(R (R Z2751 u113 113) u125 125),Z4014⟩,⟨Z919,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2890,Z4134⟩⟩,⟨⟨(R u70 Z277 70),Z1172,(R Z2063 u112 112),Z3602⟩,⟨Z506,(R u95 Z1457 95),(R Z2431 u112 112),Z3945⟩,⟨(R u95 (R u71 Z729 71) 95),(R (R Z1687 u105 105) u113 113),(R u126 Z2794 126),Z4036⟩,⟨Z963,(R Z1875 u5 5),(R u126 (R u122 Z3195 122) 126),Z963⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1037,(R u6 Z1924 6),Z3317⟩,⟨(R u71 (R Z314 u69 69) 71),(R (R (R u26 (R Z1291 u25 25) 26) u58 58) u154 154),(R (R (R Z2270 u106 106) u112 112) u124 124),Z3824⟩,⟨Z576,(R u95 Z1562 95),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),(R Z3974 u124 124)⟩,⟨(R u65 Z824 65),Z1757,Z2834,Z4080⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u6 Z1076 6),(R u7 Z1971 7),Z3382⟩,⟨(R u65 Z399 65),(R u26 Z1379 26),(R u42 Z2334 42),Z3905⟩,⟨Z622,(R u95 Z1584 95),(R (R Z2697 u114 114) u124 124),Z3996⟩,⟨(R (R Z897 u90 90) u114 114),Z1789,Z2856,Z4104⟩⟩,⟨⟨Z189,(R u7 Z1122 7),(R u48 Z2016 48),Z3472⟩,⟨Z478,Z1406,(R u48 Z2392 48),Z3930⟩,⟨Z686,(R u95 Z1623 95),Z2757,Z4019⟩,⟨Z929,Z1833,Z2907,Z4139⟩⟩,⟨⟨(R u7 Z285 7),Z1181,(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z3644⟩,⟨Z519,Z1481,(R u48 Z2439 48),Z3951⟩,⟨(R u48 Z746 48),(R u50 Z1699 50),Z2808,Z4043⟩,⟨(R (R Z977 u52 52) u148 148),Z1883,(R u126 (R u122 Z3201 122) 126),(R (R Z977 u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1045,(R u70 Z1938 70),Z3321⟩,⟨(R u7 (R u6 Z318 6) 7),Z1322,(R (R Z2298 u41 41) u173 173),Z3866⟩,⟨Z580,(R u95 Z1566 95),(R (R Z2641 u113 113) u123 123),Z3980⟩,⟨(R u26 Z847 26),Z1768,Z2838,Z4086⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u70 Z1091 70),(R u7 Z1978 7),Z3388⟩,⟨(R u26 Z424 26),Z1384,(R u126 Z2363 126),Z3911⟩,⟨(R u6 Z644 6),Z1601,(R u61 Z2715 61),Z4004⟩,⟨Z902,Z1798,Z2862,(R Z4110 u124 124)⟩⟩,⟨⟨(R u6 Z263 6),(R u95 (R u71 Z1144 71) 95),(R u48 Z2028 48),Z3505⟩,⟨Z487,(R (R Z1423 u90 90) u124 124),Z2420,(R Z3934 u124 124)⟩,⟨(R u7 Z704 7),Z1639,(R u50 Z2766 50),Z4026⟩,⟨Z939,Z1846,Z2911,Z4157⟩⟩,⟨⟨(R u7 Z296 7),Z1194,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3661⟩,⟨Z528,(R u26 Z1486 26),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3955⟩,⟨(R u48 Z758 48),(R u50 (R u42 Z1707 42) 50),Z2812,Z4063⟩,⟨Z1000,Z1890,Z3211,Z1000⟩⟩⟩,⟨⟨⟨Z35,(R Z1054 u69 69),(R u70 Z1947 70),Z3353⟩,⟨(R u71 (R u70 Z344 70) 71),(R u95 Z1353 95),Z2317,Z3872⟩,⟨(R Z604 u5 5),(R u95 Z1571 95),(R Z2645 u123 123),Z3986⟩,⟨(R u50 (R u26 Z854 26) 50),Z1774,Z2843,Z4092⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u70 Z1100 70),(R u71 Z1994 71),Z3425⟩,⟨(R u26 Z433 26),(R u26 Z1388 26),(R u48 Z2383 48),Z3916⟩,⟨(R u6 Z653 6),(R (R (R Z1612 u31 31) u64 64) u160 160),Z2742,Z4008⟩,⟨Z909,(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4127⟩⟩,⟨⟨(R u70 Z273 70),(R u95 (R u71 Z1153 71) 95),Z2049,Z3545⟩,⟨Z496,(R u61 Z1437 61),Z2425,Z3941⟩,⟨(R u71 Z721 71),(R (R (R Z1661 u41 41) u49 49) u161 161),Z2783,Z4031⟩,⟨Z950,Z1850,(R u61 (R u57 Z3122 57) 61),(R Z4162 u124 124)⟩⟩,⟨⟨(R u71 Z302 71),Z1202,Z2201,Z3689⟩,⟨(R (R Z552 u44 44) u140 140),(R Z1505 u62 62),(R u50 Z2560 50),Z3962⟩,⟨(R Z789 u112 112),(R (R Z1744 u106 106) u114 114),Z2817,Z4068⟩,⟨Z1004,(R Z1901 u69 69),(R u95 Z3247 95),Z1004⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1028 u5 5),(R u6 Z1920 6),Z3299⟩,⟨(R u71 Z311 71),Z1214,(R Z2221 u123 123),Z3816⟩,⟨Z572,(R u126 Z1523 126),Z2594,Z3971⟩,⟨(R u1 Z804 1),Z1751,Z2829,Z4076⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u6 Z1071 6),(R u7 Z1965 7),Z3376⟩,⟨(R u1 Z379 1),(R u26 Z1376 26),(R (R Z2328 u105 105) u125 125),Z3901⟩,⟨Z616,(R u95 Z1578 95),Z2692,Z3991⟩,⟨Z872,Z1783,Z2849,(R Z4099 u124 124)⟩⟩,⟨⟨Z163,(R u7 Z1113 7),(R u71 Z2003 71),Z3446⟩,⟨(R (R Z472 u90 90) u106 106),Z1393,(R u48 Z2388 48),Z3927⟩,⟨(R u70 Z670 70),(R u95 Z1620 95),(R (R Z2752 u113 113) u125 125),Z4015⟩,⟨Z921,Z1828,Z2896,Z4135⟩⟩,⟨⟨(R u70 Z278 70),Z1174,(R u42 Z2135 42),Z3603⟩,⟨Z507,Z1462,(R Z2432 u112 112),Z3946⟩,⟨(R u71 Z730 71),Z1693,(R Z2802 u114 114),Z4038⟩,⟨(R (R Z973 u52 52) u148 148),(R Z1876 u5 5),(R u126 (R u122 Z3196 122) 126),(R (R Z973 u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1039,(R u6 Z1925 6),Z3318⟩,⟨Z315,(R (R (R u26 (R Z1292 u25 25) 26) u58 58) u154 154),(R (R (R Z2272 u106 106) u112 112) u124 124),Z3825⟩,⟨Z577,(R u95 Z1563 95),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3977⟩,⟨(R u65 Z830 65),Z1758,Z2835,Z4081⟩⟩,⟨⟨Z88,(R u6 Z1077 6),(R u7 Z1973 7),Z3384⟩,⟨(R u65 Z405 65),Z1380,(R u42 Z2336 42),Z3906⟩,⟨Z625,(R u95 Z1585 95),(R (R Z2699 u114 114) u124 124),Z3997⟩,⟨Z898,Z1794,Z2857,Z4107⟩⟩,⟨⟨(R u6 Z255 6),(R u7 Z1129 7),(R u48 Z2019 48),Z3498⟩,⟨Z480,Z1407,Z2399,Z3931⟩,⟨(R u7 Z688 7),Z1627,(R u50 Z2759 50),Z4020⟩,⟨Z931,Z1839,Z2908,Z4153⟩⟩,⟨⟨(R u7 Z286 7),Z1184,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3645⟩,⟨Z521,(R u26 Z1482 26),(R u48 Z2444 48),Z3952⟩,⟨(R u48 Z749 48),(R u50 (R u42 Z1701 42) 50),Z2809,Z4044⟩,⟨Z995,Z1884,(R u126 (R u122 Z3202 122) 126),Z995⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1048,(R u70 Z1940 70),Z3328⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R Z1344 u25 25) u31 31) u59 59) u155 155),Z2304,Z3867⟩,⟨Z586,(R u95 Z1567 95),(R (R Z2642 u113 113) u123 123),Z3981⟩,⟨(R u50 Z849 50),Z1769,Z2839,(R Z4087 u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u70 Z1093 70),(R u71 Z1988 71),Z3390⟩,⟨(R u42 Z425 42),Z1385,(R u126 Z2365 126),Z3912⟩,⟨(R u6 Z648 6),(R (R (R Z1609 u31 31) u64 64) u160 160),(R (R Z2723 u49 49) u181 181),Z4005⟩,⟨Z903,Z1799,Z2869,Z4112⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u71 Z1148 71),Z2034,Z3517⟩,⟨Z490,(R (R Z1424 u90 90) u124 124),Z2421,Z3937⟩,⟨(R (R Z709 u31 31) u143 143),Z1640,(R Z2777 u62 62),Z4027⟩,⟨Z942,Z1847,(R u61 (R u57 Z3116 57) 61),Z4158⟩⟩,⟨⟨(R u7 Z297 7),Z1196,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3663⟩,⟨Z530,(R u26 Z1487 26),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3956⟩,⟨Z760,(R u50 (R u42 Z1710 42) 50),Z2813,Z4064⟩,⟨Z1001,Z1892,(R u61 Z3225 61),Z1001⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1057,(R u70 Z1949 70),Z3355⟩,⟨(R u71 (R u70 Z345 70) 71),(R u95 Z1354 95),(R (R Z2323 u105 105) u125 125),Z3896⟩,⟨Z609,(R u95 Z1572 95),(R (R Z2646 u113 113) u123 123),Z3987⟩,⟨(R u26 Z856 26),Z1775,Z2844,Z4093⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u70 Z1102 70),(R u71 Z1997 71),Z3427⟩,⟨(R u42 Z434 42),(R u26 Z1389 26),(R u48 Z2384 48),Z3919⟩,⟨(R u70 Z661 70),(R (R Z1613 u64 64) u160 160),(R (R Z2747 u113 113) u125 125),(R Z4009 u124 124)⟩,⟨Z911,(R (R Z1821 u44 44) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4128⟩⟩,⟨⟨(R u70 Z274 70),(R u71 Z1155 71),(R Z2059 u112 112),Z3546⟩,⟨Z501,(R u61 Z1438 61),Z2427,Z3942⟩,⟨(R u71 Z723 71),(R u65 Z1670 65),(R u126 Z2787 126),Z4033⟩,⟨Z951,Z1851,(R u61 (R u57 Z3123 57) 61),Z4164⟩⟩,⟨⟨(R u71 Z303 71),Z1204,Z2214,Z3690⟩,⟨(R (R Z553 u44 44) u140 140),(R u126 Z1511 126),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3967⟩,⟨(R Z790 u112 112),(R (R Z1745 u106 106) u114 114),Z2818,Z4071⟩,⟨Z1005,Z1905,(R u95 Z3257 95),Z1005⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
