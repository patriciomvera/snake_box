import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2266840 : Store4 := (node (node (node (node (node (lf 548883) (lf 140200551833759) (lf 206716306915384) (lf 548883)) (node (lf 2214830107) (lf 7449731147) (lf 3244363) (lf 2214830107)) (node (lf 1384489) (lf 1794139) (lf 139651399532616) (lf 1384489)) (node (lf 12282388627) (lf 1053968771877191842) (lf 12282388627) (lf 12282388627))) (node (node (lf 1695903) (lf 5704818755) (lf 140203706269886) (lf 1695903)) (node (lf 4228128799) (lf 15101206735) (lf 3482023) (lf 4228128799)) (node (lf 129205167055019) (lf 123709890978005) (lf 2080894) (lf 129205167055019)) (node (lf 855785096552530070) (lf 13355938164705535475786) (lf 855785096552530070) (lf 855785096552530070))) (node (node (lf 14295474325) (lf 126457663250626) (lf 3195149) (lf 14295474325)) (node (lf 15100813471) (lf 12544200349672429731860) (lf 3416479) (lf 15100813471)) (node (lf 1433647) (lf 123710025195727) (lf 1433647) (lf 1433647)) (node (lf 16711622825) (lf 16040943823) (lf 16711622825) (lf 16711622825))) (node (node (lf 972878685320413320) (lf 129207314784459) (lf 3424565) (lf 972878685320413320)) (node (lf 1368103) (lf 1777753) (lf 139649252048936) (lf 1368103)) (node (lf 3288703017) (lf 9445746397716005191888) (lf 3288703017) (lf 3288703017)) (node (lf 12685099180) (lf 17248919729) (lf 12685099180) (lf 12685099180)))) (node (node (node (lf 1597603) (lf 4094042145) (lf 140754200232120) (lf 1597603)) (node (lf 4093878293) (lf 14027448519) (lf 3490133) (lf 4093878293)) (node (lf 828759099802173576) (lf 122610379350171) (lf 1736788) (lf 828759099802173576)) (node (lf 1387141674337452068) (lf 130857387704486) (lf 1387141674337452068) (lf 1387141674337452068))) (node (node (lf 10134659219) (lf 117111747322053) (lf 17249018081) (lf 10134659219)) (node (lf 4228112407) (lf 1728595) (lf 3506547) (lf 4228112407)) (node (lf 3288703019) (lf 121510733455517) (lf 3288703019) (lf 3288703019)) (node (lf 1515577) (lf 1071986469458690250) (lf 1515577) (lf 1515577))) (node (node (lf 1252030385236402194) (lf 119311039013063) (lf 3244303) (lf 1252030385236402194)) (node (lf 11476983971) (lf 134705007206597) (lf 3441023) (lf 11476983971)) (node (lf 7449600047) (lf 140202833862815) (lf 7449600047) (lf 7449600047)) (node (lf 11584834534455804051482) (lf 16040911023) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 10404224882845128286226) (lf 981897982156300482) (lf 3424567) (lf 10404224882845128286226)) (node (lf 96218610196643) (lf 6510288969) (lf 136351656640566) (lf 96218610196643)) (node (lf 11879686313) (lf 1859683) (lf 11879686313) (lf 11879686313)) (node (lf 4228341815) (lf 140753461969072) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 630829) (lf 13624713411) (lf 210015244501054) (lf 630829)) (node (lf 12684861595) (lf 14966972619) (lf 3490135) (lf 12684861595)) (node (lf 58827831861283) (lf 999920078253867162) (lf 139653010145376) (lf 58827831861283)) (node (lf 11437260579666835947558) (lf 991335) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 12013756563) (lf 6912811079) (lf 3219847) (lf 12013756563)) (node (lf 10671579287) (lf 5704933395) (lf 3408249) (lf 10671579287)) (node (lf 11611234469) (lf 6510338139) (lf 11611234469) (lf 11611234469)) (node (lf 8120639543) (lf 7315742765) (lf 8120639543) (lf 8120639543))) (node (node (lf 100066162565266) (lf 972888033719779464) (lf 3195163) (lf 100066162565266)) (node (lf 8338730055520019054755) (lf 9003002018649834406084) (lf 102265856147496) (lf 8338730055520019054755)) (node (lf 16040468655) (lf 1144037465621381278) (lf 16040468655) (lf 16040468655)) (node (lf 855787295844155546) (lf 131407411994831) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 120407060603027) (lf 15906480331) (lf 3391803) (lf 120407060603027)) (node (lf 127005338443943) (lf 123709622493385) (lf 136351925076026) (lf 127005338443943)) (node (lf 483379) (lf 811043) (lf 483379) (lf 483379)) (node (lf 69823216705591) (lf 2007251) (lf 69823216705591) (lf 69823216705591)))) (node (node (node (lf 1679533) (lf 15235375299) (lf 140754603065566) (lf 1679533)) (node (lf 14832607389) (lf 16040845519) (lf 3490145) (lf 14832607389)) (node (lf 129204227498147) (lf 1810525) (lf 139653412798566) (lf 129204227498147)) (node (lf 105015777091751) (lf 6912811049) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 5704425491) (lf 127007083520195) (lf 3514795) (lf 5704425491)) (node (lf 14966579351) (lf 14295916691) (lf 3506553) (lf 14966579351)) (node (lf 12685025453) (lf 69825498701855) (lf 12685025453) (lf 12685025453)) (node (lf 8120639529) (lf 1957999) (lf 8120639529) (lf 8120639529))) (node (node (lf 12416458889) (lf 58829979607107) (lf 3178801) (lf 12416458889)) (node (lf 368677) (lf 9003002017000365523092) (lf 126455112319016) (lf 368677)) (node (lf 12819226791) (lf 123710025179345) (lf 12819226791) (lf 12819226791)) (node (lf 499771) (lf 140203773452495) (lf 499771) (lf 499771))) (node (node (lf 120409073901723) (lf 15906480325) (lf 3440961) (lf 120409073901723)) (node (lf 127005875298467) (lf 136904298930377) (lf 123158724870216) (lf 127005875298467)) (node (lf 3959840803) (lf 15504007363) (lf 3959840803) (lf 3959840803)) (node (lf 140200551866551) (lf 1728691) (lf 140200551866551) (lf 140200551866551))))) (node (node (node (node (lf 141841429446674) (lf 860289795624386718) (lf 140754200461528) (lf 141841429446674)) (node (lf 1946378261) (lf 7449731143) (lf 3375445) (lf 1946378261)) (node (lf 3288670245) (lf 12765570287955625001034) (lf 119860995244116) (lf 3288670245)) (node (lf 12550824099) (lf 1892455) (lf 12550824099) (lf 12550824099))) (node (node (lf 1695919) (lf 5704851525) (lf 17249067257) (lf 1695919)) (node (lf 6375612447) (lf 14027432137) (lf 3359091) (lf 6375612447)) (node (lf 129205167022243) (lf 123709890977997) (lf 129205167022243) (lf 129205167022243)) (node (lf 828762948696850582) (lf 131407546245323) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 1237015) (lf 1646665) (lf 3244301) (lf 1237015)) (node (lf 15100813469) (lf 121510599237829) (lf 3359103) (lf 15100813469)) (node (lf 3288719403) (lf 140202833862875) (lf 3288719403) (lf 3288719403)) (node (lf 136351858475176) (lf 16040943791) (lf 136351858475176) (lf 136351858475176))) (node (node (lf 1269787) (lf 120410416439491) (lf 3522869) (lf 1269787)) (node (lf 56628540153895) (lf 6510288981) (lf 102266795671606) (lf 56628540153895)) (node (lf 1369121227842879528) (lf 8302034753247350751392) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12685099164) (lf 140753462198480) (lf 12685099164) (lf 12685099164)))) (node (node (node (lf 13020446866) (lf 1441185969646010416) (lf 2089087) (lf 13020446866)) (node (lf 6241624093) (lf 14966989007) (lf 3359063) (lf 6241624093)) (node (lf 828759099802157192) (lf 121510733373595) (lf 1785946) (lf 828759099802157192)) (node (lf 1387141674337452052) (lf 127008761233574) (lf 1387141674337452052) (lf 1387141674337452052))) (node (node (lf 10403094675) (lf 112163609419970) (lf 3162371) (lf 10403094675)) (node (lf 10805829787) (lf 696403) (lf 3539315) (lf 10805829787)) (node (lf 3288703013) (lf 995415378645057692) (lf 3288703013) (lf 3288703013)) (node (lf 466999) (lf 1071986469458690218) (lf 466999) (lf 466999))) (node (node (lf 10671546515) (lf 114912455598217) (lf 3260687) (lf 10671546515)) (node (lf 12013854883) (lf 121510330671253) (lf 3506559) (lf 12013854883)) (node (lf 11879702699) (lf 140202699612367) (lf 11879702699) (lf 11879702699)) (node (lf 11584834534455803985946) (lf 17114718415) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 10404368998033204142098) (lf 1053955576194228418) (lf 3506487) (lf 10404368998033204142098)) (node (lf 100616656707747) (lf 8120967257) (lf 1490998) (lf 100616656707747)) (node (lf 97318457409704) (lf 843875) (lf 97318457409704) (lf 97318457409704)) (node (lf 8523341883) (lf 140753327751344) (lf 8523341883) (lf 8523341883)))) (node (node (node (lf 147339658756124) (lf 15235326147) (lf 1720444884026638398) (lf 147339658756124)) (node (lf 14832345243) (lf 16040714443) (lf 3391835) (lf 14832345243)) (node (lf 96218878664867) (lf 999920078253801626) (lf 128658296356966) (lf 96218878664867)) (node (lf 11437260579666835947542) (lf 843849) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 14161240211) (lf 6912794691) (lf 3227907) (lf 14161240211)) (node (lf 12819095707) (lf 745555) (lf 3424633) (lf 12819095707)) (node (lf 12684992683) (lf 69825498701915) (lf 12684992683) (lf 12684992683)) (node (lf 466985) (lf 15906726093) (lf 466985) (lf 466985))) (node (node (lf 10805764233) (lf 972891882211819656) (lf 3277083) (lf 10805764233)) (node (lf 303139) (lf 8117540287063797563540) (lf 109962437656616) (lf 303139)) (node (lf 11745452199) (lf 1144036915530023070) (lf 11745452199) (lf 11745452199)) (node (lf 846779546229620890) (lf 131407411994799) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 120409073885339) (lf 14832771277) (lf 3440955) (lf 120409073885339)) (node (lf 127005875314855) (lf 15101272277) (lf 1523770) (lf 127005875314855)) (node (lf 417827) (lf 7181492323) (lf 417827) (lf 417827)) (node (lf 69823216672799) (lf 2007219) (lf 69823216672799) (lf 69823216672799)))) (node (node (node (lf 13691617436) (lf 8338874188302428700867) (lf 140754603065534) (lf 13691617436)) (node (lf 8117414157133615939732) (lf 8781650092566125297862) (lf 3514795) (lf 8117414157133615939732)) (node (lf 129205167038635) (lf 53332555817045) (lf 136355146301546) (lf 129205167038635)) (node (lf 105015777091735) (lf 991305) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 5704491029) (lf 127007486189767) (lf 3547567) (lf 5704491029)) (node (lf 14966841503) (lf 14698569923) (lf 3539321) (lf 14966841503)) (node (lf 15906250925) (lf 8523604059) (lf 15906250925) (lf 15906250925)) (node (lf 12416639145) (lf 69826438324327) (lf 12416639145) (lf 12416639145))) (node (node (lf 972865490509791368) (lf 12175256455500821782594) (lf 3260721) (lf 972865490509791368)) (node (lf 95119098552483) (lf 1540282755513466950) (lf 128654135607336) (lf 95119098552483)) (node (lf 16040452263) (lf 141302345490641) (lf 16040452263) (lf 16040452263)) (node (lf 4094124077) (lf 140203773452463) (lf 4094124077) (lf 4094124077))) (node (node (lf 120409073868947) (lf 15906611405) (lf 3522881) (lf 120409073868947)) (node (lf 127005875364007) (lf 15101272265) (lf 126457259802696) (lf 127005875364007)) (node (lf 3959840787) (lf 15504007331) (lf 3959840787) (lf 3959840787)) (node (lf 140200551866543) (lf 134155586912434) (lf 140200551866543) (lf 140200551866543))))) (node (node (node (node (lf 1335443) (lf 1144019321196232862) (lf 140754200461496) (lf 1335443)) (node (lf 2214830101) (lf 7449862223) (lf 3391829) (lf 2214830101)) (node (lf 792726454291169416) (lf 12765570287955625000986) (lf 123159530176596) (lf 792726454291169416)) (node (lf 12550824083) (lf 131407143526567) (lf 12550824083) (lf 12550824083))) (node (node (lf 13825851550) (lf 5704884293) (lf 141304358969569) (lf 13825851550)) (node (lf 4228112411) (lf 15101206729) (lf 3391859) (lf 4228112411)) (node (lf 837765199746654370) (lf 123709890977949) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 855785096552431766) (lf 130307900334251) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 3691175955) (lf 114912455614661) (lf 3162383) (lf 3691175955)) (node (lf 123156108132508) (lf 134705007239381) (lf 3383707) (lf 123156108132508)) (node (lf 7449485359) (lf 123710025195679) (lf 7449485359) (lf 7449485359)) (node (lf 1531963) (lf 17114718439) (lf 1531963) (lf 1531963))) (node (node (lf 50031738724379) (lf 129207314800843) (lf 3359031) (lf 50031738724379)) (node (lf 56628540137507) (lf 5973385289) (lf 116560447045686) (lf 56628540137507)) (node (lf 11879702701) (lf 9445746397715736690848) (lf 11879702701) (lf 11879702701)) (node (lf 12684984476) (lf 140753462198448) (lf 12684984476) (lf 12684984476)))) (node (node (node (lf 13490266249) (lf 1441185969646010400) (lf 210015244632158) (lf 13490266249)) (node (lf 10805813403) (lf 16040730831) (lf 3408215) (lf 10805813403)) (node (lf 1400875) (lf 122610245001371) (lf 136354475212896) (lf 1400875)) (node (lf 1387139474911428628) (lf 130857387475110) (lf 1387139474911428628) (lf 1387139474911428628))) (node (node (lf 10403111059) (lf 116561924366530) (lf 3187075) (lf 10403111059)) (node (lf 12819112095) (lf 6107603027) (lf 3252619) (lf 12819112095)) (node (lf 90673421238059478307651620) (lf 1008927826794610844) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8120639543) (lf 1071986469458493610) (lf 8120639543) (lf 8120639543))) (node (node (lf 12282159251) (lf 972891882211819716) (lf 3326223) (lf 12282159251)) (node (lf 15235080355) (lf 134705007206549) (lf 3539327) (lf 15235080355)) (node (lf 11879702695) (lf 140202699612319) (lf 11879702695) (lf 11879702695)) (node (lf 855787295844221098) (lf 17114718383) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 120407194837147) (lf 13758980293) (lf 3522871) (lf 120407194837147)) (node (lf 127004935774371) (lf 8120901705) (lf 139650191573046) (lf 127004935774371)) (node (lf 1466419) (lf 876643) (lf 1466419) (lf 1466419)) (node (lf 8523341879) (lf 203416228479026) (lf 8523341879) (lf 8523341879)))) (node (node (node (lf 1417373) (lf 13624729795) (lf 141304358756543) (lf 1417373)) (node (lf 12684861589) (lf 14966972615) (lf 3440987) (lf 12684861589)) (node (lf 102816082665643) (lf 990912328639266970) (lf 136354877866086) (lf 102816082665643)) (node (lf 11437233557518980268054) (lf 843817) (lf 11437233557518980268054) (lf 11437233557518980268054))) (node (node (lf 7748434236364146507923) (lf 6912860231) (lf 3350935) (lf 7748434236364146507923)) (node (lf 14966579355) (lf 6107586627) (lf 3449251) (lf 14966579355)) (node (lf 15906218155) (lf 6510338127) (lf 15906218155) (lf 15906218155)) (node (lf 991289) (lf 15906726061) (lf 991289) (lf 991289))) (node (node (lf 12416458903) (lf 972891882211803272) (lf 3178785) (lf 12416458903)) (node (lf 3020234789) (lf 9003002018649834406036) (lf 116559507521576) (lf 3020234789)) (node (lf 12819226795) (lf 12986944728738600517712) (lf 12819226795) (lf 12819226795)) (node (lf 855786745484361882) (lf 140203773485263) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 102815008776339) (lf 15906513101) (lf 3522875) (lf 102815008776339)) (node (lf 100617059360931) (lf 14564368585) (lf 139650460008506) (lf 100617059360931)) (node (lf 417811) (lf 6913024067) (lf 417811) (lf 417811)) (node (lf 105015911309487) (lf 1859795) (lf 105015911309487) (lf 105015911309487)))) (node (node (node (lf 148439304618014) (lf 1613893) (lf 140754602934462) (lf 148439304618014)) (node (lf 1302559) (lf 1712209) (lf 3391851) (lf 1302559)) (node (lf 102816082649251) (lf 53332555767885) (lf 1917034) (lf 102816082649251)) (node (lf 105015642742935) (lf 991273) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 14295408787) (lf 127007486173379) (lf 3383707) (lf 14295408787)) (node (lf 6509830173) (lf 14698569875) (lf 3187075) (lf 6509830173)) (node (lf 15906218149) (lf 8523604047) (lf 15906218149) (lf 15906218149)) (node (lf 136901614297257) (lf 16040943847) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 972878685320429716) (lf 120410416455883) (lf 3375413) (lf 972878685320429716)) (node (lf 11544076450) (lf 1540282755513466902) (lf 136350717116456) (lf 11544076450)) (node (lf 16040583343) (lf 123709890961617) (lf 16040583343) (lf 16040583343)) (node (lf 499757) (lf 17248936173) (lf 499757) (lf 499757))) (node (node (lf 837756402579759250) (lf 8707854109071898132676) (lf 3547567) (lf 837756402579759250)) (node (lf 819750800968704162) (lf 16711950553) (lf 136352864600136) (lf 819750800968704162)) (node (lf 12550856883) (lf 15772442819) (lf 12550856883) (lf 12550856883)) (node (lf 140200551866527) (lf 16712114389) (lf 140200551866527) (lf 140200551866527))))) (node (node (node (node (lf 1597587) (lf 1144019320927797406) (lf 136905573990584) (lf 1597587)) (node (lf 6241394717) (lf 14027448523) (lf 3424597) (lf 6241394717)) (node (lf 828755251310133384) (lf 122610379350219) (lf 136353669906516) (lf 828755251310133384)) (node (lf 837769598262853778) (lf 130857387704518) (lf 837769598262853778) (lf 837769598262853778))) (node (node (lf 1812111379) (lf 117111478853827) (lf 17249067233) (lf 1812111379)) (node (lf 6375596059) (lf 1008921229322191048) (lf 3424627) (lf 6375596059)) (node (lf 1053937981860438178) (lf 121510733455565) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 855784546461073558) (lf 130307900137643) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 3691241495) (lf 110514274869385) (lf 3211535) (lf 3691241495)) (node (lf 11476967587) (lf 134704738771141) (lf 3408255) (lf 11476967587)) (node (lf 7449468971) (lf 140202833862863) (lf 7449468971) (lf 7449468971)) (node (lf 11584834534455804051498) (lf 16040911055) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 50031738707987) (lf 129207314768067) (lf 3408183) (lf 50031738707987)) (node (lf 56628540203047) (lf 8120901717) (lf 123157516910646) (lf 56628540203047)) (node (lf 11879702697) (lf 9445746396616225063072) (lf 11879702697) (lf 11879702697)) (node (lf 1564735) (lf 130857723101360) (lf 1564735) (lf 1564735)))) (node (node (node (lf 368669) (lf 13356277955) (lf 210015244632126) (lf 368669)) (node (lf 10537361557) (lf 13893198023) (lf 3424599) (lf 10537361557)) (node (lf 58827831877675) (lf 999920078253867210) (lf 1835104) (lf 58827831877675)) (node (lf 34638307680279) (lf 1071983720075411622) (lf 34638307680279) (lf 34638307680279))) (node (node (lf 12013723795) (lf 1630279) (lf 3195139) (lf 12013723795)) (node (lf 14966595743) (lf 5704933443) (lf 3375481) (lf 14966595743)) (node (lf 11879686315) (lf 1826911) (lf 11879686315) (lf 11879686315)) (node (lf 3825655849) (lf 1071985919098699946) (lf 3825655849) (lf 3825655849))) (node (node (lf 12282224791) (lf 936859236700815496) (lf 3277079) (lf 12282224791)) (node (lf 15235113123) (lf 134704470204565) (lf 100066832859176) (lf 15235113123)) (node (lf 12819243183) (lf 1008928926708908190) (lf 12819243183) (lf 12819243183)) (node (lf 855787295844221082) (lf 140203773485287) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 102814874558611) (lf 14832738507) (lf 3359035) (lf 102814874558611)) (node (lf 100617059377319) (lf 53332287332425) (lf 126456320278586) (lf 100617059377319)) (node (lf 450611) (lf 811075) (lf 450611) (lf 450611)) (node (lf 8523341855) (lf 2007267) (lf 8523341855) (lf 8523341855)))) (node (node (node (lf 1679517) (lf 14161633475) (lf 140203773386943) (lf 1679517)) (node (lf 14832345237) (lf 16040714439) (lf 3408225) (lf 14832345237)) (node (lf 129204361732267) (lf 999919527894007962) (lf 1884262) (lf 129204361732267)) (node (lf 11437260579116744491030) (lf 8121016393) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 1220629) (lf 12027736546106405347394) (lf 3449251) (lf 1220629)) (node (lf 12819095703) (lf 14698586323) (lf 3473785) (lf 12819095703)) (node (lf 11879686309) (lf 8523620447) (lf 11879686309) (lf 11879686309)) (node (lf 8120639529) (lf 130307833036972) (lf 8120639529) (lf 8120639529))) (node (node (lf 14563860617) (lf 58829979623499) (lf 3457325) (lf 14563860617)) (node (lf 335909) (lf 9002984002601856041108) (lf 123156577386536) (lf 335909)) (node (lf 16040452267) (lf 12986944728738600517664) (lf 16040452267) (lf 16040452267)) (node (lf 1548349) (lf 140203773485231) (lf 1548349) (lf 1548349))) (node (node (lf 120407194820755) (lf 14832738501) (lf 3408193) (lf 120407194820755)) (node (lf 127005338427555) (lf 16711885013) (lf 116561655005256) (lf 127005338427555)) (node (lf 3959873587) (lf 15772475619) (lf 3959873587) (lf 3959873587)) (node (lf 105015911309471) (lf 1859763) (lf 105015911309471) (lf 105015911309471)))) (node (node (node (lf 1433759) (lf 46734412128323) (lf 1153061708313116862) (lf 1433759)) (node (lf 2214846491) (lf 14027448521) (lf 3285391) (lf 2214846491)) (node (lf 129204361715875) (lf 53332555767837) (lf 2031736) (lf 129204361715875)) (node (lf 855785096552530086) (lf 598057) (lf 855785096552530086) (lf 855785096552530086))) (node (node (lf 117108525670547) (lf 113263121064130) (lf 3178765) (lf 117108525670547)) (node (lf 1297089471455674396) (lf 12544200349672429731908) (lf 3219847) (lf 1297089471455674396)) (node (lf 15906349229) (lf 8523603999) (lf 15906349229) (lf 15906349229)) (node (lf 16711622839) (lf 17114718443) (lf 16711622839) (lf 16711622839))) (node (node (lf 972878685320429704) (lf 120410282221763) (lf 3391797) (lf 972878685320429704)) (node (lf 11544101029) (lf 1540282755110715414) (lf 1376296) (lf 11544101029)) (node (lf 8781505959783715651750) (lf 141302345474209) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 499741) (lf 17248936145) (lf 499741) (lf 499741))) (node (node (lf 981871590655615122) (lf 1695823) (lf 3342663) (lf 981871590655615122)) (node (lf 1035923583082487970) (lf 16711885001) (lf 1638472) (lf 1035923583082487970)) (node (lf 12282388643) (lf 15772442787) (lf 12282388643) (lf 12282388643)) (node (lf 140200551833775) (lf 2039929) (lf 140200551833775) (lf 140200551833775))))))
set_option maxRecDepth 65536 in
private def p2266840 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148e28382e30a19 0x148c17382eb0a09 0xbac17684f88a47 0x6e60dc84ce85db) (w 0xe2a292c0f30715 0x111c00e452781da 0x10bc25f84468a53 0x39c223c003003a)) (q (w 0x98c10d40e581ca 0x14961fb85248a57 0x14b6132834b061d 0x10fa232c4c508c9) (w 0x14be009842b097a 0x10ac00145318006 0x4c21884408857 0x4fc138801a8883))) (q (q (w 0x14ba299c3ab075e 0x120a297c00301b2 0xc42241c48b087a 0x114072453580f6) (w 0xfcc0e640e5808e 0x14e621184188a6f 0xeba29dc15d0049 0x48c1d7453d877a)) (q (w 0x14ee14b853a8a7f 0x10c4217836f0005 0x10c6214840286df 0x150624784b50991) (w 0x130a237c43d08dd 0x13042424543898a 0x10e621c84888a8b 0x118a244c4b10801)))) (q (q (q (w 0x99c18b44638876 0x15261e2841a8a8f 0xfb422e84c50945 0x10f426184108a97) (w 0xb6c141840c887b 0x10f621e845c8987 0x103a228c4bf08a1 0x12ca2a6c411050a)) (q (w 0x130422f4437886e 0x12ce25c840088bf 0x10422a7c1590049 0x3cc1c44551866e) (w 0x155603d81d48aa7 0x121624284c1092d 0x10d600e84350899 0x123a226c4c50915))) (q (q (w 0x150416d448b896a 0x7b4208448f8aa2 0x14e22a0c337092f 0x3840c84557877e) (w 0x156e1e283888ab3 0x10022aec2a504a5 0x8ec1c3455f836a 0x158e17d83648ac3)) (q (w 0x15961c9839509a5 0x159427d839f09b1 0x15961e483e889f7 0xeda2b3c2770459) (w 0x3dc1c4456984f6 0x4222b6c3c90ad7 0xadc188456f81e6 0x78c00a81e08ae3))))) (q (q (q (q (w 0x844136822c83c3 0x96412b853083c7 0xc14181806500ce 0xb6a032c10f0222) (w 0x10b421540678462 0x95e21f80128223 0x62212cc3370819 0x10ae0da817103b2)) (q (w 0x10ba216c16f0325 0x9ac18a442f897e 0x10ee21d847a887f 0xc5a23dc38107f5) (w 0x3e41c744bf84d6 0x15ce15582c08a63 0xafa2bac1bd0345 0x120c15f45778556))) (q (q (w 0xaac118822305b6 0x123426084a48463 0x124424d846a8907 0x15e61bb83a888d7) (w 0x15ee2658439057d 0x1324234c4b508d1 0x15fe0b781888afb 0x101a2c0c0d70311)) (q (w 0x1ec25f4583837e 0x126c24c4585800e 0x1126224801c8933 0x3960c980e50321) (w 0xfea2c3c1eb081d 0xf1420c4187830e 0x1c01684be8b13 0x11b623e846c897f)))) (q (q (q (w 0x121a2c5c3cf0831 0xef41c34487896a 0x163e0b881888b1b 0x124225849f089d) (w 0x120c16d4049803a 0x844135444f87da 0x111625e84448907 0x12f61b5836d0a25)) (q (w 0xc44189821704d5 0x1c0048186842f 0x5c40b784e28627 0x16460e084048a27) (w 0xfa22c9c4230805 0x106a2cac167079a 0x16661e6859783f6 0x642252c4a507d9))) (q (q (w 0x6bc0bb859b83d2 0x9d613a82a6835f 0x8122cec2e30aed 0xa5c1f3459f8176) (w 0x69a144c23f0512 0x3cc0cf45a181f2 0x73404885328b47 0xecc1d4453383aa)) (q (w 0x140e15985028b4b 0x9522d3c3bb0819 0xbfc02f45a9801a 0x3240e645ab801a) (w 0x31c06e45ad8196 0x16c617f84088b5f 0x1042217c42f0005 0x49a0f9c1f30672)))))) (q (q (q (q (q (w 0x111400e4339826a 0xecc1da801a888b 0x16d605a81ce8b67 0x12722dbc00d0211) (w 0x12d4230449d8982 0x16e617f840688c3 0xe3a2ddc00d04a5 0xbf420445bd86ee)) (q (w 0x170600c81e48b7f 0x120a2e1c099065a 0x4c42d7448384da 0x14f61bb853c8263) (w 0x15b22d7c2eb0abd 0x7042d5456d86f6 0x16860bf85a08b57 0x16122d8c1c10b61))) (q (q (w 0xaf425f4585857a 0x14fe1bf853e897f 0x4a001c4330005 0x112c00e40138886) (w 0x4b622b812c803b 0xfb2219c4a307d9 0x12a41f64443894e 0xfb625583ec8897)) (q (w 0x1242096c4a10259 0x11f423a44578936 0x10ce262843288eb 0x124a238c4c108e1) (w 0x1304252447d8982 0x110e25a84428923 0x116a001c4ad0005 0x127c00e445b893e)))) (q (q (q (w 0x8c61728230803b 0x124e1d48135075d 0x126e0b881b30b01 0xe1a24fc1530049) (w 0x2e402844a186f2 0x129600f83508947 0x138a0f8c1f10821 0x2d403e44a7892e)) (q (w 0x12ae0f584108953 0xa5412044a7894e 0x12d62d983a8895b 0x13061ce82eb09ad) (w 0x94a262c1230a65 0xeb22c0c28b052a 0x76424d45c5822e 0x6dc0d684ce8937))) (q (q (w 0x171e15982dc836f 0x126a268c39d09a1 0x145221ec1eb087a 0x89415f45c9872a) (w 0x124426345cb863a 0x4b20f8c1f10b9b 0x5c4248412d8762 0x13541ce85068b9f)) (q (w 0x141e1ce84d889ab 0x76c0b0810f0259 0xa5c11f40d581aa 0x4b6263840c821f) (w 0x5861b983bb0922 0x76e17182e909ed 0x76c28282e509f1 0x125403281c683b7))))) (q (q (q (q (w 0xad4248406588e6 0xabc1588110856b 0x1256148848286e7 0x10f619b843d09bd) (w 0xe7428f44f78a42 0xec0c544f989be 0x114c22d81628a0b 0xb7222dc02700d6)) (q (w 0x4641d545d18556 0x87c15f411986fe 0xe6c269421f855e 0x5fc0c0800a855f) (w 0x13b60f484ec89a7 0x2fa092c0c90249 0xa14040844508aa 0x104410680a7028e))) (q (q (w 0x11dc0e481c7081e 0x117422f846f0a86 0x6cc0ec81eb02e2 0x1444040c4d70936) (w 0xcdc2e840bf89ee 0xdbe1b8836e8367 0x14a412b821f085d 0xa0c16d421f888a)) (q (w 0xcf619e84c28507 0xac615880390581 0x1aa1b8c46108e5 0x72e0e381cb02f6) (w 0x72201fc03f0135 0x3ec1c7409b83b2 0x10be05a83148393 0x16ba22ac39d09bd)))) (q (q (q (w 0xc3a21bc4c9086e 0xdac221442f885e 0xbdc1fe858288bb 0x11ce15582da88df) (w 0x130e1fe82f7080d 0x8aa040c43d0101 0x100a108c21104da 0xdbc219426d85f2)) (q (w 0x10e4225443d8a52 0x13de17385d089af 0xe22182c2ad0609 0x341284511877a) (w 0x3cc0de81068ba7 0xde41bd800a820f 0x16361bb858c8bab 0x6a297c0d30a5d))) (q (q (w 0x175e18b809904de 0x7522ecc3f10622 0x7922edc1cf0266 0xd9a2eec1d50266) (w 0x83c12045df854a 0x178e23683ec8bc3 0x8d422341938326 0x541db44478466)) (q (w 0x2bc06243b7802e 0x179e14883148bcb 0x3f22f4c2fd0805 0x17ae1c3838b0792) (w 0x17b605d80b503a1 0x6422f7c2e70801 0x4841d545f183da 0x17d61a1841c8be7))))))) (q (q (q (q (q (q (w 0x22604580890ae5 0x83404380850ae5 0x10cc25740878112 0x22e15b82d88113) (w 0x74a0efc1df0a09 0x7ec0ea42d9824e 0x57410345058242 0x6ac0f481928bef)) (q (w 0x4ac105419382de 0x1502095c1dd0312 0xd1c20c41dd8992 0x28405184108a83) (w 0x9941e083a88143 0xea619d84108147 0x17ce1bb83d30be5 0x89611282210a5d))) (q (q (w 0xb42297c2f500b5 0xcec20645f985ea 0x2f418f83568bf7 0x5bc0d58190817b) (w 0x2f4242857286af 0x15c205ec2e30076 0x13aa242c2b70bce 0x14a22cdc4f30b36)) (q (w 0x103c2a680a1028a 0x17f607883888bcf 0x17fe15282f106c1 0xdbc03481790921) (w 0x112429484530006 0x9c0418149003a 0xc142088281014a 0x6a00ec47d0606)))) (q (q (q (w 0x2a034c27b0132 0x952052c183030a 0x142140c2530bc2 0xa6030805f0052) (w 0xea2017c02f07f5 0x8aa181c2b30b9a 0x1ec18a42138426 0xdbe03d81d2860b)) (q (w 0x14d2224c267061d 0x150c19e4453857a 0xa14141433d889a 0x11f615d83fa8507) (w 0x2a620880a905b9 0x77216ec1c1080d 0xccc24b41dd8916 0x6ce17181b28a6b))) (q (q (w 0x6522f0c20f0459 0x3ac0cf460182de 0x181609183aa8c07 0x3f2303c2f505a9) (w 0x7b41ab40cb8196 0x149e11f85268c13 0x182e0be81f9033d 0x14822bfc1ab0afd)) (q (w 0xd20d9c5090366 0x1584012460d807a 0x4960a981248c1f 0x17f22dec3cf0b79) (w 0x56c01245fd8792 0x184e05b853a8c23 0x6f430ac39509bd 0x185e28b83f3033e))))) (q (q (q (q (w 0xd1c1a483cd0049 0x1866212841b083a 0x111c27f82e505b5 0x163c26f80d30b62) (w 0x114231848d0936 0x7641f68491008e 0x13cc28981ab0326 0x5040ff81fb09d6)) (q (w 0xcbc1a380bb004a 0x1424155842506d6 0xe4c27f404787fa 0xbf41b282a50283) (w 0x64e2128047015a 0x92223c2f90499 0x10640ae81930796 0x145c2128619008e))) (q (q (w 0x137c2d884fe808f 0x163e1eb841a8327 0x13ca2d8c3d50831 0x186e0fe861983b2) (w 0xeba2c7c1ff0b1d 0x1940e3851d021a 0xc6c1f6844308ea 0xd2c14882ab0a16)) (q (w 0x7640b88419065e 0x7e401284f30796 0x14241f7820103fe 0x392032c1e707fa) (w 0xfb411a823308da 0x43615582e3089e 0xcbc0b781e70356 0xc6410f423586d6)))) (q (q (q (w 0x34c06c803901ce 0x77c0c581910622 0x11b421c850b0afe 0x112c198833508c6) (w 0xaac171810d07da 0x2cc0d5816f06d6 0x5741e58025013a 0x14241f882350832)) (q (w 0x19427581e707fa 0x43201cc36b0a1e 0x941e58419065e 0x6ac0ec84f303f6) (w 0x186c0b781e706d6 0x142403284eb0072 0xe6287836b07fa 0x1960eb81cf0c31))) (q (q (w 0x6f40ea80c901fd 0x13cc30b81a1013b 0xfcc0b7817109d6 0x34e01280b50172) (w 0xbfc0c481a900b9 0xac401b803b044a 0x118c21c85730b3a 0x19406983ed0896)) (q (w 0x142c18d823109fe 0xd3405a82ab05c6 0xcbc01280b9015e 0x106c20e8299079a) (w 0xff428483f30072 0x11c287851706d6 0xee04a81e48073 0xfcc1f781210a65)))))) (q (q (q (q (q (w 0x196077819e808f 0xc3c04982770659 0xe2069c1e3062e 0x184c20c40398846) (w 0xb403e40d9883a 0x62600a832c81cf 0x64612682150481 0xc5c187809300f9)) (q (w 0x77e05b820283af 0x153a10fc26f04d5 0xfbc1c48387052a 0xeec12c42258176) (w 0x90617f824c846b 0xd2025c04b0015 0xf2c20c4259816e 0xcc6155848e8563))) (q (q (w 0xcd61f9807303a5 0x39a21cc28f070d 0xf6c21040e78162 0xa3c10a82688897) (w 0x11d6193831488c7 0x39a247c0bb0b69 0x184c1c445338126 0x922b9c1a30716)) (q (w 0x16d61a5857f869a 0x184e19483270035 0xf1c30bc23b0719 0xaac04485ee8c33) (w 0x141e1c885068113 0xe3a2f7c03d0c0d 0xfd41ec8421052a 0x187602780248c37)))) (q (q (q (w 0xe2a08fc11f0049 0x152a087c389021e 0x6a2a5c49b06d6 0x187e187807304c2) (w 0xc42310c2b70ae2 0x3cc0d1461f8c3e 0x188e0fc84208347 0xfa41f1813b02d5)) (q (w 0x69602781a48c4b 0xaba30bc3d90c2d 0x4cc09342af873a 0x2d40be81d5091e) (w 0x189e1e784208267 0x158a0bdc17b0865 0x120c18a4563854a 0x1122242c2b7090a))) (q (q (w 0xb402844498576 0x2c40ea46298162 0x98425a40b7816e 0xdec1fd44b58036) (w 0x148419b850e8c57 0x18be30a85168c5b 0xbb427e82e90a19 0x23e047807c85d3)) (q (w 0xbb60ae81550755 0x7ec286c1fd0049 0x34608e80d08c63 0xe5e27f83970a2d) (w 0x18ce279849b09bd 0x140628083930a31 0x18d615d82bd0015 0xc3a015c02b011d))))) (q (q (q (q (w 0x13a2047c34b0c6a 0x145a31bc1b50356 0x8fa1ddc51d0776 0x8c1014639841e) (w 0x16c0cd80608c77 0x26e0b8809a80c3 0xa44182c2bd0609 0x2cc03e4291804a)) (q (w 0x120c18b463d8126 0xc5a31fc0210166 0xbac28746418c7a 0x190e155850885d7) (w 0x1902322c3250035 0x190615d800704ce 0xb6231fc0bb0c7d 0x159a16cc1f502fa))) (q (q (w 0x7ac27946478642 0x8ac13b830e8c93 0xe7c26e422b8422 0x2d4015427789fa) (w 0x145c03384fe8c97 0x193608c800a80cf 0x192e187864b0629 0x193e0d3804d0015)) (q (w 0x1b403b864d0035 0xdfc08f83aa8c9b 0x138e0f684e28ca3 0x159a329c2930905) (w 0x6ec0cf45678592 0x195601280ef033f 0xeaa32bc3910a2d 0x14ba08bc3d7022e)))) (q (q (q (w 0xfcc01a4659818a 0x45c00d465b85aa 0x13b627684f48cbb 0x6ba32fc02d0015) (w 0x10942fa41af81c6 0x19860df81a08beb 0xaa24dc49b09b1 0x192c24284830042)) (q (w 0x8c25244d9856e 0x198e1df84b4894b 0x136a068c0d10049 0x75226dc51b073a) (w 0x35c26f451b8246 0x34407b802481af 0xe3a332c18306f6 0x7521c7c2950532))) (q (q (w 0x3a40af466780f2 0x146e0c1851a8cd3 0x1452335c4230b31 0x1472336c4fd0726) (w 0xe7c26f466f86da 0x13b2339c4ff0ce3 0x1e418b467583d6 0x19e615d8677804a)) (q (w 0x920c4c0190311 0x98c005467b84c6 0x19f62ed861284c7 0x11e17683c3008d) (w 0x73a176c3230c89 0xfcc2ed83f30bb2 0x176c2eb81ce8647 0x6a2ebc07b08a6)))))))) (q (q (q (q (q (q (q (w 0xc44187807304be 0x6141b7425f8576 0x57c03c802486df 0x922ecc18303aa) (w 0xac2322c1f703ea 0x98c04742b18696 0x19fe03981e484c7 0x15c2340c26b0609)) (q (w 0x24c18b46838c26 0x17fe19085fe8127 0xa8c114832704f9 0x188213ec3b304c2) (w 0x6142eb42a38c26 0xdfc0c184c48767 0x1e42ed8682898b 0x1a0e03983168c43))) (q (q (w 0x6142eb82590049 0xdf4133849284b3 0x941e186508baf 0x180a328c37f0146) (w 0x6d4105460382fe 0xf0c2e2468583b2 0xaac27243c38b66 0x17160b8843289cb)) (q (w 0x1cc343c155039d 0x194219ac3f3066a 0x5ec08846898b66 0xfbc023411186e6) (w 0x5ee24982a2808f 0x2a151c2b70c0d 0x173c096437380f6 0x104151412d8556)))) (q (q (q (w 0x7ec262800a8c0f 0x1a3610080248d17 0x13a233ec3090cf9 0x16cc051468f835e) (w 0x5ee132817a8147 0x99405180930a59 0x19f60c2867c8127 0xaa348c3090bb5)) (q (w 0x15c62b8808b0166 0x92349c26f062d 0xaf41d940ab8156 0x1a560fe800b0767) (w 0x10ca347c68f0a29 0x142427582ab02ee 0x574346443389e6 0x994249415d883a))) (q (q (w 0xc5c13783108927 0x18ea25fc02d097e 0xa4c135463b8042 0xc3c29983168d2f) (w 0xafe26b82be8a67 0x1c15e8697062d 0x12ac2e784c689af 0x18b41b586978556)) (q (w 0x145c27985090a42 0x1484316812c8d33 0x5dc2f181ae825b 0xe4c0d781928bc7) (w 0xaac0bb83ed08da 0x145c284815d09d6 0x14e42ab84bd09e6 0x57634c84230562))))) (q (q (q (q (w 0x64e0ae84290b7d 0x954129820f0c8d 0xa942b1836100b2 0x70427d81af8852) (w 0x5760ae819305fa 0x64e117829d0499 0x10a417c81af0811 0x155e31d8420835f)) (q (w 0x160a2dfc1c10811 0xbf42df458385fa 0x1a609f80688c8f 0x111a0e2c1c50ce9) (w 0xadc23a4447854a 0x183615c860c88eb 0x17ba298c37b0a61 0x190422445ef8572))) (q (q (w 0xa4614884528c83 0xf0a33ac3d70d15 0xca430343c3802a 0x3460c180d08c0f) (w 0x136215cc2b90cb5 0xd2c04944d98596 0x2f618f80bc8127 0x962099c01f0265)) (q (w 0x2ec099425980f6 0xc7e00686588267 0x147a00ec2ad0039 0xa942dd465982ba) (w 0xbfc2c945bb85f6 0x1a2e01c81410cb7 0xcbc34586970a41 0x196627986590a12)))) (q (q (q (w 0xd4405c80af0b55 0x2be17f800d0b02 0x160621183cd0835 0xf922d5c6590a2d) (w 0x145a13ac3e904ea 0x177a2d5c5ab06d6 0x16ac28f45df85f2 0x5de0bb81f08cb3)) (q (w 0x48e13381230015 0x48c1358009024d 0x74c04b82590247 0x9bc2e18189065a) (w 0x7c03c8311062e 0x1a2e01c852083e3 0x16cc30f85c30669 0x11e1f88047076a))) (q (q (w 0x7b40d5816f0219 0x145c28484eb0c5a 0x11c25e810d8a1e 0x7c401c868b004a) (w 0xffc32c83f107e6 0x7d432a862e808f 0x19640f88047004a 0x11e1f983f107fe)) (q (w 0x5c04a80350245 0x7542ed831503ca 0x2d405c80bb0b86 0x11c1a884a5091e) (w 0xfcc1f883ff0cb2 0x16a427040478072 0x140414f839505fe 0x1a0c05140958a32)))))) (q (q (q (q (q (w 0x8bc12040a384ca 0x122c03382db053e 0xb8c15585a70992 0x145c284862d0a3a) (w 0xfbc05180950a1e 0xfc41ff865901a6 0xe82023c039008e 0x1204009825b0762)) (q (w 0xe16d82330006 0xe4c27f80af0c29 0x4e01c80470a2e 0x19ac023c50d0839) (w 0x108c158857f0846 0x2561ff86590cd6 0x1312091c37d08f9 0x104420681e70772))) (q (q (w 0x6fc2dc84fe8467 0x1982120c62d0462 0x122c0d980430c8a 0x48c005425b82fa) (w 0x132411a851d0466 0x90418c845304b6 0xffc32c810d02fa 0x18b428b836b0a42)) (q (w 0x25400985090a1e 0x68404e81a68467 0xec01a409d82fa 0xee0c2848f0bb6) (w 0x148428b836b0219 0x2d405c80bb013a 0x25411984a506a2 0x2a04ec3ff0cb2)))) (q (q (q (w 0x9941e081230a7e 0x122c24e80028247 0x1324263817302ea 0xeec28e840d02c2) (w 0xc6418e82910246 0xc04086817d0482 0x8c01083ff0cb2 0xdac171852104fe)) (q (w 0x18b405e82ab0a2e 0x25400985090a1e 0x99c1d74003813a 0xf5c090867506fa) (w 0x25613386788027 0x141204ec2ff05b9 0x4e009818500f6 0x49a05ec17d0ae9))) (q (q (w 0xd3434a410d8bb6 0x5ce09f81e482c3 0x10b206fc13d01bd 0x7d403241758356) (w 0x87c188406582fa 0x49c0e841f5862e 0x8ce0df8408843f 0x5aa11ac39f09fd)) (q (w 0x9061f583e302a2 0x145a12dc68703a5 0x3bc08443018726 0xbf41b040ef82ce) (w 0x7c01080948213 0xecc28d800a812b 0x83218ec09500f2 0xbb430f40a18142))))) (q (q (q (q (w 0xe7e0a783e8866b 0xe8609a817303a5 0x191a12fc2ed04bd 0xeee00183b18852) (w 0x5ac09781390399 0x10b60a085168783 0x15521ddc3bb09f5 0x5bc2e6447d830a)) (q (w 0x4d609a836e8903 0xe7e2fb839f040d 0xeec218c2f90861 0x4e433f449d8006) (w 0x60c2ec81cd03aa 0x1316147824c897b 0xeea032c1bd00c9 0x920d7c003035e))) (q (q (w 0xd041a284fb00ca 0x8ca032c003035e 0xc214806505f2 0x177c34882ec80cb) (w 0x1024140839f00b2 0x1941dd82f9054a 0x10a40d78341068a 0x16ac24e83f30006)) (q (w 0x10942f4406587fe 0x8ce1588024835f 0x17d40ae81fb03fa 0xc03284250686) (w 0xe2414b838a8007 0x576149843880cb 0xa5e1c58611070d 0x3dc06486670049)))) (q (q (q (w 0x17cc012439f8712 0x55c1c4431d863a 0x8f429543bb82a6 0x1e42e181d087ff) (w 0xe1c1e48611024e 0x10e60c480030716 0x2c03986350a8d 0xc761d9831d0b66)) (q (w 0x1e414b82150015 0xf9a24ec30f0622 0xcb40a6827b04e6 0xc5c1e480730712) (w 0x127421c82150cf2 0xc18e800b0576 0x26410b42738766 0x176c0e781e5002e))) (q (q (w 0xe7c01283bd00f2 0xc13981830ada 0x13ac0ee82da84e7 0xa220eec62d0a1e) (w 0x75403983c102e6 0x60c07680c90b5a 0x183c1c3823d0016 0x8401183c700ca)) (q (w 0xecc00185d504e6 0x61412d825884e7 0x99c196800b012e 0xc4418b85c304de) (w 0x153c29d838884b3 0xaf412c426f852e 0x25603c80950016 0x9433280df0be5))))))) (q (q (q (q (q (q (w 0x37e0c1800303e2 0x14c212cc6930b09 0x14fa144c293051e 0xdba149c26507a2) (w 0xc7619681270132 0x256001809504dd 0x25604a86350145 0x1324155866f0885)) (q (w 0xee42848521081e 0x6140058215070e 0x79c0f8831702da 0xc1378079012a) (w 0x8f41b9409584e6 0xf1c0ae8387062e 0x2560018635012a 0x13ac16d846b06ad))) (q (q (w 0x143c28482e30c5a 0x5b61ab84e68147 0x28a1abc2e30a1d 0x38407680df0552) (w 0xa4c1c4822f0c8a 0x9cc0f383bd0b1a 0x1702051c0950006 0x170c10b80df802e)) (q (w 0xa4e0ee8520842f 0xa4c1e8c3570a11 0x3241c5822f0527 0x1e4051821703a6) (w 0xc13781f10552 0x25413986450306 0x19407c82068147 0x2542b680a30042)))) (q (q (q (w 0x114a04ac00304e6 0xc72051c07b04b2 0xc5c0c4802304ba 0x175403d84530146) (w 0x2541fa837b06ee 0xbe411f40958006 0xed41d540f98806 0xfc407c411b8236)) (q (w 0x163408d833504be 0x3f207cc429077a 0xe2c0e9c1f70762 0x100c03c82150646) (w 0xf241ae80250cf2 0x4e403483e507d6 0x1274005825f0852 0x18d404a80f90146))) (q (q (w 0x74c0e741f18006 0x5f41d880ca83a7 0xe2c1e4807903a6 0xc04a8387052e) (w 0xfcc20140cb83e2 0x454137835d039a 0x10a400f81650aca 0x19e410a80ca83a7)) (q (w 0x97c24e81f103a6 0x3e431a80a30016 0x17a2065c0950006 0x9403c81f507e2) (w 0x3e406580090ada 0x32e04a80030852 0xf8c09d82ed0211 0x10a41e382a107d2))))) (q (q (q (q (w 0x32e04a80030196 0x81c0cc819b0179 0xf1c15083b30c4a 0x10a401080230016) (w 0x2f405185d4817b 0xddc1bd837907ea 0x32c21483ef080a 0xe1a04ac003012a)) (q (w 0x100a05ec2950532 0xe22065c35906b6 0x2a07cc151029a 0x4841d7847d04ce) (w 0x4340ea410987a6 0x2e405d803a821b 0x32c0b985368077 0x10a41f283e9076e))) (q (q (w 0xd441e483bb01f2 0x32e05e826f004a 0x1324234860909d5 0xee40708521081a) (w 0x4cc19783870716 0x48600180950196 0x6242e181270bd9 0x2c0908215085e)) (q (w 0x7c1a280790076 0xc31a80950196 0x9bc08480248197 0x48627282da8213) (w 0x4820a6c49709d5 0x1324234848b0c12 0x7b42754121829a 0x5f40908520829b)))) (q (q (q (w 0x10bc0ed85c3091e 0xec00582670472 0x3840398109068a 0x46c1c4822f096a) (w 0x18d406583bd0b1a 0xc04a80bd065e 0x170c06f843e8077 0x4261e881dc8197)) (q (w 0x8bc06582a90525 0x146c2d080c90716 0x2ec05c848f03aa 0x15b4012834500f2) (w 0x2f401d80090306 0x9201dc0950006 0x61408640cb8ada 0x43208dc01f0016))) (q (q (w 0x11a40ba4121840e 0xfbc21485e882a3 0x170c34041758076 0x1294090419981be) (w 0xfdc04a85d500f6 0xc01d837706f6 0x1a41f3412182ea 0x3cc0b582d900d3)) (q (w 0xa441c6810d0312 0xa54145829900f6 0x2541a884a50016 0xddc1bd837907ee) (w 0x5d409080030076 0x1e405d811a8243 0xde41bd83770242 0xee00180950076)))))) (q (q (q (q (q (w 0x2561ec823d070d 0x1282090c1fb0895 0x5d61ed800b0472 0x9431883db073d) (w 0x8ca0cdc37b0306 0x74e01d84230cd6 0xc4410b8189043d 0x7c01081610576)) (q (w 0x58603c81fd069a 0x5840c18217039d 0x7f403c86270bea 0xec0e98021069a) (w 0xf4c1d741618006 0x6f42b985a28313 0x57418b41d381e6 0x126c27741dd817a))) (q (q (w 0x2410c818683e3 0x2cc18b81f5000e 0x164a0c3c203082e 0xb520fbc3fd05ee) (w 0xf416b42078c96 0x81e15b82068433 0x5ec18b837d06e5 0xadc1a583d504ca)) (q (w 0x87e0ff842082f7 0x75c33d82890015 0x8f60c1862a8467 0x101212cc3c50a71) (w 0xde411f425f8846 0x9ce1ec855684cf 0x1282144c23f070d 0x2cc0fa8317042a)))) (q (q (q (w 0x165c01242918842 0xde404a86788527 0x7d400b80e68543 0x74200bc53304d6) (w 0x4540b282a700d2 0x1a630983270612 0x17f4073c2af0a3d 0x22c01e800b06f2)) (q (w 0x37c15383e68117 0x7540e6807302e6 0xfbc1f983bb01f2 0x9420a80690116) (w 0xd0c0cd83c50526 0x1a60fb834b069a 0x22e0ae837b04c5 0x5f41ec86210049))) (q (q (w 0x456090862303f2 0x4d204ac3790129 0x3f40b483e7027e 0xc5c143828f071a) (w 0x39a07ec00b00f6 0x3f41bd838901da 0x3f601282b70c26 0x3f418784530115)) (q (w 0x10840fe8025012a 0x1a40908115078a 0xa82034c1f7056e 0x256090822b0422) (w 0x84c005807b08e9 0x18e41e282970942 0x2541a5834d0196 0x1a615b80690422))))) (q (q (q (q (w 0x2560fd867d0015 0x32e1bc83ff0049 0xe3207ec09b09e5 0x456078838904ce) (w 0x117c319413587b6 0x9409a80e6827f 0x39e0fb834d0696 0x15c405983ef04dd)) (q (w 0x2a0cdc2b70622 0x5720e8c5d50a4e 0xc3c2b8819b07de 0xf14210419b856e) (w 0xadc18782110336 0x4d2109c0e700d2 0x68a115c20304e6 0x2cc018822b0376))) (q (q (w 0xadc29983170c7a 0xc6073842100d2 0x3cc012828f0719 0x8ae210822b03fe) (w 0xc2131c0210521 0x39c13180690456 0x8fc1c64031856e 0x1084101827302b2)) (q (w 0xa4e0da848884cf 0x9ba13bc277027e 0x1084139826706f2 0x1a4018827684cf) (w 0xf1410981f705d2 0x66c213841c8063 0xc4190830f0422 0xc60738069056e)))) (q (q (q (w 0x189c32080930511 0xddc03482b701ce 0x7d2018c031079e 0x4bc1f3406980ee) (w 0x47431881cc80ef 0xe5a073c183004a 0xc40fb866d0062 0x4bc09c836e8063)) (q (w 0x135c18b828707ce 0x13f2051c07b0146 0x1dc1d6412f8726 0x99429f817a80ef) (w 0x16cc326413987aa 0xc3c188826100da 0xadc2fc406d8892 0x60e17a82d282f7))) (q (q (w 0x5ec018419b807a 0x8462f7803082f7 0x86a109c3ef0ad5 0x15ac005421b8472) (w 0x9de1aa850e84c3 0x66e01882b70335 0x7d2143c2150959 0x862144c28f042a)) (q (w 0x9842da421985ea 0xeaa130c377079e 0x65427542978776 0x65628984af08ca) (w 0x2a150c00d0501 0x86e10d855b01ee 0x7dc154c6570a3d 0x9440068506855f))))))))) (q (q (q (q (q (q (q (q (w 0xc3410d82ae85b3 0x5ec1f78031056e 0xabc2ee825a855f 0x7ec0bd83f30082) (w 0xabe01882b70306 0xfbc2ad80f702e9 0x192c14382d881ef 0xc415b82f505a6)) (q (w 0x5ec07b82af0a3e 0x86a07bc1f70062 0x70c02e417b8baa 0x34077421b863e) (w 0x5ec32b42878376 0x3dc18381f70a3e 0xd2c01282b70062 0x92c01440f7869a))) (q (q (w 0x3d407483e70386 0x7942f284bd02ca 0x39c039811d02e6 0xd341a581f703f6) (w 0xa601882f5079a 0x174297800d0385 0x39e17a84a300e7 0x141c074c5c909b9)) (q (w 0x2340738287023b 0x136425482070426 0x12540fb82f50052 0xc4113800b079a) (w 0x69a014c0f7090a 0x2360ff80f502fe 0x3d60ff80f502bd 0x44c07a85e501cd)))) (q (q (q (w 0xca430982cb02ca 0x7dc1e6800b0052 0x16d401880f7044e 0x12e424c82768053) (w 0x73c06f826a81cf 0x1ec182818503f6 0x66c01440f5800e 0xc415b821881ef)) (q (w 0x1a3c26e41138052 0x4fc283846709e2 0x5ee2568251001a 0x1804274839d099d) (w 0x38409f84670c6e 0x1340bd855b0bfa 0x1c04a81f70062 0x141a5834d004a))) (q (q (w 0xd402182c507de 0xa407b8309059a 0x3de08983f3056e 0x472089c2110051) (w 0xc7c12381c30392 0xb1c0bdc52f00ba 0xf342f2811307de 0x125415b864b03ee)) (q (w 0x121403880f5005a 0xa4012803101ee 0x412016c34b069a 0x3c400683e7027a) (w 0x12c4073813f053a 0x412073c1650802 0xf9a07ac0f1001a 0x3d41c6813d048a))))) (q (q (q (q (w 0x39a089c16501e2 0x44c28f81b50982 0xe04017817a81cf 0xcbc0fb82b701ce) (w 0xb0c18c8031079a 0x184c07b82c90596 0xd340128007012a 0x179401480050696)) (q (w 0x60a014c02d0652 0xc4421081fb0056 0xf3400f8031056e 0x7ec210402d8052) (w 0x174a017c029079a 0x128408e809585ea 0x9ac194807d0512 0xa415b802f03ae))) (q (q (w 0x8c0168327003e 0x1f60fb8031079a 0x39e06282f50435 0x1c25f81f50056) (w 0xca4017821f00fa 0x8c00f83cd005a 0x7dc0148031056e 0xbe14f84c4805b)) (q (w 0x934006823b0239 0x9403ec29f04aa 0x7f421040f785ea 0x7dc01680f68227) (w 0xf7c12640f78062 0x44c18b841d0512 0xbd407b807903fa 0x3de0148031056e)))) (q (q (q (w 0x10841ef83c50321 0xbc01580b3083a 0xc3c18882f505a6 0x3dc0148031056e) (w 0x4fe1018420805f 0xc5a0bdc0290841 0x2ce059817f8512 0x98c08e809502f6)) (q (w 0xa40fb82b7027e 0x4fe01880f7005a 0x61c05682cd0a5d 0x9541ef841d01b2) (w 0x4740128095001a 0xadc09f83c50796 0x3dc016802903ee 0xbe01882f5005e))) (q (q (w 0xf141ef82a10239 0x941008421083a 0xa40fb802f00fa 0xb601882f5005a) (w 0x472017c0f30c2d 0xa7c17a8253001a 0x114c241828f0116 0xb40fb82b7061e)) (q (w 0x28a03ec0290062 0x18a402881850742 0x44c0738623056e 0x1f419486130596) (w 0x8a40fb80290c46 0x19da028c031005a 0x14432983cd0796 0x1460168029056e)))))) (q (q (q (q (q (w 0xfbc006860f0239 0x7dc17a82a304a6 0x84147805109b2 0xc3c241829f0046) (w 0xc401482b7005a 0x18ec00b80e680fb 0x6743064017856e 0x47418586170466)) (q (w 0x92c00684d30536 0x7fc0308025048e 0x108431f80c5002e 0x89c01481f7056e) (w 0xca402884d90062 0x5e016807d0586 0x2ac08e800d0a5d 0xf341e583170a66))) (q (q (w 0x136400b83c50ca6 0xa40fb82b700a2 0x16d200bc031005a 0x198a014c0170026) (w 0xfbc02085b3022e 0xadc17a82d105a6 0x1c401f402d8062 0x16d40168016807f)) (q (w 0xc1c1e185b4805b 0xb600b802d0c26 0x17bc30386890015 0xb4113834d002e) (w 0x52c1d540518062 0x16cc32e406187c2 0x47c334850680fb 0xd2c1df82610016)))) (q (q (q (w 0x22e0188227069a 0x3840ca84c10abd 0xe9c08581b502be 0x10c0298055009a) (w 0xfc15c80dd062a 0xadc045800500e2 0xb1c20a802903c2 0xefc030802d059e)) (q (w 0x1441f7807d002a 0xa600b803104fa 0x92c24f81050a0d 0xf9c1d5829701ba) (w 0xd341a580290ca2 0x541df8061005a 0x9f402883ef00fa 0x7dc28f80170062))) (q (q (w 0x6c0b283e48053 0x894154402d8b66 0xa401686070836 0x7dc00b827d077e) (w 0xc1c1e140298062 0x5c2da80290c26 0x189c1bb826e8053 0x195c016c01f0046)) (q (w 0x147a01fc029002e 0x9201fc03f03ee 0xefc036803f0a5a 0x13615b80170052) (w 0xefc09c86310841 0x14e1bb860e80a3 0x9414f826500ed 0xefc30983290b66))))) (q (q (q (q (w 0x5c018803f009a 0xbd401e807280ab 0x1084056820103be 0xc402880550016) (w 0x175c01f802903ee 0xefc19485b30232 0x5e0268613002e 0x5c1a184270bfd)) (q (w 0xfbc1c440178062 0xe32014c2dd01e2 0xfb4117846d0ab2 0xc60f481ab089e) (w 0xfe1a581350ce5 0x1ec0c2819904b5 0xf92026c007002e 0x3740af813d082a))) (q (q (w 0x3c407a83cd0262 0x13c2028c56d02ce 0xa4c274405589a2 0xdb415580310922) (w 0xf34289805509b6 0x193a018c4d50a46 0xc407d81ff0302 0x5d4003804d00a2)) (q (w 0xcbc00b803f0ada 0x113423940318696 0xc432b403f895e 0x9242b240318a3e) (w 0x894201838d04ea 0x16042118159029e 0x5c1e680310006 0x5c28440318696)))) (q (q (q (w 0xe2407d81b8809b 0x13401f84010362 0xddc2fe83d7065e 0x147c018858d045e) (w 0x196201fc0170a46 0xc4009803f0cae 0xd2c1374013802e 0x5c0018377069a)) (q (w 0x16d401880130b02 0x12bc33784328027 0x99c2db81b68063 0xc428f84010352) (w 0x7fc0ac814f005a 0x4c225812107b6 0x195c00b8523003e 0x4c29c402d8a3e))) (q (q (w 0x5c016800307b6 0xdec0768064805b 0x1460b78088807f 0x8ec14f80d3049d) (w 0xfc27f8635001a 0x4c00b84550736 0x4c21081fd004a 0x6da02ac02d078a)) (q (w 0xfd431a838901da 0x80c01884010522 0x15413983c50842 0x5c291802d0026) (w 0x7f40e740318cae 0x9403c821700f2 0x4c311817d0796 0x1560188017005a))))))) (q (q (q (q (q (q (w 0xbc12b80d509bd 0x88c11084ff0222 0x10ec2e58577010e 0x12bc25d81790a8a) (w 0x100404484b1096e 0x186279850f0556 0xbc01f822b011d 0xc6422a84210402)) (q (w 0x79c28e866f00c2 0x10841008025036a 0x148c0168013078a 0x13402a8031002e) (w 0x142017c51f0cae 0xefc2104031835a 0x146009802f009b 0x1440fe802d0049))) (q (q (w 0xfdc03d812280a3 0x18d4049831707de 0x1441ea82650a7e 0xe22028c02f0026) (w 0x11942cd4055824a 0x144c0da8401095e 0xf3c1bb838901c2 0x5c028802f0a46)) (q (w 0x1a3402640618cae 0x4c016802f00c2 0x14f42498054805b 0xf5432b826506ee) (w 0x147c028802f005a 0xbe23880fc805b 0x8fa026c4230059 0x16240014051842a)))) (q (q (q (w 0x5c0168013009a 0x1062016c4270027 0x4c1a1802d079a 0x4c1a18588809b) (w 0x186016865700ab 0x152032c1f90839 0x158c0974055805a 0x145400983430182)) (q (w 0x134012802d00aa 0xb601682b100c2 0x5c1a182590005 0xd92009c013005a) (w 0xd4200bc28d0532 0x8da016c34f0026 0x174416d80490002 0x621a847f0556))) (q (q (w 0x1261f983ef03a5 0x142c287831b0a11 0x7b40a884c8809b 0x3e42b24055892e) (w 0x1b6155850280c3 0x138a038c22309fd 0xcc2039c4ed038a 0x83c2f54077866e)) (q (w 0x3b4087407986f2 0xfd415d82bd0016 0x1f630c802480f7 0x21e29083330a15) (w 0x226153801902d5 0x1032045c4c90825 0x224312401d803a 0x264195408984ea))))) (q (q (q (q (w 0xbdc1fe82dc811f 0x104061805a8127 0x26617c855c812b 0x28e156857b0a69) (w 0x16c2055c1710a95 0x1042056c025068e 0x1652062c40d0292 0xddc28840d5854a)) (q (w 0x39e19d850a81b3 0x3c61e483c70049 0x36207bc0f301b1 0x118c2c640f981c2) (w 0x118c1d1838681fb 0x932085c37704e2 0xad2087c239044e 0x14940d1411186ea))) (q (q (w 0x45e24084968227 0xeac1d7827104d1 0x47e0dd81a48233 0x48614a80b90049) (w 0x48e1a383490049 0x144c230845d03e1 0x4c601a800a825f 0x1462051c31b0145)) (q (w 0x2ae27a84e10156 0x74a051c2ef0145 0x13ca09ac3f907ea 0x4b63378509025a) (w 0x4e60de8049080d 0xaf4003802100d1 0x15bc09b80dc80d3 0x167c05940dd820e)))) (q (q (q (w 0x4d4027811f0226 0x2ce0e0801301e6 0xee4083c3b10259 0x742089c0130076) (w 0x8403485d50626 0x131c2a8402180f6 0x1484039850f005e 0x148431684a6805f)) (q (w 0x11a403b816c80f7 0x8bc284807b0992 0x1cc1c4838701c2 0x1de009852103b6) (w 0x8603b83ef0041 0x19bc279864302ed 0x1484010832f09d6 0x4c00181130076))) (q (q (w 0xd7c02e40218762 0x77418785330056 0xd0420383ef02ba 0x18d40e082fd0c8e) (w 0x18c017402b807e 0x139202ec01303ba 0x10c2348443032e 0x25c03d80350992)) (q (w 0x9741c6832d01c2 0x18c18b831102fe 0x1741b483f7005e 0x44c06980cb0016) (w 0x144c01f863500e6 0xc01080250056 0x110a015c0130076 0x148425384c90c86)))))) (q (q (q (q (q (w 0xac19780bd06d2 0x4c01d80250a26 0x452010c0210006 0xfdc2d1402b8046) (w 0x840598553040a 0x4c01d81130056 0x2ba010c1c10006 0x8e40058069068a)) (q (w 0x183c1c4838701da 0x7042dc83ef0026 0x4c01d81068057 0xee4014802a805f) (w 0xc01082ff005e 0x372014c0930043 0xb9c19e402b837a 0x804056402f8556))) (q (q (w 0x53429040358b1e 0x16002807e8077 0x2a003c00700fd 0xf400540338066) (w 0xfe03a800a807b 0x15e2005c06f0015 0xfc08d405d879e 0x14e1e7805280c7)) (q (w 0x422004c00900f1 0x51422240698816 0x10c16f406f850a 0x1de024858280eb) (w 0x1e632f80b1000d 0x1e603c80b10009 0x8c203dc123083d 0xcfc054407f809a)))) (q (q (q (w 0x2a6079838c812f 0x109c2cc81230831 0x2be1b98130815b 0x11ea050c1ef0141) (w 0x109420d40b18066 0x32e11284188167 0x2ce0598425035e 0x13ca065c0cb0835)) (q (w 0xe40d740d382e2 0x372059c0b301bb 0x11a059c0b3078a 0xff413640478246) (w 0x4bc04540dd8852 0x9ec120407380e6 0xee4039408b8032 0x7c24786250156))) (q (q (w 0x1b6197806d06a6 0x6fc0598003011e 0x111c1b2829501ba 0xd9c045843107e6) (w 0xbe4204825500b2 0x902039c429054a 0xd141958015076e 0x1843128025077a)) (q (w 0x10c41f7808b00e6 0x1641b38365052a 0x1024152844704aa 0x18606e82f90852) (w 0x1b401180170c49 0x264047805906ca 0x159c004820f0006 0x6fc15280b307e6))))) (q (q (q (q (w 0x37417c84290812 0x5e214826d00c2 0x177c02c85e10131 0xbe42148409002e) (w 0x90200bc06101ba 0x18400b801904f2 0x73200bc429054a 0x64c23940598c8a)) (q (w 0x1674171821d06aa 0x122c24c82ff00c3 0x1b626484cb090e 0x2b42cc83cb008d) (w 0x32c12f4047884e 0x1ce1e781c10846 0x1484034c64300d1 0x12403983b107fa))) (q (q (w 0x10f2039c58d045e 0xbc20880c5031e 0x113427b80450a86 0x15940a78548808b) (w 0x13742f184e88117 0xd403d408f89e2 0x145201ac3bf0b1e 0xe6c27f408f811e)) (q (w 0x5e1d880168133 0x1042030c49900c1 0xec290850f086e 0x63416e80d68157) (w 0x132416b8461006e 0x13ac20881ab05ee 0xde290862d0076 0x2b629a857d0be1)))) (q (q (q (w 0xa2c31240d781c6 0x22621185390112 0x12e060804b00b5 0x16e011801f0059) (w 0x186243848b00c1 0x3761e280cb0cb5 0x3861f783f505a9 0x12bc088846501c9)) (q (w 0x24403c40e38962 0x7c0fe810c81cb 0x96402d8088820f 0x145a044c0b3078a) (w 0x137c27f80890732 0xf1406585908113 0x13fc18080890846 0x2ce21180dd0113))) (q (q (w 0x2cc01c865b0111 0x145c07c866e8073 0x22606b8303015a 0x10c052803d015d) (w 0x8f401b80550012 0x22428582b70c5a 0x137c01d816f0a1e 0x6a421480bf09e6)) (q (w 0x148427583fd0806 0x2626182f70072 0x137c00483950a2d 0x143a004c09308de) (w 0xa428584290146 0x7042df840700e6 0x13fc216823509be 0x13ac004850900e2)))))))) (q (q (q (q (q (q (w 0xafa01bc0390a42 0x1424014866f009a 0x8bc03440298012 0x13ac0b780290b1a) (w 0x2432180390a42 0x24170850900e2 0x1fa014c03705fa 0x18b401485170006)) (q (w 0x24284803905fa 0x13fc338803709fe 0xc07b80208053 0xa427f80090ce2) (w 0x13403b80668043 0x5c42e782bf091a 0x142c156802900e2 0x39c11a84df0cde))) (q (q (w 0xb9401c85210042 0xde27f80090a12 0x68c31580570055 0x10b40248139026a) (w 0xdc279817d037a 0xae27f86710052 0x143c02680870461 0x2428480390762)) (q (w 0x3dc28b802109fe 0x8601580290ce6 0x45a014c03f039d 0x132a015c4eb0cde) (w 0x7201bc4c900c2 0x13242bb82c10442 0x76246848b0a8a 0x84004806d0a11)))) (q (q (q (w 0x6840be8648807f 0x79c01c8521037a 0x6cc2a880430076 0xab4290801d007e) (w 0x143c043804d0a16 0x14241ab80030072 0xe28b86150012 0xe00180170041)) (q (w 0x25c24b82830001 0x7401b85fb018a 0x142c026824305c6 0x142404084f302c2) (w 0x143c00480030706 0x8417f80390a42 0x260048642803b 0xaa01bc0390c59))) (q (q (w 0x7404e813900e6 0x148417f8009006e 0x5c01c80030042 0x114429440038042) (w 0x13c02f400980d6 0x57402840178182 0x9401e804a803b 0x3408280f501da)) (q (w 0x50c04f845a8043 0x4ac1058103010a 0x62c0e3809b041a 0x1184238843b0856) (w 0x6d426484c7099a 0x22015c1d902e2 0x51c05380270106 0x11c40c581c70136))))) (q (q (q (q (w 0x5c423c847708c2 0x3940e6400983b2 0xde07281d4804f 0x188a01cc17d00b2) (w 0x2d4083403f878a 0x1604880048093 0x114422081290395 0x1360f585e70412)) (q (w 0x16b2028c37f0c09 0x142a01bc0c9006e 0xc27c40578026 0xa6052802880b3) (w 0x160e6800503a9 0x1004257844d0b8d 0x17e009850b05d6 0x1e2030c0b70009))) (q (q (w 0x19e0868127002a 0xfe0038049007d 0x16840be8013002a 0x24401f401583f2) (w 0xcc00a8127039a 0x7e400985a1021a 0x56001811d02fa 0x9414583c107cd)) (q (w 0xde41c280630c46 0x541fd80cd01fe 0x560be81f9034e 0x7e419c81730399) (w 0xce00a83b702fa 0x2d431183dd00c9 0xcc064800503aa 0x7e40d38013002a)))) (q (q (q (w 0x6ec0d0400582fa 0x1400ac17d03f2 0x4340338026800b 0x7e40dd8602804f) (w 0xfe001851e8067 0x13c068861b0a0d 0x33c1fd8033018e 0x14013803700c2)) (q (w 0xfc0be801303f2 0x188c023805a800b 0x7e401c81570067 0x8e00280130046) (w 0x7540588091000d 0x2340a980fb039a 0x1400f8023034e 0x160fc817d0026))) (q (q (w 0x7e40d3815b0065 0x5407f400782fa 0x1c0be81f9034e 0x1c075811c800f) (w 0xc0be81f9034e 0x4cc05e8024800f 0x168407d83c50c46 0x7e40be81a7000e)) (q (w 0xe3a003c00507de 0x16c0168027006e 0x4c1e286230172 0x5602381f902fa) (w 0x11c1e6805b0c45 0x17c0dd80e8803f 0x11c0218623065e 0xdc30581a9002a)))))) (q (q (q (q (q (w 0x141f7801f004e 0x5f400981f9000e 0xf2c30e40058006 0x16003801f000a) (w 0x1502003c4270069 0xa0200ac3bf084e 0xdac047800d05f6 0x50415283910566)) (q (w 0x142c1c180150c62 0x5600180070026 0x16f40c482150231 0x2ec091854f02aa) (w 0x145c00983770b16 0xefc21380070c76 0x195a00ac047002a 0x7e21380150a92))) (q (q (w 0xdac0a080d5011d 0x1ec009850b0566 0x5402385490a2e 0xc1df8007084e) (w 0x158404c4007803e 0x12ca00ac3bf007e 0xacc16d84570c6e 0x115200fc00305d6)) (q (w 0x1084197801f01ee 0xe1c11780150c62 0x1c1df80130a16 0x195c01f4015807e) (w 0x38a00ac015003f 0x1004275851702de 0x7e4318863704fe 0xe9400581d503ce)))) (q (q (q (w 0xfdc1bf837d06ee 0x4c28582eb002a 0xc01f85b3000e 0x364092853c800f) (w 0xed4003801f0216 0x6407e40078026 0xeac00980d9024a 0x1c02e83bf06ee)) (q (w 0x5600e83868017 0x18c423180df0051 0x15841c380530472 0x14402e83770026) (w 0x1c00585f3077e 0xefc1bb805d002a 0xc28f8657000e 0x34077807c8007))) (q (q (w 0x3417d801701e6 0x2e175803e800f 0x142a009c2f30129 0xc9428540158642) (w 0x3c200bc0c306c6 0x36c1f3803d0096 0x43c0b48021027a 0x16ec11d800d054a)) (q (w 0x13ac00284f28033 0x7e079819e803b 0xaac2a181f30089 0x8e17882548043) (w 0x13ac003c1bb000d 0x19bc02c80990062 0x78c2d2822c804b 0x342dd82550472))))) (q (q (q (q (w 0xddc17d82a500b2 0x142404c8025077a 0x4ec2b48360804b 0x22c1f483e30246) (w 0xf1400182fb054a 0x9401f4027884e 0x2012c03f0cae 0x314010802f012e)) (q (w 0x11342a1862d0c86 0x143c2908401095e 0x195c1c180250486 0x34c00284ea8003) (w 0xab4337849102de 0x12c400080570006 0x142401283d10802 0x601f8099036a))) (q (q (w 0x10409080e10bf9 0x8a400d80170026 0x3400c85bb04aa 0x1617882a5002a) (w 0x1d200ac2a50045 0x3cc05481a7045e 0x79c324803b02fa 0xcec2fd83a90772)) (q (w 0x12bc22685430566 0x10c009801a802f 0x13ac00a80550452 0xcec003800d0032) (w 0xe6c27f800b05c2 0x16400080170802 0xdc402640078a42 0x58c00780110256)))) (q (q (w 0x8340a2806f08b2 0x153400486850142 0x76401585870956 0x26279864902e2) (w 0x16400080050131 0x79c00f4001800e 0x12bc0be85430aa2 0x143c31685af0156)) (q (w 0x40400380090002 0x13fa000c52100b2 0x72002c39b004e 0x12bc24885c502de) (w 0x2c15984010962 0x15c001866f000a 0x6d401f86570002 0x7e))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2266840 : (runProg 5 (evenMask 217) (s2266840,get4 s2266840 0) p2266840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h50 h52 h58 h59 h61 h62 h64 h76 h90 h107 h114 h120 h123 h125 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u26 := (R (R (R Z4061 u62 62) u90 90) u126 126)
  have good : Claims4 f s2266840 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1579,(R (R (R Z3075 u58 58) u59 59) u64 64),(R u1 Z16 1)⟩,⟨(R u6 Z635 6),(R u7 Z1974 7),Z3665,(R u6 Z635 6)⟩,⟨Z951,Z2276,Z4112,Z951⟩,⟨(R u121 Z1258 121),(R Z2537 u114 114),(R u121 Z1258 121),(R u121 Z1258 121)⟩⟩,⟨⟨(R u71 Z312 71),(R u50 Z1701 50),(R (R Z3263 u123 123) u125 125),(R u71 Z312 71)⟩,⟨(R u7 Z694 7),(R u120 Z2045 120),Z3830,(R u7 Z694 7)⟩,⟨Z1045,Z2356,(R (R Z4167 u62 62) u126 126),Z1045⟩,⟨(R Z1371 u123 123),(R Z2721 u61 61),(R Z1371 u123 123),(R Z1371 u123 123)⟩⟩,⟨⟨(R u76 Z460 76),(R (R Z1798 u67 67) u107 107),Z3373,(R u76 Z460 76)⟩,⟨(R u76 Z772 76),(R Z2140 u58 58),Z3875,(R u76 Z772 76)⟩,⟨Z1110,Z2410,Z1110,Z1110⟩,⟨(R u76 Z1421 76),(R u120 Z2835 120),(R u76 Z1421 76),(R u76 Z1421 76)⟩⟩,⟨⟨(R u76 Z579 76),Z1886,Z3566,(R u76 Z579 76)⟩,⟨Z898,Z2223,Z4047,Z898⟩,⟨(R u32 Z1174 32),Z2482,(R u32 Z1174 32),(R u32 Z1174 32)⟩,⟨(R (R (R Z1529 u90 90) u96 96) u126 126),(R u120 Z2900 120),(R (R (R Z1529 u90 90) u96 96) u126 126),(R (R (R Z1529 u90 90) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u32 Z1601 32),(R (R Z3103 u116 116) u123 123),(R u65 Z33 65)⟩,⟨(R u6 Z650 6),(R u71 Z1991 71),Z3713,(R u6 Z650 6)⟩,⟨(R Z1002 u116 116),Z2306,(R (R Z4121 u62 62) u126 126),(R Z1002 u116 116)⟩,⟨(R (R u26 Z1291 26) u58 58),(R (R Z2642 u116 116) u123 123),(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩⟩,⟨⟨(R u65 Z396 65),Z1730,(R u120 Z3307 120),(R u65 Z396 65)⟩,⟨(R u7 Z703 7),Z2064,Z3840,(R u7 Z703 7)⟩,⟨(R u6 Z1060 6),Z2362,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1375,(R Z2747 u125 125),Z1375,Z1375⟩⟩,⟨⟨(R (R Z495 u3 3) u12 12),Z1830,Z3385,(R (R Z495 u3 3) u12 12)⟩,⟨(R u65 Z830 65),Z2160,Z3883,(R u65 Z830 65)⟩,⟨(R u7 Z1130 7),Z2418,(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨(R Z1451 u61 61),(R u120 Z2839 120),(R Z1451 u61 61),(R Z1451 u61 61)⟩⟩,⟨⟨(R Z601 u5 5),(R Z1900 u69 69),Z3575,(R Z601 u5 5)⟩,⟨Z925,(R u43 Z2228 43),Z4074,Z925⟩,⟨(R u120 Z1202 120),Z2488,(R u120 Z1202 120),(R u120 Z1202 120)⟩,⟨(R u32 Z1535 32),(R u120 (R Z2910 u116 116) 120),(R u32 Z1535 32),(R u32 Z1535 32)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u65 Z1673 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z263 6)⟩,⟨(R u70 Z667 70),(R u71 Z1999 71),Z3722,(R u70 Z667 70)⟩,⟨Z1022,(R Z2325 u125 125),Z4146,Z1022⟩,⟨(R Z1344 u59 59),(R u52 (R u50 Z2649 50) 52),(R Z1344 u59 59),(R Z1344 u59 59)⟩⟩,⟨⟨(R u65 Z411 65),(R u43 Z1754 43),Z3320,(R u65 Z411 65)⟩,⟨(R u71 Z723 71),(R u57 Z2074 57),Z3859,(R u71 Z723 71)⟩,⟨(R u70 Z1089 70),(R u43 Z2383 43),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R u32 Z1382 32),(R u50 Z2760 50),(R u32 Z1382 32),(R u32 Z1382 32)⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R Z1849 u116 116),Z3443,(R (R Z526 u67 67) u107 107)⟩,⟨Z840,Z2164,Z4034,Z840⟩,⟨(R u71 Z1146 71),(R Z2433 u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨(R Z1478 u125 125),Z2844,(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨Z613,(R u70 Z1941 70),Z3591,Z613⟩,⟨Z931,Z2260,Z4087,Z931⟩,⟨(R u57 (R u26 Z1223 26) 57),(R u57 (R u50 Z2497 50) 57),(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,⟨Z1547,(R u121 Z2933 121),Z1547,Z1547⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u65 Z1685 65),(R (R Z3258 u123 123) u125 125),(R u70 Z279 70)⟩,⟨(R u70 Z679 70),(R u71 Z2004 71),Z3762,(R u70 Z679 70)⟩,⟨Z1037,Z2329,Z4157,Z1037⟩,⟨Z1353,(R u52 Z2657 52),Z1353,Z1353⟩⟩,⟨⟨(R u26 Z431 26),Z1775,Z3337,(R u26 Z431 26)⟩,⟨(R u71 Z730 71),(R u121 Z2100 121),Z3863,(R u71 Z730 71)⟩,⟨(R u70 Z1097 70),Z2392,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨(R u32 Z1393 32),Z2806,(R u32 Z1393 32),(R u32 Z1393 32)⟩⟩,⟨⟨(R u76 Z570 76),Z1869,Z3545,(R u76 Z570 76)⟩,⟨(R u50 (R u26 Z863 26) 50),Z2168,Z4042,(R u50 (R u26 Z863 26) 50)⟩,⟨(R u71 Z1153 71),Z2466,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R u32 (R u26 Z1482 26) 32),Z2849,(R u32 (R u26 Z1482 26) 32),(R u32 (R u26 Z1482 26) 32)⟩⟩,⟨⟨Z622,(R u70 Z1950 70),Z3616,Z622⟩,⟨Z939,Z2266,Z4105,Z939⟩,⟨(R u57 Z1234 57),(R u121 Z2528 121),(R u57 Z1234 57),(R u57 Z1234 57)⟩,⟨Z1573,(R u121 Z2944 121),Z1573,Z1573⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1581 u96 96),(R (R Z3099 u116 116) u123 123),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z638 6),(R u7 Z1977 7),Z3707,(R u6 Z638 6)⟩,⟨(R u52 Z964 52),(R Z2297 u61 61),Z4114,(R u52 Z964 52)⟩,⟨(R u121 Z1260 121),Z2594,(R u121 Z1260 121),(R u121 Z1260 121)⟩⟩,⟨⟨(R u71 Z313 71),(R u50 Z1707 50),(R u120 Z3295 120),(R u71 Z313 71)⟩,⟨(R u7 Z695 7),(R u120 Z2049 120),Z3833,(R u7 Z695 7)⟩,⟨Z1048,Z2357,Z1048,Z1048⟩,⟨(R Z1372 u123 123),Z2729,(R Z1372 u123 123),(R Z1372 u123 123)⟩⟩,⟨⟨Z474,Z1799,Z3375,Z474⟩,⟨(R u76 Z778 76),Z2154,Z3880,(R u76 Z778 76)⟩,⟨(R u7 Z1113 7),Z2411,(R u7 Z1113 7),(R u7 Z1113 7)⟩,⟨(R (R Z1423 u90 90) u96 96),(R u120 Z2836 120),(R (R Z1423 u90 90) u96 96),(R (R Z1423 u90 90) u96 96)⟩⟩,⟨⟨Z580,Z1889,Z3570,Z580⟩,⟨Z907,(R u43 Z2224 43),Z4063,Z907⟩,⟨(R (R Z1186 u8 8) u56 56),Z2483,(R (R Z1186 u8 8) u56 56),(R (R Z1186 u8 8) u56 56)⟩,⟨(R (R (R Z1530 u90 90) u96 96) u126 126),(R u120 (R Z2906 u116 116) 120),(R (R (R Z1530 u90 90) u96 96) u126 126),(R (R (R Z1530 u90 90) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R u32 Z1609 32) u64 64),Z3211,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u6 Z653 6),(R u71 Z1993 71),Z3716,(R u6 Z653 6)⟩,⟨(R Z1003 u116 116),Z2311,(R (R Z4138 u62 62) u126 126),(R Z1003 u116 116)⟩,⟨(R (R u26 Z1292 26) u58 58),(R (R Z2644 u116 116) u123 123),(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩⟩,⟨⟨(R u65 Z399 65),(R (R Z1742 u66 66) u114 114),Z3317,(R u65 Z399 65)⟩,⟨(R u71 Z714 71),(R u57 (R u43 Z2067 43) 57),Z3841,(R u71 Z714 71)⟩,⟨(R u6 Z1069 6),(R Z2380 u126 126),(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨(R u32 (R u26 Z1376 26) 32),(R Z2748 u125 125),(R u32 (R u26 Z1376 26) 32),(R u32 (R u26 Z1376 26) 32)⟩⟩,⟨⟨(R u76 Z501 76),Z1838,Z3386,(R u76 Z501 76)⟩,⟨(R u65 Z832 65),Z2161,Z3885,(R u65 Z832 65)⟩,⟨(R u71 Z1139 71),Z2422,(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨(R Z1452 u61 61),(R u120 Z2840 120),(R Z1452 u61 61),(R Z1452 u61 61)⟩⟩,⟨⟨(R Z602 u5 5),(R Z1901 u69 69),Z3578,(R Z602 u5 5)⟩,⟨Z926,(R u43 Z2229 43),(R (R Z4075 u62 62) u126 126),Z926⟩,⟨(R (R Z1210 u72 72) u96 96),(R u57 (R u50 Z2490 50) 57),(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,⟨(R u32 Z1538 32),(R u120 (R Z2911 u116 116) 120),(R u32 Z1538 32),(R u32 Z1538 32)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u65 Z1676 65),(R (R Z3237 u59 59) u61 61),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z668 70),(R u71 Z2000 71),Z3735,(R u70 Z668 70)⟩,⟨Z1031,(R Z2326 u125 125),Z4153,Z1031⟩,⟨(R Z1345 u59 59),(R u52 (R u50 Z2650 50) 52),(R Z1345 u59 59),(R Z1345 u59 59)⟩⟩,⟨⟨(R u65 Z412 65),(R u43 Z1760 43),Z3321,(R u65 Z412 65)⟩,⟨(R u71 Z726 71),(R u57 (R u43 Z2076 43) 57),Z3860,(R u71 Z726 71)⟩,⟨(R u70 Z1091 70),Z2385,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨(R u32 (R u26 Z1386 26) 32),(R u120 Z2782 120),(R u32 (R u26 Z1386 26) 32),(R u32 (R u26 Z1386 26) 32)⟩⟩,⟨⟨(R u76 Z558 76),(R Z1850 u116 116),Z3446,(R u76 Z558 76)⟩,⟨(R u50 (R u26 Z854 26) 50),Z2165,Z4036,(R u50 (R u26 Z854 26) 50)⟩,⟨(R u71 Z1148 71),(R Z2434 u107 107),(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨(R Z1479 u125 125),Z2845,(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩,⟨⟨Z616,(R u70 Z1946 70),Z3593,Z616⟩,⟨Z933,(R u76 Z2262 76),(R (R Z4088 u62 62) u126 126),Z933⟩,⟨(R u57 (R u26 Z1225 26) 57),(R u57 Z2499 57),(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,⟨Z1553,(R u121 Z2934 121),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1687,(R (R Z3259 u123 123) u125 125),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z682,Z2005,Z3763,Z682⟩,⟨Z1039,Z2330,Z4159,Z1039⟩,⟨Z1354,(R u52 (R u50 Z2661 50) 52),Z1354,Z1354⟩⟩,⟨⟨(R u26 Z440 26),Z1778,Z3339,(R u26 Z440 26)⟩,⟨(R u71 Z732 71),(R u121 Z2107 121),Z3864,(R u71 Z732 71)⟩,⟨(R u70 Z1099 70),(R u43 Z2394 43),(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨(R u76 Z1409 76),Z2817,(R u76 Z1409 76),(R u76 Z1409 76)⟩⟩,⟨⟨(R u76 Z575 76),(R Z1874 u5 5),Z3548,(R u76 Z575 76)⟩,⟨Z872,(R (R u43 Z2191 43) u59 59),Z4043,Z872⟩,⟨(R u71 Z1155 71),Z2469,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R u32 Z1483 32),Z2850,(R u32 Z1483 32),(R u32 Z1483 32)⟩⟩,⟨⟨Z625,(R u70 Z1951 70),Z3619,Z625⟩,⟨Z942,(R u76 Z2267 76),Z4107,Z942⟩,⟨(R u57 Z1235 57),(R u121 Z2529 121),(R u57 Z1235 57),(R u57 Z1235 57)⟩,⟨Z1575,(R (R (R u121 Z2945 121) u123 123) u125 125),Z1575,Z1575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1584 u96 96),(R (R Z3100 u116 116) u123 123),(R u65 Z31 65)⟩,⟨(R u6 Z644 6),(R u7 Z1978 7),Z3708,(R u6 Z644 6)⟩,⟨(R Z1000 u116 116),(R Z2299 u61 61),Z4115,(R Z1000 u116 116)⟩,⟨(R u121 Z1261 121),Z2633,(R u121 Z1261 121),(R u121 Z1261 121)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u50 Z1710 50),Z3296,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z700 7),(R u120 Z2054 120),Z3835,(R u7 Z700 7)⟩,⟨(R Z1051 u69 69),Z2359,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R Z1373 u123 123),Z2733,(R Z1373 u123 123),(R Z1373 u123 123)⟩⟩,⟨⟨(R u43 Z490 43),Z1826,Z3382,(R u43 Z490 43)⟩,⟨(R (R Z789 u72 72) u96 96),Z2155,Z3881,(R (R Z789 u72 72) u96 96)⟩,⟨(R u7 Z1120 7),Z2412,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨Z1428,(R u120 Z2837 120),Z1428,Z1428⟩⟩,⟨⟨Z590,Z1892,Z3572,Z590⟩,⟨Z913,(R u43 Z2225 43),Z4066,Z913⟩,⟨(R u120 Z1193 120),Z2486,(R u120 Z1193 120),(R u120 Z1193 120)⟩,⟨(R (R (R Z1533 u90 90) u96 96) u126 126),(R u120 (R Z2907 u116 116) 120),(R (R (R Z1533 u90 90) u96 96) u126 126),(R (R (R Z1533 u90 90) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R u32 Z1610 32) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u76 Z187 76)⟩,⟨(R u70 Z661 70),(R u71 Z1994 71),Z3718,(R u70 Z661 70)⟩,⟨Z1004,Z2317,Z4144,Z1004⟩,⟨(R (R u26 Z1293 26) u58 58),(R (R Z2645 u116 116) u123 123),(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1744 u66 66) u114 114),Z3318,(R u65 Z405 65)⟩,⟨(R u71 Z720 71),(R u57 Z2070 57),Z3854,(R u71 Z720 71)⟩,⟨Z1079,(R Z2381 u126 126),Z1079,Z1079⟩,⟨(R u26 Z1379 26),(R Z2750 u125 125),(R u26 Z1379 26),(R u26 Z1379 26)⟩⟩,⟨⟨(R u76 Z503 76),(R Z1846 u116 116),Z3390,(R u76 Z503 76)⟩,⟨(R u65 Z834 65),Z2162,Z3886,(R u65 Z834 65)⟩,⟨(R u71 Z1142 71),Z2424,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨(R Z1476 u125 125),(R u120 Z2841 120),(R Z1476 u125 125),(R Z1476 u125 125)⟩⟩,⟨⟨Z610,(R u70 Z1938 70),Z3579,Z610⟩,⟨Z928,(R u43 Z2231 43),Z4076,Z928⟩,⟨Z1216,(R u57 (R u50 Z2493 50) 57),Z1216,Z1216⟩,⟨(R u32 Z1541 32),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u32 Z1541 32),(R u32 Z1541 32)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u65 Z1679 65),Z3247,(R u70 Z277 70)⟩,⟨(R u70 Z676 70),(R u71 Z2002 71),Z3737,(R u70 Z676 70)⟩,⟨Z1032,(R Z2327 u125 125),Z4155,Z1032⟩,⟨(R Z1346 u59 59),(R u52 (R u50 Z2651 50) 52),(R Z1346 u59 59),(R Z1346 u59 59)⟩⟩,⟨⟨Z417,(R u43 Z1763 43),Z3328,Z417⟩,⟨(R u71 Z727 71),(R u57 Z2081 57),Z3861,(R u71 Z727 71)⟩,⟨(R u70 Z1093 70),(R u43 Z2387 43),(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R u32 (R u26 Z1388 26) 32),(R u120 Z2783 120),(R u32 (R u26 Z1388 26) 32),(R u32 (R u26 Z1388 26) 32)⟩⟩,⟨⟨(R u76 Z559 76),(R Z1851 u116 116),Z3469,(R u76 Z559 76)⟩,⟨(R u50 Z858 50),Z2166,Z4037,(R u50 Z858 50)⟩,⟨(R u71 Z1150 71),(R Z2456 u64 64),(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨(R Z1480 u125 125),Z2846,(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩,⟨⟨Z618,(R u70 Z1947 70),Z3596,Z618⟩,⟨Z935,(R u76 Z2264 76),Z4089,Z935⟩,⟨(R u57 (R u26 Z1226 26) 57),(R u57 Z2502 57),(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,⟨Z1571,(R u121 Z2942 121),Z1571,Z1571⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1693,(R (R Z3260 u123 123) u125 125),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z686,Z2011,Z3803,Z686⟩,⟨Z1041,Z2340,(R (R Z4160 u62 62) u126 126),Z1041⟩,⟨Z1365,(R u52 (R u50 Z2662 50) 52),Z1365,Z1365⟩⟩,⟨⟨(R u76 Z451 76),Z1784,Z3341,(R u76 Z451 76)⟩,⟨(R u32 Z755 32),(R u121 Z2109 121),Z3866,(R u32 Z755 32)⟩,⟨(R u70 Z1102 70),(R u43 Z2399 43),(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1410,(R u120 Z2833 120),Z1410,Z1410⟩⟩,⟨⟨(R u76 Z576 76),Z1880,Z3563,(R u76 Z576 76)⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R (R u43 Z2193 43) u59 59),Z4045,(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u71 Z1156 71),Z2472,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R u32 (R u26 Z1492 26) 32),(R u120 Z2887 120),(R u32 (R u26 Z1492 26) 32),(R u32 (R u26 Z1492 26) 32)⟩⟩,⟨⟨(R Z627 u69 69),Z1952,Z3620,(R Z627 u69 69)⟩,⟨(R Z945 u67 67),(R u76 Z2268 76),Z4110,(R Z945 u67 67)⟩,⟨(R u121 Z1255 121),(R u121 Z2531 121),(R u121 Z1255 121),(R u121 Z1255 121)⟩,⟨Z1576,(R u121 Z2975 121),Z1576,Z1576⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1585 u96 96),(R (R Z3102 u116 116) u123 123),(R u65 Z32 65)⟩,⟨(R u6 Z648 6),(R u71 Z1988 71),Z3710,(R u6 Z648 6)⟩,⟨(R Z1001 u116 116),Z2304,Z4120,(R Z1001 u116 116)⟩,⟨(R Z1263 u90 90),(R (R Z2641 u116 116) u123 123),(R Z1263 u90 90),(R Z1263 u90 90)⟩⟩,⟨⟨(R u1 Z373 1),Z1721,(R u120 Z3298 120),(R u1 Z373 1)⟩,⟨(R u7 Z701 7),(R Z2059 u72 72),Z3837,(R u7 Z701 7)⟩,⟨(R Z1053 u69 69),Z2360,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R Z1374 u123 123),Z2736,(R Z1374 u123 123),(R Z1374 u123 123)⟩⟩,⟨⟨(R u43 Z493 43),Z1829,Z3384,(R u43 Z493 43)⟩,⟨(R u65 Z824 65),Z2157,Z3882,(R u65 Z824 65)⟩,⟨(R u7 Z1126 7),Z2416,(R u7 Z1126 7),(R u7 Z1126 7)⟩,⟨(R Z1450 u61 61),(R u120 Z2838 120),(R Z1450 u61 61),(R Z1450 u61 61)⟩⟩,⟨⟨Z599,Z1895,Z3574,Z599⟩,⟨Z916,(R u43 Z2226 43),Z4069,Z916⟩,⟨(R u120 Z1196 120),Z2487,(R u120 Z1196 120),(R u120 Z1196 120)⟩,⟨Z1534,(R u120 (R Z2908 u116 116) 120),Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u65 Z1670 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z261 6)⟩,⟨(R u70 Z664 70),(R u71 Z1997 71),Z3719,(R u70 Z664 70)⟩,⟨Z1013,(R Z2323 u125 125),(R (R Z4145 u62 62) u126 126),Z1013⟩,⟨Z1334,(R Z2646 u123 123),Z1334,Z1334⟩⟩,⟨⟨(R u65 Z408 65),Z1746,Z3319,(R u65 Z408 65)⟩,⟨(R u71 Z721 71),(R u57 Z2072 57),Z3858,(R u71 Z721 71)⟩,⟨(R u70 Z1086 70),Z2382,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨(R u32 Z1380 32),(R Z2752 u125 125),(R u32 Z1380 32),(R u32 Z1380 32)⟩⟩,⟨⟨(R u76 Z506 76),(R Z1848 u116 116),Z3427,(R u76 Z506 76)⟩,⟨(R u65 Z837 65),Z2163,Z4033,(R u65 Z837 65)⟩,⟨(R u71 Z1144 71),(R Z2430 u107 107),(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨(R Z1477 u125 125),Z2843,(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩,⟨⟨Z612,(R u70 Z1940 70),Z3589,Z612⟩,⟨Z929,Z2234,Z4084,Z929⟩,⟨(R u57 (R u26 Z1220 26) 57),(R u57 (R u50 Z2496 50) 57),(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,⟨(R u32 Z1544 32),(R u121 Z2932 121),(R u32 Z1544 32),(R u32 Z1544 32)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u65 Z1684 65),Z3257,(R u70 Z278 70)⟩,⟨(R u70 Z677 70),(R u71 Z2003 71),Z3759,(R u70 Z677 70)⟩,⟨Z1034,(R Z2328 u125 125),(R (R Z4156 u62 62) u126 126),Z1034⟩,⟨(R Z1348 u59 59),(R u52 Z2655 52),(R Z1348 u59 59),(R Z1348 u59 59)⟩⟩,⟨⟨Z421,(R Z1769 u3 3),Z3333,Z421⟩,⟨(R u71 Z729 71),(R u121 Z2096 121),Z3862,(R u71 Z729 71)⟩,⟨(R u70 Z1095 70),(R u43 Z2388 43),(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨(R u26 Z1390 26),(R (R Z2804 u114 114) u126 126),(R u26 Z1390 26),(R u26 Z1390 26)⟩⟩,⟨⟨(R u76 Z562 76),Z1860,Z3531,(R u76 Z562 76)⟩,⟨(R u50 (R u26 Z860 26) 50),Z2167,Z4040,(R u50 (R u26 Z860 26) 50)⟩,⟨(R u71 Z1152 71),(R Z2458 u64 64),(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨Z1481,Z2847,Z1481,Z1481⟩⟩,⟨⟨Z619,(R u70 Z1949 70),Z3615,Z619⟩,⟨Z937,(R u76 Z2265 76),Z4102,Z937⟩,⟨(R u57 Z1229 57),(R u121 Z2525 121),(R u57 Z1229 57),(R u57 Z1229 57)⟩,⟨Z1572,(R u121 Z2943 121),Z1572,Z1572⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1698,(R Z3262 u123 123),(R u71 Z311 71)⟩,⟨(R u7 Z688 7),(R u120 Z2043 120),Z3823,(R u7 Z688 7)⟩,⟨Z1043,Z2342,(R (R Z4165 u62 62) u126 126),Z1043⟩,⟨(R Z1370 u123 123),(R u52 (R u50 Z2663 50) 52),(R Z1370 u123 123),(R Z1370 u123 123)⟩⟩,⟨⟨Z454,(R (R Z1794 u67 67) u107 107),Z3372,Z454⟩,⟨(R (R Z761 u8 8) u12 12),(R Z2138 u58 58),Z3868,(R (R Z761 u8 8) u12 12)⟩,⟨(R u70 Z1103 70),(R u43 Z2401 43),(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R u76 Z1411 76),(R u120 Z2834 120),(R u76 Z1411 76),(R u76 Z1411 76)⟩⟩,⟨⟨(R u76 Z578 76),Z1883,Z3564,(R u76 Z578 76)⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R (R u43 Z2196 43) u59 59),(R (R Z4046 u62 62) u126 126),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨Z1158,Z2477,Z1158,Z1158⟩,⟨(R u32 (R u26 Z1493 26) 32),(R u120 Z2893 120),(R u32 (R u26 Z1493 26) 32),(R u32 (R u26 Z1493 26) 32)⟩⟩,⟨⟨(R Z628 u69 69),Z1958,Z3651,(R Z628 u69 69)⟩,⟨(R Z947 u67 67),(R u76 Z2269 76),(R (R Z4111 u62 62) u126 126),(R Z947 u67 67)⟩,⟨(R u121 Z1257 121),(R u121 Z2532 121),(R u121 Z1257 121),(R u121 Z1257 121)⟩,⟨Z1578,Z3052,Z1578,Z1578⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2266840 ok2266840)
