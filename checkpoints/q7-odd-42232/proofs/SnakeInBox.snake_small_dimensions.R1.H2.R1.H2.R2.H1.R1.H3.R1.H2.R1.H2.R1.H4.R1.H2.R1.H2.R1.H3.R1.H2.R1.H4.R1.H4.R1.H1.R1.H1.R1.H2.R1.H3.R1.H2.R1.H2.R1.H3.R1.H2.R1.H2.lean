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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457357) (lf 286725) (lf 286725)) (lf 101716705222793) (lf 5973286983) (lf 9445746396616225063072)) (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 100949364644900102929465414) (lf 1071985919098699946)) (node (node (lf 1269787) (lf 17046757502) (lf 1269787) (lf 1269787)) (lf 8120639543) (lf 9002984002601856041108) (lf 8120901689)) (node (node (lf 6509830173) (lf 119860189937736) (lf 6509830173) (lf 6509830173)) (lf 140200551866543) (lf 105180088500219139439820828) (lf 3195157))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (lf 129205167038635) (lf 58829979623499) (lf 893027)) (node (node (lf 3422724115) (lf 1089588) (lf 3422724115) (lf 3422724115)) (lf 3691405347) (lf 114912858317001) (lf 69826438291503)) (node (node (lf 120409073868947) (lf 15033573472) (lf 120409073868947) (lf 120409073868947)) (lf 34638576115739) (lf 8120901717) (lf 69826438225983)) (node (node (lf 6644129827) (lf 139652607492186) (lf 6644129827) (lf 6644129827)) (lf 1441185969377509408) (lf 6510338127) (lf 3227941))) (node (node (node (lf 13490266249) (lf 3391851) (lf 13490266249) (lf 13490266249)) (lf 7315365933) (lf 1679437) (lf 130857387704486)) (node (node (lf 46732801122323) (lf 15704563818) (lf 46732801122323) (lf 46732801122323)) (lf 29140480991253) (lf 6107586627) (lf 140203773485231)) (node (node (lf 12684861595) (lf 126455112319016) (lf 12684861595) (lf 12684861595)) (lf 4094124085) (lf 16711950553) (lf 141304358969569)) (node (lf 95119098552483) (lf 8338874188302428700867) (lf 140202699612367) (lf 3424565))) (node (node (node (lf 1679533) (lf 3408249) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 15906513101) (lf 59930565173291)) (node (node (lf 819742003734659206) (lf 12483354682) (lf 819742003734659206) (lf 819742003734659206)) (lf 101717107957927) (lf 12544182333624451366932) (lf 140753461969072)) (node (node (lf 6375596059) (lf 116560447045686) (lf 6375596059) (lf 6375596059)) (lf 1564735) (lf 999920078253801626) (lf 3547567)) (node (lf 100617059360931) (lf 5302198343) (lf 12986944727638820388896) (lf 3440961)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (lf 828759099802173576) (lf 119311039013063) (lf 811075)) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (lf 11215841098488869093392) (lf 16040730831) (lf 7315742765)) (node (node (lf 10404224882845128286226) (lf 1187892) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119913) (lf 6376071191) (lf 140754200461528)) (node (node (lf 15100813471) (lf 136352864600136) (lf 15100813471) (lf 15100813471)) (lf 860289795624386718) (lf 121510733455565) (lf 3162391))) (node (node (node (lf 1122437) (lf 3277149) (lf 1122437) (lf 1122437)) (lf 129205167022243) (lf 12175328519692063703115) (lf 892997)) (node (node (lf 5570224147) (lf 12483338298) (lf 5570224147) (lf 5570224147)) (lf 92484965266054652776169490) (lf 14027432137) (lf 17114718443)) (node (node (lf 2214830107) (lf 15704662122) (lf 2214830107) (lf 2214830107)) (lf 11584825526706189451290) (lf 53332287332425) (lf 1720444884026638398)) (node (node (lf 12013854883) (lf 139653010145376) (lf 12013854883) (lf 12013854883)) (lf 5033730115) (lf 69825498701855) (lf 3162411))) (node (node (node (lf 630801) (lf 3285391) (lf 630801) (lf 630801)) (lf 15906218155) (lf 5436448837) (lf 1071983720075411622)) (node (node (lf 14295408787) (lf 17046741118) (lf 14295408787) (lf 14295408787)) (lf 11363464594523139899412) (lf 14295916691) (lf 17248936173)) (node (node (lf 14832378013) (lf 12214255668) (lf 14832378013) (lf 14832378013)) (lf 4094124077) (lf 52233044189211) (lf 3162371)) (node (lf 30239321546787) (lf 5704818755) (lf 1144037465621479582) (lf 3359031))) (node (node (node (lf 647185) (lf 3506553) (lf 647185) (lf 647185)) (lf 4228243495) (lf 8707854109071898132676) (lf 13355929156955920744490)) (node (node (lf 14563942551) (lf 14228185172) (lf 14563942551) (lf 14563942551)) (lf 105015642841239) (lf 121510599237829) (lf 679987)) (node (node (lf 10805829783) (lf 128655075131446) (lf 10805829783) (lf 10805829783)) (lf 4228309039) (lf 53332555817045) (lf 3244301)) (node (lf 6715398561535624495238) (lf 6912860231) (lf 123710025179297) (lf 3391811)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (lf 58827831861283) (lf 972891882211819716) (lf 6913024035)) (node (node (lf 663569) (lf 1106053) (lf 663569) (lf 663569)) (lf 11879686313) (lf 14966972615) (lf 15906726061)) (node (node (lf 102815008792731) (lf 12483436602) (lf 102815008792731) (lf 102815008792731)) (lf 16711622839) (lf 12617996333166321254422) (lf 140754200232120)) (node (node (lf 2617548835) (lf 126458065109076) (lf 2617548835) (lf 2617548835)) (lf 1144019320927797406) (lf 1008927827197329612) (lf 3162395))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (lf 3020251173) (lf 129206375243971) (lf 1892455)) (node (node (lf 10134659219) (lf 14228168788) (lf 10134659219) (lf 10134659219)) (lf 12550824099) (lf 1728595) (lf 16040911055)) (node (node (lf 2214830101) (lf 17046839422) (lf 2214830101) (lf 2214830101)) (lf 105015911211163) (lf 123709622493385) (lf 141304358756543)) (node (node (lf 8338730055520019054755) (lf 136355146301546) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 97322144410151951708749891) (lf 69825364451359) (lf 3178801))) (node (node (node (lf 1286289) (lf 3359091) (lf 1286289) (lf 1286289)) (lf 12684992677) (lf 7315628109) (lf 8121016393)) (node (node (lf 1237015) (lf 1187975) (lf 1237015) (lf 1237015)) (lf 30239992635415) (lf 51133264076883) (lf 17248919761)) (node (node (lf 8117414157133615939732) (lf 14630469684) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 499757) (lf 12765570287955625000986) (lf 3227907)) (node (lf 56628540203047) (lf 97926090784102505085681668) (lf 53332690051161) (lf 3522871))) (node (node (node (lf 647199) (lf 3375485) (lf 647199) (lf 647199)) (lf 11879702695) (lf 6376005711) (lf 130307900137643)) (node (node (lf 12416458889) (lf 15033491552) (lf 12416458889) (lf 12416458889)) (lf 828762948696850582) (lf 134704738771093) (lf 2007219)) (node (node (lf 12819095707) (lf 116560715481146) (lf 12819095707) (lf 12819095707)) (lf 8523341855) (lf 6241869853) (lf 3162383)) (node (lf 26940786663461) (lf 127007486189767) (lf 141302345474257) (lf 3162439)))) (node (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 972891882211819656) (lf 15504007331)) (node (node (lf 1712273) (lf 1187973) (lf 1712273) (lf 1712273)) (lf 3959857203) (lf 1712209) (lf 61030076833839)) (node (node (lf 120409073885339) (lf 14228267092) (lf 120409073885339) (lf 120409073885339)) (lf 34638710399027) (lf 1540282755110715414) (lf 25502122044)) (node (node (lf 2886000675) (lf 123159932829786) (lf 2886000675) (lf 2886000675)) (lf 4094107681) (lf 1008927826794610844) (lf 3178785))) (node (node (node (lf 1122439) (lf 3424613) (lf 1122439) (lf 1122439)) (lf 4094042157) (lf 129207314800843) (lf 13208364209366475784230)) (node (node (lf 12013756563) (lf 15033475168) (lf 12013756563) (lf 12013756563)) (lf 31339638579237) (lf 5704933395) (lf 140203773485287)) (node (node (lf 6241361941) (lf 109962437656616) (lf 6241361941) (lf 6241361941)) (lf 855787295844155546) (lf 14564368585) (lf 140754602934462)) (node (lf 29140078370853) (lf 13624729795) (lf 140202833862875) (lf 3309873))) (node (node (node (lf 1417349) (lf 3506547) (lf 1417349) (lf 1417349)) (lf 1433647) (lf 14832738507) (lf 598057)) (node (node (lf 10671546515) (lf 1105972) (lf 10671546515) (lf 10671546515)) (lf 11437233557518980268054) (lf 51133264076821) (lf 140753462198480)) (node (node (lf 4228128799) (lf 16643981364) (lf 4228128799) (lf 4228128799)) (lf 103916332482716) (lf 121510733373595) (lf 3416479)) (node (lf 127004935774371) (lf 918844288368394372) (lf 12986944728738600517712) (lf 3522875))) (node (node (node (lf 1695889) (lf 3473789) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 7449731147) (lf 1071986469458690250)) (node (node (lf 972878685320429716) (lf 15704580202) (lf 972878685320429716) (lf 972878685320429716)) (lf 3825655861) (lf 134704470204565) (lf 134155586912434)) (node (node (lf 14966841503) (lf 128655343566906) (lf 14966841503) (lf 14966841503)) (lf 69823216672799) (lf 6510321741) (lf 3293455)) (node (lf 101716705222823) (lf 1646665) (lf 8302034753247350751392) (lf 3195211))))) (node (node (node (node (node (lf 155655) (lf 3440975) (lf 155655) (lf 155655)) (lf 828759099802173604) (lf 5973352521) (lf 1859683)) (node (node (lf 1695903) (lf 3408255) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 14027448523) (lf 1941613)) (node (node (lf 50029725442067) (lf 11274616849) (lf 50029725442067) (lf 50029725442067)) (lf 66524279136297) (lf 9003002017000365523092) (lf 206716306915384)) (node (node (lf 10625756950164884652048) (lf 123158724870216) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 140200551866527) (lf 123709890978005) (lf 3227925))) (node (node (node (lf 172037) (lf 3391835) (lf 172037) (lf 172037)) (lf 102816082649251) (lf 58829979607107) (lf 811045)) (node (node (lf 5570207763) (lf 12214255621) (lf 5570207763) (lf 5570207763)) (lf 3691405331) (lf 123709085573321) (lf 13503584176538450182190)) (node (node (lf 837756402579759250) (lf 15435874321) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051498) (lf 6510288969) (lf 210015244632158)) (node (node (lf 11208532131) (lf 126458870415456) (lf 11208532131) (lf 11208532131)) (lf 1441184869865881632) (lf 8523620447) (lf 3162407))) (node (node (node (lf 7379454313395251101828) (lf 3441003) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686315) (lf 5436448843) (lf 1071983720075411622)) (node (node (lf 46732801187861) (lf 16643981317) (lf 46732801187861) (lf 46732801187861)) (lf 11363464596172608782372) (lf 6107586579) (lf 140203773452495)) (node (node (lf 14832345243) (lf 128654135607336) (lf 14832345243) (lf 14832345243)) (lf 499771) (lf 16711885001) (lf 17249067233)) (node (lf 92370051022980) (lf 1613893) (lf 140202699612319) (lf 3473717))) (node (node (node (lf 918828892453732484) (lf 3424633) (lf 918828892453732484) (lf 918828892453732484)) (lf 3154468903) (lf 14832738501) (lf 61030076801099)) (node (node (lf 12416376981) (lf 13422362631) (lf 12416376981) (lf 12416376981)) (lf 105015777091751) (lf 12544200348022960848916) (lf 140753327751344)) (node (node (lf 4228112407) (lf 119858981978166) (lf 4228112407) (lf 4228112407)) (lf 4228341815) (lf 990912328639266970) (lf 3383707)) (node (lf 127005338427555) (lf 6912811079) (lf 123710025212121) (lf 3473729)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375445) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 828759099802157192) (lf 114912455614601) (lf 811043)) (node (node (lf 139273) (lf 57349) (lf 139273) (lf 139273)) (lf 97318524526761) (lf 13893198023) (lf 893005)) (node (node (lf 10404368998033204142098) (lf 12214255633) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120639529) (lf 6376022039) (lf 140754200461496)) (node (node (lf 15100813469) (lf 139651399532616) (lf 15100813469) (lf 15100813469)) (lf 1144019321196298414) (lf 121510733455517) (lf 3211543))) (node (node (node (lf 1220741) (lf 3318163) (lf 1220741) (lf 1220741)) (lf 837765199746654370) (lf 120410416455883) (lf 892965)) (node (node (lf 3422773267) (lf 13422362629) (lf 3422773267) (lf 3422773267)) (lf 12550856883) (lf 15101206733) (lf 16040943823)) (node (node (lf 1946378261) (lf 16643981329) (lf 1946378261) (lf 1946378261)) (lf 103916399648939) (lf 66526963769429) (lf 1720444884026638398)) (node (node (lf 15235080355) (lf 128658296356966) (lf 15235080355) (lf 15235080355)) (lf 6644342851) (lf 6376087631) (lf 3195179))) (node (node (node (lf 368669) (lf 3309935) (lf 368669) (lf 368669)) (lf 11879686309) (lf 6241787981) (lf 991335)) (node (node (lf 117108525670547) (lf 139271) (lf 117108525670547) (lf 117108525670547)) (lf 11363464596172608667668) (lf 14698569923) (lf 16040960209)) (node (node (lf 12684861589) (lf 12482723892) (lf 12684861589) (lf 12684861589)) (lf 4094074925) (lf 51133398278171) (lf 3187075)) (node (lf 30239724216359) (lf 46734412161093) (lf 1144037465621381278) (lf 3408183))) (node (node (node (lf 385031) (lf 3539321) (lf 385031) (lf 385031)) (lf 7449468967) (lf 1695823) (lf 131407546245323)) (node (node (lf 14564139159) (lf 14630469639) (lf 14564139159) (lf 14564139159)) (lf 105015642742935) (lf 134705007239381) (lf 203416228479026)) (node (node (lf 12819112095) (lf 136351656640566) (lf 12819112095) (lf 12819112095)) (lf 4228309023) (lf 6510321755) (lf 3260685)) (node (lf 8486285992611741450374) (lf 98531217785703672605851654) (lf 141302345490641) (lf 3457347)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (lf 10994520702001000833058) (lf 7969930299079227113608) (lf 7181459523)) (node (node (lf 1187977) (lf 139269) (lf 1187977) (lf 1187977)) (lf 797232803100295312) (lf 16040714439) (lf 130307833036972)) (node (node (lf 120407194837147) (lf 13422362641) (lf 120407194837147) (lf 120407194837147)) (lf 16711622825) (lf 1540282755513466902) (lf 7315628093)) (node (node (lf 2885984291) (lf 128657088397396) (lf 2885984291) (lf 2885984291)) (lf 4228358201) (lf 1008927827197329564) (lf 3195163))) (node (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (lf 4094009387) (lf 129207314784459) (lf 7449927751)) (node (node (lf 10403094675) (lf 14630469637) (lf 10403094675) (lf 10403094675)) (lf 12550824083) (lf 696403) (lf 16040911023)) (node (node (lf 4093911069) (lf 11274715176) (lf 4093911069) (lf 4093911069)) (lf 102816351084699) (lf 136904298930389) (lf 140203773386943)) (node (node (lf 1351717) (lf 139653681234026) (lf 1351717) (lf 1351717)) (lf 13356277955) (lf 8523604047) (lf 3211569))) (node (node (node (lf 1417361) (lf 3391859) (lf 1417361) (lf 1417361)) (lf 15906218149) (lf 100344827939109294114947140) (lf 8121016361)) (node (node (lf 3691175955) (lf 11274616839) (lf 3691175955) (lf 3691175955)) (lf 34638307581975) (lf 48933972369429) (lf 17248919729)) (node (node (lf 1302559) (lf 15033172020) (lf 1302559) (lf 1302559)) (lf 499741) (lf 12765570287405265141786) (lf 3260675)) (node (lf 88859811084653856798556166) (lf 117111478853827) (lf 53332690051105) (lf 3359035))) (node (node (node (lf 9961593105864873607174) (lf 3391869) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 7449747535) (lf 131407411962027)) (node (node (lf 14564139169) (lf 15435874311) (lf 14564139169) (lf 14564139169)) (lf 855785096552431766) (lf 134705007206597) (lf 1859795)) (node (node (lf 14966579355) (lf 119859250413626) (lf 14966579355) (lf 14966579355)) (lf 69823216705591) (lf 53332555767885) (lf 3211535)) (node (lf 3288670247) (lf 127007486173379) (lf 141302345474209) (lf 3227975)))) (node (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 972891882211803272) (lf 15772442819)) (node (node (lf 1204243) (lf 11274616837) (lf 1204243) (lf 1204243)) (lf 3557187619) (lf 53331750412361) (lf 69826438324303)) (node (node (lf 102815008776339) (lf 14630469649) (lf 102815008776339) (lf 102815008776339)) (lf 33539064487979) (lf 1777753) (lf 208914457788476)) (node (node (lf 3422871587) (lf 126458467762266) (lf 3422871587) (lf 3422871587)) (lf 1441185969646010416) (lf 1826911) (lf 3211553))) (node (node (node (lf 1237127) (lf 3457381) (lf 1237127) (lf 1237127)) (lf 7315267629) (lf 129207314768067) (lf 131407143526599)) (node (node (lf 14161240211) (lf 15435874309) (lf 14161240211) (lf 14161240211)) (lf 31339638579221) (lf 745555) (lf 131407411994831)) (node (node (lf 6241624093) (lf 116559507521576) (lf 6241624093) (lf 6241624093)) (lf 846779546229620890) (lf 16711885013) (lf 1153061708313116862)) (node (lf 3557105701) (lf 15235342531) (lf 123710025195679) (lf 3195187))) (node (node (node (lf 1679493) (lf 3539315) (lf 1679493) (lf 1679493)) (lf 3288719403) (lf 15906480331) (lf 8120770601)) (node (node (lf 12282159251) (lf 12214255623) (lf 12282159251) (lf 12282159251)) (lf 11437260579666835849238) (lf 48933972254741) (lf 140753462198448)) (node (node (lf 6375612447) (lf 17046683700) (lf 6375612447) (lf 6375612447)) (lf 12685099180) (lf 122610245001371) (lf 3449251)) (node (lf 100617059377319) (lf 954875284410613892) (lf 12986944728738600517664) (lf 3350935))) (node (node (node (lf 1302663) (lf 3506557) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 6375989319) (lf 1071986469458690218)) (node (node (lf 972878684649324680) (lf 16643981319) (lf 972878684649324680) (lf 972878684649324680)) (lf 31339772813353) (lf 9003002018649834406084) (lf 16712114389)) (node (node (lf 8191210140627843104918) (lf 136351925076026) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309487) (lf 6510321693) (lf 3326223)) (node (lf 97318121824393) (lf 44535120453701) (lf 9445746397716005191840) (lf 3244363))))) (node (node (node (node (node (lf 286727) (lf 3178833) (lf 286727) (lf 286727)) (lf 792726454291169416) (lf 114912455614661) (lf 843875)) (node (node (lf 1695919) (lf 3441023) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 14027448519) (lf 893035)) (node (node (lf 50031738724379) (lf 11275477032) (lf 50031738724379) (lf 50031738724379)) (lf 3825639465) (lf 9003002018649834291348) (lf 141303956283577)) (node (node (lf 10805829789) (lf 126457259802696) (lf 10805829789) (lf 10805829789)) (lf 140200551833775) (lf 123709890977997) (lf 3277077))) (node (node (node (lf 303109) (lf 3440987) (lf 303109) (lf 303109)) (lf 129204361715875) (lf 12175256455500821782594) (lf 7315677253)) (node (node (lf 1812127763) (lf 12214902838) (lf 1812127763) (lf 1812127763)) (lf 3959840803) (lf 14027448521) (lf 13503516619794991923246)) (node (node (lf 981871590655615122) (lf 15436226662) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051482) (lf 8120967257) (lf 210015244632126)) (node (node (lf 11476967587) (lf 128657893703776) (lf 11476967587) (lf 11476967587)) (lf 1597507) (lf 6510338079) (lf 3211559))) (node (node (node (lf 237585) (lf 3457387) (lf 237585) (lf 237585)) (lf 11611234469) (lf 5167996997) (lf 127008761233574)) (node (node (lf 10182836931262867980292) (lf 16644087928) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11363464596172608782356) (lf 14698586323) (lf 140203773452463)) (node (node (lf 10805813397) (lf 136350717116456) (lf 10805813397) (lf 10805813397)) (lf 33539064504349) (lf 1117015867454554312) (lf 17249018081)) (node (lf 94569074278532) (lf 46734143692867) (lf 1144037465621479630) (lf 3506485))) (node (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (lf 4228243499) (lf 15906480325) (lf 13355938164705535475786)) (node (node (lf 10805764233) (lf 13422878792) (lf 10805764233) (lf 10805764233)) (lf 105015777091735) (lf 12544200349672429617172) (lf 811091)) (node (node (lf 6375858207) (lf 123157516910646) (lf 6375858207) (lf 6375858207)) (lf 4228341791) (lf 999919527894007962) (lf 3178765)) (node (lf 127005875298467) (lf 5302181955) (lf 141302345490653) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 119311039013061) (lf 7181492323)) (node (node (lf 270353) (lf 1105925) (lf 270353) (lf 270353)) (lf 11879702701) (lf 14966972619) (lf 892973)) (node (node (lf 10404369013426501156891) (lf 12215001142) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12416639145) (lf 6375923735) (lf 1153058410180837560)) (node (node (lf 1008894837821505680) (lf 119860995244116) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1144019321196298398) (lf 123709890928845) (lf 3227927))) (node (node (node (lf 1351813) (lf 3375457) (lf 1351813) (lf 1351813)) (lf 1053937981860438178) (lf 129206509478091) (lf 7315431461)) (node (node (lf 5570256915) (lf 13422862408) (lf 5570256915) (lf 5570256915)) (lf 12282388643) (lf 15101206729) (lf 16040943791)) (node (node (lf 4093878299) (lf 16644186232) (lf 4093878299) (lf 4093878299)) (lf 105015911276715) (lf 66526426865737) (lf 141304358887647)) (node (node (lf 12013887651) (lf 136354877866086) (lf 12013887651) (lf 12013887651)) (lf 5033746499) (lf 8523604059) (lf 3244331))) (node (node (node (lf 630813) (lf 3342703) (lf 630813) (lf 630813)) (lf 12685025453) (lf 6241755205) (lf 843849)) (node (node (lf 14295474325) (lf 1187847) (lf 14295474325) (lf 14295474325)) (lf 1499191) (lf 14698569875) (lf 16040960177)) (node (node (lf 14832345237) (lf 13422362676) (lf 14832345237) (lf 14832345237)) (lf 4094074909) (lf 51133398212635) (lf 3195139)) (node (lf 56628540153895) (lf 5704851525) (lf 1144036915530023070) (lf 3424567))) (node (node (node (lf 647175) (lf 3187075) (lf 647175) (lf 647175)) (lf 7449600047) (lf 5436465227) (lf 131407546245291)) (node (node (lf 12416360585) (lf 14630838362) (lf 12416360585) (lf 12416360585)) (lf 855785096552530086) (lf 134704738771141) (lf 2007267)) (node (node (lf 14966595743) (lf 139650191573046) (lf 14966595743) (lf 14966595743)) (lf 8523341879) (lf 6241869909) (lf 3293453)) (node (lf 8486322024707295297670) (lf 113812943986883) (lf 123709890961617) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (lf 10994736874783114616866) (lf 936859236700815496) (lf 15772475619)) (node (node (lf 1319057) (lf 1187845) (lf 1319057) (lf 1319057)) (lf 1466419) (lf 16040845519) (lf 1957999)) (node (node (lf 102814874558611) (lf 13422960712) (lf 102814874558611) (lf 102814874558611)) (lf 136351858475176) (lf 1540279456575832086) (lf 25502253148)) (node (node (lf 3422855203) (lf 136353669906516) (lf 3422855203) (lf 3422855203)) (lf 4228358177) (lf 1008927827197264028) (lf 3244315))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (lf 7315234859) (lf 120410416439491) (lf 7449927719)) (node (node (lf 10403111059) (lf 14630821978) (lf 10403111059) (lf 10403111059)) (lf 837769598262853778) (lf 6107603027) (lf 17114718415)) (node (node (lf 6241394717) (lf 100066832859176) (lf 6241394717) (lf 6241394717)) (lf 855787295844221098) (lf 15101272277) (lf 140754603065566)) (node (node (lf 29139809902627) (lf 139654620758136) (lf 29139809902627) (lf 29139809902627)) (lf 13624713411) (lf 8523603999) (lf 3244337))) (node (node (node (lf 1679505) (lf 3424627) (lf 1679505) (lf 1679505)) (lf 15906349229) (lf 14027432139) (lf 991305)) (node (node (lf 3691241495) (lf 11275395112) (lf 3691241495) (lf 3691241495)) (lf 11437260579666835947558) (lf 51132995625029) (lf 15906513073)) (node (node (lf 2214846491) (lf 15435874356) (lf 2214846491) (lf 2214846491)) (lf 4094074925) (lf 122610379350219) (lf 3326211)) (node (lf 96218610196643) (lf 117111747289283) (lf 53332689952801) (lf 3391803))) (node (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 5302214727) (lf 131407411765419)) (node (node (lf 828750302433935496) (lf 15436144742) (lf 828750302433935496) (lf 828750302433935496)) (lf 855784546461073558) (lf 121510330671253) (lf 1859763)) (node (node (lf 12819095703) (lf 123157785346106) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 6510321749) (lf 3244303)) (node (lf 3288670245) (lf 927851487757353094) (lf 141302345375905) (lf 3342663)))) (node (node (node (node (lf 1597603) (lf 3473751) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 1663051) (lf 15772442787)) (node (node (lf 1543675923) (lf 11275378728) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 53331750395977) (lf 69826438324271)) (node (node (lf 120407194820755) (lf 14630920282) (lf 120407194820755) (lf 120407194820755)) (lf 33539064487963) (lf 6510288981) (lf 208914457788476)) (node (node (lf 6644097059) (lf 128657491050586) (lf 6644097059) (lf 6644097059)) (lf 1441185969646010400) (lf 6510338139) (lf 3277089))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (lf 4094009381) (lf 981897982156300482) (lf 131407143526567)) (node (node (lf 7748434236364146507923) (lf 15436128358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661834789) (lf 680003) (lf 131407411994799)) (node (node (lf 10805813403) (lf 119858042454056) (lf 10805813403) (lf 10805813403)) (lf 855786745484361882) (lf 136904298930377) (lf 140203706269886)) (node (lf 3557138469) (lf 14161633475) (lf 140202833862863) (lf 3375413))) (node (node (node (lf 1417373) (lf 3252619) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 14027432133) (lf 1925227)) (node (node (lf 12282224791) (lf 12214919222) (lf 12282224791) (lf 12282224791)) (lf 11437260579116744491030) (lf 12544200349672429731908) (lf 130857723101360)) (node (node (lf 2080595991) (lf 102266795671606) (lf 2080595991) (lf 2080595991)) (lf 12685099164) (lf 999920078253867210) (lf 3482023)) (node (lf 127005338443943) (lf 1630279) (lf 12986944728738600452128) (lf 3375425))) (node (node (node (lf 1433735) (lf 3539325) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 7449731143) (lf 1071986469458493610)) (node (node (lf 972878685320429704) (lf 16644104312) (lf 972878685320429704) (lf 972878685320429704)) (lf 66524279136309) (lf 8117540287063797563540) (lf 16645005524)) (node (node (lf 1318945) (lf 139650460008506) (lf 1318945) (lf 1318945)) (lf 105015911309471) (lf 6241820749) (lf 3522835)) (node (lf 101716168335497) (lf 48933166964805) (lf 9445746397716005126304) (lf 3260747))))) (node (node (node (node (node (lf 548871) (lf 3211601) (lf 548871) (lf 548871)) (lf 828755251310133384) (lf 110514274869385) (lf 876643)) (node (node (lf 927837191354318982) (lf 3506559) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719401) (lf 14966989007) (lf 7315742797)) (node (node (lf 50031738707987) (lf 426001) (lf 50031738707987) (lf 50031738707987)) (lf 8120639541) (lf 6376071251) (lf 141303956054201)) (node (node (lf 123705863954589) (lf 128656283091016) (lf 123705863954589) (lf 123705863954589)) (lf 140200551833759) (lf 123709890977949) (lf 3293461))) (node (node (node (lf 565253) (lf 3490139) (lf 565253) (lf 565253)) (lf 129205167055019) (lf 12175328513094859710530) (lf 7315677221)) (node (node (lf 3422740499) (lf 12482723845) (lf 3422740499) (lf 3422740499)) (lf 3959840787) (lf 15101206735) (lf 16040943847)) (node (node (lf 1286173) (lf 15704342545) (lf 1286173) (lf 1286173)) (lf 11584834534455803985946) (lf 8120901705) (lf 210015244501054)) (node (node (lf 11476983971) (lf 136354475212896) (lf 11476983971) (lf 11476983971)) (lf 4765294659) (lf 69825498701903) (lf 3457321))) (node (node (node (lf 368657) (lf 3162479) (lf 368657) (lf 368657)) (lf 12684992683) (lf 7315497035) (lf 130857387475110)) (node (node (lf 10182981046450943836164) (lf 17046683653) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11363446580124630417428) (lf 14295916739) (lf 9372022478413690945710)) (node (node (lf 12684894365) (lf 139649252048936) (lf 12684894365) (lf 12684894365)) (lf 4094124085) (lf 1794139) (lf 141304291852512)) (node (lf 1368103) (lf 46734412128323) (lf 1008928926708908190) (lf 3522869))) (node (node (node (lf 385041) (lf 3473785) (lf 385041) (lf 385041)) (lf 7449468971) (lf 15906611405) (lf 13355938164705535475754)) (node (node (lf 12416458903) (lf 14227767303) (lf 12416458903) (lf 12416458903)) (lf 101717107859607) (lf 121510330785941) (lf 811059)) (node (node (lf 10805829787) (lf 126456051843126) (lf 10805829787) (lf 10805829787)) (lf 8523341883) (lf 1810525) (lf 3195149)) (node (lf 127005875364007) (lf 6912794691) (lf 123710025179345) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (lf 58827831877675) (lf 114912455598217) (lf 6913024067)) (node (node (lf 401425) (lf 1089543) (lf 401425) (lf 401425)) (lf 11879702697) (lf 16040714443) (lf 15906726093)) (node (node (lf 87421711769747) (lf 12482723857) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297257) (lf 1540282755513466950) (lf 136905573990584)) (node (node (lf 1335331) (lf 123159530176596) (lf 1335331) (lf 1335331)) (lf 1144019321196232862) (lf 123709890928797) (lf 3277079))) (node (node (node (lf 1613957) (lf 3408225) (lf 1613957) (lf 1613957)) (lf 1417261) (lf 120410282221763) (lf 1603340847549022244)) (node (node (lf 82814444134824463330082835) (lf 14227767301) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12282388627) (lf 8265082710607389065360) (lf 17114718439)) (node (node (lf 6241361947) (lf 17046683665) (lf 6241361947) (lf 6241361947)) (lf 105015911276699) (lf 66526963769417) (lf 141304358887615)) (node (node (lf 15235113123) (lf 139653412798566) (lf 15235113123) (lf 15235113123)) (lf 6644392003) (lf 69825364451407) (lf 3309867))) (node (node (node (lf 9887797121271134814212) (lf 3482023) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906250925) (lf 7315497029) (lf 843817)) (node (node (lf 954848892909928580) (lf 1105937) (lf 954848892909928580) (lf 954848892909928580)) (lf 34638307680279) (lf 1744981) (lf 17248936145)) (node (node (lf 14832607389) (lf 14227767348) (lf 14832607389) (lf 14832607389)) (lf 499765) (lf 12765570287955625001034) (lf 3219847)) (node (lf 56628540137507) (lf 5704884293) (lf 1843297) (lf 3506487))) (node (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (lf 11879702699) (lf 5436465223) (lf 130307900334251)) (node (node (lf 14564139157) (lf 15033171975) (lf 14564139157) (lf 14564139157)) (lf 855785096552530070) (lf 119311307415701) (lf 2007251)) (node (node (lf 10671579287) (lf 109963645616186) (lf 10671579287) (lf 10671579287)) (lf 8523341871) (lf 6241869901) (lf 3326221)) (node (lf 1384489) (lf 127007083520195) (lf 141302345474265) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (lf 96218878664867) (lf 972888033719779464) (lf 15504007363)) (node (node (lf 1450129) (lf 1089553) (lf 1450129) (lf 1450129)) (lf 3691421747) (lf 8781650092566125297862) (lf 69826438324327)) (node (node (lf 120407060603027) (lf 14227767313) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 1540282755513368598) (lf 25502253116)) (node (node (lf 6644080675) (lf 139652204838996) (lf 6644080675) (lf 6644080675)) (lf 4228325409) (lf 995415378645057692) (lf 3277083))) (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (lf 3288703013) (lf 129206509461699) (lf 61029808365607)) (node (node (lf 12013723795) (lf 15033171973) (lf 12013723795) (lf 12013723795)) (lf 33538930286643) (lf 5704933443) (lf 17114718383)) (node (node (lf 4093878293) (lf 102265856147496) (lf 4093878293) (lf 4093878293)) (lf 855787295844221082) (lf 136903762026697) (lf 140754603065534)) (node (lf 3557072931) (lf 15235326147) (lf 123710025195727) (lf 3260721))) (node (node (node (lf 1286277) (lf 3473779) (lf 1286277) (lf 1286277)) (lf 8707709976289488486564) (lf 13758980293) (lf 991273)) (node (node (lf 10256632915856606773254) (lf 425991) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 11437260579666835947542) (lf 51132995624981) (lf 17248690353)) (node (node (lf 2214846487) (lf 15704342580) (lf 2214846487) (lf 2214846487)) (lf 4094074909) (lf 122610379350171) (lf 3350935)) (node (lf 100616656707747) (lf 117111747322053) (lf 53332555800609) (lf 3440955))) (node (node (node (lf 1433745) (lf 3441021) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 6375989323) (lf 129207851638955)) (node (node (lf 972865490509791368) (lf 15704342535) (lf 972865490509791368) (lf 972865490509791368)) (lf 1515577) (lf 134705007206549) (lf 1728691)) (node (node (lf 14966579351) (lf 126456320278586) (lf 14966579351) (lf 14966579351)) (lf 69823216672815) (lf 53332555767837) (lf 3260687)) (node (lf 89462576903014139050622984) (lf 1035941177349128326) (lf 9445746397716005191888) (lf 3162443)))) (node (node (node (node (lf 873787397950718084) (lf 3490135) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204227498147) (lf 50032947060803) (lf 1053968771877191842)) (node (node (lf 1812111379) (lf 425989) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 12396576851988690042896) (lf 69826438291535)) (node (node (lf 120409073901723) (lf 15033171985) (lf 120409073901723) (lf 120409073901723)) (lf 34638576115755) (lf 5973385289) (lf 2089087)) (node (node (lf 3422904355) (lf 136354072559706) (lf 3422904355) (lf 3422904355)) (lf 1441185969645944864) (lf 69825498701915) (lf 3195173))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (lf 7315234853) (lf 1053955576194228418) (lf 130857387704518)) (node (node (lf 1220629) (lf 15704342533) (lf 1220629) (lf 1220629)) (lf 33538661834773) (lf 679955) (lf 140203773485263)) (node (node (lf 10537361557) (lf 123156577386536) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 15101272265) (lf 17249067257)) (node (lf 88253503491431971867082756) (lf 15235375299) (lf 140202833862815) (lf 3391797))) (node (node (node (lf 1679517) (lf 3375481) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 14832771277) (lf 59930565173323)) (node (node (lf 100615985488019) (lf 12482723847) (lf 100615985488019) (lf 100615985488019)) (lf 105015777091763) (lf 12544200349672429731860) (lf 1153052362329948336)) (node (node (lf 4228112411) (lf 109963377180726) (lf 4228112411) (lf 4228112411)) (lf 12684984476) (lf 999920078253867162) (lf 3514795)) (node (lf 127005875314855) (lf 4899528771) (lf 12986944728738332016672) (lf 3408193))) (node (node (node (lf 1695879) (lf 3359103) (lf 1695879) (lf 1695879)) (lf 16040452263) (lf 7449862223) (lf 1062978719843958954)) (node (node (lf 972878685320413320) (lf 17046683655) (lf 972878685320413320) (lf 972878685320413320)) (lf 3825655849) (lf 9003002018649834406036) (lf 2039929)) (node (node (lf 6509830175) (lf 116561655005256) (lf 6509830175) (lf 6509830175)) (lf 140200551866551) (lf 6241820701) (lf 3178773)) (node (lf 101716168319113) (lf 5436416071) (lf 9445746397715736690848) (lf 3342667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26de4ca851d134d 0x26dc2908525131d 0xc041838948936f 0x26ee293895e9373) (w 0x26f629285271305 0x81a4dfc30b1269 0x77c32249c18082 0x27160ec86449387)) (q (w 0x271e1db83b50cf1 0x1c544e4c75b10ed 0x27363b980729397 0x1cc3a6886f0ee5) (w 0x73c0e889cf8016 0x74621a83c0839f 0x274637786ed07da 0x1c924e9c34f0e2d))) (q (q (w 0x1bd44e149d586e6 0x10e42e0855c9387 0x1dc4436880493af 0x276e44087c893b3) (w 0x13c3a4886d0ec9 0x7a4efc00b13bb 0x19fa4f0c61b0c3a 0x2a4f1c61b0876)) (q (w 0x1d3c3b347498e92 0x279e3b989e5809e 0x18a4f4c27d0361 0x19ec340825508b6) (w 0xac4159801e93d7 0x2c0de89dc93db 0x27be3b1880a93bb 0x1be24f8c74d0015)))) (q (q (q (w 0x119c33c49f38c2a 0x27be4f7881693eb 0x20ea4fbc51309be 0x4842af49f98eba) (w 0x20f6427883c93f7 0x27f606a80d3039d 0x7a4ffc6f10669 0x1cfc39a4a018c32)) (q (w 0x281614080869407 0x21c441fc881107d 0x1a144e98665140f 0x1a143324a098c0e) (w 0x1a9c3404a0b8c0e 0x283e1148680941b 0x2a502c4931409 0x28463a7874d0c12))) (q (q (w 0x284e3a085410e19 0x165422c84670cfd 0xd1c1614a15829e 0x1d143844a178532) (w 0x16ac1f4850e9433 0x21743f945ab8976 0x206c43288848fe7 0x9401182c69437)) (q (w 0x21a50fc299143b 0x2254446837d06f6 0x1f4e3b187d29443 0x288e15782ad003d) (w 0x1c62512c5330e11 0x220443f4a278ad6 0x2032515c85f1453 0x20d43e24a2d90ea))))) (q (q (q (q (w 0x2042518c813145f 0x2046270883b109e 0x1c0a41dc75f1025 0x21843814a2b9456) (w 0x203451ac7591467 0x28e632588ba946f 0x15923e3c7610f8d 0x28d43df4a3b8876)) (q (w 0x190251ec2c7146b 0x217c3814a3f8d2a 0x1ef2520c7c90ec6 0xa5c16382d513b6) (w 0x21ca521c0250046 0x291e4308a4590ea 0x1392524c6af0e6d 0x22044284a4b8aea))) (q (q (w 0x1e9a526c6eb0f7a 0xd0c38c475d8eba 0x8c25984e08f4f 0x14cc3874a4f804e) (w 0x1d8c43f872694a3 0x143c23e872294a7 0x295e52987bc94ab 0x1e4a52cc5370e1d)) (q (w 0x42c3b9879390de 0x11fc3924a5b80e6 0x21943f04a5d8e4e 0x21b43c84a5f90c6) (w 0xe4413c833a8f23 0x298e3ad886294c3 0x1f263e488810fb9 0x20da532c6970c71)))) (q (q (q (w 0x21d43df483790ea 0x29a6434870294cf 0x1f7a239c4730e45 0x1d7c43d4a6b94ce) (w 0x21a536c8130e32 0x28a44164a6f84fa 0x29ce361873494e3 0x1c9a53ac7df0745)) (q (w 0xdfc19b4a778b46 0x77c3204a798556 0x29f652788ae94f7 0x203a52cc6fb14b1) (w 0x29b45274a7f9392 0x27243e04a6d8aea 0xb2c541c7191503 0x2a1e187870e950b))) (q (q (w 0xcf2544c69f0e45 0x1bec3874a8b8242 0x12ec2ce8550951b 0x2a461a38324951f) (w 0x1dea549c36114ed 0x292a3abc0730eae 0x11ca3bdc0270046 0xa5c51e447188e2)) (q (w 0x205a239c0250046 0x27bc2874a3d9102 0x2a56432881a9497 0x29dc50dca1b0a1d) (w 0x2a661b68726952f 0x22da54dc34f144d 0x8c5424a9d8e8a 0x2a162ba834f004a)))))) (q (q (q (q (q (w 0xa544538a2105dd 0x9401182c7143e 0x2a7e2d18a989443 0x1a5430186411175) (w 0x1c9437581c7039a 0x2a641b6850b1486 0x214443f873f118e 0xa5c16387bd0ec6)) (q (w 0xc4418988a31136 0x290e44f80250046 0x2a863b1887f14ed 0x22ba521ca431519) (w 0x227c5218a85950a 0x290c29d8a849487 0x290e4618a9d113e 0x1b62542c6fb1509))) (q (q (w 0x1c5c34184ad0d4e 0x1aa45014a8d869e 0x22fc54688ba9547 0x147c30386051156) (w 0x22dc2598a4f0dd6 0x214437d8a85115e 0x1d6c43b87bd0ec6 0x1f143af88130f82)) (q (w 0x2a360128023058e 0x1c2428d853b14f9 0x1f143af8813151a 0xc444518297058e) (w 0x22da53ec0250046 0x1c2c3888a850a82 0x230c521889f14fa 0x29f628e8a6c9487)))) (q (q (q (w 0x2a72542ca2910e1 0x1bec457834f14fa 0x22dc1a78a6c94fb 0x14ec2a088af14db) (w 0xbdc53e870f0a36 0x2a36542871494fb 0x290c4618a7d113d 0x146c2a08a6c94fb)) (q (w 0x1c4437d88af113e 0x143a536c2f70e16 0x29b254ec763102e 0x290e4618a4314fa) (w 0x1902536c89b0cae 0x2a963018a7d838e 0x2182553c36d0e49 0x9841d04aa9945a))) (q (q (w 0x2ab634288be9557 0xb52557c37314ed 0x1abc3204ab1838e 0x2ad61ee86489567) (w 0x21fc54c8743118d 0xa5c16387bd0ec6 0x94011830d1146 0x2ae63258a42956f)) (q (w 0x21c0ec828b0411 0xf5c1f8801f00c6 0x22ec20d84190766 0x6242fa80c91572) (w 0x2adc07e80fb028a 0x22dc4558a6d0082 0x14942938509115e 0x2234010851b0a42))))) (q (q (q (q (w 0x227c52180d1112a 0x1efc1a782ca8517 0x8c38188610eb2 0x290c44f828b004a) (w 0x17d60688a208517 0x290a3dfc307113d 0xa2a510c8ab0caa 0x1c0a145ca430f7e)) (q (w 0x9d436c47bf8602 0x14942394ab78dc6 0x180427a841a9573 0x10406880f7095a) (w 0x1acc14786e09577 0x2aec0c48087095a 0x22ec44a888d07e2 0x106255dca430c96))) (q (q (w 0x10455d8abd895a 0x2afe2908a4e9577 0x2afc457853f1575 0x1d7c4098ab9116e) (w 0x228c14b82c70f8a 0x9401182f7061a 0x1f1c2fa4abb9486 0x20c38188a310d6)) (q (w 0x22dc0c685251572 0x17d65218307112a 0x186410482750c81 0xfbc043801f03ba) (w 0x2254446802107e2 0x62432588bb157a 0x3ec06480fd1486 0x104145889f1576)))) (q (q (q (w 0x3ec0a285f501a2 0xa2c44f8abb01fa 0x1c0a145c04101a2 0x1d6443085f5860e) (w 0x148455f880d901a 0x227c521828b115e 0x2afc28d880c8517 0x290c1458539115e)) (q (w 0xa2e5368a21113e 0x17fa406c3f10c7d 0x12943704a218a7e 0x193c49c4a6d8d6a) (w 0x250255dc64d1573 0x2b0655d89850cb2 0x1b8a561c6591159 0x14c02a80990d26))) (q (q (w 0x2b1e3578924958b 0xf6a564c6b30dc1 0x119c3494acb88c6 0x2b3e0f18640959b) (w 0x77c1044ad18d66 0x1d8c43f89d495a7 0x157a4eac71910e2 0x1741ad4ad5898a)) (q (w 0x115c1ed435b86ba 0x21b43fb435d876a 0x108c21089de8fef 0x15442a78105020e) (w 0x212a107c20f0422 0x1cc35287791056 0x2b5e20a89148423 0x2b1256cc34f0e31))))))) (q (q (q (q (q (q (w 0x1a1438a4ac5812e 0x2b761f1850e95b7 0x24523a4c74b0e91 0x272c431474b8caa) (w 0x1d963b2804e90c7 0x1a544e5c5a30e45 0x2b861838a1695bf 0xe72571c64b1249)) (q (w 0x1a144e94ae58682 0x2ba614b82d695cf 0x8f611e82370745 0x1abc575c6930db9) (w 0x26404b805500a6 0x279e4f3807295db 0x1d3e3a783c913e1 0x1e943a6c86f0e99))) (q (q (w 0x1a5457547a58016 0x2bbe342871693e3 0x2bc625b84b913bd 0x1c0a579c4bd0e91) (w 0xc3c1054af585ee 0x20e257bc0970126 0x204431749c99392 0x1d863b087e49023)) (q (w 0x187c37c47e5873a 0x2bee21f856495f3 0x2b5a57ec74b1259 0x2b5e04c80930cb2) (w 0x192257fc1e50c89 0x12cc26f4b0183ca 0x2c1618782f09607 0x25c049830f15a5)))) (q (q (q (w 0x2c262ce85d8960f 0x1c8a585c4b309b9 0x25c02a805313e2 0xf3426e49f18132) (w 0x2c3e51e885e961b 0x24524fbc4b313ed 0x1ae41164b118836 0x24c44888737067a)) (q (w 0xd841b68363124a 0x14c16c82d7039a 0xf6c209491180ee 0x146428f83dd122a) (w 0x1f3c3af881f0a26 0xbdc18989051222 0x2c405a80b701fe 0x38414b80190036))) (q (q (w 0x234402a8899121a 0x26404a809300ea 0x244606889190966 0x36c18880cf01fd) (w 0x24c02888991222 0x166c2f28909012a 0x217c57a80fe9223 0x27dc40b80bf0ec6)) (q (w 0x244449685210a26 0x166c2b380950126 0x166406889190966 0x176a488c05500a2) (w 0x205e40b8763105a 0xd3c416c1bb0595 0x292e5258b0293ef 0x2454409851f1605))))) (q (q (q (q (w 0xf6c3e2841b0ebe 0x24c02a889913ee 0x241400d89190132 0x3dc18980bf019e) (w 0x14444c82f71212 0x24442b380950126 0x1f1619f87188ebf 0x244404a875f01f9)) (q (w 0x1abc571475f8126 0x24c17b80fc93ef 0x185c5004b13812a 0x1052500c8d11132) (w 0x15444c83f707b6 0x264049807911a2 0x143c4f784dc962b 0x27be25983e3079a))) (q (q (w 0x2c5e40c887510a5 0x1442cc85b90b2d 0x2b644844b1980aa 0x21843ac88731637) (w 0x14845898703163b 0x178c488875f125a 0x1e403a8b190b96 0x19e22f1c9190ace)) (q (w 0x28dc26f475f8c2a 0x221c41d84dc9223 0x1f3643287cc946f 0x19cc19e4b13910a) (w 0x2c7e1ca85da9633 0xb0a590c2970585 0x29144174b238376 0x2c9e2ed8719164b)))) (q (q (q (w 0x26404986551621 0x2ca627584f31623 0x1c54595ca850e45 0x1a0c597c695165b) (w 0x1c62598c6e30dc2 0x21c458d4b33950a 0x2a643b1c87f0ec6 0xb0a43fc90d1262)) (q (w 0x6ec58dc87d0f8e 0x25c5984b358e32 0x160c2e64b318132 0x178c03c80750b96) (w 0x1b843548ac48bc7 0x178c59bc099012e 0x14942fa89089673 0x21cc56c4b1d963a))) (q (q (w 0x2cf64308b3b8eb2 0x159c2f28b1d1241 0x178c59c873f125a 0x17961a387188bc7) (w 0x2c763ad87c11645 0x1bec59cc53b0e11 0x2d06188870e967f 0x24b42f189f70e79)) (q (w 0xccc2b249f78e7e 0x2d0e37b843b13c6 0x2bea5a2ca070ccd 0xcea5a3c01b0242) (w 0x4842b286770f8a 0x159c468889913c2 0x21cc37a84c50bc6 0x24a233bc8610eb2)))))) (q (q (q (q (q (w 0x1d64439867715b6 0x1542cc856710c2 0x1494381467780a2 0x24b4180867713c3) (w 0x243439785e31406 0x19de49089f706fe 0x146c29d87031259 0x1f0416280bf0a02)) (q (w 0x21dc3ac875b10c2 0xbe41da871910e6 0xcbc4848565069e 0x19dc37c829513da) (w 0x14444c8599098a 0x178c2b388d100aa 0x1d0c4fb837f121a 0x19dc3a185948cef))) (q (q (w 0x20ca33bc05500a2 0x19444924759906a 0x20ce53885da8eb7 0x16524f6c64d1249) (w 0x2b1a4fbc05100aa 0x165a563c6e10ca2 0x27dc02880550a6a 0x1dd63ba807293ef)) (q (w 0x27f616b89fd05a9 0xb125a4c3670e49 0x1372409c813145e 0x1a543924a2f9552) (w 0x2d2e0ec86409553 0x1a1436e86a71251 0x2d3604c80970d06 0x206c28c80d101ed)))) (q (q (q (w 0x2d3438a887710ca 0xf7449885ad0976 0x245449284190e86 0x2c4432a864b09ea) (w 0x17fc48e80930ace 0x25402880550b2a 0x24b42f1809913ee 0x1542ca85ff0e8a)) (q (w 0x2644fb809500a2 0xad437c481b8bc6 0x106c1e983f6856b 0x24c46880790832) (w 0x2b8c49649f78132 0x2d463578734969f 0x14402a881b0b2d 0x22644688a229037))) (q (q (w 0x2d4e05c81229447 0x24325aac07500a2 0x2d457d4b5786da 0x1f9c3e84b598036) (w 0x21dc3e682d68fa3 0xa5c56c82f916b7 0xe743e482d696bb 0x1b1e36386dc96bf)) (q (w 0x15925b0c36d16b9 0x193448a4b638772 0x20d4443872296cb 0x219441c4b67903e) (w 0x17bc29d85989073 0x2da60288055158a 0x1c245b5c6fb0b31 0x25402880550bfe))))) (q (q (q (q (w 0x1be25b6c5e30132 0x168c4f84b6f8556 0x1d14490873f1262 0x2da42b38b6d0ec6) (w 0x27c635c87348ec7 0x203a5b4c7450dc1 0x1a9c5b44b6d90ca 0x2da63b18099012e)) (q (w 0x1cf433b82df0711 0x1dc03a86b90e6a 0x166426286f90bc6 0x1854028805516d2) (w 0x28325b8c81b0ec6 0x10ec2b28b550666 0x1a9c31f4b558c2a 0x234403c83f516e7))) (q (q (w 0x168c43f4b758c2a 0x14dc3878b711262 0x1be45aa8a2316ea 0x1542b38599098a) (w 0x185440d85e300a2 0x2dac5b489210ec6 0x1d8e028805516d2 0x1d142ff853d16c9)) (q (w 0x25402880550b32 0x1d8c49285e30132 0x19344fb891490ff 0x1a4c36349f7924a) (w 0x21fc3b189f68d8f 0x1c6a3b1c87f0a76 0xdfc17a487f90ee 0x288e14c82c293ef)))) (q (q (q (w 0x35c3bb88490f1d 0x1d1c5984b5580e6 0x21b44234b318e3e 0x173c2d18b30908f) (w 0x2c42598c7630ace 0x203c26e83c30a7e 0x2d3438a887710ca 0x12cc2908655122a)) (q (w 0x2cc449085831232 0x1d8c496881b0ace 0x2ca433b480f924a 0x19042cc81df0712) (w 0x1b8439e86150e86 0x195c48286af15da 0x1dc03a805100aa 0x24b42f18099012e))) (q (q (w 0x249440789310ec6 0xac01785028cef 0x1bac58b850e901f 0x2c5e1da843e9037) (w 0x26aa3b8c86d0ee1 0x10fa594c6050c0e 0xef62af8561077a 0x2cc600d801d0569)) (q (w 0x25725b2c8fd010d 0x1c2a5b4c299052e 0xe1c39c4b6b8626 0x14a425a8b0c96e3) (w 0xac017850096eb 0x2de639f870896ef 0x2dee14786b70dc1 0x2df64bf864d1321)))))))) (q (q (q (q (q (q (q (w 0x1adc5bfc3810e6d 0x29be01e8a6e9703 0xfee1fe83fb0bb1 0xb521fec8530dd5) (w 0x2e0e14f885386c6 0x11842574b8585fe 0x2e261a18978970f 0xe3a5c5c51d1615)) (q (w 0x11bc2874b8d82f2 0x1b725c7c5a10bbe 0x2e461fa84850926 0x1c9a57fc61915fd) (w 0xde61bc8b938b6a 0x15ec38c81330bb5 0xe2a5cac8771062 0x25421c5c38d0102))) (q (q (w 0x79417a438d8b3a 0x2e660ef82ec972f 0x19ea3f8c86d0fe1 0x5044f54b9b8d06) (w 0x26424f5c33d066a 0x1a3c33c4b9d8c96 0x2e8625d898c973f 0xcd25d1c65112fd)) (q (w 0x27640394ba58452 0x1c8a5d3c49f13b3 0x1a5439e4ba98d2e 0x21d443987169757) (w 0x2eb61f7863e90e7 0x1c525d7c0410835 0x150c07e4bb18ad6 0x69c19a4bb38082)))) (q (q (q (w 0x10407a4bb58352 0x2ee60d281c4976f 0x2eee059813f019d 0xb125dec5430e21) (w 0x97416a4bbf817e 0x21743f74bc184be 0x1d363a6800a8fdf 0x1b825e1ca451031)) (q (w 0x2632230c6db08c2 0x12ec2874bc58ad6 0x1db25e4c5ad178f 0xb123b6c04f1056) (w 0x16a43934bcb8272 0x9b413582d4979b 0xd542bc804e979f 0x2f4638b871506ae))) (q (q (w 0x15ec5e9c3570e31 0x2f5e124822c97ab 0x18a3b8c77100e5 0xcda5ecc68f0d22) (w 0x21cc4304bdb82e6 0x2f76020820890e7 0x2f443448687009d 0x1cc3b9886f0ece)) (q (w 0x25fa3b3cbd50d36 0x21d442047738caa 0x2f462d6898c9083 0xb0c3e0c8650f81) (w 0x28ae51589ca97bf 0x1c3a5f0c04101fd 0x21cc3814be38a86 0x2116427884490e7))))) (q (q (q (q (w 0x1062538ca710bbd 0x18543244be58082 0x185435d867897cf 0x121c3704be98872) (w 0x10e433c4beb892a 0x2fbe2a0871097db 0xd7a5f8c4390ab9 0x53c2cc8bf380c2)) (q (w 0x2fde1558b9897eb 0x2c5a1aec02f06b9 0xac5dd4b1788ae 0x70e01681c29777) (w 0xf620e2c02d0389 0xbc1ed43d9805e 0x7ae01e81ea87b7 0x6320f6c03d03d9))) (q (q (w 0xec070418d812a 0x7a601e81e881c3 0xa4a502c03f1409 0xac0674293812e) (w 0x12be04c84ae819f 0xfd2021c0390085 0xfc1fb43f5807e 0x2b2e0178aca87ef)) (q (w 0x2ee25c3c099170d 0x8c0624bb9848a 0x127e048849e818b 0xfaa1e8c02707a1) (w 0xd40e943eb806e 0x35e01980d683a7 0x31a0dfc025037d 0x2340c140c78046)))) (q (q (q (w 0xa2604782888307 0x17d2506c6151419 0xbf423945f58a4a 0x2b4630c8ad088e7) (w 0x2e5a5d9c3131765 0xc4c5de4b97855a 0x29963068a6497f3 0x2d625a3c4cd168d)) (q (w 0xfc5c84b59899a 0x73e01a81ce9723 0x2a507c61d141d 0x1d4c00547518ea2) (w 0x2e3aa800a8ea7 0x13a3aac76b009d 0x1dbc02747698ed2 0x1dae3bb8072809f))) (q (q (w 0x2ba039c77900e5 0x1eec15440af8efa 0x1dbe3f483b08553 0x114a1d8c7eb0761) (w 0x200c24044539002 0x1dde42b86ea8903 0x1baa3bcc8510dd5 0x2164375477d90aa)) (q (w 0x1bae42d86ea8f77 0x114a1d8c84f0761 0x20d440f4453909e 0x1fae41a88268fd3) (w 0x2ba3ecc7e70fb1 0x220441040af8fce 0x1de644087788fcf 0x208a3eac8750fa9)))))) (q (q (q (q (q (w 0x21d43b7480190ea 0xff643a83fc8edf 0x1e223bec8650ef9 0x21b43d1478990da) (w 0x1ea643687a88f47 0x1e7a3c0c86f0f01 0x21bc3d5479f90de 0x1fe643787f88f57)) (q (w 0x1e0a154c86f0551 0x21743c6478390ba 0x1e8642e87a08f1b 0x1eda3a8c85d0ea1) (w 0x21243fe47b79092 0x1d4e42487528ffb 0x1daa3aac8490ea9 0x20ac3c3476b9092))) (q (q (w 0x1ce41580728f0f 0x13a005c7db0015 0xec00f404f8fb6 0x1fe03f801e8077) (w 0x7a3edc88d003d 0xe400f40318062 0xf601e801e8073 0x7a01fc03f003d)) (q (w 0x1f400f407b80f6 0x200e467801e80fb 0x7a40fc8d1003d 0x238400f482191da) (w 0x209e46a801e9047 0x7a415c8f5003d 0x239400f483591b2 0x213e47c801e9093)))) (q (q (q (w 0x7a428c901003d 0x23c400f485591fa 0x216646e801e90af 0x21a00fc8e9003d) (w 0x5404340138026 0x5e00b8086802b 0x10a043c891010d 0xb45dc40438052)) (q (w 0x1f6e01087da90b7 0xe2018c88f0061 0x225c40140398052 0x207e44c881e9007) (w 0x2082043c899010d 0x22a44114821916a 0x209e44e88269047 0x20d2415c8bd1055))) (q (q (w 0x22b442448359142 0x213e460884e9093 0x2152428c8c910a1 0x22e442b4855918a) (w 0x2166452885890af 0x27ba00fc8b1003d 0x1f241cd485d8a3e 0xbfc0e682d510cb)) (q (w 0x1a02436c29f06c6 0x2c8a437c6790492 0x18a43ac299060a 0x22062aa858b10de) (w 0x2522446c1bb142d 0xf432448918622 0x14944ac4899807e 0x15ac42b48b592a6))))) (q (q (q (q (w 0x149442b48cf9042 0x2356121867a91a3 0x22062f185891101 0x2366280814d09f5) (w 0x237646c859509f5 0x4a470c88d1291 0x6413b822b00a6 0x10e049804291cb)) (q (w 0x382474c6170c7d 0xf5c20948ed82ee 0x131c30d86f88827 0x1fc03d85ca91e3) (w 0x172404185c491eb 0x172604085ca8b8b 0x257247cc3730e4d 0xd0c57748fd9532))) (q (q (w 0x48a4f7c9b31203 0x1a144d94b2382e6 0x2fee1b387269773 0x12441fb48fd91fa) (w 0x15c2ca880e97fb 0x2f6433c4bff80b6 0x8a45ec867a9803 0x30160f186489807)) (q (w 0x301e13d827f0361 0x2682604c657128d 0x492605c9a90ad6 0x1a144b44c0d82e6) (w 0x1efc5238aee981f 0x304642a8859109e 0x24fa206c40d0db9 0x27aa609c6570a4a)))) (q (q (q (w 0xd0c1cd4c158452 0x124420c4c1786c6 0x15ac4cf4c19890e 0x86c33e4c1b934e) (w 0x307e14f82d4983b 0x30864d4859d1341 0x30842d185ad1331 0x21d61a088749843)) (q (w 0x308e49982fd1269 0x308c18183091291 0xc2c18389328607 0x309625d85129847) (w 0x309e4e687810189 0x24da614c7931399 0x295c43a4c2b8cae 0x30244da4a5786ce))) (q (q (w 0x263c2ce898c985b 0x30c632b8932985f 0x1372619c64f1359 0x30de2b98c35879e) (w 0x1fd61f5800b0fe9 0x1fd261cc03708ea 0x137458183cd0182 0x182c3048605006e)) (q (w 0x30ee1fe88828feb 0x30e261ec88317f5 0x1c2a61fc6050c16 0x4a40844c418622) (w 0x422621c157014a 0x83c3334c299852 0x269a107c7e7107e 0x267a41fc93f0cae))))))) (q (q (q (q (q (q (w 0xa641fe4c458cae 0x24ec32b8994988f 0x312e2a187089893 0x2562626c6571281) (w 0x2082627c9330cae 0x247400b8013002a 0x24404685de923b 0x31463c187688bbf)) (q (w 0xbba629c10713bd 0xc443864c559122 0x193c4d74c578a76 0x31c3a9878498b3) (w 0x317637a82ee98b7 0x1c8a62fc49307e9 0x1a5c1fe8c619106 0x1e0c3ca4c638c1a))) (q (q (w 0x27c0aa810b018e 0xb14192839d0252 0xa7c17f82d498cb 0x31a63b0888898cf) (w 0x31ae28e852312fd 0x31ac4c7851f1305 0x2a7654e885e98d7 0x1762636c1b90585)) (q (w 0x23cc4f3449d893a 0x130c3a84c6f9246 0x31ce32c897e98e3 0x127263ac6591301) (w 0x11b4213449d8ae6 0x15dc2b989e498ef 0x31e6402849e8ae7 0x21d263dc48d162d)))) (q (q (q (w 0x99c52d4c7d8f82 0xd9c1a08c6494b7 0x1f5444287c10532 0x319644487611106) (w 0xf263fc6571275 0xb12640c0170026 0xa641a28c838186 0x321e259877c990b)) (q (w 0x42c3cb87b70511 0x12cc28947b7813e 0x187410f867a9913 0x29ae53582c49917) (w 0x184e25b86130ef9 0xd041cd81f51445 0x1f04444876106ce 0x14ac3814c8d910a))) (q (q (w 0x12dc1e384dc991f 0x12e40608910878f 0x1d942b983c70ea2 0x28b43b88775139a) (w 0x12de295870310c2 0xc94648c1010abd 0x325630389b09927 0x214264bc6551271)) (q (w 0x2c0a64cc2ad055e 0xd8c4b648139026 0x32760d3822a9937 0x1d443b28573078d) (w 0x327e3b889cd0eea 0x4a43b887990305 0x584133847f1943 0xc8c3928727073a))))) (q (q (q (q (w 0x1f4c51487df064a 0xd9c14c87bd14ce 0x2692651c3050682 0x328c43a4ca58d2e) (w 0x328e49f891f11de 0x2842653c5a31911 0xf1c3a64a118c16 0x181c4ab43c78eca)) (q (w 0x1dc41e389cc9953 0x32ae3e0888c878f 0x286e2d98a1b1511 0x2952656c47d0a1d) (w 0x30426f4a558b66 0x1e443b24caf8972 0x32ce06082c89963 0x176a655ccab1109))) (q (q (w 0x195c47d4cb582b2 0x12fc0528512996f 0x32ee0da89de9973 0x26b2330c6610429) (w 0x12fc2894cbd8d2e 0x272438b4cbf813a 0x315e37d8c569393 0x145c28780a901ad)) (q (w 0x330e62880c69983 0x32ae1828cab14ed 0x228a3c1c783018d 0x5442a447388e6) (w 0x331e31582c8998b 0x20a2664c015104d 0x13fa2c0c5810eaa 0x16844e648298a76)))) (q (q (q (w 0x2940854ccb82ca 0x232c00540a582ba 0x2e21387ff009e 0x17940aeca850e4d) (w 0x2f12666c56b0b3e 0x1a2c4f24bc58aea 0x307c4a44ccf939a 0x5c00a883499a3)) (q (w 0x12ba669c9090026 0x29143d34cd588aa 0x1a3438b4cd79106 0x336e065815099b3) (w 0xc8a66ec5a317f5 0xd261a48717046a 0xb1a66fc20d0cf5 0x11444f24ce1836a))) (q (q (w 0x3396611870299c7 0x177a1a2c3451795 0x296a5e5c8690eb2 0xc9419180c102c2) (w 0xd1252dc299058a 0x4fc28143458532 0x2f2e5e5870299cf 0x1902674c1e70c91)) (q (w 0x5cc2b14ceb83ce 0x2ad60e38ab499db 0x1be2677c0d70a31 0x33ce1568cf18c3a) (w 0x17d267accdd107d 0x319267bc88514c6 0x133c2a38945060a 0x1ee267bccf519ee)))))) (q (q (q (q (q (w 0x96c14480c70f0e 0xb1411b8105020e 0x2b8419283230736 0xa6461183670682) (w 0x220c3ea88850f82 0x195c49e88890ec2 0x1e1e67a8cf7099e 0x168c3c38a571289)) (q (w 0x133415786f88f0f 0x24ec2958ce494af 0x33de4428a630cae 0x1e1c67b8c8d1289) (w 0x33dc4a2830519ea 0x1e1e41f8cf50f0e 0x15d46478a470bc9 0x33b6676855c991b))) (q (q (w 0x1be447884c90079 0x1bec32082e103ca 0x18143be42e18c2a 0x14ec37d8b4099eb) (w 0x33e61888be299ef 0x296267dc4b30a1d 0x14ec3874cfd8622 0x1792680c6fb19ff)) (q (w 0x2c942ec4d038ad6 0x12f42874d058bca 0x342654082c49a0f 0x32aa685ca810bc9) (w 0x29143e54cab86ce 0x319417b8cfe9a1b 0x333453b86fb099e 0x33723c3c78706ce)))) (q (q (q (w 0x15d42f288711452 0x1e1e65587871276 0x31960dd8cb31421 0x1982655c7c10589) (w 0x31f443b46618342 0x1e1c6514c7d8bca 0x302c26284fe8f0f 0x6b444c4ca38ace)) (q (w 0x185437c89c70cf6 0x32432789af0d4e 0x232429d8ca309f6 0x265c26286fb0ace) (w 0x1a0c60589a90aea 0x21f42f2871713de 0x26d41a3888d0f8e 0x1772446c9470cae))) (q (q (w 0xc1444649ef964a 0x313c446c787128e 0xed422b83d8964b 0xb840e38cd0989f) (w 0x296430a864105ee 0x193c4aa42e19142 0x328c35382e09947 0x1f341b38aef12ae)) (q (w 0x15d44a78343110a 0xb864418a450f4e 0xb84651c6591299 0xd9c4a989330e4e) (w 0x256c4a98b250b46 0x13c40442e1911a 0x2c9630683fc911b 0x32ce01b80330a29))))) (q (q (q (q (w 0x333604a80990bfd 0x1802668c6070ef1 0x333404a80990bc6 0x333629e87088bc7) (w 0x33761dc848b07e9 0x13fa67fca110ef1 0x2732687c4c50b06 0x20ec3dd4cff99fe)) (q (w 0x21f2688c4e11077 0x1f9c2a74d138fb2 0x1e440524d1590e2 0x58413389cc9a2f) (w 0x346e09785809a33 0x852632cc651399 0x322268ec1930462 0x12d42a84d1f8a42))) (q (q (w 0x348e2d787229a43 0x3496015802f0a09 0x1902693c8770bc9 0x16bc5444d298d4e) (w 0x5400b803a8b5f 0x34b602084169a57 0x34be16b826905b1 0x34c630b8619109d)) (q (w 0x34ce305829b07f9 0x2dca69ac35519b1 0x6dc4ee4b738c2a 0x182c14d877c93bb) (w 0x53c22c80629a6f 0x34e6377855f0aca 0x248400a801310ad 0x34f622283d09a77)))) (q (q (q (w 0x274a69fc6e70585 0x2d6e1b6829716b6 0x66613181990425 0xcf2131c6fb0a09) (w 0xd7a6a0c337048e 0x251a6a1c33d048e 0x351e4d78d458c9e 0x18026a4c4bb0ef9)) (q (w 0xecc1fb4d4b895a 0x353e08c85629a9b 0xb5c6a8c7d10dd5 0xf9c1f489ce9aa7) (w 0x17c02e86929aab 0x1a341a8871c9aaf 0x356e0b6818c9ab3 0x150c1898ac3104d))) (q (q (w 0x346aec0f701ea 0xac0148011001e 0x358624685629abf 0x20d26b1c77910e1) (w 0x44007800d15b2 0x2a7c39f88c89acb 0x15d46b288711452 0x1bc437b880f1162)) (q (w 0x357a6b3c8b9114a 0x277a075c0eb01e6 0x1372079c3cf0792 0x6ec1e682c31462) (w 0xc4c2a18827115a 0x3c006870b0e12 0xd3c14a86f10022 0x22946b3883505f2))))))))) (q (q (q (q (q (q (q (q (w 0x22e42ba851d0966 0x22c4006800f0022 0x28c637886f7101e 0xc441e68be31091) (w 0x1e9c43b8b6d09ba 0x4445885750de2 0xaac454800f001a 0x22c4259851d1462)) (q (w 0x22e437b86f1101e 0x166429d8b769463 0x15c02d86f10dee 0x1ad40434a319462) (w 0x3ec0b4818c9abf 0x15043844d6781fe 0x35ae3a28a309ad3 0x1c2258ecb1d0fc1))) (q (q (w 0x28c437885411ad6 0x1c36189870c9463 0x35ae304860b0e91 0x18fc32286b303d1) (w 0x357e35b8d5e9adb 0x20aa2f4c5e91ab5 0x2d7a6b7c6af0c96 0x3fc07d817d01a2)) (q (w 0x3d25afc02b0052 0xe746b8c0d102fa 0x21ac4ed876105ae 0x2d7c28d870310be) (w 0xa54015802906da 0x3c0068a3110aa 0x15241e34b5f8022 0x8dc133816114b6)))) (q (q (q (w 0x29741cd80c10326 0xc8c19287250e4e 0x1d8416282c3190a 0x28b453387d51452) (w 0x1c0c430885f10d6 0xa5444b888f0042 0x345188855060e 0x14841b38011001e)) (q (w 0x2d7c42c82ab1152 0x345188855060e 0x21521e3c011001e 0x3c0068a310a42) (w 0x166c68f45498022 0xba442f8739147a 0x5a406880e10e06 0xac01480ff01f6))) (q (q (w 0x3c0068a3110aa 0x17a439c4a5b8022 0x17a60be839d06c2 0xd8417482d71149) (w 0x34468f859b0e72 0x28f43b085e901ea 0x1c0c42f886b13b6 0xa5402b802b0052)) (q (w 0x3c0068a3110aa 0x21541838a5b0022 0xf1c46485491462 0x3c0068011106a) (w 0xf1e0b9833885d3 0x1484381454982f2 0x20d41a782e88bd3 0xba6008800f001a))))) (q (q (q (q (w 0x1c0a52dc4ad0835 0x2d7e1838b3d967a 0x140c2b38b770a36 0x1bc4017802b0dee) (w 0x3c0068a3110aa 0x20d4174801f0022 0xba6008800f001a 0x22b2642c6830db5)) (q (w 0x1c0c42a4d738caa 0x44007800d1462 0xff431284dc9aeb 0x195c4134625945a) (w 0x291431287149aef 0x14b629688ac8c4b 0x146c280841b1162 0x1bc4017802b0052))) (q (q (w 0x3451888550dee 0x21526bcc011001e 0x3c0068a311ade 0x2a9c4524d6f8022) (w 0x28a45a488230556 0x35bc464869510be 0x35be008800f001a 0x14ac42484ad1171)) (q (w 0x35e428088b10caa 0x35bc6bdcd750a36 0x1bdc378802f0056 0x3c0068a3110aa) (w 0x35be17482f70022 0x1bc4017802b1af5 0x3451888550dee 0xba417b8011001e)))) (q (q (q (w 0x35f61b682d49af7 0x190453d81c7114a 0x192c32b88bd113a 0x28c442a82950dea) (w 0x276c008800f001a 0xbdc6b78d7b10be 0x18944584d7f85d2 0x20845ff88cf0976)) (q (w 0x4414a86f70de2 0x3042467c00d001e 0x22a41a188731736 0x17040438b8104f2) (w 0x215437a88d1119e 0x1cd40bc82f71462 0xba46b7873705be 0x2184006800f0022))) (q (q (w 0x230216fcd7f1192 0x9e434083fd0c0e 0x2084043843d0976 0x218416f85b90b7a) (w 0x44007805b001a 0x1cd40bc82950dea 0x35bc6bf88c90e6e 0x159c59e42df9af6)) (q (w 0x7c5bb85030a36 0x20d44548307191a 0x1bc4017802b0556 0x22e451888550dee) (w 0x3400780110e86 0x203c00f42e985be 0x3c00685670aea 0x203e37b86f10022)))))) (q (q (q (q (q (w 0x3592454c2270cf5 0xb7c3a188b9101e 0x146c280801e901f 0xbc0158d75191e) (w 0x1d0c45c86f70de2 0xb7c17488a50602 0x3c0068a3110aa 0x291440742e98022)) (q (w 0x1c92174c2e910c2 0x1d1a1bbc377179e 0xba416f8a310b9e 0x215418388a0901f) (w 0x44007800d1462 0x22c4256852c9183 0x1c0c28d85011af2 0x1bdc378802f0056))) (q (q (w 0x3c0068a3110aa 0x203c45c88c10022 0xd9c15588228a5b 0x3454c872710b2) (w 0xba44648011001e 0x233e296885f1452 0x4d42be89e51a31 0x29741928323073a)) (q (w 0xd0c5a487a70692 0x225c447802106ce 0x9ac11f89e69463 0x15f43928a5d02ae) (w 0xb54161839d026a 0x2b644e9836d05ae 0xaac41a88a5069e 0x223c0108a311046)))) (q (q (q (w 0x3c0068295112e 0x230417488c90022 0x21843ea8a67148a 0x1d8442f89db1452) (w 0xba6467852d10d6 0x7c5bb85ef0a05 0x3440788b905d2 0xbc0158011001e)) (q (w 0xb7e16f86f70de2 0x21a174c34710e5 0x16e439c40878d8a 0x17be102889c8a5b) (w 0x203e09d81371605 0xe7409a81311605 0x112c585480f901e 0x4cc1cd444b8892))) (q (q (w 0xdd45e648c18742 0x233e3bc885e86eb 0x32d2518c0d50a25 0x2b744154b778b4a) (w 0x1f163e283369737 0x21ca212c3a90849 0x1df443f4bff8d0a 0x349437784fc90ff)) (q (w 0x323e29f8d72991b 0x2b0a1efc3df139d 0x32d6017802914b6 0x15441b08101066d) (w 0x140a68cc59f0e4e 0x2c3c28a4d65898a 0x1a6c3b84d6f8e06 0x35e613b86409aeb))))) (q (q (q (q (w 0x16526bdcd090e2d 0x16c2808d25098a 0x16e02b802f0056 0xcda692ca470f7d) (w 0xf243a84d7f86be 0xbc0158c8c9b03 0x1df431182c2991b 0xd3c56c88770f82)) (q (w 0x3fc0b480e09b07 0xac014800d01f6 0xa5c17c8d829b0b 0x12ec6468567114a) (w 0x14d464685831042 0x361e008800f001a 0x296e017802914b5 0x3c00686551092))) (q (q (w 0x3c00688550022 0xcdc4114d898022 0xb5c0ba83631b17 0x3406880e102de) (w 0xbe416f8011001e 0x2b926c6c8a5052e 0x3da572c2f906c6 0xf842874d8f82fa)) (q (w 0x297c1ce4d918b66 0x7cc2f74a5f8e06 0xa140e38029005a 0xd361a68c8283e7) (w 0xb5a0dcc1b91975 0xa5c17c836b01aa 0x21546478d889907 0x323e008800f001a)))) (q (q (q (w 0xe6a65dc22d0675 0x1f343f08d89869e 0xda414381cb05aa 0x209c452829705f2) (w 0x323c2a08d850626 0x364e008800f001a 0x15b42d6815d15b1 0x365e0f88d889b2b)) (q (w 0x1f343b082c305aa 0xbe444288890f82 0x36661a7836d052e 0xe743f086130d49) (w 0x34c07b874d02fa 0xa401082d71b1a 0xd3c14b82f90056 0x1cc42589cd0e4a))) (q (q (w 0xdb46cc8a5d06f2 0x7340e48897111e 0x36141898827114a 0x1ce008800f001a) (w 0x1f2c5338c6507f9 0x225c447834f0042 0x184c03982d48c27 0xd7c6cc8a5d06f2)) (q (w 0xbe402c805706da 0x22c425988a5052e 0x361418988271b0e 0x3c0068c8f0a82) (w 0x2c72039cd930022 0x159c2fd4379869e 0x3dc06888ed16ba 0xa41bc839d02fa))))))) (q (q (q (q (q (q (w 0x229414b82f90056 0x15046c28313104e 0x1d04008800f001a 0xd3c64780731192) (w 0xcdc2dc8c0c8c27 0xd841b188230e72 0x15c008800f001a 0xd7c30988a505be)) (q (w 0x23243a0805900ae 0xcf2039cc8f00e6 0xe42309c2270702 0x2cec3ef4b1d8502) (w 0x21e3618086981b 0x354a632c2270679 0x15d456c4c8f86c6 0x2b9419f8d8a9aa7))) (q (q (w 0x44007800d073a 0x361e45282f905be 0x3c19e86a90459 0x17ba6c5c2df00b2) (w 0xb41cd828503e2 0x71c43587610052 0xd8c42f89db183e 0xd044308a671446)) (q (w 0x17922f7c8a505f2 0x8c44ef4d938aea 0x67419183cb078a 0x1d844078b0b1446) (w 0x2db43e0877d0fa6 0x179443b887110fa 0x225c44780210aea 0x34c28e84b30682)))) (q (q (q (w 0xa5c17c8c1f05ae 0x150c45688a506c6 0x22e42f785f5118a 0x29146c9419d80e6) (w 0x1cc45c819d0f96 0x276c6c680f6833b 0x1c0c52f885f02fa 0xd8c17c802b0052)) (q (w 0xc5c1ac8341114a 0x2b92118c05900ae 0x2d741bc80d11b1e 0x231418988270aea) (w 0x14740ce8d850462 0xa4008800f001a 0x22e414b82f90056 0x676452836300e6))) (q (q (w 0xd6603986fb00b5 0xd6442a85250461 0x67400f80731172 0x8c60068011001e) (w 0x307c0f9c1f30735 0x217c43589db0ec2 0x146c29d88550e06 0xd040ce801f0462)) (q (w 0x44007800d06c6 0x7ca0cec8a505f2 0x276c16a886b0ec2 0x22e4292870310be) (w 0x229414b82f900e6 0x59c6c341f3869e 0x5f40c6816b0463 0x340f9885486b3))))) (q (q (q (q (w 0x35ca0f9c011001e 0x3c00688550a72 0x30405743798022 0xd2c11e82c2815f) (w 0x225c01085d30ae6 0xe9c0e783ea847b 0x1fcc057823d1616 0x16843c98775021a)) (q (w 0x322428a859d1996 0x225c447802105b2 0x21ac3b08a3d145a 0x12cc42f89db1906) (w 0x1c0c4308a67069a 0xa5c03988b90a4a 0x18e2057c8a505f2 0xeac3a6410d9756))) (q (q (w 0x223c010810d0c22 0x47c116833c821b 0x1cf404386c50d72 0x8f4585810d117a) (w 0x16742868ccb1042 0x44007800d0b36 0xb7c44b888f00b2 0x20f44308a67145a)) (q (w 0x1c0c435876110ce 0x191a086c3610a4a 0x15d42ec41cf83ba 0xbc01484150932) (w 0x6dc161402f9172 0x143c1ee802e847b 0x2bc06982d3021a 0x1d6451e819d1046)))) (q (q (q (w 0x22c4259885f10d2 0x3442a85250e06 0xa5c45c8011001e 0x15141fc88a505f2) (w 0xe6a017c07306f2 0x2be1a582c3046e 0x35541f287a503a5 0x8425b85a10a1e)) (q (w 0x217c51e8897111e 0x8de25985250e06 0x8dc0c8834f0585 0xb5c16a80d3015e) (w 0x320c4358761005e 0x22c41a6885f13b6 0x1c0c4308a6706f2 0x3c00688550a4a))) (q (q (w 0xa5c03988b90022 0x3622017c8a505f2 0xa5c01783691782 0x21ac3b0885f13b6) (w 0x215429282f90e06 0x22e4008800f001a 0x31b2017c073114a 0x35c468f42378696)) (q (w 0xac01485a1171e 0x1762169c4b30a4a 0x112c16a82d9021a 0x15cc4f280090392) (w 0x223c01089cd096e 0x3c0ce8823112e 0x1d64516800d0022 0x217c4ed8c8310d2)))))) (q (q (q (q (q (w 0x21845338237069a 0x1cc45c85250e06 0x43645282f9052e 0x4341b481cb05a9) (w 0xbc0f7831505a6 0x276c14b83791162 0x21a43ac885f147a 0x215429282f90e06)) (q (w 0x22e4008800f001a 0x3da017c8a500e6 0xa416b80d106b2 0xa5c17c80570056) (w 0x3632086c8a500e6 0x72602c805706be 0xbe4381885f13b6 0x22e442a88a50a4a))) (q (q (w 0x34008800f00e6 0x8de0b38d7e8397 0xd840e580f7031a 0x276c3b0802f021a) (w 0x1494381885f10d6 0x15c015802910aa 0x22e417c82df00b2 0x67441188a500e6)) (q (w 0xbe0068011001e 0x15c0c6816b046d 0x35720e5c2df00b2 0x72c01580290392) (w 0x3c0ce8823005e 0x726039800d0022 0x12cc043859b1735 0x22c445687370e72)))) (q (q (q (w 0x146c29d85430e0e 0xa407080f701ea 0x208c01781cb0056 0x34008800f033a) (w 0x7243e787e900e6 0x1ce40b98d7e810f 0xb7c02c80570e0e 0x5bc6c5873c8393)) (q (w 0x3c0ce882311da 0x21c040800d0022 0x3dc0e480f4846f 0x72c0158029046e) (w 0x3c0ce8823005e 0x21c039800d0022 0xe0c0708d5c810f 0x208c01781cb010e))) (q (q (w 0x44007800d033a 0xbe039802b0052 0x7ca043c3f91585 0xdb4043889d0626) (w 0x21e452802f1192 0xb42a182050629 0x21c456419d8052 0x9cc13e8087833a)) (q (w 0x3841c880f701ea 0xac014800d031a 0x676039802f00ae 0x5d407b808701e9) (w 0x6740b580290056 0x217c5148a9e810f 0x72e42a87030393 0x3404382930626))))) (q (q (q (q (w 0xbe402c8011001e 0x229401788c91172 0x146c07a808100e6 0xa4015817501ee) (w 0x1c0a02cc19d02d6 0xc4c3e8885510d6 0x1640e381e905aa 0x5ac07b80f50a36)) (q (w 0x340ce808102ea 0xac0148011001e 0x23241b6829705f2 0x2a7a02cc8a5005e) (w 0x72a043c7cd110a 0x44007800d01d6 0xbc46488a505f2 0x3ae28d80731172))) (q (q (w 0x3d40be82310319 0x276c3b082d701a2 0xac014885f10d6 0x1cc14b82f900ae) (w 0x229401788c906da 0x6441ef419d80b2 0x2a541618d910a1e 0x361c19f87e10f82)) (q (w 0x1ca44118bcf066e 0x3c010800d155e 0xb7c44b888f0022 0x22b428d80590b46) (w 0x14ec45884b30a86 0x22e40ce85f5118a 0x5f406982d51906 0x34407a818d02ce)))) (q (q (q (w 0xbc464836d05ae 0xa4452829705f2 0x1cc02b80eb0056 0x22243b08d868397) (w 0x5f40c681670396 0xa416b80d101ea 0xdb417c80570056 0x3ac01788c900b2)) (q (w 0x166452829700e6 0x3d44e6817d1555 0x1ca406880d513ca 0x32246c8849d015e) (w 0x1d643f08885101e 0x1f345168a670fd2 0x12cc02c87cb0f9e 0x14ec2a188b1115a))) (q (q (w 0x3ac0ce85f5118a 0xac01480210a36 0xa5c17c8897111e 0x23242d188a506da) (w 0x8603988b9005e 0xbc46480871149 0x22e202cc0731172 0xbc4648073153e)) (q (w 0x1d840864073914a 0x8402c80731112 0x229401788c906da 0x12d42b684de8043) (w 0xf3c62880c4805f 0x1ce2b6871880b3 0x209a010c0211141 0x3142714087996a)))))))) (q (q (q (q (q (q (q (w 0x16f439a40eb8792 0x67604e89de821b 0x72e15184b907f9 0xe6a0f9cd7710a9) (w 0x644161423184ba 0x9a4118419b8336 0x8de2b387148463 0x1c5c12eca450fbd)) (q (w 0x5640ad872684d3 0x1afc2e0873c82b7 0xd36259851485a7 0x195c44e81df040d) (w 0xa4016864b117a 0x1aac33c402d8042 0x17cc0c643598872 0x3fc07d8c8d02d2))) (q (q (w 0xac0148c570a76 0xbba1bcc02100ae 0x15c074818d02d6 0x144a074c02105be) (w 0x215216fc4bb0b3a 0x34007802d805a 0x16b439343ab8022 0xf961b889e687bf)) (q (w 0x294224ec37f0e6d 0xde41d544b78df6 0x329c6b885da86f3 0x1d6401580290b46) (w 0x2b6443b887b152a 0x20d41bc88b10aea 0xeae007800d0022 0x15c01580291acd)))) (q (q (q (w 0x1cfc6af849c80af 0x2db443b85e51046 0xf3406e85751716 0x150c07488ad01ea) (w 0x173c1d588c900ae 0xde4458802b0052 0x3400888350042 0x18ac4e94029801e)) (q (w 0xa45f788b88057 0xa601488b90e8a 0xb202bc5ad0a25 0x3c00680110052) (w 0xb634b87248053 0x2a2202bc4bb00ad 0x167428740e98b66 0xeae1f183798976))) (q (q (w 0xd2e1a581bd0595 0x22a224ec6cb0bf9 0x7ca25cc6150d7a 0x340148311061a) (w 0xa60108011001e 0x21520f9cd0b142d 0x3402d86fb11a2 0x16e28d8011001e)) (q (w 0x146c52d85271159 0x44014801f00b6 0x21a286c00d001e 0x143446284b7061e) (w 0x3c006801f00b6 0xa428d80210022 0x86188802080b7 0x146c01087450e21))))) (q (q (q (q (w 0xa428e88b90052 0x148402d402180b6 0x3401088550052 0xb1a006c011001e) (w 0x208a007c1b70536 0xa5c14c885913ee 0x3401e803b052a 0x145423d85128023)) (q (w 0x185435386428043 0xf401f864b1056 0xf244ee4029801a 0xd3c38e405b879e) (w 0x11ee2d185d8810f 0x1df2122c2450455 0x115c21e44b78c1a 0x151629c80f68a1b))) (q (q (w 0x1c8a2b9c53909f5 0x11941ec45ef8b5a 0x53c0a183388c87 0x18e00680628d97) (w 0x27aa3d2c00d17b1 0x3444c47f3801a 0xfe006803e911f 0x1fa01ec00d0079)) (q (w 0x3401d407f801a 0x1ee006807a8077 0x3002440c00d1101 0x3447a4897801a) (w 0x1f6006807c9133 0x300a44ec00d1829 0x3464048a1801a 0x22a60068d2a914b)))) (q (q (q (w 0x341a006c00d1a71 0x24c10248ad874e 0x15dc2ed48b1812e 0xbe416a48b98302) (w 0x1ff43cb48bd852e 0x358456a47fd884e 0x189c69f48c5898a 0x72c15087509193)) (q (w 0xfbc0f2803e8397 0x273247ac6410c7e 0x1c9452e815b04c2 0x174c2e88a5e93bb) (w 0x4c00b88588ba3 0x1df22e9c90d002a 0x15442a783210cc6 0x198e43887e710ee))) (q (q (w 0x17da4f5c1dd0c81 0x30a2511c4ad0a62 0x154c2a7815f025e 0x42415283fc94a3) (w 0x27343cb87511422 0x4ac136876b0eea 0x1c9c23c815f013e 0x1dae400854f1a42)) (q (w 0x18a52dc4c118e1 0xff252fc467029e 0xacc42c4aab8c4e 0x27a43f94aaf8562) (w 0x27a630e866b04a6 0x1c8c287847d07d5 0xc3c38543eb8b46 0x10646a6841a9587)))))) (q (q (q (q (q (w 0x824184890496bb 0x38440f81e519a6 0xbdc07e80ff0162 0x24c03b807500f2) (w 0x24825c7c097012a 0x2542cd85a30bf2 0x23d45ab4b9b8132 0x24c07b80c91402)) (q (w 0x1c8c3938695012a 0x28a451e851701a2 0xf6c5c7870310be 0x106420d83dd0766) (w 0x249404c809300aa 0x1d2c32586771736 0x3f405880e08e97 0xa6c6704b5781fe))) (q (q (w 0xa5c1a78d7a971f 0xc3405f8cd3121a 0x1d403c80fd01ee 0x2eae04a809300ee) (w 0x2f060ef830d0411 0x24225ecc0970126 0x3445ec890d16b6 0x195c4828b4d1756)) (q (w 0x192c492874b0e02 0x248429288728e03 0x1b843418743069e 0x26404b86af0dba) (w 0x1d403c82f719a6 0x1d2e380893100ee 0x254049807516ad 0x19da3a5c2cd0e96)))) (q (q (q (w 0x2dc37c46778c62 0x12ec61d83de816f 0x14c0e288b09757 0x190e1db86429163) (w 0x1c22600c3b707b1 0x4842b14c038dda 0x30a61db83da982b 0x1a4c3428b2f0db9)) (q (w 0x14c02a86151252 0x2e6c4f68099012e 0x24c449089150aea 0x30a439f87450836) (w 0x2640498055099e 0x1b1a4f6cc030ec6 0x1e4064881f0c3a 0x26404b807700a6))) (q (q (w 0xedc601873f09fe 0x1d8c4f6891909f6 0xede37680550de6 0x13fc1db80c91401) (w 0x1bb43b189ed1232 0xeec20a43b78de6 0x15457543bb962a 0x1b1e04c809700a6)) (q (w 0x18ec56b88b11209 0x185430c86c70c7a 0x19341dd89148d8f 0x15461486c7124a) (w 0x24921ddc0990126 0x2454600864d0d8e 0xedc02a83bb0a6e 0xeee403849e876f))))) (q (q (q (q (w 0x2bb2363c88d093d 0x1854349481f8c2a 0x2492349c05300aa 0x192c36e84190c76) (w 0x24b404c80970126 0xedc5a7488d876e 0x30a429887469163 0x2b1436e863b082a)) (q (w 0x249430a881f0d26 0x15432a864b122a 0x24b404c80970126 0x30a4588463b876e) (w 0x133c1db892d00aa 0x1a4c446481f8c76 0x13ec600864b124a 0x1bb402a881f1232))) (q (q (w 0x18ec1db892d0de6 0xede090833a80ab 0x15602a86771161 0x241231dc23b0735) (w 0x10ec2ae467794f6 0x207e1a187168d27 0x27341b786a10e49 0x2236466808901d2)) (q (w 0x2241b783711399 0x13344fd48b1919a 0x28f45148a5493db 0x280623f8cac93f7) (w 0x2b1a52ac4cb0df1 0x14fc48a8099012e 0x2b162f18541125a 0xb6a563cbd91209)))) (q (q (q (w 0x1d0c5624ad78602 0x2b142da8930958b 0x2b1e563890c95d7 0x148438187bf0616) (w 0x22145318ae31623 0x3f405880ce962b 0x254049805101fe 0x24146cc8a9880a3)) (q (w 0x1441888313121a 0x1dc03a807919a6 0x1d8c04c85f90b36 0x15042678ac51262) (w 0x2c543934051812a 0xdc4028892d15d6 0x24b204acac51262 0x2b1449880510e02))) (q (q (w 0x15f41e584dc8163 0x8ec3b083a28797 0xd442f4887310d6 0x2bae5ec89248ec7) (w 0xc04482890d0ca2 0x1d940c187630616 0x173c04488950f32 0x146c028892d012a)) (q (w 0x1d8e058853f122a 0xd444308a4519b1 0x24b4588875a962b 0x2c429f891500a2) (w 0xc2c1808ac68eb7 0x1c9449282610742 0x1e74458888d0306 0x2c543aa89e50ee2))))))) (q (q (q (q (q (q (w 0x233404488950ec6 0x27ec51480950b9e 0x24c4028892d10be 0x2c428d84b3158a) (w 0x1463ad886b0ec2 0xd4c04ac57f0e31 0x28b41e580508ec7 0x1d6c4308a450ec6)) (q (w 0x146c29f89150966 0x58c28940518162 0x14c457e40b18e4e 0x14448c85e30a66) (w 0x1d1432a892c8bc7 0x1d14496475b8bc6 0xd3c14b82c4911b 0x233609a839c9163))) (q (q (w 0x14c456287011261 0x14448c875b122a 0x1c3a028c5e3111a 0x1bec29b85e38626) (w 0x71c18982088e03 0x1f3404b8093117a 0xdb444289090eb7 0x24341b68725121a)) (q (w 0x2a9e553890c911b 0x2a9c4428a6313c1 0x2484446892d0602 0x2482446c90d00a2) (w 0x2a624f0c05113c2 0x7244f04aa78b3e 0x243402889210602 0x8240d181c48393)))) (q (q (q (w 0x68c1044ac58416 0x68e04b80930416 0x1d6c563c87713a5 0x2a34553475b86da) (w 0x1d6c4844afd8ad6 0x72449686dd0d06 0x26404b888d0d2a 0x193c49241c9921a)) (q (w 0x2c6c4e9475b8d4e 0xbfc0dd8297069e 0x2414341888d9212 0x1b72484c90d0392) (w 0x2234486475b8eb6 0x24a2446c1c9120a 0x242444686850eb6 0x7244828099012e))) (q (q (w 0x1d6e28e8ca68393 0x1bec48c8d5319a5 0x248403b807500f2 0x28a44e5407580a2) (w 0x144490807510e2 0x2bdc0d181c480eb 0x24943278905061e 0x2f8a029c1c900a6)) (q (w 0x196448a831100ea 0x7240298b07120a 0x192c575890480a7 0x724029892d0cae) (w 0x15432b867680a7 0x1de11c828880eb 0x14c34a80750391 0x1d64968ae3125a))))) (q (q (q (q (w 0x147448a8cfd1231 0x68e02889210a46 0x217448a854316b9 0x18c468089190aea) (w 0x168c04c809300f2 0x1d418880511242 0x2f0c38a40798392 0x168c25985750a1e)) (q (w 0x24c68089188127 0x1b7431f868307ba 0x248402a8099012e 0x24940d1831100a2) (w 0x14c34a807500f2 0xecc1ed40538392 0x1e6599872480eb 0xb6204bc01d07e9))) (q (q (w 0x2cdc4984099852e 0x97c14441a380a6 0xbb20e4c39d0746 0xd4c02c423983ae) (w 0x35640438b031716 0x291448c85750e3a 0x26c4308539145a 0xa44f0874b0a4a)) (q (w 0x24341f781d90602 0x2f645768b731566 0x249448a8905169a 0x225432586550cae) (w 0x14449080550112 0x14649680531262 0x13fa02ac2290cf5 0x1cfc0d140598a72)))) (q (q (q (w 0x146029893100a2 0x22f2029c1a903d1 0xd1c38b408986da 0x6a61fa89c48347) (w 0x35ea12fc5a71511 0xdfc1764677868e 0x15ac2ec474b8556 0xbe4590488d8b3e)) (q (w 0x2e2a482c34f112b 0xdcc60f49098aea 0x24562d0850e921b 0x29ba452c0151149) (w 0x32405e491980a2 0x25140ef89ac9243 0x24a60bb82f4924b 0x4c00b8015111d))) (q (q (w 0x24c6406892d80a2 0x1bb450184910c7d 0x4c00b882a938b 0x106a4f0c051002a) (w 0x34c2537c417090a 0x6941224ae38c2a 0x2bae13b8c9c848b 0x34f2330c2350cc1)) (q (w 0x1ae45f34aed8752 0x2c1e30c8c0495ef 0x30fa588c6b313d5 0xeb461c4b15875e) (w 0x2c6e45d8c6e875b 0x3552590c2f916b5 0x9402d4b2f806e 0x72e37381ca80b7)))))) (q (q (q (q (q (w 0x16462c8805f0b25 0x164e028813f00c5 0xcf23fac4b30fe9 0x1444524b378202) (w 0x105a5a6c27f114b 0x5d45024b4f8786 0x106422e83da96b7 0x14f4208445d882e)) (q (w 0x2f6636087369737 0x2f625f3c6bf0e69 0xa4c5f54bd9870a 0x69c0f54beb97f2) (w 0xd7a601c30f067a 0x89c3f94c058296 0x30a602886f10dda 0x166261cc1db05d9))) (q (q (w 0x15942ae814308c6 0x15b44cc4c3f86ba 0x22a25e2cbc5131e 0x1cd2628c0510026) (w 0x31b6028873916b6 0x1662637c0b50245 0xee41fb4c7180ba 0x50c0914c818822)) (q (w 0x1bbc644c5650aba 0x32760ba8388991b 0x24da470c8e11269 0x358c38a4ca78376) (w 0x2c2265ac4b3195b 0x116421f4b098a3a 0xfdc0b88b629997 0x1ce435786b5140a)))) (q (q (q (w 0x256c4a8873f1406 0x143c2cd85a30b3a 0x12cc3f486ef07ba 0x14437d894f0a3a) (w 0x252c14f894896c7 0x32b2670ccad19b3 0x15944a84cfd853e 0x1c6c192841d0a9a)) (q (w 0x211443887d71416 0xd0c3bb87790efa 0xe1c4a58949053e 0x334c342838302e2) (w 0x1abc35a8b2912ae 0x1a541b086ef1546 0x19344a6454d8502 0x341e32689548eef))) (q (q (w 0x1d145fc4d0b8d62 0x1934327894d1266 0x2cde59b894a9a57 0x334a695cd2b12a9) (w 0x34c624a85bf0d8a 0x34e656d86a712ad 0x34f619a831b1295 0x25442dd86b319a5)) (q (w 0x220c5228d390ada 0x34ac698895b0e46 0x1bec4a78695092a 0x11e41084d2b8b36) (w 0x1c9c391854f04da 0x2baa698ca290fce 0x1b6c33d83370486 0x1c540398683067e))))) (q (q (w 0x1bb432e8d3110e2 0x1c426a6c56d0de2 0x146c1678d539122 0x28a428785190e4e) (w 0x32b443b8871152a 0x255c303868515b6 0x54c0bc81731a9a 0x235c4a885cd0ada)) (q (w 0x1bec4a784b3120e 0x328a6a6c71f0b36 0x9c449986e1095a 0x35342dd8cd31622) (w 0x190431f83dd0922 0x34ac37686310e8a 0x1947 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,17613853160288775911932482322849480708),(6,74054897792156997778620560),(7,1387139475112747028),(8,9408713264989821378611),(9,927837191354343568),(10,927837191689978000),(11,927848737300267152),(15,954869784503271508),(16,1540279456575905814),(20,1058452575932792953),(21,25501802533),(22,1720444883825385534),(23,1531273906991308820),(24,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,13423149193),(39,15089778950057228369924),(40,145),(41,819753550150434983),(42,8781713157805590405283),(43,1540300897656700950),(44,9003002017000365564052),(45,210470662604424519479910858758),(49,112161730035856),(57,208913316880444),(58,116561924382917),(59,1369127825113989160),(60,572017631990104124),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,208914457788469),(68,1396185707164639270),(73,4685959436814202347590),(74,208912914022429),(75,113263121064099),(76,11437233557519181594646),(82,1270064574820999191),(87,96725429042773705840017453),(88,115465033918152339146555423),(91,1099002567986438291),(98,1243022086335799314),(99,1243039678521843730),(103,116558702747794),(107,1252030385236402194),(112,100066162565266),(116,210015244574799),(117,6896702635951683641014817969635346),(121,1724175665335251888982071854546948),(134,1153061708313141455),(173,210015244001311),(174,209465488687166),(193,1297089471455674396),(198,123156108132508),(204,1342104577746755623),(205,11363464596172608692259),(206,12629004707939542162535598595466379268),(209,208914457518133),(212,69823804938917638978216099),(220,12629004730224578821920678820347691012),(223,10773132750418941878306),(225,11275640994),(226,11544076450),(228,96725281459813916304801824),(229,1032561981787847661557481783300),(231,1071983718196175017),(232,68312389428000567644946627),(233,10847144907794660253730),(244,819750800968704162),(245,1035923583082487970),(246,1035927981531652258),(249,414363605069635620),(263,37726237701609613682603340368872850858710633857028),(264,274854729019061305799199555590),(280,1441184869865873447),(283,25503178860),(284,7010591510958326489251),(286,11363464596172608782371),(290,102266259726501),(302,3121473),(303,1720444883556900943),(305,9187469459386929807508),(308,21542830140),(324,1369121227842879528),(325,188421),(329,97318457409704),(340,118779101842672837326028818),(346,73752813870671884918734994),(361,1148547112294277310),(367,1540284404982284310),(368,139653010489403),(372,4464598502979939008565),(385,100066833408057),(418,11363613216609780801565),(420,14020939660391073857581),(421,1387139475112828948),(422,1540279456777158678),(428,1062978719844098255),(429,1548474),(430,14228742341),(442,1720444883153936415),(443,115463853326510728799469615),(444,1540284404982284358),(453,139650796044470),(454,119853277765684),(469,12618036870511374041161),(470,30830375736082308503060484),(472,128451984265228652957433923),(475,8080520683831013228691),(477,1765455589385273416),(478,70730351792736862132076698),(483,8228103644170304176287),(485,12544182333624451440713),(488,11953868503918762827842),(492,112163609419970),(493,116561924366530),(495,210015244476478),(498,21103076649220552562976365720838914052),(501,63477574189989474574855169383470792770),(506,113263121064130),(507,126457663250626),(509,106389051217826614434390085),(510,229254751731762),(518,8781713147908308115632),(521,65289853509026811628535944),(530,12175256455500821782597),(549,1531272257522507853),(553,128452353245149422426865732),(558,7969948313477736579208),(560,140753461944496),(568,210015244394575),(569,819721658540924933),(573,12987079838376689074256),(576,126941269766614630185648198),(590,77380071066480321991770272),(591,1513254010252525640),(599,1008921229322191048),(603,1896074273907949618),(604,1062978720179380399),(646,981897982089142466),(662,1153061707440677054),(674,7859218286896368222344),(676,1004406083547381919),(678,631424684707796029351909802036),(697,9003002017000365564100),(704,1947341606001797778061369811271684),(712,123160135155924),(713,112161730027669),(725,1540287703517167695),(727,1720444883556851791),(738,139653010940122),(740,1144037465621381295),(744,36573585139585928240005176),(745,927841590474686518),(751,1585320401457315857),(753,136905573990569),(754,208913383776309),(756,206716306890808),(759,210015244632155),(762,206716306989109),(777,9408897926320587399322),(786,15384998937023700680754),(797,11806407133622383869997),(801,130307363242181),(816,1342132618984276011),(817,7727872914022241862903317165236283),(827,3984762463089160765460),(841,8670969634721743126723),(867,200569863221943472370722406404),(869,995399983804268701),(885,237501088940082),(896,136903493492905),(902,1153058410180837545),(932,14351864145614343290884),(933,1148520721666203814),(934,14499438098204019703812),(935,118780098034396914232901636),(936,14647012050793696116740),(937,14794586003383372529668),(938,14794631044877875544068),(939,15089787958356128956422),(940,3514721),(941,1540300898059329558),(942,3481897),(943,1071986469458731210),(944,3547457),(945,25502064669),(946,14315015698961427202052),(947,517250301465871964495960927378990243561476),(948,14610163604140780027908),(949,312071340344536793053234263152011549192619384494931972),(950,14942204997467551956996),(951,126034132625999394608021571),(952,14351918195407746891782),(953,116561655308372),(954,14610172612439680614406),(955,13422616628),(956,227055728476210),(957,1531277205526192133),(958,231453774987314),(960,3219733),(961,1787975233433673746),(963,1008898684031033397),(964,3186967),(966,3252503),(968,3186971),(969,3219739),(975,3219749),(976,3252517),(977,3186983),(978,130307899752592),(979,25502122043),(980,3186987),(981,3219755),(987,1825538196356770724629394328084501),(989,235302065684530),(991,206716306915383),(992,3449141),(994,14020381282764743458908),(995,3547445),(996,2629943),(998,3449143),(1000,3547447),(1001,3383611),(1002,3416379),(1004,3547451),(1005,106663500726277),(1010,1950092727538876448),(1011,3383643),(1012,3514711),(1013,3514715),(1015,3252549),(1016,3187015),(1017,589330491430527478378198810768),(1018,6896264405177887310378793408307204),(1019,3187019),(1020,3219787),(1022,10441334570166161858626),(1024,3416411),(1025,106663500726289),(1030,1071983720075485385),(1031,102770500979814154577051677),(1032,267424670415232505818739146772),(1033,227807566732758231721431154708),(1035,12654903335411828588576),(1037,3615985225196060065842),(1039,25502253115),(1040,981891382267494490),(1041,873800593164091450),(1043,873790697559441448),(1044,9187577547977010069652),(1045,1035934577795940454),(1046,11363464596172608708628),(1049,14130642861308592717856),(1050,106663500726324),(1051,3416421),(1052,3449189),(1053,187473309876274),(1054,3481959),(1055,136354475606112),(1056,3416427),(1058,3481963),(1059,3187055),(1060,900826588974825544),(1063,1053948976305422442),(1064,1144020968852832382),(1065,11437247068867953836070),(1066,1116999371088609400),(1067,1008912980031717472),(1068,873798394140835894),(1069,1400997),(1070,463922444840378441),(1073,25300926556),(1074,1400653572999675952),(1078,3800299527601094262825),(1079,1071985919098699949),(1081,544994934445801528),(1082,169328750534697),(1087,3984938123267783753778),(1088,71939757254721205549359317),(1094,12987079838376621965392),(1095,8781690634857503539346),(1096,136901613240372),(1098,1387141674270367780),(1099,8781708649256549843088),(1100,9371954918369550155922),(1102,589330491430527478378198753424),(1104,71939757254701410447229072),(1106,113261375971486),(1108,7600842271575050961040),(1110,1540282755513360451),(1112,1387139475247112212),(1114,136354474958900),(1116,12986944728738332057629),(1118,1396149973036736550),(1120,1441185969377509405),(1122,990912328840634522),(1124,11363685296194319745077),(1126,11806335076028345942045),(1127,207264519176242),(1128,8265015132419829735513),(1130,8781713157805590323373),(1132,9002984002601856041117),(1134,604182447060917304153515589828),(1136,11364014096900201840694),(1138,7600896321918478827667),(1140,130857387475139),(1142,122607761547410),(1144,1099007515990450354),(1146,8781690634857973473426),(1148,1720444882952609847),(1150,1720477324451766366),(1152,25502244923),(1154,169328482099236),(1156,186923486978116),(1158,11437553315291949621286),(1160,36573400640615597048528916),(1162,12618009843965203439686),(1164,113262516822174),(1166,981897980142665818),(1168,7859258829188887658643),(1170,9150409311109021220904),(1172,8228103641420921094303),(1174,8781690634858308944030),(1176,8781690634857973399710),(1243,136354475966553),(1244,12214804537),(1245,900819989153128502),(1246,123158725075033),(1247,819747499278802998),(1248,905324691513983140),(1249,1040440377856123049),(1250,9408961008605234782415),(1251,1071986469458452675),(1252,23958749244),(1253,210015244632161),(1254,14462598659850004201478),(1255,1582191371073917402547305542893572),(1256,9039890998249018392771),(1257,25502253109),(1258,4685968441262798757943),(1259,9408897944465281007823),(1260,12433456811741953523718),(1261,3383607),(1262,970660447901263577446470516742),(1263,1541626551262151142884897198227460),(1264,1035941175671111782),(1265,1062978719374139562),(1266,14499483139698522718212),(1267,1582216129875072045039775274549252),(1268,39383146244045170677085402582375227536),(1269,1071983720075223209),(1270,999920078253678739),(1271,14056855885013754445856),(1272,1153061708111864030),(1273,1099007517198532786),(1274,8781708649257825312970),(1275,9408681751339450286230),(1276,3481957),(1277,1860056470998630479),(1278,421967250374600801396880600083942023938052),(1279,1103486374928408746),(1280,1540292101362303055),(1281,140204444598494),(1282,1076469725167599760),(1283,3121515),(1284,60480320782389),(1285,199018987479114),(1286,129208120066218),(1287,1071985917487964323),(1288,1769969080590188548),(1289,1148554810553540792),(1290,71032730839608607928459434),(1291,1387141124581662756),(1292,136905574064344),(1293,4685936913867860467782),(1294,1387139475112869893),(1295,1387141124581662725),(1296,9445746397715199762592),(1297,9445746397716005167305),(1298,1153058410180911317),(1299,208913719582780),(1300,3383679),(1301,4686017990756787748920),(1302,3416405),(1303,13909259411126936551492),(1304,12617996333166321131551),(1305,228706539470904),(1306,169882667384888),(1307,14130620340011451170884),(1308,15436029957),(1309,8670969634171383210138),(1310,3383639),(1311,127008760971375),(1312,170982179012664),(1313,8053252101),(1314,3416445),(1315,3121529),(1316,140754603008190),(1317,28413151358216850119376916),(1318,169881123831858),(1319,186922882998277),(1320,3858156880637391879129872562009310750438457350),(1321,227057674731582),(1322,1099002568590778546),(1323,1099002568590680211),(1324,136903493492920),(1325,14647124667723489001476),(1326,210015244378174),(1327,1067474620406661264),(1328,628931273101677823104461815962),(1329,3449209),(1330,13208440772759499882534),(1331,3416373),(1332,235303609237560),(1333,11843079942089057124372),(1334,1153061706232570032),(1335,972891332455989384),(1336,14130642861308324216864),(1337,1153061707843354831),(1338,1873530434093449248),(1339,210015244525630),(1340,1148521271623344282),(1341,1071983720075288745),(1342,130857387704359),(1343,3121493),(1344,3121461),(1345,20737392700),(1346,3137917),(1347,1121530462130856105),(1348,1720444883556876367),(1349,8080529691030267969683),(1350,25703579740),(1351,1558298803558899738),(1352,11584834533905645584410),(1353,210019539738721),(1354,3449175),(1355,38386973864501524937883710),(1356,210015244501047),(1357,208913719582773),(1358,1697908742471434310),(1359,210015244525623),(1360,227057674756158),(1361,140204444573918),(1362,130857386663975),(1363,1720444883154198583),(1364,210022760964158),(1365,1878060973500547109),(1366,15704367109),(1367,873801144262352950),(1368,11437733460926311882802),(1369,140203236540582),(1370,1071983720074371111),(1371,140753327751343),(1372,109962437910600),(1373,13423149159),(1374,1013428676904665224),(1375,186925097590789),(1376,15436677288),(1377,1153058410180567209),(1378,828759100003524744),(1379,28186607669),(1380,1153048512159940783),(1381,121510263562434),(1382,130307833176236),(1383,1071983720075223203),(1384,15503581347),(1385,8523224525002375504008),(1386,999920078253891738),(1387,11437526295343385591830),(1388,25502122037),(1389,25502244956),(1390,12618036868861905223753),(1391,210022760964193),(1392,1387175209643450404),(1393,127008827916394),(1394,1441184320042999840),(1395,25502244917),(1396,11437260579666835972118),(1397,102266125508775),(1398,1459212463790161989),(1399,25502244924),(1400,1724210337328127398455371941068804),(1401,14351940706808008589316),(1402,206720602153048),(1403,1148547113099509926),(1404,73753109108662251763941538),(1405,579423041849166354041907200154),(1406,572016532814258231),(1407,127006882062499),(1408,8781690634857772146851),(1409,1531274456747122708),(1410,9187302805307043135638),(1411,1071983718196175011),(1412,12986944727639021756496),(1413,1531274456747122756),(1414,12544200349672429731913),(1415,3088727),(1416,127008761045161),(1417,3137847),(1418,3652793136153727483908),(1419,128656686538949),(1420,72241988714110318246510746),(1421,569483248557709473859642834972),(1422,1144045709810909342),(1423,106389051217826615440957501),(1424,572016529995374614),(1425,1004404981955256466),(1426,1878059875398467634),(1427,3579091739248066789408),(1428,15705358435),(1429,209465488818270),(1430,572017633064108124),(1431,255037108223340089959562477572),(1432,9003029036947855589558),(1433,25703448636),(1434,3394471156330082484265),(1435,7010564482205682663451),(1436,140754200461525),(1437,27985150005),(1438,544986138352746549),(1439,17181909205),(1440,136905573990583),(1441,71335294326897291684176051),(1442,14056914439506498437162),(1443,70730351788226115544768659),(1444,210015244632123),(1445,1071983720075174051),(1446,131405465313438),(1447,972888033719287877),(1448,140754603008222),(1449,837767947586076827),(1450,193134968324319695793813585926),(1451,7969822202240259309704),(1452,70730351788226115544473747),(1453,1076469725167542416),(1454,8486475165788941131912),(1455,66526628216885),(1456,572007733902352406),(1457,15828427946253540401204),(1458,9150512897751291920504),(1459,188574767890526),(1460,102266795630643),(1461,140754200461481),(1462,3449173),(1463,1099002567986733239),(1464,1153061707239055519),(1465,15772475590),(1466,12544222869869992517705),(1467,12986944727638820249631),(1468,140204444647640),(1469,1153061706299465897),(1470,126458065911892),(1471,1153061708312830127),(1472,140754602647727),(1473,1396148323836420134),(1474,1396148323769196582),(1475,1067476271016558792),(1476,128655343566909),(1477,1531277205794627652),(1478,1144036913717919918),(1479,11363446580124026429460),(1480,1062959476578468016),(1481,210015244238879),(1482,1891565176118509597),(1483,1040435979809480854),(1484,8523251547150365376681),(1485,9187491972986214858948),(1486,126458065264724),(1487,1071985919098724554),(1488,119860995194963),(1489,954873080286339156),(1490,8670825501939333480611),(1491,200569863221943473470368251910),(1492,1720444883825385566),(1493,572011034853228594),(1494,1071983720075436227),(1495,972891882211803305),(1496,208914457829467),(1497,1121506819476553878),(1498,855787295844130979),(1499,7416419872882147115156),(1500,139653681234029),(1501,14228349077),(1502,140754200109240),(1503,11363865418738669363250),(1504,1040432131049070728),(1505,3121495),(1506,123159933780061),(1507,1540282755714842694),(1508,1540300897656700998),(1509,4464548966684518973457),(1510,1720444883153960991),(1511,11437481256048577101871),(1512,981901275522916436),(1513,208913383727133),(1514,208913719271453),(1515,1067481766225600674),(1516,1153061708111470767),(1517,8228103644170304241823),(1518,905324691983769766),(1519,15532428756830967447588),(1520,7969898764534040232084),(1521,136905573867704),(1522,972891882211819689),(1523,1153061708111790287),(1524,1062978720179642575),(1525,77380439938301504385302700),(1526,8781713157805590667471),(1527,140754200305848),(1528,8670969634721743126735),(1529,13758865564),(1530,123160135106749),(1531,8523251548799699968169),(1532,140754200109225),(1533,210015244501051),(1534,126458804101314),(1535,544994384689987640),(1536,124808261599429),(1537,41376886793488085464959554867162308762),(1538,12684984469),(1539,8818561578617231671459),(1540,139649252049017),(1541,1144037465285181533),(1542,21542699061),(1543,128655075156022),(1544,614088988804152516958413848636),(1545,123156577591385),(1546,8117553796212875288723),(1547,1441184320110125104),(1548,1004421478052601992),(1549,1117015867520909405),(1550,8781713157803979694253),(1551,11437260581316170539046),(1552,139653010899039),(1553,11275280441),(1554,1540282755714842646),(1555,1582156708752669828941468838002694),(1556,9039976582034362949807),(1557,102265856663610),(1558,139654621102206),(1559,1008926177526276180),(1560,11275280436),(1561,136354877866025),(1562,12544200349672429731917),(1563,12544222867670566584397),(1564,7010591510958326538409),(1565,210563054059570),(1566,228706942173243),(1567,8265141264549907415237),(1568,140754200461495),(1569,1270046982970499095),(1570,136354072313897),(1571,1878054926186668085),(1572,136353670299732),(1573,140754200461513),(1574,126455112474726),(1575,13624737989),(1576,113261375897751),(1577,123875410563966681466545386598760192196612),(1578,75262642858015274165518388),(1579,140754200207543),(1580,139653412798505),(1581,207993875130472236912331505668),(1582,1022421581367271574),(1583,131405062922434),(1584,228706942304350),(1585,4685954936513512489010),(1586,8670825501388973662362),(1587,11437260581316103315494),(1588,3137857),(1589,123159531028569),(1590,1153061707239186583),(1591,837756402579759255),(1592,1008927826794610861),(1593,116561655005225),(1594,119860189937705),(1595,12175328514744127152194),(1596,1747441190875791432),(1597,128657827389637),(1598,50581494734889),(1599,116559507824724),(1600,69521204558143005887373508),(1601,170427993727007),(1602,140753461706861),(1603,231453775011890),(1604,67103463608383188885553298),(1605,1071986469458256035),(1606,74054897792164145543757970),(1607,29621708112329671178600470),(1608,999920078253867035),(1609,6369226327423067920460392142692402),(1610,136355146301539),(1611,109962438058024),(1612,1144020970262388862),(1613,1144014369366466619),(1614,860289795624386711),(1615,254427066361588396300845661517396213053130167845699588),(1616,237708063293524588113007083526),(1617,75264672216062007752777780),(1618,8634085102639039438944),(1619,837761893560393765),(1620,15704285236),(1621,15532428756830967447572),(1622,486442642000461874),(1623,12544200349672429494291),(1624,10441199443482421362692),(1625,188022394601479),(1626,486442642000486450),(1627,16643334151),(1628,1540282755513016339),(1629,579412764798963876194101248154),(1630,9150620958301275152491),(1631,1540282755512967187),(1632,103373414390142525130588190),(1633,207996897813956154959459385348),(1634,614080526323379183558149144696),(1635,11363685274753373192212),(1636,510089935508051612032952303656),(1637,1053963822665654466),(1638,1153058410180911305),(1639,2210975779348430969703239660912644),(1640,227056332455986),(1641,113261375897652),(1642,1008921229322182856),(1643,25703448635),(1644,102266795622451),(1645,66498779238544706291056787),(1646,13624737991),(1647,1071986469458690091),(1648,56221765713365728901087284),(1649,118780983586204341577580548),(1650,206719461302360),(1651,73752592523266994365243547),(1652,8781690634857772146863),(1653,1071983720075288751),(1654,990912328639266975),(1655,846835010684020544272014229522),(1656,1099007515788984483),(1657,1099007515789025443),(1658,231454110531634),(1659,16711852215),(1660,136905573867703),(1661,1540282755513491526),(1662,3984938123267783745591),(1663,68623058633117540774133881577303752708),(1664,16711852216),(1665,1711421190822125621),(1666,29319919527920164481228853),(1667,15435636788),(1668,14056689230934203318292),(1669,131405531652148),(1670,3121463),(1671,9003024538297440051348),(1672,29621929590366440528429076),(1673,3121467),(1674,14056842373115293614154),(1675,1751949734949642263),(1676,63477654977974575030106340879084773458),(1677,1947341606001797778061369744162820),(1678,1342130966160039973),(1679,1540297599323119638),(1680,12765570287955625025562),(1681,1720444884026613839),(1682,209465085984823),(1683,230903616331829),(1684,129208120262822),(1685,9187582062022803316788),(1686,972888033719779497),(1687,11437233557518980341782),(1688,562167573798011413349219853654847337398278),(1689,229253677752355),(1690,25501802541),(1691,231452701007907),(1692,1711499265543209012),(1693,8265069193209423577184),(1694,470474041009772927748726480939),(1695,11363640238757300838436),(1696,855786745484386458),(1697,7010614031155486490778),(1698,139649252048999),(1699,139653413142654),(1700,231453775061042),(1701,9445746396616225005728),(1703,8117553796212875288733),(1704,170980635459634),(1705,1153058408300462132),(1707,15906717853),(1708,25502122029),(1709,123160268906652),(1713,209463542431794),(1714,9003002020299101733012),(1715,8265114223706931101832),(1716,140754200461537),(1717,1751954682080706564),(1718,8523413684433464918178),(1719,4464508427689594912790),(1722,963155738054457713162245505030),(1724,1071983720075223211),(1725,3984766966688788135956),(1726,11437553313642615029798),(1728,119989023854011543407607812),(1729,414376249453355058),(1732,1441185969377550384),(1737,1711421190419472437),(1738,572007186159878197),(1739,96716353217666192903561253),(1740,1724948479962685481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2268766 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207a6a6c4ad0eed 0x220c4a58d55948a 0x1a5c1af8723066a 0x1a0c37889571aae) (w 0x357e5428bfa9abb 0x30a44a58d61903e 0xa3436c86831aba 0x252a6aec27304de)) (q (w 0x297c1908d71866e 0x1f9c30087270aa2 0x2534438853d1452 0x15b442e8715195a) (w 0x5b42dd817312a2 0x1a0c30284b30de2 0x1d146a686e1049e 0x166c6958ca312aa))) (q (q (w 0x35ce02886fb129e 0x1c44100864f1265 0x21744a6853d0832 0x12442db89510ada) (w 0x35de2cd8d4d0e8a 0x35dc66981791ae5 0x35343708d5d0db2 0x25543a286fb129e)) (q (w 0x328e2cd8d2b1946 0x153c4ab841d0d01 0x21c43be87e70c0e 0x25243d3829f10ee) (w 0x9e41c2856d1296 0x1cdc66989510702 0x1d042de85bf0b72 0x166c6958ca312b6)))) (q (q (q (w 0x1bec4a784b30dda 0x1a0c33d89569947 0x220c522871515b6 0x1bb41b082790e4e) (w 0x19ec13786da9a57 0x1c5456d868312ae 0x1bec4a7856d0dda 0x41c5088cac9a9b)) (q (w 0x19e44a586830642 0x227c46b86ed1852 0x41e37d894f0ada 0x25544a58d790679) (w 0x41c4ab86970cc6 0x1074080815f139a 0x1c8c2a7855108f2 0x21c451487e70e4e))) (q (q (w 0x1bb42b68d2b1a9a 0x1bec4a788d70de2 0x1462083c259120e 0x79c1ee8949059e) (w 0x1a5c4aa86410c7e 0x2a5451487270e46 0x2b6c656887710e2 0x12cc37686070d0a)) (q (w 0x252a190c6fb129e 0x335c331cc2917f6 0xc844ab8c291296 0x337c19343219a56) (w 0x207c1b383430d06 0x4043768c291296 0x254419085670abe 0x328c39a895b020e))))) (q (q (q (q (w 0x1bbc37d894f0966 0xc9e44187d5148a 0x48403189e900f9 0x14421d84330232) (w 0x27a440f894a93d3 0xc9c13c867b0d06 0x1bc43768883148a 0xc842b3855f0aba)) (q (w 0x1cd44ad810712a2 0x1bec4a784b31946 0xd8433143278dde 0x1cd44ad83270e4e) (w 0x19044aa43279946 0x210450586970cc7 0xd8448c87271106 0x83469e4a118dda))) (q (q (w 0x21045778669067e 0x2214441877d148a 0x34ae34286070de2 0xee41388461087d) (w 0x1a5c4aa863f0c82 0x255c5088d2b0e46 0x159c2ae841d064e 0x1bb408389510642)) (q (w 0x1bec4a784b30dde 0x214651873512b6 0xee431f8d06820f 0x1184256843f129a) (w 0x21437682710dc2 0x15fc1a889e48643 0x21e438a8aef0afa 0x255434b8a0b108a)))) (q (q (q (w 0x227c37683210c82 0x16d44e686fb129e 0x41c2d988d7120e 0x964651873512b6) (w 0xc8620e89570d0a 0xc7c109446192a6 0xc7e3338725033e 0x79c12a833519b1)) (q (w 0x255432086db04ee 0x28a4146831f0d2e 0x21e4438822f108a 0x161456d8cad00c6) (w 0x15743d585670b0e 0x16b42da8951139a 0x1bb412c81070b66 0x241c46b86f10dde))) (q (q (w 0x181c37d894f0966 0x328c39b895b0d0a 0x146c6a9410780a2 0xa943a683c909ba) (w 0x227c46b829f054e 0x147c4a64a118966 0x26c05088f51606 0x23d637d894f0dda)) (q (w 0x106c38880f10bfd 0xf0c4a6853d095a 0xaa40ca862f0cb2 0x252453d893311ea) (w 0x2db450888390dda 0x12cc6568adb10ee 0x1a5c4aa86070d0a 0x253c651873512b6)))))) (q (q (q (q (q (w 0x47c00a41958df6 0x25342b281e907e2 0x6fc28f895103de 0x18bc26e841d0846) (w 0x1d3410983c90cd2 0x65416682a30542 0x1e7c3d58a111296 0x1a7444f88d70dde)) (q (w 0x1a5c4aa86410c7e 0x1bb4651873512b6 0x1bec4a784b3195a 0x2db441c86070d0a) (w 0x2b6c43c884510ee 0x58c28c42a980a2 0x1d323cfc5b50e4e 0xa8c150804b01d6))) (q (q (w 0x27343c081950552 0x21dc5b68a950f3e 0x227c46b8adb195a 0x1bec4a784b3120e) (w 0x1a6c34e86850c0e 0x2554376863f07ba 0x328c39a895b0d2e 0x12a429e85f681d7)) (q (w 0x122c1dc843f07ea 0x159c2b689510aba 0x1a5c4aa863f01d6 0x1bec4a786ef0dda) (w 0x328c39a895b12ae 0x1fc10e8062832b 0x118466984350856 0x47c08c8121066a)))) (q (q (q (w 0x2bbc19f83191296 0x210c422877d10f2 0x1bc43928a0b06c2 0x1cd44ad85cf0966) (w 0x10742af86070cba 0x253c2b689510aba 0x159c3778ca30df6 0x20423042a980a2)) (q (w 0x25442ae82a9032a 0x253c37785670ada 0x197465185cf0df6 0x9f41908106832b) (w 0x3ac4aa80810c82 0x1cd44ad86ed0d2e 0x3ae0ca865d1946 0x161418f822f00c5))) (q (q (w 0x27342ae87ab0b0e 0x16d420e826512a2 0x282c33385b30b5a 0x211407587230e4a) (w 0x65456d8cad10f2 0x12cc48388d70dde 0x1cd44ad86fb129e 0x14434286071946)) (q (w 0x1d943d4821281d7 0x99c0cf831b0466 0x157420e86691416 0x15f42b6857f12a2) (w 0x210438a8aef0ace 0x2214441877d148a 0x1bbc303868501d6 0x253c2598907113e))))) (q (q (q (q (w 0x2552075cca30df6 0x94419a41078c7e 0x27a433d8281180e 0x334c0318835044a) (w 0x1bb421c84330876 0x48408c811f0de2 0x280c4ad419580a2 0x1bb408389570d2e)) (q (w 0x15b42ae8950820f 0x1bec4a786ef0ace 0x18fc2488918833f 0x8ce0bc86ed0c82) (w 0x282a154cca312a5 0x2cac56d431b883a 0x253c2ba82a8863f 0x2cdc69042a98df6))) (q (q (w 0x235c37887e7041e 0x1a143038907113e 0x253c25a82a90b36 0x1a5418f420f8df6) (w 0x1186154859b0643 0x19a6154859b063d 0x254c38a8b6310f5 0x18fc15486851946)) (q (w 0x1a5c4aa86ed08c2 0x3aa230c95b0cd2 0x28a45a446698e8a 0x2b6c19a88711296) (w 0x1b8c2b38acd04aa 0x1bc4256853d0bee 0x1d14230895b0cba 0xa0435989550eee)))) (q (q (q (w 0x19a434a827504f6 0x21c45148ade8cd3 0x19a44a985750e2a 0x1a144ad86fb129e) (w 0x1e7e34b89ca8eef 0x15d438a88711452 0x1bec4a7866912a6 0x18fa3d4c95b0d0a)) (q (w 0x2552421c6ed16c6 0x1c5443d88430f52 0x253c33489530aea 0x19a63bb86850df6) (w 0x1c5443b8b6d1715 0x25341e686850aea 0xc7a3bbc6fb129e 0x2b6a3d4c56d0b5a))) (q (q (w 0x10742b38a0b140e 0x23d637785650abe 0x2d244f4ca85103d 0x23d408f894b140f) (w 0x1a5466987a912a2 0x256c34280eb1a16 0x1bec4a7866908c2 0x25343bb89530e8a)) (q (w 0x1c941b688908cd3 0x159c56d88711452 0x3ac38885f70d2a 0x11843a284ad0a7a) (w 0x41a075c95b0cd2 0xc7c049869507ba 0x254c2ba85a30a3a 0x253c4ad846101d6))))))) (q (q (q (q (q (q (w 0x3ae342865d0df6 0x280c39c84b30a99 0x3ac39f86fb129e 0x11862a18410820f) (w 0x93c6ab806308ca 0x2174370894d0db2 0x124424389c512aa 0xaa42cd873f0cba)) (q (w 0x3ac08386fb129e 0xe14670454d80a2 0x1534334ccd31702 0x1a14303873702f2) (w 0x3ac08382a90e7e 0x153637d894f0966 0x2114107820d0ccd 0x1a14303887910e2))) (q (q (w 0x170c4a887330d2a 0x3ac24a86b719a6 0x170c4a88bb1020e 0x153424a86b719a6) (w 0x41c65189530d0a 0x8cc68340eb81d6 0x334a083c73f0e6e 0x19e433d848d04f2)) (q (w 0x5e407589570dda 0x1cfc0428bea841f 0x1a0c34884b30cd2 0x1814083894d041e) (w 0x1cdc0bc823312aa 0x255c37d894f0e7e 0x309a083c2a901d6 0x32fc0b1826d0262)))) (q (q (q (w 0x1d6c4e58a770bb6 0x28a44fd87591606 0x21c443d8b6d152a 0x254c38a851d10ee) (w 0x253c46b84b31946 0xaa42cd89070df6 0x80a2a6c10712b6 0x328c17086db0e0a)) (q (w 0x9dc13782271296 0x1a0c33d885b020e 0x3ac4ab86ed0a9a 0x1e9c19f8d708407) (w 0x2a644418a450e32 0x1c1417789490cd3 0x256c154859b0de2 0x5cc0bb820f020e))) (q (q (w 0x19e4246820319a6 0x3ac4ab854d0d06 0x28a454c47778dda 0xcfc38c87a990e2) (w 0xaa42cd86f1066e 0x5cc107810712b6 0x19e4246820319a6 0x3ac4ab854d0d06)) (q (w 0x335c47c48f58dda 0xaa42cd88f51296 0xa4a083c10712b6 0xc3c36d88f58486) (w 0x1ddc083894905de 0x12341018cd302ee 0x1a0c33c867b041e 0x255c37886ed0a9a))))) (q (q (q (q (w 0x5e462a410781d6 0x1bc43568cd302ee 0x41c24a80eb12ae 0x1ea438a4203859a) (w 0x1aa4334895a841f 0x166c37882031292 0x334c0b981790552 0x125407589570d5a)) (q (w 0xb844a54107820e 0x4745cb807a8407 0x25442af843b02de 0x1bbc2b3856d033e) (w 0x3ac4ab86fb129e 0x36403d42a9820e 0x19a62418cd48a9b 0x2f823bbc55f12a1))) (q (q (w 0x10e44a847a98626 0x1bec4a7856d033e 0x23e608380eb12ae 0x1ab4355818919a5) (w 0x17fc0a487a50db2 0x253429e84ad0bee 0x255c4a987451a0e 0x2716028810701d6)) (q (w 0x4dc1f4868d0d8d 0x1c5438c847b079e 0x1d645858b030a1e 0x221c5b68a95148a) (w 0x147425988851106 0xf3e2ba85a310ba 0x19e44a58195066d 0x1a0c19f831912a2)))) (q (q (q (w 0x1c5438c83c90ed6 0xff418ccb0b1606 0x1bc43768a2d148a 0x15d4259860511ae) (w 0x29dc1b0851d0b46 0x25541e789cb0d2a 0x1bec4a7889f120e 0x41c551895b138a)) (q (w 0x1c52363c0eb12ae 0x127c345844b14fe 0x11ec5bb87571012 0x3a435086c7105e) (w 0x21741e78a771396 0x27142ba85a30a3a 0x1bec4a788d712aa 0x2a8c4ad8907113e))) (q (q (w 0x112e0758957020e 0x1bc437683190c49 0x1a9c483889f11ae 0x1c8c40c8a45145a) (w 0x2a54442872706c2 0x1bec4a784b30a1e 0x256c2258b7307ba 0x3ac4ab81071546)) (q (w 0x65415488fc8633 0x1d14193855f19a6 0x67c47c895312a2 0xc642b385750ada) (w 0x2a54442872706c2 0xf7435386ef0a1e 0x253c259844b16e6 0x41c551895b0df6)))))) (q (q (q (q (q (w 0x17fa0cfc0eb12ae 0x12b466982a98312 0x25343a2832707e2 0x146c28e851f12a6) (w 0x41c37d894f033e 0x3ac4ab8b730d4e 0x5d405e419f8896 0x340a683370633)) (q (w 0x1ec03181950abe 0x90c575843d19a6 0xee422a8277034e 0x1bbc33c867b0db6) (w 0x1a9c32081070de2 0x255c5b984850dda 0xc9e028844b01d6 0x1c544a9884310f5))) (q (q (w 0x112c35385670b0e 0x3ac4ab87a50d06 0x2b4441a46c780a2 0x157c089811719a6) (w 0x1bbc1dc843d0d8e 0x112c5b98485020e 0x3ac4ab868f0f4a 0x16b44a846c780a2)) (q (w 0x2bac66981110aca 0x1e943638a0d04ee 0x1bbc24283270d22 0x2dcc0838aa312b6) (w 0x3ac4ab86a70c82 0x1440cf86ed0896 0x1b1e2d18952864f 0x2544089855f0b0e)))) (q (q (q (w 0x2a8c4ad86ef0b5a 0x1b643d2819f020e 0x255c22586a7064e 0x2c2a404c05101d6) (w 0xf3428f887716da 0xfc447c894d0e2a 0x1a0c138880919a6 0x253c19386d90dc2)) (q (w 0x1a9c3208b730df6 0x1bb422580eb12ae 0xc9c3a286c6864f 0x41c551895b033e) (w 0x2532075c0eb12ae 0x19544ac41078caa 0x192c4aa419f81d6 0x3ac3258958864f))) (q (q (w 0x192c11989548897 0x1cd2363c0eb12b2 0x18fc19348098d6a 0x210e07589590dda) (w 0x3ac4ac83f1064d 0x3ac4ac8843020e 0x15ac08087769087 0x1f543d383250ace)) (q (w 0x1dde1a186ef148a 0x1ddc43088b50e05 0x25244a58301053e 0x3ac4ac83850702) (w 0x22d247cc95306c2 0x210c66949c581d6 0x210e39a874311f2 0xc04381877710c1))))) (q (q (q (q (w 0xe1c4a58949053e 0x254c4e288430706 0x3ac4ac87350e86 0x2714519484386c2) (w 0x3ac4ac85cf0eee 0x12b44a64777853e 0x1efc28d86510bfe 0x1d942a58d1691f3)) (q (w 0xc9416b8451025e 0x276c3d3881f0692 0x217c52287d5164a 0x1ddc4a988f910c2) (w 0x25241a1829f0602 0xe0c0b583871296 0x1cbc4ab895519a6 0xa0435486af0d6a))) (q (q (w 0x2564483889f1086 0x334a3bbc36101d6 0x1b1a421c387070a 0xc9a363c7770e66) (w 0xc04611894914f6 0x3ac4ac87030dda 0x256418089488eef 0x27162598a9691f3)) (q (w 0x334c0bc81710abd 0x159c2b586b112a2 0x291414086ef1a72 0x1a542d187291106) (w 0x2846363895b06c2 0x159c29884ad0bf1 0x195469c86fd129a 0x5e40b580eb12b2)))) (q (q (q (w 0x291414086b119a6 0x28444a987251106 0x256c1b0869512aa 0x1ddc225c44b0d8e) (w 0x284634b89568eef 0x255402083f10831 0x128c32b864b1266 0x146c293894d116a)) (q (w 0x2a5e07589590eee 0x13e40ba816b01ed 0x104588841b19a6 0x192c4998955095a) (w 0x22d4290894f0cae 0x25643bb851b0dda 0x253254bca9701d6 0x25643bb8a970a4e))) (q (q (w 0x2a4c4ad477781d6 0x1ddc42f8a290d8e 0x1bc408c833a952f 0x2cae07586fc95bf) (w 0x2caa554c3611551 0x2cde54b89530a62 0x256c1b0859b0e4d 0x1ddc42f8a290d8e)) (q (w 0x10425b1c6ef0abe 0x2c5c21f84ad0772 0xd0c4a54b7788b6 0x1a0c38b8b77032a) (w 0x157459b8861148a 0x2d8c39386ef0b36 0x2a5c4a98b2b0b06 0x256c1b083df12a2)))))))) (q (q (q (q (q (q (q (w 0x1ddc42f8a290d8e 0x255c0168662832b 0x246413c81950cf6 0x160c5b1817119a6) (w 0x2a5c4a9844b1656 0xd8437683df12a2 0x217c51486c712b6 0x67c4a641958eee)) (q (w 0x15b438a4195832a 0x112e245863e833f 0x1bb456d85670aba 0x6544308a450dde) (w 0x2554393859b0d2a 0x217c5148725005a 0x1b1c4ad83610eee 0x2a5e1ef89508cc7))) (q (q (w 0x217c51483610cc6 0x198e363895b0eee 0x255c33c8439152d 0x1a540ca86ed0cc6) (w 0x217c51483610e4a 0x198e363895b0eee 0x217c514836107bd 0x2cae3bb86c712b6)) (q (w 0x1bbc5958bf112a1 0xd84393859b032a 0x1c542b3885f1452 0x1b1c4ad86630d06) (w 0x2cae3bb8861148a 0x255434a86ed0c7d 0x1c945958957005a 0xd843bb885f1452)))) (q (q (q (w 0x2a5a595c6c712b6 0x159c595848b0aba 0x166c33186830e2a 0x256c1b086ef0e4e) (w 0x28a44308a450d8e 0x6560ca877710be 0x1cf2331c16f18dd 0x44c2af46c78d8a)) (q (w 0x14421980630b0e 0x7421b822c8eef 0x122c1dc843c952f 0x187413c822a9657) (w 0x208a59bc6790cfa 0x14400a8013002e 0x2dde2c4856296c7 0x18a5f5c52315b9))) (q (q (w 0x1636028858d0b1e 0x1914474827f03d1 0x5e45ed4c078dea 0x309e0a1866297b7) (w 0xbc43228b5b0c81 0x5c6644b5b80a2 0x1b2424e4c5580a2 0x31be2ba8ada893b)) (q (w 0xbd212ec25d103d 0x2d92651c737169a 0x2d9602885c10b86 0x331602880171989) (w 0x1442c5858900c5 0x5401f86469993 0x1444528013002e 0x335e1f8864699ab))))) (q (q (q (q (w 0x233c2f44ce18d62 0x14403148cf8966 0x28160288a0480c7 0x1fca3d2c0510f49) (w 0x14400b47f380a2 0x4e0288012802f 0x225a00ac0510029 0x14444e489780a2)) (q (w 0x228602888a0913b 0x32454c0511151 0x14452f400d80a2 0x297e3258c4c80a3) (w 0x18ea626c0c900b1 0x2974108463b8482 0x124432442118e4a 0x341e37986c30e7a))) (q (q (w 0x2d12685c0dd18a1 0x2d163038aef0d0a 0x1cda68bc30d0e95 0x89400a4d218d8a) (w 0x190462f8644844b 0x21d43028a4c98bf 0x4e4228819c949b 0x274c05782c50336)) (q (w 0x1d8416a82d715b2 0x22243e087cd148a 0xa5c39288851106 0x2de20cec34f05f2) (w 0x4d46714d2b8a6e 0x274c56c823b13ba 0x21dc4428d89073a 0x67211dc34f0fc2)))) (q (q (q (w 0x6761b686370c1e 0x157408c843300c5 0x27762628ad50c6f 0x176a31bc6370abd) (w 0x1d642f48a77072e 0x21c443d8a631452 0x338e2ba85a310ee 0xe4c1cc883314ed)) (q (w 0x2c7c53b43938b46 0x217c4348a290eb2 0x338c38c83930bd2 0xe4e29285a30aea) (w 0x3142419c1df05e1 0x2c7e5c087370d6a 0x206a671c69d1ae9 0x16ec3bb4d398966))) (q (q (w 0x34f61bf873c8eef 0x2ec26a6c48507e9 0x185c01d4d53948a 0x2bbc4c34d5d8c32) (w 0xc942b38c909ae3 0x1e843b44c918f4e 0x1b6412782928f43 0x5c4284d738dc2)) (q (w 0x9cc36f4d758026 0x35e65a686449aef 0x19e26bfc34f0739 0x3741794d858876) (w 0x335e3618cd69b0f 0x5a6c5c3ef1385 0x4226c6c385070e 0x344c1924d8f8f22)))))) (q (q (q (q (q (w 0x36461a381a31a27 0x8b264bc657192d 0xaac19e8bdb048e 0x16fc39e424782e6) (w 0x185c42c4d9b870e 0x4146294d9d8c32 0x314e35c873c820b 0x12ec2ce85250a1d)) (q (w 0x28862568a209b3f 0x2fc28d8a350589 0x158a51ac50309f6 0x368626288c5162e) (w 0x1a4a6bac0151ae9 0x15b44cd46938996 0x5bc05a80e09b47 0x5d40b7833c9b4b))) (q (q (w 0x18c21988969b4f 0x26a429289b49b53 0x36b62d189a69b57 0x36be4d48909132d) (w 0x36c64d4851d132d 0x268a6d9c6190df1 0x32f44d84db58b46 0x36de2598970997b)) (q (w 0x36e64c9860d1321 0x3ec07e8145019d 0x2a4614c8a90819f 0x26f44c48523134d) (w 0x4fe09f81229b77 0x36f61c383850029 0x36fe0bc81710ac1 0x370614082790cf5)))) (q (q (q (w 0x26446e1c64f1275 0xe041c180149b8b 0x372611181b09b8f 0x26ba6e5c34f10e5) (w 0x1f26e6c98b0c9a 0x4fa6e7c4cb099a 0x133403f413f8166 0x17042ae8dd18996)) (q (w 0xc1c17c896a9ba7 0x375e1d983f49bab 0x252a508ca1112a9 0xed403f4ca7994e) (w 0x2141c44dd9962e 0x287e50f88a69bb7 0x3fe07b82e501fd 0x25ec4ac82990649))) (q (q (w 0x149c290897e9bbb 0x364614c8d909bbf 0x37864c58651135d 0x123460ac4cd1829) (w 0x37642ae4de38026 0x307459b4dd993da 0x5c40914de58502 0x2c5c2b24de78286)) (q (w 0x15926f4c08302e2 0xabc03f4deb9bce 0xa046bb4ded855a 0x37be2c380629aef) (w 0x37aa6f8c2e112f9 0x37ae265801b0876 0x26926f4c1791bd1 0x88433f4df38b46))))) (q (q (q (q (w 0xdec1558cba9beb 0x1c6456d8b889977 0x37de2c18aca9713 0x25e26fcc0130245) (w 0xb44d24dfb86ce 0x118c2ae4dfd94ee 0x25121eccc4f07b2 0xbd26ffc9890cb2)) (q (w 0x22a600988a9114a 0x29da700c173027d 0x33626fdc9a51bf6 0x322c03d4b6996d2) (w 0x1574700856299b3 0x380e06d803a9c03 0x33640314e0585ea 0x19fa66cc113023a))) (q (q (w 0x19ea703c61d043e 0xca2704c61d044a 0xdb44ae4e0b868e 0x383e2478b169c1b) (w 0x1922708c4f31595 0xbb2709c6c503ba 0x385e0ed8e15861a 0x86c33d48a99152)) (q (w 0x6342a24e198d82 0x387632589e09c37 0x387e27f86f10179 0x223a710c5751345) (w 0x25aa711c92d160e 0xd8c4b04e25853e 0x6fe3d081be9c4f 0x25fa3d0c5df123d)))) (q (q (q (w 0x38a64c8898f17d6 0x18a715ca1d113d 0x4c08b8e2d9c32 0xc9413282149c5f) (w 0x2fec6ba42158652 0xc1c4ad4e3196c6 0x38d62d189749c67 0x25d271bc0cd09fd)) (q (w 0x265a71ccb491396 0x37844da4e3b8966 0x36b66d689b49bc3 0x25c271ec36712ed) (w 0x39064ba8e3f8aea 0xea64dcc9b12f9 0x31441794e43816a 0xd9c4b74e45914a))) (q (q (w 0xbb407182f49c8f 0xd0c1a7894a81c7 0xd0c56c894a9c93 0x7345c24e4b8e32) (w 0x2e166af87a6839b 0x14b26afca2d1615 0x33b45a9452d8e82 0xbba5a9c6f70ac6)) (q (w 0x38844c84e4d8622 0x250443a89549c9f 0x2c5c041813e9ca3 0x394e2628e011b42) (w 0xbb2589cb1305b9 0x2142e44e5583ce 0x395e3548da88b93 0x5272cc5271309))))))) (q (q (q (q (q (q (w 0x16ec2b04dc99b92 0x195c4a14e5b823e 0xf3c4e54e5d9362 0x15d44c94e5f8d2e) (w 0x398e114833c9cc3 0x1922732c36d12cd 0xcf2324c491092a 0xbcc42c4e67823e)) (q (w 0xec01e82f705fa 0x39a61b6896885e7 0x378a735c1d50505 0x170c15981210c26) (w 0x398e1588e629cdb 0x2e025d2c2b11749 0x2a644b44e6f8e7e 0x262432689ac9ce3))) (q (q (w 0x2b762598adc9ce7 0x25aa73ac1db0505 0x9c412b4e7786da 0x253c0dd893a9cf3) (w 0x39f634289789cf7 0x39fe39186971ce1 0x3a062e08e6f002d 0x3a0e4c386591285)) (q (w 0x2582730ce611349 0xcf2742c9650aea 0x39e2743c2b1043a 0x7344af4e7984ee) (w 0x3a264b78939130a 0x326a745cad912ad 0x39e40f54e8d86ce 0x3a3e1a789589cf3)))) (q (q (q (w 0x1592748cadb1355 0x3a4e2658017023e 0x2c6a74ac25106bd 0x1846384e9793f6) (w 0x3a6621a801698e3 0x332221ac43500fd 0x1ab46144e9b9a82 0x16146f74c299b82)) (q (w 0x2abe1558aae9bdf 0x212274ec2f510b1 0x5400b80130a4e 0x3a860098cc49d3f) (w 0xcda4e8c9d100fd 0x1bc46a086f1001a 0x53c22c8598801b 0xcdc2b28cc91bde))) (q (q (w 0x3a8e09089ed1a82 0x157408c842f00c5 0x1c92752c4cb0abe 0xacc1db4ea7951a) (w 0xa0c08f8014876f 0x37ca754c2b1067a 0x28a45298db5005a 0xdf41bd801494a7)) (q (w 0x3aae2e088089be7 0x2784662865318a9 0x10d621a8dd2998b 0x33161c083831989) (w 0x3ab64bf85751305 0xd7a757cbc315b1 0x10fc60a4eb18232 0xe040098cc49d67))))) (q (q (q (q (w 0x332456a4cc58706 0x39de73b89b49d6b 0xc8a75bc6710675 0x159275cc3470532) (w 0xc6c2ae41438286 0x255218dcadb0ace 0x291418d4ae795ce 0x160c511431b9082)) (q (w 0xf963b183e49d77 0x1c6204ac3570129 0x21845228353119a 0x1c62466c86b0ec2) (w 0x27344f2857b06a6 0x1c5a75ec5a70b52 0x247a75fc68d06a2 0x3b063d089170a56))) (q (q (w 0xe82761c01318a9 0x11a2762c08d011e 0x10cc25483d70b12 0x33244ee44698d1e) (w 0x127c0bf85dc93bb 0xdbc1f24ec7939a 0x3b2643b823b07cb 0x2272765c2b31d45)) (q (w 0x361244ec61d0562 0x361644e88550c36 0x3b3608f8d411d69 0x1592403c8071d8d) (w 0xc640094ec78232 0x215a18cc2b31d46 0x25da751c01f0aea 0x10ec4374ecf8f4e)))) (q (q (q (w 0x1ab400a4ed18c36 0x25d42f289529da7 0x543568e089dab 0x10fa76bc61d06b2) (w 0x30c5784ed980fe 0x2752272c4e509ba 0x1a2c38a49d58d2a 0xb042704af18af2)) (q (w 0x10ec6648d4e8583 0x361442a86910f4a 0x8e26a7c89d098a 0x2342f04239855a) (w 0x168c4c145e18122 0x25d414c89529b0b 0xd04183839a9db7 0x1e943568c1c9dbb))) (q (q (w 0x34ee00b8d3a983b 0xcd276fc4b312c1 0xa643bc4ee18432 0x3b9613c83369dc7) (w 0x2b7e3788adf0232 0x3b5a773c2b10675 0xd940854ee98f4a 0x1bb461443298652)) (q (w 0x30a605180c686cb 0x268a775c2fd15d1 0x21bc4ee4eed8a4a 0x3bc618389549ddf) (w 0x1fa02cc4c500b1 0x311c6304ef38242 0x9dc0d381ec98c3 0xc041b589fc9deb)))))) (q (q (q (q (q (w 0x3bde7008d6493fb 0x16a77cc1570305 0x33402c405b8182 0x3bf6009801e9df7) (w 0x3bfe1c18dc7002e 0x36f2780c7a71045 0x3c026dec7371d56 0x3152780c013002e)) (q (w 0x1f262ac0130cae 0x3982781c381113a 0x24065c48e411202 0x2bea782c3850e6d) (w 0x3b8a57dcdf9002e 0x25fc4a68f078966 0x3c2e43a893a9e13 0x328a74dc5571d35))) (q (q (w 0x2c7e155837f163e 0x207c191868319bd 0x328e1a18a450faa 0xe1c1c28eab1d41) (w 0x3c3e0e6896a9e1b 0x26c4788c6a90e69 0xa7c3be887715de 0x3c361a18f0d12d6)) (q (w 0x3bba789c7a506b1 0x50c4eb4eef8872 0x3a6a0a1c4391e26 0x353c7368f158566) (w 0x353e5b286b70702 0x4fa736c5571a81 0x3c5e56a8d6502e2 0x3c66669834716c5)))) (q (q (q (w 0x37e278dc4590ac9 0x3b3a0b3c167027a 0x3b2a6fcc9911c42 0xe0c03d8ecb899a) (w 0x3c3e78789ac9d9f 0x21ba4fac43313e9 0x38bc03e4f1d8872 0x11642af4e099c12)) (q (w 0x2d6605a8b590aca 0x2fb2717c18b0bf1 0xd8c2e94bed8d7e 0x29665880a49e3f) (w 0x25a26edc0831bb5 0x123c21f4f218602 0x24ec78389329e47 0x3c1e4a089430c1a))) (q (q (w 0x344a792cae112ad 0xa7c1a1881f06c6 0x32d62ba8cb49a27 0x159202dc0c300b5) (w 0x265a613c55d184e 0x2172793c9930d2e 0x1a5c71c4f298b46 0x39047944f2b9bf6)) (q (w 0x3cb64b8896f12ea 0x36167568d851709 0x3cbe4cb83cd1315 0x21a798c64d12dd) (w 0x219445e4f3390ee 0x3cd6327893e90cb 0x269279bc64f126d 0x137279cc9930eb6))))) (q (q (q (q (w 0xb844bb483b9076 0x3cf632c89469e77 0x3c8c2b24f3f9316 0x25f27a0c01b099a) (w 0xf3c54f4f439e5a 0x26bc6da8b849e8b 0x168c5c24f4792ee 0x36127a5c9971e93)) (q (w 0xf3441d4d858c9a 0x3d3671d898b0c0a 0x25f44ae8f4512e9 0x3d3e453890f12e2) (w 0x3d3c7a8c31305c1 0x159c3858f471882 0x3d4e1708f369e9f 0x3d367a58d851e99))) (q (q (w 0x3cb27aac29917f2 0x3d567aa897d17f2 0x3b5430284b31ac5 0x3d5476ac98f1db6) (w 0x146c07585671ea6 0x25c27aac5671e8e 0xc4c7a94f4b9e96 0xc4c79d4f538e22)) (q (w 0x3d3c7aa87111ea6 0x256c794894c9e77 0x159c7a58f4d0532 0x150c7a185430a36) (w 0x82c00e81c49e53 0x105c25286d707ee 0x1c3a7a1c0410836 0x2d0447e4f4f9ea2)))) (q (q (q (w 0x243c4be85a3079e 0x159c7a58f4f114e 0x31ac7a64f4f9e52 0x3d0e17082991e86) (w 0x32bc7a6cb2f0a1d 0xdc45b68a951a6e 0x1c8c53b88770d42 0x14742d183cf1c96)) (q (w 0x229c487897d1b6e 0x30fc7a18f4b9e96 0x3d3c377870501d6 0x3cec63885671e52) (w 0x3ca62b38f468e0b 0x159c79487051da9 0x36166c28f2c8e0b 0x18146b14ed58a86))) (q (q (w 0x256c14c857515b2 0x3ca64be89971c76 0x1df43ea84b11925 0x181453b88851106) (w 0x253c14c834306ce 0x19ea649cf2912e2 0xfdc10684110da2 0x40421c82991c16)) (q (w 0x15747a586950d26 0x38e4795855f187e 0x1f4c37686ef01d6 0x3614438870f1452) (w 0x1c4464985751c96 0x1f4e3828f291daa 0x36165fd8c471105 0x393c7a34ed58966))))))))) (q (q (q (q (q (q (q (q (w 0x333a3e9c7d31e53 0x1d8c75f86a10b6a 0x38e40748bfb13a6 0x311c3be888310ee) (w 0x22dc25989531db6 0x25d44c7891f11de 0x1f4c4d189a90c0a 0x1f4e655823a81d3)) (q (w 0xc4c1708f4b0405 0x8ea101cc930aea 0x254c76d8c478efa 0x26a430283670966) (w 0x23bc48f898f12ea 0x1c147948203116e 0x157a074c0e905ee 0x3c8c02f84590246))) (q (q (w 0x1bbc0098017191a 0x1c1650589928407 0x21e43be88450966 0x10744808c8d90ee) (w 0x5c41c3856516d2 0x3aac39c86ef0406 0x1a545518b290e7e 0x324e0748a030d6e)) (q (w 0x5c420e84b10ac9 0x2da41c48c8d0efa 0x2ca4480831110ee 0x324c38586951546) (w 0x1cfc39c8a030d6e 0x35440e640e981d2 0x3cc44bb4c8d853e 0xd2468d83249927)))) (q (q (q (w 0x333e3268f089957 0x3a45f7c74517dd 0x10641d98df69a37 0x28842fb80f10836) (w 0x2b046a8c745095a 0x3a468d85410626 0x24dc32c896e81d3 0xf7424c84109a37)) (q (w 0x14f46a887109bef 0x376c39e4d518e8a 0x38ec25b89b29e13 0x21dc4388a291e56) (w 0x3c8e1898710896f 0x3c8a794c5411681 0x150c3d44f2b8a82 0x2bce25f8af28f53))) (q (q (w 0xff2796c48b0831 0x358c7254f319652 0x3d0e52385f49e77 0x25ea7a3c09f0429) (w 0x1a843944f4f8c96 0x5fc2ed4f5186de 0x17547a64f538b4a 0x23c1d145d582fe)) (q (w 0x358c2f24f4d811a 0x1427aac2990aea 0xed4286405184aa 0x109622284248a1b) (w 0x34aa54bc085152d 0xc5c7464d2b8df6 0x228630e88a09d1b 0x2e6a184c309171d))))) (q (q (q (q (w 0x13145bb4b8f895a 0x2486264892096ef 0x2c021d5c5230755 0x13246264b018c32) (w 0x31366f586929737 0x382a6f1cde313d9 0x1b047814deb8532 0x2b7628f8adc9c17)) (q (w 0x3bea60ec05d1839 0xa6433b4efb8b16 0x2c262b48b088cef 0x3722603c01d180d) (w 0x132470f4dc98562 0x394e27a8e529c3f 0x91a0a1c5c10285 0xfa450d42478102))) (q (q (w 0x219617c88649437 0xc620cec0350339 0x14941f543198242 0x175604685d487d7) (w 0x91a3b5c0230ed5 0x10470d424782f2 0x1d9e34e87669c37 0x25ea3b5c4b50ed5)) (q (w 0x269c4ca84b31eaa 0x137a7abc0e91e07 0x3d5a2bbc0c30aee 0x3d5e07489ad0c0a) (w 0x1aa43a18f0d0e75 0x16d450d89cc9e1b 0x26d45a48bfb0d42 0x1a344d889e51e1a)))) (q (q (q (w 0x23ec49588c30d0a 0x1df44428f57135a 0x1c5c3d384510ec6 0x12cc14c877910e2) (w 0x3a44bd8341132a 0x3c3426c8cc69e1b 0x21c43de87170f4e 0xa644ca84b30ef2)) (q (w 0x331e074897b0682 0x2f9629f84ad17c9 0x3a44d68605198d 0x3c1c5fc8cce998f) (w 0x21c43e0873f10ea 0x2402667c90110ee 0x12de14c8ccf096e 0x2f646de8d8d1df9))) (q (q (w 0x2fe46e14ccf8d52 0x9cc36d86e1170e 0x1aa439b8ccf0712 0x9cc6424ccf8e7e) (w 0x3d544388d3b13a6 0x1cdc25982990ef2 0x170c667873f0d52 0x172a25bc4b70b82)) (q (w 0x1e44246810b02a6 0xd2408087650ac6 0x1f5425884bf1522 0x2214441877d148a) (w 0xd9c2b384510af6 0x22bc5c28bfb1ac2 0x151c4cb8917131e 0x26a2642c2990b36)))))) (q (q (q (q (q (w 0x1df47aa888517f6 0xa6425b8c850966 0x2fe479b44b78b36 0x166c39f885d12de) (w 0x25c44ba8e411e96 0x150c5bc44b7896e 0x333e12686de990b 0x316a25bc4b7198d)) (q (w 0xbe444a82c5036e 0x363600a801e98b7 0x4c00b80151091 0x5dc0b68bb29093) (w 0x150c0208c190b96 0x1cfc35b87369b7b 0x4c00b8d8c9b87 0x12cc7aa89a29b1b))) (q (q (w 0x12de25b89771322 0x2e1e3708b870db5 0x2a54287846f0fe9 0x2b6443b8d0516da) (w 0x14744bb88bb0dca 0x26442cd8e211346 0x12de66384b70c0a 0x220c52287d51955)) (q (w 0xd9c6b08bfb08a2 0x22bc4cb8341170a 0x262a3fac299122e 0x12b455b4cab97f6) (w 0x1a0c6558ab78e8a 0x220c56e881f1c62 0x1de41fe87e910e2 0x1fd425982990f76)))) (q (q (q (w 0x16e42cd85cf0a8e 0x331c25b85bb0b6e 0x341629e8d4a9957 0x1df45b4830f1e6d) (w 0x1a0c38889d310ee 0x2ade29e8745156e 0x1d3421483c50edd 0xdc43ab89cd0ffe)) (q (w 0x22141e587271752 0x2a5414d829d145a 0x2b7469c8a1b1032 0x2adc4b783e30a3e) (w 0x96448788a711be 0x2d8c4be89710a8e 0x16ec2cd8cab1b6e 0x331c25b85b90b6e))) (q (q (w 0x25dc76a89ae878b 0x16e42cd83c51322 0x35f21e2ccc7096e 0x1ebc330419d833a) (w 0x1f541a48eb90eda 0x15f42bf8883148a 0x38f45c28d610e4e 0x248c4f089af04b2)) (q (w 0x151c3fa86051176 0x16dc2dd85cf0b36 0x25da1e5c6e70b72 0x12dc1e283cb0c0a) (w 0x181478183c5998e 0x26d21e5c3c5135a 0x26b42cd86051b0a 0x16e44bd89950966))))) (q (q (q (q (w 0xf2e1e28cc70796 0x2da479d4429929e 0x334c6e185751086 0x370a25bc9530966) (w 0x170425b476f870a 0x3d2225bc0e90b86 0x12dc4ad89530aea 0xf2c4a583cb0852)) (q (w 0x10a61e589550c0a 0xf2e21483cb12b1 0x32b2214cd630e2d 0x213c75184b30d0a) (w 0x4c6c680170022 0x2a8c6e383831652 0x12de39f8e6f0e72 0x2174424854308b9))) (q (q (w 0x5401c8bfd1d46 0x4c4f08d8d002e 0x3aac25b859b0b86 0x1bfc1e58e6f0e7e) (w 0x2a1456c47f581d6 0x263c4b08997153e 0x10ec114807a9087 0x10fc00e822c956f)) (q (w 0x53418c8cab956e 0x2fd463885990676 0x47c2af856508b2 0x51c56f4cc78102) (w 0x1ea46e64d39831a 0x204c05f8d471a72 0x15d41a7829705f2 0x26a46ba8db112da)))) (q (q (q (w 0x3ac37f83cb132e 0x200c7a24d478fea 0x5469d85d30fb6 0x4c4f08d8d002e) (w 0x157c5dd87a89a97 0x2a7c6cc85671276 0x36164c789611086 0x274c3428e611d15)) (q (w 0x36de594877910e2 0x1e9431b8bf515bd 0xd9637783650d22 0x228c4858e5f12d1) (w 0x36dc14b896712ca 0x36166c28db78966 0x2df66c28db716f9 0x351c6a58d3906ca))) (q (q (w 0x1bc466387f501d6 0x34e637f83cb0dde 0x35d41bd88a91a89 0x1bbc3788cc7135e) (w 0x200c1e78a929a8f 0x5469d82f50fb6 0x36344528c51002e 0x220a549c01313c2)) (q (w 0x3c9c4c989cb0636 0x3a2a6a5c991131e 0x318e3bc8c6310e2 0x32cc2ef874f100d) (w 0x1d6461b8909149e 0x21dc43d8b6d152a 0x14742ba84b315b2 0xa6c14e85df8b46))))))) (q (q (q (q (q (q (w 0x14742d18a1b18c6 0x3cd43a7c4b30aea 0x177a403cb290c9a 0x32d469b829d0cb2) (w 0xc7c34288770d36 0x393c4d5894115b2 0x12cc4038db51346 0x22a4403cb291a96)) (q (w 0x2a4c12c837b06ca 0xf2c6638d391a8e 0x3ac37886ef0dfe 0x2f465543658fea) (w 0x158c1af805f0296 0x5e45fa833d1a82 0x17245ed817302ee 0x1bfc1e583650b96))) (q (q (w 0xd963fa86f10dde 0x15d4549c2971959 0x26a471d896d1772 0x2ca45be8c63932e) (w 0x3408c8f13031a 0x1bb437f83cb0722 0x20c3fa80eb0dde 0x251a5bec365010a)) (q (w 0x12943278543175e 0x3c4a655c9af1b9a 0x8e269cc4391d8e 0x3b2c40389d10626) (w 0x28a46fe836106de 0x1bbc61f8ad910e2 0x201e07586ff0796 0x157434b841d1411)))) (q (q (q (w 0x260a4e8c5671cc2 0x13741b783cd0e9e 0x21c46358b6d14a6 0x274456c880710ee) (w 0x1bbc6a584b31652 0xffc2ef480781d6 0x34dc3ac829d08f6 0x21dc43d8cb50126)) (q (w 0x147456c86850d3a 0x393c4d58093863e 0x12cc4038db51346 0x11ac07586ef1a96) (w 0x34e46558b7d1652 0x1bfc1e58c3f0dda 0xffe3fa83650dde 0x21744c58dbd1a89))) (q (q (w 0x26bc4cb89a90aea 0x2a14577447b8b36 0x264c1a789cb100f 0x3d424e8c98f1e4e) (w 0x2174438874f1452 0x2ea23a7c57515b2 0xd3c3a789a5100e 0x24a5bec9d10e9f)) (q (w 0x268c72789ab0966 0x24e5948b7d1322 0xd840aec15d13a5 0x1a0c2b18bf5066e) (w 0x24c78983590232 0x1bbc37686ff0796 0x12342cd846b0de2 0x1fd41ff836508f6))))) (q (q (q (q (w 0x12dc669409381d6 0x1cfc73787390706 0x2174642884886b3 0x27846c680151d46) (w 0x166c2e18e810026 0x39bc39f8eab06b2 0xd6604986ff0796 0xf344b68cf91315)) (q (w 0x2db43be8daf052e 0x15d471d8ad910ee 0xb0a1b2c9971352 0x2db43e08daf00b6) (w 0x15d4409892f11fe 0xffe4cb8db11352 0xd964d7860506c9 0x12c476b82b1198d))) (q (q (w 0x1a4c3be86831d46 0x159c442815d13da 0x210c14b8a9f06da 0x5764c785a312c2) (w 0x7a23dc61b14a9 0xd8434a8ecb113a 0x399a258ca771396 0x3a8c76b822906fa)) (q (w 0x2b64341856713da 0x12c44418a4513a6 0x27440ae82ab08f6 0xf2c4c8898f0c0a) (w 0x24c1ac83650dfe 0x17642ea85da82bb 0x1d643bd8caf1ea2 0x2db454a8d371452)))) (q (q (q (w 0x2b6443b887110f6 0x168c28e85750966 0xdb417c8c468963 0x47c45444b7852e) (w 0x1c9449f8361067a 0x21c41068a290c9e 0xaac34b8aef168a 0x31ac58689828bab)) (q (w 0x21dc5b6831117c6 0x22723bdc4b315b2 0x1c9c39183610d2a 0x227408f8ed28feb) (w 0x3a8c1148df3067a 0x11ec3bd856713da 0x259415585d5134a 0x23bc48f834f096e))) (q (q (w 0x12cc30284b1116e 0xf341b785de8bab 0x177e4848caf14ee 0x2db469b8a2913f6) (w 0x147456c887710e2 0x1754409c9a31c9e 0xd9425986ff0796 0x5760ae809306b2)) (q (w 0x3b2c44e847b1069 0xd8434a8a110556 0x2a7c53b89cb1292 0x253c4a9895b079e) (w 0x574483889f12aa 0xd6404986ff0796 0x17563e08c5a82bb 0x15ec44284bd097e)))))) (q (q (q (q (q (w 0x210c14b8a9f096e 0x239c48b88af12c2 0x7aa41ac34f131e 0xaac17782f5061e) (w 0x2df4731883514ab 0x2592586c9910c0a 0x23bc48f84b714aa 0x1d3c73184b1116e)) (q (w 0x12cc40984b30c0a 0xbd2258c365161a 0x204e15582ef1806 0x2f6c6a08c050179) (w 0x24c2584a558566 0x5cc0bb81790b36 0xd640ae85c90b96 0x256a258c6ff0796))) (q (q (w 0x25544a789531e8a 0x12c44a48907113e 0x5cc0bb81791026 0xf2c0ae85cb0b92) (w 0x2a820aec3590dfe 0x2b6419b887106c2 0x3054090856717ea 0xaac507847b00fe)) (q (w 0x274441a84390d56 0xf2c4c8898f0c0a 0xd641b2815d0dfe 0x28a42ef44b18126) (w 0x21dc4388b6d1a6e 0x12cc2ba851d15b2 0x11ec507807e8bbf 0x1ea241ac4390d56)))) (q (q (q (w 0x15845dd8119031a 0x193c49f859b0ace 0x2824326841d1306 0x20d43a789a50d2e) (w 0xaac3bd85671bc6 0x247c30284b712ca 0x177c4d188b711de 0x21404186ff0796)) (q (w 0x57425884b308d6 0xd96049835906ca 0x30540908bf5066d 0x28441558439106a) (w 0x29dc4e5894906c2 0x254c4ad83cf153e 0x241c44f8955129e 0xf2c1ac815d06ca))) (q (q (w 0x358a049c0930dfe 0xe0477f415d852e 0xd9621d868086b3 0x1b041138e0b0c36) (w 0x12c621d8e92879f 0x3b3a2efc5430bc5 0x398c04085c30962 0x4843094697823e)) (q (w 0x1a5a1e7c3cf0566 0xaac58246138706 0x170c1c187388e9f 0xbe40ce84b68ef7) (w 0x3504116419d852e 0x174c55789f68f53 0x2746452801718a2 0x1a5a4fbc5c31d9d))))) (q (q (q (q (w 0x1a5e1e780151b8e 0x1b72508c4b31495 0xa8c3a84a4b8526 0x2c16342820e9543) (w 0x3602586c64f1d85 0x1df426e82a30542 0x342438c4b7d96da 0xec01e82f09753)) (q (w 0x311e12a835e9807 0xdec1be88a505e1 0x2ba617c8ae89957 0x351617c82ff1265) (w 0x30e6155837b1871 0x332e2b28ccb0abd 0x1c426a3c22d0671 0x2b644a44d4b8622))) (q (q (w 0x361673287269b03 0xac46784db79cfe 0x37366378e8a99e3 0x1c6438b86851cc1) (w 0x382e34289569bfb 0xa4a55ccab91309 0x38c637186d904ea 0x38f649d8d99129d)) (q (w 0x373272fcee50675 0x76c1044dcd8aea 0xe3c7224e7f851e 0x23dc49389e69c8b) (w 0x3c9c4c849e7917e 0x3b1e32c8ec29d03 0x12c2767c5410bed 0x1ea258c0810106)))) (q (q (q (w 0x12c408f8ecb1cc6 0xa5c17c8ba89da7 0x3b960ad839c9dab 0x225231bcdef0c6d) (w 0x24641774efd8f7a 0x3bfe155830f0e9e 0x1b82781c3c30c5d 0x311c19d4f0784e6)) (q (w 0x37bc7524f0d8492 0x3b8677080629d4b 0x3caa789c2530389 0x3d160498f278e8a) (w 0xa4c121824d0669 0x39a63428e689e93 0x1c5a7a2cf451581 0xa0a7a5c727150a))) (q (q (w 0xacc5454f57841a 0x30ee14b8c3a9517 0x397c1db82b100f9 0x92612483b69eb3) (w 0x3c1e58e8f070721 0x3d147adc53d1431 0x9347584f5d8126 0xac47548335067a)) (q (w 0x10418980ce9d53 0x3ac62458410819f 0x3bfa61cc30f1871 0x35447a24eff98a2) (w 0x30e477f4d518126 0x35442db85bb1582 0x14f46a54c398126 0x30e604987451872)))))))) (q (q (q (q (q (q (w 0x3c46828e6d1bdd 0x12b43888b5d1e0e 0x16ec61c8f450a7a 0x24c3a28d510b6e) (w 0x3261ccf5d0de2 0xf126a5c11f02ea 0x1bfc7ae80eb1872 0x30e632689e0878b)) (q (w 0x2c326a8c7411ad1 0xe0c75589e11e4e 0x16e429680e90702 0x3a604983c50e82) (w 0xf1632084930c89 0x18fa225c48f0895 0x2fda586c645169a 0x399c66a4e6d861e))) (q (q (w 0x399e32081e3034e 0x253a6bccd791c45 0xfc6bc48439086 0x3b4c25c8017002a) (w 0x9ec3204e239d96 0xfc3224eff84ee 0xfcc0e84f07807a 0x47c5fa833883a3)) (q (w 0x18fc3598b4d045a 0x3d1663880e90c8a 0x223c08c8dcf1475 0x388c35387a5125a) (w 0xfa447cecb1da6 0x157c08f8b0d0772 0x117c36e4e238aba 0x19042cc827108ce)))) (q (q (q (w 0x3a4c2b286b30232 0x132c7118f450772 0x3b2c074888f1e0e 0x17c0a783bc911f) (w 0x47c6a0833706be 0x2b4473380150d4e 0x223e074888f0562 0x15d42d183210c8d)) (q (w 0x215c00f803d007e 0x185c30c8ae310a2 0x3d246238b908643 0x69c5da833d0232) (w 0xfcc03f82b103b2 0x1ac41e289310c7e 0xc844478083010a 0xc62447cecb01d2))) (q (q (w 0x3c1c0a682b31cbe 0x2fd422c843b0b32 0xc66074855f0aca 0x2c3448c8a050c81) (w 0x1ec2668318940b 0x3c1a18cc11f0962 0x36027aec4cb099a 0x3c6c5a34f5f9d0a)) (q (w 0x123c2458b00968f 0x10e435d8a0e9603 0x8b40a783b69e37 0xc645024f618b32) (w 0x374469c431981d2 0x12cc31243198632 0x318a69cc7251106 0x318e4ad89b30c0e))))) (q (q (q (q (w 0x34e428d80cf18d5 0x301c34a884318c6 0x159c03d83b90c7e 0x15942af82950566) (w 0x47c18c8361198e 0x3a4502817506fa 0xfcc77940cf911e 0x1ac4225863f0aca)) (q (w 0x33e0748f5d019e 0x24fc4a98d990e49 0x22f44a9431992ca 0x21dc3e685a3180f) (w 0x331e38b8f4b1d0a 0x168c603cc0712c9 0x1c547a588770f9a 0xffc7994cc7998e))) (q (q (w 0x25b46a282970aea 0x331c4cb89a912b6 0x764341833b067e 0x19ec08c8df3038e) (w 0x8a44508f1b0c82 0x3a444783610d4e 0x2fca663c0cf0562 0x2fd41de8bf380be)) (q (w 0x3d7c6e68e3c877b 0xc643928883148a 0xfd434a8bb318c6 0xcec0d386450c82) (w 0x331c00e8361077a 0x28140b58175023e 0x223c6f982b101d2 0x7941c84319819e)))) (q (q (q (w 0x2b4418c8083078a 0x33e074888f019e 0xc660908b4713d9 0x31c4042842b1ec1) (w 0x4844f683190aca 0x1bcc30c86150642 0xfd2067c0e9019e 0x19ea190c7090a7a)) (q (w 0xc82447c2210d22 0x223c31b8ea50dde 0xc863a286a716e6 0x18de1be8f2703d1) (w 0x47c1dc800d0c8a 0x17b400b8e930e12 0x14436d86e30d66 0x3c1c7528745049a))) (q (q (w 0x33c19083191c46 0xcda006c0e91eba 0x3c9c02946378c6e 0x1acc08f86370556) (w 0x33c31f8b0d0c8a 0x1c2231bc00d01d2 0x28142f683350de2 0x2041468ac90432)) (q (w 0xee431b45ed8e8a 0x388c00685ed1d26 0x3d7418c8f071d4a 0x3606780e90642) (w 0x47c66586ef1ad1 0x3400e8ad1002a 0x33c07487450642 0x93c6f78ece801b)))))) (q (q (q (q (q (w 0x1ac425386e10db2 0x33c074800d0e8a 0xb8c172874e801b 0x129c7658d730722) (w 0x20c042807f0d62 0xdb474e42e58e8a 0xc6c441872506c2 0xf442886470d2a)) (q (w 0xc641fa8d5d15c6 0x185c37a86f305ca 0x14f438586150c32 0x343a286ed0e12) (w 0x18fa006c0e9019e 0x1c22067c491092a 0x1902172c5e70bd6 0xfa138c27504e2))) (q (q (w 0x89c3408a8b0876 0x1ea419e431b8d7a 0x5dc0bc8a548643 0xb9462389fe8bcf) (w 0x1d1436d86e11aae 0x172c3598eff04e2 0xb960678a05002e 0x3c1c0098eff1515)) (q (w 0xb960678a0505ca 0x37344a98a091349 0x220c52288410e0a 0x158c20e8c630e46) (w 0x166c31f8f450d2a 0x91c7ae85bb019e 0x34172811f02f2 0x8b42a445ed81d2)))) (q (q (q (w 0xee46768c7117ea 0x47c2f38f070bda 0x3417280810b76 0x3352172c0e91eba) (w 0x143a18dca050636 0x17b640c8a991dbe 0x17b45228a991ebd 0x2f0c04345ed951a)) (q (w 0x17b471d895b0a1e 0x2fd43418bdb0556 0x33b433c8c6b0ace 0x179c783843b07de) (w 0x36a408c831b0b76 0x1a9c5b9888f07ba 0x33c2cd8f5d05ca 0x37f2172c0e9001a))) (q (q (w 0xc6e3918883148a 0x1a5418d8b451365 0x398c733833f041a 0x47c0bc8bdb067a) (w 0xac456880150b76 0x166c07480cf05ca 0x2ccc39142e5801a 0x179e56880148637)) (q (w 0x20403d82b30641 0x18de1c883208bdb 0x35a2371c7cd15d1 0xb9437687058e8a) (w 0x7c2ba8b048e9f 0x2b8c6ce885710a2 0x3aca3d4c6190c2e 0x18da42bcbf317ea))))) (q (q (q (q (w 0x166c3d481210b92 0x185430c86f5001a 0x1ea63a780e905ca 0x32ec4ffc0510db9) (w 0xc8463881df0526 0x12540908de30c8e 0x172444c8491090e 0x185c37a800d0b96)) (q (w 0x3a417286150c32 0x17b23a7c74f0f52 0x18543a7811f02f2 0x3417286170c32) (w 0xfcc31f400d81d2 0xe0436342e58d86 0x1f41f788e88e9f 0x1b1473347a98d8a))) (q (q (w 0x186415880151b8e 0xfd43628b069133 0x335252ac01d002a 0x39bc7558a8b8d5e) (w 0x2a3600680e90e7e 0x157c1de8c711a8d 0x20404189f70996 0x27de08f83830b86)) (q (w 0x27dc15883bd066d 0xe0c08f8c530a5a 0x3454680830b86 0x1af4340452d81d2) (w 0x2a365ad8b9893ef 0x27aa571c1df061e 0x112c2b246bd8d7a 0x39444bb49eb819e)))) (q (q (q (w 0x741df82b4960b 0x5c42b28ccb0036 0x35fa15ac3890e66 0x2de2399c2d70f92) (w 0x1c32583c6fb0a76 0x190c340470d8a76 0x190e627867d189e 0x1cca386c6fb0e19)) (q (w 0x380427f4b3386c6 0x21dc09585d4968f 0xd0c0d18d7b1a26 0x32428045d585f2) (w 0x2d1e2628b469767 0x21a5facf1f16c5 0x52427f4cbb9a12 0xe2663c18d028a))) (q (w 0x3bca69cc013002e 0x10e477785650c36 0x351e26285c10d7e 0x21c14b82f91a11) (w 0xd3c76a4d09869e 0x17042e180169ad3 0x1b3b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,17613853160288775911932482322849480708),(6,1144051209248342203),(7,1387139475112747028),(8,9408713264989821378611),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,954869784503271508),(16,1540279456575905814),(20,1058452575932792953),(21,25501802533),(22,1720444883825385534),(23,1531273906991308820),(24,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,13423149193),(39,15089778950057228369924),(40,15906611389),(41,819753550150434983),(42,8781713157805590405283),(43,1540300897656700950),(44,9003002020299101773972),(45,25692219556204164505796614),(49,13691617436),(57,208913316880444),(58,116561924382917),(59,1369127825113989160),(60,572017631990104124),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,208914457788469),(68,1396185707164639270),(73,1121522766086627540),(74,208912913965085),(75,113263121064099),(76,11437233557519181594646),(82,222852178285380721557119303684),(87,96725429042773705840017453),(88,115465033918152339146555423),(91,1099002567986438291),(98,1243022086335799314),(99,1243039678521843730),(103,127008761438415),(107,1252030385236402194),(112,100066162565266),(113,855784546461073557),(116,136904634491092),(117,16712114228),(121,1724175665335251888982071854546948),(127,7969853727987406635144),(130,15121510078609214046209153087049875460),(131,13422764084),(134,1153061708313141455),(159,102265185853589),(161,9408897947763815891151),(173,210015244001311),(174,1715925339601297461),(179,927843789497966747),(193,1297089471455674396),(198,123156108132508),(202,16443236404),(204,1342104577746755623),(205,11363464596172608692259),(206,6287861445034861686845379528671236),(207,208914457780309),(209,208914457518133),(212,69823804938917638978216099),(220,12629004730224578821920678820347691012),(223,1541591888941272553707278082113540),(225,11275640994),(226,11544076450),(228,96725281459813916304801824),(229,1032561981787847661557481783300),(230,1396172513293557801),(231,1071983718196175017),(232,69823804997469932564807875),(233,10847144907794660253730),(244,819750800968704162),(245,1035923583082487970),(246,1035927981531652258),(249,414363605069635620),(257,4969782158963789453864592683155614),(263,572016532612939831),(264,7748194937405214223364851924860934),(266,6369414459848786694579663816376346),(274,1058459173606678686),(280,1441184869865873447),(281,1103512766093451455),(283,25503178860),(284,855785096552456355),(285,1039908018682140691248810344452),(286,11363464596172608782371),(290,102266259726501),(291,8634080632029593223327),(292,8744743082623365390483),(302,21542830139),(303,1720444883556900943),(305,9187469459386929807508),(308,21542830140),(312,127008761061551),(324,1369121227842879528),(325,188421),(329,97318457409704),(340,9445746397715736690847),(346,347128560561303990074337639246232383045806),(352,841825826218405933860268695589),(361,1148547112294277310),(367,1540284404982284310),(368,139653010489403),(370,1148544913740783811),(372,4464598502979939008565),(377,58639912743720936706351157),(385,100066833408057),(388,11363739314099805511700),(396,70730351788228314702241939),(397,572017632124567612),(399,572017632996999260),(400,70729171052474814881349786),(403,15436030004),(404,52177918696914427649436388845980712978),(418,11363613216609780801565),(420,14020939660391073857581),(421,1387139475112828948),(422,1540279456777158678),(428,9408794353975390855252),(429,1548474),(430,14228742341),(434,8781708649257691013290),(442,1720444883153936415),(443,115463853326510728799469615),(444,1540284404982284358),(453,139650796044470),(454,119853277765684),(457,69827109331029),(469,1540287703919845449),(470,30830375736082308503060484),(472,128451984265228652957433923),(475,986391685037899923),(477,1765455589385273416),(478,579423646422797161494067257498),(482,127008761307302),(483,8228103644170304176287),(485,8486511200633676578936),(487,1148547112294113455),(488,11953868503918762827842),(492,8191340772507579359426),(493,116561924366530),(495,210015244476478),(498,63140905876276551261260658836693368836),(501,63477574189989475275853967130372931650),(506,113263121064130),(507,126457663250626),(509,106389051217826614434390085),(510,229254751731762),(511,8539523384384978107054470335995954),(518,8781713147908308115632),(521,65289853509026811628535944),(530,1486237360290619461),(532,486442641329193010),(538,9408830389920308936850),(549,127008761307339),(553,128452353245149422426865732),(558,7969948313477736579208),(560,1121510669915046084),(564,1058466323251175625),(568,210015244394575),(569,819721658540924933),(573,1099007516393103538),(576,126941269766614630185648198),(590,8818611144054810575008),(591,1513254010252525640),(599,1008921229322191048),(600,8670969634170376511647),(603,314466391686580903445161623556),(604,1062978720179380399),(626,3791251922284464986053451287997968896386711556),(646,119860593516741),(662,136903896236219),(674,7859218286896368222344),(676,1004406083547381919),(678,106663500832919),(697,9003002017000365564100),(699,102762273731957281459183645),(704,1947341606001797778061369811271684),(710,123709890928812),(712,123160135155924),(713,112161730027669),(725,1540287703517167695),(727,1720444883556851791),(738,139653010940122),(740,139653010940079),(744,36573585139585928240005176),(745,927841590474686518),(746,17946281828928989895407085327204007940),(751,136905573867689),(752,1585320401323098129),(753,136905573990569),(754,208913383776309),(755,127007418769566),(756,206716306890808),(758,70729318639943150436868250),(759,210015244632155),(762,206716306989109),(777,9408897943914652590239),(786,15384998937023700680754),(795,5152311451789907329214400867582106),(797,1441211808303480877),(801,1071985917353828522),(804,1040455773703495846),(816,1342132618984276011),(817,102265051635863),(820,123159329726664),(827,486421199107563540),(841,1058467972988494019),(843,9408897943914652590243),(862,1058472921193111721),(867,1148544913472209071),(869,995399983804268701),(881,1896049531674861590),(885,237501088940082),(896,136903493492905),(898,16712106209),(902,140754200207529),(921,18740416487090127596945430),(932,14351864145614343290884),(933,1148520721666203814),(934,14499438098204019703812),(935,1148544913472184495),(936,14647012050793696116740),(937,14794586003383372529668),(938,14794631044877875544068),(939,15089787958356128956422),(940,3514721),(941,1540300898059329558),(942,3481897),(943,1071986469458731210),(944,3547457),(945,25502064669),(946,14315015698961427202052),(947,63140905940658198791010846595910516740),(948,14610163604140780027908),(949,4650225346454036132294450151205226163478855686),(950,14942204997467551956996),(951,140204444147887),(952,14351918195407746891782),(953,116561655308372),(954,14610172612439680614406),(955,71032693923596414051778719),(956,227055728476210),(957,1153061707037761695),(958,231453774987314),(960,3219733),(961,1787975233433673746),(963,1008898684031033397),(964,3186967),(966,3252503),(968,3186971),(969,3219739),(975,1720444883825385569),(976,1585390220445679633),(977,3186983),(978,15906726044),(979,25502122043),(980,9408879919618457878674),(981,3219755),(987,1825538196356770724629394328084501),(989,235302065684530),(991,206716306915383),(992,3449141),(994,14020381282764743458908),(995,3547445),(996,2629943),(998,3449143),(1000,3547447),(1001,21102752091050697517214522398642061316),(1002,3416379),(1004,3547451),(1005,106663500726277),(1010,1950092727538876448),(1011,3383643),(1012,3514711),(1013,3514715),(1015,3252549),(1016,3187015),(1017,71939757254703061325463722),(1018,14094370921041806483550),(1019,3187019),(1020,3219787),(1022,10441334570166161858626),(1024,3416411),(1025,106663500726289),(1027,25703571516),(1028,140754602934479),(1030,1071983720075485385),(1031,102770500979814154577051677),(1032,267424670415232505818739146772),(1033,616563659809352239834249511062),(1035,12654903335411828588576),(1037,3615985225196060065842),(1039,25502253115),(1040,981891382267494490),(1041,873800593164091450),(1043,873790697559441448),(1044,9187577547977010069652),(1045,1035934577795940454),(1046,11363464596172608708628),(1049,8523224525002509721750),(1050,73753145952609153544765586),(1051,3416421),(1052,3449189),(1053,29622077177831479294066738),(1054,3481959),(1055,136354475606112),(1056,3416427),(1057,9371954912321430323284),(1058,3481963),(1059,3187055),(1060,927851486079336520),(1063,1053948976305422442),(1064,1144020968852832382),(1065,11437247068867953836070),(1066,1116999371088609400),(1067,4746638510588601700803200324952211),(1068,873798394140835894),(1069,1400997),(1070,463922444840378441),(1073,25300926556),(1074,2287666511357753557030),(1078,3800299527601094262825),(1079,1071985919098699949),(1081,544994934445801528),(1082,169328750534697),(1087,3984938123267783753778),(1088,71939757254721205549359317),(1094,12987079838376621965392),(1095,1071985919098577069),(1096,136901613240372),(1098,1387141674270367780),(1099,1071985919098699932),(1100,77077544382596244342857886),(1102,1071985916682657955),(1104,1071985916481134748),(1106,113261375971486),(1108,7600914342914796363934),(1110,1540282755513360451),(1112,1387139475247112212),(1114,136354474958900),(1116,12986944728738332057629),(1118,1396149973036736550),(1120,1441185969377509405),(1122,990912328840634522),(1124,11363685296194319745077),(1126,207262103044125),(1127,544989436686303282),(1128,8265015132419829735513),(1130,8781713157805590323373),(1132,9002984002601856041117),(1134,604182447060917304153515589828),(1136,11364014096900201840694),(1138,7600896321918478827667),(1140,130857387475139),(1142,122607761547410),(1144,1099007515990450354),(1146,97318457401512),(1148,136351656124468),(1150,1720477324451766366),(1152,1711496516295360698),(1154,169328482099236),(1156,186923486978116),(1158,11437553315291949621286),(1160,36573400640615597048528916),(1162,12618009843965203439686),(1164,113262516822174),(1166,981897980142665818),(1168,959364587500781715),(1170,9150409311109021220904),(1172,8228103641420921094303),(1174,8781690634858308944030),(1176,8781690634857973399710),(1243,136354475966553),(1244,12214804537),(1245,900819989153128502),(1246,123158725075033),(1247,819747499278802998),(1248,905324691513983140),(1249,1040440377856123049),(1250,38386973864501525139210302),(1251,1071986469458452675),(1252,23958749244),(1253,210015244632161),(1254,14462598659850004201478),(1255,1582191371073917402547305542893572),(1256,9408767321931125080118),(1257,25502253109),(1258,8818115674967403618359),(1259,9408897944465281007823),(1260,12433456811741953523718),(1261,3383607),(1262,8670969634171584471212),(1263,1541626551262151142884897198227460),(1264,1035941175671111782),(1265,1062978719374139562),(1266,14499483139698522718212),(1267,579387977797812130688010534940),(1268,25703579707),(1269,8523413695980216377498),(1270,999920078253678739),(1271,14056855885013754445856),(1272,1153061708111864030),(1273,1099007517198532786),(1274,8781708649257825427661),(1275,8671010170415783207082),(1276,3481957),(1277,1860056470998630479),(1278,421970241644681269318718146973144774131716),(1279,1071978221309239472),(1280,1540292101362303055),(1281,140204444598494),(1282,1040455772562514078),(1283,69826371223611),(1284,60480320782389),(1285,199018987479114),(1286,129208120066218),(1287,1071985917487964323),(1288,3468402265407330238484),(1289,1148554810553540792),(1290,71032730839608607928459434),(1291,1387141124581662756),(1292,136905574064344),(1293,572013783431135311),(1294,1387139475112869893),(1295,1387210943570026501),(1296,1153045214564786336),(1297,9445746397716005167305),(1298,1153058410180911317),(1299,208913719582780),(1300,3383679),(1301,4686017990756787748920),(1302,3416405),(1303,13909259411126936551492),(1304,12617996333166321131551),(1305,228706539470904),(1306,40545916528978670063829794310695854130),(1307,14130620340011451170884),(1308,15436029957),(1309,8670969634171383210138),(1310,3383639),(1311,127008760971375),(1312,170982179012664),(1313,8053252101),(1314,3416445),(1315,3121529),(1316,140754603008190),(1317,8781713142958693646504),(1318,3800398606792762212393),(1319,186922882998277),(1320,3858156880637391879129872562009310750438457350),(1321,15238064573655764951102),(1322,9408879922368914677918),(1323,1099002568590680211),(1324,136903493492920),(1325,14647124667723489001476),(1326,210015244378174),(1327,15436415097),(1328,628931273101677823104461815962),(1329,3449209),(1330,13208440772759499882534),(1331,3416373),(1332,235303609237560),(1333,11843079942089057124372),(1334,1153061706232570032),(1335,972891332455989384),(1336,14130642861308324216864),(1337,1153061707843354831),(1338,1873530434093449248),(1339,210015244525630),(1340,1148521271623344282),(1341,1071983720075288745),(1342,130857387704359),(1343,3121493),(1344,3121461),(1345,20737392700),(1346,3137917),(1347,1121530462130856105),(1348,1720444883556876367),(1349,1148544912398336158),(1350,69823804839829100253487270),(1351,1558298803558899738),(1352,1414164371814653978),(1353,3984938123267783712821),(1354,3449175),(1355,932356736383549611),(1356,210015244501047),(1357,208913719582773),(1358,1697908742471434310),(1359,210015244525623),(1360,119988322814695694584037380),(1361,140204444573918),(1362,130857386663975),(1363,1720444883154198583),(1364,210022761488511),(1365,1878060973500547109),(1366,15704367109),(1367,106665178718262),(1368,11437733460926311882802),(1369,140203236540582),(1370,1071983720074371111),(1371,71032472490597288967921810),(1372,126457260343368),(1373,13423149159),(1374,1013428676904665224),(1375,186925097590789),(1376,15436677288),(1377,1153058410180567209),(1378,828759100003524744),(1379,28186607669),(1380,1153048512159940783),(1381,121510263562434),(1382,130307833176236),(1383,1071983720075223203),(1384,15503581347),(1385,8523224525002375504008),(1386,999920078253891738),(1387,11437526295343385591830),(1388,25502122037),(1389,25502244956),(1390,1540287703718469705),(1391,9039890987802718232733),(1392,1387175209643450404),(1393,9187519004478375608489),(1394,1441184320042999840),(1395,208922645192806),(1396,1396149973036736534),(1397,102266125508775),(1398,1459212463790161989),(1399,25502244924),(1400,25502163021),(1401,1751945887061426180),(1402,206720602153048),(1403,1148547113099509926),(1404,73753109108662251763941538),(1405,38884422113922013366774196199052525724),(1406,572016532814258231),(1407,127006882062499),(1408,1040445327000658083),(1409,1531274456747122708),(1410,1387235141550932070),(1411,17114800341),(1412,1585320401255964752),(1413,1531274456747122756),(1414,1040455772562571422),(1415,3088727),(1416,127008761045161),(1417,14130485213878339026966),(1418,3652793136153727483908),(1419,128656686538949),(1420,72241988714110318246510746),(1421,569483248557709473859642834972),(1422,1144045709810909342),(1423,9445881496906518421662),(1424,572016529995374614),(1425,1004404981955256466),(1426,1878059875398467634),(1427,3579091739248066789408),(1428,15705358435),(1429,119860459299015),(1430,572017633064108124),(1431,255037108223340089959562477572),(1432,9003029036947855589558),(1433,17833722122379155715915798),(1434,3394471156330082484265),(1435,71939794188730202729169068),(1436,140754200461525),(1437,27985150005),(1438,544986138352746549),(1439,17181909205),(1440,136905573990583),(1441,71335294326897291684176051),(1442,60480320667690),(1443,73752592550291891805569210),(1444,210015244632123),(1445,1071983720075174051),(1446,131405465313438),(1447,972888033719287877),(1448,140754603008222),(1449,8117553791813754970268),(1450,193134968324319695793813585926),(1451,7969822202240259309704),(1452,70730351788228314701947027),(1453,69823804871354847736512678),(1454,8486475165788941131912),(1455,66526628216885),(1456,572007733902352406),(1457,927843789497942074),(1458,9408956492909703970936),(1459,188574767890526),(1460,12483739699),(1461,140754200461481),(1462,3449173),(1463,1099002567986733239),(1464,1153061707239055519),(1465,15772475590),(1466,12544222869869992517705),(1467,986405430141468826),(1468,140204444647640),(1469,1153061706299465897),(1470,69958675637457903765516631982135623684),(1471,1153061708312830127),(1472,140754602647727),(1473,1396148323836420134),(1474,69825297350715),(1475,9445804945609732980912),(1476,208922914275420),(1477,1531277205794627652),(1478,1144036913717919918),(1479,1121520015763882180),(1480,1062959476578468016),(1481,210015244238879),(1482,1891565176118509597),(1483,1040435979809480854),(1484,8523251547150365376681),(1485,1098999269653291155),(1486,126458065264724),(1487,1071985919098724554),(1488,119860995194963),(1489,954873080286339156),(1490,1058450378654703779),(1491,200569863221943473470368251910),(1492,3394471156330082484244),(1493,572011034853228594),(1494,1071983720075436227),(1495,972891882211803305),(1496,208914457829467),(1497,9002984002601856041107),(1498,855787295844130979),(1499,7416419872882147115156),(1500,139653681234029),(1501,14228349077),(1502,140754200109240),(1503,11363865418738669363250),(1504,1040432131049070728),(1505,3121495),(1506,123159933780061),(1507,1540282755714842694),(1508,1540300897656700998),(1509,4464548966684518973457),(1510,1720444883153960991),(1511,11437481256048577101871),(1512,981901275522916436),(1513,208913383727133),(1514,208913719271453),(1515,1067481766225600674),(1516,1153061708111470767),(1517,1004406083547447455),(1518,905324691983769766),(1519,15532428756830967447588),(1520,7969898764534040232084),(1521,136905573867704),(1522,123708548628649),(1523,1153061708111790287),(1524,1062978720179642575),(1525,12618036870511575318601),(1526,9408902456311715422415),(1527,16711950520),(1528,8670969634721743126735),(1529,1679549),(1530,7600896327966262542399),(1531,8523251548799699968169),(1532,140754200109225),(1533,210015244501051),(1534,126458804101314),(1535,544994384689987640),(1536,124808261599429),(1537,7158165463548002844818),(1538,12684984469),(1539,11437990232078454079526),(1540,139649252049017),(1541,1144037465285181533),(1542,21542699061),(1543,128655075156022),(1544,614088988804152516958413848636),(1545,123156577591385),(1546,990912328102273171),(1547,1441184320110125104),(1548,1004421478052601992),(1549,1117015867520909405),(1550,129206173687981),(1551,11437260581316170539046),(1552,139653010899039),(1553,11275280441),(1554,1540282755714842646),(1555,8191340772507713486999),(1556,1243039682212888597),(1557,102265856663610),(1558,139654621102206),(1559,1008926177526276180),(1560,11275280436),(1561,136354877866025),(1562,12544200349672429731917),(1563,12544222867670566584397),(1564,1035941175671111753),(1565,1724932538856038453),(1566,228706942173243),(1567,8265141264549907415237),(1568,140754200461495),(1569,1270046982970499095),(1570,136354072313897),(1571,15906349212),(1572,136353670299732),(1573,140754200461513),(1574,8670969634170376544442),(1575,13624737989),(1576,113261375897751),(1577,1148547113099706558),(1578,927837192025522297),(1579,140754200207543),(1580,139653412798505),(1581,419241834279339531873953099711917963919364),(1582,1022421581367271574),(1583,1040455772159885478),(1584,38387453497865138430500917),(1585,9371999954916787798142),(1586,8670825501388973662362),(1587,11437260581316103315494),(1588,3137857),(1589,123159531028569),(1590,1153061707239186583),(1591,208914390720597),(1592,123160135106733),(1593,116561655005225),(1594,119860189937705),(1595,12175328514744127152194),(1596,1747441190875791432),(1597,128657827389637),(1598,50581494734889),(1599,116559507824724),(1600,69521204558143005887373508),(1601,170427993727007),(1602,140204444647625),(1603,231453775011890),(1604,67103463608383188885553298),(1605,1071986469458256035),(1606,3800470677031586553897),(1607,29621708112329671178600470),(1608,7708093142835769588218806753779762),(1609,126457260490810),(1610,136355146301539),(1611,13423149177),(1612,1144020970262388862),(1613,1144016572148334655),(1614,860289795624386711),(1615,254427066361588396300845661517396213053130167845699588),(1616,237708063293524588113007083526),(1617,126039298403474338616926258),(1618,8634085102639039438944),(1619,102265856147493),(1620,15704285236),(1621,62266727208663857216503958),(1622,486442642000461874),(1623,12544200349672429494291),(1624,10441199443482421362692),(1625,188022394601479),(1626,486442642336030770),(1627,16643334151),(1628,1540282755513016339),(1629,32644391600751317799550996),(1630,9150639029325103300719),(1631,1540282755512967187),(1632,103373414390142525130588190),(1633,207996897813956154959459385348),(1634,77078171621434346637320360),(1635,73752740110732033130766494),(1636,121510733455532),(1637,70730351788228314702299290),(1638,1153058410180911305),(1639,9445804952206936875181),(1640,227056332455986),(1641,113261375897652),(1642,1071983718733037726),(1643,1148544912465666214),(1644,589330793994154389098380648603),(1645,66498779238544706291056787),(1646,13624737991),(1647,1071986469458690091),(1648,127007486189734),(1649,117572721930475793989894150),(1650,206719461302360),(1651,73752592523266994365243547),(1652,8781690634857772146863),(1653,1071983720075288751),(1654,990912328639266975),(1655,846835010684020544272014229522),(1656,1099007515789058211),(1657,1099007515789025443),(1658,231454110531634),(1659,16711852215),(1660,136905573867703),(1661,1540282755513491526),(1662,3984938123267783745591),(1663,68623058633117540774133881577303752708),(1664,16711852216),(1665,1711421190822125621),(1666,9445854485756329402528),(1667,9408879925118163730598),(1668,486439340982312980),(1669,113261980008599),(1670,3121463),(1671,9003024538297440051348),(1672,29621929590366440528429076),(1673,59377587773466),(1674,14056842373115293614154),(1675,1148520721598980262),(1676,63477654977974575030106340879084773458),(1677,109963646402618),(1678,1342130966160039973),(1679,1540297599323119638),(1680,1153061707843092655),(1681,1720444884026613839),(1682,209465085984823),(1683,230903616331829),(1684,129208120262822),(1685,140204444393673),(1686,972888033719779497),(1687,11437233557518980341782),(1688,562167573798011413349219853654847337398278),(1689,229253677752355),(1690,25501802541),(1691,231452701007907),(1692,927837191622869129),(1693,1008919577906888800),(1694,1148548761762881719),(1695,11363640238757300838436),(1696,855786745484386458),(1697,7010614031155486490778),(1698,11274756151),(1699,77077691956552683652341922),(1700,231453775061042),(1701,9039904515644030443671),(1702,114912388505794),(1703,631424382107334184978596978808),(1704,140204444647649),(1705,229255422943323),(1706,27985281083),(1707,15906717853),(1708,25502122029),(1709,123160268906652),(1710,127008827957394),(1711,1878051628054650948),(1712,69826236891195),(1713,209463542431794),(1714,9003002020299101733012),(1715,8265114223706931101832),(1716,50581226299412),(1717,1751954682080706564),(1718,8523413684433464918178),(1719,4464508427689594912790),(1720,1711496514683600956),(1721,1153052360450621608),(1722,1144027566728003710),(1723,1153051260939133103),(1724,69823804938916539466498194),(1725,3984766966688788135956),(1726,11437553313642615029798),(1727,1441185969377550368),(1728,208919423844406),(1729,414376249453355058),(1730,14094348400292474437726),(1731,855785096552431775),(1732,1441185969377550384),(1733,8523301092793580413097),(1734,954876382378442836),(1735,14351828114618972332050),(1736,486422848576331802),(1737,1711421190419472437),(1738,572007186159878197),(1739,96716353217666192903561253),(1740,1724948479962685481),(1741,1148548761964175519),(1742,1148540515224412334),(1743,1540297599524495430),(1744,8634067138824910708890),(1745,1035947767908507733),(1746,12215083159),(1747,842270998262964375),(1749,1144050659827368025),(1750,1144050659827318879),(1751,12544930007587377627204),(1752,1144037464882528345),(1753,1099005316765728931),(1754,1035951068121186399),(1755,14094366441082954178654),(1756,1053968770869780564),(1757,136354475868249),(1758,9372067508911936708777),(1759,990912328102305951),(1760,1062978719843868847),(1761,140204444205231),(1762,126458065649748),(1763,1148531167496462499),(1764,68311909709049317496742046),(1765,544994934445768757),(1766,208922913546325),(1767,120410684645538),(1768,120410684907682),(1769,9408830389920309264546),(1770,136351656124469),(1771,113263121064133),(1772,579423041886100376784526074018),(1773,113812272791734),(1774,94909827262544455701856282),(1775,116561655308377),(1776,1144050660230627454),(1778,8707921659766834151599),(1779,995400533492850834),(1780,8634062630276407222431),(1781,1414162722144469018),(1782,113812474093747),(1784,1144037463138041982),(1786,8707921672961711890605),(1787,972888033584619591),(1788,14020561447093085356134),(1789,14094366437784687730794),(1791,136352864993400),(1792,8117553796212875280533),(1793,106664910143639),(1794,7158192485145767100578),(1795,1062978718233108643),(1796,2843669000842955985489991652194061576083587227),(1797,15704367156),(1798,837769594772381754),(1799,131407344656581),(1800,134705007075522),(1801,9408879933363896836265),(1802,855784546461098150),(1803,855784546461147305),(1804,9408902456311715061933),(1805,554661520316097154998514925716),(1806,1035941175671111801),(1807,66498890031595840227934355),(1808,1035951066443391061),(1810,1116992771199557683),(1811,954863182198333499),(1812,846820508370924167308899942482),(1813,169328549183493),(1814,77077728922105571733528732),(1815,8302034753247350751389),(1816,1153051260938977448),(1817,139646433435705),(1818,1008908579635978298),(1819,9003002018649834406045),(1820,1720498215441129582),(1821,139652204838995),(1823,954865382094250042),(1824,1008922877246545978),(1825,106663500800151),(1826,76774390441858018972123294),(1827,900822188578897983),(1828,1523773),(1829,25502892124),(1830,1121500773102272662),(1831,1035951073825439837),(1833,8634062631925674623125),(1834,8523251547150365376687),(1835,9408897947763815579804),(1836,1035937873578999897),(1837,8302025745497400500383),(1838,136355146694762),(1839,846779546229661850),(1840,1053965472334954589),(1841,1058450378587398298),(1842,1035927978377003071),(1844,1053942376886542399),(1845,71938096822548198619160739),(1846,9187518984687434784937),(1847,140204444180655),(1848,14094366414690983952478),(1849,136354878521464),(1850,71938096854073946102120617),(1851,1144050657008746559),(1852,584377218714082317750443999394),(1853,116559507521573),(1854,128655343591482),(1855,828762948495548552),(1856,9371999958215322099796),(1857,128656283598954),(1858,1008922876978110518),(1859,855786745148760218),(1860,93700237423229859704143944),(1861,208922913620060),(1862,139650191056955),(1863,16643981373),(1864,1711496516697112668),(1865,67103463590368790980288686),(1866,12684927132),(1867,562184688034387744004010837196438090530844),(1868,986399931912011934),(1869,67405768890801585246396594),(1871,7600959373961925173337),(1872,1117005968963780728),(1873,8265096214806382395485),(1875,572017633064091710),(1876,589325654989379256912581017763),(1877,140754602909903),(1878,1008922878186070088),(1879,23019094069),(1880,7969930302378097582276),(1882,999919528095088794),(1883,71637525696215513090637978),(1884,1414164371814653994),(1885,9445746397715938058441),(1886,63140905905992250138766586414599553028),(1887,3113005),(1888,12987516750764408815633),(1889,927837192025522216),(1890,175926021652497),(1891,927837192025522249),(1892,571695479645807662086129040510033537843204),(1894,67103463621887390765170847),(1896,1071985918628880557),(1897,8670969634170040967327),(1899,1062978719373877406),(1900,8633995072433504403602),(1901,123157785346099),(1902,11806461176817845182512),(1903,116560447037494),(1904,61662227409873643769290908),(1905,1860040527677186101),(1906,115464222261395501860978719),(1907,846779545692692634),(1908,1058466319895347356),(1909,11437526295343385714710),(1910,1035951067718533209),(1911,589330491430671611160809824443),(1912,126451958202425),(1914,126456052408487),(1915,604181238171977665223073497274),(1916,1297089471455658007),(1917,1098998719897477277),(1918,1855516035516899364),(1919,127008761045163),(1920,114855553759713339007811676),(1921,1603389776487792676),(1922,1153061708312797359),(1923,1040455771756970130),(1924,9408911456362869244086),(1925,11364149204890700701749),(1926,8744598961936791732378),(1927,93700901641122298884218921),(1928,140754603040990),(1929,15906152610),(1930,67405768890801585246396563),(1931,604181842671807983931708924090),(1932,927843789497942077),(1934,8781708649257691111597),(1936,1053942376483864633),(1937,140754200232105),(1938,11364248258245455994916),(1939,16711950505),(1940,136905574064311),(1941,140754200305833),(1942,7969930302378097582216),(1943,1144030867007455301),(1944,1878129702909657138),(1946,123156577443936),(1947,102265856516154),(1948,103371791662200163794763798),(1949,837723412935360562),(1950,139649252048969),(1951,139651399876734),(1952,72241951798120116749811859),(1953,209465086058549),(1955,52178243255081260601996605983754985491),(1956,7010605019008362463400),(1957,572016532612694076),(1958,175925887434769),(1959,136351924936762),(1960,1720444883556876335),(1961,1585320401323098143),(1962,3615998734345674645557),(1963,8781505959783715618859),(1964,66195846807381092649484442),(1965,136905574064329),(1966,1040455773435093154)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2268766 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180c3068a571055 0x36a61c2873c9057 0x3b626f1c2ab1d35 0x2c066448e991602) (w 0x32ea690c3851a41 0x36ca65dc297069e 0x1abc5014db38562 0x37ce39f870a9bdf)) (q (w 0x3c226fec61707e9 0xfd431f4e238d86 0x15941dc88e89c7b 0x394639e81711996) (w 0x3a4a5bfcb7f19a9 0x198a733c61705ca 0x309c21f8ccb00be 0x3a76470895c8cc7))) (q (q (w 0x3046669834f1821 0xa3425789ff0671 0x33242c485570432 0x35147478d7a93ff) (w 0x325c752c96b12b2 0x3b2e34289b09d67 0x2c4414a8eb3192e 0x32403e86170df2)) (q (w 0x3ace2628d65017e 0x311c5f984af0db9 0x9c419e83350232 0x3b3e37686f11dfe) (w 0x3acc15581e701c5 0x1cc44ff8ecf1aca 0x22643578b7f19aa 0x2c1c2e085c30b72)))) (q (q (q (w 0x112c30c84349133 0x1b0c76689d093ff 0xb3469e837f0556 0x185c17246c38e9e) (w 0x1b7412a824885cb 0x122c32381e90522 0x1fc09085650906 0x2dfe64b8dfe8493)) (q (w 0x92430c864103b2 0x92666a84c51992 0x9242ae89ed13fd 0x1cf41c18cd505ca) (w 0x22643a786c30d5e 0x399a124cb07098a 0xf663a783d9189e 0x300403e812116ed))) (q (q (w 0x1abc5868cd511d2 0x17042e185e71bae 0x13141248c4f07b2 0xe0478a807c8493) (w 0x185c0e8801687b3 0x17042e1892c83a3 0x314c1c1892c8d87 0x1ae41e786c31dde)) (q (w 0x191a124c2490c2a 0x22660ee86411bfa 0x29145c44b778d8a 0x33545bb8b7e9803) (w 0x1abc58385c30b82 0x375e577897896ff 0x3c5c0b886ed1409 0x1ea6fec4c50abe))))) (q (q (q (q (w 0x1ea733c6170c32 0x112a0d4ce670352 0x157478b8dfd0dda 0x1abc39e4dfd898a) (w 0x13142ae8c4f1bfa 0x2dda733cb7f0492 0x20ca759c3891c46 0x2e47598ecd861a)) (q (w 0x309c2b28de702e2 0x2dfc39e8249098a 0x335424586468173 0x1cf4759838503be) (w 0x3ace0418e509bcf 0x3acc1248de70171 0x191a05cc4c516fe 0xe24711827d07ea))) (q (q (w 0x308c5194ecf8e7a 0x3b566ff8c011467 0x388c76786171409 0x2e476a4ecf8e7a) (w 0x159c5838dbb0492 0x1ce205cc6af1cce 0x15746278dfd0e86 0x92426280b90b06)) (q (w 0x50c71e40b996fe 0x13145bf8c53189a 0x2e435c86150492 0x47608e8cca8173) (w 0x28d2124c2430db9 0x28d614c8341060e 0xcd25bfc34712a9 0xac400a82231b8e)))) (q (q (q (w 0x82c12986dc9bfb 0x2b9c4d54e3d8522 0x192c32a898495cf 0x2c1c73980b91ccf) (w 0x5460840b98172 0x2b6c32689869823 0x1c0c4308a4515ce 0x47c4e84ae79372)) (q (w 0x34f46a086b70d6a 0xeda76ac2cd0556 0x120c36e8243049a 0x48418c8f410aca) (w 0x1944183894c876f 0x21dc53187031de2 0x1efc4b34ed99c96 0xdfc76a4eef8c96))) (q (q (w 0x3bce32689889dab 0x259a124c2490cf9 0x3c2632589771a26 0x351a78acaf307f9) (w 0x351e35f8439141e 0x10cc08987a519b1 0x3366349855d0abe 0x3a8278bc88f13b9)) (q (w 0x21d44a24f1b8c26 0x15ce26285729e3f 0x324799c53909f9 0x1bc456f8ee09e83) (w 0x185c30c807c95bf 0x15ce2b980b89dc3 0x2b3a7a2cb9b0171 0xfbc1e04f5f8dda)))))) (q (q (q (q (q (w 0x2b3e567807c9ec3 0x3d0605c84c51e81 0x112622684490bb1 0x1c0a7b1c3b917f9) (w 0x3d827b2c30310c6 0x3a1c1ec4f679dc2 0x25da743c5571992 0xdfc6f14b7f96fe)) (q (w 0x3a4c00a88d09bc7 0x48a749c559023e 0x3da602f842f00f6 0x3dae24583b91995) (w 0xba64aa82e912ed 0x322247ccdd511f1 0x2eca7b6c0830872 0x184c0094bb38a72))) (q (q (w 0x2b3c3614f6f9a8e 0x2202361c6150d72 0x170430e80150d82 0x3bfc33d48818b86) (w 0x276c16c8e9c959f 0x2da4430885f14ce 0x3dc60208b5c9d3b 0x1f273ac28f1ce9)) (q (w 0x3dce7b08ab303c6 0x3dd63258eed10e5 0x192c7bbc6851355 0x2b7c19f8f759eea) (w 0x2e40208b5d0952 0x26e427883810b82 0x22a452f44f194be 0x1bc42e185c109e2)))) (q (q (q (w 0xa5c6bd44f18702 0x251470b896b1baa 0x3b2c74789ad0c9e 0x2fc27886f112b2) (w 0x297a278cb070702 0x13c2454c4170082 0x2e4262855b1ee6 0x397a278c5730dda)) (q (w 0x1bc406684f11a86 0x131479983810ae6 0x78c3d444f18172 0x22a20f1c6ed1566) (w 0x14e427e8e011ec6 0x18a454c0b9098a 0x70c21786d11cf2 0x78401e81db0822))) (q (q (w 0x380406680e31ec6 0x1cdc262853909fa 0xd6c35b80b9070a 0x19dc05f8f32807b) (w 0x25644bd8ecb1baa 0x1314278803d1152 0x2e42b981e30de2 0x3b2c6bd403d960e)) (q (w 0x2fc17b8f7512b2 0x1024205850101fa 0xf0419f80510dba 0x1bd437882951ece) (w 0x3a6c74388ed0672 0x13141c08de30432 0x155c35b80b9160e 0xf4664828d0aaa))))) (q (q (q (q (w 0x78e7708f7281c7 0x26e47ba864b16fd 0x386c18a80f88433 0xc340208e7e885f) (w 0x78c52f821909e3 0x15ce14c85d48433 0x25142b984f112d5 0x3cec25e84bf0c9e)) (q (w 0x25ec76589ad0532 0x86446188fb12b2 0x159c2678d5b01c6 0x78c5948b070b16) (w 0x131405c803d0aaa 0xfc29c8416807b 0x367400a80e39a72 0x170c2e080b9007a))) (q (q (w 0xc542078b56807b 0xa340f081d50dba 0x311c1af8d5b1d52 0xe046fe81190446) (w 0x1adc2e185c1160e 0xc520eac0b90a72 0x78e07c85450082 0x251210cc53911da)) (q (w 0x15ce52f82239866 0x3d7c09e821909e2 0x7547298b23168e 0x1adc63d8b070a72) (w 0x368405c83d300fa 0xab417a41d5807a 0xa0a2eac38503c2 0x8620f0c38503c2)))) (q (q (q (w 0xa3410b81e11ab6 0x7542c58cc909ea 0xf4c58386b700fa 0x278201ec0b9007a) (w 0xf45b2864b1516 0xf62e185c1160e 0x10fa0eacc0110c1 0xacc1c0833717e6)) (q (w 0x78600d8121182a 0x2eca10bcf410079 0x86601e80b9098a 0xf7460088190a2d) (w 0x3c3c4a246778c7e 0x300452f87cb12f6 0x22a65fe84170082 0x2644b586571269))) (q (q (w 0x300445a87cb1baa 0x2acc5888677038e 0x166c05c80db1152 0xf642b38b070d6e) (w 0x17042e180130036 0x34427586ed0032 0x85c2ab84f7017a 0x86437884c5007a)) (q (w 0x8667a2803c842f 0x101c18a8ce90ae5 0x155e2a280f91c36 0x356c10c86ed09da) (w 0x13147008b070d6e 0x45c0f080b518f6 0x4c05c82171b42 0x2d62e085c3007a))))))) (q (q (q (q (q (q (w 0x8120eac1d50e05 0x8660ee81e18082 0x191c12984050db9 0x101614681dd0432) (w 0x7566118c1303a9 0x25144ac8c7d12f5 0x3bb20eac40503aa 0x2dc2ab44058c96)) (q (w 0x2c1c26281d50c3e 0x13a42b380b90d6e 0x332410b84f309ea 0x170c009801b07b2) (w 0x356c01e80190b82 0x3cca01ec0b50b16 0x157c39e8381027e 0x1adc04080b9098a))) (q (q (w 0x375465d40b5807a 0x2de4ac8ecb12d6 0xf435b83810e79 0x85e29c8d2c83ab) (w 0x48c7b588e90ae6 0x754644843f0b16 0x1624040803d098a 0x2e435b8085016a)) (q (w 0x14e42174123960e 0x332c09f83d9831a 0x36a4091801b16b2 0x1adc05a858b03aa) (w 0x2e426280850102 0x3ac205acb07007a 0x12a42094123894a 0x5421f803f1a72)))) (q (q (q (w 0x27b408f8e990246 0x756262855d0abe 0x2da209c0171821 0x38407c40b794be) (w 0xfc405b8315017e 0x129420d84110082 0x104e29c818d0826 0x332a217c3830e79)) (q (w 0x13ce00b8ea11d26 0xfc41ec80bf016d 0x106c20880e10082 0x131420984f3094a) (w 0x332476a858b0ace 0x2c1c05a853903aa 0x159205bc03d0172 0x75618c81210246))) (q (q (w 0x1ce47b586cf0821 0x47c1c1842f0aca 0x131429c81d5016e 0x15ca05bc03d0172) (w 0x1abc64041d587e2 0x5c439c873d0d9e 0x14e427e8123027e 0x2e4262855d0abe)) (q (w 0x1cf2091c0b7007a 0xf439e44138712 0x187e7b585648aaf 0x85c2ab867782e2) (w 0x13142098eb30ae6 0x2dc05a803d160e 0x13dc2a244138172 0x1ce463682b502d6))))) (q (q (q (q (w 0x85c020841b0d9e 0x1abc35a857315f6 0xf458384c50826 0x16242c580b7016a) (w 0xad605c85390246 0x106c208804103a9 0x3dc42b941d5894a 0x1cf439c86af0d9e)) (q (w 0xad40ea8afb070e 0x2d401e8b07098a 0x48c2c4858b016e 0x335a05ac0b90a72) (w 0x192c77840b783be 0x3a920eac7030247 0x2564765896b052e 0x106405f804114be))) (q (q (w 0x12946d2853907b2 0x122c4ff811f0232 0x15742af89ed162e 0x2e405a8b07098a) (w 0xeda15ac03d1a7a 0x369407082b31e1a 0x10bc1ec8d3d098a 0xad42c58cc909ea)) (q (w 0xf5c583803d1a7a 0x304215ac0b9016a 0x332408f8ed509e6 0x1ad42ae85650632) (w 0x131415a8e0f0d6e 0x2d41e9803d160e 0x24c42b942b58172 0x16420c86ed0082)))) (q (q (q (w 0xad47298b070a72 0x129404280830916 0x131405a855d162e 0xf6202cc0b9007a) (w 0xc662628ddb0cc6 0x335c58082eb1241 0x37b424b85730ab2 0x2bec203840f0082)) (q (w 0x63418c838501fe 0x2c1c262873d1bd2 0x2e41eb83d3007a 0x13a42c582b51ca6) (w 0x151202cc0b500b2 0x59c2b980ff8082 0x1adc35a8565184e 0x394c02c86af1c1e))) (q (q (w 0xf458384c5056a 0x3a8201ec0b9016a 0x38a02cccd51c3a 0xf3c34b8f6f1b3a) (w 0x170c2e080b9007a 0x1e9470c8e56816b 0x13ec27e86ed019a 0x38e05c84c50a72)) (q (w 0xf20b3c11719b5 0xbd45fa40e381c6 0x218437686f11946 0x441798703146a) (w 0x314400a8b6311a2 0x367466988a50026 0x131439880e316ca 0x170c2e0803d0d52)))))) (q (q (q (q (q (w 0x328a15ac0b5160e 0x1bb4430873706c2 0x2d8c0088a350bea 0x334c0098d3b002a) (w 0xad40718b651b3a 0x170401e86a9098a 0xad605a8b070b86 0x914121820518a9)) (q (w 0x19f45b288a51a72 0x22042aa87a5183a 0x2d415a858b1992 0x1704583803d0d52) (w 0x335470e40b58b86 0xf43548d4f079e 0x9162e185c1160e 0x2e6c77d8ee900f9))) (q (q (w 0xf4c2e1803d056b 0x19ea175c0b9016a 0x38b2179c6d304de 0x39ac52f43198f4a) (w 0x1aa4361807d044a 0x2e41e985c30b82 0x3a746098ce4844b 0x82c4dc8283038e)) (q (w 0x39407380db0ce2 0x387c0e2856301a2 0x89400c811702ce 0x1cc4122835b098a) (w 0xbcc05a84f909da 0x1bb418c805d0d52 0xf405c846905d6 0x23941028a5e81cb)))) (q (q (q (w 0x2b3c03e81c5081e 0x39476b86dd0cf6 0x9141e985c30b82 0x17435482f3016a) (w 0x11a417586ed0632 0x3dc2072c03d0172 0x1f0443a89450d7a 0x1a0c368881f10ee)) (q (w 0x3754599896a82cf 0x24840be80d101b6 0x3b5c704807d02a2 0x25644bd829902ce) (w 0x170c2e086a901ca 0x9141ad83d3160e 0x2d427c84ed0de2 0x11a417586ed0632))) (q (q (w 0x1b6a072c03d0172 0x59e3d28063051a 0x896202864b05d1 0x25ec65187df1afd) (w 0x156c0a8817d044a 0x8cc34086831baa 0xd8413c8dc1032a 0x33477d86ed0e6e)) (q (w 0x3945ec8b6902ce 0x2c1c01e84690d52 0x396122835b0172 0x2d9400980150051) (w 0x2c1c2e185c1007a 0xa605c80b507a6 0x39466485551839 0x1032014c03d0052))))) (q (q (q (q (w 0x2d63d28063051a 0x2812072c2850745 0x2040428c530c2a 0x6563418f0882cf) (w 0x2d408b807d1dae 0x40423484c509fe 0x382205ac081027e 0x11a405a86ed032a)) (q (w 0x59c1e78081010a 0xf434986a91b52 0x1314014855f0202 0x382205ac0b901c6) (w 0x364434182b50dda 0x25644bd896b06c6 0x21405c8469160e 0x1aa46d483cf0102))) (q (q (w 0x157c080803d0d26 0x2d605a84c50052 0x38e4a485e512b9 0x217c52289db05ae) (w 0x1c0a0cacb6910c2 0x7cc4bd4225880a 0xbdc0ca822512b2 0x3244908be101a2)) (q (w 0x95c0d981c30a72 0x1f439e836106b6 0xa3476b86f50ab2 0xc647688c1d0436) (w 0x162c66487a5031a 0x36a40b380b50ace 0x11a43548081079e 0xa458380b9007a)))) (q (q (q (w 0x275c5838058816b 0xa43548cd9016a 0x81202cc4c5007a 0x331419d82911d2a) (w 0x34e433e873d0ab2 0x88466a86f5114a 0x2c1c6a38f170c26 0x1aa42c587a51916)) (q (w 0x1854498418d9992 0x34ec7a18f00832b 0x10e412441c399a6 0x70c750421b894a) (w 0x1e9410d8c8b0ace 0x6343548cc90b16 0x2e401480b500b2 0x24820e1c03d160e))) (q (q (w 0x3240f140d981b2 0x5ac1c38c9d0a72 0x6340e1807b0e7a 0x2d40148b070172) (w 0x162c3d28c8b1da2 0x164664803d0d52 0x16e43a18eba8053 0x3b8a014c0b90052)) (q (w 0xa147ab403d8c0e 0x774376864080b3 0x2ac432340b58bc6 0x206c37583dd0fa2) (w 0x25d205cc3631a8a 0x180c55a418d8a3a 0x2a543be82d519f6 0x372a0e1c4b30f9a)))))))) (q (q (q (q (q (q (q (w 0x264c4a783070d0a 0x3d946ff41e3932a 0x3a0c342883f0aea 0x38120f1c9b703c6) (w 0xaac0f38b6f0c2e 0x78e1c086fd03c6 0x218410dca451201 0x78c6ff8ce5048b)) (q (w 0x170452a8dcf16ee 0x78e01489b70b86 0x48415988571cbd 0x1b6a124c01b0052) (w 0x71414182530e62 0x77410c86b710b6 0x25ea12bcad1051e 0x28cc4b542839856))) (q (q (w 0x181c25980b907fa 0x1adc5b482831cba 0x381205ccc49136e 0x2e40f38385055e) (w 0x1ea400d824904ae 0x166c01481e315a2 0x2ffc4c940b98b82 0x28f467d41e3932a)) (q (w 0x2e8c4c8424990be 0x2b72141c99504af 0x3ab47108225161e 0x8964db8ae71372) (w 0x89452f81db1a2d 0xa405c859b0506 0x206a0edc0b91ce6 0x12cc1f1860d1db6)))) (q (q (q (w 0x3ab47308e210aea 0x76c1e582571db2 0x2e401489b70b36 0x89606382c483b7) (w 0x1d2212bc6e9097e 0x143c14e829b07ce 0x1d943c282570ef2 0x299c51e8b950eaa)) (q (w 0x217c53186890d0e 0xc1c2fa887310c2 0x36e44c8894f069e 0x245c473898f1326) (w 0xa6c4ef4257915e 0x2543448687053a 0x254c1f389d3164a 0x291425989a3134a))) (q (q (w 0x127c0ab89d88507 0x17642ed844908de 0x3b0414185751212 0x293c67d8d1f1966) (w 0x21a45168a3d0eb2 0xfe412c886110be 0x2e412b84b303b6 0xa0e014859b136e)) (q (w 0x33942f484f11371 0x26dc2cd82570506 0x95e01481db0172 0x2e9a141ce211d21) (w 0x33ec2ec8f5307d2 0x2db454a8759186e 0x12cc637887710f6 0x269c4d689950aea))))) (q (q (q (q (w 0x95c47d892b1362 0xa44db82590b36 0x2e60ed83f90172 0x191c5c384091591) (w 0x9f413982330e12 0x2e40748dc30e7e 0x2e62e080290d6e 0x384c0e38c671289)) (q (w 0x143c1b183dd15ee 0x28f44ed861512d6 0x19ec13b8ab283b7 0xd0c18588730d06) (w 0xf3c01489711276 0x95e30a8b110d82 0xc0432081e7137d 0x166c12b82490e06))) (q (q (w 0xf7430a8b110d82 0x76a124c0b916e6 0x15d43d3887119d6 0x269c4ca897b0966) (w 0xf3c2cd86150492 0xa44db80b90d82 0x926692896683b7 0x255212bc64b1bf2)) (q (w 0x26dc72782b596be 0xf3c0ed83cb0c96 0x268a0edc0290172 0x170450242eb8c96) (w 0xa407486150b86 0xc6665187de8617 0x370a1dbc03316a9 0x2e605c81db0616)))) (q (q (q (w 0x2e42e185c11515 0x17042e18b651c3a 0x2a2c07441db8172 0x17042e180b903b6) (w 0x2edc4a240b98052 0xc2e14f8f3083b7 0x78c43086151945 0xd0c18087bf053e)) (q (w 0xc0a1ecc97112c2 0x1c0c17b8ecf17ba 0x181c2ba8cfc87c7 0x26c44b58ecb0966) (w 0xf8c4d3899512f6 0x9f41398167048a 0x1b1c3a786c5070a 0xa44db80810172))) (q (q (w 0xf8e2d28a3082cf 0x59c202c0291739 0x192c1248282880f 0x1adc6d483cf0493) (w 0xa44db84070172 0x36a412b428382ce 0xa0c01489b70d6e 0x2452141c1670172)) (q (w 0x2df41f18775165e 0x21dc15182a1152a 0x230c7658c6f196a 0x12cc2ba892b11f6) (w 0x25ac1f1c9b10c1a 0x26541e786b71b52 0xa0c4d389ad0796 0x2e401489b702ce)))))) (q (q (q (q (q (w 0x1a14689416784b2 0xb5a12cc965134a 0x1a1c3448325014a 0x233443987d513b6) (w 0xa7c180886110be 0x264c4b083430f7e 0x296457891712e2 0x29143ea83431921)) (q (w 0x96612c89748507 0x3a436280b91405 0x26220b3c02902ce 0x7641e243cf879a) (w 0xd8c4b444078c32 0x168467d440992f2 0x1d240698020881b 0xcc1a640218ee2))) (q (q (w 0xa5c467434d806e 0xfa61f4840c881f 0x18e416a83e70395 0x10d40ec8cd6881b) (w 0x159c49d897f13da 0x291456d86570caa 0x25841ac87bf10c2 0x1abc39e80291326)) (q (w 0x34c06244138172 0x1da43c281cb05ae 0x30dc6ac83c90eaa 0x10be5228a2d0966) (w 0x24fc4f684070869 0x2e456d86570ace 0x1efc4308a4518de 0x2e439e838319aa)))) (q (q (q (w 0x2d7c4a4443582ce 0x1abc01484351d0a 0x10541e18908886b 0x28b402083f1094a) (w 0x19544308943130e 0x26944b487bf0cae 0x1cf41c18cd5086a 0x104c0b386af0172)) (q (w 0xc0a209c029136e 0x1bcc7ae864103b2 0xe2412287031ca2 0x104c71186af0e7a) (w 0xa44db81670172 0xe262ba8b3a8607 0xa44db82490809 0xe0c19b42498606))) (q (q (w 0x389c0524303823e 0xef418140a592e2 0x1ad44e88303823e 0x59c05c8d3d0556) (w 0xef612482cd0052 0x309a06dc0db1ab9 0x2dc41986f31bce 0x37b439e838714f6)) (q (w 0x1c0c17b8ce505ca 0xa4480887714c6 0x2e439e838719aa 0xa44db81670d5e) (w 0x91205bc3bd0492 0x752122c3bd0052 0x2dc0148245136e 0x29147658714816f))))) (q (q (q (q (w 0x91601489950aea 0x66c11885a1193d 0xa5c45e81c3015e 0x1cf44b58dd506c2) (w 0x23ec46186af1a7a 0x3d4c3ef87cb1256 0x3a3c05c8245105e 0x32bc25985770f82)) (q (w 0x256456c887716da 0x2dc4ca89a70aea 0x25ea0cdc029136e 0x2b64438819b007a) (w 0x15d44d884b312b2 0xa405b89a7132a 0x1fec2128a0a807b 0x2db45be88451616))) (q (q (w 0x31bc34c887710f2 0x15d447d88c307c6 0x151c4d8860d0966 0x91440c89ad07d2) (w 0xf405b8995134e 0x3a820cdc029136e 0x34f415586b50606 0xf41e5819b12d6)) (q (w 0x59c05c8029016e 0x840698d2e807b 0x863b487650ea2 0x1cf205bc2fd081d) (w 0x2e401e819b8d52 0x1f6c1c4842e8387 0x5400b88030062 0x276c25989110026)))) (q (q (q (w 0x21ac3b0880f10be 0x28b4484830106c2 0xa41ac87bf10c2 0x5469d8ea30706) (w 0x26dc2e98013002e 0x70c1c1802902ce 0x1bd409088348387 0x37440a185650dda)) (q (w 0x70c35f8439141e 0x27420a1c03d0172 0xb341bf82d31da6 0x8c630d89f48387) (w 0x59c05c81c30285 0x8c442a4143807a 0x31c408c812100c6 0x283c6e88dd30aca))) (q (q (w 0x50c78d86bf0872 0xf40b380b90052 0x18541c3892c8287 0x19020e1cc530d72) (w 0x69c0f4423195d6 0xb542ba80e2848b 0x217c52289db180e 0x2da44dc870310c2)) (q (w 0xd841ec8641038e 0x2e462986b90c2a 0xa40a1803d136e 0x38c4db825681c7) (w 0x3872071c0290286 0x38c0e1819b070e 0x38e05c8167007a 0x18545068f1d0461))))))) (q (q (q (q (q (q (w 0x1e9459b42318872 0x275c2b28c71022e 0x10e435f80291eda 0x192c77882e88493) (w 0x9243798bed0d06 0x38c35f82d30462 0xf401489b70172 0x2fc0ed40e38286)) (q (w 0x214c58182f705fe 0x21dc0e383f516da 0x1f2c3d386410c7e 0x25ac14f8ca30aea) (w 0x3a840e1817502d6 0x26544d389b702ce 0xd8435c861512f6 0x38c1e58c53189a))) (q (q (w 0xf40a180b90052 0x38c1e586b90462 0xf6014803d0286 0x1452071c11f1995) (w 0x3da421f41438fd2 0x4c6658c890026 0x76e39f803c82cf 0x3a2118c3b907e9)) (q (w 0xf405c81db16a2 0x170c5b8403d8052 0x8403889fc8173 0x1484467860f0c22) (w 0x1d0c01e41db8966 0x95e36287348493 0x924169c6b70e69 0xb52174c03d0b72)))) (q (q (q (w 0x2d4217ec3fd154a 0x213a181c03d0b72 0xd6600b8013002a 0x35ba1dec37f0e71) (w 0x72c20683e705a2 0x1da20e5c5210966 0x1da2168c6870d12 0x21cc38a83510afa)) (q (w 0x3872168c76305a2 0x924174877b0606 0xc0a1e5c2491d56 0x28844bf43038492) (w 0x363405285270312 0xf663258966814b 0xf8e43b8a631ddd 0xfa601e85b90e69))) (q (q (w 0x2c92185c30b12ed 0xb44185860d0396 0x1d8455f8cb31d8a 0x291441e89db147a) (w 0x219c42f886b145a 0x12cc18087bf10c2 0x1a541b083d90a42 0x16e42a380a507d2)) (q (w 0x16e439c8029007a 0xa6466940a5807a 0x1bdc17882f7119e 0x5410181671056) (w 0x363400b88a518a2 0x29405c873516c6 0xba401e85b90606 0x2961e582490052))))) (q (q (q (q (w 0x15f40ed86af1355 0x28f43d383490e6a 0x217c52287d513b6 0xd8c3df88cd10c2) (w 0x22fc01e85b91e42 0x264c290892711ee 0x2e44b4829f0052 0xba4052835912f2)) (q (w 0x92475583cb0492 0x6245108ef2814b 0xc0c4d6803d0b72 0x2941748ea10492) (w 0x2e60aa8ca0814b 0x2961248eab0149 0x59e62983850385 0x2eba0e1c6c11b51))) (q (q (w 0x235436d41cb8946 0x3c4405241db8d22 0x296124803d0b72 0xa42dc8def01d1) (w 0x2652014c03d014a 0x298c2f4403d879e 0x1bc45ed892c814b 0x55c16b42038dda)) (q (w 0x1cbc0bd415982b2 0x1f3411d42498e5a 0xb0c6cb8d7c85a3 0x21f43e087cd0ec2) (w 0xd3c1b68ad90476 0xbc65428e4a85d3 0xbe41ff430391fa 0x15d42f288770532)))) (q (q (q (w 0x25b41a389971352 0x25f437886ed15c6 0x3a438780eb001a 0xc4c38887450626) (w 0x9bc13983348617 0x132442843cb8526 0x12542ff43cf898e 0x2c3c68f43d98912)) (q (w 0x171c01485ca87d3 0x1bd437b83c087ff 0x10160bb83fe8783 0x103637886ed15c5) (w 0x1f4a207c3dd169d 0x3c9c79f4413869e 0x14a44d4842587f2 0x15d426e442f932e))) (q (q (w 0x10bc21289a91c76 0x2db44cb83f91e5e 0x10be32a89b4884b 0xc4c79e4425884a) (w 0x11be6a489a0886b 0x10d621784351a01 0x254c4b2836d15d1 0x2d2470687248913)) (q (w 0xd045358ae48947 0x256c458896c89d3 0x25942cf896289db 0xdb4371888489e7) (w 0x301419b45559532 0xa5c27445579a82 0x15661388ac889d3 0x2e822adce8d183d)))))) (q (q (q (q (q (w 0x1ac46b945778966 0x16961b689628b43 0x38322dcc6851339 0x16822e0cc9b1d1a) (w 0x16861fa8d4d010a 0x170e1b083350b81 0x15da2e3cd0d15dd 0x33ea2e5ce3b0052)) (q (w 0x168c4e2460f8b5a 0x184e259898e8c23 0x35b231cc6591305 0xdb47a546638766) (w 0x3d2a34bc9651352 0x1a662b589a10b4a 0x2a9a331c6170cc5 0x76462f46c39452))) (q (q (w 0x1bcc26584cd1e0e 0x3d740f28c5e8d8b 0x24fa363c6f30996 0x338462846398c72) (w 0x1a9c59586788e5b 0x794320477b96e6 0x1f4e2cf8b848f53 0x16e23fdc05d0b29)) (q (w 0xa4a407cbb90052 0x343a257c4af00c2 0xa44b1481b8a66 0x20ae2d1859d12da) (w 0xff2050c0a10c49 0x28406282bf1ad6 0x113c3b287550f0a 0x1c5426e8241026e)))) (q (q (q (w 0x291451684b500e6 0x246c014892e8143 0x1896442872a857f 0x1c8a12ec25d182d) (w 0x12bc6b9472b8ed6 0x15d44cb44af970e 0x20d60a785968ed7 0x178a1f4c3e90bd1)) (q (w 0x211629d883f8df6 0x334a427c64b1d41 0x2342428c703060e 0xfc01c8e9f157a) (w 0x146c00a80170026 0x1064291884890a7 0x1c243a286cf1a76 0x214c42a8d790dda))) (q (q (w 0xfc01c88a50c8e 0x146c00a80170026 0x209a429cc390d9f 0x1b3c4f0864f108a) (w 0x4c01f803908ba 0x212428d8015002e 0x1b3c4f0884f10a6 0x3340c580f68d9f)) (q (w 0xbe414b8412904f 0xaac722484f86da 0x5c00a80131806 0x21564278cd290a7) (w 0x7c2b4859d10b9 0x278462b88491a76 0x1cfc6428a13123a 0x214c37880291516))))) (q (q (q (q (w 0x5400983111806 0x14f455e4569802e 0x215e3a28a2490a7 0x229432286ed16d5) (w 0x5400b8013007e 0x2a9a42dcec71872 0x2752433c4b5146e 0x3432388231e32)) (q (w 0x3a8c433882101d2 0x1d1439f8d3b1aea 0x1b3c01f88a510b6 0x7c1e685690ba6) (w 0x7e00a80170026 0x334a433ca8b1871 0x15a42e98ec31b32 0x2a7c2f188671aea))) (q (q (w 0x14ec42d87451a76 0x7c37d85690ba6 0x212200fc8671aea 0xfc01c801f08ba) (w 0x150c00a80170026 0x223222ec01f1092 0x1b3c55388870eb2 0x106424c85690ba6)) (q (w 0x214c69d8d2b1aea 0x212401c803f0a6e 0x54009845d003e 0x2fc42a485b802e) (w 0x200c3ed803109fe 0x131400b80150026 0x314427a854490ab 0x5c00a80130072)))) (q (q (q (w 0x20842628cc710aa 0x34ac20b8d7510b6 0x174c22e86fb0a6e 0x7c42488530ad2) (w 0x5c009803f0072 0x16b45b3401f802a 0xa64526403980ae 0x1c946348d88882f)) (q (w 0x2bdc303835888bb 0x5c009803f114a 0x2abc17a403f802a 0x1b3c57a435990b2) (w 0x38722a2c01f1d42 0x15147228aaf1066 0x5c00a801310b2 0x7c750871f18a2))) (q (q (w 0x3a8436787028a8b 0x3a842a28301003e 0xd644114545803e 0xd661b0836706da) (w 0x334c2b4c3070475 0x7c750854514c6 0x4c01887db1006 0x22941ac8017002a)) (q (w 0x5c00a801318a2 0xfc30289e08063 0x2184669801107fa 0x5c00a801310a2) (w 0x12ec00f8ea10d9e 0xc46ba8029123a 0x6dc52d83fc8023 0x3a840088c548027))))))))) (q (q (q (q (q (q (q (q (w 0x1a1c38a4011803e 0x11942c940158afa 0xe4200bc4fb09fe 0x125439c4031810a) (w 0x24f201fcddb0e6e 0xe1c008435990ea 0x24ac5fc89128a8b 0x1d0438445939206)) (q (w 0x1a1e2f7896c8ba7 0x1b3e00885bd17cd 0x1c9a3edc5250bb5 0x236a136c72304da) (w 0x200e01980350132 0x21c2410ccc91ded 0x4dc66148238fce 0x6dc004800f0586))) (q (q (w 0x4de25a8cac801f 0x26d2424c4ad16f5 0x185444b48518636 0x111c11a810490ab) (w 0x153c38d81a1075e 0x209443b83250646 0x185469441058fae 0x13f437785048343)) (q (w 0x1acc3588010846b 0x26542b6899e888f 0x36bc5b68d2689fb 0x141626789a90ed6) (w 0x2caa42cc1df0341 0x2cac7ae87778eee 0x19544c5485b8c2a 0x26d437084ad10cf)))) (q (q (q (w 0x1f242ad48818d4e 0x53407a455b982e 0x61c2ff860102ee 0x1b5628d87a50daa) (w 0x11543e4c85b16e5 0x1b5442dc6790db2 0x216a36ac6a70c2a 0x3d242dc6a70c2a)) (q (w 0x13b404c80bf01a2 0x1e940c3896d12b6 0x217c53389db10b6 0x71c36a87bf10c2) (w 0x7ec4da896d0602 0x220414881d903f2 0x12ac36c409990b2 0x163430040f58d1e))) (q (q (w 0x1c0c2f4851b132e 0x185404c864089db 0x291c27640998d4e 0x17f2276c149046e) (w 0x1a0c276818b019e 0x26400884a70db2 0xa3c18080f500c6 0x18544da88810522)) (q (w 0x26642c896d0d4e 0x17c07ac6150ef5 0x13b6147801117d2 0x156c2fec1c70341) (w 0xa1442c896d12fa 0x19e411487c88ab7 0x17c276855b0cf6 0x25b418086a70c2a))))) (q (q (q (q (w 0x106a276c29110b2 0x18fc04183f50a7e 0x7ec33c84570862 0x1a9c30a84ed00c6) (w 0x1a9c30a86410522 0x44216885483f7 0x1a9c276806303f6 0x1b5c369828f0522)) (q (w 0x265c2c68e3683f7 0x256a22bc51b0a42 0x13b64308a4513a6 0x3d7466c455b8e06) (w 0x17ac253801101ea 0x1a9c30a86dd0be2 0x44e08985628be3 0x80c4cb814b01fd))) (q (q (w 0x149c22b85211316 0x156c28d85f902ee 0x76430a86810456 0x61e3bb81870106) (w 0x24c44c585270ab5 0x1b44353863f030e 0x17c434186910f4a 0x7ec30a8b1103b2)) (q (w 0x21644b683010342 0x15b443185e8830f 0x3d741e789a1132e 0x265c05288768407) (w 0x80c0c3858d046e 0x7642f886830d22 0xc0430a8b110342 0x2640fd885912da)))) (q (q (q (w 0x12ac36e40a5936a 0x2640fd80a50d1e 0x36ba04cc6a7136a 0x2643a340a59e5e) (w 0xe6c1a7895a830f 0x2adc07a41fb86c2 0x1a9c33c867b0566 0x2adc28640f58c2a)) (q (w 0x265c29c80d9046a 0x52c0a7895b0712 0x1d840fd80f5066e 0x36ac3df886110d6) (w 0x120c33480110222 0x26a430a867b0cf2 0xa3c14286d90132 0x21644b689b50602))) (q (q (w 0x61c36d829100c6 0xc6460b40d98d4e 0x25b44be85c1053e 0x36422a867881eb) (w 0x1b6c142830101ea 0x1a9c30a89b50db2 0x3660c3885912da 0x1c0a07acb2b16e5)) (q (w 0xc0427689b51b56 0x26442c896d136a 0x18fa04cc0d90d06 0x1f400840d98cd6) (w 0x132c03dc07b00fe 0x167c4c7407d899a 0x116c59580d880ff 0x33c58640d98c2a)))))) (q (q (q (q (q (w 0x5a60b485f8830f 0x7ee1f783d30821 0x80e2b58d151761 0x28ea115c2291dcd) (w 0x29fc01742378996 0x155a1c4c19f0633 0x27b403d43cf9776 0x32c03d44558d26)) (q (w 0xe0c1c080108197 0x115e69987508703 0x1ff2255ccb11885 0x3d4c2ec810908da) (w 0xcd40b8839088db 0x270c41944cb8676 0x17c61bd8c6489db 0x42349c4630a01))) (q (q (w 0x1cdc5c086d382f2 0x30ec54c46d58e6a 0x1a0422d843c8daf 0xa5c237445b8cf6) (w 0x26bc4b688770c0a 0x1a6403c871d12b6 0xcfc1b08c210d2e 0x11bc1be835a88df)) (q (w 0x1a0c0288dbf093a 0x11be0b581790d2a 0x1a0c1b089e90e49 0x15b443f46978d2a) (w 0x15944cb89a1096a 0x1a6656186ef0df6 0x251c34c864b1369 0x18144ad864f0532)))) (q (q (q (w 0x5c40bc86970686 0x274a34cc6830d92 0x1c7644186ef948a 0xd844be87251296) (w 0x1dde1be86950d06 0x1ddc34b8699135d 0x1a66212898a8d2f 0xd84392871d12a9)) (q (w 0x5423bbc6950d06 0x3a9c102856701da 0x16440a8477b862a 0x1c242a0853b01de) (w 0x306a077c6f10ef6 0x3a9c2b3849d0c96 0x159478980ef0e16 0xcec0f686f10dee))) (q (q (w 0xd843bb838b0456 0x1b2433686950d06 0x5ac0bc81710d9a 0x1aac008846f0d2e) (w 0x1a9c3d2866b0d5a 0x10d421240ef8d52 0x7844e9898b10ee 0x3c4c327894712b6)) (q (w 0x26bc341822b03da 0x5c4335846f0d2e 0x1b3435486ab0022 0x3bc1c586ad0d4e) (w 0x1ab435580110d2e 0x3be35486a70cd6 0x253c2d6856d041d 0xe2e4a8895b1292))))) (q (q (q (q (w 0x1c52018c0830061 0x1ab400844359a2a 0x1bec42b446f8d56 0x7430c8c5e893b) (w 0x19ae1868d868b23 0x77c30b8641088e 0x21dc29d84248d2f 0xc3c3878bb9103e)) (q (w 0x25f44c58859081a 0x19141f7869706fa 0x77c30b8641088e 0x19141f7898b085e) (w 0x2d6a212c1df0c2e 0x77c5cc883301b6 0x50e0a187ba81b7 0x3264217c30d01b5))) (q (q (w 0x5dc0084425884a 0xacc03d46978922 0x3d6472f81ad0567 0x16f42df8010835b) (w 0x168c014895a8d57 0x1a144a1438d871a 0x1f0467a8b048d5b 0x37c01d46cd96d2)) (q (w 0xffc35b8a028077 0x2f403d40df8022 0x1dee53b893e8eef 0x24d23e4c36712e5) (w 0x105c4a747fd8cb2 0x216e4b8893b1322 0x25f44a38417135d 0x1fc4c6441792b6)))) (q (q (q (w 0x218e14c87ba80ff 0x1b0635f86c10021 0x220637b86f315c5 0xc665e2831915b1) (w 0xba614b830505d1 0x95c452c3830021 0x61a12bc73914e6 0x186403d41878766)) (q (w 0x103438748a98c2e 0x20c08e48bf861e 0x19da08ec4cd0036 0x37433584ed171a) (w 0xc4c01481df1102 0x19de10d8882899b 0x1334440cc630946 0x1a5479386b3088e))) (q (q (w 0x233e0748029001a 0x4744548b310351 0x29da0d4c6c50106 0x170412c821b1106) (w 0x22f41c6421b98c6 0x21dc76f86130f9a 0x23f430389011e76 0x318c5b485c11bf6)) (q (w 0x1f343088c0684b3 0x159c4218259110a 0xee410d81010ac2 0x18fc0e383dd07ea) (w 0x318c63585c10c82 0x1bb40d446118052 0x23f20d4c0830c22 0x6a42cd86118cee))))))) (q (q (q (q (q (q (w 0x3a4467800d18c6 0x3e20d4cf270052 0x1574613813f0be6 0x1c3c376844b13d6) (w 0xc4c2a08f2b0b6e 0x86a09fc4071ba2 0x17ce01489eb0202 0x1f343be82dd1dbd)) (q (w 0x96405e888501a2 0x191c2cc81c7029a 0x157c30f842b0ace 0x1bd410d81010aca) (w 0x74403d85f30c06 0x37442e088cf187e 0x4409f8b69080e 0xa400680e90352))) (q (q (w 0x166c3088c62817b 0x34008813f017a 0x2f60d480e90052 0x2e6209fc0851131) (w 0x133453d838f0dea 0x34467813f017a 0x2f618980e90052 0x1ec08e85bb1b79)) (q (w 0x190431f81d907de 0x2f8c37680291262 0x3c9c440411d8626 0x2f8c014840d001a) (w 0x360748313017a 0x3434a80b50239 0x3607480bd0a86 0x1c54745831f1771)))) (q (q (q (w 0x2f65dc89d2816b 0x2114006411d92b6 0x6a64158964827f 0x191a0e8c36d12b5) (w 0x104796421b888e 0x9666278b170906 0x281216ecca51351 0xd3c5ef438f82f2)) (q (w 0x2a0c16144078476 0xd3c14b8b348857 0x6ec3bc8efc899b 0x6ec2034599852e) (w 0x184643b8ad88be7 0x19de2ba890916da 0x1c603780710d49 0x3d2a362c5090e4d))) (q (q (w 0x16f45a6482b8a12 0x1d0439c87370b7e 0x17ca421c74b06fe 0x22f22f9c2ff052e) (w 0xbfc26642d185a2 0x22063da81c8899b 0x4ce099813b0fb5 0x226600886bb1261)) (q (w 0x17a2158c2b10565 0xace29084b3145e 0x22a6259852113f5 0x12cc2908a9d0bd1) (w 0x308c7248872917b 0x45e08b807a919f 0x1ea35ec6bd1131 0x26a2468ca5719e6))))) (q (q (q (q (w 0x368c4c8476b8ed6 0x2f641c386ce91ab 0x33429d80f68d9f 0x23b60888e6291cb) (w 0x8aa0e8c1d11291 0x70a480c147027a 0x70e042808107fe 0x492070c01901c1)) (q (w 0x6c09240198032 0x26e04d807a8037 0x1ea092c2af00f5 0x132403d40b38166) (w 0x2ee05d807a855f 0x1ea090c12100f5 0x46c03d40c98192 0x43e087807a8237))) (q (q (w 0x49203dc11500f5 0x131c1574115855a 0xab66c58114824b 0x1d7a157c1771a95) (w 0xaac2f844c78d72 0x17c65a182b08993 0x37623afc6a710a9 0x46c2f6485580fa)) (q (w 0x9d613a82f28bdb 0xc2a0cac6b90329 0x7433142f38052 0x13a617c84e88617) (w 0x3812331c4c51041 0xa5c39946b9822a 0xb4617c82d08e67 0x43e01d810f0eed)))) (q (q (q (w 0xb1a410c6ab0e71 0xba163c29d0182 0x25f2017ca2d0142 0x14944ba40a18052) (w 0x3302488c94b16be 0xdc43c589cd08fa 0x15a44f2826d0e46 0x298c3468a29147a)) (q (w 0xd3c381887310be 0x229c48788df060e 0x168c2bd85791296 0x15ac4b9802912fa) (w 0x25d429289751222 0x34d45ca80f29223 0x29146998caf1212 0x1d6c40c8a95145a))) (q (q (w 0xd8418882ef01a2 0x12cc28e85a314ee 0x1bc4453890f11be 0x25f437d897101d6) (w 0x1bec720897512ba 0x118248ac91112f6 0xf0c4b783dd0932 0x24245ba8cfb0bb2)) (q (w 0x21ec5b68a950eb2 0x25c47208ad910ee 0x6344ba89730b3a 0x25c407589150052) (w 0xbc4488897b0df6 0x24444bd86fb1c82 0x25741888bee831b 0xdbc392418d831a)))))) (q (q (q (q (q (w 0x11861b88b9285e3 0x1d941f28ce30e49 0x1c5200ac763002a 0x29142be82b3089e) (w 0x1dda227c5e910c2 0x9843b84911817e 0xab417a447f88fe 0x21144b8491583be)) (q (w 0x4fc4b9856b16ea 0x2db453185f512f6 0x346c4a589d310ee 0x25bc30a89790d0a) (w 0x3214649492192ea 0x18463be8610925b 0x3ac2b6818d052e 0x12d44bb8605125a))) (q (q (w 0x24b64b880e912e6 0x237c07584b70319 0x252a4a1c8a7121e 0x16b425a86050dae) (w 0x3a44b9892d12fa 0x25724bfc97712e2 0x150c4a1897f1682 0x12d4302864d12de)) (q (w 0x25dc074897112e6 0x3cda496c92d12fa 0x24b64bb892d108a 0x205e2ce88170755) (w 0x243c46f85c105a1 0x250e4be895d114e 0x366449b83131381 0x180c32086950e4a)))) (q (q (q (w 0x135c0e3877d0366 0x213c168823b080e 0x25742e08b6905f2 0x24b4453890f11be) (w 0x25cc014897d1296 0x63479441b38ada 0x6ce0d9897f859a 0x843928c69015d)) (q (w 0x317c6418695074a 0x1f043e68a950c82 0x101c0e381910c06 0x250c17c84b70476) (w 0x25fc4ae85c116d2 0x15f44b9802912fa 0x243c46f856d0afe 0x12cc4a5892d114e))) (q (q (w 0x25d40d9896f0a3e 0x15720c8c4cf1c7e 0x13146768663030e 0x6ce29d84fa830f) (w 0x1bec5a98663876a 0x3346b2497f898a 0x25fc02e8187076a 0x1bec26286f9022a)) (q (w 0x20e478184fa830f 0x274c49088770a6e 0x4fc4bc8685194e 0x1bec2b386030c2a) (w 0x25c4262892d1296 0x25d42b589730322 0x15ac4b98567030e 0x6444b8892d12ea))))) (q (q (q (q (w 0x13fc05f884e830f 0x159c453890f11be 0x25c4262894b0df6 0x25cc014897d0322) (w 0x61c4ae89750ad6 0x12740c889710a76 0x13340c3c19112e2 0x211449b894b12ba)) (q (w 0x1854468419199ee 0x21dc0c38e4a914f 0x25c41e6890916da 0x25bc2a089750322) (w 0x63438748d18a86 0x636468895d0622 0x3c9c5b6890912e9 0x10ac49b887700b6))) (q (q (w 0xbe42668ad91ad2 0x243c46f834f052e 0x6340c88971030e 0x10bc615405b9296) (w 0x257402d897b0de2 0x25cc54c80a0830f 0x188c3be84bb0a0e 0x298c51488950f7e)) (q (w 0x25ec43b88710f82 0xa459540a180b6 0x71c575894300c2 0x2dcc35386790cf6) (w 0x274c4bc86830342 0x2da472480a115de 0x28616686ed1296 0x61a0c6c56d005d)))) (q (q (q (w 0x16c7a740a18142 0x1c9a050c0a112ee 0x15a20c3c5b106e2 0x2d6c176419186da) (w 0x234629087be85db 0x2486721816f0035 0x2486490816f0031 0x1cea496c4a50db1)) (q (w 0xc14705473b8d56 0x2f8c56049438d5a 0x25fe342898692e3 0x2c24c5c6851325) (w 0x1a144d240b18b6a 0x279a4dcc5a30b6b 0x16a4dfc6850d1a 0x14b400689c185c2))) (q (q (w 0x121c54549c38052 0x37bc52486d9070e 0x271639f8d210d5e 0x16e24e8cb7905c1) (w 0x26e45c2856b027e 0x102443249d58b9e 0x29ec0e38285181e 0x197c3578ab30db6)) (q (w 0x1df42a786031652 0x15ac34184bb0b3a 0x289c43887e710ee 0xa6418b80290b72) (w 0x2ee2204c73f068e 0xb82204c40913aa 0x197e20485cf0052 0x197c2dc856b1669)))))))) (q (q (q (q (q (q (w 0x250c35683470532 0x102c36e44098812 0x111c1398e7f039e 0x2e6441981750022) (w 0xc340ef8ce1055a 0x23a470141cf8d06 0x102e06e8aff088e 0x179e06e85e71c05)) (q (w 0x197e29684c51995 0x102c1f883ef0bcd 0x15ac757850e8817 0x195c76545e78976) (w 0x382c063830893ab 0x12f43c587810e9a 0x2a4145816301ae 0x2e5428b850f0066))) (q (q (w 0x2ee44dc8a77117a 0x28f46cf85b90052 0x217c5318a671452 0x3b2c292870310c2) (w 0x16a054c5b5059a 0xbbc2048a0506fa 0x33e41888e0b0dda 0x250c35685b50152)) (q (w 0x2ef2054c40b039e 0x1ab20b1c7450622 0x3b2c0e783098cae 0xf74054878b82c6) (w 0x86a054c97f022a 0x4210dc2e306fa 0x86c17a81e70bda 0xbba10dcaff022a)))) (q (q (q (w 0x86e08a821b1956 0xb8e22389190c8d 0xb844418a451bad 0xb8c1c38bb914ee) (w 0xd843c58e490b6a 0xc444ea42e3839e 0x73c35682e305de 0x86e205821b022a)) (q (w 0x23341cd8287137d 0x375c5fd83670b66 0x21ac3b0885f1452 0x29145c484510e26) (w 0x366c2da42e390c2 0xa435785b9144e 0x2e2438982e31772 0x54c0e789430d5a))) (q (q (w 0xc6a2d9c861148a 0x2a410d4713869e 0x16cc2f440a992fe 0x12b429f81fb1316) (w 0x28aa10dc1cf1286 0x396c2dc45b38a4a 0x262c15985670ada 0x10440fd83c3162e)) (q (w 0x16d4256853f0436 0x73c4a18ecb0b66 0x2ee434a8617161a 0x86e1f788e90d5e) (w 0x16c155837d1c99 0x1abc10d816305c2 0x185c1f788e9161a 0x25fc20581cf0152))))) (q (q (q (q (w 0x20343768cf88153 0x2a605486b112fe 0xd8409083df0b71 0x9341218f490676) (w 0xc24765421b8526 0x2a64bf81cf0152 0x36220e7c3071c15 0x77c17a8e0b06c2)) (q (w 0x15c30f85b88487 0x124412180d11c86 0x1bcc35881df0c8e 0x90e30b86190dea) (w 0x90c356821b05c5 0x21437a86190c2e 0x217c51e8a29050a 0x73c381886b0ec2))) (q (q (w 0x90e0548ecb0a4e 0xfcc17181150435 0xf1431f86ad03ca 0x28a4230824314f6) (w 0x2a4293870310be 0x73c35880851772 0x1964356421b9d96 0x2a432a8eca8487)) (q (w 0xc3c206870a849b 0x93405487450486 0xd3401785b88567 0x262c4e18575149e) (w 0x36cc190402f8b6a 0x15ac2dc86c7023e 0x1e8401786fb016a 0x2db454a8a450eb2)))) (q (q (q (w 0x220c44382ab06fa 0x272c291805b110a 0xfe42da89b90812 0x1acc22386950152) (w 0x93470586af1772 0x196c356402f8566 0x9360ef8646816b 0x16d42b58b5f1c15)) (q (w 0x3b2c2938a490e86 0x271401485b90152 0x367c2da42b38d06 0x1cd442f8743147a) (w 0x73c1ee84910e06 0x3b2c29380b5049a 0xe1c1c28011138a 0x1a0c01485b90566))) (q (q (w 0x36a05ac02f0152 0x2e441fa821b061e 0x29ec12686f50c2e 0xbc05483f90d06) (w 0x148c2f3402f816a 0xbc12180a8816b 0x1a1447b82108153 0x1a2c2d489bf008a)) (q (w 0x276c1bb8a5d0e4e 0x16d4318870310be 0x303c73e829f06e6 0x15ac40741cf8152) (w 0x173c1808b89039e 0x217c5148861148a 0x2a460785250f7e 0x154414584aa839f)))))) (q (q (q (q (w 0x167425d82df0bb6 0x1c642f0824106a6 0x1a2c01485b90ad6 0x28f44308801148a) (w 0x1efc434875910be 0xc5c0548c0f0a4a 0x2a7c5dc41cf839e 0x1efc42f8a29039e)) (q (w 0x73e0548c0f0a4a 0x382a10dc461137d 0x2ab4035826b05a2 0x2a47348725181e) (w 0x39a452e868b0436 0x19c4df406b8152 0x1a2c52e806b00ca 0xa22035c0a91cd2))) (q (q (w 0x73c0c183a10cae 0x18ec4f287b30f36 0x22243b08ec50d16 0x39a4607830100d6) (w 0xf2a10dcaad0152 0x33840f78011051a 0xa5415081c703a6 0x56473e833f15ae)) (q (w 0xe8460b839b1df2 0x1a0c25686dd050a 0x1f340e785b50c62 0x1e6c3b287a3110a) (w 0x3b14345863b13ca 0xc0403588890ec2 0x2ab40548e69181e 0x74e10d8153088e)))) (q (q (w 0x1e6c0c18d7f1c15 0x3b14345863b13ca 0x2ab40548c0f0602 0x25fc0e9806f039e) (w 0x1ac44487610caa 0x1f92035c0a91cd2 0x1c9403c8889026a 0x2ba4705407986a6)) (q (w 0x1f345148a990a12 0xa1446087e10fba 0x12b403c86950dba 0x23343df865512fe) (w 0xc043418e6900d6 0x73c2da80a9181e 0xd7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(5,17613853160288775911932482322849480708),(6,1121524964774281385),(7,51176981748309780735544665969199808516),(8,13825851550),(9,8458747758735979285422374134005764),(10,520014597561124720200720103272480474447876),(11,604186376143618027993171329179),(12,981874339568910491),(13,981891931754954907),(15,136903023509662),(16,17176050708345541087029728366993293368103194941133590364209156),(20,2089179),(21,25501802533),(22,1720444883825385534),(23,1053969318680010861),(24,139651869827254),(28,572017631923208214),(29,873798943896756375),(30,1117009269243183173),(31,1153061706232447158),(33,13423149193),(39,15089778950057228369924),(40,15906611389),(41,819753550150434983),(42,8781713157805590405283),(43,1540300897656700950),(44,8781505959233354866731),(45,16711630906),(49,13691617436),(53,1053969314921521261),(56,1648378493627318303),(57,208913316880444),(58,116561924382917),(59,1369127825113989160),(61,873801142919995547),(62,14698569890),(63,8265123246297402040404),(67,208914457788469),(68,1396185707164639270),(73,1121522766086627540),(74,208912913965085),(75,113263121064099),(76,9372063011360159899774),(77,13020446739),(80,16443195450),(82,12544930007587378233470),(84,128658364096621),(87,96725429042773705840017453),(88,14094852773211552759839),(89,106663500800149),(90,3579091738697304424501),(91,544989436686295093),(92,29017097570010325495971846),(93,116011497177243),(94,1711507512082022453),(98,1243022086335799314),(99,1243039678521843730),(100,117111008805013),(101,959373384130732181),(103,127008761438415),(107,1252030385236402194),(108,1067482319807004875),(109,1040432681274720425),(111,1148554809211207838),(112,100066498166935),(113,579423041849166354041236054175),(114,1441249191564607520),(116,136904634491092),(117,16712114228),(119,131407546245311),(121,1724175665335251888982071854546948),(122,1058472920656478411),(127,7859218291844841652372),(130,38365521994784986798818936510933061535148403638276),(131,13422764084),(134,1153061708313141455),(135,519993456154421085755086708884),(137,8117553796212875059357),(138,13020618931),(139,986394981894955163),(141,873801142920011931),(142,208924256845950),(144,986394983572717723),(145,15436030009),(146,14295916706),(153,12987052816779058847773),(155,3984938123268387938354),(159,136904902926505),(161,3615958200298955489302),(172,11437233557518980227103),(173,210015244001311),(174,1715925339601297461),(177,136904298799287),(179,9408897950512796254391),(180,68010268698602297355395223),(193,1297089471455674396),(195,210015244476447),(198,126033874398610004128088068),(200,1039908020858851988346910064644),(202,9408897950511386706078),(204,1342104577746755623),(205,140203504943294),(206,6287861445034861686845379528671236),(207,208914457780309),(208,15772475558),(209,208914457518133),(212,123157516902454),(214,8080547705979137286298),(217,9187577547977010069700),(220,12629004730224578821920678820347691012),(223,1541591888941272553707278082113540),(225,1148547112629625007),(226,11544076450),(228,96725281459813916304801824),(229,8302007724501754216617),(230,1396172513293557801),(231,1053969314518769761),(232,139650191056948),(234,206723622051928),(237,1153052362262986925),(240,905320293467472036),(241,74962034847145010053742648),(244,819750800968704162),(245,1035923583082487970),(246,1035927981531652258),(249,414363605069635620),(253,8523368656685273522371),(257,3984933620768272171082),(263,572016532612939831),(264,7748194937405214223364851924860934),(266,6369414459848786694579663816376346),(267,959377234837668009),(268,8523301082347682996388),(273,136354878259320),(274,6247665526216056093914275074244626),(277,1058449279075770522),(280,113263322398919),(281,1103512766093451455),(282,990910679573102740),(283,1058467972921188506),(284,855785096552456355),(285,1039908018682140691248810344452),(286,11363464596172608782371),(290,819750801170038951),(291,8634080632029593223327),(292,77682892826165798889537686),(294,1071983718196240553),(299,1153061707843354811),(300,1053961073685209257),(302,486421199107579952),(303,1720444883556900943),(305,9187469459386929807508),(308,21542830140),(310,210015244501039),(312,127008761061551),(314,1157554312018534575),(321,126038708035597589780324402),(324,1369121227842879528),(329,97318457409704),(340,9445746397715736690847),(342,1040442027123564713),(343,1103502317779673239),(344,13020651699),(346,1035894441594552408),(351,8456454161),(352,841825826218405933860268695589),(355,11363577186163292930067),(360,314455510358071176356681531396),(361,140754602934447),(366,9371999954910009155680),(367,1540284404982284310),(368,139653010489403),(370,140203236384963),(372,314464577301718287724759269380),(373,126458870571104),(374,8523413676736950714534),(376,210015244632111),(377,9187464955787235106942),(382,8458532399486712534718189014540338),(385,837769594772635740),(389,1040439828905640104),(396,554663031878848723647986049044),(397,572017632124567612),(399,572017632996999260),(400,70729171052474814881349786),(403,15436030004),(404,52177918696914427649436388845980712978),(418,11363613216609780801565),(420,14020939660391073857581),(421,1387139475112828948),(422,188022394626055),(428,11364176226488867577909),(429,1548474),(430,14228742341),(434,8781708649257691013290),(442,1720444883153936415),(444,1540284404982284358),(448,140201558532283),(452,486438793441353748),(453,9371927890723666231348),(454,6510338100),(455,1040455773703487679),(457,69827109331029),(469,1540287703919845449),(470,30830375736082308503060484),(472,128451984265228652957433923),(475,23576045938027306615455760),(477,1765455589385273416),(478,1153061707239088311),(480,909835989534924979),(482,127008761307302),(483,8228103644170304176287),(487,954867587157999765),(488,11953868503918762827842),(492,9445809449759787311264),(493,116561924366530),(495,210015244476478),(497,1715997914080157784),(498,63140905876276551261260658836693368836),(500,544987237663047702),(501,63477574189989475275853967130372931650),(506,113263121064130),(507,126457663250626),(509,106389051217826614434390085),(510,229254751731762),(511,123160269275294),(514,123160269275287),(515,2576019541155550585671783714701316),(516,9187532450950055157813),(518,1121531012893302953),(519,972888029558005829),(521,2576019541155550585662987621679108),(523,9371981919624604139602),(530,1144041311227420798),(532,486442641329193010),(533,3394471156330082484260),(535,127005875388585),(538,3984920108869878431818),(547,16040911006),(548,12986944728738331992133),(549,127008761307339),(551,66526158364728),(553,128452353245149422426865732),(554,8670969634721742938274),(555,1032561981677167196013498253316),(557,71939757254718455763452074),(558,4685968424769855856688),(560,25636626463),(564,1058466323251175625),(566,32154218092820564983981748253348431702077932265490),(567,16040943774),(568,210015244394575),(569,819721658540924933),(573,1099007516393103538),(575,117572131562575955409108998),(576,126941269766614630185648198),(580,11437990232080534732822),(590,16711950549),(591,1513254010252525640),(593,1720477324451766382),(599,77380034114434932579614888),(600,8670969634170376511647),(603,314466391686580903445161623556),(604,1062978720179380399),(611,1148547663124029642),(612,1058448729051619482),(613,76773726363573865208463530),(614,50581226299433),(626,3791251922284464986053451287997968896386711556),(628,265742618141655060),(630,8523287575947384266902),(632,110513200947369),(633,8265123229804727623734),(638,1117012568583372893),(642,76775054254374261329715253),(646,119860593516741),(662,136903896236219),(674,1148531167496429742),(676,1004406083547381919),(678,106663500832919),(682,572008833413980182),(683,855786745484230805),(684,1153048513368162479),(685,9371513509525202862136),(692,1039908020858883513544301658116),(697,16644882600),(699,14631469139),(704,1947341606001797778061369811271684),(710,123709890928812),(712,127007016140963),(713,1152987480136679441),(716,3615931166605556752425),(720,9445773407217732042920),(722,981884782848458815),(725,1540287703517167695),(727,1720444883556851791),(730,128657893728352),(732,128657491075162),(736,139650460467263),(737,9371792766241902772287),(738,139653010940122),(739,20871733308),(740,139653010940079),(741,14228111443),(744,36573585139585928240005176),(745,1148554810553540824),(746,1148518522038804630),(751,136905573867689),(752,1585320401323098129),(753,136905573990569),(754,208913383776309),(755,3579091738698311057461),(756,206716306890808),(758,8633950029289935356063),(759,210015244632155),(760,8707921670763829485747),(761,314455510358071178005948973060),(762,206716306989109),(766,15772475431),(775,12618144953603694698566),(776,441403346520547378),(777,123159530176595),(783,8634076146023964139674),(786,1891581669866717246),(795,5152311451789907329214400867582106),(796,123158725460064),(797,1441211808303480877),(801,1071985917353828522),(804,1040455773703495846),(815,616564869915907603014637543578),(816,1342132618984276011),(817,75264635273027666491039939),(820,123159329726664),(821,855784545857093791),(827,53332018757685),(835,14094456486682390388790),(841,73752629430267590873817236),(843,122608902586519),(844,1896155095328424062),(853,140202833862830),(854,128654135631912),(860,873802793596797090),(862,8671010170415716049054),(864,140203773485214),(865,1860056471602683959),(866,1720444882617090071),(869,995399983804268701),(870,15533194440244534247506),(871,9445881512851987226807),(873,122609372487854),(874,1153061708312985787),(875,4685914399168258302005),(881,1896049531674861590),(885,237501088940082),(887,27985281077),(896,136903493492905),(898,16712106209),(902,140754200207529),(905,572017632124567605),(910,25703579701),(917,567654461237022866989639338716439488102406),(918,8523301081247567298711),(921,2287648496959243943958),(925,9445881514501254660270),(932,14351864145614343290884),(933,1148520721666203814),(934,14499438098204019703812),(935,1148544913472184495),(936,14647012050793696116740),(937,14794586003383372529668),(938,14794631044877875544068),(939,15089787958356128956422),(940,3514721),(941,1540300898059329558),(942,3481897),(943,129208120066204),(944,3547457),(945,25502064669),(946,14315015698961427202052),(947,63140905940658198791010846595910516740),(948,14610163604140780027908),(949,1144037464882528349),(950,14942204997467551956996),(951,140204444147887),(952,14351918195407746891782),(953,116561655308372),(954,14610172612439680614406),(955,63475763668198435427893396),(956,227055728476210),(957,14094321370998128492584),(958,231453774987314),(960,3219733),(961,1787975233433673746),(963,1008898684031033397),(964,3186967),(966,3252503),(968,3186971),(969,3219739),(975,1720444883825385569),(976,1585390220445679633),(978,15906726044),(979,25502122043),(980,1071983720075288739),(981,3219755),(987,1825538196356770724629394328084501),(989,235302065684530),(991,206716306915383),(992,3449141),(994,14020381282764743458908),(995,3547445),(996,981886981871714367),(998,3449143),(1000,3547447),(1001,572010485164761147),(1002,3416379),(1004,3547451),(1005,12987052816779059101728),(1011,3383643),(1012,3514711),(1013,3514715),(1015,3252549),(1016,3187015),(1017,71939757254703061325463722),(1018,14094370921041806483550),(1019,3187019),(1020,3219787),(1021,1008927827197264045),(1022,100066833014838),(1024,3416411),(1025,1396215943801511943),(1027,25703571516),(1028,140754602934479),(1030,1071983720075485385),(1032,267424670415232505818739146772),(1033,616563659809352239834249511062),(1035,31133418937808200305025056),(1037,9187577550726191816852),(1039,25502253115),(1040,1153061707440439470),(1041,3121499),(1043,8302007727797335933064),(1044,9187577547977010069652),(1045,4685959432414410801175),(1046,11363464596172608708628),(1049,8523224525002509721750),(1050,995415378645057725),(1051,3416421),(1052,3449189),(1053,29622077177831479294066738),(1054,3481959),(1055,136903694917801),(1056,3416427),(1057,9408960997606695567543),(1058,16711852201),(1059,3187055),(1060,9445881507352818344105),(1063,38385424153314360788303876),(1064,76775939671081947264417852),(1065,1121520015763882120),(1066,70730351792736861527957666),(1067,136905574064341),(1068,129208119910569),(1069,8486457139293252649042),(1070,463922444840378441),(1073,1927594522087743541),(1074,2287666511357753557030),(1075,139651399532665),(1078,3800299527601094262825),(1079,1071985919098699949),(1081,544994934445801528),(1082,169328750534697),(1087,3984938123267783753778),(1088,119695462328302229329870880),(1094,12987079838376621965392),(1095,1071985919098577069),(1096,136901613240372),(1098,1387141674270367780),(1099,1071985919098699932),(1100,8671010170415716090014),(1102,1071985916682657955),(1104,1071985916481134748),(1106,1148531167496462510),(1107,73753146006658947686613175),(1108,1860056473213247567),(1110,1540282755513360451),(1112,1387139475247112212),(1114,136354474958900),(1116,12986944728738332057629),(1119,1121523315305275561),(1122,990912328840634522),(1124,11363685296194319745077),(1126,207262103044125),(1127,837761897788702808),(1128,206716306890807),(1130,1035947775290556509),(1132,9002984002601856041117),(1134,604182447060917304153515589828),(1136,11364014096900201840694),(1138,9187437903399454163080),(1142,8670825501387966898333),(1144,1099007515990450354),(1146,97318457401512),(1148,16644489273),(1150,1720477324451766366),(1152,1058448727709327517),(1154,169328482099236),(1156,186923486978116),(1158,11437553315291949621286),(1160,63475763668198435427893269),(1162,8523301090044801261718),(1164,113262516822174),(1166,981897980142665818),(1168,119857237680279),(1170,9150409311109021220904),(1172,8228103641420921094303),(1174,1153052362329940169),(1176,8781690634857973399710),(1208,1121530463070388392),(1215,128656283115592),(1221,128657088421972),(1243,136354475966553),(1245,900819989153128502),(1246,123158725075033),(1248,1144051209583673512),(1249,1121524965109883092),(1251,1071986469458452675),(1252,23958749244),(1253,210015244632161),(1254,14462598659850004201478),(1255,1582191371073917402547305542893572),(1256,9187577550176234307643),(1257,25502253109),(1261,3383607),(1262,8670969634171584471212),(1265,1062978719374139562),(1266,14499483139698522718212),(1267,579387977797812130688010534940),(1271,14056855885013754445856),(1272,1153061708111864030),(1273,1099007517198532786),(1275,8671010170415783207082),(1276,3481957),(1277,1860056470998630479),(1280,1540292101362303055),(1281,140204444598494),(1283,69826371223611),(1284,60480320782389),(1286,129208120066218),(1287,1071985917487964323),(1288,3468402265407330238484),(1290,71032730839608607928459434),(1291,1387141124581662756),(1292,136905574064344),(1293,572013783431135311),(1294,1387139475112869893),(1295,1387210943570026501),(1296,1153045214564786336),(1297,9445746397716005167305),(1299,208913719582780),(1300,3383679),(1302,3416405),(1308,15436029957),(1310,3383639),(1311,127008760971375),(1312,170982179012664),(1313,8053252101),(1314,3416445),(1316,140754603008190),(1317,8781713142958693646504),(1319,186922882998277),(1320,3858156880637391879129872562009310750438457350),(1321,15238064573655764951102),(1324,136903493492920),(1325,14647124667723489001476),(1326,210015244378174),(1327,15436415097),(1328,628931273101677823104461815962),(1329,3449209),(1330,13208440772759499882534),(1331,3416373),(1332,235303609237560),(1334,1153061706232570032),(1335,972891332455989384),(1336,14130642861308324216864),(1338,1873530434093449248),(1339,210015244525630),(1340,1148521271623344282),(1341,1071983720075288745),(1342,130857387704359),(1343,3121493),(1344,3121461),(1347,1121530462130856105),(1348,1720444883556876367),(1350,69823804839829100253487270),(1351,1558298803558899738),(1352,1414164371814653978),(1353,3984938123267783712821),(1354,3449175),(1355,932356736383549611),(1356,210015244501047),(1357,208913719582773),(1359,210015244525623),(1360,119988322814695694584037380),(1361,140204444573918),(1363,1720444883154198583),(1364,210022761488511),(1365,1878060973500547109),(1366,15704367109),(1369,140203236540582),(1372,126457260343368),(1373,13423149159),(1375,186925097590789),(1376,15436677288),(1377,1153058410180567209),(1378,828759100003524744),(1379,28186607669),(1380,1153048512159940783),(1381,121510263562434),(1382,130307833176236),(1385,8523224525002375504008),(1386,999920078253891738),(1388,25502122037),(1390,1540287703718469705),(1392,1387175209643450404),(1394,1441184320042999840),(1396,1396149973036736534),(1397,102266125508775),(1398,1459212463790161989),(1399,25502244924),(1400,25502163021),(1401,1751945887061426180),(1403,1148547113099509926),(1404,73753109108662251763941538),(1406,572016532814258231),(1407,127006882062499),(1411,17114800341),(1412,1585320401255964752),(1413,1531274456747122756),(1416,127008761045161),(1417,14130485213878339026966),(1418,3652793136153727483908),(1419,128656686538949),(1420,72241988714110318246510746),(1421,569483248557709473859642834972),(1422,1144045709810909342),(1423,9445881496906518421662),(1424,572016529995374614),(1427,3579091739248066789408),(1428,15705358435),(1429,119860459299015),(1430,572017633064108124),(1436,140754200461525),(1438,544986138352746549),(1439,17181909205),(1442,60480320667690),(1444,210015244632123),(1445,1071983720075174051),(1453,69823804871354847736512678),(1454,8486475165788941131912),(1455,66526628216885),(1456,572007733902352406),(1460,12483739699),(1461,140754200461481),(1462,3449173),(1463,1099002567986733239),(1465,15772475590),(1466,12544222869869992517705),(1468,140204444647640),(1469,1153061706299465897),(1472,140754602647727),(1473,1396148323836420134),(1474,69825297350715),(1476,208922914275420),(1477,1531277205794627652),(1479,1121520015763882180),(1482,1891565176118509597),(1483,1040435979809480854),(1486,126458065264724),(1487,1071985919098724554),(1490,1058450378654703779),(1492,3394471156330082484244),(1493,572011034853228594),(1494,1071983720075436227),(1495,972891882211803305),(1496,208914457829467),(1498,855787295844130979),(1500,139653681234029),(1503,11363865418738669363250),(1504,1040432131049070728),(1505,3121495),(1506,123159933780061),(1507,1540282755714842694),(1508,1540300897656700998),(1509,4464548966684518973457),(1510,1720444883153960991),(1511,11437481256048577101871),(1512,981901275522916436),(1513,208913383727133),(1514,208913719271453),(1515,1067481766225600674),(1516,1153061708111470767),(1517,1004406083547447455),(1518,905324691983769766),(1520,7969898764534040232084),(1521,136905573867704),(1522,123708548628649),(1525,12618036870511575318601),(1528,8670969634721743126735),(1529,1679549),(1531,8523251548799699968169),(1532,140754200109225),(1533,210015244501051),(1538,12684984469),(1540,139649252049017),(1541,1144037465285181533),(1542,21542699061),(1543,128655075156022),(1547,1441184320110125104),(1548,1004421478052601992),(1549,1117015867520909405),(1552,139653010899039),(1553,11275280441),(1554,1540282755714842646),(1556,1243039682212888597),(1558,139654621102206),(1559,1008926177526276180),(1560,11275280436),(1562,12544200349672429731917),(1566,228706942173243),(1568,140754200461495),(1570,136354072313897),(1571,15906349212),(1573,140754200461513),(1579,140754200207543),(1580,139653412798505),(1581,419241834279339531873953099711917963919364),(1582,1022421581367271574),(1584,38387453497865138430500917),(1588,3137857),(1589,123159531028569),(1593,116561655005225),(1594,119860189937705),(1595,12175328514744127152194),(1596,1747441190875791432),(1597,128657827389637),(1599,116559507824724),(1601,170427993727007),(1602,140204444647625),(1603,231453775011890),(1606,3800470677031586553897),(1607,29621708112329671178600470),(1610,136355146301539),(1611,13423149177),(1620,15704285236),(1622,486442642000461874),(1627,16643334151),(1628,1540282755513016339),(1630,9150639029325103300719),(1631,1540282755512967187),(1636,121510733455532),(1638,1153058410180911305),(1639,9445804952206936875181),(1640,227056332455986),(1642,1071983718733037726),(1646,13624737991),(1647,1071986469458690091),(1648,127007486189734),(1649,117572721930475793989894150),(1651,73752592523266994365243547),(1653,1071983720075288751),(1654,990912328639266975),(1655,846835010684020544272014229522),(1656,1099007515789058211),(1659,16711852215),(1660,136905573867703),(1661,1540282755513491526),(1663,68623058633117540774133881577303752708),(1664,16711852216),(1665,1711421190822125621),(1666,9445854485756329402528),(1667,9408879925118163730598),(1668,486439340982312980),(1669,113261980008599),(1672,29621929590366440528429076),(1676,63477654977974575030106340879084773458),(1678,1342130966160039973),(1679,1540297599323119638),(1681,1720444884026613839),(1685,140204444393673),(1688,562167573798011413349219853654847337398278),(1689,229253677752355),(1690,25501802541),(1691,231452701007907),(1694,1148548761762881719),(1695,11363640238757300838436),(1696,855786745484386458),(1700,231453775061042),(1704,140204444647649),(1705,229255422943323),(1706,27985281083),(1707,15906717853),(1708,25502122029),(1711,1878051628054650948),(1712,69826236891195),(1713,209463542431794),(1715,8265114223706931101832),(1716,50581226299412),(1718,8523413684433464918178),(1719,4464508427689594912790),(1720,1711496514683600956),(1721,1153052360450621608),(1723,1153051260939133103),(1725,3984766966688788135956),(1726,11437553313642615029798),(1727,1441185969377550368),(1728,208919423844406),(1729,414376249453355058),(1730,14094348400292474437726),(1732,1441185969377550384),(1735,14351828114618972332050),(1736,486422848576331802),(1737,1711421190419472437),(1738,572007186159878197),(1740,1724948479962685481),(1743,1540297599524495430),(1746,12215083159),(1747,842270998262964375),(1749,1144050659827368025),(1750,1144050659827318879),(1751,12544930007587377627204),(1752,1144037464882528345),(1753,1099005316765802659),(1754,1035951068121186399),(1755,14094366441082954178654),(1757,136354475868249),(1760,1062978719843868847),(1762,126458065649748),(1763,1148531167496462499),(1764,68311909709049317496742046),(1765,544994934445768757),(1766,208922913546325),(1770,136351656124469),(1773,113812272791734),(1774,94909827262544455701856282),(1775,116561655308377),(1776,1144050660230627454),(1778,8707921659766834151599),(1780,8634062630276407222431),(1781,1414162722144469018),(1783,140204444541150),(1784,1144037463138041982),(1785,140204444647608),(1786,8707921672961711890605),(1787,972888033584619591),(1789,14094366437784687730794),(1793,106664910143639),(1795,1062978718233108643),(1797,15704367156),(1800,134705007075522),(1802,855784546461098150),(1810,1116992771199557683),(1812,846820508370924167308899942482),(1813,169328549183493),(1815,8302034753247350751389),(1816,1153051260938977448),(1817,139646433435705),(1818,1008908579635978298),(1820,1720498215441129582),(1822,8781587028974920605832),(1827,900822188578897983),(1828,1523773),(1829,25502892124),(1834,8523251547150365376687),(1836,1035937873578999897),(1838,136355146694762),(1841,1058450378587398298),(1842,1035927978377003071),(1843,15436677241),(1844,1053942376886542399),(1846,9187518984687434784937),(1847,140204444180655),(1848,14094366414690983952478),(1850,8781505963632006348969),(1851,1144050657008746559),(1853,116559507521573),(1854,128655343591482),(1855,828762948495548552),(1856,9371999958215322099796),(1860,93700237423229859704143944),(1861,208922913620060),(1863,16643981373),(1867,562184688034387744004010837196438090530844),(1869,67405768890801585246396594),(1882,999919528095088794),(1883,71637525696215513090637978),(1884,1414164371814653994),(1886,63140905905992250138766586414599553028),(1887,3113005),(1890,175926021652497),(1892,571695479645807662086129040510033537843204),(1893,136355146301549),(1894,1040432131183288470),(1896,1071985918628880557),(1899,1062978719373877406),(1902,11806461176817845182512),(1905,1860040527677186101),(1906,115464222261395501860978719),(1909,11437526295343385714710),(1911,1693479915943305304),(1912,126451958202425),(1913,136352864600167),(1914,126456052408487),(1916,1297089471455658007),(1919,127008761045163),(1922,1153061708312797359),(1925,11364149204890700701749),(1930,126044868703094691049029636),(1935,11364311334479701958709),(1937,140754200232105),(1938,11364248258245455994916),(1939,16711950505),(1940,136905574064311),(1943,1144030867007455301),(1946,123156577443936),(1948,103371791662200163794763798),(1951,139651399876734),(1955,52178243255081260601996605983754985491),(1956,7010605019008362463400),(1957,572016532612694076),(1958,175925887434769),(1960,1720444883556876335),(1962,3615998734345674645557),(1965,136905574064329),(1968,69823804956933137469309123),(1976,8486475165788941131945),(1979,128658296381542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2268766 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129c60b86d51cf9 0x1a0c36d86d9050a 0x1aac39a40798e86 0x1d0c10dcb8103a7) (w 0x16d418080788487 0xc942a582fc80f3 0x1f3452287d51712 0xc0403c87e10fbe)) (q (w 0x303c14f80290b72 0x90c73e83430152 0x16d40358bb90d5e 0x90c73e8363039e) (w 0x16d40358bb90d5e 0x1ae0548c0f039e 0x1c14376827103a5 0x3b2c341873f0db6))) (q (q (w 0x121c36a407980d6 0x382a0e7c73f04ae 0x16d40e7805b0812 0x1a0c39f86d900f2) (w 0x219203cc06b1d96 0x39a4320834f038e 0x2ee438281d38dda 0x382c0548c0f00f2)) (q (w 0x1b6c142806b1d96 0x133435642578d06 0x382c0548c0f16d6 0x2f140e9806b1d96) (w 0x95c7058b3f1386 0x3b2c34186db050a 0x303c03c8bb900d6 0x1b0c43841d38152)))) (q (q (q (w 0x262c4e18dcd0b72 0x2a460780791772 0x3b2c0e987450b6a 0x366454f425780d6) (w 0x303c42286ad1c16 0x16d403c8bb90152 0x3b2c12b81d30e8a 0x21144c5407980d6)) (q (w 0xd3c6cc80730d5a 0x1c944418a451c16 0x1a540358ecb06da 0x303c03c86af1772) (w 0x1c920e9c5b90152 0x1abc5dc86951cd2 0x382a12bc0a900f2 0x2ee40548c0f1b32))) (q (q (w 0x4fc35680790d5e 0x95c0358ecb03a6 0x2f4a03ccf7700d7 0x163451140a98ae2) (w 0x95e325807883a7 0x29c3b2831d1b1d 0x17841fe855102ae 0x12ec28981330fb6)) (q (w 0x1c6412088010a4a 0x21a45228a3d0eb2 0x16742b5886110be 0x4ce06480fa814f) (w 0x1e20abc64f0d59 0xdc4772426b8c9a 0xa3670180fa8517 0x1b7a159c3711799))))) (q (q (q (q (w 0x303a171c3a3050a 0x1ab4188834f0b32 0x1c444c580eb096a 0x34ac64285b91e46) (w 0x1ac59480290e7e 0x3b2c135897f0a86 0x9b41db42fd84ae 0xa74159825f0b3e)) (q (w 0x1df451485b51e72 0x21dc4388745152a 0xc447058e8b0e22 0x25fc2a18b29181e) (w 0x1e4342892704d6 0x12d42b682fd1772 0x3b2c03580e90b72 0x382a184c98b04ae))) (q (q (w 0x16e425a8309096e 0x2ca4556898b01d2 0x3b2c342892711ee 0xbf45dc806b04ae) (w 0x25fc380815680d7 0x3b2c035807904d6 0x1ff203cc25700d7 0x257c0abcd010626)) (q (w 0x1fb4576426b99ee 0x272c4b1843519c6 0x98c0d484c50ace 0xf0c37480bf0a02) (w 0x18bc16182cb0566 0x21c441c87c11452 0xd3c4e981bb10ee 0xbdc18989351122)))) (q (q (q (w 0x2cfc3a289651a02 0x9ac1fc8d2b12da 0x25a448588db0c0e 0x133c03c853b19ee) (w 0x229439c42638df6 0xbf607585d284d7 0x210a184c0bb15f1 0x1d0439b431d8622)) (q (w 0x8ce1198734864b 0xc9619287411aa2 0x1aaa119c2330e6d 0xbf21bbc7351e0a) (w 0x150418e805b0532 0xbf63a0821b16d2 0x41218ec74106ed 0x147c41d8b0b16da))) (q (q (w 0x26144c888d5079a 0x23cc45d89231336 0x2b74793885a8797 0x16c30288630fd2) (w 0xfcc7938e8887e7 0xf2c30283fd0f96 0x16c1a3871f0b96 0x1d045fc43cb8052)) (q (w 0x1a0c6f2807887e7 0x15b42a7871b083a 0x1ef41f9885b06b2 0x1df43bc882510ee) (w 0x16c1a3871f0b96 0x2fe436643f38052 0x248c4cd88d5020a 0xfcc30288f31176)))))) (q (q (q (q (q (w 0xd842cd86ab0796 0x1cdc39a85cb068e 0xc746a886fb01d6 0xa438f832505fa) (w 0x4163a0821b00b6 0xcfc1a3833500b5 0xbf635b86aa8437 0x2da4724856710fd)) (q (w 0x5ac1c383830bf6 0x2a8c0088b2900f2 0xa042a087410d6a 0x172c3a08739020a) (w 0xbf438f8d510df6 0x41608286af020a 0xc76170852d00b5 0x1b72135c6ab04d5))) (q (q (w 0x1be2192ceff11ea 0xe1e29684c50df6 0xf2e06380091e8d 0x61c3b88ce31a45) (w 0xdbc34e845c87e7 0x13ea143c305050e 0x26ba204c6f10dee 0x1bfc604864b0132)) (q (w 0x1046353867a8817 0x22ec4b38e650be5 0x2f2222ec8f31246 0x357c40c44ab87ba) (w 0xffc3a745a999f6 0x153a2d9c0850102 0x17322daccfb075a 0x33322e9c0850102)))) (q (q (q (w 0x18922f0c7450df6 0x38c22fdc5c10d9a 0x17ea312c06108ce 0x2f6c6b984170d2a) (w 0x166c2bb85cd0102 0x4140748835082f 0x17fc24885e10622 0x18947ad86f1171e)) (q (w 0x1c4420d80f10c02 0x17ee3a284ad0a7a 0x165c02e8d571c61 0x35cc00886a70b76) (w 0x1bb431285fb0ab2 0x18042ff84911eb6 0x12b45c7841b01e2 0x178429e87450e22))) (q (q (w 0x2141ec8d728ab3 0x20d407885ff082e 0xc2c1d980e910a6 0x12b408286f11c22) (w 0x14f43a287110622 0x1d1466685590bc2 0x3c403a885287b3 0x1d1438883d91a0a)) (q (w 0x1d62ac85e10a7a 0x1d403084651c61 0x1d63a284ad0ab2 0xdf4078c37b0021) (w 0x123c21e43d9866a 0x13fa20bc67b0cfe 0x1d479f448f8192 0x178615886f88ab3))))) (q (q (q (q (w 0xfbc30a85591be2 0x25b22fdcf3f16e6 0x49460581e5099a 0x251c0d085fb098a) (w 0x17ee37d855912b6 0x1f04482831112d9 0x29642fd811d10ee 0x256c4a38f3f0376)) (q (w 0x36c461085b4823b 0x14b454a87e71342 0xa7414d887710e2 0x10ac56c8df10dd2) (w 0xd3c08e89970ed6 0x15644638631060a 0x256c0dd8f3f07f2 0x4764a38c59128e))) (q (q (w 0xf0c2ec8df719f5 0x16922accb8b0a3a 0x16d639187250b5a 0x105a08bc1171d69) (w 0x140220bc01d0c3a 0x16ec56a45fb8192 0xbba312c583023e 0x1dda356ce551a16)) (q (w 0x53c0a581130876 0x302c38c411380fa 0x182c15287788d67 0x33b41ff855c854b) (w 0x215463d85628d87 0x48419d46c780fa 0xa4422811c8677 0x150c79785048d9b)))) (q (q (q (w 0xbcc4ad897d0a82 0x47436689970a5a 0xa447545058052 0x224c30484568d9b) (w 0x115e14c83fd1196 0x1eb408586611bd5 0x1143ea84570f2a 0x29140d1806700ca)) (q (w 0xb2222bc29907fa 0xff422b80c10c4e 0x15b452281a314ce 0x17942598299068e) (w 0x192c58d4457948a 0x1bde2a583fc8dbf 0x1c060d1862b15c1 0x246a3a0ca67148a))) (q (q (w 0x29dc1ef891f1036 0x14ec543474f8df6 0x1d3c05f84e91216 0x1f7451488751206) (w 0x299c1a38367073e 0x24ac37d808f011a 0xe7e22b89170e82 0xafc0828d03123d)) (q (w 0x1d04495839f125e 0x197403c439f948a 0xd64793899888af 0x1854208435994ce) (w 0x1cc1ac80e90823 0x29141a384cf1b26 0x1d940c98f1486b3 0x287450b88c91006))))))) (q (q (q (q (q (q (w 0x299c1a38d0105ee 0x3ae414c8349073e 0x2a4409789d308a2 0x291456c87d506ce) (w 0x33dc5fd88850f9a 0x1bec42b871f1842 0x13fc17b8bbe89d3 0xd1c29d86fb0e1e)) (q (w 0x131456c856714ce 0x13a652284e90532 0x3a430286f71319 0xd6420884e91322) (w 0x3ae4548820d00f2 0x274c1b38ad90d06 0xd663ea8a450532 0x42a274cbc50bc9))) (q (q (w 0x33c1c745e580de 0x14161ac8504871f 0x1414522810509d1 0x2684039899689d3) (w 0xd64522834709d2 0x127435944e98a0a 0x14141ac8a45068e 0x123406f450589d2)) (q (w 0x5e475c820d0cfa 0x2a8c354873706c2 0x1f5434181050e7e 0x141452281a300f2) (w 0x2b84464801281bf 0x299c1a38299060e 0x15c447788b70ed2 0x34d451384511836)))) (q (q (q (w 0x29141a381a30e32 0x4e01480df073e 0x29140098701133d 0x4e01480df14ce) (w 0x152c52d81931bd5 0x180c66f8eb88a0b 0xa644b583fd06c6 0x7a2359c0df0faa)) (q (w 0x129c2568271012e 0x1b6436d86410c7e 0x23ec46189ce812f 0x129e30183fc84e3) (w 0x160237bc4bb133d 0x28741a2823f0976 0x299c14c830715c2 0x1c640d18451073e))) (q (q (w 0x37c37b8a45068e 0x133c00985cf0052 0x1da447385048e03 0xd1411f84d70b02) (w 0xc1c5708a1d058a 0x299c14c870109fa 0xa406f839f0faa 0x68c22880130b9e)) (q (w 0x13f652283470e32 0xa6418388c907f9 0x29141a381a314ce 0xddc359470189fa) (w 0x1a0c00987430d52 0x1c0427e8a450346 0x13f652281a300f2 0x115e52284570345))))) (q (q (q (q (w 0x2aaa359cd1d1d71 0x68c3ea82990a0a 0x141652283470e32 0x3ae454885e50cc1) (w 0x3041fe810b02be 0x68c3ea829909ae 0x291404a83470e32 0x1ebc1e582150ada)) (q (w 0x1d543b687970f0a 0x1f5414c8d351a66 0x68c2288023073e 0x29141a387190272) (w 0x197453383470592 0xa6452281a300f2 0x1e1469a87548797 0x1c640d18451073e))) (q (q (w 0x28c0638a45068e 0x4e401183cb09ae 0xd1c1648a450e32 0x1da2051ca670532) (w 0x941cf85710a0a 0x8fc1a3871908a2 0xb260518a450346 0x152c00284570429)) (q (w 0xb1426b85810592 0x1ebc2e787d514ce 0x189c1fe823f0eda 0xd1c38c81a308a2) (w 0xe7c0518025148a 0x57c35942c98532 0x854056810b00de 0x1e5c3ea829915de)))) (q (q (q (w 0x943b687af0eaa 0xd1c38c8451073e 0x28c52281a3047e 0xff4056c54b00df) (w 0x2a440c9812f0c4e 0x1f5414c83671d72 0x68c1a387190146 0x64c056412f948a)) (q (w 0x28c3ea8eb91522 0x2b652283470e32 0xd1c38c8e330689 0x37c4da8a67148a) (w 0x8d210ac4fd025e 0x64c19443458786 0xff4056806f0012 0x11443aa86270f2e))) (q (q (w 0x289c0d18719047e 0x29141a382991352 0x28c012839f0faa 0x1be10a84fd025e) (w 0x8540378e330591 0x13f406f812f136a 0x28e241850c80df 0x1a6443b876b15b1)) (q (w 0x2b629d854312b6 0x292097c11d107e 0x2c241e18499175e 0x26844cb89a91b5e) (w 0x2b408e812f05e6 0x21ec3ac887716da 0x256c097876b15b2 0x2b66108558814b)))))) (q (q (q (q (q (w 0x29608e8f270149 0x1c541a9868b0ed9 0x15bc3b6411d8e32 0x26d208ec11d0ae2) (w 0x30b2097c0a50816 0x9bc1494193814a 0x68e33d86db03b6 0x23c045830503ed)) (q (w 0xc147a6408b8376 0x22c1a7875d0fc6 0x22e48381a1038e 0x247c49785a30f41) (w 0x9a47a641f78a36 0x246a10ac34f060a 0x85448342698a5a 0x1a402289e70d0a))) (q (q (w 0x11c024806500ce 0xf4c27d408b8116 0x22c3278b1a842b 0x11c03480450092) (w 0x3d32045c06500ce 0xf4c204426f869e 0xc1c4834293822a 0x16742d182be8593)) (q (w 0xbcc1648bca85e7 0x18641568a8c8653 0x2b4c103824b038a 0xc34325892303be) (w 0x240c29389130082 0x77c36f41c58116 0x114024808b1206 0x194033804700d2)))) (q (q (q (w 0x22c70a8902873f 0xd8448782ab073e 0x1d847a683a10682 0x241c0e2870310d6) (w 0x716164808f011a 0x20821cfc07b00c5 0x243c49787431702 0xe8460b836106da)) (q (w 0x242c164808f011a 0x1ad413543cb838a 0x90e3a182431702 0xdb47628c690e49) (w 0x9ae0e2890b0592 0x291412b89d3120d 0x248c0d083cb0fbe 0x9ac49743cb8c96))) (q (q (w 0x247c292832884d7 0xe821e5c3cb0653 0xb24047808d06da 0x9aa204c1c51216) (w 0x192c49186950d5e 0x102e2848a9884d7 0x298c51482db0e06 0xdb43f087dd0f9a)) (q (w 0x71448582c90812 0x97216dc3cb038e 0x90c36c890f0d06 0x9ac16d892f0e86) (w 0x71448582c9011e 0xca432a8913095a 0x22c4228902811f 0x9ba0e2c08f1256))))) (q (q (q (q (w 0x9ae17b8907181a 0x1cfc38586af0465 0x247c15f856b04d6 0x24bc047892b020a) (w 0xbcc5388a7684d7 0x1cca137c08d0122 0x211413442bf85f2 0xd64514890f07be)) (q (w 0xbe46bf87df0fba 0x22c481808d06da 0x9a6135808f1256 0xd841ac8e6d121d) (w 0x247c0fb826f105e 0x22fc28d826b0e3e 0x22c48182691216 0x22fc2a0808f1256))) (q (q (w 0x23c49582691216 0x7de483808b1206 0x147440b873f0b25 0x2c6c0468105123e) (w 0x11c03480450092 0x15b4045806500ce 0x24ac0fb80e91236 0x9a60e28917011e)) (q (w 0x104484840f19f5 0x244c5b68a950a86 0x147458488171062 0x22c481808d0122) (w 0x1a402280491636 0x15b40328067008e 0x9a449785ad122e 0x7dc0e280e91236)))) (q (q (q (w 0x247a022c08f1256 0x22c48180451e4e 0x30d2022c08f1256 0x8cc6f940478afa) (w 0x14b425140498e7e 0x1ffc21340658b6a 0x20c1ec84ca80cf 0x10c403140698102)) (q (w 0x8a4110811b0222 0x2361c689528117 0x1c9c13682cf19fd 0x347c0698a291152) (w 0x1b82047c045147a 0x13f43ef8edd050a 0x2b241398a488123 0x7161508aa08223))) (q (q (w 0xcc54c836d1625 0x33dc46d88ff006a 0xcc01b85190dd2 0x23bc2d1863101d2) (w 0x236a0fbc02911fe 0x2a544428cf7153e 0x23fc47781f704d3 0x7de31880e90052)) (q (w 0x18c40fb849d01d1 0x9ae32588fa83ef 0x41447741f783ee 0x9be2d6859d014a) (w 0x193c139cf2711a5 0x1a2c096800a8593 0x15445d887190d1a 0xb24477856b0a9e)))))))) (q (q (q (q (q (q (q (w 0x1c00280031116 0x20644008a4500da 0x146440e883d14ca 0x23ac25d80330b5a) (w 0x9ac01b803503ee 0x238c5fc88d28007 0x1cfc135864d0c9e 0xe00188ff04d6)) (q (w 0x1d6c13786cd11fd 0x202c51e80058a22 0x12cc01980371212 0x1e47383cd0a3e) (w 0x1c477865904e5 0x168c1348516800f 0x23bc2918033006e 0x23fa005c007093a))) (q (q (w 0x1e003800b160e 0x15d44848629010d 0x33dc47388711016 0x1d2005c8ef11ae) (w 0x238c005853d117e 0x2e00188f3000e 0x1fa42c084d90699 0x4d431d8451058a)) (q (w 0xd3c15f87cf0b5a 0x2b644e9829705f2 0xcc44580890aaa 0x1ef43ee8871006a) (w 0x235c036c04506da 0x236c2e7810511fe 0x2a6c47540878016 0x2a7c47f41358052)))) (q (q (q (w 0xb643e68885026a 0x23bc46b829705f2 0xcc00588db010e 0x236a005c871006a) (w 0xd446b808902c6 0x1c471800b13b6 0x236a043c10511fe 0x146437482d919ee)) (q (w 0xd401980370b46 0x23bc0058a3d13b6 0x238c52c82f7010e 0x9bc28c4007800e) (w 0x23fc01488eb0976 0x28f40198037000e 0x147400240078016 0x23bc00388e70966))) (q (q (w 0xdc0058a3d010e 0x195447140058066 0x2e0028cb6800f 0xec223403391a6) (w 0x13b201ac00311e6 0x191c30b8035061a 0x23cc0ef864515fe 0xab476640358006)) (q (w 0x2d6a01dc00311e6 0xc343568e030c32 0xd41f883ef0076 0xc47981df055a) (w 0xbe42c802e806b 0x1447d8035000d 0x12ec1fe40078066 0xa44758ab30c06))))) (q (q (q (q (w 0x23ea019c00311e6 0x200a01ac0050a4e 0x1c46d83011482 0x24201dc00511f6) (w 0x1cec25688df06c2 0x367c47782430e86 0x77401d803511c6 0xa447586af0066)) (q (w 0xa5c00188f3006e 0x200c3e787e90f96 0x23ec00388db0602 0x17d40364003800a) (w 0x200c3e8886b13b6 0x236c00288fb0602 0xe00188ff000e 0x235a002c4bb1add))) (q (q (w 0xe00588d30006 0x1e341841d0cf9 0x116a005c6150d79 0x25ea019c681091a) (w 0x32344b540359c4a 0x1cea01bc97b128a 0xee3548bd90d9e 0x250201bc0371359)) (q (w 0x257a036c95508ba 0x2534455893905d2 0x1caa043c0450006 0x33ec2d488190792) (w 0x15b42f786331422 0x24602280030b5a 0x2b0209acf2700e9 0xc3b3416380ea)))) (q (q (q (w 0x1143b241dd808a 0x9a602289e483ef 0x13a135c0450ed1 0x1143b6404f808a) (w 0x9ce022875484df 0xafe00180450ead 0xb2602280030ee1 0xb3e00180450ee9)) (q (w 0xb6600180451399 0x1d4216dc0030e91 0xc3a642f38006 0xd3600187528653) (w 0x296a1acc0450b01 0x11452843cb8006 0x11469844098006 0x114671440f8006))) (q (q (w 0xc11d44578006 0xc108423b808a 0xc2724211808a 0xc75e445d808a) (w 0x1141f24483808a 0x11476443e58006 0x1140ce44a38006 0xc25b419d8006)) (q (w 0xc62d44b7808a 0x13960018af28997 0x821dbc045076d 0x6fa010c003008a) (w 0x11405c41bf808a 0x11420940b98006 0x11442744138006 0x11407944ed8006)))))) (q (q (q (q (q (w 0xc2b440f38006 0x11439544fd808a 0xc0dc45058006 0x11400741b9808a) (w 0xc0228014801f 0xc02282e8802b 0x114001840685d3 0xc02282d0880f)) (q (w 0x11400185f285a3 0x114001847e8a23 0xc02283f288ff 0xc022818c87e7) (w 0xc0228190831b 0x9c602282708323 0x23a022c0450239 0xc0e2408f8006))) (q (q (w 0x47616481f68007 0x6720e2c2db03ed 0x67617c823b0f9a 0xebe1d7834d0f2d) (w 0x1562027c04f00cd 0xa44cf40678eb2 0x145e4d38dad0b3a 0x14f603e81210ac5)) (q (w 0x10cc731811300c5 0x152e08f83371a82 0x33b421f8bf317b5 0x20c07181791d36) (w 0x33b2071c4c50562 0x5e40bb8e9b0a96 0x152e07182b1098a 0x131467880c90eed)))) (q (q (q (w 0xac46a080e302ea 0x155608f854b1d6a 0x3e407b81fd0629 0x13ac3bb81b103fb) (w 0x155437686fb09ee 0x5d41be806904a2 0x3ad46a0822102d6 0xac4071854b15aa)) (q (w 0x1a608f84c50052 0x2b5427b84eb03f9 0xabc08f817902d6 0x44c1af40e38df6) (w 0x2046a083370642 0xdf40714113823e 0x7437882af0226 0x294c6f040e380d2))) (q (q (w 0xc5410081ff03c2 0x3e643880f901ee 0x3e40d8c0790e29 0x13dc27580e30c8a) (w 0x2b5411b861f0ace 0xd840bc816b06fa 0x7408f84c50226 0xabc37886ed00d2)) (q (w 0x38e01486250df6 0x3b2c73b8e8f1e95 0x85207cc9b50a2e 0x6c428d8dbb0ace) (w 0x220c5318a450e06 0x1bd45d64113910a 0x7846dd8dca83c3 0x36dc393869503a2))))) (q (q (q (q (w 0x156a0f0c8f90e46 0x23e408981e11b56 0x104a0f0c07901f2 0x22d4280836d017e) (w 0x38ac381851b1b56 0x6c443b87c114c6 0x2b542b28567162e 0xa540f0859b0352)) (q (w 0x1a408f8083098a 0x189407c88f901c6 0x85c3bd41e18052 0x1c0c32b8dab1b76) (w 0x44c0d8887714c6 0x37a456a861f0ace 0x784190836102f2 0x20426288f901f2))) (q (q (w 0x38c034801d023e 0xc8207cc0290c4a 0x20407c82ab06fa 0x3e6034801d023e) (w 0x8846fa82550a91 0x10ec30d8ced1992 0x44e03484c50962 0x4fc6b640f981f2)) (q (w 0x78601480a51b6e 0x6a454f8d0912a5 0x131428080bf03c2 0x21c45148079014a) (w 0x2dbc29d80290362 0x187c2b38b17077e 0x20c2628ad50aca 0x18940718069003a)))) (q (q (q (w 0x20e08f811301f2 0x3e20f0c1e9147d 0x4fc0f041fd8a76 0xa40528db70e46) (w 0x7fe2b381b083c3 0x29140ff86c709f5 0x1bd40fe81e11106 0x166c0bc82470642)) (q (w 0x20426280f90106 0x38c034801d023e 0x4ec1ac40838226 0x3e609086c681c7) (w 0x1512089c0cd02a1 0xb9c3bb41e1870a 0x7642c841fd822a 0x80630b8f6083ff))) (q (q (w 0x8de1ff82d30021 0x21437c80530789 0x94603087fa80a7 0xabe04286b51495) (w 0x7843978731092d 0x12bc2438d7285a7 0x3da173c73f1406 0xffa18ac1890a9a)) (q (w 0xac21c2c0850102 0x192c4cd43bf8782 0x5dc0b98812878b 0x1cdc24a876f163e) (w 0xf3458544af86fe 0x2db479389990a52 0x12c64a88ad910ee 0x12c44c085430159))))))) (q (q (q (q (q (q (w 0x21ec5b68a950eb2 0x1cfc4a88ad910ee 0x2662056cf271332 0x26041e68f270cee) (w 0x2b64a880ad17f2 0x2b605688451319 0x21140568f271789 0x2db454a8066815b)) (q (w 0x150c43b887b00cf 0x33e40758bc515b2 0x31d42e78c21099e 0x25421e6c0ad127a) (w 0x2b449e88b305d2 0x173c5e283cd12c6 0x14421e6c0a5099e 0x24f445989630b4a))) (q (q (w 0x26344a88cf7015a 0x2602258c0a5079a 0x2b449e865900ea 0x3212258c4b11332) (w 0x266c275c6af0466 0x19644c0873f0c9e 0x2b605684b1127a 0x2f82258c93d188a)) (q (w 0x5b407e4545861a 0x5b660c840507fe 0x12861eb84a10835 0x81e103824b0411) (w 0x81c0eb8e030265 0x12840318a6f07a6 0x359a099c041061a 0x129420c4207861a)))) (q (q (q (w 0x5245f0420987e2 0x117c20d424b819a 0x117e4de851b00c6 0xbaa105c2910415) (w 0x85c0e085fb07de 0x13d427b845f0416 0x1042928d6709ce 0x26f437f89b70496)) (q (w 0x12ec6c1420b8a36 0x159c4db8cc91332 0xc344b2829705ee 0x1bfc45a85250416) (w 0x2d8451486c48497 0x2b646d5887106da 0x1bfc45a82510052 0x2cac10b445f8ace))) (q (q (w 0x82435388970a1a 0x308436b44a18082 0x117c12544e79b56 0x1494105830d12ca) (w 0x306412c855c8417 0x85a125c04114de 0x1b0c21f8b170772 0x1042125c4c50496)) (q (w 0x32434883f7043e 0x259210fc235042e 0x2fc27c88a709da 0x3baa12cc4c5116e) (w 0xdcc3e588830d8a 0x2c03480a100de 0x96410384ff12ca 0x149402e80410a36))))) (q (q (q (q (w 0x10ec10f82eb098a 0x131445a85250d86 0x18412580291b56 0x26f437f89b70416) (w 0x30645f840698a36 0x146c262824b00d2 0x1bfc4de8041136e 0x381a034c0610416)) (q (w 0x139a10fc05d0f4a 0x25944d186050d52 0x13fc376886f0942 0x18402088b5040e) (w 0x1a44cc84bb00ba 0x1bfc4db85250416 0x87c064851b137a 0x282103c6ff136e))) (q (q (w 0x36ac610860518c2 0x1aa44d186951bea 0x13ec7b0886f0d22 0x22d410383d30c36) (w 0x26f437f89b70416 0x1a44cc84bb0a36 0x87c09240a18a4a 0x28637f89b70142)) (q (w 0x2cac10b80a30831 0x1044db851b0142 0x1a403086ff137a 0xa5c5e089648143) (w 0xd3c57788770efa 0xbac30380410522 0x266425d80a1134a 0x26f437f88b500d2)))) (q (q (q (w 0xbaa034c525127e 0x3fa050c52503b2 0x28e06681850a9a 0xe1413f811708b5) (w 0x3fe0f68ef5010a 0x2c07f830d0519 0x49427f86ed0146 0x24fc10580410142)) (q (w 0x3341e985250a36 0x1a44de83d700c6 0x1dda050c6ff136e 0xbaa07fc0f7027a) (w 0xd6a005c0a30016 0x3840a8817511da 0x29d2051c5451b4a 0x25d45ee806f050a))) (q (q (w 0x39c4808e49060e 0x2b92051c0a302fa 0x25944ba806f0fbe 0x3dc186817d1202) (w 0x2c02080a301f6 0xf4c03180cd0142 0x24fc10588b507ae 0x146c4de86ff136e)) (q (w 0x106a005c0690a4a 0x8d406680630952 0x82c020800b0143 0x26f437f89b7127e) (w 0x2e03485250a36 0x82c02080690141 0x26f437f89b7127e 0xbaa034c5250a36)))))) (q (q (q (q (q (w 0x286186829301b6 0x28e37686f309fd 0x2844e9815d12c9 0x92c4cc84bb04ae) (w 0x2694303806907ae 0x146c49f820b0016 0x22d429289b7137a 0xd12005c6570dfe)) (q (w 0x333a034c567017e 0x17c433e833b0cd2 0x11bc34882211da2 0x20c26289dd19e2) (w 0xe0c35a82368143 0x2b2070c7390e6a 0x168c2ce80a50052 0x24fa07bc9a501cf))) (q (q (w 0x39c4d1411781ce 0x20240f0873881cf 0x1e45948cac827b 0x1bec6f78577178a) (w 0x2da45b581518cba 0x166c610813d062e 0x4f4070805a827b 0x270a09ec59b1842)) (q (w 0x4f609e865d0e1a 0x5420aec0290639 0x16c62080eb0532 0x166c0ae8c21077a) (w 0x5720a8cc57027a 0x7320aec13d167e 0x45c6f780e70b8e 0x5440d48343027a)))) (q (q (q (w 0x57461080e100b6 0x1a0c6aa40e18b36 0x243420887cb027b 0x6840ed81c715d6) (w 0x1b6a0a8c3170c2a 0x73414287cb027a 0xbfc0a88db510da 0x2a8c0d48343014a)) (q (w 0x4f62cd80e101ee 0xbe40a8870d01d1 0x6a409e8117011a 0x3dc55180a51842) (w 0x3a209ec59b01c2 0xb8442c8ac30df6 0x5462cd8aa31842 0x3a444184c50505))) (q (q (w 0xa7c34a86a71c72 0xd9c0a881a9027a 0x2a8c61080a5062e 0x4f607080f70b36) (w 0x1bec38485370141 0x308409e805b0a5a 0x166c07080f71546 0x35a406889108143)) (q (w 0x13243e681a915d2 0x2b64008836110ee 0x159c21c808d1a82 0x11542f8867d0242) (w 0x33c434882211da2 0x20c2cd89dd08de 0x8c6bd40e1898a 0xd3c1b680790a22))))) (q (q (q (q (w 0x29408b82f9052e 0x3840d4813f011a 0x33dc014852d0df6 0x216409f40e18a5a) (w 0x232049c8450126 0x294070805b0f0e 0x24e04980f78052 0x45e07b884501d1)) (q (w 0x2240e381a1027d 0x45c04680df0f96 0x16c04981a901ee 0x22601480a501c2) (w 0x23606080c30389 0x284044873f1841 0x24e0a089208113 0xc82050c7ab05b1))) (q (q (w 0x292206fc0810706 0xe1417340e18e7e 0x3de08286af1bde 0x1cfc357823316d5) (w 0x116c13b8244822f 0x11c41648c78827b 0x3a442c800c827f 0x61c13682d8801b)) (q (w 0x57608d833682a3 0x19e4428067110d 0x2c2c26f83c90a09 0x206454a8a2d110a) (w 0x736044885c8353 0x206450083b700ad 0x3041b8836d06de 0xc646ca818d0636)))) (q (q (q (w 0x22dc26780ad178a 0x13a461e41db869e 0x76c296805b03db 0x133c63580890c26) (w 0x18e2103c0a512a6 0x268c357823316d6 0x2f1439f8983039a 0x73626782070052)) (q (w 0x81e26783190159 0x29402d81ed12a5 0x133c04480290a5a 0x2240ed895283db) (w 0x76e0f684cf0c26 0x76c4d4873f09d5 0x8cc5bc41db839a 0x2032105c73f0d5e))) (q (q (w 0x33e418886ad0dda 0x1a5402d89650556 0xc6c5c2836106da 0xd3c10580a51b2a) (w 0x2f140ed851b12a6 0x73426781ed015a 0xe9417941db8112 0xb3c14e82ef1c06)) (q (w 0x34dc3be8311113a 0x21dc4b282dd0d3e 0x16c1b0837106de 0x365456c86d70636) (w 0x22445b8b85069e 0x3a45e280ad0c26 0x3ac378871f099e 0x7b60ed89a30c0a))))))))) (q (q (q (q (q (q (q (q (w 0x3ac0f686950e25 0x133c0748bc50112 0xba44a941ed83b6 0x33e42ef8965127e) (w 0x2f140e688b703da 0x7b626781db01d2 0x7b44d48c850399 0xd3c2cc8964842f)) (q (w 0x2fe4388893f0622 0x85c07586050a86 0x268c0f689a90e7e 0x734267861303b6) (w 0x30469b83ac839b 0x80c1c5838910ee 0x290c5b980790362 0x6a430782df07ba))) (q (q (w 0x1474259852d015a 0x133c2ba86ff0606 0x7340448631014a 0xd3c0e841db87f2) (w 0x150c03380a50e4e 0x2b42cf857500e6 0x76c05284cf01d2 0x4fc2ee4067839a)) (q (w 0x2ac084804d0252 0x181416c877d0f26 0x1544732847902be 0x1c8c393826d0a9e) (w 0x21ec51487e70eb2 0x15d4033887710e2 0x2b42cf84b507f2 0x76c05284cf01d2)))) (q (q (q (w 0x2b42cf8b85039a 0x15d426781db01d2 0x2532033c1cd014a 0x22145b68b75069e) (w 0x15d44418a450e32 0x1c642968e4883b7 0x76c05641ed899e 0x15d44418a4503da)) (q (w 0x85e553895e83db 0x176c38c83950e4d 0x28b45b6882f10ee 0x167c10b852916ea) (w 0x85e0f680a50aea 0x7b410fc0890e4d 0x85c1e6852d0b82 0x73405284cf00ce))) (q (q (w 0x42c3c982d880cf 0x27c09581088217 0x3440d4875a83db 0xb8400683cc842f) (w 0x103a119c4cf096a 0x2b432e859f0c0a 0x1de4206800d1652 0xa6405282e106ea)) (q (w 0x220c438823301d6 0x15d426784e91b26 0x8ce0758067039a 0x111414e8cd1084d) (w 0x49c27181090752 0x1e4c3fc806303da 0x4045f982d91a82 0x154468c836108f2))))) (q (q (q (q (w 0x1c9c13681870a9e 0xc6c5b68a290fce 0x2b641a7887710e2 0x8de2cf84b50aea) (w 0x8cc02d852d015a 0x29426786f101d6 0x341704233839a 0x19c267852d00b6)) (q (w 0x76e67c81da801b 0x33e41778c6b042d 0x12d416684cf1122 0x16c15582330b3e) (w 0x34056859f170a 0x19c0e68575014a 0x76c3938361046e 0x2e1402d82ab0466))) (q (q (w 0x29400680ad0b3e 0x3603381cd0aea 0x154445c809f0189 0x2db43f3875909be) (w 0x12d443b887110f6 0x1cfc25783bc80cf 0x293c65c8b14818b 0x320edc51d19f6)) (q (w 0x1cfc5b58c4b01ee 0xe3c6f740f7801a 0x3de07b800d0dda 0x3de07b80e10019) (w 0x14741d5818d1031 0x20143c881ec842f 0x11d40ed849f1eaa 0x154458483fb0892)))) (q (q (q (w 0x1d640bf89090a9e 0x2c9c5b68a950fce 0x179c43b887110f6 0x15d456c834f040e) (w 0x3401480ad096a 0x76e0e6851d0112 0x227c64282171299 0x7340ed80eb12aa)) (q (w 0x3dc0068029015a 0x3207bc135001b 0x3c9c00641358e0a 0x76e07b8ac1039b) (w 0x3f60c480dd01f9 0x18fc0f4801d0b41 0x14b405641e98c82 0x2914274819f00b6))) (q (q (w 0x1a9c03280791106 0x4d407580a50d2a 0x76c3888311099e 0x3408287450a82) (w 0x2da416a88e080cb 0x311c19a85c300b6 0x21dc6ab87c10f9a 0x86c1dc87170d02)) (q (w 0x71c13e82770b42 0x190431f81e90d06 0xbdc1888065012e 0x7343a281db0e22) (w 0x1bb437880eb0a82 0x3dc0068105026a 0x1962258230801b 0xb4204bcf2702c5)))))) (q (q (q (q (q (w 0x2fcc20b40f786da 0x58e1148ba5026b 0x7b45d4829d0211 0xb3c3c983cb0aa2) (w 0xdc4136834f02a2 0x2b6443887e70e4e 0x2414d8224833f 0x21dc3e0834f033e)) (q (w 0x260a8878115b2 0x73609984f10021 0x11bc0318ed10191 0x3343d284691dae) (w 0x13344aa41db8106 0x264438682631282 0x175c1ce41e9801a 0x222453187610e06))) (q (q (w 0x174454c4207910a 0x81e180836d040e 0x3bac135809d0f05 0x1d8442f89db015e) (w 0x218453382c510d6 0x267a04ec301052e 0x1c5a10bc0ad0caa 0x86e52283fd0c4e)) (q (w 0x276c1b581590739 0x566435876110be 0x1a112c0290ded 0xc8c2a7871b041a) (w 0x1df43ec87eb10ee 0x4f2003c6eb0f76 0x18540d08387101a 0x23c4327806d0d4e)))) (q (q (q (w 0x16c215829504c6 0x22441a787870376 0x24d44b6870f05ee 0x258437d85370bc6) (w 0x344b08d2b001a 0x340ab896080db 0x11e40cf413d92be 0x15442a7831b0256)) (q (w 0x7cc16586e90536 0x6ec0abc34f0856 0x21c43e08a290fce 0x13cc2b58d8110ee) (w 0x1d144b6894912ca 0x34043848b7905ee 0x14ec4b186fb1146 0x344b08845126a))) (q (q (w 0x2b645408156833f 0x76c170895c82af 0xa41898263027a 0x76e29d84c509fe) (w 0x76c2b3806d0279 0x14ec384819f0e8a 0x344b0406d8df6 0x1bec036870e827b)) (q (w 0x25aa036c13d0a76 0x4f64af806d0caa 0x440cfc0c90629 0x104102821903b2) (w 0xf5c065806283b3 0x76e09284fb09fe 0x26520b4c17702d1 0x113c08e420596be))))) (q (q (q (q (w 0x866381885f13f6 0x35416b816507d1 0x2b4325899e81ab 0x266a118c99b02cb) (w 0x195c325893d10b2 0x258c119c0ad133e 0x2bbc14b899d046f 0x1bc43042458586)) (q (w 0x2b44cf85f50497 0x1ec4144425992e6 0x92e125897284c7 0x1adc35582a90021) (w 0x26042568a6d0dc2 0x266428d85270e86 0xc1c12585f50e06 0xa1413ec0ad133e))) (q (q (w 0xc1c03787df0746 0xd0418b80ad133e 0xa3632a89808507 0x26643a185ff095a) (w 0xc1c381851b04b2 0x92c0be80ad133e 0x266a141c3170506 0xaa6088893d0ca6)) (q (w 0x260413e84ad051e 0x1aac12587030a4e 0xa0c12c89990e86 0xc5c056899f060e) (w 0x96c0aa87b68497 0x2bc1cd81f50262 0xb141918a91073a 0x1f043ea876115c2)))) (q (q (q (w 0xc1c44288831112 0x2e2057c3410532 0x1f541918a9104ce 0x60a098c3410532) (w 0x1e643d882890096 0x1f7c1cd847f04c2 0xc1c0ad82590262 0x29745fd8b490682)) (q (w 0x268418b87c9015e 0x12e056899f0496 0x58404f812b0215 0xb141918a9104ce) (w 0x1f843ef87c10faa 0x12a085c3410532 0x2974085839d0cae 0x2d241a0830717f6))) (q (q (w 0x268418b87c9015e 0x12e056899f0496 0x2be056800b133d 0x732085c0930669) (w 0xc1c4a8412b8a72 0x267a098c0ad133e 0x1e720adc0ad0cb6 0x19444cd416184e6)) (q (w 0x10b454b839e839b 0x89c110808b0022 0x7d617e89a08117 0x111a125c2810da5) (w 0xaac1e281df1252 0xf1a12cc0ad133e 0x199c223833f041a 0x8c42dc8aef0c0e))))))) (q (q (q (q (q (q (w 0x220c4208a45133a 0x166c34a85a50e52 0x1a9c1e2423184b2 0x8c6056899f0462) (w 0x9664b9804b12a1 0x92c0fa84b10462 0x9344cd41f5892a 0x267c32b864b127a)) (q (w 0xe442488231815a 0x5e40fa86ab123a 0x2140bc85cc8497 0x2dec154425b8496) (w 0x85c4c08267895a 0x2b44cf825b0e62 0x24c19e42178496 0x92e15583d90127))) (q (q (w 0x305c19181c700b1 0x16614f83431706 0x1a0c36d85eb0db9 0x1e440f425b851e) (w 0x16f458f825884fb 0x16212cc7430b7e 0x276c43087d506c6 0x166435876110be)) (q (w 0x234402c824312e5 0xc04355821703ea 0x2b44cf825912c6 0x1d0c13386aa8503) (w 0xd62133c0ad133e 0x274c09c8451047e 0xa0448288b116be 0x22cc4308a4514ce)))) (q (q (q (w 0x9644b183010b9e 0x99c4c0852712a2 0x149c38180ad133e 0x258c18082671302) (w 0x966056899f04b2 0x56c017c02f1279 0x217c5148a9912c6 0x29144a889d30b36)) (q (w 0x2604293870310c2 0x2684056899f0262 0x267c4c081cd04b2 0x1d8c10c415b815a) (w 0x267c45984b30a42 0x7f20e6c131015a 0xbbc0b980c9024a 0x1a5c0088b9705ea))) (q (q (w 0x14c40fd82310922 0x258c15581cd131a 0x2a64230826d12e6 0x29145148ebf17f6) (w 0x174c10b886110be 0x56c0b2899b095a 0x166c0fa82591342 0x1d7c12b8f4a839b)) (q (w 0x2454413850d0b4a 0x124434b841b069e 0x24f45f2804112a2 0x17a432b851b131a) (w 0x5944cd81cd0e06 0x174c098815b095a 0x166c10b82591342 0x101a0adc0ad133e))))) (q (q (q (q (w 0x29144a882970056 0xc044598a991106 0x642015c0ad133e 0x1c0c28489510dc6) (w 0x2b44cf83011166 0x6444a8402b8056 0x22cc2d2802b14c6 0xae4b180ad133e)) (q (w 0x1b640e9824f0dc1 0xac4d087430d5e 0xae4c6815b095a 0x7ec08a842f0961) (w 0x2634298802b095a 0xae056899f078a 0x736092821503b5 0x2b44cf802b0519))) (q (q (w 0x225426b821a8057 0x2d7c4308a671162 0x267c180802b0e06 0x14841a78297015a) (w 0x76e056899f0056 0xac0568521133d 0x76e0ed895083eb 0x25ca0fec6cf0e71)) (q (w 0x1d0c12181fd04fa 0x1c0c4308a4502b6 0x76c4b1813103ea 0x26720adc0ad133e) (w 0x22a423080150466 0x28a40ad89a11d7e 0x1c0c430885f148a 0x267c01588b303ea)))) (q (q (q (w 0x4c405681db12c6 0x56e0b08ef88057 0x1c0a0b0c6af1a79 0xac056899f015e) (w 0x2bdc24584c683b7 0x207c4ce868302ce 0x76c4308a4515de 0x5844b981310686)) (q (w 0x59c0ef84b082cf 0x2184009895082cf 0x267c00581310e06 0x912009c02b015a) (w 0xbd40ef893d0376 0x1c0c4308a67148a 0x25cc1bf82ab0262 0x2c4a8834f0026))) (q (q (w 0x4e056899f0056 0x274c16181b9005d 0x144c37484bf097a 0x15ec2bc801301a2) (w 0x299c52289991166 0x1c0c42f8a3d10c2 0x2c4a8834f0262 0x166c056899f0056)) (q (w 0x2c4a88b3d02ce 0x2b40158131133e 0xbe0b980de8027 0x62057c02b015d) (w 0x89c48e40198282 0xac419b83350236 0x77439140df974a 0x218442f8a451452)))))) (q (q (q (q (q (w 0x4c42d382d88263 0x2f142958b5e8263 0x267c0158999131a 0x2c4394167815a) (w 0x267c183802b0b72 0x6e632e834f015a 0x267c01585f51331 0xa7417941db815a)) (q (w 0x2cac5f980de83bb 0x226431f838307de 0x185440684c70972 0x1a0c35481651336) (w 0x76c4308a4513a6 0x267402589731302 0xf8435184808097 0xb64425859b0936))) (q (q (w 0xda413782690336 0x2740ac823f06c2 0x258c20e8297120a 0x22cc4cd8013098e) (w 0x298c4ce834f1342 0x1c0c4308a670d06 0xac4cc83070a5e 0x12a009c0ad133e)) (q (w 0x4c056899f0ca2 0x2d7c439857b0af2 0x133c0dc804b0a5e 0xc1c4d0834f02ce) (w 0x2b44cf802b1332 0x12e22483d08027 0x152009c01312a1 0xdbc09840558c3a)))) (q (q (q (w 0x28a411d82690566 0x15e442f8a630d12 0x2d7c38188730af6 0x254204ec34f060e) (w 0x81c11b40df8372 0xd3c009802b1332 0x267c4a880df133a 0x2bc5af4013815a)) (q (w 0x2b44cf89510026 0xae13483ba8027 0x712056c00b0e05 0x26d2057c4230842) (w 0x16c4bd40df814a 0x8c01282ca8263 0x2b0c206809682b3 0xf3c5f041658e8a))) (q (q (w 0x150c1b0835f028e 0x38a444787271a32 0x2a5451487e70aee 0x21dc43886951d02) (w 0x3ac1a78ad90636 0x4c18782ab0dda 0x29403f898f178a 0x14b40068165018a)) (q (w 0xbbc0688056828f 0x2a54514872706c2 0x54202bc87710e2 0x15dc71441678b5e) (w 0x59c4428a9517c6 0x1c646ac835304d2 0x1c3c28d805715e2 0x2644052807f028e))))) (q (q (q (q (w 0x4c18782ab018a 0x263c2968bc5115e 0xaac06d800d02ca 0x6d41944057861e) (w 0x55c0a881030846 0x1a6c00485510a9e 0x21c418d8a290fce 0x2656c834f060a)) (q (w 0x22bc0098bc5129e 0x2f442bb89931276 0x15c794800d014a 0x31203fc3170a5a) (w 0x1fc062c37f01c2 0xc4402b897080ff 0x2dcc1ee85e681c3 0x1c144a7851b131e))) (q (q (w 0xc44070800d0e1e 0x1fc0068bd10026 0x1fe06280a50a5a 0x38602b800d1b89) (w 0x21c45148187081d 0x4c5e28ad90012 0x1d46394009915e 0xc5c2bb8bd10012)) (q (w 0x34296893b0c62 0x15c07580c5014a 0x27ca004c0e100fe 0xd3c4a940578556) (w 0x2203acbb10e2e 0x14ec247400999ee 0x2ed203fc1250df6 0x1fa049c1a70126)))) (q (q (q (w 0x311c0b140c591e2 0x40e0a7835e81c3 0x1c644388a29043d 0x332476881ad067e) (w 0xa405285670b06 0x158c21d807e828f 0x241c88b1d028e 0x33c4041802906c2)) (q (w 0x2c720a3c6fb098a 0x14cc2fc41518d82 0x14ec349807e82c7 0x29820b2c1250df6) (w 0x1ddc12881750206 0x49400480c900fe 0x2c1c0a3849d0562 0x14ec24e88dc8207))) (q (q (w 0x4940a38431076a 0x19fa0b3c6fb0206 0x186c0b3868101de 0x1bec08188f1065a) (w 0xc4077845a8207 0x187400e8009020a 0x3be08181470452 0x59e0448f4b0149)) (q (w 0x371c35f80331545 0x51c1b080ef02ce 0xcfc114861d003a 0x4d4081822b0d06) (w 0x51c08182290456 0xcc551803081df 0x5c4004815108b6 0x131419788f10c3a)))))))) (q (q (q (q (q (w 0x3bc19886fb19e2 0xc42468a028067 0x143422c85028063 0x1e9433e8031087a) (w 0x1ec0b881510df6 0xcc09281210166 0xcc437d832f11e2 0x190a018c00901de)) (q (w 0x28c019c5030a6e 0x12742ca40ef8df6 0xc444e812501de 0x13fa077c063111e) (w 0x227409286fb0066 0x1b2c07740338062 0x19f2077c0310066 0xcc077846708b2))) (q (q (w 0x186c05985568067 0x1e9444e867b0dea 0x3be01980310d96 0x1bd415886630d01) (w 0xc444e81250df6 0x2cc19e40ef81de 0x1bec01980ef11e2 0xcf2019c031113a)) (q (w 0xac2077c8f10242 0xcc07786f506ca 0xce018889d0df6 0x231429e833308f5) (w 0x27746648011091a 0x3be11382210106 0xc444e86fb0189 0x118c29d8500818b)))) (q (q (q (w 0x1ec0598063018a 0x1bec09288f10442 0x2ce0198031113a 0x18c47880c902c9) (w 0x8840598337029e 0x1bec018889d0066 0xc444e88f100fe 0x116433c40b38df6)) (q (w 0x31627d88dd08ce 0x2945e48bc300e9 0x13ec39e81630a36 0xf741d98491090a) (w 0x171424b41038df6 0x1c2450c873f0da2 0x40c37d83c109de 0x4c44b814d028a))) (q (q (w 0x3bc09286830dea 0xac437d8031113a 0x40e01986710166 0x171424b86d11671) (w 0x1cfc39b41358df6 0x2274077849d026a 0xcc33886fb0062 0x294044820e826b)) (q (w 0x140c39e85670b1a 0x1b409a83b30922 0x227409286fb0012 0xac401982210062) (w 0x40e08186830166 0x292089c1850225 0x23940bb873d041e 0x22403688450086))))) (q (q (q (w 0x44c2b3858d0292 0xf041e983d500c6 0xac401882210012 0x1a0c05983330656) (w 0x89c081801f0ce2 0x14ec062401f8066 0x3bc11081250b1a 0x1bd437d8031113a)) (q (w 0xac400f83b30066 0x227409281b30166 0x7c1d986fb0062 0x236200fc0b30562) (w 0x271c21880630a76 0x884092801f0cf2 0x1bd437d8031113a 0x7e01980b30562))) (q (q (w 0x5e02e86cb002d 0xce1588b190bc1 0xe43e685230911 0xc4c3918087110a) (w 0x22434a870f014a 0x7c00480d10d52 0x1c2201cc6fb0026 0x11ba021c6c10492)) (q (w 0xe402185c502f6 0xf4c2b3858d0292 0x3bc02e88d909fe 0x7c019861b0cfe) (w 0x14ec37d8cf10062 0x19d436585028073 0x7c0198039076a 0xe606686fb0062)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1787965339641208836),(2,4464521941787011907606),(3,323987861369018500814800056533095222304818),(4,16711639223),(5,15033376857),(6,2039893),(7,6247190154822971281194417232568324),(8,13825851550),(9,1785946),(10,7748821341412137749801875699646468),(11,40546261337370479589123646300039127195),(12,981888633555632283),(13,981891931754954907),(15,1121527164871286971),(16,255943100278758124813880449041624268414127751307689988),(20,2089179),(21,24483625881584896529629188),(22,1720444883825385534),(23,77077655081064639145197727),(24,1121525514127270075),(25,604186981159903125474578489498),(26,1116994974384062515),(27,614087779583185000446676451410),(28,616565474858405736846462263450),(29,1153061708111814839),(30,1117009269243183173),(31,1153061706232447158),(34,1824166762401595396),(35,1531272257522516045),(36,1148554810150936760),(37,7140210394950764425551133496877122),(39,262466865186226009010262474756),(40,15906611389),(41,73752998410183411869597864),(42,1071986469458370723),(43,9003069580890380656823),(44,113950040004638025890332727),(45,16711630906),(49,13691617436),(50,1040455772361261255),(51,7728281431212891489357461342298164),(52,972894623742074901),(53,15704457325),(54,16711598134),(55,27984879669),(56,1648378493627318303),(57,208913316880444),(58,208922242547803),(59,1369127825113989160),(60,1917037),(61,873801142919995547),(62,14698569890),(63,1121517267790086306),(65,120410818961567),(68,16711942239),(69,8670884048183659610267),(70,210472778704296257388619669508),(71,8376949639651592785759481083707396),(72,14093884486097729945685),(73,65893467774016297712771223),(74,208912913965085),(75,16711991521),(76,9372063011360159899774),(77,13020446739),(78,38387859366768806357016580),(80,164382223220766),(81,1022438076189417620),(82,17047691390),(83,933443363649051683971060563972),(84,208913316618269),(86,206723219398712),(87,264946674236677399775751061508),(88,14094852773211552759839),(90,3579091738697304424501),(91,544989436686295093),(92,432388448268328987),(93,116011497177243),(94,1711507512082022453),(99,1243039678521843730),(100,117111008805013),(101,959373384130732181),(103,127008761438415),(106,93696215515036357094686751),(107,1252030385236402194),(108,1067482319807004875),(109,1040432681274720425),(111,17046683768),(112,71032435538563446978404508),(113,237712598388891330330898038788),(114,1441249191564607520),(115,1121522766085668959),(116,136904634491092),(117,16712114228),(119,73753145952612452079591586),(120,927846539149631646),(121,25692219515670119061798916),(122,1058472920656478411),(123,571987392802897924),(124,70730278001244872233148578),(126,8302007711856162234504),(127,4381520467844730693157280847921288),(130,17114800353),(131,13422764084),(133,65893467774016297914032279),(134,1153061708313141455),(135,519993456154421085755086708884),(136,1153061707843240111),(138,13020618931),(139,140204444541097),(141,873801142920011931),(142,23576857594774246886965252),(144,986394983572717723),(145,15436030009),(146,14295916706),(149,7859218299542027092124),(151,17047576702),(152,12483231802),(153,65289853504521011769712796),(155,3984938123268387938354),(158,13423263798),(159,115457101611025164501631006),(161,3615958200298955489302),(171,63477654826917779538981774405845417988),(172,1387141674337476613),(173,29017023774026831470190596),(174,58639912860837070832418975),(176,1148544913472184503),(180,8302025743848535482519),(182,8265145766499528933512),(193,1297089471455674396),(195,210015244476447),(198,1878051078298836996),(200,15495837045592844312580),(201,17047027838),(202,9408897950511386706078),(204,1342104577746755623),(206,38387195171372918460817412),(207,68010047306136117734269064),(208,15772475558),(209,9445804952208749117608),(212,849265253812945900113895268434),(216,25503285340),(217,9187577547977010069700),(223,188182603630526434778720468996),(225,1148547112629625007),(226,22972025741072761161400324),(228,96725281459813916304801824),(229,8302007724501754216617),(230,73752592536779442850463906),(231,9408961004756474142907),(232,139650191056948),(233,9445746397715535306924),(234,206723622051928),(236,38386022455304747328085463314986246308),(238,14647012061241271402500),(240,140201558532279),(241,74962034847145010053742648),(244,9445854490704802005084),(245,1035923583082487970),(246,1270046982769172501),(249,414363605069635620),(251,1747438439814627332),(253,8523368656685273522371),(255,127007016165539),(256,8523341629039725543619),(257,3984933620768272171082),(258,9150539874264381292597),(260,1040450275071565960),(261,140204444541144),(263,572016532612939831),(264,115457101723629448165965854),(273,136354878259320),(274,140204376522835),(282,990910679573102740),(284,855785096552456355),(285,15495837013157318402052),(286,11363464596172608782371),(289,17114603707),(291,8634080632029593223327),(293,65894058083342404176658583),(294,1071983718196240553),(301,8781663611609196863597),(302,486421199107579952),(303,1720444883556900943),(305,1747423596542001192),(308,1769956437951479812),(309,1783467236833591300),(310,210015244501039),(311,1823999633479925764),(312,614054530138126393590352691218),(313,1805985234970443780),(314,1157554312018534575),(318,25503285307),(323,572015980105293865),(325,14094753694017871347743),(329,8117540287063193477299),(338,227054654545955),(342,1040442027123564713),(343,9408902441467032993960),(344,13020651699),(345,210015244525599),(346,1035894441594552408),(351,224855362748446),(352,841825826218405933860268695589),(355,11363577186163292930067),(356,213860246470686),(359,217708537167902),(360,4685752248139249926148),(361,77682892686577302802784439),(364,215509513912350),(365,1751936541212688388),(368,139653010489403),(369,792359005176811855153662984224),(370,140203236384963),(373,126458870571104),(374,8523413676736950714534),(376,210015244632111),(388,73753109108653454597046427),(389,1040439828905640104),(394,68010047220550132426768520),(397,572017632124567612),(399,572017632996999260),(400,70729171052474814881349786),(402,71939794170728999499948200),(403,15436030004),(418,990910679572709445),(420,14020939660391073857581),(421,1387139475112828948),(422,1805979736741134340),(428,237712598388891330329757057028),(430,14228742341),(443,1153061708313141431),(444,1540284404982284358),(448,140201558532283),(450,15034212527),(454,6510338100),(457,69827109331029),(469,1540287703919845449),(471,10441303043316683784196),(472,128451984265228652957433923),(475,2877935295169348952082),(478,1153061707239088311),(479,909835989534859443),(485,1787979085415464964),(492,7600905337914900496554),(493,116561924366530),(495,210015244476478),(497,1715997914080157784),(498,940872816387959588486860079108),(501,63477574189989475275853967130372931650),(505,14353287334229856444462),(506,113263121064130),(510,229254751731762),(511,123160269275294),(514,123160269275287),(515,38385682421260335827943428),(516,57491017589530227767376192838092308498),(517,1720444882617032727),(519,8376949635118416150647697652203550),(521,38385682421260335827812356),(530,1144041311227420798),(532,486442641329193010),(533,3394471156330082484260),(538,3984920108869878431818),(547,16040911006),(548,12986944728738331992133),(551,66526158364728),(553,128452353245149422426865732),(555,1751970081485447198),(557,71939757254718455763452074),(558,56494056020445599944195915579765571588),(566,32154218092820564983981748253348431702077932265490),(567,16040943774),(569,819721658540924933),(575,1751961284318208030),(577,940872816830758007448413765636),(590,16711950549),(593,8518926495996231765838400133103620),(595,229263408775218),(597,1540340482491244632),(603,4685914392569376579588),(604,1062978720179380399),(611,1148547663124029642),(612,1058448729051619482),(613,51176981723552188949457165492177485828),(614,50581226299433),(626,213860581916676),(630,571987392802750468),(632,110513200947369),(638,15495837045593314074628),(648,4685752248139249950724),(651,136354475212895),(662,136903896236219),(683,855786745484230805),(697,16644882600),(699,14631469139),(710,123709890928812),(725,1540287703517167695),(729,1148544913606402223),(736,139650460467263),(740,139653010940079),(741,14228111443),(746,1148518522038804630),(752,1099002567986790587),(755,3579091738698311057461),(758,8633950029289935356063),(759,210015244632155),(766,15772475431),(776,441403346520547378),(795,5152311451789907329214400867582106),(804,1040455773703495846),(815,616564869915907603014637543578),(820,123159329726664),(821,855784545857093791),(835,14094456486682390388790),(843,122608902586519),(853,140202833862830),(860,873802793596797090),(864,140203773485214),(869,995399983804268701),(874,1153061708312985787),(885,237501088940082),(887,27985281077),(898,16712106209),(910,25703579701),(918,8523301081247567298711),(925,9445881514501254660270),(933,1148520721666203814),(940,3514721),(944,3547457),(953,116561655308372),(955,63475763668198435427893396),(956,227055728476210),(958,231453774987314),(961,1787975233433673746),(964,3186967),(966,3252503),(975,1720444883825385569),(978,15906726044),(979,25502122043),(980,1071983720075288739),(991,206716306915383),(992,3449141),(994,14020381282764743458908),(995,3547445),(998,3449143),(1001,572010485164761147),(1004,3547451),(1011,3383643),(1012,3514711),(1013,3514715),(1015,3252549),(1016,3187015),(1017,71939757254703061325463722),(1018,14094370921041806483550),(1019,3187019),(1024,3416411),(1027,25703571516),(1030,1071983720075485385),(1032,267424670415232505818739146772),(1039,25502253115),(1041,3121499),(1043,8302007727797335933064),(1044,9187577547977010069652),(1045,4685959432414410801175),(1046,11363464596172608708628),(1049,8523224525002509721750),(1051,3416421),(1052,3449189),(1053,29622077177831479294066738),(1056,3416427),(1058,16711852201),(1059,3187055),(1060,9445881507352818344105),(1064,76775939671081947264417852),(1067,136905574064341),(1068,129208119910569),(1070,463922444840378441),(1075,139651399532665),(1079,1071985919098699949),(1081,544994934445801528),(1082,169328750534697),(1088,119695462328302229329870880),(1094,12987079838376621965392),(1095,1071985919098577069),(1098,1387141674270367780),(1102,1071985916682657955),(1104,1071985916481134748),(1108,1860056473213247567),(1110,1540282755513360451),(1112,1387139475247112212),(1114,136354474958900),(1124,11363685296194319745077),(1126,207262103044125),(1127,837761897788702808),(1144,1099007515990450354),(1146,97318457401512),(1148,16644489273),(1150,1720477324451766366),(1154,169328482099236),(1164,113262516822174),(1168,119857237680279),(1170,9150409311109021220904),(1174,1153052362329940169),(1176,8781690634857973399710),(1243,136354475966553),(1245,900819989153128502),(1248,1144051209583673512),(1252,23958749244),(1256,9187577550176234307643),(1257,25502253109),(1261,3383607),(1265,1062978719374139562),(1271,14056855885013754445856),(1272,1153061708111864030),(1273,1099007517198532786),(1275,8671010170415783207082),(1276,3481957),(1277,1860056470998630479),(1283,69826371223611),(1284,60480320782389),(1286,129208120066218),(1287,1071985917487964323),(1290,71032730839608607928459434),(1291,1387141124581662756),(1293,572013783431135311),(1295,1387210943570026501),(1296,1153045214564786336),(1299,208913719582780),(1300,3383679),(1302,3416405),(1308,15436029957),(1310,3383639),(1313,8053252101),(1314,3416445),(1316,140754603008190),(1326,210015244378174),(1327,15436415097),(1329,3449209),(1331,3416373),(1332,235303609237560),(1334,1153061706232570032),(1340,1148521271623344282),(1341,1071983720075288745),(1342,130857387704359),(1343,3121493),(1348,1720444883556876367),(1351,1558298803558899738),(1353,3984938123267783712821),(1354,3449175),(1356,210015244501047),(1359,210015244525623),(1363,1720444883154198583),(1364,210022761488511),(1369,140203236540582),(1372,126457260343368),(1373,13423149159),(1375,186925097590789),(1378,828759100003524744),(1379,28186607669),(1381,121510263562434),(1382,130307833176236),(1388,25502122037),(1397,102266125508775),(1399,25502244924),(1400,25502163021),(1403,1148547113099509926),(1406,572016532814258231),(1411,17114800341),(1413,1531274456747122756),(1416,127008761045161),(1424,572016529995374614),(1427,3579091739248066789408),(1428,15705358435),(1429,119860459299015),(1430,572017633064108124),(1439,17181909205),(1442,60480320667690),(1444,210015244632123),(1445,1071983720075174051),(1454,8486475165788941131912),(1455,66526628216885),(1460,12483739699),(1462,3449173),(1465,15772475590),(1468,140204444647640),(1469,1153061706299465897),(1473,1396148323836420134),(1482,1891565176118509597),(1483,1040435979809480854),(1486,126458065264724),(1487,1071985919098724554),(1490,1058450378654703779),(1492,3394471156330082484244),(1493,572011034853228594),(1494,1071983720075436227),(1495,972891882211803305),(1496,208914457829467),(1506,123159933780061),(1507,1540282755714842694),(1511,11437481256048577101871),(1512,981901275522916436),(1514,208913719271453),(1515,1067481766225600674),(1522,123708548628649),(1525,12618036870511575318601),(1529,1679549),(1531,8523251548799699968169),(1533,210015244501051),(1538,12684984469),(1540,139649252049017),(1547,1441184320110125104),(1548,1004421478052601992),(1549,1117015867520909405),(1552,139653010899039),(1553,11275280441),(1554,1540282755714842646),(1556,1243039682212888597),(1559,1008926177526276180),(1560,11275280436),(1566,228706942173243),(1571,15906349212),(1582,1022421581367271574),(1595,12175328514744127152194),(1597,128657827389637),(1599,116559507824724),(1601,170427993727007),(1603,231453775011890),(1607,29621708112329671178600470),(1610,136355146301539),(1611,13423149177),(1620,15704285236),(1622,486442642000461874),(1630,9150639029325103300719),(1631,1540282755512967187),(1642,1071983718733037726),(1646,13624737991),(1648,127007486189734),(1651,73752592523266994365243547),(1653,1071983720075288751),(1655,846835010684020544272014229522),(1656,1099007515789058211),(1664,16711852216),(1667,9408879925118163730598),(1669,113261980008599),(1672,29621929590366440528429076),(1685,140204444393673),(1690,25501802541),(1691,231452701007907),(1694,1148548761762881719),(1695,11363640238757300838436),(1696,855786745484386458),(1700,231453775061042),(1705,229255422943323),(1707,15906717853),(1708,25502122029),(1712,69826236891195),(1713,209463542431794),(1716,50581226299412),(1720,1711496514683600956),(1721,1153052360450621608),(1723,1153051260939133103),(1725,3984766966688788135956),(1726,11437553313642615029798),(1727,1441185969377550368),(1730,14094348400292474437726),(1732,1441185969377550384),(1736,486422848576331802),(1738,572007186159878197),(1747,842270998262964375),(1749,1144050659827368025),(1753,1099005316765802659),(1754,1035951068121186399),(1757,136354475868249),(1760,1062978719843868847),(1764,68311909709049317496742046),(1765,544994934445768757),(1770,136351656124469),(1773,113812272791734),(1774,94909827262544455701856282),(1775,116561655308377),(1783,140204444541150),(1789,14094366437784687730794),(1793,106664910143639),(1812,846820508370924167308899942482),(1815,8302034753247350751389),(1818,1008908579635978298),(1822,8781587028974920605832),(1827,900822188578897983),(1828,1523773),(1829,25502892124),(1836,1035937873578999897),(1838,136355146694762),(1841,1058450378587398298),(1842,1035927978377003071),(1843,15436677241),(1847,140204444180655),(1848,14094366414690983952478),(1850,8781505963632006348969),(1851,1144050657008746559),(1853,116559507521573),(1855,828762948495548552),(1856,9371999958215322099796),(1863,16643981373),(1867,562184688034387744004010837196438090530844),(1883,71637525696215513090637978),(1887,3113005),(1905,1860040527677186101),(1911,1693479915943305304),(1912,126451958202425),(1913,136352864600167),(1925,11364149204890700701749),(1935,11364311334479701958709),(1937,140754200232105),(1938,11364248258245455994916),(1939,16711950505),(1946,123156577443936),(1956,7010605019008362463400),(1957,572016532612694076),(1960,1720444883556876335),(1976,8486475165788941131945)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2268766 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ea021c0ef13c5 0xce433f8a15076a 0x4b40e240878c36 0x15443058a4301a6) (w 0x1df440082410a32 0x220c596831b152a 0x12ec37f8723110a 0xf7434a80a500da)) (q (w 0xefc27d85670d52 0x19d4031844107aa 0x127404480870442 0xa541d280090a76) (w 0x10c009803911e2 0x33c4018801f0066 0x1bec0d940398df6 0x18c0a58828810f))) (q (q (w 0x954028808707aa 0xcc01c866d0672 0xce37d801f0062 0xc437d853b002d) (w 0x23c43d280330666 0x16540d940178df6 0x10c46788043093a 0x186c00b867f076a)) (q (w 0xcc37d88f10666 0xe43658ce68073 0xccc00b867f076a 0xc437d88f10c36) (w 0x33c403f80178066 0x308418d40398df6 0x12742b3833f014a 0x19cc36083350072)))) (q (q (q (w 0xac42f081210236 0x1bec6788033002e 0x5e00f86950062 0x398c5d2814101c1) (w 0xc400b8125098a 0x27c1d781ec802f 0x320c0cb85510a9e 0x10ac3e6877d0fce)) (q (w 0xbe46b4887710e2 0x253c14b8ad9069e 0x1b418b85770112 0x14b40098bc50012) (w 0x7e0068017115e 0xc6341841d0869 0x22bc4a785fd05a1 0x294006801706da))) (q (q (w 0x24036801f020a 0x2b1a00bc01f012e 0x1a1473d89050f82 0x5c4c9800900da) (w 0x24ea00fc94f03de 0x12da00fc01f022e 0x181c00f80a50aee 0x14b4004806d129e)) (q (w 0x7e00b8993115e 0x1b8424881f90c8d 0x1b540e78d730092 0x1abc6f7873f1cde) (w 0x7e006801e8067 0x127400f4039908a 0x2941b684068087 0x6ec17d853b0416))))) (q (q (q (q (w 0x22dc4a9893f052e 0x7c004806d0ad6 0x24fa028c0430072 0x2a9c45b89530a22) (w 0x14ec10580a506da 0xe400f800900da 0x1c544388a290086 0x48431b405180a2)) (q (w 0x21402986f50c2e 0x4842e4865e80a7 0x13146d980530022 0x20c00b86fb0066) (w 0x14e0048039003e 0x22427d8567041d 0x1bec38380530616 0x13140368033014a))) (q (q (w 0x7c01c8043167e 0x1440098d010012 0x7e00b8079003e 0x4c39f856b03d1) (w 0xce00f80170052 0xdb47a5834f12a9 0x39c4d18033014a 0x26ac342800900da)) (q (w 0x1bec42b8017003e 0xe605082128067 0x2aea021c64d0065 0x193c0df40519a56) (w 0x3e4317818f004a 0x131427d83c307a6 0x4c1a783511072 0x14dc2b385790af6)))) (q (q (q (w 0x83c57e8f4b110a 0x3cd41b68a9f1572 0x1b40218051014a 0x1bec00f8b290012) (w 0x22400b80790066 0x253a012c845093a 0x1b40828bc51526 0xce29685770012)) (q (w 0x6745e280eb0e09 0x3a041b68bd1063e 0x240368033014a 0x22bc29685771652) (w 0x9400f89911326 0x26006801700f2 0x101a00bc6fb16f1 0x253c14c83051cf6))) (q (q (w 0x12741b388af1276 0x16c08280a5001a 0x263a00fcf270012 0x9600f800d108a) (w 0x1bec00489d100b5 0x94006898f0a76 0x244e04025803e 0x10e01480128067)) (q (w 0x2402d8f231e15 0x38a2028c73f001a 0x1442a18577185e 0x1bc40c80e9001a) (w 0x1f4c06f800900b6 0x1e9c00988770f82 0x1bfc4a780e9178a 0x9400f800900b6)))))) (q (q (q (q (q (w 0x14ec00b8051801a 0x5e00f803300a2 0x5a019c06f1879 0x2fea00bc051108a) (w 0x253c03788830112 0x34004805b108a 0x7c170801f014a 0x2c1c00fc00900b6)) (q (w 0x1abc188804880a3 0x24ea029c017003e 0x2e0c60b831303e2 0x1f2c3ef805300da) (w 0x1444a7806f03e6 0x15ac006800900b6 0xbdc01280290026 0x5c00f86af0092))) (q (q (w 0x3614f8c8e8013 0x165a00bc6af06ed 0x106c0a484630256 0x1aac07e85ff0bee) (w 0xc3401484ad0a7e 0xdec73a401f8082 0xafc4264025844e 0x19ec04586788093)) (q (w 0x14e158815c80a3 0x6619a80190679 0x1c0c42f8a3d1849 0x16e01480130016) (w 0x2482036cda70031 0x1fe190822d00ba 0xbe00d802f02c1 0x2e5c155802900ba)))) (q (q (q (w 0x504017405d86fe 0x2ec02e822d066a 0xdfc0148b970642 0xbe00485730556) (w 0x33542438f490db9 0x185c31e85ed1a7a 0xbc37c81ab03d6 0xbe155837f05ea)) (q (w 0xdfc5eb8c470669 0x1760178d570556 0x5cc69e86c90779 0x1740d38019067a) (w 0xdfc17a8029005e 0xc3417740198556 0x64017c2ab06fe 0xc8403f810a8033))) (q (q (w 0xdfc186823880bb 0x245a289b080ff 0x34f424382ae8107 0x24846e48d570d6a) (w 0x1fc0d2821d02de 0x174049806d035e 0xaac014837f0032 0x37246838a5e810f)) (q (w 0x1be403f81a501ba 0x174049806d035e 0xaac014837f0032 0x101432482228113) (w 0x20c34a8d3d0d56 0x1fc10680930112 0xa402e806d035e 0x21c19b833f0032))))) (q (q (q (q (w 0x6600482ab06fe 0x1b669e82430709 0x2141bf824b04f6 0x6a03fc0190052) (w 0xcd419e83090282 0xbd42ea827703ce 0xa400c808100fe 0x1b200cc37f0556)) (q (w 0xaac1bf82f504fe 0xbd401781ea8037 0x6e00d82ab06fe 0xbd400d81d70ae5) (w 0x6e00482ab06fe 0x42017c07900e9 0x1abc69e8247019e 0xbd400d8b9703ce))) (q (q (w 0x64376837f0556 0x17404986488037 0x34f40bb838507fe 0xdfc15580290d5e) (w 0xe1469e406d8486 0x88a03fc2430d6e 0x34f42cd805b061a 0xbdc036824301a2)) (q (w 0x1fc02e80930e96 0xdfc00d80190dda 0x6600482ab0052 0x1fc00c86b51a15) (w 0x1d0c01d40198036 0xc34020816c8037 0x1f0443a89588077 0x4c1a18a2710ee)))) (q (q (q (w 0x269c00489450052 0x16e004801b0076 0x18143be829912b1 0x107416983f1135a) (w 0x21dc43887e70a9e 0x306c1a18a27094a 0x16c39e873503c2 0x6c4d385170976)) (q (w 0x146c01480130d52 0x2400d8dbb0012 0x145c60d854e80b7 0x2401480130976) (w 0x1b60048ef280bb 0x1d0c086407f8c96 0xd240ad40818d52 0x2d72042c343073a))) (q (q (w 0x35da043c0410a7e 0x17dc0c586ab0f4a 0x12b43a1853f0c02 0x181404380368113) (w 0x1fc256864b0976 0x4c31880810702 0x206004801b0052 0x2bdc4fb83b908b5)) (q (w 0x5e4355891904f2 0x22e014861513e2 0x10d472c85670111 0x1a04341841d10e6) (w 0x1aa425d89ad1b82 0x9e401480130102 0x15bc04240898012 0x1f7c3ec88710ae2))))))) (q (q (q (q (q (q (w 0x1bac3bc8007001a 0x173c0448603094e 0x12ec14f88bb06c2 0x25dc1a180290026) (w 0x22c4d689670602 0x1aa43a1801b1bb6 0x1cd2003c0090102 0x1aa43a180070b36)) (q (w 0x26b45108e58800f 0x182c010400d8012 0x28f41fe80218c12 0x2334346868b13b6) (w 0x1efc439886110be 0x440a9816b001a 0xd0c18080070d56 0xa7c4d688bb06c2))) (q (q (w 0x22c25d897712ce 0x1aa43a1801b1bb6 0x2401480130102 0x212472c40078486) (w 0xc0402c8a5f0f7e 0x1cec4d6896712ee 0x192c006c0090e86 0x1d0c00382431492)) (q (w 0xda02cc6a90036 0x12ec302807f1092 0x3439d80290026 0x1d0c00382431492) (w 0x16400486a90036 0x283c0188054800f 0xac46028776801b 0x1cf408d817700a6)))) (q (q (q (w 0x16cc1c08cd507de 0x6e092880d0c7e 0x32b44b5829712b1 0x1a0c00380291836) (w 0x6c4db40318012 0xf7405a85e71312 0x269c01480130c7e 0x6e00489590a2e)) (q (w 0x11b201bc51b0075 0x1764287844307ce 0x193c4c48945006e 0x19bc00d89ad17d6) (w 0xc469e837f067a 0x342a881010156 0x1aa432e851700ba 0xc5c3d281270d22))) (q (q (w 0x21c43f38877152a 0x269c5d8887b0eb2 0x306c65682950026 0x2434180070052) (w 0x3a3c26589588063 0x130c25a86e91186 0xde004896b0982 0x6a02cc0090449)) (q (w 0x1c60d8517001a 0x2401480130d52 0xc43018605135a 0x36004869100b2) (w 0x21dc53187bf0279 0x1200dc00b0e2a 0x25943bb830101a2 0x2f142b581250196))))) (q (q (q (q (w 0x34f4158807b0036 0x4c248880d05ca 0x3400587a50d06 0x364507863f07ba) (w 0x163548029000e 0x143c3f488f914d1 0x6e004800b0976 0xbbc19f82f710e5)) (q (w 0x166c00d82ab14f2 0x335439e817302ee 0x18fc1ee80050702 0x1aa401480130b66) (w 0x34003800b0d06 0xbbc0688c24800b 0x2a54531870305ee 0xdfc2cd807510ee))) (q (q (w 0xa400982ab1a7a 0x1c00586830d52 0x2ec4175401b801a 0xc67778861148a) (w 0xa400980050036 0x34003800b0d06 0xcf41bf8030800b 0x186c30a866f00f6)) (q (w 0x2c00286f50c3a 0x1a0c00380290026 0x25d2002c00d0f4a 0xf8c006c81f1762) (w 0x181425d8cac8037 0x244d68c1b006a 0xc4005801a8063 0x21dc53181d48037)))) (q (q (q (w 0x1e3a018c00b001a 0x309406b83e7069a 0x20640bf82a7178e 0x21dc438877d054a) (w 0x181425d8d53164e 0x145c006805b0686 0x269c4bd89ad1836 0x6c16680311186)) (q (w 0x4c0038683000a 0x2832006c0090052 0x3406c81a115d6 0x160148691000a) (w 0x306c02e88230f4d 0x36004802912f6 0x684575806101e9 0x1aa430a867b0052))) (q (q (w 0x18fa00dc005098e 0x2fcc029403180ca 0x6541f783811656 0x1854014880d0c7e) (w 0x12e43548055098e 0x131c01880050036 0x6e00286a90c2a 0x1f0452f8f1f12f5)) (q (w 0xd60048e4b10ee 0x2401a8a5f12b1 0xf2c0c08880806b 0x1df40db81bd006e) (w 0x25ac47c8297112a 0x25644d686051186 0x3a3c38c88770f82 0x2c15a40378012)))))) (q (q (q (q (q (w 0x244d189ad0ad6 0x20bc22185d880a7 0x1663458d530406 0x16e1a98181164d) (w 0x6c030c64b00a5 0x1960148013000e 0x10429c816d1a79 0xdc4c48131061a)) (q (w 0x1df43b083ab0532 0x1c6443b887d152a 0x256460d86050976 0x1aa403289a71d1e) (w 0x4c003801b00a6 0xde00481ef0052 0x70c1bf81eb0d71 0x133401a896b00aa))) (q (q (w 0x297c4a289591836 0x1c3548029006e 0xd6004801b000a 0x1df443d82950f89) (w 0x20943f580510702 0x3460d86050976 0xa400989ad00ba 0x19e421b841d003a)) (q (w 0xd403080090c36 0x1c35480290026 0x15ca002c01b000a 0x3564015400d8012) (w 0x20bc43b85ab0bb2 0x202c5168b6d147a 0x10541ee83788057 0x12640c680411032)))) (q (q (q (w 0xd600488c30bb2 0x16ac6ac804f00b9 0x20bc54a8a451002 0x2c2c1e480351062) (w 0x16c42e89890056 0x26b428b899500b2 0x2f1400988c3134e 0x26dc38f85cb0052)) (q (w 0xea463b40358012 0x2c2c2a787f70892 0x19c5b687e70efe 0xe6438c887710e2) (w 0x21842ed85d90e06 0x16745af818d105e 0x244db8b9d05d6 0xa45e280131472))) (q (q (w 0x2c2a01bc71f0b96 0x16c02c83c30056 0x145c4ca803510ba 0xdc46189a7135a) (w 0x2f142e589b7001a 0x4c003801b000a 0x2432e871f0052 0x1e0048e8e800b)) (q (w 0x32fc54c826d076d 0x28a44fd84df0a26 0x21c40bf8b6d152a 0x15d438c8b2710ee) (w 0x9b4164400d8966 0x1c006401b8566 0x1406f89b70a2e 0xa600489a7132a))))) (q (q (q (q (w 0x2562015c0091359 0x244ca40358012 0x13e00489b6806f 0x1bf2029c0091311) (w 0x243a340598012 0x176004896a80b7 0x230a030c0091361 0x244d340658012)) (q (w 0x1fe004894480cf 0x2492040c0091169 0x246d540858012 0x22e0048e5c8113) (w 0x3752049c0091bb9 0x2473b40978012 0x28600481e2813f 0x214201ec0090079))) (q (q (w 0x2404c40a58012 0x2ce0048c948133 0x145a05ac00904e1 0x2447c40bb8012) (w 0x33e0048204818b 0x36a004c0091979 0x7a069ca7b0dea 0x41a00fc4f10e86)) (q (w 0x308c17b8833055a 0x48c062830701ba 0x3140ef812281b3 0x39fc39640db9846) (w 0x48c06ec2ad1066 0x36432a894d0082 0x308c06282f701b6 0x36e2b0801281b3)))) (q (q (q (w 0x37206cc30701b1 0x34a06ec1df0082 0x3f406e40e1888e 0x19206ec0410a7e) (w 0x26ec02e40e7957e 0x3ae778802a81d3 0x19204cc0050131 0x14d441340ef88e6)) (q (w 0x3e6358880c81eb 0xf6207ec6b11259 0xbe445841038556 0x42e7928060820b) (w 0x3ca086c53f0395 0x4540874027804e 0x236011808c81e7 0x3a087c5390265))) (q (q (w 0x12ec0d440018002 0x863738020801f 0x4a089c4c50025 0x10cc009407d80fa) (w 0x46e21d8012822f 0x4a095c4390025 0x1614009412d8b06 0x4d62c380128267)) (q (w 0x4a09ec5b70025 0x47c00941418b76 0x46608c8012823f 0x4a0a2c58b0025) (w 0x48400941478b12 0x5262af80128243 0x4a0a5c55d0025 0x151c21e40138ac6)))))))) (q (q (q (q (q (q (q (w 0x14602a8050829b 0x3a000c29b0001 0x1b94010400f8b5a 0x43c0968e2e8043) (w 0x4d42fc41518a7e 0xc54223415b8316 0x94c0e086dd0192 0x12b40fd829103b2)) (q (w 0x5765f283f10082 0x58630c81e505d9 0x58e25a8d6300e5 0x154a0b2c1070069) (w 0xc9c01a4167815e 0x5b6040870282d7 0x10a0b7c0350b9e 0x29140b8c005005e))) (q (q (w 0x173c06c816f10c2 0xa1412e416f806a 0x1b8406289490d06 0x59425680170db2) (w 0x90c4a587430d5e 0x5960b5816f12a6 0x25c18280d300fd 0x47204bc03505ee)) (q (w 0x1fa08ec18102fe 0x1964029416b8cb2 0x5ce182807e82df 0xa5c098801900b9) (w 0x5de090801282eb 0x20ea01cc2650071 0xec404641798786 0x124c5ae417b89c6)))) (q (q (q (w 0x4d4031417f8832 0xd846ca41338266 0x61625686d8826b 0x4a0c5c1210291) (w 0x4f40a5418f8232 0x4cc03e81958256 0x1f4099814a832f 0x4ce01881ff10de)) (q (w 0x18a0cdc12b0cf1 0x67633c888f022e 0x66e30a86bb0335 0x6965ea857b13dd) (w 0x19e20d3c6191695 0x4820d4c11b0c36 0x6ae08c81a91142 0x53209bc56d026d))) (q (q (w 0x744508a0f00be 0x17e095814a803b 0x5220a5c3d30401 0xf7a0d6c01318f6) (w 0x32a45d541af83a2 0x6ac08f846e8367 0x45e08b80130357 0x34a0daca9912c9)) (q (w 0x46c0a541b9861a 0x6060c08c288297 0x7720dfcd85135d 0x1f40c541c18536) (w 0x70e24580da8317 0x42024c0490d49 0x132400841c58282 0x23e259808e8397))))) (q (q (q (q (w 0x1de1d080770739 0x73e08f81410291 0x756392836d0d0d 0x25e20ebc6071325) (w 0x42e30386230216 0x28b41fe82c10c5d 0x3bc44f41d9906e 0xe3454c894881df)) (q (w 0x3cc1ff41db92a6 0x426084855283bb 0xac20f0c4b3129d 0x44c0a541e3975a) (w 0x52408f80108297 0x14c420d405f80be 0x7a62bf802683cf 0x2820f5c859192d))) (q (q (w 0x21640b540a1869e 0x3afc00a41ed80a6 0x28a451e88a90162 0x227c430885f148a) (w 0x374062401592ae 0x195417b8933129a 0x520f8c7030cae 0x256c29081f103c2)) (q (w 0x7ce18680dc802b 0x540fac0791b95 0x562908015060e 0x79408a807d13e5) (w 0x185431f81a107de 0x2da45e7407d8d4e 0x1e940ce87250422 0x14fc256815b03a2)))) (q (q (q (w 0x1a9c30a865d0c62 0x166c083894912b6 0x21640628949011e 0x6340f080b11862) (w 0x276c514889f12b6 0x7c4430885f147a 0x18fa047c521002a 0x1a9c30a807d0956)) (q (w 0xd745cf83da820f 0x1045f2841b07de 0x7862b68b5e831b 0x22a425141f180fa) (w 0x34d409781f9889e 0x4be42f8a63148a 0xc1c077870310c2 0x23c00a805903e2))) (q (q (w 0x7c40f5801483e3 0x298c0fc885e802b 0x1c0c4308a451a6a 0x2dc06a802083d7) (w 0x172c4b68047052e 0x28f469a809503d6 0x217c5168a4513b6 0xc1c077870310c2)) (q (w 0x562908015011e 0x22bc42c819112c1 0x2843818a6318fe 0x544cb894f060e) (w 0x12dc2838f4a8043 0x7cc4b0834f06da 0x75c03c86571276 0x3da047cddf115e)))))) (q (q (q (q (q (w 0x31fc42c896114fa 0x22bc04786150d4e 0x8400a894f132e 0x93c56685f6802b) (w 0x44437086d90d56 0x1abc002853f095a 0x78402140218e86 0x540108ddf02ca)) (q (w 0x5600a80210ee6 0x18bc16383c90169 0x20e43e08d3713f6 0xa1c4e9887710e2) (w 0x220c0dd84b30162 0x1fc06f86ef1032 0x2d625b805c811f 0x37c032808f03e6))) (q (q (w 0x2aa4335408f8966 0xc340ef80e101a6 0x5bc03f80b5016f 0x23c01e81d91106) (w 0x12cc06f803500ca 0x2cc030806b006e 0x3740b9408f802a 0x2dc0b540b585ee)) (q (w 0x14c01e81d91106 0x2cc04780c5016a 0x12cc06f803500d6 0x3a047c015006e) (w 0x3e03e81070ada 0x37c032809f0a21 0x18540c640b780ba 0x34e256853f0d4e)))) (q (q (q (w 0x34c05bc0b700fd 0xdc01a8059001e 0x3e047801501be 0x18240de80470119) (w 0x12dc2038b6d1a6e 0xa5c04f84130476 0x3c0f680c500ba 0x37c01a8065011e)) (q (w 0x3e00a80370966 0x1f0431784db1059 0x1c38b88771072 0xdc03580b3016a) (w 0xd40f9807f0376 0x103c438408d802a 0x24c40a9800700e6 0x1f4675856d0b5a))) (q (q (w 0x23432e86150d4e 0x12cc06f863100b2 0xdc007851f00a6 0x2cc25b4073802a) (w 0x63405b408d80ca 0x17404686150d4e 0x147c02984ad00e6 0xd4259800f0a36)) (q (w 0x3e00a80df006e 0x304057845302f5 0x6f420184010186 0x18bc27184dd036e) (w 0x21dc43c883916da 0x14c01e83470e36 0x1ac03080b30262 0x90c010856d096a))))) (q (q (q (q (w 0xdc0078043000a 0x3e00a8065006a 0x1d840724015864e 0x1b741a7803d82fa) (w 0x1c0c23285f910d6 0xfb429083db1596 0x3dc420d817f1832 0x3c52f804117ca)) (q (w 0x54183853f095a 0x6aa00ac00f1cce 0x2e72039c1190f4a 0x1c6a00ac00f002a) (w 0x1f1c43b82cb0c5a 0x1172046c81516da 0x23426f408f94fe 0x128a046c3570afe))) (q (q (w 0xf6c28a8441152a 0x106c1ee83ed01a2 0x2f947b8830d01f6 0x19405f853f0082) (w 0x1ba406f84ad006e 0x2b62057c29700ba 0x2db443b84a30afa 0x19401380af09c2)) (q (w 0x1ba403f80df006e 0x23a057c29d0536 0x2542bf80c3011a 0x23614d86e9009a) (w 0x37c0158a1b015d 0x19401b808d0dd2 0xd4007802b0c9e 0x14fc5d7408d802a)))) (q (q (q (w 0x21dc41c862f0786 0x23434681bd1a6a 0x1fc2568605006a 0x54007802b0c9e) (w 0x202c02384a2811b 0x321c2598a1b0ef2 0x37c015860500ca 0x540078037006a)) (q (w 0x135438d4047811a 0x27e43bc88770c5e 0xb0c3e187bd0f82 0x11c3468355037a) (w 0x181401b8035011a 0x11e00780150056 0x2db431781e909bd 0x9c408408d9072))) (q (q (w 0x23443b871b0afe 0x159c2cd81c2804f 0x14fc5f28f710356 0xf940488ad90e4e) (w 0x2db450d8a2910ee 0x1a2c31484e11016 0x194013868300d6 0x1fc06f84ad0c0a)) (q (w 0x3dc2013c02b0c9e 0x20441e1853f021a 0x193c03f80270d1a 0xae415d82b70262) (w 0x1ba414c829b053a 0x12b40158605006e 0xf740688142804f 0x14fc0208be501f6))))))) (q (q (q (q (q (q (w 0x18a44e9408d817e 0x193c03f808d1a22 0xd4302877910e2 0x9c25982f7006e) (w 0xac01b8035008e 0x5d2013c00f002a 0x5e420d40478532 0x193c29f807f0082)) (q (w 0x12d4256802b0c0a 0x1402380430ada 0x3c01b8035004e 0x3c015806d002a) (w 0x4d462e4027802a 0x38f433c8e03032e 0x5fc1f6848b00aa 0x1045f2830d1ee2))) (q (q (w 0x146c01b868300d6 0x17414c8131095a 0xac327807f052e 0x17e401e887c811b) (w 0x2b2c0038717158a 0x5fc60c83ed1c7a 0x2f941868f710836 0x37c28d808d0082)) (q (w 0xd414b805d095a 0xac013864f00fe 0x184201ec015001e 0x1de2047c4d909a6) (w 0xb145d487bd09a2 0xf401a8007011e 0x540158605006e 0xac036800f004e)))) (q (q (q (w 0x10a201ec015001e 0x12d40158605000e 0x11c03580370086 0x5401e8035000a) (w 0x2724317403d801e 0x7c04680de811f 0x10420d83c3011e 0xae415b830500fe)) (q (w 0x3c0158605006a 0x314013851b002a 0x24a046c4ad007a 0x1a0c08081ab07ca) (w 0x2b2c06d80610afa 0x2bbc69a8ad913a6 0x30641f6848b02c6 0x106c3eb887708d6))) (q (q (w 0x2f946438f7101be 0xc1403f801f0082 0x194256808d000e 0xac3028037006a) (w 0x9c28d8015001e 0xac036803d018a 0x256a007c00f002a 0x560b289530726)) (q (w 0x218451680e7025d 0x544e980790e06 0x3c3818861148a 0x1c0c4308a4502e2) (w 0x56007804f001e 0x120c16c8a891321 0x13f44b0836f00fa 0x33c2b581910566))))) (q (q (q (q (w 0x34d45788bd504d2 0x145228a29132e 0x284430885f14c6 0x253c45780590e06) (w 0x13c00a800f131e 0x5200fc0d9001e 0x7c3b9401581b2 0x2ec0064015802a)) (q (w 0xdc02780df00ce 0x3600a800f000e 0x340218047026d 0xdc014806b0166) (w 0x360078015006a 0x115a007c4ad0649 0x210451486670566 0x40a00ac86110be))) (q (q (w 0xcfc0fb8015041a 0x2bbc578894b0276 0x291475f827d0362 0x7cc4a9816d10c2) (w 0x33844ab8ca900f2 0x24cc4a6885903be 0x256c44f86570caa 0x12b40fd819e802b)) (q (w 0x1c0c10480810022 0x15425c80410a72 0x2eac4428b6914c6 0x1e431086a7035e) (w 0x30c44ad800d0d06 0x19544a6801503a2 0x9e0d7895a803f 0x66421180031af9)))) (q (q (q (w 0x59a001c6670cca 0x55425d82a30542 0x1a742d880770366 0x255c654800308ae) (w 0x15bc13581f703de 0x3fa001c571113e 0x494064806301a2 0xf7400e83d70a32)) (q (w 0x1045f282090836 0x1a9c44784bb0b5a 0x12b40fd82b10c2a 0xc38a401d8a62) (w 0x1ebc3dc894b003a 0x1d8475f8045103e 0x2a5452288011082 0x221444188890f9a))) (q (q (w 0x7c57e8953004e 0x340e88655129a 0x544a4895b113e 0x28c58840039862) (w 0x56c07a80cd0d2e 0x2f9420d83d700c6 0x12b4096804102ba 0x298c0b6401d8a62)) (q (w 0x253400e81db110a 0x256c00680030caa 0x79a001cc31002a 0x3c3f94015895a) (w 0x8ec49f893706c2 0x218453180a700de 0x226c35386150d06 0x2c007867a803f)))))) (q (q (q (q (q (w 0xfbc08a801f0e06 0x12ec25b893516e6 0x325c31086a71136 0x1e434586150cae) (w 0x2b2007c0030d06 0x2ec400fc87714c6 0x115c1784027927e 0x1542014c18707e6)) (q (w 0x15c409484bb0b5a 0xde3d881f70392 0x227428c809b01ad 0x1a941b0893708fa) (w 0xf7c6b08a9904da 0x1a9c25d85ad0bde 0x1e2442380290116 0x18ba01ec1870c62))) (q (q (w 0x163469f80bf068a 0x11611781bd0696 0x72401b804d0305 0x1e643d88045006f) (w 0x1f9c3b08187007a 0x20e43e08a951452 0x274c43b887110fa 0x12b429881fb069e)) (q (w 0x325c44d80270b9e 0xc006800f0cae 0x11e4084400f8326 0x1c435284bb0136) (w 0x1c8c13688fd0fea 0x9cc42587970b5a 0x1e4345885904de 0x14c40fd89d30c62)))) (q (q (q (w 0x34d40548a29095a 0xf60c8895e804f 0x9c01181051145 0x274c03c868510b2) (w 0xd3c42c8d708047 0x195401188ab007a 0x20045338a45001a 0xc345fb402380de)) (q (w 0x1c8444681b4804f 0x1362f7800b07be 0x132027c6690cf1 0x216435386d90932) (w 0x16c03a802f0d06 0x291451487590046 0x218442f886914c6 0x532011c00f0006))) (q (q (w 0xcdc33c846b17e6 0x78c02886870092 0xd842e0836d06de 0x61c1ef86150c62) (w 0xa743c1402f9452 0x56416182cb04d6 0xbc43887bd0152 0x1a2c31588590d4e)) (q (w 0x1a0c03c86850d1a 0x146c00681fb099e 0x8c0078703069e 0x1ec401b404d8006) (w 0x1d843f380290f32 0x21dc3e0815910fa 0x21c45148187069e 0x7cc738402993a6))))) (q (q (q (q (w 0x5a400840378b5a 0x32c3bb846b044e 0x1ec02487f3024a 0x17041b781e3113a) (w 0x12630a863106c2 0x1246c482610421 0x1e942c681d50c62 0x2164353802f0d22)) (q (w 0x1140c38029006e 0x20e43e08a290ec2 0x274c43b887110fa 0x12b40fd834f009a) (w 0x3c0f78003001a 0x173c01187030a36 0x216425b80e88053 0x3a2017c0790c42))) (q (q (w 0x25bc1b0836d004e 0xd3c0178d611e96 0xa445584bb0b5a 0x1954381800f0006) (w 0x8c381800b0046 0x2f46a488768047 0x26cc4b68607052e 0xc0118099084a)) (q (w 0x22b4025400f801e 0x38c13585a30fde 0xff2011c13b089a 0x6dc31182bd09ca) (w 0x1b9430483ea804f 0x7dc3f880270c5e 0x226c49f802315e2 0x28f451488370cae)))) (q (q (q (w 0x34d4434875910be 0x291438b87150276 0x1954005870310c2 0x3b40b080c88047) (w 0x12b40fd8015046a 0x7140c540158a62 0x66c0d484b900aa 0x9d447a40278d4e)) (q (w 0x19ec25681850dba 0x325c014c6150d4e 0x2fea017c68300f2 0x42c49b8ee30a0e) (w 0x21c43e08a290cae 0x233c724871710ee 0x111c30c87a8806f 0x1260d6811f0242))) (q (q (w 0x3cc3d24037806e 0xa427c81e51262 0x1a9c03e81a119d6 0xa4c00a80370c2a) (w 0x44c256853103f6 0x20ac5904037825a 0xd3c49a887306da 0xbc32b8c97006e)) (q (w 0x68a017c003001a 0x1a0c03c86150d4e 0x133c017805b0046 0x3400780030c62) (w 0x44c02480148047 0x42017c2b1025a 0x7943d284f901e6 0xa402b80f919d6))))))))) (q (q (q (q (q (q (w 0xbc30a86a70342 0x12b40fd82b1002a 0x5da017c113025a 0x9340d3861719ba) (w 0x1a7405c403794f6 0x36445a48d7f14ba 0x19544b78e47130e 0x21c443e8a290ec2)) (q (w 0x4ca024c0790e2e 0x96c008404b8c2a 0x166c0a0813d1e96 0x216435385c10096) (w 0xc724801d0092 0x32024c5cf001a 0x111c01b404b803a 0xde089812d039e))) (q (q (w 0x3bc53186550079 0x28a4205403d8e06 0x3a44e98b2110e2 0x63a026c079007a) (w 0x185401387a50062 0x111c0258037009a 0xc0968049039e 0x37ea013c00d0226)) (q (w 0x38d404e88fd10b2 0xc60058975143e 0x1dda024c00b03e9 0x5140a480cb080a) (w 0x3f40ce805100aa 0x52c35386150226 0x46419f8eb6809b 0x1e944398145031e)))) (q (q (q (w 0x1a9c0f1804d0d06 0x28a401880490c2a 0x218442f8a6700de 0xc6089800b0e06) (w 0xf2027c04f0db1 0xc402488590016 0xc006802700b6 0x3024011c023001e)) (q (w 0x34007801d004f 0x372a007c02310ce 0x9c04c80790112 0xe011800f0006) (w 0x1c5a007c01f02e1 0x188c6a4401d9c92 0x25ba011c7c1142e 0x7443b80230042))) (q (q (w 0x1d0c03c801716d2 0x59402180050486 0xa00ec0030caa 0x297c001c01d001e) (w 0x18ac06382ca801f 0x232425d83fd053a 0x9cc3c28a67069e 0x34d44e9868b0152)) (q (w 0x22ec00684cf148a 0x259a00ec00312aa 0x4f437a8d4101e2 0x5240ce806309da) (w 0x45c093813908de 0x44c1ac81cf00e6 0x1a0c3458567003a 0x274c56c89771356))))) (q (q (q (q (w 0x29140378aef1a6a 0x22ec2e7800d099e 0x760018955069e 0x43c60c858f1c5d) (w 0x16b40208f71037e 0x34256851b135e 0x399c4418703001e 0xc4d7801d10c2)) (q (w 0x39940be8d7e8047 0x3dc409e81510bf2 0x8c09684ad0a36 0x1f7c43087031cce) (w 0x344aa89af003a 0x3e325800f0006 0xa4453681890021 0x2dec35581d30bfe))) (q (q (w 0x146c73384ad0023 0x1e41a78a5f10e6 0x3c0b280050e86 0x3a5a007c003001a) (w 0x7651e8a290162 0x7dc00e800109c9 0x2e545788d3504da 0x298c5228a671452)) (q (w 0x2c381886110be 0x645d89a31b6a 0x2e0a3868f022d 0x192c4aa8001135d) (w 0x3c001800d099e 0x1400f81b08003 0x10c32589a30ad6 0x6001800f0002)))) (q (q (q (w 0x1f9c207815f0aa1 0x9a2001c56b0976 0x3e69a8af117aa 0x21f424c876105c5) (w 0x1a540fb800f034a 0x1c8c00d811d05b2 0x1a0c159825f1ea2 0x13a00dc68b0d1a)) (q (w 0x68a00ec6a70c2a 0x1a0c035861510b2 0x740f1804c803f 0x77200ec6150d4e) (w 0x17c009811b0256 0x350419b8063029e 0xaac00580730aae 0x2ac1db400b824a))) (q (q (w 0x12ec547877d0a32 0x2a543f3800b0ad6 0x2274012887710e2 0x1a54004863313a6) (w 0x6c02e813106c2 0x2fec393826d0e46 0x97c15980bb1532 0x1c033803500ca)) (q (w 0xac327807f0c0a 0xb2c14e80c68027 0x9cc31587850586 0x34d45788bd50e2e) (w 0x221444187c1148a 0xd403284cf0026 0x2a009c00700ce 0x18543fa8ceb0006)))))) (q (q (q (q (q (w 0x1c9c1b086310cba 0x33ba001c7230d2a 0x1ba414e81c1074e 0x1fc0dd862f0586) (w 0x1a6c167878d0372 0x2a5400180610166 0x21dc43888390f82 0x4c434a801f13a6)) (q (w 0x2fec136872300ba 0x19415980bb1532 0x4c0038067006a 0x3400080df00b6) (w 0x1a0c2b5801c8007 0x1c5c56c813100c2 0x220c522806f15de 0xd400680130006))) (q (q (w 0x400380df00ce 0x6040e4400380b6 0xf2c16d87b50efe 0x10ac0dd81bd036e) (w 0x13043b080071af6 0x6c4656887d0986 0x1403580b3008e 0xd4032800d099e)) (q (w 0x19c00180430ad6 0x6f413140038002 0xa2c23f82610376 0x1c9c6c48725080e) (w 0x1bc1b387df1106 0x6540e540138532 0x44c09681cf00e6 0x43c60c8e2e8037)))) (q (q (q (w 0x7625680411ee2 0x107414e84090e4d 0x19f43be8a290fce 0x21c434a869f0d42) (w 0x294348822110ee 0x37c2b3858d0e32 0x12c01b401f8262 0x17f407b4023801a)) (q (w 0xd1c009402580ca 0x7c00e402780ca 0x181400d84bb0b5a 0x14c401381310056) (w 0x1c01a80df00fe 0xe414d823c8037 0xa2c391802d08ee 0x1f045148761008a))) (q (q (w 0x21dc438887d1072 0x2404189d31412 0x1c00d806b00c2 0x193c06f8035004e) (w 0xac32680530a62 0x26001800d0002 0x18d4315871d0e49 0xa5c04f80f7080e)) (q (w 0xd4032800900ba 0x26000802b01be 0x28a439186950371 0x1ac4e985ad10e2) (w 0x4c400188590046 0x19401a80070026 0x142c7a5401b8002 0x1ac059877d1642))))) (q (q (q (q (w 0x27c14b80250476 0x7e03280df00ba 0x49400a84f901e5 0x24c42c681cd0f4a) (w 0x33ac447802903ca 0xaac30a86a70342 0x56256853103f6 0x18bc416806902ad)) (q (w 0x20e43e08a290fce 0x2cc4e9887710e2 0xbc2d6801500d6 0x6ec32c80530a62) (w 0x4c400f801b00fe 0x19400680070026 0x406f8003006a 0x14c400840098012))) (q (q (w 0x1fc3268053095a 0x1d0c006802b0c9e 0x4600080090006 0x185c01f802107e9) (w 0x2e0c0e38ab30c8e 0x1abc3a1801700ba 0x1bc3e582430262 0x2400882430262)) (q (w 0x600080350006 0x2001c4ad010d 0x48c000400981b2 0x177420f813e8023) (w 0x1f9c3ac81c10a9e 0x21dc438887b0efa 0x2c007856b0976 0xb641678361072e)))) (q (q (q (w 0x3d443938a890fea 0x181400080c50566 0x15ac089805e8017 0x220c5228ad90ace) (w 0x201c3cf400b8016 0xcc098800b00c2 0x1c03f84f10076 0x3141fc8539060a)) (q (w 0x37c01a80650002 0x1b400680bb00ce 0x72003c0090056 0x14d4001810f0b1e) (w 0x1c062800d00da 0x4182807f0056 0x274a001c011006a 0x183425d8ee310e2))) (q (q (w 0x3ac030806b0262 0x140b28019060e 0x406280030086 0xdf450381308007) (w 0x21403580df0cd6 0x1a9c357844700fe 0xd404b83050d2a 0x31400186310012)) (w 0x2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h43 h50 h52 h58 h59 h61 h62 h64 h76 h90 h107 h114 h120 h123 h125 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,(R u1 Z6 1),(R u1 Z6 1)⟩,Z994,(R u52 Z1807 52),Z2487⟩,⟨⟨(R u71 Z311 71),Z3881,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),Z1979,(R Z2752 u125 125)⟩,⟨⟨Z580,Z3978,Z580,Z580⟩,(R u32 Z1382 32),Z2167,(R u52 Z3072 52)⟩,⟨⟨(R u32 Z755 32),Z4104,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1575,Z2351,Z3413⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,Z1039,Z1860,(R u52 (R u50 Z2542 50) 52)⟩,⟨⟨(R u1 Z376 1),(R Z3908 u90 90),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1231 57),Z2038,Z2824⟩,⟨⟨Z625,Z4000,Z625,Z625⟩,Z1440,(R u43 Z2226 43),Z3231⟩,⟨⟨(R u1 Z811 1),Z4139,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 Z1612 32) u64 64),(R u43 Z2387 43),Z3491⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3803,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u6 Z1077 6),Z1905,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z431,Z3930,Z431,Z431⟩,Z1277,(R u57 Z2081 57),Z2847⟩,⟨⟨(R u70 Z667 70),Z4042,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1482 32),(R u76 Z2268 76),Z3296⟩,⟨Z872,Z1687,Z2422,Z3566⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3859,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),(R u70 Z1947 70),Z2707⟩,⟨⟨(R Z526 u107 107),Z3952,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1350,(R Z2141 u58 58),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u7 Z701 7),Z4066,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1534,(R Z2326 u125 125),Z3339⟩,⟨Z935,(R u43 Z1751 43),(R Z2461 u64 64),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1002 u116 116),Z1830,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z315,Z3886,Z315,Z315⟩,(R Z1186 u56 56),(R u71 Z1994 71),(R u62 Z2762 62)⟩,⟨⟨(R Z601 u5 5),(R Z3984 u90 90),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1390,(R u43 Z2177 43),(R (R Z3099 u116 116) u123 123)⟩,⟨⟨(R u76 Z772 76),Z4110,(R u76 Z772 76),(R u76 Z772 76)⟩,(R Z1581 u96 96),Z2360,Z3422⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3746,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1048,(R Z1876 u5 5),(R u52 (R u50 Z2553 50) 52)⟩,⟨⟨(R u1 Z383 1),Z3912,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1237,(R u120 Z2049 120),(R u120 Z2834 120)⟩,⟨⟨(R u6 Z635 6),Z4006,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1453 u61 61),Z2234,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4146,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1647 1),Z2392,Z3517⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3823,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1093 70),(R u6 Z1918 6),(R Z2646 u123 123)⟩,⟨⟨(R u76 Z451 76),Z3938,(R u76 Z451 76),(R u76 Z451 76)⟩,(R Z1294 u58 58),(R u121 Z2100 121),(R u120 Z2887 120)⟩,⟨⟨(R u70 Z674 70),(R Z4048 u90 90),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u62 Z1490 62),Z2280,Z3317⟩,⟨Z900,(R u50 Z1701 50),(R Z2431 u107 107),Z3572⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3863,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1127 7),Z1952,(R Z2725 u61 61)⟩,⟨⟨(R u76 Z560 76),Z3958,(R u76 Z560 76),(R u76 Z560 76)⟩,Z1360,Z2154,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z717 71),Z4072,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1539 32),Z2330,Z3375⟩,⟨Z945,(R u43 Z1763 43),Z2468,Z3623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,(R Z1846 u116 116),(R u57 Z2503 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3898,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u120 Z1202 120),(R u71 Z2002 71),(R u120 Z2783 120)⟩,⟨⟨Z609,Z3988,Z609,Z609⟩,(R u76 Z1411 76),(R u43 Z2192 43),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u1 Z795 1),Z4117,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1585 u96 96),(R Z2376 u126 126),Z3441⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,(R u6 Z1063 6),Z1884,Z2594⟩,⟨⟨(R u65 Z396 65),Z3918,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1260 121),Z2064,(R u120 Z2838 120)⟩,⟨⟨(R u6 Z644 6),Z4014,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1468,Z2260,Z3247⟩,⟨⟨Z840,Z4159,Z840,Z840⟩,Z1661,Z2398,Z3545⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3833,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1100 70),(R u6 Z1925 6),(R u52 Z2655 52)⟩,⟨⟨Z474,Z3942,Z474,Z474⟩,Z1336,Z2118,(R u120 Z2899 120)⟩,⟨⟨Z682,(R Z4054 u90 90),Z682,Z682⟩,(R u62 (R u32 Z1496 32) 62),(R Z2299 u61 61),Z3321⟩,⟨Z916,Z1715,Z2436,Z3579⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3873,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1142 71),(R u7 Z1967 7),Z2736⟩,⟨⟨(R u76 Z570 76),Z3964,(R u76 Z570 76),(R u76 Z570 76)⟩,(R Z1372 u123 123),Z2159,(R u121 Z2934 121)⟩,⟨⟨(R u71 Z726 71),Z4079,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1544 32),(R u62 Z2339 62),Z3382⟩,⟨Z952,Z1778,Z2475,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R Z1850 u116 116),(R u121 Z2529 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3902,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1223 57),Z2011,Z2819⟩,⟨⟨Z616,Z3994,Z616,Z616⟩,Z1429,(R (R u43 Z2196 43) u59 59),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4132,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1599 32),(R Z2381 u126 126),Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3778,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1071 6),Z1892,(R Z2620 u59 59)⟩,⟨⟨(R u65 Z411 65),Z3924,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1271,(R u57 Z2074 57),Z2843⟩,⟨⟨(R u6 Z651 6),Z4036,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1478 u125 125),(R u76 Z2264 76),(R (R Z3260 u123 123) u125 125)⟩,⟨Z856,(R u65 Z1679 65),Z2411,Z3550⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3840,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1110,(R u70 Z1940 70),(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨(R u76 Z501 76),(R Z3948 u90 90),(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1346 u59 59),Z2130,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u7 Z694 7),(R Z4060 u90 90),(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1528 u90 90) u96 96),Z2311,Z3331⟩,⟨Z928,(R Z1742 u114 114),(R Z2456 u64 64),Z3596⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3877,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1150 71),(R u7 Z1974 7),(R Z2747 u125 125)⟩,⟨⟨(R u76 Z576 76),Z3970,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u32 Z1376 32),Z2163,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4085,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1553,(R u62 Z2343 62),Z3388⟩,⟨Z982,Z1799,Z2483,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3683,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z999 u116 116),(R u52 Z1816 52),Z2488⟩,⟨⟨(R u71 Z312 71),Z3882,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,(R u71 Z1988 71),Z2753⟩,⟨⟨Z587,Z3981,Z587,Z587⟩,Z1384,Z2168,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z761 u12 12),Z4105,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1576,Z2356,Z3415⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3735,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1041,Z1869,(R u52 (R u50 Z2545 50) 52)⟩,⟨⟨(R u1 Z377 1),Z3909,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1232 57),Z2042,(R Z2828 u56 56)⟩,⟨⟨(R Z627 u69 69),Z4003,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1450 u61 61),(R u43 Z2228 43),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4141,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 Z1613 32) u64 64),(R u43 Z2388 43),Z3498⟩⟩,⟨⟨⟨Z190,Z3805,Z190,Z190⟩,(R u70 Z1086 70),(R u6 Z1909 6),(R Z2643 u116 116)⟩,⟨⟨Z440,Z3933,Z440,Z440⟩,(R Z1291 u58 58),(R u57 Z2083 57),Z2849⟩,⟨⟨(R u70 Z668 70),Z4043,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u62 (R u32 Z1485 32) 62),(R u76 Z2269 76),(R u120 Z3298 120)⟩,⟨(R (R Z895 u90 90) u114 114),Z1693,Z2424,Z3568⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3860,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1122 7),(R u70 Z1949 70),Z2712⟩,⟨⟨(R u76 Z556 76),Z3955,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1353,(R Z2142 u58 58),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u7 Z703 7),Z4068,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1535 32),(R Z2327 u125 125),Z3341⟩,⟨Z937,(R u43 Z1754 43),Z2462,Z3617⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3707,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1003 u116 116),Z1832,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3895,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1190,(R u71 Z1997 71),(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R Z602 u5 5),Z3985,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1393 32),(R u43 Z2183 43),(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R u76 Z778 76),Z4112,(R u76 Z778 76),(R u76 Z778 76)⟩,(R Z1582 u96 96),Z2362,Z3424⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3756,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1051 u69 69),Z1880,(R u52 (R u50 Z2554 50) 52)⟩,⟨⟨(R u1 Z385 1),Z3915,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u121 Z1255 121),(R u120 Z2051 120),(R u120 Z2835 120)⟩,⟨⟨(R u6 Z638 6),Z4009,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1459,Z2235,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u65 Z834 65),Z4153,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u1 Z1650 1),(R u43 Z2393 43),Z3519⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3824,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1095 70),(R u6 Z1920 6),(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨Z454,Z3939,Z454,Z454⟩,(R Z1295 u58 58),(R u121 Z2107 121),(R u120 Z2888 120)⟩,⟨⟨(R u70 Z676 70),(R Z4049 u90 90),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1492 32),Z2283,Z3318⟩,⟨Z903,Z1704,(R Z2433 u107 107),Z3574⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3864,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u7 Z1129 7),Z1958,Z2729⟩,⟨⟨(R u76 Z563 76),Z3961,(R u76 Z563 76),(R u76 Z563 76)⟩,Z1365,Z2155,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z720 71),Z4074,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1540 32),(R u62 Z2332 62),Z3376⟩,⟨Z947,Z1769,Z2469,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1025 u5 5),Z1847,(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3899,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1210 u96 96),(R u71 Z2003 71),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z610,Z3991,Z610,Z610⟩,(R u76 Z1421 76),(R (R u43 Z2193 43) u59 59),(R u62 Z3178 62)⟩,⟨⟨(R u1 Z798 1),Z4118,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1588 32),(R Z2378 u126 126),Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1065 6),Z1886,(R u52 Z2600 52)⟩,⟨⟨(R u65 Z399 65),Z3921,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1261 121),(R u57 (R u43 Z2067 43) 57),(R u120 Z2839 120)⟩,⟨⟨(R u6 Z647 6),(R Z4032 u90 90),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1471,Z2261,Z3257⟩,⟨⟨Z845,Z4161,Z845,Z845⟩,(R u65 Z1670 65),(R u43 Z2399 43),Z3546⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3835,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1102 70),Z1926,(R u52 Z2656 52)⟩,⟨⟨(R u43 Z490 43),Z3945,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1339,Z2121,(R u120 Z2900 120)⟩,⟨⟨Z686,(R Z4055 u90 90),Z686,Z686⟩,(R u62 (R u32 Z1497 32) 62),(R Z2302 u61 61),Z3323⟩,⟨Z921,Z1721,Z2439,Z3589⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3874,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1144 71),(R u7 Z1968 7),Z2739⟩,⟨⟨(R u76 Z572 76),Z3967,(R u76 Z572 76),(R u76 Z572 76)⟩,(R Z1373 u123 123),Z2160,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z727 71),Z4081,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1547,Z2340,Z3384⟩,⟨(R u52 Z958 52),Z1784,Z2477,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1034,(R Z1851 u116 116),(R u121 Z2531 121)⟩,⟨⟨Z368,Z3905,Z368,Z368⟩,(R u57 Z1225 57),Z2016,Z2820⟩,⟨⟨Z618,Z3997,Z618,Z618⟩,Z1433,Z2223,(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨(R u1 Z806 1),Z4134,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 Z1609 32) u64 64),Z2382,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3780,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1073 6),Z1895,Z2632⟩,⟨⟨(R u65 Z412 65),Z3927,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1272,(R u57 (R u43 Z2076 43) 57),Z2844⟩,⟨⟨(R u6 Z653 6),Z4037,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1479 u125 125),(R u76 Z2265 76),(R Z3262 u123 123)⟩,⟨(R u50 Z860 50),(R u65 Z1682 65),Z2412,Z3555⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3841,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1113 7),(R u70 Z1941 70),(R u52 Z2667 52)⟩,⟨⟨(R u76 Z503 76),Z3949,(R u76 Z503 76),(R u76 Z503 76)⟩,(R Z1347 u59 59),Z2132,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u7 Z695 7),(R Z4062 u90 90),(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R (R Z1529 u90 90) u96 96) u126 126),Z2317,Z3333⟩,⟨Z929,(R Z1744 u114 114),(R Z2458 u64 64),Z3613⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3878,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1152 71),(R u7 Z1976 7),(R Z2748 u125 125)⟩,⟨⟨(R u76 Z577 76),Z3973,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1377,Z2164,(R u121 Z2975 121)⟩,⟨⟨Z735,Z4087,Z735,Z735⟩,Z1571,(R u62 Z2345 62),Z3390⟩,⟨Z983,Z1800,Z2484,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3689,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1000 u116 116),Z1826,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u71 Z313 71),Z3883,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,(R u71 Z1991 71),(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨Z590,Z3982,Z590,Z590⟩,(R u32 Z1386 32),Z2169,Z3091⟩,⟨⟨(R u76 Z766 76),Z4107,(R u76 Z766 76),(R u76 Z766 76)⟩,Z1578,Z2357,Z3417⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3737,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1043,(R Z1874 u5 5),(R u50 Z2547 50)⟩,⟨⟨(R u1 Z379 1),Z3910,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1234 57),(R u120 Z2043 120),(R Z2829 u56 56)⟩,⟨⟨(R Z628 u69 69),Z4004,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1451 u61 61),(R u43 Z2229 43),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4142,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1640,(R u43 Z2389 43),Z3500⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3806,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1089 70),(R u6 Z1912 6),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R Z442 u12 12),Z3934,(R Z442 u12 12),(R Z442 u12 12)⟩,(R Z1292 u58 58),(R u121 Z2096 121),Z2850⟩,⟨⟨(R u70 Z670 70),Z4045,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1487,(R Z2270 u107 107),(R u120 Z3307 120)⟩,⟨(R (R Z896 u90 90) u114 114),Z1695,(R Z2429 u107 107),Z3569⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3861,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1124 7),(R u70 Z1950 70),(R Z2721 u61 61)⟩,⟨⟨(R u76 Z558 76),Z3956,(R u76 Z558 76),(R u76 Z558 76)⟩,Z1354,(R Z2143 u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z706 7),Z4069,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1537 32),(R Z2328 u125 125),Z3372⟩,⟨Z939,(R u43 Z1757 43),Z2464,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1004,Z1836,(R u57 Z2499 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3896,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u120 Z1193 120),(R u71 Z1999 71),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R Z604 u5 5),Z3986,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u76 Z1409 76),(R u43 Z2188 43),(R Z3101 u123 123)⟩,⟨⟨(R Z789 u96 96),Z4114,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1583 u96 96),Z2366,Z3425⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3758,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1053 u69 69),Z1881,(R u50 Z2560 50)⟩,⟨⟨(R u1 Z386 1),Z3916,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1257 121),(R u120 Z2054 120),(R u120 Z2836 120)⟩,⟨⟨(R u6 Z641 6),Z4010,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1465,Z2237,Z3245⟩,⟨⟨(R u65 Z835 65),Z4155,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1653 1),(R u43 Z2394 43),Z3521⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3825,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1097 70),(R u6 Z1923 6),(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨(R u76 Z460 76),Z3940,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1322,(R u121 Z2109 121),(R u120 Z2889 120)⟩,⟨⟨(R u70 Z677 70),(R Z4051 u90 90),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1493 32),Z2285,Z3319⟩,⟨Z907,(R u50 Z1707 50),(R Z2434 u107 107),Z3575⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3866,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1130 7),(R u7 Z1962 7),Z2730⟩,⟨⟨(R u76 Z567 76),Z3962,(R u76 Z567 76),(R u76 Z567 76)⟩,(R Z1370 u123 123),Z2157,(R u121 Z2932 121)⟩,⟨⟨(R u71 Z721 71),Z4076,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1541 32),(R u62 Z2335 62),Z3378⟩,⟨Z950,Z1773,Z2472,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1027 u5 5),(R Z1848 u116 116),(R u121 Z2525 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3900,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1216,(R u71 Z2004 71),Z2806⟩,⟨⟨Z612,Z3992,Z612,Z612⟩,(R (R Z1423 u90 90) u96 96),(R (R u43 Z2194 43) u59 59),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4120,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1590 32),(R Z2379 u126 126),Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1067 6),Z1889,(R u52 Z2601 52)⟩,⟨⟨(R u65 Z405 65),Z3922,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1263 u90 90),(R u57 Z2070 57),(R u120 Z2840 120)⟩,⟨⟨(R u6 Z648 6),Z4033,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1476 u125 125),(R u76 Z2262 76),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z847,Z4166,Z847,Z847⟩,(R u65 Z1673 65),(R u43 Z2401 43),Z3547⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3837,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1103 70),(R u70 Z1935 70),(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨(R u43 Z493 43),Z3946,(R u43 Z493 43),(R u43 Z493 43)⟩,(R Z1344 u59 59),Z2122,(R u120 Z2901 120)⟩,⟨⟨(R u7 Z688 7),(R Z4057 u90 90),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u62 Z1499 62),Z2304,Z3327⟩,⟨Z925,Z1724,Z2444,Z3591⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3875,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1146 71),(R u7 Z1971 7),Z2742⟩,⟨⟨(R u76 Z574 76),Z3968,(R u76 Z574 76),(R u76 Z574 76)⟩,(R Z1374 u123 123),Z2161,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z729 71),Z4082,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1550,(R u62 Z2341 62),Z3385⟩,⟨(R u52 Z964 52),(R Z1794 u107 107),Z2481,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3721,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1035,Z1852,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z370 1),Z3906,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1226 57),Z2022,Z2821⟩,⟨⟨Z619,Z3998,Z619,Z619⟩,Z1434,(R u43 Z2224 43),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R u1 Z808 1),Z4135,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R u32 Z1610 32) u64 64),(R u43 Z2383 43),Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1074 6),(R Z1900 u69 69),Z2633⟩,⟨⟨Z417,Z3928,Z417,Z417⟩,Z1274,(R u57 (R u43 Z2078 43) 57),Z2845⟩,⟨⟨(R u70 Z661 70),Z4039,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1480 u125 125),Z2266,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u50 Z863 50),(R u65 Z1684 65),Z2416,Z3563⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3854,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),(R u70 Z1944 70),Z2700⟩,⟨⟨(R u76 Z506 76),Z3950,(R u76 Z506 76),(R u76 Z506 76)⟩,(R Z1348 u59 59),(R Z2138 u58 58),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u7 Z697 7),Z4063,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R (R Z1530 u90 90) u96 96) u126 126),(R Z2323 u125 125),Z3335⟩,⟨Z931,Z1746,(R Z2459 u64 64),Z3614⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3879,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1153 71),(R u7 Z1977 7),(R Z2750 u125 125)⟩,⟨⟨(R u76 Z578 76),Z3974,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1379,Z2165,(R (R (R Z2998 u90 90) u114 114) u126 126)⟩,⟨⟨Z739,Z4089,Z739,Z739⟩,Z1572,(R u62 Z2346 62),Z3410⟩,⟨Z985,Z1801,Z2485,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1001 u116 116),Z1829,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3885,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u32 Z1168 32),(R u71 Z1993 71),(R u62 Z2761 62)⟩,⟨⟨Z599,(R Z3983 u90 90),Z599,Z599⟩,(R u32 Z1388 32),(R u43 Z2171 43),Z3097⟩,⟨⟨Z769,Z4108,Z769,Z769⟩,Z1579,Z2359,Z3418⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3739,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1045,(R Z1875 u5 5),(R u50 Z2548 50)⟩,⟨⟨(R u1 Z382 1),Z3911,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1235 57),(R u120 Z2045 120),(R u120 Z2833 120)⟩,⟨⟨Z633,Z4005,Z633,Z633⟩,(R Z1452 u61 61),(R u43 Z2231 43),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4144,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1644 1),Z2390,Z3512⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3818,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1091 70),(R u6 Z1915 6),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R Z443 u12 12),Z3937,(R Z443 u12 12),(R Z443 u12 12)⟩,(R Z1293 u58 58),(R u121 Z2098 121),Z2858⟩,⟨⟨(R u70 Z673 70),Z4047,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u62 Z1488 62),Z2276,(R (R Z3313 u96 96) u126 126)⟩,⟨Z898,Z1698,(R Z2430 u107 107),Z3570⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3862,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1126 7),(R u70 Z1951 70),(R Z2722 u61 61)⟩,⟨⟨(R u76 Z559 76),Z3957,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1356,Z2150,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z714 71),Z4071,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1538 32),Z2329,Z3373⟩,⟨Z942,(R u43 Z1760 43),Z2466,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1013,Z1838,(R u57 Z2502 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3897,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u120 Z1196 120),(R u71 Z2000 71),(R u120 Z2782 120)⟩,⟨⟨Z607,Z3987,Z607,Z607⟩,Z1410,(R (R u43 Z2191 43) u59 59),(R (R Z3102 u116 116) u123 123)⟩,⟨⟨Z792,Z4115,Z792,Z792⟩,(R Z1584 u96 96),Z2368,Z3427⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3759,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1057,Z1883,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z391,Z3917,Z391,Z391⟩,(R u121 Z1258 121),Z2059,(R u120 Z2837 120)⟩,⟨⟨(R u6 Z642 6),Z4013,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1466,Z2240,Z3246⟩,⟨⟨(R u65 Z837 65),Z4157,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1659 1),Z2396,Z3524⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3830,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1099 70),(R u6 Z1924 6),(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨(R Z472 u90 90),Z3941,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1334,Z2117,(R u120 Z2893 120)⟩,⟨⟨(R u70 Z679 70),(R Z4052 u90 90),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u62 (R u32 Z1494 32) 62),(R Z2297 u61 61),Z3320⟩,⟨Z913,(R u50 Z1710 50),Z2435,Z3578⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3868,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1139 71),(R u7 Z1965 7),Z2733⟩,⟨⟨(R u76 Z569 76),Z3963,(R u76 Z569 76),(R u76 Z569 76)⟩,(R Z1371 u123 123),Z2158,(R u121 Z2933 121)⟩,⟨⟨(R u71 Z723 71),Z4078,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1543 32),(R u62 Z2337 62),Z3380⟩,⟨Z951,Z1775,Z2473,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1031,(R Z1849 u116 116),(R u121 Z2528 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3901,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1220 57),Z2005,Z2817⟩,⟨⟨Z613,Z3993,Z613,Z613⟩,Z1428,(R (R u43 Z2195 43) u59 59),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4122,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1593 32),(R Z2380 u126 126),Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3776,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1069 6),Z1890,Z2607⟩,⟨⟨(R u65 Z408 65),Z3923,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1270,(R u57 Z2072 57),(R u120 Z2841 120)⟩,⟨⟨(R u6 Z650 6),Z4034,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1477 u125 125),Z2263,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u50 Z854 50),(R u65 Z1676 65),Z2410,Z3548⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3839,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1105,(R u70 Z1938 70),(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨(R Z495 u12 12),(R Z3947 u90 90),(R Z495 u12 12),(R Z495 u12 12)⟩,(R Z1345 u59 59),Z2124,(R u120 Z2905 120)⟩,⟨⟨(R u7 Z691 7),(R Z4058 u90 90),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u62 Z1500 62),Z2306,Z3328⟩,⟨Z926,Z1730,Z2448,Z3593⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3876,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1148 71),(R u7 Z1973 7),Z2745⟩,⟨⟨(R u76 Z575 76),Z3969,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1375,Z2162,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z730 71),Z4084,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1552,Z2342,Z3386⟩,⟨Z972,(R Z1798 u107 107),Z2482,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3722,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1037,Z1857,(R Z2537 u114 114)⟩,⟨⟨(R u1 Z373 1),(R Z3907 u90 90),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1229 57),(R Z2034 u56 56),Z2823⟩,⟨⟨Z622,Z3999,Z622,Z622⟩,Z1439,(R u43 Z2225 43),Z3211⟩,⟨⟨(R u1 Z809 1),Z4137,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R u32 Z1611 32) u64 64),Z2385,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3801,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1076 6),(R Z1901 u69 69),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z421,Z3929,Z421,Z421⟩,Z1275,(R u57 (R u43 Z2080 43) 57),Z2846⟩,⟨⟨(R u70 Z664 70),Z4040,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,(R u76 Z2267 76),(R u120 Z3295 120)⟩,⟨Z866,(R u65 Z1685 65),Z2418,Z3564⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3858,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),(R u70 Z1946 70),Z2706⟩,⟨⟨Z512,Z3951,Z512,Z512⟩,Z1349,(R Z2140 u58 58),(R u120 Z2909 120)⟩,⟨⟨(R u7 Z700 7),Z4065,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R (R Z1533 u90 90) u96 96) u126 126),(R Z2325 u125 125),Z3337⟩,⟨Z933,(R u43 Z1748 43),(R Z2460 u64 64),Z3615⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3880,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1155 71),(R u7 Z1978 7),(R Z2751 u125 125)⟩,⟨⟨(R u76 Z579 76),Z3977,(R u76 Z579 76),(R u76 Z579 76)⟩,(R u32 Z1380 32),Z2166,Z3052⟩,⟨⟨(R u32 Z749 32),Z4102,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1573,(R u62 Z2348 62),Z3412⟩,⟨Z991,(R u52 Z1805 52),Z2486,Z3670⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
