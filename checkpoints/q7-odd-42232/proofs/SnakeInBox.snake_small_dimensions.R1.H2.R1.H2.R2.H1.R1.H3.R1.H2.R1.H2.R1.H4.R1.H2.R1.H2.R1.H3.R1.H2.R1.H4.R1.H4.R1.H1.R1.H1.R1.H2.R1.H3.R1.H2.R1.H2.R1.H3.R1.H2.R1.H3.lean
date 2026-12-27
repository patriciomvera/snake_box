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
private def s2109203 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 11275378728) (lf 286725) (lf 286725)) (lf 4094009381) (lf 14832738501) (lf 69826438324303)) (node (node (lf 1695903) (lf 15435874321) (lf 1695903) (lf 1695903)) (lf 33538661834773) (lf 134705007206549) (lf 140753864851676)) (node (node (lf 10404369013426501156891) (lf 128657893703776) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12685107357) (lf 12839352759550854397980) (lf 3277079)) (node (lf 11208532131) (lf 117111478853827) (lf 6913024067) (lf 3424599))) (node (node (node (lf 172037) (lf 15436128358) (lf 172037) (lf 172037)) (lf 4228259887) (lf 14966989007) (lf 140203773485231)) (node (node (lf 5570207763) (lf 136350717116456) (lf 5570207763) (lf 5570207763)) (lf 828762948696850582) (lf 6510288981) (lf 140754603065534)) (node (lf 4093878293) (lf 69823216705567) (lf 6510338127) (lf 3195179)) (node (lf 30239724216359) (lf 927851487757353094) (lf 7449927719) (lf 3391845))) (node (node (node (lf 9740205138888510980100) (lf 12482723847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040452263) (lf 15101206735) (lf 140753461969072)) (node (node (lf 10182981046450943836164) (lf 123157516910646) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16711622839) (lf 136904298930377) (lf 3195139)) (node (lf 6375612447) (lf 4228358177) (lf 140202699612367) (lf 3408183)) (node (lf 1384489) (lf 972891882211803272) (lf 991273) (lf 3391859))) (node (node (node (lf 1679517) (lf 17046757502) (lf 1679517) (lf 1679517)) (lf 3557187619) (lf 14295916739) (lf 141303956054201)) (node (node (lf 14564139159) (lf 126457259802696) (lf 14564139159) (lf 14564139159)) (lf 103916399648923) (lf 122610379350227) (lf 3244301)) (node (lf 14966841503) (lf 13624713411) (lf 141302345490653) (lf 3342663)) (node (lf 58827831861283) (lf 1053962173263995074) (lf 1071986469458493610) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 12214902838) (lf 1204357) (lf 1204357)) (lf 11611234469) (lf 1695823) (lf 13503516619794991923246)) (node (node (lf 139273) (lf 16644186232) (lf 139273) (lf 139273)) (lf 11363446580124630417428) (lf 9002984002601856041108) (lf 134156258083004)) (node (node (lf 102815008776339) (lf 136354877866086) (lf 102815008776339) (lf 102815008776339)) (lf 4228341807) (lf 14832853149) (lf 3244315)) (node (lf 12013887651) (lf 954875284410613892) (lf 15504007363) (lf 3440987))) (node (node (node (lf 1220741) (lf 16644087928) (lf 1220741) (lf 1220741)) (lf 7449468971) (lf 16040714443) (lf 17248936173)) (node (node (lf 82814444134824463330082835) (lf 13422362676) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3825655861) (lf 8120967257) (lf 17249067257)) (node (lf 10537361557) (lf 105015911309471) (lf 69825498701855) (lf 3457325)) (node (lf 56628540203047) (lf 44535120453701) (lf 127008828350631) (lf 3457383))) (node (node (node (lf 368657) (lf 14227767303) (lf 368657) (lf 368657)) (lf 26941189365801) (lf 8265082710607389065360) (lf 2007267)) (node (node (lf 954848892909928580) (lf 139650191573046) (lf 954848892909928580) (lf 954848892909928580)) (lf 34638710399003) (lf 1117015867454554312) (lf 3293443)) (node (lf 4228112407) (lf 1441185969646010416) (lf 1144037465621479582) (lf 3359035)) (node (lf 89462576903014139050622984) (lf 58829979639883) (lf 1925227) (lf 3539315))) (node (node (node (lf 385041) (lf 1187892) (lf 385041) (lf 385041)) (lf 3691405331) (lf 981901281160872082) (lf 136905573990584)) (node (node (lf 828750302433935496) (lf 119860995244116) (lf 828750302433935496) (lf 828750302433935496)) (lf 855787295844155546) (lf 999920078253801626) (lf 3211535)) (node (lf 6509830173) (lf 14161600707) (lf 141302345375905) (lf 3178833)) (node (lf 129204361732267) (lf 5167996997) (lf 7315742797) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 13422862408) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 5302214727) (lf 16040943791)) (node (node (lf 1187977) (lf 100066832859176) (lf 1187977) (lf 1187977)) (lf 34638307581975) (lf 6376022039) (lf 210015244632126)) (node (node (lf 981871590655615122) (lf 139654620758136) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228309023) (lf 14832804045) (lf 3178785)) (node (lf 29140078370853) (lf 6912811079) (lf 7315677253) (lf 3277149))) (node (node (node (lf 73735) (lf 1105937) (lf 73735) (lf 73735)) (lf 11879702699) (lf 8781650092566125297862) (lf 17248936113)) (node (node (lf 10403111059) (lf 15435874356) (lf 10403111059) (lf 10403111059)) (lf 8120639543) (lf 66526426865737) (lf 141304358969569)) (node (lf 12684894365) (lf 140200551833775) (lf 69825364451359) (lf 3260721)) (node (lf 127004935774371) (lf 119311039013063) (lf 130857387475110) (lf 3441003))) (node (node (node (lf 9887797121271134814212) (lf 15033171975) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 97318524526761) (lf 5704933443) (lf 1859763)) (node (node (lf 3691241495) (lf 123157785346106) (lf 3691241495) (lf 3691241495)) (lf 32439015923739) (lf 51133398278171) (lf 3449251)) (node (lf 10805829783) (lf 1441184869865881632) (lf 53332690051105) (lf 3350935)) (node (lf 828755251310133384) (lf 120410416455883) (lf 61030076801099) (lf 3424633))) (node (node (node (lf 9961593105864873607174) (lf 12483436602) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282388643) (lf 51132995510293) (lf 17248985309)) (node (node (lf 972878685320413320) (lf 136353669906516) (lf 972878685320413320) (lf 972878685320413320)) (lf 4094124085) (lf 53332555817045) (lf 3326223)) (node (lf 1008894837821505680) (lf 8338874188302428700867) (lf 9445746397715736690848) (lf 3375445)) (node (lf 129205167055019) (lf 6241755205) (lf 15906726061) (lf 1105925)))) (node (node (node (node (lf 1597603) (lf 14630821978) (lf 1597603) (lf 1597603)) (lf 15906349229) (lf 7449862223) (lf 17114718415)) (node (node (lf 1204243) (lf 119858042454056) (lf 1204243) (lf 1204243)) (lf 105015777091763) (lf 1540279456575832086) (lf 1720444884026638398)) (node (lf 1946378261) (lf 34638576148527) (lf 6510338139) (lf 3227943)) (node (lf 95119098552483) (lf 98531217785703672605851654) (lf 7315431461) (lf 3440993))) (node (node (node (lf 1122439) (lf 425991) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 12396576851988690042896) (lf 140753462198480)) (node (node (lf 1220629) (lf 102266795671606) (lf 1220629) (lf 1220629)) (lf 66524279119913) (lf 15101272277) (lf 2105569)) (node (lf 1302559) (lf 1144019321196298398) (lf 140202833862875) (lf 3424565)) (node (lf 127005338427555) (lf 7969930299079227113608) (lf 843817) (lf 3309935))) (node (node (node (lf 1286277) (lf 15704580202) (lf 1286277) (lf 1286277)) (lf 797232803100295312) (lf 679955) (lf 16712114389)) (node (node (lf 12282224791) (lf 139650460008506) (lf 12282224791) (lf 12282224791)) (lf 11584825526706189451290) (lf 12765570287955625000986) (lf 3383707)) (node (lf 12819095707) (lf 6644342851) (lf 12986944728738600452128) (lf 3522881)) (node (lf 58827026571307) (lf 129207314800843) (lf 13355929156955920744490) (lf 3539321))) (node (node (node (lf 1302663) (lf 14630469649) (lf 1302663) (lf 1302663)) (lf 837769598262853778) (lf 12544200348022960848916) (lf 17248788669)) (node (node (lf 50031738740763) (lf 128657491050586) (lf 50031738740763) (lf 50031738740763)) (lf 33539064504349) (lf 51133398294557) (lf 3277077)) (node (lf 2886000675) (lf 46734412161093) (lf 876643) (lf 3490133)) (node (lf 1417261) (lf 15906480331) (lf 1941677) (lf 1187845))))) (node (node (node (node (node (lf 286739) (lf 425989) (lf 286739) (lf 286739)) (lf 7315234853) (lf 15906480325) (lf 69826438324271)) (node (node (lf 1695919) (lf 15436226662) (lf 1695919) (lf 1695919)) (lf 29140480991253) (lf 9003002018649834406084) (lf 140753864851644)) (node (node (lf 10404369013426501148690) (lf 136354475212896) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103916332482716) (lf 15101305051) (lf 3326231)) (node (lf 11476967587) (lf 117111747289283) (lf 6913024035) (lf 3490135))) (node (node (node (lf 303109) (lf 15704342533) (lf 303109) (lf 303109)) (lf 7449485359) (lf 16040730831) (lf 140203773452495)) (node (node (lf 1812127763) (lf 139649252048936) (lf 1812127763) (lf 1812127763)) (lf 855785096552431766) (lf 5973385289) (lf 140754602934462)) (node (lf 6241624093) (lf 69823216672815) (lf 8523620447) (lf 3244331)) (node (lf 56628540153895) (lf 1035937878814244998) (lf 61029808365639) (lf 3424613))) (node (node (node (lf 13490266249) (lf 12483354682) (lf 13490266249) (lf 13490266249)) (lf 16040583343) (lf 14027432137) (lf 140753327751344)) (node (node (lf 14295408787) (lf 126456051843126) (lf 14295408787) (lf 14295408787)) (lf 16711622825) (lf 15101272265) (lf 3219847)) (node (lf 2080595991) (lf 4228325409) (lf 140202699612319) (lf 3424567)) (node (lf 26940786663461) (lf 1663051) (lf 598057) (lf 3424627))) (node (node (node (lf 1679533) (lf 11274616849) (lf 1679533) (lf 1679533)) (lf 3557187603) (lf 14295916691) (lf 140754200461528)) (node (node (lf 14563844233) (lf 128656283091016) (lf 14563844233) (lf 14563844233)) (lf 103916399583387) (lf 122610379350219) (lf 3260685)) (node (lf 8191210140627843104918) (lf 14161584323) (lf 123710025179297) (lf 3195211)) (node (lf 10994520702001000833058) (lf 1053962173398212802) (lf 1062978719843958954) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 12482723845) (lf 1335429) (lf 1335429)) (lf 12684992683) (lf 5436465223) (lf 16040943847)) (node (node (lf 270353) (lf 17046683665) (lf 270353) (lf 270353)) (lf 11363464594523139899412) (lf 9003002017000365523092) (lf 2089087)) (node (node (lf 120409073901723) (lf 139653412798566) (lf 120409073901723) (lf 120409073901723)) (lf 4228341791) (lf 15101305045) (lf 3277083)) (node (lf 8338730055520019054755) (lf 1630279) (lf 15504007331) (lf 3490139))) (node (node (node (lf 1351813) (lf 17046683653) (lf 1351813) (lf 1351813)) (lf 4228243495) (lf 14966972615) (lf 16040960209)) (node (node (lf 10134659219) (lf 14227767348) (lf 10134659219) (lf 10134659219)) (lf 31339772813353) (lf 8120901705) (lf 2105599)) (node (lf 12684861595) (lf 140200551866551) (lf 6376087631) (lf 3178801)) (node (lf 88859811084653856798556166) (lf 48933703852103) (lf 130857387704518) (lf 3342697))) (node (node (node (lf 630801) (lf 14228185172) (lf 630801) (lf 630801)) (lf 3288719401) (lf 1728595) (lf 2007251)) (node (node (lf 1237015) (lf 109963645616186) (lf 1237015) (lf 1237015)) (lf 33539064487963) (lf 1794139) (lf 3326211)) (node (lf 6375596055) (lf 1441185969646010400) (lf 1144037465621381278) (lf 3391803)) (node (lf 97318121824393) (lf 58829979607107) (lf 61030211084363) (lf 3252619))) (node (node (node (lf 647185) (lf 12214255633) (lf 647185) (lf 647185)) (lf 3959840803) (lf 1744981) (lf 140754200232120)) (node (node (lf 972865490509791368) (lf 123159530176596) (lf 972865490509791368) (lf 972865490509791368)) (lf 846779546229620890) (lf 990912328639266970) (lf 3244303)) (node (lf 10625756950164884652048) (lf 15235342531) (lf 9445746397716005191888) (lf 3211601)) (node (lf 102815948431523) (lf 5436448837) (lf 7315742765) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 14227767301) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 7449731147) (lf 17114718439)) (node (node (lf 1319057) (lf 102265856147496) (lf 1319057) (lf 1319057)) (lf 11437260579666835947558) (lf 6375923735) (lf 210015244501054)) (node (lf 981886983818403986) (lf 8523341879) (lf 14832803997) (lf 3211553)) (node (lf 3020234789) (lf 5302181955) (lf 6644342821) (lf 3318163))) (node (node (node (lf 188423) (lf 1187975) (lf 188423) (lf 188423)) (lf 11879702695) (lf 1712209) (lf 17248919761)) (node (node (lf 12013723795) (lf 15704342580) (lf 12013723795) (lf 12013723795)) (lf 66524279136297) (lf 66526963769417) (lf 17249067233)) (node (lf 14832378013) (lf 140200551833759) (lf 8523604047) (lf 3309873)) (node (lf 100617059377319) (lf 119311039013061) (lf 1071983720075411622) (lf 3457387))) (node (node (node (lf 1286289) (lf 15033491552) (lf 1286289) (lf 1286289)) (lf 11879702701) (lf 5704933395) (lf 1728691)) (node (node (lf 10256632915856606773254) (lf 126456320278586) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 11584834534455804051498) (lf 51133398212635) (lf 3482023)) (node (lf 12819112095) (lf 1597507) (lf 53332690018337) (lf 3375425)) (node (lf 828759099802173576) (lf 120410282221763) (lf 61030076604459) (lf 3449251))) (node (node (node (lf 1302673) (lf 13422362641) (lf 1302673) (lf 1302673)) (lf 12282388627) (lf 12544200349672429731908) (lf 17248985277)) (node (node (lf 1269787) (lf 139652204838996) (lf 1269787) (lf 1269787)) (lf 4094124077) (lf 53332555817037) (lf 3522835)) (node (lf 1335331) (lf 1613893) (lf 9445746396616225063072) (lf 3391829)) (node (lf 129205167022243) (lf 14027432139) (lf 15906726093) (lf 1089543)))) (node (node (node (node (lf 873787397950718084) (lf 15033171973) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 100949364644900102929465414) (lf 17114718383)) (node (node (lf 1543675923) (lf 123156577386536) (lf 1543675923) (lf 1543675923)) (lf 105015642841239) (lf 1540282755513368598) (lf 141304358756543)) (node (lf 6241361947) (lf 34638576148511) (lf 53332690034767) (lf 3309863)) (node (lf 94569074278532) (lf 127007083520195) (lf 1603340847549022244) (lf 3490145))) (node (node (node (lf 1237127) (lf 1105972) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 114912858317001) (lf 140753462198448)) (node (node (lf 46732801122323) (lf 109963377180726) (lf 46732801122323) (lf 46732801122323)) (lf 8120639529) (lf 136903762026697) (lf 17249018081)) (node (lf 2214846491) (lf 1144019321196232862) (lf 123710025195679) (lf 3506485)) (node (lf 127005875298467) (lf 936859236700815496) (lf 8121016393) (lf 3342703))) (node (node (node (lf 1417349) (lf 16643981319) (lf 1417349) (lf 1417349)) (lf 1466419) (lf 6107586627) (lf 2007253)) (node (node (lf 100615985488019) (lf 116561655005256) (lf 100615985488019) (lf 100615985488019)) (lf 11584834533905444192282) (lf 12765570287955624935450) (lf 3178761)) (node (lf 14966579355) (lf 5033746499) (lf 12986944728738332016672) (lf 3547567)) (node (lf 58827831877675) (lf 129207314768067) (lf 13355938164155175485482) (lf 3187075))) (node (node (node (lf 1433735) (lf 14630920282) (lf 1433735) (lf 1433735)) (lf 31339638579237) (lf 121510330785941) (lf 16443613405)) (node (node (lf 50031738707987) (lf 136354072559706) (lf 50031738707987) (lf 50031738707987)) (lf 4094074925) (lf 53332555767885) (lf 3293461)) (node (lf 3422871587) (lf 5704851525) (lf 811075) (lf 3539285)) (node (lf 3288703019) (lf 14027432133) (lf 1957999) (lf 1089553))))) (node (node (node (node (node (lf 548883) (lf 1089588) (lf 548883) (lf 548883)) (lf 90673421238059478307651620) (lf 15906611405) (lf 69826438291535)) (node (node (lf 927837191354318982) (lf 15704662122) (lf 927837191354318982) (lf 927837191354318982)) (lf 11363464596172608782372) (lf 8117540287063797563540) (lf 140753864720572)) (node (node (lf 87421711769747) (lf 139653010145376) (lf 87421711769747) (lf 87421711769747)) (lf 1564735) (lf 14832853205) (lf 3162395)) (node (lf 11476983971) (lf 117111747322053) (lf 7181459523) (lf 3359067))) (node (node (node (lf 565253) (lf 15704563818) (lf 565253) (lf 565253)) (lf 3154468903) (lf 13893198023) (lf 140203773452463)) (node (node (lf 3422740499) (lf 12214255668) (lf 3422740499) (lf 3422740499)) (lf 855784546461073558) (lf 8120901717) (lf 1153061708313116862)) (node (lf 85837127663781805736280084) (lf 69823216672799) (lf 6510338079) (lf 3260715)) (node (lf 30239724199971) (lf 1035941177349128326) (lf 13208364209366475784230) (lf 3457381))) (node (node (node (lf 7379454313395251101828) (lf 13422362631) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8781505959783715651750) (lf 15101206733) (lf 679987)) (node (node (lf 117108525670547) (lf 128655075131446) (lf 117108525670547) (lf 117108525670547)) (lf 136351858475176) (lf 16711950553) (lf 3227907)) (node (lf 4228112411) (lf 4228259873) (lf 1144037465621479630) (lf 3506487)) (node (lf 3288670247) (lf 58829979623499) (lf 8120770601) (lf 3473779))) (node (node (node (lf 918828892453732484) (lf 11275477032) (lf 918828892453732484) (lf 918828892453732484)) (lf 3959873587) (lf 14698569923) (lf 140754200461496)) (node (node (lf 14564139157) (lf 136352864600136) (lf 14564139157) (lf 14564139157)) (lf 855787295844221098) (lf 999920078253867210) (lf 3293453)) (node (lf 1318945) (lf 15235326147) (lf 123709890961617) (lf 3244363)) (node (lf 10994736874783114616866) (lf 1679437) (lf 1071985919098699946) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 12483338298) (lf 1597573) (lf 1597573)) (lf 15906218155) (lf 6376005711) (lf 17114718443)) (node (node (lf 401425) (lf 17046839422) (lf 401425) (lf 401425)) (lf 11363464596172608667668) (lf 9003002018649834291348) (lf 69826438225983)) (node (node (lf 120409073868947) (lf 136355146301546) (lf 120409073868947) (lf 120409073868947)) (lf 8523341883) (lf 15101305037) (lf 3391773)) (node (lf 1351717) (lf 4899528771) (lf 15772442819) (lf 3539291))) (node (node (node (lf 1613957) (lf 17046741118) (lf 1613957) (lf 1613957)) (lf 7449468967) (lf 16040714439) (lf 16040960177)) (node (node (lf 10403094675) (lf 14630469684) (lf 10403094675) (lf 10403094675)) (lf 66524279136309) (lf 53332287332425) (lf 17249067233)) (node (lf 14832345243) (lf 140200551866543) (lf 8523604059) (lf 3211569)) (node (lf 88859811120685952352403462) (lf 5436416071) (lf 130857387704486) (lf 3359083))) (node (node (node (lf 368669) (lf 14630469639) (lf 368669) (lf 368669)) (lf 3288703017) (lf 696403) (lf 2007219)) (node (node (lf 30238650327059) (lf 116560715481146) (lf 30238650327059) (lf 30238650327059)) (lf 33539064422427) (lf 52233044189211) (lf 3350935)) (node (lf 6375858207) (lf 1441185969645944864) (lf 1144036915530023070) (lf 3440955)) (node (lf 828759099802173604) (lf 12175256455500821782594) (lf 61030211084331) (lf 3375481))) (node (node (node (lf 385055) (lf 12215001142) (lf 385055) (lf 385055)) (lf 3959840787) (lf 48933972369429) (lf 1153058410180837560)) (node (node (lf 972878684649324680) (lf 126458065109076) (lf 972878684649324680) (lf 972878684649324680)) (lf 855786745484361882) (lf 999919527894007962) (lf 3260687)) (node (lf 15100813471) (lf 14161633475) (lf 9445746397716005191840) (lf 3260753)) (node (lf 129204227498147) (lf 6241787981) (lf 1941739) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 14228168788) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 6375989319) (lf 16040911055)) (node (node (lf 1450129) (lf 109962437656616) (lf 1450129) (lf 1450129)) (lf 11437260579666835947542) (lf 1540282755513466950) (lf 1720444884026638398)) (node (lf 1286173) (lf 8523341871) (lf 8265136760400524181660) (lf 3277089)) (node (lf 3557105701) (lf 6912794691) (lf 892997) (lf 3375457))) (node (node (node (lf 319495) (lf 11274616839) (lf 319495) (lf 319495)) (lf 12819243183) (lf 53331750412365) (lf 15906513073)) (node (node (lf 14161207443) (lf 16643981364) (lf 14161207443) (lf 14161207443)) (lf 3825639465) (lf 123709622493385) (lf 2105593)) (node (lf 12684861589) (lf 860289795624386718) (lf 8523603999) (lf 3375413)) (node (lf 127005338443943) (lf 114912455598217) (lf 991335) (lf 3506539))) (node (node (node (lf 1417361) (lf 15435874311) (lf 1417361) (lf 1417361)) (lf 11879702697) (lf 745555) (lf 134155586912434)) (node (node (lf 10671546515) (lf 128655343566906) (lf 10671546515) (lf 10671546515)) (lf 11584834534455804051482) (lf 50033349713947) (lf 3514795)) (node (lf 14966595743) (lf 4765294659) (lf 12986944728738600517712) (lf 3408193)) (node (lf 828759099802157192) (lf 129206375243971) (lf 13355938164705535475786) (lf 3473785))) (node (node (node (lf 1433745) (lf 13422960712) (lf 1433745) (lf 1433745)) (lf 12550824099) (lf 12544200349672429731860) (lf 17248919773)) (node (node (lf 50029859676187) (lf 123159932829786) (lf 50029859676187) (lf 50029859676187)) (lf 4094124061) (lf 53332555816989) (lf 3178773)) (node (lf 2617548835) (lf 46734412128323) (lf 1859683) (lf 3424597)) (node (lf 837765199746654370) (lf 13758980293) (lf 15906726061) (lf 1106053)))) (node (node (node (node (lf 1089541) (lf 15033475168) (lf 1089541) (lf 1089541)) (lf 3288719403) (lf 14027448523) (lf 140203773485287)) (node (node (lf 1812111379) (lf 126455112319016) (lf 1812111379) (lf 1812111379)) (lf 855785096552530086) (lf 1540282755110715414) (lf 140203773386943)) (node (lf 2214830101) (lf 69823216705591) (lf 69825498701915) (lf 3375401)) (node (lf 1368103) (lf 127007486189767) (lf 1892455) (lf 3514795))) (node (node (node (lf 1368199) (lf 12214255623) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 123709085573321) (lf 130857723101360)) (node (node (lf 46732801187861) (lf 116560447045686) (lf 46732801187861) (lf 46732801187861)) (lf 12416639145) (lf 14564368585) (lf 3162371)) (node (lf 2214846487) (lf 1144019320927797406) (lf 140202833862863) (lf 3522869)) (node (lf 127005875364007) (lf 972888033719779464) (lf 8121016361) (lf 3482023))) (node (node (node (lf 1679493) (lf 16644104312) (lf 1679493) (lf 1679493)) (lf 3691421747) (lf 6107586579) (lf 2039929)) (node (node (lf 819742003734659206) (lf 119860189937736) (lf 819742003734659206) (lf 819742003734659206)) (lf 105016045559979) (lf 12765561280206010400794) (lf 3178765)) (node (lf 12819095703) (lf 6644359235) (lf 12986944727638820388896) (lf 3178821)) (node (lf 58827026554915) (lf 981897982156300482) (lf 1071986469458690250) (lf 3219847))) (node (node (node (lf 1695879) (lf 15033171985) (lf 1695879) (lf 1695879)) (lf 31339638579221) (lf 119311307415701) (lf 16443613373)) (node (node (lf 10404224882845128286226) (lf 139652607492186) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094074909) (lf 53332555767837) (lf 3211543)) (node (lf 3422904355) (lf 5704884293) (lf 811043) (lf 3359063)) (node (lf 3020251173) (lf 14832771277) (lf 69826438324327) (lf 1187973))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12214255621) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686315) (lf 8707854109071898132676) (lf 69826438291503)) (node (node (lf 1187857) (lf 16643981329) (lf 1187857) (lf 1187857)) (lf 11363464596172608782356) (lf 9003002018649834406036) (lf 140753327849660)) (node (node (lf 120409073885339) (lf 128658296356966) (lf 120409073885339) (lf 120409073885339)) (lf 4228341815) (lf 14832853197) (lf 3195163)) (node (lf 12013854883) (lf 918844288368394372) (lf 15772475619) (lf 3391835))) (node (node (node (lf 1122437) (lf 16643981317) (lf 1122437) (lf 1122437)) (lf 4228243499) (lf 14966972619) (lf 9372022478413690945710)) (node (node (lf 3422773267) (lf 12482723892) (lf 3422773267) (lf 3422773267)) (lf 1515577) (lf 6510288969) (lf 140203706269886)) (node (lf 10805813403) (lf 105015911309487) (lf 69825498701903) (lf 3309867)) (node (lf 56628540137507) (lf 1646665) (lf 131407143526599) (lf 3424615))) (node (node (node (lf 237585) (lf 13422878792) (lf 237585) (lf 237585)) (lf 1450033) (lf 15101206729) (lf 203416228479026)) (node (node (lf 14295474325) (lf 136351656640566) (lf 14295474325) (lf 14295474325)) (lf 1531963) (lf 16711885001) (lf 3260675)) (node (lf 6375596059) (lf 11806195463340117327904) (lf 1008928926708908190) (lf 3522871)) (node (lf 3288670245) (lf 58829174300739) (lf 1621361843396739112) (lf 3506547))) (node (node (node (lf 253969) (lf 426001) (lf 253969) (lf 253969)) (lf 3691405347) (lf 14698569875) (lf 1153058410180837560)) (node (node (lf 14564139169) (lf 139651399532616) (lf 14564139169) (lf 14564139169)) (lf 855787295844221082) (lf 999920078253867162) (lf 3162383)) (node (lf 6509830175) (lf 13624729795) (lf 141302345474265) (lf 3457359)) (node (lf 102816082665643) (lf 5436448843) (lf 1941613) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 13422362629) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 7449747535) (lf 16040943823)) (node (node (lf 663569) (lf 11274715176) (lf 663569) (lf 663569)) (lf 1499191) (lf 6376071191) (lf 210015244632158)) (node (node (lf 837756402579759250) (lf 139653681234026) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228309039) (lf 15101304989) (lf 3440925)) (node (lf 3557072931) (lf 5302198343) (lf 15772442787) (lf 3178845))) (node (node (node (lf 1105927) (lf 1187847) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 16040845519) (lf 17248936145)) (node (node (lf 14161191059) (lf 15033172020) (lf 14161191059) (lf 14161191059)) (lf 3825655849) (lf 66526963769429) (lf 17249067257)) (node (lf 10805813397) (lf 140200551866527) (lf 69825364451407) (lf 3244337)) (node (lf 100616656707747) (lf 5973352521) (lf 127008761233574) (lf 3391851))) (node (node (node (lf 630829) (lf 14630838362) (lf 630829) (lf 630829)) (lf 11215841098488869093392) (lf 6107603027) (lf 1859795)) (node (node (lf 3691175955) (lf 119859250413626) (lf 3691175955) (lf 3691175955)) (lf 34638576115739) (lf 51133398278219) (lf 3416479)) (node (lf 10805829787) (lf 1441185969377509408) (lf 1843297) (lf 3522875)) (node (lf 792726454291169416) (lf 12175328513094859710530) (lf 59930564976683) (lf 3408249))) (node (node (node (lf 647215) (lf 12482723857) (lf 647215) (lf 647215)) (lf 12550856883) (lf 51133264076821) (lf 17248985325)) (node (node (lf 972878685320429704) (lf 128657088397396) (lf 972878685320429704) (lf 972878685320429704)) (lf 1548349) (lf 1810525) (lf 3293455)) (node (lf 15100813469) (lf 15235375299) (lf 9445746397716005126304) (lf 3342673)) (node (lf 129205167038635) (lf 7315529805) (lf 15906726093) (lf 57349)))) (node (node (node (node (lf 1597587) (lf 14630469637) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 7449731143) (lf 16040911023)) (node (node (lf 1712273) (lf 116559507521576) (lf 1712273) (lf 1712273)) (lf 11437233557518980268054) (lf 1540282755513466902) (lf 1720444884026638398)) (node (lf 2214830107) (lf 8523341855) (lf 1826911) (lf 3211559)) (node (lf 3557138469) (lf 6912860231) (lf 892965) (lf 3408225))) (node (node (node (lf 581639) (lf 11275395112) (lf 581639) (lf 581639)) (lf 16040468655) (lf 53331750395977) (lf 17248690353)) (node (node (lf 7748434236364146507923) (lf 17046683700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8120639541) (lf 136904298930389) (lf 17249018081)) (node (lf 14832607389) (lf 1144019321196298414) (lf 123710025195727) (lf 3391797)) (node (lf 127005875314855) (lf 972891882211819716) (lf 843849) (lf 3285391))) (node (node (node (lf 1679505) (lf 15436144742) (lf 1679505) (lf 1679505)) (lf 11879686313) (lf 680003) (lf 2040053)) (node (node (lf 12282159251) (lf 136351925076026) (lf 12282159251) (lf 12282159251)) (lf 11584834534455803985946) (lf 12765570287955625001034) (lf 3547567)) (node (lf 10671579287) (lf 5033730115) (lf 12986944728738600517664) (lf 3440961)) (node (lf 1400875) (lf 129207314784459) (lf 13355938164705535475754) (lf 3506553))) (node (node (node (lf 1695889) (lf 14228267092) (lf 1695889) (lf 1695889)) (lf 12550824083) (lf 12544182333624451366932) (lf 17248919741)) (node (node (lf 50031738724379) (lf 126458467762266) (lf 50031738724379) (lf 50031738724379)) (lf 33539064504365) (lf 51133398294605) (lf 3227925)) (node (lf 2885984291) (lf 5704818755) (lf 843875) (lf 3473749)) (node (lf 1053937981860438178) (lf 14832738507) (lf 1941709) (lf 139269)))) (node (node (node (node (lf 73733) (lf 15435874309) (lf 73733) (lf 73733)) (lf 3288719399) (lf 14027448519) (lf 131407411994799)) (node (node (lf 3422724115) (lf 128654135607336) (lf 3422724115) (lf 3422724115)) (lf 855785096552530070) (lf 1777753) (lf 140754603065566)) (node (lf 6241394717) (lf 69823216705583) (lf 53332690034719) (lf 3457321)) (node (lf 30239321546787) (lf 127007486173379) (lf 7449927751) (lf 3375461))) (node (node (node (lf 1630343) (lf 12214919222) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 14027448521) (lf 1153052362329948336)) (node (node (lf 10182836931262867980292) (lf 119858981978166) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 136901614297257) (lf 16711885013) (lf 3187075)) (node (lf 4228128799) (lf 4228358193) (lf 140202833862815) (lf 3359031)) (node (lf 6715398561535624495238) (lf 972891882211819656) (lf 991305) (lf 3359091))) (node (node (node (lf 1417373) (lf 17046683655) (lf 1417373) (lf 1417373)) (lf 3959857203) (lf 14698586323) (lf 206716306915384)) (node (node (lf 12416458903) (lf 123158724870216) (lf 12416458903) (lf 12416458903)) (lf 105016045559963) (lf 12765570287405265141786) (lf 3195149)) (node (lf 14966579351) (lf 13356277955) (lf 123710025212121) (lf 3227975)) (node (lf 58827831894059) (lf 1053955576194228418) (lf 1071986469458690218) (lf 3416479))) (node (node (node (lf 1433759) (lf 15033573472) (lf 1433759) (lf 1433759)) (lf 33538661834789) (lf 121510330671253) (lf 16443482301)) (node (node (lf 10404368998033204142098) (lf 126458870415456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12685107373) (lf 12839366271999406604316) (lf 3227927)) (node (lf 6644129827) (lf 97926090784102505085681668) (lf 7181492323) (lf 3408215)) (node (lf 3288703013) (lf 15906513101) (lf 61030076833871) (lf 11274616837))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244e47884a11205 0x244c25284a911d5 0xac415b88a49227 0x12a425588de922b) (w 0x2466489865e922f 0x16ba48dc1b70b5d 0xaf4077491d8362 0x24863748070923f)) (q (w 0x1c436087dd0dd1 0x69c0d48923800e 0x249e18e8690924b 0x1a2248dc6511235) (w 0x17cc03249298cb6 0x1aa434f45f38bea 0x24b63f1873e9257 0x14435e87db0db9))) (q (q (w 0x1a498c007125f 0x1b0c36f46bd8d7a 0x24ce37486df80a2 0x179410c83f900c9) (w 0xc042f949358bbe 0x24e62838064926f 0x24ee23384650035 0x24be0038197125d)) (q (w 0x1a8249ec6d90ee1 0x2506355893f8c1a 0xa1a4a1c5870ca9 0x1df24a2c6cf0e6e) (w 0x125c23a893d927a 0x1ea63de87a8928f 0x252606880cf1249 0x1a7a4a5c7df0f9d)))) (q (q (q (w 0x253e30c894d8d56 0x11cc1c5837306e1 0x194c17084e692a3 0x254e1fc868085c3) (w 0x2556342864d05c9 0x6a4abc5790bb5 0x90c04249598b16 0x25763f187ac92b7)) (q (w 0x256a4afc1f30bc9 0x8740f1495b885a 0x1b042bd800692c3 0xfdc4a946c38d86) (w 0x1ac4262866692a7 0x1c2c3db87248d63 0x258e35d86628e4b 0x19024a5c94b0e6d))) (q (q (w 0x113c23b49658c26 0x14ac1cb849492cf 0x1f2c3af452b88aa 0x1f9a4b4c6eb0ebf) (w 0x1a644b5c7810fa6 0x84144496d892a 0x2124b7c25f0046 0x1fe43f88329064e)) (q (w 0x1d2636c874892e3 0x1f2c38c497385a6 0x1c40d686eb0e33 0x1fbe3fb80010fde) (w 0x1f343fbc7e30fc1 0x25de3ef877292eb 0x25e63bc879d0e75 0x197a4bdc6d50ef1))))) (q (q (q (q (w 0x1f3c32f497d92ea 0x1dcc4c0c6cf12ff 0x1cf636b873c9307 0x1cda4c2c2f105a5) (w 0x261e14489819302 0x262636c87cd0cbd 0x1cd24c5c51d0d25 0x844b3498d925a)) (q (w 0x184c3504967804a 0x2646309863a931f 0x94010844d08ed 0x1b643f086929327) (w 0x125420b868e932b 0x197c4ba8692932f 0x265439a49998a46 0x26763ee87069337))) (q (q (w 0x267e03880ff0dd2 0x268634984190d21 0x198a4d1c1610679 0x1f4c3ab49a58cae) (w 0x1f6c38249a78fa2 0x1b4636887d08e0b 0x26a639f87e30ea5 0x1924d5c5fd0b49)) (q (w 0x1f7c3d049ad8bf2 0x26be3ef87368f43 0x212207c40f0d1d 0x1fdc3ca49b1847e) (w 0x10b432049b38d1e 0x26de2918692936b 0x204a4dcc1b70b59 0x17dc4d649bb9326)))) (q (q (q (w 0x26f62fb8642935b 0x1a3a4dfc49f0cc5 0x17ec32049c18c0a 0x270e36c87e10d1e) (w 0x27163b987df0f2d 0x177a4e3c2a70cc9 0x1b3437849c98ca2 0x103420746cd80e2)) (q (w 0x103e35c881a881b 0x8c010825d130d 0x1fbe3f781c88de3 0x1e024c3c7e30ef9) (w 0x25ac24a49cb8fa6 0xe4429189b7139b 0x27461898692939f 0x96c4058971053d))) (q (q (w 0x8c010828912de 0x274e29189d092e3 0x275636c87e1136d 0x26ea4ebc6b5104d) (w 0x195c331849f097e 0xa2439d86d50ef2 0x84160880704ba 0x195c33249bb8046)) (q (w 0x275c40189bb13b3 0xa9c4ec49bb904e 0x1b643be849493b3 0x27760ce82a093b7) (w 0x209c4dd89d713b1 0x275e3ff85c11377 0x277e2ba819d0b59 0x1f3a4f0c3130d21)))))) (q (q (q (q (q (w 0x88c1a749e392ee 0x279e18e89b693cb 0x16b24f4c19d0525 0x6742d949eb8c26) (w 0x2744359882a93db 0xa2439a86d90fc2 0x8415e880704ba 0x16d44dd49ef8046)) (q (w 0x6c412881d293e3 0xe7400d8065010a 0xf041df835f070a 0x15a406189f1103e) (w 0x3bc076812f02da 0x203c4eb804313de 0x12ac24788131036 0x7424f84a50952))) (q (q (w 0x26ec06587f90fe2 0x105c3f742519006 0x52418a833f0b7a 0x148c4db868f092a) (w 0x1ae4355881b1056 0x1c7c144828d0c8a 0x1b4c3be87e10e6e 0x1f3c3ea86d90d9e)) (q (w 0xaf43ff865f0f9a 0x201c0118021003e 0x26ec40182510de2 0x15a60658970867f) (w 0xcac41589b7081d 0x96c405829f060a 0x1f8439b828912de 0x1f343e786d90d9e)))) (q (q (q (w 0x32c01180210cbe 0x200c12886f1100e 0x200a128c33f1376 0x16fc4dd433f856e) (w 0xcfc128440f901e 0xac432f42519376 0x1c7e25486f0867f 0x111c2b9847f0781)) (q (w 0x1cde02180cb01d6 0x185c3f7c2550c81 0x1cdc0b68085088e 0x207c3fc87f1073a) (w 0xefa39bc9bb0b6a 0x10c39b880f888e 0x25c625289928e6f 0x25c440984c30e6d))) (q (q (w 0x1b543bc871f1036 0x201c12e82890e76 0x8c01082a7057a 0x1cf42b447379376) (w 0x20432f88070fb2 0x206c0b884a90e3e 0x15a64dd82b70ff2 0x162c0e982370b59)) (q (w 0xe6c042801b036a 0x1fe43f8801d073a 0x5b42da881f101e 0x3b406180ef1376) (w 0x10c12888030e6e 0x3b409785690196 0x944401873701de 0x197a128c0430196))))) (q (q (q (q (w 0x1b3c3e78569856e 0x12944b8871f8ee6 0x200c4dd82511026 0x25c424f871e84a3) (w 0x26ec12884bd1026 0x9464eb840f1006 0x15c2207c39d0b55 0x10fc320471f8986)) (q (w 0x142449c47378c32 0x16dc2dc88948ff3 0x23842e1889c9273 0x170c40849399272) (w 0x264e2e188e692e3 0xe224ebc6170c81 0x143c03244018802 0xf724f8c40513df))) (q (q (w 0x6e42d649f392a6 0x6dc0e949f58c2e 0x2424305890c93ef 0x26b24fcc5770af2) (w 0x1a1434189fb8a26 0x117c27349fd8cb6 0x1a56186869493ff 0x3ec1e583c51261)) (q (w 0x78426c84d701ee 0x1e4c3dc4a0183b6 0x1ee603886090dde 0x1252501c3bb10e9) (w 0x1afc35e4a058722 0xe2c1b983ba8d7b 0x16fc26188748d7f 0x28262df8874940f)))) (q (q (q (w 0x22242df84bd10e9 0x2542f386429417 0x145c2b74a0d812e 0x25c04a8642941f) (w 0x1b7636e80509423 0x19ce339867d1421 0x2592509c2e510e1 0x259604b80950d56)) (q (w 0x75c182830d1425 0x179c2fd85d70d22 0x25c04a86430c82 0x1a3a3d6c7e10f5a) (w 0x21fc2fd8a138a46 0x1eb433786b90c7a 0x193404b80950fc2 0x26244b2888d0af2))) (q (q (w 0x195c44482b7110a 0xbc4142466f90d2 0x262615b87ad84be 0x19bc50ac5b51105) (w 0x127c32b88890ce6 0x19ce178834a8cdf 0x16dc44484c710e9 0x97414a4a178b6a)) (q (w 0x8040ff83509433 0x24ce49980708403 0x1f743604a1b82d2 0x287600387170d83) (w 0x18f4320867705c9 0x96c13285fb10e2 0xcf418982930d22 0x1f3436c873f0fc2))))))) (q (q (q (q (q (q (w 0x25403a80730cbe 0xa9c436849f012e 0x7dc0ea8965111a 0x73c0ce81b1036e) (w 0x254048807500aa 0x19de50b8883031a 0x19dc44482c303a9 0x19de0c680950122)) (q (w 0x21a239fc6b50cc9 0x19de33b8865032a 0x1af250bc5c11111 0xa9c32f4a1f88ae) (w 0x24415f81d49443 0x99414a4a23812a 0x289e1618864944b 0x1d62514c6a90cc9))) (q (q (w 0x1fb41a586d78dae 0x17040ea88648eb3 0xa32515c0950122 0x1aac3404a2d9302) (w 0x28c63558682945f 0x13b2519c30d1315 0x140c3424a3587be 0x2442e18a02946f)) (q (w 0x6ec2d74a03812e 0x28ee0dd85b29473 0x11d251ec5fb0d1d 0x12fc5054a3f889a) (w 0x290617786889417 0x21940e981810335 0x1543fe85c11456 0x222407280950122)))) (q (q (q (w 0x166c35a8a0c9457 0x11dc3bb86d30f4a 0x131c43a844d06f6 0x2e450588771456) (w 0x19dc4428579093e 0x1e9628284e48da7 0x25404882bf13ed 0x283628c85549417)) (q (w 0x11ca515c44d08e5 0x13842344a4386f6 0x125a522c019002a 0x2bc0644a478efa) (w 0x291a057c0530ffa 0x2822523c6d90196 0x260c51f4a09877e 0x24405780ea9493))) (q (q (w 0x261c3e64a4b8126 0x21942e28888949b 0x2bc07882bd0582 0xee443a80930122) (w 0x37400d836906c6 0x29142af8a4b016a 0x14c3fe84e10a2a 0x244039883300ae)) (q (w 0x11344a340af812e 0x25c04883c0816b 0x17161bd887489c3 0x1dc4239837309c2) (w 0x129424b877d0db2 0x7da270c0cb089a 0x21c435082ed0c3a 0xc4c1838883111a))))) (q (q (q (q (w 0xa5c14a81a3060a 0xee2438c07500aa 0x128c1c588750712 0x1b543c18497093a) (w 0xb0c43288710e8a 0x2c405980f1054e 0x97400a80170156 0x15c3fe886d01ba)) (q (w 0x24c04880731066 0x32c43b844d012e 0xb0406480f08167 0x14c3fe80b301ae) (w 0x2ce43480930122 0x3c2064c5170ac2 0x2e436c87cd1442 0x129424b80b50efa))) (q (q (w 0x24c04880c91112 0x21dc226851709de 0x1aa405940b58196 0x2d42a584e11112) (w 0x145c277807700e6 0x65414440b390ee 0x9743bc86d50e76 0x2e44368865147e)) (q (w 0x24407582c10586 0x21dc25082a70126 0x2cc277887f10d2 0x3260ca828c816b) (w 0x3bc05a85611349 0x2d604880b30126 0x3ac15380b91491 0x13bc049809101de)))) (q (q (q (w 0x2d444484a50166 0x184c50a44e190ee 0xa9c07745618c82 0x171236ac0930122) (w 0x11cc1c583730772 0x1b3c3be8773092a 0x197c3e687cf0db2 0x2d444484a50daa)) (q (w 0x25c048855f0166 0x21dc226851709de 0x1ff42c489588167 0x1afc23940b59066) (w 0x1b3c3be8773092a 0x2443e687cf0db2 0xee6250844d012e 0x1aa42dc8a270cc9))) (q (q (w 0xe941c483ba8b8b 0x1dc41980570ffa 0xeea35fc0970122 0x24435f836b06ca) (w 0x24f4239436b812e 0x11341c8837b092a 0x1afc1b588748d7f 0x1dfc3ef87c086d7)) (q (w 0x145c277836a8dab 0x21dc059887f0942 0x38405b436b9106 0x25941b5477981ca) (w 0x220a1b5c0af0caa 0x61c1d085af0d7e 0x21dc03b88330032 0x276a438c8750ca2)))))) (q (q (q (q (q (w 0x16bc3b8893d8716 0x1afc1bd888308e6 0x21d443881bf089a 0x20cc26382c10586) (w 0x21dc43f84a100ea 0x13bc51488718ca2 0xee61dc865e928f 0x9c4434886d055a)) (q (w 0x21fc250851709de 0x138443b88890992 0x13bc1dc49598166 0x21a415684a10a2e) (w 0x254424a43b99112 0x1b64367877d0ee6 0x15a422687cd0f9e 0xee443682730036))) (q (q (w 0x13bc41987fd10d2 0x222432884a10a2e 0xdac4a384c912b2 0x21fc27080af0a2e) (w 0x2cc2a384e310ee 0x2842057c07300ee 0x2be05786710cf6 0x2bc2a585030a99)) (q (w 0x11d2057c07700e6 0x1f4c3d340b39306 0xee63e9874286d7 0x1902270c96900e1) (w 0x25c04a86718d6a 0x190433a863c8d9f 0x17ec36cc097012a 0x16d444447438d1e)))) (q (q (q (w 0x182c32188830d6a 0x17b404b80950db2 0x251e4b28a148f4f 0x13621a0c3410aad) (w 0x974142495181e6 0x25a60ca828492b3 0x1cc282850b0a8d 0x198a039c0af00ee)) (q (w 0x12a432f40af897e 0x1e6e3ce879a9307 0x16ee2dd89651105 0x2542b04a2990ea) (w 0x16dc4414561812e 0x12541d68554948b 0x1f4c3f187810f2a 0x14643a187e70fc2))) (q (q (w 0x21d4277849f08aa 0x16ec44643ad897a 0x12fc43a8889075a 0x15c43f8515097a) (w 0x28a21d6c87b00a6 0x21a22ddc3ad0986 0x17443234743856e 0xfa407e83cf059e)) (q (w 0x174651f84730232 0x1d8c2e8850b10ed 0x1c437487dd0e0e 0x105c0a4835b0146) (w 0x1a4c24a8497045e 0x1df426b84d90d1e 0x1dcc3c387c10fce 0x1f343ef87d30fc6))))) (q (q (q (q (w 0x1d0c32f87cf0fa2 0x21c27785bb111a 0x21ec22a849f105e 0x1bac0384087875a) (w 0xa544a482928b77 0x14b42b0888c8ba3 0x21ec1d68567010e 0x5400c8468810f)) (q (w 0x75c3a582d288d3 0x171444145618fbe 0x1ba632b869f0c26 0x22342968a3d0d9d) (w 0x1dc43f187e10dd2 0x21dc43a837b08e6 0x21c44484b70982 0x21ec03984ef08aa))) (q (q (w 0x21e1d68567093e 0x15c21d6c30d0d21 0x278c23945678d72 0x1bae2fd86908dd3) (w 0x1b62383c1b10b59 0x1d403b85ed0c4e 0x1d604b80950c86 0x196c3a1c6b50cc5)) (q (w 0x9e432a4763810e 0x1d8c50a88888ee7 0x12541c58a088efb 0x1a3c3f387d30f02) (w 0x1b644b285fb111a 0x1df404380970122 0x12a443d851908aa 0x1d8c444850b10fe)))) (q (q (q (w 0x1df6309869e8ec7 0x159c28a47818d56 0x14c02b80870ec6 0x21e03980970126) (w 0x145600b80b11469 0x1d1a2d3c5a70db1 0x16e443247478eb6 0xd2c4d482948ec7)) (q (w 0x1f8635489a48fa3 0x15c05a85870a29 0xe2c4e6407780ee 0x17ec226849f0d1e) (w 0x148c28288770db2 0x2d6043850310fe 0x2d4501891d10c9 0x1954232893b0712))) (q (q (w 0x1994446852310e2 0x141443f86b512ca 0x20cc02b84ef0a06 0x2d633780870ffa) (w 0x3a228ac7d30f45 0x198604980910cc2 0x19942d38a03144d 0x1b4c28283890cc2)) (q (w 0x2d432780770b12 0x1cc3fe80570cde 0x195c3a14057810e 0x2d6137865480ef) (w 0x1a7a02bc05700ed 0x1f4c3ba45a78c3a 0x15e3d380568cc3 0x220c2e286b500ea)))))))) (q (q (q (q (q (q (q (w 0xa9202bc65700ae 0x97c14240758656 0x1bb43db87008b8b 0x122a337c07101a6) (w 0x1252369c029005a 0x26b236ac6470daa 0xf7a36cc029026a 0x1f6c373477586c2)) (q (w 0x1e8e09584ea8dcf 0x1e9e2bb8579120d 0x139c274836d07bd 0x5c00c877286db) (w 0x1f6e42e80848ee7 0x20be12f825d1171 0x1992438c2110605 0x24ee32b891d8586))) (q (q (w 0x12b6256844f1485 0x233446588d1119e 0xa401684889293 0x278e357866292cb) (w 0x280e12a861b0c81 0x282630d832d0d41 0x191a4d8c03d1361 0x96c32a47c18f82)) (q (w 0x289e1838292942b 0x28d61578a2984ca 0x28aa1ffc3ff0891 0x18c1814a3d8942) (w 0x102c24a4a4380c2 0x27ba524c5210ab6 0x144403249ef8a1a 0x162c51c4a4b8a26)))) (q (q (q (w 0x293e29a86929473 0xcde19c807f066d 0x155c19cc5191159 0x192528c4ef0a0a) (w 0x139410c812b12a6 0x141434289ff14a7 0x6ec1524a5588be 0x99418e82d494af)) (q (w 0x296e0db829c94b3 0xbb4172812b1269 0x297e2da88ec94bb 0x1a3a530c45511d1) (w 0x17ec3534a638bfa 0x299e02183c094cb 0x19aa0c1c1830335 0x131c3364a69898e))) (q (q (w 0x29ae0f882e48cdb 0x29b6110821f0525 0x1a4e4c9c905c9 0x115424a46c18d82) (w 0x1b92538c52d14df 0x1a4a372c0510f26 0xc961928a738a52 0x8b6117822d0525)) (q (w 0x1c253ac20d03ed 0x7bc17246e78dce 0x29e60ad82e694ef 0x1eba53dc04303a5) (w 0x1f4c39c47af8fbe 0x29f602180f08e73 0x1eca53fc4c70cd1 0x10c1df47b38f7a))))) (q (q (q (q (w 0x2a0e2c385b29503 0x108e31d84230c85 0x2a1621784210c81 0x66a3bac3f50ee9) (w 0xb41c3419b8056 0xe260168388870f 0x3720b8c09302e1 0xf40df40dd8076)) (q (w 0x256e01f895a837f 0x9620fdc1fb12c1 0x25c2244259812a 0x11601c80448893) (w 0xe821d1c03f0745 0xfc1d243a1807e 0x10060168400874b 0x60a1ffc09707fd))) (q (q (w 0x8405f41838412 0x8260478438817f 0xdfa00fc01f0081 0xdc1cc4041804a) (w 0x6b601a81ac86ff 0x34a0d5c0350355 0x8406040d38066 0x5ae045816a8183)) (q (w 0x15a2127c08d049d 0xab437843998952 0x15a62c589f48873 0x29a2378c27114ad) (w 0xb0c33649618586 0x26ae2bf89aa93eb 0x249248cc9191205 0x163c4af4925806a)))) (q (q (q (w 0x1b16362800692bf 0x1a363c6c7000d 0x1b2c00346c98d92 0x1b2e3718050800f) (w 0x1c2028c6e100a1 0x1bbc03846e18dda 0x2a637980a880e3 0x492371c70f0249)) (q (w 0x1ca410241258e1a 0x106e3b3841a840b 0x191a376c7c50c8d 0x1f0c32346ef8f7e) (w 0x1c363e386468de7 0x812323c7c90c8d 0x1ef420d42058f7a 0x1c3e3ce87828837))) (q (q (w 0x1d3a394c79d0f15 0x1d6c054474f8eb6 0x1d6e3f187848153 0x1d2a377c7e30ddd) (w 0x1f7c3c3474b8fbe 0x4963ef81248ecf 0x1bca3c1c7df0f81 0x1f7439046f38fa6)) (q (w 0x1bde3e586f68e43 0x1b1237fc7cb0dfd 0x1edc39846c58f96 0x1db63db876c8e63) (w 0x1b2a363c7b70d8d 0x1edc37046cb8f6e 0x1bee3c986fa8dc3 0x1c2364c7930d91)))))) (q (q (q (q (q (w 0x1d4438140718f26 0x1e3a880068e07 0x6a01dc03b0035 0x1fc400d407d80fa) (w 0xbe017801a8ea3 0x6a01cc0390035 0xfc00d403d807a 0x1e603c801a807f)) (q (w 0x6a03dc07b0035 0x20cc00d47859062 0x1e2e427801a8f0f 0x6a3c9c8430035) (w 0x215c00d479d906e 0x1ef641d801a8f6f 0x6a3dfc8470035 0x218400d47c190b2))) (q (q (w 0x1f1642e801a8f87 0x6a3e3c8530035 0x212c00d47c9907e 0x3e00780848037) (w 0x212008c0110109 0x1fd404240138026 0x224018801e810b 0xc60138044803f)) (q (w 0x1d42022c02b0305 0x1fcc0174089803a 0xe60138038805f 0x1e1a0c1c7fb0f09) (w 0x1ff404247518ffa 0x1e1640c878a810b 0x1e723c3c80d0f25 0x20843db478b9002)))) (q (q (q (w 0x1e7640287bc8f27 0x1f023dbc8110f7d 0x20b43e147bd904a 0x1f0641487c48f7f) (w 0x1f223e1c81d0f8d 0x205400d47c59012 0x1afe25186be8037 0x8362ee820d0bc9)) (q (w 0x1f1e12f82b512d1 0x16ca3e4c2c11149 0x22d23e5c03f007a 0x1f0a3e9c8af0952) (w 0x81c2ef47dd8952 0x6241ee85e48fbf 0x2c13c47e38032 0x24401847f18012))) (q (q (w 0x1fd62c485aa8063 0x152a3fec15f01b9 0x151240cc07d00f2 0x1a4a2a2c5490102) (w 0x274445c4549863a 0x20ce0ad810e9063 0x20c441bc30d0d25 0x1e403e85469063)) (q (w 0x20fe2f985dc9077 0x210e0f985f30bbd 0x228a0dcc1b90b65 0xecc31e48478b82) (w 0x1704254889a8767 0x7cc52e484b8cbe 0x108421583be909f 0x215e132829290a7))))) (q (q (q (q (w 0x2166482851911f9 0x2164291852d11e9 0x1f1e17887c690b3 0x217644782ad1121) (w 0x217415982b91149 0x1f343fb88368567 0xadc447485d8cbe 0x217415dc2bb10c3)) (q (w 0x295e22a849690bb 0x224a52ec99d1241 0x266c3e34a698b82 0x235c45a8a87861a) (w 0xbdc4984a899142 0x2a3642389109517 0x2a3442c891310b9 0x21645468a8914d2))) (q (q (w 0x23fc30e890090bb 0x23ac28c88e89513 0x2a4619c88ae951f 0x2172549c5c1111d) (w 0xdf4239485d8d46 0x1b7454bc4fb152b 0x2f405d82f70d7a 0xa242e2857b0afa)) (q (w 0x97c4bb89af0f06 0x23f454388989533 0x271c54c4a9b90b2 0xdfc0038760953b) (w 0x2a8601b8411153f 0x1f1a551c9af0f8d 0x97c552c6470e7a 0x2a7a554c44f154f)))) (q (q (q (w 0x11cc51f837b0176 0x15f42bd8577006e 0x3ec1f38a8a953f 0x136426b85c501ee) (w 0x1dc43bd875b0e7a 0x2aa42bd857d153e 0x102c01b8195089e 0x15544dd82b5011e)) (q (w 0x2a8c3bf8797092a 0x2a523bdc44f09e2 0x1b14342805109de 0x2f405d82ef05ee) (w 0x271c12f82890b8a 0x26bc3c1857b0afa 0x206c428825f12ee 0x2412545c65710fa))) (q (q (w 0x19743bd8a95950e 0x1e0c3f24aa390b2 0x2a52555c5491553 0x21645518a958942) (w 0x2ab63f288369547 0x1e0c23985931539 0x195c2508aad12ee 0x218c3ff883509e2)) (q (w 0x113c551889b1146 0x164e12f88591536 0x225a54dc5c31541 0x21642c988f3150e) (w 0x15dc2be8aa08b27 0x9ac2dc8aa0953b 0x1b02551ca9d0f06 0x104c49087830afa))))))) (q (q (q (q (q (q (w 0x1a4c347831f059e 0x2a8c24a870f0fd6 0xdec1bb80f901f6 0x1d9c23984d909ae) (w 0x113c2508aad12ee 0x20e443388ad09e2 0x22ac44788af1006 0xb3e42c8593116e)) (q (w 0x8122c9c2c10cc9 0x45c07e42058bd6 0x822557c13d0146 0x252423983a706fa) (w 0x2abc26c87890cc2 0x1b34370876f0e16 0x1a3c205813d045e 0x125c2aa85570d26))) (q (q (w 0x1dfc3cb87e5092a 0x113c278886f1082 0x233446884a1119e 0x2ace36287089563) (w 0x50c3c180fd04c2 0x2ad624a8497153a 0x8bc55bca5d01f9 0x1a3c2ab813f0826)) (q (w 0x261c3f587950d26 0x2f405d8ab50e1e 0x136426b83a706ee 0x1d9c4a48473147e) (w 0x113c2508ab112ee 0x21bc45388cf09e2 0x233446c880b1082 0xb3e42c82cf11a2)))) (q (q (q (w 0x1d6c4ae8a010bad 0x217435182ce92bb 0x226c0ca8a8a859f 0x135c2088a9e90bb) (w 0x259c24a885d09e2 0x19844e586f30ece 0x97c22687e70fca 0x24143bd88a28823)) (q (w 0x104632e84110d26 0xdec1bb809b1545 0x28fc24a849709ae 0x19844e5876708e6) (w 0x1a4c27887e70fca 0x22dc44788af1006 0x22ba208c44d0822 0x1044250889b152a))) (q (q (w 0x226454388ac8823 0x2164208885d91fa 0x225c54388aa8823 0x104642c841111e6) (w 0xddc05e80bb1569 0x28fc26c84d7074e 0x1d9c4e58949147a 0x2ac422787e712ee)) (q (w 0x233c27884a10d26 0x23644058841114e 0x28f642c88d1119a 0x2a2e44d85c11205) (w 0x226454ac5c111f5 0x2ac612f8782953f 0xdec5518a9d111e 0x135c239809b06b6))))) (q (q (q (q (w 0x1d9c4b384f108ea 0x225c2e088f0953b 0x125424b8a9d1547 0x272c5458a9f08aa) (w 0x1a4c3f387e50cc2 0x28f42088913151a 0x15e4544441190b2 0x2a265528a3d8aee)) (q (w 0x226c457892b04be 0x131c3314a9d889a 0x11cc1bd8895153f 0x187444f4ab9889a) (w 0x2aee2bb8579113a 0x2aec386897b1571 0x97c3bd86571256 0x2ae6278844d0cba))) (q (q (w 0xdec55eca9f1151 0x18744594abf88e6 0x2b062bb85791162 0xf3c12481930409) (w 0x1b14490876500a2 0x9ac16582d10d82 0x3ec1ad83e70e1a 0x1d6c26c84d701ee)) (q (w 0x2afc3b8877712f6 0x15542ab840b027a 0x1dfc3cb8495092e 0x20e440184f1089a) (w 0x1bd405f419390ce 0x9b41bb80f70d7a 0x11d423984d904d6 0x64c4bb87670f06)))) (q (q (q (w 0x20e432b892b1582 0x13c455c888f1006 0x23e20c9c44d153a 0x15dc2bc88f70c3a) (w 0x92639a87c6840b 0x81649582051549 0x64c44c88ad04be 0x18744774193889a)) (q (w 0xb2e2bb857911da 0x115412f892b154a 0x64c44b88e91156 0x64c24f89a48327) (w 0x1e0c51e869e8327 0xae412f865f0f9e 0xb4644d8903115e 0x1dea1e7c5c11139))) (q (q (w 0x2aec34f47778b82 0x1f341cc477b8eee 0x1ddc450877b0dde 0x1f3a3bbc25f089a) (w 0x65415c865f1532 0x213443c889911f6 0x11343bb877b902e 0x223c2e088b48eef)) (q (w 0x11341688777134b 0x1e0c165869e8eef 0x97c15c865f0f9e 0x23a445588f108aa) (w 0x64c4898777112e 0x3c00887848327 0x24aa15cc87b0026 0xb2e12f889b1512)))))) (q (q (q (q (q (w 0xb2c28c82051131 0x816548825f089a 0xb2e227851905a1 0xb2c47a844d0ef5) (w 0x2a3c10289131522 0x187446a41938326 0x8162bb857911a6 0x2abc385876d0411)) (q (w 0x11cc26c83a706fa 0x1c343b887291292 0x113c46884f10dde 0xb2e20588cd119e) (w 0x155c1658593105d 0x1e5c24a84970aaa 0x128422784f10efe 0x233c4688519119a))) (q (q (w 0xb2e49582050cae 0x252441782c10cd9 0x13c416589770f06 0x234446688cf089e) (w 0xb2e49582050cae 0x1d9c26c8ab509ad 0xb2c2e088d685a3 0x10440c98893114e)) (q (w 0x22ba0c9c2cf060a 0xb2e482889b150e 0x23e047808b0ab5 0x1a3c20b84e106fd) (w 0x198a167c037063e 0x170c16788e70976 0x1f942bd85770cb2 0x12543cb808f0292)))) (q (q (q (w 0xb3e22a877f092e 0x171415384bf0ccd 0x196434282ef063f 0xc7a208c4ef032a) (w 0x1d9c20884d90592 0x115432c82cf135e 0x1bdc02842c9832a 0x11541648aa4859f)) (q (w 0x1bf406942c984be 0x26c15580f90d82 0xbbc14585c505aa 0x125c01b89bb0d0a) (w 0x1ce44e5874b092a 0x19744db87e70fca 0x65412f84550cb2 0x1a0218fc57d0af6))) (q (q (w 0xc7c48784118bda 0x13bc18fc5790cb2 0x138612f8455154a 0x135c4dd80fb1535) (w 0x272c3b3849509b2 0x15dc22a87e70fca 0x178a336c57d0af6 0x1d6c10584d70786)) (q (w 0x1f1c2f987350d06 0x1a4c416890f1496 0xc7c28980570cda 0x196432e85750af2) (w 0x97c22a8aa508aa 0xa1a02bc2c909c2 0x1bd433380c1054e 0x3dc07d86bd097e))))) (q (q (q (q (w 0x1f9439c874b05aa 0xc3417889b70fce 0x1964235857b0afa 0xb2641a87ff04be) (w 0xb2418fc7831559 0x115412f80571146 0xb2607d893080af 0x13640b481f907ce)) (q (w 0x294452584d70aaa 0x1d9c3cd841109de 0xc344db87e50fd6 0x15ec2be85791166) (w 0x21a4401880508aa 0xa7a1f3c8671072 0x99406588a50f92 0x272c379849704b6))) (q (q (w 0xf9c18689b70fce 0x115432c8057116e 0x12fc160866680af 0x1964163833707cf) (w 0x19644df82cb00ae 0x30436386f880af 0x216402b885c8597 0x2414543889a80af)) (q (w 0x27543e6433790b2 0xaec425830d09c3 0xe62336ca871142 0x244445187c71296) (w 0x269419b88590cda 0x1514163819300ae 0x64e21683a080af 0x17f43c187e50d1d)))) (q (q (q (w 0x1bdc38443378afe 0x27409d80ff0182 0xa1c16a834b022e 0x1bf636b87ec8cdb) (w 0x1e243b6ca0105a5 0x24f43e647778e9a 0x1f264ed87cc8ef7 0xa123bdc77b0cbd)) (q (w 0x10dc2aa41918322 0x1e0a425c4f3086f 0x24ca42ec58508b6 0x1b1243dc88110aa) (w 0x13ec21b493d88ba 0x114422986bc886f 0x252e4c687c69293 0x263649080a30d81))) (q (q (w 0x26fe27e84fb0dbd 0x8224eac74f0fd9 0xd843d149db8ed2 0x12ec201838700ca) (w 0x141436984870916 0x1e8e10c845f0cae 0x254c27580ad1065 0x29543d1813500ca)) (q (w 0x1a0410c845f0da6 0x1e8e32b85050d0a 0x86416380530605 0x195c28286850d02) (w 0x20ce213877480a7 0x14e16380530f45 0x139a51ec5f30d05 0x2946342868114a6))))))))) (q (q (q (q (q (q (q (q (w 0x267a529c523150d 0x294c44b499f8452 0x1e8c479405380a6 0x14e1638053111a) (w 0x97c18682f10cd9 0x1f943a587e70e72 0x15a336c7ed0dae 0x127c243405380a6)) (q (w 0x1b44143865f0172 0x145c41b47a38e72 0x117c369886514a2 0x1e8a529c65b0a0a) (w 0x228452987e70576 0x1a14177845f04be 0x17123d1c65b0a0a 0xbbc3f38739032a))) (q (q (w 0x294e32d85050d0a 0x20dc28b8a1714a9 0x1a0422f86d314a6 0xad43d1865b0a0a) (w 0x170444b46d38f46 0x294e2f485d68f47 0x1b4e54686d31545 0x2956009800f0079)) (q (w 0x14e02b80530da5 0x27407f821d14b9 0xb5416982870692 0x1ce412f830d05e2) (w 0x1b5c3f2874b0fce 0x2f414346d38fda 0xbe612f82f914bb 0x93a544c44d0de5)))) (q (q (q (w 0x27407f870b0e62 0xb54143806f0e63 0xc3417886d30692 0x1b5c3f2874b04be) (w 0x1f9c39c82f90fda 0x20d443184cb00df 0x1b4e3478657138e 0x227a547c30d05a5)) (q (w 0x1a0454781db0bda 0x1b4c0fc82f70ff2 0x2004432865704be 0xbde34787e50e96) (w 0x1b4e17881670695 0xc8434787ed0dae 0x113424b42f785ee 0x50c333849f0643))) (q (q (w 0xa9c12f82f105aa 0x195c4e382f6951f 0x1b4c0cb806e85ef 0x20d443184cb0b8a) (w 0x1f9c39c82f1061a 0x2632037c7ed0dae 0x125c0bf841706ba 0x127c22686f3092a)) (q (w 0x1bc1538a8f0cce 0x1d2c16a82d30452 0x1a4c3f387e51396 0x97c17b830d05e2) (w 0x20d43ff88630cae 0x163c0f685de82ff 0x5fe291817e85ef 0xd7622885850de5))))) (q (q (q (q (w 0x792333c7390f59 0x20da392c0ff0e4a 0x199e0ca86670fce 0x3a20bfc52302fe) (w 0x27640bf47ad948e 0xb4c05d899e82ff 0x1d2c17c828705aa 0x1f3c2948527135e)) (q (w 0x1bc32f86910d26 0x2284257830d05e2 0x97c2658863106a 0xd240e385c480df) (w 0x1fb436b830d05e2 0x197a4c6c7e70e72 0x10342aa49c7895e 0x1bc291866693b3))) (q (q (w 0xdd4239406f82fe 0x2ec059437588a2 0x26fc1ba86c508a6 0x1b9c2dd89210dba) (w 0xbbc07982d48ccf 0x1f3c4bb8666948f 0x2432333c4af0cbe 0xad40374a8f8af2)) (q (w 0x2a662df88949523 0x1bc54882bb1141 0x9cc3df406f82fe 0x13ec1ba417f84e2) (w 0x1c2438586c50d96 0xc1c2c988c89523 0x228c2e089110cae 0x2a7618388c89537)))) (q (q (q (w 0x3fa552c6570b25 0x67c08b824d1522 0x1b4c1a58349019e 0x1d5414a829305aa) (w 0x26bc496874912f6 0xbc412f87350e76 0x2a9446487c70942 0x222c42f882b0996)) (q (w 0x2a6c45185c11222 0x15c03788a3056a 0x6140fa405380a6 0x1b9c388816a80af) (w 0x8a420c806f822e 0x1a44349834b028e 0x1fdc3aa82d505a6 0x97c39a89af0e92))) (q (q (w 0x45e15a82f1061a 0x1f1a3a4c5fd1201 0x226c43e8851022e 0xc82029c053120a) (w 0x15f436141178a46 0x1b741ba86c08d87 0x195c2e18abc86eb 0x2a6e2bc88b29523)) (q (w 0x223c5498a911169 0xdd4490405380a6 0x149c4ec43758dce 0x14cc4e689c093b3) (w 0x2ab620b84949523 0x11d24cbc533132d 0x1cd2557c4530176 0x170442d497392e6)))))) (q (q (q (q (q (w 0x11640518496956b 0x2aee2e088869573 0x125a55ec5fd1211 0xf9a04dc09b08b2) (w 0xb3c06043e78cb2 0x10e621c8806859f 0x1e2a403c0110f81 0x267407f4abf8022)) (q (w 0x53429089209583 0x50c05180fe9587 0x4c008879c958b 0x20da563c869001e) (w 0x75c2ef4ac98a46 0x2b3617882d49597 0x2b3e3ec86d7069d 0x23a568c2bb0cbd))) (q (q (w 0x267a047c7d70f36 0xb5416980bb028e 0x197a4cfc25f050e 0xf0c2ee408f811e) (w 0x2b560ad84ea95a7 0x2a2a56bc0f709b1 0x1b441cc4ac99592 0xad43364ad98fce)) (q (w 0x2b6423584cb1142 0x1bec399466d9592 0x87412780c10df7 0xa1c0ff80f701f6) (w 0x262416a82d30692 0x97c15d830d05e2 0x1f943a587e70e72 0x170444c87ed0dae)))) (q (q (q (w 0x19b6564866d08d6 0x228256bc4f515ad 0x19b6291866d150e 0x170444b84af15a1) (w 0x2282543c7e70da2 0x2b243368a87131a 0x19b454388a1056a 0x1392336ca8b1592)) (q (w 0x10941ef498d95aa 0x2a2e2268494950f 0x19b602986b50cd9 0x2162564c4570929) (w 0x14142434ad188be 0x2b2256ac65b08be 0x19b45464ad9871a 0x26964d280530d6a))) (q (q (w 0x2b6e1b083f5070d 0x2692520c4ef1481 0x15ca029c0530d6a 0x15fc3c149a58866) (w 0x24c04b857095bb 0x2b862bc86ee95bf 0x24c04b80730ae5 0x10941d0407395be)) (q (w 0x195c4b14adf86ce 0x25ec3864ae3898a 0x3ec07b80c095cb 0x125c526865e95cf) (w 0x5dc0fe81e495d3 0x7f6252832083cb 0x1a120f2c1e505a5 0x113c26c4aeb8d72))))) (q (q (q (q (w 0xa4016848c95db 0x2bc630585ac95df 0xea4e0c52f1381 0xef2579c0110026) (w 0xe3424c4af58086 0x8ac14b4af788ae 0x5344904af9852a 0x25e423a4415882a)) (q (w 0x1b7c20a4979850e 0x9843c14415806e 0x63c4974afb8afa 0x15f413086f2925f) (w 0x4400787c295fb 0xfa40204aff90fe 0x2be418886e68083 0x82c17643e9852a))) (q (q (w 0x25143a04b0185ce 0x111c2b94945852a 0xd7e1af83a49607 0x292c03284030d01) (w 0x2c163a38646874b 0xc041d24b07852a 0xe5c49143a585fe 0x54c0744b09872a)) (q (w 0x1a8c121833502ba 0x5540b84b0b9256 0x2c2c3fe80e9161b 0xa401380090d62) (w 0x54c3514b0b8d52 0xb0c4b8878a961f 0x2c4607580e9098e 0x9c006800b0012)))) (q (q (q (w 0x109c2754b138052 0x3840738b12962b 0x24c2589c66301cf 0x2f458bc37d06ee) (w 0x2c6e11f85ac9633 0x2c4e35a864d1625 0x2c4e589864d0e7d 0x3c4076815102e1)) (q (w 0x16bc30b81be963b 0x57c0744b1f8b56 0x186c30c808502aa 0x2c32590c6a10d46) (w 0x16d43c945638ac6 0x2072592c6131647 0x141428587850a3a 0x3400580090916))) (q (q (w 0x194c326802d0052 0x59406587d0964f 0xa401380f101da 0x32c0b280e88fa3) (w 0x1b5c14a834b1653 0x197c3e687d9125a 0x9c18987d1093e 0x2c4c3e0825b0052)) (q (w 0x1f46006800b0012 0x51c4cf84cd06e9 0x2ec0bb81ff0452 0x1a4434989a10692) (w 0xa1417c82d305aa 0x1d2c3fb86d7050e 0x1f343ec8977135e 0x1fcc00e865f0f9e))))))) (q (q (q (q (q (q (w 0x1f0415b825b0ff6 0x3400580091626 0x20342528375861a 0xadc3e887c504de) (w 0x2c0048b130f82 0x12943e044cd801a 0x3400580091626 0x261c28b81fc8fa3)) (q (w 0x197c14d87cd0d46 0x3b40a880cb01ba 0x1f04014802701e2 0x3400580091626) (w 0xc142b186a282a3 0x20222b1c1650696 0x1a8c182829b052a 0x3a406581fd0a2e))) (q (q (w 0x24b44c386d70ac6 0x9c32f87cd0fb2 0x1f0412d80590052 0x3400580091626) (w 0x2c3c0b8415182a2 0xadc0a8429b961a 0x20b43e88b130f82 0x24006879d099a)) (q (w 0xccc3f841518016 0x14f44a744cd865e 0x282419887f08ac7 0x11343c147d1810a) (w 0x1fc62bc825b0f9e 0x1fc4587c4a50cbd 0xbbc34185ed104a 0x1e7432682b702a2)))) (q (q (q (w 0x2c0048b130f82 0x111c1e04151801a 0xa40138b208fe3 0xe643d687cc9643) (w 0x2074586878508aa 0x1a7c28b855f0a82 0x1e7402c80270c32 0x259424f8b130f82)) (q (w 0x2c0a8801b0916 0xa43298009001a 0x13343e8864d005a 0x2c9c34944cd9642) (w 0xc3432f87cd0fee 0x194c4b2849f056e 0x2458987c10c9a 0x27422afc00d0016))) (q (q (w 0x9bc3fb8809164e 0x157c32f87870f9a 0x194c4b2849f056e 0x2458987c10c9a) (w 0x20b42afc00d0016 0x1e740a8801b099a 0x546006800b0012 0x1f02266c5bf1021)) (q (w 0x2c0048b130cbe 0x17043c547ad801a 0x205425888108fa3 0x9c24f84890782) (w 0x194c326802d0052 0x2c0048b130f82 0x2c943e04965801a 0x3400580091626))))) (q (q (q (q (w 0x9bc4f088089643 0x1f343fb83ad0f0e 0x24590882d0bf6 0x2072590c00d0016) (w 0x16fc25787b7088e 0x127c4b28489102a 0xa459087ad8f5a 0x1f04329864d005a)) (q (w 0x3400580091626 0x1eb24b2c151054e 0x194c326802d0052 0x2c0048b130f82) (w 0x1eb60a882a7001a 0x2024590c3130525 0x20042d689b9033a 0x19442da85c11042))) (q (q (w 0x2458987c104b6 0x1f34496800d0016 0x54415389650f5a 0x17945708824964b) (w 0x1e141ee823b08aa 0x242b18539010a 0x1944006800b00ba 0x1a8434f816104b6)) (q (w 0x1764b28b25105a 0x1e1400d85050915 0x2c0048455089a 0x19340168029001a) (w 0x69c58448258ca6 0xe2c2d987930352 0x1743ee8825092a 0x1fcc00e80cf01a2)))) (q (q (q (w 0x2c4c3e086510ff6 0x145c006800b0012 0x67414a89870d3e 0xc1412d892d0526) (w 0x1a8414c8809054e 0x5444b28b25105a 0x1aac02ec7ad0f9a 0xa660f885de82a3)) (q (w 0x127c25784890035 0x194c326802d0052 0x2c0048b130f82 0x8b434847ad801a) (w 0xadc40243238646 0x2c0048b130f82 0x9bc3c34825801a 0x20124b2c7c5061a))) (q (q (w 0x157e0a8882d0abe 0x2b860cb82fb0509 0x1e7440682f106e9 0x1eb40a8882d04de) (w 0x2c00686b9103a 0x157c40a805d0012 0x2684116892086eb 0x7436083250d22)) (q (w 0x1fdc12d87fb0fe6 0x209432f87cd125a 0x1f0435c881d0f5a 0xdd440483131626) (w 0x174004800b001a 0x1bba192c151105a 0x1f3412d84510af6 0x20743d688250cbe)))))) (q (q (q (q (q (w 0x2c4c3e0805d0d72 0x2054006800b0012 0x18c42d6455f8abe 0x69c4008821039e) (w 0x1944013802b033e 0x24b412d8293033a 0x20743d6865f0f9a 0x209458987c10d72)) (q (w 0x341ba88090626 0x20b402e80090016 0x33c192480d82a2 0xc4c14a855f101a) (w 0x1f3449683751012 0x20743d688250cbe 0x1740a8882d0d72 0x2458987c104b6))) (q (q (w 0x21202ec00d0016 0x73c40041518c4a 0x48c0908a3e864b 0x47c08e8a3e8247) (w 0x28aa08fc1230696 0x28fa091c3eb07da 0x113c23a4375894a 0xfb618586d287d7)) (q (w 0x12122afc6ef0f99 0x1332369caef0c96 0xe3449147ad8986 0xc1407982e6901b) (w 0x209628e869309b2 0x1414577c45f0915 0x2c4e32d802d0052 0x7a592c09d01f9)))) (q (q (q (w 0x1804373401f8db6 0x105617d84148db7 0x1b02593c3770d89 0xa43694b2b95ee) (w 0x9c3f846d3805a 0x242df87b7005a 0x243e0800d0016 0x1e1a3f8c00d0016)) (q (w 0x5741838b2d85ce 0x32c06e8157052a 0x174006800b0012 0x2cbe404825d0552) (w 0x19ce15483070ce5 0x1252598c16501d5 0xd2a599c533071e 0xc924d3c65f134e))) (q (q (w 0x674013802b038a 0x5d459541c5848e 0x2cae3f9801d0522 0xa5252ec2fd14b9) (w 0x974154831101a2 0x1f043d687f0966b 0x1eb6006800b0012 0x3743fe815d0d45)) (q (w 0x2b8c3d647f181d6 0x2b8e121833c8f5b 0x1f0238cc7190355 0x188c0a84b378b6a) (w 0x2ce635586a282a3 0x2c1a59dc1f105d9 0xbec4df4b07860e 0x19cc1778b2c967b))))) (q (q (q (q (w 0x3400580090696 0x2cb640482a900ba 0xd2412381c30649 0x1f6436b80270056) (w 0x1f344968857033a 0x1f3c4d785c5060e 0xc9640482a905e2 0x2c2c16185c30f15)) (q (w 0x3400580090cae 0x131c40882c700b2 0x207419283991052 0x2cbc07543258f5a) (w 0x269c3e68165125a 0xaa401480270cbe 0xc0c1788809060e 0x2c2e02d8059058e))) (q (q (w 0x128458587e11051 0xc9619287ad103a 0x24354829b0fe1 0x1eb402c8029004e) (w 0x1f042548b0a8fc3 0x2c3d6881d0fc2 0xd223f0c009001a 0x1b5c42b81c5838a)) (q (w 0x197c3e687d9125a 0x1f8424f84bf0f82 0xc1c17883250036 0xaa4006800b0012) (w 0x1b5c0e243259012 0x1f3449682930fb2 0x1eb440e84a90cbe 0x716404825d0552)))) (q (q (q (w 0xe3449081a50d89 0x125436f8051071e 0x1e1422a85191096 0x240e282fb1626) (w 0x1fcc006800b003a 0x1f5c3cd89870ff6 0xa540678293166a 0x12a432f87cd125a)) (q (w 0x97415487ad103a 0x5a44d341a59012 0x2cb20e2c4a905fa 0x5c40a987e1829e) (w 0x7140d247f182ca 0x2c00487c10552 0x20243d6881d001a 0x14645898784834b))) (q (q (w 0x1f0425e84cc9617 0x1336006800b0012 0x28fa054c0bb0151 0x1fec00e8287167a) (w 0x8041424b138952 0x15444df82fb0403 0xdfa59ec7fb003a 0x2cf45158355124a)) (q (w 0x16ec080875f0152 0x14645618521133a 0x7414b83210932 0x261c4bb87fb0fe6) (w 0x24b459a87d90dae 0x26bc52e844d0f9a 0x2074254865f0f9e 0x2024154825d0f5a)))))))) (q (q (q (q (q (q (q (w 0x40653285a48153 0x4042c183590d81 0xbb2080c7f3003a 0x189430e810b03ee) (w 0x40441086a702a2 0x2b0c3c28b3d1456 0x2428b85190926 0x1fcc02d800d0016)) (q (w 0x26bc4bb805d0ff6 0x1b5c3ea87a90f9e 0xc14254865f0fb2 0x2140da85b08203) (w 0x1e042a1854102a2 0x10cc2aa84f10f0a 0x3400580090776 0xb640e802d004e))) (q (q (w 0x40424a838b1646 0x1e1c05480cf0522 0x1f5c3cd8987064a 0x197c40a844d0f9a) (w 0x2c00487c10952 0xaa412e881d001a 0x133426483a71012 0x7fc1a440858f5a)) (q (w 0x6aa0a8c2fb050a 0x12545848393143a 0x1fcc00e86670a42 0x197c3e689870ff6) (w 0xb20ffc44d0952 0xb622684950716 0x208401685170f01 0x5440ff81a7005b)))) (q (q (q (w 0x21414a8293019e 0x1b5c3eb879b130e 0x1f344968b350fb2 0x133440a8a5d0992) (w 0x12a432f87cf135e 0x3400580090f82 0xaa412e87ad103a 0xb2042c8011012)) (q (w 0x21418782930352 0x261c496825d1002 0x197c3eb879b0f9a 0x243e084a90552) (w 0x202440e800d0016 0x1eb426684c9102a 0x21617d8190805b 0x14845248b2903f9))) (q (q (w 0x11342548029004e 0xa5c08085548323 0xc0cf81230526 0x248433389bf0dbe) (w 0x1e1c3fd87f3003a 0x24006800b064a 0x2cd43eb879b12ee 0x21452e87cd125a)) (q (w 0x12a432f87cf135e 0xaa412e87ad103a 0x68414940859012 0xb140c88085061e) (w 0x133440a802d0382 0x1f344c3892d04ba 0xaa432f87d70f36 0x2c00487c10952))))) (q (q (q (q (w 0x20243d6881d001a 0xd3c0658b30805b 0x9c1878a6d15f2 0x202412e82a90052) (w 0x32c3f880ea810b 0x1640148027052a 0x20243d6825d0552 0xbbc10089be8247)) (q (w 0x29242ab82e71242 0x4040b28171029e 0x32c067829101d6 0x1640148027003a) (w 0x97402e87fb0fe6 0x1e6c4c387cf135e 0xc140428b350fae 0x1f6436b802d0246))) (q (q (w 0xaa432f87cd125a 0x20743e088090952 0x2c19287870f5a 0x4062268009001a) (w 0x2cac1bc84150509 0x2c4c59e80bb1456 0xc8424c80a91586 0x113452e8101052e)) (q (w 0x9743fd87f3003a 0x261c3e789af12ee 0x1b5c0168123010a 0x197c3e6892d0fb2) (w 0x1f0440484a90552 0x2c19287ad103a 0x1a8a042c009001a 0xc143fe8b2f0cf2)))) (q (q (q (w 0x24b43ec86d70246 0x12a4154865f0f9a 0x1eb440e87c11012 0x2c042801b0da6) (w 0x2a60168009001a 0x3ac0b28b0b0aad 0x6c36984ef0152 0x1f5c3cd802d010a)) (q (w 0x9c3e084a90cbe 0x1eb440e82a90052 0x24006800b1012 0x164354829a805b) (w 0x57435486a2810b 0xb400480dd0ffa 0x21401480271622 0x24006800b005a))) (q (q (w 0xe9c4b8402d8f5a 0xb0c0d284c8810b 0x1eb41d380851002 0x2024016882d0626) (w 0x131c0e782c4810b 0x2042054c0270056 0x8fc042c0a9010a 0xcf407580e9046a)) (q (w 0x9c004817101ba 0x1eb401680590052 0x3ac04280e88153 0x54c013802902ba) (w 0x1fdc4e940858152 0x1f0432f81018f9a 0x21412c82c30323 0x16c006800b0012)))))) (q (q (q (q (q (w 0xb4416881d0552 0x3a403f87ad1012 0xa40ae80eb093e 0x16e0548153004e) (w 0x1f04042c7d90cbd 0x6fc14982c30e8e 0x3a424f805b033a 0x1fc0ae815301d6)) (q (w 0x3400580090152 0x9741548029004e 0x2024016882d0626 0xee43f389d280b7) (w 0x2407381908153 0x2024154800d0016 0x1eb440e802d105a 0x1f840b840e7893e))) (q (q (w 0xa5406580e902ca 0x1f343ec892d0dae 0xaa402c8029004e 0x20b418987ad04ba) (w 0x54e02d8809005a 0x2ccc24a81751019 0x1d5c39c89cb050a 0x8b41738b2d05de)) (q (w 0x244f386970f0e 0x1fcc006800b003a 0x16c291805d0ff6 0x11342638811093e) (w 0xe6441484bf102a 0xa4c59a881d02a6 0x5c40a78165019e 0xc4c14a80cb01d2)))) (q (q (q (w 0x974154802d105a 0x39c01480271012 0x2cb202ec7ad00b2 0x53c02e87ed0dae) (w 0x32c074816502e2 0x1640148027052a 0x20b402d83130552 0x9743d680e7005a)) (q (w 0x5944f240599012 0x34436f80e91242 0x10dc0a886970196 0x1f9c08f83211666) (w 0x26bc387879b0eae 0x1d043a283b912ee 0x2054408844d00b2 0xe6441484bf098e))) (q (q (w 0x7424f80e702a6 0x1fec3f98029004e 0x2024189825d0552 0x2074016882d0a46) (w 0x2a4404401d8f5a 0x1eb440e802d105a 0x1eb44e9881c8053 0x166404802d105a)) (q (w 0x1643f686d70245 0x20b4189801d0052 0x764028809005a 0x283a014c0bf08f1) (w 0x114c3c1402d82ca 0x1f443e0405984d2 0x17610f834880b7 0x2a60bd81750509))))) (q (q (q (q (w 0x1a4a02ec22b00b9 0x1262068c13f0282 0x6dc0e840e7889a 0x16d441085c11002) (w 0x9e00e80270056 0x1772015c5170d45 0x125a091c3d90c1e 0x1f020a0c4550a32)) (q (w 0x14b43494027804e 0x5ee19586a082a7 0x125a0c8c6570e7d 0x64401341a18a5a) (w 0x9e0058009001a 0xd220c8c0cb13b9 0x17f434841a5848e 0x68622a81a083ff))) (q (q (w 0x1252100c0cb0549 0x8ae1c884550a32 0xa4617d81970519 0x1a8214dc6ab0d41) (w 0x187c14c43258c3a 0xaf402d42998b0e 0x2c00480270582 0xa22004c01d001a)) (q (w 0x1e1a005c18f04c2 0x97412f87c500ea 0x2401e803b04b6 0xdf41bb892e801b) (w 0x9e3568680803b 0x1a0202dc5230aa9 0xd6628580758d72 0x17ec2d943798c9a)))) (q (q (q (w 0x1fdc2bb868f0f26 0x11543e787cd0f06 0x14743ee82b70cbe 0x28c435a87bf0f82) (w 0x194401e803f13fa 0x1f0c3a8825b0c9a 0x1e74282878506f2 0x15fc37944158012)) (q (w 0x1e0418287930eee 0x20ec22a85191672 0x96c01781830112 0xde400487850f86) (w 0xbfc3c382ef09de 0x292c10585e30f7a 0x14141ee86510ea2 0x10de004807d0a22))) (q (q (w 0x1f943a587670ed9 0x14741868455136e 0x178c3de84370f7e 0xbbc17f820b0f0e) (w 0x194401781830112 0x13bc1bc87c304b6 0xf743c287511496 0x2403e85110a0a)) (q (w 0xc4c4b2402f882a 0x1b441cc879c8113 0x1e1428e86930fce 0x2263df80890f86) (w 0x139c170812b021d 0x1f04044854b0ca6 0x1a043448a2f0d6a 0x1e403e8379005e))))))) (q (q (q (q (q (w 0xf72017c0090c9a 0x12f4075408987ea 0xbc3a889fa81d7 0x12f424141838012) (w 0x14b434742e1870a 0xefc319802e86f3 0xfc01c81350d0a 0x120c2018387090e)) (q (w 0xbc329864d0306 0xbc3a889ad0012 0x100c1c3402f8012 0x1e4c2db87b68307) (w 0xf401f86510b5e 0x12ec59b44038012 0xbc2d787930806 0x24328803d007e))) (q (q (w 0x100e0048936805f 0x24d220ac0090be5 0x2403244378012 0x124e00487f880cb) (w 0x27c2266c0091359 0x244fe45a58012 0x187e00489ee8be7 0x1f2a319c0091495)) (q (w 0x2401f46678012 0xf6004803c807f 0xea03ec00900f9 0x2403c403b8012) (w 0x1a9e004883e80f3 0x1ea369c0091031 0x24427407b8012 0x1d4600488428e7f)))) (q (q (q (w 0x29423b6c00914a9 0x2451e479d8012 0x1eb60048af28f53 0xd42004c0090749) (w 0xd5456443a585de 0x5a427e855686ab 0x97415482928f87 0x1f0c4e28a3e8f97)) (q (w 0x27fa3e8c4a1017a 0x27b23eac45f162a 0xc7449382930bf6 0x34411189208fc3) (w 0x1f123f8c6911342 0x21b4008800f0026 0x1fe60da85ac8fe7 0x1fee22384b50ad5))) (q (q (w 0x1a1434083010999 0x51408d8ab69003 0x1a0a08dc4df09ae 0x143c30f84cd05fe) (w 0x9ac3c148059002 0x1c2c36286c301fa 0x8bc37085bb1242 0x104c0a2809d0232)) (q (w 0x1d9c26b8aed0d26 0x1b0e22d893c828b 0x1016202813700c9 0x1f12404c7290fd5) (w 0xdfa406c27504ee 0x148c3478495082e 0x20460f985e2882f 0xf0240ac2bf0cc9))))) (q (q (q (w 0x3721afc3bf06be 0x2ae07880ef0156 0x2440db82bd03a5 0x2aa40a940f1812a) (w 0x184c367481988aa 0x20761b281828d9f 0x13aa1b2c365070d 0x1dac1044387821a)) (q (w 0x20a64a3888c9043 0x21a416c6ad0d09 0x195c34040878a06 0x166c4e1879e9077) (w 0x25444286770af2 0xdec44685e7012e 0x21c2b785170bda 0x21d450880970126))) (w 0x1cc25b88770982 0x10f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,77380255425819272652742800),(5,1387139475112747028),(6,9408713264989821378611),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,954869784503271508),(14,1724175668055445663579429754945540),(15,26038829065),(19,1148552061237600476),(20,6896702635951683641015367725449234),(21,140754602672223),(22,9445746396615687266337),(23,959373385271623826),(24,13423149193),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(32,11953868503369007013954),(34,1400997),(40,14610163604140780027908),(41,139653010489403),(43,837765199746654375),(44,1878054926387961875),(45,12987079838376689074256),(46,1441184869865873447),(50,112161730035856),(55,237708063293524588113007083526),(56,14942214005766452543494),(57,140752589619345),(58,134156258123996),(59,2040024),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,237502632493112),(67,1153061159295525009),(68,981897982089142466),(71,4464548966684518973457),(77,1540282755512967187),(84,11363464596172608692259),(85,7969822202240259309704),(87,140754200461525),(89,36573400640615597048528916),(90,1099002567986733239),(95,1243022086335799314),(96,1243039678521843730),(100,11363464596172608708628),(104,210015244001311),(105,1252030385236402194),(110,100066162565266),(115,1540279456777158678),(117,7859218286896368222344),(120,127005875314833),(128,207266465456183),(139,12618144956902229581846),(141,3858156880637391879129872562009310750438457350),(143,102770500979814154577051677),(145,1062978719844098255),(146,126033911165968225795260436),(160,1540284404982284310),(162,312071340344536793053234263152011549192619384494931972),(168,96725429042773705840017453),(169,210015244476478),(181,1297089471455674396),(184,123156108132508),(189,1153061708312830135),(191,1144020970262388862),(193,130305551278274),(200,828762948695810071),(201,131405062922434),(205,11544076450),(208,1540300897656700950),(210,1441249191698858040),(213,10847144907794660253730),(214,10847144912193109418018),(220,8781690634857772081315),(223,819750800968704162),(226,4464548949090185420829),(242,6369414459848860486064506487029797),(253,1342104578082299938),(254,1540297599323119638),(255,1720444883825385534),(256,855784546461073431),(258,1148549309102055482),(260,1513254010252525640),(262,1071985919098699949),(277,12618036870511374041161),(278,11437481256048577101871),(292,226503355179049),(295,1369121227842879528),(296,188421),(300,97318457409704),(328,1387139475112828948),(332,1062978720179380399),(333,17114710206),(345,100066833408057),(348,981897980142665818),(349,11275280441),(356,123875410563966681466545386598760192196612),(357,207993875130472236912331505668),(359,207996897813956154959459385348),(360,2556458485534353883641903762937928295327088419515236663300),(368,9003002017000365596873),(379,1071986469458256035),(380,11363577187812761837597),(399,4685914399168258334770),(400,1540282755513491478),(401,115463853326510728799469615),(402,1153061708111863998),(411,4685954936513512489010),(412,119853277765684),(415,206716306915383),(416,106389051217826615440957501),(426,1540282755513360451),(428,134156258123989),(430,1896074272699867186),(431,8486475165788941131912),(434,124808261599429),(437,3449191),(438,70730351792736862132076698),(442,1531290399934160916),(444,210015244632155),(447,12027736546106405347394),(451,8117553796212875288723),(452,116561924366530),(460,206716306989109),(464,113263121064130),(465,126457260597442),(466,1441255788365873184),(470,210015244632123),(473,8781713147908308115632),(476,3449143),(487,126455112474726),(499,140754200207543),(500,7890624882220976496232911356428294),(501,12544200351321898524692),(502,11806353088777319522335),(511,1067476271016558792),(512,121510263562434),(513,1067482316988178576),(514,1067474620406661264),(518,210015244394575),(519,1071983720075485385),(520,140753864843484),(522,130307899752592),(523,63477574189989474574855169383470792770),(525,128452427041132916654030918),(529,140753327743152),(539,71939757254702510428618896),(540,819721658540924933),(548,1008921229322191048),(564,119860996235427),(585,121510733119632),(598,12544222869869992517705),(614,15906078864),(624,207266465456190),(650,3449189),(661,1540287703517167695),(674,139653010940122),(676,1720444882952609847),(687,207264519176242),(688,15385354707098933878834),(689,17114603727),(691,1013431976446263456),(692,15503581347),(713,140754200461495),(722,1067476821577400464),(723,1153061708111864030),(733,14610172612439680614406),(738,11363464597822077575204),(744,421967250374600801396880600083942023938052),(761,140751784083600),(783,123709890592912),(793,121510330466448),(803,237501088940082),(816,3449173),(819,8781690634857503539346),(822,9371954888128483254325),(823,193134968324319695793813585926),(824,136905171271856),(825,1441184320042999840),(842,1720444884026638395),(851,8781708649256549843088),(856,1148554810553540792),(862,14351864145614343290884),(863,463922444840378441),(864,14499438098204019703812),(865,14647124667723489001476),(866,14647012050793696116740),(867,14794586003383372529668),(868,14942159955973048942596),(869,14794631044877875544068),(870,15089787958356128956422),(871,140204444541073),(872,3449209),(873,9371954918369550155922),(874,3615985225196060065842),(875,3547457),(876,130304812687504),(877,963155738054457713162245505030),(878,14315015698961427202052),(879,14499483139698522718212),(880,14794640053176776130566),(881,126940605530679197676290068),(882,14942204997467551956996),(883,14351918195407746891782),(884,13909259411126936551492),(885,210022760964158),(886,233103042428978),(887,227055728476210),(888,1040435979809480854),(889,231453774987314),(891,3252501),(893,2498837),(894,3137857),(895,3252503),(897,3350807),(898,3186971),(899,1071983720075174051),(902,235302065684530),(903,3514711),(908,14647174186978827886626),(911,9445746397715199762592),(912,3219755),(914,17614096474918247351157474233877225490),(916,3514715),(920,1825538196356770724629394328084501),(923,1153061706232570032),(924,3449141),(926,3547445),(927,589330491430527478378198753424),(929,16712106200),(931,3547447),(932,8634085102639039438944),(933,3416379),(935,3547451),(936,71939757254701410447229072),(940,1724912746170351648),(941,3383643),(943,3252551),(945,11275477095),(947,3416411),(950,7600842276523591581840),(953,9003029036947855589558),(954,128656686538949),(955,38365611197765780921311502653806152128594427559940),(956,8006832785628465414291),(957,7342349128574266130488),(958,140754603008222),(960,17114652894),(961,229254751731762),(962,981891382267494490),(963,873800593164091450),(965,873790697559441448),(969,1035934577795940454),(973,3514721),(974,77380255466364315696251024),(976,3416421),(977,116559507824724),(978,999919528095400138),(979,15705358435),(980,9445831973253602836624),(982,7600842271575050961040),(983,3416427),(985,3481963),(987,900826588974825544),(988,274854729019061305799199555590),(990,1053948976305422442),(991,1144020968852832382),(992,1116999371088609400),(993,12986944728738332057629),(994,873798394140835894),(995,169328750534697),(996,1697908742471434310),(997,1396149973036736550),(1000,3579091739247865405469),(1001,136354474958900),(1002,990912328840634522),(1005,9150512897751291920504),(1006,8265015132419829735513),(1007,8781713157805590323373),(1008,63476924917703474713124767109061468210),(1009,589330491430653589614870552739),(1015,1153052360450629801),(1016,970660447901263577446470516742),(1017,927841590474686518),(1018,130857387475139),(1019,3383679),(1020,1071983720075223209),(1021,9445746397716005167305),(1022,122607761547410),(1024,1153055659790917776),(1026,1153055660126462096),(1027,614080526323379183558149144696),(1028,3137883),(1030,873801144262352950),(1031,1013428676904665224),(1032,8707921672961711890595),(1034,1153058410180567209),(1036,572011034853228594),(1038,130307363242181),(1040,1765455589385273416),(1042,63477654977974575030106340879084773458),(1044,9731817593),(1046,1148552060499361980),(1047,102266795630643),(1048,1720477324451766366),(1049,128657827389637),(1051,210015244501051),(1053,140754200395996),(1059,139649252049017),(1061,106389051217826065685258313),(1065,1004421478052601992),(1067,11437260581316170539046),(1068,139653010899039),(1070,1878059874593038386),(1072,92367097372712),(1080,103916332523676),(1085,4665206772184756009858194104090628),(1161,136354475966553),(1162,12214804537),(1163,123158725075033),(1164,13873068559296700874808),(1165,1040440377856123049),(1166,140754200461481),(1167,7969817691493806293128),(1168,14462598659850004201478),(1169,1582191371073917402547305542893572),(1172,129757137772732),(1173,140204444598494),(1174,3383607),(1176,1541626551262151142884897198227460),(1177,1582216129875072045039775274549252),(1180,15436677288),(1181,17181909161),(1183,140754603040958),(1184,17114685630),(1185,1099007517198532786),(1186,153522700824964436900500914196),(1188,14351949740946371952644),(1189,170978017976361),(1190,17114710238),(1191,17114579151),(1192,12765845008632473411666),(1193,140753864597707),(1194,9445723862123534573738),(1195,1630363545428901930),(1196,11363464596172743024676),(1197,1076469725167599760),(1198,37726237701609613682603340368872850858710633857028),(1199,1071985917487964323),(1200,140754200109225),(1201,136905574064344),(1203,1531273906991308805),(1204,11363464596172608782377),(1205,3137879),(1206,38387453479847441386225726),(1207,1387141124581662725),(1209,11400367093718708535338),(1210,3137913),(1211,3416405),(1212,1866199586675567109017255218135060),(1213,3514709),(1214,210564597612600),(1215,228706539470904),(1216,169882667384888),(1217,206716306989112),(1218,11584834533905645584426),(1219,3383639),(1220,1387175209643450404),(1221,1720444883154198590),(1222,990912328639266975),(1223,140754603008190),(1224,1153061708178972848),(1225,139651399532585),(1226,227057674731582),(1227,14094852773211552759887),(1228,4686017983609357975608),(1229,169883070087230),(1230,3219739),(1231,1925044882429983957060518835195988198909772343714011807750),(1232,210015244378174),(1233,1144036913717887150),(1234,9445746396616224669777),(1235,4464508416693807546400),(1236,2629943),(1237,13208440772759499882534),(1239,3416373),(1240,927846537807249552),(1241,194072326029406),(1242,1153035867709300912),(1243,210015244525630),(1244,1071983720075288745),(1245,983045),(1246,140751448678576),(1247,118780540864369113610452996),(1248,1720444883556851791),(1251,1693419986855043128),(1252,71939794188723605458084010),(1253,3449175),(1254,1724930340235657286),(1255,38387195238941208334639166),(1256,210015244501047),(1258,3137851),(1259,1153048512159940783),(1260,115465402853035462873514063),(1261,1747441190875791432),(1263,130857386663975),(1264,210015244632119),(1265,140204444647640),(1267,1720444883153936439),(1268,11437733460926311882802),(1269,140203236540582),(1273,9445831963908962345154),(1274,1153058410180714665),(1275,8523224525002375504008),(1276,136355481845859),(1279,999920078253891738),(1280,470968576149796767899684002923542193684484),(1281,1153061706299465897),(1282,12618036868861905223753),(1283,123709621936249),(1284,140754602647727),(1285,1121523313090568337),(1286,12986944727639021781072),(1289,210015244632161),(1290,134155586912307),(1291,16644186153),(1292,11437260579666835972118),(1293,16118471665021980031017212279567466500),(1295,14351940706808008589316),(1296,206720602153048),(1297,1121496923871936657),(1298,11437260581316170539030),(1299,11437247068867953836070),(1300,1396148323836420134),(1301,1531274456747122756),(1302,36573252940546272940818452),(1303,140204109037788),(1304,140204109037756),(1305,1720444883154198587),(1306,1396148323769196582),(1307,1153055660126724284),(1308,127006882062499),(1309,8781690634857772146851),(1311,1531274456747122708),(1312,134156257042493),(1313,13758865594),(1314,15436226633),(1315,11585406543835483824178),(1318,3088727),(1319,210015244238879),(1321,13355938164155175510058),(1323,1540282755714842646),(1324,11585127268431583174682),(1325,8523251547150365376681),(1326,11363577186163293044765),(1327,126458065264724),(1328,119860995194963),(1329,1720444883825385566),(1331,972891882211803305),(1332,102265856663610),(1333,8670825501939333480623),(1334,11437233557518980358191),(1335,1540282755714842694),(1336,1540300897656700998),(1337,1720444883153960991),(1338,1067481766225600674),(1339,8670825501939333480621),(1340,8228103644170304241823),(1341,905324691983769766),(1342,7969898764534040232084),(1343,136905573867704),(1344,972891882211819689),(1345,1071985919434211494),(1346,140752455327920),(1347,1053954476615459010),(1348,231453775011890),(1349,1540282755513491526),(1350,139654621102206),(1351,136355146301539),(1352,4685936913867860467782),(1353,11275280436),(1354,136354072313897),(1355,12544222867670566584397),(1356,109962438058024),(1357,15704285236),(1358,1144014369366466619),(1359,140754200461513),(1360,252562438029986288850331385860),(1361,136353670299732),(1362,17181909175),(1363,441397847418904617),(1364,210563054059570),(1365,38387010757986372278476850),(1366,12618072897658924187727),(1367,12544200349672429494291),(1368,1878054926186668085),(1369,10441154401987918348292),(1370,16643334151),(1372,1540282755513016339),(1373,16643334161),(1374,9150620958301275152491),(1375,510089935508051612032952303656),(1376,14499546182396724600850),(1378,1270064574820999191),(1379,113261375897652),(1381,1071986469458690091),(1382,11584834533905645584410),(1383,1697891148137627680),(1384,1144037464950333535),(1385,1071986469458690123),(1386,120411020501140),(1387,104575662488404121520398365),(1388,1540282755513393219),(1389,13624737989),(1390,1878059875398467634),(1391,13624737991),(1392,1387139475112869933),(1393,1144045709810909342),(1394,187473309876274),(1395,10183012602437211217941),(1396,4464535452586699325462),(1397,134155519885500),(1398,12765570287955625025562),(1399,9003002020299101733012),(1400,129208120262822),(1402,972888033719779497),(1403,1540279455971827734),(1405,229253677752355),(1406,231452701007907),(1407,8265069193209423577184),(1408,855786745484386458),(1409,9445746396616225005728),(1410,170980635459634),(1411,29621708112329671178600470),(1412,2089263990565602016948735816286212),(1414,123160268906652),(1415,206716306890808),(1419,1724175665335251888982071854546948),(1420,14124447072712326717601454937149063172),(1421,1071983720075354287),(1422,8265114223706931101832),(1423,8523413684433464918178),(1424,11437553313642615029798),(1426,10404224882845128286229),(1427,119989023854011543407607812),(1433,12618144951954024554569),(1436,17114579134),(1437,8670825501388973662362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2109203,get4 s2109203 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2109203 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21d404386cf1489 0x1ca043c0730982 0x1ae40438889140e 0xc54303869080e7) (w 0x261c3fb8996810f 0x12de20c8aac8127 0x220a303c18505d9 0x52424b40f181e2)) (q (w 0xa1a33bc6930293 0xb0c334479f84ba 0x67416181d28cd3 0xee404a80910f96) (w 0x21b418987e710d2 0x20fe43683130d22 0x260a421c9e110d9 0xac442187e70da2))) (q (q (w 0x1cc43f883f1112 0x260c43f483f90da 0x14744e8484380e6 0xac40808842909f) (w 0x1ce436807310fe 0x7540e981810335 0x7540c081d28203 0x2222048c0950122)) (q (w 0x20fc2fd80730ce2 0xc82039c097012a 0x1d0a04ac7e71396 0x195c2e18875098e) (w 0x219450b807310ca 0x128408b407380e6 0x288c048819a812f 0x220c2dc8865057e)))) (q (q (q (w 0x29fa02ac07300aa 0x170c43a82c10cae 0x1cc02a8a0b10ca 0x16d4078886480ab) (w 0x1cc02a88890b82 0x1ce12e829680ab 0xd2c1a88221049d 0x3c61838a248123)) (q (w 0x20a208bc1af0539 0x177a0c0c88900aa 0x12f4243422183e6 0xafe2548140852f) (w 0x220c3b1893b0301 0x60402a888d0d9e 0x15444681810d5e 0x6060c381be80ab))) (q (q (w 0x286a338c3130f95 0xaa44ac46cf82ce 0x1d8e4d785c48e87 0x26c23b6c0110ed9) (w 0x6dc484482980aa 0x57c152483f9142 0x4c00886669087 0x1e4a432c055001e)) (q (w 0x154008800f0026 0xef420f83c08f27 0x15e11c805690d3 0x2a0a020c3570081) (w 0x163c408486d8c3a 0x6e62c581b89023 0x2a823fcc6170ff1 0x207c43d487586b6))))) (q (q (q (q (w 0x1f8e32887e290ef 0x2c22336c68b0cd9 0x8c00e487b806e 0xb4622a82d0803b) (w 0x1db23f0c2650fc1 0x21fe120876d80aa 0xe22441c15d12b5 0x22161de83bf07f6)) (q (w 0xe5c1ca87470ba1 0x113425086d50c8e 0x15400787ac8ba3 0x22360ca88929113) (w 0x2292492c4a11419 0x1ee2493c8a704ca 0x1a3c26b822f0826 0x104e3fb875b0d26))) (q (q (w 0x20a2497c837114d 0x19242d685ab0856 0x1f9434c493582c2 0x24f618e89378f06) (w 0x27424a3c5fd1425 0x35403c49598fee 0x15c60b6857081ab 0x22c24b2c5bf1151)) (q (w 0x186434f49718b6a 0x135c0a38b249307 0xcc456344dd89ba 0xac445249978666) (w 0x56427349ad916a 0x17f445949b182c2 0x271621285aa9387 0x274e212836707b9)))) (q (q (q (w 0x17842c7823b03e9 0x4c3c341f58bba 0x277602a8011001e 0x16b24f0c16114f1) (w 0x15415085af1106 0x1540098abe9107 0x15420a85de93cb 0x1a8443f82a493db)) (q (w 0x15042a187da93df 0x4c40347db80aa 0x17b42f0480780aa 0x16ac1ce882893e3) (w 0x16c24fdc61313d6 0x3c0098011007e 0x16c24fec0550eda 0x282e30a8a07873a))) (q (q (w 0x157e226855f161d 0x1052201c0550805 0x15421b441580aa 0x19602a8064886f) (w 0x124a4adc05512b5 0x154266449380aa 0x169602a85a4899b 0x1b622f9c0550be5)) (q (w 0x15430f46d980aa 0x18ce02a86328c3f 0x3a009c0550025 0x154008400f80aa) (w 0x1a9e02a86a68023 0x1d4239fc0550e7d 0x1543ce475180aa 0x1ea602a87a88f3b)))))) (q (q (q (q (q (w 0x223d6c0550f59 0x154400400980aa 0x201602a88049003 0xf3a02ac0550809) (w 0x7ac17243cf8b6a 0x444032815905fe 0x99c0cf8b20880b 0x26843dc419f855e)) (q (w 0x36444447b98d22 0x201635c8804941b 0x18ca507c6ab1001 0xf144994a1185fe) (w 0x284e17f80649267 0x18943504a178602 0x16b40c985ae9437 0x287625d89e28327))) (q (q (w 0x20b6285865b1059 0x15a511c2ff14ed 0x83632785e5041a 0x2222512c1b70541) (w 0x28f650486a10c32 0x156236dc6030db5 0x13240764a459366 0x107c1d04a498062)) (q (w 0x162c2c4803a883f 0x18e410982589497 0x4c3df4a518c82 0x8d431f47bf801e) (w 0x299643f85ae94ab 0x281a53bc0d90545 0xe6c48d4a078c46 0xcc4199801294f3)))) (q (q (q (w 0xa6e30d829a94ff 0x7da541c5c11531 0x9bc17689e10416 0x9c40174a9982b6) (w 0x8fc0df4aa184e6 0xb2607b82c8837f 0x115428c84a90929 0x1c7e223871e955b)) (q (w 0x2e424f8981050d 0x13aa4c0c48b0906 0x1f5622f87d50eea 0x24823dfc0110f7d) (w 0x37218cc3190636 0x1a9a06ec1570162 0x244218dc06507ae 0x240a55bc9050952))) (q (q (w 0x162c32a4abf8a46 0x2b2629188fe9587 0x233255ecabd1219 0x15fc4764af3889a) (w 0x61c32a4af991de 0x129c48141878b66 0x43a2d9c91711ca 0xcc40084b098252)) (q (w 0x5642744b0b8666 0x8ec2ef4b1182c2 0x16e444b4b138486 0xcbc0084b1591da) (w 0x12c44774b23865a 0x119c03d44b191c6 0x2b45844b2588ca 0xadc15488c6815b))))) (q (q (q (q (w 0x2ca63f286929613 0x13924e1c9c31161 0x22344534b2b88be 0x1dd41b0807c911b) (w 0x2cbe0418334965b 0x2b324b7c96f1015 0x97c16a4acd84be 0x236a598c8d7116a)) (q (w 0xe1a46dc4ab094a 0x90c52a438788ce 0x2cd60ff88ec94ab 0x28ac2bf825f15c9) (w 0x243448488b5089a 0x23ca59bc8f111ae 0x222259ac8ef166a 0x148c480415d82ba))) (q (q (w 0x2cfe18688d4967b 0x2d0646584b311a1 0x3c3d6876d0549 0x2d0e0ad80ac8f5b) (w 0x2d164808b3f136d 0xea417c82f124d 0x2d1e152892781ae 0x22e24eac9d505a5)) (q (w 0x10a43ba4b498626 0x2d3615e829c9697 0x1e4a3d6c7ad0366 0x6e43334b4f8b6a) (w 0x994463466790ca 0x2d4650288d290cb 0x1efa074c2c501d1 0x22da5a9c9dd106e)))) (q (q (q (w 0x148c4684b55856e 0x2d6622688f296af 0x234a55fcabf1221 0x2a7446c4b5b861a) (w 0x2c6058803a953b 0xa8a5aec5fd16b5 0x2cfa5afc76d1112 0x232a5aec69316ba)) (q (w 0x2a8432a4b61861a 0x68e0d18a349543 0x2b251ac9771455 0x6f414e40ad8102) (w 0x224c2dc88d296c7 0x2d9e2e0889e96cb 0x7cc1764b69921a 0x2db618988c296d7))) (q (q (w 0xcda004c65b0011 0x17f444f4b6f889a 0x9d45b5489d913a 0x23164e888c496d7) (w 0x2dc6210842f0c7d 0x12c45b9c44d1409 0x231a258c8ef120e 0x12c44714b758626)) (q (w 0x24a41c18a128963 0x2d765ae868e9427 0x2dde34785fd1189 0x2a72074c03101d1) (w 0x2c4c5354b79861a 0x2036137880c94d7 0x4c00784ab0f6d 0x3c4034b7b8022))))))) (q (q (q (q (q (q (w 0x2b240ff8b3c900f 0x424cac7f7132a 0x260a564c329064e 0x2dd448849838a82) (w 0x20429d836c967b 0x2df61d688cc96eb 0x2dfe46985fd11a9 0xd2a5c0c6b90d0d)) (q (w 0x110c2034b8385fa 0x2e1e00789e4970b 0x2e26045808d069d 0x248410481670ab1) (w 0xca419388069717 0x163c13a873e971b 0x1dae3b58b8a8e7f 0x2004083864b09cd))) (q (q (w 0xa0e14184769717 0x120a08bc271022d 0x97c4574b8f8cb6 0xadc1a44b9191a2) (w 0x3cc5664b9385e2 0x2e5e50b8686972b 0x2bfa5c7c45f171d 0x113445e4aff8026)) (q (w 0x4ac3ea8aee9733 0x104434084cd0db2 0x1f56282865b0be6 0xb9a577c25f0ddd) (w 0x9d41754b9b8476 0xb6418580fe973b 0x28406042d985a6 0x2e7e36c86808143)))) (q (q (q (w 0x29725d0c2b71161 0x4f40b54ba38c8a 0x4c007801a974b 0x2792591c32f1646) (w 0x1a824f2c00f0b82 0x5c1ef4ba78662 0xcac51e89ee9753 0x260c40349ef84de)) (q (w 0x231a51ec3330662 0x183434f4bab8346 0x48e20a8122975b 0x10425d7c6ab1759) (w 0x27c458984e30c92 0x242211dc23b0bda 0x28f435044e39756 0x87409d87249757))) (q (q (w 0x192392c3490696 0x2045974bb18256 0x2ece21483de965f 0x25125dac74d05a9) (w 0x22d24a2c0cf0176 0x253c40342ab8556 0x23bc2fe88f2976f 0x238c2fe88e69773)) (q (w 0x270e4e188b69777 0x1c925dec5b71195 0x16e444d4725831e 0x23bc04b8900977f) (w 0x2b9657284729783 0x2f0e47385c31145 0x1f925e2c4c71271 0x11345e3c8371562))))) (q (q (q (q (w 0x2f2e26388e09793 0x2f3626282c30cd5 0x2f1250fc459143d 0x1aa433186650586) (w 0x2bbc39a46a98cae 0x108c2244bc5850e 0x2efc47f44498c86 0x2f3e4fa8052977f)) (q (w 0x133434182110891 0x2f4628385090926 0x2ecc041841d14a1 0x1994274836d0586) (w 0x13342fb84650256 0x1ad441d879d0d0a 0xc4c2e8479d8cae 0x210446c88b90a46))) (q (q (w 0x202c43788d3119a 0x19ac153882f179e 0x27d45df87a7098e 0x1ad4354879d17a2) (w 0x1ad432b85930cae 0x15bc220836c8cd7 0x290c26681310256 0x19ac2818a371076)) (q (w 0x2f421b6c6570d6a 0x1ad42088503153e 0xefa1b6c36d0cae 0x1e9c3c1466b884a) (w 0x221c42d801c8f3b 0xe542a884949017 0x1b7439686bd0122 0x1f1c0cb818f137e)))) (q (q (q (w 0x2ec52e85c5089a 0x13ec12f82f1050e 0x297405d880b166e 0x216c41382870b8a) (w 0x1cd43a982f1110e 0x11343c1877f15de 0x24342bf88b504be 0x28f459c44fb9212)) (q (w 0x2c2427d45518d56 0x13ee1b688b50aa2 0x2ce23a9c5b5120d 0x235a405c94f132e) (w 0x2ae455948418b6a 0x160c59887c3158a 0x1d2c3cd80970b02 0x1f943f589cb0de6))) (q (q (w 0xbc418688370fce 0x244455f844d04be 0x24244788903116a 0x1606489882710b6) (w 0x155a2c1c5b51215 0x1496292890782ce 0x265e045808d06a1 0x27d61858167134d)) (q (w 0x22202ac21900a9 0x196450e408986c2 0x287621583a086c3 0x2de251bc505171d) (w 0x163c3a84a3d858e 0x8ae253822a8ea3 0xa6a51dc58b1475 0x128c5b94ab3865a)))))) (q (q (q (q (q (w 0x71615b81c4966f 0x2e2a492c4f11249 0x13f43e84b738a12 0x2a6603f8a988fa3) (w 0x2a820c3c58b030d 0xe5c5484aa18cb6 0x44e2028112872f 0x1fc2202c4a7139d)) (q (w 0x12a420b47f1811a 0x267e20c899e882f 0x2a620a2c0210289 0x5408949cf82c2) (w 0x27d625489f48227 0x13ea0a2c44f0289 0x244c48188f1175e 0x132c1b688d70b02))) (q (q (w 0x2a4605e847489f7 0x2a6605e84fd08e9 0x2b324dec4431379 0x111c540430b8616) (w 0x130c2b54a818986 0x23945c5c44716f3 0x2e3e28186b90b6e 0x15b6261816d0ad9)) (q (w 0x13ec1b68b8f1211 0x5c00c827889f7 0x278e26389e284f3 0x14c49dc6b51275) (w 0x24ec5b246a98d52 0x63c16546a98d52 0xb2e1548743050e 0x1eda5b2c0110035)))) (q (q (q (w 0x1ede00780130022 0x2e3e357861b0d41 0x2d96007801316c9 0xffe32083ff0c75) (w 0x1bcc22b84590595 0x20543f388bd0e72 0x16e418688970d32 0x204c42488f31772)) (q (w 0x13045814bb384be 0x239c5dd8694977f 0x1e0c38787e5166e 0x2ecc5df844d0e1a) (w 0x454177825f0bda 0x20ec10c83030262 0x1adc32b85030d0a 0x13ec35485390a2e))) (q (q (w 0x2ef435b8bbe8d2b 0x1a1410c83030262 0x195c28186b71076 0x242a34ac6a90d2a) (w 0x1a5447688d31792 0x13ec35485390a2e 0x195c20887a68d2b 0x1aa434a85030d6e)) (q (w 0x8ee11d829a8d2b 0x231c58483070ba1 0x145c30d86ab1756 0x97c42d8887104e) (w 0x242426585810fb6 0x23c448188d709f6 0x1a5448485770d2a 0x15dc5e389108b03))))) (q (q (q (q (w 0x23c422689090a2e 0x13ec2c0853911ae 0x160645584fb8d2a 0x223a34ac331171d) (w 0x22942e882af1276 0x2e3c34a8305105e 0x219c41c88af158e 0x145c2a085431006)) (q (w 0x20bc37945d186da 0x113402987e7102a 0x174435a88b7125e 0x16041b685170cae) (w 0x22c427d88a709f6 0x13ec458857709f6 0xdb427d88b486db 0x13ee1328aaa86db))) (q (q (w 0x1a3c18285fb0e7d 0x133434145818d26 0x20042838509142e 0x19741b686570d6a) (w 0x1a561968b228ba3 0x1aa62a1832f0d45 0x166a0fbcb0103ed 0x99c59346b78082)) (q (w 0x1984379847304d2 0x25604a8a6284cf 0x9a601d803d0541 0x19e450b83d7070d) (w 0x20ee1548a18870f 0xaa615482af111d 0x1a4a157c46d050d 0x2052236cb7716da)))) (q (q (q (w 0x11b240ac6570d6a 0x8dc12c4a198fee 0xbaa555c6430c72 0x14c4ee4b239736) (w 0x9540d981d2964f 0xcee19d8b5e8367 0x2d7e566872505a5 0x2e1a5bbcbb911d9)) (q (w 0x1cd43a14b878b86 0x2eae11a86409737 0x2f325d9c2170335 0x2ee649c85d10d76) (w 0x175a554c25d1551 0x2eac19e4bbd8afe 0x13044b14bab95c6 0x23824b1c5d11772))) (q (q (w 0xb0c53d4bb99776 0x258e32b89628587 0x271253dc5b70f25 0x21fc2d549c58852) (w 0x2994333487f8b5e 0xf401f85ae8ccf 0x20a44ad85ac807b 0x119c01e487f90fe)) (q (w 0x7ac175403d88ca 0x29960c285ac92b7 0x2eee0f785f10bbd 0x2efe215842f0b55) (w 0x8de11b82330b59 0x420fbc1f705d9 0x9dc0fb42ed8ad2 0x20ea5e3c07f00f2)))))))) (q (q (q (q (q (q (q (w 0xe6c3fa4bc98772 0x6e23fac62500f6 0x6400883a10c4a 0x2f3630989fc8373) (w 0x17925e7c88314b5 0x2b6c2f08adb103a 0x4bc099848697a3 0x9d45614bd382e2)) (q (w 0x2f56309892a9587 0xd2a5ebc5890741 0x9d40174bd982d2 0x283e32d8a0e805f) (w 0x6d42d68bd70b61 0x1aac3ea46258c4a 0x16242c5807897af 0x2f7615e8a2497b7))) (q (q (w 0x23825efc2bb12fd 0x2392470c5b50b7e 0x191416a4be18b6e 0x17d417f868897c7) (w 0x1ea2fac5050cb6 0xdc25f2c5890b16 0x2c244d643718736 0x1942fa810e935b)) (q (w 0x17d6021835e821f 0x2f9e15e80430365 0x6d40e7c043039d 0x2bd625e8af497d3) (w 0x2e82503c1b7140d 0x2fb632f8beb8b6a 0x1f325f7c04301d5 0x27a42d84bf195de)))) (q (q (q (w 0x191c1c5874713d3 0xaa618382a90daa 0x29242758ba90ff9 0x49c09780610266) (w 0x150c2a080ab02e2 0xb140188bd70992 0xc4198829a8063 0x15040dc8b250c4a)) (q (w 0x1a6c31d40318a86 0x1140cd8245042e 0x9540da8be90c36 0x29a446b40ab8ad2) (w 0x1e0c5ef88c6824f 0x2da42bc844d0552 0x244c30d882f024e 0x9cc5a341279546))) (q (q (w 0x2ac09381bd0662 0x15a43fa80171566 0xc628b8bd70062 0x22c4469825f0f39) (w 0x11342da80ab8f9e 0xc4559836d14be 0x2e9c48a865f17ae 0xdb4489861b0d56)) (q (w 0xc60188bd71566 0x116450f81e105b1 0x275a093c7050c8a 0x198c2d883ff0762) (w 0x1abc11f8235126a 0x186c0188963171e 0x8ea018c54117ae 0xc601886210d56))))) (q (q (q (q (w 0x19ba097c5b511fd 0x15045e641b98066 0x1f6c5a780310a86 0x85e01885410a86) (w 0xc410b8bcd12c5 0xc65eb85410a86 0x1b7a10bc5790da9 0xc43c0423b85e6)) (q (w 0xc430d894c847f 0xaa61bd88e4848b 0x39e01b803301cd 0x1a52162c25d0abd) (w 0xb665eb8b39129e 0x6a412781270e55 0xbc40e281511726 0xc1c42b81a315de))) (q (q (w 0x24b436b82d9119a 0x1f343ec89af0e96 0x22ac32f825d0f9e 0x23b457c88bd0562) (w 0x132c409884911d6 0x1e4a093c03117ae 0x68e35586a9129e 0xc4122823f0b6a)) (q (w 0xac40558b0e838b 0xb6609385b5089a 0x15fc48a882f0abd 0x49c0e282d91186) (w 0x1d4c11f8bd71226 0x1aa45db4127847e 0x2f5c093836d0d56 0x49e11f82450062)))) (q (q (q (w 0x113440580ab0731 0x2f5c47688ff0346 0x2d92055c2450062 0x68e59c894f0666) (w 0x2ce20e2c32b1671 0xe6216ccaff0666 0x2ce419989dd17e2 0x11340e282d91016)) (q (w 0x2f5c01882450346 0x8fc4a780ab0afe 0x1ef2055c1270062 0xccc5858a7f001e) (w 0xc40558b39129e 0x49c2a88127048a 0x35c52540ab8062 0x49e15682c481af))) (q (q (w 0x2ae0188baf0155 0x2aa0d1c1b113d5 0xd9c1d041c58d5e 0x7143be8962847f) (w 0xc65eb80ab0062 0xc2055c61b174d 0x186c34f41c58d66 0x9160188539038a)) (q (w 0xab63c189df0525 0xb1601885390f01 0x2c44325895316e9 0x1a8c28189b102b2) (w 0x2d3a16cc0310a72 0x91401882c50ac6 0x1ef216cc1c505b2 0xbce009800f0022)))))) (q (q (q (q (q (w 0x2f821b6c5b51185 0xc429c816d0e3e 0x201c0e282c51212 0x1ba122c2d9048a) (w 0x260c122406f8276 0x10f45334245838a 0x17c43ef863a858b 0x14e45d6824485b3)) (q (w 0x258a0e2c1c50062 0x7145eb853917aa 0xaa447840318062 0x4fc09e8294838b) (w 0x4fe35c87fa827b 0x1f8c2ef83f90bc9 0x1252122c1890ca2 0x1c422b85210726))) (q (q (w 0x6ac38b871b0d82 0x17cc31489288357 0x8c411a82e48727 0x29340fe43b184b2) (w 0x151c018854a83fb 0x19bc002837e887b 0x1d842268321092a 0x57c21e44958d9a)) (q (w 0x1af417e86dc8993 0x1a0417f861e8a73 0x9dc01745418d06 0x264c49d88a2805f) (w 0x16fc4884543874e 0x256a2a1c5430a8f 0x2d24348454b84ea 0xbc1734551875a)))) (q (q (q (w 0x2f243f3402f942e 0x5c22b4c9d10626 0x275a0a7c131029e 0x11345304171846e) (w 0x188618988be8be3 0x2d22312c4451555 0x1542314ca9d147a 0x564571466f8bf6)) (q (w 0x17c234ac2eb05ca 0x23aa354cb590062 0x1b4c5954717889a 0x1fdc42746d3965a) (w 0x2f9403e89fc8e3f 0x22223bec58b17b6 0xbd411d479d9416 0x1ef60ef82d28477))) (q (q (w 0x1f6e43c80311115 0x17fe1e485ff0ba9 0x271a0a2c1450d1d 0x7f458747df8562) (w 0x161c3058bba83fb 0x12fc32c86688fc7 0x19a62da8806897f 0x115e22b85850f05)) (q (w 0x161632f82b7158d 0xe45bd880f0fb9 0x44009800f007e 0x129c3db47dd893e) (w 0x1aec3178aff077e 0x1f0433386490cc6 0xe43b685b10fba 0x44009800f007e))))) (q (q (q (q (w 0x1aee53d8667893e 0x1e4c2dc84bf0f15 0xfc01c88850cce 0x127c0088013001e) (w 0x1e4c33486bb0f6e 0x142c24344bf8cce 0x86401346678cb6 0xcea334c82d0a16)) (q (w 0x44007826904de 0x142c20846bb8026 0x13c428c86be8f17 0xf9c3db8aff0036) (w 0x278c35882b90f26 0x19340188bcd0d5e 0x3c16082690d76 0x203a00dc0130022))) (q (q (w 0x192448e42698982 0x3c01f876d0b5e 0x2e1c53d80110026 0x18dc1df43e78d6a) (w 0x1db426389610586 0x4c007803f0072 0xb0e1f387b70022 0xe41f388850f6d)) (q (w 0x44009800f007e 0x13061f387b7098e 0x13bc35a8801164d 0x213c3f5879b00b6) (w 0xb0c00d87f3097e 0x1efc1df84330cb2 0x12ec1348aff06c2 0xf9c3db8039007e)))) (q (q (q (w 0x4c008800f0982 0x121c094810e8037 0x16e22f800f13fe 0xe4444847f01d5) (w 0x43e0098011001e 0x2f4c087805b0da5 0xe1400d878508be 0x196425d8361077a)) (q (w 0x1edc134843d0982 0x3c01f803907ce 0xbca00dc0110026 0xfc3b6886d0af2) (w 0xe60088013001e 0xa9202dc4150d11 0x12fc510410f901a 0x2d3a094c01b100e))) (q (q (w 0x4a419d880d144a 0x4c008800f0f8a 0x6c403868b1112 0xa92134c33f0253) (w 0x1a4c40687c5060a 0x22243b68b5313a2 0x148c0098011001e 0x9a43e687f70d16)) (q (w 0x9a600d8807097e 0x6c40384bf0cbd 0x6c40381290562 0x1db437585b08253) (w 0x44009800f007e 0xb0e09487cd0fee 0xbbc0d2433b8626 0x1ae428186870c76))))))) (q (q (q (q (q (q (w 0x1f2c2d08690834b 0xc4c19d8793158e 0x4a43e6892d0fee 0x6940a982b88677) (w 0xbcc2f68ac7056e 0x201c161879303fe 0x1b5c3e687f70036 0x9a457f81290fb2)) (q (w 0xc340878786834b 0x692087c7c5060a 0x1db4007810f0dd6 0x1fdc44480130022) (w 0x43e19d81290f9a 0x1e0c01c85770f25 0x16143e78ac7001a 0x12fc0098011001e))) (q (q (w 0xae422a801b100e 0x3608787bf0062 0x2792007c78312fd 0x3600d8807001a) (w 0x16ba008c65b0cd1 0x2092009c19306d2 0x1a8a00dc7f70eb6 0xe659786a1085e)) (q (w 0x18fc1b7844107b9 0x2262087c5e1086e 0x143c3d441298f8e 0xccc00641a58d0a) (w 0xb0e12b864284d3 0x1a4a179c3791191 0x20f219dc68f045e 0xd6019803500e6)))) (q (q (q (w 0xcc41998a070019 0xa1409082ce80e7 0xb3e0c780030016 0xcce29689cd02a5) (w 0xcfe0a9896b0341 0xab21b0c4b90ccd 0x25f42a443bd8bf6 0x10de2c386a687cf)) (q (w 0x123225dc58715e1 0x32242c4850c96 0x12ea246c6170c2a 0x16fc47344bf836e) (w 0x244432084470983 0xfcc50b45498c16 0x177431c868700ae 0x161c2f6861f0bbe))) (q (q (w 0x15262a482570c16 0x16162f784450c71 0x182c2c385490b59 0xfcc21b45498d72) (w 0x182c03085ef0c7a 0xeec22a877a8b43 0xfd41f988fd10b2 0x177448880650636)) (q (w 0x278218dcab70bda 0x14241c384e704ee 0x4144e98057007a 0xfc2c3806100be) (w 0x2adc042403d86ce 0x23641328a270e8e 0xac42a480651776 0x67425f88c91222))))) (q (q (q (q (w 0x1fe44e2800d007a 0x177425d85ab0362 0x17b42c3860b0bbe 0x72c18d83a080c3) (w 0xf403080630b42 0x27140d88367001a 0xac43fc84bb0b56 0x24442f685df0bba)) (q (w 0x12fc464860b0b0e 0x27845b9403d8a92 0xfc4e98a1704ee 0x16ac0d8805706ce) (w 0x1074032800d0976 0x161c2ef85dd07e6 0x18ec12a82570c72 0xf62f6860b007a))) (q (q (w 0x1e403e807b0019 0x18622a8332807f 0x1e62338465007d 0xfa03dc1f31739) (w 0xcb4006407d818a 0x56419e4085865e 0x2892062c2eb05ca 0x4dc24341059236)) (q (w 0xc9c59d4159818e 0xcce0b0800c8637 0x17921c3caa913a1 0xfe41ee43f5884a) (w 0x178a1fcc5df0bca 0x239a232c5df0852 0x2c1442b44678a86 0x196c402454384ca)))) (q (q (q (w 0x183c308800c8a93 0x642c581928b43 0x17be15e8a768bcb 0x20542a3460f891a) (w 0x16242d7839b11ce 0x35c4414547836e 0x35e0db8a5b144a 0x151c0bf8611857a)) (q (w 0x10ac0af800c82ff 0xe8420f89b482bf 0x151e13b803e8743 0x10f230bc53f0019) (w 0x14f430b4659885e 0x19a60b0843c8c2f 0x22da357c80909b1 0xce619c85230062))) (q (q (w 0x2e02358c7290f69 0x14e414646bb8a16 0x15ca005c00b0522 0x24ec555428d8986) (w 0x14e635a806307fa 0x190c2b284c70891 0x198c29c80650422 0x195c3408683026e)) (q (w 0x25a444845398d6a 0x9040c04565914a 0x9e41d081930b56 0x11a458f41818ca2) (w 0x1de401f41938caa 0xe840c9864f0b16 0x19541b48b1e8327 0x64e0c980190b12)))))) (q (q (q (q (q (w 0x58c182896d1785 0x184c24688590a8a 0xe2c1cf83ff0bf6 0x2b0c13b8b1f007e) (w 0x64c32886530302 0x199454f80e10be2 0x124c2d28663093e 0x4cc09685f90c66)) (q (w 0x195c35a8539099a 0xee06d803a81c3 0x36e46c825f116d 0x1ad432b859301c1) (w 0x58e35a8aa481c3 0x24e435a8657153d 0x186c49540e181c2 0x1a7a0c0c00d087a))) (q (q (w 0x3820c9c6a102c2 0x1de43be40e19276 0x8dc32786510b12 0x195c332807704b2) (w 0x18b4266812d0d6a 0x1de29c85f901c2 0x4b612d83b1105d 0x2f2a11bc4c71129)) (q (w 0x2b941bd82370b72 0x1e9c2f88b15093e 0x58c277812d0cc6 0x15435a865700ee) (w 0x17e4249863301c2 0x15649d85390bda 0x1de14d86171671 0x38624687ef0019)))) (q (q (q (w 0x109c1ef85890ee5 0x4b62e884eb09ce 0x226a05bc0b7007d 0x184c49c4163936e) (w 0x90618688ce846f 0x2be35a8657015d 0x9de449825f111d 0x15440085930c51)) (q (w 0x9e634586570d6a 0x1e0c3f285c302c5 0x15e433688d482c7 0x4b42f8429b9536) (w 0x92444a412d8896 0x58c37788a91196 0xb04417829b025a 0x4ac40085f7098a))) (q (q (w 0x17b40578663099a 0x154342893b0a72 0x9e432b86b50cca 0x1dc0558268815f) (w 0x8dc0c9412d8ac6 0x2f0c35a80390302 0x200405784c50582 0x198c332893b00aa)) (q (w 0x198c26386b50cae 0x199a02ac6b50cae 0x2be2f9850b173e 0x43e1058211021d) (w 0x1c320b1c3070a85 0xf24499418184be 0x92627884ac846f 0x16b213cc51d14c5))))) (q (q (q (q (w 0x32106c95f041a 0xc4c45b429b865e 0xda624685b08583 0x1dd420e80430cd5) (w 0x5a42ad439f95b6 0xffe3a489048763 0x58443f441d91fe 0x6543778b9a88d3)) (q (w 0x144c3d4449384ba 0xd5c49844ad8d0a 0xd5e26c84d70232 0x2c3a262c2750a8d) (w 0x131e252844d0dd2 0x14e622684a50125 0x113425287c9161d 0xb0616088a48a8f))) (q (q (w 0x241a2c9c043123d 0x5408845d189e2 0x5e00b8110802b 0xfa04cc099007d) (w 0x118c01f411184e6 0x436086803e84e7 0xfa061c0c3007d 0x9c4088403f8212)) (q (w 0x44623082728213 0xc6a139ca790211 0x142c09f431b84de 0x10de3058436827f) (w 0x17fa230c03f178d 0x9744a244638afe 0x18b617c899e8bff 0x11ca1abc02106ad)))) (q (q (q (w 0x1ef21d4c3a90756 0x1b1436085bb0632 0x11a42d3431984ca 0x107a192c325165e) (w 0x280c2c485b1088e 0x64c30b84691052 0x1e04309898f0072 0x107e30b86a28757)) (q (w 0x169e13180bb0511 0x155a32ac5b511a5 0x293a32bc52901a2 0x88c3734663862e) (w 0x9cc15244198832 0x64c19a4665836e 0x10444a086491626 0xcd2333c60d0bda))) (q (q (w 0x177c03b819303d2 0x187c30685ed0c92 0x69203bc12d0cce 0x187c2868077021e) (w 0x4b430686670a1e 0x26aa03bc0310bda 0x272c1b5849b0322 0x19a2087ca630fce)) (q (w 0x18445344191884e 0x22e402a88d70c9a 0x18a41de855083d3 0x235c158828f11b2) (w 0x2ab4468436b80aa 0x233c2d586ad0716 0xdac0188205064a 0x1924093857911aa))))))))) (q (q (q (q (q (q (q (q (w 0x1f3c147882f114e 0x1f344c3892d0fee 0xac432d88cd161e 0x196c579805511ae) (w 0x11cc5578b18840b 0x8140f4432586ea 0x234c02a884083d3 0xc5c34941e983d2)) (q (w 0x25d40a942058a62 0x12ec16c805686d7 0x1e2a02bc60b0c92 0xfbc36743bd8d72) (w 0x18e21f7c5550aae 0x185c3524611887e 0x19ae29a86768ccf 0x16c2336c32906d1))) (q (q (w 0x185c34f4677836e 0x1acc35aca090d4b 0x1b3e3f283788d7f 0x18ea2ccc59908f1) (w 0x111c32146d38c36 0x3b606180ec8dd3 0x18fa375c31714e5 0xa6c3514749848e)) (q (w 0x107e50d841e8537 0x1a8e35089350d3d 0x185a0aec24302b9 0x185c14d476d8c36) (w 0x13cc21a85548537 0x194c24144358a36 0xf448547738c9a 0x1de632e88470b6a)))) (q (q (q (w 0x1dfa3bdc60b0bbd 0x135a3beca8b146a 0xc9c006478590ea 0x312193c2e50652) (w 0x1e1e17286951636 0x177c2f1842907b9 0x1e2e10585e087bb 0xf723c9c9a91451)) (q (w 0x12221eec0190b1e 0x283414f44898186 0x100c34247a996c6 0x284425644038d02) (w 0x9ac37744038806 0x147c2e844ad8afa 0x263421e84e48afb 0x1ed626282ea8ba3))) (q (q (w 0x21ca3dbc5b510ed 0x2efc23447bd8b7e 0x216c413892288d3 0x1f0622a88fa8f7f) (w 0x12123e2c5a10bbd 0x24423e4c0190306 0x2a323bcc0550ef2 0xc1c1a347cb80aa)) (q (w 0x187a3eec08d0116 0x8c412c47ef8416 0x17b42ef863b05b2 0x2aea118c5870c16) (w 0xe04241425980aa 0x4241c0877285b3 0x1fce15b88668ee7 0x1f6e28c85230fb5))))) (q (q (q (q (w 0x23e3ed87f3011d 0x66c2c58273179d 0x6dc4fb81d1041e 0x10c15e85b51102) (w 0x96443184ab10e6 0x218c0db87b68337 0x1ac023804b04b2 0x11e03380690092)) (q (w 0x11c12c8b4d10c5 0xbc4182886f04de 0x1f6436b8997069e 0x22c433819b0cbe) (w 0x197a023c7f3011a 0x1fcc046808b159e 0x282430c829a8093 0x1a92025c6b30d7e))) (q (q (w 0x111c35986131406 0x1a60b6857280cf 0xc4c2d28049093e 0x21ac32086390426) (w 0x19c4458447008e 0x96443185b51102 0x2e2437e86908093 0x11c43587f30626)) (q (w 0x222c02485fb00d7 0x218c2da888100ce 0x73a024c6b904b2 0x3412a863d1766) (w 0x111c02482ed091a 0x218c2da88811416 0x1ac445404984b2 0x21f4254808e80cf)))) (q (q (q (w 0x1263de804900d7 0xd3a009c64f0025 0x1fcc046808b0626 0x1222045c04710d6) (w 0x1f72046c6490b16 0x19a047c86f0f26 0x16d444085fb0c26 0xbbc50b808e80cf)) (q (w 0x674023886b0fe6 0x1d5c045408f8092 0xeac514888b0772 0x11c43587f310de) (w 0x16d44408049033a 0x22e35c825910c6 0x192432686a30f0d 0x29d4047808b100a))) (q (q (w 0x19c31c85ed0bee 0x6c40da80470d72 0x96443185b51102 0x16fc43984470092) (w 0x154443404780d6 0xc9c0624047808e 0x22ba024c07f0102 0x91c32040678672)) (q (w 0x275c11a898e80d7 0x1542da885a8117 0x66e2df8844811f 0x20d40dac0551569) (w 0x216c25280e68427 0xadc41c40e780aa 0x216c587805510b6 0x39a11ac84900aa)))))) (q (q (q (q (q (w 0x8d442487cd130e 0x215401d848c81cf 0xaf4082403b811e 0x28e42d885890076) (w 0x23c42a81b70b5e 0x21541398bdc8077 0x162c4414105811e 0x41415e87a9124e)) (q (w 0x9cc01d839d0736 0x66c0478855036e 0xee109805510b6 0x120c0ac80090605) (w 0x44285882d0cb6 0x217a004c4b90d5a 0x1c3c24e852d13d6 0x213441c80350e8a))) (q (q (w 0x112c088845f0362 0x215401980370c9e 0x20f415880e7011e 0x4602a885b0076) (w 0x2142019c4550f05 0xc44268aad0012 0x1d1438780e7006e 0xec41e82b1006a)) (q (w 0x46008805510b6 0x214442686b90fa9 0x1f9c073839902a6 0xd43a387d90772) (w 0xc4c02a885b0562 0x4442f803b107a 0x460da88351072 0x113c27884af0165)))) (q (q (q (w 0xde2178638806b 0xee46b85471199 0x2802047c86511ad 0xb42059c011008e) (w 0x11c36e40e78022 0x56602386de820b 0x1b92028c04700a1 0x11c365419b808e)) (q (w 0x440238070836b 0x4402386e080e3 0x4402386cc8427 0x11c00886e6846b) (w 0x4402385ba84b3 0x4402389208537 0xbb600886bc85a3 0x1dda19cc0110d89))) (q (q (w 0x1b021a7c0470022 0x44363449d8022 0x1e00880068b4b 0x18b22ddc0110d91) (w 0x26fa316c0470022 0x444a4463d808e 0x1a96023887a8d47 0xfa6023801107d1)) (q (w 0x7600880470039 0x1b0a35ec0110fe1 0x11c4ae46bf8022 0x11c08d46c18022) (w 0x11c209411b8022 0x11c36d44138022 0x11c16446c38022 0x443dc42c98022))))) (q (q (q (q (w 0x11c3b546c5808e 0x4413346c78022 0xb2e00882ca84cf 0x6e2364c011143d) (w 0x11c03741b9808e 0x11c0d5406f8022 0x11c58b41ab8022 0x11c24a46cb8022)) (q (w 0x11c0a244958022 0x4400541458022 0x11c167400b808e 0x8ee023823a859f) (w 0xd5e008804706ad 0x106602380110831 0x8de0238011046d 0xc6600880470631))) (q (q (w 0xc9602380110649 0x46008804707dd 0x412023c0470f7d 0xbb408243ef84b2) (w 0x1b6e17e8bd88d9b 0x237236ec5a50e15 0x231a36fc8f7140a 0xaae15988a10556)) (q (w 0x136c35f84f500a1 0xc447d42b389be 0x1b864818abf0a32 0x7da372c08f0ddd) (w 0x17f441146e78652 0x322fec82b103e 0x22da373c26f0dce 0x28cc4494745925e)))) (q (q (q (w 0xcc413447479146 0xcc60d885e484d3 0x1c60388733049d 0x4a2f2c3310221) (w 0x23ea009c1110376 0x240c28b851d0f4a 0x17dc1c28b848ed7 0x16241b847778a22)) (q (w 0xc26184823686e3 0x10120fac78b03e9 0x1d7c14d478b860a 0x77c0ed82368f27) (w 0x1e962fb8686846f 0x1ea6041807f0879 0x17723dbc5b511ed 0x2a520c8c6a10322))) (q (q (w 0x29423dcc89900aa 0x3ba3dec6130116 0x214c264843d02aa 0xe1421d83c08f7f) (w 0x74410781d28877 0x6bc49380ec83a3 0x194434838103a2 0x3b602182bd0876)) (q (w 0x7461ce843f077d 0x29f20e9c6ab1321 0xf02099c0c70266 0x245c24f806507fa) (w 0xe7612b81d4841f 0x664244839b025d 0x1204107839d15ea 0x12a458e847b08fe))))))) (q (q (q (q (q (q (w 0x197448981330086 0x244a0ccc49f122e 0x2bd2107c65d0c66 0x182c353808913a6) (w 0x23fc480804303a2 0x18c2ba85770af2 0x21641c3408980be 0x17e40e981d1956e)) (q (w 0x2242da88ff04ae 0x115448b87d3093e 0x2304107850511ea 0x19744898199057a) (w 0x17e434440898952 0x18c3798b91142e 0x285c41b88d08333 0x28bc4948ab710b2))) (q (q (w 0x196c03184a90bf2 0x6643f3865d1226 0x1154489865b0af2 0x66632e84a911ea) (w 0x260424383810185 0x285c1ee8b910222 0x16c20a82ef0416 0x74e32d805f00c6)) (q (w 0x2240e981991201 0xadc24f89171226 0x66632e87d30952 0xd7a0e9c30d1031) (w 0x1a04091877b0c5e 0x10542c781ed05ee 0x139202fc65b00be 0x17c1cf85d110a6)))) (q (q (q (w 0x28dc56a83810186 0x224021819908be 0x127c48b865d1226 0x214c1cf84e480bf) (w 0x2bd2091c04310d2 0x17441ef877506ce 0x226a091c45f0246 0xf0202fc4a900be)) (q (w 0x121406380650886 0xfcc40883028333 0x444032805b082a 0x121424183c1018e) (w 0x12ea02dc65b0086 0x121c08881ed8362 0x16c1c28065018e 0x127c48b889b0112))) (q (q (w 0x244c32d805f0952 0x16e254812f0cba 0x224021805f0331 0x245c32e89131136) (w 0x4ba0ccc4a9093e 0x83e15e877301ae 0xbde324864f090d 0x15e410781d11181)) (q (w 0x1f4c09188f508aa 0x16c0cc83851202 0x1974489889b0112 0x16e254849f122e) (w 0x121c08881a3025d 0xe1403280c705ee 0x22402f89170332 0x197448984a91136))))) (q (q (q (q (w 0x244c32d805b093e 0x1a0202dc5c10cba 0x44c2a5405f8cb6 0x14443198505142e) (w 0x44e28984cc8113 0x48e05d80bd0d99 0x7da0ccc72105a1 0x276a03fc07f065e)) (q (w 0x4120d1c40d04b2 0x28c0dc41d18d86 0x81419d81a109b2 0x1dc43fb89870eb6) (w 0xb42051c44f1456 0x13620fbc2050676 0x198427c84750232 0x83e3f287670fce))) (q (q (w 0xbde1be84f71455 0x28ac23a83770289 0x1dfc4e589770fce 0xf140ed86cc828b) (w 0x213c45d439d8796 0x3fc4ce82d0873f 0x27408c80fc81ff 0x25ec2c8847887bb)) (q (w 0xa2439a873b0dde 0x5b406c80ee87e7 0x18e031862481df 0x1d9211fc9c5047d) (w 0x98c07e43fd8672 0x1a1c12383a4881b 0x5940b784cd0c7e 0x111c35c84c30ae6)))) (q (q (q (w 0x1f343fb8656874b 0x135a20ac7d70f36 0x3221dc3c509ee 0xf3a076c0ed17ce) (w 0x15448444438382 0x23ea221c44308f7 0xd2a23fc0550b7e 0x1f344968311027a)) (q (w 0xa4a09ec7d90dae 0x2b720d4c1a9061e 0x9a2240c8f1089e 0x184c4c786770856) (w 0x64434f44898f02 0x12ee2f6860d0323 0x13de4e786070549 0x19242f082dd0d05))) (q (q (w 0x17b44a784bb084e 0xcbc196800d0c32 0xcb65088a0e85bb 0xd3a197c0310f81) (w 0x23ec41386f30dc2 0x22d446b825f0062 0x1e0419789090afe 0x2cbc369800d02c2)) (q (w 0x2434182811309de 0x109e5b8894e865f 0xdbc4f944bb84d2 0xcbc30681f513da) (w 0x196c01884bb165e 0x44c289832d05de 0x7d6319820b0422 0x58a197c94b09c5)))))) (q (q (q (q (q (w 0x22840e7819d08aa 0xc447d88b5065e 0x263c22489ad118e 0x2b5c18484d682c7) (w 0x6043798729069e 0x115445a825f104e 0x58c055800d0272 0x24fc486857f084e)) (q (w 0x7d44c7802b1212 0x18cc0fc8211042a 0xbbc48184ef0226 0x235c01888fb1486) (w 0x1bcc1a7402b865a 0x58e2df88ba8157 0x20bc0fac32d0be5 0x1f403243098d56))) (q (q (w 0x4442418487070a 0x1542da88fa80fb 0x13da1b7c8f7069f 0x186432c84c902b6) (w 0x1eda1c2c32b04de 0x112602a88fb0c26 0xb4c20481df0371 0x1124350830504d2)) (q (w 0x1aac254809b0936 0xfb43e689870e96 0xbc414387d90dae 0x15447d82b704be) (w 0x112614787cf135e 0x126e59c894f04d1 0x1f6436b806b0691 0x233c15b82f10732)))) (q (q (q (w 0x23ec355812d11ea 0x108434e830500aa 0x1ae456849b04d2 0x237405c8bef0251) (w 0x23a44d78391050e 0xe642af87cf0892 0x22b412f82b705e2 0x23e426481550afe)) (q (w 0x23dc30686190cb2 0x23d4035898f0d42 0x15447d849b025a 0x1b7a035c8cf0d56) (w 0x73c395859d0d92 0x91c44c824f0356 0x6740ba81c300ba 0x5441a4818d0136))) (q (q (w 0x1b5c4c482871452 0x1f644d7892d130e 0xe644fa87cf0f9a 0x994158881700b6) (w 0x153c17888bf060e 0x23f204dc05511f6 0x1f343fb883700d6 0x15447d809b0732)) (q (w 0x169438a409b919e 0x5d4067811d174a 0x115c51480f10ce6 0x1dc03588f9117e) (w 0x20dc47a88fd0d72 0x24b43fb88170136 0x26243ec86d70f9a 0x97c17889af050e))))) (q (q (q (q (w 0x1f3c02a88fb056e 0x12445774129919e 0x23dc47c80f10afe 0x126c3c08077117e) (w 0x24b402a88fb056e 0x233c35c85170f9a 0x1af404e8ac081e3 0xd241a58acd023a)) (q (w 0x1d2c47e82410a6a 0x1f6436b87cd0fee 0xbc43e789af050e 0x23ec15b88cf04be) (w 0x1c41a4417580aa 0x6a42de852102a2 0x23dc47a8307027a 0x126c3c080f1117e))) (q (q (w 0x97c094851702ea 0xbc402a88fb056e 0x1b5c3e6892d135e 0x1c646787cf0fb2) (w 0x32078c55f11d1 0x190430d86170ae2 0x1acc46e84470e6e 0x197c47a849f0956)) (q (w 0x23ec15b80710732 0x1e043db412980aa 0x26a09ec05511f6 0x16fc46e41ab8aa6) (w 0x22642de88f68387 0x111c12a808b8116 0x197c25588dd0252 0x23d4359861700e2)))) (q (q (q (w 0xadc09e85170136 0x26e163805511f6 0x47410e813b0e61 0xd2c0a88349038e) (w 0x262414382d3159a 0x1fb439c874b0dae 0x97c15b87e70fca 0x8a4037412985e2)) (q (w 0x97c3a582d3159a 0x1340b5413b85e2 0x88c388872b049e 0x4ec3aa83490832) (w 0xbc415b80d10356 0x4a44d08837075a 0x26c47e82c70482 0x3fa026c05511f6))) (q (q (w 0x8a40a3809d0232 0x1d2c14382d3159a 0x97c3ab87550e72 0x1704026409d85e2) (w 0x268404e834b0cbe 0xeb417882b7106e 0x23f416382410252 0x1c402a88fb0136)) (q (w 0x16c47d404d858e 0xc44168409b80aa 0x34625e80ec813b 0x15447d82b71159) (w 0x15415888fa81db 0x4ee3b688fc81ff 0xcca09ec4590f05 0x210c24641478486)))))))) (q (q (q (q (q (q (q (w 0x23ec13787b7036e 0x17c41c341ab80aa 0x201432d88ad0af2 0x6ac45f88f90a2e) (w 0x6ac30587b68357 0x22b20d5c05511f6 0x87646781c7809a 0x51c09d87b90356)) (q (w 0x19dc47b413b885e 0x23ec2e085b51132 0xcf4215814780aa 0x58409d86170572) (w 0x20c0b0854c8357 0x5ac4d340838356 0x111c501808a82d7 0x1a6c23f88dd0117))) (q (q (w 0x6ac02a88fb0106 0x112c00485f08107 0x14f44f7821c8357 0x185a114c6b30a7e) (w 0x15447d86b30116 0x263c0d586de8117 0x12ac35980830a2e 0x15447d808b11ba)) (q (w 0x12ac32f87cd130e 0x22fc158808b11ba 0x20e02a88fb0452 0x22e02a865f11f5) (w 0x145c04589590f99 0x23f402a88fb0562 0x1bf41d241ab8106 0x23742a4850b1062)))) (q (q (q (w 0x6ac25284ab11d2 0x4ec28b828f0562 0x15447d808311fa 0x23a42a4821c8357) (w 0x15447d84a5043b 0x151c1c581468453 0x20dc467854911d2 0x145c04587cd0fee)) (q (w 0x23ec04188fd0276 0x8a40d588bf00aa 0x1acc3de408381da 0xb6403e408b888e) (w 0x67c44c407d8222 0x187c33d83250586 0x1134261856b09de 0x26bc49686d702a2))) (q (q (w 0x1f3c3e687d912ee 0x205c22382290cbe 0x23ec158821d0106 0xc4c35c825d00aa) (w 0x233c402804b11fa 0x15447d81c3009a 0x26e43dc413b915a 0x2014324834f11ee)) (q (w 0x17ec34988ad02ea 0x1ae409688fd0d22 0x23ec09d88bf161e 0x8720a3c21d00aa) (w 0x5d602a88fb161e 0x41419c826314b9 0xa4423b83f106ee 0x12320d5c4a506ea))))) (q (q (q (q (w 0x23dc27783a50ada 0x2bdc1ca8a2b11ba 0x34c19c849906ee 0x96437f81ab0176) (w 0x129429c8afb0536 0xc5418b88ad089a 0x1fdc4c386d7028e 0x1f343ec8977135e)) (q (w 0x20c40b81750f9e 0x23f402a88fb043a 0x4ec45f86b9025a 0xcac035408381da) (w 0x263a035c7810a2e 0x1ae03580ed8d56 0x1fdc49683230d89 0x26a09dc5290f9a))) (q (q (w 0x2b44574409b8106 0x23ec0418aa10896 0x32c14e82a700aa 0x6413886f10376) (w 0x1cfa0a3c09b0b1e 0x1fdc4f341758c16 0x197c3e6808311ea 0x1540ba88cf11f6)) (q (w 0x23f404d8147117e 0x23ec0a388bf0562 0x6ec441414780aa 0xa9c07f88bf04e2) (w 0x23d447e858f1332 0xc1402a88fb0106 0x91207fc09b028e 0x250c0c3818907ea)))) (q (q (q (w 0x16aa0a3c61d0b1e 0x5d607f861d0b1e 0x642128a6507f1 0x83407f861d0b1e) (w 0x163c32d814702ea 0x3fe1b780ff0c3a 0x23d40a3c3991159 0x5d602a88fb0106)) (q (w 0x22b42f9832d00e1 0x222038c1750d56 0x32c37840898a26 0x125c47b83050c42) (w 0x1fdc4c389470d26 0x51a0bac08311ea 0x23f456881750f9a 0x3fc47c88f500e2))) (q (q (w 0x23ec041805b0896 0x1b0c347407180aa 0x12f403e40ff91f2 0x20c1cc88f4828f) (w 0xce20bac05511f6 0xb74350418784c6 0x18ca0c4c60d0d56 0x1a240e1c9c903de)) (q (w 0x100c33a81c2841b 0x62447c41c38cb6 0x20c02688cf11fa 0x7d635581f4843b) (w 0x3c602a88fb01e2 0x23ec02688cf056e 0x1a82114c57f00aa 0xcac3558b39070a)))))) (q (q (q (q (q (w 0x8a412e88bf0483 0x1724041804d119e 0x90e1fe83cc8453 0x87647e82290439) (w 0x8a649482ef1301 0x624078857911f1 0x1ac45f825d0106 0xadc467821d11ee)) (q (w 0x23f402a88fb009a 0x1ae0388110809b 0x5d2026c04d1159 0x23d402688ad09c2) (w 0xec428040718106 0x1992078c2090aaa 0x170401788990162 0x16fc46e80f107ca))) (q (q (w 0x3fc30087690f1e 0x250c2c5858911f2 0x23a432d806b016a 0x26c37587d70f36) (w 0x1c4310826f060a 0x216434781c7119e 0x5d43e687f70d16 0x23ec04188f5115a)) (q (w 0x34a017c04d00aa 0xa6c0d586ff0176 0x113429c8afb04b2 0xadc40b802f03fa) (w 0x1bac3e789af12ee 0x22b40ba87cd0fee 0xc5402a88fb11ea 0x20c42c80710626)))) (q (q (q (w 0x23ec3db804d0d16 0x98c09e402f80aa 0x163c110404d8d4a 0x1c60ac882080d7) (w 0xd441f281690209 0x8a2041c2ef142e 0xadc570409b8cb6 0x31421483268163)) (q (w 0x2ee53585e30bbe 0x1f2078c65b0805 0x15e4019407d8c66 0x12fc0bf898b167e) (w 0xce3e687f70f9e 0x1a3c5ad860503ed 0x30207fc51d1316 0xbc4048828702d2))) (q (q (w 0x169437c80ff11b2 0x116c22e872f093a 0x1f3c4d7844f0d7e 0x1f6436b87cd0fee) (w 0x242c5ad898a81ff 0x1fdc07f86ef0aee 0x10d416440ff8f9a 0xfb407d885d0632)) (q (w 0x23241788acd121e 0x18a44c588d9007a 0x6543a380ff0066 0x1d2c0118197031e) (w 0x1e6c3e687f70f9e 0x197c3ec86d70fae 0xce02d865e8047 0x3fe1e583c50d99))))) (q (q (q (q (w 0x235a09ec0551221 0xdcc203417580aa 0xc5c1a541c78786 0x1bcc5da421d82ce) (w 0x682110c25f01f2 0x7da114c29f0196 0x25c47642459382 0x9bc4a1424791fe)) (q (w 0xa46218800c84e3 0x78a15cc25d0595 0x3e416b41998332 0x175c11b85d48597) (w 0xacc27984da846f 0xb66018802e8567 0xb761c884550da9 0x4f2188c265160d))) (q (q (w 0x3dc07f43198066 0x209c46b890d01f6 0x8d43dd432580aa 0xcb613180fe8657) (w 0xcce15e80430f7d 0x41219ec05517c1 0x12c03b434f81ee 0x19240c840778d66)) (q (w 0x17b435580770c1a 0x16344f989f08323 0x844105842713da 0x183401881370606) (w 0x10442f680770312 0x64451886ab0322 0x127c19940318bda 0x4de11f85aa80ef)))) (q (q (q (w 0x2ae4386872909b1 0x62652b8455014a 0x9620c8c33b0371 0x22d211fc6eb0676) (w 0x154478433380aa 0xdbe02a891886a3 0x23921bac0551225 0x154463438580aa)) (q (w 0xec602a890c874b 0x22821e2c0551205 0x1544fc43ed80aa 0xfd602a87d287e3) (w 0x16ca1fcc055107d 0x15455b43fd80aa 0x106602a8b688807 0x2c22212c0551661))) (q (q (w 0x15459e442780aa 0x3a602a80e88853 0xaa221ac0551719 0x1540e242a980aa) (w 0xf602a803c838b 0xea224c055151d 0x154023403b80aa 0x23e02a808e808f)) (q (w 0x1daa22bc0550dc9 0x154370445980aa 0xaae02a82aa88ff 0x1202248c0551359) (w 0x154015448180aa 0xcbe02a832e8057 0x8a24cc0551579 0xbc44ea402380aa))))))) (q (q (q (q (q (q (w 0x26e432880d680ab 0x1386276802e8977 0xa9c512827312c9 0x124415b80d90576) (w 0x6dc5f544e397d6 0x1e72276c2bb0922 0x6ce1398a250366 0x16fc454804317d6)) (q (w 0x124415384ed09c6 0x13a401744e38576 0x138e15b84e289d3 0x6ce0db80430365) (w 0x6ca276c48d0975 0x3be02184c301de 0x4f20d9c86107d9 0x2d040ba44f396aa))) (q (q (w 0x14065d0847a89ef 0x4b201ec0310079 0x196c1de412d8d56 0x22613a8088877b) (w 0x103a13ac4391375 0x1854308440f8c2a 0xd6632d83588873 0x1f2193c26f064d)) (q (w 0x130c162407d8cb6 0x9601286ca858b 0x48a046c64f0119 0x113c21d40218042) (w 0x1de03b83fc8247 0xd4221dc4b10761 0x1ae405744b194be 0x144608480d6815f)))) (q (q (q (w 0x83a155c2ab0ac9 0x1acc1d5420f889e 0x600082ce8757 0x28a0a2c4550289) (w 0x117c01740a38a5a 0x1e603c802e859f 0xba1ebc3d7005d 0xf4401743db87b6)) (q (w 0xf661ec802e87a3 0xba22fc503005d 0x14ec01745038a6e 0x141e283802e8a27) (w 0xba1e9c3d3005d 0x42c01745058a0a 0x41e083802e8217 0xba284c509005d))) (q (q (w 0x139c017410d821a 0x1396272802e89cf 0x1512017c4eb005d 0x132c1f144eb8996) (w 0xf8626583e087c7 0x5200bc4cb002d 0x132c2a640158996 0x2362c4808c8997)) (q (w 0x2ba244c6ab0911 0x4b41d540af8cb6 0x613080008757 0x2ba0a2c52d0289) (w 0x2f12057c4b9059e 0x11542a1452184be 0x14a61d281750892 0xcca06ac0d50019))))) (q (q (q (q (w 0x25c4199453792ca 0x153c1fa865e8a77 0x9a418443f58666 0x13c435588ab131e) (w 0xfd43e7876709ae 0x146c01888b30792 0x138c29d82d90812 0x6e228dc6450666)) (q (w 0xd244fa81410496 0xbbc136805b111e 0x229c1478489060a 0x7d4184898f0be6) (w 0x261c28d82d90d56 0xfd43ec86d70f9a 0x14ec199854f09c6 0xbb425680fc8497))) (q (q (w 0x2fc1e586f50e0a 0x145c26b84d90f86 0x13c404f857d0f02 0x92c4558035095e) (w 0x1f343eb87670f36 0xc445983f50f9e 0x138c29d880305b2 0x136201ac6450666)) (q (w 0x1d8438180d31572 0x2fe205845506fe 0x1f3c0188a9b0f05 0xb6402d84550cbe) (w 0xd4199854f09c6 0x14dc1d5808a806b 0x14ec01a88af0096 0x3f6356841e806b)))) (q (q (q (w 0xb22125c6b30ccd 0x1d9c3c18aed04d6 0xe541bb877c8613 0xc241e584d687eb) (w 0x9ac19243098ece 0x1f0c07f432582ea 0x3cc192807f02e6 0x96c3ad84d715da)) (q (w 0x16545158ae50ee2 0x26ec3bf87970312 0xec42f5857908fe 0xb6427884a108aa) (w 0x186c30c800d078a 0x3cc0b9807e8817 0x96c0ba809f06ae 0xc2451f847315da))) (q (q (w 0x26ec4bb87670f06 0x1fe16c84550762 0x102a04fc5b907d9 0x186c30c800d00fe) (w 0x17ac2f4857908fe 0xb6427884a10762 0x108431c407f878a 0x1a7c0c987a9001a)) (q (w 0x1fe03f86ab0bce 0x196c2f9802b145d 0x179c355807f06a2 0x78422d82c880ff) (w 0x1d9c1698acd0166 0x28ca164c25f0e96 0xc3416483578fca 0x5d41ab83c48593)))))) (q (q (q (q (w 0x134449b440b827a 0x1d2c1698acd0b9a 0xccc12f82c90816 0x17a42bc83c51376) (w 0x4f40ba830d0bd6 0x2b5c07b8be28593 0x1b0a205c7670e96 0xb42165c5cd0596)) (q (w 0x3dc1f7441f81f2 0x180c2e584db01f2 0x135416d44a18c02 0xc9449b44ad8c8a) (w 0x191416d432589b2 0x56416880f909be 0x17342e584a109ea 0x1d2c28e86010c06))) (q (q (w 0xb3416444d18ece 0x15e42ed81e10566 0x13443d78767058e 0x26ec1d885e90bd6) (w 0x4f418683c50a3a 0xbbc16b42c980fe 0x13bc2698689059b 0xb242e784ad064a)) (q (w 0x179c3a5876709a2 0x17ac2f485791376 0xf1428e865b0762 0x1fc09e830d058e) (w 0xb6c11d841e8593 0xb241ab423b85a6 0xb261e2807f027a 0x1afc10e8a4109ad)))) (q (q (q (w 0x1b6c0ac805105a2 0xfb216dc51d0002 0xa9c21382b50976 0xccc16d83258666) (w 0x1b5c1a8865b1376 0x1f943f687390ece 0x14742f386930fce 0x24216dc3c5027a)) (q (w 0x1e3439c86d70192 0x46422a84d70f12 0x41427a816905fa 0x1b0c19983250e56) (w 0x17a44dd82db062e 0x17ec1e2851d0bd6 0x4f430184990c02 0x3261d885cb00fe))) (q (q (w 0x15640d183a707f9 0x1d9c3cb87e50022 0x41427a816909b6 0x14744dd83170d86) (w 0x4f43018601078a 0x1d9c59441198b96 0x87216dc3c50a3a 0xbbc19282d10dae)) (q (w 0x1a4c34481590fda 0xb6c26d84ef09ea 0x180c2e580c90232 0x179c2fd86010932) (w 0xec42f585e91376 0x1fc09e851d0cb6 0x64c351078a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93090387505635191219912739),(3,1842008533760098308),(4,140202833780946),(5,6247170344760028166065747717668868),(6,13825851550),(7,4464553466985208807474),(8,58488242837371877212565707232567984132),(9,1040448626072551607),(10,734173611150237787),(11,878288799226093659),(13,8377100688286760867958216534483026),(14,3136257270044453732370),(15,26038829065),(16,25692477869176789232009237),(17,42206761693968167491286178607944581157),(18,3136257265096450080786),(19,1148552061237600476),(20,6896702635951683641015367725449234),(21,77380661303741685914116216),(22,9445746396615687266337),(23,990907380299677786),(24,2089195),(25,206723219398712),(26,2089012),(27,1153051261945905359),(28,1153061706232447158),(29,7822257208465285398584),(30,129208119795838),(31,873801142920011931),(32,1459212463790161989),(34,1400997),(35,36270652577777240387076114),(36,9371792768990681841823),(37,17114603707),(38,8458019849992141612055585842511876),(40,1783467236833591300),(41,139653010489403),(42,14130485216077563707434),(43,9445836476856116134059),(44,1878054926387961875),(45,15033376857),(46,1441184869865873447),(47,140753327849685),(48,572007186361270334),(49,1153051262080098472),(50,13691617436),(51,15033163828),(52,9445746396616225063071),(53,1071986469458370723),(55,432388448268328987),(56,24483625881584896529629188),(57,9408879919619531792553),(58,134156258123996),(59,1008928924359794777),(60,14161297498),(61,1058449279075770522),(62,972894630990676130),(63,1148546562873294957),(65,7870367264970635263822218217750532),(66,140201558532283),(67,210015244574767),(68,121510330589347),(69,1148544913673625768),(70,1040456322989596868),(71,102266796179507),(72,96725281459813916304801824),(73,1860056470998630479),(74,38387342839918694712909846),(75,1540300898059329558),(76,13020446739),(77,4787193424462128197134519659569202),(78,1765453939111026734),(79,11275272295),(80,1243039682212888597),(81,314464578630041511212222021686),(84,11363464596172608692259),(85,145657137991884338798340874955976585134084),(86,113811936993429),(87,15101239386),(88,1387175209240772653),(89,7017978670445036409790575547867140),(90,1099002567986733239),(91,63475763668198435427893396),(93,628944875251318074295981588650),(95,258939178791408028398487701031633299932517180415131671),(96,1243039678521843730),(97,117111008805013),(98,76773726363573865208463530),(100,70730425129293814094848084),(104,7859218299542027092124),(105,1252030385236402194),(106,927848187544486039),(107,1040432681274720425),(109,139650460008499),(110,12215083159),(112,9445773411616248111262),(115,38094199978327063972382300497576215271692579258372),(116,7379517376985717457044),(117,7859218286896368222344),(118,17114652862),(119,8523409182483239329961),(120,140753260683451),(126,140203236532414),(127,264946674236677399775751061508),(128,828759100003524744),(130,1747438439814627332),(131,102814874558554),(132,13020618931),(133,102815008776282),(134,873801142919979098),(135,3732416506928170734974419103055942),(136,14295916706),(137,15906611413),(139,855785096552456355),(141,57491017589530227767376192838092308498),(143,102770500979814154577051677),(145,12765628835850292469837),(146,126033911165968225795260436),(147,544989436686295093),(148,14130750945498612850741),(150,17114603703),(151,126458870571104),(153,66801121486525338326737053),(155,1071983720075452616),(157,62642445429857943788732766692066123826),(158,17046683768),(159,123709958037705),(160,1540284404982284310),(162,12655038442301070966869),(163,9003002016999761346722),(164,12617996333166321197087),(167,123157987205275),(168,96725429042773705840017453),(169,210015244476478),(172,1769956437951479812),(174,131405465510039),(175,122608902586519),(177,109963377582134),(181,5841633576358654721087573036613660),(184,1153048513368162479),(186,12483231802),(189,1153061708312830135),(191,1144041311227420798),(192,1927594522087743541),(193,130305551278274),(195,14647012061241271402500),(196,103366773562278190124826643),(200,945824576877142490816385835026),(201,140754603065503),(204,23576193511987594215571486),(205,1823999633479925764),(207,1396185707164540963),(208,1540300897656700950),(209,115457101611025164501631006),(210,1153055660797862076),(212,11437445227251558137903),(213,4427226096640227092714166753660905880901812228),(214,10847144912193109418018),(217,11274756136),(218,1805985234970443780),(220,2877935295169348952082),(223,860287595661549730),(225,71939757232197707773739195),(226,116561655300165),(227,8707854109071897092165),(231,905320293467472036),(232,314470321617926425320769159172),(233,572011034853204018),(242,6369414459848860486064506487029797),(244,16443195450),(246,129208119795875),(250,17114505403),(251,14463967798671241338958),(253,1342104578082299938),(254,544987237663047702),(255,1720444883825385534),(256,855784546461073431),(258,210015244476447),(260,1513254010252525640),(262,604186678965454310400748650683),(263,14130629348860174704669),(265,220457316237342),(267,3948026618522831994930),(270,11806488217657130024991),(272,242663753787876050948525039647),(276,846808417636857878638781751384),(277,1540287703919845449),(278,11437481256048577101871),(280,140753260830888),(282,224855362748446),(283,60149798141751235799932432834730622980),(285,52174044726973498320237012163330654212),(287,14353287334229185380430),(288,1148546562873843895),(289,222852783929093840212819329028),(290,14463967798671845343323),(291,103371644088247574118318102),(292,1531277205727518793),(293,1148548761964232878),(295,1369121227842879528),(296,188421),(300,213860246470686),(307,8539877397150623018251541990006788),(308,140201558532279),(312,9003069580890380656823),(313,1040442027123564713),(314,100061464141829),(315,102265856090152),(316,14093884488297558581339),(321,841825826218405933860268695589),(326,9445746396615688134816),(328,71939277558298949392384158),(331,9003002017000365564052),(332,1062978720179380399),(333,217708537167902),(340,109959216537669),(341,11364014096900268933170),(342,8458532399486712534718189014540338),(343,762597965935600999125800624178),(345,7017953911644213732114844082192388),(348,6247190151800804315119281420517380),(349,11275280441),(351,1540297599524495382),(352,139650191056948),(353,1153051260938985641),(354,1013423729102323881),(356,70730425548133527242629179),(357,64640080286127402636313776787762413627),(358,11585406492707991666714),(359,14295916634),(360,215509513912350),(364,2089050),(366,31133455840303546978869298),(368,9003002017000365596873),(374,1751936541212688388),(377,14094456486682390388790),(379,1531273906991308877),(380,11363577187812761837597),(388,4649851031031626809348995711492684581479743492),(389,1414162722144378906),(392,3615931166055868063766),(396,1693493112901451832),(397,1058448729051619482),(399,4685914399168258334770),(400,1540282755513491478),(401,115463853326510728799469615),(402,130857386836025),(403,927844889882189994),(405,201765618565150),(406,2170443155347193376926270300061700),(407,8486321995013232697385),(408,127007016165539),(409,983092),(411,4685954936513512489010),(412,1787965338231652356),(413,210015244501039),(414,13422755943),(415,572007186361204758),(416,106389051217826615440957501),(423,117269162152346455311081476),(424,14228062292),(426,1540282755513360451),(428,15839535317),(430,1896074272699867186),(431,8486475165788941131912),(432,123709354033300),(434,124808261599429),(436,127006881923230),(437,207266465407038),(438,126456051998774),(439,1693476619421483064),(440,8523341629039725543619),(442,15034122329),(444,210015244632155),(447,12027736546106405347394),(450,13422755912),(451,4685914399168258302005),(452,116561924366530),(457,131406405214396),(459,572013783431135311),(460,206716306989109),(462,2170443155347414701820859834843140),(463,115459795290551527685185608),(464,1153031469125877936),(465,126457260597442),(466,12214796342),(468,102762089251004096147169351),(469,1148544913673502889),(470,210015244632123),(472,15704457322),(473,8781713147908308115632),(476,3449143),(478,15772426453),(482,15033368672),(487,15436415097),(488,113813212455002),(489,112713566543962),(491,129206375243866),(492,129206509461594),(493,129206240960602),(494,1270046982769172501),(496,1053954476615417947),(497,1053955576127045723),(499,38387859308217061452742711),(500,117579473290159948114051094),(501,12544200351321898524692),(502,11275272232),(503,23576857594774246886965252),(504,16040001635),(505,2211010453457959771250509704626196),(506,3800452668132581613635),(508,824250549083619368),(510,15034024025),(511,9371999954910009155680),(512,121510263562434),(513,139653010145369),(514,4685936918815662743614),(517,1032471312683530551535730122781),(518,85231410343862726935412763),(519,127008761307337),(520,140753864843484),(521,8376949635118416150647697652203550),(522,13909417042062166655007),(523,63477574189989475275853967130372931650),(524,15704850538),(525,128452427041132916654030918),(526,9371999958216127406176),(529,140753327743152),(530,11585393013795148234778),(532,139650191523903),(538,927846539149631608),(539,129208120066204),(540,1153051262482768073),(541,103371791689221766457933918),(542,123160269275294),(545,15435874345),(548,15704457315),(555,15237848374478392541266),(556,67707705157261614998552671),(559,15101304922),(560,8633950029289935356063),(561,13355929156956256428111),(562,1062978719843999914),(563,17047289982),(564,127008761438399),(566,14094366441082954178654),(573,15436021862),(575,15033368671),(576,126038338654803130382508082),(578,990910679573102740),(580,140203236188329),(582,16040911006),(584,1491001),(585,3615931166605556752425),(586,56826565858344052927001820857096323102),(588,1053968765165699183),(589,17114579127),(590,1769950939722170372),(592,3858201801233443129335205982528376618634018820),(600,15436775508),(603,1540292101362303055),(605,1071983717256716457),(607,129208119910569),(608,139651399532665),(610,13020651699),(611,544986138151518264),(612,123160269275287),(613,1144036914724323419),(614,1941660),(622,7018411948854286449054533474811925),(624,999914579554418778),(625,991289),(626,999920077649821786),(627,999920077649428570),(628,999920077112557658),(629,139653010939995),(630,1040432681274646686),(633,17046683705),(635,1008916280176746554),(637,4685914399168258334775),(640,15435874361),(641,123710025097306),(642,14832803930),(643,14832738394),(644,14832345178),(648,1040438178900009129),(649,123710024704090),(650,3449189),(656,29621708116834920140546068),(658,1585320401323098143),(660,579412160151325373726915493926),(661,1540287703517167695),(668,1860056473213247567),(672,1153055660864970939),(676,15101239483),(680,1720477324451766382),(687,544989436686303282),(688,15385354707098933878834),(689,17114603727),(691,1013431976446263456),(692,572008833413980182),(694,9445746397716005068959),(702,12986944727089064615967),(704,14094370921041806483550),(705,139653412798585),(706,1153052362262978765),(713,7969898763984284418198),(716,102762716471829448997773332),(720,16040943774),(722,1805979736741134340),(723,11363577186163292930067),(733,1823994135250616324),(738,11363464597822077575204),(754,1040448626072551593),(759,855784545857093791),(761,17181614268),(762,8486475165788941131945),(766,1144042963648503813),(767,25691961333322777606135827),(775,8818584103212975202470),(783,15101305004),(788,139650460467263),(790,427445830382119131187872109894350653554741),(793,14832804012),(798,14499577742232557813764),(803,237501088940082),(810,126456320434234),(812,131406673731742),(816,3449173),(817,25636626463),(818,8523301090044801261718),(820,123160269275327),(821,14094852773211552759839),(822,8523287579795943514278),(823,1720506461778788479),(824,1396185707164639270),(827,1071983718196240553),(842,76775607935975732257636522),(849,1751946989861617668),(852,14228111443),(855,14130629349410131820570),(856,2974043),(858,1153061708313141435),(859,881511234947517659560595226660),(861,129757473317052),(863,1787979085415464964),(864,562164749229097570219685738814962668101636),(865,1751970081485447198),(866,115457101723629448165965854),(867,7951576103739031241815518142332974),(871,228706942304347),(872,3449209),(875,3547457),(876,15906349205),(877,11806353090426586963997),(878,1274554980711415812),(881,126940605530679197676290068),(883,70729761348287922366070938),(884,1153051262080065712),(885,210015244525599),(886,233103042428978),(887,227055728476210),(889,231453774987314),(891,3252501),(893,2498837),(895,3252503),(898,3186971),(899,1071983720075174051),(902,235302065684530),(903,3514711),(907,123159530176595),(908,14647174186978827886626),(911,1860056471602683959),(912,3219755),(914,29231214808625535312688619515614779011505802403858),(916,3514715),(924,3449141),(926,3547445),(927,1071985916682657955),(929,1387141674270367780),(930,1720514708115275828),(932,1153052362329948209),(933,3416379),(935,3547451),(936,1071985916481134748),(937,128658296479850),(940,1724912746170351648),(943,3252551),(945,15384854805890759827492),(947,3416411),(954,128656686538949),(955,117111747330249),(956,17047576702),(960,17114652894),(961,229254751731762),(962,470967745382299402327263496606319045132292),(963,628943363761831025346809839786),(965,7047228249941083832393),(969,179775386009630),(973,3514721),(975,11363464596172743024660),(976,3416421),(977,116559507824724),(978,140752253984956),(979,15705358435),(980,15034212527),(982,7600914342914796363934),(983,3416427),(985,3481963),(986,873801694353637530),(990,1153061707843240104),(993,12986944728738332057629),(994,1062978719843696798),(995,169328750534697),(996,71636972352453841727545492),(997,17047027838),(1000,436900846606131229),(1007,1693419986855043127),(1008,7748648061243099940566988172492855),(1009,129208119943341),(1015,123709890732203),(1019,3383679),(1024,140753864720571),(1026,16376406203),(1032,1062978718233223331),(1036,572011034853228594),(1038,130307363242181),(1046,140202833780924),(1047,12483739699),(1048,1720477324451766366),(1049,128657827389637),(1051,210015244501051),(1053,1396149973036736534),(1061,106389051217826065685258313),(1063,1720444883154198583),(1080,103916332523676),(1082,30830375736082308503060484),(1094,102265856147493),(1102,8634112146777865838632),(1122,14094366414690983952478),(1133,116561655308377),(1136,15436677241),(1170,1585320401255964752),(1171,106664910143639),(1172,129757137772732),(1174,3383607),(1179,38387453497865138430525490),(1182,314470019054511214022663528498),(1185,1099007517198532786),(1187,1720444883825385569),(1192,12765845008632473411666),(1193,140753864597707),(1194,9445723862123534573738),(1195,1630363545428901930),(1199,1071985917487964323),(1202,13422764084),(1203,1531273906991308805),(1207,1387210943570026501),(1208,15436030004),(1209,11400367093718708535338),(1211,3416405),(1212,1866199586675567109017255218135060),(1214,210564597612600),(1218,11584834533905645584426),(1219,3383639),(1220,1387175209643450404),(1221,1720444883154198590),(1223,140754603008190),(1226,15238064573655764951102),(1229,169883070087230),(1230,3219739),(1232,210015244378174),(1233,1144036913717887150),(1234,9445746396616224669777),(1239,3416373),(1241,194072326029406),(1243,210015244525630),(1244,1071983720075288745),(1245,983045),(1246,140751247319216),(1248,1720444883556851791),(1249,1144042963648503860),(1251,1693419986855043128),(1253,3449175),(1256,210015244501047),(1260,115465402853035462873514063),(1264,1004406083547447455),(1268,767594763966490349742003249202),(1275,8523224525002375504008),(1277,9408879933364098293918),(1281,1153061706299465897),(1282,12618036868861905223753),(1285,127007486189734),(1289,71334740884030589123387548),(1290,134155586912307),(1291,13691756731),(1292,15238064573652946378846),(1294,122608969900226),(1297,1058450378587521197),(1302,36573252940546272940818452),(1303,140204109037788),(1305,1720444883154198587),(1309,1071983718196240547),(1313,13758865594),(1314,38387453493361539474391072),(1315,11585406543835483824178),(1320,1153052360450621608),(1321,13355938164155175510058),(1322,1153051260939133103),(1323,1540282755714842646),(1324,11585127268431583174682),(1325,8523251547150365376681),(1326,11363577186163293044765),(1327,126458065264724),(1329,1720444883825385566),(1334,11437233557518980358191),(1335,1540282755714842694),(1336,1540300897656700998),(1338,1067481766225600674),(1344,123708548628649),(1345,13423149177),(1346,140752455327920),(1347,1053954476615459010),(1348,231453775011890),(1349,1540282755513491526),(1352,102762089264516544363667485),(1353,11275280436),(1355,12544222867670566584397),(1356,102762273731957281459183645),(1357,15704285236),(1363,441397847418904617),(1365,1153051260938977448),(1366,1540297599524495430),(1367,12544200349672429494291),(1368,1878054926186668085),(1378,1270064574820999191),(1380,927846539149631651),(1381,1071986469458690091),(1382,1414164371814653978),(1384,1144037464950333535),(1385,1071986469458690123),(1388,1540282755513393219),(1389,13624737989),(1391,13624737991),(1394,29622077177831479294066738),(1395,10183012602437211217941),(1397,134155519885500),(1398,12765570287955625025562),(1399,1860040527677186101),(1405,229253677752355),(1406,231452701007907),(1408,855786745484386458),(1409,9445746396616225005728),(1414,123160268906652),(1415,206716306890808),(1417,1062978719843868847),(1424,11437553313642615029798),(1425,846779546229661850),(1433,12618144951954024554569),(1434,115461787773155301506318398),(1435,1540287703718469705),(1439,1053944575909773375),(1441,122608030015637),(1442,14094366437784687730794),(1445,131407344656581),(1446,855784546461098150),(1448,846820506968440131377487749178),(1451,1008908579635978298),(1453,1035930177400258623),(1454,14094366441083222614110),(1455,239481111411989760565210092658486418263222117002870802),(1456,900822188578897983),(1459,128654135730282),(1461,1058450378587398298),(1462,1035927978377003071),(1463,4685954936513512513586),(1467,9371999958215322099796),(1468,9445746397716005126345),(1470,14094267337698205089876),(1471,8634112156673470488634),(1473,11806195461140892614685),(1477,1153045214564942025),(1480,123157785346099),(1481,11806461176817845182512),(1482,1414215499306721333),(1483,1153051261744545979),(1484,116560447037494),(1489,11363577201006901370909),(1490,1297089471455658007),(1493,9445876994406671106206),(1496,112162871017627),(1500,9371999958214516793416),(1501,1071985919098577069),(1502,13355938164705535516714),(1504,103371791662200163794763798),(1512,1071985917353828522),(1513,73752740110732033130766494),(1525,15436030009),(1526,206723622051928),(1527,7859218291844841652372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2109203 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123434b83250eb1 0xb4409c831702ce 0x13d4344815905de 0x46628e89bb09de) (w 0x4436383af0ab1 0x59c34b87eb0f36 0x26ec0ac82d1062e 0x179c32d81190a3a)) (q (w 0xb6e22a84d88273 0x4f428e80f581ea 0xebc1044357878a 0x15641ab82350ede) (w 0x1fac3b3879b0022 0x14744dd86970fca 0xd5e1e28169027a 0x4f425382091489))) (q (q (w 0x26cc00843af878a 0xc5c11a876f075e 0x46409c816906ae 0x17ac2f489bb0bce) (w 0x4f428e865b0762 0x93a008c3c500fe 0x59c10e834d056a 0xccc39982d1062e)) (q (w 0x1a240cd815905de 0x4664dd84ef09ea 0x4e60b4816707dd 0x8243b480f504b1) (w 0x4e452285b700e2 0x1fb43b386d70232 0x4423d8a630fca 0x17ac2f489bb0bce)))) (q (q (q (w 0x4f428e865b0762 0x3241a883c500fe 0x1d9c22a84d68023 0xf2428e868f0fca) (w 0x30414540f58762 0x78c001826102ee 0xbbc19986f90e4e 0x13d434481b50336)) (q (w 0x1ebc2ed80f509de 0x1a3c3f387e50e72 0x26ec2f380110792 0xec42f585e90af2) (w 0x1fc09e851d0cb6 0x3241a882c9078a 0xacc20686f28007 0x1b42ed81dd0d7e))) (q (q (w 0x1b619686f28023 0x15e400884cf15fa 0x144199870b09ea 0xec44dd84f5036a) (w 0x1f943d787670fce 0x4f428e83150d2e 0x1b6c35f80508183 0xccc24883870002)) (q (w 0x3d61d2851d1376 0x1b40084119827a 0x6d4028870b0d7e 0x1ce42bc80010db6) (w 0xc0409986888003 0x16dc1c284bd01a2 0xad41f684ed08f6 0x4641998001054e))))) (q (q (q (q (w 0x196c2bc89bb0102 0x1f9c39c817506a2 0x1d9c3f686d70f5e 0x147418a86970fca) (w 0x1b9a008c3c5027a 0xfb40d7845512a2 0x415382b50546 0x26ec21a80d90666)) (q (w 0x86c00681750762 0x1ce41d8857901ea 0x1fb436b87af0fce 0x1a5c3f287670182) (w 0x4409e851d062a 0x179c16480c90006 0x1fc2f585e9078a 0x11ea000c3510762))) (q (q (w 0x12443cf40038b6e 0x30a008c333074a 0x42036c58b0b12 0x1b405a84291336) (w 0xda2060c13d0172 0x28ec06e80e90362 0x2874085810d091a 0xe0c272802f161a)) (q (w 0xc060848b15b6 0xc0423f82e1070a 0x1a2417782cf142e 0x21c2060c65b0a0a) (w 0x2d2c27383b30256 0x1092064c83315b6 0xc3434987e50e96 0xbc079845902ea)))) (q (q (q (w 0x121c0648505059e 0x1a2417782cf0916 0x34609e865b0a0a 0x20cc3ba80ad09cd) (w 0x13945a1802e815b 0x14c4fb801081b3 0x1ce407180e510e2 0xbbc1e289b70fce)) (q (w 0x2e409e8175061a 0x3640568483026a 0x141434482cf01a2 0x12f41c240d18cb6) (w 0x36405684830006 0x3cc21240f5859e 0x122c24380c9005e 0x7fc3f2874b01ea))) (q (q (w 0x5d418680d108f6 0x141434482ef0182 0x4f42f38001059e 0xd4432d83b100fe) (w 0x326047893c8003 0xcca07ac5c307d9 0x2a243f3411984be 0xb1c02a88308267)) (q (w 0xe1202ac3a5063a 0x5de1f681678b86 0xc7a0eec64d0d01 0x4642bc813d089a) (w 0x11fc1d8807f0002 0x1bac36186908233 0x4141928b828413 0x8242fd86030272)))))) (q (q (q (q (q (w 0xccc4dd86911342 0x1f0c0e8868e8437 0x1bcc3cc87e70cc6 0x26ec23f8375089a) (w 0x17ac2f48579078a 0x11ac1d8807f027a 0xf1c4ab42358002 0x41439382ed03c6)) (q (w 0x19843d78a990336 0x149c34787e70fca 0x14743e1419b8c02 0x198437187970206) (w 0x2a6405e82fd12ee 0xb44082870b0c7a 0x66c09c82590426 0x98c1ba8317062a))) (q (q (w 0x19141e289bb04c2 0x4f41d8833308d6 0x1bac4d082d08337 0x1d520f1c6910c06) (w 0x2f417e8103024a 0x4144ce863d0436 0x11ec30181390a3a 0x2684349820903c6)) (q (w 0x26ec0ff86910dd6 0x11ac1ba84748207 0x941ba8476824b 0x11ac1e2812509fa) (w 0x1c040698096824b 0x9f405e821d036a 0x272c36b81250502 0x40c3f387ed0cc2)))) (q (q (q (w 0xccc12e826104c6 0x17a41e289bb0336 0xec403f813d0bd6 0x8d432281190002) (w 0x1474357868e8003 0x64424b407f8c8a 0x19ac081c64508fe 0x1e544e587f70126)) (q (w 0xb9208cc6450f32 0xf9452981d7142e 0x6461138198824b 0x13920ccc47f16dd) (w 0xff416e419b80f2 0xd620dac47f070a 0x139a0f1c0010bce 0x14bc12c41ff948e))) (q (q (w 0x17340ef81050d32 0xb5416980f901ee 0xe9422484928413 0xd44227817505e2) (w 0x8760f1833307da 0x1d0c10185e90411 0x1bcc3f287350e9a 0x4f42248ab115de)) (q (w 0x41d889bb0756 0xbc41d28307011e 0xd4422781750666 0x1d0a101c21d03c6) (w 0x15fc22b87350b2e 0xec4227820308f6 0xbc41d281e306a2 0x1092101c1750666))))) (q (q (q (q (w 0x1c143a68311158a 0x84082835d08a2 0xbc418389bb017a 0x1482104c1750666) (w 0xccc0ba8351089a 0x7844b98742843b 0x17ac10e8209031e 0xec410184490bd2)) (q (w 0xc1c04781e306a2 0xccc1788491074a 0xd9c543420382ea 0x87607f84dc8413) (w 0x124c1a3821f049d 0x81c12980c4843f 0xfcc2d3821c818b 0x1c142278195033e))) (q (q (w 0x17ac12e8a5d020a 0x128c23941958bd2 0x1dc40e78385038a 0x6541f68671033a) (w 0x1bbc39a870d0e52 0x113c12e87830e82 0xe941a883330922 0x1a5431d41959376)) (q (w 0x187c0628195008a 0xb1c2f3868709de 0x4f4402864d0d72 0x2e9410f40458096) (w 0x1cb402282ef032b 0x20ec52e81590e26 0x1d043aa87350ce2 0x17ac12e87830dde)))) (q (q (q (w 0x10a419984910bd2 0x26ec0258449027a 0xec41d280010a9e 0x80c0f18351089e) (w 0x1cd422686ee808b 0x9740c78743033f 0xa4c0ca8294839f 0x1bcc3c187570e82)) (q (w 0x1c4c39681cf0d46 0x153c4dd810502b2 0x67c52e419584ba 0x1ae434382ef032a) (w 0x112422f85e90bd6 0x10a4199849104ba 0xd441d280010bce 0xec402282d903c6))) (q (q (w 0x1104281856e808b 0xde2208036832b 0x67e1df842d06bd 0x2c020e7c50b0001) (w 0xc14186817504de 0x135c07985cb126e 0x78e379878909b2 0x8415385990015)) (q (w 0x198439c8353053e 0x343c4846102ae 0x79c131826115da 0xb9419980f303d6) (w 0x26ec21a82ff1602 0xec42f585e9008a 0x1bdc014415784b6 0x113417a8051004a))))))) (q (q (q (q (q (q (w 0xb5c165834e8053 0x1e34330874f0052 0x1a642e684a10f12 0x97c136826b0fca) (w 0x55c0ba830d0612 0x17ac09e852d03c6 0x4b422f861f0bd2 0x41d889bb0892)) (q (w 0xd4422684ef008a 0x4b40004029839e 0x14b459b4157808a 0x79e07982ea839f) (w 0x1d9c1848aed02ea 0xc220f5c44f1376 0x1a643f287670246 0xaa2101c44f061a))) (q (q (w 0x11e424f8373076e 0x18fc010820f085a 0x135c10383cb01fe 0x1f94330876703d6) (w 0x113c0fc89bb0fce 0x1ac457641eb8afe 0x64407983cb12ae 0xc5418b82e7008e)) (q (w 0x9840f58699060a 0x285c19985e904c6 0x78c12d820302ea 0x110420489bb0bce) (w 0x15fc22781f90d72 0x142c1a884990a5a 0x117c277861f0a1a 0x11ec1d88157027a)))) (q (q (q (w 0x55e00080450052 0x18fc1c2825701e9 0x187c0ab86150872 0x179c01484410d72) (w 0x185431c40298002 0x1ae455541578882 0x15ba0c8c5e70002 0x5842f741e382da)) (q (w 0x6dc12a800d03c6 0xa40ab80450322 0x190c2f380010d72 0x5862f380010d72) (w 0x6462ce85c307f1 0x64415082bd02ed 0x12ea0bbc447070a 0x3d415e8a5b02ba))) (q (q (w 0x584223838502ee 0x1ae40ee8157008a 0x3d62f380290002 0xfb41fc82bd0399) (w 0x5d41998449154e 0x3d417f82150422 0x1ae434380450b3a 0x113401485e70002)) (q (w 0x3d41ac835081eb 0x1d207ac0010bce 0x95437440758c96 0x16e42db83ed070a) (w 0xa7406f828c82af 0x111c35c81dd054a 0x1ae42238a550466 0x55a06fc6b90dd2))))) (q (q (q (q (w 0x423d85e70d72 0x111c31c415781ea 0x4b4313833d02bb 0x435c8157008a) (w 0x11607a847b0bce 0x1ae42b584c30679 0x1ae402280370882 0x11ec01480010bce)) (q (w 0x434273402981ea 0x13bc1f5845e806f 0x3d622f819a808b 0x1e4a0abc52d0405) (w 0xcec3358417096e 0x58622a84a906f2 0x13920bbc107005d 0x15dc23d419187ae))) (q (q (w 0x2eec1eb80648337 0x144c27241cd8bba 0x163408682ea83bb 0x162c38341e38ca2) (w 0xf6c2c685dc83d7 0x8443a8810c8423 0x18041e6421d820e 0x177a10fc5d90bae)) (q (w 0xf82113c57507e2 0x254c5d8423387ee 0x1a1410c84e509ce 0xe041b842198d02) (w 0x94e12f8174846b 0x1ae422382c3013d 0x27e19e861f0bf2 0x10e43218207064d)))) (q (q (q (w 0x10d45a64207888e 0xfb41fc82570846 0x285c23d820702ce 0x1ae42a0864d0a1a) (w 0x11a103c61f0bf2 0xa4c2988179044a 0x5418284d90132 0xbac17280f3002e)) (q (w 0xf241e581d70092 0x172401485d50bae 0x31431d40158d16 0x1ec43a080150bf6) (w 0x97437987830f12 0xccc1038491074a 0x285c2a084490c9a 0x13bc35c868b0b92))) (q (q (w 0x187c2fc850f0a1a 0x117c2858351089e 0x111c0b34015813e 0x17ec4dd8156802f) (w 0x117c27786b90c72 0x17e40fc850b06a2 0x112400a81750c3e 0x1dc423940498b92)) (q (w 0x14b425185fb0d82 0x7141f682570c76 0x1242238017070a 0x13bc35c80291376) (w 0xd44227861f0bf2 0x540ba845f0a16 0x2ef200ac5c90892 0x80c3f281db0f5e)))))) (q (q (q (q (q (w 0x5d200bc30d0d32 0x175a024c3a50192 0xa44dd85d5073a 0xc3c04e409f8b92) (w 0x31628f82d0813b 0x60a064c14d0291 0x8e453a414986c6 0x55e009847a829b)) (q (w 0x12120b3c5bf11bd 0x16fc5b041798292 0x7164be818382a6 0xb3c06c80ad0905) (w 0x133449440ad8cb6 0xbc41984e681b3 0xb3c05684868407 0xc3446840ad8cb6))) (q (q (w 0x80c2454207920a 0x8e61608152844b 0x95e56d83650bc5 0x19ba13eca9b1031) (w 0xa1c39a863b0fee 0x133435d82ef10e2 0x1ae424880b9018e 0x1d2145c549105e)) (q (w 0xa2c24384850292 0x12e4285865b04fa 0x152441780af077a 0x5262a486290982) (w 0x18041c789a50835 0x7840ed816501fe 0xd2c02e80f700de 0x33c5908acd05a6)))) (q (q (q (w 0x15a41dc874b0dae 0x1f9c3f287e90fda 0xbc42a781530a5a 0x4f419983b102ea) (w 0x5244dd83a5070a 0x1524057882f0c52 0x124428583bd0d72 0x133402f405d8972)) (q (w 0x1ae4223857302de 0x17628584b900ba 0x9c25c81790011 0x20b436c865b0a16) (w 0x196c285805d004e 0x2425a8b028013 0x9c35684cd0262 0x142c32d805d105a))) (q (q (w 0x122c56d802e8013 0x2d2013c1350256 0x1b641ac405d80da 0x17e285865b15d6) (w 0x60a037c52d0e89 0x197c3e687f70a92 0x112412f81d281ef 0x4d609e833302ea)) (q (w 0x1f343fb852d16b9 0x15e429041498cbe 0x3dc25588e31196 0x133435d82ef0172) (w 0xef44b28361018e 0xadc05784550a92 0x1f2207bc4c112ca 0x3dc088807500be))))) (q (q (q (q (w 0x2bc09a84b90a16 0x57202fc3bd0a92 0x3de26684cb085e 0x111c2b9816f02da) (w 0x12e435c850b027e 0x24096805f015e 0x80c063848a8013 0x6c42d8405f820e)) (q (w 0x16d45b68994815f 0xf4c061813f815e 0x18dc318840715be 0x197c3e68a830202) (w 0x39407183fd09c6 0x17447041018906 0x2a0a080c10102cb 0x138c32f87cd027e))) (q (q (w 0x1964215816507fa 0x42c06187a9001a 0x2b6c1018a1309ca 0xbfc26688010202) (w 0x196c02f80d9142e 0x2bc23641018012 0x2be3fb80dd01d2 0x19640578a3b11c1)) (q (w 0x42c0868a1d0a2e 0x80c50984e5029e 0x364080848b15b6 0x1f3432d805f099a) (w 0x241fe84e30cbe 0x16fc12e88ba815f 0x1f3c4d78239050e 0x37632f87cd0fee)))) (q (q (q (w 0x31c06c82ef02ca 0x138c057865b0172 0x237a074c00907fa 0x1fdc2df8101873e) (w 0xff4271865f0f9a 0x2d209fc009021b 0x16a4148414f903a 0x118449382a5037a)) (q (w 0x59613780b50b16 0x285c1c183fb11c2 0x2b6c09f814f0d12 0x17ec18280e90916) (w 0x2bc275837902a6 0x197c3e687f70cb6 0x130400483fd09c6 0x17c26680c0815f))) (q (q (w 0x17e05780090cb6 0x592060c65b00b9 0x2dc16f803f091a 0x207449383fb0d12) (w 0x3042458adb06ca 0x9bc05a85890b16 0x13ac22a8387074a 0x112423f800300be)) (q (w 0x2bc1c2813d0666 0x168201fc0090cb6 0xbc02fc21d0216 0xf542ee40af87ae) (w 0x1cfc06140e98b1a 0x2dc21880d4827f 0x10dc0f882e30746 0x122c56d83fb17a2)))))))) (q (q (q (q (q (q (q (w 0x1cfc07484c5027e 0x54c1bc83050bf6 0x197c3e687f7015e 0x122a06ac3fd09c6) (w 0x1ac0748adb0186 0x8ac485860b086e 0x261c06a890511ce 0xff4271865f0f9a)) (q (w 0x1cd2061c0af09d6 0x35600883a50e3e 0x35413789430005 0x241e283850cb6) (w 0x2b6c21b800281ab 0x4f406a80b90916 0xc0405780c3070a 0x17b434482ef142e))) (q (q (w 0xfe004865b007e 0xd04061c9d11181 0x197c3eb879b01ba 0x25f40a983790d1a) (w 0x56206ac3fd09c6 0x212c2ab82d1023a 0x35413a8601082a 0x8e446281010186)) (q (w 0x8bc32f87d70f36 0x25f40a983790d1a 0xb6a06ac3fd09c6 0x35413782e701e6) (w 0x54c3b3868d060a 0x197c4be87cf06f2 0x13bc00483fd09c6 0x141431982ff03f2)))) (q (q (q (w 0x149408140d5807e 0x1bcc3cb87e51666 0x13643c487671396 0x30449380b701e6) (w 0x9bc05a85890132 0x11540018387074a 0xccc22483c508fe 0xff432d80d5070a)) (q (w 0x22428284ef0012 0x70a060c467007e 0xde40a985fb060a 0x18cc17f84e312fa) (w 0x1e2c23d40d58a0a 0x9bc4a18a2301bb 0x89c22a8387074a 0xe1419983c508fe))) (q (q (w 0x241fe865b01aa 0x18cc0f781130a0a 0x8ac3f1890a81d3 0x239c1cc87cd130e) (w 0x3a445b813d120a 0xfc28286330182 0x97c04d403f8012 0x306282806716ae)) (q (w 0x1d140368a150135 0x31c26680c116ba 0x1414056865b08fa 0x2a0a036c00909c6) (w 0x2d74418842b0cee 0x56c28b843d0cb2 0x122c56d820309ca 0x197c3e687f700da))))) (q (q (q (q (w 0x14141fe865b09c6 0x892036c009007e 0x133421280c701e6 0xc3f280d10e96) (w 0x11fc178830d106e 0x1b41c2833302ea 0x141401f80090cb6 0x229c2718a2c8007)) (q (w 0x754029888d02ea 0x120c05c80e301ca 0x82c10a82570916 0x290c013830310e2) (w 0x196c2f6892905de 0x141401f800907fa 0x9c0018466804f 0x4d427181c48007))) (q (q (w 0xc01f800907fa 0x97c4a18b50804f 0xfba036c25b0c8a 0x18cc4ec841503f2) (w 0xbbc090892909de 0x1b401182850512 0x8bc34682071096 0x25bc1bc815316c2)) (q (w 0x26bc3fb89870f36 0x197c3e787cd0fae 0xff432d84e312ca 0x17b4001803f0012) (w 0x1584113406d804e 0xc3441b88190fca 0x5d423f825f05e2 0x9c2f6806d0666)))) (q (q (q (w 0x9e001803f0012 0xbc43e780230ec5 0x36c46c89050732 0x1b645b813d09e6) (w 0xff401f8003004e 0x9741b640038012 0xfe1e5849c804f 0x93a04dc51d02cd)) (q (w 0xa1c5738a6d0df6 0x2c41788acd1726 0x2a0c45488bb0382 0x1b5c32f84f70966) (w 0x1ce41dc86d10e96 0x20c43f387e50fda 0x26c0b3882f0c52 0x16dc221409b89c6))) (q (q (w 0x28ec0d78bb9113a 0x17ec329810d054a 0x32c538838b06f2 0x54c18289870342) (w 0x197c3e687f70b02 0x2b4416783fd09c6 0x30600480030222 0x54442586db00a1)) (q (w 0x1ce43cd86d70672 0x1f9c3f587ed071a 0xcfc030825d019e 0x26ec21483a5136e) (w 0x1604009849880a3 0x4e167811106f2 0x1f9c4e58a0502ad 0xb3c22580510026)))))) (q (q (q (q (q (w 0x4440b983fd15a2 0xf140018333070a 0x372009c0090182 0xad41f681170a22) (w 0xf1400982a70922 0x2406083850666 0xc08880190896 0x28ec5ad401388ce)) (q (w 0x17ec5b0838b0722 0x261c1bc815314e2 0x197c04d87cd0fee 0xff4088846b09c6) (w 0x179423d4051859e 0xf141868053080a 0x112c028838502ea 0xb3c1fe801300da))) (q (q (w 0x285a001c0090006 0x196c2f68689015e 0x41c17340138a0a 0x285a028c50501b2) (w 0x141432d805105c2 0x285c06380d880a3 0x196c25e82e1090e 0xc04dc50500db)) (q (w 0x31e1e5811a8183 0x28ec1bf85890132 0x240420e83ff016a 0xe2c11785fb058e) (w 0x3462bb804c819f 0x1d7c067827111fe 0x29c457d80930536 0x22bc061820508aa)))) (q (q (q (w 0x1a344c387671036 0x33e3fb8379045e 0x11540b08005018d 0x1a3445989470c02) (w 0xd6c08d40c7845e 0x2bec0264005800a 0x105c2ce85a30bfa 0x24c14d875f000a)) (q (w 0x1d9c22a8a710192 0x8bc34689870fee 0x2bec01f811a809b 0x134063403f8ece) (w 0x1fdc3e78767058e 0x13632f87cd130e 0x33c02680d500d9 0x1f343fb815306f2))) (q (q (w 0x196c02d865f0f9e 0x242718003074e 0x34c0d0404d8182 0x3ac1da81648183) (w 0x174493808d0466 0x30424f8bd300da 0x13ac22a803f0efe 0x1bfc028809908c2)) (q (w 0x9bc05a85890b16 0x126430082d10536 0x274418284290bf6 0xcec349868f0dd6) (w 0xccc4dd82c70cb6 0xec4004847f078a 0x13bc4a880b680a3 0x162c036805d124e))))) (q (q (q (q (w 0x11fc32d80b50b12 0x11543f287670012 0xd2202ec0510136 0x1042cd827f04f6) (w 0xbb4391875d03f6 0x175c2ea83cb0672 0xe9c235805d0932 0x145401489bb058e)) (q (w 0x1fb436b87e50f5e 0x11fc1c383a515fa 0x1bcc131825b0012 0x1f9c1d8809b08aa) (w 0x1752020c33300a2 0x11a02ec11b0c02 0xc5c02e83cb0792 0x1bcc1318041062a))) (q (q (w 0x1ebc04d845515fa 0x1443f387e50ece 0xc01483b10892 0x2423f8333058e) (w 0x19e40a34041809a 0x17ec137820d1446 0x1a3c2c083050852 0x3c42f6865b0d26)) (q (w 0x2eec035807c80a3 0xe1c2ba83f1097a 0x7bc0f3405d8bda 0x13bc319867909b2) (w 0xe94137806d01e2 0x1443f2876700ba 0x11fc020801308aa 0x2402683330006)))) (q (q (q (w 0x1060bf87ca8027 0x1e0c12e88c90b06 0x13609e84550af2 0x1360268779121d) (w 0x1f3c45b80030136 0x2400984f30632 0xdfc2d187828027 0x94424e875f014a)) (q (w 0x295c168829b000a 0x1a4c347866b14e2 0x1fdc4c380930676 0x197c3e787cd0ece) (w 0x5cc22584e300b6 0xe4a028c2cf0222 0xf8c2d68777142e 0x6432781bb081e))) (q (q (w 0xe1c1d281110112 0x112c19982cf0892 0xb1c0098ad100a2 0x1b60048003074e) (w 0xbb40c6875d0d6d 0x75c1e581af0316 0x16e42eb85d507da 0x1f9413185150f5e)) (q (w 0x126453183370fce 0xe1c1d2806d08f6 0x11ac01483b10892 0x5cc329844b0c9e) (w 0xccc4dd82cf0222 0xb1c0098ad100a2 0x1b60048003074e 0x2b2426f80f316d5))))))) (q (q (q (q (q (q (w 0x204423283a50786 0x1f942f6805d0ece 0xccc036858103e6 0xb1c00183a700a2) (w 0x444167844b0c9e 0x176009800915a2 0x24141cc804d0f9d 0xb3c02e88b7027a)) (q (w 0x2e52009c0090026 0x19c5ab84e7061a 0x12f4056404d8a2e 0xf6c11a405d8a0a) (w 0x19e32d89430212 0x20c403385b516b5 0x134001805d0d26 0x1f343fb874b0a0a))) (q (q (w 0x16c32f87cf0026 0x582026c00909c6 0x12dc57d800501a2 0x20dc1028aad08aa) (w 0x81c117868d0ece 0x1bc0a9837912de 0x26bc3fb8987009a 0x16c32f87cf0f9a)) (q (w 0x138c0098003074e 0x164c00840058012 0x10f426480b902aa 0xbc273848707b2) (w 0xbc432d8505015a 0x4625e833302ea 0xae41d282731285 0x3ec2bb857b08f6)))) (q (q (q (w 0x4409a88190816 0x1ce43a5842501e6 0x14c41b87e70fca 0xc32d846b08fe) (w 0x97c00483c51376 0x4c0ba82f1061a 0x802002c0050666 0x20c452b8305035e)) (q (w 0x1f343fb89870d26 0x16c028865f00a6 0x2b44088865309c6 0x7b423d4011859e) (w 0x97c02988190aee 0xccc0ba8135061a 0x1416781110022 0x4c00183a70012))) (q (q (w 0x196c2828296800b 0x262448284030046 0x26bc14380b9027a 0xbc400483190f9e) (w 0x36c27988b711b2 0xb3c20180228023 0x1f3c4d789890022 0x36c46c89050632)) (q (w 0x1445b813d09e6 0xe00480030026 0x156c27a81590189 0xa002c1390aba) (w 0xe4334401183ea 0x4e355898f0f02 0x8e00180090022 0x263c13484210f79))))) (q (q (q (q (w 0xc355849b0912 0x5a405040238046 0x1f6436b8090805f 0xbc019872f05e2) (w 0x63c35f85a50df2 0x2624143845d08b6 0x11ac4d787830162 0xbc42e0825f05b2)) (q (w 0x26bc4b78655006a 0x1e9c09780330f9e 0x440018031006a 0xbe011800909c6) (w 0x11545f780cb0621 0x133436c8131036a 0x1aac2f9802b145e 0x5d412f82d90cb6))) (q (q (w 0xe942488577006a 0x5d4004832f07da 0x11ec00180350022 0xc2a019c02f0046) (w 0x167c11b403981f2 0x1ec408a8a6f0072 0x133403b877f0e9a 0x28bc1f687830de6)) (q (w 0x145c01585b908aa 0x126c2f980290762 0x15dc01986ab0062 0x5d412f802308f6) (w 0xd4008802f1376 0x2432d800305b2 0x2613081868007 0x462fd838b0ced)))) (q (q (q (w 0x8e04286230d69 0x1cc134843f0f79 0xda009c0ed0026 0xcac304402b80f2) (w 0xce4af80f4805f 0x194015810700f5 0xcc1eb83db142e 0x18b41d6403388be)) (q (w 0x136281800c806f 0x3d2028c36b161d 0x16ac09b838b00c2 0x1a4434985fb0a2e) (w 0x236c32f87cd0fee 0xcc432480030922 0x174189816280bb 0xd24222874880bb))) (q (q (w 0x18634382ef142e 0x117c2738107099a 0x54c402864b0d72 0x1a4434985fb0a2e) (w 0x1f6436b87cd0fee 0xc24888db0cbe 0x201402e8a8280cf 0x8640f5807880db)) (q (w 0x1ae402e806f88be 0x14b428b85510bf6 0x1f3403687f71062 0xc24888db0cbe) (w 0x112c15682aa80bb 0x1ae4342821905de 0x24b43e789af0922 0x2292039c45f0f9a)))))) (q (q (q (q (q (w 0x3cc56f8acd0fc2 0x192c0f484e709ca 0x117c02e80730c92 0x20c42fd85170a5a) (w 0x1b4314882f0aa2 0x24b43fb87cf0e96 0x124446d865f0f9a 0x2db202ec4c10006)) (q (w 0xbc4316406d8b6a 0x19c4e18b7f0292 0x11b40368b350d22 0x1f3c3a589af00ba) (w 0x236c32f87cd0fee 0x17626080030922 0x117c085851309cd 0x19f453a878680cf))) (q (q (w 0x5c4326863903d6 0x1ce40286b90c92 0xf041cd84010ae5 0x127c0218a8102da) (w 0xc4c1794077888e 0x1f343fb869100fb 0x17ec03b80858cbe 0x19c001849100e6)) (q (w 0x19240b8840f001a 0x192c02e84470d72 0x19fc4f04073900a 0x127c0b685670ae6) (w 0x226402864d0d72 0x1cc52885fb010a 0x103c0b8800d00ce 0x1ae440286490c96)))) (q (q (q (w 0x1ce02e8491088e 0x6542b7851301c1 0x1a1434084cd0262 0x20c2042c6b908be) (w 0x2363e687f70a5a 0xe6c31c85f70711 0x10c540848d0782 0x111c35c849f00ee)) (q (w 0x1334098828c80ef 0x111c35c86850d02 0x144c2b6409188be 0x19242078171001a) (w 0x111c35c845f0122 0x20642bc88ee8123 0x20bc048808d161e 0x124402e80730c52))) (q (q (w 0x8f44aa40738006 0x9544de8641142e 0x2eac5bc8503001a 0x111c35c845f00ce) (w 0x11b2046c8050c96 0x2463e687f70a5a 0xf3a04ccb0f0961 0x264048805d011a)) (q (w 0x26e00180730922 0x26c5ae851716f1 0x1f3404887f708be 0xc24880730132) (w 0x17602e84470d72 0x243c2bc8127116d 0x174039c8f31192 0x161450b405d8006))))) (q (q (q (q (w 0x1ae45dd861f0d0e 0x2462c3860b0bda 0xd2445282f11171 0x198c01782230646) (w 0x15444d0882f0922 0x1f643fb892d0dae 0x1dc11840998f9a 0x26e35c865f11b6)) (q (w 0x236445b87c71145 0x1f3c4d78099007a 0x167404886290136 0x17424885c90006) (w 0x2eec0a98032807b 0x1a4c34885170bf6 0xce02e88050c92 0x111c021819f0c71))) (q (q (w 0x197c1e7849f11b6 0x22ec0e788bc8133 0x17ec03e409b8626 0x285c057809b02ba) (w 0x2db4511861f0d0e 0x261c3fb8033060a 0x124401e80990f9a 0x193432580030d72)) (q (w 0xce02e85ed100a 0x1ae422f80af172d 0x1f6402864b0bda 0xce02e80330ef1) (w 0x1d434381ff03d1 0x17b435c845f0822 0x1a4c28b81530137 0x18a43e687f70e96)))) (q (q (q (w 0xcc3bc87cf105e 0x1ae4001803d0132 0xce02e84910bda 0x69201eca430f49) (w 0x15c35c84110fde 0x182c2c380910bbe 0x18202bc5ed0d72 0x1a442fd8bbb0c3e)) (q (w 0x1f343ec87f70dae 0x201432485ed0d72 0x24dc296806680bb 0x6742d685fb091a) (w 0x11343c187411642 0x201432586490892 0xd44248833304ba 0x4f41d284290006))) (q (q (w 0x3e40e840618066 0x174c05984df09f2 0x1804301823b03b6 0x26ec29680490246) (w 0x246226808f02ea 0x2b140ef87190e11 0x1f1c56682d30152 0xbc441d867105f2)) (q (w 0x1ca404883330922 0x1c343a087350e9e 0x11343c186ef0c8e 0x1840478175074a) (w 0x10a400183510b3a 0xcc224813d0762 0x24dc296808c80c3 0x974214844d067a))))))))) (q (q (q (q (q (q (q (w 0xd4419985b907da 0xcc1d2813d0006 0x2e2a046c03308f6 0x1134024833d0a2e) (w 0x126404680150d72 0x4f4224806108f6 0xcc1d8800306a2 0xe142fd815c8093)) (q (w 0x18629681cf0d32 0x1bcc3c187e70efe 0x17b435c807d089e 0x2362bb833304ba) (w 0x26c0eb85130f89 0x2a24324874d05a6 0x17b435c845f0822 0x5d41d2833304ba))) (q (q (w 0x1c3c3f38060811f 0x23c22781810de6 0x15dc046817505e2 0xd4435c805708f6) (w 0xccc12e85ed0006 0x4f42148049074a 0x13427340338066 0x133433e81071646)) (q (w 0x2014325806708be 0x1a1c0318a168093 0x12344dc8049009b 0x9bc35c845f00ce) (w 0x236402864b0c92 0x197c44b807711b5 0x54c3f386d10b82 0x26e40db860e80ef)))) (q (q (q (w 0x1dc18287a3011f 0x192400188ab056e 0xaea048c08d100a 0x144050c2a701ae) (w 0x192404740ad84de 0xfc0fb408f900a 0x1f3c3e687f70a72 0x157c2968b0f04c6)) (q (w 0x15e418a844f0ffe 0x2a4c01fc4190b82 0x9bc05082c7011e 0x23404880ad060a) (w 0x23c194848c811b 0x23e40286491372 0x17ec4dc864900dd 0x17045be8517112e))) (q (q (w 0x22ac1868129106e 0x1be35c8003119a 0x26e42d885890741 0x214223862b0c6a) (w 0x6dc22f86b90d02 0x123410481dc810b 0x192432589b90b5e 0x21622f81b7010a)) (q (w 0x2462e082770abd 0xaec048857916cd 0x117c01e808500de 0x1da037c6b9011a) (w 0x2334455830d056e 0x3bc4b240778006 0xa92048c2a7056e 0x7f42af80cb04b6))))) (q (q (q (q (w 0xc1459f85790a5a 0x2460db809100a2 0x144186803f114d 0x23403b80910576) (w 0xd2a01fc03300de 0x22016c693005a 0x1a345dc829b15b2 0xf443d6406f8c02)) (q (w 0x1bc2af407789ca 0x1a3c531881f1162 0xc5403b85170876 0x236c0168305062e) (w 0x140c313402d8f4e 0x1ba45bc863904aa 0x261c36b802c80df 0x2643e687d90fee))) (q (q (w 0x11140378beb088a 0x140c06f800c805b 0x2014325806716f2 0x1243438a17088a) (w 0x1be22f86b904de 0xbbc137802d14bd 0x19c3438a1700c6 0x2014137864b0092)) (q (w 0xfc01986b90006 0x4a45be402d88be 0x23344558b77061a 0xeb456689c28093) (w 0x139c0f480f3061a 0x6541ef40678432 0x1334095813109d2 0x1e403a8aeb0032)))) (q (q (q (w 0x2d7428b80670c96 0x1f3c3e6874b0fee 0x6635c845f007a 0x12400c84a517d9) (w 0x66016803f0006 0x11cc0fc83770041 0x86277861f008a 0xb622784f91521)) (q (w 0x14e418a88750235 0x16d4028852d14e2 0x261c4b3826104c6 0x1f344bb87670f06) (w 0x113c3d38bed0f9e 0xe9c16384a512e2 0xfc00c8a5f11c2 0x14b408740458006))) (q (q (w 0x2a04459838b094a 0xa9c15b85010576 0xc4708a5f008a 0xcc1378019007e) (w 0x1f3c5588654808b 0x129422787a717da 0xfc0018a5f12e2 0xca00cc0450032)) (q (w 0x642c180190082 0x26bc15787828033 0xc25f87a2807f 0x16840ae88da808b) (w 0x285c222857302da 0x11452f40498d0e 0xb32028c003008b 0x117c273868701e6)))))) (q (q (q (q (q (w 0x1ae425f823080cf 0x8a203bc0330032 0x1a1c50b8063057a 0xbdc02e8021060a) (w 0x1ae428088b115f6 0x1f422785ed04de 0x261c3e7897700a2 0x1762da8bed0f9a)) (q (w 0x145c2fd8acb00cd 0x7a41868837075a 0x117c20880750c92 0x2e4a031c5ed0d72) (w 0x22c436286910446 0x82033cb5b11a6 0x229c2088afb05ee 0x113c4bb86b903d2))) (q (q (w 0xbc40f289888043 0x84186897104be 0x21c4e082d10e42 0x1b5c031820500ce) (w 0x1f644d7874b0fee 0x17245f687cf0f9a 0x6403b805d00a2 0xc02440218066)) (q (w 0x1262f6849f0d72 0x187c33f81ef0175 0x9bc324804900a3 0x642f68033100a) (w 0x1d2c3fb80628093 0x26202ec7cf0f9a 0x174031c971056e 0x1762f686b90006)))) (q (q (q (w 0x1b5c10285b500cd 0x17243e687d90fee 0x8403b804900ba 0x1ae400180630032) (w 0x1de400c80770bda 0x27842b640198032 0x111c2078171001a 0x23c1f685c3070a)) (q (w 0x9bc1d880150d72 0x86402867d0c92 0x25dc3c182830b35 0x8402640498f42) (w 0x5401986b9011e 0x8600c813d0762 0x13623d806f0679 0xfb40eb82c5064d))) (q (q (w 0x1242dc8bbd06e6 0xe1422783b10f5e 0x17601483510b6e 0xa944aa81850299) (w 0x68434c80cb060a 0x19f402e877f0fca 0x9bc1d880150d72 0x14b41998449100a)) (q (w 0x1240e385d480bb 0x1a1c50b86cf0f5e 0x16dc1c2844700ba 0xec400a80290d72) (w 0xd4422783330892 0x8423d8499009a 0x6409e80030066 0x1762bc8aa68043))))) (q (q (q (q (w 0x2142268aa707d9 0xccc00183510066 0x1ae401e80190892 0x5d409e83b1002a) (w 0x64199403d8032 0x24dc00883ec80c7 0xc342bc805d042e 0xcc296825f027a)) (q (w 0xc1a8844f027a 0xec401e80630032 0x4600c802102ea 0x145c07983c309d1) (w 0x1ec449b8acd0baa 0xc34544844d0e9a 0xccc12f847b0afe 0xec424c80150052))) (q (q (w 0x1f943d7809e807b 0x1a6427c826b04da 0xa44dd8017126e 0x113c1d8857f061a) (w 0x126401e80178a5a 0x840ba801108f6 0x6409e800306a2 0x123426686388023)) (q (w 0x111c2b9816d02de 0xd4435c84a3070a 0xec400a8003093e 0x860088019027a) (w 0xd4401e804d02e9 0x5bc07b403d8006 0x111c2b585730112 0xd4435c84a3070a)))) (q (q (q (w 0x127c1d880150006 0x4f4010803d0022 0x5d2008c0330032 0x126401e8011002e) (w 0x4f4019802108f6 0x46001801906a2 0x5742d084c300d1 0x1a1c50b8445067a)) (q (w 0x17b402b847b0d72 0x442f68050802b 0x2014324803304de 0x5600c8011002a) (w 0x104428986490f89 0x75c030845f0136 0x1f9c55882d30efe 0x1ae4544844d0e9a))) (q (q (w 0xc3423d85770bda 0xccc0ba82f104be 0xd440088057002a 0x460018019027a) (w 0x28a00acba31531 0xdd40a2849506f6 0x5e1e2835109e2 0x5aa00cc5070321)) (q (w 0x1b5c0d5811f0502 0x1f641308977135e 0x22bc1b7855f0f9e 0x1a3414d871109c6) (w 0x23ac40d86030d86 0xc38b805b0af2 0x8600885350a66 0xddc05e84ff098d))))))) (q (q (q (q (q (q (w 0x9643c880090356 0xc5409282130536 0x1ebc3fb8691060a 0x96c1308977135e) (w 0xdbc2af87cf0f9a 0x206c01084e3115e 0xc38b857911d6 0x8600885350a66)) (q (w 0x842718b910abd 0x442bc800311d6 0x8629180111202 0xce2da87df1185) (w 0xdba010c52d0041 0x30c15887e70da2 0x2940dc403d9182 0x261c3318321009b))) (q (q (w 0x1f3c3e687830fee 0xa3c008800311d6 0x15e271836e80a3 0xc02d871700a2) (w 0x15e430086030022 0x44010803d1202 0x1b4402b403d8006 0xc01e868f0fce)) (q (w 0x197a01ec0210022 0x27443f386d106ea 0x6dc5a640518562 0xc1413785c1112e) (w 0x1fdc41b89b7119a 0x4402888bd0f9a 0x138c32f40518006 0x84008805b00a2)))) (q (q (q (w 0x1343c14051807a 0x18045cc8097009b 0x1a3c19d89d10dd6 0x1f344c387f70af2) (w 0x1f343fb88c50f9e 0x16e27189c680af 0x34a02bc00300ae 0xa3c04b855f014a)) (q (w 0x84c38084e30af2 0x1a3c19d86eb0c02 0x1763e687f7130e 0x227c0db866d0cc9) (w 0xe2c2df88e30b82 0x2d145e08a8b0196 0x261c3fb800300ba 0x12bc01080110f9a))) (q (q (w 0x8401e805100ae 0xf6028803d00b6 0x4ba028ca190f99 0x14652f80510066) (w 0x15e4808a6311fd 0x261c123844d0099 0x180453186eb0676 0x1f3c14787f70d1e)) (q (w 0x1443d387530f9a 0x297c3e687f700ae 0xc0088021007a 0x4bc2578bec8043) (w 0x440018a5f0042 0xf745764021807a 0x1ca01ec76708ea 0x8402080030042))))) (q (q (q (q (w 0x86a010c0210b06 0x1dc439a8151152e 0x1e0c37787550fca 0x10a41d2849104ba) (w 0x11fa020c333027a 0x146010804d8022 0x72436380930e39 0x6b4238801f0232)) (q (w 0xad412681d90016 0x1eac38d85c7043e 0x16ec176849d0eca 0x740128009000e) (w 0x2a5c131837706f6 0x1ebc3c18afb0092 0xe1c4dd8977135e 0x1252003c3c50fa2))) (q (q (w 0x180433b83ed0b86 0x1a3c19d838b0bf6 0x1dfc3f2866b1516 0xccc0208387000e) (w 0xc1a88011078a 0x44000859d027a 0x14401084490762 0x840018351089a)) (q (w 0x1e001801106ea 0x17541ca817d0485 0x1ebc54b8a8b177a 0x1f9c3f286611396) (w 0x2544a38397014a 0xf144dd847f0332 0x44001800106a2 0x126423d84490762)))) (q (q (q (w 0x26010813d000e 0xd4400486450331 0x11ec1d880110006 0xdd4010813d000e) (w 0xf72003c0110006 0x11d43848aed0afa 0x198413387670f36 0x13ec3f387e50fd6)) (q (w 0x26ec21483a50d26 0x13c4227813d0a3a 0xcec30080168013 0xf1428e86eb0d1e) (w 0x1d9c12487848017 0x1f9c3f2866115fa 0x51454581890016 0x14744dd859d0666))) (q (q (w 0xa3c278844f027a 0x441e283510012 0x76402340098006 0x15541bb807102fa) (w 0x11cc2318bbd0afa 0x19843d7879b152e 0x1f943f5820f014e 0xcdc2db807f0fce)) (q (w 0x26ec23d849904f2 0x13c4227851d0762 0xec422480010012 0xc1a88007027a) (w 0xdd40088021078a 0x22f2003c0110006 0xf2004c8eb109e 0x197a005c44f12ee)))))) (q (q (q (q (q (w 0x1e5c3e785570686 0x914102899d0016 0x5e278851d1316 0xf9a00ec79b0af9) (w 0xcc15882650276 0x7e2da88c311a6 0xb9c4d185090055 0x1ac0e684c5142e)) (q (w 0xf5c108805f0532 0x17b430585870bba 0x26144574021800e 0x2e4c452402591a2) (w 0x1b1411682231172 0x138c2a880250dd6 0x75c0108629105e 0x167430585870bbe))) (q (q (w 0x1d2c00385ed0b92 0x1f3449687f70f9e 0x138c32f87d90dae 0x7bc0f140218022) (w 0x141c03281cd142e 0x844035802b0a12 0x1a4434985fb0a2e 0x1f343fb806d0bda)) (q (w 0x1c01084e30cbe 0x12c400f812e804b 0xc01080250c52 0x1de400385c90022) (w 0x440018375000e 0x22f425788c0803f 0x9628480648043 0x5da00cc01909ce)))) (q (q (q (w 0x3403283d90a12 0xbac03c832903de 0x9bc50b807b05ce 0x204403c400d8636) (w 0xae28383d7015e 0x362f6805f001a 0x297c019c4bf00a5 0x340088003119a)) (q (w 0x4ba01ec007003e 0x1c00688d10066 0x28ea020c01f0022 0x1e45ab803b0716) (w 0x8440f481091286 0x342f6860b0066 0xbc401b88368077 0x1fdc01d88b111a6))) (q (q (w 0x1f3c3e689af0e96 0x4400184e30cbe 0x12bc003801f001a 0xde2da803d0082) (w 0xc34271803b0ca9 0x340088003006e 0x1c3bc8007003e 0x1ed201bc04d003f)) (q (w 0x6427081ef07b6 0x662f6805f142e 0x19340f780250d11 0x9650b82e705d2) (w 0x268c0f881e31625 0x1ec03c8019004a 0x1c2f6805f142e 0x6600385ed0056))))) (q (q (q (q (w 0x54452c80590e49 0x1b5c113874314ba 0x1fb40eb87390e96 0x1a4c02a87e70fca) (w 0xdc00c817505e2 0xe94199849104ba 0x1c2f685c90852 0x7c0018351027a)) (q (w 0x3401981748033 0xa142298b5e804b 0x1d2c36b801502a2 0xfc33087390de6) (w 0x15dc3f387e50fda 0x1724012847b0d26 0x97c09e830d078a 0x56006817505e2))) (q (q (w 0x11ec34985770265 0x5415a83ed097e 0xc34199825f006e 0xd4400c800d02ea) (w 0x44001801f027a 0x1f7c097400d800e 0x13c420a8412802b 0x24061844f0b6a)) (q (w 0x2632f87cd0fee 0x2200ac0150961 0x12442e4852d06ea 0x2b4c26b40098ef2) (w 0xe1c3b3857507e2 0x1474278844f0fca 0xd441d28333109e 0xc00483c5027a)))) (q (q (q (w 0x3400385ed0022 0x1fdc00b84128013 0x147422787cd082a 0x14e4017401789e2) (w 0x1a3c19d85c90b3a 0x14b409787cd0fee 0x197c3e687f7040a 0x11200cc8eb09c6)) (q (w 0x1fdc51985c9002e 0x138c00c865f0f9a 0x44004800d000e 0x1b7400540178006) (w 0x113c239837715f6 0x5c3bc400b92ee 0x440018375000e 0x8142db8412802f))) (q (q (w 0x147412487710fee 0x2a00cc4f1089e 0x20a005c977155e 0xbdc3b8801b0686) (w 0x8fc1a281a3009e 0x1e5c4ec85570aaa 0xcec349800b0eaa 0x13c4227851d040a)) (w 0x1b858e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,128657893818477),(1,213),(2,58487999433599539089599739758186430468),(3,2081002),(4,2080950),(5,69287916054599956670046792284499066884),(6,2080858),(7,4464553466985208807474),(8,2080993),(9,9445881510652896944314),(10,13872987494503408410679),(11,2080889),(12,4685950429615148933193),(13,519982530970178820120350178137884896698372),(14,15827743314440335564831),(16,8265096208206560698422),(17,9445881510652963971259),(19,1035927977973948467),(20,15704457325),(22,12544195846072802123805),(24,2089195),(26,2089012),(28,1414180314733256735),(37,17114603707),(41,139653010489403),(56,24483625881584896529629188),(69,1148544913673625768),(78,215509514051639),(79,60150000970799032473778193407108415506),(84,11363464596172608692259),(85,145657137991884338798340874955976585134084),(91,63475763668198435427893396),(95,258939178791408028398487701031633299932517180415131671),(115,38094199978327063972382300497576215271692579258372),(118,17114652862),(126,140203236532414),(127,264946674236677399775751061508),(130,1747438439814627332),(150,17114603703),(158,17046683768),(160,1540284404982284310),(172,1769956437951479812),(175,122608902586519),(186,12483231802),(189,1153061708312830135),(196,103366773562278190124826643),(201,140754603065503),(205,15436021859),(207,8818579613908676976776),(212,11437445227251558137903),(217,11274756136),(220,2877935295169348952082),(223,860287595661549730),(272,242663753787876050948525039647),(278,11437481256048577101871),(283,60149798141751235799932432834730622980),(288,1148546562873843895),(292,1531277205727518793),(293,1148548761964232878),(297,102262634881075),(300,213860246470686),(351,1540297599524495382),(364,2089050),(379,1531273906991308877),(392,3615931166055868063766),(409,983092),(424,14228062292),(426,1540282755513360451),(442,15034122329),(450,13422755912),(466,12214796342),(468,102762089251004096147169351),(469,1148544913673502889),(472,15704457322),(482,15033368672),(487,15436415097),(500,117579473290159948114051094),(502,11275272232),(503,23576857594774246886965252),(506,3800452668132581613635),(542,123160269275294),(548,15704457315),(561,13355929156956256428111),(564,127008761438399),(573,15436021862),(575,15033368671),(576,126038338654803130382508082),(580,140203236188329),(584,1491001),(589,17114579127),(600,15436775508),(603,1540292101362303055),(607,129208119910569),(625,991289),(656,29621708116834920140546068),(660,579412160151325373726915493926),(661,1540287703517167695),(689,17114603727),(702,12986944727089064615967),(738,11363464597822077575204),(762,8486475165788941131945),(767,25691961333322777606135827),(803,237501088940082),(852,14228111443),(886,233103042428978),(887,227055728476210),(902,235302065684530),(916,3514715),(926,3547445),(929,1387141674270367780),(947,3416411),(960,17114652894),(961,229254751731762),(973,3514721),(979,15705358435),(980,15034212527),(985,3481963),(990,1153061707843240104),(1136,15436677241),(1170,1585320401255964752),(1171,106664910143639),(1203,1531273906991308805),(1211,3416405),(1212,1866199586675567109017255218135060),(1219,3383639),(1245,983045),(1268,767594763966490349742003249202),(1277,9408879933364098293918),(1281,1153061706299465897),(1285,127007486189734),(1305,1720444883154198587),(1327,126458065264724),(1345,13423149177),(1346,140752455327920),(1348,231453775011890),(1366,1540297599524495430),(1394,29622077177831479294066738),(1398,12765570287955625025562),(1480,123157785346099)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2109203 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1f943f5801d0015 0x1474163826f0036 0x66c3c1400b89e2 0x28cc12f84bf0fca) (w 0x64005817500a6 0xccc1e289bb0b92 0xdd41a8844f027a 0x1c0068009002e)) (q (w 0x2fa003c0030022 0xafc49283550752 0x13c42398519155a 0x8c07e40098afa) (w 0x22c541400b8d5a 0x36003800b0756 0x17d412580810669 0x130c2238a03033e))) (q (q (w 0x12c1e788e10086 0x3600680070d5a 0x32008c563000d 0xfba006c007025a) (w 0x27c0cb822d096e 0x2f417b85c50152 0x1dfc3b887350f66 0x1bb411085210e82)) (q (w 0x14a42ff87830dde 0xe9412e844f1376 0xbc40ba83b10892 0x3f4005830502ea) (w 0xb640018351006a 0x5e0068491000e 0x660cb82fb0e85 0xa4c26f81a701fd)))) (q (q (q (w 0x2740a180cd0296 0x4140ac83e904b2 0xb417b84630032 0x1cd439487b30352) (w 0x1c3437687410ee2 0x5c23d84810dde 0xc1a8844f1376 0xd41d2825d0922)) (q (w 0x341d884490052 0x2aa00bc00705b2 0xc44290848f08de 0xe9412e844f1376) (w 0x2c182817505e2 0x1c01a82d901fa 0x2e248800306a2 0x127c00884470be9))) (q (q (w 0x16dc1c285b907da 0x112400b800b08f6 0x1c018800d0762 0xe401682368017) (w 0x1bbc3a687b10ee2 0x97c22789bb1512 0x1c096800a801b 0x15e412e800e8017)) (q (w 0x2302007c8ef117a 0x261c3cd825d0012 0x1f5c4bb87670f06 0xb6432f87cf0f9a) (w 0x1aa42ce84e3006a 0x2600180070d16 0x15d407684690f01 0x1a2c354800f0012))))) (q (q (q (q (w 0x1c01a800b09c6 0x2c00183750006 0x1e9c01387828013 0x1aa4271865f0f9e) (w 0xc34580350012 0x1f3c00a400f800e 0x97400487a70f06 0xc005800f0042)) (q (w 0x12c2007c007006a 0xc004800f089e 0x1c018800705b2 0x5ec0098a828013) (w 0x2c35586130912 0x297c007c0070012 0xfd407340118006 0x98c46984f10492))) (q (q (w 0x145c3c1825f1722 0xc424d87a70482 0xb640168967089e 0x24003803512ee) (w 0x197c3e689870f9e 0x4400584e3001e 0x26005800306ea 0x3e05e82fd12f1)) (q (w 0x2a141dd81cb037d 0x57c49384211416 0x162405b87a9087a 0x27ec32786510b16) (w 0xe141b980b901e6 0x924239847515da 0x13c422789770ece 0x4616c8517078a)))) (q (q (q (w 0x97421e842b13d1 0x2c3c08035074a 0xc1430986ab0326 0x4e003800901da) (w 0x10cc00984890f79 0x443a087970aaa 0x184c3c081930a2e 0xd4427886ab01da)) (q (w 0x2c00483c50006 0x6ca008c00705b2 0x4424882b50912 0x1202008c007006a) (w 0x4e23d83a504ba 0x4c12082530901 0x2c01a82d90006 0xc41d8801108f6))) (q (q (w 0x12009c009000e 0xdf4231801900e2 0x3c57287b30e7a 0x9740d486ed0c8e) (w 0x16dc2bb89bb074a 0x1623d84f1089e 0xbc4006822f0155 0x5040ba81b904be)) (q (w 0x11fc120852b0312 0x113c4dd8035051e 0x4423d857709e2 0x1dfc01883b10002) (w 0xb6400987970afa 0xf140018351000e 0x12006c00b0012 0x1d043cb800d0922)))))) (q (w 0xc400083b10026 0x1c01a82d90022 0x241e2800306a2 0xc00583750016) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  intro h32 h43 h50 h52 h58 h59 h61 h64 h76 h90 h107 h114 h120 h123 h125 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2109203 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3906,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u6 Z1074 6),(R u70 Z1949 70),Z2820⟩,⟨⟨(R u71 Z312 71),Z4003,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1275,Z2162,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R Z604 u5 5),Z4142,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u126 Z1517 126),(R Z2354 u62 62),Z3427⟩,⟨(R u65 Z821 65),Z1721,(R u57 Z2502 57),Z3719⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3928,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1118 7),(R u71 Z1993 71),Z2847⟩,⟨⟨(R u1 Z377 1),Z4045,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1372 u123 123),(R u43 Z2224 43),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u6 Z650 6),Z1550,(R u43 Z2387 43),Z3519⟩,⟨Z903,(R Z1794 u107 107),(R u52 Z2601 52),Z3776⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3951,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u71 Z1155 71),(R u120 Z2045 120),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R Z443 u12 12),Z4069,(R Z443 u12 12),(R Z443 u12 12)⟩,(R u76 Z1411 76),Z2266,Z3319⟩,⟨(R u7 Z695 7),(R u32 Z1590 32),Z2422,Z3574⟩,⟨Z951,(R Z1851 u116 116),(R u52 (R u50 Z2662 50) 52),Z3835⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3978,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1225 57),(R u121 Z2098 121),Z3097⟩,⟨⟨(R u76 Z563 76),Z4107,(R u76 Z563 76),(R u76 Z563 76)⟩,Z1460,Z2303,Z3375⟩,⟨(R u71 Z732 71),(R u65 Z1673 65),Z2464,Z3651⟩,⟨Z1022,(R Z1903 u69 69),(R Z2750 u125 125),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3910,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1089 70),Z1958,(R Z2829 u56 56)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4010,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1293 u58 58),Z2167,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z618,Z4155,Z618,Z618⟩,(R u32 Z1536 32),(R u126 Z2365 126),Z3445⟩,⟨(R u65 Z835 65),(R Z1744 u114 114),(R u121 Z2528 121),Z3737⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3934,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1126 7),(R u71 Z2000 71),(R u120 Z2887 120)⟩,⟨⟨Z391,(R Z4051 u90 90),Z391,Z391⟩,(R u32 Z1376 32),(R u43 Z2229 43),(R u126 Z3291 126)⟩,⟨(R u70 Z664 70),Z1572,Z2392,Z3531⟩,⟨Z916,Z1800,Z2636,Z3789⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3957,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1164,Z2059,(R u121 Z2932 121)⟩,⟨⟨(R Z472 u90 90),Z4076,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1431,(R Z2270 u107 107),Z3325⟩,⟨(R u7 Z703 7),(R (R u32 Z1609 32) u64 64),(R Z2431 u107 107),Z3589⟩,⟨Z972,Z1866,Z2700,Z3841⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3984 u90 90),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1232 57),(R Z2112 u107 107),(R (R Z3102 u116 116) u123 123)⟩,⟨⟨(R u76 Z574 76),Z4114,(R u76 Z574 76),(R u76 Z574 76)⟩,(R Z1478 u125 125),(R Z2326 u125 125),Z3384⟩,⟨(R u32 Z755 32),(R u65 Z1681 65),Z2481,Z3689⟩,⟨Z1034,(R u6 Z1912 6),(R u50 Z2759 50),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1097 70),(R u7 Z1971 7),(R u120 Z2836 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4033,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1339,(R u43 Z2183 43),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z628 u69 69),Z4166,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1540 32),(R u126 Z2372 126),Z3469⟩,⟨Z856,(R u43 Z1754 43),(R u50 Z2547 50),Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3941,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1139 71),Z2005,(R u120 Z2894 120)⟩,⟨⟨(R u65 Z405 65),(R Z4057 u90 90),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1382 32),Z2237,Z3296⟩,⟨(R u70 Z673 70),Z1578,Z2398,Z3548⟩,⟨Z928,Z1830,(R (R Z2645 u116 116) u123 123),Z3805⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3963,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1190,(R u57 Z2072 57),(R u121 Z2943 121)⟩,⟨⟨(R u43 Z493 43),Z4082,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1445,Z2283,Z3333⟩,⟨(R u71 Z717 71),(R (R u32 Z1613 32) u64 64),Z2439,Z3613⟩,⟨(R Z1001 u116 116),Z1880,Z2712,Z3860⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3988,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1257 121),Z2135,(R u126 Z3196 126)⟩,⟨⟨(R u76 Z579 76),Z4120,(R u76 Z579 76),(R u76 Z579 76)⟩,(R u32 Z1482 32),Z2330,Z3390⟩,⟨(R Z789 u96 96),Z1687,Z2486,Z3707⟩,⟨Z1045,(R u6 Z1923 6),(R u120 Z2783 120),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3922,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1103 70),(R u7 Z1978 7),(R u120 Z2840 120)⟩,⟨⟨Z368,Z4039,Z368,Z368⟩,Z1349,(R (R u43 Z2194 43) u59 59),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u6 Z638 6),Z1545,(R u43 Z2383 43),Z3501⟩,⟨Z872,Z1769,(R u50 Z2560 50),Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3947 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1148 71),(R Z2034 u56 56),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z421,Z4063,Z421,Z421⟩,Z1390,(R u76 Z2262 76),(R u126 (R u120 Z3304 120) 126)⟩,⟨Z686,(R Z1583 u96 96),Z2411,Z3566⟩,⟨Z937,Z1847,(R u52 (R u50 Z2651 50) 52),Z3824⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3970,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1210 u96 96),(R u57 (R u43 Z2080 43) 57),(R u121 Z2975 121)⟩,⟨⟨(R u76 Z506 76),Z4089,(R u76 Z506 76),(R u76 Z506 76)⟩,(R Z1453 u61 61),(R Z2299 u61 61),Z3341⟩,⟨(R u71 Z726 71),(R u1 Z1650 1),(R Z2459 u64 64),Z3619⟩,⟨Z1008,Z1892,(R Z2725 u61 61),Z3864⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3997,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1263 u90 90),(R Z2142 u58 58),(R u126 Z3200 126)⟩,⟨⟨Z596,Z4135,Z596,Z596⟩,Z1487,Z2336,Z3417⟩,⟨(R u1 Z804 1),Z1704,(R u57 (R u50 Z2493 50) 57),Z3713⟩,⟨Z1057,(R u70 Z1941 70),(R u126 (R u120 Z2794 120) 126),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3907 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1076 6),(R u70 Z1950 70),Z2821⟩,⟨⟨(R u71 Z313 71),Z4004,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1277,Z2164,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨(R Z606 u5 5),Z4144,(R Z606 u5 5),(R Z606 u5 5)⟩,(R (R Z1528 u90 90) u96 96),(R u126 Z2358 126),Z3430⟩,⟨(R u65 Z824 65),Z1724,(R u57 Z2503 57),Z3722⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3929,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1120 7),(R u71 Z1994 71),Z2849⟩,⟨⟨(R u1 Z379 1),Z4047,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1373 u123 123),(R u43 Z2225 43),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u6 Z653 6),Z1552,(R u43 Z2388 43),Z3521⟩,⟨Z907,(R Z1796 u107 107),Z2606,Z3778⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3952,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u71 Z1156 71),(R u120 Z2049 120),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u76 Z451 76),Z4071,(R u76 Z451 76),(R u76 Z451 76)⟩,(R u76 Z1421 76),(R u76 Z2267 76),Z3320⟩,⟨(R u7 Z697 7),(R u32 Z1593 32),Z2424,Z3575⟩,⟨Z952,Z1852,(R u52 (R u50 Z2663 50) 52),Z3837⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3981,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1226 57),(R u121 Z2100 121),(R (R Z3099 u116 116) u123 123)⟩,⟨⟨(R u76 Z568 76),Z4108,(R u76 Z568 76),(R u76 Z568 76)⟩,Z1462,Z2304,Z3376⟩,⟨Z735,(R u65 Z1675 65),Z2468,Z3663⟩,⟨(R Z1025 u5 5),(R Z1904 u69 69),(R Z2751 u125 125),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3911,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1091 70),(R u7 Z1965 7),(R u120 Z2833 120)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4013,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1294 u58 58),Z2168,Z3211⟩,⟨⟨Z622,Z4157,Z622,Z622⟩,(R u32 Z1537 32),(R u126 Z2367 126),Z3446⟩,⟨Z840,Z1746,(R u121 Z2529 121),Z3739⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3937,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1127 7),(R u71 Z2002 71),(R u120 Z2888 120)⟩,⟨⟨(R u65 Z396 65),(R Z4052 u90 90),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1377,(R u43 Z2231 43),(R u126 (R u120 Z3292 120) 126)⟩,⟨(R u70 Z667 70),Z1573,(R u43 Z2393 43),Z3545⟩,⟨Z921,Z1804,(R (R Z2641 u116 116) u123 123),Z3800⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3958,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1168 32),Z2064,(R u121 Z2933 121)⟩,⟨⟨Z474,Z4078,Z474,Z474⟩,Z1434,Z2276,Z3327⟩,⟨(R u7 Z704 7),(R (R u32 Z1610 32) u64 64),(R Z2433 u107 107),Z3591⟩,⟨Z983,Z1869,Z2703,Z3854⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3985,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1234 57),Z2117,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u76 Z575 76),Z4115,(R u76 Z575 76),(R u76 Z575 76)⟩,(R Z1479 u125 125),(R Z2327 u125 125),Z3385⟩,⟨(R Z761 u12 12),(R u65 Z1682 65),Z2482,Z3690⟩,⟨Z1035,(R u6 Z1918 6),(R u50 Z2760 50),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3917,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1099 70),(R u7 Z1974 7),(R u120 Z2837 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4034,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1344 u59 59),(R u43 Z2188 43),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z631 u69 69),(R u32 Z1541 32),(R u126 Z2374 126),Z3470⟩,⟨(R u50 Z858 50),(R u43 Z1757 43),(R u50 Z2551 50),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3942,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1142 71),Z2011,(R u120 Z2899 120)⟩,⟨⟨(R u65 Z408 65),(R Z4058 u90 90),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1384,Z2240,(R u120 Z3298 120)⟩,⟨(R u70 Z674 70),Z1579,(R u43 Z2399 43),Z3550⟩,⟨Z929,Z1836,(R Z2646 u123 123),Z3806⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3964,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u120 Z1193 120),(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨⟨(R Z495 u12 12),Z4084,(R Z495 u12 12),(R Z495 u12 12)⟩,(R Z1450 u61 61),Z2285,Z3335⟩,⟨(R u71 Z720 71),Z1640,Z2442,Z3614⟩,⟨(R Z1002 u116 116),Z1883,Z2716,Z3861⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3991,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1258 121),(R Z2138 u58 58),(R u126 Z3197 126)⟩,⟨⟨Z580,Z4122,Z580,Z580⟩,(R u32 Z1483 32),Z2331,Z3410⟩,⟨Z792,Z1693,Z2487,Z3708⟩,⟨Z1048,(R u70 Z1935 70),(R u126 Z2787 126),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3923,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1110,Z1979,(R u120 Z2841 120)⟩,⟨⟨(R u1 Z370 1),Z4040,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1360,(R (R u43 Z2195 43) u59 59),Z3247⟩,⟨(R u6 Z642 6),Z1546,Z2384,Z3505⟩,⟨(R (R Z896 u90 90) u114 114),Z1775,(R (R u50 Z2566 50) u58 58),Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3948 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1150 71),Z2038,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z431,Z4065,Z431,Z431⟩,(R u32 Z1393 32),Z2263,(R u120 Z3307 120)⟩,⟨(R u7 Z688 7),(R Z1584 u96 96),Z2412,Z3569⟩,⟨Z939,(R Z1848 u116 116),(R u52 Z2655 52),Z3825⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3973,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1216,(R u57 Z2081 57),(R u126 (R u121 Z2978 121) 126)⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,(R Z1454 u61 61),(R Z2300 u61 61),Z3351⟩,⟨(R u71 Z727 71),(R u1 Z1653 1),(R Z2460 u64 64),Z3620⟩,⟨Z1013,Z1895,(R Z2726 u61 61),Z3866⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3998,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1271,Z2150,(R u126 Z3201 126)⟩,⟨⟨Z599,Z4137,Z599,Z599⟩,(R u32 Z1492 32),Z2340,Z3418⟩,⟨(R u1 Z806 1),(R u50 Z1707 50),(R u57 (R u50 Z2496 50) 57),Z3715⟩,⟨(R u6 Z1060 6),(R u70 Z1944 70),Z2806,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3908 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1079,(R u70 Z1951 70),Z2823⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4006,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1291 u58 58),Z2165,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z607,Z4146,Z607,Z607⟩,Z1534,(R u126 Z2361 126),Z3441⟩,⟨(R u65 Z830 65),Z1730,(R u57 Z2505 57),Z3733⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3930,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1122 7),(R u71 Z1997 71),Z2850⟩,⟨⟨(R u1 Z382 1),(R Z4048 u90 90),(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1374 u123 123),(R u43 Z2226 43),(R Z3262 u123 123)⟩,⟨Z656,Z1553,(R u43 Z2389 43),Z3522⟩,⟨Z909,(R Z1798 u107 107),(R Z2620 u59 59),Z3780⟩⟩,⟨⟨⟨Z190,Z3955,Z190,Z190⟩,Z1158,(R u120 Z2051 120),(R u57 Z2928 57)⟩,⟨⟨Z454,Z4072,Z454,Z454⟩,(R (R Z1423 u90 90) u96 96),(R u76 Z2268 76),Z3321⟩,⟨(R u7 Z700 7),(R u32 Z1595 32),(R Z2429 u107 107),Z3578⟩,⟨(R u52 Z958 52),Z1860,(R u52 Z2667 52),Z3839⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3982,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1229 57),(R u121 Z2107 121),(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R u76 Z569 76),Z4110,(R u76 Z569 76),(R u76 Z569 76)⟩,(R Z1476 u125 125),(R Z2323 u125 125),Z3378⟩,⟨Z739,(R u65 Z1676 65),Z2472,Z3665⟩,⟨(R Z1027 u5 5),Z1905,(R Z2752 u125 125),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3912,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1093 70),(R u7 Z1967 7),(R u120 Z2834 120)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4014,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1295 u58 58),Z2169,Z3231⟩,⟨⟨Z625,Z4159,Z625,Z625⟩,(R u32 Z1538 32),(R u126 Z2369 126),Z3452⟩,⟨Z845,(R u43 Z1748 43),(R u121 Z2531 121),Z3741⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3938,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1129 7),(R u71 Z2003 71),(R u120 Z2889 120)⟩,⟨⟨(R u65 Z399 65),(R Z4054 u90 90),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1379,Z2234,(R u126 Z3293 126)⟩,⟨(R u70 Z668 70),Z1575,(R u43 Z2394 43),Z3546⟩,⟨Z924,(R u52 Z1805 52),(R (R Z2642 u116 116) u123 123),Z3801⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3961,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u32 Z1174 32),(R u57 (R u43 Z2067 43) 57),(R u121 Z2934 121)⟩,⟨⟨Z486,Z4079,Z486,Z486⟩,Z1436,Z2280,Z3328⟩,⟨(R u7 Z706 7),(R (R u32 Z1611 32) u64 64),(R Z2434 u107 107),Z3593⟩,⟨(R Z999 u116 116),(R Z1874 u5 5),Z2704,Z3858⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3986,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1235 57),Z2121,(R Z3104 u116 116)⟩,⟨⟨(R u76 Z577 76),Z4117,(R u76 Z577 76),(R u76 Z577 76)⟩,(R Z1480 u125 125),(R Z2328 u125 125),Z3386⟩,⟨(R u76 Z772 76),(R u65 Z1684 65),Z2484,Z3692⟩,⟨Z1037,(R u6 Z1920 6),(R u126 (R u120 Z2781 120) 126),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3918,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1100 70),(R u7 Z1976 7),(R u120 Z2838 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4036,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1345 u59 59),(R (R u43 Z2191 43) u59 59),(R (R Z3235 u61 61) u64 64)⟩,⟨Z633,(R u32 Z1543 32),Z2377,Z3472⟩,⟨(R u50 Z860 50),(R u43 Z1760 43),(R u52 (R u50 Z2553 50) 52),Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3945,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1144 71),Z2013,(R u120 Z2901 120)⟩,⟨⟨(R u65 Z409 65),(R Z4060 u90 90),(R u65 Z409 65),(R u65 Z409 65)⟩,(R u32 Z1386 32),Z2260,(R u126 (R u120 Z3301 120) 126)⟩,⟨(R u70 Z676 70),(R Z1581 u96 96),(R u43 Z2401 43),Z3563⟩,⟨Z931,Z1838,(R u52 (R u50 Z2649 50) 52),Z3808⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3967,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u120 Z1196 120),(R u57 (R u43 Z2076 43) 57),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R u76 Z501 76),Z4085,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1451 u61 61),Z2294,Z3337⟩,⟨(R u71 Z721 71),(R u1 Z1644 1),(R Z2456 u64 64),Z3615⟩,⟨(R Z1003 u116 116),Z1884,(R Z2721 u61 61),Z3862⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3992,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 Z1260 121),(R Z2140 u58 58),(R u126 Z3198 126)⟩,⟨⟨Z584,Z4132,Z584,Z584⟩,(R u32 Z1484 32),Z2333,Z3412⟩,⟨(R u1 Z795 1),Z1698,Z2488,Z3710⟩,⟨(R Z1051 u69 69),(R u70 Z1938 70),(R u126 Z2788 126),Z3898⟩⟩⟩,⟨⟨⟨⟨Z35,Z3924,Z35,Z35⟩,(R u7 Z1113 7),(R u71 Z1988 71),Z2843⟩,⟨⟨(R u1 Z373 1),Z4042,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1370 u123 123),(R (R u43 Z2196 43) u59 59),Z3257⟩,⟨(R u6 Z644 6),Z1547,Z2385,Z3508⟩,⟨Z898,Z1778,Z2594,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3949,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1152 71),Z2042,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z440,Z4066,Z440,Z440⟩,(R u76 Z1409 76),(R u76 Z2264 76),Z3317⟩,⟨(R u7 Z691 7),(R Z1585 u96 96),Z2416,Z3570⟩,⟨Z942,(R Z1849 u116 116),(R u52 Z2656 52),Z3830⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3974,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u57 Z1220 57),(R u57 Z2083 57),Z3052⟩,⟨⟨(R Z526 u107 107),Z4104,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1456,(R Z2301 u61 61),Z3372⟩,⟨(R u71 Z729 71),(R u1 Z1656 1),(R Z2461 u64 64),Z3632⟩,⟨Z1017,(R Z1900 u69 69),(R Z2747 u125 125),Z3868⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3999,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1272,Z2158,(R u126 Z3202 126)⟩,⟨⟨(R Z601 u5 5),Z4139,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1493 32),Z2342,Z3424⟩,⟨(R u1 Z809 1),(R u50 Z1710 50),(R u57 (R u50 Z2497 50) 57),Z3716⟩,⟨(R u6 Z1063 6),(R u70 Z1946 70),Z2817,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1086 70),Z1952,Z2824⟩,⟨⟨Z315,Z4009,Z315,Z315⟩,(R Z1292 u58 58),Z2166,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z616,Z4153,Z616,Z616⟩,(R u32 Z1535 32),(R u126 Z2363 126),Z3443⟩,⟨(R u65 Z832 65),(R Z1742 u114 114),(R u121 Z2525 121),Z3735⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3933,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1124 7),(R u71 Z1999 71),Z2858⟩,⟨⟨(R u1 Z385 1),(R Z4049 u90 90),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1375,(R u43 Z2228 43),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u70 Z661 70),Z1571,Z2390,Z3524⟩,⟨Z913,Z1799,Z2632,Z3787⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3956,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1163,(R u120 Z2054 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u76 Z460 76),Z4074,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1428,(R u76 Z2269 76),Z3323⟩,⟨(R u7 Z701 7),(R u32 Z1608 32),(R Z2430 u107 107),Z3579⟩,⟨(R u52 Z964 52),Z1864,(R (R u52 Z2672 52) u56 56),Z3840⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3983 u90 90),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1231 57),(R u121 Z2109 121),(R Z3101 u123 123)⟩,⟨⟨(R u76 Z572 76),Z4112,(R u76 Z572 76),(R u76 Z572 76)⟩,(R Z1477 u125 125),(R Z2325 u125 125),Z3382⟩,⟨(R u32 Z749 32),(R u65 Z1679 65),Z2473,Z3684⟩,⟨Z1032,(R u6 Z1909 6),Z2753,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1095 70),(R u7 Z1968 7),(R u120 Z2835 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4032 u90 90),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1322,(R u43 Z2177 43),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4161,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1539 32),(R u126 Z2371 126),Z3454⟩,⟨(R u50 Z854 50),(R u43 Z1751 43),(R u121 Z2532 121),Z3742⟩⟩,⟨⟨⟨Z88,Z3940,Z88,Z88⟩,(R u7 Z1130 7),(R u71 Z2004 71),(R u120 Z2893 120)⟩,⟨⟨(R u65 Z403 65),(R Z4055 u90 90),(R u65 Z403 65),(R u65 Z403 65)⟩,(R u32 Z1380 32),Z2235,(R u120 Z3295 120)⟩,⟨(R u70 Z670 70),Z1576,Z2396,Z3547⟩,⟨Z926,(R u52 Z1816 52),(R (R Z2644 u116 116) u123 123),Z3803⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3962,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1186 u56 56),(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨⟨(R u43 Z490 43),Z4081,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1440,Z2281,Z3331⟩,⟨(R u71 Z714 71),(R (R u32 Z1612 32) u64 64),Z2435,Z3596⟩,⟨(R Z1000 u116 116),(R Z1875 u5 5),Z2710,Z3859⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3987,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u121 Z1255 121),Z2130,(R u126 Z3195 126)⟩,⟨⟨(R u76 Z578 76),Z4118,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1481,Z2329,Z3388⟩,⟨(R u76 Z778 76),(R u65 Z1685 65),Z2485,Z3696⟩,⟨Z1039,(R u6 Z1921 6),(R u120 Z2782 120),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3921,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1102 70),(R u7 Z1977 7),(R u120 Z2839 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4037,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1346 u59 59),(R (R u43 Z2193 43) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u6 Z635 6),(R u32 Z1544 32),Z2382,Z3500⟩,⟨(R u50 Z863 50),(R u43 Z1763 43),(R u52 (R u50 Z2554 50) 52),Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3946,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1146 71),Z2022,(R u120 Z2905 120)⟩,⟨⟨Z417,(R Z4062 u90 90),Z417,Z417⟩,(R u32 Z1388 32),Z2261,(R u126 Z3302 126)⟩,⟨(R u70 Z679 70),(R Z1582 u96 96),Z2410,Z3564⟩,⟨Z933,(R Z1846 u116 116),(R u52 (R u50 Z2650 50) 52),Z3823⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3968,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u120 Z1202 120),(R u57 (R u43 Z2078 43) 57),(R u126 (R u121 Z2973 121) 126)⟩,⟨⟨(R u76 Z503 76),Z4087,(R u76 Z503 76),(R u76 Z503 76)⟩,(R Z1452 u61 61),(R Z2297 u61 61),Z3339⟩,⟨(R u71 Z723 71),(R u1 Z1647 1),(R Z2458 u64 64),Z3616⟩,⟨Z1004,Z1886,(R Z2722 u61 61),Z3863⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3994,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 Z1261 121),(R Z2141 u58 58),(R u126 Z3199 126)⟩,⟨⟨Z590,Z4134,Z590,Z590⟩,Z1486,Z2334,Z3415⟩,⟨(R u1 Z798 1),(R u50 Z1701 50),(R u57 (R u50 Z2490 50) 57),Z3712⟩,⟨(R Z1053 u69 69),(R u70 Z1940 70),(R u126 (R u120 Z2793 120) 126),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3927,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1116 7),(R u71 Z1991 71),Z2845⟩,⟨⟨(R u1 Z376 1),Z4043,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1371 u123 123),Z2223,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u6 Z648 6),Z1549,Z2386,Z3512⟩,⟨Z900,Z1784,(R u52 Z2600 52),Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3950,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1153 71),(R u120 Z2043 120),(R u120 Z2909 120)⟩,⟨⟨(R Z442 u12 12),Z4068,(R Z442 u12 12),(R Z442 u12 12)⟩,Z1410,(R u76 Z2265 76),Z3318⟩,⟨(R u7 Z694 7),(R u32 Z1589 32),Z2418,Z3572⟩,⟨Z945,(R Z1850 u116 116),(R u52 (R u50 Z2661 50) 52),Z3833⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3977,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1223 57),(R u121 Z2096 121),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u76 Z559 76),Z4105,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1457,(R Z2302 u61 61),Z3373⟩,⟨(R u71 Z730 71),(R u65 Z1670 65),Z2462,Z3645⟩,⟨Z1019,(R Z1901 u69 69),(R Z2748 u125 125),Z3875⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4000,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1274,Z2161,(R u126 Z3203 126)⟩,⟨⟨(R Z602 u5 5),Z4141,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u126 Z1516 126),(R Z2353 u62 62),Z3425⟩,⟨(R u1 Z811 1),Z1715,(R u57 Z2499 57),Z3718⟩,⟨(R u6 Z1069 6),(R u70 Z1947 70),Z2818,Z3905⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
