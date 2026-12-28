import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2108575 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 117661166649416) (lf 548883) (lf 548883)) (lf 7449468971) (lf 186922681532436) (lf 3449251)) (node (lf 117110136316053) (lf 136901614280873) (lf 6241869909) (lf 3195197)) (node (lf 14832345243) (lf 1441185969645944864) (lf 131407277777095) (lf 3285391)) (node (lf 100617059377319) (lf 1663051) (lf 1144045712696983758) (lf 14228267092))) (node (node (node (lf 92369178460297) (lf 139652339056726) (lf 92369178460297) (lf 92369178460297)) (lf 3288719401) (lf 188022797295638) (lf 3244303)) (node (lf 118208171548823) (lf 855787295844221098) (lf 1826911) (lf 3227975)) (node (lf 12819112095) (lf 5704884293) (lf 136355079848104) (lf 3359103)) (node (lf 101716168335497) (lf 7315628109) (lf 1728691) (lf 102264782405656))) (node (node (lf 647185) (lf 169328817643540) (lf 119311441764553) (lf 3162395)) (node (lf 119307280507029) (lf 12685107373) (lf 140202699612367) (lf 3539285)) (node (lf 88521290514576) (lf 98531217785703672605851654) (lf 893035) (lf 14630469637)) (node (lf 129204361732267) (lf 7449731143) (lf 745531) (lf 126455112319016))) (node (node (lf 1450129) (lf 170427993604118) (lf 122610379350227) (lf 3375413)) (node (lf 102815008792731) (lf 34638576148511) (lf 193520221159456) (lf 3539297)) (node (lf 3557138469) (lf 1477224663142137864) (lf 7449927759) (lf 15704342535)) (node (lf 7315365933) (lf 5436448841) (lf 141304358756543) (lf 116560447045686)))) (node (node (node (node (lf 303109) (lf 16644636744) (lf 303109) (lf 303109)) (lf 91277957943850287122169894) (lf 121510330785941) (lf 3383707)) (node (lf 116560313417877) (lf 1116994424628740248) (lf 51133398294557) (lf 3408193)) (node (lf 12684861589) (lf 175926021586976) (lf 1071984270166999238) (lf 3441009)) (node (lf 15503581351) (lf 120410416455883) (lf 1144045712428351662) (lf 14630920282))) (node (node (node (lf 368657) (lf 139652607492186) (lf 368657) (lf 368657)) (lf 401449) (lf 122610110882003) (lf 3391763)) (node (lf 117658348617879) (lf 855786745484361882) (lf 6376087583) (lf 3424585)) (node (lf 14966579355) (lf 13691846853) (lf 131407546245291) (lf 3473791)) (node (lf 101716705222793) (lf 15906480331) (lf 141303956054201) (lf 119856968712216))) (node (node (lf 1695889) (lf 103915996995733) (lf 119311441666201) (lf 3309863)) (node (lf 101715094446217) (lf 851282596235411612) (lf 1004422578034032798) (lf 3473751)) (node (lf 1466533) (lf 127008023060679) (lf 7315742765) (lf 17046683653)) (node (lf 12550791339) (lf 14966989007) (lf 17248788669) (lf 100067638165556))) (node (node (lf 1234000593027235859) (lf 855785096552530086) (lf 121510733439131) (lf 3506485)) (node (lf 102265185861787) (lf 105015911309471) (lf 7315431461) (lf 3457381)) (node (lf 12148121765) (lf 128107668906183) (lf 69826438324327) (lf 10201735192)) (node (lf 15906218155) (lf 114912858317001) (lf 140754602934462) (lf 128655075131446)))) (node (node (node (node (lf 319495) (lf 126458065109076) (lf 319495) (lf 319495)) (lf 12819226795) (lf 990910679573217476) (lf 3178765)) (node (lf 30238650343447) (lf 4094124075) (lf 121510733455565) (lf 3522881)) (node (lf 1302559) (lf 1450199766641705027) (lf 1071983720075411622) (lf 3539313)) (node (lf 1384489) (lf 119860593524939) (lf 202317522370640) (lf 15704662122))) (node (node (node (lf 1417361) (lf 16644915306) (lf 1417361) (lf 1417361)) (lf 12550840499) (lf 119311441649815) (lf 3227927)) (node (lf 1253401) (lf 4094124061) (lf 8523604047) (lf 3162443)) (node (lf 8191210140627843104918) (lf 47833655337027) (lf 131407411962059) (lf 10200743941)) (node (lf 8560081976655523119240) (lf 15906480325) (lf 140754200232120) (lf 139648178307096))) (node (node (lf 113261375897744) (lf 846777897163571348) (lf 136903762026649) (lf 3457321)) (node (lf 7969714099905612644488) (lf 4228341791) (lf 6376103969) (lf 3178845)) (node (lf 1859751) (lf 126458200178887) (lf 15906726061) (lf 12080021511)) (node (lf 1053944579064430763) (lf 16040714443) (lf 17181671612) (lf 117659824472116))) (node (node (lf 46732801122323) (lf 855784546461073558) (lf 122610245001371) (lf 3424567)) (node (lf 2214830101) (lf 140200551833775) (lf 195720318058532) (lf 3408231)) (node (lf 30239724216359) (lf 128106595131529) (lf 110621361574202983892762670) (lf 12080783412)) (node (lf 15906218149) (lf 14430150867) (lf 3162371) (lf 116560715481146)))) (node (node (node (node (lf 79790579942186610048679940) (lf 119861129461846) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040583343) (lf 990910679573102740) (lf 3293453)) (node (lf 47832446984211) (lf 105016045559963) (lf 14832853149) (lf 3457347)) (node (lf 6375596055) (lf 5704818755) (lf 136904835670185) (lf 3195259)) (node (lf 1333088032240467976) (lf 5436448837) (lf 202317522141232) (lf 17046839422))) (node (node (lf 1679533) (lf 1532083) (lf 999917878962176150) (lf 3424537)) (node (lf 1261021641035644936) (lf 11658617006051033448476) (lf 69825364418591) (lf 3391829)) (node (lf 2214830105) (lf 56630687899719) (lf 1071986469458493610) (lf 12482723845)) (node (lf 1400875) (lf 5436465223) (lf 1040475) (lf 109962437656616))) (node (node (lf 401425) (lf 1499191) (lf 1117012018962432152) (lf 3195179)) (node (lf 1269787) (lf 8523341879) (lf 1585318752055590944) (lf 3440993)) (node (lf 1351717) (lf 1477224663142154308) (lf 8523735147) (lf 14227767303)) (node (lf 4094042157) (lf 8781650092566125297862) (lf 69826438225983) (lf 16644472884))) (node (node (lf 46732801187861) (lf 101717107875993) (lf 999920078253801626) (lf 3359035)) (node (lf 6241361941) (lf 1144019320927797406) (lf 196819964190758) (lf 3539303)) (node (lf 10847144907794660253702) (lf 8560226109437932765320) (lf 140203773485263) (lf 12483436602)) (node (lf 3288719399) (lf 1744981) (lf 3227907) (lf 128655343566906))))) (node (node (node (node (node (lf 1161964988953313284) (lf 119860189937736) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 4228243495) (lf 1531274456545656852) (lf 3482023)) (node (lf 117110136348821) (lf 136901614280857) (lf 6241869901) (lf 3277117)) (node (lf 10805813397) (lf 175926021685296) (lf 131407277777063) (lf 3342703)) (node (lf 127005338443943) (lf 12175256455500821782594) (lf 1144045712696983726) (lf 14362001425))) (node (node (node (lf 109961364504713) (lf 126458467762266) (lf 109961364504713) (lf 109961364504713)) (lf 401455) (lf 188022327394326) (lf 3260687)) (node (lf 118209782161559) (lf 855787295844221082) (lf 6376087639) (lf 3342663)) (node (lf 14966595743) (lf 97926090784102505085681668) (lf 1925227) (lf 3383707)) (node (lf 128105521160359) (lf 14027432139) (lf 15168323762) (lf 109961363914776))) (node (node (lf 9961593105864873607174) (lf 169328347742228) (lf 136903762043093) (lf 3277083)) (node (lf 101715094462601) (lf 12685107357) (lf 140202699612319) (lf 3359063)) (node (lf 88521156264080) (lf 98531217821735768159698950) (lf 7315742797) (lf 15435874309)) (node (lf 12550774955) (lf 7449862223) (lf 1702429935492874298) (lf 128654135607336))) (node (node (lf 1712273) (lf 105015777091735) (lf 122610379350219) (lf 3391797)) (node (lf 120407194837147) (lf 69823216705591) (lf 15772475619) (lf 3375461)) (node (lf 10773132750418941878276) (lf 128106595147973) (lf 7449927727) (lf 2031623)) (node (lf 90673421238059478307651620) (lf 5436448841) (lf 140203773386943) (lf 117659958689846)))) (node (node (node (node (lf 565253) (lf 139651399532616) (lf 565253) (lf 565253)) (lf 12819243183) (lf 117112149942421) (lf 3178761)) (node (lf 1237015) (lf 1116994424628641944) (lf 6241820749) (lf 3440961)) (node (lf 14832345237) (lf 175925887369248) (lf 1071984270166999206) (lf 3457393)) (node (lf 15503646887) (lf 129206509478091) (lf 7449976913) (lf 15435874321))) (node (node (node (lf 630801) (lf 128658296356966) (lf 630801) (lf 630801)) (lf 97318457409680) (lf 119311441748167) (lf 3522835)) (node (lf 117659959230615) (lf 1548349) (lf 6376054863) (lf 3457353)) (node (lf 12819095703) (lf 14228717765) (lf 130307900334283) (lf 3506559)) (node (lf 128104984289417) (lf 14027432133) (lf 136904835801273) (lf 126454038577176))) (node (node (lf 1433759) (lf 101716973625493) (lf 136903762043033) (lf 3375401)) (node (lf 119307280490633) (lf 1564735) (lf 1144036915530023070) (lf 3490135)) (node (lf 1859749) (lf 127008023109831) (lf 893005) (lf 1187847)) (node (lf 15772016811) (lf 16040730831) (lf 15906611389) (lf 102266661453876))) (node (node (lf 1220629) (lf 855785096552530070) (lf 121510733373595) (lf 3522869)) (node (lf 119857371906203) (lf 140200551866551) (lf 23891640388) (lf 3506533)) (node (lf 99517413531813) (lf 119310502125705) (lf 61030076833839) (lf 11274616849)) (node (lf 11879686309) (lf 114912791199888) (lf 140203706269886) (lf 16644489270)))) (node (node (node (node (lf 581639) (lf 128657088397396) (lf 581639) (lf 581639)) (lf 16040452267) (lf 990910679573217428) (lf 3195149)) (node (lf 47830836387863) (lf 11584834534455803985946) (lf 14832853205) (lf 3547567)) (node (lf 6375612447) (lf 1613893) (lf 136904835915977) (lf 3252619)) (node (lf 26940786663461) (lf 128656686547147) (lf 202317522370608) (lf 2031633))) (node (node (node (lf 1679505) (lf 139653681234026) (lf 1679505) (lf 1679505)) (lf 1482931) (lf 122609976631447) (lf 3277079)) (node (lf 18143619768341) (lf 33539064504349) (lf 8523603999) (lf 3195211)) (node (lf 1318945) (lf 56629748359235) (lf 131407411765419) (lf 11274616837)) (node (lf 8560118005452542083208) (lf 15906611405) (lf 136904768684216) (lf 98967321215016))) (node (node (lf 1187857) (lf 828761849185206420) (lf 136903761928345) (lf 3506473)) (node (lf 7969822186296669536392) (lf 8523341883) (lf 6376005665) (lf 3318163)) (node (lf 1466539) (lf 1646665) (lf 130307833036972) (lf 12214255623)) (node (lf 1417261) (lf 14966972615) (lf 140753327849660) (lf 119858847760436))) (node (node (lf 29139004497941) (lf 101717107974313) (lf 120410684874907) (lf 3473719)) (node (lf 4093911069) (lf 140200551833759) (lf 1892455) (lf 3424615)) (node (lf 56628003282983) (lf 128107132035209) (lf 140203773485287) (lf 12214255633)) (node (lf 15906349229) (lf 14698586323) (lf 3187075) (lf 117660227125306)))) (node (node (node (node (lf 79791760533807327459983364) (lf 126458199326806) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8781505959783715651750) (lf 1761367) (lf 3326221)) (node (lf 47832447049751) (lf 103916399648923) (lf 14832804045) (lf 3490115)) (node (lf 6375858207) (lf 46734412161093) (lf 136355080093896) (lf 3219847)) (node (lf 1333091880732508168) (lf 6241787981) (lf 202317387923504) (lf 92369177608216))) (node (node (lf 112161730035856) (lf 1482805) (lf 972895731106496662) (lf 3473689)) (node (lf 1261025489527685128) (lf 103916399665325) (lf 122610245099727) (lf 3424597)) (node (lf 2214830105) (lf 47834057990211) (lf 1062978719843958954) (lf 13422362629)) (node (lf 1342104577880981547) (lf 5302214727) (lf 1040443) (lf 116559507521576))) (node (node (lf 663569) (lf 34638307581975) (lf 1117012018828214424) (lf 3309867)) (node (lf 10404224882845128286226) (lf 8523341871) (lf 193520355475488) (lf 3473761)) (node (lf 29140078370853) (lf 12101424440460528091144) (lf 7449960527) (lf 14362001415)) (node (lf 7315267629) (lf 1712209) (lf 1720444884026638398) (lf 139650057355316))) (node (node (lf 83417800140907063963435012) (lf 136901614297257) (lf 990912328639266970) (lf 3391803)) (node (lf 6241624093) (lf 4228358193) (lf 1612349146650951718) (lf 3391851)) (node (lf 11745435815) (lf 8560262138234951729288) (lf 140203773485231) (lf 13422362641)) (node (lf 4228259887) (lf 51132995510293) (lf 3326211) (lf 16644522042))))) (node (node (node (node (node (lf 73733) (lf 126457259802696) (lf 73733) (lf 73733)) (lf 7449468967) (lf 119311307530389) (lf 3514795)) (node (lf 98966516727957) (lf 136901614182553) (lf 6241869853) (lf 3350935)) (node (lf 12684894365) (lf 175926021685280) (lf 128108608413863) (lf 3375473)) (node (lf 127005875314855) (lf 12175328513094859710530) (lf 1076488969238724782) (lf 14362484822))) (node (node (node (lf 109962438246537) (lf 128657491050586) (lf 109962438246537) (lf 109962438246537)) (lf 3288703017) (lf 1540282755446259734) (lf 3293455)) (node (lf 118209782210711) (lf 855787295844155546) (lf 6376087631) (lf 3375433)) (node (lf 10671579287) (lf 117111747322053) (lf 13355938164705535279146) (lf 3408255)) (node (lf 128104447402121) (lf 13758980293) (lf 141303956185305) (lf 116558433779736))) (node (node (lf 1302673) (lf 1387141674136010772) (lf 119311441764505) (lf 3227941)) (node (lf 119307280507017) (lf 12685058221) (lf 140202699579599) (lf 3408215)) (node (lf 1368229) (lf 118211393167559) (lf 7315742765) (lf 15704342533)) (node (lf 15772000427) (lf 14027448523) (lf 17248919773) (lf 16644374568))) (node (node (lf 1543675923) (lf 101717107859607) (lf 122610379350171) (lf 3424565)) (node (lf 120409073885339) (lf 69823216672799) (lf 1892579) (lf 3391845)) (node (lf 11611218085) (lf 110514274869385) (lf 8523735119) (lf 17046683655)) (node (lf 11611234469) (lf 663629) (lf 140754603065566) (lf 119858981978166)))) (node (node (node (node (lf 73735) (lf 117661971955796) (lf 73735) (lf 73735)) (lf 16040468655) (lf 121510599237781) (lf 3211529)) (node (lf 30238247673875) (lf 1116994424494424216) (lf 6241820701) (lf 3473729)) (node (lf 14832607389) (lf 4765294659) (lf 1044962122311188646) (lf 3482023)) (node (lf 127005875364007) (lf 129207314784459) (lf 7449976881) (lf 15436226662))) (node (node (node (lf 9887797121271134814212) (lf 16644882534) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 97318323159184) (lf 119311441748119) (lf 3227925)) (node (lf 963870386419859607) (lf 4094124085) (lf 8523604055) (lf 3490121)) (node (lf 14966579351) (lf 14228750533) (lf 130307900334251) (lf 3539327)) (node (lf 6789194545579406164104) (lf 15906513101) (lf 140754200363224) (lf 128653061865496))) (node (node (lf 1695903) (lf 103915996881045) (lf 136903762026697) (lf 3408169)) (node (lf 119309428007061) (lf 4228341815) (lf 1144036915261587614) (lf 3539287)) (node (lf 1400999) (lf 117661570236615) (lf 892973) (lf 10200743943)) (node (lf 129205167055019) (lf 13893198023) (lf 17181802716) (lf 109963242962996))) (node (node (lf 29138736029715) (lf 828762948696850582) (lf 122610245066955) (lf 3359031)) (node (lf 119859250954395) (lf 140200551866543) (lf 23891640356) (lf 3539301)) (node (lf 98967590600869) (lf 128106595147913) (lf 69826438291535) (lf 11275477032)) (node (lf 12685025453) (lf 114912791167120) (lf 17249067257) (lf 139650191573046)))) (node (node (node (node (lf 1122313) (lf 16644735060) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 972894631594852500) (lf 3244301)) (node (lf 47832447000599) (lf 105016045559987) (lf 121510733455517) (lf 3391811)) (node (lf 2080595991) (lf 4899512387) (lf 136904835915945) (lf 3449251)) (node (lf 22542605918217) (lf 1679437) (lf 1657385143260282928) (lf 2031761))) (node (node (node (lf 1417373) (lf 17047683198) (lf 1417373) (lf 1417373)) (lf 12550856883) (lf 122609976533143) (lf 3375385)) (node (lf 13745439023113) (lf 4094074925) (lf 52232909938719) (lf 3342667)) (node (lf 2214846489) (lf 47834058006599) (lf 1071986469458690250) (lf 12080021509)) (node (lf 8560118009301034123400) (lf 8707854109071898132676) (lf 1153058409375531192) (lf 100066832859176))) (node (node (lf 139273) (lf 846776247694688404) (lf 977398781112287384) (lf 3522857)) (node (lf 7969822190145161576584) (lf 4228309039) (lf 6241787937) (lf 3375457)) (node (lf 1859755) (lf 44535120453701) (lf 1957999) (lf 12482723847)) (node (lf 3020251173) (lf 16040714439) (lf 15839494332) (lf 126455917625396))) (node (node (lf 46731190542357) (lf 101717107974297) (lf 999920078253867210) (lf 3506487)) (node (lf 6241394717) (lf 860289795624386718) (lf 61029808136231) (lf 3457383)) (node (lf 56628540153895) (lf 8560262142083443769540) (lf 131407411994831) (lf 12215001142)) (node (lf 8707709976289488486564) (lf 14698602707) (lf 3195139) (lf 119859250413626)))) (node (node (node (node (lf 79791760605864921497911300) (lf 128657222615126) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1450033) (lf 52232641372183) (lf 3162383)) (node (lf 84022336846697872777953286) (lf 103916399583387) (lf 14832803997) (lf 3178821)) (node (lf 10805829787) (lf 5167980613) (lf 136355080093864) (lf 3309947)) (node (lf 1333091880732491784) (lf 7315529805) (lf 1859795) (lf 98966247473176))) (node (node (lf 253969) (lf 33538661720085) (lf 999917878962077846) (lf 3490073)) (node (lf 1261025489527668744) (lf 103916399665309) (lf 140202699612375) (lf 3473749)) (node (lf 270365) (lf 56630687883331) (lf 1071985919098699946) (lf 14227767301)) (node (lf 1342130966160048171) (lf 6375989323) (lf 876635) (lf 117659019165736))) (node (node (lf 1187977) (lf 170428463505446) (lf 1794139) (lf 3440941)) (node (lf 10404368998033204142098) (lf 8523341855) (lf 1585318752055590944) (lf 3490145)) (node (lf 3020234789) (lf 1477220814650114056) (lf 7449960495) (lf 14630469639)) (node (lf 4094009381) (lf 5436465225) (lf 141304358887647) (lf 102266795671606))) (node (node (lf 99516339658901) (lf 136901614297241) (lf 999919527894007962) (lf 3440955)) (node (lf 10537361557) (lf 4228358177) (lf 196819494158374) (lf 3441003)) (node (lf 12282306727) (lf 8560262142083443769480) (lf 140203773452495) (lf 13422960712)) (node (lf 7449485359) (lf 186923151433796) (lf 3350935) (lf 139650460008506))))) (node (node (node (node (node (lf 172037) (lf 128656283091016) (lf 172037) (lf 172037)) (lf 7449600047) (lf 121510330785989) (lf 3547567)) (node (lf 116558702772373) (lf 833265998702641304) (lf 51133398294605) (lf 3375425)) (node (lf 14832378013) (lf 1441185969645944864) (lf 131407143297191) (lf 3408241)) (node (lf 12282355879) (lf 12175328519692063703115) (lf 1144045712696787118) (lf 14630469649))) (node (node (node (lf 237585) (lf 16644784218) (lf 237585) (lf 237585)) (lf 401453) (lf 1540282755446259734) (lf 3326223)) (node (lf 100066162573463) (lf 846779546229620890) (lf 8523604059) (lf 3408201)) (node (lf 12819095707) (lf 116561924391109) (lf 131407546245323) (lf 3441023)) (node (lf 128105521160357) (lf 14832738507) (lf 141303956185273) (lf 117657945423896))) (node (node (lf 1433745) (lf 1387141674136010772) (lf 136903762043081) (lf 3211559)) (node (lf 119309428007063) (lf 12685058205) (lf 140202699579551) (lf 3424599)) (node (lf 1400997) (lf 127007486189767) (lf 7315742797) (lf 2031621)) (node (lf 129205167038635) (lf 14027448519) (lf 17248919741) (lf 139649252048936))) (node (node (lf 1812127763) (lf 105015642742935) (lf 121510733439179) (lf 3473717)) (node (lf 120409073901723) (lf 105015911309487) (lf 1925347) (lf 3424613)) (node (lf 12148088997) (lf 119311039013063) (lf 8523735087) (lf 10200743953)) (node (lf 12684992683) (lf 663625) (lf 140754603065534) (lf 126456051843126)))) (node (node (node (node (lf 188423) (lf 119860995244116) (lf 188423) (lf 188423)) (lf 11745452199) (lf 121510330671253) (lf 3227913)) (node (lf 47830433718291) (lf 1531963) (lf 12839352759550854397980) (lf 3506497)) (node (lf 8117414157133615939732) (lf 5033730115) (lf 1071984270166769830) (lf 3506545)) (node (lf 1035927981531660455) (lf 129207314800843) (lf 7315529777) (lf 15704342545))) (node (node (node (lf 1286289) (lf 139653412798566) (lf 1286289) (lf 1286289)) (lf 12282405043) (lf 122610110881991) (lf 3162391)) (node (lf 117659959279767) (lf 4094124077) (lf 6376054815) (lf 3539273)) (node (lf 14966841503) (lf 1630279) (lf 130307900137643) (lf 1187845)) (node (lf 8560118009301034123428) (lf 14832738501) (lf 140754200363192) (lf 16644243480))) (node (node (lf 1695919) (lf 846777897163571364) (lf 119311307448473) (lf 3424553)) (node (lf 6789122479188201341064) (lf 4228341807) (lf 6376104017) (lf 3391835)) (node (lf 1466535) (lf 126457663258823) (lf 15906726093) (lf 11274616839)) (node (lf 15772115115) (lf 14966972619) (lf 17181802684) (lf 116560312827956))) (node (node (lf 46730922074131) (lf 855785096552431766) (lf 122610245066907) (lf 3408183)) (node (lf 1286173) (lf 140200551866527) (lf 23891312676) (lf 3359079)) (node (lf 1368103) (lf 128107668906181) (lf 69826438291503) (lf 12080021521)) (node (lf 12684992677) (lf 114912656949392) (lf 17249059064) (lf 109963645616186)))) (node (node (node (node (lf 40134926082057) (lf 139652204838996) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 990909030104334484) (lf 3260685)) (node (lf 47830836371475) (lf 105016045559979) (lf 14832853197) (lf 3424579)) (node (lf 4228112407) (lf 46734412128323) (lf 128108608430249) (lf 3187075)) (node (lf 1333091880732508196) (lf 5167996997) (lf 1657385143260282928) (lf 17046683665))) (node (node (lf 1679517) (lf 1499315) (lf 999917878962176198) (lf 3408153)) (node (lf 1261025489527685140) (lf 4094074909) (lf 69825364418639) (lf 3375445)) (node (lf 270367) (lf 56630151028807) (lf 1071986469458690218) (lf 12214255621)) (node (lf 8560118009301034107016) (lf 1695823) (lf 1040491) (lf 102265856147496))) (node (node (lf 270353) (lf 846777897163456660) (lf 1117012018962530456) (lf 3162411)) (node (lf 7969822190145161560200) (lf 4228309023) (lf 193520355475536) (lf 3408225)) (node (lf 1017911383730471076) (lf 40136939708425) (lf 7449960551) (lf 13422362631)) (node (lf 3288703013) (lf 16040845519) (lf 2089087) (lf 128654940913716))) (node (node (lf 46732801155093) (lf 136901614297269) (lf 999920078253867162) (lf 3522871)) (node (lf 4093878293) (lf 1144019321196232862) (lf 196819964190790) (lf 3506535)) (node (lf 56628540203047) (lf 7969930299079227113608) (lf 131407411994799) (lf 12482723857)) (node (lf 1433647) (lf 119861130461395) (lf 3219847) (lf 126456320278586)))) (node (node (node (node (lf 110512261243017) (lf 16644751446) (lf 110512261243017) (lf 110512261243017)) (lf 3288719401) (lf 188022797295686) (lf 3211535)) (node (lf 100615985504407) (lf 105015911211163) (lf 995415378645057692) (lf 3342661)) (node (lf 10805829783) (lf 5704851525) (lf 128108541313192) (lf 3416479)) (node (lf 101716168335525) (lf 6241755205) (lf 1859763) (lf 100065759117336))) (node (node (lf 385041) (lf 169328817643556) (lf 999917328870719638) (lf 3522841)) (node (lf 101715094462613) (lf 12685107381) (lf 122610245099679) (lf 3490133)) (node (lf 270361) (lf 56630687948871) (lf 1941613) (lf 14362001413)) (node (lf 102816082665643) (lf 6375989319) (lf 876603) (lf 119858042454056))) (node (node (lf 1319057) (lf 170428463505430) (lf 12765570287955624935450) (lf 3457327)) (node (lf 10404369013426501156891) (lf 34638576148527) (lf 193520355377184) (lf 3514795)) (node (lf 3557105701) (lf 1477224663142154248) (lf 8523735143) (lf 15435874311)) (node (lf 7315234853) (lf 663631) (lf 141304358887615) (lf 109963377180726))) (node (node (lf 117108525703317) (lf 101716973658265) (lf 1810525) (lf 3473723)) (node (lf 12684861595) (lf 4228259873) (lf 1612349146650951718) (lf 3506539)) (node (lf 15503532199) (lf 8560262142083443753096) (lf 140203773452463) (lf 14227767313)) (node (lf 3154468903) (lf 186923151433748) (lf 3416479) (lf 116561655005256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94a41bc0810829 0x614286483982ce 0x20f6051843a9077 0x10a41fc17f0a19) (w 0x1c6c30f48418c3e 0x210e00180430bea 0xd2421b484582ee 0x20ee2cf883a908f)) (q (w 0x21261c784c108e9 0x212e2a8854f0075 0x179a426c6ef09ed 0x17b42f2484f8bda) (w 0x214e0ac84ec90a3 0x184242ac7230cd9 0x215e01685f10e2e 0x17c400148598006))) (q (q (w 0x216e2ab84f88be3 0x17de01685f70c25 0x17b42f446138c3e 0x7cc1d4803a8c3f) (w 0x212a42ec5370a7a 0x125c01d485f8586 0xc0b0885690c3 0x2136304884c90af)) (q (w 0xffa431c6090d6d 0x138c2d1486580e2 0x17fc331824090cf 0x130c260805090d3) (w 0x14a42ee85ce90d7 0x14b629685a290db 0xffc431c8630d85 0x25403b886f8842)))) (q (q (q (w 0x21ce18f83fc90e3 0x1ba243ac09504bd 0x131c2f548778c06 0x1c3437a487985de) (w 0x211243ec67310f7 0x168a43fc09b0132 0x6fc152488189ca 0x168414d8476837f)) (q (w 0x22161d485cc9107 0x1bbc443c7230c95 0x57c27c8889832e 0xaa2445c22902ea) (w 0x7a401d488d8392 0x864028488f8752 0x5fc28a850c9123 0x22560e7853c9127))) (q (q (w 0x225e2bf83d500a1 0x10e2448c3d51121 0x221244cc3f10886 0xc7c2774885874e) (w 0x227639186ee9137 0x167421d489f8cc2 0xd2428984470a1a 0x8bc13b826c9143)) (q (w 0xfc4220843a9147 0x1a8638986a0914b 0x1c9a453c3490a19 0x13da454c6c70e2a) (w 0x22ae19f841f0786 0x13ba456c6050d59 0xd2445248af8dca 0x2400382429163))))) (q (q (q (q (w 0x19e630486789167 0x10fa457c5ff115d 0x1c5438448b5897a 0x22e63918720916f) (w 0x13bc45dc8770ccd 0xa042d948bd8486 0x230638f86b8917f 0x1b7c33448c38d4e)) (q (w 0x231e12188c58d7e 0x1ba4464c70d0d79 0x1afa466c4011197 0x198c12148cf8c0a) (w 0x181c33548d18e3e 0x234e2aa850a8cd7 0x66246ac3f10875 0x235e33686090c96))) (q (q (w 0x236600580070801 0x1cca46dc4430b61 0xe3c23e48dd8332 0x180c32848df8976) (w 0x8bc13b826a8ca3 0x238e200873c91c3 0x672472c2bf0545 0x2400288e78452)) (q (w 0x23ae28c88be91d3 0x1902476c7150d15 0x1c8c34346418e2e 0x1b52478c66d11df) (w 0x1b7c31e48f3913a 0x23d642a864a8c7b 0x1c7c37248f784ba 0xd8247dc6a711f3)))) (q (q (q (w 0x23f6005800507ce 0x237247fc71f0cc5 0x237600480050a32 0x16c2480c8ff0d11) (w 0x180436c490384ee 0x1aec483c4e1120b 0x242e10a80509213 0x91c486c8ff0c6d)) (q (w 0x240038005017a 0x24461a48508921f 0x1314489c57d0bc9 0x245e47c864c922b) (w 0x246611a82eb0545 0x13e248dc1850a15 0xce427e491d8abe 0x24862af84f6923f))) (q (q (w 0x248e005800909dd 0x176a492c5ff0dca 0x233444d49278962 0x23b6476864e9253) (w 0x24ae097821505ed 0x1952327c7150c9d 0x245c49146558c0e 0x24b613b85b2922f)) (q (w 0x23f2497c4d506c1 0x1c7c36b48fd8d4e 0x100a499c6b91263 0x249431b49099212) (w 0x1c002813f017a 0x24d609f80bc924b 0x24de30186e91245 0x24e637787230d49)))))) (q (q (q (q (q (w 0x189a49dc3e709bd 0xc222fec0430bfa 0xce427b462784b6 0x1a0638d8680927b) (w 0x1b8a46ec91711b9 0x238439b4917913a 0x94a49fc2cb05b2 0x228c39b494183de)) (q (w 0x1ccc3a1816f02ea 0x2376475851311ba 0x1cec49188f911f9 0x241426b48fd91d6) (w 0x1b0a482c3e70d76 0x24dc35e49438e46 0x1b1a4a2c8d9126f 0x22a420f49478e2a))) (q (q (w 0x252e38f864c9293 0x107a4a6c44b0b65 0x1cf24a7c6090d86 0x9b24a8c451128a) (w 0x255627e895382de 0x198c2ff864d11cd 0xa1439a87330486 0x2400380050506)) (q (w 0x255e3a389250e62 0x14224acc5ed0e8d 0xce42aa874309c6 0x1d1420f85db065e) (w 0x1d2449f85b7095a 0x1824361872112b2 0x1cec39f84010d6e 0x1144229844b0e7a)))) (q (q (q (w 0x22c00580070b66 0x24fe3a389250e62 0x1afc2d9845111c5 0x1cd412186690c0a) (w 0x240038957127e 0x1d1c49287310016 0x180c37484ee91c7 0x23f4012493f8d7a)) (q (w 0x100439e808101a6 0x1cbc005800711ba 0x169449287310116 0x1d1c47189370b4e) (w 0x237445e873491bb 0x23760058009000e 0x16c2471c2830b5d 0x23a439948fd8506))) (q (q (w 0x17fc2d8864d050a 0x23f439a82430cc6 0x2374004800712a2 0x23763a389250e62) (w 0x972474c6050dd5 0xcbc288493782de 0x255e0c5826c92a3 0x10024acc70d0d55)) (q (w 0x9b2464c6ab1192 0x111446a495b82fa 0x252e4a5866291ab 0x21824aec3470a11) (w 0x126407448618932 0xfd44afc47d08ea 0x2084221881692c3 0x259600b80bc92c7))))) (q (q (q (q (w 0xe424b3c3af0659 0x6140da4969910a 0x25b61f9847692d7 0x9960a2826504a5) (w 0x1ac24b7c3a50659 0x22ec27646b18e2e 0x25a423385cc92e3 0xfd446f49698b46)) (q (w 0x25ce46583fc91bf 0x1df24bac31f09d6 0x1dc120497786f2 0x25ee19c841e92f3) (w 0x13aa2f8c5f30be1 0xc7c27545f3919a 0x25fe03b83fe92fb 0x1e624c0c4530ed2))) (q (q (w 0x57c44d49838b6e 0x1846308802c930b 0x25f24c3c5bf0ef1 0x16dc3c849898a82) (w 0x2636156823e9317 0xc124c7c13f0175 0x264e09f8991855a 0x9024cac0770801)) (q (w 0x16f43c4499780e6 0x4dc16b83089333 0xb5c04d825e9337 0x14641a88378933b) (w 0x18c02e8049088e 0x16444268704933f 0x268619c83e7109b 0xc7c3c084430f0a)))) (q (q (q (w 0xc4c279899f0efa 0x1b942758795133f 0x268e3c885410aae 0x26960ee81d70615) (w 0x10a4d3c0950845 0x4ec05b46138c26 0x4fc185407380e6 0x17d638d85f49353)) (q (w 0x13aa4d5c2b70481 0x1b9427549ad8a82 0xcbc1bc8454935f 0x1b2c2e684230926) (w 0x19d42de86050f12 0x17420d809504c2 0x1e024d8c76900c6 0x111c221877d063e))) (q (q (w 0x26cc4d887849367 0x154c2a089af0626 0x6142d482850eea 0x14540d881b702de) (w 0xc44d1878d0f2a 0x1e44030805d0066 0x22dc31c49a382b2 0x8a405d859b116f)) (q (w 0x26be13b8775012a 0x261a4d8c5ed0b99 0x4fc4d749b58462 0x261e15f8986935f) (w 0x26d44d789b7849e 0x1dc40ac879107ce 0x26cc3c284e902be 0x1e042288769002e))))))) (q (q (q (q (q (q (w 0x26be4d1876d063e 0x21624dbc9b5136d 0x1cbc029806f00ea 0x261c12a49b98e96) (w 0x11342298087136a 0x1e4401789af0efa 0x1db40af877102b2 0x26b43c849879346)) (q (w 0x19b439186349347 0x26ee12f80bb135f 0x261e37289871345 0xbc4d1c08704ad) (w 0x26fe18f8400937b 0x151c4e0c32109d5 0x261e4c387948a8f 0x17524e1c17509f9))) (q (q (w 0xc4c20b49c58a7e 0xb3412f49c788fe 0x1dd44e5c0951393 0x4fc05b49cd845e) (w 0x27461f3859a939f 0x93a4e9c3e70b21 0x1e324eac277045e 0x6dc0b7851510b6)) (q (w 0x275e030805d035a 0x1e642f484bd1331 0x25416582d90f0a 0x1da40b7826104ba) (w 0x9ec14281b10eea 0x18402e815f0eda 0x26662d585a902b2 0x1ac4ecc2bf04a9)))) (q (q (q (w 0x4fc00b80bd13b7 0x18dc0ac84470efa 0xa0c3b482810eda 0x1e544cc87710462) (w 0x1e444c385ff0cde 0x2544ed89ce93bb 0x56411889dd0f0a 0x1da413b87750c6e)) (q (w 0x19bc4cc87710506 0x1e543c889870bfe 0x1ac2cf825493b7 0xc0405e850d0556) (w 0x1df41ae813f065e 0x1e143c684471366 0x5bc0c9819502ea 0xb3412f825d012a))) (q (q (w 0x1dd43b489db0ef2 0xa0413b82830eda 0x1e442d589990ee2 0x1a24337863702b2) (w 0x1e544c385ff0d4e 0x57c4db87709333 0x1e544cc89d70eda 0x5644c385ff0de2)) (q (w 0x1b9c27649878f22 0x1b8c27646018c02 0x2124ccc7210c12 0xbc2df8779057e) (w 0x181c34849b78f22 0x1a4605889b68c0f 0x23364be831f1199 0x1e424dbc13f1275))))) (q (q (q (q (w 0x1ba427649d79306 0x276e1ff86bd0c06 0x14424eec18b0a19 0x103404349df8316) (w 0x1e5401785ed0ba2 0x103634880b113ae 0x16ba348c93d0f19 0x150427649e18502)) (q (w 0x2796228879493c7 0x1df44f3c31f1251 0x27943c0879508a6 0x261c035840d0ed2) (w 0x27a613d826c881b 0x16f42e684930f11 0x154c4c187910bda 0x279c3c080330062))) (q (q (w 0x279e3be8791130e 0x19824f5c32f06f1 0x9ec4b549ed9286 0x13da4f7c06100ba) (w 0x154c2e649f18aaa 0x180c35e83ff08fe 0xc42a084ed0dd2 0x1e044c387910066)) (q (w 0x275c2f689e7089a 0x27ce0a585a293cf 0x17944da825308c2 0x144c4c085850ee2) (w 0xff424f831f0efa 0x11c019802f07f2 0x169420687910092 0x1ba430186bd0b56)))) (q (q (q (w 0x128c26b440d88fe 0x1e244fac3e7136b 0x1e0422684930efa 0x1b942ff86d7081a) (w 0xcc2a985cd08fe 0x1e444f185a50062 0x10363c88983130e 0x1db44fbc2290b25)) (q (w 0xcb41bc49f98502 0x26044fc877093f7 0x27f61fe831f0efa 0x11415f890305e9) (w 0x118c1c849ff808e 0x280602480330a72 0x54c0aa89690a69 0x1242f285cd1402))) (q (q (w 0x10844f682409403 0x1082501c09500ee 0x254502c6090d86 0x222504c6b7140f) (w 0x1140544a0b805e 0x283e04a8420941b 0xffc462c8c50481 0x1dc2509c0771423)) (q (w 0x2856035807704a2 0x97a50bc2ad0ef1 0x25416686050cea 0x1ac4374a198d96) (w 0xbc230849e90df 0x21bc3c244618066 0xa0c06b486f8116 0x21bc3ca8903015a)))))) (q (q (q (q (q (w 0x2b602f805d008a 0x35a437c045015d 0x21bc13e8a1b8112 0x21be02f805d005e) (w 0x4fc2ff8637016d 0x287603b83ff0d72 0x2b43b8886f0ed2 0x22c26687950bda)) (q (w 0x128423f8049008a 0x4fc26d40ad8f02 0x1ae42ff86d710df 0x90a50fc07707fe) (w 0x18143348a2182be 0x1ac3b683ff0d7e 0x287c3b480d1050a 0x288e3c0805f00ba))) (q (q (w 0x1b0c30486d509b5 0x289604a813f0842 0xa0c3ba8a278ed2 0x17b451187711206) (w 0x11fc0248045099a 0x2b605687850942 0x13ba511c2290335 0x1df41bb831302be)) (q (w 0xcbc031805d0672 0x2b605685b09453 0x11405685ed0999 0x27ea056c7950092) (w 0x174024803306a2 0x218c1fe4a2b80c6 0xce418f8a2d883e 0xc2c1558a14945f)))) (q (q (q (w 0x181435c868f07fe 0x136c36b86dd0bfe 0x146409f876d0452 0x114c51587690b56) (w 0x1e043c28a2f0efa 0x1e542728a2b8f1a 0x2b4250847f0b46 0x1b7c33a446188c2)) (q (w 0x2602519c6cb1463 0x8d450b4a099412 0x19a450782410eea 0x1afc30486050d86) (w 0x18164c080770d6e 0x1de45078a331399 0x1dc411782310eea 0x1e143b484550c0a))) (q (q (w 0x28bc3c646058f02 0x1240a7834d0a1a 0x1df42cf87850f02 0x285e197894e939b) (w 0x16ac30284531399 0x1da450484548c0b 0x1dc43ba80af019e 0x181411982370112)) (q (w 0x17c02e8045005e 0x1e543c0878508fe 0x2b605684a108c2 0x13c2230c4e30a69) (w 0x226a302c31f12e6 0x27360af823f1176 0x1c9c504c7150de5 0x19c638a8670946b))))) (q (q (q (q (w 0x135a51bc5b90f11 0x5d427c4a3987ce 0x28f628c876d1477 0x1da251fc0770485) (w 0xdf2437c28310de 0x1741a48513088e 0x8e42d14a4180c6 0x291627385a29487)) (q (w 0x14fc2754a478472 0x16dc52387909493 0x292e3cc85bb0ef2 0x1b5c2ff86b910e5) (w 0x2912527ca39149b 0x1e442dd8779046a 0x1de2528c7990b6e 0xfd45254a538b76))) (q (q (w 0x2b4019802f093e 0x1dd411a82a29497 0x16ec16582d90ef2 0x139c29a4a558bb6) (w 0x296622588fc94af 0x2b452584bd093d 0x13b2056c033005e 0xc4c20a4a4b82be)) (q (w 0x235605188d494b7 0xb2c52ec5550bcd 0x1bbc12e84f914bf 0x28043c8466d8cda) (w 0xb2c52e859294c3 0x15042aa8a6094c7 0x17b42cd85990a7e 0x180c36d84d694c3)))) (q (q (q (w 0xf9c1148a610e16 0x1ac52d4a618efa 0x12845208a6094b7 0x280419789f094c3) (w 0x1504189879106ee 0x57c52584ef0a7e 0x1bbc2f6806300ba 0x180c37486610c12)) (q (w 0x297c18446038cce 0x1dd409f8a3d0452 0x1dc447e82770ed2 0x17fc37786890c06) (w 0x17b433086630c12 0x8c452285528bff 0xc44ff82f50b9e 0x9dc02380450066))) (q (q (w 0x173a301c5ed0b62 0xc2c4fc82ab0a7e 0x1bbc30486870e0a 0x180c2f3855509f2) (w 0x1dd409f81750452 0x16c447e82770ed2 0x8d415046038bda 0xab42e787790a52)) (q (w 0x2c4143823f0556 0x221c33645298ee2 0x198e0ba8609832e 0x14a43b4827d0eea) (w 0x16140c885ed0452 0x1e3402480470bc6 0xbac4c687788a53 0x179c11486630eea)))))))) (q (q (q (q (q (q (q (w 0x180c3b8815f0a52 0x16b42d8851f0bfe 0x29843c681910bda 0x1052294c44307e2) (w 0x11405345ff8652 0x198e1a7843a8c07 0x146413d85150c06 0x16b4294876d050a)) (q (w 0x1242f684430b62 0x139c44a452987e2 0x19b62ab84f68c07 0x2b423f85290f29) (w 0x221e28a876c8a53 0x132a44ac15f047d 0x2b402480450926 0x27e613e80d4931b))) (q (q (w 0x291602f805d0146 0x2632530c6550339 0x20406b45298a52 0x299611882a2931b) (w 0x1c84533c7230e09 0x11424984c894d3 0x2b629480ad0092 0x1082294c9430da9)) (q (w 0xfcc2d14a6b8116 0x289e2288a2694db 0x17414184511319 0x139c2c24a6f80be) (w 0x29c6024804709ca 0x168a539c08b04bd 0x1df2538c46914e2 0xfc44234a7586ee)))) (q (q (q (w 0x29e636f86dc94ef 0x1e62483c13f120d 0x4fc2704a7b8b72 0x13da53fc3e714fb) (w 0x107c364870d0dea 0x1e34541c3391503 0x1de44c88770950b 0x1b7c17582770d1e)) (q (w 0x136451386dd0eea 0xb2c2218785027e 0x1366226877d07ce 0x17b42d785730819) (w 0x17a42aa84d9150a 0x11343be85ed0bca 0x128c53d84430f0a 0x1da43ca84430f0a))) (q (q (w 0x28e226cc0ad08fe 0x279426c4a278db2 0x1e240178033093e 0x1886310804289b3) (w 0x279612f887f04b9 0x97a542c2ab0b9d 0x25450782d91466 0x1e444c389e2950f)) (q (w 0x17942aa86910ae6 0x2a261f884368d23 0x14ea545c529083d 0xb2414b829512d2) (w 0x17b42e785e913fe 0xa56018802f0092 0x25a619c83e706b1 0x1664546c70d0e15))))) (q (q (q (q (w 0x142a548c729151f 0x3443b44a9382fe 0x29bc3b84a958116 0x17b453d4a978ed2) (w 0xa143b64a7b8f12 0xc0c09f82290ed2 0x2a343464a99860a 0xaac54c85911537)) (q (w 0x154c1f385410b9e 0x144c2b9877d0f22 0x155416580310066 0x1c3436d84e0953b) (w 0x16443b4870b027e 0x1df428f83e7050a 0x240c51e8774953f 0x1b9c3798a4b0ee2))) (q (q (w 0x27da550c5190eda 0x1db455087150e12 0x16b42d88a9f0a32 0x1ac2ff4a9f8f1a) (w 0x19943798241147a 0xbac34587750e2a 0x167416487711532 0x173c14a82ab13fe)) (q (w 0xbc0198a9f0a7e 0x1e342aa82cb0062 0x16c42d68a9d0b0a 0x11c02485e50bd2) (w 0x11fc53d8a370f32 0xbd214ac4d9015a 0xd441be44d9857e 0x18c02e80490bff)))) (q (q (q (w 0x28de43d86c88de7 0xcc24f82950f29 0xc7c1ac4295805e 0x100a54cc3e714f7) (w 0x8dc2d14a9d863e 0x1792551c4e51543 0x27c42f24aa58ae6 0x29ea4f8c9210f32)) (q (w 0x1e42355c70d0d56 0x2a8253dc5b709ce 0x2aa61fa8aa789ce 0x2aae2d181530a6d) (w 0x29da33bc6930ced 0x1c543544a778882 0x1bd42af84fe955b 0x5d412f86730e1a))) (q (q (w 0x1e3405382850eda 0x1dd4197808b008a 0x97c51886ac89ff 0x1df41f3831f06b2) (w 0x22c2d884ff1482 0x10e421b832f05b2 0xfd43ca84930f02 0x1dd405682950f0a)) (q (w 0xf9c355867289ff 0xcbc3c08a410efa 0x1624555898a8d57 0x12412f8a7b0d56) (w 0x1dd404583f5008e 0xb6427f85c50f32 0x10dc21c84930eea 0xa543c2879507ea)))))) (q (q (q (q (q (w 0x18e227fc799015a 0x294427f46ab8e2a 0x13fe3c2829507ea 0x29c42c2853108f9) (w 0x10dc2d685010b3e 0x2b41fa80490bca 0x13fc2f682950f0a 0xbd452180470f2a)) (q (w 0x17b42f485b104c6 0x11c022843909fe 0xa543c283f5015a 0x16ec3cc44ff8f2a) (w 0xd6448386a89317 0x1da423f83e71366 0x13fc223877d0896 0x1aa63c28795065e))) (q (q (w 0x942483c8fb09d5 0x1dc3b88277057e 0x1ba438686bd0806 0x25844d9898709de) (w 0xcc1c980a7010e 0x1e04022802f0092 0x10fc2cf844b0ed2 0x124c23f84e707ea)) (q (w 0x1e5414a86a909fe 0x29a4b0c785015a 0x1aa421f8045046e 0xfd44b085a3015a) (w 0x1e143ca84ff0896 0x17a44eb44ff852a 0x11413b82bf05ea 0x18143be46a9808e)))) (q (q (q (w 0x1dc403b876908a6 0x15042a985cf0d52 0xc4019898713ce 0x2b423f85af0f22) (w 0xa542498781081a 0x17b44c1440d89fe 0x10363c8840d0c0b 0x16b2354c7150dcd)) (q (w 0x8d42d146058c0a 0x1034302879092c3 0x181646584ea881b 0x150424989750f01) (w 0x1e4420685130efa 0x28e2206c29508fe 0x2a924ebc799095a 0x1b5c4eb8a318bda))) (q (q (w 0xc7c1fe86b90e3e 0x2b423f84930f02 0x1df420684ff052a 0x1c5435d4a518a26) (w 0x1c8c361842294e3 0xcbc3b486b7012a 0xdfc1bc84531302 0x275a557c06300ba)) (q (w 0xff42b986b91262 0x1df41a6831f0a12 0x1dd41198771155e 0x124019832d046e) (w 0x168c3c084e30836 0x103427184ff08fe 0x24c614a849314a2 0x73c29d85cb054d))))) (q (q (q (q (w 0x28e4197897694a3 0x1c8c36386d5083e 0x17439387210e2a 0x262c3bc497780c6) (w 0x1684233846914a2 0x103414a84e31262 0x103620680ad1462 0x1e62498c23504e1)) (q (w 0x262e2aa855f0bca 0x174197833914e9 0x8a42cd4a3180c6 0x260a53ac53f14a3) (w 0x1243c8858510a2 0x33c3b44983808e 0x21bc03580b30116 0x1b541ff842109b6))) (q (q (w 0x1c5439186bb0d8e 0x17c02e87270e42 0xa84234852c90df 0xafc11a82a30b9e) (w 0xb2c16c87790eea 0x11fc43785db0b76 0x1e043cc84ad0abe 0x10343c682950926)) (q (w 0x8d4515452d89fe 0x106c2ed82d90eea 0x11fc3cc84ad0abe 0x10343c682950926) (w 0x275c3be486f89fe 0x1c8c35d86d51302 0x275e39387210e2a 0x1dc44eb886f14a5)))) (q (q (q (w 0x2b44c187990a5a 0xa54249878108fe 0x295a296c4ff081a 0x13fc2568a5508d6) (w 0x10343c6855f052a 0x136c059876890df 0x1b5420184530842 0xc4c19386bb0d8e)) (q (w 0x1c844bb87150e46 0x17142d2886f0e4e 0x1624256852d0b92 0x11c02480330f32) (w 0xa5424987811306 0x11fc05684ff081a 0xc9e09f83048167 0x14b637385ed0d21))) (q (q (w 0x10343c685ed13e1 0x153427646bb815a 0x2ec0ca89b90e43 0x1db419089cf09f2) (w 0xcf420e83790a32 0x18c02e86bb065e 0x1da409f86390dce 0x262c296877d08a6)) (q (w 0x124c3c080b30bda 0x2b427f840d0f1a 0x1e041fe8313052a 0x14b614a847f0926) (w 0x1dd4155822f1429 0x1dc42d58a3d064e 0x114c4c083790ed2 0xcbc19c83130efa))))))) (q (q (q (q (q (q (w 0x1a2c27b83fd07fe 0x26f231cc06300ba 0x14fc13b86bb90a6 0xaac15685cf0ee2) (w 0x1de436f868f064e 0x1dd426d82eb0dba 0x114c3b48a0f027e 0x14b420f83390efa)) (q (w 0x18e438a86e70d8e 0x11fc27f84930f02 0xb2c206878d1316 0x2cc2f680ad0bd2) (w 0x267c3b6452d852a 0x14fc27585930452 0x1da419382ab0b9e 0x1ba4348877d08a6))) (q (q (w 0x1c7c38686890e0e 0x13fc29686b90d7a 0xb2c206878d1316 0x2cc2f680ad0bd2) (w 0x14fc4fe86ba8a5b 0x1dc419382ab0b9e 0x1df422989810ed2 0x1c1434383fd063e)) (q (w 0x1c7c39186e50d72 0x1e0429686f10dde 0x1e344c5847f0926 0x2b42f482cb081a) (w 0x2ce05985ed052a 0xd64296c8c307f9 0xf9c19c8639863e 0x1afc4748a288d23)))) (q (q (q (w 0xc4c28c83fd0eda 0x2a041978a3106fa 0x12b42af8a2f0efa 0x2a5235dc06300ba) (w 0xffc211806b00ee 0x1c7c38686b90d92 0x28c427b86f10dea 0x1e642f6898b065a)) (q (w 0x17c02e80330d76 0x14fc54f46b98f02 0x17a44c589ff0b9e 0x28c235dc78d0bda) (w 0x157c54086bf865a 0x1dc435d8799095a 0x2b4019847f0d72 0x2cc27f82950926))) (q (q (w 0xff2056c40d0f1a 0xb2c2f540b3927e 0x188c3808632852b 0x1e52206c043013a) (w 0x119c55544ff815a 0xad411f46238a6a 0x13aa35cc15b0c67 0x200a35dc4f7122e)) (q (w 0x1aea363c827089a 0x22ec11f46dd8672 0x187638b861c8dcb 0x1b9e0af86e51495) (w 0x1ba617984c70bd1 0x1bd61f884430825 0x902391c2f100a1 0x3fc0744853921a))))) (q (q (q (q (w 0x57c18f80b290df 0x1fc42e0880e9187 0x11f424b839291d3 0x24fe093891788ee) (w 0x1ab436f86f709ed 0x25de2df87ee8d5b 0x20921aac35509ad 0xb3412e49818b82)) (q (w 0x262e08480869307 0xbda4cfc253049e 0xe416449b9825e 0xee420f49bd806e) (w 0xea4e7c4ab09be 0x3aa4ebc49d0936 0x8d415082a705d2 0x277627289dc93e3))) (q (q (w 0xc14361c8ef0d85 0x2262477c13f141e 0xea4fec12b025e 0x11d40f980ff110a) (w 0x124c2e8896d13ff 0xd42a94a1587e6 0x62c1384a29806e 0x28be0c282689457)) (q (w 0x182a0c9c19309d9 0x2172518c0430c3a 0x28f615482a101fe 0x203a529c4ad0841) (w 0x299c3774a558b72 0x168a533c5910ddf 0x12f42f54a9587ea 0x203c2de8812953f)))) (q (q (q (w 0x2abe28c85b29557 0xa82558c2310541 0x111c2da4ab3839e 0x7941504ab58a32) (w 0x2ae622985b2956f 0x1e92454c8a9141d 0x114c06a4abb812a 0xcbc2844abd803e)) (q (w 0x5341504abf8aaa 0x3f40444ac1829e 0x146422985b49587 0x2b1e28c85ae958b) (w 0xa564c1cd0541 0x28cc21245f58bea 0x2a0a565c09504c2 0x2b362f485550942))) (q (q (w 0x1c2e385870d0db5 0x186601686d30c31 0x2b3e103820504b9 0xa8230ec61d0085) (w 0x212c2e74ad1838e 0x2b562db881295a7 0x199237dc71f0df5 0x7c06b46658e2a)) (q (w 0x2b661fa843695af 0x14d256dc4e30a21 0x2b761c784e30aea 0x14ea56fc34b0a21) (w 0x8d45174ae1871e 0x2b961d2839295c7 0x8aa0a0c05f0281 0x17c0a1422b80c2)))))) (q (q (q (q (q (w 0x8b6030822c8287 0xfba1f5c06307d5 0x18c1f643ef80c6 0x27be28a89ee87db) (w 0x1ea522c44b1489 0x1400e407b800e 0x660028018803b 0x224a00dc0050035)) (q (w 0x2c191489389ca 0xd0600983408647 0x5e21a1c0130685 0x3c04e41798022) (w 0x58e0048162813b 0x2af2472c23111c9 0x8dc5154abd850a 0x2b161428ac49457))) (q (q (w 0x2802573c5571279 0x8dc1324a018bda 0x2116008884484cb 0xa43fc00f10fd) (w 0x17ec00145f98bf2 0x17ee30b802c8007 0xb230ac6150059 0x1894021402d8c36)) (q (w 0x185e31580688087 0x78a034c62900d1 0x197c10441e38cba 0x186e34d83108413) (w 0xc42312c6970621 0x1a6418846298d2a 0x18ae38e85c28623 0x8222e1c7190b85)))) (q (q (q (w 0x1c3418842098e1a 0x197636f86ca8623 0x18fa30dc6df0c35 0x1a4c30b463f8d26) (w 0x197e38f867a8c2f 0x1a233dc71f0d9d 0x1c7c31440698e3e 0x189638a86248c53)) (q (w 0x195a317c7170c5d 0x1c6c32c46578e2e 0x1a4e38d86b28cb3 0x183a2e1c71b0b85) (w 0x1c4c316460f8e26 0x18c638986308c5b 0x17e2322c7130c89 0x1c042fd45f98e26))) (q (q (w 0x10e36980428bf7 0xb2001c6850005 0x3400e402d8d0a 0x660068018803b) (w 0x7200dc00d0035 0x15400c401d80aa 0x6e02a801a8033 0x1a1626e870b0b35)) (q (w 0x6a34ac15d09d9 0x1a5e0ba819b141e 0x1a6612e88f10605 0x14f234dc2cd02ea) (w 0xc0a359c53503d2 0x144c2d946cb859a 0x1f22369c44d0d9f 0x148236fc79d04fa))))) (q (q (q (q (w 0x1c06285851106d2 0x1c3620a810b0821 0x1c4e3d480950fc9 0x9238ac0e908f5) (w 0x8cc128402580ba 0x168c0a5824e8e2f 0x28cc13047198466 0x4b4054471b8842)) (q (w 0x1c7e11985a28e3b 0x12c2664ae989ce 0x2bb61eb858915d7 0x1f1c41789c30fd9) (w 0xf9c00b835e95df 0x2bce09480e895e3 0x144257ac3c907d9 0x85c0ab4af78312))) (q (q (w 0x2542124af98426 0xf941ef861295f7 0x28f60e78a3c95fb 0xf261e483d306f9) (w 0x20a20e0c1c10a71 0x206257fc8210946 0x2bfe57f84a7095a 0x2c062dd85b90fe9)) (q (w 0x1f4244ac2ad1129 0xff2581c7d30946 0x1a8a582c48b0642 0x14fc2e640038006) (w 0x16ec2e088288d47 0x2c2613e85ae960f 0x142585c2290d35 0x15c26f47898f12)))) (q (q (q (w 0x144c2d64b0d80b6 0x2c461f3835e961f 0x1144589c27d0b61 0x2c5e2a285f6962b) (w 0x274258cc44f06e9 0xf541a64b1b8452 0x2c7e171825e963b 0x28e2590c2290605)) (q (w 0x43424f4b238a52 0x2c9e49983fc964b 0x26a2594c3e7100d 0x28c1354b2b8452) (w 0xf861f084d6965b 0x10e2597c1731085 0xfc42228b318146 0x13bc52d82429667))) (q (q (w 0x1fb252dc8f911fe 0x26a436587b104fa 0x296e0af8a5a966b 0x2cde3c5875f0c25) (w 0xd0a59cc4430b59 0x12044394343861a 0xf8624583e09677 0x2cf603b88c712fd)) (q (w 0x90a59fca7107f9 0x256431d4b419176 0x123424585f69687 0x2d1e1d88328968b) (w 0x104c20b8b49889a 0x11ea5a5c3f30926 0x42401d888515e6 0x7cc1f98a151696))))))))) (q (q (q (q (q (q (q (q (w 0x285624985d10b9a 0x11da5a5c3cf15c9 0x27fe2e885cd13fe 0x16425a6c15f09e1) (w 0xd825a7c54b07ca 0x1e41204b51802e 0xc125aac2b316a7 0x2d661568b57826e)) (q (w 0x2d6e27381c50a6d 0xc9c5aec9010481 0x88457e4b5f80ee 0xdfa110c5930b22) (w 0x114c5874b61888e 0x2d9603b8a9c96c7 0x13c25b3c447161d 0x29143c24b69863e))) (q (q (w 0xff25b5c7750ed2 0xc842014317862e 0x18744208611168a 0x7f4102819696db) (w 0x15402c819c83fb 0x2dc62258b1296df 0x2d7a5b9c2cd0fd9 0x19340cb4b75855a)) (q (w 0x18445a2831696ef 0x187442086210bf2 0x21cc497896496f3 0x256403b8017063e) (w 0x19a431e88cf0cce 0x25965a2897e925f 0xc5e30883170be9 0xd625bdc31f06b9)))) (q (q (q (w 0xaac2e84b7d865e 0x2f25c0c47f16ff 0x157c3ea4b8380ea 0x2e1e2dd87da970b) (w 0xc5e30e83171081 0x2e261fa844b1661 0x2e2e334863d0171 0x136a5c6c3dd09bd)) (q (w 0x12ac4204b8f94f2 0xcd41ad4b918236 0x19c06e435b87ba 0x1dc40284067822a) (w 0xf7600c835e822b 0x1dea159c2b3132d 0x2d14420499786be 0x3458887569727))) (q (q (w 0xd0c1b04b118026 0x2121a1c01706be 0x61c1344b9581fa 0x6660af8198972f) (w 0x2e6626f839b09b5 0x11ea5cdc12908f5 0x150c2c84b9d972a 0xb4c4c94b9f87c6)) (q (w 0x2e8e03c83fe9743 0x2e6c23a4ba5891a 0x1bd45ca896c9737 0x2ea61b18328974f) (w 0x2c825d5c54d0b25 0x111c4234bad855a 0x2ebe2e28474908f 0x27e6051844b13f1))))) (q (q (q (q (w 0x352367c4530d9d 0x24425d8c0a30896 0x25645884bb38a26 0x1a925dac4250d92) (w 0x16c57e4bb79286 0xfc41f98afe9773 0xfcc24984129777 0x2efe2228412977b)) (q (w 0x2f061f884410821 0x1382198c331083d 0x20d25e1c4d70226 0x2edc1ac4bc58b76) (w 0x2f2630386e0978f 0x20825e5c60f0c29 0xb2c5d8826f14d6 0x5bc3f687b10266))) (q (q (w 0xc2c59a8303002a 0x6740cb86cb1352 0x23fc32889430d12 0x57c44a86670cc2) (w 0x2f363e38229055a 0x2e425e7c33906b1 0x20842a5854d0bee 0x4f42698bb10b36)) (q (w 0x80c3f687b10266 0xc2c59a8303002a 0x6740cb86cb1352 0x23fc54686510d12) (w 0x2f340af88950cce 0x1d245e282ad0452 0x16ec3e387970eca 0x2ec61d28328966b)))) (q (q (q (w 0x166a5e6c13f0611 0x2cd45c34bd18a96 0x2e5e11b8b96966b 0x2d32243c48707f9) (w 0x108a5a6c3210a96 0x2dba5e9c013001e 0x1642cc4bd582be 0x57c4f14bd780b6)) (q (w 0x2f661e6834c93c7 0x7cc1644bdb8a6a 0x19e320806697bb 0x1cc25efc63f0d99) (w 0x1446e88b31716 0x7540de4007800e 0x1541b0877a837b 0xf4c1a741d580b6))) (q (q (w 0x1b412048b38876 0x61413d81b29717 0x97c101826097c3 0xefc08d884097c7) (w 0x2f9609280a68237 0x46e00985f70235 0xa825f3c27704d1 0xb5c30e4be985d6)) (q (w 0x1c1a5f5c25f17c6 0x2fbe4fb8bed91f2 0x6ea5f8c55909d6 0x79c15441ff83fe) (w 0x21a43374bf38546 0x269a5fac25f10d3 0x231420049a78672 0x12044bf48c580ee)))))) (q (q (q (q (q (w 0xb0c1d8803a97ef 0x124c2e885cd0582 0x16f44194bf9942a 0xb14163803a97f7) (w 0xcf419f884297fb 0x30061e3835097ff 0x13f449cc93906bd 0x13f2601c339002e)) (q (w 0x301e2118c05946e 0xa0c604c08104a1 0x30360b084ec9817 0xc12607c1230281) (w 0xf3c23d4c119792 0xc8418c88589827 0x305e289834c982b 0x222a60cc5730bcd))) (q (q (w 0x2c8c4bd4c1b8abe 0x34c08f81409647 0x1a2c1814c1d81ae 0x307e0af82290c02) (w 0x13c2365c2290d95 0x5d40cb4b419682 0x308e11481969843 0x112c612c2850b61)) (q (w 0x22f60af88bc984f 0x24be0af892f0485 0x35c06980a10281 0x30ae55683609853) (w 0x30b609781290549 0x14da617c2d904b9 0x77c3094c31839a 0x5843194c33840a)))) (q (q (q (w 0x17dc08c88408c67 0x88c5678592986b 0x30e62248438986f 0x30ee07d80f707fd) (w 0xc1407a80f107fd 0xe6c1fe40f19876 0x3cc18143998732 0x159449340f38612)) (q (w 0x249e1688b588737 0x13da5acc09b0841 0xc3c1c14c3b867e 0x1a0e2fd8682987b) (w 0x124c61fc3f3082d 0xb94048825e9883 0x2e44d7826085cb 0x24be03b892e9887))) (q (q (w 0x283a622c4ab1719 0x23044bf4c478946 0x312e28a85b29893 0x264208fc11f015d) (w 0xcd420f4991859a 0xadc5a944b7896e 0x313610c82f896a7 0xaa2627cbcb0031)) (q (w 0xad412041cd839a 0x185e038861698a3 0x314e15a89a5047d 0xc0a62ac1830a1d) (w 0xad411f81d783ae 0x316617682a098af 0x8a462dc3e70b31 0x317e35484ee98bb))))) (q (q (q (q (w 0xc2a630c2ab064d 0x318e270858f8b1e 0xc0a632ca330845 0xc9a633c20303f2) (w 0x11b41c84c698596 0x4fc03b80b688db 0xc0c30386c098d7 0x31be17585ea98db)) (q (w 0x17aa638c20b0455 0x2f82639c5790982 0x128c2104be18a2a 0xb6c16e861298eb) (w 0xad41118bb898ef 0x31ee09b861298f3 0x9c263ec2170bcd 0xb2c2f44c7f814a))) (q (q (w 0x23460af88d09903 0x65a641c8f91135 0x1082112c22502ba 0x10e225ac093096a) (w 0x128c20f4c85897e 0x2a2644c339190f 0x297c1814c8b824a 0x30c252fc22913ee)) (q (w 0x2da618c4e30aee 0x57442c4c8d812a 0x2da648c4ed191f 0x324e04984210226) (w 0x7f60b981fd09f1 0x21040cb81db0bed 0xefc2104b2f965e 0x7f459743bf8846)))) (q (q (q (w 0x215a597cc8f1922 0x135a42bc3210632 0xb742ed4c95895a 0x12b45434c978972) (w 0x138c2b985109933 0x327608080ea9937 0x13aa64fc1ed0455 0x113c0424ca191f2)) (q (w 0x2dfe5bf82409947 0x2f44b2860d0039 0x259603b813f18a2 0x107a652c0530e5e) (w 0x89c3094ca7861a 0x6c42d581ac9953 0x274a655c06100ba 0x155427c8a090e12))) (q (q (w 0xbac1644cad8a7e 0x168a657c031005e 0x139c0a6853d08da 0x154c0248851029e) (w 0x1df465680310066 0x5bc28a878d0a32 0x1f2458587ca88db 0x1f5a656c7b30faa)) (q (w 0x4240424cb18aae 0x32d609580a89967 0x168465bc26904da 0x4f424684da9973) (w 0xf942458c949977 0x32fe3b48050997b 0x32ec660c93307fd 0x304c4b64cc380f2))))))) (q (q (q (q (q (q (w 0x20c0754c1387e6 0x331e0c5850a998b 0x3326005800909e1 0x22c4665c12d014d) (w 0x1dd402848b194ee 0x333e0c1850a999b 0x334642582c70ba1 0xea669c2311811)) (q (w 0x104266ac3b3021a 0x8266bc3f10886 0x22fa66cc2810506 0x17f43814cdb8a2a) (w 0x1c0e0f9803a8bfb 0xaf615d82bd0075 0x1c0a66ec231049e 0x1c0e129824f0212))) (q (q (w 0x2ac266fc1cf0a75 0x9ec2d74ab1857e 0x57c4b8889499c3 0x338e43d891c92e3) (w 0x107a672c0810825 0x35235fc0330d7e 0x250c25b4ce7815e 0x1740228ce6896f)) (q (w 0x2fb42754ce980be 0xc7c676c59119d7 0x17b43cc4cef87ce 0x154c4d84a7b94f6) (w 0x1734273855299e3 0x2b4018803314f6 0x9c40d1826a94f7 0x1754155830299e7)))) (q (q (q (w 0x1e5267ac53f0b1a 0x4d426d4a7b94f6 0x16e454a8788826b 0x21d267bc779046a) (w 0xbdc4704cf990aa 0x5bc1978aca99f7 0x27bc65585090eea 0xc2a565ca7b0a2a)) (q (w 0x298c1814cfd8452 0x33fe16c887494c7 0x1082473c01711cd 0xaa225cc0930972) (w 0x1a92680c2f9029a 0x32a24a7c339129e 0x14c3978ca98446 0xbc50d4d038e96))) (q (q (w 0x180a50dc05f00ba 0x12401983f30722 0x341e10288409a0b 0x12b443a8a3315f5) (w 0x1e1404286f49a13 0xcbc14287691a12 0x23ac28c837d0b66 0x18c02e802f089a)) (q (w 0x3426056877505b2 0xcc685c32919ad 0x1b5426f4d0d815a 0xb6409f8cf91a1f) (w 0xa146744d11895a 0x1e14688876908a2 0x34243be83e71a1a 0x159c2cc4d098eea))))) (q (q (q (q (w 0xcd43058d030c3a 0xd841ac81370032 0x1a9407884df197a 0x1adc36a87050d0e) (w 0xf9c256874b00a6 0xcbc28a85089a23 0x25ec20f85550f1a 0x29ec45c89430bb6)) (q (w 0x1df418f8d11095a 0x2c41428ce908a6 0x1e140c8877505b2 0x1da2674cd090f02) (w 0x1e142568ce9150e 0x14545494ce98eea 0x176c2aa855f0f1a 0x340a549c2d914f6))) (q (q (w 0xc241f283df05ca 0x29e43038cbb09be 0x1c9c395872d0ce2 0xb9609f82d91526) (w 0x146422388bf0ee1 0x6443be8ca51527 0x340e33286ab14e2 0xd641978a73087d)) (q (w 0x2ab468183e7063e 0x29ce1fa87750ce2 0x2bf43be82b71525 0x21045a284e107ce) (w 0xc1418481d90446 0x1e24539868b0db2 0x128425884b3094e 0x1cbc024813f05ca)))) (q (q (q (w 0x1d2c0298047008a 0x34243c0877505b2 0x5340d642e599d2 0x1e4429b85d5049a) (w 0x157c677853f0a82 0x14543be878d0b12 0x35c50d88bf11d6 0xb943b482850896)) (q (w 0x2b4684878119d2 0x17c02e80470092 0x1e542eb8a7b00c2 0x286e0b78c2e85cb) (w 0x174429f82ab183d 0x27443be4a738b9a 0x23e428587070a26 0x14fc2e384ed1582))) (q (q (w 0x2a4e3b6822914f6 0x2a4c57ec1cf0a6d 0x16ec0af877914e6 0xbe453d8049022a) (w 0xb6402385d7008a 0x13fc3ba82e50eda 0x1de40e78ab094e7 0x15643c88a730b76)) (q (w 0x15542eb82f90f2a 0x157c3c68045008e 0xae4340884094e7 0xe6c0ae815f02e2) (w 0x19c445c84ed185e 0x1c2438285bb0d52 0xaac2ea853f0b26 0x3cc1848303026e)))))) (q (q (q (q (q (w 0x1dd416c874b00a6 0x1db41148a7309fe 0x29043c2468185ca 0x176c1f384ad0efa) (w 0x1a1c54688b90b32 0xb6411486810d1a 0x29cc172876d0eea 0x1be433b8c2e8d03)) (q (w 0x1842549c17509f2 0x1a043ca4ce98a9a 0x1db45398a930f1a 0x2a52172c77505ca) (w 0x1de43c48785046a 0x176c2dd85b9095a 0x29ec02380450092 0x8bc59a87788d03))) (q (q (w 0x14fc4fb4a73846a 0xaac5904d038baa 0x1ca454684ff1a06 0xb94340872d0c0e) (w 0xfd452987848d03 0x73c13689f10116 0x168c017824f028a 0x27bc3ca4d0394f6)) (q (w 0x1a0617286810eda 0x11402485bb19ed 0x136a67bca7b008e 0x1e243c084a70902) (w 0x11402483f507e2 0x8bc5f34d09808e 0x344e53d89609a23 0x329267bccf705c9)))) (q (q (q (w 0x12e4047848b165e 0x114c08a8769143e 0x22c65d86bf1146 0x1cbc02483f914a6) (w 0x1d2c0298047008a 0x1afe3be84ad05ca 0x8a40af8bcd152d 0x1464189876d09de)) (q (w 0x1e0422686f306ee 0x1e34031805d0d7e 0xcf40b7877d0f0a 0x13dc27c832f067e) (w 0x282453c8607127a 0x1aac3278665128e 0x1cac39686a914e2 0x1e1425685db0e4e))) (q (q (w 0x1a043c6879519ee 0x2dac09f8d088d03 0x5b40ab46bf8f0a 0x16244f7818b0de7) (w 0xaa455884730c06 0x16dc3c48791039e 0x11401880490b72 0x8d42eb8a7b008e)) (q (w 0xb2c11a8a7b0b46 0x1a04169877905ca 0x34142d146818f2a 0x2cbe306801a952f) (w 0x13825c6c4b11719 0xc2a1cec3a1073a 0x1a020edc1db03c2 0x157c3c64ca58abe))))) (q (q (q (q (w 0x2cd454b877899ef 0x1b1254bca7b14de 0x33c0458421115e 0x12408a8a0b02be) (w 0x17c02e8047008a 0x31ea457c781063e 0x137c65d8cbd0a9a 0x251c54686d913a2)) (q (w 0x1d2c029872f0d92 0x8a42b38565095a 0x1e4454b87810eda 0x175c4f78a730ab2) (w 0xb94652878d07ce 0x31ee34085550f2a 0x238417b82bf1a05 0x22bc63d84210116))) (q (q (w 0x11c02286cf0efa 0x1e4454b876d095a 0x27bc539827d0ab2 0x15543ca8ca50f1a) (w 0x22be2eb82e50d02 0x33dc53d8513198d 0xb9434087950aaa 0x2a5e4f78cf694e7)) (q (w 0x6745a884e913a1 0x1b6c3278aad151a 0x8a41f384df0db2 0x1db463dc017027e) (w 0x1df44578769095a 0x2a5c17248af94e6 0x22be45787950d02 0x22c6898cfb0ee1)))) (q (q (q (w 0x2f405d86bf00ee 0x1abc4ac863f0db6 0x4fc2eb8047008a 0x9643ca88af16d6) (w 0xf9c5a846bf85ca 0x1df400b831f0d7e 0x1a042aa8a7b1766 0x1e544578b6b0f0a)) (q (w 0x1a0467b82e504b2 0x8bc2d146bf8f02 0xfc437a808514e7 0x29ec017876d0d7e) (w 0x22bc3c28a45015a 0x1e5454b879505ca 0x176a172c2e50d02 0x235c1304681946a))) (q (q (w 0x22be19484188d7f 0x113428985ed0b59 0x33c246bc2e50f32 0xcc289850b0ae6) (w 0xb943cc84ff0062 0x15042c94a3594f6 0x5bc51a8794948b 0xd242118784952f)) (q (w 0x12844284b6b865e 0xb943cc8c7b1767 0x1df43ca89ef0eda 0x261c4574ca5952e) (w 0x2f40ce878100d6 0x1aa4355864f1312 0xf9c11485990e12 0x32942aa85730f22)))))))) (q (q (q (q (q (q (q (w 0x27bc3b6813f002e 0xb943cc80330f2a 0x261e54b877d09fe 0x2e43c4806b187d) (w 0x335c3c2809518ea 0x2d443c083130f2a 0x1aac55689471312 0x11c02280490d52)) (q (w 0x1432652c01707ce 0x1e5428a8d0d069a 0x32944c4876d0f02 0x15042c887090d52) (w 0x15542b9879107ce 0x5bc27f8a7b0092 0x261c3ba8a970efa 0x1e524c3c2e50f32))) (q (q (w 0x2ab41af8017110e 0x261c288832f0a16 0x1df41f3816f14f6 0x64c2cd4887952e) (w 0x1a9c47c87910a82 0x64e1f3801706be 0x14543b68b1b0ef9 0x1e460b78a7b0a16)) (q (w 0xb943cc853f1401 0x14543b681930f22 0x261c288832f0a16 0x2a5c3be816f14f6) (w 0x15c20c9c8870e12 0x64c3ca45718bfa 0x784103811a8327 0x166c2cc80f7063a)))) (q (q (q (w 0x2d441af89a9179a 0x22b43468709017a 0x194c328864f0c7a 0x5c1148c7b0336) (w 0x4fc1f380530e5e 0x67c56587848237 0x142c28484a1085e 0x17342a985730bca)) (q (w 0xcc2f685ad0b5e 0xb943cc8a7b0062 0x46c3b6851509fe 0x1df208dc7950326) (w 0x67e3ca811b11ae 0x144c4f3832d06fd 0x1e54031805d0066 0x1e0403b811b0efa))) (q (q (w 0x2ecc20f41e1833e 0x1dc12186611286 0x1e140cf878102be 0x144c284832f1482) (w 0x29ec08d877d0f2a 0xb943cc81e10ae6 0x9845198b6a840f 0x27bc121c775012a)) (q (w 0x1e1428482070eda 0x15cc3ca8a410a26 0xb943cc8a7b03c2 0x78608d877d0326) (w 0x1e6413b85ed0b5d 0x1424121851305ca 0x7843b8819314f6 0x1df452087850a26))))) (q (q (q (q (w 0x141c4fd41938236 0x18c02e8033146a 0x46c3be8513033e 0x5144cf411b8326) (w 0x46e08d87948327 0x64a0cfc42d1419 0x228c236851f089a 0x240c2d185af033e)) (q (w 0x2c453d822f04ee 0x67e17287990236 0xf9c1408ab50ef9 0x27dc2c887850eda) (w 0x1a343388a8d10ea 0x179c18285550d16 0x67c3ba84d9059a 0x11c02282bf0ef2))) (q (q (w 0x17342e882ab0a7e 0xb943cc84ff0bda 0x11b40d6419f827e 0x786030805d0b5e) (w 0xde460383390ef9 0x26cc3c28351012a 0x1240b781a30b5a 0x46c3c6806300ba)) (q (w 0x22ba031c7750626 0x1df418f8781010a 0xcc0d88cab0a32 0xce030805d005e) (w 0x784019827b00c5 0x13b4275876d02b2 0x11402481151496 0x2c41728799008e)))) (q (q (q (w 0x17b42e6819f0a7e 0xb943cc84ff0f2a 0x1e642f687948067 0x2ffc57d406185ca) (w 0x1dc3c086f50f0a 0x1dd416b824100d6 0x1cbc0ac81e104f6 0xb943cc874b00a6)) (q (w 0x1b8c4a1811b0f1a 0x1bb43358b8b00c2 0x8fc0af876d0066 0x11c0228049022a) (w 0x128418581fb0cd6 0xaac18282cb0bd2 0x4fc27f85cd0ba2 0xcc3ca86ed0c0e))) (q (q (w 0x67c03082e50f32 0xb5c18240338f2a 0xff208dc13700c7 0x67e00c860d168a) (w 0x18aa0fdc17d04d1 0x23041fe42078c32 0x10b61fa88b48487 0x104a26cc08104a9)) (q (w 0x28c400c44ff889e 0xae634182b88bfb 0x93a315c2bf0ba9 0x10145054683828e) (w 0xb2403085d0880b 0xc4017822f046a 0xb223a5c795015a 0x1744018802f0472)))))) (q (q (q (q (q (w 0x2b417287990bda 0x112c057402f8f2a 0x17402280cf01ae 0xbc141874b00be) (w 0xc601987690f2a 0x1e0422988cd0ef9 0xcc3b4879514de 0x1d2e017803100d6)) (q (w 0x1da43a585ed11f9 0xb943cc87950066 0xc412489c5005e 0xbe3ca80ad005e) (w 0x2b429f80610b99 0x2a3452840318f2a 0x78435e876d00c3 0xc4035824d0802))) (q (q (w 0x2b414185cd0ba2 0xf9c5378781063e 0x1e6447e84530efa 0x1e54019876905ca) (w 0x641138bca83c3 0x29444e8848b091a 0x22b438383fd06c2 0x2da437588f9119e)) (q (w 0xf9c0f0825302b2 0x1e04229877d063e 0x1cbc1418a6f11fa 0xc4019876900a6) (w 0x9a2029c02f0f2a 0x112c23680af195e 0xa142d885af019e 0x1da402f805d008a)))) (q (q (q (w 0x173401785d10066 0xb943cc8795015a 0x1a2c3848a5e80bb 0x1743b6815f0c02) (w 0x2b42e882ab0062 0x4543ca82e50f32 0x124023804500a6 0x1db41658c1e80bb)) (q (w 0x16c426482850bd2 0x282c20283f307e2 0x124029811500ba 0xcc3b48047008a) (w 0xbc53d85a30062 0x1e6405685d10556 0x1e542f6879505ca 0x234a017c2e50f32))) (q (q (w 0x9fc129403182de 0x8bc4cf40338102 0x28c13a826c808b 0xbac1344047845e) (w 0x10ac2d64049846a 0xce4356835880a7 0x17e31f86c080bb 0x1a244d440ad816e)) (q (w 0x242a0f0c22911fe 0xbc0284249805e 0xd3a202c95d05cb 0x8d45f4442b879a) (w 0x1ab62738cde88db 0x2cda397c4e515ed 0x155c541474b8e86 0x1db60098bfe8ed3))))) (q (q (q (q (w 0x323a3b8c00910ad 0x13c2c147758012 0x3f401d45818b02 0x15246064583805e) (w 0x1de62a08bf08a93 0x1df601784c700a1 0x6d23c0c21705c9 0x57c59e4785803e)) (q (w 0x1e4609588908f1b 0xcb23cac20b0369 0x1e661bd837d0756 0x21d230bc6170ee1) (w 0x26bc05b485790d2 0x25403b813f10ea 0x221e10c858490d3 0xc7c1f38bc712f5))) (q (q (w 0x15ec2f348b58672 0x13142bc85e491a7 0x234e17888d291af 0x242e44a89011759) (w 0xfaa4aec18104d1 0x1f521d1c3c50746 0x4ac17a43c59962 0x26ce0af87b6930f)) (q (w 0x1b724e2c3a70725 0x15a454946dd863e 0x27be2dd87ca93cf 0x10aa4fdc17f0365) (w 0x4dc5dc4a01888e 0x283629f89749417 0x8251acb350f95 0x18720d4c02f0352)))) (q (q (q (w 0xd62520c611186e 0x1f5a18ec3e3063a 0x22ac4f243e38b7e 0x297e2dc87d293cb) (w 0xa9a537c345086d 0x49c23b4a7b81ca 0x2b2e2dc87da952f 0x210254bc12f152d)) (q (w 0x16dc3ed4af78966 0x2cde09280e895f7 0x229a5b5c57f0bd5 0xf341c848a78a2e) (w 0x1974256897a9767 0x33442e64be98dee 0x2ff45694bf1805e 0x2ffe01784970932))) (q (q (w 0x8bc1288277104d 0x1dd403289c8991f 0xc842e0875d0f0e 0x90c27683ff0632) (w 0x1a243548a710ce2 0xb341148bcd0d16 0xa0c14087a90f7e 0x1f9441387170b82)) (q (w 0x3bc29f847f191e 0x127440785cf0216 0x17045f88bff15a6 0x32c4cf4c8f805e) (w 0xa040d682530b62 0xbcc3f28b0b0f7e 0x15cc0a380511046 0x84c0a9814d0af2))))))) (q (q (q (q (q (q (w 0x31c4273853b0a6a 0x1ea2028c02f0556 0x200c47787bf158a 0x1f9459182cd1616) (w 0x4b426388e11032 0xf5c411857b0f12 0x17a460c85e70942 0x275c155847f00a2)) (q (w 0xb142e58bfd074e 0x2ffc58385c1191e 0x1704413802f17e2 0x267a028cbf117fe) (w 0x1edc21e82810896 0x13dc0ba832f0ff6 0x32e35b889d09f2 0x2a343c4c2271755))) (q (q (w 0xc142fc868d0c2a 0x23be09f807500de 0x23bc3d082830ff5 0xffc18c806b04a6) (w 0x1d5439c877707fa 0x2eae47e87a091df 0xfdc0a380cb11dd 0x139c1198ae90a76)) (q (w 0xb94179812b0fba 0x15e42b985e30fee 0xb2c52b85550432 0xe9c1ca82ab08fe) (w 0xb144eb87f117fa 0x2fc45ff8b010ffa 0xbc02885cf057e 0x2ba426383f68197)))) (q (q (q (w 0x15e417288ef8bd2 0x139c29d85350426 0x2ff41d382c513ae 0x2fc45ff8b010ffa) (w 0x32c02885cf057e 0x211427c40cb805e 0x13e40ba87dc991f 0x1fdc44e88ef05e6)) (q (w 0x15ec2b986e305ca 0xe4429e84ed0aaa 0x51c0b388d70f6e 0x2ba412a83f702b2) (w 0xecc29f84e70466 0x212c24e810b0b96 0x2ffc58087fd0196 0x146017805117e2))) (q (q (w 0x1fac40f88750f5d 0x32960e782a691df 0x212c08080510462 0xbc5f880cb0b96) (w 0x32e16c85da80a3 0x24722e5c49108f5 0x108a340c55f0d02 0xbec11f4bc7978e)) (q (w 0x1954335825d032e 0x13bc37186ed10aa 0x17aa17dc17502be 0x32ae17682a10426) (w 0x11d4657c101166d 0x32c61fa847d085a 0x1e442854cc787a2 0x1e46017826d0a1a))))) (q (q (q (q (w 0xec430838d08f1 0xbc16182c10532 0x10fc22480a699a3 0x212c29b4cdf886e) (w 0x4bc3914cf1805e 0xbc2f385e5122a 0xdd422980208e47 0xdd6017851306f2)) (q (w 0x33de0f981f104ad 0x97a15ec02f0579 0x275a67dc66d10fa 0x1ae42fb49d7805e) (w 0x21ae017886a9a07 0x104a682c1f104a9 0x4140838c090b42 0x168441c41078102))) (q (q (w 0xfc422284149a13 0x1254248803a9a1b 0xd1c2874491805e 0xa840938c9c9a27) (w 0xbc42f4c9d854e 0x212e017884a90bf 0xea42ec02f10b9 0xbc448403b805e)) (q (w 0x8e01780229123 0x223a010c02f0041 0xbc44b488f805e 0x21860178860912f) (w 0x285251ec02f1479 0xbc4ff4a15805e 0x2b4e0178ad293ff 0x2fe25fec02f17f9)))) (q (q (q (w 0xbc66e4bf9805e 0x1c0e017870299bb 0x335266cc02f19b1 0x2bec3eb402f805e) (w 0xb040e182a095f7 0x3356075803b024e 0x27fc3ec85ed170d 0x1fc3e580ed15e6)) (q (w 0x75a68ac44f0826 0xf4c28841d783ba 0x345e2ce857d0bd6 0xea68cc5b91041) (w 0x3aa68dc2c30582 0x179a68ec2a7024e 0x145c1a64d1f8afe 0x348e0f485ce9a43))) (q (q (w 0x14320e5c1cb05c9 0x93a58ec50b163a 0x8a45e64d2582ce 0x34a64cd8bb89a4f) (w 0x26d20e8c1e703a1 0x34ae240831f164e 0x173c2e6849b17f9 0xab448c87f69a5b)) (q (w 0x5f465c4d2f8556 0x16fc2de87f49a63 0x113413d85b29a67 0xb045684d358a32) (w 0x2a262218a8895a3 0x34de13e827b0041 0x34e61818901047d 0x238c47e84530a3d)))))) (q (q (q (q (q (w 0x16740a6853c9a77 0x3941c6803a9a7b 0xfcc4b68d3f88ea 0x34fe69f84769a83) (w 0x335c08483b10075 0x6141364d438dea 0x351e04a8c6a9a8b 0x5260a781490361)) (q (w 0x35262be857f05c9 0x352e0c682f104d1 0x143a6a6c3c70699 0x9cc4ae4d4f8a2e) (w 0x15e42f54d51845e 0x6cc0f5822a9aa7 0x182c00e4d55836a 0xac45dc4d578c3a))) (q (q (w 0x8bc1398d449ab3 0xb942be8ade9ab7 0x28ba6aec18b09ca 0x28aa6afc22f04e6) (w 0x18526b0c0a505e6 0x15d417246458c8a 0x4e45c14d638aee 0x2e0e10c82e48273)) (q (w 0x18526b2c3d7025e 0xba417246a18d42 0xbcc63f42e985ce 0x35260528d4898ff) (w 0x212689c57d1a25 0x29ba386c4150e1a 0x243405b4a6f8882 0xc2a6b3c06b0482)))) (q (q (q (w 0x39c1724d69856e 0x35b617982e49ad7 0xbcc6ae4d6f85e2 0x35245154d7185e2) (w 0x35726a4cd710bd6 0x35766a484c70afe 0x1c8a6b8c2f105c9 0x10d439747239aba)) (q (w 0x1df411b818d04e2 0x131439185e10bba 0x2fba6a4cd490e47 0xb926aec9e30a82) (w 0x353a6b9c4c7098a 0x282c1844d4f8692 0x35d60408d0c9417 0x313e09e813f189d))) (q (q (w 0x2ff46bbc16b04ad 0x20420983af13ae 0x33926bac4451aea 0x167c1294d79888a) (w 0x35f62b985ea9af7 0x11ea4fdc16713f5 0x35fe1f98c1315ca 0x25bc29a85411065)) (q (w 0x8c44ec4d818a7e 0xb7c170884093b3 0xb8609280ae85bf 0xaa26c1c21505f1) (w 0x29ea6c2c12b024a 0x211412e4a7b857a 0x36261188b949b0f 0x17526c5c2c30075))))) (q (q (q (w 0x19bc4774d8d8532 0x363e6c6847891df 0x363c1c48d1b0ba9 0x364e30386ec9b23) (w 0x205a6c8c4c11b21 0x9fc0434ad595aa 0x11ea6cac24f04aa 0x17bc2e64d979b1a)) (q (w 0x304a6cdcd911b33 0x12b440f4d9d9b1a 0x1ab42c083d89b3f 0x360460f87da9b43) (w 0x1de44154d818f8e 0x5bc6c086810f82 0x5b4155829702ae 0x365c2ce862b0baa))) (q (w 0x14642c08da10942 0xeac35683630a26 0xcb44b7832b0072 0x364411c82cb0626) (w 0x2979b36 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1472713363241877508),(3,10200981509),(12,145138219417609),(13,145140366901257),(14,145140367032329),(16,11275534473),(17,13423018121),(18,13423149193),(22,15089778950057228369924),(23,130306960498860),(24,1044962122310475815),(25,7859128224800700661913),(29,13691617436),(33,14942214005766452543494),(34,7822248250201748045976),(35,968374537346662553),(36,1148520721666203814),(40,17181794485),(41,9445854489604284637383),(46,4058747614811845632068),(47,2793753),(48,233653469315113),(49,1441184869798641695),(51,1751949734949642263),(52,1878015339741216787),(57,1261037034668236822),(61,10182836931263069331474),(78,10256632915856673923090),(86,1535745066797285396),(89,50583239688228),(101,1720444884026638391),(120,1531399800871174173),(121,175926021586973),(131,65289853400927223747420313),(138,927840490963058740),(141,175925887426591),(143,117659959304343),(154,1585318752055189529),(156,1261054626854281224),(160,10805821596),(161,10805805208),(164,1044933531653185672),(177,1315079681447624741),(188,1324114368627277863),(201,7822248249102035116184),(204,1333094629511577608),(207,6896229735601608885873161007079428),(212,101716705083529),(222,1342130966160039973),(223,7010609527555657932954),(224,8781713157803979694253),(229,129206442090654),(230,8670825501388973662362),(232,1053946229137195179),(234,180333329285137),(235,175926021562405),(237,175929175679008),(240,169878573359129),(241,126941195826498353548836900),(253,855785096552530089),(254,13209201878893743906852),(255,1342104577746755623),(259,2555846080552074081696962081587204),(260,128452426897000134244384806),(272,61146719138570880019747796696910839812),(274,162730741145638),(277,11879694508),(278,11879678120),(289,229254349103172),(292,113262516822174),(306,824258248819531924),(330,140203706269759),(331,4787225613019101914845477365866683),(345,1387141124380139545),(348,188185324230183448801647394820),(350,112162871140533),(367,118477608298068373619736582),(368,117659959255191),(370,13825851550),(372,113262516986039),(381,463908148705927209),(392,1914070528260866115),(395,3791251921785862436483225513303275568256565252),(398,180325074935878),(401,11953868503918762827842),(403,175926021685273),(408,1540282755446284355),(416,12027736546106405347394),(417,6653437517734143567478510691098649),(426,12986931216838931570757),(429,12101455968956655894536),(442,75264155603631956639121576),(460,186922681638989),(461,210015244378174),(462,193521361985568),(465,1712331),(479,188022327468054),(482,1053968768722395188),(484,8560293671679284551816),(494,99141657449598618031161368),(496,1585318751585804361),(497,128654940528692),(501,14027440332),(502,14027440328),(503,14027423944),(514,71939646596776409353797790),(518,1582161660512826952449269436645382),(533,126457461932231),(534,1148538315932745878),(560,1071986469458731210),(566,1148521271623344298),(579,1531273906789916740),(584,121510733455532),(602,1540281106178498585),(603,1860056470931497033),(604,1540300897387798553),(620,7859159751647963676825),(639,8117526774615043678356),(660,2892119),(662,180875837481028),(675,195720251088973),(676,195720250826797),(696,2555858464789129534723152861593606),(704,139654017663206),(705,112161730027669),(711,1441211809578582048),(737,1769983929903431738),(741,8080633286467893411994),(760,1751936540138848260),(761,59379332710420),(762,1769950938648330244),(763,14499483139698522718212),(764,1787965337157812228),(765,14794631044877875544068),(766,193132550251319538200571092998),(767,574473699433001613256558190728),(768,28253716516),(769,130857655943355),(770,22885007428),(771,3547457),(772,633902372935392136912942972964),(775,3252489),(776,14315015698961427202052),(777,1582216129875072045039775274549252),(778,14610163604140780027908),(779,71946189447526627066582140965877841926),(780,14942204997467551956996),(781,1932084926770348099),(782,14351918195407746891782),(783,140204444467390),(784,14610172612439680614406),(785,8781713157805590683867),(786,1896056129751384131),(787,11806163931544514986007),(788,1878041731241902147),(789,129757137559733),(790,3252501),(791,3186967),(792,3252503),(793,20669964333),(796,414377900331573318),(798,3514649),(799,3547417),(800,3186971),(802,10810134324956612395012),(807,3449129),(808,3481897),(810,3547433),(811,3186987),(812,3219755),(814,3514711),(815,3416379),(817,69521204589670402503540886),(818,3449141),(821,3547445),(822,196819762864198),(824,3449143),(827,3547447),(828,3383611),(829,3416411),(833,846777897163571371),(834,3984920108869139955744),(840,463921344993206345),(841,3219787),(842,195720317870121),(843,56830501066711308511998840672438583337),(844,279256165937184806),(845,3800299527601094262825),(848,12064512921968861904900),(849,17181671533),(852,3449189),(853,3449113),(854,129758144315579),(856,3187019),(857,1071985919098699949),(860,169328347815977),(861,495455339551440964),(863,2029326516585909895176),(865,2810177),(867,981904030073307208),(869,1441184870067265577),(871,1121523314298650777),(873,1121523315104096440),(878,4058770141606545367113),(879,9187311813598091051032),(882,196266852524068),(883,59377654865961),(884,1153061706769293471),(887,3023207),(889,68310950437828386891301030),(890,1121517267924459668),(893,3416427),(896,74962182506741867878875302),(897,8744675526429528965284),(901,3023201),(902,7969952822025031942296),(905,8043600154838470156311),(906,66499000698575874298200220),(907,103366442524820),(908,115461338890421),(909,423386197419933718),(910,122609909039255),(911,15168323765),(912,23891124260),(913,1148544913539522743),(919,130857387475119),(933,569483248557709473859642834972),(948,481941791286419529),(950,255041944849009795357267329028),(952,210470662604424519479910858758),(954,188186834760201105790816354310),(958,1148540514956066990),(960,131405465313438),(962,70125113957525223174881433),(964,24696963117),(966,414377898519371801),(968,574474002033287802400930152614),(970,70124745022643199228035208),(972,8560262144282467025032),(1051,7969952822025031950489),(1052,828761849185247380),(1053,8560329690579088072873),(1054,7969961829224420925593),(1055,1044962122311188649),(1056,14462598659850004201478),(1057,193138595101778536932424335364),(1058,2089281327771555914135819929124868),(1059,9187519002281500098761),(1060,9408897944465281007823),(1061,15906726044),(1062,495455339551522886),(1063,140204444598462),(1064,140204444598494),(1065,154485410668564),(1066,3383607),(1067,26296424243129542303227924),(1068,188186834870841032338734891012),(1069,196819762864166),(1070,8781708649255677542556),(1071,130307900022971),(1072,14832853164),(1073,2810197),(1074,1531274456545533971),(1075,129208120131762),(1076,3210116308882340356121),(1077,140202699612334),(1078,9408915967110395953323),(1079,103916332368027),(1080,28413151353713248679927833),(1081,186923151433801),(1082,1396163717401862169),(1083,3481957),(1084,1148548761293119647),(1085,3481959),(1086,2941239),(1087,2089303614319446410256819423412228),(1088,15503868082),(1089,8191345281054270775475),(1090,17181548747),(1091,1076488969238724799),(1092,1616818657256849444),(1093,495452587551006761),(1094,855786745484402842),(1095,130305752391836),(1096,131404995747998),(1097,136904701427881),(1098,169328750534697),(1099,1148549312122773662),(1100,1121518367436087446),(1101,195718774595620),(1102,3383655),(1103,2941237),(1104,9187518998432269516950),(1105,1121496924677259414),(1106,968391031363518614),(1107,8523413693780588830886),(1108,1724930340168327193),(1109,1612476689999913039),(1110,3514697),(1111,8117540287063394943124),(1112,8523364153085176234136),(1113,69521462848593783112138902),(1114,463922444504834121),(1115,3023129),(1116,3383679),(1117,2924853),(1118,37386952450068),(1119,1121523865061073065),(1120,3416405),(1121,414377899861647401),(1122,382843355748802585),(1123,187470289600532),(1124,180875367579668),(1125,2924885),(1126,59379332751380),(1127,3514709),(1128,229251731496980),(1129,1153061708111470767),(1130,968391031162069145),(1131,1153061708111732943),(1132,22817710085),(1133,1153058408234655928),(1134,188421),(1135,1058466323385409690),(1136,1121500773102297238),(1137,1153058409375244441),(1138,104466155479194),(1139,1333105624627839001),(1140,119860996030548),(1141,1121515067961417897),(1142,2629929),(1143,15348808079693894058046),(1144,2629943),(1145,2941281),(1146,2548009),(1147,163281637924902),(1148,3416421),(1149,2924873),(1150,1153058408301502617),(1151,3416373),(1152,2629941),(1153,1153058408301519029),(1154,187473041522761),(1155,22079701060),(1156,3394583759515912765460),(1157,34088820318249),(1158,2531609),(1159,270245116848054277),(1160,8781695141208057897161),(1161,1153061707843354831),(1162,1153061707843297487),(1163,8634076146023964197018),(1164,1148521271623344282),(1165,8781695141208057634985),(1166,196821105041446),(1167,1612345297286537254),(1168,196821105041478),(1169,2916357),(1170,204805),(1171,175925820301343),(1172,382846105064603668),(1173,1144036913717919911),(1174,1121523865061089461),(1175,382846104058011673),(1176,855786745819873430),(1177,2892117),(1178,153933305774088),(1179,170435509993527),(1180,1616836251590639624),(1181,193520355319840),(1182,1612349146651091017),(1183,70730351788228314702274719),(1184,6973698021711395790996),(1185,3383639),(1186,696325),(1187,3449175),(1188,210562785665094),(1189,2531625),(1190,1121523864993988761),(1191,1481740908562669641),(1192,1071983720075149383),(1193,828762948696719399),(1194,108205650081585034662043718),(1195,1040432681274720406),(1196,3481929),(1197,828762948696875158),(1198,7010591510958326538409),(1199,8191340772507713487006),(1200,124258908332215),(1201,9372067505057135509588),(1202,56498437496288963642952000015119286276),(1203,14832795845),(1204,1477237308465422404),(1205,70126220762173494508462216),(1206,999920078253891738),(1207,14228742341),(1208,59377587757097),(1209,196269000269892),(1210,59379802611785),(1211,109963645902920),(1212,1387155418501259289),(1213,1540287703718486089),(1214,195720318197833),(1215,1531274456545533977),(1216,128657491050555),(1217,170428262178854),(1218,1603328201487458345),(1219,860289795624386711),(1220,195720251088969),(1221,116560917364885),(1222,65289853400927223680278664),(1223,153933305790472),(1224,1441184320042999840),(1225,1441185969578876953),(1226,1531270607113986073),(1227,12101964876264102830088),(1228,25703579684),(1229,175925551824927),(1230,170430141227039),(1231,7822248249102035091608),(1232,495455339551580233),(1233,64080005244108909296451736),(1234,175924880646176),(1235,12618036865012607672345),(1236,175925887369241),(1237,169328347684884),(1238,23891632196),(1239,2547993),(1240,140204444582108),(1241,837761893560393765),(1242,1585317652476911696),(1243,193520355319833),(1244,1144036913717919918),(1245,2287643980713353723912),(1246,112712626946228),(1247,186922681573396),(1248,195720318197837),(1249,1612345296145539113),(1250,128657693196491),(1251,959382179283705925),(1252,170428262178838),(1253,1396163717200535577),(1254,382846104527872041),(1255,1585455091161882656),(1256,202317387866160),(1257,202317522370633),(1258,1121499673590669476),(1259,14832804012),(1260,102816485245076),(1261,486439342995439636),(1262,127558852591799),(1263,1071983720075411639),(1264,1153058409375244457),(1265,195720250826793),(1266,487341180215405703909801521443724932988932),(1267,572015983460802601),(1268,9187302805307043135638),(1269,8560226109437798056007),(1270,2810165),(1271,102266662019124),(1272,8043627195683929669788),(1273,14094319781),(1274,1585317652476911689),(1275,202317522370601),(1276,9187446923243293974664),(1277,8560329682882372378760),(1278,1121514519010992287),(1279,1153043565163274450),(1280,9187514495933093601479),(1281,28412966877251568434323481),(1282,227055460081686),(1283,1860038328989442073),(1284,3449191),(1285,6490571638195020065915256388501508),(1286,130298302603337),(1287,1540282755446136857),(1288,414377898989232148),(1289,414377898989232153),(1290,1153058408503091386),(1291,227062506569815),(1292,1544782504903761945),(1293,170435510526007),(1294,414377898519240726),(1295,423388948212391961),(1296,169328347783188),(1297,162730472685576),(1298,423388948346626073),(1299,230903750819913),(1300,15906717853),(1301,127006345191574),(1302,3468402264857574424644),(1303,8523251547150365376681),(1304,9777125665127778091014),(1305,2810167),(1306,1144016572014460980),(1307,2941271),(1308,193520355475529),(1309,1612349146650828841),(1310,8781708649255744790706),(1311,1387155418031357977),(1312,4103759084610776780966226186021081914384891908),(1313,15168323771),(1314,202317522362416),(1315,15772303547),(1316,23892697156),(1317,195720317935657),(1318,194069977014345),(1319,51683221217353),(1320,202317387923497),(1321,188025011888150),(1322,119860995547220),(1323,130857723322570),(1324,1153058408234393753),(1325,15385557452105359728681),(1326,140754602672239),(1327,119858848063540),(1328,1950085029682249736),(1329,111232982473814757773639728),(1330,855787295844245658),(1331,197369720045648),(1332,3137905),(1333,188026622558295),(1334,124259512524978),(1335,8191322759759008489673),(1336,3449173),(1337,124258908299445),(1338,202326044966953),(1339,1040453574143418569),(1340,3514721),(1341,66196215737755668879589533),(1342,193520221159449),(1343,193520221102105),(1344,495452590168531014),(1345,495452590168531017),(1346,17181802557),(1347,572008835561480217),(1348,1121518367436087494),(1349,194070111248454),(1350,3481969),(1351,233653603532848),(1352,210563859349552),(1353,572017632728244265),(1354,124259512541362),(1355,990912328639176863),(1356,180325611806790),(1357,3023169),(1358,1531274456545697812),(1359,1148548761561784510),(1360,15168323767),(1361,15503868087),(1362,1153061708111864030),(1363,15772303543),(1364,129207314866359),(1365,128657491918932),(1366,3449161),(1367,1121515067961442473),(1368,104466155479210),(1369,1058450378654703794),(1370,9445854480257496055977),(1371,7010609527555859259557),(1372,1121523864054464665),(1373,7822104082230603603991),(1374,9187383865151929393302),(1375,1044962122310475847),(1376,104466222637223),(1377,116560313409685),(1378,1153058407294771353),(1379,1153058407294894249),(1380,8670825501939333480623),(1381,139650057068596),(1382,77380661371278630511632457),(1383,170431751839791),(1384,1058450378587521197),(1385,140753260478620),(1386,139653681938516),(1387,65289410679062857581273236),(1388,999919528296767686),(1389,1071985919434211494),(1390,1062978720179642575),(1391,8781690634858913194150),(1392,8707921672962852905130),(1393,8523251548799699968169),(1394,128656686538949),(1395,1612347497383649353),(1396,15772303541),(1397,1144036915261587631),(1398,1144045712428490966),(1399,108208232837426736717086790),(1400,1477220814649892889),(1401,122608030023835),(1402,14966989000),(1403,118479416223113229988134918),(1404,1076484567702298788),(1405,139653681676340),(1406,1071986469458690235),(1407,139652608213087),(1408,14631256191),(1409,981902378591313972),(1410,22817710157),(1411,17047437371),(1412,1153058409375260825),(1413,463903750927867945),(1414,23623090193),(1415,1153058409308422345),(1416,22013345799),(1417,1153058408301519001),(1418,1153058408100192409),(1419,118780983649272328546811908),(1420,70125556787483129102762137),(1421,202317387866153),(1422,8560329705974331408550),(1423,1396185707433091094),(1424,175926021685289),(1425,463922444840394825),(1426,995415378645057725),(1427,194069977014340),(1428,128656283091025),(1429,175925887311897),(1430,7932955736791659724953),(1431,215509111078921),(1432,8191327264458147291289),(1433,999917329071923353),(1434,139650057699387),(1435,102265051635863),(1436,1153058409375523029),(1437,186923084324937),(1438,414377898519330841),(1439,231453372358724),(1440,486426146708422676),(1441,2695449),(1442,14499559723433250127876),(1443,15906439365),(1444,1121526613907513541),(1445,128657827389637),(1446,1603328201755893801),(1447,24696963149),(1448,12101424440460393652249),(1449,169330495365149),(1450,1387155418434150429),(1451,175926021685279),(1452,1540282755446136863),(1453,130857723322541),(1454,176475643224084),(1455,382840057213919257),(1456,75264192528649149941842056),(1457,1153058409308299417),(1458,12544200348022356746265),(1459,1153058409308414153),(1460,1603340846676647972),(1461,1148544913472209071),(1462,462798143642073377909074563627525817286660),(1463,162730472669201),(1464,1153058408234410137),(1465,1144014369366466619),(1466,382840057146810393),(1467,1873523836016967716),(1468,462798143642073377909074563626426305658884),(1469,1477227411921223688),(1470,1477290084553793604),(1471,1387249437482852372),(1472,17180631101),(1473,131405465510046),(1474,1035926878865449012),(1475,139650056806452),(1476,9187478468235586101401),(1477,1387141674135920659),(1478,1585336893124976672),(1479,235851553144864),(1480,118478235595455469220659206),(1481,1886474566522034645188754758746116),(1482,98966449619093),(1483,104465954169007),(1484,193520355352608),(1485,990912328639266975),(1486,66499000698575873895497877),(1487,1657385143193149513),(1488,1441221703706779673),(1489,1531274456545533981),(1490,186922681409565),(1491,616561243064661787781352554648),(1492,128106796474565),(1493,77380439906764760778489880),(1494,1441185969578876969),(1495,9482693929058885583050),(1496,13624737989),(1497,119860459299015),(1498,7379121015682247081991),(1499,2810185),(1500,24482445145825900224364548),(1501,139652272644191),(1502,120411020501140),(1503,8117535783464169840788),(1504,990910129817329860),(1505,193520221159455),(1506,17047683131),(1507,3210093796932524212246),(1508,2892097),(1509,9777116656828877504516),(1510,175926021586969),(1511,12101528030949210136644),(1512,202315508850736),(1513,22951944199),(1514,162731278016529),(1515,24696963089),(1516,117661368910023),(1517,71939794188743398412320967),(1518,1067457028019355804),(1519,2810137),(1520,9187518980837935972488),(1521,170427993677846),(1522,100065961246871),(1523,9187334333254019203238),(1524,1616862092127297609),(1525,117579473290159396143366150),(1526,3023205),(1527,196270208417833),(1528,140753260740789),(1529,855786745484386458),(1530,2287666511357753344020),(1531,1531273906789720089),(1532,1153058408503091397),(1533,139653681234011),(1534,13691756725),(1535,1153050712055963829),(1536,126458200203463),(1537,31133049948873631826493465),(1538,188573156950054),(1539,463918595072901142),(1540,7859159753297432559769),(1541,9187437918794227794073),(1542,195720317935661),(1543,14966595740),(1544,194067963543584),(1545,990912328840634522),(1546,210470662272342588258800156676),(1547,9187528014428490023111),(1548,1153061708111863998),(1549,572013781216305193),(1550,7969822187946138304648),(1551,486422848643440681),(1552,10920936392637465042980),(1553,162730472685604),(1554,1153058408301404313),(1555,1153058408234295449),(1556,65289927187889774153334920),(1557,1896059428487593992),(1558,1004406083547381919),(1559,170432825581606),(1560,1062978720179380399),(1561,151103483226555375015700246368043690672132),(1562,15786164666075751062768738668069830660),(1563,1657495094422855727),(1564,8191322758109136625814),(1565,1612349146651091023),(1566,12175256455500821782597),(1567,990912328840544404),(1568,120410819035284),(1569,2029312998639262662664),(1570,1585314902892421152),(1571,1540281106178695193),(1572,1878051627853062169),(1573,1121523315305283753),(1574,1144045709810909342),(1575,22971214066318568870453252),(1576,169328347815956),(1577,1441321209106374688),(1578,8781695141206178521257),(1579,1441321209710420013),(1580,9408686257138100986026),(1581,202317522083888),(1582,202317522083881),(1583,28253388836),(1584,175934544527385),(1585,12987949039701841117216),(1586,170979897163798),(1587,175925887361063),(1588,175934678728729),(1589,1261054628464893974),(1590,187470893776944),(1591,1148548761762881719),(1592,12819243180),(1593,1148547112294277310),(1594,188022595969046),(1595,2576059161281805723769204740505604),(1596,200564724438556292318079533060),(1597,51681945788441),(1598,1153061705091506343),(1599,9408807852129016660127),(1600,140754602934335),(1601,229253879242788),(1602,8080646800015889784982),(1603,188022595969094),(1604,1540287703517159497),(1605,117658147291287),(1606,10330568524683647590420),(1607,59485184131470611577680754246361939972),(1608,59152836500852785484785768382091804676),(1609,12618834002143833432084),(1610,1585336893997506640),(1611,1720444884026581023),(1612,69824827285529),(1613,1148547113099509926),(1614,8154442768665032409258),(1615,12685025454),(1616,27985281092),(1617,8006846305223574782101),(1618,1058449279075893402),(1619,1540282755446251587),(1620,193141617527008043445176549380),(1621,9408839380075791401135),(1622,69520097636390697001517108),(1623,121508518387863),(1624,77077212341207866380173498),(1625,103915929665685),(1626,117660563210391),(1627,7896035226496384942232),(1628,7896156824236415303832),(1629,193520355418141),(1630,1585336893661945933),(1631,927837191354384408),(1632,194069977014292),(1633,423388948212391965),(1634,8043739782374401204373),(1635,631421661544606689548570247354),(1636,23891640325),(1637,122607761555607),(1638,927841590474686518),(1639,8781695141208057569449),(1640,8670969634170108092603),(1641,7859159754946901352601),(1642,8043699253277631938715),(1643,1121517267924459716),(1644,136901614280841),(1645,1121523315305259177),(1646,918837140670292132),(1647,67103316034430050258829470),(1648,1153058409375260841),(1649,233654744571942),(1650,8117540287063797440665),(1651,534854781291855223646099546248),(1652,14315164335341316472836),(1653,24764055620),(1654,60480387940420),(1655,60480387981385),(1656,1071985919098437788),(1657,8597038522895112151190),(1658,1441272834487590974),(1659,1067454278904684692),(1660,1860034479021023257),(1661,3948067141022531379222),(1662,175925887311904),(1663,1396185709312139289),(1664,628930063954456742795341447322),(1665,973113960970563035043134046212),(1666,8744603467186022228116),(1667,118478825850720236066701318),(1668,950360688593019028),(1669,9187469458837174059208),(1670,968391031027605652),(1671,226505704210464),(1672,1121500773102297254),(1673,9408884439712907468966),(1674,4462657538736125023919662362206260),(1675,9408879925118163730598),(1676,139652338770006),(1677,13691756731),(1678,65893504672012993299824796),(1679,1153061707843092655),(1680,8597223187524143866025),(1681,140750106239147),(1682,846777897163571369),(1683,175926021529625),(1684,6490571636079399881589655332765700),(1685,409875400551432265),(1686,140753327792309),(1687,77077507326949917331005493),(1688,7896156824236415328408),(1689,14631256171),(1690,1121513418693992617),(1691,136901614297225),(1692,279256165802967076),(1693,9445854488502490955929),(1694,1071985918092066983),(1695,71032583247640519694049452),(1696,71032583247640519895376044),(1697,75264377018611734270156972),(1698,8523224525002509721750),(1699,10330568541177865740313),(1700,140203236450487),(1701,9408879910273146044591),(1702,117661771563207),(1703,8781690628810659405990),(1704,855784546662473897),(1705,1148547112495603902),(1706,8560118008201522495624),(1707,193140408490553001469529890822),(1708,200564724659903718100427653124),(1709,1040432131384615062),(1710,60480320610345),(1711,1040435979809628329),(1712,1148544913002389663),(1713,131407411994782),(1714,16040845503),(1715,5497399979082294435862),(1716,1441181021038182429),(1717,986401580642582683),(1718,1148531167496429742),(1719,140201558532279),(1720,1148531167496429726),(1721,140202699579566),(1722,64987622063118807375093913),(1723,6936804533563641110676),(1724,8117535783464170070169),(1725,1022418282630906004),(1726,1148547113099706558),(1727,8634067138824910708890),(1729,1144019320927740062),(1730,842270998262964375),(1731,51509674117993261889263134031764127748),(1732,842271547012087957),(1733,112162871140524),(1734,1062970471157817499),(1735,71334814702544176450887867),(1737,2924865),(1738,64080005230596461482508444),(1739,71334740911059334182985915),(1740,139654621659356),(1742,71334740911060983785971899),(1743,136353804181599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108575,get4 s2108575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202c4198769105d 0x20bc2db882a8d03 0x1a0634088208ef3 0x34926c0c4ad1035) (w 0x367414b4d918502 0x366e2db8830852f 0xbdc6cec4c108f1 0x25bc196803701d2)) (q (w 0x368614b804f009a 0x1f626d1c97b1039 0x40c0444da596ea 0x1f526d3c0d301aa) (w 0x36a63e087f7175a 0x14446d5c14f0b45 0x36be1b784129b5b 0x2084417891f1015))) (q (q (w 0xdc0748c12923f 0x13414b8da10652 0x36ce07e80e89b63 0x1341f98c130826) (w 0xa5c6d08db106de 0x4bc0938478852f 0x36c63038d269b43 0x3a423c85e10b99)) (q (w 0x11ec1fa84cc9b6b 0xdc07484791b6a 0xa5c196896f1b42 0x86410885369b6b) (w 0x20444f387ba9b6f 0x365a6dcc8130fc2 0xa642e94d978b3a 0x174e1fa847b0bde)))) (q (q (q (w 0x207c3f58a870f5d 0x174c05780d3106a 0x365c0ab816d034e 0x128411c862b0112) (w 0xb9c17681c90492 0x1bca2e9c12f05ca 0x174c28c862b1b2e 0x4bc17282490392)) (q (w 0xe41b783711b1e 0xcb44b7832b006e 0x174e6da8239052e 0xbb4543c2ef05c9) (w 0x365e0e481569b1f 0x36cc01b8daf0651 0x174c1f98d7f01d2 0x139c6db4db58096))) (q (q (w 0x25b26dacdb51b77 0xb926dec12f024e 0xa5c2e98dbd1b6a 0x174c6c68d7e9b6b) (w 0x36f41728dbb1b6a 0xcaa14bc2970ba6 0x16fc41945d386c6 0x16dc3fc4d8d8ffa)) (q (w 0x36346ddc5bb1b6b 0x36fe07f8b369b1b 0x20aa6e0c17510b5 0x250c2db88071b46) (w 0x370e13f82509b47 0x202440f8bcf1059 0x2d426e2c6eb115a 0x26cc3e548fb91f6))))) (q (q (q (q (w 0x372611782529b8f 0x1e826e5c04f05e9 0x1cc26e6c7f3141e 0x16ec3f94925924a) (w 0x37465e287fa9b9f 0x10fc21b844b17c9 0x2ec46d98dae9ba7 0x36be1f9847508ee)) (q (w 0x9526eac5130b11 0x49c0744dd7857a 0xff440a4dd98202 0xa5a6edc6eb119e) (w 0xa5e14b849312ce 0x259a6eecb3708f9 0x139c5704ddf8926 0x1792570c1c505ca))) (q (q (w 0x2543d04de18432 0x43412a4de38fe6 0x9d40434de58216 0x205a6f3c255049e) (w 0x16ec40b4de98b6e 0x1ec26f6c7f11bd7 0x205c6f7c7db143e 0x37ce59a87fc9be3)) (q (w 0x118c29a83d70b11 0x14ec1c785889beb 0x36dc0e38df78a6e 0x375e1188dd69bf3) (w 0x20c26fdc4bd15b1 0x7d24d6cddb135a 0x20aa6fec2110416 0x2b926ffc55f0ab2)))) (q (q (q (w 0x380623a8daf009a 0x2ec419483af08e9 0x38166e384ee9c07 0x47e06b811f01a5) (w 0x12ec25f8b9705c9 0x38262dd87fa9c0f 0x382e23a8e0112dd 0x36ca706c33d083d)) (q (w 0xb8c3f04e0f8252 0x9a40c382e485c7 0x9a413a871c9c23 0x1fda709c5a104e2) (w 0x38563f787f312f6 0x160a70bcdb304a9 0x11ea70cc47716b6 0x9c270dc4751c1e))) (q (q (w 0xea70ec125029a 0x38860718e1f96b6 0x388e27381c50a75 0x389627381cb0a6d) (w 0xa4a713c2d90fb9 0xf44572465f8cbe 0x35fc70784129c53 0x5ac1274e019c02)) (q (w 0x17ac71484749c1f 0x15fc0c185109c57 0x9c413c80a89c5b 0x38be172818104d2) (w 0x25bc29d8b9b0395 0x38c62718add12ce 0x38ce29b814d0a21 0x138c21b84bf1ac6)))))) (q (q (q (q (q (w 0x14dc10782e49c6b 0x306426185dd1936 0x38de6be84e315ba 0x380c2e5803715e5) (w 0x145c7188bb10652 0x2bce02585888b97 0xe3c2098daf1c32 0x5940ab4e3988ea)) (q (w 0x7062bd81c09c77 0x157c71ec5bb0fed 0x14d4109853a9c7f 0x72c1eb84789c83) (w 0x16fc4184e4381d2 0x391e2bf872e9c8b 0x2b9423d886f0ba9 0x382e6ef8e0b0982))) (q (q (w 0x382e7058ddf1b31 0x1eb2724c5b70fd1 0x280c3d74e4b8b7e 0x25bc01b87149c9b) (w 0x38dc2664715865a 0x36bc1b783631c6a 0x2b7471885cb0a42 0x172e7058ddf052e)) (q (w 0x389238acddf0e29 0x17bc6098e318bba 0x2ef42e68daf1b66 0x172c28d836f0e2a) (w 0x1f722e5ce0b1bbe 0x283c3d847159b9a 0x2643b64c138fda 0x13dc4e48dcd82ee)))) (q (q (q (w 0x198443d885509f2 0x207c3f582410cce 0x1d1c3c987fb105a 0x155468a80d504f2) (w 0x147408e8125172a 0x38dc6fd84771c32 0x2ea408882970986 0x1754155837117fa)) (q (w 0x1ac0268ae5071a 0x25bc5d8836f177a 0x17bc6ef85cb1736 0xb9208ecddf0b9a) (w 0x39143fd45cb8e5e 0x14d4721853a9a2b 0x25bc2ce8ddf1a2a 0x4741f9832d006e))) (q (q (w 0x386616687e09c17 0x19f20b1c64502c5 0xb3414988750ce2 0x1fec40f87af0fd6) (w 0x36470e81ad04fe 0x11e428e89bd193e 0x168414b84c31c6e 0x175415585d307ea)) (q (w 0x377c196832b06e2 0x14ec0a3814d0372 0x16741f9896f1a2a 0x17bc705804b023a) (w 0x2be208ecddf0b9a 0x25ec3ff46458b42 0x9c2705c811101a 0x1f9a70ec5a1030e))))) (q (q (q (q (w 0x1f8c1f387df179e 0x38c01d4bcf8fbe 0x14ce29981c508f2 0x1eea71accfd0f81) (w 0x1a92727c7a51656 0x11e2728c2930cf2 0xb92729c5eb1c52 0x2c2c3f54e1d9c3a)) (q (w 0x210272ac7c5105a 0x21bc23d4e57924e 0x11ec2608ae49cb3 0x39543fd4e5b88ee) (w 0x8bc139824e9cbb 0x398609284789cbf 0x20d2731c125087d 0x4b47304d9f9b3e))) (q (q (w 0x399616987f69cc3 0x1c3a5b9cb730ff9 0x16ec3fc4e67915a 0x39ae59b84769cd3) (w 0x260a736c2d30fdd 0x2e6c0744e6f82ea 0x21a738c5a108f6 0x39ce12a824f0506)) (q (w 0x372273ac15f0165 0x27ce117827713e6 0x39de3e088950fa9 0x17b450a89670b99) (w 0x2c2c3e14e79823a 0x36ca73dc7e91056 0x386c6bf8ae5009a 0x2c2c3f64e7d87e6)))) (q (q (q (w 0x39fe3fe882f0f8e 0x14ec6ea804d1c85 0x2a4a6eace410a6a 0x386c2094e418abe) (w 0x13c5754e4387e6 0x3a0673080a895d7 0x1edc3e585591ab9 0x3632734cb351cd2)) (q (w 0x35ea6eac59d1baa 0x37542d18e1b0296 0x17342d38e790656 0xb1c5fe83a51ce2) (w 0x390c6ef811d0baa 0x16942ea8bfd074a 0x35ee08e8ddf0b9a 0x37567038aed16b5))) (q (q (w 0x1edc3fb82fb0fb9 0x37546568b351c0f 0x144c0848e390076 0xfcc5de8e010a32) (w 0x35ec4de832d0652 0x17542d285a70556 0x47473c8ddf0b9a 0xb9208ec2970626)) (q (w 0x365c1724d7b8986 0x394c6ce8d7a9b2f 0x1f8a6bdc29d0392 0x206c3de881d13ce) (w 0x37560ac84f093cf 0x380607384c31ca5 0x259c71cc62b0239 0x59c0bf8d969ca7))))))) (q (q (q (q (q (q (w 0x375a738c23109ca 0x103c24882bd156e 0x8c47298e39075e 0xaa2207c11d052e) (w 0x33f43e14ab7839e 0x11bc28185ea99fb 0x16746bd82a902ae 0x345c6cb4e398b42)) (q (w 0x16747008e391582 0x2540564d178b42 0xa5c71b8d16815b 0x5b42e9896f023a) (w 0xe4207832b0a2e 0x174e6cc83f3065a 0x1f6440a88c50f5d 0x14740d188c595ae))) (q (q (w 0x55c0d388c495af 0x35ec700814115ae 0xdbc4b7859d052e 0xcb401b80890656) (w 0x14742ea82ab07e6 0x103c2d085d3023a 0x25bc3568d990626 0xcaa2e9c11d07e6)) (q (w 0x26c42e948c58a26 0x1f6c17d87ec9363 0xbec3f44ad78f8e 0x2b5c2db87d70f86) (w 0x2a468bc26b0ef2 0x35ee044814101ae 0x169c6bd8e611a2d 0xa5c18989b10b9a)))) (q (q (q (w 0x25bc46283f50b42 0x14641b8836f006e 0xcb420785d30656 0xfcc4b786ad07e6) (w 0x139452145d3823a 0xf4c1eb8510918b 0x174c462811c9363 0x35ee16085d49a2f)) (q (w 0x365e2e9811d1a7e 0xb94700c0e70551 0x38e611c81cf1c6f 0xea729c2d90fd1) (w 0x11d423b83a501ca 0x1fac726881e874b 0xb843ec80d1102a 0x50419280891c5e))) (q (q (w 0xa8415582c10076 0x128426082e50392 0xdc41b18dfb1c56 0xa5c28e851b06de) (w 0x39c11c8d17081e 0x4742e98e5b01ca 0x9a40d3815685c3 0xb846cc436382fa)) (q (w 0x5ee0bd821a85c3 0x2ada1b7cd9705c1 0xa7429d4ab78472 0x2ace11c8ab29a2f) (w 0x36663568471156d 0xb8408e829706de 0x47414b8d9885c3 0x280c3d6436f9b2e))))) (q (q (q (q (w 0x24f26cbc7e9103a 0x20746ff8d9997d2 0x37ee4158833100e 0xf9c6d186a506c1) (w 0x20826d1c82f100a 0x368c2db880b0ed2 0x32cc67380151bf6 0x339e1898bbd064a)) (q (w 0x36e42db8d970fad 0x1464069877915ae 0x339c195808906e2 0xec1558313015e) (w 0x33ac2cc43718582 0x339e1f385410aae 0x37fc2cc8a690195 0x29a641987e91652))) (q (q (w 0x16dc4178ce71015 0x874116851914d2 0xdc425d82e50436 0x22040a8858104d2) (w 0x16942d385a3181e 0xa7416085cd0bda 0x11ec5cd80e50536 0xa5c18984a11696)) (q (w 0xb842e9811d081e 0xe9214bc5d506de 0x4742ea82970582 0xaf4150411d8ba6) (w 0xa6e7168520852f 0xb863e7815f0f75 0x1eb21b7c86f1c2d 0x1f0c3eb8813125e)))) (q (q (q (w 0x9f47404371900e 0x174e11c8bf2881f 0x379a08ecddf0239 0xb040df486f845e) (w 0x29a609b8840837f 0x1ee44028e6f0fbd 0x2a3c36d4c0f8fde 0x1f3a547c3e70452)) (q (w 0x339e3dd88131aba 0x1ff46e0887d1cdd 0x20bc3e388330fda 0x8c40f2829699d7) (w 0x5d43f042979bae 0xf9c3ff4da38f76 0x16842348bf29b73 0x38ae1698b729c2f))) (q (q (w 0x1b626f3cbfd1bcd 0x316c4054e4d8d52 0x39867338b509cb7 0x104420b808108b1) (w 0x39e6215843e9ccf 0x35aa740c5a10551 0x86e11c82a90436 0x9026b5c49112d9)) (q (w 0x44c05d489f913e 0x183c1ee41138232 0x10fc1b4843887bb 0x5340c38df69d07) (w 0x20de1f988369bef 0x23c3b64e85889e 0x3a2659485909d0f 0x2e52745c5bb0fe1)))))) (q (q (q (q (q (w 0x91a746cc3f089e 0x30f2747c079056e 0x4f427043bd877a 0x2102749cb451d23) (w 0x2d5e2fb82b916ae 0x3a561898a490239 0x34fa74bc38d0769 0x4427e4d3f90c2)) (q (w 0x71c01d4e998026 0x3a761d084ea9d37 0x3a7e0b9856f09f1 0x3a6a750c08b016d) (w 0x3a6e15182a101ca 0x362a751cbfd0ba9 0xc226c5ce9b15a2 0x672752c05700b2))) (q (q (w 0x12446a04ea78036 0x15b62b68c3a9a83 0x28f627382391479 0x29ee1188a7b0075) (w 0x29ec61dc38d0a75 0x3aae1c686ac9d53 0x5960b281c503e9 0xaec0b58231049d)) (q (w 0xaee13f87ae83eb 0x1543c1833906bd 0x8dc0fd4ead80b6 0x16c02b84e083f7) (w 0x3ac61f984109d5f 0xa8a759c0e908f1 0x1b942774eb58422 0x3ade11c82a68dcb)))) (q (q (q (w 0x3aa60a581471d51 0x1e8275cc44f19c9 0x4141284ebb8b76 0x2d4c30941038206) (w 0x3af60e78156820b 0x350267bccf70921 0x52c4cf4ebf8d66 0x2fc2760ca9504e6)) (q (w 0x1f44254bff97fe 0x139c29781569d87 0x9540d180fd08f2 0xdc75182c7049e) (w 0x14be0b589a28347 0x97a4d1c84b0ba9 0x12b40654ec585b2 0x7bc0f681ac9d8f))) (q (q (w 0x13fe1f984fe9d93 0x173c42584990ba1 0x125c2e64ecb8bde 0x17bc704885f1a36) (w 0x113c2084e099d96 0x125c68d85ce9d97 0xfac1e585349d9b 0x2e542094ecf8746)) (q (w 0x13b43b884ea9da3 0x3b5642f85d09da7 0x1dc276bc84b0932 0x366a76ccb8b091a) (w 0x386c61f4d9b9c12 0xafc5fe83b10752 0x124c1f985d10b9a 0x3b6e03887709c13))))) (q (q (q (q (w 0x21026cdcd9b1069 0x2f0e2b1858b1786 0x158c27c81f90b25 0x13fa0fcc87b151a) (w 0xc644f244ff80fe 0x3b7643d88551286 0x188a76fc4bd0bc9 0x36cc61f462389ce)) (q (w 0x3b8e1768a3c9dc3 0x3232772ce831cf1 0x3b9423e4ee7827e 0x3b9625e812b024e) (w 0x2044406893d0ffd 0xc6443288589dd3 0x3ab43bd4eeb8642 0x39bc3f54ead8f16))) (q (q (w 0x3bbe25788449ddb 0x25b275fc38f1d7d 0x49c6d94ee19dc2 0x1f82778c96d187e) (w 0x270a6d1cda304ba 0xce473789c390fa 0x3bb6776882c9de7 0x17aa6d7cdaf1dc1)) (q (w 0x4947414ef5824e 0x35277bc3f508ee 0x33ca77cc1210256 0x3bee172809f045e) (w 0x3b944488cc705c9 0x21fa77ec21907ea 0x3bf42f44eff867a 0x3c061c786b29dfb)))) (q (q (q (w 0x1dcc3f485570441 0x1f72110c7b50ea6 0x331a610c7b71842 0x12c2c24cc787aa) (w 0x9d40544f03809a 0xe344258e209e0b 0x11dc6d7847501c6 0x2a52783c3f30926)) (q (w 0x17143114f0989ce 0x3c2e0b58e5e8c47 0x2a5a786c8610b92 0x188c5ff4f0f8c46) (w 0x218423386b28c47 0xe7c74e46b38b3a 0x3a8c1c68534873f 0x212c0b381a29d3b))) (q (q (w 0x37746794f119d3a 0x14c6550859f0a62 0x388a6eece8d1d61 0x119e43084670aa2) (w 0x26f4172853306c5 0x15e42e685d50bbe 0x177c2e843638af6 0x11e407180ff1c5e)) (q (w 0x15e41b1884b0a4e 0x9cc77d8d3086c7 0xe347594e2f87ea 0x1edc1148c209d1b) (w 0xf145224c218fee 0x3c4e17985ea948b 0x17aa78acee5153d 0x1346e54f1785e2)))))))) (q (q (q (q (q (q (q (w 0x3c662df87e89b97 0x3b8278dc5571035 0x2b9c3f94ee18926 0x3c763fb87ef0ff2) (w 0x1eb278fc13f0f59 0x1eda790c81d10ea 0x1fe42ab8f2393ee 0x250c4f24f258fee)) (q (w 0x19824f2c87b10aa 0x8fc05986671dba 0x3b4c6ed87711dbb 0xa4a793ca1100f2) (w 0x19e430889c900ce 0x13ac35b854b10aa 0xab41668ddb07fa 0x21842a88b5a80cf))) (q (q (w 0x3c4c78b82e48cf3 0x19c32b81bc9e27 0x3b7403c87710c22 0x17e2033c2cd1422) (w 0xc4433f4f298632 0x17e4188c293067a 0x195c79486e5037a 0x19c24686150c22)) (q (w 0x3b4a0dec2cd0a96 0x267430e46579bb6 0x227442a89431156 0x122c3088ed30dc6) (w 0xb340de8f27091a 0x13b476d8240837b 0x19bc47c88ff09d6 0x2cdc29f825f01de)))) (q (q (q (w 0x3c547418e250116 0x2cde7108e248cff 0x376e50880711e4d 0x90433389e50cc1) (w 0x6f24f2c31907f6 0x17cc372807102c2 0xab41668ddb13ca 0x1f64156867f103e)) (q (w 0x1e4c3b1874708ba 0x2054291882d0a36 0x11d41c080d91e0e 0x1fec78987eb059a) (w 0x38c17281f70a7e 0x19e442484771096 0x59c12a41bd9b36 0x171c0de80fd0466))) (q (q (w 0x14744ff8b371096 0x11d41c684771092 0x6b20decd9b0cf2 0x14f469e8279028e) (w 0xe3c7808dcb0456 0xc4233cc59d009e 0x2fd206ec5f901ba 0x372188c09900e2)) (q (w 0x184432085f90632 0xec08880ef0c2a 0x38944de81b90702 0x175429b853516b6) (w 0x117429f854d0a96 0x376c62b8b9281bb 0x1c1c4558641986e 0x21544a1866b0c0e))))) (q (q (q (q (w 0x1b8c37688f9113a 0xec08880ef1da6 0x17545ad8e25137a 0x2674320467f8622) (w 0x19ac30387071156 0x23e444e88551286 0x3bc76986e30dda 0xc4406e867f1096)) (q (w 0x7c33c8f130fd6 0x1f641568b750f5e 0x1fec3c987630e8e 0x207c359859d102a) (w 0x3c442f582cb07ea 0x6f42ce85a10d66 0x14744168d9b1e0e 0x1e476d40dd8a36))) (q (q (w 0x19062df87fa837b 0x3763fd80dd1c89 0x1fac33cc2cd16e9 0x124c05287af102a) (w 0x1fec77b8e830142 0xbcc298467f8a36 0x12642bd857905ca 0x88c63683fc8a63)) (q (w 0xc4476e806709d2 0x205429887eb059a 0x1d1c22e847f0926 0x153429187930ec6) (w 0x1fec3ec82ad0a96 0x8dc6794067903e 0x2cde44e868693cb 0x88c0bb830309f2)))) (q (q (q (w 0x185431485f896b7 0x23fc11f8b5509d2 0x2d6c3b684f70de2 0xb346ee88150622) (w 0x4941c089e50fd6 0x19c23b8475152e 0x15543c987630e8e 0x15ec2bc82e50222)) (q (w 0x14fc08e854b0a9a 0x207c3fd87d9055a 0x146c28e87d90cfe 0x15ec2bc82e5105a) (w 0x19e57480dd1b36 0x14c43f582cd1bb5 0x1d1c23f8493102a 0x1f6415687930ec6))) (q (q (w 0x1852298c81f0ff6 0x1bc42fc88ff16aa 0x1aec27b83190642 0x2d6c40a83110eda) (w 0x1fac0e98ddd059a 0x149c4f2803b023a 0x2a5c0718125071a 0x1d8c3a3847708ea)) (q (w 0xb9408885550f26 0x1f64156857b0af2 0x1f6433f881f0a62 0x20b428e851b0ff6) (w 0x366c2bd857905ca 0x19e574806701ba 0x55c2ea89bd0a65 0x564769816f0a7e)))))) (q (q (q (q (q (w 0x19dc11f8b5504ba 0x1bc437c88f911fe 0x2d6c188876d09ee 0xab41b187eb059a) (w 0x1e4c3b187470fb2 0xb9408885550ff6 0x14c640f857b0af2 0x19f43d7867110e9)) (q (w 0x3640d6829304fe 0x11e41b981b9029a 0xb341c68e970a76 0x47475182ab193e) (w 0x38bc4258d950fd6 0x2ffc0b385df0346 0x205440f84670a62 0x16742d083f307ea))) (q (q (w 0x366c2bc857b00ce 0x146c28e87fb105a 0x348a033cd1501ba 0x3760be8e3b03a2) (w 0x11f20d1cb4510c9 0x221a0e8c475195e 0xa4e2f285e9198e 0x1ffc3f08ef30f75)) (q (w 0x201c2b4880a86e7 0x10dc21581d08a63 0xb8e17187f08a67 0x1122b4cc830d4d) (w 0x14cc21c467d9712 0x564494453387ea 0xc7c128824f00d6 0x24a62dd87ee8cff)))) (q (q (q (w 0x2041418451023d 0x27964788e6e823f 0x37225aace3d105d 0xb925c9c15900d6) (w 0x36dc17b4bf58af2 0x37dc4518be70256 0x1bbc51d4be7845e 0xfd45744c6d93ee)) (q (w 0x205c18f880a9907 0x3b9446b8b82995f 0x16942f482930bca 0x9dc33e4b838a66) (w 0x24e649c84f68cfb 0x331e6ff85571065 0x17a42f28dcb110d 0x168c0a88ec899e7))) (q (q (w 0x1ec2691c2330e32 0x2bca509c8171426 0x10ac6e94af3809a 0x34f61fa847708ea) (w 0x2e0e1fa8b8300cd 0x179446982f317e9 0x8a469c4bf58bd2 0x51403e8cb89b37)) (q (w 0x212c2e3870304a2 0x2ba42ce8be70a9e 0x1fb2381cbff045e 0xf045e14be78b76) (w 0x28ec752847f0bee 0x248c48e8e9915de 0x21ec53c868b0baa 0x19c415582b111f2))))) (q (q (q (q (w 0xb3433786730cea 0x2f9c0ba8e6f1616 0xf0629f854d0a96 0x2942577c5bb0f8d) (w 0x7e43458be79a52 0xac43398671151a 0x1fb473f8e6f055e 0x16ec11487490eca)) (q (w 0xf0657783c11a53 0x1ff43db8e410fb9 0x169c38183c18782 0x376e0338c8317fe) (w 0x27dc6fbcbed09d9 0x2072710c8330a82 0x15044fb4e2f94a6 0x376e6ed8d8c9cff))) (q (q (w 0xe4c01b84971cd5 0x3b766d08eb29cd7 0x1264430816b1bcd 0x14cc2d289ff092e) (w 0x8bc033851907ea 0x3a5e74b8ea29bcf 0xb1c470838d1db9 0x2f1c33f808b17fa)) (q (w 0x205c18f833907ce 0x3b9611788211016 0x1fc43f784ad1169 0x146477285bb0fe6) (w 0x19c5ff8f0d0502 0x205a6f3cddb1bce 0x3632772c80b19de 0x2ff42974de79bce)))) (q (q (q (w 0x125c24c88610896 0xa0428c8d3d0a66 0x36643f7452f80ce 0x36662af85bb0fe6) (w 0x181c2758cf509ed 0x1abc23f88f9113a 0x2a6431c86a70d4a 0x2dcc18f833907ce)) (q (w 0x3664410880b102e 0x3bce2dd882e9b33 0x2d526f3cde716a9 0x36645aa4ddb9bb6) (w 0x376c28c852f1def 0x2c4a297c0671bce 0x2745294b1388a6 0x22e44a18865192e))) (q (q (w 0x674326864b1182 0x185430786310036 0x287c66181d30642 0x12b423f88610166) (w 0x34e42a68c768c63 0x330c1908c778dce 0x376e11484ad0166 0x376c246848b18ed)) (q (w 0x2fb45254c778452 0xaac2ea853f1e46 0x2a0419f863118ee 0x371c2af84ad0452) (w 0x1ddc3f987550f6e 0x28d459a8df30e72 0x2cd43fb46319bda 0x39aa63bc631146b))))))) (q (q (q (q (q (q (w 0xf3411b8a9509ce 0x3a0c22381d1086e 0x147c1a98c7707ea 0x376e12c852f00ce) (w 0x1ffc4068be91dd1 0xf9c02e8dce9bcf 0x157c6f38929063e 0x247c11b895280bb)) (q (w 0x2f1c352808b113a 0xce418f83e71532 0x174410880b102e 0x376c28c827b16aa) (w 0x1dc75d492980ce 0x1bc4460840313de 0x173c764816f123a 0x157c18f8cef0a7e))) (q (q (w 0x39b45ba87a292a7 0x254c4f7c7ef0f9a 0x24224a9ce8b0046 0xf9c5aac077027e) (w 0x205c3d88dcf863e 0x2dd26f6c7db1016 0x20443ea87ab1cca 0x254e6f689530fee)) (q (w 0x16944ff847f10c2 0x24a41fa8b890a66 0x376c13d85190a5e 0xf0451a492980ce) (w 0x3bda1e0c9290a5e 0x24a403383c10a32 0x1f1c49787b09bb7 0x28d26f6c7db1016)))) (q (q (q (w 0x2cd43db87dd1c82 0x169422589529cdb 0x14cc23f88610b56 0x376c1e085191a7a) (w 0xf06494852f00ce 0x21845fe81f10b9d 0x28a476e452f892e 0x24a62f685e90b9a)) (q (w 0x33cc4a9c2770089 0xf44494852f1a76 0x2ffc42885e9110e 0x376e03383c10bda) (w 0x2ff46ed8e5f19e5 0xf4449484970a5e 0x17a44288bff110e 0x376e1e080670bda))) (q (q (w 0x33e2d880cf08a9 0x1eca741c5791add 0x1dc7254ebb93ee 0x1c2475d8edd87fe) (w 0x13e43788a091182 0x376423e8cb902de 0x1f5a77bcce708fe 0x1bc44608edd0a82)) (q (w 0x5bc23f8ef709f2 0x339c6ec847d1972 0x1ef46ae881c9dbb 0x2d7c3d54ef78fa2) (w 0x24a477e8edd0faa 0xb2c673888707a2 0x147c5898bf50bd2 0x21442aa85ed1bb6))))) (q (q (q (q (w 0x1fe2783c0670782 0x3c463db87cb1aba 0x3b747838d2f0fa9 0x376477e85551e22) (w 0x2fd444383d11252 0x21446ed851f1626 0xf0403385ed0bd2 0x34bc2d583769a5f)) (q (w 0xf441e589291bbe 0x22440108bf5110e 0x147c2f482f31626 0xf0403388510bda) (w 0x3b760af8d389a5f 0x230418b4f078452 0x13dc54086f10956 0x284418bc0790eda))) (q (q (w 0x1ef4789c31116b6 0x1d3c3b587bb0f6a 0x39da78acf070e66 0x3c546d4cda91202) (w 0x371c6cd4e77995a 0xaac6568e770f6e 0x12644308ad303a6 0x33cc165855508fe)) (q (w 0x17a410c82f50222 0x376c69788511dfa 0x366e03383c10bda 0x21442e6852708f1) (w 0x49c6cd8e778bda 0x17a4428821905ea 0xf042f68d2f19e6 0x16fc4154d2f80ce)))) (q (q (q (w 0x8644258ae09b37 0x372570c8610932 0x376423e859d0b42 0x2184570888707a2) (w 0x17a417988510432 0x154a06ec0670bda 0x16844de81f306c6 0x27fc2e685d10b3a)) (q (w 0x2e0c2f6885101ba 0x1f3206ec0670a32 0x1f543e787d10d22 0x19dc49b8ec886c7) (w 0xce449c86f9002a 0x20346dc87e11dd2 0x2d6c18b4ae18ffe 0x1dec78987de862f))) (q (q (w 0x3766348873b0eae 0x1b0419b866b0209 0xff42a5863916b6 0x1f8c18f8cef07ce) (w 0x1cfc3c1875b1002 0x74c57081059bb2 0x181c4c94ae18556 0x1fc477487a50df2)) (q (w 0x74c5708285020a 0x25641b041058556 0xa1406786bd002a 0xf9c3d5806b07fa) (w 0x20144348a11063e 0x41440887e71036 0x218456982ab06c6 0x49c73b847f0932)))))) (q (q (q (q (q (w 0xbd44c381110242 0x14645c180dd19e6 0x86416585551a5e 0xf0442885ed0bd2) (w 0x1e9a06ecddb00ce 0x4163f9880d16ea 0x3f408e884b1cf9 0x1694209896d0822)) (q (w 0x3741f98a150926 0xdcc406406780ce 0x12b450f43638fe2 0xf0614285b286e7) (w 0x32e24b6c0fd010d 0x11f24c3c22f0326 0xb94093812b1cf2 0x19ca570c3f5088e))) (q (q (w 0xabc5e54b5b83f2 0x27946934b83803a 0x916274824493cb 0x272a697c2770b5d) (w 0xb343cf4ddb91e2 0x39f65dc84e09cf3 0x2102764c5631081 0x3bf64558ee9933a)) (q (w 0xc2c42082271689 0x250c53c8689139e 0xb3c330866911fe 0x2dd44bc8a1105a2) (w 0x273e156813f00ee 0x108c189801513d5 0x18f432e83fd0176 0x272c33786751182)))) (q (q (q (w 0x16d24f5c13f012a 0x1dc42b45b5850a 0x235c2bd8ae090af 0xa4e2f282930bd2) (w 0x1e7a55dcabb1019 0x2b863f087c916ea 0x1f0a1b1c3631021 0x33ca789c807139a)) (q (w 0x23c443a4f158bda 0x20343e787a51326 0x41608287d09e4f 0xc5a793cf270fc1) (w 0x28443d587670e9a 0xc5e00388570622 0x2b8418b89eb0f39 0x1f72570c1051e4e))) (q (q (w 0x4143f887cb062e 0x1ef218bc45515c2 0x2b866d48dd91e0e 0x2b843fb8dd90fe5) (w 0xa142298cad06c6 0x2b4c0e982ab062e 0x125c24c886107d6 0x4440938e7708fe)) (q (w 0x155478a857905ea 0x21442f482190596 0x17b42d682930b5e 0x259c494431780ce) (w 0xf2c1bc885107a2 0x16b4149888708aa 0x19c2d78d371612 0x214418b82f31122))))) (q (q (q (q (w 0xc5c5fa85ed0bd2 0x9dc67942938bda 0x17b42d7829317fe 0x32643ee429380ce) (w 0xc5e3f987fd0f42 0x33ba1b1c2931b19 0x1a4440549298a82 0x1f6a4b3c821105e)) (q (w 0x2dd43ed4a139426 0x273c3ed4ae18f62 0x1d243b287970f62 0x259c40b4bf59042) (w 0x33ce02e881a92cf 0x376640b8bf50ff9 0x1eac3cf8eff09f1 0x3bfe2dd83169cef))) (q (q (w 0xb22783c3a90aa5 0x3c5678385d501fe 0x20343d289cb0fc1 0x3cae4b684769e53) (w 0x280621c8a01087d 0x3cb641589291009 0xa1455c4f2f9022 0x227411b89549e63)) (q (w 0x2a645e386a50116 0xa1440b8d99063e 0xf9c410882f0672 0x37cc6ec8f311016) (w 0x2e0a4aac29300ce 0x2ec07883051a4e 0x230431e868b160a 0x25433786750ce2)))) (q (q (q (w 0x1ff45b987ed1396 0x2e0e09f87970e92 0x2e0c381c2770e05 0xd8c4aa88171042) (w 0x2ae25e3c2930f62 0xd4c5e38ab98506 0x24f24aac06712aa 0x226c275891f1866)) (q (w 0x1a9c35288f9113a 0xc7c54c84ab095e 0x12342458339116a 0x1e5c4aa89671016) (w 0x205c41787490eca 0x2db24aac2931042 0x247464b85db0406 0x23fc43d88b918a2))) (q (q (w 0x18dc31d86351182 0x25bc1bc8015017a 0xcbc19f84750746 0x287c540847f091a) (w 0x1f2c256813f00ee 0x1fc43aa87f30f42 0x34c42dd87390eee 0xd4c2af863104f6)) (q (w 0x273c3d5496784b2 0x1e2c408881b0faa 0x259c3fb87430ebe 0x255414980671dfe) (w 0x1edc720863092cf 0x259c7988b35146a 0xd4c4aa829300ce 0xd8c14987028c63))))))))) (q (q (q (q (q (q (q (q (w 0x12b445480ca8e07 0x1fcc3d087dd0abe 0x255438185bb0fee 0x19c3188ab90c62) (w 0x18c402e8e3c8c63 0x17140b2463192aa 0x6a423b88610b92 0x34dc061828717ca)) (q (w 0x7441d1896f16c2 0x111c21c85b30b5a 0x2aa45b9416587ea 0x112c40b87fd15c2) (w 0xd8c31881650a66 0x16ec0d4c29300ce 0x1c0e5a28af68527 0x11dc2ea8dbf1401))) (q (q (w 0x242429f847f08ea 0x4fc03b831f19de 0x1f2c3f7855f07ce 0xa4c3fb87f10f42) (w 0x594299844b0352 0x19c1b1863107ea 0xd8c31883f515d2 0x6a62df881282cb)) (q (w 0x13e2149c1651c89 0x15ae2b5836382ee 0x15be16d856f0bb5 0x1e4c3b185411da5) (w 0x189445583868c63 0x189619e89471412 0x186c20f84ab070d 0x158442043878cba)))) (q (q (q (w 0x13f427b8c670c37 0x1a2c49383870dee 0x1ac42f8833d0c4a 0xe1e15686110bee) (w 0xe1c2a5848b0cad 0x90411f81611db6 0x319c27c4625855a 0x184430e86578ac6)) (q (w 0x22ac58289270a9a 0x250c46786891da6 0x19a447f887710f6 0xab431286670cc2) (w 0x13a40fc8b6c8c4b 0x195c5b648a982c2 0x249c45484ed0a9a 0x233c34488ab0802))) (q (q (w 0x23fc43b887b1286 0x90433386610cd2 0x1d8c3a3862500e2 0x205440f882d0f26) (w 0x148c22e8625855a 0x255609b84da9153 0x12345084967895e 0xa4c4548a0180f2)) (q (w 0x59440a87d9055a 0x15c02c830a8527 0x28d626983089153 0x1c72017c1f3005d) (w 0xe5c61e44338866 0x19162ce86449573 0x3ac21dec3970779 0xa3c7154af78926))))) (q (q (q (q (w 0x277e27289de96c3 0x36425e3c1f31a85 0x13cc6634c338466 0x331e2bd8ee2987b) (w 0x32c227fc49509fd 0x12044da4cb1897a 0x34c61f88d74936b 0x330a14bc039052d)) (q (w 0x13946d64cc3891a 0x313e0028c4e9a6f 0x3b26a1c4931bb9 0x25ec34b4cd599aa) (w 0x32466648c908d2f 0x29025abcea516ad 0x2646c34a419992 0x2eca664c25f0136))) (q (q (w 0x84429e8db70752 0x131c124851105ca 0x138c60c89150bca 0x2f1a6bac5731dbe) (w 0x9fc6984bc7805e 0x313e02b8c4e9a63 0x3bea4c3c3f5130d 0x175c7344d879aa2)) (q (w 0x1fec11d82929b23 0x1534606429382ca 0x17dc5a28ba2981b 0x137a6d6cb05181a) (w 0xeb41f54dbf9772 0x37764328ed29bb3 0x1e6a715ce191e4d 0x39161568979112a)))) (q (q (q (w 0x3382734c47f0d45 0x240444a4ce18a32 0x240615687bb1c9e 0x9ec67084550b61) (w 0x8ec71589011c9f 0x242c3dd49018bda 0x38ae5898ac51c32 0x155c426c5411099)) (q (w 0x21844258e229d63 0x332276dc49908c6 0x23e433b84eb062a 0x2a0436286cd0ac2) (w 0x1dfc70c87e11c16 0x20343ff83390e7a 0xc5446982e4862b 0x204c76d85cd0a7e))) (q (q (w 0x36e43ff83391d62 0x130c260880d1c56 0x37ac25089010bda 0x1a2c6d68e56862b) (w 0x19bc33888f91182 0x240619f833d1992 0x230433b8dad1dd1 0x158436286cd11f2)) (q (w 0x7dc4808a81083e 0x1d3465f8e790f3e 0x1d4c4e74e0b8ece 0x382c1568a030ee6) (w 0x234c3d64007800e 0x3a6458689cf197e 0x21ec2df8a791246 0x3914333866910ee)))))) (q (q (q (q (q (w 0x1e2f680071c9e 0x2e065018b8110e1 0x15542bd8e4f1ded 0xb2c16685e70fc6) (w 0x8ec003810505ca 0x130418a84a10bda 0x201a003c2930986 0x382e45a81058b7e)) (q (w 0x3b4a715c8b50fbd 0x39162a58b051196 0x8fc0de8161070d 0xe1e72282ad0482) (w 0x1a246d686571df9 0x21ec42a8943119e 0x198433488ff10ee 0x1dec3ab83870cce))) (q (q (w 0xc4466188b50e76 0x382c29182cd055a 0x107a32bcac51c56 0x24041c3866993da) (w 0x1d3c17281f70b7e 0x2c2c188876b0e66 0xe1e66182ad059a 0x15042f3857b1cf5)) (q (w 0x1ed448589710596 0x195c1c382ad199a 0x234c08243878bda 0x17b458988b505ca) (w 0x24a2082c45d070e 0x39a451c43878aae 0x256447c86db09d6 0x6b400a83610d4e)))) (q (q (q (w 0x15ec2f382490416 0x1b940ac8387103a 0x2b1440083e7063e 0xb9458587bd050a) (w 0x200232bc2ad0bda 0x234c589881d070e 0x17b417286570fc6 0x13042618007020a)) (q (w 0x1e14983150942 0x41611d85bb17e9 0x133409681231579 0x114c00f85190792) (w 0x16ec45a880a8247 0x195c67988208caf 0x1c59a81050246 0xa4c18a84a10476))) (q (q (w 0x3c9454d89a8800f 0x393c46987b70452 0x17443ee853f0556 0x17b41728b810b9a) (w 0x11fc3f984c10986 0x1fc425087a1143e 0x4b411b826a820b 0xbdc0fd4315825e)) (q (w 0xc56575827b062a 0x96418a8a8318ed 0x4143fe855f062e 0x41625087f30476) (w 0x26c18bc5c31081 0x222c38d85570ac2 0x1fbc56287b702ea 0x1fc43bb8755116a))))) (q (q (q (q (w 0x28dc78e45c38fe6 0x1f7458988d31c2a 0x17b417281f70b86 0x11742eb84c10986) (w 0x373420f45c38942 0x251c4ce825d04be 0xb6406587270ce2 0x1ddc39c87dd0caf)) (q (w 0x48c63b49018abe 0x1fcc250805d116a 0x240412c87fd0fe2 0x1fcc08285c30ffa) (w 0xa4c250823b000e 0x1764bf87b0800f 0x2162082c5bb1041 0x23044a18b050662))) (q (q (w 0x541b086a70d4a 0x1b940ac8161035a 0x2b1440283e7063e 0x9241058da9050a) (w 0x1f9c2f382cd0622 0x16fc41588d30af6 0x17b417282ad0476 0x1d7c4e787ab1986)) (q (w 0x12843c587f70e86 0x206c26184c11022 0xa4c00387f71de6 0x6b64bc87b0800f) (w 0x1892105c5190b59 0x11742508cc30b7e 0x1c40a87fb0526 0xa4e3458d26800f)))) (q (q (q (w 0x3ca414086710f76 0x386447185af0f4a 0x36e419c8eb08b87 0x1eea312c80d0ffe) (w 0x1f842e18c6d0a32 0xbc463e8d108b87 0x155c2a086250b86 0xb942f68bff1026)) (q (w 0x37ac0b284c10986 0x28c22e1c0070f9e 0x1a2c45586971336 0x19c4328887b0cba) (w 0x8a473786730cea 0x604054826e8c4b 0x16cc2f082e508a6 0x2a628c8ce104f6))) (q (q (w 0x1f320c0ca19141d 0x6043ce8ac5116a 0x1f240fb86250f66 0x1a5e3b78751022a) (w 0xa042d785191c15 0x32fc0fb86249203 0x6043b3874d0f36 0x2ffc4808d3b1e32)) (q (w 0xa0456346978d2e 0x200463687bd1203 0x20742ab83870a82 0x1a5c3e887e317fe) (w 0x45446983e28d2f 0x130426185ed0d2e 0x35c46c341158942 0xf8e2f68d2f1c9e))))))) (q (q (q (q (q (q (w 0x14bc4f9898b0ba1 0x9dc69d8045130e 0x17b434b811507c6 0x59425084c10986) (w 0x16ec5c187b0822b 0x4546cc83530246 0x48e00381650b86 0x30f42db8a930fd1)) (q (w 0x37d474e43e399d6 0xf8c694853f09ce 0x2e1c5768aeb15de 0x1c0b285c3022a) (w 0x170c08a81050246 0x9ec0fd4105800e 0x45418a81648247 0x1f46788d8c862b))) (q (q (w 0x5440a682650e3a 0xc5459a8d1111c2 0x45457589b915da 0x1c2e1810502ca) (w 0x4562f68900820b 0x1fcc3f888b50fde 0xc562a08c6c84cb 0x17b45ff87f90aae)) (q (w 0x59425082650f6e 0x157c32b42658fba 0x12843ee82650ffa 0x1fcc3bb873902ca) (w 0x344410b884e84cb 0x130426182e505e2 0x338c36443e382ca 0x23840b7808b14a6)))) (q (q (q (w 0x2bac3fe89b91a22 0x1fcc3e5826507c6 0x4160b28007020a 0x1f542f68bff1b35) (w 0x4143fb8ef30fee 0x6043d64105800e 0x29c41ff42658fd2 0x170e17981fa87c7)) (q (w 0x11e41c78d6f1c21 0x8bc41c85c31b66 0x9ac04f89868b87 0x195e11782f315d2) (w 0xb1e1638e8d17f9 0x115c01083510f31 0x354428e8b9704ea 0x1a5e2f084c110d6))) (q (q (w 0x170a41cc2331071 0x30ea2e1cbff1e1a 0x51c2738bfd0b8e 0x2ffc1178dc904a2) (w 0x17240b4824e91c3 0x242e5ff822f10c2 0x11dc2ea8ec3130d 0x242c32b8db3058e)) (q (w 0x30041bf465791c2 0x56405983130f32 0x8424c85c910de 0xdc196486f97fe) (w 0xf341e38eb306fe 0xf1e3cc8351009a 0x2054348880910de 0x1c3ec882d103e))))) (q (q (q (q (w 0x84082845701ba 0xf1e06e83c690df 0xde42a683130be5 0xcf41ed83e510b2) (w 0x32ec26b8099065e 0x250c36b8421083e 0x23861ff86b71182 0xb1c0db804b193d)) (q (w 0x11fc163c5d5049a 0x1ac03e884b11c2 0x1e4c3a38839003e 0x1ebc45a88090ec6) (w 0x822470c7fb0302 0x5d433982910ac6 0x8a47768b0b0c4a 0xb3441687630f26))) (q (q (w 0x37447042098fd6 0x6043d7827f105a 0x702148c7fb102a 0x70623188610b8a) (w 0x3892231c27f1071 0x1774231807d1096 0x1f1414884c10986 0x1fac0c087af0412)) (q (w 0x1fec2df883100a2 0x41440f80070fb2 0xa4613985c28413 0x84437847f078d) (w 0xa4432b827508ae 0xf1e08280070fb2 0x22d440482090d2e 0x14440a882d103e)))) (q (q (q (w 0x1f643fd85bf1062 0x3232104c105000e 0x115e09f89cb135e 0x17240b58233049d) (w 0x2a62163c2c710c2 0x202419c831f1192 0x1f442582c7003e 0x20e403584570f5e)) (q (w 0xb1e3f587fb105a 0xc2419e822710b1 0x19743458b050846 0x19c403780751182) (w 0x25422b866f0cea 0x9fc3d7813f1396 0x1d8c3c98747058e 0x1fec3f582cd105a))) (q (q (w 0x28ec2fb8ec8858f 0xabc460887b160a 0x2c2c33786730562 0x1fac16387c51dda) (w 0x20b43b187930e8e 0x5745a242c78ff6 0x37140b9889b1082 0xc7c34887af1806)) (q (w 0x20243e2827507ce 0xb1c1e382910cae 0x128425584af01ba 0x16fc41880510412) (w 0x1d8c3c98747103e 0x1f6440a87fb105a 0x1fec5e28105000e 0x6f411f4007820a)))))) (q (q (q (q (q (w 0x18743c4861081bb 0x1c9c65e856f192e 0x2a0419f86d90e12 0x114c28c83c0820b) (w 0x22740ff885a82e7 0x17cc1de86b70a4a 0x1a4c03c8cc3174a 0x155c4208bb90cb2)) (q (w 0x6ec29241ff87be 0xcf432d86b50706 0x8265408619005a 0xf7c0ff84af1986) (w 0x164c2c882270446 0x4fc0368c8c8523 0x1f843d2899d108a 0xcfc19e8ce1158a))) (q (q (w 0x19b442d87ff19ce 0x1cf44098ae70aae 0x19c4355880d0efe 0x3b342e642c79412) (w 0xadc63485e8877b 0x259c26d8bb90942 0x214c03943c1827e 0xc9c16b8bb901f2)) (q (w 0xf0423f85d10556 0x2b143f087a51576 0x89c1118db919c2 0x1b6438485930b22) (w 0x155c1638ce70d16 0x204439e87591026 0x1d9a163c5ed101a 0x1dc4756876b158a)))) (q (q (q (w 0x2dfa1e3c97f10ca 0x13b41e3847f07f6 0x17b452584eb17a6 0x19945568947174a) (w 0x351a1e3c6a914e2 0x128464043fb8c7e 0x21422e1c86908c7 0x128436e86258aaa)) (q (w 0x89c11181fe8caf 0x19662ab85930b22 0x25fc3b387ad0e9a 0x7fc2c8469391b2) (w 0x1d9c3d686978aae 0x4fc1e084e08f13 0x3a644918c0d0f12 0x1af444e887703f2))) (q (q (w 0xf064b386930d6e 0x1d5c3bd8659100d 0x259c1e08ac50e76 0x46c3c446598d22) (w 0x281208dc79f0e62 0x2f40ff86350126 0x2e4400e84df1b2e 0xc9c48785f70c1a)) (q (w 0x22a408d8077027e 0x3c0088c068237 0x88c08d46938026 0x33845628a63044e) (w 0x82208dc19106a6 0x164411383df099e 0x1dec40385570b26 0x1892104c48d0916))))) (q (q (q (q (w 0x195c45a46258942 0x155c11185928caf 0x46c39d88070412 0x122c24685d10556) (w 0x1a4c2f6865908fe 0x1ccc34b87c28237 0x298c11382230452 0x155c3e142099152)) (q (w 0x1cca32cca510b22 0xbee005873705f6 0x8845dc8b5b186d 0x82415a82b705f6) (w 0x1a4c4b383c11626 0x88c0dd42098cb2 0x1ad432d83830a4a 0x89c19e802d0c32))) (q (q (w 0x35742c98a810e66 0x17441558cfd0aae 0x1354267847f091a 0x19641ef83e500b6) (w 0x201c2ab8d5c8443 0x46c11082090f72 0x289208dc5ed0cae 0x2b143f387ab0b86)) (q (w 0x189451c420999c2 0x17b410488051252 0x21a42318b808413 0x2b143f387ab0443) (w 0x2f3a17dc5ed19c2 0x22b43a582eb133a 0x1bac11385e710aa 0x15542ae855b0dc6)))) (q (q (q (w 0x24a418f89890b36 0x123417d880507ce 0x8262f682090916 0x17443a5847f12cd) (w 0xf9415582b5056e 0x2944531855d0ab6 0x8243e082291aba 0x1bf4384811b1056)) (q (w 0xa3c1e3868b0db2 0x259208dc2c70bda 0x82653886ab0cca 0x31ac05e81191aad) (w 0x1dc62484db0c6e 0xaac03142fb827e 0x11fc24685d11772 0x89c11183df05f6))) (q (q (w 0x1b6438485930b22 0x1e9c09f82090d16 0x35746708ac50fc6 0xe1c78d88011dee) (w 0x1e0c3ad881b103a 0xb1c2f6811b0e7e 0xef476b853f08ba 0x3bba031c0070bda)) (q (w 0xefc27c831900de 0x28242758c8d141e 0x25435486ab128e 0x1d405683fe8237) (w 0x2b609f89671772 0x12345ab82d71771 0x89c11183df015a 0x1c245228b4f0b22)))))))) (q (q (q (q (q (q (w 0x4fc08d868b0db2 0x338456287c90f3a 0x1cd43a8876f0fae 0x1f541e286dd0f9a) (w 0x26a409c82b8815b 0x1a5427c879d032a 0x181c58984ed0a8e 0x1f2435486ab1412)) (q (w 0x8a463687090e22 0x1f3405687b31d76 0x1f543e887cf0dba 0x1f5c1e2876f0e6a) (w 0x3b5c29f828f00c6 0x18e00385ed077a 0x155c1f38a6715cd 0x48e1658122815b))) (q (q (w 0x65606585db0fc2 0x2ea163c2d91991 0x1e946aa813f002a 0x9b422982e70116) (w 0x8d413d85b304d2 0xcf40b782c70fc2 0x2824490856d123a 0x65439386ab0ce2)) (q (w 0x12b43bf873d0a32 0x2fbc52541958abe 0xb7415b8d388707 0x1a7434f861d005a) (w 0x24842b6830d0646 0x193c50484ef03fa 0x15342a582290d52 0x35a2191c55f0706)))) (q (q (q (w 0x325c2b78bb9027a 0x1a2c38487270b32 0x8a41c1854d0646 0xd4c0ca87bb05c2) (w 0x205c256855f1bce 0x204439e877f0eb2 0x6560318007101a 0xb863cb82090f61)) (q (w 0x39da191c23513d1 0x2f5a1dfca090412 0xc8c1df8b0d0e16 0x64427b84f902de) (w 0x22c4a38a091156 0xb842568a530abe 0x1aa44a3892302e6 0xefe1a98191000e))) (q (q (w 0x1d2441985410521 0x2f5c5a786fd0d26 0x412148c709187a 0x12b42db8cc30e8a) (w 0x1a4c61e8bd70522 0x2f7c21042918e12 0x5f419143c198d6 0x22c04a87ed078b)) (q (w 0xbea1e3c7b10782 0x16442c984cf0446 0x133c624863685f7 0x88c00e8599017a) (w 0x18442fb861d0c1a 0x12bc255813f00ee 0x123415b8c6289ab 0x2d3c17d854d09aa))))) (q (q (q (q (w 0x1356255813f0d26 0x156e47c88c11b59 0x182c00e80bd0c6e 0x13542b188410c3a) (w 0x4fc1e384ab095e 0x1d243cb87b100ee 0x1cc21e3c1910d26 0x2c3408288dd0782)) (q (w 0xf1c256855f1986 0x1a2c36c870902e6 0x18c0038353077e 0x2a621dfc1950d26) (w 0xc8c3ef43c78672 0x22c19e816f10fe 0x202c5298921123a 0x248c75688ab078e))) (q (q (w 0x1aa455689471412 0x247c683893c89ab 0x23e4460889d1b5a 0x12ac25786a70d4a) (w 0x1e5c40588b5078e 0x4121e3c6930e92 0x330c45a8b0d0e76 0x1b641e384ad0abe)) (q (w 0x18c00383bf09aa 0x2cba1dfc1950d26 0x28846d6819d00ee 0x1aa4538864f0cca) (w 0x153410344d582be 0x13543848383169e 0x65a103ccc30452 0x250c32a841f09ea)))) (q (q (q (w 0x137a2b6c6e30dda 0x30342c585f714d2 0x15842b68a4b169a 0x1a4c66182070ac6) (w 0x8a426a86d902be 0xaac1658ab2840f 0x1664269830b0612 0x3a442fb456d8452)) (q (w 0x15b42b183168b87 0x148c10384ab095e 0x135434587090522 0x1d243cb87c70452) (w 0x81e349828f08ba 0x9b2148c22909a9 0x1ed43cd823504fa 0xcfc16382910412))) (q (q (w 0x12b42af8a81067a 0x251c529808b0ce2 0xa46504891d02de 0xa4418bcbd50ed5) (w 0xa46354864f1246 0x81e1e38353040d 0xf1e36c8b0d0209 0x157c66188b50522)) (q (w 0xefc4a28207095a 0x65403180070d26 0x22c1e287e6840f 0x5cc3d583c1012a) (w 0x20bc2568007100a 0x642f8860a8523 0x10041b0833100e2 0x29c45568947132a)))))) (q (q (q (q (q (w 0xbfc2cc43bf863e 0x15344e842ff8bb6 0x159c2b2874b044e 0x32f426f813705fe) (w 0xefc36c87090e4e 0x1d0c0c8829107ce 0x20bc2568cc30ebe 0x6c681860c8523)) (q (w 0x2d34510819d00ee 0x57c354864f0cca 0x15345dc43bf8452 0x176c2cc89f705b6) (w 0x1c2411484ad192e 0x4dc26f44d58e4e 0x15342c5874b0adb 0x4dc15a8e348c4b))) (q (q (w 0x182c306861d0bee 0x195e3c5875f0e86 0x1dc6498c5116d9 0x19ac0ce86570036) (w 0x250c467863d0caa 0x13b437186eb0dda 0x13542b385650c4a 0xefc34586d9197a)) (q (w 0x330c3c5875f0e86 0x8a40af882f095a 0x57c62f43bf8f82 0x15943124657863e) (w 0x135465e89d10ace 0xefc32b86d90e12 0x330c14887c10452 0x1d0c3af882f095a)))) (q (q (q (w 0x81e0ca8063040e 0x1e9a148c5b71039 0x3cc43c1873f0412 0xefe40081910a32) (w 0x17dc3068a3f0035 0x8a45a6819d1d1e 0x30341df87bd02be 0x1cfc354864f0cca)) (q (w 0x48c3f143bf8f06 0x20842af80cb0bb6 0xb6c18441239036 0x164c269854d1772) (w 0x1e0c39f8ca90b32 0x206c2af8b4f0eb6 0xb6e41084b10966 0x5cc3d3858f05f5))) (q (q (w 0x4f424682b709c2 0x157c3ad878305b6 0x1c2436c868b1036 0x1c9c09184b10322) (w 0x48e4108801077e 0x176a16dceab1b15 0x8d416d82cb146a 0xe0c2cc87e30a7e)) (q (w 0x3bdc3de82291526 0x1a2c38487270246 0x157c0ca8007077e 0x81c40d80631042) (w 0x17c45c580188247 0x1754308860d0556 0xff423f848d168a 0x2ab454c83610666))))) (q (q (w 0xc7c1f38a710cca 0x1b6417f84de85b7 0x32a217dc7270e12 0x12cc25888411d26) (w 0x1c242cc822305f6 0x261416d42ff8db2 0x152c2a682ff0d52 0x48c1f38cef0a7e)) (w 0x1d6c40d88210abe 0x18c103873f0f06 0x123832a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1472713363241877508),(3,1035948325181489338),(12,145138219417609),(13,145140366901257),(14,145140367032329),(16,11275534473),(17,13423018121),(18,13423149193),(22,15089778950057228369924),(23,15906611389),(24,1044962122310475815),(25,7859128224800700661913),(29,13691617436),(33,14942214005766452543494),(34,7822248250201748045976),(35,968374537346662553),(36,1148520721666203814),(40,17181794485),(41,9445854489604284637383),(46,102768066297849343069823029),(47,2793753),(48,233653469315113),(49,77078208514929642425712820),(51,1049465171914481850),(52,1878015339741216787),(57,1261037034668236822),(61,10182836931263069331474),(78,10256632915856673923090),(84,5172631010476250655314609458978974),(86,486447590541025353),(89,50583239688228),(101,1720444884026638391),(103,42540346715011034460966101583880421512),(110,762596756419381987495850934278),(120,1531399800871174173),(121,175926021586973),(129,828761849185181853),(130,571695480152929804620695100627253037416452),(131,65289853400927223747420313),(137,1261060124546637832),(138,1148554807667499177),(141,573053784970557694205321231211397424218116),(142,129758010237125),(143,75263528436841002149552264),(145,75264118759690552886067253),(154,1585318752055189529),(156,1261054626854281224),(160,10805821596),(161,10805805208),(164,1044933531653185672),(177,188182603630526434778317717508),(178,9187514498682141180090),(185,136902687924377),(188,1324114368627277863),(189,8781505959783715651753),(192,423386197688508441),(201,7822248249102035116184),(204,1333094629511577608),(207,6896229735601608885873161007079428),(209,973123632709161347051967086596),(212,128657088217147),(214,93096659740932309202206773),(222,25692219556204164505796614),(223,855786745283059866),(224,77682892808186039157612719),(229,129206442090654),(230,8670825501388973662362),(232,8191340772507713486999),(234,180333329285137),(235,175926021562405),(237,175929175679008),(240,169878573359129),(241,126941195826498353548836900),(250,842274297536159913),(252,233653469503535),(253,104465954169001),(254,13209201878893743906852),(255,2219134368143285727054565860860945524018251828497242701828),(260,1042371205408526861721361580036),(261,1153058408301666473),(269,589325654989379256912983703718),(272,77380660686673759569354777),(274,162730741145638),(277,11879694508),(278,11879678120),(289,229254349103172),(290,11363685279701645303828),(292,113262516822174),(306,70728875746904060782633019),(328,128657222787158),(329,230901602918425),(330,140203706269759),(331,855786745685713044),(333,631424382033583241328196108463),(345,1387141124380139545),(348,188185324230183448801647394820),(349,1116994424561541144),(350,112162871140533),(355,6287861445035046257876057496616964),(365,4694628107960604175938831200783268058897629188),(367,118477608298068373619736582),(368,8539523362621140329369479294550020),(369,7822257256847622438975),(370,13825851550),(372,113262516986039),(381,1891581669866717264),(383,69787045917100248357865532868939268100),(392,26297272802366881110859795),(394,495454789795504169),(395,162738995634193),(398,180325074935878),(401,9187320822454331687062),(403,175926021685273),(408,1540282755446284355),(416,12027736546106405347394),(417,6653437517734143567478510691098649),(426,12986931216838931570757),(429,12101455968956655894536),(433,1612349146650828847),(439,6863004044820049281179),(440,70729982767761952366329962),(441,4685887373722404691993),(442,75264155603631956639121576),(449,60480387719209),(451,58830784995401),(460,186922681638989),(461,210015244378174),(462,193521361985568),(463,23891517517),(465,1712331),(466,67103500542408131735937196),(478,140753327841467),(480,3468379745757778092054),(482,1121499123834757270),(483,69787045917105689040612194900787642372),(484,8560293671679284551816),(494,119997989021192406117449752),(496,1585318751585804361),(497,231453372358676),(501,14027440332),(502,14027440328),(503,14027423944),(509,15975272227732988534809),(514,71939646596776409353797790),(518,1582161660512826952449269436645382),(519,616560638564835967172504641687),(533,126457461932231),(534,1148538315932745878),(537,122609707712663),(555,391845606865444884),(560,1071986469458731210),(561,140754601893951),(563,129207449116883),(566,1148521271623344298),(579,1531273906789916740),(584,121510733455532),(602,1540281106178498585),(603,1860056470931497033),(604,1540300897387798553),(620,7859159751647963676825),(639,986405429872664729),(660,2892119),(662,180875837481028),(663,1153043015340040357),(664,9371999941715869622344),(665,69521425968616984666505402),(675,195720251088973),(676,195720250826797),(685,15386354518860123734020),(692,180875367620644),(693,1612347497383387183),(694,193520355377183),(695,1720444883556876335),(696,2555858464789129534723152861593606),(704,139654017663206),(705,112161730027669),(730,9445854489604351402137),(737,973127259744996222755227697156),(741,1071983718733234334),(745,104466155413658),(760,1751936540138848260),(761,59379332710420),(762,1769950938648330244),(763,14499483139698522718212),(764,1787965337157812228),(765,14794631044877875544068),(766,193132550251319538200571092998),(767,574473699433001613256558190728),(768,28253716516),(769,130857655943355),(770,22885007428),(771,3547457),(772,633902372935392136912942972964),(775,3252489),(776,14315015698961427202052),(777,1582216129875072045039775274549252),(778,14610163604140780027908),(779,71946189447526627066582140965877841926),(780,14942204997467551956996),(781,118478825963314075041660934),(782,14351918195407746891782),(783,140204444467390),(784,14610172612439680614406),(785,1071985918763294901),(787,11806163931544514986007),(788,1878041731241902147),(789,129757137559733),(790,3252501),(791,3186967),(792,107603548012694449416273938),(793,20669964333),(796,414377900331573318),(798,3514649),(799,3547417),(800,16644522091),(802,131405800923300),(807,3449129),(808,3481897),(810,3547433),(814,3514711),(815,15384863813639971618842),(817,69521204589670402503540886),(818,3449141),(820,169880855437382),(821,3547445),(822,196819762864198),(824,3449143),(827,3547447),(828,382838407610933273),(829,3416411),(830,616561243027750283584143270052),(831,6936804533563975966793),(832,76775423657701024126189662),(833,846777897163571371),(834,3984920108869139955744),(840,463921344993206345),(841,6912925703),(842,195720317870121),(844,279256165937184806),(845,3800299527601094262825),(848,12064512921968861904900),(849,17181671533),(852,3449189),(853,3449113),(854,129758144315579),(856,3187019),(857,1071985918763294931),(860,169328347815977),(861,495455339551440964),(863,2029326516585909895176),(865,2810177),(867,981904030073307208),(869,1441184870067265577),(871,1121523314298650777),(873,1121523315104096440),(878,4058770141606545367113),(879,9187311813598091051032),(882,37387422310436),(883,59377654865961),(884,1153061706769293471),(887,3023207),(889,68310950437828386891301030),(890,1121517267924459668),(893,3416427),(896,74962182506741867878875302),(897,21103421492280426249685019343900950532),(901,3023201),(902,7969952822025031942296),(905,8043600154838470156311),(906,103371053621283938575827002),(907,103366442524820),(908,115461338890421),(909,423386197419933718),(910,122609909039255),(911,15168323765),(912,23891124260),(913,1148544913539522743),(919,130857387475119),(933,569483248557709473859642834972),(948,481941791286419529),(950,255041944849009795357267329028),(952,210470662604424519479910858758),(954,188186834760201105790816354310),(956,139653682085990),(958,1148540514956066990),(960,131405465313438),(962,70125113957525223174881433),(966,414377898519371801),(968,574474002033287802400930152614),(970,70124745022643199228035208),(972,8560262144282467025032),(1051,8080646798915438813337),(1053,8560329690579088072873),(1054,7969961829224420925593),(1055,1044962122311188649),(1056,14462598659850004201478),(1057,193138595101778536932424335364),(1059,9187519002281500098761),(1060,9408897944465281007823),(1061,15906726044),(1062,495454789795708998),(1063,140204444598462),(1064,140204444598494),(1066,3383607),(1067,26297272802366881110859801),(1068,188186834870841032338734891012),(1069,196819762864166),(1070,8781708649255677542556),(1071,130307900022971),(1072,14832853164),(1073,2810197),(1074,1531274456545533971),(1075,129208120131762),(1076,3210116308882340356121),(1077,140202699612334),(1078,9408915967110395953323),(1080,28413151353713248679927833),(1081,186923151433801),(1082,1396163717401862169),(1083,3481957),(1084,1148548761293119647),(1085,3481959),(1086,2941239),(1087,2089303614319446410256819423412228),(1088,15503868082),(1089,8191345281054270775475),(1090,17181548747),(1091,1076488969238724799),(1092,1616818657256849444),(1093,495452587551006761),(1094,855786745484402842),(1095,130305752391836),(1096,131404995747998),(1097,136904701427881),(1098,169328750534697),(1099,1148549312122773662),(1100,1121518367436087446),(1101,195718774595620),(1102,3383655),(1103,197366364151828),(1104,9187518998432269516950),(1105,1121496924677259414),(1106,968391031363518614),(1107,8523413693780588830886),(1108,21475328017),(1110,3514697),(1111,8117540287063394943124),(1112,8523364153085176234136),(1113,69521462848593783112138902),(1114,463922444504834121),(1115,3023129),(1116,3383679),(1117,2924853),(1118,37386952450068),(1119,1121523865061073065),(1120,3416405),(1121,414377899861647401),(1122,15503868091),(1123,187470289600532),(1125,2924885),(1126,59379332751380),(1127,3514709),(1128,229251731496980),(1129,1153061708111470767),(1130,968391031162069145),(1131,1153061708111732943),(1132,22817710085),(1133,1153058408234655928),(1135,1058466323385409690),(1137,1153058409375244441),(1138,104466155479194),(1139,1333105624627839001),(1140,119860996030548),(1141,1121515067961417897),(1142,2629929),(1143,15348808079693894058046),(1144,2629943),(1145,2941281),(1146,2548009),(1147,163281637924902),(1148,3416421),(1149,13171335596735547645977),(1150,1153058408301502617),(1151,3416373),(1152,1153058407294869673),(1153,1153058408301519029),(1154,187473041522761),(1155,22079701060),(1156,3394583759515912765460),(1158,2531609),(1160,8781695141208057897161),(1161,1153061707843354831),(1162,1153061707843297487),(1163,8634076146023964197018),(1164,1148521271623344282),(1165,8781695141208057634985),(1166,196821105041446),(1168,196821105041478),(1169,2916357),(1170,1245189),(1171,175925820301343),(1172,60480320872521),(1173,1144036913717919911),(1174,1121523865061089461),(1175,382846104058011673),(1176,855786745819873430),(1177,2892117),(1178,153933305774088),(1179,170435509993527),(1180,4058747610963085148168),(1181,193520355319840),(1182,1612349146651091017),(1183,70730351788228314702274719),(1184,6973698021711395790996),(1185,3383639),(1187,3449175),(1188,210562785665094),(1189,2531625),(1190,1121523864993988761),(1191,1481740908562669641),(1192,1071983720075149383),(1193,9187433412445821239448),(1194,193520355475487),(1195,1040432681274720406),(1196,3481929),(1197,828762948696875158),(1198,7010591510958326538409),(1199,8191340772507713487006),(1200,124258908332215),(1201,9372067505057135509588),(1202,56498437496288963642952000015119286276),(1203,193520221216799),(1204,1477237308465422404),(1205,70126220762173494508462216),(1206,116558635663509),(1207,14228742341),(1209,196269000269892),(1210,59379802611785),(1211,109963645902920),(1212,1387155418501259289),(1213,1540287703718486089),(1214,195720318197833),(1215,1531274456545533977),(1216,128657491050555),(1217,170428262178854),(1219,66196510993748888892383384),(1220,195720251088969),(1222,65289853400927223680278664),(1223,153933305790472),(1224,1441184320042999840),(1225,1441185969578876953),(1227,12101964876264102830088),(1228,25703579684),(1229,175925551824927),(1230,170430141227039),(1231,7822248249102035091608),(1232,495455339551580233),(1233,129207381754012),(1234,175924880646176),(1235,12618036865012607672345),(1236,175925887369241),(1237,169328347684884),(1238,1117021364676165700),(1239,2547993),(1240,1040455773703495846),(1241,837761893560393765),(1242,1585317102452645968),(1243,193520355319833),(1244,1144036913717919918),(1245,2287643980713353723912),(1246,112712626946228),(1247,186922681573396),(1248,195720318197837),(1249,1400676113659125801),(1250,128657693196491),(1251,959382179283705925),(1252,170428262178838),(1253,1396163717200535577),(1254,382846104527872041),(1255,215427258686277483925356986372),(1256,202317387866160),(1257,202317522370633),(1258,1121499673590669476),(1259,14832804012),(1260,102816485245076),(1261,486439342995439636),(1262,127558852591799),(1263,130857387475127),(1264,1153058409375244457),(1265,195720250826793),(1266,3800308534800348946457),(1267,70730646913600100204798038),(1269,4706034071855447284954699705802777),(1271,60453153980258383022432328),(1272,8043627195683929669788),(1273,1121511768218574996),(1274,1585317652476911689),(1275,202317522370601),(1276,9187446923243293974664),(1277,8560329682882372378760),(1278,1121514519010992287),(1279,1153043565163274450),(1280,46733271146525),(1281,28412966877251568434323481),(1283,1860038328989442073),(1284,3449191),(1285,6490571638195020065915256388501508),(1286,130298302603337),(1287,1540282755446136857),(1288,414377898989232148),(1289,76774611775747709710598204),(1290,1153058408503091386),(1291,227062506569815),(1293,170435510526007),(1294,414377898519240726),(1295,423388948212391961),(1297,162730472685576),(1298,423388948346626073),(1299,230903750819913),(1300,15906717853),(1301,127006345191574),(1302,3468402264857574424644),(1303,8523251547150365376681),(1305,2810167),(1308,193520355475529),(1309,1612349146650828841),(1310,130857655845051),(1311,1387155418031357977),(1312,4103821730129905604458846211468615068827123718),(1313,15168323771),(1315,15772303547),(1316,23892697156),(1317,195720317935657),(1318,194069977014345),(1319,51683221217353),(1320,202317387923497),(1321,188025011888150),(1322,119860995547220),(1323,130857723322570),(1324,1153058408234393753),(1325,15385557452105359728681),(1326,140754602672239),(1327,119858848063540),(1328,1950085029682249736),(1329,111232982473814757773639728),(1330,855787295844245658),(1333,188026622558295),(1334,124259512524978),(1335,8191322759759008489673),(1336,3449173),(1337,124258908299445),(1338,202326044966953),(1339,1040453574143418569),(1340,3514721),(1341,8080592741425252499626),(1342,193520221159449),(1343,193520221102105),(1344,495452590168531014),(1345,495452590168531017),(1346,17181802557),(1347,1148531167496462510),(1348,1121518367436087494),(1349,194070111248454),(1350,3481969),(1351,194071184875561),(1352,210563859349552),(1353,572017632728244265),(1354,124259512541362),(1355,990912328639176863),(1356,180325611806790),(1357,3023169),(1358,1531274456545697812),(1359,1148548761561784510),(1360,15168323767),(1361,15503868087),(1362,1153061708111864030),(1363,15772303543),(1364,129207314866359),(1365,128657491918932),(1366,3449161),(1367,1121515067961442473),(1368,104466155479210),(1369,129205368488123),(1370,9445854480257496055977),(1371,129205368479898),(1372,1486237360290619461),(1373,7896161310237211942935),(1374,9187383865151929393302),(1375,1044962122310475847),(1376,104466222637223),(1377,116560313409685),(1378,1153058407294771353),(1380,8670825501939333480623),(1381,139650057068596),(1382,77380661371278630511632457),(1383,170431751839791),(1384,1058450378587521197),(1385,140753260478620),(1386,139653681938516),(1387,76773504971112083230613572),(1388,999919528296767686),(1389,1071985919434211494),(1390,1062978720179642575),(1391,8781690634858913194150),(1392,76773431058011906330050619),(1393,8523251548799699968169),(1394,128656686538949),(1395,1612347497383649353),(1396,15772303541),(1397,139652943757487),(1398,1144045712428490966),(1400,1477220814649892889),(1401,139654017630367),(1402,14966989000),(1403,120411020501188),(1404,1076484567702298788),(1405,139653681676340),(1406,1071986469458690235),(1407,139652608213087),(1408,14631256191),(1409,981902378591313972),(1410,22817710157),(1411,17047437371),(1412,1153058409375260825),(1413,463903750927867945),(1414,23623090193),(1415,1153058409308422345),(1416,22013345799),(1417,1153058407294886041),(1418,1153058408100192409),(1419,118780983649272328546811908),(1420,70125556787483129102762137),(1421,202317387866153),(1422,8560329705974331408550),(1423,1396185707433091094),(1424,175926021685289),(1425,463922444840394825),(1426,995415378645057725),(1427,194069977014340),(1428,128656283091025),(1429,175925887311897),(1430,7932955736791659724953),(1432,8191327264458147291289),(1433,999917329071923353),(1434,139650057699387),(1435,2941249),(1436,1153058409375523029),(1437,186923084324937),(1438,414377898519330841),(1439,231453372358724),(1440,486426146708422676),(1441,2695449),(1442,14499559723433250127876),(1443,15906439365),(1444,1121526613907513541),(1445,128657827389637),(1446,1603328201755893801),(1447,24696963149),(1448,12101424440460393652249),(1449,169330495365149),(1450,3394583759515912937497),(1451,435574391173376788136621701991142453723140),(1452,1540282755446136863),(1454,176475643224084),(1455,382840057213919257),(1456,139650191056955),(1457,1153058409308299417),(1458,12544200348022356746265),(1459,1153058409308414153),(1460,1603340846676647972),(1461,1148544913472209071),(1463,162730472669201),(1464,1153058408234410137),(1465,1144016572148334655),(1466,382840057146810393),(1467,1873523836016967716),(1468,462798143642073377909074563626426305658884),(1469,1477227411921223688),(1470,1477290084553793604),(1474,1035926878865449012),(1476,9187478468235586101401),(1477,1387141674135920659),(1478,1585336893124976672),(1479,235851553144864),(1481,828762948897120277),(1482,98966449619093),(1484,193520355352608),(1485,990912328639266975),(1486,66499000698575873895497877),(1487,1657385143193149513),(1488,1441221703706779673),(1489,1531274456545533981),(1490,186922681409565),(1491,616561243064661787781352554648),(1492,128106796474565),(1493,77380439906764760778489880),(1494,1441185969578876969),(1495,9482693929058885583050),(1496,13624737989),(1497,119860459299015),(1498,7379121015682247081991),(1499,2810185),(1500,24482445145825900224364548),(1501,139652272644191),(1502,120411020501140),(1503,8117535783464169840788),(1504,990910129817329860),(1505,7951576107970825062336224156581894),(1507,1121526613773295805),(1508,2892097),(1509,9777116656828877504516),(1510,175926021586969),(1512,202315508850736),(1513,22951944199),(1515,24696963089),(1516,117661368910023),(1517,71939794188743398412320967),(1518,1067457028019355804),(1519,2810137),(1520,9187518980837935972488),(1521,170427993677846),(1522,100065961246871),(1523,500948815418089239960512506049772910592004),(1524,1616862092127297609),(1525,117579473290159396143366150),(1526,3023205),(1528,140753260740789),(1529,855786745484386458),(1531,1531273906789720089),(1532,1153058408503091397),(1533,139653681234011),(1534,13691756725),(1535,140753260732597),(1538,188573156950054),(1540,7859159753297432559769),(1541,9187437918794227794073),(1542,23891189805),(1543,93700237423229859704143944),(1544,194067963543584),(1545,103372529342778942411227223),(1546,210470662272342588258800156676),(1547,9187528014428490023111),(1548,1153061708111863998),(1549,572013781216305193),(1550,7969822187946138304648),(1551,486422848643440681),(1552,89468996991526062845804580),(1553,162730472685604),(1554,1153058408301404313),(1555,1153058408234295449),(1556,65289927187889774153334920),(1557,1896059428487593992),(1558,1004406083547381919),(1559,170432825581606),(1560,1062978720179380399),(1561,136901815607465),(1562,15786164666075751062768738668069830660),(1563,1657495094422855727),(1564,8191322758109136625814),(1566,139653681111143),(1567,990912328840544404),(1568,120410819035284),(1569,2029312998639262662664),(1570,1585314902892421152),(1571,1540281106178695193),(1572,1878051627853062169),(1573,1121523315305283753),(1574,1144045709810909342),(1575,342297763620593673),(1576,169328347815956),(1577,1441321209106374688),(1578,8781695141206178521257),(1579,1441321209710420013),(1580,9408686257138100986026),(1581,202317522083888),(1582,202317522083881),(1584,175934544527385),(1586,170979897163798),(1587,175925887361063),(1589,1261054628464893974),(1590,495455339551318057),(1591,1148548761762881719),(1592,12819243180),(1593,1148547112294277310),(1594,188022595969046),(1596,200564724438556292318079533060),(1597,51681945788441),(1599,9408807852129016660127),(1601,129207314866357),(1602,8080646800015889784982),(1603,188022595969094),(1604,1540287703517159497),(1605,117658147291287),(1606,10330568524683647590420),(1607,59485184131470611577680754246361939972),(1608,7220805236920506040623262741954566),(1610,1585336893997506640),(1612,69824827285529),(1613,1148547113099509926),(1614,8154442768665032409258),(1616,27985281092),(1617,8006846305223574782101),(1618,1058449279075893402),(1619,1540282755446251587),(1620,193141617527008043445176549380),(1621,9408839380075791401135),(1622,69520097636390697001517108),(1623,1144030867007455301),(1624,9408825884121323061434),(1625,103915929665685),(1626,117660563210391),(1627,7896035226496384942232),(1628,7896156824236415303832),(1629,193520355418141),(1630,1585336893661945933),(1632,194069977014292),(1633,51682751193117),(1634,8043739782374401204373),(1635,140203504656559),(1636,6287802019077125185725624316198916),(1637,122607761555607),(1639,8781695141208057569449),(1640,8670969634170108092603),(1641,7859159754946901352601),(1642,981896880899457179),(1643,1121517267924459716),(1644,136901614280841),(1645,1121523315305259177),(1646,918837140670292132),(1647,67103316034430050258829470),(1648,1153058407294886057),(1650,8117540287063797440665),(1651,8634031088584394391636),(1652,14315164335341316472836),(1653,76775423657685629755785342),(1654,60480387940420),(1655,60480387981385),(1656,1071985919098437788),(1658,1441272834487590974),(1659,71637009259452786955165844),(1660,1860034479021023257),(1661,3948067141022531379222),(1662,11806970141853008494624),(1663,1396185709312139289),(1664,628930063954456742795341447322),(1666,8744603467186022228116),(1668,950360688593019028),(1669,9187469458837174059208),(1670,968391031027605652),(1671,226505704210464),(1672,1121500773102297254),(1673,9408884439712907468966),(1674,16644915386),(1675,71335294344902343942168731),(1676,139652338770006),(1677,13691756731),(1678,65893504672012993299824796),(1679,1153061707843092655),(1680,8597223187524143866025),(1681,7748461272806861381768),(1682,846777897163571369),(1683,175926021529625),(1685,409875400551432265),(1686,140753327792309),(1688,968391030021103769),(1689,14631256171),(1690,1121513418693992617),(1691,130857387573446),(1692,279256165802967076),(1693,9445854488502490955929),(1694,616563660990092499133325181110),(1695,8670969634171383144620),(1696,8670969634171584471212),(1697,8080633281519486927003),(1698,8523224525002509721750),(1700,140203236450487),(1701,9408879910273146044591),(1702,117661771563207),(1703,8781690628810659405990),(1705,1148547112495603902),(1706,8560118008201522495624),(1708,200564724659903718100427653124),(1709,1040432131384615062),(1710,60480320610345),(1711,1040435979809628329),(1712,1148544913002389663),(1713,131407411994782),(1714,16040845503),(1715,5497399979082294435862),(1717,999919528095088794),(1718,1148531167496429742),(1719,140201558532279),(1721,140202699579566),(1722,1153061708111864023),(1723,6936804533563641110676),(1724,8117535783464170070169),(1725,129757137559725),(1726,1148547113099706558),(1727,8634067138824910708890),(1728,1035945570563047519),(1729,1144019320927740062),(1730,842270998262964375),(1732,842271547012087957),(1733,8670956115124821647538),(1734,17047568570),(1735,140201558532283),(1736,1053944579467051135),(1737,2924865),(1738,64080005230596461482508444),(1742,9408830389920309264538),(1743,139654621479007),(1744,990912328102305951),(1745,93699573259368511960678462),(1746,9150395755226269704217),(1747,65289816507438526035574920),(1749,15168323751),(1750,118790097390188403722682372),(1751,70428120337833205308014750),(1752,238048428498969),(1753,102265185853589),(1754,128655343738938),(1755,1062978719843868847),(1757,15704998015),(1758,990912328840503455),(1759,7139640927117044023899518067064836),(1760,1612347497383387177),(1761,6936791021115222990996),(1763,837768498012176421),(1764,828762948898160788),(1765,113812272791734),(1767,414377899861647385),(1768,17047683258),(1769,75263823593768775060996251),(1770,195724143591492),(1771,918837140468826260),(1772,15906513102),(1773,1445703313101611033),(1774,7221379650771100442851810400665606),(1775,14832853189),(1776,1153061707239121071),(1777,7896044216645155479575),(1778,995395035397914781),(1780,139652204683348),(1782,76774169053898738519490645),(1783,76773431058011906934276181),(1784,76774611775747709710614620),(1785,1144016572014461054),(1787,24764055588),(1788,5152316418058945409739649749311661),(1789,9371999958215457046634),(1790,8707723493685574607012),(1791,128658296529007),(1792,8080529691030267969695),(1793,999919527893991621),(1794,13134919548979213008954),(1795,69520097636384093220847669),(1796,140752186941621),(1798,1540287703718486083),(1799,6936804533563976687785),(1801,67405510600343111440179366),(1803,8154447284909244899501),(1805,8117553796212875280533),(1806,7785453845094555959446),(1807,1071986469458509980),(1808,9371999901033871777828),(1809,129758144315565),(1810,1071986469458526366),(1811,837769594772381754),(1812,131407344656581),(1814,9408879933363896836265),(1815,12618626906386405867542),(1816,77682892812696235988861086),(1817,8781713157805926269126),(1819,66196289538246061134823594),(1820,8670956116224333275310),(1821,8338730057169554972838),(1822,126456320483430),(1823,126456320483439),(1824,69825901027369),(1825,8117553799512148492474),(1827,140203236311215),(1828,128655075303478),(1829,128653061480472),(1830,2924897),(1832,12138236856667090534426),(1833,1053942376886517823),(1834,9150620988541065723963),(1836,66499000698575874499756190),(1837,13577947662515201490992),(1838,9150620990741029388348),(1839,846777347407683748),(1840,13614057454504576884761),(1841,8191322758108935348379),(1842,1035930177400258623),(1843,614084758301793266685036757173),(1845,579423041849166354041840025751),(1846,76775275885572457317597311),(1847,1396172513293557801),(1848,8523323606393536454814),(1849,75263454537274166670033052),(1850,414377899526103081),(1854,7139635975356886882378418470567940),(1855,202317522362409),(1856,950363987530563738),(1857,1148549312391143607),(1858,8080633281519486935193),(1859,2089303612203088243570582719954948),(1860,13577857590521580322922),(1861,116560715833428),(1866,195728707903685),(1867,71335294317890093301924021),(1868,24025817095),(1869,71032472495102539003814066),(1870,71939794188743398815129781),(1871,1612358492499599401),(1872,1261090910939324436),(1873,129757137698997),(1874,21475344401),(1875,89470250856639041773010968),(1876,71335294313368899676373157),(1877,1062978719374221499),(1878,1477307135977652241),(1879,23623073809),(1881,67103500542403732950991004),(1882,6936818042713390014618),(1883,103366643761306),(1884,8117526774615043907737),(1886,8670987630975558926500),(1887,589330491430671611160809824443),(1888,542282724792044592226364629144),(1890,170432825581590),(1891,1720444884026581047),(1893,8117526774615044030617),(1895,1062978719844016332),(1896,66498890031626628566835352),(1898,1153051812507123899),(1899,1153051812507115707),(1900,51177164312283063574896997969317462022),(1902,279256165802967081),(1904,8191340774156578275486),(1906,9371900862525074161772),(1907,1261055728110739476),(1909,56494056013013123156546847886201110532),(1910,11438098344863561375785),(1912,67103500542409780936302778),(1914,1148548761762652315),(1916,7969853728537095381128),(1920,8781708649257691111597),(1921,131407344877727),(1922,7896039730096213573783),(1923,130307833028780),(1924,129207314866354),(1925,846777347407716521),(1927,77682265618885333271175327),(1928,8633913994994082758714),(1929,70729539901748307760218165),(1930,70730277929181229941620891),(1931,1148548761762848943),(1935,128653061865505),(1936,93700385060214147364929591),(1937,13577641400147280494650),(1940,93699647181460495489728571),(1941,67103500542409232119693461),(1942,8634112164368910958677),(1943,8634112170972020588646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e209dc13b09b5 0x3a7c30a8841012e 0x2d346d68ba514a6 0x29c44a38a09181a) (w 0x2a0419e833f0d52 0x181c1844097895a 0x12e474341959952 0x9b43d986df1d3e)) (q (w 0x21fc3e482350646 0x294c48e808b02de 0x1cd43b789471412 0x412103c33d067e) (w 0x2a0410386d91976 0x1f3c3ed8b85095a 0x1d4439a87d50fa2 0x1c03181230ede))) (q (q (w 0x164c54d830a80c7 0x130c17785e8820b 0x81e19e84f68247 0x672191c33915e1) (w 0x182c308801b02b6 0xefe654859882b7 0x37a25cc23504d1 0x32a472d40df8c86)) (q (w 0x13563cb87650e92 0xc221dfc3e7077d 0x2ee22c7c2d50446 0xf7431045f9856e) (w 0x37e475443dd92b2 0xa9c072884b1ce6 0x73c11882bf1562 0x182e273800700c6)))) (q (q (q (w 0x182c312c5ed17fd 0x37fc2ed465780c6 0x360234bc4ad0cb3 0x1a766ff865909ee) (w 0x1a74417866d1065 0x1b244a3887b0e4e 0xeb41ec832f0846 0xb2c174846f0116)) (q (w 0xa9c451862b0752 0x5144308a7b1562 0x1c641278169028e 0x195c2c0823104ee) (w 0x1a760318007057e 0x2ac416589990d2d 0x28a47398159028e 0x195c118862b0a7e))) (q (q (w 0x1a5e0318007057e 0x126443081691ce5 0x1f1c61e8c6c82d3 0x14fc34fc82f0fda) (w 0x1a740b4862b0d2e 0x18c11882bf1866 0x39ca34bc657000e 0x173c2e88a290a5e)) (q (w 0x14be11882bf0bda 0x195c00380630d2e 0x208430582908caf 0x189429742918cae) (w 0x18e00380630522 0xa4650783fb0d99 0xfee3e3878d0f61 0x2e2405184bb0cc5))))) (q (q (q (q (w 0x3c22297c44b07ea 0x67c1b0460b8472 0x153417f8a71155a 0xc7c1f38cef0a96) (w 0x1896124826c833f 0x18a32bc3f51485 0x3b5c1de460b8c16 0x1a5e223820a8cc7)) (q (w 0x9f459684bb05d1 0x256a34ec2351712 0x8340da46df8146 0x10dc21584748e67) (w 0x7c40b6473787ea 0x1e260f7816c8e7f 0x196632c85b71ca5 0x1e363e48c6b0f3d))) (q (q (w 0x310a3cdc90d18d5 0x16dc74447b380ee 0x37fc32c8729151a 0x202c1c388328f7b) (w 0x195c03147e3905e 0x13c17c82a08caf 0x1cdc1a780a10b92 0x20e61fa84370872)) (q (w 0x97a422c5410fd1 0x1ef415488450596 0x1964393867108e2 0xe1c3ef44718942) (w 0x3a2412f87bd8fce 0xb2c14c85d50a7e 0x50406b81ab02f6 0x5ee23d8ac301ca)))) (q (q (q (w 0x17242e28dfd17e5 0x11c40bd886108ca 0x10ec3388a8d0116 0xb941a787270e52) (w 0x128425d84bf0cb2 0xfd40a581551072 0x167c3f18dff0b02 0x17541da8d1a82f7)) (q (w 0x30940bd86568357 0xa144a685190a5e 0x1c620bdc60b00c6 0xa140bd83b5857e) (w 0x1fa20bdc06307ea 0x35743da44718f7a 0x1f0a297c7c90fd2 0x14bc2db882b1526))) (q (q (w 0x39fc3e046579bfe 0x20e614186568f7b 0xfd441c83b50cad 0x30f418a43b58d3a) (w 0x20bc3f687c71066 0x5ec34e83b5062b 0x182c56a860b00c6 0xc7c03b890882f7)) (q (w 0x201c78f87ad1652 0x3b0423f85b70fae 0xb9c4ae43b58e6e 0x12fc1724657846a) (w 0xed43f1469d8976 0x146432b869d15aa 0x5ec305827b0b66 0xa821dac063046a)))))) (q (q (q (q (q (w 0x16b42d985c904c6 0x10e411a851f0e6e 0x7b4116426387ea 0xd14174821b0542) (w 0x2b640a8815504c6 0x86e1fa8961046a 0x201c3d68c7b0f85 0x98e25085b7045b)) (q (w 0x3c7c27c8b3719f9 0xaac2db8dff1056 0x12e40b7820f0542 0x9c225cc2e7046a) (w 0xec419644f982a2 0x169c1de8dd906ee 0x8413184b90f32 0xef6031869d0976))) (q (q (w 0x38843ed815912a5 0x1f1c4198c3d1aba 0x13e421a83bd105e 0xed410d869d05ce) (w 0x18c1fa823512c2 0x86e0bd860b0b02 0x11f423b804d1389 0xfd421c8be5014e)) (q (w 0x146427b8f2e876b 0x12e627b8f2c877b 0x1e2c3d589650fa9 0x12e41a989210e86) (w 0x248440844b99bfe 0x28241de88bf0972 0x1c9c53886ab0cca 0xef60c88dff0cb2)))) (q (q (q (w 0x230447f863d12c9 0x13dc3ed86f10dee 0x1f8c61e838711d6 0x1d243cb87b11066) (w 0x6441de882f102e 0x13dc3de882a877b 0x1c9c3948a09151a 0xc5425ccdff0cb2)) (q (w 0x29c21d832f077a 0x86c1da84a1097e 0x182c03183f502f6 0xf6424b83ee82f7) (w 0x11ac4ff421b88ea 0x5546aa82a70b4a 0x86c1c48d1b02fa 0x8c21f80a505ca))) (q (q (w 0x258411a844b088e 0x55613d865707ea 0x55210dc4310789 0x9ec32b821b0d3a) (w 0x29c09585d282ab 0x86e2258dd3087e 0x16dc78f8b2909c1 0x37fc79784f711e6)) (q (w 0xed63f18816862b 0x218418a832f0435 0x112c1fa8d3d08fe 0x137a10dc063088e) (w 0x16dc18acf1f1652 0xe1c4fb87b8877b 0x398462e43ef8a82 0x1eb43e18b29063e))))) (q (q (q (q (w 0x56433e4431900e 0x357435487cd09da 0xe1c1f787b90e12 0x37fc03184310a82) (w 0x2b541318dff1e5e 0xed4225858102aa 0x182c031817b088e 0x1cac53c83bc82ab)) (q (w 0x112c10d84a10cb2 0xed40aa8063088e 0x182c031817b088e 0x1f545ba87f682ab) (w 0x205a0bdce650f56 0x9ec557421b9bda 0x3634554806284c7 0x31743db43b582aa))) (q (q (w 0x147c2d943bd8fde 0x1ddc0cf87ee8863 0x67e2af87390eaa 0x67a235cc4f09bd) (w 0x67e7458e3d0b76 0x135462783371271 0x1c244c889271976 0x152c16d868b0db2)) (q (w 0x1d943a48cef0a7e 0x1b940b083e70f2e 0xb6e156880b063e 0xc0c1f08cbb1951) (w 0xab434586d9124e 0x97427a8a9887c3 0x15841f08671155a 0x1fb440587db05b6)))) (q (q (q (w 0x205c3a487650f2e 0x67c3fe8b73105e 0x29e42358360833f 0x1cac556854b0a9a) (w 0xf9c06582fb19de 0x157c3f787dd063e 0xb6e71e8e8b0b76 0x6441fa8ae9033d)) (q (w 0x12840318d8d0162 0x67e0aa8165076a 0x24419b82b11951 0x2a6418283090a96) (w 0x2ab430384eb04be 0x1b6437086a90ce2 0x4fc18f83e709be 0x1e5c3f687b11016))) (q (q (w 0x20bc40b87490eca 0x128416d87fd16e6 0x67c0b28191076a 0xa144a6409182aa) (w 0x176a16dc519033f 0xf8671f85bb1c4e 0x1e943e789930fe1 0x2b8440b446b85c6)) (q (w 0x1e3226ac7fd16e6 0xcbc21d808b1d8a 0x181c235817b1242 0x1cb435586711412) (w 0xb6c26a83e10e4e 0xfd4048844711d6 0x5540b284a100c6 0xb8c6d14091876a))))))) (q (q (q (q (q (q (w 0x2cd4702417b9022 0x303c354817b063e 0x5ee1f087270ce2 0x5ec171c2831299) (w 0x59425080630a3e 0x5ee04883b502aa 0x5ec6f982830861 0x18c225809102aa)) (q (w 0x1edc54987dc82f7 0x10ec1b680d48863 0x2c7c184808b0266 0x1f043f387f70452) (w 0x16ec218446b9cca 0xfd423584f98abe 0x1cb430387270ce2 0x39b414185b307c2))) (q (q (w 0xed40aa81650942 0x5ec031844b0122 0x37cc5748cea82f7 0x55403183f502f6) (w 0x1eaa0bdc091076a 0x11ae73287c11a4e 0xdf41bd83ab07d5 0x181c27c846a86f7)) (q (w 0x59425083e10e5a 0x2441da817b02aa 0x1f1c4f287b08757 0x1ff45b9882f0fda) (w 0xed4048817b0756 0x1dc05e409182aa 0xfd46e9847c82ab 0x1ee454987de82f7)))) (q (q (q (w 0xa9a1d5c8050a62 0x189459643b59d6a 0x2aba235c0a304fa 0x36ec6f944f9888e) (w 0x22441e8817a8a63 0x17a409182eb110e 0x12f42f688510cc6 0x18c04884bd02ca)) (q (w 0x59642b87b080c7 0x16dc4098f130fad 0x1f6c50187b082f7 0x160640b88210fda) (w 0x20843f681650fb5 0x724740847682cb 0x3940a38e728ba7 0xafc1188a650542))) (q (q (w 0x189613d86568c17 0x195e28c82850f09 0x19f628583d50a19 0x1a7624b8d1b1581) (w 0x1b961e883cd0a11 0x14223a1c34d1125 0x201a3c2c50d0f02 0x2524763478d9532)) (q (w 0x218470b8a428f73 0x1d0e3a180628f7b 0x17523e0c27b15c5 0x168c69f88830aa2) (w 0x175468b84788fc7 0x16846c5854f071a 0xdac0da47e38fc6 0x39243f6436b8b66))))) (q (q (q (q (w 0x1ee625687b88fcf 0xb84654868b0615 0x1f6c25784ab09a2 0x1d243b287970b02) (w 0x2d7a170c48d0f72 0x20843e887a705b2 0x1f82170c7e705c2 0x160640688170f72)) (q (w 0x2cf43d342e185c2 0x1f9c50987b90fa2 0xaac1ca858105c2 0x38ec0ac86570076) (w 0x83473880e50542 0x12c2e981c90c8a 0xcbc28585550b0e 0x290c2d0889302fe))) (q (q (w 0xd4c28a81910fc6 0x1ef403187c10e86 0x37b2170c06309ca 0x160667383710b6e) (w 0x205a32bc5591bd9 0x16041b886570ab2 0x172c0a68e0086e3 0x2ac439f45818a22)) (q (w 0x72432284730356 0xcac2c085870ba6 0xfb452185a1069a 0x174e03187e305c2) (w 0x142c0c4814d1c6d 0xb04558816c8313 0x161c0e486450542 0x144c52185a10312)))) (q (q (q (w 0xb8403187e30ba6 0x174e2968a9885c3 0x19162d280d106e1 0x18c27287bd05c1) (w 0x195e2ba8a3c85c3 0x1f6c4198d5d0f8d 0xaac15f817b0e7f 0x19f42848ac10aaa)) (q (w 0x18c17088930cae 0x9a41e8840e8e87 0x103e0c589df1456 0x1694068817b0435) (w 0x2241ec83ad0b9a 0x346c16183890282 0x942888ac10556 0x103c05787431126))) (q (q (w 0x13403186570472 0xa7437947b985c2 0x19142e847e38582 0x39456181410fc6) (w 0x1ee428183d108f2 0x2bc3a18893004a 0x18c32b8239081e 0x140e30582e1009a)) (q (w 0x202c3ed89cd0f8d 0x2b04155817b102e 0xdc2322c67d02fe 0x17442d285a701ae) (w 0x145428280250fc6 0x28a40a08ac30c8a 0x6ac23c860b009a 0xcac2818d4d079a)))))) (q (q (q (q (q (w 0x18c17086570472 0x8a434c41ab8f7a 0x140e72987c306e3 0x18ac39f852f0b6e) (w 0xaac1ba832d0762 0x8e42078ac11126 0x155433e816f068e 0x144c20283cb0aea)) (q (w 0x18c027804d0356 0x1a7433e432d85c2 0x18c17081ab0a26 0x6ae03184e5065a) (w 0x6ac170c3f51189 0x139403141ab80c6 0x2ac0a18130865b 0xa9c072884a8157))) (q (q (w 0x334423381cf0baa 0x140c3f4440f8472 0xdc43e345038b6e 0xa9c15585030fda) (w 0xb2c0b7817f029a 0x8e4440840f05d2 0x161a1b8c0630356 0x39c1b845038432)) (q (w 0x103c281850b0492 0x6ac03182391102 0x3440bd816486e3 0x125c23c88850b4a) (w 0xb0c15f8d1b0112 0x5341538ad50556 0x1444073812b0242 0x144c012834d0b96)))) (q (q (q (w 0x103c28183710a2a 0x8e41748881152a 0x13940d582cb00c6 0x2244285416580c6) (w 0x1f1a0bdc7850492 0x70c15343719642 0x125c4308d1b0a07 0xf344ef45058472)) (q (w 0x141423c460b87a2 0x16dc33f880688f3 0x38ba282cee515aa 0x19162ac878d176e) (w 0x2b5432288cd1015 0x14142aa83d9065e 0x22c06b83ad00d6 0x9b465c855302da))) (q (q (w 0x16942d3853f03e2 0x5040ab85d10baa 0x39414f829908d2 0x144c012860b08f2) (w 0xbe40c5867d0a2a 0x2a540b2804f009a 0x18c11c85a3081e 0x205a0b2c32d0356)) (q (w 0x21d43d8405d80ba 0x34020d5c8210fda 0x1342d0846f0316 0x18c4d88dab009e) (w 0xd34397429982ca 0xaa40bd82190a26 0x160214fc2e50392 0x2adc2c38189182e))))) (q (q (q (q (w 0x11bc14f804b025e 0xa6411c8881152a 0x820b2c16500c6 0x1e6421d85b30186) (w 0x30e2ce8349088e 0x59603184e502c9 0x18c0b2857d10a1 0xbb45b5429985ca)) (q (w 0x40e0818140853f 0x594031829f0531 0x363c2bf81888533 0x626272823905ca) (w 0x1b3a196c28106d5 0x17b468f436b8506 0x13040c48062881f 0x2942234c1650532))) (q (q (w 0x14162a0898917da 0x1606172834d1c8d 0x12f426084690a26 0xa660b280630532) (w 0x59414c85ed0245 0x9ec3c88a2e8533 0x15dc6674469830a 0x82e226820a8aef)) (q (w 0x17445fc8cb3082d 0x161e1f984931c12 0x161c2288bf915ed 0xbd42f1893e8b4b) (w 0x195e3778c5c8c8b 0x30920fac28103e9 0x2d1c29c467f88a2 0x147c2d746999762)))) (q (q (q (w 0x198c50a469d850e 0x1bbe29484de8cc7 0x16ca397c44d11d5 0x11441418837023a) (w 0x3394040828319ee 0x1e5239fc45107e6 0x9266e582f50492 0xbd617287810e65)) (q (w 0xfcc6b584911da1 0x1d0e64582708e67 0x16923c6c35106f5 0x6146aa45a58bda) (w 0x2ae07380aa8f23 0x1e561668ddb1a4d 0x291a3dcc13d0609 0x130c2c047bd87e6))) (q (q (w 0x39ac0e847e38982 0x13b40af87d88fcf 0x274440448378d52 0x20e611488370e12) (w 0x2312429c4e50dc9 0x214c23a486f87e6 0x60c1a6850e90a7 0xe41c948838afe)) (q (w 0x17aa1c9cf15009a 0x35743ec48879de2 0x3b82448c8310f8a 0x11d45d884770726) (w 0x2ec4733839387e6 0x1f8c43783f308ea 0x1e123f1c4930b4a 0x21ac2d2834d0536)))))))) (q (q (q (q (q (q (q (w 0x130426187e309c6 0x35f42498ef08537 0xfcc14d88ab9c06 0x221a14dc7e310de) (w 0x398c6d747e3897a 0x2ec443787e30a02 0x12f41f9847508ee 0x214a3f1c4930536)) (q (w 0xfcc43c82e50926 0x622429c4bd053e 0x15f4249847701ce 0x1f8c25e83f310a6) (w 0x8cc1c941898536 0x12f40c484e5152a 0xb920c4c4930536 0x12f414f8ebf10f2))) (q (q (w 0x22aa1c9c57309c6 0xa6c25e839307e6 0x2b441641898312 0x2b6404881f1062) (w 0x12f414dc8310a82 0x3c1a1c9c1890b4a 0x28a45ee41f383e6 0x7246c782a08fc7)) (q (w 0x32a2429c23905ca 0x223c2ea4887826e 0x2ec4770429d853a 0x12bc05885fc911f) (w 0x310426f8c45172a 0xc4c1118c4f1cce 0x1c241ac8c5b18ba 0x1bdc50488ad14f2)))) (q (q (q (w 0x2b9c2a285431272 0xfcc40f80ad0672 0xf9c24987930ec6 0x202441688310aae) (w 0x38a45ca8c40815b 0xa7463782eb1562 0x124c23a847701ca 0x49444785fd87e6)) (q (w 0x1cdc21f844517ca 0x11dc23a842b015a 0x6242d283f30926 0xaec3e240ad8726) (w 0xaee3f58eed1396 0xe4e03f884b1c3d 0xe4a21fc27504d5 0x2bdc70d8459071a))) (q (q (w 0xc4c24983f31882 0xce41f3894f06b2 0x20b440f8cc70af6 0x1284056880910d6) (w 0xe4e2d284bd0312 0x11161f98e031dc1 0x1cde24985511af5 0x2b41c9888f9a82)) (q (w 0x231649e87f29157 0xfcc23b8b95187d 0xd3c092842c9193 0xe3c30148cd88ee) (w 0x269a470c57911bb 0x23143f748f39286 0x22ac1c98444918b 0xfcc77a8476888b))))) (q (q (q (q (w 0xaac12248ab8726 0x31042ea835900d6 0x1bc437b88ff115a 0x155429389a1127a) (w 0x399c19c87d91156 0x11d44668e03103e 0xf9c1c980ad07e6 0x20b4222804d1012)) (q (w 0x2b624981890b4a 0x30fa0c4cd1b10a5 0xc941f984111946 0x841bc4245806e) (w 0x26f42ea43798a3a 0x60c272850a8727 0x2ff468241838a2e 0xeec55c44459d46))) (q (q (w 0x3c1c65985d49157 0x350c227847b037e 0x2b41f98af71882 0x3452485c86b05da) (w 0x242e249890b0b4a 0x190426184c10311 0x2b419285a51062 0x18d2485c90b0313)) (q (w 0x4fc3f58c8d140e 0x1284558820f04e2 0x21ac17684bd103e 0x1c743d782310b4a) (w 0x1ac25e80ad1d0a 0x20c432085a5187e 0x624249890b0b4a 0xbbc0738bf28313)))) (q (q (q (w 0x215419e8cc8841f 0x13ac2ab86e30d76 0x34dc3f582cb105a 0xf3463782a1103e) (w 0x346c11c83b714de 0xc4c5728e29053a 0x350c23a824501ca 0x2b41f9849308ee)) (q (w 0x20c42a087930e8e 0x3162122c1890b4a 0xb2c67c41c98392 0x1fac77382a10c6a) (w 0x3c1c0f4881f00d6 0x2f0462085fd08ea 0xfcc24982bf0c56 0x2b474287af0462))) (q (q (w 0xa7612281890b4a 0x207c7738ca10c6d 0x111453787eb00d6 0xe9457287af0bfa) (w 0x8c424984751d72 0x1694418854107e6 0xa7405683250626 0x23220c4c2450312)) (q (w 0x245a122c3f31d96 0x62468a429d879a 0x115c3d741898b4a 0x1fec3f5881f074b) (w 0x113c3de806b154e 0x16941f98af71882 0x111625e8189015a 0x2ba422282450159)))))) (q (q (q (q (q (w 0x257a122c18907e6 0x912222c04d071e 0x38c42e642458926 0x130c26084ff1096) (w 0x17f624980ad0312 0x14fc38ecca111dd 0x1fec3f58e25059a 0x15ec172486b8626)) (q (w 0x17f4553886b11df 0x130c26083f30f7a 0x169425e8189048a 0x5ec5d485ca8bfb) (w 0x138c2b988491b7a 0x6241f984931afa 0x3a22e5c0ad064a 0x1c72074c03b0e6e))) (q (q (w 0x149c2208aa7052a 0x3fc39985d50a7e 0x1694074803509fe 0x2b419283130312) (w 0x124c23a8477048a 0x3972074c3f30bfa 0x113c21c878d003e 0x381a14ac06707e6)) (q (w 0xa240d78cad1caa 0x7bc2d1814f052a 0x2a9c2ea82ab03da 0x19c01d884b09ce) (w 0x3a407380e3024a 0x6241f9849308ee 0x17f42e583250626 0x2b62d280ad048a)))) (q (q (q (w 0x2b41f988e10889 0x1e82056c1890bfa 0xfcc57440e39352 0x2b6056818901d3) (w 0x9c20a7c3170edd 0x61e1788187046e 0x17aa0c4c01f0361 0xa7423e41af85de)) (q (w 0x9160c28d128363 0xa262d0846f1119 0x6fe4308465037d 0xa5629288ab09d5) (w 0xa762e887e30b99 0xc5e51c8e4d1311 0x11164048831102a 0xbb411c82891101))) (q (q (w 0x107c197850e8513 0x11be155823e88cb 0x1fc2144c2891a29 0x6ec14a41a98352) (w 0xb430c86b50cb6 0x23e437d85490a8e 0x20b42ab87930e8e 0x24c43f5402d8a82)) (q (w 0x216c045816f10fe 0x1d1c36286f10842 0x2a0419e833f0f26 0x2a0401681bb8aae) (w 0x207c66181f708ba 0x2b440a84a1097a 0xbb4147882d0aae 0xa2441887d9000e))))) (q (q (q (q (w 0x137a14ac0ad097a 0xf9c19a89d1110e 0x29e4383841f09ff 0x23e4245848d1286) (w 0x262422286e30dd6 0x1e4c3b1874706a6 0x20c42a08815103e 0x3246ec8376888b)) (q (w 0x17540728087019a 0x23940df89d9049e 0x8c426080ad057e 0x13b4189815905da) (w 0x2a0c404854109d6 0x1c17681bb11f2 0x20c42ab8a81065e 0x20b405684bd103e))) (q (q (w 0x32614482950942 0x352a066c5151105 0x6a20dfc277045e 0x2b406481a98532) (w 0x1edc1f385048513 0xa5606689770b7e 0x1f7414881730f41 0x2a63f984a10152)) (q (w 0x19540cb816f08c9 0x8a437186ed1286 0x2a44d987b709da 0x12843f987cb0a82) (w 0xa542df85130afe 0x26419a88428153 0x97c198841f1336 0x1c4433889470c0e)))) (q (q (q (w 0x2fb44e842918e12 0x144c2f689e08663 0xdde06480ad00c6 0x123427681dd0571) (w 0x181c36c830b1732 0x251c09f8a2511f2 0x150411486c50d9a 0x1edc3ee87150f42)) (q (w 0x16fc39c87770fe6 0x128414a836b06ee 0xa2405481bf0476 0x12f426084c30532) (w 0x2a606480ad00c6 0x57c69c82cb081d 0x21820eec229055a 0x17b42e685cf058a))) (q (q (w 0xb3414889d10a7e 0x7743eb81bf0fd2 0x201c06687c30452 0x18c0fb84c10942) (w 0x1fe43c787610e8a 0x12f440e80ad0532 0x273c0b987ac819b 0x1d143eb81dd0f86)) (q (w 0x20743fc878f0ec2 0x6fc1b5826483bb 0x20743fc80cd03ba 0x18c25e84a10152) (w 0xa2405680c90532 0x1edc6e38c228153 0x3367098a728193 0xb3419789371935))))))) (q (q (q (q (q (q (w 0x215440f87eb083e 0x2ee453a41bf9286 0x266c3ec82af1d3a 0x1d1c1148bad0d96) (w 0x20220eec2cd0ec6 0x138c2bb85171532 0x1f640e08bfe84cb 0x15ec0fb8bad03ba)) (q (w 0x70666387fb059a 0x1f14716832f04c9 0x1a1c3528cbb0382 0x1fac0df86d50e0a) (w 0x331c3fd84e30942 0x6fe0568815097a 0x130c26085170b01 0x15ec271850b097a))) (q (q (w 0x22520e0c0a9031a 0x1f1406687d90cd2 0xbc456d832f0382 0x15ec25081bf031a) (w 0x2a466387fb09c6 0x2b400384bd103e 0x3360548cc7097a 0x8540bd8c171935)) (q (w 0x138c26184c1097a 0x15da0c6c0ad00c6 0x30620dfc4e30a2a 0x2b4031818d0bda) (w 0x130c17280a9019a 0x8a475340a98982 0x6360568814819b 0x354068824b02ad)))) (q (q (q (w 0xc243ec81330466 0x60411488950f5e 0x181c3fd87eb0f8a 0x60c1b4836d11fe) (w 0x107c1a686c50d9a 0x1394288817b065e 0xa7c025804f015e 0x84410a82cb0afe)) (q (w 0x2a420d8b6b05e2 0x77615785f68383 0x32a42fb82af0605 0x996078824b9d4a) (w 0x55c4e581591d4d 0x1a2c119864f0ce2 0x2c1444a82650fb2 0x1d8c3a388c111fe))) (q (q (w 0x2f4412542658452 0x1c1c18480f309a6 0x1f1411482650d12 0x13942c083530306) (w 0x1d1c10882cb0096 0x15fc10a82f10fd6 0x183c420804f0836 0x7dc3b187930c42)) (q (w 0x7043fd84ab095e 0x2a45b5829f031a 0x7065cf83be8307 0xb64608ba50059) (w 0x72611882bf0391 0xa3c540802d0375 0x1bfa016c82d0aae 0x32a40ff8ba5119e))))) (q (q (q (q (w 0x2d3c2c88593044e 0x12ac420855b0e0e 0xa3c2a0802d095e 0x155c3c987630e8e) (w 0x7243ec802d905a 0x117466382ed1062 0x6360c6818303ee 0x8bc1348f0504e1)) (q (w 0x60c0c680068377 0x2d620c1c0ad0836 0xfbc3e1418d895e 0x3140638a3b05ea) (w 0x337c05384710a36 0x13dc197842d086e 0x331c1fa829f0096 0x2a7c2aa804f0152))) (q (q (w 0x26243f741f785da 0x1fc454c87ee83ff 0x9962958bae8423 0x61e02787e7030d) (w 0x2054546887b03ed 0x60c416881f015a 0x8fa0fbc0a9053e 0xaac37c808b0c2e)) (q (w 0x214c33686bb0872 0x245c197844901b2 0x20244b28cdf0f5e 0x12c2a083871aba) (w 0x13c3c987630e8e 0x331c418855707ea 0xa7c0568815105a 0x1af431d866716a6)))) (q (q (q (w 0x1f640c1881f03ee 0x2b440a80a90392 0x13ac76c84ec83ef 0x150447c88ff1892) (w 0x28c3d78c6b0c6e 0x11b413882ab0116 0x1e0410981f7046a 0x72441885eb0fb2)) (q (w 0x12c0278cc705da 0x2b440a87930ec6 0x7260548183103e 0x241c54c41f79a2a) (w 0xd2429f8809063e 0x138c64d8db7065e 0x15ec54f8215102a 0x1c5c41c4289815a))) (q (q (w 0x38943e2853f0b8e 0x31406080c70492 0x14cc1a7845b085a 0x2a7c2f2804b009e) (w 0xa2403380ad0af6 0x60c40f81c903ee 0x2ba43ec40c18152 0x205422487af16ea)) (q (w 0xb340fb83f5015a 0x60c40f87fb0fd6 0x3bb2063c0c10392 0x92641687eb1386) (w 0x7c3d7813f1375 0xdfc00a82490f8a 0x22c0e883a312de 0x2b419780c70872)))))) (q (q (q (q (q (w 0x7dc144806707ea 0x7243fd87eb059a 0x3040548183103e 0xfd402580c119be) (w 0x19e0c1881f0152 0x19c78b857b030d 0x2a40c1881f07ea 0x15fc42840678392)) (q (w 0x2a4056806700c6 0x30618f880880cf 0x245a063c57d05c9 0x19c063818381ce) (w 0x61e05485eb0afa 0x205441889291011 0x17ac2aa80ad0393 0x145c44841d18152))) (q (q (w 0x7dc0c4889083ef 0x51c0a682c30156 0x239415482a30456 0x19c06380e7041e) (w 0x168405485eb0aaa 0x19f2055c1d1030e 0x61e17284e502fe 0x123424584d10329)) (q (w 0x26244d684af0dda 0x20c440480c1088a 0x1d1c3b18793103e 0xbbc40a82e5076e) (w 0x2b403380ab0596 0x74662783608313 0x61e0338517030d 0x11cc1c48d1b054d)))) (q (q (q (w 0xad415b8be683ef 0x20dc60f868b0e12 0x1fac3b187470fb2 0x2d5a107c7c50452) (w 0x74c538860701e2 0x160c19087090e22 0xf6c1f485f30b36 0xa9c4ec83d900d6)) (q (w 0x168c0a6814503ee 0xd1c1db828f0a22 0x139415f82310476 0x15742a08229041e) (w 0x1d8c17288310f8a 0x19c16588150e8e 0xbbc0c48187015a 0xc0a0fbc0a90156))) (q (q (w 0x83e5ab82b9043e 0xbbc0c481871121 0x83a124c1f70156 0x151c27680f103ae) (w 0x1c443548a710c0e 0xedc2a089f70e12 0x1e4c17288310f8a 0xb2c14787470ec6)) (q (w 0x2054124823b05de 0x6240c380ad00ce 0x31c0fb80ab05de 0x2ae05582ef00ce) (w 0x150410486fd0a49 0x205441887d90f5e 0x7241a987470f26 0x27c14681910702))))) (q (q (q (q (w 0x53451584790092 0x39c47282a90372 0x8d42aa857d05ca 0x19c0558c6f05d6) (w 0x1fe2055c0a9015a 0x108c3ad40c783fe 0x10fa0c3c013001e 0xffa0c4c22f013e)) (q (w 0x2ac68a41c980ea 0x16140d782e48157 0x16441cc8ca883af 0x7de5eb88d90b26) (w 0x21040fb8543162d 0x2f5c46c818d05aa 0xc241138b56841f 0x15142c942499732))) (q (q (w 0xb5412e4289844e 0x37c034429182ee 0x151c04c80710bf6 0x1e4c3a38631181a) (w 0xa3c22e818d11f2 0x20544608ba5000e 0x2102034c81f015a 0x15ac4ce876d0346)) (q (w 0x21ec33b82890cda 0x1a436486cd151a 0x20543c987630e8e 0x20b42ab881f015a) (w 0x7da034c8c1076e 0x123409f811b0e12 0x1ac13f83ff0f5e 0x1f140ac89d9049e)))) (q (q (q (w 0x1d1c2a08c6d09da 0x8c42ab87930ec6 0x1c2414440df857e 0x81c0bb8b791412) (w 0x155c664825d0002 0x2b406f88148003 0x20b40c680df8fb2 0xb5c65d82488237)) (q (w 0x37c2b584af026e 0x2b440a87630e8e 0x21ec30386d9051e 0x46c36486cd128e) (w 0x207c47c88c100d2 0xedc0568007105a 0x155c107800080d3 0x61db8ba5031a))) (q (q (w 0x21042c885430bed 0x155c144856b1772 0x1b043358b5301bf 0x1e4c3b187470002) (w 0x2a403381d7076e 0x20b40568815031a 0x59c6ca40019062 0xafc11880df01de)) (q (w 0x37043e280010fb2 0x1b143788707031a 0x1d8c3a380690cde 0x20b43f588310f26) (w 0x1c0eb83b7103e 0x2a403380ab015a 0x2ac40a681ba8003 0x37e0798a0a80d3))))))))) (q (q (q (q (q (q (q (q (w 0x12208dc58518dd 0x1ebc42d827902de 0x199c38489651412 0x1f142c986bd0c76) (w 0x15046ae822303f2 0x1d1c14d802d06a6 0x20b4418881f0f26 0x155440a845d05d6)) (q (w 0x3c0c17580690fb2 0x2ac00380a918de 0xb92000c0ad0002 0x2a403381af11ba) (w 0x15e46c78e38805b 0x4033802d805a 0x2ae6e38c2080d3 0x5de6d086b308f9))) (q (q (w 0x35f20d1c1750335 0x19c17241af9ada 0x51c1b78d9c8377 0x134780853d10c2) (w 0x9520fbc38f0af2 0x17246d981f9828e 0x994424847d0a72 0x8dc02681f70b3a)) (q (w 0xe3c2f58dcb0bca 0x158c1b141f78af2 0x23fc06e83fc840f 0x348428840dd9182) (w 0x2eb40b787c50a16 0x83e33786891306 0x17c40bf89510c51 0x1f140b081bd0c22)))) (q (q (q (w 0x1d8c3a38b05112a 0x90446084e30f26 0xc4415688ff047e 0x207c1568a01041e) (w 0xe920dec7eb09c6 0x212c087806b00fa 0x2ba45fe86b31d3a 0x43c0de87d8821f)) (q (w 0x20540bb8381071a 0x15cc3fd881f015a 0xb9409381210596 0x138c0d787eb1afa) (w 0x2a4056800700ce 0x197a087c00100d2 0x367435382ad01b2 0x7dc2e28a990fb2))) (q (q (w 0xb2c3fd80ad102a 0x20241c7853d0372 0x534288832f068e 0x43c1c78add0a7a) (w 0x35f42b984e30bca 0x2b40008069000e 0x363c55940018152 0x1fe449487ee800f)) (q (w 0x49c0d8842c80d3 0x30e2087c3f50256 0x60c17241778142 0x20220c1c3f50696) (w 0x20b40eb8387068a 0x20c405688150306 0x1bec2924183805a 0xa9463581b90c6e))))) (q (q (q (q (w 0x1ebc1c085c90fb2 0x155423e847711ca 0x21e407381230142 0x2b440a83f505de) (w 0x337c40441238116 0x48c170882d070e 0xfd42a08183085a 0xb441880ad102a)) (q (w 0x60e32b8a3a8247 0x403380a90245 0xb946b0811a8247 0xa5c50e87d88237) (w 0x22c05187af12da 0x11f4216847f10c2 0x46c1e883d508ea 0x2b440a83f5005a))) (q (q (w 0x2a409182eb18de 0x1904016c00100ce 0x174c404411b9062 0x11fc19783490182) (w 0x35f40958a97085a 0xb94056881507ea 0x1a2c03583e28183 0x2a7c78785e48247)) (q (w 0x36920d8c2e507ea 0x20240bb87af1906 0x13dc37b88ad1532 0x20541fa81b10aaa) (w 0x30441682e5015a 0x1fac3fd82cd065e 0x320c33c87d88183 0x30421680a10f5e)))) (q (q (q (w 0x1fec05688150fd6 0x11fc31c40c185ca 0x205440488cd07ce 0x294216832f015a) (w 0x227c27d41b187ea 0x1f640b782ad00ee 0x1ebc11b8c8318fe 0x20541fa81b102ee)) (q (w 0xcbc41687fb015a 0x2a7c2aa80a5085a 0xb9406081af05e6 0xb400080670152) (w 0x394454c40c18236 0x14e415688090372 0x17143ec832f068a 0x7dc1658cb101b2))) (q (q (w 0xe3c46b88df1092 0x46c0608c730af2 0x205400083f50152 0x601687fb015a) (w 0x1f8455d8c651e51 0x3c8a016c80d0fe2 0x1f2c3648901151a 0x150404a88690846)) (q (w 0x1fcc3fc87dd0f42 0x27dc54d8d268183 0x16fc4f5881c81b3 0x3643da411b9c96) (w 0x1e7c5ba87c91202 0x7cc6d040d9908a 0x11fc0bbc5cd0ba2 0x155406080d90236)))))) (q (q (q (q (q (w 0x2d8c01683670596 0x14042d68913069a 0x15cc44b810f05e6 0x17b42f4806310a2) (w 0x414c832f0152 0x244c0dd402d815a 0x403180a90bda 0x19c32240c1815a)) (q (w 0x21442b989130532 0x30417980ad00c6 0x2a400085ed0bd2 0x17c443287cc80cf) (w 0x3c43088319063e 0x2c141fe814f030e 0x194432e868b11b2 0x19cc33a86711182))) (q (q (w 0x5bc29789830cde 0xa1c06885ab0a1a 0x12640e98089019e 0x4ac165829d10c2) (w 0x1a4012859d0242 0xb444981a90532 0x304179855500ce 0x21442b985ed0bd2)) (q (w 0x2b400080630152 0x2184162816880d3 0xfac1ba80688113 0x11fc24b80891bbe) (w 0x19c2d0889302ee 0x15cc2f689130bd2 0x403180a910a2 0x43c060802d015a)))) (q (q (q (w 0x21442f485730182 0x403180a90bda 0x37947394001815a 0x19e28a89e0805b) (w 0x1792034c665047d 0xbac2f440898afe 0x35f417881ae8153 0x3060c68820815b)) (q (w 0x33e2ee85df0261 0xc9a068c0010fe9 0x6ac3d886710d16 0x12ac19d841e81b3) (w 0x191c32485f50086 0x21bc0b2404382f2 0x2f7c63a40f19052 0x3c603580f1016e))) (q (q (w 0xec412785a90821 0x212c0f48553028e 0x124c1f985870baa 0x239415f816501ca) (w 0xb2c5b982311562 0x11340788680821f 0x11d420884170942 0x106c1d483b10a9e)) (q (w 0x124c2ea83f30f62 0xea078c165057e 0x94466e808303e2 0x1aac05b411b8462) (w 0x2ef4693806b0d16 0x46c14085a90f8e 0x124c70485d501e2 0x1ec409f82bf02ca))))) (q (q (q (q (w 0xe741ab8dd481e3 0xa04125801d04ae 0x1f1c15580f70c1e 0x349c18286211082) (w 0x1a2c05d84230b1e 0x23e431e865d14f2 0x19c403584ab095e 0x115c0c0866f0cea)) (q (w 0x43c07887fd1396 0x2543cb87650e92 0x3c63f687b1027e 0x106c15682cd01b1) (w 0x3663f687fd0fb6 0x3de3d8879b0359 0x2ef46208b490ba9 0xab407b88170926))) (q (q (w 0x3962087c7db0ffa 0x31042268bb11736 0xfcc249810f177a 0x1ff415680f7102e) (w 0x1ec409f8d670fb6 0x3de3ed87fd055a 0x8a413781850f8d 0x4fc5af830b0596)) (q (w 0x6b447f868909aa 0xab43d88063102e 0x3dc04587db0ffa 0x163c4d28e7c81ef) (w 0x19ac30386d716a6 0x2cf436088c10952 0x4fc2408bf71be2 0x1ec440b87650e92)))) (q (q (q (w 0x59426a410f8fb6 0xa1408788288263 0x5a6140827b0fda 0x5a414082850261) (w 0x312c031413184f6 0x167471941698262 0x112c17184370a3e 0x155419787b10942)) (q (w 0x317454c8b511472 0x208454689590dae 0x34ac35e88c1106a 0x202c24083e707fa) (w 0x188c74e41778f8e 0x138c5468c5d0aaa 0x1af41fe881682f3 0x11fc1958e96831b))) (q (q (w 0x2b741f68179031a 0x1f1c657880b0122 0x5e40bb882882f3 0x13820bbc817195e) (w 0x256436b8361189e 0x2c8a0bcc6bd1182 0x28ea0d4c82115fe 0x35a0d5c1751112)) (q (w 0x20c1418451020e 0x87c1678bcc81af 0x6b61d9849e820f 0x6be26480010999) (w 0x6ba0d8c401102d 0x2e4c20041b9825a 0xc7c47c88c116d2 0x14540628d548377))))))) (q (q (q (q (q (q (w 0x31662581851a8a 0x138c0dec51508d1 0x7c61fb85a283af 0x17245fe83250831) (w 0x16ba0f9cc0b0102 0xbc69641f78a2a 0x21d44d78ee6805f 0x87e1b68024841f)) (q (w 0x205a09dc4850275 0x1ec2111c66512f2 0xab44c9837102e6 0x1ac5de8b06847f) (w 0x8fc34586650482 0x8dc3fe8b73055a 0x11342d182330fb6 0x1a944a18c888483))) (q (q (w 0x92e0518da68493 0x62132c947134d 0x175430682ab12f2 0x14fc1fe847f168a) (w 0x199453887970e92 0x1aa40af816109d6 0x2ab41f383611136 0xd4c65786a9102e)) (q (w 0xa262a58ce884df 0x2a2214ac3f10e19 0x29c026812d069e 0xa6e4598898852f) (w 0x19fc28a827b052e 0xfc41058b390b62 0xfc414d429f8886 0x124c5ce429b8886)))) (q (q (q (w 0xdc19442a5977a 0x126c19442c5810a 0x110c28c82c50826 0x18ac17b42d787e2) (w 0x126c1d8804f03f6 0x26e2170cba9069e 0x18ac26581fb009e 0xea0fdc3b1023a)) (q (w 0x20c0fd8bfd1c1e 0xb8421b822f0dea 0x169c28a829b014a 0xfc414f85ed0a32) (w 0x172470741fb8886 0xb5c11781fb13ae 0x169c28c829b052e 0x348a0fdc515053e))) (q (q (w 0xa7c2d383f10046 0x275c2218519052a 0x140a0fdc1fb19ae 0x16e441242d78472) (w 0x30f442642e18b6e 0x202c417883307ce 0x2bdc2e28e2305c2 0xcbc2158ba919ae)) (q (w 0xc2e01c85ed0886 0xc4c1aa847f19ad 0x282453c84eb09ee 0x1644384870f0d52) (w 0xf9c4198c3d0a82 0x132c1e78e228623 0x2bda19dc0351096 0xd4425833b023a))))) (q (q (q (q (w 0x202c188882e8677 0x2114729825e8623 0x3b143ef43478a82 0xd3c1a389d2869f) (w 0x1c9c3948671151a 0xcec1888dff0cb2 0x10dc04580a10942 0x110c1f8830b0876)) (q (w 0x291c1c9430b8bda 0x30f42a08cec8623 0x202c417883307ce 0xec408e831105c2) (w 0x1bd4189807f0076 0xfc418589d719ae 0x28c14d430b8bda 0x7ec698830b0623))) (q (q (w 0x7ee14f85190a2a 0x8fa14bc2970535 0x1ff45b989c911e2 0x3632185c7db0fda) (w 0x17242e28e2305ae 0x110c1f880850826 0x2ecc01d8be50bda 0xa5c1928ccb1512)) (q (w 0x168c2738a28810b 0x8ac0a4849d0baa 0x1bd465980a70096 0xd940428035093a) (w 0xa7c1f88ccb1512 0x22fc2d9827b052e 0x2160fd819f0886 0x2142498ccb174d)))) (q (q (q (w 0x16cc13d88bf033e 0xbe2042c44303f6 0x8e468d8e9b076a 0x16ec49087f68293) (w 0x8ae1f087271412 0x2dcc1568b5d047d 0x52411587db0ffa 0x12fc0358b951696)) (q (w 0x110c1f88bbd054a 0x128414b83250bda 0xfc427382408293 0xa5c452832f0456) (w 0xa8a115c8990942 0x8ac11fcd1b0472 0x132c09489fd064a 0x17b444c832f0292))) (q (q (w 0x8ae14b88a5068a 0x4a4115823f1b19 0xd140a484cb13fa 0x2144528899065e) (w 0xa5c14f85ed064a 0x110c45f85b304f6 0x2642042c1fb033e 0x1c320a4c2ad16ba)) (q (w 0x22fc0cf83f1010a 0x1bd2042c44303f6 0x22c445f8cd7058a 0x110c2d9827b010a) (w 0x1c32115c1fb033e 0x126c22183f10652 0x9ec04288b10456 0x7ec2d9819f117e)))))) (q (q (q (q (q (w 0x129c3f240858886 0x17e02f80bc83f7 0x1f92115cb6104b9 0x1c4c40c424185b2) (w 0x2dcc5b08e268547 0xa840938c4c858b 0x16ec3fa433b854e 0xd3e52a8816868f)) (q (w 0xd0c046830d0005 0x2ab405d835f16a2 0xe00b813f0d56 0x2c72046c63f0175) (w 0x3442186c59d02fe 0xd0e57589b90316 0x283a0eec2b103b9 0x316a158c6d9128e))) (q (q (w 0x2a34511835f09ea 0x1b6436d864f155a 0xf9c00b813f09c2 0x92419143558452) (w 0xd8e2dc87ec8647 0xd963c380010f2d 0x208457f86ef1911 0x6043fe43679052)) (q (w 0x6063f688210f62 0xf9c18f8b2709c1 0x8bc272846886d3 0x484081436d8a2a) (w 0xa0c11789f9165a 0x35c0408c288207 0x2622090c4430506 0xdbe18f83e711f6)))) (q (q (q (w 0x6b21bbc5b91015 0x129c50f43819452 0x27bc0b288030902 0x202c3e683f90f46) (w 0x10d409687848713 0xe661658d268727 0xdf21cec5ed0711 0x21d21bec37b0796)) (q (w 0xebc37a43a58596 0xce45f489208767 0x137c38184e0876b 0xc240ec858f07ce) (w 0xf2e5c682d9060a 0xf5601a81c719e1 0x5d4114815f0c11 0xf862518a2487b3))) (q (q (w 0xf8e36c8a7117ed 0x15341f4c54b02f1 0xfbe4ba83eb87fa 0x33ea207c15f032d) (w 0x120459e442b8672 0x69410f843c885b 0x112c08180470146 0x120452741a585c6)) (q (w 0xf261e4837a843f 0x110c1a4851314ee 0x111615f8c32887f 0x20c22bcd1d1561) (w 0xafc1278251028e 0xf9c695445b8462 0x8c415f845688cb 0xa6403e814708af))))) (q (q (q (q (w 0xa0c128824f19a6 0xb2127c231057e 0x7a44eb802d828e 0x173c2e88231193a) (w 0x124c0b24469857e 0x1744234800108e7 0x70c4eb4469857e 0xafc2398c9d005a)) (q (w 0xb623485ed0462 0xcbc25084b90d3d 0x13943c6837b1132 0xbe42d18329009e) (w 0x39c5f283f315ee 0x8413b85a70b52 0x46c55882a708ae 0xd42a881e903ea))) (q (q (w 0x93c11882bf0072 0x18ac29f84690bda 0xec42c14035805a 0x106201cc4110826) (w 0x142c2ff8cc5168e 0xe42ce83f107e6 0xbe46c1804f1bb2 0x33642d385a90676)) (q (w 0x8c4153812704ee 0x33141f987188073 0xa9c093803904a2 0x17b411882bf1562) (w 0x11a401a802d0c56 0xafc2d486828073 0x22ba0e1c4690462 0x7a6425854f0106)))) (q (q (q (w 0x37fc4f389a10755 0x24b458e86810ef2 0x2bfc2ce845b0b4e 0x335c57b8411088a) (w 0x17b40f485530762 0x7a6234862b0a7e 0x8422d85a706fd 0xec41d68af7088a)) (q (w 0x154a0fac469049e 0x5340f481f5039e 0xb431580390386 0x13c1c84035806a) (w 0xdc51482f90a7a 0xcec22b814b024e 0xafc0a38ab1054e 0x157c2ed40398462))) (q (q (w 0x25b46528a288297 0xe412a8e730387 0x93c11882bf04ee 0xa64016862b0bda) (w 0x206201cc469006a 0x16e441141e99a32 0x70c04341f5905e 0x18ac01a803904a2)) (q (w 0x93c11882bf005a 0x1eb451287e8805b 0xe664c87e4806b 0xda2043c27704a1) (w 0x13c17c41c3827e 0x179c1eb85e8849f 0x22543df43699b96 0x1f0c13d87e886ff)))))))) (q (q (q (q (q (w 0x4413087528757 0x91417243ad801e 0x3ae2122c2f105e6 0x362423d42f18922) (w 0x1bd42d18bb11c36 0x2b72179c3f319ae 0xfd423a81011096 0xe3e46f838f0976)) (q (w 0x208402e88631825 0x105c1f8845880bb 0x1c2c2cb43b18832 0x10ec1c98436888b) (w 0x115e0e78eb68727 0x1fb43e38e6f0ff9 0xc7c5aa4459905e 0x200c2d8844b0f52))) (q (q (w 0x1b8418d819488b7 0x2d7c53e8909056e 0xa143d48077027e 0x1e1c3a083e708b6) (w 0x90434b88030eba 0xc6e2db8824832b 0x65625984b10329 0x6545b88dcf0f51)) (q (w 0x2bfc34b87d31006 0xa64016847f0b72 0x1a5c4ba880a832b 0x25e415585cf0a7e) (w 0x1b04335847f0f62 0x1f6c61387b117ee 0xb457f81951052 0x16f43d641958532)))) (q (q (q (w 0x11a64bf845b8f52 0x4e403a83570805 0x2824546866d0382 0x29f436c86db0d56) (w 0x1f343eb83e70952 0x1dbc3ea879d0fa6 0x100e23487510e6a 0x11a63ce8a7f0f99)) (q (w 0x13842c781d90bf1 0x4643ef8309064e 0x4fc53f8925001e 0x1b5c234845b18d6) (w 0x1b04460863f0c0e 0x76634b8c270806 0x138418482b718f1 0xeb44928119064e))) (q (q (w 0x18fc30386d7016e 0x1b04460813f10aa 0x2c403b897f0d6e 0x81c5a98c34816f) (w 0x3cbc12f8c0d1246 0x61c7568b4f08e2 0x2564335845b158a 0x21544a18877151a)) (q (w 0x1adc35e86c1113a 0x200c25188008233 0x61e56283fd063e 0x61c3d484a30f4d) (w 0x76458180b70232 0xb941db857d0af2 0x155410c82cb05de 0x6542f280a90bd2))))) (q (q (q (q (w 0x128414c802d08fe 0x70415b8326816f 0x1b6c3708a8d0c0e 0x1ffc3d2881314fe) (w 0x309c46b85550596 0x17942f48d8f0d2e 0x12a42518817101a 0x1cf440784a5094e)) (q (w 0x2dc3ac87cf0efe 0xa64016847f0942 0x1f84512880c816f 0x2b1467086970f4a) (w 0xa64555411988fe 0x179c2bd8d72830f 0x205c46b8d8f0bd2 0x65614c880f0b72))) (q (q (w 0x20344fa852912f5 0x61c0ca87ff101e 0x2dc08c847f1022 0x347c3be41878532) (w 0x65648a8d8f0bd2 0xa1422a85b9102e 0x61c28a81f70b5a 0x2dc14c880f0232)) (q (w 0x1f4c50f87a88233 0x37c40e0c5b9030f 0x2dc016847f032a 0xa640fb82850232) (w 0x8e41fb888083b3 0x206a0ecc29903b2 0x97e3ea87ab10e2 0xc9e5128a1f0fa1)))) (q (q (q (w 0x1c406e86f1191d 0x21b461640719422 0xcfc19e80710556 0x6bc0888f031502) (w 0x17a42f383d70aaa 0xb43ce847f04be 0x1d343b387310f4e 0x23e44608ddc80e3)) (q (w 0x1b147068cc88223 0x2a1406e44038cde 0x230408883ff0a7e 0xb941db84030223) (w 0x1c416582ef05da 0x1cc43d3847f04be 0xb43ce874d0ece 0x1ea466185b900ba))) (w 0xb423f83270f3a 0x96408c80b70532 0x5d83b2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089179),(1,573052455296291950046778634599115385782276),(3,1148547111421706427),(12,145138219417609),(13,145140366901257),(14,145140367032329),(16,11275534473),(17,13423018121),(18,13423149193),(22,16711639221),(23,1153043014937452725),(24,1044962122310475815),(25,7859128224800700661913),(26,70728875746904060782674007),(28,8043600141094574809113),(29,13691617436),(33,465523227369473613787282745677305660620804),(34,7822248250201748045976),(35,968374537346662553),(36,1148520721666203814),(40,17181794485),(41,9445854489604284637383),(46,5192913419475439442945142366076983),(47,1535745066797269000),(48,233653469315113),(49,136904634491092),(51,1153058409308135593),(52,231451224612900),(57,1261037034668236822),(61,10182836931263069331474),(66,136903627808937),(67,9187325326054764462228),(68,1153061707843354799),(70,1950076232515371016),(72,1144051209986597076),(75,573056609620613556358854483647042966044676),(78,10256632915856673923090),(84,1153061707239088311),(85,89468996991526063652012090),(86,9408897950512796254391),(89,50583239688228),(91,77380439929297052970066015),(96,12618716978378885750815),(97,616564265785075222772851482792),(98,616563961819428197459740139673),(99,13135135732757651169338),(100,10921310260134066733094),(101,1720444884026638391),(102,10921661481522850725912),(103,77682892826165798889537686),(104,140200215527482),(107,9187437914944326279304),(108,76773652554078470976553047),(110,1032469801194075023383621402630),(111,792306108178103035390045765636),(113,11806753960271714664496),(116,129207314849973),(120,628948803669737849247849496663),(121,175926021586973),(123,5152348599663599288218399597068414),(129,9187446923244703260808),(130,495455336665579552),(131,1441184319506030617),(135,76774611775747709710590007),(136,1032519367411046230202872102918),(137,1261060124546637832),(138,1148554807667499177),(140,77380439929297052970066004),(141,71636714043979869497786549),(142,129758010237125),(143,75263528436841002149552264),(144,9187446939737377677448),(145,176481616232533),(152,9372067502312316543102),(154,1585318752055189529),(156,1261054626854281224),(157,1585318751988064281),(160,10805821596),(161,10805805208),(164,265742618141655060),(165,1720444883556876350),(167,162739801882641),(170,10330559516384881221640),(173,528167416438781946445677060562803386089476),(177,188182603630526434778317717508),(178,1144051209248342203),(180,76775977010484739828949118),(185,136902687924377),(187,5152348604802382688910350700839038),(188,844302915038301849454167556136),(189,8560329705973794463902),(192,76774685589762096732553310),(193,495452588758982697),(195,65893098681462652041642069),(196,855784546662342809),(198,15643983005367740891204),(201,7822248249102035116184),(202,1153061707843297467),(204,1333094629511577608),(207,1121523864993865881),(209,10920936392637465042952),(210,9187478466034415345817),(212,76774833289784686361149513),(213,4058747597217511841828),(214,1067474622353146012),(215,122609909481630),(216,12544930000984536023060),(220,122609909481623),(221,126037305920902461437681737),(222,9187519004478375608489),(223,1121525515335098537),(224,65893098681480794117734485),(225,50583239729177),(228,1531274456545337369),(229,129206442090654),(230,8670825501388973662362),(232,812112847091835652280317968417),(234,180333329285137),(235,9187537021625664159913),(236,77380439974337998723965097),(237,175929175679008),(238,14499483149046451929092),(240,169878573359129),(241,126941195826498353548836900),(244,139652608213078),(248,1017933376916193458),(249,636376443794909289040498278553),(250,139653413552230),(251,1153058409308160169),(252,846776247694745748),(253,981884782848499766),(254,13209201878893743906852),(255,13134982602668437577786),(259,196819494035503),(260,1042371205408526861721361580036),(261,1153058408100339881),(263,391847256132886548),(264,12102018985438114005050),(269,76774611865835098239860862),(271,51683154108489),(272,77380660686673759569354777),(273,127248814415261559352107033),(274,162730741145638),(277,11438125340064792109094),(278,8633977038790722404446),(287,112162938249370),(288,981884782848458815),(289,229254349103172),(290,77077581330124838779936937),(292,1481740908361343049),(293,534855084556336815276242968712),(295,1144028117624864926),(305,1121515067961434281),(306,15532622428658716827673),(311,15533302540925483425845),(324,1747456580682645508),(328,170431214968879),(329,230901602918425),(330,7969961830873554124952),(331,75264118741675603815481496),(332,136903896236219),(333,9187514494833447731350),(334,1153050162232770740),(335,1153058408234655913),(337,8043744286523381202967),(338,66196658576722972749758616),(344,1589822351347212313),(345,1387141124380139545),(348,188185324230183448801647394820),(349,767597786244087417351451631675),(350,112162871140533),(354,139650460467263),(355,6287861445035046257876057496616964),(363,103366643785882),(365,1121514518205505689),(367,118477608298068373619736582),(368,15705260159),(369,1121523864993964185),(370,13825851550),(372,113262516986039),(376,66196547882742782398660761),(377,616562451990481402410527424664),(378,72241877939066984071413896),(381,1891581669866717264),(383,69787045917100248357865532868939268100),(389,628948803005673077544449982486),(390,8560329699377060315305),(392,75264118741675603815489689),(394,12987561780165693227102),(395,481936843349860425),(397,128657491222618),(398,180325074935878),(401,3800439154583913439257),(406,616564264678144458866598158502),(408,196270073913392),(413,76775607935975732257636522),(416,12027736546106405347394),(417,628948804112644372745824952501),(419,119859250716762),(423,139652608196692),(426,463921344053321753),(429,12101455968956655894536),(433,139650191286326),(434,8456454161),(435,628939434309916150669731504160),(436,1153061706232447158),(437,1121523314298626201),(438,1121523313090666665),(439,481931894272106521),(440,11807060213846898098236),(441,4685887373722404691993),(442,75264155603631956639121576),(443,139651399245896),(444,614087780394927324580592025752),(445,8560262140983932141704),(446,8818588621107461931144),(447,11364176226488867577909),(448,1067481769380102356),(449,60480387719209),(451,58830784995401),(452,76775976924896551672389704),(455,1058472920723677391),(457,574474002033400409435856814278),(460,175934678573081),(461,210015244378174),(462,77682671289607523553419336),(463,23891517517),(465,1712331),(466,1396220893684228121),(469,9187532492732100952104),(470,20805238791),(472,74961518342876125981769876),(473,9187446939738988650644),(474,69825901289545),(478,13577704460441560662074),(479,61146719064304150249773517953772339204),(480,3468379745757778092054),(482,1121499123834757270),(483,69787045917105689040612194900787642372),(484,8560293671678881874056),(485,58492522500071929287928924801446494212),(490,1071985919098577069),(492,9445881440272810156073),(494,578493317627761946534930953163900851453958),(496,414381199336071193),(497,1589820701945536537),(500,844308053415775083795698778152),(501,32946623168258161259348008),(502,14027440328),(503,3394583759516248604712),(509,76772988336154137770762293),(513,8437737439180154530426156308627460),(514,71939646596776409353797790),(518,1582161660512826952449269436645382),(519,1333094629981364262),(533,32342566095823818507870230),(534,409874298891960345),(536,56221765983597650670051386),(537,122609707712663),(543,9187518998433075110024),(546,1589831148849725488),(555,129205234262170),(556,93701123002053386583736446),(560,1071986469458731210),(561,140754601893951),(562,50033618231369),(563,129207449116883),(565,75263565298804501731590297),(566,1148521271623344298),(567,169337474687012),(569,1144051209382617275),(579,1531273906789916740),(602,1540281106178498585),(603,1860056470931497033),(620,7859159751647963676825),(636,1121514518205628585),(639,4103816252048744044422775254609060318289117188),(660,2892119),(662,180875837481028),(664,1144042960696279208),(692,180875367620644),(694,193520355377183),(695,1720444883556876335),(696,2555858464789129534723152861593606),(699,8671014676765800259753),(711,175925551816736),(730,9445854489604351402137),(737,973127259744996222755227697156),(760,1751936540138848260),(761,59379332710420),(763,14499483139698522718212),(765,14794631044877875544068),(768,28253716516),(769,130857655943355),(770,22885007428),(771,3547457),(773,127007486206135),(775,3252489),(776,14315015698961427202052),(777,1582216129875072045039775274549252),(778,14610163604140780027908),(781,118478825963314075041660934),(782,14351918195407746891782),(783,140204444467390),(784,14610172612439680614406),(786,1121499123834806441),(787,11806163931544514986007),(789,129757137559733),(790,3252501),(791,3186967),(793,20669964333),(798,3514649),(799,3547417),(807,3449129),(808,3481897),(810,3547433),(814,3514711),(817,1153058409576882389),(818,3449141),(821,3547445),(824,3449143),(827,3547447),(829,3416411),(830,1044962122311262374),(831,1153058408100077721),(832,76775423657701024126189662),(834,3984920108869139955744),(840,463921344993206345),(841,6912925703),(842,195720317870121),(843,1153058408234557609),(844,1071985917353828522),(845,3800299527601094262825),(846,633900564232788805313984004248),(848,12064512921968861904900),(849,17181671533),(852,3449189),(853,3449113),(854,129758144315579),(856,3187019),(860,169328347815977),(863,2029326516585909895176),(865,2810177),(867,981904030073307208),(871,1121523314298650777),(873,1121523315104096440),(878,4058770141606545367113),(879,7932928714643804070041),(882,1044962122311262411),(883,59377654865961),(884,1153061706769293471),(887,188572553052192),(889,68310950437828386891301030),(890,1121517267924459668),(896,74962182506741867878875302),(905,8043600154838470156311),(907,103366442524820),(909,423386197419933718),(911,15168323765),(912,23891124260),(913,1148544913539522743),(919,1121513418693976233),(923,1058466323251028141),(927,1121516718034165913),(929,64684541936387269961408664),(933,569483248557709473859642834972),(948,481941791286419529),(950,255041944849009795357267329028),(952,210470662604424519479910858758),(954,188186834760201105790816354310),(960,131405465313438),(962,8560329705973794521246),(964,103915929796773),(968,70126220762173494374244488),(970,391845606865575961),(972,8560262144282467025032),(985,25691703047370650662649864),(988,175926021685277),(990,129207314849979),(992,9187518984687434784937),(1053,8560329690579088072873),(1054,7969961829224420925593),(1055,1044962122311188649),(1056,14462598659850004201478),(1057,193138595101778536932424335364),(1059,9187519002281500098761),(1061,15906726044),(1063,140204444598462),(1064,140204444598494),(1066,3383607),(1067,26297272802366881110859801),(1068,188186834870841032338734891012),(1070,8781708649255677542556),(1071,130307900022971),(1072,14832853164),(1074,1531274456545533971),(1075,129208120131762),(1079,127008291594427),(1081,186923151433801),(1082,1396163717401862169),(1083,3481957),(1085,3481959),(1086,2941239),(1090,17181548747),(1093,495452587551006761),(1095,1058467972921335995),(1097,136904701427881),(1098,169328750534697),(1101,195718774595620),(1104,9187518998432269516950),(1105,1121496924677259414),(1107,8523413693780588830886),(1108,21475328017),(1110,3514697),(1114,463922444504834121),(1115,3023129),(1116,3383679),(1117,2924853),(1118,37386952450068),(1119,1121523865061073065),(1120,3416405),(1121,414377899861647401),(1122,108206756962795046262595642),(1123,187470289600532),(1124,67103500542409780936212632),(1125,2924885),(1127,3514709),(1128,229251731496980),(1129,1153061708111470767),(1130,968391031162069145),(1131,1153061708111732943),(1132,22817710085),(1133,1153058408234655928),(1137,1153058409375244441),(1138,104466155479194),(1139,1333105624627839001),(1140,119860996030548),(1141,1121515067961417897),(1142,2629929),(1143,1148549312391266462),(1145,15237474523479364001817),(1146,2548009),(1147,163281637924902),(1148,3416421),(1150,1153058408301502617),(1151,3416373),(1152,1153058407294869673),(1153,1153058408301519029),(1154,187473041522761),(1156,3394583759515912765460),(1160,8781695141208057897161),(1161,1153061707843354831),(1164,1148521271623344282),(1165,8781695141208057634985),(1166,196821105041446),(1171,175925820301343),(1173,1144036913717919911),(1174,1121523865061089461),(1175,382846104058011673),(1177,2892117),(1178,153933305774088),(1179,170435509993527),(1181,193520355319840),(1182,1612349146651091017),(1184,6973698021711395790996),(1185,3383639),(1187,3449175),(1189,2531625),(1191,1481740908562669641),(1194,193520355475487),(1195,1040432681274720406),(1196,3481929),(1200,124258908332215),(1201,9372067505057135509588),(1202,56498437496288963642952000015119286276),(1203,193520221216799),(1204,1477237308465422404),(1205,70126220762173494508462216),(1206,116558635663509),(1209,196269000269892),(1210,59379802611785),(1212,1387155418501259289),(1213,1540287703718486089),(1214,195720318197833),(1215,1531274456545533977),(1216,128657491050555),(1219,66196510993748888892383384),(1220,195720251088969),(1222,65289853400927223680278664),(1223,153933305790472),(1224,1441184320042999840),(1225,1441185969578876953),(1227,12101964876264102830088),(1229,175925551824927),(1230,170430141227039),(1231,7822248249102035091608),(1232,495455339551580233),(1233,129207381754012),(1234,175924880646176),(1236,175925887369241),(1237,169328347684884),(1242,1585317102452645968),(1243,193520355319833),(1246,112712626946228),(1247,186922681573396),(1248,195720318197837),(1251,959382179283705925),(1252,170428262178838),(1254,382846104527872041),(1255,215427258686277483925356986372),(1256,202317387866160),(1258,1121499673590669476),(1259,14832804012),(1260,102816485245076),(1261,486439342995439636),(1262,127558852591799),(1263,130857387475127),(1264,1153058409375244457),(1265,195720250826793),(1272,8043627195683929669788),(1273,1121511768218574996),(1274,1585317652476911689),(1275,202317522370601),(1277,8560329682882372378760),(1280,46733271146525),(1284,3449191),(1286,130298302603337),(1287,1540282755446136857),(1288,414377898989232148),(1290,1153058408503091386),(1291,227062506569815),(1293,170435510526007),(1295,423388948212391961),(1297,162730472685576),(1298,423388948346626073),(1299,230903750819913),(1301,127006345191574),(1302,3468402264857574424644),(1303,8523251547150365376681),(1305,2810167),(1308,193520355475529),(1309,1612349146650828841),(1310,130857655845051),(1311,1387155418031357977),(1312,4103821730129905604458846211468615068827123718),(1313,15168323771),(1315,15772303547),(1316,23892697156),(1317,195720317935657),(1318,194069977014345),(1319,51683221217353),(1320,202317387923497),(1321,188025011888150),(1322,119860995547220),(1323,130857723322570),(1324,1153058408234393753),(1325,15385557452105359728681),(1326,140754602672239),(1327,119858848063540),(1328,1950085029682249736),(1329,111232982473814757773639728),(1333,188026622558295),(1334,124259512524978),(1336,3449173),(1340,3514721),(1343,193520221102105),(1344,495452590168531014),(1345,495452590168531017),(1347,1148531167496462510),(1348,1121518367436087494),(1349,194070111248454),(1350,3481969),(1351,194071184875561),(1352,210563859349552),(1354,124259512541362),(1356,180325611806790),(1357,3023169),(1358,1531274456545697812),(1360,15168323767),(1361,15503868087),(1362,1153061708111864030),(1363,15772303543),(1365,128657491918932),(1366,3449161),(1367,1121515067961442473),(1368,104466155479210),(1369,129205368488123),(1370,9445854480257496055977),(1371,129205368479898),(1374,9187383865151929393302),(1375,1044962122310475847),(1378,1153058407294771353),(1380,8670825501939333480623),(1381,139650057068596),(1382,77380661371278630511632457),(1383,170431751839791),(1384,1058450378587521197),(1385,140753260478620),(1387,76773504971112083230613572),(1389,1071985919434211494),(1391,8781690634858913194150),(1396,15772303541),(1398,1144045712428490966),(1401,139654017630367),(1402,14966989000),(1403,120411020501188),(1404,1076484567702298788),(1405,139653681676340),(1406,1071986469458690235),(1407,139652608213087),(1408,14631256191),(1410,22817710157),(1411,17047437371),(1412,1153058409375260825),(1413,463903750927867945),(1414,23623090193),(1415,1153058409308422345),(1416,22013345799),(1417,1153058407294886041),(1418,1153058408100192409),(1420,70125556787483129102762137),(1421,202317387866153),(1422,8560329705974331408550),(1425,463922444840394825),(1426,995415378645057725),(1428,128656283091025),(1429,175925887311897),(1430,7932955736791659724953),(1432,8191327264458147291289),(1433,999917329071923353),(1434,139650057699387),(1436,1153058409375523029),(1437,186923084324937),(1438,414377898519330841),(1439,231453372358724),(1440,486426146708422676),(1441,2695449),(1442,14499559723433250127876),(1443,15906439365),(1446,1603328201755893801),(1447,24696963149),(1448,12101424440460393652249),(1454,176475643224084),(1455,382840057213919257),(1456,139650191056955),(1457,1153058409308299417),(1458,12544200348022356746265),(1459,1153058409308414153),(1460,1603340846676647972),(1463,162730472669201),(1466,382840057146810393),(1467,1873523836016967716),(1468,462798143642073377909074563626426305658884),(1469,1477227411921223688),(1470,1477290084553793604),(1477,1387141674135920659),(1478,1585336893124976672),(1479,235851553144864),(1482,98966449619093),(1484,193520355352608),(1488,1441221703706779673),(1489,1531274456545533981),(1490,186922681409565),(1492,128106796474565),(1493,77380439906764760778489880),(1496,13624737989),(1497,119860459299015),(1498,7379121015682247081991),(1499,2810185),(1500,24482445145825900224364548),(1501,139652272644191),(1502,120411020501140),(1503,8117535783464169840788),(1504,990910129817329860),(1505,7951576107970825062336224156581894),(1507,1121526613773295805),(1508,2892097),(1509,9777116656828877504516),(1510,175926021586969),(1513,22951944199),(1515,24696963089),(1516,117661368910023),(1517,71939794188743398412320967),(1520,9187518980837935972488),(1521,170427993677846),(1525,117579473290159396143366150),(1528,140753260740789),(1531,1531273906789720089),(1533,139653681234011),(1534,13691756725),(1538,188573156950054),(1540,7859159753297432559769),(1542,23891189805),(1544,194067963543584),(1546,210470662272342588258800156676),(1548,1153061708111863998),(1549,572013781216305193),(1550,7969822187946138304648),(1551,486422848643440681),(1553,162730472685604),(1555,1153058408234295449),(1557,1896059428487593992),(1559,170432825581606),(1560,1062978720179380399),(1563,1657495094422855727),(1570,1585314902892421152),(1571,1540281106178695193),(1573,1121523315305283753),(1574,1144045709810909342),(1575,342297763620593673),(1576,169328347815956),(1577,1441321209106374688),(1578,8781695141206178521257),(1579,1441321209710420013),(1582,202317522083881),(1584,175934544527385),(1587,175925887361063),(1589,1261054628464893974),(1590,495455339551318057),(1592,12819243180),(1594,188022595969046),(1597,51681945788441),(1599,9408807852129016660127),(1602,8080646800015889784982),(1603,188022595969094),(1604,1540287703517159497),(1606,10330568524683647590420),(1608,7220805236920506040623262741954566),(1610,1585336893997506640),(1612,69824827285529),(1613,1148547113099509926),(1619,1540282755446251587),(1620,193141617527008043445176549380),(1621,9408839380075791401135),(1623,1144030867007455301),(1626,117660563210391),(1627,7896035226496384942232),(1630,1585336893661945933),(1632,194069977014292),(1633,51682751193117),(1637,122607761555607),(1642,981896880899457179),(1643,1121517267924459716),(1644,136901614280841),(1645,1121523315305259177),(1648,1153058407294886057),(1655,60480387981385),(1656,1071985919098437788),(1658,1441272834487590974),(1663,1396185709312139289),(1668,950360688593019028),(1669,9187469458837174059208),(1670,968391031027605652),(1671,226505704210464),(1672,1121500773102297254),(1676,139652338770006),(1677,13691756731),(1682,846777897163571369),(1683,175926021529625),(1685,409875400551432265),(1689,14631256171),(1690,1121513418693992617),(1692,279256165802967076),(1693,9445854488502490955929),(1696,8670969634171584471212),(1698,8523224525002509721750),(1700,140203236450487),(1703,8781690628810659405990),(1705,1148547112495603902),(1706,8560118008201522495624),(1708,200564724659903718100427653124),(1709,1040432131384615062),(1710,60480320610345),(1711,1040435979809628329),(1713,131407411994782),(1714,16040845503),(1719,140201558532279),(1721,140202699579566),(1722,1153061708111864023),(1723,6936804533563641110676),(1724,8117535783464170070169),(1726,1148547113099706558),(1727,8634067138824910708890),(1730,842270998262964375),(1734,17047568570),(1735,140201558532283),(1736,1053944579467051135),(1737,2924865),(1743,139654621479007),(1747,65289816507438526035574920),(1752,238048428498969),(1754,128655343738938),(1759,7139640927117044023899518067064836),(1761,6936791021115222990996),(1763,837768498012176421),(1764,828762948898160788),(1767,414377899861647385),(1768,17047683258),(1769,75263823593768775060996251),(1771,918837140468826260),(1776,1153061707239121071),(1777,7896044216645155479575),(1778,995395035397914781),(1780,139652204683348),(1783,76773431058011906934276181),(1784,76774611775747709710614620),(1785,1144016572014461054),(1787,24764055588),(1789,9371999958215457046634),(1795,69520097636384093220847669),(1801,67405510600343111440179366),(1806,7785453845094555959446),(1809,129758144315565),(1810,1071986469458526366),(1824,69825901027369),(1825,8117553799512148492474),(1837,13577947662515201490992),(1839,846777347407683748),(1847,1396172513293557801),(1850,414377899526103081),(1854,7139635975356886882378418470567940),(1857,1148549312391143607),(1859,2089303612203088243570582719954948),(1866,195728707903685),(1867,71335294317890093301924021),(1868,24025817095),(1871,1612358492499599401),(1872,1261090910939324436),(1873,129757137698997),(1874,21475344401),(1877,1062978719374221499),(1878,1477307135977652241),(1879,23623073809),(1881,67103500542403732950991004),(1884,8117526774615043907737),(1886,8670987630975558926500),(1890,170432825581590),(1895,1062978719844016332),(1898,1153051812507123899),(1902,279256165802967081),(1907,1261055728110739476),(1909,56494056013013123156546847886201110532),(1916,7969853728537095381128),(1921,131407344877727),(1925,846777347407716521),(1928,8633913994994082758714),(1935,128653061865505),(1936,93700385060214147364929591),(1937,13577641400147280494650),(1941,67103500542409232119693461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f32038ca4f0f45 0x1c450f87d3043e 0x11fc02e869700e3 0x46405b8299005a) (w 0x20942dc883280bb 0x298a10fc1a90b6e 0x81c17e8bb90a9a 0x1a2437887070806)) (q (w 0x136c1f283df1952 0x19bc36b899d136a 0x16e44058cc30222 0x1cec40288031002) (w 0x309c527877b0eae 0x2c8c3e84111958a 0x309c08887d50f9a 0x11fc0ec805d158a))) (q (q (w 0x46405b8299005a 0x250c2068c7480bb 0x78c37185930402 0x1c24606854d056a) (w 0x1dc442c8c0d0d52 0x32a443283fd0632 0x26d41ef896707ca 0x15bc1758e5a83b3)) (q (w 0x22c5dc826b0ac6 0x21dc5468c75181a 0x1adc35e88b91286 0xf941ef8ca903b2) (w 0x287c11a8967136a 0xbac40541d99986 0x31d404585b904d6 0x9ec0ec86d9128e)))) (q (q (q (w 0x1f7c3e68801046a 0x1dec3ab873b1006 0x2dc016847f149e 0x76614c805d0232) (w 0x208c40d84651009 0x76608c829903b2 0x33843cf8a1f0f91 0xa1422a41e3958a)) (q (w 0x76428a81f70b5a 0x2dc016847f03c6 0xe2202ec05d0232 0x11fc03841d9949e) (w 0x46434b80b7005a 0x17614c805d184e 0x1d9446080dd07fd 0x2a2c4da40718f2e))) (q (q (w 0x1ac41c283df0776 0x2de1cb830f0c22 0x306060852912cd 0x36c3218b050bf5) (w 0xad405b845f0182 0x2bfc2dc879700e2 0x2e9443288d90cf6 0x1742f688c107fa)) (q (w 0x3464147829908fe 0x202a038c05d0bda 0x4cc55e85b91472 0x346421084db0116) (w 0x2bfc03886c50dae 0xa6423f805d0bda 0x200c367882280e3 0x1b5c3928a390296))))) (q (q (q (q (w 0x1b3c4398802816f 0x2dc460814b1046 0xd02060c28505b2 0x315c1dc82c70d42) (w 0x329c51c8cbd09ae 0x251c53c8607083e 0x1c9c395872d0ce2 0x230447f83fd0182)) (q (w 0x20a466182d9016e 0x1c43a087871032 0x1742f6828515fe 0x2eca038c29908fe) (w 0xd8c3f240b7874e 0xa6402e85ed00e2 0xa6402e85ed069e 0x306591837680e3))) (q (q (w 0x7a40608b231005 0x312060caff03ea 0x18940b980c1050a 0x17b423f8071046a) (w 0xbe2038c29900ba 0x30615382a1024e 0x7d2062c3771005 0x5cc29180c5043e)) (q (w 0xa6402e85ed08fe 0xc5c06240db80e2 0x1742f68aff08fe 0x36c3678de90532) (w 0xa1402e85ed00e2 0x31656587d280e3 0x1742f6802d00e2 0x2bfc0e040718532)))) (q (q (q (w 0x2bfc0388df114aa 0x1742f6802d08fe 0x17b41a740718532 0xbea06dc29900ba) (w 0x157c1f3831f167e 0x4662dc88031046 0x464405826f144d 0x5841f441198532)) (q (w 0x21cc1f380b312ea 0xff2093c80b195e 0xfac677417982f2 0x7062af83e7063e) (w 0x49c25388031046 0xb6c2258c4b0232 0x17b423f8191050a 0x36c038829900ba))) (q (q (w 0x1b5c2c78e7c8233 0xffc36088c10c0e 0x9045af82b7056a 0x200c223826303f6) (w 0x1d743a084b31b9e 0x1ea403b84a7027e 0x13e41ce4127894e 0x1fb436b827b14fe)) (q (w 0x1ec45fb810f1182 0x17b42dc810f9052 0x17403880db0232 0x61c14c847f005a) (w 0x11fc08c810f024e 0xa6402e85ed005a 0x17b406280db00e2 0x17614c802d00ba)))))) (q (q (q (q (q (w 0x1c614c802d14bd 0x1a5c2e68a0d0f99 0x1c43ed805d0bda 0x31641d8d4480e3) (w 0x31c410c832d0a1d 0x267c095816b05ee 0x8bc6ad8d5f030a 0x60406dc36b0a32)) (q (w 0x43e36784f9005a 0x1204414816501ed 0xfe4367810f1be2 0x20a42408dee8233) (w 0x114c00f8da6824f 0x18c0b9812682d7 0x2c1a08cc3f90232 0x43c1fc812780c6))) (q (q (w 0xa041fc802d0ffa 0x1b3c06d80f0821f 0xfe40878aff0122 0xa0427c8821005a) (w 0x24439788168123 0x43e22681268123 0x13e40488aff0231 0x59436780f68233)) (q (w 0xfe4048811900c6 0x36fa07bc3f90262 0x1b645f1899d18a6 0x121447f86770c0e) (w 0x289436286cd128e 0x1d244148aff188e 0x4fc41080950eca 0x83c165823e8233)))) (q (q (q (w 0x2ef4192806b172a 0x254185811915ee 0x21441082850f62 0x205c69a87ed089a) (w 0x16cc04887db01ee 0x146407b8817089a 0x3a5464388288123 0x1a9c35288f91286)) (q (w 0x20bc19c831306b2 0x303418e85f681ef 0x158447c89591082 0x2a0436286c90ac6) (w 0xd9c6448137027a 0x3dc57b882915fe 0x1d943a484510b66 0xce41f382850f2e))) (q (q (w 0x2084048880b105e 0x466240882881ef 0x205c098c0630352 0x244405882f01ee) (w 0x6040788afe81ef 0x1b5c657824282cb 0xd4c1fc87b114fe 0x20cc29f81768303)) (q (w 0x21dc546898914a2 0x14543e38caf031a 0xd4c1f3818105c6 0x14220bbc7db07f2) (w 0xd2401080c306fa 0x244289836b088e 0x1f6c1fc81771016 0x208401681648187))))) (q (q (q (q (w 0x13402782f682cb 0x27cc1a18f2a82ef 0x60613b8987005a 0x5920c6c09108a9) (w 0x315417241a98302 0x12ec25f842f05ea 0x32bc2b4835883c7 0x94c0ac880b07f2)) (q (w 0x374c4b6832f0466 0x8c1f381e308ee 0x22fc048836d1016 0x6a41fa85150502) (w 0x20a41fc87db08fe 0xb9c0e641a98902 0x14f41d48390839b 0x16741fa81e38a6e))) (q (q (w 0x7d62ba8ade83d3 0x167429b83d10a75 0x83e137880a8403 0x69210fc04d049d) (w 0x9f459680471256 0x139458e4047845e 0x8fe6088a7e834b 0x311a127c515033d)) (q (w 0xf5c0d7425f9466 0x17b42f485e71e06 0x1f413a8250851f 0x173459285ce80fb) (w 0xb1e7378822854f 0xdec21e804d014d 0x1ba417240a78792 0x317216dc8d711a6)))) (q (q (q (w 0x6b42e742e799ea 0x2a3c4fa41ad8ba2 0x8fe09f823e85eb 0xb3c16882af1ab1) (w 0x211c1eb8392855f 0xb3e22385130692 0xb4669989810ff1 0x179217cc3fb0fb5)) (q (w 0x20a2185c5e7025e 0xb42170c2e117f6 0x10ea187cd8d0002 0x129c40743179996) (w 0xc9e03b88c6863b 0xcb62e789bd054d 0xd0619c8c0512f5 0x6bc1b483d313bd))) (q (q (w 0x30642b98aa5025e 0x1e845fb87ca8687 0x6521a7c7f50fe2 0x1a5c59443598bda) (w 0x1b5c41984e10bda 0x2fdc50f88c1094e 0x1eb441287d70902 0x17b404843639e3e)) (q (w 0x120403843678d2e 0x24cc53f40718fa6 0xdde1c487fe86db 0xb4208cc119102d) (w 0x14c449437b87ea 0xe0419640538a2a 0x6541bd437d853a 0x277a0cac5ed1aea))))))) (q (q (q (q (q (q (w 0x23ba1bdcd6f0696 0x10cc70e43818af2 0xe1630f84c7098a 0xa1a0e5c1cb03d1) (w 0x16b42d88af9034e 0x131c17285ed0bce 0xe142d0859d0852 0x131430f41a78c3e)) (q (w 0x12044ba41a7834e 0xe163fa87ef03d3 0x17043d48b750fa5 0xcb429f88e9070a) (w 0xfd40d385ed0596 0xfd4555438587e2 0x17b434e438987e2 0x2d7c3d44195832a))) (q (q (w 0xd8c2e885bd0556 0xb2c0ca807100ba 0xe146c788d70712 0xfc41fa81a70bda) (w 0xbac16d837c80e3 0xfc40d385ed00e2 0x16740de407187ea 0x10b43d841958b42)) (q (w 0x7620d3c8171052 0x1efa0dec481094e 0x7660de87a9125e 0x1e9418e8c7b0f75) (w 0x7661bb821b03b2 0x1ec408c83e314fd 0x7ea18ec8171052 0x137c04587f5078a)))) (q (q (q (w 0x1b5c6358ba10796 0x1b04460863f0c0e 0xf9c09f80770802 0x1d043ae87870f52) (w 0x76452a81bd063e 0xfc41fa8377063a 0x6f43ed41d980e2 0xfd40ec87d30f9e)) (q (w 0x34e2038c07107e2 0x17b46ba41bd85b2 0xfc413e824a83b3 0x1b7c01241fb8896) (w 0x1c42d0827d03f6 0x63e10a818e83f7 0x92e4038c5d0f85 0x155c016888b0fa5))) (q (q (w 0x3aa18ec5bd0f7e 0x84c23682a90586 0x179c1eb8f030b0a 0xaa611a82eb0152) (w 0xa3c40182cb0855 0xa7c10582a31032 0x222c3df43778cfe 0x128c0888034870b)) (q (w 0x1f5c17085ed0902 0x16f43f482d1005a 0x1ea41658856806b 0x1a5c5628819051e) (w 0x17441c382ab1006 0x208c407831d00ba 0xaa43f2802d0fa6 0xb4417085bd0bda))))) (q (q (q (q (w 0x208c2f683768223 0x208c2ab83850fca 0xb842f682a90fca 0xb4401685bd0fa6) (w 0x1b6418a41118222 0x207440382650946 0x19fc14f820b0f5a 0x20942f683d90f86)) (q (w 0xb4401687d705c2 0x20746138362851f 0x204c412802d006a 0x17b415487e9051e) (w 0x444170882b05a2 0xb43eb83d90f86 0xb442f682a90fd2 0xd608882e11056))) (q (q (w 0x8a42a0833113c5 0x1f4c5b188030223 0x179a147c7bf005a 0x1ea46ae85550732) (w 0x1bb430385ed051e 0x1efc01687d313c6 0x8862f68220851f 0x2a1a14fc2b109bd)) (q (w 0x2262f489130112 0x143c151816f0e35 0xa3c0fb8515050a 0xd6441288190fca) (w 0xf4c2f182eb0942 0x22417682ef05ca 0xb4417085ed006a 0x1eb412f8f208563)))) (q (q (q (w 0x37dc528425f903a 0x34e415585cf0a7e 0x19fc3e1822902be 0x201c5948d2b1026) (w 0x1fa440e825f16c6 0xbac15885bd0fae 0xd41ac802d0596 0x97e16882e10bda)) (q (w 0x1742158c28503ed 0x11fc0af866508de 0x1f0c12582f50e12 0x15545b188070562) (w 0x207401687d70bce 0xd412f85bd06b2 0x92e16882e10bda 0x10b4587844d1025))) (q (q (w 0x12843e1815f045a 0x1eb42f680350112 0x16f43eb82e10496 0x2ca2116c2d1005a) (w 0x88414f8813089a 0x7dc28a83ab0b5a 0x1eb478f822d0322 0x16f43eb881d0496)) (q (w 0x2242508359005a 0xb4417085ed006a 0xa7c1f386c6845b 0x1ea4110813f101e) (w 0x1f0415885ad0fca 0x1f4c40c828f0a2a 0x128412f822d104a 0x17b401a83590112)))))) (q (q (q (q (q (w 0xd616882e1005a 0x46c6886f0531 0x57c5a04089806a 0x2bec2db87c70a82) (w 0x8b445e87c2845b 0x98c057422d95f6 0x20ac1da8807157a 0x312c07b85b7103a)) (q (w 0x5041168085050a 0x1ac07280e7172a 0x10445de83131afe 0xb457d829907e6) (w 0xd40008d8d08e6 0x11d45d888c8815f 0x37ec2db86810942 0x110c228844d0112))) (q (q (w 0xa6423983f3015e 0xd40008d8d005a 0x7bc12682c8806b 0x13475940898212) (w 0x1fba026c3ed15ea 0x1fc43d087b706de 0x32643f940af8ff2 0x1e84073c7dd01cb)) (q (w 0x1f1c58d880a8213 0x8b613d8c4a83df 0x3212125c2cf1221 0x9361fa844b0142) (w 0x97e22882851895 0xb92131c0811839 0x93401a838f037e 0xd244ee428f80c6)))) (q (q (q (w 0x4bc0bd42cf8a26 0xb4621a8a2a82f7 0x2cc4097823708d5 0xb44225883d0696) (w 0x4be2258b31107a 0x28c09785a112ad 0x1394125412f84fa 0x11442d842d18a26)) (q (w 0x6bc1e7860285c3 0x15cc55283430616 0x2ef403f89a2862b 0x114401a8493063b) (w 0x3be403f81408663 0xd2e13580d501a6 0x2b4a1acc07f0831 0x17321b1c5d1093a))) (q (q (w 0xd8c160885f13ae 0x1ae44a5822486df 0x94090811e844b 0x7141008390823f) (w 0x126c4eb85511c46 0x1fc24a841286ef 0x940818da680ff 0x9b2081c0a304fa)) (q (w 0x10120a8c59f02a2 0xe162bb82e50aea 0x72a1c3c48112a9 0x72e0bb82f70432) (w 0x8661a284490879 0x7321c4c57308c1 0xfcc17841cd846a 0x1f6117807c85e3))))) (q (q (q (q (w 0x1fa1bbc46706ed 0x8dc36f407f87e6 0xc361fa830c8727 0x5a2152c3f30549) (w 0x96411541698002 0x36e69a80da8457 0x2162154c0010551 0x17c1ff43979d32)) (q (w 0x18741448a5080bf 0x8a44cd80f301be 0x266c07986128733 0x3ce2a6854b0b1a) (w 0x1fca09ac4b30269 0xe7625084ad1666 0x29a1d4cb010ff9 0x842898349125a))) (q (q (w 0x1ff21d5c44711d6 0x5745b443b98b72 0xe34026415d8a9a 0x1367518e97006e) (w 0x155400c8c2b05fd 0x54c162853716be 0x145418685a3154e 0x1ddc3aa8dc702be)) (q (w 0x43fe831f0e72 0x18c27187ef07ce 0x13bc15587cb07f2 0x1fbc063831f0baa) (w 0x54e3f7831f1492 0x1321c6c97d0fdd 0xfe41c6853f0656 0x31e23f87f5018e)))) (q (q (q (w 0x54e5a2860d02a5 0x1ce43bb854b0a9a 0x122c0a9438d88fe 0x58423f87390eee) (w 0x1f2c3f7838d16d2 0x31e3fa80c70ff6 0x89c121870713a1 0x1ff20a9c31f0a9a)) (q (w 0x12c425280d181a2 0x1874368848e82c3 0x7fc18f8972871b 0x138c18741ff8fde) (w 0x2b141ec87b68777 0xea42f68b130fba 0x18a1e2c7f700c6 0x7c5d843c98e7e))) (q (q (w 0xb2408e81ed036e 0x2ef4721884b0112 0xd4198849315ee 0x1fe228807f050a) (w 0x2c04044c0630792 0x11943f8411d8ffa 0x309c17087ef0fe6 0xa1408e85ed02e6)) (q (w 0x16ca08ec0890fea 0x381c3e541b788a2 0x47428f82e30206 0x7b63f887ef063e) (w 0x7b2170c4810d21 0x1fdc17087f30896 0x1fbc03187f50fe2 0x1e840e187f083db)))))))) (q (q (q (q (q (q (q (w 0x1fc43f781ed0902 0x136a0f6c0630fea 0x1a2c36c830908c6 0x32442a68c1487c7) (w 0xff403a806f0632 0x1aa45388b0507fe 0x1e8409f822907c6 0x1d544808d3b0f6e)) (q (w 0x12042f687390eee 0x1fc403187f503da 0xf8c1908ca887d3 0x29c42f984a902c2) (w 0x3bc03b813f143e 0x14fc42587a1069e 0x1ddc3aa832d078a 0x1fd424085ed0e72))) (q (q (w 0xfa43e587f100c6 0x2e3c387416183da 0x1fcc791813f0946 0x114c22385190f42) (w 0x1f72196c5b10b5e 0x1edc7888c6d04ee 0xf163fc85570a82 0xcb41e2890106f9)) (q (w 0x5843fc85410aae 0x1fd43fb85ed0902 0xea40f687f100c6 0x3943d0416180c6) (w 0x10c404480e5810a 0x2260b087f70fba 0x7b61f98aa70069 0xfcc01a8aa70111)))) (q (q (q (w 0x1fdc2af83b90fea 0xa52044c7fd02c2 0xbc5f8432d8626 0x2c4143802f86c6) (w 0xa1e22685b1078a 0x67412380b50841 0x1a2c3278665128e 0x128c1b182ab01c6)) (q (w 0xb6c3e58dc70fe6 0x16c41e282871206 0x1fdc04480010fea 0x2c40b0844d0452) (w 0x2d604485ed0f6e 0x11ba071c5ed0111 0x2ac326836311fe 0x23f41e287cb1b8e))) (q (q (w 0x1e8407185b1162a 0x1fdc0b0844d016a 0x1fcc19187a08157 0x17b42d68b3908a2) (w 0x1fdc05587ef0a3e 0x22400087f502c2 0xe942f340ab8f6e 0x21ec33b88c50aaa)) (q (w 0xce421186c90d9a 0x1e843fb87f31bc6 0x82c3f787dd023a 0x2140b080890156) (w 0x2242f680ab02c2 0xb2c6308362816b 0x1fe430385e701c7 0x2a0c3b486cd0aaa))))) (q (q (q (q (w 0x110c3f984a31912 0x1fd433f85b10f42 0x34d43f7827b0002 0x22405580b50bda) (w 0x3222044c7f702c2 0x112c08140ab8a52 0x40e11b81d6816b 0x47628983f50495)) (q (w 0xb2c20f86c31a4d 0x22c4ee8a2b065e 0x1edc0c087cb0782 0xfe43d081090206) (w 0x4743f984ad0a26 0x1ff4044803509c6 0x298437641618002 0x1834276801b0303))) (q (q (w 0xad42ea85f70a7e 0x8a43ee81bd0556 0x1f2c6e387b704fa 0x2c41b581730d9e) (w 0x1ce43bb835302c2 0x92e04480010ffa 0x4dc143c61d0511 0xbec26f84ff0ace)) (q (w 0xf9c25684b7083e 0x159c14342fb9286 0xf9c65483bf0b36 0xdf6259856c850f) (w 0x4fc1de828f0f41 0xdf41438b8d0aca 0x29e438382fb0fe6 0x1b8c37588f90d52)))) (q (q (q (w 0x92c3f783e7018e 0x12343fa80010ffa 0x1d541fc84810916 0x31e23f87390eee) (w 0x1fcc09f84b71a1d 0x22412f80850f42 0x1fca147c4b107ce 0x32c3ee812f096e)) (q (w 0x31ec38287a11172 0x12c41a98089077a 0xa3c065c7b70aca 0x1fd4155831c851f) (w 0xb142dc8db50606 0x1fc422885d708fe 0xd5c21242fb818e 0x371c045819d09de))) (q (q (w 0x137c099898d01aa 0x9f4097839d0fe6 0x11443db802505f6 0x31c3f8808904be) (w 0xc4c5be40d586a6 0x12b43f98cd71512 0x1e8409f84df0942 0x181c1be8ca901aa)) (q (w 0x193c556894714f2 0x1c2438787110d52 0x11fc39c87770eaa 0x31c3f8828f07ce) (w 0x76c11e82b881ab 0x181c05e88e71352 0x8a409f863f0caa 0xdf41434133802e)))))) (q (q (q (q (q (w 0x1edc52881330dc2 0xf9c39c87770eaa 0x16dc0df87f88267 0x32643ee827b0f22) (w 0x4cc28a80850fe6 0xd4c04487a10046 0x35406387f1051e 0x4dc15583068267)) (q (w 0x181c14385d505ba 0x1ce43bb87550dc2 0x14fc114828f08fe 0x3541f387b714a2) (w 0x31c3f8813304be 0x1d5414341338112 0x4cc1be87390eee 0x1fc41f3828f01aa))) (q (q (w 0x22843f940d5818e 0x3b144ce816f0116 0x266c3458671185e 0x5c41c641338112) (w 0x1a2c3388c2f0b72 0xaac1988b0083b7 0x1d540ed8303047b 0x97c3db82290eee)) (q (w 0x76e04480c70fe2 0xf7c2b28a910735 0xb14114813303b6 0x97c13e87b70fba) (w 0x31c3f886d30bae 0xfcc58041338112 0x9dc6c884e31542 0x32643ee80890da6)))) (q (q (q (w 0x644010843f0fe6 0x39a0edc7a10112 0x76c3db8d35010a 0x3543f781330f42) (w 0x2c3a06ac0c70fe2 0x2eac14e40e7889a 0x14543db834318f6 0x2f1c3f984a30b5a)) (q (w 0x1fbc23f85cd0ba2 0x43fa85ed01ce 0x4ce04480c70fe2 0x29443db827b03ed) (w 0xa7c36d87dd151a 0xf9c044813f09be 0x1fbc09984510f42 0x2f1c3f984a301ce))) (q (q (w 0x17b42e685d10a7e 0x11fc04480010fea 0xc12099c0c70fe2 0x8cc16287cb16ba) (w 0xd427185a3046e 0x3ec07c87f507e6 0x1fc4044848501ea 0x97c07240f5818e)) (q (w 0x1eda072c7fd0112 0x1f7416280e5183e 0x3a8c11b82ab0f96 0xe841ca847f0baa) (w 0xfcc01a84e30b46 0x3d406a84830fea 0x1fc404481330ffa 0x76c17940fb818e))))) (q (q (q (q (w 0x39464c87b70fe6 0xd404484e308fe 0x3ec2e383310f42 0x1fd406387f1142a) (w 0x1ff407a80d50906 0x2a9c3ee40fb8266 0x1fd41f9803501f6 0x1ff407a80d50906)) (q (w 0x31e06387f10266 0x62c1348cb51145 0x9dc1178cd701ab 0x10242e4825081eb) (w 0x3d455180fb845e 0x3d604482771206 0x35613b822f01a9 0x3d604480f50886))) (q (q (w 0x20420c80fb0829 0x9dc07a8451162a 0x263404f814081eb 0x20401280d301ae) (w 0x9dc369825f08a2 0x3541d9832881a7 0x34c07a82770da6 0x102c55140d38112)) (q (w 0x34e04480f501a6 0x349c14780030d15 0x1ce43aa82c51932 0x1f741f3808909e6) (w 0x1b4c3f780038ffa 0x1e842f680d30112 0x41f087f481eb 0x1fcc07280c701f7)))) (q (q (q (w 0x3d43db8cdb0886 0x2243d080d30fba 0x1fcc07d800281eb 0x16c40fb84430f6e) (w 0x22436987ef01ea 0x1e8406987dd018e 0x32641f080d08007 0x2ec3138a2281a3)) (q (w 0x1b84355864f0c0e 0x1fbc00b8a7f0db2 0x8a406887f3087e 0x4fc3db80c70112) (w 0x34c07ac7dd0f42 0xe001828119b2 0xc12f836b023d 0x6f2001c08901a6))) (q (q (w 0xc3e58dc7047a 0x22412f87b70452 0x35d418a40d38fba 0x1ff42f681110ff2) (w 0x1edc00187cb01a6 0x3ee3f7808904be 0x39c2f680d30ff9 0x1442069c08901f6)) (q (w 0x5bc2aa853f17b6 0x2a3406483bd13a2 0x138c36c86db0c9e 0xf9c2568d9109ae) (w 0x22411485ed0ffa 0x1fbc3f987b7018e 0x2c5409786d30193 0x22412f80d304fa))))))) (q (q (q (q (q (q (w 0x76c3fe40d38006 0x239c3f780e70bda 0x195406987a10112 0x39c2f683b881f7) (w 0x31c0448a7f0fde 0x3ec37080d30f42 0xe0018dc70f6e 0x3d400181ed0fe9)) (q (w 0x1fe2001c0d30042 0x1f742db8195154e 0x7dc2f687fd01ca 0x1f7413d80030112) (w 0x31c04287f301a2 0xe00180d30f42 0x322069c6d71929 0x16cc14285ad0476))) (q (q (w 0xdd450b864a8193 0x171400d8ecf033a 0x1854125860f092e 0x2cc15a83130642) (w 0x8ec3bb8dc7037a 0xd427187b70452 0x1ff425685b90fea 0xc3f880c70bda)) (q (w 0xd4c04487390fe6 0x1ff42568cc30192 0x16cc2d682850bda 0xc3f887f30162) (w 0x230406987fc8193 0xc7c3fa83fd0002 0x114c3f783e71a56 0x1fc406387f30192)))) (q (q (q (w 0x14b410840c98006 0x9341c78785065e 0x138c18f85b90fea 0x1fc406387ef0a62) (w 0x1ff4127823b0006 0x22422585ad0bda 0xb441fa8b0081a7 0x16b42f687fd01a6)) (q (w 0x32606480890896 0x17b43fe8a4d1929 0xdac3f987ef07ce 0x3243e582e311c6) (w 0xc3f880c70112 0x87450d81b48193 0x181c69383090f6e 0x29fc36c86e10ce2))) (q (q (w 0x42422387ef0046 0x17b43fe82c5027e 0x96406385b30b5e 0x1f2a069c0c90f42) (w 0x349c3db828116ca 0x96400187f1058a 0x1b8430386d914e2 0x1e8406387ef14fe)) (q (w 0x19c6ba80ae81cb 0x39400085ed069e 0x1fbc53f86d914e2 0x1e8404480d3018e) (w 0x229a057c0030192 0x29c01081a10776 0x22405784470692 0x8606980c904b2))))) (q (q (q (q (w 0x31c01080d10fe5 0x2cfa010c0c90f42 0x1fc43f7831f018e 0x22401085130006) (w 0x31742b38398815f 0x2bc16c868b0e12 0x1ce43bb87550196 0x31c0a985150f6e)) (q (w 0x144c3f780030fe2 0x1fe2057c0890042 0x7a43f9854103b2 0x1ff400087f51a56) (w 0xf9c00187f1015e 0x22401085130fde 0x1e8409787f28043 0x256436b8b51192a))) (q (q (w 0xf9c1fe86bd1182 0x1fc40638089063e 0x2be01087dd0006 0x1fe2064cd750685) (w 0x2242f680c903fe 0x32e00187f1018e 0x32c3fe80af0f6d 0x65455140af8fde)) (q (w 0x843ee80af0197 0xeac06a40af8112 0x31c0588a1f0f96 0x843ee80030fe2) (w 0x1b3a068c089015e 0x2bfc06840d384fa 0x16cc2d784470bda 0x2bc06987a10a26)))) (q (q (q (w 0x117404480210fba 0x371c193834e81a3 0x117413b827b0f96 0x1f7405780d30f42) (w 0xc3f880890042 0xdcc3e540d181a2 0x219c08e822f0fe6 0x5843fe84e308ce)) (q (w 0x3443fa8001006a 0x1e8400187f1018e 0x843ee80af01a6 0x170c5e140038112) (w 0x3aa010c5610b16 0x167441f4089824a 0xa063c43b015f 0x1dc02f40d1966a))) (q (q (w 0x3ae0af86be81cb 0x16cc496827d0529 0x9d460440f58886 0x13f410284f681f7) (w 0xb946c28a2a8213 0x1ab40e7860b05d2 0x246a088c2351862 0x16ec00141338a2a)) (q (w 0x1ea403b880e8283 0x656566884e82c3 0x35ca0ecc5630c35 0x76e2f285e705da) (w 0xa62043c22f010d 0x145c4b541e994da 0x138c1198a9483ef 0x84653f880a83ff)))))) (q (q (q (q (q (w 0x8646b283cf0a79 0x2cb40a881cf05d2 0x2a9a051c2350146 0x35c131415187e6) (w 0x34e206bc28308a2 0xb40a04219855a 0x8f61e98850843b 0x167c13481eb18e1)) (q (w 0x4cc0c2827b12d6 0x2bfc14f413397c2 0x9f40db424b9042 0x29fc03589c6836f) (w 0x22b453c80bd16a2 0x5c09f83e70c7a 0x18603086da849b 0x98e36389b70f51))) (q (q (w 0xa3e428817b109d 0x91413d8237145d 0xa76126870e848b 0x4cc4b5820d0f21) (w 0x24c04788428267 0x83617482a08127 0xcec06082150a15 0x2be42c440c18542)) (q (w 0x14ec1e88390842b 0x2c1c00142b98a6e 0x10e42508a3885a3 0x105403580b90116) (w 0x256431f86db0652 0xcbc1f3835f0d5e 0xfc4221880b002e 0x2a2205cc7c70f62)))) (q (q (q (w 0xfc422182e3862e 0x2e423f8d0a85db 0x18fc49a40b985da 0xd7437a86af00d6) (w 0x202c3d88313075e 0x126c66b42f3865e 0x1ec4405801705e6 0x110c17180b90f8e)) (q (w 0x147c07a40b987e2 0x219c01a40f58172 0xfc407a82e3846e 0xfc417140f58172) (w 0x18fc4c740b98172 0x22c171c35d0d5e 0x3d418980b90536 0x202c3d88017065e))) (q (q (w 0x1b6449d40b98f8e 0x128409f898f0d56 0x2e421d8a890116 0x1ec400b844307e2) (w 0x2de205cc7c71016 0x317403282030786 0x2f40898a231a4e 0x1c240ae8139131e)) (q (w 0x230431f86550c0e 0x1a9c3578aad11f2 0xf9c6578c7b16a2 0x5c3cb87490eca) (w 0x1ec409f88171016 0x30a00bc0b90f8e 0x152c010882f1cea 0x2a3436b8c5d03de))))) (q (q (q (q (w 0x1d243b286bd1182 0xfe465787c70f2e 0x37ca05cc80b02a6 0x3d614c806303fe) (w 0xfe465780b907f9 0x2e407a81188173 0x290a05cc3f9006a 0x86207ac4e307e2)) (q (w 0x57c07a8003058a 0x8a401a81210fb6 0x296c5bb40f58f8e 0x20bc089c17502be) (w 0x112c3e3822901ea 0x205c09087db07e2 0x1fb401280170172 0x3d4097831081eb))) (q (q (w 0x5e00b80b9102e 0x2e6271896101a1 0xd34305860302ed 0x9a404f8d6313be) (w 0x2e42d0818b0696 0x35c228827d002e 0x6dc28f8035004a 0x155419789de813f)) (q (w 0x2a344ac8c5d1532 0x205c65783fd0d7a 0x2e604f87c71016 0x1f6a068c04d1be5) (w 0x1c24383826f0376 0x34207ac81714a2 0xa6407a853f0656 0x1f1c05c847f0232)))) (q (q (q (w 0x27c1f3803504fa 0x4c441740b99016 0x5c40580b901a3 0x205a04fc09f102e) (w 0x107451c40b981a2 0x256436b89c91532 0x1adc35e88c110aa 0xcd407940d187fa)) (q (w 0x2a640f78c5d02e2 0x1a2435387070456 0x1e5c3a487650cde 0x7ba079c80b0f8e) (w 0x19c4546868b05ce 0x1ec03289c90ce6 0x5740d886150c5a 0x123407988f91182))) (q (q (w 0x8ec068847f0916 0xa6400182c51be6 0xf9c6578d2b1052 0x20843e387970e92) (w 0x27c3f680b11016 0x7a2032c817002e 0xf5203dc4e30472 0x11fc4eb82f50aaa)) (q (w 0xaac034870881e7 0x1a62aa833b18ba 0x1a434c835919e1 0x20a40798239039e) (w 0x57c59a800300f6 0x5c410880b09c6 0x47c3ed87c708a2 0x1a601a809f00ca))))))))) (q (q (q (q (q (q (q (q (w 0x5d40898bbb0681 0x20841148069105e 0x1f1c22880171016 0x1fb4032811f0fb6) (w 0x2eec1264065813e 0x1a64738c7b0ca6 0x202c3e3829d03dd 0x202c0af806880f7)) (q (w 0x86c3e380650f62 0x13204fc0650476 0x1ec23a853f1762 0x31ec2508bbb0926) (w 0x3c2026c80b0f8e 0x2bfc02680b901aa 0x1f1c016803518f6 0x1ec440580171042))) (q (q (w 0x5e04f87db00ca 0x228c68880a50395 0x11c57483f10326 0x11e13b802d006a) (w 0x13601681270005 0x12d463a81071d0d 0x1b844a38607190e 0x1dd40fe40658db2)) (q (w 0x31d419e808f0126 0x193c4a38a09190e 0x349c15789a880f7 0x2e641ef807b0d16) (w 0x4fc032813b09be 0xfcc5dd87b11052 0x1d942d8804d03e6 0x20bc00b87970e92)))) (q (q (q (w 0xb4001882104ee 0x2ba408787c70452 0x5c01680350006 0x25046044047808e) (w 0xa0c03182f10102 0x13401682d0809b 0xb143388292809b 0x1343d8802d08b2)) (q (w 0x8cc00b87c7008e 0x5c1b58164808f 0x11c1b580d5008e 0xdac1d5404d802e) (w 0x11e00b8047009a 0x13657f81191be1 0xab4111868b1655 0x1ec402682990006))) (q (q (w 0x2d9c0738b63009b 0x1343ed407b8fb6 0x193430e815a809b 0x28441b880dd05aa) (w 0x8a43cb87490eca 0x23dc611408f8f8e 0xbf406f81710127 0xf941ef808f056a)) (q (w 0x1b644cd84db136a 0x57c3a487650d16 0x23e66187c70452 0x21941fe86b91829) (w 0x330c0478a710cca 0xa644148aff0232 0x2c406987ed1be6 0x1d243b28821009a))))) (q (q (q (q (w 0x1f1c00b83530f2e 0x13640b80470fb6 0x4a444a8ab70005 0x193421e88ff02f6) (w 0x5bc3c08c230142 0x4742868575034e 0x1341a484471222 0x1f1c00b851302be)) (q (w 0xd427180470fb6 0xe8c2838374809b 0x1ab429b832502ae 0x3042e38d1b0f12) (w 0x144c59a8003039e 0x138c3e3804700f6 0x1342d08017006a 0x44442f820c809b))) (q (q (w 0x78444a407b839e 0x19f403d8003055a 0x134069818b0f62 0x11c3ed87c70b42) (w 0xd427180170a26 0x2cd45238002809b 0x1360238035009a 0x23e453c80211495)) (q (w 0x65c112864d0ca6 0x2b5c0ba888b0642 0x1e5c3a487650fda 0x1f1c11487db02be) (w 0x31d44b3809c80f7 0x23044a18a7910ca 0x674326864b0ca6 0x17dc317860d0036)))) (q (q (q (w 0x8a40af854d0512 0xad44678eea811f 0x23c52586e70dd6 0x2bfc0598cc30642) (w 0x96413e80a31042 0x37cc17c842d00f6 0x1e5c3a48765006a 0x1f6c0af801706a6)) (q (w 0x205c41787c7008e 0x13403181191052 0x44c0a887ec80f7 0x167475e408f87e6) (w 0x17542a8816d154e 0x1ac20c409f846a 0xaac68d8247064a 0x27c204fc44d013e))) (q (q (w 0x275c2e480a1838e 0x1fb41b7809f093a 0x22540b781750006 0x57c32a866b1846) (w 0x113401a8229011e 0x134417807b002e 0x27e3e380470fb6 0x28205cc0471669)) (q (w 0x28624e89d70582 0x73c42e82010429 0x10443c482c30b3a 0x28611a80a10baa) (w 0x44c2aa859d15f9 0xc05087ed1476 0x13bc29f83130172 0x27c37686f91496)))))) (q (q (q (q (q (w 0x57c01a8229011e 0x20bc3e380470fb6 0x5c03d844d009a 0x11e27382b8802f) (w 0x13630a860f0199 0xe1a03dced50b99 0x129426b408f8952 0x40c031409f87be)) (q (w 0xd42498001002e 0x14340b7822a8173 0x21544ac8a99065e 0x202c1fe86b70d7a) (w 0x1fb423f8453195e 0xd427188170172 0x14540b482990ffa 0x306000801700c6))) (q (q (w 0x5c5ba80c30319 0x11fc16287b1102e 0x5a414c87fd0172 0x304000801700c6) (w 0x1d1c42140b98926 0x223c57f40c18ec6 0x1ff401a893b0942 0x1b54343813f1322)) (q (w 0x11344b1880b11e6 0x1ec43f683f90886 0x46410840c3905e 0x4fc0a487fd0532) (w 0x3363d8881700ee 0x18c06ec11914fd 0x1c406687ed1546 0x1c63d8880b0476)))) (q (q (q (w 0x37403181a90421 0x202c40b80170f62 0xc34271871e819b 0x5c0318515006a) (w 0x20a408c89f481bb 0x334225882101ba 0x1b62066c7db1016 0x202c22a807104de)) (q (w 0x32a44ac835a80e3 0x89c2458673189e 0xc0c50080d10456 0x2c744c8816f124e) (w 0xab45b08caf0fda 0xa6418687fd154e 0xf9c27189b51052 0x1e5c07b80350a2a))) (q (q (w 0x5c0c887490eca 0x1b64410880b102e 0x1c4225820f0d16 0x46465783fc80e3) (w 0x29c43ed881701ba 0x24403880cd0db2 0x128449d4071802e 0x1c40748034819b)) (q (w 0x3224294893a81a3 0x34406ec82915fe 0x202c1fc89630886 0x1ec409f882f089a) (w 0x372068c07108a2 0x202c417813f02a2 0x110c1fc8963089a 0x3443ed80c3006a))))) (q (q (q (q (w 0x30e03884510f62 0x1144011828113f5 0x30c28a8071089a 0x29e406640d1802e) (w 0x36433a87371a82 0x5bc04a824b04c2 0x110c3c88d550fda 0x145401183f912c6)) (q (w 0x11443d880d1027e 0x1c4226880b07ce 0x30c00b8035037e 0x1fb4331824a812b) (w 0xf9c04a85a904f6 0x202c2218017006a 0x11443d8813f089a 0xf9c1f7407180e2))) (q (q (w 0x464048880b195e 0x5c0c8881702d2 0x21400b409580e2 0x15841ee40c3812a) (w 0x4dc09f86c90ac6 0x2bfc06e8c891502 0xf9c3b287971052 0x180a066c8210672)) (q (w 0x2ec423a8e4315da 0x33405c83f315ee 0x5c0c880911016 0x20bc04a803500e2) (w 0x2ec415240b98186 0x202c1f3824b15ee 0x2143f6813f0122 0x97c1168cdb0f62)))) (q (q (q (w 0x5c03880950172 0x138c6b18510802f 0x1abc303830080e3 0x4ac038832f06be) (w 0x344445182ab0596 0x15402b805b13aa 0x26fc3bf407180b2 0x18fc05e87670102)) (q (w 0x15c35386af1182 0x2f2048c06b00aa 0x15543b38595116e 0xcbc3bf8511023e) (w 0x7541af831f09d2 0x15c02d806b0122 0x1c4271805900aa 0x1dfa048c77b02b2))) (q (q (w 0x1dec0ea831f005e 0x2ec12d8300812b 0x254357863f0c0e 0x94c14185a70ece) (w 0x16402a80570122 0x1dec0ac80710ee6 0x1c615582330a26 0x95204ac5bb002d)) (q (w 0x1c411981590122 0x16402a819b16de 0x1c63c985130322 0xcbc288855517ad) (w 0x193c456870906be 0x15402d80710ca6 0x1e4c289877b09c6 0x2c342ec801680e3))))))) (q (q (q (q (q (q (w 0x2462f6830917ae 0x1dfc02c8057005e 0x1a3438481d5063e 0x194432788ad14f2) (w 0x1c40b7819b0ca6 0x144c3bd805900aa 0x2441b740718f26 0xc7c3bf88950eee)) (q (w 0x29e4346870903aa 0x194432788ff115a 0x1dbc0a7864d0ca6 0x64402c805700e2) (w 0x1c63c985130ef6 0x66a048c9d50ee5 0x2da018cbd70062 0x1754284853510c2))) (q (q (w 0xaac29f855507aa 0x22a42cd8bd70eee 0x23fc3468709112a 0x53c32686510c9e) (w 0x64402c805b0ede 0x3a9205bc07109c6 0x129c16984dd1792 0x173c23f85ed002e)) (q (w 0x1ddc02b805b0baa 0xb3404840b9805a 0x181c5b7830902b2 0x166c38487110c9e) (w 0x15c02d80b90a7e 0x246016877700b2 0x1a343278a8d0061 0x138c02c80550d16)))) (q (q (q (w 0x2441b2403180e2 0xc2445482d30556 0x2dc01687770062 0xc63c9805900ae) (w 0xd2038c2ab1151 0xc22018c7930062 0x1540d140919536 0xac018874b00b2)) (q (w 0xfc0148041004e 0xcb475640b7807a 0x16ec3bb40b983aa 0x6440a780c3805a) (w 0x157c5eb87090c9e 0x9c01580310e96 0xf401f80290082 0x16c24084e0819b))) (q (q (w 0x240c0a740d180ae 0x1dcc068877f089a 0x193c5048a791476 0x6445eb87090e1e) (w 0x9c01580310e96 0xf401f80290082 0x3343cb85ed06ca 0x1dbc1558edc81a3)) (q (w 0x17b402c802f06c6 0x155442782cb006a 0x366066879701a2 0x14fc153888514ad) (w 0x3643bf84810d0a 0x155401a88510942 0x16402b805b01a2 0x1e5c2f6800106ca))))) (q (q (q (q (w 0x120407240d1819a 0x36602a80570efe 0xa6c357808b0119 0xc8c3c184430172) (w 0x1d2c02a80570ece 0x104013802b0062 0x1dec01e803f0052 0x128459940b981a2)) (q (w 0x1b6c05b84df0ee6 0x16c35789590caa 0x17b43cb40dd80ae 0x2fc3b985b11836) (w 0xcbc686843b11aa 0x3740ea835f0626 0x1d2c02a805b07e2 0x104013802b0062))) (q (q (w 0x1dec01e803f0052 0x3ab205fc45101a2 0x1d2c05f87830492 0x104013802b0062) (w 0x1dec01e803f0052 0x2e63b780b901a2 0xd2012c02501ad 0x1bd403880831346)) (q (w 0xd54126847f0d1e 0x1d9c191878307e2 0x1d2c0c880b9004a 0x104013802b0062) (w 0x1dec01e803f0052 0x3341b2402581a2 0xb45804025804a 0x193c05b877280e3)))) (q (q (q (w 0x1e0c3b386d9016a 0x120417083551d5e 0x943bf80630f0e 0x1d2c0c880d10ef6) (w 0x104013802b0062 0x1e4c01e803f0052 0xc60b38032804b 0x246c1978517132d)) (q (w 0x1e2c0c284e30a22 0x16c2ac855f0f1e 0x1554012876b00aa 0x1b6c5568a8d17ae) (w 0x12b41b240338db2 0x128c58640b78946 0x2fe2e087768173 0xa7a066c59d1639))) (q (q (w 0x1dcc59c8783016e 0x1d9c3b7827b01b2 0x17b415889e10b5e 0x15c02d879706ca) (w 0x943b587930a2a 0x2140aa877e81a3 0x1aac3388cff0f06 0x1dcc16c83090d16)) (q (w 0xa1413d876f0ece 0x16402a80570502 0x344012876b0f26 0x7545a180bc80b3) (w 0x1dec3b3831f00ee 0x15402b84f9049e 0x156012876b0f26 0xcbc16c80c50ee5)))))) (q (q (q (q (q (w 0x294c20f8ea50116 0x1b6437089470c0e 0x1543c180b709be 0x1454068805700b6) (w 0x943b5879300b2 0x3264099877280ab 0x1b4c3b387830046 0x1e4c28a825f010a)) (q (w 0x8e06880250ed6 0x16401180550efd 0x8c061876e8047 0x5e2011c0d10f26) (w 0xac012805b0902 0x1daa02ac31f0052 0x15e3c9802509f2 0x1e1c02b80550ef5))) (q (q (w 0x8c3c9877f00c6 0x1e4c012876b010a 0x18c06c878680ab 0xa143b78767010a) (w 0x943b580550502 0x26d202ac0230f26 0x1e0c02d84811982 0x18c3c380550efe)) (q (w 0x5aa02bc7930046 0x1b643bd894714d6 0xa1405b89b505c2 0x8ec02b80770ece) (w 0x1e0c012876b00b6 0x9c015874b00aa 0xf401f80290082 0x8c03187870efe)))) (q (q (q (w 0xb405f40578f26 0x18c3c380570ede 0x2e202bc7930046 0x17b4105877b0156) (w 0x943b585b90f2e 0xac011874b0f26 0xfc0148041004e 0x15c02a8783007a)) (q (w 0x2c340198772804f 0x9c05b83651932 0x3aaa014c0550f06 0xcc403f8d1b0b8e) (w 0x198c01487670792 0x15c0138787006a 0x8c3c980250ed6 0x1400686128047))) (q (q (w 0x2f2c00e40258046 0x75a00ec023000a 0x8f41474027846a 0x14542b984e30a12) (w 0xae1778ab28053 0x1d3a019c187101d 0x4c213403d8332 0x1d5201fc4ad001e)) (q (w 0x17b43b2802d0b76 0x2a643ab40418ea2 0x21413d875909f2 0x664617874f0ea6) (w 0x1be445686550cee 0x1d94020891d0dee 0x4400680130bda 0x1063b186930eb6))))) (q (q (q (q (w 0x98202ac2790725 0x236c0224057801e 0x15a022ca5904ee 0x1d5a02bc6770022) (w 0x111c0ac87591136 0x9dc481804511b6 0x1a4c3ad80570ea6 0x1bc447c86f90082)) (q (w 0x1163b187511d32 0x4c46d8b7b0eb1 0x1d6c3b18041001a 0x9ec1d640578d26) (w 0x2ad402b875680b3 0x104349875b00b2 0x19dc37b88ad0ec6 0x11401e8e990df2))) (q (q (w 0x3474c86f90caa 0x8b401e40418022 0x17b42dc8764807b 0x2c4404686ae808b) (w 0x34007874d027e 0x1d7401a84e3023a 0x116020875f008a 0x1d3c51188f504c1)) (q (w 0x114097824f0ea6 0x1d7c008800d001e 0x14542da40458082 0x15c075874e80af) (w 0x112c52c87530ea2 0x44006800f025e 0x15e020875f008a 0x2ce43a987b30eb1)))) (q (q (q (w 0x14540298aa30ea2 0x44006800f00ce 0x1d34020875f008a 0x934329405380ae) (w 0x4400683f11446 0x1d7c0228b670eae 0x1d34029874f0082 0xc7c171405380ae)) (q (w 0x15c3a680530eb2 0x4c0228b670eae 0x1043af800d001e 0x1d742518bb4808b) (w 0x1d6c00780130002 0x2ed2029c353008a 0xd4c0078013095a 0x1143ad80530eca))) (q (q (w 0x15e4c7874c80a7 0x144c006800f036e 0x1043af80530eae 0x114c01e40598c6a) (w 0x340078c6b0e9a 0x1d5c020875f0022 0x1d6431a864b00a6 0xdac02b403d80b2)) (q (w 0x34007803d0ea2 0x1043af80530eae 0x19745e9400d8c6a 0x343a982610cea) (w 0x1143ad8011001e 0x11401f875a801b 0x109a008c00d1286 0x1d94000875d0946)))))))) (q (q (q (q (q (w 0x1d6c00780130022 0x1d8c0068943008a 0x3e2248436801b 0x4628b84e30709) (w 0x4e29e83cf03c5 0xf635683a7008d 0x184201fc141002d 0x8c2fb40418046)) (q (w 0x11e0118614808b 0x14e011800d0c39 0x15e00680230c41 0x16600680231081) (w 0x2ee202dc00d0be1 0x8c3b64063801a 0x8c0068bea80ff 0x8c0068a40811b))) (q (q (w 0x8c00682de816f 0x2f601189648173 0x2fe00680231951 0x25e0068023012d) (w 0x30e011800d139d 0x56a062c0230411 0x341e340d18046 0x8c00682fe81af)) (q (w 0x376011839681b3 0x37e0068023077d 0x10a072c02302c5 0x3052021c00d0046) (w 0xf2a073c00d0046 0x15c2074c00d0046 0xa22075c023001a 0x3415740f18046)))) (q (q (q (w 0x3d601181dc81e7 0x3de011800d0731 0x41e0068023050d 0x43e006802303b1) (w 0x36011800d0041 0x132010c02300c9 0x8c060404d8046 0x19602980408047)) (q (w 0x226c27581df01c9 0x16e400b40c1863e 0x44e15b87b881cb 0x367c2518001104d) (w 0xc945e04119903e 0x47e2278418823b 0xc2090c137017d 0x342475c40318b42))) (q (q (w 0x137a093c08104fe 0x37842f44129888a 0x2462095c1af05ca 0x35da097c2eb0e86) (w 0x8bc07d413184fe 0x4ce1f88bbe81f7 0x2044eb85c90261 0x4e657982f68263)) (q (w 0x15542af884f002d 0x5260ba83408277 0x1bd40358ea10535 0xebc5d482ec829f) (w 0x55611b8cb682a3 0x27d209cce830271 0x79c15c40ab8156 0x173c08689bd0592))))) (q (q (q (w 0x15544d0410d8b9a 0x206409588030616 0xa441180850416 0x1b720abc827006a) (w 0x4ac401830b0aaa 0x1ea46138ac51032 0x208c0ab880f16ea 0xab460f87bf0052)) (q (w 0x209c01a80510fa6 0x1ea411f88028257 0xf643df867f0416 0x26f427182a71046) (w 0x17342e7810d08fe 0xb341b4812b0a7e 0x2c040018017055a 0xd412c80510fa6))) (w 0x10d904e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089179),(1,16711630906),(3,1148547111421706427),(6,871543339370256148901518475268),(7,8191322758109136994457),(8,1058472919515340958),(9,8781708649257959637162),(11,17047691390),(12,145138219417609),(13,145140366901257),(14,2804229382568962916361),(16,874016800933032817801094701060),(17,9149936377617843470354),(18,23576857594774246886965257),(19,9187537021625932636329),(20,1148554809949610153),(21,1148547110213738655),(22,16711639221),(23,140753260683445),(24,959382731254735001),(25,65894279399216044990759002),(26,2040042),(28,8043600141094574809113),(29,13691617436),(30,8707921670214006562986),(31,17047691450),(32,1747438439814627332),(33,6936836650512719359804432774742020),(34,1769956437951479812),(35,1783467236833591300),(36,1148520721666203814),(38,6003781431329154074499360443531268),(40,17181794485),(41,213860246470686),(42,118209782292633),(43,217708537167902),(44,215509513912350),(45,213859440934916),(46,1121517817478733993),(47,3394583733124747919368),(48,194071050715177),(49,2988579729715075710980),(50,23576857594774246886965252),(51,1153058409308135593),(52,9371905296300008308761),(56,136903828873343),(57,1261037034668236822),(61,140753260740795),(62,846777347407585433),(63,31133049908326391034822660),(66,136903627808937),(67,1121499673590669460),(68,119857237680279),(70,1752070684584370198),(71,193520154091551),(72,202864056467488),(73,279253416218509348),(74,17047691323),(75,8539208913156592195613004023537668),(78,10256632915856673923090),(79,193520221249615),(80,2832515905818500375082436278883371339287527592),(81,71032324907637500909379737),(83,574469468155680921612702646408),(84,1153061707239088311),(85,463921345261658185),(86,9408897950512796254391),(87,1044962121304555689),(89,50583239688228),(90,75263565325835445680275609),(91,61151709111480498380345794729420767260),(92,1765453939111059511),(94,6896781920933711382196289064345604),(95,2878034376010418585604),(96,881439000449091457164775751684),(97,3210116307232938467332),(98,127242578785220564174970884),(99,70126220906306276246757526),(100,1153061708111863994),(101,136904701305001),(102,8560329699377060315302),(103,77682892826165798889537686),(104,64473561576999749321982063056982835204),(105,1121523314298642585),(106,9187518997881305866392),(107,8518926503552940556715355822850052),(108,1039908020453158741561554862084),(109,5152348603289970918692665712615593),(110,886396200772389714499414933508),(111,911157117252113673832617967620),(113,11807069257885631897625),(114,17047691355),(115,3136257265096047345668),(116,871606506408332724689378213892),(117,38085258972482823352860702),(120,213312570884100),(121,364826208527409156),(122,1769956439092584452),(123,7464719039345298485862204029870084),(125,959370087005331609),(129,1121525515335164073),(130,495455336665579552),(131,911162255186847036006610468868),(132,196819494158383),(134,1153041363857260599),(135,215511728971806),(136,1062978720179380407),(137,175926021627933),(138,1148554807667499177),(140,16644751455),(141,71636714043979869497786549),(142,990910129817362633),(143,8117526769666905809044),(144,2878034376010619912196),(145,176481616232533),(147,8117526769665899307161),(148,4058770136658272976928),(151,631414104503711368321770504344),(152,9482621866514494857369),(153,990910129816936596),(154,1585336893997047833),(156,72241988727621666817368238),(157,136901949251687),(160,16711630975),(161,10805805208),(164,3800452665382795665449),(165,1720444883556876350),(167,5679691252683384001706771167313945),(168,616564567647541200659907264664),(169,50583239729197),(170,963871487609323672),(176,8043735262827290992661),(185,136902687924377),(192,1607811458002092040),(193,495452588758982697),(195,65893098681462652041642069),(196,855784546662342809),(199,1035932929870856359),(202,77380661416314626785337417),(207,1121523864993865881),(210,1044962121505898662),(213,4058747597217511841828),(214,1153041365602893980),(219,1121523864859762841),(220,122609909481623),(222,4685743240939995267108),(224,4685936916067085000744),(225,50583239729177),(228,1531274456545337369),(230,1058448729051619482),(232,812112847091835652280317968417),(237,1153061708313059515),(240,169878573359129),(241,8781708649257623994538),(246,136903896244407),(248,1017933376916193458),(250,8671010170416655884454),(251,69822882502625414641688712),(252,846776247694745748),(253,9187446938639141363892),(256,1062978718837366954),(259,196819494035503),(261,1153058408100339881),(270,16711590015),(271,139651869827254),(272,77078207870841217761058841),(287,414371302053740569),(288,981884782848458815),(289,229254349103172),(290,77078208523943437877567657),(295,1121523315238051993),(303,1121523315103834265),(305,106393515883901732067721306),(306,15532622428658716827673),(328,170431214968879),(330,7969961830873554124952),(331,75264118741675603815481496),(332,136903896236219),(337,8043744286523381202967),(339,1153051261610393804),(340,9445881512302566924471),(344,1153058409308037273),(345,1387141124380139545),(349,767597786244087417351451631675),(350,112162871140533),(355,93700237504241868183363625),(359,1121523315238314167),(363,103366643785882),(365,1153061708111732919),(370,13825851550),(372,113262516986039),(391,1917114),(394,1153061708111864022),(397,128657491222618),(416,463922444504735782),(419,119859250716762),(426,463921344053321753),(433,140753260683452),(435,1121514518205505662),(438,187472907149337),(439,140753260683451),(443,129207449067731),(444,614087780394927324580592025752),(445,9408911461311208480951),(447,11364176226488867577909),(448,140203773485214),(449,60480387719209),(452,1148547663124029642),(461,210015244378174),(463,23891517517),(465,1712331),(472,74961518342876125981769876),(474,69825901289545),(480,3468379745757778092054),(492,9445881440272810156073),(519,1333094629981364262),(534,409874298891960345),(555,129205234262170),(566,1148521271623344298),(579,1531273906789916740),(620,7859159751647963676825),(636,1121514518205628585),(695,1720444883556876335),(711,175925551816736),(768,28253716516),(769,130857655943355),(770,22885007428),(771,3547457),(773,127007486206135),(775,3252489),(789,129757137559733),(791,3186967),(793,20669964333),(798,3514649),(799,3547417),(807,3449129),(808,3481897),(810,3547433),(818,3449141),(821,3547445),(824,3449143),(827,3547447),(831,1153058408100077721),(840,463921344993206345),(842,195720317870121),(845,3800299527601094262825),(849,17181671533),(852,3449189),(853,3449113),(854,129758144315579),(867,981904030073307208),(882,1044962122311262411),(887,188572553052192),(889,68310950437828386891301030),(896,74962182506741867878875302),(905,8043600154838470156311),(907,103366442524820),(909,423386197419933718),(912,23891124260),(913,1148544913539522743),(970,391845606865575961),(972,8560262144282467025032),(990,129207314849979),(1061,15906726044),(1063,140204444598462),(1064,140204444598494),(1066,3383607),(1071,130307900022971),(1074,1531274456545533971),(1075,129208120131762),(1082,1396163717401862169),(1086,2941239),(1090,17181548747),(1101,195718774595620),(1114,463922444504834121),(1116,3383679),(1117,2924853),(1120,3416405),(1121,414377899861647401),(1125,2924885),(1127,3514709),(1128,229251731496980),(1129,1153061708111470767),(1133,1153058408234655928),(1138,104466155479194),(1142,2629929),(1145,15237474523479364001817),(1148,3416421),(1151,3416373),(1152,1153058407294869673),(1154,187473041522761),(1156,3394583759515912765460),(1164,1148521271623344282),(1175,382846104058011673),(1179,170435509993527),(1182,1612349146651091017),(1185,3383639),(1187,3449175),(1191,1481740908562669641),(1200,124258908332215),(1204,1477237308465422404),(1206,116558635663509),(1210,59379802611785),(1212,1387155418501259289),(1213,1540287703718486089),(1215,1531274456545533977),(1225,1441185969578876953),(1229,175925551824927),(1230,170430141227039),(1232,495455339551580233),(1233,129207381754012),(1234,175924880646176),(1237,169328347684884),(1242,1585317102452645968),(1246,112712626946228),(1248,195720318197837),(1254,382846104527872041),(1259,14832804012),(1260,102816485245076),(1261,486439342995439636),(1264,1153058409375244457),(1274,1585317652476911689),(1275,202317522370601),(1284,3449191),(1287,1540282755446136857),(1288,414377898989232148),(1295,423388948212391961),(1298,423388948346626073),(1301,127006345191574),(1302,3468402264857574424644),(1303,8523251547150365376681),(1308,193520355475529),(1310,130857655845051),(1311,1387155418031357977),(1315,15772303547),(1320,202317387923497),(1326,140754602672239),(1329,111232982473814757773639728),(1336,3449173),(1340,3514721),(1343,193520221102105),(1344,495452590168531014),(1348,1121518367436087494),(1350,3481969),(1356,180325611806790),(1358,1531274456545697812),(1363,15772303543),(1366,3449161),(1367,1121515067961442473),(1368,104466155479210),(1369,129205368488123),(1371,129205368479898),(1375,1044962122310475847),(1380,8670825501939333480623),(1383,170431751839791),(1384,1058450378587521197),(1385,140753260478620),(1389,1071985919434211494),(1396,15772303541),(1401,139654017630367),(1406,1071986469458690235),(1407,139652608213087),(1408,14631256191),(1410,22817710157),(1412,1153058409375260825),(1413,463903750927867945),(1417,1153058407294886041),(1418,1153058408100192409),(1420,70125556787483129102762137),(1429,175925887311897),(1434,139650057699387),(1436,1153058409375523029),(1437,186923084324937),(1438,414377898519330841),(1443,15906439365),(1446,1603328201755893801),(1447,24696963149),(1457,1153058409308299417),(1460,1603340846676647972),(1477,1387141674135920659),(1484,193520355352608),(1489,1531274456545533981),(1499,2810185),(1501,139652272644191),(1510,175926021586969),(1516,117661368910023),(1521,170427993677846),(1534,13691756725),(1540,7859159753297432559769),(1542,23891189805),(1553,162730472685604),(1555,1153058408234295449),(1563,1657495094422855727),(1570,1585314902892421152),(1573,1121523315305283753),(1574,1144045709810909342),(1576,169328347815956),(1579,1441321209710420013),(1587,175925887361063),(1589,1261054628464893974),(1590,495455339551318057),(1592,12819243180),(1594,188022595969046),(1599,9408807852129016660127),(1604,1540287703517159497),(1606,10330568524683647590420),(1612,69824827285529),(1613,1148547113099509926),(1621,9408839380075791401135),(1633,51682751193117),(1642,981896880899457179),(1648,1153058407294886057),(1655,60480387981385),(1656,1071985919098437788),(1677,13691756731),(1682,846777897163571369),(1683,175926021529625),(1690,1121513418693992617),(1692,279256165802967076),(1700,140203236450487),(1703,8781690628810659405990),(1705,1148547112495603902),(1719,140201558532279),(1721,140202699579566),(1722,1153061708111864023),(1724,8117535783464170070169),(1726,1148547113099706558),(1735,140201558532283),(1737,2924865),(1752,238048428498969),(1761,6936791021115222990996),(1764,828762948898160788),(1768,17047683258),(1771,918837140468826260),(1778,995395035397914781),(1801,67405510600343111440179366),(1810,1071986469458526366),(1824,69825901027369),(1839,846777347407683748),(1871,1612358492499599401),(1873,129757137698997),(1886,8670987630975558926500),(1907,1261055728110739476),(1925,846777347407716521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2108575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5c5b183d91045 0x57c4e681bd1006 0x18c528412b8452 0x181c383899b186e) (w 0x1b8c37688f910aa 0xadc2e7853f09da 0x1ea409582ab056a 0x1efc0af8229167a)) (q (w 0xdbc23f880f00ba 0x1f4c3a0810d00f6 0x436413803500a2 0x65425081390bc9) (w 0x1ea45898803116a 0x1443e987410186 0xb6c40c88d30006 0x2c0400b80c91046))) (q (q (w 0x209c01a810d0fca 0x4ae377897a8187 0x234c2f281390bd1 0x1efc0f0837e8273) (w 0xf9c0954157855a 0x12840ab820b1006 0x2c543d4813f0272 0x206441180c3101e)) (q (w 0xc00b82db0192 0xd402887d31602 0x30e413810d0fca 0x1ea458988c31005) (w 0x1743df815f167a 0x1ec1b7847f101e 0x1f4c08687e50186 0x146413803500a2)))) (q (q (q (w 0x163c270811300c5 0x9ec09f87e50482 0x1d041b384f9026a 0x21d417e89788187) (w 0x61a064c077191a 0x1f9467085ed15fe 0x314406188190192 0x18fc33586070dae)) (q (w 0x1adc36088c110aa 0x1dc11d80b112fe 0x200c1b68a9c8187 0xd2061c0770186) (w 0x56439040298052 0x1d43f28dc901ba 0x2c1418c806b00de 0x1d041fe83ff141e))) (q (q (w 0x28244a38a710d52 0x1f9405c823e8193 0x95c6e480450556 0x1d419b854b0a9a) (w 0x2a64275815900d6 0x200c18f889b153a 0x2ab4064881909f2 0xa043a086a914e2)) (q (w 0x30c3e9802d0006 0x13e451c88028173 0x1b6406187d30502 0x25205cc8230172) (w 0x1a4440189010bda 0xb400180b91032 0x2e641180c30fa6 0x1a4457f81151005))))) (q (q (q (q (w 0x208c06187d30836 0x1aa406040c98172 0x33bc36c80750a96 0x1d0409f8a7f1212) (w 0x21442aa83e7063e 0x200c05c84a10322 0xa04064881909f2 0xc04a80c30fa6)) (q (w 0x1d606187d3005a 0x111c06d80391031 0x17b400b81c31006 0xa0403a80671896) (w 0x19e06187d3005a 0x309c41186911031 0x1ea40b988030562 0x2bfc482407580ce))) (q (q (w 0x704411824f07fa 0xc7c03a85ed002e 0x1ea40c881731006 0xbc01a406780ce) (w 0x2e6033880f00eb 0x2e401685ed007d 0x200c3638aae807f 0x209401380028173)) (q (w 0xed42db85bb1046 0x32643f2827b0172 0x208a061c067101e 0xa1412f80b9076a) (w 0x206400b80c30f52 0x19c40780850bda 0x98403680428187 0x994773899d17c6)))) (q (q (q (w 0x1b643558671128e 0x9ec3f282a314fe 0x1d0459c85af1032 0x1ea401f87d30322) (w 0x30c10588030cfe 0x213a021c067101e 0x24f42aa803501c6 0x1b8430386d91412)) (q (w 0x9ec0a8406d94fe 0x110c46d8295029e 0x32628a867f0416 0x20641da806d002d) (w 0x4fc36c86ab0192 0x1454411803f14fe 0x1ea410588030086 0x19c40780c30cfe))) (q (q (w 0x10e0148016807f 0xed44018d350071 0xe42f680168073 0x10a033c0851032) (w 0x21440c87e51932 0x19c41180438196 0x96257802480cf 0x137c2c780730176)) (q (w 0x18d4606839f188a 0x23cc37186d50d0e 0xf9c3f280b10e26 0xfc14b8819027e) (w 0x200c02188230162 0x1b63e980670416 0xd7c084802504c5 0x29e4606839f0566)))))) (q (q (q (q (q (w 0x1aa43328aad1412 0xc4c9868b0d1e 0xb2c6b782eb076e 0x9619c83e70162) (w 0x9452e86a31341 0x16c440c8039002e 0x1f4c036827b11b6 0x82c401803f08fe)) (q (w 0x1d4021882300ce 0x183c02b402580ce 0x253c1af81370032 0xe61f3833909be) (w 0x943d485ed0cfd 0xed404288188087 0xa1405c8043002e 0x943d4825f1046))) (q (q (w 0x3045c5805a804b 0xd8419980190087 0x1994556860f1532 0x36402382ab0d52) (w 0x14fc2a680f10baa 0x17b400b855f19de 0xf9c246848b00a2 0x1d0428c8803063e)) (q (w 0x203c01f847f0322 0x10a00cc823004a 0x19945568a990666 0x175406c82ab0d52) (w 0x14fc2a680f10f52 0x157c40c8cef033e 0x1442f68017076a 0x11fc0c8874107ce)))) (q (q (q (w 0x122c24680191046 0x10e012880f007e 0x52c2b782dd00a5 0x36402083df099e) (w 0x12340628c0d0e4e 0x1f4a028c55f0916 0x1d04028805780e2 0x5cc3d4803f0322)) (q (w 0x5c012880f1006 0xc01687d280a3 0x18f433585bb017a 0x14437586ed119e) (w 0x203c0c88741002e 0x200c0b987a9004a 0x1f4c11087e480a3 0x2784670805b9032))) (q (q (w 0x1442eb85ed06ce 0x10c40181730f52 0x644118025101e 0x176c55f841e8033) (w 0x742021c8b91286 0x198435280e918ae 0x90402186d50d0e 0x1461f387410fca)) (q (w 0x9e00c80271601 0x138c013805100ad 0x206457f85b7104a 0x122c00c85150322) (w 0x94407831f007e 0x2afc2ed4027802e 0x138c55688b91532 0x137c41286d90daa))))) (q (q (q (q (w 0x9440783e70b6e 0x9c0cf87a9027e 0x5c12080190a2a 0x2fc048810680a3) (w 0x90402884b10966 0xfc245848d0e82 0x4fc00b8025101e 0x1454013819f0f52)) (q (w 0xa400c80cb0032 0x278402d40278032 0x175c2f6824506ce 0x6428a8025101e) (w 0x9c40181730f52 0x132c1eb8d4e804b 0x29c21b812d0342 0x13e41a480c7015e))) (q (q (w 0x1f9464c8819088e 0x5cc3d480190a2a 0x9400b80271006 0x9c081831a804f) (w 0x6600c8025002e 0x20641e080d50fa5 0x349a012caff0f52 0x5bc1658c2311da)) (q (w 0x1f4c136826b02be 0x22c0a0802d046a 0x5c00c87bf004a 0x10a013c0d30f52) (w 0x16dc343882509c6 0xa600c87bf1a4e 0x5bc61188d10c99 0x8d401482cb04e2)))) (q (q (q (w 0x5840af80030116 0x9dc3e98b35004a 0x144c06987a9004e 0x2bfc1fc80190f7e) (w 0x35a012c0171032 0x15c2af8cc3012e 0x208c00c87bf0e82 0x2bfc40c8017004a)) (q (w 0xd1c11a81f0804b 0x16dc411882509c6 0x20640128803076a 0x1ea2012c3f9002e) (w 0x1efc1a9892f016a 0x2092013c3f90032 0x9f41a385b70146 0xadc0314029802e))) (q (q (w 0x349c74f8599022e 0x1c1c2a68c6b1656 0xe0c31b86890de2 0xfe114855f11a2) (w 0x58401f82cf1045 0x9c40180290f52 0xfe43df87410fa6 0x87400b8019004a)) (q (w 0x21940734025802e 0xc84026864d1182 0x6f415b82b50166 0x2cf4461822902be) (w 0x2c0401687d302be 0x943f287bf0e82 0x3da013c0170032 0x181c383839b186e))))))) (q (q (q (q (q (q (w 0x1bb447c88b910aa 0x175429f84ed0dc6 0x8a40de82ab056a 0xb43e9824102be) (w 0x1f943df87411602 0x3c452840298032 0x11fc014403f80a6 0x9600b8025004e)) (q (w 0x2eec4b084e70069 0x1bca013c025101e 0x4442a8818b039e 0x10e11a802d09c6) (w 0x275c2e281c70079 0xdbc00c80430052 0x291a014cb01006a 0xc9468d85d5080e))) (q (q (w 0x11440db851f0142 0xb2c5684043805a 0x175445c89d70296 0xc942778d1b0dc6) (w 0x1b1c01380a10626 0x10c3d480691006 0x1f941c182350a7e 0xa44118e410abe)) (q (w 0x2c0401687d302be 0x1efc012880f006a 0x4ea012c0170032 0x8a40d58d390596) (w 0x2c4c28f8b08804f 0xa425080328053 0x26f401387e50152 0x643df823b02be)))) (q (q (q (w 0x208c2e6847f0556 0x17b415388850712 0xb6c1fb4027804a 0xc34d87e515d2) (w 0x208c01387d3005a 0x17b415388850712 0x643df8229004a 0x1c2453140278556)) (q (w 0x57c014c6010d16 0x14fc2a78bfd0fa6 0x942f682ab004e 0x9e00c87bf0452) (w 0x158c0ed83151045 0x27dc52880630aaa 0x1d0434587091336 0x24643f282b501de))) (q (q (w 0x57c01482ad0006 0x1efc11485cf0a7e 0x17440d681010032 0xce01285ed004e) (w 0x2d345b48a3f0099 0xcc354864f0cca 0x1d040af8029056a 0x203c00c87bf0452)) (q (w 0x6b407785cf0a7e 0xa601285ed004e 0x20643388d75058d 0x1ea45e687950d16) (w 0xc3f28283059a 0x1f4c01680870e2e 0x17440d6810b0052 0x8a401285ed004e))))) (q (q (q (q (w 0x1f92013c0190f7e 0x34e43d482cd162a 0xc155815f02ae 0xbc1b783630fa6) (w 0x8a401285ed004e 0x6601a80190f7e 0x960d981eb0369 0x124c68d8cd505ad)) (q (w 0x222013c49b13ae 0x1b5c006402981fe 0x360a988c10a96 0x2ce46b985011511) (w 0xbac51e40338afe 0x13610f81e28087 0x70a028c321090d 0x17b407240578902))) (q (q (w 0x15cc1bd8d7c80b7 0x1a6372834c80cf 0x1600280090339 0x209a004c2391d79) (w 0xa413840198032 0x84c10b81cd0542 0x26403f4029846a 0x1c64b689d880db)) (q (w 0xc3a039c27511ca 0x3f44ec4075857e 0xf5c57984ca80ff 0x9e24e8026810b) (w 0x370a043c1cf0401 0x22413540918102 0x9d4175807d1232 0x139c57e40898462)))) (q (q (q (w 0x10407c89aa812f 0x20d2050cb9909b6 0xc3fd4017802e 0x29e2f682a88147) (w 0x124057c0e50031 0x12613d8299030a 0x29a058c299015d 0x291a053c5ed00f6)) (q (w 0x2c2059c02d03f6 0x12602e8049014e 0x4a02ec0b30069 0x99c1a2843d010a) (w 0x2455982e908da 0x5b4523859d039e 0x1622009c55110be 0xba401e8029014e))) (q (q (w 0x291c04381cf012e 0xb402482990026 0xd402e8447059e 0x4c1fb8aa68027) (w 0x17b405440138532 0x4e00980348053 0x22016c2bd0235 0x6e4515400989ce)) (q (w 0xa405380330afa 0xbac00985ed109e 0x8d40134029815e 0x4c0f680290026) (w 0x9e1c08c4c8027 0xdba014c7bd015d 0x1732014c0290bda 0x73c00c803d00b6)))))) (q (q (q (q (q (w 0x132019c0290532 0x38403d85ed004e 0x212c55984570202 0x139c0e7803310be) (w 0xd401482990026 0x4c2e080028027 0xc04a80010032 0x4f409040038026)) (q (w 0x9e06783808027 0x2b22014c0010031 0x2d1a019cd730bc2 0xd620984170882) (w 0x3a01ec0690a11 0xc28e400f868a 0x13600185208093 0x1eba02dc0031059))) (q (q (w 0xc3ec405d8006 0x216001881480d3 0x202204ac003103d 0xc3f540a78006) (w 0x2be00188308153 0x1d1a058c0030bdd 0xc3e240b38006 0x2e6001828c816b)) (q (w 0x1c0205dc0030515 0xc6e840bd8006 0x30e00182ba8183 0x8a062c00306f1) (w 0xc1d840238006 0xe0018118818f 0x2ba064c5bb0145 0x31c451740cb8b6e)))) (q (q (q (w 0x61411b81f7004a 0x6200fc01f0a2e 0x472012c0010b7a 0x138c0fa40cf8936) (w 0x3e262800e81a7 0x19a005c00b01cd 0x404440678e46 0x22611a812e8003)) (q (w 0x342036c09b00d9 0x125c00c4005800a 0x356249801881a3 0xe4200cc4990031) (w 0x11741fb40d788ba 0x36e22e80ec81b3 0xe22003c087000d 0x53470940878c16))) (q (q (w 0x19c0438d6f015a 0x15cc29b822f0b46 0x1504057406789c6 0xec6f28ea2810f) (w 0x14d40a381c50716 0x35bc553859d0402 0xee6b9822f0bd6 0xdc0a180db004d)) (q (w 0x139c0a6853b01ae 0x294135814500e6 0xe042ef8c7f0312 0x8bc014803b0af2) (w 0xfc4553402785b6 0x14fc0438027804e 0x15ec712403780d2 0x21c01dc04b009e))))) (q (q (q (q (w 0x1bc005404b8a7e 0xde0258036809f 0x12e19e83191459 0x1362012c025015d) (w 0x192037c2bf0462 0x5a032c13d026e 0x12340e440738b6e 0x23944b681f8810f)) (q (w 0x1ca052c2bf1562 0x2ba039c0af004a 0x16f406a40ad8b7a 0x36e2e080a281ab) (w 0x8e04d80990045 0xfc4018817d02a9 0x376192811e8137 0x35e2070c0b10ba1))) (q (q (w 0x1340d240e387e2 0x8c40378091028a 0x59c6eb406f81c6 0x153c01680830176) (w 0xb615f862b1346 0x2c401680db0051 0x2ba2016c073005e 0x1cc01680e386ee)) (q (w 0x16c0a480b4805b 0x254118806f0122 0x1be05380810266 0x19c420b80cd0185) (w 0x5145288709168e 0x136460480b5009a 0x20409980950122 0x1bc05182330a7e)))) (q (q (q (w 0xc05480a707ce 0x1be2ea80810266 0x5c40ba83df01d5 0x308c4cd8a5113ee) (w 0x23e432a86070e0e 0xc4c11484f10dda 0x136420c80b502b2 0x1bc119844f024e)) (q (w 0x148c05485d50a7e 0x25a2037c0810bae 0xc4c02d8c89176e 0x246014841710ce) (w 0x16c1c485730079 0xc405a804d1616 0x8cc04840318b3a 0x28c06e80a70062))) (q (q (w 0xaac15f8bfd0b8e 0x2a4099809500de 0x3da018c081005e 0x1c241e78d530596) (w 0x194432780d70d1a 0x158c2b081970a72 0x16c0d581750aaa 0x1364433815903ca)) (q (w 0x74c05a82290466 0xddc2e485c50262 0xb401889d70936 0x2a405980b10052) (w 0xd2016c073005e 0x94070403187e2 0xf6139809a806b 0x4a201ac0750069)))))))) (q (q (q (q (q (q (w 0x17ac2aa810501e6 0x137a037c2cb1c26 0x35401a406180c2 0x20c0634035815e) (w 0x1d62ea89a3168e 0x219c05a835500b5 0x11fc4eb83771e16 0x3ec02e822f00ea)) (q (w 0x1d60168035014e 0x24601a80b1005d 0x2f406b83cd0189 0xc4c2aa84190a7a) (w 0x1aa454684f113ee 0x1bc693868b0d1a 0x139c57483db0146 0x51c03082290112))) (q (q (w 0x9cc00180b5028a 0x954128803102b2 0x268c29f854f0106 0x17409f80b30baa) (w 0xc6117802901f6 0xc2013c03b004d 0xb401a809101c6 0xfc01c403180ea)) (q (w 0x4dc2b08a8d0db2 0x1b244a38205027e 0xd0409584851502 0x16c05583391912) (w 0x9c04a800300ce 0x29c060802907ce 0x20406e40398166 0xfe15f80c08077)))) (q (q (q (w 0xf6c20f832f0189 0x8434584df128e 0x4fc05980b51656 0x2ba401e805b00ba) (w 0xfc014800300ce 0x33c19280950076 0x17242e380a30072 0xc415582bf17fa)) (q (w 0x860168035005e 0xdba00fc279003d 0x32400b80cb0162 0x3034032402d802e) (w 0x120c47c85630ac2 0x2ac09586c51502 0xbe1f38c890672 0x135c04f83e500c9))) (q (q (w 0x94016403189b6 0x81c43e8290806b 0xee52380348073 0x15cc0bf804d0a11) (w 0x2f64301403d9936 0xbc02d8573007a 0x2cc04a8003014e 0x840348029006a)) (q (w 0xec1f8859d005a 0x2e40248b18805f 0x9c413583a302fa 0x4941a883250d5a) (w 0xe042bc8d1b10be 0xbac021846d156e 0x24a01ec1cf0042 0x326c05a816f02be))))) (q (q (q (q (w 0x363c17783cd0022 0x28f430180a90596 0x4603485730086 0x303404680650141) (w 0x2a3433b86d9169e 0x251c27a88f911fe 0x1c6c36286c90d9a 0xe419f806d18ea)) (q (w 0xc424180b6807f 0x30344ce80ef0a7e 0x19dc36c8cf1012e 0x15542b088f9151a) (w 0x1b1436486cd128e 0x73c01f841f1502 0x16c01e80a90072 0x2cc04a80030022))) (q (q (w 0x16841f8802f006a 0x1a4014803b0b3a 0xa406d8021005a 0x3c42c94011805a) (w 0x2b3c0754021817e 0x14c16a809c805b 0x3c44e0402f8c5e 0xd602c8053008a)) (q (w 0x2e8a01dc34915b5 0x32c00b403d8912 0x34468d8ad2807f 0xfc058807b0032) (w 0x5e00b85b90182 0x29200cc087009d 0x4415f82eb0002 0x115a000c22f002e)))) (q (q (q (w 0xafc069814500fe 0x10e06c8866807f 0x219c01f884b000d 0x76c0198cab05ca) (w 0xafc118802b0702 0xa40088042807f 0x276a021c0170462 0x3492026c06b02b2)) (q (w 0x13e13f82bf0462 0xc512805d01b6 0x4404284810152 0x16604a80170052) (w 0x36a030c18109d9 0x5c03980290086 0x1584011871a8087 0x1204025817518da))) (q (q (w 0x8e02d8039012a 0x193c1fe84e91845 0x153401886d914e2 0x120405980390046) (w 0x2d4021805b02ea 0x214054800300b2 0x8e00b80290022 0xa4011800101b5)) (q (w 0xfc06d4023802e 0x5c014802300e6 0x115c0b380708063 0x1cc008804f057e) (w 0x25d40068182807f 0x942006c4811676 0x17405d8d270246 0x14fc0304043816a)))))) (q (q (q (q (q (w 0x1c004801502b2 0x10c224800f0f32 0x8a400680a7068a 0xfc05a8049031e) (w 0x32ac2f582e50596 0xac1c081db0066 0x8c05982bf0462 0xa400880850902)) (q (w 0x5c039805b0152 0x5c01480db0062 0x9440268e5e800f 0x2caa004c273045e) (w 0x18c07a86951b26 0x361f28563021e 0x41438880f31b61 0x23c270800d13ee))) (q (q (w 0x36114813f0902 0x90c34a801907fd 0x1b6436b86a914e2 0x2402e80b5001a) (w 0x212c2e380ef00fa 0x28c01282db004e 0x352401b800100b6 0x2cc11d8481000e)) (q (w 0x5c0148011010a 0x18cc00540018046 0xf443283fd11fe 0xa4003c4811182) (w 0x84017825c8013 0x148c64d802d02de 0xf9404c832f00e6 0x283c4da8c75083e)))) (q (q (q (w 0x2cc2eb80950006 0x120404f808f09e6 0x360548029010a 0x14c01d82d5126d) (w 0x2d3c06f8021014e 0x2b42918573005a 0x13cc05980290bae 0x120404f808f001a)) (q (w 0x360548029010a 0x3e03c82b71421 0xa40428481001a 0x183415a8044801b) (w 0x65c00d805318ce 0x2d40af819d000a 0x1741f28013003e 0x287c4da84db014e))) (q (q (w 0x2cc04a800313ea 0x330c240809f011e 0x1c1c0068d490006 0x19bc34486c50dae) (w 0xa404280090c9a 0x5c008800100d2 0x219400583fc800b 0x3c47c88c1181a)) (q (w 0x22ec3194009810a 0x232c028400b981a 0x14c0058041006a 0x2436b808f013e) (w 0x2cc0548039001e 0x2602d80850902 0x403480070109 0x1e00b80110052))))) (q (q (q (w 0x9e40b7840f0169 0xbac1358271017e 0x17404583e5046a 0x330c63a89b50146) (w 0x25400185c1143e 0x120404f808f0166 0x57c00e40038052 0x10b402b805f134a)) (q (w 0x36240813f00ee 0x152c190860500a1 0x2d40af819c8027 0x43c06f801b00aa) (w 0x11c022805d0c1e 0x2cc05f800b001a 0x27c047805b0026 0xc00780290902))) (q (w 0x1a2436286d70e0e 0x21424080070c9a 0x403480050012 0x880170052) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h48 h50 h52 h56 h58 h59 h61 h64 h81 h114 h122 h123 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108575 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4103,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1126 7),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3333⟩,⟨Z463,Z1416,(R u48 Z2330 48),Z3599⟩,⟨(R u70 Z668 70),(R u32 (R Z1608 u28 28) 32),Z2626,Z3823⟩,⟨Z929,Z1852,(R Z2853 u120 120),Z3994⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4131,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u56 Z1170 56),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3385⟩,⟨Z507,(R Z1476 u125 125),Z2382,Z3645⟩,⟨(R u71 Z720 71),(R u50 Z1710 50),(R (R Z2699 u114 114) u120 120),Z3880⟩,⟨Z985,(R u6 Z1925 6),(R u121 Z2944 121),Z4018⟩⟩,⟨⟨(R u7 Z287 7),(R (R (R Z1292 u25 25) u28 28) u58 58),Z2251,Z3441⟩,⟨Z557,(R u126 Z1516 126),Z2422,Z3715⟩,⟨(R (R Z789 u96 96) u112 112),Z1769,(R u56 (R u50 Z2754 50) 56),Z3921⟩,⟨Z1034,(R u7 Z1977 7),(R u61 (R u57 Z3124 57) 61),Z4042⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z1346 u25 25) u28 28) u59 59),Z2303,Z3563⟩,⟨Z609,Z1546,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3764⟩,⟨(R u50 Z863 50),(R (R Z1825 u44 44) u52 52),(R u56 Z2812 56),Z3969⟩,⟨(R u6 Z1077 6),(R u48 Z2022 48),Z3247,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4110 u60 60),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1132,Z2150,Z3341⟩,⟨(R (R Z472 u66 66) u73 73),(R Z1424 u96 96),Z2336,Z3615⟩,⟨(R u70 Z676 70),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2641 u123 123),Z3828⟩,⟨(R u81 Z937 81),Z1880,(R Z2857 u120 120),Z3998⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4139,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u56 (R u32 Z1181 32) 56),Z2197,Z3403⟩,⟨(R (R Z522 u67 67) u73 73),(R Z1480 u125 125),(R u48 Z2386 48),Z3654⟩,⟨(R u71 Z727 71),(R (R (R Z1742 u66 66) u97 97) u114 114),Z2730,Z3884⟩,⟨Z994,(R u70 Z1941 70),Z3097,Z4023⟩⟩,⟨⟨(R u71 Z303 71),Z1301,Z2258,Z3505⟩,⟨Z567,(R Z1528 u96 96),(R Z2430 u112 112),Z3721⟩,⟨(R u81 (R u65 Z826 65) 81),Z1780,(R u50 Z2760 50),Z3937⟩,⟨(R u81 Z1041 81),(R u71 Z1993 71),(R u126 Z3200 126),Z4048⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z1370 u123 123),Z2309,Z3569⟩,⟨(R (R Z627 u69 69) u73 73),Z1572,(R u50 Z2560 50),Z3780⟩,⟨(R u81 Z876 81),Z1833,Z2817,Z3980⟩,⟨(R u70 Z1093 70),Z2038,(R (R Z3260 u123 123) u125 125),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4117,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1150 71),(R Z2164 u122 122),Z3372⟩,⟨Z480,(R u61 Z1437 61),Z2360,Z3619⟩,⟨Z686,(R (R Z1661 u41 41) u49 49),(R Z2646 u123 123),Z3832⟩,⟨Z951,(R (R Z1900 u69 69) u97 97),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4006⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4159 u60 60),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1249 121),Z2205,Z3425⟩,⟨Z527,(R u32 Z1484 32),(R u48 Z2390 48),Z3661⟩,⟨Z735,Z1748,Z2738,Z3903⟩,⟨Z1000,(R u70 Z1950 70),(R (R Z3101 u122 122) u123 123),Z4031⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R Z1318 u122 122),Z2265,Z3512⟩,⟨Z575,(R u32 Z1537 32),(R u48 Z2439 48),Z3742⟩,⟨(R u81 (R u65 Z834 65) 81),(R (R Z1798 u67 67) u97 97),(R u126 Z2788 126),Z3947⟩,⟨(R Z1054 u69 69),(R u71 Z2000 71),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z4053⟩⟩,⟨⟨Z431,(R Z1374 u123 123),Z2317,Z3575⟩,⟨(R u6 Z644 6),Z1578,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3786⟩,⟨Z903,Z1841,Z2832,Z3984⟩,⟨(R u70 Z1102 70),(R u121 Z2093 121),Z3317,Z4079⟩⟩⟩,⟨⟨⟨⟨Z162,Z4123,Z162,Z162⟩,(R u71 Z1156 71),(R Z2169 u122 122),Z3378⟩,⟨Z490,Z1457,(R u126 Z2365 126),Z3627⟩,⟨(R u7 Z704 7),(R u50 Z1701 50),Z2693,Z3867⟩,⟨(R (R Z975 u28 28) u52 52),(R u6 Z1918 6),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4014⟩⟩,⟨⟨(R u70 Z279 70),(R u121 (R u81 Z1260 81) 121),(R Z2219 u123 123),Z3434⟩,⟨(R (R Z551 u28 28) u44 44),(R Z1506 u62 62),Z2401,Z3708⟩,⟨(R u32 Z751 32),Z1754,(R Z2750 u125 125),Z3911⟩,⟨Z1004,(R u7 Z1965 7),(R u61 (R u57 Z3117 57) 61),Z4036⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1322,(R Z2274 u112 112),Z3519⟩,⟨Z580,(R u32 Z1541 32),(R u48 (R Z2457 u44 44) 48),Z3760⟩,⟨Z845,(R (R Z1820 u44 44) u52 52),(R u56 Z2808 56),Z3957⟩,⟨(R u6 Z1071 6),Z2005,Z3231,(R Z4060 u60 60)⟩⟩,⟨⟨Z440,Z1409,(R Z2326 u125 125),Z3589⟩,⟨(R u6 Z651 6),(R Z1585 u96 96),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3792⟩,⟨(R Z921 u17 17),Z1848,Z2846,Z3988⟩,⟨(R u7 Z1116 7),Z2117,Z3321,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4104,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u7 Z1127 7),(R (R Z2143 u44 44) u58 58),Z3335⟩,⟨Z466,Z1417,(R u48 Z2331 48),Z3602⟩,⟨(R u70 Z670 70),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2627,Z3825⟩,⟨Z931,(R Z1874 u5 5),(R Z2854 u120 120),Z3995⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4134,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u56 (R u32 Z1172 32) 56),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3386⟩,⟨Z510,(R Z1477 u125 125),(R u48 Z2383 48),Z3651⟩,⟨(R u71 Z721 71),Z1715,Z2700,Z3881⟩,⟨Z986,(R u70 Z1935 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4020⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z1293 u25 25) u28 28) u58 58),Z2252,Z3446⟩,⟨Z561,(R u126 Z1517 126),Z2424,Z3716⟩,⟨(R (R Z791 u96 96) u112 112),Z1772,(R u56 Z2756 56),Z3927⟩,⟨(R u81 Z1035 81),(R u7 Z1978 7),(R (R u61 Z3129 61) u62 62),Z4043⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1354,Z2304,Z3564⟩,⟨Z610,Z1547,(R u121 Z2525 121),Z3775⟩,⟨(R Z866 u17 17),Z1828,(R u56 Z2813 56),(R Z3973 u60 60)⟩,⟨Z1079,(R u56 Z2023 56),Z3257,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4112,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1144 71),Z2152,Z3351⟩,⟨Z474,(R Z1426 u96 96),(R u48 Z2340 48),Z3616⟩,⟨(R u70 Z677 70),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2642 u123 123),Z3829⟩,⟨(R u81 Z939 81),Z1881,(R u56 Z2862 56),Z4003⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4153,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1213 u96 96) u120 120),Z2198,Z3410⟩,⟨(R (R Z524 u67 67) u73 73),Z1481,(R u48 Z2387 48),Z3656⟩,⟨(R u71 Z729 71),(R (R (R Z1743 u66 66) u97 97) u114 114),Z2732,Z3885⟩,⟨Z996,(R u70 Z1944 70),Z3098,Z4026⟩⟩,⟨⟨(R u71 Z311 71),Z1309,Z2259,Z3508⟩,⟨Z568,Z1534,(R Z2432 u112 112),Z3722⟩,⟨(R u81 (R u65 Z828 65) 81),Z1789,(R u56 (R u50 Z2765 50) 56),Z3940⟩,⟨(R u81 Z1043 81),(R u71 Z1994 71),(R u126 Z3204 126),Z4049⟩⟩,⟨⟨Z421,(R Z1371 u123 123),Z2311,Z3570⟩,⟨(R (R Z628 u69 69) u73 73),Z1573,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3782⟩,⟨Z882,Z1834,Z2819,Z3981⟩,⟨(R u70 Z1095 70),(R (R Z2061 u112 112) u120 120),(R (R Z3263 u123 123) u125 125),(R Z4074 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4118,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1152 71),(R Z2166 u122 122),Z3373⟩,⟨Z481,(R Z1449 u25 25),(R u126 Z2361 126),Z3620⟩,⟨(R u7 Z695 7),Z1693,Z2681,Z3854⟩,⟨Z952,(R (R Z1901 u69 69) u97 97),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z4009 u60 60)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4161,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 (R u81 Z1251 81) 121),Z2209,Z3427⟩,⟨Z528,Z1487,(R u48 Z2392 48),Z3663⟩,⟨Z739,Z1749,Z2742,Z3905⟩,⟨Z1001,(R u70 Z1951 70),(R (R Z3102 u122 122) u123 123),Z4032⟩⟩,⟨⟨Z315,(R Z1319 u122 122),Z2269,Z3514⟩,⟨Z577,(R u32 Z1538 32),(R u48 Z2444 48),Z3756⟩,⟨(R u81 (R u65 Z835 65) 81),Z1799,(R (R Z2802 u114 114) u120 120),Z3949⟩,⟨Z1057,(R u71 Z2002 71),(R u126 (R Z3208 u125 125) 126),Z4054⟩⟩,⟨⟨Z433,Z1403,Z2320,Z3577⟩,⟨(R u6 Z647 6),Z1579,Z2594,Z3787⟩,⟨Z905,Z1844,Z2843,Z3985⟩,⟨(R u70 Z1103 70),(R u121 Z2096 121),Z3318,Z4080⟩⟩⟩,⟨⟨⟨⟨Z163,Z4126,Z163,Z163⟩,Z1158,Z2170,Z3380⟩,⟨Z493,Z1460,(R u126 Z2372 126),Z3629⟩,⟨(R u7 Z706 7),Z1704,(R (R Z2694 u114 114) u120 120),Z3868⟩,⟨(R (R Z976 u28 28) u52 52),(R u6 Z1920 6),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4015⟩⟩,⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z1269,(R Z2220 u123 123),Z3436⟩,⟨(R (R Z552 u28 28) u44 44),Z1512,Z2419,Z3710⟩,⟨(R u48 Z752 48),Z1757,(R Z2751 u125 125),Z3915⟩,⟨(R (R Z1025 u5 5) u17 17),(R u7 Z1971 7),(R u61 (R u57 Z3118 57) 61),Z4037⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1339,(R Z2275 u112 112),Z3524⟩,⟨(R Z601 u5 5),(R u32 Z1543 32),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3761⟩,⟨Z856,(R Z1821 u44 44),(R u56 Z2809 56),Z3959⟩,⟨(R u6 Z1073 6),Z2011,(R (R Z3236 u59 59) u64 64),Z4062⟩⟩,⟨⟨Z442,Z1410,(R Z2327 u125 125),Z3591⟩,⟨(R u6 Z653 6),(R u32 Z1589 32),(R (R Z2617 u49 49) u52 52),Z3803⟩,⟨(R u81 Z925 81),Z1849,Z2847,Z3991⟩,⟨(R u7 Z1118 7),Z2135,Z3327,(R Z4087 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4107,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1129 7),Z2147,Z3337⟩,⟨(R (R Z468 u66 66) u73 73),Z1421,(R u48 Z2333 48),Z3613⟩,⟨(R u70 Z673 70),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2630,Z3826⟩,⟨Z933,(R Z1875 u5 5),(R Z2855 u120 120),Z3996⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4135,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1174 32),(R (R Z2195 u44 44) u59 59),Z3388⟩,⟨Z519,(R Z1478 u125 125),(R u48 Z2384 48),Z3652⟩,⟨(R u71 Z723 71),Z1730,(R Z2723 u49 49),Z3882⟩,⟨Z987,(R u70 Z1938 70),Z3095,Z4021⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1294 u25 25) u58 58),Z2253,Z3491⟩,⟨Z562,(R u126 Z1525 126),Z2425,Z3718⟩,⟨(R u81 (R u65 Z821 65) 81),Z1777,(R u56 Z2757 56),Z3929⟩,⟨(R u81 Z1037 81),(R u71 Z1988 71),(R u126 Z3198 126),(R Z4045 u60 60)⟩⟩,⟨⟨(R u1 Z370 1),Z1356,Z2306,Z3566⟩,⟨Z616,Z1553,(R u121 (R u81 Z2529 81) 121),Z3776⟩,⟨(R u81 Z872 81),Z1829,(R u56 Z2814 56),Z3977⟩,⟨(R u70 Z1089 70),(R u56 (R u48 Z2025 48) 56),(R (R Z3258 u123 123) u125 125),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4113,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1146 71),Z2156,Z3352⟩,⟨Z477,(R Z1427 u96 96),(R u48 Z2342 48),Z3617⟩,⟨(R u70 Z679 70),(R u1 Z1644 1),(R Z2644 u123 123),Z3830⟩,⟨Z942,Z1886,(R u56 Z2863 56),Z4004⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4155 u60 60),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1215 u96 96) u120 120),Z2200,Z3415⟩,⟨(R Z525 u67 67),(R u32 Z1482 32),(R u48 Z2388 48),Z3658⟩,⟨(R u71 Z730 71),(R (R (R Z1744 u66 66) u97 97) u114 114),Z2733,Z3886⟩,⟨Z998,(R u70 Z1947 70),(R (R Z3099 u122 122) u123 123),Z4027⟩⟩,⟨⟨(R u71 Z312 71),Z1312,Z2263,Z3509⟩,⟨Z569,(R u32 Z1535 32),(R Z2433 u112 112),Z3724⟩,⟨(R u81 (R u65 Z830 65) 81),(R (R Z1794 u67 67) u97 97),(R u56 (R u50 Z2766 50) 56),Z3943⟩,⟨Z1045,(R u71 Z1997 71),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4051⟩⟩,⟨⟨Z424,(R Z1372 u123 123),Z2313,Z3572⟩,⟨(R (R Z631 u69 69) u73 73),Z1575,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3783⟩,⟨(R (R Z897 u66 66) u114 114),Z1835,Z2823,Z3982⟩,⟨(R u70 Z1097 70),(R (R Z2062 u112 112) u120 120),(R u126 Z3291 126),Z4076⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z4120 u60 60),Z141,Z141⟩,(R u71 Z1153 71),(R Z2167 u122 122),Z3375⟩,⟨Z484,Z1455,Z2362,Z3623⟩,⟨(R u7 Z697 7),(R u50 Z1696 50),Z2682,Z3861⟩,⟨Z954,Z1905,(R u56 (R Z2882 u52 52) 56),(R Z4010 u60 60)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4166 u60 60),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1255 121),Z2214,Z3432⟩,⟨Z529,(R u32 Z1492 32),Z2395,Z3670⟩,⟨(R u48 Z746 48),Z1751,(R Z2747 u125 125),Z3907⟩,⟨Z1002,Z1952,(R Z3103 u123 123),Z4033⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1320 u122 122),(R Z2271 u112 112),Z3515⟩,⟨Z578,(R u32 Z1539 32),(R u48 Z2450 48),Z3758⟩,⟨(R u81 (R u65 Z837 65) 81),Z1800,Z2806,Z3951⟩,⟨(R u6 Z1063 6),(R u71 Z2003 71),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4057⟩⟩,⟨⟨Z434,Z1404,(R Z2323 u125 125),Z3578⟩,⟨(R u6 Z648 6),(R Z1581 u96 96),Z2613,Z3789⟩,⟨Z907,Z1846,Z2844,Z3986⟩,⟨Z1105,(R u121 Z2102 121),Z3319,Z4081⟩⟩⟩,⟨⟨⟨⟨Z164,Z4127,Z164,Z164⟩,Z1163,Z2188,Z3382⟩,⟨Z495,Z1462,(R u126 Z2374 126),Z3632⟩,⟨(R u71 Z714 71),(R u50 Z1705 50),(R (R Z2695 u114 114) u120 120),Z3871⟩,⟨(R (R Z977 u28 28) u52 52),(R u6 Z1921 6),(R u121 Z2942 121),Z4016⟩⟩,⟨⟨(R u7 Z285 7),Z1286,(R Z2221 u123 123),Z3437⟩,⟨(R (R Z553 u28 28) u44 44),Z1513,Z2420,Z3712⟩,⟨(R u48 (R u32 Z755 32) 48),Z1760,(R Z2752 u125 125),Z3917⟩,⟨(R (R Z1027 u5 5) u17 17),(R u7 Z1973 7),(R u61 (R u57 Z3122 57) 61),Z4038⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z1344 u25 25) u28 28) u59 59),Z2276,Z3530⟩,⟨(R Z602 u5 5),(R u32 Z1544 32),(R (R u48 Z2459 48) u64 64),Z3762⟩,⟨(R u50 Z858 50),(R (R Z1823 u44 44) u52 52),(R u56 Z2810 56),Z3961⟩,⟨(R u6 Z1074 6),(R u48 Z2016 48),Z3245,Z4063⟩⟩,⟨⟨Z459,Z1411,(R Z2328 u125 125),Z3593⟩,⟨(R u70 Z664 70),(R u32 Z1590 32),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3805⟩,⟨(R u81 Z926 81),Z1850,Z2849,Z3992⟩,⟨(R u7 Z1120 7),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3328,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4108,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1130 7),Z2148,Z3339⟩,⟨(R (R Z469 u66 66) u73 73),(R Z1422 u96 96),Z2334,Z3614⟩,⟨(R u70 Z674 70),(R (R u32 Z1611 32) u64 64),Z2639,Z3827⟩,⟨(R u81 Z935 81),(R Z1876 u5 5),(R Z2856 u120 120),Z3997⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4137 u60 60),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u56 (R u32 Z1178 32) 56),(R (R Z2196 u41 41) u59 59),Z3390⟩,⟨(R (R Z521 u67 67) u73 73),(R Z1479 u125 125),(R u48 Z2385 48),Z3653⟩,⟨(R u71 Z726 71),(R (R Z1741 u66 66) u97 97),Z2729,Z3883⟩,⟨Z992,(R u70 Z1940 70),Z3096,Z4022⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1295 u28 28) u58 58),Z2257,Z3500⟩,⟨Z563,(R u126 Z1526 126),Z2427,Z3719⟩,⟨(R u81 (R u65 Z824 65) 81),Z1778,(R u50 Z2759 50),(R Z3933 u60 60)⟩,⟨Z1039,(R u71 Z1991 71),(R u126 Z3199 126),Z4047⟩⟩,⟨⟨(R u1 Z379 1),Z1365,Z2307,Z3568⟩,⟨Z622,Z1571,(R u121 (R u81 Z2532 81) 121),Z3778⟩,⟨(R u81 Z873 81),Z1830,(R u56 Z2815 56),Z3979⟩,⟨(R u70 Z1091 70),(R u56 (R u48 Z2028 48) 56),(R (R Z3259 u123 123) u125 125),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4114,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1148 71),Z2161,Z3353⟩,⟨Z478,Z1428,(R Z2354 u62 62),Z3618⟩,⟨Z682,(R u1 Z1647 1),(R Z2645 u123 123),Z3831⟩,⟨(R Z949 u67 67),Z1892,(R u56 Z2875 56),Z4005⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4157,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1246 121),Z2201,Z3422⟩,⟨(R (R Z526 u67 67) u73 73),(R u32 Z1483 32),(R u48 Z2389 48),Z3660⟩,⟨(R u71 Z732 71),Z1746,Z2736,Z3900⟩,⟨Z999,(R u70 Z1949 70),(R (R Z3100 u122 122) u123 123),(R Z4029 u60 60)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1317 u122 122),Z2264,Z3510⟩,⟨Z574,(R u32 Z1536 32),(R u48 Z2437 48),Z3735⟩,⟨(R u81 (R u65 Z832 65) 81),(R (R Z1795 u67 67) u97 97),(R u126 Z2787 126),Z3945⟩,⟨(R u81 Z1048 81),(R u71 Z1999 71),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4052⟩⟩,⟨⟨Z425,(R Z1373 u123 123),Z2315,Z3574⟩,⟨Z633,Z1576,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3784⟩,⟨Z898,Z1839,Z2824,Z3983⟩,⟨(R u70 Z1100 70),(R (R Z2063 u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120),Z4078⟩⟩⟩,⟨⟨⟨⟨Z161,Z4122,Z161,Z161⟩,(R u71 Z1155 71),(R Z2168 u122 122),Z3376⟩,⟨Z487,Z1456,(R u126 Z2363 126),Z3625⟩,⟨(R u7 Z703 7),Z1698,Z2683,Z3866⟩,⟨(R (R Z973 u28 28) u52 52),(R u6 Z1912 6),(R (R u56 Z2883 56) u64 64),Z4013⟩⟩,⟨⟨(R u70 Z278 70),(R u121 (R u81 Z1257 81) 121),(R Z2217 u123 123),Z3433⟩,⟨(R (R Z550 u28 28) u44 44),(R u32 Z1493 32),Z2399,Z3707⟩,⟨(R u48 (R u32 Z749 32) 48),Z1752,(R Z2748 u125 125),Z3909⟩,⟨Z1003,Z1958,(R u61 (R u57 Z3116 57) 61),Z4034⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1321 u122 122),(R Z2272 u112 112),Z3517⟩,⟨Z579,(R u32 Z1540 32),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3759⟩,⟨(R u81 Z840 81),Z1803,(R u56 Z2807 56),Z3955⟩,⟨(R u6 Z1069 6),(R u71 Z2004 71),Z3211,Z4058⟩⟩,⟨⟨Z437,Z1405,(R Z2325 u125 125),Z3579⟩,⟨(R u6 Z650 6),(R Z1584 u96 96),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3791⟩,⟨Z916,Z1847,Z2845,Z3987⟩,⟨Z1110,(R (R Z2112 u73 73) u97 97),Z3320,Z4084⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z4129 u60 60),Z187,Z187⟩,(R u32 Z1168 32),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3384⟩,⟨Z506,Z1468,(R Z2377 u112 112),Z3641⟩,⟨(R u71 Z717 71),(R u50 Z1707 50),(R (R Z2696 u114 114) u120 120),Z3875⟩,⟨Z979,(R u6 Z1923 6),(R u121 Z2943 121),Z4017⟩⟩,⟨⟨(R u7 Z286 7),(R (R (R Z1291 u25 25) u28 28) u58 58),(R Z2222 u123 123),Z3439⟩,⟨Z556,(R u126 Z1514 126),Z2421,Z3713⟩,⟨(R u48 (R u32 Z758 32) 48),Z1763,Z2753,Z3919⟩,⟨Z1032,(R u7 Z1976 7),(R u61 (R u57 Z3123 57) 61),Z4039⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z1345 u25 25) u28 28) u59 59),(R Z2298 u41 41),Z3540⟩,⟨(R Z604 u5 5),Z1545,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3763⟩,⟨(R u50 Z860 50),(R (R Z1824 u44 44) u52 52),(R u56 Z2811 56),Z3967⟩,⟨(R u6 Z1076 6),(R u56 (R u48 Z2019 48) 56),Z3246,Z4065⟩⟩,⟨⟨Z460,Z1415,Z2329,Z3594⟩,⟨(R u70 Z667 70),(R u32 Z1595 32),(R (R Z2619 u52 52) u59 59),Z3808⟩,⟨(R u81 Z928 81),Z1851,Z2850,Z3993⟩,⟨(R u7 Z1122 7),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3331,Z4102⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
